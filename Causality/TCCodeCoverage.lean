import Causality.TCInfiniteHierarchy

/-!
# Code coverage: every `PGInstance` is coded up to identifiability (`TCCodeCoverage`)

The computability theorems of `TCInfiniteHierarchy` (`PGIdentifiableCode_isPi01`,
`complete_soundRECalculus_implies_decidable`, `undecidable_implies_godel_incompleteness`, ...)
are stated on the numeric code type `PGCode`, whose interpretation `PGCode.toInstance` only
produces graphs whose directed edges increase the vertex index and whose latents are listed in
order. This module proves that this loses nothing: **every** `PGInstance` has a code whose
interpretation is isomorphic to it, and identifiability is invariant under isomorphism.

## Main results

* `GraphIso G G'`: an isomorphism of semi-Markovian graphs (bijections `eV : V ≃ V'`,
  `eU : U ≃ U'` preserving directed edges and both latent children), with `GraphIso.symm`.
* `SemiMarkovianGraph.map G eV eU`: the graph transported along `eV`, `eU`
  (`dir' a b := G.dir (eV.symm a) (eV.symm b)`, `uChildᵢ' := eV ∘ G.uChildᵢ ∘ eU.symm`),
  and `SemiMarkovianGraph.mapIso : GraphIso G (G.map eV eU)`.
* `PGIdentifiable_of_iso` / `PGIdentifiable_iff_of_iso`: **relabelling invariance** of
  all-finite-domain partial-scope identifiability. If `i : GraphIso G G'` and the premise families,
  targets `X` and intervention sets `Y` correspond under `i.eV` (`SetCorr`, membership-wise), then
  `PGIdentifiable G' 𝒟' X' Y' ↔ PGIdentifiable G 𝒟 X Y`. Proved by transporting observed domains
  (`transportDom`) and causal models (`transportModel`) along the bijections with
  `Equiv.piCongrLeft'`, and showing that `Q`, `QXY` and positivity are preserved.
* `PGIdentifiable_map_iff`: the special case `G' = G.map eV eU` with `𝒟`, `X`, `Y` mapped by `eV`.
* `exists_linear_extension`: every DAG on `Fin n` has a linear extension
  `σ : Fin n ≃ Fin n` with `G.dir u v → σ u < σ v`.
* `exists_code_iso`: for every `I : PGInstance` there is a code `c : PGCode` and a
  `GraphIso I.G c.toInstance.G` under which premises, `X` and `Y` correspond (`InstIso`).
  The code uses a linear extension `σ` to relabel vertices, lists every latent
  `u` as the pair `(σ (uChild₁ u), σ (uChild₂ u))` (all such pairs are valid, so
  `codeLatents` keeps them all and has length `m`).
* `exists_code_iso_iff`: `∃ c, InstIso I c.toInstance ∧ (PGIdentifiableCode c ↔ PGIdentifiableInst I)`.
* **`exists_code_iff`**: `∀ I : PGInstance, ∃ c : PGCode, (PGIdentifiableCode c ↔ PGIdentifiableInst I)`.
  Note: this bare form is weak on its own (it would follow from one identifiable and one
  non-identifiable code); the coverage content is carried by `exists_code_iso` /
  `exists_code_iso_iff`, where `c` is tied to `I` by an isomorphism.

## Corollaries (restoring the "all instances" reading of the code-level theorems)

* **`pi01_all_instances_iso`** (relative to `T : TSOracle`): every instance `I` is isomorphic to
  `c.toInstance` for a code `c` with `PGIdentifiableInst I ↔ ∀ k, pgPi01Checker T c k = true`;
  the checker `pgPi01Checker T` is one fixed `Computable₂` function (`pgPi01Checker_computable`).
  **`pi01_all_instances`** is the same statement without the `InstIso` conjunct.
* `isDelta01_decides_all_instances_iso`: a computable decider for `PGIdentifiableCode` decides
  every instance through a code isomorphic to it.
* `complete_calculus_decides_all_instances_iso` (relative to `T`): a complete sound r.e.
  calculus yields the computable decider `dovetailPGDecide T C hcomp`, deciding every instance
  through a code isomorphic to it.

What is *not* proved here: that the map `I ↦ c` is computable (`PGInstance` has no `Primcodable`
structure; the code is chosen classically). The computability content stays on `PGCode`.
-/

open scoped BigOperators

namespace Causality
namespace TCCodeCoverage

open TCInfiniteHierarchy

/-! ### Graph isomorphisms -/

section Transport

variable {V U V' U' : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  [Fintype V'] [DecidableEq V'] [Fintype U'] [DecidableEq U']

/-- An isomorphism of semi-Markovian graphs: bijections of observed and latent vertices that
preserve directed edges and both children of every latent. -/
structure GraphIso (G : SemiMarkovianGraph V U) (G' : SemiMarkovianGraph V' U') where
  eV : V ≃ V'
  eU : U ≃ U'
  dir_iff : ∀ a b, G'.dir (eV a) (eV b) ↔ G.dir a b
  child₁ : ∀ u, G'.uChild₁ (eU u) = eV (G.uChild₁ u)
  child₂ : ∀ u, G'.uChild₂ (eU u) = eV (G.uChild₂ u)

namespace GraphIso

variable {G : SemiMarkovianGraph V U} {G' : SemiMarkovianGraph V' U'}

/-- Inverse isomorphism. -/
def symm (i : GraphIso G G') : GraphIso G' G where
  eV := i.eV.symm
  eU := i.eU.symm
  dir_iff a b := by
    rw [← i.dir_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  child₁ u := by
    obtain ⟨u, rfl⟩ := i.eU.surjective u
    simp [i.child₁]
  child₂ u := by
    obtain ⟨u, rfl⟩ := i.eU.surjective u
    simp [i.child₂]

theorem uHasChild_iff (i : GraphIso G G') (u : U) (a : V) :
    G'.uHasChild (i.eU u) (i.eV a) ↔ G.uHasChild u a := by
  simp [SemiMarkovianGraph.uHasChild, i.child₁, i.child₂]

end GraphIso

/-- The graph transported along bijections `eV : V ≃ V'`, `eU : U ≃ U'`. -/
def _root_.Causality.SemiMarkovianGraph.map (G : SemiMarkovianGraph V U) (eV : V ≃ V')
    (eU : U ≃ U') : SemiMarkovianGraph V' U' where
  dir a b := G.dir (eV.symm a) (eV.symm b)
  decDir a b := G.decDir (eV.symm a) (eV.symm b)
  uChild₁ u := eV (G.uChild₁ (eU.symm u))
  uChild₂ u := eV (G.uChild₂ (eU.symm u))
  uChild_ne u h := G.uChild_ne (eU.symm u) (eV.injective h)
  acyclic a h := G.acyclic (eV.symm a) (Relation.TransGen.lift eV.symm (fun _ _ h => h) a a h)

/-- `G.map eV eU` is isomorphic to `G` via `eV`, `eU`. -/
def _root_.Causality.SemiMarkovianGraph.mapIso (G : SemiMarkovianGraph V U) (eV : V ≃ V')
    (eU : U ≃ U') : GraphIso G (G.map eV eU) where
  eV := eV
  eU := eU
  dir_iff a b := by
    show G.dir (eV.symm (eV a)) (eV.symm (eV b)) ↔ G.dir a b
    simp
  child₁ u := by
    show eV (G.uChild₁ (eU.symm (eU u))) = eV (G.uChild₁ u)
    simp
  child₂ u := by
    show eV (G.uChild₂ (eU.symm (eU u))) = eV (G.uChild₂ u)
    simp

/-! ### Transport of domains and causal models -/

/-- Membership correspondence of `S ⊆ V` and `S' ⊆ V'` under `e`. -/
def SetCorr (e : V ≃ V') (S : Finset V) (S' : Finset V') : Prop :=
  ∀ a, e a ∈ S' ↔ a ∈ S

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
theorem SetCorr.symm {e : V ≃ V'} {S : Finset V} {S' : Finset V'} (h : SetCorr e S S') :
    SetCorr e.symm S' S := by
  intro a
  rw [← h (e.symm a), Equiv.apply_symm_apply]

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
theorem SetCorr.mem_iff {e : V ≃ V'} {S : Finset V} {S' : Finset V'} (h : SetCorr e S S')
    (a : V') : a ∈ S' ↔ e.symm a ∈ S := by
  rw [← h (e.symm a), Equiv.apply_symm_apply]

theorem SetCorr.sdiff_univ {e : V ≃ V'} {S : Finset V} {S' : Finset V'} (h : SetCorr e S S') :
    SetCorr e (Finset.univ \ S) (Finset.univ \ S') := by
  intro a
  simp [h a]

omit [Fintype V] [Fintype V'] in
theorem SetCorr.union {e : V ≃ V'} {S T : Finset V} {S' T' : Finset V'} (hS : SetCorr e S S')
    (hT : SetCorr e T T') : SetCorr e (S ∪ T) (S' ∪ T') := by
  intro a
  simp [hS a, hT a]

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
theorem SetCorr.map (e : V ≃ V') (S : Finset V) : SetCorr e S (S.map e.toEmbedding) := by
  intro a
  simp

/-- Observed domains pulled back along `e.symm`. -/
abbrev transportDom (D : ObsDomain V) (e : V ≃ V') : ObsDomain V' where
  Dom a := D.Dom (e.symm a)
  fin a := D.fin (e.symm a)
  dec a := D.dec (e.symm a)
  nonempty a := D.nonempty (e.symm a)

variable {G : SemiMarkovianGraph V U} {G' : SemiMarkovianGraph V' U'}

/-- A causal model on `G` transported to a causal model on an isomorphic graph `G'`. -/
def transportModel (i : GraphIso G G') {D : ObsDomain V} (M : CausalModel G D) :
    CausalModel G' (transportDom D i.eV) where
  DomU u := M.DomU (i.eU.symm u)
  finU u := M.finU (i.eU.symm u)
  decU u := M.decU (i.eU.symm u)
  nonemptyU u := M.nonemptyU (i.eU.symm u)
  pU u x := M.pU (i.eU.symm u) x
  pU_nonneg u x := M.pU_nonneg (i.eU.symm u) x
  pU_sum_one u := M.pU_sum_one (i.eU.symm u)
  pV a o l := M.pV (i.eV.symm a) ((Equiv.piCongrLeft' D.Dom i.eV).symm o)
    ((Equiv.piCongrLeft' M.DomU i.eU).symm l)
  pV_nonneg a o l := M.pV_nonneg _ _ _
  pV_local := by
    intro a o₁ o₂ l₁ l₂ hv hpa hu
    apply M.pV_local
    · rw [Equiv.piCongrLeft'_symm_apply_apply, Equiv.piCongrLeft'_symm_apply_apply]
      exact hv
    · intro w hw
      obtain ⟨w, rfl⟩ := i.eV.symm.surjective w
      rw [Equiv.piCongrLeft'_symm_apply_apply, Equiv.piCongrLeft'_symm_apply_apply]
      apply hpa
      have h := (i.dir_iff (i.eV.symm w) (i.eV.symm a)).mpr hw
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    · intro u hu'
      obtain ⟨u, rfl⟩ := i.eU.symm.surjective u
      rw [Equiv.piCongrLeft'_symm_apply_apply, Equiv.piCongrLeft'_symm_apply_apply]
      apply hu
      have h := (i.uHasChild_iff (i.eU.symm u) (i.eV.symm a)).mpr hu'
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  pV_sum_one := by
    intro a o l
    rw [← M.pV_sum_one (i.eV.symm a) ((Equiv.piCongrLeft' D.Dom i.eV).symm o)
      ((Equiv.piCongrLeft' M.DomU i.eU).symm l)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hupd : (Equiv.piCongrLeft' D.Dom i.eV).symm (Function.update o a x) =
        Function.update ((Equiv.piCongrLeft' D.Dom i.eV).symm o) (i.eV.symm a) x := by
      funext v
      obtain ⟨b, rfl⟩ := i.eV.symm.surjective v
      rw [Equiv.piCongrLeft'_symm_apply_apply]
      by_cases hb : b = a
      · subst hb
        simp
      · rw [Function.update_of_ne hb, Function.update_of_ne (i.eV.symm.injective.ne hb),
          Equiv.piCongrLeft'_symm_apply_apply]
    rw [hupd]

variable (i : GraphIso G G') {D : ObsDomain V} (M : CausalModel G D)

theorem transportModel_Q {S : Finset V} {S' : Finset V'} (hS : SetCorr i.eV S S')
    (obs : ObsAssign D) :
    (transportModel i M).Q S' (Equiv.piCongrLeft' D.Dom i.eV obs) = M.Q S obs := by
  unfold CausalModel.Q
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft' M.DomU i.eU) _ _ (fun lat => ?_)
  show (∏ v ∈ S, M.pV v obs lat) * (∏ u : U, M.pU u (lat u)) =
    (∏ a ∈ S', M.pV (i.eV.symm a)
      ((Equiv.piCongrLeft' D.Dom i.eV).symm (Equiv.piCongrLeft' D.Dom i.eV obs))
      ((Equiv.piCongrLeft' M.DomU i.eU).symm (Equiv.piCongrLeft' M.DomU i.eU lat))) *
    (∏ u : U', M.pU (i.eU.symm u) (lat (i.eU.symm u)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  congr 1
  · exact Finset.prod_equiv i.eV (fun a => (hS a).symm) (fun a _ => by rw [Equiv.symm_apply_apply])
  · exact (Equiv.prod_comp i.eU.symm (fun u => M.pU u (lat u))).symm

theorem transportModel_QXY {X Y : Finset V} {X' Y' : Finset V'} (hX : SetCorr i.eV X X')
    (hY : SetCorr i.eV Y Y') (obs : ObsAssign D) :
    (transportModel i M).QXY X' Y' (Equiv.piCongrLeft' D.Dom i.eV obs) = M.QXY X Y obs := by
  unfold CausalModel.QXY
  symm
  refine Finset.sum_equiv (Equiv.piCongrLeft' D.Dom i.eV) (fun o => ?_) (fun o _ => ?_)
  · have hXY := (hX.union hY)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, AgreeOn]
    constructor
    · intro h a ha
      exact h (i.eV.symm a) ((hXY.mem_iff a).mp ha)
    · intro h v hv
      obtain ⟨a, rfl⟩ := i.eV.symm.surjective v
      exact h a ((hXY.mem_iff a).mpr hv)
  · exact (transportModel_Q i M hY.sdiff_univ o).symm

theorem transportModel_isPositive (hpos : M.IsPositive) : (transportModel i M).IsPositive := by
  intro o
  obtain ⟨o, rfl⟩ := (Equiv.piCongrLeft' D.Dom i.eV).surjective o
  unfold CausalModel.Pobs
  rw [transportModel_Q i M (S := Finset.univ) (fun a => by simp)]
  exact hpos o

/-! ### Relabelling invariance of `PGIdentifiable` -/

variable {i}

/-- **Relabelling invariance (one direction).** -/
theorem PGIdentifiable_of_iso (i : GraphIso G G') {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} {𝒟' : Finset (Finset V' × Finset V')} {X' Y' : Finset V'}
    (h𝒟 : ∀ p' ∈ 𝒟', ∃ p ∈ 𝒟, SetCorr i.eV p.1 p'.1 ∧ SetCorr i.eV p.2 p'.2)
    (hX : SetCorr i.eV X X') (hY : SetCorr i.eV Y Y')
    (h : PGIdentifiable G' 𝒟' X' Y') : PGIdentifiable G 𝒟 X Y := by
  intro D M₁ M₂ hp₁ hp₂ hagree obs
  have key := h (transportDom D i.eV) (transportModel i M₁) (transportModel i M₂)
    (transportModel_isPositive i M₁ hp₁) (transportModel_isPositive i M₂ hp₂) ?_
    (Equiv.piCongrLeft' D.Dom i.eV obs)
  · rwa [transportModel_QXY i M₁ hX hY, transportModel_QXY i M₂ hX hY] at key
  · intro p' hp' o
    obtain ⟨p, hp, h1, h2⟩ := h𝒟 p' hp'
    obtain ⟨o, rfl⟩ := (Equiv.piCongrLeft' D.Dom i.eV).surjective o
    rw [transportModel_QXY i M₁ h1 h2, transportModel_QXY i M₂ h1 h2]
    exact hagree p hp o

/-- **Relabelling invariance of partial-scope identifiability.** If `i : GraphIso G G'` and the
premise families, targets and intervention sets correspond under `i.eV`, then
`PGIdentifiable G' 𝒟' X' Y' ↔ PGIdentifiable G 𝒟 X Y`. -/
theorem PGIdentifiable_iff_of_iso (i : GraphIso G G') {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} {𝒟' : Finset (Finset V' × Finset V')} {X' Y' : Finset V'}
    (h𝒟 : ∀ p' ∈ 𝒟', ∃ p ∈ 𝒟, SetCorr i.eV p.1 p'.1 ∧ SetCorr i.eV p.2 p'.2)
    (h𝒟' : ∀ p ∈ 𝒟, ∃ p' ∈ 𝒟', SetCorr i.eV p.1 p'.1 ∧ SetCorr i.eV p.2 p'.2)
    (hX : SetCorr i.eV X X') (hY : SetCorr i.eV Y Y') :
    PGIdentifiable G' 𝒟' X' Y' ↔ PGIdentifiable G 𝒟 X Y :=
  ⟨PGIdentifiable_of_iso i h𝒟 hX hY,
    PGIdentifiable_of_iso i.symm
      (fun p hp => let ⟨p', hp', h1, h2⟩ := h𝒟' p hp; ⟨p', hp', h1.symm, h2.symm⟩)
      hX.symm hY.symm⟩

/-- **Relabelling invariance along `SemiMarkovianGraph.map`.** -/
theorem PGIdentifiable_map_iff (G : SemiMarkovianGraph V U) (eV : V ≃ V') (eU : U ≃ U')
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) :
    PGIdentifiable (G.map eV eU)
        (𝒟.image (fun p => (p.1.map eV.toEmbedding, p.2.map eV.toEmbedding)))
        (X.map eV.toEmbedding) (Y.map eV.toEmbedding) ↔
      PGIdentifiable G 𝒟 X Y := by
  refine PGIdentifiable_iff_of_iso (G.mapIso eV eU) (fun p' hp' => ?_)
    (fun p hp => ⟨_, Finset.mem_image_of_mem _ hp, SetCorr.map eV p.1, SetCorr.map eV p.2⟩)
    (SetCorr.map eV X) (SetCorr.map eV Y)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  exact ⟨p, hp, SetCorr.map eV p.1, SetCorr.map eV p.2⟩

end Transport

/-! ### Linear extensions of DAGs on `Fin n` -/

/-- Every DAG on `Fin n` has a linear extension. -/
theorem exists_linear_extension {n m : ℕ} (G : SemiMarkovianGraph (Fin n) (Fin m)) :
    ∃ σ : Fin n ≃ Fin n, ∀ u v, G.dir u v → σ u < σ v := by
  obtain ⟨L, hnd, hmem, hord⟩ := G.exists_topo_list Finset.univ
  have hall : ∀ x, x ∈ L := fun x => (hmem x).mpr (Finset.mem_univ x)
  let e : Fin L.length ≃ Fin n := List.Nodup.getEquivOfForallMemList L hnd hall
  have hlen : L.length = n := by simpa using Fintype.card_congr e
  have hget : ∀ u, L[(e.symm u).val] = u := by
    intro u
    simp [e]
  refine ⟨e.symm.trans (finCongr hlen), fun u v huv => ?_⟩
  rw [Fin.lt_def]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  refine hord _ _ (e.symm u).isLt (e.symm v).isLt ?_
  rw [hget, hget]
  exact huv

/-! ### Coding an arbitrary instance -/

section Coding

variable {n m : ℕ}

/-- Code of a vertex set relabelled by `σ`. -/
noncomputable def finsetCode (σ : Fin n ≃ Fin n) (s : Finset (Fin n)) : List ℕ :=
  s.toList.map (fun a => (σ a).val)

theorem setCorr_finsetCode (σ : Fin n ≃ Fin n) (s : Finset (Fin n)) :
    SetCorr σ s (codeFinset n (finsetCode σ s)) := by
  intro a
  simp [codeFinset, finsetCode, Fin.val_inj]

/-- Code of the directed edges relabelled by `σ`. -/
noncomputable def edgeCode (G : SemiMarkovianGraph (Fin n) (Fin m)) (σ : Fin n ≃ Fin n) : List (ℕ × ℕ) :=
  (Finset.univ.filter (fun p : Fin n × Fin n => G.dir p.1 p.2)).toList.map
    (fun p => ((σ p.1).val, (σ p.2).val))

/-- Code of the latents relabelled by `σ`: latent `u` becomes the pair of its children. -/
def latCode (G : SemiMarkovianGraph (Fin n) (Fin m)) (σ : Fin n ≃ Fin n) : List (ℕ × ℕ) :=
  (List.finRange m).map (fun u => ((σ (G.uChild₁ u)).val, (σ (G.uChild₂ u)).val))

theorem codeLatents_latCode (G : SemiMarkovianGraph (Fin n) (Fin m)) (σ : Fin n ≃ Fin n) :
    codeLatents n (latCode G σ) = latCode G σ := by
  unfold codeLatents
  rw [List.filter_eq_self]
  intro p hp
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
  simp only [decide_eq_true_eq]
  refine ⟨(σ _).isLt, (σ _).isLt, fun h => G.uChild_ne u (σ.injective (Fin.ext h))⟩

theorem length_codeLatents_latCode (G : SemiMarkovianGraph (Fin n) (Fin m))
    (σ : Fin n ≃ Fin n) : (codeLatents n (latCode G σ)).length = m := by
  rw [codeLatents_latCode]
  simp [latCode]

/-- Code of the premise family relabelled by `σ`. -/
noncomputable def premCode (σ : Fin n ≃ Fin n) (𝒟 : Finset (Finset (Fin n) × Finset (Fin n))) :
    List (List ℕ × List ℕ) :=
  𝒟.toList.map (fun p => (finsetCode σ p.1, finsetCode σ p.2))

/-- The code of an instance relabelled by `σ`. -/
noncomputable def instCode (I : PGInstance) (σ : Fin I.n ≃ Fin I.n) : PGCode :=
  (I.n, edgeCode I.G σ, latCode I.G σ, premCode σ I.𝒟, finsetCode σ I.X, finsetCode σ I.Y)

/-- If `σ` is a linear extension of `G`, then `G` is isomorphic to the coded graph. -/
noncomputable def codeGraphIso (G : SemiMarkovianGraph (Fin n) (Fin m)) (σ : Fin n ≃ Fin n)
    (hσ : ∀ u v, G.dir u v → σ u < σ v) :
    GraphIso G (codeGraph n (edgeCode G σ) (latCode G σ)) where
  eV := σ
  eU := finCongr (length_codeLatents_latCode G σ).symm
  dir_iff a b := by
    show (σ a).val < (σ b).val ∧ ((σ a).val, (σ b).val) ∈ edgeCode G σ ↔ G.dir a b
    constructor
    · rintro ⟨_, hmem⟩
      obtain ⟨⟨p₁, p₂⟩, hp, heq⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simpa using hp
    · intro h
      exact ⟨Fin.lt_def.mp (hσ a b h),
        List.mem_map.mpr ⟨(a, b), by simpa using h, rfl⟩⟩
  child₁ u := by
    apply Fin.ext
    show ((codeLatents n (latCode G σ))[(u : ℕ)]'(by
      rw [length_codeLatents_latCode]; exact u.isLt)).1 = _
    rw [List.getElem_of_eq (codeLatents_latCode G σ)]
    simp [latCode]
  child₂ u := by
    apply Fin.ext
    show ((codeLatents n (latCode G σ))[(u : ℕ)]'(by
      rw [length_codeLatents_latCode]; exact u.isLt)).2 = _
    rw [List.getElem_of_eq (codeLatents_latCode G σ)]
    simp [latCode]

end Coding

/-- Two instances are isomorphic: a graph isomorphism under which premises, targets and
intervention sets correspond. -/
def InstIso (I J : PGInstance) : Prop :=
  ∃ i : GraphIso I.G J.G,
    (∀ p' ∈ J.𝒟, ∃ p ∈ I.𝒟, SetCorr i.eV p.1 p'.1 ∧ SetCorr i.eV p.2 p'.2) ∧
    (∀ p ∈ I.𝒟, ∃ p' ∈ J.𝒟, SetCorr i.eV p.1 p'.1 ∧ SetCorr i.eV p.2 p'.2) ∧
    SetCorr i.eV I.X J.X ∧ SetCorr i.eV I.Y J.Y

/-- Identifiability is invariant under instance isomorphism. -/
theorem InstIso.PGIdentifiableInst_iff {I J : PGInstance} (h : InstIso I J) :
    PGIdentifiableInst J ↔ PGIdentifiableInst I := by
  obtain ⟨i, h𝒟, h𝒟', hX, hY⟩ := h
  exact PGIdentifiable_iff_of_iso i h𝒟 h𝒟' hX hY

/-- **Structural coverage:** every instance is isomorphic to the interpretation of a code. -/
theorem exists_code_iso (I : PGInstance) : ∃ c : PGCode, InstIso I c.toInstance := by
  obtain ⟨σ, hσ⟩ := exists_linear_extension I.G
  refine ⟨instCode I σ, codeGraphIso I.G σ hσ, ?_, ?_, setCorr_finsetCode σ I.X,
    setCorr_finsetCode σ I.Y⟩
  · intro p' hp'
    have hp'' : p' ∈ ((premCode σ I.𝒟).map
        (fun p => (codeFinset I.n p.1, codeFinset I.n p.2))).toFinset := hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp'')
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p, Finset.mem_toList.mp hp, setCorr_finsetCode σ p.1, setCorr_finsetCode σ p.2⟩
  · intro p hp
    refine ⟨(codeFinset I.n (finsetCode σ p.1), codeFinset I.n (finsetCode σ p.2)), ?_,
      setCorr_finsetCode σ p.1, setCorr_finsetCode σ p.2⟩
    exact List.mem_toFinset.mpr <|
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩, rfl⟩

/-- **Coverage up to identifiability, with the isomorphism (`exists_code_iso_iff`):** every
instance `I` has a code `c` whose interpretation is isomorphic to `I` (`InstIso`), hence with
equivalent identifiability. -/
theorem exists_code_iso_iff (I : PGInstance) :
    ∃ c : PGCode, InstIso I c.toInstance ∧ (PGIdentifiableCode c ↔ PGIdentifiableInst I) := by
  obtain ⟨c, h⟩ := exists_code_iso I
  exact ⟨c, h, h.PGIdentifiableInst_iff⟩

/-- **Coverage up to identifiability (`exists_code_iff`):** every partial-scope identifiability
instance has a code whose identifiability is equivalent to that of the instance.

On its own this statement is weak (it would follow from the existence of one identifiable and
one non-identifiable code); the coverage content is in `exists_code_iso` / `exists_code_iso_iff`,
where `c` is tied to `I` by an isomorphism. -/
theorem exists_code_iff (I : PGInstance) :
    ∃ c : PGCode, (PGIdentifiableCode c ↔ PGIdentifiableInst I) := by
  obtain ⟨c, _, h⟩ := exists_code_iso_iff I
  exact ⟨c, h⟩

/-! ### Corollaries: the code-level computability theorems speak about all instances

Each corollary has a version (`..._iso`) in which the code `c` is tied to the instance `I` by
`InstIso I c.toInstance`; without that conjunct the `∃ c` statements are weak (see
`exists_code_iff`). -/

/-- **`Π₁⁰` for all instances, with the isomorphism (relative to `T : TSOracle`):** every instance
`I` is isomorphic to the interpretation of a code `c`, and `I` is identifiable iff the single fixed
`Computable₂` checker `pgPi01Checker T` accepts `c` at every stage. -/
theorem pi01_all_instances_iso (T : TSOracle) :
    ∀ I : PGInstance, ∃ c : PGCode, InstIso I c.toInstance ∧
      (PGIdentifiableInst I ↔ ∀ k, pgPi01Checker T c k = true) := by
  intro I
  obtain ⟨c, hiso, hc⟩ := exists_code_iso_iff I
  exact ⟨c, hiso, hc.symm.trans (PGIdentifiableInst_iff_forall_checker T c)⟩

/-- **`Π₁⁰` for all instances (relative to `T : TSOracle`)**, in the requested form; see
`pi01_all_instances_iso` for the version tying `c` to `I`. -/
theorem pi01_all_instances (T : TSOracle) :
    ∀ I : PGInstance, ∃ c : PGCode,
      (PGIdentifiableInst I ↔ ∀ k, pgPi01Checker T c k = true) := by
  intro I
  obtain ⟨c, _, hc⟩ := pi01_all_instances_iso T I
  exact ⟨c, hc⟩

/-- A computable decider for `PGIdentifiableCode` decides every instance through a code
isomorphic to it. -/
theorem isDelta01_decides_all_instances_iso (h : IsDelta01 PGIdentifiableCode) :
    ∃ dec : PGCode → Bool, Computable dec ∧
      ∀ I : PGInstance, ∃ c : PGCode, InstIso I c.toInstance ∧
        (PGIdentifiableInst I ↔ dec c = true) := by
  obtain ⟨dec, hdec, hP⟩ := h
  refine ⟨dec, hdec, fun I => ?_⟩
  obtain ⟨c, hiso, hc⟩ := exists_code_iso_iff I
  exact ⟨c, hiso, hc.symm.trans (hP c)⟩

/-- Relative to `T`, a complete sound r.e. calculus `C` yields the computable decider
`dovetailPGDecide T C hcomp`, which decides every instance through a code isomorphic to it. -/
theorem complete_calculus_decides_all_instances_iso (T : TSOracle) (C : SoundRECalculus)
    (hcomp : C.Complete) :
    Computable (dovetailPGDecide T C hcomp) ∧
      ∀ I : PGInstance, ∃ c : PGCode, InstIso I c.toInstance ∧
        (PGIdentifiableInst I ↔ dovetailPGDecide T C hcomp c = true) := by
  refine ⟨dovetailPGDecide_computable T C hcomp, fun I => ?_⟩
  obtain ⟨c, hiso, hc⟩ := exists_code_iso_iff I
  exact ⟨c, hiso, hc.symm.trans (dovetail_decides_PGIdentifiableInst T C hcomp c)⟩

end TCCodeCoverage
end Causality
