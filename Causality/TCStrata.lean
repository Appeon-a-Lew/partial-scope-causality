import Causality.TCSigmaOneInduction
import Causality.FixedDomainQS

/-!
# Local-independence strata and the edge-deletion reduction of TC completeness

Write-up: `research/q5_strata_report.md`.

A *local-independence stratum* is a set of models in which some conditional table `θ_w` has an
extra independence structure. The strata of this file:

* `IndepOf M w a`: `θ_w` does not depend on the parent `a`. This is **edge deletion**: such a model
  *is* a model of `delEdge G a w` (`toDelModel`, with the same tables and hence the same queries).
* `EqSlice M w a Z`: the rows `x ∈ Z` of `θ_w` do not depend on `a` (*eq-slice*). Edge deletion is
  the case `Z = univ` (`eqSlice_univ_iff`).
* `ProdSlice M w A B`: `θ_w = f · g` with `f` independent of the parents in `B` and `g` independent
  of the parents in `A` (*multiplicative*, every slice of `θ_w(x | a, b)` has rank one:
  `ProdSlice.rank_one`). Edge deletion is the case `g = 1` (`prodSlice_of_indepOf`).

## Main results
* `PGIdentifiable_of_isDirSub`, `not_PGIdentifiable_of_isDirSub`: edge-deletion monotonicity of
  p-g-identifiability on all domains (from `FixedDomainQS.PGIdentifiableOn_of_subgraph`).
* `counterexample_descends`, `complete_of_edgeCritical` (**edge-deletion reduction**): a
  counterexample to TC completeness on `G` either is *edge-critical* (the target becomes
  TC-derivable after deleting any single edge) or restricts to a counterexample on `G − e`. So TC
  completeness on `G` follows from completeness on every `G − e` together with completeness on the
  edge-critical triples of `G`. Induction on the number of edges therefore reduces TC completeness
  to edge-critical triples.
* `tcDerivable_cfactor_of_isDirSub`: c-factor derivability survives edge deletion
  (`Miss_{G'} ⊆ Miss_G`), via `tc_complete_cfactor` in both graphs; so σ never grows.
* `complete_of_edgeCritical_all` (**induction on the number of edges**): for any fixed set `S` of
  free tables (σ = 1: `S = {v}`; `S = univ`: full TC), TC completeness on the edge-critical triples
  with `Miss ⊆ S` of every graph implies TC completeness on all triples with `Miss ⊆ S`.
* `sigma_one_openable_of_subgraph`: the openable class of `TCSigmaOneInduction` applied in a
  subgraph certifies non-identifiability in `G`.
* `toDelModel`, `delProj`, `eqSliceProj` (+ positivity): the strata are non-empty and positive.
  Every model whose table `θ_w` is strictly positive projects onto the deletion stratum and onto
  every eq-slice stratum with `Z ≠ univ`, preserving positivity and every other table.
* `not_PGIdentifiable_of_stratumWitness`: at σ = 1, a span failure at one positive model of any
  stratum is a non-identifiability certificate (`TCSupport.sigma_one_PGIdentifiable_iff`). This is
  how the exact stratum witnesses of the report are read.
-/

open scoped BigOperators

namespace Causality
namespace TCStrata

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open GenericID GenericID.Criterion GenericID.Realisability

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### 1. Directed subgraphs and single-edge deletion -/

section Subgraph

/-- `G'` is a directed subgraph of `G` (fewer directed edges, latent children inside those of `G`). -/
def IsDirSub (G' G : SemiMarkovianGraph V U) : Prop :=
  (∀ a b, G'.dir a b → G.dir a b) ∧ (∀ u w, G'.uHasChild u w → G.uHasChild u w)

/-- `G` with the directed edge `a → b` deleted (same latents). -/
def delEdge (G : SemiMarkovianGraph V U) (a b : V) : SemiMarkovianGraph V U where
  dir x y := G.dir x y ∧ ¬ (x = a ∧ y = b)
  decDir x y := @instDecidableAnd _ _ (G.decDir x y) inferInstance
  uChild₁ := G.uChild₁
  uChild₂ := G.uChild₂
  uChild_ne := G.uChild_ne
  acyclic v h := G.acyclic v (by
    have hlift : ∀ x y, Relation.TransGen (fun p q => G.dir p q ∧ ¬ (p = a ∧ q = b)) x y →
        Relation.TransGen G.dir x y := by
      intro x y hxy
      induction hxy with
      | single h' => exact Relation.TransGen.single h'.1
      | tail _ h' ih => exact Relation.TransGen.tail ih h'.1
    exact hlift v v h)

variable {G : SemiMarkovianGraph V U}

lemma delEdge_dir {a b x y : V} : (delEdge G a b).dir x y ↔ G.dir x y ∧ ¬ (x = a ∧ y = b) :=
  Iff.rfl

lemma delEdge_isDirSub (a b : V) : IsDirSub (delEdge G a b) G :=
  ⟨fun _ _ h => h.1, fun _ _ h => h⟩

lemma isDirSub_refl : IsDirSub G G := ⟨fun _ _ h => h, fun _ _ h => h⟩

lemma IsDirSub.trans {G₁ G₂ G₃ : SemiMarkovianGraph V U} (h₁ : IsDirSub G₁ G₂)
    (h₂ : IsDirSub G₂ G₃) : IsDirSub G₁ G₃ :=
  ⟨fun a b h => h₂.1 a b (h₁.1 a b h), fun u w h => h₂.2 u w (h₁.2 u w h)⟩

/-- **Edge-deletion monotonicity (all domains).** Identifiability in `G` implies identifiability in
every directed subgraph. -/
theorem PGIdentifiable_of_isDirSub {G' : SemiMarkovianGraph V U} (hs : IsDirSub G' G)
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hid : PGIdentifiable G 𝒟 X Y) : PGIdentifiable G' 𝒟 X Y :=
  fun D => FixedDomainQS.PGIdentifiableOn_of_subgraph hs.1 hs.2 (hid D)

/-- Contrapositive: non-identifiability in a subgraph (= on its stratum of models of `G`) implies
non-identifiability in `G`. -/
theorem not_PGIdentifiable_of_isDirSub {G' : SemiMarkovianGraph V U} (hs : IsDirSub G' G)
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hn : ¬ PGIdentifiable G' 𝒟 X Y) : ¬ PGIdentifiable G 𝒟 X Y :=
  fun hid => hn (PGIdentifiable_of_isDirSub hs hid)

end Subgraph

/-! ### 2. The edge-deletion reduction of TC completeness -/

section Reduction

variable {G : SemiMarkovianGraph V U}

/-- TC completeness on `G` for the triples of a class `Cls`: a non-derivable target of the class is
not p-g-identifiable. -/
def TCCompleteFor (G : SemiMarkovianGraph V U)
    (Cls : Finset (Finset V × Finset V) → Finset V → Finset V → Prop) : Prop :=
  ∀ 𝒟 X P, (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P → Cls 𝒟 X P →
    ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P)

/-- Full TC completeness on `G`. -/
def TCComplete (G : SemiMarkovianGraph V U) : Prop := TCCompleteFor G (fun _ _ _ => True)

/-- A triple is **edge-critical** if the target becomes TC-derivable after deleting any single
directed edge. -/
def EdgeCritical (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X P : Finset V) : Prop :=
  ∀ a b, G.dir a b → TCDerivable (delEdge G a b) 𝒟 X P

/-- **Descent of counterexamples.** An identifiable, non-derivable target is either edge-critical,
or stays identifiable and non-derivable after deleting some edge. -/
theorem counterexample_descends {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (hid : PGIdentifiable G 𝒟 X (Finset.univ \ P)) :
    EdgeCritical G 𝒟 X P ∨ ∃ a b, G.dir a b ∧ PGIdentifiable (delEdge G a b) 𝒟 X (Finset.univ \ P) ∧
      ¬ TCDerivable (delEdge G a b) 𝒟 X P := by
  classical
  by_cases hc : EdgeCritical G 𝒟 X P
  · exact Or.inl hc
  · right
    simp only [EdgeCritical, not_forall] at hc
    obtain ⟨a, b, hab, hnd⟩ := hc
    exact ⟨a, b, hab, PGIdentifiable_of_isDirSub (delEdge_isDirSub a b) hid, hnd⟩

/-- **Non-identifiability through a subgraph.** If TC is complete in a subgraph `G'` for this
triple and the target is still non-derivable there, the target is not identifiable in `G`. -/
theorem not_PGIdentifiable_of_sub_complete {G' : SemiMarkovianGraph V U} (hs : IsDirSub G' G)
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (hc' : ¬ TCDerivable G' 𝒟 X P → ¬ PGIdentifiable G' 𝒟 X (Finset.univ \ P))
    (hT' : ¬ TCDerivable G' 𝒟 X P) : ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) :=
  not_PGIdentifiable_of_isDirSub hs (hc' hT')

/-- **Edge-deletion reduction (class form).** Let `Cls'` be the classes on the subgraphs. If every
non-critical triple of `Cls` lies, after deleting a witnessing edge, in the class on which TC is
complete there, and TC is complete on the edge-critical triples of `Cls` in `G`, then TC is complete
on `Cls` in `G`. -/
theorem completeFor_of_edgeCritical
    {Cls : Finset (Finset V × Finset V) → Finset V → Finset V → Prop}
    {Cls' : V → V → Finset (Finset V × Finset V) → Finset V → Finset V → Prop}
    (hsub : ∀ a b, G.dir a b → TCCompleteFor (delEdge G a b) (Cls' a b))
    (htrans : ∀ 𝒟 X P a b, Cls 𝒟 X P → G.dir a b → ¬ TCDerivable (delEdge G a b) 𝒟 X P →
      Cls' a b 𝒟 X P)
    (hcrit : ∀ 𝒟 X P, (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P → Cls 𝒟 X P → EdgeCritical G 𝒟 X P →
      ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P)) :
    TCCompleteFor G Cls := by
  classical
  intro 𝒟 X P hDisj hXP hcls hnd hid
  rcases counterexample_descends hid with hc | ⟨a, b, hab, hid', hnd'⟩
  · exact hcrit 𝒟 X P hDisj hXP hcls hc hnd hid
  · exact hsub a b hab 𝒟 X P hDisj hXP (htrans 𝒟 X P a b hcls hab hnd') hnd' hid'

/-- **Edge-deletion reduction (full form).** TC completeness on `G` follows from TC completeness on
every `G − e` and on the edge-critical triples of `G`. By induction on the number of directed
edges, TC completeness reduces to edge-critical triples. -/
theorem complete_of_edgeCritical
    (hsub : ∀ a b, G.dir a b → TCComplete (delEdge G a b))
    (hcrit : ∀ 𝒟 X P, (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P → EdgeCritical G 𝒟 X P →
      ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P)) :
    TCComplete G :=
  completeFor_of_edgeCritical (Cls' := fun _ _ _ _ _ => True) hsub (fun _ _ _ _ _ _ _ _ => trivial)
    (fun 𝒟 X P hD hXP _ hc hnd => hcrit 𝒟 X P hD hXP hc hnd)

/-- **σ = 1 openable class in a subgraph.** The hypotheses of
`TCSigmaOneInduction.sigma_one_complete_openable`, checked in a directed subgraph `G'`, certify
non-identifiability in `G`. -/
theorem sigma_one_openable_of_subgraph [IsEmpty U] {G' : SemiMarkovianGraph V U} (hs : IsDirSub G' G)
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (v : V)
    (hcpt : ∀ w, w ≠ v → TCDerivable G' 𝒟 {w} {w}) {X P : Finset V} (hXP : X ⊆ P) (hvX : v ∈ X)
    (hOC : ∀ p ∈ P, G'.dir p v → p ∉ X → ∀ E ∈ 𝒟, p ∉ E.1 → p ∉ E.2 →
      TCDerivable G' 𝒟 (insert p E.1) (Finset.univ \ E.2))
    (hT : ¬ TCDerivable G' 𝒟 X P) : ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) :=
  not_PGIdentifiable_of_isDirSub hs
    (TCSigmaOneInduction.sigma_one_complete_openable hDisj v hcpt hXP hvX hOC hT)

/-- **C-factor derivability survives edge deletion** (via c-factor completeness in both graphs):
`Miss_{G'}(𝒟) ⊆ Miss_G(𝒟)` for every directed subgraph, so σ cannot grow under edge deletion. -/
theorem tcDerivable_cfactor_of_isDirSub {G' : SemiMarkovianGraph V U} (hs : IsDirSub G' G)
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) {S : Finset V}
    (h : TCDerivable G 𝒟 S S) : TCDerivable G' 𝒟 S S :=
  (tc_complete_cfactor hDisj).mp (PGIdentifiable_of_isDirSub hs ((tc_complete_cfactor hDisj).mpr h))

/-- The number of directed edges. -/
noncomputable def edgeCount (G : SemiMarkovianGraph V U) : ℕ :=
  (Finset.univ.filter (fun ab : V × V => G.dir ab.1 ab.2)).card

lemma edgeCount_delEdge_lt {a b : V} (hab : G.dir a b) : edgeCount (delEdge G a b) < edgeCount G := by
  classical
  unfold edgeCount
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (fun e he => ?_)).mpr ⟨(a, b), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hab
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => h.2 ⟨rfl, rfl⟩

/-- **TC completeness reduces to edge-critical triples (induction on the number of edges).**
Fix a set `S` of free tables (σ = |S|; σ = 1 is `S = {v}`). If TC is complete on the edge-critical
triples with `Miss ⊆ S` of *every* graph, then it is complete on all triples with `Miss ⊆ S` of every
graph. The class `Miss ⊆ S` is preserved by edge deletion (`tcDerivable_cfactor_of_isDirSub`). -/
theorem complete_of_edgeCritical_all (S : Finset V)
    (hcrit : ∀ (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X P : Finset V),
      (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P → (∀ w, w ∉ S → TCDerivable G 𝒟 {w} {w}) →
      EdgeCritical G 𝒟 X P → ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P)) :
    ∀ (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X P : Finset V),
      (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P → (∀ w, w ∉ S → TCDerivable G 𝒟 {w} {w}) →
      ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  intro G
  induction hn : edgeCount G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    intro 𝒟 X P hD hXP hS hnd hid
    rcases counterexample_descends hid with hc | ⟨a, b, hab, hid', hnd'⟩
    · exact hcrit G 𝒟 X P hD hXP hS hc hnd hid
    · exact ih _ (hn ▸ edgeCount_delEdge_lt hab) (delEdge G a b) rfl 𝒟 X P hD hXP
        (fun w hw => tcDerivable_cfactor_of_isDirSub (delEdge_isDirSub a b) hD (hS w hw)) hnd' hid'

end Reduction

/-! ### 3. Local-independence strata of models -/

section Strata

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- **Deletion stratum.** `θ_w` does not depend on the value of `a`. -/
def IndepOf (M : CausalModel G D) (w a : V) : Prop :=
  ∀ (obs : ObsAssign D) (x : D.Dom a) (lat : ∀ u, M.DomU u),
    M.pV w (Function.update obs a x) lat = M.pV w obs lat

/-- **Eq-slice stratum.** The rows `x ∈ Z` of `θ_w` do not depend on the value of `a`. -/
def EqSlice (M : CausalModel G D) (w a : V) (Z : Set (D.Dom w)) : Prop :=
  ∀ (obs : ObsAssign D) (x : D.Dom a) (lat : ∀ u, M.DomU u), obs w ∈ Z →
    M.pV w (Function.update obs a x) lat = M.pV w obs lat

/-- **Product (rank-one slice) stratum.** `θ_w = f · g`, `f` independent of the parents in `B`, `g`
independent of the parents in `A`. -/
def ProdSlice (M : CausalModel G D) (w : V) (A B : Finset V) : Prop :=
  ∃ f g : ObsAssign D → (∀ u, M.DomU u) → ℝ,
    (∀ obs lat, M.pV w obs lat = f obs lat * g obs lat) ∧
    (∀ obs lat, ∀ b ∈ B, ∀ x : D.Dom b, f (Function.update obs b x) lat = f obs lat) ∧
    (∀ obs lat, ∀ a ∈ A, ∀ x : D.Dom a, g (Function.update obs a x) lat = g obs lat)

/-- Edge deletion is the eq-slice with `Z = univ`. -/
theorem eqSlice_univ_iff (M : CausalModel G D) (w a : V) :
    EqSlice M w a Set.univ ↔ IndepOf M w a :=
  ⟨fun h obs x lat => h obs x lat (Set.mem_univ _), fun h obs x lat _ => h obs x lat⟩

theorem EqSlice.mono {M : CausalModel G D} {w a : V} {Z Z' : Set (D.Dom w)} (h : EqSlice M w a Z)
    (hZ : Z' ⊆ Z) : EqSlice M w a Z' :=
  fun obs x lat hz => h obs x lat (hZ hz)

theorem eqSlice_of_indepOf {M : CausalModel G D} {w a : V} (h : IndepOf M w a) (Z : Set (D.Dom w)) :
    EqSlice M w a Z :=
  ((eqSlice_univ_iff M w a).mpr h).mono (Set.subset_univ Z)

/-- Edge deletion is the product stratum with `g = 1`. -/
theorem prodSlice_of_indepOf {M : CausalModel G D} {w b : V} (h : IndepOf M w b) (A : Finset V) :
    ProdSlice M w A {b} := by
  refine ⟨fun obs lat => M.pV w obs lat, fun _ _ => 1, fun obs lat => by ring, ?_, ?_⟩
  · intro obs lat b' hb' x
    obtain rfl := Finset.mem_singleton.mp hb'
    exact h obs x lat
  · intro _ _ _ _ _
    rfl

/-- On the product stratum with one parent on each side, every slice has rank one: all `2 × 2`
minors of `(a, b) ↦ θ_w(x | a, b, rest)` vanish. -/
theorem ProdSlice.rank_one {M : CausalModel G D} {w a b : V} (hab : a ≠ b)
    (h : ProdSlice M w {a} {b}) (obs : ObsAssign D) (lat : ∀ u, M.DomU u)
    (a₁ a₂ : D.Dom a) (b₁ b₂ : D.Dom b) :
    M.pV w (Function.update (Function.update obs a a₁) b b₁) lat *
        M.pV w (Function.update (Function.update obs a a₂) b b₂) lat =
      M.pV w (Function.update (Function.update obs a a₁) b b₂) lat *
        M.pV w (Function.update (Function.update obs a a₂) b b₁) lat := by
  obtain ⟨f, g, hfg, hf, hg⟩ := h
  have hfb : ∀ (o : ObsAssign D) (y : D.Dom b), f (Function.update o b y) lat = f o lat :=
    fun o y => hf o lat b (Finset.mem_singleton_self b) y
  have hga : ∀ (o : ObsAssign D) (y : D.Dom a), g (Function.update o a y) lat = g o lat :=
    fun o y => hg o lat a (Finset.mem_singleton_self a) y
  have hcomm : ∀ (y : D.Dom a) (z : D.Dom b),
      Function.update (Function.update obs a y) b z = Function.update (Function.update obs b z) a y :=
    fun y z => Function.update_comm hab.symm z y obs |>.symm
  simp only [hfg, hfb]
  have hg' : ∀ (y : D.Dom a) (z : D.Dom b),
      g (Function.update (Function.update obs a y) b z) lat = g (Function.update obs b z) lat := by
    intro y z
    rw [hcomm y z, hga]
  simp only [hg']
  ring

/-- A model of `G` on the deletion stratum of `a → w` *is* a model of `G − (a → w)`: same tables. -/
def toDelModel (M : CausalModel G D) {w a : V} (haw : a ≠ w) (h : IndepOf M w a) :
    CausalModel (delEdge G a w) D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV := M.pV
  pV_nonneg := M.pV_nonneg
  pV_local v o₁ o₂ l₁ l₂ hv hpa hl := by
    by_cases hvw : v = w
    · subst hvw
      have h₁ : M.pV v o₁ l₁ = M.pV v (Function.update o₁ a (o₂ a)) l₁ := (h o₁ (o₂ a) l₁).symm
      rw [h₁]
      refine M.pV_local v _ o₂ l₁ l₂ ?_ ?_ hl
      · rw [Function.update_of_ne (Ne.symm haw)]
        exact hv
      · intro x hx
        by_cases hxa : x = a
        · subst hxa
          simp
        · rw [Function.update_of_ne hxa]
          exact hpa x ⟨hx, fun hh => hxa hh.1⟩
    · exact M.pV_local v o₁ o₂ l₁ l₂ hv (fun x hx => hpa x ⟨hx, fun hh => hvw hh.2⟩) hl
  pV_sum_one := M.pV_sum_one

/-- The deleted model has the same queries. -/
theorem toDelModel_QXY (M : CausalModel G D) {w a : V} (haw : a ≠ w) (h : IndepOf M w a)
    (X Y : Finset V) (obs : ObsAssign D) : (toDelModel M haw h).QXY X Y obs = M.QXY X Y obs :=
  rfl

theorem toDelModel_isPositive (M : CausalModel G D) {w a : V} (haw : a ≠ w) (h : IndepOf M w a)
    (hpos : M.IsPositive) : (toDelModel M haw h).IsPositive :=
  hpos

/-! #### Projections onto the strata (non-emptiness and positivity) -/

/-- **Deletion projection.** Replace `θ_w(· | pa)` by its slice at `a = a₀`. -/
noncomputable def delProj (M : CausalModel G D) (w a : V) (haw : a ≠ w) (a₀ : D.Dom a) :
    CausalModel G D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV v obs lat := if v = w then M.pV w (Function.update obs a a₀) lat else M.pV v obs lat
  pV_nonneg v obs lat := by
    split_ifs
    · exact M.pV_nonneg _ _ _
    · exact M.pV_nonneg _ _ _
  pV_local v o₁ o₂ l₁ l₂ hv hpa hl := by
    by_cases hvw : v = w
    · subst hvw
      simp only [ite_true]
      refine M.pV_local v _ _ l₁ l₂ ?_ ?_ hl
      · rw [Function.update_of_ne (Ne.symm haw), Function.update_of_ne (Ne.symm haw)]
        exact hv
      · intro x hx
        by_cases hxa : x = a
        · subst hxa
          simp
        · rw [Function.update_of_ne hxa, Function.update_of_ne hxa]
          exact hpa x hx
    · simp only [hvw, ite_false]
      exact M.pV_local v o₁ o₂ l₁ l₂ hv hpa hl
  pV_sum_one v obs lat := by
    by_cases hvw : v = w
    · subst hvw
      simp only [ite_true]
      have : ∀ val : D.Dom v, Function.update (Function.update obs v val) a a₀ =
          Function.update (Function.update obs a a₀) v val :=
        fun val => Function.update_comm (Ne.symm haw) val a₀ obs
      simp only [this]
      exact M.pV_sum_one v _ lat
    · simp only [hvw, ite_false]
      exact M.pV_sum_one v obs lat

theorem delProj_indepOf (M : CausalModel G D) (w a : V) (haw : a ≠ w) (a₀ : D.Dom a) :
    IndepOf (delProj M w a haw a₀) w a := by
  intro obs x lat
  show (if w = w then M.pV w (Function.update (Function.update obs a x) a a₀) lat else _) =
    (if w = w then M.pV w (Function.update obs a a₀) lat else _)
  simp

theorem delProj_pV_ne (M : CausalModel G D) {w a : V} (haw : a ≠ w) (a₀ : D.Dom a) {v : V}
    (hv : v ≠ w) (obs : ObsAssign D) (lat : ∀ u, M.DomU u) :
    (delProj M w a haw a₀).pV v obs lat = M.pV v obs lat := by
  show (if v = w then _ else M.pV v obs lat) = M.pV v obs lat
  simp [hv]

/-- Positivity is preserved when `θ_w` is strictly positive. -/
theorem delProj_isPositive (M : CausalModel G D) {w a : V} (haw : a ≠ w) (a₀ : D.Dom a)
    (hpos : M.IsPositive) (hw : ∀ obs lat, 0 < M.pV w obs lat) :
    (delProj M w a haw a₀).IsPositive := by
  classical
  intro obs
  have h := hpos obs
  unfold Pobs Q at h ⊢
  obtain ⟨lat, hlat⟩ : ∃ lat : (∀ u, M.DomU u),
      0 < (∏ v ∈ Finset.univ, M.pV v obs lat) * ∏ u : U, M.pU u (lat u) := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    exact absurd h (not_lt.mpr (Finset.sum_nonpos (fun l _ => hne l)))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun lat : (∀ u, M.DomU u) =>
    (∏ v ∈ Finset.univ, (delProj M w a haw a₀).pV v obs lat) *
      ∏ u : U, (delProj M w a haw a₀).pU u (lat u))
    (fun l _ => mul_nonneg (Finset.prod_nonneg fun v _ => (delProj M w a haw a₀).pV_nonneg v obs l)
      (Finset.prod_nonneg fun u _ => (delProj M w a haw a₀).pU_nonneg u (l u)))
    (Finset.mem_univ lat))
  have hpU : 0 < ∏ u : U, M.pU u (lat u) := by
    rcases lt_or_eq_of_le (Finset.prod_nonneg fun u _ => M.pU_nonneg u (lat u)) with hh | hh
    · exact hh
    · rw [← hh, mul_zero] at hlat
      exact absurd hlat (lt_irrefl 0)
  have hpV : ∀ v, 0 < M.pV v obs lat := by
    intro v
    rcases lt_or_eq_of_le (M.pV_nonneg v obs lat) with hh | hh
    · exact hh
    · exfalso
      have : ∏ v ∈ Finset.univ, M.pV v obs lat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) hh.symm
      rw [this, zero_mul] at hlat
      exact lt_irrefl 0 hlat
  refine mul_pos (Finset.prod_pos fun v _ => ?_) hpU
  by_cases hvw : v = w
  · subst hvw
    show 0 < (if v = v then M.pV v (Function.update obs a a₀) lat else _)
    simp only [ite_true]
    exact hw _ _
  · rw [delProj_pV_ne M haw a₀ hvw]
    exact hpV v

end Strata

/-! ### 4. Eq-slice projection -/

section EqSliceProj

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- The mass of the rows `Z` of `θ_w` at `obs`. -/
noncomputable def zMass (M : CausalModel G D) (w : V) (Z : Finset (D.Dom w)) (obs : ObsAssign D)
    (lat : ∀ u, M.DomU u) : ℝ :=
  ∑ x ∈ Z, M.pV w (Function.update obs w x) lat

lemma zMass_update_self (M : CausalModel G D) (w : V) (Z : Finset (D.Dom w)) (obs : ObsAssign D)
    (val : D.Dom w) (lat : ∀ u, M.DomU u) :
    zMass M w Z (Function.update obs w val) lat = zMass M w Z obs lat := by
  unfold zMass
  simp

lemma zMass_lt_one (M : CausalModel G D) (w : V) (Z : Finset (D.Dom w)) {z : D.Dom w} (hz : z ∉ Z)
    (hw : ∀ obs lat, 0 < M.pV w obs lat) (obs : ObsAssign D) (lat : ∀ u, M.DomU u) :
    zMass M w Z obs lat < 1 := by
  classical
  have hsum := M.pV_sum_one w obs lat
  have hsplit : ∑ x, M.pV w (Function.update obs w x) lat =
      zMass M w Z obs lat + ∑ x ∈ Finset.univ \ Z, M.pV w (Function.update obs w x) lat := by
    unfold zMass
    rw [← Finset.sum_add_sum_compl Z]
    congr 1
  have hrest : 0 < ∑ x ∈ Finset.univ \ Z, M.pV w (Function.update obs w x) lat :=
    Finset.sum_pos (fun x _ => hw _ _) ⟨z, by simp [hz]⟩
  linarith

/-- **Eq-slice projection.** The rows `x ∈ Z` of `θ_w` are copied from the slice `a = a₀`; the other
rows are rescaled to keep the column sums. -/
noncomputable def eqSliceTab (M : CausalModel G D) (w a : V) (a₀ : D.Dom a) (Z : Finset (D.Dom w))
    (obs : ObsAssign D) (lat : ∀ u, M.DomU u) : ℝ :=
  if obs w ∈ Z then M.pV w (Function.update obs a a₀) lat
  else M.pV w obs lat * ((1 - zMass M w Z (Function.update obs a a₀) lat) /
    (1 - zMass M w Z obs lat))

lemma eqSliceTab_nonneg (M : CausalModel G D) (w a : V) (a₀ : D.Dom a) (Z : Finset (D.Dom w))
    {z : D.Dom w} (hz : z ∉ Z) (hw : ∀ obs lat, 0 < M.pV w obs lat) (obs : ObsAssign D)
    (lat : ∀ u, M.DomU u) : 0 < eqSliceTab M w a a₀ Z obs lat := by
  unfold eqSliceTab
  split_ifs
  · exact hw _ _
  · have h1 := zMass_lt_one M w Z hz hw (Function.update obs a a₀) lat
    have h2 := zMass_lt_one M w Z hz hw obs lat
    exact mul_pos (hw _ _) (div_pos (by linarith) (by linarith))

/-- The eq-slice projection as a model of `G`. Requires `a ≠ w`, a value `z ∉ Z` and a strictly
positive `θ_w`. -/
noncomputable def eqSliceProj (M : CausalModel G D) (w a : V) (haw : a ≠ w) (a₀ : D.Dom a)
    (Z : Finset (D.Dom w)) {z : D.Dom w} (hz : z ∉ Z) (hw : ∀ obs lat, 0 < M.pV w obs lat) :
    CausalModel G D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV v obs lat := if v = w then eqSliceTab M w a a₀ Z obs lat else M.pV v obs lat
  pV_nonneg v obs lat := by
    split_ifs
    · exact (eqSliceTab_nonneg M w a a₀ Z hz hw obs lat).le
    · exact M.pV_nonneg _ _ _
  pV_local v o₁ o₂ l₁ l₂ hv hpa hl := by
    by_cases hvw : v = w
    · subst hvw
      simp only [ite_true]
      have hloc : ∀ (q₁ q₂ : ObsAssign D), q₁ v = q₂ v → (∀ x, G.dir x v → q₁ x = q₂ x) →
          M.pV v q₁ l₁ = M.pV v q₂ l₂ := fun q₁ q₂ h1 h2 => M.pV_local v q₁ q₂ l₁ l₂ h1 h2 hl
      have hupd : ∀ x, G.dir x v → Function.update o₁ a a₀ x = Function.update o₂ a a₀ x := by
        intro x hx
        by_cases hxa : x = a
        · subst hxa; simp
        · rw [Function.update_of_ne hxa, Function.update_of_ne hxa]; exact hpa x hx
      have hupdv : Function.update o₁ a a₀ v = Function.update o₂ a a₀ v := by
        rw [Function.update_of_ne (Ne.symm haw), Function.update_of_ne (Ne.symm haw)]; exact hv
      have hz' : ∀ (q₁ q₂ : ObsAssign D), (∀ x, G.dir x v → q₁ x = q₂ x) →
          zMass M v Z q₁ l₁ = zMass M v Z q₂ l₂ := by
        intro q₁ q₂ h2
        unfold zMass
        refine Finset.sum_congr rfl (fun x _ => hloc _ _ (by simp) (fun y hy => ?_))
        have hyv : y ≠ v := fun h => not_dir_self G v (h ▸ hy)
        rw [Function.update_of_ne hyv, Function.update_of_ne hyv]
        exact h2 y hy
      unfold eqSliceTab
      rw [hv]
      split_ifs
      · exact hloc _ _ hupdv hupd
      · rw [hloc o₁ o₂ hv hpa, hz' _ _ hupd, hz' o₁ o₂ hpa]
    · simp only [hvw, ite_false]
      exact M.pV_local v o₁ o₂ l₁ l₂ hv hpa hl
  pV_sum_one v obs lat := by
    classical
    by_cases hvw : v = w
    · subst hvw
      simp only [ite_true]
      unfold eqSliceTab
      simp only [Function.update_self]
      have hcomm : ∀ val : D.Dom v, Function.update (Function.update obs v val) a a₀ =
          Function.update (Function.update obs a a₀) v val :=
        fun val => Function.update_comm (Ne.symm haw) val a₀ obs
      simp only [hcomm, zMass_update_self]
      set s := zMass M v Z obs lat
      set s₀ := zMass M v Z (Function.update obs a a₀) lat
      have hs : s < 1 := zMass_lt_one M v Z hz hw obs lat
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun val => val ∈ Z)]
      have h1 : ∑ x ∈ Finset.univ.filter (fun val => val ∈ Z),
          (if x ∈ Z then M.pV v (Function.update (Function.update obs a a₀) v x) lat
            else M.pV v (Function.update obs v x) lat * ((1 - s₀) / (1 - s))) = s₀ := by
        rw [Finset.sum_congr rfl (fun x hx => ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_filter.mp hx).2))]
        unfold s₀ zMass
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp
      have hall := M.pV_sum_one v obs lat
      have hsplit : ∑ x ∈ Finset.univ.filter (fun val => val ∉ Z), M.pV v (Function.update obs v x) lat
          = 1 - s := by
        rw [← hall, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun val => val ∈ Z)]
        unfold s zMass
        have : ∑ x ∈ Finset.univ.filter (fun val => val ∈ Z), M.pV v (Function.update obs v x) lat =
            ∑ x ∈ Z, M.pV v (Function.update obs v x) lat := by
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext x; simp
        rw [this]; ring
      have h2 : ∑ x ∈ Finset.univ.filter (fun val => val ∉ Z),
          (if x ∈ Z then M.pV v (Function.update (Function.update obs a a₀) v x) lat
            else M.pV v (Function.update obs v x) lat * ((1 - s₀) / (1 - s))) = 1 - s₀ := by
        rw [Finset.sum_congr rfl (fun x hx => ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_filter.mp hx).2)),
          ← Finset.sum_mul, hsplit]
        field_simp [ne_of_gt (sub_pos.mpr hs)]
      rw [h1, h2]; ring
    · simp only [hvw, ite_false]
      exact M.pV_sum_one v obs lat

theorem eqSliceProj_eqSlice (M : CausalModel G D) (w a : V) (haw : a ≠ w) (a₀ : D.Dom a)
    (Z : Finset (D.Dom w)) {z : D.Dom w} (hz : z ∉ Z) (hw : ∀ obs lat, 0 < M.pV w obs lat) :
    EqSlice (eqSliceProj M w a haw a₀ Z hz hw) w a (↑Z : Set (D.Dom w)) := by
  intro obs x lat hobs
  have hobs' : Function.update obs a x w ∈ Z := by
    rw [Function.update_of_ne (Ne.symm haw)]; exact hobs
  show (if w = w then eqSliceTab M w a a₀ Z (Function.update obs a x) lat else _) =
    (if w = w then eqSliceTab M w a a₀ Z obs lat else _)
  simp only [ite_true]
  unfold eqSliceTab
  rw [ite_eq_left_of_eq_true _ _ (eq_true hobs'), ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_coe.mp hobs)),
    Function.update_idem]

theorem eqSliceProj_pV_ne (M : CausalModel G D) {w a : V} (haw : a ≠ w) (a₀ : D.Dom a)
    (Z : Finset (D.Dom w)) {z : D.Dom w} (hz : z ∉ Z) (hw : ∀ obs lat, 0 < M.pV w obs lat)
    {v : V} (hv : v ≠ w) (obs : ObsAssign D) (lat : ∀ u, M.DomU u) :
    (eqSliceProj M w a haw a₀ Z hz hw).pV v obs lat = M.pV v obs lat := by
  show (if v = w then _ else M.pV v obs lat) = M.pV v obs lat
  simp [hv]

/-- The eq-slice projection keeps positivity. -/
theorem eqSliceProj_isPositive (M : CausalModel G D) {w a : V} (haw : a ≠ w) (a₀ : D.Dom a)
    (Z : Finset (D.Dom w)) {z : D.Dom w} (hz : z ∉ Z) (hw : ∀ obs lat, 0 < M.pV w obs lat)
    (hpos : M.IsPositive) : (eqSliceProj M w a haw a₀ Z hz hw).IsPositive := by
  classical
  intro obs
  have h := hpos obs
  unfold Pobs Q at h ⊢
  obtain ⟨lat, hlat⟩ : ∃ lat : (∀ u, M.DomU u),
      0 < (∏ v ∈ Finset.univ, M.pV v obs lat) * ∏ u : U, M.pU u (lat u) := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    exact absurd h (not_lt.mpr (Finset.sum_nonpos (fun l _ => hne l)))
  set M' := eqSliceProj M w a haw a₀ Z hz hw
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun lat : (∀ u, M.DomU u) =>
    (∏ v ∈ Finset.univ, M'.pV v obs lat) * ∏ u : U, M'.pU u (lat u))
    (fun l _ => mul_nonneg (Finset.prod_nonneg fun v _ => M'.pV_nonneg v obs l)
      (Finset.prod_nonneg fun u _ => M'.pU_nonneg u (l u)))
    (Finset.mem_univ lat))
  have hpU : 0 < ∏ u : U, M.pU u (lat u) := by
    rcases lt_or_eq_of_le (Finset.prod_nonneg fun u _ => M.pU_nonneg u (lat u)) with hh | hh
    · exact hh
    · rw [← hh, mul_zero] at hlat
      exact absurd hlat (lt_irrefl 0)
  have hpV : ∀ v, 0 < M.pV v obs lat := by
    intro v
    rcases lt_or_eq_of_le (M.pV_nonneg v obs lat) with hh | hh
    · exact hh
    · exfalso
      have : ∏ v ∈ Finset.univ, M.pV v obs lat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) hh.symm
      rw [this, zero_mul] at hlat
      exact lt_irrefl 0 hlat
  refine mul_pos (Finset.prod_pos fun v _ => ?_) hpU
  by_cases hvw : v = w
  · subst hvw
    show 0 < (if v = v then eqSliceTab M v a a₀ Z obs lat else _)
    simp only [ite_true]
    exact eqSliceTab_nonneg M v a a₀ Z hz hw obs lat
  · rw [eqSliceProj_pV_ne M haw a₀ Z hz hw hvw]
    exact hpV v

end EqSliceProj

/-! ### 5. σ = 1: stratum witnesses -/

section Witness

variable {G : SemiMarkovianGraph V U}

/-- A **σ = 1 stratum witness** for the target `P_Y(X)` at the free table `v`: a positive model in
the stratum `Str` and a single-table direction of `v` that kills every input coefficient map and
moves the target. -/
def StratumWitness (G : SemiMarkovianGraph V U) (Str : ∀ D : ObsDomain V, CausalModel G D → Prop)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) (v : V) : Prop :=
  ∃ (D : ObsDomain V) (M : CausalModel G D), Str D M ∧ M.IsPositive ∧
    ∃ δ : ObsAssign D → ℝ, TLoc G v δ ∧
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M.Q (cofSet {v} p.2)) {v} p.1 p.2 obs o'' * δ o'' = 0) ∧
      ∃ obs, ∑ o'', cfCoef (M.Q (cofSet {v} Y)) {v} X Y obs o'' * δ o'' ≠ 0

/-- At σ = 1 a stratum witness certifies non-identifiability (any stratum). -/
theorem not_PGIdentifiable_of_stratumWitness [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (v : V) (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w})
    {Str : ∀ D : ObsDomain V, CausalModel G D → Prop} (hw : StratumWitness G Str 𝒟 X Y v) :
    ¬ PGIdentifiable G 𝒟 X Y := by
  intro hid
  obtain ⟨D, M, -, hpos, δ, hδ, hin, obs, hout⟩ := hw
  exact hout ((TCSupport.sigma_one_PGIdentifiable_iff v hcpt).mp hid D M hpos δ hδ hin obs)

/-- At σ = 1, identifiability is equivalent to the absence of witnesses on the *trivial* stratum;
so "non-identifiable ⟹ witness on some stratum" holds with the trivial stratum. Conjecture S of the
report asks for a witness on a *proper* local-independence stratum, which is the content tested. -/
theorem not_PGIdentifiable_iff_stratumWitness_univ [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (v : V) (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) :
    ¬ PGIdentifiable G 𝒟 X Y ↔ StratumWitness G (fun _ _ => True) 𝒟 X Y v := by
  classical
  constructor
  · intro hn
    by_contra hw
    apply hn
    refine (TCSupport.sigma_one_PGIdentifiable_iff v hcpt).mpr ?_
    intro D M hpos δ hδ hin obs
    by_contra hne
    exact hw ⟨D, M, trivial, hpos, δ, hδ, hin, obs, hne⟩
  · exact not_PGIdentifiable_of_stratumWitness v hcpt

end Witness

end TCStrata
end Causality
