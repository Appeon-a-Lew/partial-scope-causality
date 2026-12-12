import Causality.TCCompleteness
import Causality.Realisability

/-!
# The TC support invariant: cut, the DAG support lemma, the support bound and the σ = 1 reduction

Notation: an *atom* `(X, P)` stands for `Q(X, V \ P)`; the *CPT atom* of `w` is `({w}, {w})`, i.e. the
input `P_{V \ {w}}(w) = Q[{w}]` (on a Markovian DAG this is the table `P(w | pa w)`).

## Main results
* `TCDerivable.cut`: TC-derivability is transitive (substitution of derived atoms for inputs).
* `tcDerivable_of_cpts`: on a DAG (`U` empty), every atom `(X, P)` is TC-derivable from the CPT atoms
  of the vertices of `P` (HG with singleton moves, then R1).
* `support_iff` (**DAG support lemma**): for any family `𝒩` of inputs whose atoms read no table of
  `Z` (their canonical sets avoid `Z`) and which contains the CPT atoms outside `Z`,
  `TCDerivable (𝒟 ∪ 𝒩) ↔ TCDerivable (𝒟 ∪ cptInputs Z)`. So `cl_TC(C ∪ N_Z)` only depends on which
  CPTs are added; for a `T`-maximal closed `C` the admissible supports are exactly the supersets of
  `Miss(C)` and `σ = |Miss(C)|` (the lattice step is recorded in the report).
* `support_bound` (any graph): two positive models that agree on `𝒟` and on `Q[{w}]` for every
  `w ∉ Z` agree on every atom TC-derivable from `𝒟 ∪ cptInputs Z`.
* `sigma_one_pinned_iff`, `sigma_one_PGIdentifiable_iff` (**σ = 1 reduction with an explicit span
  condition**): on a DAG, if every CPT except that of `v` is TC-derivable from `𝒟`, then
  identifiability of any target `P_Y(X)` is equivalent to the explicit linear kernel condition on
  single-table directions `δ` of `v` (`TLoc`), at every positive model on every domain.
-/

open scoped BigOperators

namespace Causality
namespace TCSupport

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open GenericID GenericID.Criterion GenericID.Realisability

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U}

/-! ### Cut -/

/-- **Cut.** If the atom of every (disjoint) input of `𝒟'` is TC-derivable from `𝒟`, then every atom
TC-derivable from `𝒟'` is TC-derivable from `𝒟`. -/
theorem TCDerivable.cut {𝒟 𝒟' : Finset (Finset V × Finset V)}
    (h : ∀ p ∈ 𝒟', Disjoint p.1 p.2 → TCDerivable G 𝒟 p.1 (Finset.univ \ p.2))
    {X P : Finset V} (hd : TCDerivable G 𝒟' X P) : TCDerivable G 𝒟 X P := by
  induction hd with
  | input hp hdj => exact h _ hp hdj
  | empty P => exact TCDerivable.empty P
  | canon_down hXP _ ih => exact TCDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCDerivable.r2 C hXP hanc ih
  | r4 hdisj hlat h12 h21 _ _ ihT ih1 => exact TCDerivable.r4 hdisj hlat h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCDerivable.hg X 𝒥 hP ih hr

/-! ### Atoms from CPT atoms on a DAG -/

omit [Fintype U] [DecidableEq U] in
lemma compl_compl'' (P : Finset V) : Finset.univ \ (Finset.univ \ P) = P := by
  ext v; simp

/-- On a DAG, every atom `(X, P)` is TC-derivable from the CPT atoms `({w}, {w})`, `w ∈ P`. -/
theorem tcDerivable_of_cpts [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (hXP : X ⊆ P) (h : ∀ w ∈ P, TCDerivable G 𝒟 {w} {w}) : TCDerivable G 𝒟 X P := by
  classical
  let B : {w // w ∈ P} → Finset V := fun i => {i.val}
  have hP : BlockPartition G B := by
    refine ⟨?_, fun _ _ _ u => isEmptyElim u⟩
    intro i j hij
    exact Finset.disjoint_singleton.mpr (fun h => hij (Subtype.ext h))
  have hU : Finset.univ.biUnion B = P := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  have hgP := TCDerivable.hg (𝒟 := 𝒟) (S := B) P
    (Finset.univ.image (fun i => ({i} : Finset {w // w ∈ P}))) hP ?_
    (singleton_flip_path (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · rw [hU] at hgP
    exact TCDerivable.r1 Finset.Subset.rfl hXP hgP
  · intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    rw [hU, Finset.singleton_biUnion]
    have ho : openIdx G P P (B i) = B i := by
      ext v
      simp only [openIdx, Finset.mem_inter, Finset.mem_union, B, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl (h ▸ i.2)⟩⟩
    rw [ho]
    exact h i.val i.2

/-! ### The DAG support lemma -/

/-- The CPT inputs `P_{V \ {w}}(w)` of the vertices outside `Z`. -/
def cptInputs (Z : Finset V) : Finset (Finset V × Finset V) :=
  (Finset.univ \ Z).image (fun w => (({w} : Finset V), Finset.univ \ {w}))

lemma mem_cptInputs {Z : Finset V} {w : V} (hw : w ∉ Z) :
    (({w} : Finset V), Finset.univ \ {w}) ∈ cptInputs Z :=
  Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩

/-- The CPT atom of every `w ∉ Z` is derivable from `𝒟 ∪ cptInputs Z`. -/
lemma cpt_derivable {𝒟 : Finset (Finset V × Finset V)} {Z : Finset V} {w : V} (hw : w ∉ Z) :
    TCDerivable G (𝒟 ∪ cptInputs Z) {w} {w} := by
  have h := TCDerivable.input (G := G) (𝒟 := 𝒟 ∪ cptInputs Z)
    (p := (({w} : Finset V), Finset.univ \ {w})) (Finset.mem_union_right _ (mem_cptInputs hw))
    (by simp)
  simpa [compl_compl''] using h

/-- An input *reads no table of `Z`* if its canonical set `Anc_{G[V \ Y]}(X)` avoids `Z`. -/
def ReadsNone (G : SemiMarkovianGraph V U) (Z : Finset V) (p : Finset V × Finset V) : Prop :=
  Disjoint (G.ancIn (Finset.univ \ p.2) p.1) Z

/-- **DAG support lemma.** Let `𝒩` be any family of inputs reading no table of `Z` and containing the
CPT inputs outside `Z`. Then TC-derivability from `𝒟 ∪ 𝒩` and from `𝒟 ∪ cptInputs Z` coincide. -/
theorem support_iff [IsEmpty U] {𝒟 𝒩 : Finset (Finset V × Finset V)} {Z : Finset V}
    (h𝒩 : ∀ p ∈ 𝒩, ReadsNone G Z p) (hcpt : cptInputs Z ⊆ 𝒩) {X P : Finset V} :
    TCDerivable G (𝒟 ∪ 𝒩) X P ↔ TCDerivable G (𝒟 ∪ cptInputs Z) X P := by
  constructor
  · intro hd
    refine TCDerivable.cut (fun p hp hdisj => ?_) hd
    rcases Finset.mem_union.mp hp with hp | hp
    · exact TCDerivable.input (Finset.mem_union_left _ hp) hdisj
    · have hXV : p.1 ⊆ Finset.univ \ p.2 := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
      apply TCDerivable.canon_up hXV
      apply tcDerivable_of_cpts (G.subset_ancIn hXV)
      intro w hw
      exact cpt_derivable (fun hwZ => Finset.disjoint_left.mp (h𝒩 p hp) hw hwZ)
  · intro hd
    exact TCDerivable.mono (Finset.union_subset_union Finset.Subset.rfl hcpt) hd

/-- The CPT inputs outside `Z` read no table of `Z`. -/
lemma cptInputs_readsNone (Z : Finset V) : ∀ p ∈ cptInputs Z, ReadsNone G Z p := by
  intro p hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  have hwZ : w ∉ Z := (Finset.mem_sdiff.mp hw).2
  have hsub : G.ancIn (Finset.univ \ (Finset.univ \ {w})) {w} ⊆ {w} := by
    rw [compl_compl'']; exact G.ancIn_subset _ _
  exact Finset.disjoint_left.mpr (fun x hx hxZ => by
    rw [Finset.mem_singleton.mp (hsub hx)] at hxZ; exact hwZ hxZ)

/-! ### The support bound (any graph) -/

/-- **Support bound.** Two positive models agreeing on `𝒟` and on the CPT atoms `Q[{w}]` of all
`w ∉ Z` agree on every atom TC-derivable from `𝒟 ∪ cptInputs Z`. Hence a separating pair for a
target derivable from `𝒟 ∪ cptInputs Z` must change some `Q[{w}]` with `w ∉ Z` -- equivalently, the
set of changed tables is a TC-admissible support. -/
theorem support_bound {𝒟 : Finset (Finset V × Finset V)} {Z X P : Finset V} {D : ObsDomain V}
    (hd : TCDerivable G (𝒟 ∪ cptInputs Z) X P) (M₁ M₂ : CausalModel G D)
    (h₁ : M₁.IsPositive) (h₂ : M₂.IsPositive)
    (heq : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs)
    (hcpt : ∀ w, w ∉ Z → ∀ obs, M₁.Q {w} obs = M₂.Q {w} obs) :
    ∀ obs, M₁.QXY X (Finset.univ \ P) obs = M₂.QXY X (Finset.univ \ P) obs := by
  refine TCDerivable.sound hd D M₁ M₂ h₁ h₂ (fun p hp obs => ?_)
  rcases Finset.mem_union.mp hp with hp | hp
  · exact heq p hp obs
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    show M₁.QXY {w} (Finset.univ \ {w}) obs = M₂.QXY {w} (Finset.univ \ {w}) obs
    rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
    exact hcpt w (Finset.mem_sdiff.mp hw).2 obs

/-! ### The σ = 1 reduction: an explicit span condition -/

/-- If every CPT except that of `v` is TC-derivable, every cofactor `Q[cofSet {v} Y]` is
input-determined. -/
lemma inputDetermined_cofSet [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} (v : V)
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) (Y : Finset V) (D : ObsDomain V) :
    InputDetermined G D 𝒟 (fun M => M.Q (cofSet {v} Y)) := by
  intro M₁ M₂ h₁ h₂ heq
  have hnv : ∀ w ∈ cofSet {v} Y, w ≠ v := by
    intro w hw hwv
    subst hwv
    simp [cofSet, visPart] at hw
  have hd : TCDerivable G 𝒟 (cofSet {v} Y) (cofSet {v} Y) :=
    tcDerivable_of_cpts Finset.Subset.rfl (fun w hw => hcpt w (hnv w hw))
  funext obs
  have := TCDerivable.sound hd D M₁ M₂ h₁ h₂ heq obs
  rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this

/-- **σ = 1 reduction at a model.** On a DAG, if every CPT except that of `v` is TC-derivable from
`𝒟`, then the target `P_Y(X)` is pinned at a positive model `M₁` iff every single-table direction
`δ` of `v` (`TLoc`: local in `(v, pa v)`, zero sum over `v`) that annihilates all input coefficient
maps also annihilates the target's coefficient map. -/
theorem sigma_one_pinned_iff [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (v : V) (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {D : ObsDomain V}
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, TLoc G v δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} p.2)) {v} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} Y)) {v} X Y obs o'' * δ o'' = 0 :=
  pinned_iff_kernel_markov v hpos₁ (fun p _ => inputDetermined_cofSet v hcpt p.2 D)
    (inputDetermined_cofSet v hcpt Y D)

/-- **σ = 1 reduction.** On a DAG, if every CPT except that of `v` is TC-derivable from `𝒟`, then
`P_Y(X)` is p-g-identifiable iff the explicit single-table kernel (span) condition holds at every
positive model on every finite domain. Non-identifiability is therefore always witnessed by a single
exact perturbation of the table of `v`. -/
theorem sigma_one_PGIdentifiable_iff [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (v : V) (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) :
    PGIdentifiable G 𝒟 X Y ↔ ∀ (D : ObsDomain V) (M₁ : CausalModel G D), M₁.IsPositive →
      ∀ δ : ObsAssign D → ℝ, TLoc G v δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} p.2)) {v} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} Y)) {v} X Y obs o'' * δ o'' = 0 := by
  constructor
  · intro hid D M₁ hpos₁
    exact (sigma_one_pinned_iff v hcpt hpos₁).mp
      (fun M₂ hpos₂ heq obs => hid D M₁ M₂ hpos₁ hpos₂ heq obs)
  · intro hk D M₁ M₂ hpos₁ hpos₂ heq obs
    exact (sigma_one_pinned_iff v hcpt hpos₁).mpr (hk D M₁ hpos₁) M₂ hpos₂ heq obs

/-! ### Minimal supports of maximal pairs: `Miss(C)` -/

/-- The CPTs missing from the TC-closure of `𝒟`. -/
noncomputable def Miss (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) : Finset V :=
  by classical exact Finset.univ.filter (fun w => ¬ TCDerivable G 𝒟 {w} {w})

lemma mem_Miss {𝒟 : Finset (Finset V × Finset V)} {w : V} :
    w ∈ Miss G 𝒟 ↔ ¬ TCDerivable G 𝒟 {w} {w} := by
  classical
  unfold Miss
  simp

/-- **Admissible supports of a maximal pair (any graph).** Let `T = (X, P)` be non-derivable from
`𝒟`, and `𝒟` be `T`-maximal with respect to CPT atoms (adding any missing CPT atom makes `T`
derivable). Then `T` stays non-derivable after adding the CPT atoms outside `Z` iff
`Miss(𝒟) ⊆ Z`. So `Miss(𝒟)` is the unique minimal admissible support and `σ = |Miss(𝒟)|`
(with `support_iff`, the same holds for every family `N_Z` of atoms reading no table of `Z` on a
DAG). -/
theorem admissible_iff_Miss_subset {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (hT : ¬ TCDerivable G 𝒟 X P)
    (hmax : ∀ w, ¬ TCDerivable G 𝒟 {w} {w} →
      TCDerivable G (insert (({w} : Finset V), Finset.univ \ {w}) 𝒟) X P)
    (Z : Finset V) :
    ¬ TCDerivable G (𝒟 ∪ cptInputs Z) X P ↔ Miss G 𝒟 ⊆ Z := by
  constructor
  · intro hadm w hw
    by_contra hwZ
    apply hadm
    refine TCDerivable.mono ?_ (hmax w (mem_Miss.mp hw))
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_union_right _ (mem_cptInputs hwZ)
    · exact Finset.mem_union_left _ hq
  · intro hsub hd
    apply hT
    refine TCDerivable.cut (fun q hq hdisj => ?_) hd
    rcases Finset.mem_union.mp hq with hq | hq
    · exact TCDerivable.input hq hdisj
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hwZ : w ∉ Z := (Finset.mem_sdiff.mp hw).2
      have hder : TCDerivable G 𝒟 {w} {w} := by
        by_contra hn; exact hwZ (hsub (mem_Miss.mpr hn))
      show TCDerivable G 𝒟 {w} (Finset.univ \ (Finset.univ \ {w}))
      rw [compl_compl'']; exact hder

/-- **Every separating pair of a maximal pair changes every missing CPT (any graph).** Under the
hypotheses of `admissible_iff_Miss_subset`, two positive models that agree on `𝒟` but disagree on
the target atom differ in `Q[{w}]` for every `w ∈ Miss(𝒟)`. (On a DAG `Q[{w}]` is the table of
`w`; `signflip_separation_moves_all_roots` is the instance `Miss = {A, B, C}`.) -/
theorem separation_changes_Miss {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (hT : ¬ TCDerivable G 𝒟 X P)
    (hmax : ∀ w, ¬ TCDerivable G 𝒟 {w} {w} →
      TCDerivable G (insert (({w} : Finset V), Finset.univ \ {w}) 𝒟) X P)
    {D : ObsDomain V} (M₁ M₂ : CausalModel G D) (h₁ : M₁.IsPositive) (h₂ : M₂.IsPositive)
    (heq : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs)
    (hsep : ∃ obs, M₁.QXY X (Finset.univ \ P) obs ≠ M₂.QXY X (Finset.univ \ P) obs) :
    ∀ w ∈ Miss G 𝒟, ∃ obs, M₁.Q {w} obs ≠ M₂.Q {w} obs := by
  classical
  let Z : Finset V := Finset.univ.filter (fun w => ∃ obs, M₁.Q {w} obs ≠ M₂.Q {w} obs)
  have hadm : ¬ TCDerivable G (𝒟 ∪ cptInputs Z) X P := by
    intro hd
    obtain ⟨obs, hne⟩ := hsep
    apply hne
    refine support_bound hd M₁ M₂ h₁ h₂ heq (fun w hw o => ?_) obs
    by_contra hneq
    exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, o, hneq⟩)
  intro w hw
  have := (admissible_iff_Miss_subset hT hmax Z).mp hadm hw
  exact (Finset.mem_filter.mp this).2

/-! ### Bridges: transferring non-identifiability along TC derivations -/

/-- **Bridge (any graph).** If an atom `(X', P')` is not p-g-identifiable from `𝒟`, and it becomes
TC-derivable once the target `(X, P)` is added as an input, then the target is not p-g-identifiable
from `𝒟` either. -/
theorem not_PGIdentifiable_of_bridge {𝒟 : Finset (Finset V × Finset V)} {X P X' P' : Finset V}
    (hA : ¬ PGIdentifiable G 𝒟 X' (Finset.univ \ P'))
    (hd : TCDerivable G (insert (X, Finset.univ \ P) 𝒟) X' P') :
    ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  intro hT
  apply hA
  intro D M₁ M₂ h₁ h₂ heq obs
  refine TCDerivable.sound hd D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hT D M₁ M₂ h₁ h₂ heq o
  · exact heq q hq o

/-- **C-factor bridge (any graph).** If the c-factor `Q[S]` is not TC-derivable from `𝒟` but is
TC-derivable from `𝒟 ∪ {target}`, then the target is not p-g-identifiable from `𝒟` (by TC
completeness for c-factors, `tc_complete_cfactor`). For a `T`-maximal TC-closed family this
certifies the pair `(C, T)` as soon as `cl_TC(C ∪ {T})` contains a c-factor outside `C`; on the
4-node sweep this holds for 1,266 of the 2,517 Markovian σ = 1 maximal pairs. -/
theorem not_PGIdentifiable_of_cfactor_bridge {𝒟 : Finset (Finset V × Finset V)}
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) {X P S : Finset V}
    (hS : ¬ TCDerivable G 𝒟 S S) (hd : TCDerivable G (insert (X, Finset.univ \ P) 𝒟) S S) :
    ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) :=
  not_PGIdentifiable_of_bridge (fun h => hS ((tc_complete_cfactor hDisj).mp h)) hd

end TCSupport
end Causality
