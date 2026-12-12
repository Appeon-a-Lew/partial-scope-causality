import Causality.TCHorn
import Causality.TCCrossingCore
import Causality.TCSigmaOne

/-!
# σ = 1 at a free table `v`: the opening reduction and the induction on summed parents

Write-up: `research/q5_sigma1_induction.md`.

Setting (σ = 1): every CPT except that of `v` is TC-derivable from `𝒟`. By
`TCSupport.sigma_one_PGIdentifiable_iff`, identifiability of a target is the kernel condition on
single-table directions `δ` of `v`. For a query `P_Y(X)` with `v ∉ Y` the coefficient map is
`o'' ↦ [o'' agrees with obs on X ∪ Y] · Q[cofSet](o'')`, so a parent `p` of `v` is *fixed* in the query
(`p ∈ X ∪ Y`: its value is pinned by the row) or *summed* (`p ∉ X ∪ Y`).

## Main results
* `PGIdentifiable_insert_of_opening` (**Lemma O, opening**): let `p` be a parent of `v`. Suppose every
  input `(X_E, Y_E) ∈ 𝒟` that sums `p` has an identifiable *opening* `P_{Y_E}(X_E ∪ {p})`. Then for
  every target `P_Y(X)` that sums `p`, identifiability of `P_Y(X)` implies identifiability of
  `P_Y(X ∪ {p})`. (The converse is soundness of R1.) Proof: slice a kernel direction `δ` to one value
  of `p`. Inputs that fix `p` only see one slice. Inputs that sum `p` are sums of their openings over
  `p`, and the openings are killed by every kernel direction.
* `sigma_one_complete_of_opening` (**induction on the summed parents of the target**): on a DAG with
  σ = 1 at `v`, let the target atom `(X, P)` have `v ∈ X`. Suppose every parent `p` of `v` summed in
  the target satisfies the opening condition with TC-derivable openings. Then the target is either
  TC-derivable or not p-g-identifiable. Base case: `TCHorn.sigma_one_complete_openParents`. Step:
  Lemma O plus R1.
* `sigma_one_complete_openable`: the same without the induction counter.
* `opening_of_not_reads`: inputs whose opening reads no table of `v` satisfy the opening condition
  automatically.
* `solvable_of_finite` (**finite character of linear solvability**): an infinite linear system, each
  equation having finitely many unknowns, is solvable iff every finite subsystem is.
  `localSpan_of_finite` is its coefficient-locality form: a target is a combination
  `t(s) = Σ_i μ_i(key_i s) W_i(s)`, with each coefficient depending only on its family's fixed
  coordinates, on the whole (possibly continuous) position space iff it is one on every finite set of
  points. With the realisation glue of the write-up (§2.3, paper), this is the exact, all-strata
  elimination of one grown parent. It needs neither minors nor genericity.
* `crossing_separation` (L2 with κ only *orthogonal* to the fixed-status rows, spanning not
  assumed): if the reduced target is not in the span of the reduced summed rows, some direction
  kills every fixed-status row and every summed row and moves the target.
-/

open scoped BigOperators

namespace Causality
namespace TCSigmaOneInduction

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open GenericID GenericID.Criterion GenericID.Realisability

section Opening

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U}

/-- The slice of a direction `δ` at the value `a` of `p` (zero on the other values). -/
noncomputable def sliceDir {D : ObsDomain V} (p : V) (a : D.Dom p) (δ : ObsAssign D → ℝ) :
    ObsAssign D → ℝ :=
  fun o => if o p = a then δ o else 0

lemma tLoc_sliceDir {D : ObsDomain V} {v p : V} (hp : G.dir p v) (a : D.Dom p)
    {δ : ObsAssign D → ℝ} (hδ : TLoc G v δ) : TLoc G v (sliceDir p a δ) := by
  have hpv : p ≠ v := fun h => not_dir_self G v (h ▸ hp)
  refine ⟨fun o₁ o₂ hv hpa => ?_, fun o => ?_⟩
  · have hpp : o₁ p = o₂ p := hpa p hp
    simp only [sliceDir, hpp, hδ.1 o₁ o₂ hv hpa]
  · simp only [sliceDir, Function.update_of_ne hpv]
    split_ifs
    · exact hδ.2 o
    · simp

/-- A coefficient of a query that fixes `p` vanishes off the slice `o'' p = obs p`. -/
lemma cfCoef_slice {D : ObsDomain V} (F : ObsAssign D → ℝ) {v p : V} (hpv : p ≠ v)
    {X Y : Finset V} (hp : p ∈ X ∪ Y) (obs o'' : ObsAssign D)
    (h : cfCoef F {v} X Y obs o'' ≠ 0) : o'' p = obs p := by
  unfold cfCoef at h
  obtain ⟨o', ho', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hA : AgreeOn (X ∪ Y) o' obs := (Finset.mem_filter.mp ho').2
  by_cases hB : AgreeOn (Finset.univ \ ({v} \ visPart {v} Y)) o'' o'
  · have hpW : p ∈ Finset.univ \ ({v} \ visPart {v} Y) := by
      simp [hpv]
    rw [hB p hpW]
    exact hA p hp
  · exact absurd (by simp only [hB, ↓reduceIte]) hne

omit [Fintype V] in
lemma agreeOn_insert_update {D : ObsDomain V} {S : Finset V} {p : V} (hp : p ∉ S) (a : D.Dom p)
    (o obs : ObsAssign D) :
    AgreeOn (insert p S) o (Function.update obs p a) ↔ (AgreeOn S o obs ∧ o p = a) := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_, ?_⟩
    · have hwp : w ≠ p := fun e => hp (e ▸ hw)
      rw [h w (Finset.mem_insert_of_mem hw), Function.update_of_ne hwp]
    · rw [h p (Finset.mem_insert_self p S), Function.update_self]
  · rintro ⟨h, hpa⟩ w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [Function.update_self, hpa]
    · have hwp : w ≠ p := fun e => hp (e ▸ hw)
      rw [Function.update_of_ne hwp, h w hw]

/-- **Opening a summed parent in a coefficient map.** If the query sums `p`, its coefficient
restricted to the slice `o'' p = a` is the coefficient of the opened query `P_Y(X ∪ {p})` at the
row `obs[p := a]`. -/
lemma cfCoef_open {D : ObsDomain V} (F : ObsAssign D → ℝ) {v p : V} (hpv : p ≠ v)
    {X Y : Finset V} (hpX : p ∉ X) (hpY : p ∉ Y) (a : D.Dom p) (obs o'' : ObsAssign D) :
    (if o'' p = a then cfCoef F {v} X Y obs o'' else 0) =
      cfCoef F {v} (insert p X) Y (Function.update obs p a) o'' := by
  classical
  have hpXY : p ∉ X ∪ Y := by simp [hpX, hpY]
  have hpW : p ∈ Finset.univ \ ({v} \ visPart {v} Y) := by simp [hpv]
  unfold cfCoef
  rw [Finset.sum_filter, Finset.sum_filter]
  have hins : insert p X ∪ Y = insert p (X ∪ Y) := Finset.insert_union p X Y
  split_ifs with ho
  · apply Finset.sum_congr rfl
    intro o' _
    by_cases hB : AgreeOn (Finset.univ \ ({v} \ visPart {v} Y)) o'' o'
    · have hop : o' p = a := by rw [← hB p hpW]; exact ho
      have hiff : AgreeOn (insert p X ∪ Y) o' (Function.update obs p a) ↔ AgreeOn (X ∪ Y) o' obs := by
        rw [hins, agreeOn_insert_update hpXY]
        exact ⟨fun h => h.1, fun h => ⟨h, hop⟩⟩
      by_cases hA : AgreeOn (X ∪ Y) o' obs
      · simp only [hA, hiff.mpr hA, ↓reduceIte]
      · have hA' : ¬ AgreeOn (insert p X ∪ Y) o' (Function.update obs p a) := fun h => hA (hiff.mp h)
        simp only [hA, hA', ↓reduceIte]
    · simp [hB]
  · symm
    apply Finset.sum_eq_zero
    intro o' _
    by_cases hA : AgreeOn (insert p X ∪ Y) o' (Function.update obs p a)
    · simp only [hA, ↓reduceIte]
      have hop : o' p = a := by
        rw [hins, agreeOn_insert_update hpXY] at hA; exact hA.2
      by_cases hB : AgreeOn (Finset.univ \ ({v} \ visPart {v} Y)) o'' o'
      · exact absurd (by rw [hB p hpW]; exact hop) ho
      · simp only [hB, ↓reduceIte]
    · simp only [hA, ↓reduceIte]

/-- The coefficient functional of `P_Y(X)` (with cofactor of model `M`) applied to a direction `δ`. -/
noncomputable def coefFun {D : ObsDomain V} (M : CausalModel G D) (v : V) (X Y : Finset V)
    (δ : ObsAssign D → ℝ) (obs : ObsAssign D) : ℝ :=
  ∑ o'', cfCoef (M.Q (cofSet {v} Y)) {v} X Y obs o'' * δ o''

lemma coefFun_slice_fixed {D : ObsDomain V} (M : CausalModel G D) {v p : V} (hpv : p ≠ v)
    {X Y : Finset V} (hp : p ∈ X ∪ Y) (a : D.Dom p) (δ : ObsAssign D → ℝ) (obs : ObsAssign D) :
    coefFun M v X Y (sliceDir p a δ) obs = if obs p = a then coefFun M v X Y δ obs else 0 := by
  unfold coefFun
  by_cases hoa : obs p = a
  · simp only [hoa, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro o'' _
    by_cases hc : cfCoef (M.Q (cofSet {v} Y)) {v} X Y obs o'' = 0
    · simp [hc]
    · have hs := cfCoef_slice (M.Q (cofSet {v} Y)) hpv hp obs o'' hc
      simp only [sliceDir, hs, hoa, ↓reduceIte]
  · simp only [hoa, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro o'' _
    by_cases hc : cfCoef (M.Q (cofSet {v} Y)) {v} X Y obs o'' = 0
    · simp [hc]
    · have hs := cfCoef_slice (M.Q (cofSet {v} Y)) hpv hp obs o'' hc
      simp only [sliceDir, hs, hoa, ↓reduceIte, mul_zero]

lemma coefFun_slice_summed {D : ObsDomain V} (M : CausalModel G D) {v p : V} (hpv : p ≠ v)
    {X Y : Finset V} (hpX : p ∉ X) (hpY : p ∉ Y) (a : D.Dom p) (δ : ObsAssign D → ℝ)
    (obs : ObsAssign D) :
    coefFun M v X Y (sliceDir p a δ) obs = coefFun M v (insert p X) Y δ (Function.update obs p a) := by
  unfold coefFun
  apply Finset.sum_congr rfl
  intro o'' _
  rw [← cfCoef_open (M.Q (cofSet {v} Y)) hpv hpX hpY a obs o'']
  simp only [sliceDir]
  split_ifs <;> simp

/-- **Lemma O (opening).** σ = 1 at `v` on a DAG, `p` a parent of `v`. If every input that sums
`p` has an identifiable opening `P_{Y_E}(X_E ∪ {p})`, then for every target summing `p`,
identifiability of `P_Y(X)` implies identifiability of `P_Y(X ∪ {p})`. -/
theorem PGIdentifiable_insert_of_opening [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    (v p : V) (hp : G.dir p v) (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w})
    (hOC : ∀ E ∈ 𝒟, p ∉ E.1 → p ∉ E.2 → PGIdentifiable G 𝒟 (insert p E.1) E.2)
    {X Y : Finset V} (hpX : p ∉ X) (hpY : p ∉ Y) (hid : PGIdentifiable G 𝒟 X Y) :
    PGIdentifiable G 𝒟 (insert p X) Y := by
  have hpv : p ≠ v := fun h => not_dir_self G v (h ▸ hp)
  rw [TCSupport.sigma_one_PGIdentifiable_iff v hcpt] at hid ⊢
  intro D M hpos δ hδ hin obs
  set a : D.Dom p := obs p
  have hδ' : TLoc G v (sliceDir p a δ) := tLoc_sliceDir hp a hδ
  have hin' : ∀ E ∈ 𝒟, ∀ o, coefFun M v E.1 E.2 (sliceDir p a δ) o = 0 := by
    intro E hE o
    by_cases hfix : p ∈ E.1 ∪ E.2
    · rw [coefFun_slice_fixed M hpv hfix a δ o]
      split_ifs
      · exact hin E hE o
      · rfl
    · have hp1 : p ∉ E.1 := fun h => hfix (Finset.mem_union_left _ h)
      have hp2 : p ∉ E.2 := fun h => hfix (Finset.mem_union_right _ h)
      rw [coefFun_slice_summed M hpv hp1 hp2 a δ o]
      have hE' := (TCSupport.sigma_one_PGIdentifiable_iff (X := insert p E.1) (Y := E.2) v hcpt).mp
        (hOC E hE hp1 hp2)
      exact hE' D M hpos δ hδ hin (Function.update o p a)
  have h := hid D M hpos (sliceDir p a δ) hδ' hin' obs
  have e := coefFun_slice_summed M hpv hpX hpY a δ obs
  rw [Function.update_eq_self] at e
  unfold coefFun at e
  rw [← e]
  exact h

/-- Inputs whose opening reads no table of `v` satisfy the opening condition with a TC derivation. -/
theorem opening_of_not_reads [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} (v p : V)
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {E : Finset V × Finset V}
    (hdisj : Disjoint E.1 E.2) (hp2 : p ∉ E.2)
    (hv : v ∉ G.ancIn (Finset.univ \ E.2) (insert p E.1)) :
    TCDerivable G 𝒟 (insert p E.1) (Finset.univ \ E.2) := by
  have hsub : insert p E.1 ⊆ Finset.univ \ E.2 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp [hp2]
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hw⟩
  exact TCIdentity.tcDerivable_of_not_reads v hcpt hsub hv

/-- **σ = 1 completeness by opening summed parents.** On a DAG with every CPT except `v`'s
TC-derivable, let the target atom `(X, P)` have `v ∈ X`. Suppose every parent `p` of `v` that the
target sums (`p ∈ P \ X`) satisfies the opening condition: every input summing `p` has a
TC-derivable opening. If the target is not TC-derivable, it is not p-g-identifiable. -/
theorem sigma_one_complete_of_opening [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (v : V) (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) :
    ∀ (n : ℕ) {X P : Finset V}, ((P.filter (fun w => G.dir w v)) \ X).card = n → X ⊆ P →
      v ∈ X →
      (∀ p ∈ P, G.dir p v → p ∉ X → ∀ E ∈ 𝒟, p ∉ E.1 → p ∉ E.2 →
        TCDerivable G 𝒟 (insert p E.1) (Finset.univ \ E.2)) →
      ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  classical
  intro n
  induction n with
  | zero =>
    intro X P hn hXP hvX _ hT
    apply TCHorn.sigma_one_complete_openParents hDisj v hcpt hXP hvX _ hT
    intro w hwP hw
    by_contra hwX
    have : w ∈ (P.filter (fun w => G.dir w v)) \ X := by simp [hwP, hw, hwX]
    rw [Finset.card_eq_zero.mp hn] at this
    simp at this
  | succ n ih =>
    intro X P hn hXP hvX hOC hT
    obtain ⟨p, hp⟩ : ((P.filter (fun w => G.dir w v)) \ X).Nonempty := by
      rw [← Finset.card_pos, hn]; omega
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hp
    obtain ⟨⟨hpP, hpv⟩, hpX⟩ := hp
    have hX'P : insert p X ⊆ P := Finset.insert_subset hpP hXP
    have hT' : ¬ TCDerivable G 𝒟 (insert p X) P :=
      fun h => hT (TCDerivable.r1 hX'P (Finset.subset_insert p X) h)
    have hcard : ((P.filter (fun w => G.dir w v)) \ insert p X).card = n := by
      have hsub : (P.filter (fun w => G.dir w v)) \ insert p X =
          ((P.filter (fun w => G.dir w v)) \ X).erase p := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hsub, Finset.card_erase_of_mem (by simp [hpP, hpv, hpX]), hn]; rfl
    have hOC' : ∀ q ∈ P, G.dir q v → q ∉ insert p X → ∀ E ∈ 𝒟, q ∉ E.1 → q ∉ E.2 →
        TCDerivable G 𝒟 (insert q E.1) (Finset.univ \ E.2) :=
      fun q hq hqv hqX => hOC q hq hqv (fun h => hqX (Finset.mem_insert_of_mem h))
    have hnot := ih hcard hX'P (Finset.mem_insert_of_mem hvX) hOC' hT'
    intro hid
    apply hnot
    apply PGIdentifiable_insert_of_opening v p hpv hcpt _ hpX (by simp [hpP]) hid
    intro E hE hp1 hp2
    have := TCDerivable.sound (hOC p hpP hpv hpX E hE hp1 hp2)
    rwa [compl_compl'] at this

/-- **Theorem 3.2, user form** (no induction counter). -/
theorem sigma_one_complete_openable [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (v : V) (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w})
    {X P : Finset V} (hXP : X ⊆ P) (hvX : v ∈ X)
    (hOC : ∀ p ∈ P, G.dir p v → p ∉ X → ∀ E ∈ 𝒟, p ∉ E.1 → p ∉ E.2 →
      TCDerivable G 𝒟 (insert p E.1) (Finset.univ \ E.2))
    (hT : ¬ TCDerivable G 𝒟 X P) : ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) :=
  sigma_one_complete_of_opening hDisj v hcpt _ rfl hXP hvX hOC hT

end Opening

/-! ### Finite character: the exact, all-strata one-parent elimination -/

section FiniteCharacter

/-- **Finite character of linear solvability.** A system of linear equations
`Σ_u a_j(u) x_u = b_j` (`j ∈ J`, arbitrary index sets, each equation with finitely many unknowns) is
solvable iff every finite subsystem is. (If `(0, 1)` were in the span of the `(a_j, b_j)`, a finite
subsystem would be inconsistent; otherwise a linear functional separating `(0, 1)` from that span
gives a solution.) -/
theorem solvable_of_finite {J W : Type} (a : J → W →₀ ℝ) (b : J → ℝ)
    (h : ∀ S : Finset J, ∃ x : W → ℝ, ∀ j ∈ S, Finsupp.linearCombination ℝ x (a j) = b j) :
    ∃ x : W → ℝ, ∀ j, Finsupp.linearCombination ℝ x (a j) = b j := by
  classical
  set Sub : Submodule ℝ ((W →₀ ℝ) × ℝ) := Submodule.span ℝ (Set.range fun j => (a j, b j))
    with hSub
  have hnot : ((0 : W →₀ ℝ), (1 : ℝ)) ∉ Sub := by
    intro hmem
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    obtain ⟨x, hx⟩ := h c.support
    let L : ((W →₀ ℝ) × ℝ) →ₗ[ℝ] ℝ :=
      (Finsupp.linearCombination ℝ x).comp (LinearMap.fst ℝ _ _) - LinearMap.snd ℝ _ _
    have h1 : L ((0 : W →₀ ℝ), (1 : ℝ)) = -1 := by simp [L]
    have h2 : L (c.sum fun i r => r • (a i, b i)) = 0 := by
      rw [map_finsuppSum]
      apply Finset.sum_eq_zero
      intro j hj
      simp [L, hx j hj]
    rw [hc] at h2
    linarith
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hker : ∀ j, f (a j, b j) = 0 := by
    intro j
    have : f (a j, b j) ∈ Sub.map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
    rw [hmap] at this
    exact (Submodule.mem_bot ℝ).mp this
  set r := f ((0 : W →₀ ℝ), (1 : ℝ)) with hr
  refine ⟨fun u => - f (Finsupp.single u 1, 0) / r, fun j => ?_⟩
  have hlin : ∀ g : W →₀ ℝ, Finsupp.linearCombination ℝ (fun u => - f (Finsupp.single u 1, 0) / r) g
      = - f (g, 0) / r := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero =>
      have e : ((0 : W →₀ ℝ), (0 : ℝ)) = 0 := rfl
      rw [map_zero, e, map_zero]; simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂]
      have e : (g₁ + g₂, (0 : ℝ)) = (g₁, 0) + (g₂, 0) := by simp
      rw [e, map_add]; ring
    | single u c =>
      rw [Finsupp.linearCombination_single, smul_eq_mul]
      have e : (Finsupp.single u c, (0 : ℝ)) = c • (Finsupp.single u 1, (0 : ℝ)) := by simp
      rw [e, map_smul, smul_eq_mul]; ring
  rw [hlin]
  have hsplit : (a j, b j) = (a j, 0) + b j • ((0 : W →₀ ℝ), (1 : ℝ)) := by simp
  have hj := hker j
  rw [hsplit, map_add, map_smul, smul_eq_mul, ← hr] at hj
  field_simp
  linarith

/-- **Coefficient-locality form (the generalized problem on a position space).** Rows `W_i` with
coefficients `μ_i` that may depend only on the *key* of their family (the positions of its fixed
coordinates). A target is such a combination on the whole position space `Ω` (finite or continuous
coordinates) iff it is one on every finite set of positions. For one grown parent `p` this says that
identifiability for every realisation of `dom p` (finitely many column points) is equivalent to the
existence of global coefficients for the `p`-summed rows and position-dependent ones for the
`p`-fixed rows, *on every stratum* (write-up §2, Theorem 2.3). -/
theorem localSpan_of_finite {Ω ι : Type} [Fintype ι] {K : ι → Type} (key : (i : ι) → Ω → K i)
    (Wt : ι → Ω → ℝ) (t : Ω → ℝ)
    (h : ∀ S : Finset Ω, ∃ μ : (i : ι) → K i → ℝ, ∀ s ∈ S, t s = ∑ i, μ i (key i s) * Wt i s) :
    ∃ μ : (i : ι) → K i → ℝ, ∀ s, t s = ∑ i, μ i (key i s) * Wt i s := by
  classical
  let a : Ω → (Σ i, K i) →₀ ℝ := fun s => ∑ i, Finsupp.single ⟨i, key i s⟩ (Wt i s)
  have hev : ∀ (x : (Σ i, K i) → ℝ) s,
      Finsupp.linearCombination ℝ x (a s) = ∑ i, x ⟨i, key i s⟩ * Wt i s := by
    intro x s
    simp only [a, map_sum, Finsupp.linearCombination_single, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  obtain ⟨x, hx⟩ := solvable_of_finite a t (fun S => by
    obtain ⟨μ, hμ⟩ := h S
    refine ⟨fun u => μ u.1 u.2, fun s hs => ?_⟩
    rw [hev, hμ s hs])
  exact ⟨fun i k => x ⟨i, k⟩, fun s => by rw [← hev, hx s]⟩

end FiniteCharacter

/-! ### L2 with κ only orthogonal to the fixed-status rows -/

section Separation

/-- **L2 (separation), κ orthogonal only.** At a realised grid of `N` values of the eliminated parent,
let `κ i l` be any vectors orthogonal to every fixed-status row at slice `i` (spanning the slice
kernel is not assumed). If the reduced target `τ(i, l) = ⟨Ht i, κ i l⟩` is not in the span of the
reduced summed rows `ρ_r(i, l) = ⟨H r i, κ i l⟩`, then some direction `g` kills every fixed-status
row and every summed row and moves the target: the target is not identifiable at that model. -/
theorem crossing_separation {N k m mf : ℕ} {Ω' : Type} [Fintype Ω'] (κ : Fin N → Fin k → Ω' → ℝ)
    (Gf : Fin mf → Fin N → Ω' → ℝ) (hκ : ∀ j i l, ∑ ω, Gf j i ω * κ i l ω = 0)
    (H : Fin m → Fin N → Ω' → ℝ) (Ht : Fin N → Ω' → ℝ)
    (hsep : ¬ ∃ lam : Fin m → ℝ, ∀ i l,
      ∑ ω, Ht i ω * κ i l ω = ∑ r, lam r * ∑ ω, H r i ω * κ i l ω) :
    ∃ g : Fin N → Ω' → ℝ, (∀ j i, ∑ ω, Gf j i ω * g i ω = 0) ∧
      (∀ r, ∑ i, ∑ ω, H r i ω * g i ω = 0) ∧ ∑ i, ∑ ω, Ht i ω * g i ω ≠ 0 := by
  obtain ⟨z, hz, hzt⟩ := TCCrossingCore.crossing_core κ H Ht hsep
  refine ⟨fun i ω => ∑ l, z i l * κ i l ω, fun j i => ?_, hz, hzt⟩
  calc ∑ ω, Gf j i ω * ∑ l, z i l * κ i l ω = ∑ l, z i l * ∑ ω, Gf j i ω * κ i l ω := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro ω _
        ring
    _ = 0 := by simp [hκ]

end Separation

end TCSigmaOneInduction
end Causality
