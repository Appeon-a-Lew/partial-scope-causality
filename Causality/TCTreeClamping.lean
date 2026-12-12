import Causality.TCPolyEvalSpan
import Causality.TCBoundaryTheorem

/-!
# Tree-Clamping Engine & Zero-Barrier Positivity (Lemma A3) for Single-Input σ = 1

This module provides the core algebraic and tensor-network machinery for refuting all four
boundary obstructions (O1)–(O4) in `TCBoundaryTheorem`:

1. **`exists_row_comb_of_ker_subset`**: finite-dimensional kernel-to-span duality over `ℝ`.
2. **`evalNet`, `blend`, `diffTable`**: unnormalized tensor-network evaluator with exact
   multilinear alternating replacement (`evalNet_blend_alternating`) and vanishing when a
   touched vertex lies outside `P` (`evalNet_blend_alternating_zero_of_not_subset`).
3. **`evalNet_pos_of_zero_barrier`** (Universal Lemma A3): a 30-line elementary barrier
   inequality showing `evalNet P_T U_T f obs₀ > 0` under any `isZero` predicate (handling
   normal vertices AND the 2-Channel Product on `C` in (O4) uniformly, with zero limits!).
4. **`finDom`, `StochTable`, `evalNet_span_of_PGIdentifiable`**: bridges `PGIdentifiable`
   at `σ = 1` directly to a homogeneous `evalNet` row-span identity for all `TLoc G v δ`.
5. **`IsPolyIn`, `SliceIdx`, `patchSlice`, `polynomize_at_node`, `vanish_at_node_O1`**:
   single-vertex slice polynomization via `TCPolyEvalSpan.poly_mem_span_of_eval_mem_span_pi`
   and `eq_zero_of_span_vanish_box`.
-/

open scoped BigOperators

namespace Causality
namespace TCTreeClamping

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction TCSingleInputSigmaOne TCBoundaryTheorem
open GenericID GenericID.Criterion GenericID.Realisability
open TCPolyEvalSpan

/-! ### Part 1: Finite-Dimensional Kernel-to-Span Duality -/

section LinearDuality

private lemma exists_row_comb_fin {W : Type*} [AddCommGroup W] [Module ℝ W] :
    ∀ (n : ℕ) (f : Fin n → (W →ₗ[ℝ] ℝ)) (g : W →ₗ[ℝ] ℝ),
      (∀ x : W, (∀ i : Fin n, f i x = 0) → g x = 0) →
      ∃ α : Fin n → ℝ, ∀ x : W, g x = ∑ i : Fin n, α i * f i x
  | 0, _, g, hker =>
    ⟨Fin.elim0, fun x => by simp [hker x (fun i => i.elim0)]⟩
  | n + 1, f, g, hker => by
    by_cases h0 : ∀ x : W, f 0 x = 0
    · obtain ⟨β, hβ⟩ := exists_row_comb_fin n (fun j => f j.succ) g (fun x hx =>
        hker x (Fin.cases (h0 x) hx))
      refine ⟨Fin.cons (α := fun _ => ℝ) 0 β, fun x => ?_⟩
      rw [Fin.sum_univ_succ]; simp [h0 x, hβ x]
    · push Not at h0
      obtain ⟨x₀, hx₀⟩ := h0
      let lam : ℝ := f 0 x₀
      let c0 : ℝ := g x₀ / lam
      let coeff : Fin n → ℝ := fun j => f j.succ x₀ / lam
      let f' : Fin n → (W →ₗ[ℝ] ℝ) := fun j => f j.succ - coeff j • f 0
      let g' : W →ₗ[ℝ] ℝ := g - c0 • f 0
      have hker' : ∀ x : W, (∀ j : Fin n, f' j x = 0) → g' x = 0 := by
        intro x hx
        let y : W := x - (f 0 x / lam) • x₀
        have hy0 : f 0 y = 0 := by
          simp only [y, map_sub, map_smul, smul_eq_mul, lam]
          rw [div_mul_cancel₀ _ hx₀, sub_self]
        have hy_succ : ∀ j : Fin n, f j.succ y = 0 := by
          intro j
          have hj := hx j
          simp only [f', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, coeff] at hj
          simp only [y, map_sub, map_smul, smul_eq_mul]
          have h1 : f 0 x / lam * f j.succ x₀ = f j.succ x₀ / lam * f 0 x := by ring
          rw [h1]; exact hj
        have hgy : g y = 0 := hker y (Fin.cases hy0 hy_succ)
        simp only [y, map_sub, map_smul, smul_eq_mul] at hgy
        simp only [g', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c0]
        have h1 : g x₀ / lam * f 0 x = f 0 x / lam * g x₀ := by ring
        rw [h1]; exact hgy
      obtain ⟨β, hβ⟩ := exists_row_comb_fin n f' g' hker'
      refine ⟨Fin.cons (α := fun _ => ℝ) (c0 - ∑ j : Fin n, β j * coeff j) β, fun x => ?_⟩
      have hgx := hβ x
      simp only [g', f', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hgx
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hsub : ∑ j : Fin n, β j * (f j.succ x - coeff j * f 0 x) =
          (∑ j : Fin n, β j * f j.succ x) - (∑ j : Fin n, β j * coeff j) * f 0 x := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsub] at hgx
      linarith

/-- If `f : ι → (W →ₗ[ℝ] ℝ)` and `g : W →ₗ[ℝ] ℝ` on a real vector space satisfy
`(∀ i, f i x = 0) → g x = 0` for all `x : W`, then `g` is an `ℝ`-linear combination of `f`. -/
theorem exists_row_comb_of_ker_subset {W ι : Type*} [AddCommGroup W] [Module ℝ W]
    [Fintype ι] [DecidableEq ι]
    (f : ι → (W →ₗ[ℝ] ℝ)) (g : W →ₗ[ℝ] ℝ)
    (hker : ∀ x : W, (∀ i, f i x = 0) → g x = 0) :
    ∃ α : ι → ℝ, ∀ x : W, g x = ∑ i : ι, α i * f i x := by
  let e := Fintype.equivFin ι
  obtain ⟨α', hα'⟩ := exists_row_comb_fin (Fintype.card ι) (fun j => f (e.symm j)) g
    (fun x hx => hker x (fun i => by simpa using hx (e i)))
  refine ⟨fun i => α' (e i), fun x => ?_⟩
  rw [hα' x, ← Equiv.sum_comp e.symm (fun i => α' (e i) * f i x)]
  apply Finset.sum_congr rfl; intro j _; simp

end LinearDuality

/-! ### Part 2: Tensor-Network Evaluator `evalNet`, Multilinear Replacement & Zero-Barrier Positivity -/

section EvalNet

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Unnormalized tensor-network evaluator: sums `∏_{w ∈ P} f w o` over all assignments `o`
agreeing with `xFix` on `U_fix`. -/
noncomputable def evalNet {D : ObsDomain V} (P U_fix : Finset V)
    (f : V → ObsAssign D → ℝ) (xFix : ObsAssign D) : ℝ :=
  ∑ o : ObsAssign D, (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) * ∏ w ∈ P, f w o

/-- Blend two factor tables `fA, fB` onto `L`: uses `fA` on `S`, `fB` on `L \ S`, `f` outside `L`. -/
def blend {D : ObsDomain V} (f fA fB : V → ObsAssign D → ℝ) (L S : Finset V) :
    V → ObsAssign D → ℝ :=
  fun w o => if w ∈ S then fA w o else if w ∈ L then fB w o else f w o

/-- Difference factor table on `L`: `fA - fB` on `L`, `f` outside `L`. -/
def diffTable {D : ObsDomain V} (f fA fB : V → ObsAssign D → ℝ) (L : Finset V) :
    V → ObsAssign D → ℝ :=
  fun w o => if w ∈ L then fA w o - fB w o else f w o

lemma prod_sub_powerset {α : Type*} [DecidableEq α] (L : Finset α) (a b : α → ℝ) :
    ∏ w ∈ L, (a w - b w) =
      ∑ S ∈ L.powerset, ((-1 : ℝ) ^ (L \ S).card) *
        ∏ w ∈ L, (if w ∈ S then a w else b w) := by
  have hrew : ∏ w ∈ L, (a w - b w) = ∏ w ∈ L, (a w + (-1 : ℝ) * b w) := by
    apply Finset.prod_congr rfl; intro w _; ring
  rw [hrew, Finset.prod_add]
  apply Finset.sum_congr rfl; intro S hS
  have hSL : S ⊆ L := Finset.mem_powerset.mp hS
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hsplit : ∏ w ∈ L, (if w ∈ S then a w else b w) =
      (∏ w ∈ S, a w) * (∏ w ∈ L \ S, b w) := by
    have hU : S ∪ (L \ S) = L := Finset.union_sdiff_of_subset hSL
    conv_lhs => rw [← hU]
    rw [Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    · exact Finset.prod_congr rfl (fun w hw => if_pos hw)
    · exact Finset.prod_congr rfl (fun w hw => if_neg (Finset.mem_sdiff.mp hw).2)
  rw [hsplit]; ring

/-- **Multilinear Replacement (`L ⊆ P`):** alternating `blend` over `S ∈ L.powerset` equals
`evalNet` with `f` replaced by `fA - fB` on `L`. -/
theorem evalNet_blend_alternating {D : ObsDomain V} {P U_fix L : Finset V} (hLP : L ⊆ P)
    (f fA fB : V → ObsAssign D → ℝ) (xFix : ObsAssign D) :
    ∑ S ∈ L.powerset, ((-1 : ℝ) ^ (L \ S).card) * evalNet P U_fix (blend f fA fB L S) xFix =
      evalNet P U_fix (diffTable f fA fB L) xFix := by
  unfold evalNet
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro o _
  have hsplitP : P = (P \ L) ∪ L := (Finset.sdiff_union_of_subset hLP).symm
  have hprod_S : ∀ S ∈ L.powerset,
      ∏ w ∈ P, blend f fA fB L S w o =
        (∏ w ∈ P \ L, f w o) * ∏ w ∈ L, (if w ∈ S then fA w o else fB w o) := by
    intro S hS
    have hSL : S ⊆ L := Finset.mem_powerset.mp hS
    conv_lhs => rw [hsplitP]
    rw [Finset.prod_union Finset.sdiff_disjoint]
    congr 1
    · apply Finset.prod_congr rfl; intro w hw
      have hwL : w ∉ L := (Finset.mem_sdiff.mp hw).2
      have hwS : w ∉ S := fun h => hwL (hSL h)
      simp [blend, hwS, hwL]
    · apply Finset.prod_congr rfl; intro w hw
      by_cases hwS : w ∈ S
      · simp [blend, hwS]
      · simp [blend, hwS, hw]
  have hprod_diff : ∏ w ∈ P, diffTable f fA fB L w o =
      (∏ w ∈ P \ L, f w o) * ∏ w ∈ L, (fA w o - fB w o) := by
    conv_lhs => rw [hsplitP]
    rw [Finset.prod_union Finset.sdiff_disjoint]
    congr 1
    · apply Finset.prod_congr rfl; intro w hw
      simp [diffTable, (Finset.mem_sdiff.mp hw).2]
    · apply Finset.prod_congr rfl; intro w hw
      simp [diffTable, hw]
  rw [hprod_diff, prod_sub_powerset]
  have hrew : ∑ S ∈ L.powerset,
      (-1 : ℝ) ^ (L \ S).card *
        ((if AgreeOn U_fix o xFix then (1 : ℝ) else 0) * ∏ w ∈ P, blend f fA fB L S w o) =
      (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) * (∏ w ∈ P \ L, f w o) *
        ∑ S ∈ L.powerset, (-1 : ℝ) ^ (L \ S).card * ∏ w ∈ L, (if w ∈ S then fA w o else fB w o) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S hS
    rw [hprod_S S hS]; ring
  rw [hrew]; ring

/-- **Alternating Cancellation (`L ⊈ P`):** if some `w₀ ∈ L` does not lie in `P`, then the
alternating sum over `S ∈ L.powerset` vanishes identically! -/
theorem evalNet_blend_alternating_zero_of_not_subset {D : ObsDomain V} {P U_fix L : Finset V}
    {w₀ : V} (hw₀L : w₀ ∈ L) (hw₀P : w₀ ∉ P)
    (f fA fB : V → ObsAssign D → ℝ) (xFix : ObsAssign D) :
    ∑ S ∈ L.powerset, ((-1 : ℝ) ^ (L \ S).card) * evalNet P U_fix (blend f fA fB L S) xFix = 0 := by
  let L' := L.erase w₀
  have hsplit : L.powerset = L'.powerset ∪ L'.powerset.image (insert w₀) := by
    ext S; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hSL
      by_cases hwS : w₀ ∈ S
      · right; refine ⟨S.erase w₀, fun x hx => ?_, Finset.insert_erase hwS⟩
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, hSL (Finset.mem_of_mem_erase hx)⟩
      · left; intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hwS (e ▸ hx), hSL hx⟩
    · rintro (h | ⟨T, hT, rfl⟩)
      · exact h.trans (Finset.erase_subset w₀ L)
      · exact Finset.insert_subset hw₀L (hT.trans (Finset.erase_subset w₀ L))
  have hdisj : Disjoint L'.powerset (L'.powerset.image (insert w₀)) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
    exact Finset.notMem_erase w₀ L (Finset.mem_powerset.mp h1 (Finset.mem_insert_self w₀ T))
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 : w₀ ∉ T₁ := fun h => Finset.notMem_erase w₀ L (Finset.mem_powerset.mp hT₁ h)
    have h2 : w₀ ∉ T₂ := fun h => Finset.notMem_erase w₀ L (Finset.mem_powerset.mp hT₂ h)
    have h3 : (insert w₀ T₁).erase w₀ = (insert w₀ T₂).erase w₀ := congrArg (fun s => s.erase w₀) heq
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at h3)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro T hT
  have hTL' : T ⊆ L' := Finset.mem_powerset.mp hT
  have hwT : w₀ ∉ T := fun h => Finset.notMem_erase w₀ L (hTL' h)
  have heq_eval : evalNet P U_fix (blend f fA fB L (insert w₀ T)) xFix =
      evalNet P U_fix (blend f fA fB L T) xFix := by
    unfold evalNet
    apply Finset.sum_congr rfl; intro o _
    congr 1; apply Finset.prod_congr rfl; intro w hwP
    have hne : w ≠ w₀ := fun e => hw₀P (e ▸ hwP)
    simp [blend, hne]
  have hcard : (L \ T).card = (L \ insert w₀ T).card + 1 := by
    have hmem : w₀ ∈ L \ T := Finset.mem_sdiff.mpr ⟨hw₀L, hwT⟩
    have her : (L \ T).erase w₀ = L \ insert w₀ T := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]; tauto
    rw [← her, Finset.card_erase_add_one hmem]
  rw [heq_eval, hcard, pow_succ]; ring

/-- Alternating sign sum over `L.powerset` vanishes whenever `L.Nonempty` (kills constant terms!). -/
lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] {L : Finset α} (hL : L.Nonempty) :
    ∑ S ∈ L.powerset, ((-1 : ℝ) ^ (L \ S).card) = 0 := by
  have h := prod_sub_powerset L (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  obtain ⟨a, ha⟩ := hL
  have h0 : ∏ _w ∈ L, ((1 : ℝ) - 1) = 0 := Finset.prod_eq_zero ha (sub_self 1)
  rw [h0] at h
  have h1 : ∀ S ∈ L.powerset, ∏ w ∈ L, (if w ∈ S then (1 : ℝ) else 1) = 1 :=
    fun _ _ => Finset.prod_eq_one (fun _ _ => by split_ifs <;> rfl)
  have h2 : ∑ S ∈ L.powerset, (-1 : ℝ) ^ (L \ S).card * ∏ w ∈ L, (if w ∈ S then (1 : ℝ) else 1) =
      ∑ S ∈ L.powerset, (-1 : ℝ) ^ (L \ S).card :=
    Finset.sum_congr rfl (fun S hS => by rw [h1 S hS, mul_one])
  rw [← h2]; exact h.symm

/-- **Universal Zero-Barrier Positivity (Lemma A3):**
Suppose `G.ancIn P_T X_T = P_T`, `U_T = X_T ∪ (V \ P_T)`, and we have a predicate
`isZero : ∀ w, D.Dom w → Prop` with `∀ w, isZero w (obs₀ w)` such that:
1. Every factor has `|f w o| ≤ 1` for `w ∈ P_T`;
2. Whenever `∀ w ∈ P_T, isZero w (o w)`, the product `∏ w ∈ P_T, f w o ≥ 0`, and at `o = obs₀`,
   `∏ w ∈ P_T, f w obs₀ ≥ c₀`;
3. For every `w ∈ P_T` and every `o`, if `isZero w (o w)` and `∃ p ∈ P_T, G.dir p w ∧ ¬ isZero p (o p)`,
   then `|f w o| ≤ η`.
Then `evalNet P_T U_T f obs₀ ≥ c₀ - (Fintype.card (ObsAssign D)) * η`! -/
theorem evalNet_pos_of_zero_barrier (G : SemiMarkovianGraph V U) {D : ObsDomain V}
    {X_T P_T : Finset V} (hcanT : G.ancIn P_T X_T = P_T)
    (isZero : ∀ w, D.Dom w → Prop) (obs₀ : ObsAssign D) (hobs₀ : ∀ w, isZero w (obs₀ w))
    (f : V → ObsAssign D → ℝ) (c₀ η : ℝ) (hη : 0 ≤ η)
    (hbound : ∀ w ∈ P_T, ∀ o, |f w o| ≤ 1)
    (hgood_nonneg : ∀ o, AgreeOn (X_T ∪ (Finset.univ \ P_T)) o obs₀ →
      (∀ w ∈ P_T, isZero w (o w)) → 0 ≤ ∏ w ∈ P_T, f w o)
    (hobs₀_ge : c₀ ≤ ∏ w ∈ P_T, f w obs₀)
    (hbarrier : ∀ w ∈ P_T, ∀ o, isZero w (o w) →
      (∃ p ∈ P_T, G.dir p w ∧ ¬ isZero p (o p)) → |f w o| ≤ η) :
    c₀ - (Fintype.card (ObsAssign D) : ℝ) * η ≤
      evalNet P_T (X_T ∪ (Finset.univ \ P_T)) f obs₀ := by
  classical
  set U_T := X_T ∪ (Finset.univ \ P_T)
  -- Helper: any `o` agreeing with `obs₀` on `U_T` with some `u ∈ P_T` having `¬ isZero u (o u)`
  -- has `|∏ w ∈ P_T, f w o| ≤ η`!
  have hbad : ∀ o : ObsAssign D, AgreeOn U_T o obs₀ →
      (∃ u ∈ P_T, ¬ isZero u (o u)) → |∏ w ∈ P_T, f w o| ≤ η := by
    intro o hag ⟨u, huP, huNz⟩
    have huAnc : u ∈ G.ancIn P_T X_T := hcanT.symm ▸ huP
    rcases G.mem_ancIn_iff.mp huAnc with ⟨x, hx, _, hpath⟩
    have hxX : x ∈ X_T := (Finset.mem_inter.mp hx).1
    have hxZ : isZero x (o x) := by
      have hox : o x = obs₀ x := hag x (Finset.mem_union_left _ hxX)
      rw [hox]; exact hobs₀ x
    -- Find a directed edge `p → w` in `P_T` with `¬ isZero p (o p)` and `isZero w (o w)`!
    have hex_edge : ∀ a, Relation.ReflTransGen (G.dirIn P_T) a x → ¬ isZero a (o a) →
        ∃ p ∈ P_T, ∃ w ∈ P_T, G.dir p w ∧ ¬ isZero p (o p) ∧ isZero w (o w) := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp (fun h => absurd hxZ h) ?_
      intro p q hpq _ ih hpNz
      by_cases hqZ : isZero q (o q)
      · exact ⟨p, hpq.1, q, hpq.2.1, hpq.2.2, hpNz, hqZ⟩
      · exact ih hqZ
    obtain ⟨p, hpP, w, hwP, hpw, hpNz, hwZ⟩ := hex_edge u hpath huNz
    have hfw : |f w o| ≤ η := hbarrier w hwP o hwZ ⟨p, hpP, hpw, hpNz⟩
    rw [Finset.abs_prod, ← Finset.mul_prod_erase P_T _ hwP]
    have hrest_le : ∏ z ∈ P_T.erase w, |f z o| ≤ 1 := by
      have h1 : ∀ z ∈ P_T.erase w, |f z o| ≤ 1 := fun z hz => hbound z (Finset.mem_of_mem_erase hz) o
      have hprod_le : ∀ s : Finset V, (∀ z ∈ s, |f z o| ≤ 1) → ∏ z ∈ s, |f z o| ≤ 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ihs =>
          intro hs; rw [Finset.prod_insert ha]
          have hfa := hs a (Finset.mem_insert_self a s)
          have hfs := ihs (fun z hz => hs z (Finset.mem_insert_of_mem hz))
          have hnn : 0 ≤ ∏ z ∈ s, |f z o| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
          nlinarith [abs_nonneg (f a o)]
      exact hprod_le _ h1
    have hrest_nn : 0 ≤ ∏ z ∈ P_T.erase w, |f z o| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    nlinarith [abs_nonneg (f w o)]
  -- Split `evalNet` into `o = obs₀` + `o ≠ obs₀`!
  unfold evalNet
  have hterm_ge : ∀ o : ObsAssign D,
      (if o = obs₀ then c₀ else -η) ≤
        (if AgreeOn U_T o obs₀ then (1 : ℝ) else 0) * ∏ w ∈ P_T, f w o := by
    intro o
    by_cases ho : o = obs₀
    · subst ho
      have hag : AgreeOn U_T o o := fun _ _ => rfl
      simp only [ite_true, hag, one_mul]
      exact hobs₀_ge
    · simp only [ho, ite_false]
      by_cases hag : AgreeOn U_T o obs₀
      · simp only [hag, ite_true, one_mul]
        by_cases hall : ∀ w ∈ P_T, isZero w (o w)
        · linarith [hgood_nonneg o hag hall]
        · push Not at hall
          linarith [(abs_le.mp (hbad o hag hall)).1]
      · simp only [hag, ite_false, zero_mul]; linarith
  have hsum_le := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => hterm_ge o)
  have hlhs : ∑ o : ObsAssign D, (if o = obs₀ then c₀ else -η) =
      c₀ - ((Fintype.card (ObsAssign D) - 1 : ℕ) : ℝ) * η := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ obs₀), if_pos rfl]
    have hrest : ∑ o ∈ Finset.univ.erase obs₀, (if o = obs₀ then c₀ else -η) =
        ∑ _o ∈ Finset.univ.erase obs₀, (-η) :=
      Finset.sum_congr rfl (fun o ho => if_neg (Finset.ne_of_mem_erase ho))
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ obs₀),
      Finset.card_univ, nsmul_eq_mul]; ring
  have hcard_pos : 1 ≤ Fintype.card (ObsAssign D) := Fintype.card_pos_iff.mpr ⟨obs₀⟩
  have hsub_ge : c₀ - (Fintype.card (ObsAssign D) : ℝ) * η ≤
      c₀ - ((Fintype.card (ObsAssign D) - 1 : ℕ) : ℝ) * η := by
    have hnat : ((Fintype.card (ObsAssign D) - 1 : ℕ) : ℝ) ≤ (Fintype.card (ObsAssign D) : ℝ) := by
      exact_mod_cast Nat.sub_le _ 1
    nlinarith
  linarith

end EvalNet

/-! ### Part 3: `finDom`, `StochTable`, and Bridging `PGIdentifiable` to `evalNet` Span -/

section Bridge

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Finite-integer observation domain `D.Dom w := Fin (sz w)` (with `2 ≤ sz w` everywhere). -/
abbrev finDom (sz : V → ℕ) (hsz : ∀ w, 2 ≤ sz w) : ObsDomain V where
  Dom w := Fin (sz w)
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty w := ⟨⟨0, by have := hsz w; omega⟩⟩

/-- A strictly positive stochastic CPT table on a Markovian DAG `G` and domain `D`. -/
structure StochTable (G : SemiMarkovianGraph V U) (D : ObsDomain V) where
  val : V → ObsAssign D → ℝ
  pos : ∀ w o, 0 < val w o
  local_eq : ∀ w o₁ o₂, o₁ w = o₂ w → (∀ p, G.dir p w → o₁ p = o₂ p) → val w o₁ = val w o₂
  sum_one : ∀ w o, ∑ x : D.Dom w, val w (Function.update o w x) = 1

/-- Convert a `StochTable` on a Markovian DAG into a positive `CausalModel`. -/
def StochTable.toCausalModel [IsEmpty U] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (f : StochTable G D) : CausalModel G D where
  DomU u := isEmptyElim u
  finU u := isEmptyElim u
  decU u := isEmptyElim u
  nonemptyU u := isEmptyElim u
  pU u := isEmptyElim u
  pU_nonneg u := isEmptyElim u
  pU_sum_one u := isEmptyElim u
  pV w o _ := f.val w o
  pV_nonneg w o _ := le_of_lt (f.pos w o)
  pV_local w o₁ o₂ _ _ hw hdir _ := f.local_eq w o₁ o₂ hw hdir
  pV_sum_one w o _ := f.sum_one w o

lemma StochTable.toCausalModel_pos [IsEmpty U] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (f : StochTable G D) : f.toCausalModel.IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [Q_eq_prod_pV f.toCausalModel Finset.univ obs (fun u => isEmptyElim u)]
  exact Finset.prod_pos (fun w _ => f.pos w obs)

/-- Row space of an input `(X_E, P_E)`: assignments to `U_E := X_E ∪ (univ \ P_E)`. -/
abbrev RowAssign (D : ObsDomain V) (U_E : Finset V) := ∀ w : U_E, D.Dom w.val

/-- Extend a row assignment `r : RowAssign D U_E` to a full `ObsAssign D` using default `o₀`. -/
def extRow {D : ObsDomain V} {U_E : Finset V} (o₀ : ObsAssign D) (r : RowAssign D U_E) :
    ObsAssign D :=
  fun w => if hw : w ∈ U_E then r ⟨w, hw⟩ else o₀ w

/-- Project a full `ObsAssign D` to `RowAssign D U_E`. -/
def projRow {D : ObsDomain V} {U_E : Finset V} (obs : ObsAssign D) : RowAssign D U_E :=
  fun w => obs w.val

lemma agreeOn_extRow_projRow {D : ObsDomain V} {U_E : Finset V} (o₀ obs : ObsAssign D) :
    AgreeOn U_E obs (extRow o₀ (projRow (U_E := U_E) obs)) := by
  intro w hw; simp [extRow, projRow, hw]

/-- `TLoc G v` as a submodule of `ObsAssign D → ℝ`. -/
def tlocSubmodule (G : SemiMarkovianGraph V U) (D : ObsDomain V) (v : V) :
    Submodule ℝ (ObsAssign D → ℝ) where
  carrier := {δ | TLoc G v δ}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ => by simp⟩
  add_mem' := fun {δ₁ δ₂} h₁ h₂ =>
    ⟨fun o₁ o₂ hv hpa => by simp [h₁.1 o₁ o₂ hv hpa, h₂.1 o₁ o₂ hv hpa],
     fun o => by simp [Finset.sum_add_distrib, h₁.2 o, h₂.2 o]⟩
  smul_mem' := fun r {δ} h =>
    ⟨fun o₁ o₂ hv hpa => by simp [h.1 o₁ o₂ hv hpa],
     fun o => by simp [← Finset.mul_sum, h.2 o]⟩

private lemma cfCoef_mul_eq_evalNet [IsEmpty U] {G : SemiMarkovianGraph V U} {v : V}
    {D : ObsDomain V} (f : StochTable G D) (X P : Finset V) (hvP : v ∈ P)
    (obs : ObsAssign D) (δ : ObsAssign D → ℝ) :
    ∑ o'' : ObsAssign D,
      cfCoef (f.toCausalModel.Q (cofSet {v} (Finset.univ \ P))) {v} X (Finset.univ \ P) obs o'' * δ o'' =
    evalNet P (X ∪ (Finset.univ \ P)) (Function.update f.val v δ) obs := by
  classical
  set M := f.toCausalModel
  have hvis : visPart {v} (Finset.univ \ P) = {v} := by
    ext w; simp [visPart, hvP]
  have hcof : cofSet {v} (Finset.univ \ P) = P \ {v} := by
    ext w; simp only [cofSet, hvis, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton, not_not]
  have hvis_compl : Finset.univ \ ({v} \ visPart {v} (Finset.univ \ P)) = Finset.univ := by
    rw [hvis, Finset.sdiff_self, Finset.sdiff_empty]
  unfold evalNet
  apply Finset.sum_congr rfl; intro o'' _
  unfold cfCoef
  rw [hvis_compl, hcof]
  have hag_univ : ∀ o' : ObsAssign D, AgreeOn Finset.univ o'' o' ↔ o' = o'' := by
    intro o'; constructor
    · intro h; funext z; exact (h z (Finset.mem_univ z)).symm
    · rintro rfl z _; rfl
  by_cases hag : AgreeOn (X ∪ (Finset.univ \ P)) o'' obs
  · rw [if_pos hag, one_mul]
    have hsum : ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ (Finset.univ \ P)) o' obs),
        (if AgreeOn Finset.univ o'' o' then M.Q (P \ {v}) o' else 0) = M.Q (P \ {v}) o'' := by
      rw [Finset.sum_filter, Finset.sum_eq_single o'']
      · simp [hag, show AgreeOn Finset.univ o'' o'' from fun _ _ => rfl]
      · intro o' _ hne
        have hnot : ¬ AgreeOn Finset.univ o'' o' := fun h => hne ((hag_univ o').mp h)
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ o'') hnot
    rw [hsum, Q_eq_prod_pV M (P \ {v}) o'' (fun u => isEmptyElim u)]
    rw [← Finset.mul_prod_erase P _ hvP, Function.update_self, mul_comm]
    congr 1
    have her : P.erase v = P \ {v} := by ext w; simp [Finset.mem_erase, Finset.mem_sdiff, and_comm]
    rw [her]
    apply Finset.prod_congr rfl; intro w hw
    have hwv : w ≠ v := fun e => (Finset.mem_sdiff.mp hw).2 (Finset.mem_singleton.mpr e)
    rw [Function.update_of_ne hwv]; rfl
  · rw [if_neg hag, zero_mul]
    have hsum : ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ (Finset.univ \ P)) o' obs),
        (if AgreeOn Finset.univ o'' o' then M.Q (P \ {v}) o' else 0) = 0 := by
      apply Finset.sum_eq_zero; intro o' ho'
      rw [if_neg]; intro h
      have heq := (hag_univ o').mp h
      exact hag (heq ▸ (Finset.mem_filter.mp ho').2)
    rw [hsum, zero_mul]

/-- **Main Bridge (`PGIdentifiable` → Homogeneous `evalNet` Row-Span):**
For a single input `(X_E, P_E)` and target `(X_T, P_T)` with `v ∈ P_E ∩ P_T`, if `T` is
`PGIdentifiable` from `{E} ∪ cptInputs {v}`, then for EVERY `D`, EVERY positive `StochTable` `f`,
and EVERY `obs_T`, there exist row weights `α : RowAssign D U_E → ℝ` such that for EVERY
`δ : ObsAssign D → ℝ` with `TLoc G v δ`,
`evalNet P_T U_T (Function.update f.val v δ) obs_T = ∑ r, α r * evalNet P_E U_E (Function.update f.val v δ) (extRow o₀ r)`. -/
theorem evalNet_span_of_PGIdentifiable [IsEmpty U] {G : SemiMarkovianGraph V U} {v : V}
    {X_E P_E X_T P_T : Finset V} (hvE : v ∈ P_E) (hvT : v ∈ P_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T))
    {D : ObsDomain V} (f : StochTable G D) (o₀ obs_T : ObsAssign D) :
    ∃ α : RowAssign D (X_E ∪ (Finset.univ \ P_E)) → ℝ,
      ∀ δ : ObsAssign D → ℝ, TLoc G v δ →
        evalNet P_T (X_T ∪ (Finset.univ \ P_T)) (Function.update f.val v δ) obs_T =
          ∑ r : RowAssign D (X_E ∪ (Finset.univ \ P_E)),
            α r * evalNet P_E (X_E ∪ (Finset.univ \ P_E)) (Function.update f.val v δ) (extRow o₀ r) := by
  classical
  set M := f.toCausalModel
  set U_E := X_E ∪ (Finset.univ \ P_E)
  set U_T := X_T ∪ (Finset.univ \ P_T)
  have hcpt : ∀ w, w ≠ v →
      TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) {w} {w} := by
    intro w hw
    have h0 := TCDerivable.input (G := G)
      (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (p := ({w}, Finset.univ \ {w}))
      (Finset.mem_insert_of_mem (mem_cptInputs (by simp [hw]))) (by simp)
    simpa [compl_compl''] using h0
  have hspan := (TCSupport.sigma_one_PGIdentifiable_iff v hcpt).mp hid D M f.toCausalModel_pos
  have hcf_eval : ∀ (X P : Finset V), v ∈ P → ∀ (obs : ObsAssign D) (δ : ObsAssign D → ℝ),
      ∑ o'' : ObsAssign D,
        cfCoef (M.Q (cofSet {v} (Finset.univ \ P))) {v} X (Finset.univ \ P) obs o'' * δ o'' =
      evalNet P (X ∪ (Finset.univ \ P)) (Function.update f.val v δ) obs :=
    fun X P hvP obs δ => cfCoef_mul_eq_evalNet f X P hvP obs δ
  -- Define linear functionals on `tlocSubmodule G D v`!
  let W := tlocSubmodule G D v
  let fRow : RowAssign D U_E → (W →ₗ[ℝ] ℝ) := fun r =>
    { toFun := fun δ => evalNet P_E U_E (Function.update f.val v δ.val) (extRow o₀ r)
      map_add' := fun δ₁ δ₂ => by
        unfold evalNet
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro o _
        rw [← Finset.mul_prod_erase P_E _ hvE, ← Finset.mul_prod_erase P_E _ hvE,
          ← Finset.mul_prod_erase P_E _ hvE]
        have hrest : ∀ δ' : ObsAssign D → ℝ,
            ∏ w ∈ P_E.erase v, Function.update f.val v δ' w o = ∏ w ∈ P_E.erase v, f.val w o :=
          fun δ' => Finset.prod_congr rfl (fun w hw => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)])
        simp only [Function.update_self, hrest]
        change _ * ((δ₁.val o + δ₂.val o) * _) = _
        ring
      map_smul' := fun c δ => by
        unfold evalNet
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro o _
        rw [← Finset.mul_prod_erase P_E _ hvE, ← Finset.mul_prod_erase P_E _ hvE]
        have hrest : ∀ δ' : ObsAssign D → ℝ,
            ∏ w ∈ P_E.erase v, Function.update f.val v δ' w o = ∏ w ∈ P_E.erase v, f.val w o :=
          fun δ' => Finset.prod_congr rfl (fun w hw => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)])
        simp only [Function.update_self, hrest]
        change _ * ((c * δ.val o) * _) = _
        ring }
  let gT : W →ₗ[ℝ] ℝ :=
    { toFun := fun δ => evalNet P_T U_T (Function.update f.val v δ.val) obs_T
      map_add' := fun δ₁ δ₂ => by
        unfold evalNet
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro o _
        rw [← Finset.mul_prod_erase P_T _ hvT, ← Finset.mul_prod_erase P_T _ hvT,
          ← Finset.mul_prod_erase P_T _ hvT]
        have hrest : ∀ δ' : ObsAssign D → ℝ,
            ∏ w ∈ P_T.erase v, Function.update f.val v δ' w o = ∏ w ∈ P_T.erase v, f.val w o :=
          fun δ' => Finset.prod_congr rfl (fun w hw => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)])
        simp only [Function.update_self, hrest]
        change _ * ((δ₁.val o + δ₂.val o) * _) = _
        ring
      map_smul' := fun c δ => by
        unfold evalNet
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro o _
        rw [← Finset.mul_prod_erase P_T _ hvT, ← Finset.mul_prod_erase P_T _ hvT]
        have hrest : ∀ δ' : ObsAssign D → ℝ,
            ∏ w ∈ P_T.erase v, Function.update f.val v δ' w o = ∏ w ∈ P_T.erase v, f.val w o :=
          fun δ' => Finset.prod_congr rfl (fun w hw => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)])
        simp only [Function.update_self, hrest]
        change _ * ((c * δ.val o) * _) = _
        ring }
  obtain ⟨α, hα⟩ := exists_row_comb_of_ker_subset fRow gT (by
    intro δ hδ0
    have hin : ∀ p ∈ insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)),
        ∀ obs, ∑ o'', cfCoef (M.Q (cofSet {v} p.2)) {v} p.1 p.2 obs o'' * δ.val o'' = 0 := by
      intro p hp obs
      rcases Finset.mem_insert.mp hp with rfl | hq
      · rw [hcf_eval X_E P_E hvE obs δ.val]
        have heq_ext : evalNet P_E U_E (Function.update f.val v δ.val) obs =
            evalNet P_E U_E (Function.update f.val v δ.val) (extRow o₀ (projRow (U_E := U_E) obs)) := by
          unfold evalNet
          apply Finset.sum_congr rfl; intro o'' _
          have hag_iff : AgreeOn U_E o'' obs ↔ AgreeOn U_E o'' (extRow o₀ (projRow (U_E := U_E) obs)) := by
            constructor <;> intro h w hw
            · rw [h w hw, agreeOn_extRow_projRow o₀ obs w hw]
            · rw [h w hw, ← agreeOn_extRow_projRow o₀ obs w hw]
          by_cases h : AgreeOn U_E o'' obs
          · rw [if_pos h, if_pos (hag_iff.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (hag_iff.mpr h'))]
        rw [heq_ext]
        exact hδ0 (projRow (U_E := U_E) obs)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
        have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
        have hcf_indep : ∀ o'' (x : D.Dom v),
            cfCoef (M.Q (cofSet {v} (Finset.univ \ {w}))) {v} {w} (Finset.univ \ {w})
              obs (Function.update o'' v x) =
            cfCoef (M.Q (cofSet {v} (Finset.univ \ {w}))) {v} {w} (Finset.univ \ {w}) obs o'' := by
          intro o'' x
          unfold cfCoef
          apply Finset.sum_congr rfl; intro o' _
          have hvnot : v ∉ Finset.univ \ ({v} \ visPart {v} (Finset.univ \ {w})) := by
            simp [visPart, hwv.symm]
          have hiff : AgreeOn (Finset.univ \ ({v} \ visPart {v} (Finset.univ \ {w})))
              (Function.update o'' v x) o' ↔
              AgreeOn (Finset.univ \ ({v} \ visPart {v} (Finset.univ \ {w}))) o'' o' := by
            constructor <;> intro h z hz
            · have hzv : z ≠ v := fun e => hvnot (e ▸ hz)
              simpa [Function.update_of_ne hzv] using h z hz
            · have hzv : z ≠ v := fun e => hvnot (e ▸ hz)
              simpa [Function.update_of_ne hzv] using h z hz
          simp [hiff]
        have hfib := TCGauge.sum_filter_eq_fibre v (fun _ : ObsAssign D => True)
          (fun _ _ => Iff.rfl)
          (fun o'' => cfCoef (M.Q (cofSet {v} (Finset.univ \ {w}))) {v} {w}
            (Finset.univ \ {w}) obs o'' * δ.val o'')
        simp only [Finset.filter_true, ite_true] at hfib
        rw [hfib]
        apply Finset.sum_eq_zero; intro r _
        set o_r := (Equiv.piSplitAt v D.Dom).symm (Classical.arbitrary _, r)
        simp_rw [hcf_indep o_r, ← Finset.mul_sum, δ.property.2 o_r, mul_zero]
    have hT := hspan δ.val δ.property hin obs_T
    rwa [hcf_eval X_T P_T hvT obs_T δ.val] at hT)
  exact ⟨α, fun δ hδ => hα ⟨δ, hδ⟩⟩

end Bridge

/-! ### Part 4: Polynomiality & Single-Node Slice Polynomization (`polynomize_at_node`) -/

section NodePolynomization

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- A real-valued function on `ι → ℝ` is represented by a multivariate polynomial. -/
def IsPolyIn {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin (Fintype.card ι)) ℝ,
    ∀ s : ι → ℝ, F s = MvPolynomial.eval (s ∘ (Fintype.equivFin ι).symm) P

lemma isPolyIn_const {ι : Type*} [Fintype ι] (c : ℝ) : IsPolyIn (fun _ : ι → ℝ => c) :=
  ⟨MvPolynomial.C c, fun _ => by simp⟩

lemma isPolyIn_coord {ι : Type*} [Fintype ι] (i : ι) : IsPolyIn (fun s : ι → ℝ => s i) :=
  ⟨MvPolynomial.X (Fintype.equivFin ι i), fun s => by simp⟩

lemma isPolyIn_add {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → ℝ}
    (hF : IsPolyIn F) (hG : IsPolyIn G) : IsPolyIn (fun s => F s + G s) := by
  obtain ⟨P, hP⟩ := hF; obtain ⟨Q, hQ⟩ := hG
  exact ⟨P + Q, fun s => by simp [hP s, hQ s]⟩

lemma isPolyIn_sub {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → ℝ}
    (hF : IsPolyIn F) (hG : IsPolyIn G) : IsPolyIn (fun s => F s - G s) := by
  obtain ⟨P, hP⟩ := hF; obtain ⟨Q, hQ⟩ := hG
  exact ⟨P - Q, fun s => by simp [hP s, hQ s]⟩

lemma isPolyIn_mul {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → ℝ}
    (hF : IsPolyIn F) (hG : IsPolyIn G) : IsPolyIn (fun s => F s * G s) := by
  obtain ⟨P, hP⟩ := hF; obtain ⟨Q, hQ⟩ := hG
  exact ⟨P * Q, fun s => by simp [hP s, hQ s]⟩

lemma isPolyIn_sum {ι α : Type*} [Fintype ι] (t : Finset α) (F : α → (ι → ℝ) → ℝ)
    (hF : ∀ a ∈ t, IsPolyIn (F a)) : IsPolyIn (fun s => ∑ a ∈ t, F a s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isPolyIn_const (ι := ι) 0
  | @insert a t ha ih =>
    have h1 := hF a (Finset.mem_insert_self a t)
    have h2 := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using isPolyIn_add h1 h2

lemma isPolyIn_prod {ι α : Type*} [Fintype ι] (t : Finset α) (F : α → (ι → ℝ) → ℝ)
    (hF : ∀ a ∈ t, IsPolyIn (F a)) : IsPolyIn (fun s => ∏ a ∈ t, F a s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isPolyIn_const (ι := ι) 1
  | @insert a t ha ih =>
    have h1 := hF a (Finset.mem_insert_self a t)
    have h2 := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    simpa [Finset.prod_insert ha] using isPolyIn_mul h1 h2

/-- Coordinates of a single CPT slice owned by vertex `u` at state `o u = j < sz u - 1`:
- `self`: `θ_u(j | pa_u)` (only when `selfActive = true`);
- `child`: `θ_w(x_w | o u = j, pa_{w \ {u}})` for `w ∈ chActive` and `x_w < sz w - 1`. -/
inductive SliceIdx (G : SemiMarkovianGraph V U) (sz : V → ℕ) (u : V)
    (selfActive : Bool) (chActive : Finset V) : Type
  | self (h : selfActive = true) (pa : (p : {p // G.dir p u}) → Fin (sz p.val))
  | child (w : {w // w ∈ chActive}) (xw : Fin (sz w.val - 1))
          (pa : (p : {p // G.dir p w.val ∧ p ≠ u}) → Fin (sz p.val))

/-- Explicit `Fintype` instance for `SliceIdx` via equivalence with a `Sum`/`Sigma` type. -/
def sliceIdxEquiv (G : SemiMarkovianGraph V U) (sz : V → ℕ) (u : V)
    (selfActive : Bool) (chActive : Finset V) :
    SliceIdx G sz u selfActive chActive ≃
      (PLift (selfActive = true) × ((p : {p // G.dir p u}) → Fin (sz p.val))) ⊕
      (Σ w : {w // w ∈ chActive},
        Fin (sz w.val - 1) × ((p : {p // G.dir p w.val ∧ p ≠ u}) → Fin (sz p.val))) where
  toFun
    | .self h pa => Sum.inl (PLift.up h, pa)
    | .child w xw pa => Sum.inr ⟨w, xw, pa⟩
  invFun
    | Sum.inl (h, pa) => .self h.down pa
    | Sum.inr ⟨w, xw, pa⟩ => .child w xw pa
  left_inv
    | .self _ _ => rfl
    | .child _ _ _ => rfl
  right_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr ⟨_, _, _⟩ => rfl

noncomputable instance (G : SemiMarkovianGraph V U) (sz : V → ℕ) (u : V)
    (selfActive : Bool) (chActive : Finset V) :
    Fintype (SliceIdx G sz u selfActive chActive) :=
  letI := Classical.decPred (fun p : V => G.dir p u)
  letI : ∀ w : {w // w ∈ chActive}, DecidablePred (fun p : V => G.dir p w.val ∧ p ≠ u) :=
    fun _ => Classical.decPred _
  Fintype.ofEquiv _ (sliceIdxEquiv G sz u selfActive chActive).symm

/-- Single-slice factor evaluation at vertex `w` and assignment `o` for a slice vector `s`.
Uses `s` on `u` (if `selfActive`) and on `chActive`, and falls back to `f` elsewhere. -/
noncomputable def evalSliceVal (G : SemiMarkovianGraph V U) {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    (u : V) (selfActive : Bool) (chActive : Finset V)
    (f : V → ObsAssign (finDom sz hsz) → ℝ)
    (s : SliceIdx G sz u selfActive chActive → ℝ)
    (w : V) (o : ObsAssign (finDom sz hsz)) : ℝ :=
  if hwu : w = u then
    if hs : selfActive = true then s (.self hs (fun p => o p.val))
    else f w o
  else if hw : w ∈ chActive then
    if hx : (o w).val < sz w - 1 then
      s (.child ⟨w, hw⟩ ⟨(o w).val, hx⟩ (fun p => o p.val))
    else
      1 - ∑ x : Fin (sz w - 1), s (.child ⟨w, hw⟩ x (fun p => o p.val))
  else
    f w o

lemma evalSliceVal_isPolyIn (G : SemiMarkovianGraph V U) {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    (u : V) (selfActive : Bool) (chActive : Finset V)
    (f : V → ObsAssign (finDom sz hsz) → ℝ) (w : V) (o : ObsAssign (finDom sz hsz)) :
    IsPolyIn (fun s => evalSliceVal G u selfActive chActive f s w o) := by
  unfold evalSliceVal
  split_ifs
  · exact isPolyIn_coord _
  · exact isPolyIn_const _
  · exact isPolyIn_coord _
  · exact isPolyIn_sub (isPolyIn_const 1) (isPolyIn_sum _ _ (fun _ _ => isPolyIn_coord _))
  · exact isPolyIn_const _

/-- Multi-slice positive stochastic table obtained by plugging `sz u - 1` slices
`c : Fin (sz u - 1) → (SliceIdx ... → ℝ)` into `fBase` at `u` (when `selfActive`) and `chActive`.
Every coordinate of `c j` is assumed to lie in `(0, boxHi)` where `boxHi := 1 / (2 * (∑ w, sz w + 2))`. -/
noncomputable def sliceBoxHi (sz : V → ℕ) : ℝ :=
  1 / (2 * ((∑ w : V, sz w : ℕ) + 2 : ℝ))

lemma sliceBoxHi_pos (sz : V → ℕ) : 0 < sliceBoxHi sz := by
  unfold sliceBoxHi; positivity

lemma card_mul_sliceBoxHi_lt_half {sz : V → ℕ} (w : V) :
    ((sz w - 1 : ℕ) : ℝ) * sliceBoxHi sz < 1 / 2 := by
  unfold sliceBoxHi
  have hle : sz w ≤ ∑ z : V, sz z :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  have hlt : ((sz w - 1 : ℕ) : ℝ) < ((∑ z : V, sz z : ℕ) + 2 : ℝ) := by
    have : sz w - 1 < (∑ z : V, sz z) + 2 := by omega
    exact_mod_cast this
  have hden : (0 : ℝ) < 2 * ((∑ z : V, sz z : ℕ) + 2 : ℝ) := by positivity
  rw [mul_one_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Build a strictly positive `StochTable` from `fBase` and `sz u - 1` open-box slice vectors `c`. -/
noncomputable def patchMultiSlice (G : SemiMarkovianGraph V U) {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    (fBase : StochTable G (finDom sz hsz))
    (u : V) (selfActive : Bool) (chActive : Finset V)
    (hch : ∀ w ∈ chActive, G.dir u w)
    (c : Fin (sz u - 1) → SliceIdx G sz u selfActive chActive → ℝ)
    (hc : ∀ j i, 0 < c j i ∧ c j i < sliceBoxHi sz) :
    StochTable G (finDom sz hsz) where
  val w o :=
    if hwu : w = u then
      if hs : selfActive = true then
        if h : (o u).val < sz u - 1 then
          c ⟨(o u).val, h⟩ (.self hs (fun p => o p.val))
        else
          1 - ∑ j : Fin (sz u - 1), c j (.self hs (fun p => o p.val))
      else fBase.val w o
    else if hw : w ∈ chActive then
      if hu : (o u).val < sz u - 1 then
        if hx : (o w).val < sz w - 1 then
          c ⟨(o u).val, hu⟩ (.child ⟨w, hw⟩ ⟨(o w).val, hx⟩ (fun p => o p.val))
        else
          1 - ∑ x : Fin (sz w - 1), c ⟨(o u).val, hu⟩ (.child ⟨w, hw⟩ x (fun p => o p.val))
      else fBase.val w o
    else fBase.val w o
  pos w o := by
    by_cases hwu : w = u
    · simp only [hwu, ↓reduceDIte]
      by_cases hs : selfActive = true
      · simp only [hs, ↓reduceDIte]
        by_cases h : (o u).val < sz u - 1
        · simp only [h, ↓reduceDIte]; exact (hc _ _).1
        · simp only [h, ↓reduceDIte]
          have hsum_lt : ∑ j : Fin (sz u - 1), c j (.self hs (fun p => o p.val)) <
              ((sz u - 1 : ℕ) : ℝ) * sliceBoxHi sz := by
            have hlt : ∑ j : Fin (sz u - 1), c j (.self hs (fun p => o p.val)) <
                ∑ _j : Fin (sz u - 1), sliceBoxHi sz := by
              apply Finset.sum_lt_sum_of_nonempty
              · have := hsz u
                exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              · intro j _; exact (hc j _).2
            simpa [Finset.sum_const, nsmul_eq_mul] using hlt
          linarith [card_mul_sliceBoxHi_lt_half (sz := sz) u]
      · simp only [hs, ↓reduceDIte]; exact fBase.pos u o
    · simp only [hwu, ↓reduceDIte]
      by_cases hw : w ∈ chActive
      · simp only [hw, ↓reduceDIte]
        by_cases hu : (o u).val < sz u - 1
        · simp only [hu, ↓reduceDIte]
          by_cases hx : (o w).val < sz w - 1
          · simp only [hx, ↓reduceDIte]; exact (hc _ _).1
          · simp only [hx, ↓reduceDIte]
            have hsum_lt : ∑ x : Fin (sz w - 1),
                c ⟨(o u).val, hu⟩ (.child ⟨w, hw⟩ x (fun p => o p.val)) <
                ((sz w - 1 : ℕ) : ℝ) * sliceBoxHi sz := by
              have hlt : ∑ x : Fin (sz w - 1),
                  c ⟨(o u).val, hu⟩ (.child ⟨w, hw⟩ x (fun p => o p.val)) <
                  ∑ _x : Fin (sz w - 1), sliceBoxHi sz := by
                apply Finset.sum_lt_sum_of_nonempty
                · have := hsz w
                  exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                · intro x _; exact (hc _ _).2
              simpa [Finset.sum_const, nsmul_eq_mul] using hlt
            linarith [card_mul_sliceBoxHi_lt_half (sz := sz) w]
        · simp only [hu, ↓reduceDIte]; exact fBase.pos w o
      · simp only [hw, ↓reduceDIte]; exact fBase.pos w o
  local_eq w o₁ o₂ hw hdir := by
    by_cases hwu : w = u
    · subst hwu
      simp only [↓reduceDIte]
      by_cases hs : selfActive = true
      · simp only [hs, ↓reduceDIte]
        have hpa : (fun p : {p // G.dir p w} => o₁ p.val) = (fun p : {p // G.dir p w} => o₂ p.val) :=
          funext (fun p => hdir p.val p.2)
        rw [hw, hpa]
      · simp only [hs]; exact fBase.local_eq w o₁ o₂ hw hdir
    · simp only [hwu, ↓reduceDIte]
      by_cases hwm : w ∈ chActive
      · simp only [hwm, ↓reduceDIte]
        have hu_eq : o₁ u = o₂ u := hdir u (hch w hwm)
        have hpa : (fun p : {p // G.dir p w ∧ p ≠ u} => o₁ p.val) =
            (fun p : {p // G.dir p w ∧ p ≠ u} => o₂ p.val) :=
          funext (fun p => hdir p.val p.2.1)
        by_cases hu : (o₁ u).val < sz u - 1
        · have hu₂ : (o₂ u).val < sz u - 1 := hu_eq ▸ hu
          simp only [hu, hu₂, ↓reduceDIte, hu_eq, hw, hpa]
        · have hu₂ : ¬ (o₂ u).val < sz u - 1 := hu_eq ▸ hu
          simp only [hu, hu₂, ↓reduceDIte]; exact fBase.local_eq w o₁ o₂ hw hdir
      · simp only [hwm, ↓reduceDIte]; exact fBase.local_eq w o₁ o₂ hw hdir
  sum_one w o := by
    have hsum_fin : ∀ (n : ℕ) (hn : 2 ≤ n) (g : Fin (n - 1) → ℝ),
        ∑ x : Fin n, (if h : x.val < n - 1 then g ⟨x.val, h⟩ else 1 - ∑ j : Fin (n - 1), g j) = 1 := by
      intro n hn g
      let last : Fin n := ⟨n - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      have hlast : ¬ last.val < n - 1 := by simp [last]
      rw [dif_neg hlast]
      have hrest : ∑ x ∈ Finset.univ.erase last,
          (if h : x.val < n - 1 then g ⟨x.val, h⟩ else 1 - ∑ j : Fin (n - 1), g j) =
          ∑ j : Fin (n - 1), g j := by
        refine Finset.sum_bij
          (fun x hx => ⟨x.val, by
            have hne : x ≠ last := Finset.ne_of_mem_erase hx
            have hlt : x.val < n := x.isLt
            have hvne : x.val ≠ n - 1 := fun e => hne (Fin.ext e)
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun j _ => ⟨⟨j.val, by omega⟩,
            Finset.mem_erase.mpr ⟨fun e => by have := congrArg Fin.val e; dsimp [last] at this; omega,
              Finset.mem_univ _⟩, Fin.ext rfl⟩)
          (fun x hx => by
            have hne : x ≠ last := Finset.ne_of_mem_erase hx
            have hvne : x.val ≠ n - 1 := fun e => hne (Fin.ext e)
            have hlt : x.val < n - 1 := by omega
            simp [hlt])
      rw [hrest]; ring
    by_cases hwu : w = u
    · subst hwu
      simp only [↓reduceDIte]
      by_cases hs : selfActive = true
      · simp only [hs, ↓reduceDIte]
        let o' : ∀ z, Fin (sz z) := o
        have hpa : ∀ x : Fin (sz w),
            (fun p : {p // G.dir p w} => Function.update o' w x p.val) =
            (fun p : {p // G.dir p w} => o' p.val) := by
          intro x; funext p
          have hne : p.val ≠ w := by
            intro e; have hdir := p.2; rw [e] at hdir
            exact G.acyclic w (Relation.TransGen.single hdir)
          exact Function.update_of_ne hne x o'
        show ∑ x : Fin (sz w),
            (if h : (Function.update o' w x w).val < sz w - 1 then
              c ⟨(Function.update o' w x w).val, h⟩ (.self hs (fun p => Function.update o' w x p.val))
            else 1 - ∑ j : Fin (sz w - 1), c j (.self hs (fun p => Function.update o' w x p.val))) = 1
        simp_rw [Function.update_self, hpa]
        exact hsum_fin (sz w) (hsz w) (fun j => c j (.self hs (fun p => o' p.val)))
      · simp only [hs]; exact fBase.sum_one w o
    · simp only [hwu, ↓reduceDIte]
      by_cases hwm : w ∈ chActive
      · simp only [hwm, ↓reduceDIte]
        let o' : ∀ z, Fin (sz z) := o
        have hu_upd : ∀ x : Fin (sz w), Function.update o' w x u = o' u := fun x =>
          Function.update_of_ne (Ne.symm hwu) x o'
        have hpa : ∀ x : Fin (sz w),
            (fun p : {p // G.dir p w ∧ p ≠ u} => Function.update o' w x p.val) =
            (fun p : {p // G.dir p w ∧ p ≠ u} => o' p.val) := by
          intro x; funext p
          have hne : p.val ≠ w := by
            intro e; have hdir := p.2.1; rw [e] at hdir
            exact G.acyclic w (Relation.TransGen.single hdir)
          exact Function.update_of_ne hne x o'
        show ∑ x : Fin (sz w),
            (if hu : (Function.update o' w x u).val < sz u - 1 then
              if hx : (Function.update o' w x w).val < sz w - 1 then
                c ⟨(Function.update o' w x u).val, hu⟩
                  (.child ⟨w, hwm⟩ ⟨(Function.update o' w x w).val, hx⟩ (fun p => Function.update o' w x p.val))
              else 1 - ∑ x' : Fin (sz w - 1), c ⟨(Function.update o' w x u).val, hu⟩
                  (.child ⟨w, hwm⟩ x' (fun p => Function.update o' w x p.val))
            else fBase.val w (Function.update o' w x)) = 1
        simp_rw [hu_upd, Function.update_self, hpa]
        by_cases hu : (o' u).val < sz u - 1
        · simp only [hu, ↓reduceDIte]
          exact hsum_fin (sz w) (hsz w) (fun x => c ⟨(o' u).val, hu⟩ (.child ⟨w, hwm⟩ x (fun p => o' p.val)))
        · simp only [hu, ↓reduceDIte]
          exact fBase.sum_one w o
      · simp only [hwm, ↓reduceDIte]; exact fBase.sum_one w o

/-- On any assignment `o` with `o u = ⟨j, hj⟩` (`j < sz u - 1`), `patchMultiSlice` equals
`evalSliceVal` evaluated at `c j`! -/
lemma patchMultiSlice_eq_evalSliceVal (G : SemiMarkovianGraph V U) {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    (fBase : StochTable G (finDom sz hsz))
    (u : V) (selfActive : Bool) (chActive : Finset V) (hch : ∀ w ∈ chActive, G.dir u w)
    (c : Fin (sz u - 1) → SliceIdx G sz u selfActive chActive → ℝ)
    (hc : ∀ j i, 0 < c j i ∧ c j i < sliceBoxHi sz)
    (j : Fin (sz u - 1)) (w : V) (o : ObsAssign (finDom sz hsz)) (hou : (o u).val = j.val) :
    (patchMultiSlice G fBase u selfActive chActive hch c hc).val w o =
      evalSliceVal G u selfActive chActive fBase.val (c j) w o := by
  have hj : (o u).val < sz u - 1 := hou ▸ j.isLt
  have hfin : (⟨(o u).val, hj⟩ : Fin (sz u - 1)) = j := Fin.ext hou
  unfold patchMultiSlice evalSliceVal
  dsimp only
  by_cases hwu : w = u
  · simp only [hwu, ↓reduceDIte]
    cases selfActive <;> simp [hj, hfin]
  · simp only [hwu, ↓reduceDIte]
    by_cases hwm : w ∈ chActive
    · simp only [hwm, ↓reduceDIte, hj, hfin]
    · simp only [hwm, ↓reduceDIte]

/-- On any assignment `o` with `(o u).val = sz u - 1` (the slack state), if `selfActive = false`,
then `patchMultiSlice` equals `fBase.val` identically (independent of `c`!). -/
lemma patchMultiSlice_eq_base_of_last (G : SemiMarkovianGraph V U) {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    (fBase : StochTable G (finDom sz hsz))
    (u : V) (chActive : Finset V) (hch : ∀ w ∈ chActive, G.dir u w)
    (c : Fin (sz u - 1) → SliceIdx G sz u false chActive → ℝ)
    (hc : ∀ j i, 0 < c j i ∧ c j i < sliceBoxHi sz)
    (w : V) (o : ObsAssign (finDom sz hsz)) (hou : ¬ (o u).val < sz u - 1) :
    (patchMultiSlice G fBase u false chActive hch c hc).val w o = fBase.val w o := by
  unfold patchMultiSlice
  dsimp only
  by_cases hwu : w = u
  · simp [hwu]
  · simp only [hwu, ↓reduceDIte]
    by_cases hwm : w ∈ chActive
    · simp only [hwm, ↓reduceDIte, hou]
    · simp only [hwm, ↓reduceDIte]

/-- **Vector-Valued Single-Node Polynomization (`polynomize_at_node`):**
Given polynomial functions `G_poly : K → (SliceVec → ℝ)` and `H_poly : Row → K → (SliceVec → ℝ)`
on `SliceIdx G sz u selfActive chActive`, if for every `R + 1` open-box slice vectors `c`
there exist scalars `α : Row → ℝ` such that `G_poly k (c i) = ∑ r, α r * H_poly r k (c i)`
for all `i : Fin (R + 1)` and `k : K`, then there exist **fixed** scalars `α : Row → ℝ`
such that `∀ k s, G_poly k s = ∑ r, α r * H_poly r k s` for ALL `s : SliceVec` (including
deterministic/boundary values)! -/
theorem polynomize_at_node {ι Row K : Type*} [Fintype ι] [Fintype Row]
    (hi : ℝ) (hhi : 0 < hi)
    (G_fn : K → (ι → ℝ) → ℝ) (H_fn : Row → K → (ι → ℝ) → ℝ)
    (hG : ∀ k, IsPolyIn (G_fn k)) (hH : ∀ r k, IsPolyIn (H_fn r k))
    (heval : ∀ c : Fin (Fintype.card Row + 1) → (ι → ℝ),
      (∀ i x, 0 < c i x ∧ c i x < hi) →
      ∃ α : Row → ℝ, ∀ (i : Fin (Fintype.card Row + 1)) (k : K),
        G_fn k (c i) = ∑ r : Row, α r * H_fn r k (c i)) :
    ∃ α : Row → ℝ, ∀ (k : K) (s : ι → ℝ), G_fn k s = ∑ r : Row, α r * H_fn r k s := by
  classical
  let eI := Fintype.equivFin ι
  let eR := Fintype.equivFin Row
  let m := Fintype.card ι
  let R := Fintype.card Row
  let a : Fin m → ℝ := fun _ => 0
  let b : Fin m → ℝ := fun _ => hi
  have hab : ∀ t : Fin m, a t < b t := fun _ => hhi
  let gP : K → MvPolynomial (Fin m) ℝ := fun k => (hG k).choose
  let fP : Fin R → K → MvPolynomial (Fin m) ℝ := fun j k => (hH (eR.symm j) k).choose
  obtain ⟨α', hα'⟩ := poly_mem_span_of_eval_mem_span_pi a b hab fP gP (by
    intro c hc
    let c' : Fin (R + 1) → (ι → ℝ) := fun i x => c i (eI x)
    have hc' : ∀ i x, 0 < c' i x ∧ c' i x < hi := fun i x => hc i (eI x)
    obtain ⟨α, hα⟩ := heval c' hc'
    refine ⟨fun j => α (eR.symm j), fun i k => ?_⟩
    have hg : MvPolynomial.eval (c i) (gP k) = G_fn k (c' i) := by
      have h1 := (hG k).choose_spec (c' i)
      have hcomp : c' i ∘ eI.symm = c i := by funext t; simp [c']
      rw [hcomp] at h1; exact h1.symm
    have hf : ∀ j : Fin R, MvPolynomial.eval (c i) (fP j k) = H_fn (eR.symm j) k (c' i) := by
      intro j
      have h1 := (hH (eR.symm j) k).choose_spec (c' i)
      have hcomp : c' i ∘ eI.symm = c i := by funext t; simp [c']
      rw [hcomp] at h1; exact h1.symm
    rw [hg, hα i k]
    simp_rw [hf]
    exact (Equiv.sum_comp eR.symm (fun r => α r * H_fn r k (c' i))).symm)
  refine ⟨fun r => α' (eR r), fun k s => ?_⟩
  have h1 : G_fn k s = MvPolynomial.eval (s ∘ eI.symm) (gP k) := (hG k).choose_spec s
  rw [h1, hα' k, map_sum]
  have hf : ∀ j : Fin R, MvPolynomial.eval (s ∘ eI.symm) (α' j • fP j k) =
      α' j * H_fn (eR.symm j) k s := by
    intro j
    rw [eval_smul_real, ← (hH (eR.symm j) k).choose_spec s]
  simp_rw [hf]
  rw [← Equiv.sum_comp eR.symm (fun r => α' (eR r) * H_fn r k s)]
  apply Finset.sum_congr rfl; intro j _
  rw [Equiv.apply_symm_apply]

/-- **Obstruction-(O1) Vanishing Wrapper (`vanish_at_node_O1`):**
If for every `R` open-box slice vectors `c` there exists `α : Row → ℝ` killing `H_fn r (c i)`
for all `i : Fin R` while reproducing `val = ∑ r, α r * H_fn r s₀` at `s₀`, then `val = 0`! -/
theorem vanish_at_node_O1 {ι Row : Type*} [Fintype ι] [Fintype Row]
    (hi : ℝ) (hhi : 0 < hi)
    (H_fn : Row → (ι → ℝ) → ℝ) (hH : ∀ r, IsPolyIn (H_fn r))
    (s₀ : ι → ℝ) (val : ℝ)
    (hvan : ∀ c : Fin (Fintype.card Row) → (ι → ℝ),
      (∀ i x, 0 < c i x ∧ c i x < hi) →
      ∃ α : Row → ℝ,
        (∀ i : Fin (Fintype.card Row), ∑ r : Row, α r * H_fn r (c i) = 0) ∧
        val = ∑ r : Row, α r * H_fn r s₀) :
    val = 0 := by
  classical
  let eI := Fintype.equivFin ι
  let eR := Fintype.equivFin Row
  let m := Fintype.card ι
  let R := Fintype.card Row
  let fP : Fin R → MvPolynomial (Fin m) ℝ := fun j => (hH (eR.symm j)).choose
  apply eq_zero_of_span_vanish_box (fun _ => (0 : ℝ)) (fun _ => hi) (fun _ => hhi) fP
    (s₀ ∘ eI.symm) val
  intro c hc
  let c' : Fin R → (ι → ℝ) := fun i x => c i (eI x)
  obtain ⟨α, hα0, hval⟩ := hvan c' (fun i x => hc i (eI x))
  refine ⟨fun j => α (eR.symm j), ?_, ?_⟩
  · intro i
    have hf : ∀ j : Fin R, MvPolynomial.eval (c i) (fP j) = H_fn (eR.symm j) (c' i) := by
      intro j
      have h1 := (hH (eR.symm j)).choose_spec (c' i)
      have hcomp : c' i ∘ eI.symm = c i := by funext t; simp [c']
      rw [hcomp] at h1; exact h1.symm
    simp_rw [hf]
    exact (Equiv.sum_comp eR.symm (fun r => α r * H_fn r (c' i))).trans (hα0 i)
  · rw [hval]
    have hf : ∀ j : Fin R, MvPolynomial.eval (s₀ ∘ eI.symm) (fP j) = H_fn (eR.symm j) s₀ :=
      fun j => ((hH (eR.symm j)).choose_spec s₀).symm
    simp_rw [hf]
    exact (Equiv.sum_comp eR.symm (fun r => α r * H_fn r s₀)).symm

end NodePolynomization

end TCTreeClamping
end Causality

