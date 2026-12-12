import Causality.TCAffRelLiftAndDiamondSpan

/-!
# Degree-2 Forest Uniform Cutoff, `C₄` Cyclic Contrast, `k = 11 {3,7,10}` Rank-2 Closure, and Multi-Block `k = 5` Transfer Obstructions (`TCForestDecidabilityAndBlockTransfer`)

Three major structural theorems advancing Goal 2B (degree-2 decidability vs. cycles) and the
last diamond frontier (`k = 11 {3,7,10}` and `k = 5`: `99aacc86`, `a89ae8c6`, `e9acca86`):

## Part 1 — General Single-Block `SplitBox` Transfer & `k = 11 {3,7,10}` Rank-2 Closure
Generalizes Module #118's singleton-only transfer to arbitrary active blocks `B ∈ ℱ`:
* `splitBox_transfer7_block`: 7-step single-block transfer closure for any `B ∈ ℱ`.
* `f99aacc86_no_nested_34`, `a89ae8c6_no_nested_24`, `e9acca86_no_nested_34`: exact 2-wire
  block obstructions on all three residual `k = 5` maximal classes (`{3,4}` on `99aacc86` and
  `e9acca86`, `{2,4}` on `a89ae8c6`).
* `k11_3710_per_anchor_eq`, `k11_3710_cubic_transfer`: exact 9-step cubic-span identity on
  `k = 11 {3,7,10}` using only `{3,7,10}` and model-1 on a single 3-wire block.
* `fin2_symPow_linIndep`: elementary rank-1 functional proof that any `m ≤ n + 1` pairwise
  projectively distinct nonzero vectors in `ℝ²` have linearly independent `n`-th tensor powers.
* `k11_3710_no_rank2_uniform_twin`: **UNCONDITIONAL closure** of `k = 11 {3,7,10}` across ALL
  wire-uniform 2-dimensional cores (arbitrary finite anchor counts `|A₁|, |A₂|`, arbitrary weights,
  arbitrary free ghosts)!

## Part 2 — Degree-2 Forest Boundary-Closed Uniform Dimension Cutoff (`(2(q+1))^n`)
* `IsRootedForest`: exact rooted-forest orientation (`Injective ep₁` + strict parent rank).
* `compressBridge`: purely algebraic dual-basis projection across any forest bridge edge `l₀`
  (no inner products or Analysis imports needed!), preserving all exact-boundary premises and
  target separation while bounding `Fintype.card (Dom' l₀) ≤ max 1 (finrank S_{l₀})`.
* `degree2_forest_uniform_cutoff`: EVERY non-entailing degree-2 forest with `n` factors and `q`
  connected exact-boundary premises has a real counterexample with ALL leg dimensions bounded by
  `(2 * (q + 1)) ^ n`!

## Part 3 — Sharp Cyclic Contrast on the 4-Cycle `C₄`
* `c4_entails_dim1`: on the 4-cycle `C₄` observing all 4 consecutive triples (with cut legs open),
  dimension `1` entails equality of the full contraction (`r³ = 1 → r = 1` over `ℝ`).
* `c4_not_entails_dim2`: at dimension `2`, `I₂` vs `C = [[0, -1], [1, -1]]` (`C³ = I₂`,
  `tr(I₂) = 2 ≠ -1 = tr(C⁴)`) refutes `HyperTNEntails c4Inc c4Prem`.
-/

namespace Causality.TCForestDecidabilityAndBlockTransfer

open Causality.TCGeneralTNGenInv
open Causality.TCDegree2Realification
open Causality.TCK10K12Resolution
open Causality.TCSwapProj
open Causality.TCAffRelLiftAndDiamondSpan
open scoped BigOperators

/-! ==========================================================================
## Part 1 — General Single-Block `SplitBox` Transfer & `k = 11 {3,7,10}` Rank-2 Closure
========================================================================== -/

section SingleBlockTransfer

/-- Single-block core-frame span inclusion: for anchor `b : tw.A₂`, its `B`-wire core product
lies in the real span of model-1's `B`-wire core products. -/
def AnchorInBlockSpan {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (B : Finset (Fin k)) (b : tw.A₂) : Prop :=
  ∃ c : tw.A₁ → ℝ, ∀ y : (∀ i : B, tw.I i),
    (∏ i : B, tw.B₂Core i.val b (y i)) = ∑ a : tw.A₁, c a * (∏ i : B, tw.B₁Core i.val a (y i))

/-- All model-2 anchors lie in model-1's `B`-block core span. -/
def BlockSpanLe₂₁ {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (B : Finset (Fin k)) : Prop :=
  ∀ b : tw.A₂, AnchorInBlockSpan tw B b

/-- Symmetric block span inclusion: all model-1 anchors lie in model-2's `B`-block core span. -/
def BlockSpanLe₁₂ {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (B : Finset (Fin k)) : Prop :=
  ∀ a : tw.A₁, ∃ c : tw.A₂ → ℝ, ∀ y : (∀ i : B, tw.I i),
    (∏ i : B, tw.B₁Core i.val a (y i)) = ∑ b : tw.A₂, c b * (∏ i : B, tw.B₂Core i.val b (y i))

/-- Model-2 state with ONE designated block `B` (`Disjoint U B`) carrying a linear combination
`c : tw.A₁ → ℝ` of model-1 ghosts `v_a` on `B`, model-2 ghosts `u_b` on `U`, and model-2 cores
outside `U ∪ B`. -/
def evalM2StateB {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    (b : tw.A₂) (U B : Finset (Fin k)) (c : tw.A₁ → ℝ) : ℝ :=
  ∑ a : tw.A₁, c a *
    ∑ y : (∀ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.I i),
      (∏ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.B₂Core i.val b (y i)) *
        W (fun i =>
          if hB : i ∈ B then Sum.inr (Sum.inr a)
          else if hU : i ∈ U then Sum.inr (Sum.inl b)
          else Sum.inl (y ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
            fun h => (Finset.mem_union.mp h).elim hU hB⟩⟩))

/-- M2 move (`hX₂`) with a frozen model-1 ghost combination `c` on block `B` (`Disjoint B S`):
`evalM2StateB tw tw.W₁ b (U ∪ S) B c = evalM2StateB tw tw.W₂ b U B c`. -/
lemma evalM2StateB_step_M2 {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (b : tw.A₂) {U S B : Finset (Fin k)} (c : tw.A₁ → ℝ)
    (hS : S ∈ ℱ) (hDisjUS : Disjoint U S) (hDisjBS : Disjoint B S) :
    evalM2StateB tw tw.W₁ b (U ∪ S) B c = evalM2StateB tw tw.W₂ b U B c := by
  unfold evalM2StateB
  apply Finset.sum_congr rfl; intro a _
  congr 1
  have hUS : (U ∪ S) ∪ B = (U ∪ B) ∪ S := by ext i; simp [or_comm]
  have hPart : Finset.univ \ (U ∪ B) = S ∪ (Finset.univ \ ((U ∪ S) ∪ B)) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hS_i : i ∈ S
    · have hU_i : i ∉ U := Finset.disjoint_right.mp hDisjUS hS_i
      have hB_i : i ∉ B := Finset.disjoint_right.mp hDisjBS hS_i
      simp [hS_i, hU_i, hB_i]
    · simp [hS_i]
  have hDisjR : Disjoint S (Finset.univ \ ((U ∪ S) ∪ B)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
  let eSplit : (∀ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.I i) ≃
      (∀ i : S, tw.I i) × (∀ i : (Finset.univ \ ((U ∪ S) ∪ B) : Finset (Fin k)), tw.I i) :=
    { toFun := fun y =>
        (fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_left _ i.2⟩,
         fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_right _ i.2⟩)
      invFun := fun p i =>
        if hS_i : i.val ∈ S then p.1 ⟨i.val, hS_i⟩
        else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => by
            have h1 := (Finset.mem_sdiff.mp i.2).2
            rw [hUS] at h
            exact (Finset.mem_union.mp h).elim h1 hS_i⟩⟩
      left_inv := fun y => by funext i; by_cases h : i.val ∈ S <;> simp [h]
      right_inv := fun p => by
        cases p with | mk p₁ p₂ =>
        ext i
        · simp [i.2]
        · have h : i.val ∉ S := fun hS_i =>
            (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hS_i))
          simp [h] }
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro yR _
  let bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
    fun i =>
      if hB_i : i.val ∈ B then Sum.inr (Sum.inr a)
      else if hU : i.val ∈ U then Sum.inr (Sum.inl b)
      else Sum.inl (yR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => by
          rw [hUS] at h
          rcases Finset.mem_union.mp h with hUB | hS_i
          · exact (Finset.mem_union.mp hUB).elim hU hB_i
          · exact (Finset.mem_sdiff.mp i.2).2 hS_i⟩⟩)
  have hX := tw.hX₂ S hS b bR
  have hL : tw.W₁ (fun i =>
        if hB_i : i ∈ B then Sum.inr (Sum.inr a)
        else if hU : i ∈ U ∪ S then Sum.inr (Sum.inl b)
        else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          fun h => (Finset.mem_union.mp h).elim hU hB_i⟩⟩)) =
      tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b)) bR) := by
    apply congrArg tw.W₁; funext i; unfold mergeSub
    by_cases hS_i : i ∈ S
    · have hB_i : i ∉ B := Finset.disjoint_right.mp hDisjBS hS_i
      have hUS_i : i ∈ U ∪ S := Finset.mem_union_right U hS_i
      simp [hS_i, hUS_i, hB_i]
    · by_cases hB_i : i ∈ B
      · simp [hS_i, hB_i, bR]
      · by_cases hU_i : i ∈ U <;> simp [hS_i, hB_i, hU_i, bR]
  rw [hL, hX, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro yS _
  have hprod : (∏ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.B₂Core i.val b (eSplit.symm (yS, yR) i)) =
      (∏ i : (Finset.univ \ ((U ∪ S) ∪ B) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
      (∏ i : S, tw.B₂Core i.val b (yS i)) := by
    let eCast : ↥(S ∪ (Finset.univ \ ((U ∪ S) ∪ B))) ≃ ↥(Finset.univ \ (U ∪ B)) :=
      { toFun := fun i => ⟨i.val, by rw [hPart]; exact i.2⟩
        invFun := fun i => ⟨i.val, by rw [← hPart]; exact i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.prod_comp eCast, prod_subtype_union_disjoint hDisjR, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      have h : i.val ∉ S := fun hS_i =>
        (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hS_i))
      simp [eCast, eSplit, h]
    · apply Finset.prod_congr rfl; intro i _
      simp [eCast, eSplit, i.2]
  have harg : (fun i : Fin k =>
        if hB_i : i ∈ B then Sum.inr (Sum.inr a)
        else if hU : i ∈ U then Sum.inr (Sum.inl b)
        else Sum.inl (eSplit.symm (yS, yR) ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          fun h => (Finset.mem_union.mp h).elim hU hB_i⟩⟩)) =
      mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (yS i)) bR := by
    funext i; unfold mergeSub
    by_cases hS_i : i ∈ S
    · have hB_i : i ∉ B := Finset.disjoint_right.mp hDisjBS hS_i
      have hU_i : i ∉ U := Finset.disjoint_right.mp hDisjUS hS_i
      simp [hS_i, hB_i, hU_i, eSplit]
    · by_cases hB_i : i ∈ B
      · simp [hS_i, hB_i, bR]
      · by_cases hU_i : i ∈ U
        · simp [hS_i, hB_i, hU_i, bR]
        · simp [hS_i, hB_i, hU_i, bR, eSplit]
  rw [hprod, harg, mul_assoc]

/-- General M1 block linear-combination move: if `B ∈ ℱ`, `Disjoint U B`, and
`∀ y, (∏ i : B, B₂Core i b (y i)) = ∑ a, c a * (∏ i : B, B₁Core i a (y i))`, then
`evalM2State tw tw.W₁ b U = evalM2StateB tw tw.W₂ b U B c`! -/
lemma evalM2State_step_M1_block {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (b : tw.A₂) (U B : Finset (Fin k)) (c : tw.A₁ → ℝ)
    (hB : B ∈ ℱ) (hDisj : Disjoint U B)
    (hspan : ∀ y : (∀ i : B, tw.I i),
      (∏ i : B, tw.B₂Core i.val b (y i)) = ∑ a : tw.A₁, c a * (∏ i : B, tw.B₁Core i.val a (y i))) :
    evalM2State tw tw.W₁ b U = evalM2StateB tw tw.W₂ b U B c := by
  unfold evalM2State evalM2StateB
  have hPart : Finset.univ \ U = B ∪ (Finset.univ \ (U ∪ B)) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hB_i : i ∈ B
    · have hU_i : i ∉ U := Finset.disjoint_right.mp hDisj hB_i
      simp [hB_i, hU_i]
    · simp [hB_i]
  have hDisjB : Disjoint B (Finset.univ \ (U ∪ B)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right U h1)
  let eSplit : (∀ i : (Finset.univ \ U : Finset (Fin k)), tw.I i) ≃
      (∀ i : B, tw.I i) × (∀ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.I i) :=
    { toFun := fun y =>
        (fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_left _ i.2⟩,
         fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_right _ i.2⟩)
      invFun := fun p i =>
        if hB_i : i.val ∈ B then p.1 ⟨i.val, hB_i⟩
        else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hm => (Finset.mem_union.mp hm).elim (Finset.mem_sdiff.mp i.2).2 hB_i⟩⟩
      left_inv := fun y => by funext i; by_cases h : i.val ∈ B <;> simp [h]
      right_inv := fun p => by
        cases p with | mk yB yR =>
        ext i
        · simp [i.2]
        · have h : i.val ∉ B := fun hB_i =>
            (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_right U hB_i)
          simp [h] }
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rw [show (∑ a : tw.A₁, c a *
        ∑ yR : (∀ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.I i),
          (∏ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
            tw.W₂ (fun i =>
              if hB_i : i ∈ B then Sum.inr (Sum.inr a)
              else if hU : i ∈ U then Sum.inr (Sum.inl b)
              else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
                fun h => (Finset.mem_union.mp h).elim hU hB_i⟩⟩))) =
      ∑ yR : (∀ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.I i),
        (∏ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
          ∑ a : tw.A₁, c a *
            tw.W₂ (fun i =>
              if hB_i : i ∈ B then Sum.inr (Sum.inr a)
              else if hU : i ∈ U then Sum.inr (Sum.inl b)
              else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
                fun h => (Finset.mem_union.mp h).elim hU hB_i⟩⟩)) by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro yR _
    apply Finset.sum_congr rfl; intro a _; ring]
  apply Finset.sum_congr rfl; intro yR _
  let bR : ∀ i : (Finset.univ \ B : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
    fun i =>
      if hU : i.val ∈ U then Sum.inr (Sum.inl b)
      else Sum.inl (yR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_union.mp h).elim hU (Finset.mem_sdiff.mp i.2).2⟩⟩)
  have h1 : ∀ a : tw.A₁,
      tw.W₂ (fun i =>
        if hB_i : i ∈ B then Sum.inr (Sum.inr a)
        else if hU : i ∈ U then Sum.inr (Sum.inl b)
        else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          fun h => (Finset.mem_union.mp h).elim hU hB_i⟩⟩)) =
      ∑ yB : (∀ i : B, tw.I i), (∏ i : B, tw.B₁Core i.val a (yB i)) *
        tw.W₁ (fun i => if hU : i ∈ U then Sum.inr (Sum.inl b)
          else Sum.inl (eSplit.symm (yB, yR) ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hU⟩⟩)) := by
    intro a
    have hX := (tw.hX₁ B hB a bR).symm
    have hR : tw.W₂ (fun i =>
          if hB_i : i ∈ B then Sum.inr (Sum.inr a)
          else if hU : i ∈ U then Sum.inr (Sum.inl b)
          else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
            fun h => (Finset.mem_union.mp h).elim hU hB_i⟩⟩)) =
        tw.W₂ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) B (fun _ => Sum.inr (Sum.inr a)) bR) := by
      apply congrArg tw.W₂; funext i; unfold mergeSub
      by_cases hB_i : i ∈ B
      · simp [hB_i]
      · by_cases hU : i ∈ U <;> simp [hB_i, hU, bR]
    rw [hR, hX]
    apply Finset.sum_congr rfl; intro yB _
    congr 1
    apply congrArg tw.W₁; funext i; unfold mergeSub
    by_cases hB_i : i ∈ B
    · have hU_i : i ∉ U := Finset.disjoint_right.mp hDisj hB_i
      simp [hB_i, hU_i, eSplit]
    · by_cases hU_i : i ∈ U
      · simp [hB_i, hU_i, bR]
      · simp [hB_i, hU_i, bR, eSplit]
  simp_rw [h1, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro yB _
  have hprod : (∏ i : (Finset.univ \ U : Finset (Fin k)), tw.B₂Core i.val b (eSplit.symm (yB, yR) i)) =
      (∏ i : (Finset.univ \ (U ∪ B) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
      (∏ i : B, tw.B₂Core i.val b (yB i)) := by
    let eCast : ↥(B ∪ (Finset.univ \ (U ∪ B))) ≃ ↥(Finset.univ \ U) :=
      { toFun := fun i => ⟨i.val, by rw [hPart]; exact i.2⟩
        invFun := fun i => ⟨i.val, by rw [← hPart]; exact i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.prod_comp eCast, prod_subtype_union_disjoint hDisjB, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      have h : i.val ∉ B := fun hB_i => (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_right U hB_i)
      simp only [eCast, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
    · apply Finset.prod_congr rfl; intro i _
      simp only [eCast, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, i.2, ↓reduceDIte]
  rw [hprod, hspan yB, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _; ring

/-- **HEADLINE THEOREM 1A (`splitBox_transfer7_block` — General 7-Step Single-Block Closure):**
If `B ∈ ℱ` and `S₁, S₂, S₃, S₄, S₅ ∈ ℱ` satisfy `Disjoint B S₁`, `S₂ ⊆ S₁`, `S₃ ⊆ S₁ \ S₂`,
`Disjoint S₄ (S₁ \ (S₂ ∪ S₃))`, and `S₅ = (S₁ \ (S₂ ∪ S₃)) ∪ S₄`, then:
(1) for every model-2 anchor `b` with `AnchorInBlockSpan tw B b`, `evalM2State tw W₁ b ∅ = evalM2State tw W₂ b ∅`;
(2) hence NO `SplitBoxTwin k ℱ` can satisfy `BlockSpanLe₂₁ tw B`! -/
theorem splitBox_transfer7_block_per_anchor {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (B S₁ S₂ S₃ S₄ S₅ : Finset (Fin k))
    (hB : B ∈ ℱ) (h1 : S₁ ∈ ℱ) (h2 : S₂ ∈ ℱ) (h3 : S₃ ∈ ℱ) (h4 : S₄ ∈ ℱ) (h5 : S₅ ∈ ℱ)
    (hDB1 : Disjoint B S₁) (h21 : S₂ ⊆ S₁) (h31 : S₃ ⊆ S₁ \ S₂)
    (hD4 : Disjoint S₄ (S₁ \ (S₂ ∪ S₃))) (h5eq : S₅ = (S₁ \ (S₂ ∪ S₃)) ∪ S₄)
    (b : tw.A₂) (hspan : AnchorInBlockSpan tw B b) :
    evalM2State tw tw.W₁ b ∅ = evalM2State tw tw.W₂ b ∅ := by
  rcases hspan with ⟨c, hc⟩
  set R₁ := S₁ \ S₂
  set R₂ := S₁ \ (S₂ ∪ S₃)
  have hU1 : ∅ ∪ S₁ = S₁ := Finset.empty_union S₁
  have hU2 : R₁ ∪ S₂ = S₁ := Finset.sdiff_union_of_subset h21
  have hD2 : Disjoint R₁ S₂ := Finset.sdiff_disjoint
  have hDR1B : Disjoint R₁ B :=
    (Finset.disjoint_of_subset_left Finset.sdiff_subset hDB1.symm)
  have hDB2 : Disjoint B S₂ := Finset.disjoint_of_subset_right h21 hDB1
  have hU3 : R₂ ∪ S₃ = R₁ := by
    ext i; simp only [R₂, R₁, Finset.mem_union, Finset.mem_sdiff]
    by_cases h3i : i ∈ S₃
    · rcases Finset.mem_sdiff.mp (h31 h3i) with ⟨h1i, h2i⟩
      simp [h3i, h1i, h2i]
    · simp [h3i]
  have hD3 : Disjoint R₂ S₃ := by
    rw [Finset.disjoint_left]; intro i hi h3i
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h3i)
  have hU5 : ∅ ∪ S₅ = R₂ ∪ S₄ := by rw [Finset.empty_union, h5eq]
  calc evalM2State tw tw.W₁ b ∅
      = evalM2StateB tw tw.W₂ b ∅ B c :=
        evalM2State_step_M1_block tw b ∅ B c hB (Finset.disjoint_empty_left B) hc
    _ = evalM2StateB tw tw.W₁ b (∅ ∪ S₁) B c :=
        (evalM2StateB_step_M2 tw b c h1 (Finset.disjoint_empty_left S₁) hDB1).symm
    _ = evalM2StateB tw tw.W₁ b (R₁ ∪ S₂) B c := by rw [hU1, hU2]
    _ = evalM2StateB tw tw.W₂ b R₁ B c :=
        evalM2StateB_step_M2 tw b c h2 hD2 hDB2
    _ = evalM2State tw tw.W₁ b R₁ :=
        (evalM2State_step_M1_block tw b R₁ B c hB hDR1B hc).symm
    _ = evalM2State tw tw.W₁ b (R₂ ∪ S₃) := by rw [hU3]
    _ = evalM2State tw tw.W₂ b R₂ :=
        evalM2State_step_M2 tw b h3 hD3
    _ = evalM2State tw tw.W₁ b (R₂ ∪ S₄) :=
        (evalM2State_step_M2 tw b h4 hD4.symm).symm
    _ = evalM2State tw tw.W₁ b (∅ ∪ S₅) := by rw [hU5]
    _ = evalM2State tw tw.W₂ b ∅ :=
        evalM2State_step_M2 tw b h5 (Finset.disjoint_empty_left S₅)

theorem splitBox_transfer7_block {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (B S₁ S₂ S₃ S₄ S₅ : Finset (Fin k))
    (hB : B ∈ ℱ) (h1 : S₁ ∈ ℱ) (h2 : S₂ ∈ ℱ) (h3 : S₃ ∈ ℱ) (h4 : S₄ ∈ ℱ) (h5 : S₅ ∈ ℱ)
    (hDB1 : Disjoint B S₁) (h21 : S₂ ⊆ S₁) (h31 : S₃ ⊆ S₁ \ S₂)
    (hD4 : Disjoint S₄ (S₁ \ (S₂ ∪ S₃))) (h5eq : S₅ = (S₁ \ (S₂ ∪ S₃)) ∪ S₄)
    (hspan : BlockSpanLe₂₁ tw B) : False := by
  have hEq : (∑ b : tw.A₂, tw.p₂ b * evalM2State tw tw.W₁ b ∅) =
      (∑ b : tw.A₂, tw.p₂ b * evalM2State tw tw.W₂ b ∅) :=
    Finset.sum_congr rfl (fun b _ => by
      rw [splitBox_transfer7_block_per_anchor tw B S₁ S₂ S₃ S₄ S₅ hB h1 h2 h3 h4 h5
        hDB1 h21 h31 hD4 h5eq b (hspan b)])
  rw [sum_p2_evalM2State_empty, sum_p2_evalM2State_empty] at hEq
  apply tw.hT
  convert hEq using 1
  apply Finset.sum_congr rfl; intro y _
  rw [tw.hK y]

/-- **HEADLINE THEOREM 1B (`f99aacc86_no_nested_34`):**
On `99aacc86`, NO `SplitBoxTwin` can have nested `{3, 4}` core-block spans! -/
theorem f99aacc86_no_nested_34 (tw : SplitBoxTwin 5 F5_99aacc86) :
    ¬ BlockSpanLe₂₁ tw {3, 4} ∧ ¬ BlockSpanLe₁₂ tw {3, 4} := by
  have h : ∀ tw' : SplitBoxTwin 5 F5_99aacc86, ¬ BlockSpanLe₂₁ tw' {3, 4} := fun tw' hspan =>
    splitBox_transfer7_block tw' {3, 4} {0, 1, 2} {0} {1} {1, 3} {1, 2, 3}
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) hspan
  exact ⟨h tw, fun h12 => h (swapModels tw) h12⟩

/-- **HEADLINE THEOREM 1C (`a89ae8c6_no_nested_24`):**
On `a89ae8c6`, NO `SplitBoxTwin` can have nested `{2, 4}` core-block spans! -/
theorem a89ae8c6_no_nested_24 (tw : SplitBoxTwin 5 F5_a89ae8c6) :
    ¬ BlockSpanLe₂₁ tw {2, 4} ∧ ¬ BlockSpanLe₁₂ tw {2, 4} := by
  have h : ∀ tw' : SplitBoxTwin 5 F5_a89ae8c6, ¬ BlockSpanLe₂₁ tw' {2, 4} := fun tw' hspan =>
    splitBox_transfer7_block tw' {2, 4} {0, 1, 3} {0} {1} {1, 2} {1, 2, 3}
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) hspan
  exact ⟨h tw, fun h12 => h (swapModels tw) h12⟩

/-- **HEADLINE THEOREM 1D (`e9acca86_no_nested_34`):**
On `e9acca86`, NO `SplitBoxTwin` can have nested `{3, 4}` core-block spans! -/
theorem e9acca86_no_nested_34 (tw : SplitBoxTwin 5 F5_e9acca86) :
    ¬ BlockSpanLe₂₁ tw {3, 4} ∧ ¬ BlockSpanLe₁₂ tw {3, 4} := by
  have h : ∀ tw' : SplitBoxTwin 5 F5_e9acca86, ¬ BlockSpanLe₂₁ tw' {3, 4} := fun tw' hspan =>
    splitBox_transfer7_block tw' {3, 4} {0, 1, 2} {0} {1} {0, 1, 3} {0, 1, 2, 3}
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) hspan
  exact ⟨h tw, fun h12 => h (swapModels tw) h12⟩

/-! #### Exact 9-Step Cubic-Span Identity & Unconditional Rank-2 Closure on `k = 11 {3, 7, 10}` -/

def B3_k11 : Finset (Fin 11) := {0, 1, 2}

/-- **HEADLINE THEOREM 1E (`k11_3710_per_anchor_eq` — Exact 9-Step Cubic-Span Identity):**
On `k = 11 {3, 7, 10}`, for ANY model-2 anchor `b` whose 3-wire product on `B = {0, 1, 2}` lies
in the real span of model-1's 3-wire products on `B`, an exact 9-step transfer path using ONLY
`{3, 7, 10}` proves `evalM2State tw tw.W₁ b ∅ = evalM2State tw tw.W₂ b ∅`! -/
theorem k11_3710_per_anchor_eq (tw : SplitBoxTwin 11 F11_3710) (b : tw.A₂)
    (hspan : AnchorInBlockSpan tw B3_k11 b) :
    evalM2State tw tw.W₁ b ∅ = evalM2State tw tw.W₂ b ∅ := by
  rcases hspan with ⟨c, hc⟩
  let S₁ : Finset (Fin 11) := {3, 4, 5, 6, 7, 8, 9}
  let S₂ : Finset (Fin 11) := {3, 4, 5}
  let R₁ : Finset (Fin 11) := {6, 7, 8, 9}
  let S₃ : Finset (Fin 11) := {6, 7, 8}
  let R₂ : Finset (Fin 11) := {9}
  let S₄ : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 10}
  let S₅ : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6}
  let R₃ : Finset (Fin 11) := {7, 8, 9, 10}
  let S₆ : Finset (Fin 11) := {0, 1, 2}
  let S₇ : Finset (Fin 11) := {0, 1, 2, 7, 8, 9, 10}
  have hB : B3_k11 ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h1 : S₁ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h2 : S₂ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h3 : S₃ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h4 : S₄ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h5 : S₅ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h6 : S₆ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h7 : S₇ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  calc evalM2State tw tw.W₁ b ∅
      = evalM2StateB tw tw.W₂ b ∅ B3_k11 c :=
        evalM2State_step_M1_block tw b ∅ B3_k11 c hB (by decide) hc
    _ = evalM2StateB tw tw.W₁ b (∅ ∪ S₁) B3_k11 c :=
        (evalM2StateB_step_M2 tw b c h1 (by decide) (by decide)).symm
    _ = evalM2StateB tw tw.W₁ b (R₁ ∪ S₂) B3_k11 c := by
        rw [show (∅ ∪ S₁) = R₁ ∪ S₂ by decide]
    _ = evalM2StateB tw tw.W₂ b R₁ B3_k11 c :=
        evalM2StateB_step_M2 tw b c h2 (by decide) (by decide)
    _ = evalM2State tw tw.W₁ b R₁ :=
        (evalM2State_step_M1_block tw b R₁ B3_k11 c hB (by decide) hc).symm
    _ = evalM2State tw tw.W₁ b (R₂ ∪ S₃) := by
        rw [show R₁ = R₂ ∪ S₃ by decide]
    _ = evalM2State tw tw.W₂ b R₂ :=
        evalM2State_step_M2 tw b h3 (by decide)
    _ = evalM2State tw tw.W₁ b (R₂ ∪ S₄) :=
        (evalM2State_step_M2 tw b h4 (by decide)).symm
    _ = evalM2State tw tw.W₁ b (R₃ ∪ S₅) := by
        rw [show R₂ ∪ S₄ = R₃ ∪ S₅ by decide]
    _ = evalM2State tw tw.W₂ b R₃ :=
        evalM2State_step_M2 tw b h5 (by decide)
    _ = evalM2State tw tw.W₁ b (R₃ ∪ S₆) :=
        (evalM2State_step_M2 tw b h6 (by decide)).symm
    _ = evalM2State tw tw.W₁ b (∅ ∪ S₇) := by
        rw [show R₃ ∪ S₆ = ∅ ∪ S₇ by decide]
    _ = evalM2State tw tw.W₂ b ∅ :=
        evalM2State_step_M2 tw b h7 (by decide)

/-- Cubic-span closure corollary on `k = 11 {3, 7, 10}`. -/
theorem k11_3710_cubic_transfer (tw : SplitBoxTwin 11 F11_3710) :
    ¬ BlockSpanLe₂₁ tw B3_k11 ∧ ¬ BlockSpanLe₁₂ tw B3_k11 := by
  have h : ∀ tw' : SplitBoxTwin 11 F11_3710, ¬ BlockSpanLe₂₁ tw' B3_k11 := fun tw' hspan => by
    have hEq : (∑ b : tw'.A₂, tw'.p₂ b * evalM2State tw' tw'.W₁ b ∅) =
        (∑ b : tw'.A₂, tw'.p₂ b * evalM2State tw' tw'.W₂ b ∅) :=
      Finset.sum_congr rfl (fun b _ => by rw [k11_3710_per_anchor_eq tw' b (hspan b)])
    rw [sum_p2_evalM2State_empty, sum_p2_evalM2State_empty] at hEq
    apply tw'.hT
    convert hEq using 1
    apply Finset.sum_congr rfl; intro y _
    rw [tw'.hK y]
  exact ⟨h tw, fun h12 => h (swapModels tw) h12⟩

/-- Projective direction of a nonzero vector `v : Fin 2 → ℝ`:
`none` if `v 0 = 0`, `some (v 1 / v 0)` if `v 0 ≠ 0`. -/
noncomputable def projDir2 (v : Fin 2 → ℝ) : Option ℝ :=
  if v 0 = 0 then none else some (v 1 / v 0)

/-- Two nonzero vectors in `ℝ²` have distinct projective directions iff their `2 × 2` determinant
`v 1 * w 0 - v 0 * w 1` is nonzero! -/
lemma projDir2_ne_iff_det_ne_zero {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    projDir2 v ≠ projDir2 w ↔ v 1 * w 0 - v 0 * w 1 ≠ 0 := by
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; apply hv; funext i; fin_cases i <;> [exact h.1; exact h.2]
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h; push Not at h; apply hw; funext i; fin_cases i <;> [exact h.1; exact h.2]
  unfold projDir2
  by_cases hv0 : v 0 = 0 <;> by_cases hw0 : w 0 = 0
  · simp [hv0, hw0]
  · have hv1 : v 1 ≠ 0 := hv'.resolve_left (not_not.mpr hv0)
    simp [hv0, hw0, mul_ne_zero hv1 hw0]
  · have hw1 : w 1 ≠ 0 := hw'.resolve_left (not_not.mpr hw0)
    simp [hv0, hw0, mul_ne_zero hv0 hw1]
  · simp only [hv0, hw0, ↓reduceIte, ne_eq, Option.some.injEq]
    constructor
    · intro hne hdet
      apply hne
      have heq : v 1 * w 0 = v 0 * w 1 := sub_eq_zero.mp hdet
      exact (div_eq_div_iff hv0 hw0).mpr (by linarith)
    · intro hdet hdiv
      apply hdet
      have heq := (div_eq_div_iff hv0 hw0).mp hdiv
      linarith

/-- Two nonzero vectors in `ℝ²` with the same projective direction are nonzero scalar multiples! -/
lemma eq_smul_of_projDir2_eq {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (heq : projDir2 v = projDir2 w) :
    ∃ lam : ℝ, w = fun i => lam * v i := by
  have hdet : v 1 * w 0 - v 0 * w 1 = 0 := by
    by_contra hne
    exact ((projDir2_ne_iff_det_ne_zero hv hw).mpr hne) heq
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h1; apply hv; funext i; fin_cases i <;> [exact hv0; exact h1]
    have hw0 : w 0 = 0 := by
      have : v 1 * w 0 = 0 := by rw [hv0] at hdet; linarith
      exact (mul_eq_zero.mp this).resolve_left hv1
    refine ⟨w 1 / v 1, ?_⟩
    funext i; fin_cases i
    · simp [hv0, hw0]
    · simp [div_mul_cancel₀ _ hv1]
  · refine ⟨w 0 / v 0, ?_⟩
    funext i; fin_cases i
    · simp [div_mul_cancel₀ _ hv0]
    · change w 1 = w 0 / v 0 * v 1
      have h1 : v 0 * w 1 = w 0 * v 1 := by linarith
      rw [div_mul_eq_mul_div, eq_div_iff hv0]
      linarith

/-- **HEADLINE THEOREM 1F (`fin2_symPow_linIndep`):**
For ANY `n ≥ 1` and ANY `m ≤ n + 1` nonzero vectors `v : Fin m → Fin 2 → ℝ` with pairwise distinct
projective directions, their `n`-th tensor powers `fun y : Fin n → Fin 2 => ∏ t, v j (y t)` are
**linearly independent** over `ℝ`! (Elementary rank-1 functional proof: zero matrices/polynomials!) -/
theorem fin2_symPow_linIndep {n m : ℕ} (hmn : m ≤ n + 1)
    (v : Fin m → Fin 2 → ℝ) (hnz : ∀ j, v j ≠ 0)
    (hdist : Function.Injective (fun j => projDir2 (v j))) :
    LinearIndependent ℝ (fun j : Fin m => fun y : (Fin n → Fin 2) => ∏ t : Fin n, v j (y t)) := by
  rw [Fintype.linearIndependent_iff]
  intro α hsum j₀
  -- List the `m - 1` indices `j ≠ j₀` via `Fin (m - 1) ↪ Fin m` avoiding `j₀`
  let others : Fin (m - 1) → Fin m := fun r =>
    if h : r.val < j₀.val then ⟨r.val, by have := j₀.2; omega⟩ else ⟨r.val + 1, by have := r.2; have := j₀.2; omega⟩
  have hothers_ne : ∀ r : Fin (m - 1), others r ≠ j₀ := by
    intro r h
    have hv := congrArg Fin.val h
    dsimp only [others] at hv
    split_ifs at hv <;> simp only [] at hv <;> omega
  have hothers_surj : ∀ j : Fin m, j ≠ j₀ → ∃ r : Fin (m - 1), others r = j := by
    intro j hj
    by_cases hlt : j.val < j₀.val
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      ext; dsimp only [others]; simp [hlt]
    · have hgt : j₀.val < j.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hj (Fin.ext heq.symm))
      refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
      ext; dsimp only [others]
      have hnot : ¬ (j.val - 1 < j₀.val) := by omega
      simp only [hnot, ↓reduceDIte]; omega
  -- Define rank-1 annihilator covector `φ : Fin n → Fin 2 → ℝ`
  let φ : Fin n → Fin 2 → ℝ := fun t =>
    if ht : t.val < m - 1 then
      let j := others ⟨t.val, ht⟩
      fun b => if b = 0 then v j 1 else -v j 0
    else
      fun b => v j₀ b
  -- Contract `hsum` against `fun y => ∏ t, φ t (y t)`!
  have hcontr : (∑ y : (Fin n → Fin 2), (∏ t : Fin n, φ t (y t)) *
      (∑ j : Fin m, α j * ∏ t : Fin n, v j (y t))) = 0 := by
    apply Finset.sum_eq_zero; intro y _
    have hy := congrFun hsum y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
    rw [hy, mul_zero]
  -- Swap sums and factor via `Fintype.prod_sum`
  have hswap : (∑ y : (Fin n → Fin 2), (∏ t : Fin n, φ t (y t)) *
        (∑ j : Fin m, α j * ∏ t : Fin n, v j (y t))) =
      ∑ j : Fin m, α j * ∏ t : Fin n, (φ t 0 * v j 0 + φ t 1 * v j 1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [show (∑ y : (Fin n → Fin 2), (∏ t : Fin n, φ t (y t)) * (α j * ∏ t : Fin n, v j (y t))) =
        α j * ∑ y : (Fin n → Fin 2), ∏ t : Fin n, (φ t (y t) * v j (y t)) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.prod_mul_distrib]; ring]
    congr 1
    rw [← Fintype.prod_sum (fun t b => φ t b * v j b)]
    apply Finset.prod_congr rfl; intro t _
    rw [Fin.sum_univ_two]
  rw [hswap] at hcontr
  -- All terms `j ≠ j₀` vanish!
  have hzero : ∀ j : Fin m, j ≠ j₀ →
      α j * ∏ t : Fin n, (φ t 0 * v j 0 + φ t 1 * v j 1) = 0 := by
    intro j hj
    rcases hothers_surj j hj with ⟨r, hr⟩
    have hrn : r.val < n := by have := r.2; omega
    have hprod0 : (∏ t : Fin n, (φ t 0 * v j 0 + φ t 1 * v j 1)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨r.val, hrn⟩ : Fin n))
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [φ, r.2, ↓reduceDIte, Fin.eta, hr, ↓reduceIte, h10]
      ring
    rw [hprod0, mul_zero]
  rw [Finset.sum_eq_single j₀ (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ j₀) h)] at hcontr
  -- The `j₀` product is strictly nonzero!
  have hprod_ne : (∏ t : Fin n, (φ t 0 * v j₀ 0 + φ t 1 * v j₀ 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t _
    dsimp only [φ]
    by_cases ht : t.val < m - 1
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ht, ↓reduceDIte, ↓reduceIte, h10]
      have hne_j : others ⟨t.val, ht⟩ ≠ j₀ := hothers_ne ⟨t.val, ht⟩
      have hne_d : projDir2 (v (others ⟨t.val, ht⟩)) ≠ projDir2 (v j₀) := fun h => hne_j (hdist h)
      have hdet := (projDir2_ne_iff_det_ne_zero (hnz _) (hnz j₀)).mp hne_d
      convert hdet using 1; ring
    · simp only [ht, ↓reduceDIte]
      intro hsq
      have h0 : v j₀ 0 = 0 := by nlinarith
      have h1 : v j₀ 1 = 0 := by nlinarith
      apply hnz j₀; funext b; fin_cases b <;> [exact h0; exact h1]
  exact (mul_eq_zero.mp hcontr).resolve_right hprod_ne

/-- Any 4 pairwise projectively distinct nonzero vectors in `ℝ²` span the entire symmetric cube
of `ℝ²` (`∀ w : Fin 2 → ℝ`, `w^{\otimes 3}` is a linear combination of `v_0^{\otimes 3}, ..., v_3^{\otimes 3}`)! -/
lemma fin2_four_dirs_span_cube (v : Fin 4 → Fin 2 → ℝ) (hnz : ∀ j, v j ≠ 0)
    (hdist : Function.Injective (fun j => projDir2 (v j))) (w : Fin 2 → ℝ) :
    ∃ c : Fin 4 → ℝ, ∀ y : (Fin 3 → Fin 2),
      (∏ t : Fin 3, w (y t)) = ∑ j : Fin 4, c j * (∏ t : Fin 3, v j (y t)) := by
  -- Map symmetric cubes into `Fin 4 → ℝ` via `k ↦ w 0 ^ (3 - k) * w 1 ^ k`
  let symVec : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun u k => u 0 ^ (3 - k.val) * u 1 ^ k.val
  have hPow : ∀ (u : Fin 2 → ℝ) (y : Fin 3 → Fin 2),
      (∏ t : Fin 3, u (y t)) =
        symVec u ⟨(Finset.univ.filter (fun t : Fin 3 => y t = 1)).card, by
          have := Finset.card_le_univ (Finset.univ.filter (fun t : Fin 3 => y t = 1))
          simp only [Fintype.card_fin] at this; omega⟩ := by
    intro u y
    have hsplit : (Finset.univ : Finset (Fin 3)) =
        (Finset.univ.filter (fun t : Fin 3 => y t = 0)) ∪
        (Finset.univ.filter (fun t : Fin 3 => y t = 1)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      have hyt := Fin.eq_zero_or_eq_succ (y t)
      rcases hyt with h0 | ⟨k, hk⟩
      · exact Or.inl h0
      · have hk0 : k = 0 := Subsingleton.elim k 0
        exact Or.inr (by rw [hk, hk0]; rfl)
    have hdisj : Disjoint (Finset.univ.filter (fun t : Fin 3 => y t = 0))
        (Finset.univ.filter (fun t : Fin 3 => y t = 1)) := by
      rw [Finset.disjoint_left]; intro t h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact absurd e1 (by decide)
    have hcard : (Finset.univ.filter (fun t : Fin 3 => y t = 0)).card +
        (Finset.univ.filter (fun t : Fin 3 => y t = 1)).card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_univ, Fintype.card_fin]
    have h0card : (Finset.univ.filter (fun t : Fin 3 => y t = 0)).card =
        3 - (Finset.univ.filter (fun t : Fin 3 => y t = 1)).card := by omega
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    have hp0 : (∏ t ∈ Finset.univ.filter (fun t : Fin 3 => y t = 0), u (y t)) =
        u 0 ^ (Finset.univ.filter (fun t : Fin 3 => y t = 0)).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])
    have hp1 : (∏ t ∈ Finset.univ.filter (fun t : Fin 3 => y t = 1), u (y t)) =
        u 1 ^ (Finset.univ.filter (fun t : Fin 3 => y t = 1)).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])
    rw [hp0, hp1, h0card]
  -- Show `symVec ∘ v : Fin 4 → (Fin 4 → ℝ)` is linearly independent, hence spans `Fin 4 → ℝ`!
  have hli : LinearIndependent ℝ (fun j : Fin 4 => symVec (v j)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    have hli3 := fin2_symPow_linIndep (n := 3) (m := 4) (by omega) v hnz hdist
    rw [Fintype.linearIndependent_iff] at hli3
    apply hli3 α
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hy := congrFun hsum ⟨(Finset.univ.filter (fun t : Fin 3 => y t = 1)).card, by
      have := Finset.card_le_univ (Finset.univ.filter (fun t : Fin 3 => y t = 1))
      simp only [Fintype.card_fin] at this; omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
    simpa only [hPow] using hy
  have hspan : Submodule.span ℝ (Set.range (fun j : Fin 4 => symVec (v j))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  have hmem : symVec w ∈ Submodule.span ℝ (Set.range (fun j : Fin 4 => symVec (v j))) := by
    rw [hspan]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  refine ⟨c, fun y => ?_⟩
  rw [hPow w y]
  have hy := congrFun hc ⟨(Finset.univ.filter (fun t : Fin 3 => y t = 1)).card, by
    have := Finset.card_le_univ (Finset.univ.filter (fun t : Fin 3 => y t = 1))
    simp only [Fintype.card_fin] at this; omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
  rw [← hy]
  apply Finset.sum_congr rfl; intro j _
  rw [hPow (v j) y]

open Classical in
/-- **HEADLINE THEOREM 1G (`k11_3710_no_rank2_uniform_twin` — Unconditional Rank-≤ 2 Closure!):**
The symmetric diamond `k = 11 {3, 7, 10}` admits **NO wire-uniform `SplitBoxTwin`** on a
2-dimensional core (`Fin 2`), for **arbitrary** finite anchor sets `A₁, A₂`, arbitrary weights
`p₁, p₂`, and arbitrary free ghosts/sinks `W₁, W₂`! -/
theorem k11_3710_no_rank2_uniform_twin (tw : SplitBoxTwin 11 F11_3710)
    (c₁ : tw.A₁ → Fin 2 → ℝ) (c₂ : tw.A₂ → Fin 2 → ℝ)
    (hI : tw.I = fun _ => Fin 2)
    (hB₁ : ∀ (i : Fin 11) (a : tw.A₁) (y : tw.I i), tw.B₁Core i a y = c₁ a (cast (congrFun hI i) y))
    (hB₂ : ∀ (i : Fin 11) (b : tw.A₂) (y : tw.I i), tw.B₂Core i b y = c₂ b (cast (congrFun hI i) y)) :
    False := by
  -- Transport `B₁Core, B₂Core` directly to `Fin 2` via `cast`
  let D₁ : Finset (Option ℝ) := (Finset.univ.filter (fun a : tw.A₁ => c₁ a ≠ 0)).image (fun a => projDir2 (c₁ a))
  let D₂ : Finset (Option ℝ) := (Finset.univ.filter (fun b : tw.A₂ => c₂ b ≠ 0)).image (fun b => projDir2 (c₂ b))
  -- Helper: converting a `Fin 3 → Fin 2` cubic linear combination to `AnchorInBlockSpan tw B3_k11 b`
  have hCubeToAnchor : ∀ (b : tw.A₂) (lam : tw.A₁ → ℝ),
      (∀ z : Fin 3 → Fin 2, (∏ t : Fin 3, c₂ b (z t)) = ∑ a : tw.A₁, lam a * ∏ t : Fin 3, c₁ a (z t)) →
      AnchorInBlockSpan tw B3_k11 b := by
    intro b lam hlam
    refine ⟨lam, fun y => ?_⟩
    let e3 : Fin 3 ≃ ↥B3_k11 :=
      { toFun := fun t => match t with
          | ⟨0, _⟩ => ⟨0, by decide⟩
          | ⟨1, _⟩ => ⟨1, by decide⟩
          | ⟨2, _⟩ => ⟨2, by decide⟩
        invFun := fun i => ⟨i.val.val, by
          have hi := i.2; revert hi; generalize i.val = x; fin_cases x <;> decide⟩
        left_inv := fun t => by fin_cases t <;> rfl
        right_inv := fun i => by
          rcases i with ⟨x, hx⟩; fin_cases x <;> first | rfl | (exfalso; revert hx; decide) }
    let z : Fin 3 → Fin 2 := fun t => cast (congrFun hI (e3 t).val) (y (e3 t))
    have hL : (∏ i : B3_k11, tw.B₂Core i.val b (y i)) = ∏ t : Fin 3, c₂ b (z t) := by
      rw [← Equiv.prod_comp e3]
      exact Finset.prod_congr rfl (fun t _ => hB₂ (e3 t).val b (y (e3 t)))
    have hR : ∀ a : tw.A₁, (∏ i : B3_k11, tw.B₁Core i.val a (y i)) = ∏ t : Fin 3, c₁ a (z t) := by
      intro a; rw [← Equiv.prod_comp e3]
      exact Finset.prod_congr rfl (fun t _ => hB₁ (e3 t).val a (y (e3 t)))
    rw [hL, hlam z]
    exact Finset.sum_congr rfl (fun a _ => by rw [hR a])
  -- Case 1: Model 1 has ≥ 4 distinct projective directions → spans ALL symmetric cubes!
  by_cases hD1 : 4 ≤ D₁.card
  · rcases Finset.exists_subset_card_eq hD1 with ⟨S4, hS4sub, hS4card⟩
    let e4 : Fin 4 ≃ ↥S4 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS4card])).symm
    have hmem : ∀ j : Fin 4, ∃ a : tw.A₁, c₁ a ≠ 0 ∧ projDir2 (c₁ a) = (e4 j).val := fun j => by
      have hm := hS4sub (e4 j).2
      rcases Finset.mem_image.mp hm with ⟨a, ha, haeq⟩
      exact ⟨a, (Finset.mem_filter.mp ha).2, haeq⟩
    let rep : Fin 4 → tw.A₁ := fun j => (hmem j).choose
    have hrep_nz : ∀ j, c₁ (rep j) ≠ 0 := fun j => (hmem j).choose_spec.1
    have hrep_dir : ∀ j, projDir2 (c₁ (rep j)) = (e4 j).val := fun j => (hmem j).choose_spec.2
    have hrep_inj : Function.Injective (fun j => projDir2 (c₁ (rep j))) := by
      intro j₁ j₂ h; dsimp only at h; rw [hrep_dir, hrep_dir] at h; exact e4.injective (Subtype.ext h)
    have hrep_a_inj : Function.Injective rep := fun j₁ j₂ h => hrep_inj (by dsimp only; rw [h])
    have hAll : BlockSpanLe₂₁ tw B3_k11 := by
      intro b
      rcases fin2_four_dirs_span_cube (fun j => c₁ (rep j)) hrep_nz hrep_inj (c₂ b) with ⟨coeffs, hcoeffs⟩
      refine hCubeToAnchor b (fun a => if h : ∃ j : Fin 4, rep j = a then coeffs h.choose else 0) (fun z => ?_)
      rw [hcoeffs z]
      rw [← Finset.sum_filter_of_ne (p := fun a => ∃ j : Fin 4, rep j = a)]
      · symm
        refine Finset.sum_bij (fun a ha => (Finset.mem_filter.mp ha).2.choose)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ ha₁ a₂ ha₂ heq => by
            have h1 := (Finset.mem_filter.mp ha₁).2.choose_spec
            have h2 := (Finset.mem_filter.mp ha₂).2.choose_spec
            rw [← h1, ← h2, heq])
          (fun j _ => by
            have hm : rep j ∈ Finset.univ.filter (fun a => ∃ j' : Fin 4, rep j' = a) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩
            refine ⟨rep j, hm, hrep_a_inj (Finset.mem_filter.mp hm).2.choose_spec⟩)
          (fun a ha => by
            have hEx := (Finset.mem_filter.mp ha).2
            simp only [hEx, ↓reduceDIte]
            rw [hEx.choose_spec])
      · intro a _ hnz; by_contra hno; simp only [hno, ↓reduceDIte, zero_mul] at hnz; exact hnz rfl
    exact (k11_3710_cubic_transfer tw).1 hAll
  -- Case 2: Model 2 has ≥ 4 distinct projective directions → symmetric via `swapModels`!
  · by_cases hD2 : 4 ≤ D₂.card
    · rcases Finset.exists_subset_card_eq hD2 with ⟨S4, hS4sub, hS4card⟩
      let e4 : Fin 4 ≃ ↥S4 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS4card])).symm
      have hmem : ∀ j : Fin 4, ∃ b : tw.A₂, c₂ b ≠ 0 ∧ projDir2 (c₂ b) = (e4 j).val := fun j => by
        have hm := hS4sub (e4 j).2
        rcases Finset.mem_image.mp hm with ⟨b, hb, hbeq⟩
        exact ⟨b, (Finset.mem_filter.mp hb).2, hbeq⟩
      let rep : Fin 4 → tw.A₂ := fun j => (hmem j).choose
      have hrep_nz : ∀ j, c₂ (rep j) ≠ 0 := fun j => (hmem j).choose_spec.1
      have hrep_dir : ∀ j, projDir2 (c₂ (rep j)) = (e4 j).val := fun j => (hmem j).choose_spec.2
      have hrep_inj : Function.Injective (fun j => projDir2 (c₂ (rep j))) := by
        intro j₁ j₂ h; dsimp only at h; rw [hrep_dir, hrep_dir] at h; exact e4.injective (Subtype.ext h)
      have hrep_b_inj : Function.Injective rep := fun j₁ j₂ h => hrep_inj (by dsimp only; rw [h])
      have hAll12 : BlockSpanLe₁₂ tw B3_k11 := by
        intro a
        rcases fin2_four_dirs_span_cube (fun j => c₂ (rep j)) hrep_nz hrep_inj (c₁ a) with ⟨coeffs, hcoeffs⟩
        refine ⟨fun b => if h : ∃ j : Fin 4, rep j = b then coeffs h.choose else 0, fun y => ?_⟩
        let e3 : Fin 3 ≃ ↥B3_k11 :=
          { toFun := fun t => match t with
              | ⟨0, _⟩ => ⟨0, by decide⟩
              | ⟨1, _⟩ => ⟨1, by decide⟩
              | ⟨2, _⟩ => ⟨2, by decide⟩
            invFun := fun i => ⟨i.val.val, by
              have hi := i.2; revert hi; generalize i.val = x; fin_cases x <;> decide⟩
            left_inv := fun t => by fin_cases t <;> rfl
            right_inv := fun i => by
              rcases i with ⟨x, hx⟩; fin_cases x <;> first | rfl | (exfalso; revert hx; decide) }
        let z : Fin 3 → Fin 2 := fun t => cast (congrFun hI (e3 t).val) (y (e3 t))
        have hL : (∏ i : B3_k11, tw.B₁Core i.val a (y i)) = ∏ t : Fin 3, c₁ a (z t) := by
          rw [← Equiv.prod_comp e3]
          exact Finset.prod_congr rfl (fun t _ => hB₁ (e3 t).val a (y (e3 t)))
        have hR : ∀ b : tw.A₂, (∏ i : B3_k11, tw.B₂Core i.val b (y i)) = ∏ t : Fin 3, c₂ b (z t) := by
          intro b; rw [← Equiv.prod_comp e3]
          exact Finset.prod_congr rfl (fun t _ => hB₂ (e3 t).val b (y (e3 t)))
        rw [hL, hcoeffs z]
        simp_rw [hR]
        rw [← Finset.sum_filter_of_ne (p := fun b => ∃ j : Fin 4, rep j = b)]
        · symm
          refine Finset.sum_bij (fun b hb => (Finset.mem_filter.mp hb).2.choose)
            (fun _ _ => Finset.mem_univ _)
            (fun b₁ hb₁ b₂ hb₂ heq => by
              have h1 := (Finset.mem_filter.mp hb₁).2.choose_spec
              have h2 := (Finset.mem_filter.mp hb₂).2.choose_spec
              rw [← h1, ← h2, heq])
            (fun j _ => by
              have hm : rep j ∈ Finset.univ.filter (fun b => ∃ j' : Fin 4, rep j' = b) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩
              refine ⟨rep j, hm, hrep_b_inj (Finset.mem_filter.mp hm).2.choose_spec⟩)
            (fun b hb => by
              have hEx := (Finset.mem_filter.mp hb).2
              simp only [hEx, ↓reduceDIte]
              rw [hEx.choose_spec])
        · intro b _ hnz; by_contra hno; simp only [hno, ↓reduceDIte, zero_mul] at hnz; exact hnz rfl
      exact (k11_3710_cubic_transfer tw).2 hAll12
    -- Case 3: BOTH `D₁.card ≤ 3` and `D₂.card ≤ 3` → `|(D₁ ∪ D₂)| ≤ 6 ≤ 12`!
    · set D := D₁ ∪ D₂
      have hDcard : D.card ≤ 12 := by
        have h1 : D₁.card ≤ 3 := by omega
        have h2 : D₂.card ≤ 3 := by omega
        have hu : D.card ≤ D₁.card + D₂.card := Finset.card_union_le D₁ D₂
        omega
      -- Canonical nonzero representative vector `uDir d : Fin 2 → ℝ` for every `d : Option ℝ`
      let uDir : Option ℝ → Fin 2 → ℝ := fun d => match d with
        | none => fun b => if b = 0 then 0 else 1
        | some s => fun b => if b = 0 then 1 else s
      have huDir_nz : ∀ d, uDir d ≠ 0 := fun d => by
        cases d with
        | none => intro h; have := congrFun h 1; simp [uDir] at this
        | some s => intro h; have := congrFun h 0; simp [uDir] at this
      have huDir_proj : ∀ d, projDir2 (uDir d) = d := fun d => by
        cases d with
        | none => simp [uDir, projDir2]
        | some s => simp [uDir, projDir2]
      -- Scaling factor `scaleOf v` such that `v = scaleOf v • uDir (projDir2 v)` for every `v ≠ 0`
      let scaleOf : (Fin 2 → ℝ) → ℝ := fun v => if v 0 = 0 then v 1 else v 0
      have hv_eq : ∀ v : Fin 2 → ℝ, v = fun b => scaleOf v * uDir (projDir2 v) b := by
        intro v; funext b
        by_cases hv0 : v 0 = 0
        · fin_cases b <;> simp [scaleOf, uDir, projDir2, hv0]
        · fin_cases b
          · simp [scaleOf, uDir, projDir2, hv0]
          · simp [scaleOf, uDir, projDir2, hv0, mul_div_cancel₀ _ hv0]
      -- Net 11th-power weights on each direction `d ∈ D`
      let netW₁ : Option ℝ → ℝ := fun d =>
        ∑ a ∈ Finset.univ.filter (fun a : tw.A₁ => c₁ a ≠ 0 ∧ projDir2 (c₁ a) = d),
          tw.p₁ a * (scaleOf (c₁ a)) ^ 11
      let netW₂ : Option ℝ → ℝ := fun d =>
        ∑ b ∈ Finset.univ.filter (fun b : tw.A₂ => c₂ b ≠ 0 ∧ projDir2 (c₂ b) = d),
          tw.p₂ b * (scaleOf (c₂ b)) ^ 11
      -- Prove `netW₁ d = netW₂ d` for ALL `d ∈ D` using `fin2_symPow_linIndep` (`n = 11`, `m = D.card ≤ 12`)!
      have hNetEq : ∀ d ∈ D, netW₁ d = netW₂ d := by
        let eD : Fin D.card ≃ ↥D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
        have hli11 := fin2_symPow_linIndep (n := 11) (m := D.card) hDcard
          (fun j => uDir (eD j).val) (fun j => huDir_nz _)
          (fun j₁ j₂ h => by
            dsimp only at h; rw [huDir_proj, huDir_proj] at h; exact eD.injective (Subtype.ext h))
        rw [Fintype.linearIndependent_iff] at hli11
        have hdiff0 : ∀ j : Fin D.card, netW₁ (eD j).val - netW₂ (eD j).val = 0 := by
          apply hli11 (fun j => netW₁ (eD j).val - netW₂ (eD j).val)
          funext y
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          -- Express `∑ d ∈ D, netW₁ d * ∏ uDir d = ∑ a, p₁ a * ∏ c₁ a`
          have hGroup : ∀ {A : Type} [Fintype A] (pA : A → ℝ) (cA : A → Fin 2 → ℝ)
              (hSub : ∀ a, cA a ≠ 0 → projDir2 (cA a) ∈ D),
              (∑ d ∈ D, (∑ a ∈ Finset.univ.filter (fun a => cA a ≠ 0 ∧ projDir2 (cA a) = d),
                  pA a * (scaleOf (cA a)) ^ 11) * (∏ t : Fin 11, uDir d (y t))) =
              ∑ a : A, pA a * ∏ t : Fin 11, cA a (y t) := by
            intro A _ pA cA hSub
            have h1 : ∀ d ∈ D,
                (∑ a ∈ Finset.univ.filter (fun a => cA a ≠ 0 ∧ projDir2 (cA a) = d),
                  pA a * (scaleOf (cA a)) ^ 11) * (∏ t : Fin 11, uDir d (y t)) =
                ∑ a ∈ Finset.univ.filter (fun a => cA a ≠ 0 ∧ projDir2 (cA a) = d),
                  pA a * ∏ t : Fin 11, cA a (y t) := by
              intro d _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro a ha
              have hd := (Finset.mem_filter.mp ha).2.2
              have hpr : (∏ t : Fin 11, cA a (y t)) =
                  (scaleOf (cA a)) ^ 11 * ∏ t : Fin 11, uDir d (y t) := by
                conv_lhs =>
                  arg 2; ext t
                  rw [congrFun (hv_eq (cA a)) (y t), hd]
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [hpr]; ring
            calc (∑ d ∈ D, (∑ a ∈ Finset.univ.filter (fun a => cA a ≠ 0 ∧ projDir2 (cA a) = d),
                    pA a * (scaleOf (cA a)) ^ 11) * (∏ t : Fin 11, uDir d (y t)))
                = ∑ d ∈ D, ∑ a ∈ Finset.univ.filter (fun a => cA a ≠ 0 ∧ projDir2 (cA a) = d),
                    pA a * ∏ t : Fin 11, cA a (y t) := Finset.sum_congr rfl h1
              _ = ∑ a ∈ D.biUnion (fun d => Finset.univ.filter (fun a => cA a ≠ 0 ∧ projDir2 (cA a) = d)),
                    pA a * ∏ t : Fin 11, cA a (y t) := (Finset.sum_biUnion (fun d₁ _ d₂ _ hne => by
                  change Disjoint _ _
                  rw [Finset.disjoint_left]; intro a ha1 ha2
                  exact hne ((Finset.mem_filter.mp ha1).2.2.symm.trans (Finset.mem_filter.mp ha2).2.2))).symm
              _ = ∑ a : A, pA a * ∏ t : Fin 11, cA a (y t) := by
                  symm
                  rw [← Finset.sum_filter_of_ne (p := fun a => cA a ≠ 0)]
                  · apply Finset.sum_congr _ (fun _ _ => rfl)
                    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
                    exact ⟨fun hnz => ⟨projDir2 (cA a), hSub a hnz, hnz, rfl⟩,
                           fun ⟨_, _, hnz, _⟩ => hnz⟩
                  · intro a _ hnz; by_contra h0
                    have hp0 : (∏ t : Fin 11, cA a (y t)) = 0 :=
                      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 11)) (by simp [h0])
                    rw [hp0, mul_zero] at hnz; exact hnz rfl
          have hS1 := hGroup tw.p₁ c₁ (fun a hnz => Finset.mem_union_left D₂
            (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnz⟩, rfl⟩))
          have hS2 := hGroup tw.p₂ c₂ (fun b hnz => Finset.mem_union_right D₁
            (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnz⟩, rfl⟩))
          -- Pull `tw.hK` at `cast⁻¹ y`
          let yI : ∀ i : Fin 11, tw.I i := fun i => cast (congrFun hI i).symm (y i)
          have hKy := tw.hK yI
          have hK1 : (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 11, tw.B₁Core i a (yI i)) =
              ∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 11, c₁ a (y i) :=
            Finset.sum_congr rfl (fun a _ => congrArg (tw.p₁ a * ·)
              (Finset.prod_congr rfl (fun i _ => by rw [hB₁ i a (yI i)]; simp [yI])))
          have hK2 : (∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 11, tw.B₂Core i b (yI i)) =
              ∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 11, c₂ b (y i) :=
            Finset.sum_congr rfl (fun b _ => congrArg (tw.p₂ b * ·)
              (Finset.prod_congr rfl (fun i _ => by rw [hB₂ i b (yI i)]; simp [yI])))
          rw [hK1, hK2] at hKy
          calc (∑ j : Fin D.card, (netW₁ (eD j).val - netW₂ (eD j).val) * ∏ t : Fin 11, uDir (eD j).val (y t))
              = ∑ d : ↥D, (netW₁ d.val - netW₂ d.val) * ∏ t : Fin 11, uDir d.val (y t) :=
                Equiv.sum_comp eD (fun d : ↥D => (netW₁ d.val - netW₂ d.val) * ∏ t : Fin 11, uDir d.val (y t))
            _ = (∑ d ∈ D, netW₁ d * ∏ t : Fin 11, uDir d (y t)) -
                (∑ d ∈ D, netW₂ d * ∏ t : Fin 11, uDir d (y t)) := by
                rw [Finset.sum_coe_sort D (fun d => (netW₁ d - netW₂ d) * ∏ t : Fin 11, uDir d (y t))]
                simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
            _ = 0 := by rw [hS1, hS2, hKy, sub_self]
        intro d hd
        exact sub_eq_zero.mp (by simpa [Equiv.apply_symm_apply] using hdiff0 (eD.symm ⟨d, hd⟩))
      -- Now evaluate `W₁(K) - W₂(K)` grouped by direction `d ∈ D`!
      -- For every `d ∈ D` with `netW₂ d ≠ 0`, `netW₁ d = netW₂ d ≠ 0`, so `∃ a, c₁ a` has direction `d`,
      -- hence EVERY `b` in direction `d` satisfies `AnchorInBlockSpan tw B3_k11 b`!
      have hDirEq : ∀ d ∈ D,
          (∑ b ∈ Finset.univ.filter (fun b : tw.A₂ => c₂ b ≠ 0 ∧ projDir2 (c₂ b) = d),
            tw.p₂ b * evalM2State tw tw.W₁ b ∅) =
          (∑ b ∈ Finset.univ.filter (fun b : tw.A₂ => c₂ b ≠ 0 ∧ projDir2 (c₂ b) = d),
            tw.p₂ b * evalM2State tw tw.W₂ b ∅) := by
        intro d hd
        by_cases hW0 : netW₂ d = 0
        · -- Both sides factor as `netW₂ d * (evaluation on uDir d) = 0`!
          have hFac : ∀ (W : (∀ i : Fin 11, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ),
              (∑ b ∈ Finset.univ.filter (fun b : tw.A₂ => c₂ b ≠ 0 ∧ projDir2 (c₂ b) = d),
                tw.p₂ b * evalM2State tw W b ∅) =
              netW₂ d * ∑ y : (∀ i : Fin 11, tw.I i),
                (∏ i : Fin 11, uDir d (cast (congrFun hI i) (y i))) * W (fun i => Sum.inl (y i)) := by
            intro W
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b hb
            have hdb := (Finset.mem_filter.mp hb).2.2
            -- Express `evalM2State tw W b ∅ = (scaleOf (c₂ b))^11 * ∑ y, (∏ uDir d) * W(y)`
            have hEm : evalM2State tw W b ∅ =
                (scaleOf (c₂ b)) ^ 11 * ∑ y : (∀ i : Fin 11, tw.I i),
                  (∏ i : Fin 11, uDir d (cast (congrFun hI i) (y i))) * W (fun i => Sum.inl (y i)) := by
              unfold evalM2State
              let e0 : (∀ i : (Finset.univ \ (∅ : Finset (Fin 11)) : Finset (Fin 11)), tw.I i) ≃ (∀ i : Fin 11, tw.I i) :=
                { toFun := fun f i => f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_empty i⟩⟩
                  invFun := fun f i => f i.val
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [← Equiv.sum_comp e0.symm, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro y _
              have hpr : (∏ i : (Finset.univ \ (∅ : Finset (Fin 11)) : Finset (Fin 11)), tw.B₂Core i.val b (e0.symm y i)) =
                  (scaleOf (c₂ b)) ^ 11 * ∏ i : Fin 11, uDir d (cast (congrFun hI i) (y i)) := by
                have h1 : (∏ i : (Finset.univ \ (∅ : Finset (Fin 11)) : Finset (Fin 11)), tw.B₂Core i.val b (e0.symm y i)) =
                    ∏ i : Fin 11, c₂ b (cast (congrFun hI i) (y i)) := by
                  refine Finset.prod_bij (fun i _ => i.val)
                    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
                    (fun i _ => ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_empty i⟩⟩, Finset.mem_univ _, rfl⟩)
                    (fun i _ => hB₂ i.val b (e0.symm y i))
                rw [h1]
                conv_lhs =>
                  arg 2; ext i
                  rw [congrFun (hv_eq (c₂ b)) (cast (congrFun hI i) (y i)), hdb]
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [hpr]
              have hWarg : (fun i : Fin 11 => (if hU : i ∈ (∅ : Finset (Fin 11)) then Sum.inr (Sum.inl b)
                    else Sum.inl (e0.symm y ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hU⟩⟩) : tw.I i ⊕ tw.A₂ ⊕ tw.A₁)) =
                  (fun i : Fin 11 => Sum.inl (y i)) := by
                funext i; simp [e0]
              rw [hWarg]; ring
            rw [hEm]; ring
          rw [hFac tw.W₁, hFac tw.W₂, hW0, zero_mul, zero_mul]
        · -- `netW₁ d = netW₂ d ≠ 0`, so `∃ a₀ : tw.A₁` with `c₁ a₀ ≠ 0` and `projDir2 (c₁ a₀) = d`!
          have hW1nz : netW₁ d ≠ 0 := by rw [hNetEq d hd]; exact hW0
          have hexA : ∃ a₀ : tw.A₁, c₁ a₀ ≠ 0 ∧ projDir2 (c₁ a₀) = d := by
            by_contra hno
            apply hW1nz
            apply Finset.sum_eq_zero; intro a ha
            exact absurd ⟨a, (Finset.mem_filter.mp ha).2⟩ hno
          rcases hexA with ⟨a₀, ha₀nz, ha₀d⟩
          apply Finset.sum_congr rfl; intro b hb
          rcases (Finset.mem_filter.mp hb).2 with ⟨hbnz, hbd⟩
          rcases eq_smul_of_projDir2_eq ha₀nz hbnz (ha₀d.trans hbd.symm) with ⟨lam, hlam⟩
          have hAnc : AnchorInBlockSpan tw B3_k11 b :=
            hCubeToAnchor b (fun a => if a = a₀ then lam ^ 3 else 0) (fun z => by
              have hsum : (∑ a : tw.A₁, (if a = a₀ then lam ^ 3 else 0) * ∏ t : Fin 3, c₁ a (z t)) =
                  lam ^ 3 * ∏ t : Fin 3, c₁ a₀ (z t) := by
                rw [Finset.sum_eq_single a₀]
                · simp
                · intro a _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ a₀) h
              rw [hsum]
              conv_lhs => arg 2; ext t; rw [congrFun hlam (z t)]
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
          rw [k11_3710_per_anchor_eq tw b hAnc]
      -- Sum `hDirEq` over all `d ∈ D` (all `c₂ b = 0` anchors contribute `0`!)
      have hTot : (∑ b : tw.A₂, tw.p₂ b * evalM2State tw tw.W₁ b ∅) =
          (∑ b : tw.A₂, tw.p₂ b * evalM2State tw tw.W₂ b ∅) := by
        have hDrop0 : ∀ (W : (∀ i : Fin 11, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ),
            (∑ b : tw.A₂, tw.p₂ b * evalM2State tw W b ∅) =
            ∑ d ∈ D, ∑ b ∈ Finset.univ.filter (fun b : tw.A₂ => c₂ b ≠ 0 ∧ projDir2 (c₂ b) = d),
              tw.p₂ b * evalM2State tw W b ∅ := by
          intro W
          symm
          rw [← Finset.sum_biUnion (fun d₁ _ d₂ _ hne => by
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro b hb1 hb2
            exact hne ((Finset.mem_filter.mp hb1).2.2.symm.trans (Finset.mem_filter.mp hb2).2.2))]
          symm
          rw [← Finset.sum_filter_of_ne (p := fun b => c₂ b ≠ 0)]
          · apply Finset.sum_congr _ (fun _ _ => rfl)
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            exact ⟨fun hnz => ⟨projDir2 (c₂ b), Finset.mem_union_right D₁
              (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnz⟩, rfl⟩), hnz, rfl⟩,
              fun ⟨_, _, hnz, _⟩ => hnz⟩
          · intro b _ hnz; by_contra h0
            have hE0 : evalM2State tw W b ∅ = 0 := by
              unfold evalM2State
              apply Finset.sum_eq_zero; intro y _
              have hp0 : (∏ i : (Finset.univ \ (∅ : Finset (Fin 11)) : Finset (Fin 11)), tw.B₂Core i.val b (y i)) = 0 := by
                apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩⟩))
                rw [hB₂]; simp [h0]
              rw [hp0, zero_mul]
            rw [hE0, mul_zero] at hnz; exact hnz rfl
        rw [hDrop0 tw.W₁, hDrop0 tw.W₂]
        exact Finset.sum_congr rfl hDirEq
      rw [sum_p2_evalM2State_empty, sum_p2_evalM2State_empty] at hTot
      apply tw.hT
      convert hTot using 1
      apply Finset.sum_congr rfl; intro y _
      rw [tw.hK y]

end SingleBlockTransfer

/-! ==========================================================================
## Part 2 — Degree-2 Forest Boundary-Closed Uniform Dimension Cutoff
========================================================================== -/

section Degree2ForestCutoff

/-- Rooted degree-2 forest orientation: every vertex has at most one parent leg (`Injective ep₁`),
and every leg goes strictly upward in a finite rank function (`rank (ep₁ l) < rank (ep₂ l)`). -/
def IsRootedForest {E L : Type} (ep₁ ep₂ : L → E) : Prop :=
  Function.Injective ep₁ ∧ ∃ rank : E → ℕ, ∀ l : L, rank (ep₁ l) < rank (ep₂ l)

/-- Exact boundary-closed condition for a sub-network `(A, O)`: `O` consists precisely of the
legs crossing the cut `A | Aᶜ`. -/
def IsExactBoundary {E L : Type} [DecidableEq L] (inc : E → Finset L)
    (A : Finset E) (O : Finset L) : Prop :=
  ∀ l : L, l ∈ O ↔ l ∈ A.biUnion inc ∧ ∃ e, e ∉ A ∧ l ∈ inc e

/-- One downward step in a rooted forest: `v` is a child of `u` via leg `l`. -/
def ChildStep {E L : Type} (ep₁ ep₂ : L → E) (u v : E) : Prop :=
  ∃ l : L, ep₁ l = v ∧ ep₂ l = u

open Classical in
/-- Downward subtree rooted at `u : E`. -/
noncomputable def subtree {E L : Type} [Fintype E] (ep₁ ep₂ : L → E) (u : E) : Finset E :=
  Finset.univ.filter (fun v => Relation.ReflTransGen (ChildStep ep₁ ep₂) u v)

open Classical in
lemma mem_subtree_self {E L : Type} [Fintype E] (ep₁ ep₂ : L → E) (u : E) :
    u ∈ subtree ep₁ ep₂ u :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩

open Classical in
lemma subtree_rank_le {E L : Type} [Fintype E] {ep₁ ep₂ : L → E} {rank : E → ℕ}
    (hrank : ∀ l : L, rank (ep₁ l) < rank (ep₂ l)) {u v : E}
    (hv : v ∈ subtree ep₁ ep₂ u) : rank v ≤ rank u := by
  have hpath : Relation.ReflTransGen (ChildStep ep₁ ep₂) u v := (Finset.mem_filter.mp hv).2
  clear hv
  induction hpath with
  | refl => exact le_rfl
  | @tail x y _ hxy ih =>
    rcases hxy with ⟨l, hl1, hl2⟩
    rw [← hl1]
    have hlt := hrank l
    rw [hl2] at hlt
    exact le_trans (le_of_lt hlt) ih

open Classical in
/-- Helper avoiding dependent elimination on `ReflTransGen`: if `v ∈ subtree u` and `v ≠ u`,
then `v` has a parent leg `l` with `ep₁ l = v` and `ep₂ l ∈ subtree u`. -/
lemma subtree_parent_of_ne {E L : Type} [Fintype E] {ep₁ ep₂ : L → E} {u v : E}
    (hv : v ∈ subtree ep₁ ep₂ u) (hne : v ≠ u) :
    ∃ l : L, ep₁ l = v ∧ ep₂ l ∈ subtree ep₁ ep₂ u := by
  have hpath : Relation.ReflTransGen (ChildStep ep₁ ep₂) u v := (Finset.mem_filter.mp hv).2
  rcases Relation.ReflTransGen.cases_tail hpath with rfl | ⟨x, hux, ⟨l, hl1, hl2⟩⟩
  · exact absurd rfl hne
  · exact ⟨l, hl1, hl2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hux⟩⟩

open Classical in
/-- Every leg `l₀` in a rooted forest is a bridge separating `subtree (ep₁ l₀)` from its complement! -/
lemma forest_bridge_cut {E L : Type} [Fintype E] {ep₁ ep₂ : L → E}
    (hF : IsRootedForest ep₁ ep₂) (l₀ : L) :
    ep₁ l₀ ∈ subtree ep₁ ep₂ (ep₁ l₀) ∧
    ep₂ l₀ ∉ subtree ep₁ ep₂ (ep₁ l₀) ∧
    ∀ l : L, l ≠ l₀ → (ep₁ l ∈ subtree ep₁ ep₂ (ep₁ l₀) ↔ ep₂ l ∈ subtree ep₁ ep₂ (ep₁ l₀)) := by
  rcases hF with ⟨hinj, rank, hrank⟩
  refine ⟨mem_subtree_self ep₁ ep₂ (ep₁ l₀), ?_, ?_⟩
  · intro hmem
    have hle := subtree_rank_le hrank hmem
    have hlt := hrank l₀
    omega
  · intro l hne
    constructor
    · intro h1
      have hne_v : ep₁ l ≠ ep₁ l₀ := fun h => hne (hinj h)
      rcases subtree_parent_of_ne h1 hne_v with ⟨l', hl'1, hl'2⟩
      have hll' : l' = l := hinj hl'1
      rwa [← hll']
    · intro h2
      have hpath : Relation.ReflTransGen (ChildStep ep₁ ep₂) (ep₁ l₀) (ep₂ l) :=
        (Finset.mem_filter.mp h2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hpath ⟨l, rfl, rfl⟩⟩

open Classical in
/-- On a rooted forest, if a connected factor set `A` contains `ep₁ l₀` and `l ≠ l₀` crosses
`A | Aᶜ` inside `Left := subtree (ep₁ l₀)`, then `ep₂ l ∈ A`, `ep₁ l ∉ A`, AND `subtree (ep₁ l)`
is completely disjoint from `A`! -/
lemma forest_conn_downward_disjoint {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E}
    (hDeg : IsDegTwo inc ep₁ ep₂) (hF : IsRootedForest ep₁ ep₂)
    {A : Finset E} (hConn : IsFactorConn inc A) {l₀ : L}
    (hRootA : ep₁ l₀ ∈ A) {l : L} (hne : l ≠ l₀)
    (hlLeft : ep₁ l ∈ subtree ep₁ ep₂ (ep₁ l₀))
    (hlCross : (ep₁ l ∈ A ∧ ep₂ l ∉ A) ∨ (ep₂ l ∈ A ∧ ep₁ l ∉ A)) :
    ep₂ l ∈ A ∧ ep₁ l ∉ A ∧ Disjoint (subtree ep₁ ep₂ (ep₁ l)) A := by
  -- Helper: any vertex `v ∈ subtree (ep₁ l)` with `v ∈ A` must force `ep₁ l ∈ A`
  -- Wait: prove first the bridge cut lemma for `l`: `A` cannot meet BOTH `subtree (ep₁ l)` and its
  -- complement WITHOUT containing BOTH `ep₁ l` and `ep₂ l`!
  have hMeetBoth : ∀ {u v : E}, u ∈ A → v ∈ A →
      u ∈ subtree ep₁ ep₂ (ep₁ l) → v ∉ subtree ep₁ ep₂ (ep₁ l) →
      ep₁ l ∈ A ∧ ep₂ l ∈ A := by
    intro u v huA hvA huIn hvOut
    have hpath := hConn.2 u huA v hvA
    -- Walk along `hpath` to the first edge exiting `subtree (ep₁ l)`!
    have hWalk : ∀ {x y : E},
        Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FactorAdj inc a b) x y →
        x ∈ subtree ep₁ ep₂ (ep₁ l) → y ∉ subtree ep₁ ep₂ (ep₁ l) →
        ep₁ l ∈ A ∧ ep₂ l ∈ A := by
      intro x y hp
      induction hp with
      | refl => intro hx hnx; exact absurd hx hnx
      | @tail a b hxa hab ih =>
        intro hx hnb
        by_cases ha : a ∈ subtree ep₁ ep₂ (ep₁ l)
        · -- Edge `(a, b)` exits `subtree (ep₁ l)`! Must be leg `l`!
          rcases hab with ⟨haA, hbA, ⟨l', hl'⟩⟩
          have hl'a : a = ep₁ l' ∨ a = ep₂ l' := (hDeg l').2 a |>.mp (Finset.mem_inter.mp hl').1
          have hl'b : b = ep₁ l' ∨ b = ep₂ l' := (hDeg l').2 b |>.mp (Finset.mem_inter.mp hl').2
          by_cases hll' : l' = l
          · subst hll'
            rcases hl'a with rfl | rfl
            · rcases hl'b with h | rfl
              · exact absurd (h ▸ ha) hnb
              · exact ⟨haA, hbA⟩
            · exact absurd ha (forest_bridge_cut hF l').2.1
          · have hsame := (forest_bridge_cut hF l).2.2 l' hll'
            rcases hl'a with rfl | rfl <;> rcases hl'b with rfl | rfl
            · exact absurd ha hnb
            · exact absurd (hsame.mp ha) hnb
            · exact absurd (hsame.mpr ha) hnb
            · exact absurd ha hnb
        · exact ih hx ha
    exact hWalk hpath huIn hvOut
  -- Notice `ep₁ l₀ ∉ subtree (ep₁ l)` (since `rank (ep₁ l) < rank (ep₁ l₀)`!)
  rcases hF with ⟨hinj, rank, hrank⟩
  have hlt : rank (ep₁ l) < rank (ep₁ l₀) := by
    have hne_v : ep₁ l ≠ ep₁ l₀ := fun h => hne (hinj h)
    rcases subtree_parent_of_ne hlLeft hne_v with ⟨l', hl'1, hl'2⟩
    have hll' : l' = l := hinj hl'1; subst hll'
    exact lt_of_lt_of_le (hrank l') (subtree_rank_le hrank hl'2)
  have hRootOut : ep₁ l₀ ∉ subtree ep₁ ep₂ (ep₁ l) := by
    intro hm; have hle := subtree_rank_le hrank hm; omega
  have hDisj : Disjoint (subtree ep₁ ep₂ (ep₁ l)) A := by
    rw [Finset.disjoint_left]; intro u huSub huA
    have ⟨h1A, h2A⟩ := hMeetBoth huA hRootA huSub hRootOut
    rcases hlCross with ⟨_, h2n⟩ | ⟨_, h1n⟩
    · exact h2n h2A
    · exact h1n h1A
  have h1nA : ep₁ l ∉ A := Finset.disjoint_left.mp hDisj (mem_subtree_self ep₁ ep₂ (ep₁ l))
  have h2A : ep₂ l ∈ A := hlCross.elim (fun h => absurd h.1 h1nA) (fun h => h.1)
  exact ⟨h2A, h1nA, hDisj⟩

open Classical in
/-- Purely algebraic linear projection onto a finite-dimensional subspace `S ⊆ (ι → ℝ)`:
gives `P, Q : Fin (max 1 r) → (ι → ℝ)` (where `r = Module.finrank ℝ S`) such that
`∀ v ∈ S, ∀ w, ∑ k, (∑ j₁, Q k j₁ * v j₁) * (∑ j₂, P k j₂ * w j₂) = ∑ j, v j * w j`!
Uses zero inner products and zero Analysis imports! -/
lemma exists_dual_basis_proj {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (ι → ℝ)) :
    ∃ (P Q : Fin (max 1 (Module.finrank ℝ S)) → ι → ℝ),
      ∀ v ∈ S, ∀ w : ι → ℝ,
        (∑ k : Fin (max 1 (Module.finrank ℝ S)),
          (∑ j₁ : ι, Q k j₁ * v j₁) * (∑ j₂ : ι, P k j₂ * w j₂)) =
        ∑ j : ι, v j * w j := by
  set r := Module.finrank ℝ S
  by_cases hr : r = 0
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun v hv w => ?_⟩
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hr
    rw [hbot, Submodule.mem_bot] at hv
    simp [hv]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hmax : max 1 r = r := Nat.max_eq_right hrpos
    rcases Submodule.exists_isCompl S with ⟨T, hST⟩
    let π : (ι → ℝ) →ₗ[ℝ] S := S.projectionOnto T hST
    let b := Module.finBasis ℝ S
    let P₀ : Fin r → ι → ℝ := fun k j => (b k).val j
    let Q₀ : Fin r → ι → ℝ := fun k j => b.repr (π (Pi.single j (1 : ℝ))) k
    refine ⟨fun k => P₀ (Fin.cast hmax k), fun k => Q₀ (Fin.cast hmax k), fun v hv w => ?_⟩
    rw [← Equiv.sum_comp (finCongr hmax).symm]
    have hQv : ∀ k : Fin r, (∑ j₁ : ι, Q₀ k j₁ * v j₁) = b.repr ⟨v, hv⟩ k := by
      intro k
      have hdecomp : v = ∑ j₁ : ι, v j₁ • Pi.single j₁ (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have hπv : π v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left hST ⟨v, hv⟩
      have hrepr : b.repr ⟨v, hv⟩ = ∑ j₁ : ι, v j₁ • b.repr (π (Pi.single j₁ (1 : ℝ))) := by
        rw [← hπv]
        conv_lhs => rw [hdecomp]
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl; intro j₁ _
        rw [map_smul, map_smul]
      have hSumEval : ∀ (s : Finset ι),
          (∑ j₁ ∈ s, v j₁ • b.repr (π (Pi.single j₁ (1 : ℝ)))) k =
            ∑ j₁ ∈ s, v j₁ * b.repr (π (Pi.single j₁ (1 : ℝ))) k := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.smul_apply,
            smul_eq_mul, ih]
      have hk := congrArg (fun f : Fin r →₀ ℝ => f k) hrepr
      rw [hSumEval Finset.univ] at hk
      rw [hk]; apply Finset.sum_congr rfl; intro j₁ _; dsimp only [Q₀]; ring
    simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq, hQv]
    have hsum_k : ∀ j₂ : ι, (∑ k : Fin r, b.repr ⟨v, hv⟩ k * P₀ k j₂) = v j₂ := by
      intro j₂
      have hb := b.sum_repr ⟨v, hv⟩
      have hj := congrFun (congrArg Subtype.val hb) j₂
      simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, P₀] using hj
    calc (∑ k : Fin r, b.repr ⟨v, hv⟩ k * ∑ j₂ : ι, P₀ k j₂ * w j₂)
        = ∑ j₂ : ι, (∑ k : Fin r, b.repr ⟨v, hv⟩ k * P₀ k j₂) * w j₂ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j₂ _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ j₂ : ι, v j₂ * w j₂ :=
          Finset.sum_congr rfl (fun j₂ _ => by rw [hsum_k j₂])

/-- Updated leg domain replacing leg `l₀` with `Fin d'`, equipped with an automatic `Fintype` instance. -/
def UpdateDom {L : Type} [DecidableEq L] (Dom : L → Type) (l₀ : L) (d' : ℕ) (l : L) : Type :=
  if l = l₀ then Fin d' else Dom l

instance instFintypeUpdateDom {L : Type} [DecidableEq L] (Dom : L → Type)
    [∀ l, Fintype (Dom l)] (l₀ : L) (d' : ℕ) (l : L) : Fintype (UpdateDom Dom l₀ d' l) := by
  unfold UpdateDom; split_ifs <;> infer_instance

/-- Dependent transport along `h : a = b`, definitionally equal to `h ▸ v` without hitting
dependent variables in the local context. -/
@[inline] def eqRecDom {L : Type} (D : L → Type) {a b : L} (h : a = b) (v : D b) : D a :=
  h.symm ▸ v

open Classical in
/-- Single-bridge compression lemma: on a degree-2 rooted forest, compressing ONE bridge leg `l₀`
via dual-basis projection `(P, Q)` onto the span of all child-side vectors preserves EVERY
exact-boundary premise equality AND preserves non-equality of the full target, while achieving
new dimension `max 1 (finrank S_{l₀}) ≤ (2 * (Prem.card + 1)) * max_q (∏_{l ∈ O_q ∩ Left} |Dom l|)`! -/
theorem compressBridge {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (ep₁ ep₂ : L → E)
    (hDeg : IsDegTwo inc ep₁ ep₂) (hF : IsRootedForest ep₁ ep₂)
    (Prem : Finset (Finset E × Finset L))
    (hBnd : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e))
    (hPrem : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2)
    (hNeq : evalFullTN inc T₁ ∅ ≠ evalFullTN inc T₂ ∅)
    (l₀ : L)
    (K : ℕ) (hK : K = 2 * (Prem.card + 1))
    (hPrev : ∀ l : L, l ≠ l₀ → ep₁ l ∈ subtree ep₁ ep₂ (ep₁ l₀) →
      Fintype.card (Dom l) ≤ K ^ (subtree ep₁ ep₂ (ep₁ l)).card) :
    ∃ (d' : ℕ) (T₁' T₂' : ∀ e : E, HNTensor (UpdateDom Dom l₀ d') (inc e)),
      d' ≤ K ^ (subtree ep₁ ep₂ (ep₁ l₀)).card ∧
      (∀ p ∈ Prem, evalSubTN inc T₁' p.1 p.2 = evalSubTN inc T₂' p.1 p.2) ∧
      evalFullTN inc T₁' ∅ ≠ evalFullTN inc T₂' ∅ := by
  set Left := subtree ep₁ ep₂ (ep₁ l₀)
  set Right := Finset.univ \ Left
  set LeftLegs : Finset L := Finset.univ.filter (fun l => l ≠ l₀ ∧ ep₁ l ∈ Left)
  have hCut := forest_bridge_cut hF l₀
  -- Define child-side contraction vector `childVec T A O xL : Dom l₀ → ℝ` for any `(A, O)` with `ep₁ l₀ ∈ A`
  let childVec : (∀ e : E, HNTensor Dom (inc e)) → (A : Finset E) → (O : Finset L) →
      LegAssign Dom (O ∩ LeftLegs) → Dom l₀ → ℝ :=
    fun T A O xL j =>
      ∑ wL : LegAssign Dom (((A ∩ Left).biUnion inc) \ insert l₀ (O ∩ LeftLegs)),
        ∏ e : (A ∩ Left : Finset E), T e.val (fun l =>
          if h0 : l.val = l₀ then h0 ▸ j
          else if hOL : l.val ∈ O ∩ LeftLegs then xL ⟨l.val, hOL⟩
          else wL ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
            by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
               · exact h0 h1
               · exact hOL h2⟩⟩)
  let parentVec : (∀ e : E, HNTensor Dom (inc e)) → (A : Finset E) → (O : Finset L) →
      LegAssign Dom (O \ LeftLegs) → Dom l₀ → ℝ :=
    fun T A O xR j =>
      ∑ wR : LegAssign Dom (((A ∩ Right).biUnion inc) \ insert l₀ (O \ LeftLegs)),
        ∏ e : (A ∩ Right : Finset E), T e.val (fun l =>
          if h0 : l.val = l₀ then h0 ▸ j
          else if hOR : l.val ∈ O \ LeftLegs then xR ⟨l.val, hOR⟩
          else wR ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
            by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
               · exact h0 h1
               · exact hOR h2⟩⟩)
  -- Helper: factorization of `evalSubTN inc T A O x` across bridge `l₀` whenever `ep₁ l₀ ∈ A ∧ ep₂ l₀ ∈ A`
  -- (and `IsExactBoundary inc A O`, so `l₀ ∉ O`!)
  let QSet : Finset (Finset E × Finset L) :=
    (insert (Finset.univ, ∅) Prem).filter (fun q => ep₁ l₀ ∈ q.1 ∧ ep₂ l₀ ∈ q.1)
  have hQBnd : ∀ q ∈ QSet, IsExactBoundary inc q.1 q.2 := by
    intro q hq
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hq).1 with rfl | hP
    · intro l; simp
    · exact hBnd q hP
  -- Subspace `S` spanned by ALL `childVec T_m q.1 q.2 xL` across `m : Bool`, `q ∈ QSet`, `xL`
  let genSet : Finset (Dom l₀ → ℝ) :=
    (Finset.univ : Finset Bool).biUnion (fun m =>
      QSet.biUnion (fun q =>
        (Finset.univ : Finset (LegAssign Dom (q.2 ∩ LeftLegs))).image (fun xL =>
          childVec (if m then T₂ else T₁) q.1 q.2 xL)))
  let S : Submodule ℝ (Dom l₀ → ℝ) := Submodule.span ℝ (genSet : Set (Dom l₀ → ℝ))
  -- Dimension bound: `max 1 (Module.finrank ℝ S) ≤ K ^ Left.card`!
  have hDimLe : max 1 (Module.finrank ℝ S) ≤ K ^ Left.card := by
    have hLeftPos : 1 ≤ Left.card := Finset.one_le_card.mpr ⟨ep₁ l₀, hCut.1⟩
    have hKge2 : 2 ≤ K := by omega
    have h1le : 1 ≤ K ^ Left.card := Nat.one_le_pow _ _ (by omega)
    apply max_le h1le
    have hfr : Module.finrank ℝ S ≤ genSet.card := by
      have h1 := finrank_span_le_card (R := ℝ) (s := (genSet : Set (Dom l₀ → ℝ)))
      simpa using h1
    refine le_trans hfr ?_
    have hBoundQ : ∀ q ∈ QSet, Fintype.card (LegAssign Dom (q.2 ∩ LeftLegs)) ≤ K ^ (Left.card - 1) := by
      intro q hq
      rw [Fintype.card_pi]
      have hKpos : 0 < K := by omega
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hq).1 with rfl | hP
      · rw [Finset.prod_eq_one (fun i _ => absurd (Finset.mem_inter.mp i.2).1 (Finset.notMem_empty _))]
        exact Nat.one_le_pow _ _ hKpos
      · have hqConn := hConn q hP
        have hqBnd := hBnd q hP
        have hqRoot : ep₁ l₀ ∈ q.1 := (Finset.mem_filter.mp hq).2.1
        have hEach : ∀ l ∈ q.2 ∩ LeftLegs,
            ep₂ l ∈ q.1 ∧ ep₁ l ∉ q.1 ∧ Disjoint (subtree ep₁ ep₂ (ep₁ l)) q.1 := by
          intro l hl
          have hlO := (Finset.mem_inter.mp hl).1
          have hlL := (Finset.mem_filter.mp (Finset.mem_inter.mp hl).2).2
          have hlB := (hqBnd l).mp hlO
          rcases Finset.mem_biUnion.mp hlB.1 with ⟨e1, he1, hle1⟩
          rcases hlB.2 with ⟨e2, he2, hle2⟩
          have hc1 := (hDeg l).2 e1 |>.mp hle1
          have hc2 := (hDeg l).2 e2 |>.mp hle2
          have hCross : (ep₁ l ∈ q.1 ∧ ep₂ l ∉ q.1) ∨ (ep₂ l ∈ q.1 ∧ ep₁ l ∉ q.1) := by
            rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
            · exact absurd he1 he2
            · exact Or.inl ⟨he1, he2⟩
            · exact Or.inr ⟨he1, he2⟩
            · exact absurd he1 he2
          exact forest_conn_downward_disjoint hDeg hF hqConn hqRoot hlL.1 hlL.2 hCross
        have hPairDisj : Set.PairwiseDisjoint (↑(q.2 ∩ LeftLegs) : Set L) (fun l => subtree ep₁ ep₂ (ep₁ l)) := by
          intro l₁ hl₁ l₂ hl₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have hAsc : ∀ {x a b : E},
              Relation.ReflTransGen (ChildStep ep₁ ep₂) a x →
              Relation.ReflTransGen (ChildStep ep₁ ep₂) b x →
              Relation.ReflTransGen (ChildStep ep₁ ep₂) a b ∨
              Relation.ReflTransGen (ChildStep ep₁ ep₂) b a := by
            intro x a b ha hb
            induction ha with
            | refl => exact Or.inr hb
            | @tail u w hau huw ih =>
              cases hb with
              | refl => exact Or.inl (Relation.ReflTransGen.tail hau huw)
              | @tail u' _ hbu' hu'w =>
                rcases huw with ⟨l_a, hla1, hla2⟩
                rcases hu'w with ⟨l_b, hlb1, hlb2⟩
                have heq_l : l_a = l_b := hF.1 (hla1.trans hlb1.symm)
                subst heq_l
                have heq_u : u = u' := hla2.symm.trans hlb2
                subst heq_u
                exact ih hbu'
          rcases hAsc (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2 with h12 | h21
          · have h2in1 : ep₂ l₂ ∈ subtree ep₁ ep₂ (ep₁ l₁) :=
              (forest_bridge_cut hF l₁).2.2 l₂ hne.symm |>.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩)
            exact Finset.disjoint_left.mp (hEach l₁ hl₁).2.2 h2in1 (hEach l₂ hl₂).1
          · have h1in2 : ep₂ l₁ ∈ subtree ep₁ ep₂ (ep₁ l₂) :=
              (forest_bridge_cut hF l₂).2.2 l₁ hne |>.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21⟩)
            exact Finset.disjoint_left.mp (hEach l₂ hl₂).2.2 h1in2 (hEach l₁ hl₁).1
        have hSubErase : ∀ l ∈ q.2 ∩ LeftLegs, subtree ep₁ ep₂ (ep₁ l) ⊆ Left.erase (ep₁ l₀) := by
          intro l hl u hu
          have hlL := (Finset.mem_filter.mp (Finset.mem_inter.mp hl).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            Relation.ReflTransGen.trans (Finset.mem_filter.mp hlL.2).2 (Finset.mem_filter.mp hu).2⟩⟩
          intro heq
          exact Finset.disjoint_left.mp (hEach l hl).2.2 (heq ▸ hu) hqRoot
        have hSumCard : (∑ l ∈ q.2 ∩ LeftLegs, (subtree ep₁ ep₂ (ep₁ l)).card) ≤ Left.card - 1 := by
          rw [← Finset.card_biUnion hPairDisj]
          have hsub : (q.2 ∩ LeftLegs).biUnion (fun l => subtree ep₁ ep₂ (ep₁ l)) ⊆ Left.erase (ep₁ l₀) :=
            Finset.biUnion_subset.mpr hSubErase
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_erase_of_mem hCut.1] at hle
        calc (∏ l : ↥(q.2 ∩ LeftLegs), Fintype.card (Dom l.val))
            = ∏ l ∈ q.2 ∩ LeftLegs, Fintype.card (Dom l) := Finset.prod_coe_sort (q.2 ∩ LeftLegs) (fun l => Fintype.card (Dom l))
          _ ≤ ∏ l ∈ q.2 ∩ LeftLegs, K ^ (subtree ep₁ ep₂ (ep₁ l)).card :=
              Finset.prod_le_prod (fun l hl =>
                let hlL := (Finset.mem_filter.mp (Finset.mem_inter.mp hl).2).2
                hPrev l hlL.1 hlL.2)
          _ = K ^ (∑ l ∈ q.2 ∩ LeftLegs, (subtree ep₁ ep₂ (ep₁ l)).card) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ K ^ (Left.card - 1) := Nat.pow_le_pow_right hKpos hSumCard
    have hGenLe : genSet.card ≤ K * K ^ (Left.card - 1) := by
      have h1 : genSet.card ≤ ∑ m : Bool, ∑ q ∈ QSet,
          ((Finset.univ : Finset (LegAssign Dom (q.2 ∩ LeftLegs))).image (fun xL =>
            childVec (if m then T₂ else T₁) q.1 q.2 xL)).card := by
        refine le_trans Finset.card_biUnion_le ?_
        exact Finset.sum_le_sum (fun m _ => Finset.card_biUnion_le)
      have h2 : (∑ m : Bool, ∑ q ∈ QSet,
          ((Finset.univ : Finset (LegAssign Dom (q.2 ∩ LeftLegs))).image (fun xL =>
            childVec (if m then T₂ else T₁) q.1 q.2 xL)).card) ≤
          ∑ _m : Bool, ∑ _q ∈ QSet, K ^ (Left.card - 1) := by
        refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun q hq => ?_))
        have hEqCard : ((Finset.univ : Finset (LegAssign Dom (q.2 ∩ LeftLegs))).image (fun xL =>
            childVec (if m then T₂ else T₁) q.1 q.2 xL)).card ≤
            Fintype.card (LegAssign Dom (q.2 ∩ LeftLegs)) := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (LegAssign Dom (q.2 ∩ LeftLegs))))
            (f := fun xL => childVec (if m then T₂ else T₁) q.1 q.2 xL)
          rwa [Finset.card_univ] at this
        exact le_trans hEqCard (hBoundQ q hq)
      have hQcard : QSet.card ≤ Prem.card + 1 :=
        le_trans (Finset.card_filter_le _ _) (Finset.card_insert_le _ _)
      refine le_trans (le_trans h1 h2) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    refine le_trans hGenLe ?_
    have hexp : Left.card = (Left.card - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ, mul_comm]
  -- Now construct the compressed tensors `T₁', T₂'` using `exists_dual_basis_proj S`!
  set d' := max 1 (Module.finrank ℝ S)
  rcases exists_dual_basis_proj S with ⟨P, Q, hPQ⟩
  let Dom' : L → Type := UpdateDom Dom l₀ d'
  let eOff : ∀ {l : L}, l ≠ l₀ → Dom' l ≃ Dom l := fun hne =>
    Equiv.cast (show Dom' _ = Dom _ from ite_eq_right_iff.mpr (fun h => absurd h hne))
  let eOnEq : Dom' l₀ ≃ Fin d' :=
    Equiv.cast (show Dom' l₀ = Fin d' from ite_eq_left_iff.mpr (fun h => absurd rfl h))
  let castOff : ∀ {l : L}, l ≠ l₀ → Dom' l → Dom l := fun hne v => (eOff hne) v
  let castOffInv : ∀ {l : L}, l ≠ l₀ → Dom l → Dom' l := fun hne v => (eOff hne).symm v
  let castOn : Dom' l₀ → Fin d' := fun v => eOnEq v
  let castOnInv : Fin d' → Dom' l₀ := fun v => eOnEq.symm v
  have hCastOffLR : ∀ {l : L} (hne : l ≠ l₀) (v : Dom' l), castOffInv hne (castOff hne v) = v :=
    fun hne v => (eOff hne).symm_apply_apply v
  have hCastOffRL : ∀ {l : L} (hne : l ≠ l₀) (v : Dom l), castOff hne (castOffInv hne v) = v :=
    fun hne v => (eOff hne).apply_symm_apply v
  have hCastOnLR : ∀ (k : Fin d'), castOn (castOnInv k) = k :=
    fun k => eOnEq.apply_symm_apply k
  have hCastOnRL : ∀ (v : Dom' l₀), castOnInv (castOn v) = v :=
    fun v => eOnEq.symm_apply_apply v
  -- Compress a tensor family `T` on leg `l₀`: contract `ep₁ l₀` with `Q` and `ep₂ l₀` with `P`!
  let compressT : (∀ e : E, HNTensor Dom (inc e)) → (∀ e : E, HNTensor Dom' (inc e)) :=
    fun T e x =>
      if h1 : e = ep₁ l₀ then
        ∑ j : Dom l₀, Q (castOn (x ⟨l₀, h1 ▸ ((hDeg l₀).2 (ep₁ l₀)).mpr (Or.inl rfl)⟩)) j *
          T e (fun l => if hl : l.val = l₀ then hl ▸ j else castOff hl (x l))
      else if h2 : e = ep₂ l₀ then
        ∑ j : Dom l₀, P (castOn (x ⟨l₀, h2 ▸ ((hDeg l₀).2 (ep₂ l₀)).mpr (Or.inr rfl)⟩)) j *
          T e (fun l => if hl : l.val = l₀ then hl ▸ j else castOff hl (x l))
      else
        T e (fun l => castOff (fun hl => by
          have := ((hDeg l₀).2 e).mp (hl ▸ l.2)
          exact this.elim h1 h2) (x l))
  -- Core evaluation lemma for ANY exact-boundary `(A, O)` (either in `Prem` or `(univ, ∅)`):
  -- Case A (`ep₁ l₀ ∈ A ∧ ep₂ l₀ ∈ A`, i.e. `l₀` is internal and `(A, O) ∈ QSet`):
  --   `evalSubTN inc (compressT T_m) A O x' = evalSubTN inc T_m A O (castOff x')`!
  -- Case B (`ep₁ l₀ ∈ A ∧ ep₂ l₀ ∉ A`, i.e. `l₀ ∈ O` on child side):
  --   `evalSubTN inc (compressT T_m) A O x' = ∑ j, Q (castOn (x' l₀)) j * evalSubTN inc T_m A O (x'[l₀ ↦ j])`!
  -- Case C (`ep₁ l₀ ∉ A ∧ ep₂ l₀ ∈ A`, i.e. `l₀ ∈ O` on parent side):
  --   `evalSubTN inc (compressT T_m) A O x' = ∑ j, P (castOn (x' l₀)) j * evalSubTN inc T_m A O (x'[l₀ ↦ j])`!
  -- Case D (`ep₁ l₀ ∉ A ∧ ep₂ l₀ ∉ A`, i.e. `l₀ ∉ A.biUnion inc`):
  --   `evalSubTN inc (compressT T_m) A O x' = evalSubTN inc T_m A O (castOff x')`!
  have hCaseA : ∀ (m : Bool) (A : Finset E) (O : Finset L) (hq : (A, O) ∈ QSet)
      (x' : LegAssign Dom' O),
        evalSubTN inc (compressT (if m then T₂ else T₁)) A O x' =
          evalSubTN inc (if m then T₂ else T₁) A O
            (fun l => castOff (fun hl => by
              have hO := (hQBnd (A, O) hq l.val).mp l.2
              rcases hO.2 with ⟨e, heA, hle⟩
              rcases ((hDeg l₀).2 e).mp (hl ▸ hle) with rfl | rfl
              · exact heA (Finset.mem_filter.mp hq).2.1
              · exact heA (Finset.mem_filter.mp hq).2.2) (x' l)) := by
    intro m A O hq x'
    set T := if m then T₂ else T₁
    have h1A : ep₁ l₀ ∈ A := (Finset.mem_filter.mp hq).2.1
    have h2A : ep₂ l₀ ∈ A := (Finset.mem_filter.mp hq).2.2
    have h0nO : l₀ ∉ O := fun h0 => by
      rcases ((hQBnd (A, O) hq l₀).mp h0).2 with ⟨e, heA, hle⟩
      exact (((hDeg l₀).2 e).mp hle).elim (fun h => heA (h ▸ h1A)) (fun h => heA (h ▸ h2A))
    have h0W : l₀ ∈ (A.biUnion inc) \ O :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ep₁ l₀, h1A, ((hDeg l₀).2 (ep₁ l₀)).mpr (Or.inl rfl)⟩, h0nO⟩
    -- Factor `W := (A.biUnion inc) \ O` into `{l₀} ⊔ WL ⊔ WR`!
    set WL := ((A ∩ Left).biUnion inc) \ insert l₀ (O ∩ LeftLegs)
    set WR := ((A ∩ Right).biUnion inc) \ insert l₀ (O \ LeftLegs)
    have hWPart : (A.biUnion inc) \ O = insert l₀ (WL ∪ WR) := by
      ext l; simp only [WL, WR, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_inter, LeftLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hl0 : l = l₀
      · subst hl0; simp [h0nO]
        exact ⟨ep₁ l, h1A, ((hDeg l).2 (ep₁ l)).mpr (Or.inl rfl)⟩
      · simp only [hl0, false_or]
        constructor
        · rintro ⟨⟨e, heA, hle⟩, hlnO⟩
          by_cases heL : e ∈ Left
          · left
            refine ⟨⟨e, ⟨heA, heL⟩, hle⟩, fun h => hlnO h.1⟩
          · right
            refine ⟨⟨e, ⟨heA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heL⟩⟩, hle⟩, fun h => hlnO h.1⟩
        · rintro (⟨⟨e, ⟨heA, heL⟩, hle⟩, hnot⟩ | ⟨⟨e, ⟨heA, heR⟩, hle⟩, hnot⟩)
          · refine ⟨⟨e, heA, hle⟩, fun hlO => hnot ⟨hlO, hl0, ?_⟩⟩
            rcases ((hDeg l).2 e).mp hle with rfl | rfl
            · exact heL
            · exact (hCut.2.2 l hl0).mpr heL
          · refine ⟨⟨e, heA, hle⟩, fun hlO => hnot ⟨hlO, fun hLL => ?_⟩⟩
            have heL : e ∈ Left := by
              rcases ((hDeg l).2 e).mp hle with rfl | rfl
              · exact hLL.2
              · exact (hCut.2.2 l hl0).mp hLL.2
            exact (Finset.mem_sdiff.mp heR).2 heL
    have hDisjLR : Disjoint WL WR := by
      rw [Finset.disjoint_left]; intro l h1 h2
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h1).1 with ⟨e1, he1, hle1⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1 with ⟨e2, he2, hle2⟩
      have hl0 : l ≠ l₀ := fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _ |> fun hm => h ▸ hm)
      have h1L : ep₁ l ∈ Left := by
        rcases ((hDeg l).2 e1).mp hle1 with rfl | rfl
        · exact (Finset.mem_inter.mp he1).2
        · exact (hCut.2.2 l hl0).mpr (Finset.mem_inter.mp he1).2
      have h2L : e2 ∈ Left := by
        rcases ((hDeg l).2 e2).mp hle2 with rfl | rfl
        · exact h1L
        · exact (hCut.2.2 l hl0).mp h1L
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp he2).2).2 h2L
    have h0nLR : l₀ ∉ WL ∪ WR := by
      intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _)
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self _ _)
    -- Split `A = (A ∩ Left) ⊔ (A ∩ Right)`
    have hAPart : A = (A ∩ Left) ∪ (A ∩ Right) := by
      ext e; simp only [Right, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases h : e ∈ Left <;> simp [h]
    have hADisj : Disjoint (A ∩ Left) (A ∩ Right) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    -- Factor BOTH LHS (over `Fin d'`) and RHS (over `Dom l₀`) into `childVec` and `parentVec`!
    let xL : LegAssign Dom (O ∩ LeftLegs) := fun l =>
      castOff (Finset.mem_filter.mp (Finset.mem_inter.mp l.2).2).2.1 (x' ⟨l.val, (Finset.mem_inter.mp l.2).1⟩)
    let xR : LegAssign Dom (O \ LeftLegs) := fun l =>
      castOff (fun hl => h0nO (hl ▸ (Finset.mem_sdiff.mp l.2).1)) (x' ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩)
    have hFactorDom : ∀ (D : L → Type) [∀ l, Fintype (D l)] (F : ∀ e : E, HNTensor D (inc e))
        (x : LegAssign D O),
        evalSubTN inc F A O x =
          ∑ j : D l₀,
            (∑ wL : LegAssign D WL, ∏ e : (A ∩ Left : Finset E), F e.val (fun l =>
              if h0 : l.val = l₀ then h0 ▸ j
              else if hOL : l.val ∈ O ∩ LeftLegs then x ⟨l.val, (Finset.mem_inter.mp hOL).1⟩
              else wL ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
                by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                   · exact h0 h1
                   · exact hOL h2⟩⟩)) *
            (∑ wR : LegAssign D WR, ∏ e : (A ∩ Right : Finset E), F e.val (fun l =>
              if h0 : l.val = l₀ then h0 ▸ j
              else if hOR : l.val ∈ O \ LeftLegs then x ⟨l.val, (Finset.mem_sdiff.mp hOR).1⟩
              else wR ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
                by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                   · exact h0 h1
                   · exact hOR h2⟩⟩)) := by
      intro D _ F x
      unfold evalSubTN
      let eW : LegAssign D ((A.biUnion inc) \ O) ≃ D l₀ × LegAssign D WL × LegAssign D WR :=
        { toFun := fun w =>
            (w ⟨l₀, h0W⟩,
             fun l => w ⟨l.val, by rw [hWPart]; exact Finset.mem_insert_of_mem (Finset.mem_union_left WR l.2)⟩,
             fun l => w ⟨l.val, by rw [hWPart]; exact Finset.mem_insert_of_mem (Finset.mem_union_right WL l.2)⟩)
          invFun := fun p l =>
            if h0 : l.val = l₀ then h0 ▸ p.1
            else if hL : l.val ∈ WL then p.2.1 ⟨l.val, hL⟩
            else p.2.2 ⟨l.val, by
              have hm : l.val ∈ insert l₀ (WL ∪ WR) := by rw [← hWPart]; exact l.2
              rcases Finset.mem_insert.mp hm with h1 | h2
              · exact absurd h1 h0
              · exact (Finset.mem_union.mp h2).resolve_left hL⟩
          left_inv := fun w => by
            funext l
            by_cases h0 : l.val = l₀
            · cases l with | mk lv hl => dsimp at h0; subst h0; simp
            · by_cases hL : l.val ∈ WL <;> simp [h0, hL]
          right_inv := fun p => by
            rcases p with ⟨j, wL, wR⟩
            ext
            · simp
            · rename_i l
              have h0 : l.val ≠ l₀ := fun h => h0nLR (Finset.mem_union_left WR (h ▸ l.2))
              simp [h0, l.2]
            · rename_i l
              have h0 : l.val ≠ l₀ := fun h => h0nLR (Finset.mem_union_right WL (h ▸ l.2))
              have hL : l.val ∉ WL := Finset.disjoint_right.mp hDisjLR l.2
              simp [h0, hL] }
      rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro wL _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro wR _
      -- Split `∏ e : A` into `(∏ e : A ∩ Left) * (∏ e : A ∩ Right)`
      let eA : ↥((A ∩ Left) ∪ (A ∩ Right)) ≃ ↥A :=
        { toFun := fun e => ⟨e.val, (Finset.ext_iff.mp hAPart e.val).mpr e.2⟩
          invFun := fun e => ⟨e.val, (Finset.ext_iff.mp hAPart e.val).mp e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.prod_comp eA, prod_subtype_union_disjoint hADisj]
      congr 1
      · apply Finset.prod_congr rfl; intro e _
        apply congrArg (F e.val); funext l
        by_cases h0 : l.val = l₀
        · simp only [h0, h0nO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
        · by_cases hlO : l.val ∈ O
          · have hLL : l.val ∈ LeftLegs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, by
              rcases ((hDeg l.val).2 e.val).mp l.2 with he1 | he2
              · rw [← he1]; exact (Finset.mem_inter.mp e.2).2
              · exact (hCut.2.2 l.val h0).mpr (he2 ▸ (Finset.mem_inter.mp e.2).2)⟩
            have hOL : l.val ∈ O ∩ LeftLegs := Finset.mem_inter.mpr ⟨hlO, hLL⟩
            simp only [hlO, ↓reduceDIte, h0, hOL]
          · have hOL : l.val ∉ O ∩ LeftLegs := fun h => hlO (Finset.mem_inter.mp h).1
            have hWL : l.val ∈ WL := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
              fun h => (Finset.mem_insert.mp h).elim h0 hOL⟩
            simp only [hlO, ↓reduceDIte, h0, hOL, eW, Equiv.coe_fn_symm_mk, hWL]
      · apply Finset.prod_congr rfl; intro e _
        apply congrArg (F e.val); funext l
        by_cases h0 : l.val = l₀
        · simp only [h0, h0nO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
        · by_cases hlO : l.val ∈ O
          · have hnLL : l.val ∉ LeftLegs := fun hLL => by
              have h1L := (Finset.mem_filter.mp hLL).2.2
              have heL : e.val ∈ Left := by
                rcases ((hDeg l.val).2 e.val).mp l.2 with he1 | he2
                · rw [he1]; exact h1L
                · rw [he2]; exact (hCut.2.2 l.val h0).mp h1L
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp e.2).2).2 heL
            have hOR : l.val ∈ O \ LeftLegs := Finset.mem_sdiff.mpr ⟨hlO, hnLL⟩
            simp only [hlO, ↓reduceDIte, h0, hOR]
          · have hOR : l.val ∉ O \ LeftLegs := fun h => hlO (Finset.mem_sdiff.mp h).1
            have hWR : l.val ∈ WR := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
              fun h => (Finset.mem_insert.mp h).elim h0 hOR⟩
            have hnWL : l.val ∉ WL := Finset.disjoint_right.mp hDisjLR hWR
            simp only [hlO, ↓reduceDIte, h0, hOR, eW, Equiv.coe_fn_symm_mk, hnWL]
    -- Apply `hFactorDom` on BOTH LHS (`Dom'`) and RHS (`Dom`)!
    rw [hFactorDom Dom' (compressT T) x', hFactorDom Dom T _]
    -- On LHS, `ep₁ l₀` is the ONLY factor in `A ∩ Left` incident to `l₀` (contributes `Q k j`),
    -- and `ep₂ l₀` is the ONLY factor in `A ∩ Right` incident to `l₀` (contributes `P k j`)!
    let eCastWL : LegAssign Dom' WL ≃ LegAssign Dom WL :=
      { toFun := fun w l => castOff (fun h => h0nLR (Finset.mem_union_left WR (h ▸ l.2))) (w l)
        invFun := fun w l => castOffInv (fun h => h0nLR (Finset.mem_union_left WR (h ▸ l.2))) (w l)
        left_inv := fun w => by funext l; simp only [hCastOffLR]
        right_inv := fun w => by funext l; simp only [hCastOffRL] }
    let eCastWR : LegAssign Dom' WR ≃ LegAssign Dom WR :=
      { toFun := fun w l => castOff (fun h => h0nLR (Finset.mem_union_right WL (h ▸ l.2))) (w l)
        invFun := fun w l => castOffInv (fun h => h0nLR (Finset.mem_union_right WL (h ▸ l.2))) (w l)
        left_inv := fun w => by funext l; simp only [hCastOffLR]
        right_inv := fun w => by funext l; simp only [hCastOffRL] }
    have hLeftFactor : ∀ k : Fin d',
        (∑ wL : LegAssign Dom' WL, ∏ e : (A ∩ Left : Finset E), compressT T e.val (fun l =>
          if h0 : l.val = l₀ then h0 ▸ castOnInv k
          else if hOL : l.val ∈ O ∩ LeftLegs then x' ⟨l.val, (Finset.mem_inter.mp hOL).1⟩
          else wL ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
            by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
               · exact h0 h1
               · exact hOL h2⟩⟩)) =
        ∑ j : Dom l₀, Q k j * childVec T A O xL j := by
      intro k
      rw [← Equiv.sum_comp eCastWL.symm]
      dsimp only [childVec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro wL _
      -- Isolate `ep₁ l₀ ∈ A ∩ Left` from the product!
      have h1inAL : (⟨ep₁ l₀, Finset.mem_inter.mpr ⟨h1A, hCut.1⟩⟩ : ↥(A ∩ Left)) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ h1inAL]
      have hOn1 : compressT T (ep₁ l₀) (fun (l : inc (ep₁ l₀)) =>
            (if h0 : l.val = l₀ then eqRecDom Dom' h0 (castOnInv k)
            else if hOL : l.val ∈ O ∩ LeftLegs then x' ⟨l.val, (Finset.mem_inter.mp hOL).1⟩
            else eCastWL.symm wL ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
              ⟨ep₁ l₀, Finset.mem_inter.mpr ⟨h1A, hCut.1⟩, l.2⟩,
              by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                 · exact h0 h1
                 · exact hOL h2⟩⟩ : Dom' l.val)) =
          ∑ j : Dom l₀, Q k j * T (ep₁ l₀) (fun (l : inc (ep₁ l₀)) =>
            (if h0 : l.val = l₀ then eqRecDom Dom h0 j
            else if hOL : l.val ∈ O ∩ LeftLegs then xL ⟨l.val, hOL⟩
            else wL ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
              ⟨ep₁ l₀, Finset.mem_inter.mpr ⟨h1A, hCut.1⟩, l.2⟩,
              by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                 · exact h0 h1
                 · exact hOL h2⟩⟩ : Dom l.val)) := by
        dsimp only [compressT]
        simp only [↓reduceDIte, eqRecDom, hCastOnLR]
        apply Finset.sum_congr rfl; intro j _
        congr 1; apply congrArg (T (ep₁ l₀)); funext l
        by_cases h0 : l.val = l₀
        · simp [h0]
        · by_cases hOL : l.val ∈ O ∩ LeftLegs
          · simp [h0, hOL, xL]
          · simp [h0, hOL, eCastWL, hCastOffRL]
      dsimp only [eqRecDom] at hOn1
      rw [hOn1, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ h1inAL]
      congr 1
      apply Finset.prod_congr rfl; intro e he
      have hne1 : e.val ≠ ep₁ l₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
      have hne2 : e.val ≠ ep₂ l₀ := fun h => hCut.2.1 (h ▸ (Finset.mem_inter.mp e.2).2)
      dsimp only [compressT]
      simp only [hne1, hne2, ↓reduceDIte]
      apply congrArg (T e.val); funext l
      have hl0 : l.val ≠ l₀ := fun h => (((hDeg l₀).2 e.val).mp (h ▸ l.2)).elim hne1 hne2
      by_cases hOL : l.val ∈ O ∩ LeftLegs
      · simp [hl0, hOL, xL]
      · simp [hl0, hOL, eCastWL, hCastOffRL]
    have hRightFactor : ∀ k : Fin d',
        (∑ wR : LegAssign Dom' WR, ∏ e : (A ∩ Right : Finset E), compressT T e.val (fun l =>
          if h0 : l.val = l₀ then h0 ▸ castOnInv k
          else if hOR : l.val ∈ O \ LeftLegs then x' ⟨l.val, (Finset.mem_sdiff.mp hOR).1⟩
          else wR ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
            by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
               · exact h0 h1
               · exact hOR h2⟩⟩)) =
        ∑ j : Dom l₀, P k j * parentVec T A O xR j := by
      intro k
      rw [← Equiv.sum_comp eCastWR.symm]
      dsimp only [parentVec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro wR _
      have h2inAR : (⟨ep₂ l₀, Finset.mem_inter.mpr ⟨h2A, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCut.2.1⟩⟩⟩ :
          ↥(A ∩ Right)) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ h2inAR]
      have hne21 : ep₂ l₀ ≠ ep₁ l₀ := (hDeg l₀).1.symm
      have hOn2 : compressT T (ep₂ l₀) (fun (l : inc (ep₂ l₀)) =>
            (if h0 : l.val = l₀ then eqRecDom Dom' h0 (castOnInv k)
            else if hOR : l.val ∈ O \ LeftLegs then x' ⟨l.val, (Finset.mem_sdiff.mp hOR).1⟩
            else eCastWR.symm wR ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
              ⟨ep₂ l₀, Finset.mem_inter.mpr ⟨h2A, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCut.2.1⟩⟩, l.2⟩,
              by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                 · exact h0 h1
                 · exact hOR h2⟩⟩ : Dom' l.val)) =
          ∑ j : Dom l₀, P k j * T (ep₂ l₀) (fun (l : inc (ep₂ l₀)) =>
            (if h0 : l.val = l₀ then eqRecDom Dom h0 j
            else if hOR : l.val ∈ O \ LeftLegs then xR ⟨l.val, hOR⟩
            else wR ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
              ⟨ep₂ l₀, Finset.mem_inter.mpr ⟨h2A, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCut.2.1⟩⟩, l.2⟩,
              by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                 · exact h0 h1
                 · exact hOR h2⟩⟩ : Dom l.val)) := by
        dsimp only [compressT]
        simp only [hne21, ↓reduceDIte, eqRecDom, hCastOnLR]
        apply Finset.sum_congr rfl; intro j _
        congr 1; apply congrArg (T (ep₂ l₀)); funext l
        by_cases h0 : l.val = l₀
        · simp [h0]
        · by_cases hOR : l.val ∈ O \ LeftLegs
          · simp [h0, hOR, xR]
          · simp [h0, hOR, eCastWR, hCastOffRL]
      dsimp only [eqRecDom] at hOn2
      rw [hOn2, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ h2inAR]
      congr 1
      apply Finset.prod_congr rfl; intro e he
      have hne2 : e.val ≠ ep₂ l₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
      have hne1 : e.val ≠ ep₁ l₀ := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp e.2).2).2 (h ▸ hCut.1)
      dsimp only [compressT]
      simp only [hne1, hne2, ↓reduceDIte]
      apply congrArg (T e.val); funext l
      have hl0 : l.val ≠ l₀ := fun h => (((hDeg l₀).2 e.val).mp (h ▸ l.2)).elim hne1 hne2
      by_cases hOR : l.val ∈ O \ LeftLegs
      · simp [hl0, hOR, xR]
      · simp [hl0, hOR, eCastWR, hCastOffRL]
    -- Reindex `∑ j' : Dom' l₀` via `castOnInv : Fin d' ≃ Dom' l₀` and apply `hPQ`!
    let eOn : Fin d' ≃ Dom' l₀ :=
      { toFun := castOnInv, invFun := castOn,
        left_inv := hCastOnLR,
        right_inv := hCastOnRL }
    rw [← Equiv.sum_comp eOn]
    have hMemS : childVec T A O xL ∈ S := by
      apply Submodule.subset_span
      rw [Finset.mem_coe]
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
        Finset.mem_biUnion.mpr ⟨(A, O), hq, Finset.mem_image.mpr ⟨xL, Finset.mem_univ xL, rfl⟩⟩⟩
    calc (∑ k : Fin d',
            (∑ wL : LegAssign Dom' WL, ∏ e : (A ∩ Left : Finset E), compressT T e.val (fun l =>
              if h0 : l.val = l₀ then h0 ▸ eOn k
              else if hOL : l.val ∈ O ∩ LeftLegs then x' ⟨l.val, (Finset.mem_inter.mp hOL).1⟩
              else wL ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
                by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                   · exact h0 h1
                   · exact hOL h2⟩⟩)) *
            (∑ wR : LegAssign Dom' WR, ∏ e : (A ∩ Right : Finset E), compressT T e.val (fun l =>
              if h0 : l.val = l₀ then h0 ▸ eOn k
              else if hOR : l.val ∈ O \ LeftLegs then x' ⟨l.val, (Finset.mem_sdiff.mp hOR).1⟩
              else wR ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
                by intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                   · exact h0 h1
                   · exact hOR h2⟩⟩)))
        = ∑ k : Fin d', (∑ j : Dom l₀, Q k j * childVec T A O xL j) *
            (∑ j : Dom l₀, P k j * parentVec T A O xR j) :=
          Finset.sum_congr rfl (fun k _ => congrArg₂ (· * ·) (hLeftFactor k) (hRightFactor k))
      _ = ∑ j : Dom l₀, childVec T A O xL j * parentVec T A O xR j :=
          hPQ (childVec T A O xL) hMemS (parentVec T A O xR)
  -- Assemble the compressed witness!
  refine ⟨d', compressT T₁, compressT T₂, hDimLe, ?_, ?_⟩
  · -- Verify every premise `(A, O) ∈ Prem`!
    intro p hp
    rcases p with ⟨A, O⟩
    funext x'
    by_cases h1A : ep₁ l₀ ∈ A <;> by_cases h2A : ep₂ l₀ ∈ A
    · -- Case A: `l₀` internal to `(A, O)` → `(A, O) ∈ QSet`!
      have hq : (A, O) ∈ QSet := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hp, h1A, h2A⟩
      have hA1 := hCaseA false A O hq x'
      have hA2 := hCaseA true A O hq x'
      simp only [Bool.false_eq_true, ↓reduceIte] at hA1 hA2
      dsimp only
      rw [hA1, hA2]
      exact congrFun (hPrem (A, O) hp) _
    · -- Case B: `ep₁ l₀ ∈ A`, `ep₂ l₀ ∉ A` → `l₀ ∈ O` on child side!
      have h0O : l₀ ∈ O := (hBnd (A, O) hp l₀).mpr
        ⟨Finset.mem_biUnion.mpr ⟨ep₁ l₀, h1A, ((hDeg l₀).2 (ep₁ l₀)).mpr (Or.inl rfl)⟩,
         ⟨ep₂ l₀, h2A, ((hDeg l₀).2 (ep₂ l₀)).mpr (Or.inr rfl)⟩⟩
      have hEvalB : ∀ T,
          evalSubTN inc (compressT T) A O x' =
            ∑ j : Dom l₀, Q (castOn (x' ⟨l₀, h0O⟩)) j *
              evalSubTN inc T A O (fun l => if hl : l.val = l₀ then hl ▸ j else castOff hl (x' l)) := by
        intro T
        unfold evalSubTN
        have h0nW : l₀ ∉ (A.biUnion inc) \ O := fun h => (Finset.mem_sdiff.mp h).2 h0O
        let eW : LegAssign Dom' ((A.biUnion inc) \ O) ≃ LegAssign Dom ((A.biUnion inc) \ O) :=
          { toFun := fun w l => castOff (fun h => h0nW (h ▸ l.2)) (w l)
            invFun := fun w l => castOffInv (fun h => h0nW (h ▸ l.2)) (w l)
            left_inv := fun w => by funext l; simp only [hCastOffLR]
            right_inv := fun w => by funext l; simp only [hCastOffRL] }
        rw [← Equiv.sum_comp eW.symm]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        have h1inA : (⟨ep₁ l₀, h1A⟩ : ↥A) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ _ h1inA]
        have hOn : compressT T (ep₁ l₀) (fun (l : inc (ep₁ l₀)) =>
              (if h : l.val ∈ O then x' ⟨l.val, h⟩
              else eW.symm w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ep₁ l₀, h1A, l.2⟩, h⟩⟩ : Dom' l.val)) =
            ∑ j : Dom l₀, Q (castOn (x' ⟨l₀, h0O⟩)) j *
              T (ep₁ l₀) (fun (l : inc (ep₁ l₀)) =>
                (if h : l.val ∈ O then (if hl : l.val = l₀ then eqRecDom Dom hl j else castOff hl (x' ⟨l.val, h⟩))
                else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ep₁ l₀, h1A, l.2⟩, h⟩⟩ : Dom l.val)) := by
          dsimp only [compressT]
          simp only [↓reduceDIte, h0O, eqRecDom]
          apply Finset.sum_congr rfl; intro j _
          congr 1; apply congrArg (T (ep₁ l₀)); funext l
          by_cases hl : l.val = l₀
          · simp [hl, h0O]
          · by_cases hO : l.val ∈ O
            · simp [hl, hO]
            · simp [hl, hO, eW, hCastOffRL]
        rw [hOn, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [mul_assoc]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ h1inA]
        congr 1
        apply Finset.prod_congr rfl; intro e he
        have hne1 : e.val ≠ ep₁ l₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
        have hne2 : e.val ≠ ep₂ l₀ := fun h => h2A (h ▸ e.2)
        dsimp only [compressT]
        simp only [hne1, hne2, ↓reduceDIte]
        apply congrArg (T e.val); funext l
        have hl : l.val ≠ l₀ := fun h => (((hDeg l₀).2 e.val).mp (h ▸ l.2)).elim hne1 hne2
        by_cases hO : l.val ∈ O
        · simp [hl, hO]
        · simp [hO, eW, hCastOffRL]
      rw [hEvalB T₁, hEvalB T₂]
      exact Finset.sum_congr rfl (fun j _ => congrArg _ (congrFun (hPrem (A, O) hp) _))
    · -- Case C: `ep₁ l₀ ∉ A`, `ep₂ l₀ ∈ A` → `l₀ ∈ O` on parent side!
      have h0O : l₀ ∈ O := (hBnd (A, O) hp l₀).mpr
        ⟨Finset.mem_biUnion.mpr ⟨ep₂ l₀, h2A, ((hDeg l₀).2 (ep₂ l₀)).mpr (Or.inr rfl)⟩,
         ⟨ep₁ l₀, h1A, ((hDeg l₀).2 (ep₁ l₀)).mpr (Or.inl rfl)⟩⟩
      have hEvalC : ∀ T,
          evalSubTN inc (compressT T) A O x' =
            ∑ j : Dom l₀, P (castOn (x' ⟨l₀, h0O⟩)) j *
              evalSubTN inc T A O (fun l => if hl : l.val = l₀ then hl ▸ j else castOff hl (x' l)) := by
        intro T
        unfold evalSubTN
        have h0nW : l₀ ∉ (A.biUnion inc) \ O := fun h => (Finset.mem_sdiff.mp h).2 h0O
        let eW : LegAssign Dom' ((A.biUnion inc) \ O) ≃ LegAssign Dom ((A.biUnion inc) \ O) :=
          { toFun := fun w l => castOff (fun h => h0nW (h ▸ l.2)) (w l)
            invFun := fun w l => castOffInv (fun h => h0nW (h ▸ l.2)) (w l)
            left_inv := fun w => by funext l; simp only [hCastOffLR]
            right_inv := fun w => by funext l; simp only [hCastOffRL] }
        rw [← Equiv.sum_comp eW.symm]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        have h2inA : (⟨ep₂ l₀, h2A⟩ : ↥A) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ _ h2inA]
        have hne21 : ep₂ l₀ ≠ ep₁ l₀ := (hDeg l₀).1.symm
        have hOn : compressT T (ep₂ l₀) (fun (l : inc (ep₂ l₀)) =>
              (if h : l.val ∈ O then x' ⟨l.val, h⟩
              else eW.symm w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ep₂ l₀, h2A, l.2⟩, h⟩⟩ : Dom' l.val)) =
            ∑ j : Dom l₀, P (castOn (x' ⟨l₀, h0O⟩)) j *
              T (ep₂ l₀) (fun (l : inc (ep₂ l₀)) =>
                (if h : l.val ∈ O then (if hl : l.val = l₀ then eqRecDom Dom hl j else castOff hl (x' ⟨l.val, h⟩))
                else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ep₂ l₀, h2A, l.2⟩, h⟩⟩ : Dom l.val)) := by
          dsimp only [compressT]
          simp only [hne21, ↓reduceDIte, h0O, eqRecDom]
          apply Finset.sum_congr rfl; intro j _
          congr 1; apply congrArg (T (ep₂ l₀)); funext l
          by_cases hl : l.val = l₀
          · simp [hl, h0O]
          · by_cases hO : l.val ∈ O
            · simp [hl, hO]
            · simp [hl, hO, eW, hCastOffRL]
        rw [hOn, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [mul_assoc]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ h2inA]
        congr 1
        apply Finset.prod_congr rfl; intro e he
        have hne2 : e.val ≠ ep₂ l₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
        have hne1 : e.val ≠ ep₁ l₀ := fun h => h1A (h ▸ e.2)
        dsimp only [compressT]
        simp only [hne1, hne2, ↓reduceDIte]
        apply congrArg (T e.val); funext l
        have hl : l.val ≠ l₀ := fun h => (((hDeg l₀).2 e.val).mp (h ▸ l.2)).elim hne1 hne2
        by_cases hO : l.val ∈ O
        · simp [hl, hO]
        · simp [hO, eW, hCastOffRL]
      rw [hEvalC T₁, hEvalC T₂]
      exact Finset.sum_congr rfl (fun j _ => congrArg _ (congrFun (hPrem (A, O) hp) _))
    · -- Case D: `ep₁ l₀ ∉ A` and `ep₂ l₀ ∉ A` → `l₀ ∉ A.biUnion inc`, completely untouched!
      have h0nU : l₀ ∉ A.biUnion inc := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨e, heA, hle⟩
        exact (((hDeg l₀).2 e).mp hle).elim (fun h1 => h1A (h1 ▸ heA)) (fun h2 => h2A (h2 ▸ heA))
      have h0nO : l₀ ∉ O := fun h => h0nU ((hBnd (A, O) hp l₀).mp h).1
      have hEvalD : ∀ T,
          evalSubTN inc (compressT T) A O x' =
            evalSubTN inc T A O (fun l => castOff (fun h => h0nO (h ▸ l.2)) (x' l)) := by
        intro T
        unfold evalSubTN
        have h0nW : l₀ ∉ (A.biUnion inc) \ O := fun h => h0nU (Finset.mem_sdiff.mp h).1
        let eW : LegAssign Dom' ((A.biUnion inc) \ O) ≃ LegAssign Dom ((A.biUnion inc) \ O) :=
          { toFun := fun w l => castOff (fun h => h0nW (h ▸ l.2)) (w l)
            invFun := fun w l => castOffInv (fun h => h0nW (h ▸ l.2)) (w l)
            left_inv := fun w => by funext l; simp only [hCastOffLR]
            right_inv := fun w => by funext l; simp only [hCastOffRL] }
        rw [← Equiv.sum_comp eW.symm]
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        have hne1 : e.val ≠ ep₁ l₀ := fun h => h1A (h ▸ e.2)
        have hne2 : e.val ≠ ep₂ l₀ := fun h => h2A (h ▸ e.2)
        dsimp only [compressT]
        simp only [hne1, hne2, ↓reduceDIte]
        apply congrArg (T e.val); funext l
        by_cases hO : l.val ∈ O
        · simp [hO]
        · simp [hO, eW, hCastOffRL]
      rw [hEvalD T₁, hEvalD T₂]
      exact congrFun (hPrem (A, O) hp) _
  · -- Verify full target remains unequal!
    intro hEq
    apply hNeq
    funext x₀
    let x₀' : LegAssign Dom' ∅ := fun l => nomatch l.2
    have hAt := congrFun hEq x₀'
    have hqU : (Finset.univ, ∅) ∈ QSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_univ _, Finset.mem_univ _⟩
    unfold evalFullTN at hAt ⊢
    have hA1 := hCaseA false Finset.univ ∅ hqU x₀'
    have hA2 := hCaseA true Finset.univ ∅ hqU x₀'
    simp only [Bool.false_eq_true, ↓reduceIte] at hA1 hA2
    rw [hA1, hA2] at hAt
    convert hAt using 2 <;> funext l <;> exact nomatch l.2

open Classical in
/-- **HEADLINE THEOREM 2 (`degree2_forest_uniform_cutoff`):**
On ANY finite degree-2 rooted forest `(E, L, inc, ep₁, ep₂)` with `n = Fintype.card E` factors and
`q = Prem.card` connected exact-boundary premises, if `¬ HyperTNEntails inc Prem`, then there
exists a real counterexample `(Dom, T₁, T₂)` in which **EVERY** leg has finite dimension
`Fintype.card (Dom l) ≤ (2 * (q + 1)) ^ n`! -/
theorem degree2_forest_uniform_cutoff {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (ep₁ ep₂ : L → E)
    (hDeg : IsDegTwo inc ep₁ ep₂) (hF : IsRootedForest ep₁ ep₂)
    (Prem : Finset (Finset E × Finset L))
    (hBnd : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hNotEnt : ¬ HyperTNEntails inc Prem) :
    ∃ (d : L → ℕ) (T₁ T₂ : ∀ e : E, HNTensor (fun l => Fin (d l)) (inc e)),
      (∀ l : L, d l ≤ (2 * (Prem.card + 1)) ^ (Fintype.card E)) ∧
      (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) ∧
      evalFullTN inc T₁ ∅ ≠ evalFullTN inc T₂ ∅ := by
  -- Extract an arbitrary finite-dimensional counterexample
  unfold HyperTNEntails at hNotEnt
  push Not at hNotEnt
  rcases hNotEnt with ⟨Dom₀, hFin₀, hDec₀, T₁₀, T₂₀, hPrem₀, hNeq₀⟩
  -- Transport `Dom₀ l` to `Fin (Fintype.card (Dom₀ l))`
  let K := 2 * (Prem.card + 1)
  have hK : K = 2 * (Prem.card + 1) := rfl
  rcases hF with ⟨hinj, rank, hrank⟩
  have hF' : IsRootedForest ep₁ ep₂ := ⟨hinj, rank, hrank⟩
  -- Inductively compress all legs with `rank (ep₁ l) < M`!
  have hStep : ∀ M : ℕ,
      ∃ (d : L → ℕ) (T₁ T₂ : ∀ e : E, HNTensor (fun l => Fin (d l)) (inc e)),
        (∀ l : L, rank (ep₁ l) < M → d l ≤ K ^ (subtree ep₁ ep₂ (ep₁ l)).card) ∧
        (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) ∧
        evalFullTN inc T₁ ∅ ≠ evalFullTN inc T₂ ∅ := by
    intro M
    induction M with
    | zero =>
      let d₀ : L → ℕ := fun l => Fintype.card (Dom₀ l)
      let eD : ∀ l, Fin (d₀ l) ≃ Dom₀ l := fun l => (Fintype.equivFin (Dom₀ l)).symm
      let T₁f : ∀ e : E, HNTensor (fun l => Fin (d₀ l)) (inc e) :=
        fun e x => T₁₀ e (fun l => eD l.val (x l))
      let T₂f : ∀ e : E, HNTensor (fun l => Fin (d₀ l)) (inc e) :=
        fun e x => T₂₀ e (fun l => eD l.val (x l))
      have hTr : ∀ (T : ∀ e : E, HNTensor Dom₀ (inc e)) (A : Finset E) (O : Finset L)
          (x : LegAssign (fun l => Fin (d₀ l)) O),
          evalSubTN inc (fun e y => T e (fun l => eD l.val (y l))) A O x =
            evalSubTN inc T A O (fun l => eD l.val (x l)) := by
        intro T A O x
        unfold evalSubTN
        let eW : LegAssign (fun l => Fin (d₀ l)) ((A.biUnion inc) \ O) ≃
            LegAssign Dom₀ ((A.biUnion inc) \ O) :=
          { toFun := fun w l => eD l.val (w l)
            invFun := fun w l => (eD l.val).symm (w l)
            left_inv := fun w => by funext l; simp
            right_inv := fun w => by funext l; simp }
        rw [← Equiv.sum_comp eW.symm]
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        apply congrArg (T e.val); funext l
        by_cases hO : l.val ∈ O <;> simp [hO, eW]
      refine ⟨d₀, T₁f, T₂f, fun l hlt => absurd hlt (Nat.not_lt_zero _), ?_, ?_⟩
      · intro p hp; funext x; rw [hTr T₁₀, hTr T₂₀]; exact congrFun (hPrem₀ p hp) _
      · intro hEq; apply hNeq₀; funext x₀
        have hAt := congrFun hEq (fun l => nomatch l.2)
        unfold evalFullTN at hAt ⊢
        rw [hTr T₁₀, hTr T₂₀] at hAt
        convert hAt using 2 <;> funext l <;> exact nomatch l.2
    | succ M ih =>
      -- Compress all legs `l` with `rank (ep₁ l) = M` one by one!
      -- Each leg `l` with `rank (ep₁ l) = M` only depends on strictly smaller-rank legs inside `subtree (ep₁ l)`!
      let layer : Finset L := Finset.univ.filter (fun l => rank (ep₁ l) = M)
      have hLayer : ∀ S : Finset L, S ⊆ layer →
          ∃ (d : L → ℕ) (T₁ T₂ : ∀ e : E, HNTensor (fun l => Fin (d l)) (inc e)),
            (∀ l : L, (rank (ep₁ l) < M ∨ l ∈ S) → d l ≤ K ^ (subtree ep₁ ep₂ (ep₁ l)).card) ∧
            (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) ∧
            evalFullTN inc T₁ ∅ ≠ evalFullTN inc T₂ ∅ := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          rcases ih with ⟨d, T₁, T₂, hbd, hP, hN⟩
          exact ⟨d, T₁, T₂, fun l h => hbd l (h.resolve_right (Finset.notMem_empty l)), hP, hN⟩
        | @insert l₀ S' hl₀nS' ihS =>
          intro hSub
          rcases ihS (Finset.Subset.trans (Finset.subset_insert l₀ S') hSub) with ⟨d, T₁, T₂, hbd, hP, hN⟩
          have hl₀M : rank (ep₁ l₀) = M := (Finset.mem_filter.mp (hSub (Finset.mem_insert_self l₀ S'))).2
          -- Every `l ≠ l₀` with `ep₁ l ∈ subtree (ep₁ l₀)` has `rank (ep₁ l) < M`!
          have hPrev : ∀ l : L, l ≠ l₀ → ep₁ l ∈ subtree ep₁ ep₂ (ep₁ l₀) →
              Fintype.card (Fin (d l)) ≤ K ^ (subtree ep₁ ep₂ (ep₁ l)).card := by
            intro l hne hmem
            rw [Fintype.card_fin]
            have hlt : rank (ep₁ l) < M := by
              have hne_v : ep₁ l ≠ ep₁ l₀ := fun h => hne (hinj h)
              rcases subtree_parent_of_ne hmem hne_v with ⟨l', hl'1, hl'2⟩
              have hll' : l' = l := hinj hl'1; subst hll'
              have h1 := lt_of_lt_of_le (hrank l') (subtree_rank_le hrank hl'2)
              omega
            exact hbd l (Or.inl hlt)
          rcases compressBridge inc ep₁ ep₂ hDeg hF' Prem hBnd hConn T₁ T₂ hP hN l₀ K hK hPrev with
            ⟨d', T₁', T₂', hd'le, hP', hN'⟩
          let dNew : L → ℕ := Function.update d l₀ d'
          have hEqDom : ∀ l : L, Fin (dNew l) = UpdateDom (fun l => Fin (d l)) l₀ d' l := by
            intro l; unfold UpdateDom; by_cases hl : l = l₀ <;> simp [dNew, hl]
          let eDom : ∀ l : L, Fin (dNew l) ≃ UpdateDom (fun l => Fin (d l)) l₀ d' l :=
            fun l => Equiv.cast (hEqDom l)
          let T₁n : ∀ e : E, HNTensor (fun l => Fin (dNew l)) (inc e) :=
            fun e x => T₁' e (fun l => eDom l.val (x l))
          let T₂n : ∀ e : E, HNTensor (fun l => Fin (dNew l)) (inc e) :=
            fun e x => T₂' e (fun l => eDom l.val (x l))
          have hTr : ∀ (T : ∀ e : E, HNTensor (UpdateDom (fun l => Fin (d l)) l₀ d') (inc e))
              (A : Finset E) (O : Finset L) (x : LegAssign (fun l => Fin (dNew l)) O),
              evalSubTN inc (fun e y => T e (fun l => eDom l.val (y l))) A O x =
                evalSubTN inc T A O (fun l => eDom l.val (x l)) := by
            intro T A O x
            unfold evalSubTN
            let eW : LegAssign (fun l => Fin (dNew l)) ((A.biUnion inc) \ O) ≃
                LegAssign (UpdateDom (fun l => Fin (d l)) l₀ d') ((A.biUnion inc) \ O) :=
              { toFun := fun w l => eDom l.val (w l)
                invFun := fun w l => (eDom l.val).symm (w l)
                left_inv := fun w => by funext l; simp
                right_inv := fun w => by funext l; simp }
            rw [← Equiv.sum_comp eW.symm]
            apply Finset.sum_congr rfl; intro w _
            apply Finset.prod_congr rfl; intro e _
            apply congrArg (T e.val); funext l
            by_cases hO : l.val ∈ O <;> simp [hO, eW]
          refine ⟨dNew, T₁n, T₂n, ?_, ?_, ?_⟩
          · intro l hl
            by_cases hll0 : l = l₀
            · subst hll0; simpa [dNew] using hd'le
            · rw [show dNew l = d l by simp [dNew, hll0]]
              rcases hl with hlt | hmem
              · exact hbd l (Or.inl hlt)
              · exact hbd l (Or.inr ((Finset.mem_insert.mp hmem).resolve_left hll0))
          · intro p hp; funext x; rw [hTr T₁', hTr T₂']; exact congrFun (hP' p hp) _
          · intro hEq; apply hN'; funext x₀
            have hAt := congrFun hEq (fun l => nomatch l.2)
            unfold evalFullTN at hAt ⊢
            rw [hTr T₁', hTr T₂'] at hAt
            have hx1 : (fun l : (∅ : Finset L) => eDom l.val (nomatch l.2)) = x₀ := funext (fun l => nomatch l.2)
            rwa [hx1] at hAt
      rcases hLayer layer Finset.Subset.rfl with ⟨d, T₁, T₂, hbd, hP, hN⟩
      refine ⟨d, T₁, T₂, fun l hlt => ?_, hP, hN⟩
      by_cases heq : rank (ep₁ l) = M
      · exact hbd l (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ l, heq⟩))
      · exact hbd l (Or.inl (by omega))
  -- Apply `hStep` at `M := (Finset.univ.sup rank) + 1`!
  let Mmax := (Finset.univ : Finset E).sup rank + 1
  rcases hStep Mmax with ⟨d, T₁, T₂, hbd, hP, hN⟩
  refine ⟨d, T₁, T₂, fun l => ?_, hP, hN⟩
  have hlt : rank (ep₁ l) < Mmax :=
    Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ (ep₁ l)))
  exact le_trans (hbd l hlt) (Nat.pow_le_pow_right (by omega) (Finset.card_le_univ _))

end Degree2ForestCutoff

/-! ==========================================================================
## Part 3 — Sharp Cyclic Contrast on the 4-Cycle `C₄` (`d = 1` vs `d = 2`)
========================================================================== -/

section Cycle4Contrast

/-- 4-cycle incidence map: factor `i : Fin 4` touches legs `i` and `i + 1` (mod 4). -/
def c4Inc (i : Fin 4) : Finset (Fin 4) := {i, i + 1}

/-- The 4 consecutive-triple exact-boundary premises on `C₄`:
`({0,1,2}, {0,3})`, `({1,2,3}, {1,0})`, `({2,3,0}, {2,1})`, `({3,0,1}, {3,2})`. -/
def c4Prem : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({0, 1, 2}, {0, 3}), ({1, 2, 3}, {1, 0}), ({2, 3, 0}, {2, 1}), ({3, 0, 1}, {3, 2})}

/-- Helper: on `Dom _ = Unit` (`d = 1`), `evalSubTN c4Inc T A O ()` is simply `∏ e ∈ A, T e ()`. -/
lemma c4_eval_dim1 (T : ∀ e : Fin 4, HNTensor (fun _ : Fin 4 => Unit) (c4Inc e))
    (A O : Finset (Fin 4)) (x : LegAssign (fun _ : Fin 4 => Unit) O) :
    evalSubTN c4Inc T A O x = ∏ e ∈ A, T e (fun _ => ()) := by
  unfold evalSubTN
  let w₀ : LegAssign (fun _ : Fin 4 => Unit) ((A.biUnion c4Inc) \ O) := fun _ => ()
  rw [Finset.sum_eq_single w₀]
  · rw [← Finset.prod_coe_sort A]
  · intro w _ hne; exfalso; exact hne (funext (fun _ => rfl))
  · intro h; exact absurd (Finset.mem_univ w₀) h

/-- **HEADLINE THEOREM 3A (`c4_entails_dim1`):**
On the 4-cycle `C₄` observing all 4 consecutive triples, dimension `1` entails equality of the
full contraction (via `r³ = 1 → r = 1` over `ℝ`). -/
theorem c4_entails_dim1
    (T₁ T₂ : ∀ e : Fin 4, HNTensor (fun _ : Fin 4 => Unit) (c4Inc e))
    (hPrem : ∀ p ∈ c4Prem, evalSubTN c4Inc T₁ p.1 p.2 = evalSubTN c4Inc T₂ p.1 p.2) :
    evalFullTN c4Inc T₁ ∅ = evalFullTN c4Inc T₂ ∅ := by
  let a : Fin 4 → ℝ := fun i => T₁ i (fun _ => ())
  let b : Fin 4 → ℝ := fun i => T₂ i (fun _ => ())
  have hp0 : a 0 * a 1 * a 2 = b 0 * b 1 * b 2 := by
    have h := congrFun (hPrem ({0, 1, 2}, {0, 3}) (by decide)) (fun _ => ())
    rw [c4_eval_dim1, c4_eval_dim1] at h
    simpa [a, b, mul_assoc] using h
  have hp1 : a 1 * a 2 * a 3 = b 1 * b 2 * b 3 := by
    have h := congrFun (hPrem ({1, 2, 3}, {1, 0}) (by decide)) (fun _ => ())
    rw [c4_eval_dim1, c4_eval_dim1] at h
    simpa [a, b, mul_assoc] using h
  have hp2 : a 2 * a 3 * a 0 = b 2 * b 3 * b 0 := by
    have h := congrFun (hPrem ({2, 3, 0}, {2, 1}) (by decide)) (fun _ => ())
    rw [c4_eval_dim1, c4_eval_dim1] at h
    simpa [a, b, mul_assoc, mul_comm, mul_left_comm] using h
  have hp3 : a 3 * a 0 * a 1 = b 3 * b 0 * b 1 := by
    have h := congrFun (hPrem ({3, 0, 1}, {3, 2}) (by decide)) (fun _ => ())
    rw [c4_eval_dim1, c4_eval_dim1] at h
    simpa [a, b, mul_assoc, mul_comm, mul_left_comm] using h
  funext x₀
  unfold evalFullTN
  rw [c4_eval_dim1, c4_eval_dim1]
  have hU : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hU]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    or_self, not_false_eq_true, (by decide : (0 : Fin 4) ≠ 1), (by decide : (0 : Fin 4) ≠ 2),
    (by decide : (0 : Fin 4) ≠ 3), (by decide : (1 : Fin 4) ≠ 2), (by decide : (1 : Fin 4) ≠ 3),
    (by decide : (2 : Fin 4) ≠ 3)]
  change a 0 * (a 1 * (a 2 * a 3)) = b 0 * (b 1 * (b 2 * b 3))
  have hcube : (a 0 * (a 1 * (a 2 * a 3))) ^ 3 = (b 0 * (b 1 * (b 2 * b 3))) ^ 3 := by
    have hmul : (a 0 * a 1 * a 2) * (a 1 * a 2 * a 3) * (a 2 * a 3 * a 0) * (a 3 * a 0 * a 1) =
        (b 0 * b 1 * b 2) * (b 1 * b 2 * b 3) * (b 2 * b 3 * b 0) * (b 3 * b 0 * b 1) := by
      rw [hp0, hp1, hp2, hp3]
    linarith [show (a 0 * (a 1 * (a 2 * a 3))) ^ 3 =
        (a 0 * a 1 * a 2) * (a 1 * a 2 * a 3) * (a 2 * a 3 * a 0) * (a 3 * a 0 * a 1) by ring,
      show (b 0 * (b 1 * (b 2 * b 3))) ^ 3 =
        (b 0 * b 1 * b 2) * (b 1 * b 2 * b 3) * (b 2 * b 3 * b 0) * (b 3 * b 0 * b 1) by ring]
  -- Over `ℝ`, `x ^ 3 = y ^ 3 → x = y`!
  have hfact : (a 0 * (a 1 * (a 2 * a 3)) - b 0 * (b 1 * (b 2 * b 3))) *
      ((a 0 * (a 1 * (a 2 * a 3)) + b 0 * (b 1 * (b 2 * b 3)) / 2) ^ 2 +
        3 / 4 * (b 0 * (b 1 * (b 2 * b 3))) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with hdiff | hpos
  · linarith
  · have hy0 : b 0 * (b 1 * (b 2 * b 3)) = 0 := by
      nlinarith [sq_nonneg (a 0 * (a 1 * (a 2 * a 3)) + b 0 * (b 1 * (b 2 * b 3)) / 2)]
    have hx0 : a 0 * (a 1 * (a 2 * a 3)) = 0 := by
      nlinarith [sq_nonneg (b 0 * (b 1 * (b 2 * b 3)))]
    linarith

/-- Explicit `2 × 2` companion matrix `C = [[0, -1], [1, -1]]` (`C³ = I₂`, `tr(C⁴) = -1 ≠ 2 = tr(I₂)`). -/
def c4MatC (r c : Fin 2) : ℝ :=
  match r, c with
  | 0, 0 => 0
  | 0, 1 => -1
  | 1, 0 => 1
  | 1, 1 => -1

def c4MatI (r c : Fin 2) : ℝ := if r = c then 1 else 0

/-- **HEADLINE THEOREM 3B (`c4_not_entails_dim2`):**
At leg dimension `2`, placing `I₂` at every node in Model 1 and `C = [[0,-1],[1,-1]]` at every
node in Model 2 agrees on all 4 consecutive-triple premises (`C³ = I₂`) while separating the
full contraction (`tr(I₂) = 2 ≠ -1 = tr(C⁴)`), proving `¬ HyperTNEntails c4Inc c4Prem`! -/
theorem c4_not_entails_dim2 : ¬ HyperTNEntails c4Inc c4Prem := by
  intro hEnt
  let T₁ : ∀ e : Fin 4, HNTensor (fun _ : Fin 4 => Fin 2) (c4Inc e) :=
    fun e x => c4MatI (x ⟨e, by simp [c4Inc]⟩) (x ⟨e + 1, by simp [c4Inc]⟩)
  let T₂ : ∀ e : Fin 4, HNTensor (fun _ : Fin 4 => Fin 2) (c4Inc e) :=
    fun e x => c4MatC (x ⟨e, by simp [c4Inc]⟩) (x ⟨e + 1, by simp [c4Inc]⟩)
  -- Helper: contracting `M` across any consecutive triple `(i, i+1, i+2)` with open legs `{i, i+3}`
  -- evaluates to `(M ^ 3) (x i) (x (i+3))`!
  have hCube : ∀ (r c : Fin 2),
      (∑ j₁ : Fin 2, ∑ j₂ : Fin 2, c4MatC r j₁ * c4MatC j₁ j₂ * c4MatC j₂ c) =
      (∑ j₁ : Fin 2, ∑ j₂ : Fin 2, c4MatI r j₁ * c4MatI j₁ j₂ * c4MatI j₂ c) := by
    intro r c; fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two, c4MatC, c4MatI]
  have hTriple : ∀ (i : Fin 4) (x : LegAssign (fun _ : Fin 4 => Fin 2) {i, i + 3}),
      evalSubTN c4Inc T₁ {i, i + 1, i + 2} {i, i + 3} x =
      evalSubTN c4Inc T₂ {i, i + 1, i + 2} {i, i + 3} x := by
    intro i x
    have hEval : ∀ (M : Fin 2 → Fin 2 → ℝ),
        evalSubTN c4Inc (fun e y => M (y ⟨e, by simp [c4Inc]⟩) (y ⟨e + 1, by simp [c4Inc]⟩))
          {i, i + 1, i + 2} {i, i + 3} x =
        ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
          M (x ⟨i, by simp⟩) j₁ * M j₁ j₂ * M j₂ (x ⟨i + 3, by simp⟩) := by
      intro M
      unfold evalSubTN
      have hW : ({i, i + 1, i + 2} : Finset (Fin 4)).biUnion c4Inc \ {i, i + 3} = {i + 1, i + 2} := by
        fin_cases i <;> decide
      let eW : (Fin 2 × Fin 2) ≃ LegAssign (fun _ : Fin 4 => Fin 2)
          (({i, i + 1, i + 2} : Finset (Fin 4)).biUnion c4Inc \ {i, i + 3}) :=
        { toFun := fun p l => if l.val = i + 1 then p.1 else p.2
          invFun := fun w =>
            (w ⟨i + 1, by rw [hW]; simp⟩, w ⟨i + 2, by rw [hW]; simp⟩)
          left_inv := fun p => by
            cases p with | mk a b =>
            have hne : (i + 2 : Fin 4) ≠ i + 1 := by fin_cases i <;> decide
            ext <;> simp [hne]
          right_inv := fun w => by
            funext l
            have hl : l.val = i + 1 ∨ l.val = i + 2 := by
              have hm : l.val ∈ ({i + 1, i + 2} : Finset (Fin 4)) := (Finset.ext_iff.mp hW l.val).mp l.2
              simpa using hm
            rcases hl with h1 | h2
            · cases l with | mk lv hl' => dsimp at h1; subst h1; simp
            · have hne : (i + 2 : Fin 4) ≠ i + 1 := by fin_cases i <;> decide
              cases l with | mk lv hl' => dsimp at h2; subst h2; simp [hne] }
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j₁ _
      apply Finset.sum_congr rfl; intro j₂ _
      -- Unroll the 3-factor product over `{i, i+1, i+2}`!
      let e3 : Fin 3 ≃ ↥({i, i + 1, i + 2} : Finset (Fin 4)) :=
        { toFun := fun t => match t with
            | ⟨0, _⟩ => ⟨i, by simp⟩
            | ⟨1, _⟩ => ⟨i + 1, by simp⟩
            | ⟨2, _⟩ => ⟨i + 2, by simp⟩
          invFun := fun e =>
            if e.val = i then 0 else if e.val = i + 1 then 1 else 2
          left_inv := fun t => by
            have h1 : (i + 1 : Fin 4) ≠ i := by fin_cases i <;> decide
            have h2 : (i + 2 : Fin 4) ≠ i := by fin_cases i <;> decide
            have h3 : (i + 2 : Fin 4) ≠ i + 1 := by fin_cases i <;> decide
            fin_cases t <;> simp [h1, h2, h3]
          right_inv := fun e => by
            rcases e with ⟨v, hv⟩
            have hv' : v = i ∨ v = i + 1 ∨ v = i + 2 := by simpa using hv
            have h1 : (i + 1 : Fin 4) ≠ i := by fin_cases i <;> decide
            have h2 : (i + 2 : Fin 4) ≠ i := by fin_cases i <;> decide
            have h3 : (i + 2 : Fin 4) ≠ i + 1 := by fin_cases i <;> decide
            rcases hv' with rfl | rfl | rfl <;> simp [h1, h2, h3] }
      rw [← Equiv.prod_comp e3, Fin.prod_univ_three]
      have hn1 : (i + 1 : Fin 4) ∉ ({i, i + 3} : Finset (Fin 4)) := by fin_cases i <;> decide
      have hn2 : (i + 2 : Fin 4) ∉ ({i, i + 3} : Finset (Fin 4)) := by fin_cases i <;> decide
      have hne21 : (i + 2 : Fin 4) ≠ i + 1 := by fin_cases i <;> decide
      have h3eq : (i + 2 + 1 : Fin 4) = i + 3 := by fin_cases i <;> decide
      have h1eq : (i + 1 + 1 : Fin 4) = i + 2 := by fin_cases i <;> decide
      simp only [e3, eW, Equiv.coe_fn_mk, Finset.mem_insert, Finset.mem_singleton, true_or,
        ↓reduceDIte, hn1, hn2, hne21, h1eq, h3eq, or_true, ↓reduceIte]
      have hsub : (⟨i + 2 + 1, by simp [h3eq]⟩ : ↥({i, i + 3} : Finset (Fin 4))) =
          ⟨i + 3, by simp⟩ := Subtype.ext h3eq
      rw [hsub]
    rw [hEval c4MatI, hEval c4MatC, hCube]
  have hPremEq : ∀ p ∈ c4Prem, evalSubTN c4Inc T₁ p.1 p.2 = evalSubTN c4Inc T₂ p.1 p.2 := by
    intro p hp
    have hp' : p = ({0, 1, 2}, {0, 3}) ∨ p = ({1, 2, 3}, {1, 0}) ∨
        p = ({2, 3, 0}, {2, 1}) ∨ p = ({3, 0, 1}, {3, 2}) := by simpa [c4Prem] using hp
    rcases hp' with rfl | rfl | rfl | rfl
    · funext x; exact hTriple 0 x
    · funext x; exact hTriple 1 x
    · funext x; exact hTriple 2 x
    · funext x; exact hTriple 3 x
  have hFull := congrFun (hEnt (fun _ => Fin 2) T₁ T₂ hPremEq) (fun l => nomatch l.2)
  have hEvalFull : ∀ (M : Fin 2 → Fin 2 → ℝ),
      evalFullTN c4Inc (Dom := fun _ : Fin 4 => Fin 2)
        (fun e y => M (y ⟨e, by simp [c4Inc]⟩) (y ⟨e + 1, by simp [c4Inc]⟩)) ∅ (fun l => nomatch l.2) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, M a b * M b c * M c d * M d a := by
    intro M
    unfold evalFullTN evalSubTN
    have hW : (Finset.univ : Finset (Fin 4)).biUnion c4Inc \ ∅ = Finset.univ := by decide
    let eW : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
        LegAssign (fun _ : Fin 4 => Fin 2) ((Finset.univ : Finset (Fin 4)).biUnion c4Inc \ ∅) :=
      { toFun := fun p l => match l.val with
          | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
        invFun := fun w =>
          (w ⟨0, by rw [hW]; exact Finset.mem_univ _⟩,
           w ⟨1, by rw [hW]; exact Finset.mem_univ _⟩,
           w ⟨2, by rw [hW]; exact Finset.mem_univ _⟩,
           w ⟨3, by rw [hW]; exact Finset.mem_univ _⟩)
        left_inv := fun ⟨a, b, c, d⟩ => rfl
        right_inv := fun w => by
          funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> rfl }
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    let e4 : Fin 4 ≃ ↥(Finset.univ : Finset (Fin 4)) :=
      { toFun := fun i => ⟨i, Finset.mem_univ i⟩, invFun := Subtype.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.prod_comp e4, Fin.prod_univ_four]
    simp only [e4, eW, Equiv.coe_fn_mk, Finset.notMem_empty, ↓reduceDIte]
    rfl
  rw [hEvalFull c4MatI, hEvalFull c4MatC] at hFull
  simp only [Fin.sum_univ_two, c4MatI, c4MatC] at hFull
  norm_num at hFull

end Cycle4Contrast

end Causality.TCForestDecidabilityAndBlockTransfer
