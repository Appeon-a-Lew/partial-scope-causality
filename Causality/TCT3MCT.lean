import Causality.TCPlus
import Mathlib.LinearAlgebra.Span.Basic

/-!
# 3-Tensor Trace Rule (`T3MCT`) & Strict Incompleteness of `TCPlus := TC + ADMG Gen-MCT` at `n = 5`

This module proves THREE headline results:

1. **Pure Multilinear 5-Premise 3-Tensor Trace Theorem (`t3mct_trace_eq`):**
   Over ANY finite index types `I_A, I_B, I_C, I_D` and ANY real functions
   `p₁, p₂ : I_A → ℝ`, `B₁, B₂ : I_A → I_B → ℝ`, `C₁, C₂ : I_A → I_C → ℝ`,
   `D₁, D₂ : I_A → I_D → ℝ`, `W₁, W₂ : I_B → I_C → I_D → ℝ` (ZERO positivity and ZERO rank
   assumptions!), if the 5 tensor contractions agree:
   - `(hK)` `∑ a, p₁ a * B₁ a b * C₁ a c * D₁ a d = ∑ a, p₂ a * B₂ a b * C₂ a c * D₂ a d`,
   - `(hX1)` `∑ b, B₁ a b * W₁ b c d = ∑ b, B₂ a b * W₂ b c d`,
   - `(hX2)` `∑ c, C₁ a c * W₁ b c d = ∑ c, C₂ a c * W₂ b c d`,
   - `(hX3)` `∑ d, D₁ a d * W₁ b c d = ∑ d, D₂ a d * W₂ b c d`,
   - `(hX13)` `∑ b, ∑ d, B₁ a b * D₁ a d * W₁ b c d = ∑ b, ∑ d, B₂ a b * D₂ a d * W₂ b c d`,
   then the full 4-way contraction agrees:
   `∑ a, ∑ b, ∑ c, ∑ d, p₁ a * B₁ a b * C₁ a c * D₁ a d * W₁ b c d =
    ∑ a, ∑ b, ∑ c, ∑ d, p₂ a * B₂ a b * C₂ a c * D₂ a d * W₂ b c d`!
   Proof: a 5-step telescoping swap (`X1 → X2 → X3 → X13 → X2`) followed by linear projection
   onto `V := Submodule.span ℝ (Set.range C₂)`. Also proves the 5-step sub-lemma `t3mct_X123_eq`
   showing `{X1, X2, X3, X13}` alone determines `∑ b c d, B a b * C a c * D a d * W b c d`.

2. **Two New 5-Node All-Models Identifiability Theorems Beyond `TCPlus`:**
   - **`g9_target_PGIdentifiable`** (`1-idx [9]`): On the 3-parallel-bridge diamond
     `G9` (`A→B, A→C, A→D, B→E, C→E, D→E`), the 5-atom premise set
     `S5_9 = {P_E(B,C,D), P_{ACD}(E), P_{ABD}(E), P_{ABC}(E), P_{AC}(E)}` uniquely identifies
     `P(E) = Q({4}, ∅)` over ALL finite domains.
   - **`g37_target_PGIdentifiable`** (`1-idx [37]`): On its tensor-network dual
     `G37` (`A→B, A→C, A→E, B→D, C→D, D→E`), the 5-atom premise set
     `S5_37 = {P_D(B,C,E), P_{AC}(D), P_{AB}(D), P_{ABC}(E), P_{AC}(E)}` uniquely identifies
     `P(E) = Q({4}, ∅)` over ALL finite domains.

3. **Definitive Disproof of Completeness of `TCPlus := TC + ADMG Gen-MCT` (`tcPlus_incomplete_general`):**
   An exact 27-atom inductive closure invariant `Cl26` proves `¬ TCPlusDerivable G9 S5_9 {4} univ`
   (`g9_target_not_TCPlusIdentifies`), establishing the **strict 3-level hierarchy** at `n = 5` on
   purely Markovian DAGs:
   `TC ⊊ TCPlus (= TC + ADMG Gen-MCT) ⊊ TCPlus + T3MCT`.
-/

open scoped BigOperators Classical

namespace Causality
namespace TCT3MCT

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCMCTIncompleteness TCPlus

/-! ### Part 1: Pure Multilinear 5-Premise 3-Tensor Trace Theorem (`t3mct_trace_eq`) -/

section TensorAlgebra

/-- **5-step sub-lemma (`t3mct_X123_eq`):** `{X1, X2, X3, X13}` alone (without `K`) forces
the full 3-way contraction `∑ b c d, B a b * C a c * D a d * W b c d` to agree for every `a`! -/
theorem t3mct_X123_eq
    {I_A I_B I_C I_D : Type}
    [Fintype I_A] [DecidableEq I_A] [Fintype I_B] [DecidableEq I_B]
    [Fintype I_C] [DecidableEq I_C] [Fintype I_D] [DecidableEq I_D]
    (B1 B2 : I_A → I_B → ℝ) (C1 C2 : I_A → I_C → ℝ)
    (D1 D2 : I_A → I_D → ℝ) (W1 W2 : I_B → I_C → I_D → ℝ)
    (hX1 : ∀ a c d, ∑ b, B1 a b * W1 b c d = ∑ b, B2 a b * W2 b c d)
    (hX2 : ∀ a b d, ∑ c, C1 a c * W1 b c d = ∑ c, C2 a c * W2 b c d)
    (hX3 : ∀ a b c, ∑ d, D1 a d * W1 b c d = ∑ d, D2 a d * W2 b c d)
    (hX13 : ∀ a c, ∑ b, ∑ d, B1 a b * D1 a d * W1 b c d =
                   ∑ b, ∑ d, B2 a b * D2 a d * W2 b c d)
    (a : I_A) :
    ∑ b, ∑ c, ∑ d, B1 a b * C1 a c * D1 a d * W1 b c d =
    ∑ b, ∑ c, ∑ d, B2 a b * C2 a c * D2 a d * W2 b c d := by
  calc
    ∑ b, ∑ c, ∑ d, B1 a b * C1 a c * D1 a d * W1 b c d
        = ∑ c, C1 a c * (∑ b, ∑ d, B1 a b * D1 a d * W1 b c d) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    _ = ∑ c, C1 a c * (∑ b, ∑ d, B2 a b * D2 a d * W2 b c d) := by
          apply Finset.sum_congr rfl; intro c _; rw [hX13 a c]
    _ = ∑ c, ∑ d, C1 a c * D2 a d * (∑ b, B2 a b * W2 b c d) := by
          apply Finset.sum_congr rfl; intro c _
          have h1 : C1 a c * (∑ b, ∑ d, B2 a b * D2 a d * W2 b c d) =
              ∑ b, ∑ d, C1 a c * D2 a d * (B2 a b * W2 b c d) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
          rw [h1, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    _ = ∑ c, ∑ d, C1 a c * D2 a d * (∑ b, B1 a b * W1 b c d) := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro d _; rw [← hX1 a c d]
    _ = ∑ b, ∑ d, B1 a b * D2 a d * (∑ c, C1 a c * W1 b c d) := by
          have h1 : ∀ c d, C1 a c * D2 a d * (∑ b, B1 a b * W1 b c d) =
              ∑ b, B1 a b * D2 a d * (C1 a c * W1 b c d) := fun c d => by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.mul_sum]
    _ = ∑ b, ∑ d, B1 a b * D2 a d * (∑ c, C2 a c * W2 b c d) := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro d _; rw [hX2 a b d]
    _ = ∑ b, ∑ c, B1 a b * C2 a c * (∑ d, D2 a d * W2 b c d) := by
          apply Finset.sum_congr rfl; intro b _
          have h1 : ∀ d, B1 a b * D2 a d * (∑ c, C2 a c * W2 b c d) =
              ∑ c, B1 a b * C2 a c * (D2 a d * W2 b c d) := fun d => by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
    _ = ∑ b, ∑ c, B1 a b * C2 a c * (∑ d, D1 a d * W1 b c d) := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _; rw [← hX3 a b c]
    _ = ∑ c, C2 a c * (∑ b, ∑ d, B1 a b * D1 a d * W1 b c d) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    _ = ∑ c, C2 a c * (∑ b, ∑ d, B2 a b * D2 a d * W2 b c d) := by
          apply Finset.sum_congr rfl; intro c _; rw [hX13 a c]
    _ = ∑ b, ∑ c, ∑ d, B2 a b * C2 a c * D2 a d * W2 b c d := by
          have h1 : ∀ c, C2 a c * (∑ b, ∑ d, B2 a b * D2 a d * W2 b c d) =
              ∑ b, ∑ d, B2 a b * C2 a c * D2 a d * W2 b c d := fun c => by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
          simp_rw [h1]; rw [Finset.sum_comm]

/-- **Core 5-Premise 3-Tensor Trace Theorem (`t3mct_trace_eq`):**
Over ANY finite index types `I_A, I_B, I_C, I_D` and ANY real functions (zero positivity and zero
rank assumptions!), agreeing on `(K, X1, X2, X3, X13)` forces the 4-way contraction to agree! -/
theorem t3mct_trace_eq
    {I_A I_B I_C I_D : Type}
    [Fintype I_A] [DecidableEq I_A] [Fintype I_B] [DecidableEq I_B]
    [Fintype I_C] [DecidableEq I_C] [Fintype I_D] [DecidableEq I_D]
    (p1 p2 : I_A → ℝ)
    (B1 B2 : I_A → I_B → ℝ) (C1 C2 : I_A → I_C → ℝ)
    (D1 D2 : I_A → I_D → ℝ) (W1 W2 : I_B → I_C → I_D → ℝ)
    (hK : ∀ b c d, ∑ a, p1 a * B1 a b * C1 a c * D1 a d =
                   ∑ a, p2 a * B2 a b * C2 a c * D2 a d)
    (hX1 : ∀ a c d, ∑ b, B1 a b * W1 b c d = ∑ b, B2 a b * W2 b c d)
    (hX2 : ∀ a b d, ∑ c, C1 a c * W1 b c d = ∑ c, C2 a c * W2 b c d)
    (hX3 : ∀ a b c, ∑ d, D1 a d * W1 b c d = ∑ d, D2 a d * W2 b c d)
    (hX13 : ∀ a c, ∑ b, ∑ d, B1 a b * D1 a d * W1 b c d =
                   ∑ b, ∑ d, B2 a b * D2 a d * W2 b c d) :
    ∑ a, ∑ b, ∑ c, ∑ d, p1 a * B1 a b * C1 a c * D1 a d * W1 b c d =
    ∑ a, ∑ b, ∑ c, ∑ d, p2 a * B2 a b * C2 a c * D2 a d * W2 b c d := by
  -- Step 1: 5-step telescoping swap for arbitrary independent `a, a' : I_A`!
  have hswap : ∀ a a' : I_A,
      ∑ b, ∑ c, ∑ d, B1 a b * C2 a' c * D1 a d * W1 b c d =
      ∑ b, ∑ c, ∑ d, B1 a b * C2 a' c * D1 a d * W2 b c d := by
    intro a a'
    calc
      ∑ b, ∑ c, ∑ d, B1 a b * C2 a' c * D1 a d * W1 b c d
          = ∑ c, ∑ d, C2 a' c * D1 a d * (∑ b, B1 a b * W1 b c d) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro d _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      _ = ∑ c, ∑ d, C2 a' c * D1 a d * (∑ b, B2 a b * W2 b c d) := by
            apply Finset.sum_congr rfl; intro c _
            apply Finset.sum_congr rfl; intro d _; rw [hX1 a c d]
      _ = ∑ b, ∑ d, B2 a b * D1 a d * (∑ c, C2 a' c * W2 b c d) := by
            have h1 : ∀ c d, C2 a' c * D1 a d * (∑ b, B2 a b * W2 b c d) =
                ∑ b, B2 a b * D1 a d * (C2 a' c * W2 b c d) := fun c d => by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
      _ = ∑ b, ∑ d, B2 a b * D1 a d * (∑ c, C1 a' c * W1 b c d) := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro d _; rw [← hX2 a' b d]
      _ = ∑ b, ∑ c, B2 a b * C1 a' c * (∑ d, D1 a d * W1 b c d) := by
            apply Finset.sum_congr rfl; intro b _
            have h1 : ∀ d, B2 a b * D1 a d * (∑ c, C1 a' c * W1 b c d) =
                ∑ c, B2 a b * C1 a' c * (D1 a d * W1 b c d) := fun d => by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
      _ = ∑ b, ∑ c, B2 a b * C1 a' c * (∑ d, D2 a d * W2 b c d) := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _; rw [hX3 a b c]
      _ = ∑ c, C1 a' c * (∑ b, ∑ d, B2 a b * D2 a d * W2 b c d) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      _ = ∑ c, C1 a' c * (∑ b, ∑ d, B1 a b * D1 a d * W1 b c d) := by
            apply Finset.sum_congr rfl; intro c _; rw [← hX13 a c]
      _ = ∑ b, ∑ d, B1 a b * D1 a d * (∑ c, C1 a' c * W1 b c d) := by
            have h1 : ∀ c, C1 a' c * (∑ b, ∑ d, B1 a b * D1 a d * W1 b c d) =
                ∑ b, ∑ d, B1 a b * D1 a d * (C1 a' c * W1 b c d) := fun c => by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
      _ = ∑ b, ∑ d, B1 a b * D1 a d * (∑ c, C2 a' c * W2 b c d) := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro d _; rw [hX2 a' b d]
      _ = ∑ b, ∑ c, ∑ d, B1 a b * C2 a' c * D1 a d * W2 b c d := by
            apply Finset.sum_congr rfl; intro b _
            have h1 : ∀ d, B1 a b * D1 a d * (∑ c, C2 a' c * W2 b c d) =
                ∑ c, B1 a b * C2 a' c * D1 a d * W2 b c d := fun d => by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
            simp_rw [h1]; rw [Finset.sum_comm]
  -- Step 2: Extend by linearity to all `y ∈ V := Submodule.span ℝ (Set.range C2)`!
  let V : Submodule ℝ (I_C → ℝ) := Submodule.span ℝ (Set.range C2)
  have hspan : ∀ a : I_A, ∀ y : I_C → ℝ, y ∈ V →
      ∑ b, ∑ c, ∑ d, B1 a b * y c * D1 a d * W1 b c d =
      ∑ b, ∑ c, ∑ d, B1 a b * y c * D1 a d * W2 b c d := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a', rfl⟩
      exact hswap a a'
    | zero => simp
    | add x z _ _ ihx ihz =>
      have hl : (∑ b, ∑ c, ∑ d, B1 a b * (x + z) c * D1 a d * W1 b c d) =
          (∑ b, ∑ c, ∑ d, B1 a b * x c * D1 a d * W1 b c d) +
          (∑ b, ∑ c, ∑ d, B1 a b * z c * D1 a d * W1 b c d) := by
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      have hr : (∑ b, ∑ c, ∑ d, B1 a b * (x + z) c * D1 a d * W2 b c d) =
          (∑ b, ∑ c, ∑ d, B1 a b * x c * D1 a d * W2 b c d) +
          (∑ b, ∑ c, ∑ d, B1 a b * z c * D1 a d * W2 b c d) := by
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      rw [hl, hr, ihx, ihz]
    | smul r x _ ihx =>
      have hl : (∑ b, ∑ c, ∑ d, B1 a b * (r • x) c * D1 a d * W1 b c d) =
          r * (∑ b, ∑ c, ∑ d, B1 a b * x c * D1 a d * W1 b c d) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hr : (∑ b, ∑ c, ∑ d, B1 a b * (r • x) c * D1 a d * W2 b c d) =
          r * (∑ b, ∑ c, ∑ d, B1 a b * x c * D1 a d * W2 b c d) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hl, hr, ihx]
  -- Step 3: Linear projection `π : (I_C → ℝ) →ₗ[ℝ] V` preserves every mode-2 fiber of `K`!
  obtain ⟨V', hcompl⟩ := Submodule.exists_isCompl V
  let π : (I_C → ℝ) →ₗ[ℝ] V := Submodule.projectionOnto V V' hcompl
  let Mπ : I_C → I_C → ℝ := fun c c' => (π (Pi.single c' (1 : ℝ))).val c
  have hπ_eval : ∀ (f : I_C → ℝ) (c : I_C), (π f).val c = ∑ c', Mπ c c' * f c' := by
    intro f c
    have hf : f = ∑ c' : I_C, f c' • Pi.single c' (1 : ℝ) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hf]
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro c' _
    rw [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hK_mem : ∀ (b : I_B) (d : I_D),
      (fun c => ∑ a, p2 a * B2 a b * C2 a c * D2 a d) ∈ V := by
    intro b d
    have heq : (fun c => ∑ a, p2 a * B2 a b * C2 a c * D2 a d) =
        ∑ a : I_A, (p2 a * B2 a b * D2 a d) • C2 a := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [heq]
    exact Submodule.sum_mem V fun a _ => Submodule.smul_mem V _ (Submodule.subset_span ⟨a, rfl⟩)
  have hK_proj : ∀ (b : I_B) (c : I_C) (d : I_D),
      ∑ a, p1 a * B1 a b * C1 a c * D1 a d =
      ∑ a, p1 a * B1 a b * (π (C1 a)).val c * D1 a d := by
    intro b c d
    have hfix : (π (fun c' => ∑ a, p2 a * B2 a b * C2 a c' * D2 a d)).val c =
        ∑ a, p2 a * B2 a b * C2 a c * D2 a d := by
      have := congrArg (fun (v : V) => v.val c)
        (Submodule.projectionOnto_apply_left hcompl ⟨_, hK_mem b d⟩)
      exact this
    calc
      ∑ a, p1 a * B1 a b * C1 a c * D1 a d
          = ∑ a, p2 a * B2 a b * C2 a c * D2 a d := hK b c d
      _ = (π (fun c' => ∑ a, p2 a * B2 a b * C2 a c' * D2 a d)).val c := hfix.symm
      _ = ∑ c', Mπ c c' * (∑ a, p2 a * B2 a b * C2 a c' * D2 a d) := hπ_eval _ c
      _ = ∑ c', Mπ c c' * (∑ a, p1 a * B1 a b * C1 a c' * D1 a d) := by
            apply Finset.sum_congr rfl; intro c' _; rw [← hK b c' d]
      _ = ∑ a, ∑ c', p1 a * B1 a b * (Mπ c c' * C1 a c') * D1 a d := by
            have h1 : ∀ c', Mπ c c' * (∑ a, p1 a * B1 a b * C1 a c' * D1 a d) =
                ∑ a, p1 a * B1 a b * (Mπ c c' * C1 a c') * D1 a d := fun c' => by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
            simp_rw [h1]; rw [Finset.sum_comm]
      _ = ∑ a, p1 a * B1 a b * (π (C1 a)).val c * D1 a d := by
            apply Finset.sum_congr rfl; intro a _
            rw [hπ_eval (C1 a) c, Finset.mul_sum, Finset.sum_mul]
  -- Step 4: Contract `K` with `W1` vs `W2` using `hK_proj` and `hspan`!
  have hcontract : ∀ (W : I_B → I_C → I_D → ℝ),
      (∑ b, ∑ c, ∑ d, (∑ a, p1 a * B1 a b * C1 a c * D1 a d) * W b c d) =
      ∑ a, p1 a * (∑ b, ∑ c, ∑ d, B1 a b * (π (C1 a)).val c * D1 a d * W b c d) := by
    intro W
    calc
      ∑ b, ∑ c, ∑ d, (∑ a, p1 a * B1 a b * C1 a c * D1 a d) * W b c d
          = ∑ b, ∑ c, ∑ d, (∑ a, p1 a * B1 a b * (π (C1 a)).val c * D1 a d) * W b c d := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _
            apply Finset.sum_congr rfl; intro d _; rw [hK_proj b c d]
      _ = ∑ b, ∑ c, ∑ d, ∑ a, p1 a * (B1 a b * (π (C1 a)).val c * D1 a d * W b c d) := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _
            apply Finset.sum_congr rfl; intro d _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      _ = ∑ a, p1 a * (∑ b, ∑ c, ∑ d, B1 a b * (π (C1 a)).val c * D1 a d * W b c d) := by
            conv_lhs =>
              arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
            rw [Finset.mul_sum]
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, p1 a * B1 a b * C1 a c * D1 a d * W1 b c d
        = ∑ b, ∑ c, ∑ d, (∑ a, p1 a * B1 a b * C1 a c * D1 a d) * W1 b c d := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_mul]
    _ = ∑ a, p1 a * (∑ b, ∑ c, ∑ d, B1 a b * (π (C1 a)).val c * D1 a d * W1 b c d) :=
          hcontract W1
    _ = ∑ a, p1 a * (∑ b, ∑ c, ∑ d, B1 a b * (π (C1 a)).val c * D1 a d * W2 b c d) := by
          apply Finset.sum_congr rfl; intro a _
          rw [hspan a (π (C1 a)).val (π (C1 a)).2]
    _ = ∑ b, ∑ c, ∑ d, (∑ a, p1 a * B1 a b * C1 a c * D1 a d) * W2 b c d :=
          (hcontract W2).symm
    _ = ∑ b, ∑ c, ∑ d, (∑ a, p2 a * B2 a b * C2 a c * D2 a d) * W2 b c d := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro d _; rw [hK b c d]
    _ = ∑ a, ∑ b, ∑ c, ∑ d, p2 a * B2 a b * C2 a c * D2 a d * W2 b c d := by
          conv_rhs =>
            rw [Finset.sum_comm]
            arg 2; ext b; rw [Finset.sum_comm]
            arg 2; ext c; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_mul]

end TensorAlgebra

/-! ### Part 2: Concrete 5-Node All-Models Identifiability Witnesses (`G9` and `G37`) -/

section Witnesses5Node

/-- Construct a 5-variable assignment on `Fin 5` from its 5 coordinates. -/
private def mk5 {D : ObsDomain (Fin 5)}
    (a : D.Dom 0) (b : D.Dom 1) (c : D.Dom 2) (d : D.Dom 3) (e : D.Dom 4) : ObsAssign D :=
  fun v => match v with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
    | ⟨4, _⟩ => e

private def fin5Equiv (D : ObsDomain (Fin 5)) :
    ObsAssign D ≃ D.Dom 0 × D.Dom 1 × D.Dom 2 × D.Dom 3 × D.Dom 4 where
  toFun o := (o 0, o 1, o 2, o 3, o 4)
  invFun t := mk5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  left_inv o := by funext v; fin_cases v <;> rfl
  right_inv := fun ⟨_, _, _, _, _⟩ => rfl

private lemma markov5_Q_eq {G : SemiMarkovianGraph (Fin 5) Empty} {D : ObsDomain (Fin 5)}
    (M : CausalModel G D) (P : Finset (Fin 5)) (o : ObsAssign D) :
    M.Q P o = ∏ v ∈ P, M.pV v o (fun u => isEmptyElim u) := by
  unfold CausalModel.Q
  rw [Fintype.sum_unique]
  have hdef : (default : ∀ u : Empty, M.DomU u) = fun u => isEmptyElim u :=
    funext (fun u => isEmptyElim u)
  rw [hdef]
  have hpu : (∏ u : Empty, M.pU u (isEmptyElim u)) = 1 := Finset.prod_empty
  rw [hpu, mul_one]

private lemma sum_obs5 {D : ObsDomain (Fin 5)} (f : ObsAssign D → ℝ) :
    ∑ o : ObsAssign D, f o =
      ∑ a : D.Dom 0, ∑ b : D.Dom 1, ∑ c : D.Dom 2, ∑ d : D.Dom 3, ∑ e : D.Dom 4,
        f (mk5 a b c d e) := by
  rw [← Equiv.sum_comp (fin5Equiv D).symm]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-! #### Witness A (`1-idx [9]`): 3-Parallel-Bridge Diamond `G9` (`A→B, A→C, A→D, B→E, C→E, D→E`) -/

/-- Directed edges of `G9`: `0→1, 0→2, 0→3, 1→4, 2→4, 3→4` (`A→B, A→C, A→D, B→E, C→E, D→E`). -/
def g9Dir (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
  (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)

instance : DecidableRel g9Dir := fun _ _ => by unfold g9Dir; infer_instance

private lemma g9Dir_lt {u v : Fin 5} (h : g9Dir u v) : u.val < v.val := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

private lemma g9Dir_acyclic : ∀ v : Fin 5, ¬ Relation.TransGen g9Dir v v := by
  intro v hp
  have hlt : ∀ a b : Fin 5, Relation.TransGen g9Dir a b → a.val < b.val := by
    intro a b h; induction h with
    | single hab => exact g9Dir_lt hab
    | tail _ hbc ih => exact lt_trans ih (g9Dir_lt hbc)
  exact lt_irrefl v.val (hlt v v hp)

/-- The 5-node, 6-edge 3-parallel-bridge diamond `G9`: `A→B, A→C, A→D, B→E, C→E, D→E`. -/
def G9 : SemiMarkovianGraph (Fin 5) Empty where
  dir := g9Dir
  decDir := inferInstance
  uChild₁ u := isEmptyElim u
  uChild₂ u := isEmptyElim u
  uChild_ne u := isEmptyElim u
  acyclic := g9Dir_acyclic

/-- The minimal 5-atom `T3MCT` premise set on `G9`:
`S5_9 = {P_E(B,C,D), P_{ACD}(E), P_{ABD}(E), P_{ABC}(E), P_{AC}(E)}`. -/
def S5_9 : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  { ({1, 2, 3}, {4}),
    ({4}, {0, 2, 3}),
    ({4}, {0, 1, 3}),
    ({4}, {0, 1, 2}),
    ({4}, {0, 2}) }

lemma S5_9_disjoint : ∀ p ∈ S5_9, Disjoint p.1 p.2 := by
  intro p hp
  simp only [S5_9, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Theorem (`g9_target_PGIdentifiable`):**
On `G9`, the 5-atom premise set `S5_9` uniquely identifies `P(E) = Q({4}, ∅)` over ALL finite
domains (zero positivity and zero rank assumptions, via `t3mct_trace_eq`)! -/
theorem g9_target_PGIdentifiable : PGIdentifiable G9 S5_9 {4} ∅ := by
  intro D M1 M2 _ _ heq obs
  let a0 : D.Dom 0 := obs 0
  let b0 : D.Dom 1 := obs 1
  let c0 : D.Dom 2 := obs 2
  let d0 : D.Dom 3 := obs 3
  let e0 : D.Dom 4 := obs 4
  let emptyU : ∀ u : Empty, M1.DomU u := fun u => isEmptyElim u
  let emptyU2 : ∀ u : Empty, M2.DomU u := fun u => isEmptyElim u
  let p1 : D.Dom 0 → ℝ := fun a => M1.pV 0 (mk5 a b0 c0 d0 e0) emptyU
  let p2 : D.Dom 0 → ℝ := fun a => M2.pV 0 (mk5 a b0 c0 d0 e0) emptyU2
  let B1 : D.Dom 0 → D.Dom 1 → ℝ := fun a b => M1.pV 1 (mk5 a b c0 d0 e0) emptyU
  let B2 : D.Dom 0 → D.Dom 1 → ℝ := fun a b => M2.pV 1 (mk5 a b c0 d0 e0) emptyU2
  let C1 : D.Dom 0 → D.Dom 2 → ℝ := fun a c => M1.pV 2 (mk5 a b0 c d0 e0) emptyU
  let C2 : D.Dom 0 → D.Dom 2 → ℝ := fun a c => M2.pV 2 (mk5 a b0 c d0 e0) emptyU2
  let D1 : D.Dom 0 → D.Dom 3 → ℝ := fun a d => M1.pV 3 (mk5 a b0 c0 d e0) emptyU
  let D2 : D.Dom 0 → D.Dom 3 → ℝ := fun a d => M2.pV 3 (mk5 a b0 c0 d e0) emptyU2
  let W1 : D.Dom 1 → D.Dom 2 → D.Dom 3 → ℝ := fun b c d => M1.pV 4 (mk5 a0 b c d e0) emptyU
  let W2 : D.Dom 1 → D.Dom 2 → D.Dom 3 → ℝ := fun b c d => M2.pV 4 (mk5 a0 b c d e0) emptyU2
  have hpV0 : ∀ (M : CausalModel G9 D) a b c d e,
      M.pV 0 (mk5 a b c d e) (fun u => isEmptyElim u) =
      M.pV 0 (mk5 a b0 c0 d0 e0) (fun u => isEmptyElim u) := fun M a b c d e =>
    M.pV_local 0 _ _ _ _ rfl (fun p hp => by fin_cases p <;> exact absurd hp (by decide))
      (fun u => isEmptyElim u)
  have hpV1 : ∀ (M : CausalModel G9 D) a b c d e,
      M.pV 1 (mk5 a b c d e) (fun u => isEmptyElim u) =
      M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) := fun M a b c d e =>
    M.pV_local 1 _ _ _ _ rfl (fun p hp => by fin_cases p <;> first | exact absurd hp (by decide) | rfl)
      (fun u => isEmptyElim u)
  have hpV2 : ∀ (M : CausalModel G9 D) a b c d e,
      M.pV 2 (mk5 a b c d e) (fun u => isEmptyElim u) =
      M.pV 2 (mk5 a b0 c d0 e0) (fun u => isEmptyElim u) := fun M a b c d e =>
    M.pV_local 2 _ _ _ _ rfl (fun p hp => by fin_cases p <;> first | exact absurd hp (by decide) | rfl)
      (fun u => isEmptyElim u)
  have hpV3 : ∀ (M : CausalModel G9 D) a b c d e,
      M.pV 3 (mk5 a b c d e) (fun u => isEmptyElim u) =
      M.pV 3 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) := fun M a b c d e =>
    M.pV_local 3 _ _ _ _ rfl (fun p hp => by fin_cases p <;> first | exact absurd hp (by decide) | rfl)
      (fun u => isEmptyElim u)
  have hpV4 : ∀ (M : CausalModel G9 D) a b c d,
      M.pV 4 (mk5 a b c d e0) (fun u => isEmptyElim u) =
      M.pV 4 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := fun M a b c d =>
    M.pV_local 4 _ _ _ _ rfl (fun p hp => by fin_cases p <;> first | exact absurd hp (by decide) | rfl)
      (fun u => isEmptyElim u)
  -- Helper: evaluate each of the 5 premises and the target on any Markovian model `M`!
  have hK_eval : ∀ (M : CausalModel G9 D) b c d,
      M.QXY {1, 2, 3} {4} (mk5 a0 b c d e0) =
        ∑ a, M.pV 0 (mk5 a b0 c0 d0 e0) (fun u => isEmptyElim u) *
             M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) *
             M.pV 2 (mk5 a b0 c d0 e0) (fun u => isEmptyElim u) *
             M.pV 3 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) := by
    intro M b c d
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({4} : Finset (Fin 5))) = ({0, 1, 2, 3} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({1, 2, 3} ∪ {4}) (mk5 a' b' c' d' e') (mk5 a0 b c d e0) ↔
        b' = b ∧ c' = c ∧ d' = d ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h
        exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    apply Finset.sum_congr rfl; intro a' _
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single c, Finset.sum_eq_single d,
      Finset.sum_eq_single e0]
    · simp only [and_self, ↓reduceIte]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton, hpV0, hpV1, hpV2, hpV3]; ring
    · intro e' _ he'; simp [he']
    · intro h; exact absurd (Finset.mem_univ e0) h
    · intro d' _ hd'; apply Finset.sum_eq_zero; intro e' _; simp [hd']
    · intro h; exact absurd (Finset.mem_univ d) h
    · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [hc']
    · intro h; exact absurd (Finset.mem_univ c) h
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro d' _
      apply Finset.sum_eq_zero; intro e' _; simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h
  have hX1_eval : ∀ (M : CausalModel G9 D) a c d,
      M.QXY {4} {0, 2, 3} (mk5 a b0 c d e0) =
        ∑ b, M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) *
             M.pV 4 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M a c d
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({0, 2, 3} : Finset (Fin 5))) = ({1, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({4} ∪ {0, 2, 3}) (mk5 a' b' c' d' e') (mk5 a b0 c d e0) ↔
        a' = a ∧ c' = c ∧ d' = d ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 0 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro b' _
      rw [Finset.sum_eq_single c, Finset.sum_eq_single d, Finset.sum_eq_single e0]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.prod_insert (by decide), Finset.prod_singleton, hpV1, hpV4]
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ e0) h
      · intro d' _ hd'; apply Finset.sum_eq_zero; intro e' _; simp [hd']
      · intro h; exact absurd (Finset.mem_univ d) h
      · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hX2_eval : ∀ (M : CausalModel G9 D) a b d,
      M.QXY {4} {0, 1, 3} (mk5 a b c0 d e0) =
        ∑ c, M.pV 2 (mk5 a b0 c d0 e0) (fun u => isEmptyElim u) *
             M.pV 4 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M a b d
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({0, 1, 3} : Finset (Fin 5))) = ({2, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({4} ∪ {0, 1, 3}) (mk5 a' b' c' d' e') (mk5 a b c0 d e0) ↔
        a' = a ∧ b' = b ∧ d' = d ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · apply Finset.sum_congr rfl; intro c' _
      rw [Finset.sum_eq_single d, Finset.sum_eq_single e0]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.prod_insert (by decide), Finset.prod_singleton, hpV2, hpV4]
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ e0) h
      · intro d' _ hd'; apply Finset.sum_eq_zero; intro e' _; simp [hd']
      · intro h; exact absurd (Finset.mem_univ d) h
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro d' _
      apply Finset.sum_eq_zero; intro e' _; simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hX3_eval : ∀ (M : CausalModel G9 D) a b c,
      M.QXY {4} {0, 1, 2} (mk5 a b c d0 e0) =
        ∑ d, M.pV 3 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) *
             M.pV 4 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M a b c
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({0, 1, 2} : Finset (Fin 5))) = ({3, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({4} ∪ {0, 1, 2}) (mk5 a' b' c' d' e') (mk5 a b c d0 e0) ↔
        a' = a ∧ b' = b ∧ c' = c ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b, Finset.sum_eq_single c]
    · apply Finset.sum_congr rfl; intro d' _
      rw [Finset.sum_eq_single e0]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.prod_insert (by decide), Finset.prod_singleton, hpV3, hpV4]
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ e0) h
    · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [hc']
    · intro h; exact absurd (Finset.mem_univ c) h
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro d' _
      apply Finset.sum_eq_zero; intro e' _; simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hX13_eval : ∀ (M : CausalModel G9 D) a c,
      M.QXY {4} {0, 2} (mk5 a b0 c d0 e0) =
        ∑ b, ∑ d, M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) *
                  M.pV 3 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) *
                  M.pV 4 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M a c
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({0, 2} : Finset (Fin 5))) = ({1, 3, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({4} ∪ {0, 2}) (mk5 a' b' c' d' e') (mk5 a b0 c d0 e0) ↔
        a' = a ∧ c' = c ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 0 (by decide), h 2 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro b' _
      rw [Finset.sum_eq_single c]
      · apply Finset.sum_congr rfl; intro d' _
        rw [Finset.sum_eq_single e0]
        · simp only [and_self, ↓reduceIte]
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_singleton, hpV1, hpV3, hpV4]; ring
        · intro e' _ he'; simp [he']
        · intro h; exact absurd (Finset.mem_univ e0) h
      · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hT_eval : ∀ (M : CausalModel G9 D),
      M.QXY {4} ∅ obs =
        ∑ a, ∑ b, ∑ c, ∑ d,
          M.pV 0 (mk5 a b0 c0 d0 e0) (fun u => isEmptyElim u) *
          M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) *
          M.pV 2 (mk5 a b0 c d0 e0) (fun u => isEmptyElim u) *
          M.pV 3 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) *
          M.pV 4 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ (∅ : Finset (Fin 5))) = ({0, 1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({4} ∪ ∅) (mk5 a' b' c' d' e') obs ↔ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact h 4 (by decide)
      · rintro rfl v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    rw [Finset.sum_eq_single e0]
    · simp only [↓reduceIte]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton, hpV0, hpV1, hpV2, hpV3, hpV4]; ring
    · intro e' _ he'; simp [he']
    · intro h; exact absurd (Finset.mem_univ e0) h
  -- Apply `t3mct_trace_eq` directly!
  rw [hT_eval M1, hT_eval M2]
  exact t3mct_trace_eq p1 p2 B1 B2 C1 C2 D1 D2 W1 W2
    (fun b c d => by
      have h := heq ({1, 2, 3}, {4}) (by decide) (mk5 a0 b c d e0)
      simpa [hK_eval, p1, p2, B1, B2, C1, C2, D1, D2] using h)
    (fun a c d => by
      have h := heq ({4}, {0, 2, 3}) (by decide) (mk5 a b0 c d e0)
      simpa [hX1_eval, B1, B2, W1, W2] using h)
    (fun a b d => by
      have h := heq ({4}, {0, 1, 3}) (by decide) (mk5 a b c0 d e0)
      simpa [hX2_eval, C1, C2, W1, W2] using h)
    (fun a b c => by
      have h := heq ({4}, {0, 1, 2}) (by decide) (mk5 a b c d0 e0)
      simpa [hX3_eval, D1, D2, W1, W2] using h)
    (fun a c => by
      have h := heq ({4}, {0, 2}) (by decide) (mk5 a b0 c d0 e0)
      simpa [hX13_eval, B1, B2, D1, D2, W1, W2] using h)

/-! #### Witness B (`1-idx [37]`): Tensor-Network Dual `G37` (`A→B, A→C, A→E, B→D, C→D, D→E`) -/

/-- Directed edges of `G37`: `0→1, 0→2, 0→4, 1→3, 2→3, 3→4` (`A→B, A→C, A→E, B→D, C→D, D→E`). -/
def g37Dir (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨
  (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

instance : DecidableRel g37Dir := fun _ _ => by unfold g37Dir; infer_instance

private lemma g37Dir_lt {u v : Fin 5} (h : g37Dir u v) : u.val < v.val := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

private lemma g37Dir_acyclic : ∀ v : Fin 5, ¬ Relation.TransGen g37Dir v v := by
  intro v hp
  have hlt : ∀ a b : Fin 5, Relation.TransGen g37Dir a b → a.val < b.val := by
    intro a b h; induction h with
    | single hab => exact g37Dir_lt hab
    | tail _ hbc ih => exact lt_trans ih (g37Dir_lt hbc)
  exact lt_irrefl v.val (hlt v v hp)

/-- The 5-node, 6-edge tensor-network dual `G37`: `A→B, A→C, A→E, B→D, C→D, D→E`. -/
def G37 : SemiMarkovianGraph (Fin 5) Empty where
  dir := g37Dir
  decDir := inferInstance
  uChild₁ u := isEmptyElim u
  uChild₂ u := isEmptyElim u
  uChild_ne u := isEmptyElim u
  acyclic := g37Dir_acyclic

/-- The minimal 5-atom `T3MCT` premise set on `G37`:
`S5_37 = {P_D(B,C,E), P_{ACE}(D), P_{ABE}(D), P_{ABC}(E), P_{AC}(E)}`. -/
def S5_37 : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  { ({1, 2, 4}, {3}),
    ({3}, {0, 2, 4}),
    ({3}, {0, 1, 4}),
    ({4}, {0, 1, 2}),
    ({4}, {0, 2}) }

lemma S5_37_disjoint : ∀ p ∈ S5_37, Disjoint p.1 p.2 := by
  intro p hp
  simp only [S5_37, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Theorem (`g37_target_PGIdentifiable`):**
On `G37`, the 5-atom premise set `S5_37` uniquely identifies `P(E) = Q({4}, ∅)` over ALL finite
domains (zero positivity and zero rank assumptions, via `t3mct_trace_eq`)! -/
theorem g37_target_PGIdentifiable : PGIdentifiable G37 S5_37 {4} ∅ := by
  intro D M1 M2 _ _ heq obs
  let a0 : D.Dom 0 := obs 0
  let b0 : D.Dom 1 := obs 1
  let c0 : D.Dom 2 := obs 2
  let d0 : D.Dom 3 := obs 3
  let e0 : D.Dom 4 := obs 4
  let emptyU : ∀ u : Empty, M1.DomU u := fun u => isEmptyElim u
  let emptyU2 : ∀ u : Empty, M2.DomU u := fun u => isEmptyElim u
  -- Role map for `G37`: `D(a, d) := P(e0 | a, d)` and `W(b, c, d) := P(d | b, c)`!
  let p1 : D.Dom 0 → ℝ := fun a => M1.pV 0 (mk5 a b0 c0 d0 e0) emptyU
  let p2 : D.Dom 0 → ℝ := fun a => M2.pV 0 (mk5 a b0 c0 d0 e0) emptyU2
  let B1 : D.Dom 0 → D.Dom 1 → ℝ := fun a b => M1.pV 1 (mk5 a b c0 d0 e0) emptyU
  let B2 : D.Dom 0 → D.Dom 1 → ℝ := fun a b => M2.pV 1 (mk5 a b c0 d0 e0) emptyU2
  let C1 : D.Dom 0 → D.Dom 2 → ℝ := fun a c => M1.pV 2 (mk5 a b0 c d0 e0) emptyU
  let C2 : D.Dom 0 → D.Dom 2 → ℝ := fun a c => M2.pV 2 (mk5 a b0 c d0 e0) emptyU2
  let D1 : D.Dom 0 → D.Dom 3 → ℝ := fun a d => M1.pV 4 (mk5 a b0 c0 d e0) emptyU
  let D2 : D.Dom 0 → D.Dom 3 → ℝ := fun a d => M2.pV 4 (mk5 a b0 c0 d e0) emptyU2
  let W1 : D.Dom 1 → D.Dom 2 → D.Dom 3 → ℝ := fun b c d => M1.pV 3 (mk5 a0 b c d e0) emptyU
  let W2 : D.Dom 1 → D.Dom 2 → D.Dom 3 → ℝ := fun b c d => M2.pV 3 (mk5 a0 b c d e0) emptyU2
  have hpV0 : ∀ (M : CausalModel G37 D) a b c d e,
      M.pV 0 (mk5 a b c d e) (fun u => isEmptyElim u) =
      M.pV 0 (mk5 a b0 c0 d0 e0) (fun u => isEmptyElim u) := fun M a b c d e =>
    M.pV_local 0 _ _ _ _ rfl (fun p hp => by fin_cases p <;> exact absurd hp (by decide))
      (fun u => isEmptyElim u)
  have hpV1 : ∀ (M : CausalModel G37 D) a b c d e,
      M.pV 1 (mk5 a b c d e) (fun u => isEmptyElim u) =
      M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) := fun M a b c d e =>
    M.pV_local 1 _ _ _ _ rfl (fun p hp => by fin_cases p <;> first | exact absurd hp (by decide) | rfl)
      (fun u => isEmptyElim u)
  have hpV2 : ∀ (M : CausalModel G37 D) a b c d e,
      M.pV 2 (mk5 a b c d e) (fun u => isEmptyElim u) =
      M.pV 2 (mk5 a b0 c d0 e0) (fun u => isEmptyElim u) := fun M a b c d e =>
    M.pV_local 2 _ _ _ _ rfl (fun p hp => by fin_cases p <;> first | exact absurd hp (by decide) | rfl)
      (fun u => isEmptyElim u)
  have hpV3 : ∀ (M : CausalModel G37 D) a b c d e,
      M.pV 3 (mk5 a b c d e) (fun u => isEmptyElim u) =
      M.pV 3 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := fun M a b c d e =>
    M.pV_local 3 _ _ _ _ rfl (fun p hp => by fin_cases p <;> first | exact absurd hp (by decide) | rfl)
      (fun u => isEmptyElim u)
  have hpV4 : ∀ (M : CausalModel G37 D) a b c d,
      M.pV 4 (mk5 a b c d e0) (fun u => isEmptyElim u) =
      M.pV 4 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) := fun M a b c d =>
    M.pV_local 4 _ _ _ _ rfl (fun p hp => by fin_cases p <;> first | exact absurd hp (by decide) | rfl)
      (fun u => isEmptyElim u)
  have hK_eval : ∀ (M : CausalModel G37 D) b c d,
      M.QXY {1, 2, 4} {3} (mk5 a0 b c d e0) =
        ∑ a, M.pV 0 (mk5 a b0 c0 d0 e0) (fun u => isEmptyElim u) *
             M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) *
             M.pV 2 (mk5 a b0 c d0 e0) (fun u => isEmptyElim u) *
             M.pV 4 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) := by
    intro M b c d
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({3} : Finset (Fin 5))) = ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({1, 2, 4} ∪ {3}) (mk5 a' b' c' d' e') (mk5 a0 b c d e0) ↔
        b' = b ∧ c' = c ∧ d' = d ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    apply Finset.sum_congr rfl; intro a' _
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single c, Finset.sum_eq_single d,
      Finset.sum_eq_single e0]
    · simp only [and_self, ↓reduceIte]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton, hpV0, hpV1, hpV2, hpV4]; ring
    · intro e' _ he'; simp [he']
    · intro h; exact absurd (Finset.mem_univ e0) h
    · intro d' _ hd'; apply Finset.sum_eq_zero; intro e' _; simp [hd']
    · intro h; exact absurd (Finset.mem_univ d) h
    · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [hc']
    · intro h; exact absurd (Finset.mem_univ c) h
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro d' _
      apply Finset.sum_eq_zero; intro e' _; simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h
  have hX1_eval : ∀ (M : CausalModel G37 D) a c d,
      M.QXY {3} {0, 2, 4} (mk5 a b0 c d e0) =
        ∑ b, M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) *
             M.pV 3 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M a c d
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({0, 2, 4} : Finset (Fin 5))) = ({1, 3} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({3} ∪ {0, 2, 4}) (mk5 a' b' c' d' e') (mk5 a b0 c d e0) ↔
        a' = a ∧ c' = c ∧ d' = d ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 0 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro b' _
      rw [Finset.sum_eq_single c, Finset.sum_eq_single d, Finset.sum_eq_single e0]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.prod_insert (by decide), Finset.prod_singleton, hpV1, hpV3]
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ e0) h
      · intro d' _ hd'; apply Finset.sum_eq_zero; intro e' _; simp [hd']
      · intro h; exact absurd (Finset.mem_univ d) h
      · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hX2_eval : ∀ (M : CausalModel G37 D) a b d,
      M.QXY {3} {0, 1, 4} (mk5 a b c0 d e0) =
        ∑ c, M.pV 2 (mk5 a b0 c d0 e0) (fun u => isEmptyElim u) *
             M.pV 3 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M a b d
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({0, 1, 4} : Finset (Fin 5))) = ({2, 3} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({3} ∪ {0, 1, 4}) (mk5 a' b' c' d' e') (mk5 a b c0 d e0) ↔
        a' = a ∧ b' = b ∧ d' = d ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · apply Finset.sum_congr rfl; intro c' _
      rw [Finset.sum_eq_single d, Finset.sum_eq_single e0]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.prod_insert (by decide), Finset.prod_singleton, hpV2, hpV3]
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ e0) h
      · intro d' _ hd'; apply Finset.sum_eq_zero; intro e' _; simp [hd']
      · intro h; exact absurd (Finset.mem_univ d) h
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro d' _
      apply Finset.sum_eq_zero; intro e' _; simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hX3_eval : ∀ (M : CausalModel G37 D) a b c,
      M.QXY {4} {0, 1, 2} (mk5 a b c d0 e0) =
        ∑ d, M.pV 4 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) *
             M.pV 3 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M a b c
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({0, 1, 2} : Finset (Fin 5))) = ({3, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({4} ∪ {0, 1, 2}) (mk5 a' b' c' d' e') (mk5 a b c d0 e0) ↔
        a' = a ∧ b' = b ∧ c' = c ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b, Finset.sum_eq_single c]
    · apply Finset.sum_congr rfl; intro d' _
      rw [Finset.sum_eq_single e0]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.prod_insert (by decide), Finset.prod_singleton, hpV3, hpV4]; ring
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ e0) h
    · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [hc']
    · intro h; exact absurd (Finset.mem_univ c) h
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro d' _
      apply Finset.sum_eq_zero; intro e' _; simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hX13_eval : ∀ (M : CausalModel G37 D) a c,
      M.QXY {4} {0, 2} (mk5 a b0 c d0 e0) =
        ∑ b, ∑ d, M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) *
                  M.pV 4 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) *
                  M.pV 3 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M a c
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ ({0, 2} : Finset (Fin 5))) = ({1, 3, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({4} ∪ {0, 2}) (mk5 a' b' c' d' e') (mk5 a b0 c d0 e0) ↔
        a' = a ∧ c' = c ∧ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact ⟨h 0 (by decide), h 2 (by decide), h 4 (by decide)⟩
      · rintro ⟨rfl, rfl, rfl⟩ v hv
        fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro b' _
      rw [Finset.sum_eq_single c]
      · apply Finset.sum_congr rfl; intro d' _
        rw [Finset.sum_eq_single e0]
        · simp only [and_self, ↓reduceIte]
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_singleton, hpV1, hpV3, hpV4]; ring
        · intro e' _ he'; simp [he']
        · intro h; exact absurd (Finset.mem_univ e0) h
      · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _; apply Finset.sum_eq_zero; intro e' _; simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hT_eval : ∀ (M : CausalModel G37 D),
      M.QXY {4} ∅ obs =
        ∑ a, ∑ b, ∑ c, ∑ d,
          M.pV 0 (mk5 a b0 c0 d0 e0) (fun u => isEmptyElim u) *
          M.pV 1 (mk5 a b c0 d0 e0) (fun u => isEmptyElim u) *
          M.pV 2 (mk5 a b0 c d0 e0) (fun u => isEmptyElim u) *
          M.pV 4 (mk5 a b0 c0 d e0) (fun u => isEmptyElim u) *
          M.pV 3 (mk5 a0 b c d e0) (fun u => isEmptyElim u) := by
    intro M
    unfold CausalModel.QXY
    rw [Finset.sum_filter, sum_obs5]
    have hP : (Finset.univ \ (∅ : Finset (Fin 5))) = ({0, 1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have hAg : ∀ a' b' c' d' e',
        AgreeOn ({4} ∪ ∅) (mk5 a' b' c' d' e') obs ↔ e' = e0 := by
      intro a' b' c' d' e'; constructor
      · intro h; exact h 4 (by decide)
      · rintro rfl v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hAg, markov5_Q_eq, hP]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    rw [Finset.sum_eq_single e0]
    · simp only [↓reduceIte]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton, hpV0, hpV1, hpV2, hpV3, hpV4]; ring
    · intro e' _ he'; simp [he']
    · intro h; exact absurd (Finset.mem_univ e0) h
  rw [hT_eval M1, hT_eval M2]
  exact t3mct_trace_eq p1 p2 B1 B2 C1 C2 D1 D2 W1 W2
    (fun b c d => by
      have h := heq ({1, 2, 4}, {3}) (by decide) (mk5 a0 b c d e0)
      simpa [hK_eval, p1, p2, B1, B2, C1, C2, D1, D2] using h)
    (fun a c d => by
      have h := heq ({3}, {0, 2, 4}) (by decide) (mk5 a b0 c d e0)
      simpa [hX1_eval, B1, B2, W1, W2] using h)
    (fun a b d => by
      have h := heq ({3}, {0, 1, 4}) (by decide) (mk5 a b c0 d e0)
      simpa [hX2_eval, C1, C2, W1, W2] using h)
    (fun a b c => by
      have h := heq ({4}, {0, 1, 2}) (by decide) (mk5 a b c d0 e0)
      simpa [hX3_eval, D1, D2, W1, W2] using h)
    (fun a c => by
      have h := heq ({4}, {0, 2}) (by decide) (mk5 a b0 c d0 e0)
      simpa [hX13_eval, B1, B2, D1, D2, W1, W2] using h)

end Witnesses5Node

/-! ### Part 3: Formal Disproof of Completeness of `TCPlus := TC + ADMG Gen-MCT` at `n = 5` -/

section DisproofTCPlus

/-- Exact 27-atom closure invariant `Cl26` (the empty atom `(∅, ∅)` plus the 26 avoiding Catoms of
`G9`), closed under ALL 10 constructors of `TCPlusDerivable` (`input, empty, canon_down, canon_up,
r1, r2, r4, r3, hg, genMCT`)! -/
def Cl26 : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  { (∅, ∅),
    ({1}, {0, 1}), ({2}, {0, 2}), ({1, 2}, {0, 1, 2}),
    ({3}, {0, 3}), ({1, 3}, {0, 1, 3}), ({2, 3}, {0, 2, 3}), ({1, 2, 3}, {0, 1, 2, 3}),
    ({4}, {1, 4}), ({4}, {0, 1, 4}), ({4}, {2, 4}), ({4}, {0, 2, 4}),
    ({4}, {1, 2, 4}), ({4}, {0, 1, 2, 4}), ({4}, {3, 4}), ({4}, {0, 3, 4}),
    ({4}, {1, 3, 4}), ({4}, {0, 1, 3, 4}), ({4}, {2, 3, 4}), ({4}, {0, 2, 3, 4}),
    ({4}, {1, 2, 3, 4}),
    ({1, 4}, {0, 1, 2, 4}), ({1, 4}, {0, 1, 3, 4}),
    ({2, 4}, {0, 1, 2, 4}), ({2, 4}, {0, 2, 3, 4}),
    ({3, 4}, {0, 1, 3, 4}), ({3, 4}, {0, 2, 3, 4}) }

private def hasBit (m : Nat) (i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1

private def toMask (A : Finset (Fin 5)) : Fin 32 :=
  ⟨(if (0 : Fin 5) ∈ A then 1 else 0) +
   (if (1 : Fin 5) ∈ A then 2 else 0) +
   (if (2 : Fin 5) ∈ A then 4 else 0) +
   (if (3 : Fin 5) ∈ A then 8 else 0) +
   (if (4 : Fin 5) ∈ A then 16 else 0), by split_ifs <;> omega⟩

private def fromMask (m : Fin 32) : Finset (Fin 5) :=
  Finset.univ.filter (fun v : Fin 5 => hasBit m.val v.val = true)

private def ancMask9 (p x : Nat) : Nat :=
  let a4 := hasBit p 4 && hasBit x 4
  let a3 := hasBit p 3 && (hasBit x 3 || a4)
  let a2 := hasBit p 2 && (hasBit x 2 || a4)
  let a1 := hasBit p 1 && (hasBit x 1 || a4)
  let a0 := hasBit p 0 && (hasBit x 0 || a1 || a2 || a3)
  (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
    (if a3 then 8 else 0) + (if a4 then 16 else 0)

private def openMask9 (x p t : Nat) : Nat :=
  let out := p - (p &&& t)
  let paOut0 := hasBit out 1 || hasBit out 2 || hasBit out 3
  let paOut1 := hasBit out 4
  let paOut2 := hasBit out 4
  let paOut3 := hasBit out 4
  let o0 := hasBit t 0 && (hasBit x 0 || paOut0)
  let o1 := hasBit t 1 && (hasBit x 1 || paOut1)
  let o2 := hasBit t 2 && (hasBit x 2 || paOut2)
  let o3 := hasBit t 3 && (hasBit x 3 || paOut3)
  let o4 := hasBit t 4 && hasBit x 4
  (if o0 then 1 else 0) + (if o1 then 2 else 0) + (if o2 then 4 else 0) +
    (if o3 then 8 else 0) + (if o4 then 16 else 0)

private def inCl26Mask (x d : Nat) : Bool :=
  (x == 0 && d == 0) ||
  (x == 2 && d == 3) || (x == 4 && d == 5) || (x == 6 && d == 7) ||
  (x == 8 && d == 9) || (x == 10 && d == 11) || (x == 12 && d == 13) || (x == 14 && d == 15) ||
  (x == 16 && d == 18) || (x == 16 && d == 19) || (x == 16 && d == 20) || (x == 16 && d == 21) ||
  (x == 16 && d == 22) || (x == 16 && d == 23) || (x == 16 && d == 24) || (x == 16 && d == 25) ||
  (x == 16 && d == 26) || (x == 16 && d == 27) || (x == 16 && d == 28) || (x == 16 && d == 29) ||
  (x == 16 && d == 30) ||
  (x == 18 && d == 23) || (x == 18 && d == 27) ||
  (x == 20 && d == 23) || (x == 20 && d == 29) ||
  (x == 24 && d == 27) || (x == 24 && d == 29)

private lemma eq_of_hasBit_eq : ∀ a b : Fin 32,
    (∀ i : Fin 5, hasBit a.val i.val = hasBit b.val i.val) → a = b := by decide

private lemma and_lt32 : ∀ a b : Fin 32, (a.val &&& b.val) < 32 := by decide
private lemma or_lt32 : ∀ a b : Fin 32, (a.val ||| b.val) < 32 := by decide
private lemma ancMask9_lt32 : ∀ p x : Fin 32, ancMask9 p.val x.val < 32 := by decide
private lemma openMask9_lt32 : ∀ x p t : Fin 32, openMask9 x.val p.val t.val < 32 := by decide

private lemma hasBit_and : ∀ a b : Fin 32, ∀ i : Fin 5,
    hasBit (a.val &&& b.val) i.val = (hasBit a.val i.val && hasBit b.val i.val) := by decide

private lemma hasBit_or : ∀ a b : Fin 32, ∀ i : Fin 5,
    hasBit (a.val ||| b.val) i.val = (hasBit a.val i.val || hasBit b.val i.val) := by decide

private lemma hasBit_sdiff : ∀ a b : Fin 32, ∀ i : Fin 5,
    hasBit (a.val - (a.val &&& b.val)) i.val = (hasBit a.val i.val && !hasBit b.val i.val) := by decide

private lemma hasBit_mk5 (b0 b1 b2 b3 b4 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0)
    hasBit m 0 = b0 ∧ hasBit m 1 = b1 ∧ hasBit m 2 = b2 ∧ hasBit m 3 = b3 ∧ hasBit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma hasBit_toMask (A : Finset (Fin 5)) (v : Fin 5) :
    hasBit (toMask A).val v.val = decide (v ∈ A) := by
  have h := hasBit_mk5 (decide ((0 : Fin 5) ∈ A)) (decide ((1 : Fin 5) ∈ A))
    (decide ((2 : Fin 5) ∈ A)) (decide ((3 : Fin 5) ∈ A)) (decide ((4 : Fin 5) ∈ A))
  have hm : (toMask A).val =
      (if decide ((0 : Fin 5) ∈ A) then 1 else 0) +
      (if decide ((1 : Fin 5) ∈ A) then 2 else 0) +
      (if decide ((2 : Fin 5) ∈ A) then 4 else 0) +
      (if decide ((3 : Fin 5) ∈ A) then 8 else 0) +
      (if decide ((4 : Fin 5) ∈ A) then 16 else 0) := by simp [toMask]
  rw [hm]
  fin_cases v
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

private lemma fromMask_toMask (A : Finset (Fin 5)) : fromMask (toMask A) = A := by
  ext v; simp [fromMask, hasBit_toMask]

private lemma toMask_inter (A B : Finset (Fin 5)) :
    (toMask (A ∩ B)).val = (toMask A).val &&& (toMask B).val := by
  have heq : toMask (A ∩ B) = ⟨(toMask A).val &&& (toMask B).val, and_lt32 _ _⟩ := by
    apply eq_of_hasBit_eq; intro i
    rw [hasBit_toMask, hasBit_and, hasBit_toMask, hasBit_toMask]
    simp [Finset.mem_inter]
  exact congrArg Fin.val heq

private lemma toMask_union (A B : Finset (Fin 5)) :
    (toMask (A ∪ B)).val = (toMask A).val ||| (toMask B).val := by
  have heq : toMask (A ∪ B) = ⟨(toMask A).val ||| (toMask B).val, or_lt32 _ _⟩ := by
    apply eq_of_hasBit_eq; intro i
    rw [hasBit_toMask, hasBit_or, hasBit_toMask, hasBit_toMask]
    simp [Finset.mem_union]
  exact congrArg Fin.val heq

private lemma mem_ancIn_G9_iff (P X : Finset (Fin 5)) :
    ((4 : Fin 5) ∈ G9.ancIn P X ↔ (4 : Fin 5) ∈ P ∧ (4 : Fin 5) ∈ X) ∧
    ((3 : Fin 5) ∈ G9.ancIn P X ↔ (3 : Fin 5) ∈ P ∧ ((3 : Fin 5) ∈ X ∨ (4 : Fin 5) ∈ G9.ancIn P X)) ∧
    ((2 : Fin 5) ∈ G9.ancIn P X ↔ (2 : Fin 5) ∈ P ∧ ((2 : Fin 5) ∈ X ∨ (4 : Fin 5) ∈ G9.ancIn P X)) ∧
    ((1 : Fin 5) ∈ G9.ancIn P X ↔ (1 : Fin 5) ∈ P ∧ ((1 : Fin 5) ∈ X ∨ (4 : Fin 5) ∈ G9.ancIn P X)) ∧
    ((0 : Fin 5) ∈ G9.ancIn P X ↔ (0 : Fin 5) ∈ P ∧
      ((0 : Fin 5) ∈ X ∨ (1 : Fin 5) ∈ G9.ancIn P X ∨ (2 : Fin 5) ∈ G9.ancIn P X ∨ (3 : Fin 5) ∈ G9.ancIn P X)) := by
  have hmem : ∀ v : Fin 5, v ∈ G9.ancIn P X ↔
      ∃ y ∈ X ∩ P, v ∈ P ∧ Relation.ReflTransGen (G9.dirIn P) v y :=
    fun v => G9.mem_ancIn_iff
  have hstep : ∀ u w : Fin 5,
      Relation.ReflTransGen (G9.dirIn P) u w →
      u = w ∨ ∃ z, u ∈ P ∧ z ∈ P ∧ G9.dir u z ∧ Relation.ReflTransGen (G9.dirIn P) z w := by
    intro u w h; cases h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | head h1 h2 _ => exact Or.inr ⟨_, h1.1, h1.2.1, h1.2.2, h2⟩
  have h4 : (4 : Fin 5) ∈ G9.ancIn P X ↔ (4 : Fin 5) ∈ P ∧ (4 : Fin 5) ∈ X := by
    rw [hmem]; constructor
    · rintro ⟨y, hyXP, h4P, hp⟩
      rcases hstep _ _ hp with rfl | ⟨z, _, _, hdir, _⟩
      · exact ⟨h4P, (Finset.mem_inter.mp hyXP).1⟩
      · fin_cases z <;> simp [G9, g9Dir] at hdir
    · rintro ⟨h4P, h4X⟩; exact ⟨4, Finset.mem_inter.mpr ⟨h4X, h4P⟩, h4P, Relation.ReflTransGen.refl⟩
  have hmid : ∀ m : Fin 5, (∀ z : Fin 5, G9.dir m z ↔ z = 4) →
      (m ∈ G9.ancIn P X ↔ m ∈ P ∧ (m ∈ X ∨ (4 : Fin 5) ∈ G9.ancIn P X)) := by
    intro m hm
    rw [hmem]; constructor
    · rintro ⟨y, hyXP, hmP, hp⟩
      refine ⟨hmP, ?_⟩
      rcases hstep _ _ hp with rfl | ⟨z, _, hzP, hdir, hp'⟩
      · exact Or.inl (Finset.mem_inter.mp hyXP).1
      · rw [hm] at hdir; subst hdir
        exact Or.inr ((hmem 4).mpr ⟨y, hyXP, hzP, hp'⟩)
    · rintro ⟨hmP, hmX | h4A⟩
      · exact ⟨m, Finset.mem_inter.mpr ⟨hmX, hmP⟩, hmP, Relation.ReflTransGen.refl⟩
      · obtain ⟨y, hyXP, h4P, hp⟩ := (hmem 4).mp h4A
        exact ⟨y, hyXP, hmP, Relation.ReflTransGen.head ⟨hmP, h4P, (hm 4).mpr rfl⟩ hp⟩
  have h3 := hmid 3 (fun z => by fin_cases z <;> decide)
  have h2 := hmid 2 (fun z => by fin_cases z <;> decide)
  have h1 := hmid 1 (fun z => by fin_cases z <;> decide)
  have h0 : (0 : Fin 5) ∈ G9.ancIn P X ↔ (0 : Fin 5) ∈ P ∧
      ((0 : Fin 5) ∈ X ∨ (1 : Fin 5) ∈ G9.ancIn P X ∨ (2 : Fin 5) ∈ G9.ancIn P X ∨ (3 : Fin 5) ∈ G9.ancIn P X) := by
    rw [hmem]; constructor
    · rintro ⟨y, hyXP, h0P, hp⟩
      refine ⟨h0P, ?_⟩
      rcases hstep _ _ hp with rfl | ⟨z, _, hzP, hdir, hp'⟩
      · exact Or.inl (Finset.mem_inter.mp hyXP).1
      · fin_cases z
        · simp [G9, g9Dir] at hdir
        · exact Or.inr (Or.inl ((hmem 1).mpr ⟨y, hyXP, hzP, hp'⟩))
        · exact Or.inr (Or.inr (Or.inl ((hmem 2).mpr ⟨y, hyXP, hzP, hp'⟩)))
        · exact Or.inr (Or.inr (Or.inr ((hmem 3).mpr ⟨y, hyXP, hzP, hp'⟩)))
        · simp [G9, g9Dir] at hdir
    · rintro ⟨h0P, h0X | h1A | h2A | h3A⟩
      · exact ⟨0, Finset.mem_inter.mpr ⟨h0X, h0P⟩, h0P, Relation.ReflTransGen.refl⟩
      · obtain ⟨y, hyXP, h1P, hp⟩ := (hmem 1).mp h1A
        exact ⟨y, hyXP, h0P, Relation.ReflTransGen.head ⟨h0P, h1P, by decide⟩ hp⟩
      · obtain ⟨y, hyXP, h2P, hp⟩ := (hmem 2).mp h2A
        exact ⟨y, hyXP, h0P, Relation.ReflTransGen.head ⟨h0P, h2P, by decide⟩ hp⟩
      · obtain ⟨y, hyXP, h3P, hp⟩ := (hmem 3).mp h3A
        exact ⟨y, hyXP, h0P, Relation.ReflTransGen.head ⟨h0P, h3P, by decide⟩ hp⟩
  exact ⟨h4, h3, h2, h1, h0⟩

private lemma toMask_ancIn9 (P X : Finset (Fin 5)) :
    (toMask (G9.ancIn P X)).val = ancMask9 (toMask P).val (toMask X).val := by
  have ⟨h4, h3, h2, h1, h0⟩ := mem_ancIn_G9_iff P X
  have heq : toMask (G9.ancIn P X) = ⟨ancMask9 (toMask P).val (toMask X).val, ancMask9_lt32 _ _⟩ := by
    apply eq_of_hasBit_eq; intro i
    have hP0 : hasBit (toMask P).val 0 = decide ((0 : Fin 5) ∈ P) := hasBit_toMask P 0
    have hP1 : hasBit (toMask P).val 1 = decide ((1 : Fin 5) ∈ P) := hasBit_toMask P 1
    have hP2 : hasBit (toMask P).val 2 = decide ((2 : Fin 5) ∈ P) := hasBit_toMask P 2
    have hP3 : hasBit (toMask P).val 3 = decide ((3 : Fin 5) ∈ P) := hasBit_toMask P 3
    have hP4 : hasBit (toMask P).val 4 = decide ((4 : Fin 5) ∈ P) := hasBit_toMask P 4
    have hX0 : hasBit (toMask X).val 0 = decide ((0 : Fin 5) ∈ X) := hasBit_toMask X 0
    have hX1 : hasBit (toMask X).val 1 = decide ((1 : Fin 5) ∈ X) := hasBit_toMask X 1
    have hX2 : hasBit (toMask X).val 2 = decide ((2 : Fin 5) ∈ X) := hasBit_toMask X 2
    have hX3 : hasBit (toMask X).val 3 = decide ((3 : Fin 5) ∈ X) := hasBit_toMask X 3
    have hX4 : hasBit (toMask X).val 4 = decide ((4 : Fin 5) ∈ X) := hasBit_toMask X 4
    set a4 := hasBit (toMask P).val 4 && hasBit (toMask X).val 4
    set a3 := hasBit (toMask P).val 3 && (hasBit (toMask X).val 3 || a4)
    set a2 := hasBit (toMask P).val 2 && (hasBit (toMask X).val 2 || a4)
    set a1 := hasBit (toMask P).val 1 && (hasBit (toMask X).val 1 || a4)
    set a0 := hasBit (toMask P).val 0 && (hasBit (toMask X).val 0 || a1 || a2 || a3)
    have hbits := hasBit_mk5 a0 a1 a2 a3 a4
    have ha4 : a4 = decide ((4 : Fin 5) ∈ G9.ancIn P X) := by
      simp [a4, hP4, hX4, h4]
    have ha3 : a3 = decide ((3 : Fin 5) ∈ G9.ancIn P X) := by
      simp [a3, ha4, hP3, hX3, h3]
    have ha2 : a2 = decide ((2 : Fin 5) ∈ G9.ancIn P X) := by
      simp [a2, ha4, hP2, hX2, h2]
    have ha1 : a1 = decide ((1 : Fin 5) ∈ G9.ancIn P X) := by
      simp [a1, ha4, hP1, hX1, h1]
    have ha0 : a0 = decide ((0 : Fin 5) ∈ G9.ancIn P X) := by
      simp [a0, ha1, ha2, ha3, hP0, hX0, h0, Bool.or_assoc]
    fin_cases i
    · rw [hasBit_toMask]; dsimp only [ancMask9]; exact (ha0.symm.trans hbits.1.symm)
    · rw [hasBit_toMask]; dsimp only [ancMask9]; exact (ha1.symm.trans hbits.2.1.symm)
    · rw [hasBit_toMask]; dsimp only [ancMask9]; exact (ha2.symm.trans hbits.2.2.1.symm)
    · rw [hasBit_toMask]; dsimp only [ancMask9]; exact (ha3.symm.trans hbits.2.2.2.1.symm)
    · rw [hasBit_toMask]; dsimp only [ancMask9]; exact (ha4.symm.trans hbits.2.2.2.2.symm)
  exact congrArg Fin.val heq

private lemma toMask_openIdx9 (X P T : Finset (Fin 5)) :
    (toMask (openIdx G9 X P T)).val = openMask9 (toMask X).val (toMask P).val (toMask T).val := by
  have hmem : ∀ v : Fin 5, v ∈ openIdx G9 X P T ↔
      v ∈ T ∧ (v ∈ X ∨ ∃ w ∈ P \ T, G9.dir v w) := by
    intro v
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have h0 : (0 : Fin 5) ∈ openIdx G9 X P T ↔ (0 : Fin 5) ∈ T ∧
      ((0 : Fin 5) ∈ X ∨ ((1 : Fin 5) ∈ P ∧ (1 : Fin 5) ∉ T) ∨
       ((2 : Fin 5) ∈ P ∧ (2 : Fin 5) ∉ T) ∨ ((3 : Fin 5) ∈ P ∧ (3 : Fin 5) ∉ T)) := by
    rw [hmem]; constructor
    · rintro ⟨hT, hX | ⟨w, hw, hd⟩⟩
      · exact ⟨hT, Or.inl hX⟩
      · fin_cases w
        · simp [G9, g9Dir] at hd
        · exact ⟨hT, Or.inr (Or.inl (Finset.mem_sdiff.mp hw))⟩
        · exact ⟨hT, Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mp hw)))⟩
        · exact ⟨hT, Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hw)))⟩
        · simp [G9, g9Dir] at hd
    · rintro ⟨hT, hX | h1 | h2 | h3⟩
      · exact ⟨hT, Or.inl hX⟩
      · exact ⟨hT, Or.inr ⟨1, Finset.mem_sdiff.mpr h1, by decide⟩⟩
      · exact ⟨hT, Or.inr ⟨2, Finset.mem_sdiff.mpr h2, by decide⟩⟩
      · exact ⟨hT, Or.inr ⟨3, Finset.mem_sdiff.mpr h3, by decide⟩⟩
  have hmid : ∀ m : Fin 5, (∀ w : Fin 5, G9.dir m w ↔ w = 4) →
      (m ∈ openIdx G9 X P T ↔ m ∈ T ∧ (m ∈ X ∨ ((4 : Fin 5) ∈ P ∧ (4 : Fin 5) ∉ T))) := by
    intro m hm; rw [hmem]; constructor
    · rintro ⟨hT, hX | ⟨w, hw, hd⟩⟩
      · exact ⟨hT, Or.inl hX⟩
      · rw [hm] at hd; subst hd; exact ⟨hT, Or.inr (Finset.mem_sdiff.mp hw)⟩
    · rintro ⟨hT, hX | h4⟩
      · exact ⟨hT, Or.inl hX⟩
      · exact ⟨hT, Or.inr ⟨4, Finset.mem_sdiff.mpr h4, (hm 4).mpr rfl⟩⟩
  have h1 := hmid 1 (fun w => by fin_cases w <;> decide)
  have h2 := hmid 2 (fun w => by fin_cases w <;> decide)
  have h3 := hmid 3 (fun w => by fin_cases w <;> decide)
  have h4 : (4 : Fin 5) ∈ openIdx G9 X P T ↔ (4 : Fin 5) ∈ T ∧ (4 : Fin 5) ∈ X := by
    rw [hmem]; constructor
    · rintro ⟨hT, hX | ⟨w, _, hd⟩⟩
      · exact ⟨hT, hX⟩
      · fin_cases w <;> simp [G9, g9Dir] at hd
    · rintro ⟨hT, hX⟩; exact ⟨hT, Or.inl hX⟩
  have heq : toMask (openIdx G9 X P T) =
      ⟨openMask9 (toMask X).val (toMask P).val (toMask T).val, openMask9_lt32 _ _ _⟩ := by
    apply eq_of_hasBit_eq; intro i
    set out := (toMask P).val - ((toMask P).val &&& (toMask T).val)
    have hOut : ∀ j : Fin 5, hasBit out j.val = decide (j ∈ P ∧ j ∉ T) := by
      intro j
      have := hasBit_sdiff (toMask P) (toMask T) j
      rw [hasBit_toMask, hasBit_toMask] at this
      simpa [out] using this
    set b0 := hasBit (toMask T).val 0 && (hasBit (toMask X).val 0 || (hasBit out 1 || hasBit out 2 || hasBit out 3))
    set b1 := hasBit (toMask T).val 1 && (hasBit (toMask X).val 1 || hasBit out 4)
    set b2 := hasBit (toMask T).val 2 && (hasBit (toMask X).val 2 || hasBit out 4)
    set b3 := hasBit (toMask T).val 3 && (hasBit (toMask X).val 3 || hasBit out 4)
    set b4 := hasBit (toMask T).val 4 && hasBit (toMask X).val 4
    have hbits := hasBit_mk5 b0 b1 b2 b3 b4
    have hT0 : hasBit (toMask T).val 0 = decide ((0 : Fin 5) ∈ T) := hasBit_toMask T 0
    have hT1 : hasBit (toMask T).val 1 = decide ((1 : Fin 5) ∈ T) := hasBit_toMask T 1
    have hT2 : hasBit (toMask T).val 2 = decide ((2 : Fin 5) ∈ T) := hasBit_toMask T 2
    have hT3 : hasBit (toMask T).val 3 = decide ((3 : Fin 5) ∈ T) := hasBit_toMask T 3
    have hT4 : hasBit (toMask T).val 4 = decide ((4 : Fin 5) ∈ T) := hasBit_toMask T 4
    have hX0 : hasBit (toMask X).val 0 = decide ((0 : Fin 5) ∈ X) := hasBit_toMask X 0
    have hX1 : hasBit (toMask X).val 1 = decide ((1 : Fin 5) ∈ X) := hasBit_toMask X 1
    have hX2 : hasBit (toMask X).val 2 = decide ((2 : Fin 5) ∈ X) := hasBit_toMask X 2
    have hX3 : hasBit (toMask X).val 3 = decide ((3 : Fin 5) ∈ X) := hasBit_toMask X 3
    have hX4 : hasBit (toMask X).val 4 = decide ((4 : Fin 5) ∈ X) := hasBit_toMask X 4
    have hO1 : hasBit out 1 = decide ((1 : Fin 5) ∈ P ∧ (1 : Fin 5) ∉ T) := hOut 1
    have hO2 : hasBit out 2 = decide ((2 : Fin 5) ∈ P ∧ (2 : Fin 5) ∉ T) := hOut 2
    have hO3 : hasBit out 3 = decide ((3 : Fin 5) ∈ P ∧ (3 : Fin 5) ∉ T) := hOut 3
    have hO4 : hasBit out 4 = decide ((4 : Fin 5) ∈ P ∧ (4 : Fin 5) ∉ T) := hOut 4
    fin_cases i
    · rw [hasBit_toMask]; dsimp only [openMask9]; rw [hbits.1]; simp [b0, hT0, hX0, hO1, hO2, hO3, h0, Bool.or_assoc]
    · rw [hasBit_toMask]; dsimp only [openMask9]; rw [hbits.2.1]; simp [b1, hT1, hX1, hO4, h1]
    · rw [hasBit_toMask]; dsimp only [openMask9]; rw [hbits.2.2.1]; simp [b2, hT2, hX2, hO4, h2]
    · rw [hasBit_toMask]; dsimp only [openMask9]; rw [hbits.2.2.2.1]; simp [b3, hT3, hX3, hO4, h3]
    · rw [hasBit_toMask]; dsimp only [openMask9]; rw [hbits.2.2.2.2]; simp [b4, hT4, hX4, h4]
  exact congrArg Fin.val heq

private lemma inCl26Mask_iff (X D : Finset (Fin 5)) :
    inCl26Mask (toMask X).val (toMask D).val = true ↔ (X, D) ∈ Cl26 := by
  have h1 : ∀ A B : Finset (Fin 5), (toMask A).val = (toMask B).val ↔ A = B := by
    intro A B; constructor
    · intro h; ext v
      have := congrArg (fun n => hasBit n v.val) h
      simpa [hasBit_toMask] using this
    · intro h; rw [h]
  simp only [Cl26, Finset.mem_insert, Finset.mem_singleton, inCl26Mask, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  have e0  : (0  : Nat) = (toMask ∅).val := rfl
  have e2  : (2  : Nat) = (toMask {1}).val := rfl
  have e3  : (3  : Nat) = (toMask {0, 1}).val := rfl
  have e4  : (4  : Nat) = (toMask {2}).val := rfl
  have e5  : (5  : Nat) = (toMask {0, 2}).val := rfl
  have e6  : (6  : Nat) = (toMask {1, 2}).val := rfl
  have e7  : (7  : Nat) = (toMask {0, 1, 2}).val := rfl
  have e8  : (8  : Nat) = (toMask {3}).val := rfl
  have e9  : (9  : Nat) = (toMask {0, 3}).val := rfl
  have e10 : (10 : Nat) = (toMask {1, 3}).val := rfl
  have e11 : (11 : Nat) = (toMask {0, 1, 3}).val := rfl
  have e12 : (12 : Nat) = (toMask {2, 3}).val := rfl
  have e13 : (13 : Nat) = (toMask {0, 2, 3}).val := rfl
  have e14 : (14 : Nat) = (toMask {1, 2, 3}).val := rfl
  have e15 : (15 : Nat) = (toMask {0, 1, 2, 3}).val := rfl
  have e16 : (16 : Nat) = (toMask {4}).val := rfl
  have e18 : (18 : Nat) = (toMask {1, 4}).val := rfl
  have e19 : (19 : Nat) = (toMask {0, 1, 4}).val := rfl
  have e20 : (20 : Nat) = (toMask {2, 4}).val := rfl
  have e21 : (21 : Nat) = (toMask {0, 2, 4}).val := rfl
  have e22 : (22 : Nat) = (toMask {1, 2, 4}).val := rfl
  have e23 : (23 : Nat) = (toMask {0, 1, 2, 4}).val := rfl
  have e24 : (24 : Nat) = (toMask {3, 4}).val := rfl
  have e25 : (25 : Nat) = (toMask {0, 3, 4}).val := rfl
  have e26 : (26 : Nat) = (toMask {1, 3, 4}).val := rfl
  have e27 : (27 : Nat) = (toMask {0, 1, 3, 4}).val := rfl
  have e28 : (28 : Nat) = (toMask {2, 3, 4}).val := rfl
  have e29 : (29 : Nat) = (toMask {0, 2, 3, 4}).val := rfl
  have e30 : (30 : Nat) = (toMask {1, 2, 3, 4}).val := rfl
  simp only [e0, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e18, e19,
    e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, h1, Prod.ext_iff, or_assoc]

/-! #### Kernel-Checked Closure Lemmas for `R1`, `R2`, `R4`, `R3`/`HG`, and Algebraic `Gen-MCT` -/

private def goodMoveMask9 (x p t : Nat) : Bool :=
  (t &&& p) == t && inCl26Mask (openMask9 x p t) (ancMask9 t (openMask9 x p t))

private def hasMissingVertex9 (x p : Nat) : Bool :=
  (List.range 5).any fun v =>
    hasBit p v && (List.range 32).all fun t => !goodMoveMask9 x p t || !hasBit t v

private def hasOverlapBarrier9 (x p : Nat) (u w mMask : Nat) : Bool :=
  hasBit p u && hasBit p w &&
  (List.range 32).all fun t =>
    !goodMoveMask9 x p t ||
      (!(hasBit t u && hasBit t w) &&
       (!hasBit t u || (t &&& mMask) == mMask) &&
       (!hasBit t w || (t &&& mMask) != 0) &&
       ((t &&& mMask) == 0 || hasBit t u || hasBit t w))

private def checkAllHG9 : Bool :=
  (List.range 32).all fun p =>
    (List.range 32).all fun x =>
      inCl26Mask (x &&& p) (ancMask9 p (x &&& p)) ||
      hasMissingVertex9 x p ||
      hasOverlapBarrier9 x p 0 4 14 ||
      hasOverlapBarrier9 x p 0 4 12 ||
      hasOverlapBarrier9 x p 0 4 10 ||
      hasOverlapBarrier9 x p 0 4 8 ||
      hasOverlapBarrier9 x p 0 4 6 ||
      hasOverlapBarrier9 x p 0 4 4 ||
      hasOverlapBarrier9 x p 0 4 2

private lemma checkAllHG9_true : checkAllHG9 = true := by decide

private def checkAllR1_9 : Bool :=
  (List.range 32).all fun p =>
    (List.range 32).all fun x =>
      (List.range 32).all fun x' =>
        !((x &&& p) == x && (x' &&& x) == x' && inCl26Mask x (ancMask9 p x)) ||
        inCl26Mask x' (ancMask9 p x')

private lemma checkAllR1_9_true : checkAllR1_9 = true := by decide

private def checkAllR4_9 : Bool :=
  (List.range 32).all fun s1 =>
    (List.range 32).all fun s2 =>
      (List.range 32).all fun x =>
        let p := s1 ||| s2
        let pureSplit :=
          !(hasBit s1 0 && hasBit s2 1 && !hasBit x 0) &&
          !(hasBit s2 0 && hasBit s1 1 && !hasBit x 0) &&
          !(hasBit s1 0 && hasBit s2 2 && !hasBit x 0) &&
          !(hasBit s2 0 && hasBit s1 2 && !hasBit x 0) &&
          !(hasBit s1 0 && hasBit s2 3 && !hasBit x 0) &&
          !(hasBit s2 0 && hasBit s1 3 && !hasBit x 0) &&
          !(hasBit s1 1 && hasBit s2 4 && !hasBit x 1) &&
          !(hasBit s2 1 && hasBit s1 4 && !hasBit x 1) &&
          !(hasBit s1 2 && hasBit s2 4 && !hasBit x 2) &&
          !(hasBit s2 2 && hasBit s1 4 && !hasBit x 2) &&
          !(hasBit s1 3 && hasBit s2 4 && !hasBit x 3) &&
          !(hasBit s2 3 && hasBit s1 4 && !hasBit x 3)
        !((s1 &&& s2) == 0 && pureSplit && inCl26Mask (x &&& p) (ancMask9 p (x &&& p))) ||
        inCl26Mask (openMask9 x p s2) (ancMask9 s2 (openMask9 x p s2))

private lemma checkAllR4_9_true : checkAllR4_9 = true := by decide

private lemma r1_preserves_Cl26 {X X' P : Finset (Fin 5)}
    (hXP : X ⊆ P) (hX'X : X' ⊆ X) (hmem : (X, G9.ancIn P X) ∈ Cl26) :
    (X', G9.ancIn P X') ∈ Cl26 := by
  rw [← inCl26Mask_iff, toMask_ancIn9] at hmem ⊢
  have hchk := checkAllR1_9_true
  unfold checkAllR1_9 at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  have hspec := hchk (toMask P).val (toMask P).isLt (toMask X).val (toMask X).isLt
    (toMask X').val (toMask X').isLt
  have hxp : (toMask X).val &&& (toMask P).val = (toMask X).val := by
    rw [← toMask_inter, Finset.inter_eq_left.mpr hXP]
  have hx'x : (toMask X').val &&& (toMask X).val = (toMask X').val := by
    rw [← toMask_inter, Finset.inter_eq_left.mpr hX'X]
  rcases hspec with hfalse | hok
  · exfalso; rw [hxp, hx'x, hmem] at hfalse; simp at hfalse
  · exact hok

/-- Every `(X, P) ∈ Cl26` is a single latent-projected c-component on `G9`: whenever `u, v ∈ X`
are distinct, `0 ∈ P \ X` connects them via `PGIDHorizon.latProjBiB G9 (P \ X) u v = true`! -/
private lemma Cl26_all_bi_connected {X P : Finset (Fin 5)} (hmem : (X, P) ∈ Cl26)
    {u v : Fin 5} (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) :
    PGIDHorizon.latProjBiB G9 (P \ X) u v = true := by
  have bi0 : ∀ (u v : Fin 5), (u = 1 ∨ u = 2 ∨ u = 3) → (v = 1 ∨ v = 2 ∨ v = 3) → u ≠ v →
      PGIDHorizon.latProjBiB G9 {0} u v = true := by
    intro u v hu' hv' hne'
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      first | exact absurd rfl hne' | decide
  have bi14_2 : PGIDHorizon.latProjBiB G9 {0, 2} 1 4 = true ∧ PGIDHorizon.latProjBiB G9 {0, 2} 4 1 = true := by decide
  have bi14_3 : PGIDHorizon.latProjBiB G9 {0, 3} 1 4 = true ∧ PGIDHorizon.latProjBiB G9 {0, 3} 4 1 = true := by decide
  have bi24_1 : PGIDHorizon.latProjBiB G9 {0, 1} 2 4 = true ∧ PGIDHorizon.latProjBiB G9 {0, 1} 4 2 = true := by decide
  have bi24_3 : PGIDHorizon.latProjBiB G9 {0, 3} 2 4 = true ∧ PGIDHorizon.latProjBiB G9 {0, 3} 4 2 = true := by decide
  have bi34_1 : PGIDHorizon.latProjBiB G9 {0, 1} 3 4 = true ∧ PGIDHorizon.latProjBiB G9 {0, 1} 4 3 = true := by decide
  have bi34_2 : PGIDHorizon.latProjBiB G9 {0, 2} 3 4 = true ∧ PGIDHorizon.latProjBiB G9 {0, 2} 4 3 = true := by decide
  simp only [Cl26, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hu (Finset.notMem_empty u)
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · have hs : ({0, 1, 2} \ {1, 2} : Finset (Fin 5)) = {0} := by decide
    rw [hs]; exact bi0 u v (by fin_cases u <;> first | exact absurd hu (by decide) | decide)
      (by fin_cases v <;> first | exact absurd hv (by decide) | decide) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · have hs : ({0, 1, 3} \ {1, 3} : Finset (Fin 5)) = {0} := by decide
    rw [hs]; exact bi0 u v (by fin_cases u <;> first | exact absurd hu (by decide) | decide)
      (by fin_cases v <;> first | exact absurd hv (by decide) | decide) hne
  · have hs : ({0, 2, 3} \ {2, 3} : Finset (Fin 5)) = {0} := by decide
    rw [hs]; exact bi0 u v (by fin_cases u <;> first | exact absurd hu (by decide) | decide)
      (by fin_cases v <;> first | exact absurd hv (by decide) | decide) hne
  · have hs : ({0, 1, 2, 3} \ {1, 2, 3} : Finset (Fin 5)) = {0} := by decide
    rw [hs]; exact bi0 u v (by fin_cases u <;> first | exact absurd hu (by decide) | decide)
      (by fin_cases v <;> first | exact absurd hv (by decide) | decide) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  · have hs : ({0, 1, 2, 4} \ {1, 4} : Finset (Fin 5)) = {0, 2} := by decide
    rw [hs]; rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hv']; exact bi14_2.1
    · rw [Finset.mem_singleton.mp hu']; exact bi14_2.2
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hne; exact absurd rfl hne
  · have hs : ({0, 1, 3, 4} \ {1, 4} : Finset (Fin 5)) = {0, 3} := by decide
    rw [hs]; rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hv']; exact bi14_3.1
    · rw [Finset.mem_singleton.mp hu']; exact bi14_3.2
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hne; exact absurd rfl hne
  · have hs : ({0, 1, 2, 4} \ {2, 4} : Finset (Fin 5)) = {0, 1} := by decide
    rw [hs]; rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hv']; exact bi24_1.1
    · rw [Finset.mem_singleton.mp hu']; exact bi24_1.2
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hne; exact absurd rfl hne
  · have hs : ({0, 2, 3, 4} \ {2, 4} : Finset (Fin 5)) = {0, 3} := by decide
    rw [hs]; rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hv']; exact bi24_3.1
    · rw [Finset.mem_singleton.mp hu']; exact bi24_3.2
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hne; exact absurd rfl hne
  · have hs : ({0, 1, 3, 4} \ {3, 4} : Finset (Fin 5)) = {0, 1} := by decide
    rw [hs]; rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hv']; exact bi34_1.1
    · rw [Finset.mem_singleton.mp hu']; exact bi34_1.2
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hne; exact absurd rfl hne
  · have hs : ({0, 2, 3, 4} \ {3, 4} : Finset (Fin 5)) = {0, 2} := by decide
    rw [hs]; rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hv']; exact bi34_2.1
    · rw [Finset.mem_singleton.mp hu']; exact bi34_2.2
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hne; exact absurd rfl hne

/-- `r2` on `G9` preserves `Cl26` (every `(X, P) ∈ Cl26` is a single latent-projected c-component,
so `r2` yields either `(∅, ∅)` or `(X, P)` itself!). -/
private lemma r2_preserves_Cl26 {X P : Finset (Fin 5)} (C : Finset (Fin 5))
    (hXP : X ⊆ P) (hanc : G9.ancIn P X = P) (hmem : (X, P) ∈ Cl26) :
    let K := PGIDHorizon.latProjCCompOfSet G9 (P \ X) X C
    let B := latProjBlock G9 (P \ X) K
    (K ∩ B, G9.ancIn B (K ∩ B)) ∈ Cl26 := by
  intro K B
  have hKB : K ∩ B = K := Finset.inter_eq_left.mpr (PGIDHorizon.subset_latProjBlock G9 (P \ X) K)
  have hancB : G9.ancIn B K = B := PGIDHorizon.ancIn_latProjBlock_eq_self G9 (P \ X) K
  rw [hKB, hancB]
  have hK_sub : K ⊆ X := by
    have hstep : ∀ A, A ⊆ X → PGIDHorizon.latProjCCompStep G9 (P \ X) X A ⊆ X := by
      intro A hA y hy
      simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy
      rcases hy with hyA | ⟨hyX, _⟩
      · exact hA hyA
      · exact hyX
    have hiter : ∀ k, (PGIDHorizon.latProjCCompStep G9 (P \ X) X)^[k] (C ∩ X) ⊆ X := by
      intro k; induction k with
      | zero => exact Finset.inter_subset_right
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    exact hiter (Fintype.card (Fin 5))
  by_cases hK0 : K = ∅
  · have hB0 : B = ∅ := by dsimp only [B]; rw [hK0, PGIDHorizon.latProjBlock_empty]
    rw [hK0, hB0]; simp [Cl26]
  · -- `K` is non-empty and closed under `latProjCCompStep`, hence `K = X`!
    have hstep_fix : PGIDHorizon.latProjCCompStep G9 (P \ X) X K = K := by
      set step := PGIDHorizon.latProjCCompStep G9 (P \ X) X
      have hinc : ∀ A, A ⊆ step A := fun _ => Finset.subset_union_left
      have hcard_bound : ∀ k, (step^[k] (C ∩ X)).card ≤ 5 := fun k => by
        calc (step^[k] (C ∩ X)).card ≤ (Finset.univ : Finset (Fin 5)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = 5 := by decide
      have hstay : ∀ k, step (step^[k] (C ∩ X)) = step^[k] (C ∩ X) →
          ∀ m, step^[k + m] (C ∩ X) = step^[k] (C ∩ X) := by
        intro k hk m; induction m with
        | zero => simp
        | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hk]
      by_contra hne
      have hstrict : ∀ k ≤ 5, step^[k] (C ∩ X) ≠ step^[k + 1] (C ∩ X) := by
        intro k hk heq
        rw [Function.iterate_succ_apply'] at heq
        have h1 : step (step^[k] (C ∩ X)) = step^[k] (C ∩ X) := heq.symm
        have h5 : step^[5] (C ∩ X) = step^[k] (C ∩ X) := by
          have := hstay k h1 (5 - k); rwa [Nat.add_sub_of_le hk] at this
        apply hne
        show step (step^[Fintype.card (Fin 5)] (C ∩ X)) = step^[Fintype.card (Fin 5)] (C ∩ X)
        rw [Fintype.card_fin, h5, h1]
      have hgrow : ∀ k ≤ 6, k ≤ (step^[k] (C ∩ X)).card := by
        intro k hk; induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hsub : step^[k] (C ∩ X) ⊆ step^[k + 1] (C ∩ X) := by
            rw [Function.iterate_succ_apply']; exact hinc _
          have hssub : step^[k] (C ∩ X) ⊂ step^[k + 1] (C ∩ X) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hstrict k (by omega)⟩
          have hlt := Finset.card_lt_card hssub
          have := ih (by omega); omega
      have h6 := hgrow 6 (le_refl 6)
      have h5 := hcard_bound 6
      omega
    obtain ⟨x, hxK⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
    have hKX : K = X := by
      apply Finset.Subset.antisymm hK_sub
      intro y hyX
      by_cases hxy : x = y
      · exact hxy ▸ hxK
      · rw [← hstep_fix]
        simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hyX, x, hxK, Cl26_all_bi_connected hmem (hK_sub hxK) hyX hxy⟩
    have hB_eq : B = P := by
      dsimp only [B]
      rw [hKX, ← PGIDHorizon.latProjBlockB_eq]
      simp only [Cl26, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [hKX, hB_eq]; exact hmem

/-- Shared `VFlipStep` closure lemma for both `r3` and `hg` on `G9`! -/
private lemma vFlip_preserves_Cl26 {X P : Finset (Fin 5)}
    (hreach : Relation.ReflTransGen
      (VFlipStep (fun T => T ⊆ P ∧ (openIdx G9 X P T, G9.ancIn T (openIdx G9 X P T)) ∈ Cl26)) ∅ P) :
    (X ∩ P, G9.ancIn P (X ∩ P)) ∈ Cl26 := by
  let okV : Finset (Fin 5) → Prop := fun T =>
    T ⊆ P ∧ (openIdx G9 X P T, G9.ancIn T (openIdx G9 X P T)) ∈ Cl26
  by_contra hnotCl
  rw [← inCl26Mask_iff, toMask_ancIn9, toMask_inter] at hnotCl
  have hchk := checkAllHG9_true
  unfold checkAllHG9 at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true] at hchk
  have hspec := hchk (toMask P).val (toMask P).isLt (toMask X).val (toMask X).isLt
  have hok_mask : ∀ T, okV T → goodMoveMask9 (toMask X).val (toMask P).val (toMask T).val = true := by
    intro T ⟨hTP, hTCl⟩
    rw [← inCl26Mask_iff, toMask_ancIn9, toMask_openIdx9] at hTCl
    have hTPm : (toMask T).val &&& (toMask P).val = (toMask T).val := by
      rw [← toMask_inter, Finset.inter_eq_left.mpr hTP]
    simp [goodMoveMask9, hTPm, hTCl]
  have hbar : ∀ (u w : Fin 5) (M : Finset (Fin 5)) (mMask : Nat),
      (toMask M).val = mMask →
      hasOverlapBarrier9 (toMask X).val (toMask P).val u.val w.val mMask = true → False := by
    intro u w M mMask hmEq hb
    rw [← hmEq] at hb
    unfold hasOverlapBarrier9 at hb
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hb
    obtain ⟨⟨huP, hwP⟩, hall⟩ := hb
    rw [hasBit_toMask, decide_eq_true_eq] at huP hwP
    refine not_vFlipReach_of_overlap (M := M) huP hwP ?_ ?_ ?_ ?_ hreach
    · intro T hT ⟨huT, hwT⟩
      have ht := hall (toMask T).val (toMask T).isLt
      rcases ht with hf | ⟨⟨⟨h1, _⟩, _⟩, _⟩
      · rw [hok_mask T hT] at hf; cases hf
      · simp [hasBit_toMask, huT, hwT] at h1
    · intro T hT huT m hmM
      have ht := hall (toMask T).val (toMask T).isLt
      rcases ht with hf | ⟨⟨⟨_, h2⟩, _⟩, _⟩
      · rw [hok_mask T hT] at hf; cases hf
      · rcases h2 with hnotu | heq
        · simp [hasBit_toMask, huT] at hnotu
        · have h1 := congrArg (fun n => hasBit n m.val) heq
          rw [← toMask_inter, hasBit_toMask, hasBit_toMask] at h1
          have : decide (m ∈ T ∩ M) = true := by rw [h1, decide_eq_true hmM]
          exact (Finset.mem_inter.mp (of_decide_eq_true this)).1
    · intro T hT hwT
      have ht := hall (toMask T).val (toMask T).isLt
      rcases ht with hf | ⟨⟨_, h3⟩, _⟩
      · rw [hok_mask T hT] at hf; cases hf
      · rcases h3 with hnotw | hne
        · simp [hasBit_toMask, hwT] at hnotw
        · rw [← toMask_inter] at hne
          have hneSet : (T ∩ M).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [hemp] at hne; exact hne rfl
          obtain ⟨m, hm⟩ := hneSet
          exact ⟨m, (Finset.mem_inter.mp hm).2, (Finset.mem_inter.mp hm).1⟩
    · intro T hT m hmM hmT
      have ht := hall (toMask T).val (toMask T).isLt
      rcases ht with hf | ⟨_, h4⟩
      · rw [hok_mask T hT] at hf; cases hf
      · rcases h4 with (h0 | huT) | hwT
        · exfalso; rw [← toMask_inter] at h0
          have h1 := congrArg (fun n => hasBit n m.val) h0
          rw [hasBit_toMask] at h1
          have : decide (m ∈ T ∩ M) = true := decide_eq_true (Finset.mem_inter.mpr ⟨hmT, hmM⟩)
          rw [this] at h1; fin_cases m <;> simp [hasBit] at h1
        · left; simpa [hasBit_toMask] using huT
        · right; simpa [hasBit_toMask] using hwT
  rcases hspec with (((((((hCl | hMiss) | hB1) | hB2) | hB3) | hB4) | hB5) | hB6) | hB7
  · exact hnotCl hCl
  · unfold hasMissingVertex9 at hMiss
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at hMiss
    obtain ⟨v, hvLt, hvP, hno⟩ := hMiss
    let v' : Fin 5 := ⟨v, hvLt⟩
    have hvP' : v' ∈ P := by
      have h1 := hasBit_toMask P v'
      change hasBit (toMask P).val v = decide (v' ∈ P) at h1
      rw [hvP] at h1
      exact of_decide_eq_true h1.symm
    refine not_vFlipReach_of_missing hvP' (fun T hT hvT => ?_) hreach
    rcases hno (toMask T).val (toMask T).isLt with hf | hnotv
    · rw [hok_mask T hT] at hf; cases hf
    · have h1 := hasBit_toMask T v'
      change hasBit (toMask T).val v = decide (v' ∈ T) at h1
      rw [hnotv] at h1
      exact (of_decide_eq_false h1.symm) hvT
  · exact hbar 0 4 {1, 2, 3} 14 (by decide) hB1
  · exact hbar 0 4 {2, 3} 12 (by decide) hB2
  · exact hbar 0 4 {1, 3} 10 (by decide) hB3
  · exact hbar 0 4 {3} 8 (by decide) hB4
  · exact hbar 0 4 {1, 2} 6 (by decide) hB5
  · exact hbar 0 4 {2} 4 (by decide) hB6
  · exact hbar 0 4 {1} 2 (by decide) hB7

/-- Helper properties of `Cl26` on pure `Nat` bitmasks (zero recursion overhead!). -/
private def checkZeroNotMem9 : Bool :=
  (List.range 32).all fun x =>
    (List.range 32).all fun d =>
      !inCl26Mask x d || !hasBit x 0

private lemma checkZeroNotMem9_true : checkZeroNotMem9 = true := by decide

private lemma Cl26_zero_notMem {X D : Finset (Fin 5)} (h : (X, D) ∈ Cl26) : (0 : Fin 5) ∉ X := by
  rw [← inCl26Mask_iff] at h
  have hchk := checkZeroNotMem9_true
  unfold checkZeroNotMem9 at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  have hspec := hchk (toMask X).val (toMask X).isLt (toMask D).val (toMask D).isLt
  rcases hspec with hf | h0
  · rw [h] at hf; cases hf
  · have hb := hasBit_toMask X 0
    change hasBit (toMask X).val 0 = decide ((0 : Fin 5) ∈ X) at hb
    rw [h0] at hb
    exact of_decide_eq_false hb.symm

private def checkMissingSub9 : Bool :=
  (List.range 32).all fun p =>
    (List.range 32).all fun x =>
      (List.range 32).all fun m =>
        let pm := p - (p &&& m)
        !((x &&& p) == x && (m &&& x) == 0 &&
          inCl26Mask x (ancMask9 pm x) && !inCl26Mask x (ancMask9 p x)) ||
        (p == 31 && hasBit x 4)

private lemma checkMissingSub9_true : checkMissingSub9 = true := by decide

private lemma Cl26_missing_sub_only_univ {X P M : Finset (Fin 5)}
    (hX : X ⊆ P) (hMX : Disjoint M X)
    (hSub : (X, G9.ancIn (P \ M) X) ∈ Cl26)
    (hNot : (X, G9.ancIn P X) ∉ Cl26) :
    P = Finset.univ ∧ (4 : Fin 5) ∈ X := by
  have hPM_mask : (toMask (P \ M)).val = (toMask P).val - ((toMask P).val &&& (toMask M).val) := by
    have heq : toMask (P \ M) = ⟨(toMask P).val - ((toMask P).val &&& (toMask M).val),
        by have := (toMask P).isLt; omega⟩ := by
      apply eq_of_hasBit_eq; intro i
      rw [hasBit_toMask, hasBit_sdiff, hasBit_toMask, hasBit_toMask]
      simp [Finset.mem_sdiff]
    exact congrArg Fin.val heq
  rw [← inCl26Mask_iff, toMask_ancIn9, hPM_mask] at hSub
  rw [← inCl26Mask_iff, toMask_ancIn9] at hNot
  have hNotF : inCl26Mask (toMask X).val (ancMask9 (toMask P).val (toMask X).val) = false :=
    Bool.eq_false_iff.mpr hNot
  have hxp : (toMask X).val &&& (toMask P).val = (toMask X).val := by
    rw [← toMask_inter, Finset.inter_eq_left.mpr hX]
  have hmx : (toMask M).val &&& (toMask X).val = 0 := by
    rw [← toMask_inter, Finset.disjoint_iff_inter_eq_empty.mp hMX]; rfl
  have hchk := checkMissingSub9_true
  unfold checkMissingSub9 at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, beq_iff_eq] at hchk
  have hspec := hchk (toMask P).val (toMask P).isLt (toMask X).val (toMask X).isLt
    (toMask M).val (toMask M).isLt
  rcases hspec with hfalse | ⟨hP31, h4X⟩
  · exfalso; rw [hxp, hmx, hSub, hNotF] at hfalse; simp at hfalse
  · constructor
    · have hU31 : (toMask (Finset.univ : Finset (Fin 5))).val = 31 := rfl
      ext v
      have := congrArg (fun n => hasBit n v.val) (hP31.trans hU31.symm)
      simpa [hasBit_toMask] using this
    · have hb := hasBit_toMask X 4
      change hasBit (toMask X).val 4 = decide ((4 : Fin 5) ∈ X) at hb
      rw [h4X] at hb
      exact of_decide_eq_true hb.symm

private lemma mem_interToU_iff {A B : Finset (Fin 5)} {v : Fin 5} :
    v ∈ interToU G9 A B ↔ v ∈ A ∧ ∃ w ∈ B, G9.dir v w := by
  simp [interToU]

/-- **Pure 12-Line Algebraic Proof that `ADMG Gen-MCT` Preserves `Cl26` on `G9`!** -/
private lemma genMCT_preserves_Cl26
    {X_T P_T L M R S : Finset (Fin 5)}
    (hX : X_T ⊆ P_T) (hL : L ⊆ P_T) (hM : M ⊆ P_T) (hR : R ⊆ P_T)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hS : S ⊆ P_T \ (L ∪ M ∪ R)) (hMX : Disjoint M X_T)
    (hnoML : ∀ u ∈ M, ∀ w ∈ L, ¬ G9.dir u w)
    (hnoRM : ∀ u ∈ R, ∀ w ∈ M, ¬ G9.dir u w)
    (hnoMW : ∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G9.dir u w)
    (hnoWM : ∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G9.dir p u)
    (ihY : (((interToU G9 L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G9 M R) ∩ (L ∪ M),
            G9.ancIn (L ∪ M) (((interToU G9 L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G9 M R) ∩ (L ∪ M))) ∈ Cl26)
    (ihK : ((X_T ∪ interToU G9 L M ∪ S) ∩ (P_T \ M),
            G9.ancIn (P_T \ M) ((X_T ∪ interToU G9 L M ∪ S) ∩ (P_T \ M))) ∈ Cl26) :
    (X_T ∩ P_T, G9.ancIn P_T (X_T ∩ P_T)) ∈ Cl26 := by
  rw [Finset.inter_eq_left.mpr hX]
  by_contra hnotCl
  have hK_sub : X_T ∪ interToU G9 L M ∪ S ⊆ P_T \ M := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hvS
    · rcases Finset.mem_union.mp hv1 with hvX | hvL
      · exact Finset.mem_sdiff.mpr ⟨hX hvX, Finset.disjoint_right.mp hMX hvX⟩
      · have hvL' : v ∈ L := (mem_interToU_iff.mp hvL).1
        exact Finset.mem_sdiff.mpr ⟨hL hvL', Finset.disjoint_left.mp hLM hvL'⟩
    · have hvW := hS hvS
      obtain ⟨hvP, hvNot⟩ := Finset.mem_sdiff.mp hvW
      refine Finset.mem_sdiff.mpr ⟨hvP, fun hvM => hvNot ?_⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hvM)
  have hY_sub : (interToU G9 L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G9 M R ⊆ L ∪ M := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hvM
    · rcases Finset.mem_union.mp hv1 with hvL | hvLX
      · exact Finset.mem_union_left _ (mem_interToU_iff.mp hvL).1
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hvLX).1
    · exact Finset.mem_union_right _ (mem_interToU_iff.mp hvM).1
  rw [Finset.inter_eq_left.mpr hK_sub] at ihK
  rw [Finset.inter_eq_left.mpr hY_sub] at ihY
  have h0notK : (0 : Fin 5) ∉ X_T ∪ interToU G9 L M ∪ S := Cl26_zero_notMem ihK
  have h0notY : (0 : Fin 5) ∉ (interToU G9 L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G9 M R :=
    Cl26_zero_notMem ihY
  have hXT_sub_K : X_T ⊆ X_T ∪ interToU G9 L M ∪ S :=
    fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hXT_sub_PM : (X_T, G9.ancIn (P_T \ M) X_T) ∈ Cl26 :=
    r1_preserves_Cl26 hK_sub hXT_sub_K ihK
  obtain ⟨hPT, h4X⟩ := Cl26_missing_sub_only_univ hX hMX hXT_sub_PM hnotCl
  have h4notM : (4 : Fin 5) ∉ M := Finset.disjoint_right.mp hMX h4X
  have hMne : M.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    rw [hemp, Finset.sdiff_empty] at hXT_sub_PM
    exact hnotCl hXT_sub_PM
  by_cases h0M : (0 : Fin 5) ∈ M
  · -- Case 1: `0 ∈ M`. Every child `v ∈ {1, 2, 3}` of `0` must lie in `M`!
    have hchildM : ∀ v : Fin 5, G9.dir 0 v → v ∈ M := by
      intro v h0v
      by_contra hvNotM
      by_cases hvL : v ∈ L
      · exact hnoML 0 h0M v hvL h0v
      · by_cases hvR : v ∈ R
        · apply h0notY
          exact Finset.mem_union_right _ (mem_interToU_iff.mpr ⟨h0M, v, hvR, h0v⟩)
        · have hvW : v ∈ P_T \ (L ∪ M ∪ R) := by
            rw [hPT]
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
            simp [hvL, hvNotM, hvR]
          exact hnoMW 0 h0M v hvW h0v
    have hM_eq : M = {0, 1, 2, 3} := by
      ext v; constructor
      · intro hvM; fin_cases v
        · decide
        · decide
        · decide
        · decide
        · exact absurd hvM h4notM
      · intro hv; fin_cases v
        · exact h0M
        · exact hchildM 1 (by decide)
        · exact hchildM 2 (by decide)
        · exact hchildM 3 (by decide)
        · exact absurd hv (by decide)
    have hPM_eq : P_T \ M = {4} := by rw [hPT, hM_eq]; decide
    have hXT_eq : X_T = {4} := by
      ext v; constructor
      · intro hv
        have hvPM : v ∈ P_T \ M := Finset.mem_sdiff.mpr ⟨hX hv, Finset.disjoint_right.mp hMX hv⟩
        rwa [hPM_eq] at hvPM
      · intro hv; rw [Finset.mem_singleton.mp hv]; exact h4X
    rw [hPM_eq, hXT_eq] at hXT_sub_PM
    rw [← inCl26Mask_iff, toMask_ancIn9] at hXT_sub_PM
    revert hXT_sub_PM; decide
  · -- Case 2: `0 ∉ M`. Some `m ∈ {1, 2, 3}` lies in `M`, forcing `0 ∈ L` or `0 ∈ S`!
    obtain ⟨m, hmM⟩ := hMne
    have h0m : G9.dir 0 m := by
      fin_cases m
      · exact absurd hmM h0M
      · decide
      · decide
      · decide
      · exact absurd hmM h4notM
    by_cases h0L : (0 : Fin 5) ∈ L
    · apply h0notK
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_interToU_iff.mpr ⟨h0L, m, hmM, h0m⟩))
    · by_cases h0R : (0 : Fin 5) ∈ R
      · exact hnoRM 0 h0R m hmM h0m
      · by_cases h0S : (0 : Fin 5) ∈ S
        · exact h0notK (Finset.mem_union_right _ h0S)
        · have h0WS : (0 : Fin 5) ∈ (P_T \ (L ∪ M ∪ R)) \ S := by
            rw [hPT]
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, ?_⟩, h0S⟩
            simp [h0L, h0M, h0R]
          exact hnoWM 0 h0WS m hmM h0m

set_option maxHeartbeats 400000 in
/-- **Core Invariance Theorem (`tcPlusDerivable_G9_S5_9_mem_Cl26`):**
EVERY atom `(X, P)` derivable in `TCPlusDerivable G9 S5_9 X P` has `(X ∩ P, G9.ancIn P (X ∩ P)) ∈ Cl26`! -/
theorem tcPlusDerivable_G9_S5_9_mem_Cl26 {X P : Finset (Fin 5)}
    (hd : TCPlusDerivable G9 S5_9 X P) :
    (X ∩ P, G9.ancIn P (X ∩ P)) ∈ Cl26 := by
  induction hd with
  | @input p hp _ =>
    simp only [S5_9, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      (rw [← inCl26Mask_iff, toMask_ancIn9, toMask_inter]; decide)
  | empty P =>
    rw [Finset.empty_inter, ← inCl26Mask_iff, toMask_ancIn9]
    have h0 : (toMask (∅ : Finset (Fin 5))).val = 0 := rfl
    rw [h0]
    have hanc0 : ∀ p : Fin 32, inCl26Mask 0 (ancMask9 p.val 0) = true := by decide
    exact hanc0 (toMask P)
  | canon_down hXP _ ih =>
    rw [Finset.inter_eq_left.mpr hXP] at ih
    rw [Finset.inter_eq_left.mpr (G9.subset_ancIn hXP), PGIDHorizon.ancIn_ancIn]
    exact ih
  | canon_up hXP _ ih =>
    rw [Finset.inter_eq_left.mpr (G9.subset_ancIn hXP), PGIDHorizon.ancIn_ancIn] at ih
    rw [Finset.inter_eq_left.mpr hXP]
    exact ih
  | @r1 X P X' hXP hX'X _ ih =>
    rw [Finset.inter_eq_left.mpr hXP] at ih
    rw [Finset.inter_eq_left.mpr (hX'X.trans hXP)]
    exact r1_preserves_Cl26 hXP hX'X ih
  | @r2 X P C hXP hanc _ ih =>
    rw [Finset.inter_eq_left.mpr hXP, hanc] at ih
    exact r2_preserves_Cl26 C hXP hanc ih
  | @r4 X S₁ S₂ hdisj _ h12 h21 _ _ ihP _ =>
    have hsub2 : openIdx G9 X (S₁ ∪ S₂) S₂ ⊆ S₂ := Finset.inter_subset_left
    rw [Finset.inter_eq_left.mpr hsub2, ← inCl26Mask_iff, toMask_ancIn9, toMask_openIdx9]
    rw [← inCl26Mask_iff, toMask_ancIn9, toMask_inter] at ihP
    have hU : (toMask (S₁ ∪ S₂)).val = (toMask S₁).val ||| (toMask S₂).val := toMask_union S₁ S₂
    have hD0 : (toMask S₁).val &&& (toMask S₂).val = 0 := by
      rw [← toMask_inter, Finset.disjoint_iff_inter_eq_empty.mp hdisj]; rfl
    rw [hU] at ihP ⊢
    have hchk := checkAllR4_9_true
    unfold checkAllR4_9 at hchk
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    have hspec := hchk (toMask S₁).val (toMask S₁).isLt (toMask S₂).val (toMask S₂).isLt
      (toMask X).val (toMask X).isLt
    rcases hspec with hfalse | hok
    · exfalso
      have hpure : ∀ (u v : Fin 5), G9.dir u v →
          (!(hasBit (toMask S₁).val u.val && hasBit (toMask S₂).val v.val && !hasBit (toMask X).val u.val)) = true ∧
          (!(hasBit (toMask S₂).val u.val && hasBit (toMask S₁).val v.val && !hasBit (toMask X).val u.val)) = true := by
        intro u v huv
        rw [hasBit_toMask S₁ u, hasBit_toMask S₂ v, hasBit_toMask X u, hasBit_toMask S₂ u, hasBit_toMask S₁ v]
        constructor
        · by_cases hu : u ∈ S₁
          · by_cases hv : v ∈ S₂
            · simp [hu, hv, h21 v hv u hu huv]
            · simp [hu, hv]
          · simp [hu]
        · by_cases hu : u ∈ S₂
          · by_cases hv : v ∈ S₁
            · simp [hu, hv, h12 v hv u hu huv]
            · simp [hu, hv]
          · simp [hu]
      have h01 : (!(hasBit (toMask S₁).val 0 && hasBit (toMask S₂).val 1 && !hasBit (toMask X).val 0)) = true ∧
          (!(hasBit (toMask S₂).val 0 && hasBit (toMask S₁).val 1 && !hasBit (toMask X).val 0)) = true :=
        hpure 0 1 (by decide)
      have h02 : (!(hasBit (toMask S₁).val 0 && hasBit (toMask S₂).val 2 && !hasBit (toMask X).val 0)) = true ∧
          (!(hasBit (toMask S₂).val 0 && hasBit (toMask S₁).val 2 && !hasBit (toMask X).val 0)) = true :=
        hpure 0 2 (by decide)
      have h03 : (!(hasBit (toMask S₁).val 0 && hasBit (toMask S₂).val 3 && !hasBit (toMask X).val 0)) = true ∧
          (!(hasBit (toMask S₂).val 0 && hasBit (toMask S₁).val 3 && !hasBit (toMask X).val 0)) = true :=
        hpure 0 3 (by decide)
      have h14 : (!(hasBit (toMask S₁).val 1 && hasBit (toMask S₂).val 4 && !hasBit (toMask X).val 1)) = true ∧
          (!(hasBit (toMask S₂).val 1 && hasBit (toMask S₁).val 4 && !hasBit (toMask X).val 1)) = true :=
        hpure 1 4 (by decide)
      have h24 : (!(hasBit (toMask S₁).val 2 && hasBit (toMask S₂).val 4 && !hasBit (toMask X).val 2)) = true ∧
          (!(hasBit (toMask S₂).val 2 && hasBit (toMask S₁).val 4 && !hasBit (toMask X).val 2)) = true :=
        hpure 2 4 (by decide)
      have h34 : (!(hasBit (toMask S₁).val 3 && hasBit (toMask S₂).val 4 && !hasBit (toMask X).val 3)) = true ∧
          (!(hasBit (toMask S₂).val 3 && hasBit (toMask S₁).val 4 && !hasBit (toMask X).val 3)) = true :=
        hpure 3 4 (by decide)
      rw [hD0, ihP, h01.1, h01.2, h02.1, h02.2, h03.1, h03.2,
          h14.1, h14.2, h24.1, h24.2, h34.1, h34.2] at hfalse
      simp at hfalse
    · exact hok
  | @r3 A Mid L X hAM hAL hML _ _ _ _ _ _ ih1 ih2 ih3 =>
    set P := A ∪ Mid ∪ L
    let okV : Finset (Fin 5) → Prop := fun T =>
      T ⊆ P ∧ (openIdx G9 X P T, G9.ancIn T (openIdx G9 X P T)) ∈ Cl26
    have hsub1 : openIdx G9 X P (A ∪ Mid) ⊆ A ∪ Mid := Finset.inter_subset_left
    have hsub2 : openIdx G9 X P (Mid ∪ L) ⊆ Mid ∪ L := Finset.inter_subset_left
    have hsub3 : openIdx G9 X P Mid ⊆ Mid := Finset.inter_subset_left
    rw [Finset.inter_eq_left.mpr hsub1] at ih1
    rw [Finset.inter_eq_left.mpr hsub2] at ih2
    rw [Finset.inter_eq_left.mpr hsub3] at ih3
    have hstep1 : VFlipStep okV ∅ (A ∪ Mid) :=
      ⟨A ∪ Mid, ⟨Finset.subset_union_left, ih1⟩,
        Or.inl ⟨Finset.disjoint_empty_left _, (Finset.empty_union _).symm⟩⟩
    have hstep2 : VFlipStep okV (A ∪ Mid) A := by
      refine ⟨Mid, ⟨fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv), ih3⟩,
        Or.inr ⟨Finset.subset_union_right, ?_⟩⟩
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hvA; exact ⟨Or.inl hvA, Finset.disjoint_left.mp hAM hvA⟩
      · rintro ⟨hvA | hvM, hnotM⟩; exact hvA; exact absurd hvM hnotM
    have hstep3 : VFlipStep okV A P :=
      ⟨Mid ∪ L, ⟨fun v hv => by rcases Finset.mem_union.mp hv with h | h; exact Finset.mem_union_left _ (Finset.mem_union_right _ h); exact Finset.mem_union_right _ h, ih2⟩,
        Or.inl ⟨Finset.disjoint_union_right.mpr ⟨hAM, hAL⟩, by simp [P, Finset.union_assoc]⟩⟩
    exact vFlip_preserves_Cl26
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hstep1) hstep2) hstep3)
  | @hg ι _ _ S X 𝒥 hP _ hpath ih =>
    set P := Finset.univ.biUnion S
    have hreach : Relation.ReflTransGen
        (VFlipStep (fun T => T ⊆ P ∧ (openIdx G9 X P T, G9.ancIn T (openIdx G9 X P T)) ∈ Cl26)) ∅ P := by
      have h0 := flipPath_to_vFlipPath hP.disj
        (okV := fun T => T ⊆ P ∧ (openIdx G9 X P T, G9.ancIn T (openIdx G9 X P T)) ∈ Cl26)
        (fun J hJ => by
          have hsub : openIdx G9 X P (J.biUnion S) ⊆ J.biUnion S := Finset.inter_subset_left
          have hJ' := ih J hJ
          rw [Finset.inter_eq_left.mpr hsub] at hJ'
          exact ⟨Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J), hJ'⟩)
        hpath
      simpa [P] using h0
    exact vFlip_preserves_Cl26 hreach
  | @genMCT X_T P_T L M R S hX hL hM hR hLM hLR hMR _ _ _ _ _ _
      hS hMX _ _ hnoML hnoRM hnoMW hnoWM _ _ _ _ _ _ ihY _ _ ihK =>
    exact genMCT_preserves_Cl26 hX hL hM hR hLM hLR hMR hS hMX hnoML hnoRM hnoMW hnoWM ihY ihK

/-- `P(E) = Q({4}, ∅)` is NOT derivable from `S5_9` in `TCPlus := TC + ADMG Gen-MCT`! -/
theorem g9_target_not_TCPlusDerivable : ¬ TCPlusDerivable G9 S5_9 {4} Finset.univ := by
  intro hd
  have hmem := tcPlusDerivable_G9_S5_9_mem_Cl26 hd
  rw [← inCl26Mask_iff, toMask_ancIn9, toMask_inter] at hmem
  revert hmem; decide

theorem g9_target_not_TCPlusIdentifies : ¬ TCPlusIdentifies G9 S5_9 {4} ∅ := by
  unfold TCPlusIdentifies
  have h : (Finset.univ \ (∅ : Finset (Fin 5))) = Finset.univ := by decide
  rw [h]; exact g9_target_not_TCPlusDerivable

/-- **HEADLINE DISPROOF (`tcPlus_incomplete_general`):**
Even the extended calculus `TCPlus := TC + ADMG Gen-MCT` is **STRICTLY INCOMPLETE** for general
partial-scope causal identifiability over all finite domains — already at `n = 5` on the purely
Markovian 3-parallel-bridge diamond `G9` with 5 premises (`S5_9`), which IS all-models identifiable
via the new 5-premise 3-Tensor Trace Rule (`T3MCT`)! -/
theorem tcPlus_incomplete_general :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SemiMarkovianGraph V Empty)
      (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
      (∀ p ∈ 𝒟, Disjoint p.1 p.2) ∧ Disjoint X Y ∧
      PGIdentifiable G 𝒟 X Y ∧ ¬ TCPlusIdentifies G 𝒟 X Y :=
  ⟨Fin 5, inferInstance, inferInstance, G9, S5_9, {4}, ∅,
    S5_9_disjoint, Finset.disjoint_empty_right _,
    g9_target_PGIdentifiable, g9_target_not_TCPlusIdentifies⟩

end DisproofTCPlus

end TCT3MCT
end Causality
