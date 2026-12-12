import Causality.TCCyclic5Separation
import Causality.TCDiamondFrontier

/-!
# Grand Unified Tensor-Network Generalized-Inverse & Nilpotent-Trace Calculus (`TCTNGenInv`)

Unifies ALL 7 levels of all-finite-domain partial-scope causal identifiability discovered across
the project (`TC`, `TCPlus`, `TCPlus2`, `TCUnified`, `TCMultiSplit`, `TCLevel6`, `LFS`,
`W`-Split `MCT`, and Level-7 `NilpotentQuotientTrace`) — PLUS **100% of ALL `L`-cycle rules
for every `L ≥ 2`** (all single-walk `QuiverTraceID` rules!) — into ONE compact algebraic calculus
`TNGenInv` built from **3 zero-positivity, zero-rank algebraic primitives** plus classical `TC`:

## Part 1: Pure Matrix-Algebra `TNGenInv` Primitives
1. **Generalized-Inverse Projector & 3-Line Linear Factorization (`genInv_left_proj`,
   `genInv_right_proj`, `genInv_linearFactor`, `genInv_rightLinearFactor`):**
   Using `exists_generalized_inverse` (`A * G * A = A`), ANY contraction identity `A * B = A' * B'`
   admits the explicit linear factorization `M := G * A'` satisfying `A * (M * B') = A' * B'` in 3 lines!
2. **Generalized-Inverse Overlap Gluing (`genInv_split_mul`, `genInv_overlap_glue`):**
   If `W = W'`, `U * W = U' * W'`, and `W * V = W' * V'`, then `U * W * V = U' * W' * V'` via
   `G` with `W * G * W = W`.
3. **Master Invariant-Subspace Nilpotent-Quotient Spectral Trace Theorem
   (`tngeninv_invariant_subspace_trace`, `tngeninv_invariant_subspace_trace_id`):**
   For ANY square matrix `C : Matrix m m ℝ`, ANY `X : Matrix m n ℝ` (including horizontal block
   concatenations for multi-generator quivers!), and ANY generalized inverse `G` of `X`:
   if `∃ H, C * X = X * H` (`range(X)` is `C`-invariant) and `∃ r ≥ 1, ∃ Y, C ^ r = X * Y`
   (quotient nilpotency), then **`∀ d ≥ 1, (C ^ d).trace = (C ^ d * X * G).trace`**!
   Instant corollaries (3–8 lines each):
   - `tngeninv_mct_trace_eq` (Level 2 `MCT`, `k = 0`),
   - `tngeninv_wSplit_mct_trace_eq` (Level 6 `W`-Split `MCT` / `S4` on `L = 6`),
   - `tngeninv_nilpotent_trace_id` (Level 7 infinite-`k` nilpotent-quotient trace),
   - **`tngeninv_cyclic5_via_nilpotent`** (proving Level 6 `CyclicLRProj` / `G6_Cycle5` is itself
     a direct 5-line instance of `Concat + NilpotentQuotientTrace` at `k = 1`!).

## Part 2: General Quiver 3-Rule Monomial `TNGenInv` Calculus (`QuiverTNGenInvDerivable`)
For ANY edge alphabet `E` and ANY finite matrix ring `E → Matrix Tot Tot ℝ` (covering ALL finite
quivers `Q`, ALL `L`-cycles, figure-8, and multi-cycle quivers with ZERO dependent-type casts):
- `MonomialKnown 𝒲`: closed under premise, concatenation (`u ++ v`), and generalized-inverse
  overlap gluing (`u ++ ov`, `ov`, `ov ++ v` ⇒ `u ++ ov ++ v`).
- `QuiverTNGenInvDerivable 𝒲 c`: cyclic rotation `a ++ b` of `c` with `(a ++ b)^k ++ a` and
  `(a ++ b)^{k+1} ++ a` both `MonomialKnown`.
- **`QuiverTNGenInvDerivable.sound`**: unconditionally sound over ALL finite dimensions!

## Part 3: Unified Multi-Split + Linear-Factorization Swap-and-Projection (`tensorMultiSplitLFS_eq`,
`admgMultiSplitLFS_PGIdentifiable`)
Simultaneously generalizes Level 4 (`SwapProj`, `SplitSwapProj`), Level 5 (`MultiSplitSwapProj`),
and Level 6 (`LFS` / `TensorFactorSwapProj`) into ONE unified tensor-network rule on arbitrary
semi-Markovian ADMGs!

## Part 4: Arbitrary-`L` Semi-Markovian ADMG Cyclic `TNGenInv` Rule (`admgCyclicTNGenInv_PGIdentifiable`)
Lifts `QuiverTNGenInvDerivable` to ANY `L`-block cyclic decomposition (`L ≥ 2`) on ANY finite
semi-Markovian ADMG `G` (arbitrary internal bidirected edges per block!).

## Part 5: Grand Unified Calculus `TNGenInvDerivable` & Full Subsumption of Levels 1–7
- `TNGenInvDerivable` = `TC` (`r1..r4, hg`) + **`tnMultiSplitLFS`** + **`tnCyclicTNGenInv`**!
- `TNGenInvDerivable.sound` & `TNGenInvIdentifies.sound`
- Complete subsumption chain:
  - `TCDerivable.toTNGenInv` (Level 1)
  - `TCPlusDerivable.toTNGenInv` (Level 2)
  - `TCPlus2Derivable.toTNGenInv` (Level 3)
  - `TCUnifiedDerivable.toTNGenInv` (Level 4)
  - `TCMultiSplitDerivable.toTNGenInv` (Level 5)
  - `TCLevel6Derivable.toTNGenInv` (Level 6 `CyclicLRProj` via `tnCyclicTNGenInv` at `k = 1`!)
  - `diamond_TNGenInv_of_LFS` (Level 6 `LFS` on `diamondGraph k` via `tnMultiSplitLFS`!)
  - `admgCyclic6Nilp_TNGenInv` (Level 7 `NilpotentQuotientTrace` on arbitrary 6-block ADMGs!)
  - `admgWSplitMCT_TNGenInv` (`W`-Split `MCT` on arbitrary 6-block ADMGs!)
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCTNGenInv

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCMCTIncompleteness TCGenMCT TCPlus TCT3MCT TCSwapProj TCFactorSwapProj
open TCMultiSplitSwap TCCyclicLRProj TCCyclic5Separation TCFourierObstruction TCDiamondFrontier
open TCGroupGaugeObstruction

set_option linter.unusedSectionVars false

/-! ### Part 1: Pure Matrix-Algebra `TNGenInv` Primitives -/

section MatrixPrimitives

variable {m n p q : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- **Left-Projector Insertion (`genInv_left_proj`):**
If `A * G * A = A` and `A * B = A' * B'`, then `(A * G) * (A' * B') = A' * B'`. -/
theorem genInv_left_proj (A A' : Matrix m n ℝ) (B B' : Matrix n p ℝ) (G : Matrix n m ℝ)
    (hG : A * G * A = A) (hEq : A * B = A' * B') :
    (A * G) * (A' * B') = A' * B' := by
  calc (A * G) * (A' * B') = (A * G) * (A * B) := by rw [← hEq]
    _ = (A * G * A) * B := by simp only [Matrix.mul_assoc]
    _ = A * B := by rw [hG]
    _ = A' * B' := hEq

/-- **Right-Projector Insertion (`genInv_right_proj`):**
If `A * G * A = A` and `C * A = C' * A'`, then `(C' * A') * (G * A) = C' * A'`. -/
theorem genInv_right_proj (C C' : Matrix p m ℝ) (A A' : Matrix m n ℝ) (G : Matrix n m ℝ)
    (hG : A * G * A = A) (hEq : C * A = C' * A') :
    (C' * A') * (G * A) = C' * A' := by
  calc (C' * A') * (G * A) = (C * A) * (G * A) := by rw [← hEq]
    _ = C * (A * G * A) := by simp only [Matrix.mul_assoc]
    _ = C * A := by rw [hG]
    _ = C' * A' := hEq

/-- **3-Line Generalized-Inverse Linear Factorization (`genInv_linearFactor`):**
Directly subsumes `TCDiamondFrontier.linearFactor_exists` via `M := G * A'`! -/
theorem genInv_linearFactor (A A' : Matrix m n ℝ) (B B' : Matrix n p ℝ)
    (hEq : A * B = A' * B') :
    ∃ M : Matrix n n ℝ, A * (M * B') = A' * B' := by
  obtain ⟨G, hG⟩ := exists_generalized_inverse A
  refine ⟨G * A', ?_⟩
  calc A * ((G * A') * B') = (A * G) * (A' * B') := by simp only [Matrix.mul_assoc]
    _ = A' * B' := genInv_left_proj A A' B B' G hG hEq

/-- **Dual Right Linear Factorization (`genInv_rightLinearFactor`):** -/
theorem genInv_rightLinearFactor (C C' : Matrix p m ℝ) (A A' : Matrix m n ℝ)
    (hEq : C * A = C' * A') :
    ∃ M : Matrix m m ℝ, (C' * M) * A = C' * A' := by
  obtain ⟨G, hG⟩ := exists_generalized_inverse A
  refine ⟨A' * G, ?_⟩
  calc (C' * (A' * G)) * A = (C' * A') * (G * A) := by simp only [Matrix.mul_assoc]
    _ = C' * A' := genInv_right_proj C C' A A' G hG hEq

/-- **Generalized-Inverse Known-Factor Split (`genInv_split_mul`):**
For any `W * G * W = W`, `(U * W) * G * (W * V) = U * W * V`. -/
theorem genInv_split_mul (U : Matrix m n ℝ) (W : Matrix n p ℝ) (V : Matrix p q ℝ)
    (G : Matrix p n ℝ) (hG : W * G * W = W) :
    (U * W) * G * (W * V) = U * W * V := by
  calc (U * W) * G * (W * V) = U * (W * G * W) * V := by simp only [Matrix.mul_assoc]
    _ = U * W * V := by rw [hG]

/-- **Two-Model Overlap Gluing (`genInv_overlap_glue`):**
If `W = W'`, `U * W = U' * W'`, and `W * V = W' * V'`, then `U * W * V = U' * W' * V'`! -/
theorem genInv_overlap_glue (U U' : Matrix m n ℝ) (W W' : Matrix n p ℝ) (V V' : Matrix p q ℝ)
    (hW : W = W') (hUW : U * W = U' * W') (hWV : W * V = W' * V') :
    U * W * V = U' * W' * V' := by
  obtain ⟨G, hG⟩ := exists_generalized_inverse W
  have hG' : W' * G * W' = W' := hW ▸ hG
  rw [← genInv_split_mul U W V G hG, ← genInv_split_mul U' W' V' G hG', hUW, hWV]

/-- **HEADLINE THEOREM 1 — Master Invariant-Subspace Nilpotent-Quotient Spectral Trace Theorem
(`tngeninv_invariant_subspace_trace`):**
For ANY finite real square matrix `C : Matrix m m ℝ`, ANY subspace generator `X : Matrix m n ℝ`
(including block concatenations `[X_1 | ⋯ | X_s]`), and ANY generalized inverse `G` of `X`:
if `range(X)` is `C`-invariant (`∃ H, C * X = X * H`) and `range(C ^ r) ⊆ range(X)` for some `r ≥ 1`
(`∃ Y, C ^ r = X * Y`), then for **EVERY** power `d ≥ 1`:
`(C ^ d).trace = (C ^ d * X * G).trace`! -/
theorem tngeninv_invariant_subspace_trace
    (C : Matrix m m ℝ) (X : Matrix m n ℝ) (G : Matrix n m ℝ)
    (hG : X * G * X = X)
    (hInv : ∃ H : Matrix n n ℝ, C * X = X * H)
    (hNilp : ∃ (r : ℕ) (Y : Matrix n m ℝ), 1 ≤ r ∧ C ^ r = X * Y) :
    ∀ d : ℕ, 1 ≤ d → (C ^ d).trace = (C ^ d * X * G).trace := by
  obtain ⟨H, hH⟩ := hInv
  obtain ⟨r, Y, hr, hCr⟩ := hNilp
  set P : Matrix m m ℝ := X * G
  set Q : Matrix m m ℝ := 1 - P
  have hP2 : P * P = P := by
    calc P * P = (X * G * X) * G := by simp only [P, Matrix.mul_assoc]
      _ = X * G := by rw [hG]
  have hQ2 : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]; abel
  have hQX : Q * X = 0 := by
    simp only [Q, P, Matrix.sub_mul, Matrix.one_mul, hG, sub_self]
  have hQCP : Q * C * P = 0 := by
    calc Q * C * P = Q * (C * X) * G := by simp only [P, Matrix.mul_assoc]
      _ = Q * (X * H) * G := by rw [hH]
      _ = (Q * X) * (H * G) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQX, Matrix.zero_mul]
  have hQCQ_pow : ∀ t : ℕ, 1 ≤ t → (Q * C * Q) ^ t = Q * C ^ t * Q := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => simp
      | succ t' =>
        have ih' := ih (Nat.succ_pos t')
        rw [pow_succ', ih']
        calc (Q * C * Q) * (Q * C ^ (t' + 1) * Q)
            = Q * C * (Q * Q) * C ^ (t' + 1) * Q := by simp only [Matrix.mul_assoc]
          _ = Q * C * Q * C ^ (t' + 1) * Q := by rw [hQ2]
          _ = Q * C * (1 - P) * C ^ (t' + 1) * Q := rfl
          _ = Q * C * C ^ (t' + 1) * Q - (Q * C * P) * C ^ (t' + 1) * Q := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = Q * (C * C ^ (t' + 1)) * Q := by
              rw [hQCP, Matrix.zero_mul, Matrix.zero_mul, sub_zero]; simp only [Matrix.mul_assoc]
          _ = Q * C ^ (t' + 2) * Q := by rw [← pow_succ']
  intro d hd
  have hQCQ_dr : (Q * C ^ d * Q) ^ r = 0 := by
    rw [← hQCQ_pow d hd, ← pow_mul, hQCQ_pow (d * r) (Nat.mul_pos hd hr)]
    have hsplit : d * r = r + (d * r - r) := by
      have hle : r ≤ d * r := Nat.le_mul_of_pos_left r hd
      omega
    rw [hsplit, pow_add, hCr]
    calc Q * (X * Y * C ^ (d * r - r)) * Q
        = (Q * X) * (Y * C ^ (d * r - r) * Q) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQX, Matrix.zero_mul]
  have htrQ : (C ^ d * Q).trace = 0 := by
    calc (C ^ d * Q).trace = (C ^ d * (Q * Q)).trace := by rw [hQ2]
      _ = ((C ^ d * Q) * Q).trace := by rw [← Matrix.mul_assoc]
      _ = (Q * (C ^ d * Q)).trace := Matrix.trace_mul_comm _ _
      _ = (Q * C ^ d * Q).trace := by rw [← Matrix.mul_assoc]
      _ = 0 := matrix_trace_eq_zero_of_pow_eq_zero hQCQ_dr
  have hPQ : P + Q = 1 := by simp [Q]
  calc (C ^ d).trace = (C ^ d * 1).trace := by rw [Matrix.mul_one]
    _ = (C ^ d * (P + Q)).trace := by rw [hPQ]
    _ = (C ^ d * P + C ^ d * Q).trace := by rw [Matrix.mul_add]
    _ = (C ^ d * P).trace + (C ^ d * Q).trace := Matrix.trace_add _ _
    _ = (C ^ d * P).trace := by rw [htrQ, add_zero]
    _ = (C ^ d * X * G).trace := by simp only [P, Matrix.mul_assoc]

/-- **Two-Model Master Spectral Trace Identifiability (`tngeninv_invariant_subspace_trace_id`):** -/
theorem tngeninv_invariant_subspace_trace_id
    (C C' : Matrix m m ℝ) (X X' : Matrix m n ℝ)
    (hX : X = X') (hCX : C * X = C' * X')
    (hInv : ∃ H : Matrix n n ℝ, C * X = X * H)
    (hInv' : ∃ H' : Matrix n n ℝ, C' * X' = X' * H')
    (hNilp : ∃ (r : ℕ) (Y : Matrix n m ℝ), 1 ≤ r ∧ C ^ r = X * Y)
    (hNilp' : ∃ (r' : ℕ) (Y' : Matrix n m ℝ), 1 ≤ r' ∧ C' ^ r' = X' * Y') :
    C.trace = C'.trace := by
  obtain ⟨G, hG⟩ := exists_generalized_inverse X
  have hG' : X' * G * X' = X' := hX ▸ hG
  have h1 := tngeninv_invariant_subspace_trace C X G hG hInv hNilp 1 le_rfl
  have h2 := tngeninv_invariant_subspace_trace C' X' G hG' hInv' hNilp' 1 le_rfl
  simp only [pow_one] at h1 h2
  rw [h1, h2, hCX]

/-- **Unified Corollary 1 (`tngeninv_nilpotent_trace_id`):**
Recovers Level-7 `nilpotent_quotient_trace_id` for ALL `k : ℕ` in 5 lines from the Master Theorem! -/
theorem tngeninv_nilpotent_trace_id
    (A A' : Matrix m n ℝ) (B B' : Matrix n m ℝ) (k : ℕ)
    (hk : (A * B) ^ k * A = (A' * B') ^ k * A')
    (hk1 : (A * B) ^ (k + 1) * A = (A' * B') ^ (k + 1) * A') :
    (A * B).trace = (A' * B').trace := by
  refine tngeninv_invariant_subspace_trace_id (A * B) (A' * B')
    ((A * B) ^ k * A) ((A' * B') ^ k * A') hk ?_ ?_ ?_ ?_ ?_
  · calc (A * B) * ((A * B) ^ k * A) = (A * B) ^ (k + 1) * A := by rw [← Matrix.mul_assoc, ← pow_succ']
      _ = (A' * B') ^ (k + 1) * A' := hk1
      _ = (A' * B') * ((A' * B') ^ k * A') := by rw [← Matrix.mul_assoc, ← pow_succ']
  · exact ⟨B * A, by rw [← Matrix.mul_assoc, ← pow_succ', pow_succ]; simp only [Matrix.mul_assoc]⟩
  · exact ⟨B' * A', by rw [← Matrix.mul_assoc, ← pow_succ', pow_succ]; simp only [Matrix.mul_assoc]⟩
  · exact ⟨k + 1, B, Nat.succ_pos k, by rw [pow_succ, Matrix.mul_assoc]⟩
  · exact ⟨k + 1, B', Nat.succ_pos k, by rw [pow_succ, Matrix.mul_assoc]⟩

/-- **Unified Corollary 2 (`tngeninv_mct_trace_eq`):** Level-2 `MCT` is `k = 0`! -/
theorem tngeninv_mct_trace_eq
    (A A' : Matrix m n ℝ) (B B' : Matrix n m ℝ)
    (hA : A = A') (hABA : A * B * A = A' * B' * A') :
    (A * B).trace = (A' * B').trace := by
  refine tngeninv_nilpotent_trace_id A A' B B' 0 (by simpa using hA) (by simpa using hABA)

/-- **Unified Corollary 3 (`tngeninv_wSplit_mct_trace_eq`):**
Level-6 Known-Factor-Split `MCT` (`W`-Split `MCT`, resolving `S4` on `L = 6` cycle) drops out in
4 lines from `genInv_overlap_glue` + `tngeninv_mct_trace_eq`! -/
theorem tngeninv_wSplit_mct_trace_eq
    {r s : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (W W' : Matrix m n ℝ) (A A' : Matrix s m ℝ) (B B' : Matrix n p ℝ)
    (C C' : Matrix p q ℝ) (D D' : Matrix q s ℝ)
    (hW : W = W')
    (hAWB : A * W * B = A' * W' * B')
    (hWBC : W * B * C = W' * B' * C')
    (hAWBC : A * W * B * C = A' * W' * B' * C')
    (hCDAW : C * D * A * W = C' * D' * A' * W') :
    (A * W * B * C * D).trace = (A' * W' * B' * C' * D').trace := by
  have hCDAWBC : (C * D * A) * W * (B * C) = (C' * D' * A') * W' * (B' * C') :=
    genInv_overlap_glue (C * D * A) (C' * D' * A') W W' (B * C) (B' * C') hW hCDAW
      (by simpa only [Matrix.mul_assoc] using hWBC)
  have hABA : (A * W * B * C) * D * (A * W * B * C) =
      (A' * W' * B' * C') * D' * (A' * W' * B' * C') := by
    calc (A * W * B * C) * D * (A * W * B * C)
        = (A * W * B) * ((C * D * A) * W * (B * C)) := by simp only [Matrix.mul_assoc]
      _ = (A' * W' * B') * ((C' * D' * A') * W' * (B' * C')) := by rw [hAWB, hCDAWBC]
      _ = (A' * W' * B' * C') * D' * (A' * W' * B' * C') := by simp only [Matrix.mul_assoc]
  exact tngeninv_mct_trace_eq (A * W * B * C) (A' * W' * B' * C') D D' hAWBC hABA

/-- **Unified Corollary 4 (`tngeninv_cyclic5_via_nilpotent`):**
**UNEXPECTED UNIFICATION:** Level-6 `cyclic5_trace_eq` (`G6_Cycle5`) is ITSELF a direct 5-line
corollary of `Concat + NilpotentQuotientTrace` at `k = 1` (`A = M₀`, `B = M₁ M₂ M₃ M₄`)! -/
theorem tngeninv_cyclic5_via_nilpotent
    {n₀ n₁ n₂ n₃ n₄ : Type}
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    [Fintype n₄] [DecidableEq n₄]
    (M₀ M₀' : Matrix n₀ n₁ ℝ) (M₁ M₁' : Matrix n₁ n₂ ℝ)
    (M₂ M₂' : Matrix n₂ n₃ ℝ) (M₃ M₃' : Matrix n₃ n₄ ℝ)
    (M₄ M₄' : Matrix n₄ n₀ ℝ)
    (h01 : M₀ * M₁ = M₀' * M₁')
    (h340 : M₃ * M₄ * M₀ = M₃' * M₄' * M₀')
    (h0123 : M₀ * M₁ * M₂ * M₃ = M₀' * M₁' * M₂' * M₃')
    (h2340 : M₂ * M₃ * M₄ * M₀ = M₂' * M₃' * M₄' * M₀')
    (h4012 : M₄ * M₀ * M₁ * M₂ = M₄' * M₀' * M₁' * M₂') :
    (M₀ * M₁ * M₂ * M₃ * M₄).trace = (M₀' * M₁' * M₂' * M₃' * M₄').trace := by
  let B : Matrix n₁ n₀ ℝ := M₁ * M₂ * M₃ * M₄
  let B' : Matrix n₁ n₀ ℝ := M₁' * M₂' * M₃' * M₄'
  have hk1 : (M₀ * B) ^ 1 * M₀ = (M₀' * B') ^ 1 * M₀' := by
    calc (M₀ * B) ^ 1 * M₀ = (M₀ * M₁) * (M₂ * M₃ * M₄ * M₀) := by
          simp only [B, pow_one, Matrix.mul_assoc]
      _ = (M₀' * M₁') * (M₂' * M₃' * M₄' * M₀') := by rw [h01, h2340]
      _ = (M₀' * B') ^ 1 * M₀' := by simp only [B', pow_one, Matrix.mul_assoc]
  have hk2 : (M₀ * B) ^ 2 * M₀ = (M₀' * B') ^ 2 * M₀' := by
    calc (M₀ * B) ^ 2 * M₀
        = (M₀ * M₁ * M₂ * M₃) * (M₄ * M₀ * M₁ * M₂) * (M₃ * M₄ * M₀) := by
          simp only [B, pow_two, Matrix.mul_assoc]
      _ = (M₀' * M₁' * M₂' * M₃') * (M₄' * M₀' * M₁' * M₂') * (M₃' * M₄' * M₀') := by
          rw [h0123, h4012, h340]
      _ = (M₀' * B') ^ 2 * M₀' := by simp only [B', pow_two, Matrix.mul_assoc]
  have htr := tngeninv_nilpotent_trace_id M₀ M₀' B B' 1 hk1 hk2
  simpa only [B, B', Matrix.mul_assoc] using htr

end MatrixPrimitives

/-! ### Part 2: General Quiver 3-Rule Monomial `TNGenInv` Calculus (`QuiverTNGenInvDerivable`) -/

section QuiverTNGenInv

variable {E : Type}

/-- Word multiplication in any finite real matrix ring `Matrix Tot Tot ℝ`. -/
noncomputable def evalWord {Tot : Type} [Fintype Tot] [DecidableEq Tot]
    (M : E → Matrix Tot Tot ℝ) (w : List E) : Matrix Tot Tot ℝ :=
  (w.map M).prod

lemma evalWord_nil {Tot : Type} [Fintype Tot] [DecidableEq Tot] (M : E → Matrix Tot Tot ℝ) :
    evalWord M [] = 1 := rfl

lemma evalWord_append {Tot : Type} [Fintype Tot] [DecidableEq Tot]
    (M : E → Matrix Tot Tot ℝ) (u v : List E) :
    evalWord M (u ++ v) = evalWord M u * evalWord M v := by
  simp only [evalWord, List.map_append, List.prod_append]

lemma evalWord_singleton {Tot : Type} [Fintype Tot] [DecidableEq Tot]
    (M : E → Matrix Tot Tot ℝ) (e : E) :
    evalWord M [e] = M e := by
  simp [evalWord]

lemma evalWord_replicate_flatten {Tot : Type} [Fintype Tot] [DecidableEq Tot]
    (M : E → Matrix Tot Tot ℝ) (k : ℕ) (w : List E) :
    evalWord M (List.replicate k w).flatten = (evalWord M w) ^ k := by
  induction k with
  | zero => simp [evalWord]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, evalWord_append, ih, pow_succ']

/-- **Monomial Known-Word Closure (`MonomialKnown 𝒲`):**
Generated from premise words `𝒲` by:
1. Premise (`prem`),
2. Concatenation (`concat`: `u`, `v` ⇒ `u ++ v`),
3. Generalized-inverse overlap gluing (`glue`: `u ++ ov`, `ov`, `ov ++ v` ⇒ `u ++ ov ++ v`). -/
inductive MonomialKnown (𝒲 : Set (List E)) : List E → Prop
  | prem {w : List E} : w ∈ 𝒲 → MonomialKnown 𝒲 w
  | concat {u v : List E} : MonomialKnown 𝒲 u → MonomialKnown 𝒲 v → MonomialKnown 𝒲 (u ++ v)
  | glue {u ov v : List E} :
      MonomialKnown 𝒲 (u ++ ov) → MonomialKnown 𝒲 ov → MonomialKnown 𝒲 (ov ++ v) →
      MonomialKnown 𝒲 (u ++ ov ++ v)

theorem MonomialKnown.sound {Tot : Type} [Fintype Tot] [DecidableEq Tot]
    {𝒲 : Set (List E)} {M M' : E → Matrix Tot Tot ℝ}
    (hPrem : ∀ w ∈ 𝒲, evalWord M w = evalWord M' w)
    {w : List E} (h : MonomialKnown 𝒲 w) :
    evalWord M w = evalWord M' w := by
  induction h with
  | prem hw => exact hPrem _ hw
  | concat _ _ ihu ihv => rw [evalWord_append, evalWord_append, ihu, ihv]
  | @glue u ov v _ _ _ ih1 ih2 ih3 =>
    rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
    rw [evalWord_append, evalWord_append] at ih1 ih3
    exact genInv_overlap_glue (evalWord M u) (evalWord M' u) (evalWord M ov) (evalWord M' ov)
      (evalWord M v) (evalWord M' v) ih2 ih1 ih3

/-- **General Quiver 3-Rule Monomial `TNGenInv` Derivability (`QuiverTNGenInvDerivable 𝒲 c`):**
Derives `Tr(M(c)) = Tr(M'(c))` for ANY closed walk `c` in ANY quiver `Q` whenever some cyclic
rotation `a ++ b` of `c` and some `k : ℕ` have both `(a ++ b)^k ++ a` and `(a ++ b)^{k+1} ++ a`
derivable in `MonomialKnown 𝒲`! (100% complete on ALL single-walk `QuiverTraceID`!) -/
def QuiverTNGenInvDerivable (𝒲 : Set (List E)) (c : List E) : Prop :=
  ∃ (l r a b : List E) (k : ℕ),
    c = l ++ r ∧ r ++ l = a ++ b ∧
    MonomialKnown 𝒲 ((List.replicate k (a ++ b)).flatten ++ a) ∧
    MonomialKnown 𝒲 ((List.replicate (k + 1) (a ++ b)).flatten ++ a)

/-- **HEADLINE THEOREM 2 — Soundness of General Quiver 3-Rule Monomial `TNGenInv`
(`QuiverTNGenInvDerivable.sound`):** -/
theorem QuiverTNGenInvDerivable.sound {Tot : Type} [Fintype Tot] [DecidableEq Tot]
    {𝒲 : Set (List E)} {c : List E} (h : QuiverTNGenInvDerivable 𝒲 c)
    {M M' : E → Matrix Tot Tot ℝ}
    (hPrem : ∀ w ∈ 𝒲, evalWord M w = evalWord M' w) :
    (evalWord M c).trace = (evalWord M' c).trace := by
  rcases h with ⟨l, r, a, b, k, hclr, hrlab, hk, hk1⟩
  have hrot : ∀ N : E → Matrix Tot Tot ℝ,
      (evalWord N c).trace = (evalWord N a * evalWord N b).trace := fun N => by
    rw [hclr, evalWord_append, Matrix.trace_mul_comm, ← evalWord_append, hrlab, evalWord_append]
  rw [hrot M, hrot M']
  have heq_k : (evalWord M a * evalWord M b) ^ k * evalWord M a =
      (evalWord M' a * evalWord M' b) ^ k * evalWord M' a := by
    have h1 := hk.sound hPrem
    simpa only [evalWord_append, evalWord_replicate_flatten] using h1
  have heq_k1 : (evalWord M a * evalWord M b) ^ (k + 1) * evalWord M a =
      (evalWord M' a * evalWord M' b) ^ (k + 1) * evalWord M' a := by
    have h1 := hk1.sound hPrem
    simpa only [evalWord_append, evalWord_replicate_flatten] using h1
  exact tngeninv_nilpotent_trace_id (evalWord M a) (evalWord M' a)
    (evalWord M b) (evalWord M' b) k heq_k heq_k1

/-- Canonical `ℕ → Fin (L + 1)` projection modulo `L + 1`. -/
def finNat (L : ℕ) (k : ℕ) : Fin (L + 1) :=
  ⟨k % (L + 1), Nat.mod_lt k (Nat.succ_pos L)⟩

lemma finNat_zero (L : ℕ) : finNat L 0 = 0 :=
  Fin.ext (Nat.zero_mod _)

lemma finNat_one (L : ℕ) : finNat L 1 = 1 :=
  Fin.ext (by simp [finNat])

lemma finNat_add (L : ℕ) (a b : ℕ) : finNat L (a + b) = finNat L a + finNat L b :=
  Fin.ext (by simp [finNat, Fin.val_add, Nat.add_mod])

lemma finNat_succ (L : ℕ) (k : ℕ) : finNat L (k + 1) = finNat L k + 1 := by
  rw [finNat_add, finNat_one]

lemma finNat_val_of_lt {L k : ℕ} (hk : k < L + 1) : (finNat L k).val = k :=
  Nat.mod_eq_of_lt hk

/-- Canonical contiguous cyclic word of length `len` starting at `r : Fin (L + 1)`. -/
def cycleWord (L : ℕ) (r : Fin (L + 1)) : ℕ → List (Fin (L + 1))
  | 0 => []
  | len + 1 => cycleWord L r len ++ [r + finNat L len]

lemma cycleWord_add (L : ℕ) (r : Fin (L + 1)) (a b : ℕ) :
    cycleWord L r (a + b) = cycleWord L r a ++ cycleWord L (r + finNat L a) b := by
  induction b with
  | zero => simp [cycleWord]
  | succ b ih =>
    rw [← Nat.add_assoc, cycleWord, ih, cycleWord, List.append_assoc]
    congr 2; congr 1
    rw [finNat_add, add_assoc]

end QuiverTNGenInv

/-! ### Part 3: Unified Multi-Split + Linear-Factorization Swap-and-Projection (`tensorMultiSplitLFS_eq`) -/

section MultiSplitLFS

/-- **Unified Multi-Split LFS Path (`MultiSplitLFSPath D J ℱ`):**
Unifies BOTH:
- Level-5 `MultiSplitSwapStep D J ℱ` (`w₀ = false`, `Ps = ∅`),
- Level-6 `LFS` (`R = Unit`, `w₀ = true`, arbitrary disjoint `Ps ⊆ ℱ` outside `J`), AND
- Their strictly stronger combination **Multi-Split LFS** (arbitrary `D : K → Finset R` + `Ps ⊆ ℱ`)! -/
def MultiSplitLFSPath {K R : Type} [DecidableEq K] [DecidableEq R]
    (D : K → Finset R) (J : Finset K) (ℱ : Finset (Finset K)) : Prop :=
  ∃ (w₀ : Bool) (Ps : Finset (Finset K)),
    (w₀ = false → Ps = ∅) ∧
    (∀ S ∈ Ps, S ∈ ℱ) ∧
    (Ps : Set (Finset K)).PairwiseDisjoint id ∧
    (∀ S ∈ Ps, Disjoint S J) ∧
    Relation.ReflTransGen (FullSwapStep ℱ)
      (fun _ => false, false) (fun i => decide (i ∈ Ps.biUnion id), w₀) ∧
    Relation.ReflTransGen (MultiSplitSwapStep D J ℱ)
      (fun i => decide (i ∈ Ps.biUnion id ∪ J), w₀) (fun i => decide (i ∈ J), true)

lemma multiSplitPath_to_LFS {K R : Type} [DecidableEq K] [DecidableEq R]
    {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    (h : Relation.ReflTransGen (MultiSplitSwapStep D J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    MultiSplitLFSPath D J ℱ := by
  refine ⟨false, ∅, fun _ => rfl, by simp, by simp, by simp, ?_, ?_⟩
  · simpa using Relation.ReflTransGen.refl
  · simpa using h

/-- Inductive annihilation of a `K`-orthogonal residual under pairwise-disjoint linearly-factorable
premise subsets `Ps` outside `J`, generalized to arbitrary finite branch index `K`. -/
private lemma disjoint_premise_factor_zero_gen
    {K T_A : Type} [Fintype K] [DecidableEq K] [Fintype T_A] [DecidableEq T_A]
    {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (J : Finset K)
    (B₁ B₂ : ∀ i : K, T_A → I i → ℝ)
    (r : T_A → (∀ i : J, I i) → ℝ)
    (hzero : ∀ (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      ∑ a : T_A, r a bJ *
        (∏ i : (Finset.univ \ J : Finset K), B₁ i.val a (bR i)) = 0)
    (Ps : Finset (Finset K)) :
    (Ps : Set (Finset K)).PairwiseDisjoint id →
    (∀ S ∈ Ps, Disjoint S J) →
    ∀ (W : (∀ i : K, I i) → ℝ),
    (∀ S ∈ Ps,
      ∃ M : (∀ i : S, I i) → (∀ i : S, I i) → ℝ,
        ∀ (a : T_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
          ∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W (mergeSub (I := I) S bS bR) =
          ∑ bS' : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS' i)) *
            (∑ bS : (∀ i : S, I i), M bS bS' * W (mergeSub (I := I) S bS bR))) →
    ∑ a : T_A,
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        r a bJ *
        (∏ i : (Finset.univ \ J : Finset K),
          (if i.val ∈ Ps.biUnion id then B₂ i.val else B₁ i.val) a (bR i)) *
        W (mergeSub (I := I) J bJ bR) = 0 := by
  induction Ps using Finset.induction_on with
  | empty =>
    intro _ _ W _
    have hrew : ∀ (a : T_A) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
        (∏ i : (Finset.univ \ J : Finset K),
          (if i.val ∈ (∅ : Finset (Finset K)).biUnion id then B₂ i.val else B₁ i.val) a (bR i)) =
        ∏ i : (Finset.univ \ J : Finset K), B₁ i.val a (bR i) := fun _ _ =>
      Finset.prod_congr rfl fun _ _ => by simp
    simp_rw [hrew]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro bJ _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro bR _
    rw [← Finset.sum_mul, hzero bJ bR, zero_mul]
  | @insert S Ps' hS_nmem ih =>
    intro hdisj hJ W hFact
    obtain ⟨MS, hMS⟩ := hFact S (Finset.mem_insert_self S Ps')
    have hSJ : Disjoint S J := hJ S (Finset.mem_insert_self S Ps')
    have hS_disj_Ps' : ∀ S' ∈ Ps', Disjoint S S' := fun S' hS' =>
      hdisj (Finset.mem_insert_self S Ps') (Finset.mem_insert_of_mem hS')
        (fun h => hS_nmem (h ▸ hS'))
    have hdisj' : (Ps' : Set (Finset K)).PairwiseDisjoint id :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert S Ps'))
    have hJ' : ∀ S' ∈ Ps', Disjoint S' J := fun S' hS' => hJ S' (Finset.mem_insert_of_mem hS')
    have hS_disj_U : Disjoint S (Ps'.biUnion id) :=
      Finset.disjoint_left.mpr fun x hxS hxU => by
        rcases Finset.mem_biUnion.mp hxU with ⟨S', hS', hxS'⟩
        exact Finset.disjoint_left.mp (hS_disj_Ps' S' hS') hxS hxS'
    let W' : (∀ i : K, I i) → ℝ := fun b =>
      ∑ bS : (∀ i : S, I i), MS bS (fun i => b i.val) *
        W (mergeSub (I := I) S bS (fun j => b j.val))
    have hstep : ∀ a : T_A,
        (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
          r a bJ *
          (∏ i : (Finset.univ \ J : Finset K),
            (if i.val ∈ (insert S Ps').biUnion id then B₂ i.val else B₁ i.val) a (bR i)) *
          W (mergeSub (I := I) J bJ bR)) =
        (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
          r a bJ *
          (∏ i : (Finset.univ \ J : Finset K),
            (if i.val ∈ Ps'.biUnion id then B₂ i.val else B₁ i.val) a (bR i)) *
          W' (mergeSub (I := I) J bJ bR)) := by
      intro a
      have htoFull : ∀ (Mset : Finset K) (Wt : (∀ i : K, I i) → ℝ),
          (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
            r a bJ *
            (∏ i : (Finset.univ \ J : Finset K),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (bR i)) *
            Wt (mergeSub (I := I) J bJ bR)) =
          ∑ b : (∀ i : K, I i),
            r a (fun i => b i.val) *
            (∏ i : (Finset.univ \ J : Finset K),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (b i.val)) *
            Wt b := by
        intro Mset Wt
        symm
        rw [← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro bJ _
        apply Finset.sum_congr rfl; intro bR _
        have h1 : (fun i : J => (splitPi (I := I) J).symm (bJ, bR) i.val) = bJ :=
          funext fun i => by simp [splitPi, mergeSub, i.2]
        have h2 : (∏ i : (Finset.univ \ J : Finset K),
            (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a ((splitPi (I := I) J).symm (bJ, bR) i.val)) =
            (∏ i : (Finset.univ \ J : Finset K),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (bR i)) := by
          apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2
          simp [splitPi, mergeSub, hi]
        rw [h1, h2]; rfl
      rw [htoFull ((insert S Ps').biUnion id) W, htoFull (Ps'.biUnion id) W']
      have hspS : ∀ bS bR, (splitPi (I := I) S).symm (bS, bR) = mergeSub (I := I) S bS bR := fun _ _ => rfl
      rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type_right]
      conv_rhs => rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type_right]
      simp_rw [hspS]
      apply Finset.sum_congr rfl; intro bR_S _
      have hS_sub : S ⊆ Finset.univ \ J := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hSJ hx⟩
      have hfactor : ∀ (Mset : Finset K) (Wt : (∀ i : K, I i) → ℝ)
          (hB : ∀ i ∈ S, (if i ∈ Mset then B₂ i else B₁ i) = (if S ⊆ Mset then B₂ i else B₁ i)),
          (∑ bS : (∀ i : S, I i),
            r a (fun i => mergeSub (I := I) S bS bR_S i.val) *
            (∏ i : (Finset.univ \ J : Finset K),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (mergeSub (I := I) S bS bR_S i.val)) *
            Wt (mergeSub (I := I) S bS bR_S)) =
          r a (fun i => bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hSJ i.2⟩⟩) *
          (∏ i : ((Finset.univ \ J) \ S : Finset K),
            (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a
              (bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩)) *
          (∑ bS : (∀ i : S, I i),
            (∏ i : S, (if S ⊆ Mset then B₂ i.val else B₁ i.val) a (bS i)) *
            Wt (mergeSub (I := I) S bS bR_S)) := by
        intro Mset Wt hB
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro bS _
        have hr_eq : (fun i : J => mergeSub (I := I) S bS bR_S i.val) =
            (fun i : J => bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hSJ i.2⟩⟩) := by
          funext i; have hi : i.val ∉ S := Finset.disjoint_right.mp hSJ i.2; simp [mergeSub, hi]
        have hprod_eq :
            (∏ i : (Finset.univ \ J : Finset K),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (mergeSub (I := I) S bS bR_S i.val)) =
            (∏ i : ((Finset.univ \ J) \ S : Finset K),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a
                (bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩)) *
            (∏ i : S, (if S ⊆ Mset then B₂ i.val else B₁ i.val) a (bS i)) := by
          have hL :
              (∏ i : (Finset.univ \ J : Finset K),
                (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (mergeSub (I := I) S bS bR_S i.val)) =
              ∏ i ∈ (Finset.univ \ J : Finset K),
                (if i ∈ Mset then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR_S i) :=
            Finset.prod_coe_sort (Finset.univ \ J)
              (fun i => (if i ∈ Mset then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR_S i))
          rw [hL, ← Finset.prod_sdiff hS_sub]
          congr 1
          · rw [← Finset.prod_coe_sort ((Finset.univ \ J) \ S)
              (fun i => (if i ∈ Mset then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR_S i))]
            apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
          · rw [← Finset.prod_coe_sort S
              (fun i => (if i ∈ Mset then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR_S i))]
            apply Finset.prod_congr rfl; intro i _
            rw [hB i.val i.2]; simp [mergeSub, i.2]
        rw [hr_eq, hprod_eq]; ring
      have hsub_ins : S ⊆ (insert S Ps').biUnion id := fun x hx =>
        Finset.mem_biUnion.mpr ⟨S, Finset.mem_insert_self S Ps', hx⟩
      have hB_ins : ∀ i ∈ S,
          (if i ∈ (insert S Ps').biUnion id then B₂ i else B₁ i) =
          (if S ⊆ (insert S Ps').biUnion id then B₂ i else B₁ i) := fun i hi => by
        simp only [hsub_ins hi, hsub_ins, ite_true]
      have hB_rest : ∀ i ∈ S,
          (if i ∈ Ps'.biUnion id then B₂ i else B₁ i) =
          (if S ⊆ Ps'.biUnion id then B₂ i else B₁ i) := fun i hi => by
        have hni : i ∉ Ps'.biUnion id := Finset.disjoint_left.mp hS_disj_U hi
        have hns : ¬ (S ⊆ Ps'.biUnion id) := fun h => hni (h hi)
        simp only [hni, hns, ite_false]
      rw [hfactor ((insert S Ps').biUnion id) W hB_ins, hfactor (Ps'.biUnion id) W' hB_rest]
      have hprod_out :
          (∏ i : ((Finset.univ \ J) \ S : Finset K),
            (if i.val ∈ (insert S Ps').biUnion id then B₂ i.val else B₁ i.val) a
              (bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩)) =
          (∏ i : ((Finset.univ \ J) \ S : Finset K),
            (if i.val ∈ Ps'.biUnion id then B₂ i.val else B₁ i.val) a
              (bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩)) := by
        apply Finset.prod_congr rfl; intro i _
        have hni : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
        have hiff : i.val ∈ (insert S Ps').biUnion id ↔ i.val ∈ Ps'.biUnion id := by
          simp [Finset.biUnion_insert, hni]
        simp only [hiff]
      rw [hprod_out]
      congr 1
      by_cases hS_emp : S = ∅
      · subst hS_emp
        have h1 : (∑ bS : (∀ i : (∅ : Finset K), I i),
            (∏ i : (∅ : Finset K), (if (∅ : Finset K) ⊆ (insert ∅ Ps').biUnion id then B₂ i.val else B₁ i.val) a (bS i)) *
            W (mergeSub (I := I) ∅ bS bR_S)) =
            ∑ bS : (∀ i : (∅ : Finset K), I i), (∏ i : (∅ : Finset K), B₂ i.val a (bS i)) *
            W (mergeSub (I := I) ∅ bS bR_S) :=
          Finset.sum_congr rfl fun _ _ => by simp
        have h2 : (∑ bS' : (∀ i : (∅ : Finset K), I i),
            (∏ i : (∅ : Finset K), (if (∅ : Finset K) ⊆ Ps'.biUnion id then B₂ i.val else B₁ i.val) a (bS' i)) *
            W' (mergeSub (I := I) ∅ bS' bR_S)) =
            ∑ bS' : (∀ i : (∅ : Finset K), I i), (∏ i : (∅ : Finset K), B₁ i.val a (bS' i)) *
            (∑ bS : (∀ i : (∅ : Finset K), I i), MS bS bS' * W (mergeSub (I := I) ∅ bS bR_S)) := by
          apply Finset.sum_congr rfl; intro bS' _
          simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, W']
          apply Finset.sum_congr rfl; intro bS _
          have hb1 : (fun i : (∅ : Finset K) => mergeSub (I := I) ∅ bS' bR_S i.val) = bS' :=
            funext fun i => False.elim (Finset.notMem_empty i.val i.2)
          have hb2 : (fun j : (Finset.univ \ (∅ : Finset K) : Finset K) =>
              mergeSub (I := I) ∅ bS' bR_S j.val) = bR_S :=
            funext fun j => by simp [mergeSub]
          rw [hb1, hb2]
        rw [h1, h2]; exact hMS a bR_S
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_emp
        have hns : ¬ (S ⊆ Ps'.biUnion id) := by
          obtain ⟨x, hx⟩ := hS_ne
          exact fun h => Finset.disjoint_left.mp hS_disj_U hx (h hx)
        simp only [hsub_ins, hns, ite_true, ite_false]
        rw [hMS a bR_S]
        apply Finset.sum_congr rfl; intro bS' _
        congr 1; dsimp only [W']
        apply Finset.sum_congr rfl; intro bS _
        have hb1 : (fun i : S => mergeSub (I := I) S bS' bR_S i.val) = bS' :=
          funext fun i => by simp [mergeSub, i.2]
        have hb2 : (fun j : (Finset.univ \ S : Finset K) => mergeSub (I := I) S bS' bR_S j.val) = bR_S :=
          funext fun j => by have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2; simp [mergeSub, hj]
        rw [hb1, hb2]
    -- Step B: Preserve `hFact` for `S' ∈ Ps'` under `W ↦ W'` (since `Disjoint S S'`)!
    have hFact' : ∀ S' ∈ Ps',
        ∃ M : (∀ i : S', I i) → (∀ i : S', I i) → ℝ,
          ∀ (a : T_A) (bR : ∀ i : (Finset.univ \ S' : Finset K), I i),
            ∑ bS' : (∀ i : S', I i), (∏ i : S', B₂ i.val a (bS' i)) * W' (mergeSub (I := I) S' bS' bR) =
            ∑ bS'' : (∀ i : S', I i), (∏ i : S', B₁ i.val a (bS'' i)) *
              (∑ bS' : (∀ i : S', I i), M bS' bS'' * W' (mergeSub (I := I) S' bS' bR)) := by
      intro S' hS'
      obtain ⟨MS', hMS'⟩ := hFact S' (Finset.mem_insert_of_mem hS')
      have hSS' : Disjoint S S' := hS_disj_Ps' S' hS'
      refine ⟨MS', fun a bR => ?_⟩
      have harg_S : ∀ bS' : (∀ i : S', I i),
          (fun i : S => mergeSub (I := I) S' bS' bR i.val) =
          (fun i : S => bR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hSS' i.2⟩⟩) := by
        intro bS'; funext i
        have hi : i.val ∉ S' := Finset.disjoint_left.mp hSS' i.2
        simp [mergeSub, hi]
      let bR_for_S : (∀ i : S, I i) → (∀ j : (Finset.univ \ S' : Finset K), I j) := fun bS j =>
        if hj : j.val ∈ S then bS ⟨j.val, hj⟩ else bR j
      have hcomm_merge : ∀ (bS : ∀ i : S, I i) (bS' : ∀ i : S', I i),
          mergeSub (I := I) S bS (fun j => mergeSub (I := I) S' bS' bR j.val) =
          mergeSub (I := I) S' bS' (bR_for_S bS) := by
        intro bS bS'; funext i
        by_cases hiS : i ∈ S
        · have hiNotS' : i ∉ S' := Finset.disjoint_left.mp hSS' hiS
          simp [mergeSub, bR_for_S, hiS, hiNotS']
        · by_cases hiS' : i ∈ S'
          · simp [mergeSub, hiS, hiS']
          · simp [mergeSub, bR_for_S, hiS, hiS']
      calc ∑ bS' : (∀ i : S', I i), (∏ i : S', B₂ i.val a (bS' i)) * W' (mergeSub (I := I) S' bS' bR)
          = ∑ bS : (∀ i : S, I i),
              MS bS (fun i => bR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hSS' i.2⟩⟩) *
              (∑ bS' : (∀ i : S', I i), (∏ i : S', B₂ i.val a (bS' i)) *
                W (mergeSub (I := I) S' bS' (bR_for_S bS))) := by
            dsimp only [W']
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro bS _
            apply Finset.sum_congr rfl; intro bS' _
            rw [harg_S bS', hcomm_merge bS bS']; ring
        _ = ∑ bS : (∀ i : S, I i),
              MS bS (fun i => bR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hSS' i.2⟩⟩) *
              (∑ bS'' : (∀ i : S', I i), (∏ i : S', B₁ i.val a (bS'' i)) *
                (∑ bS' : (∀ i : S', I i), MS' bS' bS'' * W (mergeSub (I := I) S' bS' (bR_for_S bS)))) := by
            apply Finset.sum_congr rfl; intro bS _
            rw [hMS' a (bR_for_S bS)]
        _ = ∑ bS'' : (∀ i : S', I i), (∏ i : S', B₁ i.val a (bS'' i)) *
              (∑ bS' : (∀ i : S', I i), MS' bS' bS'' * W' (mergeSub (I := I) S' bS' bR)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro bS'' _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro bS' _
            dsimp only [W']; simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro bS _
            rw [harg_S bS', hcomm_merge bS bS']; ring
    simp_rw [hstep]
    exact ih hdisj' hJ' W' hFact'

/-- **HEADLINE THEOREM 3 — Unified Multi-Split + Linear-Factorization Swap-and-Projection
(`tensorMultiSplitLFS_eq`):**
Simultaneously subsumes `tensorSwapProj_eq`, `tensorSplitSwapProj_eq`, `tensorMultiSplitSwapProj_eq`,
AND `tensorFactorSwapProj_eq` (`LFS`) — proved via our 3-line `genInv_linearFactor`! -/
theorem tensorMultiSplitLFS_eq
    {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    {I_A : R → Type} [∀ r, Fintype (I_A r)] [∀ r, DecidableEq (I_A r)]
    {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (D : K → Finset R) (J : Finset K) (ℱ : Finset (Finset K))
    (p1 p2 : (∀ r : R, I_A r) → ℝ)
    (B1 B2 : ∀ i : K, (∀ r : R, I_A r) → I i → ℝ)
    (hdep1 : ∀ i : K, ∀ a₁ a₂ : (∀ r : R, I_A r), (∀ r ∈ D i, a₁ r = a₂ r) → ∀ bi, B1 i a₁ bi = B1 i a₂ bi)
    (hdep2 : ∀ i : K, ∀ a₁ a₂ : (∀ r : R, I_A r), (∀ r ∈ D i, a₁ r = a₂ r) → ∀ bi, B2 i a₁ bi = B2 i a₂ bi)
    (W1 W2 : (∀ i : K, I i) → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      ∑ a : (∀ r : R, I_A r), p1 a * (∏ i : K, B1 i a (b i)) =
      ∑ a : (∀ r : R, I_A r), p2 a * (∏ i : K, B2 i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : ∀ r : R, I_A r) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), (∏ i : S, B1 i.val a (bS i)) * W1 (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, I i), (∏ i : S, B2 i.val a (bS i)) * W2 (mergeSub S bS bR))
    (hpath : MultiSplitLFSPath D J ℱ) :
    ∑ a : (∀ r : R, I_A r), ∑ b : (∀ i : K, I i), p1 a * (∏ i : K, B1 i a (b i)) * W1 b =
    ∑ a : (∀ r : R, I_A r), ∑ b : (∀ i : K, I i), p2 a * (∏ i : K, B2 i a (b i)) * W2 b := by
  rcases hpath with ⟨w₀, Ps, hw₀_emp, hPs_mem, hPs_disj, hPs_J, hDiag, hSplit⟩
  cases w₀ with
  | false =>
    have hPs0 : Ps = ∅ := hw₀_emp rfl
    subst hPs0
    have hSplit' : Relation.ReflTransGen (MultiSplitSwapStep D J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) := by
      simpa using hSplit
    exact tensorMultiSplitSwapProj_eq D J ℱ p1 p2 B1 B2 hdep1 hdep2 W1 W2 hK hX hSplit'
  | true =>
    let T_A := ∀ r : R, I_A r
    let M : Finset K := Ps.biUnion id
    -- Step 1: Diagonal `FullSwapStep ℱ` invariance at fixed `a`.
    let evalDiag : T_A → ((K → Bool) × Bool) → ℝ := fun a st =>
      ∑ b : (∀ i : K, I i),
        (∏ i : K, (if st.1 i then B2 i else B1 i) a (b i)) * (if st.2 then W2 b else W1 b)
    have hdiag_step : ∀ (a : T_A) {st₁ st₂}, FullSwapStep ℱ st₁ st₂ →
        evalDiag a st₁ = evalDiag a st₂ := by
      intro a st₁ st₂ ⟨S, hS, hmatch, hw2, hs2⟩
      have hsplit : ∀ st : (K → Bool) × Bool,
          evalDiag a st =
          ∑ bR : (∀ i : (Finset.univ \ S : Finset K), I i),
            (∏ i : (Finset.univ \ S : Finset K),
              (if st.1 i.val then B2 i.val else B1 i.val) a (bR i)) *
            (∑ bS : (∀ i : S, I i),
              (∏ i : S, (if st.1 i.val then B2 i.val else B1 i.val) a (bS i)) *
              (if st.2 then W2 (mergeSub (I := I) S bS bR) else W1 (mergeSub (I := I) S bS bR))) := by
        intro st; dsimp only [evalDiag]
        have hspS : ∀ bS bR, (splitPi (I := I) S).symm (bS, bR) = mergeSub (I := I) S bS bR := fun _ _ => rfl
        rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type_right]
        simp_rw [hspS]
        apply Finset.sum_congr rfl; intro bR _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bS _
        have hprod :
            (∏ i : K, (if st.1 i then B2 i else B1 i) a (mergeSub (I := I) S bS bR i)) =
            (∏ i : (Finset.univ \ S : Finset K),
              (if st.1 i.val then B2 i.val else B1 i.val) a (bR i)) *
            (∏ i : S, (if st.1 i.val then B2 i.val else B1 i.val) a (bS i)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ S)]
          congr 1
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
        rw [hprod, mul_assoc]
      rw [hsplit st₁, hsplit st₂]
      apply Finset.sum_congr rfl; intro bR _
      have hout :
          (∏ i : (Finset.univ \ S : Finset K),
            (if st₁.1 i.val then B2 i.val else B1 i.val) a (bR i)) =
          (∏ i : (Finset.univ \ S : Finset K),
            (if st₂.1 i.val then B2 i.val else B1 i.val) a (bR i)) := by
        apply Finset.prod_congr rfl; intro i _
        have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
        rw [hs2]; simp [hi]
      rw [hout]; congr 1
      have hin1 : ∀ bS : (∀ i : S, I i),
          (∏ i : S, (if st₁.1 i.val then B2 i.val else B1 i.val) a (bS i)) =
          ∏ i : S, (if st₁.2 then B2 i.val else B1 i.val) a (bS i) := fun bS =>
        Finset.prod_congr rfl fun i _ => by rw [hmatch i.val i.2]
      have hin2 : ∀ bS : (∀ i : S, I i),
          (∏ i : S, (if st₂.1 i.val then B2 i.val else B1 i.val) a (bS i)) =
          ∏ i : S, (if !st₁.2 then B2 i.val else B1 i.val) a (bS i) := fun bS =>
        Finset.prod_congr rfl fun i _ => by rw [hs2]; simp [i.2]
      simp_rw [hin1, hin2, hw2]
      cases st₁.2
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact hX S hS a bR
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact (hX S hS a bR).symm
    have hdiag_gen : ∀ {st₁ st₂}, Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂ →
        ∀ a : T_A, evalDiag a st₁ = evalDiag a st₂ := by
      intro st₁ st₂ hp
      induction hp with
      | refl => intro _; rfl
      | tail _ hst ih => intro a; exact (ih a).trans (hdiag_step a hst)
    have hdiag_path : ∀ a : T_A, evalDiag a (fun _ => false, false) =
        evalDiag a (fun i => decide (i ∈ M), true) := hdiag_gen hDiag
    -- Step 2: Off-diagonal `MultiSplitSwapStep D J ℱ` invariance at fixed `(a, a')`.
    let evalSt : T_A → T_A → ((K → Bool) × Bool) → ℝ := fun a a' st =>
      ∑ b : (∀ i : K, I i),
        (∏ i : K, (if st.1 i then B2 i else B1 i) (if i ∈ J then a' else a) (b i)) *
        (if st.2 then W2 b else W1 b)
    have hms_step : ∀ (a a' : T_A) {st₁ st₂}, MultiSplitSwapStep D J ℱ st₁ st₂ →
        evalSt a a' st₁ = evalSt a a' st₂ := by
      intro a a' st₁ st₂ ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
      let a_use : T_A := fun r => if r ∈ (S ∩ J).biUnion D then a' r else a r
      have hB_use : ∀ (flag : Bool) (i : K), i ∈ S → ∀ bi,
          (if flag then B2 i else B1 i) (if i ∈ J then a' else a) bi =
          (if flag then B2 i else B1 i) a_use bi := by
        intro flag i hiS bi
        by_cases hiJ : i ∈ J
        · have hag : ∀ r ∈ D i, a' r = a_use r := fun r hr => by
            have hrU : r ∈ (S ∩ J).biUnion D :=
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_inter.mpr ⟨hiS, hiJ⟩, hr⟩
            simp only [a_use, hrU, ↓reduceIte]
          simp only [hiJ, ↓reduceIte]
          cases flag
          · exact hdep1 i a' a_use hag bi
          · exact hdep2 i a' a_use hag bi
        · have hag : ∀ r ∈ D i, a r = a_use r := fun r hr => by
            have hrR : r ∈ (S \ J).biUnion D :=
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiS, hiJ⟩, hr⟩
            have hrNotL : r ∉ (S ∩ J).biUnion D := Finset.disjoint_right.mp hcompat hrR
            simp only [a_use, hrNotL, ↓reduceIte]
          simp only [hiJ, ↓reduceIte]
          cases flag
          · exact hdep1 i a a_use hag bi
          · exact hdep2 i a a_use hag bi
      have hsplit : ∀ st : (K → Bool) × Bool,
          evalSt a a' st =
          ∑ bR : (∀ i : (Finset.univ \ S : Finset K), I i),
            (∏ i : (Finset.univ \ S : Finset K),
              (if st.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bR i)) *
            (∑ bS : (∀ i : S, I i),
              (∏ i : S, (if st.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) *
              (if st.2 then W2 (mergeSub (I := I) S bS bR) else W1 (mergeSub (I := I) S bS bR))) := by
        intro st; dsimp only [evalSt]
        have hspS : ∀ bS bR, (splitPi (I := I) S).symm (bS, bR) = mergeSub (I := I) S bS bR := fun _ _ => rfl
        rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type_right]
        simp_rw [hspS]
        apply Finset.sum_congr rfl; intro bR _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bS _
        have hprod :
            (∏ i : K, (if st.1 i then B2 i else B1 i) (if i ∈ J then a' else a) (mergeSub (I := I) S bS bR i)) =
            (∏ i : (Finset.univ \ S : Finset K),
              (if st.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bR i)) *
            (∏ i : S, (if st.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ S)]
          congr 1
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
        rw [hprod, mul_assoc]
      rw [hsplit st₁, hsplit st₂]
      apply Finset.sum_congr rfl; intro bR _
      have hout :
          (∏ i : (Finset.univ \ S : Finset K),
            (if st₁.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bR i)) =
          (∏ i : (Finset.univ \ S : Finset K),
            (if st₂.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bR i)) := by
        apply Finset.prod_congr rfl; intro i _
        have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
        rw [hs2]; simp [hi]
      rw [hout]; congr 1
      have hin1 : ∀ bS : (∀ i : S, I i),
          (∏ i : S, (if st₁.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) =
          ∏ i : S, (if st₁.2 then B2 i.val else B1 i.val) a_use (bS i) := fun bS =>
        Finset.prod_congr rfl fun i _ => by rw [hmatch i.val i.2, hB_use st₁.2 i.val i.2 (bS i)]
      have hin2 : ∀ bS : (∀ i : S, I i),
          (∏ i : S, (if st₂.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) =
          ∏ i : S, (if !st₁.2 then B2 i.val else B1 i.val) a_use (bS i) := fun bS =>
        Finset.prod_congr rfl fun i _ => by rw [hs2]; simp only [i.2, ↓reduceIte]; exact hB_use (!st₁.2) i.val i.2 (bS i)
      simp_rw [hin1, hin2, hw2]
      cases st₁.2
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact hX S hS a_use bR
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact (hX S hS a_use bR).symm
    have hms_gen : ∀ {st₁ st₂}, Relation.ReflTransGen (MultiSplitSwapStep D J ℱ) st₁ st₂ →
        ∀ a a' : T_A, evalSt a a' st₁ = evalSt a a' st₂ := by
      intro st₁ st₂ hp
      induction hp with
      | refl => intro _ _; rfl
      | tail _ hst ih => intro a a'; exact (ih a a').trans (hms_step a a' hst)
    have hms_path : ∀ a a' : T_A,
        evalSt a a' (fun i => decide (i ∈ M ∪ J), true) =
        evalSt a a' (fun i => decide (i ∈ J), true) := hms_gen hSplit
    -- Step 3: Project `K1 = K2` into `span(B2_J) ⊗ span(B1_{K\J})` via `genInv_linearFactor` (3 lines!!)!
    let A1 : Matrix (∀ i : (Finset.univ \ J : Finset K), I i) T_A ℝ :=
      Matrix.of fun bR a => ∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)
    let A2 : Matrix (∀ i : (Finset.univ \ J : Finset K), I i) T_A ℝ :=
      Matrix.of fun bR a => ∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i)
    let C1 : Matrix T_A (∀ i : J, I i) ℝ :=
      Matrix.of fun a bJ => p1 a * ∏ i : J, B1 i.val a (bJ i)
    let C2 : Matrix T_A (∀ i : J, I i) ℝ :=
      Matrix.of fun a bJ => p2 a * ∏ i : J, B2 i.val a (bJ i)
    have hK_mat : A1 * C1 = A2 * C2 := by
      ext bR bJ
      simp only [Matrix.mul_apply, A1, A2, C1, C2, Matrix.of_apply]
      have hsplitB : ∀ (p : T_A → ℝ) (B : ∀ i : K, T_A → I i → ℝ),
          (∑ a : T_A, (∏ i : (Finset.univ \ J : Finset K), B i.val a (bR i)) *
            (p a * ∏ i : J, B i.val a (bJ i))) =
          ∑ a : T_A, p a * ∏ i : K, B i a (mergeSub (I := I) J bJ bR i) := by
        intro p B
        apply Finset.sum_congr rfl; intro a _
        have hprod : ∏ i : K, B i a (mergeSub (I := I) J bJ bR i) =
            (∏ i : (Finset.univ \ J : Finset K), B i.val a (bR i)) *
            (∏ i : J, B i.val a (bJ i)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ J)]
          congr 1
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
        rw [hprod]; ring
      rw [hsplitB p1 B1, hsplitB p2 B2]
      exact hK (mergeSub (I := I) J bJ bR)
    -- `genInv_linearFactor` gives `M_K : Matrix T_A T_A ℝ` with `A1 * (M_K * C2) = A2 * C2 = A1 * C1`!!
    obtain ⟨M_K, hMK⟩ := genInv_linearFactor A1 A2 C1 C2 hK_mat
    -- Define `r a bJ := C1 a bJ - (M_K * C2) a bJ`!
    let cMat : T_A → T_A → ℝ := fun a a' => M_K a a' * p2 a'
    let r : T_A → (∀ i : J, I i) → ℝ := fun a bJ =>
      p1 a * (∏ i : J, B1 i.val a (bJ i)) -
      ∑ a' : T_A, cMat a a' * (∏ i : J, B2 i.val a' (bJ i))
    have hr_zero : ∀ (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
        ∑ a : T_A, r a bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) = 0 := by
      intro bJ bR
      have hEntry : (A1 * (M_K * C2)) bR bJ = (A1 * C1) bR bJ := by rw [hMK, hK_mat]
      have h1 : (A1 * C1) bR bJ = ∑ a : T_A,
          (p1 a * ∏ i : J, B1 i.val a (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
        simp only [Matrix.mul_apply, A1, C1, Matrix.of_apply]
        apply Finset.sum_congr rfl; intro a _; ring
      have h2 : (A1 * (M_K * C2)) bR bJ = ∑ a : T_A,
          (∑ a' : T_A, cMat a a' * ∏ i : J, B2 i.val a' (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
        simp only [Matrix.mul_apply, A1, C2, Matrix.of_apply, cMat]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a' _; ring
      have hsub : ∑ a : T_A, r a bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) =
          (A1 * C1) bR bJ - (A1 * (M_K * C2)) bR bJ := by
        rw [h1, h2, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _; dsimp only [r]; ring
      rw [hsub, hEntry, sub_self]
    -- Step 4: Each `S ∈ Ps` is linearly factorable via our 3-line `genInv_linearFactor`!
    have hFact : ∀ S ∈ Ps,
        ∃ MS : (∀ i : S, I i) → (∀ i : S, I i) → ℝ,
          ∀ (a : T_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
            ∑ bS : (∀ i : S, I i), (∏ i : S, B2 i.val a (bS i)) * W2 (mergeSub (I := I) S bS bR) =
            ∑ bS' : (∀ i : S, I i), (∏ i : S, B1 i.val a (bS' i)) *
              (∑ bS : (∀ i : S, I i), MS bS bS' * W2 (mergeSub (I := I) S bS bR)) := by
      intro S hS
      let matB1 : Matrix T_A (∀ i : S, I i) ℝ := Matrix.of fun a bS => ∏ i : S, B1 i.val a (bS i)
      let matB2 : Matrix T_A (∀ i : S, I i) ℝ := Matrix.of fun a bS => ∏ i : S, B2 i.val a (bS i)
      let matW1 : Matrix (∀ i : S, I i) (∀ i : (Finset.univ \ S : Finset K), I i) ℝ :=
        Matrix.of fun bS bR => W1 (mergeSub (I := I) S bS bR)
      let matW2 : Matrix (∀ i : S, I i) (∀ i : (Finset.univ \ S : Finset K), I i) ℝ :=
        Matrix.of fun bS bR => W2 (mergeSub (I := I) S bS bR)
      have hmat : matB1 * matW1 = matB2 * matW2 := by
        ext a bR; simp only [Matrix.mul_apply, matB1, matB2, matW1, matW2, Matrix.of_apply]
        exact hX S (hPs_mem S hS) a bR
      obtain ⟨MS_mat, hMS_mat⟩ := genInv_linearFactor matB1 matB2 matW1 matW2 hmat
      refine ⟨fun bS bS' => MS_mat bS' bS, fun a bR => ?_⟩
      have he := congrArg (fun M => M a bR) hMS_mat
      simpa only [Matrix.mul_apply, matB1, matB2, matW2, Matrix.of_apply] using he.symm
    have hAnnih := disjoint_premise_factor_zero_gen J B1 B2 r hr_zero Ps hPs_disj hPs_J W2 hFact
    -- Step 5: Assemble `⟨K1, W1⟩ = ⟨K2, W2⟩`!
    have hLHS : (∑ a : T_A, ∑ b : (∀ i : K, I i), p1 a * (∏ i : K, B1 i a (b i)) * W1 b) =
        ∑ a : T_A, p1 a * evalDiag a (fun i => decide (i ∈ M), true) := by
      apply Finset.sum_congr rfl; intro a _
      rw [← hdiag_path a]; dsimp only [evalDiag]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; simp [mul_assoc]
    have hSplitDiag : (∑ a : T_A, p1 a * evalDiag a (fun i => decide (i ∈ M), true)) =
        ∑ a : T_A, ∑ a' : T_A, cMat a a' * evalSt a a' (fun i => decide (i ∈ M ∪ J), true) := by
      have hM_disj_J : Disjoint M J :=
        Finset.disjoint_left.mpr fun i hiM hiJ => by
          rcases Finset.mem_biUnion.mp hiM with ⟨S, hS, hiS⟩
          exact Finset.disjoint_left.mp (hPs_J S hS) hiS hiJ
      have h1 : (∑ a : T_A, p1 a * evalDiag a (fun i => decide (i ∈ M), true)) =
          ∑ a : T_A, ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
            (p1 a * ∏ i : J, B1 i.val a (bJ i)) *
            (∏ i : (Finset.univ \ J : Finset K),
              (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) *
            W2 (mergeSub (I := I) J bJ bR) := by
        apply Finset.sum_congr rfl; intro a _
        dsimp only [evalDiag]
        rw [← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro bJ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bR _
        have hprod :
            (∏ i : K, (if decide (i ∈ M) then B2 i else B1 i) a (mergeSub (I := I) J bJ bR i)) =
            (∏ i : J, B1 i.val a (bJ i)) *
            (∏ i : (Finset.univ \ J : Finset K), (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
          congr 1
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
            have hiNotM : i.val ∉ M := Finset.disjoint_right.mp hM_disj_J i.2
            simp [mergeSub, i.2, hiNotM]
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
        change p1 a * ((∏ i : K, (if decide (i ∈ M) then B2 i else B1 i) a
          (mergeSub (I := I) J bJ bR i)) * W2 (mergeSub (I := I) J bJ bR)) = _
        rw [hprod]; ring
      have h2 : (∑ a : T_A, ∑ a' : T_A, cMat a a' * evalSt a a' (fun i => decide (i ∈ M ∪ J), true)) =
          ∑ a : T_A, ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
            (∑ a' : T_A, cMat a a' * ∏ i : J, B2 i.val a' (bJ i)) *
            (∏ i : (Finset.univ \ J : Finset K),
              (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) *
            W2 (mergeSub (I := I) J bJ bR) := by
        apply Finset.sum_congr rfl; intro a _
        have hinner : ∀ a' : T_A,
            cMat a a' * evalSt a a' (fun i => decide (i ∈ M ∪ J), true) =
            ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
              (cMat a a' * ∏ i : J, B2 i.val a' (bJ i)) *
              (∏ i : (Finset.univ \ J : Finset K),
                (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) *
              W2 (mergeSub (I := I) J bJ bR) := by
          intro a'; dsimp only [evalSt]
          rw [← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro bJ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bR _
          have hprod :
              (∏ i : K, (if decide (i ∈ M ∪ J) then B2 i else B1 i)
                (if i ∈ J then a' else a) (mergeSub (I := I) J bJ bR i)) =
              (∏ i : J, B2 i.val a' (bJ i)) *
              (∏ i : (Finset.univ \ J : Finset K), (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
            congr 1
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              simp [mergeSub, i.2]
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
          change cMat a a' * ((∏ i : K, (if decide (i ∈ M ∪ J) then B2 i else B1 i)
            (if i ∈ J then a' else a) (mergeSub (I := I) J bJ bR i)) * W2 (mergeSub (I := I) J bJ bR)) = _
          rw [hprod]; ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro bJ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro bR _
        simp_rw [Finset.sum_mul]
      rw [h1, h2]
      have hdiff : (∑ a : T_A, ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
            (p1 a * ∏ i : J, B1 i.val a (bJ i)) *
            (∏ i : (Finset.univ \ J : Finset K), (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) *
            W2 (mergeSub (I := I) J bJ bR)) -
          (∑ a : T_A, ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
            (∑ a' : T_A, cMat a a' * ∏ i : J, B2 i.val a' (bJ i)) *
            (∏ i : (Finset.univ \ J : Finset K), (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) *
            W2 (mergeSub (I := I) J bJ bR)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hrew : ∀ a : T_A,
            (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
              (p1 a * ∏ i : J, B1 i.val a (bJ i)) *
              (∏ i : (Finset.univ \ J : Finset K), (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) *
              W2 (mergeSub (I := I) J bJ bR)) -
            (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
              (∑ a' : T_A, cMat a a' * ∏ i : J, B2 i.val a' (bJ i)) *
              (∏ i : (Finset.univ \ J : Finset K), (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) *
              W2 (mergeSub (I := I) J bJ bR)) =
            ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
              r a bJ *
              (∏ i : (Finset.univ \ J : Finset K), (if i.val ∈ M then B2 i.val else B1 i.val) a (bR i)) *
              W2 (mergeSub (I := I) J bJ bR) := fun a => by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro bJ _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro bR _
          dsimp only [r]; ring
        simp_rw [hrew]; exact hAnnih
      linarith
    have hRHS : (∑ a : T_A, ∑ a' : T_A, cMat a a' * evalSt a a' (fun i => decide (i ∈ J), true)) =
        ∑ a' : T_A, ∑ b : (∀ i : K, I i), p2 a' * (∏ i : K, B2 i a' (b i)) * W2 b := by
      have h1 : (∑ a : T_A, ∑ a' : T_A, cMat a a' * evalSt a a' (fun i => decide (i ∈ J), true)) =
          ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
            (A1 * (M_K * C2)) bR bJ * W2 (mergeSub (I := I) J bJ bR) := by
        have hinner : ∀ a a' : T_A,
            cMat a a' * evalSt a a' (fun i => decide (i ∈ J), true) =
            ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
              (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
              (M_K a a' * (p2 a' * ∏ i : J, B2 i.val a' (bJ i))) *
              W2 (mergeSub (I := I) J bJ bR) := by
          intro a a'; dsimp only [evalSt, cMat]
          rw [← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro bJ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bR _
          have hprod :
              (∏ i : K, (if decide (i ∈ J) then B2 i else B1 i)
                (if i ∈ J then a' else a) (mergeSub (I := I) J bJ bR i)) =
              (∏ i : J, B2 i.val a' (bJ i)) *
              (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
            congr 1
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
          change M_K a a' * p2 a' * ((∏ i : K, (if decide (i ∈ J) then B2 i else B1 i)
            (if i ∈ J then a' else a) (mergeSub (I := I) J bJ bR i)) * W2 (mergeSub (I := I) J bJ bR)) = _
          rw [hprod]; ring
        simp_rw [hinner]
        trans (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
            ∑ a : T_A, ∑ a' : T_A,
              (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
              (M_K a a' * (p2 a' * ∏ i : J, B2 i.val a' (bJ i))) *
              W2 (mergeSub (I := I) J bJ bR))
        · rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro bJ _
          conv_lhs => arg 2; ext a'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro bR _
          rw [Finset.sum_comm]
        · apply Finset.sum_congr rfl; intro bJ _
          apply Finset.sum_congr rfl; intro bR _
          simp only [Matrix.mul_apply, A1, C2, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [h1, hMK]
      have hspJ : ∀ bJ bR, (splitPi (I := I) J).symm (bJ, bR) = mergeSub (I := I) J bJ bR := fun _ _ => rfl
      conv_rhs =>
        rw [Finset.sum_comm, ← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type]
      simp_rw [hspJ]
      apply Finset.sum_congr rfl; intro bJ _
      apply Finset.sum_congr rfl; intro bR _
      simp only [Matrix.mul_apply, A2, C2, Matrix.of_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a' _
      have hprod : ∏ i : K, B2 i a' (mergeSub (I := I) J bJ bR i) =
          (∏ i : (Finset.univ \ J : Finset K), B2 i.val a' (bR i)) *
          (∏ i : J, B2 i.val a' (bJ i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ J)]
        congr 1
        · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
        · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
      rw [hprod]; ring
    rw [hLHS, hSplitDiag]
    have hpath_eq : (∑ a : T_A, ∑ a' : T_A, cMat a a' * evalSt a a' (fun i => decide (i ∈ M ∪ J), true)) =
        ∑ a : T_A, ∑ a' : T_A, cMat a a' * evalSt a a' (fun i => decide (i ∈ J), true) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro a' _
      rw [hms_path a a']
    rw [hpath_eq, hRHS]

end MultiSplitLFS

/-! ### Part 4: Semi-Markovian ADMG Lifting of `MultiSplitLFS` & Arbitrary-`L` `CyclicTNGenInv` -/

section ADMGLifting

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def patchL {D : ObsDomain V} (S : Finset V) (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) : ObsAssign D :=
  fun v => if h : v ∈ S then x ⟨v, h⟩ else obs v

private lemma patchL_mem {D : ObsDomain V} {S : Finset V}
    (x : ∀ v : S, D.Dom v.val) (obs : ObsAssign D) {w : V} (hw : w ∈ S) :
    patchL S x obs w = x ⟨w, hw⟩ := by
  simp [patchL, hw]

private lemma patchL_notMem {D : ObsDomain V} {S : Finset V}
    (x : ∀ v : S, D.Dom v.val) (obs : ObsAssign D) {w : V} (hw : w ∉ S) :
    patchL S x obs w = obs w := by
  simp [patchL, hw]

private lemma apply_dep_eq {D : ObsDomain V} {K : Type} {S : Finset K} {I : K → Finset V}
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) {v : V} {j i : S}
    (heq : j = i) (hj : v ∈ I j.val) (hi : v ∈ I i.val) :
    x j ⟨v, hj⟩ = x i ⟨v, hi⟩ := by
  subst heq; rfl

private noncomputable def patchBiUnionL {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (I : K → Finset V)
    (_hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D) : ObsAssign D :=
  fun v =>
    if h : ∃ i : S, v ∈ I i.val then
      let i := Classical.choose h
      x i ⟨v, Classical.choose_spec h⟩
    else obs v

private lemma patchBiUnionL_mem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {I : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D)
    {i : K} (hi : i ∈ S) {v : V} (hv : v ∈ I i) :
    patchBiUnionL S I hdisj x obs v = x ⟨i, hi⟩ ⟨v, hv⟩ := by
  unfold patchBiUnionL
  have hex : ∃ j : S, v ∈ I j.val := ⟨⟨i, hi⟩, hv⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = ⟨i, hi⟩ := by
    by_contra hne
    have hval : (Classical.choose hex).val ≠ i := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ hi hval) hspec hv
  exact apply_dep_eq x heq hspec hv

private lemma patchBiUnionL_notMem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {I : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D)
    {v : V} (hv : v ∉ S.biUnion I) :
    patchBiUnionL S I hdisj x obs v = obs v := by
  unfold patchBiUnionL
  have hno : ¬ ∃ j : S, v ∈ I j.val := by
    rintro ⟨j, hj⟩; exact hv (Finset.mem_biUnion.mpr ⟨j.val, j.2, hj⟩)
  rw [dite_eq_right hno]

private lemma QXY_sum_patchL {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : (∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val),
        M.Q (Finset.univ \ Y) (patchL (Finset.univ \ (X ∪ Y)) x obs) := by
  unfold CausalModel.QXY
  refine Finset.sum_bij (fun o' _ v => o' v.val)
    (fun _ _ => Finset.mem_univ _)
    (fun o₁ ho₁ o₂ ho₂ heq => by
      funext v
      by_cases hv : v ∈ X ∪ Y
      · exact ((Finset.mem_filter.mp ho₁).2 v hv).trans ((Finset.mem_filter.mp ho₂).2 v hv).symm
      · exact congrFun heq ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
    (fun x _ => ⟨patchL (Finset.univ \ (X ∪ Y)) x obs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
        simp [patchL, hv]⟩,
      funext fun v => by simp [patchL, v.2]⟩)
    (fun o' ho' => by
      congr 1; funext v
      by_cases hv : v ∈ Finset.univ \ (X ∪ Y)
      · simp [patchL, hv]
      · simp only [patchL, hv, ↓reduceDIte]
        have hvXY : v ∈ X ∪ Y := by
          by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
        exact (Finset.mem_filter.mp ho').2 v hvXY)

private def equivSubL (D : ObsDomain V) {S₁ S₂ : Finset V} (h : S₁ = S₂) :
    (∀ v : S₁, D.Dom v.val) ≃ (∀ v : S₂, D.Dom v.val) where
  toFun x v := x ⟨v.val, h ▸ v.2⟩
  invFun y v := y ⟨v.val, h.symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma patchL_equivSub {D : ObsDomain V} {S₁ S₂ : Finset V} (h : S₁ = S₂)
    (y : ∀ v : S₂, D.Dom v.val) (obs : ObsAssign D) :
    patchL S₁ ((equivSubL D h).symm y) obs = patchL S₂ y obs := by
  subst h; rfl

private def splitDisjL {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), D.Dom v.val) ≃
      (∀ v : A, D.Dom v.val) × (∀ v : B, D.Dom v.val) where
  toFun x := (fun v => x ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => x ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v := if h : v.val ∈ A then p.1 ⟨v.val, h⟩
                else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left h⟩
  left_inv x := by
    funext v; dsimp only
    by_cases h : v.val ∈ A <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext v; simp [v.2]
    · funext v; have h : v.val ∉ A := Finset.disjoint_right.mp hAB v.2; simp [h]

private lemma patchL_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (obs : ObsAssign D) :
    patchL (A ∪ B) ((splitDisjL hAB).symm (xA, xB)) obs =
      patchL A xA (patchL B xB obs) := by
  funext v
  by_cases hvA : v ∈ A
  · simp [patchL, splitDisjL, hvA]
  · by_cases hvB : v ∈ B
    · simp [patchL, splitDisjL, hvA, hvB]
    · simp [patchL, hvA, hvB]

private noncomputable def splitBiUnionL {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (I : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j)) :
    (∀ v : (S.biUnion I : Finset V), D.Dom v.val) ≃
      (∀ i : S, ∀ v : I i.val, D.Dom v.val) where
  toFun x i v := x ⟨v.val, Finset.mem_biUnion.mpr ⟨i.val, i.2, v.2⟩⟩
  invFun y v :=
    let hex : ∃ i : S, v.val ∈ I i.val := by
      rcases Finset.mem_biUnion.mp v.2 with ⟨i, hi, hv⟩; exact ⟨⟨i, hi⟩, hv⟩
    y (Classical.choose hex) ⟨v.val, Classical.choose_spec hex⟩
  left_inv x := by funext v; rfl
  right_inv y := by
    funext i v
    dsimp only
    have hex : ∃ j : S, v.val ∈ I j.val := ⟨i, v.2⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      have hval : (Classical.choose hex).val ≠ i.val := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ i.2 hval) hspec v.2
    exact apply_dep_eq y heq hspec v.2

private lemma patchL_biUnion {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (I : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (y : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D) :
    patchL (S.biUnion I) ((splitBiUnionL S I hdisj).symm y) obs =
      patchBiUnionL S I hdisj y obs := by
  funext v
  by_cases hv : v ∈ S.biUnion I
  · rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
    rw [patchBiUnionL_mem hdisj y obs hi hvi]
    simp only [patchL, hv, ↓reduceDIte, splitBiUnionL]
    have hex : ∃ j : S, v ∈ I j.val := ⟨⟨i, hi⟩, hvi⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = ⟨i, hi⟩ := by
      by_contra hne
      have hval : (Classical.choose hex).val ≠ i := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ hi hval) hspec hvi
    exact apply_dep_eq y heq hspec hvi
  · rw [patchBiUnionL_notMem hdisj y obs hv]
    simp [patchL, hv]

private lemma Q_biUnion_pairwiseL {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {K : Type} [DecidableEq K]
    (M : CausalModel G D) (S : Finset K) (F : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j))
    (hlat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → NoCrossLatent G (F i) (F j))
    (obs : ObsAssign D) :
    M.Q (S.biUnion F) obs = ∏ i ∈ S, M.Q (F i) obs := by
  induction S using Finset.induction_on with
  | empty => simp [M.Q_empty]
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hd : Disjoint (F a) (S.biUnion F) :=
      Finset.disjoint_left.mpr fun v hva hvS => by
        rcases Finset.mem_biUnion.mp hvS with ⟨j, hj, hvj⟩
        exact Finset.disjoint_left.mp
          (hdisj a (Finset.mem_insert_self a S) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj)))
          hva hvj
    have hl : NoCrossLatent G (F a) (S.biUnion F) := by
      rintro u ⟨⟨v, hv, huv⟩, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨j, hj, hwj⟩
      exact hlat a (Finset.mem_insert_self a S) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj)) u ⟨⟨v, hv, huv⟩, w, hwj, huw⟩
    rw [M.Q_union_of_no_cross_confounder hd hl obs]
    congr 1
    exact ih (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi j hj => hlat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))

private lemma Q_dep_interL {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {F Msum R : Finset V}
    (hdep : (F ∪ paSet G F) ∩ Msum ⊆ R)
    {o₁ o₂ : ObsAssign D}
    (hag : ∀ v ∈ R ∪ (Finset.univ \ Msum), o₁ v = o₂ v) :
    M.Q F o₁ = M.Q F o₂ := by
  apply M.Q_depends_on_set_and_pa F
  · intro v hv
    by_cases hvm : v ∈ Msum
    · exact hag v (Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hv, hvm⟩)))
    · exact hag v (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvm⟩))
  · intro v hv w hdir
    by_cases hwm : w ∈ Msum
    · have hwpa : w ∈ paSet G F := Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨v, hv, hdir⟩⟩
      exact hag w (Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hwpa, hwm⟩)))
    · exact hag w (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwm⟩))

private lemma sdiff_sdiff_union_complL {A B : Finset V} (hBA : B ⊆ A) :
    Finset.univ \ ((A \ B) ∪ (Finset.univ \ A)) = B := by
  ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_and,
    not_not]
  constructor
  · rintro ⟨h1, hvA⟩; exact h1 hvA
  · intro hvB; exact ⟨fun _ => hvB, hBA hvB⟩

/-- **HEADLINE THEOREM 4 — General Semi-Markovian ADMG Multi-Split + LFS Rule
(`admgMultiSplitLFS_PGIdentifiable`):** -/
theorem admgMultiSplitLFS_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset V} {F I D_anc : K → Finset V}
    (J : Finset K) (ℱ : Finset (Finset K))
    (_hX_sub : X_T ⊆ P_T)
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i : K, Disjoint F_A (F i))
    (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j : K, i ≠ j → Disjoint (F i) (F j))
    (hF_FW : ∀ i : K, Disjoint (F i) F_W)
    (hlat_FA_F : ∀ i : K, NoCrossLatent G F_A (F i))
    (hlat_FA_FW : NoCrossLatent G F_A F_W)
    (hlat_F_F : ∀ i j : K, i ≠ j → NoCrossLatent G (F i) (F j))
    (hlat_F_FW : ∀ i : K, NoCrossLatent G (F i) F_W)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i : K, Disjoint I_A (I i))
    (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j : K, i ≠ j → Disjoint (I i) (I j))
    (hI_IW : ∀ i : K, Disjoint (I i) I_W)
    (hIA_sub_PK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (hI_sub_PS : ∀ i : K, I i ⊆ F i ∪ F_W)
    (hIW_sub_FW : I_W ⊆ F_W)
    (hD_sub : ∀ i : K, D_anc i ⊆ I_A)
    (hdep_FA : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_Fi : ∀ i : K, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i)
    (hdep_FW : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hK_id : PGIdentifiable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A)
      (Finset.univ \ (F_A ∪ Finset.univ.biUnion F)))
    (hX_id : ∀ S ∈ ℱ, PGIdentifiable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
      (Finset.univ \ (S.biUnion F ∪ F_W)))
    (hpath : MultiSplitLFSPath D_anc J ℱ) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  set Fall : Finset V := Finset.univ.biUnion F
  set Iall : Finset V := Finset.univ.biUnion I
  set Msum : Finset V := P_T \ X_T
  have hdep_Fi_full : ∀ i : K, (F i ∪ paSet G (F i)) ∩ Msum ⊆ I_A ∪ I i := fun i =>
    (hdep_Fi i).trans (Finset.union_subset_union (hD_sub i) le_rfl)
  have hFA_disj_Fall : Disjoint F_A Fall :=
    Finset.disjoint_left.mpr fun v hvA hvF => by
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hFA_F i) hvA hvi
  have hFall_disj_FW : Disjoint Fall F_W :=
    Finset.disjoint_left.mpr fun v hvF hvW => by
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
  have hIA_disj_Iall : Disjoint I_A Iall :=
    Finset.disjoint_left.mpr fun v hvA hvI => by
      rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
  have hIall_disj_IW : Disjoint Iall I_W :=
    Finset.disjoint_left.mpr fun v hvI hvW => by
      rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
  have hIA_sub_M : I_A ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIall_sub_M : Iall ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hI_sub_M : ∀ i : K, I i ⊆ Msum := fun i =>
    (Finset.subset_biUnion_of_mem I (Finset.mem_univ i)).trans hIall_sub_M
  have hIW_sub_M : I_W ⊆ Msum := by rw [← hI_part]; exact Finset.subset_union_right
  have hII_disj' : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K),
      i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
  have hQ_PK : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) o,
      M'.Q (F_A ∪ Fall) o = M'.Q F_A o * ∏ i : K, M'.Q (F i) o := by
    intro Dom M' o
    have hl : NoCrossLatent G F_A Fall := by
      rintro u ⟨hA, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨i, _, hwi⟩
      exact hlat_FA_F i u ⟨hA, w, hwi, huw⟩
    rw [M'.Q_union_of_no_cross_confounder hFA_disj_Fall hl o,
      Q_biUnion_pairwiseL M' Finset.univ F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h) o]
  have hQ_PT : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) o,
      M'.Q P_T o = M'.Q F_A o * (∏ i : K, M'.Q (F i) o) * M'.Q F_W o := by
    intro Dom M' o
    have hl : NoCrossLatent G (F_A ∪ Fall) F_W := by
      rintro u ⟨⟨a, ha, hua⟩, hw⟩
      rcases Finset.mem_union.mp ha with hA | hF
      · exact hlat_FA_FW u ⟨⟨a, hA, hua⟩, hw⟩
      · rcases Finset.mem_biUnion.mp hF with ⟨i, _, hi⟩
        exact hlat_F_FW i u ⟨⟨a, hi, hua⟩, hw⟩
    rw [← hF_part, M'.Q_union_of_no_cross_confounder
      (Finset.disjoint_union_left.mpr ⟨hFA_FW, hFall_disj_FW⟩) hl o, hQ_PK]
  have hQ_PS : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) (S : Finset K) o,
      M'.Q (S.biUnion F ∪ F_W) o = (∏ i ∈ S, M'.Q (F i) o) * M'.Q F_W o := by
    intro Dom M' S o
    have hd : Disjoint (S.biUnion F) F_W :=
      Finset.disjoint_left.mpr fun v hvS hvW => by
        rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
        exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
    have hl : NoCrossLatent G (S.biUnion F) F_W := by
      rintro u ⟨⟨v, hv, huv⟩, hw⟩
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact hlat_F_FW i u ⟨⟨v, hvi, huv⟩, hw⟩
    rw [M'.Q_union_of_no_cross_confounder hd hl o,
      Q_biUnion_pairwiseL M' S F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h) o]
  -- Lift `D_anc` to `D_sub : K → Finset I_A` and lift `MultiSplitLFSPath`!
  let D_sub : K → Finset {v : V // v ∈ I_A} := fun i =>
    Finset.univ.filter (fun v : {v : V // v ∈ I_A} => v.val ∈ D_anc i)
  have hpath_sub : MultiSplitLFSPath D_sub J ℱ := by
    rcases hpath with ⟨w₀, Ps, hw0, hPsm, hPsd, hPsJ, hDiag, hSplit⟩
    refine ⟨w₀, Ps, hw0, hPsm, hPsd, hPsJ, hDiag, ?_⟩
    have hlift : ∀ {st₁ st₂}, Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ) st₁ st₂ →
        Relation.ReflTransGen (MultiSplitSwapStep D_sub J ℱ) st₁ st₂ := by
      intro st₁ st₂ hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rcases hst with ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
        refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, hvi⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, hvj⟩
        exact Finset.disjoint_left.mp hcompat
          (Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp hvi).2⟩)
          (Finset.mem_biUnion.mpr ⟨j, hj, (Finset.mem_filter.mp hvj).2⟩)
    exact hlift hSplit
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  let T_A := ∀ v : I_A, Dom.Dom v.val
  let T_I : K → Type := fun i => ∀ v : I i, Dom.Dom v.val
  let T_W := ∀ v : I_W, Dom.Dom v.val
  let patchI : (∀ i : K, T_I i) → ObsAssign Dom → ObsAssign Dom := fun b o =>
    patchBiUnionL Finset.univ I hII_disj' (fun i => b i.val) o
  let p_fn : CausalModel G Dom → T_A → ℝ := fun M' a => M'.Q F_A (patchL I_A a obs)
  let B_fn : CausalModel G Dom → ∀ i : K, T_A → T_I i → ℝ := fun M' i a bi =>
    M'.Q (F i) (patchL I_A a (patchL (I i) bi obs))
  let W_fn : CausalModel G Dom → (∀ i : K, T_I i) → ℝ := fun M' b =>
    ∑ xw : T_W, M'.Q F_W (patchL I_W xw (patchI b obs))
  have hB_dep : ∀ (M' : CausalModel G Dom) (i : K) (a₁ a₂ : T_A),
      (∀ r ∈ D_sub i, a₁ r = a₂ r) → ∀ bi, B_fn M' i a₁ bi = B_fn M' i a₂ bi := by
    intro M' i a₁ a₂ hag bi
    apply Q_dep_interL M' (hdep_Fi i); intro v hv
    rcases Finset.mem_union.mp hv with hvDI | hvOut
    · rcases Finset.mem_union.mp hvDI with hvD | hvI
      · have hvIA : v ∈ I_A := hD_sub i hvD
        simp only [patchL, hvIA, ↓reduceDIte]
        exact hag ⟨v, hvIA⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD⟩)
      · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvI
        simp [patchL, hvNotA, hvI]
    · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
      have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
      simp [patchL, hvNotA]
  have hK_sem := hK_id Dom M₁ M₂ hpos₁ hpos₂ heq
  have hK_eq : ∀ b : (∀ i : K, T_I i),
      ∑ a : T_A, p_fn M₁ a * (∏ i : K, B_fn M₁ i a (b i)) =
      ∑ a : T_A, p_fn M₂ a * (∏ i : K, B_fn M₂ i a (b i)) := by
    intro b
    have hK_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) (patchI b obs) =
        ∑ a : T_A, p_fn M' a * (∏ i : K, B_fn M' i a (b i)) := by
      intro M'
      rw [QXY_sum_patchL]
      have hset1 : Finset.univ \ (((F_A ∪ Fall) \ I_A) ∪ (Finset.univ \ (F_A ∪ Fall))) = I_A :=
        sdiff_sdiff_union_complL hIA_sub_PK
      have hset2 : Finset.univ \ (Finset.univ \ (F_A ∪ Fall)) = F_A ∪ Fall := by ext v; simp
      rw [hset2, ← Equiv.sum_comp (equivSubL Dom hset1).symm]
      apply Finset.sum_congr rfl; intro a _
      rw [patchL_equivSub hset1, hQ_PK]
      have hA_e : M'.Q F_A (patchL I_A a (patchI b obs)) = p_fn M' a := by
        apply Q_dep_interL M' hdep_FA; intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvOut
        · simp [patchL, hvA]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchL, hvNotA, patchI, patchBiUnionL_notMem _ _ _ hvNotI]
      have hB_e : ∀ i : K, M'.Q (F i) (patchL I_A a (patchI b obs)) = B_fn M' i a (b i) := by
        intro i; apply Q_dep_interL M' (hdep_Fi_full i); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · simp [patchL, hvA]
          · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
            rw [patchL_notMem _ _ hvNotA]; simp only [patchL, hvNotA, hvIi, ↓reduceDIte]
            exact patchBiUnionL_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvIi
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchL, hvNotA, hvNotIi, patchI, patchBiUnionL_notMem _ _ _ hvNotI]
      rw [hA_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hK_eval M₁, ← hK_eval M₂]
    exact hK_sem (patchI b obs)
  have hX_eq : ∀ S ∈ ℱ, ∀ (a : T_A) (bR : ∀ i : (Finset.univ \ S : Finset K), T_I i),
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₁ i.val a (bS i)) * W_fn M₁ (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₂ i.val a (bS i)) * W_fn M₂ (mergeSub S bS bR) := by
    intro S hS a bR
    have hX_sem := hX_id S hS Dom M₁ M₂ hpos₁ hpos₂ heq
    have hS_disj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    have hR_disj' : ∀ i ∈ (Finset.univ \ S : Finset K), ∀ j ∈ (Finset.univ \ S : Finset K),
        i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    let o0 : ObsAssign Dom := patchL I_A a (patchBiUnionL (Finset.univ \ S) I hR_disj' bR obs)
    have hX_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (Finset.univ \ (S.biUnion F ∪ F_W)) o0 =
        ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M' i.val a (bS i)) * W_fn M' (mergeSub S bS bR) := by
      intro M'
      rw [QXY_sum_patchL]
      have hSI_sub : S.biUnion I ∪ I_W ⊆ S.biUnion F ∪ F_W := by
        refine Finset.union_subset (Finset.biUnion_subset.mpr fun i hi => ?_)
          (hIW_sub_FW.trans Finset.subset_union_right)
        exact (hI_sub_PS i).trans (Finset.union_subset_union (Finset.subset_biUnion_of_mem F hi) le_rfl)
      have hset1 : Finset.univ \ (((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∪
          (Finset.univ \ (S.biUnion F ∪ F_W))) = S.biUnion I ∪ I_W :=
        sdiff_sdiff_union_complL hSI_sub
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion F ∪ F_W)) = S.biUnion F ∪ F_W := by ext v; simp
      have hd_SI_IW : Disjoint (S.biUnion I) I_W :=
        Finset.disjoint_left.mpr fun v hvS hvW => by
          rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
          exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
      rw [hset2, ← Equiv.sum_comp (equivSubL Dom hset1).symm,
        ← Equiv.sum_comp (splitDisjL hd_SI_IW).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitBiUnionL S I hS_disj').symm]
      apply Finset.sum_congr rfl; intro bS _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xw _
      rw [patchL_equivSub hset1, patchL_union hd_SI_IW, patchL_biUnion S I hS_disj', hQ_PS,
        ← Finset.prod_coe_sort]
      have hB_e : ∀ i : S,
          M'.Q (F i.val) (patchBiUnionL S I hS_disj' bS (patchL I_W xw o0)) =
          B_fn M' i.val a (bS i) := by
        intro i; apply Q_dep_interL M' (hdep_Fi_full i.val); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
              exact Finset.disjoint_left.mp (hIA_I j) hvA hj
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp hIA_IW hvA
            rw [patchBiUnionL_notMem _ _ _ hvNotSI, patchL_notMem _ _ hvNotIW]
            simp [o0, patchL, hvA]
          · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i.val) hvIi
            rw [patchBiUnionL_mem hS_disj' bS _ i.2 hvIi]
            simp [patchL, hvNotA, hvIi]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIi : v ∉ I i.val := fun h => hvNotM (hI_sub_M i.val h)
          rw [patchBiUnionL_notMem _ _ _ hvNotSI, patchL_notMem _ _ hvNotIW]
          simp [o0, patchL, hvNotA, hvNotIi, patchBiUnionL_notMem _ _ _ hvNotRI]
      have hW_e :
          M'.Q F_W (patchBiUnionL S I hS_disj' bS (patchL I_W xw o0)) =
          M'.Q F_W (patchL I_W xw (patchI (mergeSub S bS bR) obs)) := by
        apply Q_dep_interL M' hdep_FW; intro v hv
        rcases Finset.mem_union.mp hv with hvIW | hvOut
        · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
          · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
            have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
            rw [patchL_notMem _ _ hvNotIW]
            dsimp only [patchI]
            rw [patchBiUnionL_mem hII_disj' _ obs (Finset.mem_univ i) hvi]
            by_cases hiS : i ∈ S
            · rw [patchBiUnionL_mem hS_disj' bS _ hiS hvi]; simp [mergeSub, hiS]
            · have hvNotSI : v ∉ S.biUnion I := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, hjS, hvj⟩
                have hne : j ≠ i := fun h => hiS (h ▸ hjS)
                exact Finset.disjoint_left.mp (hI_I j i hne) hvj hvi
              rw [patchBiUnionL_notMem _ _ _ hvNotSI, patchL_notMem _ _ hvNotIW]
              simp only [o0, patchL, hvNotA, ↓reduceDIte]
              have hiR : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
              rw [patchBiUnionL_mem hR_disj' bR obs hiR hvi]; simp [mergeSub, hiS]
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩
              exact Finset.disjoint_left.mp (hI_IW j) hvj hvIW'
            rw [patchBiUnionL_notMem _ _ _ hvNotSI]
            simp [patchL, hvIW']
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIall : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          rw [patchBiUnionL_notMem _ _ _ hvNotSI, patchL_notMem _ _ hvNotIW]
          simp [o0, patchL, hvNotA, hvNotIW, patchI, patchBiUnionL_notMem _ _ _ hvNotRI,
            patchBiUnionL_notMem _ _ _ hvNotIall]
      rw [hW_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hX_eval M₁, ← hX_eval M₂]; exact hX_sem o0
  have hT_eval : ∀ (M' : CausalModel G Dom),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ a : T_A, ∑ b : (∀ i : K, T_I i), p_fn M' a * (∏ i : K, B_fn M' i a (b i)) * W_fn M' b := by
    intro M'
    rw [QXY_sum_patchL]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I_A ∪ Iall ∪ I_W := by
      rw [hI_part]; ext v
      simp only [Msum, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]
      tauto
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    have hd_AI_W : Disjoint (I_A ∪ Iall) I_W :=
      Finset.disjoint_union_left.mpr ⟨hIA_IW, hIall_disj_IW⟩
    rw [hset2, ← Equiv.sum_comp (equivSubL Dom hset1).symm,
      ← Equiv.sum_comp (splitDisjL hd_AI_W).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjL hIA_disj_Iall).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp (splitBiUnionL Finset.univ I hII_disj').symm]
    -- Reindex `∑ b : (∀ i : Finset.univ, T_I i.val)` to `∑ b : (∀ i : K, T_I i)`!
    let eU : (∀ i : K, T_I i) ≃ (∀ i : (Finset.univ : Finset K), T_I i.val) :=
      { toFun := fun b i => b i.val
        invFun := fun b i => b ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eU]
    apply Finset.sum_congr rfl; intro b _
    dsimp only [W_fn]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xw _
    rw [patchL_equivSub hset1, patchL_union hd_AI_W, patchL_union hIA_disj_Iall,
      patchL_biUnion Finset.univ I hII_disj', hQ_PT]
    have hA_e : M'.Q F_A (patchL I_A a (patchBiUnionL Finset.univ I hII_disj' (eU b) (patchL I_W xw obs))) =
        p_fn M' a := by
      apply Q_dep_interL M' hdep_FA; intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvOut
      · simp [patchL, hvA]
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchL, hvNotA, hvNotW, patchBiUnionL_notMem _ _ _ hvNotI]
    have hB_e : ∀ i : K,
        M'.Q (F i) (patchL I_A a (patchBiUnionL Finset.univ I hII_disj' (eU b) (patchL I_W xw obs))) =
        B_fn M' i a (b i) := by
      intro i; apply Q_dep_interL M' (hdep_Fi_full i); intro v hv
      rcases Finset.mem_union.mp hv with hvAI | hvOut
      · rcases Finset.mem_union.mp hvAI with hvA | hvIi
        · simp [patchL, hvA]
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
          rw [patchL_notMem _ _ hvNotA]; simp only [patchL, hvNotA, hvIi, ↓reduceDIte]
          exact patchBiUnionL_mem hII_disj' (eU b) _ (Finset.mem_univ i) hvIi
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchL, hvNotA, hvNotIi, hvNotW, patchBiUnionL_notMem _ _ _ hvNotI]
    have hW_e :
        M'.Q F_W (patchL I_A a (patchBiUnionL Finset.univ I hII_disj' (eU b) (patchL I_W xw obs))) =
        M'.Q F_W (patchL I_W xw (patchI b obs)) := by
      apply Q_dep_interL M' hdep_FW; intro v hv
      rcases Finset.mem_union.mp hv with hvIW | hvOut
      · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
        · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
          have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
          have hvNotW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
          rw [patchL_notMem _ _ hvNotA, patchL_notMem _ _ hvNotW]
          rw [patchBiUnionL_mem hII_disj' (eU b) _ (Finset.mem_univ i) hvi]
          exact (patchBiUnionL_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvi).symm
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp hIA_IW hvIW'
          have hvNotI : v ∉ Iall := Finset.disjoint_right.mp hIall_disj_IW hvIW'
          rw [patchL_notMem _ _ hvNotA, patchBiUnionL_notMem _ _ _ hvNotI]
          simp [patchL, hvIW']
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchL, hvNotA, hvNotW, patchI, patchBiUnionL_notMem _ _ _ hvNotI]
    rw [hA_e, hW_e]; congr 2; apply Finset.prod_congr rfl; intro i _; exact hB_e i
  rw [hT_eval M₁, hT_eval M₂]
  exact tensorMultiSplitLFS_eq D_sub J ℱ (p_fn M₁) (p_fn M₂) (B_fn M₁) (B_fn M₂)
    (hB_dep M₁) (hB_dep M₂) (W_fn M₁) (W_fn M₂) hK_eq hX_eq hpath_sub

/-! #### Arbitrary-`L` Semi-Markovian ADMG Cyclic `TNGenInv` Engine -/

/-- Factor-block set of the contiguous cyclic arc starting at `r : Fin (L + 1)` of length `len`. -/
def cyclicArcF {L : ℕ} (F : Fin (L + 1) → Finset V) (r : Fin (L + 1)) (len : ℕ) : Finset V :=
  ((Finset.range len).image (fun t => r + finNat L t)).biUnion F

/-- Internal summed-variable set of the contiguous cyclic arc starting at `r` of length `len`. -/
def cyclicArcI {L : ℕ} (I : Fin (L + 1) → Finset V) (r : Fin (L + 1)) (len : ℕ) : Finset V :=
  ((Finset.range (len - 1)).image (fun t => r + finNat L (t + 1))).biUnion I

private lemma fin_add_nat_inj {L : ℕ} (r : Fin (L + 1)) {a b : ℕ}
    (ha : a < L + 1) (hb : b < L + 1)
    (heq : r + finNat L a = r + finNat L b) : a = b := by
  have h1 : finNat L a = finNat L b := add_left_cancel heq
  have h2 : (finNat L a).val = (finNat L b).val := congrArg Fin.val h1
  rwa [finNat_val_of_lt ha, finNat_val_of_lt hb] at h2

/-- **HEADLINE THEOREM 5 — Arbitrary-`L` Semi-Markovian ADMG Cyclic 3-Rule Monomial `TNGenInv` Rule
(`admgCyclicTNGenInv_PGIdentifiable`):**
For **ANY** finite semi-Markovian ADMG `G`, **ANY** `L ≥ 1` (cycle length `L + 1 ≥ 2`), ANY `L + 1`
pairwise disjoint, pairwise `NoCrossLatent` factor blocks `F : Fin (L + 1) → Finset V` (allowing
arbitrary internal bidirected confounders inside every block!), ANY `L + 1` pairwise disjoint
interface blocks `I : Fin (L + 1) → Finset V`, and ANY finite set of identifiable contiguous arcs
`𝒜` (`1 ≤ len ≤ L`) deriving `cycleWord L 0 (L + 1)` in `QuiverTNGenInvDerivable`:
`Q(X_T, univ \ P_T)` is unconditionally `PGIdentifiable` over ALL finite domains! -/
theorem admgCyclicTNGenInv_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {L : ℕ} (hL : 1 ≤ L)
    {X_T P_T : Finset V} (F I : Fin (L + 1) → Finset V)
    (_hX_sub : X_T ⊆ P_T)
    (hFp : Finset.univ.biUnion F = P_T)
    (hFdisj : ∀ r s : Fin (L + 1), r ≠ s → Disjoint (F r) (F s))
    (hFlat : ∀ r s : Fin (L + 1), r ≠ s → NoCrossLatent G (F r) (F s))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hIdisj : ∀ r s : Fin (L + 1), r ≠ s → Disjoint (I r) (I s))
    (hIsub : ∀ r : Fin (L + 1), I (r + 1) ⊆ F r ∪ F (r + 1))
    (hDep : ∀ r : Fin (L + 1), (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (𝒜 : Finset (Fin (L + 1) × ℕ))
    (h𝒜_bounds : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (h𝒜_id : ∀ a ∈ 𝒜, PGIdentifiable G 𝒟 (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)
      (Finset.univ \ cyclicArcF F a.1 a.2))
    (hDeriv : QuiverTNGenInvDerivable
      { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1))) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  let T : Fin (L + 1) → Type := fun r => ∀ v : I r, Dom.Dom v.val
  let Tot := Σ r : Fin (L + 1), T r
  let mat : CausalModel G Dom → ∀ r : Fin (L + 1), Matrix (T r) (T (r + 1)) ℝ :=
    fun M r x y => M.Q (F r) (patchL (I r) x (patchL (I (r + 1)) y obs))
  let embM : CausalModel G Dom → Fin (L + 1) → Matrix Tot Tot ℝ := fun M r =>
    Matrix.of fun p q =>
      if h1 : p.1 = r then
        if h2 : q.1 = r + 1 then
          mat M r (cast (congrArg T h1) p.2) (cast (congrArg T h2) q.2)
        else 0
      else 0
  have hI_sub_W : ∀ r : Fin (L + 1), I r ⊆ P_T \ X_T := fun r =>
    hIp ▸ Finset.subset_biUnion_of_mem I (Finset.mem_univ r)
  have hr_ne_succ : ∀ r : Fin (L + 1), r ≠ r + 1 := fun r h => by
    have h0 : (0 : Fin (L + 1)) = 1 := by
      have := congrArg (fun x => x - r) h
      simpa using this
    have hval := congrArg Fin.val h0
    have h1val : (1 : Fin (L + 1)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1)]
    rw [Fin.val_zero, h1val] at hval
    exact Nat.zero_ne_one hval
  have hmat_eq : ∀ (M : CausalModel G Dom) (r : Fin (L + 1)) (x : T r) (y : T (r + 1))
      (o' : ObsAssign Dom),
      (∀ w (hw : w ∈ I r), o' w = x ⟨w, hw⟩) →
      (∀ w (hw : w ∈ I (r + 1)), o' w = y ⟨w, hw⟩) →
      (∀ w ∉ P_T \ X_T, o' w = obs w) →
      M.Q (F r) o' = mat M r x y := by
    intro M r x y o' hx hy hout
    apply Q_dep_interL M (hDep r)
    intro w hw
    rcases Finset.mem_union.mp hw with hIr | hOut
    · rcases Finset.mem_union.mp hIr with h1 | h2
      · rw [hx w h1, patchL_mem x _ h1]
      · have hnot1 : w ∉ I r := Finset.disjoint_right.mp (hIdisj r (r + 1) (hr_ne_succ r)) h2
        rw [hy w h2, patchL_notMem x _ hnot1, patchL_mem y _ h2]
    · have hwNotW : w ∉ P_T \ X_T := (Finset.mem_sdiff.mp hOut).2
      have hnot1 : w ∉ I r := fun h => hwNotW (hI_sub_W r h)
      have hnot2 : w ∉ I (r + 1) := fun h => hwNotW (hI_sub_W (r + 1) h)
      rw [hout w hwNotW, patchL_notMem x _ hnot1, patchL_notMem y _ hnot2]
  -- Key evaluation lemma for `evalWord (embM M) (cycleWord L r len)` for `1 ≤ len ≤ L`!
  have hword_arc : ∀ (M : CausalModel G Dom) (r : Fin (L + 1)) (len : ℕ),
      1 ≤ len → len ≤ L → ∀ (p q : Tot),
      evalWord (embM M) (cycleWord L r len) p q =
        if h1 : p.1 = r then
          if h2 : q.1 = r + finNat L len then
            M.QXY (cyclicArcF F r len \ cyclicArcI I r len) (Finset.univ \ cyclicArcF F r len)
              (patchL (I r) (cast (congrArg T h1) p.2)
                (patchL (I (r + finNat L len)) (cast (congrArg T h2) q.2) obs))
          else 0
        else 0 := by
    intro M r len hlen1 hlenL
    induction len with
    | zero => omega
    | succ len ih =>
      intro p q
      cases len with
      | zero =>
        have hcw : cycleWord L r 1 = [r] := by simp [cycleWord, finNat_zero]
        have hF1 : cyclicArcF F r 1 = F r := by simp [cyclicArcF, finNat_zero]
        have hI1 : cyclicArcI I r 1 = ∅ := by simp [cyclicArcI]
        rw [hcw, evalWord, List.map_singleton, List.prod_singleton]
        dsimp only [embM, Matrix.of_apply]
        by_cases h1 : p.1 = r
        · simp only [h1, ↓reduceDIte]
          have h1eq : r + finNat L 1 = r + 1 := by rw [finNat_one]
          by_cases h2 : q.1 = r + 1
          · have h2' : q.1 = r + finNat L 1 := h2.trans h1eq.symm
            rw [dite_eq_left h2, dite_eq_left h2', hF1, hI1, Finset.sdiff_empty]
            rw [QXY_sum_patchL]
            have hset1 : Finset.univ \ (F r ∪ (Finset.univ \ F r)) = ∅ := by ext v; simp
            have hset2 : Finset.univ \ (Finset.univ \ F r) = F r := by ext v; simp
            rw [hset2, ← Equiv.sum_comp (equivSubL Dom hset1).symm]
            have huniq : (Finset.univ : Finset (∀ v : (∅ : Finset V), Dom.Dom v.val)) =
                {fun v => False.elim (Finset.notMem_empty v.val v.2)} := by
              ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              funext v; exact False.elim (Finset.notMem_empty v.val v.2)
            rw [huniq, Finset.sum_singleton, patchL_equivSub hset1]
            have hpat0 : ∀ o : ObsAssign Dom,
                patchL (∅ : Finset V) (fun v => False.elim (Finset.notMem_empty v.val v.2)) o = o := fun o => by
              funext v; simp [patchL]
            rw [hpat0]
            have hcast : ∀ (heq : r + finNat L 1 = r + 1),
                patchL (I (r + finNat L 1)) (cast (congrArg T h2') q.2) obs =
                patchL (I (r + 1)) (cast (congrArg T h2) q.2) obs := fun heq => by
              cases heq; rfl
            rw [hcast h1eq]
          · have h2' : ¬ (q.1 = r + finNat L 1) := fun h => h2 (h.trans h1eq)
            simp [h2, h2']
        · simp [h1]
      | succ k =>
        set m := k + 1
        have hm1 : 1 ≤ m := Nat.succ_pos k
        have hmL : m ≤ L := by omega
        have hm_lt : m < L + 1 := by omega
        have hstep_word : cycleWord L r (m + 1) = cycleWord L r m ++ [r + finNat L m] := rfl
        rw [hstep_word, evalWord_append, evalWord_singleton, Matrix.mul_apply]
        have hsum_z : (∑ z : Tot, evalWord (embM M) (cycleWord L r m) p z *
            embM M (r + finNat L m) z q) =
            ∑ xm : T (r + finNat L m),
              evalWord (embM M) (cycleWord L r m) p ⟨r + finNat L m, xm⟩ *
              embM M (r + finNat L m) ⟨r + finNat L m, xm⟩ q := by
          rw [Fintype.sum_sigma]
          rw [Finset.sum_eq_single (r + finNat L m)]
          · intro s _ hsne
            apply Finset.sum_eq_zero; intro xs _
            simp [embM, hsne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_z]
        have hrm1 : (r + finNat L m) + 1 = r + finNat L (m + 1) := by
          rw [finNat_succ L m, add_assoc]
        by_cases h1 : p.1 = r
        · by_cases h2 : q.1 = r + finNat L (m + 1)
          · simp only [h1, h2, ↓reduceDIte]
            have h2' : q.1 = (r + finNat L m) + 1 := h2.trans hrm1.symm
            have hblk_notMem : r + finNat L m ∉ (Finset.range m).image (fun t => r + finNat L t) := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
              have ht_lt : t < m := Finset.mem_range.mp ht
              have := fin_add_nat_inj r (by omega) hm_lt hteq
              omega
            have hF_split : cyclicArcF F r (m + 1) = F (r + finNat L m) ∪ cyclicArcF F r m := by
              unfold cyclicArcF
              rw [Finset.range_add_one, Finset.image_insert, Finset.biUnion_insert]
            have hF_disj_step : Disjoint (F (r + finNat L m)) (cyclicArcF F r m) :=
              Finset.disjoint_left.mpr fun v hv1 hv2 => by
                rcases Finset.mem_biUnion.mp hv2 with ⟨s, hs, hvs⟩
                have hne : r + finNat L m ≠ s := fun h => hblk_notMem (h ▸ hs)
                exact Finset.disjoint_left.mp (hFdisj _ _ hne) hv1 hvs
            have hF_lat_step : NoCrossLatent G (F (r + finNat L m)) (cyclicArcF F r m) := by
              rintro u ⟨h1u, w, hw, huw⟩
              rcases Finset.mem_biUnion.mp hw with ⟨s, hs, hws⟩
              have hne : r + finNat L m ≠ s := fun h => hblk_notMem (h ▸ hs)
              exact hFlat _ _ hne u ⟨h1u, w, hws, huw⟩
            have hI_split : cyclicArcI I r (m + 1) = I (r + finNat L m) ∪ cyclicArcI I r m := by
              unfold cyclicArcI
              have hsub1 : m + 1 - 1 = (m - 1) + 1 := by omega
              rw [hsub1, Finset.range_add_one, Finset.image_insert, Finset.biUnion_insert]
              have hm_eq : m - 1 + 1 = m := by omega
              rw [hm_eq]
            have hI_disj_step : Disjoint (I (r + finNat L m)) (cyclicArcI I r m) :=
              Finset.disjoint_left.mpr fun v hv1 hv2 => by
                rcases Finset.mem_biUnion.mp hv2 with ⟨s, hs, hvs⟩
                rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
                have ht_lt : t < m - 1 := Finset.mem_range.mp ht
                have hne : r + finNat L m ≠ r + finNat L (t + 1) := fun h => by
                  have := fin_add_nat_inj r hm_lt (by omega) h; omega
                exact Finset.disjoint_left.mp (hIdisj _ _ hne) hv1 hvs
            have hI_sub_F : ∀ s : ℕ, 1 ≤ s → s ≤ L → cyclicArcI I r s ⊆ cyclicArcF F r s := by
              intro s hs1 hsL
              refine Finset.biUnion_subset.mpr fun idx hidx => ?_
              rcases Finset.mem_image.mp hidx with ⟨t, ht, rfl⟩
              have ht_lt : t < s - 1 := Finset.mem_range.mp ht
              have hstep_sub : I (r + finNat L (t + 1)) ⊆
                  F (r + finNat L t) ∪ F (r + finNat L (t + 1)) := by
                have heq : r + finNat L (t + 1) = (r + finNat L t) + 1 := by
                  rw [finNat_succ, add_assoc]
                rw [heq]; exact hIsub (r + finNat L t)
              refine hstep_sub.trans (Finset.union_subset ?_ ?_)
              · exact Finset.subset_biUnion_of_mem F (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
              · exact Finset.subset_biUnion_of_mem F (Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩)
            symm
            rw [QXY_sum_patchL]
            have hset1 : Finset.univ \ ((cyclicArcF F r (m + 1) \ cyclicArcI I r (m + 1)) ∪
                (Finset.univ \ cyclicArcF F r (m + 1))) = cyclicArcI I r (m + 1) :=
              sdiff_sdiff_union_complL (hI_sub_F (m + 1) (by omega) hlenL)
            have hset2 : Finset.univ \ (Finset.univ \ cyclicArcF F r (m + 1)) = cyclicArcF F r (m + 1) := by
              ext v; simp
            rw [hset2, ← Equiv.sum_comp (equivSubL Dom (hset1.trans hI_split)).symm,
              ← Equiv.sum_comp (splitDisjL hI_disj_step).symm, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro xm _
            rw [ih hm1 hmL p ⟨r + finNat L m, xm⟩]
            simp only [h1, ↓reduceDIte]
            dsimp only [embM, Matrix.of_apply]
            simp only [h2', ↓reduceDIte]
            rw [QXY_sum_patchL]
            have hset1m : Finset.univ \ ((cyclicArcF F r m \ cyclicArcI I r m) ∪
                (Finset.univ \ cyclicArcF F r m)) = cyclicArcI I r m :=
              sdiff_sdiff_union_complL (hI_sub_F m hm1 hmL)
            have hset2m : Finset.univ \ (Finset.univ \ cyclicArcF F r m) = cyclicArcF F r m := by
              ext v; simp
            rw [hset2m, ← Equiv.sum_comp (equivSubL Dom hset1m).symm, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro xprev _
            rw [patchL_equivSub (hset1.trans hI_split), patchL_union hI_disj_step,
              patchL_equivSub hset1m, hF_split,
              M.Q_union_of_no_cross_confounder hF_disj_step hF_lat_step, mul_comm]
            have hne_end : r + finNat L (m + 1) ≠ r := fun h => by
              have h0 : r + finNat L (m + 1) = r + finNat L 0 := by rw [finNat_zero, add_zero]; exact h
              have := fin_add_nat_inj r (by omega) (Nat.succ_pos L) h0
              omega
            have hne_end_m : r + finNat L (m + 1) ≠ r + finNat L m := fun h => by
              have := fin_add_nat_inj r (by omega) hm_lt h; omega
            have hne_r_m : r ≠ r + finNat L m := fun h => by
              have h0 : r + finNat L 0 = r + finNat L m := by rw [finNat_zero, add_zero]; exact h
              have := fin_add_nat_inj r (Nat.succ_pos L) hm_lt h0
              omega
            congr 1
            · unfold cyclicArcF
              rw [Q_biUnion_pairwiseL M _ F (fun i _ j _ h => hFdisj i j h) (fun i _ j _ h => hFlat i j h),
                Q_biUnion_pairwiseL M _ F (fun i _ j _ h => hFdisj i j h) (fun i _ j _ h => hFlat i j h)]
              apply Finset.prod_congr rfl; intro s hs
              rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
              have ht_lt : t < m := Finset.mem_range.mp ht
              apply Q_dep_interL M (hDep (r + finNat L t))
              intro w hw
              rcases Finset.mem_union.mp hw with hI | hOut
              · have hnotEnd : w ∉ I (r + finNat L (m + 1)) := by
                  rcases Finset.mem_union.mp hI with hw1 | hw2
                  · have hne : r + finNat L t ≠ r + finNat L (m + 1) := fun h => by
                      have := fin_add_nat_inj r (by omega) (by omega) h; omega
                    exact Finset.disjoint_left.mp (hIdisj _ _ hne) hw1
                  · have hne : (r + finNat L t) + 1 ≠ r + finNat L (m + 1) := fun h => by
                      have h' : r + finNat L (t + 1) = r + finNat L (m + 1) := by
                        rw [finNat_succ, ← add_assoc]; exact h
                      have := fin_add_nat_inj r (by omega) (by omega) h'; omega
                    exact Finset.disjoint_left.mp (hIdisj _ _ hne) hw2
                by_cases hwM : w ∈ I (r + finNat L m)
                · have hwNotPrev : w ∉ cyclicArcI I r m := Finset.disjoint_left.mp hI_disj_step hwM
                  have hwNotR : w ∉ I r := Finset.disjoint_right.mp (hIdisj r _ hne_r_m) hwM
                  simp [patchL, hwM, hwNotPrev, hwNotR]
                · by_cases hwPrev : w ∈ cyclicArcI I r m
                  · simp [patchL, hwM, hwPrev]
                  · simp [patchL, hwM, hwPrev, hnotEnd]
              · have hwNotW : w ∉ P_T \ X_T := (Finset.mem_sdiff.mp hOut).2
                have hwNotM : w ∉ I (r + finNat L m) := fun h => hwNotW (hI_sub_W _ h)
                have hwNotR : w ∉ I r := fun h => hwNotW (hI_sub_W _ h)
                have hwNotEnd : w ∉ I (r + finNat L (m + 1)) := fun h => hwNotW (hI_sub_W _ h)
                have hwNotPrev : w ∉ cyclicArcI I r m := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨s', _, hs'⟩
                  exact hwNotW (hI_sub_W s' hs')
                simp [patchL, hwNotM, hwNotR, hwNotEnd, hwNotPrev]
            · apply hmat_eq M (r + finNat L m) xm (cast (congrArg T h2') q.2)
              · intro w hw; exact patchL_mem xm _ hw
              · intro w hw
                have hw' : w ∈ I (r + finNat L (m + 1)) := hrm1 ▸ hw
                have hwNotM : w ∉ I (r + finNat L m) :=
                  Finset.disjoint_right.mp (hIdisj _ _ (hr_ne_succ _)) hw
                have hwNotPrev : w ∉ cyclicArcI I r m := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨s, hs, hws⟩
                  rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
                  have ht_lt : t < m - 1 := Finset.mem_range.mp ht
                  have hne : r + finNat L (t + 1) ≠ r + finNat L (m + 1) := fun heq => by
                    have := fin_add_nat_inj r (by omega) (by omega) heq; omega
                  exact Finset.disjoint_left.mp (hIdisj _ _ hne) hws hw'
                have hwNotR : w ∉ I r := Finset.disjoint_right.mp (hIdisj r _ hne_end.symm) hw'
                rw [patchL_notMem xm _ hwNotM, patchL_notMem xprev _ hwNotPrev,
                  patchL_notMem _ _ hwNotR]
                have hcast_eq : patchL (I (r + finNat L (m + 1))) (cast (congrArg T h2) q.2) obs w =
                    cast (congrArg T h2') q.2 ⟨w, hw⟩ := by
                  rw [patchL_mem _ _ hw']
                  have hgen : ∀ (s₁ s₂ : Fin (L + 1)) (hs : s₁ = s₂) (hq₁ : q.1 = s₁) (hq₂ : q.1 = s₂)
                      (hw₁ : w ∈ I s₁),
                      cast (congrArg T hq₂) q.2 ⟨w, hs ▸ hw₁⟩ = cast (congrArg T hq₁) q.2 ⟨w, hw₁⟩ := by
                    intro s₁ s₂ hs hq₁ hq₂ hw₁; subst hs; rfl
                  exact hgen _ _ hrm1 h2' h2 hw
                exact hcast_eq
              · intro w hwNotW
                have hwNotM : w ∉ I (r + finNat L m) := fun h => hwNotW (hI_sub_W _ h)
                have hwNotR : w ∉ I r := fun h => hwNotW (hI_sub_W _ h)
                have hwNotEnd : w ∉ I (r + finNat L (m + 1)) := fun h => hwNotW (hI_sub_W _ h)
                have hwNotPrev : w ∉ cyclicArcI I r m := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨s', _, hs'⟩
                  exact hwNotW (hI_sub_W s' hs')
                simp [patchL, hwNotM, hwNotPrev, hwNotR, hwNotEnd]
          · have h2' : ¬ (q.1 = (r + finNat L m) + 1) := fun h => h2 (h.trans hrm1)
            simp only [h1, h2, ↓reduceDIte]
            apply Finset.sum_eq_zero; intro xm _
            simp [embM, h2']
        · simp only [h1, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro xm _
          rw [ih hm1 hmL p ⟨r + finNat L m, xm⟩]
          simp [h1]
  -- Evaluate the target `M.QXY X_T (univ \ P_T) obs = (evalWord (embM M) (cycleWord L 0 (L + 1))).trace`!
  have htarget_trace : ∀ (M : CausalModel G Dom),
      M.QXY X_T (Finset.univ \ P_T) obs =
      (evalWord (embM M) (cycleWord L 0 (L + 1))).trace := by
    intro M
    let fL : Fin (L + 1) := finNat L L
    have hstep_full : cycleWord L 0 (L + 1) = cycleWord L 0 L ++ [fL] := by
      simp [cycleWord, fL]
    have hL1 : fL + 1 = (0 : Fin (L + 1)) := by
      have h1 : fL + 1 = finNat L (L + 1) := (finNat_succ L L).symm
      rw [h1]
      exact Fin.ext (Nat.mod_self (L + 1))
    have htr_expand : (evalWord (embM M) (cycleWord L 0 (L + 1))).trace =
        ∑ x0 : T 0, ∑ xL : T fL,
          M.QXY (cyclicArcF F 0 L \ cyclicArcI I 0 L) (Finset.univ \ cyclicArcF F 0 L)
            (patchL (I 0) x0 (patchL (I fL) xL obs)) *
          mat M fL xL (cast (congrArg T hL1.symm) x0) := by
      rw [hstep_full, evalWord_append, evalWord_singleton]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (0 : Fin (L + 1))]
      · apply Finset.sum_congr rfl; intro x0 _
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single fL]
        · apply Finset.sum_congr rfl; intro xL _
          rw [hword_arc M 0 L hL le_rfl ⟨0, x0⟩ ⟨fL, xL⟩]
          have h0L : (0 : Fin (L + 1)) + finNat L L = fL := zero_add fL
          rw [dite_eq_left rfl, dite_eq_left h0L.symm]
          dsimp only [embM, Matrix.of_apply]
          have h0_eq : (0 : Fin (L + 1)) = fL + 1 := hL1.symm
          rw [dite_eq_left rfl, dite_eq_left h0_eq]
          simp only [cast_eq]
          congr 2
          · have hgen : ∀ (s₁ s₂ : Fin (L + 1)) (hs : s₁ = s₂) (h2 : s₂ = s₁) (x : T s₂),
                patchL (I s₁) (cast (congrArg T h2) x) obs = patchL (I s₂) x obs := by
              intro s₁ s₂ hs _ _; subst hs; rfl
            exact congrArg (patchL (I 0) x0) (hgen _ _ h0L h0L.symm xL)
        · intro s _ hsne
          apply Finset.sum_eq_zero; intro xs _
          simp [embM, hsne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hsne
        apply Finset.sum_eq_zero; intro xs _
        apply Finset.sum_eq_zero; intro z _
        rw [hword_arc M 0 L hL le_rfl ⟨s, xs⟩ z]
        simp [hsne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr_expand]
    have hF_full : P_T = F fL ∪ cyclicArcF F 0 L := by
      rw [← hFp]; unfold cyclicArcF
      have huniv : (Finset.univ : Finset (Fin (L + 1))) =
          insert fL ((Finset.range L).image (fun t => (0 : Fin (L + 1)) + finNat L t)) := by
        ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
          zero_add, true_iff]
        by_cases hs : s.val = L
        · left; apply Fin.ext; rw [hs, finNat_val_of_lt (Nat.lt_succ_self L)]
        · right; refine ⟨s.val, by omega, ?_⟩
          apply Fin.ext; rw [finNat_val_of_lt s.2]
      rw [huniv, Finset.biUnion_insert]
    have hblkL_not : fL ∉ (Finset.range L).image (fun t => (0 : Fin (L + 1)) + finNat L t) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      have ht_lt : t < L := Finset.mem_range.mp ht
      have h0eq : (0 : Fin (L + 1)) + finNat L t = (0 : Fin (L + 1)) + finNat L L := by
        simpa [fL] using hteq
      have := fin_add_nat_inj (0 : Fin (L + 1)) (by omega) (Nat.lt_succ_self L) h0eq
      omega
    have hF_disj_L : Disjoint (F fL) (cyclicArcF F 0 L) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv2 with ⟨s, hs, hvs⟩
        exact Finset.disjoint_left.mp (hFdisj fL s (fun h => hblkL_not (h ▸ hs))) hv1 hvs
    have hF_lat_L : NoCrossLatent G (F fL) (cyclicArcF F 0 L) := by
      rintro u ⟨h1u, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨s, hs, hws⟩
      exact hFlat fL s (fun h => hblkL_not (h ▸ hs)) u ⟨h1u, w, hws, huw⟩
    have hI_full : P_T \ X_T = I 0 ∪ (I fL ∪ cyclicArcI I 0 L) := by
      rw [← hIp]; unfold cyclicArcI
      have huniv : (Finset.univ : Finset (Fin (L + 1))) =
          insert 0 (insert fL
            ((Finset.range (L - 1)).image (fun t => (0 : Fin (L + 1)) + finNat L (t + 1)))) := by
        ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
          zero_add, true_iff]
        by_cases hs0 : s.val = 0
        · left; exact Fin.ext hs0
        · by_cases hsL : s.val = L
          · right; left; apply Fin.ext; rw [hsL, finNat_val_of_lt (Nat.lt_succ_self L)]
          · right; right; refine ⟨s.val - 1, by omega, ?_⟩
            apply Fin.ext
            rw [Nat.sub_add_cancel (by omega : 1 ≤ s.val), finNat_val_of_lt s.2]
      rw [huniv, Finset.biUnion_insert, Finset.biUnion_insert]
    have hne_0L : (0 : Fin (L + 1)) ≠ fL := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_zero, finNat_val_of_lt (Nat.lt_succ_self L)] at this
      omega
    have hI_disj_L_prev : Disjoint (I fL) (cyclicArcI I 0 L) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv2 with ⟨s, hs, hvs⟩
        rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
        have ht_lt : t < L - 1 := Finset.mem_range.mp ht
        have hne : fL ≠ (0 : Fin (L + 1)) + finNat L (t + 1) := fun h => by
          have h0eq : (0 : Fin (L + 1)) + finNat L L = (0 : Fin (L + 1)) + finNat L (t + 1) := by
            simpa [fL] using h
          have := fin_add_nat_inj (0 : Fin (L + 1)) (Nat.lt_succ_self L) (by omega) h0eq
          omega
        exact Finset.disjoint_left.mp (hIdisj _ _ hne) hv1 hvs
    have hI_disj_0_rest : Disjoint (I 0) (I fL ∪ cyclicArcI I 0 L) := by
      refine Finset.disjoint_union_right.mpr ⟨hIdisj 0 fL hne_0L, ?_⟩
      exact Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv2 with ⟨s, hs, hvs⟩
        rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
        have ht_lt : t < L - 1 := Finset.mem_range.mp ht
        have hne : (0 : Fin (L + 1)) ≠ (0 : Fin (L + 1)) + finNat L (t + 1) := fun h => by
          have h0eq : (0 : Fin (L + 1)) + finNat L 0 = (0 : Fin (L + 1)) + finNat L (t + 1) := by
            rw [finNat_zero, add_zero]; exact h
          have := fin_add_nat_inj (0 : Fin (L + 1)) (Nat.succ_pos L) (by omega) h0eq
          omega
        exact Finset.disjoint_left.mp (hIdisj _ _ hne) hv1 hvs
    have hI0L_sub : cyclicArcI I 0 L ⊆ cyclicArcF F 0 L := by
      refine Finset.biUnion_subset.mpr fun idx hidx => ?_
      rcases Finset.mem_image.mp hidx with ⟨t, ht, rfl⟩
      have ht_lt : t < L - 1 := Finset.mem_range.mp ht
      have hstep_sub : I ((0 : Fin (L + 1)) + finNat L (t + 1)) ⊆
          F ((0 : Fin (L + 1)) + finNat L t) ∪ F ((0 : Fin (L + 1)) + finNat L (t + 1)) := by
        have heq : (0 : Fin (L + 1)) + finNat L (t + 1) =
            ((0 : Fin (L + 1)) + finNat L t) + 1 := by
          rw [finNat_succ, add_assoc]
        rw [heq]; exact hIsub _
      refine hstep_sub.trans (Finset.union_subset ?_ ?_)
      · exact Finset.subset_biUnion_of_mem F (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
      · exact Finset.subset_biUnion_of_mem F (Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩)
    rw [QXY_sum_patchL]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I 0 ∪ (I fL ∪ cyclicArcI I 0 L) := by
      rw [← hI_full]; ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]; tauto
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    rw [hset2, ← Equiv.sum_comp (equivSubL Dom hset1).symm,
      ← Equiv.sum_comp (splitDisjL hI_disj_0_rest).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x0 _
    rw [← Equiv.sum_comp (splitDisjL hI_disj_L_prev).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro xL _
    rw [QXY_sum_patchL]
    have hset1a : Finset.univ \ ((cyclicArcF F 0 L \ cyclicArcI I 0 L) ∪
        (Finset.univ \ cyclicArcF F 0 L)) = cyclicArcI I 0 L :=
      sdiff_sdiff_union_complL hI0L_sub
    have hset2a : Finset.univ \ (Finset.univ \ cyclicArcF F 0 L) = cyclicArcF F 0 L := by ext v; simp
    rw [hset2a, ← Equiv.sum_comp (equivSubL Dom hset1a).symm, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro xprev _
    rw [patchL_equivSub hset1, patchL_union hI_disj_0_rest, patchL_union hI_disj_L_prev,
      patchL_equivSub hset1a, hF_full, M.Q_union_of_no_cross_confounder hF_disj_L hF_lat_L, mul_comm]
    congr 1
    · apply Q_dep_interL M (Finset.inter_subset_right : _ ⊆ P_T \ X_T)
      intro w _
      by_cases hw0 : w ∈ I 0
      · have hwNotPrev : w ∉ cyclicArcI I 0 L :=
          Finset.disjoint_left.mp (Finset.disjoint_union_right.mp hI_disj_0_rest).2 hw0
        simp [patchL, hw0, hwNotPrev]
      · by_cases hwL : w ∈ I fL
        · have hwNotPrev : w ∉ cyclicArcI I 0 L := Finset.disjoint_left.mp hI_disj_L_prev hwL
          simp [patchL, hw0, hwL, hwNotPrev]
        · simp [patchL, hw0, hwL]
    · apply hmat_eq M fL xL (cast (congrArg T hL1.symm) x0)
      · intro w hw
        have hwNot0 : w ∉ I 0 := Finset.disjoint_right.mp (hIdisj 0 _ hne_0L) hw
        simp [patchL, hwNot0, hw]
      · intro w hw
        have hw0 : w ∈ I 0 := hL1 ▸ hw
        rw [patchL_mem x0 _ hw0]
        have hcast_L : ∀ (s : Fin (L + 1)) (heq : s = 0) (hws : w ∈ I s),
            x0 ⟨w, heq ▸ hws⟩ = cast (congrArg T heq.symm) x0 ⟨w, hws⟩ := fun s heq hws => by
          subst heq; rfl
        exact hcast_L (fL + 1) hL1 hw
      · intro w hwNotW
        have hwNot0 : w ∉ I 0 := fun h => hwNotW (hI_sub_W 0 h)
        have hwNotL : w ∉ I fL := fun h => hwNotW (hI_sub_W _ h)
        have hwNotPrev : w ∉ cyclicArcI I 0 L := fun h => by
          rcases Finset.mem_biUnion.mp h with ⟨s', _, hs'⟩
          exact hwNotW (hI_sub_W s' hs')
        simp [patchL, hwNot0, hwNotL, hwNotPrev]
  -- Apply `QuiverTNGenInvDerivable.sound`!
  rw [htarget_trace M₁, htarget_trace M₂]
  refine hDeriv.sound ?_
  rintro w ⟨a, ha, rfl⟩
  ext p q
  have hbd := h𝒜_bounds a ha
  rw [hword_arc M₁ a.1 a.2 hbd.1 hbd.2 p q, hword_arc M₂ a.1 a.2 hbd.1 hbd.2 p q]
  split_ifs
  · exact h𝒜_id a ha Dom M₁ M₂ hpos₁ hpos₂ heq _
  · rfl
  · rfl

end ADMGLifting

/-! ### Part 5: Grand Unified All-Models Calculus `TNGenInvDerivable` & Full Subsumption of Levels 1–7 -/

section GrandUnifiedCalculus

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Grand Unified All-Models Causal Identifiability Calculus (`TNGenInvDerivable`):**
Combines classical positive `TC` (`r1..r4, hg`) with ONLY **TWO** unified zero-positivity,
zero-rank tensor-network generalized-inverse rules:
1. **`tnMultiSplitLFS`**: Unified Multi-Split + Linear-Factorization Swap-and-Projection
   (subsuming Levels 2–5 `MCT`, `T3MCT`, `SwapProj`, `SplitSwapProj`, `MultiSplitSwapProj`,
   AND Level-6 `LFS` / `TensorFactorSwapProj`!),
2. **`tnCyclicTNGenInv`**: Unified Arbitrary-`L` 3-Rule Monomial `TNGenInv` (Concatenation +
   Generalized-Inverse Overlap Gluing + Nilpotent-Quotient Spectral Trace, subsuming Level-2
   `MCT`, Level-6 `CyclicLRProj` / `G6_Cycle5`, Level-6 `W`-Split `MCT`, Level-7
   `NilpotentQuotientTrace` / `G7_Cycle6`, AND 100% of ALL `L`-cycle rules for every `L ≥ 2`!). -/
inductive TNGenInvDerivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TNGenInvDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TNGenInvDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TNGenInvDerivable G 𝒟 X P →
      TNGenInvDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TNGenInvDerivable G 𝒟 X (G.ancIn P X) →
      TNGenInvDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TNGenInvDerivable G 𝒟 X P →
      TNGenInvDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TNGenInvDerivable G 𝒟 X P →
      TNGenInvDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TNGenInvDerivable G 𝒟 X (S₁ ∪ S₂) →
      TNGenInvDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TNGenInvDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TNGenInvDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TNGenInvDerivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TNGenInvDerivable G 𝒟 X (Finset.univ.biUnion S)
  | tnMultiSplitLFS {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_A F_W I_A I_W : Finset V} {F I D_anc : K → Finset V}
      (J : Finset K) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T →
      F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T →
      (∀ i, Disjoint F_A (F i)) → Disjoint F_A F_W →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, Disjoint (F i) F_W) →
      (∀ i, NoCrossLatent G F_A (F i)) → NoCrossLatent G F_A F_W →
      (∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) → (∀ i, NoCrossLatent G (F i) F_W) →
      I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T →
      (∀ i, Disjoint I_A (I i)) → Disjoint I_A I_W →
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) → (∀ i, Disjoint (I i) I_W) →
      I_A ⊆ F_A ∪ Finset.univ.biUnion F →
      (∀ i, I i ⊆ F i ∪ F_W) → I_W ⊆ F_W →
      (∀ i, D_anc i ⊆ I_A) →
      (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A →
      (∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i) →
      (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W →
      TNGenInvDerivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TNGenInvDerivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      MultiSplitLFSPath D_anc J ℱ →
      TNGenInvDerivable G 𝒟 X_T P_T
  | tnCyclicTNGenInv {L : ℕ} (hL : 1 ≤ L) {X_T P_T : Finset V}
      (F I : Fin (L + 1) → Finset V) (𝒜 : Finset (Fin (L + 1) × ℕ)) :
      X_T ⊆ P_T →
      Finset.univ.biUnion F = P_T →
      (∀ r s : Fin (L + 1), r ≠ s → Disjoint (F r) (F s)) →
      (∀ r s : Fin (L + 1), r ≠ s → NoCrossLatent G (F r) (F s)) →
      Finset.univ.biUnion I = P_T \ X_T →
      (∀ r s : Fin (L + 1), r ≠ s → Disjoint (I r) (I s)) →
      (∀ r : Fin (L + 1), I (r + 1) ⊆ F r ∪ F (r + 1)) →
      (∀ r : Fin (L + 1), (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1)) →
      (∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L) →
      (∀ a ∈ 𝒜, TNGenInvDerivable G 𝒟 (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)
        (cyclicArcF F a.1 a.2)) →
      QuiverTNGenInvDerivable { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)) →
      TNGenInvDerivable G 𝒟 X_T P_T
  /-- **Sliced `k = 0` Generalized-Inverse Trace (`tnGenMCT`):**
  General semi-Markovian ADMG Block Matrix-Chain Trace with external conditioning slice `S`
  (directly powered by `tngeninv_mct_trace_eq` at `k = 0`). -/
  | tnGenMCT {X_T P_T L M R S : Finset V} :
      X_T ⊆ P_T → L ⊆ P_T → M ⊆ P_T → R ⊆ P_T →
      Disjoint L M → Disjoint L R → Disjoint M R →
      NoCrossLatent G L M → NoCrossLatent G L R → NoCrossLatent G M R →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) L →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) M →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) R →
      S ⊆ P_T \ (L ∪ M ∪ R) → Disjoint M X_T →
      (∀ u ∈ L, ∀ w ∈ R, ¬ G.dir u w) → (∀ u ∈ R, ∀ w ∈ L, ¬ G.dir u w) →
      (∀ u ∈ M, ∀ w ∈ L, ¬ G.dir u w) → (∀ u ∈ R, ∀ w ∈ M, ¬ G.dir u w) →
      (∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G.dir u w) →
      (∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G.dir p u) →
      Disjoint (interToU G L M) (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) →
      Disjoint (extPaU G L L \ (S ∪ (Finset.univ \ P_T)))
               (extPaU G R (M ∪ R) \ (S ∪ (Finset.univ \ P_T))) →
      TNGenInvDerivable G 𝒟 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (L ∪ M) →
      TNGenInvDerivable G 𝒟 (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R) →
      TNGenInvDerivable G 𝒟
        ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)))
        (L ∪ M ∪ R) →
      TNGenInvDerivable G 𝒟 (X_T ∪ interToU G L M ∪ S) (P_T \ M) →
      TNGenInvDerivable G 𝒟 X_T P_T

/-- `TNGenInv` identifies target `(X, Y)`. -/
def TNGenInvIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TNGenInvDerivable G 𝒟 X (Finset.univ \ Y)

/-- **HEADLINE THEOREM 6 — Full Soundness of `TNGenInv` on ALL Semi-Markovian ADMGs (`TNGenInvDerivable.sound`):** -/
theorem TNGenInvDerivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TNGenInvDerivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp _ =>
    intro Dom M₁ M₂ _ _ heq obs
    have hcc : Finset.univ \ (Finset.univ \ p.2) = p.2 := by ext v; simp
    rw [hcc]; exact heq p hp obs
  | empty P =>
    intro Dom M₁ M₂ _ _ _ obs; rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @r2 X P C hXP hanc _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
      (ih Dom M₁ M₂ h₁ h₂ heq) obs
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    have eT := ihT Dom M₁ M₂ h₁ h₂ heq obs
    have e1 := ih1 Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
    have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
    have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
    show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
    rw [← e1'] at eT; exact mul_left_cancel₀ (ne_of_gt hpos) eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact r3_PGIdentifiable 𝒟 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_PGIdentifiable hP 𝒟 X 𝒥 ih hr
  | tnMultiSplitLFS J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact admgMultiSplitLFS_PGIdentifiable J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX hpath
  | tnCyclicTNGenInv hL F I 𝒜 hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep h𝒜b _ hDeriv ih𝒜 =>
    exact admgCyclicTNGenInv_PGIdentifiable hL F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
      𝒜 h𝒜b ih𝒜 hDeriv
  | tnGenMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact admgGenMCT_PGIdentifiable hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK

theorem TNGenInvIdentifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TNGenInvIdentifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TNGenInvDerivable.sound h
  have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
  rwa [hcc] at this

/-! #### Complete Subsumption of Levels 1–7 (`TC`, `TCPlus`, `TCPlus2`, `TCUnified`, `TCMultiSplit`, `TCLevel6`, `LFS`, `W`-Split `MCT`, `Level-7 NilpotentQuotientTrace`) -/

/-- **Level-6 `TCLevel6` (including `Cyclic5`!) embeds directly into `TNGenInvDerivable`!**
Notice how `cyclic5` maps directly into `tnCyclicTNGenInv` (at `L = 4`, `k = 1`, `Concat + NilpotentQuotientTrace`)! -/
theorem TCLevel6Derivable.toTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCLevel6Derivable G 𝒟 X P) :
    TNGenInvDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TNGenInvDerivable.input hp hd
  | empty P => exact TNGenInvDerivable.empty P
  | canon_down hXP _ ih => exact TNGenInvDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TNGenInvDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TNGenInvDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TNGenInvDerivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TNGenInvDerivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TNGenInvDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TNGenInvDerivable.hg X 𝒥 hP ih hr
  | multiSplitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact TNGenInvDerivable.tnMultiSplitLFS J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX (multiSplitPath_to_LFS hpath)
  | @cyclic5 X_T P_T F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep _ _ _ _ _ ih01 ih340 ih0123 ih2340 ih4012 =>
    let 𝒜 : Finset (Fin 5 × ℕ) := { (0, 2), (3, 3), (0, 4), (2, 4), (4, 4) }
    have hF_bi : Finset.univ.biUnion F = P_T := by
      have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
      rw [huniv, Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert,
        Finset.biUnion_insert, Finset.singleton_biUnion]
      rw [← hFp]; ext v; simp
    have hI_bi : Finset.univ.biUnion I = P_T \ X_T := by
      have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
      rw [huniv, Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert,
        Finset.biUnion_insert, Finset.singleton_biUnion]
      rw [← hIp]; ext v; simp
    refine TNGenInvDerivable.tnCyclicTNGenInv (L := 4) (by omega) F I 𝒜
      hXT hF_bi hFdisj hFlat hI_bi hIdisj hIsub hDep
      (fun a ha => by
        simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega)
      ?_ ?_
    · intro a ha
      simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · have hF : cyclicArcF F 0 2 = F 0 ∪ F 1 := by
          unfold cyclicArcF
          have hset : (Finset.range 2).image (fun t => (0 : Fin 5) + finNat 4 t) = {0, 1} := by decide
          rw [hset, Finset.biUnion_insert, Finset.singleton_biUnion]
        have hI : cyclicArcI I 0 2 = I 1 := by
          unfold cyclicArcI
          have hset : (Finset.range 1).image (fun t => (0 : Fin 5) + finNat 4 (t + 1)) = {1} := by decide
          rw [hset, Finset.singleton_biUnion]
        rw [hF, hI]; exact ih01
      · have hF : cyclicArcF F 3 3 = F 3 ∪ F 4 ∪ F 0 := by
          unfold cyclicArcF
          have hset : (Finset.range 3).image (fun t => (3 : Fin 5) + finNat 4 t) = {3, 4, 0} := by decide
          rw [hset, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.union_assoc]
        have hI : cyclicArcI I 3 3 = I 4 ∪ I 0 := by
          unfold cyclicArcI
          have hset : (Finset.range 2).image (fun t => (3 : Fin 5) + finNat 4 (t + 1)) = {4, 0} := by decide
          rw [hset, Finset.biUnion_insert, Finset.singleton_biUnion]
        rw [hF, hI]; exact ih340
      · have hF : cyclicArcF F 0 4 = F 0 ∪ F 1 ∪ F 2 ∪ F 3 := by
          unfold cyclicArcF
          have hset : (Finset.range 4).image (fun t => (0 : Fin 5) + finNat 4 t) = {0, 1, 2, 3} := by decide
          rw [hset, Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert,
            Finset.singleton_biUnion]; ext v; simp
        have hI : cyclicArcI I 0 4 = I 1 ∪ I 2 ∪ I 3 := by
          unfold cyclicArcI
          have hset : (Finset.range 3).image (fun t => (0 : Fin 5) + finNat 4 (t + 1)) = {1, 2, 3} := by decide
          rw [hset, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.union_assoc]
        rw [hF, hI]; exact ih0123
      · have hF : cyclicArcF F 2 4 = F 2 ∪ F 3 ∪ F 4 ∪ F 0 := by
          unfold cyclicArcF
          have hset : (Finset.range 4).image (fun t => (2 : Fin 5) + finNat 4 t) = {2, 3, 4, 0} := by decide
          rw [hset, Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert,
            Finset.singleton_biUnion]; ext v; simp
        have hI : cyclicArcI I 2 4 = I 3 ∪ I 4 ∪ I 0 := by
          unfold cyclicArcI
          have hset : (Finset.range 3).image (fun t => (2 : Fin 5) + finNat 4 (t + 1)) = {3, 4, 0} := by decide
          rw [hset, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.union_assoc]
        rw [hF, hI]; exact ih2340
      · have hF : cyclicArcF F 4 4 = F 4 ∪ F 0 ∪ F 1 ∪ F 2 := by
          unfold cyclicArcF
          have hset : (Finset.range 4).image (fun t => (4 : Fin 5) + finNat 4 t) = {4, 0, 1, 2} := by decide
          rw [hset, Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert,
            Finset.singleton_biUnion]; ext v; simp
        have hI : cyclicArcI I 4 4 = I 0 ∪ I 1 ∪ I 2 := by
          unfold cyclicArcI
          have hset : (Finset.range 3).image (fun t => (4 : Fin 5) + finNat 4 (t + 1)) = {0, 1, 2} := by decide
          rw [hset, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.union_assoc]
        rw [hF, hI]; exact ih4012
    · -- Pure 4-line `QuiverTNGenInvDerivable` proof of `Cyclic5` at `k = 1` (`a = [0]`, `b = [1, 2, 3, 4]`)!
      refine ⟨[], [0, 1, 2, 3, 4], [0], [1, 2, 3, 4], 1, rfl, rfl, ?_, ?_⟩
      · have h1 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 4 a.1 a.2} [0, 1] :=
          MonomialKnown.prem ⟨(0, 2), by simp [𝒜], rfl⟩
        have h2 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 4 a.1 a.2} [2, 3, 4, 0] :=
          MonomialKnown.prem ⟨(2, 4), by simp [𝒜], rfl⟩
        have hEq : (List.replicate 1 (([0] : List (Fin 5)) ++ [1, 2, 3, 4])).flatten ++ [0] =
            [0, 1] ++ [2, 3, 4, 0] := by decide
        rw [hEq]; exact MonomialKnown.concat h1 h2
      · have h1 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 4 a.1 a.2} [0, 1, 2, 3] :=
          MonomialKnown.prem ⟨(0, 4), by simp [𝒜], rfl⟩
        have h2 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 4 a.1 a.2} [4, 0, 1, 2] :=
          MonomialKnown.prem ⟨(4, 4), by simp [𝒜], rfl⟩
        have h3 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 4 a.1 a.2} [3, 4, 0] :=
          MonomialKnown.prem ⟨(3, 3), by simp [𝒜], rfl⟩
        have hEq : (List.replicate (1 + 1) (([0] : List (Fin 5)) ++ [1, 2, 3, 4])).flatten ++ [0] =
            ([0, 1, 2, 3] ++ [4, 0, 1, 2]) ++ [3, 4, 0] := by decide
        rw [hEq]; exact MonomialKnown.concat (MonomialKnown.concat h1 h2) h3

/-- **Complete Subsumption Chain Levels 1–6:** -/
theorem TCMultiSplitDerivable.toTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCMultiSplitDerivable G 𝒟 X P) :
    TNGenInvDerivable G 𝒟 X P :=
  TCLevel6Derivable.toTNGenInv (TCMultiSplitDerivable.toTCLevel6 h)

theorem TCUnifiedDerivable.toTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCUnifiedDerivable G 𝒟 X P) :
    TNGenInvDerivable G 𝒟 X P :=
  TCMultiSplitDerivable.toTNGenInv (TCUnifiedDerivable.toTCMultiSplit h)

theorem TCDerivable.toTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCDerivable G 𝒟 X P) :
    TNGenInvDerivable G 𝒟 X P :=
  TCUnifiedDerivable.toTNGenInv (TCDerivable.toTCUnified h)

theorem TCPlusDerivable.toTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCPlusDerivable G 𝒟 X P) :
    TNGenInvDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TNGenInvDerivable.input hp hd
  | empty P => exact TNGenInvDerivable.empty P
  | canon_down hXP _ ih => exact TNGenInvDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TNGenInvDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TNGenInvDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TNGenInvDerivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TNGenInvDerivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TNGenInvDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TNGenInvDerivable.hg X 𝒥 hP ih hr
  | genMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact TNGenInvDerivable.tnGenMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK

/-- **Level-3 `TCPlus2` (`TC + genMCT + blockT3MCT`) embeds directly into `TNGenInvDerivable`!**
Notice how `blockT3MCT` reduces directly to `tnMultiSplitLFS` via `t3mctSwapPath`! -/
theorem TCPlus2Derivable.toTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCPlus2Derivable G 𝒟 X P) :
    TNGenInvDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TNGenInvDerivable.input hp hd
  | empty P => exact TNGenInvDerivable.empty P
  | canon_down hXP _ ih => exact TNGenInvDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TNGenInvDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TNGenInvDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TNGenInvDerivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TNGenInvDerivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TNGenInvDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TNGenInvDerivable.hg X 𝒥 hP ih hr
  | genMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact TNGenInvDerivable.tnGenMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK
  | @blockT3MCT X_T P_T A B C D hX hA hB hC hD hAB hAC hAD hBC hBD hCD
      lAB lAC lAD lAW lBC lBD lCD lBW lCW lDW
      nBA nCA nDA nWA nAW nBC nCB nBD nDB nCD nDC nWB nWC nWD _ _ _ _ _ ihK ih1 ih2 ih3 ih13 =>
    let W : Finset V := P_T \ (A ∪ B ∪ C ∪ D)
    let F : Fin 3 → Finset V := ![B, C, D]
    let D_anc : Fin 3 → Finset V := fun _ => A
    let J : Finset (Fin 3) := {1}
    let ℱ : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {0, 2}}
    have hF_bi : Finset.univ.biUnion F = B ∪ C ∪ D := by
      have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [huniv, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
      ext v; simp [F]
    have hF_part : A ∪ Finset.univ.biUnion F ∪ W = P_T := by
      rw [hF_bi]; ext v
      simp only [W, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hvA | (hvB | hvC) | hvD) | ⟨hvP, _⟩)
        · exact hA hvA
        · exact hB hvB
        · exact hC hvC
        · exact hD hvD
        · exact hvP
      · intro hvP
        by_cases h1 : v ∈ A ∪ B ∪ C ∪ D
        · left; simp only [Finset.mem_union] at h1; tauto
        · right; simp only [Finset.mem_union] at h1; exact ⟨hvP, h1⟩
    have hAW : Disjoint A W := Finset.disjoint_left.mpr fun v hvA hvW =>
      (Finset.mem_sdiff.mp hvW).2 (by simp [hvA])
    have hBW : Disjoint B W := Finset.disjoint_left.mpr fun v hvB hvW =>
      (Finset.mem_sdiff.mp hvW).2 (by simp [hvB])
    have hCW : Disjoint C W := Finset.disjoint_left.mpr fun v hvC hvW =>
      (Finset.mem_sdiff.mp hvW).2 (by simp [hvC])
    have hDW : Disjoint D W := Finset.disjoint_left.mpr fun v hvD hvW =>
      (Finset.mem_sdiff.mp hvW).2 (by simp [hvD])
    have hI_part : A ∪ Finset.univ.biUnion F ∪ (W \ X_T) = P_T \ X_T := by
      rw [hF_bi]; ext v
      simp only [W, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hvA | (hvB | hvC) | hvD) | ⟨⟨hvP, _⟩, hvNX⟩)
        · exact ⟨hA hvA, fun hvX => Finset.disjoint_left.mp hAW hvA (hX hvX)⟩
        · exact ⟨hB hvB, fun hvX => Finset.disjoint_left.mp hBW hvB (hX hvX)⟩
        · exact ⟨hC hvC, fun hvX => Finset.disjoint_left.mp hCW hvC (hX hvX)⟩
        · exact ⟨hD hvD, fun hvX => Finset.disjoint_left.mp hDW hvD (hX hvX)⟩
        · exact ⟨hvP, hvNX⟩
      · rintro ⟨hvP, hvNX⟩
        by_cases h1 : v ∈ A ∪ B ∪ C ∪ D
        · left; simp only [Finset.mem_union] at h1; tauto
        · right; simp only [Finset.mem_union] at h1; exact ⟨⟨hvP, h1⟩, hvNX⟩
    have hms_path : Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) := by
      have hlift : ∀ st₁ st₂, Relation.ReflTransGen (SwapStep J ℱ) st₁ st₂ →
          Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ) st₁ st₂ := by
        intro st₁ st₂ hp
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih =>
          refine Relation.ReflTransGen.tail ih ?_
          rcases hst with ⟨S, hS, hSJ, hm, hw, hs⟩
          refine ⟨S, hS, ?_, hm, hw, hs⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, _⟩
          rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, _⟩
          rcases hSJ with hsub | hdisj
          · exact (Finset.mem_sdiff.mp hj).2 (hsub (Finset.mem_sdiff.mp hj).1)
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
      exact hlift _ _ t3mctSwapPath
    refine TNGenInvDerivable.tnMultiSplitLFS (F_A := A) (F_W := W) (I_A := A) (I_W := W \ X_T)
      (F := F) (I := F) (D_anc := D_anc) J ℱ
      (hX.trans Finset.sdiff_subset) hF_part
      (fun i => by fin_cases i <;> [exact hAB; exact hAC; exact hAD]) hAW
      (fun i j hne => by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hne | exact hBC | exact hBD | exact hCD
                | exact hBC.symm | exact hBD.symm | exact hCD.symm)
      (fun i => by fin_cases i <;> [exact hBW; exact hCW; exact hDW])
      (fun i => by fin_cases i <;> [exact lAB; exact lAC; exact lAD]) lAW
      (fun i j hne => by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hne | exact lBC | exact lBD | exact lCD
                | (rintro u ⟨h1, h2⟩; exact lBC u ⟨h2, h1⟩)
                | (rintro u ⟨h1, h2⟩; exact lBD u ⟨h2, h1⟩)
                | (rintro u ⟨h1, h2⟩; exact lCD u ⟨h2, h1⟩))
      (fun i => by fin_cases i <;> [exact lBW; exact lCW; exact lDW])
      hI_part
      (fun i => by fin_cases i <;> [exact hAB; exact hAC; exact hAD])
      (hAW.mono_right Finset.sdiff_subset)
      (fun i j hne => by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hne | exact hBC | exact hBD | exact hCD
                | exact hBC.symm | exact hBD.symm | exact hCD.symm)
      (fun i => by fin_cases i <;> [exact hBW.mono_right Finset.sdiff_subset;
        exact hCW.mono_right Finset.sdiff_subset; exact hDW.mono_right Finset.sdiff_subset])
      Finset.subset_union_left (fun _ => Finset.subset_union_left) Finset.sdiff_subset (fun _ => le_rfl)
      ?_ ?_ ?_ ?_ ?_ (multiSplitPath_to_LFS hms_path)
    · intro v hv
      have hvP : v ∈ P_T := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with hvA | hpa
      · exact hvA
      · rcases (Finset.mem_filter.mp hpa).2 with ⟨u, huA, hvu⟩
        by_contra hvNA
        by_cases hvB : v ∈ B
        · exact nBA v hvB u huA hvu
        · by_cases hvC : v ∈ C
          · exact nCA v hvC u huA hvu
          · by_cases hvD : v ∈ D
            · exact nDA v hvD u huA hvu
            · exact nWA v (Finset.mem_sdiff.mpr ⟨hvP, by simp [hvNA, hvB, hvC, hvD]⟩) u huA hvu
    · intro i v hv
      have hvP : v ∈ P_T := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with hvFi | hpa
      · exact Finset.mem_union_right _ hvFi
      · rcases (Finset.mem_filter.mp hpa).2 with ⟨u, huFi, hvu⟩
        fin_cases i
        · by_cases hvA : v ∈ A
          · exact Finset.mem_union_left _ hvA
          · by_cases hvB : v ∈ B
            · exact Finset.mem_union_right _ hvB
            · exfalso
              by_cases hvC : v ∈ C
              · exact nCB v hvC u huFi hvu
              · by_cases hvD : v ∈ D
                · exact nDB v hvD u huFi hvu
                · exact nWB v (Finset.mem_sdiff.mpr ⟨hvP, by simp [hvA, hvB, hvC, hvD]⟩) u huFi hvu
        · by_cases hvA : v ∈ A
          · exact Finset.mem_union_left _ hvA
          · by_cases hvC : v ∈ C
            · exact Finset.mem_union_right _ hvC
            · exfalso
              by_cases hvB : v ∈ B
              · exact nBC v hvB u huFi hvu
              · by_cases hvD : v ∈ D
                · exact nDC v hvD u huFi hvu
                · exact nWC v (Finset.mem_sdiff.mpr ⟨hvP, by simp [hvA, hvB, hvC, hvD]⟩) u huFi hvu
        · by_cases hvA : v ∈ A
          · exact Finset.mem_union_left _ hvA
          · by_cases hvD : v ∈ D
            · exact Finset.mem_union_right _ hvD
            · exfalso
              by_cases hvB : v ∈ B
              · exact nBD v hvB u huFi hvu
              · by_cases hvC : v ∈ C
                · exact nCD v hvC u huFi hvu
                · exact nWD v (Finset.mem_sdiff.mpr ⟨hvP, by simp [hvA, hvB, hvC, hvD]⟩) u huFi hvu
    · intro v hv
      have hvPX : v ∈ P_T \ X_T := (Finset.mem_inter.mp hv).2
      rw [← hI_part] at hvPX
      rcases Finset.mem_union.mp hvPX with hvAB | hvWX
      · rcases Finset.mem_union.mp hvAB with hvA | hvF
        · exfalso
          rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with hvW | hpa
          · exact Finset.disjoint_left.mp hAW hvA hvW
          · rcases (Finset.mem_filter.mp hpa).2 with ⟨u, huW, hvu⟩
            exact nAW v hvA u huW hvu
        · exact Finset.mem_union_left _ hvF
      · exact Finset.mem_union_right _ hvWX
    · have hP : A ∪ Finset.univ.biUnion F = A ∪ B ∪ C ∪ D := by
        rw [hF_bi]; ext v; simp
      have hX' : (A ∪ Finset.univ.biUnion F) \ A = B ∪ C ∪ D := by
        rw [hF_bi]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hvA | hvBCD, hvNA⟩
          · exact absurd hvA hvNA
          · exact hvBCD
        · rintro ((hvB | hvC) | hvD)
          · exact ⟨Or.inr (Or.inl (Or.inl hvB)), Finset.disjoint_right.mp hAB hvB⟩
          · exact ⟨Or.inr (Or.inl (Or.inr hvC)), Finset.disjoint_right.mp hAC hvC⟩
          · exact ⟨Or.inr (Or.inr hvD), Finset.disjoint_right.mp hAD hvD⟩
      rw [hX', hP]; exact ihK
    · intro S hS
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hS
      have hXeq : ∀ Q : Finset V, Disjoint Q W → (Q ∪ W) \ (Q ∪ (W \ X_T)) = X_T := fun Q hQW => by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hvQ | hvW, hnot⟩
          · exact absurd (Or.inl hvQ) hnot
          · by_contra hvNX; exact hnot (Or.inr ⟨hvW, hvNX⟩)
        · intro hvX
          have hvW : v ∈ W := hX hvX
          refine ⟨Or.inr hvW, ?_⟩
          rintro (hvQ | ⟨_, hvNX⟩)
          · exact Finset.disjoint_left.mp hQW hvQ hvW
          · exact hvNX hvX
      rcases hS with rfl | rfl | rfl | rfl
      · have hF0 : F 0 = B := rfl
        rw [Finset.singleton_biUnion, hF0, hXeq B hBW]; exact ih1
      · have hF1 : F 1 = C := rfl
        rw [Finset.singleton_biUnion, hF1, hXeq C hCW]; exact ih2
      · have hF2 : F 2 = D := rfl
        rw [Finset.singleton_biUnion, hF2, hXeq D hDW]; exact ih3
      · have hF02 : ({0, 2} : Finset (Fin 3)).biUnion F = B ∪ D := by
          rw [Finset.biUnion_insert, Finset.singleton_biUnion]; rfl
        rw [hF02, hXeq (B ∪ D) (Finset.disjoint_union_left.mpr ⟨hBW, hDW⟩)]; exact ih13

/-- **Level-7 Nilpotent-Quotient 6-Block Rule embeds directly into `TNGenInvDerivable`!** -/
theorem admgCyclic6Nilp_TNGenInv {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T P_T : Finset V} (F I : Fin 6 → Finset V)
    (hXT : X_T ⊆ P_T)
    (hFp : Finset.univ.biUnion F = P_T)
    (hFdisj : ∀ r s : Fin 6, r ≠ s → Disjoint (F r) (F s))
    (hFlat : ∀ r s : Fin 6, r ≠ s → NoCrossLatent G (F r) (F s))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hIdisj : ∀ r s : Fin 6, r ≠ s → Disjoint (I r) (I s))
    (hIsub : ∀ r : Fin 6, I (r + 1) ⊆ F r ∪ F (r + 1))
    (hDep : ∀ r : Fin 6, (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (h05 : TNGenInvDerivable G 𝒟 (cyclicArcF F 0 5 \ cyclicArcI I 0 5) (cyclicArcF F 0 5))
    (h41 : TNGenInvDerivable G 𝒟 (cyclicArcF F 4 1 \ cyclicArcI I 4 1) (cyclicArcF F 4 1))
    (h55 : TNGenInvDerivable G 𝒟 (cyclicArcF F 5 5 \ cyclicArcI I 5 5) (cyclicArcF F 5 5)) :
    TNGenInvDerivable G 𝒟 X_T P_T := by
  let 𝒜 : Finset (Fin 6 × ℕ) := { (0, 5), (4, 1), (5, 5) }
  refine TNGenInvDerivable.tnCyclicTNGenInv (L := 5) (by omega) F I 𝒜
    hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
    (fun a ha => by
      simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> omega)
    (fun a ha => by
      simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact h05
      · exact h41
      · exact h55)
    ?_
  -- Pure 4-line `QuiverTNGenInvDerivable` proof at `k = 1` (`a = [0, 1, 2, 3]`, `b = [4, 5]`)!
  refine ⟨[], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3], [4, 5], 1, rfl, rfl, ?_, ?_⟩
  · have h1 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} [0, 1, 2, 3, 4] :=
      MonomialKnown.prem ⟨(0, 5), by simp [𝒜], rfl⟩
    have h2 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} [5, 0, 1, 2, 3] :=
      MonomialKnown.prem ⟨(5, 5), by simp [𝒜], rfl⟩
    have hEq : (List.replicate 1 (([0, 1, 2, 3] : List (Fin 6)) ++ [4, 5])).flatten ++ [0, 1, 2, 3] =
        [0, 1, 2, 3, 4] ++ [5, 0, 1, 2, 3] := by decide
    rw [hEq]; exact MonomialKnown.concat h1 h2
  · have h1 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} [0, 1, 2, 3, 4] :=
      MonomialKnown.prem ⟨(0, 5), by simp [𝒜], rfl⟩
    have h2 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} [5, 0, 1, 2, 3] :=
      MonomialKnown.prem ⟨(5, 5), by simp [𝒜], rfl⟩
    have h3 : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} [4] :=
      MonomialKnown.prem ⟨(4, 1), by simp [𝒜], rfl⟩
    have hEq : (List.replicate (1 + 1) (([0, 1, 2, 3] : List (Fin 6)) ++ [4, 5])).flatten ++ [0, 1, 2, 3] =
        (([0, 1, 2, 3, 4] ++ [5, 0, 1, 2, 3]) ++ [4]) ++ [5, 0, 1, 2, 3] := by decide
    rw [hEq]; exact MonomialKnown.concat (MonomialKnown.concat (MonomialKnown.concat h1 h2) h3) h2

/-- **Level-6 `W`-Split `MCT` (`S4` on `L = 6` cycle) embeds directly into `TNGenInvDerivable`
via Generalized-Inverse Overlap Gluing (`MonomialKnown.glue`) + `k = 0`!** -/
theorem admgWSplitMCT_TNGenInv {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T P_T : Finset V} (F I : Fin 6 → Finset V)
    (hXT : X_T ⊆ P_T)
    (hFp : Finset.univ.biUnion F = P_T)
    (hFdisj : ∀ r s : Fin 6, r ≠ s → Disjoint (F r) (F s))
    (hFlat : ∀ r s : Fin 6, r ≠ s → NoCrossLatent G (F r) (F s))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hIdisj : ∀ r s : Fin 6, r ≠ s → Disjoint (I r) (I s))
    (hIsub : ∀ r : Fin 6, I (r + 1) ⊆ F r ∪ F (r + 1))
    (hDep : ∀ r : Fin 6, (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (h02 : TNGenInvDerivable G 𝒟 (cyclicArcF F 0 2 \ cyclicArcI I 0 2) (cyclicArcF F 0 2))
    (h54 : TNGenInvDerivable G 𝒟 (cyclicArcF F 5 4 \ cyclicArcI I 5 4) (cyclicArcF F 5 4))
    (h04 : TNGenInvDerivable G 𝒟 (cyclicArcF F 0 4 \ cyclicArcI I 0 4) (cyclicArcF F 0 4))
    (h55 : TNGenInvDerivable G 𝒟 (cyclicArcF F 5 5 \ cyclicArcI I 5 5) (cyclicArcF F 5 5))
    (h35 : TNGenInvDerivable G 𝒟 (cyclicArcF F 3 5 \ cyclicArcI I 3 5) (cyclicArcF F 3 5)) :
    TNGenInvDerivable G 𝒟 X_T P_T := by
  let 𝒜 : Finset (Fin 6 × ℕ) := { (0, 2), (5, 4), (0, 4), (5, 5), (3, 5) }
  refine TNGenInvDerivable.tnCyclicTNGenInv (L := 5) (by omega) F I 𝒜
    hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
    (fun a ha => by
      simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun a ha => by
      simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact h02
      · exact h54
      · exact h04
      · exact h55
      · exact h35)
    ?_
  -- Rotate to `[5, 0, 1, 2, 3, 4]`, take `a = [5, 0, 1, 2, 3]`, `b = [4]`, `k = 0`!
  -- Glue `[3, 4, 5, 0, 1]` and `[0, 1, 2, 3]` across overlap `[0, 1]` via `MonomialKnown.glue`!
  refine ⟨[0, 1, 2, 3, 4], [5], [5, 0, 1, 2, 3], [4], 0, rfl, rfl, ?_, ?_⟩
  · exact MonomialKnown.prem ⟨(5, 5), by simp [𝒜], rfl⟩
  · have hW : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} [0, 1] :=
      MonomialKnown.prem ⟨(0, 2), by simp [𝒜], rfl⟩
    have hL : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} ([3, 4, 5] ++ [0, 1]) :=
      MonomialKnown.prem ⟨(3, 5), by simp [𝒜], rfl⟩
    have hR : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} ([0, 1] ++ [2, 3]) :=
      MonomialKnown.prem ⟨(0, 4), by simp [𝒜], rfl⟩
    have hGlue : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} ([3, 4, 5] ++ [0, 1] ++ [2, 3]) :=
      MonomialKnown.glue hL hW hR
    have h54w : MonomialKnown {w | ∃ a ∈ 𝒜, w = cycleWord 5 a.1 a.2} [5, 0, 1, 2] :=
      MonomialKnown.prem ⟨(5, 4), by simp [𝒜], rfl⟩
    have hEq : (List.replicate (0 + 1) (([5, 0, 1, 2, 3] : List (Fin 6)) ++ [4])).flatten ++
        [5, 0, 1, 2, 3] = [5, 0, 1, 2] ++ ([3, 4, 5] ++ [0, 1] ++ [2, 3]) := by decide
    rw [hEq]; exact MonomialKnown.concat h54w hGlue

/-- **Level-6 Diamond `LFS` (`TCDiamondFrontier`) embeds directly into `TNGenInvIdentifies` via
`tnMultiSplitLFS`!** -/
theorem diamond_TNGenInv_of_LFS {k : ℕ} (_hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    (J : Finset (Fin k)) (Ps : Finset (Finset (Fin k)))
    (hPs_mem : ∀ S ∈ Ps, S ∈ ℱ)
    (hPs_disj : (Ps : Set (Finset (Fin k))).PairwiseDisjoint id)
    (hPs_J : ∀ S ∈ Ps, Disjoint S J)
    (hDiag : Relation.ReflTransGen (FullSwapStep ℱ)
      (fun _ => false, false) (fun i => decide (i ∈ Ps.biUnion id), true))
    (hSplit : Relation.ReflTransGen (SwapStep J ℱ)
      (fun i => decide (i ∈ Ps.biUnion id ∪ J), true) (fun i => decide (i ∈ J), true)) :
    TNGenInvIdentifies (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  unfold TNGenInvIdentifies
  have hU : Finset.univ \ (∅ : Finset (Fin (k + 2))) = Finset.univ := by simp
  rw [hU]
  let F_A : Finset (Fin (k + 2)) := {vA k}
  let F_W : Finset (Fin (k + 2)) := {vE k}
  let F : Fin k → Finset (Fin (k + 2)) := fun i => {vB i}
  let I_A : Finset (Fin (k + 2)) := {vA k}
  let I_W : Finset (Fin (k + 2)) := ∅
  let I : Fin k → Finset (Fin (k + 2)) := fun i => {vB i}
  let D_anc : Fin k → Finset (Fin (k + 2)) := fun _ => {vA k}
  have hvA_ne_vB : ∀ i : Fin k, vA k ≠ vB i := fun i h => by
    have := congrArg Fin.val h; simp [vA, vB] at this
  have hvA_ne_vE : vA k ≠ vE k := fun h => by
    have := congrArg Fin.val h; simp [vA, vE] at this
  have hvB_ne_vE : ∀ i : Fin k, vB i ≠ vE k := fun i h => by
    have := congrArg Fin.val h; simp [vB, vE] at this; omega
  have hvB_inj : ∀ i j : Fin k, i ≠ j → vB i ≠ vB j := fun i j hne h => by
    have := congrArg Fin.val h; simp [vB] at this; exact hne (Fin.ext this)
  have hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = Finset.univ := by
    ext v; simp only [F_A, F_W, F, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, iff_true]
    by_cases h0 : v.val = 0
    · left; left; exact Fin.ext h0
    · by_cases hE : v.val = k + 1
      · right; exact Fin.ext hE
      · left; right; refine ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
  have hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = Finset.univ \ {vE k} := by
    ext v; simp only [I_A, I_W, I, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.notMem_empty, or_false, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact hvA_ne_vE
      · exact hvB_ne_vE i
    · intro hne
      by_cases h0 : v.val = 0
      · left; exact Fin.ext h0
      · right
        have hlt : v.val < k + 1 := by
          have : v.val ≠ k + 1 := fun h => hne (Fin.ext h)
          omega
        exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
  have hpathLFS : MultiSplitLFSPath D_anc J ℱ := by
    refine ⟨true, Ps, by simp, hPs_mem, hPs_disj, hPs_J, hDiag, ?_⟩
    have hlift : ∀ st₁ st₂, Relation.ReflTransGen (SwapStep J ℱ) st₁ st₂ →
        Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ) st₁ st₂ := by
      intro st₁ st₂ hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rcases hst with ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
        refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, _⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, _⟩
        rcases hSJ with hsub | hdisj
        · exact (Finset.mem_sdiff.mp hj).2 (hsub (Finset.mem_sdiff.mp hj).1)
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
    exact hlift _ _ hSplit
  refine TNGenInvDerivable.tnMultiSplitLFS (F_A := F_A) (F_W := F_W) (I_A := I_A) (I_W := I_W)
    (F := F) (I := I) (D_anc := D_anc) J ℱ
    (Finset.subset_univ _) hF_part
    (fun i => Finset.disjoint_singleton.mpr (hvA_ne_vB i))
    (Finset.disjoint_singleton.mpr hvA_ne_vE)
    (fun i j hne => Finset.disjoint_singleton.mpr (hvB_inj i j hne))
    (fun i => Finset.disjoint_singleton.mpr (hvB_ne_vE i))
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    hI_part
    (fun i => Finset.disjoint_singleton.mpr (hvA_ne_vB i))
    (Finset.disjoint_empty_right _)
    (fun i j hne => Finset.disjoint_singleton.mpr (hvB_inj i j hne))
    (fun _ => Finset.disjoint_empty_right _)
    Finset.subset_union_left
    (fun _ => Finset.subset_union_left)
    (Finset.empty_subset _)
    (fun _ => le_rfl)
    ?_ ?_ ?_ ?_ ?_ hpathLFS
  · intro v hv
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact h1
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩
      have huA : u = vA k := Finset.mem_singleton.mp hu
      subst huA
      simp only [diamondGraph, diamondDir, vA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir
      omega
  · intro i v hv
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact Finset.mem_union_right _ h1
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩
      have huB : u = vB i := Finset.mem_singleton.mp hu
      subst huB
      simp only [diamondGraph, diamondDir, vB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir
      have hv0 : v.val = 0 := by omega
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext hv0))
  · intro v hv
    have hvNotE : v ≠ vE k := by
      have h1 := (Finset.mem_inter.mp hv).2
      simpa using (Finset.mem_sdiff.mp h1).2
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact absurd (Finset.mem_singleton.mp h1) hvNotE
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩
      have huE : u = vE k := Finset.mem_singleton.mp hu
      subst huE
      simp only [diamondGraph, diamondDir, vE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir
      have hlo : 1 ≤ v.val := by omega
      have hhi : v.val ≤ k := by omega
      let i : Fin k := ⟨v.val - 1, by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_singleton.mpr (Fin.ext (by simp [vB, i]; omega))⟩)
  · -- `K` premise: `((F_A ∪ Fall) \ I_A, univ \ (F_A ∪ Fall)) = (branchSet k, {vE k})`!
    have hX_K : (F_A ∪ Finset.univ.biUnion F) \ I_A = branchSet k := by
      ext v; simp only [F_A, I_A, F, branchSet, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | ⟨i, rfl⟩, hne⟩
        · exact absurd rfl hne
        · exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Or.inr ⟨i, rfl⟩, (hvA_ne_vB i).symm⟩
    have hP_K : F_A ∪ Finset.univ.biUnion F = Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := by
      ext v; simp only [F_A, F, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact hvA_ne_vE
        · exact hvB_ne_vE i
      · intro hne
        by_cases h0 : v.val = 0
        · left; exact Fin.ext h0
        · right
          have hlt : v.val < k + 1 := by
            have : v.val ≠ k + 1 := fun h => hne (Fin.ext h)
            omega
          exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
    rw [hX_K, hP_K]
    exact TNGenInvDerivable.input (p := (branchSet k, {vE k}))
      (Finset.mem_insert_self _ _)
      (Finset.disjoint_right.mpr fun v hvE hvB => by
        rw [Finset.mem_singleton.mp hvE] at hvB
        rcases Finset.mem_image.mp hvB with ⟨i, _, hi⟩
        exact hvB_ne_vE i hi)
  · -- `X_S` premises for `S ∈ ℱ`!
    intro S hS
    have hX_S : (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) = {vE k} := by
      ext v; simp only [F, I, F_W, I_W, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩ | rfl, hnot⟩
        · exact absurd ⟨i, hi, rfl⟩ hnot
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, ?_⟩
        rintro ⟨i, _, hi⟩
        exact hvB_ne_vE i hi.symm
    have hP_S : S.biUnion F ∪ F_W =
        Finset.univ \ (Finset.univ \ (S.image (vB (k := k)) ∪ {vE k})) := by
      ext v; simp only [F, F_W, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_not]
      constructor
      · rintro (⟨i, hiS, rfl⟩ | rfl)
        · exact Or.inl ⟨i, hiS, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨i, hiS, rfl⟩ | rfl)
        · exact Or.inl ⟨i, hiS, rfl⟩
        · exact Or.inr rfl
    rw [hX_S, hP_S]
    exact TNGenInvDerivable.input (p := ({vE k}, Finset.univ \ (S.image (vB (k := k)) ∪ {vE k})))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
      (Finset.disjoint_left.mpr fun v hvE hvY => by
        rw [Finset.mem_singleton.mp hvE] at hvY
        exact (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

/-- **Concrete Benchmark Verification (Levels 2–6):**
`G5` & `G5_conf` (Level-2 `TCPlus`), `G37` (Level-3/4 `TCPlus2`/`TCUnified`),
`G7_MS` (Level-5 `TCMultiSplit`), and `G6_Cycle5` (Level-6 `TCLevel6`) are ALL derivable in ONE
single unified calculus `TNGenInvIdentifies` (alongside `diamond_TNGenInv_of_LFS`,
`admgWSplitMCT_TNGenInv`, and `admgCyclic6Nilp_TNGenInv`)! -/
theorem g5_target_TNGenInvIdentifies :
    TNGenInvIdentifies G5 S4 {4} ∅ :=
  TCPlusDerivable.toTNGenInv g5_target_TCPlusIdentifies

theorem g5_conf_target_TNGenInvIdentifies :
    TNGenInvIdentifies G5_conf S4 {4} ∅ :=
  TCPlusDerivable.toTNGenInv g5_conf_target_TCPlusIdentifies

theorem g37_target_TNGenInvIdentifies :
    TNGenInvIdentifies G37 S5_37 {4} ∅ :=
  TCUnifiedDerivable.toTNGenInv g37_target_TCUnifiedIdentifies

theorem g6_cycle5_target_TNGenInvIdentifies :
    TNGenInvIdentifies G6_Cycle5 S5_Cycle5 {5} ∅ :=
  TCLevel6Derivable.toTNGenInv g6_cycle5_target_TCLevel6Identifies

theorem g7_ms_target_TNGenInvIdentifies :
    TNGenInvIdentifies G7_MS S7_MS {6} ∅ :=
  TCMultiSplitDerivable.toTNGenInv g7_ms_target_TCMultiSplitIdentifies

end GrandUnifiedCalculus

end TCTNGenInv
end Causality
