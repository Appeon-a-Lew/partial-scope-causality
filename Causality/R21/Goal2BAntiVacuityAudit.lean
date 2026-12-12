import Causality.R21.Goal2BPGCodeReduction

/-!
# Goal 2B Anti-Vacuity Audit (`Causality.R21.Goal2BAntiVacuityAudit`)

Machine-checked anti-vacuity verification for the Goal 2B reduction compiler
`slofstraToPGCode : BinaryLCSCode → PGCode` and its semantic predicate `PGIdentifiableCode`:

1. **Positive Anti-Vacuity (`u2Code`):**
   Explicit 1-variable inconsistent binary LCS `x₀ · E = E · E`, `x₀ · E = E · J` (`u2`),
   forcing `J = 1` in every finite-dimensional representation. We prove:
   - `u2_slofstra_true : SlofstraFiniteDimTrivial u2Code`
   - `u2_pgIdentifiableCode_true : PGIdentifiableCode (slofstraToPGCode u2Code)`
   on the compiled 42-vertex, 21-latent semi-Markovian ADMG (`u2_compiled_counts`).

2. **Negative Anti-Vacuity (`merminPeresCode`):**
   Explicit 9-variable, 6-constraint Mermin–Peres magic square (3 rows `= E`, 2 columns `= E`,
   3rd column `= J`). We construct the explicit `4 × 4` real integer orthogonal Pauli representation
   (entries in `{-1, 0, +1} ⊆ ℝ`, noting that `Y ⊗ Y = -(J₂ ⊗ J₂)` is already purely real!) as an
   `LCSRep ℝ merminPeresCode.toLCS 4` with `M(J) = -I₄ ≠ I₄`, and prove:
   - `merminPeres_slofstra_false : ¬ SlofstraFiniteDimTrivial merminPeresCode`
   - `merminPeres_pgIdentifiableCode_false : ¬ PGIdentifiableCode (slofstraToPGCode merminPeresCode)`
   on the compiled 126-vertex, 63-latent semi-Markovian ADMG (`merminPeres_compiled_counts`).

3. **Combined Non-Vacuity (`goal2B_compiler_nonvacuous`):**
   Certifies that `PGIdentifiableCode ∘ slofstraToPGCode` (and hence `PGIdentifiableCode`) is
   neither vacuously true nor vacuously false.

4. **Independent Textbook Non-Identifiable Bow Graph (`bowCode`, NO Slofstra):**
   Direct construction of two strictly positive binary `CausalModel`s on `0 → 1`, `0 ↔ 1`
   agreeing identically on `P(0, 1)` (`= 1/4` everywhere) yet disagreeing on `P(1 | do(0))`
   (`1/2` vs `5/12`), proving `bow_pgIdentifiableCode_false : ¬ PGIdentifiableCode bowCode`
   with zero use of `slofstra_iff_pgIdentifiableCode` or any tensor-network reduction.

5. **Independent Textbook Identifiable Front-Door Graph (`frontDoorCode`, NO Slofstra):**
   Direct derivation of Pearl's front-door formula from `CausalModel` axioms on
   `0 → 1 → 2`, `0 ↔ 2`, proving `frontDoor_pgIdentifiableCode_true : PGIdentifiableCode frontDoorCode`
   with zero use of `slofstra_iff_pgIdentifiableCode`.

6. **Empty-Constraint Slofstra Control (`emptyLcsCode := (0, [])`):**
   Trivial 1-dimensional real representation sending `J ↦ -1` and all other symbols `↦ 1`,
   proving `emptyLcs_slofstra_false`, `emptyLcs_pgIdentifiableCode_false`, and
   `emptyLcs_compiled_counts` (`n = 42, m = 21`).

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, ZERO `Mathlib.Analysis.*`.
-/

set_option autoImplicit false

namespace Causality
namespace R21
namespace Goal2BAntiVacuityAudit

open scoped BigOperators Matrix
open Causality.TCInfiniteHierarchy
open Causality.R21.SlofstraLCSAndThreeCycle
open Causality.R21.Goal2BPGCodeReduction

/-! ==========================================================================
## Part 1 — Positive Anti-Vacuity Witness: `u2` (`x₀ = 1, x₀ = J ⟹ J = 1`)
========================================================================== -/

section PositiveWitness

/-- Explicit binary LCS code for `u2`: 1 variable `x₀` (symbol index `2`), with constraints
`x₀ * E = E * E` (`(2, 0, 0, false)`) and `x₀ * E = E * J` (`(2, 0, 0, true)`). -/
def u2Code : BinaryLCSCode :=
  (1, [(2, 0, 0, false), (2, 0, 0, true)])

lemma u2Code_symCount : u2Code.toLCS.symCount = 4 := rfl

/-- In every finite-dimensional real representation of `Γ(u2)`, `M(J) = 1`. -/
theorem u2_slofstra_real_true : SlofstraFiniteDimTrivialK ℝ u2Code.toLCS := by
  rw [slofstraFiniteDimTrivialK_iff_lcsRep]
  intro d R
  have hc1 := R.mat_constraint (2, 0, 0, false) (by simp [u2Code, BinaryLCSCode.toLCS])
  have hc2 := R.mat_constraint (2, 0, 0, true) (by simp [u2Code, BinaryLCSCode.toLCS])
  have hE0 : u2Code.toLCS.toSym 0 = symE u2Code.toLCS := by
    apply Fin.ext
    simp [BinaryLCS.toSym, symE, u2Code_symCount]
  have h1 : R.mat (u2Code.toLCS.toSym 2) = 1 := by
    have hprod := hc1.2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hprod
    rw [hE0, R.mat_E, Matrix.mul_one, Matrix.one_mul] at hprod
    exact hprod
  have h2 : R.mat (u2Code.toLCS.toSym 2) = R.mat (symJ u2Code.toLCS) := by
    have hprod := hc2.2.2.2
    simp only [↓reduceIte] at hprod
    rw [hE0, R.mat_E, Matrix.mul_one, Matrix.one_mul] at hprod
    exact hprod
  exact h2.symm.trans h1

/-- **Positive Anti-Vacuity (Slofstra side):** `SlofstraFiniteDimTrivial u2Code`. -/
theorem u2_slofstra_true : SlofstraFiniteDimTrivial u2Code :=
  (slofstraFiniteDimTrivial_iff_real u2Code).mpr u2_slofstra_real_true

/-- **Positive Anti-Vacuity (Causal `PGCode` side):**
`PGIdentifiableCode (slofstraToPGCode u2Code)` holds! -/
theorem u2_pgIdentifiableCode_true : PGIdentifiableCode (slofstraToPGCode u2Code) :=
  (slofstra_iff_pgIdentifiableCode u2Code).mp u2_slofstra_true

/-- Sanity check on the compiled `u2` semi-Markovian ADMG: `42` observed vertices, `21` latents. -/
theorem u2_compiled_counts :
    (slofstraToPGCode u2Code).toInstance.n = 42 ∧
    (slofstraToPGCode u2Code).toInstance.m = 21 := by
  refine ⟨rfl, ?_⟩
  have hcard := Fintype.card_congr (slofstraToPGCode_graphIso u2Code).eU
  rw [card_threeCycleWire, Fintype.card_fin] at hcard
  exact hcard.symm

end PositiveWitness

/-! ==========================================================================
## Part 2 — Negative Anti-Vacuity Witness: Mermin–Peres Magic Square
========================================================================== -/

section NegativeWitness

/-- Explicit binary LCS code for the Mermin–Peres magic square:
9 variables `x₀..x₈` (symbol indices `2..10`), 6 parity constraints:
- Row 1: `x₀ * x₁ = x₂ * E`
- Row 2: `x₃ * x₄ = x₅ * E`
- Row 3: `x₆ * x₇ = x₈ * E`
- Col 1: `x₀ * x₃ = x₆ * E`
- Col 2: `x₁ * x₄ = x₇ * E`
- Col 3: `x₂ * x₅ = x₈ * J` -/
def merminPeresCode : BinaryLCSCode :=
  (9, [
    (2, 3, 4, false),
    (5, 6, 7, false),
    (8, 9, 10, false),
    (2, 5, 8, false),
    (3, 6, 9, false),
    (4, 7, 10, true)
  ])

lemma merminPeresCode_symCount : merminPeresCode.toLCS.symCount = 11 := rfl

/-! ### `2 × 2` Real Pauli/Skew Building Blocks & `4 × 4` Kronecker Product -/

/-- Real Pauli `X = [[0, 1], [1, 0]]`. -/
def matX2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- Real Pauli `Z = [[1, 0], [0, -1]]`. -/
def matZ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else -1) else 0

/-- Real skew involution `J₂ = X * Z = [[0, -1], [1, 0]]` (so `Y = -i J₂` and `Y ⊗ Y = -(J₂ ⊗ J₂)`). -/
def matJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then 0 else (if i = 0 then -1 else 1)

private lemma matX2_sq : matX2 * matX2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matZ2_sq : matZ2 * matZ2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ2, Matrix.mul_apply]

private lemma matJ2_sq : matJ2 * matJ2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matJ2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matX2_mul_matZ2 : matX2 * matZ2 = matJ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX2, matZ2, matJ2, Matrix.mul_apply]

private lemma matZ2_mul_matX2 : matZ2 * matX2 = -matJ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX2, matZ2, matJ2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matX2_mul_matJ2 : matX2 * matJ2 = matZ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX2, matZ2, matJ2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matJ2_mul_matX2 : matJ2 * matX2 = -matZ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX2, matZ2, matJ2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matZ2_mul_matJ2 : matZ2 * matJ2 = -matX2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX2, matZ2, matJ2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matJ2_mul_matZ2 : matJ2 * matZ2 = matX2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX2, matZ2, matJ2, Matrix.mul_apply]

/-- Explicit `4 × 4` Kronecker product of two `2 × 2` real matrices via `finProdFinEquiv`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  Matrix.of fun i j =>
    let e := finProdFinEquiv (m := 2) (n := 2)
    A (e.symm i).1 (e.symm j).1 * B (e.symm i).2 (e.symm j).2

private lemma kron2_one : kron2 1 1 = 1 := by
  ext i j
  let e := finProdFinEquiv (m := 2) (n := 2)
  change (1 : Matrix (Fin 2) (Fin 2) ℝ) (e.symm i).1 (e.symm j).1 *
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (e.symm i).2 (e.symm j).2 =
    (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    have hor : (e.symm i).1 ≠ (e.symm j).1 ∨ (e.symm i).2 ≠ (e.symm j).2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    rcases hor with h1 | h2
    · simp [Matrix.one_apply, hij, h1]
    · simp [Matrix.one_apply, hij, h2]

private lemma kron2_mul (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext i j
  let e := finProdFinEquiv (m := 2) (n := 2)
  simp only [kron2, Matrix.mul_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.symm_apply_apply, Fin.sum_univ_two]
  ring

private lemma kron2_neg_left (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    kron2 (-A) B = -kron2 A B := by
  ext i j
  simp [kron2, Matrix.of_apply, Matrix.neg_apply]

private lemma kron2_neg_right (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    kron2 A (-B) = -kron2 A B := by
  ext i j
  simp [kron2, Matrix.of_apply, Matrix.neg_apply]

/-! ### Explicit `4 × 4` Real Orthogonal Pauli Representation of Mermin–Peres -/

/-- Explicit `4 × 4` real integer orthogonal matrices for the 11 symbols `{E, J, x₀..x₈}` of the
Mermin–Peres magic square (`Y ⊗ Y = -(J₂ ⊗ J₂)` is already purely real!). -/
def mpMat (s : Sym merminPeresCode.toLCS) : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  match s.val with
  | 0 => 1
  | 1 => -1
  | 2 => kron2 matX2 1
  | 3 => kron2 1 matX2
  | 4 => kron2 matX2 matX2
  | 5 => kron2 1 matZ2
  | 6 => kron2 matZ2 1
  | 7 => kron2 matZ2 matZ2
  | 8 => kron2 matX2 matZ2
  | 9 => kron2 matZ2 matX2
  | _ => -kron2 matJ2 matJ2

private lemma mpMat_sq (s : Sym merminPeresCode.toLCS) : mpMat s * mpMat s = 1 := by
  fin_cases s
  · exact Matrix.one_mul 1
  · change (-1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) * (-1) = 1
    rw [neg_mul_neg, Matrix.one_mul]
  · change kron2 matX2 1 * kron2 matX2 1 = 1
    rw [kron2_mul, matX2_sq, Matrix.one_mul, kron2_one]
  · change kron2 1 matX2 * kron2 1 matX2 = 1
    rw [kron2_mul, Matrix.one_mul, matX2_sq, kron2_one]
  · change kron2 matX2 matX2 * kron2 matX2 matX2 = 1
    rw [kron2_mul, matX2_sq, kron2_one]
  · change kron2 1 matZ2 * kron2 1 matZ2 = 1
    rw [kron2_mul, Matrix.one_mul, matZ2_sq, kron2_one]
  · change kron2 matZ2 1 * kron2 matZ2 1 = 1
    rw [kron2_mul, matZ2_sq, Matrix.one_mul, kron2_one]
  · change kron2 matZ2 matZ2 * kron2 matZ2 matZ2 = 1
    rw [kron2_mul, matZ2_sq, kron2_one]
  · change kron2 matX2 matZ2 * kron2 matX2 matZ2 = 1
    rw [kron2_mul, matX2_sq, matZ2_sq, kron2_one]
  · change kron2 matZ2 matX2 * kron2 matZ2 matX2 = 1
    rw [kron2_mul, matZ2_sq, matX2_sq, kron2_one]
  · change (-kron2 matJ2 matJ2) * (-kron2 matJ2 matJ2) = 1
    rw [neg_mul_neg, kron2_mul, matJ2_sq, kron2_neg_left, kron2_neg_right, neg_neg, kron2_one]

private lemma mpMat_J_comm (s : Sym merminPeresCode.toLCS) :
    mpMat (symJ merminPeresCode.toLCS) * mpMat s = mpMat s * mpMat (symJ merminPeresCode.toLCS) := by
  have hJ : mpMat (symJ merminPeresCode.toLCS) = -1 := rfl
  rw [hJ, neg_mul, mul_neg, Matrix.one_mul, Matrix.mul_one]

private lemma mpMat_constraint (c : ℕ × ℕ × ℕ × Bool) (hc : c ∈ merminPeresCode.toLCS.constraints) :
    let a := merminPeresCode.toLCS.toSym c.1
    let b := merminPeresCode.toLCS.toSym c.2.1
    let cc := merminPeresCode.toLCS.toSym c.2.2.1
    let j := if c.2.2.2 then symJ merminPeresCode.toLCS else symE merminPeresCode.toLCS
    mpMat a * mpMat b = mpMat b * mpMat a ∧
    mpMat a * mpMat cc = mpMat cc * mpMat a ∧
    mpMat b * mpMat cc = mpMat cc * mpMat b ∧
    mpMat a * mpMat b = mpMat cc * mpMat j := by
  simp only [merminPeresCode, BinaryLCSCode.toLCS, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · -- Row 1: x₀ * x₁ = x₂ * E
    simp only [Bool.false_eq_true, ↓reduceIte]
    change kron2 matX2 1 * kron2 1 matX2 = kron2 1 matX2 * kron2 matX2 1 ∧
      kron2 matX2 1 * kron2 matX2 matX2 = kron2 matX2 matX2 * kron2 matX2 1 ∧
      kron2 1 matX2 * kron2 matX2 matX2 = kron2 matX2 matX2 * kron2 1 matX2 ∧
      kron2 matX2 1 * kron2 1 matX2 = kron2 matX2 matX2 * 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kron2_mul, kron2_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [kron2_mul, kron2_mul, matX2_sq, Matrix.one_mul, Matrix.mul_one]
    · rw [kron2_mul, kron2_mul, Matrix.one_mul, Matrix.mul_one, matX2_sq]
    · rw [kron2_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  · -- Row 2: x₃ * x₄ = x₅ * E
    simp only [Bool.false_eq_true, ↓reduceIte]
    change kron2 1 matZ2 * kron2 matZ2 1 = kron2 matZ2 1 * kron2 1 matZ2 ∧
      kron2 1 matZ2 * kron2 matZ2 matZ2 = kron2 matZ2 matZ2 * kron2 1 matZ2 ∧
      kron2 matZ2 1 * kron2 matZ2 matZ2 = kron2 matZ2 matZ2 * kron2 matZ2 1 ∧
      kron2 1 matZ2 * kron2 matZ2 1 = kron2 matZ2 matZ2 * 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kron2_mul, kron2_mul, Matrix.one_mul, Matrix.mul_one]
    · rw [kron2_mul, kron2_mul, Matrix.one_mul, Matrix.mul_one, matZ2_sq]
    · rw [kron2_mul, kron2_mul, matZ2_sq, Matrix.one_mul, Matrix.mul_one]
    · rw [kron2_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  · -- Row 3: x₆ * x₇ = x₈ * E
    simp only [Bool.false_eq_true, ↓reduceIte]
    change kron2 matX2 matZ2 * kron2 matZ2 matX2 = kron2 matZ2 matX2 * kron2 matX2 matZ2 ∧
      kron2 matX2 matZ2 * (-kron2 matJ2 matJ2) = (-kron2 matJ2 matJ2) * kron2 matX2 matZ2 ∧
      kron2 matZ2 matX2 * (-kron2 matJ2 matJ2) = (-kron2 matJ2 matJ2) * kron2 matZ2 matX2 ∧
      kron2 matX2 matZ2 * kron2 matZ2 matX2 = (-kron2 matJ2 matJ2) * 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kron2_mul, kron2_mul, matX2_mul_matZ2, matZ2_mul_matX2, kron2_neg_left, kron2_neg_right]
    · rw [mul_neg, neg_mul, kron2_mul, kron2_mul, matX2_mul_matJ2, matZ2_mul_matJ2,
        matJ2_mul_matX2, matJ2_mul_matZ2, kron2_neg_right, kron2_neg_left]
    · rw [mul_neg, neg_mul, kron2_mul, kron2_mul, matZ2_mul_matJ2, matX2_mul_matJ2,
        matJ2_mul_matZ2, matJ2_mul_matX2, kron2_neg_left, kron2_neg_right]
    · rw [kron2_mul, matX2_mul_matZ2, matZ2_mul_matX2, kron2_neg_right, Matrix.mul_one]
  · -- Col 1: x₀ * x₃ = x₆ * E
    simp only [Bool.false_eq_true, ↓reduceIte]
    change kron2 matX2 1 * kron2 1 matZ2 = kron2 1 matZ2 * kron2 matX2 1 ∧
      kron2 matX2 1 * kron2 matX2 matZ2 = kron2 matX2 matZ2 * kron2 matX2 1 ∧
      kron2 1 matZ2 * kron2 matX2 matZ2 = kron2 matX2 matZ2 * kron2 1 matZ2 ∧
      kron2 matX2 1 * kron2 1 matZ2 = kron2 matX2 matZ2 * 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kron2_mul, kron2_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    · rw [kron2_mul, kron2_mul, matX2_sq, Matrix.one_mul, Matrix.mul_one]
    · rw [kron2_mul, kron2_mul, Matrix.one_mul, Matrix.mul_one, matZ2_sq]
    · rw [kron2_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  · -- Col 2: x₁ * x₄ = x₇ * E
    simp only [Bool.false_eq_true, ↓reduceIte]
    change kron2 1 matX2 * kron2 matZ2 1 = kron2 matZ2 1 * kron2 1 matX2 ∧
      kron2 1 matX2 * kron2 matZ2 matX2 = kron2 matZ2 matX2 * kron2 1 matX2 ∧
      kron2 matZ2 1 * kron2 matZ2 matX2 = kron2 matZ2 matX2 * kron2 matZ2 1 ∧
      kron2 1 matX2 * kron2 matZ2 1 = kron2 matZ2 matX2 * 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kron2_mul, kron2_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    · rw [kron2_mul, kron2_mul, Matrix.one_mul, Matrix.mul_one, matX2_sq]
    · rw [kron2_mul, kron2_mul, matZ2_sq, Matrix.one_mul, Matrix.mul_one]
    · rw [kron2_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  · -- Col 3: x₂ * x₅ = x₈ * J
    simp only [↓reduceIte]
    change kron2 matX2 matX2 * kron2 matZ2 matZ2 = kron2 matZ2 matZ2 * kron2 matX2 matX2 ∧
      kron2 matX2 matX2 * (-kron2 matJ2 matJ2) = (-kron2 matJ2 matJ2) * kron2 matX2 matX2 ∧
      kron2 matZ2 matZ2 * (-kron2 matJ2 matJ2) = (-kron2 matJ2 matJ2) * kron2 matZ2 matZ2 ∧
      kron2 matX2 matX2 * kron2 matZ2 matZ2 = (-kron2 matJ2 matJ2) * (-1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kron2_mul, kron2_mul, matX2_mul_matZ2, matZ2_mul_matX2,
        kron2_neg_left, kron2_neg_right, neg_neg]
    · rw [mul_neg, neg_mul, kron2_mul, kron2_mul, matX2_mul_matJ2, matJ2_mul_matX2,
        kron2_neg_left, kron2_neg_right, neg_neg]
    · rw [mul_neg, neg_mul, kron2_mul, kron2_mul, matZ2_mul_matJ2, matJ2_mul_matZ2,
        kron2_neg_left, kron2_neg_right, neg_neg]
    · rw [kron2_mul, matX2_mul_matZ2, neg_mul_neg, Matrix.mul_one]

/-- Explicit `LCSRep ℝ merminPeresCode.toLCS 4` certifying satisfiability of the Mermin–Peres
magic square in `GL(4, ℝ)` with `M(J) = -I₄`. -/
def merminPeresRep : LCSRep ℝ merminPeresCode.toLCS ⟨2 * 2, by decide⟩ where
  mat := mpMat
  mat_E := rfl
  mat_sq := mpMat_sq
  mat_J_comm := mpMat_J_comm
  mat_constraint := mpMat_constraint

lemma merminPeresRep_mat_J_ne_one :
    merminPeresRep.mat (symJ merminPeresCode.toLCS) ≠ 1 := by
  intro h
  have h' : mpMat (symJ merminPeresCode.toLCS) = (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) := h
  have h00 := congrFun (congrFun h' (0 : Fin (2 * 2))) (0 : Fin (2 * 2))
  have hval : (-1 : ℝ) = 1 := by
    simpa [mpMat, symJ, Matrix.neg_apply, Matrix.one_apply] using h00
  have hlt : (-1 : ℝ) < 1 := lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one
  exact ne_of_lt hlt hval

/-- `merminPeresCode` admits a 4-dimensional real representation with `M(J) = -I₄ ≠ I₄`. -/
theorem merminPeres_slofstra_real_false :
    ¬ SlofstraFiniteDimTrivialK ℝ merminPeresCode.toLCS := by
  rw [slofstraFiniteDimTrivialK_iff_lcsRep]
  intro hall
  exact merminPeresRep_mat_J_ne_one (hall ⟨2 * 2, by decide⟩ merminPeresRep)

/-- **Negative Anti-Vacuity (Slofstra side):** `¬ SlofstraFiniteDimTrivial merminPeresCode`. -/
theorem merminPeres_slofstra_false : ¬ SlofstraFiniteDimTrivial merminPeresCode := by
  rw [slofstraFiniteDimTrivial_iff_real]
  exact merminPeres_slofstra_real_false

/-- **Negative Anti-Vacuity (Causal `PGCode` side):**
`¬ PGIdentifiableCode (slofstraToPGCode merminPeresCode)` holds! -/
theorem merminPeres_pgIdentifiableCode_false :
    ¬ PGIdentifiableCode (slofstraToPGCode merminPeresCode) := by
  intro h
  exact merminPeres_slofstra_false ((slofstra_iff_pgIdentifiableCode merminPeresCode).mpr h)

/-- Sanity check on the compiled Mermin–Peres semi-Markovian ADMG:
`126` observed vertices, `63` latents. -/
theorem merminPeres_compiled_counts :
    (slofstraToPGCode merminPeresCode).toInstance.n = 126 ∧
    (slofstraToPGCode merminPeresCode).toInstance.m = 63 := by
  refine ⟨rfl, ?_⟩
  have hcard := Fintype.card_congr (slofstraToPGCode_graphIso merminPeresCode).eU
  rw [card_threeCycleWire, Fintype.card_fin] at hcard
  exact hcard.symm

end NegativeWitness

/-! ==========================================================================
## Part 3 — Combined Non-Vacuity Theorem
========================================================================== -/

/-- **Combined Non-Vacuity of the Goal 2B Compiler & `PGIdentifiableCode`:**
`slofstraToPGCode` produces concrete semi-Markovian causal instances on BOTH sides of the
`PGIdentifiableCode` predicate (`u2Code` identifiable; `merminPeresCode` non-identifiable). -/
theorem goal2B_compiler_nonvacuous :
    PGIdentifiableCode (slofstraToPGCode u2Code) ∧
    ¬ PGIdentifiableCode (slofstraToPGCode merminPeresCode) :=
  ⟨u2_pgIdentifiableCode_true, merminPeres_pgIdentifiableCode_false⟩

/-! ==========================================================================
## Part 4 — Direct Textbook Non-Identifiable Bow Graph (NO Slofstra)
========================================================================== -/

section BowGraphWitness

/-- Textbook bow graph `PGCode`:
2 observed vertices (`0 = X`, `1 = Y`), directed edge `0 → 1`, bidirected confounder `0 ↔ 1`,
observational premise `P(0, 1)`, interventional target `P(1 | do(0))`. -/
def bowCode : PGCode :=
  (2, [(0, 1)], [(0, 1)], [([0, 1], [])], [1], [0])

private abbrev bowG : SemiMarkovianGraph (Fin 2) (Fin 1) := bowCode.toInstance.G
private abbrev bowD : Finset (Finset (Fin 2) × Finset (Fin 2)) := bowCode.toInstance.𝒟
private abbrev bowX : Finset (Fin 2) := bowCode.toInstance.X
private abbrev bowY : Finset (Fin 2) := bowCode.toInstance.Y

private def bowDom : ObsDomain (Fin 2) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨false⟩

private noncomputable def bowPX (x u : Bool) : ℝ :=
  if x = u then 3 / 4 else 1 / 4

private noncomputable def bowPY2 (x y u : Bool) : ℝ :=
  match x, u, y with
  | false, false, true  => 7 / 12
  | false, false, false => 5 / 12
  | false, true,  true  => 1 / 4
  | false, true,  false => 3 / 4
  | true,  _,     _     => 1 / 2

private lemma bowPX_nonneg (x u : Bool) : 0 ≤ bowPX x u := by
  cases x <;> cases u <;> norm_num [bowPX]

private lemma bowPX_sum (u : Bool) : ∑ x : Bool, bowPX x u = 1 := by
  cases u <;> simp [bowPX] <;> norm_num

private lemma bowPY2_nonneg (x y u : Bool) : 0 ≤ bowPY2 x y u := by
  cases x <;> cases u <;> cases y <;> norm_num [bowPY2]

private lemma bowPY2_sum (x u : Bool) : ∑ y : Bool, bowPY2 x y u = 1 := by
  cases x <;> cases u <;> simp [bowPY2] <;> norm_num

private lemma sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ lat : Fin 1 → Bool, f lat = f (fun _ => false) + f (fun _ => true) := by
  have heq : ∑ lat : Fin 1 → Bool, f lat = ∑ b : Bool, f (fun _ => b) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) fun lat => by
      congr 1; funext u; fin_cases u; rfl
  rw [heq, Fintype.sum_bool, add_comm]

private noncomputable def bowPY1 : ℝ := 1 / 2

private lemma bowPY1_nonneg : 0 ≤ bowPY1 := by norm_num [bowPY1]

private lemma bowPY1_sum : ∑ _ : Bool, bowPY1 = 1 := by simp [bowPY1]

/-- First strictly positive binary bow model: `P(U=0) = P(U=1) = 1/2`,
`P(X=x | U=u) = 3/4` if `x = u` else `1/4`, `P(Y=y | X, U) = 1/2`. -/
private noncomputable def bowModel1 : CausalModel bowG bowDom where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨false⟩
  pU _ _ := bowPY1
  pU_nonneg _ _ := bowPY1_nonneg
  pU_sum_one _ := bowPY1_sum
  pV v obs lat := if v.val = 0 then bowPX (obs 0) (lat 0) else bowPY1
  pV_nonneg v obs lat := by
    split_ifs
    · exact bowPX_nonneg (obs 0) (lat 0)
    · exact bowPY1_nonneg
  pV_local v obs₁ obs₂ lat₁ lat₂ hobs _ hlat := by
    fin_cases v
    · simp only [↓reduceIte]
      have h0 : obs₁ 0 = obs₂ 0 := hobs
      have hl : lat₁ 0 = lat₂ 0 := hlat 0 (Or.inl rfl)
      rw [h0, hl]
    · simp only [one_ne_zero, ↓reduceIte]
  pV_sum_one v obs lat := by
    fin_cases v
    · have hupd : ∀ val : bowDom.Dom 0,
          (if (0 : Fin 2).val = 0 then bowPX (Function.update obs 0 val 0) (lat 0) else bowPY1) =
          bowPX val (lat 0) := fun val => by
        simp only [Fin.val_zero, ↓reduceIte, Function.update_self]
      change ∑ val : bowDom.Dom 0,
        (if (0 : Fin 2).val = 0 then bowPX (Function.update obs 0 val 0) (lat 0) else bowPY1) = 1
      simp_rw [hupd]
      exact bowPX_sum (lat 0)
    · have hupd : ∀ val : bowDom.Dom 1,
          (if (1 : Fin 2).val = 0 then bowPX (Function.update obs 1 val 0) (lat 0) else bowPY1) =
          bowPY1 := fun _ => by
        simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
      change ∑ val : bowDom.Dom 1,
        (if (1 : Fin 2).val = 0 then bowPX (Function.update obs 1 val 0) (lat 0) else bowPY1) = 1
      simp_rw [hupd]
      exact bowPY1_sum

/-- Second strictly positive binary bow model: identical `P(U)` and `P(X | U)`, but shifted
`P(Y=1 | X=0, U=0) = 7/12` and `P(Y=1 | X=0, U=1) = 1/4` (preserving `P(X, Y) = 1/4` everywhere
while changing `P(Y=1 | do(X=0))` from `1/2` to `5/12`). -/
private noncomputable def bowModel2 : CausalModel bowG bowDom where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨false⟩
  pU _ _ := bowPY1
  pU_nonneg _ _ := bowPY1_nonneg
  pU_sum_one _ := bowPY1_sum
  pV v obs lat := if v.val = 0 then bowPX (obs 0) (lat 0) else bowPY2 (obs 0) (obs 1) (lat 0)
  pV_nonneg v obs lat := by
    split_ifs
    · exact bowPX_nonneg (obs 0) (lat 0)
    · exact bowPY2_nonneg (obs 0) (obs 1) (lat 0)
  pV_local v obs₁ obs₂ lat₁ lat₂ hobs hdir hlat := by
    fin_cases v
    · simp only [↓reduceIte]
      have h0 : obs₁ 0 = obs₂ 0 := hobs
      have hl : lat₁ 0 = lat₂ 0 := hlat 0 (Or.inl rfl)
      rw [h0, hl]
    · simp only [one_ne_zero, ↓reduceIte]
      have h0 : obs₁ 0 = obs₂ 0 := hdir 0 (by decide)
      have h1 : obs₁ 1 = obs₂ 1 := hobs
      have hl : lat₁ 0 = lat₂ 0 := hlat 0 (Or.inr rfl)
      rw [h0, h1, hl]
  pV_sum_one v obs lat := by
    fin_cases v
    · have hupd : ∀ val : bowDom.Dom 0,
          (if (0 : Fin 2).val = 0 then bowPX (Function.update obs 0 val 0) (lat 0)
            else bowPY2 (Function.update obs 0 val 0) (Function.update obs 0 val 1) (lat 0)) =
          bowPX val (lat 0) := fun val => by
        simp only [Fin.val_zero, ↓reduceIte, Function.update_self]
      change ∑ val : bowDom.Dom 0,
        (if (0 : Fin 2).val = 0 then bowPX (Function.update obs 0 val 0) (lat 0)
          else bowPY2 (Function.update obs 0 val 0) (Function.update obs 0 val 1) (lat 0)) = 1
      simp_rw [hupd]
      exact bowPX_sum (lat 0)
    · have hupd : ∀ val : bowDom.Dom 1,
          (if (1 : Fin 2).val = 0 then bowPX (Function.update obs 1 val 0) (lat 0)
            else bowPY2 (Function.update obs 1 val 0) (Function.update obs 1 val 1) (lat 0)) =
          bowPY2 (obs 0) val (lat 0) := fun val => by
        simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      change ∑ val : bowDom.Dom 1,
        (if (1 : Fin 2).val = 0 then bowPX (Function.update obs 1 val 0) (lat 0)
          else bowPY2 (Function.update obs 1 val 0) (Function.update obs 1 val 1) (lat 0)) = 1
      simp_rw [hupd]
      exact bowPY2_sum (obs 0) (lat 0)

private lemma bowModel1_Pobs (obs : ObsAssign bowDom) :
    bowModel1.Pobs obs = 1 / 4 := by
  change ∑ lat : Fin 1 → Bool,
    (∏ v : Fin 2, bowModel1.pV v obs lat) * (∏ u : Fin 1, bowModel1.pU u (lat u)) = 1 / 4
  rw [sum_fin1_bool]
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, bowModel1, Fin.val_zero, Fin.val_one,
    ↓reduceIte, one_ne_zero]
  cases h0 : (obs 0 : Bool) <;> simp [bowPX, bowPY1] <;> norm_num

private lemma bowModel2_Pobs (obs : ObsAssign bowDom) :
    bowModel2.Pobs obs = 1 / 4 := by
  change ∑ lat : Fin 1 → Bool,
    (∏ v : Fin 2, bowModel2.pV v obs lat) * (∏ u : Fin 1, bowModel2.pU u (lat u)) = 1 / 4
  rw [sum_fin1_bool]
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, bowModel2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, one_ne_zero]
  cases h0 : (obs 0 : Bool) <;> cases h1 : (obs 1 : Bool) <;> simp [bowPX, bowPY1, bowPY2] <;> norm_num

private lemma bowD_eq : bowD = {(Finset.univ, ∅)} := by
  have h1 : codeFinset 2 [0, 1] = Finset.univ := by
    ext i; fin_cases i <;> simp [codeFinset]
  have h2 : codeFinset 2 [] = ∅ := by
    ext i; simp [codeFinset]
  simp [bowD, bowCode, PGCode.toInstance, h1, h2]

private lemma bowX_eq : bowX = ({1} : Finset (Fin 2)) := by
  ext i; fin_cases i <;> simp [bowX, bowCode, PGCode.toInstance, codeFinset]

private lemma bowY_eq : bowY = ({0} : Finset (Fin 2)) := by
  ext i; fin_cases i <;> simp [bowY, bowCode, PGCode.toInstance, codeFinset]

/-- **Direct Non-Identifiability of the Textbook Bow Graph (NO Slofstra):**
`bowModel1` and `bowModel2` are strictly positive binary `CausalModel`s on `bowCode.toInstance.G`
that agree identically on `QXY {0, 1} ∅` (`= P(X, Y) = 1/4`) yet disagree on
`QXY {1} {0}` (`P(Y = 1 | do(X = 0))`: `1/2` vs `5/12`). -/
theorem bow_pgIdentifiableCode_false : ¬ PGIdentifiableCode bowCode := by
  intro hId
  have hId' : PGIdentifiable bowG bowD bowX bowY := hId
  have hpos1 : bowModel1.IsPositive := fun obs => by rw [bowModel1_Pobs]; norm_num
  have hpos2 : bowModel2.IsPositive := fun obs => by rw [bowModel2_Pobs]; norm_num
  have hD : ∀ p ∈ bowD, ∀ obs,
      bowModel1.QXY p.1 p.2 obs = bowModel2.QXY p.1 p.2 obs := by
    intro p hp obs
    rw [bowD_eq, Finset.mem_singleton] at hp
    rcases hp with rfl
    have h1 : bowModel1.QXY Finset.univ ∅ obs = bowModel1.Pobs obs := by
      have := bowModel1.QXY_eq_Q_of_compl Finset.univ obs
      simpa [Finset.sdiff_self, CausalModel.Pobs] using this
    have h2 : bowModel2.QXY Finset.univ ∅ obs = bowModel2.Pobs obs := by
      have := bowModel2.QXY_eq_Q_of_compl Finset.univ obs
      simpa [Finset.sdiff_self, CausalModel.Pobs] using this
    rw [h1, h2, bowModel1_Pobs, bowModel2_Pobs]
  let obs01 : ObsAssign bowDom := fun i => if i = 0 then false else true
  have htarget := hId' bowDom bowModel1 bowModel2 hpos1 hpos2 hD obs01
  rw [bowX_eq, bowY_eq] at htarget
  have hsdiff : (Finset.univ : Finset (Fin 2)) \ ({1} : Finset (Fin 2)) = {0} := by decide
  have hq1 : bowModel1.QXY {1} {0} obs01 = bowModel1.Q {1} obs01 := by
    rw [← hsdiff]; exact bowModel1.QXY_eq_Q_of_compl {1} obs01
  have hq2 : bowModel2.QXY {1} {0} obs01 = bowModel2.Q {1} obs01 := by
    rw [← hsdiff]; exact bowModel2.QXY_eq_Q_of_compl {1} obs01
  rw [hq1, hq2] at htarget
  have hv1 : bowModel1.Q {1} obs01 = 1 / 2 := by
    change ∑ lat : Fin 1 → Bool,
      (∏ v ∈ ({1} : Finset (Fin 2)), bowModel1.pV v obs01 lat) *
      (∏ u : Fin 1, bowModel1.pU u (lat u)) = 1 / 2
    rw [sum_fin1_bool]
    simp [bowModel1, bowPY1]
    norm_num
  have hv2 : bowModel2.Q {1} obs01 = 5 / 12 := by
    change ∑ lat : Fin 1 → Bool,
      (∏ v ∈ ({1} : Finset (Fin 2)), bowModel2.pV v obs01 lat) *
      (∏ u : Fin 1, bowModel2.pU u (lat u)) = 5 / 12
    rw [sum_fin1_bool]
    simp [bowModel2, bowPY1, bowPY2, obs01]
    norm_num
  rw [hv1, hv2] at htarget
  norm_num at htarget

end BowGraphWitness

/-! ==========================================================================
## Part 5 — Direct Textbook Identifiable Front-Door Graph (NO Slofstra)
========================================================================== -/

section FrontDoorWitness

/-- Textbook front-door graph `PGCode`:
3 observed vertices (`0 = X`, `1 = M`, `2 = Y`), directed chain `0 → 1 → 2`,
bidirected confounder `0 ↔ 2`, observational premise `P(0, 1, 2)`, target `P(2 | do(0))`. -/
def frontDoorCode : PGCode :=
  (3, [(0, 1), (1, 2)], [(0, 2)], [([0, 1, 2], [])], [2], [0])

private abbrev fdG : SemiMarkovianGraph (Fin 3) (Fin 1) := frontDoorCode.toInstance.G
private abbrev fdD : Finset (Finset (Fin 3) × Finset (Fin 3)) := frontDoorCode.toInstance.𝒟
private abbrev fdX : Finset (Fin 3) := frontDoorCode.toInstance.X
private abbrev fdY : Finset (Fin 3) := frontDoorCode.toInstance.Y

private def fdObs {D : ObsDomain (Fin 3)}
    (x : D.Dom 0) (m : D.Dom 1) (y : D.Dom 2) : ObsAssign D
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => m
  | ⟨2, _⟩ => y

private noncomputable def fdP0 {D : ObsDomain (Fin 3)}
    (M : CausalModel fdG D) (x : D.Dom 0) (u : M.DomU 0) : ℝ :=
  M.pV 0 (fdObs x (Classical.arbitrary (D.Dom 1)) (Classical.arbitrary (D.Dom 2)))
    (fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ u)

private noncomputable def fdP1 {D : ObsDomain (Fin 3)}
    (M : CausalModel fdG D) (x : D.Dom 0) (m : D.Dom 1) : ℝ :=
  M.pV 1 (fdObs x m (Classical.arbitrary (D.Dom 2)))
    (fun i => Classical.arbitrary (M.DomU i))

private noncomputable def fdP2 {D : ObsDomain (Fin 3)}
    (M : CausalModel fdG D) (m : D.Dom 1) (y : D.Dom 2) (u : M.DomU 0) : ℝ :=
  M.pV 2 (fdObs (Classical.arbitrary (D.Dom 0)) m y)
    (fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ u)

private lemma fdP0_eq {D : ObsDomain (Fin 3)} (M : CausalModel fdG D)
    (obs : ObsAssign D) (lat : ∀ u : Fin 1, M.DomU u) :
    M.pV 0 obs lat = fdP0 M (obs 0) (lat 0) := by
  apply M.pV_local 0
  · rfl
  · intro w hw; fin_cases w <;> (exfalso; revert hw; decide)
  · intro u _; fin_cases u; rfl

private lemma fdP1_eq {D : ObsDomain (Fin 3)} (M : CausalModel fdG D)
    (obs : ObsAssign D) (lat : ∀ u : Fin 1, M.DomU u) :
    M.pV 1 obs lat = fdP1 M (obs 0) (obs 1) := by
  apply M.pV_local 1
  · rfl
  · intro w hw
    fin_cases w
    · rfl
    · exfalso; revert hw; decide
    · exfalso; revert hw; decide
  · intro u hu; fin_cases u; exfalso; revert hu; decide

private lemma fdP2_eq {D : ObsDomain (Fin 3)} (M : CausalModel fdG D)
    (obs : ObsAssign D) (lat : ∀ u : Fin 1, M.DomU u) :
    M.pV 2 obs lat = fdP2 M (obs 1) (obs 2) (lat 0) := by
  apply M.pV_local 2
  · rfl
  · intro w hw
    fin_cases w
    · exfalso; revert hw; decide
    · rfl
    · exfalso; revert hw; decide
  · intro u _; fin_cases u; rfl

private lemma fdP0_sum_one {D : ObsDomain (Fin 3)}
    (M : CausalModel fdG D) (u : M.DomU 0) :
    ∑ x : D.Dom 0, fdP0 M x u = 1 := by
  let obs₀ : ObsAssign D :=
    fdObs (Classical.arbitrary (D.Dom 0)) (Classical.arbitrary (D.Dom 1)) (Classical.arbitrary (D.Dom 2))
  let lat₀ : ∀ i : Fin 1, M.DomU i := fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ u
  have h : ∀ x : D.Dom 0, fdP0 M x u = M.pV 0 (Function.update obs₀ 0 x) lat₀ := fun x => by
    rw [fdP0_eq]
    simp [obs₀, lat₀]
  simp_rw [h]
  exact M.pV_sum_one 0 obs₀ lat₀

private lemma fdP1_sum_one {D : ObsDomain (Fin 3)}
    (M : CausalModel fdG D) (x : D.Dom 0) :
    ∑ m : D.Dom 1, fdP1 M x m = 1 := by
  let obs₀ : ObsAssign D :=
    fdObs x (Classical.arbitrary (D.Dom 1)) (Classical.arbitrary (D.Dom 2))
  let lat₀ : ∀ i : Fin 1, M.DomU i := fun i => Classical.arbitrary (M.DomU i)
  have h : ∀ m : D.Dom 1, fdP1 M x m = M.pV 1 (Function.update obs₀ 1 m) lat₀ := fun m => by
    rw [fdP1_eq]
    simp [obs₀, fdObs]
  simp_rw [h]
  exact M.pV_sum_one 1 obs₀ lat₀

private lemma fdP2_sum_one {D : ObsDomain (Fin 3)}
    (M : CausalModel fdG D) (m : D.Dom 1) (u : M.DomU 0) :
    ∑ y : D.Dom 2, fdP2 M m y u = 1 := by
  let obs₀ : ObsAssign D :=
    fdObs (Classical.arbitrary (D.Dom 0)) m (Classical.arbitrary (D.Dom 2))
  let lat₀ : ∀ i : Fin 1, M.DomU i := fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ u
  have h : ∀ y : D.Dom 2, fdP2 M m y u = M.pV 2 (Function.update obs₀ 2 y) lat₀ := fun y => by
    rw [fdP2_eq]
    simp [obs₀, lat₀, fdObs]
  simp_rw [h]
  exact M.pV_sum_one 2 obs₀ lat₀

private noncomputable def fdQXY {D : ObsDomain (Fin 3)}
    (M : CausalModel fdG D) (x : D.Dom 0) (m : D.Dom 1) (y : D.Dom 2) : ℝ :=
  ∑ u : M.DomU 0, fdP0 M x u * fdP2 M m y u * M.pU 0 u

private noncomputable def fdMargX {D : ObsDomain (Fin 3)}
    (M : CausalModel fdG D) (x : D.Dom 0) : ℝ :=
  ∑ u : M.DomU 0, fdP0 M x u * M.pU 0 u

private lemma fd_sum_lat {D : ObsDomain (Fin 3)} (M : CausalModel fdG D)
    (f : (∀ i : Fin 1, M.DomU i) → ℝ) (g : M.DomU 0 → ℝ)
    (hfg : ∀ lat, f lat = g (lat 0)) :
    ∑ lat : (∀ i : Fin 1, M.DomU i), f lat = ∑ u : M.DomU 0, g u :=
  Fintype.sum_equiv (Equiv.piUnique M.DomU) f g hfg

private lemma fd_Pobs_eq {D : ObsDomain (Fin 3)} (M : CausalModel fdG D)
    (x : D.Dom 0) (m : D.Dom 1) (y : D.Dom 2) :
    M.Pobs (fdObs x m y) = fdP1 M x m * fdQXY M x m y := by
  unfold CausalModel.Pobs CausalModel.Q fdQXY
  rw [fd_sum_lat M _ (fun u => fdP1 M x m * (fdP0 M x u * fdP2 M m y u * M.pU 0 u))]
  · rw [← Finset.mul_sum]
  · intro lat
    rw [Fin.prod_univ_three, Fin.prod_univ_one, fdP0_eq, fdP1_eq, fdP2_eq]
    simp only [fdObs]
    ring

private lemma fd_sum_y_Pobs {D : ObsDomain (Fin 3)} (M : CausalModel fdG D)
    (x : D.Dom 0) (m : D.Dom 1) :
    ∑ y : D.Dom 2, M.Pobs (fdObs x m y) = fdP1 M x m * fdMargX M x := by
  simp_rw [fd_Pobs_eq]
  rw [← Finset.mul_sum]
  congr 1
  unfold fdQXY fdMargX
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have h1 : ∑ y : D.Dom 2, fdP0 M x u * fdP2 M m y u * M.pU 0 u =
      (fdP0 M x u * M.pU 0 u) * ∑ y : D.Dom 2, fdP2 M m y u := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _; ring
  rw [h1, fdP2_sum_one, mul_one]

private lemma fd_sum_my_Pobs {D : ObsDomain (Fin 3)} (M : CausalModel fdG D) (x : D.Dom 0) :
    ∑ m : D.Dom 1, ∑ y : D.Dom 2, M.Pobs (fdObs x m y) = fdMargX M x := by
  simp_rw [fd_sum_y_Pobs]
  rw [← Finset.sum_mul, fdP1_sum_one, one_mul]

private lemma fd_Pobs_nonneg {D : ObsDomain (Fin 3)} (M : CausalModel fdG D) (obs : ObsAssign D) :
    0 ≤ M.Pobs obs :=
  M.Q_nonneg Finset.univ obs

private lemma fd_margX_pos {D : ObsDomain (Fin 3)} (M : CausalModel fdG D)
    (hpos : M.IsPositive) (x : D.Dom 0) :
    0 < fdMargX M x := by
  rw [← fd_sum_my_Pobs]
  let m₀ : D.Dom 1 := Classical.arbitrary (D.Dom 1)
  let y₀ : D.Dom 2 := Classical.arbitrary (D.Dom 2)
  have hlt : 0 < M.Pobs (fdObs x m₀ y₀) := hpos (fdObs x m₀ y₀)
  have hle1 : M.Pobs (fdObs x m₀ y₀) ≤ ∑ y : D.Dom 2, M.Pobs (fdObs x m₀ y) :=
    Finset.single_le_sum (fun y _ => fd_Pobs_nonneg M (fdObs x m₀ y)) (Finset.mem_univ y₀)
  have hle2 : ∑ y : D.Dom 2, M.Pobs (fdObs x m₀ y) ≤
      ∑ m : D.Dom 1, ∑ y : D.Dom 2, M.Pobs (fdObs x m y) :=
    Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun y _ => fd_Pobs_nonneg M (fdObs x m y))
      (Finset.mem_univ m₀)
  exact lt_of_lt_of_le hlt (le_trans hle1 hle2)

private lemma fd_p1_pos {D : ObsDomain (Fin 3)} (M : CausalModel fdG D)
    (hpos : M.IsPositive) (x : D.Dom 0) (m : D.Dom 1) :
    0 < fdP1 M x m := by
  have hprod : 0 < fdP1 M x m * fdMargX M x := by
    rw [← fd_sum_y_Pobs]
    let y₀ : D.Dom 2 := Classical.arbitrary (D.Dom 2)
    exact lt_of_lt_of_le (hpos (fdObs x m y₀))
      (Finset.single_le_sum (fun y _ => fd_Pobs_nonneg M (fdObs x m y)) (Finset.mem_univ y₀))
  have hmx : 0 < fdMargX M x := fd_margX_pos M hpos x
  by_contra hle
  push Not at hle
  have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hmx)
  exact not_lt_of_ge this hprod

private lemma fd_QXY_formula {D : ObsDomain (Fin 3)} (M : CausalModel fdG D) (obs : ObsAssign D) :
    M.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) obs =
      ∑ m : D.Dom 1, fdP1 M (obs 0) m * ∑ x' : D.Dom 0, fdQXY M x' m (obs 2) := by
  unfold CausalModel.QXY
  have hfilt :
      Finset.univ.filter (fun obs' : ObsAssign D =>
        AgreeOn (({2} : Finset (Fin 3)) ∪ ({0} : Finset (Fin 3))) obs' obs) =
      Finset.univ.image (fun m : D.Dom 1 => fdObs (obs 0) m (obs 2)) := by
    ext obs'
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨obs' 1, ?_⟩
      funext v
      fin_cases v
      · exact (h 0 (by decide)).symm
      · rfl
      · exact (h 2 (by decide)).symm
    · rintro ⟨m, rfl⟩ v hv
      have hv' : v = 2 ∨ v = 0 := by simpa using hv
      rcases hv' with rfl | rfl <;> rfl
  rw [hfilt, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m _
    have hsdiff : (Finset.univ : Finset (Fin 3)) \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    rw [hsdiff]
    unfold CausalModel.Q
    rw [fd_sum_lat M _ (fun u => fdP1 M (obs 0) m * (fdP2 M m (obs 2) u * M.pU 0 u))]
    · rw [← Finset.mul_sum]
      congr 1
      unfold fdQXY
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      have h1 : ∑ x' : D.Dom 0, fdP0 M x' u * fdP2 M m (obs 2) u * M.pU 0 u =
          (∑ x' : D.Dom 0, fdP0 M x' u) * (fdP2 M m (obs 2) u * M.pU 0 u) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x' _; ring
      rw [h1, fdP0_sum_one, one_mul]
    · intro lat
      rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Fin.prod_univ_one, fdP1_eq, fdP2_eq]
      simp only [fdObs]
      ring
  · intro m₁ _ m₂ _ h
    exact congrFun h 1

private lemma fdD_eq : fdD = {(Finset.univ, ∅)} := by
  have h1 : codeFinset 3 [0, 1, 2] = Finset.univ := by
    ext i; fin_cases i <;> simp [codeFinset]
  have h2 : codeFinset 3 [] = ∅ := by
    ext i; simp [codeFinset]
  simp [fdD, frontDoorCode, PGCode.toInstance, h1, h2]

private lemma fdX_eq : fdX = ({2} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [fdX, frontDoorCode, PGCode.toInstance, codeFinset]

private lemma fdY_eq : fdY = ({0} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [fdY, frontDoorCode, PGCode.toInstance, codeFinset]

/-- **Direct Identifiability of the Textbook Front-Door Graph (NO Slofstra):**
Pearl's front-door formula `P(Y=y | do(X=x)) = ∑_m P(M=m | X=x) ∑_{x'} P(X=x') P(Y=y | X=x', M=m)`
derived directly from `CausalModel` axioms (`pV_local`, `pV_sum_one`, `IsPositive`). -/
theorem frontDoor_pgIdentifiableCode_true : PGIdentifiableCode frontDoorCode := by
  show PGIdentifiable fdG fdD fdX fdY
  intro D M₁ M₂ hpos₁ hpos₂ hD obs
  have hPobs : ∀ o : ObsAssign D, M₁.Pobs o = M₂.Pobs o := by
    intro o
    have heq := hD (Finset.univ, ∅) (by rw [fdD_eq]; exact Finset.mem_singleton_self _) o
    have h1 : M₁.QXY Finset.univ ∅ o = M₁.Pobs o := by
      have := M₁.QXY_eq_Q_of_compl Finset.univ o
      simpa [Finset.sdiff_self, CausalModel.Pobs] using this
    have h2 : M₂.QXY Finset.univ ∅ o = M₂.Pobs o := by
      have := M₂.QXY_eq_Q_of_compl Finset.univ o
      simpa [Finset.sdiff_self, CausalModel.Pobs] using this
    rwa [h1, h2] at heq
  have hMargX : ∀ x : D.Dom 0, fdMargX M₁ x = fdMargX M₂ x := by
    intro x
    rw [← fd_sum_my_Pobs M₁, ← fd_sum_my_Pobs M₂]
    simp_rw [hPobs]
  have hP1 : ∀ (x : D.Dom 0) (m : D.Dom 1), fdP1 M₁ x m = fdP1 M₂ x m := by
    intro x m
    have hmul : fdP1 M₁ x m * fdMargX M₁ x = fdP1 M₂ x m * fdMargX M₁ x := by
      rw [← fd_sum_y_Pobs M₁, hMargX x, ← fd_sum_y_Pobs M₂]
      simp_rw [hPobs]
    exact mul_right_cancel₀ (ne_of_gt (fd_margX_pos M₁ hpos₁ x)) hmul
  have hQXY : ∀ (x : D.Dom 0) (m : D.Dom 1) (y : D.Dom 2),
      fdQXY M₁ x m y = fdQXY M₂ x m y := by
    intro x m y
    have hmul : fdP1 M₁ x m * fdQXY M₁ x m y = fdP1 M₁ x m * fdQXY M₂ x m y := by
      rw [← fd_Pobs_eq M₁, hP1 x m, ← fd_Pobs_eq M₂]
      exact hPobs (fdObs x m y)
    exact mul_left_cancel₀ (ne_of_gt (fd_p1_pos M₁ hpos₁ x m)) hmul
  rw [fdX_eq, fdY_eq, fd_QXY_formula M₁, fd_QXY_formula M₂]
  apply Finset.sum_congr rfl
  intro m _
  rw [hP1]
  congr 1
  apply Finset.sum_congr rfl
  intro x' _
  exact hQXY x' m (obs 2)

end FrontDoorWitness

/-! ==========================================================================
## Part 6 — Empty-Constraint Slofstra Control (`emptyLcsCode := (0, [])`)
========================================================================== -/

section EmptyLcsControl

/-- Empty-constraint binary LCS code: `0` variables and `[]` constraints
(automatically padded to `symCount = 4` symbols). -/
def emptyLcsCode : BinaryLCSCode := (0, [])

/-- Trivial 1-dimensional real representation of `emptyLcsCode` sending `symJ ↦ -1`
and every other symbol `↦ 1`. -/
def emptyLcsRep : LCSRep ℝ emptyLcsCode.toLCS ⟨1, by decide⟩ where
  mat s := if s = symJ emptyLcsCode.toLCS then -1 else 1
  mat_E := by
    simp only [symE_ne_symJ, ↓reduceIte]
  mat_sq s := by
    by_cases hs : s = symJ emptyLcsCode.toLCS
    · simp only [hs, ↓reduceIte, neg_mul_neg, Matrix.one_mul]
    · simp only [hs, ↓reduceIte, Matrix.one_mul]
  mat_J_comm s := by
    simp only [↓reduceIte, neg_mul, mul_neg, Matrix.one_mul, Matrix.mul_one]
  mat_constraint c hc := by
    cases hc

lemma emptyLcsRep_mat_J_ne_one :
    emptyLcsRep.mat (symJ emptyLcsCode.toLCS) ≠ 1 := by
  intro h
  have h' : (-1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    change (if symJ emptyLcsCode.toLCS = symJ emptyLcsCode.toLCS then
      (-1 : Matrix (Fin 1) (Fin 1) ℝ) else 1) = 1 at h
    simpa using h
  have h00 := congrFun (congrFun h' (0 : Fin 1)) (0 : Fin 1)
  have hval : (-1 : ℝ) = 1 := by
    simpa [Matrix.neg_apply, Matrix.one_apply] using h00
  have hlt : (-1 : ℝ) < 1 := lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one
  exact ne_of_lt hlt hval

/-- **Empty-Constraint Slofstra Control (Slofstra side):**
`¬ SlofstraFiniteDimTrivial emptyLcsCode`. -/
theorem emptyLcs_slofstra_false : ¬ SlofstraFiniteDimTrivial emptyLcsCode := by
  rw [slofstraFiniteDimTrivial_iff_real, slofstraFiniteDimTrivialK_iff_lcsRep]
  intro hall
  exact emptyLcsRep_mat_J_ne_one (hall ⟨1, by decide⟩ emptyLcsRep)

/-- **Empty-Constraint Slofstra Control (Causal `PGCode` side):**
`¬ PGIdentifiableCode (slofstraToPGCode emptyLcsCode)`. -/
theorem emptyLcs_pgIdentifiableCode_false :
    ¬ PGIdentifiableCode (slofstraToPGCode emptyLcsCode) := by
  intro h
  exact emptyLcs_slofstra_false ((slofstra_iff_pgIdentifiableCode emptyLcsCode).mpr h)

/-- Sanity check on the compiled `emptyLcsCode` semi-Markovian ADMG:
`42` observed vertices, `21` latents. -/
theorem emptyLcs_compiled_counts :
    (slofstraToPGCode emptyLcsCode).toInstance.n = 42 ∧
    (slofstraToPGCode emptyLcsCode).toInstance.m = 21 := by
  refine ⟨rfl, ?_⟩
  have hcard := Fintype.card_congr (slofstraToPGCode_graphIso emptyLcsCode).eU
  rw [card_threeCycleWire, Fintype.card_fin] at hcard
  exact hcard.symm

end EmptyLcsControl

end Goal2BAntiVacuityAudit
end R21
end Causality
