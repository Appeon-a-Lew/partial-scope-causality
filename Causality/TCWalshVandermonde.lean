import Causality.TCLeibnizObstruction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# General-$n$ Multi-Channel Diagonal Vandermonde Walsh Engine (`TCWalshVandermonde`)

Breaks the **First-Order Leibniz Tangent Vanishing Obstruction** (`TCLeibnizObstruction`) using
pure abelian $\mathbb{Z}_2^r$ Walsh-Fourier models with distinct positive diagonal mode scalings
`λ₁, ..., λ_K > 0`!

## Main Results
1. **General-$K$ Vandermonde Leibniz-Breaking Theorem (`exists_vandermonde_leibniz_break`):**
   Using Mathlib's `Matrix.det_vandermonde`, for **any** `K ≥ 3` and **any** pairwise distinct
   positive eigenvalues `λ : Fin K → ℝ` (`λ i ≠ 1`), there exists a weight vector `j : Fin K → ℝ`
   such that:
   - `∑ i, ((λ i)⁻¹ - 1) * j i = 0` (exact pointwise invariance of `P_A(D)` on `M₁`),
   - `∑ i, ((λ i)⁻¹ - 1) * ((λ i) ^ 2 * j i) = 0` (exact invariance on `M₂`),
   - `∑ i, (λ i - 1) * j i ≠ 0` (strict target shift on `P(D)`),
   plus arbitrary higher-degree invariance `∑ i, (λ i) ^ r * ((λ i)⁻¹ - 1) * j i = 0` for all
   `3 ≤ r < K`!
2. **Exact Balanced 3-Mode Diagonal Walsh Construction (`lam = (2, 3, 4)`, `dom = (16, 4, 4, 2)`):**
   Explicit 16-state strictly positive distribution pair `(p₁, p₂)` and feature maps `(U₁, V₁)` on
   `ℤ₂²` with zero first moments, identically zero off-diagonal covariances `i ≠ j`, exact diagonal
   covariances `j = (21, -27, 10)` / `k = λ² ⊙ j = (84, -243, 160)`, and exact pointwise invariance
   `∑ i, U₁ a i * V₁ a i = ∑ i, U₂ a i * V₂ a i * λ i` for every state `a`.
3. **Formal Non-Identifiability of Both Leibniz-Obstructed `σ = 4` 4-Node Triples:**
   - **`g18_sigma4_not_PGIdentifiable`**: Diamond `A → B, A → C, B → D, C → D`, `T = P(D)` from
     all 8 maximal-avoiding inputs `{P_{CD}(B), P_{BD}(C), P_D(BC), P_{AC}(D), P_{AB}(D), P_B(D), P_C(D), P_A(D)}`.
   - **`g19_sigma4_not_PGIdentifiable`**: Shortcut-chain `A → B, A → D, B → C, C → D`, `T = P(D)`
     from all 8 maximal-avoiding inputs `{P_{CD}(B), P_{AD}(C), P_D(C), P_{BC}(D), P_{AB}(D), P_B(D), P_A(D), P_C(BD)}`.
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCWalshVandermonde

open CausalModel GeneralizedQ PartialScope

/-! ### Part 1: General-$K$ Vandermonde Leibniz-Breaking Existence Theorem -/

section VandermondeGeneral

/-- **General-$K$ Vandermonde Linear System Solver (`exists_vandermonde_solution`):**
For ANY `K : ℕ`, ANY pairwise distinct `a : Fin K → ℝ`, and ANY target vector `rhs : Fin K → ℝ`,
there exists `x : Fin K → ℝ` such that `∀ r : Fin K, ∑ i : Fin K, a i ^ (r : ℕ) * x i = rhs r`. -/
theorem exists_vandermonde_solution {K : ℕ} (a : Fin K → ℝ) (hinj : Function.Injective a)
    (rhs : Fin K → ℝ) :
    ∃ x : Fin K → ℝ, ∀ r : Fin K, ∑ i : Fin K, a i ^ (r : ℕ) * x i = rhs r := by
  let V : Matrix (Fin K) (Fin K) ℝ := (Matrix.vandermonde a)ᵀ
  have hdet_ne : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr; intro i _
    apply Finset.prod_ne_zero_iff.mpr; intro j hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hinj h))
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨V⁻¹.mulVec rhs, fun r => ?_⟩
  have hmul : V.mulVec (V⁻¹.mulVec rhs) = rhs := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hunit, Matrix.one_mulVec]
  have hr := congrFun hmul r
  simpa [V, Matrix.mulVec, dotProduct, Matrix.vandermonde] using hr

/-- **General-$K$ Vandermonde Leibniz-Breaking Theorem (`exists_vandermonde_leibniz_break`):**
For ANY `K ≥ 3` and ANY pairwise distinct positive eigenvalues `lam : Fin K → ℝ` (`∀ i, lam i ≠ 1`),
there exists `j : Fin K → ℝ` simultaneously satisfying:
1. `∑ i, ((lam i)⁻¹ - 1) * j i = 0`,
2. `∑ i, ((lam i)⁻¹ - 1) * ((lam i) ^ 2 * j i) = 0`,
3. `∑ i, (lam i - 1) * j i ≠ 0`,
4. AND for all higher degrees `3 ≤ r < K`, `∑ i, (lam i) ^ r * ((lam i)⁻¹ - 1) * j i = 0`! -/
theorem exists_vandermonde_leibniz_break {K : ℕ} (hK : 3 ≤ K)
    (lam : Fin K → ℝ) (hpos : ∀ i, 0 < lam i) (hne1 : ∀ i, lam i ≠ 1)
    (hinj : Function.Injective lam) :
    ∃ j : Fin K → ℝ,
      (∑ i : Fin K, ((lam i)⁻¹ - 1) * j i = 0) ∧
      (∑ i : Fin K, ((lam i)⁻¹ - 1) * ((lam i) ^ 2 * j i) = 0) ∧
      (∑ i : Fin K, (lam i - 1) * j i ≠ 0) ∧
      (∀ r : Fin K, 3 ≤ (r : ℕ) → ∑ i : Fin K, (lam i) ^ (r : ℕ) * ((lam i)⁻¹ - 1) * j i = 0) := by
  let rhs : Fin K → ℝ := fun r => if (r : ℕ) = 1 then -1 else 0
  obtain ⟨x, hx⟩ := exists_vandermonde_solution lam hinj rhs
  let j : Fin K → ℝ := fun i => x i / ((lam i)⁻¹ - 1)
  have hden_ne : ∀ i, (lam i)⁻¹ - 1 ≠ 0 := by
    intro i h
    have hinv : (lam i)⁻¹ = 1 := sub_eq_zero.mp h
    have : lam i = 1 := inv_eq_one.mp hinv
    exact hne1 i this
  have hmul_j : ∀ i, ((lam i)⁻¹ - 1) * j i = x i := fun i => by
    dsimp only [j]; exact mul_div_cancel₀ (x i) (hden_ne i)
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · have h0 := hx ⟨0, by omega⟩
    simp only [rhs, Fin.val_mk, Nat.zero_ne_one, ↓reduceIte, pow_zero, one_mul] at h0
    simpa [hmul_j] using h0
  · have h2 := hx ⟨2, by omega⟩
    simp only [rhs, Fin.val_mk, (by decide : ¬ (2 = 1)), ↓reduceIte] at h2
    calc ∑ i : Fin K, ((lam i)⁻¹ - 1) * (lam i ^ 2 * j i)
        = ∑ i : Fin K, lam i ^ 2 * (((lam i)⁻¹ - 1) * j i) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i : Fin K, lam i ^ 2 * x i := Finset.sum_congr rfl (fun i _ => by rw [hmul_j])
      _ = 0 := h2
  · have h1 := hx ⟨1, by omega⟩
    simp only [rhs, Fin.val_mk, ↓reduceIte, pow_one] at h1
    have heq : ∑ i : Fin K, (lam i - 1) * j i = - ∑ i : Fin K, lam i * x i := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hli : lam i ≠ 0 := ne_of_gt (hpos i)
      rw [← hmul_j i]
      have hfactor : -(lam i * (((lam i)⁻¹ - 1) * j i)) = (lam i - 1) * j i := by
        have : lam i * (lam i)⁻¹ = 1 := mul_inv_cancel₀ hli
        calc -(lam i * (((lam i)⁻¹ - 1) * j i))
            = (lam i - lam i * (lam i)⁻¹) * j i := by ring
          _ = (lam i - 1) * j i := by rw [this]
      exact hfactor.symm
    rw [heq, h1]; norm_num
  · intro r hr
    have hrr := hx r
    have hr1 : (r : ℕ) ≠ 1 := by omega
    simp only [rhs, hr1, ↓reduceIte] at hrr
    calc ∑ i : Fin K, lam i ^ (r : ℕ) * ((lam i)⁻¹ - 1) * j i
        = ∑ i : Fin K, lam i ^ (r : ℕ) * (((lam i)⁻¹ - 1) * j i) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i : Fin K, lam i ^ (r : ℕ) * x i := Finset.sum_congr rfl (fun i _ => by rw [hmul_j])
      _ = 0 := hrr

end VandermondeGeneral

/-! ### Part 2: Explicit 3-Mode Diagonal Walsh Construction (`lam = (2, 3, 4)`, `dom = (16, 4, 4, 2)`) -/

section DiagWalsh3Mode

/-- Binary sign `false ↦ 1`, `true ↦ -1`. -/
def bSign : Bool → ℝ
  | false => 1
  | true => -1

/-- The 3 nontrivial Walsh characters on `ℤ₂² ≃ Fin 4`. -/
def wChar : Fin 3 → Fin 4 → ℝ
  | 0, b => match b with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1
  | 1, b => match b with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1
  | 2, b => match b with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1

private lemma walsh4_linear_sum (f : Fin 3 → ℝ) (α β : ℝ) :
    ∑ b : Fin 4, α * (1 + β * ∑ i : Fin 3, f i * wChar i b) = 4 * α := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, wChar]; ring

private lemma walsh4_bilinear_sum (f g : Fin 3 → ℝ) (α₁ β₁ α₂ β₂ : ℝ) :
    ∑ b : Fin 4, (α₁ * (1 + β₁ * ∑ i : Fin 3, f i * wChar i b)) *
      (α₂ * (1 + β₂ * ∑ j : Fin 3, g j * wChar j b)) =
    4 * α₁ * α₂ * (1 + β₁ * β₂ * ∑ i : Fin 3, f i * g i) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, wChar]; ring

/-- The 4 even-parity sign vectors on `Fin 3`. -/
def signs4 : Fin 4 → Fin 3 → ℝ
  | 0, _ => 1
  | 1, i => match i with | 0 => 1 | 1 => -1 | 2 => -1
  | 2, i => match i with | 0 => -1 | 1 => 1 | 2 => -1
  | 3, i => match i with | 0 => -1 | 1 => -1 | 2 => 1

/-- Eigenvalues `λ = (2, 3, 4)`. -/
def lam3 : Fin 3 → ℝ
  | 0 => 2
  | 1 => 3
  | 2 => 4

/-- 16-state root domain `A := Fin 2 × Fin 4 × Bool` (`(r, s, flip)`). -/
abbrev StateA := Fin 2 × Fin 4 × Bool

def uBase : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 4 | 0, 1 => 3 | 0, 2 => 0
  | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 2

def vBase : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0
  | 1, 0 => 1 | 1, 1 => 0  | 1, 2 => -1

def U1A (a : StateA) (i : Fin 3) : ℝ := signs4 a.2.1 i * uBase a.1 i

def V1A (a : StateA) (i : Fin 3) : ℝ :=
  bSign a.2.2 * signs4 a.2.1 i * vBase a.1 i

noncomputable def U2A (a : StateA) (i : Fin 3) : ℝ := U1A a i / lam3 i

noncomputable def V2A (a : StateA) (i : Fin 3) : ℝ := V1A a i / lam3 i

def cJ : Fin 2 → ℝ | 0 => 9 | 1 => -5
def cK : Fin 2 → ℝ | 0 => 81 | 1 => -80

noncomputable def p1A (a : StateA) : ℝ :=
  (100 + bSign a.2.2 * (cJ a.1 / 2)) / 1600

noncomputable def p2A (a : StateA) : ℝ :=
  (100 + bSign a.2.2 * (cK a.1 / 2)) / 1600

lemma p1A_pos (a : StateA) : 0 < p1A a := by
  rcases a with ⟨r, s, fl⟩; fin_cases r <;> cases fl <;> norm_num [p1A, cJ, bSign]

lemma p2A_pos (a : StateA) : 0 < p2A a := by
  rcases a with ⟨r, s, fl⟩; fin_cases r <;> cases fl <;> norm_num [p2A, cK, bSign]

lemma p1A_sum_one : ∑ a : StateA, p1A a = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fintype.sum_bool,
    p1A, cJ, bSign]; norm_num

lemma p2A_sum_one : ∑ a : StateA, p2A a = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fintype.sum_bool,
    p2A, cK, bSign]; norm_num

lemma U1A_mean_p1 (i : Fin 3) : ∑ a : StateA, p1A a * U1A a i = 0 := by
  fin_cases i <;>
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fintype.sum_bool,
    p1A, U1A, cJ, signs4, uBase, bSign] <;> norm_num

lemma U2A_mean_p2 (i : Fin 3) : ∑ a : StateA, p2A a * U2A a i = 0 := by
  fin_cases i <;>
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fintype.sum_bool,
    p2A, U2A, U1A, cK, signs4, uBase, lam3, bSign] <;> norm_num

lemma V1A_mean_p1 (i : Fin 3) : ∑ a : StateA, p1A a * V1A a i = 0 := by
  fin_cases i <;>
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fintype.sum_bool,
    p1A, V1A, cJ, signs4, vBase, bSign] <;> norm_num

lemma V2A_mean_p2 (i : Fin 3) : ∑ a : StateA, p2A a * V2A a i = 0 := by
  fin_cases i <;>
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fintype.sum_bool,
    p2A, V2A, V1A, cK, signs4, vBase, lam3, bSign] <;> norm_num

lemma pointwise_PA_D_eq (a : StateA) :
    ∑ i : Fin 3, U1A a i * V1A a i = ∑ i : Fin 3, U2A a i * V2A a i * lam3 i := by
  rcases a with ⟨r, s, fl⟩
  fin_cases r <;> fin_cases s <;> cases fl <;>
  norm_num [Fin.sum_univ_three, U1A, V1A, U2A, V2A, signs4, uBase, vBase, lam3, bSign]

lemma cov_UV_eq (i j : Fin 3) :
    ∑ a : StateA, p1A a * U1A a i * V1A a j = ∑ a : StateA, p2A a * U2A a i * V2A a j := by
  fin_cases i <;> fin_cases j <;>
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fintype.sum_bool,
    p1A, p2A, U1A, V1A, U2A, V2A, cJ, cK, signs4, uBase, vBase, lam3, bSign] <;> norm_num

lemma target_shift_ne :
    (∑ a : StateA, p1A a * ∑ i : Fin 3, U1A a i * V1A a i) ≠
    (∑ a : StateA, p2A a * ∑ i : Fin 3, U2A a i * V2A a i * lam3 i) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fintype.sum_bool,
    Fin.sum_univ_three, p1A, p2A, U1A, V1A, U2A, V2A, cJ, cK, signs4, uBase, vBase, lam3, bSign]
  norm_num

lemma abs_sum_U1_lt (a : StateA) (b : Fin 4) :
    |(1 / 32 : ℝ) * ∑ i : Fin 3, U1A a i * wChar i b| < 1 := by
  rcases a with ⟨r, s, fl⟩
  fin_cases r <;> fin_cases s <;> cases fl <;> fin_cases b <;>
  norm_num [Fin.sum_univ_three, U1A, signs4, uBase, wChar]

lemma abs_sum_U2_lt (a : StateA) (b : Fin 4) :
    |(1 / 32 : ℝ) * ∑ i : Fin 3, U2A a i * wChar i b| < 1 := by
  rcases a with ⟨r, s, fl⟩
  fin_cases r <;> fin_cases s <;> cases fl <;> fin_cases b <;>
  norm_num [Fin.sum_univ_three, U2A, U1A, signs4, uBase, lam3, wChar]

lemma abs_sum_V1_lt (a : StateA) (c : Fin 4) :
    |(1 / 32 : ℝ) * ∑ i : Fin 3, V1A a i * wChar i c| < 1 := by
  rcases a with ⟨r, s, fl⟩
  fin_cases r <;> fin_cases s <;> cases fl <;> fin_cases c <;>
  norm_num [Fin.sum_univ_three, V1A, signs4, vBase, wChar, bSign]

lemma abs_sum_V2_lt (a : StateA) (c : Fin 4) :
    |(1 / 32 : ℝ) * ∑ i : Fin 3, V2A a i * wChar i c| < 1 := by
  rcases a with ⟨r, s, fl⟩
  fin_cases r <;> fin_cases s <;> cases fl <;> fin_cases c <;>
  norm_num [Fin.sum_univ_three, V2A, V1A, signs4, vBase, lam3, wChar, bSign]

lemma abs_sum_W1_lt (b c : Fin 4) :
    |(1 / 32 : ℝ) * ∑ i : Fin 3, (1 : ℝ) * wChar i b * wChar i c| < 1 := by
  fin_cases b <;> fin_cases c <;> norm_num [Fin.sum_univ_three, wChar]

lemma abs_sum_W2_lt (b c : Fin 4) :
    |(1 / 32 : ℝ) * ∑ i : Fin 3, lam3 i * wChar i b * wChar i c| < 1 := by
  fin_cases b <;> fin_cases c <;> norm_num [Fin.sum_univ_three, lam3, wChar]

/-! ### Part 3: Shared 4-Node Domain & Clean Sum-Selection Helpers -/

/-- Shared 4-node domain `dom = (16, 4, 4, 2)`: `0 := StateA`, `1 := Fin 4`, `2 := Fin 4`, `3 := Bool`. -/
def diagDom4 : ObsDomain (Fin 4) where
  Dom
    | 0 => StateA
    | 1 => Fin 4
    | 2 => Fin 4
    | 3 => Bool
  fin
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | 3 => inferInstance
  dec
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | 3 => inferInstance
  nonempty
    | 0 => ⟨(0, 0, false)⟩
    | 1 => ⟨0⟩
    | 2 => ⟨0⟩
    | 3 => ⟨false⟩

private def mk4 (a : StateA) (b c : Fin 4) (d : Bool) : ObsAssign diagDom4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma markov4_Q {G : SemiMarkovianGraph (Fin 4) Empty} {D : ObsDomain (Fin 4)}
    (M : CausalModel G D) (P : Finset (Fin 4)) (o : ObsAssign D) :
    M.Q P o = ∏ v ∈ P, M.pV v o (fun u => isEmptyElim u) := by
  unfold CausalModel.Q
  rw [Fintype.sum_unique]
  have hdef : (default : ∀ u : Empty, M.DomU u) = fun u => isEmptyElim u := funext (fun u => isEmptyElim u)
  rw [hdef]
  have hpu : (∏ u : Empty, M.pU u (isEmptyElim u)) = 1 := Finset.prod_empty
  rw [hpu, mul_one]

private lemma markov4_QXY_split {G : SemiMarkovianGraph (Fin 4) Empty}
    (M : CausalModel G diagDom4) (X Y : Finset (Fin 4)) (obs : ObsAssign diagDom4) :
    M.QXY X Y obs =
      ∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Bool,
        if AgreeOn (X ∪ Y) (mk4 a b c d) obs then
          ∏ v ∈ Finset.univ \ Y, M.pV v (mk4 a b c d) (fun u => isEmptyElim u)
        else 0 := by
  let e4 : ObsAssign diagDom4 ≃ (StateA × Fin 4 × Fin 4 × Bool) :=
    { toFun := fun o => (o 0, o 1, o 2, o 3)
      invFun := fun t => mk4 t.1 t.2.1 t.2.2.1 t.2.2.2
      left_inv := fun o => by funext v; fin_cases v <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp e4.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  change (if AgreeOn (X ∪ Y) (mk4 a b c d) obs then M.Q (Finset.univ \ Y) (mk4 a b c d) else 0) = _
  rw [markov4_Q]

private lemma sum4_fix_bcd (f : StateA → Fin 4 → Fin 4 → Bool → ℝ) (b0 c0 : Fin 4) (d0 : Bool) :
    (∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Bool,
      if b = b0 ∧ c = c0 ∧ d = d0 then f a b c d else 0) =
    ∑ a : StateA, f a b0 c0 d0 := by
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single b0]
  · rw [Finset.sum_eq_single c0]
    · rw [Finset.sum_eq_single d0]
      · simp
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; exact Finset.sum_eq_zero (fun d _ => by simp [hc])
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; exact Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => by simp [hb]))
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum4_fix_acd (f : StateA → Fin 4 → Fin 4 → Bool → ℝ) (a0 : StateA) (c0 : Fin 4) (d0 : Bool) :
    (∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Bool,
      if a = a0 ∧ c = c0 ∧ d = d0 then f a b c d else 0) =
    ∑ b : Fin 4, f a0 b c0 d0 := by
  rw [Finset.sum_eq_single a0]
  · apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single c0]
    · rw [Finset.sum_eq_single d0]
      · simp
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; exact Finset.sum_eq_zero (fun d _ => by simp [hc])
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; exact Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => by simp [ha])))
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum4_fix_abd (f : StateA → Fin 4 → Fin 4 → Bool → ℝ) (a0 : StateA) (b0 : Fin 4) (d0 : Bool) :
    (∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Bool,
      if a = a0 ∧ b = b0 ∧ d = d0 then f a b c d else 0) =
    ∑ c : Fin 4, f a0 b0 c d0 := by
  rw [Finset.sum_eq_single a0]
  · rw [Finset.sum_eq_single b0]
    · apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_eq_single d0]
      · simp
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; exact Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => by simp [hb]))
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; exact Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => by simp [ha])))
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum4_fix_bd (f : StateA → Fin 4 → Fin 4 → Bool → ℝ) (b0 : Fin 4) (d0 : Bool) :
    (∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Bool,
      if b = b0 ∧ d = d0 then f a b c d else 0) =
    ∑ a : StateA, ∑ c : Fin 4, f a b0 c d0 := by
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single b0]
  · apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; exact Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => by simp [hb]))
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum4_fix_cd (f : StateA → Fin 4 → Fin 4 → Bool → ℝ) (c0 : Fin 4) (d0 : Bool) :
    (∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Bool,
      if c = c0 ∧ d = d0 then f a b c d else 0) =
    ∑ a : StateA, ∑ b : Fin 4, f a b c0 d0 := by
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_eq_single c0]
  · rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; exact Finset.sum_eq_zero (fun d _ => by simp [hc])
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum4_fix_ad (f : StateA → Fin 4 → Fin 4 → Bool → ℝ) (a0 : StateA) (d0 : Bool) :
    (∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Bool,
      if a = a0 ∧ d = d0 then f a b c d else 0) =
    ∑ b : Fin 4, ∑ c : Fin 4, f a0 b c d0 := by
  rw [Finset.sum_eq_single a0]
  · apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; exact Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => by simp [ha])))
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum4_fix_d (f : StateA → Fin 4 → Fin 4 → Bool → ℝ) (d0 : Bool) :
    (∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Bool,
      if d = d0 then f a b c d else 0) =
    ∑ a : StateA, ∑ b : Fin 4, ∑ c : Fin 4, f a b c d0 := by
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_eq_single d0]
  · simp
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mean_lin_sum (pA : StateA → ℝ) (hp2 : ∑ a, pA a = 1)
    (F : StateA → Fin 3 → ℝ) (hF0 : ∀ i, ∑ a, pA a * F a i = 0)
    (α β : ℝ) (x : Fin 4) :
    ∑ a : StateA, pA a * (α * (1 + β * ∑ i : Fin 3, F a i * wChar i x)) = α := by
  have h1 : ∀ a : StateA, pA a * (α * (1 + β * ∑ i : Fin 3, F a i * wChar i x)) =
      α * pA a + α * β * ∑ i : Fin 3, pA a * F a i * wChar i x := by
    intro a
    have hmul : pA a * ∑ i : Fin 3, F a i * wChar i x = ∑ i : Fin 3, pA a * F a i * wChar i x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    calc pA a * (α * (1 + β * ∑ i : Fin 3, F a i * wChar i x))
        = α * pA a + α * β * (pA a * ∑ i : Fin 3, F a i * wChar i x) := by ring
      _ = _ := by rw [hmul]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hp2, mul_one, Finset.sum_comm]
  have hz : ∑ i : Fin 3, ∑ a : StateA, pA a * F a i * wChar i x = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [← Finset.sum_mul, hF0 i, zero_mul])
  rw [hz, mul_zero, add_zero]

private lemma mean_bilin_sum (pA : StateA → ℝ) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (hU0 : ∀ i, ∑ a, pA a * U a i = 0) (hV0 : ∀ i, ∑ a, pA a * V a i = 0)
    (α₁ β₁ α₂ β₂ : ℝ) (x y : Fin 4) :
    ∑ a : StateA, pA a * (α₁ * (1 + β₁ * ∑ i : Fin 3, U a i * wChar i x)) *
      (α₂ * (1 + β₂ * ∑ j : Fin 3, V a j * wChar j y)) =
    α₁ * α₂ + α₁ * α₂ * β₁ * β₂ * ∑ i : Fin 3, ∑ j : Fin 3,
      (∑ a : StateA, pA a * U a i * V a j) * wChar i x * wChar j y := by
  have hexp : ∀ a : StateA,
      pA a * (α₁ * (1 + β₁ * ∑ i : Fin 3, U a i * wChar i x)) *
        (α₂ * (1 + β₂ * ∑ j : Fin 3, V a j * wChar j y)) =
      (α₁ * α₂) * pA a +
      (α₁ * α₂ * β₁) * ∑ i : Fin 3, pA a * U a i * wChar i x +
      (α₁ * α₂ * β₂) * ∑ j : Fin 3, pA a * V a j * wChar j y +
      (α₁ * α₂ * β₁ * β₂) * ∑ i : Fin 3, ∑ j : Fin 3, pA a * U a i * V a j * wChar i x * wChar j y := by
    intro a
    have hp1 : pA a * ∑ i : Fin 3, U a i * wChar i x = ∑ i : Fin 3, pA a * U a i * wChar i x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have hp2' : pA a * ∑ j : Fin 3, V a j * wChar j y = ∑ j : Fin 3, pA a * V a j * wChar j y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    have hp3 : pA a * ((∑ i : Fin 3, U a i * wChar i x) * (∑ j : Fin 3, V a j * wChar j y)) =
        ∑ i : Fin 3, ∑ j : Fin 3, pA a * U a i * V a j * wChar i x * wChar j y := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    calc pA a * (α₁ * (1 + β₁ * ∑ i : Fin 3, U a i * wChar i x)) *
          (α₂ * (1 + β₂ * ∑ j : Fin 3, V a j * wChar j y))
        = (α₁ * α₂) * pA a +
          (α₁ * α₂ * β₁) * (pA a * ∑ i : Fin 3, U a i * wChar i x) +
          (α₁ * α₂ * β₂) * (pA a * ∑ j : Fin 3, V a j * wChar j y) +
          (α₁ * α₂ * β₁ * β₂) * (pA a * ((∑ i : Fin 3, U a i * wChar i x) *
            (∑ j : Fin 3, V a j * wChar j y))) := by ring
      _ = _ := by rw [hp1, hp2', hp3]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hp2, mul_one]
  have h1 : ∑ a : StateA, ∑ i : Fin 3, pA a * U a i * wChar i x = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero (fun i _ => by rw [← Finset.sum_mul, hU0 i, zero_mul])
  have h2 : ∑ a : StateA, ∑ j : Fin 3, pA a * V a j * wChar j y = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero (fun j _ => by rw [← Finset.sum_mul, hV0 j, zero_mul])
  rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero]
  congr 1; congr 1
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_mul, ← Finset.sum_mul]

/-! ### Part 4: Formal Audited Non-Identifiability of `g18_4` (Diamond, `σ = 4` Leibniz) -/

private def d18Dir (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3)

private instance : DecidableRel d18Dir := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Diamond 4-node DAG `g18_4`: `0→1, 0→2, 1→3, 2→3` (`A→B, A→C, B→D, C→D`). -/
def G18 : SemiMarkovianGraph (Fin 4) Empty where
  dir := d18Dir
  decDir := inferInstance
  acyclic := by
    have hlt : ∀ u v : Fin 4, d18Dir u v → u.val < v.val := by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    have htr : ∀ u v : Fin 4, Relation.TransGen d18Dir u v → u.val < v.val := by
      intro u v h; induction h with
      | single h' => exact hlt _ _ h'
      | tail _ h' ih => exact lt_trans ih (hlt _ _ h')
    intro v hv; exact lt_irrefl _ (htr v v hv)
  uChild₁ u := isEmptyElim u
  uChild₂ u := isEmptyElim u
  uChild_ne u := isEmptyElim u

/-- All 8 maximal-avoiding inputs for `g18_4` (`T = P(D) = Q({3}, ∅)`):
`P_{CD}(B), P_{BD}(C), P_D(BC), P_{AC}(D), P_{AB}(D), P_B(D), P_C(D), P_A(D)`. -/
def D18 : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  { ({1}, {2, 3}), ({2}, {1, 3}), ({1, 2}, {3}),
    ({3}, {0, 2}), ({3}, {0, 1}), ({3}, {1}), ({3}, {2}), ({3}, {0}) }

/-- Construct strictly positive 3-mode diagonal Walsh model on `G18`. -/
noncomputable def modelG18 (pA : StateA → ℝ) (hpA_pos : ∀ a, 0 < pA a)
    (hpA_sum : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (W : Fin 3 → ℝ)
    (hU : ∀ a b, |(1 / 32 : ℝ) * ∑ i, U a i * wChar i b| < 1)
    (hV : ∀ a c, |(1 / 32 : ℝ) * ∑ i, V a i * wChar i c| < 1)
    (hW : ∀ b c, |(1 / 32 : ℝ) * ∑ i, W i * wChar i b * wChar i c| < 1) :
    CausalModel G18 diagDom4 where
  DomU u := isEmptyElim u
  finU u := isEmptyElim u
  decU u := isEmptyElim u
  nonemptyU u := isEmptyElim u
  pU u := isEmptyElim u
  pU_nonneg u := isEmptyElim u
  pU_sum_one u := isEmptyElim u
  pV v o _ := match v with
    | 0 => pA (o 0)
    | 1 => (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U (o 0) i * wChar i (o 1))
    | 2 => (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, V (o 0) i * wChar i (o 2))
    | 3 => (1 / 2 : ℝ) * (1 + bSign (o 3) *
        ((1 / 32 : ℝ) * ∑ i : Fin 3, W i * wChar i (o 1) * wChar i (o 2)))
  pV_nonneg v o _ := by
    fin_cases v
    · exact le_of_lt (hpA_pos _)
    · linarith [(abs_lt.mp (hU (o 0) (o 1))).1]
    · linarith [(abs_lt.mp (hV (o 0) (o 2))).1]
    · dsimp only; have hbd := abs_lt.mp (hW (o 1) (o 2))
      cases (o 3 : Bool) <;> simp only [bSign] <;> linarith
  pV_local v o₁ o₂ _ _ hv hdir _ := by
    fin_cases v
    · exact congrArg pA hv
    · have h0 : o₁ 0 = o₂ 0 := hdir 0 (by decide)
      have h1 : o₁ 1 = o₂ 1 := hv
      dsimp only; rw [h0, h1]
    · have h0 : o₁ 0 = o₂ 0 := hdir 0 (by decide)
      have h2 : o₁ 2 = o₂ 2 := hv
      dsimp only; rw [h0, h2]
    · have h1 : o₁ 1 = o₂ 1 := hdir 1 (by decide)
      have h2 : o₁ 2 = o₂ 2 := hdir 2 (by decide)
      have h3 : o₁ 3 = o₂ 3 := hv
      dsimp only; rw [h1, h2, h3]
  pV_sum_one v o _ := by
    fin_cases v
    · convert hpA_sum using 1
      apply Finset.sum_congr rfl; intro x _
      change pA (Function.update o 0 x 0) = pA x
      rw [Function.update_self 0 x o]
    · change ∑ x : Fin 4, (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) *
        ∑ i : Fin 3, U (Function.update o 1 x 0) i * wChar i (Function.update o 1 x 1)) = 1
      have hupd : ∀ x : Fin 4,
          (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U (Function.update o 1 x 0) i * wChar i (Function.update o 1 x 1)) =
          (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U (o 0) i * wChar i x) := by
        intro x
        rw [Function.update_self 1 x o, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1) x o]
      rw [Finset.sum_congr rfl (fun x _ => hupd x), walsh4_linear_sum]; norm_num
    · change ∑ x : Fin 4, (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) *
        ∑ i : Fin 3, V (Function.update o 2 x 0) i * wChar i (Function.update o 2 x 2)) = 1
      have hupd : ∀ x : Fin 4,
          (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, V (Function.update o 2 x 0) i * wChar i (Function.update o 2 x 2)) =
          (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, V (o 0) i * wChar i x) := by
        intro x
        rw [Function.update_self 2 x o, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) x o]
      rw [Finset.sum_congr rfl (fun x _ => hupd x), walsh4_linear_sum]; norm_num
    · change ∑ x : Bool, (1 / 2 : ℝ) * (1 + bSign (Function.update o 3 x 3) *
        ((1 / 32 : ℝ) * ∑ i : Fin 3, W i * wChar i (Function.update o 3 x 1) * wChar i (Function.update o 3 x 2))) = 1
      have hupd : ∀ x : Bool,
          (1 / 2 : ℝ) * (1 + bSign (Function.update o 3 x 3) *
            ((1 / 32 : ℝ) * ∑ i : Fin 3, W i * wChar i (Function.update o 3 x 1) * wChar i (Function.update o 3 x 2))) =
          (1 / 2 : ℝ) * (1 + bSign x *
            ((1 / 32 : ℝ) * ∑ i : Fin 3, W i * wChar i (o 1) * wChar i (o 2))) := by
        intro x
        rw [Function.update_self 3 x o, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3) x o,
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) x o]
      rw [Finset.sum_congr rfl (fun x _ => hupd x), Fintype.sum_bool]
      simp only [bSign]; ring

private lemma modelG18_pos (pA : StateA → ℝ) (hpA_pos : ∀ a, 0 < pA a) (hpA_sum : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (W : Fin 3 → ℝ)
    (hU : ∀ a b, |(1 / 32 : ℝ) * ∑ i, U a i * wChar i b| < 1)
    (hV : ∀ a c, |(1 / 32 : ℝ) * ∑ i, V a i * wChar i c| < 1)
    (hW : ∀ b c, |(1 / 32 : ℝ) * ∑ i, W i * wChar i b * wChar i c| < 1) :
    (modelG18 pA hpA_pos hpA_sum U V W hU hV hW).IsPositive := by
  intro obs; unfold CausalModel.Pobs CausalModel.Q
  refine Finset.sum_pos (fun l _ => mul_pos ?_ (by simp)) Finset.univ_nonempty
  apply Finset.prod_pos; intro v _
  fin_cases v
  · exact hpA_pos _
  · change (0 : ℝ) < (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i, U (obs 0) i * wChar i (obs 1))
    linarith [(abs_lt.mp (hU (obs 0) (obs 1))).1]
  · change (0 : ℝ) < (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i, V (obs 0) i * wChar i (obs 2))
    linarith [(abs_lt.mp (hV (obs 0) (obs 2))).1]
  · change (0 : ℝ) < (1 / 2 : ℝ) * (1 + bSign (obs 3) *
      ((1 / 32 : ℝ) * ∑ i, W i * wChar i (obs 1) * wChar i (obs 2)))
    have hbd := abs_lt.mp (hW (obs 1) (obs 2))
    cases (obs 3 : Bool) <;> simp only [bSign] <;> linarith

private lemma g18_Q_AC_D (pA : StateA → ℝ) (hp1 : ∀ a, 0 < pA a) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (W : Fin 3 → ℝ) hU hV hW (obs : ObsAssign diagDom4) :
    (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {3} {0, 2} obs =
      (1 / 2 : ℝ) * (1 + bSign (obs 3) * (1 / 1024 : ℝ) *
        ∑ i : Fin 3, U (obs 0) i * (W i * wChar i (obs 2))) := by
  let a0 : StateA := obs 0
  let c0 : Fin 4 := obs 2
  let d0 : Bool := obs 3
  rw [markov4_QXY_split]
  have hP : (Finset.univ \ ({0, 2} : Finset (Fin 4))) = {1, 3} := by decide
  have hAg : ∀ a b c d, AgreeOn ({3} ∪ {0, 2}) (mk4 a b c d) obs ↔
      a = a0 ∧ c = c0 ∧ d = d0 := by
    intro a b c d; constructor
    · intro h; exact ⟨h 0 (by decide), h 2 (by decide), h 3 (by decide)⟩
    · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
  simp_rw [hP, hAg]
  rw [sum4_fix_acd (fun a b c d => ∏ v ∈ ({1, 3} : Finset (Fin 4)),
    (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
  have h1 : ∀ b : Fin 4,
      (∏ v ∈ ({1, 3} : Finset (Fin 4)),
        (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a0 b c0 d0) (fun u => isEmptyElim u)) =
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a0 i * wChar i b)) *
      ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
        ∑ j : Fin 3, (W j * wChar j c0) * wChar j b)) := by
    intro b
    rw [Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]; dsimp [modelG18, mk4]
    have hs : ∑ i : Fin 3, W i * wChar i b * wChar i c0 =
        ∑ j : Fin 3, (W j * wChar j c0) * wChar j b :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]; ring
  simp_rw [h1]; rw [walsh4_bilinear_sum]; ring

private lemma g18_Q_AB_D (pA : StateA → ℝ) (hp1 : ∀ a, 0 < pA a) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (W : Fin 3 → ℝ) hU hV hW (obs : ObsAssign diagDom4) :
    (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {3} {0, 1} obs =
      (1 / 2 : ℝ) * (1 + bSign (obs 3) * (1 / 1024 : ℝ) *
        ∑ i : Fin 3, V (obs 0) i * (W i * wChar i (obs 1))) := by
  let a0 : StateA := obs 0
  let b0 : Fin 4 := obs 1
  let d0 : Bool := obs 3
  rw [markov4_QXY_split]
  have hP : (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} := by decide
  have hAg : ∀ a b c d, AgreeOn ({3} ∪ {0, 1}) (mk4 a b c d) obs ↔
      a = a0 ∧ b = b0 ∧ d = d0 := by
    intro a b c d; constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide)⟩
    · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
  simp_rw [hP, hAg]
  rw [sum4_fix_abd (fun a b c d => ∏ v ∈ ({2, 3} : Finset (Fin 4)),
    (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
  have h1 : ∀ c : Fin 4,
      (∏ v ∈ ({2, 3} : Finset (Fin 4)),
        (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a0 b0 c d0) (fun u => isEmptyElim u)) =
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, V a0 i * wChar i c)) *
      ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
        ∑ j : Fin 3, (W j * wChar j b0) * wChar j c)) := by
    intro c
    rw [Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]; dsimp [modelG18, mk4]; ring
  simp_rw [h1]; rw [walsh4_bilinear_sum]; ring

private lemma g18_Q_A_D (pA : StateA → ℝ) (hp1 : ∀ a, 0 < pA a) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (W : Fin 3 → ℝ) hU hV hW (obs : ObsAssign diagDom4) :
    (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {3} {0} obs =
      (1 / 2 : ℝ) * (1 + bSign (obs 3) * (1 / 32768 : ℝ) *
        ∑ i : Fin 3, U (obs 0) i * V (obs 0) i * W i) := by
  let a0 : StateA := obs 0
  let d0 : Bool := obs 3
  rw [markov4_QXY_split]
  have hP : (Finset.univ \ ({0} : Finset (Fin 4))) = {1, 2, 3} := by decide
  have hAg : ∀ a b c d, AgreeOn ({3} ∪ {0}) (mk4 a b c d) obs ↔ a = a0 ∧ d = d0 := by
    intro a b c d; constructor
    · intro h; exact ⟨h 0 (by decide), h 3 (by decide)⟩
    · rintro ⟨rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
  simp_rw [hP, hAg]
  rw [sum4_fix_ad (fun a b c d => ∏ v ∈ ({1, 2, 3} : Finset (Fin 4)),
    (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
  have h1 : ∀ b : Fin 4,
      (∑ c : Fin 4, ∏ v ∈ ({1, 2, 3} : Finset (Fin 4)),
        (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a0 b c d0) (fun u => isEmptyElim u)) =
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a0 i * wChar i b)) *
      (∑ c : Fin 4,
        ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ j : Fin 3, V a0 j * wChar j c)) *
        ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
          ∑ k : Fin 3, (W k * wChar k b) * wChar k c))) := by
    intro b; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; dsimp [modelG18, mk4]; ring
  simp_rw [h1, walsh4_bilinear_sum]
  have hrew : ∀ b : Fin 4,
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a0 i * wChar i b)) *
      (4 * (1 / 4 : ℝ) * (1 / 2 : ℝ) *
        (1 + (1 / 32 : ℝ) * (bSign d0 * (1 / 32 : ℝ)) *
          ∑ j : Fin 3, V a0 j * (W j * wChar j b))) =
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a0 i * wChar i b)) *
      ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 1024 : ℝ)) *
        ∑ j : Fin 3, (V a0 j * W j) * wChar j b)) := by
    intro b
    have hs : ∑ j : Fin 3, V a0 j * (W j * wChar j b) =
        ∑ j : Fin 3, (V a0 j * W j) * wChar j b :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]; ring
  simp_rw [hrew, walsh4_bilinear_sum]
  have hfin : ∑ i : Fin 3, U a0 i * (V a0 i * W i) =
      ∑ i : Fin 3, U a0 i * V a0 i * W i :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hfin]; ring

private lemma g18_Q_D (pA : StateA → ℝ) (hp1 : ∀ a, 0 < pA a) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (W : Fin 3 → ℝ) hU hV hW (obs0 : ObsAssign diagDom4)
    (hd0 : obs0 3 = false) :
    (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {3} ∅ obs0 =
      1 / 2 + (1 / 65536 : ℝ) * ∑ a : StateA, pA a * ∑ i : Fin 3, U a i * V a i * W i := by
  rw [markov4_QXY_split]
  have hP : (Finset.univ \ (∅ : Finset (Fin 4))) = {0, 1, 2, 3} := by decide
  have hAg : ∀ a b c d, AgreeOn ({3} ∪ ∅) (mk4 a b c d) obs0 ↔ d = false := by
    intro a b c d; constructor
    · intro h; exact (h 3 (by decide)).trans hd0
    · rintro rfl v hv; fin_cases v <;> first | exact absurd hv (by decide) | exact hd0.symm
  simp_rw [hP, hAg]
  rw [sum4_fix_d (fun a b c d => ∏ v ∈ ({0, 1, 2, 3} : Finset (Fin 4)),
    (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
  have hinner : ∀ a : StateA,
      (∑ b : Fin 4, ∑ c : Fin 4, ∏ v ∈ ({0, 1, 2, 3} : Finset (Fin 4)),
        (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c false) (fun u => isEmptyElim u)) =
      pA a * ((1 / 2 : ℝ) * (1 + (1 / 32768 : ℝ) * ∑ i : Fin 3, U a i * V a i * W i)) := by
    intro a
    have hpa := g18_Q_A_D pA hp1 hp2 U V W hU hV hW (mk4 a 0 0 false)
    rw [markov4_QXY_split] at hpa
    have hP0 : (Finset.univ \ ({0} : Finset (Fin 4))) = {1, 2, 3} := by decide
    have hAg0 : ∀ a' b c d, AgreeOn ({3} ∪ {0}) (mk4 a' b c d) (mk4 a 0 0 false) ↔
        a' = a ∧ d = false := by
      intro a' b c d; constructor
      · intro h; exact ⟨h 0 (by decide), h 3 (by decide)⟩
      · rintro ⟨rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hP0, hAg0] at hpa
    rw [sum4_fix_ad (fun a' b c d => ∏ v ∈ ({1, 2, 3} : Finset (Fin 4)),
      (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a' b c d) (fun u => isEmptyElim u))] at hpa
    simp only [mk4, bSign, one_mul] at hpa
    rw [← hpa, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)))]; rfl
  simp_rw [hinner]
  have hfin : ∑ a : StateA, pA a * ((1 / 2 : ℝ) * (1 + (1 / 32768 : ℝ) * ∑ i : Fin 3, U a i * V a i * W i)) =
      (1 / 2 : ℝ) * (∑ a : StateA, pA a) +
      (1 / 65536 : ℝ) * ∑ a : StateA, pA a * ∑ i : Fin 3, U a i * V a i * W i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hfin, hp2, mul_one]

set_option maxHeartbeats 400000 in
/-- **Headline Leibniz-Breaking Theorem 1 (`g18_sigma4_not_PGIdentifiable`):**
On the 4-node diamond `G18` (`A→B, A→C, B→D, C→D`) with all 8 maximal-avoiding inputs `D18`,
target `P(D) = Q({3}, ∅)` is **NOT identifiable over all finite domains**! -/
theorem g18_sigma4_not_PGIdentifiable : ¬ PGIdentifiable G18 D18 {3} ∅ := by
  intro hid
  let M1 := modelG18 p1A p1A_pos p1A_sum_one U1A V1A (fun _ => 1)
    abs_sum_U1_lt abs_sum_V1_lt abs_sum_W1_lt
  let M2 := modelG18 p2A p2A_pos p2A_sum_one U2A V2A lam3
    abs_sum_U2_lt abs_sum_V2_lt abs_sum_W2_lt
  have hagree : ∀ p ∈ D18, ∀ obs, M1.QXY p.1 p.2 obs = M2.QXY p.1 p.2 obs := by
    intro p hp obs
    let b0 : Fin 4 := obs 1
    let c0 : Fin 4 := obs 2
    let d0 : Bool := obs 3
    simp only [D18, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · -- 1. `P_{CD}(B) = 1/4`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) W hU hV hW,
          (∀ i, ∑ a, pA a * U a i = 0) →
          (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {1} {2, 3} obs = 1 / 4 := by
        intro pA hp1 hp2 U V W hU hV hW hU0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({2, 3} : Finset (Fin 4))) = {0, 1} := by decide
        have hAg : ∀ a b c d, AgreeOn ({1} ∪ {2, 3}) (mk4 a b c d) obs ↔
            b = b0 ∧ c = c0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_bcd (fun a b c d => ∏ v ∈ ({0, 1} : Finset (Fin 4)),
          (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
        simp_rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
        exact mean_lin_sum pA hp2 U hU0 (1 / 4) (1 / 32) b0
      rw [heval _ _ _ _ _ _ _ _ _ U1A_mean_p1, heval _ _ _ _ _ _ _ _ _ U2A_mean_p2]
    · -- 2. `P_{BD}(C) = 1/4`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) W hU hV hW,
          (∀ i, ∑ a, pA a * V a i = 0) →
          (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {2} {1, 3} obs = 1 / 4 := by
        intro pA hp1 hp2 U V W hU hV hW hV0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({1, 3} : Finset (Fin 4))) = {0, 2} := by decide
        have hAg : ∀ a b c d, AgreeOn ({2} ∪ {1, 3}) (mk4 a b c d) obs ↔
            b = b0 ∧ c = c0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_bcd (fun a b c d => ∏ v ∈ ({0, 2} : Finset (Fin 4)),
          (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
        simp_rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
        exact mean_lin_sum pA hp2 V hV0 (1 / 4) (1 / 32) c0
      rw [heval _ _ _ _ _ _ _ _ _ V1A_mean_p1, heval _ _ _ _ _ _ _ _ _ V2A_mean_p2]
    · -- 3. `P_D(BC)`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) W hU hV hW,
          (∀ i, ∑ a, pA a * U a i = 0) → (∀ i, ∑ a, pA a * V a i = 0) →
          (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {1, 2} {3} obs =
            (1 / 4 : ℝ) * (1 / 4) + (1 / 4) * (1 / 4) * (1 / 32) * (1 / 32) *
              ∑ i : Fin 3, ∑ j : Fin 3, (∑ a : StateA, pA a * U a i * V a j) * wChar i b0 * wChar j c0 := by
        intro pA hp1 hp2 U V W hU hV hW hU0 hV0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({3} : Finset (Fin 4))) = {0, 1, 2} := by decide
        have hAg : ∀ a b c d, AgreeOn ({1, 2} ∪ {3}) (mk4 a b c d) obs ↔
            b = b0 ∧ c = c0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_bcd (fun a b c d => ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)),
          (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
        have hpr : ∀ a : StateA,
            ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)), (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b0 c0 d0) (fun u => isEmptyElim u) =
            pA a * ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a i * wChar i b0)) *
              ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ j : Fin 3, V a j * wChar j c0)) := by
          intro a; rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; dsimp [modelG18, mk4]; ring
        simp_rw [hpr]
        exact mean_bilin_sum pA hp2 U V hU0 hV0 (1 / 4) (1 / 32) (1 / 4) (1 / 32) b0 c0
      rw [heval _ _ _ _ _ _ _ _ _ U1A_mean_p1 V1A_mean_p1, heval _ _ _ _ _ _ _ _ _ U2A_mean_p2 V2A_mean_p2]
      have hcov : (∑ i : Fin 3, ∑ j : Fin 3, (∑ a : StateA, p1A a * U1A a i * V1A a j) * wChar i b0 * wChar j c0) =
          ∑ i : Fin 3, ∑ j : Fin 3, (∑ a : StateA, p2A a * U2A a i * V2A a j) * wChar i b0 * wChar j c0 :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [cov_UV_eq i j]))
      rw [hcov]
    · -- 4. `P_{AC}(D)`
      rw [g18_Q_AC_D, g18_Q_AC_D]
      congr 1; congr 1; congr 1; apply Finset.sum_congr rfl; intro i _
      dsimp only [U2A]
      rw [show U1A (obs 0) i / lam3 i * (lam3 i * wChar i (obs 2)) = (U1A (obs 0) i / lam3 i * lam3 i) * wChar i (obs 2) by ring,
        div_mul_cancel₀ _ (by fin_cases i <;> norm_num [lam3]), one_mul]
    · -- 5. `P_{AB}(D)`
      rw [g18_Q_AB_D, g18_Q_AB_D]
      congr 1; congr 1; congr 1; apply Finset.sum_congr rfl; intro i _
      dsimp only [V2A]
      rw [show V1A (obs 0) i / lam3 i * (lam3 i * wChar i (obs 1)) = (V1A (obs 0) i / lam3 i * lam3 i) * wChar i (obs 1) by ring,
        div_mul_cancel₀ _ (by fin_cases i <;> norm_num [lam3]), one_mul]
    · -- 6. `P_B(D) = 1/2`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) W hU hV hW,
          (∀ i, ∑ a, pA a * V a i = 0) →
          (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {3} {1} obs = 1 / 2 := by
        intro pA hp1 hp2 U V W hU hV hW hV0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({1} : Finset (Fin 4))) = {0, 2, 3} := by decide
        have hAg : ∀ a b c d, AgreeOn ({3} ∪ {1}) (mk4 a b c d) obs ↔ b = b0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 1 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_bd (fun a b c d => ∏ v ∈ ({0, 2, 3} : Finset (Fin 4)),
          (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u)), Finset.sum_comm]
        have h2 : ∀ c : Fin 4,
            (∑ a : StateA, ∏ v ∈ ({0, 2, 3} : Finset (Fin 4)),
              (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b0 c d0) (fun u => isEmptyElim u)) =
            (1 / 8 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
              ∑ j : Fin 3, (W j * wChar j b0) * wChar j c) := by
          intro c
          have hr : ∀ a : StateA,
              (∏ v ∈ ({0, 2, 3} : Finset (Fin 4)),
                (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b0 c d0) (fun u => isEmptyElim u)) =
              (pA a * ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, V a i * wChar i c))) *
              ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
                ∑ j : Fin 3, (W j * wChar j b0) * wChar j c)) := by
            intro a; rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; dsimp [modelG18, mk4]; ring
          simp_rw [hr]; rw [← Finset.sum_mul, mean_lin_sum pA hp2 V hV0 (1 / 4) (1 / 32) c]; ring
        simp_rw [h2]; rw [walsh4_linear_sum]; norm_num
      rw [heval _ _ _ _ _ _ _ _ _ V1A_mean_p1, heval _ _ _ _ _ _ _ _ _ V2A_mean_p2]
    · -- 7. `P_C(D) = 1/2`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) W hU hV hW,
          (∀ i, ∑ a, pA a * U a i = 0) →
          (modelG18 pA hp1 hp2 U V W hU hV hW).QXY {3} {2} obs = 1 / 2 := by
        intro pA hp1 hp2 U V W hU hV hW hU0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({2} : Finset (Fin 4))) = {0, 1, 3} := by decide
        have hAg : ∀ a b c d, AgreeOn ({3} ∪ {2}) (mk4 a b c d) obs ↔ c = c0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 2 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_cd (fun a b c d => ∏ v ∈ ({0, 1, 3} : Finset (Fin 4)),
          (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c d) (fun u => isEmptyElim u)), Finset.sum_comm]
        have h2 : ∀ b : Fin 4,
            (∑ a : StateA, ∏ v ∈ ({0, 1, 3} : Finset (Fin 4)),
              (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c0 d0) (fun u => isEmptyElim u)) =
            (1 / 8 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
              ∑ j : Fin 3, (W j * wChar j c0) * wChar j b) := by
          intro b
          have hr : ∀ a : StateA,
              (∏ v ∈ ({0, 1, 3} : Finset (Fin 4)),
                (modelG18 pA hp1 hp2 U V W hU hV hW).pV v (mk4 a b c0 d0) (fun u => isEmptyElim u)) =
              (pA a * ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a i * wChar i b))) *
              ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
                ∑ j : Fin 3, (W j * wChar j c0) * wChar j b)) := by
            intro a; rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; dsimp [modelG18, mk4]
            have hs : ∑ i : Fin 3, W i * wChar i b * wChar i c0 =
                ∑ j : Fin 3, (W j * wChar j c0) * wChar j b :=
              Finset.sum_congr rfl (fun j _ => by ring)
            rw [hs]; ring
          simp_rw [hr]; rw [← Finset.sum_mul, mean_lin_sum pA hp2 U hU0 (1 / 4) (1 / 32) b]; ring
        simp_rw [h2]; rw [walsh4_linear_sum]; norm_num
      rw [heval _ _ _ _ _ _ _ _ _ U1A_mean_p1, heval _ _ _ _ _ _ _ _ _ U2A_mean_p2]
    · -- 8. `P_A(D)`
      rw [g18_Q_A_D, g18_Q_A_D]
      congr 1; congr 1; congr 1
      simpa using pointwise_PA_D_eq (obs 0)
  let obs0 : ObsAssign diagDom4 := mk4 (0, 0, false) 0 0 false
  have hT_eq := hid diagDom4 M1 M2
    (modelG18_pos p1A p1A_pos p1A_sum_one U1A V1A _ _ _ _)
    (modelG18_pos p2A p2A_pos p2A_sum_one U2A V2A _ _ _ _)
    hagree obs0
  rw [g18_Q_D _ _ _ _ _ _ _ _ _ obs0 rfl, g18_Q_D _ _ _ _ _ _ _ _ _ obs0 rfl] at hT_eq
  apply target_shift_ne
  have h1 : (∑ a : StateA, p1A a * ∑ i : Fin 3, U1A a i * V1A a i * 1) =
      ∑ a : StateA, p1A a * ∑ i : Fin 3, U1A a i * V1A a i :=
    Finset.sum_congr rfl (fun a _ => by congr 1; exact Finset.sum_congr rfl (fun i _ => mul_one _))
  linarith

/-! ### Part 5: Formal Audited Non-Identifiability of `g19_4` (Shortcut-Chain, `σ = 4` Leibniz) -/

private def d19Dir (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3)

private instance : DecidableRel d19Dir := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Shortcut-chain 4-node DAG `g19_4`: `0→1, 0→3, 1→2, 2→3` (`A→B, A→D, B→C, C→D`). -/
def G19 : SemiMarkovianGraph (Fin 4) Empty where
  dir := d19Dir
  decDir := inferInstance
  acyclic := by
    have hlt : ∀ u v : Fin 4, d19Dir u v → u.val < v.val := by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    have htr : ∀ u v : Fin 4, Relation.TransGen d19Dir u v → u.val < v.val := by
      intro u v h; induction h with
      | single h' => exact hlt _ _ h'
      | tail _ h' ih => exact lt_trans ih (hlt _ _ h')
    intro v hv; exact lt_irrefl _ (htr v v hv)
  uChild₁ u := isEmptyElim u
  uChild₂ u := isEmptyElim u
  uChild_ne u := isEmptyElim u

/-- All 8 maximal-avoiding inputs for `g19_4` (`T = P(D) = Q({3}, ∅)`):
`P_{CD}(B), P_{AD}(C), P_D(C), P_{BC}(D), P_{AB}(D), P_B(D), P_A(D), P_C(BD)`. -/
def D19 : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  { ({1}, {2, 3}), ({2}, {0, 3}), ({2}, {3}), ({3}, {1, 2}),
    ({3}, {0, 1}), ({3}, {1}), ({3}, {0}), ({1, 3}, {2}) }

/-- Construct strictly positive 3-mode diagonal Walsh model on `G19`. -/
noncomputable def modelG19 (pA : StateA → ℝ) (hpA_pos : ∀ a, 0 < pA a)
    (hpA_sum : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (C : Fin 3 → ℝ)
    (hU : ∀ a b, |(1 / 32 : ℝ) * ∑ i, U a i * wChar i b| < 1)
    (hC : ∀ b c, |(1 / 32 : ℝ) * ∑ i, C i * wChar i b * wChar i c| < 1)
    (hV : ∀ a c, |(1 / 32 : ℝ) * ∑ i, V a i * wChar i c| < 1) :
    CausalModel G19 diagDom4 where
  DomU u := isEmptyElim u
  finU u := isEmptyElim u
  decU u := isEmptyElim u
  nonemptyU u := isEmptyElim u
  pU u := isEmptyElim u
  pU_nonneg u := isEmptyElim u
  pU_sum_one u := isEmptyElim u
  pV v o _ := match v with
    | 0 => pA (o 0)
    | 1 => (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U (o 0) i * wChar i (o 1))
    | 2 => (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, C i * wChar i (o 1) * wChar i (o 2))
    | 3 => (1 / 2 : ℝ) * (1 + bSign (o 3) *
        ((1 / 32 : ℝ) * ∑ i : Fin 3, V (o 0) i * wChar i (o 2)))
  pV_nonneg v o _ := by
    fin_cases v
    · exact le_of_lt (hpA_pos _)
    · linarith [(abs_lt.mp (hU (o 0) (o 1))).1]
    · linarith [(abs_lt.mp (hC (o 1) (o 2))).1]
    · dsimp only; have hbd := abs_lt.mp (hV (o 0) (o 2))
      cases (o 3 : Bool) <;> simp only [bSign] <;> linarith
  pV_local v o₁ o₂ _ _ hv hdir _ := by
    fin_cases v
    · exact congrArg pA hv
    · have h0 : o₁ 0 = o₂ 0 := hdir 0 (by decide)
      have h1 : o₁ 1 = o₂ 1 := hv
      dsimp only; rw [h0, h1]
    · have h1 : o₁ 1 = o₂ 1 := hdir 1 (by decide)
      have h2 : o₁ 2 = o₂ 2 := hv
      dsimp only; rw [h1, h2]
    · have h0 : o₁ 0 = o₂ 0 := hdir 0 (by decide)
      have h2 : o₁ 2 = o₂ 2 := hdir 2 (by decide)
      have h3 : o₁ 3 = o₂ 3 := hv
      dsimp only; rw [h0, h2, h3]
  pV_sum_one v o _ := by
    fin_cases v
    · convert hpA_sum using 1
      apply Finset.sum_congr rfl; intro x _
      change pA (Function.update o 0 x 0) = pA x
      rw [Function.update_self 0 x o]
    · change ∑ x : Fin 4, (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) *
        ∑ i : Fin 3, U (Function.update o 1 x 0) i * wChar i (Function.update o 1 x 1)) = 1
      have hupd : ∀ x : Fin 4,
          (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U (Function.update o 1 x 0) i * wChar i (Function.update o 1 x 1)) =
          (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U (o 0) i * wChar i x) := by
        intro x
        rw [Function.update_self 1 x o, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1) x o]
      rw [Finset.sum_congr rfl (fun x _ => hupd x), walsh4_linear_sum]; norm_num
    · change ∑ x : Fin 4, (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) *
        ∑ i : Fin 3, C i * wChar i (Function.update o 2 x 1) * wChar i (Function.update o 2 x 2)) = 1
      have hupd : ∀ x : Fin 4,
          (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, C i * wChar i (Function.update o 2 x 1) * wChar i (Function.update o 2 x 2)) =
          (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, (C i * wChar i (o 1)) * wChar i x) := by
        intro x
        rw [Function.update_self 2 x o, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) x o]
      rw [Finset.sum_congr rfl (fun x _ => hupd x), walsh4_linear_sum]; norm_num
    · change ∑ x : Bool, (1 / 2 : ℝ) * (1 + bSign (Function.update o 3 x 3) *
        ((1 / 32 : ℝ) * ∑ i : Fin 3, V (Function.update o 3 x 0) i * wChar i (Function.update o 3 x 2))) = 1
      have hupd : ∀ x : Bool,
          (1 / 2 : ℝ) * (1 + bSign (Function.update o 3 x 3) *
            ((1 / 32 : ℝ) * ∑ i : Fin 3, V (Function.update o 3 x 0) i * wChar i (Function.update o 3 x 2))) =
          (1 / 2 : ℝ) * (1 + bSign x *
            ((1 / 32 : ℝ) * ∑ i : Fin 3, V (o 0) i * wChar i (o 2))) := by
        intro x
        rw [Function.update_self 3 x o, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3) x o,
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) x o]
      rw [Finset.sum_congr rfl (fun x _ => hupd x), Fintype.sum_bool]
      simp only [bSign]; ring

private lemma modelG19_pos (pA : StateA → ℝ) (hpA_pos : ∀ a, 0 < pA a) (hpA_sum : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (C : Fin 3 → ℝ)
    (hU : ∀ a b, |(1 / 32 : ℝ) * ∑ i, U a i * wChar i b| < 1)
    (hC : ∀ b c, |(1 / 32 : ℝ) * ∑ i, C i * wChar i b * wChar i c| < 1)
    (hV : ∀ a c, |(1 / 32 : ℝ) * ∑ i, V a i * wChar i c| < 1) :
    (modelG19 pA hpA_pos hpA_sum U V C hU hC hV).IsPositive := by
  intro obs; unfold CausalModel.Pobs CausalModel.Q
  refine Finset.sum_pos (fun l _ => mul_pos ?_ (by simp)) Finset.univ_nonempty
  apply Finset.prod_pos; intro v _
  fin_cases v
  · exact hpA_pos _
  · change (0 : ℝ) < (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i, U (obs 0) i * wChar i (obs 1))
    linarith [(abs_lt.mp (hU (obs 0) (obs 1))).1]
  · change (0 : ℝ) < (1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i, C i * wChar i (obs 1) * wChar i (obs 2))
    linarith [(abs_lt.mp (hC (obs 1) (obs 2))).1]
  · change (0 : ℝ) < (1 / 2 : ℝ) * (1 + bSign (obs 3) *
      ((1 / 32 : ℝ) * ∑ i, V (obs 0) i * wChar i (obs 2)))
    have hbd := abs_lt.mp (hV (obs 0) (obs 2))
    cases (obs 3 : Bool) <;> simp only [bSign] <;> linarith

private lemma g19_Q_AD_C (pA : StateA → ℝ) (hp1 : ∀ a, 0 < pA a) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (C : Fin 3 → ℝ) hU hC hV (obs : ObsAssign diagDom4) :
    (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {2} {0, 3} obs =
      (1 / 4 : ℝ) * (1 + (1 / 1024 : ℝ) * ∑ i : Fin 3, U (obs 0) i * (C i * wChar i (obs 2))) := by
  let a0 : StateA := obs 0
  let c0 : Fin 4 := obs 2
  let d0 : Bool := obs 3
  rw [markov4_QXY_split]
  have hP : (Finset.univ \ ({0, 3} : Finset (Fin 4))) = {1, 2} := by decide
  have hAg : ∀ a b c d, AgreeOn ({2} ∪ {0, 3}) (mk4 a b c d) obs ↔
      a = a0 ∧ c = c0 ∧ d = d0 := by
    intro a b c d; constructor
    · intro h; exact ⟨h 0 (by decide), h 2 (by decide), h 3 (by decide)⟩
    · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
  simp_rw [hP, hAg]
  rw [sum4_fix_acd (fun a b c d => ∏ v ∈ ({1, 2} : Finset (Fin 4)),
    (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
  have h1 : ∀ b : Fin 4,
      (∏ v ∈ ({1, 2} : Finset (Fin 4)),
        (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a0 b c0 d0) (fun u => isEmptyElim u)) =
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a0 i * wChar i b)) *
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ j : Fin 3, (C j * wChar j c0) * wChar j b)) := by
    intro b
    rw [Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]; dsimp [modelG19, mk4]
    have hs : ∑ i : Fin 3, C i * wChar i b * wChar i c0 =
        ∑ j : Fin 3, (C j * wChar j c0) * wChar j b :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]
  simp_rw [h1]; rw [walsh4_bilinear_sum]; ring

private lemma g19_Q_AB_D (pA : StateA → ℝ) (hp1 : ∀ a, 0 < pA a) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (C : Fin 3 → ℝ) hU hC hV (obs : ObsAssign diagDom4) :
    (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {3} {0, 1} obs =
      (1 / 2 : ℝ) * (1 + bSign (obs 3) * (1 / 1024 : ℝ) *
        ∑ i : Fin 3, V (obs 0) i * (C i * wChar i (obs 1))) := by
  let a0 : StateA := obs 0
  let b0 : Fin 4 := obs 1
  let d0 : Bool := obs 3
  rw [markov4_QXY_split]
  have hP : (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} := by decide
  have hAg : ∀ a b c d, AgreeOn ({3} ∪ {0, 1}) (mk4 a b c d) obs ↔
      a = a0 ∧ b = b0 ∧ d = d0 := by
    intro a b c d; constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide)⟩
    · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
  simp_rw [hP, hAg]
  rw [sum4_fix_abd (fun a b c d => ∏ v ∈ ({2, 3} : Finset (Fin 4)),
    (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
  have h1 : ∀ c : Fin 4,
      (∏ v ∈ ({2, 3} : Finset (Fin 4)),
        (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a0 b0 c d0) (fun u => isEmptyElim u)) =
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ j : Fin 3, (C j * wChar j b0) * wChar j c)) *
      ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
        ∑ i : Fin 3, V a0 i * wChar i c)) := by
    intro c
    rw [Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]; dsimp [modelG19, mk4]; ring
  simp_rw [h1]; rw [walsh4_bilinear_sum]
  have hs : ∑ i : Fin 3, (C i * wChar i b0) * V a0 i =
      ∑ i : Fin 3, V a0 i * (C i * wChar i b0) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs]; ring

private lemma g19_Q_A_D (pA : StateA → ℝ) (hp1 : ∀ a, 0 < pA a) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (C : Fin 3 → ℝ) hU hC hV (obs : ObsAssign diagDom4) :
    (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {3} {0} obs =
      (1 / 2 : ℝ) * (1 + bSign (obs 3) * (1 / 32768 : ℝ) *
        ∑ i : Fin 3, U (obs 0) i * V (obs 0) i * C i) := by
  let a0 : StateA := obs 0
  let d0 : Bool := obs 3
  rw [markov4_QXY_split]
  have hP : (Finset.univ \ ({0} : Finset (Fin 4))) = {1, 2, 3} := by decide
  have hAg : ∀ a b c d, AgreeOn ({3} ∪ {0}) (mk4 a b c d) obs ↔ a = a0 ∧ d = d0 := by
    intro a b c d; constructor
    · intro h; exact ⟨h 0 (by decide), h 3 (by decide)⟩
    · rintro ⟨rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
  simp_rw [hP, hAg]
  rw [sum4_fix_ad (fun a b c d => ∏ v ∈ ({1, 2, 3} : Finset (Fin 4)),
    (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
  have h1 : ∀ b : Fin 4,
      (∑ c : Fin 4, ∏ v ∈ ({1, 2, 3} : Finset (Fin 4)),
        (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a0 b c d0) (fun u => isEmptyElim u)) =
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a0 i * wChar i b)) *
      (∑ c : Fin 4,
        ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ k : Fin 3, (C k * wChar k b) * wChar k c)) *
        ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
          ∑ j : Fin 3, V a0 j * wChar j c))) := by
    intro b; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; dsimp [modelG19, mk4]; ring
  simp_rw [h1, walsh4_bilinear_sum]
  have hrew : ∀ b : Fin 4,
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a0 i * wChar i b)) *
      (4 * (1 / 4 : ℝ) * (1 / 2 : ℝ) *
        (1 + (1 / 32 : ℝ) * (bSign d0 * (1 / 32 : ℝ)) *
          ∑ j : Fin 3, (C j * wChar j b) * V a0 j)) =
      ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a0 i * wChar i b)) *
      ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 1024 : ℝ)) *
        ∑ j : Fin 3, (V a0 j * C j) * wChar j b)) := by
    intro b
    have hs : ∑ j : Fin 3, (C j * wChar j b) * V a0 j =
        ∑ j : Fin 3, (V a0 j * C j) * wChar j b :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]; ring
  simp_rw [hrew, walsh4_bilinear_sum]
  have hfin : ∑ i : Fin 3, U a0 i * (V a0 i * C i) =
      ∑ i : Fin 3, U a0 i * V a0 i * C i :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hfin]; ring

private lemma g19_Q_D (pA : StateA → ℝ) (hp1 : ∀ a, 0 < pA a) (hp2 : ∑ a, pA a = 1)
    (U V : StateA → Fin 3 → ℝ) (C : Fin 3 → ℝ) hU hC hV (obs0 : ObsAssign diagDom4)
    (hd0 : obs0 3 = false) :
    (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {3} ∅ obs0 =
      1 / 2 + (1 / 65536 : ℝ) * ∑ a : StateA, pA a * ∑ i : Fin 3, U a i * V a i * C i := by
  rw [markov4_QXY_split]
  have hP : (Finset.univ \ (∅ : Finset (Fin 4))) = {0, 1, 2, 3} := by decide
  have hAg : ∀ a b c d, AgreeOn ({3} ∪ ∅) (mk4 a b c d) obs0 ↔ d = false := by
    intro a b c d; constructor
    · intro h; exact (h 3 (by decide)).trans hd0
    · rintro rfl v hv; fin_cases v <;> first | exact absurd hv (by decide) | exact hd0.symm
  simp_rw [hP, hAg]
  rw [sum4_fix_d (fun a b c d => ∏ v ∈ ({0, 1, 2, 3} : Finset (Fin 4)),
    (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
  have hinner : ∀ a : StateA,
      (∑ b : Fin 4, ∑ c : Fin 4, ∏ v ∈ ({0, 1, 2, 3} : Finset (Fin 4)),
        (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c false) (fun u => isEmptyElim u)) =
      pA a * ((1 / 2 : ℝ) * (1 + (1 / 32768 : ℝ) * ∑ i : Fin 3, U a i * V a i * C i)) := by
    intro a
    have hpa := g19_Q_A_D pA hp1 hp2 U V C hU hC hV (mk4 a 0 0 false)
    rw [markov4_QXY_split] at hpa
    have hP0 : (Finset.univ \ ({0} : Finset (Fin 4))) = {1, 2, 3} := by decide
    have hAg0 : ∀ a' b c d, AgreeOn ({3} ∪ {0}) (mk4 a' b c d) (mk4 a 0 0 false) ↔
        a' = a ∧ d = false := by
      intro a' b c d; constructor
      · intro h; exact ⟨h 0 (by decide), h 3 (by decide)⟩
      · rintro ⟨rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
    simp_rw [hP0, hAg0] at hpa
    rw [sum4_fix_ad (fun a' b c d => ∏ v ∈ ({1, 2, 3} : Finset (Fin 4)),
      (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a' b c d) (fun u => isEmptyElim u))] at hpa
    simp only [mk4, bSign, one_mul] at hpa
    rw [← hpa, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)))]; rfl
  simp_rw [hinner]
  have hfin : ∑ a : StateA, pA a * ((1 / 2 : ℝ) * (1 + (1 / 32768 : ℝ) * ∑ i : Fin 3, U a i * V a i * C i)) =
      (1 / 2 : ℝ) * (∑ a : StateA, pA a) +
      (1 / 65536 : ℝ) * ∑ a : StateA, pA a * ∑ i : Fin 3, U a i * V a i * C i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hfin, hp2, mul_one]

set_option maxHeartbeats 400000 in
/-- **Headline Leibniz-Breaking Theorem 2 (`g19_sigma4_not_PGIdentifiable`):**
On the 4-node shortcut-chain `G19` (`A→B, A→D, B→C, C→D`) with all 8 maximal-avoiding inputs `D19`,
target `P(D) = Q({3}, ∅)` is **NOT identifiable over all finite domains**! -/
theorem g19_sigma4_not_PGIdentifiable : ¬ PGIdentifiable G19 D19 {3} ∅ := by
  intro hid
  let M1 := modelG19 p1A p1A_pos p1A_sum_one U1A V1A (fun _ => 1)
    abs_sum_U1_lt abs_sum_W1_lt abs_sum_V1_lt
  let M2 := modelG19 p2A p2A_pos p2A_sum_one U2A V2A lam3
    abs_sum_U2_lt abs_sum_W2_lt abs_sum_V2_lt
  have hagree : ∀ p ∈ D19, ∀ obs, M1.QXY p.1 p.2 obs = M2.QXY p.1 p.2 obs := by
    intro p hp obs
    let b0 : Fin 4 := obs 1
    let c0 : Fin 4 := obs 2
    let d0 : Bool := obs 3
    simp only [D19, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · -- 1. `P_{CD}(B) = 1/4`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) C hU hC hV,
          (∀ i, ∑ a, pA a * U a i = 0) →
          (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {1} {2, 3} obs = 1 / 4 := by
        intro pA hp1 hp2 U V C hU hC hV hU0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({2, 3} : Finset (Fin 4))) = {0, 1} := by decide
        have hAg : ∀ a b c d, AgreeOn ({1} ∪ {2, 3}) (mk4 a b c d) obs ↔
            b = b0 ∧ c = c0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_bcd (fun a b c d => ∏ v ∈ ({0, 1} : Finset (Fin 4)),
          (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
        simp_rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
        exact mean_lin_sum pA hp2 U hU0 (1 / 4) (1 / 32) b0
      rw [heval _ _ _ _ _ _ _ _ _ U1A_mean_p1, heval _ _ _ _ _ _ _ _ _ U2A_mean_p2]
    · -- 2. `P_{AD}(C)`
      rw [g19_Q_AD_C, g19_Q_AD_C]
      congr 1; congr 1; congr 1; apply Finset.sum_congr rfl; intro i _
      dsimp only [U2A]
      rw [show U1A (obs 0) i / lam3 i * (lam3 i * wChar i (obs 2)) =
        (U1A (obs 0) i / lam3 i * lam3 i) * wChar i (obs 2) by ring,
        div_mul_cancel₀ _ (by fin_cases i <;> norm_num [lam3]), one_mul]
    · -- 3. `P_D(C) = 1/4`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) C hU hC hV,
          (∀ i, ∑ a, pA a * U a i = 0) →
          (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {2} {3} obs = 1 / 4 := by
        intro pA hp1 hp2 U V C hU hC hV hU0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({3} : Finset (Fin 4))) = {0, 1, 2} := by decide
        have hAg : ∀ a b c d, AgreeOn ({2} ∪ {3}) (mk4 a b c d) obs ↔
            c = c0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 2 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_cd (fun a b c d => ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)),
          (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
        have h1 : ∀ a : StateA,
            (∑ b : Fin 4, ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)),
              (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c0 d0) (fun u => isEmptyElim u)) =
            pA a * ∑ b : Fin 4,
              ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a i * wChar i b)) *
              ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ j : Fin 3, (C j * wChar j c0) * wChar j b)) := by
          intro a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
          rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; dsimp [modelG19, mk4]
          have hs : ∑ i : Fin 3, C i * wChar i b * wChar i c0 =
              ∑ j : Fin 3, (C j * wChar j c0) * wChar j b :=
            Finset.sum_congr rfl (fun j _ => by ring)
          rw [hs]
        simp_rw [h1, walsh4_bilinear_sum]
        have hrew : ∀ a : StateA,
            pA a * (4 * (1 / 4 : ℝ) * (1 / 4 : ℝ) *
              (1 + (1 / 32 : ℝ) * (1 / 32 : ℝ) * ∑ i : Fin 3, U a i * (C i * wChar i c0))) =
            pA a * ((1 / 4 : ℝ) * (1 + (1 / 1024 : ℝ) * ∑ i : Fin 3, (U a i * C i) * wChar i c0)) := by
          intro a
          have hs : ∑ i : Fin 3, U a i * (C i * wChar i c0) =
              ∑ i : Fin 3, (U a i * C i) * wChar i c0 :=
            Finset.sum_congr rfl (fun i _ => by ring)
          rw [hs]; ring
        simp_rw [hrew]
        exact mean_lin_sum pA hp2 (fun a i => U a i * C i) (fun i => by
          have : ∑ a : StateA, pA a * (U a i * C i) = (∑ a : StateA, pA a * U a i) * C i := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
          rw [this, hU0 i, zero_mul]) (1 / 4) (1 / 1024) c0
      rw [heval _ _ _ _ _ _ _ _ _ U1A_mean_p1, heval _ _ _ _ _ _ _ _ _ U2A_mean_p2]
    · -- 4. `P_{BC}(D) = 1/2`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) C hU hC hV,
          (∀ i, ∑ a, pA a * V a i = 0) →
          (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {3} {1, 2} obs = 1 / 2 := by
        intro pA hp1 hp2 U V C hU hC hV hV0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({1, 2} : Finset (Fin 4))) = {0, 3} := by decide
        have hAg : ∀ a b c d, AgreeOn ({3} ∪ {1, 2}) (mk4 a b c d) obs ↔
            b = b0 ∧ c = c0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_bcd (fun a b c d => ∏ v ∈ ({0, 3} : Finset (Fin 4)),
          (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
        have hrew : ∀ a : StateA,
            ∏ v ∈ ({0, 3} : Finset (Fin 4)), (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b0 c0 d0) (fun u => isEmptyElim u) =
            pA a * ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
              ∑ i : Fin 3, V a i * wChar i c0)) := by
          intro a; rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3)]; dsimp [modelG19, mk4]; ring
        simp_rw [hrew]
        exact mean_lin_sum pA hp2 V hV0 (1 / 2) (bSign d0 * (1 / 32)) c0
      rw [heval _ _ _ _ _ _ _ _ _ V1A_mean_p1, heval _ _ _ _ _ _ _ _ _ V2A_mean_p2]
    · -- 5. `P_{AB}(D)`
      rw [g19_Q_AB_D, g19_Q_AB_D]
      congr 1; congr 1; congr 1; apply Finset.sum_congr rfl; intro i _
      dsimp only [V2A]
      rw [show V1A (obs 0) i / lam3 i * (lam3 i * wChar i (obs 1)) =
        (V1A (obs 0) i / lam3 i * lam3 i) * wChar i (obs 1) by ring,
        div_mul_cancel₀ _ (by fin_cases i <;> norm_num [lam3]), one_mul]
    · -- 6. `P_B(D) = 1/2`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) C hU hC hV,
          (∀ i, ∑ a, pA a * V a i = 0) →
          (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {3} {1} obs = 1 / 2 := by
        intro pA hp1 hp2 U V C hU hC hV hV0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({1} : Finset (Fin 4))) = {0, 2, 3} := by decide
        have hAg : ∀ a b c d, AgreeOn ({3} ∪ {1}) (mk4 a b c d) obs ↔ b = b0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 1 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_bd (fun a b c d => ∏ v ∈ ({0, 2, 3} : Finset (Fin 4)),
          (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
        have h1 : ∀ a : StateA,
            (∑ c : Fin 4, ∏ v ∈ ({0, 2, 3} : Finset (Fin 4)),
              (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b0 c d0) (fun u => isEmptyElim u)) =
            pA a * ∑ c : Fin 4,
              ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ j : Fin 3, (C j * wChar j b0) * wChar j c)) *
              ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
                ∑ i : Fin 3, V a i * wChar i c)) := by
          intro a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
          rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; dsimp [modelG19, mk4]; ring
        simp_rw [h1, walsh4_bilinear_sum]
        have hrew : ∀ a : StateA,
            pA a * (4 * (1 / 4 : ℝ) * (1 / 2 : ℝ) *
              (1 + (1 / 32 : ℝ) * (bSign d0 * (1 / 32 : ℝ)) *
                ∑ i : Fin 3, (C i * wChar i b0) * V a i)) =
            pA a * ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 1024 : ℝ)) *
              ∑ i : Fin 3, (V a i * C i) * wChar i b0)) := by
          intro a
          have hs : ∑ i : Fin 3, (C i * wChar i b0) * V a i =
              ∑ i : Fin 3, (V a i * C i) * wChar i b0 :=
            Finset.sum_congr rfl (fun i _ => by ring)
          rw [hs]; ring
        simp_rw [hrew]
        exact mean_lin_sum pA hp2 (fun a i => V a i * C i) (fun i => by
          have : ∑ a : StateA, pA a * (V a i * C i) = (∑ a : StateA, pA a * V a i) * C i := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
          rw [this, hV0 i, zero_mul]) (1 / 2) (bSign d0 * (1 / 1024)) b0
      rw [heval _ _ _ _ _ _ _ _ _ V1A_mean_p1, heval _ _ _ _ _ _ _ _ _ V2A_mean_p2]
    · -- 7. `P_A(D)`
      rw [g19_Q_A_D, g19_Q_A_D]
      congr 1; congr 1; congr 1
      simpa using pointwise_PA_D_eq (obs 0)
    · -- 8. `P_C(BD)`
      have heval : ∀ (pA : StateA → ℝ) hp1 hp2 (U V : StateA → Fin 3 → ℝ) C hU hC hV,
          (∀ i, ∑ a, pA a * U a i = 0) → (∀ i, ∑ a, pA a * V a i = 0) →
          (modelG19 pA hp1 hp2 U V C hU hC hV).QXY {1, 3} {2} obs =
            (1 / 4 : ℝ) * (1 / 2) + (1 / 4) * (1 / 2) * (1 / 32) *
              (bSign d0 * (1 / 32)) *
              ∑ i : Fin 3, ∑ j : Fin 3, (∑ a : StateA, pA a * U a i * V a j) * wChar i b0 * wChar j c0 := by
        intro pA hp1 hp2 U V C hU hC hV hU0 hV0
        rw [markov4_QXY_split]
        have hP : (Finset.univ \ ({2} : Finset (Fin 4))) = {0, 1, 3} := by decide
        have hAg : ∀ a b c d, AgreeOn ({1, 3} ∪ {2}) (mk4 a b c d) obs ↔
            b = b0 ∧ c = c0 ∧ d = d0 := by
          intro a b c d; constructor
          · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
          · rintro ⟨rfl, rfl, rfl⟩ v hv; fin_cases v <;> first | exact absurd hv (by decide) | rfl
        simp_rw [hP, hAg]
        rw [sum4_fix_bcd (fun a b c d => ∏ v ∈ ({0, 1, 3} : Finset (Fin 4)),
          (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b c d) (fun u => isEmptyElim u))]
        have hpr : ∀ a : StateA,
            ∏ v ∈ ({0, 1, 3} : Finset (Fin 4)), (modelG19 pA hp1 hp2 U V C hU hC hV).pV v (mk4 a b0 c0 d0) (fun u => isEmptyElim u) =
            pA a * ((1 / 4 : ℝ) * (1 + (1 / 32 : ℝ) * ∑ i : Fin 3, U a i * wChar i b0)) *
              ((1 / 2 : ℝ) * (1 + (bSign d0 * (1 / 32 : ℝ)) *
                ∑ j : Fin 3, V a j * wChar j c0)) := by
          intro a; rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; dsimp [modelG19, mk4]; ring
        simp_rw [hpr]
        exact mean_bilin_sum pA hp2 U V hU0 hV0 (1 / 4) (1 / 32) (1 / 2)
          (bSign d0 * (1 / 32)) b0 c0
      rw [heval _ _ _ _ _ _ _ _ _ U1A_mean_p1 V1A_mean_p1, heval _ _ _ _ _ _ _ _ _ U2A_mean_p2 V2A_mean_p2]
      have hcov : (∑ i : Fin 3, ∑ j : Fin 3, (∑ a : StateA, p1A a * U1A a i * V1A a j) * wChar i b0 * wChar j c0) =
          ∑ i : Fin 3, ∑ j : Fin 3, (∑ a : StateA, p2A a * U2A a i * V2A a j) * wChar i b0 * wChar j c0 :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [cov_UV_eq i j]))
      rw [hcov]
  let obs0 : ObsAssign diagDom4 := mk4 (0, 0, false) 0 0 false
  have hT_eq := hid diagDom4 M1 M2
    (modelG19_pos p1A p1A_pos p1A_sum_one U1A V1A _ _ _ _)
    (modelG19_pos p2A p2A_pos p2A_sum_one U2A V2A _ _ _ _)
    hagree obs0
  rw [g19_Q_D _ _ _ _ _ _ _ _ _ obs0 rfl, g19_Q_D _ _ _ _ _ _ _ _ _ obs0 rfl] at hT_eq
  apply target_shift_ne
  have h1 : (∑ a : StateA, p1A a * ∑ i : Fin 3, U1A a i * V1A a i * 1) =
      ∑ a : StateA, p1A a * ∑ i : Fin 3, U1A a i * V1A a i :=
    Finset.sum_congr rfl (fun a _ => by congr 1; exact Finset.sum_congr rfl (fun i _ => mul_one _))
  linarith

end DiagWalsh3Mode

end TCWalshVandermonde
end Causality
