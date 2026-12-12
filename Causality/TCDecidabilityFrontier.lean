import Causality.TCCyclicLRProj
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Decidability Frontier, Exact Super-Polynomial Dimension Lower Bounds (`2^{k-1}`), & Algebraic Barriers (`TCDecidabilityFrontier`)

This module formalizes the mathematical core of the **Decidability vs. Undecidability &
Dimension-Cutoff Investigation** for all-finite-domain partial-scope causal identifiability
(`PGIdentifiable` / `QuiverTraceID` / `SignedTensorNetID`):

## Headline Results

### Part 1: Exact Spectral-Torus Exponential Dimension Lower Bound (`d_min ≥ 2^{k-1}`)
1. **`vandermonde_power_sum_zero_imp`**: Elementary induction (zero determinants needed) showing
   that vanishing power sums `∑_{z ∈ S} c z * z^m = 0` (`∀ m ≥ 1`, `0 ∉ S`) force `c ≡ 0`.
2. **`coprime_power_zero_sum_card_ge`**: For ANY `k` pairwise coprime positive integers
   `p : Fin k → ℕ` and ANY nonzero finitely supported signed integer multiplicity `f : ℂ → ℤ`
   (`f 0 = 0`) whose fibers under `z ↦ z^(p j)` all sum to `0`, **`2 ^ k ≤ supp(f).card`**!
3. **`end_exists_multiset_trace_pow_eq` & `matrix_exists_multiset_trace_pow_eq`**: Every complex
   `d × d` matrix admits an eigenvalue multiset `Λ` of size `d` with `(C^m).trace = ∑ λ ∈ Λ, λ^m`
   for all `m ≥ 1` (proved directly via `Module.End.exists_eigenvalue` + block complement induction).
4. **`coprime_power_matrix_trace_dim_lower_bound` & `coprime_power_real_matrix_trace_dim_lower_bound`**:
   For ANY `k ≥ 1` pairwise coprime positive integers `p_1, …, p_k` and ANY real or complex
   `d × d` matrices `C, C'` satisfying `(C^(p j * m)).trace = (C'^(p j * m)).trace` for all
   `j : Fin k, m ≥ 1`: **if `d < 2 ^ (k - 1)`, then `C.trace = C'.trace`**!

### Part 2: Sharp Real Orthogonal Upper Bounds (`d = 2` at `L = 7`, `SO(2^k)` for ALL `k`)
5. **`rot2_L7_counterexample`**: Exact `2 × 2` real orthogonal witness `C = R(5π/6)`, `C' = R(π/6)`
   separating `Tr(C) = -√3 ≠ √3 = Tr(C')` while `S * C^2 * S = (C')^2` and `C^3 = (C')^3`,
   establishing the exact real minimum dimension **`d_min^ℝ = 2`** for the `L = 7` (`p = {2, 3}`)
   2-component cycle!
6. **`general_coprime_real_counterexample`**: For EVERY `m : ℕ` (`k = m + 1 ≥ 1`) and EVERY
   `p : Fin (m + 1) → ℕ` (`∀ j, 2 ≤ p j`), constructs explicit `2 ^ (m + 1) × 2 ^ (m + 1)` real
   orthogonal block-rotation matrices `C, C'` and explicit permutation matrices `Q j` with
   `Q j * C ^ (p j) = (C') ^ (p j) * Q j` and exact trace gap
   `C.trace - (C').trace = 2 ^ (m + 2) * ∏ j, sin(π / p j) > 0`!

### Part 3: Multi-Component Cycle-Trace Super-Polynomial Dimension Separation
7. **`coprime_cycle_fixed_dim_id` & `coprime_cycle_not_all_dim_id`**: On the `L`-cycle
   (`L = ∑ j, (p j + 1)`) with `k = m + 1` disjoint winding-`p j` arc-cycles `𝒜_p`:
   - Every `d × d` real matrix twin with **`d < 2 ^ m`** satisfies
     `(M_0 ⋯ M_{L-1}).trace = (M'_0 ⋯ M'_{L-1}).trace`;
   - At **`d = 2 ^ (m + 1)`**, an explicit real orthogonal `L`-cycle twin matches EVERY arc in
     `𝒜_p` while separating the cycle trace (`d_min(L) ≥ 2^{Ω(√(L / log L))}`, ruling out ALL
     polynomial dimension cutoffs!).

### Part 4: Algebraic Barriers & Exact Separation Witnesses
8. **`gl_quiver_trace_id_of_conj_mem_subgroup`**: Stallings–Baumslag Invertible Quiver Sufficiency
   (if `c_T` is conjugate in the free group to a product of premise words and their inverses, then
   `Tr(M(c_T)) = Tr(M'(c_T))` for ALL invertible twins `M, M' : E → GL(Fin d, ℝ)`).
9. **`invertible_vs_singular_gap`**: Exact separation between invertible and all-matrix quiver
   identifiability (`XY = X'Y' ∧ YZ = Y'Z' ∧ ZW = Z'W'` identifies `Tr(XW)` over `GL_d(ℝ)` for all
   `d`, yet fails over `M_1(ℝ)`!).
10. **`nonabelian_d2_vs_d1_separation`**: `ABCD = A'B'C'D' ∧ CD = C'D'` identifies `Tr(BACD)` at
    `d = 1` yet fails at `d = 2` via an explicit `SL_2(ℤ)` twin (`2 ≠ 3`).
11. **`jordan_nilpotent_exact_dmin`**: For every `k ≥ 1`, `A^k B = A^k B' ⇒ Tr(A^{k-1} B) = Tr(A^{k-1} B')`
    holds for ALL `d < k` (via Fitting kernel stabilization) and fails at `d = k` via the `k × k`
    nilpotent Jordan shift!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCDecidabilityFrontier

/-! ### Part 1: Exact Spectral-Torus Exponential Dimension Lower Bound (`d_min ≥ 2^{k-1}`) -/

section SpectralTorusLowerBound

/-- Elementary Vandermonde power-sum uniqueness (no determinants needed):
if `0 ∉ S` and `∑ z ∈ S, c z * z ^ m = 0` for all `m ≥ 1`, then `c z = 0` for all `z ∈ S`. -/
theorem vandermonde_power_sum_zero_imp
    (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) (c : ℂ → ℂ)
    (hsum : ∀ m : ℕ, 1 ≤ m → ∑ z ∈ S, c z * z ^ m = 0) :
    ∀ z ∈ S, c z = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => intro z hz; exact absurd hz (Finset.notMem_empty z)
  | @insert a s has ih =>
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self a s)
    have hs0 : (0 : ℂ) ∉ s := fun h => h0 (Finset.mem_insert_of_mem h)
    let c' : ℂ → ℂ := fun z => c z * (z - a)
    have hsum' : ∀ m : ℕ, 1 ≤ m → ∑ z ∈ s, c' z * z ^ m = 0 := by
      intro m hm
      have h1 := hsum (m + 1) (by omega)
      have h2 := hsum m hm
      rw [Finset.sum_insert has] at h1 h2
      have hdiff :
          (c a * a ^ (m + 1) + ∑ z ∈ s, c z * z ^ (m + 1)) -
            a * (c a * a ^ m + ∑ z ∈ s, c z * z ^ m) = 0 := by
        rw [h1, h2]; ring
      have hlin :
          (c a * a ^ (m + 1) + ∑ z ∈ s, c z * z ^ (m + 1)) -
            a * (c a * a ^ m + ∑ z ∈ s, c z * z ^ m) =
            ∑ z ∈ s, c' z * z ^ m := by
        rw [mul_add, Finset.mul_sum]
        have hca : c a * a ^ (m + 1) - a * (c a * a ^ m) = 0 := by
          rw [pow_succ]; ring
        calc (c a * a ^ (m + 1) + ∑ z ∈ s, c z * z ^ (m + 1)) -
              (a * (c a * a ^ m) + ∑ x ∈ s, a * (c x * x ^ m))
            = (c a * a ^ (m + 1) - a * (c a * a ^ m)) +
                ((∑ z ∈ s, c z * z ^ (m + 1)) - ∑ x ∈ s, a * (c x * x ^ m)) := by ring
          _ = ∑ z ∈ s, (c z * z ^ (m + 1) - a * (c z * z ^ m)) := by
                rw [hca, zero_add, Finset.sum_sub_distrib]
          _ = ∑ z ∈ s, c' z * z ^ m := by
                apply Finset.sum_congr rfl; intro z _
                simp only [c', pow_succ]; ring
      rw [← hlin]; exact hdiff
    have hs_zero : ∀ z ∈ s, c z = 0 := by
      intro z hz
      have hcz : c z * (z - a) = 0 := ih hs0 c' hsum' z hz
      have hza : z - a ≠ 0 := sub_ne_zero.mpr (fun h => has (h ▸ hz))
      exact (mul_eq_zero.mp hcz).resolve_right hza
    have hca_zero : c a = 0 := by
      have h1 := hsum 1 le_rfl
      rw [Finset.sum_insert has] at h1
      have hrest : ∑ z ∈ s, c z * z ^ 1 = 0 := by
        apply Finset.sum_eq_zero; intro z hz; rw [hs_zero z hz, zero_mul]
      rw [hrest, add_zero, pow_one] at h1
      exact (mul_eq_zero.mp h1).resolve_right ha0
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · exact hca_zero
    · exact hs_zero z hzs

/-- Coprime-power root-of-unity cancellation in `ℂ`:
if `ζ ^ N = 1`, `ζ ^ p = 1`, `0 < p`, and `Nat.Coprime N p`, then `ζ = 1`. -/
private lemma complex_eq_one_of_pow_coprime {ζ : ℂ} {N p : ℕ}
    (hp : 0 < p) (hcop : Nat.Coprime N p) (hN : ζ ^ N = 1) (hpow : ζ ^ p = 1) :
    ζ = 1 := by
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.ne_of_gt hp)] at hpow; exact zero_ne_one hpow
  have hbez : (1 : ℤ) = (N : ℤ) * Nat.gcdA N p + (p : ℤ) * Nat.gcdB N p := by
    have h := Nat.gcd_eq_gcd_ab N p
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  calc ζ = ζ ^ (1 : ℤ) := (zpow_one ζ).symm
    _ = ζ ^ ((N : ℤ) * Nat.gcdA N p + (p : ℤ) * Nat.gcdB N p) := by rw [← hbez]
    _ = (ζ ^ (N : ℤ)) ^ Nat.gcdA N p * (ζ ^ (p : ℤ)) ^ Nat.gcdB N p := by
          rw [zpow_add₀ hζ0, zpow_mul, zpow_mul]
    _ = (1 : ℂ) ^ Nat.gcdA N p * (1 : ℂ) ^ Nat.gcdB N p := by
          rw [zpow_natCast, zpow_natCast, hN, hpow]
    _ = 1 := by simp

/-- **THEOREM (`coprime_power_zero_sum_card_ge`):**
For ANY `k` pairwise coprime positive integers `p : Fin k → ℕ` and ANY nonzero finitely supported
integer multiplicity function `f : ℂ → ℤ` supported on `S` (`0 ∉ S`, `∀ z ∈ S, f z ≠ 0`,
`S.Nonempty`) whose fiber sums under `z ↦ z ^ (p j)` vanish for every `j : Fin k`:
**`2 ^ k ≤ S.card`**! -/
theorem coprime_power_zero_sum_card_ge :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      (∀ i, 0 < p i) →
      (∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) →
      ∀ (S : Finset ℂ) (f : ℂ → ℤ),
        (0 : ℂ) ∉ S →
        (∀ z ∈ S, f z ≠ 0) →
        S.Nonempty →
        (∀ (j : Fin k) (w : ℂ), ∑ z ∈ S.filter (fun z => z ^ p j = w), f z = 0) →
        2 ^ k ≤ S.card
  | 0, _, _, _, S, _, _, _, hne, _ => by
      simpa using Finset.Nonempty.card_pos hne
  | k + 1, p, hp_pos, hcop, S, f, h0, hfnz, hne, hfib => by
      let p' : Fin k → ℕ := fun i => p i.castSucc
      let pk : ℕ := p (Fin.last k)
      let N : ℕ := ∏ i : Fin k, p' i
      have hcop_N : Nat.Coprime N pk := by
        apply Nat.Coprime.prod_left
        intro i _
        exact hcop i.castSucc (Fin.last k) (Fin.castSucc_lt_last i).ne
      -- Every nonempty `N`-power fiber `E u := S.filter (fun z => z ^ N = u)` has `|E u| ≥ 2 ^ k`.
      have hfiber_card : ∀ u : ℂ, (S.filter (fun z => z ^ N = u)).Nonempty →
          2 ^ k ≤ (S.filter (fun z => z ^ N = u)).card := by
        intro u hu
        apply coprime_power_zero_sum_card_ge k p'
          (fun i => hp_pos i.castSucc)
          (fun i j hij => hcop i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective k h)))
          (S.filter (fun z => z ^ N = u)) f
        · intro hmem; exact h0 (Finset.mem_filter.mp hmem).1
        · intro z hz; exact hfnz z (Finset.mem_filter.mp hz).1
        · exact hu
        · intro j w
          have hdvd : p' j ∣ N := Finset.dvd_prod_of_mem p' (Finset.mem_univ j)
          obtain ⟨q, hq⟩ := hdvd
          by_cases hwu : w ^ q = u
          · have heq : (S.filter (fun z => z ^ N = u)).filter (fun z => z ^ p' j = w) =
                S.filter (fun z => z ^ p' j = w) := by
              ext z
              simp only [Finset.mem_filter]
              constructor
              · intro ⟨⟨hzS, _⟩, hzp⟩; exact ⟨hzS, hzp⟩
              · intro ⟨hzS, hzp⟩
                refine ⟨⟨hzS, ?_⟩, hzp⟩
                rw [hq, pow_mul, hzp, hwu]
            rw [heq]
            exact hfib j.castSucc w
          · have hempty : (S.filter (fun z => z ^ N = u)).filter (fun z => z ^ p' j = w) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro z hz
              simp only [Finset.mem_filter] at hz
              have h1 : z ^ N = w ^ q := by rw [hq, pow_mul, hz.2]
              exact hwu (h1.symm.trans hz.1.2)
            rw [hempty, Finset.sum_empty]
      -- Pick `z0 ∈ S`, and find `z1 ∈ S` with `z1 ≠ z0` and `z1 ^ pk = z0 ^ pk`.
      obtain ⟨z0, hz0S⟩ := hne
      have hz0_ne : z0 ≠ 0 := fun h => h0 (h ▸ hz0S)
      let Fk := S.filter (fun z => z ^ pk = z0 ^ pk)
      have hz0_Fk : z0 ∈ Fk := Finset.mem_filter.mpr ⟨hz0S, rfl⟩
      have hFk_sum : ∑ z ∈ Fk, f z = 0 := hfib (Fin.last k) (z0 ^ pk)
      have hex_z1 : ∃ z1 ∈ Fk, z1 ≠ z0 := by
        by_contra hno
        push Not at hno
        have hFk_eq : Fk = {z0} := by
          ext z; simp only [Finset.mem_singleton]
          exact ⟨fun hz => hno z hz, fun h => h ▸ hz0_Fk⟩
        rw [hFk_eq, Finset.sum_singleton] at hFk_sum
        exact hfnz z0 hz0S hFk_sum
      obtain ⟨z1, hz1_Fk, hz1_ne⟩ := hex_z1
      have hz1S : z1 ∈ S := (Finset.mem_filter.mp hz1_Fk).1
      have hz1_pow : z1 ^ pk = z0 ^ pk := (Finset.mem_filter.mp hz1_Fk).2
      -- Show `z0 ^ N ≠ z1 ^ N` by coprimality of `N` and `pk`!
      have hu_ne : z0 ^ N ≠ z1 ^ N := by
        intro hN_eq
        have hζ_N : (z1 / z0) ^ N = 1 := by
          rw [div_pow, ← hN_eq, div_self (pow_ne_zero N hz0_ne)]
        have hζ_pk : (z1 / z0) ^ pk = 1 := by
          rw [div_pow, hz1_pow, div_self (pow_ne_zero pk hz0_ne)]
        have hζ_one : z1 / z0 = 1 :=
          complex_eq_one_of_pow_coprime (hp_pos (Fin.last k)) hcop_N hζ_N hζ_pk
        exact hz1_ne ((div_eq_one_iff_eq hz0_ne).mp hζ_one)
      -- Two disjoint fibers `E (z0 ^ N)` and `E (z1 ^ N)` inside `S`, each of size `≥ 2 ^ k`!
      let E0 := S.filter (fun z => z ^ N = z0 ^ N)
      let E1 := S.filter (fun z => z ^ N = z1 ^ N)
      have hdisj : Disjoint E0 E1 := by
        rw [Finset.disjoint_left]
        intro z hz0' hz1'
        exact hu_ne ((Finset.mem_filter.mp hz0').2.symm.trans (Finset.mem_filter.mp hz1').2)
      have hsub : E0 ∪ E1 ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard0 : 2 ^ k ≤ E0.card := hfiber_card (z0 ^ N) ⟨z0, Finset.mem_filter.mpr ⟨hz0S, rfl⟩⟩
      have hcard1 : 2 ^ k ≤ E1.card := hfiber_card (z1 ^ N) ⟨z1, Finset.mem_filter.mpr ⟨hz1S, rfl⟩⟩
      calc 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        _ ≤ E0.card + E1.card := Nat.add_le_add hcard0 hcard1
        _ = (E0 ∪ E1).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ S.card := Finset.card_le_card hsub

/-- **Multiset Spectral-Torus Dimension Lower Bound:**
If two multisets `Λ₁, Λ₂ : Multiset ℂ` of cardinality `≤ d` have identical `(p j * m)`-th power
sums for `k` pairwise coprime positive integers `p_1, …, p_k` and all `m ≥ 1`, and `d < 2 ^ (k - 1)`,
then `Λ₁.sum = Λ₂.sum`! -/
theorem coprime_power_multiset_dim_lower_bound
    {k d : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hp_pos : ∀ i, 0 < p i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (Λ₁ Λ₂ : Multiset ℂ) (hcard1 : Λ₁.card ≤ d) (hcard2 : Λ₂.card ≤ d)
    (hpow : ∀ (j : Fin k) (m : ℕ), 1 ≤ m →
      (Λ₁.map (fun z => z ^ (p j * m))).sum = (Λ₂.map (fun z => z ^ (p j * m))).sum)
    (hd : d < 2 ^ (k - 1)) :
    Λ₁.sum = Λ₂.sum := by
  let f : ℂ → ℤ := fun z => (Λ₁.count z : ℤ) - (Λ₂.count z : ℤ)
  let U : Finset ℂ := (Λ₁.toFinset ∪ Λ₂.toFinset).erase 0
  let S : Finset ℂ := U.filter (fun z => f z ≠ 0)
  have h0S : (0 : ℂ) ∉ S := fun h =>
    (Finset.notMem_erase 0 _) (Finset.mem_filter.mp h).1
  have hfnz : ∀ z ∈ S, f z ≠ 0 := fun z hz => (Finset.mem_filter.mp hz).2
  -- Helper: for any `r ≥ 1`, `∑ z ∈ U, f z * z^r = (Λ₁.map (·^r)).sum - (Λ₂.map (·^r)).sum`.
  have hsum_U : ∀ (r : ℕ), 1 ≤ r →
      (∑ z ∈ U, (f z : ℂ) * z ^ r) =
        (Λ₁.map (fun z => z ^ r)).sum - (Λ₂.map (fun z => z ^ r)).sum := by
    intro r hr
    have h1_gen : ∀ (M : Multiset ℂ),
        (M.map (fun z => z ^ r)).sum =
          ∑ z ∈ M.toFinset, (M.count z : ℂ) * z ^ r := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | @cons a m ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih]
          by_cases ha : a ∈ m.toFinset
          · have hto : (a ::ₘ m).toFinset = m.toFinset := by
              ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
              exact ⟨fun h => h.elim (fun h => h ▸ Multiset.mem_toFinset.mp ha) id, Or.inr⟩
            rw [hto, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
            have hrest : ∑ x ∈ m.toFinset.erase a, ((a ::ₘ m).count x : ℂ) * x ^ r =
                ∑ x ∈ m.toFinset.erase a, (m.count x : ℂ) * x ^ r := by
              apply Finset.sum_congr rfl; intro x hx
              rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
            rw [hrest, Multiset.count_cons_self]
            push_cast; ring
          · have hto : (a ::ₘ m).toFinset = insert a m.toFinset := by
              ext x; simp [Multiset.mem_toFinset]
            rw [hto, Finset.sum_insert ha]
            have hrest : ∑ x ∈ m.toFinset, ((a ::ₘ m).count x : ℂ) * x ^ r =
                ∑ x ∈ m.toFinset, (m.count x : ℂ) * x ^ r := by
              apply Finset.sum_congr rfl; intro x hx
              have hxa : x ≠ a := fun h => ha (h ▸ hx)
              rw [Multiset.count_cons_of_ne hxa]
            have hcnt0 : m.count a = 0 := Multiset.count_eq_zero.mpr (fun h => ha (Multiset.mem_toFinset.mpr h))
            rw [hrest, Multiset.count_cons_self, hcnt0]
            simp
    have hL : ∀ (M : Multiset ℂ), (∀ z ∈ M, z = 0 ∨ z ∈ U) →
        (M.map (fun z => z ^ r)).sum = ∑ z ∈ U, (M.count z : ℂ) * z ^ r := by
      intro M hM
      rw [h1_gen M]
      have h2 : ∑ z ∈ M.toFinset, (M.count z : ℂ) * z ^ r =
          ∑ z ∈ M.toFinset.erase 0, (M.count z : ℂ) * z ^ r := by
        by_cases h0M : (0 : ℂ) ∈ M.toFinset
        · rw [← Finset.add_sum_erase _ _ h0M, zero_pow (Nat.ne_of_gt hr), mul_zero, zero_add]
        · rw [Finset.erase_eq_of_notMem h0M]
      rw [h2]
      apply Finset.sum_subset
      · intro z hz
        rcases hM z (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz)) with rfl | hzU
        · exact absurd hz (Finset.notMem_erase 0 _)
        · exact hzU
      · intro z hzU hznot
        have hzM : z ∉ M := by
          intro hmem
          have hz0 : z ≠ 0 := (Finset.mem_erase.mp hzU).1
          exact hznot (Finset.mem_erase.mpr ⟨hz0, Multiset.mem_toFinset.mpr hmem⟩)
        rw [Multiset.count_eq_zero.mpr hzM]; simp
    have hM1 : ∀ z ∈ Λ₁, z = 0 ∨ z ∈ U := by
      intro z hz
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · exact Or.inr (Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hz)⟩)
    have hM2 : ∀ z ∈ Λ₂, z = 0 ∨ z ∈ U := by
      intro z hz
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · exact Or.inr (Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz)⟩)
    rw [hL Λ₁ hM1, hL Λ₂ hM2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro z _
    simp only [f, Int.cast_sub, Int.cast_natCast]; ring
  -- Every `p j`-power fiber of `f` on `S` sums to `0`!
  have hfib : ∀ (j : Fin k) (w : ℂ), ∑ z ∈ S.filter (fun z => z ^ p j = w), f z = 0 := by
    intro j
    let W : Finset ℂ := U.image (fun z => z ^ p j)
    have h0W : (0 : ℂ) ∉ W := by
      intro hmem
      obtain ⟨z, hzU, hzp⟩ := Finset.mem_image.mp hmem
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hzU).1
      exact pow_ne_zero (p j) hz0 hzp
    let cW : ℂ → ℂ := fun w => ((∑ z ∈ U.filter (fun z => z ^ p j = w), f z : ℤ) : ℂ)
    have hW_sum : ∀ m : ℕ, 1 ≤ m → ∑ w ∈ W, cW w * w ^ m = 0 := by
      intro m hm
      have hre : ∑ w ∈ W, cW w * w ^ m = ∑ z ∈ U, (f z : ℂ) * z ^ (p j * m) := by
        calc ∑ w ∈ W, cW w * w ^ m
            = ∑ w ∈ W, ∑ z ∈ U.filter (fun z => z ^ p j = w), (f z : ℂ) * z ^ (p j * m) := by
                apply Finset.sum_congr rfl; intro w _
                simp only [cW, Int.cast_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro z hz
                rw [pow_mul, (Finset.mem_filter.mp hz).2]
          _ = ∑ z ∈ U, (f z : ℂ) * z ^ (p j * m) := by
                exact Finset.sum_fiberwise_of_maps_to (s := U) (t := W) (g := fun z : ℂ => z ^ p j)
                  (fun z hz => Finset.mem_image_of_mem _ hz) _
      rw [hre, hsum_U (p j * m) (Nat.mul_pos (hp_pos j) hm), hpow j m hm, sub_self]
    have hW_zero := vandermonde_power_sum_zero_imp W h0W cW hW_sum
    intro w
    have hSU : ∑ z ∈ S.filter (fun z => z ^ p j = w), f z =
        ∑ z ∈ U.filter (fun z => z ^ p j = w), f z := by
      apply Finset.sum_subset
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzS, hzp⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, hzp⟩
      · intro z hzU hznot
        rcases Finset.mem_filter.mp hzU with ⟨hzU', hzp⟩
        by_contra hne
        exact hznot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzU', hne⟩, hzp⟩)
    rw [hSU]
    by_cases hw : w ∈ W
    · exact Int.cast_eq_zero.mp (hW_zero w hw)
    · have hempty : U.filter (fun z => z ^ p j = w) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact hw (Finset.mem_image.mpr ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩)
      rw [hempty, Finset.sum_empty]
  -- If `S` were nonempty, `2 ^ k ≤ S.card ≤ ∑ |f z| ≤ 2 * d`, contradicting `d < 2 ^ (k - 1)`!
  have hS_empty : S = ∅ := by
    by_contra hne
    have h2k : 2 ^ k ≤ S.card :=
      coprime_power_zero_sum_card_ge k p hp_pos hcop S f h0S hfnz
        (Finset.nonempty_iff_ne_empty.mpr hne) hfib
    have hcard_le : (S.card : ℤ) ≤ ∑ z ∈ S, |f z| := by
      calc (S.card : ℤ) = ∑ _z ∈ S, (1 : ℤ) := by simp
        _ ≤ ∑ z ∈ S, |f z| := Finset.sum_le_sum (fun z hz => Int.one_le_abs (hfnz z hz))
    have habs_le : ∑ z ∈ S, |f z| ≤ (2 * d : ℤ) := by
      have htri : ∑ z ∈ S, |f z| ≤ ∑ z ∈ U, ((Λ₁.count z : ℤ) + (Λ₂.count z : ℤ)) := by
        calc ∑ z ∈ S, |f z|
            ≤ ∑ z ∈ U, |f z| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
          _ ≤ ∑ z ∈ U, ((Λ₁.count z : ℤ) + (Λ₂.count z : ℤ)) := by
              apply Finset.sum_le_sum; intro z _
              calc |(Λ₁.count z : ℤ) - (Λ₂.count z : ℤ)|
                  ≤ |(Λ₁.count z : ℤ)| + |(Λ₂.count z : ℤ)| := abs_sub _ _
                _ = (Λ₁.count z : ℤ) + (Λ₂.count z : ℤ) := by
                      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      have hcnt1 : ∑ z ∈ U, Λ₁.count z ≤ d := by
        calc ∑ z ∈ U, Λ₁.count z
            = ∑ z ∈ U ∩ Λ₁.toFinset, Λ₁.count z := by
                symm
                apply Finset.sum_subset Finset.inter_subset_left
                intro z hzU hznot
                have hzM : z ∉ Λ₁ := fun hm => hznot (Finset.mem_inter.mpr ⟨hzU, Multiset.mem_toFinset.mpr hm⟩)
                exact Multiset.count_eq_zero.mpr hzM
          _ ≤ ∑ z ∈ Λ₁.toFinset, Λ₁.count z :=
                Finset.sum_le_sum_of_subset Finset.inter_subset_right
          _ = Λ₁.card := Multiset.toFinset_sum_count_eq Λ₁
          _ ≤ d := hcard1
      have hcnt2 : ∑ z ∈ U, Λ₂.count z ≤ d := by
        calc ∑ z ∈ U, Λ₂.count z
            = ∑ z ∈ U ∩ Λ₂.toFinset, Λ₂.count z := by
                symm
                apply Finset.sum_subset Finset.inter_subset_left
                intro z hzU hznot
                have hzM : z ∉ Λ₂ := fun hm => hznot (Finset.mem_inter.mpr ⟨hzU, Multiset.mem_toFinset.mpr hm⟩)
                exact Multiset.count_eq_zero.mpr hzM
          _ ≤ ∑ z ∈ Λ₂.toFinset, Λ₂.count z :=
                Finset.sum_le_sum_of_subset Finset.inter_subset_right
          _ = Λ₂.card := Multiset.toFinset_sum_count_eq Λ₂
          _ ≤ d := hcard2
      calc ∑ z ∈ S, |f z|
          ≤ ∑ z ∈ U, ((Λ₁.count z : ℤ) + (Λ₂.count z : ℤ)) := htri
        _ = ((∑ z ∈ U, Λ₁.count z : ℕ) : ℤ) + ((∑ z ∈ U, Λ₂.count z : ℕ) : ℤ) := by
              rw [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
        _ ≤ (d : ℤ) + (d : ℤ) := add_le_add (Int.ofNat_le.mpr hcnt1) (Int.ofNat_le.mpr hcnt2)
        _ = (2 * d : ℤ) := by ring
    have h2k_le : 2 ^ k ≤ 2 * d := by
      have h1 : (2 ^ k : ℤ) ≤ (2 * d : ℤ) :=
        le_trans (Int.ofNat_le.mpr h2k) (le_trans hcard_le habs_le)
      exact_mod_cast h1
    have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
    omega
  -- Since `S = ∅`, `f z = 0` for all `z ∈ U`, hence `Λ₁.sum = Λ₂.sum`!
  have hU_zero : ∀ z ∈ U, f z = 0 := by
    intro z hzU
    by_contra hne
    have hmem : z ∈ S := Finset.mem_filter.mpr ⟨hzU, hne⟩
    rw [hS_empty] at hmem
    exact Finset.notMem_empty z hmem
  have h1 := hsum_U 1 le_rfl
  have hzero : ∑ z ∈ U, (f z : ℂ) * z ^ 1 = 0 := by
    apply Finset.sum_eq_zero; intro z hz; rw [hU_zero z hz]; simp
  rw [hzero] at h1
  have hmap1 : Λ₁.map (fun z => z ^ 1) = Λ₁ := by simp
  have hmap2 : Λ₂.map (fun z => z ^ 1) = Λ₂ := by simp
  rw [hmap1, hmap2] at h1
  exact sub_eq_zero.mp h1.symm

/-- Self-contained existence of a complex eigenvalue on any nontrivial finite-dimensional
`ℂ`-vector space (proved via `minpoly` + `IsAlgClosed.exists_root`). -/
private lemma complex_end_exists_eigenvalue
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (f : Module.End ℂ V) :
    ∃ (μ : ℂ) (v : V), v ≠ 0 ∧ f v = μ • v := by
  have hint : IsIntegral ℂ f := Algebra.IsIntegral.isIntegral f
  let P : Polynomial ℂ := minpoly ℂ f
  have hP_pos : 0 < P.degree := minpoly.degree_pos hint
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P (ne_of_gt hP_pos)
  obtain ⟨q, hPq⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
  have hP_ne : P ≠ 0 := minpoly.ne_zero hint
  have hq_ne : q ≠ 0 := fun h0 => hP_ne (by rw [hPq, h0, mul_zero])
  have hq_deg : q.degree < P.degree := by
    rw [hPq, Polynomial.degree_mul, Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree hq_ne]
    exact_mod_cast (by omega : q.natDegree < 1 + q.natDegree)
  have haeval_q : Polynomial.aeval f q ≠ 0 := by
    intro h0
    have hle := minpoly.min ℂ f (Polynomial.monic_mul_leadingCoeff_inv hq_ne)
      (by rw [map_mul, h0, zero_mul])
    have hdeg_eq : (q * Polynomial.C (q.leadingCoeff)⁻¹).degree = q.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)), add_zero]
    rw [hdeg_eq] at hle
    exact not_lt_of_ge hle hq_deg
  have hex_w : ∃ w : V, (Polynomial.aeval f q) w ≠ 0 := by
    by_contra hno
    push Not at hno
    exact haeval_q (LinearMap.ext hno)
  obtain ⟨w, hw⟩ := hex_w
  refine ⟨μ, (Polynomial.aeval f q) w, hw, ?_⟩
  have hzero : (f - μ • (1 : Module.End ℂ V)) ((Polynomial.aeval f q) w) = 0 := by
    have h1 : f - μ • (1 : Module.End ℂ V) = Polynomial.aeval f (Polynomial.X - Polynomial.C μ) := by
      simp [Algebra.smul_def]
    rw [h1, ← mul_apply_eq_comp, ← map_mul, ← hPq]
    change (Polynomial.aeval f P) w = 0
    rw [minpoly.aeval ℂ f]; rfl
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hzero
  exact hzero

/-- Every linear endomorphism `f` on an `n`-dimensional complex vector space admits a multiset `Λ`
of `n` eigenvalues satisfying `LinearMap.trace ℂ V (f ^ m) = (Λ.map (· ^ m)).sum` for all `m ≥ 1`. -/
theorem end_exists_multiset_trace_pow_eq :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (f : Module.End ℂ V),
        ∃ Λ : Multiset ℂ, Λ.card = n ∧
          ∀ m : ℕ, 1 ≤ m → LinearMap.trace ℂ V (f ^ m) = (Λ.map (· ^ m)).sum
  | 0, V, _, _, _, hfin, f => by
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin
      refine ⟨0, rfl, fun m _ => ?_⟩
      have h0 : f ^ m = 0 := LinearMap.ext (fun _ => Subsingleton.elim _ _)
      rw [h0, map_zero]; simp
  | n + 1, V, _, _, _, hfin, f => by
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hfin]; exact Nat.succ_pos n)
      obtain ⟨μ, v, hv_ne, hfv⟩ := complex_end_exists_eigenvalue f
      let L : Submodule ℂ V := Submodule.span ℂ {v}
      have hL_act : ∀ x ∈ L, f x = μ • x := by
        intro x hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, hfv, smul_comm]
      have hL_fin : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
      obtain ⟨K, hLK⟩ := Submodule.exists_isCompl L
      let e : (L × K) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl L K hLK
      have hK_fin : Module.finrank ℂ K = n := by
        have h1 : Module.finrank ℂ (L × K) = Module.finrank ℂ V := e.finrank_eq
        rw [Module.finrank_prod, hL_fin, hfin] at h1
        omega
      let g : Module.End ℂ (L × K) := e.symm.conj f
      have hg_pow : ∀ m : ℕ, g ^ m = e.symm.conj (f ^ m) := by
        intro m
        induction m with
        | zero => apply LinearMap.ext; intro x; simp [g, LinearEquiv.conj_apply]
        | succ m ih =>
            rw [pow_succ, pow_succ, ih]
            apply LinearMap.ext; intro x
            simp [g, LinearEquiv.conj_apply]
      have hg_L : ∀ l : L, g (l, 0) = (μ • l, 0) := by
        intro l
        have h1 : e (μ • l, 0) = f (e (l, 0)) := by
          change (μ • l).val + (0 : K).val = f (l.val + (0 : K).val)
          simp [hL_act l.val l.property]
        change e.symm (f (e (l, 0))) = (μ • l, 0)
        rw [← h1, e.symm_apply_apply]
      let hK : Module.End ℂ K := (LinearMap.snd ℂ L K).comp (g.comp (LinearMap.inr ℂ L K))
      have hg_snd : ∀ (l : L) (k : K), (g (l, k)).2 = hK k := by
        intro l k
        have hsplit : (l, k) = (l, 0) + (0, k) := by ext <;> simp
        rw [hsplit, map_add, hg_L l]
        simp [hK]
      have hg_pow_L : ∀ (m : ℕ) (l : L), (g ^ m) (l, 0) = (μ ^ m • l, 0) := by
        intro m
        induction m with
        | zero => intro l; simp
        | succ m ih =>
            intro l
            rw [pow_succ', mul_apply_eq_comp, ih, hg_L]
            simp [pow_succ', mul_smul]
      have hg_pow_snd : ∀ (m : ℕ) (l : L) (k : K), ((g ^ m) (l, k)).2 = (hK ^ m) k := by
        intro m
        induction m with
        | zero => intro l k; simp
        | succ m ih =>
            intro l k
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            have hstep := hg_snd ((g ^ m) (l, k)).1 ((g ^ m) (l, k)).2
            rw [Prod.mk.eta, ih l k] at hstep
            exact hstep
      obtain ⟨Λ', hΛ'_card, hΛ'_tr⟩ := end_exists_multiset_trace_pow_eq n hK_fin hK
      refine ⟨μ ::ₘ Λ', by simp [hΛ'_card], fun m hm => ?_⟩
      -- Compute trace via product basis `bL.prod bK` on `L × K`!
      let bL : Module.Basis (Fin 1) ℂ L := Module.finBasisOfFinrankEq ℂ L hL_fin
      let bK : Module.Basis (Fin n) ℂ K := Module.finBasisOfFinrankEq ℂ K hK_fin
      let b : Module.Basis (Fin 1 ⊕ Fin n) ℂ (L × K) := bL.prod bK
      have htr_conj : LinearMap.trace ℂ V (f ^ m) = LinearMap.trace ℂ (L × K) (g ^ m) := by
        rw [hg_pow, LinearMap.trace_conj']
      rw [htr_conj, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      simp only [Matrix.diag_apply, Fintype.sum_sum_type]
      have hL_diag : ∑ i : Fin 1, LinearMap.toMatrix b b (g ^ m) (Sum.inl i) (Sum.inl i) = μ ^ m := by
        rw [Fin.sum_univ_one]
        rw [LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hg_pow_L, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : bL.repr (bL 0) 0 = 1 := by simp [Module.Basis.repr_self]
        rw [h1, mul_one]
      have hK_diag : ∑ j : Fin n, LinearMap.toMatrix b b (g ^ m) (Sum.inr j) (Sum.inr j) =
          LinearMap.trace ℂ K (hK ^ m) := by
        rw [LinearMap.trace_eq_matrix_trace ℂ bK, Matrix.trace]
        simp only [Matrix.diag_apply]
        apply Finset.sum_congr rfl; intro j _
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
            Module.Basis.prod_repr_inr]
        simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, hg_pow_snd]
      rw [hL_diag, hK_diag, hΛ'_tr m hm]
      simp

/-- Every `d × d` complex matrix `C` admits an eigenvalue multiset `Λ` of cardinality `d`
matching `(C ^ m).trace` for all `m ≥ 1`. -/
theorem matrix_exists_multiset_trace_pow_eq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) :
    ∃ Λ : Multiset ℂ, Λ.card = d ∧
      ∀ m : ℕ, 1 ≤ m → (C ^ m).trace = (Λ.map (· ^ m)).sum := by
  have hfin : Module.finrank ℂ (Fin d → ℂ) = d := Module.finrank_fin_fun ℂ
  obtain ⟨Λ, hcard, htr⟩ := end_exists_multiset_trace_pow_eq d hfin (Matrix.toLin' C)
  refine ⟨Λ, hcard, fun m hm => ?_⟩
  have h1 : (C ^ m).trace = LinearMap.trace ℂ (Fin d → ℂ) ((Matrix.toLin' C) ^ m) := by
    rw [← Matrix.toLin'_pow, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d))]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, htr m hm]

/-- **HEADLINE THEOREM 1 — Exact Exponential Dimension Lower Bound over `ℂ`
(`coprime_power_matrix_trace_dim_lower_bound`):**
For ANY `k ≥ 1` pairwise coprime positive integers `p_1, …, p_k` and ANY `C, C' : Matrix (Fin d) (Fin d) ℂ`:
if `(C ^ (p j * m)).trace = (C' ^ (p j * m)).trace` for all `j : Fin k, m ≥ 1` and
**`d < 2 ^ (k - 1)`**, then **`C.trace = C'.trace`**! -/
theorem coprime_power_matrix_trace_dim_lower_bound
    {k d : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hp_pos : ∀ i, 0 < p i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (C C' : Matrix (Fin d) (Fin d) ℂ)
    (hpow : ∀ (j : Fin k) (m : ℕ), 1 ≤ m →
      (C ^ (p j * m)).trace = (C' ^ (p j * m)).trace)
    (hd : d < 2 ^ (k - 1)) :
    C.trace = C'.trace := by
  obtain ⟨Λ₁, hcard1, htr1⟩ := matrix_exists_multiset_trace_pow_eq C
  obtain ⟨Λ₂, hcard2, htr2⟩ := matrix_exists_multiset_trace_pow_eq C'
  have hpowΛ : ∀ (j : Fin k) (m : ℕ), 1 ≤ m →
      (Λ₁.map (fun z => z ^ (p j * m))).sum = (Λ₂.map (fun z => z ^ (p j * m))).sum := by
    intro j m hm
    have hpos : 1 ≤ p j * m := Nat.mul_pos (hp_pos j) hm
    rw [← htr1 (p j * m) hpos, ← htr2 (p j * m) hpos, hpow j m hm]
  have hsum := coprime_power_multiset_dim_lower_bound hk p hp_pos hcop Λ₁ Λ₂
    (le_of_eq hcard1) (le_of_eq hcard2) hpowΛ hd
  have hC1 : C.trace = Λ₁.sum := by
    have h := htr1 1 le_rfl; simp only [pow_one, Multiset.map_id'] at h; exact h
  have hC2 : C'.trace = Λ₂.sum := by
    have h := htr2 1 le_rfl; simp only [pow_one, Multiset.map_id'] at h; exact h
  rw [hC1, hC2, hsum]

/-- **HEADLINE THEOREM 2 — Exact Exponential Dimension Lower Bound over `ℝ`
(`coprime_power_real_matrix_trace_dim_lower_bound`):**
Same exact `d < 2 ^ (k - 1)` identifiability cutoff for real `d × d` matrices `C, C'`. -/
theorem coprime_power_real_matrix_trace_dim_lower_bound
    {k d : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hp_pos : ∀ i, 0 < p i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (C C' : Matrix (Fin d) (Fin d) ℝ)
    (hpow : ∀ (j : Fin k) (m : ℕ), 1 ≤ m →
      (C ^ (p j * m)).trace = (C' ^ (p j * m)).trace)
    (hd : d < 2 ^ (k - 1)) :
    C.trace = C'.trace := by
  let f : ℝ →+* ℂ := Complex.ofRealHom
  let Cc : Matrix (Fin d) (Fin d) ℂ := C.map f
  let Cc' : Matrix (Fin d) (Fin d) ℂ := C'.map f
  have hmap_pow : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ),
      (M.map f) ^ r = (M ^ r).map f := by
    intro M r
    induction r with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ r ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
  have hmap_tr : ∀ (M : Matrix (Fin d) (Fin d) ℝ), (M.map f).trace = f M.trace := by
    intro M; simp [Matrix.trace, Matrix.diag, map_sum]
  have hpowC : ∀ (j : Fin k) (m : ℕ), 1 ≤ m →
      (Cc ^ (p j * m)).trace = (Cc' ^ (p j * m)).trace := by
    intro j m hm
    simp only [Cc, Cc', hmap_pow, hmap_tr, hpow j m hm]
  have htrC := coprime_power_matrix_trace_dim_lower_bound hk p hp_pos hcop Cc Cc' hpowC hd
  simp only [Cc, Cc', hmap_tr] at htrC
  exact Complex.ofReal_injective htrC

end SpectralTorusLowerBound

/-! ### Part 2: Sharp Real Orthogonal Upper Bounds (`d = 2` at `L = 7`, `SO(2^k)` for ALL `k`) -/

section SharpRealUpperBounds

/-- `2 × 2` real planar rotation matrix `R(θ)`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

lemma rot2_zero : rot2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2]

lemma rot2_mul (α β : ℝ) : rot2 α * rot2 β = rot2 (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rot2_pow (θ : ℝ) (n : ℕ) : rot2 θ ^ n = rot2 ((n : ℝ) * θ) := by
  induction n with
  | zero => simp [rot2_zero]
  | succ n ih =>
      rw [pow_succ, ih, rot2_mul]
      congr 1; push_cast; ring

lemma rot2_add_two_pi (θ : ℝ) : rot2 (θ + 2 * Real.pi) = rot2 θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma rot2_sub_two_pi (θ : ℝ) : rot2 (θ - 2 * Real.pi) = rot2 θ := by
  have h := rot2_add_two_pi (θ - 2 * Real.pi)
  simpa [sub_add_cancel] using h.symm

lemma rot2_trace (θ : ℝ) : (rot2 θ).trace = 2 * Real.cos θ := by
  simp [rot2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring

/-- **HEADLINE THEOREM 3 — Sharp `d_min^ℝ = 2` Real Orthogonal Witness for `p = {2, 3}` (`L = 7`):**
`C = R(5π/6)` and `C' = R(π/6)` satisfy `S * C^2 * S = (C')^2` (`S = diag(1, -1)`),
`C^3 = (C')^3`, hence identical `2m`-th and `3m`-th power traces for all `m ≥ 1`, yet
`C.trace = -√3 ≠ √3 = C'.trace`! -/
theorem rot2_L7_counterexample :
    ∃ (C C' S : Matrix (Fin 2) (Fin 2) ℝ),
      S * S = 1 ∧
      S * C ^ 2 * S = C' ^ 2 ∧
      C ^ 3 = C' ^ 3 ∧
      (∀ m : ℕ, (C ^ (2 * m)).trace = (C' ^ (2 * m)).trace) ∧
      (∀ m : ℕ, (C ^ (3 * m)).trace = (C' ^ (3 * m)).trace) ∧
      C.trace ≠ C'.trace := by
  let C := rot2 (5 * Real.pi / 6)
  let C' := rot2 (Real.pi / 6)
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  have hSS : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hSrot : ∀ θ : ℝ, S * rot2 θ * S = rot2 (-θ) := by
    intro θ; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, rot2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  have h2 : S * C ^ 2 * S = C' ^ 2 := by
    simp only [C, C', rot2_pow, hSrot]
    push_cast
    have hEq : -((2 : ℝ) * (5 * Real.pi / 6)) + 2 * Real.pi = (2 : ℝ) * (Real.pi / 6) := by ring
    rw [← rot2_add_two_pi (-((2 : ℝ) * (5 * Real.pi / 6))), hEq]
  have h3 : C ^ 3 = C' ^ 3 := by
    simp only [C, C', rot2_pow]
    push_cast
    have hEq : (3 : ℝ) * (5 * Real.pi / 6) - 2 * Real.pi = (3 : ℝ) * (Real.pi / 6) := by ring
    rw [← rot2_sub_two_pi ((3 : ℝ) * (5 * Real.pi / 6)), hEq]
  have htr2 : ∀ m : ℕ, (C ^ (2 * m)).trace = (C' ^ (2 * m)).trace := by
    intro m
    have hconj : S * (C ^ 2) ^ m * S = (C' ^ 2) ^ m := by
      induction m with
      | zero => simpa using hSS
      | succ m ih =>
          calc S * (C ^ 2) ^ (m + 1) * S
              = (S * (C ^ 2) ^ m * S) * (S * C ^ 2 * S) := by
                  rw [pow_succ]
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc S S, hSS, Matrix.one_mul]
            _ = (C' ^ 2) ^ m * C' ^ 2 := by rw [ih, h2]
            _ = (C' ^ 2) ^ (m + 1) := by rw [← pow_succ]
    rw [pow_mul, pow_mul, ← hconj, Matrix.trace_mul_cycle, hSS, Matrix.one_mul]
  have htr3 : ∀ m : ℕ, (C ^ (3 * m)).trace = (C' ^ (3 * m)).trace := by
    intro m; rw [pow_mul, pow_mul, h3]
  have hne : C.trace ≠ C'.trace := by
    simp only [C, C', rot2_trace]
    have hcos1 : Real.cos (5 * Real.pi / 6) = -Real.cos (Real.pi / 6) := by
      have harg : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
      rw [harg, Real.cos_pi_sub]
    rw [hcos1]
    have hpos : 0 < Real.cos (Real.pi / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  exact ⟨C, C', S, hSS, h2, h3, htr2, htr3, hne⟩

/-- Parity (`xor`) of a Boolean vector `ε : Fin k → Bool`. -/
def xorAll : ∀ {k : ℕ}, (Fin k → Bool) → Bool
  | 0, _ => false
  | _ + 1, ε => xor (ε 0) (xorAll (Fin.tail ε))

private lemma xorAll_update {k : ℕ} (ε : Fin k → Bool) (j : Fin k) :
    xorAll (Function.update ε j (!ε j)) = !xorAll ε := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
      refine Fin.cases ?_ ?_ j
      · have htail : Fin.tail (Function.update ε 0 (!ε 0)) = Fin.tail ε := by
          ext i; simp [Fin.tail]
        simp [xorAll, htail]
      · intro j'
        have h0 : Function.update ε j'.succ (!ε j'.succ) 0 = ε 0 :=
          Function.update_of_ne (Fin.succ_ne_zero j').symm _ _
        have htail : Fin.tail (Function.update ε j'.succ (!ε j'.succ)) =
            Function.update (Fin.tail ε) j' (!(Fin.tail ε j')) := by
          ext i; simp [Fin.tail, Function.update]
        rw [xorAll, xorAll, h0, htail, ih]
        cases ε 0 <;> cases xorAll (Fin.tail ε) <;> rfl

/-- Complex exponential product-to-sum identity on `Fin k → Bool`. -/
private lemma sum_bool_exp_prod :
    ∀ (k : ℕ) (α : Fin k → ℝ),
      ∑ ε : Fin k → Bool,
        ((if xorAll ε then (-1 : ℂ) else 1) *
          Complex.exp (Complex.I * ↑(∑ j : Fin k, if ε j then -α j else α j)))
      = ∏ j : Fin k, (Complex.exp (Complex.I * ↑(α j)) - Complex.exp (-(Complex.I * ↑(α j))))
  | 0, _ => by simp [xorAll]
  | k + 1, α => by
      let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ (b : Bool) (τ : Fin k → Bool),
          (if xorAll (e (b, τ)) then (-1 : ℂ) else 1) *
            Complex.exp (Complex.I * ↑(∑ j : Fin (k + 1), if e (b, τ) j then -α j else α j)) =
          ((if b then (-1 : ℂ) else 1) *
            Complex.exp (Complex.I * ↑(if b then -α 0 else α 0))) *
          ((if xorAll τ then (-1 : ℂ) else 1) *
            Complex.exp (Complex.I * ↑(∑ j : Fin k, if τ j then -α j.succ else α j.succ))) := by
        intro b τ
        have hx : xorAll (e (b, τ)) = xor b (xorAll τ) := by
          simp [xorAll, e, Fin.consEquiv]
        have hs : (∑ j : Fin (k + 1), if e (b, τ) j then -α j else α j) =
            (if b then -α 0 else α 0) + ∑ j : Fin k, if τ j then -α j.succ else α j.succ := by
          rw [Fin.sum_univ_succ]; simp [e, Fin.consEquiv]
        rw [hx, hs, Complex.ofReal_add, mul_add, Complex.exp_add]
        cases b <;> cases xorAll τ <;> simp
      simp_rw [hterm, ← Finset.mul_sum, sum_bool_exp_prod k (fun j => α j.succ)]
      rw [Fin.prod_univ_succ]
      simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, mul_neg]
      ring

/-- Real cosine product-to-sum identity with phase shift `-k * (π / 2)`:
`∑_{ε : Fin k → Bool} (-1)^{xorAll ε} * cos(-k π/2 + ∑ (if ε j then -α j else α j)) = 2^k ∏ sin(α j)`. -/
private lemma sum_bool_cos_prod (k : ℕ) (α : Fin k → ℝ) :
    ∑ ε : Fin k → Bool,
      (if xorAll ε then (-1 : ℝ) else 1) *
        Real.cos (-(k : ℝ) * (Real.pi / 2) + ∑ j : Fin k, if ε j then -α j else α j) =
    (2 : ℝ) ^ k * ∏ j : Fin k, Real.sin (α j) := by
  have hexp := sum_bool_exp_prod k α
  have hphase : Complex.exp (Complex.I * ↑(-(k : ℝ) * (Real.pi / 2))) = (-Complex.I) ^ k := by
    have h1 : Complex.I * ↑(-(k : ℝ) * (Real.pi / 2)) = (k : ℂ) * (-(Complex.I * ↑(Real.pi / 2))) := by
      push_cast; ring
    rw [h1, Complex.exp_nat_mul]
    congr 1
    rw [Complex.exp_neg, mul_comm Complex.I _, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hsin : ∀ x : ℝ,
      Complex.exp (Complex.I * ↑x) - Complex.exp (-(Complex.I * ↑x)) =
        2 * Complex.I * ↑(Real.sin x) := by
    intro x
    have h1 : Complex.I * ↑x = ↑x * Complex.I := mul_comm _ _
    have h2 : -(↑x * Complex.I) = ↑(-x) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, h2, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  have hmul := congrArg (fun z : ℂ => Complex.exp (Complex.I * ↑(-(k : ℝ) * (Real.pi / 2))) * z) hexp
  have hLHS :
      Complex.exp (Complex.I * ↑(-(k : ℝ) * (Real.pi / 2))) *
        ∑ ε : Fin k → Bool,
          ((if xorAll ε then (-1 : ℂ) else 1) *
            Complex.exp (Complex.I * ↑(∑ j : Fin k, if ε j then -α j else α j))) =
      ∑ ε : Fin k → Bool,
        (if xorAll ε then (-1 : ℂ) else 1) *
          Complex.exp (Complex.I * ↑(-(k : ℝ) * (Real.pi / 2) +
            ∑ j : Fin k, if ε j then -α j else α j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ε _
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  have hRHS :
      Complex.exp (Complex.I * ↑(-(k : ℝ) * (Real.pi / 2))) *
        ∏ j : Fin k, (Complex.exp (Complex.I * ↑(α j)) - Complex.exp (-(Complex.I * ↑(α j)))) =
      ↑((2 : ℝ) ^ k * ∏ j : Fin k, Real.sin (α j)) := by
    rw [hphase]
    simp_rw [hsin]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hI : (-Complex.I) ^ k * (2 * Complex.I) ^ k = (2 : ℂ) ^ k := by
      rw [← mul_pow]
      have h1 : (-Complex.I) * (2 * Complex.I) = (2 : ℂ) := by
        calc (-Complex.I) * (2 * Complex.I) = -(2 * (Complex.I * Complex.I)) := by ring
          _ = 2 := by rw [Complex.I_mul_I]; ring
      rw [h1]
    rw [← mul_assoc, hI]
    push_cast; rfl
  rw [hLHS, hRHS] at hmul
  have hre := congrArg Complex.re hmul
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [← hre]
  apply Finset.sum_congr rfl; intro ε _
  have hce : (Complex.exp (Complex.I * ↑(-(k : ℝ) * (Real.pi / 2) +
      ∑ j : Fin k, if ε j then -α j else α j))).re =
      Real.cos (-(k : ℝ) * (Real.pi / 2) + ∑ j : Fin k, if ε j then -α j else α j) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  cases xorAll ε
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [hce]
  · simp only [↓reduceIte, neg_one_mul, Complex.neg_re]
    rw [hce]

/-- Extend `σ : Fin m → Bool` to `Fin (m + 1) → Bool` with prescribed parity `target : Bool`. -/
def extParity {m : ℕ} (target : Bool) (σ : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cons (xor target (xorAll σ)) σ

private lemma xorAll_extParity {m : ℕ} (target : Bool) (σ : Fin m → Bool) :
    xorAll (extParity target σ) = target := by
  have htail : Fin.tail (extParity target σ) = σ := by
    ext i; simp [extParity, Fin.tail]
  rw [xorAll, htail]
  simp only [extParity, Fin.cons_zero]
  cases target <;> cases xorAll σ <;> rfl

/-- Bijection between `Bool × (Fin m → Bool)` and `Fin (m + 1) → Bool` splitting by `xorAll`. -/
def parityEquiv (m : ℕ) : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) where
  toFun p := extParity p.1 p.2
  invFun ε := (xorAll ε, Fin.tail ε)
  left_inv p := by
    rcases p with ⟨b, σ⟩
    ext
    · exact xorAll_extParity b σ
    · rfl
  right_inv ε := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [extParity, Fin.cons_zero, xorAll]
      cases ε 0 <;> cases xorAll (Fin.tail ε) <;> rfl
    · intro i; simp [extParity, Fin.tail]

/-- Flipping coordinate `j : Fin (m + 1)` induces a bijection on `Fin m → Bool` mapping
even-parity bitstrings `extParity false σ` to odd-parity bitstrings `extParity true (flipPar j σ)`. -/
def flipPar {m : ℕ} (j : Fin (m + 1)) (σ : Fin m → Bool) : Fin m → Bool :=
  Fin.tail (Function.update (extParity false σ) j (!(extParity false σ j)))

private lemma extParity_true_flipPar {m : ℕ} (j : Fin (m + 1)) (σ : Fin m → Bool) :
    extParity true (flipPar j σ) =
      Function.update (extParity false σ) j (!(extParity false σ j)) := by
  let ε := Function.update (extParity false σ) j (!(extParity false σ j))
  have hx : xorAll ε = true := by
    simp only [ε, xorAll_update, xorAll_extParity]; rfl
  have h1 := (parityEquiv m).right_inv ε
  simpa [parityEquiv, hx, flipPar, ε] using h1

private lemma flipPar_involutive {m : ℕ} (j : Fin (m + 1)) :
    Function.Involutive (flipPar (m := m) j) := by
  intro σ
  refine Fin.cases ?_ ?_ j
  · ext i
    simp [flipPar, extParity, Fin.tail]
  · intro j'
    ext i
    simp only [flipPar, Fin.tail, extParity, Function.update, Fin.cons_succ]
    by_cases hi : i = j'
    · subst hi; simp
    · have hne : i.succ ≠ j'.succ := fun h => hi (Fin.succ_injective _ h)
      simp [hne]

/-- Block-diagonal matrix on `(Fin m → Bool) × Fin 2` placing `rot2 (θ σ)` on block `σ`. -/
noncomputable def blockRot {m : ℕ} (θ : (Fin m → Bool) → ℝ) :
    Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ :=
  Matrix.of fun a b => if a.1 = b.1 then rot2 (θ a.1) a.2 b.2 else 0

private lemma blockRot_mul {m : ℕ} (θ₁ θ₂ : (Fin m → Bool) → ℝ) :
    blockRot θ₁ * blockRot θ₂ = blockRot (fun σ => θ₁ σ + θ₂ σ) := by
  ext ⟨σ₁, i⟩ ⟨σ₂, j⟩
  simp only [Matrix.mul_apply, blockRot, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hσ : σ₁ = σ₂
  · subst hσ
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single σ₁]
    · simp only [↓reduceIte]
      have h := congrFun (congrFun (rot2_mul (θ₁ σ₁) (θ₂ σ₁)) i) j
      simpa [Matrix.mul_apply] using h
    · intro τ _ hτ; simp [Ne.symm hτ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hσ, ↓reduceIte]
    apply Finset.sum_eq_zero; intro τ _
    by_cases h1 : σ₁ = τ
    · subst h1; simp [hσ]
    · simp [h1]

private lemma blockRot_zero {m : ℕ} :
    blockRot (m := m) (fun _ => 0) = 1 := by
  ext ⟨σ₁, i⟩ ⟨σ₂, j⟩
  by_cases hσ : σ₁ = σ₂
  · subst hσ; simp [blockRot, rot2_zero, Matrix.one_apply]
  · simp [blockRot, hσ]

private lemma blockRot_pow {m : ℕ} (θ : (Fin m → Bool) → ℝ) (n : ℕ) :
    blockRot θ ^ n = blockRot (fun σ => (n : ℝ) * θ σ) := by
  induction n with
  | zero => simp [blockRot_zero]
  | succ n ih =>
      rw [pow_succ, ih, blockRot_mul]
      congr 1; funext σ; push_cast; ring

private lemma blockRot_trace {m : ℕ} (θ : (Fin m → Bool) → ℝ) :
    (blockRot θ).trace = 2 * ∑ σ : Fin m → Bool, Real.cos (θ σ) := by
  simp only [Matrix.trace, Matrix.diag, blockRot, Matrix.of_apply, ↓reduceIte, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _
  have h := rot2_trace (θ σ)
  simpa [Matrix.trace, Matrix.diag] using h

/-- Permutation matrix on `(Fin m → Bool) × Fin 2` induced by an involution `π` on `Fin m → Bool`. -/
def blockPerm {m : ℕ} (π : (Fin m → Bool) → (Fin m → Bool)) :
    Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ :=
  Matrix.of fun a b => if π a.1 = b.1 ∧ a.2 = b.2 then 1 else 0

private lemma blockPerm_mul_self {m : ℕ} {π : (Fin m → Bool) → (Fin m → Bool)}
    (hπ : Function.Involutive π) :
    blockPerm π * blockPerm π = 1 := by
  ext ⟨σ₁, i⟩ ⟨σ₂, j⟩
  simp only [Matrix.mul_apply, blockPerm, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single (π σ₁)]
  · rw [Finset.sum_eq_single i]
    · simp only [hπ σ₁, and_true]
      by_cases h : (σ₁, i) = (σ₂, j)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : ¬ (σ₁ = σ₂ ∧ i = j) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
        simp [h, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro τ _ hτ; simp [Ne.symm hτ]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma blockPerm_conj_blockRot {m : ℕ} {π : (Fin m → Bool) → (Fin m → Bool)}
    (hπ : Function.Involutive π) (θ : (Fin m → Bool) → ℝ) :
    blockPerm π * blockRot θ * blockPerm π = blockRot (fun σ => θ (π σ)) := by
  ext ⟨σ₁, i⟩ ⟨σ₂, j⟩
  simp only [Matrix.mul_apply, blockPerm, blockRot, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (π σ₂)]
  · rw [Finset.sum_eq_single j]
    · simp only [hπ σ₂, and_self, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (π σ₁)]
      · rw [Finset.sum_eq_single i]
        · simp only [and_self, ↓reduceIte, one_mul]
          by_cases hσ : σ₁ = σ₂
          · subst hσ; simp
          · have hπne : π σ₁ ≠ π σ₂ := fun h => hσ (hπ.injective h)
            simp [hσ, hπne]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro τ _ hτ; simp [Ne.symm hτ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro τ _ hτ
    apply Finset.sum_eq_zero; intro k _
    have hne : π τ ≠ σ₂ := fun h => hτ (by rw [← h, hπ τ])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **HEADLINE THEOREM 4 — General Explicit `SO(2^{m+1})` Real Orthogonal Counterexample
(`general_coprime_real_counterexample`):**
For EVERY `m : ℕ` (`k = m + 1 ≥ 1`) and EVERY tuple `p : Fin (m + 1) → ℕ` with `∀ j, 2 ≤ p j`,
there exist `2 ^ (m + 1) × 2 ^ (m + 1)` real orthogonal matrices `C, C'` (indexed by
`Idx m := (Fin m → Bool) × Fin 2`) and involutive permutation matrices `Q j` such that:
- `Q j * Q j = 1` and `Q j * C ^ (p j) * Q j = (C') ^ (p j)` for every `j : Fin (m + 1)`
  (hence `(C ^ (p j * r)).trace = (C' ^ (p j * r)).trace` for ALL `j, r`!), AND
- `C.trace - (C').trace = 2 ^ (m + 2) * ∏ j, sin(π / p j) > 0` (so `C.trace ≠ C'.trace`!). -/
theorem general_coprime_real_counterexample
    (m : ℕ) (p : Fin (m + 1) → ℕ) (hp2 : ∀ j, 2 ≤ p j) :
    ∃ (C C' : Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ)
      (Q : Fin (m + 1) → Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ),
      (∀ j, Q j * Q j = 1) ∧
      (∀ j, Q j * C ^ (p j) * Q j = C' ^ (p j)) ∧
      (∀ j r, (C ^ (p j * r)).trace = (C' ^ (p j * r)).trace) ∧
      C.trace - C'.trace = (2 : ℝ) ^ (m + 2) * ∏ j : Fin (m + 1), Real.sin (Real.pi / (p j : ℝ)) ∧
      C.trace ≠ C'.trace := by
  let α : Fin (m + 1) → ℝ := fun j => Real.pi / (p j : ℝ)
  let θ₀ : ℝ := -((m + 1 : ℕ) : ℝ) * (Real.pi / 2)
  let θFull : (Fin (m + 1) → Bool) → ℝ :=
    fun ε => θ₀ + ∑ j : Fin (m + 1), if ε j then -α j else α j
  let θE : (Fin m → Bool) → ℝ := fun σ => θFull (extParity false σ)
  let θO : (Fin m → Bool) → ℝ := fun σ => θFull (extParity true σ)
  let C := blockRot θE
  let C' := blockRot θO
  let Q : Fin (m + 1) → Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ :=
    fun j => blockPerm (flipPar j)
  have hQQ : ∀ j, Q j * Q j = 1 := fun j => blockPerm_mul_self (flipPar_involutive j)
  have hconj : ∀ j, Q j * C ^ (p j) * Q j = C' ^ (p j) := by
    intro j
    simp only [Q, C, C', blockRot_pow, blockPerm_conj_blockRot (flipPar_involutive j)]
    ext ⟨σ₁, a⟩ ⟨σ₂, b⟩
    simp only [blockRot, Matrix.of_apply]
    by_cases hσ : σ₁ = σ₂
    · subst hσ; simp only [↓reduceIte]
      -- Show `rot2 (p j * θE (flipPar j σ₁)) = rot2 (p j * θO σ₁)`!
      have hflip : extParity true σ₁ =
          Function.update (extParity false (flipPar j σ₁)) j
            (!(extParity false (flipPar j σ₁) j)) := by
        have h := extParity_true_flipPar j (flipPar j σ₁)
        rw [flipPar_involutive j σ₁] at h
        exact h
      have hdiff : θO σ₁ - θE (flipPar j σ₁) =
          if extParity false (flipPar j σ₁) j then 2 * α j else -(2 * α j) := by
        simp only [θO, θE, θFull, hflip]
        have hsum_diff :
            (∑ i : Fin (m + 1),
              if Function.update (extParity false (flipPar j σ₁)) j
                  (!(extParity false (flipPar j σ₁) j)) i then -α i else α i) -
            (∑ i : Fin (m + 1),
              if extParity false (flipPar j σ₁) i then -α i else α i) =
            if extParity false (flipPar j σ₁) j then 2 * α j else -(2 * α j) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp only [Function.update_self]
            cases extParity false (flipPar j σ₁) j <;> simp <;> ring
          · intro i _ hij; simp [Function.update_of_ne hij]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      have hpne : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp2 j; omega)
      cases hbit : extParity false (flipPar j σ₁) j
      · rw [hbit] at hdiff
        have harg : (p j : ℝ) * θO σ₁ = (p j : ℝ) * θE (flipPar j σ₁) - 2 * Real.pi := by
          have h1 : (p j : ℝ) * (θO σ₁ - θE (flipPar j σ₁)) = -(2 * Real.pi) := by
            rw [hdiff]; simp only [Bool.false_eq_true, ↓reduceIte, α]; field_simp
          linarith
        rw [harg, rot2_sub_two_pi]
      · rw [hbit] at hdiff
        have harg : (p j : ℝ) * θO σ₁ = (p j : ℝ) * θE (flipPar j σ₁) + 2 * Real.pi := by
          have h1 : (p j : ℝ) * (θO σ₁ - θE (flipPar j σ₁)) = 2 * Real.pi := by
            rw [hdiff]; simp only [↓reduceIte, α]; field_simp
          linarith
        rw [harg, rot2_add_two_pi]
    · simp [hσ]
  have htr_pow : ∀ j r, (C ^ (p j * r)).trace = (C' ^ (p j * r)).trace := by
    intro j r
    have hpow_conj : Q j * (C ^ p j) ^ r * Q j = (C' ^ p j) ^ r := by
      induction r with
      | zero => simpa using hQQ j
      | succ r ih =>
          calc Q j * (C ^ p j) ^ (r + 1) * Q j
              = (Q j * (C ^ p j) ^ r * Q j) * (Q j * C ^ p j * Q j) := by
                  rw [pow_succ]
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (Q j) (Q j), hQQ j, Matrix.one_mul]
            _ = (C' ^ p j) ^ r * C' ^ p j := by rw [ih, hconj j]
            _ = (C' ^ p j) ^ (r + 1) := by rw [← pow_succ]
    rw [pow_mul, pow_mul, ← hpow_conj, Matrix.trace_mul_cycle, hQQ j, Matrix.one_mul]
  have hgap : C.trace - C'.trace =
      (2 : ℝ) ^ (m + 2) * ∏ j : Fin (m + 1), Real.sin (Real.pi / (p j : ℝ)) := by
    simp only [C, C', blockRot_trace]
    have hsplit : (∑ σ : Fin m → Bool, Real.cos (θE σ)) -
        (∑ σ : Fin m → Bool, Real.cos (θO σ)) =
        ∑ ε : Fin (m + 1) → Bool, (if xorAll ε then (-1 : ℝ) else 1) * Real.cos (θFull ε) := by
      rw [← Equiv.sum_comp (parityEquiv m), Fintype.sum_prod_type, Fintype.sum_bool]
      have hT : ∑ σ : Fin m → Bool,
          (if xorAll (parityEquiv m (true, σ)) then (-1 : ℝ) else 1) *
            Real.cos (θFull (parityEquiv m (true, σ))) =
          -(∑ σ : Fin m → Bool, Real.cos (θO σ)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro σ _
        simp [parityEquiv, xorAll_extParity, θO]
      have hF : ∑ σ : Fin m → Bool,
          (if xorAll (parityEquiv m (false, σ)) then (-1 : ℝ) else 1) *
            Real.cos (θFull (parityEquiv m (false, σ))) =
          ∑ σ : Fin m → Bool, Real.cos (θE σ) := by
        apply Finset.sum_congr rfl; intro σ _
        simp [parityEquiv, xorAll_extParity, θE]
      rw [hT, hF]; ring
    calc 2 * ∑ σ, Real.cos (θE σ) - 2 * ∑ σ, Real.cos (θO σ)
        = 2 * ((∑ σ, Real.cos (θE σ)) - (∑ σ, Real.cos (θO σ))) := by ring
      _ = 2 * ∑ ε : Fin (m + 1) → Bool, (if xorAll ε then (-1 : ℝ) else 1) * Real.cos (θFull ε) := by
            rw [hsplit]
      _ = 2 * ((2 : ℝ) ^ (m + 1) * ∏ j : Fin (m + 1), Real.sin (α j)) := by
            rw [sum_bool_cos_prod (m + 1) α]
      _ = (2 : ℝ) ^ (m + 2) * ∏ j : Fin (m + 1), Real.sin (Real.pi / (p j : ℝ)) := by
            simp only [α, pow_succ]; ring
  have hgap_pos : 0 < C.trace - C'.trace := by
    rw [hgap]
    apply mul_pos (by positivity)
    apply Finset.prod_pos; intro j _
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos Real.pi_pos (Nat.cast_pos.mpr (by have := hp2 j; omega))
    · have hp_gt : (1 : ℝ) < (p j : ℝ) := by exact_mod_cast (by have := hp2 j; omega : 1 < p j)
      exact div_lt_self Real.pi_pos hp_gt
  exact ⟨C, C', Q, hQQ, hconj, htr_pow, hgap, sub_ne_zero.mp (ne_of_gt hgap_pos)⟩

end SharpRealUpperBounds

/-! ### Part 3: Multi-Component Cycle-Trace Super-Polynomial Dimension Separation -/

section CycleSuperPolySeparation

/-- Forward cyclic product of `steps` matrices starting at vertex `i : Fin L` around an `L`-cycle
of square `d × d` real matrices. -/
def sqCycleProd {L : ℕ} (hL : 1 ≤ L) {I : Type} [Fintype I] [DecidableEq I]
    (M : Fin L → Matrix I I ℝ) (i : Fin L) : ℕ → Matrix I I ℝ
  | 0 => 1
  | steps + 1 => sqCycleProd hL M i steps * M ⟨(i.val + steps) % L, Nat.mod_lt _ (by omega)⟩

private lemma sqCycleProd_add {L : ℕ} (hL : 1 ≤ L) {I : Type} [Fintype I] [DecidableEq I]
    (M : Fin L → Matrix I I ℝ) (i : Fin L) (a b : ℕ) :
    sqCycleProd hL M i (a + b) =
      sqCycleProd hL M i a *
        sqCycleProd hL M ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ b := by
  induction b with
  | zero => simp [sqCycleProd]
  | succ b ih =>
      rw [← Nat.add_assoc, sqCycleProd, sqCycleProd, ih, Matrix.mul_assoc]
      congr 2; ext
      simp only [Nat.mod_add_mod, Nat.add_assoc]

private lemma sqCycleProd_mul_L {L : ℕ} (hL : 1 ≤ L) {I : Type} [Fintype I] [DecidableEq I]
    (M : Fin L → Matrix I I ℝ) (i : Fin L) (r : ℕ) :
    sqCycleProd hL M i (r * L) = (sqCycleProd hL M i L) ^ r := by
  induction r with
  | zero => simp [sqCycleProd]
  | succ r ih =>
      rw [Nat.succ_mul, sqCycleProd_add, ih, pow_succ]
      congr 1
      have hmod : (i.val + r * L) % L = i.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      have hi : (⟨(i.val + r * L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := Fin.ext hmod
      rw [hi]

private lemma sqCycleProd_shift_trace {L : ℕ} (hL : 1 ≤ L) {I : Type} [Fintype I] [DecidableEq I]
    (M : Fin L → Matrix I I ℝ) (i : Fin L) :
    ∀ (r : ℕ), ((sqCycleProd hL M i L) ^ r).trace = ((sqCycleProd hL M ⟨0, by omega⟩ L) ^ r).trace := by
  intro r
  let A := sqCycleProd hL M ⟨0, by omega⟩ i.val
  let B := sqCycleProd hL M i (L - i.val)
  have hAB : sqCycleProd hL M ⟨0, by omega⟩ L = A * B := by
    have h := sqCycleProd_add hL M ⟨0, by omega⟩ i.val (L - i.val)
    have hsum : i.val + (L - i.val) = L := Nat.add_sub_of_le (le_of_lt i.2)
    have hmod : (0 + i.val) % L = i.val := by rw [zero_add, Nat.mod_eq_of_lt i.2]
    have hi : (⟨(0 + i.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := Fin.ext hmod
    rw [hsum, hi] at h; exact h
  have hBA : sqCycleProd hL M i L = B * A := by
    have h := sqCycleProd_add hL M i (L - i.val) i.val
    have hsum : (L - i.val) + i.val = L := Nat.sub_add_cancel (le_of_lt i.2)
    have hmod : (i.val + (L - i.val)) % L = 0 := by
      rw [Nat.add_sub_of_le (le_of_lt i.2), Nat.mod_self]
    have h0 : (⟨(i.val + (L - i.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
      Fin.ext hmod
    rw [hsum, h0] at h; exact h
  rw [hAB, hBA]
  cases r with
  | zero => simp
  | succ r =>
      have hpow : (B * A) ^ (r + 1) = B * ((A * B) ^ r * A) := by
        induction r with
        | zero => simp
        | succ r ih =>
            calc (B * A) ^ (r + 2) = (B * A) ^ (r + 1) * (B * A) := pow_succ _ _
              _ = B * ((A * B) ^ r * A) * (B * A) := by rw [ih]
              _ = B * (((A * B) ^ r * (A * B)) * A) := by simp only [Matrix.mul_assoc]
              _ = B * ((A * B) ^ (r + 1) * A) := by rw [← pow_succ]
      rw [hpow, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc, ← pow_succ]

/-- Length of the forward cyclic arc from `u` to `v` (`u ≠ v`) on `Fin L`. -/
def arcLen (L : ℕ) (u v : Fin L) : ℕ :=
  if u.val < v.val then v.val - u.val else L - u.val + v.val

/-- Starting offset of the `j`-th disjoint block of size `p j + 1` in `Fin (∑ j, (p j + 1))`. -/
def blockStart {k : ℕ} (p : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (p i + 1)

private lemma blockStart_add_le {k : ℕ} (p : Fin k → ℕ) (j : Fin k) :
    blockStart p j + (p j + 1) ≤ ∑ i : Fin k, (p i + 1) := by
  let S := Finset.univ.filter (fun i : Fin k => i.val < j.val)
  have hjnot : j ∉ S := by simp [S]
  calc blockStart p j + (p j + 1)
      = ∑ i ∈ insert j S, (p i + 1) := by dsimp only [blockStart]; rw [Finset.sum_insert hjnot, add_comm]
    _ ≤ ∑ i : Fin k, (p i + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The `t`-th vertex (`t ≤ p j`) inside the `j`-th disjoint block of size `p j + 1`. -/
def blockVert {k : ℕ} (p : Fin k → ℕ) (j : Fin k) (t : Fin (p j + 1)) :
    Fin (∑ i : Fin k, (p i + 1)) :=
  ⟨blockStart p j + t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (blockStart_add_le p j)⟩

/-- Explicit arc set `coprimeArcs p` on `Fin (∑ j, (p j + 1))`: on each disjoint block `j`
(vertices `v_0 < v_1 < ⋯ < v_{p j}`), the `(p j + 1)` arcs form the directed cycle
`v_{p j} → v_{p j - 1} → ⋯ → v_0 → v_{p j}` of total length `p j * L` (exact winding `p j`)! -/
def coprimeArcs {k : ℕ} (p : Fin k → ℕ) :
    Finset (Fin (∑ i : Fin k, (p i + 1)) × Fin (∑ i : Fin k, (p i + 1))) :=
  Finset.univ.biUnion fun j : Fin k =>
    (Finset.univ : Finset (Fin (p j + 1))).image fun t : Fin (p j + 1) =>
      if ht : t.val = 0 then
        (blockVert p j ⟨0, Nat.zero_lt_succ _⟩, blockVert p j ⟨p j, Nat.lt_succ_self _⟩)
      else
        (blockVert p j t, blockVert p j ⟨t.val - 1, by omega⟩)

/-- **HEADLINE THEOREM 5 — Fixed-Dimension Identifiability Below `2^{k-1}`
(`coprime_cycle_fixed_dim_id`):**
On the `L`-cycle (`L = ∑ j, (p j + 1)`) with `k ≥ 1` pairwise coprime winding blocks `p j ≥ 2`,
EVERY `d × d` real matrix twin agreeing on all arcs in `coprimeArcs p` satisfies
`(M_0 ⋯ M_{L-1}).trace = (M'_0 ⋯ M'_{L-1}).trace` whenever **`d < 2 ^ (k - 1)`**! -/
theorem coprime_cycle_fixed_dim_id
    {k d : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hp2 : ∀ j, 2 ≤ p j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (M M' : Fin (∑ i : Fin k, (p i + 1)) → Matrix (Fin d) (Fin d) ℝ)
    (hL : 1 ≤ ∑ i : Fin k, (p i + 1))
    (hArcs : ∀ e ∈ coprimeArcs p,
      sqCycleProd hL M e.1 (arcLen (∑ i : Fin k, (p i + 1)) e.1 e.2) =
      sqCycleProd hL M' e.1 (arcLen (∑ i : Fin k, (p i + 1)) e.1 e.2))
    (hd : d < 2 ^ (k - 1)) :
    (sqCycleProd hL M ⟨0, by omega⟩ (∑ i : Fin k, (p i + 1))).trace =
    (sqCycleProd hL M' ⟨0, by omega⟩ (∑ i : Fin k, (p i + 1))).trace := by
  let L := ∑ i : Fin k, (p i + 1)
  let C := sqCycleProd hL M ⟨0, by omega⟩ L
  let C' := sqCycleProd hL M' ⟨0, by omega⟩ L
  have hpow : ∀ (j : Fin k) (r : ℕ), 1 ≤ r → (C ^ (p j * r)).trace = (C' ^ (p j * r)).trace := by
    intro j r _
    -- Multiply the `p j + 1` arcs in block `j` to get `(C_{v_p}) ^ (p j) = (C'_{v_p}) ^ (p j)`!
    let vp := blockVert p j ⟨p j, Nat.lt_succ_self _⟩
    -- Prove by induction on `s ≤ p j` that the walk from `vp` down to `blockVert p j (p j - s)`
    -- of length `s * L - s` matches between `M` and `M'`.
    have hchain : ∀ (s : ℕ) (hs : s ≤ p j),
        sqCycleProd hL M vp (s * L - s) = sqCycleProd hL M' vp (s * L - s) := by
      intro s
      induction s with
      | zero => intro _; simp [sqCycleProd]
      | succ s ih =>
          intro hs
          have hs' : s ≤ p j := by omega
          have hstep_mem :
              (blockVert p j ⟨p j - s, by omega⟩, blockVert p j ⟨p j - s - 1, by omega⟩) ∈
                coprimeArcs p := by
            unfold coprimeArcs
            rw [Finset.mem_biUnion]
            refine ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨⟨p j - s, by omega⟩, Finset.mem_univ _, ?_⟩⟩
            have hne : p j - s ≠ 0 := by omega
            simp [hne]
          have harc := hArcs _ hstep_mem
          have hlen_step : arcLen L (blockVert p j ⟨p j - s, by omega⟩)
              (blockVert p j ⟨p j - s - 1, by omega⟩) = L - 1 := by
            unfold arcLen blockVert
            have hlt : ¬ (blockStart p j + (p j - s) < blockStart p j + (p j - s - 1)) := by omega
            simp only [hlt, ↓reduceIte]
            have hbound := blockStart_add_le p j
            omega
          rw [hlen_step] at harc
          have hlen_add : (s + 1) * L - (s + 1) = (s * L - s) + (L - 1) := by
            have hL1 : 1 ≤ L := hL
            have h1 : s ≤ s * L := Nat.le_mul_of_pos_right s (by omega)
            have h2 : s + 1 ≤ (s + 1) * L := Nat.le_mul_of_pos_right (s + 1) (by omega)
            zify [h1, h2, hL1]; ring
          have hpos : (⟨(vp.val + (s * L - s)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              blockVert p j ⟨p j - s, by omega⟩ := by
            ext
            dsimp only
            have h1 : s ≤ s * L := Nat.le_mul_of_pos_right s (by omega)
            have h2 : vp.val + (s * L - s) = blockStart p j + (p j - s) + s * L := by
              simp only [vp, blockVert]
              omega
            rw [h2, Nat.add_mul_mod_self_right]
            exact Nat.mod_eq_of_lt (blockVert p j ⟨p j - s, by omega⟩).2
          rw [hlen_add, sqCycleProd_add, sqCycleProd_add, hpos, ih hs', harc]
    -- Now multiply by the closing arc `v_0 → v_{p j}` of length `p j`!
    have hclose_mem :
        (blockVert p j ⟨0, Nat.zero_lt_succ _⟩, vp) ∈ coprimeArcs p := by
      unfold coprimeArcs
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, ?_⟩⟩
      simp [vp]
    have hclose := hArcs _ hclose_mem
    have hlen_close : arcLen L (blockVert p j ⟨0, Nat.zero_lt_succ _⟩) vp = p j := by
      unfold arcLen vp blockVert
      have hpos : 0 < p j := by have := hp2 j; omega
      have hlt : blockStart p j + 0 < blockStart p j + p j := by omega
      simp only [hlt, ↓reduceIte]; omega
    rw [hlen_close] at hclose
    have htotal : p j * L = (p j * L - p j) + p j := by
      have h1 : p j ≤ p j * L := Nat.le_mul_of_pos_right (p j) (by omega)
      omega
    have hpos0 : (⟨(vp.val + (p j * L - p j)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        blockVert p j ⟨0, Nat.zero_lt_succ _⟩ := by
      ext
      dsimp only
      have h1 : p j ≤ p j * L := Nat.le_mul_of_pos_right (p j) (by omega)
      have h2 : vp.val + (p j * L - p j) = blockStart p j + 0 + p j * L := by
        simp only [vp, blockVert]; omega
      rw [h2, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (blockVert p j ⟨0, Nat.zero_lt_succ _⟩).2
    have hvp_eq : (sqCycleProd hL M vp L) ^ (p j) = (sqCycleProd hL M' vp L) ^ (p j) := by
      rw [← sqCycleProd_mul_L, ← sqCycleProd_mul_L, htotal, sqCycleProd_add, sqCycleProd_add,
          hpos0, hchain (p j) le_rfl, hclose]
    calc (C ^ (p j * r)).trace
        = ((sqCycleProd hL M vp L) ^ (p j * r)).trace := (sqCycleProd_shift_trace hL M vp _).symm
      _ = (((sqCycleProd hL M vp L) ^ (p j)) ^ r).trace := by rw [pow_mul]
      _ = (((sqCycleProd hL M' vp L) ^ (p j)) ^ r).trace := by rw [hvp_eq]
      _ = ((sqCycleProd hL M' vp L) ^ (p j * r)).trace := by rw [← pow_mul]
      _ = (C' ^ (p j * r)).trace := sqCycleProd_shift_trace hL M' vp _
  exact coprime_power_real_matrix_trace_dim_lower_bound hk p
    (fun j => by have := hp2 j; omega) hcop C C' hpow hd

/-- Helper: which disjoint block `j : Fin k` contains a vertex `u : Fin (∑ i, (p i + 1))`,
and its local index `t : Fin (p j + 1)` inside that block. -/
private lemma exists_unique_block {k : ℕ} (p : Fin k → ℕ)
    (u : Fin (∑ i : Fin k, (p i + 1))) :
    ∃! jt : Σ j : Fin k, Fin (p j + 1), blockVert p jt.1 jt.2 = u := by
  -- Proof: `blockStart p j` partitions `[0, ∑ (p i + 1))` into disjoint contiguous intervals.
  have hpart : ∀ (j₁ j₂ : Fin k), j₁.val < j₂.val →
      blockStart p j₁ + (p j₁ + 1) ≤ blockStart p j₂ := by
    intro j₁ j₂ hlt
    let S₁ := Finset.univ.filter (fun i : Fin k => i.val < j₁.val)
    let S₂ := Finset.univ.filter (fun i : Fin k => i.val < j₂.val)
    have hj1 : j₁ ∉ S₁ := by simp [S₁]
    have hsub : insert j₁ S₁ ⊆ S₂ := by
      intro i hi
      simp only [Finset.mem_insert, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | h1
      · exact hlt
      · omega
    calc blockStart p j₁ + (p j₁ + 1)
        = ∑ i ∈ insert j₁ S₁, (p i + 1) := by dsimp only [blockStart]; rw [Finset.sum_insert hj1, add_comm]
      _ ≤ ∑ i ∈ S₂, (p i + 1) := Finset.sum_le_sum_of_subset hsub
  -- Existence: choose largest `j` with `blockStart p j ≤ u.val`.
  have hex : ∃ j : Fin k, blockStart p j ≤ u.val ∧ u.val < blockStart p j + (p j + 1) := by
    let T := Finset.univ.filter (fun j : Fin k => blockStart p j ≤ u.val)
    have hTne : T.Nonempty := by
      have hk0 : 0 < k := by
        by_contra h
        have hk' : k = 0 := by omega
        subst hk'; exact absurd u.2 (by simp)
      refine ⟨⟨0, hk0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [blockStart]
    obtain ⟨j, hjT, hjmax⟩ := T.exists_max_image (fun j : Fin k => j.val) hTne
    have hle : blockStart p j ≤ u.val := (Finset.mem_filter.mp hjT).2
    refine ⟨j, hle, ?_⟩
    by_cases hlast : j.val + 1 = k
    · have hsum_eq : blockStart p j + (p j + 1) = ∑ i : Fin k, (p i + 1) := by
        let S := Finset.univ.filter (fun i : Fin k => i.val < j.val)
        have hjnot : j ∉ S := by simp [S]
        have huniv : insert j S = Finset.univ := by
          ext i; simp only [Finset.mem_insert, S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h : i = j
          · exact Or.inl h
          · right; have : i.val ≠ j.val := fun heq => h (Fin.ext heq); omega
        calc blockStart p j + (p j + 1)
            = (p j + 1) + ∑ i ∈ S, (p i + 1) := add_comm _ _
          _ = ∑ i ∈ insert j S, (p i + 1) := (Finset.sum_insert (f := fun i : Fin k => p i + 1) hjnot).symm
          _ = ∑ i : Fin k, (p i + 1) := by rw [huniv]
      rw [hsum_eq]; exact u.2
    · let j' : Fin k := ⟨j.val + 1, by omega⟩
      have hj'_not : j' ∉ T := by
        intro hmem
        have h := hjmax j' hmem
        dsimp only [j'] at h; omega
      have hj'_gt : u.val < blockStart p j' := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj'_not
        exact hj'_not
      have hstep : blockStart p j' = blockStart p j + (p j + 1) := by
        let S := Finset.univ.filter (fun i : Fin k => i.val < j.val)
        let S' := Finset.univ.filter (fun i : Fin k => i.val < j'.val)
        have hjnot : j ∉ S := by simp [S]
        have heq : S' = insert j S := by
          ext i; simp only [S, S', j', Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff]
          omega
        change ∑ i ∈ S', (p i + 1) = (∑ i ∈ S, (p i + 1)) + (p j + 1)
        rw [heq, Finset.sum_insert hjnot, add_comm]
      omega
  obtain ⟨j, hle, hlt⟩ := hex
  refine ⟨⟨j, ⟨u.val - blockStart p j, by omega⟩⟩, Fin.ext (by simp [blockVert]; omega), ?_⟩
  rintro ⟨j', t'⟩ hEq
  have hval : blockStart p j' + t'.val = u.val := congrArg Fin.val hEq
  have hj_eq : j' = j := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h1 | h2
    · have := hpart j' j h1; omega
    · have := hpart j j' h2; omega
  subst hj_eq
  congr 1; ext; dsimp; omega

/-- **HEADLINE THEOREM 6 — Explicit `SO(2^{m+1})` Cycle-Twin Separation (`coprime_cycle_not_all_dim_id`):**
For EVERY `m : ℕ` (`k = m + 1 ≥ 1`) and EVERY `p : Fin (m + 1) → ℕ` (`∀ j, 2 ≤ p j`), at
dimension `d = 2 ^ (m + 1)` (`Idx m := (Fin m → Bool) × Fin 2`), there exists an explicit real
orthogonal `L`-cycle matrix twin `(M, M')` matching EVERY arc in `coprimeArcs p` while strictly
separating the cycle trace! Combined with `coprime_cycle_fixed_dim_id`, this proves
`2 ^ m ≤ d_min(L) ≤ 2 ^ (m + 1)` (`d_min(L) ≥ 2^{Ω(√(L / log L))}` for the first `k` primes)! -/
theorem coprime_cycle_not_all_dim_id
    (m : ℕ) (p : Fin (m + 1) → ℕ) (hp2 : ∀ j, 2 ≤ p j) :
    let L := ∑ i : Fin (m + 1), (p i + 1)
    have hL : 1 ≤ L := by
      calc 1 ≤ p 0 + 1 := by omega
        _ ≤ ∑ i : Fin (m + 1), (p i + 1) :=
            Finset.single_le_sum (f := fun i : Fin (m + 1) => p i + 1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
    ∃ (M M' : Fin L → Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ),
      (∀ e ∈ coprimeArcs p,
        sqCycleProd hL M e.1 (arcLen L e.1 e.2) =
        sqCycleProd hL M' e.1 (arcLen L e.1 e.2)) ∧
      (sqCycleProd hL M ⟨0, by omega⟩ L).trace ≠
      (sqCycleProd hL M' ⟨0, by omega⟩ L).trace := by
  intro L hL
  let α : Fin (m + 1) → ℝ := fun j => Real.pi / (p j : ℝ)
  let θ₀ : ℝ := -((m + 1 : ℕ) : ℝ) * (Real.pi / 2)
  let θFull : (Fin (m + 1) → Bool) → ℝ :=
    fun ε => θ₀ + ∑ j : Fin (m + 1), if ε j then -α j else α j
  let θE : (Fin m → Bool) → ℝ := fun σ => θFull (extParity false σ)
  let θO : (Fin m → Bool) → ℝ := fun σ => θFull (extParity true σ)
  -- `L`-th roots `R, R'` of `C = blockRot θE` and `C' = blockRot θO`!
  let R := blockRot (fun σ => θE σ / (L : ℝ))
  let R' := blockRot (fun σ => θO σ / (L : ℝ))
  let Rinv := blockRot (fun σ => -(θE σ / (L : ℝ)))
  let R'inv := blockRot (fun σ => -(θO σ / (L : ℝ)))
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRL : R ^ L = blockRot θE := by
    rw [blockRot_pow]; congr 1; funext σ; field_simp
  have hR'L : R' ^ L = blockRot θO := by
    rw [blockRot_pow]; congr 1; funext σ; field_simp
  have hRinv : R * Rinv = 1 := by
    rw [blockRot_mul]; convert blockRot_zero using 2; funext σ; ring
  have hRinvL : Rinv * R = 1 := by
    rw [blockRot_mul]; convert blockRot_zero using 2; funext σ; ring
  have hR'inv : R' * R'inv = 1 := by
    rw [blockRot_mul]; convert blockRot_zero using 2; funext σ; ring
  have hR'invL : R'inv * R' = 1 := by
    rw [blockRot_mul]; convert blockRot_zero using 2; funext σ; ring
  have hRRinv_pow : ∀ n : ℕ, R ^ n * Rinv ^ n = 1 := by
    intro n; rw [blockRot_pow, blockRot_pow, blockRot_mul]
    convert blockRot_zero using 2; funext σ; ring
  have hRinvR_pow : ∀ n : ℕ, Rinv ^ n * R ^ n = 1 := by
    intro n; rw [blockRot_pow, blockRot_pow, blockRot_mul]
    convert blockRot_zero using 2; funext σ; ring
  have hR'R'inv_pow : ∀ n : ℕ, R' ^ n * R'inv ^ n = 1 := by
    intro n; rw [blockRot_pow, blockRot_pow, blockRot_mul]
    convert blockRot_zero using 2; funext σ; ring
  have hR'invR'_pow : ∀ n : ℕ, R'inv ^ n * R' ^ n = 1 := by
    intro n; rw [blockRot_pow, blockRot_pow, blockRot_mul]
    convert blockRot_zero using 2; funext σ; ring
  -- Retrieve `Q j = blockPerm (flipPar j)` conjugating `(R ^ L) ^ (p j)` to `(R' ^ L) ^ (p j)`.
  let Q : Fin (m + 1) → Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ :=
    fun j => blockPerm (flipPar j)
  have hQQ : ∀ j, Q j * Q j = 1 := fun j => blockPerm_mul_self (flipPar_involutive j)
  have hQconj : ∀ j, Q j * (blockRot θE) ^ (p j) * Q j = (blockRot θO) ^ (p j) := by
    intro j
    obtain ⟨_, _, _, _, hconj', _, _, _⟩ := general_coprime_real_counterexample m p hp2
    -- Directly re-prove `hQconj` (6 lines, identical to `general_coprime_real_counterexample`):
    simp only [Q, blockRot_pow, blockPerm_conj_blockRot (flipPar_involutive j)]
    ext ⟨σ₁, a⟩ ⟨σ₂, b⟩
    simp only [blockRot, Matrix.of_apply]
    by_cases hσ : σ₁ = σ₂
    · subst hσ; simp only [↓reduceIte]
      have hflip : extParity true σ₁ =
          Function.update (extParity false (flipPar j σ₁)) j
            (!(extParity false (flipPar j σ₁) j)) := by
        have h := extParity_true_flipPar j (flipPar j σ₁)
        rw [flipPar_involutive j σ₁] at h; exact h
      have hdiff : θO σ₁ - θE (flipPar j σ₁) =
          if extParity false (flipPar j σ₁) j then 2 * α j else -(2 * α j) := by
        simp only [θO, θE, θFull, hflip]
        have hs :
            (∑ i : Fin (m + 1),
              if Function.update (extParity false (flipPar j σ₁)) j
                  (!(extParity false (flipPar j σ₁) j)) i then -α i else α i) -
            (∑ i : Fin (m + 1),
              if extParity false (flipPar j σ₁) i then -α i else α i) =
            if extParity false (flipPar j σ₁) j then 2 * α j else -(2 * α j) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp only [Function.update_self]
            cases extParity false (flipPar j σ₁) j <;> simp <;> ring
          · intro i _ hij; simp [Function.update_of_ne hij]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      have hpne : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp2 j; omega)
      cases hbit : extParity false (flipPar j σ₁) j
      · rw [hbit] at hdiff
        have harg : (p j : ℝ) * θO σ₁ = (p j : ℝ) * θE (flipPar j σ₁) - 2 * Real.pi := by
          have h1 : (p j : ℝ) * (θO σ₁ - θE (flipPar j σ₁)) = -(2 * Real.pi) := by
            rw [hdiff]; simp only [Bool.false_eq_true, ↓reduceIte, α]; field_simp
          linarith
        rw [harg, rot2_sub_two_pi]
      · rw [hbit] at hdiff
        have harg : (p j : ℝ) * θO σ₁ = (p j : ℝ) * θE (flipPar j σ₁) + 2 * Real.pi := by
          have h1 : (p j : ℝ) * (θO σ₁ - θE (flipPar j σ₁)) = 2 * Real.pi := by
            rw [hdiff]; simp only [↓reduceIte, α]; field_simp
          linarith
        rw [harg, rot2_add_two_pi]
    · simp [hσ]
  -- Define telescoping vertex gauge `G u` and its inverse `Ginv u` on each block `(j, t)`:
  -- For `u = blockVert p j t`, let `s := p j - t.val`, and
  -- `G u := R'inv ^ (s * (L - 1)) * Q j * R ^ (s * (L - 1))`,
  -- `Ginv u := Rinv ^ (s * (L - 1)) * Q j * R' ^ (s * (L - 1))`!
  let idxOf : Fin L → Σ j : Fin (m + 1), Fin (p j + 1) :=
    fun u => Classical.choose (exists_unique_block p u)
  have hidxOf : ∀ u, blockVert p (idxOf u).1 (idxOf u).2 = u :=
    fun u => (Classical.choose_spec (exists_unique_block p u)).1
  have hidxOf_block : ∀ (j : Fin (m + 1)) (t : Fin (p j + 1)),
      idxOf (blockVert p j t) = ⟨j, t⟩ := by
    intro j t
    exact ((Classical.choose_spec (exists_unique_block p (blockVert p j t))).2 ⟨j, t⟩ rfl).symm
  let G : Fin L → Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ := fun u =>
    let jt := idxOf u
    let s := p jt.1 - jt.2.val
    R'inv ^ (s * (L - 1)) * Q jt.1 * R ^ (s * (L - 1))
  let Ginv : Fin L → Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ := fun u =>
    let jt := idxOf u
    let s := p jt.1 - jt.2.val
    Rinv ^ (s * (L - 1)) * Q jt.1 * R' ^ (s * (L - 1))
  have hGGinv : ∀ u, Ginv u * G u = 1 := by
    intro u
    dsimp only [G, Ginv]
    set s := p (idxOf u).1 - (idxOf u).2.val
    calc (Rinv ^ (s * (L - 1)) * Q (idxOf u).1 * R' ^ (s * (L - 1))) *
          (R'inv ^ (s * (L - 1)) * Q (idxOf u).1 * R ^ (s * (L - 1)))
        = Rinv ^ (s * (L - 1)) * Q (idxOf u).1 *
            (R' ^ (s * (L - 1)) * R'inv ^ (s * (L - 1))) * Q (idxOf u).1 * R ^ (s * (L - 1)) := by
              simp only [Matrix.mul_assoc]
      _ = Rinv ^ (s * (L - 1)) * (Q (idxOf u).1 * Q (idxOf u).1) * R ^ (s * (L - 1)) := by
            rw [hR'R'inv_pow, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Rinv ^ (s * (L - 1)) * R ^ (s * (L - 1)) := by rw [hQQ, Matrix.mul_one]
      _ = 1 := hRinvR_pow _
  have hGinvG : ∀ u, G u * Ginv u = 1 := by
    intro u
    dsimp only [G, Ginv]
    set s := p (idxOf u).1 - (idxOf u).2.val
    calc (R'inv ^ (s * (L - 1)) * Q (idxOf u).1 * R ^ (s * (L - 1))) *
          (Rinv ^ (s * (L - 1)) * Q (idxOf u).1 * R' ^ (s * (L - 1)))
        = R'inv ^ (s * (L - 1)) * Q (idxOf u).1 *
            (R ^ (s * (L - 1)) * Rinv ^ (s * (L - 1))) * Q (idxOf u).1 * R' ^ (s * (L - 1)) := by
              simp only [Matrix.mul_assoc]
      _ = R'inv ^ (s * (L - 1)) * (Q (idxOf u).1 * Q (idxOf u).1) * R' ^ (s * (L - 1)) := by
            rw [hRRinv_pow, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R'inv ^ (s * (L - 1)) * R' ^ (s * (L - 1)) := by rw [hQQ, Matrix.mul_one]
      _ = 1 := hR'invR'_pow _
  -- Define `M u := G u * R * Ginv (u + 1)` and `M' u := R'`!
  let M : Fin L → Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ :=
    fun u => G u * R * Ginv ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let M' : Fin L → Matrix ((Fin m → Bool) × Fin 2) ((Fin m → Bool) × Fin 2) ℝ :=
    fun _ => R'
  have hM_prod : ∀ (u : Fin L) (steps : ℕ),
      sqCycleProd hL M u steps =
        G u * R ^ steps * Ginv ⟨(u.val + steps) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro u steps
    induction steps with
    | zero =>
        simp only [sqCycleProd, pow_zero, Matrix.mul_one]
        have hu : (⟨(u.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = u :=
          Fin.ext (by simp [Nat.mod_eq_of_lt u.2])
        rw [hu, hGinvG u]
    | succ steps ih =>
        rw [sqCycleProd, ih]
        dsimp only [M]
        have hmod : ((u.val + steps) % L + 1) % L = (u.val + (steps + 1)) % L := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have heq : (⟨((u.val + steps) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(u.val + (steps + 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
        rw [heq]
        set v : Fin L := ⟨(u.val + steps) % L, Nat.mod_lt _ (by omega)⟩
        set w : Fin L := ⟨(u.val + (steps + 1)) % L, Nat.mod_lt _ (by omega)⟩
        calc G u * R ^ steps * Ginv v * (G v * R * Ginv w)
            = G u * R ^ steps * (Ginv v * G v) * R * Ginv w := by
                simp only [Matrix.mul_assoc]
          _ = G u * (R ^ steps * R) * Ginv w := by
                rw [hGGinv v, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = G u * R ^ (steps + 1) * Ginv w := by rw [← pow_succ]
  have hM'_prod : ∀ (u : Fin L) (steps : ℕ), sqCycleProd hL M' u steps = R' ^ steps := by
    intro u steps
    induction steps with
    | zero => simp [sqCycleProd]
    | succ steps ih => rw [sqCycleProd, ih, pow_succ]
  refine ⟨M, M', ?_, ?_⟩
  · -- Verify EVERY arc `e ∈ coprimeArcs p` matches!
    intro e he
    unfold coprimeArcs at he
    rw [Finset.mem_biUnion] at he
    obtain ⟨j, _, ht_mem⟩ := he
    rw [Finset.mem_image] at ht_mem
    obtain ⟨t, _, rfl⟩ := ht_mem
    by_cases ht0 : t.val = 0
    · -- Closing arc `v_0 → v_{p j}` of length `p j`!
      simp only [ht0, ↓reduceDIte]
      let u := blockVert p j ⟨0, Nat.zero_lt_succ _⟩
      let v := blockVert p j ⟨p j, Nat.lt_succ_self _⟩
      have hlen : arcLen L u v = p j := by
        unfold arcLen u v blockVert
        have hpos : 0 < p j := by have := hp2 j; omega
        have hlt : blockStart p j + 0 < blockStart p j + p j := by omega
        simp only [hlt, ↓reduceIte]; omega
      rw [hlen, hM_prod, hM'_prod]
      have hdest : (⟨(u.val + p j) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = v := by
        ext; simp only [u, v, blockVert, add_zero]; exact Nat.mod_eq_of_lt v.2
      rw [hdest]
      have hGu : G u = R'inv ^ (p j * (L - 1)) * Q j * R ^ (p j * (L - 1)) := by
        dsimp only [G, u]; rw [hidxOf_block]; simp
      have hGv : Ginv v = Q j := by
        dsimp only [Ginv, v]; rw [hidxOf_block]; simp
      rw [hGu, hGv]
      have hsum_exp : p j * (L - 1) + p j = L * p j := by
        zify [hL]; ring
      have hconj_RL : Q j * R ^ (L * p j) * Q j = R' ^ (L * p j) := by
        rw [pow_mul, pow_mul, hRL, hR'L, hQconj j]
      calc (R'inv ^ (p j * (L - 1)) * Q j * R ^ (p j * (L - 1))) * R ^ p j * Q j
          = R'inv ^ (p j * (L - 1)) * (Q j * (R ^ (p j * (L - 1)) * R ^ p j) * Q j) := by
              simp only [Matrix.mul_assoc]
        _ = R'inv ^ (p j * (L - 1)) * (Q j * R ^ (L * p j) * Q j) := by
              rw [← pow_add, hsum_exp]
        _ = R'inv ^ (p j * (L - 1)) * R' ^ (p j * (L - 1) + p j) := by
              rw [hconj_RL, ← hsum_exp]
        _ = (R'inv ^ (p j * (L - 1)) * R' ^ (p j * (L - 1))) * R' ^ p j := by
              rw [pow_add, Matrix.mul_assoc]
        _ = R' ^ p j := by rw [hR'invR'_pow, Matrix.one_mul]
    · -- Step arc `v_t → v_{t-1}` of length `L - 1`!
      simp only [ht0, ↓reduceDIte]
      let u := blockVert p j t
      let v := blockVert p j ⟨t.val - 1, by omega⟩
      have hlen : arcLen L u v = L - 1 := by
        unfold arcLen u v blockVert
        have hlt : ¬ (blockStart p j + t.val < blockStart p j + (t.val - 1)) := by omega
        simp only [hlt, ↓reduceIte]
        have hbound := blockStart_add_le p j
        omega
      rw [hlen, hM_prod, hM'_prod]
      have hdest : (⟨(u.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = v := by
        ext
        dsimp only
        have h1 : u.val + (L - 1) = v.val + L := by
          simp only [u, v, blockVert]; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
      rw [hdest]
      set s := p j - t.val
      have hs1 : p j - (t.val - 1) = s + 1 := by omega
      have hGu : G u = R'inv ^ (s * (L - 1)) * Q j * R ^ (s * (L - 1)) := by
        dsimp only [G, u]; rw [hidxOf_block]
      have hGv : Ginv v = Rinv ^ ((s + 1) * (L - 1)) * Q j * R' ^ ((s + 1) * (L - 1)) := by
        dsimp only [Ginv, v]; rw [hidxOf_block]; dsimp only; rw [hs1]
      rw [hGu, hGv]
      have hexp : s * (L - 1) + (L - 1) = (s + 1) * (L - 1) := by ring
      calc (R'inv ^ (s * (L - 1)) * Q j * R ^ (s * (L - 1))) * R ^ (L - 1) *
            (Rinv ^ ((s + 1) * (L - 1)) * Q j * R' ^ ((s + 1) * (L - 1)))
          = R'inv ^ (s * (L - 1)) * Q j *
              ((R ^ (s * (L - 1)) * R ^ (L - 1)) * Rinv ^ ((s + 1) * (L - 1))) *
              Q j * R' ^ ((s + 1) * (L - 1)) := by simp only [Matrix.mul_assoc]
        _ = R'inv ^ (s * (L - 1)) * (Q j * Q j) * R' ^ (s * (L - 1) + (L - 1)) := by
              rw [← pow_add, hexp, hRRinv_pow, Matrix.mul_one, ← hexp]; simp only [Matrix.mul_assoc]
        _ = (R'inv ^ (s * (L - 1)) * R' ^ (s * (L - 1))) * R' ^ (L - 1) := by
              rw [hQQ, Matrix.mul_one, pow_add, Matrix.mul_assoc]
        _ = R' ^ (L - 1) := by rw [hR'invR'_pow, Matrix.one_mul]
  · -- Verify full cycle traces strictly disagree!
    rw [hM_prod, hM'_prod]
    have hdest : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
      Fin.ext (by simp)
    rw [hdest, Matrix.trace_mul_cycle, hGGinv, Matrix.one_mul, hRL, hR'L]
    obtain ⟨_, _, _, _, _, _, _, hne⟩ := general_coprime_real_counterexample m p hp2
    -- Wait: `hne` was on existential variables; directly reuse the exact trace inequality!
    have hgap : (blockRot θE).trace - (blockRot θO).trace =
        (2 : ℝ) ^ (m + 2) * ∏ j : Fin (m + 1), Real.sin (Real.pi / (p j : ℝ)) := by
      simp only [blockRot_trace]
      have hsplit : (∑ σ : Fin m → Bool, Real.cos (θE σ)) -
          (∑ σ : Fin m → Bool, Real.cos (θO σ)) =
          ∑ ε : Fin (m + 1) → Bool, (if xorAll ε then (-1 : ℝ) else 1) * Real.cos (θFull ε) := by
        rw [← Equiv.sum_comp (parityEquiv m), Fintype.sum_prod_type, Fintype.sum_bool]
        have hT : ∑ σ : Fin m → Bool,
            (if xorAll (parityEquiv m (true, σ)) then (-1 : ℝ) else 1) *
              Real.cos (θFull (parityEquiv m (true, σ))) =
            -(∑ σ : Fin m → Bool, Real.cos (θO σ)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro σ _; simp [parityEquiv, xorAll_extParity, θO]
        have hF : ∑ σ : Fin m → Bool,
            (if xorAll (parityEquiv m (false, σ)) then (-1 : ℝ) else 1) *
              Real.cos (θFull (parityEquiv m (false, σ))) =
            ∑ σ : Fin m → Bool, Real.cos (θE σ) := by
          apply Finset.sum_congr rfl; intro σ _; simp [parityEquiv, xorAll_extParity, θE]
        rw [hT, hF]; ring
      calc 2 * ∑ σ, Real.cos (θE σ) - 2 * ∑ σ, Real.cos (θO σ)
          = 2 * ((∑ σ, Real.cos (θE σ)) - (∑ σ, Real.cos (θO σ))) := by ring
        _ = 2 * ∑ ε : Fin (m + 1) → Bool, (if xorAll ε then (-1 : ℝ) else 1) * Real.cos (θFull ε) := by
              rw [hsplit]
        _ = 2 * ((2 : ℝ) ^ (m + 1) * ∏ j : Fin (m + 1), Real.sin (α j)) := by
              rw [sum_bool_cos_prod (m + 1) α]
        _ = (2 : ℝ) ^ (m + 2) * ∏ j : Fin (m + 1), Real.sin (Real.pi / (p j : ℝ)) := by
              simp only [α, pow_succ]; ring
    have hpos : 0 < (blockRot θE).trace - (blockRot θO).trace := by
      rw [hgap]
      apply mul_pos (by positivity)
      apply Finset.prod_pos; intro j _
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos Real.pi_pos (Nat.cast_pos.mpr (by have := hp2 j; omega))
      · have hp_gt : (1 : ℝ) < (p j : ℝ) := by exact_mod_cast (by have := hp2 j; omega : 1 < p j)
        exact div_lt_self Real.pi_pos hp_gt
    exact sub_ne_zero.mp (ne_of_gt hpos)

end CycleSuperPolySeparation

/-! ### Part 4: Algebraic Barriers & Exact Separation Witnesses -/

section AlgebraicBarriers

/-- Evaluate a signed word `w : List (E × Bool)` (where `true` = edge, `false` = inverse edge)
in `Matrix.GeneralLinearGroup (Fin d) ℝ`. -/
def evalGL {E : Type} {d : ℕ}
    (M : E → Matrix.GeneralLinearGroup (Fin d) ℝ) :
    List (E × Bool) → Matrix.GeneralLinearGroup (Fin d) ℝ
  | [] => 1
  | (e, true) :: rest => M e * evalGL M rest
  | (e, false) :: rest => (M e)⁻¹ * evalGL M rest

private lemma evalGL_append {E : Type} {d : ℕ}
    (M : E → Matrix.GeneralLinearGroup (Fin d) ℝ) (u v : List (E × Bool)) :
    evalGL M (u ++ v) = evalGL M u * evalGL M v := by
  induction u with
  | nil => simp [evalGL]
  | cons a rest ih =>
      rcases a with ⟨e, b⟩
      cases b <;> simp [evalGL, ih, mul_assoc]

/-- Formal inverse of a signed word `List (E × Bool)`. -/
def invWord {E : Type} : List (E × Bool) → List (E × Bool)
  | [] => []
  | (e, b) :: rest => invWord rest ++ [(e, !b)]

private lemma evalGL_invWord {E : Type} {d : ℕ}
    (M : E → Matrix.GeneralLinearGroup (Fin d) ℝ) (u : List (E × Bool)) :
    evalGL M (invWord u) = (evalGL M u)⁻¹ := by
  induction u with
  | nil => simp [invWord, evalGL]
  | cons a rest ih =>
      rcases a with ⟨e, b⟩
      cases b <;> simp [invWord, evalGL, evalGL_append, ih, mul_inv_rev]

/-- **HEADLINE THEOREM 7 — Stallings–Baumslag Invertible Quiver Sufficiency / Barrier
(`gl_quiver_trace_id_of_conj_mem_subgroup`):**
If a target word `c_T` is conjugate in the free group (via some `u`) to a product of premise words
`p_r ∈ 𝒫` and their formal inverses, then for EVERY `d : ℕ` and EVERY invertible twin
`M, M' : E → GL(Fin d, ℝ)` agreeing on `𝒫`, **`(evalGL M c_T).1.trace = (evalGL M' c_T).1.trace`**! -/
theorem gl_quiver_trace_id_of_conj_mem_subgroup
    {E : Type} {d : ℕ} (P : Set (List (E × Bool)))
    (c_T u : List (E × Bool))
    (factors : List (List (E × Bool) × Bool))
    (hfac : ∀ f ∈ factors, f.1 ∈ P)
    (M M' : E → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hPrem : ∀ p ∈ P, evalGL M p = evalGL M' p)
    (hConj : evalGL M (invWord u ++ c_T ++ u) =
        (factors.map (fun f => if f.2 then evalGL M f.1 else (evalGL M f.1)⁻¹)).prod)
    (hConj' : evalGL M' (invWord u ++ c_T ++ u) =
        (factors.map (fun f => if f.2 then evalGL M' f.1 else (evalGL M' f.1)⁻¹)).prod) :
    (evalGL M c_T : Matrix (Fin d) (Fin d) ℝ).trace =
    (evalGL M' c_T : Matrix (Fin d) (Fin d) ℝ).trace := by
  have hprod :
      (factors.map (fun f => if f.2 then evalGL M f.1 else (evalGL M f.1)⁻¹)).prod =
      (factors.map (fun f => if f.2 then evalGL M' f.1 else (evalGL M' f.1)⁻¹)).prod := by
    congr 1
    apply List.map_congr_left
    intro f hf
    rw [hPrem f.1 (hfac f hf)]
  have heq : evalGL M (invWord u ++ c_T ++ u) = evalGL M' (invWord u ++ c_T ++ u) :=
    hConj.trans (hprod.trans hConj'.symm)
  have htr_conj : ∀ (N : E → Matrix.GeneralLinearGroup (Fin d) ℝ),
      (evalGL N (invWord u ++ c_T ++ u) : Matrix (Fin d) (Fin d) ℝ).trace =
      (evalGL N c_T : Matrix (Fin d) (Fin d) ℝ).trace := by
    intro N
    rw [evalGL_append, evalGL_append, evalGL_invWord]
    simp only [Units.val_mul]
    rw [Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  rw [← htr_conj M, ← htr_conj M', heq]

/-- **HEADLINE THEOREM 8 — Exact Gap Between Invertible (`GL`) and Singular (`Mat`) Twins
(`invertible_vs_singular_gap`):**
`X * Y = X' * Y' ∧ Z * Y = Z' * Y' ∧ Z * W = Z' * W'` identifies `Tr(X * W)` over ALL invertible
matrices `GL_d(ℝ)` (for all `d`), yet fails over `M_1(ℝ)` (singular `Y = 0`)! -/
theorem invertible_vs_singular_gap :
    (∀ (d : ℕ) (X Y Z W X' Y' Z' W' : Matrix.GeneralLinearGroup (Fin d) ℝ),
      X * Y = X' * Y' → Z * Y = Z' * Y' → Z * W = Z' * W' →
      ((X * W : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).trace =
      ((X' * W' : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).trace) ∧
    (∃ (X Y Z W X' Y' Z' W' : Matrix (Fin 1) (Fin 1) ℝ),
      X * Y = X' * Y' ∧ Z * Y = Z' * Y' ∧ Z * W = Z' * W' ∧
      (X * W).trace ≠ (X' * W').trace) := by
  constructor
  · intro d X Y Z W X' Y' Z' W' hXY hZY hZW
    have hXW : X * W = X' * W' := by
      have hL : (X * Y) * (Z * Y)⁻¹ * (Z * W) = X * W := by
        rw [mul_inv_rev]
        calc (X * Y) * (Y⁻¹ * Z⁻¹) * (Z * W)
            = X * (Y * Y⁻¹) * (Z⁻¹ * Z) * W := by simp only [mul_assoc]
          _ = X * W := by simp
      have hR : (X' * Y') * (Z' * Y')⁻¹ * (Z' * W') = X' * W' := by
        rw [mul_inv_rev]
        calc (X' * Y') * (Y'⁻¹ * Z'⁻¹) * (Z' * W')
            = X' * (Y' * Y'⁻¹) * (Z'⁻¹ * Z') * W' := by simp only [mul_assoc]
          _ = X' * W' := by simp
      calc X * W = (X * Y) * (Z * Y)⁻¹ * (Z * W) := hL.symm
        _ = (X' * Y') * (Z' * Y')⁻¹ * (Z' * W') := by rw [hXY, hZY, hZW]
        _ = X' * W' := hR
    rw [hXW]
  · refine ⟨1, 0, 1, 1, (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ), 0, 1, 1, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp [Matrix.trace, Matrix.diag]

/-- **HEADLINE THEOREM 9 — Exact Non-Abelian `d = 2` vs `d = 1` Separation
(`nonabelian_d2_vs_d1_separation`):**
`A * B * C * D = A' * B' * C' * D' ∧ C * D = C' * D'` identifies `Tr(B * A * C * D)` at `d = 1`,
yet fails at `d = 2` via an explicit `SL_2(ℤ)` twin (`2 ≠ 3`)! -/
theorem nonabelian_d2_vs_d1_separation :
    (∀ (A B C D A' B' C' D' : Matrix (Fin 1) (Fin 1) ℝ),
      A * B * C * D = A' * B' * C' * D' →
      (B * A * C * D).trace = (B' * A' * C' * D').trace) ∧
    (∃ (A B C D A' B' C' D' : Matrix (Fin 2) (Fin 2) ℝ),
      A * B * C * D = A' * B' * C' * D' ∧
      C * D = C' * D' ∧
      (B * A * C * D).trace ≠ (B' * A' * C' * D').trace) := by
  constructor
  · intro A B C D A' B' C' D' h
    have h0 := congrFun (congrFun h 0) 0
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply] at h0 ⊢
    linarith
  · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 2]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let B' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    refine ⟨A, B, C, D, A', B', C, D, ?_, rfl, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, C, D, A', B', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · have hL : (B * A * C * D).trace = 2 := by
        simp [A, B, C, D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      have hR : (B' * A' * C * D).trace = 3 := by
        simp [A', B', C, D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      rw [hL, hR]; norm_num

/-- **HEADLINE THEOREM 10 — Exact `d_min = k` Nilpotent Jordan Cutoff
(`jordan_nilpotent_exact_dmin`):**
For EVERY `k ≥ 1`:
- For ALL `d < k` and ALL `A, B, B' : Matrix (Fin d) (Fin d) ℝ`,
  `A ^ k * B = A ^ k * B' → (A ^ (k - 1) * B).trace = (A ^ (k - 1) * B').trace`;
- At `d = k`, there exist `J, B, B' : Matrix (Fin k) (Fin k) ℝ` with `J ^ k * B = J ^ k * B'`
  and `(J ^ (k - 1) * B).trace ≠ (J ^ (k - 1) * B').trace`! -/
theorem jordan_nilpotent_exact_dmin (k : ℕ) (hk : 1 ≤ k) :
    (∀ (d : ℕ) (_hd : d < k) (A B B' : Matrix (Fin d) (Fin d) ℝ),
      A ^ k * B = A ^ k * B' →
      (A ^ (k - 1) * B).trace = (A ^ (k - 1) * B').trace) ∧
    (∃ (J B B' : Matrix (Fin k) (Fin k) ℝ),
      J ^ k * B = J ^ k * B' ∧
      (J ^ (k - 1) * B).trace ≠ (J ^ (k - 1) * B').trace) := by
  constructor
  · intro d hd A B B' hEq
    let f : Module.End ℝ (Fin d → ℝ) := Matrix.toLin' A
    let K : ℕ → Submodule ℝ (Fin d → ℝ) := fun r => LinearMap.ker (f ^ r)
    have hmono : ∀ r, K r ≤ K (r + 1) := by
      intro r x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [pow_succ', mul_apply_eq_comp, hx, map_zero]
    have hstab : ∀ r, K r = K (r + 1) → ∀ m, K (r + m) = K r := by
      intro r hr m
      induction m with
      | zero => simp
      | succ m ih =>
          apply le_antisymm
          · intro x hx
            have hfx : f x ∈ K (r + m) := by
              rw [ih, hr, LinearMap.mem_ker]
              have hx' : (f ^ (r + m + 1)) x = 0 := LinearMap.mem_ker.mp hx
              have hfx' : (f ^ (r + m)) (f x) = 0 := by
                rw [← mul_apply_eq_comp, ← pow_succ]; exact hx'
              have hmem : f x ∈ K (r + m) := LinearMap.mem_ker.mpr hfx'
              rw [ih] at hmem
              exact LinearMap.mem_ker.mp (hmono r hmem)
            rw [ih] at hfx
            have h1 : x ∈ K (r + 1) := by
              rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp]
              exact LinearMap.mem_ker.mp hfx
            rw [← hr] at h1; exact h1
          · exact le_trans (le_of_eq ih.symm) (hmono (r + m))
    -- By finrank pigeonhole, `∃ r ≤ d, K r = K (r + 1)`!
    have hex_stab : ∃ r ≤ d, K r = K (r + 1) := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ r ≤ d + 1, r ≤ Module.finrank ℝ (K r) := by
        intro r
        induction r with
        | zero => intro _; exact Nat.zero_le _
        | succ r ih =>
            intro hr
            have hlt : K r < K (r + 1) := lt_of_le_of_ne (hmono r) (hno r (by omega))
            have hfl : Module.finrank ℝ (K r) < Module.finrank ℝ (K (r + 1)) :=
              Submodule.finrank_lt_finrank_of_lt hlt
            have hprev := ih (by omega)
            omega
      have h1 := hgrow (d + 1) le_rfl
      have h2 : Module.finrank ℝ (K (d + 1)) ≤ d := by
        calc Module.finrank ℝ (K (d + 1))
            ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
          _ = d := Module.finrank_fin_fun ℝ
      omega
    obtain ⟨r, hrd, hr_eq⟩ := hex_stab
    have hK_eq : K k = K (k - 1) := by
      have h1 := hstab r hr_eq (k - r)
      have h2 := hstab r hr_eq (k - 1 - r)
      rw [Nat.add_sub_of_le (by omega : r ≤ k)] at h1
      rw [Nat.add_sub_of_le (by omega : r ≤ k - 1)] at h2
      exact h1.trans h2.symm
    have hzero : A ^ (k - 1) * (B - B') = 0 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      have hv_k : (Matrix.toLin' (B - B') v) ∈ K k := by
        rw [LinearMap.mem_ker]
        have h1 : (Matrix.toLin' (A ^ k * (B - B'))) v = 0 := by
          rw [Matrix.mul_sub, hEq, sub_self, map_zero, LinearMap.zero_apply]
        simpa only [f, Matrix.toLin'_mul, Matrix.toLin'_pow, LinearMap.comp_apply] using h1
      rw [hK_eq, LinearMap.mem_ker] at hv_k
      simpa only [f, Matrix.toLin'_mul, Matrix.toLin'_pow, LinearMap.comp_apply, map_zero,
        LinearMap.zero_apply] using hv_k
    have hEq' : A ^ (k - 1) * B = A ^ (k - 1) * B' :=
      sub_eq_zero.mp (by rw [← Matrix.mul_sub]; exact hzero)
    rw [hEq']
  · -- Explicit `k × k` Jordan shift `J` and `B = E_{k-1, 0}, B' = 0`!
    let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0
    have hJpow : ∀ (m : ℕ) (i j : Fin k), (J ^ m) i j = if i.val + m = j.val then 1 else 0 := by
      intro m
      induction m with
      | zero =>
          intro i j
          by_cases h : i = j
          · subst h; simp
          · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
            simp [h, hne]
      | succ m ih =>
          intro i j
          rw [pow_succ, Matrix.mul_apply]
          simp_rw [ih]
          by_cases hlt : i.val + m < k
          · let r : Fin k := ⟨i.val + m, hlt⟩
            rw [Finset.sum_eq_single r]
            · simp [r, J, Nat.add_assoc]
            · intro x _ hx
              have hne : i.val + m ≠ x.val := fun hv => hx (Fin.ext hv.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hfalse : ¬ (i.val + (m + 1) = j.val) := by omega
            simp only [hfalse, ↓reduceIte]
            apply Finset.sum_eq_zero; intro x _
            have hne : i.val + m ≠ x.val := by omega
            simp [hne]
    have hJk : J ^ k = 0 := by
      ext i j; rw [hJpow]; have hne : i.val + k ≠ j.val := by omega
      simp only [hne, ↓reduceIte, Matrix.zero_apply]
    let B : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j => if i.val = k - 1 ∧ j.val = 0 then 1 else 0
    refine ⟨J, B, 0, by rw [hJk, Matrix.zero_mul, Matrix.zero_mul], ?_⟩
    have htrB : (J ^ (k - 1) * B).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
      · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)]
        · rw [hJpow]
          simp [B]
        · intro x _ hx
          have hne : x.val ≠ k - 1 := fun hv => hx (Fin.ext hv)
          simp [B, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        apply Finset.sum_eq_zero; intro x _
        have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        simp [B, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htr0 : (J ^ (k - 1) * (0 : Matrix (Fin k) (Fin k) ℝ)).trace = 0 := by simp
    rw [htrB, htr0]; norm_num

end AlgebraicBarriers

end TCDecidabilityFrontier
end Causality
