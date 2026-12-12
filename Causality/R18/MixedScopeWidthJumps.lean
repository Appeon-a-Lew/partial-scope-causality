import Causality.TCTwoLongArmDecidableAndNonabelian
import Causality.TCSharpDimJumpAndFieldSqrtNegOne
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Round 18c (Subfile 1, Module `#150`): Mixed-Scope Width Jumps (`2 → 4` on `Θ(10,10,10)` and `4 → 8` on `Θ(17,17,17)`)
(`Causality.R18.MixedScopeWidthJumps`)

Formalizes `18c-groups-width.md` and `18c-groups-check.py` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — Algebraic Spectral Multiplicity Balance Lower Bound (Any `[Field K] [CharZero K]`):**
   - Purely algebraic eigenvalue-multiset trace formula over any `[Field F] [IsAlgClosed F]`
     (via `minpoly`, `IsAlgClosed.exists_root`, and block complement induction, lifted via
     `AlgebraicClosure K` with zero `Mathlib.Analysis` imports!).
   - `vandermonde_power_sum_zero_imp`, `coprime_power_zero_sum_card_ge`,
     `coprime_power_multiset_dim_lower_bound`, `coprime_power_matrix_trace_dim_lower_bound`,
     and rectangular cyclic power-trace invariance `trace_mul_pow_comm`.

2. **Part 2 — Theta Core-Cycle Slicing, Prime-Winding Closure, & Rectangular Core-Edge Lower Bound:**
   - Exact cyclic core indexing on `thetaInc m := multiArmThetaInc 3 (fun _ => m)` (`Θ(m+1, m+1, m+1)`),
     exact boundary characterizations for `spectatorSites` and every directed core arc `arcSites`,
     disjoint-scope gluing `evalSubTNK_glue_disjoint`, sliced arc-product contraction
     `evalSubTNK_arcSites`, and full trace-weighted contraction `evalFullTNK_eq_sum_trace`.
   - `theta_primeWinding_core_edge_lower_bound` and `theta_primeWinding_not_twinLE`:
     for any `r ≥ 1` pairwise coprime prime-winding closed walks over `ℝ`, `ℂ`, or ANY
     characteristic-0 field `K`, EVERY core wire must have dimension `≥ 2 ^ (r - 1)`, even when
     the third (spectator) arm product is arbitrary rectangular or singular!

3. **Part 3 — Gauge-Propagated Core-Cycle Twin Engine & Prime-Block Suites:**
   - `mkCoreCycleTwin` and `primeBlocks_twinLE`: general exact-boundary separating-twin constructor
     for arbitrary prime-block suites (separate, open, and mixed modes).

4. **Part 4 — Purely Algebraic Real/Rational Matrix Witnesses (`d = 2, 4, 8`, Zero `Analysis`):**
   - `d = 2` witness over `ℚ` (integer matrices!) for `{2, 3}`.
   - `d = 4` witness over `ℝ` (hence also `ℂ`) for `{2, 3, 5}` using `Real.sqrt 3`, `Real.sqrt 5`,
     and `2 × 2` block rotations + signed permutations.
   - `d = 8` witness over `ℝ` (hence also `ℂ`) for `{2, 3, 5, 7}` using `exists_real_cubic_root`
     for `α₇³ - α₇² - 2α₇ + 1 = 0` and Klein four-group block permutations.

5. **Part 5 — Headline Sharp Mixed-Scope Width Jumps over `ℝ` and `ℂ`:**
   - `Θ(10,10,10)`: `theta10_base_twin_dim2`, `theta10_mixed_not_twinLE_three_real`,
     `theta10_mixed_not_twinLE_three_complex`, `theta10_mixed_twin_dim4`,
     `theta10_mixed_sharp_jump_2_to_4`.
   - `Θ(17,17,17)`: `theta17_base_twin_dim4`, `theta17_mixed_not_twinLE_seven_real`,
     `theta17_mixed_not_twinLE_seven_complex`, `theta17_mixed_twin_dim8`,
     `theta17_mixed_sharp_jump_4_to_8`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace R18
namespace MixedScopeWidthJumps

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCSharpDimJumpAndFieldSqrtNegOne
open Causality.TCTwoLongArmDecidableAndNonabelian

/-! ==========================================================================
## Part 1 — Algebraic Spectral Multiplicity Balance Lower Bound (Zero `Analysis`)
========================================================================== -/

section SpectralBalanceLowerBound

private lemma end_mul_apply {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (f g : Module.End F V) (v : V) : (f * g) v = f (g v) := rfl

private lemma end_one_apply {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (v : V) : (1 : Module.End F V) v = v := rfl

/-- Elementary Vandermonde power-sum uniqueness over any field `F`:
if `0 ∉ S` and `∑ z ∈ S, c z * z ^ m = 0` for all `m ≥ 1`, then `c z = 0` for all `z ∈ S`. -/
theorem vandermonde_power_sum_zero_imp {F : Type} [Field F]
    (S : Finset F) (h0 : (0 : F) ∉ S) (c : F → F)
    (hsum : ∀ m : ℕ, 1 ≤ m → ∑ z ∈ S, c z * z ^ m = 0) :
    ∀ z ∈ S, c z = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => intro z hz; exact absurd hz (Finset.notMem_empty z)
  | @insert a s has ih =>
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self a s)
    have hs0 : (0 : F) ∉ s := fun h => h0 (Finset.mem_insert_of_mem h)
    let c' : F → F := fun z => c z * (z - a)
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

/-- Coprime-power root-of-unity cancellation in any field `F`. -/
private lemma field_eq_one_of_pow_coprime {F : Type} [Field F] {ζ : F} {N p : ℕ}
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
    _ = (1 : F) ^ Nat.gcdA N p * (1 : F) ^ Nat.gcdB N p := by
          rw [zpow_natCast, zpow_natCast, hN, hpow]
    _ = 1 := by simp

/-- **Spectral Multiplicity Balance Lower Bound (`coprime_power_zero_sum_card_ge`):**
For any `r` pairwise coprime positive integers `p : Fin r → ℕ` and any nonzero finitely supported
integer multiplicity function `f : F → ℤ` supported on `S` (`0 ∉ S`, `∀ z ∈ S, f z ≠ 0`,
`S.Nonempty`) whose power-fiber sums under `z ↦ z ^ (p j)` vanish for all `j : Fin r`:
`2 ^ r ≤ S.card`! -/
theorem coprime_power_zero_sum_card_ge {F : Type} [Field F] :
    ∀ (r : ℕ) (p : Fin r → ℕ),
      (∀ i, 0 < p i) →
      (∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) →
      ∀ (S : Finset F) (f : F → ℤ),
        (0 : F) ∉ S →
        (∀ z ∈ S, f z ≠ 0) →
        S.Nonempty →
        (∀ (j : Fin r) (w : F), ∑ z ∈ S.filter (fun z => z ^ p j = w), f z = 0) →
        2 ^ r ≤ S.card
  | 0, _, _, _, S, _, _, _, hne, _ => by
      simpa using Finset.Nonempty.card_pos hne
  | r + 1, p, hp_pos, hcop, S, f, h0, hfnz, hne, hfib => by
      let p' : Fin r → ℕ := fun i => p i.castSucc
      let pr : ℕ := p (Fin.last r)
      let N : ℕ := ∏ i : Fin r, p' i
      have hcop_N : Nat.Coprime N pr := by
        apply Nat.Coprime.prod_left
        intro i _
        exact hcop i.castSucc (Fin.last r) (Fin.castSucc_lt_last i).ne
      have hfiber_card : ∀ u : F, (S.filter (fun z => z ^ N = u)).Nonempty →
          2 ^ r ≤ (S.filter (fun z => z ^ N = u)).card := by
        intro u hu
        apply coprime_power_zero_sum_card_ge r p'
          (fun i => hp_pos i.castSucc)
          (fun i j hij => hcop i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective r h)))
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
      obtain ⟨z0, hz0S⟩ := hne
      have hz0_ne : z0 ≠ 0 := fun h => h0 (h ▸ hz0S)
      let Fr := S.filter (fun z => z ^ pr = z0 ^ pr)
      have hz0_Fr : z0 ∈ Fr := Finset.mem_filter.mpr ⟨hz0S, rfl⟩
      have hFr_sum : ∑ z ∈ Fr, f z = 0 := hfib (Fin.last r) (z0 ^ pr)
      have hex_z1 : ∃ z1 ∈ Fr, z1 ≠ z0 := by
        by_contra hno
        push Not at hno
        have hFr_eq : Fr = {z0} := by
          ext z; simp only [Finset.mem_singleton]
          exact ⟨fun hz => hno z hz, fun h => h ▸ hz0_Fr⟩
        rw [hFr_eq, Finset.sum_singleton] at hFr_sum
        exact hfnz z0 hz0S hFr_sum
      obtain ⟨z1, hz1_Fr, hz1_ne⟩ := hex_z1
      have hz1S : z1 ∈ S := (Finset.mem_filter.mp hz1_Fr).1
      have hz1_pow : z1 ^ pr = z0 ^ pr := (Finset.mem_filter.mp hz1_Fr).2
      have hu_ne : z0 ^ N ≠ z1 ^ N := by
        intro hN_eq
        have hζ_N : (z1 / z0) ^ N = 1 := by
          rw [div_pow, ← hN_eq, div_self (pow_ne_zero N hz0_ne)]
        have hζ_pr : (z1 / z0) ^ pr = 1 := by
          rw [div_pow, hz1_pow, div_self (pow_ne_zero pr hz0_ne)]
        have hζ_one : z1 / z0 = 1 :=
          field_eq_one_of_pow_coprime (hp_pos (Fin.last r)) hcop_N hζ_N hζ_pr
        exact hz1_ne ((div_eq_one_iff_eq hz0_ne).mp hζ_one)
      let E0 := S.filter (fun z => z ^ N = z0 ^ N)
      let E1 := S.filter (fun z => z ^ N = z1 ^ N)
      have hdisj : Disjoint E0 E1 := by
        rw [Finset.disjoint_left]
        intro z hz0' hz1'
        exact hu_ne ((Finset.mem_filter.mp hz0').2.symm.trans (Finset.mem_filter.mp hz1').2)
      have hsub : E0 ∪ E1 ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard0 : 2 ^ r ≤ E0.card := hfiber_card (z0 ^ N) ⟨z0, Finset.mem_filter.mpr ⟨hz0S, rfl⟩⟩
      have hcard1 : 2 ^ r ≤ E1.card := hfiber_card (z1 ^ N) ⟨z1, Finset.mem_filter.mpr ⟨hz1S, rfl⟩⟩
      calc 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        _ ≤ E0.card + E1.card := Nat.add_le_add hcard0 hcard1
        _ = (E0 ∪ E1).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ S.card := Finset.card_le_card hsub

/-- Multiset spectral-balance dimension lower bound over any characteristic-0 field `F`. -/
theorem coprime_power_multiset_dim_lower_bound {F : Type} [Field F] [CharZero F]
    {r d : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp_pos : ∀ i, 0 < p i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (Λ₁ Λ₂ : Multiset F) (hcard1 : Λ₁.card ≤ d) (hcard2 : Λ₂.card ≤ d)
    (hpow : ∀ (j : Fin r) (m : ℕ), 1 ≤ m →
      (Λ₁.map (fun z => z ^ (p j * m))).sum = (Λ₂.map (fun z => z ^ (p j * m))).sum)
    (hd : d < 2 ^ (r - 1)) :
    Λ₁.sum = Λ₂.sum := by
  let f : F → ℤ := fun z => (Λ₁.count z : ℤ) - (Λ₂.count z : ℤ)
  let U : Finset F := (Λ₁.toFinset ∪ Λ₂.toFinset).erase 0
  let S : Finset F := U.filter (fun z => f z ≠ 0)
  have h0S : (0 : F) ∉ S := fun h =>
    (Finset.notMem_erase 0 _) (Finset.mem_filter.mp h).1
  have hfnz : ∀ z ∈ S, f z ≠ 0 := fun z hz => (Finset.mem_filter.mp hz).2
  have hsum_U : ∀ (t : ℕ), 1 ≤ t →
      (∑ z ∈ U, (f z : F) * z ^ t) =
        (Λ₁.map (fun z => z ^ t)).sum - (Λ₂.map (fun z => z ^ t)).sum := by
    intro t ht
    have h1_gen : ∀ (M : Multiset F),
        (M.map (fun z => z ^ t)).sum =
          ∑ z ∈ M.toFinset, (M.count z : F) * z ^ t := by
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
            have hrest : ∑ x ∈ m.toFinset.erase a, ((a ::ₘ m).count x : F) * x ^ t =
                ∑ x ∈ m.toFinset.erase a, (m.count x : F) * x ^ t := by
              apply Finset.sum_congr rfl; intro x hx
              rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
            rw [hrest, Multiset.count_cons_self]
            push_cast; ring
          · have hto : (a ::ₘ m).toFinset = insert a m.toFinset := by
              ext x; simp [Multiset.mem_toFinset]
            rw [hto, Finset.sum_insert ha]
            have hrest : ∑ x ∈ m.toFinset, ((a ::ₘ m).count x : F) * x ^ t =
                ∑ x ∈ m.toFinset, (m.count x : F) * x ^ t := by
              apply Finset.sum_congr rfl; intro x hx
              have hxa : x ≠ a := fun h => ha (h ▸ hx)
              rw [Multiset.count_cons_of_ne hxa]
            have hcnt0 : m.count a = 0 :=
              Multiset.count_eq_zero.mpr (fun h => ha (Multiset.mem_toFinset.mpr h))
            rw [hrest, Multiset.count_cons_self, hcnt0]
            simp
    have hL : ∀ (M : Multiset F), (∀ z ∈ M, z = 0 ∨ z ∈ U) →
        (M.map (fun z => z ^ t)).sum = ∑ z ∈ U, (M.count z : F) * z ^ t := by
      intro M hM
      rw [h1_gen M]
      have h2 : ∑ z ∈ M.toFinset, (M.count z : F) * z ^ t =
          ∑ z ∈ M.toFinset.erase 0, (M.count z : F) * z ^ t := by
        by_cases h0M : (0 : F) ∈ M.toFinset
        · rw [← Finset.add_sum_erase _ _ h0M, zero_pow (Nat.ne_of_gt ht), mul_zero, zero_add]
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
  have hfib : ∀ (j : Fin r) (w : F), ∑ z ∈ S.filter (fun z => z ^ p j = w), f z = 0 := by
    intro j
    let W : Finset F := U.image (fun z => z ^ p j)
    have h0W : (0 : F) ∉ W := by
      intro hmem
      obtain ⟨z, hzU, hzp⟩ := Finset.mem_image.mp hmem
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hzU).1
      exact pow_ne_zero (p j) hz0 hzp
    let cW : F → F := fun w => ((∑ z ∈ U.filter (fun z => z ^ p j = w), f z : ℤ) : F)
    have hW_sum : ∀ t : ℕ, 1 ≤ t → ∑ w ∈ W, cW w * w ^ t = 0 := by
      intro t ht
      have hre : ∑ w ∈ W, cW w * w ^ t = ∑ z ∈ U, (f z : F) * z ^ (p j * t) := by
        calc ∑ w ∈ W, cW w * w ^ t
            = ∑ w ∈ W, ∑ z ∈ U.filter (fun z => z ^ p j = w), (f z : F) * z ^ (p j * t) := by
                apply Finset.sum_congr rfl; intro w _
                simp only [cW, Int.cast_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro z hz
                rw [pow_mul, (Finset.mem_filter.mp hz).2]
          _ = ∑ z ∈ U, (f z : F) * z ^ (p j * t) := by
                exact Finset.sum_fiberwise_of_maps_to (s := U) (t := W) (g := fun z : F => z ^ p j)
                  (fun z hz => Finset.mem_image_of_mem _ hz) _
      rw [hre, hsum_U (p j * t) (Nat.mul_pos (hp_pos j) ht), hpow j t ht, sub_self]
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
  have hS_empty : S = ∅ := by
    by_contra hne
    have h2r : 2 ^ r ≤ S.card :=
      coprime_power_zero_sum_card_ge r p hp_pos hcop S f h0S hfnz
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
    have h2r_le : 2 ^ r ≤ 2 * d := by
      have h1 : (2 ^ r : ℤ) ≤ (2 * d : ℤ) :=
        le_trans (Int.ofNat_le.mpr h2r) (le_trans hcard_le habs_le)
      exact_mod_cast h1
    have hpow_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ, mul_comm]
    omega
  have hU_zero : ∀ z ∈ U, f z = 0 := by
    intro z hzU
    by_contra hne
    have hmem : z ∈ S := Finset.mem_filter.mpr ⟨hzU, hne⟩
    rw [hS_empty] at hmem
    exact Finset.notMem_empty z hmem
  have h1 := hsum_U 1 le_rfl
  have hzero : ∑ z ∈ U, (f z : F) * z ^ 1 = 0 := by
    apply Finset.sum_eq_zero; intro z hz; rw [hU_zero z hz]; simp
  rw [hzero] at h1
  have hmap1 : Λ₁.map (fun z => z ^ 1) = Λ₁ := by simp
  have hmap2 : Λ₂.map (fun z => z ^ 1) = Λ₂ := by simp
  rw [hmap1, hmap2] at h1
  exact sub_eq_zero.mp h1.symm

/-- Existence of an eigenvalue on any nontrivial finite-dimensional vector space over an
algebraically closed field `F` (zero `Mathlib.Analysis` imports). -/
private lemma algClosed_end_exists_eigenvalue {F V : Type} [Field F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    (f : Module.End F V) :
    ∃ (μ : F) (v : V), v ≠ 0 ∧ f v = μ • v := by
  have hint : IsIntegral F f := Algebra.IsIntegral.isIntegral f
  let P : Polynomial F := minpoly F f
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
    have hle := minpoly.min F f (Polynomial.monic_mul_leadingCoeff_inv hq_ne)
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
  have hzero : (f - μ • (1 : Module.End F V)) ((Polynomial.aeval f q) w) = 0 := by
    have h1 : f - μ • (1 : Module.End F V) = Polynomial.aeval f (Polynomial.X - Polynomial.C μ) := by
      simp [Algebra.smul_def]
    rw [h1, ← end_mul_apply, ← map_mul, ← hPq]
    change (Polynomial.aeval f P) w = 0
    rw [minpoly.aeval F f]; rfl
  rw [LinearMap.sub_apply, LinearMap.smul_apply, end_one_apply, sub_eq_zero] at hzero
  exact hzero

/-- Every linear endomorphism `f` on an `n`-dimensional vector space over an algebraically closed
field `F` admits a multiset `Λ` of `n` eigenvalues matching `LinearMap.trace F V (f ^ t)` for all `t ≥ 1`. -/
theorem algClosed_end_exists_multiset_trace_pow_eq {F : Type} [Field F] [IsAlgClosed F] :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n →
      ∀ (f : Module.End F V),
        ∃ Λ : Multiset F, Λ.card = n ∧
          ∀ t : ℕ, 1 ≤ t → LinearMap.trace F V (f ^ t) = (Λ.map (· ^ t)).sum
  | 0, V, _, _, _, hfin, f => by
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin
      refine ⟨0, rfl, fun t _ => ?_⟩
      have h0 : f ^ t = 0 := LinearMap.ext (fun _ => Subsingleton.elim _ _)
      rw [h0, map_zero]; simp
  | n + 1, V, _, _, _, hfin, f => by
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hfin]; exact Nat.succ_pos n)
      obtain ⟨μ, v, hv_ne, hfv⟩ := algClosed_end_exists_eigenvalue f
      let L : Submodule F V := Submodule.span F {v}
      have hL_act : ∀ x ∈ L, f x = μ • x := by
        intro x hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, hfv, smul_comm]
      have hL_fin : Module.finrank F L = 1 := finrank_span_singleton hv_ne
      obtain ⟨K, hLK⟩ := Submodule.exists_isCompl L
      let e : (L × K) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl L K hLK
      have hK_fin : Module.finrank F K = n := by
        have h1 : Module.finrank F (L × K) = Module.finrank F V := e.finrank_eq
        rw [Module.finrank_prod, hL_fin, hfin] at h1
        omega
      let g : Module.End F (L × K) := e.symm.conj f
      have hg_pow : ∀ t : ℕ, g ^ t = e.symm.conj (f ^ t) := by
        intro t
        induction t with
        | zero => apply LinearMap.ext; intro x; simp [g, LinearEquiv.conj_apply]
        | succ t ih =>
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
      let hK : Module.End F K := (LinearMap.snd F L K).comp (g.comp (LinearMap.inr F L K))
      have hg_snd : ∀ (l : L) (k : K), (g (l, k)).2 = hK k := by
        intro l k
        have hsplit : (l, k) = (l, 0) + (0, k) := by ext <;> simp
        rw [hsplit, map_add, hg_L l]
        simp [hK]
      have hg_pow_L : ∀ (t : ℕ) (l : L), (g ^ t) (l, 0) = (μ ^ t • l, 0) := by
        intro t
        induction t with
        | zero => intro l; simp
        | succ t ih =>
            intro l
            rw [pow_succ', end_mul_apply, ih, hg_L]
            simp [pow_succ', mul_smul]
      have hg_pow_snd : ∀ (t : ℕ) (l : L) (k : K), ((g ^ t) (l, k)).2 = (hK ^ t) k := by
        intro t
        induction t with
        | zero => intro l k; simp
        | succ t ih =>
            intro l k
            rw [pow_succ', end_mul_apply, pow_succ', end_mul_apply]
            have hstep := hg_snd ((g ^ t) (l, k)).1 ((g ^ t) (l, k)).2
            rw [Prod.mk.eta, ih l k] at hstep
            exact hstep
      obtain ⟨Λ', hΛ'_card, hΛ'_tr⟩ := algClosed_end_exists_multiset_trace_pow_eq n hK_fin hK
      refine ⟨μ ::ₘ Λ', by simp [hΛ'_card], fun t ht => ?_⟩
      let bL : Module.Basis (Fin 1) F L := Module.finBasisOfFinrankEq F L hL_fin
      let bK : Module.Basis (Fin n) F K := Module.finBasisOfFinrankEq F K hK_fin
      let b : Module.Basis (Fin 1 ⊕ Fin n) F (L × K) := bL.prod bK
      have htr_conj : LinearMap.trace F V (f ^ t) = LinearMap.trace F (L × K) (g ^ t) := by
        rw [hg_pow, LinearMap.trace_conj']
      rw [htr_conj, LinearMap.trace_eq_matrix_trace F b, Matrix.trace]
      simp only [Matrix.diag_apply, Fintype.sum_sum_type]
      have hL_diag : ∑ i : Fin 1, LinearMap.toMatrix b b (g ^ t) (Sum.inl i) (Sum.inl i) = μ ^ t := by
        rw [Fin.sum_univ_one]
        rw [LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hg_pow_L, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : bL.repr (bL 0) 0 = 1 := by simp [Module.Basis.repr_self]
        rw [h1, mul_one]
      have hK_diag : ∑ j : Fin n, LinearMap.toMatrix b b (g ^ t) (Sum.inr j) (Sum.inr j) =
          LinearMap.trace F K (hK ^ t) := by
        rw [LinearMap.trace_eq_matrix_trace F bK, Matrix.trace]
        simp only [Matrix.diag_apply]
        apply Finset.sum_congr rfl; intro j _
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
            Module.Basis.prod_repr_inr]
        simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, hg_pow_snd]
      rw [hL_diag, hK_diag, hΛ'_tr t ht]
      simp

private lemma algClosed_matrix_exists_multiset_trace_pow_eq {F : Type} [Field F] [IsAlgClosed F]
    {d : ℕ} (C : Matrix (Fin d) (Fin d) F) :
    ∃ Λ : Multiset F, Λ.card = d ∧
      ∀ t : ℕ, 1 ≤ t → (C ^ t).trace = (Λ.map (· ^ t)).sum := by
  have hfin : Module.finrank F (Fin d → F) = d := Module.finrank_fin_fun F
  obtain ⟨Λ, hcard, htr⟩ := algClosed_end_exists_multiset_trace_pow_eq d hfin (Matrix.toLin' C)
  refine ⟨Λ, hcard, fun t ht => ?_⟩
  have h1 : (C ^ t).trace = LinearMap.trace F (Fin d → F) ((Matrix.toLin' C) ^ t) := by
    rw [← Matrix.toLin'_pow, LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin d))]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, htr t ht]

/-- **HEADLINE SPECTRAL LOWER BOUND (`coprime_power_matrix_trace_dim_lower_bound`):**
Over ANY characteristic-0 field `K` (including `ℚ`, `ℝ`, and `ℂ`, zero `Analysis` imports!),
for ANY `r ≥ 1` pairwise coprime positive integers `p : Fin r → ℕ` and ANY matrices
`C, C' : Matrix α α K` indexed by a finite type `α` with `Fintype.card α < 2 ^ (r - 1)`:
if `(C ^ (p j * t)).trace = (C' ^ (p j * t)).trace` for all `j : Fin r, t ≥ 1`,
then `C.trace = C'.trace`! -/
theorem coprime_power_matrix_trace_dim_lower_bound {K : Type} [Field K] [CharZero K]
    {α : Type} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp_pos : ∀ i, 0 < p i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (C C' : Matrix α α K)
    (hpow : ∀ (j : Fin r) (t : ℕ), 1 ≤ t →
      (C ^ (p j * t)).trace = (C' ^ (p j * t)).trace)
    (hd : Fintype.card α < 2 ^ (r - 1)) :
    C.trace = C'.trace := by
  let F := AlgebraicClosure K
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let φ : K →+* F := algebraMap K F
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let liftMat (M : Matrix α α K) : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) F :=
    fun i j => φ (M (e.symm i) (e.symm j))
  have hLiftMul : ∀ M₁ M₂ : Matrix α α K, liftMat (M₁ * M₂) = liftMat M₁ * liftMat M₂ := by
    intro M₁ M₂; ext i j
    rw [Matrix.mul_apply]
    simp only [liftMat, Matrix.mul_apply, map_sum, map_mul]
    exact (Equiv.sum_comp e.symm (fun k => φ (M₁ (e.symm i) k) * φ (M₂ k (e.symm j)))).symm
  have hLiftOne : liftMat (1 : Matrix α α K) = 1 := by
    ext i j
    simp only [liftMat, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : e.symm i ≠ e.symm j := fun hEq => h (e.symm.injective hEq)
      simp [h, h']
  have hLiftPow : ∀ (M : Matrix α α K) (n : ℕ), (liftMat M) ^ n = liftMat (M ^ n) := by
    intro M n
    induction n with
    | zero => simp [hLiftOne]
    | succ n ih => rw [pow_succ, pow_succ, ih, ← hLiftMul]
  have hLiftTr : ∀ (M : Matrix α α K), (liftMat M).trace = φ M.trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, liftMat, map_sum]
    exact Equiv.sum_comp e.symm (fun x => φ (M x x))
  obtain ⟨Λ₁, hcard1, htr1⟩ := algClosed_matrix_exists_multiset_trace_pow_eq (liftMat C)
  obtain ⟨Λ₂, hcard2, htr2⟩ := algClosed_matrix_exists_multiset_trace_pow_eq (liftMat C')
  have hpowΛ : ∀ (j : Fin r) (t : ℕ), 1 ≤ t →
      (Λ₁.map (fun z => z ^ (p j * t))).sum = (Λ₂.map (fun z => z ^ (p j * t))).sum := by
    intro j t ht
    have hpos : 1 ≤ p j * t := Nat.mul_pos (hp_pos j) ht
    rw [← htr1 (p j * t) hpos, ← htr2 (p j * t) hpos, hLiftPow, hLiftPow, hLiftTr, hLiftTr,
      hpow j t ht]
  have hsum := coprime_power_multiset_dim_lower_bound hr p hp_pos hcop Λ₁ Λ₂
    (le_of_eq hcard1) (le_of_eq hcard2) hpowΛ hd
  have hC1 : (liftMat C).trace = Λ₁.sum := by
    have h := htr1 1 le_rfl; simp only [pow_one, Multiset.map_id'] at h; exact h
  have hC2 : (liftMat C').trace = Λ₂.sum := by
    have h := htr2 1 le_rfl; simp only [pow_one, Multiset.map_id'] at h; exact h
  have htrF : φ C.trace = φ C'.trace := by
    rw [← hLiftTr, ← hLiftTr, hC1, hC2, hsum]
  exact φ.injective htrF

/-- Rectangular power shift identity `(A * B) ^ (n + 1) = A * (B * A) ^ n * B`. -/
lemma mul_pow_shift {K : Type} [Field K] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α β K) (B : Matrix β α K) :
    ∀ n : ℕ, (A * B) ^ (n + 1) = A * (B * A) ^ n * B
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, mul_pow_shift A B n, pow_succ]
      simp only [Matrix.mul_assoc]

/-- **Rectangular Cyclic Power-Trace Invariance (`trace_mul_pow_comm`):**
For ANY rectangular matrices `A : Matrix α β K`, `B : Matrix β α K` (singular or non-square!)
and ANY `n ≥ 1`, `((A * B) ^ n).trace = ((B * A) ^ n).trace`! -/
theorem trace_mul_pow_comm {K : Type} [Field K] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α β K) (B : Matrix β α K) {n : ℕ} (hn : 1 ≤ n) :
    ((A * B) ^ n).trace = ((B * A) ^ n).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [mul_pow_shift, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

end SpectralBalanceLowerBound

/-! ==========================================================================
## Part 2 — Theta Core-Cycle Slicing, Gluing, & Prime-Winding Lower Bound
========================================================================== -/

section ThetaCoreCycleSlicing

/-- Exact change of open-leg set when `O₁ = O₂`. -/
private lemma evalSubTNK_cast_open {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) (S : Finset E) {O₁ O₂ : Finset L} (hO : O₁ = O₂)
    (x : LegAssign Dom O₁) :
    evalSubTNK inc T S O₁ x = evalSubTNK inc T S O₂ (fun l => x ⟨l.1, hO ▸ l.2⟩) := by
  subst hO; rfl

private lemma evalSubTNK_congr_open {K E L : Type} [Field K] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) (A : Finset E) (O : Finset L)
    {x y : LegAssign Dom O} (h : ∀ l : O, x l = y l) :
    evalSubTNK inc T A O x = evalSubTNK inc T A O y := by
  rw [funext h]

/-- General disjoint-scope contraction gluing lemma for `evalSubTNK`. -/
private lemma evalSubTNK_glue_disjoint {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A B : Finset E) (hDisj : Disjoint A B) (O : Finset L) (x : LegAssign Dom O) :
    let Shared := (A.biUnion inc ∩ B.biUnion inc) \ O
    let OA := (A.biUnion inc ∩ O) ∪ Shared
    let OB := (B.biUnion inc ∩ O) ∪ Shared
    evalSubTNK inc T (A ∪ B) O x =
      ∑ s : LegAssign Dom Shared,
        evalSubTNK inc T A OA (fun l =>
          if h : l.1 ∈ O then x ⟨l.1, h⟩
          else s ⟨l.1, by
            rcases Finset.mem_union.mp l.2 with h1 | h2
            · exact absurd (Finset.mem_inter.mp h1).2 h
            · exact h2⟩) *
        evalSubTNK inc T B OB (fun l =>
          if h : l.1 ∈ O then x ⟨l.1, h⟩
          else s ⟨l.1, by
            rcases Finset.mem_union.mp l.2 with h1 | h2
            · exact absurd (Finset.mem_inter.mp h1).2 h
            · exact h2⟩) := by
  classical
  intro Shared OA OB
  let IntA := A.biUnion inc \ OA
  let IntB := B.biUnion inc \ OB
  let IntAB := (A ∪ B).biUnion inc \ O
  have hSubS : Shared ⊆ IntAB := fun l hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hAB, hNotO⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr (by
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hAB).1 with ⟨e, he, hle⟩
      exact ⟨e, Finset.mem_union_left B he, hle⟩), hNotO⟩
  have hSubA : IntA ⊆ IntAB := fun l hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hA, hNotOA⟩
    have hNotO : l ∉ O := fun hO => hNotOA (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hA, hO⟩))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr (by
      rcases Finset.mem_biUnion.mp hA with ⟨e, he, hle⟩
      exact ⟨e, Finset.mem_union_left B he, hle⟩), hNotO⟩
  have hSubB : IntB ⊆ IntAB := fun l hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hB, hNotOB⟩
    have hNotO : l ∉ O := fun hO => hNotOB (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hB, hO⟩))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr (by
      rcases Finset.mem_biUnion.mp hB with ⟨e, he, hle⟩
      exact ⟨e, Finset.mem_union_right A he, hle⟩), hNotO⟩
  have hDisjSA : Disjoint Shared IntA := Finset.disjoint_left.mpr fun l hS hA =>
    (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_right _ hS)
  have hDisjSB : Disjoint Shared IntB := Finset.disjoint_left.mpr fun l hS hB =>
    (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_right _ hS)
  have hDisjAB : Disjoint IntA IntB := Finset.disjoint_left.mpr fun l hA hB => by
    have h1 := Finset.mem_sdiff.mp hA
    have h2 := Finset.mem_sdiff.mp hB
    have hNotO : l ∉ O := fun hO => h1.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1.1, hO⟩))
    exact h1.2 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h1.1, h2.1⟩, hNotO⟩))
  have hCover : ∀ l ∈ IntAB, l ∈ Shared ∨ l ∈ IntA ∨ l ∈ IntB := fun l hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hU, hNotO⟩
    rw [Finset.union_biUnion] at hU
    rcases Finset.mem_union.mp hU with hA | hB
    · by_cases hB' : l ∈ B.biUnion inc
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hA, hB'⟩, hNotO⟩)
      · refine Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hA, fun hOA => ?_⟩))
        rcases Finset.mem_union.mp hOA with h1 | h2
        · exact hNotO (Finset.mem_inter.mp h1).2
        · exact hB' (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
    · by_cases hA' : l ∈ A.biUnion inc
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hA', hB⟩, hNotO⟩)
      · refine Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hB, fun hOB => ?_⟩))
        rcases Finset.mem_union.mp hOB with h1 | h2
        · exact hNotO (Finset.mem_inter.mp h1).2
        · exact hA' (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1
  let eInt : (LegAssign Dom Shared × LegAssign Dom IntA × LegAssign Dom IntB) ≃ LegAssign Dom IntAB :=
    { toFun := fun ⟨s, wA, wB⟩ l =>
        if hS : l.1 ∈ Shared then s ⟨l.1, hS⟩
        else if hA : l.1 ∈ IntA then wA ⟨l.1, hA⟩
        else wB ⟨l.1, ((hCover l.1 l.2).resolve_left hS).resolve_left hA⟩
      invFun := fun w =>
        (fun l => w ⟨l.1, hSubS l.2⟩, fun l => w ⟨l.1, hSubA l.2⟩, fun l => w ⟨l.1, hSubB l.2⟩)
      left_inv := fun ⟨s, wA, wB⟩ => Prod.ext
        (funext fun l => by simp [l.2])
        (Prod.ext
          (funext fun l => by
            have hNS : l.1 ∉ Shared := Finset.disjoint_right.mp hDisjSA l.2
            simp [hNS, l.2])
          (funext fun l => by
            have hNS : l.1 ∉ Shared := Finset.disjoint_right.mp hDisjSB l.2
            have hNA : l.1 ∉ IntA := Finset.disjoint_right.mp hDisjAB l.2
            simp [hNS, hNA]))
      right_inv := fun w => funext fun l => by
        by_cases hS : l.1 ∈ Shared
        · simp [hS]
        · by_cases hA : l.1 ∈ IntA
          · simp [hS, hA]
          · simp [hS, hA] }
  let eSite : (↥A ⊕ ↥B) ≃ ↥(A ∪ B) :=
    { toFun := fun x => match x with
        | Sum.inl e => ⟨e.1, Finset.mem_union_left B e.2⟩
        | Sum.inr e => ⟨e.1, Finset.mem_union_right A e.2⟩
      invFun := fun e =>
        if hA : e.1 ∈ A then Sum.inl ⟨e.1, hA⟩
        else Sum.inr ⟨e.1, (Finset.mem_union.mp e.2).resolve_left hA⟩
      left_inv := fun x => by
        cases x with
        | inl e => simp [e.2]
        | inr e =>
          have hNA : e.1 ∉ A := Finset.disjoint_right.mp hDisj e.2
          simp [hNA]
      right_inv := fun e => by
        by_cases hA : e.1 ∈ A <;> simp [hA] }
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IntAB, _) = _
  rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  have hProd : ∀ (wA : LegAssign Dom IntA) (wB : LegAssign Dom IntB),
      (∏ e : ↥(A ∪ B),
        T e.1 (fun l =>
          if h : l.1 ∈ O then x ⟨l.1, h⟩
          else eInt (s, wA, wB) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
      (∏ e : ↥A,
        T e.1 (fun l =>
          if hOA : l.1 ∈ OA then
            if h : l.1 ∈ O then x ⟨l.1, h⟩
            else s ⟨l.1, (Finset.mem_union.mp hOA).resolve_left fun h1 => h (Finset.mem_inter.mp h1).2⟩
          else wA ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hOA⟩⟩)) *
      (∏ e : ↥B,
        T e.1 (fun l =>
          if hOB : l.1 ∈ OB then
            if h : l.1 ∈ O then x ⟨l.1, h⟩
            else s ⟨l.1, (Finset.mem_union.mp hOB).resolve_left fun h1 => h (Finset.mem_inter.mp h1).2⟩
          else wB ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hOB⟩⟩)) := by
    intro wA wB
    rw [← Equiv.prod_comp eSite, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun e _ => congrArg (T e.1) (funext fun l => ?_)
      have hlA : l.1 ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩
      by_cases hO : l.1 ∈ O
      · have hOA : l.1 ∈ OA := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hlA, hO⟩)
        simp [hO, hOA]
      · by_cases hS : l.1 ∈ Shared
        · have hOA : l.1 ∈ OA := Finset.mem_union_right _ hS
          simp [hO, hOA, hS, eInt]
        · have hNotOA : l.1 ∉ OA := fun hOA => by
            rcases Finset.mem_union.mp hOA with h1 | h2
            · exact hO (Finset.mem_inter.mp h1).2
            · exact hS h2
          have hlIntA : l.1 ∈ IntA := Finset.mem_sdiff.mpr ⟨hlA, hNotOA⟩
          simp [hO, hNotOA, hS, hlIntA, eInt]
    · refine Finset.prod_congr rfl fun e _ => congrArg (T e.1) (funext fun l => ?_)
      have hlB : l.1 ∈ B.biUnion inc := Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩
      by_cases hO : l.1 ∈ O
      · have hOB : l.1 ∈ OB := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hlB, hO⟩)
        simp [hO, hOB]
      · by_cases hS : l.1 ∈ Shared
        · have hOB : l.1 ∈ OB := Finset.mem_union_right _ hS
          simp [hO, hOB, hS, eInt]
        · have hNotOB : l.1 ∉ OB := fun hOB => by
            rcases Finset.mem_union.mp hOB with h1 | h2
            · exact hO (Finset.mem_inter.mp h1).2
            · exact hS h2
          have hlIntB : l.1 ∈ IntB := Finset.mem_sdiff.mpr ⟨hlB, hNotOB⟩
          have hNotIntA : l.1 ∉ IntA := Finset.disjoint_right.mp hDisjAB hlIntB
          simp [hO, hNotOB, hS, hNotIntA, eInt]
  simp_rw [hProd, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

/-- Contracting a singleton `{e}` with its full incidence set `inc e` open simply evaluates `T e`. -/
private lemma evalSubTNK_singleton_inc {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) (e₀ : E) (x : LegAssign Dom (inc e₀)) :
    evalSubTNK inc T {e₀} (inc e₀) x = T e₀ x := by
  unfold evalSubTNK
  have hEmp : ({e₀} : Finset E).biUnion inc \ inc e₀ = ∅ := by simp
  let w0 : LegAssign Dom (({e₀} : Finset E).biUnion inc \ inc e₀) :=
    fun l => False.elim (by rw [hEmp] at l; exact Finset.notMem_empty l.1 l.2)
  rw [Finset.sum_eq_single w0]
  · have hProd : (∏ e : ({e₀} : Finset E),
        T e.val (fun l =>
          if h : l.val ∈ inc e₀ then x ⟨l.val, h⟩
          else w0 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        T e₀ x := by
      rw [Finset.prod_eq_single ⟨e₀, Finset.mem_singleton_self e₀⟩]
      · exact congrArg (T e₀) (funext fun l => by simp [l.2])
      · intro e _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp e.2)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hProd
  · intro w _ hne; exfalso; apply hne; funext l
    rw [hEmp] at l; exact False.elim (Finset.notMem_empty l.1 l.2)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Uniform three-arm theta hypergraph with `m` internal sites (= `m + 1` edges per arm, `Θ(m+1,m+1,m+1)`). -/
abbrev ThetaSite (m : ℕ) : Type := MultiArmSite 3 (fun _ => m)
abbrev ThetaLeg (m : ℕ) : Type := MultiArmLeg 3 (fun _ => m)
abbrev thetaInc (m : ℕ) : ThetaSite m → Finset (ThetaLeg m) := multiArmThetaInc 3 (fun _ => m)

private lemma add_mod_mod_left (a b L : ℕ) : (a % L + b) % L = (a + b) % L := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma mod_add_cancel {L s a b : ℕ} (ha : a < L) (hb : b < L)
    (h : (s + a) % L = (s + b) % L) : a = b := by
  have h1 : (s % L + a) % L = (s % L + b) % L := by
    rwa [add_mod_mod_left, add_mod_mod_left]
  have hs : s % L < L := Nat.mod_lt s (by omega)
  by_cases hA : s % L + a < L <;> by_cases hB : s % L + b < L
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1; omega
  · have hModB : (s % L + b) % L = s % L + b - L := by
      have : s % L + b = (s % L + b - L) + L := by omega
      conv_lhs => rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hA, hModB] at h1; omega
  · have hModA : (s % L + a) % L = s % L + a - L := by
      have : s % L + a = (s % L + a - L) + L := by omega
      conv_lhs => rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hModA, Nat.mod_eq_of_lt hB] at h1; omega
  · have hModA : (s % L + a) % L = s % L + a - L := by
      have : s % L + a = (s % L + a - L) + L := by omega
      conv_lhs => rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hModB : (s % L + b) % L = s % L + b - L := by
      have : s % L + b = (s % L + b - L) + L := by omega
      conv_lhs => rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hModA, hModB] at h1; omega

/-- Core cycle legs in cyclic order: `X_0, …, X_m` on arm `0` (left-to-right),
followed by `Y_0, …, Y_m` on arm `1` (right-to-left). -/
def coreLeg (m : ℕ) (j : Fin (2 * (m + 1))) : ThetaLeg m :=
  if h : j.val < m + 1 then ⟨0, ⟨j.val, h⟩⟩
  else ⟨1, ⟨2 * (m + 1) - 1 - j.val, by dsimp only; omega⟩⟩

/-- Periodic core-leg indexing modulo `2 * (m + 1)`. -/
def coreLegMod (m : ℕ) (n : ℕ) : ThetaLeg m :=
  coreLeg m ⟨n % (2 * (m + 1)), Nat.mod_lt n (by omega)⟩

/-- Core cycle sites in cyclic order: `coreSite j` connects `coreLeg j` to `coreLegMod (j + 1)`,
with `.snk` at `j = m` and `.src` at `j = 2 * m + 1`. -/
def coreSite (m : ℕ) (j : Fin (2 * (m + 1))) : ThetaSite m :=
  if h1 : j.val < m then .site 0 ⟨j.val, h1⟩
  else if h2 : j.val = m then .snk
  else if h3 : j.val < 2 * (m + 1) - 1 then .site 1 ⟨2 * m - j.val, by omega⟩
  else .src

/-- Periodic core-site indexing modulo `2 * (m + 1)`. -/
def coreSiteMod (m : ℕ) (n : ℕ) : ThetaSite m :=
  coreSite m ⟨n % (2 * (m + 1)), Nat.mod_lt n (by omega)⟩

/-- Directed core arc scope of `d` consecutive core sites starting at edge `s`. -/
def arcSites (m : ℕ) (s d : ℕ) : Finset (ThetaSite m) :=
  (Finset.range d).image (fun r => coreSiteMod m (s + r))

/-- The whole interior path of the third (spectator) arm as one connected scope. -/
def spectatorSites (m : ℕ) : Finset (ThetaSite m) :=
  Finset.univ.image (fun i : Fin m => MultiArmSite.site 2 i)

/-- Expected exact boundary of `arcSites m s d` (for `1 ≤ d < 2 * (m + 1)`). -/
def arcOpen (m s d : ℕ) : Finset (ThetaLeg m) :=
  {coreLegMod m s, coreLegMod m (s + d)} ∪
    (if .snk ∈ arcSites m s d then {⟨2, Fin.last m⟩} else ∅) ∪
    (if .src ∈ arcSites m s d then {⟨2, 0⟩} else ∅)

lemma coreLegMod_add_L (m n : ℕ) : coreLegMod m (n + 2 * (m + 1)) = coreLegMod m n := by
  simp only [coreLegMod, Nat.add_mod_right]

lemma coreLegMod_add_mul_L (m n p : ℕ) : coreLegMod m (n + p * (2 * (m + 1))) = coreLegMod m n := by
  simp only [coreLegMod, Nat.add_mul_mod_self_right]

lemma coreLeg_injective (m : ℕ) : Function.Injective (coreLeg m) := by
  intro i j h
  unfold coreLeg at h
  split_ifs at h with hi hj hj
  · have hv := congrArg (fun p : ThetaLeg m => p.2.val) h
    exact Fin.ext (by simpa using hv)
  · have hf : (0 : Fin 3) = 1 := congrArg Sigma.fst h
    exact absurd hf (by decide)
  · have hf : (1 : Fin 3) = 0 := congrArg Sigma.fst h
    exact absurd hf (by decide)
  · have hv := congrArg (fun p : ThetaLeg m => p.2.val) h
    exact Fin.ext (by dsimp at hv; omega)

/-- Core site index lookup for any non-arm-2 site `e : ThetaSite m`. -/
private def siteToCoreIdx (m : ℕ) : ThetaSite m → Option (Fin (2 * (m + 1)))
  | .src => some ⟨2 * m + 1, by omega⟩
  | .snk => some ⟨m, by omega⟩
  | .site a k =>
    if a = 0 then some ⟨k.val, by omega⟩
    else if a = 1 then some ⟨2 * m - k.val, by omega⟩
    else none

private lemma siteToCoreIdx_coreSite (m : ℕ) (j : Fin (2 * (m + 1))) :
    siteToCoreIdx m (coreSite m j) = some j := by
  unfold coreSite
  split_ifs with h1 h2 h3
  · simp only [siteToCoreIdx, ↓reduceIte]
  · simp only [siteToCoreIdx]; congr 1; exact Fin.ext h2.symm
  · simp only [siteToCoreIdx, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · simp only [siteToCoreIdx]; congr 1; exact Fin.ext (by dsimp; omega)

lemma coreSite_injective (m : ℕ) : Function.Injective (coreSite m) := by
  intro i j h
  have h' := congrArg (siteToCoreIdx m) h
  rw [siteToCoreIdx_coreSite, siteToCoreIdx_coreSite] at h'
  exact Option.some.inj h'

lemma coreLeg_fst_ne_two (m : ℕ) (j : Fin (2 * (m + 1))) : (coreLeg m j).1 ≠ 2 := by
  unfold coreLeg; split_ifs <;> dsimp only <;> decide

lemma coreLegMod_fst_ne_two (m n : ℕ) : (coreLegMod m n).1 ≠ 2 :=
  coreLeg_fst_ne_two m _

lemma coreLegMod_ne_spec (m n : ℕ) (r : Fin (m + 1)) : coreLegMod m n ≠ ⟨2, r⟩ :=
  fun h => coreLegMod_fst_ne_two m n (by rw [h])

lemma coreSite_ne_spec (m : ℕ) (j : Fin (2 * (m + 1))) (i : Fin m) :
    coreSite m j ≠ .site 2 i := by
  unfold coreSite; split_ifs <;> intro h <;> cases h

lemma coreLegMod_eq_iff (m a b : ℕ) :
    coreLegMod m a = coreLegMod m b ↔ a % (2 * (m + 1)) = b % (2 * (m + 1)) := by
  constructor
  · intro h; exact congrArg Fin.val (coreLeg_injective m h)
  · intro h; simp only [coreLegMod]; congr 1; exact Fin.ext h

lemma coreSiteMod_eq_iff (m a b : ℕ) :
    coreSiteMod m a = coreSiteMod m b ↔ a % (2 * (m + 1)) = b % (2 * (m + 1)) := by
  constructor
  · intro h; exact congrArg Fin.val (coreSite_injective m h)
  · intro h; simp only [coreSiteMod]; congr 1; exact Fin.ext h

lemma coreSiteMod_eq_snk_iff (m n : ℕ) :
    coreSiteMod m n = .snk ↔ n % (2 * (m + 1)) = m := by
  have hSnk : coreSite m ⟨m, by omega⟩ = .snk := by unfold coreSite; simp
  rw [← hSnk, coreSiteMod, (coreSite_injective m).eq_iff]
  simp [Fin.ext_iff]

lemma coreSiteMod_eq_src_iff (m n : ℕ) :
    coreSiteMod m n = .src ↔ n % (2 * (m + 1)) = 2 * m + 1 := by
  have hSrc : coreSite m ⟨2 * m + 1, by omega⟩ = .src := by
    unfold coreSite; dsimp only; split_ifs <;> first | rfl | omega
  rw [← hSrc, coreSiteMod, (coreSite_injective m).eq_iff]
  simp [Fin.ext_iff]

private lemma mem_thetaInc_iff (m : ℕ) (e : ThetaSite m) (a : Fin 3) (l : Fin (m + 1)) :
    (⟨a, l⟩ : ThetaLeg m) ∈ thetaInc m e ↔
      match e with
      | .src => l.val = 0
      | .snk => l.val = m
      | .site a' k => a' = a ∧ (l.val = k.val ∨ l.val = k.val + 1) := by
  cases e with
  | src =>
    simp only [thetaInc, multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨a', ha'⟩; have h1 := congrArg (fun p : ThetaLeg m => p.2.val) ha'; simpa using h1.symm,
      fun h0 => ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext h0.symm))⟩⟩
  | snk =>
    simp only [thetaInc, multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨a', ha'⟩; have h1 := congrArg (fun p : ThetaLeg m => p.2.val) ha'; simpa using h1.symm,
      fun hL => ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hL])))⟩⟩
  | site a' k =>
    simp only [thetaInc, multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · have ha : a' = a := (congrArg Sigma.fst h).symm; subst ha
        exact ⟨rfl, Or.inl (by simpa using congrArg (fun p : ThetaLeg m => p.2.val) h)⟩
      · have ha : a' = a := (congrArg Sigma.fst h).symm; subst ha
        exact ⟨rfl, Or.inr (by simpa using congrArg (fun p : ThetaLeg m => p.2.val) h)⟩
    · rintro ⟨rfl, h | h⟩
      · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using h)))
      · right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using h)))

lemma mem_thetaInc_coreSite_iff (m : ℕ) (j : Fin (2 * (m + 1))) (l : ThetaLeg m) :
    l ∈ thetaInc m (coreSite m j) ↔
      l = coreLegMod m j.val ∨
      l = coreLegMod m (j.val + 1) ∨
      (j.val = m ∧ l = ⟨2, Fin.last m⟩) ∨
      (j.val = 2 * m + 1 ∧ l = ⟨2, 0⟩) := by
  rcases l with ⟨a, r⟩
  have hModJ : j.val % (2 * (m + 1)) = j.val := Nat.mod_eq_of_lt j.isLt
  unfold coreSite
  split_ifs with h1 h2 h3
  · rw [mem_thetaInc_iff]
    have hMod1 : (j.val + 1) % (2 * (m + 1)) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hL0 : coreLegMod m j.val = ⟨0, ⟨j.val, by dsimp only; omega⟩⟩ := by
      simp only [coreLegMod, hModJ, coreLeg, show j.val < m + 1 by omega, ↓reduceDIte]
    have hL1 : coreLegMod m (j.val + 1) = ⟨0, ⟨j.val + 1, by dsimp only; omega⟩⟩ := by
      simp only [coreLegMod, hMod1, coreLeg, show j.val + 1 < m + 1 by omega, ↓reduceDIte]
    rw [hL0, hL1]
    constructor
    · rintro ⟨rfl, hr | hr⟩
      · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
      · right; left; exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
    · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩)
      · cases h; exact ⟨rfl, Or.inl rfl⟩
      · cases h; exact ⟨rfl, Or.inr rfl⟩
      · omega
      · omega
  · rw [mem_thetaInc_iff]
    have hMod1 : (j.val + 1) % (2 * (m + 1)) = m + 1 := by
      rw [h2]; exact Nat.mod_eq_of_lt (by omega)
    have hL0 : coreLegMod m j.val = ⟨0, Fin.last m⟩ := by
      simp only [coreLegMod, hModJ, coreLeg, show j.val < m + 1 by omega, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [h2])))
    have hL1 : coreLegMod m (j.val + 1) = ⟨1, Fin.last m⟩ := by
      simp only [coreLegMod, hMod1, coreLeg, show ¬ (m + 1 < m + 1) by omega, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp; omega)))
    rw [hL0, hL1]
    constructor
    · intro hr
      fin_cases a
      · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hr])))
      · right; left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hr])))
      · right; right; left; exact ⟨h2, Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hr])))⟩
    · rintro (h | h | ⟨_, h⟩ | ⟨h, _⟩)
      · cases h; simp
      · cases h; simp
      · cases h; simp
      · omega
  · rw [mem_thetaInc_iff]
    have hMod1 : (j.val + 1) % (2 * (m + 1)) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hL0 : coreLegMod m j.val = ⟨1, ⟨2 * m + 1 - j.val, by dsimp only; omega⟩⟩ := by
      simp only [coreLegMod, hModJ, coreLeg, show ¬ (j.val < m + 1) by omega, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    have hL1 : coreLegMod m (j.val + 1) = ⟨1, ⟨2 * m - j.val, by dsimp only; omega⟩⟩ := by
      simp only [coreLegMod, hMod1, coreLeg, show ¬ (j.val + 1 < m + 1) by omega, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    rw [hL0, hL1]
    constructor
    · rintro ⟨rfl, hr | hr⟩
      · right; left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using hr)))
      · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp at hr ⊢; omega)))
    · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩)
      · cases h; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
      · cases h; exact ⟨rfl, Or.inl rfl⟩
      · omega
      · omega
  · rw [mem_thetaInc_iff]
    have hjEq : j.val = 2 * m + 1 := by omega
    have hMod1 : (j.val + 1) % (2 * (m + 1)) = 0 := by rw [hjEq]; exact Nat.mod_self _
    have hL0 : coreLegMod m j.val = ⟨1, 0⟩ := by
      simp only [coreLegMod, hModJ, coreLeg, show ¬ (j.val < m + 1) by omega, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    have hL1 : coreLegMod m (j.val + 1) = ⟨0, 0⟩ := by
      simp only [coreLegMod, hMod1, coreLeg, show 0 < m + 1 by omega, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    rw [hL0, hL1]
    constructor
    · intro hr
      fin_cases a
      · right; left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hr])))
      · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hr])))
      · right; right; right; exact ⟨hjEq, Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hr])))⟩
    · rintro (h | h | ⟨h, _⟩ | ⟨_, h⟩)
      · cases h; simp
      · cases h; simp
      · omega
      · cases h; simp

lemma mem_thetaInc_coreSiteMod_iff (m n : ℕ) (l : ThetaLeg m) :
    l ∈ thetaInc m (coreSiteMod m n) ↔
      l = coreLegMod m n ∨
      l = coreLegMod m (n + 1) ∨
      (n % (2 * (m + 1)) = m ∧ l = ⟨2, Fin.last m⟩) ∨
      (n % (2 * (m + 1)) = 2 * m + 1 ∧ l = ⟨2, 0⟩) := by
  have h := mem_thetaInc_coreSite_iff m ⟨n % (2 * (m + 1)), Nat.mod_lt n (by omega)⟩ l
  have h1 : coreLegMod m (n % (2 * (m + 1))) = coreLegMod m n := by
    simp [coreLegMod]
  have h2 : coreLegMod m (n % (2 * (m + 1)) + 1) = coreLegMod m (n + 1) := by
    simp only [coreLegMod]
    congr 1; exact Fin.ext (add_mod_mod_left n 1 (2 * (m + 1)))
  simpa only [coreSiteMod, h1, h2] using h

lemma arcSites_zero (m s : ℕ) : arcSites m s 0 = ∅ := by simp [arcSites]

lemma arcSites_succ (m s d : ℕ) :
    arcSites m s (d + 1) = insert (coreSiteMod m (s + d)) (arcSites m s d) := by
  simp only [arcSites, Finset.range_add_one, Finset.image_insert]

lemma coreSiteMod_notMem_arcSites (m s d : ℕ) (hd : d < 2 * (m + 1)) :
    coreSiteMod m (s + d) ∉ arcSites m s d := by
  simp only [arcSites, Finset.mem_image, Finset.mem_range]
  rintro ⟨r, hr, hEq⟩
  rw [coreSiteMod_eq_iff] at hEq
  have hEq' := mod_add_cancel (by omega) hd hEq
  omega

lemma boundaryLegs_spectatorSites {m : ℕ} (hm : 1 ≤ m) :
    boundaryLegs (thetaInc m) (spectatorSites m) = {⟨2, 0⟩, ⟨2, Fin.last m⟩} := by
  ext ⟨a, r⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, mem_thetaInc_iff]
  constructor
  · rintro ⟨⟨e₁, he₁, h1⟩, ⟨e₂, he₂, h2⟩⟩
    rcases Finset.mem_image.mp he₁ with ⟨k₁, _, rfl⟩
    rcases h1 with ⟨rfl, _⟩
    cases e₂ with
    | src => left; exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
    | snk => right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [h2])))
    | site a₂ k₂ =>
      rcases h2 with ⟨rfl, _⟩
      exact absurd (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, rfl⟩) he₂
  · rintro (hEq | hEq) <;> cases hEq
    · refine ⟨⟨.site 2 ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, rfl, Or.inl rfl⟩,
        ⟨.src, ?_, rfl⟩⟩
      simp [spectatorSites]
    · refine ⟨⟨.site 2 ⟨m - 1, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, rfl,
        Or.inr (by dsimp; omega)⟩, ⟨.snk, ?_, by simp⟩⟩
      simp [spectatorSites]

lemma mem_biUnion_arcSites_iff (m s d : ℕ) (hd : 1 ≤ d) (l : ThetaLeg m) :
    l ∈ (arcSites m s d).biUnion (thetaInc m) ↔
      (∃ r ≤ d, l = coreLegMod m (s + r)) ∨
      (.snk ∈ arcSites m s d ∧ l = ⟨2, Fin.last m⟩) ∨
      (.src ∈ arcSites m s d ∧ l = ⟨2, 0⟩) := by
  simp only [Finset.mem_biUnion, arcSites, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨e, ⟨r, hr, rfl⟩, hl⟩
    rw [mem_thetaInc_coreSiteMod_iff] at hl
    rcases hl with rfl | rfl | ⟨hM, rfl⟩ | ⟨hS, rfl⟩
    · exact Or.inl ⟨r, by omega, rfl⟩
    · exact Or.inl ⟨r + 1, by omega, by simp [Nat.add_assoc]⟩
    · exact Or.inr (Or.inl ⟨⟨r, hr, (coreSiteMod_eq_snk_iff m _).mpr hM⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨r, hr, (coreSiteMod_eq_src_iff m _).mpr hS⟩, rfl⟩)
  · rintro (⟨r, hr, rfl⟩ | ⟨⟨r, hr, hSnk⟩, rfl⟩ | ⟨⟨r, hr, hSrc⟩, rfl⟩)
    · by_cases hlt : r < d
      · exact ⟨coreSiteMod m (s + r), ⟨r, hlt, rfl⟩,
          (mem_thetaInc_coreSiteMod_iff m (s + r) _).mpr (Or.inl rfl)⟩
      · have hrEq : r = d := by omega
        rw [hrEq]
        refine ⟨coreSiteMod m (s + (d - 1)), ⟨d - 1, by omega, rfl⟩,
          (mem_thetaInc_coreSiteMod_iff m (s + (d - 1)) _).mpr (Or.inr (Or.inl ?_))⟩
        congr 1; omega
    · refine ⟨coreSiteMod m (s + r), ⟨r, hr, rfl⟩,
        (mem_thetaInc_coreSiteMod_iff m (s + r) _).mpr (Or.inr (Or.inr (Or.inl ⟨?_, rfl⟩)))⟩
      exact (coreSiteMod_eq_snk_iff m _).mp hSnk
    · refine ⟨coreSiteMod m (s + r), ⟨r, hr, rfl⟩,
        (mem_thetaInc_coreSiteMod_iff m (s + r) _).mpr (Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩)))⟩
      exact (coreSiteMod_eq_src_iff m _).mp hSrc

lemma boundaryLegs_arcSites {m s d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hd2 : d < 2 * (m + 1)) :
    boundaryLegs (thetaInc m) (arcSites m s d) = arcOpen m s d := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, arcOpen,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hCoreSiteMem : ∀ n : ℕ, coreSiteMod m n ∈ arcSites m s d ↔
      ∃ r < d, n % (2 * (m + 1)) = (s + r) % (2 * (m + 1)) := by
    intro n
    simp only [arcSites, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, hEq⟩; exact ⟨r, hr, ((coreSiteMod_eq_iff m _ _).mp hEq).symm⟩
    · rintro ⟨r, hr, hEq⟩; exact ⟨r, hr, (coreSiteMod_eq_iff m _ _).mpr hEq.symm⟩
  constructor
  · rintro ⟨hIn, ⟨e₂, he₂, hle₂⟩⟩
    have hIn' := (mem_biUnion_arcSites_iff m s d hd1 l).mp (Finset.mem_biUnion.mpr hIn)
    rcases hIn' with ⟨r, hr, rfl⟩ | ⟨hSnk, rfl⟩ | ⟨hSrc, rfl⟩
    · by_cases hr0 : r = 0
      · subst hr0; left; left; left; simp
      · by_cases hrd : r = d
        · subst hrd; left; left; right; rfl
        · exfalso
          -- `0 < r < d`: any site `e₂` incident to `coreLegMod m (s + r)` must be `coreSiteMod m (s + r - 1)` or `coreSiteMod m (s + r)`, both in `arcSites`!
          have hNotArm2 : (coreLegMod m (s + r)).1 ≠ 2 := coreLegMod_fst_ne_two m _
          have hSiteIsCore : ∃ j : Fin (2 * (m + 1)), e₂ = coreSite m j := by
            cases e₂ with
            | src => exact ⟨⟨2 * m + 1, by omega⟩, by unfold coreSite; dsimp only; split_ifs <;> first | rfl | omega⟩
            | snk => exact ⟨⟨m, by omega⟩, by unfold coreSite; simp⟩
            | site a k =>
              match a with
              | ⟨0, _⟩ => exact ⟨⟨k.val, by omega⟩, by unfold coreSite; simp⟩
              | ⟨1, _⟩ =>
                exact ⟨⟨2 * m - k.val, by omega⟩, by
                  unfold coreSite; dsimp only
                  split_ifs with h1 h2 h3
                  · omega
                  · omega
                  · congr 1; exact Fin.ext (by dsimp; omega)
                  · omega⟩
              | ⟨2, _⟩ =>
                exfalso
                rcases hEq : coreLegMod m (s + r) with ⟨a', r'⟩
                rw [hEq, mem_thetaInc_iff] at hle₂
                exact hNotArm2 (by rw [hEq]; exact hle₂.1.symm)
          rcases hSiteIsCore with ⟨j, rfl⟩
          rw [mem_thetaInc_coreSite_iff] at hle₂
          rcases hle₂ with hL | hL | ⟨_, hL⟩ | ⟨_, hL⟩
          · rw [coreLegMod_eq_iff] at hL
            have hMem : coreSite m j ∈ arcSites m s d := by
              have hEq : coreSite m j = coreSiteMod m j.val := by
                simp only [coreSiteMod]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt j.isLt).symm
              rw [hEq, hCoreSiteMem]
              exact ⟨r, by omega, hL.symm⟩
            exact he₂ hMem
          · rw [coreLegMod_eq_iff] at hL
            have hMem : coreSite m j ∈ arcSites m s d := by
              have hEq : coreSite m j = coreSiteMod m j.val := by
                simp only [coreSiteMod]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt j.isLt).symm
              rw [hEq, hCoreSiteMem]
              refine ⟨r - 1, by omega, ?_⟩
              have h1 : (1 + (s + (r - 1)) % (2 * (m + 1))) % (2 * (m + 1)) =
                  (1 + j.val % (2 * (m + 1))) % (2 * (m + 1)) := by
                rw [Nat.add_comm 1 _, Nat.add_comm 1 _, add_mod_mod_left, add_mod_mod_left,
                  show s + (r - 1) + 1 = s + r by omega]
                exact hL
              exact (mod_add_cancel (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1).symm
            exact he₂ hMem
          · exact hNotArm2 (by rw [hL])
          · exact hNotArm2 (by rw [hL])
    · left; right; simp [hSnk]
    · right; simp [hSrc]
  · intro h
    have hIn : ∃ e ∈ arcSites m s d, l ∈ thetaInc m e := by
      apply Finset.mem_biUnion.mp
      rw [mem_biUnion_arcSites_iff m s d hd1 l]
      rcases h with ((rfl | rfl) | h) | h
      · exact Or.inl ⟨0, by omega, by simp⟩
      · exact Or.inl ⟨d, le_rfl, rfl⟩
      · split_ifs at h with hSnk
        · rw [Finset.mem_singleton] at h; exact Or.inr (Or.inl ⟨hSnk, h⟩)
        · exact absurd h (Finset.notMem_empty _)
      · split_ifs at h with hSrc
        · rw [Finset.mem_singleton] at h; exact Or.inr (Or.inr ⟨hSrc, h⟩)
        · exact absurd h (Finset.notMem_empty _)
    refine ⟨hIn, ?_⟩
    rcases h with ((rfl | rfl) | h) | h
    · refine ⟨coreSiteMod m (s + (2 * (m + 1) - 1)), ?_, ?_⟩
      · rw [hCoreSiteMem]; rintro ⟨r, hr, hEq⟩
        have hEq' := mod_add_cancel (by omega) (by omega) hEq
        omega
      · rw [mem_thetaInc_coreSiteMod_iff]
        right; left
        rw [coreLegMod_eq_iff]
        rw [show s + (2 * (m + 1) - 1) + 1 = s + 2 * (m + 1) by omega, Nat.add_mod_right]
    · refine ⟨coreSiteMod m (s + d), coreSiteMod_notMem_arcSites m s d hd2, ?_⟩
      rw [mem_thetaInc_coreSiteMod_iff]; left; rfl
    · split_ifs at h with hSnk
      · rw [Finset.mem_singleton] at h; subst h
        refine ⟨.site 2 ⟨m - 1, by omega⟩, ?_, ?_⟩
        · simp only [arcSites, Finset.mem_image, Finset.mem_range]
          rintro ⟨r, _, hEq⟩; exact coreSite_ne_spec m _ _ hEq
        · rw [mem_thetaInc_iff]; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
      · exact absurd h (Finset.notMem_empty _)
    · split_ifs at h with hSrc
      · rw [Finset.mem_singleton] at h; subst h
        refine ⟨.site 2 ⟨0, by omega⟩, ?_, ?_⟩
        · simp only [arcSites, Finset.mem_image, Finset.mem_range]
          rintro ⟨r, _, hEq⟩; exact coreSite_ne_spec m _ _ hEq
        · rw [mem_thetaInc_iff]; exact ⟨rfl, Or.inl rfl⟩
      · exact absurd h (Finset.notMem_empty _)

/-! ### Sliced Core-Cycle Matrices, Spectator Matrix, & Exact Contraction Identities -/

section ContractionIdentities

variable {K : Type} [Field K] {m : ℕ}
variable {Dom : ThetaLeg m → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]

/-- Single-site sliced core matrix `coreMatMod T a b n : Matrix (Dom (coreLegMod m (n + 1))) (Dom (coreLegMod m n)) K`,
fixing spectator hub endpoints `a : Dom ⟨2, 0⟩` and `b : Dom ⟨2, Fin.last m⟩`. -/
noncomputable def coreMatMod
    (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (n : ℕ) :
    Matrix (Dom (coreLegMod m (n + 1))) (Dom (coreLegMod m n)) K :=
  fun xOut xIn =>
    T (coreSiteMod m n) (fun l =>
      if h1 : l.1 = coreLegMod m (n + 1) then h1.symm ▸ xOut
      else if h2 : l.1 = coreLegMod m n then h2.symm ▸ xIn
      else if h3 : l.1 = ⟨2, 0⟩ then h3.symm ▸ a
      else
        have h4 : l.1 = ⟨2, Fin.last m⟩ := by
          have hl := (mem_thetaInc_coreSiteMod_iff m n l.1).mp l.2
          rcases hl with h | h | ⟨_, h⟩ | ⟨_, h⟩
          · exact absurd h h2
          · exact absurd h h1
          · exact h
          · exact absurd h h3
        h4.symm ▸ b)

private lemma coreLegMod_ne_succ (m n : ℕ) : coreLegMod m n ≠ coreLegMod m (n + 1) := by
  intro h
  have h1 : (n + 0) % (2 * (m + 1)) = (n + 1) % (2 * (m + 1)) := by
    simpa using (coreLegMod_eq_iff m n (n + 1)).mp h
  have h01 := mod_add_cancel (by omega) (by omega) h1
  omega

omit [Field K] [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] in
private lemma coreMatMod_eq_eval (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (n : ℕ)
    (x : LegAssign Dom (thetaInc m (coreSiteMod m n)))
    (ha : ∀ h : (⟨2, 0⟩ : ThetaLeg m) ∈ thetaInc m (coreSiteMod m n), x ⟨⟨2, 0⟩, h⟩ = a)
    (hb : ∀ h : (⟨2, Fin.last m⟩ : ThetaLeg m) ∈ thetaInc m (coreSiteMod m n), x ⟨⟨2, Fin.last m⟩, h⟩ = b) :
    T (coreSiteMod m n) x =
      coreMatMod T a b n
        (x ⟨coreLegMod m (n + 1), (mem_thetaInc_coreSiteMod_iff m n _).mpr (Or.inr (Or.inl rfl))⟩)
        (x ⟨coreLegMod m n, (mem_thetaInc_coreSiteMod_iff m n _).mpr (Or.inl rfl)⟩) := by
  unfold coreMatMod
  refine congrArg (T (coreSiteMod m n)) (funext fun ⟨l, hl⟩ => ?_)
  dsimp only
  by_cases h1 : l = coreLegMod m (n + 1)
  · subst h1; simp
  · by_cases h2 : l = coreLegMod m n
    · subst h2; simp [h1]
    · by_cases h3 : l = ⟨2, 0⟩
      · subst h3; simp [h1, h2, ha hl]
      · have h4 : l = ⟨2, Fin.last m⟩ := by
          rcases (mem_thetaInc_coreSiteMod_iff m n l).mp hl with h | h | ⟨_, h⟩ | ⟨_, h⟩
          · exact absurd h h2
          · exact absurd h h1
          · exact h
          · exact absurd h h3
        subst h4; simp [h1, h2, h3, hb hl]

/-- Oriented arc matrix product of `d` consecutive core sites starting at edge `s`. -/
noncomputable def arcProd
    (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (s : ℕ) :
    ∀ d : ℕ, Matrix (Dom (coreLegMod m (s + d))) (Dom (coreLegMod m s)) K
  | 0 => 1
  | d + 1 => coreMatMod T a b (s + d) * arcProd T a b s d

/-- Full cycle monodromy at base edge `s` with fixed spectator endpoints `(a, b)`. -/
noncomputable def monodromy
    (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (s : ℕ) :
    Matrix (Dom (coreLegMod m s)) (Dom (coreLegMod m s)) K :=
  fun xOut xIn => arcProd T a b s (2 * (m + 1)) ((coreLegMod_add_L m s).symm ▸ xOut) xIn

private lemma rec_symm_rec {α : Type} {D : α → Type} {u v : α} (h : u = v) (x : D v) :
    h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

private lemma rec_rec_symm {α : Type} {D : α → Type} {u v : α} (h : u = v) (x : D u) :
    h.symm ▸ (h ▸ x) = x := by
  subst h; rfl

private lemma rec_symm_eq_iff {α : Type} {D : α → Type} {u v : α} (h : u = v) (x y : D v) :
    (h.symm ▸ x = h.symm ▸ y) ↔ x = y := by
  subst h; rfl

omit [Field K] [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] in
private lemma coreMatMod_period (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (n₁ n₂ : ℕ)
    (hMod : n₁ % (2 * (m + 1)) = n₂ % (2 * (m + 1)))
    (h0 : coreLegMod m n₁ = coreLegMod m n₂)
    (h1 : coreLegMod m (n₁ + 1) = coreLegMod m (n₂ + 1))
    (yOut : Dom (coreLegMod m (n₂ + 1))) (yIn : Dom (coreLegMod m n₂)) :
    coreMatMod T a b n₁ (h1.symm ▸ yOut) (h0.symm ▸ yIn) = coreMatMod T a b n₂ yOut yIn := by
  have hS : coreSiteMod m n₁ = coreSiteMod m n₂ := (coreSiteMod_eq_iff m n₁ n₂).mpr hMod
  unfold coreMatMod
  have hT : ∀ (e₁ e₂ : ThetaSite m) (he : e₁ = e₂)
      (f₁ : LegAssign Dom (thetaInc m e₁)) (f₂ : LegAssign Dom (thetaInc m e₂)),
      (∀ l (hl₁ : l ∈ thetaInc m e₁) (hl₂ : l ∈ thetaInc m e₂), f₁ ⟨l, hl₁⟩ = f₂ ⟨l, hl₂⟩) →
      T e₁ f₁ = T e₂ f₂ := by
    intro e₁ e₂ he f₁ f₂ hf; subst he; exact congrArg (T e₁) (funext fun l => hf l.1 l.2 l.2)
  apply hT _ _ hS
  intro l _ _
  dsimp only
  by_cases hb1 : l = coreLegMod m (n₂ + 1)
  · subst hb1; simp only [h1.symm, ↓reduceDIte]; exact rec_symm_rec h1 yOut
  · have ha1 : l ≠ coreLegMod m (n₁ + 1) := fun h => hb1 (h.trans h1)
    simp only [ha1, hb1, ↓reduceDIte]
    by_cases hb2 : l = coreLegMod m n₂
    · subst hb2; simp only [h0.symm, ↓reduceDIte]; exact rec_symm_rec h0 yIn
    · have ha2 : l ≠ coreLegMod m n₁ := fun h => hb2 (h.trans h0)
      simp only [ha2, hb2, ↓reduceDIte]

private lemma equiv_cast_symm_eq_rec {α : Type} {D : α → Type} {u v : α} (h : u = v) (y : D v) :
    (Equiv.cast (congrArg D h)).symm y = h.symm ▸ y := by
  subst h; rfl

/-- Concatenation formula for oriented core arc products. -/
lemma arcProd_add (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (s d₁ d₂ : ℕ)
    (xOut : Dom (coreLegMod m (s + (d₁ + d₂)))) (xIn : Dom (coreLegMod m s)) :
    arcProd T a b s (d₁ + d₂) xOut xIn =
      (arcProd T a b (s + d₁) d₂ * arcProd T a b s d₁)
        ((show coreLegMod m (s + (d₁ + d₂)) = coreLegMod m ((s + d₁) + d₂) by rw [Nat.add_assoc]) ▸ xOut) xIn := by
  induction d₂ with
  | zero =>
    simp only [Nat.add_zero, arcProd, Matrix.one_mul]
  | succ d₂ ih =>
    have hAssoc : s + (d₁ + (d₂ + 1)) = s + d₁ + d₂ + 1 := by omega
    have hEq1 : coreLegMod m (s + (d₁ + d₂)) = coreLegMod m (s + d₁ + d₂) := by rw [Nat.add_assoc]
    have hEq2 : coreLegMod m (s + (d₁ + (d₂ + 1))) = coreLegMod m (s + d₁ + d₂ + 1) := by rw [hAssoc]
    change (coreMatMod T a b (s + (d₁ + d₂)) * arcProd T a b s (d₁ + d₂)) xOut xIn = _
    rw [Matrix.mul_apply, show arcProd T a b (s + d₁) (d₂ + 1) * arcProd T a b s d₁ =
      coreMatMod T a b (s + d₁ + d₂) * (arcProd T a b (s + d₁) d₂ * arcProd T a b s d₁) by
        simp only [arcProd, Matrix.mul_assoc], Matrix.mul_apply]
    let eCast : Dom (coreLegMod m (s + (d₁ + d₂))) ≃ Dom (coreLegMod m (s + d₁ + d₂)) :=
      Equiv.cast (congrArg Dom hEq1)
    rw [← Equiv.sum_comp eCast.symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hCastSymm : eCast.symm y = hEq1.symm ▸ y := equiv_cast_symm_eq_rec hEq1 y
    rw [hCastSymm, ih (hEq1.symm ▸ y)]
    have hRound : hEq1 ▸ (hEq1.symm ▸ y) = y := rec_symm_rec hEq1 y
    rw [hRound]
    congr 1
    have hPer := coreMatMod_period T a b (s + (d₁ + d₂)) (s + d₁ + d₂)
      (by rw [Nat.add_assoc]) hEq1 hEq2 (hEq2 ▸ xOut) y
    have hRound2 : hEq2.symm ▸ (hEq2 ▸ xOut) = xOut := rec_rec_symm hEq2 xOut
    rw [hRound2] at hPer
    exact hPer

/-- Periodicity of `arcProd` under shifting the starting edge by a multiple of `2 * (m + 1)`. -/
lemma arcProd_shift_mul_L (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (s p d : ℕ)
    (xOut : Dom (coreLegMod m (s + d))) (xIn : Dom (coreLegMod m s)) :
    arcProd T a b (s + p * (2 * (m + 1))) d
      ((show coreLegMod m (s + p * (2 * (m + 1)) + d) = coreLegMod m (s + d) by
        rw [show s + p * (2 * (m + 1)) + d = (s + d) + p * (2 * (m + 1)) by omega,
          coreLegMod_add_mul_L]).symm ▸ xOut)
      ((coreLegMod_add_mul_L m s p).symm ▸ xIn) =
      arcProd T a b s d xOut xIn := by
  induction d with
  | zero =>
    simp only [arcProd, Matrix.one_apply]
    have hIff := rec_symm_eq_iff (D := Dom) (coreLegMod_add_mul_L m s p) xOut xIn
    simp only [hIff]
  | succ d ih =>
    have hL0 : coreLegMod m (s + p * (2 * (m + 1)) + d) = coreLegMod m (s + d) := by
      rw [show s + p * (2 * (m + 1)) + d = (s + d) + p * (2 * (m + 1)) by omega, coreLegMod_add_mul_L]
    have hL1 : coreLegMod m (s + p * (2 * (m + 1)) + d + 1) = coreLegMod m (s + d + 1) := by
      rw [show s + p * (2 * (m + 1)) + d + 1 = (s + d + 1) + p * (2 * (m + 1)) by omega,
        coreLegMod_add_mul_L]
    simp only [arcProd, Matrix.mul_apply]
    let eCast : Dom (coreLegMod m (s + p * (2 * (m + 1)) + d)) ≃ Dom (coreLegMod m (s + d)) :=
      Equiv.cast (congrArg Dom hL0)
    rw [← Equiv.sum_comp eCast.symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hCastSymm : eCast.symm y = hL0.symm ▸ y := equiv_cast_symm_eq_rec hL0 y
    rw [hCastSymm, ih y]
    congr 1
    exact coreMatMod_period T a b (s + p * (2 * (m + 1)) + d) (s + d)
      (by rw [show s + p * (2 * (m + 1)) + d = (s + d) + p * (2 * (m + 1)) by omega,
            Nat.add_mul_mod_self_right])
      hL0 hL1 xOut y

/-- `arcProd` of `p` full turns equals the `p`-th power of `monodromy`! -/
lemma arcProd_mul_L (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (s p : ℕ)
    (xOut xIn : Dom (coreLegMod m s)) :
    arcProd T a b s (p * (2 * (m + 1))) ((coreLegMod_add_mul_L m s p).symm ▸ xOut) xIn =
      ((monodromy T a b s) ^ p) xOut xIn := by
  induction p generalizing xOut xIn with
  | zero =>
    have h0 : 0 * (2 * (m + 1)) = 0 := Nat.zero_mul _
    have hStep : ∀ (n : ℕ) (hn : n = 0) (heq : coreLegMod m (s + n) = coreLegMod m s),
        arcProd T a b s n (heq.symm ▸ xOut) xIn = (1 : Matrix _ _ K) xOut xIn := by
      intro n hn heq; subst hn; rfl
    rw [pow_zero]; exact hStep _ h0 (coreLegMod_add_mul_L m s 0)
  | succ p ih =>
    have hMul : (p + 1) * (2 * (m + 1)) = p * (2 * (m + 1)) + 2 * (m + 1) := by ring
    have hEq1 : coreLegMod m (s + (p + 1) * (2 * (m + 1))) = coreLegMod m s :=
      coreLegMod_add_mul_L m s (p + 1)
    have hEq2 : coreLegMod m (s + (p * (2 * (m + 1)) + 2 * (m + 1))) =
        coreLegMod m (s + p * (2 * (m + 1)) + 2 * (m + 1)) := by rw [Nat.add_assoc]
    have hEq3 : coreLegMod m (s + p * (2 * (m + 1))) = coreLegMod m s :=
      coreLegMod_add_mul_L m s p
    have hEq4 : coreLegMod m (s + p * (2 * (m + 1)) + 2 * (m + 1)) = coreLegMod m (s + 2 * (m + 1)) := by
      rw [show s + p * (2 * (m + 1)) + 2 * (m + 1) = (s + 2 * (m + 1)) + p * (2 * (m + 1)) by omega,
        coreLegMod_add_mul_L]
    have hCastStep : arcProd T a b s ((p + 1) * (2 * (m + 1))) (hEq1.symm ▸ xOut) xIn =
        arcProd T a b s (p * (2 * (m + 1)) + 2 * (m + 1))
          ((show coreLegMod m (s + (p * (2 * (m + 1)) + 2 * (m + 1))) = coreLegMod m s by
            rw [← hMul]; exact hEq1).symm ▸ xOut) xIn := by
      generalize_proofs hP; revert hP; rw [hMul]; intro _; rfl
    rw [hCastStep, arcProd_add T a b s (p * (2 * (m + 1))) (2 * (m + 1)), Matrix.mul_apply,
      pow_succ', Matrix.mul_apply]
    let eCast : Dom (coreLegMod m (s + p * (2 * (m + 1)))) ≃ Dom (coreLegMod m s) :=
      Equiv.cast (congrArg Dom hEq3)
    rw [← Equiv.sum_comp eCast.symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hCastSymm : eCast.symm y = hEq3.symm ▸ y := equiv_cast_symm_eq_rec hEq3 y
    rw [hCastSymm, ih y xIn]
    congr 1
    have hShift := arcProd_shift_mul_L T a b s p (2 * (m + 1)) ((coreLegMod_add_L m s).symm ▸ xOut) y
    have hCastOut : hEq2 ▸ ((show coreLegMod m (s + (p * (2 * (m + 1)) + 2 * (m + 1))) =
        coreLegMod m s by rw [← hMul]; exact hEq1).symm ▸ xOut) =
        hEq4.symm ▸ ((coreLegMod_add_L m s).symm ▸ xOut) := by
      have hL := coreLegMod_add_L m s
      have hP : coreLegMod m (s + (p * (2 * (m + 1)) + 2 * (m + 1))) = coreLegMod m s := by
        rw [← hMul]; exact hEq1
      have hTrans : ∀ {α : Type} {D : α → Type} {a b c d : α}
          (h1 : a = b) (h2 : a = c) (h3 : b = d) (h4 : d = c) (z : D c),
          h1 ▸ (h2.symm ▸ z) = h3.symm ▸ (h4.symm ▸ z) := by
        intro _ _ _ _ _ _ h1 h2 h3 h4 z; subst h1; subst h3; subst h4; rfl
      exact hTrans hEq2 hP hEq4 hL xOut
    rw [hCastOut]
    exact hShift

/-- Cyclic shift invariance of monodromy power traces across ANY two core edges `s₁, s₂`
(even when all core wire dimensions are arbitrary rectangular and all matrices are singular!). -/
lemma monodromy_pow_trace_eq (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) (s₁ s₂ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((monodromy T a b s₁) ^ n).trace = ((monodromy T a b s₂) ^ n).trace := by
  have hStep : ∀ s : ℕ, ((monodromy T a b s) ^ n).trace = ((monodromy T a b (s + 1)) ^ n).trace := by
    intro s
    let B : Matrix (Dom (coreLegMod m (s + 1))) (Dom (coreLegMod m s)) K := coreMatMod T a b s
    let A : Matrix (Dom (coreLegMod m s)) (Dom (coreLegMod m (s + 1))) K :=
      fun xOut y => arcProd T a b (s + 1) (2 * m + 1)
        ((show coreLegMod m (s + 1 + (2 * m + 1)) = coreLegMod m s by
          rw [show s + 1 + (2 * m + 1) = s + 2 * (m + 1) by omega, coreLegMod_add_L]).symm ▸ xOut) y
    have hAB : monodromy T a b s = A * B := by
      ext xOut xIn
      unfold monodromy
      have hL : 2 * (m + 1) = 1 + (2 * m + 1) := by omega
      have hStep1 : arcProd T a b s (2 * (m + 1)) ((coreLegMod_add_L m s).symm ▸ xOut) xIn =
          arcProd T a b s (1 + (2 * m + 1))
            ((show coreLegMod m (s + (1 + (2 * m + 1))) = coreLegMod m s by
              rw [← hL]; exact coreLegMod_add_L m s).symm ▸ xOut) xIn := by
        generalize_proofs hP; revert hP; rw [hL]; intro _; rfl
      rw [hStep1, arcProd_add T a b s 1 (2 * m + 1), Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hArc1 : arcProd T a b s 1 y xIn = B y xIn := by
        simp only [arcProd, Matrix.mul_one, B, Nat.add_zero]
      rw [hArc1]
      congr 1
      dsimp only [A]
      congr 1
      have hTrans : ∀ {α : Type} {D : α → Type} {u v w : α}
          (h1 : u = v) (h2 : u = w) (h3 : v = w) (z : D w),
          h1 ▸ (h2.symm ▸ z) = h3.symm ▸ z := by
        intro _ _ _ _ _ h1 h2 h3 z; subst h1; subst h3; rfl
      exact hTrans
        (show coreLegMod m (s + (1 + (2 * m + 1))) = coreLegMod m (s + 1 + (2 * m + 1)) by rw [Nat.add_assoc])
        (show coreLegMod m (s + (1 + (2 * m + 1))) = coreLegMod m s by rw [← hL]; exact coreLegMod_add_L m s)
        (show coreLegMod m (s + 1 + (2 * m + 1)) = coreLegMod m s by
          rw [show s + 1 + (2 * m + 1) = s + 2 * (m + 1) by omega, coreLegMod_add_L]) xOut
    have hBA : monodromy T a b (s + 1) = B * A := by
      ext xOut xIn
      unfold monodromy
      have hL : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hStep1 : arcProd T a b (s + 1) (2 * (m + 1)) ((coreLegMod_add_L m (s + 1)).symm ▸ xOut) xIn =
          arcProd T a b (s + 1) ((2 * m + 1) + 1)
            ((show coreLegMod m (s + 1 + ((2 * m + 1) + 1)) = coreLegMod m (s + 1) by
              rw [← hL]; exact coreLegMod_add_L m (s + 1)).symm ▸ xOut) xIn := by
        generalize_proofs hP; revert hP; rw [hL]; intro _; rfl
      rw [hStep1, show arcProd T a b (s + 1) ((2 * m + 1) + 1) =
        coreMatMod T a b (s + 1 + (2 * m + 1)) * arcProd T a b (s + 1) (2 * m + 1) from rfl,
        Matrix.mul_apply, Matrix.mul_apply]
      have hEq0 : coreLegMod m (s + 1 + (2 * m + 1)) = coreLegMod m s := by
        rw [show s + 1 + (2 * m + 1) = s + 2 * (m + 1) by omega, coreLegMod_add_L]
      have hEq1 : coreLegMod m (s + 1 + (2 * m + 1) + 1) = coreLegMod m (s + 1) := by
        rw [show s + 1 + (2 * m + 1) + 1 = (s + 1) + 2 * (m + 1) by omega, coreLegMod_add_L]
      let eCast : Dom (coreLegMod m (s + 1 + (2 * m + 1))) ≃ Dom (coreLegMod m s) :=
        Equiv.cast (congrArg Dom hEq0)
      rw [← Equiv.sum_comp eCast.symm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hCastSymm : eCast.symm y = hEq0.symm ▸ y := equiv_cast_symm_eq_rec hEq0 y
      rw [hCastSymm]
      have hPer := coreMatMod_period T a b (s + 1 + (2 * m + 1)) s
        (by rw [show s + 1 + (2 * m + 1) = s + 2 * (m + 1) by omega, Nat.add_mod_right])
        hEq0 hEq1 xOut y
      have hCastX : (show coreLegMod m (s + 1 + ((2 * m + 1) + 1)) = coreLegMod m (s + 1) by
          rw [← hL]; exact coreLegMod_add_L m (s + 1)).symm ▸ xOut = hEq1.symm ▸ xOut := rfl
      rw [hCastX, hPer]
    rw [hAB, hBA]
    exact trace_mul_pow_comm A B hn
  have hFrom0 : ∀ s : ℕ, ((monodromy T a b 0) ^ n).trace = ((monodromy T a b s) ^ n).trace := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => exact ih.trans (hStep s)
  exact (hFrom0 s₁).symm.trans (hFrom0 s₂)

/-- Exact contraction of any directed core arc `arcSites m s d` (`1 ≤ d < 2 * (m + 1)`). -/
lemma evalSubTNK_arcSites (hm : 1 ≤ m)
    (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩)
    (s : ℕ) :
    ∀ {d : ℕ} (_hd1 : 1 ≤ d) (_hd2 : d < 2 * (m + 1))
      (x : LegAssign Dom (arcOpen m s d))
      (_ha : ∀ h : (⟨2, 0⟩ : ThetaLeg m) ∈ arcOpen m s d, x ⟨⟨2, 0⟩, h⟩ = a)
      (_hb : ∀ h : (⟨2, Fin.last m⟩ : ThetaLeg m) ∈ arcOpen m s d, x ⟨⟨2, Fin.last m⟩, h⟩ = b),
      evalSubTNK (thetaInc m) T (arcSites m s d) (arcOpen m s d) x =
        arcProd T a b s d
          (x ⟨coreLegMod m (s + d), by simp [arcOpen]⟩)
          (x ⟨coreLegMod m s, by simp [arcOpen]⟩)
  | 0, hd1, _, _, _, _ => by omega
  | 1, _, _, x, ha, hb => by
    have hSet : arcSites m s 1 = {coreSiteMod m s} := by simp [arcSites]
    have hOpen : arcOpen m s 1 = thetaInc m (coreSiteMod m s) := by
      ext l
      simp only [arcOpen, hSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        mem_thetaInc_coreSiteMod_iff]
      constructor
      · rintro (((rfl | rfl) | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · split_ifs at h with hSnk
          · rw [Finset.mem_singleton] at h
            exact Or.inr (Or.inr (Or.inl ⟨(coreSiteMod_eq_snk_iff m s).mp hSnk.symm, h⟩))
          · exact absurd h (Finset.notMem_empty _)
        · split_ifs at h with hSrc
          · rw [Finset.mem_singleton] at h
            exact Or.inr (Or.inr (Or.inr ⟨(coreSiteMod_eq_src_iff m s).mp hSrc.symm, h⟩))
          · exact absurd h (Finset.notMem_empty _)
      · rintro (rfl | rfl | ⟨hSnk, rfl⟩ | ⟨hSrc, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · left; right
          have hS : MultiArmSite.snk = coreSiteMod m s := ((coreSiteMod_eq_snk_iff m s).mpr hSnk).symm
          simp [hS]
        · right
          have hS : MultiArmSite.src = coreSiteMod m s := ((coreSiteMod_eq_src_iff m s).mpr hSrc).symm
          simp [hS]
    rw [evalSubTNK_cast_open T _ hOpen x]
    have hEqS : evalSubTNK (thetaInc m) T (arcSites m s 1) (thetaInc m (coreSiteMod m s))
        (fun l => x ⟨l.1, by rw [hOpen]; exact l.2⟩) =
        evalSubTNK (thetaInc m) T {coreSiteMod m s} (thetaInc m (coreSiteMod m s))
        (fun l => x ⟨l.1, by rw [hOpen]; exact l.2⟩) := by rw [hSet]
    rw [hEqS, evalSubTNK_singleton_inc]
    rw [coreMatMod_eq_eval T a b s _ (fun h => ha (by rwa [hOpen])) (fun h => hb (by rwa [hOpen]))]
    simp only [arcProd, Nat.add_zero, Matrix.mul_one]
  | d + 2, _, hd2, x, ha, hb => by
    let d' := d + 1
    have hd'1 : 1 ≤ d' := by omega
    have hd'2 : d' < 2 * (m + 1) := by omega
    have hDisj : Disjoint (arcSites m s d') {coreSiteMod m (s + d')} :=
      Finset.disjoint_singleton_right.mpr (coreSiteMod_notMem_arcSites m s d' hd'2)
    have hUnion : arcSites m s (d' + 1) = arcSites m s d' ∪ {coreSiteMod m (s + d')} := by
      rw [arcSites_succ, Finset.union_singleton]
    have hNotMid : coreLegMod m (s + d') ∉ arcOpen m s (d' + 1) := by
      simp only [arcOpen, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rintro (((h1 | h2) | h3) | h4)
      · rw [coreLegMod_eq_iff] at h1
        have h1' : (s + d') % (2 * (m + 1)) = (s + 0) % (2 * (m + 1)) := by rwa [Nat.add_zero]
        have hEq := mod_add_cancel (by omega) (by omega) h1'
        omega
      · rw [coreLegMod_eq_iff] at h2
        have hEq := mod_add_cancel (by omega) (by omega) h2
        omega
      · split_ifs at h3
        · rw [Finset.mem_singleton] at h3; exact coreLegMod_ne_spec m _ _ h3
        · exact Finset.notMem_empty _ h3
      · split_ifs at h4
        · rw [Finset.mem_singleton] at h4; exact coreLegMod_ne_spec m _ _ h4
        · exact Finset.notMem_empty _ h4
    have hShared : ((arcSites m s d').biUnion (thetaInc m) ∩
        ({coreSiteMod m (s + d')} : Finset (ThetaSite m)).biUnion (thetaInc m)) \
        arcOpen m s (d' + 1) = {coreLegMod m (s + d')} := by
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.singleton_biUnion,
        Finset.mem_singleton, mem_biUnion_arcSites_iff m s d' hd'1, mem_thetaInc_coreSiteMod_iff]
      constructor
      · rintro ⟨⟨hA, hB⟩, hNotO⟩
        rcases hB with rfl | rfl | ⟨hSnk, rfl⟩ | ⟨hSrc, rfl⟩
        · rfl
        · exfalso; exact hNotO (by simp [arcOpen, Nat.add_assoc])
        · exfalso; apply hNotO
          have hMemSnk : .snk ∈ arcSites m s (d' + 1) := by
            rw [arcSites_succ]; exact Finset.mem_insert.mpr (Or.inl ((coreSiteMod_eq_snk_iff m _).mpr hSnk).symm)
          simp [arcOpen, hMemSnk]
        · exfalso; apply hNotO
          have hMemSrc : .src ∈ arcSites m s (d' + 1) := by
            rw [arcSites_succ]; exact Finset.mem_insert.mpr (Or.inl ((coreSiteMod_eq_src_iff m _).mpr hSrc).symm)
          simp [arcOpen, hMemSrc]
      · rintro rfl
        exact ⟨⟨Or.inl ⟨d', le_rfl, rfl⟩, Or.inl rfl⟩, hNotMid⟩
    have hOA : ((arcSites m s d').biUnion (thetaInc m) ∩ arcOpen m s (d' + 1)) ∪
        (((arcSites m s d').biUnion (thetaInc m) ∩
          ({coreSiteMod m (s + d')} : Finset (ThetaSite m)).biUnion (thetaInc m)) \
          arcOpen m s (d' + 1)) = arcOpen m s d' := by
      rw [hShared]
      ext l
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
        mem_biUnion_arcSites_iff m s d' hd'1, arcOpen, Finset.mem_insert]
      constructor
      · rintro (⟨hA, hO⟩ | rfl)
        · rcases hO with ((rfl | rfl) | h3) | h4
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exfalso
            rcases hA with ⟨r, hr, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩
            · rw [coreLegMod_eq_iff] at hEq
              have hEq' := mod_add_cancel (by omega) (by omega) hEq
              omega
            · exact coreLegMod_ne_spec m _ _ hEq
            · exact coreLegMod_ne_spec m _ _ hEq
          · split_ifs at h3 with hSnk'
            · rw [Finset.mem_singleton] at h3; subst h3
              rcases hA with ⟨r, _, hEq⟩ | ⟨hSnk, _⟩ | ⟨_, hEq⟩
              · exact absurd hEq.symm (coreLegMod_ne_spec m (s + r) _)
              · left; right; simp [hSnk]
              · have hv := congrArg (fun p : ThetaLeg m => p.2.val) hEq; simp at hv; omega
            · exact absurd h3 (Finset.notMem_empty _)
          · split_ifs at h4 with hSrc'
            · rw [Finset.mem_singleton] at h4; subst h4
              rcases hA with ⟨r, _, hEq⟩ | ⟨_, hEq⟩ | ⟨hSrc, _⟩
              · exact absurd hEq.symm (coreLegMod_ne_spec m (s + r) _)
              · have hv := congrArg (fun p : ThetaLeg m => p.2.val) hEq; simp at hv; omega
              · right; simp [hSrc]
            · exact absurd h4 (Finset.notMem_empty _)
        · exact Or.inl (Or.inl (Or.inr rfl))
      · rintro (((rfl | rfl) | h3) | h4)
        · left; exact ⟨Or.inl ⟨0, by omega, by simp⟩, Or.inl (Or.inl (Or.inl rfl))⟩
        · right; rfl
        · split_ifs at h3 with hSnk
          · rw [Finset.mem_singleton] at h3; subst h3
            have hSnk' : .snk ∈ arcSites m s (d' + 1) := by
              rw [arcSites_succ]; exact Finset.mem_insert_of_mem hSnk
            left; refine ⟨Or.inr (Or.inl ⟨hSnk, rfl⟩), Or.inl (Or.inr ?_)⟩; simp [hSnk']
          · exact absurd h3 (Finset.notMem_empty _)
        · split_ifs at h4 with hSrc
          · rw [Finset.mem_singleton] at h4; subst h4
            have hSrc' : .src ∈ arcSites m s (d' + 1) := by
              rw [arcSites_succ]; exact Finset.mem_insert_of_mem hSrc
            left; refine ⟨Or.inr (Or.inr ⟨hSrc, rfl⟩), Or.inr ?_⟩; simp [hSrc']
          · exact absurd h4 (Finset.notMem_empty _)
    have hOB : ((({coreSiteMod m (s + d')} : Finset (ThetaSite m)).biUnion (thetaInc m)) ∩
        arcOpen m s (d' + 1)) ∪
        (((arcSites m s d').biUnion (thetaInc m) ∩
          ({coreSiteMod m (s + d')} : Finset (ThetaSite m)).biUnion (thetaInc m)) \
          arcOpen m s (d' + 1)) = thetaInc m (coreSiteMod m (s + d')) := by
      rw [hShared]
      ext l
      simp only [Finset.mem_union, Finset.mem_inter, Finset.singleton_biUnion,
        Finset.mem_singleton, mem_thetaInc_coreSiteMod_iff]
      constructor
      · rintro (⟨hB, _⟩ | rfl)
        · exact hB
        · exact Or.inl rfl
      · rintro (rfl | rfl | ⟨hSnk, rfl⟩ | ⟨hSrc, rfl⟩)
        · right; rfl
        · left; exact ⟨Or.inr (Or.inl rfl), by simp [arcOpen, Nat.add_assoc]⟩
        · left
          have hSnk' : .snk ∈ arcSites m s (d' + 1) := by
            rw [arcSites_succ]
            exact Finset.mem_insert.mpr (Or.inl ((coreSiteMod_eq_snk_iff m _).mpr hSnk).symm)
          exact ⟨Or.inr (Or.inr (Or.inl ⟨hSnk, rfl⟩)), by simp [arcOpen, hSnk']⟩
        · left
          have hSrc' : .src ∈ arcSites m s (d' + 1) := by
            rw [arcSites_succ]
            exact Finset.mem_insert.mpr (Or.inl ((coreSiteMod_eq_src_iff m _).mpr hSrc).symm)
          exact ⟨Or.inr (Or.inr (Or.inr ⟨hSrc, rfl⟩)), by simp [arcOpen, hSrc']⟩
    have hGlue := evalSubTNK_glue_disjoint (inc := thetaInc m) T
      (arcSites m s d') {coreSiteMod m (s + d')} hDisj (arcOpen m s (d' + 1)) x
    dsimp only at hGlue
    have hEqU : evalSubTNK (thetaInc m) T (arcSites m s (d' + 1)) (arcOpen m s (d' + 1)) x =
        evalSubTNK (thetaInc m) T (arcSites m s d' ∪ {coreSiteMod m (s + d')}) (arcOpen m s (d' + 1)) x := by
      rw [hUnion]
    rw [hEqU, hGlue]
    let eSing : Dom (coreLegMod m (s + d')) ≃
        LegAssign Dom (((arcSites m s d').biUnion (thetaInc m) ∩
          ({coreSiteMod m (s + d')} : Finset (ThetaSite m)).biUnion (thetaInc m)) \
          arcOpen m s (d' + 1)) :=
      { toFun := fun y l => (show l.1 = coreLegMod m (s + d') from
          Finset.mem_singleton.mp (hShared ▸ l.2)).symm ▸ y
        invFun := fun f => f ⟨coreLegMod m (s + d'), hShared ▸ Finset.mem_singleton_self _⟩
        left_inv := fun y => by simp
        right_inv := fun f => funext fun ⟨l, hl⟩ => by
          have hlEq : l = coreLegMod m (s + d') := Finset.mem_singleton.mp (hShared ▸ hl)
          subst hlEq; rfl }
    rw [← Equiv.sum_comp eSing]
    change ∑ y : Dom (coreLegMod m (s + d')), _ =
      (coreMatMod T a b (s + d') * arcProd T a b s d') _ _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [evalSubTNK_cast_open T (arcSites m s d') hOA,
      evalSubTNK_cast_open T {coreSiteMod m (s + d')} hOB,
      evalSubTNK_singleton_inc]
    rw [evalSubTNK_arcSites hm T a b s hd'1 hd'2 _
      (fun h => by
        have hMem : (⟨2, 0⟩ : ThetaLeg m) ∈ arcOpen m s (d' + 1) := by
          simp only [arcOpen, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with ((h1 | h2) | h3) | h4
          · exact absurd h1.symm (coreLegMod_ne_spec m _ _)
          · exact absurd h2.symm (coreLegMod_ne_spec m _ _)
          · split_ifs at h3
            · rw [Finset.mem_singleton] at h3
              have hv := congrArg (fun p : ThetaLeg m => p.2.val) h3; simp at hv; omega
            · exact absurd h3 (Finset.notMem_empty _)
          · split_ifs at h4 with hSrc
            · right; have hSrc' : .src ∈ arcSites m s (d' + 1) := by
                rw [arcSites_succ]; exact Finset.mem_insert_of_mem hSrc
              simp [hSrc']
            · exact absurd h4 (Finset.notMem_empty _)
        simp only [hMem, ↓reduceDIte]; exact ha hMem)
      (fun h => by
        have hMem : (⟨2, Fin.last m⟩ : ThetaLeg m) ∈ arcOpen m s (d' + 1) := by
          simp only [arcOpen, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with ((h1 | h2) | h3) | h4
          · exact absurd h1.symm (coreLegMod_ne_spec m _ _)
          · exact absurd h2.symm (coreLegMod_ne_spec m _ _)
          · split_ifs at h3 with hSnk
            · left; right; have hSnk' : .snk ∈ arcSites m s (d' + 1) := by
                rw [arcSites_succ]; exact Finset.mem_insert_of_mem hSnk
              simp [hSnk']
            · exact absurd h3 (Finset.notMem_empty _)
          · split_ifs at h4
            · rw [Finset.mem_singleton] at h4
              have hv := congrArg (fun p : ThetaLeg m => p.2.val) h4; simp at hv; omega
            · exact absurd h4 (Finset.notMem_empty _)
        simp only [hMem, ↓reduceDIte]; exact hb hMem)]
    rw [coreMatMod_eq_eval T a b (s + d') _
      (fun h => by
        have hMem : (⟨2, 0⟩ : ThetaLeg m) ∈ arcOpen m s (d' + 1) := by
          have h1 := (mem_thetaInc_coreSiteMod_iff m (s + d') ⟨2, 0⟩).mp h
          rcases h1 with h1 | h1 | ⟨_, h1⟩ | ⟨hSrc, _⟩
          · exact absurd h1.symm (coreLegMod_ne_spec m _ _)
          · exact absurd h1.symm (coreLegMod_ne_spec m _ _)
          · have hv := congrArg (fun p : ThetaLeg m => p.2.val) h1; simp at hv; omega
          · have hSrc' : .src ∈ arcSites m s (d' + 1) := by
              rw [arcSites_succ]
              exact Finset.mem_insert.mpr (Or.inl ((coreSiteMod_eq_src_iff m _).mpr hSrc).symm)
            simp [arcOpen, hSrc']
        simp only [hMem, ↓reduceDIte]; exact ha hMem)
      (fun h => by
        have hMem : (⟨2, Fin.last m⟩ : ThetaLeg m) ∈ arcOpen m s (d' + 1) := by
          have h1 := (mem_thetaInc_coreSiteMod_iff m (s + d') ⟨2, Fin.last m⟩).mp h
          rcases h1 with h1 | h1 | ⟨hSnk, _⟩ | ⟨_, h1⟩
          · exact absurd h1.symm (coreLegMod_ne_spec m _ _)
          · exact absurd h1.symm (coreLegMod_ne_spec m _ _)
          · have hSnk' : .snk ∈ arcSites m s (d' + 1) := by
              rw [arcSites_succ]
              exact Finset.mem_insert.mpr (Or.inl ((coreSiteMod_eq_snk_iff m _).mpr hSnk).symm)
            simp [arcOpen, hSnk']
          · have hv := congrArg (fun p : ThetaLeg m => p.2.val) h1; simp at hv; omega
        simp only [hMem, ↓reduceDIte]; exact hb hMem)]
    have hMemS : coreLegMod m s ∈ arcOpen m s (d' + 1) := by simp [arcOpen]
    have hMemEnd : coreLegMod m (s + d' + 1) ∈ arcOpen m s (d' + 1) := by
      simp [arcOpen, Nat.add_assoc]
    simp only [hNotMid, hMemS, hMemEnd, ↓reduceDIte, eSing]
    rw [mul_comm]
    rfl

/-- Spectator-arm rectangular path matrix `W : Matrix (Dom ⟨2, Fin.last m⟩) (Dom ⟨2, 0⟩) K`. -/
noncomputable def spectatorMat
    (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e)) :
    Matrix (Dom ⟨2, Fin.last m⟩) (Dom ⟨2, 0⟩) K :=
  fun b a =>
    evalSubTNK (thetaInc m) T (spectatorSites m) {⟨2, 0⟩, ⟨2, Fin.last m⟩} (fun l =>
      if h : l.1 = ⟨2, 0⟩ then h.symm ▸ a
      else
        have h2 : l.1 = ⟨2, Fin.last m⟩ :=
          (Finset.mem_insert.mp l.2).resolve_left h |> Finset.mem_singleton.mp
        h2.symm ▸ b)

/-- Helper: contracting all `2 * (m + 1)` core sites with fixed spectator endpoints `(a, b)`
yields `(monodromy T a b 0).trace`. -/
private lemma evalSubTNK_coreAll_eq_trace (hm : 1 ≤ m)
    (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩) :
    evalSubTNK (thetaInc m) T (arcSites m 0 (2 * (m + 1))) {⟨2, 0⟩, ⟨2, Fin.last m⟩}
      (fun l =>
        if h : l.1 = ⟨2, 0⟩ then h.symm ▸ a
        else (show l.1 = ⟨2, Fin.last m⟩ from
          (Finset.mem_insert.mp l.2).resolve_left h |> Finset.mem_singleton.mp).symm ▸ b) =
      (monodromy T a b 0).trace := by
  let O2 : Finset (ThetaLeg m) := {⟨2, 0⟩, ⟨2, Fin.last m⟩}
  let x2 : LegAssign Dom O2 := fun l =>
    if h : l.1 = ⟨2, 0⟩ then h.symm ▸ a
    else (show l.1 = ⟨2, Fin.last m⟩ from
      (Finset.mem_insert.mp l.2).resolve_left h |> Finset.mem_singleton.mp).symm ▸ b
  have hNeSpec : (⟨2, 0⟩ : ThetaLeg m) ≠ ⟨2, Fin.last m⟩ := by
    intro h; have hv := congrArg (fun p : ThetaLeg m => p.2.val) h; simp at hv; omega
  have hDisj2 : Disjoint (arcSites m 0 (2 * m + 1)) {coreSiteMod m (0 + (2 * m + 1))} :=
    Finset.disjoint_singleton_right.mpr (coreSiteMod_notMem_arcSites m 0 (2 * m + 1) (by omega))
  have hUnion2 : arcSites m 0 (2 * (m + 1)) =
      arcSites m 0 (2 * m + 1) ∪ {coreSiteMod m (0 + (2 * m + 1))} := by
    change arcSites m 0 (2 * m + 1 + 1) = _
    rw [arcSites_succ, Finset.union_singleton]
  have hSrcNotIn : .src ∉ arcSites m 0 (2 * m + 1) := by
    simp only [arcSites, Finset.mem_image, Finset.mem_range]
    rintro ⟨r, hr, hEq⟩
    have h1 := (coreSiteMod_eq_src_iff m _).mp hEq
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hSnkIn : .snk ∈ arcSites m 0 (2 * m + 1) := by
    simp only [arcSites, Finset.mem_image, Finset.mem_range]
    exact ⟨m, by omega, (coreSiteMod_eq_snk_iff m _).mpr (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))⟩
  have hShared2 : ((arcSites m 0 (2 * m + 1)).biUnion (thetaInc m) ∩
      ({coreSiteMod m (0 + (2 * m + 1))} : Finset (ThetaSite m)).biUnion (thetaInc m)) \ O2 =
      {coreLegMod m 0, coreLegMod m (0 + (2 * m + 1))} := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.singleton_biUnion,
      Finset.mem_insert, Finset.mem_singleton, O2,
      mem_biUnion_arcSites_iff m 0 (2 * m + 1) (by omega), mem_thetaInc_coreSiteMod_iff]
    constructor
    · rintro ⟨⟨_, hB⟩, hNotO⟩
      rcases hB with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · right; rfl
      · left; exact coreLegMod_add_L m 0
      · exfalso; exact hNotO (Or.inr rfl)
      · exfalso; exact hNotO (Or.inl rfl)
    · rintro (rfl | rfl)
      · refine ⟨⟨Or.inl ⟨0, by omega, rfl⟩, Or.inr (Or.inl (coreLegMod_add_L m 0).symm)⟩, ?_⟩
        rintro (h | h) <;> exact coreLegMod_ne_spec m 0 _ h
      · refine ⟨⟨Or.inl ⟨2 * m + 1, le_rfl, rfl⟩, Or.inl rfl⟩, ?_⟩
        rintro (h | h) <;> exact coreLegMod_ne_spec m (0 + (2 * m + 1)) _ h
  have hOA2 : ((arcSites m 0 (2 * m + 1)).biUnion (thetaInc m) ∩ O2) ∪
      (((arcSites m 0 (2 * m + 1)).biUnion (thetaInc m) ∩
        ({coreSiteMod m (0 + (2 * m + 1))} : Finset (ThetaSite m)).biUnion (thetaInc m)) \ O2) =
      arcOpen m 0 (2 * m + 1) := by
    rw [hShared2]
    ext l
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      O2, arcOpen, hSnkIn, hSrcNotIn, ↓reduceIte, Finset.union_empty,
      mem_biUnion_arcSites_iff m 0 (2 * m + 1) (by omega)]
    constructor
    · rintro (⟨hA, rfl | rfl⟩ | (rfl | rfl))
      · exfalso
        rcases hA with ⟨r, _, hEq⟩ | ⟨_, hEq⟩ | ⟨hSrc, _⟩
        · exact coreLegMod_ne_spec m _ _ hEq.symm
        · exact hNeSpec hEq
        · exact hSrc
      · right; rfl
      · left; left; rfl
      · left; right; rfl
    · rintro ((rfl | rfl) | rfl)
      · right; left; rfl
      · right; right; rfl
      · left; exact ⟨Or.inr (Or.inl ⟨trivial, rfl⟩), Or.inr rfl⟩
  have hOB2 : ((({coreSiteMod m (0 + (2 * m + 1))} : Finset (ThetaSite m)).biUnion (thetaInc m)) ∩ O2) ∪
      (((arcSites m 0 (2 * m + 1)).biUnion (thetaInc m) ∩
        ({coreSiteMod m (0 + (2 * m + 1))} : Finset (ThetaSite m)).biUnion (thetaInc m)) \ O2) =
      thetaInc m (coreSiteMod m (0 + (2 * m + 1))) := by
    rw [hShared2]
    ext l
    simp only [Finset.mem_union, Finset.mem_inter, Finset.singleton_biUnion,
      Finset.mem_insert, Finset.mem_singleton, O2, mem_thetaInc_coreSiteMod_iff]
    constructor
    · rintro (⟨hB, _⟩ | (rfl | rfl))
      · exact hB
      · right; left; exact (coreLegMod_add_L m 0).symm
      · left; rfl
    · rintro (rfl | rfl | ⟨hM, _⟩ | ⟨hS, rfl⟩)
      · right; right; rfl
      · right; left; exact coreLegMod_add_L m 0
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hM; omega
      · left; exact ⟨Or.inr (Or.inr (Or.inr ⟨hS, rfl⟩)), Or.inl rfl⟩
  have hGlue2 := evalSubTNK_glue_disjoint (inc := thetaInc m) T
    (arcSites m 0 (2 * m + 1)) {coreSiteMod m (0 + (2 * m + 1))} hDisj2 O2 x2
  dsimp only at hGlue2
  change evalSubTNK (thetaInc m) T (arcSites m 0 (2 * (m + 1))) O2 x2 = _
  rw [hUnion2, hGlue2]
  have hNeCore : coreLegMod m 0 ≠ coreLegMod m (2 * m + 1) := by
    intro h; have := (coreLegMod_eq_iff m 0 (2 * m + 1)).mp h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  let eLoop : (Dom (coreLegMod m 0) × Dom (coreLegMod m (0 + (2 * m + 1)))) ≃
      LegAssign Dom (((arcSites m 0 (2 * m + 1)).biUnion (thetaInc m) ∩
        ({coreSiteMod m (0 + (2 * m + 1))} : Finset (ThetaSite m)).biUnion (thetaInc m)) \ O2) :=
    { toFun := fun ⟨x0, x1⟩ l =>
        if h : l.1 = coreLegMod m 0 then h.symm ▸ x0
        else (show l.1 = coreLegMod m (0 + (2 * m + 1)) from
          (Finset.mem_insert.mp (hShared2 ▸ l.2)).resolve_left h |> Finset.mem_singleton.mp).symm ▸ x1
      invFun := fun f =>
        (f ⟨coreLegMod m 0, hShared2 ▸ Finset.mem_insert_self _ _⟩,
         f ⟨coreLegMod m (0 + (2 * m + 1)), hShared2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      left_inv := fun ⟨x0, x1⟩ => Prod.ext (by simp) (by simp [hNeCore.symm])
      right_inv := fun f => funext fun ⟨l, hl⟩ => by
        rcases Finset.mem_insert.mp (hShared2 ▸ hl) with h1 | h2
        · subst h1; simp
        · rw [Finset.mem_singleton] at h2; subst h2; simp [hNeCore.symm] }
  rw [← Equiv.sum_comp eLoop, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, monodromy]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  have hLStep : arcProd T a b 0 (2 * (m + 1)) ((coreLegMod_add_L m 0).symm ▸ x0) x0 =
      ∑ x1 : Dom (coreLegMod m (0 + (2 * m + 1))),
        coreMatMod T a b (0 + (2 * m + 1)) ((coreLegMod_add_L m 0).symm ▸ x0) x1 *
          arcProd T a b 0 (2 * m + 1) x1 x0 := by
    change (coreMatMod T a b (0 + (2 * m + 1)) * arcProd T a b 0 (2 * m + 1)) _ _ = _
    rw [Matrix.mul_apply]
  rw [hLStep]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [evalSubTNK_cast_open T (arcSites m 0 (2 * m + 1)) hOA2,
    evalSubTNK_cast_open T {coreSiteMod m (0 + (2 * m + 1))} hOB2,
    evalSubTNK_singleton_inc]
  rw [evalSubTNK_arcSites hm T a b 0 (by omega) (by omega) _
    (fun h => by
      exfalso; simp only [arcOpen, hSnkIn, hSrcNotIn, ↓reduceIte, Finset.union_empty,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with (h1 | h2) | h3
      · exact coreLegMod_ne_spec m 0 _ h1.symm
      · exact coreLegMod_ne_spec m (0 + (2 * m + 1)) _ h2.symm
      · exact hNeSpec h3)
    (fun _ => by
      have hMem : (⟨2, Fin.last m⟩ : ThetaLeg m) ∈ O2 := by simp [O2]
      simp only [hMem, ↓reduceDIte, x2, hNeSpec.symm])]
  rw [coreMatMod_eq_eval T a b (0 + (2 * m + 1)) _
    (fun _ => by
      have hMem : (⟨2, 0⟩ : ThetaLeg m) ∈ O2 := by simp [O2]
      simp only [hMem, ↓reduceDIte, x2])
    (fun h => by
      exfalso
      rcases (mem_thetaInc_coreSiteMod_iff m (0 + (2 * m + 1)) ⟨2, Fin.last m⟩).mp h with h1 | h1 | ⟨hM, _⟩ | ⟨_, h1⟩
      · exact coreLegMod_ne_spec m _ _ h1.symm
      · exact coreLegMod_ne_spec m _ _ h1.symm
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hM; omega
      · exact hNeSpec h1.symm)]
  have hNotO0 : coreLegMod m 0 ∉ O2 := by
    simp only [O2, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact coreLegMod_ne_spec m 0 _ h
  have hNotO1 : coreLegMod m (0 + (2 * m + 1)) ∉ O2 := by
    simp only [O2, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact coreLegMod_ne_spec m (0 + (2 * m + 1)) _ h
  have hEq0 : coreLegMod m (0 + (2 * m + 1) + 1) = coreLegMod m 0 := by
    rw [show 0 + (2 * m + 1) + 1 = 0 + 2 * (m + 1) by omega, coreLegMod_add_L]
  have hNe1 : coreLegMod m (0 + (2 * m + 1)) ≠ coreLegMod m 0 := by
    simpa using hNeCore.symm
  rw [mul_comm]
  refine congrArg₂ (· * ·)
    (congrArg₂ (coreMatMod T a b (0 + (2 * m + 1))) ?_ ?_)
    (congrArg₂ (arcProd T a b 0 (2 * m + 1)) ?_ ?_)
  · simp only [hEq0, hNotO0, eLoop, Equiv.coe_fn_mk, ↓reduceDIte]
  · simp only [hNotO1, eLoop, Equiv.coe_fn_mk, hNe1, ↓reduceDIte]
  · simp only [hNotO1, eLoop, Equiv.coe_fn_mk, hNe1, ↓reduceDIte]
  · simp only [hNotO0, eLoop, Equiv.coe_fn_mk, ↓reduceDIte]

/-- **Full Trace-Weighted Contraction Formula (`evalFullTNK_eq_sum_trace`):**
For ANY `m ≥ 1` and ANY tensor network `T` on `Θ(m+1, m+1, m+1)` (arbitrary rectangular or
singular matrices on EVERY wire!),
`evalFullTNK (thetaInc m) T ∅ emptyLegAssign = ∑ a, ∑ b, spectatorMat T b a * (monodromy T a b 0).trace`! -/
theorem evalFullTNK_eq_sum_trace (hm : 1 ≤ m)
    (T : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e)) :
    evalFullTNK (thetaInc m) T ∅ emptyLegAssign =
      ∑ a : Dom ⟨2, 0⟩, ∑ b : Dom ⟨2, Fin.last m⟩,
        spectatorMat T b a * (monodromy T a b 0).trace := by
  let coreAll : Finset (ThetaSite m) := arcSites m 0 (2 * (m + 1))
  have hDisj : Disjoint coreAll (spectatorSites m) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨i, _, hEq⟩
    exact coreSite_ne_spec m _ i hEq.symm
  have hUnion : coreAll ∪ spectatorSites m = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, coreAll, arcSites,
      spectatorSites, Finset.mem_image, Finset.mem_range]
    cases e with
    | src =>
      left; refine ⟨2 * m + 1, by omega, ?_⟩
      exact (coreSiteMod_eq_src_iff m _).mpr (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
    | snk =>
      left; refine ⟨m, by omega, ?_⟩
      exact (coreSiteMod_eq_snk_iff m _).mpr (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
    | site a k =>
      match a with
      | ⟨0, _⟩ =>
        left; refine ⟨k.val, by omega, ?_⟩
        simp only [coreSiteMod, Nat.zero_add, Nat.mod_eq_of_lt (show k.val < 2 * (m + 1) by omega)]
        unfold coreSite; simp
      | ⟨1, _⟩ =>
        left; refine ⟨2 * m - k.val, by omega, ?_⟩
        simp only [coreSiteMod, Nat.zero_add]
        have hlt : 2 * m - k.val < 2 * (m + 1) := by omega
        rw [show (⟨(2 * m - k.val) % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (m + 1))) =
          ⟨2 * m - k.val, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt)]
        unfold coreSite; dsimp only
        split_ifs with h1 h2 h3
        · omega
        · omega
        · congr 1; exact Fin.ext (by dsimp; omega)
        · omega
      | ⟨2, _⟩ => right; exact ⟨k, trivial, rfl⟩
  have hSnkCore : .snk ∈ coreAll := by
    simp only [coreAll, arcSites, Finset.mem_image, Finset.mem_range]
    exact ⟨m, by omega, (coreSiteMod_eq_snk_iff m _).mpr (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))⟩
  have hSrcCore : .src ∈ coreAll := by
    simp only [coreAll, arcSites, Finset.mem_image, Finset.mem_range]
    exact ⟨2 * m + 1, by omega, (coreSiteMod_eq_src_iff m _).mpr (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))⟩
  have hShared1 : (coreAll.biUnion (thetaInc m) ∩ (spectatorSites m).biUnion (thetaInc m)) \ ∅ =
      {⟨2, 0⟩, ⟨2, Fin.last m⟩} := by
    ext ⟨a, r⟩
    simp only [coreAll, Finset.sdiff_empty, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton, mem_biUnion_arcSites_iff m 0 (2 * (m + 1)) (by omega)]
    constructor
    · rintro ⟨hC, hSp⟩
      rcases Finset.mem_biUnion.mp hSp with ⟨e, he, hle⟩
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      rw [mem_thetaInc_iff] at hle
      rcases hle with ⟨rfl, _⟩
      rcases hC with ⟨t, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩
      · exact absurd hEq.symm (coreLegMod_ne_spec m _ _)
      · right; exact hEq
      · left; exact hEq
    · rintro (hEq | hEq) <;> cases hEq
      · exact ⟨Or.inr (Or.inr ⟨hSrcCore, rfl⟩),
          Finset.mem_biUnion.mpr ⟨.site 2 ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            (mem_thetaInc_iff m _ 2 0).mpr ⟨rfl, Or.inl rfl⟩⟩⟩
      · exact ⟨Or.inr (Or.inl ⟨hSnkCore, rfl⟩),
          Finset.mem_biUnion.mpr ⟨.site 2 ⟨m - 1, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            (mem_thetaInc_iff m _ 2 (Fin.last m)).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩⟩
  have hOA1 : (coreAll.biUnion (thetaInc m) ∩ ∅) ∪
      ((coreAll.biUnion (thetaInc m) ∩ (spectatorSites m).biUnion (thetaInc m)) \ ∅) =
      {⟨2, 0⟩, ⟨2, Fin.last m⟩} := by simp [hShared1]
  have hOB1 : ((spectatorSites m).biUnion (thetaInc m) ∩ ∅) ∪
      ((coreAll.biUnion (thetaInc m) ∩ (spectatorSites m).biUnion (thetaInc m)) \ ∅) =
      {⟨2, 0⟩, ⟨2, Fin.last m⟩} := by simp [hShared1]
  have hGlue1 := evalSubTNK_glue_disjoint (inc := thetaInc m) T coreAll (spectatorSites m) hDisj ∅ emptyLegAssign
  dsimp only at hGlue1
  unfold evalFullTNK
  rw [← hUnion, hGlue1]
  have hNeSpec : (⟨2, 0⟩ : ThetaLeg m) ≠ ⟨2, Fin.last m⟩ := by
    intro h; have hv := congrArg (fun p : ThetaLeg m => p.2.val) h; simp at hv; omega
  let ePair : (Dom ⟨2, 0⟩ × Dom ⟨2, Fin.last m⟩) ≃
      LegAssign Dom ((coreAll.biUnion (thetaInc m) ∩ (spectatorSites m).biUnion (thetaInc m)) \ ∅) :=
    { toFun := fun ⟨a, b⟩ l =>
        if h : l.1 = ⟨2, 0⟩ then h.symm ▸ a
        else (show l.1 = ⟨2, Fin.last m⟩ from
          (Finset.mem_insert.mp (hShared1 ▸ l.2)).resolve_left h |> Finset.mem_singleton.mp).symm ▸ b
      invFun := fun f =>
        (f ⟨⟨2, 0⟩, hShared1 ▸ Finset.mem_insert_self _ _⟩,
         f ⟨⟨2, Fin.last m⟩, hShared1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      left_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp [hNeSpec.symm])
      right_inv := fun f => funext fun ⟨l, hl⟩ => by
        rcases Finset.mem_insert.mp (hShared1 ▸ hl) with h1 | h2
        · subst h1; simp
        · rw [Finset.mem_singleton] at h2; subst h2; simp [hNeSpec.symm] }
  rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [evalSubTNK_cast_open T coreAll hOA1, evalSubTNK_cast_open T (spectatorSites m) hOB1, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold spectatorMat
    apply evalSubTNK_congr_open
    intro ⟨l, hl⟩
    simp only [Finset.notMem_empty, ↓reduceDIte, ePair, Equiv.coe_fn_mk]
  · rw [← evalSubTNK_coreAll_eq_trace hm T a b]
    apply evalSubTNK_congr_open
    intro ⟨l, hl⟩
    simp only [Finset.notMem_empty, ↓reduceDIte, ePair, Equiv.coe_fn_mk]

end ContractionIdentities

/-! ### Prime-Winding Closed Walks & Rectangular Core-Edge Lower Bound -/

/-- A closed walk of observed directed core arcs in `P` starting at edge `s` with step lengths `ds`,
winding `p` times around the core cycle (`ds.sum = p * 2 * (m + 1)`). -/
structure ClosedArcWalk (m : ℕ) (P : Finset (Finset (ThetaSite m))) (s p : ℕ) where
  ds : List ℕ
  steps_pos : ∀ d ∈ ds, 1 ≤ d
  steps_lt : ∀ d ∈ ds, d < 2 * (m + 1)
  arcs_mem : ∀ i (hi : i < ds.length), arcSites m (s + (ds.take i).sum) (ds[i]'hi) ∈ P
  total_len : ds.sum = p * (2 * (m + 1))

lemma closedArcWalk_monodromy_pow_eq {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {Dom : ThetaLeg m → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {P : Finset (Finset (ThetaSite m))}
    {T₁ T₂ : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e)}
    (hAgree : ∀ A ∈ P, evalSubTNK (thetaInc m) T₁ A (boundaryLegs (thetaInc m) A) =
      evalSubTNK (thetaInc m) T₂ A (boundaryLegs (thetaInc m) A))
    (a : Dom ⟨2, 0⟩) (b : Dom ⟨2, Fin.last m⟩)
    {s p : ℕ} (W : ClosedArcWalk m P s p) :
    (monodromy T₁ a b s) ^ p = (monodromy T₂ a b s) ^ p := by
  -- First show `arcProd T₁ a b s' d = arcProd T₂ a b s' d` whenever `arcSites m s' d ∈ P`.
  have hArcEq : ∀ s' d, 1 ≤ d → d < 2 * (m + 1) → arcSites m s' d ∈ P →
      arcProd T₁ a b s' d = arcProd T₂ a b s' d := by
    intro s' d hd1 hd2 hMem
    ext xOut xIn
    have hNeSE : coreLegMod m s' ≠ coreLegMod m (s' + d) := by
      intro h
      have h1 : (s' + 0) % (2 * (m + 1)) = (s' + d) % (2 * (m + 1)) := by
        simpa using (coreLegMod_eq_iff m s' (s' + d)).mp h
      have h0d := mod_add_cancel (by omega) hd2 h1
      omega
    let x : LegAssign Dom (arcOpen m s' d) := fun l =>
      if h1 : l.1 = coreLegMod m (s' + d) then h1.symm ▸ xOut
      else if h2 : l.1 = coreLegMod m s' then h2.symm ▸ xIn
      else if h3 : l.1 = ⟨2, 0⟩ then h3.symm ▸ a
      else
        (show l.1 = ⟨2, Fin.last m⟩ from by
          have hl := l.2
          simp only [arcOpen, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with ((h | h) | h) | h
          · exact absurd h h2
          · exact absurd h h1
          · by_cases hSnk : .snk ∈ arcSites m s' d
            · simp only [hSnk, ↓reduceIte, Finset.mem_singleton] at h; exact h
            · simp only [hSnk, ↓reduceIte] at h; exact absurd h (Finset.notMem_empty _)
          · by_cases hSrc : .src ∈ arcSites m s' d
            · simp only [hSrc, ↓reduceIte, Finset.mem_singleton] at h; exact absurd h h3
            · simp only [hSrc, ↓reduceIte] at h; exact absurd h (Finset.notMem_empty _)).symm ▸ b
    have hxA : ∀ h : (⟨2, 0⟩ : ThetaLeg m) ∈ arcOpen m s' d, x ⟨⟨2, 0⟩, h⟩ = a := fun h => by
      have h1 : (⟨2, 0⟩ : ThetaLeg m) ≠ coreLegMod m (s' + d) := (coreLegMod_ne_spec m _ _).symm
      have h2 : (⟨2, 0⟩ : ThetaLeg m) ≠ coreLegMod m s' := (coreLegMod_ne_spec m _ _).symm
      simp [x, h1, h2]
    have hxB : ∀ h : (⟨2, Fin.last m⟩ : ThetaLeg m) ∈ arcOpen m s' d, x ⟨⟨2, Fin.last m⟩, h⟩ = b := fun h => by
      have h1 : (⟨2, Fin.last m⟩ : ThetaLeg m) ≠ coreLegMod m (s' + d) := (coreLegMod_ne_spec m _ _).symm
      have h2 : (⟨2, Fin.last m⟩ : ThetaLeg m) ≠ coreLegMod m s' := (coreLegMod_ne_spec m _ _).symm
      have h3 : (⟨2, Fin.last m⟩ : ThetaLeg m) ≠ ⟨2, 0⟩ := fun hEq => by
        have hv := congrArg (fun q : ThetaLeg m => q.2.val) hEq; simp at hv; omega
      simp [x, h1, h2, h3]
    have hxOut : x ⟨coreLegMod m (s' + d), by simp [arcOpen]⟩ = xOut := by simp [x]
    have hxIn : x ⟨coreLegMod m s', by simp [arcOpen]⟩ = xIn := by simp [x, hNeSE]
    have hBdry := boundaryLegs_arcSites hm hd1 hd2 (s := s')
    have hSubEq := congrFun (hAgree (arcSites m s' d) hMem) (fun l => x ⟨l.1, hBdry ▸ l.2⟩)
    rw [← evalSubTNK_cast_open T₁ _ hBdry.symm x, ← evalSubTNK_cast_open T₂ _ hBdry.symm x] at hSubEq
    rw [evalSubTNK_arcSites hm T₁ a b s' hd1 hd2 x hxA hxB,
        evalSubTNK_arcSites hm T₂ a b s' hd1 hd2 x hxA hxB, hxOut, hxIn] at hSubEq
    exact hSubEq
  -- Concatenate along `W.ds` by induction on a prefix list!
  have hConcat : ∀ (l : List ℕ) (s₀ : ℕ),
      (∀ d ∈ l, 1 ≤ d) →
      (∀ d ∈ l, d < 2 * (m + 1)) →
      (∀ i (hi : i < l.length), arcSites m (s₀ + (l.take i).sum) (l[i]'hi) ∈ P) →
      arcProd T₁ a b s₀ l.sum = arcProd T₂ a b s₀ l.sum := by
    intro l
    induction l with
    | nil => intro s₀ _ _ _; simp [arcProd]
    | cons d rest ih =>
      intro s₀ hPos hLt hMem
      have hd1 : 1 ≤ d := hPos d (List.mem_cons_self ..)
      have hd2 : d < 2 * (m + 1) := hLt d (List.mem_cons_self ..)
      have hdMem : arcSites m s₀ d ∈ P := by
        have h0 := hMem 0 (by simp)
        simp only [List.take_zero, List.sum_nil, Nat.add_zero, List.getElem_cons_zero] at h0
        exact h0
      have hHead : arcProd T₁ a b s₀ d = arcProd T₂ a b s₀ d := hArcEq s₀ d hd1 hd2 hdMem
      have hTail : arcProd T₁ a b (s₀ + d) rest.sum = arcProd T₂ a b (s₀ + d) rest.sum := by
        apply ih (s₀ + d)
        · intro x hx; exact hPos x (List.mem_cons_of_mem d hx)
        · intro x hx; exact hLt x (List.mem_cons_of_mem d hx)
        · intro i hi
          have hStep := hMem (i + 1) (by simpa using Nat.add_lt_add_right hi 1)
          simpa [Nat.add_assoc] using hStep
      change arcProd T₁ a b s₀ (d + rest.sum) = arcProd T₂ a b s₀ (d + rest.sum)
      ext xOut xIn
      rw [arcProd_add T₁ a b s₀ d rest.sum, arcProd_add T₂ a b s₀ d rest.sum, hHead, hTail]
  have hWalk := hConcat W.ds s W.steps_pos W.steps_lt W.arcs_mem
  ext xOut xIn
  rw [← arcProd_mul_L T₁ a b s p xOut xIn, ← arcProd_mul_L T₂ a b s p xOut xIn]
  have hLen := W.total_len
  have hCastWalk : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
      (y : Dom (coreLegMod m (s + n₂))),
      arcProd T₁ a b s n₁ (hn ▸ y) xIn = arcProd T₂ a b s n₁ (hn ▸ y) xIn →
      arcProd T₁ a b s n₂ y xIn = arcProd T₂ a b s n₂ y xIn := by
    intro n₁ n₂ hn y h; subst hn; exact h
  apply hCastWalk W.ds.sum (p * (2 * (m + 1))) hLen
  exact congrFun (congrFun hWalk _) xIn

/-- **HEADLINE LOWER BOUND (`theta_primeWinding_core_edge_lower_bound`):**
Over ANY characteristic-0 field `K` (including `ℚ`, `ℝ`, `ℂ`, zero `Mathlib.Analysis` imports!),
if `P` observes the third-arm interior `spectatorSites m` and contains `r ≥ 1` pairwise coprime
prime-winding closed walks `W j` (`p j > 0`), and ANY SINGLE core wire `coreLeg m v₀` has
dimension `< 2 ^ (r - 1)` — with ALL other core wires and ALL spectator wires arbitrary
rectangular or singular — then agreement on `P` forces equal full contractions! -/
theorem theta_primeWinding_core_edge_lower_bound {K : Type} [Field K] [CharZero K]
    {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (P : Finset (Finset (ThetaSite m)))
    (hSpec : spectatorSites m ∈ P)
    (p : Fin r → ℕ) (hp_pos : ∀ i, 0 < p i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (s : Fin r → ℕ) (W : ∀ j : Fin r, ClosedArcWalk m P (s j) (p j))
    {Dom : ThetaLeg m → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (v₀ : Fin (2 * (m + 1))) (hv₀ : Fintype.card (Dom (coreLeg m v₀)) < 2 ^ (r - 1))
    (T₁ T₂ : ∀ e : ThetaSite m, HNTensorK K Dom (thetaInc m e))
    (hAgree : ∀ A ∈ P, evalSubTNK (thetaInc m) T₁ A (boundaryLegs (thetaInc m) A) =
      evalSubTNK (thetaInc m) T₂ A (boundaryLegs (thetaInc m) A)) :
    evalFullTNK (thetaInc m) T₁ ∅ = evalFullTNK (thetaInc m) T₂ ∅ := by
  funext x
  have hx : x = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
  subst hx
  rw [evalFullTNK_eq_sum_trace hm T₁, evalFullTNK_eq_sum_trace hm T₂]
  have hSpecEq : spectatorMat T₁ = spectatorMat T₂ := by
    ext b a
    unfold spectatorMat
    have hB := boundaryLegs_spectatorSites hm
    have hSub := congrFun (hAgree (spectatorSites m) hSpec)
    have h1 := evalSubTNK_cast_open T₁ (spectatorSites m) hB.symm
    have h2 := evalSubTNK_cast_open T₂ (spectatorSites m) hB.symm
    rw [h1, h2]
    exact hSub _
  rw [hSpecEq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← pow_one (monodromy T₁ a b 0), ← pow_one (monodromy T₂ a b 0),
      monodromy_pow_trace_eq T₁ a b 0 v₀.val (n := 1) le_rfl,
      monodromy_pow_trace_eq T₂ a b 0 v₀.val (n := 1) le_rfl, pow_one, pow_one]
  have hCardMod : Fintype.card (Dom (coreLegMod m v₀.val)) < 2 ^ (r - 1) := by
    have hEq : coreLegMod m v₀.val = coreLeg m v₀ := by
      simp only [coreLegMod]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt v₀.isLt)
    rwa [hEq]
  apply coprime_power_matrix_trace_dim_lower_bound hr p hp_pos hcop
    (monodromy T₁ a b v₀.val) (monodromy T₂ a b v₀.val) _ hCardMod
  intro j t ht
  have hpos : 1 ≤ p j * t := Nat.mul_pos (hp_pos j) ht
  rw [monodromy_pow_trace_eq T₁ a b v₀.val (s j) hpos,
      monodromy_pow_trace_eq T₂ a b v₀.val (s j) hpos,
      pow_mul, pow_mul, closedArcWalk_monodromy_pow_eq hm hAgree a b (W j)]

/-- `TwinLE` corollary: under `r ≥ 1` pairwise coprime prime-winding walks, NO separating twin
of max wire width `≤ 2 ^ (r - 1) - 1` exists over ANY characteristic-0 field `K` (including `ℝ` and `ℂ`)! -/
theorem theta_primeWinding_not_twinLE {K : Type} [Field K] [CharZero K]
    {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (P : Finset (Finset (ThetaSite m)))
    (hSpec : spectatorSites m ∈ P)
    (p : Fin r → ℕ) (hp_pos : ∀ i, 0 < p i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (s : Fin r → ℕ) (W : ∀ j : Fin r, ClosedArcWalk m P (s j) (p j)) :
    ¬ TwinLE K (thetaInc m) P (2 ^ (r - 1) - 1) := by
  rintro ⟨Dom, _, _, hCard, T₁, T₂, hAgree, hSep⟩
  have hPowPos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
  have hv₀ : Fintype.card (Dom (coreLeg m ⟨0, by omega⟩)) < 2 ^ (r - 1) := by
    have h := hCard (coreLeg m ⟨0, by omega⟩)
    omega
  exact hSep (theta_primeWinding_core_edge_lower_bound hm hr P hSpec p hp_pos hcop s W
    ⟨0, by omega⟩ hv₀ T₁ T₂ hAgree)

end ThetaCoreCycleSlicing

/-! ==========================================================================
## Part 3 — Gauge-Propagated Core-Cycle Twin Engine & Prime-Block Suites
========================================================================== -/

section CoreCycleTwinEngine

/-- Uniform core-cycle domain (`ι` on arms 0 & 1, `PUnit` on spectator arm 2). -/
def coreDom (m : ℕ) (ι : Type) : ThetaLeg m → Type :=
  fun l => if l.1 = 2 then PUnit else ι

instance instFintypeCoreDom (m : ℕ) (ι : Type) [Fintype ι] (l : ThetaLeg m) :
    Fintype (coreDom m ι l) := by
  unfold coreDom; split_ifs <;> infer_instance

instance instDecidableEqCoreDom (m : ℕ) (ι : Type) [DecidableEq ι] (l : ThetaLeg m) :
    DecidableEq (coreDom m ι l) := by
  unfold coreDom; split_ifs <;> infer_instance

private lemma coreDom_card_le {m : ℕ} {ι : Type} [Fintype ι] {d : ℕ}
    (hd1 : 1 ≤ d) (hι : Fintype.card ι = d) (l : ThetaLeg m) :
    Fintype.card (coreDom m ι l) ≤ d := by
  unfold coreDom
  split_ifs
  · simp [hd1]
  · simp [hι]

/-- Canonical identification `coreDom m ι (coreLegMod m n) ≃ ι`. -/
def coreDomEquiv (m : ℕ) (ι : Type) (n : ℕ) : coreDom m ι (coreLegMod m n) ≃ ι :=
  Equiv.cast (by unfold coreDom; simp [coreLegMod_fst_ne_two m n])

/-- Canonical identification `coreDom m ι ⟨2, r⟩ ≃ PUnit`. -/
private def specDomEquiv (m : ℕ) (ι : Type) (r : Fin (m + 1)) : coreDom m ι ⟨2, r⟩ ≃ PUnit :=
  Equiv.cast (by unfold coreDom; simp)

private lemma coreSite_of_siteToCoreIdx {m : ℕ} {e : ThetaSite m} {j : Fin (2 * (m + 1))}
    (h : siteToCoreIdx m e = some j) : e = coreSite m j := by
  cases e with
  | src =>
    simp only [siteToCoreIdx, Option.some.injEq] at h; subst h
    unfold coreSite; dsimp only; split_ifs <;> first | rfl | omega
  | snk =>
    simp only [siteToCoreIdx, Option.some.injEq] at h; subst h
    unfold coreSite; simp
  | site a k =>
    by_cases h0 : a = 0
    · subst h0
      simp only [siteToCoreIdx, ↓reduceIte, Option.some.injEq] at h; subst h
      unfold coreSite; simp
    · by_cases h1 : a = 1
      · subst h1
        simp only [siteToCoreIdx, h0, ↓reduceIte, Option.some.injEq] at h
        subst h; unfold coreSite; dsimp only
        split_ifs with ha hb hc
        · omega
        · omega
        · congr 1; exact Fin.ext (by dsimp; omega)
        · omega
      · simp only [siteToCoreIdx, h0, h1, ↓reduceIte, reduceCtorEq] at h

/-- Build a tensor network on `Θ(m+1,m+1,m+1)` from `2 * (m + 1)` core matrices `M` and trivial
1-dimensional spectator arm (`1` at every arm-2 site). -/
def mkCoreTN {K : Type} [Field K] {m : ℕ} {ι : Type}
    (M : Fin (2 * (m + 1)) → Matrix ι ι K) :
    ∀ e : ThetaSite m, HNTensorK K (coreDom m ι) (thetaInc m e) :=
  fun e x =>
    match h : siteToCoreIdx m e with
    | none => 1
    | some j =>
      have he : e = coreSite m j := coreSite_of_siteToCoreIdx h
      M j
        (coreDomEquiv m ι (j.val + 1)
          (x ⟨coreLegMod m (j.val + 1), by rw [he, mem_thetaInc_coreSite_iff]; right; left; rfl⟩))
        (coreDomEquiv m ι j.val
          (x ⟨coreLegMod m j.val, by rw [he, mem_thetaInc_coreSite_iff]; left; rfl⟩))

/-- Direct matrix product along `r` consecutive core sites starting at `s`. -/
def matArcProd {K : Type} [Field K] {L : ℕ} (hL : 0 < L) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : Fin L → Matrix ι ι K) (s : ℕ) : ℕ → Matrix ι ι K
  | 0 => 1
  | r + 1 => M ⟨(s + r) % L, Nat.mod_lt _ hL⟩ * matArcProd hL M s r

/-- Seam crossing counter: number of indices `r < d` with `(s + r) % L = L - 1`. -/
def seamCount (L s : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => seamCount L s r + if (s + r) % L = L - 1 then 1 else 0

lemma seamCount_eq_zero {L s d : ℕ} (h : s + d < L) : seamCount L s d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [seamCount, ih (by omega), zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

lemma seamCount_eq_one {L s d : ℕ} (hs : s < L) (hLo : L ≤ s + d) (hHi : s + d < 2 * L) :
    seamCount L s d = 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hHit : s + d = L - 1
    · simp only [seamCount, seamCount_eq_zero (show s + d < L by omega), zero_add,
        hHit, Nat.mod_eq_of_lt (show L - 1 < L by omega), ↓reduceIte]
    · by_cases hLe : L ≤ s + d
      · simp only [seamCount, ih hLe (by omega)]
        have hMod : (s + d) % L = s + d - L := by
          have : s + d = (s + d - L) + L := by omega
          conv_lhs => rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hMod]; split_ifs <;> omega
      · omega

lemma seamCount_full (L : ℕ) (hL : 1 ≤ L) : seamCount L 0 L = 1 :=
  seamCount_eq_one (by omega) (by omega) (by omega)

private lemma coreMatMod_mkCoreTN {K : Type} [Field K] {m : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (M : Fin (2 * (m + 1)) → Matrix ι ι K)
    (a : coreDom m ι ⟨2, 0⟩) (b : coreDom m ι ⟨2, Fin.last m⟩)
    (n : ℕ) (xOut : coreDom m ι (coreLegMod m (n + 1))) (xIn : coreDom m ι (coreLegMod m n)) :
    coreMatMod (mkCoreTN M) a b n xOut xIn =
      M ⟨n % (2 * (m + 1)), Nat.mod_lt n (by omega)⟩
        (coreDomEquiv m ι (n + 1) xOut) (coreDomEquiv m ι n xIn) := by
  let j : Fin (2 * (m + 1)) := ⟨n % (2 * (m + 1)), Nat.mod_lt n (by omega)⟩
  unfold coreMatMod mkCoreTN
  have hIdx : siteToCoreIdx m (coreSiteMod m n) = some j := siteToCoreIdx_coreSite m j
  have hEq0 : coreLegMod m j.val = coreLegMod m n := by
    simp [coreLegMod, j]
  have hEq1 : coreLegMod m (j.val + 1) = coreLegMod m (n + 1) := by
    simp only [coreLegMod, j]; congr 1
    exact Fin.ext (add_mod_mod_left n 1 (2 * (m + 1)))
  have hNe : coreLegMod m j.val ≠ coreLegMod m (n + 1) := by
    rw [hEq0]; exact coreLegMod_ne_succ m n
  have hCastEquiv : ∀ (n₁ n₂ : ℕ) (hL : coreLegMod m n₁ = coreLegMod m n₂)
      (z : coreDom m ι (coreLegMod m n₂)),
      coreDomEquiv m ι n₁ (hL.symm ▸ z) = coreDomEquiv m ι n₂ z := by
    intro n₁ n₂ hL z
    simp only [coreDomEquiv]
    have hE : ∀ {α : Type} {D : α → Type} {u v : α} (h : u = v)
        (h1 : D u = ι) (h2 : D v = ι) (w : D v),
        Equiv.cast h1 (h.symm ▸ w) = Equiv.cast h2 w := by
      intro _ _ _ _ h h1 h2 w; subst h; rfl
    exact hE hL _ _ z
  split
  · rename_i hNone
    exact absurd (hNone.symm.trans hIdx) (by simp)
  · rename_i j' hSome
    have hjEq : j' = j := Option.some.inj (hSome.symm.trans hIdx)
    subst j'
    simp only [hEq1, hNe, ↓reduceDIte]
    simp only [hEq0, ↓reduceDIte]
    rw [hCastEquiv (j.val + 1) (n + 1) hEq1 xOut, hCastEquiv j.val n hEq0 xIn]

private lemma arcProd_mkCoreTN {K : Type} [Field K] {m : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (M : Fin (2 * (m + 1)) → Matrix ι ι K)
    (a : coreDom m ι ⟨2, 0⟩) (b : coreDom m ι ⟨2, Fin.last m⟩)
    (s d : ℕ) (xOut : coreDom m ι (coreLegMod m (s + d))) (xIn : coreDom m ι (coreLegMod m s)) :
    arcProd (mkCoreTN M) a b s d xOut xIn =
      matArcProd (by omega) M s d (coreDomEquiv m ι (s + d) xOut) (coreDomEquiv m ι s xIn) := by
  induction d with
  | zero =>
    simp only [arcProd, matArcProd, Matrix.one_apply, Nat.add_zero]
    by_cases h : xOut = xIn
    · subst h; simp
    · have h' : coreDomEquiv m ι s xOut ≠ coreDomEquiv m ι s xIn := fun hEq =>
        h ((coreDomEquiv m ι s).injective hEq)
      simp [h, h']
  | succ d ih =>
    simp only [arcProd, matArcProd, Matrix.mul_apply]
    rw [← Equiv.sum_comp (coreDomEquiv m ι (s + d)).symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [coreMatMod_mkCoreTN, ih, Equiv.apply_symm_apply]; rfl

private lemma spectatorMat_mkCoreTN {K : Type} [Field K] {m : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (M : Fin (2 * (m + 1)) → Matrix ι ι K)
    (b : coreDom m ι ⟨2, Fin.last m⟩) (a : coreDom m ι ⟨2, 0⟩) :
    spectatorMat (mkCoreTN M) b a = 1 := by
  unfold spectatorMat evalSubTNK
  have hSub : ∀ l ∈ (spectatorSites m).biUnion (thetaInc m) \ {⟨2, 0⟩, ⟨2, Fin.last m⟩},
      Subsingleton (coreDom m ι l) := by
    intro l hl
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, he, hle⟩
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    rcases l with ⟨a', r'⟩
    have ha' : a' = 2 := ((mem_thetaInc_iff m _ a' r').mp hle).1.symm
    subst ha'
    unfold coreDom; simp only [↓reduceIte]; infer_instance
  let w₀ : LegAssign (coreDom m ι)
      ((spectatorSites m).biUnion (thetaInc m) \ {⟨2, 0⟩, ⟨2, Fin.last m⟩}) := fun l =>
    have hl2 : l.1.1 = 2 := by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp l.2).1 with ⟨e, he, hle⟩
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      exact ((mem_thetaInc_iff m _ l.1.1 l.1.2).mp hle).1.symm
    (show coreDom m ι l.1 = PUnit by unfold coreDom; simp [hl2]) ▸ PUnit.unit
  have hwU : ∀ w : LegAssign (coreDom m ι)
      ((spectatorSites m).biUnion (thetaInc m) \ {⟨2, 0⟩, ⟨2, Fin.last m⟩}), w = w₀ := fun w =>
    funext fun l => (hSub l.1 l.2).elim _ _
  rw [Finset.sum_eq_single w₀ (fun w _ hw => absurd (hwU w) hw) (fun h => absurd (Finset.mem_univ _) h)]
  apply Finset.prod_eq_one
  intro e _
  rcases Finset.mem_image.mp e.2 with ⟨k, _, hk⟩
  have hNone : siteToCoreIdx m e.1 = none := by rw [← hk]; simp [siteToCoreIdx]
  unfold mkCoreTN
  split
  · rfl
  · rename_i j hSome; exact absurd (hNone.symm.trans hSome) (by simp)

private lemma monodromy_trace_mkCoreTN {K : Type} [Field K] {m : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (M : Fin (2 * (m + 1)) → Matrix ι ι K)
    (a : coreDom m ι ⟨2, 0⟩) (b : coreDom m ι ⟨2, Fin.last m⟩) :
    (monodromy (mkCoreTN M) a b 0).trace =
      (matArcProd (by omega) M 0 (2 * (m + 1))).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, monodromy]
  rw [← Equiv.sum_comp (coreDomEquiv m ι 0).symm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [arcProd_mkCoreTN, Equiv.apply_symm_apply]
  congr 1
  simp only [coreDomEquiv]
  have hE : ∀ {α : Type} {D : α → Type} {u v : α} (h : u = v)
      (h1 : D u = ι) (h2 : D v = ι) (w : ι),
      Equiv.cast h1 (h.symm ▸ (Equiv.cast h2).symm w) = w := by
    intro _ _ _ _ h h1 h2 w; subst h; exact Equiv.apply_symm_apply _ w
  exact hE (coreLegMod_add_L m 0) _ _ y

private lemma matArcProd_world1 {K : Type} [Field K] {L : ℕ} (hL : 1 ≤ L) {ι : Type}
    [Fintype ι] [DecidableEq ι] (P : Matrix ι ι K) (s d : ℕ) :
    matArcProd (by omega) (fun j : Fin L => if j.val = L - 1 then P else 1) s d =
      P ^ (seamCount L s d) := by
  induction d with
  | zero => simp [matArcProd, seamCount]
  | succ d ih =>
    simp only [matArcProd, seamCount, ih]
    split_ifs
    · rw [pow_succ']
    · simp

private lemma matArcProd_world2 {K : Type} [Field K] {L : ℕ} (hL : 1 ≤ L) {ι : Type}
    [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι K)
    (G Ginv : Fin L → Matrix ι ι K)
    (hGL : ∀ j : Fin L, Ginv j * G j = 1)
    (hGR : ∀ j : Fin L, G j * Ginv j = 1) (s d : ℕ) :
    matArcProd (by omega)
      (fun j : Fin L => G ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ *
        (if j.val = L - 1 then Q else 1) * Ginv j) s d =
      G ⟨(s + d) % L, Nat.mod_lt _ (by omega)⟩ * Q ^ (seamCount L s d) *
        Ginv ⟨s % L, Nat.mod_lt _ (by omega)⟩ := by
  induction d with
  | zero =>
    simp only [matArcProd, seamCount, pow_zero, Matrix.mul_one, Nat.add_zero]
    exact (hGR ⟨s % L, Nat.mod_lt _ (by omega)⟩).symm
  | succ d ih =>
    simp only [matArcProd, seamCount, ih]
    have hMod1 : ((s + d) % L + 1) % L = (s + (d + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hFin : (⟨((s + d) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨(s + (d + 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hMod1
    rw [hFin]
    let jMid : Fin L := ⟨(s + d) % L, Nat.mod_lt _ (by omega)⟩
    let jEnd : Fin L := ⟨(s + (d + 1)) % L, Nat.mod_lt _ (by omega)⟩
    let jStart : Fin L := ⟨s % L, Nat.mod_lt _ (by omega)⟩
    change (G jEnd * (if (s + d) % L = L - 1 then Q else 1) * Ginv jMid) *
        (G jMid * Q ^ seamCount L s d * Ginv jStart) =
      G jEnd * Q ^ (seamCount L s d + if (s + d) % L = L - 1 then 1 else 0) * Ginv jStart
    have hMid : Ginv jMid * G jMid = 1 := hGL jMid
    calc (G jEnd * (if (s + d) % L = L - 1 then Q else 1) * Ginv jMid) *
            (G jMid * Q ^ seamCount L s d * Ginv jStart)
        = G jEnd * (if (s + d) % L = L - 1 then Q else 1) * (Ginv jMid * G jMid) *
            Q ^ seamCount L s d * Ginv jStart := by simp only [Matrix.mul_assoc]
      _ = G jEnd * ((if (s + d) % L = L - 1 then Q else 1) * Q ^ seamCount L s d) *
            Ginv jStart := by rw [hMid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G jEnd * Q ^ (seamCount L s d + if (s + d) % L = L - 1 then 1 else 0) *
            Ginv jStart := by
          split_ifs
          · rw [pow_succ']
          · simp

private lemma evalSubTNK_congr_sites {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)]
    {T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)} {A : Finset E} {O : Finset L}
    (h : ∀ e ∈ A, T₁ e = T₂ e) :
    evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O := by
  funext x
  unfold evalSubTNK
  refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun e _ => ?_
  rw [h e.1 e.2]

/-- **General Gauge-Propagated Core-Cycle Twin Theorem (`coreCycleGauge_twinLE`):**
Given `m ≥ 1`, `d ≥ 1`, index type `ι` of cardinality `d`, matrices `P, Q : Matrix ι ι K` with
`P.trace ≠ Q.trace`, and invertible edge gauges `G, Ginv` matching every directed arc `(s, l) ∈ arcs`
via `P ^ (seamCount L s l) * G s = G (s + l) * Q ^ (seamCount L s l)`, the resulting
`Θ(m+1,m+1,m+1)` pair is a width-`d` separating twin! -/
theorem coreCycleGauge_twinLE {K : Type} [Field K] {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = d)
    (P Q : Matrix ι ι K) (hTr : P.trace ≠ Q.trace)
    (G Ginv : Fin (2 * (m + 1)) → Matrix ι ι K)
    (hGL : ∀ j, Ginv j * G j = 1)
    (hGR : ∀ j, G j * Ginv j = 1)
    (arcs : Finset (ℕ × ℕ))
    (hArcBounds : ∀ p ∈ arcs, 1 ≤ p.2 ∧ p.2 < 2 * (m + 1))
    (hArcGauge : ∀ p ∈ arcs,
      P ^ (seamCount (2 * (m + 1)) p.1 p.2) *
          G ⟨p.1 % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ =
        G ⟨(p.1 + p.2) % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ *
          Q ^ (seamCount (2 * (m + 1)) p.1 p.2)) :
    TwinLE K (thetaInc m)
      (insert (spectatorSites m) (arcs.image (fun p => arcSites m p.1 p.2))) d := by
  let L := 2 * (m + 1)
  let M₁ : Fin L → Matrix ι ι K := fun j => if j.val = L - 1 then P else 1
  let M₂ : Fin L → Matrix ι ι K := fun j =>
    G ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ *
      (if j.val = L - 1 then Q else 1) * Ginv j
  let T₁ := mkCoreTN (m := m) M₁
  let T₂ := mkCoreTN (m := m) M₂
  refine ⟨coreDom m ι, inferInstance, inferInstance, coreDom_card_le hd1 hι, T₁, T₂, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hImg
    · apply evalSubTNK_congr_sites
      intro e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      funext x
      have hNone : siteToCoreIdx m (.site 2 k) = none := by simp [siteToCoreIdx]
      unfold T₁ T₂ mkCoreTN
      split
      · rfl
      · rename_i j hSome; exact absurd (hNone.symm.trans hSome) (by simp)
    · rcases Finset.mem_image.mp hImg with ⟨⟨s, l⟩, hsl, rfl⟩
      rcases hArcBounds (s, l) hsl with ⟨hl1, hl2⟩
      have hBdry := boundaryLegs_arcSites hm hl1 hl2 (s := s)
      funext x
      rw [evalSubTNK_cast_open T₁ _ hBdry x, evalSubTNK_cast_open T₂ _ hBdry x]
      let a₀ : coreDom m ι ⟨2, 0⟩ := (specDomEquiv m ι 0).symm PUnit.unit
      let b₀ : coreDom m ι ⟨2, Fin.last m⟩ := (specDomEquiv m ι (Fin.last m)).symm PUnit.unit
      have hSub0 : Subsingleton (coreDom m ι ⟨2, 0⟩) := by
        unfold coreDom; simp only [↓reduceIte]; infer_instance
      have hSubL : Subsingleton (coreDom m ι ⟨2, Fin.last m⟩) := by
        unfold coreDom; simp only [↓reduceIte]; infer_instance
      rw [evalSubTNK_arcSites hm T₁ a₀ b₀ s hl1 hl2 _ (fun _ => hSub0.elim _ _)
            (fun _ => hSubL.elim _ _),
          evalSubTNK_arcSites hm T₂ a₀ b₀ s hl1 hl2 _ (fun _ => hSub0.elim _ _)
            (fun _ => hSubL.elim _ _)]
      rw [arcProd_mkCoreTN, arcProd_mkCoreTN,
          matArcProd_world1 (by omega) P s l,
          matArcProd_world2 (by omega) Q G Ginv hGL hGR s l]
      have hGeq := hArcGauge (s, l) hsl
      have hProdEq : G ⟨(s + l) % L, Nat.mod_lt _ (by omega)⟩ * Q ^ seamCount L s l *
          Ginv ⟨s % L, Nat.mod_lt _ (by omega)⟩ = P ^ seamCount L s l := by
        rw [← hGeq, Matrix.mul_assoc, hGR _, Matrix.mul_one]
      rw [hProdEq]
  · intro hEq
    have hVal := congrFun hEq emptyLegAssign
    rw [evalFullTNK_eq_sum_trace hm T₁, evalFullTNK_eq_sum_trace hm T₂] at hVal
    let a₀ : coreDom m ι ⟨2, 0⟩ := (specDomEquiv m ι 0).symm PUnit.unit
    let b₀ : coreDom m ι ⟨2, Fin.last m⟩ := (specDomEquiv m ι (Fin.last m)).symm PUnit.unit
    have haU : ∀ a : coreDom m ι ⟨2, 0⟩, a = a₀ := fun a =>
      (specDomEquiv m ι 0).injective (Subsingleton.elim _ _)
    have hbU : ∀ b : coreDom m ι ⟨2, Fin.last m⟩, b = b₀ := fun b =>
      (specDomEquiv m ι (Fin.last m)).injective (Subsingleton.elim _ _)
    have hSum : ∀ (f : coreDom m ι ⟨2, 0⟩ → coreDom m ι ⟨2, Fin.last m⟩ → K),
        (∑ a, ∑ b, f a b) = f a₀ b₀ := fun f => by
      rw [Finset.sum_eq_single a₀ (fun a _ ha => absurd (haU a) ha) (fun h => absurd (Finset.mem_univ _) h)]
      exact Finset.sum_eq_single b₀ (fun b _ hb => absurd (hbU b) hb) (fun h => absurd (Finset.mem_univ _) h)
    rw [hSum, hSum] at hVal
    dsimp only [T₁, T₂, M₁, M₂] at hVal
    rw [spectatorMat_mkCoreTN, spectatorMat_mkCoreTN, one_mul, one_mul,
      monodromy_trace_mkCoreTN, monodromy_trace_mkCoreTN,
      matArcProd_world1 (by omega), matArcProd_world2 (by omega) Q G Ginv hGL hGR,
      seamCount_full (2 * (m + 1)) (by omega), pow_one, pow_one] at hVal
    have hFin0 : (⟨(0 + 2 * (m + 1)) % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (m + 1))) =
        ⟨0, by omega⟩ := Fin.ext (by simp)
    have hFin0' : (⟨0 % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (m + 1))) =
        ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod _)
    rw [hFin0, hFin0'] at hVal
    have hTr2 : (G ⟨0, by omega⟩ * Q * Ginv ⟨0, by omega⟩).trace = Q.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGL _, Matrix.one_mul]
    rw [hTr2] at hVal
    exact hTr hVal

/-! ### Prime-Block Suites & Unified Closed-Walk / Block-Gauge Lemmas -/

/-- Mode of a prime block: `separate` (all 1-hub arcs, closed), `openWalk` (all 1-hub arcs,
last two arcs omitted so walk is open), or `mixed` (`openWalk` + 1 two-hub closing arc). -/
inductive BlockMode
  | separate
  | openWalk
  | mixed
  deriving DecidableEq

/-- The `2 * (p - 1)` alternating 1-hub open-walk arcs for block `[t, t + p)` on `Θ(k, k, k)`. -/
def openBlockArcs (k t : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => openBlockArcs k t j ++ [(t + j, k), (k + t + j, k + 1)]

/-- All directed core arcs for a prime block `[t, t + p)` in the given `BlockMode`. -/
def blockArcs (k t p : ℕ) : BlockMode → List (ℕ × ℕ)
  | .openWalk => openBlockArcs k t (p - 1)
  | .separate => openBlockArcs k t (p - 1) ++ [(t + (p - 1), k), (k + t + (p - 1), k + 1 - p)]
  | .mixed => openBlockArcs k t (p - 1) ++ [(t + (p - 1), 2 * k + 1 - p)]

lemma arcSites_mod_start (m s d : ℕ) :
    arcSites m (s % (2 * (m + 1))) d = arcSites m s d := by
  ext e
  simp only [arcSites, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [coreSiteMod_eq_iff, add_mod_mod_left]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [coreSiteMod_eq_iff, add_mod_mod_left]

private lemma openBlockArcs_len (k t n : ℕ) : (openBlockArcs k t n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [openBlockArcs, ih]; omega

private lemma openBlockArcs_sum (k t n : ℕ) :
    ((openBlockArcs k t n).map Prod.snd).sum = n * (2 * k + 1) := by
  induction n with
  | zero => simp [openBlockArcs]
  | succ n ih =>
    simp only [openBlockArcs, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    ring

private lemma openBlockArcs_mem_iff (k t n : ℕ) (a : ℕ × ℕ) :
    a ∈ openBlockArcs k t n ↔
      ∃ j < n, a = (t + j, k) ∨ a = (k + t + j, k + 1) := by
  induction n with
  | zero => simp [openBlockArcs]
  | succ n ih =>
    simp only [openBlockArcs, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨j, hj, h⟩ | h | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨n, by omega, Or.inl h⟩
      · exact ⟨n, by omega, Or.inr h⟩
    · rintro ⟨j, hj, h⟩
      by_cases hlt : j < n
      · exact Or.inl ⟨j, hlt, h⟩
      · have hjEq : j = n := by omega
        subst hjEq; rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

private lemma openBlockArcs_walk {m t n : ℕ} {P : Finset (Finset (ThetaSite m))}
    (hMem : ∀ a ∈ openBlockArcs (m + 1) t n, arcSites m a.1 a.2 ∈ P) :
    ∀ i (hi : i < ((openBlockArcs (m + 1) t n).map Prod.snd).length),
      arcSites m (t + (((openBlockArcs (m + 1) t n).map Prod.snd).take i).sum)
        (((openBlockArcs (m + 1) t n).map Prod.snd)[i]'hi) ∈ P := by
  let k := m + 1
  induction n with
  | zero => intro i hi; simp [openBlockArcs] at hi
  | succ n ih =>
    intro i hi
    have hLenPrev : ((openBlockArcs k t n).map Prod.snd).length = 2 * n := by
      simp [openBlockArcs_len]
    have hPrevMem : ∀ a ∈ openBlockArcs k t n, arcSites m a.1 a.2 ∈ P := fun a ha =>
      hMem a (by simp [openBlockArcs, k, ha])
    have hListEq : (openBlockArcs k t (n + 1)).map Prod.snd =
        (openBlockArcs k t n).map Prod.snd ++ [k, k + 1] := by
      simp [openBlockArcs]
    by_cases hlt : i < 2 * n
    · have hi' : i < ((openBlockArcs k t n).map Prod.snd).length := by omega
      have hTake : (((openBlockArcs k t (n + 1)).map Prod.snd).take i) =
          ((openBlockArcs k t n).map Prod.snd).take i := by
        rw [hListEq, List.take_append_of_le_length (by omega)]
      have hGet : ((openBlockArcs k t (n + 1)).map Prod.snd)[i]'hi =
          ((openBlockArcs k t n).map Prod.snd)[i]'hi' := by
        simp only [hListEq, List.getElem_append_left hi']
      rw [hTake, hGet]
      exact ih hPrevMem i hi'
    · by_cases hi0 : i = 2 * n
      · subst hi0
        have hTake : (((openBlockArcs k t (n + 1)).map Prod.snd).take (2 * n)) =
            (openBlockArcs k t n).map Prod.snd := by
          rw [hListEq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hGet : ((openBlockArcs k t (n + 1)).map Prod.snd)[2 * n]'hi = k := by
          simp only [hListEq, List.getElem_append_right (by omega : ((openBlockArcs k t n).map Prod.snd).length ≤ 2 * n),
            hLenPrev, Nat.sub_self, List.getElem_cons_zero]
        rw [hTake, hGet, openBlockArcs_sum]
        have hMod : (t + n * (2 * k + 1)) % (2 * k) = (t + n) % (2 * k) := by
          rw [show t + n * (2 * k + 1) = (t + n) + n * (2 * k) by ring, Nat.add_mul_mod_self_right]
        rw [← arcSites_mod_start, hMod, arcSites_mod_start]
        exact hMem (t + n, k) (by simp [openBlockArcs, k])
      · have hi1 : i = 2 * n + 1 := by
          rw [List.length_map, openBlockArcs_len] at hi; omega
        subst hi1
        have hTake : (((openBlockArcs k t (n + 1)).map Prod.snd).take (2 * n + 1)) =
            (openBlockArcs k t n).map Prod.snd ++ [k] := by
          rw [hListEq, List.take_append, hLenPrev, show 2 * n + 1 - 2 * n = 1 by omega,
            List.take_of_length_le (by omega)]
          rfl
        have hGet : ((openBlockArcs k t (n + 1)).map Prod.snd)[2 * n + 1]'hi = k + 1 := by
          simp only [hListEq, List.getElem_append_right (by omega : ((openBlockArcs k t n).map Prod.snd).length ≤ 2 * n + 1),
            hLenPrev, show 2 * n + 1 - 2 * n = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hTake, hGet, List.sum_append, openBlockArcs_sum]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        have hMod : (t + (n * (2 * k + 1) + k)) % (2 * k) = (k + t + n) % (2 * k) := by
          rw [show t + (n * (2 * k + 1) + k) = (k + t + n) + n * (2 * k) by ring,
            Nat.add_mul_mod_self_right]
        rw [← arcSites_mod_start, hMod, arcSites_mod_start]
        exact hMem (k + t + n, k + 1) (by simp [openBlockArcs, k])

/-- Any `separate` prime block `[t, t + p)` (`2 ≤ p ≤ m + 1`) yields a `ClosedArcWalk` winding `p` times! -/
def separateBlock_closedArcWalk {m t p : ℕ} (hp2 : 2 ≤ p) (hpk : p ≤ m + 1)
    {P : Finset (Finset (ThetaSite m))}
    (hMem : ∀ a ∈ blockArcs (m + 1) t p .separate, arcSites m a.1 a.2 ∈ P) :
    ClosedArcWalk m P t p where
  ds := (blockArcs (m + 1) t p .separate).map Prod.snd
  steps_pos := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨a, ha, rfl⟩
    simp only [blockArcs, List.mem_append, openBlockArcs_mem_iff, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with ⟨_, _, rfl | rfl⟩ | rfl | rfl <;> dsimp <;> omega
  steps_lt := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨a, ha, rfl⟩
    simp only [blockArcs, List.mem_append, openBlockArcs_mem_iff, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with ⟨_, _, rfl | rfl⟩ | rfl | rfl <;> dsimp <;> omega
  arcs_mem := by
    let k := m + 1
    intro i hi
    have hLenPrev : ((openBlockArcs k t (p - 1)).map Prod.snd).length = 2 * (p - 1) := by
      simp [openBlockArcs_len]
    have hListEq : (blockArcs k t p .separate).map Prod.snd =
        (openBlockArcs k t (p - 1)).map Prod.snd ++ [k, k + 1 - p] := by
      simp [blockArcs]
    have hOpenMem : ∀ a ∈ openBlockArcs k t (p - 1), arcSites m a.1 a.2 ∈ P := fun a ha =>
      hMem a (by simp [blockArcs, k, ha])
    by_cases hlt : i < 2 * (p - 1)
    · have hi' : i < ((openBlockArcs k t (p - 1)).map Prod.snd).length := by omega
      have hTake : ((blockArcs k t p .separate).map Prod.snd).take i =
          ((openBlockArcs k t (p - 1)).map Prod.snd).take i := by
        rw [hListEq, List.take_append_of_le_length (by omega)]
      have hGet : ((blockArcs k t p .separate).map Prod.snd)[i]'hi =
          ((openBlockArcs k t (p - 1)).map Prod.snd)[i]'hi' := by
        simp only [hListEq, List.getElem_append_left hi']
      rw [hTake, hGet]
      exact openBlockArcs_walk hOpenMem i hi'
    · by_cases hi0 : i = 2 * (p - 1)
      · subst hi0
        have hTake : ((blockArcs k t p .separate).map Prod.snd).take (2 * (p - 1)) =
            (openBlockArcs k t (p - 1)).map Prod.snd := by
          rw [hListEq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hGet : ((blockArcs k t p .separate).map Prod.snd)[2 * (p - 1)]'hi = k := by
          simp only [hListEq, List.getElem_append_right (by omega : ((openBlockArcs k t (p - 1)).map Prod.snd).length ≤ 2 * (p - 1)),
            hLenPrev, Nat.sub_self, List.getElem_cons_zero]
        rw [hTake, hGet, openBlockArcs_sum]
        have hMod : (t + (p - 1) * (2 * k + 1)) % (2 * k) = (t + (p - 1)) % (2 * k) := by
          rw [show t + (p - 1) * (2 * k + 1) = (t + (p - 1)) + (p - 1) * (2 * k) by ring,
            Nat.add_mul_mod_self_right]
        rw [← arcSites_mod_start, hMod, arcSites_mod_start]
        exact hMem (t + (p - 1), k) (by simp [blockArcs, k])
      · have hi1 : i = 2 * (p - 1) + 1 := by
          rw [hListEq, List.length_append, hLenPrev] at hi; simp at hi; omega
        subst hi1
        have hTake : ((blockArcs k t p .separate).map Prod.snd).take (2 * (p - 1) + 1) =
            (openBlockArcs k t (p - 1)).map Prod.snd ++ [k] := by
          rw [hListEq, List.take_append, hLenPrev, show 2 * (p - 1) + 1 - 2 * (p - 1) = 1 by omega,
            List.take_of_length_le (by omega)]
          rfl
        have hGet : ((blockArcs k t p .separate).map Prod.snd)[2 * (p - 1) + 1]'hi = k + 1 - p := by
          simp only [hListEq, List.getElem_append_right (by omega : ((openBlockArcs k t (p - 1)).map Prod.snd).length ≤ 2 * (p - 1) + 1),
            hLenPrev, show 2 * (p - 1) + 1 - 2 * (p - 1) = 1 by omega,
            List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hTake, hGet, List.sum_append, openBlockArcs_sum]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        have hMod : (t + ((p - 1) * (2 * k + 1) + k)) % (2 * k) = (k + t + (p - 1)) % (2 * k) := by
          rw [show t + ((p - 1) * (2 * k + 1) + k) = (k + t + (p - 1)) + (p - 1) * (2 * k) by ring,
            Nat.add_mul_mod_self_right]
        rw [← arcSites_mod_start, hMod, arcSites_mod_start]
        exact hMem (k + t + (p - 1), k + 1 - p) (by simp [blockArcs, k])
  total_len := by
    simp only [blockArcs, List.map_append, List.sum_append, openBlockArcs_sum,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    zify [(show 1 ≤ p by omega), (show p ≤ m + 1 + 1 by omega)]
    ring

/-- Any `mixed` prime block `[t, t + p)` (`2 ≤ p ≤ m + 1`) yields a `ClosedArcWalk` winding `p` times! -/
def mixedBlock_closedArcWalk {m t p : ℕ} (hp2 : 2 ≤ p) (hpk : p ≤ m + 1)
    {P : Finset (Finset (ThetaSite m))}
    (hMem : ∀ a ∈ blockArcs (m + 1) t p .mixed, arcSites m a.1 a.2 ∈ P) :
    ClosedArcWalk m P t p where
  ds := (blockArcs (m + 1) t p .mixed).map Prod.snd
  steps_pos := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨a, ha, rfl⟩
    simp only [blockArcs, List.mem_append, openBlockArcs_mem_iff, List.mem_singleton] at ha
    rcases ha with ⟨_, _, rfl | rfl⟩ | rfl <;> dsimp <;> omega
  steps_lt := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨a, ha, rfl⟩
    simp only [blockArcs, List.mem_append, openBlockArcs_mem_iff, List.mem_singleton] at ha
    rcases ha with ⟨_, _, rfl | rfl⟩ | rfl <;> dsimp <;> omega
  arcs_mem := by
    let k := m + 1
    intro i hi
    have hLenPrev : ((openBlockArcs k t (p - 1)).map Prod.snd).length = 2 * (p - 1) := by
      simp [openBlockArcs_len]
    have hListEq : (blockArcs k t p .mixed).map Prod.snd =
        (openBlockArcs k t (p - 1)).map Prod.snd ++ [2 * k + 1 - p] := by
      simp [blockArcs]
    have hOpenMem : ∀ a ∈ openBlockArcs k t (p - 1), arcSites m a.1 a.2 ∈ P := fun a ha =>
      hMem a (by simp [blockArcs, k, ha])
    by_cases hlt : i < 2 * (p - 1)
    · have hi' : i < ((openBlockArcs k t (p - 1)).map Prod.snd).length := by omega
      have hTake : ((blockArcs k t p .mixed).map Prod.snd).take i =
          ((openBlockArcs k t (p - 1)).map Prod.snd).take i := by
        rw [hListEq, List.take_append_of_le_length (by omega)]
      have hGet : ((blockArcs k t p .mixed).map Prod.snd)[i]'hi =
          ((openBlockArcs k t (p - 1)).map Prod.snd)[i]'hi' := by
        simp only [hListEq, List.getElem_append_left hi']
      rw [hTake, hGet]
      exact openBlockArcs_walk hOpenMem i hi'
    · have hi0 : i = 2 * (p - 1) := by
        rw [hListEq, List.length_append, hLenPrev] at hi; simp at hi; omega
      subst hi0
      have hTake : ((blockArcs k t p .mixed).map Prod.snd).take (2 * (p - 1)) =
          (openBlockArcs k t (p - 1)).map Prod.snd := by
        rw [hListEq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hGet : ((blockArcs k t p .mixed).map Prod.snd)[2 * (p - 1)]'hi = 2 * k + 1 - p := by
        simp only [hListEq, List.getElem_append_right (by omega : ((openBlockArcs k t (p - 1)).map Prod.snd).length ≤ 2 * (p - 1)),
          hLenPrev, Nat.sub_self, List.getElem_cons_zero]
      rw [hTake, hGet, openBlockArcs_sum]
      have hMod : (t + (p - 1) * (2 * k + 1)) % (2 * k) = (t + (p - 1)) % (2 * k) := by
        rw [show t + (p - 1) * (2 * k + 1) = (t + (p - 1)) + (p - 1) * (2 * k) by ring,
          Nat.add_mul_mod_self_right]
      rw [← arcSites_mod_start, hMod, arcSites_mod_start]
      exact hMem (t + (p - 1), 2 * k + 1 - p) (by simp [blockArcs, k])
  total_len := by
    simp only [blockArcs, List.map_append, List.sum_append, openBlockArcs_sum,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    zify [hp2, hpk, (show 1 ≤ p by omega), (show p ≤ 2 * (m + 1) + 1 by omega)]
    ring

/-- Every arc in an `openWalk` or `separate` prime block is a single-hub scope (contains at most one of `.src`, `.snk`). -/
lemma blockArcs_separate_no_both_hubs {m t p : ℕ} (hp2 : 2 ≤ p) (htp : t + p ≤ m + 1)
    {mode : BlockMode} (hNotMix : mode ≠ .mixed)
    {a : ℕ × ℕ} (ha : a ∈ blockArcs (m + 1) t p mode) :
    ¬ (.src ∈ arcSites m a.1 a.2 ∧ .snk ∈ arcSites m a.1 a.2) := by
  let k := m + 1
  have hNoSrc : ∀ s, s < k → .src ∉ arcSites m s k := by
    intro s hs hMem
    simp only [arcSites, Finset.mem_image, Finset.mem_range] at hMem
    rcases hMem with ⟨r, hr, hEq⟩
    have h1 := (coreSiteMod_eq_src_iff m _).mp hEq
    rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hNoSnk : ∀ s d, k ≤ s → s + d ≤ 2 * k + m → .snk ∉ arcSites m s d := by
    intro s d hs hsd hMem
    simp only [arcSites, Finset.mem_image, Finset.mem_range] at hMem
    rcases hMem with ⟨r, hr, hEq⟩
    have h1 := (coreSiteMod_eq_snk_iff m _).mp hEq
    by_cases hlt : s + r < 2 * k
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have hMod : (s + r) % (2 * k) = s + r - 2 * k := by
        have hEqS : s + r = (s + r - 2 * k) + 2 * k := by omega
        conv_lhs => rw [hEqS, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hMod] at h1; omega
  cases mode with
  | mixed => exact absurd rfl hNotMix
  | openWalk =>
    simp only [blockArcs, openBlockArcs_mem_iff] at ha
    rcases ha with ⟨j, hj, rfl | rfl⟩
    · intro h; exact hNoSrc (t + j) (by omega) h.1
    · intro h; exact hNoSnk (k + t + j) (k + 1) (by omega) (by omega) h.2
  | separate =>
    simp only [blockArcs, List.mem_append, openBlockArcs_mem_iff, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with ⟨j, hj, rfl | rfl⟩ | rfl | rfl
    · intro h; exact hNoSrc (t + j) (by omega) h.1
    · intro h; exact hNoSnk (k + t + j) (k + 1) (by omega) (by omega) h.2
    · intro h; exact hNoSrc (t + (p - 1)) (by omega) h.1
    · intro h; exact hNoSnk (k + t + (p - 1)) (k + 1 - p) (by omega) (by omega) h.2

/-- A mixed closing arc `arcSites m (t + (p - 1)) (2 * (m + 1) + 1 - p)` contains BOTH hubs `.src` and `.snk`! -/
lemma mixedClosingArc_has_both_hubs {m t p : ℕ} (hp2 : 2 ≤ p) (htp : t + p ≤ m + 1) :
    .src ∈ arcSites m (t + (p - 1)) (2 * (m + 1) + 1 - p) ∧
    .snk ∈ arcSites m (t + (p - 1)) (2 * (m + 1) + 1 - p) := by
  let k := m + 1
  constructor
  · simp only [arcSites, Finset.mem_image, Finset.mem_range]
    refine ⟨2 * m + 1 - (t + (p - 1)), by omega, (coreSiteMod_eq_src_iff m _).mpr ?_⟩
    rw [show t + (p - 1) + (2 * m + 1 - (t + (p - 1))) = 2 * m + 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  · simp only [arcSites, Finset.mem_image, Finset.mem_range]
    refine ⟨m - (t + (p - 1)), by omega, (coreSiteMod_eq_snk_iff m _).mpr ?_⟩
    rw [show t + (p - 1) + (m - (t + (p - 1))) = m by omega,
      Nat.mod_eq_of_lt (by omega)]

/-- Helper: `(Qinv ^ n) * (Q ^ n) = 1` when `Qinv * Q = 1`. -/
private lemma mat_pow_inv_mul {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι K} (h : A * B = 1) : ∀ n : ℕ, A ^ n * B ^ n = 1
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', pow_succ]
    calc A * A ^ n * (B ^ n * B)
        = A * (A ^ n * B ^ n) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mat_pow_inv_mul h n, Matrix.mul_one, h]

/-- Block-level gauge-compatibility check for a single prime block `[t, t + p)` under a gauge
`G` that equals `P ^ j * H * Qinv ^ j` at both `t + j` and `k + t + j` (`0 ≤ j < p`). -/
lemma blockArcs_gauge_ok {K : Type} [Field K] {m t p : ℕ} (hp2 : 2 ≤ p) (htp : t + p ≤ m + 1)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {P Q Qinv H : Matrix ι ι K} (hQR : Q * Qinv = 1) (hQL : Qinv * Q = 1)
    {G : Fin (2 * (m + 1)) → Matrix ι ι K}
    (hG_X : ∀ j < p, G ⟨(t + j) % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ = P ^ j * H * Qinv ^ j)
    (hG_Y : ∀ j < p, G ⟨(m + 1 + t + j) % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ = P ^ j * H * Qinv ^ j)
    {mode : BlockMode}
    (hClose : mode ≠ .openWalk → H * Q ^ p = P ^ p * H)
    {a : ℕ × ℕ} (ha : a ∈ blockArcs (m + 1) t p mode) :
    (1 ≤ a.2 ∧ a.2 < 2 * (m + 1)) ∧
    P ^ (seamCount (2 * (m + 1)) a.1 a.2) *
        G ⟨a.1 % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ =
      G ⟨(a.1 + a.2) % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩ *
        Q ^ (seamCount (2 * (m + 1)) a.1 a.2) := by
  let k := m + 1
  let L := 2 * k
  have hOpenCase : ∀ j < p - 1,
      ((1 ≤ k ∧ k < L) ∧
        P ^ seamCount L (t + j) k * G ⟨(t + j) % L, Nat.mod_lt _ (by omega)⟩ =
          G ⟨(t + j + k) % L, Nat.mod_lt _ (by omega)⟩ * Q ^ seamCount L (t + j) k) ∧
      ((1 ≤ k + 1 ∧ k + 1 < L) ∧
        P ^ seamCount L (k + t + j) (k + 1) * G ⟨(k + t + j) % L, Nat.mod_lt _ (by omega)⟩ =
          G ⟨(k + t + j + (k + 1)) % L, Nat.mod_lt _ (by omega)⟩ * Q ^ seamCount L (k + t + j) (k + 1)) := by
    intro j hj
    constructor
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hFinY : (⟨(t + j + k) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(k + t + j) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; congr 1; omega)
      rw [seamCount_eq_zero (show t + j + k < L by omega), pow_zero, pow_zero,
        Matrix.one_mul, Matrix.mul_one, hG_X j (by omega), hFinY, hG_Y j (by omega)]
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [seamCount_eq_one (show k + t + j < L by omega) (show L ≤ k + t + j + (k + 1) by omega)
        (show k + t + j + (k + 1) < 2 * L by omega), pow_one, pow_one, hG_Y j (by omega)]
      have hEnd : (k + t + j + (k + 1)) % L = (t + (j + 1)) % L := by
        rw [show k + t + j + (k + 1) = (t + (j + 1)) + L by omega, Nat.add_mod_right]
      have hFinEnd : (⟨(k + t + j + (k + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(t + (j + 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hEnd
      rw [hFinEnd, hG_X (j + 1) (by omega), pow_succ', pow_succ]
      calc P * (P ^ j * H * Qinv ^ j)
          = (P * P ^ j) * H * Qinv ^ j := by simp only [Matrix.mul_assoc]
        _ = (P * P ^ j) * H * (Qinv ^ j * (Qinv * Q)) := by rw [hQL, Matrix.mul_one]
        _ = (P * P ^ j) * H * (Qinv ^ j * Qinv) * Q := by simp only [Matrix.mul_assoc]
  have hCloseEq : mode ≠ .openWalk →
      P * (P ^ (p - 1) * H * Qinv ^ (p - 1)) = H * Q := by
    intro hNM
    have hC := hClose hNM
    have hp1 : p - 1 + 1 = p := by omega
    have hPpow : P * P ^ (p - 1) = P ^ p := by rw [← pow_succ', hp1]
    have hQpow : Q ^ p = Q * Q ^ (p - 1) := by rw [← pow_succ', hp1]
    calc P * (P ^ (p - 1) * H * Qinv ^ (p - 1))
        = (P * P ^ (p - 1)) * H * Qinv ^ (p - 1) := by simp only [Matrix.mul_assoc]
      _ = (P ^ p * H) * Qinv ^ (p - 1) := by rw [hPpow]
      _ = (H * Q ^ p) * Qinv ^ (p - 1) := by rw [← hC]
      _ = H * Q * (Q ^ (p - 1) * Qinv ^ (p - 1)) := by rw [hQpow]; simp only [Matrix.mul_assoc]
      _ = H * Q := by rw [mat_pow_inv_mul hQR (p - 1), Matrix.mul_one]
  cases mode with
  | openWalk =>
    simp only [blockArcs, openBlockArcs_mem_iff] at ha
    rcases ha with ⟨j, hj, rfl | rfl⟩
    · exact (hOpenCase j hj).1
    · exact (hOpenCase j hj).2
  | separate =>
    simp only [blockArcs, List.mem_append, openBlockArcs_mem_iff, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with ⟨j, hj, rfl | rfl⟩ | rfl | rfl
    · exact (hOpenCase j hj).1
    · exact (hOpenCase j hj).2
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hFinY : (⟨(t + (p - 1) + k) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(k + t + (p - 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; congr 1; omega)
      rw [seamCount_eq_zero (show t + (p - 1) + k < L by omega), pow_zero, pow_zero,
        Matrix.one_mul, Matrix.mul_one, hG_X (p - 1) (by omega), hFinY, hG_Y (p - 1) (by omega)]
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [seamCount_eq_one (show k + t + (p - 1) < L by omega)
        (show L ≤ k + t + (p - 1) + (k + 1 - p) by omega)
        (show k + t + (p - 1) + (k + 1 - p) < 2 * L by omega), pow_one, pow_one,
        hG_Y (p - 1) (by omega)]
      have hEnd : (k + t + (p - 1) + (k + 1 - p)) % L = (t + 0) % L := by
        rw [show k + t + (p - 1) + (k + 1 - p) = (t + 0) + L by omega, Nat.add_mod_right]
      have hFinEnd : (⟨(k + t + (p - 1) + (k + 1 - p)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(t + 0) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hEnd
      rw [hFinEnd, hG_X 0 (by omega), pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
      exact hCloseEq (by decide)
  | mixed =>
    simp only [blockArcs, List.mem_append, openBlockArcs_mem_iff, List.mem_singleton] at ha
    rcases ha with ⟨j, hj, rfl | rfl⟩ | rfl
    · exact (hOpenCase j hj).1
    · exact (hOpenCase j hj).2
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [seamCount_eq_one (show t + (p - 1) < L by omega)
        (show L ≤ t + (p - 1) + (2 * k + 1 - p) by omega)
        (show t + (p - 1) + (2 * k + 1 - p) < 2 * L by omega), pow_one, pow_one,
        hG_X (p - 1) (by omega)]
      have hEnd : (t + (p - 1) + (2 * k + 1 - p)) % L = (t + 0) % L := by
        rw [show t + (p - 1) + (2 * k + 1 - p) = (t + 0) + L by omega, Nat.add_mod_right]
      have hFinEnd : (⟨(t + (p - 1) + (2 * k + 1 - p)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(t + 0) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hEnd
      rw [hFinEnd, hG_X 0 (by omega), pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
      exact hCloseEq (by decide)

end CoreCycleTwinEngine

/-! ==========================================================================
## Part 4 — Purely Algebraic Matrix Witnesses (`d = 2` over `ℚ`; `d = 4, 8` over `ℝ` & `ℂ`)
========================================================================== -/

section AlgebraicMatrixWitnesses

/-- Complex conjugation helper (no extra imports). -/
private def cConj (z : ℂ) : ℂ := ⟨z.re, -z.im⟩

private lemma cConj_mul (z w : ℂ) : cConj (z * w) = cConj z * cConj w := by
  apply Complex.ext
  · simp [cConj]
  · simp [cConj]; ring

private lemma cConj_pow (z : ℂ) : ∀ n : ℕ, cConj (z ^ n) = (cConj z) ^ n
  | 0 => by apply Complex.ext <;> simp [cConj]
  | n + 1 => by rw [pow_succ, pow_succ, cConj_mul, cConj_pow z n]

private lemma cConj_neg (z : ℂ) : cConj (-z) = -cConj z := by
  apply Complex.ext <;> simp [cConj]

private lemma cConj_neg_one : cConj (-1) = -1 := by
  apply Complex.ext <;> simp [cConj]

private lemma cConj_cConj (z : ℂ) : cConj (cConj z) = z := by
  apply Complex.ext <;> simp [cConj]

private lemma mul_cConj_of_normSq_one {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) :
    z * cConj z = 1 := by
  apply Complex.ext <;> simp [cConj] <;> linarith

private lemma cConj_mul_of_normSq_one {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) :
    cConj z * z = 1 := by
  rw [mul_comm]; exact mul_cConj_of_normSq_one h

/-- Canonical ring embedding `ℝ →+* ℂ` (used to pushforward real witnesses to `ℂ`). -/
private def realToComplexHom : ℝ →+* ℂ where
  toFun := fun r => (r : ℂ)
  map_one' := by simp
  map_mul' := fun x y => by simp
  map_zero' := by simp
  map_add' := fun x y => by simp

/-- Real `2 × 2` representation of `ℂ`: `Rmat (a + bi) = [[a, -b], [b, a]]`. -/
private def Rmat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![z.re, -z.im], ![z.im, z.re]]

/-- Reflection matrix `Smat = diag(1, -1)` implementing complex conjugation on `Rmat`. -/
private def Smat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 0], ![0, -1]]

private lemma Rmat_one : Rmat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rmat]

private lemma Rmat_neg (z : ℂ) : Rmat (-z) = -Rmat z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rmat]

private lemma Rmat_mul (z w : ℂ) : Rmat (z * w) = Rmat z * Rmat w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma Rmat_pow (z : ℂ) : ∀ n : ℕ, Rmat (z ^ n) = (Rmat z) ^ n
  | 0 => by simp [Rmat_one]
  | n + 1 => by rw [pow_succ, pow_succ, Rmat_mul, Rmat_pow z n]

private lemma Rmat_trace (z : ℂ) : (Rmat z).trace = 2 * z.re := by
  simp [Rmat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring

private lemma Smat_mul_Smat : Smat * Smat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma Smat_mul_Rmat (z : ℂ) : Smat * Rmat z = Rmat (cConj z) * Smat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Smat, Rmat, cConj, Matrix.mul_apply, Fin.sum_univ_two]

/-- Block-diagonal `2n × 2n` real matrix on `Fin n × Fin 2`. -/
private def bDiag {n : ℕ} (D : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun p q => if p.1 = q.1 then D p.1 p.2 q.2 else 0

/-- Block-permutation `2n × 2n` real matrix on `Fin n × Fin 2` with block factor `M`. -/
private def bPerm {n : ℕ} (σ : Fin n → Fin n) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun p q => if q.1 = σ p.1 then M p.2 q.2 else 0

private lemma bDiag_one {n : ℕ} : bDiag (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [bDiag, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> simp [hij]

private lemma bDiag_mul {n : ℕ} (D₁ D₂ : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    bDiag D₁ * bDiag D₂ = bDiag (fun i => D₁ i * D₂ i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [bDiag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hki; simp [Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bDiag_pow {n : ℕ} (D : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ k : ℕ, (bDiag D) ^ k = bDiag (fun i => (D i) ^ k)
  | 0 => by simp [bDiag_one]
  | k + 1 => by rw [pow_succ, bDiag_pow D k, bDiag_mul]; rfl

private lemma bDiag_trace {n : ℕ} (D : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    (bDiag D).trace = ∑ i : Fin n, (D i).trace := by
  simp [bDiag, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

private lemma bPerm_mul_self {n : ℕ} {σ : Fin n → Fin n} (hσ : Function.Involutive σ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M * M = 1) :
    bPerm σ M * bPerm σ M = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [bPerm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte, hσ i]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, true_and]
      have h1 := congrFun (congrFun hM a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    · have hij : i ≠ j := fun h => hji h.symm
      simp [hji, hij]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bPerm_mul_bDiag {n : ℕ} (σ : Fin n → Fin n) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (D D' : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i : Fin n, M * D (σ i) = D' i * M) :
    bPerm σ M * bDiag D = bDiag D' * bPerm σ M := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [bPerm, bDiag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (σ i), Finset.sum_eq_single i]
  · by_cases hj : j = σ i
    · subst hj; simp only [↓reduceIte]
      have hEq := congrFun (congrFun (h i) a) b
      simpa [Matrix.mul_apply] using hEq
    · have hne : σ i ≠ j := fun h => hj h.symm
      simp [hj, hne]
  · intro k _ hki; simp [Ne.symm hki]
  · intro hM; exact absurd (Finset.mem_univ _) hM
  · intro k _ hk; simp [hk]
  · intro hM; exact absurd (Finset.mem_univ _) hM

/-! ### Algebraic Unit Roots `u₂, u₃, u₅, u₇` (Zero `Mathlib.Analysis`) -/

private def u2 : ℂ := ⟨0, 1⟩

private noncomputable def u3 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private noncomputable def alpha5 : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def c5 : ℝ := alpha5 / 2
private noncomputable def s5 : ℝ := Real.sqrt (1 - c5 ^ 2)
private noncomputable def u5 : ℂ := ⟨c5, s5⟩

private noncomputable def t7 : ℝ := Classical.choose (exists_real_cubic_root (-7 / 3) (7 / 27))
private noncomputable def alpha7 : ℝ := t7 + 1 / 3
private noncomputable def c7 : ℝ := alpha7 / 2
private noncomputable def s7 : ℝ := Real.sqrt (1 - c7 ^ 2)
private noncomputable def u7 : ℂ := ⟨c7, s7⟩

private lemma u2_normSq : u2.re ^ 2 + u2.im ^ 2 = 1 := by simp [u2]
private lemma u2_sq : u2 ^ 2 = -1 := by
  apply Complex.ext <;> simp [pow_two, u2]

private lemma s3_pos : 0 < u3.im := by
  dsimp [u3]; have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); linarith

private lemma u3_normSq : u3.re ^ 2 + u3.im ^ 2 = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp [u3]; linear_combination (1 / 4 : ℝ) * hs

private lemma u3_cube : u3 ^ 3 = -1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : u3 ^ 3 = u3 * (u3 * u3) := by ring
  rw [h3]
  apply Complex.ext
  · simp only [u3, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re]
    linear_combination (-3 / 8 : ℝ) * hs
  · simp only [u3, Complex.mul_re, Complex.mul_im, Complex.neg_im, Complex.one_im]
    linear_combination (-1 / 8 : ℝ) * Real.sqrt 3 * hs

private lemma alpha5_eq : alpha5 ^ 2 - alpha5 - 1 = 0 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [alpha5]; linear_combination (1 / 4 : ℝ) * hs

private lemma one_sub_c5_sq_pos : 0 < 1 - c5 ^ 2 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlt : Real.sqrt 5 < 3 := by nlinarith
  dsimp [c5, alpha5]; nlinarith

private lemma s5_sq : s5 ^ 2 = 1 - c5 ^ 2 := Real.sq_sqrt (le_of_lt one_sub_c5_sq_pos)
private lemma s5_pos : 0 < s5 := Real.sqrt_pos.mpr one_sub_c5_sq_pos

private lemma u5_normSq : u5.re ^ 2 + u5.im ^ 2 = 1 := by
  dsimp [u5]; linarith [s5_sq]

private lemma u5_pow5 : u5 ^ 5 = -1 := by
  have hsq : s5 ^ 2 = 1 - c5 ^ 2 := s5_sq
  have ha : (2 * c5) ^ 2 - (2 * c5) - 1 = 0 := by
    have : 2 * c5 = alpha5 := by dsimp [c5]; ring
    rw [this]; exact alpha5_eq
  have hRePoly : c5 ^ 5 - 10 * c5 ^ 3 * s5 ^ 2 + 5 * c5 * s5 ^ 4 = -1 := by
    linear_combination (-10 * c5 ^ 3 + 5 * c5 * (1 - c5 ^ 2 + s5 ^ 2)) * hsq +
      (1 / 2 : ℝ) * (2 * c5 + 2) * ((2 * c5) ^ 2 - 2 * c5 - 1) * ha
  have hImPoly : 5 * c5 ^ 4 * s5 - 10 * c5 ^ 2 * s5 ^ 3 + s5 ^ 5 = 0 := by
    linear_combination (-10 * c5 ^ 2 * s5 + s5 * (1 - c5 ^ 2 + s5 ^ 2)) * hsq +
      s5 * ((2 * c5) ^ 2 + 2 * c5 - 1) * ha
  have hExp : u5 ^ 5 =
      ⟨c5 ^ 5 - 10 * c5 ^ 3 * s5 ^ 2 + 5 * c5 * s5 ^ 4,
       5 * c5 ^ 4 * s5 - 10 * c5 ^ 2 * s5 ^ 3 + s5 ^ 5⟩ := by
    have h5 : u5 ^ 5 = u5 * (u5 * (u5 * (u5 * u5))) := by ring
    rw [h5]; apply Complex.ext <;> simp [u5] <;> ring
  rw [hExp]
  apply Complex.ext
  · simpa using hRePoly
  · simpa using hImPoly

private lemma alpha7_eq : alpha7 ^ 3 - alpha7 ^ 2 - 2 * alpha7 + 1 = 0 := by
  have ht : t7 ^ 3 + (-7 / 3) * t7 + 7 / 27 = 0 :=
    Classical.choose_spec (exists_real_cubic_root (-7 / 3) (7 / 27))
  dsimp [alpha7]; linear_combination ht

private lemma one_sub_c7_sq_pos : 0 < 1 - c7 ^ 2 := by
  have ha := alpha7_eq
  have hlt2 : alpha7 < 2 := by
    by_contra hge; push Not at hge
    have h1 : 0 ≤ alpha7 * (alpha7 - 2) * (alpha7 + 1) := by nlinarith
    nlinarith
  have hgt2 : -2 < alpha7 := by
    by_contra hle; push Not at hle
    have h1 : (alpha7 + 2) * ((alpha7 - 3 / 2) ^ 2 + 7 / 4) ≤ 0 := by
      nlinarith [sq_nonneg (alpha7 - 3 / 2)]
    nlinarith
  dsimp [c7]; nlinarith

private lemma s7_sq : s7 ^ 2 = 1 - c7 ^ 2 := Real.sq_sqrt (le_of_lt one_sub_c7_sq_pos)
private lemma s7_pos : 0 < s7 := Real.sqrt_pos.mpr one_sub_c7_sq_pos

private lemma u7_normSq : u7.re ^ 2 + u7.im ^ 2 = 1 := by
  dsimp [u7]; linarith [s7_sq]

private lemma u7_pow7 : u7 ^ 7 = -1 := by
  have hsq : s7 ^ 2 = 1 - c7 ^ 2 := s7_sq
  have ha : (2 * c7) ^ 3 - (2 * c7) ^ 2 - 2 * (2 * c7) + 1 = 0 := by
    have : 2 * c7 = alpha7 := by dsimp [c7]; ring
    rw [this]; exact alpha7_eq
  have hRePoly : c7 ^ 7 - 21 * c7 ^ 5 * s7 ^ 2 + 35 * c7 ^ 3 * s7 ^ 4 - 7 * c7 * s7 ^ 6 = -1 := by
    linear_combination
      (-21 * c7 ^ 5 + 35 * c7 ^ 3 * (s7 ^ 2 + 1 - c7 ^ 2) -
        7 * c7 * (s7 ^ 4 + s7 ^ 2 * (1 - c7 ^ 2) + (1 - c7 ^ 2) ^ 2)) * hsq +
      (1 / 2 : ℝ) * (2 * c7 + 2) * ((2 * c7) ^ 3 - (2 * c7) ^ 2 - 2 * (2 * c7) + 1) * ha
  have hImPoly : 7 * c7 ^ 6 * s7 - 35 * c7 ^ 4 * s7 ^ 3 + 21 * c7 ^ 2 * s7 ^ 5 - s7 ^ 7 = 0 := by
    linear_combination
      (-35 * c7 ^ 4 * s7 + 21 * c7 ^ 2 * s7 * (s7 ^ 2 + 1 - c7 ^ 2) -
        s7 * (s7 ^ 4 + s7 ^ 2 * (1 - c7 ^ 2) + (1 - c7 ^ 2) ^ 2)) * hsq +
      s7 * ((2 * c7) ^ 3 + (2 * c7) ^ 2 - 2 * (2 * c7) - 1) * ha
  have hExp : u7 ^ 7 =
      ⟨c7 ^ 7 - 21 * c7 ^ 5 * s7 ^ 2 + 35 * c7 ^ 3 * s7 ^ 4 - 7 * c7 * s7 ^ 6,
       7 * c7 ^ 6 * s7 - 35 * c7 ^ 4 * s7 ^ 3 + 21 * c7 ^ 2 * s7 ^ 5 - s7 ^ 7⟩ := by
    have h7 : u7 ^ 7 = u7 * (u7 * (u7 * (u7 * (u7 * (u7 * u7))))) := by ring
    rw [h7]; apply Complex.ext <;> simp [u7] <;> ring
  rw [hExp]
  apply Complex.ext
  · simpa using hRePoly
  · simpa using hImPoly

/-! ### Explicit `d = 2` Rational Witness for `{2, 3}` -/

private def P2Q : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![(3 : ℚ), -3], ![1, 3]]
private def P2Qinv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![(1 / 4 : ℚ), 1 / 4], ![-1 / 12, 1 / 4]]
private def Q2Q : Matrix (Fin 2) (Fin 2) ℚ := -P2Q
private def Q2Qinv : Matrix (Fin 2) (Fin 2) ℚ := -P2Qinv
private def H2_2Q : Matrix (Fin 2) (Fin 2) ℚ := 1
private def H2_3Q : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![(1 : ℚ), 0], ![0, -1]]

private lemma P2Q_mul_inv : P2Q * P2Qinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P2Q, P2Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma P2Qinv_mul : P2Qinv * P2Q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P2Q, P2Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma Q2Q_mul_inv : Q2Q * Q2Qinv = 1 := by
  simp [Q2Q, Q2Qinv, P2Q_mul_inv]

private lemma Q2Qinv_mul : Q2Qinv * Q2Q = 1 := by
  simp [Q2Q, Q2Qinv, P2Qinv_mul]

private lemma H2_3Q_sq : H2_3Q * H2_3Q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H2_3Q, Matrix.mul_apply, Fin.sum_univ_two]

private lemma P2Q_trace_ne_Q2Q : P2Q.trace ≠ Q2Q.trace := by
  simp [P2Q, Q2Q, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num

private lemma H2_2Q_conj : H2_2Q * Q2Q ^ 2 = P2Q ^ 2 * H2_2Q := by
  simp [H2_2Q, Q2Q, pow_two]

private lemma H2_3Q_conj : H2_3Q * Q2Q ^ 3 = P2Q ^ 3 * H2_3Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2_3Q, Q2Q, P2Q, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-! ### Explicit `d = 4` Real Witness for `{2, 3, 5}` -/

private noncomputable def z4_0 : ℂ := u3 * u5
private noncomputable def z4_1 : ℂ := u3 * cConj u5

private lemma z4_0_normSq : z4_0.re ^ 2 + z4_0.im ^ 2 = 1 := by
  have h := congrArg Complex.re (show z4_0 * cConj z4_0 = 1 by
    dsimp [z4_0]; rw [cConj_mul]
    calc u3 * u5 * (cConj u3 * cConj u5) = (u3 * cConj u3) * (u5 * cConj u5) := by ring
      _ = 1 * 1 := by rw [mul_cConj_of_normSq_one u3_normSq, mul_cConj_of_normSq_one u5_normSq]
      _ = 1 := one_mul 1)
  simpa [cConj, pow_two] using h

private lemma z4_1_normSq : z4_1.re ^ 2 + z4_1.im ^ 2 = 1 := by
  have h := congrArg Complex.re (show z4_1 * cConj z4_1 = 1 by
    dsimp [z4_1]; rw [cConj_mul, cConj_cConj]
    calc u3 * cConj u5 * (cConj u3 * u5) = (u3 * cConj u3) * (cConj u5 * u5) := by ring
      _ = 1 * 1 := by rw [mul_cConj_of_normSq_one u3_normSq, cConj_mul_of_normSq_one u5_normSq]
      _ = 1 := one_mul 1)
  simpa [cConj, pow_two] using h

private noncomputable def w4 : Fin 2 → ℂ
  | 0 => z4_0
  | 1 => -z4_1

private noncomputable def v4 : Fin 2 → ℂ
  | 0 => -z4_0
  | 1 => z4_1

private lemma w4_normSq (i : Fin 2) : (w4 i).re ^ 2 + (w4 i).im ^ 2 = 1 := by
  fin_cases i
  · exact z4_0_normSq
  · simpa [w4, neg_sq] using z4_1_normSq

private lemma v4_normSq (i : Fin 2) : (v4 i).re ^ 2 + (v4 i).im ^ 2 = 1 := by
  fin_cases i
  · simpa [v4, neg_sq] using z4_0_normSq
  · exact z4_1_normSq

private noncomputable def P4R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  bDiag (fun i => Rmat (w4 i))

private noncomputable def P4Rinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  bDiag (fun i => Rmat (cConj (w4 i)))

private noncomputable def Q4R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  bDiag (fun i => Rmat (v4 i))

private noncomputable def Q4Rinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  bDiag (fun i => Rmat (cConj (v4 i)))

private def swap2 : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

private lemma swap2_invol : Function.Involutive swap2 := fun i => by fin_cases i <;> rfl

private def H4_2R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
private def H4_3R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := bPerm swap2 Smat
private def H4_5R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := bPerm swap2 1

private lemma P4R_mul_inv : P4R * P4Rinv = 1 := by
  rw [P4R, P4Rinv, bDiag_mul, ← bDiag_one]
  congr 1; funext i
  rw [← Rmat_mul, mul_cConj_of_normSq_one (w4_normSq i), Rmat_one]

private lemma P4Rinv_mul : P4Rinv * P4R = 1 := by
  rw [P4R, P4Rinv, bDiag_mul, ← bDiag_one]
  congr 1; funext i
  rw [← Rmat_mul, cConj_mul_of_normSq_one (w4_normSq i), Rmat_one]

private lemma Q4R_mul_inv : Q4R * Q4Rinv = 1 := by
  rw [Q4R, Q4Rinv, bDiag_mul, ← bDiag_one]
  congr 1; funext i
  rw [← Rmat_mul, mul_cConj_of_normSq_one (v4_normSq i), Rmat_one]

private lemma Q4Rinv_mul : Q4Rinv * Q4R = 1 := by
  rw [Q4R, Q4Rinv, bDiag_mul, ← bDiag_one]
  congr 1; funext i
  rw [← Rmat_mul, cConj_mul_of_normSq_one (v4_normSq i), Rmat_one]

private lemma H4_3R_sq : H4_3R * H4_3R = 1 := bPerm_mul_self swap2_invol Smat_mul_Smat
private lemma H4_5R_sq : H4_5R * H4_5R = 1 := bPerm_mul_self swap2_invol (Matrix.one_mul 1)

private lemma P4R_trace_ne_Q4R : P4R.trace ≠ Q4R.trace := by
  rw [P4R, Q4R, bDiag_trace, bDiag_trace, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [w4, v4, Rmat_trace, Complex.neg_re, z4_0, z4_1, Complex.mul_re, cConj]
  have h1 : 0 < u3.im * u5.im := mul_pos s3_pos s5_pos
  linarith

private lemma H4_2R_conj : H4_2R * Q4R ^ 2 = P4R ^ 2 * H4_2R := by
  simp only [H4_2R, Matrix.one_mul, Matrix.mul_one, P4R, Q4R, bDiag_pow]
  congr 1; funext i
  rw [← Rmat_pow, ← Rmat_pow]
  refine congrArg Rmat ?_
  fin_cases i <;> simp only [w4, v4, neg_sq]

private lemma H4_3R_conj : H4_3R * Q4R ^ 3 = P4R ^ 3 * H4_3R := by
  have hz3 : cConj (z4_1 ^ 3) = z4_0 ^ 3 := by
    rw [z4_1, z4_0, mul_pow, mul_pow, u3_cube, cConj_mul, cConj_neg_one, cConj_pow, cConj_cConj]
  have hz3' : cConj (z4_0 ^ 3) = z4_1 ^ 3 := by rw [← hz3, cConj_cConj]
  have hz3_neg : cConj ((-z4_0) ^ 3) = (-z4_1) ^ 3 := by
    rw [show (-z4_0) ^ 3 = -(z4_0 ^ 3) by ring, show (-z4_1) ^ 3 = -(z4_1 ^ 3) by ring,
      cConj_neg, hz3']
  rw [H4_3R, P4R, Q4R, bDiag_pow, bDiag_pow]
  apply bPerm_mul_bDiag
  intro i
  rw [← Rmat_pow, ← Rmat_pow, Smat_mul_Rmat]
  refine congrArg (fun M => M * Smat) (congrArg Rmat ?_)
  fin_cases i
  · exact hz3
  · exact hz3_neg

private lemma H4_5R_conj : H4_5R * Q4R ^ 5 = P4R ^ 5 * H4_5R := by
  have hz5 : z4_1 ^ 5 = z4_0 ^ 5 := by
    rw [z4_1, z4_0, mul_pow, mul_pow, ← cConj_pow, u5_pow5, cConj_neg_one]
  rw [H4_5R, P4R, Q4R, bDiag_pow, bDiag_pow]
  apply bPerm_mul_bDiag
  intro i
  rw [Matrix.one_mul, Matrix.mul_one, ← Rmat_pow, ← Rmat_pow]
  refine congrArg Rmat ?_
  fin_cases i
  · exact hz5
  · change (-z4_0) ^ 5 = (-z4_1) ^ 5
    rw [show (-z4_0) ^ 5 = -(z4_0 ^ 5) by ring, show (-z4_1) ^ 5 = -(z4_1 ^ 5) by ring, hz5]

/-! ### Explicit `d = 8` Real Witness for `{2, 3, 5, 7}` -/

private noncomputable def w8 : Fin 4 → ℂ
  | 0 => u2 * u3 * u5 * u7
  | 1 => u2 * u3 * cConj u5 * cConj u7
  | 2 => u2 * cConj u3 * u5 * cConj u7
  | 3 => u2 * cConj u3 * cConj u5 * u7

private noncomputable def v8 (i : Fin 4) : ℂ := -cConj (w8 i)

private lemma w8_normSq (i : Fin 4) : (w8 i).re ^ 2 + (w8 i).im ^ 2 = 1 := by
  have h1 : w8 i * cConj (w8 i) = 1 := by
    have h2 := mul_cConj_of_normSq_one u2_normSq
    have h3 := mul_cConj_of_normSq_one u3_normSq
    have h5 := mul_cConj_of_normSq_one u5_normSq
    have h7 := mul_cConj_of_normSq_one u7_normSq
    have h3' := cConj_mul_of_normSq_one u3_normSq
    have h5' := cConj_mul_of_normSq_one u5_normSq
    have h7' := cConj_mul_of_normSq_one u7_normSq
    fin_cases i <;>
      simp only [w8, cConj_mul, cConj_cConj]
    · calc u2 * u3 * u5 * u7 * (cConj u2 * cConj u3 * cConj u5 * cConj u7)
          = (u2 * cConj u2) * (u3 * cConj u3) * (u5 * cConj u5) * (u7 * cConj u7) := by ring
        _ = 1 := by rw [h2, h3, h5, h7]; ring
    · calc u2 * u3 * cConj u5 * cConj u7 * (cConj u2 * cConj u3 * u5 * u7)
          = (u2 * cConj u2) * (u3 * cConj u3) * (cConj u5 * u5) * (cConj u7 * u7) := by ring
        _ = 1 := by rw [h2, h3, h5', h7']; ring
    · calc u2 * cConj u3 * u5 * cConj u7 * (cConj u2 * u3 * cConj u5 * u7)
          = (u2 * cConj u2) * (cConj u3 * u3) * (u5 * cConj u5) * (cConj u7 * u7) := by ring
        _ = 1 := by rw [h2, h3', h5, h7']; ring
    · calc u2 * cConj u3 * cConj u5 * u7 * (cConj u2 * u3 * u5 * cConj u7)
          = (u2 * cConj u2) * (cConj u3 * u3) * (cConj u5 * u5) * (u7 * cConj u7) := by ring
        _ = 1 := by rw [h2, h3', h5', h7]; ring
  have hRe := congrArg Complex.re h1
  simpa [cConj, pow_two] using hRe

private lemma v8_normSq (i : Fin 4) : (v8 i).re ^ 2 + (v8 i).im ^ 2 = 1 := by
  have h := w8_normSq i
  simp only [v8, cConj, Complex.neg_re, Complex.neg_im, neg_sq]
  exact h

private lemma v8_explicit (i : Fin 4) :
    v8 i = match i with
      | 0 => u2 * cConj u3 * cConj u5 * cConj u7
      | 1 => u2 * cConj u3 * u5 * u7
      | 2 => u2 * u3 * cConj u5 * u7
      | 3 => u2 * u3 * u5 * cConj u7 := by
  have hu2 : -cConj u2 = u2 := by apply Complex.ext <;> simp [u2, cConj]
  fin_cases i <;> simp only [v8, w8, cConj_mul, cConj_cConj, ← neg_mul, hu2]

private noncomputable def P8R : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  bDiag (fun i => Rmat (w8 i))

private noncomputable def P8Rinv : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  bDiag (fun i => Rmat (cConj (w8 i)))

private noncomputable def Q8R : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  bDiag (fun i => Rmat (v8 i))

private noncomputable def Q8Rinv : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  bDiag (fun i => Rmat (cConj (v8 i)))

private def perm3_8 : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

private def perm5_8 : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

private def perm7_8 : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0

private lemma perm3_8_invol : Function.Involutive perm3_8 := fun i => by fin_cases i <;> rfl
private lemma perm5_8_invol : Function.Involutive perm5_8 := fun i => by fin_cases i <;> rfl
private lemma perm7_8_invol : Function.Involutive perm7_8 := fun i => by fin_cases i <;> rfl

private def H8_2R : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := bPerm id Smat
private def H8_3R : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := bPerm perm3_8 1
private def H8_5R : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := bPerm perm5_8 1
private def H8_7R : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := bPerm perm7_8 1

private lemma P8R_mul_inv : P8R * P8Rinv = 1 := by
  rw [P8R, P8Rinv, bDiag_mul, ← bDiag_one]
  congr 1; funext i
  rw [← Rmat_mul, mul_cConj_of_normSq_one (w8_normSq i), Rmat_one]

private lemma P8Rinv_mul : P8Rinv * P8R = 1 := by
  rw [P8R, P8Rinv, bDiag_mul, ← bDiag_one]
  congr 1; funext i
  rw [← Rmat_mul, cConj_mul_of_normSq_one (w8_normSq i), Rmat_one]

private lemma Q8R_mul_inv : Q8R * Q8Rinv = 1 := by
  rw [Q8R, Q8Rinv, bDiag_mul, ← bDiag_one]
  congr 1; funext i
  rw [← Rmat_mul, mul_cConj_of_normSq_one (v8_normSq i), Rmat_one]

private lemma Q8Rinv_mul : Q8Rinv * Q8R = 1 := by
  rw [Q8R, Q8Rinv, bDiag_mul, ← bDiag_one]
  congr 1; funext i
  rw [← Rmat_mul, cConj_mul_of_normSq_one (v8_normSq i), Rmat_one]

private lemma H8_2R_sq : H8_2R * H8_2R = 1 := bPerm_mul_self (fun _ => rfl) Smat_mul_Smat
private lemma H8_3R_sq : H8_3R * H8_3R = 1 := bPerm_mul_self perm3_8_invol (Matrix.one_mul 1)
private lemma H8_5R_sq : H8_5R * H8_5R = 1 := bPerm_mul_self perm5_8_invol (Matrix.one_mul 1)
private lemma H8_7R_sq : H8_7R * H8_7R = 1 := bPerm_mul_self perm7_8_invol (Matrix.one_mul 1)

private lemma P8R_trace_ne_Q8R : P8R.trace ≠ Q8R.trace := by
  have hSumW : (∑ i : Fin 4, (w8 i).re) = 4 * u3.im * u5.im * u7.im := by
    rw [Fin.sum_univ_four]
    simp only [w8, u2, cConj, Complex.mul_re, Complex.mul_im]
    ring
  have hTrP : P8R.trace = 8 * u3.im * u5.im * u7.im := by
    rw [P8R, bDiag_trace]
    simp only [Rmat_trace, ← Finset.mul_sum, hSumW]; ring
  have hTrQ : Q8R.trace = -(8 * u3.im * u5.im * u7.im) := by
    rw [Q8R, bDiag_trace]
    have hVre : ∀ i : Fin 4, (v8 i).re = -(w8 i).re := fun i => by simp [v8, cConj]
    simp only [Rmat_trace, hVre, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum, hSumW]; ring
  rw [hTrP, hTrQ]
  have hPos : 0 < u3.im * u5.im * u7.im := mul_pos (mul_pos s3_pos s5_pos) s7_pos
  linarith

private lemma H8_2R_conj : H8_2R * Q8R ^ 2 = P8R ^ 2 * H8_2R := by
  rw [H8_2R, P8R, Q8R, bDiag_pow, bDiag_pow]
  apply bPerm_mul_bDiag
  intro i
  simp only [id_eq, ← Rmat_pow, Smat_mul_Rmat]
  refine congrArg (fun M => M * Smat) (congrArg Rmat ?_)
  rw [v8, neg_sq, ← cConj_pow, cConj_cConj]

private lemma H8_3R_conj : H8_3R * Q8R ^ 3 = P8R ^ 3 * H8_3R := by
  have hc3 : (cConj u3) ^ 3 = u3 ^ 3 := by rw [← cConj_pow, u3_cube, cConj_neg_one]
  rw [H8_3R, P8R, Q8R, bDiag_pow, bDiag_pow]
  apply bPerm_mul_bDiag
  intro i
  simp only [Matrix.one_mul, Matrix.mul_one, ← Rmat_pow]
  refine congrArg Rmat ?_
  fin_cases i <;> simp only [perm3_8, v8_explicit, w8, mul_pow, hc3]

private lemma H8_5R_conj : H8_5R * Q8R ^ 5 = P8R ^ 5 * H8_5R := by
  have hc5 : (cConj u5) ^ 5 = u5 ^ 5 := by rw [← cConj_pow, u5_pow5, cConj_neg_one]
  rw [H8_5R, P8R, Q8R, bDiag_pow, bDiag_pow]
  apply bPerm_mul_bDiag
  intro i
  simp only [Matrix.one_mul, Matrix.mul_one, ← Rmat_pow]
  refine congrArg Rmat ?_
  fin_cases i <;> simp only [perm5_8, v8_explicit, w8, mul_pow, hc5]

private lemma H8_7R_conj : H8_7R * Q8R ^ 7 = P8R ^ 7 * H8_7R := by
  have hc7 : (cConj u7) ^ 7 = u7 ^ 7 := by rw [← cConj_pow, u7_pow7, cConj_neg_one]
  rw [H8_7R, P8R, Q8R, bDiag_pow, bDiag_pow]
  apply bPerm_mul_bDiag
  intro i
  simp only [Matrix.one_mul, Matrix.mul_one, ← Rmat_pow]
  refine congrArg Rmat ?_
  fin_cases i <;> simp only [perm7_8, v8_explicit, w8, mul_pow, hc7]

end AlgebraicMatrixWitnesses

/-! ==========================================================================
## Part 5 — Sharp Mixed-Scope Width Jumps: `Θ(10,10,10)` (`2 → 4`) & `Θ(17,17,17)` (`4 → 8`)
========================================================================== -/

section ConcreteWidthJumps

/-- Two-sided inverse identity for any block-propagated gauge `P ^ n * H * Qinv ^ n`. -/
private lemma blockGauge_inv {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {P Pinv Q Qinv H : Matrix ι ι K}
    (hPR : P * Pinv = 1) (hPL : Pinv * P = 1)
    (hQR : Q * Qinv = 1) (hQL : Qinv * Q = 1)
    (hH2 : H * H = 1) (n : ℕ) :
    (Q ^ n * H * Pinv ^ n) * (P ^ n * H * Qinv ^ n) = 1 ∧
    (P ^ n * H * Qinv ^ n) * (Q ^ n * H * Pinv ^ n) = 1 := by
  constructor
  · calc Q ^ n * H * Pinv ^ n * (P ^ n * H * Qinv ^ n)
        = Q ^ n * (H * (Pinv ^ n * P ^ n) * H) * Qinv ^ n := by simp only [Matrix.mul_assoc]
      _ = Q ^ n * Qinv ^ n := by rw [mat_pow_inv_mul hPL, Matrix.mul_one, hH2, Matrix.mul_one]
      _ = 1 := mat_pow_inv_mul hQR n
  · calc P ^ n * H * Qinv ^ n * (Q ^ n * H * Pinv ^ n)
        = P ^ n * (H * (Qinv ^ n * Q ^ n) * H) * Pinv ^ n := by simp only [Matrix.mul_assoc]
      _ = P ^ n * Pinv ^ n := by rw [mat_pow_inv_mul hQL, Matrix.mul_one, hH2, Matrix.mul_one]
      _ = 1 := mat_pow_inv_mul hPR n

/-! ### Part 5A — `Θ(10,10,10)`: Sharp Jump `2 → 4` from ONE Mixed Scope -/

/-- `Θ(10,10,10)` hypergraph (`m = 9` internal sites = `10` edges per arm). -/
abbrev theta10Inc := thetaInc 9

/-- Directed core arcs of the base separate-hub suite on `Θ(10,10,10)`:
blocks `(0, 2)` separate, `(2, 3)` separate, `(5, 5)` open. -/
def theta10BaseArcs : Finset (ℕ × ℕ) :=
  (blockArcs 10 0 2 .separate ++ blockArcs 10 2 3 .separate ++ blockArcs 10 5 5 .openWalk).toFinset

/-- The single added mixed scope `X_9 → X_5` (`arcSites 9 9 16`) closing the `p = 5` walk. -/
def theta10MixedScope : Finset (ThetaSite 9) := arcSites 9 9 16

/-- Base separate-hub premise suite on `Θ(10,10,10)` (spectator interior + separate-hub core arcs). -/
def theta10BasePrem : Finset (Finset (ThetaSite 9)) :=
  insert (spectatorSites 9) (theta10BaseArcs.image (fun p => arcSites 9 p.1 p.2))

/-- Mixed premise suite on `Θ(10,10,10)`: base suite plus ONE mixed scope `theta10MixedScope`. -/
def theta10MixedPrem : Finset (Finset (ThetaSite 9)) :=
  insert theta10MixedScope theta10BasePrem

private def theta10MixedArcs : Finset (ℕ × ℕ) :=
  (blockArcs 10 0 2 .separate ++ blockArcs 10 2 3 .separate ++ blockArcs 10 5 5 .mixed).toFinset

private lemma blockArcs_mixed_eq (k t p : ℕ) :
    blockArcs k t p .mixed = blockArcs k t p .openWalk ++ [(t + (p - 1), 2 * k + 1 - p)] := rfl

private lemma theta10MixedPrem_eq :
    theta10MixedPrem = insert (spectatorSites 9) (theta10MixedArcs.image (fun p => arcSites 9 p.1 p.2)) := by
  ext A
  simp only [theta10MixedPrem, theta10BasePrem, theta10MixedScope, theta10BaseArcs, theta10MixedArcs,
    Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_append, blockArcs_mixed_eq,
    List.mem_singleton]
  constructor
  · rintro (rfl | rfl | ⟨a, h, rfl⟩)
    · exact Or.inr ⟨(9, 16), Or.inr (Or.inr rfl), rfl⟩
    · exact Or.inl rfl
    · rcases h with (h1 | h2) | h3
      · exact Or.inr ⟨a, Or.inl (Or.inl h1), rfl⟩
      · exact Or.inr ⟨a, Or.inl (Or.inr h2), rfl⟩
      · exact Or.inr ⟨a, Or.inr (Or.inl h3), rfl⟩
  · rintro (rfl | ⟨a, h, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases h with (h1 | h2) | (h3 | rfl)
      · exact Or.inr (Or.inr ⟨a, Or.inl (Or.inl h1), rfl⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inl (Or.inr h2), rfl⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inr h3, rfl⟩)
      · exact Or.inl rfl

/-- Every scope in `theta10BasePrem` is a separate-hub scope (contains at most one of `.src`, `.snk`). -/
theorem theta10_base_all_separate :
    ∀ A ∈ theta10BasePrem, ¬ (.src ∈ A ∧ .snk ∈ A) := by
  intro A hA
  rcases Finset.mem_insert.mp hA with rfl | hImg
  · intro h; simp [spectatorSites] at h
  · rcases Finset.mem_image.mp hImg with ⟨a, ha, rfl⟩
    simp only [theta10BaseArcs, List.mem_toFinset, List.mem_append] at ha
    rcases ha with (h1 | h2) | h3
    · exact blockArcs_separate_no_both_hubs (by omega) (by omega) (by decide) h1
    · exact blockArcs_separate_no_both_hubs (by omega) (by omega) (by decide) h2
    · exact blockArcs_separate_no_both_hubs (by omega) (by omega) (by decide) h3

/-- The single added scope `theta10MixedScope` contains BOTH hubs `.src` and `.snk`. -/
theorem theta10_mixedScope_has_both_hubs :
    .src ∈ theta10MixedScope ∧ .snk ∈ theta10MixedScope :=
  mixedClosingArc_has_both_hubs (m := 9) (t := 5) (p := 5) (by omega) (by omega)

/-- Base suite on `Θ(10,10,10)` rules out width `1` over EVERY characteristic-0 field `K`. -/
theorem theta10_base_not_twinLE_one {K : Type} [Field K] [CharZero K] :
    ¬ TwinLE K theta10Inc theta10BasePrem 1 := by
  let p : Fin 2 → ℕ := fun i => match i.val with | 0 => 2 | _ => 3
  let s : Fin 2 → ℕ := fun i => match i.val with | 0 => 0 | _ => 2
  have hSpec : spectatorSites 9 ∈ theta10BasePrem := Finset.mem_insert_self _ _
  have hB2 : ∀ a ∈ blockArcs 10 0 2 .separate, arcSites 9 a.1 a.2 ∈ theta10BasePrem := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta10BaseArcs, ha], rfl⟩)
  have hB3 : ∀ a ∈ blockArcs 10 2 3 .separate, arcSites 9 a.1 a.2 ∈ theta10BasePrem := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta10BaseArcs, ha], rfl⟩)
  let W : ∀ j : Fin 2, ClosedArcWalk 9 theta10BasePrem (s j) (p j) := fun j =>
    match j with
    | ⟨0, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB2
    | ⟨1, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB3
  have h := theta_primeWinding_not_twinLE (K := K) (m := 9) (r := 2) (by omega) (by omega)
    theta10BasePrem hSpec p (fun i => by fin_cases i <;> decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide) s W
  simpa using h

/-- **HEADLINE (`theta10_base_twin_dim2`):**
The separate-hub base suite on `Θ(10,10,10)` separates at width `2` over `ℚ` (integer matrices!),
and hence also over BOTH `ℝ` and `ℂ`! -/
theorem theta10_base_twin_dim2 :
    TwinLE ℚ theta10Inc theta10BasePrem 2 ∧
    TwinLE ℝ theta10Inc theta10BasePrem 2 ∧
    TwinLE ℂ theta10Inc theta10BasePrem 2 := by
  have hQ : TwinLE ℚ theta10Inc theta10BasePrem 2 := by
    let G : Fin 20 → Matrix (Fin 2) (Fin 2) ℚ := fun j =>
      let x := j.val % 10
      if x < 2 then P2Q ^ x * H2_2Q * Q2Qinv ^ x
      else if x < 5 then P2Q ^ (x - 2) * H2_3Q * Q2Qinv ^ (x - 2)
      else P2Q ^ (x - 5) * (1 : Matrix (Fin 2) (Fin 2) ℚ) * Q2Qinv ^ (x - 5)
    let Ginv : Fin 20 → Matrix (Fin 2) (Fin 2) ℚ := fun j =>
      let x := j.val % 10
      if x < 2 then Q2Q ^ x * H2_2Q * P2Qinv ^ x
      else if x < 5 then Q2Q ^ (x - 2) * H2_3Q * P2Qinv ^ (x - 2)
      else Q2Q ^ (x - 5) * (1 : Matrix (Fin 2) (Fin 2) ℚ) * P2Qinv ^ (x - 5)
    have hGL : ∀ j : Fin 20, Ginv j * G j = 1 := fun j => by
      dsimp only [G, Ginv]; split_ifs
      · exact (blockGauge_inv P2Q_mul_inv P2Qinv_mul Q2Q_mul_inv Q2Qinv_mul (Matrix.one_mul 1) _).1
      · exact (blockGauge_inv P2Q_mul_inv P2Qinv_mul Q2Q_mul_inv Q2Qinv_mul H2_3Q_sq _).1
      · exact (blockGauge_inv P2Q_mul_inv P2Qinv_mul Q2Q_mul_inv Q2Qinv_mul (Matrix.one_mul 1) _).1
    have hGR : ∀ j : Fin 20, G j * Ginv j = 1 := fun j => by
      dsimp only [G, Ginv]; split_ifs
      · exact (blockGauge_inv P2Q_mul_inv P2Qinv_mul Q2Q_mul_inv Q2Qinv_mul (Matrix.one_mul 1) _).2
      · exact (blockGauge_inv P2Q_mul_inv P2Qinv_mul Q2Q_mul_inv Q2Qinv_mul H2_3Q_sq _).2
      · exact (blockGauge_inv P2Q_mul_inv P2Qinv_mul Q2Q_mul_inv Q2Qinv_mul (Matrix.one_mul 1) _).2
    have hAll : ∀ a ∈ theta10BaseArcs,
        (1 ≤ a.2 ∧ a.2 < 20) ∧
        P2Q ^ seamCount 20 a.1 a.2 * G ⟨a.1 % 20, Nat.mod_lt _ (by omega)⟩ =
          G ⟨(a.1 + a.2) % 20, Nat.mod_lt _ (by omega)⟩ * Q2Q ^ seamCount 20 a.1 a.2 := by
      intro a ha
      simp only [theta10BaseArcs, List.mem_toFinset, List.mem_append] at ha
      rcases ha with (h1 | h2) | h3
      · exact blockArcs_gauge_ok (m := 9) (t := 0) (p := 2) (by omega) (by omega)
          Q2Q_mul_inv Q2Qinv_mul
          (fun j hj => by
            have hx : (0 + j) % (2 * (9 + 1)) % 10 = j := by omega
            dsimp only [G]; rw [hx]; simp only [hj, ↓reduceIte])
          (fun j hj => by
            have hy : (9 + 1 + 0 + j) % (2 * (9 + 1)) % 10 = j := by omega
            dsimp only [G]; rw [hy]; simp only [hj, ↓reduceIte])
          (fun _ => H2_2Q_conj) h1
      · exact blockArcs_gauge_ok (m := 9) (t := 2) (p := 3) (by omega) (by omega)
          Q2Q_mul_inv Q2Qinv_mul
          (fun j hj => by
            have hx : (2 + j) % (2 * (9 + 1)) % 10 = 2 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (9 + 1 + 2 + j) % (2 * (9 + 1)) % 10 = 2 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun _ => H2_3Q_conj) h2
      · exact blockArcs_gauge_ok (m := 9) (t := 5) (p := 5) (by omega) (by omega)
          Q2Q_mul_inv Q2Qinv_mul
          (fun j hj => by
            have hx : (5 + j) % (2 * (9 + 1)) % 10 = 5 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (9 + 1 + 5 + j) % (2 * (9 + 1)) % 10 = 5 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun h => absurd rfl h) h3
    exact coreCycleGauge_twinLE (m := 9) (d := 2) (by omega) (by omega) (by simp)
      P2Q Q2Q P2Q_trace_ne_Q2Q G Ginv hGL hGR theta10BaseArcs
      (fun a ha => (hAll a ha).1) (fun a ha => (hAll a ha).2)
  exact ⟨hQ, twinLE_of_rat hQ, twinLE_of_rat hQ⟩

/-- Adding ONE mixed scope to `theta10BasePrem` eliminates EVERY separating twin of width `≤ 3`
over EVERY characteristic-0 field `K` (including `ℝ` and `ℂ`), even with arbitrary rectangular/singular spectator! -/
theorem theta10_mixed_not_twinLE_three {K : Type} [Field K] [CharZero K] :
    ¬ TwinLE K theta10Inc theta10MixedPrem 3 := by
  let p : Fin 3 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 3 | _ => 5
  let s : Fin 3 → ℕ := fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 5
  have hSpec : spectatorSites 9 ∈ theta10MixedPrem := by rw [theta10MixedPrem_eq]; exact Finset.mem_insert_self _ _
  have hB2 : ∀ a ∈ blockArcs 10 0 2 .separate, arcSites 9 a.1 a.2 ∈ theta10MixedPrem := fun a ha => by
    rw [theta10MixedPrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta10MixedArcs, ha], rfl⟩)
  have hB3 : ∀ a ∈ blockArcs 10 2 3 .separate, arcSites 9 a.1 a.2 ∈ theta10MixedPrem := fun a ha => by
    rw [theta10MixedPrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta10MixedArcs, ha], rfl⟩)
  have hB5 : ∀ a ∈ blockArcs 10 5 5 .mixed, arcSites 9 a.1 a.2 ∈ theta10MixedPrem := fun a ha => by
    rw [theta10MixedPrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta10MixedArcs, ha], rfl⟩)
  let W : ∀ j : Fin 3, ClosedArcWalk 9 theta10MixedPrem (s j) (p j) := fun j =>
    match j with
    | ⟨0, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB2
    | ⟨1, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB3
    | ⟨2, _⟩ => mixedBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB5
  have h := theta_primeWinding_not_twinLE (K := K) (m := 9) (r := 3) (by omega) (by omega)
    theta10MixedPrem hSpec p (fun i => by fin_cases i <;> decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide) s W
  simpa using h

/-- **HEADLINE (`theta10_mixed_not_twinLE_three_real`):**
Over `ℝ`, `theta10MixedPrem` has NO separating twin of width `≤ 3`. -/
theorem theta10_mixed_not_twinLE_three_real :
    ¬ TwinLE ℝ theta10Inc theta10MixedPrem 3 :=
  theta10_mixed_not_twinLE_three (K := ℝ)

/-- **HEADLINE (`theta10_mixed_not_twinLE_three_complex`):**
Over `ℂ`, `theta10MixedPrem` has NO separating twin of width `≤ 3`. -/
theorem theta10_mixed_not_twinLE_three_complex :
    ¬ TwinLE ℂ theta10Inc theta10MixedPrem 3 :=
  theta10_mixed_not_twinLE_three (K := ℂ)

/-- **HEADLINE (`theta10_mixed_twin_dim4`):**
Explicit finite-order block-rotation / signed-permutation separating twin attaining width `4`
for `theta10MixedPrem` over BOTH `ℝ` and `ℂ`! -/
theorem theta10_mixed_twin_dim4 :
    TwinLE ℝ theta10Inc theta10MixedPrem 4 ∧
    TwinLE ℂ theta10Inc theta10MixedPrem 4 := by
  have hR : TwinLE ℝ theta10Inc theta10MixedPrem 4 := by
    rw [theta10MixedPrem_eq]
    let G : Fin 20 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun j =>
      let x := j.val % 10
      if x < 2 then P4R ^ x * H4_2R * Q4Rinv ^ x
      else if x < 5 then P4R ^ (x - 2) * H4_3R * Q4Rinv ^ (x - 2)
      else P4R ^ (x - 5) * H4_5R * Q4Rinv ^ (x - 5)
    let Ginv : Fin 20 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun j =>
      let x := j.val % 10
      if x < 2 then Q4R ^ x * H4_2R * P4Rinv ^ x
      else if x < 5 then Q4R ^ (x - 2) * H4_3R * P4Rinv ^ (x - 2)
      else Q4R ^ (x - 5) * H4_5R * P4Rinv ^ (x - 5)
    have hGL : ∀ j : Fin 20, Ginv j * G j = 1 := fun j => by
      dsimp only [G, Ginv]; split_ifs
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul (Matrix.one_mul 1) _).1
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul H4_3R_sq _).1
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul H4_5R_sq _).1
    have hGR : ∀ j : Fin 20, G j * Ginv j = 1 := fun j => by
      dsimp only [G, Ginv]; split_ifs
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul (Matrix.one_mul 1) _).2
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul H4_3R_sq _).2
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul H4_5R_sq _).2
    have hAll : ∀ a ∈ theta10MixedArcs,
        (1 ≤ a.2 ∧ a.2 < 20) ∧
        P4R ^ seamCount 20 a.1 a.2 * G ⟨a.1 % 20, Nat.mod_lt _ (by omega)⟩ =
          G ⟨(a.1 + a.2) % 20, Nat.mod_lt _ (by omega)⟩ * Q4R ^ seamCount 20 a.1 a.2 := by
      intro a ha
      simp only [theta10MixedArcs, List.mem_toFinset, List.mem_append] at ha
      rcases ha with (h1 | h2) | h3
      · exact blockArcs_gauge_ok (m := 9) (t := 0) (p := 2) (by omega) (by omega)
          Q4R_mul_inv Q4Rinv_mul
          (fun j hj => by
            have hx : (0 + j) % (2 * (9 + 1)) % 10 = j := by omega
            dsimp only [G]; rw [hx]; simp only [hj, ↓reduceIte])
          (fun j hj => by
            have hy : (9 + 1 + 0 + j) % (2 * (9 + 1)) % 10 = j := by omega
            dsimp only [G]; rw [hy]; simp only [hj, ↓reduceIte])
          (fun _ => H4_2R_conj) h1
      · exact blockArcs_gauge_ok (m := 9) (t := 2) (p := 3) (by omega) (by omega)
          Q4R_mul_inv Q4Rinv_mul
          (fun j hj => by
            have hx : (2 + j) % (2 * (9 + 1)) % 10 = 2 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (9 + 1 + 2 + j) % (2 * (9 + 1)) % 10 = 2 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun _ => H4_3R_conj) h2
      · exact blockArcs_gauge_ok (m := 9) (t := 5) (p := 5) (by omega) (by omega)
          Q4R_mul_inv Q4Rinv_mul
          (fun j hj => by
            have hx : (5 + j) % (2 * (9 + 1)) % 10 = 5 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (9 + 1 + 5 + j) % (2 * (9 + 1)) % 10 = 5 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun _ => H4_5R_conj) h3
    exact coreCycleGauge_twinLE (m := 9) (d := 4) (by omega) (by omega) (by simp)
      P4R Q4R P4R_trace_ne_Q4R G Ginv hGL hGR theta10MixedArcs
      (fun a ha => (hAll a ha).1) (fun a ha => (hAll a ha).2)
  exact ⟨hR, TCSharpDimJumpAndFieldSqrtNegOne.twinLE_of_ringHom realToComplexHom hR⟩

/-- **HEADLINE THEOREM (`theta10_mixed_sharp_jump_2_to_4`):**
On `Θ(10,10,10)`, adding ONE connected mixed scope (`theta10MixedScope`) to the separate-hub
base suite (`theta10BasePrem`) sharply doubles the minimum separating wire width from **`2` to `4`**
over BOTH `ℝ` and `ℂ`! -/
theorem theta10_mixed_sharp_jump_2_to_4 :
    (∀ A ∈ theta10BasePrem, ¬ (.src ∈ A ∧ .snk ∈ A)) ∧
    (.src ∈ theta10MixedScope ∧ .snk ∈ theta10MixedScope) ∧
    (¬ TwinLE ℝ theta10Inc theta10BasePrem 1 ∧ TwinLE ℝ theta10Inc theta10BasePrem 2) ∧
    (¬ TwinLE ℂ theta10Inc theta10BasePrem 1 ∧ TwinLE ℂ theta10Inc theta10BasePrem 2) ∧
    (¬ TwinLE ℝ theta10Inc theta10MixedPrem 3 ∧ TwinLE ℝ theta10Inc theta10MixedPrem 4) ∧
    (¬ TwinLE ℂ theta10Inc theta10MixedPrem 3 ∧ TwinLE ℂ theta10Inc theta10MixedPrem 4) :=
  ⟨theta10_base_all_separate,
   theta10_mixedScope_has_both_hubs,
   ⟨theta10_base_not_twinLE_one, theta10_base_twin_dim2.2.1⟩,
   ⟨theta10_base_not_twinLE_one, theta10_base_twin_dim2.2.2⟩,
   ⟨theta10_mixed_not_twinLE_three_real, theta10_mixed_twin_dim4.1⟩,
   ⟨theta10_mixed_not_twinLE_three_complex, theta10_mixed_twin_dim4.2⟩⟩

/-! ### Part 5B — `Θ(17,17,17)`: Sharp Jump `4 → 8` from ONE Mixed Scope -/

/-- `Θ(17,17,17)` hypergraph (`m = 16` internal sites = `17` edges per arm). -/
abbrev theta17Inc := thetaInc 16

/-- Directed core arcs of the base separate-hub suite on `Θ(17,17,17)`:
blocks `(0, 2)`, `(2, 3)`, `(5, 5)` separate, `(10, 7)` open. -/
def theta17BaseArcs : Finset (ℕ × ℕ) :=
  (blockArcs 17 0 2 .separate ++ blockArcs 17 2 3 .separate ++
   blockArcs 17 5 5 .separate ++ blockArcs 17 10 7 .openWalk).toFinset

/-- The single added mixed scope `X_16 → X_10` (`arcSites 16 16 28`) closing the `p = 7` walk. -/
def theta17MixedScope : Finset (ThetaSite 16) := arcSites 16 16 28

/-- Base separate-hub premise suite on `Θ(17,17,17)`. -/
def theta17BasePrem : Finset (Finset (ThetaSite 16)) :=
  insert (spectatorSites 16) (theta17BaseArcs.image (fun p => arcSites 16 p.1 p.2))

/-- Mixed premise suite on `Θ(17,17,17)`: base suite plus ONE mixed scope `theta17MixedScope`. -/
def theta17MixedPrem : Finset (Finset (ThetaSite 16)) :=
  insert theta17MixedScope theta17BasePrem

private def theta17MixedArcs : Finset (ℕ × ℕ) :=
  (blockArcs 17 0 2 .separate ++ blockArcs 17 2 3 .separate ++
   blockArcs 17 5 5 .separate ++ blockArcs 17 10 7 .mixed).toFinset

private lemma theta17MixedPrem_eq :
    theta17MixedPrem = insert (spectatorSites 16) (theta17MixedArcs.image (fun p => arcSites 16 p.1 p.2)) := by
  ext A
  simp only [theta17MixedPrem, theta17BasePrem, theta17MixedScope, theta17BaseArcs, theta17MixedArcs,
    Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_append, blockArcs_mixed_eq,
    List.mem_singleton]
  constructor
  · rintro (rfl | rfl | ⟨a, h, rfl⟩)
    · exact Or.inr ⟨(16, 28), Or.inr (Or.inr rfl), rfl⟩
    · exact Or.inl rfl
    · rcases h with ((h1 | h2) | h3) | h4
      · exact Or.inr ⟨a, Or.inl (Or.inl (Or.inl h1)), rfl⟩
      · exact Or.inr ⟨a, Or.inl (Or.inl (Or.inr h2)), rfl⟩
      · exact Or.inr ⟨a, Or.inl (Or.inr h3), rfl⟩
      · exact Or.inr ⟨a, Or.inr (Or.inl h4), rfl⟩
  · rintro (rfl | ⟨a, h, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases h with ((h1 | h2) | h3) | (h4 | rfl)
      · exact Or.inr (Or.inr ⟨a, Or.inl (Or.inl (Or.inl h1)), rfl⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inl (Or.inl (Or.inr h2)), rfl⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inl (Or.inr h3), rfl⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inr h4, rfl⟩)
      · exact Or.inl rfl

/-- Every scope in `theta17BasePrem` is a separate-hub scope (contains at most one of `.src`, `.snk`). -/
theorem theta17_base_all_separate :
    ∀ A ∈ theta17BasePrem, ¬ (.src ∈ A ∧ .snk ∈ A) := by
  intro A hA
  rcases Finset.mem_insert.mp hA with rfl | hImg
  · intro h; simp [spectatorSites] at h
  · rcases Finset.mem_image.mp hImg with ⟨a, ha, rfl⟩
    simp only [theta17BaseArcs, List.mem_toFinset, List.mem_append] at ha
    rcases ha with ((h1 | h2) | h3) | h4
    · exact blockArcs_separate_no_both_hubs (by omega) (by omega) (by decide) h1
    · exact blockArcs_separate_no_both_hubs (by omega) (by omega) (by decide) h2
    · exact blockArcs_separate_no_both_hubs (by omega) (by omega) (by decide) h3
    · exact blockArcs_separate_no_both_hubs (by omega) (by omega) (by decide) h4

/-- The single added scope `theta17MixedScope` contains BOTH hubs `.src` and `.snk`. -/
theorem theta17_mixedScope_has_both_hubs :
    .src ∈ theta17MixedScope ∧ .snk ∈ theta17MixedScope :=
  mixedClosingArc_has_both_hubs (m := 16) (t := 10) (p := 7) (by omega) (by omega)

/-- Base suite on `Θ(17,17,17)` rules out width `≤ 3` over EVERY characteristic-0 field `K`. -/
theorem theta17_base_not_twinLE_three {K : Type} [Field K] [CharZero K] :
    ¬ TwinLE K theta17Inc theta17BasePrem 3 := by
  let p : Fin 3 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 3 | _ => 5
  let s : Fin 3 → ℕ := fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 5
  have hSpec : spectatorSites 16 ∈ theta17BasePrem := Finset.mem_insert_self _ _
  have hB2 : ∀ a ∈ blockArcs 17 0 2 .separate, arcSites 16 a.1 a.2 ∈ theta17BasePrem := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta17BaseArcs, ha], rfl⟩)
  have hB3 : ∀ a ∈ blockArcs 17 2 3 .separate, arcSites 16 a.1 a.2 ∈ theta17BasePrem := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta17BaseArcs, ha], rfl⟩)
  have hB5 : ∀ a ∈ blockArcs 17 5 5 .separate, arcSites 16 a.1 a.2 ∈ theta17BasePrem := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta17BaseArcs, ha], rfl⟩)
  let W : ∀ j : Fin 3, ClosedArcWalk 16 theta17BasePrem (s j) (p j) := fun j =>
    match j with
    | ⟨0, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB2
    | ⟨1, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB3
    | ⟨2, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB5
  have h := theta_primeWinding_not_twinLE (K := K) (m := 16) (r := 3) (by omega) (by omega)
    theta17BasePrem hSpec p (fun i => by fin_cases i <;> decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide) s W
  simpa using h

/-- **HEADLINE (`theta17_base_twin_dim4`):**
The separate-hub base suite on `Θ(17,17,17)` separates at width `4` over BOTH `ℝ` and `ℂ`! -/
theorem theta17_base_twin_dim4 :
    TwinLE ℝ theta17Inc theta17BasePrem 4 ∧
    TwinLE ℂ theta17Inc theta17BasePrem 4 := by
  have hR : TwinLE ℝ theta17Inc theta17BasePrem 4 := by
    let G : Fin 34 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun j =>
      let x := j.val % 17
      if x < 2 then P4R ^ x * H4_2R * Q4Rinv ^ x
      else if x < 5 then P4R ^ (x - 2) * H4_3R * Q4Rinv ^ (x - 2)
      else if x < 10 then P4R ^ (x - 5) * H4_5R * Q4Rinv ^ (x - 5)
      else P4R ^ (x - 10) * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) * Q4Rinv ^ (x - 10)
    let Ginv : Fin 34 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun j =>
      let x := j.val % 17
      if x < 2 then Q4R ^ x * H4_2R * P4Rinv ^ x
      else if x < 5 then Q4R ^ (x - 2) * H4_3R * P4Rinv ^ (x - 2)
      else if x < 10 then Q4R ^ (x - 5) * H4_5R * P4Rinv ^ (x - 5)
      else Q4R ^ (x - 10) * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) * P4Rinv ^ (x - 10)
    have hGL : ∀ j : Fin 34, Ginv j * G j = 1 := fun j => by
      dsimp only [G, Ginv]; split_ifs
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul (Matrix.one_mul 1) _).1
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul H4_3R_sq _).1
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul H4_5R_sq _).1
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul (Matrix.one_mul 1) _).1
    have hGR : ∀ j : Fin 34, G j * Ginv j = 1 := fun j => by
      dsimp only [G, Ginv]; split_ifs
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul (Matrix.one_mul 1) _).2
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul H4_3R_sq _).2
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul H4_5R_sq _).2
      · exact (blockGauge_inv P4R_mul_inv P4Rinv_mul Q4R_mul_inv Q4Rinv_mul (Matrix.one_mul 1) _).2
    have hAll : ∀ a ∈ theta17BaseArcs,
        (1 ≤ a.2 ∧ a.2 < 34) ∧
        P4R ^ seamCount 34 a.1 a.2 * G ⟨a.1 % 34, Nat.mod_lt _ (by omega)⟩ =
          G ⟨(a.1 + a.2) % 34, Nat.mod_lt _ (by omega)⟩ * Q4R ^ seamCount 34 a.1 a.2 := by
      intro a ha
      simp only [theta17BaseArcs, List.mem_toFinset, List.mem_append] at ha
      rcases ha with ((h1 | h2) | h3) | h4
      · exact blockArcs_gauge_ok (m := 16) (t := 0) (p := 2) (by omega) (by omega)
          Q4R_mul_inv Q4Rinv_mul
          (fun j hj => by
            have hx : (0 + j) % (2 * (16 + 1)) % 17 = j := by omega
            dsimp only [G]; rw [hx]; simp only [hj, ↓reduceIte])
          (fun j hj => by
            have hy : (16 + 1 + 0 + j) % (2 * (16 + 1)) % 17 = j := by omega
            dsimp only [G]; rw [hy]; simp only [hj, ↓reduceIte])
          (fun _ => H4_2R_conj) h1
      · exact blockArcs_gauge_ok (m := 16) (t := 2) (p := 3) (by omega) (by omega)
          Q4R_mul_inv Q4Rinv_mul
          (fun j hj => by
            have hx : (2 + j) % (2 * (16 + 1)) % 17 = 2 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (16 + 1 + 2 + j) % (2 * (16 + 1)) % 17 = 2 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun _ => H4_3R_conj) h2
      · exact blockArcs_gauge_ok (m := 16) (t := 5) (p := 5) (by omega) (by omega)
          Q4R_mul_inv Q4Rinv_mul
          (fun j hj => by
            have hx : (5 + j) % (2 * (16 + 1)) % 17 = 5 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (16 + 1 + 5 + j) % (2 * (16 + 1)) % 17 = 5 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun _ => H4_5R_conj) h3
      · exact blockArcs_gauge_ok (m := 16) (t := 10) (p := 7) (by omega) (by omega)
          Q4R_mul_inv Q4Rinv_mul
          (fun j hj => by
            have hx : (10 + j) % (2 * (16 + 1)) % 17 = 10 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (16 + 1 + 10 + j) % (2 * (16 + 1)) % 17 = 10 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun h => absurd rfl h) h4
    exact coreCycleGauge_twinLE (m := 16) (d := 4) (by omega) (by omega) (by simp)
      P4R Q4R P4R_trace_ne_Q4R G Ginv hGL hGR theta17BaseArcs
      (fun a ha => (hAll a ha).1) (fun a ha => (hAll a ha).2)
  exact ⟨hR, TCSharpDimJumpAndFieldSqrtNegOne.twinLE_of_ringHom realToComplexHom hR⟩

/-- Adding ONE mixed scope to `theta17BasePrem` eliminates EVERY separating twin of width `≤ 7`
over EVERY characteristic-0 field `K` (including `ℝ` and `ℂ`), even with arbitrary rectangular/singular spectator! -/
theorem theta17_mixed_not_twinLE_seven {K : Type} [Field K] [CharZero K] :
    ¬ TwinLE K theta17Inc theta17MixedPrem 7 := by
  let p : Fin 4 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 5 | _ => 7
  let s : Fin 4 → ℕ := fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 5 | _ => 10
  have hSpec : spectatorSites 16 ∈ theta17MixedPrem := by rw [theta17MixedPrem_eq]; exact Finset.mem_insert_self _ _
  have hB2 : ∀ a ∈ blockArcs 17 0 2 .separate, arcSites 16 a.1 a.2 ∈ theta17MixedPrem := fun a ha => by
    rw [theta17MixedPrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta17MixedArcs, ha], rfl⟩)
  have hB3 : ∀ a ∈ blockArcs 17 2 3 .separate, arcSites 16 a.1 a.2 ∈ theta17MixedPrem := fun a ha => by
    rw [theta17MixedPrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta17MixedArcs, ha], rfl⟩)
  have hB5 : ∀ a ∈ blockArcs 17 5 5 .separate, arcSites 16 a.1 a.2 ∈ theta17MixedPrem := fun a ha => by
    rw [theta17MixedPrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta17MixedArcs, ha], rfl⟩)
  have hB7 : ∀ a ∈ blockArcs 17 10 7 .mixed, arcSites 16 a.1 a.2 ∈ theta17MixedPrem := fun a ha => by
    rw [theta17MixedPrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, by simp [theta17MixedArcs, ha], rfl⟩)
  let W : ∀ j : Fin 4, ClosedArcWalk 16 theta17MixedPrem (s j) (p j) := fun j =>
    match j with
    | ⟨0, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB2
    | ⟨1, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB3
    | ⟨2, _⟩ => separateBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB5
    | ⟨3, _⟩ => mixedBlock_closedArcWalk (by dsimp only [p]; decide) (by dsimp only [p]; decide) hB7
  have h := theta_primeWinding_not_twinLE (K := K) (m := 16) (r := 4) (by omega) (by omega)
    theta17MixedPrem hSpec p (fun i => by fin_cases i <;> decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide) s W
  simpa using h

/-- **HEADLINE (`theta17_mixed_not_twinLE_seven_real`):**
Over `ℝ`, `theta17MixedPrem` has NO separating twin of width `≤ 7`. -/
theorem theta17_mixed_not_twinLE_seven_real :
    ¬ TwinLE ℝ theta17Inc theta17MixedPrem 7 :=
  theta17_mixed_not_twinLE_seven (K := ℝ)

/-- **HEADLINE (`theta17_mixed_not_twinLE_seven_complex`):**
Over `ℂ`, `theta17MixedPrem` has NO separating twin of width `≤ 7`. -/
theorem theta17_mixed_not_twinLE_seven_complex :
    ¬ TwinLE ℂ theta17Inc theta17MixedPrem 7 :=
  theta17_mixed_not_twinLE_seven (K := ℂ)

/-- **HEADLINE (`theta17_mixed_twin_dim8`):**
Explicit finite-order block-rotation / Klein-four-group permutation separating twin attaining
width `8` for `theta17MixedPrem` over BOTH `ℝ` and `ℂ`! -/
theorem theta17_mixed_twin_dim8 :
    TwinLE ℝ theta17Inc theta17MixedPrem 8 ∧
    TwinLE ℂ theta17Inc theta17MixedPrem 8 := by
  have hR : TwinLE ℝ theta17Inc theta17MixedPrem 8 := by
    rw [theta17MixedPrem_eq]
    let G : Fin 34 → Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := fun j =>
      let x := j.val % 17
      if x < 2 then P8R ^ x * H8_2R * Q8Rinv ^ x
      else if x < 5 then P8R ^ (x - 2) * H8_3R * Q8Rinv ^ (x - 2)
      else if x < 10 then P8R ^ (x - 5) * H8_5R * Q8Rinv ^ (x - 5)
      else P8R ^ (x - 10) * H8_7R * Q8Rinv ^ (x - 10)
    let Ginv : Fin 34 → Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := fun j =>
      let x := j.val % 17
      if x < 2 then Q8R ^ x * H8_2R * P8Rinv ^ x
      else if x < 5 then Q8R ^ (x - 2) * H8_3R * P8Rinv ^ (x - 2)
      else if x < 10 then Q8R ^ (x - 5) * H8_5R * P8Rinv ^ (x - 5)
      else Q8R ^ (x - 10) * H8_7R * P8Rinv ^ (x - 10)
    have hGL : ∀ j : Fin 34, Ginv j * G j = 1 := fun j => by
      dsimp only [G, Ginv]; split_ifs
      · exact (blockGauge_inv P8R_mul_inv P8Rinv_mul Q8R_mul_inv Q8Rinv_mul H8_2R_sq _).1
      · exact (blockGauge_inv P8R_mul_inv P8Rinv_mul Q8R_mul_inv Q8Rinv_mul H8_3R_sq _).1
      · exact (blockGauge_inv P8R_mul_inv P8Rinv_mul Q8R_mul_inv Q8Rinv_mul H8_5R_sq _).1
      · exact (blockGauge_inv P8R_mul_inv P8Rinv_mul Q8R_mul_inv Q8Rinv_mul H8_7R_sq _).1
    have hGR : ∀ j : Fin 34, G j * Ginv j = 1 := fun j => by
      dsimp only [G, Ginv]; split_ifs
      · exact (blockGauge_inv P8R_mul_inv P8Rinv_mul Q8R_mul_inv Q8Rinv_mul H8_2R_sq _).2
      · exact (blockGauge_inv P8R_mul_inv P8Rinv_mul Q8R_mul_inv Q8Rinv_mul H8_3R_sq _).2
      · exact (blockGauge_inv P8R_mul_inv P8Rinv_mul Q8R_mul_inv Q8Rinv_mul H8_5R_sq _).2
      · exact (blockGauge_inv P8R_mul_inv P8Rinv_mul Q8R_mul_inv Q8Rinv_mul H8_7R_sq _).2
    have hAll : ∀ a ∈ theta17MixedArcs,
        (1 ≤ a.2 ∧ a.2 < 34) ∧
        P8R ^ seamCount 34 a.1 a.2 * G ⟨a.1 % 34, Nat.mod_lt _ (by omega)⟩ =
          G ⟨(a.1 + a.2) % 34, Nat.mod_lt _ (by omega)⟩ * Q8R ^ seamCount 34 a.1 a.2 := by
      intro a ha
      simp only [theta17MixedArcs, List.mem_toFinset, List.mem_append] at ha
      rcases ha with ((h1 | h2) | h3) | h4
      · exact blockArcs_gauge_ok (m := 16) (t := 0) (p := 2) (by omega) (by omega)
          Q8R_mul_inv Q8Rinv_mul
          (fun j hj => by
            have hx : (0 + j) % (2 * (16 + 1)) % 17 = j := by omega
            dsimp only [G]; rw [hx]; simp only [hj, ↓reduceIte])
          (fun j hj => by
            have hy : (16 + 1 + 0 + j) % (2 * (16 + 1)) % 17 = j := by omega
            dsimp only [G]; rw [hy]; simp only [hj, ↓reduceIte])
          (fun _ => H8_2R_conj) h1
      · exact blockArcs_gauge_ok (m := 16) (t := 2) (p := 3) (by omega) (by omega)
          Q8R_mul_inv Q8Rinv_mul
          (fun j hj => by
            have hx : (2 + j) % (2 * (16 + 1)) % 17 = 2 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (16 + 1 + 2 + j) % (2 * (16 + 1)) % 17 = 2 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun _ => H8_3R_conj) h2
      · exact blockArcs_gauge_ok (m := 16) (t := 5) (p := 5) (by omega) (by omega)
          Q8R_mul_inv Q8Rinv_mul
          (fun j hj => by
            have hx : (5 + j) % (2 * (16 + 1)) % 17 = 5 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (16 + 1 + 5 + j) % (2 * (16 + 1)) % 17 = 5 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun _ => H8_5R_conj) h3
      · exact blockArcs_gauge_ok (m := 16) (t := 10) (p := 7) (by omega) (by omega)
          Q8R_mul_inv Q8Rinv_mul
          (fun j hj => by
            have hx : (10 + j) % (2 * (16 + 1)) % 17 = 10 + j := by omega
            dsimp only [G]; rw [hx]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun j hj => by
            have hy : (16 + 1 + 10 + j) % (2 * (16 + 1)) % 17 = 10 + j := by omega
            dsimp only [G]; rw [hy]; split_ifs <;> try omega
            rw [Nat.add_sub_cancel_left])
          (fun _ => H8_7R_conj) h4
    exact coreCycleGauge_twinLE (m := 16) (d := 8) (by omega) (by omega) (by simp)
      P8R Q8R P8R_trace_ne_Q8R G Ginv hGL hGR theta17MixedArcs
      (fun a ha => (hAll a ha).1) (fun a ha => (hAll a ha).2)
  exact ⟨hR, TCSharpDimJumpAndFieldSqrtNegOne.twinLE_of_ringHom realToComplexHom hR⟩

/-- **HEADLINE THEOREM (`theta17_mixed_sharp_jump_4_to_8`):**
On `Θ(17,17,17)`, adding ONE connected mixed scope (`theta17MixedScope`) to the separate-hub
base suite (`theta17BasePrem`) sharply doubles the minimum separating wire width from **`4` to `8`**
over BOTH `ℝ` and `ℂ`! -/
theorem theta17_mixed_sharp_jump_4_to_8 :
    (∀ A ∈ theta17BasePrem, ¬ (.src ∈ A ∧ .snk ∈ A)) ∧
    (.src ∈ theta17MixedScope ∧ .snk ∈ theta17MixedScope) ∧
    (¬ TwinLE ℝ theta17Inc theta17BasePrem 3 ∧ TwinLE ℝ theta17Inc theta17BasePrem 4) ∧
    (¬ TwinLE ℂ theta17Inc theta17BasePrem 3 ∧ TwinLE ℂ theta17Inc theta17BasePrem 4) ∧
    (¬ TwinLE ℝ theta17Inc theta17MixedPrem 7 ∧ TwinLE ℝ theta17Inc theta17MixedPrem 8) ∧
    (¬ TwinLE ℂ theta17Inc theta17MixedPrem 7 ∧ TwinLE ℂ theta17Inc theta17MixedPrem 8) :=
  ⟨theta17_base_all_separate,
   theta17_mixedScope_has_both_hubs,
   ⟨theta17_base_not_twinLE_three, theta17_base_twin_dim4.1⟩,
   ⟨theta17_base_not_twinLE_three, theta17_base_twin_dim4.2⟩,
   ⟨theta17_mixed_not_twinLE_seven_real, theta17_mixed_twin_dim8.1⟩,
   ⟨theta17_mixed_not_twinLE_seven_complex, theta17_mixed_twin_dim8.2⟩⟩

end ConcreteWidthJumps

end MixedScopeWidthJumps
end R18
end Causality
