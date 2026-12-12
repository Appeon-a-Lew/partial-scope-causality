import Causality.R17.DumbbellBridgeAndSingular332
import Causality.TCSwitchObstructionAndProtectedTriangle
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Round 18c (Subfile 3, Module `#150`): Coupled Two-Sided-Open Dumbbells (`2^(m-1)` Lobe Width vs. Bridge Width `1`, Fixed-Exterior Jordan Rank `d`) & Singular `Θ(3,3,2)` Cutoff `2` / Rank-Difference `max(1, 12r)` Compression
(`CoupledDumbbellAndSingular332Diff`)

Formalizes `18c-bridge-ranks.md` and `18c-singular-arms.md` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

## Part 1 — Growing Two-Sided-Open Coupled Dumbbells (`18c-bridge-ranks.md`)
- `coupledDumbbellPrem`: doubly partial crossing suite on `dumbbellInc (lobeLen p) (lobeLen p)`
  where every crossing premise leaves exactly `2` open cycle edges on each lobe (`4` open cycle
  edges total, bridge contracted internally) and both singleton hubs expose the bridge.
- `coupledDumbbell_cycleEdge_ge_two_pow`: over **every** characteristic-zero field `K` (`ℚ`, `ℝ`, `ℂ`),
  every separating twin forces every cycle edge on both lobes to have width `≥ 2 ^ (m - 1)`.
- `coupledDumbbell_attained_bridgeWidth_one`: for every odd `m ≥ 3` (and every algebraically closed
  characteristic-zero field `K`), explicitly attains cycle edge width `2 ^ (m - 1)` on every cycle
  edge simultaneously with **bridge width `1`**.
- `coupledDumbbell_noCross_scalar_twin`: removing all crossing premises collapses minimum width to `1`.

## Part 2 — Fixed Two-Triangle (`C₃ — C₃`) Quantifier-Order Distinction (`18c-bridge-ranks.md`)
- `twoTriangleDumbbell_fixedSurrounding_forces_bridgeRank_d`: on `twoTriangleBridgeSuite` on
  `dumbbellInc 3 3`, over **every** field `K` and for **every** `d ≥ 1`, fixed surrounding lobe
  tensors force every separating bridge to have width `≥ d`, with exact width `d` attained.
- `twoTriangleDumbbell_freeSurrounding_scalar_twin`: with free surrounding tensors, the exact same
  suite admits a scalar (`d = 1`) separating twin over **every** field `K`.

## Part 3 — Singular `Θ(3,3,2)`: Observed-Singleton & Paired-Cut Reductions and Sharp Cutoff `2` (`18c-singular-arms.md`)
- `singular332_pairedCut_reduces_theta322` & `singular332_observedSingleton_reduces_theta322`:
  field-independent exact entailment and width-cap reductions to separate-hub `Θ(3,2,2)`.
- `singular332_observedSingleton_cutoff_two` & `singular332_pairedCut_cutoff_two` (plus
  unconditional sharpness witnesses `singular332_observedSingleton_sharp_two`,
  `singular332_pairedCut_sharp_two`).

## Part 4 — Singular `Θ(3,3,2)` Rank-Difference `max(1, 12r)` Compression (`18c-singular-arms.md`)
- `protected_split_of_subspace_and_kernel`, `oneArrow_rankDiff_blockDecomp`,
  `twoArrow_rankDiff_blockDecomp`, `separateHub_blockDiag_select`.
- `singular332_rankDiff_compress`: over **every** field `K`, for **any** separate-hub suite on
  `Θ(3,3,2)` and **any** `r : ℕ`, if every interior site change `T₁ - T₀` has rank `≤ r`, any
  separating twin compresses to wire widths `≤ max 1 (8 * r), max 1 (12 * r), max 1 (8 * r)` on
  long arms and `≤ max 1 (3 * r)` on the short arm — hence uniformly `≤ max 1 (12 * r)` — while
  preserving all difference ranks `≤ r`.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace Causality
namespace R18
namespace CoupledDumbbellAndSingular332Diff

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCOneLongArmCutoffAndPrefixBarriers
open Causality.TCTwoLongArmDecidableAndNonabelian
open Causality.TCSwitchObstructionAndProtectedTriangle
open Causality.R17.DumbbellBridgeAndSingular332

private lemma fin_val_one_of_lt {n : ℕ} [NeZero n] (h : 1 < n) : ((1 : Fin n) : ℕ) = 1 :=
  (Fin.val_one' n).trans (Nat.mod_eq_of_lt h)

/-! ==========================================================================
## Part 1A — Purely Algebraic Spectral Power-Sum Lower Bound Engine
========================================================================== -/

section SpectralEngine

/-- Rectangular cyclic invariance of power traces: `((A * B) ^ r).trace = ((B * A) ^ r).trace` (`r ≥ 1`). -/
lemma trace_mul_pow_comm {K α β : Type} [CommSemiring K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α β K) (B : Matrix β α K) {r : ℕ} (hr : 1 ≤ r) :
    ((A * B) ^ r).trace = ((B * A) ^ r).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hShift : ∀ n : ℕ, (A * B) ^ n * A = A * (B * A) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      calc (A * B) ^ (n + 1) * A = ((A * B) ^ n * A) * (B * A) := by rw [pow_succ]; simp [Matrix.mul_assoc]
        _ = (A * (B * A) ^ n) * (B * A) := by rw [ih]
        _ = A * (B * A) ^ (n + 1) := by rw [pow_succ, Matrix.mul_assoc]
  rw [pow_succ, ← Matrix.mul_assoc, hShift k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-- Purely algebraic Vandermonde power-sum non-vanishing over any field `E`. -/
lemma vandermonde_power_sum_zero {E : Type} [Field E] :
    ∀ (S : Finset E) (_h0 : (0 : E) ∉ S) (c : E → E),
      (∀ r : ℕ, 1 ≤ r → ∑ z ∈ S, c z * z ^ r = 0) → ∀ z ∈ S, c z = 0 := by
  intro S
  induction S using Finset.induction with
  | empty => intro _ _ _ z hz; exact absurd hz (Finset.notMem_empty z)
  | @insert a s ha ih =>
    intro h0 c hSum
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self a s)
    have h0s : (0 : E) ∉ s := fun h => h0 (Finset.mem_insert_of_mem h)
    let c' : E → E := fun z => c z * (z - a)
    have hSum' : ∀ r : ℕ, 1 ≤ r → ∑ z ∈ s, c' z * z ^ r = 0 := by
      intro r hr
      have h1 := hSum (r + 1) (by omega); have h2 := hSum r hr
      rw [Finset.sum_insert ha] at h1 h2
      have hSub : (c a * a ^ (r + 1) + ∑ z ∈ s, c z * z ^ (r + 1)) -
          a * (c a * a ^ r + ∑ z ∈ s, c z * z ^ r) = 0 := by rw [h1, h2, mul_zero, sub_zero]
      rw [mul_add, Finset.mul_sum] at hSub
      have hA : c a * a ^ (r + 1) - a * (c a * a ^ r) = 0 := by rw [pow_succ]; ring
      have hEq : (c a * a ^ (r + 1) + ∑ z ∈ s, c z * z ^ (r + 1)) -
          (a * (c a * a ^ r) + ∑ z ∈ s, a * (c z * z ^ r)) = ∑ z ∈ s, c' z * z ^ r := by
        calc _ = (c a * a ^ (r + 1) - a * (c a * a ^ r)) +
                ((∑ z ∈ s, c z * z ^ (r + 1)) - ∑ z ∈ s, a * (c z * z ^ r)) := by ring
          _ = ∑ z ∈ s, (c z * z ^ (r + 1) - a * (c z * z ^ r)) := by rw [hA, zero_add, Finset.sum_sub_distrib]
          _ = ∑ z ∈ s, c' z * z ^ r := Finset.sum_congr rfl fun z _ => by dsimp only [c']; rw [pow_succ]; ring
      rw [← hEq]; exact hSub
    have hc'0 := ih h0s c' hSum'
    have hcs : ∀ z ∈ s, c z = 0 := fun z hz =>
      (mul_eq_zero.mp (hc'0 z hz)).resolve_right (sub_ne_zero.mpr fun h => ha (h ▸ hz))
    have hca : c a = 0 := by
      have h1 := hSum 1 le_rfl
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun z hz => by rw [hcs z hz, zero_mul]),
          add_zero, pow_one] at h1
      exact (mul_eq_zero.mp h1).resolve_right ha0
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzs; exact hca; exact hcs z hzs

/-- Eigenvalue existence over any algebraically closed field `E` (zero `Analysis`). -/
private lemma algClosed_end_exists_eigenvalue {E : Type} [Field E] [IsAlgClosed E]
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Nontrivial V]
    (f : Module.End E V) : ∃ (μ : E) (v : V), v ≠ 0 ∧ f v = μ • v := by
  have hint : IsIntegral E f := Algebra.IsIntegral.isIntegral f
  let P : Polynomial E := minpoly E f
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P (ne_of_gt (minpoly.degree_pos hint))
  obtain ⟨q, hPq⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
  have hP_ne : P ≠ 0 := minpoly.ne_zero hint
  have hq_ne : q ≠ 0 := fun h0 => hP_ne (by rw [hPq, h0, mul_zero])
  have hq_deg : q.degree < P.degree := by
    rw [hPq, Polynomial.degree_mul, Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree hq_ne]
    exact_mod_cast (by omega : q.natDegree < 1 + q.natDegree)
  have haeval_q : Polynomial.aeval f q ≠ 0 := fun h0 => by
    have hle := minpoly.min E f (Polynomial.monic_mul_leadingCoeff_inv hq_ne) (by rw [map_mul, h0, zero_mul])
    rw [Polynomial.degree_mul,
        Polynomial.degree_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)), add_zero] at hle
    exact not_lt_of_ge hle hq_deg
  have hex_w : ∃ w : V, (Polynomial.aeval f q) w ≠ 0 := by
    by_contra hno; push Not at hno; exact haeval_q (LinearMap.ext hno)
  obtain ⟨w, hw⟩ := hex_w
  refine ⟨μ, (Polynomial.aeval f q) w, hw, ?_⟩
  have hzero : (f - μ • (1 : Module.End E V)) ((Polynomial.aeval f q) w) = 0 := by
    have h1 : f - μ • (1 : Module.End E V) = Polynomial.aeval f (Polynomial.X - Polynomial.C μ) := by
      simp [Algebra.smul_def]
    rw [h1, ← mul_apply_eq_comp, ← map_mul, ← hPq]
    change (Polynomial.aeval f P) w = 0; rw [minpoly.aeval E f]; rfl
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hzero
  exact hzero

private lemma algClosed_end_exists_eigMultiset {E : Type} [Field E] [IsAlgClosed E] :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V],
      Module.finrank E V = n → ∀ (f : Module.End E V),
        ∃ Λ : Multiset E, Λ.card = n ∧ ∀ r : ℕ, 1 ≤ r → LinearMap.trace E V (f ^ r) = (Λ.map (· ^ r)).sum
  | 0, V, _, _, _, hfin, f => by
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin
      exact ⟨0, rfl, fun r _ => by rw [show f ^ r = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _, map_zero]; simp⟩
  | n + 1, V, _, _, _, hfin, f => by
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hfin]; exact Nat.succ_pos n)
      obtain ⟨μ, v, hv_ne, hfv⟩ := algClosed_end_exists_eigenvalue f
      let L : Submodule E V := Submodule.span E {v}
      have hL_act : ∀ x ∈ L, f x = μ • x := fun x hx => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; rw [map_smul, hfv, smul_comm]
      have hL_fin : Module.finrank E L = 1 := finrank_span_singleton hv_ne
      obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
      let e : (L × C) ≃ₗ[E] V := Submodule.prodEquivOfIsCompl L C hLC
      have hC_fin : Module.finrank E C = n := by
        have h1 := e.finrank_eq; rw [Module.finrank_prod, hL_fin, hfin] at h1; omega
      let g : Module.End E (L × C) := e.symm.conj f
      have hg_pow : ∀ r : ℕ, g ^ r = e.symm.conj (f ^ r) := fun r => by
        induction r with
        | zero => apply LinearMap.ext; intro x; simp [g, LinearEquiv.conj_apply]
        | succ r ih => rw [pow_succ, pow_succ, ih]; apply LinearMap.ext; intro x; simp [g, LinearEquiv.conj_apply]
      have hg_L : ∀ l : L, g (l, 0) = (μ • l, 0) := fun l => by
        have h1 : e (μ • l, 0) = f (e (l, 0)) := by
          change (μ • l).val + (0 : C).val = f (l.val + (0 : C).val); simp [hL_act l.val l.property]
        change e.symm (f (e (l, 0))) = (μ • l, 0); rw [← h1, e.symm_apply_apply]
      let hC : Module.End E C := (LinearMap.snd E L C).comp (g.comp (LinearMap.inr E L C))
      have hg_snd : ∀ (l : L) (k : C), (g (l, k)).2 = hC k := fun l k => by
        rw [show (l, k) = (l, 0) + (0, k) by ext <;> simp, map_add, hg_L l]; simp [hC]
      have hg_pow_L : ∀ (r : ℕ) (l : L), (g ^ r) (l, 0) = (μ ^ r • l, 0) := fun r => by
        induction r with
        | zero => intro l; simp
        | succ r ih => intro l; rw [pow_succ', mul_apply_eq_comp, ih, hg_L]; simp [pow_succ', mul_smul]
      have hg_pow_snd : ∀ (r : ℕ) (l : L) (k : C), ((g ^ r) (l, k)).2 = (hC ^ r) k := fun r => by
        induction r with
        | zero => intro l k; simp
        | succ r ih =>
          intro l k; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
          have hstep := hg_snd ((g ^ r) (l, k)).1 ((g ^ r) (l, k)).2
          rw [Prod.mk.eta, ih l k] at hstep; exact hstep
      obtain ⟨Λ', hΛ'_card, hΛ'_tr⟩ := algClosed_end_exists_eigMultiset n hC_fin hC
      refine ⟨μ ::ₘ Λ', by simp [hΛ'_card], fun r hr => ?_⟩
      let bL := Module.finBasisOfFinrankEq E L hL_fin
      let bC := Module.finBasisOfFinrankEq E C hC_fin
      let b := bL.prod bC
      rw [show LinearMap.trace E V (f ^ r) = LinearMap.trace E (L × C) (g ^ r) by rw [hg_pow, LinearMap.trace_conj'],
          LinearMap.trace_eq_matrix_trace E b, Matrix.trace]
      simp only [Matrix.diag_apply, Fintype.sum_sum_type]
      have hL_diag : ∑ i : Fin 1, LinearMap.toMatrix b b (g ^ r) (Sum.inl i) (Sum.inl i) = μ ^ r := by
        rw [Fin.sum_univ_one, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hg_pow_L, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      have hC_diag : ∑ j : Fin n, LinearMap.toMatrix b b (g ^ r) (Sum.inr j) (Sum.inr j) =
          LinearMap.trace E C (hC ^ r) := by
        rw [LinearMap.trace_eq_matrix_trace E bC, Matrix.trace]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        dsimp only [b]
        rw [Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
        simp [hg_pow_snd]
      rw [hL_diag, hC_diag, hΛ'_tr r hr]; simp

lemma algClosed_matrix_exists_eigMultiset {E : Type} [Field E] [IsAlgClosed E] {d : ℕ}
    (C : Matrix (Fin d) (Fin d) E) :
    ∃ Λ : Multiset E, Λ.card = d ∧ ∀ r : ℕ, 1 ≤ r → (C ^ r).trace = (Λ.map (· ^ r)).sum := by
  obtain ⟨Λ, hcard, htr⟩ := algClosed_end_exists_eigMultiset d (Module.finrank_fin_fun E) (Matrix.toLin' C)
  refine ⟨Λ, hcard, fun r hr => ?_⟩
  rw [← htr r hr, ← Matrix.toLin'_pow, LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (Fin d))]
  congr 1; ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Purely Algebraic Coprime-Power Trace Lower Bound (`coprime_power_trace_dim_ge`):**
Over **ANY** characteristic-zero field `K` (`ℚ`, `ℝ`, `ℂ`), pairwise coprime `p : Fin m → ℕ`
(`2 ≤ p j`), if `(C₀ ^ (p j * r)).trace = (C₁ ^ (p j * r)).trace` (`∀ j, r ≥ 1`) and
`C₀.trace ≠ C₁.trace`, then `2 ^ (m - 1) ≤ d`. -/
theorem coprime_power_trace_dim_ge {K : Type} [Field K] [CharZero K]
    {m d : ℕ} (p : Fin m → ℕ) (hp2 : ∀ j : Fin m, 2 ≤ p j)
    (hcop : ∀ i j : Fin m, i ≠ j → Nat.Coprime (p i) (p j))
    (C₀ C₁ : Matrix (Fin d) (Fin d) K)
    (hpow : ∀ (j : Fin m) (r : ℕ), 1 ≤ r → (C₀ ^ (p j * r)).trace = (C₁ ^ (p j * r)).trace)
    (htr : C₀.trace ≠ C₁.trace) :
    2 ^ (m - 1) ≤ d := by
  let E := AlgebraicClosure K
  let ι : K →+* E := algebraMap K E
  have hMapPow : ∀ (M : Matrix (Fin d) (Fin d) K) (r : ℕ), (M.map ι) ^ r = (M ^ r).map ι := by
    intro M r; induction r with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ r ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
  have hMapTrace : ∀ (M : Matrix (Fin d) (Fin d) K), (M.map ι).trace = ι M.trace := fun M => by
    simp [Matrix.trace, Matrix.diag_apply, map_sum]
  obtain ⟨Λ₀, hcard0, htr0⟩ := algClosed_matrix_exists_eigMultiset (C₀.map ι)
  obtain ⟨Λ₁, hcard1, htr1⟩ := algClosed_matrix_exists_eigMultiset (C₁.map ι)
  have hSumNe : Λ₀.sum ≠ Λ₁.sum := fun hEq => htr <| ι.injective <| by
    have h0 := htr0 1 le_rfl; have h1 := htr1 1 le_rfl
    simp only [pow_one, Multiset.map_id'] at h0 h1
    rw [← hMapTrace C₀, ← hMapTrace C₁, h0, h1, hEq]
  have hPowΛ : ∀ (j : Fin m) (r : ℕ), 1 ≤ r →
      (Λ₀.map (fun z => z ^ (p j * r))).sum = (Λ₁.map (fun z => z ^ (p j * r))).sum := fun j r hr => by
    have hpos : 1 ≤ p j * r := Nat.mul_pos (by have := hp2 j; omega) hr
    rw [← htr0 (p j * r) hpos, ← htr1 (p j * r) hpos, hMapPow, hMapPow,
        hMapTrace, hMapTrace, hpow j r hr]
  let S : Finset E := (Λ₀.toFinset ∪ Λ₁.toFinset).erase 0
  let f : E → ℤ := fun z => (Λ₀.count z : ℤ) - (Λ₁.count z : ℤ)
  have hSumDiff : ∀ (r : ℕ), 1 ≤ r →
      (Λ₀.map (· ^ r)).sum - (Λ₁.map (· ^ r)).sum = ∑ z ∈ S, (f z : E) * z ^ r := by
    intro r hr
    have hL : ∀ (Λ : Multiset E), (∀ z ∈ Λ, z = 0 ∨ z ∈ S) →
        (Λ.map (· ^ r)).sum = ∑ z ∈ S, (Λ.count z : E) * z ^ r := by
      intro Λ; induction Λ using Multiset.induction with
      | empty => intro _; simp
      | @cons a m ih =>
        intro hMem
        rw [Multiset.map_cons, Multiset.sum_cons, ih (fun z hz => hMem z (Multiset.mem_cons_of_mem hz))]
        rcases hMem a (Multiset.mem_cons_self a m) with rfl | haS
        · rw [zero_pow (by omega), zero_add]
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hz).1]
        · rw [← Finset.add_sum_erase _ _ haS, ← Finset.add_sum_erase _ _ haS]
          have hRest : ∑ z ∈ S.erase a, ((a ::ₘ m).count z : E) * z ^ r = ∑ z ∈ S.erase a, (m.count z : E) * z ^ r :=
            Finset.sum_congr rfl fun z hz => by rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hz)]
          rw [hRest, Multiset.count_cons_self]; push_cast; ring
    rw [hL Λ₀ (fun z hz => by by_cases hz0 : z = 0; exact Or.inl hz0; exact Or.inr (Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hz)⟩)),
        hL Λ₁ (fun z hz => by by_cases hz0 : z = 0; exact Or.inl hz0; exact Or.inr (Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz)⟩)),
        ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by simp [f]; ring
  have hExZ0 : ∃ z₀ ∈ S, f z₀ ≠ 0 := by
    by_contra hAll; push Not at hAll
    have h1 := hSumDiff 1 le_rfl; simp only [pow_one, Multiset.map_id'] at h1
    rw [Finset.sum_eq_zero (fun z hz => by rw [hAll z hz]; simp)] at h1
    exact hSumNe (sub_eq_zero.mp h1)
  rcases hExZ0 with ⟨z₀, hz₀S, hfz₀⟩
  have hz₀_ne : z₀ ≠ 0 := (Finset.mem_erase.mp hz₀S).1
  have hFiberZero : ∀ (j : Fin m) (w : E), w ≠ 0 → ∑ z ∈ S.filter (fun z => z ^ (p j) = w), f z = 0 := by
    intro j w _
    let W : Finset E := S.image (fun z => z ^ (p j))
    have h0W : (0 : E) ∉ W := by
      simp only [W, Finset.mem_image, not_exists, not_and]
      intro z hz hpow0; exact (Finset.mem_erase.mp hz).1 (eq_zero_of_pow_eq_zero hpow0)
    let c : E → E := fun y => ((∑ z ∈ S.filter (fun z => z ^ (p j) = y), f z : ℤ) : E)
    have hWsum : ∀ r : ℕ, 1 ≤ r → ∑ y ∈ W, c y * y ^ r = 0 := by
      intro r hr
      have h2 := hSumDiff (p j * r) (Nat.mul_pos (by have := hp2 j; omega) hr)
      rw [hPowΛ j r hr, sub_self] at h2
      have hFiber : ∑ y ∈ W, c y * y ^ r = ∑ z ∈ S, (f z : E) * z ^ (p j * r) := by
        trans ∑ y ∈ W, ∑ z ∈ S.filter (fun z => z ^ (p j) = y), (f z : E) * z ^ (p j * r)
        · refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [c]; push_cast; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z hz => by rw [pow_mul, (Finset.mem_filter.mp hz).2]
        · exact Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) _
      rw [hFiber, ← h2]
    by_cases hwW : w ∈ W
    · exact Int.cast_eq_zero.mp (vandermonde_power_sum_zero W h0W c hWsum w hwW)
    · exact Finset.sum_eq_zero fun z hz => absurd (Finset.mem_image.mpr ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩) hwW
  have : ∀ j : Fin m, NeZero (p j) := fun j => ⟨by have := hp2 j; omega⟩
  have : ∀ j : Fin m, NeZero ((p j : ℕ) : E) := fun j => ⟨Nat.cast_ne_zero.mpr (NeZero.ne (p j))⟩
  let ζ : Fin m → E := fun j => (HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (p j)).choose
  have hζ : ∀ j : Fin m, IsPrimitiveRoot (ζ j) (p j) := fun j =>
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (p j)).choose_spec
  let φ : (∀ j : Fin m, ZMod (p j)) → E := fun a => z₀ * ∏ j : Fin m, (ζ j) ^ (a j).val
  have hφ_ne : ∀ a, φ a ≠ 0 := fun a => mul_ne_zero hz₀_ne <|
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ((hζ j).ne_zero (NeZero.ne (p j)))
  have hζ_pow_eq : ∀ (j : Fin m) (x : ZMod (p j)), ((ζ j) ^ x.val) ^ (p j) = 1 := fun j x => by
    rw [← pow_mul, mul_comm, pow_mul, (hζ j).pow_eq_one, one_pow]
  have hφ_inj : Function.Injective φ := by
    intro a b hab; funext i
    let Q : ℕ := ∏ j ∈ Finset.univ.erase i, p j
    have hPowQ := congrArg (· ^ Q) (mul_left_cancel₀ hz₀_ne hab)
    have hSimp : ∀ c : ∀ j : Fin m, ZMod (p j), (∏ j : Fin m, (ζ j) ^ (c j).val) ^ Q = (ζ i) ^ ((c i).val * Q) := by
      intro c; rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hRest : (∏ j ∈ Finset.univ.erase i, ((ζ j) ^ (c j).val) ^ Q) = 1 :=
        Finset.prod_eq_one fun j hj => by rcases Finset.dvd_prod_of_mem p hj with ⟨q, hq⟩; dsimp only [Q]; rw [hq, pow_mul, hζ_pow_eq, one_pow]
      rw [hRest, mul_one, ← pow_mul]
    rw [hSimp a, hSimp b] at hPowQ
    have hUnitQ : IsUnit (Q : ZMod (p i)) :=
      (ZMod.isUnit_iff_coprime Q (p i)).mpr (Nat.Coprime.prod_right fun j hj => hcop i j (Finset.ne_of_mem_erase hj).symm).symm
    have hModEq : ((a i).val * Q) % p i = ((b i).val * Q) % p i := by
      have hpPos : 0 < p i := by have := hp2 i; omega
      have hRed : ∀ x : ℕ, (ζ i) ^ x = (ζ i) ^ (x % p i) := fun x => by
        conv_lhs => rw [← Nat.div_add_mod x (p i), pow_add, pow_mul, (hζ i).pow_eq_one, one_pow, one_mul]
      rw [hRed ((a i).val * Q), hRed ((b i).val * Q)] at hPowQ
      exact (hζ i).pow_inj (Nat.mod_lt _ hpPos) (Nat.mod_lt _ hpPos) hPowQ
    have hVal : ((a i).val : ZMod (p i)) * (Q : ZMod (p i)) = ((b i).val : ZMod (p i)) * (Q : ZMod (p i)) := by
      simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hModEq
    simpa [ZMod.natCast_zmod_val] using hUnitQ.mul_right_cancel hVal
  have hFiberExact : ∀ (i : Fin m) (a : ∀ j : Fin m, ZMod (p j)) (z : E),
      z ^ (p i) = (φ a) ^ (p i) ↔ ∃ u : ZMod (p i), z = φ (Function.update a i u) := by
    intro i a z
    have hUpd : ∀ u : ZMod (p i), (φ (Function.update a i u)) ^ (p i) = (φ a) ^ (p i) := fun u => by
      dsimp only [φ]; rw [mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]; congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self, hζ_pow_eq, one_mul]
      exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    constructor
    · intro hzPow
      let w : E := z * (φ a)⁻¹
      have hwPow : w ^ (p i) = 1 := by rw [mul_pow, hzPow, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (hφ_ne a))]
      have hCard : (Finset.univ.image (fun u : ZMod (p i) => (ζ i) ^ u.val)).card = p i := by
        rw [Finset.card_image_of_injective _ fun u₁ u₂ hu => by
          rw [← ZMod.natCast_zmod_val u₁, ← ZMod.natCast_zmod_val u₂, (hζ i).pow_inj u₁.val_lt u₂.val_lt hu]]
        exact ZMod.card (p i)
      let P : Polynomial E := Polynomial.X ^ (p i) - 1
      have hPne : P ≠ 0 := fun h0 => by
        have hC := congrArg (fun q : Polynomial E => q.coeff (p i)) h0
        dsimp only [P] at hC
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
            ite_eq_right_iff.mpr (fun h => absurd h (NeZero.ne (p i))), sub_zero, Polynomial.coeff_zero] at hC
        exact one_ne_zero hC
      have hSub : Finset.univ.image (fun u : ZMod (p i) => (ζ i) ^ u.val) ⊆ P.roots.toFinset := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]; simp [P, hζ_pow_eq]
      have hCardRoots : P.roots.toFinset.card ≤ p i :=
        (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' P).trans <|
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have hwMem : w ∈ Finset.univ.image (fun u : ZMod (p i) => (ζ i) ^ u.val) := by
        rw [Finset.eq_of_subset_of_card_le hSub (by omega), Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        simp [P, hwPow]
      rcases Finset.mem_image.mp hwMem with ⟨t, _, ht⟩
      refine ⟨a i + t, ?_⟩
      have hMul : φ (Function.update a i (a i + t)) = φ a * (ζ i) ^ t.val := by
        dsimp only [φ]; rw [mul_assoc]; congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            Function.update_self, Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
        have hPowAdd : (ζ i) ^ (a i + t).val = (ζ i) ^ (a i).val * (ζ i) ^ t.val := by
          rw [← pow_add, ZMod.val_add]
          conv_rhs => rw [← Nat.div_add_mod ((a i).val + t.val) (p i), pow_add, pow_mul, (hζ i).pow_eq_one, one_pow, one_mul]
        rw [hPowAdd]; ring
      rw [hMul, ht]; dsimp only [w]; rw [mul_comm z, ← mul_assoc, mul_inv_cancel₀ (hφ_ne a), one_mul]
    · rintro ⟨u, rfl⟩; exact hUpd u
  let s₀ : (∀ j : Fin m, ZMod (p j)) → ℝ := fun a => (Λ₀.count (φ a) : ℝ)
  let s₁ : (∀ j : Fin m, ZMod (p j)) → ℝ := fun a => (Λ₁.count (φ a) : ℝ)
  have hNz : ∃ a, s₀ a - s₁ a ≠ 0 := ⟨0, fun h0 => hfz₀ <| Int.cast_eq_zero (α := ℝ).mp <| by
    have hφ0 : φ 0 = z₀ := by simp [φ]
    dsimp only [s₀, s₁] at h0; rw [hφ0] at h0; simp [f]; linarith⟩
  have hZeroLines : ∀ (i : Fin m) (a : ∀ j : Fin m, ZMod (p j)),
      ∑ u : ZMod (p i), (s₀ (Function.update a i u) - s₁ (Function.update a i u)) = 0 := fun i a => by
    have hInt : ∑ u : ZMod (p i), f (φ (Function.update a i u)) = 0 := by
      have hSub : S.filter (fun z => z ^ (p i) = (φ a) ^ (p i)) ⊆
          Finset.univ.image (fun u : ZMod (p i) => φ (Function.update a i u)) := fun z hz => by
        rcases (hFiberExact i a z).mp (Finset.mem_filter.mp hz).2 with ⟨u, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      have hSumEq := Finset.sum_subset (f := f) hSub fun z hzImg hzNot => by
        rcases Finset.mem_image.mp hzImg with ⟨u, _, rfl⟩
        have hzNotS : φ (Function.update a i u) ∉ S := fun hS =>
          hzNot (Finset.mem_filter.mpr ⟨hS, (hFiberExact i a _).mpr ⟨u, rfl⟩⟩)
        have hNot0 : φ (Function.update a i u) ∉ Λ₀.toFinset := fun h0 =>
          hzNotS (Finset.mem_erase.mpr ⟨hφ_ne _, Finset.mem_union_left _ h0⟩)
        have hNot1 : φ (Function.update a i u) ∉ Λ₁.toFinset := fun h1 =>
          hzNotS (Finset.mem_erase.mpr ⟨hφ_ne _, Finset.mem_union_right _ h1⟩)
        dsimp only [f]
        rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hNot0),
            Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hNot1)]
        simp
      rw [hFiberZero i ((φ a) ^ (p i)) (pow_ne_zero _ (hφ_ne a)),
          Finset.sum_image fun u₁ _ u₂ _ h => by simpa using congrFun (hφ_inj h) i] at hSumEq
      exact hSumEq.symm
    have hCast := congrArg (Int.cast : ℤ → ℝ) hInt
    push_cast at hCast; simpa [s₀, s₁, f] using hCast
  have hSupp : ∀ (Λ : Multiset E), Λ.card = d →
      (Finset.univ.filter (fun a => (Λ.count (φ a) : ℝ) ≠ 0)).card ≤ d := fun Λ hCard => by
    have hImgSub : (Finset.univ.filter (fun a => (Λ.count (φ a) : ℝ) ≠ 0)).image φ ⊆ Λ.toFinset := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero fun h0 => (Finset.mem_filter.mp ha).2 (by simp [h0])))
    calc (Finset.univ.filter (fun a => (Λ.count (φ a) : ℝ) ≠ 0)).card
        = ((Finset.univ.filter (fun a => (Λ.count (φ a) : ℝ) ≠ 0)).image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ Λ.toFinset.card := Finset.card_le_card hImgSub
      _ ≤ Λ.card := Multiset.toFinset_card_le Λ
      _ = d := hCard
  exact two_spectra_dim_ge_two_pow_pred m p d s₀ s₁ hNz hZeroLines (hSupp Λ₀ hcard0) (hSupp Λ₁ hcard1)

end SpectralEngine

/-! ==========================================================================
## Part 1B — Growing Two-Sided-Open Coupled Dumbbells (`18c-bridge-ranks.md`)
========================================================================== -/

section CoupledDumbbell

open scoped Fin.CommRing

private lemma fin_val_add_nat {n : ℕ} [NeZero n] (u : Fin n) (k : ℕ) (hk : k < n) :
    (u + (k : Fin n)).val = (u.val + k) % n := by
  rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hk]

private lemma fin_val_add_nat_of_lt {n : ℕ} [NeZero n] (u : Fin n) (k : ℕ) (h : u.val + k < n) :
    (u + (k : Fin n)).val = u.val + k := by
  rw [fin_val_add_nat u k (by omega), Nat.mod_eq_of_lt h]

/-- Lobe length `n = 3 + ∑ j, (p j + 1)` of the coupled two-sided-open dumbbell for moduli `p`. -/
def lobeLen {m : ℕ} (p : Fin m → ℕ) : ℕ := 3 + ∑ j : Fin m, (p j + 1)

lemma three_le_lobeLen {m : ℕ} (p : Fin m → ℕ) : 3 ≤ lobeLen p := Nat.le_add_right 3 _

instance instNeZeroLobeLen {m : ℕ} (p : Fin m → ℕ) : NeZero (lobeLen p) :=
  ⟨by have := three_le_lobeLen p; omega⟩

/-- Starting edge index of prime group `j` on each lobe (`3 ≤ groupStart p j`). -/
def groupStart {m : ℕ} (p : Fin m → ℕ) (j : Fin m) : ℕ :=
  3 + ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), (p k + 1)

lemma groupStart_ge_three {m : ℕ} (p : Fin m → ℕ) (j : Fin m) : 3 ≤ groupStart p j :=
  Nat.le_add_right 3 _

lemma groupStart_add_le_lobeLen {m : ℕ} (p : Fin m → ℕ) (j : Fin m) :
    groupStart p j + (p j + 1) ≤ lobeLen p := by
  dsimp only [groupStart, lobeLen]
  have hLe := Finset.sum_le_sum_of_subset
    (Finset.subset_univ (insert j (Finset.univ.filter (fun k : Fin m => k < j)))) (f := fun k => p k + 1)
  rw [Finset.sum_insert (by simp)] at hLe; omega

lemma groupStart_disjoint {m : ℕ} (p : Fin m → ℕ) {j₁ j₂ : Fin m} (hLt : j₁ < j₂) :
    groupStart p j₁ + (p j₁ + 1) ≤ groupStart p j₂ := by
  dsimp only [groupStart]
  have hSub : insert j₁ (Finset.univ.filter (fun k : Fin m => k < j₁)) ⊆
      Finset.univ.filter (fun k : Fin m => k < j₂) := fun k hk => by
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk1).2 hLt⟩
  have hLe := Finset.sum_le_sum_of_subset hSub (f := fun k => p k + 1)
  rw [Finset.sum_insert (by simp)] at hLe; omega

/-- Helper: side embedding `Fin n → DumbbellSite n n`. -/
def lobeSide (n : ℕ) (isLeft : Bool) : Fin n → DumbbellSite n n :=
  if isLeft then Sum.inl else Sum.inr

lemma lobeSide_injective (n : ℕ) (isLeft : Bool) : Function.Injective (lobeSide n isLeft) := by
  cases isLeft <;> intro a b h <;> cases h <;> rfl

/-- Complementary path `R = {2, ..., n - 1}` on the left or right lobe. -/
def lobeCompPath (n : ℕ) (isLeft : Bool) : Finset (DumbbellSite n n) :=
  (Finset.univ.filter (fun i : Fin n => 2 ≤ i.val)).image (lobeSide n isLeft)

/-- Non-crossing forward arc `{g_0, ..., g_0 + p j - 1}` of group `j` on left or right lobe. -/
def groupShortArc {m : ℕ} (p : Fin m → ℕ) (j : Fin m) (isLeft : Bool) :
    Finset (DumbbellSite (lobeLen p) (lobeLen p)) :=
  (Finset.univ.filter (fun i : Fin (lobeLen p) =>
      groupStart p j ≤ i.val ∧ i.val < groupStart p j + p j)).image (lobeSide (lobeLen p) isLeft)

/-- Omitted single site `g_0 + t` (`t : Fin (p j)`) of the `t`-th crossing arc in group `j`. -/
def groupOmitSite {m : ℕ} (p : Fin m → ℕ) (j : Fin m) (t : Fin (p j)) : Fin (lobeLen p) :=
  ⟨groupStart p j + t.val, by have := groupStart_add_le_lobeLen p j; have := t.isLt; omega⟩

/-- Doubly partial crossing premise: all sites on one lobe except `groupOmitSite p j t`,
together with `{h, x} = {0, 1}` on the opposite lobe. -/
def groupCrossScope {m : ℕ} (p : Fin m → ℕ) (j : Fin m) (t : Fin (p j)) (isLeft : Bool) :
    Finset (DumbbellSite (lobeLen p) (lobeLen p)) :=
  ((Finset.univ : Finset (Fin (lobeLen p))).erase (groupOmitSite p j t)).image (lobeSide (lobeLen p) isLeft) ∪
    {lobeSide (lobeLen p) (!isLeft) 0,
     lobeSide (lobeLen p) (!isLeft) ⟨1, by have := three_le_lobeLen p; omega⟩}

/-- Complete two-sided-open coupled dumbbell premise suite `coupledDumbbellPrem p`. -/
def coupledDumbbellPrem {m : ℕ} (p : Fin m → ℕ) :
    Finset (Finset (DumbbellSite (lobeLen p) (lobeLen p))) :=
  {{Sum.inl 0}, {Sum.inr 0},
   lobeCompPath (lobeLen p) true, lobeCompPath (lobeLen p) false} ∪
  (Finset.univ.image fun j : Fin m => groupShortArc p j true) ∪
  (Finset.univ.image fun j : Fin m => groupShortArc p j false) ∪
  (Finset.univ.biUnion fun j : Fin m =>
    Finset.univ.image fun t : Fin (p j) => groupCrossScope p j t true) ∪
  (Finset.univ.biUnion fun j : Fin m =>
    Finset.univ.image fun t : Fin (p j) => groupCrossScope p j t false)

/-- Non-crossing sub-suite obtained by removing all crossing premises. -/
def coupledDumbbellNoCrossPrem {m : ℕ} (p : Fin m → ℕ) :
    Finset (Finset (DumbbellSite (lobeLen p) (lobeLen p))) :=
  {{Sum.inl 0}, {Sum.inr 0},
   lobeCompPath (lobeLen p) true, lobeCompPath (lobeLen p) false} ∪
  (Finset.univ.image fun j : Fin m => groupShortArc p j true) ∪
  (Finset.univ.image fun j : Fin m => groupShortArc p j false)

private lemma dumbbell_sideLeg_mem_inc_iff {n : ℕ} [NeZero n] (isLeft : Bool) (i : Fin n)
    (e : DumbbellSite n n) :
    (some (lobeSide n isLeft i) : DumbbellLeg n n) ∈ dumbbellInc n n e ↔
      e = lobeSide n isLeft i ∨ e = lobeSide n isLeft (i - 1) := by
  cases isLeft <;> cases e with
  | inl a =>
    by_cases h0 : a = 0 <;> simp only [lobeSide, dumbbellInc, h0, ↓reduceIte,
      Bool.false_eq_true, Finset.empty_union, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert, reduceCtorEq, false_or, Option.some.injEq, Sum.inl.injEq, or_self]
    all_goals exact ⟨fun h => by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (by ring),
      fun h => by rcases h with rfl | h; exact Or.inl rfl; right; rw [h]; ring⟩
  | inr b =>
    by_cases h0 : b = 0 <;> simp only [lobeSide, dumbbellInc, h0, ↓reduceIte,
      Bool.false_eq_true, Finset.empty_union, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert, reduceCtorEq, false_or, Option.some.injEq, Sum.inr.injEq, or_self]
    all_goals exact ⟨fun h => by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (by ring),
      fun h => by rcases h with rfl | h; exact Or.inl rfl; right; rw [h]; ring⟩

private lemma dumbbell_none_mem_inc_iff' {n : ℕ} [NeZero n] (e : DumbbellSite n n) :
    (none : DumbbellLeg n n) ∈ dumbbellInc n n e ↔ e = Sum.inl 0 ∨ e = Sum.inr 0 := by
  cases e with
  | inl a => by_cases h0 : a = 0 <;> simp [dumbbellInc, h0]
  | inr b => by_cases h0 : b = 0 <;> simp [dumbbellInc, h0]

/-- Unified boundary formula for any proper zero-avoiding lobe arc `{u, ..., u + len - 1}` (`1 ≤ u`, `1 ≤ len`, `u + len ≤ n`). -/
private lemma boundaryLegs_lobeArc_avoidZero {n : ℕ} [NeZero n] (hn : 3 ≤ n) (isLeft : Bool)
    (u : Fin n) (len : ℕ) (h1 : 1 ≤ len) (hu : 1 ≤ u.val) (hBound : u.val + len ≤ n) :
    let S := (Finset.univ.filter (fun i : Fin n => u.val ≤ i.val ∧ i.val < u.val + len)).image (lobeSide n isLeft)
    boundaryLegs (dumbbellInc n n) S =
      {some (lobeSide n isLeft u), some (lobeSide n isLeft (u + (len : Fin n)))} := by
  intro S
  have hInS : ∀ i : Fin n, lobeSide n isLeft i ∈ S ↔ u.val ≤ i.val ∧ i.val < u.val + len := fun i => by
    simp [S, (lobeSide_injective n isLeft).eq_iff]
  have hNotOpp : ∀ i : Fin n, lobeSide n (!isLeft) i ∉ S := fun i h => by
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩; cases isLeft <;> cases hk
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  cases l with
  | none =>
    simp only [reduceCtorEq, or_self, iff_false, not_and]
    rintro ⟨e, he, hle⟩ _
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
    have hiB := (Finset.mem_filter.mp hi).2
    rcases (dumbbell_none_mem_inc_iff' _).mp hle with h | h <;> cases isLeft <;> cases h <;> (have h0 := hiB.1; rw [Fin.val_zero] at h0; omega)
  | some a =>
    have hCases : (∃ i, a = lobeSide n isLeft i) ∨ (∃ i, a = lobeSide n (!isLeft) i) := by
      cases a <;> cases isLeft <;> simp [lobeSide]
    rcases hCases with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Option.some.injEq, (lobeSide_injective n isLeft).eq_iff]
      constructor
      · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
        rcases (dumbbell_sideLeg_mem_inc_iff isLeft i e₁).mp hl₁ with rfl | rfl <;>
        rcases (dumbbell_sideLeg_mem_inc_iff isLeft i e₂).mp hl₂ with rfl | rfl
        · exact absurd he₁ he₂
        · have h1' := (hInS i).mp he₁; have h2' := mt (hInS (i - 1)).mpr he₂
          have hi0 : i ≠ 0 := fun h => by have h0 := h1'.1; rw [h, Fin.val_zero] at h0; omega
          rw [Fin.val_sub_one_of_ne_zero hi0] at h2'; left; exact Fin.ext (by omega)
        · have h1' := (hInS (i - 1)).mp he₁; have h2' := mt (hInS i).mpr he₂
          have hSub : (i - 1) + 1 = i := by ring
          by_cases hlt : (i - 1).val + 1 < n
          · have hiVal : i.val = (i - 1).val + 1 := by
              conv_lhs => rw [← hSub]
              rw [Fin.val_add, fin_val_one_of_lt (by omega), Nat.mod_eq_of_lt hlt]
            right; apply Fin.ext
            rw [fin_val_add_nat_of_lt u len (by omega)]; omega
          · have hLast : (i - 1).val + 1 = n := by have := (i - 1).isLt; omega
            have hi0 : i = 0 := by
              rw [← hSub]; apply Fin.ext; rw [Fin.val_add, fin_val_one_of_lt (by omega), hLast, Nat.mod_self]; rfl
            right; rw [hi0]; apply Fin.ext
            rw [fin_val_add_nat u len (by omega), show u.val + len = n by omega, Nat.mod_self]; rfl
        · exact absurd he₁ he₂
      · rintro (hiEq | hiEq)
        · rw [hiEq]
          have hu0 : u ≠ 0 := fun h => by rw [h, Fin.val_zero] at hu; omega
          refine ⟨⟨lobeSide n isLeft u, (hInS u).mpr ⟨le_rfl, by omega⟩, (dumbbell_sideLeg_mem_inc_iff isLeft u _).mpr (Or.inl rfl)⟩,
                  ⟨lobeSide n isLeft (u - 1), fun h => by have := (hInS _).mp h; rw [Fin.val_sub_one_of_ne_zero hu0] at this; omega,
                    (dumbbell_sideLeg_mem_inc_iff isLeft u _).mpr (Or.inr rfl)⟩⟩
        · rw [hiEq]
          have hPred : (u + (len : Fin n) - 1).val = u.val + len - 1 := by
            have h1' : u + (len : Fin n) - 1 = u + ((len - 1 : ℕ) : Fin n) := by
              have hNat : len = (len - 1) + 1 := by omega
              rw [show (len : Fin n) = ((len - 1 + 1 : ℕ) : Fin n) by rw [← hNat]]; push_cast; ring
            rw [h1', fin_val_add_nat_of_lt u (len - 1) (by omega)]; omega
          have hNotIn : ¬ (u.val ≤ (u + (len : Fin n)).val ∧ (u + (len : Fin n)).val < u.val + len) := by
            rw [fin_val_add_nat u len (by omega)]
            by_cases hlt : u.val + len < n
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · rw [show u.val + len = n by omega, Nat.mod_self]; omega
          refine ⟨⟨lobeSide n isLeft (u + (len : Fin n) - 1), (hInS _).mpr (by rw [hPred]; omega),
                    (dumbbell_sideLeg_mem_inc_iff isLeft _ _).mpr (Or.inr rfl)⟩,
                  ⟨lobeSide n isLeft (u + (len : Fin n)), fun h => hNotIn ((hInS _).mp h),
                    (dumbbell_sideLeg_mem_inc_iff isLeft _ _).mpr (Or.inl rfl)⟩⟩
    · simp only [Option.some.injEq, show lobeSide n (!isLeft) i ≠ lobeSide n isLeft u by cases isLeft <;> simp [lobeSide],
        show lobeSide n (!isLeft) i ≠ lobeSide n isLeft (u + (len : Fin n)) by cases isLeft <;> simp [lobeSide],
        or_self, iff_false, not_and]
      rintro ⟨e₁, he₁, hl₁⟩ _
      rcases (dumbbell_sideLeg_mem_inc_iff (!isLeft) i e₁).mp hl₁ with rfl | rfl <;> exact hNotOpp _ he₁

/-- Every crossing premise in `coupledDumbbellPrem p` contracts the bridge internally and leaves
**exactly 4 open cycle edges**: `2` on the left lobe and `2` on the right lobe. -/
theorem coupledDumbbellPrem_crossing_four_open {m : ℕ} (p : Fin m → ℕ)
    (j : Fin m) (t : Fin (p j)) (isLeft : Bool) :
    let n := lobeLen p
    let g := groupOmitSite p j t
    let c2 : Fin n := ⟨2, by have := three_le_lobeLen p; omega⟩
    let B := boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft)
    (none : DumbbellLeg n n) ∉ B ∧
    B = {some (lobeSide n isLeft g), some (lobeSide n isLeft (g + 1)),
         some (lobeSide n (!isLeft) 0), some (lobeSide n (!isLeft) c2)} := by
  intro n g c2 B
  have hn3 : 3 ≤ n := three_le_lobeLen p
  have hg3 : 3 ≤ g.val := by dsimp [g, groupOmitSite]; have := groupStart_ge_three p j; omega
  have hgNe0 : g ≠ 0 := fun h => by rw [h, Fin.val_zero] at hg3; omega
  let c1 : Fin n := ⟨1, by omega⟩
  have h01 : (0 : Fin n) + 1 = c1 := Fin.ext (by rw [zero_add, fin_val_one_of_lt (by omega)])
  have h12 : c1 + 1 = c2 := Fin.ext (by rw [Fin.val_add, fin_val_one_of_lt (by omega)]; change (1 + 1) % n = 2; exact Nat.mod_eq_of_lt (by omega))
  have hSubNe : ∀ x : Fin n, x - 1 ≠ x := fun x h => by
    have : (1 : Fin n) = 0 := by linear_combination -h
    have hv := congrArg Fin.val this; rw [fin_val_one_of_lt (by omega), Fin.val_zero] at hv; omega
  have hInSide : ∀ i : Fin n, lobeSide n isLeft i ∈ groupCrossScope p j t isLeft ↔ i ≠ g := fun i => by
    dsimp only [n, g]
    have hDisj : ∀ k, lobeSide (lobeLen p) isLeft i ≠ lobeSide (lobeLen p) (!isLeft) k := fun k h => by cases isLeft <;> cases h
    simp [groupCrossScope, (lobeSide_injective _ isLeft).eq_iff, hDisj]
  have hInOpp : ∀ i : Fin n, lobeSide n (!isLeft) i ∈ groupCrossScope p j t isLeft ↔ i = 0 ∨ i = c1 := fun i => by
    dsimp only [n, c1]
    have hDisj : ∀ k, lobeSide (lobeLen p) isLeft k ≠ lobeSide (lobeLen p) (!isLeft) i := fun k h => by cases isLeft <;> cases h
    simp [groupCrossScope, (lobeSide_injective _ (!isLeft)).eq_iff, hDisj]
  have hEq : B = {some (lobeSide n isLeft g), some (lobeSide n isLeft (g + 1)),
                  some (lobeSide n (!isLeft) 0), some (lobeSide n (!isLeft) c2)} := by
    ext l; simp only [B, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    cases l with
    | none =>
      simp only [reduceCtorEq, or_self, iff_false, not_and]
      rintro _ ⟨e, heNot, hne⟩
      rcases (dumbbell_none_mem_inc_iff' e).mp hne with rfl | rfl <;> cases isLeft
      · exact heNot ((hInOpp 0).mpr (Or.inl rfl))
      · exact heNot ((hInSide 0).mpr hgNe0.symm)
      · exact heNot ((hInSide 0).mpr hgNe0.symm)
      · exact heNot ((hInOpp 0).mpr (Or.inl rfl))
    | some a =>
      have hCases : (∃ i, a = lobeSide n isLeft i) ∨ (∃ i, a = lobeSide n (!isLeft) i) := by
        cases a <;> cases isLeft <;> simp [lobeSide]
      rcases hCases with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hDisj : ∀ k, lobeSide n isLeft i ≠ lobeSide n (!isLeft) k := fun k h => by cases isLeft <;> cases h
        simp only [Option.some.injEq, (lobeSide_injective n isLeft).eq_iff, hDisj, or_false]
        constructor
        · rintro ⟨_, ⟨e₂, he₂, hl₂⟩⟩
          rcases (dumbbell_sideLeg_mem_inc_iff isLeft i e₂).mp hl₂ with rfl | rfl
          · left; by_contra hne; exact he₂ ((hInSide i).mpr hne)
          · right; by_contra hne; exact he₂ ((hInSide (i - 1)).mpr fun h => hne (by linear_combination h))
        · rintro (rfl | rfl)
          · exact ⟨⟨lobeSide n isLeft (g - 1), (hInSide _).mpr (hSubNe g), (dumbbell_sideLeg_mem_inc_iff isLeft g _).mpr (Or.inr rfl)⟩,
                   ⟨lobeSide n isLeft g, fun h => (hInSide g).mp h rfl, (dumbbell_sideLeg_mem_inc_iff isLeft g _).mpr (Or.inl rfl)⟩⟩
          · exact ⟨⟨lobeSide n isLeft (g + 1), (hInSide _).mpr fun h => hSubNe (g + 1) (by linear_combination -h),
                     (dumbbell_sideLeg_mem_inc_iff isLeft (g + 1) _).mpr (Or.inl rfl)⟩,
                   ⟨lobeSide n isLeft g, fun h => (hInSide g).mp h rfl,
                     (dumbbell_sideLeg_mem_inc_iff isLeft (g + 1) _).mpr (Or.inr (by ring))⟩⟩
      · have hDisj : ∀ k, lobeSide n (!isLeft) i ≠ lobeSide n isLeft k := fun k h => by cases isLeft <;> cases h
        simp only [Option.some.injEq, (lobeSide_injective n (!isLeft)).eq_iff, hDisj, false_or]
        constructor
        · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
          rcases (dumbbell_sideLeg_mem_inc_iff (!isLeft) i e₁).mp hl₁ with rfl | rfl
          · rcases (hInOpp i).mp he₁ with rfl | rfl
            · exact Or.inl rfl
            · exfalso; rcases (dumbbell_sideLeg_mem_inc_iff (!isLeft) c1 e₂).mp hl₂ with rfl | rfl
              · exact he₂ ((hInOpp c1).mpr (Or.inr rfl))
              · exact he₂ ((hInOpp _).mpr (Or.inl (by rw [← h01]; ring)))
          · rcases (hInOpp (i - 1)).mp he₁ with h0 | h1
            · exfalso; have hi1 : i = c1 := by rw [← h01, ← h0]; ring
              rcases (dumbbell_sideLeg_mem_inc_iff (!isLeft) i e₂).mp hl₂ with rfl | rfl
              · exact he₂ ((hInOpp i).mpr (Or.inr hi1))
              · exact he₂ ((hInOpp _).mpr (Or.inl h0))
            · right; rw [← h12, ← h1]; ring
        · rintro (rfl | rfl)
          · refine ⟨⟨lobeSide n (!isLeft) 0, (hInOpp 0).mpr (Or.inl rfl), (dumbbell_sideLeg_mem_inc_iff (!isLeft) 0 _).mpr (Or.inl rfl)⟩,
                    ⟨lobeSide n (!isLeft) (0 - 1), fun h => ?_, (dumbbell_sideLeg_mem_inc_iff (!isLeft) 0 _).mpr (Or.inr rfl)⟩⟩
            rcases (hInOpp _).mp h with h1 | h2
            · exact hSubNe 0 h1
            · have : c2 = 0 := by rw [← h12, ← h2]; ring
              have hv := congrArg Fin.val this; simp [c2] at hv
          · refine ⟨⟨lobeSide n (!isLeft) c1, (hInOpp c1).mpr (Or.inr rfl),
                      (dumbbell_sideLeg_mem_inc_iff (!isLeft) c2 _).mpr (Or.inr (by rw [← h12]; ring))⟩,
                    ⟨lobeSide n (!isLeft) c2, fun h => ?_, (dumbbell_sideLeg_mem_inc_iff (!isLeft) c2 _).mpr (Or.inl rfl)⟩⟩
            rcases (hInOpp c2).mp h with h1 | h2 <;> (have hv := congrArg Fin.val ‹_›; simp [c1, c2] at hv)
  exact ⟨hEq ▸ by simp, hEq⟩

/-- **Removing all crossing premises collapses minimum width to `1` (`coupledDumbbell_noCross_scalar_twin`):**
Site `inl 1` never appears in `coupledDumbbellNoCrossPrem p`. -/
theorem coupledDumbbell_noCross_scalar_twin (K : Type) [Field K] {m : ℕ} (p : Fin m → ℕ) :
    TwinLE K (dumbbellInc (lobeLen p) (lobeLen p)) (coupledDumbbellNoCrossPrem p) 1 := by
  let n := lobeLen p
  have hn3 : 3 ≤ n := three_le_lobeLen p
  let xL : DumbbellSite n n := Sum.inl ⟨1, by omega⟩
  have hxNot : ∀ A ∈ coupledDumbbellNoCrossPrem p, xL ∉ A := by
    intro A hA
    simp only [coupledDumbbellNoCrossPrem, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hA
    rcases hA with ((rfl | rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · simp [xL]
    · simp [xL]
    · simp only [lobeCompPath, lobeSide, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, not_exists, not_and, xL, Sum.inl.injEq]
      intro i hi hEq; have := congrArg Fin.val hEq; simp at this; omega
    · simp [lobeCompPath, lobeSide, xL]
    · simp only [groupShortArc, lobeSide, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, not_exists, not_and, xL, Sum.inl.injEq]
      intro i hi hEq; have h1 := congrArg Fin.val hEq; have h2 := groupStart_ge_three p j; simp at h1; omega
    · simp [groupShortArc, lobeSide, xL]
  let T₀ : ∀ e : DumbbellSite n n, HNTensorK K (fun _ => Fin 1) (dumbbellInc n n e) := fun _ _ => 1
  let T₁ : ∀ e : DumbbellSite n n, HNTensorK K (fun _ => Fin 1) (dumbbellInc n n e) := fun e _ => if e = xL then 0 else 1
  refine ⟨fun _ => Fin 1, inferInstance, inferInstance, fun _ => by simp, T₀, T₁, ?_, ?_⟩
  · intro A hA; funext x; unfold evalSubTNK
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => by
      have hne : e.1 ≠ xL := fun h => hxNot A hA (h ▸ e.2); simp [T₀, T₁, hne]
  · intro hEq
    have hAt := congrFun hEq emptyLegAssign
    unfold evalFullTNK evalSubTNK at hAt
    let w0 : LegAssign (fun _ : DumbbellLeg n n => Fin 1)
        ((Finset.univ : Finset (DumbbellSite n n)).biUnion (dumbbellInc n n) \ ∅) := fun _ => 0
    have hUniq : ∀ w, w = w0 := fun w => funext fun l => Fin.eq_zero (w l)
    rw [Finset.sum_eq_single w0 (fun w _ hne => absurd (hUniq w) hne) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single w0 (fun w _ hne => absurd (hUniq w) hne) (fun h => absurd (Finset.mem_univ _) h)] at hAt
    rw [Finset.prod_eq_one (fun (_ : ↥(Finset.univ : Finset (DumbbellSite n n))) _ => rfl),
        Finset.prod_eq_zero (Finset.mem_univ ⟨xL, Finset.mem_univ _⟩) (by simp [T₁])] at hAt
    exact one_ne_zero hAt

/-! ### Cycle Matrix Calculus & Effective Lobe Contraction -/

/-- General cycle product of `len` consecutive rectangular matrices starting at edge `u : Fin n`. -/
def cycleChainProd {K : Type} [CommSemiring K] {n : ℕ} [NeZero n]
    {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (M : ∀ i : Fin n, Matrix (D (i + 1)) (D i) K) (u : Fin n) :
    ∀ len : ℕ, Matrix (D (u + (len : Fin n))) (D u) K
  | 0 => cast (by simp) (1 : Matrix (D u) (D u) K)
  | len + 1 =>
    cast (congrArg (fun idx => Matrix (D idx) (D u) K) (by push_cast; ring))
      (M (u + (len : Fin n)) * cycleChainProd M u len)

lemma cycleChainProd_add {K : Type} [CommSemiring K] {n : ℕ} [NeZero n]
    {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (M : ∀ i : Fin n, Matrix (D (i + 1)) (D i) K) (u : Fin n) (a b : ℕ) :
    cycleChainProd M u (a + b) =
      cast (congrArg (fun idx => Matrix (D idx) (D u) K) (by push_cast; ring))
        (cycleChainProd M (u + (a : Fin n)) b * cycleChainProd M u a) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, cycleChainProd]
    have hAux : ∀ (v : Fin n) (hv : v = u + (a : Fin n))
        (hC1 : Matrix (D (u + (a : Fin n))) (D (u + (a : Fin n))) K = Matrix (D v) (D (u + (a : Fin n))) K)
        (hC2 : Matrix (D v) (D u) K = Matrix (D (u + (a : Fin n))) (D u) K),
        cycleChainProd M u a = cast hC2 (cast hC1 (1 : Matrix (D (u + (a : Fin n))) (D (u + (a : Fin n))) K) * cycleChainProd M u a) := by
      rintro _ rfl _ _; simp
    exact hAux _ (by simp) _ _
  | succ b ih =>
    have hCastMul : ∀ {α₁ α₂ β γ : Type} [Fintype β] (h : α₁ = α₂)
        (X : Matrix α₁ β K) (Y : Matrix β γ K),
        cast (by rw [h]) (X * Y) = (cast (by rw [h]) X : Matrix α₂ β K) * Y := by rintro _ _ _ _ _ rfl _ _; rfl
    have hAssoc : ∀ (x y : ℕ) (h : x = y),
        cycleChainProd M u x = cast (congrArg (fun k : ℕ => Matrix (D (u + (k : Fin n))) (D u) K) h.symm) (cycleChainProd M u y) := by
      rintro _ _ rfl; rfl
    have hEq1 : cycleChainProd M u (a + (b + 1)) =
        cast (congrArg (fun idx => Matrix (D idx) (D u) K) (by push_cast; ring))
          (M (u + ((a + b : ℕ) : Fin n)) * cycleChainProd M u (a + b)) := by
      rw [hAssoc (a + (b + 1)) ((a + b) + 1) (Nat.add_assoc a b 1).symm]
      dsimp only [cycleChainProd]; rw [cast_cast]
    rw [hEq1, ih]; dsimp only [cycleChainProd]
    have hIdx : (u + (a : Fin n)) + (b : Fin n) = u + ((a + b : ℕ) : Fin n) := by push_cast; ring
    have hAux : ∀ (w₁ w₂ : Fin n) (hw : w₁ = w₂)
        (A1 : Matrix (D (w₁ + 1)) (D w₁) K) (A2 : Matrix (D (w₂ + 1)) (D w₂) K) (hA : HEq A1 A2)
        (B : Matrix (D w₁) (D (u + (a : Fin n))) K) (C : Matrix (D (u + (a : Fin n))) (D u) K)
        (v : Fin n) (hv1 : w₁ + 1 = v) (hv2 : w₂ + 1 = v),
        cast (by rw [hv2]) (A2 * (cast (by rw [hw]) (B * C) : Matrix (D w₂) (D u) K)) =
          (cast (by rw [hv1]) (A1 * B) : Matrix (D v) (D (u + (a : Fin n))) K) * C := by
      rintro _ _ rfl A1 _ hA B C _ rfl _; cases eq_of_heq hA; simp [Matrix.mul_assoc]
    have h1 := hAux _ _ hIdx (M _) (M _) (by rw [hIdx]) (cycleChainProd M (u + (a : Fin n)) b)
      (cycleChainProd M u a) (u + ((a + (b + 1) : ℕ) : Fin n)) (by push_cast; ring) (by push_cast; ring)
    have hD : D (u + (a : Fin n) + ((b + 1 : ℕ) : Fin n)) = D (u + ((a + (b + 1) : ℕ) : Fin n)) :=
      congrArg D (by push_cast; ring)
    conv_rhs => rw [hCastMul hD, cast_cast]
    exact h1

/-- One-turn cycle matrix at edge `u : Fin n`. -/
def cycleOneTurn {K : Type} [CommSemiring K] {n : ℕ} [NeZero n]
    {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (M : ∀ i : Fin n, Matrix (D (i + 1)) (D i) K) (u : Fin n) : Matrix (D u) (D u) K :=
  cast (by simp) (cycleChainProd M u n)

lemma cycleChainProd_mul_n {K : Type} [CommSemiring K] {n : ℕ} [NeZero n]
    {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (M : ∀ i : Fin n, Matrix (D (i + 1)) (D i) K) (u : Fin n) (k : ℕ) :
    cast (congrArg (fun idx => Matrix (D idx) (D u) K) (by simp : u + ((k * n : ℕ) : Fin n) = u))
      (cycleChainProd M u (k * n)) =
      (cycleOneTurn M u) ^ k := by
  induction k with
  | zero =>
    have hZ : ∀ (m : ℕ) (hm : m = 0) (h : u + (m : Fin n) = u),
        cast (congrArg (fun idx => Matrix (D idx) (D u) K) h) (cycleChainProd M u m) = 1 := by
      rintro _ rfl _; simp [cycleChainProd]
    rw [pow_zero]; exact hZ (0 * n) (Nat.zero_mul n) (by simp)
  | succ k ih =>
    have hAux : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : u + (m₁ : Fin n) = u) (h2 : u + (m₂ : Fin n) = u),
        cast (by rw [h1]) (cycleChainProd M u m₁) = cast (by rw [h2]) (cycleChainProd M u m₂) := by
      rintro m _ rfl _ _; rfl
    rw [hAux ((k + 1) * n) (k * n + n) (by ring) (by simp) (by simp),
        cycleChainProd_add M u (k * n) n, pow_succ', ← ih]; unfold cycleOneTurn
    have hkn : u + ((k * n : ℕ) : Fin n) = u := by simp
    have hAux2 : ∀ (v : Fin n) (hv : v = u) (X : Matrix (D (v + (n : Fin n))) (D v) K)
        (X' : Matrix (D (u + (n : Fin n))) (D u) K) (hX : HEq X X') (Y : Matrix (D v) (D u) K),
        (cast (by rw [hv]; simp) (X * Y) : Matrix (D u) (D u) K) =
          (cast (by simp) X' : Matrix (D u) (D u) K) * (cast (by rw [hv]) Y : Matrix (D u) (D u) K) := by
      rintro v rfl X _ hX Y; cases eq_of_heq hX
      have hA : ∀ (w : Fin n) (hw : w = v) (A : Matrix (D w) (D v) K) (B : Matrix (D v) (D v) K),
          (cast (by rw [hw]) (A * B) : Matrix (D v) (D v) K) = (cast (by rw [hw]) A : Matrix (D v) (D v) K) * B := by rintro _ rfl _ _; rfl
      exact hA _ (by simp) X Y
    rw [cast_cast]
    exact hAux2 _ hkn (cycleChainProd M _ n) (cycleChainProd M u n) (by rw [hkn]) (cycleChainProd M u (k * n))

lemma cycleOneTurn_trace_pow_eq {K : Type} [CommSemiring K] {n : ℕ} [NeZero n]
    {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (M : ∀ i : Fin n, Matrix (D (i + 1)) (D i) K) (u v : Fin n) {r : ℕ} (hr : 1 ≤ r) :
    ((cycleOneTurn M u) ^ r).trace = ((cycleOneTurn M v) ^ r).trace := by
  let a : ℕ := (v - u).val
  have huv : u + (a : Fin n) = v := by dsimp [a]; simp
  let b : ℕ := n - a
  have hab : a + b = n := by have := (v - u).isLt; omega
  have hvu : v + (b : Fin n) = u := by
    rw [← huv, show (u + (a : Fin n)) + (b : Fin n) = u + ((a + b : ℕ) : Fin n) by push_cast; ring, hab]; simp
  let A : Matrix (D u) (D v) K := cast (by rw [hvu]) (cycleChainProd M v b)
  let B : Matrix (D v) (D u) K := cast (by rw [huv]) (cycleChainProd M u a)
  have hSplit : ∀ (x y : Fin n) (p q : ℕ) (hpq : p + q = n) (hxy : x + (p : Fin n) = y) (hyx : y + (q : Fin n) = x),
      cycleOneTurn M x = (cast (by rw [hyx]) (cycleChainProd M y q) : Matrix (D x) (D y) K) *
        (cast (by rw [hxy]) (cycleChainProd M x p) : Matrix (D y) (D x) K) := by
    intro x y p q hpq hxy hyx; unfold cycleOneTurn
    have hCast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : x + (m₁ : Fin n) = x) (h2 : x + (m₂ : Fin n) = x),
        cast (by rw [h1]) (cycleChainProd M x m₁) = cast (by rw [h2]) (cycleChainProd M x m₂) := by rintro _ _ rfl _ _; rfl
    rw [hCast n (p + q) hpq.symm (by simp) (by rw [hpq]; simp), cycleChainProd_add M x p q]
    have hAux : ∀ (w : Fin n) (hw : w = y) (X : Matrix (D (w + (q : Fin n))) (D w) K)
        (X' : Matrix (D (y + (q : Fin n))) (D y) K) (hX : HEq X X') (Y : Matrix (D w) (D x) K),
        cast (by rw [hw, hyx]) (X * Y) =
          (cast (by rw [hyx]) X' : Matrix (D x) (D y) K) * (cast (by rw [hw]) Y : Matrix (D y) (D x) K) := by
      rintro w rfl X _ hX Y; cases eq_of_heq hX
      have hA : ∀ (z : Fin n) (hz : z = x) (P : Matrix (D z) (D w) K) (Q : Matrix (D w) (D x) K),
          cast (by rw [hz]) (P * Q) = (cast (by rw [hz]) P : Matrix (D x) (D w) K) * Q := by rintro _ rfl _ _; rfl
      exact hA _ hyx X Y
    rw [cast_cast]
    exact hAux _ hxy (cycleChainProd M _ q) (cycleChainProd M y q) (by rw [hxy]) (cycleChainProd M x p)
  rw [hSplit u v a b hab huv hvu, hSplit v u b a (by omega) hvu huv]
  exact trace_mul_pow_comm A B hr

lemma cycleChainProd_eq_sum {K : Type} [CommSemiring K] {n : ℕ} [NeZero n]
    {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (M : ∀ i : Fin n, Matrix (D (i + 1)) (D i) K) (u : Fin n) :
    ∀ (len : ℕ) (xOut : D (u + (len : Fin n))) (xIn : D u),
      cycleChainProd M u len xOut xIn =
        ∑ f : { f : ∀ t : Fin (len + 1), D (u + (t.val : Fin n)) //
            f 0 = cast (by simp) xIn ∧ f (Fin.last len) = xOut },
          ∏ k : Fin len,
            M (u + (k.val : Fin n))
              (cast (congrArg D (by simp only [Fin.val_succ]; push_cast; ring)) (f.1 k.succ))
              (f.1 k.castSucc)
  | 0, xOut, xIn => by
    by_cases hEq : xOut = cast (by simp) xIn
    · subst hEq
      let f0 : { f : ∀ t : Fin 1, D (u + (t.val : Fin n)) //
          f 0 = cast (by simp) xIn ∧ f (Fin.last 0) = cast (by simp) xIn } :=
        ⟨fun t => cast (by rw [Fin.eq_zero t]) (cast (by simp) xIn), rfl, rfl⟩
      rw [Finset.sum_eq_single f0]
      · simp only [Finset.univ_eq_empty, Finset.prod_empty, cycleChainProd]
        have hAux : ∀ (v : Fin n) (hv : u = v) (x : D u),
            (cast (by rw [hv]) (1 : Matrix (D u) (D u) K) : Matrix (D v) (D u) K) (cast (by rw [hv]) x) x = 1 := by
          rintro _ rfl x; simp
        exact hAux _ (by simp) xIn
      · intro f _ hne; exact absurd (Subtype.ext <| funext fun t => by rw [Fin.eq_zero t]; exact f.2.1) hne
      · intro h; exact absurd (Finset.mem_univ f0) h
    · rw [Finset.sum_eq_zero]
      · simp only [cycleChainProd]
        have hAux : ∀ (v : Fin n) (hv : u = v) (y : D v) (x : D u), y ≠ cast (by rw [hv]) x →
            (cast (by rw [hv]) (1 : Matrix (D u) (D u) K) : Matrix (D v) (D u) K) y x = 0 := by
          rintro _ rfl y x hne; exact Matrix.one_apply_ne hne
        exact hAux _ (by simp) xOut xIn hEq
      · intro f _; exact absurd (f.2.2.symm.trans f.2.1) hEq
  | len + 1, xOut, xIn => by
    let eSig :
        { f : ∀ t : Fin (len + 2), D (u + (t.val : Fin n)) // f 0 = cast (by simp) xIn ∧ f (Fin.last (len + 1)) = xOut } ≃
        Σ mid : D (u + (len : Fin n)),
          { f : ∀ t : Fin (len + 1), D (u + (t.val : Fin n)) // f 0 = cast (by simp) xIn ∧ f (Fin.last len) = mid } :=
      { toFun := fun f => ⟨f.1 (Fin.last len).castSucc, ⟨fun t => f.1 t.castSucc, f.2.1, rfl⟩⟩
        invFun := fun ⟨mid, f⟩ =>
          ⟨fun t => if h : t.val < len + 1 then f.1 ⟨t.val, h⟩
                    else cast (congrArg (fun k : ℕ => D (u + (k : Fin n))) (by have := t.isLt; omega)) xOut,
           by simp [f.2.1], by simp⟩
        left_inv := fun f => Subtype.ext <| funext fun t => by
          by_cases h : t.val < len + 1
          · simp only [h, ↓reduceDIte]; rfl
          · simp only [h, ↓reduceDIte]; have ht : t = Fin.last (len + 1) := Fin.ext (by have := t.isLt; simp; omega)
            subst ht; exact f.2.2.symm
        right_inv := fun ⟨mid, ⟨f, hf0, hfl⟩⟩ => by
          have hSig : ∀ (m₁ m₂ : D (u + (len : Fin n))) (_ : m₁ = m₂)
              (f₁ : { f : ∀ t : Fin (len + 1), D (u + (t.val : Fin n)) // f 0 = cast (by simp) xIn ∧ f (Fin.last len) = m₁ })
              (f₂ : { f : ∀ t : Fin (len + 1), D (u + (t.val : Fin n)) // f 0 = cast (by simp) xIn ∧ f (Fin.last len) = m₂ }),
              f₁.1 = f₂.1 →
                (⟨m₁, f₁⟩ : Σ m : D (u + (len : Fin n)), { f : ∀ t : Fin (len + 1), D (u + (t.val : Fin n)) // f 0 = cast (by simp) xIn ∧ f (Fin.last len) = m }) =
                ⟨m₂, f₂⟩ := by
            rintro m _ rfl ⟨f₁, _, _⟩ ⟨f₂, _, _⟩ h; cases h; rfl
          dsimp only
          refine hSig _ _ (by
            simp only [Fin.val_castSucc, Fin.val_last, lt_add_iff_pos_right, Nat.zero_lt_one, ↓reduceDIte]
            exact hfl) _ _ (funext fun t => ?_)
          dsimp only; have hlt : t.castSucc.val < len + 1 := t.isLt; simp only [hlt, ↓reduceDIte]; rfl }
    rw [← Equiv.sum_comp eSig.symm, Fintype.sum_sigma]
    have hCastEntry : ∀ (v₁ v₂ : Fin n) (hv : v₁ = v₂) (A : Matrix (D v₁) (D u) K) (y : D v₂),
        (cast (by rw [hv]) A : Matrix (D v₂) (D u) K) y xIn = A (cast (by rw [hv.symm]) y) xIn := by rintro _ _ rfl _ _; rfl
    dsimp only [cycleChainProd]
    rw [hCastEntry _ _ (by push_cast; ring) _ xOut, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun mid _ => ?_
    rw [cycleChainProd_eq_sum M u len mid xIn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
    · exact Finset.prod_congr rfl fun k _ => by
        dsimp only [eSig, Equiv.coe_fn_symm_mk]
        simp only [show k.castSucc.succ.val < len + 1 by simp, show k.castSucc.castSucc.val < len + 1 by simp, ↓reduceDIte]; rfl
    · dsimp only [eSig, Equiv.coe_fn_symm_mk]
      have hNot : ¬ ((Fin.last len).succ.val < len + 1) := by simp
      have hLt : (Fin.last len).castSucc.val < len + 1 := by simp
      simp only [hNot, hLt, ↓reduceDIte, Fin.val_last, cast_cast]
      exact congrArg (M (u + (len : Fin n)) (cast _ xOut)) f.2.2.symm

/-- Lobe non-hub site matrix `M i` (`i ≠ 0`) and hub-slice matrix at bridge index `b`. -/
def dumbbellNonHubMat {K : Type} [Field K] {n : ℕ} [NeZero n] {Dom : DumbbellLeg n n → Type}
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e))
    (isLeft : Bool) (i : Fin n) (hi : i ≠ 0) :
    Matrix (Dom (some (lobeSide n isLeft (i + 1)))) (Dom (some (lobeSide n isLeft i))) K :=
  fun xOut xIn =>
    have hInc : dumbbellInc n n (lobeSide n isLeft i) = {some (lobeSide n isLeft i), some (lobeSide n isLeft (i + 1))} := by
      cases isLeft <;> simp [lobeSide, dumbbellInc, hi]
    T (lobeSide n isLeft i) fun leg =>
      if h : leg.1 = some (lobeSide n isLeft (i + 1)) then cast (by rw [h]) xOut
      else cast (congrArg Dom (by
        have hM : leg.1 ∈ ({some (lobeSide n isLeft i), some (lobeSide n isLeft (i + 1))} : Finset _) := by
          rw [← hInc]; exact leg.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hM
        exact (hM.resolve_right h).symm)) xIn

def dumbbellHubSliceMat {K : Type} [Field K] {n : ℕ} [NeZero n] {Dom : DumbbellLeg n n → Type}
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e))
    (isLeft : Bool) (b : Dom none) :
    Matrix (Dom (some (lobeSide n isLeft (0 + 1)))) (Dom (some (lobeSide n isLeft 0))) K :=
  fun xOut xIn =>
    have hInc : dumbbellInc n n (lobeSide n isLeft 0) = {none, some (lobeSide n isLeft 0), some (lobeSide n isLeft (0 + 1))} := by
      cases isLeft <;> (ext l; simp [lobeSide, dumbbellInc]; tauto)
    T (lobeSide n isLeft 0) fun leg =>
      if h0 : leg.1 = none then cast (by rw [h0]) b
      else if h1 : leg.1 = some (lobeSide n isLeft (0 + 1)) then cast (by rw [h1]) xOut
      else cast (congrArg Dom (by
        have hM : leg.1 ∈ ({none, some (lobeSide n isLeft 0), some (lobeSide n isLeft (0 + 1))} : Finset _) := by
          rw [← hInc]; exact leg.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hM
        exact ((hM.resolve_left h0).resolve_right h1).symm)) xIn

/-- Lobe matrices at a fixed bridge slice `b : Dom none`. -/
def dumbbellSliceMat {K : Type} [Field K] {n : ℕ} [NeZero n] {Dom : DumbbellLeg n n → Type}
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e))
    (isLeft : Bool) (b : Dom none) (i : Fin n) :
    Matrix (Dom (some (lobeSide n isLeft (i + 1)))) (Dom (some (lobeSide n isLeft i))) K :=
  if h : i = 0 then h ▸ dumbbellHubSliceMat T isLeft b else dumbbellNonHubMat T isLeft i h

noncomputable def oppositeLobeScalar {K : Type} [Field K] {n : ℕ} [NeZero n]
    {Dom : DumbbellLeg n n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e))
    (isLeft : Bool) (b : Dom none) : K :=
  (cycleOneTurn (D := fun i => Dom (some (lobeSide n (!isLeft) i))) (dumbbellSliceMat T (!isLeft) b) 0).trace

noncomputable def effectiveLobeMat {K : Type} [Field K] {n : ℕ} [NeZero n]
    {Dom : DumbbellLeg n n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e))
    (isLeft : Bool) (i : Fin n) :
    Matrix (Dom (some (lobeSide n isLeft (i + 1)))) (Dom (some (lobeSide n isLeft i))) K :=
  if h : i = 0 then h ▸ (∑ b : Dom none, oppositeLobeScalar T isLeft b • dumbbellHubSliceMat T isLeft b)
  else dumbbellNonHubMat T isLeft i h

/-- Helper: contracting any zero-avoiding lobe arc equals `cycleChainProd`. -/
private lemma evalSubTNK_lobeArc_avoidZero {K : Type} [Field K] {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {Dom : DumbbellLeg n n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e))
    (isLeft : Bool) (u : Fin n) (len : ℕ) (h1 : 1 ≤ len) (hu : 1 ≤ u.val) (hBound : u.val + len ≤ n)
    (M : ∀ i : Fin n, Matrix (Dom (some (lobeSide n isLeft (i + 1)))) (Dom (some (lobeSide n isLeft i))) K)
    (hM : ∀ i : Fin n, (hi : i ≠ 0) → M i = dumbbellNonHubMat T isLeft i hi)
    (x : LegAssign Dom (boundaryLegs (dumbbellInc n n)
      ((Finset.univ.filter (fun i : Fin n => u.val ≤ i.val ∧ i.val < u.val + len)).image (lobeSide n isLeft)))) :
    let S := (Finset.univ.filter (fun i : Fin n => u.val ≤ i.val ∧ i.val < u.val + len)).image (lobeSide n isLeft)
    have hB := boundaryLegs_lobeArc_avoidZero hn isLeft u len h1 hu hBound
    evalSubTNK (dumbbellInc n n) T S (boundaryLegs (dumbbellInc n n) S) x =
      cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M u len
        (x ⟨some (lobeSide n isLeft (u + (len : Fin n))), hB ▸ by simp⟩)
        (x ⟨some (lobeSide n isLeft u), hB ▸ by simp⟩) := by
  intro S hB
  let xOut := x ⟨some (lobeSide n isLeft (u + (len : Fin n))), hB ▸ by simp⟩
  let xIn := x ⟨some (lobeSide n isLeft u), hB ▸ by simp⟩
  rw [cycleChainProd_eq_sum]
  have hSideInj := lobeSide_injective n isLeft
  let O := boundaryLegs (dumbbellInc n n) S
  have hNe : u ≠ u + (len : Fin n) := fun h => by
    have hv := congrArg Fin.val h; rw [fin_val_add_nat u len (by omega)] at hv
    by_cases hlt : u.val + len < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show u.val + len = n by omega, Nat.mod_self] at hv; omega
  let eSite : Fin len ≃ ↥S :=
    { toFun := fun k => ⟨lobeSide n isLeft (u + (k.val : Fin n)),
        Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega)]; have := k.isLt; omega⟩, rfl⟩⟩
      invFun := fun e => ⟨(Classical.choose (Finset.mem_image.mp e.2)).val - u.val, by
        have := (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_image.mp e.2)).1).2; omega⟩
      left_inv := fun k => Fin.ext <| by
        dsimp only
        let he : lobeSide n isLeft (u + (k.val : Fin n)) ∈ S :=
          Finset.mem_image.mpr ⟨u + (k.val : Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega)]; have := k.isLt; omega⟩, rfl⟩
        have hEq := hSideInj (Classical.choose_spec (Finset.mem_image.mp he)).2
        have hv := congrArg Fin.val hEq
        rw [fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega)] at hv; omega
      right_inv := fun e => Subtype.ext <| by
        dsimp only
        rcases Finset.mem_image.mp e.2 with ⟨i, hi, hei⟩
        have hP := (Finset.mem_filter.mp hi).2
        have hEq := hSideInj ((Classical.choose_spec (Finset.mem_image.mp e.2)).2.trans hei.symm)
        trans lobeSide n isLeft i
        · congr 1; apply Fin.ext
          rw [hEq, fin_val_add_nat_of_lt u (i.val - u.val) (by omega)]; omega
        · exact hei }
  let IntW := S.biUnion (dumbbellInc n n) \ O
  have hIntMem : ∀ l : DumbbellLeg n n, l ∈ IntW ↔
      ∃ t : Fin (len - 1), l = some (lobeSide n isLeft (u + ((t.val + 1 : ℕ) : Fin n))) := by
    intro l; simp only [IntW, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨e, heS, hle⟩, hNotO⟩
      rcases Finset.mem_image.mp heS with ⟨i, hi, rfl⟩
      have hiB := (Finset.mem_filter.mp hi).2
      have hi0 : i ≠ 0 := fun h => by rw [h] at hiB; simp only [Fin.val_zero] at hiB; omega
      have hInc : dumbbellInc n n (lobeSide n isLeft i) = {some (lobeSide n isLeft i), some (lobeSide n isLeft (i + 1))} := by
        cases isLeft <;> simp [lobeSide, dumbbellInc, hi0]
      rcases Finset.mem_insert.mp (hInc ▸ hle) with rfl | h2
      · have hgt : u.val < i.val := by
          by_contra hle'; apply hNotO; rw [show O = {some (lobeSide n isLeft u), some (lobeSide n isLeft (u + (len : Fin n)))} from hB]
          simp [Fin.ext (by omega : i.val = u.val)]
        refine ⟨⟨i.val - u.val - 1, by omega⟩, ?_⟩
        congr 2; apply Fin.ext; rw [fin_val_add_nat_of_lt u (i.val - u.val - 1 + 1) (by omega)]; omega
      · rw [Finset.mem_singleton.mp h2] at hNotO ⊢
        have hlt : i.val + 1 < u.val + len := by
          by_contra hge; apply hNotO; rw [show O = {some (lobeSide n isLeft u), some (lobeSide n isLeft (u + (len : Fin n)))} from hB]
          simp only [Finset.mem_insert, Finset.mem_singleton]; right; congr 2; apply Fin.ext
          rw [Fin.val_add, fin_val_one_of_lt (by omega), fin_val_add_nat u len (by omega)]; congr 1; omega
        refine ⟨⟨i.val - u.val, by omega⟩, ?_⟩
        congr 2; apply Fin.ext
        rw [Fin.val_add, fin_val_one_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            fin_val_add_nat_of_lt u (i.val - u.val + 1) (by omega)]; omega
    · rintro ⟨t, rfl⟩
      have htLt : u.val + t.val < n := by have := t.isLt; omega
      have hi0 : (⟨u.val + t.val, htLt⟩ : Fin n) ≠ 0 := fun h => by have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
      refine ⟨⟨lobeSide n isLeft ⟨u.val + t.val, htLt⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := t.isLt; simp; omega⟩, rfl⟩,
        by have hInc : dumbbellInc n n (lobeSide n isLeft ⟨u.val + t.val, htLt⟩) =
              {some (lobeSide n isLeft ⟨u.val + t.val, htLt⟩), some (lobeSide n isLeft (⟨u.val + t.val, htLt⟩ + 1))} := by
            cases isLeft <;> simp [lobeSide, dumbbellInc, hi0]
           rw [hInc, Finset.mem_insert, Finset.mem_singleton]; right; congr 2; apply Fin.ext
           rw [fin_val_add_nat_of_lt u (t.val + 1) (by have := t.isLt; omega),
               Fin.val_add, fin_val_one_of_lt (by omega),
               Nat.mod_eq_of_lt (by have := t.isLt; dsimp only; omega)]
           dsimp only; omega⟩, ?_⟩
      rw [show O = {some (lobeSide n isLeft u), some (lobeSide n isLeft (u + (len : Fin n)))} from hB]
      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, hSideInj.eq_iff, not_or]
      constructor
      · intro h; have hv := congrArg Fin.val h
        rw [fin_val_add_nat_of_lt u (t.val + 1) (by have := t.isLt; omega)] at hv; omega
      · intro h; have hv := congrArg Fin.val h
        rw [fin_val_add_nat_of_lt u (t.val + 1) (by have := t.isLt; omega), fin_val_add_nat u len (by omega)] at hv
        by_cases hlt : u.val + len < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; have := t.isLt; omega
        · rw [show u.val + len = n by omega, Nat.mod_self] at hv; omega
  let eW : { f : ∀ t : Fin (len + 1), Dom (some (lobeSide n isLeft (u + (t.val : Fin n)))) //
      f 0 = cast (by simp) xIn ∧ f (Fin.last len) = xOut } ≃ LegAssign Dom IntW :=
    { toFun := fun f leg =>
        cast (congrArg Dom ((hIntMem leg.1).mp leg.2).choose_spec.symm)
          (f.1 ⟨((hIntMem leg.1).mp leg.2).choose.val + 1, by have := ((hIntMem leg.1).mp leg.2).choose.isLt; omega⟩)
      invFun := fun w =>
        ⟨fun t =>
          if h0 : t.val = 0 then cast (by simp [h0]) xIn
          else if hl : t.val = len then cast (by rw [hl]) xOut
          else w ⟨some (lobeSide n isLeft (u + (t.val : Fin n))),
            (hIntMem _).mpr ⟨⟨t.val - 1, by have := t.isLt; omega⟩,
              congrArg (fun k : ℕ => some (lobeSide n isLeft (u + (k : Fin n)))) (by dsimp only; omega)⟩⟩,
         by simp only [Fin.val_zero, ↓reduceDIte],
         by simp only [Fin.val_last, show len ≠ 0 by omega, ↓reduceDIte, cast_eq]⟩
      left_inv := fun f => Subtype.ext <| funext fun t => by
        by_cases h0 : t.val = 0
        · simp only [h0, ↓reduceDIte]; have ht0 : t = 0 := Fin.ext h0; subst ht0; exact f.2.1.symm
        · by_cases hl : t.val = len
          · simp only [h0, ↓reduceDIte]; simp only [hl, ↓reduceDIte]
            have htl : t = Fin.last len := Fin.ext hl; subst htl
            exact (cast_eq _ _).trans f.2.2.symm
          · simp only [h0, hl, ↓reduceDIte]
            have hEx := (hIntMem (some (lobeSide n isLeft (u + (t.val : Fin n))))).mp
              ((hIntMem (some (lobeSide n isLeft (u + (t.val : Fin n))))).mpr ⟨⟨t.val - 1, by have := t.isLt; omega⟩,
                congrArg (fun k : ℕ => some (lobeSide n isLeft (u + (k : Fin n)))) (by dsimp only; omega)⟩)
            have hSpec := hEx.choose_spec
            have hIdxEq : hEx.choose.val + 1 = t.val := by
              have hv := congrArg Fin.val (hSideInj (Option.some.inj hSpec))
              have htLt : hEx.choose.val + 1 < len := by have := hEx.choose.isLt; omega
              rw [fin_val_add_nat_of_lt u t.val (by have := t.isLt; omega),
                  fin_val_add_nat_of_lt u (hEx.choose.val + 1) (by omega)] at hv; omega
            have hAux : ∀ (t₁ t₂ : Fin (len + 1)) (ht : t₁ = t₂)
                (hC : Dom (some (lobeSide n isLeft (u + (t₁.val : Fin n)))) = Dom (some (lobeSide n isLeft (u + (t₂.val : Fin n))))),
                cast hC (f.1 t₁) = f.1 t₂ := by rintro _ _ rfl _; rfl
            exact hAux _ t (Fin.ext hIdxEq) _
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        have hSpec := ((hIntMem lv).mp hlv).choose_spec
        have htL : ((hIntMem lv).mp hlv).choose.val + 1 ≠ len := by have := ((hIntMem lv).mp hlv).choose.isLt; omega
        simp only [Nat.succ_ne_zero, htL, ↓reduceDIte]
        have hAux : ∀ (l₁ l₂ : DumbbellLeg n n) (hl : l₁ = l₂) (h1 : l₁ ∈ IntW) (h2 : l₂ ∈ IntW),
            cast (congrArg Dom hl) (w ⟨l₁, h1⟩) = w ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
        exact hAux _ lv hSpec.symm _ hlv }
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IntW, _) = _
  rw [← Equiv.sum_comp eW]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Equiv.prod_comp eSite]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hkNe0 : u + (k.val : Fin n) ≠ 0 := fun h => by
    have hv := congrArg Fin.val h
    rw [fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega)] at hv; simp only [Fin.val_zero] at hv; omega
  rw [hM (u + (k.val : Fin n)) hkNe0]
  dsimp only [eSite, Equiv.coe_fn_mk, dumbbellNonHubMat]
  congr 1; funext ⟨lv, hlv⟩
  have hInc : dumbbellInc n n (lobeSide n isLeft (u + (k.val : Fin n))) =
      {some (lobeSide n isLeft (u + (k.val : Fin n))), some (lobeSide n isLeft (u + (k.val : Fin n) + 1))} := by
    cases isLeft <;> simp [lobeSide, dumbbellInc, hkNe0]
  have hMem2 := hInc ▸ hlv; simp only [Finset.mem_insert, Finset.mem_singleton] at hMem2
  by_cases hOut : lv = some (lobeSide n isLeft (u + (k.val : Fin n) + 1))
  · simp only [hOut, ↓reduceDIte]
    by_cases hInO : lv ∈ O
    · have hInO' : some (lobeSide n isLeft (u + (k.val : Fin n) + 1)) ∈ boundaryLegs (dumbbellInc n n) S := hOut ▸ hInO
      simp only [hInO', ↓reduceDIte]
      have hIsOut : lv = some (lobeSide n isLeft (u + (len : Fin n))) := by
        have hO' : lv ∈ ({some (lobeSide n isLeft u), some (lobeSide n isLeft (u + (len : Fin n)))} : Finset _) := by
          rwa [← hB]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hO'
        refine hO'.resolve_left fun hEqU => ?_
        have hv := congrArg Fin.val (hSideInj (Option.some.inj (hOut.symm.trans hEqU)))
        rw [Fin.val_add, fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega), fin_val_one_of_lt (by omega)] at hv
        by_cases hlt : u.val + k.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show u.val + k.val + 1 = n by have := k.isLt; omega, Nat.mod_self] at hv; omega
      have hkLast : k.succ = Fin.last len := Fin.ext <| by
        have hv := congrArg Fin.val (hSideInj (Option.some.inj (hOut.symm.trans hIsOut)))
        rw [Fin.val_add, fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega), fin_val_one_of_lt (by omega),
            fin_val_add_nat u len (by omega)] at hv
        by_cases hlt : u.val + len < n
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv; simp only [Fin.val_succ, Fin.val_last]; omega
        · rw [show u.val + len = n by omega, Nat.mod_self] at hv
          by_cases hklt : u.val + k.val + 1 < n
          · rw [Nat.mod_eq_of_lt hklt] at hv; omega
          · have : u.val + k.val + 1 = n := by have := k.isLt; omega
            simp only [Fin.val_succ, Fin.val_last]; omega
      have hF : ∀ (t₁ t₂ : Fin (len + 1)) (ht : t₁ = t₂) (l₁ l₂ : DumbbellLeg n n)
          (hl1 : some (lobeSide n isLeft (u + (t₁.val : Fin n))) = l₁)
          (hl2 : some (lobeSide n isLeft (u + (t₂.val : Fin n))) = l₂) (h12 : l₁ = l₂),
          cast (congrArg Dom h12) (cast (congrArg Dom hl1) (f.1 t₁)) = cast (congrArg Dom hl2) (f.1 t₂) := by
        rintro _ _ rfl _ _ rfl rfl _; rfl
      have hxEq : x ⟨lv, hInO⟩ = cast (congrArg Dom hIsOut.symm) xOut := by subst hIsOut; rfl
      rw [hxEq, ← f.2.2]
      exact (hF k.succ (Fin.last len) hkLast _ _ (by congr 2; simp only [Fin.val_succ]; push_cast; ring) hIsOut.symm hOut.symm).symm
    · have hNotO' : some (lobeSide n isLeft (u + (k.val : Fin n) + 1)) ∉ boundaryLegs (dumbbellInc n n) S := hOut ▸ hInO
      simp only [hNotO', ↓reduceDIte, eW, Equiv.coe_fn_mk]
      have hInt : lv ∈ IntW := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, (eSite k).2, hlv⟩, hInO⟩
      have hSpec := ((hIntMem lv).mp hInt).choose_spec
      have hIdx : ((hIntMem lv).mp hInt).choose.val + 1 = k.val + 1 := by
        have hv := congrArg Fin.val (hSideInj (Option.some.inj (hOut.symm.trans hSpec)))
        have hlt1 : u.val + k.val + 1 < n := by
          by_contra hge
          apply hNotO'; rw [hB]
          simp only [Finset.mem_insert, Finset.mem_singleton]; right; congr 2; apply Fin.ext
          rw [Fin.val_add, fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega), fin_val_one_of_lt (by omega),
              fin_val_add_nat u len (by omega), show u.val + k.val + 1 = n by have := k.isLt; omega,
              show u.val + len = n by have := k.isLt; omega]
        have hlt2 : ((hIntMem lv).mp hInt).choose.val + 1 < len := by have := ((hIntMem lv).mp hInt).choose.isLt; omega
        rw [Fin.val_add, fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega), fin_val_one_of_lt (by omega),
            Nat.mod_eq_of_lt hlt1, fin_val_add_nat_of_lt u (((hIntMem lv).mp hInt).choose.val + 1) (by omega)] at hv; omega
      have hF : ∀ (t₁ t₂ : Fin (len + 1)) (ht : t₁ = t₂) (h1 : some (lobeSide n isLeft (u + (t₁.val : Fin n))) = lv)
          (h2 : some (lobeSide n isLeft (u + (t₂.val : Fin n))) = lv),
          cast (congrArg Dom h1) (f.1 t₁) = cast (congrArg Dom h2) (f.1 t₂) := by rintro _ _ rfl _ _; rfl
      rw [cast_cast]
      exact hF ⟨((hIntMem lv).mp hInt).choose.val + 1, by have := ((hIntMem lv).mp hInt).choose.isLt; omega⟩ k.succ
        (Fin.ext hIdx) hSpec.symm (by rw [hOut]; congr 2; simp only [Fin.val_succ]; push_cast; ring)
  · have hIn : lv = some (lobeSide n isLeft (u + (k.val : Fin n))) := hMem2.resolve_right hOut
    simp only [hOut, ↓reduceDIte]
    by_cases hInO : lv ∈ O
    · dsimp only [O] at hInO
      simp only [hInO, ↓reduceDIte]
      have hIsU : lv = some (lobeSide n isLeft u) := by
        have hO' : lv ∈ ({some (lobeSide n isLeft u), some (lobeSide n isLeft (u + (len : Fin n)))} : Finset _) := by
          rwa [← hB]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hO'
        refine hO'.resolve_right fun hEqOut => ?_
        have hv := congrArg Fin.val (hSideInj (Option.some.inj (hIn.symm.trans hEqOut)))
        rw [fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega), fin_val_add_nat u len (by omega)] at hv
        by_cases hlt : u.val + len < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; have := k.isLt; omega
        · rw [show u.val + len = n by omega, Nat.mod_self] at hv; omega
      have hk0 : k.castSucc = 0 := Fin.ext <| by
        have hv := congrArg Fin.val (hSideInj (Option.some.inj (hIn.symm.trans hIsU)))
        rw [fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega)] at hv; simp; omega
      have hF : ∀ (t₁ t₂ : Fin (len + 1)) (ht : t₁ = t₂) (h1 : some (lobeSide n isLeft (u + (t₁.val : Fin n))) = lv)
          (h2 : some (lobeSide n isLeft (u + (t₂.val : Fin n))) = lv),
          cast (congrArg Dom h1) (f.1 t₁) = cast (congrArg Dom h2) (f.1 t₂) := by rintro _ _ rfl _ _; rfl
      have hxEq : x ⟨lv, hInO⟩ = cast (congrArg Dom (by simpa using hIsU.symm)) (f.1 0) := by
        rw [f.2.1]; subst hIsU; dsimp only [xIn]; rw [cast_cast, cast_eq]
      rw [hxEq]; exact hF 0 k.castSucc hk0.symm (by simpa using hIsU.symm) (by simpa using hIn.symm)
    · dsimp only [O] at hInO ⊢
      simp only [hInO, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      have hInt : lv ∈ IntW := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, (eSite k).2, hlv⟩, hInO⟩
      have hSpec := ((hIntMem lv).mp hInt).choose_spec
      have hIdx : ((hIntMem lv).mp hInt).choose.val + 1 = k.val := by
        have hv := congrArg Fin.val (hSideInj (Option.some.inj (hIn.symm.trans hSpec)))
        have hlt2 : ((hIntMem lv).mp hInt).choose.val + 1 < len := by have := ((hIntMem lv).mp hInt).choose.isLt; omega
        rw [fin_val_add_nat_of_lt u k.val (by have := k.isLt; omega),
            fin_val_add_nat_of_lt u (((hIntMem lv).mp hInt).choose.val + 1) (by omega)] at hv; omega
      have hF : ∀ (t₁ t₂ : Fin (len + 1)) (ht : t₁ = t₂) (h1 : some (lobeSide n isLeft (u + (t₁.val : Fin n))) = lv)
          (h2 : some (lobeSide n isLeft (u + (t₂.val : Fin n))) = lv),
          cast (congrArg Dom h1) (f.1 t₁) = cast (congrArg Dom h2) (f.1 t₂) := by rintro _ _ rfl _ _; rfl
      exact hF ⟨((hIntMem lv).mp hInt).choose.val + 1, by have := ((hIntMem lv).mp hInt).choose.isLt; omega⟩ k.castSucc
        (Fin.ext (by simpa using hIdx)) hSpec.symm (by simpa using hIn.symm)

/-- Helper: contracting the crossing scope `groupCrossScope p j t isLeft` factors across the bridge
index `b : Dom none` into `cycleChainProd (slice isLeft b) (g+1) (n-1) * cycleChainProd (slice (!isLeft) b) 0 2`! -/
private lemma evalSubTNK_groupCrossScope_factor {K : Type} [Field K] {m : ℕ} (p : Fin m → ℕ)
    {Dom : DumbbellLeg (lobeLen p) (lobeLen p) → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite (lobeLen p) (lobeLen p),
      HNTensorK K Dom (dumbbellInc (lobeLen p) (lobeLen p) e))
    (j : Fin m) (t : Fin (p j)) (isLeft : Bool)
    (x : LegAssign Dom (boundaryLegs (dumbbellInc (lobeLen p) (lobeLen p)) (groupCrossScope p j t isLeft))) :
    let n := lobeLen p
    let g := groupOmitSite p j t
    let c2 : Fin n := ⟨2, by have := three_le_lobeLen p; omega⟩
    have hB := (coupledDumbbellPrem_crossing_four_open p j t isLeft).2
    have hEnd : (g + 1) + ((n - 1 : ℕ) : Fin n) = g := by
      have hn1 : ((n - 1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by have := three_le_lobeLen p; omega)]; simp
      have hn1' : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by simpa using hn1
      linear_combination hn1'
    have h02 : (0 : Fin n) + ((2 : ℕ) : Fin n) = c2 := Fin.ext <| by
      rw [zero_add, Fin.val_natCast, Nat.mod_eq_of_lt (by have := three_le_lobeLen p; omega)]
    evalSubTNK (dumbbellInc n n) T (groupCrossScope p j t isLeft)
        (boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft)) x =
      ∑ b : Dom none,
        (cast (by rw [hEnd]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i)))
            (dumbbellSliceMat T isLeft b) (g + 1) (n - 1)) :
          Matrix (Dom (some (lobeSide n isLeft g))) (Dom (some (lobeSide n isLeft (g + 1)))) K)
          (x ⟨some (lobeSide n isLeft g), by rw [hB]; dsimp only [n, g, c2]; simp⟩)
          (x ⟨some (lobeSide n isLeft (g + 1)), by rw [hB]; dsimp only [n, g, c2]; simp⟩) *
        (cast (by rw [h02]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i)))
            (dumbbellSliceMat T (!isLeft) b) 0 2) :
          Matrix (Dom (some (lobeSide n (!isLeft) c2))) (Dom (some (lobeSide n (!isLeft) 0))) K)
          (x ⟨some (lobeSide n (!isLeft) c2), by rw [hB]; dsimp only [n, g, c2]; simp⟩)
          (x ⟨some (lobeSide n (!isLeft) 0), by rw [hB]; dsimp only [n, g, c2]; simp⟩) := by
  intro n g c2 hB hEnd h02
  have hn3 : 3 ≤ n := three_le_lobeLen p
  have hg3 : 3 ≤ g.val := by dsimp [g, groupOmitSite]; have := groupStart_ge_three p j; omega
  let c1 : Fin n := ⟨1, by omega⟩
  have h01 : (0 : Fin n) + 1 = c1 := Fin.ext (by rw [zero_add, fin_val_one_of_lt (by omega)])
  have h12 : c1 + 1 = c2 := Fin.ext (by rw [Fin.val_add, fin_val_one_of_lt (by omega)]; change (1 + 1) % n = 2; exact Nat.mod_eq_of_lt (by omega))
  have h1Ne0 : c1 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [c1] at this
  have h2Ne0 : c2 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [c2] at this
  have h2Ne1 : c2 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
  have hSideInj := lobeSide_injective n isLeft
  have hOppInj := lobeSide_injective n (!isLeft)
  have hDisjSO : ∀ a b : Fin n, lobeSide n isLeft a ≠ lobeSide n (!isLeft) b := fun a b h => by cases isLeft <;> cases h
  -- Rewrite the RHS directly as a sum over `(b, pathA, midB)` via `cycleChainProd_eq_sum`!
  let xOut : Dom (some (lobeSide n isLeft g)) := x ⟨some (lobeSide n isLeft g), by rw [hB]; dsimp only [n, g, c2]; simp⟩
  let xIn : Dom (some (lobeSide n isLeft (g + 1))) := x ⟨some (lobeSide n isLeft (g + 1)), by rw [hB]; dsimp only [n, g, c2]; simp⟩
  let y2 : Dom (some (lobeSide n (!isLeft) c2)) := x ⟨some (lobeSide n (!isLeft) c2), by rw [hB]; dsimp only [n, g, c2]; simp⟩
  let y0 : Dom (some (lobeSide n (!isLeft) 0)) := x ⟨some (lobeSide n (!isLeft) 0), by rw [hB]; dsimp only [n, g, c2]; simp⟩
  let SA : Finset (DumbbellSite n n) := ((Finset.univ : Finset (Fin n)).erase g).image (lobeSide n isLeft)
  let SB : Finset (DumbbellSite n n) := {lobeSide n (!isLeft) 0, lobeSide n (!isLeft) c1}
  have hDisjS : Disjoint SA SB := Finset.disjoint_left.mpr fun e hA hB' => by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    simp only [SB, Finset.mem_insert, Finset.mem_singleton] at hB'
    rcases hB' with h | h <;> exact hDisjSO _ _ h
  let O := boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft)
  have hOB : O = {some (lobeSide n isLeft g), some (lobeSide n isLeft (g + 1)),
      some (lobeSide n (!isLeft) 0), some (lobeSide n (!isLeft) c2)} := hB
  let IntAll := (groupCrossScope p j t isLeft).biUnion (dumbbellInc n n) \ O
  have hNoneO : (none : DumbbellLeg n n) ∉ O := (coupledDumbbellPrem_crossing_four_open p j t isLeft).1
  have hStepNeG : ∀ k : Fin (n - 1), (g + 1) + (k.val : Fin n) ≠ g := fun k h => by
    have h1 : ((k.val + 1 : ℕ) : Fin n) = 0 := by rw [show ((k.val + 1 : ℕ) : Fin n) = 1 + (k.val : Fin n) by push_cast; ring]; linear_combination h
    have hv := congrArg Fin.val h1; rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv; omega
  have hIntAllMem : ∀ l : DumbbellLeg n n, l ∈ IntAll ↔
      l = none ∨ l = some (lobeSide n (!isLeft) c1) ∨
      ∃ k : Fin (n - 2), l = some (lobeSide n isLeft ((g + 1) + ((k.val + 1 : ℕ) : Fin n))) := by
    intro l; simp only [IntAll, groupCrossScope, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨⟨e, heA | heB, hle⟩, hNotO⟩
      · cases l with
        | none => exact Or.inl rfl
        | some a =>
          rcases Finset.mem_image.mp heA with ⟨i, _, rfl⟩
          have hIs : ∃ k, a = lobeSide n isLeft k := by
            by_cases h0 : i = 0
            · subst h0; cases isLeft <;> (simp [lobeSide, dumbbellInc] at hle; rcases hle with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩)
            · cases isLeft <;> (simp [lobeSide, dumbbellInc, h0] at hle; rcases hle with rfl | rfl; exact ⟨i, rfl⟩; exact ⟨i + 1, rfl⟩)
          rcases hIs with ⟨k, rfl⟩
          have hkNeG : k ≠ g := fun h => hNotO (by rw [hOB, h]; simp)
          have hkNeG1 : k ≠ g + 1 := fun h => hNotO (by rw [hOB, h]; simp)
          have hPos : 0 < (k - (g + 1)).val := Nat.pos_of_ne_zero fun h0 => hkNeG1 (sub_eq_zero.mp (Fin.ext (by simpa using h0)))
          have hNotL : (k - (g + 1)).val ≠ n - 1 := fun h => hkNeG <| by
            have h1 : k - (g + 1) = ((n - 1 : ℕ) : Fin n) := Fin.ext (by rw [h, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
            linear_combination h1 + hEnd
          right; right; refine ⟨⟨(k - (g + 1)).val - 1, by have := (k - (g + 1)).isLt; omega⟩, ?_⟩
          congr 2; rw [show (((k - (g + 1)).val - 1 + 1 : ℕ) : Fin n) = k - (g + 1) by rw [Nat.sub_add_cancel hPos]; exact Fin.cast_val_eq_self _]; ring
      · cases l with
        | none => exact Or.inl rfl
        | some a =>
          simp only [Finset.mem_insert, Finset.mem_singleton] at heB
          rcases heB with rfl | rfl
          · cases isLeft <;> (simp [lobeSide, dumbbellInc, h01] at hle; rcases hle with rfl | rfl)
            · exact absurd (by rw [hOB]; simp [lobeSide]) hNotO
            · exact Or.inr (Or.inl (by simp [lobeSide, c1]))
            · exact absurd (by rw [hOB]; simp [lobeSide]) hNotO
            · exact Or.inr (Or.inl (by simp [lobeSide, c1]))
          · have h1Ne0' : (⟨1, by omega⟩ : Fin (lobeLen p)) ≠ 0 := h1Ne0
            have h12' : (⟨1, by omega⟩ : Fin (lobeLen p)) + 1 = c2 := h12
            cases isLeft <;> (simp [lobeSide, dumbbellInc, h1Ne0', h12'] at hle; rcases hle with rfl | rfl)
            · exact Or.inr (Or.inl (by simp [lobeSide, c1]))
            · exact absurd (by rw [hOB]; simp [lobeSide, c2]) hNotO
            · exact Or.inr (Or.inl (by simp [lobeSide, c1]))
            · exact absurd (by rw [hOB]; simp [lobeSide, c2]) hNotO
    · rintro (rfl | rfl | ⟨k, rfl⟩)
      · exact ⟨⟨lobeSide n (!isLeft) 0, Or.inr (by dsimp only [n]; simp), by cases isLeft <;> simp [lobeSide, dumbbellInc]⟩, hNoneO⟩
      · refine ⟨⟨lobeSide n (!isLeft) c1, Or.inr (by dsimp only [n, c1]; simp), by cases isLeft <;> simp [lobeSide, dumbbellInc, h1Ne0]⟩, ?_⟩
        rw [hOB]; simp [fun a b => (hDisjSO b a).symm, hOppInj.eq_iff, h1Ne0, h2Ne1.symm]
      · have hNeG : (g + 1) + ((k.val + 1 : ℕ) : Fin n) ≠ g := hStepNeG ⟨k.val + 1, by have := k.isLt; omega⟩
        have hNeG1 : (g + 1) + ((k.val + 1 : ℕ) : Fin n) ≠ g + 1 := fun h => by
          have hv := congrArg Fin.val (show ((k.val + 1 : ℕ) : Fin n) = 0 by linear_combination h)
          rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv; omega
        refine ⟨⟨lobeSide n isLeft ((g + 1) + ((k.val + 1 : ℕ) : Fin n)),
          Or.inl (Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨hNeG, Finset.mem_univ _⟩, rfl⟩),
          by cases isLeft <;> simp [lobeSide, dumbbellInc]⟩, ?_⟩
        rw [hOB]; simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, hDisjSO, hSideInj.eq_iff, or_false, not_or]
        exact ⟨hNeG, hNeG1⟩
  -- Biject `LegAssign Dom IntAll` with `Dom none × Path(n-1) × Dom (some (opp c1))`!
  have hFinN : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  let PathT := { f : ∀ s : Fin (n - 1 + 1), Dom (some (lobeSide n isLeft ((g + 1) + (s.val : Fin n)))) //
    f 0 = cast (by simp) xIn ∧ f (Fin.last (n - 1)) = cast (by simp only [Fin.val_last, hEnd]) xOut }
  let eW : (Dom none × PathT × Dom (some (lobeSide n (!isLeft) c1))) ≃ LegAssign Dom IntAll :=
    { toFun := fun ⟨b, f, mB⟩ leg =>
        if h0 : leg.1 = none then cast (by rw [h0]) b
        else if h1 : leg.1 = some (lobeSide n (!isLeft) c1) then cast (by rw [h1]) mB
        else
          have hEx : ∃ k : Fin (n - 2), leg.1 = some (lobeSide n isLeft ((g + 1) + ((k.val + 1 : ℕ) : Fin n))) :=
            (((hIntAllMem leg.1).mp leg.2).resolve_left h0).resolve_left h1
          cast (congrArg Dom hEx.choose_spec.symm) (f.1 ⟨hEx.choose.val + 1, by have := hEx.choose.isLt; omega⟩)
      invFun := fun w =>
        (w ⟨none, (hIntAllMem none).mpr (Or.inl rfl)⟩,
         ⟨fun s =>
           if h0 : s.val = 0 then cast (by simp [h0]) xIn
           else if hl : s.val = n - 1 then cast (by rw [hl, hEnd]) xOut
           else w ⟨some (lobeSide n isLeft ((g + 1) + (s.val : Fin n))),
             (hIntAllMem _).mpr (Or.inr (Or.inr ⟨⟨s.val - 1, by have := s.isLt; omega⟩,
               congrArg (fun k : ℕ => some (lobeSide n isLeft ((g + 1) + (k : Fin n)))) (by dsimp only; omega)⟩))⟩,
          by simp only [Fin.val_zero, ↓reduceDIte],
          by simp only [Fin.val_last, show n - 1 ≠ 0 by omega, ↓reduceDIte]⟩,
         w ⟨some (lobeSide n (!isLeft) c1), (hIntAllMem _).mpr (Or.inr (Or.inl rfl))⟩)
      left_inv := fun ⟨b, f, mB⟩ => Prod.ext (by simp) (Prod.ext (Subtype.ext <| funext fun s => by
        by_cases h0 : s.val = 0
        · simp only [h0, ↓reduceDIte]; have hs0 : s = 0 := Fin.ext h0; subst hs0; exact f.2.1.symm
        · by_cases hl : s.val = n - 1
          · simp only [h0, ↓reduceDIte]; simp only [hl, ↓reduceDIte]
            have hsl : s = Fin.last (n - 1) := Fin.ext (by simp [hl]); subst hsl
            exact f.2.2.symm
          · simp only [h0, hl, ↓reduceDIte, reduceCtorEq, Option.some.injEq, hDisjSO]
            have hEx : ∃ k : Fin (n - 2), some (lobeSide n isLeft ((g + 1) + (s.val : Fin n))) =
                some (lobeSide n isLeft ((g + 1) + ((k.val + 1 : ℕ) : Fin n))) :=
              ⟨⟨s.val - 1, by have := s.isLt; omega⟩,
                congrArg (fun k : ℕ => some (lobeSide n isLeft ((g + 1) + (k : Fin n)))) (by dsimp only; omega)⟩
            have hIdx : hEx.choose.val + 1 = s.val := by
              have h1 := hSideInj (Option.some.inj hEx.choose_spec)
              have hv := congrArg Fin.val (show (s.val : Fin n) = ((hEx.choose.val + 1 : ℕ) : Fin n) by linear_combination h1)
              rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by have := s.isLt; omega),
                  Nat.mod_eq_of_lt (by have := hEx.choose.isLt; omega)] at hv; exact hv.symm
            have hAux : ∀ (s₁ s₂ : Fin (n - 1 + 1)) (hs : s₁ = s₂)
                (hC : Dom (some (lobeSide n isLeft ((g + 1) + (s₁.val : Fin n)))) =
                      Dom (some (lobeSide n isLeft ((g + 1) + (s₂.val : Fin n))))),
                cast hC (f.1 s₁) = f.1 s₂ := by rintro _ _ rfl _; rfl
            exact hAux _ s (Fin.ext hIdx) _) (by simp))
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        rcases (hIntAllMem lv).mp hlv with rfl | rfl | ⟨k, rfl⟩
        · simp
        · simp
        · dsimp only
          have hN0 : some (lobeSide n isLeft ((g + 1) + ((k.val + 1 : ℕ) : Fin n))) ≠ (none : DumbbellLeg n n) := Option.some_ne_none _
          have hN1 : some (lobeSide n isLeft ((g + 1) + ((k.val + 1 : ℕ) : Fin n))) ≠ some (lobeSide n (!isLeft) c1) :=
            fun h => hDisjSO _ _ (Option.some.inj h)
          simp only [hN0, hN1, ↓reduceDIte]
          have hEx := (((hIntAllMem _).mp hlv).resolve_left hN0).resolve_left hN1
          have hSpec := hEx.choose_spec
          have htL : hEx.choose.val + 1 ≠ n - 1 := by have := hEx.choose.isLt; omega
          have hZero : (⟨hEx.choose.val + 1, by have := hEx.choose.isLt; omega⟩ : Fin (n - 1 + 1)).val ≠ 0 := Nat.succ_ne_zero _
          have hLast : (⟨hEx.choose.val + 1, by have := hEx.choose.isLt; omega⟩ : Fin (n - 1 + 1)).val ≠ n - 1 := htL
          simp only [hZero, hLast, ↓reduceDIte]
          have hAux : ∀ (l₁ l₂ : DumbbellLeg n n) (hl : l₁ = l₂) (h1 : l₁ ∈ IntAll) (h2 : l₂ ∈ IntAll),
              cast (congrArg Dom hl) (w ⟨l₁, h1⟩) = w ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
          exact hAux _ _ hSpec.symm _ hlv }
  let eSiteA : Fin (n - 1) ≃ ↥SA :=
    { toFun := fun k => ⟨lobeSide n isLeft ((g + 1) + (k.val : Fin n)),
        Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨hStepNeG k, Finset.mem_univ _⟩, rfl⟩⟩
      invFun := fun e => ⟨((Classical.choose (Finset.mem_image.mp e.2)) - (g + 1)).val, by
        have hNe := (Finset.mem_erase.mp (Classical.choose_spec (Finset.mem_image.mp e.2)).1).1
        have hLt := ((Classical.choose (Finset.mem_image.mp e.2)) - (g + 1)).isLt
        have hNotL : ((Classical.choose (Finset.mem_image.mp e.2)) - (g + 1)).val ≠ n - 1 := fun h => hNe <| by
          have h1 : Classical.choose (Finset.mem_image.mp e.2) - (g + 1) = ((n - 1 : ℕ) : Fin n) :=
            Fin.ext (by rw [h, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
          linear_combination h1 + hEnd
        omega⟩
      left_inv := fun k => Fin.ext <| by
        have hEq := hSideInj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr
          ⟨(g + 1) + (k.val : Fin n), Finset.mem_erase.mpr ⟨hStepNeG k, Finset.mem_univ _⟩, rfl⟩))).2
        dsimp only; rw [hEq, add_sub_cancel_left]; exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
      right_inv := fun e => Subtype.ext <| by
        rcases Finset.mem_image.mp e.2 with ⟨i, _, hei⟩
        have hEq := hSideInj ((Classical.choose_spec (Finset.mem_image.mp e.2)).2.trans hei.symm)
        rw [← hei]; dsimp only; rw [hEq]; simp }
  have hMem0 : lobeSide n (!isLeft) 0 ∈ groupCrossScope p j t isLeft :=
    Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hMem1 : lobeSide n (!isLeft) c1 ∈ groupCrossScope p j t isLeft :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let eSite : (Fin (n - 1) ⊕ Fin 2) ≃ ↥(groupCrossScope p j t isLeft) :=
    { toFun := fun s => match s with
        | Sum.inl k => ⟨(eSiteA k).1, Finset.mem_union_left _ (eSiteA k).2⟩
        | Sum.inr k => if k = 0 then ⟨lobeSide n (!isLeft) 0, hMem0⟩
                       else ⟨lobeSide n (!isLeft) c1, hMem1⟩
      invFun := fun e =>
        if hA : e.1 ∈ SA then Sum.inl (eSiteA.symm ⟨e.1, hA⟩)
        else if e.1 = lobeSide n (!isLeft) 0 then Sum.inr 0 else Sum.inr 1
      left_inv := fun s => by
        cases s with
        | inl k => simp [(eSiteA k).2]
        | inr k => fin_cases k <;> simp [Finset.disjoint_right.mp hDisjS, SB, hOppInj.eq_iff, h1Ne0]
      right_inv := fun ⟨e, he⟩ => by
        by_cases hA : e ∈ SA
        · simp [hA]
        · have heB : e ∈ SB := (Finset.mem_union.mp he).resolve_left hA
          simp only [SB, Finset.mem_insert, Finset.mem_singleton] at heB
          rcases heB with rfl | rfl <;> simp [hA, hOppInj.eq_iff, h1Ne0] }
  -- Expand both sides and match term by term!
  have hPairMul : ∀ b : Dom none,
      (cast (by rw [h02]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i)))
          (dumbbellSliceMat T (!isLeft) b) 0 2) :
        Matrix (Dom (some (lobeSide n (!isLeft) c2))) (Dom (some (lobeSide n (!isLeft) 0))) K) y2 y0 =
        ∑ mB : Dom (some (lobeSide n (!isLeft) c1)),
          dumbbellSliceMat T (!isLeft) b c1 (cast (by rw [h12.symm]) y2) mB *
          dumbbellSliceMat T (!isLeft) b 0 (cast (by rw [h01.symm]) mB) y0 := fun b => by
    let Mo := dumbbellSliceMat T (!isLeft) b
    have hCastE : ∀ (v₁ v₂ : Fin n) (hv : v₁ = v₂)
        (A : Matrix (Dom (some (lobeSide n (!isLeft) v₁))) (Dom (some (lobeSide n (!isLeft) 0))) K)
        (z : Dom (some (lobeSide n (!isLeft) v₂))),
        (cast (by rw [hv]) A : Matrix (Dom (some (lobeSide n (!isLeft) v₂))) _ K) z y0 = A (cast (by rw [hv.symm]) z) y0 := by
      rintro _ _ rfl _ _; rfl
    rw [hCastE _ _ h02 _ y2, cycleChainProd_eq_sum]
    let eMid : Dom (some (lobeSide n (!isLeft) c1)) ≃
        { f : ∀ s : Fin 3, Dom (some (lobeSide n (!isLeft) ((0 : Fin n) + (s.val : Fin n)))) //
            f 0 = cast (by simp) y0 ∧ f (Fin.last 2) = cast (by simp only [Fin.val_last]; rw [h02.symm]) y2 } :=
      { toFun := fun mB =>
          ⟨fun s => match s with
            | 0 => cast (by simp) y0 | 1 => cast (by rw [show ((1 : Fin 3).val : Fin n) = 1 from by simp, h01]) mB
            | 2 => cast (by rw [show ((2 : Fin 3).val : Fin n) = ((2 : ℕ) : Fin n) from rfl, h02.symm]) y2, rfl, rfl⟩
        invFun := fun f => cast (by rw [show ((1 : Fin 3).val : Fin n) = 1 from by simp, h01]) (f.1 1)
        left_inv := fun mB => by simp
        right_inv := fun ⟨f, hf0, hf2⟩ => Subtype.ext <| funext fun s => by fin_cases s; exact hf0.symm; simp; exact hf2.symm }
    rw [← Equiv.sum_comp eMid]
    refine Finset.sum_congr rfl fun mB _ => ?_
    rw [Fin.prod_univ_two, mul_comm]; dsimp only [eMid, Equiv.coe_fn_mk]
    refine congrArg₂ (· * ·) ?_ ?_
    · have h1eq : (0 : Fin n) + ((1 : ℕ) : Fin n) = c1 := by simpa using h01
      have hA : ∀ (w : Fin n) (hw : w = c1)
          (h1 : (0 : Fin n) + ((2 : ℕ) : Fin n) = w + 1) (h2 : (0 : Fin n) + ((1 : ℕ) : Fin n) = w),
          Mo w (cast (by rw [h1]) (cast (by rw [h02.symm]) y2 : Dom (some (lobeSide n (!isLeft) ((0 : Fin n) + ((2 : ℕ) : Fin n))))))
            (cast (by rw [h2.symm, h1eq]) mB) =
            Mo c1 (cast (by rw [h12.symm]) y2) mB := by rintro _ rfl h1 h2; simp
      exact hA _ h1eq (by push_cast; ring) rfl
    · have h0eq : (0 : Fin n) + ((0 : ℕ) : Fin n) = 0 := by simp
      have h1eq : (0 : Fin n) + ((1 : ℕ) : Fin n) = c1 := by simpa using h01
      have hB' : ∀ (w : Fin n) (hw : w = 0)
          (h1 : (0 : Fin n) + ((1 : ℕ) : Fin n) = w + 1),
          Mo w (cast (by rw [h1]) (cast (by rw [h1eq.symm]) mB : Dom (some (lobeSide n (!isLeft) ((0 : Fin n) + ((1 : ℕ) : Fin n))))))
            (cast (by simp [hw]; rfl) y0) = Mo 0 (cast (by rw [h01.symm]) mB) y0 := by rintro _ rfl h1; simp
      exact hB' _ h0eq (by push_cast; ring)
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IntAll, _) = _
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, hPairMul b]
  have hCastE : ∀ (v₁ v₂ : Fin n) (hv : v₁ = v₂)
      (A : Matrix (Dom (some (lobeSide n isLeft v₁))) (Dom (some (lobeSide n isLeft (g + 1)))) K)
      (z : Dom (some (lobeSide n isLeft v₂))),
      (cast (by rw [hv]) A : Matrix (Dom (some (lobeSide n isLeft v₂))) _ K) z xIn = A (cast (by rw [hv.symm]) z) xIn := by
    rintro _ _ rfl _ _; rfl
  rw [hCastE _ _ hEnd _ xOut, cycleChainProd_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mB _ => ?_
  rw [← Equiv.prod_comp eSite, Fintype.prod_sum_type, Fin.prod_univ_two]
  have hSiteMatch : ∀ (bL : Bool) (i : Fin n) (y : LegAssign Dom (dumbbellInc n n (lobeSide n bL i)))
      (uOut : Dom (some (lobeSide n bL (i + 1)))) (uIn : Dom (some (lobeSide n bL i))),
      (∀ (h0 : i = 0), y ⟨none, by cases bL <;> simp [lobeSide, dumbbellInc, h0]⟩ = b) →
      y ⟨some (lobeSide n bL (i + 1)), by cases bL <;> (by_cases h0 : i = 0 <;> simp [lobeSide, dumbbellInc, h0])⟩ = uOut →
      y ⟨some (lobeSide n bL i), by cases bL <;> (by_cases h0 : i = 0 <;> simp [lobeSide, dumbbellInc, h0])⟩ = uIn →
      T (lobeSide n bL i) y = dumbbellSliceMat T bL b i uOut uIn := by
    intro bL i y uOut uIn hy0 hyOut hyIn
    by_cases hi0 : i = 0
    · subst hi0; simp only [dumbbellSliceMat, ↓reduceDIte, dumbbellHubSliceMat]; congr 1; funext ⟨lv, hlv⟩
      by_cases hl0 : lv = none; · subst hl0; simp only [↓reduceDIte]; exact hy0 rfl
      by_cases hl1 : lv = some (lobeSide n bL (0 + 1))
      · subst hl1
        have hEq1 : some (lobeSide n bL (0 + 1)) = some (lobeSide (lobeLen p) bL (0 + 1)) := rfl
        simp only [hEq1, ↓reduceDIte, cast_eq]; exact hyOut
      have hEq : lv = some (lobeSide n bL 0) := by
        cases bL
        · simp only [lobeSide, Bool.false_eq_true, ↓reduceIte, dumbbellInc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hlv
          rcases hlv with h | h | h
          · exact absurd h hl0
          · exact h
          · exact absurd h hl1
        · simp only [lobeSide, ↓reduceIte, dumbbellInc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hlv
          rcases hlv with h | h | h
          · exact absurd h hl0
          · exact h
          · exact absurd h hl1
      subst hEq
      have hNe1 : some (lobeSide n bL 0) ≠ some (lobeSide (lobeLen p) bL (0 + 1)) := hl1
      simp only [hl0, hNe1, ↓reduceDIte, cast_eq]; exact hyIn
    · simp only [dumbbellSliceMat, hi0, ↓reduceDIte, dumbbellNonHubMat]; congr 1; funext ⟨lv, hlv⟩
      by_cases hl1 : lv = some (lobeSide n bL (i + 1))
      · subst hl1
        have hEq1 : some (lobeSide n bL (i + 1)) = some (lobeSide (lobeLen p) bL (i + 1)) := rfl
        simp only [hEq1, ↓reduceDIte, cast_eq]; exact hyOut
      have hEq : lv = some (lobeSide n bL i) := by
        cases bL
        · simp only [lobeSide, Bool.false_eq_true, ↓reduceIte, dumbbellInc, hi0, Finset.empty_union, Finset.mem_insert, Finset.mem_singleton] at hlv
          rcases hlv with h | h
          · exact h
          · exact absurd h hl1
        · simp only [lobeSide, ↓reduceIte, dumbbellInc, hi0, Finset.empty_union, Finset.mem_insert, Finset.mem_singleton] at hlv
          rcases hlv with h | h
          · exact h
          · exact absurd h hl1
      subst hEq
      have hNe1 : some (lobeSide n bL i) ≠ some (lobeSide (lobeLen p) bL (i + 1)) := hl1
      simp only [hNe1, ↓reduceDIte, cast_eq]; exact hyIn
  have hxCast : ∀ (l₁ l₂ : DumbbellLeg n n) (hl : l₁ = l₂) (h1 : l₁ ∈ O) (h2 : l₂ ∈ O),
      x ⟨l₁, h1⟩ = cast (congrArg Dom hl.symm) (x ⟨l₂, h2⟩) := by rintro _ _ rfl _ _; rfl
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun k _ => ?_
    let idx := (g + 1) + (k.val : Fin n)
    dsimp only [eSite, eSiteA, Equiv.coe_fn_mk]
    apply hSiteMatch isLeft idx _ _ _
    · intro _; have hN : (none : DumbbellLeg n n) ∉ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := hNoneO
      simp only [hN, ↓reduceDIte, eW, Equiv.coe_fn_mk, cast_eq]
    · have hLegEq : idx + 1 = (g + 1) + ((k.val + 1 : ℕ) : Fin n) := by dsimp [idx]; push_cast; ring
      by_cases hkLast : k.val + 1 = n - 1
      · have hIsG : some (lobeSide n isLeft (idx + 1)) = some (lobeSide n isLeft g) := by congr 2; rw [hLegEq, hkLast, hEnd]
        have hInO : some (lobeSide n isLeft (idx + 1)) ∈ O := by rw [hIsG, hOB]; simp
        have hInO' : some (lobeSide n isLeft (idx + 1)) ∈ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := hInO
        simp only [hInO', ↓reduceDIte]
        rw [hxCast _ _ hIsG hInO' (by rw [hOB]; simp)]
        have hks : k.succ = Fin.last (n - 1) := Fin.ext (by simp [hkLast])
        have hF : ∀ (s₁ s₂ : Fin (n - 1 + 1)) (hs : s₁ = s₂)
            (h1 : some (lobeSide n isLeft ((g + 1) + (s₁.val : Fin n))) = some (lobeSide n isLeft (idx + 1)))
            (h2 : some (lobeSide n isLeft ((g + 1) + (s₂.val : Fin n))) = some (lobeSide n isLeft (idx + 1))),
            cast (congrArg Dom h1) (f.1 s₁) = cast (congrArg Dom h2) (f.1 s₂) := by rintro _ _ rfl _ _; rfl
        have hEndEq : some (lobeSide n isLeft ((g + 1) + ((Fin.last (n - 1)).val : Fin n))) =
            some (lobeSide n isLeft (idx + 1)) := by
          rw [Fin.val_last, hEnd, ← hIsG]
        have hEndC : cast (congrArg Dom hIsG.symm) xOut =
            cast (congrArg Dom hEndEq) (f.1 (Fin.last (n - 1))) := by
          rw [f.2.2, cast_cast]
        rw [hEndC]; exact (hF k.succ (Fin.last (n - 1)) hks (by congr 2; rw [Fin.val_succ, ← hLegEq]) hEndEq).symm
      · have hNotO : some (lobeSide n isLeft (idx + 1)) ∉ O := by
          rw [hOB]; simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, hDisjSO, hSideInj.eq_iff, or_false, not_or]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [hLegEq] at h; have hv := congrArg Fin.val (show ((k.val + 1 : ℕ) : Fin n) = ((n - 1 : ℕ) : Fin n) by linear_combination h - hEnd)
            rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega), Nat.mod_eq_of_lt (by omega)] at hv; exact hkLast hv
          · rw [hLegEq] at h; have hv := congrArg Fin.val (show ((k.val + 1 : ℕ) : Fin n) = 0 by linear_combination h)
            rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv; omega
        have hNotO' : some (lobeSide n isLeft (idx + 1)) ∉ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := hNotO
        simp only [hNotO', ↓reduceDIte, eW, Equiv.coe_fn_mk, reduceCtorEq, Option.some.injEq, hDisjSO]
        have hInt : some (lobeSide n isLeft (idx + 1)) ∈ IntAll :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, Finset.mem_union_left _ (eSiteA k).2,
            by change some (lobeSide n isLeft (idx + 1)) ∈ dumbbellInc n n (lobeSide n isLeft idx)
               exact (dumbbell_sideLeg_mem_inc_iff isLeft (idx + 1) (lobeSide n isLeft idx)).mpr (Or.inr (by simp))⟩, hNotO⟩
        have hEx := (((hIntAllMem _).mp hInt).resolve_left (by simp)).resolve_left (by simp [hDisjSO])
        have hIdx : hEx.choose.val + 1 = k.val + 1 := by
          have h1 : (g + 1) + ((k.val + 1 : ℕ) : Fin n) = (g + 1) + ((hEx.choose.val + 1 : ℕ) : Fin n) :=
            hLegEq.symm.trans (hSideInj (Option.some.inj hEx.choose_spec))
          have hv := congrArg Fin.val (show ((k.val + 1 : ℕ) : Fin n) = ((hEx.choose.val + 1 : ℕ) : Fin n) by linear_combination h1)
          rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega), Nat.mod_eq_of_lt (by have := hEx.choose.isLt; omega)] at hv; exact hv.symm
        have hF : ∀ (s₁ s₂ : Fin (n - 1 + 1)) (hs : s₁ = s₂)
            (h1 : some (lobeSide n isLeft ((g + 1) + (s₁.val : Fin n))) = some (lobeSide n isLeft (idx + 1)))
            (h2 : some (lobeSide n isLeft ((g + 1) + (s₂.val : Fin n))) = some (lobeSide n isLeft (idx + 1))),
            cast (congrArg Dom h1) (f.1 s₁) = cast (congrArg Dom h2) (f.1 s₂) := by rintro _ _ rfl _ _; rfl
        exact hF ⟨hEx.choose.val + 1, by have := hEx.choose.isLt; omega⟩ k.succ (Fin.ext hIdx)
          hEx.choose_spec.symm (by congr 2; rw [Fin.val_succ, ← hLegEq])
    · by_cases hk0 : k.val = 0
      · have hIsG1 : some (lobeSide n isLeft idx) = some (lobeSide n isLeft (g + 1)) := by congr 2; dsimp [idx]; rw [hk0]; simp
        have hInO : some (lobeSide n isLeft idx) ∈ O := by rw [hIsG1, hOB]; simp
        have hInO' : some (lobeSide n isLeft idx) ∈ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := hInO
        simp only [hInO', ↓reduceDIte]
        rw [hxCast _ _ hIsG1 hInO' (by rw [hOB]; simp)]
        have hkZ : k.castSucc = 0 := Fin.ext (by simp [hk0])
        have hF : ∀ (s₁ s₂ : Fin (n - 1 + 1)) (hs : s₁ = s₂)
            (h1 : some (lobeSide n isLeft ((g + 1) + (s₁.val : Fin n))) = some (lobeSide n isLeft idx))
            (h2 : some (lobeSide n isLeft ((g + 1) + (s₂.val : Fin n))) = some (lobeSide n isLeft idx)),
            cast (congrArg Dom h1) (f.1 s₁) = cast (congrArg Dom h2) (f.1 s₂) := by rintro _ _ rfl _ _; rfl
        have hStartC : cast (congrArg Dom hIsG1.symm) xIn =
            cast (congrArg Dom (by simpa using hIsG1.symm)) (f.1 0) := by
          rw [f.2.1, cast_cast]
        rw [hStartC]; exact hF 0 k.castSucc hkZ.symm (by simpa using hIsG1.symm) rfl
      · have hNotO : some (lobeSide n isLeft idx) ∉ O := by
          rw [hOB]; simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, hDisjSO, hSideInj.eq_iff, or_false, not_or]
          refine ⟨hStepNeG k, fun h => ?_⟩
          have hv := congrArg Fin.val (show (k.val : Fin n) = 0 by dsimp [idx] at h; linear_combination h)
          rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv; exact hk0 hv
        have hNotO' : some (lobeSide n isLeft idx) ∉ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := hNotO
        simp only [hNotO', ↓reduceDIte, eW, Equiv.coe_fn_mk, reduceCtorEq, Option.some.injEq, hDisjSO]
        have hInt : some (lobeSide n isLeft idx) ∈ IntAll :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, Finset.mem_union_left _ (eSiteA k).2,
            by change some (lobeSide n isLeft idx) ∈ dumbbellInc n n (lobeSide n isLeft idx)
               exact (dumbbell_sideLeg_mem_inc_iff isLeft idx (lobeSide n isLeft idx)).mpr (Or.inl rfl)⟩, hNotO⟩
        have hEx := (((hIntAllMem _).mp hInt).resolve_left (by simp)).resolve_left (by simp [hDisjSO])
        have hIdx : hEx.choose.val + 1 = k.val := by
          have h1 := hSideInj (Option.some.inj hEx.choose_spec)
          have hv := congrArg Fin.val (show (k.val : Fin n) = ((hEx.choose.val + 1 : ℕ) : Fin n) by dsimp [idx] at h1; linear_combination h1)
          rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega), Nat.mod_eq_of_lt (by have := hEx.choose.isLt; omega)] at hv; exact hv.symm
        have hF : ∀ (s₁ s₂ : Fin (n - 1 + 1)) (hs : s₁ = s₂)
            (h1 : some (lobeSide n isLeft ((g + 1) + (s₁.val : Fin n))) = some (lobeSide n isLeft idx))
            (h2 : some (lobeSide n isLeft ((g + 1) + (s₂.val : Fin n))) = some (lobeSide n isLeft idx)),
            cast (congrArg Dom h1) (f.1 s₁) = cast (congrArg Dom h2) (f.1 s₂) := by rintro _ _ rfl _ _; rfl
        exact hF ⟨hEx.choose.val + 1, by have := hEx.choose.isLt; omega⟩ k.castSucc (Fin.ext hIdx) hEx.choose_spec.symm rfl
  · rw [mul_comm]; refine congrArg₂ (· * ·) ?_ ?_
    · change T (lobeSide n (!isLeft) c1) _ = _
      apply hSiteMatch (!isLeft) c1 _ _ _
      · intro h0; exact absurd h0 h1Ne0
      · have hIs2 : some (lobeSide n (!isLeft) (c1 + 1)) = some (lobeSide n (!isLeft) c2) := by congr 2
        have hInO' : some (lobeSide n (!isLeft) (c1 + 1)) ∈ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := by
          rw [hIs2]; change _ ∈ O; rw [hOB]; simp
        simp only [hInO', ↓reduceDIte]
        exact hxCast _ _ hIs2 hInO' (by rw [hOB]; simp)
      · have hNotO' : some (lobeSide n (!isLeft) c1) ∉ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := by
          change _ ∉ O; rw [hOB]; simp [fun a b => (hDisjSO b a).symm, hOppInj.eq_iff, h1Ne0, h2Ne1.symm]
        simp only [hNotO', ↓reduceDIte, eW, Equiv.coe_fn_mk, reduceCtorEq, cast_eq]
    · change T (lobeSide n (!isLeft) 0) _ = _
      apply hSiteMatch (!isLeft) 0 _ _ _
      · intro _; have hN : (none : DumbbellLeg n n) ∉ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := hNoneO
        simp only [hN, ↓reduceDIte, eW, Equiv.coe_fn_mk, cast_eq]
      · have hNotO' : some (lobeSide n (!isLeft) c1) ∉ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := by
          change _ ∉ O; rw [hOB]; simp [fun a b => (hDisjSO b a).symm, hOppInj.eq_iff, h1Ne0, h2Ne1.symm]
        simp only [h01, hNotO', ↓reduceDIte, eW, Equiv.coe_fn_mk, reduceCtorEq]
      · have hInO' : some (lobeSide n (!isLeft) 0) ∈ boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft) := by
          change _ ∈ O; rw [hOB]; simp
        simp only [hInO', ↓reduceDIte]; rfl

private lemma dumbbell_glue_linearity_at_zero {K : Type} [Field K] {m : ℕ} (p : Fin m → ℕ)
    {Dom : DumbbellLeg (lobeLen p) (lobeLen p) → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite (lobeLen p) (lobeLen p),
      HNTensorK K Dom (dumbbellInc (lobeLen p) (lobeLen p) e))
    (j : Fin m) (t : Fin (p j)) (isLeft : Bool)
    (hEnd : (groupOmitSite p j t + 1) + ((lobeLen p - 1 : ℕ) : Fin (lobeLen p)) = groupOmitSite p j t)
    (xOut : Dom (some (lobeSide (lobeLen p) isLeft (groupOmitSite p j t))))
    (xIn : Dom (some (lobeSide (lobeLen p) isLeft (groupOmitSite p j t + 1)))) :
    let n := lobeLen p
    let g := groupOmitSite p j t
    (∑ b : Dom none,
      oppositeLobeScalar T isLeft b *
        (cast (by rw [hEnd]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i)))
            (dumbbellSliceMat T isLeft b) (g + 1) (n - 1)) :
          Matrix (Dom (some (lobeSide n isLeft g))) (Dom (some (lobeSide n isLeft (g + 1)))) K) xOut xIn) =
    (cast (by rw [hEnd]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i)))
        (effectiveLobeMat T isLeft) (g + 1) (n - 1)) :
      Matrix (Dom (some (lobeSide n isLeft g))) (Dom (some (lobeSide n isLeft (g + 1)))) K) xOut xIn := by
  intro n g
  have hn3 : 3 ≤ n := three_le_lobeLen p
  have hg3 : 3 ≤ g.val := by dsimp [g, groupOmitSite]; have := groupStart_ge_three p j; omega
  have hCastE : ∀ (v₁ v₂ : Fin n) (hv : v₁ = v₂)
      (A : Matrix (Dom (some (lobeSide n isLeft v₁))) (Dom (some (lobeSide n isLeft (g + 1)))) K)
      (u : Dom (some (lobeSide n isLeft v₂))),
      (cast (by rw [hv]) A : Matrix (Dom (some (lobeSide n isLeft v₂))) _ K) u xIn = A (cast (by rw [hv.symm]) u) xIn := by
    rintro _ _ rfl _ _; rfl
  simp_rw [hCastE _ _ hEnd _ xOut, cycleChainProd_eq_sum]
  have hK0lt : (0 - (g + 1)).val < n - 1 := by
    have hLt := (0 - (g + 1)).isLt
    have hNe : (0 - (g + 1)).val ≠ n - 1 := fun h => by
      have h1 : (0 : Fin n) - (g + 1) = ((n - 1 : ℕ) : Fin n) := Fin.ext (by rw [h, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
      have h2 : g = 0 := by linear_combination -h1 - hEnd
      rw [h2] at hg3; simp at hg3
    omega
  let k0 : Fin (n - 1) := ⟨(0 - (g + 1)).val, hK0lt⟩
  have hk0Eq : (g + 1) + (k0.val : Fin n) = 0 := by dsimp [k0]; simp
  have hkNe0 : ∀ k : Fin (n - 1), k ≠ k0 → (g + 1) + (k.val : Fin n) ≠ 0 := fun k hne h0 => hne <| Fin.ext <| by
    have hv := congrArg Fin.val (show (k.val : Fin n) = 0 - (g + 1) by linear_combination h0)
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv; exact hv
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
  trans (∑ b : Dom none,
    (oppositeLobeScalar T isLeft b *
      dumbbellSliceMat T isLeft b ((g + 1) + (k0.val : Fin n))
        (cast (by
          have h : (g + 1) + ((k0.val + 1 : ℕ) : Fin n) = ((g + 1) + (k0.val : Fin n)) + 1 := by push_cast; ring
          exact congrArg (fun x => Dom (some (lobeSide n isLeft x))) h) (f.1 k0.succ))
        (f.1 k0.castSucc)) *
    ∏ k ∈ Finset.univ.erase k0,
      effectiveLobeMat T isLeft ((g + 1) + (k.val : Fin n))
        (cast (by
          have h : (g + 1) + ((k.val + 1 : ℕ) : Fin n) = ((g + 1) + (k.val : Fin n)) + 1 := by push_cast; ring
          exact congrArg (fun x => Dom (some (lobeSide n isLeft x))) h) (f.1 k.succ))
        (f.1 k.castSucc))
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k0), ← mul_assoc]; congr 1
    exact Finset.prod_congr rfl fun k hk => by simp [dumbbellSliceMat, effectiveLobeMat, hkNe0 k (Finset.ne_of_mem_erase hk)]
  · rw [← Finset.sum_mul]; congr 1
    have hAt0 : ∀ (i : Fin n) (hi : i = 0) u v,
        (∑ b : Dom none, oppositeLobeScalar T isLeft b * dumbbellSliceMat T isLeft b i u v) =
          effectiveLobeMat T isLeft i u v := by
      rintro _ rfl u v; simp [dumbbellSliceMat, effectiveLobeMat, Matrix.sum_apply]
    exact hAt0 _ hk0Eq _ _

private lemma dumbbell_glue_opposite_prod {K : Type} [Field K] {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    {Dom : DumbbellLeg n n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e)) (isLeft : Bool)
    (b : Dom none)
    (c2 : Fin n) (h2n : c2 + ((n - 2 : ℕ) : Fin n) = 0) (h02 : (0 : Fin n) + ((2 : ℕ) : Fin n) = c2) :
    (∑ y0 : Dom (some (lobeSide n (!isLeft) 0)), ∑ y2 : Dom (some (lobeSide n (!isLeft) c2)),
      (cast (by rw [h2n]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i)))
          (dumbbellSliceMat T (!isLeft) b) c2 (n - 2)) :
        Matrix (Dom (some (lobeSide n (!isLeft) 0))) (Dom (some (lobeSide n (!isLeft) c2))) K) y0 y2 *
       (cast (by rw [h02]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i)))
          (dumbbellSliceMat T (!isLeft) b) 0 2) :
        Matrix (Dom (some (lobeSide n (!isLeft) c2))) (Dom (some (lobeSide n (!isLeft) 0))) K) y2 y0) =
    oppositeLobeScalar T isLeft b := by
  let Mo := dumbbellSliceMat T (!isLeft) b
  dsimp only [oppositeLobeScalar]; rw [Matrix.trace]
  have hProd : cycleOneTurn (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo 0 =
      (cast (by rw [h2n]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo c2 (n - 2)) :
        Matrix (Dom (some (lobeSide n (!isLeft) 0))) (Dom (some (lobeSide n (!isLeft) c2))) K) *
      (cast (by rw [h02]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo 0 2) :
        Matrix (Dom (some (lobeSide n (!isLeft) c2))) (Dom (some (lobeSide n (!isLeft) 0))) K) := by
    unfold cycleOneTurn
    have hC : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : (0 : Fin n) + (m₁ : Fin n) = 0) (h2 : (0 : Fin n) + (m₂ : Fin n) = 0),
        cast (by rw [h1]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo 0 m₁) =
        cast (by rw [h2]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo 0 m₂) := by rintro _ _ rfl _ _; rfl
    rw [hC n (2 + (n - 2)) (Nat.add_sub_cancel' (by omega)).symm (by simp) (by rw [Nat.add_sub_cancel' (by omega)]; simp),
        cycleChainProd_add (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo 0 2 (n - 2)]
    have hAux : ∀ (w : Fin n) (hw : w = c2)
        (X : Matrix (Dom (some (lobeSide n (!isLeft) (w + ((n - 2 : ℕ) : Fin n))))) (Dom (some (lobeSide n (!isLeft) w))) K)
        (X' : Matrix (Dom (some (lobeSide n (!isLeft) (c2 + ((n - 2 : ℕ) : Fin n))))) (Dom (some (lobeSide n (!isLeft) c2))) K)
        (hX : HEq X X') (Y : Matrix (Dom (some (lobeSide n (!isLeft) w))) (Dom (some (lobeSide n (!isLeft) 0))) K),
        cast (by rw [hw, h2n]) (X * Y) =
          (cast (by rw [h2n]) X' : Matrix (Dom (some (lobeSide n (!isLeft) 0))) (Dom (some (lobeSide n (!isLeft) c2))) K) *
          (cast (by rw [hw]) Y : Matrix (Dom (some (lobeSide n (!isLeft) c2))) (Dom (some (lobeSide n (!isLeft) 0))) K) := by
      rintro w rfl X _ hX Y; cases eq_of_heq hX
      have hA : ∀ (z : Fin n) (hz : z = 0)
          (P : Matrix (Dom (some (lobeSide n (!isLeft) z))) (Dom (some (lobeSide n (!isLeft) w))) K)
          (Q : Matrix (Dom (some (lobeSide n (!isLeft) w))) (Dom (some (lobeSide n (!isLeft) 0))) K),
          cast (by rw [hz]) (P * Q) =
            (cast (by rw [hz]) P : Matrix (Dom (some (lobeSide n (!isLeft) 0))) (Dom (some (lobeSide n (!isLeft) w))) K) * Q := by
        rintro _ rfl _ _; rfl
      exact hA _ h2n X Y
    rw [cast_cast]
    exact hAux _ h02 (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo _ (n - 2))
      (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo c2 (n - 2)) (by rw [h02])
      (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i))) Mo 0 2)
  rw [hProd]; exact Finset.sum_congr rfl fun y0 _ => by simp [Mo, Matrix.diag_apply, Matrix.mul_apply]

private lemma dumbbell_glue_comp_eval {K : Type} [Field K] {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    {Dom : DumbbellLeg n n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e)) (isLeft : Bool)
    (c2 : Fin n) (hc2 : c2 = ⟨2, by omega⟩)
    (h2n : c2 + ((n - 2 : ℕ) : Fin n) = 0)
    (hCompS : lobeCompPath n (!isLeft) =
      (Finset.univ.filter (fun i : Fin n => c2.val ≤ i.val ∧ i.val < c2.val + (n - 2))).image (lobeSide n (!isLeft)))
    (hBr : boundaryLegs (dumbbellInc n n) (lobeCompPath n (!isLeft)) =
      {some (lobeSide n (!isLeft) c2), some (lobeSide n (!isLeft) 0)})
    (b : Dom none) (y0 : Dom (some (lobeSide n (!isLeft) 0))) (y2 : Dom (some (lobeSide n (!isLeft) c2))) :
    evalSubTNK (dumbbellInc n n) T (lobeCompPath n (!isLeft))
      (boundaryLegs (dumbbellInc n n) (lobeCompPath n (!isLeft))) (fun leg =>
        if h3 : leg.1 = some (lobeSide n (!isLeft) 0) then cast (by rw [h3]) y0
        else cast (congrArg Dom (by
          have hM : leg.1 ∈ ({some (lobeSide n (!isLeft) c2), some (lobeSide n (!isLeft) 0)} : Finset _) := by
            rw [← hBr]; exact leg.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hM
          exact (hM.resolve_right h3).symm)) y2) =
    (cast (by rw [h2n]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i)))
        (dumbbellSliceMat T (!isLeft) b) c2 (n - 2)) :
      Matrix (Dom (some (lobeSide n (!isLeft) 0))) (Dom (some (lobeSide n (!isLeft) c2))) K) y0 y2 := by
  subst hc2
  have h2Ne0 : (⟨2, by omega⟩ : Fin n) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  let xComp : LegAssign Dom (boundaryLegs (dumbbellInc n n)
      ((Finset.univ.filter (fun i : Fin n => (⟨2, by omega⟩ : Fin n).val ≤ i.val ∧ i.val < (⟨2, by omega⟩ : Fin n).val + (n - 2))).image (lobeSide n (!isLeft)))) :=
    fun leg =>
      if h3 : leg.1 = some (lobeSide n (!isLeft) 0) then cast (by rw [h3]) y0
      else cast (congrArg Dom (by
        have hM : leg.1 ∈ ({some (lobeSide n (!isLeft) ⟨2, by omega⟩), some (lobeSide n (!isLeft) 0)} : Finset _) := by
          rw [← hBr, hCompS]; exact leg.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hM
        exact (hM.resolve_right h3).symm)) y2
  have hE := evalSubTNK_lobeArc_avoidZero hn3 T (!isLeft) ⟨2, by omega⟩ (n - 2) (by omega) (by simp) (by simp; omega)
    (dumbbellSliceMat T (!isLeft) b) (fun i hi => by simp [dumbbellSliceMat, hi]) xComp
  have hSame : ∀ (S₁ S₂ : Finset (DumbbellSite n n)) (hS : S₁ = S₂)
      (x₁ : LegAssign Dom (boundaryLegs (dumbbellInc n n) S₁))
      (x₂ : LegAssign Dom (boundaryLegs (dumbbellInc n n) S₂))
      (hx : ∀ l h1 h2, x₁ ⟨l, h1⟩ = x₂ ⟨l, h2⟩),
      evalSubTNK (dumbbellInc n n) T S₁ (boundaryLegs (dumbbellInc n n) S₁) x₁ =
        evalSubTNK (dumbbellInc n n) T S₂ (boundaryLegs (dumbbellInc n n) S₂) x₂ := by
    rintro S _ rfl x₁ x₂ hx; congr 1; funext ⟨l, hl⟩; exact hx l hl hl
  rw [hSame _ _ hCompS _ xComp (fun l _ _ => by
    by_cases h3 : l = some (lobeSide n (!isLeft) 0) <;> simp only [xComp, h3, ↓reduceDIte]), hE]
  have hEntry : ∀ (v₁ : Fin n) (hv : v₁ = 0)
      (A : Matrix (Dom (some (lobeSide n (!isLeft) v₁))) (Dom (some (lobeSide n (!isLeft) ⟨2, by omega⟩))) K),
      A (cast (by rw [hv.symm]) y0) y2 = (cast (by rw [hv]) A : Matrix (Dom (some (lobeSide n (!isLeft) 0))) _ K) y0 y2 := by
    rintro _ rfl _; rfl
  rw [← hEntry _ h2n]
  congr 1
  · dsimp only [xComp]; simp only [h2n, ↓reduceDIte]
  · dsimp only [xComp]; simp [(lobeSide_injective n (!isLeft)).eq_iff, h2Ne0]

set_option maxHeartbeats 800000 in
/-- **Gluing Lemma (`dumbbell_glue_cross_with_complement`):**
Contracting a doubly partial crossing premise against the separately observed opposite-lobe
complement yields the exact marked-arc matrix of the effective lobe! -/
lemma dumbbell_glue_cross_with_complement {K : Type} [Field K] {m : ℕ} (p : Fin m → ℕ)
    {Dom : DumbbellLeg (lobeLen p) (lobeLen p) → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite (lobeLen p) (lobeLen p),
      HNTensorK K Dom (dumbbellInc (lobeLen p) (lobeLen p) e))
    (j : Fin m) (t : Fin (p j)) (isLeft : Bool) :
    let n := lobeLen p
    let g := groupOmitSite p j t
    let c2 : Fin n := ⟨2, by have := three_le_lobeLen p; omega⟩
    have hBc := (coupledDumbbellPrem_crossing_four_open p j t isLeft).2
    have h2n : c2 + ((n - 2 : ℕ) : Fin n) = 0 := Fin.ext <| by
      rw [fin_val_add_nat c2 (n - 2) (by have := three_le_lobeLen p; omega)]; dsimp [c2]
      rw [Nat.add_sub_cancel' (by have := three_le_lobeLen p; omega), Nat.mod_self]
    have hCompS : lobeCompPath n (!isLeft) =
        (Finset.univ.filter (fun i : Fin n => c2.val ≤ i.val ∧ i.val < c2.val + (n - 2))).image (lobeSide n (!isLeft)) := by
      ext e; simp [lobeCompPath, c2, show ∀ i : Fin n, i.val < 2 + (n - 2) from fun i => by have := i.isLt; have := three_le_lobeLen p; omega]
    have hBr : boundaryLegs (dumbbellInc n n) (lobeCompPath n (!isLeft)) =
        {some (lobeSide n (!isLeft) c2), some (lobeSide n (!isLeft) 0)} := by
      rw [hCompS, boundaryLegs_lobeArc_avoidZero (three_le_lobeLen p) (!isLeft) c2 (n - 2)
        (by have := three_le_lobeLen p; omega) (by dsimp [c2]; omega) (by dsimp [c2]; have := three_le_lobeLen p; omega), h2n]
    have hEnd : (g + 1) + ((n - 1 : ℕ) : Fin n) = g := by
      have hn1 : ((n - 1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by have := three_le_lobeLen p; omega)]; simp
      have hn1' : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by simpa using hn1
      linear_combination hn1'
    ∀ (xOut : Dom (some (lobeSide n isLeft g))) (xIn : Dom (some (lobeSide n isLeft (g + 1)))),
      (∑ y0 : Dom (some (lobeSide n (!isLeft) 0)), ∑ y2 : Dom (some (lobeSide n (!isLeft) c2)),
        evalSubTNK (dumbbellInc n n) T (groupCrossScope p j t isLeft)
          (boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft)) (fun leg =>
            if h1 : leg.1 = some (lobeSide n isLeft g) then cast (by rw [h1]) xOut
            else if h2 : leg.1 = some (lobeSide n isLeft (g + 1)) then cast (by rw [h2]) xIn
            else if h3 : leg.1 = some (lobeSide n (!isLeft) 0) then cast (by rw [h3]) y0
            else cast (congrArg Dom (by
              have hM : leg.1 ∈ ({some (lobeSide n isLeft g), some (lobeSide n isLeft (g + 1)),
                  some (lobeSide n (!isLeft) 0), some (lobeSide n (!isLeft) c2)} : Finset _) := by
                rw [← hBc]; exact leg.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hM
              exact (((hM.resolve_left h1).resolve_left h2).resolve_left h3).symm)) y2) *
        evalSubTNK (dumbbellInc n n) T (lobeCompPath n (!isLeft))
          (boundaryLegs (dumbbellInc n n) (lobeCompPath n (!isLeft))) (fun leg =>
            if h3 : leg.1 = some (lobeSide n (!isLeft) 0) then cast (by rw [h3]) y0
            else cast (congrArg Dom (by
              have hM : leg.1 ∈ ({some (lobeSide n (!isLeft) c2), some (lobeSide n (!isLeft) 0)} : Finset _) := by
                rw [← hBr]; exact leg.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hM
              exact (hM.resolve_right h3).symm)) y2)) =
      (cast (by rw [hEnd]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i)))
          (effectiveLobeMat T isLeft) (g + 1) (n - 1)) :
        Matrix (Dom (some (lobeSide n isLeft g))) (Dom (some (lobeSide n isLeft (g + 1)))) K) xOut xIn := by
  intro n g c2 hBc h2n hCompS hBr hEnd xOut xIn
  have hn3 : 3 ≤ n := three_le_lobeLen p
  have hg3 : 3 ≤ g.val := by dsimp [g, groupOmitSite]; have := groupStart_ge_three p j; omega
  have hDisjSO : ∀ a b : Fin n, lobeSide n isLeft a ≠ lobeSide n (!isLeft) b := fun a b h => by cases isLeft <;> cases h
  have hGneG1 : g + 1 ≠ g := fun h => by
    have : (1 : Fin n) = 0 := by linear_combination h
    have hv := congrArg Fin.val this; rw [fin_val_one_of_lt (by omega), Fin.val_zero] at hv; omega
  have h2Ne0 : c2 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [c2] at this
  have h02 : (0 : Fin n) + ((2 : ℕ) : Fin n) = c2 := Fin.ext (by rw [zero_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
  trans (∑ b : Dom none,
      oppositeLobeScalar T isLeft b *
        (cast (by rw [hEnd]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i)))
            (dumbbellSliceMat T isLeft b) (g + 1) (n - 1)) :
          Matrix (Dom (some (lobeSide n isLeft g))) (Dom (some (lobeSide n isLeft (g + 1)))) K) xOut xIn)
  · have hDisjSO' : ∀ a b, lobeSide n (!isLeft) a ≠ lobeSide n isLeft b := fun a b => (hDisjSO b a).symm
    have hFactorTerm : ∀ (y0 : Dom (some (lobeSide n (!isLeft) 0))) (y2 : Dom (some (lobeSide n (!isLeft) c2))),
        evalSubTNK (dumbbellInc n n) T (groupCrossScope p j t isLeft)
          (boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft)) (fun leg =>
            if h1 : leg.1 = some (lobeSide n isLeft g) then cast (by rw [h1]) xOut
            else if h2 : leg.1 = some (lobeSide n isLeft (g + 1)) then cast (by rw [h2]) xIn
            else if h3 : leg.1 = some (lobeSide n (!isLeft) 0) then cast (by rw [h3]) y0
            else cast (congrArg Dom (by
              have hM : leg.1 ∈ ({some (lobeSide n isLeft g), some (lobeSide n isLeft (g + 1)),
                  some (lobeSide n (!isLeft) 0), some (lobeSide n (!isLeft) c2)} : Finset _) := by
                rw [← hBc]; exact leg.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hM
              exact (((hM.resolve_left h1).resolve_left h2).resolve_left h3).symm)) y2) =
        ∑ b : Dom none,
          (cast (by rw [hEnd]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i)))
              (dumbbellSliceMat T isLeft b) (g + 1) (n - 1)) :
            Matrix (Dom (some (lobeSide n isLeft g))) (Dom (some (lobeSide n isLeft (g + 1)))) K) xOut xIn *
          (cast (by rw [h02]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i)))
              (dumbbellSliceMat T (!isLeft) b) 0 2) :
            Matrix (Dom (some (lobeSide n (!isLeft) c2))) (Dom (some (lobeSide n (!isLeft) 0))) K) y2 y0 := by
      intro y0 y2
      rw [evalSubTNK_groupCrossScope_factor p T j t isLeft]
      dsimp only [n, g, c2]
      have hDisjSO'' : ∀ a b, lobeSide (lobeLen p) (!isLeft) a ≠ lobeSide (lobeLen p) isLeft b := hDisjSO'
      have hGneG1' : groupOmitSite p j t + 1 ≠ groupOmitSite p j t := hGneG1
      have h2Ne0' : (⟨2, by have := three_le_lobeLen p; omega⟩ : Fin (lobeLen p)) ≠ 0 := h2Ne0
      simp only [↓reduceDIte, Option.some.injEq, hDisjSO'', (lobeSide_injective (lobeLen p) isLeft).eq_iff, hGneG1',
        (lobeSide_injective (lobeLen p) (!isLeft)).eq_iff, h2Ne0', cast_eq]
    trans ∑ y0 : Dom (some (lobeSide n (!isLeft) 0)), ∑ b : Dom none, ∑ y2 : Dom (some (lobeSide n (!isLeft) c2)),
      (cast (by rw [hEnd]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i)))
          (dumbbellSliceMat T isLeft b) (g + 1) (n - 1)) :
        Matrix (Dom (some (lobeSide n isLeft g))) (Dom (some (lobeSide n isLeft (g + 1)))) K) xOut xIn *
        ((cast (by rw [h2n]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i)))
            (dumbbellSliceMat T (!isLeft) b) c2 (n - 2)) :
          Matrix (Dom (some (lobeSide n (!isLeft) 0))) (Dom (some (lobeSide n (!isLeft) c2))) K) y0 y2 *
         (cast (by rw [h02]) (cycleChainProd (D := fun i => Dom (some (lobeSide n (!isLeft) i)))
            (dumbbellSliceMat T (!isLeft) b) 0 2) :
          Matrix (Dom (some (lobeSide n (!isLeft) c2))) (Dom (some (lobeSide n (!isLeft) 0))) K) y2 y0)
    · refine Finset.sum_congr rfl fun y0 _ => ?_
      refine (Finset.sum_congr rfl fun y2 _ => ?_).trans Finset.sum_comm
      rw [hFactorTerm y0 y2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by
        rw [dumbbell_glue_comp_eval hn3 T isLeft c2 rfl h2n hCompS hBr b y0 y2]; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [← Finset.mul_sum]; rw [mul_comm]; congr 1
      exact dumbbell_glue_opposite_prod hn3 T isLeft b c2 h2n h02
  exact dumbbell_glue_linearity_at_zero p T j t isLeft hEnd xOut xIn

/-- The full dumbbell contraction equals the trace of the effective one-turn product on either lobe! -/
lemma effectiveLobe_oneTurn_trace_eq_full {K : Type} [Field K] {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {Dom : DumbbellLeg n n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e)) (isLeft : Bool) :
    (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) (effectiveLobeMat T isLeft) 0).trace =
      evalFullTNK (dumbbellInc n n) T ∅ emptyLegAssign := by
  have hSingleLobe : ∀ (bL : Bool) (b : Dom none),
      (∑ w : ∀ i : Fin n, Dom (some (lobeSide n bL i)),
        ∏ i : Fin n, dumbbellSliceMat T bL b i (w (i + 1)) (w i)) =
      (cycleOneTurn (D := fun i => Dom (some (lobeSide n bL i))) (dumbbellSliceMat T bL b) 0).trace := by
    intro bL b
    let M := dumbbellSliceMat T bL b
    unfold cycleOneTurn; rw [Matrix.trace]
    have hEntry : ∀ x : Dom (some (lobeSide n bL 0)),
        (cast (by simp) (cycleChainProd (D := fun i => Dom (some (lobeSide n bL i))) (dumbbellSliceMat T bL b) 0 n) : Matrix (Dom (some (lobeSide n bL 0))) _ K) x x =
          cycleChainProd (D := fun i => Dom (some (lobeSide n bL i))) (dumbbellSliceMat T bL b) 0 n (cast (by simp) x) x := fun x => by
      have hF : ∀ (v : Fin n) (hv : v = 0) (A : Matrix (Dom (some (lobeSide n bL v))) _ K),
          (cast (by rw [hv]) A : Matrix (Dom (some (lobeSide n bL 0))) _ K) x x = A (cast (by rw [hv.symm]) x) x := by rintro _ rfl _; rfl
      exact hF _ (by simp) _
    simp_rw [Matrix.diag_apply]
    simp_rw [hEntry]
    simp_rw [cycleChainProd_eq_sum]
    let ePath : (∀ i : Fin n, Dom (some (lobeSide n bL i))) ≃
        Σ x : Dom (some (lobeSide n bL 0)),
          { f : ∀ s : Fin (n + 1), Dom (some (lobeSide n bL ((0 : Fin n) + (s.val : Fin n)))) //
              f 0 = cast (by simp) x ∧ f (Fin.last n) = cast (by simp) x } :=
      { toFun := fun w =>
          have hW : ∀ (i j : Fin n) (h : i = j), w i = cast (by rw [h.symm]) (w j) := by rintro _ _ rfl; rfl
          ⟨w 0, ⟨fun s => w ((0 : Fin n) + (s.val : Fin n)), hW _ 0 (by simp), hW _ 0 (by simp)⟩⟩
        invFun := fun ⟨_, f⟩ i => cast (by simp) (f.1 i.castSucc)
        left_inv := fun w => funext fun i => by
          have hW : ∀ (a b : Fin n) (h : a = b), cast (by rw [h]) (w a) = w b := by rintro _ _ rfl; rfl
          exact hW _ i (by simp)
        right_inv := fun ⟨x, ⟨f, hf0, hfn⟩⟩ => by
          have hSig : ∀ (x₁ x₂ : Dom (some (lobeSide n bL 0))) (_ : x₁ = x₂)
              (f₁ : { f : ∀ s : Fin (n + 1), Dom (some (lobeSide n bL ((0 : Fin n) + (s.val : Fin n)))) //
                f 0 = cast (by simp) x₁ ∧ f (Fin.last n) = cast (by simp) x₁ })
              (f₂ : { f : ∀ s : Fin (n + 1), Dom (some (lobeSide n bL ((0 : Fin n) + (s.val : Fin n)))) //
                f 0 = cast (by simp) x₂ ∧ f (Fin.last n) = cast (by simp) x₂ }),
              f₁.1 = f₂.1 →
                (⟨x₁, f₁⟩ : Σ x : Dom (some (lobeSide n bL 0)),
                  { f : ∀ s : Fin (n + 1), Dom (some (lobeSide n bL ((0 : Fin n) + (s.val : Fin n)))) //
                    f 0 = cast (by simp) x ∧ f (Fin.last n) = cast (by simp) x }) =
                ⟨x₂, f₂⟩ := by
            rintro x _ rfl ⟨f₁, _, _⟩ ⟨f₂, _, _⟩ h; cases h; rfl
          refine hSig _ _ (by
            dsimp only
            have hCC : ∀ {α β : Type} (h1 : α = β) (h2 : β = α) (z : α), cast h2 (cast h1 z) = z := by
              rintro _ _ rfl _ _; rfl
            change cast _ (f 0) = x; rw [hf0]; exact hCC _ _ x) _ _ (funext fun s => ?_)
          dsimp only
          by_cases hlt : s.val < n
          · have hv : ((0 : Fin n) + (s.val : Fin n)).castSucc = s :=
              Fin.ext (by rw [Fin.val_castSucc, zero_add, Fin.val_natCast, Nat.mod_eq_of_lt hlt])
            have hCastF : ∀ (t : Fin (n + 1)) (ht : t = s)
                (h1 : Dom (some (lobeSide n bL ((0 : Fin n) + (t.val : Fin n)))) =
                      Dom (some (lobeSide n bL ((0 : Fin n) + (s.val : Fin n))))),
                cast h1 (f t) = f s := by rintro _ rfl _; rfl
            exact hCastF _ hv _
          · have hsl : s = Fin.last n := Fin.ext (by have := s.isLt; simp; omega)
            subst hsl; rw [hfn]
            have hv0 : ((0 : Fin n) + ((Fin.last n).val : Fin n)).castSucc = 0 := by simp
            have hCastF0 : ∀ (t : Fin (n + 1)) (ht : t = 0)
                (h1 : Dom (some (lobeSide n bL ((0 : Fin n) + (t.val : Fin n)))) =
                      Dom (some (lobeSide n bL ((0 : Fin n) + ((Fin.last n).val : Fin n))))),
                cast h1 (f t) = cast (by simp) x := by
              rintro _ rfl h1; rw [hf0]
              have hCC : ∀ {α β γ : Type} (ha : α = β) (hb : β = γ) (hc : α = γ) (z : α),
                  cast hb (cast ha z) = cast hc z := by rintro _ _ _ rfl rfl _ _; rfl
              exact hCC _ _ _ x
            exact hCastF0 _ hv0 _ }
    rw [← Equiv.sum_comp ePath.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun k _ => ?_
    dsimp only [ePath, Equiv.coe_fn_symm_mk]
    have hStep : ∀ (v : Fin n) (hv : k = v)
        (h1 : (0 : Fin n) + ((k.val + 1 : ℕ) : Fin n) = v + 1) (h2 : (0 : Fin n) + (k.val : Fin n) = v),
        M k (cast (by simp) (f.1 (k + 1).castSucc)) (cast (by simp) (f.1 k.castSucc)) =
          M v (cast (by simp only [Fin.val_succ]; rw [h1]) (f.1 k.succ)) (cast (by simp only [Fin.val_castSucc]; rw [h2]) (f.1 k.castSucc)) := by
      rintro _ rfl h1 h2; congr 1
      by_cases hlt : k.val + 1 < n
      · have h1v : (1 : Fin n).val = 1 := fin_val_one_of_lt (by omega)
        have hks : (k + 1).castSucc = k.succ := Fin.ext (by
          rw [Fin.val_castSucc, Fin.val_succ, Fin.val_add, h1v, Nat.mod_eq_of_lt hlt])
        have hCastEq : ∀ (t₁ t₂ : Fin (n + 1)) (ht : t₁ = t₂)
            (ha : Dom (some (lobeSide n bL ((0 : Fin n) + (t₁.val : Fin n)))) = Dom (some (lobeSide n bL (k + 1))))
            (hb : Dom (some (lobeSide n bL ((0 : Fin n) + (t₂.val : Fin n)))) = Dom (some (lobeSide n bL (k + 1)))),
            cast ha (f.1 t₁) = cast hb (f.1 t₂) := by rintro _ _ rfl _ _; rfl
        exact hCastEq _ _ hks _ _
      · have hk1 : k + 1 = 0 := Fin.ext (by rw [Fin.val_add, fin_val_one_of_lt (by omega), show k.val + 1 = n by have := k.isLt; omega, Nat.mod_self]; rfl)
        have hks : k.succ = Fin.last n := Fin.ext (by have := k.isLt; simp; omega)
        have hEndEq : ∀ (a : Fin n) (ha : a = 0) (t : Fin (n + 1)) (ht : t = Fin.last n)
            (hA : Dom (some (lobeSide n bL ((0 : Fin n) + (a.val : Fin n)))) = Dom (some (lobeSide n bL a)))
            (hB : Dom (some (lobeSide n bL ((0 : Fin n) + (t.val : Fin n)))) = Dom (some (lobeSide n bL a))),
            cast hA (f.1 a.castSucc) = cast hB (f.1 t) := by
          rintro _ rfl _ rfl _ _
          have hCC2 : ∀ {α β γ δ : Type} (h1 : α = β) (h2 : β = δ) (h3 : α = γ) (h4 : γ = δ) (z : α),
              cast h2 (cast h1 z) = cast h4 (cast h3 z) := by rintro _ _ _ _ rfl rfl rfl _ _; rfl
          change cast _ (f.1 0) = cast _ (f.1 (Fin.last n))
          rw [f.2.1, f.2.2]; exact hCC2 _ _ _ _ x
        exact hEndEq (k + 1) hk1 k.succ hks _ _
    simpa using hStep ((0 : Fin n) + (k.val : Fin n)) (by simp) (by push_cast; ring) rfl
  -- Split `evalFullTNK` over `(b, wS, wO)`!
  have hFullSplit : evalFullTNK (dumbbellInc n n) T ∅ emptyLegAssign =
      ∑ b : Dom none, (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) (dumbbellSliceMat T isLeft b) 0).trace * oppositeLobeScalar T isLeft b := by
    let IntAll := (Finset.univ : Finset (DumbbellSite n n)).biUnion (dumbbellInc n n) \ ∅
    have hAll : ∀ l : DumbbellLeg n n, l ∈ IntAll := fun l =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr <| match l with
        | none => ⟨Sum.inl 0, Finset.mem_univ _, by simp [dumbbellInc]⟩
        | some (Sum.inl i) => ⟨Sum.inl i, Finset.mem_univ _, by by_cases h0 : i = 0 <;> simp [dumbbellInc, h0]⟩
        | some (Sum.inr j) => ⟨Sum.inr j, Finset.mem_univ _, by by_cases h0 : j = 0 <;> simp [dumbbellInc, h0]⟩, Finset.notMem_empty _⟩
    let eInt : (Dom none × (∀ i : Fin n, Dom (some (lobeSide n isLeft i))) × (∀ i : Fin n, Dom (some (lobeSide n (!isLeft) i)))) ≃
        LegAssign Dom IntAll :=
      { toFun := fun ⟨b, wS, wO⟩ leg => match leg.1 with
          | none => b
          | some (Sum.inl i) => by cases isLeft; exact wO i; exact wS i
          | some (Sum.inr j) => by cases isLeft; exact wS j; exact wO j
        invFun := fun w => (w ⟨none, hAll none⟩, fun i => w ⟨some (lobeSide n isLeft i), hAll _⟩, fun i => w ⟨some (lobeSide n (!isLeft) i), hAll _⟩)
        left_inv := fun ⟨_, _, _⟩ => by cases isLeft <;> rfl
        right_inv := fun w => funext fun ⟨lv, _⟩ => by cases lv with | none => rfl | some x => cases x <;> cases isLeft <;> rfl }
    let eSite : (Fin n ⊕ Fin n) ≃ ↥(Finset.univ : Finset (DumbbellSite n n)) :=
      { toFun := fun s => match s with | Sum.inl i => ⟨lobeSide n isLeft i, Finset.mem_univ _⟩ | Sum.inr j => ⟨lobeSide n (!isLeft) j, Finset.mem_univ _⟩
        invFun := fun e => match e.1 with | Sum.inl i => if isLeft then Sum.inl i else Sum.inr i | Sum.inr j => if isLeft then Sum.inr j else Sum.inl j
        left_inv := fun s => by cases s <;> cases isLeft <;> rfl
        right_inv := fun ⟨e, _⟩ => by cases e <;> cases isLeft <;> rfl }
    unfold evalFullTNK evalSubTNK; change (∑ w : LegAssign Dom IntAll, _) = _
    rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [oppositeLobeScalar]
    rw [Fintype.sum_prod_type, ← hSingleLobe isLeft b, ← hSingleLobe (!isLeft) b]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun wS _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun wO _ => ?_
    rw [← Equiv.prod_comp eSite, Fintype.prod_sum_type]
    have hFactor : ∀ (bL : Bool) (w : ∀ i : Fin n, Dom (some (lobeSide n bL i))) (i : Fin n)
        (y : LegAssign Dom (dumbbellInc n n (lobeSide n bL i))),
        (∀ (h0 : i = 0), y ⟨none, by cases bL <;> simp [lobeSide, dumbbellInc, h0]⟩ = b) →
        y ⟨some (lobeSide n bL (i + 1)), by cases bL <;> (by_cases h0 : i = 0 <;> simp [lobeSide, dumbbellInc, h0])⟩ = w (i + 1) →
        y ⟨some (lobeSide n bL i), by cases bL <;> (by_cases h0 : i = 0 <;> simp [lobeSide, dumbbellInc, h0])⟩ = w i →
        T (lobeSide n bL i) y = dumbbellSliceMat T bL b i (w (i + 1)) (w i) := fun bL w i y hy0 hy1 hy2 => by
      by_cases hi0 : i = 0
      · subst hi0; simp only [dumbbellSliceMat, ↓reduceDIte, dumbbellHubSliceMat]; congr 1; funext ⟨lv, hlv⟩
        by_cases hl0 : lv = none; · subst hl0; simp only [↓reduceDIte]; exact hy0 rfl
        by_cases hl1 : lv = some (lobeSide n bL (0 + 1)); · subst hl1; simp only [hl0, ↓reduceDIte]; exact hy1
        have hEq : lv = some (lobeSide n bL 0) := by
          cases bL
          · simp only [lobeSide, Bool.false_eq_true, ↓reduceIte, dumbbellInc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hlv
            rcases hlv with h | h | h
            · exact absurd h hl0
            · exact h
            · exact absurd h hl1
          · simp only [lobeSide, ↓reduceIte, dumbbellInc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hlv
            rcases hlv with h | h | h
            · exact absurd h hl0
            · exact h
            · exact absurd h hl1
        subst hEq; simp only [hl0, hl1, ↓reduceDIte]; exact hy2
      · simp only [dumbbellSliceMat, hi0, ↓reduceDIte, dumbbellNonHubMat]; congr 1; funext ⟨lv, hlv⟩
        by_cases hl1 : lv = some (lobeSide n bL (i + 1)); · subst hl1; simp only [↓reduceDIte]; exact hy1
        have hEq : lv = some (lobeSide n bL i) := by
          cases bL
          · simp only [lobeSide, Bool.false_eq_true, ↓reduceIte, dumbbellInc, hi0, Finset.empty_union, Finset.mem_insert, Finset.mem_singleton] at hlv
            rcases hlv with h | h
            · exact h
            · exact absurd h hl1
          · simp only [lobeSide, ↓reduceIte, dumbbellInc, hi0, Finset.empty_union, Finset.mem_insert, Finset.mem_singleton] at hlv
            rcases hlv with h | h
            · exact h
            · exact absurd h hl1
        subst hEq; simp only [hl1, ↓reduceDIte]; exact hy2
    congr 1
    · exact Finset.prod_congr rfl fun i _ => hFactor isLeft wS i _ (fun _ => by simp [eInt])
        (by cases isLeft <;> rfl) (by cases isLeft <;> rfl)
    · exact Finset.prod_congr rfl fun i _ => hFactor (!isLeft) wO i _ (fun _ => by simp [eInt])
        (by cases isLeft <;> rfl) (by cases isLeft <;> rfl)
  -- Factor `cycleOneTurn M 0 = chainProd M 1 (n-1) * M 0` and apply linearity at site `0`!
  have h1n : (1 : Fin n) + ((n - 1 : ℕ) : Fin n) = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]; simp
  have hFactor0 : ∀ (M : ∀ i : Fin n, Matrix (Dom (some (lobeSide n isLeft (i + 1)))) (Dom (some (lobeSide n isLeft i))) K),
      cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M 0 =
        (cast (by rw [h1n])
          (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M 1 (n - 1)) :
            Matrix (Dom (some (lobeSide n isLeft 0))) (Dom (some (lobeSide n isLeft 1))) K) *
        (cast (by simp) (M 0) : Matrix (Dom (some (lobeSide n isLeft 1))) (Dom (some (lobeSide n isLeft 0))) K) := by
    intro M; unfold cycleOneTurn
    have hC : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : (0 : Fin n) + (m₁ : Fin n) = 0) (h2 : (0 : Fin n) + (m₂ : Fin n) = 0),
        cast (by rw [h1]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M 0 m₁) =
        cast (by rw [h2]) (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M 0 m₂) := by rintro _ _ rfl _ _; rfl
    rw [hC n (1 + (n - 1)) (Nat.add_sub_cancel' (by omega)).symm (by simp) (by rw [Nat.add_sub_cancel' (by omega)]; simp),
        cycleChainProd_add (D := fun i => Dom (some (lobeSide n isLeft i))) M 0 1 (n - 1)]
    have hSimp1 : cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M 0 1 = cast (by simp) (M 0) := by
      dsimp only [cycleChainProd]
      have hA : ∀ (w : Fin n) (hw : w = 0)
          (h1 : Matrix (Dom (some (lobeSide n isLeft (w + 1)))) (Dom (some (lobeSide n isLeft 0))) K =
                Matrix (Dom (some (lobeSide n isLeft ((0 : Fin n) + ((1 : ℕ) : Fin n))))) (Dom (some (lobeSide n isLeft 0))) K)
          (h2 : Matrix (Dom (some (lobeSide n isLeft (0 + 1)))) (Dom (some (lobeSide n isLeft 0))) K =
                Matrix (Dom (some (lobeSide n isLeft ((0 : Fin n) + ((1 : ℕ) : Fin n))))) (Dom (some (lobeSide n isLeft 0))) K),
          cast h1 (M w * cast (by rw [hw.symm]) (1 : Matrix (Dom (some (lobeSide n isLeft 0))) (Dom (some (lobeSide n isLeft 0))) K)) =
            cast h2 (M 0) := by rintro _ rfl _ _; simp
      exact hA _ (by simp) _ _
    have hAux : ∀ (w : Fin n) (hw : w = 1)
        (X : Matrix (Dom (some (lobeSide n isLeft (w + ((n - 1 : ℕ) : Fin n))))) (Dom (some (lobeSide n isLeft w))) K)
        (X' : Matrix (Dom (some (lobeSide n isLeft ((1 : Fin n) + ((n - 1 : ℕ) : Fin n))))) (Dom (some (lobeSide n isLeft 1))) K)
        (hX : HEq X X') (Y : Matrix (Dom (some (lobeSide n isLeft w))) (Dom (some (lobeSide n isLeft 0))) K),
        cast (by rw [hw, h1n]) (X * Y) =
          (cast (by rw [h1n]) X' : Matrix (Dom (some (lobeSide n isLeft 0))) (Dom (some (lobeSide n isLeft 1))) K) *
          (cast (by rw [hw]) Y : Matrix (Dom (some (lobeSide n isLeft 1))) (Dom (some (lobeSide n isLeft 0))) K) := by
      rintro w rfl X _ hX Y; cases eq_of_heq hX
      have hA : ∀ (z : Fin n) (hz : z = 0)
          (P : Matrix (Dom (some (lobeSide n isLeft z))) (Dom (some (lobeSide n isLeft 1))) K)
          (Q : Matrix (Dom (some (lobeSide n isLeft 1))) (Dom (some (lobeSide n isLeft 0))) K),
          cast (by rw [hz]) (P * Q) = (cast (by rw [hz]) P : Matrix (Dom (some (lobeSide n isLeft 0))) (Dom (some (lobeSide n isLeft 1))) K) * Q := by
        rintro _ rfl _ _; rfl
      exact hA _ h1n X Y
    have h01 : (0 : Fin n) + ((1 : ℕ) : Fin n) = 1 := by simp
    rw [cast_cast, hAux _ h01 (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M _ (n - 1))
      (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M 1 (n - 1)) (by rw [h01])
      (cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M 0 1), hSimp1, cast_cast]
  have hTailIndep : ∀ b : Dom none,
      cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) (effectiveLobeMat T isLeft) 1 (n - 1) =
      cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) (dumbbellSliceMat T isLeft b) 1 (n - 1) := fun b => by
    have hGo : ∀ len : ℕ, len ≤ n - 1 →
        cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) (effectiveLobeMat T isLeft) 1 len =
        cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) (dumbbellSliceMat T isLeft b) 1 len := by
      intro len hle; induction len with
      | zero => rfl
      | succ len ih =>
        dsimp only [cycleChainProd]; rw [ih (by omega)]
        have hNe0 : (1 : Fin n) + (len : Fin n) ≠ 0 := fun h => by
          have hv := congrArg Fin.val h
          rw [fin_val_add_nat_of_lt 1 len (by rw [fin_val_one_of_lt (by omega)]; omega),
              fin_val_one_of_lt (by omega), Fin.val_zero] at hv; omega
        simp [effectiveLobeMat, dumbbellSliceMat, hNe0]
    exact hGo (n - 1) le_rfl
  rw [hFullSplit, hFactor0 (effectiveLobeMat T isLeft)]
  have hCastSum : (cast (by simp) (effectiveLobeMat T isLeft 0) :
        Matrix (Dom (some (lobeSide n isLeft 1))) (Dom (some (lobeSide n isLeft 0))) K) =
      ∑ b : Dom none, oppositeLobeScalar T isLeft b •
        (cast (by simp) (dumbbellSliceMat T isLeft b 0) :
          Matrix (Dom (some (lobeSide n isLeft 1))) (Dom (some (lobeSide n isLeft 0))) K) := by
    have hAux : ∀ (v : Fin n) (hv : v = 1)
        (F : Dom none → Matrix (Dom (some (lobeSide n isLeft v))) (Dom (some (lobeSide n isLeft 0))) K),
        (cast (by rw [hv]) (∑ b : Dom none, oppositeLobeScalar T isLeft b • F b) :
          Matrix (Dom (some (lobeSide n isLeft 1))) (Dom (some (lobeSide n isLeft 0))) K) =
        ∑ b : Dom none, oppositeLobeScalar T isLeft b •
          (cast (by rw [hv]) (F b) :
            Matrix (Dom (some (lobeSide n isLeft 1))) (Dom (some (lobeSide n isLeft 0))) K) := by
      rintro _ rfl _; rfl
    simp only [effectiveLobeMat, dumbbellSliceMat, ↓reduceDIte]
    exact hAux (0 + 1) (zero_add 1) (dumbbellHubSliceMat T isLeft)
  rw [hCastSum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]; congr 1
  rw [hFactor0 (dumbbellSliceMat T isLeft b), hTailIndep b]

/-- **HEADLINE THEOREM 1A (`coupledDumbbell_cycleEdge_ge_two_pow`, `18c-bridge-ranks.md`):**
Over **EVERY** characteristic-zero field `K` (`ℚ`, `ℝ`, `ℂ`), for any pairwise coprime
`p : Fin m → ℕ` (`2 ≤ p j`), ANY separating twin `(T₀, T₁)` on `coupledDumbbellPrem p` forces
EVERY cycle edge `some x` (on BOTH lobes!) to have width `≥ 2 ^ (m - 1)`! -/
theorem coupledDumbbell_cycleEdge_ge_two_pow {K : Type} [Field K] [CharZero K]
    {m : ℕ} (p : Fin m → ℕ) (hp2 : ∀ j : Fin m, 2 ≤ p j)
    (hcop : ∀ i j : Fin m, i ≠ j → Nat.Coprime (p i) (p j))
    {Dom : DumbbellLeg (lobeLen p) (lobeLen p) → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : DumbbellSite (lobeLen p) (lobeLen p),
      HNTensorK K Dom (dumbbellInc (lobeLen p) (lobeLen p) e))
    (hPrem : ∀ S ∈ coupledDumbbellPrem p,
      evalSubTNK (dumbbellInc (lobeLen p) (lobeLen p)) T₀ S (boundaryLegs (dumbbellInc (lobeLen p) (lobeLen p)) S) =
      evalSubTNK (dumbbellInc (lobeLen p) (lobeLen p)) T₁ S (boundaryLegs (dumbbellInc (lobeLen p) (lobeLen p)) S))
    (hGap : evalFullTNK (dumbbellInc (lobeLen p) (lobeLen p)) T₀ ∅ ≠
      evalFullTNK (dumbbellInc (lobeLen p) (lobeLen p)) T₁ ∅) :
    ∀ x : Fin (lobeLen p) ⊕ Fin (lobeLen p), 2 ^ (m - 1) ≤ Fintype.card (Dom (some x)) := by
  let n := lobeLen p
  have hn3 : 3 ≤ n := three_le_lobeLen p
  have hSideBound : ∀ (isLeft : Bool) (u : Fin n),
      2 ^ (m - 1) ≤ Fintype.card (Dom (some (lobeSide n isLeft u))) := by
    intro isLeft u
    let M₀ := effectiveLobeMat T₀ isLeft
    let M₁ := effectiveLobeMat T₁ isLeft
    have hTrNe : (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ u).trace ≠
        (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ u).trace := by
      have h0 : (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ u).trace =
          (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ 0).trace := by
        simpa using cycleOneTurn_trace_pow_eq (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ u 0 le_rfl
      have h1 : (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ u).trace =
          (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ 0).trace := by
        simpa using cycleOneTurn_trace_pow_eq (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ u 0 le_rfl
      rw [h0, h1, effectiveLobe_oneTurn_trace_eq_full hn3 T₀ isLeft, effectiveLobe_oneTurn_trace_eq_full hn3 T₁ isLeft]
      intro hEq; apply hGap; funext x
      have hx : x = emptyLegAssign := funext fun ⟨_, hl⟩ => absurd hl (Finset.notMem_empty _)
      rw [hx]; exact hEq
    have hGroupPow : ∀ j : Fin m,
        let g0 : Fin n := ⟨groupStart p j, by have := groupStart_add_le_lobeLen p j; omega⟩
        (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ g0) ^ (p j) =
          (cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ g0) ^ (p j) := by
      intro j; dsimp only; set g0 : Fin n := ⟨groupStart p j, by have := groupStart_add_le_lobeLen p j; omega⟩
      have hShortEq : cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ g0 (p j) =
          cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ g0 (p j) := by
        ext xOut xIn
        have hSmem : groupShortArc p j isLeft ∈ coupledDumbbellPrem p := by cases isLeft <;> simp [coupledDumbbellPrem]
        have hB := boundaryLegs_lobeArc_avoidZero hn3 isLeft g0 (p j) (by have := hp2 j; omega)
          (by have := groupStart_ge_three p j; dsimp [g0]; omega) (by have := groupStart_add_le_lobeLen p j; dsimp [g0]; omega)
        have hNeEnd : g0 ≠ g0 + ((p j : ℕ) : Fin n) := fun h => by
          have hv := congrArg Fin.val h; have hBnd := groupStart_add_le_lobeLen p j
          rw [fin_val_add_nat_of_lt g0 (p j) (by dsimp [g0]; omega)] at hv
          have := hp2 j; omega
        let x : LegAssign Dom (boundaryLegs (dumbbellInc n n) (groupShortArc p j isLeft)) := fun leg =>
          if h : leg.1 = some (lobeSide n isLeft (g0 + ((p j : ℕ) : Fin n))) then cast (by rw [h]) xOut
          else cast (congrArg Dom (by
            have hM : leg.1 ∈ ({some (lobeSide n isLeft g0), some (lobeSide n isLeft (g0 + ((p j : ℕ) : Fin n)))} : Finset _) := by
              rw [← hB]; exact leg.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hM
            exact (hM.resolve_right h).symm)) xIn
        have h0 := evalSubTNK_lobeArc_avoidZero hn3 T₀ isLeft g0 (p j) (by have := hp2 j; omega)
          (by have := groupStart_ge_three p j; dsimp [g0]; omega) (by have := groupStart_add_le_lobeLen p j; dsimp [g0]; omega)
          M₀ (fun i hi => by simp [M₀, effectiveLobeMat, hi]) x
        have h1 := evalSubTNK_lobeArc_avoidZero hn3 T₁ isLeft g0 (p j) (by have := hp2 j; omega)
          (by have := groupStart_ge_three p j; dsimp [g0]; omega) (by have := groupStart_add_le_lobeLen p j; dsimp [g0]; omega)
          M₁ (fun i hi => by simp [M₁, effectiveLobeMat, hi]) x
        have hEq := congrFun (hPrem _ hSmem) x
        dsimp only [groupShortArc] at hEq
        rw [h0, h1] at hEq
        simpa [x, (lobeSide_injective n isLeft).eq_iff, hNeEnd] using hEq
      have hCrossEq : ∀ t : Fin (p j),
          cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ (groupOmitSite p j t + 1) (n - 1) =
          cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ (groupOmitSite p j t + 1) (n - 1) := by
        intro t
        have hEnd : (groupOmitSite p j t + 1) + ((n - 1 : ℕ) : Fin n) = groupOmitSite p j t := by
          have hn1 : ((n - 1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = 0 := by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]; simp
          have hn1' : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by simpa using hn1
          linear_combination hn1'
        have hCastInj : ∀ (v₁ v₂ : Fin n) (hv : v₁ = v₂)
            (A B : Matrix (Dom (some (lobeSide n isLeft v₁))) (Dom (some (lobeSide n isLeft (groupOmitSite p j t + 1)))) K),
            (cast (by rw [hv]) A : Matrix (Dom (some (lobeSide n isLeft v₂))) (Dom (some (lobeSide n isLeft (groupOmitSite p j t + 1)))) K) =
              (cast (by rw [hv]) B : Matrix (Dom (some (lobeSide n isLeft v₂))) (Dom (some (lobeSide n isLeft (groupOmitSite p j t + 1)))) K) → A = B := by
          rintro _ _ rfl _ _ h; exact h
        apply hCastInj _ _ hEnd; ext xOut xIn
        rw [← dumbbell_glue_cross_with_complement p T₀ j t isLeft xOut xIn,
            ← dumbbell_glue_cross_with_complement p T₁ j t isLeft xOut xIn]
        have hCrMem : groupCrossScope p j t isLeft ∈ coupledDumbbellPrem p := by
          cases isLeft
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩))
        have hCpMem : lobeCompPath n (!isLeft) ∈ coupledDumbbellPrem p := by dsimp only [n]; cases isLeft <;> simp [coupledDumbbellPrem]
        rw [hPrem _ hCrMem, hPrem _ hCpMem]
      have hComp : ∀ (k : ℕ) (_hk : k ≤ p j),
          cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ g0 (p j + k * (n - 1)) =
          cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ g0 (p j + k * (n - 1)) := by
        intro k hk; induction k with
        | zero => rw [Nat.zero_mul, Nat.add_zero]; exact hShortEq
        | succ k ih =>
          rw [show p j + (k + 1) * (n - 1) = (p j + k * (n - 1)) + (n - 1) by ring,
              cycleChainProd_add (D := fun i => Dom (some (lobeSide n isLeft i))) M₀,
              cycleChainProd_add (D := fun i => Dom (some (lobeSide n isLeft i))) M₁, ih (by omega)]
          let t : Fin (p j) := ⟨p j - 1 - k, by omega⟩
          have hStart : g0 + ((p j + k * (n - 1) : ℕ) : Fin n) = groupOmitSite p j t + 1 := by
            have hn1 : ((n - 1 : ℕ) : Fin n) = -1 := by
              have h1 : ((n - 1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = 0 := by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]; simp
              have h1' : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by simpa using h1
              linear_combination h1'
            have hStep : ((p j + k * (n - 1) : ℕ) : Fin n) = ((p j - 1 - k + 1 : ℕ) : Fin n) := by
              rw [Nat.cast_add, Nat.cast_mul, hn1]
              have hCast := congrArg (Nat.cast (R := Fin n)) (show (p j - 1 - k + 1) + k = p j by omega)
              rw [Nat.cast_add] at hCast; linear_combination -hCast
            rw [hStep]; apply Fin.ext
            have hBnd := groupStart_add_le_lobeLen p j
            rw [fin_val_add_nat_of_lt g0 (p j - 1 - k + 1) (by dsimp [g0]; omega),
                Fin.val_add, fin_val_one_of_lt (by omega), Nat.mod_eq_of_lt (by dsimp [groupOmitSite, t]; omega)]
            dsimp only [g0, groupOmitSite, t]; omega
          rw [show cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ (g0 + ((p j + k * (n - 1) : ℕ) : Fin n)) (n - 1) =
              cycleChainProd (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ (g0 + ((p j + k * (n - 1) : ℕ) : Fin n)) (n - 1) by
            rw [hStart]; exact hCrossEq t]
      have hFull := hComp (p j) le_rfl
      rw [show p j + p j * (n - 1) = p j * n by calc p j + p j * (n - 1) = p j * (1 + (n - 1)) := by ring
        _ = p j * n := by rw [Nat.add_sub_cancel' (by omega)]] at hFull
      rw [← cycleChainProd_mul_n (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ g0 (p j),
          ← cycleChainProd_mul_n (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ g0 (p j), hFull]
    have hPowTr : ∀ (j : Fin m) (r : ℕ), 1 ≤ r →
        ((cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ u) ^ (p j * r)).trace =
        ((cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ u) ^ (p j * r)).trace := fun j r hr => by
      let g0 : Fin n := ⟨groupStart p j, by have := groupStart_add_le_lobeLen p j; omega⟩
      have hpos : 1 ≤ p j * r := Nat.mul_pos (by have := hp2 j; omega) hr
      rw [cycleOneTurn_trace_pow_eq (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ u g0 hpos,
          cycleOneTurn_trace_pow_eq (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ u g0 hpos,
          pow_mul, pow_mul, hGroupPow j]
    let d := Fintype.card (Dom (some (lobeSide n isLeft u)))
    let e := (Fintype.equivFin (Dom (some (lobeSide n isLeft u)))).symm
    have hSubPow : ∀ (A : Matrix (Dom (some (lobeSide n isLeft u))) _ K) (k : ℕ),
        (A.submatrix e e) ^ k = (A ^ k).submatrix e e := fun A k => by
      induction k with
      | zero => ext i j; simp [Matrix.one_apply]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]; ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp e (fun x => (A ^ k) (e i) x * A x (e j))
    have hSubTr : ∀ A : Matrix (Dom (some (lobeSide n isLeft u))) _ K, (A.submatrix e e).trace = A.trace := fun A => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun x => A x x)
    exact coprime_power_trace_dim_ge p hp2 hcop
      ((cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₀ u).submatrix e e)
      ((cycleOneTurn (D := fun i => Dom (some (lobeSide n isLeft i))) M₁ u).submatrix e e)
      (fun j r hr => by rw [hSubPow, hSubPow, hSubTr, hSubTr, hPowTr j r hr]) (by rw [hSubTr, hSubTr]; exact hTrNe)
  intro x; cases x with | inl u => exact hSideBound true u | inr v => exact hSideBound false v

/-- Existence of a tuple `p : Fin m → ℕ` with `p 0 = 2` and pairwise distinct odd primes for `m ≥ 1`. -/
lemma exists_two_and_odd_primes : ∀ (m : ℕ) (hm : 1 ≤ m),
    ∃ p : Fin m → ℕ, p ⟨0, by omega⟩ = 2 ∧ (∀ j : Fin m, Nat.Prime (p j)) ∧
      (∀ j : Fin m, j ≠ ⟨0, by omega⟩ → Odd (p j) ∧ 3 ≤ p j) ∧
      (∀ i j : Fin m, i ≠ j → Nat.Coprime (p i) (p j)) := by
  intro m hm
  have hAux : ∀ k : ℕ, ∃ q : Fin (k + 1) → ℕ, q 0 = 2 ∧ (∀ j, Nat.Prime (q j)) ∧ StrictMono q := by
    intro k; induction k with
    | zero => exact ⟨fun _ => 2, rfl, fun _ => Nat.prime_two, fun a b h => by fin_cases a; fin_cases b; simp at h⟩
    | succ k ih =>
      rcases ih with ⟨q, hq0, hqP, hqMono⟩
      rcases Nat.exists_infinite_primes (q (Fin.last k) + 1) with ⟨r, hrGe, hrPrime⟩
      refine ⟨Fin.snoc q r, by simp [hq0], fun j => Fin.lastCases (by simp [hrPrime]) (fun i => by simp [hqP i]) j, ?_⟩
      intro a b hab
      by_cases hb : b = Fin.last (k + 1)
      · subst hb
        have haLt : a.val < k + 1 := hab
        have haEq : a = (⟨a.val, haLt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        rw [haEq, Fin.snoc_castSucc, Fin.snoc_last]
        have hle : q ⟨a.val, haLt⟩ ≤ q (Fin.last k) := by
          by_cases hlast : (⟨a.val, haLt⟩ : Fin (k + 1)) = Fin.last k
          · rw [hlast]
          · exact le_of_lt (hqMono (lt_of_le_of_ne (Fin.le_last _) hlast))
        omega
      · have hbLt : b.val < k + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun h => hb (Fin.ext h))
        have haLt : a.val < k + 1 := lt_trans hab hbLt
        rw [show a = (⟨a.val, haLt⟩ : Fin (k + 1)).castSucc from Fin.ext rfl,
            show b = (⟨b.val, hbLt⟩ : Fin (k + 1)).castSucc from Fin.ext rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hqMono hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases hAux k with ⟨p, hp0, hpPrime, hpMono⟩
  refine ⟨p, hp0, hpPrime, fun j hj => ?_, fun i j hij => (Nat.coprime_primes (hpPrime i) (hpPrime j)).mpr fun h => hij (hpMono.injective h)⟩
  have hgt : 2 < p j := by rw [← hp0]; exact hpMono (Fin.pos_of_ne_zero hj)
  exact ⟨(hpPrime j).odd_of_ne_two (by omega), by omega⟩

/-- **HEADLINE THEOREM 1B (`coupledDumbbell_attained_bridgeWidth_one`, `18c-bridge-ranks.md`):**
For every odd `m ≥ 3`, every prime tuple `p : Fin m → ℕ` with `p 0 = 2` and odd `p j ≥ 3` (`j ≠ 0`),
and every algebraically closed characteristic-zero field `K` (e.g. `AlgebraicClosure ℚ`,
`AlgebraicClosure ℝ`, `ℂ`), there exists an EXPLICIT separating twin `(T₀, T₁)` on
`coupledDumbbellPrem p` attaining **bridge width `1`** and exact cycle edge width `2 ^ (m - 1)` on
EVERY cycle edge! -/
theorem coupledDumbbell_attained_bridgeWidth_one (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {m : ℕ} (_hmOdd : Odd m) (hm3 : 3 ≤ m)
    (p : Fin m → ℕ) (hp0 : p ⟨0, by omega⟩ = 2) (hpOdd : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → Odd (p j) ∧ 3 ≤ p j) :
    let n := lobeLen p
    ∃ (Dom : DumbbellLeg n n → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
      Fintype.card (Dom none) = 1 ∧
      (∀ x : Fin n ⊕ Fin n, Fintype.card (Dom (some x)) = 2 ^ (m - 1)) ∧
      ∃ (T₀ T₁ : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e)),
        (∀ S ∈ coupledDumbbellPrem p,
          evalSubTNK (dumbbellInc n n) T₀ S (boundaryLegs (dumbbellInc n n) S) =
          evalSubTNK (dumbbellInc n n) T₁ S (boundaryLegs (dumbbellInc n n) S)) ∧
        evalFullTNK (dumbbellInc n n) T₀ ∅ ≠ evalFullTNK (dumbbellInc n n) T₁ ∅ := by
  intro n
  have : NeZero m := ⟨by omega⟩
  have hn3 : 3 ≤ n := three_le_lobeLen p
  let α := Fin (m - 1) → Bool
  have hCardα : Fintype.card α = 2 ^ (m - 1) := by simp [α]
  have hIdxLt : ∀ j : Fin (m - 1), j.val + 1 < m := fun j => by have := j.isLt; omega
  let pOdd : Fin (m - 1) → ℕ := fun j => p ⟨j.val + 1, hIdxLt j⟩
  have hpOddPos : ∀ j : Fin (m - 1), Odd (pOdd j) ∧ 3 ≤ pOdd j := fun j =>
    hpOdd ⟨j.val + 1, hIdxLt j⟩ (fun h => by have := congrArg Fin.val h; simp at this)
  have : ∀ j : Fin (m - 1), NeZero (pOdd j) := fun j => ⟨by have := (hpOddPos j).2; omega⟩
  have : ∀ j : Fin (m - 1), NeZero ((pOdd j : ℕ) : K) := fun j => ⟨Nat.cast_ne_zero.mpr (NeZero.ne (pOdd j))⟩
  let ζ : Fin (m - 1) → K := fun j => (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (pOdd j)).choose
  have hζ : ∀ j : Fin (m - 1), IsPrimitiveRoot (ζ j) (pOdd j) := fun j =>
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (pOdd j)).choose_spec
  have hζNe0 : ∀ j : Fin (m - 1), ζ j ≠ 0 := fun j => (hζ j).ne_zero (NeZero.ne (pOdd j))
  let lam : α → K := fun s => ∏ j : Fin (m - 1), if s j then -((ζ j)⁻¹) else ζ j
  have hLamNe0 : ∀ s : α, lam s ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mpr fun j _ => by cases s j; exact hζNe0 j; exact neg_ne_zero.mpr (inv_ne_zero (hζNe0 j))
  let U : Matrix α α K := Matrix.diagonal lam
  let Uinv : Matrix α α K := Matrix.diagonal (fun s => (lam s)⁻¹)
  let V : Matrix α α K := -U
  let Vinv : Matrix α α K := -Uinv
  have hUUinv : U * Uinv = 1 := by ext s t; simp only [U, Uinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]; by_cases h : s = t <;> simp [h, mul_inv_cancel₀ (hLamNe0 t)]
  have hUinvU : Uinv * U = 1 := by ext s t; simp only [U, Uinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]; by_cases h : s = t <;> simp [h, inv_mul_cancel₀ (hLamNe0 t)]
  have hVVinv : V * Vinv = 1 := by simp [V, Vinv, hUUinv]
  have hVinvV : Vinv * V = 1 := by simp [V, Vinv, hUinvU]
  have hDiagPow : ∀ (f : α → K) (k : ℕ), (Matrix.diagonal f) ^ k = Matrix.diagonal (fun s => f s ^ k) := fun f k => by
    induction k with
    | zero => ext s t; simp [Matrix.one_apply, Matrix.diagonal_apply]
    | succ k ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; ext s t; by_cases h : s = t <;> simp [h, pow_succ]
  have hTrUNe0 : U.trace ≠ 0 := by
    have hTrU : U.trace = ∏ j : Fin (m - 1), (ζ j - (ζ j)⁻¹) := by
      rw [Matrix.trace_diagonal]
      have hTwo : ∀ j : Fin (m - 1), ζ j - (ζ j)⁻¹ = ∑ b : Bool, if b then -(ζ j)⁻¹ else ζ j := fun j => by simp [sub_eq_add_neg]; ring
      simp_rw [hTwo, Fintype.prod_sum]; rfl
    rw [hTrU]; refine Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_
    have hSq : (ζ j) ^ 2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv₀ (hζNe0 j)]; exact sub_eq_zero.mp h0
    have hle := Nat.le_of_dvd (by norm_num) ((hζ j).dvd_of_pow_eq_one 2 hSq); have := (hpOddPos j).2; omega
  let flipCoord (j : Fin (m - 1)) : α → α := fun s => Function.update s j (!(s j))
  have hFlipInv : ∀ j s, flipCoord j (flipCoord j s) = s := fun j s => funext fun k => by
    by_cases h : k = j; subst h; simp [flipCoord]; simp [flipCoord, h]
  let conjMat (a : Fin m) : Matrix α α K :=
    if h0 : a.val = 0 then 1
    else Matrix.of fun s t => if t = flipCoord ⟨a.val - 1, by have := a.isLt; omega⟩ s then 1 else 0
  have hConjSq : ∀ a : Fin m, conjMat a * conjMat a = 1 := fun a => by
    dsimp only [conjMat]; by_cases h0 : a.val = 0; · simp [h0]
    simp only [h0, ↓reduceDIte]; let j : Fin (m - 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
    ext s t; simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (flipCoord j s)]
    · dsimp only [j]; simp only [↓reduceIte, one_mul]
      by_cases hst : s = t
      · subst hst; simp [hFlipInv]
      · simp [hFlipInv, hst, Ne.symm hst]
    · intro u _ hu; dsimp only [j] at hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hConjPow : ∀ a : Fin m, U ^ (p a) * conjMat a = conjMat a * V ^ (p a) := fun a => by
    dsimp only [conjMat]; by_cases h0 : a.val = 0
    · have ha0 : a = ⟨0, by omega⟩ := Fin.ext h0; rw [ha0, hp0]; simp [V]
    simp only [h0, ↓reduceDIte]
    let j : Fin (m - 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
    have hpEq : p a = pOdd j := by dsimp [pOdd]; rw [show a = ⟨j.val + 1, hIdxLt j⟩ from Fin.ext (by dsimp [j]; omega)]
    have hOdd : Odd (pOdd j) := (hpOddPos j).1
    rw [hpEq, show V ^ (pOdd j) = Matrix.diagonal (fun s => -(lam s ^ pOdd j)) by
      rw [show V = -U from rfl, Odd.neg_pow hOdd U, show U = Matrix.diagonal lam from rfl, hDiagPow]
      ext s t; by_cases h : s = t <;> simp [h], show U = Matrix.diagonal lam from rfl, hDiagPow]
    ext s t; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases ht : t = flipCoord j s
    · subst ht; simp only [j, ↓reduceIte, mul_one, one_mul]
      have hLamFlip : lam (flipCoord j s) ^ pOdd j = -(lam s ^ pOdd j) := by
        dsimp only [lam]; rw [← Finset.prod_pow, ← Finset.prod_pow,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hRest : ∏ k ∈ Finset.univ.erase j, (if flipCoord j s k then -(ζ k)⁻¹ else ζ k) ^ pOdd j =
            ∏ k ∈ Finset.univ.erase j, (if s k then -(ζ k)⁻¹ else ζ k) ^ pOdd j :=
          Finset.prod_congr rfl fun k hk => by simp [flipCoord, Finset.ne_of_mem_erase hk]
        rw [hRest]
        have hZ1 : (ζ j) ^ pOdd j = 1 := (hζ j).pow_eq_one
        have hZinv1 : ((ζ j)⁻¹) ^ pOdd j = 1 := by rw [inv_pow, hZ1, inv_one]
        cases hsj : s j <;> simp only [flipCoord, Function.update_self, hsj, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
        · rw [Odd.neg_pow hOdd, hZinv1, hZ1]; ring
        · rw [Odd.neg_pow hOdd, hZinv1, hZ1]; ring
      rw [hLamFlip, neg_neg]
    · dsimp only [j] at ht ⊢; simp [ht]
  have hGroupOfEdge : ∀ i : Fin n, 3 ≤ i.val → ∃ (a : Fin m) (t : Fin (p a + 1)), i.val = groupStart p a + t.val := by
    intro i hi3
    let S := Finset.univ.filter (fun a : Fin m => groupStart p a ≤ i.val)
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hG0 : groupStart p ⟨0, by omega⟩ = 3 := by
        dsimp [groupStart]
        rw [Finset.sum_eq_zero (fun k hk => absurd (Finset.mem_filter.mp hk).2 (Fin.not_lt_zero k))]; simp
      omega⟩⟩
    let a := S.max' hSne
    have haLe : groupStart p a ≤ i.val := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hLtNext : i.val < groupStart p a + (p a + 1) := by
      by_contra hGe; push Not at hGe
      by_cases hLast : a.val + 1 < m
      · let a' : Fin m := ⟨a.val + 1, hLast⟩
        have hNextEq : groupStart p a' = groupStart p a + (p a + 1) := by
          dsimp only [groupStart]
          have hF : Finset.univ.filter (fun k : Fin m => k < a') = insert a (Finset.univ.filter (fun k : Fin m => k < a)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, a']
            exact ⟨fun h => if hk : k.val = a.val then Or.inl (Fin.ext hk) else Or.inr (by omega), fun h => by rcases h with rfl | h <;> omega⟩
          rw [hF, Finset.sum_insert (by simp)]; omega
        exact not_lt_of_ge (S.le_max' a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)) (Nat.lt_succ_self a.val)
      · have hAll : groupStart p a + (p a + 1) = n := by
          dsimp only [groupStart, n, lobeLen]
          have hF : insert a (Finset.univ.filter (fun k : Fin m => k < a)) = Finset.univ := by
            ext k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.lt_def]
            exact if hk : k.val = a.val then Or.inl (Fin.ext hk) else Or.inr (by have := k.isLt; omega)
          have hSum := Finset.sum_insert (a := a) (s := Finset.univ.filter (fun k : Fin m => k < a)) (f := fun k => p k + 1) (by simp)
          rw [hF] at hSum; omega
        have := i.isLt; omega
    exact ⟨a, ⟨i.val - groupStart p a, by omega⟩, by dsimp; omega⟩
  let gaugeBase (i : Fin n) : Matrix α α K :=
    if h3 : 3 ≤ i.val then
      let a := (hGroupOfEdge i h3).choose; let t := (hGroupOfEdge i h3).choose_spec.choose
      U ^ (p a - t.val) * conjMat a * Vinv ^ (p a - t.val)
    else 1
  let gaugeBaseInv (i : Fin n) : Matrix α α K :=
    if h3 : 3 ≤ i.val then
      let a := (hGroupOfEdge i h3).choose; let t := (hGroupOfEdge i h3).choose_spec.choose
      V ^ (p a - t.val) * conjMat a * Uinv ^ (p a - t.val)
    else 1
  have hGaugeBaseAt : ∀ (a : Fin m) (t : Fin (p a + 1)) (i : Fin n) (hi : i.val = groupStart p a + t.val),
      gaugeBase i = U ^ (p a - t.val) * conjMat a * Vinv ^ (p a - t.val) ∧
      gaugeBaseInv i = V ^ (p a - t.val) * conjMat a * Uinv ^ (p a - t.val) := by
    intro a t i hi
    have h3 : 3 ≤ i.val := by have := groupStart_ge_three p a; omega
    dsimp only [gaugeBase, gaugeBaseInv]; simp only [h3, ↓reduceDIte]
    set a' := (hGroupOfEdge i h3).choose; set t' := (hGroupOfEdge i h3).choose_spec.choose
    have hi' : i.val = groupStart p a' + t'.val := (hGroupOfEdge i h3).choose_spec.choose_spec
    have haEq : a' = a := by
      have ht'Lt : t'.val < p a' + 1 := t'.isLt
      have htLt : t.val < p a + 1 := t.isLt
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := groupStart_disjoint p hlt; omega
      · have := groupStart_disjoint p hgt; omega
    subst haEq; rw [show t'.val = t.val by omega]; exact ⟨rfl, rfl⟩
  have hPowMulInv : ∀ (A B : Matrix α α K), A * B = 1 → ∀ k : ℕ, A ^ k * B ^ k = 1 := fun A B hAB k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ, ← Matrix.mul_assoc, Matrix.mul_assoc A, ih, Matrix.mul_one, hAB]
  have hGaugeBaseInvMul : ∀ i : Fin n, gaugeBase i * gaugeBaseInv i = 1 := fun i => by
    dsimp only [gaugeBase, gaugeBaseInv]; by_cases h3 : 3 ≤ i.val
    · simp only [h3, ↓reduceDIte]
      set k := p (hGroupOfEdge i h3).choose - (hGroupOfEdge i h3).choose_spec.choose.val
      set C := conjMat (hGroupOfEdge i h3).choose
      calc (U ^ k * C * Vinv ^ k) * (V ^ k * C * Uinv ^ k)
          = U ^ k * C * (Vinv ^ k * V ^ k) * C * Uinv ^ k := by simp [Matrix.mul_assoc]
        _ = U ^ k * (C * C) * Uinv ^ k := by rw [hPowMulInv Vinv V hVinvV k, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hConjSq, Matrix.mul_one, hPowMulInv U Uinv hUUinv k]
    · simp [h3]
  have hGaugeBaseMulInv : ∀ i : Fin n, gaugeBaseInv i * gaugeBase i = 1 := fun i => by
    dsimp only [gaugeBase, gaugeBaseInv]; by_cases h3 : 3 ≤ i.val
    · simp only [h3, ↓reduceDIte]
      set k := p (hGroupOfEdge i h3).choose - (hGroupOfEdge i h3).choose_spec.choose.val
      set C := conjMat (hGroupOfEdge i h3).choose
      calc (V ^ k * C * Uinv ^ k) * (U ^ k * C * Vinv ^ k)
          = V ^ k * C * (Uinv ^ k * U ^ k) * C * Vinv ^ k := by simp [Matrix.mul_assoc]
        _ = V ^ k * (C * C) * Vinv ^ k := by rw [hPowMulInv Uinv U hUinvU k, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hConjSq, Matrix.mul_one, hPowMulInv V Vinv hVVinv k]
    · simp [h3]
  let c1 : Fin n := ⟨1, by omega⟩; let c2 : Fin n := ⟨2, by omega⟩
  let HL := gaugeBase; let HLinv := gaugeBaseInv
  let HR : Fin n → Matrix α α K := fun i => if i = c1 then -1 else gaugeBase i
  let HRinv : Fin n → Matrix α α K := fun i => if i = c1 then -1 else gaugeBaseInv i
  have hHRinvMul : ∀ i, HR i * HRinv i = 1 := fun i => by dsimp [HR, HRinv]; by_cases h : i = c1 <;> simp [h, hGaugeBaseInvMul]
  have hHRmulInv : ∀ i, HRinv i * HR i = 1 := fun i => by dsimp [HR, HRinv]; by_cases h : i = c1 <;> simp [h, hGaugeBaseMulInv]
  let M0 : Fin n → Matrix α α K := fun i => if i = 0 then U else 1
  let ML1 : Fin n → Matrix α α K := fun i => HL (i + 1) * (if i = 0 then -V else 1) * HLinv i
  let MR1 : Fin n → Matrix α α K := fun i => HR (i + 1) * (if i = 0 then V else 1) * HRinv i
  have hTele : ∀ (H Hinv : Fin n → Matrix α α K) (_ : ∀ i, H i * Hinv i = 1) (_ : ∀ i, Hinv i * H i = 1)
      (W : Matrix α α K) (M : Fin n → Matrix α α K) (_ : ∀ i, M i = H (i + 1) * (if i = 0 then W else 1) * Hinv i)
      (u : Fin n) (len : ℕ) (_ : len ≤ n),
      cycleChainProd (D := fun _ => α) M u len =
        H (u + (len : Fin n)) * (if ∃ k : Fin len, u + (k.val : Fin n) = 0 then W else 1) * Hinv u := by
    intro H Hinv hH hHinv W M hM u len
    induction len with
    | zero => intro _; simp [cycleChainProd, hH u]
    | succ len ih =>
      intro hlen
      change M (u + (len : Fin n)) * cycleChainProd (D := fun _ => α) M u len = _
      rw [ih (by omega), hM (u + (len : Fin n)), show (u + (len : Fin n)) + 1 = u + ((len + 1 : ℕ) : Fin n) by push_cast; ring]
      have hCancel :
          (H (u + ((len + 1 : ℕ) : Fin n)) * (if u + (len : Fin n) = 0 then W else 1) * Hinv (u + (len : Fin n))) *
          (H (u + (len : Fin n)) * (if ∃ k : Fin len, u + (k.val : Fin n) = 0 then W else 1) * Hinv u) =
          H (u + ((len + 1 : ℕ) : Fin n)) *
            ((if u + (len : Fin n) = 0 then W else 1) * (if ∃ k : Fin len, u + (k.val : Fin n) = 0 then W else 1)) * Hinv u := by
        calc _ = H (u + ((len + 1 : ℕ) : Fin n)) * (if u + (len : Fin n) = 0 then W else 1) *
                (Hinv (u + (len : Fin n)) * H (u + (len : Fin n))) *
                (if ∃ k : Fin len, u + (k.val : Fin n) = 0 then W else 1) * Hinv u := by simp [Matrix.mul_assoc]
          _ = _ := by rw [hHinv (u + (len : Fin n)), Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [hCancel]; congr 2
      by_cases hCur : u + (len : Fin n) = 0
      · have hNotPrev : ¬ ∃ k : Fin len, u + (k.val : Fin n) = 0 := fun ⟨k, hk⟩ => by
          have hv := congrArg Fin.val (show ((len - k.val : ℕ) : Fin n) = 0 by rw [Nat.cast_sub (le_of_lt k.isLt)]; linear_combination hCur - hk)
          rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv; have := k.isLt; omega
        simp [hCur, hNotPrev, show ∃ k : Fin (len + 1), u + (k.val : Fin n) = 0 from ⟨Fin.last len, by simpa using hCur⟩]
      · by_cases hPrev : ∃ k : Fin len, u + (k.val : Fin n) = 0
        · rcases hPrev with ⟨k, hk⟩
          simp [hCur, show ∃ k : Fin len, u + (k.val : Fin n) = 0 from ⟨k, hk⟩,
                show ∃ k : Fin (len + 1), u + (k.val : Fin n) = 0 from ⟨k.castSucc, by simpa using hk⟩]
        · have hNotEx : ¬ ∃ k : Fin (len + 1), u + (k.val : Fin n) = 0 := fun ⟨k, hk⟩ =>
            if hlt : k.val < len then hPrev ⟨⟨k.val, hlt⟩, hk⟩
            else hCur (by rwa [show k.val = len by have := k.isLt; omega] at hk)
          simp [hCur, hPrev, hNotEx]
  have hGroupArc0 : ∀ a : Fin m,
      let g0 : Fin n := ⟨groupStart p a, by have := groupStart_add_le_lobeLen p a; omega⟩
      gaugeBase (g0 + ((p a : ℕ) : Fin n)) * gaugeBaseInv g0 = 1 := by
    intro a; dsimp only; set g0 : Fin n := ⟨groupStart p a, by have := groupStart_add_le_lobeLen p a; omega⟩
    have hEndVal : (g0 + ((p a : ℕ) : Fin n)).val = groupStart p a + p a := by
      have := groupStart_add_le_lobeLen p a
      rw [fin_val_add_nat_of_lt g0 (p a) (by dsimp [g0]; omega)]
    rw [(hGaugeBaseAt a ⟨p a, Nat.lt_succ_self _⟩ _ hEndVal).1, (hGaugeBaseAt a ⟨0, Nat.succ_pos _⟩ g0 (by simp [g0])).2]
    simp only [Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mul_one, Nat.sub_zero]
    calc conjMat a * (V ^ p a * conjMat a * Uinv ^ p a)
        = (conjMat a * V ^ p a) * conjMat a * Uinv ^ p a := by simp [Matrix.mul_assoc]
      _ = U ^ p a * (conjMat a * conjMat a) * Uinv ^ p a := by rw [← hConjPow a]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hConjSq a, Matrix.mul_one, hPowMulInv U Uinv hUUinv (p a)]
  have hGroupCross : ∀ (a : Fin m) (t : Fin (p a)),
      gaugeBase (groupOmitSite p a t) * V * gaugeBaseInv (groupOmitSite p a t + 1) = U := fun a t => by
    let g := groupOmitSite p a t
    have hB := groupStart_add_le_lobeLen p a; have htLt := t.isLt
    have hSuccVal : (g + 1).val = groupStart p a + (t.val + 1) := by
      rw [Fin.val_add, fin_val_one_of_lt (by omega), Nat.mod_eq_of_lt (by dsimp [g, groupOmitSite]; omega)]
      dsimp [g, groupOmitSite]; omega
    rw [(hGaugeBaseAt a ⟨t.val, by omega⟩ g rfl).1, (hGaugeBaseAt a ⟨t.val + 1, by omega⟩ (g + 1) hSuccVal).2]
    set k := p a - (t.val + 1); rw [show p a - t.val = k + 1 by omega]
    calc (U ^ (k + 1) * conjMat a * Vinv ^ (k + 1)) * V * (V ^ k * conjMat a * Uinv ^ k)
        = U ^ (k + 1) * conjMat a * (Vinv ^ (k + 1) * V ^ (k + 1)) * conjMat a * Uinv ^ k := by rw [pow_succ' V k]; simp [Matrix.mul_assoc]
      _ = U * (U ^ k * Uinv ^ k) := by rw [hPowMulInv Vinv V hVinvV (k + 1), Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (conjMat a), hConjSq a, Matrix.one_mul, pow_succ', Matrix.mul_assoc]
      _ = U := by rw [hPowMulInv U Uinv hUUinv k, Matrix.mul_one]
  -- Define `Dom` (`none ↦ Fin 1`, `some _ ↦ α`) and `mkT`!
  let Dom : DumbbellLeg n n → Type := fun l => match l with | none => Fin 1 | some _ => α
  let : ∀ l, Fintype (Dom l) := fun l => match l with | none => inferInstance | some _ => inferInstance
  let : ∀ l, DecidableEq (Dom l) := fun l => match l with | none => inferInstance | some _ => inferInstance
  let mkT (ML MR : Fin n → Matrix α α K) : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e) :=
    fun e y => match e with
      | Sum.inl i => ML i (y ⟨some (Sum.inl (i + 1)), by by_cases h0 : i = 0 <;> simp [dumbbellInc, h0]⟩)
                          (y ⟨some (Sum.inl i), by by_cases h0 : i = 0 <;> simp [dumbbellInc, h0]⟩)
      | Sum.inr j => MR j (y ⟨some (Sum.inr (j + 1)), by by_cases h0 : j = 0 <;> simp [dumbbellInc, h0]⟩)
                          (y ⟨some (Sum.inr j), by by_cases h0 : j = 0 <;> simp [dumbbellInc, h0]⟩)
  let T₀ := mkT M0 M0; let T₁ := mkT ML1 MR1
  have hSliceEq : ∀ (ML MR : Fin n → Matrix α α K) (isLeft : Bool) (b : Fin 1),
      dumbbellSliceMat (Dom := Dom) (mkT ML MR) isLeft b = (if isLeft then ML else MR) := fun ML MR isLeft b => by
    funext i; ext xOut xIn
    by_cases h0 : i = 0
    · subst h0; cases isLeft <;> simp [dumbbellSliceMat, dumbbellHubSliceMat, mkT, lobeSide, show n ≠ 1 by omega]
    · cases isLeft <;> simp [dumbbellSliceMat, dumbbellNonHubMat, mkT, lobeSide, h0, show n ≠ 1 by omega]
  have hZero1 : (0 : Fin n) + 1 = c1 := Fin.ext (by rw [zero_add, fin_val_one_of_lt (by omega)])
  have hHL0 : HL 0 = 1 := by simp [HL, gaugeBase]
  have hHLinv0 : HLinv 0 = 1 := by simp [HLinv, gaugeBaseInv]
  have hHL1 : HL c1 = 1 := by simp [HL, gaugeBase, c1]
  have hHL2 : HL c2 = 1 := by simp [HL, gaugeBase, c2]
  have hHLinv2 : HLinv c2 = 1 := by simp [HLinv, gaugeBaseInv, c2]
  have h0Ne1 : (0 : Fin n) ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c1] at this
  have h2Ne1 : c2 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
  have hHR0 : HR 0 = 1 := by simp [HR, gaugeBase, h0Ne1]
  have hHRinv0 : HRinv 0 = 1 := by simp [HRinv, gaugeBaseInv, h0Ne1]
  have hHR1 : HR c1 = -1 := by simp [HR]
  have hHR2 : HR c2 = 1 := by simp [HR, gaugeBase, h2Ne1, c2]
  have hHRinv2 : HRinv c2 = 1 := by simp [HRinv, gaugeBaseInv, h2Ne1, c2]
  have hML1_0 : ML1 0 = U := by simp [ML1, hZero1, hHL1, hHLinv0, V]
  have hMR1_0 : MR1 0 = U := by simp [MR1, hZero1, hHR1, hHRinv0, V]
  -- Helper for singleton hub premises `{lobeSide n isLeft 0}`
  have hSingPrem : ∀ isLeft : Bool,
      evalSubTNK (dumbbellInc n n) T₀ {lobeSide n isLeft 0} (boundaryLegs (dumbbellInc n n) {lobeSide n isLeft 0}) =
      evalSubTNK (dumbbellInc n n) T₁ {lobeSide n isLeft 0} (boundaryLegs (dumbbellInc n n) {lobeSide n isLeft 0}) := by
    intro isLeft
    have hInc0 : dumbbellInc n n (lobeSide n isLeft 0) = {none, some (lobeSide n isLeft 0), some (lobeSide n isLeft c1)} := by
      cases isLeft
      · simp only [lobeSide, Bool.false_eq_true, ↓reduceIte, dumbbellInc, hZero1]
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      · simp only [lobeSide, ↓reduceIte, dumbbellInc, hZero1]
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hB : boundaryLegs (dumbbellInc n n) {lobeSide n isLeft 0} = dumbbellInc n n (lobeSide n isLeft 0) := by
      ext l; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, rfl, hl⟩, _⟩ => hl, fun hl => ⟨⟨_, rfl, hl⟩, ?_⟩⟩
      rcases Finset.mem_insert.mp (hInc0 ▸ hl) with rfl | hR
      · refine ⟨lobeSide n (!isLeft) 0, ?_, ?_⟩
        · cases isLeft <;> intro h <;> cases h
        · cases isLeft
          · simp only [Bool.not_false, lobeSide, ↓reduceIte, dumbbellInc, Finset.mem_union, Finset.mem_singleton, true_or]
          · simp only [Bool.not_true, lobeSide, Bool.false_eq_true, ↓reduceIte, dumbbellInc, Finset.mem_union, Finset.mem_singleton, true_or]
      · rcases Finset.mem_insert.mp hR with rfl | h1
        · refine ⟨lobeSide n isLeft (0 - 1), ?_, (dumbbell_sideLeg_mem_inc_iff isLeft 0 _).mpr (Or.inr rfl)⟩
          intro h; have h0 := lobeSide_injective n isLeft h
          have h10 : (1 : Fin n) = 0 := by linear_combination -h0
          have hv := congrArg Fin.val h10; rw [fin_val_one_of_lt (by omega), Fin.val_zero] at hv; omega
        · rw [Finset.mem_singleton.mp h1]
          refine ⟨lobeSide n isLeft c1, fun h => h0Ne1 (lobeSide_injective n isLeft h).symm,
            (dumbbell_sideLeg_mem_inc_iff isLeft c1 _).mpr (Or.inl rfl)⟩
    funext x
    have hS1 : ∀ (T : ∀ e, HNTensorK K Dom (dumbbellInc n n e)),
        evalSubTNK (dumbbellInc n n) T {lobeSide n isLeft 0} (boundaryLegs (dumbbellInc n n) {lobeSide n isLeft 0}) x =
          T (lobeSide n isLeft 0) (fun leg => x ⟨leg.1, by rw [hB]; exact leg.2⟩) := by
      intro T
      unfold evalSubTNK
      have hEmp : ({lobeSide n isLeft 0} : Finset (DumbbellSite n n)).biUnion (dumbbellInc n n) \
          boundaryLegs (dumbbellInc n n) {lobeSide n isLeft 0} = ∅ := by
        rw [hB, Finset.singleton_biUnion, Finset.sdiff_self]
      let w0 : LegAssign Dom (({lobeSide n isLeft 0} : Finset (DumbbellSite n n)).biUnion (dumbbellInc n n) \
          boundaryLegs (dumbbellInc n n) {lobeSide n isLeft 0}) := fun l => absurd (by rw [← hEmp]; exact l.2) (Finset.notMem_empty _)
      rw [Finset.sum_eq_single w0 (fun _ _ hne => absurd (funext fun l => absurd (by rw [← hEmp]; exact l.2) (Finset.notMem_empty _)) hne)
            (fun h => absurd (Finset.mem_univ _) h),
          show (Finset.univ : Finset ↥({lobeSide n isLeft 0} : Finset (DumbbellSite n n))) = {⟨lobeSide n isLeft 0, Finset.mem_singleton_self _⟩} by
            ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact Finset.mem_singleton.mp he,
          Finset.prod_singleton]
      congr 1; funext ⟨l, hl⟩; simp only [hB, hl, ↓reduceDIte]
    rw [hS1 T₀, hS1 T₁]
    cases isLeft
    · change M0 0 _ _ = MR1 0 _ _; rw [hMR1_0]; simp only [M0, ↓reduceIte]
    · change M0 0 _ _ = ML1 0 _ _; rw [hML1_0]; simp only [M0, ↓reduceIte]
  have hTeleM0 := hTele (fun _ => 1) (fun _ => 1) (fun _ => Matrix.mul_one 1) (fun _ => Matrix.mul_one 1) U M0
    (fun i => by dsimp only [M0]; rw [Matrix.one_mul, Matrix.mul_one])
  have hTeleML1 := hTele HL HLinv hGaugeBaseInvMul hGaugeBaseMulInv (-V) ML1 (fun _ => rfl)
  have hTeleMR1 := hTele HR HRinv hHRinvMul hHRmulInv V MR1 (fun _ => rfl)
  -- Unified helper for zero-avoiding arcs (`lobeCompPath` and `groupShortArc`)
  have hAvoidZeroEq : ∀ (isLeft : Bool) (u : Fin n) (len : ℕ) (h1 : 1 ≤ len) (hu : 1 ≤ u.val) (hBound : u.val + len ≤ n),
      cycleChainProd (D := fun _ => α) M0 u len =
      cycleChainProd (D := fun _ => α) (if isLeft then ML1 else MR1) u len →
      let S := (Finset.univ.filter (fun i : Fin n => u.val ≤ i.val ∧ i.val < u.val + len)).image (lobeSide n isLeft)
      evalSubTNK (dumbbellInc n n) T₀ S (boundaryLegs (dumbbellInc n n) S) =
      evalSubTNK (dumbbellInc n n) T₁ S (boundaryLegs (dumbbellInc n n) S) := fun isLeft u len h1 hu hBound hArc => by
    intro S; funext x
    rw [evalSubTNK_lobeArc_avoidZero hn3 T₀ isLeft u len h1 hu hBound M0 (fun i hi => by
          have := congrFun (hSliceEq M0 M0 isLeft 0) i; cases isLeft <;> simpa [dumbbellSliceMat, hi] using this.symm),
        evalSubTNK_lobeArc_avoidZero hn3 T₁ isLeft u len h1 hu hBound (if isLeft then ML1 else MR1) (fun i hi => by
          have := congrFun (hSliceEq ML1 MR1 isLeft 0) i; cases isLeft <;> simpa [dumbbellSliceMat, hi] using this.symm),
        hArc]
  have hCrossEval : ∀ (ML MR : Fin n → Matrix α α K) (j : Fin m) (t : Fin (p j)) (isLeft : Bool)
      (x : LegAssign Dom (boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft))),
      let g := groupOmitSite p j t
      let c2' : Fin n := ⟨2, by have := three_le_lobeLen p; omega⟩
      have hB := (coupledDumbbellPrem_crossing_four_open p j t isLeft).2
      evalSubTNK (dumbbellInc n n) (mkT ML MR) (groupCrossScope p j t isLeft)
          (boundaryLegs (dumbbellInc n n) (groupCrossScope p j t isLeft)) x =
        cycleChainProd (D := fun _ => α) (if isLeft then ML else MR) (g + 1) (n - 1)
          (x ⟨some (lobeSide n isLeft g), by rw [hB]; dsimp only [n, g, c2']; simp⟩)
          (x ⟨some (lobeSide n isLeft (g + 1)), by rw [hB]; dsimp only [n, g, c2']; simp⟩) *
        cycleChainProd (D := fun _ => α) (if isLeft then MR else ML) 0 2
          (x ⟨some (lobeSide n (!isLeft) c2'), by rw [hB]; dsimp only [n, g, c2']; simp⟩)
          (x ⟨some (lobeSide n (!isLeft) 0), by rw [hB]; dsimp only [n, g, c2']; simp⟩) := by
    intro ML MR j t isLeft x
    rw [evalSubTNK_groupCrossScope_factor p (mkT ML MR) j t isLeft x]
    change (∑ b : Fin 1, _) = _
    rw [Fin.sum_univ_one]
    have hCastM : ∀ (P : Matrix α α K = Matrix α α K) (M : Matrix α α K), cast P M = M := fun _ _ => rfl
    have hS1 := hSliceEq ML MR isLeft 0
    have hS2 := hSliceEq ML MR (!isLeft) 0
    change (cast _ (cycleChainProd (D := fun _ => α) (dumbbellSliceMat (Dom := Dom) (mkT ML MR) isLeft 0) (groupOmitSite p j t + 1) (n - 1)) : Matrix α α K) _ _ *
           (cast _ (cycleChainProd (D := fun _ => α) (dumbbellSliceMat (Dom := Dom) (mkT ML MR) (!isLeft) 0) 0 2) : Matrix α α K) _ _ = _
    rw [hCastM, hCastM, hS1, hS2]
    cases isLeft <;> rfl
  refine ⟨Dom, inferInstance, inferInstance, Fintype.card_fin 1, fun _ => hCardα, T₀, T₁, ?_, ?_⟩
  · intro S hS
    simp only [coupledDumbbellPrem, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hS
    rcases hS with (((((rfl | rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, t, rfl⟩) | ⟨j, t, rfl⟩)
    · exact hSingPrem true
    · exact hSingPrem false
    · -- `lobeCompPath n true`
      have h2n : c2 + ((n - 2 : ℕ) : Fin n) = 0 := Fin.ext (by rw [fin_val_add_nat c2 (n - 2) (by omega)]; dsimp [c2]; rw [Nat.add_sub_cancel' (by omega), Nat.mod_self])
      have hNo0 : ¬ ∃ k : Fin (n - 2), c2 + (k.val : Fin n) = 0 := fun ⟨k, hk⟩ => by
        have hv := congrArg Fin.val hk; rw [fin_val_add_nat_of_lt c2 k.val (by dsimp [c2]; have := k.isLt; omega)] at hv; dsimp [c2] at hv; simp at hv
      have hSeq : lobeCompPath n true = (Finset.univ.filter (fun i : Fin n => c2.val ≤ i.val ∧ i.val < c2.val + (n - 2))).image (lobeSide n true) := by
        ext e; simp [lobeCompPath, c2, show ∀ i : Fin n, i.val < 2 + (n - 2) from fun i => by have := i.isLt; omega]
      rw [hSeq]; apply hAvoidZeroEq true c2 (n - 2) (by omega) (by simp [c2]) (by simp [c2]; omega)
      simp only [↓reduceIte]
      rw [hTeleM0 c2 (n - 2) (Nat.sub_le n 2), hTeleML1 c2 (n - 2) (Nat.sub_le n 2)]
      simp only [hNo0, ↓reduceIte, h2n, Matrix.mul_one, hHL0, hHLinv2]
    · -- `lobeCompPath n false`
      have h2n : c2 + ((n - 2 : ℕ) : Fin n) = 0 := Fin.ext (by rw [fin_val_add_nat c2 (n - 2) (by omega)]; dsimp [c2]; rw [Nat.add_sub_cancel' (by omega), Nat.mod_self])
      have hNo0 : ¬ ∃ k : Fin (n - 2), c2 + (k.val : Fin n) = 0 := fun ⟨k, hk⟩ => by
        have hv := congrArg Fin.val hk; rw [fin_val_add_nat_of_lt c2 k.val (by dsimp [c2]; have := k.isLt; omega)] at hv; dsimp [c2] at hv; simp at hv
      have hSeq : lobeCompPath n false = (Finset.univ.filter (fun i : Fin n => c2.val ≤ i.val ∧ i.val < c2.val + (n - 2))).image (lobeSide n false) := by
        ext e; simp [lobeCompPath, c2, show ∀ i : Fin n, i.val < 2 + (n - 2) from fun i => by have := i.isLt; omega]
      rw [hSeq]; apply hAvoidZeroEq false c2 (n - 2) (by omega) (by simp [c2]) (by simp [c2]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hTeleM0 c2 (n - 2) (Nat.sub_le n 2), hTeleMR1 c2 (n - 2) (Nat.sub_le n 2)]
      simp only [hNo0, ↓reduceIte, h2n, Matrix.mul_one, hHR0, hHRinv2]
    · -- `groupShortArc p j true`
      let g0 : Fin n := ⟨groupStart p j, by have := groupStart_add_le_lobeLen p j; omega⟩
      have hpj2 : 2 ≤ p j := if hj : j = ⟨0, by omega⟩ then by rw [hj, hp0] else by have := (hpOdd j hj).2; omega
      have hBnd := groupStart_add_le_lobeLen p j; have hg3 := groupStart_ge_three p j
      have hPjLe : p j ≤ n := by omega
      have hNo0 : ¬ ∃ k : Fin (p j), g0 + (k.val : Fin n) = 0 := fun ⟨k, hk⟩ => by
        have hv := congrArg Fin.val hk; rw [fin_val_add_nat_of_lt g0 k.val (by dsimp [g0]; have := k.isLt; omega)] at hv; dsimp [g0] at hv; simp at hv; omega
      apply hAvoidZeroEq true g0 (p j) (by omega) (by dsimp [g0]; omega) (by dsimp [g0]; omega)
      simp only [↓reduceIte]
      rw [hTeleM0 g0 (p j) hPjLe, hTeleML1 g0 (p j) hPjLe]
      simp only [hNo0, ↓reduceIte, Matrix.mul_one, HL, HLinv]
      exact (hGroupArc0 j).symm
    · -- `groupShortArc p j false`
      let g0 : Fin n := ⟨groupStart p j, by have := groupStart_add_le_lobeLen p j; omega⟩
      have hpj2 : 2 ≤ p j := if hj : j = ⟨0, by omega⟩ then by rw [hj, hp0] else by have := (hpOdd j hj).2; omega
      have hBnd := groupStart_add_le_lobeLen p j; have hg3 := groupStart_ge_three p j
      have hPjLe : p j ≤ n := by omega
      have hNo0 : ¬ ∃ k : Fin (p j), g0 + (k.val : Fin n) = 0 := fun ⟨k, hk⟩ => by
        have hv := congrArg Fin.val hk; rw [fin_val_add_nat_of_lt g0 k.val (by dsimp [g0]; have := k.isLt; omega)] at hv; dsimp [g0] at hv; simp at hv; omega
      have hg0Ne1 : g0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [g0, c1] at this; omega
      have hEndNe1 : g0 + ((p j : ℕ) : Fin n) ≠ c1 := fun h => by
        have hv := congrArg Fin.val h; rw [fin_val_add_nat_of_lt g0 (p j) (by dsimp [g0]; omega)] at hv; simp [g0, c1] at hv; omega
      apply hAvoidZeroEq false g0 (p j) (by omega) (by dsimp [g0]; omega) (by dsimp [g0]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hTeleM0 g0 (p j) hPjLe, hTeleMR1 g0 (p j) hPjLe]
      simp only [hNo0, ↓reduceIte, Matrix.mul_one, HR, HRinv, hg0Ne1, hEndNe1]
      exact (hGroupArc0 j).symm
    · -- `groupCrossScope p j t true`: world 0 gives `U ⊗ U`, world 1 gives `(-U) ⊗ (-U) = U ⊗ U`!
      let g := groupOmitSite p j t
      have hg3 : 3 ≤ g.val := by dsimp [g, groupOmitSite]; have := groupStart_ge_three p j; omega
      have hEnd : (g + 1) + ((n - 1 : ℕ) : Fin n) = g := by
        have hn1 : ((n - 1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = 0 := by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]; simp
        have hn1' : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by simpa using hn1
        linear_combination hn1'
      have hHas0 : ∃ k : Fin (n - 1), (g + 1) + (k.val : Fin n) = 0 := by
        have hLt := (0 - (g + 1)).isLt
        have hNe : (0 - (g + 1)).val ≠ n - 1 := fun h => by
          have h1 : (0 : Fin n) - (g + 1) = ((n - 1 : ℕ) : Fin n) := Fin.ext (by rw [h, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
          have h2 : g = 0 := by linear_combination -h1 - hEnd
          rw [h2, Fin.val_zero] at hg3; omega
        exact ⟨⟨(0 - (g + 1)).val, by omega⟩, by simp⟩
      have h02 : (0 : Fin n) + ((2 : ℕ) : Fin n) = c2 := Fin.ext (by rw [zero_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
      funext x
      rw [hCrossEval M0 M0 j t true x, hCrossEval ML1 MR1 j t true x]
      simp only [↓reduceIte]
      rw [hTeleM0 (g + 1) (n - 1) (Nat.sub_le n 1), hTeleM0 0 2 (by omega),
          hTeleML1 (g + 1) (n - 1) (Nat.sub_le n 1), hTeleMR1 0 2 (by omega)]
      have hNegArc : gaugeBase g * (-V) * gaugeBaseInv (g + 1) = -U := by
        rw [Matrix.mul_neg, Matrix.neg_mul, hGroupCross j t]
      simp only [hHas0, show ∃ k : Fin 2, (0 : Fin n) + (k.val : Fin n) = 0 from ⟨0, by simp⟩,
        ↓reduceIte, hEnd, h02, Matrix.one_mul, Matrix.mul_one, hHR2, hHRinv0, HL, HLinv]
      rw [hNegArc]
      simp only [show V = -U from rfl, Matrix.neg_apply, neg_mul_neg]
    · -- `groupCrossScope p j t false`: world 0 gives `U ⊗ U`, world 1 gives `U ⊗ U`!
      let g := groupOmitSite p j t
      have hg3 : 3 ≤ g.val := by dsimp [g, groupOmitSite]; have := groupStart_ge_three p j; omega
      have hEnd : (g + 1) + ((n - 1 : ℕ) : Fin n) = g := by
        have hn1 : ((n - 1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = 0 := by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]; simp
        have hn1' : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by simpa using hn1
        linear_combination hn1'
      have hHas0 : ∃ k : Fin (n - 1), (g + 1) + (k.val : Fin n) = 0 := by
        have hLt := (0 - (g + 1)).isLt
        have hNe : (0 - (g + 1)).val ≠ n - 1 := fun h => by
          have h1 : (0 : Fin n) - (g + 1) = ((n - 1 : ℕ) : Fin n) := Fin.ext (by rw [h, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
          have h2 : g = 0 := by linear_combination -h1 - hEnd
          rw [h2, Fin.val_zero] at hg3; omega
        exact ⟨⟨(0 - (g + 1)).val, by omega⟩, by simp⟩
      have h02 : (0 : Fin n) + ((2 : ℕ) : Fin n) = c2 := Fin.ext (by rw [zero_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
      have hgNe1 : g ≠ c1 := fun h => by rw [h] at hg3; simp [c1] at hg3
      have hg1Ne1 : g + 1 ≠ c1 := fun h => by
        have hv : (g.val + 1) % n = 1 := by
          have h1 := congrArg Fin.val h
          rw [Fin.val_add, fin_val_one_of_lt (by omega)] at h1
          exact h1
        by_cases hWrap : g.val + 1 < n
        · rw [Nat.mod_eq_of_lt hWrap] at hv; omega
        · have hEqN : g.val + 1 = n := by have := g.isLt; omega
          rw [hEqN, Nat.mod_self] at hv; omega
      funext x
      rw [hCrossEval M0 M0 j t false x, hCrossEval ML1 MR1 j t false x]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hTeleM0 (g + 1) (n - 1) (Nat.sub_le n 1), hTeleM0 0 2 (by omega),
          hTeleMR1 (g + 1) (n - 1) (Nat.sub_le n 1), hTeleML1 0 2 (by omega)]
      simp only [hHas0, show ∃ k : Fin 2, (0 : Fin n) + (k.val : Fin n) = 0 from ⟨0, by simp⟩,
        ↓reduceIte, hEnd, h02, Matrix.one_mul, Matrix.mul_one, hHL2, hHLinv0, HR, HRinv,
        hgNe1, hg1Ne1, show -V = U by simp [V]]
      dsimp only [g]; rw [hGroupCross j t]
  · -- Full target separation: `U.trace ^ 2 ≠ -(U.trace ^ 2)`!
    intro hEq
    have hAt := congrFun hEq emptyLegAssign
    rw [← effectiveLobe_oneTurn_trace_eq_full hn3 T₀ true, ← effectiveLobe_oneTurn_trace_eq_full hn3 T₁ true] at hAt
    have hEffEval : ∀ (ML MR : Fin n → Matrix α α K),
        (cycleOneTurn (D := fun i => Dom (some (lobeSide n true i))) (effectiveLobeMat (Dom := Dom) (mkT ML MR) true) 0).trace =
          (cycleOneTurn (D := fun _ => α) ML 0).trace * (cycleOneTurn (D := fun _ => α) MR 0).trace := fun ML MR => by
      have hOpp : oppositeLobeScalar (Dom := Dom) (mkT ML MR) true (0 : Fin 1) = (cycleOneTurn (D := fun _ => α) MR 0).trace := by
        unfold oppositeLobeScalar; simp [hSliceEq]
      have hEffM : effectiveLobeMat (Dom := Dom) (mkT ML MR) true =
          fun i => if i = 0 then (cycleOneTurn (D := fun _ => α) MR 0).trace • ML 0 else ML i := by
        funext i; dsimp only [effectiveLobeMat]
        have hS := congrFun (hSliceEq ML MR true 0) i
        by_cases h : i = 0
        · subst h; simp only [↓reduceDIte]
          change (∑ b : Fin 1, oppositeLobeScalar (Dom := Dom) (mkT ML MR) true b •
            dumbbellHubSliceMat (Dom := Dom) (mkT ML MR) true b) = _
          rw [Fin.sum_univ_one, hOpp]
          simpa [dumbbellSliceMat] using congrArg ((cycleOneTurn (D := fun _ => α) MR 0).trace • ·) hS
        · simp only [h, ↓reduceDIte]; simpa [dumbbellSliceMat, h] using hS
      rw [hEffM]
      have hScale : ∀ (c : K) (len : ℕ), 1 ≤ len → len ≤ n →
          cycleChainProd (D := fun _ => α) (fun i => if i = 0 then c • ML 0 else ML i) 0 len =
            c • cycleChainProd (D := fun _ => α) ML 0 len := by
        intro c len h1 hle; induction len with
        | zero => omega
        | succ len ih =>
          by_cases h0 : len = 0
          · subst h0; simp [cycleChainProd]
          · have hNe0 : (0 : Fin n) + (len : Fin n) ≠ 0 := fun h => by
              have hv := congrArg Fin.val h
              rw [zero_add, Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; exact h0 hv
            change (if (0 : Fin n) + (len : Fin n) = 0 then c • ML 0 else ML _) * _ = c • (ML _ * _)
            simp only [hNe0, ↓reduceIte, ih (by omega) (by omega), Matrix.mul_smul]
      have hCastM : ∀ (P : Matrix α α K = Matrix α α K) (M : Matrix α α K), cast P M = M := fun _ _ => rfl
      dsimp only [cycleOneTurn]; simp only [hCastM]
      rw [hScale _ n (by omega) le_rfl, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rw [hEffEval M0 M0, hEffEval ML1 MR1] at hAt
    have hHas0 : ∃ k : Fin n, (0 : Fin n) + (k.val : Fin n) = 0 := ⟨0, by simp⟩
    have hOT0 : cycleOneTurn (D := fun _ => α) M0 0 = U := by
      simpa [cycleOneTurn, hHas0] using hTele (fun _ => 1) (fun _ => 1) (fun _ => Matrix.mul_one 1) (fun _ => Matrix.mul_one 1) U M0 (fun i => by simp [M0]) 0 n le_rfl
    have hOTL1 : cycleOneTurn (D := fun _ => α) ML1 0 = U := by
      simpa [cycleOneTurn, hHas0, hHL0, hHLinv0, V] using hTele HL HLinv hGaugeBaseInvMul hGaugeBaseMulInv (-V) ML1 (fun _ => rfl) 0 n le_rfl
    have hOTR1 : cycleOneTurn (D := fun _ => α) MR1 0 = -U := by
      simpa [cycleOneTurn, hHas0, hHR0, hHRinv0, V] using hTele HR HRinv hHRinvMul hHRmulInv V MR1 (fun _ => rfl) 0 n le_rfl
    rw [hOT0, hOTL1, hOTR1, Matrix.trace_neg] at hAt
    have h2u : (2 : K) * (U.trace * U.trace) = 0 := by linear_combination hAt
    exact mul_ne_zero hTrUNe0 hTrUNe0 ((mul_eq_zero.mp h2u).resolve_left (by norm_num))

end CoupledDumbbell

/-! ==========================================================================
## Part 2 — Fixed Two-Triangle (`C₃ — C₃`) Quantifier-Order Distinction (`18c-bridge-ranks.md`)
========================================================================== -/

section FixedTwoTriangle

/-- Fixed 3-premise suite on two triangles `C₃ — C₃` (`dumbbellInc 3 3`):
both singleton hubs `{inl 0}`, `{inr 0}` and the crossing `{inl 0, inl 1, inr 0, inr 1}`. -/
def twoTriangleBridgeSuite : Finset (Finset (DumbbellSite 3 3)) :=
  {{Sum.inl 0}, {Sum.inr 0}, {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}}

/-- Superdiagonal nilpotent Jordan shift `N : Matrix (Fin d) (Fin d) K`. -/
def jordanShift (K : Type) [CommRing K] (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- Explicit inverse of `J = 1 + N`: `J⁻¹ i j = (-1)^(j - i)` for `i ≤ j`, `0` otherwise. -/
def jordanBlockInv (K : Type) [CommRing K] (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  fun i j => if i.val ≤ j.val then (-1 : K) ^ (j.val - i.val) else 0

lemma jordanBlockInv_mul_one_add_shift {K : Type} [CommRing K] (d : ℕ) :
    jordanBlockInv K d * (1 + jordanShift K d) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, jordanShift, jordanBlockInv]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; by_cases hlt : k.val + 1 = i.val
      · simp [show ¬ i.val ≤ k.val by omega]
      · simp [hki, hlt]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]
    by_cases hle : i.val ≤ j.val
    · have hjPos : 0 < j.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
      let prev : Fin d := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hPrevNe : prev ≠ j := fun h => by have := congrArg Fin.val h; dsimp [prev] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({j, prev} : Finset (Fin d)))
            (fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              simp [hk.1, show k.val + 1 ≠ j.val from fun h => hk.2 (Fin.ext (by dsimp [prev]; omega))]),
          Finset.sum_pair hPrevNe.symm]
      have hPrevLe : i.val ≤ prev.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); dsimp [prev]; omega
      simp only [hle, hPrevLe, show prev.val + 1 = j.val by dsimp [prev]; omega, hPrevNe, ↓reduceIte,
        show ¬ j.val + 1 = j.val by omega, add_zero, zero_add, mul_one,
        show j.val - i.val = (prev.val - i.val) + 1 by dsimp [prev]; omega, pow_succ]
      ring
    · refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = j
      · subst hk; simp [hle]
      · by_cases hks : k.val + 1 = j.val
        · simp [hk, show ¬ i.val ≤ k.val by omega]
        · simp [hk, hks]

/-- Any matrix `W` commuting with `jordanShift K d` is upper triangular with constant diagonal `W 0 0`. -/
lemma commute_jordanShift_upper_diag {K : Type} [CommRing K] {d : ℕ}
    (W : Matrix (Fin d) (Fin d) K) (hComm : jordanShift K d * W = W * jordanShift K d) :
    W.IsUpperTriangular ∧ (∀ (i : Fin d) (h0 : 0 < d), W i i = W ⟨0, h0⟩ ⟨0, h0⟩) := by
  have hShift : ∀ (i j : Fin d),
      (if h : i.val + 1 < d then W ⟨i.val + 1, h⟩ j else 0) =
      (if h : 0 < j.val then W i ⟨j.val - 1, by have := j.isLt; omega⟩ else 0) := fun i j => by
    have hE := congrFun (congrFun hComm i) j; simp only [Matrix.mul_apply, jordanShift] at hE
    have hL : (∑ k : Fin d, (if i.val + 1 = k.val then (1 : K) else 0) * W k j) =
        if h : i.val + 1 < d then W ⟨i.val + 1, h⟩ j else 0 := by
      by_cases h : i.val + 1 < d
      · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
        · simp [h]
        · intro k _ hk; simp [show i.val + 1 ≠ k.val from fun heq => hk (Fin.ext heq.symm)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceDIte]; exact Finset.sum_eq_zero fun k _ => by simp [show i.val + 1 ≠ k.val from fun heq => h (heq ▸ k.isLt)]
    have hR : (∑ k : Fin d, W i k * (if k.val + 1 = j.val then (1 : K) else 0)) =
        if h : 0 < j.val then W i ⟨j.val - 1, by have := j.isLt; omega⟩ else 0 := by
      by_cases h : 0 < j.val
      · rw [Finset.sum_eq_single ⟨j.val - 1, by have := j.isLt; omega⟩]
        · simp [h, show j.val - 1 + 1 = j.val by omega]
        · intro k _ hk; simp [show k.val + 1 ≠ j.val from fun heq => hk (Fin.ext (by dsimp; omega))]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceDIte]; exact Finset.sum_eq_zero fun k _ => by simp [show k.val + 1 ≠ j.val by omega]
    rw [← hL, ← hR]; exact hE
  have hUpper : ∀ (jv : ℕ) (hj : jv < d) (i : Fin d), jv < i.val → W i ⟨jv, hj⟩ = 0 := by
    intro jv; induction jv with
    | zero =>
      intro hj i hi
      have h0 := hShift ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨0, hj⟩
      simp only [show i.val - 1 + 1 < d by have := i.isLt; omega, ↓reduceDIte, show ¬ (0 : ℕ) < 0 by omega] at h0
      rwa [show (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin d) = i from Fin.ext (by simp; omega)] at h0
    | succ jv ih =>
      intro hj i hi
      have h1 := hShift ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨jv + 1, hj⟩
      simp only [show i.val - 1 + 1 < d by have := i.isLt; omega, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel] at h1
      rw [show (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin d) = i from Fin.ext (by simp; omega)] at h1
      rw [h1]; exact ih (by omega) ⟨i.val - 1, by have := i.isLt; omega⟩ (by simp; omega)
  have hDiag : ∀ (iv : ℕ) (hi : iv < d) (h0 : 0 < d), W ⟨iv, hi⟩ ⟨iv, hi⟩ = W ⟨0, h0⟩ ⟨0, h0⟩ := by
    intro iv; induction iv with
    | zero => intro _ _; rfl
    | succ iv ih =>
      intro hi h0
      have h1 := hShift ⟨iv, by omega⟩ ⟨iv + 1, hi⟩
      simp only [hi, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel] at h1
      rw [h1]; exact ih (by omega) h0
  exact ⟨fun i j hlt => hUpper j.val j.isLt i hlt, fun i h0 => hDiag i.val i.isLt h0⟩

private lemma dumbbell33_bdry_singL :
    boundaryLegs (dumbbellInc 3 3) {Sum.inl 0} = {none, some (Sum.inl 0), some (Sum.inl 1)} := by decide

private lemma dumbbell33_bdry_singR :
    boundaryLegs (dumbbellInc 3 3) {Sum.inr 0} = {none, some (Sum.inr 0), some (Sum.inr 1)} := by decide

private lemma dumbbell33_int_singL :
    ({Sum.inl 0} : Finset (DumbbellSite 3 3)).biUnion (dumbbellInc 3 3) \
      boundaryLegs (dumbbellInc 3 3) {Sum.inl 0} = ∅ := by decide

private lemma dumbbell33_int_singR :
    ({Sum.inr 0} : Finset (DumbbellSite 3 3)).biUnion (dumbbellInc 3 3) \
      boundaryLegs (dumbbellInc 3 3) {Sum.inr 0} = ∅ := by decide

private lemma dumbbell33_bdry_cross :
    boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} =
      {some (Sum.inl 0), some (Sum.inl 2), some (Sum.inr 0), some (Sum.inr 2)} := by decide

private lemma dumbbell33_int_cross :
    ({Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} : Finset (DumbbellSite 3 3)).biUnion (dumbbellInc 3 3) \
      boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} =
      {none, some (Sum.inl 1), some (Sum.inr 1)} := by decide

private lemma dumbbell33_all_mem (l : DumbbellLeg 3 3) :
    l ∈ (Finset.univ : Finset (DumbbellSite 3 3)).biUnion (dumbbellInc 3 3) \ ∅ := by
  cases l with
  | none => decide
  | some a => cases a with | inl k => fin_cases k <;> decide | inr k => fin_cases k <;> decide

private def dom33 (d : ℕ) : DumbbellLeg 3 3 → Type
  | none => Fin 1
  | some (Sum.inl ⟨0, _⟩) => Fin 1
  | some (Sum.inl ⟨1, _⟩) => Fin d
  | some (Sum.inl ⟨2, _⟩) => Fin d
  | some (Sum.inr ⟨0, _⟩) => Fin 1
  | some (Sum.inr ⟨1, _⟩) => Fin d
  | some (Sum.inr ⟨2, _⟩) => Fin d

private instance instFintypeDom33 (d : ℕ) : ∀ l, Fintype (dom33 d l)
  | none => inferInstanceAs (Fintype (Fin 1))
  | some (Sum.inl ⟨0, _⟩) => inferInstanceAs (Fintype (Fin 1))
  | some (Sum.inl ⟨1, _⟩) => inferInstanceAs (Fintype (Fin d))
  | some (Sum.inl ⟨2, _⟩) => inferInstanceAs (Fintype (Fin d))
  | some (Sum.inr ⟨0, _⟩) => inferInstanceAs (Fintype (Fin 1))
  | some (Sum.inr ⟨1, _⟩) => inferInstanceAs (Fintype (Fin d))
  | some (Sum.inr ⟨2, _⟩) => inferInstanceAs (Fintype (Fin d))

private instance instDecidableEqDom33 (d : ℕ) : ∀ l, DecidableEq (dom33 d l)
  | none => inferInstanceAs (DecidableEq (Fin 1))
  | some (Sum.inl ⟨0, _⟩) => inferInstanceAs (DecidableEq (Fin 1))
  | some (Sum.inl ⟨1, _⟩) => inferInstanceAs (DecidableEq (Fin d))
  | some (Sum.inl ⟨2, _⟩) => inferInstanceAs (DecidableEq (Fin d))
  | some (Sum.inr ⟨0, _⟩) => inferInstanceAs (DecidableEq (Fin 1))
  | some (Sum.inr ⟨1, _⟩) => inferInstanceAs (DecidableEq (Fin d))
  | some (Sum.inr ⟨2, _⟩) => inferInstanceAs (DecidableEq (Fin d))

private def eL33 (d : ℕ) : LeftRootDom (dom33 d) ≃ Fin d :=
  { toFun := fun x => x ⟨some (Sum.inl 1), by decide⟩
    invFun := fun i leg => match leg with
      | ⟨some (Sum.inl 0), _⟩ => (0 : Fin 1)
      | ⟨some (Sum.inl 1), _⟩ => i
      | ⟨some (Sum.inl 2), hl⟩ => absurd hl (by decide)
      | ⟨none, hl⟩ => absurd hl (by decide)
      | ⟨some (Sum.inr 0), hl⟩ => absurd hl (by decide)
      | ⟨some (Sum.inr 1), hl⟩ => absurd hl (by decide)
      | ⟨some (Sum.inr 2), hl⟩ => absurd hl (by decide)
    left_inv := fun x => funext fun ⟨l, hl⟩ => by
      cases l with | none => exact absurd hl (by decide) | some a => cases a with
        | inl k => fin_cases k; exact (Fin.eq_zero _).symm; rfl; exact absurd hl (by decide)
        | inr k => fin_cases k <;> exact absurd hl (by decide)
    right_inv := fun _ => rfl }

private def eR33 (d : ℕ) : RightRootDom (dom33 d) ≃ Fin d :=
  { toFun := fun x => x ⟨some (Sum.inr 1), by decide⟩
    invFun := fun j leg => match leg with
      | ⟨some (Sum.inr 0), _⟩ => (0 : Fin 1)
      | ⟨some (Sum.inr 1), _⟩ => j
      | ⟨some (Sum.inr 2), hl⟩ => absurd hl (by decide)
      | ⟨none, hl⟩ => absurd hl (by decide)
      | ⟨some (Sum.inl 0), hl⟩ => absurd hl (by decide)
      | ⟨some (Sum.inl 1), hl⟩ => absurd hl (by decide)
      | ⟨some (Sum.inl 2), hl⟩ => absurd hl (by decide)
    left_inv := fun x => funext fun ⟨l, hl⟩ => by
      cases l with | none => exact absurd hl (by decide) | some a => cases a with
        | inr k => fin_cases k; exact (Fin.eq_zero _).symm; rfl; exact absurd hl (by decide)
        | inl k => fin_cases k <;> exact absurd hl (by decide)
    right_inv := fun _ => rfl }

private lemma twoTri_hRootL {K : Type} [Field K] {d : ℕ} {BNew : Type} [Fintype BNew]
    (l : BNew → LeftRootDom (dom33 d) → K) (p : Fin d)
    (y : LegAssign (replaceBridgeDom (dom33 d) BNew) (dumbbellInc 3 3 (Sum.inl 0)))
    (hp : y ⟨some (Sum.inl 1), by decide⟩ = p) :
    mkBridgeRootTensor (Sum.inl 0) (by decide) l y = l (y ⟨none, by decide⟩) ((eL33 d).symm p) := by
  dsimp only [mkBridgeRootTensor]; congr 1; funext ⟨lv, hlv⟩
  cases lv with
  | none => exact absurd hlv (by decide)
  | some a => cases a with
    | inl k => fin_cases k; exact Fin.eq_zero _; exact hp; exact absurd hlv (by decide)
    | inr k => fin_cases k <;> exact absurd hlv (by decide)

private lemma twoTri_hRootR {K : Type} [Field K] {d : ℕ} {BNew : Type} [Fintype BNew]
    (r : BNew → RightRootDom (dom33 d) → K) (q : Fin d)
    (y : LegAssign (replaceBridgeDom (dom33 d) BNew) (dumbbellInc 3 3 (Sum.inr 0)))
    (hq : y ⟨some (Sum.inr 1), by decide⟩ = q) :
    mkBridgeRootTensor (Sum.inr 0) (by decide) r y = r (y ⟨none, by decide⟩) ((eR33 d).symm q) := by
  dsimp only [mkBridgeRootTensor]; congr 1; funext ⟨lv, hlv⟩
  cases lv with
  | none => exact absurd hlv (by decide)
  | some a => cases a with
    | inr k => fin_cases k; exact Fin.eq_zero _; exact hq; exact absurd hlv (by decide)
    | inl k => fin_cases k <;> exact absurd hlv (by decide)

private lemma twoTri_hEvalCross {K : Type} [Field K] {d : ℕ} {BNew : Type} [Fintype BNew]
    (Tbase : ∀ e : DumbbellSite 3 3, HNTensorK K (dom33 d) (dumbbellInc 3 3 e))
    (ML MR : Matrix (Fin d) (Fin d) K)
    (hL : Tbase (Sum.inl 1) = fun y => ML (y ⟨some (Sum.inl 2), by decide⟩) (y ⟨some (Sum.inl 1), by decide⟩))
    (hR : Tbase (Sum.inr 1) = fun y => MR (y ⟨some (Sum.inr 2), by decide⟩) (y ⟨some (Sum.inr 1), by decide⟩))
    (l : BNew → LeftRootDom (dom33 d) → K) (r : BNew → RightRootDom (dom33 d) → K)
    (x : LegAssign (replaceBridgeDom (dom33 d) BNew) (boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1})) :
    evalSubTNK (dumbbellInc 3 3) (mkDumbbellWithBridge Tbase l r) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}
      (boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}) x =
    (ML * (∑ t : BNew, outerVec (fun p => l t ((eL33 d).symm p)) (fun q => r t ((eR33 d).symm q))) * MR.transpose)
      (x ⟨some (Sum.inl 2), dumbbell33_bdry_cross ▸ by decide⟩) (x ⟨some (Sum.inr 2), dumbbell33_bdry_cross ▸ by decide⟩) := by
  have hCrossB := dumbbell33_bdry_cross
  let S : Finset (DumbbellSite 3 3) := {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}
  let IntW := S.biUnion (dumbbellInc 3 3) \ boundaryLegs (dumbbellInc 3 3) S
  have hIntEq : IntW = {none, some (Sum.inl 1), some (Sum.inr 1)} := dumbbell33_int_cross
  let eW : (BNew × Fin d × Fin d) ≃ LegAssign (replaceBridgeDom (dom33 d) BNew) IntW :=
    { toFun := fun ⟨b, p, q⟩ leg => match leg with
        | ⟨none, _⟩ => b
        | ⟨some (Sum.inl 1), _⟩ => p
        | ⟨some (Sum.inr 1), _⟩ => q
        | ⟨some (Sum.inl 0), hlv⟩ => absurd (hIntEq ▸ hlv) (by decide)
        | ⟨some (Sum.inl 2), hlv⟩ => absurd (hIntEq ▸ hlv) (by decide)
        | ⟨some (Sum.inr 0), hlv⟩ => absurd (hIntEq ▸ hlv) (by decide)
        | ⟨some (Sum.inr 2), hlv⟩ => absurd (hIntEq ▸ hlv) (by decide)
      invFun := fun w => (w ⟨none, hIntEq ▸ by decide⟩, w ⟨some (Sum.inl 1), hIntEq ▸ by decide⟩, w ⟨some (Sum.inr 1), hIntEq ▸ by decide⟩)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        cases lv with | none => rfl | some a => cases a with
          | inl k => fin_cases k; exact absurd (hIntEq ▸ hlv) (by decide); rfl; exact absurd (hIntEq ▸ hlv) (by decide)
          | inr k => fin_cases k; exact absurd (hIntEq ▸ hlv) (by decide); rfl; exact absurd (hIntEq ▸ hlv) (by decide) }
  let eS : Fin 4 ≃ ↥S :=
    { toFun := fun k => match k with | 0 => ⟨Sum.inl 0, by decide⟩ | 1 => ⟨Sum.inl 1, by decide⟩ | 2 => ⟨Sum.inr 0, by decide⟩ | 3 => ⟨Sum.inr 1, by decide⟩
      invFun := fun e => match e with | ⟨Sum.inl 0, _⟩ => 0 | ⟨Sum.inl 1, _⟩ => 1 | ⟨Sum.inr 0, _⟩ => 2 | ⟨Sum.inr 1, _⟩ => 3 | ⟨Sum.inl 2, h⟩ => absurd h (by decide) | ⟨Sum.inr 2, h⟩ => absurd h (by decide)
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        cases e with
        | inl k => fin_cases k <;> (first | rfl | exact absurd he (by decide))
        | inr k => fin_cases k <;> (first | rfl | exact absurd he (by decide)) }
  unfold evalSubTNK; change (∑ w : LegAssign (replaceBridgeDom (dom33 d) BNew) IntW, _) = _
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  let aL : Fin d := x ⟨some (Sum.inl 2), hCrossB ▸ by decide⟩
  let aR : Fin d := x ⟨some (Sum.inr 2), hCrossB ▸ by decide⟩
  have hRHS : (ML * (∑ t : BNew, outerVec (fun p => l t ((eL33 d).symm p)) (fun q => r t ((eR33 d).symm q))) * MR.transpose) aL aR =
      ∑ t : BNew, ∑ p : Fin d, ∑ q : Fin d,
        l t ((eL33 d).symm p) * ML aL p * (r t ((eR33 d).symm q) * MR aR q) := by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.transpose_apply, outerVec]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    trans ∑ q : Fin d, ∑ t : BNew, ∑ p : Fin d, ML aL p * (l t ((eL33 d).symm p) * r t ((eR33 d).symm q)) * MR aR q
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change _ = (ML * (∑ t : BNew, outerVec (fun p => l t ((eL33 d).symm p)) (fun q => r t ((eR33 d).symm q))) * MR.transpose) aL aR
  rw [hRHS]; refine Finset.sum_congr rfl fun t _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← Equiv.prod_comp eS, Fin.prod_univ_four]
  have hMNone : (none : DumbbellLeg 3 3) ∉ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} := by rw [hCrossB]; decide
  have hMInl1 : (some (Sum.inl 1) : DumbbellLeg 3 3) ∉ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} := by rw [hCrossB]; decide
  have hMInl2 : (some (Sum.inl 2) : DumbbellLeg 3 3) ∈ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} := by rw [hCrossB]; decide
  have hMInr1 : (some (Sum.inr 1) : DumbbellLeg 3 3) ∉ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} := by rw [hCrossB]; decide
  have hMInr2 : (some (Sum.inr 2) : DumbbellLeg 3 3) ∈ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} := by rw [hCrossB]; decide
  dsimp only [eS, Equiv.coe_fn_mk, mkDumbbellWithBridge]
  simp only [↓reduceDIte, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  rw [twoTri_hRootL l p _ (by simp only [hMInl1, ↓reduceDIte]; rfl),
      twoTri_hRootR r q _ (by simp only [hMInr1, ↓reduceDIte]; rfl)]
  dsimp only [keepDumbbellNonRoot]
  simp only [hL, hR, hMNone, hMInl1, hMInl2, hMInr1, hMInr2, ↓reduceDIte, eW, Equiv.coe_fn_mk]
  dsimp only [aL, aR]; ring

/-- **HEADLINE THEOREM 1C (`twoTriangleDumbbell_fixedSurrounding_forces_bridgeRank_d`, `18c-bridge-ranks.md`):**
On `twoTriangleBridgeSuite` (`C₃ — C₃`), over **EVERY** field `K` and for **EVERY** `d ≥ 1`, there
exist fixed surrounding lobe tensors `(T₀, T₁)` forcing EVERY separating bridge to have width `≥ d`,
with exact bridge width `d` attained! -/
theorem twoTriangleDumbbell_fixedSurrounding_forces_bridgeRank_d (K : Type) [Field K]
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ (Dom : DumbbellLeg 3 3 → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
      (T₀ T₁ : ∀ e : DumbbellSite 3 3, HNTensorK K Dom (dumbbellInc 3 3 e)),
      (∀ (BNew : Type) [Fintype BNew]
        (l₀ l₁ : BNew → LeftRootDom Dom → K) (r₀ r₁ : BNew → RightRootDom Dom → K),
        BridgeSeparates twoTriangleBridgeSuite T₀ T₁ BNew l₀ l₁ r₀ r₁ →
        d ≤ Fintype.card BNew) ∧
      (∃ (l : Fin d → LeftRootDom Dom → K) (r : Fin d → RightRootDom Dom → K),
        BridgeSeparates twoTriangleBridgeSuite T₀ T₁ (Fin d) l l r r) := by
  let Dom := dom33 d
  let J : Matrix (Fin d) (Fin d) K := 1 + jordanShift K d
  let Jinv : Matrix (Fin d) (Fin d) K := jordanBlockInv K d
  have hJinvJ : Jinv * J = 1 := jordanBlockInv_mul_one_add_shift d
  let z0 : Fin d := ⟨0, by omega⟩
  let T₀ : ∀ e : DumbbellSite 3 3, HNTensorK K Dom (dumbbellInc 3 3 e)
    | Sum.inl 0 => fun _ => 0
    | Sum.inl 1 => fun y => J (y ⟨some (Sum.inl 2), by decide⟩) (y ⟨some (Sum.inl 1), by decide⟩)
    | Sum.inl 2 => fun y => Jinv z0 (y ⟨some (Sum.inl 2), by decide⟩)
    | Sum.inr 0 => fun _ => 0
    | Sum.inr 1 => fun y => (1 : Matrix (Fin d) (Fin d) K) (y ⟨some (Sum.inr 2), by decide⟩) (y ⟨some (Sum.inr 1), by decide⟩)
    | Sum.inr 2 => fun y => if (y ⟨some (Sum.inr 2), by decide⟩ : Fin d) = z0 then 1 else 0
  let T₁ : ∀ e : DumbbellSite 3 3, HNTensorK K Dom (dumbbellInc 3 3 e)
    | Sum.inl 0 => fun _ => 0
    | Sum.inl 1 => fun y => (1 : Matrix (Fin d) (Fin d) K) (y ⟨some (Sum.inl 2), by decide⟩) (y ⟨some (Sum.inl 1), by decide⟩)
    | Sum.inl 2 => fun _ => 0
    | Sum.inr 0 => fun _ => 0
    | Sum.inr 1 => fun y => J.transpose (y ⟨some (Sum.inr 2), by decide⟩) (y ⟨some (Sum.inr 1), by decide⟩)
    | Sum.inr 2 => fun _ => 0
  let eL : LeftRootDom Dom ≃ Fin d := eL33 d
  let eR : RightRootDom Dom ≃ Fin d := eR33 d
  have hCrossB := dumbbell33_bdry_cross
  have hSingLB := dumbbell33_bdry_singL
  have hSingRB := dumbbell33_bdry_singR
  have hEvalSingL : ∀ {BNew : Type} [Fintype BNew]
      (Tbase : ∀ e : DumbbellSite 3 3, HNTensorK K Dom (dumbbellInc 3 3 e))
      (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K) x,
      evalSubTNK (dumbbellInc 3 3) (mkDumbbellWithBridge Tbase l r) {Sum.inl 0}
        (boundaryLegs (dumbbellInc 3 3) {Sum.inl 0}) x =
        l (x ⟨none, hSingLB ▸ by decide⟩) (eL.symm (x ⟨some (Sum.inl 1), hSingLB ▸ by decide⟩)) := by
    intro BNew _ Tbase l r x
    have hEmp := dumbbell33_int_singL
    unfold evalSubTNK
    let w0 : LegAssign (replaceBridgeDom Dom BNew) (({Sum.inl 0} : Finset (DumbbellSite 3 3)).biUnion (dumbbellInc 3 3) \ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0}) :=
      fun leg => absurd (by rw [← hEmp]; exact leg.2) (Finset.notMem_empty _)
    rw [Finset.sum_eq_single w0 (fun _ _ hne => absurd (funext fun leg => absurd (by rw [← hEmp]; exact leg.2) (Finset.notMem_empty _)) hne) (fun h => absurd (Finset.mem_univ _) h),
        show (Finset.univ : Finset ↥({Sum.inl 0} : Finset (DumbbellSite 3 3))) = {⟨Sum.inl 0, by decide⟩} by
          ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact Finset.mem_singleton.mp he,
        Finset.prod_singleton]
    simp only [mkDumbbellWithBridge, ↓reduceDIte, mkBridgeRootTensor]
    have hN : (none : DumbbellLeg 3 3) ∈ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0} := hSingLB ▸ by decide
    have hL1 : (some (Sum.inl 1) : DumbbellLeg 3 3) ∈ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0} := hSingLB ▸ by decide
    simp only [hN, ↓reduceDIte]; congr 1
    funext ⟨lv, hlv⟩; cases lv with | none => exact absurd hlv (by decide) | some a => cases a with
      | inl k =>
        fin_cases k
        · exact Fin.eq_zero _
        · change (if h : (some (Sum.inl 1) : DumbbellLeg 3 3) ∈ boundaryLegs (dumbbellInc 3 3) {Sum.inl 0} then x ⟨some (Sum.inl 1), h⟩ else _) = _
          simp only [hL1, ↓reduceDIte]; rfl
        · exact absurd hlv (by decide)
      | inr k => fin_cases k <;> exact absurd hlv (by decide)
  have hEvalSingR : ∀ {BNew : Type} [Fintype BNew]
      (Tbase : ∀ e : DumbbellSite 3 3, HNTensorK K Dom (dumbbellInc 3 3 e))
      (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K) x,
      evalSubTNK (dumbbellInc 3 3) (mkDumbbellWithBridge Tbase l r) {Sum.inr 0}
        (boundaryLegs (dumbbellInc 3 3) {Sum.inr 0}) x =
        r (x ⟨none, hSingRB ▸ by decide⟩) (eR.symm (x ⟨some (Sum.inr 1), hSingRB ▸ by decide⟩)) := by
    intro BNew _ Tbase l r x
    have hEmp := dumbbell33_int_singR
    unfold evalSubTNK
    let w0 : LegAssign (replaceBridgeDom Dom BNew) (({Sum.inr 0} : Finset (DumbbellSite 3 3)).biUnion (dumbbellInc 3 3) \ boundaryLegs (dumbbellInc 3 3) {Sum.inr 0}) :=
      fun leg => absurd (by rw [← hEmp]; exact leg.2) (Finset.notMem_empty _)
    rw [Finset.sum_eq_single w0 (fun _ _ hne => absurd (funext fun leg => absurd (by rw [← hEmp]; exact leg.2) (Finset.notMem_empty _)) hne) (fun h => absurd (Finset.mem_univ _) h),
        show (Finset.univ : Finset ↥({Sum.inr 0} : Finset (DumbbellSite 3 3))) = {⟨Sum.inr 0, by decide⟩} by
          ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact Finset.mem_singleton.mp he,
        Finset.prod_singleton]
    simp only [mkDumbbellWithBridge, reduceCtorEq, ↓reduceDIte, mkBridgeRootTensor]
    have hN : (none : DumbbellLeg 3 3) ∈ boundaryLegs (dumbbellInc 3 3) {Sum.inr 0} := hSingRB ▸ by decide
    have hR1 : (some (Sum.inr 1) : DumbbellLeg 3 3) ∈ boundaryLegs (dumbbellInc 3 3) {Sum.inr 0} := hSingRB ▸ by decide
    simp only [hN, ↓reduceDIte]; congr 1
    funext ⟨lv, hlv⟩; cases lv with | none => exact absurd hlv (by decide) | some a => cases a with
      | inr k =>
        fin_cases k
        · exact Fin.eq_zero _
        · change (if h : (some (Sum.inr 1) : DumbbellLeg 3 3) ∈ boundaryLegs (dumbbellInc 3 3) {Sum.inr 0} then x ⟨some (Sum.inr 1), h⟩ else _) = _
          simp only [hR1, ↓reduceDIte]; rfl
        · exact absurd hlv (by decide)
      | inl k => fin_cases k <;> exact absurd hlv (by decide)
  have hEvalCross := @twoTri_hEvalCross K _ d
  have hEvalFull0 : ∀ {BNew : Type} [Fintype BNew] (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K),
      evalFullTNK (dumbbellInc 3 3) (mkDumbbellWithBridge T₀ l r) ∅ emptyLegAssign =
        (∑ t : BNew, outerVec (fun p => l t (eL.symm p)) (fun q => r t (eR.symm q))) z0 z0 := by
    intro BNew _ l r
    let All := (Finset.univ : Finset (DumbbellSite 3 3)).biUnion (dumbbellInc 3 3) \ ∅
    let eW : (BNew × Fin d × Fin d × Fin d × Fin d) ≃ LegAssign (replaceBridgeDom Dom BNew) All :=
      { toFun := fun ⟨b, p, i, q, j⟩ leg => match leg with
          | ⟨none, _⟩ => b | ⟨some (Sum.inl 0), _⟩ => (0 : Fin 1) | ⟨some (Sum.inl 1), _⟩ => p | ⟨some (Sum.inl 2), _⟩ => i
          | ⟨some (Sum.inr 0), _⟩ => (0 : Fin 1) | ⟨some (Sum.inr 1), _⟩ => q | ⟨some (Sum.inr 2), _⟩ => j
        invFun := fun w => (w ⟨none, dumbbell33_all_mem _⟩, w ⟨some (Sum.inl 1), dumbbell33_all_mem _⟩,
          w ⟨some (Sum.inl 2), dumbbell33_all_mem _⟩, w ⟨some (Sum.inr 1), dumbbell33_all_mem _⟩,
          w ⟨some (Sum.inr 2), dumbbell33_all_mem _⟩)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun w => funext fun ⟨lv, _⟩ => by cases lv with | none => rfl | some a => cases a with | inl k => fin_cases k; exact (Fin.eq_zero _).symm; rfl; rfl | inr k => fin_cases k; exact (Fin.eq_zero _).symm; rfl; rfl }
    let eS : Fin 6 ≃ ↥(Finset.univ : Finset (DumbbellSite 3 3)) :=
      { toFun := fun k => match k with | 0 => ⟨Sum.inl 0, Finset.mem_univ _⟩ | 1 => ⟨Sum.inl 1, Finset.mem_univ _⟩ | 2 => ⟨Sum.inl 2, Finset.mem_univ _⟩ | 3 => ⟨Sum.inr 0, Finset.mem_univ _⟩ | 4 => ⟨Sum.inr 1, Finset.mem_univ _⟩ | 5 => ⟨Sum.inr 2, Finset.mem_univ _⟩
        invFun := fun e => match e.1 with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inr 0 => 3 | Sum.inr 1 => 4 | Sum.inr 2 => 5
        left_inv := fun k => by fin_cases k <;> rfl
        right_inv := fun ⟨e, _⟩ => by cases e with | inl k => fin_cases k <;> rfl | inr k => fin_cases k <;> rfl }
    unfold evalFullTNK evalSubTNK; change (∑ w : LegAssign (replaceBridgeDom Dom BNew) All, _) = _
    rw [← Equiv.sum_comp eW]; simp only [Fintype.sum_prod_type, Matrix.sum_apply, outerVec]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hTerm : ∀ p i q j, (∏ e : ↥(Finset.univ : Finset (DumbbellSite 3 3)), mkDumbbellWithBridge T₀ l r e.1
        (fun leg => if h : leg.1 ∈ (∅ : Finset (DumbbellLeg 3 3)) then emptyLegAssign ⟨leg.1, h⟩
          else eW (t, p, i, q, j) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)) =
        (Jinv z0 i * J i p) * l t (eL.symm p) * r t (eR.symm q) * ((if j = q then (1 : K) else 0) * (if j = z0 then 1 else 0)) := fun p i q j => by
      rw [← Equiv.prod_comp eS, Fin.prod_univ_six]
      dsimp only [eS, Equiv.coe_fn_mk, mkDumbbellWithBridge]
      simp only [↓reduceDIte, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.one_eq_zero_iff, Fin.reduceEq,
        Nat.reduceEqDiff]
      rw [twoTri_hRootL l p _ (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl),
          twoTri_hRootR r q _ (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)]
      have h1jq : (1 : Matrix (Fin d) (Fin d) K) j q = if j = q then 1 else 0 := Matrix.one_apply
      simp only [keepDumbbellNonRoot, T₀, Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      rw [show (1 : Matrix (Fin d) (Fin d) K) _ _ = if j = q then 1 else 0 from h1jq]
      by_cases hjq : j = q
      · subst hjq; by_cases hjz : j = z0
        · subst hjz; dsimp only [Dom, dom33]; simp [eL, eR]; exact Or.inl (by ring)
        · simp [hjz, eL, eR]; exact fun h => absurd h hjz
      · by_cases hjz : j = z0
        · subst hjz; simp [hjq, eL, eR]
        · simp [hjq, hjz, eL, eR]
    simp_rw [hTerm]
    trans ∑ p : Fin d, ((∑ i : Fin d, Jinv z0 i * J i p) * l t (eL.symm p)) *
        (∑ q : Fin d, r t (eR.symm q) * ∑ j : Fin d, (if j = q then (1 : K) else 0) * (if j = z0 then 1 else 0))
    · refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · have hId : ∀ p, (∑ i : Fin d, Jinv z0 i * J i p) = if z0 = p then 1 else 0 := fun p => by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJinvJ z0) p
      have hRs : (∑ q : Fin d, r t (eR.symm q) * ∑ j : Fin d, (if j = q then (1 : K) else 0) * (if j = z0 then 1 else 0)) = r t (eR.symm z0) := by
        rw [Finset.sum_eq_single z0]
        · rw [Finset.sum_eq_single z0] <;> simp
        · intro q _ hq; rw [Finset.sum_eq_zero (fun j _ => by by_cases hj : j = z0; subst hj; simp [hq.symm]; simp [hj]), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hId, hRs]
      rw [Finset.sum_eq_single z0]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hEvalFull1 : ∀ {BNew : Type} [Fintype BNew] (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K),
      evalFullTNK (dumbbellInc 3 3) (mkDumbbellWithBridge T₁ l r) ∅ emptyLegAssign = 0 := fun _ _ => by
    unfold evalFullTNK evalSubTNK
    exact Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero (Finset.mem_univ ⟨Sum.inl 2, Finset.mem_univ _⟩) (by simp [mkDumbbellWithBridge, keepDumbbellNonRoot, T₁])
  refine ⟨Dom, inferInstance, inferInstance, T₀, T₁, ?_, ?_⟩
  · intro BNew _ l₀ l₁ r₀ r₁ ⟨hPrem, hGap⟩
    have hlEq : ∀ b i, l₀ b (eL.symm i) = l₁ b (eL.symm i) := fun b i => by
      let x : LegAssign (replaceBridgeDom Dom BNew) (boundaryLegs (dumbbellInc 3 3) {Sum.inl 0}) := fun leg =>
        match leg with
        | ⟨none, _⟩ => b
        | ⟨some (Sum.inl 0), _⟩ => (0 : Fin 1)
        | ⟨some (Sum.inl 1), _⟩ => i
        | ⟨some (Sum.inl 2), hlv⟩ => absurd (hSingLB ▸ hlv) (by decide)
        | ⟨some (Sum.inr 0), hlv⟩ => absurd (hSingLB ▸ hlv) (by decide)
        | ⟨some (Sum.inr 1), hlv⟩ => absurd (hSingLB ▸ hlv) (by decide)
        | ⟨some (Sum.inr 2), hlv⟩ => absurd (hSingLB ▸ hlv) (by decide)
      have h := congrFun (hPrem {Sum.inl 0} (by decide)) x; rwa [hEvalSingL, hEvalSingL] at h
    have hrEq : ∀ b j, r₀ b (eR.symm j) = r₁ b (eR.symm j) := fun b j => by
      let x : LegAssign (replaceBridgeDom Dom BNew) (boundaryLegs (dumbbellInc 3 3) {Sum.inr 0}) := fun leg =>
        match leg with
        | ⟨none, _⟩ => b
        | ⟨some (Sum.inr 0), _⟩ => (0 : Fin 1)
        | ⟨some (Sum.inr 1), _⟩ => j
        | ⟨some (Sum.inr 2), hlv⟩ => absurd (hSingRB ▸ hlv) (by decide)
        | ⟨some (Sum.inl 0), hlv⟩ => absurd (hSingRB ▸ hlv) (by decide)
        | ⟨some (Sum.inl 1), hlv⟩ => absurd (hSingRB ▸ hlv) (by decide)
        | ⟨some (Sum.inl 2), hlv⟩ => absurd (hSingRB ▸ hlv) (by decide)
      have h := congrFun (hPrem {Sum.inr 0} (by decide)) x; rwa [hEvalSingR, hEvalSingR] at h
    let W : Matrix (Fin d) (Fin d) K := ∑ t : BNew, outerVec (fun p => l₀ t (eL.symm p)) (fun q => r₀ t (eR.symm q))
    have hJW : J * W = W * J := by
      ext i j
      let x : LegAssign (replaceBridgeDom Dom BNew) (boundaryLegs (dumbbellInc 3 3) {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}) := fun leg =>
        match leg with
        | ⟨some (Sum.inl 0), _⟩ => (0 : Fin 1)
        | ⟨some (Sum.inl 2), _⟩ => i
        | ⟨some (Sum.inr 0), _⟩ => (0 : Fin 1)
        | ⟨some (Sum.inr 2), _⟩ => j
        | ⟨none, hlv⟩ => absurd (hCrossB ▸ hlv) (by decide)
        | ⟨some (Sum.inl 1), hlv⟩ => absurd (hCrossB ▸ hlv) (by decide)
        | ⟨some (Sum.inr 1), hlv⟩ => absurd (hCrossB ▸ hlv) (by decide)
      have hCr := congrFun (hPrem {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} (by decide)) x
      rw [hEvalCross T₀ J 1 rfl rfl l₀ r₀ x, hEvalCross T₁ 1 J.transpose rfl rfl l₁ r₁ x,
          show (∑ t : BNew, outerVec (fun p => l₁ t (eL.symm p)) (fun q => r₁ t (eR.symm q))) = W by
            exact Finset.sum_congr rfl fun t _ => by ext p q; simp [outerVec, hlEq t p, hrEq t q]] at hCr
      simpa [Matrix.transpose_transpose] using hCr
    have hNW : jordanShift K d * W = W * jordanShift K d := by
      simpa [J, Matrix.add_mul, Matrix.mul_add] using hJW
    have hW00 : W z0 z0 ≠ 0 := fun h0 => hGap <| funext fun x => by
      rw [show x = emptyLegAssign from funext fun ⟨_, hl⟩ => absurd hl (Finset.notMem_empty _), hEvalFull0, hEvalFull1]; exact h0
    rcases commute_jordanShift_upper_diag W hNW with ⟨hUp, hDiag⟩
    have hDetNe0 : W.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hUp]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [hDiag i (by omega)]; exact hW00
    let Lmat : Matrix (Fin d) BNew K := fun p t => l₀ t (eL.symm p)
    let Rmat : Matrix BNew (Fin d) K := fun t q => r₀ t (eR.symm q)
    calc d = W.rank := (by simpa using Matrix.rank_of_det_ne_zero hDetNe0 : W.rank = d).symm
      _ = (Lmat * Rmat).rank := by congr 1; ext p q; rw [Matrix.mul_apply]; simp [W, Lmat, Rmat, Matrix.sum_apply, outerVec]
      _ ≤ Lmat.rank := Matrix.rank_mul_le_left Lmat Rmat
      _ ≤ Fintype.card BNew := Matrix.rank_le_card_width Lmat
  · let l : Fin d → LeftRootDom Dom → K := fun t x => if eL x = t then 1 else 0
    let r : Fin d → RightRootDom Dom → K := fun t y => if eR y = t then 1 else 0
    have hW1 : (∑ t : Fin d, outerVec (fun p => l t (eL.symm p)) (fun q => r t (eR.symm q))) = 1 := by
      ext p q; simp only [Matrix.sum_apply, outerVec, l, r, Equiv.apply_symm_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single p]
      · simp [eq_comm]
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨l, r, fun S hS => ?_, fun hEq => by have hAt := congrFun hEq emptyLegAssign; rw [hEvalFull0, hEvalFull1, hW1] at hAt; simp at hAt⟩
    simp only [twoTriangleBridgeSuite, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · funext x; rw [hEvalSingL, hEvalSingL]
    · funext x; rw [hEvalSingR, hEvalSingR]
    · funext x; rw [hEvalCross T₀ J 1 rfl rfl l r x, hEvalCross T₁ 1 J.transpose rfl rfl l r x, hW1]; simp [Matrix.transpose_transpose]

/-- **HEADLINE THEOREM 1D (`twoTriangleDumbbell_freeSurrounding_scalar_twin`, `18c-bridge-ranks.md`):**
When the surrounding tensors are free to vary, the exact same `twoTriangleBridgeSuite` admits a
scalar (`d = 1`) separating twin over **EVERY** field `K`! -/
theorem twoTriangleDumbbell_freeSurrounding_scalar_twin (K : Type) [Field K] :
    TwinLE K (dumbbellInc 3 3) twoTriangleBridgeSuite 1 := by
  let T₀ : ∀ e : DumbbellSite 3 3, HNTensorK K (fun _ => Fin 1) (dumbbellInc 3 3 e) := fun _ _ => 1
  let T₁ : ∀ e : DumbbellSite 3 3, HNTensorK K (fun _ => Fin 1) (dumbbellInc 3 3 e) := fun e _ => if e = Sum.inl 2 then 0 else 1
  refine ⟨fun _ => Fin 1, inferInstance, inferInstance, fun _ => by simp, T₀, T₁, ?_, ?_⟩
  · intro S hS; funext x; unfold evalSubTNK
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => by
      have hNe : e.1 ≠ Sum.inl 2 := fun h => by
        have hIn : Sum.inl (2 : Fin 3) ∈ S := h ▸ e.2
        simp only [twoTriangleBridgeSuite, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl <;> exact absurd hIn (by decide)
      simp [T₀, T₁, hNe]
  · intro hEq; have hAt := congrFun hEq emptyLegAssign; unfold evalFullTNK evalSubTNK at hAt
    let w0 : LegAssign (fun _ : DumbbellLeg 3 3 => Fin 1) ((Finset.univ : Finset (DumbbellSite 3 3)).biUnion (dumbbellInc 3 3) \ ∅) := fun _ => 0
    have hUniq : ∀ w, w = w0 := fun w => funext fun l => Fin.eq_zero (w l)
    rw [Finset.sum_eq_single w0 (fun w _ hne => absurd (hUniq w) hne) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single w0 (fun w _ hne => absurd (hUniq w) hne) (fun h => absurd (Finset.mem_univ _) h),
        Finset.prod_eq_one (fun _ _ => rfl),
        Finset.prod_eq_zero (Finset.mem_univ ⟨Sum.inl 2, Finset.mem_univ _⟩) (by simp [T₁])] at hAt
    exact one_ne_zero hAt

end FixedTwoTriangle

/-! ==========================================================================
## Part 3 — Singular `Θ(3,3,2)`: Observed-Singleton & Paired-Cut Reductions and Sharp Cutoff `2`
(`18c-singular-arms.md`)
========================================================================== -/

section Singular332Shortening

/-- Arm lengths `(2, 1, 1)` of `Θ(3,2,2)` (arm `0` has `2` sites, arms `1, 2` have `1` site each). -/
def theta322ArmLen : Fin 3 → ℕ := ![2, 1, 1]

/-- Separate-hub connected exact-boundary premise family on `multiArmThetaInc r armLen`. -/
def IsSeparateHubThetaPrem (r : ℕ) (armLen : Fin r → ℕ)
    (Prem : Finset (Finset (MultiArmSite r armLen))) : Prop :=
  ∀ A ∈ Prem, IsFactorConn (multiArmThetaInc r armLen) A ∧
    ¬ (MultiArmSite.src ∈ A ∧ MultiArmSite.snk ∈ A)

/-- External sharp cutoff-`2` property on separate-hub `Θ(3,2,2)` (`18b-322-sharp.md`), kept as an
explicit dependency per `18c-singular-arms.md`. -/
def Theta322SeparateCutoffTwo (K : Type) [Field K] : Prop :=
  ∀ Prem : Finset (Finset (MultiArmSite 3 theta322ArmLen)),
    IsSeparateHubThetaPrem 3 theta322ArmLen Prem →
    (¬ HyperTNEntailsK K (multiArmThetaInc 3 theta322ArmLen)
        (exactPremSet (multiArmThetaInc 3 theta322ArmLen) Prem) ↔
      TwinLE K (multiArmThetaInc 3 theta322ArmLen) Prem 2)

/-! ### Universal Hypergraph Isomorphism Transfer & `Θ(3,3,2)` / `Θ(3,2,2)` Symmetries -/

/-- Transport `evalSubTNK`, `boundaryLegs`, `IsFactorConn`, `HyperTNEntailsK`, and `TwinLE` across
any hypergraph isomorphism `(eS, eL)`. -/
lemma hyperTN_iso_transfer {K : Type} [Field K]
    {E₁ L₁ E₂ L₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype L₁] [DecidableEq L₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype L₂] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    (eS : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e : E₁, inc₂ (eS e) = (inc₁ e).map eL.toEmbedding)
    (Prem : Finset (Finset E₁)) :
    let Prem₂ := Prem.image (fun A => A.map eS.toEmbedding)
    (∀ A : Finset E₁, boundaryLegs inc₂ (A.map eS.toEmbedding) = (boundaryLegs inc₁ A).map eL.toEmbedding) ∧
    (∀ A : Finset E₁, IsFactorConn inc₂ (A.map eS.toEmbedding) ↔ IsFactorConn inc₁ A) ∧
    (HyperTNEntailsK K inc₂ (exactPremSet inc₂ Prem₂) ↔ HyperTNEntailsK K inc₁ (exactPremSet inc₁ Prem)) ∧
    (∀ d : ℕ, TwinLE K inc₂ Prem₂ d ↔ TwinLE K inc₁ Prem d) := by
  intro Prem₂
  have hMemInc : ∀ (e : E₁) (l : L₁), eL l ∈ inc₂ (eS e) ↔ l ∈ inc₁ e := fun e l => by
    rw [hInc e, Finset.mem_map]; exact ⟨fun ⟨l', hl', heq⟩ => eL.injective heq ▸ hl', fun hl => ⟨l, hl, rfl⟩⟩
  have hBdry : ∀ A : Finset E₁, boundaryLegs inc₂ (A.map eS.toEmbedding) = (boundaryLegs inc₁ A).map eL.toEmbedding := by
    intro A; ext l₂
    obtain ⟨l₁, rfl⟩ := eL.surjective l₂
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨e₂, he₂, hl₂⟩, ⟨e'₂, he'₂, hl'₂⟩⟩
      obtain ⟨e₁, rfl⟩ := eS.surjective e₂; obtain ⟨e'₁, rfl⟩ := eS.surjective e'₂
      refine ⟨l₁, ⟨⟨e₁, ?_, (hMemInc e₁ l₁).mp hl₂⟩, ⟨e'₁, ?_, (hMemInc e'₁ l₁).mp hl'₂⟩⟩, rfl⟩
      · rcases he₂ with ⟨x, hx, hEq⟩; exact eS.injective hEq ▸ hx
      · intro hIn; exact he'₂ ⟨e'₁, hIn, rfl⟩
    · rintro ⟨l, ⟨⟨e₁, he₁, hl₁⟩, ⟨e'₁, he'₁, hl'₁⟩⟩, hEq⟩
      cases eL.injective hEq
      refine ⟨⟨eS e₁, ⟨e₁, he₁, rfl⟩, (hMemInc e₁ l₁).mpr hl₁⟩,
              ⟨eS e'₁, fun ⟨x, hx, hxEq⟩ => he'₁ (eS.injective hxEq ▸ hx),
                (hMemInc e'₁ l₁).mpr hl'₁⟩⟩
  have hAdj : ∀ a b : E₁, FactorAdj inc₂ (eS a) (eS b) ↔ FactorAdj inc₁ a b := fun a b => by
    constructor
    · rintro ⟨l₂, hl⟩; obtain ⟨l₁, rfl⟩ := eL.surjective l₂
      rcases Finset.mem_inter.mp hl with ⟨h1, h2⟩
      exact ⟨l₁, Finset.mem_inter.mpr ⟨(hMemInc a l₁).mp h1, (hMemInc b l₁).mp h2⟩⟩
    · rintro ⟨l₁, hl⟩; rcases Finset.mem_inter.mp hl with ⟨h1, h2⟩
      exact ⟨eL l₁, Finset.mem_inter.mpr ⟨(hMemInc a l₁).mpr h1, (hMemInc b l₁).mpr h2⟩⟩
  have hConn : ∀ A : Finset E₁, IsFactorConn inc₂ (A.map eS.toEmbedding) ↔ IsFactorConn inc₁ A := by
    intro A; constructor
    · rintro ⟨hNe, hReach⟩
      refine ⟨by rcases hNe with ⟨e₂, he₂⟩; rcases Finset.mem_map.mp he₂ with ⟨e₁, he₁, _⟩; exact ⟨e₁, he₁⟩,
        fun a ha b hb => ?_⟩
      have hP := hReach (eS a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩) (eS b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
      have hBack : ∀ {x y : E₂}, Relation.ReflTransGen (fun u v => u ∈ A.map eS.toEmbedding ∧ v ∈ A.map eS.toEmbedding ∧ FactorAdj inc₂ u v) x y →
          Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ FactorAdj inc₁ u v) (eS.symm x) (eS.symm y) := by
        intro x y hp; induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail u v _ huv ih =>
          rcases huv with ⟨hu, hv, hadj⟩
          have hu' : eS.symm u ∈ A := by rcases Finset.mem_map.mp hu with ⟨z, hz, rfl⟩; simpa using hz
          have hv' : eS.symm v ∈ A := by rcases Finset.mem_map.mp hv with ⟨z, hz, rfl⟩; simpa using hz
          have ha' : FactorAdj inc₁ (eS.symm u) (eS.symm v) := (hAdj _ _).mp (by simpa using hadj)
          exact Relation.ReflTransGen.tail ih ⟨hu', hv', ha'⟩
      simpa using hBack hP
    · rintro ⟨⟨e₀, he₀⟩, hReach⟩
      refine ⟨⟨eS e₀, Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩, fun a₂ ha₂ b₂ hb₂ => ?_⟩
      rcases Finset.mem_map.mp ha₂ with ⟨a, ha, rfl⟩; rcases Finset.mem_map.mp hb₂ with ⟨b, hb, rfl⟩
      have hFwd : ∀ {x y : E₁}, Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ FactorAdj inc₁ u v) x y →
          Relation.ReflTransGen (fun u v => u ∈ A.map eS.toEmbedding ∧ v ∈ A.map eS.toEmbedding ∧ FactorAdj inc₂ u v) (eS x) (eS y) := by
        intro x y hp; induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail u v _ huv ih =>
          exact Relation.ReflTransGen.tail ih ⟨Finset.mem_map.mpr ⟨u, huv.1, rfl⟩, Finset.mem_map.mpr ⟨v, huv.2.1, rfl⟩, (hAdj u v).mpr huv.2.2⟩
      exact hFwd (hReach a ha b hb)
  -- Transport tensors `(Dom₁, T₁) ↔ (Dom₂, T₂)`
  let pullT {Dom₂ : L₂ → Type} (T₂ : ∀ e, HNTensorK K Dom₂ (inc₂ e)) :
      ∀ e : E₁, HNTensorK K (fun l => Dom₂ (eL l)) (inc₁ e) := fun e y =>
    T₂ (eS e) fun leg => cast (by simp) (y ⟨eL.symm leg.1, (hMemInc e (eL.symm leg.1)).mp (by rw [Equiv.apply_symm_apply]; exact leg.2)⟩)
  have hEvalPull : ∀ {Dom₂ : L₂ → Type} [∀ l, Fintype (Dom₂ l)] (T₂ : ∀ e, HNTensorK K Dom₂ (inc₂ e))
      (A : Finset E₁) (O₁ : Finset L₁) (x₂ : LegAssign Dom₂ (O₁.map eL.toEmbedding)),
      evalSubTNK inc₂ T₂ (A.map eS.toEmbedding) (O₁.map eL.toEmbedding) x₂ =
        evalSubTNK inc₁ (pullT T₂) A O₁ (fun leg => x₂ ⟨eL leg.1, Finset.mem_map.mpr ⟨leg.1, leg.2, rfl⟩⟩) := by
    intro Dom₂ _ T₂ A O₁ x₂
    have hBi : (A.map eS.toEmbedding).biUnion inc₂ \ O₁.map eL.toEmbedding = (A.biUnion inc₁ \ O₁).map eL.toEmbedding := by
      ext l₂; obtain ⟨l₁, rfl⟩ := eL.surjective l₂
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨e₂, ⟨e₁, he₁, rfl⟩, hl⟩, hNot⟩
        exact ⟨l₁, ⟨⟨e₁, he₁, (hMemInc e₁ l₁).mp hl⟩, fun hO => hNot ⟨l₁, hO, rfl⟩⟩, rfl⟩
      · rintro ⟨l, ⟨⟨e₁, he₁, hl⟩, hNot⟩, hEq⟩; cases eL.injective hEq
        exact ⟨⟨eS e₁, ⟨e₁, he₁, rfl⟩, (hMemInc e₁ l₁).mpr hl⟩, fun ⟨x, hx, hxEq⟩ => hNot (eL.injective hxEq ▸ hx)⟩
    let eW : LegAssign (fun l => Dom₂ (eL l)) (A.biUnion inc₁ \ O₁) ≃
        LegAssign Dom₂ ((A.map eS.toEmbedding).biUnion inc₂ \ O₁.map eL.toEmbedding) :=
      { toFun := fun w leg => cast (by simp) (w ⟨eL.symm leg.1, by
          have hM : leg.1 ∈ (A.biUnion inc₁ \ O₁).map eL.toEmbedding := by rw [← hBi]; exact leg.2
          rcases Finset.mem_map.mp hM with ⟨l, hl, hEq⟩; simpa [← hEq] using hl⟩)
        invFun := fun w leg => w ⟨eL leg.1, by rw [hBi]; exact Finset.mem_map.mpr ⟨leg.1, leg.2, rfl⟩⟩
        left_inv := fun w => funext fun ⟨l, hl⟩ => by
          have hAux : ∀ (a b : L₁) (hab : a = b) (ha hb),
              cast (congrArg (fun z => Dom₂ (eL z)) hab) (w ⟨a, ha⟩) = w ⟨b, hb⟩ := by rintro _ _ rfl _ _; rfl
          exact hAux (eL.symm (eL l)) l (eL.symm_apply_apply l) _ hl
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          obtain ⟨l₁, rfl⟩ := eL.surjective l
          have hAux : ∀ (a b : L₂) (hab : a = b) (ha hb),
              cast (congrArg Dom₂ hab) (w ⟨a, ha⟩) = w ⟨b, hb⟩ := by rintro _ _ rfl _ _; rfl
          exact hAux (eL (eL.symm (eL l₁))) (eL l₁) (eL.apply_symm_apply (eL l₁)) _ hl }
    let eE : ↥A ≃ ↥(A.map eS.toEmbedding) :=
      { toFun := fun e => ⟨eS e.1, Finset.mem_map.mpr ⟨e.1, e.2, rfl⟩⟩
        invFun := fun e => ⟨eS.symm e.1, by rcases Finset.mem_map.mp e.2 with ⟨x, hx, hEq⟩; simpa [← hEq] using hx⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (eS.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ => Subtype.ext (eS.apply_symm_apply _) }
    unfold evalSubTNK; rw [← Equiv.sum_comp eW]
    refine Finset.sum_congr rfl fun w _ => ?_; rw [← Equiv.prod_comp eE]
    refine Finset.prod_congr rfl fun e _ => ?_; dsimp only [pullT, eE, Equiv.coe_fn_mk]
    congr 1; funext ⟨l₂, hl₂⟩; obtain ⟨l₁, rfl⟩ := eL.surjective l₂
    have hMemO : eL l₁ ∈ O₁.map eL.toEmbedding ↔ l₁ ∈ O₁ := by simp
    by_cases hO : l₁ ∈ O₁
    · simp only [hO, hMemO.mpr hO, ↓reduceDIte, Equiv.symm_apply_apply]
      have hAux : ∀ (a b : L₂) (hab : a = b) (ha hb),
          cast (congrArg Dom₂ hab) (x₂ ⟨a, ha⟩) = x₂ ⟨b, hb⟩ := by rintro _ _ rfl _ _; rfl
      exact (hAux _ _ (eL.apply_symm_apply (eL l₁)) _ _).symm
    · simp only [hO, mt hMemO.mp hO, ↓reduceDIte, eW, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  let pushT {Dom₁ : L₁ → Type} (T₁ : ∀ e, HNTensorK K Dom₁ (inc₁ e)) :
      ∀ e : E₂, HNTensorK K (fun l => Dom₁ (eL.symm l)) (inc₂ e) := fun e y =>
    T₁ (eS.symm e) fun leg => cast (by simp) (y ⟨eL leg.1, by
      have := (hMemInc (eS.symm e) leg.1).mpr leg.2; simpa using this⟩)
  have hEvalPush : ∀ {Dom₁ : L₁ → Type} [∀ l, Fintype (Dom₁ l)] (T₁ : ∀ e, HNTensorK K Dom₁ (inc₁ e))
      (A : Finset E₁) (O₁ : Finset L₁) (x₂ : LegAssign (fun l => Dom₁ (eL.symm l)) (O₁.map eL.toEmbedding)),
      evalSubTNK inc₂ (pushT T₁) (A.map eS.toEmbedding) (O₁.map eL.toEmbedding) x₂ =
        evalSubTNK inc₁ T₁ A O₁ (fun leg => cast (by simp) (x₂ ⟨eL leg.1, Finset.mem_map.mpr ⟨leg.1, leg.2, rfl⟩⟩)) := by
    intro Dom₁ _ T₁ A O₁ x₂
    rw [hEvalPull (pushT T₁) A O₁ x₂]
    have hCastSymm : ∀ {α β : Type} (h : α = β) (z : β), (Equiv.cast h).symm z = cast h.symm z := by
      rintro _ _ rfl _; rfl
    have hEqT : pullT (pushT T₁) = reindexTensorDom (fun l => Equiv.cast (by simp : Dom₁ l = Dom₁ (eL.symm (eL l)))) T₁ := by
      funext e y; dsimp only [pullT, pushT, reindexTensorDom]
      have hEq : eS.symm (eS e) = e := eS.symm_apply_apply e
      have hA : ∀ (e' : E₁) (he : e' = e) (y' : LegAssign Dom₁ (inc₁ e')) (y₀ : LegAssign Dom₁ (inc₁ e)),
          (∀ l h1 h2, y' ⟨l, h1⟩ = y₀ ⟨l, h2⟩) → T₁ e' y' = T₁ e y₀ := by
        rintro _ rfl y' y₀ hy; congr 1; funext ⟨l, hl⟩; exact hy l hl hl
      apply hA _ hEq; intro l h1 h2
      rw [hCastSymm, cast_cast]
      have hAux2 : ∀ (a b : L₁) (hab : a = b) (ha hb) (hC : Dom₁ (eL.symm (eL a)) = Dom₁ b),
          cast hC (y ⟨a, ha⟩) = cast (congrArg Dom₁ (eL.symm_apply_apply b)) (y ⟨b, hb⟩) := by
        rintro _ _ rfl _ _ _; rfl
      exact hAux2 (eL.symm (eL l)) l (eL.symm_apply_apply l) _ h2 _
    rw [hEqT, evalSubTNK_reindexTensorDom]
    exact congrArg _ (funext fun leg => hCastSymm _ _)
  have hMapUniv : (Finset.univ : Finset E₁).map eS.toEmbedding = Finset.univ := by
    ext e₂; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨eS.symm e₂, eS.apply_symm_apply e₂⟩
  have hMapEmpty : (∅ : Finset L₁).map eL.toEmbedding = ∅ := by simp
  have hFullPull : ∀ {Dom₂ : L₂ → Type} [∀ l, Fintype (Dom₂ l)] (T₂ : ∀ e, HNTensorK K Dom₂ (inc₂ e)),
      evalFullTNK inc₂ T₂ ∅ emptyLegAssign = evalFullTNK inc₁ (pullT T₂) ∅ emptyLegAssign := fun T₂ => by
    unfold evalFullTNK
    have h := hEvalPull T₂ Finset.univ ∅ (cast (by rw [hMapEmpty]) emptyLegAssign)
    rw [hMapUniv] at h
    have hE : ∀ (O : Finset L₂) (hO : O = ∅) (x : LegAssign _ O),
        evalSubTNK inc₂ T₂ Finset.univ O x = evalSubTNK inc₂ T₂ Finset.univ ∅ emptyLegAssign := by
      rintro _ rfl x; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
    rw [hE _ hMapEmpty] at h
    exact h.trans (congrArg _ (funext fun ⟨_, hl⟩ => absurd hl (Finset.notMem_empty _)))
  have hFullPush : ∀ {Dom₁ : L₁ → Type} [∀ l, Fintype (Dom₁ l)] (T₁ : ∀ e, HNTensorK K Dom₁ (inc₁ e)),
      evalFullTNK inc₂ (pushT T₁) ∅ emptyLegAssign = evalFullTNK inc₁ T₁ ∅ emptyLegAssign := fun T₁ => by
    unfold evalFullTNK
    have h := hEvalPush T₁ Finset.univ ∅ (cast (by rw [hMapEmpty]) emptyLegAssign)
    rw [hMapUniv] at h
    have hE : ∀ (O : Finset L₂) (hO : O = ∅) (x : LegAssign _ O),
        evalSubTNK inc₂ (pushT T₁) Finset.univ O x = evalSubTNK inc₂ (pushT T₁) Finset.univ ∅ emptyLegAssign := by
      rintro _ rfl x; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
    rw [hE _ hMapEmpty] at h
    exact h.trans (congrArg _ (funext fun ⟨_, hl⟩ => absurd hl (Finset.notMem_empty _)))
  have hPremPull : ∀ {Dom₂ : L₂ → Type} [∀ l, Fintype (Dom₂ l)] (T₂ T'₂ : ∀ e, HNTensorK K Dom₂ (inc₂ e)),
      (∀ B ∈ Prem₂, evalSubTNK inc₂ T₂ B (boundaryLegs inc₂ B) = evalSubTNK inc₂ T'₂ B (boundaryLegs inc₂ B)) →
      ∀ A ∈ Prem, evalSubTNK inc₁ (pullT T₂) A (boundaryLegs inc₁ A) = evalSubTNK inc₁ (pullT T'₂) A (boundaryLegs inc₁ A) := by
    intro Dom₂ _ T₂ T'₂ hP A hA; funext x
    have hB := hBdry A
    have hEq := hP (A.map eS.toEmbedding) (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
    let x₂ : LegAssign Dom₂ ((boundaryLegs inc₁ A).map eL.toEmbedding) := fun leg =>
      cast (by simp) (x ⟨eL.symm leg.1, by rcases Finset.mem_map.mp leg.2 with ⟨l, hl, h⟩; simpa [← h] using hl⟩)
    have h1 := hEvalPull T₂ A (boundaryLegs inc₁ A) x₂
    have h2 := hEvalPull T'₂ A (boundaryLegs inc₁ A) x₂
    have hX : (fun leg : ↥(boundaryLegs inc₁ A) => x₂ ⟨eL leg.1, Finset.mem_map.mpr ⟨leg.1, leg.2, rfl⟩⟩) = x :=
      funext fun ⟨l, hl⟩ => by
        dsimp only [x₂]
        have hAux : ∀ (a b : L₁) (hab : a = b) (ha hb),
            cast (congrArg (fun z => Dom₂ (eL z)) hab) (x ⟨a, ha⟩) = x ⟨b, hb⟩ := by rintro _ _ rfl _ _; rfl
        exact hAux (eL.symm (eL l)) l (eL.symm_apply_apply l) _ hl
    rw [hX] at h1 h2; rw [← h1, ← h2]
    have hCast : ∀ (O₁ O₂ : Finset L₂) (hO : O₁ = O₂),
        evalSubTNK inc₂ T₂ (A.map eS.toEmbedding) O₁ = evalSubTNK inc₂ T'₂ (A.map eS.toEmbedding) O₁ →
        evalSubTNK inc₂ T₂ (A.map eS.toEmbedding) O₂ = evalSubTNK inc₂ T'₂ (A.map eS.toEmbedding) O₂ := by
      rintro _ _ rfl h; exact h
    exact congrFun (hCast _ _ hB hEq) x₂
  have hPremPush : ∀ {Dom₁ : L₁ → Type} [∀ l, Fintype (Dom₁ l)] (T₁ T'₁ : ∀ e, HNTensorK K Dom₁ (inc₁ e)),
      (∀ A ∈ Prem, evalSubTNK inc₁ T₁ A (boundaryLegs inc₁ A) = evalSubTNK inc₁ T'₁ A (boundaryLegs inc₁ A)) →
      ∀ B ∈ Prem₂, evalSubTNK inc₂ (pushT T₁) B (boundaryLegs inc₂ B) = evalSubTNK inc₂ (pushT T'₁) B (boundaryLegs inc₂ B) := by
    intro Dom₁ _ T₁ T'₁ hP B hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    have hBA := hBdry A
    have hCast : ∀ (O₁ O₂ : Finset L₂) (hO : O₁ = O₂),
        evalSubTNK inc₂ (pushT T₁) (A.map eS.toEmbedding) O₁ = evalSubTNK inc₂ (pushT T'₁) (A.map eS.toEmbedding) O₁ →
        evalSubTNK inc₂ (pushT T₁) (A.map eS.toEmbedding) O₂ = evalSubTNK inc₂ (pushT T'₁) (A.map eS.toEmbedding) O₂ := by
      rintro _ _ rfl h; exact h
    apply hCast _ _ hBA.symm; funext x₂
    rw [hEvalPush T₁ A _ x₂, hEvalPush T'₁ A _ x₂, hP A hA]
  refine ⟨hBdry, hConn, ?_, ?_⟩
  · rw [hyperTNEntailsK_exactPremSet_iff, hyperTNEntailsK_exactPremSet_iff]
    constructor
    · intro h2 Dom₁ _ _ T₁ T'₁ hP; funext x
      have hx : x = emptyLegAssign := funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)
      rw [hx, ← hFullPush T₁, ← hFullPush T'₁]
      exact congrFun (h2 (fun l => Dom₁ (eL.symm l)) (pushT T₁) (pushT T'₁) (hPremPush T₁ T'₁ hP)) emptyLegAssign
    · intro h1 Dom₂ _ _ T₂ T'₂ hP; funext x
      have hx : x = emptyLegAssign := funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)
      rw [hx, hFullPull T₂, hFullPull T'₂]
      exact congrFun (h1 (fun l => Dom₂ (eL l)) (pullT T₂) (pullT T'₂) (hPremPull T₂ T'₂ hP)) emptyLegAssign
  · intro d; constructor
    · rintro ⟨Dom₂, hF, hD, hDim, T₂, T'₂, hP, hGap⟩
      exact ⟨fun l => Dom₂ (eL l), fun l => hF (eL l), fun l => hD (eL l), fun l => hDim (eL l),
        pullT T₂, pullT T'₂, hPremPull T₂ T'₂ hP,
        fun hEq => hGap <| funext fun x => by
          rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _), hFullPull, hFullPull]
          exact congrFun hEq emptyLegAssign⟩
    · rintro ⟨Dom₁, hF, hD, hDim, T₁, T'₁, hP, hGap⟩
      exact ⟨fun l => Dom₁ (eL.symm l), fun l => hF (eL.symm l), fun l => hD (eL.symm l), fun l => hDim (eL.symm l),
        pushT T₁, pushT T'₁, hPremPush T₁ T'₁ hP,
        fun hEq => hGap <| funext fun x => by
          rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _), ← hFullPush, ← hFullPush]
          exact congrFun hEq emptyLegAssign⟩

/-- Swap arms `0 ↔ 1` on `Θ(3,3,2)`. -/
def theta332SwapSite : MultiArmSite 3 theta332ArmLen ≃ MultiArmSite 3 theta332ArmLen :=
  let sw : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have hLen : ∀ a : Fin 3, theta332ArmLen (sw a) = theta332ArmLen a := fun a => by fin_cases a <;> decide
  { toFun := fun e => match e with
      | .src => .src | .snk => .snk | .site a k => .site (sw a) (Fin.cast (hLen a).symm k)
    invFun := fun e => match e with
      | .src => .src | .snk => .snk | .site a k => .site (sw a) (Fin.cast (hLen a).symm k)
    left_inv := fun e => by cases e with | src => rfl | snk => rfl | site a k => fin_cases a <;> rfl
    right_inv := fun e => by cases e with | src => rfl | snk => rfl | site a k => fin_cases a <;> rfl }

def theta332SwapLeg : MultiArmLeg 3 theta332ArmLen ≃ MultiArmLeg 3 theta332ArmLen :=
  let sw : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have hLen : ∀ a : Fin 3, theta332ArmLen (sw a) + 1 = theta332ArmLen a + 1 := fun a => by fin_cases a <;> decide
  { toFun := fun ⟨a, j⟩ => ⟨sw a, Fin.cast (hLen a).symm j⟩
    invFun := fun ⟨a, j⟩ => ⟨sw a, Fin.cast (hLen a).symm j⟩
    left_inv := fun ⟨a, j⟩ => by fin_cases a <;> rfl
    right_inv := fun ⟨a, j⟩ => by fin_cases a <;> rfl }

lemma theta332Swap_inc (e : MultiArmSite 3 theta332ArmLen) :
    multiArmThetaInc 3 theta332ArmLen (theta332SwapSite e) =
      (multiArmThetaInc 3 theta332ArmLen e).map theta332SwapLeg.toEmbedding := by
  cases e with
  | src => decide
  | snk => decide
  | site a k => fin_cases a <;> fin_cases k <;> decide

/-- Reverse `.src ↔ .snk` and every arm on `Θ(3,3,2)`. -/
def theta332RevSite : MultiArmSite 3 theta332ArmLen ≃ MultiArmSite 3 theta332ArmLen where
  toFun
    | .src => .snk | .snk => .src
    | .site a k => .site a k.rev
  invFun
    | .src => .snk | .snk => .src
    | .site a k => .site a k.rev
  left_inv e := by cases e with | src => rfl | snk => rfl | site a k => simp
  right_inv e := by cases e with | src => rfl | snk => rfl | site a k => simp

def theta332RevLeg : MultiArmLeg 3 theta332ArmLen ≃ MultiArmLeg 3 theta332ArmLen where
  toFun := fun ⟨a, j⟩ => ⟨a, j.rev⟩
  invFun := fun ⟨a, j⟩ => ⟨a, j.rev⟩
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp

lemma theta332Rev_inc (e : MultiArmSite 3 theta332ArmLen) :
    multiArmThetaInc 3 theta332ArmLen (theta332RevSite e) =
      (multiArmThetaInc 3 theta332ArmLen e).map theta332RevLeg.toEmbedding := by
  cases e with
  | src => decide
  | snk => decide
  | site a k => fin_cases a <;> fin_cases k <;> decide

/-- Isomorphism between `theta322Inc` (`Fin 6 → Finset (Fin 7)`) and `multiArmThetaInc 3 theta322ArmLen`. -/
def theta322SiteIso : Fin 6 ≃ MultiArmSite 3 theta322ArmLen where
  toFun
    | 0 => .src | 1 => .site 0 ⟨0, by decide⟩ | 2 => .site 0 ⟨1, by decide⟩
    | 3 => .snk | 4 => .site 1 ⟨0, by decide⟩ | 5 => .site 2 ⟨0, by decide⟩
  invFun
    | .src => 0 | .snk => 3
    | .site 0 ⟨0, _⟩ => 1 | .site 0 ⟨1, _⟩ => 2
    | .site 1 ⟨0, _⟩ => 4 | .site 2 ⟨0, _⟩ => 5
  left_inv e := by fin_cases e <;> rfl
  right_inv e := by cases e with | src => rfl | snk => rfl | site a k => fin_cases a <;> fin_cases k <;> rfl

def theta322LegIso : Fin 7 ≃ MultiArmLeg 3 theta322ArmLen where
  toFun
    | 0 => ⟨0, 0⟩ | 1 => ⟨0, 1⟩ | 2 => ⟨0, 2⟩
    | 3 => ⟨1, 0⟩ | 4 => ⟨1, 1⟩ | 5 => ⟨2, 0⟩ | 6 => ⟨2, 1⟩
  invFun
    | ⟨0, ⟨0, _⟩⟩ => 0 | ⟨0, ⟨1, _⟩⟩ => 1 | ⟨0, ⟨2, _⟩⟩ => 2
    | ⟨1, ⟨0, _⟩⟩ => 3 | ⟨1, ⟨1, _⟩⟩ => 4
    | ⟨2, ⟨0, _⟩⟩ => 5 | ⟨2, ⟨1, _⟩⟩ => 6
  left_inv l := by fin_cases l <;> rfl
  right_inv l := by rcases l with ⟨a, j⟩; fin_cases a <;> fin_cases j <;> rfl

lemma theta322Iso_inc (e : Fin 6) :
    multiArmThetaInc 3 theta322ArmLen (theta322SiteIso e) =
      (theta322Inc e).map theta322LegIso.toEmbedding := by
  fin_cases e <;> decide

/-! ### Arm-1 Shortening Primitives (`Θ(3,3,2) ↔ Θ(3,2,2)`) -/

/-- Inject legs of `Θ(3,2,2)` into `Θ(3,3,2)`, skipping ONLY the middle wire `⟨1, 1⟩` on arm `1`. -/
def leg322To332 : MultiArmLeg 3 theta322ArmLen → MultiArmLeg 3 theta332ArmLen
  | ⟨0, j⟩ => ⟨0, j⟩
  | ⟨1, ⟨0, _⟩⟩ => ⟨1, ⟨0, by decide⟩⟩
  | ⟨1, ⟨1, _⟩⟩ => ⟨1, ⟨2, by decide⟩⟩
  | ⟨2, j⟩ => ⟨2, j⟩

lemma leg322To332_injective : Function.Injective leg322To332 := by
  intro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | cases h

lemma leg322To332_ne_mid (l : MultiArmLeg 3 theta322ArmLen) :
    leg322To332 l ≠ (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) := by
  rcases l with ⟨a, j⟩; fin_cases a <;> fin_cases j <;> decide

/-- Project sites of `Θ(3,3,2)` to `Θ(3,2,2)` by fusing `.site 1 0` and `.site 1 1` into `.site 1 0`. -/
def site332To322 : MultiArmSite 3 theta332ArmLen → MultiArmSite 3 theta322ArmLen
  | .src => .src | .snk => .snk
  | .site 0 k => .site 0 k
  | .site 1 _ => .site 1 ⟨0, by decide⟩
  | .site 2 k => .site 2 k

/-- Lift a non-arm-1 site of `Θ(3,2,2)` back to `Θ(3,3,2)`. -/
def site322To332NonArm1 (e : MultiArmSite 3 theta322ArmLen) (he : e ≠ .site 1 ⟨0, by decide⟩) :
    MultiArmSite 3 theta332ArmLen :=
  match e with
  | .src => .src | .snk => .snk
  | .site 0 k => .site 0 k
  | .site 1 ⟨0, _⟩ => absurd rfl he
  | .site 2 k => .site 2 k

/-- Fuse the serial pair `.site 1 0, .site 1 1` of a `Θ(3,3,2)` tensor assignment `T` into a single
site `.site 1 0` on `Θ(3,2,2)`. -/
def fuseArm1 {K : Type} [Field K] {Dom : MultiArmLeg 3 theta332ArmLen → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e)) :
    ∀ e : MultiArmSite 3 theta322ArmLen,
      HNTensorK K (fun l => Dom (leg322To332 l)) (multiArmThetaInc 3 theta322ArmLen e)
  | .site 1 ⟨0, _⟩ => fun x =>
      ∑ mid : Dom ⟨1, ⟨1, by decide⟩⟩,
        multiSiteMat T 1 ⟨1, by decide⟩ (x ⟨⟨1, ⟨1, by decide⟩⟩, by decide +revert⟩) mid *
        multiSiteMat T 1 ⟨0, by decide⟩ mid (x ⟨⟨1, ⟨0, by decide⟩⟩, by decide +revert⟩)
  | .src => fun x =>
      T .src fun ⟨⟨a, j⟩, hl⟩ => match a, j with
        | ⟨0, _⟩, ⟨0, _⟩ => x ⟨⟨0, 0⟩, by decide⟩
        | ⟨1, _⟩, ⟨0, _⟩ => x ⟨⟨1, 0⟩, by decide⟩
        | ⟨2, _⟩, ⟨0, _⟩ => x ⟨⟨2, 0⟩, by decide⟩
        | ⟨0, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
        | ⟨0, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
        | ⟨2, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
  | .snk => fun x =>
      T .snk fun ⟨⟨a, j⟩, hl⟩ => match a, j with
        | ⟨0, _⟩, ⟨2, _⟩ => x ⟨⟨0, 2⟩, by decide⟩
        | ⟨1, _⟩, ⟨2, _⟩ => x ⟨⟨1, 1⟩, by decide⟩
        | ⟨2, _⟩, ⟨1, _⟩ => x ⟨⟨2, 1⟩, by decide⟩
        | ⟨0, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨0, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
        | ⟨2, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
  | .site 0 ⟨0, _⟩ => fun x =>
      T (.site 0 ⟨0, by decide⟩) fun ⟨⟨a, j⟩, hl⟩ => match a, j with
        | ⟨0, _⟩, ⟨0, _⟩ => x ⟨⟨0, 0⟩, by decide +revert⟩
        | ⟨0, _⟩, ⟨1, _⟩ => x ⟨⟨0, 1⟩, by decide +revert⟩
        | ⟨0, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
        | ⟨2, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨2, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
  | .site 0 ⟨1, _⟩ => fun x =>
      T (.site 0 ⟨1, by decide⟩) fun ⟨⟨a, j⟩, hl⟩ => match a, j with
        | ⟨0, _⟩, ⟨1, _⟩ => x ⟨⟨0, 1⟩, by decide +revert⟩
        | ⟨0, _⟩, ⟨2, _⟩ => x ⟨⟨0, 2⟩, by decide +revert⟩
        | ⟨0, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
        | ⟨2, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨2, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
  | .site 2 ⟨0, _⟩ => fun x =>
      T (.site 2 ⟨0, by decide⟩) fun ⟨⟨a, j⟩, hl⟩ => match a, j with
        | ⟨2, _⟩, ⟨0, _⟩ => x ⟨⟨2, 0⟩, by decide +revert⟩
        | ⟨2, _⟩, ⟨1, _⟩ => x ⟨⟨2, 1⟩, by decide +revert⟩
        | ⟨0, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨0, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
        | ⟨0, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
        | ⟨1, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)

private lemma leg322To332_inc_match :
    ∀ (e : MultiArmSite 3 theta332ArmLen) (l' : MultiArmLeg 3 theta322ArmLen),
      leg322To332 l' ∈ multiArmThetaInc 3 theta332ArmLen e →
      l' ∈ multiArmThetaInc 3 theta322ArmLen (site332To322 e) := by
  decide

private lemma leg322To332_inc_back :
    ∀ (e' : MultiArmSite 3 theta322ArmLen) (l' : MultiArmLeg 3 theta322ArmLen),
      l' ∈ multiArmThetaInc 3 theta322ArmLen e' →
      ∃ e : MultiArmSite 3 theta332ArmLen,
        site332To322 e = e' ∧ leg322To332 l' ∈ multiArmThetaInc 3 theta332ArmLen e := by
  decide

private lemma leg322To332_inc_nonArm1 :
    ∀ (e : MultiArmSite 3 theta332ArmLen) (l' : MultiArmLeg 3 theta322ArmLen),
      site332To322 e ≠ .site 1 ⟨0, by decide⟩ →
      l' ∈ multiArmThetaInc 3 theta322ArmLen (site332To322 e) →
      leg322To332 l' ∈ multiArmThetaInc 3 theta332ArmLen e := by
  decide

/-- Exact boundary correspondence under arm-1 fusion for any paired scope `A`. -/
lemma boundaryLegs_fuseArm1 (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hPair : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) :
    boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A =
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image leg322To332 := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  have hMid : ∀ e : MultiArmSite 3 theta332ArmLen,
      (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
        e = .site 1 ⟨0, by decide⟩ ∨ e = .site 1 ⟨1, by decide⟩ := by decide
  by_cases hlMid : l = ⟨1, ⟨1, by decide⟩⟩
  · subst hlMid
    constructor
    · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩; exfalso
      rcases (hMid e₁).mp hl₁ with rfl | rfl <;> rcases (hMid e₂).mp hl₂ with rfl | rfl
      · exact he₂ he₁
      · exact he₂ (hPair.mp he₁)
      · exact he₂ (hPair.mpr he₁)
      · exact he₂ he₁
    · rintro ⟨l', _, hEq⟩; exact absurd hEq (leg322To332_ne_mid l')
  · obtain ⟨l', rfl⟩ : ∃ l', leg322To332 l' = l := by
      rcases l with ⟨a, j⟩; fin_cases a <;> fin_cases j
      · exact ⟨⟨0, 0⟩, rfl⟩
      · exact ⟨⟨0, 1⟩, rfl⟩
      · exact ⟨⟨0, 2⟩, rfl⟩
      · exact ⟨⟨1, 0⟩, rfl⟩
      · exact absurd rfl hlMid
      · exact ⟨⟨1, 1⟩, rfl⟩
      · exact ⟨⟨2, 0⟩, rfl⟩
      · exact ⟨⟨2, 1⟩, rfl⟩
    have hSamePre : ∀ e₁ e₂ : MultiArmSite 3 theta332ArmLen, site332To322 e₁ = site332To322 e₂ → (e₁ ∈ A ↔ e₂ ∈ A) := by
      intro e₁ e₂ hEq; cases e₁ with
      | src => cases e₂ with | src => rfl | snk => cases hEq | site a k => fin_cases a <;> cases hEq
      | snk => cases e₂ with | src => cases hEq | snk => rfl | site a k => fin_cases a <;> cases hEq
      | site a₁ k₁ => cases e₂ with
        | src => fin_cases a₁ <;> cases hEq | snk => fin_cases a₁ <;> cases hEq
        | site a₂ k₂ => fin_cases a₁ <;> fin_cases a₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact hPair | exact hPair.symm | cases hEq
    constructor
    · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      refine ⟨l', ⟨⟨site332To322 e₁, ⟨e₁, he₁, rfl⟩, leg322To332_inc_match e₁ l' hl₁⟩,
        ⟨site332To322 e₂, fun ⟨x, hx, hxEq⟩ => he₂ ((hSamePre x e₂ hxEq).mp hx), leg322To332_inc_match e₂ l' hl₂⟩⟩, rfl⟩
    · rintro ⟨l₂, ⟨⟨e₁', ⟨x₁, hx₁, rfl⟩, hl₁'⟩, ⟨e₂', he₂', hl₂'⟩⟩, hEq⟩
      cases leg322To332_injective hEq
      rcases leg322To332_inc_back (site332To322 x₁) l' hl₁' with ⟨e₁, he₁Eq, hle₁⟩
      rcases leg322To332_inc_back e₂' l' hl₂' with ⟨e₂, he₂Eq, hle₂⟩
      exact ⟨⟨e₁, (hSamePre x₁ e₁ he₁Eq.symm).mp hx₁, hle₁⟩, ⟨e₂, fun h => he₂' ⟨e₂, h, he₂Eq⟩, hle₂⟩⟩

/-- **Universal Paired-Site Fusion Lemma (`evalSubTNK_fuseArm1`):**
For ANY scope `A` on `Θ(3,3,2)` with `.site 1 0 ∈ A ↔ .site 1 1 ∈ A`, fusing arm 1 preserves
`evalSubTNK` identically! -/
lemma evalSubTNK_fuseArm1 {K : Type} [Field K] {Dom : MultiArmLeg 3 theta332ArmLen → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hPair : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A)
    (x : LegAssign (fun l => Dom (leg322To332 l))
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))) :
    have hBdry := boundaryLegs_fuseArm1 A hPair
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T) (A.image site332To322)
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) x =
    evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)
      (fun leg =>
        have hMem : leg.1 ∈ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image leg322To332 := by
          rw [← hBdry]; exact leg.2
        let l' := (Finset.mem_image.mp hMem).choose
        cast (congrArg Dom (Finset.mem_image.mp hMem).choose_spec.2)
          (x ⟨l', (Finset.mem_image.mp hMem).choose_spec.1⟩)) := by
  intro hBdry
  let B := A.image site332To322
  let O_B := boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B
  let O_A := boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A
  let xA : LegAssign Dom O_A := fun leg =>
    have hMem : leg.1 ∈ O_B.image leg322To332 := by rw [← hBdry]; exact leg.2
    let l' := (Finset.mem_image.mp hMem).choose
    cast (congrArg Dom (Finset.mem_image.mp hMem).choose_spec.2)
      (x ⟨l', (Finset.mem_image.mp hMem).choose_spec.1⟩)
  have hxA_at : ∀ (l' : MultiArmLeg 3 theta322ArmLen) (h1 : l' ∈ O_B) (h2 : leg322To332 l' ∈ O_A),
      xA ⟨leg322To332 l', h2⟩ = x ⟨l', h1⟩ := fun l' h1 h2 => by
    dsimp only [xA]
    have hMem : leg322To332 l' ∈ O_B.image leg322To332 := by rw [← hBdry]; exact h2
    have hEq := leg322To332_injective (Finset.mem_image.mp hMem).choose_spec.2
    have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ O_B) (hb : b ∈ O_B),
        cast (congrArg (fun z => Dom (leg322To332 z)) hab) (x ⟨a, ha⟩) = x ⟨b, hb⟩ := by rintro _ _ rfl _ _; rfl
    exact hAux _ l' hEq _ h1
  let IntB := B.biUnion (multiArmThetaInc 3 theta322ArmLen) \ O_B
  let IntA := A.biUnion (multiArmThetaInc 3 theta332ArmLen) \ O_A
  have hNonArm1 : ∀ (e' : MultiArmSite 3 theta322ArmLen) (he' : e' ≠ .site 1 ⟨0, by decide⟩)
      (y' : LegAssign (fun l => Dom (leg322To332 l)) (multiArmThetaInc 3 theta322ArmLen e'))
      (y : LegAssign Dom (multiArmThetaInc 3 theta332ArmLen (site322To332NonArm1 e' he'))),
      (∀ (l' : MultiArmLeg 3 theta322ArmLen) (h1 : l' ∈ multiArmThetaInc 3 theta322ArmLen e')
         (h2 : leg322To332 l' ∈ multiArmThetaInc 3 theta332ArmLen (site322To332NonArm1 e' he')),
         y' ⟨l', h1⟩ = y ⟨leg322To332 l', h2⟩) →
      fuseArm1 T e' y' = T (site322To332NonArm1 e' he') y := fun e' he' y' y hy => by
    cases e' with
    | src =>
      dsimp only [fuseArm1, site322To332NonArm1]
      congr 1; funext ⟨⟨a, j⟩, hl⟩
      fin_cases a <;> fin_cases j <;>
        first | exact absurd hl (by decide) | exact hy ⟨0, 0⟩ (by decide) hl | exact hy ⟨1, 0⟩ (by decide) hl | exact hy ⟨2, 0⟩ (by decide) hl
    | snk =>
      dsimp only [fuseArm1, site322To332NonArm1]
      congr 1; funext ⟨⟨a, j⟩, hl⟩
      fin_cases a <;> fin_cases j <;>
        first | exact absurd hl (by decide) | exact hy ⟨0, 2⟩ (by decide) hl | exact hy ⟨1, 1⟩ (by decide) hl | exact hy ⟨2, 1⟩ (by decide) hl
    | site a k =>
      fin_cases a
      · fin_cases k
        · dsimp only [fuseArm1, site322To332NonArm1]
          congr 1; funext ⟨⟨a', j'⟩, hl⟩
          fin_cases a' <;> fin_cases j' <;>
            first | exact absurd hl (by decide) | exact hy ⟨0, 0⟩ (by decide) hl | exact hy ⟨0, 1⟩ (by decide) hl
        · dsimp only [fuseArm1, site322To332NonArm1]
          congr 1; funext ⟨⟨a', j'⟩, hl⟩
          fin_cases a' <;> fin_cases j' <;>
            first | exact absurd hl (by decide) | exact hy ⟨0, 1⟩ (by decide) hl | exact hy ⟨0, 2⟩ (by decide) hl
      · fin_cases k; exact absurd rfl he'
      · fin_cases k
        dsimp only [fuseArm1, site322To332NonArm1]
        congr 1; funext ⟨⟨a', j'⟩, hl⟩
        fin_cases a' <;> fin_cases j' <;>
          first | exact absurd hl (by decide) | exact hy ⟨2, 0⟩ (by decide) hl | exact hy ⟨2, 1⟩ (by decide) hl
  by_cases hIn1 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A
  · -- Both `.site 1 0` and `.site 1 1` are in `A`; wire `⟨1, 1⟩` is internal to `A`!
    have hIn1' : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A := hPair.mp hIn1
    have hInB : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ B := Finset.mem_image.mpr ⟨.site 1 ⟨0, by decide⟩, hIn1, rfl⟩
    have hMidInt : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntA := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.site 1 ⟨0, by decide⟩, hIn1, by decide⟩, ?_⟩
      rw [show O_A = O_B.image leg322To332 from hBdry]
      simp only [Finset.mem_image, not_exists, not_and]; intro l' _ hEq; exact leg322To332_ne_mid l' hEq
    have hIntEq : IntA = insert ⟨1, ⟨1, by decide⟩⟩ (IntB.image leg322To332) := by
      ext l
      simp only [IntA, IntB, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff, Finset.mem_biUnion]
      by_cases hlMid : l = ⟨1, ⟨1, by decide⟩⟩
      · subst hlMid
        have hMid' := hMidInt
        simp only [IntA, Finset.mem_sdiff, Finset.mem_biUnion] at hMid'
        exact ⟨fun _ => Or.inl rfl, fun _ => hMid'⟩
      · obtain ⟨l', rfl⟩ : ∃ l', leg322To332 l' = l := by
          rcases l with ⟨a, j⟩; fin_cases a <;> fin_cases j
          · exact ⟨⟨0, 0⟩, rfl⟩
          · exact ⟨⟨0, 1⟩, rfl⟩
          · exact ⟨⟨0, 2⟩, rfl⟩
          · exact ⟨⟨1, 0⟩, rfl⟩
          · exact absurd rfl hlMid
          · exact ⟨⟨1, 1⟩, rfl⟩
          · exact ⟨⟨2, 0⟩, rfl⟩
          · exact ⟨⟨2, 1⟩, rfl⟩
        simp only [hlMid, false_or, leg322To332_injective.eq_iff, exists_eq_right]
        rw [show O_A = O_B.image leg322To332 from hBdry, leg322To332_injective.mem_finset_image]
        refine and_congr ?_ Iff.rfl
        constructor
        · rintro ⟨e, heA, hle⟩
          exact ⟨site332To322 e, Finset.mem_image.mpr ⟨e, heA, rfl⟩, leg322To332_inc_match e l' hle⟩
        · rintro ⟨e', he'B, hle'⟩
          rcases Finset.mem_image.mp he'B with ⟨e, heA, rfl⟩
          by_cases h1 : site332To322 e = .site 1 ⟨0, by decide⟩
          · rw [h1] at hle'; rcases l' with ⟨a', j'⟩; fin_cases a' <;> fin_cases j' <;> first | exact absurd hle' (by decide) | exact ⟨.site 1 ⟨0, by decide⟩, hIn1, by decide⟩ | exact ⟨.site 1 ⟨1, by decide⟩, hIn1', by decide⟩
          · exact ⟨e, heA, leg322To332_inc_nonArm1 e l' h1 hle'⟩
    let eW : (LegAssign (fun l => Dom (leg322To332 l)) IntB × Dom ⟨1, ⟨1, by decide⟩⟩) ≃ LegAssign Dom IntA :=
      { toFun := fun ⟨wB, mid⟩ leg =>
          if hM : leg.1 = ⟨1, ⟨1, by decide⟩⟩ then cast (by rw [hM]) mid
          else
            have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp (by rw [← hIntEq]; exact leg.2)).resolve_left hM)
            cast (congrArg Dom hEx.choose_spec.2) (wB ⟨hEx.choose, hEx.choose_spec.1⟩)
        invFun := fun wA =>
          (fun leg => wA ⟨leg322To332 leg.1, by rw [hIntEq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ leg.2)⟩,
           wA ⟨⟨1, ⟨1, by decide⟩⟩, hMidInt⟩)
        left_inv := fun ⟨wB, mid⟩ => Prod.ext (funext fun ⟨l', hl'⟩ => by
          dsimp only
          have hNe := leg322To332_ne_mid l'; simp only [hNe, ↓reduceDIte]
          have hMemImg : leg322To332 l' ∈ IntB.image leg322To332 := Finset.mem_image_of_mem leg322To332 hl'
          have hEq := leg322To332_injective (Finset.mem_image.mp hMemImg).choose_spec.2
          have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ IntB) (hb : b ∈ IntB),
              cast (congrArg (fun z => Dom (leg322To332 z)) hab) (wB ⟨a, ha⟩) = wB ⟨b, hb⟩ := by rintro _ _ rfl _ _; rfl
          exact hAux _ l' hEq _ hl') (by simp)
        right_inv := fun wA => funext fun ⟨lv, hlv⟩ => by
          dsimp only
          by_cases hM : lv = ⟨1, ⟨1, by decide⟩⟩
          · subst hM; simp
          · simp only [hM, ↓reduceDIte]
            have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp (by rw [← hIntEq]; exact hlv)).resolve_left hM)
            have hAux : ∀ (l₁ l₂ : MultiArmLeg 3 theta332ArmLen) (hl : l₁ = l₂) (h1 : l₁ ∈ IntA) (h2 : l₂ ∈ IntA),
                cast (congrArg Dom hl) (wA ⟨l₁, h1⟩) = wA ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
            exact hAux _ lv hEx.choose_spec.2 _ hlv }
    let B' := B.erase (.site 1 ⟨0, by decide⟩)
    let eB : (Unit ⊕ ↥B') ≃ ↥B :=
      { toFun := fun s => match s with | Sum.inl () => ⟨.site 1 ⟨0, by decide⟩, hInB⟩ | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
        invFun := fun e => if h : e.1 = .site 1 ⟨0, by decide⟩ then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
        left_inv := fun s => by cases s with | inl u => simp | inr e => simp [(Finset.mem_erase.mp e.2).1]
        right_inv := fun ⟨e, he⟩ => by by_cases h : e = .site 1 ⟨0, by decide⟩ <;> simp [h] }
    let eA : (Fin 2 ⊕ ↥B') ≃ ↥A :=
      { toFun := fun s => match s with
          | Sum.inl 0 => ⟨.site 1 ⟨0, by decide⟩, hIn1⟩
          | Sum.inl 1 => ⟨.site 1 ⟨1, by decide⟩, hIn1'⟩
          | Sum.inr e => ⟨site322To332NonArm1 e.1 (Finset.mem_erase.mp e.2).1, by
              rcases e with ⟨ev, hev⟩; dsimp only
              rcases Finset.mem_image.mp (Finset.mem_erase.mp hev).2 with ⟨x, hx, hxEq⟩
              have hEq : site322To332NonArm1 ev (Finset.mem_erase.mp hev).1 = x := by
                cases x with
                | src => subst hxEq; rfl
                | snk => subst hxEq; rfl
                | site a k => fin_cases a <;> fin_cases k <;> (subst hxEq; first | rfl | exact absurd rfl (Finset.mem_erase.mp hev).1)
              exact hEq ▸ hx⟩
        invFun := fun e =>
          if h0 : e.1 = .site 1 ⟨0, by decide⟩ then Sum.inl 0
          else if h1 : e.1 = .site 1 ⟨1, by decide⟩ then Sum.inl 1
          else Sum.inr ⟨site332To322 e.1, Finset.mem_erase.mpr ⟨by
            cases h : e.1 with
            | src => decide
            | snk => decide
            | site a k => fin_cases a <;> fin_cases k <;> first | decide | exact absurd h h0 | exact absurd h h1,
            Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩⟩
        left_inv := fun s => by
          cases s with
          | inl k => fin_cases k <;> rfl
          | inr e =>
            rcases e with ⟨ev, hev⟩; have hne := (Finset.mem_erase.mp hev).1
            cases ev with
            | src => rfl
            | snk => rfl
            | site a k =>
              fin_cases a <;> fin_cases k
              · rfl
              · rfl
              · exact absurd rfl hne
              · rfl
        right_inv := fun ⟨e, he⟩ => by
          cases e with
          | src => rfl
          | snk => rfl
          | site a k => fin_cases a <;> fin_cases k <;> rfl }
    unfold evalSubTNK
    change (∑ wB : LegAssign _ IntB, _) = ∑ wA : LegAssign Dom IntA, _
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun wB _ => ?_
    rw [← Equiv.prod_comp eB, Fintype.prod_sum_type, Fintype.prod_unique]
    dsimp only [eB, Equiv.coe_fn_mk, fuseArm1]; simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun mid _ => ?_
    rw [← Equiv.prod_comp eA, Fintype.prod_sum_type, Fin.prod_univ_two]
    have hVal : ∀ (l' : MultiArmLeg 3 theta322ArmLen) (hl1 : l' ∈ B.biUnion (multiArmThetaInc 3 theta322ArmLen))
        (hl2 : leg322To332 l' ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen)),
        ((if h : l' ∈ O_B then x ⟨l', h⟩ else wB ⟨l', Finset.mem_sdiff.mpr ⟨hl1, h⟩⟩) : Dom (leg322To332 l')) =
        ((if h : leg322To332 l' ∈ O_A then xA ⟨leg322To332 l', h⟩
          else eW (wB, mid) ⟨leg322To332 l', Finset.mem_sdiff.mpr ⟨hl2, h⟩⟩) : Dom (leg322To332 l')) := fun l' hl1 hl2 => by
      have hMemIff : leg322To332 l' ∈ O_A ↔ l' ∈ O_B := by
        rw [show O_A = O_B.image leg322To332 from hBdry, leg322To332_injective.mem_finset_image]
      by_cases hO : l' ∈ O_B
      · simp only [hO, hMemIff.mpr hO, ↓reduceDIte]; exact (hxA_at l' hO (hMemIff.mpr hO)).symm
      · simp only [hO, mt hMemIff.mp hO, ↓reduceDIte]
        have hEq := (congrFun (congrArg Prod.fst (eW.left_inv (wB, mid))) ⟨l', Finset.mem_sdiff.mpr ⟨hl1, hO⟩⟩).symm
        exact hEq
    congr 1
    · rw [mul_comm]; dsimp only [eA, Equiv.coe_fn_mk, multiSiteMat]; congr 1
      · congr 1; funext ⟨lv, hlv⟩
        by_cases h11 : lv = ⟨1, (⟨0, by decide⟩ : Fin (theta332ArmLen 1)).succ⟩
        · subst h11
          have hNotO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∉
              boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := (Finset.mem_sdiff.mp hMidInt).2
          have hEq1 : (⟨1, (⟨0, by decide⟩ : Fin (theta332ArmLen 1)).succ⟩ : MultiArmLeg 3 theta332ArmLen) = ⟨1, ⟨1, by decide⟩⟩ := rfl
          simp only [hEq1, hNotO, ↓reduceDIte, eW, Equiv.coe_fn_mk, cast_eq]
        · have h0 : lv = ⟨1, ⟨0, by decide⟩⟩ :=
            (Finset.mem_insert.mp hlv).resolve_right (fun h => h11 (Finset.mem_singleton.mp h))
          subst h0
          simp only [h11, ↓reduceDIte]
          exact hVal ⟨1, ⟨0, by decide⟩⟩ (Finset.mem_biUnion.mpr ⟨_, hInB, by decide⟩) (Finset.mem_biUnion.mpr ⟨_, hIn1, by decide⟩)
      · congr 1; funext ⟨lv, hlv⟩
        by_cases h12 : lv = ⟨1, (⟨1, by decide⟩ : Fin (theta332ArmLen 1)).succ⟩
        · subst h12
          simp only [↓reduceDIte]
          exact hVal ⟨1, ⟨1, by decide⟩⟩ (Finset.mem_biUnion.mpr ⟨_, hInB, by decide⟩) (Finset.mem_biUnion.mpr ⟨_, hIn1', by decide⟩)
        · have h1 : lv = ⟨1, ⟨1, by decide⟩⟩ :=
            (Finset.mem_insert.mp hlv).resolve_right (fun h => h12 (Finset.mem_singleton.mp h))
          subst h1
          have hNotO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∉
              boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := (Finset.mem_sdiff.mp hMidInt).2
          simp only [h12, hNotO, ↓reduceDIte, eW, Equiv.coe_fn_mk]
    · refine Finset.prod_congr rfl fun e _ => ?_
      have hne := (Finset.mem_erase.mp e.2).1
      apply hNonArm1 e.1 hne _ _ fun l' h1 h2 => hVal l' (Finset.mem_biUnion.mpr ⟨e.1, (Finset.mem_erase.mp e.2).2, h1⟩) (Finset.mem_biUnion.mpr ⟨_, (eA (Sum.inr e)).2, h2⟩)
  · -- Neither `.site 1 0` nor `.site 1 1` is in `A`: exact 1-to-1 site and wire bijection!
    have hNot1' : MultiArmSite.site 1 ⟨1, by decide⟩ ∉ A := mt hPair.mpr hIn1
    have hNotB : MultiArmSite.site 1 ⟨0, by decide⟩ ∉ B := fun h => by
      rcases Finset.mem_image.mp h with ⟨e, heA, hEq⟩
      cases e with | src => cases hEq | snk => cases hEq | site a k =>
        fin_cases a <;> fin_cases k <;> first | exact hIn1 heA | exact hNot1' heA | cases hEq
    have hIntEq : IntA = IntB.image leg322To332 := by
      ext l; simp only [IntA, IntB, Finset.mem_image, Finset.mem_sdiff, Finset.mem_biUnion]
      by_cases hlMid : l = ⟨1, ⟨1, by decide⟩⟩
      · subst hlMid; simp only [leg322To332_ne_mid, and_false, exists_false, iff_false, not_and]
        rintro ⟨e, heA, hle⟩; exfalso
        cases e with | src => exact absurd hle (by decide) | snk => exact absurd hle (by decide) | site a k =>
          fin_cases a <;> fin_cases k <;> first | exact hIn1 heA | exact hNot1' heA | exact absurd hle (by decide)
      · obtain ⟨l', rfl⟩ : ∃ l', leg322To332 l' = l := by
          rcases l with ⟨a, j⟩; fin_cases a <;> fin_cases j
          · exact ⟨⟨0, 0⟩, rfl⟩
          · exact ⟨⟨0, 1⟩, rfl⟩
          · exact ⟨⟨0, 2⟩, rfl⟩
          · exact ⟨⟨1, 0⟩, rfl⟩
          · exact absurd rfl hlMid
          · exact ⟨⟨1, 1⟩, rfl⟩
          · exact ⟨⟨2, 0⟩, rfl⟩
          · exact ⟨⟨2, 1⟩, rfl⟩
        simp only [leg322To332_injective.eq_iff, exists_eq_right]
        rw [show O_A = O_B.image leg322To332 from hBdry, leg322To332_injective.mem_finset_image]
        refine and_congr ?_ Iff.rfl
        constructor
        · rintro ⟨e, heA, hle⟩
          exact ⟨site332To322 e, Finset.mem_image.mpr ⟨e, heA, rfl⟩, leg322To332_inc_match e l' hle⟩
        · rintro ⟨e', he'B, hle'⟩
          rcases Finset.mem_image.mp he'B with ⟨e, heA, rfl⟩
          have hne1 : site332To322 e ≠ .site 1 ⟨0, by decide⟩ := fun h =>
            hNotB (h ▸ Finset.mem_image.mpr ⟨e, heA, rfl⟩)
          exact ⟨e, heA, leg322To332_inc_nonArm1 e l' hne1 hle'⟩
    let eW : LegAssign (fun l => Dom (leg322To332 l)) IntB ≃ LegAssign Dom IntA :=
      { toFun := fun wB leg =>
          have hEx := Finset.mem_image.mp (by rw [← hIntEq]; exact leg.2)
          cast (congrArg Dom hEx.choose_spec.2) (wB ⟨hEx.choose, hEx.choose_spec.1⟩)
        invFun := fun wA leg => wA ⟨leg322To332 leg.1, by rw [hIntEq]; exact Finset.mem_image_of_mem _ leg.2⟩
        left_inv := fun wB => funext fun ⟨l', hl'⟩ => by
          dsimp only
          have hEx := Finset.mem_image.mp (Finset.mem_image_of_mem leg322To332 hl')
          have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ IntB) (hb : b ∈ IntB),
              cast (congrArg (fun z => Dom (leg322To332 z)) hab) (wB ⟨a, ha⟩) = wB ⟨b, hb⟩ := by rintro _ _ rfl _ _; rfl
          exact hAux _ l' (leg322To332_injective hEx.choose_spec.2) _ hl'
        right_inv := fun wA => funext fun ⟨lv, hlv⟩ => by
          dsimp only
          have hEx := Finset.mem_image.mp (by rw [← hIntEq]; exact hlv)
          have hAux : ∀ (l₁ l₂ : MultiArmLeg 3 theta332ArmLen) (hl : l₁ = l₂) (h1 : l₁ ∈ IntA) (h2 : l₂ ∈ IntA),
              cast (congrArg Dom hl) (wA ⟨l₁, h1⟩) = wA ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
          exact hAux _ lv hEx.choose_spec.2 _ hlv }
    let eE : ↥B ≃ ↥A :=
      { toFun := fun e => ⟨site322To332NonArm1 e.1 (fun h => hNotB (h ▸ e.2)), by
          rcases e with ⟨ev, hev⟩; dsimp only
          rcases Finset.mem_image.mp hev with ⟨x, hx, hxEq⟩
          have hEq : site322To332NonArm1 ev (fun h => hNotB (h ▸ hev)) = x := by
            cases x with
            | src => subst hxEq; rfl
            | snk => subst hxEq; rfl
            | site a k => fin_cases a <;> fin_cases k <;> (subst hxEq; first | rfl | exact absurd hev hNotB)
          exact hEq ▸ hx⟩
        invFun := fun e => ⟨site332To322 e.1, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩
        left_inv := fun ⟨e, he⟩ => Subtype.ext <| by
          cases e with | src => rfl | snk => rfl | site a k => fin_cases a <;> fin_cases k <;> first | exact absurd he hNotB | rfl
        right_inv := fun ⟨e, he⟩ => Subtype.ext <| by
          cases e with | src => rfl | snk => rfl | site a k => fin_cases a <;> fin_cases k <;> first | exact absurd he hIn1 | exact absurd he hNot1' | rfl }
    unfold evalSubTNK; change (∑ wB : LegAssign _ IntB, _) = ∑ wA : LegAssign Dom IntA, _
    rw [← Equiv.sum_comp eW]
    refine Finset.sum_congr rfl fun wB _ => ?_; rw [← Equiv.prod_comp eE]
    refine Finset.prod_congr rfl fun e _ => ?_
    apply hNonArm1 e.1 (fun h => hNotB (h ▸ e.2)) _ _ fun l' h1 h2 => by
      have hMemIff : leg322To332 l' ∈ O_A ↔ l' ∈ O_B := by
        rw [show O_A = O_B.image leg322To332 from hBdry, leg322To332_injective.mem_finset_image]
      by_cases hO : l' ∈ O_B
      · have hO' : l' ∈ boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322) := hO
        have hOA' : leg322To332 l' ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := hMemIff.mpr hO
        simp only [hO', hOA', ↓reduceDIte]
        exact (hxA_at l' hO hOA').symm
      · have hO' : l' ∉ boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322) := hO
        have hOA' : leg322To332 l' ∉ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := mt hMemIff.mp hO
        simp only [hO', hOA', ↓reduceDIte]
        exact (congrFun (eW.left_inv wB) ⟨l', Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, h1⟩, hO⟩⟩).symm

/-- Lift a `Θ(3,2,2)` tensor assignment `T'` to `Θ(3,3,2)` by inserting an identity matrix at
`.site 1 0` (when `idFirst = true`) or at `.site 1 1` (when `idFirst = false`). -/
def liftArm1Dom (Dom' : MultiArmLeg 3 theta322ArmLen → Type) (idFirst : Bool) :
    MultiArmLeg 3 theta332ArmLen → Type
  | ⟨0, j⟩ => Dom' ⟨0, j⟩
  | ⟨1, ⟨0, _⟩⟩ => Dom' ⟨1, ⟨0, by decide⟩⟩
  | ⟨1, ⟨1, _⟩⟩ => match idFirst with | true => Dom' ⟨1, ⟨0, by decide⟩⟩ | false => Dom' ⟨1, ⟨1, by decide⟩⟩
  | ⟨1, ⟨2, _⟩⟩ => Dom' ⟨1, ⟨1, by decide⟩⟩
  | ⟨2, j⟩ => Dom' ⟨2, j⟩

@[instance_reducible] private def liftArm1DomFintype {Dom' : MultiArmLeg 3 theta322ArmLen → Type}
    [hF : ∀ l, Fintype (Dom' l)] (idFirst : Bool) : ∀ l, Fintype (liftArm1Dom Dom' idFirst l)
  | ⟨⟨0, _⟩, j⟩ => hF ⟨0, j⟩
  | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => hF ⟨1, ⟨0, by decide⟩⟩
  | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => match idFirst with | true => hF ⟨1, ⟨0, by decide⟩⟩ | false => hF ⟨1, ⟨1, by decide⟩⟩
  | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => hF ⟨1, ⟨1, by decide⟩⟩
  | ⟨⟨2, _⟩, j⟩ => hF ⟨2, j⟩

@[instance_reducible] private def liftArm1DomDecEq {Dom' : MultiArmLeg 3 theta322ArmLen → Type}
    [hD : ∀ l, DecidableEq (Dom' l)] (idFirst : Bool) : ∀ l, DecidableEq (liftArm1Dom Dom' idFirst l)
  | ⟨⟨0, _⟩, j⟩ => hD ⟨0, j⟩
  | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => hD ⟨1, ⟨0, by decide⟩⟩
  | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => match idFirst with | true => hD ⟨1, ⟨0, by decide⟩⟩ | false => hD ⟨1, ⟨1, by decide⟩⟩
  | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => hD ⟨1, ⟨1, by decide⟩⟩
  | ⟨⟨2, _⟩, j⟩ => hD ⟨2, j⟩

noncomputable def liftArm1 {K : Type} [Field K] {Dom' : MultiArmLeg 3 theta322ArmLen → Type}
    [∀ l, DecidableEq (Dom' l)] (idFirst : Bool)
    (T' : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e)) :
    ∀ e : MultiArmSite 3 theta332ArmLen,
      HNTensorK K (liftArm1Dom Dom' idFirst) (multiArmThetaInc 3 theta332ArmLen e)
  | .src => fun y => T' .src fun ⟨⟨a, j⟩, hl⟩ => match a, j with
      | ⟨0, _⟩, ⟨0, _⟩ => y ⟨⟨0, 0⟩, by decide⟩
      | ⟨1, _⟩, ⟨0, _⟩ => y ⟨⟨1, 0⟩, by decide⟩
      | ⟨2, _⟩, ⟨0, _⟩ => y ⟨⟨2, 0⟩, by decide⟩
      | ⟨0, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
      | ⟨0, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
      | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
      | ⟨2, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
  | .snk => fun y => T' .snk fun ⟨⟨a, j⟩, hl⟩ => match a, j with
      | ⟨0, _⟩, ⟨2, _⟩ => y ⟨⟨0, 2⟩, by decide⟩
      | ⟨1, _⟩, ⟨1, _⟩ => y ⟨⟨1, 2⟩, by decide⟩
      | ⟨2, _⟩, ⟨1, _⟩ => y ⟨⟨2, 1⟩, by decide⟩
      | ⟨0, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨0, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
      | ⟨1, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨2, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
  | .site 0 ⟨0, _⟩ => fun y => T' (.site 0 ⟨0, by decide⟩) fun ⟨⟨a, j⟩, hl⟩ => match a, j with
      | ⟨0, _⟩, ⟨0, _⟩ => y ⟨⟨0, 0⟩, by decide +revert⟩
      | ⟨0, _⟩, ⟨1, _⟩ => y ⟨⟨0, 1⟩, by decide +revert⟩
      | ⟨0, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
      | ⟨1, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
      | ⟨2, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨2, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
  | .site 0 ⟨1, _⟩ => fun y => T' (.site 0 ⟨1, by decide⟩) fun ⟨⟨a, j⟩, hl⟩ => match a, j with
      | ⟨0, _⟩, ⟨1, _⟩ => y ⟨⟨0, 1⟩, by decide +revert⟩
      | ⟨0, _⟩, ⟨2, _⟩ => y ⟨⟨0, 2⟩, by decide +revert⟩
      | ⟨0, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨1, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
      | ⟨2, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨2, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
  | .site 2 ⟨0, _⟩ => fun y => T' (.site 2 ⟨0, by decide⟩) fun ⟨⟨a, j⟩, hl⟩ => match a, j with
      | ⟨2, _⟩, ⟨0, _⟩ => y ⟨⟨2, 0⟩, by decide +revert⟩
      | ⟨2, _⟩, ⟨1, _⟩ => y ⟨⟨2, 1⟩, by decide +revert⟩
      | ⟨0, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨0, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
      | ⟨0, _⟩, ⟨2, _⟩ => absurd hl (by decide +revert)
      | ⟨1, _⟩, ⟨0, _⟩ => absurd hl (by decide +revert)
      | ⟨1, _⟩, ⟨1, _⟩ => absurd hl (by decide +revert)
  | .site 1 ⟨0, _⟩ => match idFirst with
      | true => fun y =>
          if (y ⟨⟨1, ⟨1, by decide⟩⟩, by decide +revert⟩ : Dom' ⟨1, 0⟩) =
              y ⟨⟨1, 0⟩, by decide +revert⟩ then 1 else 0
      | false => fun y =>
          multiSiteMat T' 1 ⟨0, by decide⟩
            (y ⟨⟨1, ⟨1, by decide⟩⟩, by decide +revert⟩)
            (y ⟨⟨1, 0⟩, by decide +revert⟩)
  | .site 1 ⟨1, _⟩ => match idFirst with
      | true => fun y =>
          multiSiteMat T' 1 ⟨0, by decide⟩
            (y ⟨⟨1, 2⟩, by decide +revert⟩)
            (y ⟨⟨1, ⟨1, by decide⟩⟩, by decide +revert⟩)
      | false => fun y =>
          if (y ⟨⟨1, 2⟩, by decide +revert⟩ : Dom' ⟨1, 1⟩) =
              y ⟨⟨1, ⟨1, by decide⟩⟩, by decide +revert⟩ then 1 else 0

lemma fuseArm1_liftArm1 {K : Type} [Field K] {Dom' : MultiArmLeg 3 theta322ArmLen → Type}
    [∀ l, Fintype (Dom' l)] [∀ l, DecidableEq (Dom' l)] (idFirst : Bool)
    (T' : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e)) :
    let : ∀ l, Fintype (liftArm1Dom Dom' idFirst l) := liftArm1DomFintype idFirst
    fuseArm1 (liftArm1 idFirst T') =
      reindexTensorDom (fun l => Equiv.cast (by rcases l with ⟨a, j⟩; fin_cases a <;> fin_cases j <;> rfl)) T' := by
  intro; funext e x
  cases e with
  | src =>
    simp only [fuseArm1, liftArm1, reindexTensorDom]
    congr 1; funext ⟨⟨a, j⟩, hl⟩; fin_cases a <;> fin_cases j <;> first | rfl | exact absurd hl (by decide)
  | snk =>
    simp only [fuseArm1, liftArm1, reindexTensorDom]
    congr 1; funext ⟨⟨a, j⟩, hl⟩; fin_cases a <;> fin_cases j <;> first | rfl | exact absurd hl (by decide)
  | site a k =>
    fin_cases a
    · fin_cases k <;> (simp only [fuseArm1, liftArm1, reindexTensorDom]; congr 1; funext ⟨⟨a', j'⟩, hl⟩; fin_cases a' <;> fin_cases j' <;> first | rfl | exact absurd hl (by decide))
    · fin_cases k
      dsimp only
      simp only [fuseArm1, reindexTensorDom]
      cases idFirst with
      | true =>
        change (∑ mid : Dom' ⟨1, 0⟩, multiSiteMat T' 1 ⟨0, by decide⟩ (x ⟨⟨1, 1⟩, by decide⟩) mid *
          (if mid = x ⟨⟨1, 0⟩, by decide⟩ then (1 : K) else 0)) = _
        refine (Fintype.sum_eq_single (x ⟨⟨1, 0⟩, by decide⟩ : Dom' ⟨1, 0⟩) fun mid hne => by
          split_ifs with hEq
          · exact absurd hEq hne
          · exact mul_zero _).trans ?_
        split_ifs with hEq
        · rw [mul_one]; dsimp only [multiSiteMat]; congr 1; funext ⟨⟨a', j'⟩, hl⟩
          fin_cases a' <;> fin_cases j' <;> first | rfl | exact absurd hl (by decide)
        · exact absurd rfl hEq
      | false =>
        change (∑ mid : Dom' ⟨1, 1⟩, (if x ⟨⟨1, 1⟩, by decide⟩ = mid then (1 : K) else 0) *
          multiSiteMat T' 1 ⟨0, by decide⟩ mid (x ⟨⟨1, 0⟩, by decide⟩)) = _
        refine (Fintype.sum_eq_single (x ⟨⟨1, 1⟩, by decide⟩ : Dom' ⟨1, 1⟩) fun mid hne => by simp only [hne.symm, ↓reduceIte, zero_mul]).trans ?_
        simp only [↓reduceIte, one_mul, multiSiteMat]; congr 1; funext ⟨⟨a', j'⟩, hl⟩
        fin_cases a' <;> fin_cases j' <;> first | rfl | exact absurd hl (by decide)
    · fin_cases k
      simp only [fuseArm1, liftArm1, reindexTensorDom]
      congr 1; funext ⟨⟨a', j'⟩, hl⟩; fin_cases a' <;> fin_cases j' <;> first | rfl | exact absurd hl (by decide)

/-- Helper: any connected separate-hub scope on `Θ(3,3,2)` that omits both hubs and hits arm `1`
must be `{.site 1 0}`, `{.site 1 1}`, or `{.site 1 0, .site 1 1}`. -/
private lemma theta332_conn_noHub_arm1 {A : Finset (MultiArmSite 3 theta332ArmLen)}
    (hConn : IsFactorConn (multiArmThetaInc 3 theta332ArmLen) A)
    (hNoSrc : MultiArmSite.src ∉ A) (hNoSnk : MultiArmSite.snk ∉ A)
    (hHit : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ∨ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) :
    A = {.site 1 ⟨0, by decide⟩} ∨ A = {.site 1 ⟨1, by decide⟩} ∨
      A = {.site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩} := by
  have hSub : A ⊆ {.site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩} := by
    intro e he
    have hStep : ∀ {u v : MultiArmSite 3 theta332ArmLen},
        Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) x y) u v →
        u ∈ ({.site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) →
        v ∈ ({.site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) := by
      intro u v hp; induction hp with
      | refl => exact id
      | @tail x y _ hxy ih =>
        intro hu; have hx := ih hu
        rcases hxy with ⟨_, hyA, ⟨l, hl⟩⟩
        have hNoHub : y ≠ .src ∧ y ≠ .snk := ⟨fun h => hNoSrc (h ▸ hyA), fun h => hNoSnk (h ▸ hyA)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> (cases y with
          | src => exact absurd rfl hNoHub.1 | snk => exact absurd rfl hNoHub.2
          | site a k => fin_cases a <;> fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hl (by revert l; decide))
    rcases hHit with h0 | h1
    · exact hStep (hConn.2 _ h0 e he) (by decide)
    · exact hStep (hConn.2 _ h1 e he) (by decide)
  by_cases h0 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A
  · by_cases h1 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A
    · right; right; ext x; exact ⟨fun hx => hSub hx, fun hx => by rcases Finset.mem_insert.mp hx with rfl | hx'; exact h0; rw [Finset.mem_singleton.mp hx']; exact h1⟩
    · left; ext x; simp only [Finset.mem_singleton]; exact ⟨fun hx => by rcases Finset.mem_insert.mp (hSub hx) with rfl | hx'; rfl; exact absurd (Finset.mem_singleton.mp hx' ▸ hx) h1, fun hx => hx ▸ h0⟩
  · have h1 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A := hHit.resolve_left h0
    right; left; ext x; simp only [Finset.mem_singleton]; exact ⟨fun hx => by rcases Finset.mem_insert.mp (hSub hx) with rfl | hx'; exact absurd hx h0; exact Finset.mem_singleton.mp hx', fun hx => hx ▸ h1⟩

/-- Helper: `site332To322` preserves `IsFactorConn` on any connected scope `A`. -/
private lemma isFactorConn_image_site332To322 {A : Finset (MultiArmSite 3 theta332ArmLen)}
    (hConn : IsFactorConn (multiArmThetaInc 3 theta332ArmLen) A) :
    IsFactorConn (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322) := by
  rcases hConn with ⟨⟨e₀, he₀⟩, hReach⟩
  refine ⟨⟨site332To322 e₀, Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩⟩, fun a' ha' b' hb' => ?_⟩
  rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
  have hAdjMap : ∀ u v : MultiArmSite 3 theta332ArmLen,
      FactorAdj (multiArmThetaInc 3 theta332ArmLen) u v →
      site332To322 u = site332To322 v ∨ FactorAdj (multiArmThetaInc 3 theta322ArmLen) (site332To322 u) (site332To322 v) := by
    intro u v ⟨l, hl⟩
    by_cases hMid : l = ⟨1, ⟨1, by decide⟩⟩
    · subst hMid
      have hOn1 : ∀ e : MultiArmSite 3 theta332ArmLen,
          (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e →
          site332To322 e = .site 1 ⟨0, by decide⟩ := by decide
      rcases Finset.mem_inter.mp hl with ⟨hu, hv⟩
      left; exact (hOn1 u hu).trans (hOn1 v hv).symm
    · obtain ⟨l', rfl⟩ : ∃ l', leg322To332 l' = l := by
        rcases l with ⟨a, j⟩; fin_cases a <;> fin_cases j
        · exact ⟨⟨0, 0⟩, rfl⟩
        · exact ⟨⟨0, 1⟩, rfl⟩
        · exact ⟨⟨0, 2⟩, rfl⟩
        · exact ⟨⟨1, 0⟩, rfl⟩
        · exact absurd rfl hMid
        · exact ⟨⟨1, 1⟩, rfl⟩
        · exact ⟨⟨2, 0⟩, rfl⟩
        · exact ⟨⟨2, 1⟩, rfl⟩
      rcases Finset.mem_inter.mp hl with ⟨hu, hv⟩
      right; exact ⟨l', Finset.mem_inter.mpr ⟨leg322To332_inc_match u l' hu, leg322To332_inc_match v l' hv⟩⟩
  have hWalk : ∀ {x y : MultiArmSite 3 theta332ArmLen},
      Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) u v) x y →
      Relation.ReflTransGen (fun u v => u ∈ A.image site332To322 ∧ v ∈ A.image site332To322 ∧ FactorAdj (multiArmThetaInc 3 theta322ArmLen) u v) (site332To322 x) (site332To322 y) := by
    intro x y hp; induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      rcases hAdjMap u v huv.2.2 with hEq | hAdj
      · exact hEq ▸ ih
      · exact Relation.ReflTransGen.tail ih ⟨Finset.mem_image.mpr ⟨u, huv.1, rfl⟩, Finset.mem_image.mpr ⟨v, huv.2.1, rfl⟩, hAdj⟩
  exact hWalk (hReach a ha b hb)

/-- **Field-Independent Paired-Cut Reduction (`singular332_pairedCut_reduces_theta322`, `18c-singular-arms.md`):**
Over **EVERY** field `K`, any separate-hub `Θ(3,3,2)` suite where every hub premise takes both or
neither interior site on one long arm `a ∈ {0, 1}` reduces **exactly** (both entailment and
width-`d` twin existence for every `d`) to a separate-hub `Θ(3,2,2)` suite! -/
theorem singular332_pairedCut_reduces_theta322 (K : Type) [Field K]
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hSep : IsSeparateHubThetaPrem 3 theta332ArmLen Prem)
    (a : Fin 3) (ha : a = 0 ∨ a = 1)
    (hPaired : ∀ A ∈ Prem, (MultiArmSite.src ∈ A ∨ MultiArmSite.snk ∈ A) →
      (MultiArmSite.site a ⟨0, by rcases ha with rfl | rfl <;> decide⟩ ∈ A ↔
       MultiArmSite.site a ⟨1, by rcases ha with rfl | rfl <;> decide⟩ ∈ A)) :
    ∃ Prem' : Finset (Finset (MultiArmSite 3 theta322ArmLen)),
      IsSeparateHubThetaPrem 3 theta322ArmLen Prem' ∧
      (HyperTNEntailsK K (multiArmThetaInc 3 theta332ArmLen) (exactPremSet (multiArmThetaInc 3 theta332ArmLen) Prem) ↔
       HyperTNEntailsK K (multiArmThetaInc 3 theta322ArmLen) (exactPremSet (multiArmThetaInc 3 theta322ArmLen) Prem')) ∧
      (∀ d : ℕ, TwinLE K (multiArmThetaInc 3 theta332ArmLen) Prem d ↔
                TwinLE K (multiArmThetaInc 3 theta322ArmLen) Prem' d) := by
  -- First prove for `a = 1`, then transfer `a = 0` via `theta332SwapSite`!
  have hArm1 : ∀ (P : Finset (Finset (MultiArmSite 3 theta332ArmLen))),
      IsSeparateHubThetaPrem 3 theta332ArmLen P →
      (∀ A ∈ P, (MultiArmSite.src ∈ A ∨ MultiArmSite.snk ∈ A) →
        (MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A)) →
      ∃ P' : Finset (Finset (MultiArmSite 3 theta322ArmLen)),
        IsSeparateHubThetaPrem 3 theta322ArmLen P' ∧
        (HyperTNEntailsK K (multiArmThetaInc 3 theta332ArmLen) (exactPremSet (multiArmThetaInc 3 theta332ArmLen) P) ↔
         HyperTNEntailsK K (multiArmThetaInc 3 theta322ArmLen) (exactPremSet (multiArmThetaInc 3 theta322ArmLen) P')) ∧
        (∀ d : ℕ, TwinLE K (multiArmThetaInc 3 theta332ArmLen) P d ↔
                  TwinLE K (multiArmThetaInc 3 theta322ArmLen) P' d) := by
    intro P hPsep hPpair
    let s0 : Finset (MultiArmSite 3 theta332ArmLen) := {.site 1 ⟨0, by decide⟩}
    let s1 : Finset (MultiArmSite 3 theta332ArmLen) := {.site 1 ⟨1, by decide⟩}
    let P' : Finset (Finset (MultiArmSite 3 theta322ArmLen)) :=
      ((P.filter fun A => A ≠ s0 ∧ A ≠ s1).image (fun A => A.image site332To322)) ∪
        (if s0 ∈ P ∧ s1 ∈ P then {{.site 1 ⟨0, by decide⟩}} else ∅)
    have hP'_sep : IsSeparateHubThetaPrem 3 theta322ArmLen P' := by
      intro B hB
      rcases Finset.mem_union.mp hB with hImg | hBoth
      · rcases Finset.mem_image.mp hImg with ⟨A, hAF, rfl⟩
        have hA := (Finset.mem_filter.mp hAF).1
        refine ⟨isFactorConn_image_site332To322 (hPsep A hA).1, fun ⟨hSrc, hSnk⟩ => (hPsep A hA).2 ⟨?_, ?_⟩⟩
        · rcases Finset.mem_image.mp hSrc with ⟨e, he, hEq⟩
          cases e with | src => exact he | snk => cases hEq | site a' k' => fin_cases a' <;> cases hEq
        · rcases Finset.mem_image.mp hSnk with ⟨e, he, hEq⟩
          cases e with | src => cases hEq | snk => exact he | site a' k' => fin_cases a' <;> cases hEq
      · split_ifs at hBoth with hS
        · rw [Finset.mem_singleton.mp hBoth]
          exact ⟨⟨⟨.site 1 ⟨0, by decide⟩, by simp⟩, fun u hu v hv => by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]⟩, by decide⟩
        · exact absurd hBoth (Finset.notMem_empty _)
    have hPairedOfFilt : ∀ A ∈ P, A ≠ s0 → A ≠ s1 →
        (MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) := by
      intro A hA hne0 hne1
      by_cases hHub : MultiArmSite.src ∈ A ∨ MultiArmSite.snk ∈ A
      · exact hPpair A hA hHub
      · push Not at hHub
        by_cases hHit : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ∨ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A
        · rcases theta332_conn_noHub_arm1 (hPsep A hA).1 hHub.1 hHub.2 hHit with h0 | h1 | h01
          · exact absurd h0 hne0
          · exact absurd h1 hne1
          · rw [h01]; simp
        · push Not at hHit; exact ⟨fun h => absurd h hHit.1, fun h => absurd h hHit.2⟩
    -- Forward: fusing a `Θ(3,3,2)` separating twin gives a `Θ(3,2,2)` separating twin with `card ≤ d`!
    have hFwd : ∀ {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e)),
        (∀ A ∈ P, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
                  evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) →
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₁ ∅ →
        (∀ B ∈ P', evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T₀) B (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B) =
                   evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T₁) B (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B)) ∧
        evalFullTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T₀) ∅ ≠
          evalFullTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T₁) ∅ := by
      intro Dom _ _ T₀ T₁ hPrem hGap
      have hFullEq : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e)),
          evalFullTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T) ∅ emptyLegAssign =
          evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T ∅ emptyLegAssign := fun T => by
        have hUniv : (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).image site332To322 = Finset.univ := by decide
        have hB322 : boundaryLegs (multiArmThetaInc 3 theta322ArmLen) Finset.univ = ∅ := by
          ext l; simp [boundaryLegs]
        have hB332 : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) Finset.univ = ∅ := by
          ext l; simp [boundaryLegs]
        have hF := evalSubTNK_fuseArm1 (K := K) (Dom := Dom) T Finset.univ (by simp)
          (cast (by rw [hUniv, hB322]) (emptyLegAssign : LegAssign (fun l => Dom (leg322To332 l)) ∅))
        unfold evalFullTNK
        have hC : ∀ {E L : Type} [DecidableEq L] (inc : E → Finset L) (D : L → Type) [∀ l, Fintype (D l)]
            (Tf : ∀ e, HNTensorK K D (inc e)) (S₁ S₂ : Finset E) (hS : S₁ = S₂) (O : Finset L) (hO : O = ∅) (x : LegAssign D O),
            evalSubTNK inc Tf S₁ O x = evalSubTNK inc Tf S₂ ∅ emptyLegAssign := by
          rintro _ _ _ _ _ _ _ _ _ rfl _ rfl x; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
        rw [hC _ _ _ _ Finset.univ hUniv _ (by rw [hUniv]; exact hB322) _] at hF
        rw [hF]; exact hC _ _ _ Finset.univ Finset.univ rfl _ hB332 _
      refine ⟨fun B hB => ?_, fun hEq => hGap <| funext fun x => by
        rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _), ← hFullEq T₀, ← hFullEq T₁]
        exact congrFun hEq emptyLegAssign⟩
      rcases Finset.mem_union.mp hB with hImg | hBoth
      · rcases Finset.mem_image.mp hImg with ⟨A, hAF, rfl⟩
        rcases Finset.mem_filter.mp hAF with ⟨hA, hne0, hne1⟩
        funext x; rw [evalSubTNK_fuseArm1 T₀ A (hPairedOfFilt A hA hne0 hne1) x,
                      evalSubTNK_fuseArm1 T₁ A (hPairedOfFilt A hA hne0 hne1) x, hPrem A hA]
      · split_ifs at hBoth with hS
        · rw [Finset.mem_singleton.mp hBoth]
          -- Both `{.site 1 0}` and `{.site 1 1}` agree, so `multiSiteMat` agrees at both, hence their product agrees!
          have hSingMat : ∀ k : Fin (theta332ArmLen 1), multiSiteMat T₀ 1 k = multiSiteMat T₁ 1 k := fun k => by
            have hkMem : ({.site 1 k} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ P := by fin_cases k; exact hS.1; exact hS.2
            have hB : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) {.site 1 k} = multiArmThetaInc 3 theta332ArmLen (.site 1 k) := by fin_cases k <;> decide
            have hEmp : ({.site 1 k} : Finset (MultiArmSite 3 theta332ArmLen)).biUnion (multiArmThetaInc 3 theta332ArmLen) \
                boundaryLegs (multiArmThetaInc 3 theta332ArmLen) {.site 1 k} = ∅ := by fin_cases k <;> decide
            have hEqT : T₀ (.site 1 k) = T₁ (.site 1 k) := funext fun y => by
              have hP := congrFun (hPrem {.site 1 k} hkMem) (fun leg => y ⟨leg.1, by rw [← hB]; exact leg.2⟩)
              have hS1 : ∀ T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e),
                  evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T {.site 1 k} (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) {.site 1 k})
                    (fun leg => y ⟨leg.1, by rw [← hB]; exact leg.2⟩) = T (.site 1 k) y := fun T => by
                unfold evalSubTNK
                let w0 : LegAssign Dom (({.site 1 k} : Finset (MultiArmSite 3 theta332ArmLen)).biUnion (multiArmThetaInc 3 theta332ArmLen) \
                    boundaryLegs (multiArmThetaInc 3 theta332ArmLen) {.site 1 k}) := fun l => absurd (by rw [← hEmp]; exact l.2) (Finset.notMem_empty _)
                rw [Finset.sum_eq_single w0 (fun _ _ hne => absurd (funext fun l => absurd (by rw [← hEmp]; exact l.2) (Finset.notMem_empty _)) hne) (fun h => absurd (Finset.mem_univ _) h),
                    show (Finset.univ : Finset ↥({.site 1 k} : Finset (MultiArmSite 3 theta332ArmLen))) = {⟨.site 1 k, Finset.mem_singleton_self _⟩} by
                      ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact Finset.mem_singleton.mp he,
                    Finset.prod_singleton]
                congr 1; funext ⟨l, hl⟩; simp [hB, hl]
              rwa [hS1 T₀, hS1 T₁] at hP
            ext xOut xIn; simp [multiSiteMat, hEqT]
          funext x; unfold evalSubTNK
          refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => ?_
          rcases e with ⟨ev, hev⟩; have heq := Finset.mem_singleton.mp hev; subst heq
          change (∑ mid : Dom ⟨1, ⟨1, by decide⟩⟩,
              multiSiteMat T₀ 1 ⟨1, by decide⟩ _ mid * multiSiteMat T₀ 1 ⟨0, by decide⟩ mid _) =
            (∑ mid : Dom ⟨1, ⟨1, by decide⟩⟩,
              multiSiteMat T₁ 1 ⟨1, by decide⟩ _ mid * multiSiteMat T₁ 1 ⟨0, by decide⟩ mid _)
          rw [hSingMat ⟨1, by decide⟩, hSingMat ⟨0, by decide⟩]
        · exact absurd hBoth (Finset.notMem_empty _)
    -- Backward: lifting a `Θ(3,2,2)` separating twin with `idFirst := decide (s1 ∉ P)` gives a `Θ(3,3,2)` twin!
    have hBwd : ∀ {Dom' : MultiArmLeg 3 theta322ArmLen → Type} [∀ l, Fintype (Dom' l)] [∀ l, DecidableEq (Dom' l)]
        (T'₀ T'₁ : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e)),
        (∀ B ∈ P', evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ B (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B) =
                   evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ B (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B)) →
        evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ ∅ →
        let idFirst : Bool := decide (s1 ∉ P)
        let : ∀ l, Fintype (liftArm1Dom Dom' idFirst l) := liftArm1DomFintype idFirst
        (∀ A ∈ P, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 idFirst T'₀) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
                  evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 idFirst T'₁) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 idFirst T'₀) ∅ ≠
          evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 idFirst T'₁) ∅ := by
      intro Dom' _ _ T'₀ T'₁ hPrem' hGap' idFirst
      let : ∀ l, Fintype (liftArm1Dom Dom' idFirst l) := liftArm1DomFintype idFirst
      have hEvalRe : ∀ (T' : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e))
          (A : Finset (MultiArmSite 3 theta332ArmLen))
          (hP : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A)
          (x : LegAssign (liftArm1Dom Dom' idFirst) (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)),
          evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 idFirst T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x =
          evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T' (A.image site332To322)
            (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))
            (fun leg => cast (by rcases leg with ⟨⟨a', j'⟩, _⟩; fin_cases a' <;> fin_cases j' <;> rfl)
              (x ⟨leg322To332 leg.1, by rw [boundaryLegs_fuseArm1 A hP]; exact Finset.mem_image_of_mem _ leg.2⟩)) := by
        intro T' A hP x
        let x' : LegAssign (fun l => liftArm1Dom Dom' idFirst (leg322To332 l))
            (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) :=
          fun leg => x ⟨leg322To332 leg.1, by rw [boundaryLegs_fuseArm1 A hP]; exact Finset.mem_image_of_mem _ leg.2⟩
        have hF := evalSubTNK_fuseArm1 (liftArm1 idFirst T') A hP x'
        have hF' : evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 (liftArm1 idFirst T')) (A.image site332To322)
            (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) x' =
          evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 idFirst T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x := by
          rw [hF]; congr 1; funext ⟨lv, hlv⟩
          have hMem : lv ∈ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image leg322To332 := by
            rw [← boundaryLegs_fuseArm1 A hP]; exact hlv
          have hSpec := (Finset.mem_image.mp hMem).choose_spec
          have hAux : ∀ (l₁ l₂ : MultiArmLeg 3 theta332ArmLen) (hl : l₁ = l₂)
              (h1 : l₁ ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)
              (h2 : l₂ ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A),
              cast (congrArg (liftArm1Dom Dom' idFirst) hl) (x ⟨l₁, h1⟩) = x ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
          exact hAux _ lv hSpec.2 _ hlv
        rw [← hF', fuseArm1_liftArm1 idFirst T', evalSubTNK_reindexTensorDom]
        exact congrArg _ (funext fun ⟨⟨a', j'⟩, hl⟩ => by fin_cases a' <;> fin_cases j' <;> rfl)
      have hFullLift : ∀ T', evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 idFirst T') ∅ emptyLegAssign =
          evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T' ∅ emptyLegAssign := fun T' => by
        have hUniv : (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).image site332To322 = Finset.univ := by decide
        have hB322 : boundaryLegs (multiArmThetaInc 3 theta322ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
        have hB332 : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
        have hE := hEvalRe T' Finset.univ (by simp) (cast (by rw [hB332]) emptyLegAssign)
        unfold evalFullTNK
        have hC : ∀ {E L : Type} [DecidableEq L] (inc : E → Finset L) (D : L → Type) [∀ l, Fintype (D l)]
            (Tf : ∀ e, HNTensorK K D (inc e)) (S₁ S₂ : Finset E) (hS : S₁ = S₂) (O : Finset L) (hO : O = ∅) (x : LegAssign D O),
            evalSubTNK inc Tf S₁ O x = evalSubTNK inc Tf S₂ ∅ emptyLegAssign := by
          rintro _ _ _ _ _ _ _ _ _ rfl _ rfl x; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
        rw [hC _ _ _ Finset.univ Finset.univ rfl _ hB332 _] at hE
        rw [hE]; exact hC _ _ _ _ Finset.univ hUniv _ (by rw [hUniv]; exact hB322) _
      refine ⟨fun A hA => ?_, fun hEq => hGap' <| funext fun x => by
        rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _), ← hFullLift T'₀, ← hFullLift T'₁]
        exact congrFun hEq emptyLegAssign⟩
      by_cases hA0 : A = s0
      · subst hA0; funext x
        by_cases hs1 : s1 ∈ P
        · have hMidEq : T'₀ (.site 1 ⟨0, by decide⟩) = T'₁ (.site 1 ⟨0, by decide⟩) := funext fun y => by
            have hMem : ({.site 1 ⟨0, by decide⟩} : Finset (MultiArmSite 3 theta322ArmLen)) ∈ P' := by simp [P', hA, hs1]
            have hB : boundaryLegs (multiArmThetaInc 3 theta322ArmLen) {.site 1 ⟨0, Nat.zero_lt_one⟩} =
                multiArmThetaInc 3 theta322ArmLen (.site 1 ⟨0, Nat.zero_lt_one⟩) := by decide
            have hEmp : ({.site 1 ⟨0, Nat.zero_lt_one⟩} : Finset (MultiArmSite 3 theta322ArmLen)).biUnion (multiArmThetaInc 3 theta322ArmLen) \
                boundaryLegs (multiArmThetaInc 3 theta322ArmLen) {.site 1 ⟨0, Nat.zero_lt_one⟩} = ∅ := by decide
            have hS1 : ∀ T' : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e),
                evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T' {.site 1 ⟨0, Nat.zero_lt_one⟩}
                  (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) {.site 1 ⟨0, Nat.zero_lt_one⟩})
                  (fun leg => y ⟨leg.1, by rw [← hB]; exact leg.2⟩) =
                T' (.site 1 ⟨0, Nat.zero_lt_one⟩) y := by
              intro T'
              unfold evalSubTNK
              let w0 : LegAssign Dom' (({.site 1 ⟨0, Nat.zero_lt_one⟩} : Finset (MultiArmSite 3 theta322ArmLen)).biUnion (multiArmThetaInc 3 theta322ArmLen) \
                  boundaryLegs (multiArmThetaInc 3 theta322ArmLen) {.site 1 ⟨0, Nat.zero_lt_one⟩}) :=
                fun l => absurd (by rw [← hEmp]; exact l.2) (Finset.notMem_empty _)
              rw [Finset.sum_eq_single w0 (fun _ _ hne => absurd (funext fun l => absurd (by rw [← hEmp]; exact l.2) (Finset.notMem_empty _)) hne) (fun h => absurd (Finset.mem_univ _) h),
                  show (Finset.univ : Finset ↥({.site 1 ⟨0, Nat.zero_lt_one⟩} : Finset (MultiArmSite 3 theta322ArmLen))) = {⟨.site 1 ⟨0, Nat.zero_lt_one⟩, Finset.mem_singleton_self _⟩} by
                    ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact Finset.mem_singleton.mp he,
                  Finset.prod_singleton]
              congr 1; funext ⟨l, hl⟩; simp [hB, hl]
            have hP := congrFun (hPrem' _ hMem) (fun leg => y ⟨leg.1, by rw [← hB]; exact leg.2⟩)
            rwa [hS1 T'₀, hS1 T'₁] at hP
          have hid : idFirst = false := by simp [idFirst, hs1]
          unfold evalSubTNK
          refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => ?_
          rcases e with ⟨ev, hev⟩; have heq := Finset.mem_singleton.mp hev; subst heq
          have hLiftEq : ∀ (b : Bool) (_ : b = false)
              (y : LegAssign (liftArm1Dom Dom' b) (multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨0, by decide⟩))),
              liftArm1 b T'₀ (.site 1 ⟨0, by decide⟩) y = liftArm1 b T'₁ (.site 1 ⟨0, by decide⟩) y := by
            rintro _ rfl y; simp only [liftArm1, multiSiteMat, hMidEq]
          exact hLiftEq idFirst hid _
        · have hid : idFirst = true := by simp [idFirst, hs1]
          unfold evalSubTNK
          refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => ?_
          rcases e with ⟨ev, hev⟩; have heq := Finset.mem_singleton.mp hev; subst heq
          have hLiftEq : ∀ (b : Bool) (_ : b = true)
              (y : LegAssign (liftArm1Dom Dom' b) (multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨0, by decide⟩))),
              liftArm1 b T'₀ (.site 1 ⟨0, by decide⟩) y = liftArm1 b T'₁ (.site 1 ⟨0, by decide⟩) y := by
            rintro _ rfl y; rfl
          exact hLiftEq idFirst hid _
      · by_cases hA1 : A = s1
        · subst hA1; funext x
          have hid : idFirst = false := by simp [idFirst, hA]
          unfold evalSubTNK
          refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => ?_
          rcases e with ⟨ev, hev⟩; have heq := Finset.mem_singleton.mp hev; subst heq
          have hLiftEq : ∀ (b : Bool) (_ : b = false)
              (y : LegAssign (liftArm1Dom Dom' b) (multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨1, by decide⟩))),
              liftArm1 b T'₀ (.site 1 ⟨1, by decide⟩) y = liftArm1 b T'₁ (.site 1 ⟨1, by decide⟩) y := by
            rintro _ rfl y; rfl
          exact hLiftEq idFirst hid _
        · funext x
          rw [hEvalRe T'₀ A (hPairedOfFilt A hA hA0 hA1) x, hEvalRe T'₁ A (hPairedOfFilt A hA hA0 hA1) x]
          have hMem : A.image site332To322 ∈ P' := Finset.mem_union_left _ <| Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hA0, hA1⟩, rfl⟩
          exact congrFun (hPrem' _ hMem) _
    refine ⟨P', hP'_sep, ?_, ?_⟩
    · rw [hyperTNEntailsK_exactPremSet_iff, hyperTNEntailsK_exactPremSet_iff]
      constructor
      · intro hEnt Dom' _ _ T'₀ T'₁ hPrem'
        by_contra hGap'
        let idFirst : Bool := decide (s1 ∉ P)
        let : ∀ l, Fintype (liftArm1Dom Dom' idFirst l) := liftArm1DomFintype idFirst
        let : ∀ l, DecidableEq (liftArm1Dom Dom' idFirst l) := liftArm1DomDecEq idFirst
        have hB := hBwd T'₀ T'₁ hPrem' hGap'
        exact hB.2 (hEnt (liftArm1Dom Dom' idFirst) (liftArm1 idFirst T'₀) (liftArm1 idFirst T'₁) hB.1)
      · intro hEnt' Dom _ _ T₀ T₁ hPrem
        by_contra hGap
        have hF := hFwd T₀ T₁ hPrem hGap
        exact hF.2 (hEnt' (fun l => Dom (leg322To332 l)) (fuseArm1 T₀) (fuseArm1 T₁) hF.1)
    · intro d; constructor
      · rintro ⟨Dom, hF, hD, hDim, T₀, T₁, hPrem, hGap⟩
        have hFw := hFwd T₀ T₁ hPrem hGap
        exact ⟨fun l => Dom (leg322To332 l), fun l => hF (leg322To332 l), fun l => hD (leg322To332 l),
          fun l => hDim (leg322To332 l), fuseArm1 T₀, fuseArm1 T₁, hFw.1, hFw.2⟩
      · rintro ⟨Dom', hF, hD, hDim, T'₀, T'₁, hPrem', hGap'⟩
        let idFirst : Bool := decide (s1 ∉ P)
        let : ∀ l, Fintype (liftArm1Dom Dom' idFirst l) := liftArm1DomFintype idFirst
        let : ∀ l, DecidableEq (liftArm1Dom Dom' idFirst l) := liftArm1DomDecEq idFirst
        have hBw := hBwd T'₀ T'₁ hPrem' hGap'
        refine ⟨liftArm1Dom Dom' idFirst, inferInstance, inferInstance, ?_, liftArm1 idFirst T'₀, liftArm1 idFirst T'₁, hBw.1, hBw.2⟩
        intro ⟨a', j'⟩
        have ha3 : a' = 0 ∨ a' = 1 ∨ a' = 2 := by fin_cases a' <;> simp
        rcases ha3 with rfl | rfl | rfl
        · have hj3 : j' = ⟨0, by decide⟩ ∨ j' = ⟨1, by decide⟩ ∨ j' = ⟨2, by decide⟩ := by fin_cases j' <;> simp
          rcases hj3 with rfl | rfl | rfl
          · exact hDim ⟨0, 0⟩
          · exact hDim ⟨0, 1⟩
          · exact hDim ⟨0, 2⟩
        · have hj3 : j' = ⟨0, by decide⟩ ∨ j' = ⟨1, by decide⟩ ∨ j' = ⟨2, by decide⟩ := by fin_cases j' <;> simp
          rcases hj3 with rfl | rfl | rfl
          · exact hDim ⟨1, 0⟩
          · have hCard11 : ∀ b : Bool,
                @Fintype.card (liftArm1Dom Dom' b ⟨1, ⟨1, by decide⟩⟩) (liftArm1DomFintype b ⟨1, ⟨1, by decide⟩⟩) ≤ d := by
              intro b; cases b
              · exact hDim ⟨1, 1⟩
              · exact hDim ⟨1, 0⟩
            exact hCard11 idFirst
          · exact hDim ⟨1, 1⟩
        · have hj2 : j' = ⟨0, by decide⟩ ∨ j' = ⟨1, by decide⟩ := by fin_cases j' <;> simp
          rcases hj2 with rfl | rfl
          · exact hDim ⟨2, 0⟩
          · exact hDim ⟨2, 1⟩
  rcases ha with rfl | rfl
  · -- Reduce `a = 0` to `a = 1` via `theta332SwapSite`!
    have hIso := hyperTN_iso_transfer (K := K) theta332SwapSite theta332SwapLeg theta332Swap_inc Prem
    let P1 := Prem.image (fun A => A.map theta332SwapSite.toEmbedding)
    have hP1sep : IsSeparateHubThetaPrem 3 theta332ArmLen P1 := fun B hB => by
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      refine ⟨(hIso.2.1 A).mpr (hSep A hA).1, fun ⟨hSrc, hSnk⟩ => (hSep A hA).2 ⟨?_, ?_⟩⟩
      · rcases Finset.mem_map.mp hSrc with ⟨e, he, hEq⟩; cases e with | src => exact he | snk => cases hEq | site a' k' => fin_cases a' <;> cases hEq
      · rcases Finset.mem_map.mp hSnk with ⟨e, he, hEq⟩; cases e with | src => cases hEq | snk => exact he | site a' k' => fin_cases a' <;> cases hEq
    have hP1pair : ∀ B ∈ P1, (MultiArmSite.src ∈ B ∨ MultiArmSite.snk ∈ B) →
        (MultiArmSite.site 1 ⟨0, by decide⟩ ∈ B ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ B) := by
      intro B hB hHub; rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      have hHubA : MultiArmSite.src ∈ A ∨ MultiArmSite.snk ∈ A := by
        rcases hHub with h | h
        · left; rcases Finset.mem_map.mp h with ⟨e, he, hEq⟩; cases e with | src => exact he | snk => cases hEq | site a' k' => fin_cases a' <;> cases hEq
        · right; rcases Finset.mem_map.mp h with ⟨e, he, hEq⟩; cases e with | src => cases hEq | snk => exact he | site a' k' => fin_cases a' <;> cases hEq
      have hMapIff : ∀ k : Fin (theta332ArmLen 1), MultiArmSite.site 1 k ∈ A.map theta332SwapSite.toEmbedding ↔ MultiArmSite.site 0 k ∈ A := fun k => by
        rw [Finset.mem_map]; constructor
        · rintro ⟨e, he, hEq⟩
          have heEq : e = .site 0 k := theta332SwapSite.injective (hEq.trans (by fin_cases k <;> rfl))
          exact heEq ▸ he
        · intro hk; exact ⟨.site 0 k, hk, by fin_cases k <;> rfl⟩
      rw [hMapIff ⟨0, by decide⟩, hMapIff ⟨1, by decide⟩]; exact hPaired A hA hHubA
    rcases hArm1 P1 hP1sep hP1pair with ⟨Prem', hSep', hEnt', hTwin'⟩
    exact ⟨Prem', hSep', hIso.2.2.1.symm.trans hEnt', fun d => (hIso.2.2.2 d).symm.trans (hTwin' d)⟩
  · exact hArm1 Prem hSep hPaired

/-- **HEADLINE THEOREM 2B (`singular332_pairedCut_cutoff_two`, `18c-singular-arms.md`):**
Given `Theta322SeparateCutoffTwo K`, every separate-hub `Θ(3,3,2)` suite whose hub premises take
both or neither site on some long arm has sharp uniform cutoff `2`! -/
theorem singular332_pairedCut_cutoff_two (K : Type) [Field K]
    (h322 : Theta322SeparateCutoffTwo K)
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hSep : IsSeparateHubThetaPrem 3 theta332ArmLen Prem)
    (a : Fin 3) (ha : a = 0 ∨ a = 1)
    (hPaired : ∀ A ∈ Prem, (MultiArmSite.src ∈ A ∨ MultiArmSite.snk ∈ A) →
      (MultiArmSite.site a ⟨0, by rcases ha with rfl | rfl <;> decide⟩ ∈ A ↔
       MultiArmSite.site a ⟨1, by rcases ha with rfl | rfl <;> decide⟩ ∈ A)) :
    ¬ HyperTNEntailsK K (multiArmThetaInc 3 theta332ArmLen)
        (exactPremSet (multiArmThetaInc 3 theta332ArmLen) Prem) ↔
      TwinLE K (multiArmThetaInc 3 theta332ArmLen) Prem 2 := by
  rcases singular332_pairedCut_reduces_theta322 K Prem hSep a ha hPaired with ⟨Prem', hSep', hEnt, hTwin⟩
  rw [hEnt, hTwin 2]
  exact h322 Prem' hSep'

/-! ### Image Factorization & Observed-Singleton Shortening (`18c-singular-arms.md`) -/

/-- Exact image factorization `A = ι * π` with `ι_L * ι = 1` and `π * π_R = 1` for any nonzero
rectangular matrix `A : Matrix W V K` over any field `K` (`1 ≤ r ≤ min |W| |V|`). -/
lemma matrix_image_factorization {K V W : Type} [Field K] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (A : Matrix W V K) (hNe0 : A ≠ 0) :
    ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Fintype.card V ∧ r ≤ Fintype.card W ∧
      ∃ (ι : Matrix W (Fin r) K) (π : Matrix (Fin r) V K)
        (ι_L : Matrix (Fin r) W K) (π_R : Matrix V (Fin r) K),
        ι * π = A ∧ ι_L * ι = 1 ∧ π * π_R = 1 := by
  let U : Submodule K (W → K) := LinearMap.range A.mulVecLin
  let r := Module.finrank K U
  have hrPos : 1 ≤ r := by
    by_contra h0; push Not at h0
    have hr0 : r = 0 := by omega
    have hSub : Subsingleton U := Module.finrank_zero_iff.mp hr0
    apply hNe0; ext w v
    have hMem : A.mulVec (Pi.single v 1) ∈ U := ⟨Pi.single v 1, rfl⟩
    have hZero : (⟨A.mulVec (Pi.single v 1), hMem⟩ : U) = 0 := Subsingleton.elim _ _
    have hEq := congrFun (congrArg Subtype.val hZero) w
    dsimp only [ZeroMemClass.coe_zero, Pi.zero_apply] at hEq
    rw [mulVec_single_one] at hEq; exact hEq
  have hrW : r ≤ Fintype.card W := by
    calc r = Module.finrank K U := rfl
      _ ≤ Module.finrank K (W → K) := Submodule.finrank_le U
      _ = Fintype.card W := Module.finrank_fintype_fun_eq_card K
  have hrV : r ≤ Fintype.card V := Matrix.rank_le_card_width A
  let bU : Module.Basis (Fin r) K U := Module.finBasis K U
  rcases Submodule.exists_isCompl U with ⟨C, hCompl⟩
  let proj : (W → K) →ₗ[K] U := Submodule.projectionOnto U C hCompl
  let ι : Matrix W (Fin r) K := fun w k => (bU k).1 w
  let ι_L : Matrix (Fin r) W K := fun k w => bU.repr (proj (Pi.single w 1)) k
  let π : Matrix (Fin r) V K := ι_L * A
  let preVec : Fin r → (V → K) := fun k => Classical.choose (bU k).2
  have hPreVec : ∀ k : Fin r, A.mulVec (preVec k) = (bU k).1 := fun k => Classical.choose_spec (bU k).2
  let π_R : Matrix V (Fin r) K := fun v k => preVec k v
  have hιL_mulVec : ∀ y : W → K, ι_L.mulVec y = fun k => bU.repr (proj y) k := fun y => funext fun k => by
    simp only [Matrix.mulVec, dotProduct, ι_L]
    have hy : y = ∑ w : W, y w • Pi.single w (1 : K) := vec_eq_sum_single y
    have hSumApply : ∀ (s : Finset W) (f : W → (Fin r →₀ K)), (∑ w ∈ s, f w) k = ∑ w ∈ s, f w k :=
      fun s f => Finset.induction_on s (by simp) fun a s ha ih => by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    have h1 := congrArg (fun z => (bU.repr (proj z)) k) hy
    simp only [map_sum, map_smul, hSumApply, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  have hRet : ∀ y ∈ U, ι.mulVec (ι_L.mulVec y) = y := fun y hy => by
    rw [hιL_mulVec y]; funext w
    simp only [Matrix.mulVec, dotProduct, ι, proj, Submodule.projectionOnto_apply_left hCompl ⟨y, hy⟩]
    have hsr := congrFun (congrArg Subtype.val (bU.sum_repr ⟨y, hy⟩)) w
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsr
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hsr
  have hιLι : ι_L * ι = 1 := by
    ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (hιL_mulVec (bU k₂).1) k₁
    simp only [Matrix.mulVec, dotProduct, proj, Submodule.projectionOnto_apply_left hCompl (bU k₂),
      Module.Basis.repr_self, Finsupp.single_apply] at h1
    rw [show (∑ w : W, ι_L k₁ w * ι w k₂) = ∑ w : W, ι_L k₁ w * (bU k₂).1 w from rfl, h1]
    by_cases h : k₁ = k₂ <;> simp [h, eq_comm]
  have hιπ : ι * π = A := by
    ext w v
    have hCol : (A.mulVec (Pi.single v 1)) ∈ U := ⟨Pi.single v 1, rfl⟩
    have h1 := congrFun (hRet _ hCol) w
    rw [Matrix.mulVec_mulVec] at h1
    have h2 : (ι * ι_L * A).mulVec (Pi.single v 1) w = A.mulVec (Pi.single v 1) w := by
      rw [← Matrix.mulVec_mulVec]; exact h1
    rw [mulVec_single_one, mulVec_single_one, Matrix.mul_assoc] at h2; exact h2
  have hππR : π * π_R = 1 := by
    have hAπR : A * π_R = ι := by
      ext w k; simp only [π_R, ι]
      exact congrFun (hPreVec k) w
    rw [show π = ι_L * A from rfl, Matrix.mul_assoc, hAπR, hιLι]
  exact ⟨r, hrPos, hrV, hrW, ι, π, ι_L, π_R, hιπ, hιLι, hππR⟩

private def legMapSnk : MultiArmLeg 3 theta322ArmLen → MultiArmLeg 3 theta332ArmLen
  | ⟨0, j⟩ => ⟨0, j⟩
  | ⟨1, ⟨0, _⟩⟩ => ⟨1, ⟨1, by decide⟩⟩
  | ⟨1, ⟨1, _⟩⟩ => ⟨1, ⟨2, by decide⟩⟩
  | ⟨2, j⟩ => ⟨2, j⟩

private lemma legMapSnk_injective : Function.Injective legMapSnk := by
  intro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | cases h

private lemma legMapSnk_ne_10 : ∀ l' : MultiArmLeg 3 theta322ArmLen,
    legMapSnk l' ≠ (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) := by decide

private lemma legMapSnk_inc_iff :
    ∀ (e : MultiArmSite 3 theta332ArmLen) (l' : MultiArmLeg 3 theta322ArmLen),
      e ≠ .src → e ≠ .site 1 ⟨0, by decide⟩ →
      (legMapSnk l' ∈ multiArmThetaInc 3 theta332ArmLen e ↔
       l' ∈ multiArmThetaInc 3 theta322ArmLen (site332To322 e)) := by decide

private lemma leg322To332_inc_ne10 :
    ∀ (e : MultiArmSite 3 theta332ArmLen) (l' : MultiArmLeg 3 theta322ArmLen),
      l' ≠ ⟨1, ⟨0, by decide⟩⟩ →
      leg322To332 l' ∈ multiArmThetaInc 3 theta332ArmLen e →
      e ≠ .site 1 ⟨0, by decide⟩ ∧ l' ∈ multiArmThetaInc 3 theta322ArmLen (site332To322 e) := by decide

private lemma leg322To332_inc_ne10_back :
    ∀ (e' : MultiArmSite 3 theta322ArmLen) (l' : MultiArmLeg 3 theta322ArmLen),
      l' ≠ ⟨1, ⟨0, by decide⟩⟩ →
      l' ∈ multiArmThetaInc 3 theta322ArmLen e' →
      ∃ e : MultiArmSite 3 theta332ArmLen,
        site332To322 e = e' ∧ e ≠ .site 1 ⟨0, by decide⟩ ∧
        leg322To332 l' ∈ multiArmThetaInc 3 theta332ArmLen e := by decide

private def mapObsArm1Zero (A : Finset (MultiArmSite 3 theta332ArmLen)) :
    Finset (MultiArmSite 3 theta322ArmLen) :=
  if MultiArmSite.src ∈ A then (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322
  else A.image site332To322

private lemma singular332_obs_srcPrefix (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hConn : IsFactorConn (multiArmThetaInc 3 theta332ArmLen) A)
    (hSrc : MultiArmSite.src ∈ A) (hNoSnk : MultiArmSite.snk ∉ A)
    (h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) :
    MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A := by
  have hStep : ∀ {u v : MultiArmSite 3 theta332ArmLen},
      Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) x y) u v →
      u = .site 1 ⟨1, by decide⟩ → v ≠ .site 1 ⟨1, by decide⟩ → MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A := by
    intro u v hp; induction hp with
    | refl => intro h1 h2; exact absurd h1 h2
    | @tail x y _ hxy ih =>
      intro hu hy
      by_cases hx : x = .site 1 ⟨1, by decide⟩
      · subst hx; rcases hxy with ⟨_, hyA, ⟨l, hl⟩⟩
        cases y with
        | src => exact absurd hl (by revert l; decide)
        | snk => exact absurd hyA hNoSnk
        | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hyA | exact absurd rfl hy | exact absurd hl (by revert l; decide)
      · exact ih hu hx
  exact hStep (hConn.2 _ h11 .src hSrc) rfl (by decide)

private lemma singular332_obs_snkSuffix (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hConn : IsFactorConn (multiArmThetaInc 3 theta332ArmLen) A)
    (hSnk : MultiArmSite.snk ∈ A) (hNoSrc : MultiArmSite.src ∉ A)
    (h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A) :
    MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A := by
  have hStep : ∀ {u v : MultiArmSite 3 theta332ArmLen},
      Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) x y) u v →
      u = .site 1 ⟨0, by decide⟩ → v ≠ .site 1 ⟨0, by decide⟩ → MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A := by
    intro u v hp; induction hp with
    | refl => intro h1 h2; exact absurd h1 h2
    | @tail x y _ hxy ih =>
      intro hu hy
      by_cases hx : x = .site 1 ⟨0, by decide⟩
      · subst hx; rcases hxy with ⟨_, hyA, ⟨l, hl⟩⟩
        cases y with
        | src => exact absurd hyA hNoSrc
        | snk => exact absurd hl (by revert l; decide)
        | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hyA | exact absurd rfl hy | exact absurd hl (by revert l; decide)
      · exact ih hu hx
  exact hStep (hConn.2 _ h10 .snk hSnk) rfl (by decide)

private def shortArm1Dom (Dom : MultiArmLeg 3 theta332ArmLen → Type) (r : ℕ) :
    MultiArmLeg 3 theta322ArmLen → Type
  | ⟨⟨0, _⟩, j⟩ => Dom ⟨0, j⟩
  | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => Fin r
  | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => Dom ⟨1, 2⟩
  | ⟨⟨2, _⟩, j⟩ => Dom ⟨2, j⟩

private instance instFintypeShortArm1Dom {Dom : MultiArmLeg 3 theta332ArmLen → Type}
    [∀ l, Fintype (Dom l)] {r : ℕ} : ∀ l, Fintype (shortArm1Dom Dom r l)
  | ⟨⟨0, _⟩, j⟩ => inferInstanceAs (Fintype (Dom ⟨0, j⟩))
  | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => inferInstanceAs (Fintype (Fin r))
  | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => inferInstanceAs (Fintype (Dom ⟨1, 2⟩))
  | ⟨⟨2, _⟩, j⟩ => inferInstanceAs (Fintype (Dom ⟨2, j⟩))

private instance instDecidableEqShortArm1Dom {Dom : MultiArmLeg 3 theta332ArmLen → Type}
    [∀ l, DecidableEq (Dom l)] {r : ℕ} : ∀ l, DecidableEq (shortArm1Dom Dom r l)
  | ⟨⟨0, _⟩, j⟩ => inferInstanceAs (DecidableEq (Dom ⟨0, j⟩))
  | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => inferInstanceAs (DecidableEq (Fin r))
  | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => inferInstanceAs (DecidableEq (Dom ⟨1, 2⟩))
  | ⟨⟨2, _⟩, j⟩ => inferInstanceAs (DecidableEq (Dom ⟨2, j⟩))

private lemma shortArm1Dom_eq (Dom : MultiArmLeg 3 theta332ArmLen → Type) (r : ℕ) :
    ∀ l : MultiArmLeg 3 theta322ArmLen, l ≠ ⟨1, ⟨0, by decide⟩⟩ →
      shortArm1Dom Dom r l = Dom (leg322To332 l) := fun ⟨a, j⟩ h => by
  fin_cases a <;> fin_cases j <;> first | rfl | exact absurd rfl h

private def shortArm1Tensor {K : Type} [Field K]
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {r : ℕ}
    (ι : Matrix (Dom ⟨1, ⟨1, by decide⟩⟩) (Fin r) K)
    (π : Matrix (Fin r) (Dom ⟨1, ⟨0, by decide⟩⟩) K)
    (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e)) :
    ∀ e : MultiArmSite 3 theta322ArmLen, HNTensorK K (shortArm1Dom Dom r) (multiArmThetaInc 3 theta322ArmLen e)
  | .src => fun y =>
      ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, π (y ⟨⟨1, 0⟩, by decide⟩) v *
        T .src (fun ⟨⟨a', j'⟩, hl⟩ => match a', j' with
          | ⟨0, _⟩, ⟨0, _⟩ => y ⟨⟨0, 0⟩, by decide⟩
          | ⟨1, _⟩, ⟨0, _⟩ => v
          | ⟨2, _⟩, ⟨0, _⟩ => y ⟨⟨2, 0⟩, by decide⟩
          | ⟨0, _⟩, ⟨1, _⟩ => absurd (show (⟨0, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .src from hl) (by decide)
          | ⟨0, _⟩, ⟨2, _⟩ => absurd (show (⟨0, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .src from hl) (by decide)
          | ⟨1, _⟩, ⟨1, _⟩ => absurd (show (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .src from hl) (by decide)
          | ⟨1, _⟩, ⟨2, _⟩ => absurd (show (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .src from hl) (by decide)
          | ⟨2, _⟩, ⟨1, _⟩ => absurd (show (⟨2, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .src from hl) (by decide))
  | .snk => fun y =>
      T .snk (fun ⟨⟨a', j'⟩, hl⟩ => match a', j' with
        | ⟨0, _⟩, ⟨2, _⟩ => y ⟨⟨0, 2⟩, by decide⟩
        | ⟨1, _⟩, ⟨2, _⟩ => y ⟨⟨1, 1⟩, by decide⟩
        | ⟨2, _⟩, ⟨1, _⟩ => y ⟨⟨2, 1⟩, by decide⟩
        | ⟨0, _⟩, ⟨0, _⟩ => absurd (show (⟨0, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .snk from hl) (by decide)
        | ⟨0, _⟩, ⟨1, _⟩ => absurd (show (⟨0, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .snk from hl) (by decide)
        | ⟨1, _⟩, ⟨0, _⟩ => absurd (show (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .snk from hl) (by decide)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd (show (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .snk from hl) (by decide)
        | ⟨2, _⟩, ⟨0, _⟩ => absurd (show (⟨2, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen .snk from hl) (by decide))
  | .site 0 ⟨0, _⟩ => fun y =>
      T (.site 0 ⟨0, by decide⟩) (fun ⟨⟨a', j'⟩, hl⟩ => match a', j' with
        | ⟨0, _⟩, ⟨0, _⟩ => y ⟨⟨0, 0⟩, by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]; left; rfl⟩
        | ⟨0, _⟩, ⟨1, _⟩ => y ⟨⟨0, 1⟩, by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]; right; rfl⟩
        | ⟨0, _⟩, ⟨2, _⟩ => absurd (show (⟨0, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨0, _⟩ => absurd (show (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd (show (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨2, _⟩ => absurd (show (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨2, _⟩, ⟨0, _⟩ => absurd (show (⟨2, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨2, _⟩, ⟨1, _⟩ => absurd (show (⟨2, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨0, by decide⟩) from hl) (by decide))
  | .site 0 ⟨1, _⟩ => fun y =>
      T (.site 0 ⟨1, by decide⟩) (fun ⟨⟨a', j'⟩, hl⟩ => match a', j' with
        | ⟨0, _⟩, ⟨1, _⟩ => y ⟨⟨0, 1⟩, by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]; left; rfl⟩
        | ⟨0, _⟩, ⟨2, _⟩ => y ⟨⟨0, 2⟩, by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]; right; rfl⟩
        | ⟨0, _⟩, ⟨0, _⟩ => absurd (show (⟨0, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨1, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨0, _⟩ => absurd (show (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨1, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd (show (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨1, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨2, _⟩ => absurd (show (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨1, by decide⟩) from hl) (by decide)
        | ⟨2, _⟩, ⟨0, _⟩ => absurd (show (⟨2, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨1, by decide⟩) from hl) (by decide)
        | ⟨2, _⟩, ⟨1, _⟩ => absurd (show (⟨2, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨1, by decide⟩) from hl) (by decide))
  | .site 2 ⟨0, _⟩ => fun y =>
      T (.site 2 ⟨0, by decide⟩) (fun ⟨⟨a', j'⟩, hl⟩ => match a', j' with
        | ⟨2, _⟩, ⟨0, _⟩ => y ⟨⟨2, 0⟩, by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]; left; rfl⟩
        | ⟨2, _⟩, ⟨1, _⟩ => y ⟨⟨2, 1⟩, by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]; right; rfl⟩
        | ⟨0, _⟩, ⟨0, _⟩ => absurd (show (⟨0, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 2 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨0, _⟩, ⟨1, _⟩ => absurd (show (⟨0, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 2 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨0, _⟩, ⟨2, _⟩ => absurd (show (⟨0, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 2 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨0, _⟩ => absurd (show (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 2 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨1, _⟩ => absurd (show (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 2 ⟨0, by decide⟩) from hl) (by decide)
        | ⟨1, _⟩, ⟨2, _⟩ => absurd (show (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen (.site 2 ⟨0, by decide⟩) from hl) (by decide))
  | .site 1 ⟨0, _⟩ => fun y =>
      ∑ w : Dom ⟨1, ⟨1, by decide⟩⟩,
        multiSiteMat T 1 ⟨1, by decide⟩ (y ⟨⟨1, 1⟩, by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]; right; rfl⟩) w *
        ι w (y ⟨⟨1, 0⟩, by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]; left; rfl⟩)

private lemma shortArm1_imgEqAll3 (A : Finset (MultiArmSite 3 theta332ArmLen))
    (h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) :
    (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 = A.image site332To322 := by
  ext e'; simp only [Finset.mem_image, Finset.mem_erase]; constructor
  · rintro ⟨e, ⟨_, heA⟩, rfl⟩; exact ⟨e, heA, rfl⟩
  · rintro ⟨e, heA, rfl⟩
    by_cases h0 : e = .site 1 ⟨0, by decide⟩
    · subst h0; exact ⟨.site 1 ⟨1, by decide⟩, ⟨by decide, h11⟩, rfl⟩
    · exact ⟨e, ⟨h0, heA⟩, rfl⟩

private lemma shortArm1_notL10All3 (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hSrc : MultiArmSite.src ∈ A) (h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) :
    (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∉
      boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322) := by
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  rintro _ ⟨e', he'Not, hle'⟩
  cases e' with
  | src => exact he'Not (Finset.mem_image.mpr ⟨.src, hSrc, rfl⟩)
  | snk => exact absurd hle' (by decide)
  | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact he'Not (Finset.mem_image.mpr ⟨.site 1 ⟨1, by decide⟩, h11, rfl⟩) | exact absurd hle' (by decide)

private lemma shortArm1_caseAllThree {K : Type} [Field K]
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {r : ℕ}
    (ι : Matrix (Dom ⟨1, ⟨1, by decide⟩⟩) (Fin r) K)
    (π : Matrix (Fin r) (Dom ⟨1, ⟨0, by decide⟩⟩) K)
    (M : Matrix (Dom ⟨1, ⟨1, by decide⟩⟩) (Dom ⟨1, ⟨0, by decide⟩⟩) K)
    (hιπ : ι * π = M)
    (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (hTM : multiSiteMat T 1 ⟨0, by decide⟩ = M)
    (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hSrc : MultiArmSite.src ∈ A) (_h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A) (h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A)
    (x : LegAssign (shortArm1Dom Dom r) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))) :
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortArm1Tensor ι π T) (A.image site332To322)
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) x =
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T) (A.image site332To322)
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))
      (fun leg => cast (shortArm1Dom_eq Dom r leg.1 fun h => shortArm1_notL10All3 A hSrc h11 (h ▸ leg.2)) (x leg)) := by
  let Dom' := shortArm1Dom Dom r
  let shortT := shortArm1Tensor ι π
  have hDom'_eq := shortArm1Dom_eq Dom r
  have hNotL10 := shortArm1_notL10All3 A hSrc h11
  let B := A.image site332To322
  let O_B := boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B
  let IntB := B.biUnion (multiArmThetaInc 3 theta322ArmLen) \ O_B
  have hSrcB : MultiArmSite.src ∈ B := Finset.mem_image.mpr ⟨.src, hSrc, rfl⟩
  have h10B : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ B := Finset.mem_image.mpr ⟨.site 1 ⟨1, by decide⟩, h11, rfl⟩
  have hL10Int : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ IntB :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.src, hSrcB, by decide⟩, hNotL10⟩
  let IntRest := IntB.erase ⟨1, ⟨0, by decide⟩⟩
  let eW1 : (Fin r × LegAssign (fun l => Dom (leg322To332 l)) IntRest) ≃ LegAssign Dom' IntB :=
    { toFun := fun ⟨h, wR⟩ leg =>
        if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) h
        else cast (hDom'_eq leg.1 hl).symm (wR ⟨leg.1, Finset.mem_erase.mpr ⟨hl, leg.2⟩⟩)
      invFun := fun w =>
        (w ⟨⟨1, ⟨0, by decide⟩⟩, hL10Int⟩,
         fun leg => cast (hDom'_eq leg.1 (Finset.mem_erase.mp leg.2).1) (w ⟨leg.1, (Finset.mem_erase.mp leg.2).2⟩))
      left_inv := fun ⟨h, wR⟩ => Prod.ext (by dsimp only; simp; rfl) (funext fun leg => by
        dsimp only; simp only [(Finset.mem_erase.mp leg.2).1, ↓reduceDIte, cast_cast, cast_eq])
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        dsimp only; by_cases hl : lv = ⟨1, ⟨0, by decide⟩⟩
        · subst hl; simp; rfl
        · simp only [hl, ↓reduceDIte, cast_cast, cast_eq] }
  let eW2 : (Dom ⟨1, ⟨0, by decide⟩⟩ × LegAssign (fun l => Dom (leg322To332 l)) IntRest) ≃
      LegAssign (fun l => Dom (leg322To332 l)) IntB :=
    { toFun := fun ⟨v, wR⟩ leg =>
        if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
        else wR ⟨leg.1, Finset.mem_erase.mpr ⟨hl, leg.2⟩⟩
      invFun := fun w =>
        (w ⟨⟨1, ⟨0, by decide⟩⟩, hL10Int⟩, fun leg => w ⟨leg.1, (Finset.mem_erase.mp leg.2).2⟩)
      left_inv := fun ⟨_, _⟩ => Prod.ext (by dsimp only; simp; rfl) (funext fun leg => by
        dsimp only; simp only [(Finset.mem_erase.mp leg.2).1, ↓reduceDIte])
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        dsimp only; by_cases hl : lv = ⟨1, ⟨0, by decide⟩⟩
        · subst hl; simp; rfl
        · simp only [hl, ↓reduceDIte] }
  let BRest := (B.erase .src).erase (.site 1 ⟨0, by decide⟩)
  let eS : (Fin 2 ⊕ ↥BRest) ≃ ↥B :=
    { toFun := fun s => match s with
        | Sum.inl 0 => ⟨.src, hSrcB⟩ | Sum.inl 1 => ⟨.site 1 ⟨0, by decide⟩, h10B⟩
        | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2⟩
      invFun := fun e =>
        if h0 : e.1 = .src then Sum.inl 0
        else if h1 : e.1 = .site 1 ⟨0, by decide⟩ then Sum.inl 1
        else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, e.2⟩⟩⟩
      left_inv := fun s => by
        cases s with
        | inl k => fin_cases k <;> simp
        | inr e => simp [(Finset.mem_erase.mp e.2).1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1]
      right_inv := fun ⟨e, he⟩ => by
        by_cases h0 : e = .src; simp [h0]; by_cases h1 : e = .site 1 ⟨0, by decide⟩ <;> simp [h0, h1] }
  unfold evalSubTNK
  change (∑ w : LegAssign Dom' IntB, _) = ∑ w : LegAssign (fun l => Dom (leg322To332 l)) IntB, _
  rw [← Equiv.sum_comp eW1, ← Equiv.sum_comp eW2, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun wR _ => ?_
  have hNotL : (⟨1, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∉ O_B := hNotL10
  let restP : K := ∏ e : ↥BRest, fuseArm1 T e.1 fun leg =>
    if hO : leg.1 ∈ O_B then cast (hDom'_eq leg.1 fun h => hNotL10 (h ▸ hO)) (x ⟨leg.1, hO⟩)
    else wR ⟨leg.1, Finset.mem_erase.mpr ⟨fun hL => by
      rcases e with ⟨ev, hev⟩
      have he0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hev).2).1
      have he1 := (Finset.mem_erase.mp hev).1
      have hM : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ multiArmThetaInc 3 theta322ArmLen ev := hL ▸ leg.2
      cases ev with
      | src => exact he0 rfl | snk => exact absurd hM (by decide)
      | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact he1 rfl | exact absurd hM (by decide),
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2, leg.2⟩, hO⟩⟩⟩
  have hLHS_eq : ∀ h : Fin r,
      (∏ e : ↥B, shortT T e.1 (fun leg =>
        if hO : leg.1 ∈ O_B then x ⟨leg.1, hO⟩
        else eW1 (h, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, hO⟩⟩)) =
      (∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, π h v * fuseArm1 T .src (fun leg =>
        if hO : leg.1 ∈ O_B then cast (hDom'_eq leg.1 fun h => hNotL10 (h ▸ hO)) (x ⟨leg.1, hO⟩)
        else eW2 (v, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.src, hSrcB, leg.2⟩, hO⟩⟩)) *
      (∑ w : Dom ⟨1, ⟨1, by decide⟩⟩,
        multiSiteMat T 1 ⟨1, by decide⟩
          (if hO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B then
            x ⟨⟨1, ⟨1, by decide⟩⟩, hO⟩
           else wR ⟨⟨1, ⟨1, by decide⟩⟩, Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, by decide⟩, hO⟩⟩⟩) w * ι w h) *
      restP := by
    intro h
    rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fin.prod_univ_two]
    congr 1
    · congr 1
      · dsimp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; simp only [hNotL, ↓reduceDIte]
        refine Finset.sum_congr rfl fun v _ => ?_
        refine congrArg₂ (· * ·) ?_ ?_
        · congr 1
        · congr 1
      · dsimp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor]
        refine Finset.sum_congr rfl fun w _ => ?_
        refine congrArg₂ (· * ·) ?_ ?_
        · congr 1
        · simp only [hNotL, ↓reduceDIte, eW1, Equiv.coe_fn_mk]; rfl
    · refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
      have he0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hev).2).1
      have he1 := (Finset.mem_erase.mp hev).1
      cases ev with
      | src => exact absurd rfl he0
      | snk =>
        simp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; congr 1
      | site a₁ k₁ =>
        fin_cases a₁
        · fin_cases k₁
          · simp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; congr 1
          · simp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; congr 1
        · fin_cases k₁; exact absurd rfl he1
        · fin_cases k₁
          simp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; congr 1
  have hRHS_eq : ∀ v : Dom ⟨1, ⟨0, by decide⟩⟩,
      (∏ e : ↥B, fuseArm1 T e.1 (fun leg =>
        if hO : leg.1 ∈ O_B then cast (hDom'_eq leg.1 fun h => hNotL10 (h ▸ hO)) (x ⟨leg.1, hO⟩)
        else eW2 (v, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, hO⟩⟩)) =
      fuseArm1 T .src (fun leg =>
        if hO : leg.1 ∈ O_B then cast (hDom'_eq leg.1 fun h => hNotL10 (h ▸ hO)) (x ⟨leg.1, hO⟩)
        else eW2 (v, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.src, hSrcB, leg.2⟩, hO⟩⟩) *
      (∑ w : Dom ⟨1, ⟨1, by decide⟩⟩,
        multiSiteMat T 1 ⟨1, by decide⟩
          (if hO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B then
            x ⟨⟨1, ⟨1, by decide⟩⟩, hO⟩
           else wR ⟨⟨1, ⟨1, by decide⟩⟩, Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, by decide⟩, hO⟩⟩⟩) w *
        M w v) *
      restP := by
    intro v
    rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fin.prod_univ_two]
    congr 1
    · congr 1
      dsimp only [eS, Equiv.coe_fn_mk, fuseArm1]; simp only [hTM]
      refine Finset.sum_congr rfl fun w _ => ?_
      refine congrArg₂ (· * ·) ?_ ?_
      · congr 1
      · congr 1; dsimp only [eW2, Equiv.coe_fn_mk]
        split_ifs with hO hEq
        · exact absurd hO hNotL
        · rfl
        · exact absurd rfl hEq
    · refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
      have he0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hev).2).1
      have he1 := (Finset.mem_erase.mp hev).1
      dsimp only [eS, Equiv.coe_fn_mk]
      congr 1; funext ⟨lv, hlv⟩
      have hne : lv ≠ ⟨1, 0⟩ := fun hL => by
        have hM : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ multiArmThetaInc 3 theta322ArmLen ev := hL ▸ hlv
        cases ev with
        | src => exact he0 rfl | snk => exact absurd hM (by decide)
        | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact he1 rfl | exact absurd hM (by decide)
      by_cases hO : lv ∈ O_B
      · simp only [hO, ↓reduceDIte]
      · dsimp only [eW2, Equiv.coe_fn_mk]
        split_ifs with hEq
        · exact absurd hEq hne
        · rfl
  have hM_mul : ∀ (w : Dom ⟨1, ⟨1, by decide⟩⟩) (v : Dom ⟨1, ⟨0, by decide⟩⟩),
      M w v = ∑ h : Fin r, ι w h * π h v := fun w v => by rw [← hιπ]; rfl
  rw [Finset.sum_congr rfl fun h _ => hLHS_eq h, Finset.sum_congr rfl fun v _ => hRHS_eq v]
  let srcF : Dom ⟨1, ⟨0, by decide⟩⟩ → K := fun v => fuseArm1 T .src (fun leg =>
    if hO : leg.1 ∈ O_B then cast (hDom'_eq leg.1 fun h => hNotL10 (h ▸ hO)) (x ⟨leg.1, hO⟩)
    else eW2 (v, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.src, hSrcB, leg.2⟩, hO⟩⟩)
  let siteF : Dom ⟨1, ⟨1, by decide⟩⟩ → K := fun w => multiSiteMat T 1 ⟨1, by decide⟩
    (if hO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B then
      x ⟨⟨1, ⟨1, by decide⟩⟩, hO⟩
     else wR ⟨⟨1, ⟨1, by decide⟩⟩, Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, by decide⟩, hO⟩⟩⟩) w
  change (∑ h : Fin r, (∑ v, π h v * srcF v) * (∑ w, siteF w * ι w h) * restP) =
    ∑ v, srcF v * (∑ w, siteF w * M w v) * restP
  simp_rw [hM_mul]
  calc ∑ h : Fin r, (∑ v, π h v * srcF v) * (∑ w, siteF w * ι w h) * restP
      = ∑ h : Fin r, ∑ v, ∑ w, (π h v * srcF v) * (siteF w * ι w h) * restP := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ v, ∑ w, ∑ h : Fin r, (π h v * srcF v) * (siteF w * ι w h) * restP := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ v, srcF v * (∑ w, siteF w * ∑ h : Fin r, ι w h * π h v) * restP := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => by ring

private lemma shortArm1_caseSrc1 {K : Type} [Field K]
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {r : ℕ}
    (ι : Matrix (Dom ⟨1, 1⟩) (Fin r) K)
    (π : Matrix (Fin r) (Dom ⟨1, 0⟩) K)
    (ι_L : Matrix (Fin r) (Dom ⟨1, 1⟩) K)
    (M : Matrix (Dom ⟨1, 1⟩) (Dom ⟨1, 0⟩) K)
    (hιπ : ι * π = M) (hιLι : ι_L * ι = 1)
    (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (hM0 : multiSiteMat T₀ 1 ⟨0, by decide⟩ = M)
    (hM1 : multiSiteMat T₁ 1 ⟨0, by decide⟩ = M)
    (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hSrc : MultiArmSite.src ∈ A) (h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A) (hNo11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∉ A)
    (hEqA : evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
            evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) :
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortArm1Tensor ι π T₀) ((A.erase (.site 1 ⟨0, by decide⟩)).image site332To322)
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) ((A.erase (.site 1 ⟨0, by decide⟩)).image site332To322)) =
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortArm1Tensor ι π T₁) ((A.erase (.site 1 ⟨0, by decide⟩)).image site332To322)
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) ((A.erase (.site 1 ⟨0, by decide⟩)).image site332To322)) := by
  let Dom' := shortArm1Dom Dom r
  let shortT := shortArm1Tensor ι π
  have hDom'_eq := shortArm1Dom_eq Dom r
  let A₀ := A.erase (.site 1 ⟨0, by decide⟩)
  let B := A₀.image site332To322
  let O_B := boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B
  let O_A := boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A
  have hSrc0 : MultiArmSite.src ∈ A₀ := Finset.mem_erase.mpr ⟨by decide, hSrc⟩
  have hNo10_0 : MultiArmSite.site 1 ⟨0, by decide⟩ ∉ A₀ := Finset.notMem_erase _ _
  have hNo11_0 : MultiArmSite.site 1 ⟨1, by decide⟩ ∉ A₀ := fun h => hNo11 (Finset.mem_erase.mp h).2
  have hL10B : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.src, Finset.mem_image.mpr ⟨.src, hSrc0, rfl⟩, by decide⟩,
      ⟨.site 1 ⟨0, by decide⟩, (fun h => by
        rcases Finset.mem_image.mp h with ⟨e, heA, hEq⟩
        cases e with | src => cases hEq | snk => cases hEq | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10_0 heA | exact hNo11_0 heA | cases hEq), by decide⟩⟩
  have hOA_eq : O_A = insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
    have hB0 := boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])
    ext l; simp only [O_A, O_B, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    by_cases hl11 : l = ⟨1, ⟨1, by decide⟩⟩
    · subst hl11; simp only [true_or, iff_true]
      exact ⟨⟨.site 1 ⟨0, by decide⟩, h10, by decide⟩, ⟨.site 1 ⟨1, by decide⟩, hNo11, by decide⟩⟩
    · by_cases hl10 : l = ⟨1, ⟨0, by decide⟩⟩
      · subst hl10; simp only [hl11, false_or]
        constructor
        · rintro ⟨_, ⟨e₂, he₂, hle₂⟩⟩; exfalso
          cases e₂ with | src => exact he₂ hSrc | snk => exact absurd hle₂ (by decide) | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact he₂ h10 | exact absurd hle₂ (by decide)
        · rintro ⟨l', ⟨hne, _⟩, hEq⟩; exact absurd (leg322To332_injective hEq) hne
      · have hInA0 : l ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A ↔ l ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A₀ := by
          have hNot10L : l ∉ multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨0, by decide⟩) := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h2; exact hl10 rfl; exact hl11 (Finset.mem_singleton.mp h2)
          simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
            exact ⟨⟨e₁, Finset.mem_erase.mpr ⟨fun h => hNot10L (h ▸ hl₁), he₁⟩, hl₁⟩,
                   ⟨e₂, fun h => he₂ (Finset.mem_erase.mp h).2, hl₂⟩⟩
          · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
            exact ⟨⟨e₁, (Finset.mem_erase.mp he₁).2, hl₁⟩,
                   ⟨e₂, fun h => he₂ (Finset.mem_erase.mpr ⟨fun hc => hNot10L (hc ▸ hl₂), h⟩), hl₂⟩⟩
        rw [show (∃ e ∈ A, l ∈ multiArmThetaInc 3 theta332ArmLen e) ∧ (∃ e ∉ A, l ∈ multiArmThetaInc 3 theta332ArmLen e) ↔ l ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A from by simp [boundaryLegs],
            hInA0, hB0, Finset.mem_image]
        simp only [hl11, false_or]
        constructor
        · rintro ⟨l', hl', rfl⟩; exact ⟨l', ⟨fun h => hl10 (by rw [h]; rfl), (Finset.mem_filter.mp hl').2⟩, rfl⟩
        · rintro ⟨l', ⟨_, hl'⟩, rfl⟩; exact ⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl'⟩, rfl⟩
  have hCancel : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
      (_hTM : multiSiteMat T 1 ⟨0, by decide⟩ = M) (x : LegAssign Dom' O_B),
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T) B O_B x =
      ∑ w : Dom ⟨1, ⟨1, by decide⟩⟩, ι_L (x ⟨⟨1, 0⟩, hL10B⟩) w *
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A O_A (fun leg =>
          if h11 : leg.1 = ⟨1, ⟨1, by decide⟩⟩ then cast (by rw [h11]) w
          else
            have hMem : leg.1 ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
              rw [← hOA_eq]; exact leg.2
            have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMem).resolve_left h11)
            cast ((hDom'_eq hEx.choose (Finset.mem_erase.mp hEx.choose_spec.1).1).trans (congrArg Dom hEx.choose_spec.2))
              (x ⟨hEx.choose, (Finset.mem_erase.mp hEx.choose_spec.1).2⟩)) := by
    intro T hTM x
    let O_A₀ := boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A₀
    have hSplitA : ∀ (w : Dom ⟨1, ⟨1, by decide⟩⟩) (xA : LegAssign Dom O_A),
        xA ⟨⟨1, ⟨1, by decide⟩⟩, by rw [hOA_eq]; exact Finset.mem_insert_self _ _⟩ = w →
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A O_A xA =
        ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, M w v *
          evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A₀ O_A₀ (fun leg =>
            if h10' : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [h10']) v
            else xA ⟨leg.1, by
              have hB0 := boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])
              have hM : leg.1 ∈ O_B.image leg322To332 := by rw [← hB0]; exact leg.2
              rcases Finset.mem_image.mp hM with ⟨l', hl', hEq⟩
              have hne : l' ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => h10' (by rw [← hEq, h]; rfl)
              rw [hOA_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l', Finset.mem_erase.mpr ⟨hne, hl'⟩, hEq⟩)⟩) := by
      intro w xA hxw
      let IntA := A.biUnion (multiArmThetaInc 3 theta332ArmLen) \ O_A
      let IntA₀ := A₀.biUnion (multiArmThetaInc 3 theta332ArmLen) \ O_A₀
      have hL10Int : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntA := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.src, hSrc, by decide⟩, ?_⟩
        rw [hOA_eq]; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, not_or, not_exists, not_and]
        exact ⟨by decide, fun l' ⟨hne, _⟩ hEq => hne (leg322To332_injective hEq)⟩
      have hIntEq : IntA = insert ⟨1, ⟨0, by decide⟩⟩ IntA₀ := by
        ext l; simp only [IntA, IntA₀, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_biUnion]
        by_cases hl10 : l = ⟨1, ⟨0, by decide⟩⟩
        · subst hl10
          exact iff_of_true ⟨Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hL10Int).1, (Finset.mem_sdiff.mp hL10Int).2⟩ (Or.inl rfl)
        · simp only [hl10, false_or]
          by_cases hl11 : l = ⟨1, ⟨1, by decide⟩⟩
          · subst hl11; have hMemO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O_A := by rw [hOA_eq]; exact Finset.mem_insert_self _ _
            simp only [hMemO, not_true_eq_false, and_false, false_iff, not_and]
            rintro ⟨e, he0, hle⟩; exfalso
            cases e with | src => exact absurd hle (by decide) | snk => exact absurd hle (by decide) | site a' k' =>
              fin_cases a' <;> fin_cases k' <;> first | exact hNo10_0 he0 | exact hNo11_0 he0 | exact absurd hle (by decide)
          · have hB0 := boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])
            have hOIff : l ∈ O_A ↔ l ∈ O_A₀ := by
              dsimp only [O_A₀]; rw [hOA_eq, hB0]; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, hl11, false_or]
              exact ⟨fun ⟨l', ⟨_, h1⟩, h2⟩ => ⟨l', h1, h2⟩, fun ⟨l', h1, h2⟩ => ⟨l', ⟨fun h => hl10 (by rw [← h2, h]; rfl), h1⟩, h2⟩⟩
            have hBiIff : (∃ e ∈ A, l ∈ multiArmThetaInc 3 theta332ArmLen e) ↔ (∃ e ∈ A₀, l ∈ multiArmThetaInc 3 theta332ArmLen e) := by
              constructor
              · rintro ⟨e, he, hle⟩
                have hne : e ≠ .site 1 ⟨0, by decide⟩ := fun h => by
                  subst h; rcases Finset.mem_insert.mp hle with rfl | h2; exact hl10 rfl; exact hl11 (Finset.mem_singleton.mp h2)
                exact ⟨e, Finset.mem_erase.mpr ⟨hne, he⟩, hle⟩
              · rintro ⟨e, he, hle⟩; exact ⟨e, (Finset.mem_erase.mp he).2, hle⟩
            rw [hOIff, hBiIff]
      let eW : (Dom ⟨1, ⟨0, by decide⟩⟩ × LegAssign Dom IntA₀) ≃ LegAssign Dom IntA :=
        { toFun := fun ⟨v, w0⟩ leg =>
            if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]) v
            else w0 ⟨leg.1, (Finset.mem_insert.mp (by rw [← hIntEq]; exact leg.2)).resolve_left hl⟩
          invFun := fun wA =>
            (wA ⟨⟨1, ⟨0, by decide⟩⟩, hL10Int⟩, fun leg => wA ⟨leg.1, by rw [hIntEq]; exact Finset.mem_insert_of_mem leg.2⟩)
          left_inv := fun ⟨_, _⟩ => Prod.ext (by dsimp only; simp; rfl) (funext fun leg => by
            have hne : leg.1 ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => by
              have hNotO := (Finset.mem_sdiff.mp leg.2).2
              have hInO : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O_A₀ := by
                dsimp only [O_A₀]; rw [boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])]; exact Finset.mem_image.mpr ⟨⟨1, 0⟩, hL10B, rfl⟩
              exact hNotO (h ▸ hInO)
            dsimp only; simp only [hne, ↓reduceDIte])
          right_inv := fun wA => funext fun ⟨lv, hlv⟩ => by
            dsimp only
            by_cases hl : lv = ⟨1, ⟨0, by decide⟩⟩
            · subst hl; simp; rfl
            · simp only [hl, ↓reduceDIte] }
      let eS : (Unit ⊕ ↥A₀) ≃ ↥A :=
        { toFun := fun s => match s with | Sum.inl () => ⟨.site 1 ⟨0, by decide⟩, h10⟩ | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
          invFun := fun e => if h : e.1 = .site 1 ⟨0, by decide⟩ then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
          left_inv := fun s => by cases s with | inl u => simp | inr e => simp [(Finset.mem_erase.mp e.2).1]
          right_inv := fun ⟨e, _⟩ => by by_cases h : e = .site 1 ⟨0, by decide⟩ <;> simp [h] }
      unfold evalSubTNK; change (∑ wA : LegAssign Dom IntA, _) = _
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w0 _ => ?_
      rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique]
      congr 1
      · rw [← hTM]; dsimp only [eS, Equiv.coe_fn_mk, multiSiteMat]; congr 1; funext ⟨lv, hlv⟩
        by_cases h11 : lv = ⟨1, (⟨0, by decide⟩ : Fin (theta332ArmLen 1)).succ⟩
        · subst h11
          have hInO : (⟨1, (⟨0, by decide⟩ : Fin (theta332ArmLen 1)).succ⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O_A := by
            rw [hOA_eq]; exact Finset.mem_insert_self _ _
          simp only [hInO, ↓reduceDIte, cast_eq]; exact hxw
        · have h0 : lv = ⟨1, ⟨0, by decide⟩⟩ :=
            (Finset.mem_insert.mp hlv).resolve_right (fun h => h11 (Finset.mem_singleton.mp h))
          subst h0
          have hNotO : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∉ O_A := (Finset.mem_sdiff.mp hL10Int).2
          simp only [hNotO, h11, ↓reduceDIte, eW, Equiv.coe_fn_mk, cast_eq]
      · refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
        dsimp only [eS, Equiv.coe_fn_mk]
        congr 1; funext ⟨lv, hlv⟩
        have hne11 : lv ≠ ⟨1, ⟨1, by decide⟩⟩ := fun h => by
          have hM : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen ev := h ▸ hlv
          cases ev with
          | src => exact absurd hM (by decide)
          | snk => exact absurd hM (by decide)
          | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10_0 hev | exact hNo11_0 hev | exact absurd hM (by decide)
        by_cases h10' : lv = ⟨1, ⟨0, by decide⟩⟩
        · subst h10'
          have hNotOA : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∉ O_A := (Finset.mem_sdiff.mp hL10Int).2
          have hInOA0 : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O_A₀ := by
            dsimp only [O_A₀]; rw [boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])]; exact Finset.mem_image.mpr ⟨⟨1, 0⟩, hL10B, rfl⟩
          simp only [hNotOA, hInOA0, ↓reduceDIte, eW, Equiv.coe_fn_mk, cast_eq]
        · have hB0 := boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])
          have hOIff : lv ∈ O_A ↔ lv ∈ O_A₀ := by
            dsimp only [O_A₀]; rw [hOA_eq, hB0]; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, hne11, false_or]
            exact ⟨fun ⟨l', ⟨_, h1⟩, h2⟩ => ⟨l', h1, h2⟩, fun ⟨l', h1, h2⟩ => ⟨l', ⟨fun h => h10' (by rw [← h2, h]; rfl), h1⟩, h2⟩⟩
          by_cases hO : lv ∈ O_A₀
          · simp only [hO, hOIff.mpr hO, h10', ↓reduceDIte]
          · simp only [hO, mt hOIff.mp hO, h10', ↓reduceDIte, eW, Equiv.coe_fn_mk]
    have hD0 : evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T) B O_B x =
        ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, π (x ⟨⟨1, 0⟩, hL10B⟩) v *
          evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A₀ O_A₀ (fun leg =>
            if h10' : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [h10']) v
            else
              have hB0 := boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])
              have hMem : leg.1 ∈ O_B.image leg322To332 := by rw [← hB0]; exact leg.2
              let l' := (Finset.mem_image.mp hMem).choose
              have hne : l' ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => by
                dsimp only [l'] at h; exact h10' (by rw [← (Finset.mem_image.mp hMem).choose_spec.2, h]; rfl)
              cast ((hDom'_eq l' hne).trans (congrArg Dom (Finset.mem_image.mp hMem).choose_spec.2))
                (x ⟨l', (Finset.mem_image.mp hMem).choose_spec.1⟩)) := by
      let IntB := B.biUnion (multiArmThetaInc 3 theta322ArmLen) \ O_B
      have hNotL10Int : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∉ IntB := fun h => (Finset.mem_sdiff.mp h).2 hL10B
      let eW : LegAssign Dom' IntB ≃ LegAssign (fun l => Dom (leg322To332 l)) IntB :=
        { toFun := fun w leg => cast (hDom'_eq leg.1 fun h => hNotL10Int (h ▸ leg.2)) (w leg)
          invFun := fun w leg => cast (hDom'_eq leg.1 fun h => hNotL10Int (h ▸ leg.2)).symm (w leg)
          left_inv := fun _ => funext fun _ => by simp
          right_inv := fun _ => funext fun _ => by simp }
      have hSrcB : MultiArmSite.src ∈ B := Finset.mem_image.mpr ⟨.src, hSrc0, rfl⟩
      have hNo10B : MultiArmSite.site 1 ⟨0, by decide⟩ ∉ B := fun h => by
        rcases Finset.mem_image.mp h with ⟨e, heA, hEq⟩
        cases e with | src => cases hEq | snk => cases hEq | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10_0 heA | exact hNo11_0 heA | cases hEq
      let eS : (Unit ⊕ ↥(B.erase .src)) ≃ ↥B :=
        { toFun := fun s => match s with | Sum.inl () => ⟨.src, hSrcB⟩ | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
          invFun := fun e => if h : e.1 = .src then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
          left_inv := fun s => by cases s with | inl u => simp | inr e => simp [(Finset.mem_erase.mp e.2).1]
          right_inv := fun ⟨e, _⟩ => by by_cases h : e = .src <;> simp [h] }
      trans ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, π (x ⟨⟨1, 0⟩, hL10B⟩) v *
          evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T) B O_B (fun leg =>
            if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
            else cast (hDom'_eq leg.1 hl) (x leg))
      · unfold evalSubTNK; change (∑ w : LegAssign Dom' IntB, _) = _
        rw [← Equiv.sum_comp eW.symm]
        trans ∑ w : LegAssign (fun l => Dom (leg322To332 l)) IntB, ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩,
            π (x ⟨⟨1, 0⟩, hL10B⟩) v * ∏ e : ↥B, fuseArm1 T e.1 (fun leg =>
              if h : leg.1 ∈ O_B then
                if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
                else cast (hDom'_eq leg.1 hl) (x ⟨leg.1, h⟩)
              else w ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique]
          dsimp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, shortArm1Tensor]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_; rw [mul_assoc]; congr 1
          · have hL : (⟨1, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B := hL10B
            simp only [hL, ↓reduceDIte]
          · rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]; congr 1
            · dsimp only [eS, Equiv.coe_fn_mk, fuseArm1]
              congr 1; funext ⟨⟨a', j'⟩, hl⟩
              fin_cases a' <;> fin_cases j' <;> first
                | exact absurd hl (by decide)
                | (by_cases hO : (⟨0, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B <;> simp [hO, eW]; done)
                | (have hL : (⟨1, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B := hL10B; simp only [hL, ↓reduceDIte]; rfl)
            · refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
              have hneSrc := (Finset.mem_erase.mp hev).1
              have hne10 : ev ≠ .site 1 ⟨0, by decide⟩ := fun h => hNo10B (h ▸ (Finset.mem_erase.mp hev).2)
              cases ev with
              | src => exact absurd rfl hneSrc
              | snk =>
                simp only [eS, Equiv.coe_fn_mk, fuseArm1]; congr 1
              | site a₁ k₁ =>
                fin_cases a₁
                · fin_cases k₁
                  · simp only [eS, Equiv.coe_fn_mk, fuseArm1]; congr 1
                  · simp only [eS, Equiv.coe_fn_mk, fuseArm1]; congr 1
                · fin_cases k₁; exact absurd rfl hne10
                · fin_cases k₁
                  simp only [eS, Equiv.coe_fn_mk, fuseArm1]; congr 1
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      · refine Finset.sum_congr rfl fun v _ => ?_; congr 1
        rw [evalSubTNK_fuseArm1 T A₀ (by simp [hNo10_0, hNo11_0])]
        congr 1; funext ⟨lv, hlv⟩
        have hMemImg : lv ∈ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A₀.image site332To322)).image leg322To332 := by
          rw [← boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])]; exact hlv
        have hMemOB : lv ∈ O_B.image leg322To332 := hMemImg
        have hCh' : ∀ {S : Finset (MultiArmLeg 3 theta322ArmLen)} (hM : lv ∈ S.image leg322To332),
            leg322To332 (Finset.mem_image.mp hM).choose = lv := fun hM => (Finset.mem_image.mp hM).choose_spec.2
        by_cases h10' : lv = ⟨1, ⟨0, by decide⟩⟩
        · subst h10'
          simp only [↓reduceDIte]
          split_ifs with hChoose
          · have hCC : ∀ {α β γ : Type} (h1 : α = β) (h2 : β = γ) (h3 : α = γ) (z : α),
                cast h2 (cast h1 z) = cast h3 z := by rintro _ _ _ rfl rfl _ _; rfl
            exact hCC _ _ _ v
          · exact absurd (leg322To332_injective (hCh' hMemImg)) hChoose
        · simp only [h10', ↓reduceDIte]
          split_ifs with hChoose
          · exact absurd (by rw [← hCh' hMemImg, hChoose]; rfl) h10'
          · have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ O_B) (hb : b ∈ O_B)
                (hC0 : Dom' a = Dom (leg322To332 a)) (hC1 : Dom (leg322To332 a) = Dom lv) (hC2 : Dom' b = Dom lv),
                cast hC1 (cast hC0 (x ⟨a, ha⟩)) = cast hC2 (x ⟨b, hb⟩) := by
              rintro _ _ rfl _ _ hC0 hC1 _; rw [cast_cast]
            exact hAux _ _ (leg322To332_injective ((hCh' hMemImg).trans (hCh' hMemOB).symm)) _ _ _ _ _
    rw [hD0]
    have hπEq : ι_L * M = π := by rw [← hιπ, ← Matrix.mul_assoc, hιLι, Matrix.one_mul]
    have hExpand : ∀ w : Dom ⟨1, ⟨1, by decide⟩⟩,
        ι_L (x ⟨⟨1, 0⟩, hL10B⟩) w * evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A O_A (fun leg =>
          if h11 : leg.1 = ⟨1, ⟨1, by decide⟩⟩ then cast (by rw [h11]) w
          else
            have hMem : leg.1 ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
              rw [← hOA_eq]; exact leg.2
            have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMem).resolve_left h11)
            cast ((hDom'_eq hEx.choose (Finset.mem_erase.mp hEx.choose_spec.1).1).trans (congrArg Dom hEx.choose_spec.2))
              (x ⟨hEx.choose, (Finset.mem_erase.mp hEx.choose_spec.1).2⟩)) =
        ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, ι_L (x ⟨⟨1, 0⟩, hL10B⟩) w * (M w v *
          evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A₀ O_A₀ (fun leg =>
            if h10' : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [h10']) v
            else
              if h11 : leg.1 = ⟨1, ⟨1, by decide⟩⟩ then cast (by rw [h11]) w
              else
                have hMem : leg.1 ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
                  rw [← hOA_eq]
                  have hB0 := boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])
                  have hM : leg.1 ∈ O_B.image leg322To332 := by rw [← hB0]; exact leg.2
                  rcases Finset.mem_image.mp hM with ⟨l', hl', hEq⟩
                  have hne : l' ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => h10' (by rw [← hEq, h]; rfl)
                  rw [hOA_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l', Finset.mem_erase.mpr ⟨hne, hl'⟩, hEq⟩)
                have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMem).resolve_left h11)
                cast ((hDom'_eq hEx.choose (Finset.mem_erase.mp hEx.choose_spec.1).1).trans (congrArg Dom hEx.choose_spec.2))
                  (x ⟨hEx.choose, (Finset.mem_erase.mp hEx.choose_spec.1).2⟩))) := by
      intro w
      rw [hSplitA w _ (by simp only [↓reduceDIte, cast_eq]), Finset.mul_sum]
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hEntry : ∀ k : Fin r, (∑ w : Dom ⟨1, ⟨1, by decide⟩⟩, ι_L k w * M w v) = π k v := fun k => by
      rw [← hπEq]; rfl
    rw [← hEntry (x ⟨⟨1, 0⟩, hL10B⟩), Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_; rw [mul_assoc]; congr 2
    congr 1; funext ⟨lv, hlv⟩
    by_cases h10' : lv = ⟨1, ⟨0, by decide⟩⟩
    · subst h10'; simp
    · have hB0 := boundaryLegs_fuseArm1 A₀ (by simp [hNo10_0, hNo11_0])
      have hMem0 : lv ∈ O_B.image leg322To332 := by rw [← hB0]; exact hlv
      have hSpec0 := (Finset.mem_image.mp hMem0).choose_spec
      have hne11 : lv ≠ ⟨1, ⟨1, by decide⟩⟩ := fun h => leg322To332_ne_mid _ (hSpec0.2.trans h)
      simp only [h10', hne11, ↓reduceDIte]
      have hMemA : lv ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
        rcases Finset.mem_image.mp hMem0 with ⟨l', hl', hEq⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l', Finset.mem_erase.mpr ⟨fun h => h10' (by rw [← hEq, h]; rfl), hl'⟩, hEq⟩)
      have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMemA).resolve_left hne11)
      have hEqL : hEx.choose = (Finset.mem_image.mp hMem0).choose :=
        leg322To332_injective (hEx.choose_spec.2.trans hSpec0.2.symm)
      have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ O_B) (hb : b ∈ O_B)
          (hC1 : Dom' a = Dom lv) (hC2 : Dom' b = Dom lv),
          cast hC1 (x ⟨a, ha⟩) = cast hC2 (x ⟨b, hb⟩) := by rintro _ _ rfl _ _ _ _; rfl
      exact (hAux _ _ hEqL _ _ _ _).symm
  funext x; rw [hCancel T₀ hM0 x, hCancel T₁ hM1 x, hEqA]

private def site322To332Snk : MultiArmSite 3 theta322ArmLen → MultiArmSite 3 theta332ArmLen
  | .src => .src
  | .snk => .snk
  | .site 0 k => .site 0 k
  | .site 1 _ => .site 1 ⟨1, by decide⟩
  | .site 2 k => .site 2 k

set_option maxHeartbeats 400000 in
private lemma shortArm1_caseSnk1 {K : Type} [Field K]
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {r : ℕ}
    (ι : Matrix (Dom ⟨1, ⟨1, by decide⟩⟩) (Fin r) K)
    (π : Matrix (Fin r) (Dom ⟨1, ⟨0, by decide⟩⟩) K)
    (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hNoSrc : MultiArmSite.src ∉ A) (hNo10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∉ A) (h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A)
    (hEqA : evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
            evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) :
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortArm1Tensor ι π T₀) (A.image site332To322)
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) =
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortArm1Tensor ι π T₁) (A.image site332To322)
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) := by
  let Dom' := shortArm1Dom Dom r
  let shortT := shortArm1Tensor ι π
  have hDom'_eq := shortArm1Dom_eq Dom r
  let B := A.image site332To322
  let O_B := boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B
  let O_A := boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A
  have h10B : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ B := Finset.mem_image.mpr ⟨.site 1 ⟨1, by decide⟩, h11, rfl⟩
  have hNoSrcB : MultiArmSite.src ∉ B := fun h => by
    rcases Finset.mem_image.mp h with ⟨e, he, hEq⟩; cases e with | src => exact hNoSrc he | snk => cases hEq | site a' k' => fin_cases a' <;> cases hEq
  have hL10B : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.site 1 ⟨0, by decide⟩, h10B, by decide⟩, ⟨.src, hNoSrcB, by decide⟩⟩
  have hOA_eq : O_A = insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
    ext l; simp only [O_A, O_B, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    by_cases hl11 : l = ⟨1, ⟨1, by decide⟩⟩
    · subst hl11; simp only [true_or, iff_true]; exact ⟨⟨.site 1 ⟨1, by decide⟩, h11, by decide⟩, ⟨.site 1 ⟨0, by decide⟩, hNo10, by decide⟩⟩
    · by_cases hl10 : l = ⟨1, ⟨0, by decide⟩⟩
      · subst hl10; simp only [hl11, false_or]
        constructor
        · rintro ⟨⟨e₁, he₁, hle₁⟩, _⟩; exfalso
          cases e₁ with | src => exact hNoSrc he₁ | snk => exact absurd hle₁ (by decide) | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10 he₁ | exact absurd hle₁ (by decide)
        · rintro ⟨l', ⟨hne, _⟩, hEq⟩; exact absurd (leg322To332_injective hEq) hne
      · obtain ⟨l', rfl⟩ : ∃ l', leg322To332 l' = l := by
          rcases l with ⟨a', j'⟩; fin_cases a' <;> fin_cases j'
          · exact ⟨⟨0, 0⟩, rfl⟩
          · exact ⟨⟨0, 1⟩, rfl⟩
          · exact ⟨⟨0, 2⟩, rfl⟩
          · exact absurd rfl hl10
          · exact absurd rfl hl11
          · exact ⟨⟨1, 1⟩, rfl⟩
          · exact ⟨⟨2, 0⟩, rfl⟩
          · exact ⟨⟨2, 1⟩, rfl⟩
        have hne0 : l' ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => hl10 (by rw [h]; rfl)
        simp only [hl11, false_or, leg322To332_injective.eq_iff, exists_eq_right]
        rw [and_iff_right hne0]
        have hSiteEq : ∀ x e : MultiArmSite 3 theta332ArmLen,
            x ∈ A → e ≠ .site 1 ⟨0, by decide⟩ → site332To322 x = site332To322 e → x = e := by
          intro x e hx hneE hEq
          cases x with
          | src => cases e with | src => rfl | snk => cases hEq | site a' _ => fin_cases a' <;> cases hEq
          | snk => cases e with | src => cases hEq | snk => rfl | site a' _ => fin_cases a' <;> cases hEq
          | site a₁ k₁ => cases e with
            | src => fin_cases a₁ <;> cases hEq | snk => fin_cases a₁ <;> cases hEq
            | site a₂ k₂ => fin_cases a₁ <;> fin_cases k₁ <;> fin_cases a₂ <;> fin_cases k₂ <;> first | rfl | exact absurd hx hNo10 | exact absurd rfl hneE | cases hEq
        constructor
        · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
          refine ⟨⟨site332To322 e₁, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩, (leg322To332_inc_ne10 e₁ l' hne0 hl₁).2⟩,
                  ⟨site332To322 e₂, fun h => ?_, (leg322To332_inc_ne10 e₂ l' hne0 hl₂).2⟩⟩
          rcases Finset.mem_image.mp h with ⟨x, hx, hxEq⟩
          exact he₂ ((hSiteEq x e₂ hx (leg322To332_inc_ne10 e₂ l' hne0 hl₂).1 hxEq) ▸ hx)
        · rintro ⟨⟨e₁', he₁', hl₁'⟩, ⟨e₂', he₂', hl₂'⟩⟩
          rcases leg322To332_inc_ne10_back e₁' l' hne0 hl₁' with ⟨e₁, he₁Eq, hne1, hl₁⟩
          rcases leg322To332_inc_ne10_back e₂' l' hne0 hl₂' with ⟨e₂, he₂Eq, hne2, hl₂⟩
          rcases Finset.mem_image.mp he₁' with ⟨x₁, hx₁, hx₁Eq⟩
          exact ⟨⟨e₁, (hSiteEq x₁ e₁ hx₁ hne1 (hx₁Eq.trans he₁Eq.symm)) ▸ hx₁, hl₁⟩,
                 ⟨e₂, fun h => he₂' (Finset.mem_image.mpr ⟨e₂, h, he₂Eq⟩), hl₂⟩⟩
  have hSingle : ∀ T x,
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T) B O_B x =
      ∑ w : Dom ⟨1, ⟨1, by decide⟩⟩, ι w (x ⟨⟨1, 0⟩, hL10B⟩) *
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A O_A (fun leg =>
          if h11' : leg.1 = ⟨1, ⟨1, by decide⟩⟩ then cast (by rw [h11']) w
          else
            have hMem : leg.1 ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
              rw [← hOA_eq]; exact leg.2
            have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMem).resolve_left h11')
            cast ((hDom'_eq hEx.choose (Finset.mem_erase.mp hEx.choose_spec.1).1).trans (congrArg Dom hEx.choose_spec.2))
              (x ⟨hEx.choose, (Finset.mem_erase.mp hEx.choose_spec.1).2⟩)) := by
    intro T x
    let IntB := B.biUnion (multiArmThetaInc 3 theta322ArmLen) \ O_B
    let IntA := A.biUnion (multiArmThetaInc 3 theta332ArmLen) \ O_A
    have hIntEq : IntA = IntB.image leg322To332 := by
      ext l; simp only [IntA, IntB, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image]
      by_cases hl11 : l = ⟨1, ⟨1, by decide⟩⟩
      · subst hl11; simp [hOA_eq, leg322To332_ne_mid]
      · by_cases hl10 : l = ⟨1, ⟨0, by decide⟩⟩
        · subst hl10; constructor
          · rintro ⟨⟨e, he, hle⟩, _⟩; exfalso
            cases e with | src => exact hNoSrc he | snk => exact absurd hle (by decide) | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10 he | exact absurd hle (by decide)
          · rintro ⟨l', ⟨_, hNotO⟩, hEq⟩
            have hEq' : leg322To332 l' = leg322To332 ⟨1, ⟨0, by decide⟩⟩ := hEq
            exact absurd ((leg322To332_injective hEq').symm ▸ hL10B) hNotO
        · obtain ⟨l', rfl⟩ : ∃ l', leg322To332 l' = l := by
            rcases l with ⟨a', j'⟩; fin_cases a' <;> fin_cases j'
            · exact ⟨⟨0, 0⟩, rfl⟩
            · exact ⟨⟨0, 1⟩, rfl⟩
            · exact ⟨⟨0, 2⟩, rfl⟩
            · exact absurd rfl hl10
            · exact absurd rfl hl11
            · exact ⟨⟨1, 1⟩, rfl⟩
            · exact ⟨⟨2, 0⟩, rfl⟩
            · exact ⟨⟨2, 1⟩, rfl⟩
          have hne0 : l' ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => hl10 (by rw [h]; rfl)
          simp only [leg322To332_injective.eq_iff, exists_eq_right]
          have hOIff : leg322To332 l' ∈ O_A ↔ l' ∈ O_B := by
            rw [hOA_eq]
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, hl11, false_or, leg322To332_injective.eq_iff, exists_eq_right]
            exact and_iff_right hne0
          rw [hOIff]; refine and_congr ?_ Iff.rfl
          constructor
          · rintro ⟨e, he, hle⟩; exact ⟨site332To322 e, Finset.mem_image.mpr ⟨e, he, rfl⟩, leg322To332_inc_match e l' hle⟩
          · rintro ⟨e', he', hle'⟩; rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
            refine ⟨e, he, ?_⟩
            have hNeSrc : e ≠ .src := fun h => hNoSrc (h ▸ he)
            have hNe10 : e ≠ .site 1 ⟨0, by decide⟩ := fun h => hNo10 (h ▸ he)
            have hEqL : legMapSnk l' = leg322To332 l' := by
              rcases l' with ⟨a', j'⟩; fin_cases a' <;> fin_cases j' <;> first | rfl | exact absurd rfl hne0
            rw [← hEqL]; exact (legMapSnk_inc_iff e l' hNeSrc hNe10).mpr hle'
    let eW : LegAssign Dom' IntB ≃ LegAssign Dom IntA :=
      { toFun := fun wB leg =>
          have hMem : leg.1 ∈ IntB.image leg322To332 := by rw [← hIntEq]; exact leg.2
          have hEx := Finset.mem_image.mp hMem
          have hne0 : hEx.choose ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => (Finset.mem_sdiff.mp hEx.choose_spec.1).2 (h ▸ hL10B)
          cast ((hDom'_eq hEx.choose hne0).trans (congrArg Dom hEx.choose_spec.2)) (wB ⟨hEx.choose, hEx.choose_spec.1⟩)
        invFun := fun wA leg =>
          have hne0 : leg.1 ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => (Finset.mem_sdiff.mp leg.2).2 (h ▸ hL10B)
          cast (hDom'_eq leg.1 hne0).symm (wA ⟨leg322To332 leg.1, by rw [hIntEq]; exact Finset.mem_image_of_mem _ leg.2⟩)
        left_inv := fun wB => funext fun ⟨l', hl'⟩ => by
          have hMem : leg322To332 l' ∈ IntB.image leg322To332 := Finset.mem_image_of_mem leg322To332 hl'
          have hEx := Finset.mem_image.mp hMem
          have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ IntB) (hb : b ∈ IntB) (hC : Dom' a = Dom' b),
              cast hC (wB ⟨a, ha⟩) = wB ⟨b, hb⟩ := by rintro _ _ rfl _ _ _; rfl
          dsimp only; rw [cast_cast]; exact hAux _ l' (leg322To332_injective hEx.choose_spec.2) _ hl' _
        right_inv := fun wA => funext fun ⟨lv, hlv⟩ => by
          have hMem : lv ∈ IntB.image leg322To332 := by rw [← hIntEq]; exact hlv
          have hEx := Finset.mem_image.mp hMem
          have hAux : ∀ (l₁ l₂ : MultiArmLeg 3 theta332ArmLen) (hl : l₁ = l₂) (h1 : l₁ ∈ IntA) (h2 : l₂ ∈ IntA),
              cast (congrArg Dom hl) (wA ⟨l₁, h1⟩) = wA ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
          dsimp only; rw [cast_cast]; exact hAux _ lv hEx.choose_spec.2 _ hlv }
    let eSite : ↥B ≃ ↥A :=
      { toFun := fun e =>
          ⟨site322To332Snk e.1, by
            rcases Finset.mem_image.mp e.2 with ⟨x, hx, hxEq⟩
            have hEq : site322To332Snk e.1 = x := by
              cases x with
              | src => rw [← hxEq]; rfl
              | snk => rw [← hxEq]; rfl
              | site a' k' => fin_cases a' <;> fin_cases k' <;> (rw [← hxEq]; first | rfl | exact absurd hx hNo10)
            exact hEq ▸ hx⟩
        invFun := fun e => ⟨site332To322 e.1, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext <| by cases e with | src => rfl | snk => rfl | site a' k' => fin_cases a' <;> fin_cases k' <;> rfl
        right_inv := fun ⟨e, he⟩ => Subtype.ext <| by cases e with | src => rfl | snk => rfl | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact absurd he hNo10 | rfl }
    let eSplit : (Unit ⊕ ↥(B.erase (.site 1 ⟨0, by decide⟩))) ≃ ↥B :=
      { toFun := fun s => match s with | Sum.inl () => ⟨.site 1 ⟨0, by decide⟩, h10B⟩ | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
        invFun := fun e => if h : e.1 = .site 1 ⟨0, by decide⟩ then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
        left_inv := fun s => by cases s with | inl u => simp | inr e => simp [(Finset.mem_erase.mp e.2).1]
        right_inv := fun ⟨e, _⟩ => by by_cases h : e = .site 1 ⟨0, by decide⟩ <;> simp [h] }
    unfold evalSubTNK; change (∑ wB : LegAssign Dom' IntB, _) = _
    trans ∑ wB : LegAssign Dom' IntB, ∑ w : Dom ⟨1, ⟨1, by decide⟩⟩,
        ι w (x ⟨⟨1, 0⟩, hL10B⟩) * ∏ e : ↥A, T e.1 (fun leg =>
          if h : leg.1 ∈ O_A then
            if h11' : leg.1 = ⟨1, ⟨1, by decide⟩⟩ then cast (by rw [h11']) w
            else
              have hMem : leg.1 ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
                rw [← hOA_eq]; exact h
              have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMem).resolve_left h11')
              cast ((hDom'_eq hEx.choose (Finset.mem_erase.mp hEx.choose_spec.1).1).trans (congrArg Dom hEx.choose_spec.2))
                (x ⟨hEx.choose, (Finset.mem_erase.mp hEx.choose_spec.1).2⟩)
          else eW wB ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)
    · refine Finset.sum_congr rfl fun wB _ => ?_
      rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type, Fintype.prod_unique]
      dsimp only [eSplit, Equiv.coe_fn_mk, shortT, shortArm1Tensor, shortArm1Tensor]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Equiv.prod_comp eSite, ← Equiv.prod_comp eSplit, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
      have hComm : ∀ a b c : K, a * b * c = b * (a * c) := fun a b c => by ring
      rw [hComm]; congr 1
      · have hL : (⟨1, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B := hL10B
        simp only [hL, ↓reduceDIte]
      · congr 1
        · dsimp only [eSite, eSplit, Equiv.coe_fn_mk, site322To332Snk, multiSiteMat]
          congr 1; funext ⟨lv, hlv⟩
          by_cases h12 : lv = ⟨1, ⟨2, by decide⟩⟩
          · subst h12
            have hEq2 : (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) = ⟨1, (⟨1, by decide⟩ : Fin (theta332ArmLen 1)).succ⟩ := rfl
            have hOIff : (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O_A ↔ (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B := by
              rw [hOA_eq, Finset.mem_insert, Finset.mem_image]
              constructor
              · rintro (h | ⟨a, ha, hEq⟩)
                · exact absurd h (by decide)
                · have ha1 : a = ⟨1, ⟨1, by decide⟩⟩ := leg322To332_injective hEq
                  exact ha1 ▸ (Finset.mem_erase.mp ha).2
              · intro h; exact Or.inr ⟨⟨1, ⟨1, by decide⟩⟩, Finset.mem_erase.mpr ⟨by decide, h⟩, rfl⟩
            simp only [hEq2, ↓reduceDIte]
            split_ifs <;> first
              | exact absurd ‹_› (by decide)
              | exact absurd (hOIff.mpr ‹_›) ‹_›
              | exact absurd (hOIff.mp ‹_›) ‹_›
              | (have hMem : (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
                   rw [← hOA_eq]; assumption
                 have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMem).resolve_left (by decide))
                 have hEqL : hEx.choose = ⟨1, ⟨1, by decide⟩⟩ := leg322To332_injective hEx.choose_spec.2
                 have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ O_B) (hb : b ∈ O_B) (hC1 : Dom' a = Dom ⟨1, 2⟩) (hC2 : Dom' b = Dom ⟨1, 2⟩),
                     cast hC1 (x ⟨a, ha⟩) = cast hC2 (x ⟨b, hb⟩) := by rintro _ _ rfl _ _ _ _; rfl
                 exact (hAux _ _ hEqL _ ‹_› _ rfl).symm)
              | (dsimp only [eW, Equiv.coe_fn_mk]
                 have hMem : (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntB.image leg322To332 := by
                   rw [← hIntEq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.site 1 ⟨1, by decide⟩, h11, by decide⟩, ‹_›⟩
                 have hEx := Finset.mem_image.mp hMem
                 have hEqL : hEx.choose = ⟨1, ⟨1, by decide⟩⟩ := leg322To332_injective hEx.choose_spec.2
                 have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ IntB) (hb : b ∈ IntB) (hC1 : Dom' a = Dom ⟨1, 2⟩) (hC2 : Dom' b = Dom ⟨1, 2⟩),
                     cast hC1 (wB ⟨a, ha⟩) = cast hC2 (wB ⟨b, hb⟩) := by rintro _ _ rfl _ _ _ _; rfl
                 exact (hAux _ _ hEqL _ _ _ rfl).symm)
          · have h11' : lv = ⟨1, ⟨1, by decide⟩⟩ :=
              (Finset.mem_insert.mp hlv).resolve_right (fun h => h12 (Finset.mem_singleton.mp h))
            subst h11'
            have hInO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O_A := by rw [hOA_eq]; exact Finset.mem_insert_self _ _
            have hNe2 : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨1, (⟨1, by decide⟩ : Fin (theta332ArmLen 1)).succ⟩ := by decide
            simp only [hNe2, hInO, ↓reduceDIte, cast_eq]
        · refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
          have hne10 := (Finset.mem_erase.mp hev).1
          have hneSrc : ev ≠ .src := fun h => hNoSrcB (h ▸ (Finset.mem_erase.mp hev).2)
          have hLegEq : ∀ (l' : MultiArmLeg 3 theta322ArmLen) (hl' : l' ∈ multiArmThetaInc 3 theta322ArmLen ev)
              (h1 : l' ≠ ⟨1, ⟨0, by decide⟩⟩) (h2 : leg322To332 l' ≠ ⟨1, ⟨1, by decide⟩⟩)
              (hInBi : leg322To332 l' ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen)),
              cast (hDom'_eq l' h1) (if hO : l' ∈ O_B then x ⟨l', hO⟩ else wB ⟨l', Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ev, (Finset.mem_erase.mp hev).2, hl'⟩, hO⟩⟩) =
              (if hO : leg322To332 l' ∈ O_A then
                (have hMem : leg322To332 l' ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
                   rw [← hOA_eq]; exact hO
                 have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMem).resolve_left h2)
                 cast ((hDom'_eq hEx.choose (Finset.mem_erase.mp hEx.choose_spec.1).1).trans (congrArg Dom hEx.choose_spec.2)) (x ⟨hEx.choose, (Finset.mem_erase.mp hEx.choose_spec.1).2⟩))
               else eW wB ⟨leg322To332 l', Finset.mem_sdiff.mpr ⟨hInBi, hO⟩⟩) := by
            intro l' hl' h1 h2 hInBi
            have hOIff : leg322To332 l' ∈ O_A ↔ l' ∈ O_B := by
              rw [hOA_eq]
              simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, h2, false_or, leg322To332_injective.eq_iff, exists_eq_right]
              exact and_iff_right h1
            by_cases hO : l' ∈ O_B
            · simp only [hO, hOIff.mpr hO, ↓reduceDIte]
              have hMem : leg322To332 l' ∈ insert ⟨1, ⟨1, by decide⟩⟩ ((O_B.erase ⟨1, ⟨0, by decide⟩⟩).image leg322To332) := by
                rw [← hOA_eq]; exact hOIff.mpr hO
              have hEx := Finset.mem_image.mp ((Finset.mem_insert.mp hMem).resolve_left h2)
              have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ O_B) (hb : b ∈ O_B) (hC1 : Dom' a = Dom (leg322To332 l')) (hC2 : Dom' b = Dom (leg322To332 l')),
                  cast hC1 (x ⟨a, ha⟩) = cast hC2 (x ⟨b, hb⟩) := by rintro _ _ rfl _ _ _ _; rfl
              exact (hAux _ l' (leg322To332_injective hEx.choose_spec.2) _ hO _ _).symm
            · simp only [hO, mt hOIff.mp hO, ↓reduceDIte, eW, Equiv.coe_fn_mk]
              have hMem : leg322To332 l' ∈ IntB.image leg322To332 := by
                rw [← hIntEq]; exact Finset.mem_sdiff.mpr ⟨hInBi, mt hOIff.mp hO⟩
              have hEx := Finset.mem_image.mp hMem
              have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ IntB) (hb : b ∈ IntB) (hC1 : Dom' a = Dom (leg322To332 l')) (hC2 : Dom' b = Dom (leg322To332 l')),
                  cast hC1 (wB ⟨a, ha⟩) = cast hC2 (wB ⟨b, hb⟩) := by rintro _ _ rfl _ _ _ _; rfl
              exact (hAux _ l' (leg322To332_injective hEx.choose_spec.2) _ _ _ _).symm
          cases ev with
          | src => exact absurd rfl hneSrc
          | snk =>
            have hInA : MultiArmSite.snk ∈ A := (eSite ⟨.snk, (Finset.mem_erase.mp hev).2⟩).2
            dsimp only [eSplit, eSite, Equiv.coe_fn_mk, site322To332Snk]
            congr 1; funext ⟨l, hl⟩
            simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hl
            rcases hl with ⟨a', rfl⟩
            match a' with
            | ⟨0, _⟩ => exact hLegEq ⟨0, 2⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨.snk, hInA, by decide⟩)
            | ⟨1, _⟩ => exact hLegEq ⟨1, 1⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨.snk, hInA, by decide⟩)
            | ⟨2, _⟩ => exact hLegEq ⟨2, 1⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨.snk, hInA, by decide⟩)
          | site a₁ k₁ =>
            fin_cases a₁
            · fin_cases k₁
              · have hInA : MultiArmSite.site 0 ⟨0, by decide⟩ ∈ A := (eSite ⟨.site 0 ⟨0, by decide⟩, (Finset.mem_erase.mp hev).2⟩).2
                dsimp only [eSplit, eSite, Equiv.coe_fn_mk, site322To332Snk]
                congr 1; funext ⟨l, hl⟩
                simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
                rcases hl with rfl | rfl
                · exact hLegEq ⟨0, 0⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨_, hInA, by decide⟩)
                · exact hLegEq ⟨0, 1⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨_, hInA, by decide⟩)
              · have hInA : MultiArmSite.site 0 ⟨1, by decide⟩ ∈ A := (eSite ⟨.site 0 ⟨1, by decide⟩, (Finset.mem_erase.mp hev).2⟩).2
                dsimp only [eSplit, eSite, Equiv.coe_fn_mk, site322To332Snk]
                congr 1; funext ⟨l, hl⟩
                simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
                rcases hl with rfl | rfl
                · exact hLegEq ⟨0, 1⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨_, hInA, by decide⟩)
                · exact hLegEq ⟨0, 2⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨_, hInA, by decide⟩)
            · fin_cases k₁; exact absurd rfl hne10
            · fin_cases k₁
              have hInA : MultiArmSite.site 2 ⟨0, by decide⟩ ∈ A := (eSite ⟨.site 2 ⟨0, by decide⟩, (Finset.mem_erase.mp hev).2⟩).2
              dsimp only [eSplit, eSite, Equiv.coe_fn_mk, site322To332Snk]
              congr 1; funext ⟨l, hl⟩
              simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl
              · exact hLegEq ⟨2, 0⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨_, hInA, by decide⟩)
              · exact hLegEq ⟨2, 1⟩ (by decide) (by decide) (by decide) (Finset.mem_biUnion.mpr ⟨_, hInA, by decide⟩)
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_; rw [← Equiv.sum_comp eW, Finset.mul_sum]
  funext x; rw [hSingle T₀ x, hSingle T₁ x, hEqA]

private lemma site332To322_eq_of_ne10 :
    ∀ x e : MultiArmSite 3 theta332ArmLen,
      x ≠ .site 1 ⟨0, by decide⟩ → e ≠ .site 1 ⟨0, by decide⟩ →
      site332To322 x = site332To322 e → x = e := by
  decide

private lemma liftArm1Dom_legMapSnk (Dom' : MultiArmLeg 3 theta322ArmLen → Type)
    (l' : MultiArmLeg 3 theta322ArmLen) :
    Dom' l' = liftArm1Dom Dom' true (legMapSnk l') := by
  rcases l' with ⟨a', j'⟩; fin_cases a' <;> fin_cases j' <;> rfl

private lemma singular332_obs_fwd {K : Type} [Field K]
    (P : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hPsep : IsSeparateHubThetaPrem 3 theta332ArmLen P)
    (hObs0 : ({MultiArmSite.site 1 ⟨0, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ P)
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (hPrem : ∀ A ∈ P, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
                      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A))
    (hGap : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₁ ∅) :
    let s0 : Finset (MultiArmSite 3 theta332ArmLen) := {.site 1 ⟨0, by decide⟩}
    let P' : Finset (Finset (MultiArmSite 3 theta322ArmLen)) := (P.erase s0).image mapObsArm1Zero
    ∃ (Dom' : MultiArmLeg 3 theta322ArmLen → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l)),
      (∀ l : MultiArmLeg 3 theta322ArmLen, Fintype.card (Dom' l) ≤ Fintype.card (Dom (leg322To332 l))) ∧
      ∃ (T'₀ T'₁ : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e)),
        (∀ B ∈ P', evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ B (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B) =
                   evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ B (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B)) ∧
        evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ ∅ := by
  intro s0 P'
  -- Step 1: Common matrix `M := multiSiteMat T₀ 1 0 = multiSiteMat T₁ 1 0` is nonzero!
  have hCommon0 : T₀ (.site 1 ⟨0, by decide⟩) = T₁ (.site 1 ⟨0, by decide⟩) := funext fun y => by
    have hB : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) s0 = multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨0, by decide⟩) := by decide
    have hEmp : s0.biUnion (multiArmThetaInc 3 theta332ArmLen) \ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) s0 = ∅ := by decide
    have hS1 : ∀ T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e),
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T s0 (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) s0) (fun leg => y ⟨leg.1, by rw [← hB]; exact leg.2⟩) =
        T (.site 1 ⟨0, by decide⟩) y := fun T => by
      unfold evalSubTNK
      let w0 : LegAssign Dom (s0.biUnion (multiArmThetaInc 3 theta332ArmLen) \
          boundaryLegs (multiArmThetaInc 3 theta332ArmLen) s0) :=
        fun l => absurd (by rw [← hEmp]; exact l.2) (Finset.notMem_empty _)
      rw [Finset.sum_eq_single w0 (fun _ _ hne => absurd (funext fun l => absurd (by rw [← hEmp]; exact l.2) (Finset.notMem_empty _)) hne) (fun h => absurd (Finset.mem_univ _) h),
          show (Finset.univ : Finset ↥s0) = {⟨.site 1 ⟨0, by decide⟩, Finset.mem_singleton_self _⟩} by
            ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact Finset.mem_singleton.mp he,
          Finset.prod_singleton]
      congr 1; funext ⟨l, hl⟩; simp [hB, hl]
    have hP := congrFun (hPrem s0 hObs0) (fun leg => y ⟨leg.1, by rw [← hB]; exact leg.2⟩)
    rwa [hS1 T₀, hS1 T₁] at hP
  let M : Matrix (Dom ⟨1, ⟨1, by decide⟩⟩) (Dom ⟨1, ⟨0, by decide⟩⟩) K := multiSiteMat T₀ 1 ⟨0, by decide⟩
  have hM1 : multiSiteMat T₁ 1 ⟨0, by decide⟩ = M := by ext u v; simp [M, multiSiteMat, hCommon0]
  have hMne0 : M ≠ 0 := fun h0 => hGap <| funext fun x => by
    have hZeroT : ∀ T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e),
        multiSiteMat T 1 ⟨0, by decide⟩ = 0 → evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T ∅ x = 0 := fun T hT0 => by
      unfold evalFullTNK evalSubTNK
      refine Finset.sum_eq_zero fun w _ => Finset.prod_eq_zero (Finset.mem_univ ⟨.site 1 ⟨0, by decide⟩, Finset.mem_univ _⟩) ?_
      have hEq : T (.site 1 ⟨0, by decide⟩) (fun leg =>
          if h : leg.1 ∈ (∅ : Finset (MultiArmLeg 3 theta332ArmLen)) then x ⟨leg.1, h⟩
          else w ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.site 1 ⟨0, by decide⟩, Finset.mem_univ _, leg.2⟩, h⟩⟩) =
        multiSiteMat T 1 ⟨0, by decide⟩ (w ⟨⟨1, ⟨1, by decide⟩⟩, by decide⟩) (w ⟨⟨1, ⟨0, by decide⟩⟩, by decide⟩) := by
        dsimp only [multiSiteMat]; congr 1; funext ⟨lv, hlv⟩
        by_cases hO : lv = ⟨1, (⟨0, by decide⟩ : Fin (theta332ArmLen 1)).succ⟩
        · subst hO; simp only [Finset.notMem_empty, ↓reduceDIte]; rfl
        · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
          have hI := hlv.resolve_right hO; subst hI
          simp only [hO, Finset.notMem_empty, ↓reduceDIte]; rfl
      rw [hEq, hT0]; rfl
    rw [hZeroT T₀ h0, hZeroT T₁ (hM1.trans h0)]
  rcases matrix_image_factorization M hMne0 with ⟨r, hr1, hrV, hrW, ι, π, ι_L, π_R, hιπ, hιLι, hππR⟩
  let Dom' := shortArm1Dom Dom r
  let shortT := shortArm1Tensor ι π
  have hDom'_eq := shortArm1Dom_eq Dom r
  have hCardDom' : ∀ l : MultiArmLeg 3 theta322ArmLen, Fintype.card (Dom' l) ≤ Fintype.card (Dom (leg322To332 l)) := fun ⟨a, j⟩ => by
    fin_cases a <;> fin_cases j <;> dsimp only [Dom', shortArm1Dom, leg322To332]
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · convert hrV using 1
      · exact (Fintype.card_congr (Equiv.refl (Fin r))).trans (Fintype.card_fin r)
      · rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  -- Case 1: `.src ∉ A`, `.site 1 0 ∉ A`, `.site 1 1 ∉ A`: `A` avoids arm 1 completely!
  have hCaseAvoid : ∀ (A : Finset (MultiArmSite 3 theta332ArmLen)),
      MultiArmSite.src ∉ A → MultiArmSite.site 1 ⟨0, by decide⟩ ∉ A → MultiArmSite.site 1 ⟨1, by decide⟩ ∉ A →
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) →
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T₀) (A.image site332To322)
        (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) =
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T₁) (A.image site332To322)
        (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) := by
    intro A hNoSrc hNo10 hNo11 hEqA
    have hNotL10 : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∉ (A.image site332To322).biUnion (multiArmThetaInc 3 theta322ArmLen) := by
      intro h
      rcases Finset.mem_biUnion.mp h with ⟨e', he', hl⟩
      rcases Finset.mem_image.mp he' with ⟨e, heA, rfl⟩
      cases e with
      | src => exact hNoSrc heA | snk => exact absurd hl (by decide)
      | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10 heA | exact hNo11 heA | exact absurd hl (by decide)
    -- On `A.image site332To322`, `shortT T` agrees identically with `fuseArm1 T` (up to `cast` on `l ≠ ⟨1, 0⟩`)!
    have hEqFuse : ∀ T x,
        evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T) (A.image site332To322)
          (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) x =
        evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T) (A.image site332To322)
          (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))
          (fun leg => cast (hDom'_eq leg.1 fun h => hNotL10 (h ▸ boundaryLegs_subset_biUnion _ _ leg.2)) (x leg)) := fun T x => by
      let O' := boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)
      let Int' := (A.image site332To322).biUnion (multiArmThetaInc 3 theta322ArmLen) \ O'
      let eW : LegAssign Dom' Int' ≃ LegAssign (fun l => Dom (leg322To332 l)) Int' :=
        { toFun := fun w leg => cast (hDom'_eq leg.1 fun h => hNotL10 (h ▸ (Finset.mem_sdiff.mp leg.2).1)) (w leg)
          invFun := fun w leg => cast (hDom'_eq leg.1 fun h => hNotL10 (h ▸ (Finset.mem_sdiff.mp leg.2).1)).symm (w leg)
          left_inv := fun w => funext fun leg => by simp
          right_inv := fun w => funext fun leg => by simp }
      unfold evalSubTNK; change (∑ w : LegAssign Dom' Int', _) = _
      rw [← Equiv.sum_comp eW.symm]
      refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun ⟨e', he'⟩ _ => ?_
      rcases Finset.mem_image.mp he' with ⟨e, heA, rfl⟩
      cases e with
      | src => exact absurd heA hNoSrc
      | snk =>
        simp only [site332To322, shortT, shortArm1Tensor, fuseArm1]; congr 1
      | site a₁ k₁ =>
        fin_cases a₁
        · fin_cases k₁
          · simp only [site332To322, shortT, shortArm1Tensor, fuseArm1]; congr 1
          · simp only [site332To322, shortT, shortArm1Tensor, fuseArm1]; congr 1
        · fin_cases k₁; exact absurd heA hNo10; exact absurd heA hNo11
        · fin_cases k₁
          simp only [site332To322, shortT, shortArm1Tensor, fuseArm1]; congr 1
    funext x; rw [hEqFuse T₀ x, hEqFuse T₁ x,
      evalSubTNK_fuseArm1 T₀ A (by simp [hNo10, hNo11]),
      evalSubTNK_fuseArm1 T₁ A (by simp [hNo10, hNo11]), hEqA]
  -- Helper: on any scope `A` with `.src ∈ A, .site 1 0 ∉ A, .site 1 1 ∉ A` (depth 0 on arm 1):
  -- `evalSubTNK (shortT T) A'` is `π` applied to the open `⟨1, 0⟩`-leg of `evalSubTNK T A`!
  have hCaseSrc0 : ∀ (A : Finset (MultiArmSite 3 theta332ArmLen)),
      MultiArmSite.src ∈ A → MultiArmSite.site 1 ⟨0, by decide⟩ ∉ A → MultiArmSite.site 1 ⟨1, by decide⟩ ∉ A →
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) →
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T₀) ((A.erase (.site 1 ⟨0, by decide⟩)).image site332To322)
        (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) ((A.erase (.site 1 ⟨0, by decide⟩)).image site332To322)) =
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T₁) ((A.erase (.site 1 ⟨0, by decide⟩)).image site332To322)
        (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) ((A.erase (.site 1 ⟨0, by decide⟩)).image site332To322)) := by
    intro A hSrc hNo10 hNo11 hEqA
    have hEr : A.erase (.site 1 ⟨0, by decide⟩) = A := Finset.erase_eq_of_notMem hNo10
    rw [hEr]
    let B := A.image site332To322
    let O_B := boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B
    have hL10O : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨.src, Finset.mem_image.mpr ⟨.src, hSrc, rfl⟩, by decide⟩,
        ⟨.site 1 ⟨0, by decide⟩, (fun h => by
          rcases Finset.mem_image.mp h with ⟨e, heA, hEq⟩
          cases e with | src => cases hEq | snk => cases hEq | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10 heA | exact hNo11 heA | cases hEq), by decide⟩⟩
    have hSingle : ∀ T x,
        evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T) B O_B x =
        ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, π (x ⟨⟨1, 0⟩, hL10O⟩) v *
          evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T) B O_B (fun leg =>
            if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
            else cast (hDom'_eq leg.1 hl) (x leg)) := fun T x => by
      let IntB := B.biUnion (multiArmThetaInc 3 theta322ArmLen) \ O_B
      have hNotL10Int : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∉ IntB := fun h => (Finset.mem_sdiff.mp h).2 hL10O
      let eW : LegAssign Dom' IntB ≃ LegAssign (fun l => Dom (leg322To332 l)) IntB :=
        { toFun := fun w leg => cast (hDom'_eq leg.1 fun h => hNotL10Int (h ▸ leg.2)) (w leg)
          invFun := fun w leg => cast (hDom'_eq leg.1 fun h => hNotL10Int (h ▸ leg.2)).symm (w leg)
          left_inv := fun _ => funext fun _ => by simp
          right_inv := fun _ => funext fun _ => by simp }
      have hSrcB : MultiArmSite.src ∈ B := Finset.mem_image.mpr ⟨.src, hSrc, rfl⟩
      have hNo10B : MultiArmSite.site 1 ⟨0, by decide⟩ ∉ B := fun h => by
        rcases Finset.mem_image.mp h with ⟨e, heA, hEq⟩
        cases e with | src => cases hEq | snk => cases hEq | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10 heA | exact hNo11 heA | cases hEq
      let eS : (Unit ⊕ ↥(B.erase .src)) ≃ ↥B :=
        { toFun := fun s => match s with | Sum.inl () => ⟨.src, hSrcB⟩ | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
          invFun := fun e => if h : e.1 = .src then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
          left_inv := fun s => by cases s with | inl u => simp | inr e => simp [(Finset.mem_erase.mp e.2).1]
          right_inv := fun ⟨e, _⟩ => by by_cases h : e = .src <;> simp [h] }
      unfold evalSubTNK; change (∑ w : LegAssign Dom' IntB, _) = _
      rw [← Equiv.sum_comp eW.symm]
      trans ∑ w : LegAssign (fun l => Dom (leg322To332 l)) IntB, ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩,
          π (x ⟨⟨1, 0⟩, hL10O⟩) v * ∏ e : ↥B, fuseArm1 T e.1 (fun leg =>
            if h : leg.1 ∈ O_B then
              if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
              else cast (hDom'_eq leg.1 hl) (x ⟨leg.1, h⟩)
            else w ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique]
        dsimp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, shortArm1Tensor]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [mul_assoc]; congr 1
        · have hL : (⟨1, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B := hL10O
          simp only [hL, ↓reduceDIte]
        · rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
          congr 1
          · dsimp only [eS, Equiv.coe_fn_mk, fuseArm1]
            congr 1; funext ⟨⟨a', j'⟩, hl⟩
            fin_cases a' <;> fin_cases j' <;> first
              | exact absurd hl (by decide)
              | (by_cases hO : (⟨0, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B <;> simp [hO, eW]; done)
              | (have hL : (⟨1, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B := hL10O; simp only [hL, ↓reduceDIte]; rfl)
          · refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
            have hneSrc := (Finset.mem_erase.mp hev).1
            have hne10 : ev ≠ .site 1 ⟨0, by decide⟩ := fun h => hNo10B (h ▸ (Finset.mem_erase.mp hev).2)
            cases ev with
            | src => exact absurd rfl hneSrc
            | snk =>
              simp only [eS, Equiv.coe_fn_mk, fuseArm1]; congr 1
            | site a₁ k₁ =>
              fin_cases a₁
              · fin_cases k₁
                · simp only [eS, Equiv.coe_fn_mk, fuseArm1]; congr 1
                · simp only [eS, Equiv.coe_fn_mk, fuseArm1]; congr 1
              · fin_cases k₁; exact absurd rfl hne10
              · fin_cases k₁
                simp only [eS, Equiv.coe_fn_mk, fuseArm1]; congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    funext x; rw [hSingle T₀ x, hSingle T₁ x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [evalSubTNK_fuseArm1 T₀ A (by simp [hNo10, hNo11]), evalSubTNK_fuseArm1 T₁ A (by simp [hNo10, hNo11]), hEqA]
  -- Helper: on any scope `A` with `.src ∉ A, .site 1 0 ∈ A, .site 1 1 ∈ A`:
  -- precomposing the open `⟨1, 0⟩`-leg of `evalSubTNK T A` with `π_R` gives `evalSubTNK (shortT T) A'` (since `B * M * π_R = B * ι`)!
  have hCaseSnk2 : ∀ (A : Finset (MultiArmSite 3 theta332ArmLen)),
      MultiArmSite.src ∉ A → MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A → MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A →
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) →
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T₀) (A.image site332To322)
        (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) =
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T₁) (A.image site332To322)
        (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) := by
    intro A hNoSrc h10 h11 hEqA
    let B := A.image site332To322
    let O_B := boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B
    have h10B : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ B := Finset.mem_image.mpr ⟨.site 1 ⟨1, by decide⟩, h11, rfl⟩
    have hNoSrcB : MultiArmSite.src ∉ B := fun h => by
      rcases Finset.mem_image.mp h with ⟨e, he, hEq⟩; cases e with | src => exact hNoSrc he | snk => cases hEq | site a' k' => fin_cases a' <;> cases hEq
    have hL10B : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.site 1 ⟨0, by decide⟩, h10B, by decide⟩, ⟨.src, hNoSrcB, by decide⟩⟩
    have hPrecomp : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
        (_hTM : multiSiteMat T 1 ⟨0, by decide⟩ = M) (x : LegAssign Dom' O_B),
        evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T) B O_B x =
        ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, π_R v (x ⟨⟨1, 0⟩, hL10B⟩) *
          evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T) B O_B (fun leg =>
            if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
            else cast (hDom'_eq leg.1 hl) (x leg)) := fun T hTM x => by
      let IntB := B.biUnion (multiArmThetaInc 3 theta322ArmLen) \ O_B
      have hNotL10Int : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∉ IntB := fun h => (Finset.mem_sdiff.mp h).2 hL10B
      let eW : LegAssign Dom' IntB ≃ LegAssign (fun l => Dom (leg322To332 l)) IntB :=
        { toFun := fun w leg => cast (hDom'_eq leg.1 fun h => hNotL10Int (h ▸ leg.2)) (w leg)
          invFun := fun w leg => cast (hDom'_eq leg.1 fun h => hNotL10Int (h ▸ leg.2)).symm (w leg)
          left_inv := fun _ => funext fun _ => by simp
          right_inv := fun _ => funext fun _ => by simp }
      let eS : (Unit ⊕ ↥(B.erase (.site 1 ⟨0, by decide⟩))) ≃ ↥B :=
        { toFun := fun s => match s with | Sum.inl () => ⟨.site 1 ⟨0, by decide⟩, h10B⟩ | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
          invFun := fun e => if h : e.1 = .site 1 ⟨0, by decide⟩ then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
          left_inv := fun s => by cases s with | inl u => simp | inr e => simp [(Finset.mem_erase.mp e.2).1]
          right_inv := fun ⟨e, _⟩ => by by_cases h : e = .site 1 ⟨0, by decide⟩ <;> simp [h] }
      unfold evalSubTNK; change (∑ wB : LegAssign Dom' IntB, _) = _
      rw [← Equiv.sum_comp eW.symm]
      trans ∑ wB : LegAssign (fun l => Dom (leg322To332 l)) IntB, ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩,
          π_R v (x ⟨⟨1, 0⟩, hL10B⟩) * ∏ e : ↥B, fuseArm1 T e.1 (fun leg =>
            if h : leg.1 ∈ O_B then
              if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
              else cast (hDom'_eq leg.1 hl) (x ⟨leg.1, h⟩)
            else wB ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)
      · refine Finset.sum_congr rfl fun wB _ => ?_
        rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique]
        have hMπR : M * π_R = ι := by rw [← hιπ, Matrix.mul_assoc, hππR, Matrix.mul_one]
        have hFact : shortT T (.site 1 ⟨0, by decide⟩) (fun leg => if h : leg.1 ∈ O_B then x ⟨leg.1, h⟩ else eW.symm wB ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, leg.2⟩, h⟩⟩) =
            ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, π_R v (x ⟨⟨1, 0⟩, hL10B⟩) *
              fuseArm1 T (.site 1 ⟨0, by decide⟩) (fun leg =>
                if h : leg.1 ∈ O_B then (if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v else cast (hDom'_eq leg.1 hl) (x ⟨leg.1, h⟩))
                else wB ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, leg.2⟩, h⟩⟩) := by
          dsimp only [shortT, shortArm1Tensor, fuseArm1]
          have hL : (⟨1, 0⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B := hL10B
          simp only [hL, ↓reduceDIte, hTM]
          have hEntry : ∀ w, ι w (x ⟨⟨1, 0⟩, hL10B⟩) =
              ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩, M w v * π_R v (x ⟨⟨1, 0⟩, hL10B⟩) := fun w => by
            let k : Fin r := x ⟨⟨1, 0⟩, hL10B⟩
            change ι w k = ∑ v, M w v * π_R v k
            rw [← hMπR, Matrix.mul_apply]
          trans ∑ w : Dom ⟨1, ⟨1, by decide⟩⟩, ∑ v : Dom ⟨1, ⟨0, by decide⟩⟩,
              multiSiteMat T 1 ⟨1, by decide⟩
                (if h : (⟨1, 1⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B then x ⟨⟨1, 1⟩, h⟩
                 else eW.symm wB ⟨⟨1, 1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, by decide⟩, h⟩⟩) w *
              (M w v * π_R v (x ⟨⟨1, 0⟩, hL10B⟩))
          · refine Finset.sum_congr rfl fun w _ => ?_
            rw [hEntry w, Finset.mul_sum]; rfl
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hArg1 : (if h : (⟨1, 1⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B then x ⟨⟨1, 1⟩, h⟩
                else eW.symm wB ⟨⟨1, 1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, by decide⟩, h⟩⟩) =
                (if h : (⟨1, 1⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B then
                  if hl : (⟨1, 1⟩ : MultiArmLeg 3 theta322ArmLen) = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
                  else cast (hDom'_eq _ hl) (x ⟨⟨1, 1⟩, h⟩)
                 else wB ⟨⟨1, 1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, by decide⟩, h⟩⟩) := by
              by_cases hO : (⟨1, 1⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B
              · simp only [hO, ↓reduceDIte]
                have hne : (⟨1, 1⟩ : MultiArmLeg 3 theta322ArmLen) ≠ ⟨1, ⟨0, by decide⟩⟩ := by decide
                simp only [hne, ↓reduceDIte]; rfl
              · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]; rfl
            have hArg2 : (if h : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) ∈ O_B then
                if hl : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta322ArmLen) = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
                else cast (hDom'_eq _ hl) (x ⟨_, h⟩)
                else wB ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, h10B, by decide⟩, h⟩⟩) = v := by
              simp only [hL10B, ↓reduceDIte]; rfl
            have hMul : ∀ (a b c d e : K), a = d → b = e → a * (b * c) = c * (d * e) := by rintro _ _ _ _ _ rfl rfl; ring
            exact hMul _ _ _ _ _ (congrFun (congrArg (multiSiteMat T 1 ⟨1, by decide⟩) hArg1) w) (congrArg (M w) hArg2.symm)
        dsimp only [eS, Equiv.coe_fn_mk]; rw [hFact, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), mul_assoc]
        congr 1; congr 1
        refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
        have hne10 := (Finset.mem_erase.mp hev).1
        have hneSrc : ev ≠ .src := fun h => hNoSrcB (h ▸ (Finset.mem_erase.mp hev).2)
        cases ev with
        | src => exact absurd rfl hneSrc
        | snk =>
          simp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; congr 1
        | site a₁ k₁ =>
          fin_cases a₁
          · fin_cases k₁
            · simp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; congr 1
            · simp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; congr 1
          · fin_cases k₁; exact absurd rfl hne10
          · fin_cases k₁
            simp only [eS, Equiv.coe_fn_mk, shortT, shortArm1Tensor, fuseArm1]; congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    funext x; rw [hPrecomp T₀ rfl x, hPrecomp T₁ hM1 x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [evalSubTNK_fuseArm1 T₀ A (by simp [h10, h11]), evalSubTNK_fuseArm1 T₁ A (by simp [h10, h11]), hEqA]
  -- Assemble all premises `B ∈ P'` and `evalFullTNK`!
  refine ⟨Dom', instFintypeShortArm1Dom, instDecidableEqShortArm1Dom, hCardDom', shortT T₀, shortT T₁, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hAe, rfl⟩
    rcases Finset.mem_erase.mp hAe with ⟨hAne, hA⟩
    have hEqA := hPrem A hA
    by_cases hSrc : MultiArmSite.src ∈ A
    · have hMap : mapObsArm1Zero A = (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 := by
        simp only [mapObsArm1Zero, hSrc, ↓reduceIte]
      rw [hMap]
      have hNoSnk : MultiArmSite.snk ∉ A := fun h => (hPsep A hA).2 ⟨hSrc, h⟩
      by_cases h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A
      · by_cases h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A
        · rw [shortArm1_imgEqAll3 A h11]; funext x
          rw [shortArm1_caseAllThree ι π M hιπ T₀ rfl A hSrc h10 h11 x, shortArm1_caseAllThree ι π M hιπ T₁ hM1 A hSrc h10 h11 x,
              evalSubTNK_fuseArm1 T₀ A (by simp [h10, h11]), evalSubTNK_fuseArm1 T₁ A (by simp [h10, h11]), hEqA]
        · exact shortArm1_caseSrc1 ι π ι_L M hιπ hιLι T₀ T₁ rfl hM1 A hSrc h10 h11 hEqA
      · have hNo11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∉ A := fun h => h10 (singular332_obs_srcPrefix A (hPsep A hA).1 hSrc hNoSnk h)
        exact hCaseSrc0 A hSrc h10 hNo11 hEqA
    · have hMap : mapObsArm1Zero A = A.image site332To322 := by
        simp only [mapObsArm1Zero, hSrc, ↓reduceIte]
      rw [hMap]
      by_cases h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A
      · by_cases h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A
        · exact hCaseSnk2 A hSrc h10 h11 hEqA
        · exact shortArm1_caseSnk1 ι π T₀ T₁ A hSrc h10 h11 hEqA
      · have hNo10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∉ A := fun h10 => by
          by_cases hSnk : MultiArmSite.snk ∈ A
          · exact h11 (singular332_obs_snkSuffix A (hPsep A hA).1 hSnk hSrc h10)
          · rcases theta332_conn_noHub_arm1 (hPsep A hA).1 hSrc hSnk (Or.inl h10) with hEq | hEq | hEq
            · exact hAne hEq
            · exact h11 (hEq ▸ Finset.mem_singleton_self _)
            · exact h11 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact hCaseAvoid A hSrc hNo10 h11 hEqA
  · -- `evalFullTNK (shortT T) = evalFullTNK T` by `shortArm1_caseAllThree` at `A = Finset.univ`!
    have hFullShort : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
        (_ : multiSiteMat T 1 ⟨0, by decide⟩ = M),
        evalFullTNK (multiArmThetaInc 3 theta322ArmLen) (shortT T) ∅ emptyLegAssign =
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T ∅ emptyLegAssign := by
      intro T hTM
      have hUniv : (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).image site332To322 = Finset.univ := by decide
      have hB322 : boundaryLegs (multiArmThetaInc 3 theta322ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
      have hB332 : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
      have hAll3 := shortArm1_caseAllThree ι π M hιπ T hTM Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
        (cast (by rw [hUniv, hB322]) (emptyLegAssign : LegAssign Dom' ∅))
      have hC : ∀ {E L : Type} [DecidableEq L] (inc : E → Finset L) (D : L → Type) [∀ l, Fintype (D l)]
          (Tf : ∀ e, HNTensorK K D (inc e)) (S₁ S₂ : Finset E) (hS : S₁ = S₂) (O : Finset L) (hO : O = ∅) (x : LegAssign D O),
          evalSubTNK inc Tf S₁ O x = evalSubTNK inc Tf S₂ ∅ emptyLegAssign := by
        rintro _ _ _ _ _ _ _ _ _ rfl _ rfl x; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
      unfold evalFullTNK
      rw [← hC _ _ _ _ Finset.univ hUniv (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (Finset.univ.image site332To322))
            (by rw [hUniv]; exact hB322), hAll3,
          evalSubTNK_fuseArm1 T Finset.univ (by simp), hC _ _ _ Finset.univ Finset.univ rfl _ hB332 _]
    intro hEq; apply hGap; funext x
    rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _),
        ← hFullShort T₀ rfl, ← hFullShort T₁ hM1]
    exact congrFun hEq emptyLegAssign

private lemma singular332_obs_bwd_snk1 {K : Type} [Field K]
    {Dom' : MultiArmLeg 3 theta322ArmLen → Type} [∀ l, Fintype (Dom' l)] [∀ l, DecidableEq (Dom' l)]
    (T'₀ T'₁ : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e))
    (A : Finset (MultiArmSite 3 theta332ArmLen))
    (hNoSrc : MultiArmSite.src ∉ A) (hNo10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∉ A) (h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) :
    let : ∀ l, Fintype (liftArm1Dom Dom' true l) := liftArm1DomFintype true
    evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₀) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
    evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₁) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) ↔
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ (A.image site332To322) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) =
    evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ (A.image site332To322) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) := by
  let : ∀ l, Fintype (liftArm1Dom Dom' true l) := liftArm1DomFintype true
  have hBdryM : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A =
      (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image legMapSnk := by
    ext l; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    by_cases hl10 : l = ⟨1, ⟨0, by decide⟩⟩
    · subst hl10; constructor
      · rintro ⟨⟨e₁, he₁, hl₁⟩, _⟩; exfalso
        cases e₁ with | src => exact hNoSrc he₁ | snk => exact absurd hl₁ (by decide) | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10 he₁ | exact absurd hl₁ (by decide)
      · rintro ⟨l', _, hEq⟩; exact absurd hEq (legMapSnk_ne_10 l')
    · obtain ⟨l', rfl⟩ : ∃ l', legMapSnk l' = l := by
        rcases l with ⟨a', j'⟩; fin_cases a' <;> fin_cases j'
        · exact ⟨⟨0, 0⟩, rfl⟩
        · exact ⟨⟨0, 1⟩, rfl⟩
        · exact ⟨⟨0, 2⟩, rfl⟩
        · exact absurd rfl hl10
        · exact ⟨⟨1, 0⟩, rfl⟩
        · exact ⟨⟨1, 1⟩, rfl⟩
        · exact ⟨⟨2, 0⟩, rfl⟩
        · exact ⟨⟨2, 1⟩, rfl⟩
      simp only [legMapSnk_injective.eq_iff, exists_eq_right]
      have h10B : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A.image site332To322 := Finset.mem_image.mpr ⟨.site 1 ⟨1, by decide⟩, h11, rfl⟩
      have hNoSrcB : MultiArmSite.src ∉ A.image site332To322 := fun h => by
        rcases Finset.mem_image.mp h with ⟨e, he, hEq⟩; cases e with | src => exact hNoSrc he | snk => cases hEq | site a' k' => fin_cases a' <;> cases hEq
      by_cases hl'0 : l' = ⟨1, ⟨0, by decide⟩⟩
      · subst hl'0
        exact ⟨fun _ => ⟨⟨.site 1 ⟨0, by decide⟩, Finset.mem_image.mp h10B, by decide⟩,
                         ⟨.src, fun h => hNoSrcB (Finset.mem_image.mpr h), by decide⟩⟩,
               fun _ => ⟨⟨.site 1 ⟨1, by decide⟩, h11, by decide⟩, ⟨.site 1 ⟨0, by decide⟩, hNo10, by decide⟩⟩⟩
      · have hEqL : legMapSnk l' = leg322To332 l' := by
          rcases l' with ⟨a', j'⟩; fin_cases a' <;> fin_cases j' <;> first | rfl | exact absurd rfl hl'0
        rw [hEqL]
        have hSiteEq : ∀ x e : MultiArmSite 3 theta332ArmLen,
            x ∈ A → e ≠ .site 1 ⟨0, by decide⟩ → site332To322 x = site332To322 e → x = e :=
          fun x e hx hneE hEq => site332To322_eq_of_ne10 x e (fun h => hNo10 (h ▸ hx)) hneE hEq
        constructor
        · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
          refine ⟨⟨site332To322 e₁, ⟨e₁, he₁, rfl⟩, (leg322To332_inc_ne10 e₁ l' hl'0 hl₁).2⟩,
                  ⟨site332To322 e₂, fun ⟨x, hx, hxEq⟩ => ?_, (leg322To332_inc_ne10 e₂ l' hl'0 hl₂).2⟩⟩
          exact he₂ ((hSiteEq x e₂ hx (leg322To332_inc_ne10 e₂ l' hl'0 hl₂).1 hxEq) ▸ hx)
        · rintro ⟨⟨e₁', ⟨x₁, hx₁, hx₁Eq⟩, hl₁'⟩, ⟨e₂', he₂', hl₂'⟩⟩
          rcases leg322To332_inc_ne10_back e₁' l' hl'0 hl₁' with ⟨e₁, he₁Eq, hne1, hl₁⟩
          rcases leg322To332_inc_ne10_back e₂' l' hl'0 hl₂' with ⟨e₂, he₂Eq, hne2, hl₂⟩
          exact ⟨⟨e₁, (hSiteEq x₁ e₁ hx₁ hne1 (hx₁Eq.trans he₁Eq.symm)) ▸ hx₁, hl₁⟩,
                 ⟨e₂, fun h => he₂' ⟨e₂, h, he₂Eq⟩, hl₂⟩⟩
  have hRel : ∀ (T : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e))
      (x : LegAssign (liftArm1Dom Dom' true) (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)),
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x =
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T (A.image site332To322) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))
        (fun leg => cast (liftArm1Dom_legMapSnk Dom' leg.1).symm
          (x ⟨legMapSnk leg.1, by rw [hBdryM]; exact Finset.mem_image_of_mem _ leg.2⟩)) := by
    intro T x
    let B := A.image site332To322
    let O_B := boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B
    let O_A := boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A
    let IntB := B.biUnion (multiArmThetaInc 3 theta322ArmLen) \ O_B
    let IntA := A.biUnion (multiArmThetaInc 3 theta332ArmLen) \ O_A
    have hIntM : IntA = IntB.image legMapSnk := by
      ext l; simp only [IntA, IntB, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image]
      by_cases hl10 : l = ⟨1, ⟨0, by decide⟩⟩
      · subst hl10; constructor
        · rintro ⟨⟨e, he, hl⟩, _⟩; exfalso
          cases e with | src => exact hNoSrc he | snk => exact absurd hl (by decide) | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hNo10 he | exact absurd hl (by decide)
        · rintro ⟨l', _, hEq⟩; exact absurd hEq (legMapSnk_ne_10 l')
      · obtain ⟨l', rfl⟩ : ∃ l', legMapSnk l' = l := by
          rcases l with ⟨a', j'⟩; fin_cases a' <;> fin_cases j'
          · exact ⟨⟨0, 0⟩, rfl⟩
          · exact ⟨⟨0, 1⟩, rfl⟩
          · exact ⟨⟨0, 2⟩, rfl⟩
          · exact absurd rfl hl10
          · exact ⟨⟨1, 0⟩, rfl⟩
          · exact ⟨⟨1, 1⟩, rfl⟩
          · exact ⟨⟨2, 0⟩, rfl⟩
          · exact ⟨⟨2, 1⟩, rfl⟩
        dsimp only [O_A, O_B, B]
        simp only [legMapSnk_injective.eq_iff, exists_eq_right, hBdryM, legMapSnk_injective.mem_finset_image]
        refine and_congr ?_ Iff.rfl
        constructor
        · rintro ⟨e, he, hl⟩
          exact ⟨site332To322 e, Finset.mem_image.mpr ⟨e, he, rfl⟩,
            (legMapSnk_inc_iff e l' (fun h => hNoSrc (h ▸ he)) (fun h => hNo10 (h ▸ he))).mp hl⟩
        · rintro ⟨e', he', hl'⟩; rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          exact ⟨e, he, (legMapSnk_inc_iff e l' (fun h => hNoSrc (h ▸ he)) (fun h => hNo10 (h ▸ he))).mpr hl'⟩
    let eW : LegAssign Dom' IntB ≃ LegAssign (liftArm1Dom Dom' true) IntA :=
      { toFun := fun wB leg =>
          have hMem : leg.1 ∈ IntB.image legMapSnk := by rw [← hIntM]; exact leg.2
          have hEx := Finset.mem_image.mp hMem
          cast ((liftArm1Dom_legMapSnk Dom' hEx.choose).trans (congrArg (liftArm1Dom Dom' true) hEx.choose_spec.2)) (wB ⟨hEx.choose, hEx.choose_spec.1⟩)
        invFun := fun wA leg => cast (liftArm1Dom_legMapSnk Dom' leg.1).symm (wA ⟨legMapSnk leg.1, by rw [hIntM]; exact Finset.mem_image_of_mem _ leg.2⟩)
        left_inv := fun wB => funext fun ⟨l', hl'⟩ => by
          have hMem : legMapSnk l' ∈ IntB.image legMapSnk := Finset.mem_image_of_mem legMapSnk hl'
          have hEx := Finset.mem_image.mp hMem
          have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ IntB) (hb : b ∈ IntB) (hC : Dom' a = Dom' b),
              cast hC (wB ⟨a, ha⟩) = wB ⟨b, hb⟩ := by rintro _ _ rfl _ _ _; rfl
          dsimp only; rw [cast_cast]; exact hAux _ l' (legMapSnk_injective hEx.choose_spec.2) _ hl' _
        right_inv := fun wA => funext fun ⟨lv, hlv⟩ => by
          have hMem : lv ∈ IntB.image legMapSnk := by rw [← hIntM]; exact hlv
          have hEx := Finset.mem_image.mp hMem
          have hAux : ∀ (l₁ l₂ : MultiArmLeg 3 theta332ArmLen) (hl : l₁ = l₂) (h1 : l₁ ∈ IntA) (h2 : l₂ ∈ IntA),
              cast (congrArg (liftArm1Dom Dom' true) hl) (wA ⟨l₁, h1⟩) = wA ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
          dsimp only; rw [cast_cast]; exact hAux _ lv hEx.choose_spec.2 _ hlv }
    let eS : ↥B ≃ ↥A :=
      { toFun := fun e =>
          ⟨site322To332Snk e.1, by
            rcases Finset.mem_image.mp e.2 with ⟨x, hx, hxEq⟩
            have hEq : site322To332Snk e.1 = x := by
              cases x with
              | src => rw [← hxEq]; rfl
              | snk => rw [← hxEq]; rfl
              | site a' k' => fin_cases a' <;> fin_cases k' <;> (rw [← hxEq]; first | rfl | exact absurd hx hNo10)
            exact hEq ▸ hx⟩
        invFun := fun e => ⟨site332To322 e.1, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext <| by cases e with | src => rfl | snk => rfl | site a' k' => fin_cases a' <;> fin_cases k' <;> rfl
        right_inv := fun ⟨e, he⟩ => Subtype.ext <| by cases e with | src => rfl | snk => rfl | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact absurd he hNo10 | rfl }
    unfold evalSubTNK; change (∑ wA : LegAssign (liftArm1Dom Dom' true) IntA, _) = _
    rw [← Equiv.sum_comp eW]
    refine Finset.sum_congr rfl fun wB _ => ?_; rw [← Equiv.prod_comp eS]
    refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
    have hVal : ∀ (l' : MultiArmLeg 3 theta322ArmLen) (hl' : l' ∈ multiArmThetaInc 3 theta322ArmLen ev)
        (hlA : legMapSnk l' ∈ multiArmThetaInc 3 theta332ArmLen (eS ⟨ev, hev⟩).1),
        cast (liftArm1Dom_legMapSnk Dom' l').symm
          (if hO : legMapSnk l' ∈ O_A then x ⟨legMapSnk l', hO⟩ else eW wB ⟨legMapSnk l', Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eS ⟨ev, hev⟩).1, (eS ⟨ev, hev⟩).2, hlA⟩, hO⟩⟩) =
        (if hO : l' ∈ O_B then cast (liftArm1Dom_legMapSnk Dom' l').symm (x ⟨legMapSnk l', by rw [hBdryM]; exact Finset.mem_image_of_mem _ hO⟩)
         else wB ⟨l', Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ev, hev, hl'⟩, hO⟩⟩) := by
      intro l' hl' hlA
      have hOIff : legMapSnk l' ∈ O_A ↔ l' ∈ O_B := by rw [show O_A = _ from hBdryM, legMapSnk_injective.mem_finset_image]
      by_cases hO : l' ∈ O_B
      · simp [hO, hOIff.mpr hO]
      · simp only [hO, mt hOIff.mp hO, ↓reduceDIte]
        have hEq := congrFun (eW.left_inv wB) ⟨l', Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ev, hev, hl'⟩, hO⟩⟩
        simpa [eW] using hEq
    cases ev with
    | src => exfalso; rcases Finset.mem_image.mp hev with ⟨z, hz, hzEq⟩; cases z with | src => exact hNoSrc hz | snk => cases hzEq | site a' k' => fin_cases a' <;> cases hzEq
    | snk =>
      change liftArm1 true T .snk _ = _
      dsimp only [liftArm1]
      congr 1; funext ⟨l, hl⟩
      simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hl
      rcases hl with ⟨a', rfl⟩
      fin_cases a'
      · exact hVal ⟨0, 2⟩ (by decide) (by change legMapSnk ⟨0, 2⟩ ∈ multiArmThetaInc 3 theta332ArmLen .snk; decide)
      · exact hVal ⟨1, 1⟩ (by decide) (by change legMapSnk ⟨1, 1⟩ ∈ multiArmThetaInc 3 theta332ArmLen .snk; decide)
      · exact hVal ⟨2, 1⟩ (by decide) (by change legMapSnk ⟨2, 1⟩ ∈ multiArmThetaInc 3 theta332ArmLen .snk; decide)
    | site a₁ k₁ =>
      fin_cases a₁
      · fin_cases k₁
        · change liftArm1 true T (.site 0 ⟨0, by decide⟩) _ = _
          dsimp only [liftArm1]
          congr 1; funext ⟨l, hl⟩
          simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact hVal ⟨0, 0⟩ (by decide) (by change legMapSnk ⟨0, 0⟩ ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨0, by decide⟩); decide)
          · exact hVal ⟨0, 1⟩ (by decide) (by change legMapSnk ⟨0, 1⟩ ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨0, by decide⟩); decide)
        · change liftArm1 true T (.site 0 ⟨1, by decide⟩) _ = _
          dsimp only [liftArm1]
          congr 1; funext ⟨l, hl⟩
          simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact hVal ⟨0, 1⟩ (by decide) (by change legMapSnk ⟨0, 1⟩ ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨1, by decide⟩); decide)
          · exact hVal ⟨0, 2⟩ (by decide) (by change legMapSnk ⟨0, 2⟩ ∈ multiArmThetaInc 3 theta332ArmLen (.site 0 ⟨1, by decide⟩); decide)
      · fin_cases k₁
        change liftArm1 true T (.site 1 ⟨1, by decide⟩) _ = _
        dsimp only [liftArm1, multiSiteMat]
        congr 1; funext ⟨l, hl⟩
        simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · have hNe : (⟨1, (⟨0, by decide⟩ : Fin (theta322ArmLen 1)).castSucc⟩ : MultiArmLeg 3 theta322ArmLen) ≠
              ⟨1, (⟨0, by decide⟩ : Fin (theta322ArmLen 1)).succ⟩ := by decide
          simp only [hNe, ↓reduceDIte]
          exact hVal ⟨1, 0⟩ (by decide) (by change legMapSnk ⟨1, 0⟩ ∈ multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨1, by decide⟩); decide)
        · simp only [↓reduceDIte]
          exact hVal ⟨1, 1⟩ (by decide) (by change legMapSnk ⟨1, 1⟩ ∈ multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨1, by decide⟩); decide)
      · fin_cases k₁
        change liftArm1 true T (.site 2 ⟨0, by decide⟩) _ = _
        dsimp only [liftArm1]
        congr 1; funext ⟨l, hl⟩
        simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact hVal ⟨2, 0⟩ (by decide) (by change legMapSnk ⟨2, 0⟩ ∈ multiArmThetaInc 3 theta332ArmLen (.site 2 ⟨0, by decide⟩); decide)
        · exact hVal ⟨2, 1⟩ (by decide) (by change legMapSnk ⟨2, 1⟩ ∈ multiArmThetaInc 3 theta332ArmLen (.site 2 ⟨0, by decide⟩); decide)
  constructor
  · intro hEq; funext x'
    let x : LegAssign (liftArm1Dom Dom' true) (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) := fun leg =>
      have hMem : leg.1 ∈ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image legMapSnk := by
        rw [← hBdryM]; exact leg.2
      have hEx := Finset.mem_image.mp hMem
      cast ((liftArm1Dom_legMapSnk Dom' hEx.choose).trans (congrArg (liftArm1Dom Dom' true) hEx.choose_spec.2)) (x' ⟨hEx.choose, hEx.choose_spec.1⟩)
    have hAt := congrFun hEq x; rw [hRel T'₀ x, hRel T'₁ x] at hAt
    have hx' : (fun leg : ↥(boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) =>
        cast (liftArm1Dom_legMapSnk Dom' leg.1).symm (x ⟨legMapSnk leg.1, by rw [hBdryM]; exact Finset.mem_image_of_mem _ leg.2⟩)) = x' :=
      funext fun ⟨l', hl'⟩ => by
        have hMem : legMapSnk l' ∈ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image legMapSnk :=
          Finset.mem_image_of_mem legMapSnk hl'
        have hEx := Finset.mem_image.mp hMem
        have hAux : ∀ (a b : MultiArmLeg 3 theta322ArmLen) (hab : a = b) (ha : a ∈ boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))
            (hb : b ∈ boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) (hC : Dom' a = Dom' b),
            cast hC (x' ⟨a, ha⟩) = x' ⟨b, hb⟩ := by rintro _ _ rfl _ _ _; rfl
        dsimp only [x]; rw [cast_cast]; exact hAux _ l' (legMapSnk_injective hEx.choose_spec.2) _ hl' _
    rwa [hx'] at hAt
  · intro hEq; funext x; rw [hRel T'₀ x, hRel T'₁ x, hEq]

private lemma singular332_obs_bwd {K : Type} [Field K]
    (P : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hPsep : IsSeparateHubThetaPrem 3 theta332ArmLen P)
    {Dom' : MultiArmLeg 3 theta322ArmLen → Type} [∀ l, Fintype (Dom' l)] [∀ l, DecidableEq (Dom' l)]
    (T'₀ T'₁ : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e))
    (hPrem' : ∀ B ∈ (P.erase ({.site 1 ⟨0, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen))).image mapObsArm1Zero,
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ B (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B) =
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ B (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) B))
    (hGap' : evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ ∅) :
    let : ∀ l, Fintype (liftArm1Dom Dom' true l) := liftArm1DomFintype true
    (∀ A ∈ P, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₀) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
              evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₁) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
    evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₀) ∅ ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₁) ∅ := by
  let s0 : Finset (MultiArmSite 3 theta332ArmLen) := {.site 1 ⟨0, by decide⟩}
  let P' : Finset (Finset (MultiArmSite 3 theta322ArmLen)) := (P.erase s0).image mapObsArm1Zero
  let : ∀ l, Fintype (liftArm1Dom Dom' true l) := liftArm1DomFintype true
  have hPairedLift : ∀ (T' : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e))
      (A : Finset (MultiArmSite 3 theta332ArmLen))
      (hP : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) x,
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x =
      evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T' (A.image site332To322)
        (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))
        (fun leg => cast (by rcases leg with ⟨⟨a', j'⟩, _⟩; fin_cases a' <;> fin_cases j' <;> rfl)
          (x ⟨leg322To332 leg.1, by rw [boundaryLegs_fuseArm1 A hP]; exact Finset.mem_image_of_mem _ leg.2⟩)) := fun T' A hP x => by
    let x' : LegAssign (fun l => liftArm1Dom Dom' true (leg322To332 l)) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) :=
      fun leg => x ⟨leg322To332 leg.1, by rw [boundaryLegs_fuseArm1 A hP]; exact Finset.mem_image_of_mem _ leg.2⟩
    have hF := evalSubTNK_fuseArm1 (liftArm1 true T') A hP x'
    have hF' : evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 (liftArm1 true T')) (A.image site332To322)
        (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) x' =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x := by
      rw [hF]; congr 1; funext ⟨lv, hlv⟩
      have hMem : lv ∈ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image leg322To332 := by
        rw [← boundaryLegs_fuseArm1 A hP]; exact hlv
      have hSpec := (Finset.mem_image.mp hMem).choose_spec
      have hAux : ∀ (l₁ l₂ : MultiArmLeg 3 theta332ArmLen) (hl : l₁ = l₂) (h1 : l₁ ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)
          (h2 : l₂ ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A),
          cast (congrArg (liftArm1Dom Dom' true) hl) (x ⟨l₁, h1⟩) = x ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
      exact hAux _ lv hSpec.2 _ hlv
    rw [← hF', fuseArm1_liftArm1 true T', evalSubTNK_reindexTensorDom]
    exact congrArg _ (funext fun ⟨⟨a', j'⟩, hl⟩ => by fin_cases a' <;> fin_cases j' <;> rfl)
  have hLiftSrc1 : ∀ (A : Finset (MultiArmSite 3 theta332ArmLen))
      (hSrc : MultiArmSite.src ∈ A) (h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A) (hNo11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∉ A),
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₀) (A.erase (.site 1 ⟨0, by decide⟩))
        (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) (A.erase (.site 1 ⟨0, by decide⟩))) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₁) (A.erase (.site 1 ⟨0, by decide⟩))
        (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) (A.erase (.site 1 ⟨0, by decide⟩))) →
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₀) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T'₁) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) := by
    intro A hSrc h10 hNo11 hEq0
    let A₀ := A.erase (.site 1 ⟨0, by decide⟩)
    have hB1 : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A =
        insert ⟨1, ⟨1, by decide⟩⟩ ((boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A₀).erase ⟨1, ⟨0, by decide⟩⟩) := by
      ext l; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      by_cases hl11 : l = ⟨1, ⟨1, by decide⟩⟩
      · subst hl11; simp only [true_or, iff_true]; exact ⟨⟨.site 1 ⟨0, by decide⟩, h10, by decide⟩, ⟨.site 1 ⟨1, by decide⟩, hNo11, by decide⟩⟩
      · by_cases hl10 : l = ⟨1, ⟨0, by decide⟩⟩
        · subst hl10; simp only [hl11, false_or, ne_eq, not_true_eq_false, false_and, iff_false, not_and]
          rintro _ ⟨e₂, he₂, hle₂⟩
          cases e₂ with | src => exact he₂ hSrc | snk => exact absurd hle₂ (by decide) | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact he₂ h10 | exact absurd hle₂ (by decide)
        · simp only [hl11, false_or, hl10, ne_eq, not_false_eq_true, true_and]
          have hNot10 : l ∉ multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨0, by decide⟩) := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h2; exact hl10 rfl; exact hl11 (Finset.mem_singleton.mp h2)
          constructor
          · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
            exact ⟨⟨e₁, Finset.mem_erase.mpr ⟨fun h => hNot10 (h ▸ hl₁), he₁⟩, hl₁⟩, ⟨e₂, fun h => he₂ (Finset.mem_erase.mp h).2, hl₂⟩⟩
          · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
            exact ⟨⟨e₁, (Finset.mem_erase.mp he₁).2, hl₁⟩, ⟨e₂, fun h => he₂ (Finset.mem_erase.mpr ⟨fun hc => hNot10 (hc ▸ hl₂), h⟩), hl₂⟩⟩
    have hOne : ∀ (T' : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta322ArmLen e)) x,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') A₀ (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A₀)
          (fun leg => if h : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [h]; rfl) (x ⟨⟨1, ⟨1, by decide⟩⟩, by rw [hB1]; exact Finset.mem_insert_self _ _⟩)
            else x ⟨leg.1, by rw [hB1]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, leg.2⟩)⟩) := by
      intro T' x
      let O_A := boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A
      let O_A₀ := boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A₀
      let IntA := A.biUnion (multiArmThetaInc 3 theta332ArmLen) \ O_A
      let IntA₀ := A₀.biUnion (multiArmThetaInc 3 theta332ArmLen) \ O_A₀
      have hL10Int : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntA := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.src, hSrc, by decide⟩, ?_⟩
        rw [show O_A = _ from hB1]; simp
      have hL10O0 : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O_A₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.src, Finset.mem_erase.mpr ⟨by decide, hSrc⟩, by decide⟩, ⟨.site 1 ⟨0, by decide⟩, Finset.notMem_erase _ _, by decide⟩⟩
      have hIntEq : IntA = insert ⟨1, ⟨0, by decide⟩⟩ IntA₀ := by
        ext l; simp only [IntA, IntA₀, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_biUnion]
        by_cases hl10 : l = ⟨1, ⟨0, by decide⟩⟩
        · subst hl10
          exact iff_of_true ⟨Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hL10Int).1, (Finset.mem_sdiff.mp hL10Int).2⟩ (Or.inl rfl)
        · simp only [hl10, false_or]
          by_cases hl11 : l = ⟨1, ⟨1, by decide⟩⟩
          · subst hl11; have hMemO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O_A := by rw [show O_A = _ from hB1]; exact Finset.mem_insert_self _ _
            simp only [hMemO, not_true_eq_false, and_false, false_iff, not_and]
            rintro ⟨e, he0, hle⟩; exfalso
            cases e with | src => exact absurd hle (by decide) | snk => exact absurd hle (by decide) | site a' k' =>
              fin_cases a' <;> fin_cases k' <;> first | exact Finset.notMem_erase _ _ he0 | exact hNo11 (Finset.mem_erase.mp he0).2 | exact absurd hle (by decide)
          · have hOIff : l ∈ O_A ↔ l ∈ O_A₀ := by
              dsimp only [O_A, O_A₀]; rw [hB1]
              simp only [Finset.mem_insert, Finset.mem_erase, hl11, false_or, and_iff_right hl10]
            have hBiIff : (∃ e ∈ A, l ∈ multiArmThetaInc 3 theta332ArmLen e) ↔ (∃ e ∈ A₀, l ∈ multiArmThetaInc 3 theta332ArmLen e) := by
              refine ⟨fun ⟨e, he, hle⟩ => ⟨e, Finset.mem_erase.mpr ⟨fun h => by subst h; rcases Finset.mem_insert.mp hle with rfl | h2; exact hl10 rfl; exact hl11 (Finset.mem_singleton.mp h2), he⟩, hle⟩,
                      fun ⟨e, he, hle⟩ => ⟨e, (Finset.mem_erase.mp he).2, hle⟩⟩
            rw [hOIff, hBiIff]
      let eW : (Dom' ⟨1, 0⟩ × LegAssign (liftArm1Dom Dom' true) IntA₀) ≃ LegAssign (liftArm1Dom Dom' true) IntA :=
        { toFun := fun ⟨v, w0⟩ leg =>
            if hl : leg.1 = ⟨1, ⟨0, by decide⟩⟩ then cast (by rw [hl]; rfl) v
            else w0 ⟨leg.1, (Finset.mem_insert.mp (by rw [← hIntEq]; exact leg.2)).resolve_left hl⟩
          invFun := fun wA => (wA ⟨⟨1, ⟨0, by decide⟩⟩, hL10Int⟩, fun leg => wA ⟨leg.1, by rw [hIntEq]; exact Finset.mem_insert_of_mem leg.2⟩)
          left_inv := fun ⟨_, _⟩ => Prod.ext (by dsimp only; simp; rfl) (funext fun leg => by
            have hne : leg.1 ≠ ⟨1, ⟨0, by decide⟩⟩ := fun h => (Finset.mem_sdiff.mp leg.2).2 (h ▸ hL10O0)
            dsimp only; simp only [hne, ↓reduceDIte])
          right_inv := fun wA => funext fun ⟨lv, _⟩ => by
            dsimp only
            by_cases hl : lv = ⟨1, ⟨0, by decide⟩⟩
            · subst hl; simp; rfl
            · simp only [hl, ↓reduceDIte] }
      let eS : (Unit ⊕ ↥A₀) ≃ ↥A :=
        { toFun := fun s => match s with | Sum.inl () => ⟨.site 1 ⟨0, by decide⟩, h10⟩ | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
          invFun := fun e => if h : e.1 = .site 1 ⟨0, by decide⟩ then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
          left_inv := fun s => by cases s with | inl u => simp | inr e => simp [(Finset.mem_erase.mp e.2).1]
          right_inv := fun ⟨e, _⟩ => by by_cases h : e = .site 1 ⟨0, by decide⟩ <;> simp [h] }
      have hId1 : ∀ y : LegAssign (liftArm1Dom Dom' true) (multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨0, by decide⟩)),
          (y ⟨⟨1, ⟨1, by decide⟩⟩, by decide⟩ : Dom' ⟨1, 0⟩) = y ⟨⟨1, 0⟩, by decide⟩ →
          liftArm1 true T' (.site 1 ⟨0, by decide⟩) y = 1 := fun y hy => by
        dsimp only [liftArm1]
        split_ifs with h
        · rfl
        · exact absurd hy h
      have hId0 : ∀ y : LegAssign (liftArm1Dom Dom' true) (multiArmThetaInc 3 theta332ArmLen (.site 1 ⟨0, by decide⟩)),
          (y ⟨⟨1, ⟨1, by decide⟩⟩, by decide⟩ : Dom' ⟨1, 0⟩) ≠ y ⟨⟨1, 0⟩, by decide⟩ →
          liftArm1 true T' (.site 1 ⟨0, by decide⟩) y = 0 := fun y hy => by
        dsimp only [liftArm1]
        split_ifs with h
        · exact absurd h hy
        · rfl
      unfold evalSubTNK; change (∑ wA : LegAssign (liftArm1Dom Dom' true) IntA, _) = _
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun w0 _ => ?_
      let vTarget : Dom' ⟨1, 0⟩ := x ⟨⟨1, ⟨1, by decide⟩⟩, by rw [hB1]; exact Finset.mem_insert_self _ _⟩
      rw [Finset.sum_eq_single vTarget]
      · rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique]
        dsimp only [eS, Equiv.coe_fn_mk]
        rw [hId1 _ (by
          have hNotO : (⟨1, 0⟩ : MultiArmLeg 3 theta332ArmLen) ∉ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := (Finset.mem_sdiff.mp hL10Int).2
          have hInO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := by rw [hB1]; exact Finset.mem_insert_self _ _
          simp only [hNotO, hInO, ↓reduceDIte, eW, Equiv.coe_fn_mk]; rfl), one_mul]
        refine Finset.prod_congr rfl fun ⟨ev, hev⟩ _ => ?_
        congr 1; funext ⟨lv, hlv⟩
        have hne11 : lv ≠ ⟨1, ⟨1, by decide⟩⟩ := fun h => by
          have hM : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen ev := h ▸ hlv
          cases ev with
          | src => exact absurd hM (by decide)
          | snk => exact absurd hM (by decide)
          | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact Finset.notMem_erase _ _ hev | exact hNo11 (Finset.mem_erase.mp hev).2 | exact absurd hM (by decide)
        by_cases hl10 : lv = ⟨1, ⟨0, by decide⟩⟩
        · subst hl10
          have hNotOA : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∉ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := (Finset.mem_sdiff.mp hL10Int).2
          have hInOA0 : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A₀ := hL10O0
          simp only [hNotOA, hInOA0, ↓reduceDIte, eW, Equiv.coe_fn_mk]; rfl
        · have hOIff : lv ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A ↔ lv ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A₀ := by
            rw [hB1]; simp only [Finset.mem_insert, Finset.mem_erase, hne11, false_or, and_iff_right hl10]
          by_cases hO : lv ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A₀
          · simp only [hO, hOIff.mpr hO, hl10, ↓reduceDIte]
          · simp only [hO, mt hOIff.mp hO, hl10, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      · intro v _ hvNe
        rw [← Equiv.prod_comp eS, Fintype.prod_sum_type, Fintype.prod_unique]
        dsimp only [eS, Equiv.coe_fn_mk]
        rw [hId0 _ (by
          have hNotO : (⟨1, 0⟩ : MultiArmLeg 3 theta332ArmLen) ∉ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := (Finset.mem_sdiff.mp hL10Int).2
          have hInO : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A := by rw [hB1]; exact Finset.mem_insert_self _ _
          simp only [hNotO, hInO, ↓reduceDIte, eW, Equiv.coe_fn_mk]
          exact hvNe.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    funext x; rw [hOne T'₀ x, hOne T'₁ x, hEq0]
  have hFullLift : ∀ T', evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') ∅ emptyLegAssign =
      evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T' ∅ emptyLegAssign := fun T' => by
    have hUniv : (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).image site332To322 = Finset.univ := by decide
    have hB322 : boundaryLegs (multiArmThetaInc 3 theta322ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
    have hB332 : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
    have hE := hPairedLift T' Finset.univ (by simp) (cast (by rw [hB332]) emptyLegAssign)
    have hC : ∀ {E L : Type} [DecidableEq L] (inc : E → Finset L) (D : L → Type) [∀ l, Fintype (D l)]
        (Tf : ∀ e, HNTensorK K D (inc e)) (S₁ S₂ : Finset E) (hS : S₁ = S₂) (O : Finset L) (hO : O = ∅) (x : LegAssign D O),
        evalSubTNK inc Tf S₁ O x = evalSubTNK inc Tf S₂ ∅ emptyLegAssign := by
      rintro _ _ _ _ _ _ _ _ _ rfl _ rfl x; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
    unfold evalFullTNK
    rw [← hC _ _ _ Finset.univ Finset.univ rfl _ hB332 _, hE,
        hC _ _ _ _ Finset.univ hUniv (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (Finset.univ.image site332To322))
          (by rw [hUniv]; exact hB322) _]
  refine ⟨fun A hA => ?_, fun hEq => hGap' <| funext fun x => by
    rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _), ← hFullLift T'₀, ← hFullLift T'₁]
    exact congrFun hEq emptyLegAssign⟩
  by_cases hAs0 : A = s0
  · subst hAs0; funext x; unfold evalSubTNK
    refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => ?_
    rcases e with ⟨ev, hev⟩; have heq := Finset.mem_singleton.mp hev; subst heq; rfl
  · have hMem : mapObsArm1Zero A ∈ P' := Finset.mem_image.mpr ⟨A, Finset.mem_erase.mpr ⟨hAs0, hA⟩, rfl⟩
    have hEq' := hPrem' (mapObsArm1Zero A) hMem
    by_cases hSrc : MultiArmSite.src ∈ A
    · have hNoSnk : MultiArmSite.snk ∉ A := fun h => (hPsep A hA).2 ⟨hSrc, h⟩
      have hMap : mapObsArm1Zero A = (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 := by
        simp only [mapObsArm1Zero, hSrc, ↓reduceIte]
      rw [hMap] at hEq'
      by_cases h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A
      · by_cases h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A
        · have hImgEq : (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 = A.image site332To322 := by
            ext e'; simp only [Finset.mem_image, Finset.mem_erase]; constructor
            · rintro ⟨e, ⟨_, heA⟩, rfl⟩; exact ⟨e, heA, rfl⟩
            · rintro ⟨e, heA, rfl⟩; by_cases h0 : e = .site 1 ⟨0, by decide⟩
              · subst h0; exact ⟨.site 1 ⟨1, by decide⟩, ⟨by decide, h11⟩, rfl⟩
              · exact ⟨e, ⟨h0, heA⟩, rfl⟩
          rw [hImgEq] at hEq'; funext x
          have hP : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A := by simp [h10, h11]
          rw [hPairedLift T'₀ A hP x, hPairedLift T'₁ A hP x]; exact congrFun hEq' _
        · apply hLiftSrc1 A hSrc h10 h11
          funext y
          have hP0 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A.erase (.site 1 ⟨0, by decide⟩) ↔
              MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A.erase (.site 1 ⟨0, by decide⟩) :=
            ⟨fun h => absurd h (Finset.notMem_erase _ _), fun h => absurd (Finset.mem_erase.mp h).2 h11⟩
          rw [hPairedLift T'₀ _ hP0 y, hPairedLift T'₁ _ hP0 y]
          exact congrFun hEq' _
      · have hNo11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∉ A := fun h => h10 (singular332_obs_srcPrefix A (hPsep A hA).1 hSrc hNoSnk h)
        rw [Finset.erase_eq_of_notMem h10] at hEq'; funext x
        have hP : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A := by simp [h10, hNo11]
        rw [hPairedLift T'₀ A hP x, hPairedLift T'₁ A hP x]; exact congrFun hEq' _
    · have hMap : mapObsArm1Zero A = A.image site332To322 := by
        simp only [mapObsArm1Zero, hSrc, ↓reduceIte]
      rw [hMap] at hEq'
      by_cases h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A
      · by_cases h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A
        · funext x
          have hP : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A := by simp [h10, h11]
          rw [hPairedLift T'₀ A hP x, hPairedLift T'₁ A hP x]; exact congrFun hEq' _
        · exact (singular332_obs_bwd_snk1 T'₀ T'₁ A hSrc h10 h11).mpr hEq'
      · have hNo10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∉ A := fun h10 => by
          by_cases hSnk : MultiArmSite.snk ∈ A
          · exact h11 (singular332_obs_snkSuffix A (hPsep A hA).1 hSnk hSrc h10)
          · rcases theta332_conn_noHub_arm1 (hPsep A hA).1 hSrc hSnk (Or.inl h10) with hEq | hEq | hEq
            · exact hAs0 hEq
            · exact h11 (hEq ▸ Finset.mem_singleton_self _)
            · exact h11 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        funext x
        have hP : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A := by simp [hNo10, h11]
        rw [hPairedLift T'₀ A hP x, hPairedLift T'₁ A hP x]; exact congrFun hEq' _

/-- **Field-Independent Observed-Singleton Reduction (`singular332_observedSingleton_reduces_theta322`, `18c-singular-arms.md`):**
Over **EVERY** field `K`, any separate-hub `Θ(3,3,2)` suite with an observed interior singleton
`{.site a k} ∈ Prem` on a long arm `a ∈ {0, 1}` reduces **exactly** (both entailment and width-`d`
twin existence for every `d`) to a separate-hub `Θ(3,2,2)` suite! -/
theorem singular332_observedSingleton_reduces_theta322 (K : Type) [Field K]
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hSep : IsSeparateHubThetaPrem 3 theta332ArmLen Prem)
    (a : Fin 3) (ha : a = 0 ∨ a = 1) (k : Fin (theta332ArmLen a))
    (hObs : ({MultiArmSite.site a k} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ Prem) :
    ∃ Prem' : Finset (Finset (MultiArmSite 3 theta322ArmLen)),
      IsSeparateHubThetaPrem 3 theta322ArmLen Prem' ∧
      (HyperTNEntailsK K (multiArmThetaInc 3 theta332ArmLen) (exactPremSet (multiArmThetaInc 3 theta332ArmLen) Prem) ↔
       HyperTNEntailsK K (multiArmThetaInc 3 theta322ArmLen) (exactPremSet (multiArmThetaInc 3 theta322ArmLen) Prem')) ∧
      (∀ d : ℕ, TwinLE K (multiArmThetaInc 3 theta332ArmLen) Prem d ↔
                TwinLE K (multiArmThetaInc 3 theta322ArmLen) Prem' d) := by
  -- Core reduction for `a = 1, k = 0`; other 3 cases follow from `theta332SwapSite` and `theta332RevSite`!
  have hArm1Site0 : ∀ (P : Finset (Finset (MultiArmSite 3 theta332ArmLen))),
      IsSeparateHubThetaPrem 3 theta332ArmLen P →
      ({MultiArmSite.site 1 ⟨0, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ P →
      ∃ P' : Finset (Finset (MultiArmSite 3 theta322ArmLen)),
        IsSeparateHubThetaPrem 3 theta322ArmLen P' ∧
        (HyperTNEntailsK K (multiArmThetaInc 3 theta332ArmLen) (exactPremSet (multiArmThetaInc 3 theta332ArmLen) P) ↔
         HyperTNEntailsK K (multiArmThetaInc 3 theta322ArmLen) (exactPremSet (multiArmThetaInc 3 theta322ArmLen) P')) ∧
        (∀ d : ℕ, TwinLE K (multiArmThetaInc 3 theta332ArmLen) P d ↔
                  TwinLE K (multiArmThetaInc 3 theta322ArmLen) P' d) := by
    intro P hPsep hObs0
    let s0 : Finset (MultiArmSite 3 theta332ArmLen) := {.site 1 ⟨0, by decide⟩}
    let P' : Finset (Finset (MultiArmSite 3 theta322ArmLen)) := (P.erase s0).image mapObsArm1Zero
    have hP'_sep : IsSeparateHubThetaPrem 3 theta322ArmLen P' := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAe, rfl⟩
      have hA := (Finset.mem_erase.mp hAe).2
      have hConnA := (hPsep A hA).1; have hNoBoth := (hPsep A hA).2
      dsimp only [mapObsArm1Zero]
      by_cases hSrc : MultiArmSite.src ∈ A
      · simp only [hSrc, ↓reduceIte]
        have hNoSnk : MultiArmSite.snk ∉ A := fun h => hNoBoth ⟨hSrc, h⟩
        refine ⟨?_, fun ⟨_, hSnk⟩ => by
          rcases Finset.mem_image.mp hSnk with ⟨e, he, hEq⟩
          have heA := (Finset.mem_erase.mp he).2
          cases e with | src => cases hEq | snk => exact hNoSnk heA | site a' k' => fin_cases a' <;> cases hEq⟩
        -- `(A.erase (.site 1 0)).image site332To322` is connected because `.src` is adjacent to `.site 1 0` on `Θ(3,2,2)`!
        refine ⟨⟨.src, Finset.mem_image.mpr ⟨.src, Finset.mem_erase.mpr ⟨by decide, hSrc⟩, rfl⟩⟩, fun a' ha' b' hb' => ?_⟩
        -- Every `e' ∈ (A.erase (.site 1 0)).image site332To322` is reachable from `.src`!
        have hToSrc : ∀ e' ∈ (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322,
            Relation.ReflTransGen (fun u v => u ∈ (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 ∧
              v ∈ (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 ∧ FactorAdj (multiArmThetaInc 3 theta322ArmLen) u v)
              .src e' := by
          intro e' he'
          rcases Finset.mem_image.mp he' with ⟨e, heEr, rfl⟩
          have heA := (Finset.mem_erase.mp heEr).2
          cases e with
          | src => exact Relation.ReflTransGen.refl
          | snk => exact absurd heA hNoSnk
          | site a₁ k₁ =>
            fin_cases a₁
            · fin_cases k₁
              · exact Relation.ReflTransGen.single ⟨Finset.mem_image.mpr ⟨.src, Finset.mem_erase.mpr ⟨by decide, hSrc⟩, rfl⟩, he', ⟨⟨0, 0⟩, by decide⟩⟩
              · -- `.site 0 1 ∈ A` forces `.site 0 0 ∈ A` by connectedness (since `.snk ∉ A`)!
                have h00 : MultiArmSite.site 0 ⟨0, by decide⟩ ∈ A := by
                  have hStep : ∀ {u v : MultiArmSite 3 theta332ArmLen},
                      Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) x y) u v →
                      u = .site 0 ⟨1, by decide⟩ → v ≠ .site 0 ⟨1, by decide⟩ → MultiArmSite.site 0 ⟨0, by decide⟩ ∈ A := by
                    intro u v hp; induction hp with
                    | refl => intro h1 h2; exact absurd h1 h2
                    | @tail x y _ hxy ih =>
                      intro hu hy; by_cases hx : x = .site 0 ⟨1, by decide⟩
                      · subst hx; rcases hxy with ⟨_, hyA, ⟨l, hl⟩⟩
                        cases y with | src => exact absurd hl (by revert l; decide) | snk => exact absurd hyA hNoSnk | site a' k' => fin_cases a' <;> fin_cases k' <;> first | exact hyA | exact absurd rfl hy | exact absurd hl (by revert l; decide)
                      · exact ih hu hx
                  exact hStep (hConnA.2 _ heA .src hSrc) rfl (by decide)
                have h00M : MultiArmSite.site 0 ⟨0, by decide⟩ ∈ (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 :=
                  Finset.mem_image.mpr ⟨.site 0 ⟨0, by decide⟩, Finset.mem_erase.mpr ⟨by decide, h00⟩, rfl⟩
                exact Relation.ReflTransGen.tail
                  (Relation.ReflTransGen.single ⟨Finset.mem_image.mpr ⟨.src, Finset.mem_erase.mpr ⟨by decide, hSrc⟩, rfl⟩, h00M, ⟨⟨0, 0⟩, by decide⟩⟩)
                  ⟨h00M, he', ⟨⟨0, 1⟩, by decide⟩⟩
            · fin_cases k₁
              · exact absurd rfl (Finset.mem_erase.mp heEr).1
              · exact Relation.ReflTransGen.single ⟨Finset.mem_image.mpr ⟨.src, Finset.mem_erase.mpr ⟨by decide, hSrc⟩, rfl⟩, he', ⟨⟨1, 0⟩, by decide⟩⟩
            · fin_cases k₁
              exact Relation.ReflTransGen.single ⟨Finset.mem_image.mpr ⟨.src, Finset.mem_erase.mpr ⟨by decide, hSrc⟩, rfl⟩, he', ⟨⟨2, 0⟩, by decide⟩⟩
        have hSymm : ∀ {x y : MultiArmSite 3 theta322ArmLen},
            Relation.ReflTransGen (fun u v => u ∈ (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 ∧
              v ∈ (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 ∧ FactorAdj (multiArmThetaInc 3 theta322ArmLen) u v) x y →
            Relation.ReflTransGen (fun u v => u ∈ (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 ∧
              v ∈ (A.erase (.site 1 ⟨0, by decide⟩)).image site332To322 ∧ FactorAdj (multiArmThetaInc 3 theta322ArmLen) u v) y x := by
          intro x y hp; induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | @tail u v _ huv ih =>
            rcases huv with ⟨hu, hv, ⟨l, hl⟩⟩
            exact Relation.ReflTransGen.head ⟨hv, hu, ⟨l, by rwa [Finset.inter_comm]⟩⟩ ih
        exact Relation.ReflTransGen.trans (hSymm (hToSrc a' ha')) (hToSrc b' hb')
      · simp only [hSrc, ↓reduceIte]
        refine ⟨isFactorConn_image_site332To322 hConnA, fun ⟨hSrc', _⟩ => ?_⟩
        rcases Finset.mem_image.mp hSrc' with ⟨e, he, hEq⟩
        cases e with | src => exact hSrc he | snk => cases hEq | site a' k' => fin_cases a' <;> cases hEq
    refine ⟨P', hP'_sep, ?_, ?_⟩
    · rw [hyperTNEntailsK_exactPremSet_iff, hyperTNEntailsK_exactPremSet_iff]
      constructor
      · intro hEnt Dom' _ _ T'₀ T'₁ hPrem'; by_contra hGap'
        let : ∀ l, Fintype (liftArm1Dom Dom' true l) := liftArm1DomFintype true
        let : ∀ l, DecidableEq (liftArm1Dom Dom' true l) := liftArm1DomDecEq true
        have hB := singular332_obs_bwd P hPsep T'₀ T'₁ hPrem' hGap'
        exact hB.2 (hEnt (liftArm1Dom Dom' true) (liftArm1 true T'₀) (liftArm1 true T'₁) hB.1)
      · intro hEnt' Dom _ _ T₀ T₁ hPrem; by_contra hGap
        rcases singular332_obs_fwd P hPsep hObs0 T₀ T₁ hPrem hGap with ⟨Dom', _, _, _, T'₀, T'₁, hP', hG'⟩
        exact hG' (hEnt' Dom' T'₀ T'₁ hP')
    · intro d; constructor
      · rintro ⟨Dom, hF, hD, hDim, T₀, T₁, hPrem, hGap⟩
        rcases singular332_obs_fwd P hPsep hObs0 T₀ T₁ hPrem hGap with ⟨Dom', hF', hD', hCard', T'₀, T'₁, hP', hG'⟩
        exact ⟨Dom', hF', hD', fun l => le_trans (hCard' l) (hDim (leg322To332 l)), T'₀, T'₁, hP', hG'⟩
      · rintro ⟨Dom', hF, hD, hDim, T'₀, T'₁, hPrem', hGap'⟩
        let : ∀ l, Fintype (liftArm1Dom Dom' true l) := liftArm1DomFintype true
        let : ∀ l, DecidableEq (liftArm1Dom Dom' true l) := liftArm1DomDecEq true
        have hBw := singular332_obs_bwd P hPsep T'₀ T'₁ hPrem' hGap'
        refine ⟨liftArm1Dom Dom' true, inferInstance, inferInstance, ?_, liftArm1 true T'₀, liftArm1 true T'₁, hBw.1, hBw.2⟩
        intro ⟨a', j'⟩; fin_cases a' <;> fin_cases j' <;> dsimp only [liftArm1Dom]
        · exact hDim ⟨0, 0⟩
        · exact hDim ⟨0, 1⟩
        · exact hDim ⟨0, 2⟩
        · exact hDim ⟨1, 0⟩
        · exact hDim ⟨1, 0⟩
        · exact hDim ⟨1, 1⟩
        · exact hDim ⟨2, 0⟩
        · exact hDim ⟨2, 1⟩
  -- Reduce `(a, k) ∈ {0, 1} × {0, 1}` to `(1, 0)` via `theta332SwapSite` and `theta332RevSite`!
  have hArm1Any : ∀ (P : Finset (Finset (MultiArmSite 3 theta332ArmLen))),
      IsSeparateHubThetaPrem 3 theta332ArmLen P → ∀ k : Fin 2,
      ({MultiArmSite.site 1 k} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ P →
      ∃ P' : Finset (Finset (MultiArmSite 3 theta322ArmLen)),
        IsSeparateHubThetaPrem 3 theta322ArmLen P' ∧
        (HyperTNEntailsK K (multiArmThetaInc 3 theta332ArmLen) (exactPremSet (multiArmThetaInc 3 theta332ArmLen) P) ↔
         HyperTNEntailsK K (multiArmThetaInc 3 theta322ArmLen) (exactPremSet (multiArmThetaInc 3 theta322ArmLen) P')) ∧
        (∀ d : ℕ, TwinLE K (multiArmThetaInc 3 theta332ArmLen) P d ↔ TwinLE K (multiArmThetaInc 3 theta322ArmLen) P' d) := by
    intro P hPsep k hk
    fin_cases k
    · exact hArm1Site0 P hPsep hk
    · have hIso := hyperTN_iso_transfer (K := K) theta332RevSite theta332RevLeg theta332Rev_inc P
      let Prev := P.image (fun A => A.map theta332RevSite.toEmbedding)
      have hPrevSep : IsSeparateHubThetaPrem 3 theta332ArmLen Prev := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
        refine ⟨(hIso.2.1 A).mpr (hPsep A hA).1, fun ⟨hSrc, hSnk⟩ => (hPsep A hA).2 ⟨?_, ?_⟩⟩
        · rcases Finset.mem_map.mp hSnk with ⟨e, he, hEq⟩; cases e with | src => exact he | snk => cases hEq | site _ _ => cases hEq
        · rcases Finset.mem_map.mp hSrc with ⟨e, he, hEq⟩; cases e with | src => cases hEq | snk => exact he | site _ _ => cases hEq
      have hObsRev : ({MultiArmSite.site 1 ⟨0, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ Prev :=
        Finset.mem_image.mpr ⟨({MultiArmSite.site 1 ⟨1, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)), hk, by decide⟩
      rcases hArm1Site0 Prev hPrevSep hObsRev with ⟨P', hS', hE', hT'⟩
      exact ⟨P', hS', hIso.2.2.1.symm.trans hE', fun d => (hIso.2.2.2 d).symm.trans (hT' d)⟩
  rcases ha with rfl | rfl
  · have hIso := hyperTN_iso_transfer (K := K) theta332SwapSite theta332SwapLeg theta332Swap_inc Prem
    let P1 := Prem.image (fun A => A.map theta332SwapSite.toEmbedding)
    have hP1sep : IsSeparateHubThetaPrem 3 theta332ArmLen P1 := fun B hB => by
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      refine ⟨(hIso.2.1 A).mpr (hSep A hA).1, fun ⟨hSrc, hSnk⟩ => (hSep A hA).2 ⟨?_, ?_⟩⟩
      · rcases Finset.mem_map.mp hSrc with ⟨e, he, hEq⟩; cases e with | src => exact he | snk => cases hEq | site a' _ => fin_cases a' <;> cases hEq
      · rcases Finset.mem_map.mp hSnk with ⟨e, he, hEq⟩; cases e with | src => cases hEq | snk => exact he | site a' _ => fin_cases a' <;> cases hEq
    have hObs1 : ({MultiArmSite.site 1 k} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ P1 :=
      Finset.mem_image.mpr ⟨{.site 0 k}, hObs, by fin_cases k <;> decide⟩
    rcases hArm1Any P1 hP1sep k hObs1 with ⟨P', hS', hE', hT'⟩
    exact ⟨P', hS', hIso.2.2.1.symm.trans hE', fun d => (hIso.2.2.2 d).symm.trans (hT' d)⟩
  · exact hArm1Any Prem hSep k hObs

/-- **HEADLINE THEOREM 2A (`singular332_observedSingleton_cutoff_two`, `18c-singular-arms.md`):**
Given `Theta322SeparateCutoffTwo K`, every separate-hub `Θ(3,3,2)` suite with an observed interior
singleton on either long arm has sharp uniform cutoff `2`! -/
theorem singular332_observedSingleton_cutoff_two (K : Type) [Field K]
    (h322 : Theta322SeparateCutoffTwo K)
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hSep : IsSeparateHubThetaPrem 3 theta332ArmLen Prem)
    (a : Fin 3) (ha : a = 0 ∨ a = 1) (k : Fin (theta332ArmLen a))
    (hObs : ({MultiArmSite.site a k} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ Prem) :
    ¬ HyperTNEntailsK K (multiArmThetaInc 3 theta332ArmLen)
        (exactPremSet (multiArmThetaInc 3 theta332ArmLen) Prem) ↔
      TwinLE K (multiArmThetaInc 3 theta332ArmLen) Prem 2 := by
  rcases singular332_observedSingleton_reduces_theta322 K Prem hSep a ha k hObs with ⟨Prem', hSep', hEnt, hTwin⟩
  rw [hEnt, hTwin 2]
  exact h322 Prem' hSep'

/-- **Unconditional Sharpness of Cutoff `2` on BOTH Paired-Cut & Observed-Singleton `Θ(3,3,2)`
(`singular332_pairedCut_sharp_two`, `singular332_observedSingleton_sharp_two`):**
Subdividing arm `1` of `theta322SixPrem` produces explicit separate-hub `Θ(3,3,2)` suites
satisfying the paired-cut condition (with neither arm-1 singleton observed!) and the
observed-singleton condition respectively, each admitting NO width-1 separating twin over ANY field
`K` yet admitting a rational width-2 separating twin (`TwinLE ℚ ... 2`)! -/
def subdiv322Scope (B : Finset (MultiArmSite 3 theta322ArmLen)) : Finset (MultiArmSite 3 theta332ArmLen) :=
  Finset.univ.filter (fun e => site332To322 e ∈ B)

def theta332SharpPairedPrem : Finset (Finset (MultiArmSite 3 theta332ArmLen)) :=
  (theta322SixPrem.image (fun A => A.map theta322SiteIso.toEmbedding)).image subdiv322Scope

def theta332SharpObsSingPrem : Finset (Finset (MultiArmSite 3 theta332ArmLen)) :=
  insert {.site 1 ⟨0, by decide⟩} theta332SharpPairedPrem

theorem singular332_pairedCut_sharp_two :
    IsSeparateHubThetaPrem 3 theta332ArmLen theta332SharpPairedPrem ∧
    ({MultiArmSite.site 1 ⟨0, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) ∉ theta332SharpPairedPrem ∧
    ({MultiArmSite.site 1 ⟨1, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) ∉ theta332SharpPairedPrem ∧
    (∀ A ∈ theta332SharpPairedPrem, (MultiArmSite.src ∈ A ∨ MultiArmSite.snk ∈ A) →
      (MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A)) ∧
    (∀ (K : Type) [Field K], ¬ TwinLE K (multiArmThetaInc 3 theta332ArmLen) theta332SharpPairedPrem 1) ∧
    TwinLE ℚ (multiArmThetaInc 3 theta332ArmLen) theta332SharpPairedPrem 2 := by
  let P322 := theta322SixPrem.image (fun A => A.map theta322SiteIso.toEmbedding)
  have hSubImg : ∀ B : Finset (MultiArmSite 3 theta322ArmLen), (subdiv322Scope B).image site332To322 = B := fun B => by
    ext e'; simp only [subdiv322Scope, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e, he, hEq⟩ => hEq ▸ he, fun h => by
      cases e' with
      | src => exact ⟨.src, h, rfl⟩
      | snk => exact ⟨.snk, h, rfl⟩
      | site a' k' =>
        fin_cases a'
        · fin_cases k'
          · dsimp only at h; exact ⟨.site 0 ⟨0, by decide⟩, h, rfl⟩
          · dsimp only at h; exact ⟨.site 0 ⟨1, by decide⟩, h, rfl⟩
        · fin_cases k'; dsimp only at h; exact ⟨.site 1 ⟨0, by decide⟩, h, rfl⟩
        · fin_cases k'; dsimp only at h; exact ⟨.site 2 ⟨0, by decide⟩, h, rfl⟩⟩
  have hSubPair : ∀ B : Finset (MultiArmSite 3 theta322ArmLen),
      MultiArmSite.site 1 ⟨0, by decide⟩ ∈ subdiv322Scope B ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ subdiv322Scope B := fun B => by
    dsimp only [subdiv322Scope]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hSep : IsSeparateHubThetaPrem 3 theta332ArmLen theta332SharpPairedPrem := by
    intro A hA
    have hMem : A = {.src} ∨ A = {.snk, .site 0 ⟨1, by decide⟩, .site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩, .site 2 ⟨0, by decide⟩} ∨
        A = {.snk, .site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩, .site 2 ⟨0, by decide⟩} ∨
        A = {.snk, .site 0 ⟨0, by decide⟩, .site 0 ⟨1, by decide⟩, .site 2 ⟨0, by decide⟩} ∨
        A = {.snk, .site 0 ⟨1, by decide⟩, .site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩} ∨ A = {.snk} := by
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨C, hC, rfl⟩
      simp only [theta322SixPrem, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hNoBoth : ¬ (MultiArmSite.src ∈ A ∧ MultiArmSite.snk ∈ A) := by
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hSymmRel : ∀ (S : Finset (MultiArmSite 3 theta332ArmLen)) {x y},
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) a b) x y →
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) a b) y x := by
      intro S x y hp; induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        rcases hab with ⟨ha, hb, ⟨l, hl⟩⟩
        exact Relation.ReflTransGen.head ⟨hb, ha, ⟨l, by rwa [Finset.inter_comm]⟩⟩ ih
    refine ⟨?_, hNoBoth⟩
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨.src, by simp⟩, fun u hu v hv => by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]⟩
    · let S1 : Finset (MultiArmSite 3 theta332ArmLen) := {.snk, .site 0 ⟨1, by decide⟩, .site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩, .site 2 ⟨0, by decide⟩}
      refine ⟨⟨.snk, by decide⟩, fun u hu v hv => ?_⟩
      have hTo : ∀ e ∈ S1, Relation.ReflTransGen (fun x y => x ∈ S1 ∧ y ∈ S1 ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) x y) .snk e := fun e he => by
        cases e with | src => exact absurd he (by decide) | snk => exact Relation.ReflTransGen.refl | site a' k' =>
          fin_cases a' <;> fin_cases k'
          · exact absurd he (by decide)
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨0, 2⟩, by decide⟩⟩
          · exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single ⟨by decide, show MultiArmSite.site 1 ⟨1, by decide⟩ ∈ S1 by decide, ⟨⟨1, 2⟩, by decide⟩⟩)
              ⟨by decide, by decide, ⟨⟨1, 1⟩, by decide⟩⟩
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨1, 2⟩, by decide⟩⟩
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨2, 1⟩, by decide⟩⟩
      exact Relation.ReflTransGen.trans (hSymmRel S1 (hTo u hu)) (hTo v hv)
    · let S2 : Finset (MultiArmSite 3 theta332ArmLen) := {.snk, .site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩, .site 2 ⟨0, by decide⟩}
      refine ⟨⟨.snk, by decide⟩, fun u hu v hv => ?_⟩
      have hTo : ∀ e ∈ S2, Relation.ReflTransGen (fun x y => x ∈ S2 ∧ y ∈ S2 ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) x y) .snk e := fun e he => by
        cases e with | src => exact absurd he (by decide) | snk => exact Relation.ReflTransGen.refl | site a' k' =>
          fin_cases a' <;> fin_cases k'
          · exact absurd he (by decide)
          · exact absurd he (by decide)
          · exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single ⟨by decide, show MultiArmSite.site 1 ⟨1, by decide⟩ ∈ S2 by decide, ⟨⟨1, 2⟩, by decide⟩⟩)
              ⟨by decide, by decide, ⟨⟨1, 1⟩, by decide⟩⟩
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨1, 2⟩, by decide⟩⟩
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨2, 1⟩, by decide⟩⟩
      exact Relation.ReflTransGen.trans (hSymmRel S2 (hTo u hu)) (hTo v hv)
    · let S3 : Finset (MultiArmSite 3 theta332ArmLen) := {.snk, .site 0 ⟨0, by decide⟩, .site 0 ⟨1, by decide⟩, .site 2 ⟨0, by decide⟩}
      refine ⟨⟨.snk, by decide⟩, fun u hu v hv => ?_⟩
      have hTo : ∀ e ∈ S3, Relation.ReflTransGen (fun x y => x ∈ S3 ∧ y ∈ S3 ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) x y) .snk e := fun e he => by
        cases e with | src => exact absurd he (by decide) | snk => exact Relation.ReflTransGen.refl | site a' k' =>
          fin_cases a' <;> fin_cases k'
          · exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single ⟨by decide, show MultiArmSite.site 0 ⟨1, by decide⟩ ∈ S3 by decide, ⟨⟨0, 2⟩, by decide⟩⟩)
              ⟨by decide, by decide, ⟨⟨0, 1⟩, by decide⟩⟩
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨0, 2⟩, by decide⟩⟩
          · exact absurd he (by decide)
          · exact absurd he (by decide)
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨2, 1⟩, by decide⟩⟩
      exact Relation.ReflTransGen.trans (hSymmRel S3 (hTo u hu)) (hTo v hv)
    · let S4 : Finset (MultiArmSite 3 theta332ArmLen) := {.snk, .site 0 ⟨1, by decide⟩, .site 1 ⟨0, by decide⟩, .site 1 ⟨1, by decide⟩}
      refine ⟨⟨.snk, by decide⟩, fun u hu v hv => ?_⟩
      have hTo : ∀ e ∈ S4, Relation.ReflTransGen (fun x y => x ∈ S4 ∧ y ∈ S4 ∧ FactorAdj (multiArmThetaInc 3 theta332ArmLen) x y) .snk e := fun e he => by
        cases e with | src => exact absurd he (by decide) | snk => exact Relation.ReflTransGen.refl | site a' k' =>
          fin_cases a' <;> fin_cases k'
          · exact absurd he (by decide)
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨0, 2⟩, by decide⟩⟩
          · exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single ⟨by decide, show MultiArmSite.site 1 ⟨1, by decide⟩ ∈ S4 by decide, ⟨⟨1, 2⟩, by decide⟩⟩)
              ⟨by decide, by decide, ⟨⟨1, 1⟩, by decide⟩⟩
          · exact Relation.ReflTransGen.single ⟨by decide, by decide, ⟨⟨1, 2⟩, by decide⟩⟩
          · exact absurd he (by decide)
      exact Relation.ReflTransGen.trans (hSymmRel S4 (hTo u hu)) (hTo v hv)
    · exact ⟨⟨.snk, by simp⟩, fun u hu v hv => by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]⟩
  have hNoSing0 : ({MultiArmSite.site 1 ⟨0, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) ∉ theta332SharpPairedPrem := by decide
  have hNoSing1 : ({MultiArmSite.site 1 ⟨1, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) ∉ theta332SharpPairedPrem := by decide
  have hPair : ∀ A ∈ theta332SharpPairedPrem, (MultiArmSite.src ∈ A ∨ MultiArmSite.snk ∈ A) →
      (MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) := fun A hA _ => by
    rcases Finset.mem_image.mp hA with ⟨B, _, rfl⟩; exact hSubPair B
  refine ⟨hSep, hNoSing0, hNoSing1, hPair, ?_, ?_⟩
  · intro K _ hTw1
    -- Fusing a width-1 twin gives a width-1 twin on `P322`, contradicting `theta322_sixPrem_entails_dim1`!
    rcases hTw1 with ⟨Dom, hF, hD, hDim, T₀, T₁, hPrem, hGap⟩
    have hIso := hyperTN_iso_transfer (K := K) theta322SiteIso theta322LegIso theta322Iso_inc theta322SixPrem
    apply theta322_sixPrem_entails_dim1 K
    rw [← hIso.2.2.2 1]
    refine ⟨fun l => Dom (leg322To332 l), fun l => hF (leg322To332 l), fun l => hD (leg322To332 l),
      fun l => hDim (leg322To332 l), fuseArm1 T₀, fuseArm1 T₁, ?_, ?_⟩
    · intro B hB
      have hA : subdiv322Scope B ∈ theta332SharpPairedPrem := Finset.mem_image.mpr ⟨B, hB, rfl⟩
      rw [← hSubImg B]; funext x
      rw [evalSubTNK_fuseArm1 T₀ (subdiv322Scope B) (hSubPair B) x,
          evalSubTNK_fuseArm1 T₁ (subdiv322Scope B) (hSubPair B) x, hPrem _ hA]
    · intro hEq; apply hGap; funext x
      have hUniv : (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).image site332To322 = Finset.univ := by decide
      have hB322 : boundaryLegs (multiArmThetaInc 3 theta322ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
      have hB332 : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
      have hC : ∀ {E L : Type} [DecidableEq L] (inc : E → Finset L) (D : L → Type) [∀ l, Fintype (D l)]
          (Tf : ∀ e, HNTensorK K D (inc e)) (S₁ S₂ : Finset E) (hS : S₁ = S₂) (O : Finset L) (hO : O = ∅) (y : LegAssign D O),
          evalSubTNK inc Tf S₁ O y = evalSubTNK inc Tf S₂ ∅ emptyLegAssign := by
        rintro _ _ _ _ _ _ _ _ _ rfl _ rfl y; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
      have hFullF : ∀ T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e),
          evalFullTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 T) ∅ emptyLegAssign =
          evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T ∅ emptyLegAssign := fun T => by
        unfold evalFullTNK
        have hF := evalSubTNK_fuseArm1 (Dom := Dom) T Finset.univ (by simp)
          (cast (by rw [hUniv, hB322]) (emptyLegAssign : LegAssign (fun l => Dom (leg322To332 l)) ∅))
        rw [hC _ _ _ _ Finset.univ hUniv _ (by rw [hUniv]; exact hB322) _] at hF
        rw [hF]; exact hC _ _ _ Finset.univ Finset.univ rfl _ hB332 _
      rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _),
          ← hFullF T₀, ← hFullF T₁]
      exact congrFun hEq emptyLegAssign
  · -- Lift `theta322_sixPrem_singular_twin_two` via `liftArm1 true`!
    have hIso := hyperTN_iso_transfer (K := ℚ) theta322SiteIso theta322LegIso theta322Iso_inc theta322SixPrem
    have hTw2 : TwinLE ℚ (multiArmThetaInc 3 theta322ArmLen) P322 2 :=
      (hIso.2.2.2 2).mpr theta322_sixPrem_singular_twin_two.1
    rcases hTw2 with ⟨Dom', hF', hD', hDim', T'₀, T'₁, hPrem', hGap'⟩
    let : ∀ l, Fintype (liftArm1Dom Dom' true l) := liftArm1DomFintype true
    let : ∀ l, DecidableEq (liftArm1Dom Dom' true l) := liftArm1DomDecEq true
    have hEvalRe : ∀ (T' : ∀ e, HNTensorK ℚ Dom' (multiArmThetaInc 3 theta322ArmLen e))
        (A : Finset (MultiArmSite 3 theta332ArmLen))
        (hP : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) x,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x =
        evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T' (A.image site332To322) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))
          (fun leg => cast (by rcases leg with ⟨⟨a', j'⟩, _⟩; fin_cases a' <;> fin_cases j' <;> rfl)
            (x ⟨leg322To332 leg.1, by rw [boundaryLegs_fuseArm1 A hP]; exact Finset.mem_image_of_mem _ leg.2⟩)) := fun T' A hP x => by
      let x' : LegAssign (fun l => liftArm1Dom Dom' true (leg322To332 l)) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) :=
        fun leg => x ⟨leg322To332 leg.1, by rw [boundaryLegs_fuseArm1 A hP]; exact Finset.mem_image_of_mem _ leg.2⟩
      have hF := evalSubTNK_fuseArm1 (liftArm1 true T') A hP x'
      have hF' : evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 (liftArm1 true T')) (A.image site332To322)
          (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) x' =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x := by
        rw [hF]; congr 1; funext ⟨lv, hlv⟩
        have hMem : lv ∈ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image leg322To332 := by
          rw [← boundaryLegs_fuseArm1 A hP]; exact hlv
        have hSpec := (Finset.mem_image.mp hMem).choose_spec
        have hAux : ∀ (l₁ l₂ : MultiArmLeg 3 theta332ArmLen) (hl : l₁ = l₂) (h1 : l₁ ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)
            (h2 : l₂ ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A),
            cast (congrArg (liftArm1Dom Dom' true) hl) (x ⟨l₁, h1⟩) = x ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
        exact hAux _ lv hSpec.2 _ hlv
      rw [← hF', fuseArm1_liftArm1 true T', evalSubTNK_reindexTensorDom]
      exact congrArg _ (funext fun ⟨⟨a', j'⟩, hl⟩ => by fin_cases a' <;> fin_cases j' <;> rfl)
    refine ⟨liftArm1Dom Dom' true, inferInstance, inferInstance, ?_,
      liftArm1 true T'₀, liftArm1 true T'₁, fun A hA => ?_, fun hEq => hGap' <| funext fun x => ?_⟩
    · intro ⟨a', j'⟩; fin_cases a' <;> fin_cases j' <;> dsimp only [liftArm1Dom]
      · exact hDim' ⟨0, 0⟩
      · exact hDim' ⟨0, 1⟩
      · exact hDim' ⟨0, 2⟩
      · exact hDim' ⟨1, 0⟩
      · exact hDim' ⟨1, 0⟩
      · exact hDim' ⟨1, 1⟩
      · exact hDim' ⟨2, 0⟩
      · exact hDim' ⟨2, 1⟩
    · rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      funext y; rw [hEvalRe T'₀ _ (hSubPair B) y, hEvalRe T'₁ _ (hSubPair B) y]
      have hEqS : ∀ (S₁ S₂ : Finset (MultiArmSite 3 theta322ArmLen)) (hS : S₁ = S₂)
          (z : LegAssign Dom' (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₁)),
          evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ S₂ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₂) =
          evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ S₂ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₂) →
          evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ S₁ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₁) z =
          evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ S₁ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₁) z := by
        rintro _ _ rfl z h; exact congrFun h z
      exact hEqS _ B (hSubImg B) _ (hPrem' B hB)
    · have hUniv : (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).image site332To322 = Finset.univ := by decide
      have hB322 : boundaryLegs (multiArmThetaInc 3 theta322ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
      have hB332 : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
      have hC : ∀ {E L : Type} [DecidableEq L] (inc : E → Finset L) (D : L → Type) [∀ l, Fintype (D l)]
          (Tf : ∀ e, HNTensorK ℚ D (inc e)) (S₁ S₂ : Finset E) (hS : S₁ = S₂) (O : Finset L) (hO : O = ∅) (y : LegAssign D O),
          evalSubTNK inc Tf S₁ O y = evalSubTNK inc Tf S₂ ∅ emptyLegAssign := by
        rintro _ _ _ _ _ _ _ _ _ rfl _ rfl y; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
      have hFL : ∀ T', evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') ∅ emptyLegAssign =
          evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T' ∅ emptyLegAssign := fun T' => by
        unfold evalFullTNK
        have hE := hEvalRe T' Finset.univ (by simp) (cast (by rw [hB332]) emptyLegAssign)
        rw [hC _ _ _ Finset.univ Finset.univ rfl _ hB332 _] at hE
        rw [hE]; exact hC _ _ _ _ Finset.univ hUniv _ (by rw [hUniv]; exact hB322) _
      rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _), ← hFL T'₀, ← hFL T'₁]
      exact congrFun hEq emptyLegAssign

theorem singular332_observedSingleton_sharp_two :
    IsSeparateHubThetaPrem 3 theta332ArmLen theta332SharpObsSingPrem ∧
    ({MultiArmSite.site 1 ⟨0, by decide⟩} : Finset (MultiArmSite 3 theta332ArmLen)) ∈ theta332SharpObsSingPrem ∧
    (∀ (K : Type) [Field K], ¬ TwinLE K (multiArmThetaInc 3 theta332ArmLen) theta332SharpObsSingPrem 1) ∧
    TwinLE ℚ (multiArmThetaInc 3 theta332ArmLen) theta332SharpObsSingPrem 2 := by
  rcases singular332_pairedCut_sharp_two with ⟨hSepP, _, _, _, hNo1P, hTw2P⟩
  refine ⟨fun A hA => ?_, Finset.mem_insert_self _ _, fun K _ ⟨Dom, hF, hD, hDim, T₀, T₁, hPrem, hGap⟩ =>
    hNo1P K ⟨Dom, hF, hD, hDim, T₀, T₁, fun A hA => hPrem A (Finset.mem_insert_of_mem hA), hGap⟩, ?_⟩
  · rcases Finset.mem_insert.mp hA with rfl | hP
    · exact ⟨⟨⟨.site 1 ⟨0, by decide⟩, by simp⟩, fun u hu v hv => by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]⟩, by decide⟩
    · exact hSepP A hP
  · -- The same `liftArm1 true` rational width-2 witness has identity at `.site 1 0` in BOTH worlds!
    have hIso := hyperTN_iso_transfer (K := ℚ) theta322SiteIso theta322LegIso theta322Iso_inc theta322SixPrem
    rcases (hIso.2.2.2 2).mpr theta322_sixPrem_singular_twin_two.1 with ⟨Dom', hF', hD', hDim', T'₀, T'₁, hPrem', hGap'⟩
    let : ∀ l, Fintype (liftArm1Dom Dom' true l) := liftArm1DomFintype true
    let : ∀ l, DecidableEq (liftArm1Dom Dom' true l) := liftArm1DomDecEq true
    have hSubImg : ∀ B : Finset (MultiArmSite 3 theta322ArmLen), (subdiv322Scope B).image site332To322 = B := fun B => by
      ext e'; simp only [subdiv322Scope, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨e, he, hEq⟩ => hEq ▸ he, fun h => by
        cases e' with
        | src => exact ⟨.src, h, rfl⟩
        | snk => exact ⟨.snk, h, rfl⟩
        | site a' k' =>
          fin_cases a'
          · fin_cases k'
            · dsimp only at h; exact ⟨.site 0 ⟨0, by decide⟩, h, rfl⟩
            · dsimp only at h; exact ⟨.site 0 ⟨1, by decide⟩, h, rfl⟩
          · fin_cases k'; dsimp only at h; exact ⟨.site 1 ⟨0, by decide⟩, h, rfl⟩
          · fin_cases k'; dsimp only at h; exact ⟨.site 2 ⟨0, by decide⟩, h, rfl⟩⟩
    have hSubPair : ∀ B : Finset (MultiArmSite 3 theta322ArmLen),
        MultiArmSite.site 1 ⟨0, by decide⟩ ∈ subdiv322Scope B ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ subdiv322Scope B := fun B => by
      dsimp only [subdiv322Scope]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have hEvalRe : ∀ (T' : ∀ e, HNTensorK ℚ Dom' (multiArmThetaInc 3 theta322ArmLen e))
        (A : Finset (MultiArmSite 3 theta332ArmLen))
        (hP : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A ↔ MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A) x,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x =
        evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T' (A.image site332To322) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322))
          (fun leg => cast (by rcases leg with ⟨⟨a', j'⟩, _⟩; fin_cases a' <;> fin_cases j' <;> rfl)
            (x ⟨leg322To332 leg.1, by rw [boundaryLegs_fuseArm1 A hP]; exact Finset.mem_image_of_mem _ leg.2⟩)) := fun T' A hP x => by
      let x' : LegAssign (fun l => liftArm1Dom Dom' true (leg322To332 l)) (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) :=
        fun leg => x ⟨leg322To332 leg.1, by rw [boundaryLegs_fuseArm1 A hP]; exact Finset.mem_image_of_mem _ leg.2⟩
      have hF := evalSubTNK_fuseArm1 (liftArm1 true T') A hP x'
      have hF' : evalSubTNK (multiArmThetaInc 3 theta322ArmLen) (fuseArm1 (liftArm1 true T')) (A.image site332To322)
          (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)) x' =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x := by
        rw [hF]; congr 1; funext ⟨lv, hlv⟩
        have hMem : lv ∈ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) (A.image site332To322)).image leg322To332 := by
          rw [← boundaryLegs_fuseArm1 A hP]; exact hlv
        have hSpec := (Finset.mem_image.mp hMem).choose_spec
        have hAux : ∀ (l₁ l₂ : MultiArmLeg 3 theta332ArmLen) (hl : l₁ = l₂) (h1 : l₁ ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)
            (h2 : l₂ ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A),
            cast (congrArg (liftArm1Dom Dom' true) hl) (x ⟨l₁, h1⟩) = x ⟨l₂, h2⟩ := by rintro _ _ rfl _ _; rfl
        exact hAux _ lv hSpec.2 _ hlv
      rw [← hF', fuseArm1_liftArm1 true T', evalSubTNK_reindexTensorDom]
      exact congrArg _ (funext fun ⟨⟨a', j'⟩, hl⟩ => by fin_cases a' <;> fin_cases j' <;> rfl)
    refine ⟨liftArm1Dom Dom' true, inferInstance, inferInstance, ?_,
      liftArm1 true T'₀, liftArm1 true T'₁, fun A hA => ?_, fun hEq => hGap' <| funext fun x => ?_⟩
    · intro ⟨a', j'⟩; fin_cases a' <;> fin_cases j' <;> dsimp only [liftArm1Dom]
      · exact hDim' ⟨0, 0⟩
      · exact hDim' ⟨0, 1⟩
      · exact hDim' ⟨0, 2⟩
      · exact hDim' ⟨1, 0⟩
      · exact hDim' ⟨1, 0⟩
      · exact hDim' ⟨1, 1⟩
      · exact hDim' ⟨2, 0⟩
      · exact hDim' ⟨2, 1⟩
    · rcases Finset.mem_insert.mp hA with rfl | hP
      · funext y; unfold evalSubTNK
        refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => ?_
        rcases e with ⟨ev, hev⟩; have heq := Finset.mem_singleton.mp hev; subst heq; rfl
      · rcases Finset.mem_image.mp hP with ⟨B, hB, rfl⟩
        funext y; rw [hEvalRe T'₀ _ (hSubPair B) y, hEvalRe T'₁ _ (hSubPair B) y]
        have hEqS : ∀ (S₁ S₂ : Finset (MultiArmSite 3 theta322ArmLen)) (hS : S₁ = S₂)
            (z : LegAssign Dom' (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₁)),
            evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ S₂ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₂) =
            evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ S₂ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₂) →
            evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₀ S₁ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₁) z =
            evalSubTNK (multiArmThetaInc 3 theta322ArmLen) T'₁ S₁ (boundaryLegs (multiArmThetaInc 3 theta322ArmLen) S₁) z := by
          rintro _ _ rfl z h; exact congrFun h z
        exact hEqS _ B (hSubImg B) _ (hPrem' B hB)
    · have hUniv : (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).image site332To322 = Finset.univ := by decide
      have hB322 : boundaryLegs (multiArmThetaInc 3 theta322ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
      have hB332 : boundaryLegs (multiArmThetaInc 3 theta332ArmLen) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
      have hC : ∀ {E L : Type} [DecidableEq L] (inc : E → Finset L) (D : L → Type) [∀ l, Fintype (D l)]
          (Tf : ∀ e, HNTensorK ℚ D (inc e)) (S₁ S₂ : Finset E) (hS : S₁ = S₂) (O : Finset L) (hO : O = ∅) (y : LegAssign D O),
          evalSubTNK inc Tf S₁ O y = evalSubTNK inc Tf S₂ ∅ emptyLegAssign := by
        rintro _ _ _ _ _ _ _ _ _ rfl _ rfl y; congr 1; funext ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
      have hFL : ∀ T', evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (liftArm1 true T') ∅ emptyLegAssign =
          evalFullTNK (multiArmThetaInc 3 theta322ArmLen) T' ∅ emptyLegAssign := fun T' => by
        unfold evalFullTNK
        have hE := hEvalRe T' Finset.univ (by simp) (cast (by rw [hB332]) emptyLegAssign)
        rw [hC _ _ _ Finset.univ Finset.univ rfl _ hB332 _] at hE
        rw [hE]; exact hC _ _ _ _ Finset.univ hUniv _ (by rw [hUniv]; exact hB322) _
      rw [show x = emptyLegAssign from funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _), ← hFL T'₀, ← hFL T'₁]
      exact congrFun hEq emptyLegAssign

end Singular332Shortening

/-! ==========================================================================
## Part 4 — Singular `Θ(3,3,2)` Rank-Difference `max(1, 12r)` Compression
(`18c-singular-arms.md` Theorem 3)
========================================================================== -/

section Singular332RankDiff

variable {K : Type} [Field K]

/-- Matrix representation of a linear equivalence `(V → K) ≃ₗ[K] (W → K)`. -/
private def linEquivToMat {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : (V → K) ≃ₗ[K] (W → K)) : Matrix W V K :=
  fun w v => e (Pi.single v 1) w

private lemma linEquivToMat_mulVec {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : (V → K) ≃ₗ[K] (W → K)) (x : V → K) :
    (linEquivToMat e).mulVec x = e x := by
  funext w
  conv_rhs => rw [vec_eq_sum_single x]
  simp only [Matrix.mulVec, dotProduct, linEquivToMat, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma linEquivToMat_mul_symm {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : (V → K) ≃ₗ[K] (W → K)) :
    linEquivToMat e * linEquivToMat e.symm = 1 := by
  ext w₁ w₂
  have h := congrFun (linEquivToMat_mulVec e (e.symm (Pi.single w₂ 1))) w₁
  rw [e.apply_symm_apply] at h
  simp only [Matrix.mulVec, dotProduct] at h
  rw [Matrix.mul_apply]; change ∑ v, linEquivToMat e w₁ v * e.symm (Pi.single w₂ 1) v = (1 : Matrix W W K) w₁ w₂
  rw [h, Pi.single_apply, Matrix.one_apply]

private lemma linEquivToMat_symm_mul {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : (V → K) ≃ₗ[K] (W → K)) :
    linEquivToMat e.symm * linEquivToMat e = 1 :=
  linEquivToMat_mul_symm e.symm

private lemma linEquivToMat_conj_apply {V₀ V₁ W₀ W₁ : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    [Fintype W₀] [DecidableEq W₀] [Fintype W₁] [DecidableEq W₁]
    (e₀ : (V₀ → K) ≃ₗ[K] (W₀ → K)) (e₁ : (V₁ → K) ≃ₗ[K] (W₁ → K))
    (A : Matrix V₁ V₀ K) (w₁ : W₁) (w₀ : W₀) :
    (linEquivToMat e₁ * A * linEquivToMat e₀.symm) w₁ w₀ =
      e₁ (A.mulVec (e₀.symm (Pi.single w₀ 1))) w₁ := by
  have h1 : (linEquivToMat e₁ * A * linEquivToMat e₀.symm).mulVec (Pi.single w₀ 1) =
      e₁ (A.mulVec (e₀.symm (Pi.single w₀ 1))) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      linEquivToMat_mulVec, linEquivToMat_mulVec]
  simpa [mulVec_single_one] using congrFun h1 w₁

/-- Protected-update splitting lemma: given a subspace `V` of dimension `≤ a` and a subspace `Ksub`
of codimension `≤ b`, decompose `M = P ⊕ T` with `V ≤ P`, `T ≤ Ksub`, and `finrank P ≤ a + b`. -/
private lemma protected_split_of_subspace_and_kernel {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (V Ksub : Submodule K M) {a b : ℕ}
    (ha : Module.finrank K V ≤ a)
    (hb : Module.finrank K M ≤ Module.finrank K Ksub + b) :
    ∃ P T : Submodule K M, IsCompl P T ∧ V ≤ P ∧ T ≤ Ksub ∧ Module.finrank K P ≤ a + b := by
  let Isub : Submodule K Ksub := (Ksub ⊓ V).comap Ksub.subtype
  rcases Submodule.exists_isCompl Isub with ⟨T', hIT'⟩
  let T : Submodule K M := T'.map Ksub.subtype
  have hTK : T ≤ Ksub := by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hDisjVT : Disjoint V T := by
    rw [Submodule.disjoint_def]
    rintro x hxV ⟨⟨y, hyK⟩, hyT', rfl⟩
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hIT'.disjoint ⟨y, hyK⟩ ⟨hyK, hxV⟩ hyT')
  have hImI : Isub.map Ksub.subtype = Ksub ⊓ V := by
    ext x; constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hx.1⟩, hx, rfl⟩
  have hFinKsub : Module.finrank K Ksub = Module.finrank K ↥(Ksub ⊓ V) + Module.finrank K T := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Isub T'
    rw [hIT'.sup_eq_top, hIT'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have hI := Submodule.finrank_map_subtype_eq Ksub Isub
    have hT := Submodule.finrank_map_subtype_eq Ksub T'
    rw [hImI] at hI
    dsimp only [T]
    omega
  rcases Submodule.exists_isCompl (V ⊔ T) with ⟨Q, hQ⟩
  let P : Submodule K M := V ⊔ Q
  have hPT : IsCompl P T := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxP hxT
      rcases Submodule.mem_sup.mp hxP with ⟨v, hv, q, hq, rfl⟩
      have hqVT : q ∈ V ⊔ T := by
        have h1 : (v + q) - v ∈ V ⊔ T := Submodule.sub_mem _ (Submodule.mem_sup_right hxT) (Submodule.mem_sup_left hv)
        simpa using h1
      have hq0 : q = 0 := Submodule.disjoint_def.mp hQ.disjoint q hqVT hq
      subst hq0; rw [add_zero] at hxT ⊢
      exact Submodule.disjoint_def.mp hDisjVT v hv hxT
    · rw [codisjoint_iff]
      calc P ⊔ T = (V ⊔ T) ⊔ Q := by simp only [P, sup_assoc, sup_comm Q T]
        _ = ⊤ := hQ.sup_eq_top
  have hFinPT : Module.finrank K P + Module.finrank K T = Module.finrank K M := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq P T
    rw [hPT.sup_eq_top, hPT.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    exact h1.symm
  have hInfLe : Module.finrank K ↥(Ksub ⊓ V) ≤ Module.finrank K V := Submodule.finrank_mono inf_le_right
  exact ⟨P, T, hPT, le_sup_left, hTK, by omega⟩

private lemma finrank_le_ker_add {M W : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup W] [Module K W]
    (f : M →ₗ[K] W) {r : ℕ} (hr : Module.finrank K (LinearMap.range f) ≤ r) :
    Module.finrank K M ≤ Module.finrank K (LinearMap.ker f) + r := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  omega

private lemma finrank_le_inf_add {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (S₁ S₂ : Submodule K M) {r₁ r₂ : ℕ}
    (h₁ : Module.finrank K M ≤ Module.finrank K S₁ + r₁)
    (h₂ : Module.finrank K M ≤ Module.finrank K S₂ + r₂) :
    Module.finrank K M ≤ Module.finrank K ↥(S₁ ⊓ S₂) + (r₁ + r₂) := by
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  have hLe : Module.finrank K ↥(S₁ ⊔ S₂) ≤ Module.finrank K M := Submodule.finrank_le _
  omega

private lemma finrank_range_comp_le_right {M N P : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    (g : N →ₗ[K] P) (f : M →ₗ[K] N) :
    Module.finrank K (LinearMap.range (g.comp f)) ≤ Module.finrank K (LinearMap.range g) :=
  Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩)

private lemma finrank_range_comp_le_left {M N P : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [AddCommGroup P] [Module K P]
    (g : N →ₗ[K] P) (f : M →ₗ[K] N) :
    Module.finrank K (LinearMap.range (g.comp f)) ≤ Module.finrank K (LinearMap.range f) := by
  rw [LinearMap.range_comp]; exact Submodule.finrank_map_le g (LinearMap.range f)

private lemma finrank_sup_le_add {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (S₁ S₂ : Submodule K M) {r₁ r₂ : ℕ}
    (h₁ : Module.finrank K S₁ ≤ r₁) (h₂ : Module.finrank K S₂ ≤ r₂) :
    Module.finrank K ↥(S₁ ⊔ S₂) ≤ r₁ + r₂ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  omega

/-- Linear equivalence `(Fin a → K) × (Fin b → K) ≃ₗ[K] (Fin (a + b) → K)`. -/
private def prodFinEquiv (a b : ℕ) :
    ((Fin a → K) × (Fin b → K)) ≃ₗ[K] (Fin (a + b) → K) where
  toFun p i := (finSumFinEquiv.symm i).elim p.1 p.2
  invFun f := (fun i => f (finSumFinEquiv (Sum.inl i)), fun j => f (finSumFinEquiv (Sum.inr j)))
  left_inv p := by ext i <;> simp
  right_inv f := funext fun i => by
    dsimp only
    cases h : finSumFinEquiv.symm i with
    | inl a =>
      have hi : finSumFinEquiv (Sum.inl a) = i := by rw [← h, Equiv.apply_symm_apply]
      exact congrArg f hi
    | inr b =>
      have hi : finSumFinEquiv (Sum.inr b) = i := by rw [← h, Equiv.apply_symm_apply]
      exact congrArg f hi
  map_add' _ _ := funext fun i => by cases h : finSumFinEquiv.symm i <;> simp [h]
  map_smul' _ _ := funext fun i => by cases h : finSumFinEquiv.symm i <;> simp [h]

/-- Coordinate splitting equivalence `M ≃ₗ[K] (Fin (finrank P) → K) × (Fin (finrank T) → K)`. -/
private noncomputable def splitCoordEquiv {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {P T : Submodule K M} (hPT : IsCompl P T) :
    M ≃ₗ[K] ((Fin (Module.finrank K P) → K) × (Fin (Module.finrank K T) → K)) :=
  (Submodule.prodEquivOfIsCompl P T hPT).symm.trans
    (LinearEquiv.prodCongr (Module.finBasis K P).equivFun (Module.finBasis K T).equivFun)

private lemma splitCoordEquiv_snd_eq_zero_of_mem {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {P T : Submodule K M} (hPT : IsCompl P T) {x : M} (hx : x ∈ P) :
    (splitCoordEquiv hPT x).2 = 0 := by
  dsimp only [splitCoordEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  have hEq : (Submodule.prodEquivOfIsCompl P T hPT).symm x = (⟨x, hx⟩, 0) :=
    (Submodule.prodEquivOfIsCompl P T hPT).symm_apply_eq.mpr (by simp)
  rw [hEq]; simp

private lemma splitCoordEquiv_symm_left_mem {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {P T : Submodule K M} (hPT : IsCompl P T)
    (u : Fin (Module.finrank K P) → K) :
    (splitCoordEquiv hPT).symm (u, 0) ∈ P := by
  dsimp only [splitCoordEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply]
  rw [map_zero, LinearEquiv.symm_symm, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
  exact ((Module.finBasis K P).equivFun.symm u).2

private lemma splitCoordEquiv_symm_right_mem {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {P T : Submodule K M} (hPT : IsCompl P T)
    (v : Fin (Module.finrank K T) → K) :
    (splitCoordEquiv hPT).symm (0, v) ∈ T := by
  dsimp only [splitCoordEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply]
  rw [map_zero, LinearEquiv.symm_symm, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]
  exact ((Module.finBasis K T).equivFun.symm v).2

/-- **One-Arrow Rank-Difference Simultaneous Block Decomposition (Short Arm of `Θ(3,3,2)`):**
Given `A₀, A₁ : Matrix V₁ V₀ K` with `(A₁ - A₀).rank ≤ r`, there exist finite block indices `B`,
layer dimensions `dim : B → Fin 2 → ℕ` capped by `max 1 (3 * r)`, and invertible gauges `(C_j, CInv_j)`
putting BOTH `A₀` and `A₁` into simultaneous block-diagonal form across `B`. -/
private lemma oneArrow_rankDiff_blockDecomp {V₀ V₁ : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (A₀ A₁ : Matrix V₁ V₀ K) {r : ℕ} (hRk : (A₁ - A₀).rank ≤ r) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (dim : B → Fin 2 → ℕ),
      (∀ b : B, dim b 0 ≤ max 1 (3 * r) ∧ dim b 1 ≤ max 1 (3 * r)) ∧
      ∃ (C₀ : Matrix (Σ b : B, Fin (dim b 0)) V₀ K) (C₀Inv : Matrix V₀ (Σ b : B, Fin (dim b 0)) K)
        (C₁ : Matrix (Σ b : B, Fin (dim b 1)) V₁ K) (C₁Inv : Matrix V₁ (Σ b : B, Fin (dim b 1)) K),
        C₀ * C₀Inv = 1 ∧ C₀Inv * C₀ = 1 ∧ C₁ * C₁Inv = 1 ∧ C₁Inv * C₁ = 1 ∧
        (∀ (b₁ b₀ : B) (i₁ : Fin (dim b₁ 1)) (i₀ : Fin (dim b₀ 0)), b₁ ≠ b₀ →
          (C₁ * A₀ * C₀Inv) ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0 ∧
          (C₁ * A₁ * C₀Inv) ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0) := by
  let fA₀ : (V₀ → K) →ₗ[K] (V₁ → K) := A₀.mulVecLin
  let dA : (V₀ → K) →ₗ[K] (V₁ → K) := (A₁ - A₀).mulVecLin
  have hdARk : Module.finrank K (LinearMap.range dA) ≤ r := hRk
  let M₀₀ : Submodule K (V₀ → K) := LinearMap.ker fA₀
  rcases Submodule.exists_isCompl M₀₀ with ⟨M₀₁, hM0⟩
  let e0 : (V₀ → K) ≃ₗ[K] (M₀₀ × M₀₁) := (Submodule.prodEquivOfIsCompl M₀₀ M₀₁ hM0).symm
  rcases Submodule.exists_isCompl (LinearMap.range fA₀) with ⟨M₁₁, hM1⟩
  let fRes : M₀₁ →ₗ[K] LinearMap.range fA₀ :=
    { toFun := fun x => ⟨fA₀ x.1, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add fA₀ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul fA₀ c x.1) }
  have hfResBij : Function.Bijective fRes := by
    constructor
    · intro x y hxy
      have h0 : fA₀ (x.1 - y.1) = 0 := by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
      exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hM0.disjoint _ h0 (Submodule.sub_mem _ x.2 y.2)))
    · rintro ⟨_, ⟨v, rfl⟩⟩
      refine ⟨(e0 v).2, Subtype.ext ?_⟩
      have hv : v = ((e0 v).1 : V₀ → K) + ((e0 v).2 : V₀ → K) := by
        simpa [e0] using ((Submodule.prodEquivOfIsCompl M₀₀ M₀₁ hM0).apply_symm_apply v).symm
      dsimp only [fRes]
      conv_rhs => rw [hv]
      rw [map_add, (e0 v).1.2, zero_add]; rfl
  let eIm : M₀₁ ≃ₗ[K] LinearMap.range fA₀ := LinearEquiv.ofBijective fRes hfResBij
  let e1 : (V₁ → K) ≃ₗ[K] (M₀₁ × M₁₁) :=
    (Submodule.prodEquivOfIsCompl (LinearMap.range fA₀) M₁₁ hM1).symm.trans
      (LinearEquiv.prodCongr eIm.symm (LinearEquiv.refl K M₁₁))
  have hA0_act : ∀ x₀₀ : M₀₀, ∀ x₀₁ : M₀₁, e1 (fA₀ (e0.symm (x₀₀, x₀₁))) = (x₀₁, 0) := fun x₀₀ x₀₁ => by
    apply e1.symm.injective; rw [e1.symm_apply_apply]
    dsimp only [e0, e1, LinearEquiv.symm_trans_apply, LinearEquiv.prodCongr_symm,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
      LinearEquiv.symm_symm, Submodule.coe_prodEquivOfIsCompl']
    rw [map_add, x₀₀.2, zero_add, ZeroMemClass.coe_zero, add_zero]; rfl
  -- Projections from `V₁` and inclusions into `V₀`
  let p01 : (V₁ → K) →ₗ[K] M₀₁ := (LinearMap.fst K M₀₁ M₁₁).comp e1.toLinearMap
  let p11 : (V₁ → K) →ₗ[K] M₁₁ := (LinearMap.snd K M₀₁ M₁₁).comp e1.toLinearMap
  let i00 : M₀₀ →ₗ[K] (V₀ → K) := M₀₀.subtype
  let i01 : M₀₁ →ₗ[K] (V₀ → K) := M₀₁.subtype
  -- Protected splits of `M₀₀, M₀₁, M₁₁`
  rcases protected_split_of_subspace_and_kernel (⊥ : Submodule K M₀₀) (LinearMap.ker (dA.comp i00))
      (a := 0) (b := r) (by simp) (finrank_le_ker_add _ ((finrank_range_comp_le_right dA i00).trans hdARk)) with
    ⟨P₀₀, T₀₀, hPT₀₀, _, hTK₀₀, hDimP₀₀⟩
  rcases protected_split_of_subspace_and_kernel (LinearMap.range (p01.comp dA)) (LinearMap.ker (dA.comp i01))
      (a := r) (b := r) ((finrank_range_comp_le_left p01 dA).trans hdARk)
      (finrank_le_ker_add _ ((finrank_range_comp_le_right dA i01).trans hdARk)) with
    ⟨P₀₁, T₀₁, hPT₀₁, hVP₀₁, hTK₀₁, hDimP₀₁⟩
  rcases protected_split_of_subspace_and_kernel (LinearMap.range (p11.comp dA)) (⊤ : Submodule K M₁₁)
      (a := r) (b := 0) ((finrank_range_comp_le_left p11 dA).trans hdARk) (by simp) with
    ⟨P₁₁, T₁₁, hPT₁₁, hVP₁₁, _, hDimP₁₁⟩
  let p00 := Module.finrank K P₀₀; let t00 := Module.finrank K T₀₀
  let p01d := Module.finrank K P₀₁; let t01 := Module.finrank K T₀₁
  let p11d := Module.finrank K P₁₁; let t11 := Module.finrank K T₁₁
  let B : Type := Unit ⊕ Fin t00 ⊕ Fin t01 ⊕ Fin t11
  let dim : B → Fin 2 → ℕ := fun b j =>
    match b, j with
    | .inl (), ⟨0, _⟩ => p00 + p01d
    | .inl (), ⟨1, _⟩ => p01d + p11d
    | .inr (.inl _), ⟨0, _⟩ => 1
    | .inr (.inl _), ⟨1, _⟩ => 0
    | .inr (.inr (.inl _)), ⟨0, _⟩ => 1
    | .inr (.inr (.inl _)), ⟨1, _⟩ => 1
    | .inr (.inr (.inr _)), ⟨0, _⟩ => 0
    | .inr (.inr (.inr _)), ⟨1, _⟩ => 1
  have hDimCap : ∀ b : B, dim b 0 ≤ max 1 (3 * r) ∧ dim b 1 ≤ max 1 (3 * r) := fun b => by
    rcases b with ⟨⟩ | _ | _ | _
    · exact ⟨by dsimp [dim, p00, p01d]; omega, by dsimp [dim, p01d, p11d]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega⟩
  -- Build coordinate equivalences `φ₀ : (V₀ → K) ≃ₗ[K] (W₀ → K)` and `φ₁ : (V₁ → K) ≃ₗ[K] (W₁ → K)`
  let s00 := splitCoordEquiv hPT₀₀
  let s01 := splitCoordEquiv hPT₀₁
  let s11 := splitCoordEquiv hPT₁₁
  let W₀ := Σ b : B, Fin (dim b 0)
  let W₁ := Σ b : B, Fin (dim b 1)
  let pack0 : (((Fin p00 → K) × (Fin t00 → K)) × ((Fin p01d → K) × (Fin t01 → K))) ≃ₗ[K] (W₀ → K) :=
    { toFun := fun q w =>
        match w with
        | ⟨.inl (), i⟩ => prodFinEquiv p00 p01d (q.1.1, q.2.1) i
        | ⟨.inr (.inl k), _⟩ => q.1.2 k
        | ⟨.inr (.inr (.inl k)), _⟩ => q.2.2 k
        | ⟨.inr (.inr (.inr _)), i⟩ => Fin.elim0 i
      invFun := fun f =>
        let r0 := (prodFinEquiv p00 p01d).symm (fun i => f ⟨.inl (), i⟩)
        ((r0.1, fun k => f ⟨.inr (.inl k), ⟨0, Nat.zero_lt_one⟩⟩),
         (r0.2, fun k => f ⟨.inr (.inr (.inl k)), ⟨0, Nat.zero_lt_one⟩⟩))
      left_inv := fun ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩ => by
        have hP := (prodFinEquiv p00 p01d).symm_apply_apply (q11, q21)
        have h1 := congrArg Prod.fst hP; have h2 := congrArg Prod.snd hP
        exact Prod.ext (Prod.ext h1 rfl) (Prod.ext h2 rfl)
      right_inv := fun f => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k, idx⟩
        · exact congrFun ((prodFinEquiv p00 p01d).apply_symm_apply (fun j => f ⟨.inl (), j⟩)) idx
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · exact Fin.elim0 idx
      map_add' := fun q₁ q₂ => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k, idx⟩
        · exact congrFun (map_add (prodFinEquiv p00 p01d) (q₁.1.1, q₁.2.1) (q₂.1.1, q₂.2.1)) idx
        · rfl
        · rfl
        · exact Fin.elim0 idx
      map_smul' := fun c q => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k, idx⟩
        · exact congrFun (map_smul (prodFinEquiv p00 p01d) c (q.1.1, q.2.1)) idx
        · rfl
        · rfl
        · exact Fin.elim0 idx
    }
  let pack1 : (((Fin p01d → K) × (Fin t01 → K)) × ((Fin p11d → K) × (Fin t11 → K))) ≃ₗ[K] (W₁ → K) :=
    { toFun := fun q w =>
        match w with
        | ⟨.inl (), i⟩ => prodFinEquiv p01d p11d (q.1.1, q.2.1) i
        | ⟨.inr (.inl _), i⟩ => Fin.elim0 i
        | ⟨.inr (.inr (.inl k)), _⟩ => q.1.2 k
        | ⟨.inr (.inr (.inr k)), _⟩ => q.2.2 k
      invFun := fun f =>
        let r1 := (prodFinEquiv p01d p11d).symm (fun i => f ⟨.inl (), i⟩)
        ((r1.1, fun k => f ⟨.inr (.inr (.inl k)), ⟨0, Nat.zero_lt_one⟩⟩),
         (r1.2, fun k => f ⟨.inr (.inr (.inr k)), ⟨0, Nat.zero_lt_one⟩⟩))
      left_inv := fun ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩ => by
        have hP := (prodFinEquiv p01d p11d).symm_apply_apply (q11, q21)
        have h1 := congrArg Prod.fst hP; have h2 := congrArg Prod.snd hP
        exact Prod.ext (Prod.ext h1 rfl) (Prod.ext h2 rfl)
      right_inv := fun f => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k, idx⟩
        · exact congrFun ((prodFinEquiv p01d p11d).apply_symm_apply (fun j => f ⟨.inl (), j⟩)) idx
        · exact Fin.elim0 idx
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
      map_add' := fun q₁ q₂ => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k, idx⟩
        · exact congrFun (map_add (prodFinEquiv p01d p11d) (q₁.1.1, q₁.2.1) (q₂.1.1, q₂.2.1)) idx
        · exact Fin.elim0 idx
        · rfl
        · rfl
      map_smul' := fun c q => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k, idx⟩
        · exact congrFun (map_smul (prodFinEquiv p01d p11d) c (q.1.1, q.2.1)) idx
        · exact Fin.elim0 idx
        · rfl
        · rfl
    }
  let φ₀ : (V₀ → K) ≃ₗ[K] (W₀ → K) := e0.trans ((LinearEquiv.prodCongr s00 s01).trans pack0)
  let φ₁ : (V₁ → K) ≃ₗ[K] (W₁ → K) := e1.trans ((LinearEquiv.prodCongr s01 s11).trans pack1)
  refine ⟨B, inferInstance, inferInstance, dim, hDimCap,
    linEquivToMat φ₀, linEquivToMat φ₀.symm, linEquivToMat φ₁, linEquivToMat φ₁.symm,
    linEquivToMat_mul_symm φ₀, linEquivToMat_symm_mul φ₀,
    linEquivToMat_mul_symm φ₁, linEquivToMat_symm_mul φ₁, fun b₁ b₀ i₁ i₀ hNe => ?_⟩
  have h0 : (linEquivToMat φ₁ * A₀ * linEquivToMat φ₀.symm) ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0 := by
    rw [linEquivToMat_conj_apply]
    let u0 : W₀ → K := Pi.single ⟨b₀, i₀⟩ (1 : K)
    let q := pack0.symm u0
    change (pack1 ((s01 (e1 (fA₀ (e0.symm (s00.symm q.1, s01.symm q.2)))).1),
                   (s11 (e1 (fA₀ (e0.symm (s00.symm q.1, s01.symm q.2)))).2))) ⟨b₁, i₁⟩ = 0
    rw [hA0_act, s01.apply_symm_apply, map_zero]
    rcases b₀ with ⟨⟩ | k₀ | k₀ | k₀
    · have hq22 : q.2.2 = 0 := funext fun k => by
        change u0 ⟨.inr (.inr (.inl k)), ⟨0, Nat.zero_lt_one⟩⟩ = 0
        dsimp only [u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
      rcases b₁ with ⟨⟩ | k₁ | k₁ | k₁
      · exact absurd rfl hNe
      · exact Fin.elim0 i₁
      · exact congrFun hq22 k₁
      · rfl
    · have hZ : (fun i => u0 ⟨.inl (), i⟩) = 0 := funext fun i => by
        dsimp only [u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
      have hP : (prodFinEquiv p00 p01d).symm (fun i => u0 ⟨.inl (), i⟩) = (0, 0) :=
        (prodFinEquiv p00 p01d).symm_apply_eq.mpr
          (by rw [show ((0 : Fin p00 → K), (0 : Fin p01d → K)) = 0 from rfl, map_zero]; exact hZ)
      have hq21 : q.2.1 = 0 := congrArg Prod.snd hP
      have hq22 : q.2.2 = 0 := funext fun k => by
        change u0 ⟨.inr (.inr (.inl k)), ⟨0, Nat.zero_lt_one⟩⟩ = 0
        dsimp only [u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
      rcases b₁ with ⟨⟩ | k₁ | k₁ | k₁
      · change prodFinEquiv p01d p11d (q.2.1, 0) i₁ = 0
        rw [hq21, show ((0 : Fin p01d → K), (0 : Fin p11d → K)) = 0 from rfl, map_zero]; rfl
      · exact Fin.elim0 i₁
      · exact congrFun hq22 k₁
      · rfl
    · have hZ : (fun i => u0 ⟨.inl (), i⟩) = 0 := funext fun i => by
        dsimp only [u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
      have hP : (prodFinEquiv p00 p01d).symm (fun i => u0 ⟨.inl (), i⟩) = (0, 0) :=
        (prodFinEquiv p00 p01d).symm_apply_eq.mpr
          (by rw [show ((0 : Fin p00 → K), (0 : Fin p01d → K)) = 0 from rfl, map_zero]; exact hZ)
      have hq21 : q.2.1 = 0 := congrArg Prod.snd hP
      rcases b₁ with ⟨⟩ | k₁ | k₁ | k₁
      · change prodFinEquiv p01d p11d (q.2.1, 0) i₁ = 0
        rw [hq21, show ((0 : Fin p01d → K), (0 : Fin p11d → K)) = 0 from rfl, map_zero]; rfl
      · exact Fin.elim0 i₁
      · change u0 ⟨.inr (.inr (.inl k₁)), ⟨0, Nat.zero_lt_one⟩⟩ = 0
        exact Pi.single_eq_of_ne (fun h => hNe (Sigma.mk.inj h).1) _
      · rfl
    · exact Fin.elim0 i₀
  have hDiff : (linEquivToMat φ₁ * (A₁ - A₀) * linEquivToMat φ₀.symm) ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0 := by
    rw [linEquivToMat_conj_apply]
    let u0 : W₀ → K := Pi.single ⟨b₀, i₀⟩ (1 : K)
    let v : V₀ → K := φ₀.symm u0
    change pack1 (s01 (p01 (dA v)), s11 (p11 (dA v))) ⟨b₁, i₁⟩ = 0
    rcases b₀ with ⟨⟩ | b₀'
    · have hS01 : (s01 (p01 (dA v))).2 = 0 := splitCoordEquiv_snd_eq_zero_of_mem hPT₀₁ (hVP₀₁ ⟨v, rfl⟩)
      have hS11 : (s11 (p11 (dA v))).2 = 0 := splitCoordEquiv_snd_eq_zero_of_mem hPT₁₁ (hVP₁₁ ⟨v, rfl⟩)
      rcases b₁ with ⟨⟩ | k₁ | k₁ | k₁
      · exact absurd rfl hNe
      · exact Fin.elim0 i₁
      · exact congrFun hS01 k₁
      · exact congrFun hS11 k₁
    · have hdAv0 : dA v = 0 := by
        let q := pack0.symm u0
        have hvEq : v = (s00.symm q.1 : V₀ → K) + (s01.symm q.2 : V₀ → K) := rfl
        have hP0 : q.1.1 = 0 ∧ q.2.1 = 0 := by
          have hZ : (fun i => u0 ⟨.inl (), i⟩) = 0 := funext fun i => by
            dsimp only [u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
          have hEq : (prodFinEquiv p00 p01d).symm (fun i => u0 ⟨.inl (), i⟩) = (0, 0) :=
            (prodFinEquiv p00 p01d).symm_apply_eq.mpr
              (by rw [show ((0 : Fin p00 → K), (0 : Fin p01d → K)) = 0 from rfl, map_zero]; exact hZ)
          exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
        have h00M : s00.symm q.1 ∈ T₀₀ := by
          rw [show q.1 = (0, q.1.2) from Prod.ext hP0.1 rfl]; exact splitCoordEquiv_symm_right_mem hPT₀₀ _
        have h01M : s01.symm q.2 ∈ T₀₁ := by
          rw [show q.2 = (0, q.2.2) from Prod.ext hP0.2 rfl]; exact splitCoordEquiv_symm_right_mem hPT₀₁ _
        rw [hvEq, map_add, show dA (s00.symm q.1 : V₀ → K) = 0 from hTK₀₀ h00M,
            show dA (s01.symm q.2 : V₀ → K) = 0 from hTK₀₁ h01M, add_zero]
      rw [hdAv0, map_zero, map_zero, map_zero, map_zero, show ((0 : (Fin p01d → K) × (Fin t01 → K)), (0 : (Fin p11d → K) × (Fin t11 → K))) = 0 from rfl, map_zero]; rfl
  refine ⟨h0, ?_⟩
  have hSum : linEquivToMat φ₁ * A₁ * linEquivToMat φ₀.symm =
      linEquivToMat φ₁ * A₀ * linEquivToMat φ₀.symm + linEquivToMat φ₁ * (A₁ - A₀) * linEquivToMat φ₀.symm := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
  rw [hSum, Matrix.add_apply, h0, hDiff, add_zero]

set_option maxHeartbeats 400000 in
/-- **Two-Arrow Rank-Difference Simultaneous Block Decomposition (Long Arms of `Θ(3,3,2)`):**
Given `A₀, A₁ : Matrix V₁ V₀ K` and `B₀, B₁ : Matrix V₂ V₁ K` with `(A₁ - A₀).rank ≤ r` and
`(B₁ - B₀).rank ≤ r`, there exist finite block indices `B`, wire dimensions capped by
`max 1 (8 * r), max 1 (12 * r), max 1 (8 * r)`, and invertible gauges `(C_j, CInv_j)` putting all
four matrices `A₀, A₁, B₀, B₁` into simultaneous block-diagonal form across `B`. -/
private lemma twoArrow_rankDiff_blockDecomp {V₀ V₁ V₂ : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (A₀ A₁ : Matrix V₁ V₀ K) (B₀ B₁ : Matrix V₂ V₁ K) {r : ℕ}
    (hRkA : (A₁ - A₀).rank ≤ r) (hRkB : (B₁ - B₀).rank ≤ r) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (dim : B → Fin 3 → ℕ),
      (∀ b : B, dim b 0 ≤ max 1 (8 * r) ∧ dim b 1 ≤ max 1 (12 * r) ∧ dim b 2 ≤ max 1 (8 * r)) ∧
      ∃ (C₀ : Matrix (Σ b : B, Fin (dim b 0)) V₀ K) (C₀Inv : Matrix V₀ (Σ b : B, Fin (dim b 0)) K)
        (C₁ : Matrix (Σ b : B, Fin (dim b 1)) V₁ K) (C₁Inv : Matrix V₁ (Σ b : B, Fin (dim b 1)) K)
        (C₂ : Matrix (Σ b : B, Fin (dim b 2)) V₂ K) (C₂Inv : Matrix V₂ (Σ b : B, Fin (dim b 2)) K),
        C₀ * C₀Inv = 1 ∧ C₀Inv * C₀ = 1 ∧
        C₁ * C₁Inv = 1 ∧ C₁Inv * C₁ = 1 ∧
        C₂ * C₂Inv = 1 ∧ C₂Inv * C₂ = 1 ∧
        (∀ (b₁ b₀ : B) (i₁ : Fin (dim b₁ 1)) (i₀ : Fin (dim b₀ 0)), b₁ ≠ b₀ →
          (C₁ * A₀ * C₀Inv) ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0 ∧
          (C₁ * A₁ * C₀Inv) ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0) ∧
        (∀ (b₂ b₁ : B) (i₂ : Fin (dim b₂ 2)) (i₁ : Fin (dim b₁ 1)), b₂ ≠ b₁ →
          (C₂ * B₀ * C₁Inv) ⟨b₂, i₂⟩ ⟨b₁, i₁⟩ = 0 ∧
          (C₂ * B₁ * C₁Inv) ⟨b₂, i₂⟩ ⟨b₁, i₁⟩ = 0) := by
  let fA₀ : (V₀ → K) →ₗ[K] (V₁ → K) := A₀.mulVecLin
  let fB₀ : (V₁ → K) →ₗ[K] (V₂ → K) := B₀.mulVecLin
  let dA : (V₀ → K) →ₗ[K] (V₁ → K) := (A₁ - A₀).mulVecLin
  let dB : (V₁ → K) →ₗ[K] (V₂ → K) := (B₁ - B₀).mulVecLin
  have hdARk : Module.finrank K (LinearMap.range dA) ≤ r := hRkA
  have hdBRk : Module.finrank K (LinearMap.range dB) ≤ r := hRkB
  -- Step 1: Adapted middle-layer decomposition `V₁ = M₀₁ ⊕ M₀₁₂ ⊕ M₁₁ ⊕ M₁₂`
  let ImA : Submodule K (V₁ → K) := LinearMap.range fA₀
  let KerB : Submodule K (V₁ → K) := LinearMap.ker fB₀
  let M₀₁ : Submodule K (V₁ → K) := ImA ⊓ KerB
  rcases Submodule.exists_isCompl (M₀₁.comap ImA.subtype) with ⟨M₀₁₂', hM012'⟩
  let M₀₁₂ : Submodule K (V₁ → K) := M₀₁₂'.map ImA.subtype
  have hM012_le_ImA : M₀₁₂ ≤ ImA := by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hDisj_01_012 : Disjoint M₀₁ M₀₁₂ := by
    rw [Submodule.disjoint_def]; rintro x hx01 ⟨⟨y, hyIm⟩, hy', rfl⟩
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hM012'.disjoint ⟨y, hyIm⟩ hx01 hy')
  have hSup_ImA : M₀₁ ⊔ M₀₁₂ = ImA := by
    apply le_antisymm (sup_le inf_le_left hM012_le_ImA)
    intro x hxIm
    have hMem : (⟨x, hxIm⟩ : ImA) ∈ M₀₁.comap ImA.subtype ⊔ M₀₁₂' := by rw [hM012'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hMem with ⟨a, ha, b, hb, hab⟩
    have hEq : x = a.1 + b.1 := (congrArg Subtype.val hab).symm
    rw [hEq]; exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  rcases Submodule.exists_isCompl (M₀₁.comap KerB.subtype) with ⟨M₁₁', hM11'⟩
  let M₁₁ : Submodule K (V₁ → K) := M₁₁'.map KerB.subtype
  have hM11_le_KerB : M₁₁ ≤ KerB := by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hDisj_ImA_11 : Disjoint ImA M₁₁ := by
    rw [Submodule.disjoint_def]; rintro x hxIm ⟨⟨y, hyK⟩, hy', rfl⟩
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hM11'.disjoint ⟨y, hyK⟩ ⟨hxIm, hyK⟩ hy')
  have hSup_ImA_11 : ImA ⊔ M₁₁ = ImA ⊔ KerB := by
    apply le_antisymm (sup_le le_sup_left (hM11_le_KerB.trans le_sup_right))
    refine sup_le le_sup_left fun x hxK => ?_
    have hMem : (⟨x, hxK⟩ : KerB) ∈ M₀₁.comap KerB.subtype ⊔ M₁₁' := by rw [hM11'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hMem with ⟨a, ha, b, hb, hab⟩
    have hEq : x = a.1 + b.1 := (congrArg Subtype.val hab).symm
    rw [hEq]; exact Submodule.add_mem_sup ha.1 ⟨b, hb, rfl⟩
  rcases Submodule.exists_isCompl (ImA ⊔ KerB) with ⟨M₁₂, hM12⟩
  -- `e1 : (V₁ → K) ≃ₗ[K] M₀₁ × M₀₁₂ × M₁₁ × M₁₂`
  let fE1 : (M₀₁ × M₀₁₂ × M₁₁ × M₁₂) →ₗ[K] (V₁ → K) :=
    { toFun := fun q => q.1.1 + q.2.1.1 + q.2.2.1.1 + q.2.2.2.1
      map_add' := fun p q => by dsimp; abel
      map_smul' := fun c p => by dsimp; simp [smul_add] }
  have hfE1Bij : Function.Bijective fE1 := by
    constructor
    · intro p q hpq
      have h0 : (p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1) + (p.2.2.1.1 - q.2.2.1.1) + (p.2.2.2.1 - q.2.2.2.1) = 0 := by
        have h1 : fE1 p - fE1 q = 0 := sub_eq_zero.mpr hpq
        dsimp [fE1] at h1; rw [← h1]; abel
      have hL : (p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1) + (p.2.2.1.1 - q.2.2.1.1) ∈ ImA ⊔ KerB := by
        rw [← hSup_ImA_11]
        exact Submodule.add_mem_sup (Submodule.add_mem _ (Submodule.sub_mem _ p.1.2 q.1.2).1
          (hM012_le_ImA (Submodule.sub_mem _ p.2.1.2 q.2.1.2))) (Submodule.sub_mem _ p.2.2.1.2 q.2.2.1.2)
      have h12 : p.2.2.2.1 - q.2.2.2.1 = 0 := by
        have hNeg : p.2.2.2.1 - q.2.2.2.1 = -((p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1) + (p.2.2.1.1 - q.2.2.1.1)) := eq_neg_of_add_eq_zero_right h0
        exact Submodule.disjoint_def.mp hM12.disjoint _ (hNeg.symm ▸ Submodule.neg_mem _ hL) (Submodule.sub_mem _ p.2.2.2.2 q.2.2.2.2)
      rw [h12, add_zero] at h0
      have h11 : p.2.2.1.1 - q.2.2.1.1 = 0 := by
        have hNeg : p.2.2.1.1 - q.2.2.1.1 = -((p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1)) := eq_neg_of_add_eq_zero_right h0
        exact Submodule.disjoint_def.mp hDisj_ImA_11 _
          (hNeg.symm ▸ Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ p.1.2 q.1.2).1 (hM012_le_ImA (Submodule.sub_mem _ p.2.1.2 q.2.1.2))))
          (Submodule.sub_mem _ p.2.2.1.2 q.2.2.1.2)
      rw [h11, add_zero] at h0
      have h012 : p.2.1.1 - q.2.1.1 = 0 := by
        have hNeg : p.2.1.1 - q.2.1.1 = -(p.1.1 - q.1.1) := eq_neg_of_add_eq_zero_right h0
        exact Submodule.disjoint_def.mp hDisj_01_012 _ (hNeg.symm ▸ Submodule.neg_mem _ (Submodule.sub_mem _ p.1.2 q.1.2)) (Submodule.sub_mem _ p.2.1.2 q.2.1.2)
      rw [h012, add_zero] at h0
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0)) (Prod.ext (Subtype.ext (sub_eq_zero.mp h012))
        (Prod.ext (Subtype.ext (sub_eq_zero.mp h11)) (Subtype.ext (sub_eq_zero.mp h12))))
    · intro v
      have hv1 : v ∈ (ImA ⊔ KerB) ⊔ M₁₂ := by rw [hM12.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv1 with ⟨u, hu, x12, hx12, rfl⟩
      rw [← hSup_ImA_11] at hu
      rcases Submodule.mem_sup.mp hu with ⟨a, ha, x11, hx11, rfl⟩
      rw [← hSup_ImA] at ha
      rcases Submodule.mem_sup.mp ha with ⟨x01, hx01, x012, hx012, rfl⟩
      exact ⟨(⟨x01, hx01⟩, ⟨x012, hx012⟩, ⟨x11, hx11⟩, ⟨x12, hx12⟩), rfl⟩
  let e1 : (V₁ → K) ≃ₗ[K] (M₀₁ × M₀₁₂ × M₁₁ × M₁₂) := (LinearEquiv.ofBijective fE1 hfE1Bij).symm
  -- Step 2: Pull back `ImA = M₀₁ ⊕ M₀₁₂` to `V₀ = M₀₀ ⊕ M₀₁ ⊕ M₀₁₂`
  let M₀₀ : Submodule K (V₀ → K) := LinearMap.ker fA₀
  rcases Submodule.exists_isCompl M₀₀ with ⟨S₀, hS0⟩
  let fResA : S₀ →ₗ[K] ImA :=
    { toFun := fun x => ⟨fA₀ x.1, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add fA₀ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul fA₀ c x.1) }
  have hfResABij : Function.Bijective fResA := by
    constructor
    · intro x y hxy
      have h0 : fA₀ (x.1 - y.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
      exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hS0.disjoint _ h0 (Submodule.sub_mem _ x.2 y.2)))
    · rintro ⟨_, ⟨v, rfl⟩⟩
      let ev := (Submodule.prodEquivOfIsCompl M₀₀ S₀ hS0).symm v
      refine ⟨ev.2, Subtype.ext ?_⟩
      have hv : v = ev.1.1 + ev.2.1 := by simpa [ev] using ((Submodule.prodEquivOfIsCompl M₀₀ S₀ hS0).apply_symm_apply v).symm
      dsimp only [fResA]
      conv_rhs => rw [hv]
      rw [map_add, ev.1.2, zero_add]; rfl
  let eA₀ : S₀ ≃ₗ[K] ImA := LinearEquiv.ofBijective fResA hfResABij
  let fImA : (M₀₁ × M₀₁₂) →ₗ[K] ImA :=
    { toFun := fun q => ⟨q.1.1 + q.2.1, Submodule.add_mem _ q.1.2.1 (hM012_le_ImA q.2.2)⟩
      map_add' := fun p q => Subtype.ext (by dsimp; abel)
      map_smul' := fun c p => Subtype.ext (by dsimp; simp [smul_add]) }
  have hfImABij : Function.Bijective fImA := by
    constructor
    · intro p q hpq
      have h0 : (p.1.1 - q.1.1) + (p.2.1 - q.2.1) = 0 := by
        have h1 := congrArg Subtype.val hpq; dsimp [fImA] at h1
        have h2 : (p.1.1 + p.2.1) - (q.1.1 + q.2.1) = 0 := sub_eq_zero.mpr h1
        rw [← h2]; abel
      have h012 : p.2.1 - q.2.1 = 0 := by
        have hNeg : p.2.1 - q.2.1 = -(p.1.1 - q.1.1) := eq_neg_of_add_eq_zero_right h0
        exact Submodule.disjoint_def.mp hDisj_01_012 _ (hNeg.symm ▸ Submodule.neg_mem _ (Submodule.sub_mem _ p.1.2 q.1.2)) (Submodule.sub_mem _ p.2.2 q.2.2)
      rw [h012, add_zero] at h0
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0)) (Subtype.ext (sub_eq_zero.mp h012))
    · rintro ⟨x, hx⟩; rw [← hSup_ImA] at hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  let eImA : (M₀₁ × M₀₁₂) ≃ₗ[K] ImA := LinearEquiv.ofBijective fImA hfImABij
  let e0 : (V₀ → K) ≃ₗ[K] (M₀₀ × M₀₁ × M₀₁₂) :=
    (Submodule.prodEquivOfIsCompl M₀₀ S₀ hS0).symm.trans
      (LinearEquiv.prodCongr (LinearEquiv.refl K M₀₀) (eA₀.trans eImA.symm))
  have hA0_act : ∀ x₀₀ : M₀₀, ∀ x₀₁ : M₀₁, ∀ x₀₁₂ : M₀₁₂,
      e1 (fA₀ (e0.symm (x₀₀, x₀₁, x₀₁₂))) = (x₀₁, x₀₁₂, 0, 0) := fun x₀₀ x₀₁ x₀₁₂ => by
    apply e1.symm.injective; rw [e1.symm_apply_apply]
    change fA₀ (x₀₀.1 + (eA₀.symm (eImA (x₀₁, x₀₁₂))).1) = x₀₁.1 + x₀₁₂.1 + 0 + 0
    rw [map_add, x₀₀.2, zero_add, add_zero, add_zero]
    have hEq := congrArg Subtype.val (eA₀.apply_symm_apply (eImA (x₀₁, x₀₁₂)))
    exact hEq
  -- Step 3: Push `M₀₁₂ ⊕ M₁₂` forward to `V₂ = M₀₁₂ ⊕ M₁₂ ⊕ M₂₂`
  rcases Submodule.exists_isCompl (LinearMap.range fB₀) with ⟨M₂₂, hM22⟩
  let fE2 : (M₀₁₂ × M₁₂ × M₂₂) →ₗ[K] (V₂ → K) :=
    { toFun := fun q => fB₀ q.1.1 + fB₀ q.2.1.1 + q.2.2.1
      map_add' := fun p q => by dsimp; rw [map_add, map_add]; abel
      map_smul' := fun c p => by dsimp; rw [map_smul, map_smul]; simp [smul_add] }
  have hfE2Bij : Function.Bijective fE2 := by
    constructor
    · intro p q hpq
      have h0 : fB₀ ((p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1)) + (p.2.2.1 - q.2.2.1) = 0 := by
        have h1 : fE2 p - fE2 q = 0 := sub_eq_zero.mpr hpq
        dsimp [fE2] at h1; rw [map_add, map_sub, map_sub, ← h1]; abel
      have h22 : p.2.2.1 - q.2.2.1 = 0 := by
        have hNeg : p.2.2.1 - q.2.2.1 = -fB₀ ((p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1)) := eq_neg_of_add_eq_zero_right h0
        exact Submodule.disjoint_def.mp hM22.disjoint _
          (hNeg.symm ▸ Submodule.neg_mem _ ⟨_, rfl⟩) (Submodule.sub_mem _ p.2.2.2 q.2.2.2)
      rw [h22, add_zero] at h0
      have hKer : (p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1) ∈ KerB := h0
      have h12 : p.2.1.1 - q.2.1.1 = 0 := by
        have hIn : p.2.1.1 - q.2.1.1 ∈ ImA ⊔ KerB := by
          have hSub : ((p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1)) - (p.1.1 - q.1.1) ∈ ImA ⊔ KerB :=
            Submodule.sub_mem _ (Submodule.mem_sup_right hKer)
              (Submodule.mem_sup_left (hM012_le_ImA (Submodule.sub_mem _ p.1.2 q.1.2)))
          simpa using hSub
        exact Submodule.disjoint_def.mp hM12.disjoint _ hIn (Submodule.sub_mem _ p.2.1.2 q.2.1.2)
      rw [h12, add_zero] at hKer
      have h012 : p.1.1 - q.1.1 = 0 :=
        Submodule.disjoint_def.mp hDisj_01_012 _ ⟨hM012_le_ImA (Submodule.sub_mem _ p.1.2 q.1.2), hKer⟩
          (Submodule.sub_mem _ p.1.2 q.1.2)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h012))
        (Prod.ext (Subtype.ext (sub_eq_zero.mp h12)) (Subtype.ext (sub_eq_zero.mp h22)))
    · intro z
      have hz : z ∈ LinearMap.range fB₀ ⊔ M₂₂ := by rw [hM22.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hz with ⟨_, ⟨v, rfl⟩, x22, hx22, rfl⟩
      let q := e1 v
      have hv : v = q.1.1 + q.2.1.1 + q.2.2.1.1 + q.2.2.2.1 := (e1.symm_apply_apply v).symm
      refine ⟨(q.2.1, q.2.2.2, ⟨x22, hx22⟩), ?_⟩
      dsimp [fE2]; conv_rhs => rw [hv]
      rw [map_add, map_add, map_add, show fB₀ q.1.1 = 0 from q.1.2.2,
          show fB₀ q.2.2.1.1 = 0 from hM11_le_KerB q.2.2.1.2, zero_add, add_zero]
  let e2 : (V₂ → K) ≃ₗ[K] (M₀₁₂ × M₁₂ × M₂₂) := (LinearEquiv.ofBijective fE2 hfE2Bij).symm
  have hB0_act : ∀ x₀₁ : M₀₁, ∀ x₀₁₂ : M₀₁₂, ∀ x₁₁ : M₁₁, ∀ x₁₂ : M₁₂,
      e2 (fB₀ (e1.symm (x₀₁, x₀₁₂, x₁₁, x₁₂))) = (x₀₁₂, x₁₂, 0) := fun x₀₁ x₀₁₂ x₁₁ x₁₂ => by
    apply e2.symm.injective; rw [e2.symm_apply_apply]
    change fB₀ (x₀₁.1 + x₀₁₂.1 + x₁₁.1 + x₁₂.1) = fB₀ x₀₁₂.1 + fB₀ x₁₂.1 + 0
    rw [map_add, map_add, map_add, show fB₀ x₀₁.1 = 0 from x₀₁.2.2,
        show fB₀ x₁₁.1 = 0 from hM11_le_KerB x₁₁.2, zero_add, add_zero, add_zero]
  -- Step 4: Coordinate projections and inclusions for the 6 multiplicity spaces
  let i0_00 : M₀₀ →ₗ[K] (V₀ → K) := e0.symm.toLinearMap.comp (LinearMap.inl K M₀₀ (M₀₁ × M₀₁₂))
  let i0_01 : M₀₁ →ₗ[K] (V₀ → K) := e0.symm.toLinearMap.comp ((LinearMap.inr K M₀₀ (M₀₁ × M₀₁₂)).comp (LinearMap.inl K M₀₁ M₀₁₂))
  let i0_012 : M₀₁₂ →ₗ[K] (V₀ → K) := e0.symm.toLinearMap.comp ((LinearMap.inr K M₀₀ (M₀₁ × M₀₁₂)).comp (LinearMap.inr K M₀₁ M₀₁₂))
  let i1_01 : M₀₁ →ₗ[K] (V₁ → K) := M₀₁.subtype
  let i1_012 : M₀₁₂ →ₗ[K] (V₁ → K) := M₀₁₂.subtype
  let i1_11 : M₁₁ →ₗ[K] (V₁ → K) := M₁₁.subtype
  let i1_12 : M₁₂ →ₗ[K] (V₁ → K) := M₁₂.subtype
  let p1_01 : (V₁ → K) →ₗ[K] M₀₁ := (LinearMap.fst K M₀₁ _).comp e1.toLinearMap
  let p1_012 : (V₁ → K) →ₗ[K] M₀₁₂ := ((LinearMap.fst K M₀₁₂ _).comp (LinearMap.snd K M₀₁ _)).comp e1.toLinearMap
  let p1_11 : (V₁ → K) →ₗ[K] M₁₁ := ((LinearMap.fst K M₁₁ M₁₂).comp ((LinearMap.snd K M₀₁₂ _).comp (LinearMap.snd K M₀₁ _))).comp e1.toLinearMap
  let p1_12 : (V₁ → K) →ₗ[K] M₁₂ := ((LinearMap.snd K M₁₁ M₁₂).comp ((LinearMap.snd K M₀₁₂ _).comp (LinearMap.snd K M₀₁ _))).comp e1.toLinearMap
  let p2_012 : (V₂ → K) →ₗ[K] M₀₁₂ := (LinearMap.fst K M₀₁₂ _).comp e2.toLinearMap
  let p2_12 : (V₂ → K) →ₗ[K] M₁₂ := ((LinearMap.fst K M₁₂ M₂₂).comp (LinearMap.snd K M₀₁₂ _)).comp e2.toLinearMap
  let p2_22 : (V₂ → K) →ₗ[K] M₂₂ := ((LinearMap.snd K M₁₂ M₂₂).comp (LinearMap.snd K M₀₁₂ _)).comp e2.toLinearMap
  -- Step 5: Protected splits of all 6 multiplicity spaces (`1, 3, 4, 2, 3, 1` × `r`)
  rcases protected_split_of_subspace_and_kernel (⊥ : Submodule K M₀₀) (LinearMap.ker (dA.comp i0_00))
      (a := 0) (b := r) (by simp) (finrank_le_ker_add _ ((finrank_range_comp_le_right dA i0_00).trans hdARk)) with
    ⟨P₀₀, T₀₀, hPT₀₀, _, hTK₀₀, hDimP₀₀⟩
  rcases protected_split_of_subspace_and_kernel (LinearMap.range (p1_01.comp dA))
      (LinearMap.ker (dA.comp i0_01) ⊓ LinearMap.ker (dB.comp i1_01))
      (a := r) (b := r + r) ((finrank_range_comp_le_left p1_01 dA).trans hdARk)
      (finrank_le_inf_add _ _ (finrank_le_ker_add _ ((finrank_range_comp_le_right dA i0_01).trans hdARk))
        (finrank_le_ker_add _ ((finrank_range_comp_le_right dB i1_01).trans hdBRk))) with
    ⟨P₀₁, T₀₁, hPT₀₁, hVP₀₁, hTK₀₁, hDimP₀₁⟩
  rcases protected_split_of_subspace_and_kernel
      (LinearMap.range (p1_012.comp dA) ⊔ LinearMap.range (p2_012.comp dB))
      (LinearMap.ker (dA.comp i0_012) ⊓ LinearMap.ker (dB.comp i1_012))
      (a := r + r) (b := r + r)
      (finrank_sup_le_add _ _ ((finrank_range_comp_le_left p1_012 dA).trans hdARk) ((finrank_range_comp_le_left p2_012 dB).trans hdBRk))
      (finrank_le_inf_add _ _ (finrank_le_ker_add _ ((finrank_range_comp_le_right dA i0_012).trans hdARk))
        (finrank_le_ker_add _ ((finrank_range_comp_le_right dB i1_012).trans hdBRk))) with
    ⟨P₀₁₂, T₀₁₂, hPT₀₁₂, hVP₀₁₂, hTK₀₁₂, hDimP₀₁₂⟩
  rcases protected_split_of_subspace_and_kernel (LinearMap.range (p1_11.comp dA)) (LinearMap.ker (dB.comp i1_11))
      (a := r) (b := r) ((finrank_range_comp_le_left p1_11 dA).trans hdARk)
      (finrank_le_ker_add _ ((finrank_range_comp_le_right dB i1_11).trans hdBRk)) with
    ⟨P₁₁, T₁₁, hPT₁₁, hVP₁₁, hTK₁₁, hDimP₁₁⟩
  rcases protected_split_of_subspace_and_kernel
      (LinearMap.range (p1_12.comp dA) ⊔ LinearMap.range (p2_12.comp dB)) (LinearMap.ker (dB.comp i1_12))
      (a := r + r) (b := r)
      (finrank_sup_le_add _ _ ((finrank_range_comp_le_left p1_12 dA).trans hdARk) ((finrank_range_comp_le_left p2_12 dB).trans hdBRk))
      (finrank_le_ker_add _ ((finrank_range_comp_le_right dB i1_12).trans hdBRk)) with
    ⟨P₁₂, T₁₂, hPT₁₂, hVP₁₂, hTK₁₂, hDimP₁₂⟩
  rcases protected_split_of_subspace_and_kernel (LinearMap.range (p2_22.comp dB)) (⊤ : Submodule K M₂₂)
      (a := r) (b := 0) ((finrank_range_comp_le_left p2_22 dB).trans hdBRk) (by simp) with
    ⟨P₂₂, T₂₂, hPT₂₂, hVP₂₂, _, hDimP₂₂⟩
  -- Step 6: Block index type `B` and layer dimensions (`8r, 12r, 8r`)
  let p00 := Module.finrank K P₀₀; let t00 := Module.finrank K T₀₀
  let p01 := Module.finrank K P₀₁; let t01 := Module.finrank K T₀₁
  let p012 := Module.finrank K P₀₁₂; let t012 := Module.finrank K T₀₁₂
  let p11 := Module.finrank K P₁₁; let t11 := Module.finrank K T₁₁
  let p12 := Module.finrank K P₁₂; let t12 := Module.finrank K T₁₂
  let p22 := Module.finrank K P₂₂; let t22 := Module.finrank K T₂₂
  let B : Type := Unit ⊕ Fin t00 ⊕ Fin t01 ⊕ Fin t012 ⊕ Fin t11 ⊕ Fin t12 ⊕ Fin t22
  let dim : B → Fin 3 → ℕ := fun b j =>
    match b, j with
    | .inl (), ⟨0, _⟩ => p00 + (p01 + p012)
    | .inl (), ⟨1, _⟩ => p01 + (p012 + (p11 + p12))
    | .inl (), ⟨2, _⟩ => p012 + (p12 + p22)
    | .inr (.inl _), ⟨0, _⟩ => 1
    | .inr (.inl _), ⟨1, _⟩ => 0
    | .inr (.inl _), ⟨2, _⟩ => 0
    | .inr (.inr (.inl _)), ⟨0, _⟩ => 1
    | .inr (.inr (.inl _)), ⟨1, _⟩ => 1
    | .inr (.inr (.inl _)), ⟨2, _⟩ => 0
    | .inr (.inr (.inr (.inl _))), ⟨0, _⟩ => 1
    | .inr (.inr (.inr (.inl _))), ⟨1, _⟩ => 1
    | .inr (.inr (.inr (.inl _))), ⟨2, _⟩ => 1
    | .inr (.inr (.inr (.inr (.inl _)))), ⟨0, _⟩ => 0
    | .inr (.inr (.inr (.inr (.inl _)))), ⟨1, _⟩ => 1
    | .inr (.inr (.inr (.inr (.inl _)))), ⟨2, _⟩ => 0
    | .inr (.inr (.inr (.inr (.inr (.inl _))))), ⟨0, _⟩ => 0
    | .inr (.inr (.inr (.inr (.inr (.inl _))))), ⟨1, _⟩ => 1
    | .inr (.inr (.inr (.inr (.inr (.inl _))))), ⟨2, _⟩ => 1
    | .inr (.inr (.inr (.inr (.inr (.inr _))))), ⟨0, _⟩ => 0
    | .inr (.inr (.inr (.inr (.inr (.inr _))))), ⟨1, _⟩ => 0
    | .inr (.inr (.inr (.inr (.inr (.inr _))))), ⟨2, _⟩ => 1
  have hDimCap : ∀ b : B, dim b 0 ≤ max 1 (8 * r) ∧ dim b 1 ≤ max 1 (12 * r) ∧ dim b 2 ≤ max 1 (8 * r) := fun b => by
    rcases b with ⟨⟩ | _ | _ | _ | _ | _ | _
    · exact ⟨by dsimp [dim, p00, p01, p012]; omega,
             by dsimp [dim, p01, p012, p11, p12]; omega,
             by dsimp [dim, p012, p12, p22]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega, by dsimp [dim]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega, by dsimp [dim]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega, by dsimp [dim]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega, by dsimp [dim]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega, by dsimp [dim]; omega⟩
    · exact ⟨by dsimp [dim]; omega, by dsimp [dim]; omega, by dsimp [dim]; omega⟩
  let s00 := splitCoordEquiv hPT₀₀; let s01 := splitCoordEquiv hPT₀₁; let s012 := splitCoordEquiv hPT₀₁₂
  let s11 := splitCoordEquiv hPT₁₁; let s12 := splitCoordEquiv hPT₁₂; let s22 := splitCoordEquiv hPT₂₂
  let W₀ := Σ b : B, Fin (dim b 0)
  let W₁ := Σ b : B, Fin (dim b 1)
  let W₂ := Σ b : B, Fin (dim b 2)
  -- Wire 0 packing: `(P₀₀ × T₀₀) × (P₀₁ × T₀₁) × (P₀₁₂ × T₀₁₂) ≃ₗ[K] (W₀ → K)`
  let eP0 : ((Fin p00 → K) × (Fin p01 → K) × (Fin p012 → K)) ≃ₗ[K] (Fin (p00 + (p01 + p012)) → K) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl K _) (prodFinEquiv p01 p012)).trans (prodFinEquiv p00 (p01 + p012))
  let pack0 : (((Fin p00 → K) × (Fin t00 → K)) × ((Fin p01 → K) × (Fin t01 → K)) × ((Fin p012 → K) × (Fin t012 → K))) ≃ₗ[K] (W₀ → K) :=
    { toFun := fun q w =>
        match w with
        | ⟨.inl (), i⟩ => eP0 (q.1.1, q.2.1.1, q.2.2.1) i
        | ⟨.inr (.inl k), _⟩ => q.1.2 k
        | ⟨.inr (.inr (.inl k)), _⟩ => q.2.1.2 k
        | ⟨.inr (.inr (.inr (.inl k))), _⟩ => q.2.2.2 k
        | ⟨.inr (.inr (.inr (.inr (.inl _)))), i⟩ => Fin.elim0 i
        | ⟨.inr (.inr (.inr (.inr (.inr (.inl _))))), i⟩ => Fin.elim0 i
        | ⟨.inr (.inr (.inr (.inr (.inr (.inr _))))), i⟩ => Fin.elim0 i
      invFun := fun f =>
        let rp := eP0.symm (fun i => f ⟨.inl (), i⟩)
        ((rp.1, fun k => f ⟨.inr (.inl k), ⟨0, Nat.zero_lt_one⟩⟩),
         (rp.2.1, fun k => f ⟨.inr (.inr (.inl k)), ⟨0, Nat.zero_lt_one⟩⟩),
         (rp.2.2, fun k => f ⟨.inr (.inr (.inr (.inl k))), ⟨0, Nat.zero_lt_one⟩⟩))
      left_inv := fun ⟨⟨q11, q12⟩, ⟨q21, q22⟩, ⟨q31, q32⟩⟩ => by
        have hP := eP0.symm_apply_apply (q11, q21, q31)
        have h1 := congrArg Prod.fst hP; have h2 := congrArg (fun x => x.2.1) hP; have h3 := congrArg (fun x => x.2.2) hP
        exact Prod.ext (Prod.ext h1 rfl) (Prod.ext (Prod.ext h2 rfl) (Prod.ext h3 rfl))
      right_inv := fun f => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (eP0.apply_symm_apply (fun j => f ⟨.inl (), j⟩)) idx
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
      map_add' := fun q₁ q₂ => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (map_add eP0 (q₁.1.1, q₁.2.1.1, q₁.2.2.1) (q₂.1.1, q₂.2.1.1, q₂.2.2.1)) idx
        · rfl
        · rfl
        · rfl
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
      map_smul' := fun c q => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (map_smul eP0 c (q.1.1, q.2.1.1, q.2.2.1)) idx
        · rfl
        · rfl
        · rfl
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
    }
  -- Wire 1 packing: `(P₀₁ × T₀₁) × (P₀₁₂ × T₀₁₂) × (P₁₁ × T₁₁) × (P₁₂ × T₁₂) ≃ₗ[K] (W₁ → K)`
  let eP1 : ((Fin p01 → K) × (Fin p012 → K) × (Fin p11 → K) × (Fin p12 → K)) ≃ₗ[K] (Fin (p01 + (p012 + (p11 + p12))) → K) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl K _)
      ((LinearEquiv.prodCongr (LinearEquiv.refl K _) (prodFinEquiv p11 p12)).trans (prodFinEquiv p012 (p11 + p12)))).trans
      (prodFinEquiv p01 (p012 + (p11 + p12)))
  let pack1 : (((Fin p01 → K) × (Fin t01 → K)) × ((Fin p012 → K) × (Fin t012 → K)) × ((Fin p11 → K) × (Fin t11 → K)) × ((Fin p12 → K) × (Fin t12 → K))) ≃ₗ[K] (W₁ → K) :=
    { toFun := fun q w =>
        match w with
        | ⟨.inl (), i⟩ => eP1 (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i
        | ⟨.inr (.inl _), i⟩ => Fin.elim0 i
        | ⟨.inr (.inr (.inl k)), _⟩ => q.1.2 k
        | ⟨.inr (.inr (.inr (.inl k))), _⟩ => q.2.1.2 k
        | ⟨.inr (.inr (.inr (.inr (.inl k)))), _⟩ => q.2.2.1.2 k
        | ⟨.inr (.inr (.inr (.inr (.inr (.inl k))))), _⟩ => q.2.2.2.2 k
        | ⟨.inr (.inr (.inr (.inr (.inr (.inr _))))), i⟩ => Fin.elim0 i
      invFun := fun f =>
        let rp := eP1.symm (fun i => f ⟨.inl (), i⟩)
        ((rp.1, fun k => f ⟨.inr (.inr (.inl k)), ⟨0, Nat.zero_lt_one⟩⟩),
         (rp.2.1, fun k => f ⟨.inr (.inr (.inr (.inl k))), ⟨0, Nat.zero_lt_one⟩⟩),
         (rp.2.2.1, fun k => f ⟨.inr (.inr (.inr (.inr (.inl k)))), ⟨0, Nat.zero_lt_one⟩⟩),
         (rp.2.2.2, fun k => f ⟨.inr (.inr (.inr (.inr (.inr (.inl k))))), ⟨0, Nat.zero_lt_one⟩⟩))
      left_inv := fun ⟨⟨q11, q12⟩, ⟨q21, q22⟩, ⟨q31, q32⟩, ⟨q41, q42⟩⟩ => by
        have hP := eP1.symm_apply_apply (q11, q21, q31, q41)
        have h1 := congrArg Prod.fst hP; have h2 := congrArg (fun x => x.2.1) hP
        have h3 := congrArg (fun x => x.2.2.1) hP; have h4 := congrArg (fun x => x.2.2.2) hP
        exact Prod.ext (Prod.ext h1 rfl)
          (Prod.ext (Prod.ext h2 rfl) (Prod.ext (Prod.ext h3 rfl) (Prod.ext h4 rfl)))
      right_inv := fun f => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (eP1.apply_symm_apply (fun j => f ⟨.inl (), j⟩)) idx
        · exact Fin.elim0 idx
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · exact Fin.elim0 idx
      map_add' := fun q₁ q₂ => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (map_add eP1 (q₁.1.1, q₁.2.1.1, q₁.2.2.1.1, q₁.2.2.2.1) (q₂.1.1, q₂.2.1.1, q₂.2.2.1.1, q₂.2.2.2.1)) idx
        · exact Fin.elim0 idx
        · rfl
        · rfl
        · rfl
        · rfl
        · exact Fin.elim0 idx
      map_smul' := fun c q => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (map_smul eP1 c (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1)) idx
        · exact Fin.elim0 idx
        · rfl
        · rfl
        · rfl
        · rfl
        · exact Fin.elim0 idx
    }
  -- Wire 2 packing: `(P₀₁₂ × T₀₁₂) × (P₁₂ × T₁₂) × (P₂₂ × T₂₂) ≃ₗ[K] (W₂ → K)`
  let eP2 : ((Fin p012 → K) × (Fin p12 → K) × (Fin p22 → K)) ≃ₗ[K] (Fin (p012 + (p12 + p22)) → K) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl K _) (prodFinEquiv p12 p22)).trans (prodFinEquiv p012 (p12 + p22))
  let pack2 : (((Fin p012 → K) × (Fin t012 → K)) × ((Fin p12 → K) × (Fin t12 → K)) × ((Fin p22 → K) × (Fin t22 → K))) ≃ₗ[K] (W₂ → K) :=
    { toFun := fun q w =>
        match w with
        | ⟨.inl (), i⟩ => eP2 (q.1.1, q.2.1.1, q.2.2.1) i
        | ⟨.inr (.inl _), i⟩ => Fin.elim0 i
        | ⟨.inr (.inr (.inl _)), i⟩ => Fin.elim0 i
        | ⟨.inr (.inr (.inr (.inl k))), _⟩ => q.1.2 k
        | ⟨.inr (.inr (.inr (.inr (.inl _)))), i⟩ => Fin.elim0 i
        | ⟨.inr (.inr (.inr (.inr (.inr (.inl k))))), _⟩ => q.2.1.2 k
        | ⟨.inr (.inr (.inr (.inr (.inr (.inr k))))), _⟩ => q.2.2.2 k
      invFun := fun f =>
        let rp := eP2.symm (fun i => f ⟨.inl (), i⟩)
        ((rp.1, fun k => f ⟨.inr (.inr (.inr (.inl k))), ⟨0, Nat.zero_lt_one⟩⟩),
         (rp.2.1, fun k => f ⟨.inr (.inr (.inr (.inr (.inr (.inl k))))), ⟨0, Nat.zero_lt_one⟩⟩),
         (rp.2.2, fun k => f ⟨.inr (.inr (.inr (.inr (.inr (.inr k))))), ⟨0, Nat.zero_lt_one⟩⟩))
      left_inv := fun ⟨⟨q11, q12⟩, ⟨q21, q22⟩, ⟨q31, q32⟩⟩ => by
        have hP := eP2.symm_apply_apply (q11, q21, q31)
        have h1 := congrArg Prod.fst hP; have h2 := congrArg (fun x => x.2.1) hP; have h3 := congrArg (fun x => x.2.2) hP
        exact Prod.ext (Prod.ext h1 rfl) (Prod.ext (Prod.ext h2 rfl) (Prod.ext h3 rfl))
      right_inv := fun f => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (eP2.apply_symm_apply (fun j => f ⟨.inl (), j⟩)) idx
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · exact Fin.elim0 idx
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
        · dsimp only; exact congrArg f (Sigma.ext rfl (heq_of_eq (Fin.eq_zero idx).symm))
      map_add' := fun q₁ q₂ => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (map_add eP2 (q₁.1.1, q₁.2.1.1, q₁.2.2.1) (q₂.1.1, q₂.2.1.1, q₂.2.2.1)) idx
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
        · rfl
        · exact Fin.elim0 idx
        · rfl
        · rfl
      map_smul' := fun c q => funext fun w => by
        rcases w with ⟨⟨⟩ | k | k | k | k | k | k, idx⟩
        · exact congrFun (map_smul eP2 c (q.1.1, q.2.1.1, q.2.2.1)) idx
        · exact Fin.elim0 idx
        · exact Fin.elim0 idx
        · rfl
        · exact Fin.elim0 idx
        · rfl
        · rfl
    }
  let φ₀ : (V₀ → K) ≃ₗ[K] (W₀ → K) := e0.trans ((LinearEquiv.prodCongr s00 (LinearEquiv.prodCongr s01 s012)).trans pack0)
  let φ₁ : (V₁ → K) ≃ₗ[K] (W₁ → K) := e1.trans ((LinearEquiv.prodCongr s01 (LinearEquiv.prodCongr s012 (LinearEquiv.prodCongr s11 s12))).trans pack1)
  let φ₂ : (V₂ → K) ≃ₗ[K] (W₂ → K) := e2.trans ((LinearEquiv.prodCongr s012 (LinearEquiv.prodCongr s12 s22)).trans pack2)
  refine ⟨B, inferInstance, inferInstance, dim, hDimCap,
    linEquivToMat φ₀, linEquivToMat φ₀.symm, linEquivToMat φ₁, linEquivToMat φ₁.symm,
    linEquivToMat φ₂, linEquivToMat φ₂.symm,
    linEquivToMat_mul_symm φ₀, linEquivToMat_symm_mul φ₀,
    linEquivToMat_mul_symm φ₁, linEquivToMat_symm_mul φ₁,
    linEquivToMat_mul_symm φ₂, linEquivToMat_symm_mul φ₂, fun b₁ b₀ i₁ i₀ hNe => ?_, fun b₂ b₁ i₂ i₁ hNe => ?_⟩
  · -- Block-diagonality of `A₀` and `A₁ = A₀ + dA`
    have hA0 : (linEquivToMat φ₁ * A₀ * linEquivToMat φ₀.symm) ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0 := by
      rw [linEquivToMat_conj_apply]
      let u0 : W₀ → K := Pi.single ⟨b₀, i₀⟩ (1 : K)
      let q := pack0.symm u0
      let yA := e1 (fA₀ (e0.symm (s00.symm q.1, s01.symm q.2.1, s012.symm q.2.2)))
      have hyA : yA = (s01.symm q.2.1, s012.symm q.2.2, 0, 0) := hA0_act _ _ _
      change pack1 (s01 yA.1, s012 yA.2.1, s11 yA.2.2.1, s12 yA.2.2.2) ⟨b₁, i₁⟩ = 0
      rw [hyA, s01.apply_symm_apply, s012.apply_symm_apply, map_zero, map_zero]
      rcases b₀ with ⟨⟩ | b₀'
      · have h21 : q.2.1.2 = 0 := funext fun k => by
          dsimp only [q, pack0, u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
        have h22 : q.2.2.2 = 0 := funext fun k => by
          dsimp only [q, pack0, u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
        rcases b₁ with ⟨⟩ | k₁ | k₁ | k₁ | k₁ | k₁ | k₁
        · exact absurd rfl hNe
        · exact Fin.elim0 i₁
        · exact congrFun h21 k₁
        · exact congrFun h22 k₁
        · rfl
        · rfl
        · exact Fin.elim0 i₁
      · have hZ : (fun i => u0 ⟨.inl (), i⟩) = 0 := funext fun i => by
          dsimp only [u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
        have hRp : eP0.symm (fun i => u0 ⟨.inl (), i⟩) = (0, 0, 0) :=
          eP0.symm_apply_eq.mpr (by rw [show ((0 : Fin p00 → K), (0 : Fin p01 → K), (0 : Fin p012 → K)) = 0 from rfl, map_zero]; exact hZ)
        have hP01 : q.2.1.1 = 0 := congrArg (fun x => x.2.1) hRp
        have hP012 : q.2.2.1 = 0 := congrArg (fun x => x.2.2) hRp
        rcases b₁ with ⟨⟩ | k₁ | k₁ | k₁ | k₁ | k₁ | k₁
        · change eP1 (q.2.1.1, q.2.2.1, 0, 0) i₁ = 0
          rw [hP01, hP012, show ((0 : Fin p01 → K), (0 : Fin p012 → K), (0 : Fin p11 → K), (0 : Fin p12 → K)) = 0 from rfl, map_zero]; rfl
        · exact Fin.elim0 i₁
        · change u0 ⟨.inr (.inr (.inl k₁)), ⟨0, Nat.zero_lt_one⟩⟩ = 0
          exact Pi.single_eq_of_ne (fun h => hNe (Sigma.mk.inj h).1) _
        · change u0 ⟨.inr (.inr (.inr (.inl k₁))), ⟨0, Nat.zero_lt_one⟩⟩ = 0
          exact Pi.single_eq_of_ne (fun h => hNe (Sigma.mk.inj h).1) _
        · rfl
        · rfl
        · exact Fin.elim0 i₁
    have hdA_zero : (linEquivToMat φ₁ * (A₁ - A₀) * linEquivToMat φ₀.symm) ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0 := by
      rw [linEquivToMat_conj_apply]
      let u0 : W₀ → K := Pi.single ⟨b₀, i₀⟩ (1 : K)
      let v : V₀ → K := φ₀.symm u0
      change pack1 (s01 (p1_01 (dA v)), s012 (p1_012 (dA v)), s11 (p1_11 (dA v)), s12 (p1_12 (dA v))) ⟨b₁, i₁⟩ = 0
      rcases b₀ with ⟨⟩ | b₀'
      · have h01 := splitCoordEquiv_snd_eq_zero_of_mem hPT₀₁ (hVP₀₁ ⟨v, rfl⟩)
        have h012 := splitCoordEquiv_snd_eq_zero_of_mem hPT₀₁₂ (hVP₀₁₂ (Submodule.mem_sup_left ⟨v, rfl⟩))
        have h11 := splitCoordEquiv_snd_eq_zero_of_mem hPT₁₁ (hVP₁₁ ⟨v, rfl⟩)
        have h12 := splitCoordEquiv_snd_eq_zero_of_mem hPT₁₂ (hVP₁₂ (Submodule.mem_sup_left ⟨v, rfl⟩))
        rcases b₁ with ⟨⟩ | k₁ | k₁ | k₁ | k₁ | k₁ | k₁
        · exact absurd rfl hNe
        · exact Fin.elim0 i₁
        · exact congrFun h01 k₁
        · exact congrFun h012 k₁
        · exact congrFun h11 k₁
        · exact congrFun h12 k₁
        · exact Fin.elim0 i₁
      · have hdAv0 : dA v = 0 := by
          let q := pack0.symm u0
          have hZ : (fun i => u0 ⟨.inl (), i⟩) = 0 := funext fun i => by
            dsimp only [u0]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
          have hRp : eP0.symm (fun i => u0 ⟨.inl (), i⟩) = (0, 0, 0) :=
            eP0.symm_apply_eq.mpr (by rw [show ((0 : Fin p00 → K), (0 : Fin p01 → K), (0 : Fin p012 → K)) = 0 from rfl, map_zero]; exact hZ)
          have hRp1 : q.1.1 = 0 := congrArg Prod.fst hRp
          have hRp21 : q.2.1.1 = 0 := congrArg (fun x => x.2.1) hRp
          have hRp22 : q.2.2.1 = 0 := congrArg (fun x => x.2.2) hRp
          have hM00 : s00.symm q.1 ∈ T₀₀ := by rw [show q.1 = (0, q.1.2) from Prod.ext hRp1 rfl]; exact splitCoordEquiv_symm_right_mem hPT₀₀ _
          have hM01 : s01.symm q.2.1 ∈ T₀₁ := by rw [show q.2.1 = (0, q.2.1.2) from Prod.ext hRp21 rfl]; exact splitCoordEquiv_symm_right_mem hPT₀₁ _
          have hM012 : s012.symm q.2.2 ∈ T₀₁₂ := by rw [show q.2.2 = (0, q.2.2.2) from Prod.ext hRp22 rfl]; exact splitCoordEquiv_symm_right_mem hPT₀₁₂ _
          have hLin3 : ∀ (f : (M₀₀ × M₀₁ × M₀₁₂) ≃ₗ[K] (V₀ → K)) (a : M₀₀) (b : M₀₁) (c : M₀₁₂),
              f (a, b, c) = f (a, 0, 0) + f (0, b, 0) + f (0, 0, c) := fun f a b c => by
            have hT : (a, b, c) = (a, (0 : M₀₁), (0 : M₀₁₂)) + ((0 : M₀₀), b, (0 : M₀₁₂)) + ((0 : M₀₀), (0 : M₀₁), c) :=
              Prod.ext (by simp) (Prod.ext (by simp) (by simp))
            rw [hT, f.map_add, f.map_add]
          have hvDecomp : v = i0_00 (s00.symm q.1) + i0_01 (s01.symm q.2.1) + i0_012 (s012.symm q.2.2) :=
            hLin3 e0.symm (s00.symm q.1) (s01.symm q.2.1) (s012.symm q.2.2)
          rw [hvDecomp, map_add, map_add,
              show dA (i0_00 (s00.symm q.1)) = 0 from hTK₀₀ hM00,
              show dA (i0_01 (s01.symm q.2.1)) = 0 from (hTK₀₁ hM01).1,
              show dA (i0_012 (s012.symm q.2.2)) = 0 from (hTK₀₁₂ hM012).1, add_zero, add_zero]
        change φ₁ (dA v) ⟨b₁, i₁⟩ = 0
        rw [hdAv0, LinearEquiv.map_zero]; rfl
    refine ⟨hA0, ?_⟩
    have hSum : linEquivToMat φ₁ * A₁ * linEquivToMat φ₀.symm =
        linEquivToMat φ₁ * A₀ * linEquivToMat φ₀.symm + linEquivToMat φ₁ * (A₁ - A₀) * linEquivToMat φ₀.symm := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
    rw [hSum, Matrix.add_apply, hA0, hdA_zero, add_zero]
  · -- Block-diagonality of `B₀` and `B₁ = B₀ + dB`
    have hB0 : (linEquivToMat φ₂ * B₀ * linEquivToMat φ₁.symm) ⟨b₂, i₂⟩ ⟨b₁, i₁⟩ = 0 := by
      rw [linEquivToMat_conj_apply]
      let u1 : W₁ → K := Pi.single ⟨b₁, i₁⟩ (1 : K)
      let q := pack1.symm u1
      let yB := e2 (fB₀ (e1.symm (s01.symm q.1, s012.symm q.2.1, s11.symm q.2.2.1, s12.symm q.2.2.2)))
      have hyB : yB = (s012.symm q.2.1, s12.symm q.2.2.2, 0) := hB0_act _ _ _ _
      change pack2 (s012 yB.1, s12 yB.2.1, s22 yB.2.2) ⟨b₂, i₂⟩ = 0
      rw [hyB, s012.apply_symm_apply, s12.apply_symm_apply, map_zero]
      rcases b₁ with ⟨⟩ | b₁'
      · have h012 : q.2.1.2 = 0 := funext fun k => by
          dsimp only [q, pack1, u1]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
        have h12 : q.2.2.2.2 = 0 := funext fun k => by
          dsimp only [q, pack1, u1]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
        rcases b₂ with ⟨⟩ | k₂ | k₂ | k₂ | k₂ | k₂ | k₂
        · exact absurd rfl hNe
        · exact Fin.elim0 i₂
        · exact Fin.elim0 i₂
        · exact congrFun h012 k₂
        · exact Fin.elim0 i₂
        · exact congrFun h12 k₂
        · rfl
      · have hZ : (fun i => u1 ⟨.inl (), i⟩) = 0 := funext fun i => by
          dsimp only [u1]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
        have hRp : eP1.symm (fun i => u1 ⟨.inl (), i⟩) = (0, 0, 0, 0) :=
          eP1.symm_apply_eq.mpr (by rw [show ((0 : Fin p01 → K), (0 : Fin p012 → K), (0 : Fin p11 → K), (0 : Fin p12 → K)) = 0 from rfl, map_zero]; exact hZ)
        have hP012 : q.2.1.1 = 0 := congrArg (fun x => x.2.1) hRp
        have hP12 : q.2.2.2.1 = 0 := congrArg (fun x => x.2.2.2) hRp
        rcases b₂ with ⟨⟩ | k₂ | k₂ | k₂ | k₂ | k₂ | k₂
        · change eP2 (q.2.1.1, q.2.2.2.1, 0) i₂ = 0
          rw [hP012, hP12, show ((0 : Fin p012 → K), (0 : Fin p12 → K), (0 : Fin p22 → K)) = 0 from rfl, map_zero]; rfl
        · exact Fin.elim0 i₂
        · exact Fin.elim0 i₂
        · change u1 ⟨.inr (.inr (.inr (.inl k₂))), ⟨0, Nat.zero_lt_one⟩⟩ = 0
          exact Pi.single_eq_of_ne (fun h => hNe (Sigma.mk.inj h).1) _
        · exact Fin.elim0 i₂
        · change u1 ⟨.inr (.inr (.inr (.inr (.inr (.inl k₂))))), ⟨0, Nat.zero_lt_one⟩⟩ = 0
          exact Pi.single_eq_of_ne (fun h => hNe (Sigma.mk.inj h).1) _
        · rfl
    have hdB_zero : (linEquivToMat φ₂ * (B₁ - B₀) * linEquivToMat φ₁.symm) ⟨b₂, i₂⟩ ⟨b₁, i₁⟩ = 0 := by
      rw [linEquivToMat_conj_apply]
      let u1 : W₁ → K := Pi.single ⟨b₁, i₁⟩ (1 : K)
      let v : V₁ → K := φ₁.symm u1
      change pack2 (s012 (p2_012 (dB v)), s12 (p2_12 (dB v)), s22 (p2_22 (dB v))) ⟨b₂, i₂⟩ = 0
      rcases b₁ with ⟨⟩ | b₁'
      · have h012 := splitCoordEquiv_snd_eq_zero_of_mem hPT₀₁₂ (hVP₀₁₂ (Submodule.mem_sup_right ⟨v, rfl⟩))
        have h12 := splitCoordEquiv_snd_eq_zero_of_mem hPT₁₂ (hVP₁₂ (Submodule.mem_sup_right ⟨v, rfl⟩))
        have h22 := splitCoordEquiv_snd_eq_zero_of_mem hPT₂₂ (hVP₂₂ ⟨v, rfl⟩)
        rcases b₂ with ⟨⟩ | k₂ | k₂ | k₂ | k₂ | k₂ | k₂
        · exact absurd rfl hNe
        · exact Fin.elim0 i₂
        · exact Fin.elim0 i₂
        · exact congrFun h012 k₂
        · exact Fin.elim0 i₂
        · exact congrFun h12 k₂
        · exact congrFun h22 k₂
      · have hdBv0 : dB v = 0 := by
          let q := pack1.symm u1
          have hZ : (fun i => u1 ⟨.inl (), i⟩) = 0 := funext fun i => by
            dsimp only [u1]; refine Pi.single_eq_of_ne ?_ _; intro h; have h1 := (Sigma.mk.inj h).1; cases h1
          have hRp : eP1.symm (fun i => u1 ⟨.inl (), i⟩) = (0, 0, 0, 0) :=
            eP1.symm_apply_eq.mpr (by rw [show ((0 : Fin p01 → K), (0 : Fin p012 → K), (0 : Fin p11 → K), (0 : Fin p12 → K)) = 0 from rfl, map_zero]; exact hZ)
          have hRp1 : q.1.1 = 0 := congrArg Prod.fst hRp
          have hRp21 : q.2.1.1 = 0 := congrArg (fun x => x.2.1) hRp
          have hRp221 : q.2.2.1.1 = 0 := congrArg (fun x => x.2.2.1) hRp
          have hRp222 : q.2.2.2.1 = 0 := congrArg (fun x => x.2.2.2) hRp
          have hM01 : s01.symm q.1 ∈ T₀₁ := by rw [show q.1 = (0, q.1.2) from Prod.ext hRp1 rfl]; exact splitCoordEquiv_symm_right_mem hPT₀₁ _
          have hM012 : s012.symm q.2.1 ∈ T₀₁₂ := by rw [show q.2.1 = (0, q.2.1.2) from Prod.ext hRp21 rfl]; exact splitCoordEquiv_symm_right_mem hPT₀₁₂ _
          have hM11 : s11.symm q.2.2.1 ∈ T₁₁ := by rw [show q.2.2.1 = (0, q.2.2.1.2) from Prod.ext hRp221 rfl]; exact splitCoordEquiv_symm_right_mem hPT₁₁ _
          have hM12 : s12.symm q.2.2.2 ∈ T₁₂ := by rw [show q.2.2.2 = (0, q.2.2.2.2) from Prod.ext hRp222 rfl]; exact splitCoordEquiv_symm_right_mem hPT₁₂ _
          have hvEq : v = i1_01 (s01.symm q.1) + i1_012 (s012.symm q.2.1) + i1_11 (s11.symm q.2.2.1) + i1_12 (s12.symm q.2.2.2) := rfl
          rw [hvEq, map_add, map_add, map_add,
              show dB (i1_01 (s01.symm q.1)) = 0 from (hTK₀₁ hM01).2,
              show dB (i1_012 (s012.symm q.2.1)) = 0 from (hTK₀₁₂ hM012).2,
              show dB (i1_11 (s11.symm q.2.2.1)) = 0 from hTK₁₁ hM11,
              show dB (i1_12 (s12.symm q.2.2.2)) = 0 from hTK₁₂ hM12, add_zero, add_zero, add_zero]
        change φ₂ (dB v) ⟨b₂, i₂⟩ = 0
        rw [hdBv0, LinearEquiv.map_zero]; rfl
    refine ⟨hB0, ?_⟩
    have hSum : linEquivToMat φ₂ * B₁ * linEquivToMat φ₁.symm =
        linEquivToMat φ₂ * B₀ * linEquivToMat φ₁.symm + linEquivToMat φ₂ * (B₁ - B₀) * linEquivToMat φ₁.symm := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
    rw [hSum, Matrix.add_apply, hB0, hdB_zero, add_zero]

/-- Exact effect of `compressTensor` on `multiSiteMat` at every interior site `(a, k)` of `Θ(3,3,2)`. -/
private lemma multiSiteMat_compressTensor_eq
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {l₀ : MultiArmLeg 3 theta332ArmLen} {D' : Type} [Fintype D'] [DecidableEq D']
    (e₁ e₂ : MultiArmSite 3 theta332ArmLen) (hNe : e₁ ≠ e₂)
    (hInc : ∀ e, l₀ ∈ multiArmThetaInc 3 theta332ArmLen e ↔ e = e₁ ∨ e = e₂)
    (P : Matrix (Dom l₀) D' K) (Q : Matrix D' (Dom l₀) K)
    (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (a : Fin 3) (k : Fin (theta332ArmLen a)) :
    let T' := compressTensor e₁ e₂ hInc P Q T
    let lIn : MultiArmLeg 3 theta332ArmLen := ⟨a, k.castSucc⟩
    let lOut : MultiArmLeg 3 theta332ArmLen := ⟨a, k.succ⟩
    (∀ hOut : l₀ = lOut, e₁ = .site a k →
      ∀ (xOut : replaceLegDom Dom l₀ D' lOut) (xIn : replaceLegDom Dom l₀ D' lIn),
        multiSiteMat T' a k xOut xIn =
          (Q * (multiSiteMat T a k).submatrix (Equiv.cast (congrArg Dom hOut)) id)
            (replaceLegAt (cast (congrArg (replaceLegDom Dom l₀ D') hOut.symm) xOut))
            (replaceLegNe (fun h : lIn = l₀ => by rw [hOut] at h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this) xIn)) ∧
    (∀ hIn : l₀ = lIn, e₂ = .site a k →
      ∀ (xOut : replaceLegDom Dom l₀ D' lOut) (xIn : replaceLegDom Dom l₀ D' lIn),
        multiSiteMat T' a k xOut xIn =
          ((multiSiteMat T a k).submatrix id (Equiv.cast (congrArg Dom hIn)) * P)
            (replaceLegNe (fun h : lOut = l₀ => by rw [hIn] at h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this) xOut)
            (replaceLegAt (cast (congrArg (replaceLegDom Dom l₀ D') hIn.symm) xIn))) ∧
    (MultiArmSite.site a k ≠ e₁ → MultiArmSite.site a k ≠ e₂ →
      ∀ (hOutNe : lOut ≠ l₀) (hInNe : lIn ≠ l₀)
        (xOut : replaceLegDom Dom l₀ D' lOut) (xIn : replaceLegDom Dom l₀ D' lIn),
        multiSiteMat T' a k xOut xIn =
          multiSiteMat T a k (replaceLegNe hOutNe xOut) (replaceLegNe hInNe xIn)) := by
  intro T' lIn lOut
  have hInOut : lIn ≠ lOut := fun h => by
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this
  have hInOut' : (⟨a, k.castSucc⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k.succ⟩ := hInOut
  refine ⟨fun hOut he1 xOut xIn => ?_, fun hIn he2 xOut xIn => ?_, fun hne1 hne2 hOutNe hInNe xOut xIn => ?_⟩
  · subst hOut; subst he1
    simp only [multiSiteMat, T', compressTensor, ↓reduceDIte, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.cast_refl, Equiv.refl_apply, id_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 2
    · simp only [lOut, ↓reduceDIte, cast_eq]
    · funext ⟨lv, hlv⟩
      by_cases hO : lv = lOut
      · subst hO; simp only [setOldLeg, ↓reduceDIte, cast_eq]; simp only [lOut, ↓reduceDIte]
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hI : lv = lIn := hlv.resolve_right hO; subst hI
        simp only [setOldLeg, hInOut, ↓reduceDIte]; simp only [lIn, hInOut', ↓reduceDIte]; rfl
  · subst hIn; subst he2
    simp only [multiSiteMat, T', compressTensor, hNe.symm, ↓reduceDIte, Matrix.mul_apply,
      Matrix.submatrix_apply, Equiv.cast_refl, Equiv.refl_apply, id_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_comm]; congr 2
    · funext ⟨lv, hlv⟩
      by_cases hO : lv = lOut
      · subst hO; simp only [setOldLeg, hInOut.symm, ↓reduceDIte]; simp only [lOut, ↓reduceDIte, cast_eq]
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hI : lv = lIn := hlv.resolve_right hO; subst hI
        simp only [setOldLeg, ↓reduceDIte, cast_eq]; simp only [lIn, hInOut', ↓reduceDIte]
    · simp only [lIn, hInOut', ↓reduceDIte, cast_eq]
  · simp only [multiSiteMat, T', compressTensor, hne1, hne2, ↓reduceDIte]
    congr 1; funext ⟨lv, hlv⟩
    by_cases hO : lv = lOut
    · subst hO; simp only [lOut, ↓reduceDIte, cast_eq]
    · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
      have hI : lv = lIn := hlv.resolve_right hO; subst hI; simp only [lIn, hInOut', ↓reduceDIte]; rfl

private lemma equiv_cast_symm_eq {α β : Type} (h : α = β) :
    (Equiv.cast h).symm = Equiv.cast h.symm := by
  subst h; rfl

/-- Replace the leg domains along a single arm `a` of `Θ(3,3,2)`. -/
private def theta332ReplaceArmDom (Dom Dom' : MultiArmLeg 3 theta332ArmLen → Type) (a : Fin 3) :
    MultiArmLeg 3 theta332ArmLen → Type :=
  fun l => if l.1 = a then Dom' l else Dom l

private instance instFintypeTheta332ReplaceArmDom
    {Dom Dom' : MultiArmLeg 3 theta332ArmLen → Type}
    [∀ l, Fintype (Dom l)] [∀ l, Fintype (Dom' l)] (a : Fin 3) (l : MultiArmLeg 3 theta332ArmLen) :
    Fintype (theta332ReplaceArmDom Dom Dom' a l) := by
  dsimp [theta332ReplaceArmDom]; split_ifs <;> infer_instance

private instance instDecidableEqTheta332ReplaceArmDom
    {Dom Dom' : MultiArmLeg 3 theta332ArmLen → Type}
    [∀ l, DecidableEq (Dom l)] [∀ l, DecidableEq (Dom' l)] (a : Fin 3) (l : MultiArmLeg 3 theta332ArmLen) :
    DecidableEq (theta332ReplaceArmDom Dom Dom' a l) := by
  dsimp [theta332ReplaceArmDom]; split_ifs <;> infer_instance

/-- Simultaneous invertible gauge transformation on all 3 edges of a single long arm `a ∈ {0, 1}` of `Θ(3,3,2)`. -/
private lemma gauge_theta332_longArm
    {D Dom' : MultiArmLeg 3 theta332ArmLen → Type}
    [∀ l, Fintype (D l)] [∀ l, DecidableEq (D l)]
    [∀ l, Fintype (Dom' l)] [∀ l, DecidableEq (Dom' l)]
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (a : Fin 3) (ha : a = 0 ∨ a = 1)
    (Ca : ∀ j : Fin (theta332ArmLen a + 1), Matrix (Dom' ⟨a, j⟩) (D ⟨a, j⟩) K)
    (CaInv : ∀ j : Fin (theta332ArmLen a + 1), Matrix (D ⟨a, j⟩) (Dom' ⟨a, j⟩) K)
    (hInvA : ∀ j, CaInv j * Ca j = 1)
    (S₀ S₁ : ∀ e, HNTensorK K D (multiArmThetaInc 3 theta332ArmLen e))
    (hP : ∀ A ∈ Prem,
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) S₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) S₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A))
    (hG : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) S₀ ∅ ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) S₁ ∅) :
    ∃ U₀ U₁ : ∀ e, HNTensorK K (theta332ReplaceArmDom D Dom' a) (multiArmThetaInc 3 theta332ArmLen e),
      (∀ A ∈ Prem,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) U₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) U₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) U₀ ∅ ≠
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) U₁ ∅ ∧
      (∀ k : Fin (theta332ArmLen a),
        multiSiteMat U₀ a k = (Ca k.succ * multiSiteMat S₀ a k * CaInv k.castSucc).submatrix
          (Equiv.cast (by simp [theta332ReplaceArmDom])) (Equiv.cast (by simp [theta332ReplaceArmDom])) ∧
        multiSiteMat U₁ a k = (Ca k.succ * multiSiteMat S₁ a k * CaInv k.castSucc).submatrix
          (Equiv.cast (by simp [theta332ReplaceArmDom])) (Equiv.cast (by simp [theta332ReplaceArmDom]))) ∧
      (∀ (a' : Fin 3) (ha' : a' ≠ a) (k : Fin (theta332ArmLen a')),
        multiSiteMat U₀ a' k = (multiSiteMat S₀ a' k).submatrix
          (Equiv.cast (by simp [theta332ReplaceArmDom, ha'])) (Equiv.cast (by simp [theta332ReplaceArmDom, ha'])) ∧
        multiSiteMat U₁ a' k = (multiSiteMat S₁ a' k).submatrix
          (Equiv.cast (by simp [theta332ReplaceArmDom, ha'])) (Equiv.cast (by simp [theta332ReplaceArmDom, ha']))) := by
  have hStep : ∀ {D0 : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (D0 l)] [∀ l, DecidableEq (D0 l)]
      {l₀ : MultiArmLeg 3 theta332ArmLen} {E' : Type} [Fintype E'] [DecidableEq E']
      (e₁ e₂ : MultiArmSite 3 theta332ArmLen) (_ : e₁ ≠ e₂)
      (hInc : ∀ e, l₀ ∈ multiArmThetaInc 3 theta332ArmLen e ↔ e = e₁ ∨ e = e₂)
      (Q : Matrix E' (D0 l₀) K) (P : Matrix (D0 l₀) E' K) (_ : P * Q = 1)
      (X₀ X₁ : ∀ e, HNTensorK K D0 (multiArmThetaInc 3 theta332ArmLen e)),
      (∀ A ∈ Prem, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) X₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
                    evalSubTNK (multiArmThetaInc 3 theta332ArmLen) X₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) →
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) X₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 theta332ArmLen) X₁ ∅ →
      (∀ A ∈ Prem, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (compressTensor e₁ e₂ hInc P Q X₀) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
                    evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (compressTensor e₁ e₂ hInc P Q X₁) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (compressTensor e₁ e₂ hInc P Q X₀) ∅ ≠
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (compressTensor e₁ e₂ hInc P Q X₁) ∅ :=
    fun e₁ e₂ hNe hInc Q P hPQ X₀ X₁ hXP hXG =>
      compress_deg2_preserves_sep e₁ e₂ hNe hInc P Q X₀ X₁
        (fun y => by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
        (fun y => by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]) Prem hXP hXG
  have hLen : theta332ArmLen a = 2 := by rcases ha with rfl | rfl <;> rfl
  let k0 : Fin (theta332ArmLen a) := ⟨0, by omega⟩
  let k1 : Fin (theta332ArmLen a) := ⟨1, by omega⟩
  have hInc0 : ∀ e, (⟨a, k0.castSucc⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
      e = .src ∨ e = .site a k0 := fun e => by
    rcases ha with rfl | rfl <;> (cases e with | src => decide +revert | snk => decide +revert | site a' k' => fin_cases a' <;> fin_cases k' <;> decide +revert)
  have hInc1 : ∀ e, (⟨a, k0.succ⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
      e = .site a k0 ∨ e = .site a k1 := fun e => by
    rcases ha with rfl | rfl <;> (cases e with | src => decide +revert | snk => decide +revert | site a' k' => fin_cases a' <;> fin_cases k' <;> decide +revert)
  have hInc2 : ∀ e, (⟨a, k1.succ⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
      e = .site a k1 ∨ e = .snk := fun e => by
    rcases ha with rfl | rfl <;> (cases e with | src => decide +revert | snk => decide +revert | site a' k' => fin_cases a' <;> fin_cases k' <;> decide +revert)
  have hNe01 : MultiArmSite.site (r := 3) (armLen := theta332ArmLen) a k0 ≠ .site a k1 := fun h => by
    have := congrArg Fin.val (eq_of_heq (MultiArmSite.site.inj h).2); simp [k0, k1] at this
  have hLeg01 : (⟨a, k0.succ⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k0.castSucc⟩ := fun h => by
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k0] at this
  have hLeg20 : (⟨a, k1.succ⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k0.castSucc⟩ := fun h => by
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k0, k1] at this
  have hLeg21 : (⟨a, k1.succ⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k0.succ⟩ := fun h => by
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k0, k1] at this
  -- Step A: edge `⟨a, 0⟩`
  let A0_0 := compressTensor .src (.site a k0) hInc0 (CaInv k0.castSucc) (Ca k0.castSucc) S₀
  let A0_1 := compressTensor .src (.site a k0) hInc0 (CaInv k0.castSucc) (Ca k0.castSucc) S₁
  have hA0 := hStep .src (.site a k0) (by intro h; cases h) hInc0 (Ca _) (CaInv _) (hInvA _) S₀ S₁ hP hG
  -- Step B: edge `⟨a, 1⟩`
  let eL1 : replaceLegDom D ⟨a, k0.castSucc⟩ (Dom' ⟨a, k0.castSucc⟩) ⟨a, k0.succ⟩ ≃ D ⟨a, k0.succ⟩ := replaceLegNe hLeg01
  let Q1 := (Ca k0.succ).submatrix id eL1
  let P1 := (CaInv k0.succ).submatrix eL1 id
  have hInv1 : P1 * Q1 = 1 := by
    ext u v; simp only [P1, Q1, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have h := congrFun (congrFun (hInvA k0.succ) (eL1 u)) (eL1 v)
    simpa [Matrix.mul_apply, Matrix.one_apply, eL1.injective.eq_iff] using h
  let A1_0 := compressTensor (.site a k0) (.site a k1) hInc1 P1 Q1 A0_0
  let A1_1 := compressTensor (.site a k0) (.site a k1) hInc1 P1 Q1 A0_1
  have hA1 := hStep (.site a k0) (.site a k1) hNe01 hInc1 Q1 P1 hInv1 A0_0 A0_1 hA0.1 hA0.2
  -- Step C: edge `⟨a, 2⟩`
  let eL2 : replaceLegDom (replaceLegDom D ⟨a, k0.castSucc⟩ (Dom' ⟨a, k0.castSucc⟩)) ⟨a, k0.succ⟩ (Dom' ⟨a, k0.succ⟩) ⟨a, k1.succ⟩ ≃
      D ⟨a, k1.succ⟩ := (replaceLegNe hLeg21).trans (replaceLegNe hLeg20)
  let Q2 := (Ca k1.succ).submatrix id eL2
  let P2 := (CaInv k1.succ).submatrix eL2 id
  have hInv2 : P2 * Q2 = 1 := by
    ext u v; simp only [P2, Q2, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have h := congrFun (congrFun (hInvA k1.succ) (eL2 u)) (eL2 v)
    simpa [Matrix.mul_apply, Matrix.one_apply, eL2.injective.eq_iff] using h
  let A2_0 := compressTensor (.site a k1) .snk hInc2 P2 Q2 A1_0
  let A2_1 := compressTensor (.site a k1) .snk hInc2 P2 Q2 A1_1
  have hA2 := hStep (.site a k1) .snk (by intro h; cases h) hInc2 Q2 P2 hInv2 A1_0 A1_1 hA1.1 hA1.2
  let φA : ∀ l, replaceLegDom (replaceLegDom (replaceLegDom D ⟨a, k0.castSucc⟩ (Dom' ⟨a, k0.castSucc⟩))
      ⟨a, k0.succ⟩ (Dom' ⟨a, k0.succ⟩)) ⟨a, k1.succ⟩ (Dom' ⟨a, k1.succ⟩) l ≃ theta332ReplaceArmDom D Dom' a l := fun l =>
    if h2 : l = ⟨a, k1.succ⟩ then
      (Equiv.cast (congrArg _ h2)).trans (replaceLegAt.trans (Equiv.cast (by rw [h2]; simp [theta332ReplaceArmDom])))
    else if h1 : l = ⟨a, k0.succ⟩ then
      (Equiv.cast (congrArg _ h1)).trans (((replaceLegNe hLeg21.symm).trans replaceLegAt).trans (Equiv.cast (by rw [h1]; simp [theta332ReplaceArmDom])))
    else if h0 : l = ⟨a, k0.castSucc⟩ then
      (Equiv.cast (congrArg _ h0)).trans (((replaceLegNe hLeg20.symm).trans ((replaceLegNe hLeg01.symm).trans replaceLegAt)).trans (Equiv.cast (by rw [h0]; simp [theta332ReplaceArmDom])))
    else
      have ha' : l.1 ≠ a := fun h => by
        rcases l with ⟨a', j'⟩; dsimp at h; subst h
        have hjLt : j'.val < 3 := by have := j'.isLt; omega
        by_cases hv0 : j'.val = 0
        · exact h0 (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [k0, hv0]))))
        · by_cases hv1 : j'.val = 1
          · exact h1 (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [k0, hv1]))))
          · exact h2 (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [k1]; omega))))
      ((replaceLegNe h2).trans ((replaceLegNe h1).trans (replaceLegNe h0))).trans (Equiv.cast (by simp [theta332ReplaceArmDom, ha']))
  have hφA2 : φA ⟨a, k1.succ⟩ = replaceLegAt.trans (Equiv.cast (by simp [theta332ReplaceArmDom])) := by
    ext x; dsimp only [φA]; split_ifs with h2
    · simp only [Equiv.trans_apply, Equiv.cast_apply, cast_eq]
    · exact absurd rfl h2
  have hφA1 : φA ⟨a, k0.succ⟩ =
      ((replaceLegNe hLeg21.symm).trans replaceLegAt).trans (Equiv.cast (by simp [theta332ReplaceArmDom])) := by
    ext x; dsimp only [φA]; split_ifs with h2 h1
    · exact absurd h2 hLeg21.symm
    · simp only [Equiv.trans_apply, Equiv.cast_apply, cast_eq]
    · exact absurd rfl h1
  have hφA0 : φA ⟨a, k0.castSucc⟩ =
      ((replaceLegNe hLeg20.symm).trans ((replaceLegNe hLeg01.symm).trans replaceLegAt)).trans
        (Equiv.cast (by simp [theta332ReplaceArmDom])) := by
    ext x; dsimp only [φA]; split_ifs with h2 h1 h0
    · exact absurd h2 hLeg20.symm
    · exact absurd h1 hLeg01.symm
    · simp only [Equiv.trans_apply, Equiv.cast_apply, cast_eq]
    · exact absurd rfl h0
  have hCast2 : ∀ y : theta332ReplaceArmDom D Dom' a ⟨a, k1.succ⟩,
      replaceLegAt ((φA ⟨a, k1.succ⟩).symm y) = Equiv.cast (by simp [theta332ReplaceArmDom]) y := fun y => by
    rw [hφA2]; simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply, equiv_cast_symm_eq]
  have hCast1 : ∀ y : theta332ReplaceArmDom D Dom' a ⟨a, k0.succ⟩,
      replaceLegAt (replaceLegNe hLeg21.symm ((φA ⟨a, k0.succ⟩).symm y)) = Equiv.cast (by simp [theta332ReplaceArmDom]) y := fun y => by
    rw [hφA1]; simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply, equiv_cast_symm_eq]
  have hCast0 : ∀ y : theta332ReplaceArmDom D Dom' a ⟨a, k0.castSucc⟩,
      replaceLegAt (replaceLegNe hLeg01.symm (replaceLegNe hLeg20.symm ((φA ⟨a, k0.castSucc⟩).symm y))) =
        Equiv.cast (by simp [theta332ReplaceArmDom]) y := fun y => by
    rw [hφA0]; simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply, equiv_cast_symm_eq]
  let U₀ := reindexTensorDom φA A2_0
  let U₁ := reindexTensorDom φA A2_1
  have hMatS : ∀ (S : ∀ e, HNTensorK K D (multiArmThetaInc 3 theta332ArmLen e)),
      let U := reindexTensorDom φA (compressTensor (.site a k1) .snk hInc2 P2 Q2
        (compressTensor (.site a k0) (.site a k1) hInc1 P1 Q1
          (compressTensor .src (.site a k0) hInc0 (CaInv k0.castSucc) (Ca k0.castSucc) S)))
      (∀ k : Fin (theta332ArmLen a),
        multiSiteMat U a k = (Ca k.succ * multiSiteMat S a k * CaInv k.castSucc).submatrix
          (Equiv.cast (by simp [theta332ReplaceArmDom])) (Equiv.cast (by simp [theta332ReplaceArmDom]))) ∧
      (∀ (a' : Fin 3) (ha' : a' ≠ a) (k : Fin (theta332ArmLen a')),
        multiSiteMat U a' k = (multiSiteMat S a' k).submatrix
          (Equiv.cast (by simp [theta332ReplaceArmDom, ha'])) (Equiv.cast (by simp [theta332ReplaceArmDom, ha']))) := by
    intro S
    let B0 := compressTensor .src (.site a k0) hInc0 (CaInv k0.castSucc) (Ca k0.castSucc) S
    let B1 := compressTensor (.site a k0) (.site a k1) hInc1 P1 Q1 B0
    let B2 := compressTensor (.site a k1) .snk hInc2 P2 Q2 B1
    have hRe : ∀ (a' : Fin 3) (k' : Fin (theta332ArmLen a'))
        (xO : theta332ReplaceArmDom D Dom' a ⟨a', k'.succ⟩) (xI : theta332ReplaceArmDom D Dom' a ⟨a', k'.castSucc⟩),
        multiSiteMat (reindexTensorDom φA B2) a' k' xO xI = multiSiteMat B2 a' k' ((φA _).symm xO) ((φA _).symm xI) := fun a' k' xO xI => by
      simp only [multiSiteMat, reindexTensorDom]; congr 1; funext ⟨lv, hlv⟩
      by_cases hO : lv = ⟨a', k'.succ⟩
      · subst hO; simp only [↓reduceDIte]; rfl
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hI := hlv.resolve_right hO; subst hI; simp only [hO, ↓reduceDIte]; rfl
    constructor
    · intro k; ext xO xI; rw [hRe]
      have hk : k = k0 ∨ k = k1 := by
        have := k.isLt; by_cases h0 : k.val = 0; exact Or.inl (Fin.ext (by simp [k0, h0]))
        exact Or.inr (Fin.ext (by simp [k1]; omega))
      rcases hk with rfl | rfl
      · have hM2 := (multiSiteMat_compressTensor_eq (.site a k1) .snk (by intro h; cases h) hInc2 P2 Q2 B1 a k0).2.2
          hNe01 (by intro h; cases h) hLeg21.symm hLeg20.symm ((φA _).symm xO) ((φA _).symm xI)
        have hM1 := (multiSiteMat_compressTensor_eq (.site a k0) (.site a k1) hNe01 hInc1 P1 Q1 B0 a k0).1 rfl rfl
          (replaceLegNe hLeg21.symm ((φA _).symm xO)) (replaceLegNe hLeg20.symm ((φA _).symm xI))
        rw [hM2, hM1]
        simp only [Matrix.submatrix_apply]
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Q1, id_eq, Equiv.cast_refl, Equiv.refl_apply, cast_eq]
        rw [← Equiv.sum_comp eL1.symm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hM0 := (multiSiteMat_compressTensor_eq .src (.site a k0) (by intro h; cases h) hInc0
          (CaInv k0.castSucc) (Ca k0.castSucc) S a k0).2.1 rfl rfl
          (eL1.symm v) (replaceLegNe hLeg01.symm (replaceLegNe hLeg20.symm ((φA _).symm xI)))
        rw [hM0]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.cast_refl, Equiv.refl_apply, cast_eq,
          eL1, Equiv.apply_symm_apply, hCast0, hCast1]
      · have hM2 := (multiSiteMat_compressTensor_eq (.site a k1) .snk (by intro h; cases h) hInc2 P2 Q2 B1 a k1).1 rfl rfl
          ((φA _).symm xO) ((φA _).symm xI)
        rw [hM2]
        simp only [Matrix.submatrix_apply]
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Q2, id_eq, Equiv.cast_refl, Equiv.refl_apply, cast_eq]
        rw [← Equiv.sum_comp eL2.symm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hM1 := (multiSiteMat_compressTensor_eq (.site a k0) (.site a k1) hNe01 hInc1 P1 Q1 B0 a k1).2.1 rfl rfl
          (eL2.symm v) (replaceLegNe hLeg21.symm ((φA ⟨a, k1.castSucc⟩).symm xI))
        rw [hM1]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, P1, id_eq, Equiv.cast_refl, Equiv.refl_apply, cast_eq]
        rw [hCast2, eL2.apply_symm_apply]; congr 1
        let eL1' : replaceLegDom D ⟨a, k0.castSucc⟩ (Dom' ⟨a, k0.castSucc⟩) ⟨a, k1.castSucc⟩ ≃ D ⟨a, k1.castSucc⟩ := eL1
        conv_rhs => rw [← Equiv.sum_comp eL1']
        refine Finset.sum_congr rfl fun u _ => ?_
        have hM0 := (multiSiteMat_compressTensor_eq .src (.site a k0) (by intro h; cases h) hInc0
          (CaInv k0.castSucc) (Ca k0.castSucc) S a k1).2.2 (by intro h; cases h) hNe01.symm hLeg20 hLeg01
          (replaceLegNe hLeg21 (eL2.symm v)) u
        have hE2 : replaceLegNe hLeg20 (replaceLegNe hLeg21 (eL2.symm v)) = v := by
          simp [eL2]
        dsimp only [B0]
        rw [hM0, hE2]
        have hk10 : k1.castSucc = k0.succ := Fin.ext (by simp [k0, k1])
        have hC1' : replaceLegAt (replaceLegNe hLeg21.symm ((φA ⟨a, k1.castSucc⟩).symm xI)) =
            Equiv.cast (by simp [theta332ReplaceArmDom, hk10]) xI := hCast1 xI
        rw [hC1']; rfl
    · intro a' ha' k'; ext xO xI; rw [hRe]
      have hM2 := (multiSiteMat_compressTensor_eq (.site a k1) .snk (by intro h; cases h) hInc2 P2 Q2 B1 a' k').2.2
        (fun h => ha' (by cases h; rfl)) (by intro h; cases h) (fun h => ha' (Sigma.mk.inj h).1) (fun h => ha' (Sigma.mk.inj h).1)
        ((φA _).symm xO) ((φA _).symm xI)
      have hM1 := (multiSiteMat_compressTensor_eq (.site a k0) (.site a k1) hNe01 hInc1 P1 Q1 B0 a' k').2.2
        (fun h => ha' (by cases h; rfl)) (fun h => ha' (by cases h; rfl)) (fun h => ha' (Sigma.mk.inj h).1) (fun h => ha' (Sigma.mk.inj h).1)
        (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1) ((φA _).symm xO))
        (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1) ((φA _).symm xI))
      have hM0 := (multiSiteMat_compressTensor_eq .src (.site a k0) (by intro h; cases h) hInc0
        (CaInv k0.castSucc) (Ca k0.castSucc) S a' k').2.2
        (by intro h; cases h) (fun h => ha' (by cases h; rfl)) (fun h => ha' (Sigma.mk.inj h).1) (fun h => ha' (Sigma.mk.inj h).1)
        (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1) (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1) ((φA _).symm xO)))
        (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1) (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1) ((φA _).symm xI)))
      have hPhiOther : ∀ (j' : Fin (theta332ArmLen a' + 1)) (x : theta332ReplaceArmDom D Dom' a ⟨a', j'⟩),
          replaceLegNe (fun h => ha' (Sigma.mk.inj h).1)
            (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1)
              (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1) ((φA ⟨a', j'⟩).symm x))) =
          Equiv.cast (by simp [theta332ReplaceArmDom, ha']) x := fun j' x => by
        dsimp only [φA]
        have hN2 : (⟨a', j'⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k1.succ⟩ := fun h => ha' (Sigma.mk.inj h).1
        have hN1 : (⟨a', j'⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k0.succ⟩ := fun h => ha' (Sigma.mk.inj h).1
        have hN0 : (⟨a', j'⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k0.castSucc⟩ := fun h => ha' (Sigma.mk.inj h).1
        simp only [hN2, hN1, hN0, ↓reduceDIte, Equiv.symm_trans_apply, equiv_cast_symm_eq, Equiv.cast_apply,
          Equiv.apply_symm_apply]
      rw [hM2, hM1, hM0, hPhiOther, hPhiOther]; rfl
  have hU_prem : ∀ A ∈ Prem,
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) U₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) U₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) := by
    intro A hA; funext x; rw [evalSubTNK_reindexTensorDom, evalSubTNK_reindexTensorDom, hA2.1 A hA]
  have hU_gap : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) U₀ ∅ ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) U₁ ∅ := by
    intro hEq
    apply hA2.2
    funext x
    have hAt := congrFun hEq (fun leg => φA leg.1 (x leg))
    unfold evalFullTNK at hAt ⊢
    rw [evalSubTNK_reindexTensorDom, evalSubTNK_reindexTensorDom] at hAt
    rwa [show (fun leg : ↥(∅ : Finset _) => (φA leg.1).symm (φA leg.1 (x leg))) = x from
      funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)] at hAt
  exact ⟨U₀, U₁, hU_prem, hU_gap,
    fun k => ⟨(hMatS S₀).1 k, (hMatS S₁).1 k⟩,
    fun a' ha' k => ⟨(hMatS S₀).2 a' ha' k, (hMatS S₁).2 a' ha' k⟩⟩

/-- Simultaneous invertible gauge transformation on all 8 edges of `Θ(3,3,2)`. -/
private lemma gauge_theta332_allEdges
    {Dom Dom' : MultiArmLeg 3 theta332ArmLen → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Fintype (Dom' l)] [∀ l, DecidableEq (Dom' l)]
    (C : ∀ l, Matrix (Dom' l) (Dom l) K) (CInv : ∀ l, Matrix (Dom l) (Dom' l) K)
    (hInvL : ∀ l, CInv l * C l = 1)
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (hPrem : ∀ A ∈ Prem,
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A))
    (hGap : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₀ ∅ ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₁ ∅) :
    ∃ T'₀ T'₁ : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta332ArmLen e),
      (∀ A ∈ Prem,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T'₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T'₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T'₀ ∅ ≠
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T'₁ ∅ ∧
      (∀ (a : Fin 3) (k : Fin (theta332ArmLen a)),
        multiSiteMat T'₀ a k = C ⟨a, k.succ⟩ * multiSiteMat T₀ a k * CInv ⟨a, k.castSucc⟩ ∧
        multiSiteMat T'₁ a k = C ⟨a, k.succ⟩ * multiSiteMat T₁ a k * CInv ⟨a, k.castSucc⟩) := by
  have hStep : ∀ {D : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (D l)] [∀ l, DecidableEq (D l)]
      {l₀ : MultiArmLeg 3 theta332ArmLen} {E' : Type} [Fintype E'] [DecidableEq E']
      (e₁ e₂ : MultiArmSite 3 theta332ArmLen) (_ : e₁ ≠ e₂)
      (hInc : ∀ e, l₀ ∈ multiArmThetaInc 3 theta332ArmLen e ↔ e = e₁ ∨ e = e₂)
      (Q : Matrix E' (D l₀) K) (P : Matrix (D l₀) E' K) (_ : P * Q = 1)
      (S₀ S₁ : ∀ e, HNTensorK K D (multiArmThetaInc 3 theta332ArmLen e)),
      (∀ A ∈ Prem, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) S₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
                    evalSubTNK (multiArmThetaInc 3 theta332ArmLen) S₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) →
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) S₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 theta332ArmLen) S₁ ∅ →
      (∀ A ∈ Prem, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (compressTensor e₁ e₂ hInc P Q S₀) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
                    evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (compressTensor e₁ e₂ hInc P Q S₁) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (compressTensor e₁ e₂ hInc P Q S₀) ∅ ≠
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (compressTensor e₁ e₂ hInc P Q S₁) ∅ :=
    fun e₁ e₂ hNe hInc Q P hPQ S₀ S₁ hP hG =>
      compress_deg2_preserves_sep e₁ e₂ hNe hInc P Q S₀ S₁
        (fun y => by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
        (fun y => by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]) Prem hP hG
  -- Gauge the two edges of short arm `2` and reindex to `Dom1 := theta332ReplaceArmDom Dom Dom' 2`.
  let Dom1 : MultiArmLeg 3 theta332ArmLen → Type := theta332ReplaceArmDom Dom Dom' 2
  have hInc20 : ∀ e, (⟨2, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
      e = .src ∨ e = .site 2 ⟨0, by decide⟩ := fun e => by
    cases e with | src => decide | snk => decide | site a k => fin_cases a <;> fin_cases k <;> decide
  have hInc21 : ∀ e, (⟨2, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
      e = .site 2 ⟨0, by decide⟩ ∨ e = .snk := fun e => by
    cases e with | src => decide | snk => decide | site a k => fin_cases a <;> fin_cases k <;> decide
  let S20_0 := compressTensor .src (.site 2 ⟨0, by decide⟩) hInc20 (CInv ⟨2, ⟨0, by decide⟩⟩) (C ⟨2, ⟨0, by decide⟩⟩) T₀
  let S20_1 := compressTensor .src (.site 2 ⟨0, by decide⟩) hInc20 (CInv ⟨2, ⟨0, by decide⟩⟩) (C ⟨2, ⟨0, by decide⟩⟩) T₁
  have hS20 := hStep .src (.site 2 ⟨0, by decide⟩) (by decide) hInc20 (C _) (CInv _) (hInvL _) T₀ T₁ hPrem hGap
  let e21 : replaceLegDom Dom ⟨2, ⟨0, by decide⟩⟩ (Dom' ⟨2, ⟨0, by decide⟩⟩) ⟨2, ⟨1, by decide⟩⟩ ≃ Dom ⟨2, ⟨1, by decide⟩⟩ :=
    replaceLegNe (by decide)
  let C21 := (C ⟨2, ⟨1, by decide⟩⟩).submatrix id e21
  let C21Inv := (CInv ⟨2, ⟨1, by decide⟩⟩).submatrix e21 id
  have hInv21 : C21Inv * C21 = 1 := by
    ext u v; simp only [C21, C21Inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have h := congrFun (congrFun (hInvL ⟨2, ⟨1, by decide⟩⟩) (e21 u)) (e21 v)
    simp only [Matrix.mul_apply, Matrix.one_apply, e21.injective.eq_iff] at h
    exact h
  let S21_0 := compressTensor (.site 2 ⟨0, by decide⟩) .snk hInc21 C21Inv C21 S20_0
  let S21_1 := compressTensor (.site 2 ⟨0, by decide⟩) .snk hInc21 C21Inv C21 S20_1
  have hS21 := hStep (.site 2 ⟨0, by decide⟩) .snk (by decide) hInc21 C21 C21Inv hInv21 S20_0 S20_1 hS20.1 hS20.2
  let φ1 : ∀ l, replaceLegDom (replaceLegDom Dom ⟨2, ⟨0, by decide⟩⟩ (Dom' ⟨2, ⟨0, by decide⟩⟩))
      ⟨2, ⟨1, by decide⟩⟩ (Dom' ⟨2, ⟨1, by decide⟩⟩) l ≃ Dom1 l := fun l =>
    if h1 : l = ⟨2, ⟨1, by decide⟩⟩ then
      (Equiv.cast (congrArg _ h1)).trans (replaceLegAt.trans (Equiv.cast (by rw [h1]; simp [Dom1, theta332ReplaceArmDom])))
    else if h0 : l = ⟨2, ⟨0, by decide⟩⟩ then
      (Equiv.cast (congrArg _ h0)).trans (((replaceLegNe (by decide)).trans replaceLegAt).trans (Equiv.cast (by rw [h0]; simp [Dom1, theta332ReplaceArmDom])))
    else
      have ha2 : l.1 ≠ 2 := fun h => by
        rcases l with ⟨a, j⟩; dsimp at h; subst h
        fin_cases j
        · exact h0 rfl
        · exact h1 rfl
      ((replaceLegNe h1).trans (replaceLegNe h0)).trans (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom, ha2]))
  let T1_0 := reindexTensorDom φ1 S21_0
  let T1_1 := reindexTensorDom φ1 S21_1
  have hT1_prem : ∀ A ∈ Prem, evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T1_0 A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T1_1 A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) := fun A hA => by
    funext x; rw [evalSubTNK_reindexTensorDom, evalSubTNK_reindexTensorDom, hS21.1 A hA]
  have hT1_gap : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T1_0 ∅ ≠ evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T1_1 ∅ := fun hEq =>
    hS21.2 <| funext fun x => by
      have hAt := congrFun hEq (fun leg => φ1 leg.1 (x leg))
      unfold evalFullTNK at hAt ⊢; rw [evalSubTNK_reindexTensorDom, evalSubTNK_reindexTensorDom] at hAt
      rwa [show (fun leg : ↥(∅ : Finset _) => (φ1 leg.1).symm (φ1 leg.1 (x leg))) = x from
        funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)] at hAt
  have hT1_mat : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e)) (a : Fin 3) (k : Fin (theta332ArmLen a)),
      let S := reindexTensorDom φ1 (compressTensor (.site 2 ⟨0, by decide⟩) .snk hInc21 C21Inv C21
        (compressTensor .src (.site 2 ⟨0, by decide⟩) hInc20 (CInv ⟨2, ⟨0, by decide⟩⟩) (C ⟨2, ⟨0, by decide⟩⟩) T))
      (∀ (ha2 : a = 2), multiSiteMat S a k =
        (C ⟨a, k.succ⟩ * multiSiteMat T a k * CInv ⟨a, k.castSucc⟩).submatrix
          (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom, ha2])) (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom, ha2]))) ∧
      (∀ (ha2 : a ≠ 2), multiSiteMat S a k =
        (multiSiteMat T a k).submatrix (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom, ha2])) (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom, ha2]))) := fun T a k => by
    have hRe : ∀ (S' : ∀ e, HNTensorK K
          (replaceLegDom (replaceLegDom Dom ⟨2, ⟨0, by decide⟩⟩ (Dom' ⟨2, ⟨0, by decide⟩⟩)) ⟨2, ⟨1, by decide⟩⟩ (Dom' ⟨2, ⟨1, by decide⟩⟩))
          (multiArmThetaInc 3 theta332ArmLen e))
        (xO : Dom1 ⟨a, k.succ⟩) (xI : Dom1 ⟨a, k.castSucc⟩),
        multiSiteMat (reindexTensorDom φ1 S') a k xO xI = multiSiteMat S' a k ((φ1 _).symm xO) ((φ1 _).symm xI) := fun S' xO xI => by
      simp only [multiSiteMat, reindexTensorDom]; congr 1; funext ⟨lv, hlv⟩
      by_cases hO : lv = ⟨a, k.succ⟩
      · subst hO; simp only [↓reduceDIte]; rfl
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hI := hlv.resolve_right hO; subst hI; simp only [hO, ↓reduceDIte]; rfl
    constructor
    · rintro rfl; have hk0 : k = ⟨0, by decide⟩ := Fin.eq_zero k; subst hk0; ext xO xI
      rw [hRe]
      have hM1 := (multiSiteMat_compressTensor_eq (.site 2 ⟨0, by decide⟩) .snk (by decide) hInc21 C21Inv C21
        (compressTensor .src (.site 2 ⟨0, by decide⟩) hInc20 (CInv ⟨2, ⟨0, by decide⟩⟩) (C ⟨2, ⟨0, by decide⟩⟩) T) 2 ⟨0, by decide⟩).1 rfl rfl
        ((φ1 _).symm xO) ((φ1 _).symm xI)
      rw [hM1]
      simp only [Matrix.submatrix_apply]
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, C21, id_eq, Equiv.cast_refl, Equiv.refl_apply, cast_eq]
      rw [← Equiv.sum_comp e21.symm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hM0 := (multiSiteMat_compressTensor_eq .src (.site 2 ⟨0, by decide⟩) (by decide) hInc20
        (CInv ⟨2, ⟨0, by decide⟩⟩) (C ⟨2, ⟨0, by decide⟩⟩) T 2 ⟨0, by decide⟩).2.1 rfl rfl
        (e21.symm v) (replaceLegNe (by decide) ((φ1 ⟨2, (⟨0, by decide⟩ : Fin (theta332ArmLen 2)).castSucc⟩).symm xI))
      rw [hM0]
      have hPhi21 : replaceLegAt ((φ1 ⟨2, (⟨0, by decide⟩ : Fin (theta332ArmLen 2)).succ⟩).symm xO) = Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]) xO := by
        dsimp only [φ1]
        have hEq21 : (⟨2, (⟨0, by decide⟩ : Fin (theta332ArmLen 2)).succ⟩ : MultiArmLeg 3 theta332ArmLen) = ⟨2, ⟨1, by decide⟩⟩ := rfl
        simp only [hEq21, ↓reduceDIte, Equiv.symm_trans_apply, equiv_cast_symm_eq, Equiv.cast_apply, cast_eq,
          Equiv.apply_symm_apply]
      have hPhi20 : replaceLegAt (replaceLegNe (by decide) ((φ1 ⟨2, (⟨0, by decide⟩ : Fin (theta332ArmLen 2)).castSucc⟩).symm xI)) = Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]) xI := by
        dsimp only [φ1]
        have hEq20 : (⟨2, (⟨0, by decide⟩ : Fin (theta332ArmLen 2)).castSucc⟩ : MultiArmLeg 3 theta332ArmLen) = ⟨2, ⟨0, by decide⟩⟩ := rfl
        have hNe20 : (⟨2, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨2, ⟨1, by decide⟩⟩ := by decide
        simp only [hEq20, hNe20, ↓reduceDIte, Equiv.symm_trans_apply, equiv_cast_symm_eq, Equiv.cast_apply, cast_eq,
          Equiv.apply_symm_apply]
        rfl
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.cast_refl, Equiv.refl_apply, cast_eq,
        e21, Equiv.apply_symm_apply, hPhi21, hPhi20]
      rfl
    · intro ha2; ext xO xI; rw [hRe]
      have hM1 := (multiSiteMat_compressTensor_eq (.site 2 ⟨0, by decide⟩) .snk (by decide) hInc21 C21Inv C21
        (compressTensor .src (.site 2 ⟨0, by decide⟩) hInc20 (CInv ⟨2, ⟨0, by decide⟩⟩) (C ⟨2, ⟨0, by decide⟩⟩) T) a k).2.2
        (fun h => ha2 (by cases h; rfl)) (by intro h; cases h) (fun h => ha2 (Sigma.mk.inj h).1) (fun h => ha2 (Sigma.mk.inj h).1)
        ((φ1 _).symm xO) ((φ1 _).symm xI)
      have hM0 := (multiSiteMat_compressTensor_eq .src (.site 2 ⟨0, by decide⟩) (by decide) hInc20
        (CInv ⟨2, ⟨0, by decide⟩⟩) (C ⟨2, ⟨0, by decide⟩⟩) T a k).2.2
        (by intro h; cases h) (fun h => ha2 (by cases h; rfl)) (fun h => ha2 (Sigma.mk.inj h).1) (fun h => ha2 (Sigma.mk.inj h).1)
        (replaceLegNe (fun h => ha2 (Sigma.mk.inj h).1) ((φ1 _).symm xO))
        (replaceLegNe (fun h => ha2 (Sigma.mk.inj h).1) ((φ1 _).symm xI))
      have hPhiNe : ∀ (j' : Fin (theta332ArmLen a + 1)) (x : Dom1 ⟨a, j'⟩),
          replaceLegNe (fun h => ha2 (Sigma.mk.inj h).1)
            (replaceLegNe (fun h => ha2 (Sigma.mk.inj h).1) ((φ1 ⟨a, j'⟩).symm x)) =
          Equiv.cast (by simp [Dom1, theta332ReplaceArmDom, ha2]) x := fun j' x => by
        dsimp only [φ1]
        have hNe1 : (⟨a, j'⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨2, ⟨1, by decide⟩⟩ := fun h => ha2 (Sigma.mk.inj h).1
        have hNe0 : (⟨a, j'⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨2, ⟨0, by decide⟩⟩ := fun h => ha2 (Sigma.mk.inj h).1
        simp only [hNe1, hNe0, ↓reduceDIte, Equiv.symm_trans_apply, equiv_cast_symm_eq, Equiv.cast_apply,
          Equiv.apply_symm_apply]
      rw [hM1, hM0, hPhiNe, hPhiNe]; rfl
  -- Apply `gauge_theta332_longArm` to arm `0`, then arm `1`, then reindex to `Dom'`!
  let C0 : ∀ j : Fin (theta332ArmLen 0 + 1), Matrix (Dom' ⟨0, j⟩) (Dom1 ⟨0, j⟩) K :=
    fun j => (C ⟨0, j⟩).submatrix id (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]))
  let C0Inv : ∀ j : Fin (theta332ArmLen 0 + 1), Matrix (Dom1 ⟨0, j⟩) (Dom' ⟨0, j⟩) K :=
    fun j => (CInv ⟨0, j⟩).submatrix (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom])) id
  have hInv0 : ∀ j, C0Inv j * C0 j = 1 := fun j => by
    ext u v; simp only [C0, C0Inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have h := congrFun (congrFun (hInvL ⟨0, j⟩) (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]) u)) (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]) v)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  rcases gauge_theta332_longArm Prem 0 (Or.inl rfl) C0 C0Inv hInv0 T1_0 T1_1 hT1_prem hT1_gap with
    ⟨T2_0, T2_1, hT2_prem, hT2_gap, hT2_m0, hT2_mOther⟩
  let Dom2 : MultiArmLeg 3 theta332ArmLen → Type := theta332ReplaceArmDom Dom1 Dom' 0
  let C1 : ∀ j : Fin (theta332ArmLen 1 + 1), Matrix (Dom' ⟨1, j⟩) (Dom2 ⟨1, j⟩) K :=
    fun j => (C ⟨1, j⟩).submatrix id (Equiv.cast (by simp [Dom2, Dom1, theta332ReplaceArmDom]))
  let C1Inv : ∀ j : Fin (theta332ArmLen 1 + 1), Matrix (Dom2 ⟨1, j⟩) (Dom' ⟨1, j⟩) K :=
    fun j => (CInv ⟨1, j⟩).submatrix (Equiv.cast (by simp [Dom2, Dom1, theta332ReplaceArmDom])) id
  have hInv1 : ∀ j, C1Inv j * C1 j = 1 := fun j => by
    ext u v; simp only [C1, C1Inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have h := congrFun (congrFun (hInvL ⟨1, j⟩) (Equiv.cast (by simp [Dom2, Dom1, theta332ReplaceArmDom]) u)) (Equiv.cast (by simp [Dom2, Dom1, theta332ReplaceArmDom]) v)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  rcases gauge_theta332_longArm Prem 1 (Or.inr rfl) C1 C1Inv hInv1 T2_0 T2_1 hT2_prem hT2_gap with
    ⟨T3_0, T3_1, hT3_prem, hT3_gap, hT3_m1, hT3_mOther⟩
  let Dom3 : MultiArmLeg 3 theta332ArmLen → Type := theta332ReplaceArmDom Dom2 Dom' 1
  let φF : ∀ l, Dom3 l ≃ Dom' l := fun ⟨a, j⟩ =>
    Equiv.cast (by fin_cases a <;> simp [Dom3, Dom2, Dom1, theta332ReplaceArmDom])
  refine ⟨reindexTensorDom φF T3_0, reindexTensorDom φF T3_1,
    fun A hA => by funext x; rw [evalSubTNK_reindexTensorDom, evalSubTNK_reindexTensorDom, hT3_prem A hA],
    fun hEq => hT3_gap <| funext fun x => by
      have hAt := congrFun hEq (fun leg => φF leg.1 (x leg))
      unfold evalFullTNK at hAt ⊢
      rw [evalSubTNK_reindexTensorDom, evalSubTNK_reindexTensorDom] at hAt
      rwa [show (fun leg : ↥(∅ : Finset _) => (φF leg.1).symm (φF leg.1 (x leg))) = x from
        funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)] at hAt,
    fun a k => ?_⟩
  have hReF : ∀ (T3 : ∀ e, HNTensorK K Dom3 (multiArmThetaInc 3 theta332ArmLen e)) (xO : Dom' ⟨a, k.succ⟩) (xI : Dom' ⟨a, k.castSucc⟩),
      multiSiteMat (reindexTensorDom φF T3) a k xO xI = multiSiteMat T3 a k ((φF _).symm xO) ((φF _).symm xI) := fun T3 xO xI => by
    simp only [multiSiteMat, reindexTensorDom]; congr 1; funext ⟨lv, hlv⟩
    by_cases hO : lv = ⟨a, k.succ⟩
    · subst hO; simp only [↓reduceDIte]; rfl
    · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
      have hI := hlv.resolve_right hO; subst hI; simp only [hO, ↓reduceDIte]; rfl
  have hSubMul : ∀ {α β γ δ β' γ' : Type} [Fintype β] [Fintype γ] [Fintype β'] [Fintype γ']
      (A : Matrix α β K) (M : Matrix β γ K) (B : Matrix γ δ K)
      (eβ : β' ≃ β) (eγ : γ' ≃ γ),
      A.submatrix id eβ * M.submatrix eβ eγ * B.submatrix eγ id = A * M * B := by
    intro α β γ δ β' γ' _ _ _ _ A M B eβ eγ
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp eγ (fun x => (∑ k', A i (eβ k') * M (eβ k') x) * B x j)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.sum_comp eβ (fun y => A i y * M y v)]
  have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases ha3 with rfl | rfl | rfl
  · constructor
    · ext xO xI
      rw [hReF, (hT3_mOther 0 (by decide) k).1, (hT2_m0 k).1, (hT1_mat T₀ 0 k).2 (by decide)]
      dsimp only [C0, C0Inv]; rw [hSubMul]
      simp only [φF, Matrix.submatrix_apply, equiv_cast_symm_eq, Equiv.cast_apply, cast_cast, cast_eq]
    · ext xO xI
      rw [hReF, (hT3_mOther 0 (by decide) k).2, (hT2_m0 k).2, (hT1_mat T₁ 0 k).2 (by decide)]
      dsimp only [C0, C0Inv]; rw [hSubMul]
      simp only [φF, Matrix.submatrix_apply, equiv_cast_symm_eq, Equiv.cast_apply, cast_cast, cast_eq]
  · constructor
    · ext xO xI
      rw [hReF, (hT3_m1 k).1, (hT2_mOther 1 (by decide) k).1, (hT1_mat T₀ 1 k).2 (by decide)]
      dsimp only [C1, C1Inv]
      rw [Matrix.submatrix_submatrix]
      have hComp : ∀ (e1 : Dom2 ⟨1, k.succ⟩ ≃ Dom1 ⟨1, k.succ⟩) (e2 : Dom1 ⟨1, k.succ⟩ ≃ Dom ⟨1, k.succ⟩)
          (e3 : Dom2 ⟨1, k.castSucc⟩ ≃ Dom1 ⟨1, k.castSucc⟩) (e4 : Dom1 ⟨1, k.castSucc⟩ ≃ Dom ⟨1, k.castSucc⟩),
          (multiSiteMat T₀ 1 k).submatrix (e2 ∘ e1) (e4 ∘ e3) =
            (multiSiteMat T₀ 1 k).submatrix (e1.trans e2) (e3.trans e4) := fun _ _ _ _ => rfl
      rw [hComp]
      have hC1 : (C ⟨1, k.succ⟩).submatrix id (Equiv.cast (by simp [Dom2, Dom1, theta332ReplaceArmDom]) : Dom2 ⟨1, k.succ⟩ ≃ Dom ⟨1, k.succ⟩) =
          (C ⟨1, k.succ⟩).submatrix id ((Equiv.cast (by simp [Dom2, theta332ReplaceArmDom]) : Dom2 ⟨1, k.succ⟩ ≃ Dom1 ⟨1, k.succ⟩).trans
            (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]) : Dom1 ⟨1, k.succ⟩ ≃ Dom ⟨1, k.succ⟩)) := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.cast_apply, cast_cast]
      have hC1i : (CInv ⟨1, k.castSucc⟩).submatrix (Equiv.cast (by simp [Dom2, Dom1, theta332ReplaceArmDom]) : Dom2 ⟨1, k.castSucc⟩ ≃ Dom ⟨1, k.castSucc⟩) id =
          (CInv ⟨1, k.castSucc⟩).submatrix ((Equiv.cast (by simp [Dom2, theta332ReplaceArmDom]) : Dom2 ⟨1, k.castSucc⟩ ≃ Dom1 ⟨1, k.castSucc⟩).trans
            (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]) : Dom1 ⟨1, k.castSucc⟩ ≃ Dom ⟨1, k.castSucc⟩)) id := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.cast_apply, cast_cast]
      rw [hC1, hC1i, hSubMul]
      simp only [φF, Matrix.submatrix_apply, equiv_cast_symm_eq, Equiv.cast_apply, cast_cast, cast_eq]
    · ext xO xI
      rw [hReF, (hT3_m1 k).2, (hT2_mOther 1 (by decide) k).2, (hT1_mat T₁ 1 k).2 (by decide)]
      dsimp only [C1, C1Inv]
      rw [Matrix.submatrix_submatrix]
      have hComp : ∀ (e1 : Dom2 ⟨1, k.succ⟩ ≃ Dom1 ⟨1, k.succ⟩) (e2 : Dom1 ⟨1, k.succ⟩ ≃ Dom ⟨1, k.succ⟩)
          (e3 : Dom2 ⟨1, k.castSucc⟩ ≃ Dom1 ⟨1, k.castSucc⟩) (e4 : Dom1 ⟨1, k.castSucc⟩ ≃ Dom ⟨1, k.castSucc⟩),
          (multiSiteMat T₁ 1 k).submatrix (e2 ∘ e1) (e4 ∘ e3) =
            (multiSiteMat T₁ 1 k).submatrix (e1.trans e2) (e3.trans e4) := fun _ _ _ _ => rfl
      rw [hComp]
      have hC1 : (C ⟨1, k.succ⟩).submatrix id (Equiv.cast (by simp [Dom2, Dom1, theta332ReplaceArmDom]) : Dom2 ⟨1, k.succ⟩ ≃ Dom ⟨1, k.succ⟩) =
          (C ⟨1, k.succ⟩).submatrix id ((Equiv.cast (by simp [Dom2, theta332ReplaceArmDom]) : Dom2 ⟨1, k.succ⟩ ≃ Dom1 ⟨1, k.succ⟩).trans
            (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]) : Dom1 ⟨1, k.succ⟩ ≃ Dom ⟨1, k.succ⟩)) := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.cast_apply, cast_cast]
      have hC1i : (CInv ⟨1, k.castSucc⟩).submatrix (Equiv.cast (by simp [Dom2, Dom1, theta332ReplaceArmDom]) : Dom2 ⟨1, k.castSucc⟩ ≃ Dom ⟨1, k.castSucc⟩) id =
          (CInv ⟨1, k.castSucc⟩).submatrix ((Equiv.cast (by simp [Dom2, theta332ReplaceArmDom]) : Dom2 ⟨1, k.castSucc⟩ ≃ Dom1 ⟨1, k.castSucc⟩).trans
            (Equiv.cast (by simp [Dom1, theta332ReplaceArmDom]) : Dom1 ⟨1, k.castSucc⟩ ≃ Dom ⟨1, k.castSucc⟩)) id := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.cast_apply, cast_cast]
      rw [hC1, hC1i, hSubMul]
      simp only [φF, Matrix.submatrix_apply, equiv_cast_symm_eq, Equiv.cast_apply, cast_cast, cast_eq]
  · constructor
    · ext xO xI
      rw [hReF, (hT3_mOther 2 (by decide) k).1, (hT2_mOther 2 (by decide) k).1, (hT1_mat T₀ 2 k).1 rfl]
      simp only [φF, Matrix.submatrix_apply, equiv_cast_symm_eq, Equiv.cast_apply, cast_cast, cast_eq]
    · ext xO xI
      rw [hReF, (hT3_mOther 2 (by decide) k).2, (hT2_mOther 2 (by decide) k).2, (hT1_mat T₁ 2 k).1 rfl]
      simp only [φF, Matrix.submatrix_apply, equiv_cast_symm_eq, Equiv.cast_apply, cast_cast, cast_eq]

/-- Restrict a block-diagonal `Θ(3,3,2)` tensor network to a single block tuple `β : ∀ a, B a`. -/
private def restrictBlock {B : Fin 3 → Type}
    {dim : ∀ a : Fin 3, B a → Fin (theta332ArmLen a + 1) → ℕ}
    (T : ∀ e, HNTensorK K (fun l => Σ b : B l.1, Fin (dim l.1 b l.2)) (multiArmThetaInc 3 theta332ArmLen e))
    (β : ∀ a : Fin 3, B a) :
    ∀ e, HNTensorK K (fun l => Fin (dim l.1 (β l.1) l.2)) (multiArmThetaInc 3 theta332ArmLen e) :=
  fun e x => T e (fun leg => ⟨β leg.1.1, x leg⟩)

/-- **Separate-Hub Block Selection Lemma (`18c-singular-arms.md` Theorem 3):**
For any block-diagonal separating twin `(T₀, T₁)` on `Θ(3,3,2)` over a separate-hub suite `Prem`,
there exists a single block tuple `β : ∀ a : Fin 3, B a` whose restriction `(restrictBlock T₀ β,
restrictBlock T₁ β)` still separates `Prem` from `evalFullTNK`, with positive dimensions `1 ≤ dim a (β a) j`
on every wire. -/
private lemma separateHub_blockDiag_select
    {B : Fin 3 → Type} [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {dim : ∀ a : Fin 3, B a → Fin (theta332ArmLen a + 1) → ℕ}
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hNoBoth : ∀ A ∈ Prem, ¬ (MultiArmSite.src ∈ A ∧ MultiArmSite.snk ∈ A))
    (T₀ T₁ : ∀ e, HNTensorK K (fun l => Σ b : B l.1, Fin (dim l.1 b l.2)) (multiArmThetaInc 3 theta332ArmLen e))
    (hBD₀ : ∀ (a : Fin 3) (k : Fin (theta332ArmLen a)) (b₁ b₀ : B a)
      (i₁ : Fin (dim a b₁ k.succ)) (i₀ : Fin (dim a b₀ k.castSucc)),
      b₁ ≠ b₀ → multiSiteMat T₀ a k ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0)
    (hBD₁ : ∀ (a : Fin 3) (k : Fin (theta332ArmLen a)) (b₁ b₀ : B a)
      (i₁ : Fin (dim a b₁ k.succ)) (i₀ : Fin (dim a b₀ k.castSucc)),
      b₁ ≠ b₀ → multiSiteMat T₁ a k ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0)
    (hPrem : ∀ A ∈ Prem,
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A))
    (hGap : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₀ ∅ ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₁ ∅) :
    ∃ β : ∀ a : Fin 3, B a,
      (∀ (a : Fin 3) (j : Fin (theta332ArmLen a + 1)), 1 ≤ dim a (β a) j) ∧
      (∀ A ∈ Prem,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (restrictBlock T₀ β) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (restrictBlock T₁ β) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (restrictBlock T₀ β) ∅ ≠
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (restrictBlock T₁ β) ∅ := by
  let Dom : MultiArmLeg 3 theta332ArmLen → Type := fun l => Σ b : B l.1, Fin (dim l.1 b l.2)
  have hSiteZero : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e)),
      (∀ (a : Fin 3) (k : Fin (theta332ArmLen a)) (b₁ b₀ : B a) (i₁ : Fin (dim a b₁ k.succ)) (i₀ : Fin (dim a b₀ k.castSucc)),
        b₁ ≠ b₀ → multiSiteMat T a k ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0) →
      ∀ (a : Fin 3) (k : Fin (theta332ArmLen a)) (y : LegAssign Dom (multiArmThetaInc 3 theta332ArmLen (.site a k))),
        (y ⟨⟨a, k.succ⟩, by simp [multiArmThetaInc]⟩).1 ≠ (y ⟨⟨a, k.castSucc⟩, by simp [multiArmThetaInc]⟩).1 →
        T (.site a k) y = 0 := fun T hBD a k y hNe => by
    have hEq : T (.site a k) y =
        multiSiteMat T a k (y ⟨⟨a, k.succ⟩, by simp [multiArmThetaInc]⟩) (y ⟨⟨a, k.castSucc⟩, by simp [multiArmThetaInc]⟩) := by
      simp only [multiSiteMat]; congr 1; funext ⟨lv, hlv⟩
      by_cases hO : lv = ⟨a, k.succ⟩
      · subst hO; simp only [↓reduceDIte]; rfl
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hI := hlv.resolve_right hO; subst hI; simp only [hO, ↓reduceDIte]; rfl
    rw [hEq]; exact hBD a k _ _ _ _ hNe
  -- Step 1: On any separate-hub scope `A`, `evalSubTNK (restrictBlock T β) A` equals `evalSubTNK T A` evaluated at `β`.
  have hRestrictSub : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e)),
      (∀ (a : Fin 3) (k : Fin (theta332ArmLen a)) (b₁ b₀ : B a) (i₁ : Fin (dim a b₁ k.succ)) (i₀ : Fin (dim a b₀ k.castSucc)),
        b₁ ≠ b₀ → multiSiteMat T a k ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0) →
      ∀ (A : Finset (MultiArmSite 3 theta332ArmLen)), ¬ (MultiArmSite.src ∈ A ∧ MultiArmSite.snk ∈ A) →
      ∀ (β : ∀ a : Fin 3, B a) (x : LegAssign (fun l => Fin (dim l.1 (β l.1) l.2)) (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)),
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) (restrictBlock T β) A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) x =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)
          (fun leg => ⟨β leg.1.1, x leg⟩) := fun T hBD A hSep β x => by
    let O := boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A
    let IntA := A.biUnion (multiArmThetaInc 3 theta332ArmLen) \ O
    let embedW : LegAssign (fun l => Fin (dim l.1 (β l.1) l.2)) IntA → LegAssign Dom IntA :=
      fun w leg => ⟨β leg.1.1, w leg⟩
    have hEmbInj : Function.Injective embedW := fun w₁ w₂ h => funext fun leg =>
      eq_of_heq (Sigma.mk.inj (congrFun h leg)).2
    unfold evalSubTNK
    change (∑ w : LegAssign (fun l => Fin (dim l.1 (β l.1) l.2)) IntA, _) = ∑ w : LegAssign Dom IntA, _
    rw [(Finset.sum_subset (Finset.subset_univ (Finset.univ.image embedW)) fun w _ hwNot => ?_).symm,
        Finset.sum_image (fun _ _ _ _ h => hEmbInj h)]
    · refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun e _ => ?_
      dsimp only [restrictBlock]; congr 1; funext leg
      by_cases hO : leg.1 ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A
      · simp only [hO, ↓reduceDIte]
      · simp only [hO, ↓reduceDIte, embedW]
    · -- Since `w ∉ image embedW`, some internal leg `⟨a, j⟩ ∈ IntA` has `(w leg).1 ≠ β a`.
      have hEx : ∃ leg : ↥IntA, (w leg).1 ≠ β leg.1.1 := by
        by_contra hAll; push Not at hAll
        apply hwNot; refine Finset.mem_image.mpr ⟨fun leg => cast (congrArg (fun b => Fin (dim leg.1.1 b leg.1.2)) (hAll leg)) (w leg).2, Finset.mem_univ _, funext fun leg => ?_⟩
        dsimp only [embedW]; exact Sigma.ext (hAll leg).symm (cast_heq _ _)
      rcases hEx with ⟨⟨⟨a, j⟩, hInt0⟩, hNe0⟩
      -- Helper: extract block of a leg in the glue assignment `val l`
      let val : ∀ (l : MultiArmLeg 3 theta332ArmLen), l ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) → Dom l :=
        fun l hl => if hO : l ∈ O then ⟨β l.1, x ⟨l, hO⟩⟩ else w ⟨l, Finset.mem_sdiff.mpr ⟨hl, hO⟩⟩
      have hKillSite : ∀ (a' : Fin 3) (k : Fin (theta332ArmLen a')) (hIn : MultiArmSite.site a' k ∈ A)
          (j₁ j₀ : Fin (theta332ArmLen a' + 1)) (hj₁ : j₁ = k.succ) (hj₀ : j₀ = k.castSucc)
          (h1 : (⟨a', j₁⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen))
          (h0 : (⟨a', j₀⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen)),
          (val ⟨a', j₁⟩ h1).1 ≠ (val ⟨a', j₀⟩ h0).1 →
          (∏ e : ↥A, T e.1 (fun leg =>
            if h : leg.1 ∈ boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A then ⟨β leg.1.1, x ⟨leg.1, h⟩⟩
            else w ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)) = 0 := by
        rintro a' k hIn _ _ rfl rfl h1 h0 hNeS
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨.site a' k, hIn⟩) (hSiteZero T hBD a' k _ hNeS)
      have hMemO : ∀ (l : MultiArmLeg 3 theta332ArmLen) (e₁ e₂ : MultiArmSite 3 theta332ArmLen),
          e₁ ∈ A → e₂ ∉ A → l ∈ multiArmThetaInc 3 theta332ArmLen e₁ → l ∈ multiArmThetaInc 3 theta332ArmLen e₂ → l ∈ O :=
        fun l e₁ e₂ h1 h2 hl1 hl2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₁, h1, hl1⟩, ⟨e₂, h2, hl2⟩⟩
      have hBothIn : ∀ (l : MultiArmLeg 3 theta332ArmLen) (e₁ e₂ : MultiArmSite 3 theta332ArmLen),
          l ∈ IntA → l ∈ multiArmThetaInc 3 theta332ArmLen e₁ → l ∈ multiArmThetaInc 3 theta332ArmLen e₂ →
          (∀ e, l ∈ multiArmThetaInc 3 theta332ArmLen e ↔ e = e₁ ∨ e = e₂) → e₁ ∈ A ∧ e₂ ∈ A := fun l e₁ e₂ hI hl1 hl2 hOnly => by
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hI).1 with ⟨e, heA, hle⟩
        have hNotO := (Finset.mem_sdiff.mp hI).2
        have hAll : ∀ e', l ∈ multiArmThetaInc 3 theta332ArmLen e' → e' ∈ A := fun e' hle' => by
          by_contra hNot; exact hNotO (hMemO l e e' heA hNot hle hle')
        exact ⟨hAll e₁ hl1, hAll e₂ hl2⟩
      have hValInt : (val ⟨a, j⟩ (Finset.mem_sdiff.mp hInt0).1).1 ≠ β a := by
        dsimp only [val]; simp [(Finset.mem_sdiff.mp hInt0).2]; exact hNe0
      have hValO : ∀ (l : MultiArmLeg 3 theta332ArmLen) (hl : l ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen)),
          l ∈ O → (val l hl).1 = β l.1 := fun l hl hO => by simp [val, hO]
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      rcases ha3 with rfl | rfl | rfl
      · -- Arm 0 (`length 2`)
        have hj3 : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ := by fin_cases j <;> simp
        rcases hj3 with rfl | rfl | rfl
        · have hB := hBothIn ⟨0, ⟨0, by decide⟩⟩ .src (.site 0 ⟨0, by decide⟩) hInt0 (by decide) (by decide)
            (fun e => by cases e with | src => decide | snk => decide | site a' k' => fin_cases a' <;> fin_cases k' <;> decide)
          have hNoSnk : MultiArmSite.snk ∉ A := fun h => hSep ⟨hB.1, h⟩
          have hMem01 : (⟨0, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
            Finset.mem_biUnion.mpr ⟨_, hB.2, by decide⟩
          by_cases h01 : MultiArmSite.site 0 ⟨1, by decide⟩ ∈ A
          · have hO2 : (⟨0, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .snk h01 hNoSnk (by decide) (by decide)
            have hMem02 : (⟨0, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
              Finset.mem_biUnion.mpr ⟨_, h01, by decide⟩
            by_cases hMid : (val ⟨0, ⟨1, by decide⟩⟩ hMem01).1 = β 0
            · exact hKillSite 0 ⟨0, by decide⟩ hB.2 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hMem01 (Finset.mem_sdiff.mp hInt0).1
                (by rw [hMid]; exact hValInt.symm)
            · exact hKillSite 0 ⟨1, by decide⟩ h01 ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl hMem02 hMem01
                (by rw [hValO _ hMem02 hO2]; exact Ne.symm hMid)
          · have hO1 : (⟨0, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ (.site 0 ⟨1, by decide⟩) hB.2 h01 (by decide) (by decide)
            exact hKillSite 0 ⟨0, by decide⟩ hB.2 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hMem01 (Finset.mem_sdiff.mp hInt0).1
              (by rw [hValO _ hMem01 hO1]; exact hValInt.symm)
        · have hB := hBothIn ⟨0, ⟨1, by decide⟩⟩ (.site 0 ⟨0, by decide⟩) (.site 0 ⟨1, by decide⟩) hInt0 (by decide) (by decide)
            (fun e => by cases e with | src => decide | snk => decide | site a' k' => fin_cases a' <;> fin_cases k' <;> decide)
          by_cases hSrc : MultiArmSite.src ∈ A
          · have hO2 : (⟨0, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .snk hB.2 (fun h => hSep ⟨hSrc, h⟩) (by decide) (by decide)
            have hMem02 : (⟨0, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
              Finset.mem_biUnion.mpr ⟨_, hB.2, by decide⟩
            exact hKillSite 0 ⟨1, by decide⟩ hB.2 ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl hMem02 (Finset.mem_sdiff.mp hInt0).1
              (by rw [hValO _ hMem02 hO2]; exact hValInt.symm)
          · have hO0 : (⟨0, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .src hB.1 hSrc (by decide) (by decide)
            have hMem00 : (⟨0, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
              Finset.mem_biUnion.mpr ⟨_, hB.1, by decide⟩
            exact hKillSite 0 ⟨0, by decide⟩ hB.1 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl (Finset.mem_sdiff.mp hInt0).1 hMem00
              (by rw [hValO _ hMem00 hO0]; exact hValInt)
        · have hB := hBothIn ⟨0, ⟨2, by decide⟩⟩ (.site 0 ⟨1, by decide⟩) .snk hInt0 (by decide) (by decide)
            (fun e => by cases e with | src => decide | snk => decide | site a' k' => fin_cases a' <;> fin_cases k' <;> decide)
          have hNoSrc : MultiArmSite.src ∉ A := fun h => hSep ⟨h, hB.2⟩
          have hMem01 : (⟨0, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
            Finset.mem_biUnion.mpr ⟨_, hB.1, by decide⟩
          by_cases h00 : MultiArmSite.site 0 ⟨0, by decide⟩ ∈ A
          · have hO0 : (⟨0, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .src h00 hNoSrc (by decide) (by decide)
            have hMem00 : (⟨0, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
              Finset.mem_biUnion.mpr ⟨_, h00, by decide⟩
            by_cases hMid : (val ⟨0, ⟨1, by decide⟩⟩ hMem01).1 = β 0
            · exact hKillSite 0 ⟨1, by decide⟩ hB.1 ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl (Finset.mem_sdiff.mp hInt0).1 hMem01
                (by rw [hMid]; exact hValInt)
            · exact hKillSite 0 ⟨0, by decide⟩ h00 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hMem01 hMem00
                (by rw [hValO _ hMem00 hO0]; exact hMid)
          · have hO1 : (⟨0, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ (.site 0 ⟨0, by decide⟩) hB.1 h00 (by decide) (by decide)
            exact hKillSite 0 ⟨1, by decide⟩ hB.1 ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl (Finset.mem_sdiff.mp hInt0).1 hMem01
              (by rw [hValO _ hMem01 hO1]; exact hValInt)
      · -- Arm 1 (`length 2`)
        have hj3 : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ := by fin_cases j <;> simp
        rcases hj3 with rfl | rfl | rfl
        · have hB := hBothIn ⟨1, ⟨0, by decide⟩⟩ .src (.site 1 ⟨0, by decide⟩) hInt0 (by decide) (by decide)
            (fun e => by cases e with | src => decide | snk => decide | site a' k' => fin_cases a' <;> fin_cases k' <;> decide)
          have hNoSnk : MultiArmSite.snk ∉ A := fun h => hSep ⟨hB.1, h⟩
          have hMem11 : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
            Finset.mem_biUnion.mpr ⟨_, hB.2, by decide⟩
          by_cases h11 : MultiArmSite.site 1 ⟨1, by decide⟩ ∈ A
          · have hO2 : (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .snk h11 hNoSnk (by decide) (by decide)
            have hMem12 : (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
              Finset.mem_biUnion.mpr ⟨_, h11, by decide⟩
            by_cases hMid : (val ⟨1, ⟨1, by decide⟩⟩ hMem11).1 = β 1
            · exact hKillSite 1 ⟨0, by decide⟩ hB.2 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hMem11 (Finset.mem_sdiff.mp hInt0).1
                (by rw [hMid]; exact hValInt.symm)
            · exact hKillSite 1 ⟨1, by decide⟩ h11 ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl hMem12 hMem11
                (by rw [hValO _ hMem12 hO2]; exact Ne.symm hMid)
          · have hO1 : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ (.site 1 ⟨1, by decide⟩) hB.2 h11 (by decide) (by decide)
            exact hKillSite 1 ⟨0, by decide⟩ hB.2 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hMem11 (Finset.mem_sdiff.mp hInt0).1
              (by rw [hValO _ hMem11 hO1]; exact hValInt.symm)
        · have hB := hBothIn ⟨1, ⟨1, by decide⟩⟩ (.site 1 ⟨0, by decide⟩) (.site 1 ⟨1, by decide⟩) hInt0 (by decide) (by decide)
            (fun e => by cases e with | src => decide | snk => decide | site a' k' => fin_cases a' <;> fin_cases k' <;> decide)
          by_cases hSrc : MultiArmSite.src ∈ A
          · have hO2 : (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .snk hB.2 (fun h => hSep ⟨hSrc, h⟩) (by decide) (by decide)
            have hMem12 : (⟨1, ⟨2, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
              Finset.mem_biUnion.mpr ⟨_, hB.2, by decide⟩
            exact hKillSite 1 ⟨1, by decide⟩ hB.2 ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl hMem12 (Finset.mem_sdiff.mp hInt0).1
              (by rw [hValO _ hMem12 hO2]; exact hValInt.symm)
          · have hO0 : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .src hB.1 hSrc (by decide) (by decide)
            have hMem10 : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
              Finset.mem_biUnion.mpr ⟨_, hB.1, by decide⟩
            exact hKillSite 1 ⟨0, by decide⟩ hB.1 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl (Finset.mem_sdiff.mp hInt0).1 hMem10
              (by rw [hValO _ hMem10 hO0]; exact hValInt)
        · have hB := hBothIn ⟨1, ⟨2, by decide⟩⟩ (.site 1 ⟨1, by decide⟩) .snk hInt0 (by decide) (by decide)
            (fun e => by cases e with | src => decide | snk => decide | site a' k' => fin_cases a' <;> fin_cases k' <;> decide)
          have hNoSrc : MultiArmSite.src ∉ A := fun h => hSep ⟨h, hB.2⟩
          have hMem11 : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
            Finset.mem_biUnion.mpr ⟨_, hB.1, by decide⟩
          by_cases h10 : MultiArmSite.site 1 ⟨0, by decide⟩ ∈ A
          · have hO0 : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .src h10 hNoSrc (by decide) (by decide)
            have hMem10 : (⟨1, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
              Finset.mem_biUnion.mpr ⟨_, h10, by decide⟩
            by_cases hMid : (val ⟨1, ⟨1, by decide⟩⟩ hMem11).1 = β 1
            · exact hKillSite 1 ⟨1, by decide⟩ hB.1 ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl (Finset.mem_sdiff.mp hInt0).1 hMem11
                (by rw [hMid]; exact hValInt)
            · exact hKillSite 1 ⟨0, by decide⟩ h10 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hMem11 hMem10
                (by rw [hValO _ hMem10 hO0]; exact hMid)
          · have hO1 : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ (.site 1 ⟨0, by decide⟩) hB.1 h10 (by decide) (by decide)
            exact hKillSite 1 ⟨1, by decide⟩ hB.1 ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl (Finset.mem_sdiff.mp hInt0).1 hMem11
              (by rw [hValO _ hMem11 hO1]; exact hValInt)
      · -- Arm 2 (`length 1`)
        have hj2 : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by fin_cases j <;> simp
        rcases hj2 with rfl | rfl
        · have hB := hBothIn ⟨2, ⟨0, by decide⟩⟩ .src (.site 2 ⟨0, by decide⟩) hInt0 (by decide) (by decide)
            (fun e => by cases e with | src => decide | snk => decide | site a' k' => fin_cases a' <;> fin_cases k' <;> decide)
          have hO1 : (⟨2, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .snk hB.2 (fun h => hSep ⟨hB.1, h⟩) (by decide) (by decide)
          have hMem21 : (⟨2, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
            Finset.mem_biUnion.mpr ⟨_, hB.2, by decide⟩
          exact hKillSite 2 ⟨0, by decide⟩ hB.2 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hMem21 (Finset.mem_sdiff.mp hInt0).1
            (by rw [hValO _ hMem21 hO1]; exact hValInt.symm)
        · have hB := hBothIn ⟨2, ⟨1, by decide⟩⟩ (.site 2 ⟨0, by decide⟩) .snk hInt0 (by decide) (by decide)
            (fun e => by cases e with | src => decide | snk => decide | site a' k' => fin_cases a' <;> fin_cases k' <;> decide)
          have hO0 : (⟨2, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ O := hMemO _ _ .src hB.1 (fun h => hSep ⟨h, hB.2⟩) (by decide) (by decide)
          have hMem20 : (⟨2, ⟨0, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ A.biUnion (multiArmThetaInc 3 theta332ArmLen) :=
            Finset.mem_biUnion.mpr ⟨_, hB.1, by decide⟩
          exact hKillSite 2 ⟨0, by decide⟩ hB.1 ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl (Finset.mem_sdiff.mp hInt0).1 hMem20
            (by rw [hValO _ hMem20 hO0]; exact hValInt)
  -- Step 2: `evalFullTNK T ∅ emptyLegAssign = ∑ β, evalFullTNK (restrictBlock T β) ∅ emptyLegAssign`.
  have hFullSum : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e)),
      (∀ (a : Fin 3) (k : Fin (theta332ArmLen a)) (b₁ b₀ : B a) (i₁ : Fin (dim a b₁ k.succ)) (i₀ : Fin (dim a b₀ k.castSucc)),
        b₁ ≠ b₀ → multiSiteMat T a k ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0) →
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T ∅ emptyLegAssign =
        ∑ β : (∀ a : Fin 3, B a),
          evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (restrictBlock T β) ∅ emptyLegAssign := fun T hBD => by
    let IntU := (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).biUnion (multiArmThetaInc 3 theta332ArmLen) \ ∅
    have hLeg0Int : ∀ a : Fin 3, (⟨a, ⟨0, Nat.zero_lt_succ _⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntU := fun a =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.src, Finset.mem_univ _, by fin_cases a <;> decide⟩, Finset.notMem_empty _⟩
    let embedFull : (Σ β : (∀ a : Fin 3, B a), LegAssign (fun l => Fin (dim l.1 (β l.1) l.2)) IntU) → LegAssign Dom IntU :=
      fun p leg => ⟨p.1 leg.1.1, p.2 leg⟩
    have hEmbFullInj : Function.Injective embedFull := by
      rintro ⟨β₁, w₁⟩ ⟨β₂, w₂⟩ hEq
      have hβ : β₁ = β₂ := funext fun a =>
        (Sigma.mk.inj (congrFun hEq ⟨⟨a, ⟨0, Nat.zero_lt_succ _⟩⟩, hLeg0Int a⟩)).1
      subst hβ
      exact Sigma.ext rfl (heq_of_eq (funext fun leg => eq_of_heq (Sigma.mk.inj (congrFun hEq leg)).2))
    let g : LegAssign Dom IntU → K := fun w =>
      ∏ e : ↥(Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)),
        T e.1 (fun leg =>
          if h : leg.1 ∈ (∅ : Finset _) then emptyLegAssign ⟨leg.1, h⟩
          else w ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)
    have hSumEq : (∑ w : LegAssign Dom IntU, g w) =
        ∑ p : (Σ β : (∀ a : Fin 3, B a), LegAssign (fun l => Fin (dim l.1 (β l.1) l.2)) IntU), g (embedFull p) := by
      rw [← Finset.sum_image (f := g) (g := embedFull) (fun _ _ _ _ h => hEmbFullInj h)]
      refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image embedFull)) fun w _ hwNot => ?_).symm
      let β : ∀ a : Fin 3, B a := fun a => (w ⟨⟨a, ⟨0, Nat.zero_lt_succ _⟩⟩, hLeg0Int a⟩).1
      have hEx : ∃ leg : ↥IntU, (w leg).1 ≠ β leg.1.1 := by
        by_contra hAll; push Not at hAll
        apply hwNot
        refine Finset.mem_image.mpr ⟨⟨β, fun leg => cast (congrArg (fun b => Fin (dim leg.1.1 b leg.1.2)) (hAll leg)) (w leg).2⟩, Finset.mem_univ _, funext fun leg => ?_⟩
        dsimp only [embedFull]; exact Sigma.ext (hAll leg).symm (cast_heq _ _)
      rcases hEx with ⟨⟨⟨a, j⟩, hInt⟩, hNe⟩
      have hKill : ∀ (a' : Fin 3) (k : Fin (theta332ArmLen a'))
          (j₁ j₀ : Fin (theta332ArmLen a' + 1)) (hj₁ : j₁ = k.succ) (hj₀ : j₀ = k.castSucc)
          (h1 : (⟨a', j₁⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntU)
          (h0 : (⟨a', j₀⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntU),
          (w ⟨⟨a', j₁⟩, h1⟩).1 ≠ (w ⟨⟨a', j₀⟩, h0⟩).1 → g w = 0 := by
        rintro a' k _ _ rfl rfl h1 h0 hNeK
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨.site a' k, Finset.mem_univ _⟩) (hSiteZero T hBD a' k _ (by simpa using hNeK))
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      rcases ha3 with rfl | rfl | rfl
      · have hj3 : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ := by fin_cases j <;> simp
        rcases hj3 with rfl | rfl | rfl
        · exact absurd rfl hNe
        · exact hKill 0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hInt (hLeg0Int 0) hNe
        · have h01Mem : (⟨0, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntU :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.site 0 ⟨0, by decide⟩, Finset.mem_univ _, by decide⟩, Finset.notMem_empty _⟩
          by_cases h1 : (w ⟨⟨0, ⟨1, by decide⟩⟩, h01Mem⟩).1 = β 0
          · exact hKill 0 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl hInt h01Mem (by rw [h1]; exact hNe)
          · exact hKill 0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl h01Mem (hLeg0Int 0) h1
      · have hj3 : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ := by fin_cases j <;> simp
        rcases hj3 with rfl | rfl | rfl
        · exact absurd rfl hNe
        · exact hKill 1 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hInt (hLeg0Int 1) hNe
        · have h11Mem : (⟨1, ⟨1, by decide⟩⟩ : MultiArmLeg 3 theta332ArmLen) ∈ IntU :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.site 1 ⟨0, by decide⟩, Finset.mem_univ _, by decide⟩, Finset.notMem_empty _⟩
          by_cases h1 : (w ⟨⟨1, ⟨1, by decide⟩⟩, h11Mem⟩).1 = β 1
          · exact hKill 1 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl hInt h11Mem (by rw [h1]; exact hNe)
          · exact hKill 1 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl h11Mem (hLeg0Int 1) h1
      · have hj2 : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by fin_cases j <;> simp
        rcases hj2 with rfl | rfl
        · exact absurd rfl hNe
        · exact hKill 2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl hInt (hLeg0Int 2) hNe
    unfold evalFullTNK evalSubTNK
    change (∑ w : LegAssign Dom IntU, g w) = _
    rw [hSumEq, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun e _ => ?_
    rfl
  -- Step 3: Pick `β` with differing full targets; positivity of every wire dim is automatic!
  have hFullDiff : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₀ ∅ emptyLegAssign ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₁ ∅ emptyLegAssign := fun hEq => hGap <| funext fun x => by
    have hx : x = emptyLegAssign := funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)
    rw [hx]; exact hEq
  rw [hFullSum T₀ hBD₀, hFullSum T₁ hBD₁] at hFullDiff
  have hExβ : ∃ β : ∀ a : Fin 3, B a,
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (restrictBlock T₀ β) ∅ emptyLegAssign ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) (restrictBlock T₁ β) ∅ emptyLegAssign := by
    by_contra hAll; push Not at hAll
    exact hFullDiff (Finset.sum_congr rfl fun β _ => hAll β)
  rcases hExβ with ⟨β, hβGap⟩
  refine ⟨β, fun a j => ?_, fun A hA => funext fun x => ?_, fun hEq => hβGap (congrFun hEq emptyLegAssign)⟩
  · by_contra hNotPos
    have hZero : dim a (β a) j = 0 := by omega
    have hEvalZero : ∀ (T : ∀ e, HNTensorK K (fun l => Fin (dim l.1 (β l.1) l.2)) (multiArmThetaInc 3 theta332ArmLen e)),
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T ∅ emptyLegAssign = 0 := fun T => by
      unfold evalFullTNK evalSubTNK
      refine Finset.sum_eq_zero fun w _ => ?_
      have hMem : (⟨a, j⟩ : MultiArmLeg 3 theta332ArmLen) ∈ (Finset.univ : Finset (MultiArmSite 3 theta332ArmLen)).biUnion (multiArmThetaInc 3 theta332ArmLen) \ ∅ := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ?_, Finset.notMem_empty _⟩
        fin_cases a <;> fin_cases j
        · exact ⟨.src, Finset.mem_univ _, by decide⟩
        · exact ⟨.site 0 ⟨0, by decide⟩, Finset.mem_univ _, by decide⟩
        · exact ⟨.snk, Finset.mem_univ _, by decide⟩
        · exact ⟨.src, Finset.mem_univ _, by decide⟩
        · exact ⟨.site 1 ⟨0, by decide⟩, Finset.mem_univ _, by decide⟩
        · exact ⟨.snk, Finset.mem_univ _, by decide⟩
        · exact ⟨.src, Finset.mem_univ _, by decide⟩
        · exact ⟨.snk, Finset.mem_univ _, by decide⟩
      exact Fin.elim0 (cast (congrArg Fin hZero) (w ⟨⟨a, j⟩, hMem⟩))
    exact hβGap (by rw [hEvalZero, hEvalZero])
  · rw [hRestrictSub T₀ hBD₀ A (hNoBoth A hA) β x, hRestrictSub T₁ hBD₁ A (hNoBoth A hA) β x, hPrem A hA]

/-- **HEADLINE THEOREM 4 (`singular332_rankDiff_compress`, `18c-singular-arms.md` Theorem 3):**
On `Θ(3,3,2)` (`multiArmThetaInc 3 theta332ArmLen`) over ANY field `K` and ANY separate-hub suite
`Prem` (no observed-singleton restriction, no paired-cut restriction, no absolute rank bound, and
no hub observation required!), whenever the rank of the *change* `multiSiteMat T₁ a k - multiSiteMat T₀ a k`
at every interior site `(a, k)` is at most `r`, any separating twin `(T₀, T₁)` compresses over the
SAME field `K` to a separating twin `(T'₀, T'₁)` on `Fin (d l)` edge domains satisfying:
- positive wire dimensions `1 ≤ d l` on every wire;
- exact per-wire caps `max 1 (8 * r), max 1 (12 * r), max 1 (8 * r)` along both long arms `a = 0, 1`
  and `max 1 (3 * r)` along the short arm `a = 2` (in particular `d l ≤ max 1 (12 * r)` everywhere);
- and all interior difference ranks `(multiSiteMat T'₁ a k - multiSiteMat T'₀ a k).rank ≤ r` preserved! -/
theorem singular332_rankDiff_compress
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hNoBoth : ∀ A ∈ Prem, ¬ (MultiArmSite.src ∈ A ∧ MultiArmSite.snk ∈ A))
    (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (hPrem : ∀ A ∈ Prem,
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A))
    (hGap : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₀ ∅ ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₁ ∅)
    (r : ℕ)
    (hRkDiff : ∀ (a : Fin 3) (k : Fin (theta332ArmLen a)),
      (multiSiteMat T₁ a k - multiSiteMat T₀ a k).rank ≤ r) :
    ∃ (d : MultiArmLeg 3 theta332ArmLen → ℕ)
      (T'₀ T'₁ : ∀ e, HNTensorK K (fun l => Fin (d l)) (multiArmThetaInc 3 theta332ArmLen e)),
      (∀ A ∈ Prem,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T'₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T'₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T'₀ ∅ ≠
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T'₁ ∅ ∧
      (∀ l, 1 ≤ d l) ∧
      d ⟨0, ⟨0, by decide⟩⟩ ≤ max 1 (8 * r) ∧
      d ⟨0, ⟨1, by decide⟩⟩ ≤ max 1 (12 * r) ∧
      d ⟨0, ⟨2, by decide⟩⟩ ≤ max 1 (8 * r) ∧
      d ⟨1, ⟨0, by decide⟩⟩ ≤ max 1 (8 * r) ∧
      d ⟨1, ⟨1, by decide⟩⟩ ≤ max 1 (12 * r) ∧
      d ⟨1, ⟨2, by decide⟩⟩ ≤ max 1 (8 * r) ∧
      d ⟨2, ⟨0, by decide⟩⟩ ≤ max 1 (3 * r) ∧
      d ⟨2, ⟨1, by decide⟩⟩ ≤ max 1 (3 * r) ∧
      (∀ l, d l ≤ max 1 (12 * r)) ∧
      (∀ (a : Fin 3) (k : Fin (theta332ArmLen a)),
        (multiSiteMat T'₁ a k - multiSiteMat T'₀ a k).rank ≤ r) := by
  -- Step 1: Decompose each of the 3 arms independently into residual + thin blocks.
  rcases twoArrow_rankDiff_blockDecomp
      (multiSiteMat T₀ 0 ⟨0, by decide⟩) (multiSiteMat T₁ 0 ⟨0, by decide⟩)
      (multiSiteMat T₀ 0 ⟨1, by decide⟩) (multiSiteMat T₁ 0 ⟨1, by decide⟩)
      (hRkDiff 0 ⟨0, by decide⟩) (hRkDiff 0 ⟨1, by decide⟩) with
    ⟨B0, _, _, dim0, hCap0, C00, C00i, C01, C01i, C02, C02i, _, hI00, _, hI01, _, hI02, hBD0_0, hBD0_1⟩
  rcases twoArrow_rankDiff_blockDecomp
      (multiSiteMat T₀ 1 ⟨0, by decide⟩) (multiSiteMat T₁ 1 ⟨0, by decide⟩)
      (multiSiteMat T₀ 1 ⟨1, by decide⟩) (multiSiteMat T₁ 1 ⟨1, by decide⟩)
      (hRkDiff 1 ⟨0, by decide⟩) (hRkDiff 1 ⟨1, by decide⟩) with
    ⟨B1, _, _, dim1, hCap1, C10, C10i, C11, C11i, C12, C12i, _, hI10, _, hI11, _, hI12, hBD1_0, hBD1_1⟩
  rcases oneArrow_rankDiff_blockDecomp
      (multiSiteMat T₀ 2 ⟨0, by decide⟩) (multiSiteMat T₁ 2 ⟨0, by decide⟩)
      (hRkDiff 2 ⟨0, by decide⟩) with
    ⟨B2, _, _, dim2, hCap2, C20, C20i, C21, C21i, _, hI20, _, hI21, hBD2_0⟩
  let B : Fin 3 → Type := fun a => match a with | ⟨0, _⟩ => B0 | ⟨1, _⟩ => B1 | ⟨2, _⟩ => B2
  let : ∀ a, Fintype (B a) := fun a => match a with
    | ⟨0, _⟩ => inferInstanceAs (Fintype B0)
    | ⟨1, _⟩ => inferInstanceAs (Fintype B1)
    | ⟨2, _⟩ => inferInstanceAs (Fintype B2)
  let : ∀ a, DecidableEq (B a) := fun a => match a with
    | ⟨0, _⟩ => inferInstanceAs (DecidableEq B0)
    | ⟨1, _⟩ => inferInstanceAs (DecidableEq B1)
    | ⟨2, _⟩ => inferInstanceAs (DecidableEq B2)
  let dim : ∀ a : Fin 3, B a → Fin (theta332ArmLen a + 1) → ℕ := fun a =>
    match a with
    | ⟨0, _⟩ => dim0
    | ⟨1, _⟩ => dim1
    | ⟨2, _⟩ => dim2
  let Dom' : MultiArmLeg 3 theta332ArmLen → Type := fun l => Σ b : B l.1, Fin (dim l.1 b l.2)
  let C : ∀ l, Matrix (Dom' l) (Dom l) K := fun ⟨a, j⟩ =>
    match a, j with
    | ⟨0, _⟩, ⟨0, _⟩ => C00 | ⟨0, _⟩, ⟨1, _⟩ => C01 | ⟨0, _⟩, ⟨2, _⟩ => C02
    | ⟨1, _⟩, ⟨0, _⟩ => C10 | ⟨1, _⟩, ⟨1, _⟩ => C11 | ⟨1, _⟩, ⟨2, _⟩ => C12
    | ⟨2, _⟩, ⟨0, _⟩ => C20 | ⟨2, _⟩, ⟨1, _⟩ => C21
  let CInv : ∀ l, Matrix (Dom l) (Dom' l) K := fun ⟨a, j⟩ =>
    match a, j with
    | ⟨0, _⟩, ⟨0, _⟩ => C00i | ⟨0, _⟩, ⟨1, _⟩ => C01i | ⟨0, _⟩, ⟨2, _⟩ => C02i
    | ⟨1, _⟩, ⟨0, _⟩ => C10i | ⟨1, _⟩, ⟨1, _⟩ => C11i | ⟨1, _⟩, ⟨2, _⟩ => C12i
    | ⟨2, _⟩, ⟨0, _⟩ => C20i | ⟨2, _⟩, ⟨1, _⟩ => C21i
  have hInvL : ∀ l, CInv l * C l = 1 := fun ⟨a, j⟩ => by
    fin_cases a <;> fin_cases j
    · exact hI00
    · exact hI01
    · exact hI02
    · exact hI10
    · exact hI11
    · exact hI12
    · exact hI20
    · exact hI21
  -- Step 2: Apply the simultaneous 8-edge gauge transformation!
  rcases gauge_theta332_allEdges C CInv hInvL Prem T₀ T₁ hPrem hGap with
    ⟨Tg₀, Tg₁, hPremG, hGapG, hMatG⟩
  -- Step 3: Verify block-diagonality of both worlds at all 5 interior sites and select a surviving block tuple `β`!
  have hBD₀ : ∀ (a : Fin 3) (k : Fin (theta332ArmLen a)) (b₁ b₀ : B a)
      (i₁ : Fin (dim a b₁ k.succ)) (i₀ : Fin (dim a b₀ k.castSucc)),
      b₁ ≠ b₀ → multiSiteMat Tg₀ a k ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0 := fun a k b₁ b₀ i₁ i₀ hNe => by
    rw [(hMatG a k).1]
    fin_cases a <;> fin_cases k
    · exact (hBD0_0 b₁ b₀ i₁ i₀ hNe).1
    · exact (hBD0_1 b₁ b₀ i₁ i₀ hNe).1
    · exact (hBD1_0 b₁ b₀ i₁ i₀ hNe).1
    · exact (hBD1_1 b₁ b₀ i₁ i₀ hNe).1
    · exact (hBD2_0 b₁ b₀ i₁ i₀ hNe).1
  have hBD₁ : ∀ (a : Fin 3) (k : Fin (theta332ArmLen a)) (b₁ b₀ : B a)
      (i₁ : Fin (dim a b₁ k.succ)) (i₀ : Fin (dim a b₀ k.castSucc)),
      b₁ ≠ b₀ → multiSiteMat Tg₁ a k ⟨b₁, i₁⟩ ⟨b₀, i₀⟩ = 0 := fun a k b₁ b₀ i₁ i₀ hNe => by
    rw [(hMatG a k).2]
    fin_cases a <;> fin_cases k
    · exact (hBD0_0 b₁ b₀ i₁ i₀ hNe).2
    · exact (hBD0_1 b₁ b₀ i₁ i₀ hNe).2
    · exact (hBD1_0 b₁ b₀ i₁ i₀ hNe).2
    · exact (hBD1_1 b₁ b₀ i₁ i₀ hNe).2
    · exact (hBD2_0 b₁ b₀ i₁ i₀ hNe).2
  rcases separateHub_blockDiag_select Prem hNoBoth Tg₀ Tg₁ hBD₀ hBD₁ hPremG hGapG with
    ⟨β, hPos, hPremB, hGapB⟩
  refine ⟨fun l => dim l.1 (β l.1) l.2, restrictBlock Tg₀ β, restrictBlock Tg₁ β,
    hPremB, hGapB, fun ⟨a, j⟩ => hPos a j,
    (hCap0 (β 0)).1, (hCap0 (β 0)).2.1, (hCap0 (β 0)).2.2,
    (hCap1 (β 1)).1, (hCap1 (β 1)).2.1, (hCap1 (β 1)).2.2,
    (hCap2 (β 2)).1, (hCap2 (β 2)).2, fun ⟨a, j⟩ => ?_, fun a k => ?_⟩
  · fin_cases a <;> fin_cases j
    · exact (hCap0 (β 0)).1.trans (max_le_max_left 1 (by omega))
    · exact (hCap0 (β 0)).2.1
    · exact (hCap0 (β 0)).2.2.trans (max_le_max_left 1 (by omega))
    · exact (hCap1 (β 1)).1.trans (max_le_max_left 1 (by omega))
    · exact (hCap1 (β 1)).2.1
    · exact (hCap1 (β 1)).2.2.trans (max_le_max_left 1 (by omega))
    · exact (hCap2 (β 2)).1.trans (max_le_max_left 1 (by omega))
    · exact (hCap2 (β 2)).2.trans (max_le_max_left 1 (by omega))
  · have hSiteRes : ∀ (T : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta332ArmLen e))
        (iO : Fin (dim a (β a) k.succ)) (iI : Fin (dim a (β a) k.castSucc)),
        multiSiteMat (restrictBlock T β) a k iO iI = multiSiteMat T a k ⟨β a, iO⟩ ⟨β a, iI⟩ := fun T iO iI => by
      simp only [multiSiteMat, restrictBlock]; congr 1; funext ⟨lv, hlv⟩
      by_cases hO : lv = ⟨a, k.succ⟩
      · subst hO; simp only [↓reduceDIte]; rfl
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hI := hlv.resolve_right hO; subst hI; simp only [hO, ↓reduceDIte]; rfl
    have hSubMat : multiSiteMat (restrictBlock Tg₁ β) a k - multiSiteMat (restrictBlock Tg₀ β) a k =
        (C ⟨a, k.succ⟩ * (multiSiteMat T₁ a k - multiSiteMat T₀ a k) * CInv ⟨a, k.castSucc⟩).submatrix
          (Sigma.mk (β a)) (Sigma.mk (β a)) := by
      ext iO iI
      have hG := congrFun (congrFun (show multiSiteMat Tg₁ a k - multiSiteMat Tg₀ a k =
          C ⟨a, k.succ⟩ * (multiSiteMat T₁ a k - multiSiteMat T₀ a k) * CInv ⟨a, k.castSucc⟩ by
            rw [(hMatG a k).2, (hMatG a k).1, ← Matrix.sub_mul, ← Matrix.mul_sub]) ⟨β a, iO⟩) ⟨β a, iI⟩
      rw [Matrix.sub_apply, hSiteRes Tg₁, hSiteRes Tg₀, Matrix.submatrix_apply]
      exact hG
    rw [hSubMat]
    calc ((C ⟨a, k.succ⟩ * (multiSiteMat T₁ a k - multiSiteMat T₀ a k) * CInv ⟨a, k.castSucc⟩).submatrix _ _).rank
        ≤ (C ⟨a, k.succ⟩ * (multiSiteMat T₁ a k - multiSiteMat T₀ a k) * CInv ⟨a, k.castSucc⟩).rank :=
          Matrix.rank_submatrix_le _ _ _
      _ ≤ (C ⟨a, k.succ⟩ * (multiSiteMat T₁ a k - multiSiteMat T₀ a k)).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (multiSiteMat T₁ a k - multiSiteMat T₀ a k).rank :=
          Matrix.rank_mul_le_right _ _
      _ ≤ r := hRkDiff a k

end Singular332RankDiff

end CoupledDumbbellAndSingular332Diff
end R18
end Causality
