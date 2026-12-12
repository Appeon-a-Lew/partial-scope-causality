import Causality.TCPureTheta222AndIntegralNoGo
import Causality.TCDegree2Realification

/-!
# Round 17a (Subfile 2A): Characteristic Transfer, Degree-2 Rational Descent, Nonlinear Chevalley–Warning Vanishing, and the Six-Site `ℝP²` Face Test
(`Causality.R17.CharTransferAndRP2`)

Formalizes all four results from `17a-characteristic-frontier.md` and `17a-rp2-check.py`:

1. **Single-summand non-constant-weight char-`p` → char-`0` / `ℂ` lifting**
   (`unambiguous_lift`, `unambiguous_charP_lift_to_algClosure`, `unambiguous_charP_lift_to_complex`,
   `unambiguous_finiteField_lift_to_algClosure`, `unambiguous_finiteField_lift_to_complex`).
2. **Connected degree-2 graph `ℂ → ℚ` trace-dual descent**
   (`connectedDeg2_charZeroTwin_to_rat`, `connectedDeg2_complexTwin_to_rat`), reusing Modules `#134`
   and `#138`.
3. **Nonlinear finite-field Chevalley–Warning weighted-syndrome vanishing**
   (`sum_pow_lt_card_sub_one`, `degOn`, `weighted_syndrome_sum_zero`,
   `weighted_syndrome_sum_zero_self`, `k6_quadratic_syndrome_sum_zero`).
4. **Six-site `ℝP²` face-test lower bound & exact surviving support counts**
   (`rp2_proportional_entails`, `rp2_live_edges_ge_ten`, `rp2_surviving_support_counts`).
-/

set_option autoImplicit false

namespace Causality.R17.CharTransferAndRP2

open scoped BigOperators
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCRealificationAndAffRel
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCRationalTransportAndFieldAffRelNoGo
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCFieldEquivPointJoinAndSaturatedNoGo
open Causality.TCPureTheta222AndIntegralNoGo
open Causality.TCDegree2Realification

/-! ==========================================================================
## Shared Twin Structure
========================================================================== -/

/-- A separating tensor-network twin over a field `K` on hypergraph `(inc, Prem)`. -/
structure HyperTNTwinK (K : Type) [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) where
  Dom : L → Type
  fin : ∀ l, Fintype (Dom l)
  dec : ∀ l, DecidableEq (Dom l)
  T₁ : ∀ e : E, HNTensorK K Dom (inc e)
  T₂ : ∀ e : E, HNTensorK K Dom (inc e)
  premEq : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2
  fullNeq : evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅

attribute [instance] HyperTNTwinK.fin HyperTNTwinK.dec

theorem HyperTNTwinK.not_hyperTNEntailsK {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK K inc Prem) : ¬ HyperTNEntailsK K inc Prem :=
  fun hEnt => tw.fullNeq (hEnt tw.Dom tw.T₁ tw.T₂ tw.premEq)

private lemma evalFullTNK_ne_iff_empty {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) :
    evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅ ↔
      evalFullTNK inc T₁ ∅ emptyLegAssign ≠ evalFullTNK inc T₂ ∅ emptyLegAssign := by
  refine ⟨fun hNe hEq => hNe (funext fun x => ?_), fun hNe hEq => hNe (congrFun hEq emptyLegAssign)⟩
  have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  rw [hx]; exact hEq

/-! ==========================================================================
## Part 1 — Single-Summand Non-Constant-Weight Characteristic Transfer
========================================================================== -/

section Part1UnambiguousLift

/-- Internal assignments contributing a nonzero product to `evalSubTNK inc T A O x`. -/
noncomputable def nonzeroSummands {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    Finset (LegAssign Dom ((A.biUnion inc) \ O)) := by
  classical
  exact Finset.univ.filter fun w =>
    (∏ e : A, T e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ≠ 0

/-- Single-summand hypothesis: for every premise `(A, O) ∈ Prem` and boundary assignment `x`,
at most one internal assignment yields a nonzero product. -/
def UnambiguousPremises {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (T : ∀ e : E, HNTensorK K Dom (inc e)) : Prop :=
  ∀ p ∈ Prem, ∀ x : LegAssign Dom p.2, (nonzeroSummands inc T p.1 p.2 x).card ≤ 1

/-- In an algebraically closed field `K`, every unit has an `m`-th root for `m > 0`. -/
private lemma exists_pow_eq_units {K : Type*} [Field K] [IsAlgClosed K]
    (c : Kˣ) {m : ℕ} (hm : 0 < m) : ∃ ζ : Kˣ, ζ ^ m = c := by
  let p : Polynomial K := Polynomial.X ^ m - Polynomial.C (c : K)
  have hpNat : p.natDegree = m := by
    dsimp only [p]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]; exact hm
  have hpDeg : p.degree ≠ 0 := fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  rcases IsAlgClosed.exists_root p hpDeg with ⟨ζ, hζ⟩
  have hPow : ζ ^ m = (c : K) := by
    have hEv : Polynomial.eval ζ p = 0 := hζ
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hEv
    exact sub_eq_zero.mp hEv
  have hζNe : ζ ≠ 0 := fun h0 => c.ne_zero (by rw [← hPow, h0, zero_pow (by omega)])
  exact ⟨Units.mk0 ζ hζNe, Units.ext (by simpa using hPow)⟩

/-- In an algebraically closed characteristic-0 field `K`, every `m ≥ 2` admits a nontrivial
`m`-th root of unity `ζ ∈ Kˣ`. -/
private lemma exists_nontrivial_root_of_unity {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {m : ℕ} (hm : 2 ≤ m) : ∃ ζ : Kˣ, ζ ^ m = 1 ∧ ζ ≠ 1 := by
  let f : Polynomial K := ∑ j ∈ Finset.range m, Polynomial.X ^ j
  have hfNat : f.natDegree = m - 1 := by
    have hSplit : f = (∑ j ∈ Finset.range (m - 1), Polynomial.X ^ j) + Polynomial.X ^ (m - 1) := by
      dsimp only [f]; conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact Finset.sum_range_succ _ _
    rw [hSplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_lt]
    exact ⟨by omega, fun j hj => by
      dsimp only [Function.comp_apply]; rw [Polynomial.natDegree_X_pow]; exact Finset.mem_range.mp hj⟩
  have hfDeg : f.degree ≠ 0 := fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  rcases IsAlgClosed.exists_root f hfDeg with ⟨ζ, hζ⟩
  have hSum0 : (∑ j ∈ Finset.range m, ζ ^ j) = 0 := by
    have hEv : (Polynomial.evalRingHom ζ) f = 0 := hζ
    dsimp only [f] at hEv; rw [map_sum] at hEv
    simpa [Polynomial.coe_evalRingHom] using hEv
  have hPow1 : ζ ^ m = 1 := by
    have hGeom : (ζ - 1) * (∑ j ∈ Finset.range m, ζ ^ j) = ζ ^ m - 1 := by
      simpa [mul_comm] using geom_sum_mul ζ m
    rw [hSum0, mul_zero] at hGeom; exact sub_eq_zero.mp hGeom.symm
  have hζNe0 : ζ ≠ 0 := fun h0 => one_ne_zero (by rw [← hPow1, h0, zero_pow (by omega)])
  have hζNe1 : ζ ≠ 1 := fun h1 => by
    rw [h1] at hSum0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hSum0
    exact Nat.cast_ne_zero.mpr (by omega) hSum0
  exact ⟨Units.mk0 ζ hζNe0, Units.ext (by simpa using hPow1), fun hEq => hζNe1 (congrArg Units.val hEq)⟩

/-- Construct a character on `Subgroup.zpowers d` separating `d ≠ 1` from `1`. -/
private lemma exists_monoidHom_zpowers_ne_one {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] {d : G} (hd : d ≠ 1) :
    ∃ χ : Subgroup.zpowers d →* Kˣ, χ ⟨d, Subgroup.mem_zpowers d⟩ ≠ 1 := by
  classical
  have hRep : ∀ x : Subgroup.zpowers d, ∃ k : ℤ, d ^ k = x.val := fun x =>
    Subgroup.mem_zpowers_iff.mp x.2
  -- Pick `ζ ∈ Kˣ` with `ζ ≠ 1` and `∀ k₁ k₂, d ^ k₁ = d ^ k₂ → ζ ^ k₁ = ζ ^ k₂`.
  have hExZeta : ∃ ζ : Kˣ, ζ ≠ 1 ∧ ∀ {k₁ k₂ : ℤ}, d ^ k₁ = d ^ k₂ → ζ ^ k₁ = ζ ^ k₂ := by
    by_cases hTor : ∃ n : ℕ, 0 < n ∧ d ^ n = 1
    · let m := Nat.find hTor
      have hmPos : 0 < m := (Nat.find_spec hTor).1
      have hmPow : d ^ m = 1 := (Nat.find_spec hTor).2
      have hmGe2 : 2 ≤ m := by
        by_contra hlt; have hm1 : m = 1 := by omega
        rw [hm1, pow_one] at hmPow; exact hd hmPow
      rcases exists_nontrivial_root_of_unity (K := K) hmGe2 with ⟨ζ, hζPow, hζNe1⟩
      refine ⟨ζ, hζNe1, fun {k₁ k₂} hEq => ?_⟩
      have hDiff : d ^ (k₁ - k₂) = 1 := by rw [zpow_sub, hEq, mul_inv_cancel]
      let r : ℤ := (k₁ - k₂) % (m : ℤ); let q : ℤ := (k₁ - k₂) / (m : ℤ)
      have hDiv : k₁ - k₂ = (m : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have hrLt : r < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hrPow : d ^ r = 1 := by
        have : d ^ r = d ^ (k₁ - k₂) * ((d ^ m) ^ q)⁻¹ := by
          rw [hDiv, zpow_add, zpow_mul, zpow_natCast, mul_comm ((d ^ m) ^ q), mul_inv_cancel_right]
        rw [this, hDiff, hmPow, one_zpow, inv_one, mul_one]
      have hrZero : r = 0 := by
        by_contra hrNe
        have hrPowN : d ^ r.toNat = 1 := by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrPow
        exact Nat.find_min hTor (show r.toNat < m by omega) ⟨by omega, hrPowN⟩
      have hζDiff : ζ ^ (k₁ - k₂) = 1 := by
        rw [hDiv, hrZero, add_zero, zpow_mul, zpow_natCast, hζPow, one_zpow]
      exact mul_inv_eq_one.mp (by rwa [← zpow_sub])
    · have hTwoNe0 : (2 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
      have hTwoNe1 : (2 : K) ≠ 1 := fun h =>
        (by decide : (2 : ℕ) ≠ 1) (Nat.cast_injective (show ((2 : ℕ) : K) = ((1 : ℕ) : K) by simp [h]))
      refine ⟨Units.mk0 (2 : K) hTwoNe0, fun hEq => hTwoNe1 (congrArg Units.val hEq), fun {k₁ k₂} hEq => ?_⟩
      have hk : k₁ = k₂ := by
        by_contra hNe
        rcases lt_or_gt_of_ne hNe with hlt | hgt
        · exact hTor ⟨(k₂ - k₁).toNat, by omega, by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub, hEq, mul_inv_cancel]⟩
        · exact hTor ⟨(k₁ - k₂).toNat, by omega, by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub, hEq, mul_inv_cancel]⟩
      rw [hk]
  rcases hExZeta with ⟨ζ, hζNe1, hWD⟩
  refine ⟨{ toFun := fun x => ζ ^ (hRep x).choose
            map_one' := by
              have h0 : d ^ (hRep 1).choose = d ^ (0 : ℤ) := by rw [zpow_zero]; exact (hRep 1).choose_spec
              rw [hWD h0, zpow_zero]
            map_mul' := fun x y => by
              have hEq : d ^ (hRep (x * y)).choose = d ^ ((hRep x).choose + (hRep y).choose) := by
                rw [zpow_add, (hRep (x * y)).choose_spec, (hRep x).choose_spec, (hRep y).choose_spec]; rfl
              rw [hWD hEq, zpow_add] }, ?_⟩
  have h1 : d ^ (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose = d ^ (1 : ℤ) := by
    rw [zpow_one]; exact (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose_spec
  change ζ ^ (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose ≠ 1
  rw [hWD h1, zpow_one]; exact hζNe1

/-- Extend a multiplicative character `χ : H →* Kˣ` by one generator `a : G`. -/
private lemma monoidHom_extend_one {K G : Type*} [Field K] [IsAlgClosed K] [CommGroup G]
    (H : Subgroup G) (χ : H →* Kˣ) (a : G) :
    ∃ χ' : (H ⊔ Subgroup.zpowers a : Subgroup G) →* Kˣ,
      ∀ h : H, χ' ⟨h.val, Subgroup.mem_sup_left h.2⟩ = χ h := by
  classical
  have hRep : ∀ x : (H ⊔ Subgroup.zpowers a : Subgroup G), ∃ (h : H) (k : ℤ), h.val * a ^ k = x.val := by
    intro x
    rcases Subgroup.mem_sup.mp x.2 with ⟨h, hh, y, hy, hEq⟩
    rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
    exact ⟨⟨h, hh⟩, k, hEq⟩
  have hExZeta : ∃ ζ : Kˣ, ∀ {h₁ h₂ : H} {k₁ k₂ : ℤ},
      h₁.val * a ^ k₁ = h₂.val * a ^ k₂ → χ h₁ * ζ ^ k₁ = χ h₂ * ζ ^ k₂ := by
    by_cases hRel : ∃ n : ℕ, 0 < n ∧ a ^ n ∈ H
    · let m := Nat.find hRel
      have hmPos : 0 < m := (Nat.find_spec hRel).1
      have hmMem : a ^ m ∈ H := (Nat.find_spec hRel).2
      rcases exists_pow_eq_units (χ ⟨a ^ m, hmMem⟩) hmPos with ⟨ζ, hζPow⟩
      refine ⟨ζ, fun {h₁ h₂ k₁ k₂} hEq => ?_⟩
      have hDiff : a ^ (k₁ - k₂) = h₁.val⁻¹ * h₂.val := by
        rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, hEq, mul_inv_cancel_right]
      have hDiffH : a ^ (k₁ - k₂) ∈ H := hDiff ▸ H.mul_mem (H.inv_mem h₁.2) h₂.2
      let r : ℤ := (k₁ - k₂) % (m : ℤ); let q : ℤ := (k₁ - k₂) / (m : ℤ)
      have hDiv : k₁ - k₂ = (m : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have hrLt : r < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hrMem : a ^ r ∈ H := by
        have : a ^ r = a ^ (k₁ - k₂) * ((a ^ m) ^ q)⁻¹ := by
          rw [hDiv, zpow_add, zpow_mul, zpow_natCast, mul_comm ((a ^ m) ^ q), mul_inv_cancel_right]
        rw [this]; exact H.mul_mem hDiffH (H.inv_mem (H.zpow_mem hmMem q))
      have hrZero : r = 0 := by
        by_contra hrNe
        exact Nat.find_min hRel (show r.toNat < m by omega)
          ⟨by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrMem⟩
      have hDq : k₁ - k₂ = (m : ℤ) * q := by rw [hDiv, hrZero, add_zero]
      have hH21 : h₁⁻¹ * h₂ = ⟨a ^ m, hmMem⟩ ^ q := Subtype.ext (by
        change h₁.val⁻¹ * h₂.val = (a ^ m) ^ q; rw [← hDiff, hDq, zpow_mul, zpow_natCast])
      have hKey : (χ h₁)⁻¹ * χ h₂ = ζ ^ k₁ * (ζ ^ k₂)⁻¹ := by
        rw [← map_inv, ← map_mul, hH21, map_zpow, ← hζPow, ← zpow_natCast, ← zpow_mul, ← hDq, zpow_sub]
      calc χ h₁ * ζ ^ k₁
          = χ h₁ * (ζ ^ k₁ * (ζ ^ k₂)⁻¹) * ζ ^ k₂ := by
              rw [mul_assoc (χ h₁), mul_assoc (ζ ^ k₁), inv_mul_cancel, mul_one]
        _ = χ h₁ * ((χ h₁)⁻¹ * χ h₂) * ζ ^ k₂ := by rw [← hKey]
        _ = χ h₂ * ζ ^ k₂ := by rw [mul_inv_cancel_left]
    · refine ⟨1, fun {h₁ h₂ k₁ k₂} hEq => ?_⟩
      have hDiff : a ^ (k₁ - k₂) = h₁.val⁻¹ * h₂.val := by
        rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, hEq, mul_inv_cancel_right]
      have hDiffH : a ^ (k₁ - k₂) ∈ H := hDiff ▸ H.mul_mem (H.inv_mem h₁.2) h₂.2
      have hk : k₁ = k₂ := by
        by_contra hNe
        rcases lt_or_gt_of_ne hNe with hlt | hgt
        · have hInvH : a ^ (k₂ - k₁) ∈ H := by
            have : a ^ (k₂ - k₁) = (a ^ (k₁ - k₂))⁻¹ := by rw [← zpow_neg, neg_sub]
            rw [this]; exact H.inv_mem hDiffH
          exact hRel ⟨(k₂ - k₁).toNat, by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact hInvH⟩
        · exact hRel ⟨(k₁ - k₂).toNat, by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact hDiffH⟩
      subst hk
      have hEqH : h₁ = h₂ := Subtype.ext (mul_right_cancel hEq)
      rw [hEqH]
  rcases hExZeta with ⟨ζ, hWD⟩
  refine ⟨{ toFun := fun x => χ (hRep x).choose * ζ ^ (hRep x).choose_spec.choose
            map_one' := by
              have h0 : (hRep 1).choose.val * a ^ (hRep 1).choose_spec.choose = (1 : H).val * a ^ (0 : ℤ) := by
                rw [zpow_zero, mul_one]; exact (hRep 1).choose_spec.choose_spec
              rw [hWD h0, map_one, zpow_zero, mul_one]
            map_mul' := fun x y => by
              let hx := (hRep x).choose; let kx := (hRep x).choose_spec.choose
              let hy := (hRep y).choose; let ky := (hRep y).choose_spec.choose
              let hxy := (hRep (x * y)).choose; let kxy := (hRep (x * y)).choose_spec.choose
              have hEq : hxy.val * a ^ kxy = (hx * hy).val * a ^ (kx + ky) := by
                rw [(hRep (x * y)).choose_spec.choose_spec]
                change x.val * y.val = (hx.val * hy.val) * a ^ (kx + ky)
                rw [← (hRep x).choose_spec.choose_spec, ← (hRep y).choose_spec.choose_spec, zpow_add]
                ac_rfl
              change χ hxy * ζ ^ kxy = (χ hx * ζ ^ kx) * (χ hy * ζ ^ ky)
              rw [hWD hEq, map_mul, zpow_add]; ac_rfl }, fun h => ?_⟩
  have hEq : (hRep ⟨h.val, Subgroup.mem_sup_left h.2⟩).choose.val *
      a ^ (hRep ⟨h.val, Subgroup.mem_sup_left h.2⟩).choose_spec.choose = h.val * a ^ (0 : ℤ) := by
    rw [zpow_zero, mul_one]
    exact (hRep ⟨h.val, Subgroup.mem_sup_left h.2⟩).choose_spec.choose_spec
  exact (hWD hEq).trans (by rw [zpow_zero, mul_one])

/-- Extend a multiplicative character `χ : H →* Kˣ` across `Subgroup.closure (S : Set G)`. -/
private lemma monoidHom_extend_finset {K G : Type*} [Field K] [IsAlgClosed K] [CommGroup G]
    (S : Finset G) : ∀ (H : Subgroup G) (χ : H →* Kˣ),
    ∃ χ' : (H ⊔ Subgroup.closure (S : Set G) : Subgroup G) →* Kˣ,
      ∀ h : H, χ' ⟨h.val, Subgroup.mem_sup_left h.2⟩ = χ h := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro H χ
    have hSub : (H ⊔ Subgroup.closure ((∅ : Finset G) : Set G)) = H := by simp [Subgroup.closure_empty]
    exact ⟨{ toFun := fun x => χ ⟨x.val, hSub.le x.2⟩
             map_one' := χ.map_one
             map_mul' := fun x y => χ.map_mul ⟨x.val, hSub.le x.2⟩ ⟨y.val, hSub.le y.2⟩ },
      fun _ => rfl⟩
  | @insert a s _ ih =>
    intro H χ
    rcases monoidHom_extend_one H χ a with ⟨χ₁, hχ₁⟩
    rcases ih (H ⊔ Subgroup.zpowers a) χ₁ with ⟨χ₂, hχ₂⟩
    have hEqSub : (H ⊔ Subgroup.closure ((insert a s : Finset G) : Set G)) =
        ((H ⊔ Subgroup.zpowers a) ⊔ Subgroup.closure (s : Set G)) := by
      apply le_antisymm
      · refine sup_le (le_sup_of_le_left le_sup_left) ((Subgroup.closure_le _).mpr fun x hx => ?_)
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hxs
        · exact Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
        · exact Subgroup.mem_sup_right (Subgroup.subset_closure hxs)
      · refine sup_le (sup_le le_sup_left (Subgroup.zpowers_le.mpr
          (Subgroup.mem_sup_right (Subgroup.subset_closure (by simp)))))
          ((Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_sup_right (Subgroup.subset_closure (by simp [hx])))
    exact ⟨{ toFun := fun x => χ₂ ⟨x.val, hEqSub.le x.2⟩
             map_one' := χ₂.map_one
             map_mul' := fun x y => χ₂.map_mul ⟨x.val, hEqSub.le x.2⟩ ⟨y.val, hEqSub.le y.2⟩ },
      fun h => (hχ₂ ⟨h.val, Subgroup.mem_sup_left h.2⟩).trans (hχ₁ h)⟩

/-- Any non-identity element of `G₀ = Subgroup.closure S` is separated from `1` by a character
`χ : G₀ →* Kˣ`. -/
private lemma exists_monoidHom_ne_one_fg {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] (S : Finset G) {d : Subgroup.closure (S : Set G)} (hd : d ≠ 1) :
    ∃ χ : Subgroup.closure (S : Set G) →* Kˣ, χ d ≠ 1 := by
  rcases exists_monoidHom_zpowers_ne_one (K := K) (fun h => hd (Subtype.ext h)) with ⟨χ₀, hχ₀⟩
  rcases monoidHom_extend_finset S (Subgroup.zpowers d.val) χ₀ with ⟨χ₁, hχ₁⟩
  have hSup : Subgroup.closure (S : Set G) ≤ Subgroup.zpowers d.val ⊔ Subgroup.closure (S : Set G) :=
    le_sup_right
  refine ⟨{ toFun := fun x => χ₁ ⟨x.val, hSup x.2⟩
            map_one' := χ₁.map_one
            map_mul' := fun x y => χ₁.map_mul ⟨x.val, hSup x.2⟩ ⟨y.val, hSup y.2⟩ }, ?_⟩
  exact (hχ₁ ⟨d.val, Subgroup.mem_zpowers d.val⟩).symm ▸ hχ₀

/-- Dedekind's lemma on a finitely generated abelian group `G₀ = Subgroup.closure S₀`. -/
private lemma exists_monoidHom_sum_ne_zero {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] (S₀ : Finset G) :
    ∀ (n : ℕ) (T : Finset (Subgroup.closure (S₀ : Set G))), T.card = n →
      ∀ (c : Subgroup.closure (S₀ : Set G) → K), (∃ g₀ ∈ T, c g₀ ≠ 0) →
      ∃ χ : Subgroup.closure (S₀ : Set G) →* Kˣ, (∑ g ∈ T, c g * (χ g : K)) ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hcard _ ⟨g₀, hg₀, _⟩
    rw [Finset.card_eq_zero.mp hcard] at hg₀; exact (Finset.notMem_empty g₀ hg₀).elim
  | succ n ih =>
    intro T hcard c ⟨g₀, hg₀, hc₀⟩
    by_contra hAll0; push Not at hAll0
    by_cases hOnly : T = {g₀}
    · have h1 := hAll0 1
      rw [hOnly, Finset.sum_singleton] at h1
      simp only [MonoidHom.one_apply, Units.val_one, mul_one] at h1
      exact hc₀ h1
    · have hEx1 : ∃ g₁ ∈ T, g₁ ≠ g₀ := by
        by_contra hNo; push Not at hNo
        exact hOnly (Finset.ext fun g => ⟨fun hg => Finset.mem_singleton.mpr (hNo g hg),
          fun h => Finset.mem_singleton.mp h ▸ hg₀⟩)
      rcases hEx1 with ⟨g₁, hg₁, hg₁Ne⟩
      rcases exists_monoidHom_ne_one_fg (K := K) S₀ (fun h => hg₁Ne (mul_inv_eq_one.mp h).symm) with ⟨χ₀, hχ₀⟩
      have hχ₀Ne : (χ₀ g₀ : K) ≠ (χ₀ g₁ : K) := fun hEq => hχ₀ (Units.ext (by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one, hEq,
          mul_inv_cancel₀ (χ₀ g₁).ne_zero]))
      let c' : Subgroup.closure (S₀ : Set G) → K := fun g => c g * ((χ₀ g : K) - (χ₀ g₁ : K))
      have hCard' : (T.erase g₁).card = n := by have := Finset.card_erase_of_mem hg₁; omega
      rcases ih (T.erase g₁) hCard' c' ⟨g₀, Finset.mem_erase.mpr ⟨hg₁Ne.symm, hg₀⟩,
        mul_ne_zero hc₀ (sub_ne_zero.mpr hχ₀Ne)⟩ with ⟨χ, hχNe⟩
      apply hχNe
      have hComb : (∑ g ∈ T, c g * ((χ₀ * χ) g : K)) - (χ₀ g₁ : K) * (∑ g ∈ T, c g * (χ g : K)) = 0 := by
        rw [hAll0 (χ₀ * χ), hAll0 χ, mul_zero, sub_zero]
      have hRew : (∑ g ∈ T, c g * ((χ₀ * χ) g : K)) - (χ₀ g₁ : K) * (∑ g ∈ T, c g * (χ g : K)) =
          ∑ g ∈ T, c' g * (χ g : K) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_; simp only [MonoidHom.mul_apply, Units.val_mul, c']; ring
      rw [hRew, ← Finset.add_sum_erase T (fun g => c' g * (χ g : K)) hg₁] at hComb
      simpa [c'] using hComb

/-- Lift a single tensor family `T` over `F` (whose nonzero entries lie in `G₀ ≤ Fˣ`) along a
character `χ : G₀ →* Kˣ`, keeping zeros zero. -/
private noncomputable def liftTensorByChar {F K : Type} [Field F] [Field K]
    {E L : Type} {Dom : L → Type} {inc : E → Finset L}
    {G₀ : Subgroup Fˣ} (T : ∀ e : E, HNTensorK F Dom (inc e))
    (hMem : ∀ e y (h : T e y ≠ 0), Units.mk0 (T e y) h ∈ G₀)
    (χ : G₀ →* Kˣ) (e : E) (y : LegAssign Dom (inc e)) : K := by
  classical
  exact if h : T e y = 0 then 0 else (χ ⟨Units.mk0 (T e y) h, hMem e y h⟩ : K)

private lemma liftTensorByChar_eq_zero_iff {F K : Type} [Field F] [Field K]
    {E L : Type} {Dom : L → Type} {inc : E → Finset L}
    {G₀ : Subgroup Fˣ} (T : ∀ e : E, HNTensorK F Dom (inc e))
    (hMem : ∀ e y (h : T e y ≠ 0), Units.mk0 (T e y) h ∈ G₀)
    (χ : G₀ →* Kˣ) (e : E) (y : LegAssign Dom (inc e)) :
    liftTensorByChar T hMem χ e y = 0 ↔ T e y = 0 := by
  classical
  unfold liftTensorByChar
  by_cases h : T e y = 0
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte, iff_false]; exact (χ _).ne_zero

/-- Nonzero product in `T` as a group element in `G₀`, lifted by any `χ : G₀ →* Kˣ`. -/
private lemma prod_liftTensorByChar {F K : Type} [Field F] [Field K]
    {E L : Type} [DecidableEq L] {Dom : L → Type} {inc : E → Finset L}
    {G₀ : Subgroup Fˣ} (T : ∀ e : E, HNTensorK F Dom (inc e))
    (hMem : ∀ e y (h : T e y ≠ 0), Units.mk0 (T e y) h ∈ G₀)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) (w : LegAssign Dom ((A.biUnion inc) \ O))
    (hNz : (∏ e : A, T e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ≠ 0) :
    ∃ g : G₀,
      (g.val : F) = (∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ∧
      ∀ χ : G₀ →* Kˣ,
        (∏ e : A, liftTensorByChar T hMem χ e.val (fun l =>
          if h : l.val ∈ O then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) = (χ g : K) := by
  classical
  have hEach : ∀ e : A, T e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ≠ 0 :=
    fun e h0 => hNz (Finset.prod_eq_zero (Finset.mem_univ e) h0)
  refine ⟨∏ e : A, ⟨Units.mk0 _ (hEach e), hMem e.val _ (hEach e)⟩, ?_, fun χ => ?_⟩
  · change ((Units.coeHom F).comp G₀.subtype) (∏ e : A, ⟨Units.mk0 _ (hEach e), hMem e.val _ (hEach e)⟩) = _
    rw [map_prod]
    rfl
  · change _ = (Units.coeHom K) (χ (∏ e : A, ⟨Units.mk0 _ (hEach e), hMem e.val _ (hEach e)⟩))
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold liftTensorByChar; simp only [hEach e, ↓reduceDIte]; rfl

/-- For a single-summand entry (`card ≤ 1`), `evalSubTNK` either vanishes in both `F` and `K`, or
equals `(g : F)` in `F` and `(χ g : K)` in `K` for a unique `g : G₀`. -/
private lemma evalSubTNK_liftTensorByChar_of_le_one {F K : Type} [Field F] [Field K]
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] {inc : E → Finset L}
    {G₀ : Subgroup Fˣ} (T : ∀ e : E, HNTensorK F Dom (inc e))
    (hMem : ∀ e y (h : T e y ≠ 0), Units.mk0 (T e y) h ∈ G₀)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O)
    (hLe1 : (nonzeroSummands inc T A O x).card ≤ 1) :
    (evalSubTNK inc T A O x = 0 ∧ ∀ χ : G₀ →* Kˣ, evalSubTNK inc (liftTensorByChar T hMem χ) A O x = 0) ∨
    (∃ g : G₀, evalSubTNK inc T A O x = (g.val : F) ∧
      ∀ χ : G₀ →* Kˣ, evalSubTNK inc (liftTensorByChar T hMem χ) A O x = (χ g : K)) := by
  classical
  have hProdZ : ∀ (χ : G₀ →* Kˣ) (w : LegAssign Dom ((A.biUnion inc) \ O)),
      (∏ e : A, liftTensorByChar T hMem χ e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) = 0 ↔
      (∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) = 0 := fun χ w => by
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, liftTensorByChar_eq_zero_iff]
  by_cases hNE : (nonzeroSummands inc T A O x).Nonempty
  · right
    obtain ⟨w₀, hw₀⟩ := hNE
    have hSing : nonzeroSummands inc T A O x = {w₀} := by
      rcases Finset.card_eq_one.mp (le_antisymm hLe1 (Finset.card_pos.mpr ⟨w₀, hw₀⟩)) with ⟨w, hw⟩
      rw [hw] at hw₀ ⊢; rw [Finset.mem_singleton.mp hw₀]
    have hNz := (Finset.mem_filter.mp hw₀).2
    rcases prod_liftTensorByChar (K := K) T hMem A O x w₀ hNz with ⟨g, hgF, hgK⟩
    refine ⟨g, ?_, fun χ => ?_⟩
    · unfold evalSubTNK
      rw [Finset.sum_eq_single w₀ _ (fun h => (h (Finset.mem_univ w₀)).elim), hgF]
      intro w _ hwNe; by_contra hNzW
      have hwMem : w ∈ nonzeroSummands inc T A O x := by
        unfold nonzeroSummands; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hNzW⟩
      rw [hSing, Finset.mem_singleton] at hwMem; exact hwNe hwMem
    · unfold evalSubTNK
      rw [Finset.sum_eq_single w₀ _ (fun h => (h (Finset.mem_univ w₀)).elim), hgK χ]
      intro w _ hwNe; rw [hProdZ]; by_contra hNzW
      have hwMem : w ∈ nonzeroSummands inc T A O x := by
        unfold nonzeroSummands; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hNzW⟩
      rw [hSing, Finset.mem_singleton] at hwMem; exact hwNe hwMem
  · left
    refine ⟨?_, fun χ => ?_⟩
    · unfold evalSubTNK; refine Finset.sum_eq_zero fun w _ => ?_
      by_contra hNzW; exact hNE ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hNzW⟩⟩
    · unfold evalSubTNK; refine Finset.sum_eq_zero fun w _ => ?_
      rw [hProdZ]; by_contra hNzW; exact hNE ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hNzW⟩⟩

/-- **HEADLINE THEOREM 1A (`unambiguous_lift`):**
Over ANY field `F` (including characteristic `p`) and ANY algebraically closed characteristic-0
field `K`, every single-summand separating twin `(T₁, T₂)` lifts to a separating twin `(T'₁, T'₂)`
over `K` with the EXACT same leg domains `Dom` and EXACT same entrywise support. -/
theorem unambiguous_lift
    {F K : Type} [Field F] [Field K] [CharZero K] [IsAlgClosed K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (hU₁ : UnambiguousPremises inc Prem tw.T₁)
    (hU₂ : UnambiguousPremises inc Prem tw.T₂) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK K tw.Dom (inc e)),
      (∀ e y, T'₁ e y = 0 ↔ tw.T₁ e y = 0) ∧
      (∀ e y, T'₂ e y = 0 ↔ tw.T₂ e y = 0) ∧
      (∀ p ∈ Prem, evalSubTNK inc T'₁ p.1 p.2 = evalSubTNK inc T'₂ p.1 p.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  classical
  let entriesOf (T : ∀ e : E, HNTensorK F tw.Dom (inc e)) : Finset Fˣ :=
    Finset.univ.biUnion fun e : E =>
      (Finset.univ.filter (fun y : LegAssign tw.Dom (inc e) => T e y ≠ 0)).attach.image
        fun y => Units.mk0 (T e y.1) (by have hy := y.2; exact (Finset.mem_filter.mp hy).2)
  let S₀ : Finset Fˣ := entriesOf tw.T₁ ∪ entriesOf tw.T₂
  let G₀ := Subgroup.closure (S₀ : Set Fˣ)
  have hMem₁ : ∀ e y (h : tw.T₁ e y ≠ 0), Units.mk0 (tw.T₁ e y) h ∈ G₀ := fun e y h =>
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image.mpr
        ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩⟩, Finset.mem_attach _ _, rfl⟩⟩)))
  have hMem₂ : ∀ e y (h : tw.T₂ e y ≠ 0), Units.mk0 (tw.T₂ e y) h ∈ G₀ := fun e y h =>
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image.mpr
        ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩⟩, Finset.mem_attach _ _, rfl⟩⟩)))
  -- Every character `χ : G₀ →* Kˣ` preserves ALL single-summand premise equalities!
  have hPremAll : ∀ (χ : G₀ →* Kˣ), ∀ p ∈ Prem,
      evalSubTNK inc (liftTensorByChar tw.T₁ hMem₁ χ) p.1 p.2 =
      evalSubTNK inc (liftTensorByChar tw.T₂ hMem₂ χ) p.1 p.2 := by
    intro χ p hp; funext x
    have hEqF := congrFun (tw.premEq p hp) x
    rcases evalSubTNK_liftTensorByChar_of_le_one (K := K) tw.T₁ hMem₁ p.1 p.2 x (hU₁ p hp x) with
      ⟨h1F, h1K⟩ | ⟨g₁, h1F, h1K⟩ <;>
    rcases evalSubTNK_liftTensorByChar_of_le_one (K := K) tw.T₂ hMem₂ p.1 p.2 x (hU₂ p hp x) with
      ⟨h2F, h2K⟩ | ⟨g₂, h2F, h2K⟩
    · rw [h1K χ, h2K χ]
    · exfalso; rw [h1F, h2F] at hEqF; exact g₂.val.ne_zero hEqF.symm
    · exfalso; rw [h1F, h2F] at hEqF; exact g₁.val.ne_zero hEqF
    · have hg : g₁ = g₂ := Subtype.ext (Units.ext (by rw [← h1F, ← h2F, hEqF]))
      rw [h1K χ, h2K χ, hg]
  -- Group full-target nonzero summands by their value in `G₀`.
  let fullGroup (T : ∀ e : E, HNTensorK F tw.Dom (inc e))
      (hMem : ∀ e y (h : T e y ≠ 0), Units.mk0 (T e y) h ∈ G₀) :
      ∃ (S : Finset G₀) (cnt : G₀ → ℕ),
        (∀ Tset : Finset G₀, S ⊆ Tset →
          evalFullTNK inc T ∅ emptyLegAssign = ∑ g ∈ Tset, (cnt g : F) * (g.val : F) ∧
          ∀ χ : G₀ →* Kˣ,
            evalFullTNK inc (liftTensorByChar T hMem χ) ∅ emptyLegAssign =
              ∑ g ∈ Tset, (cnt g : K) * (χ g : K)) := by
    let W := nonzeroSummands inc T Finset.univ ∅ emptyLegAssign
    let val (w : W) : G₀ :=
      (prod_liftTensorByChar (K := K) T hMem Finset.univ ∅ emptyLegAssign w.1 (Finset.mem_filter.mp w.2).2).choose
    have hValF : ∀ w : W, ((val w).val : F) =
        ∏ e : (Finset.univ : Finset E), T e.val (fun l =>
          if h : l.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l.val, h⟩
          else w.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) :=
      fun w => (prod_liftTensorByChar (K := K) T hMem Finset.univ ∅ emptyLegAssign w.1 (Finset.mem_filter.mp w.2).2).choose_spec.1
    have hValK : ∀ (χ : G₀ →* Kˣ) (w : W),
        (∏ e : (Finset.univ : Finset E), liftTensorByChar T hMem χ e.val (fun l =>
          if h : l.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l.val, h⟩
          else w.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        (χ (val w) : K) :=
      fun χ w => (prod_liftTensorByChar (K := K) T hMem Finset.univ ∅ emptyLegAssign w.1 (Finset.mem_filter.mp w.2).2).choose_spec.2 χ
    refine ⟨W.attach.image val, fun g => (W.attach.filter (fun w => val w = g)).card, fun Tset hSub => ⟨?_, fun χ => ?_⟩⟩
    · unfold evalFullTNK evalSubTNK
      rw [← Finset.sum_filter_ne_zero]
      have hFiltF : (Finset.univ.filter fun w =>
          (∏ e : (Finset.univ : Finset E), T e.val (fun l =>
            if h : l.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l.val, h⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ≠ 0) = W := by
        ext w; simp [W, nonzeroSummands]
      rw [hFiltF, ← Finset.sum_attach W,
        Finset.sum_congr rfl (fun w _ => (hValF w).symm),
        ← Finset.sum_fiberwise_of_maps_to (g := val) (t := Tset)
          (fun w hw => hSub (Finset.mem_image_of_mem val hw))]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])]
      simp [nsmul_eq_mul]
    · unfold evalFullTNK evalSubTNK
      rw [← Finset.sum_filter_ne_zero]
      have hFilt : (Finset.univ.filter fun w =>
          (∏ e : (Finset.univ : Finset E), liftTensorByChar T hMem χ e.val (fun l =>
            if h : l.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l.val, h⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ≠ 0) = W := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, nonzeroSummands, ne_eq,
          Finset.prod_eq_zero_iff, liftTensorByChar_eq_zero_iff]
      rw [hFilt, ← Finset.sum_attach W,
        Finset.sum_congr rfl (fun w _ => hValK χ w),
        ← Finset.sum_fiberwise_of_maps_to (g := val) (t := Tset)
          (fun w hw => hSub (Finset.mem_image_of_mem val hw))]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])]
      simp [nsmul_eq_mul]
  rcases fullGroup tw.T₁ hMem₁ with ⟨S₁, cnt₁, hG₁⟩
  rcases fullGroup tw.T₂ hMem₂ with ⟨S₂, cnt₂, hG₂⟩
  let Tset : Finset G₀ := S₁ ∪ S₂
  let cInt (g : G₀) : ℤ := (cnt₁ g : ℤ) - (cnt₂ g : ℤ)
  have hDiffFNe : (∑ g ∈ Tset, (cInt g : F) * (g.val : F)) ≠ 0 := by
    have hEq : (∑ g ∈ Tset, (cInt g : F) * (g.val : F)) =
        evalFullTNK inc tw.T₁ ∅ emptyLegAssign - evalFullTNK inc tw.T₂ ∅ emptyLegAssign := by
      rw [(hG₁ Tset Finset.subset_union_left).1, (hG₂ Tset Finset.subset_union_right).1,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => by simp [cInt, sub_mul]
    rw [hEq]; exact sub_ne_zero.mpr ((evalFullTNK_ne_iff_empty inc tw.T₁ tw.T₂).mp tw.fullNeq)
  obtain ⟨g₀, hg₀Mem, hg₀Nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hDiffFNe
  have hcKNe : (cInt g₀ : K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h0 => hg₀Nz (by rw [h0, Int.cast_zero, zero_mul])
  rcases exists_monoidHom_sum_ne_zero (K := K) S₀ Tset.card Tset rfl (fun g => (cInt g : K))
      ⟨g₀, hg₀Mem, hcKNe⟩ with ⟨χ, hχNe⟩
  refine ⟨liftTensorByChar tw.T₁ hMem₁ χ, liftTensorByChar tw.T₂ hMem₂ χ,
    liftTensorByChar_eq_zero_iff tw.T₁ hMem₁ χ, liftTensorByChar_eq_zero_iff tw.T₂ hMem₂ χ,
    hPremAll χ, ?_⟩
  rw [evalFullTNK_ne_iff_empty]
  intro hEq; apply hχNe
  have hDiffK : (∑ g ∈ Tset, (cInt g : K) * (χ g : K)) =
      evalFullTNK inc (liftTensorByChar tw.T₁ hMem₁ χ) ∅ emptyLegAssign -
      evalFullTNK inc (liftTensorByChar tw.T₂ hMem₂ χ) ∅ emptyLegAssign := by
    rw [(hG₁ Tset Finset.subset_union_left).2 χ, (hG₂ Tset Finset.subset_union_right).2 χ,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by simp [cInt, sub_mul]
  rw [hDiffK, hEq, sub_self]

/-- Characteristic-`p` single-summand lifting to `AlgebraicClosure ℚ` (zero `Analysis`). -/
theorem unambiguous_charP_lift_to_algClosure
    {F : Type} [Field F] {p : ℕ} [CharP F p]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (hU₁ : UnambiguousPremises inc Prem tw.T₁)
    (hU₂ : UnambiguousPremises inc Prem tw.T₂) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK (AlgebraicClosure ℚ) tw.Dom (inc e)),
      (∀ e y, T'₁ e y = 0 ↔ tw.T₁ e y = 0) ∧ (∀ e y, T'₂ e y = 0 ↔ tw.T₂ e y = 0) ∧
      (∀ p ∈ Prem, evalSubTNK inc T'₁ p.1 p.2 = evalSubTNK inc T'₂ p.1 p.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  have _ : (p : F) = 0 := CharP.cast_eq_zero F p
  exact unambiguous_lift tw hU₁ hU₂

/-- Characteristic-`p` single-summand lifting to `ℂ` (zero `Analysis`). -/
theorem unambiguous_charP_lift_to_complex
    {F : Type} [Field F] {p : ℕ} [CharP F p]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (hU₁ : UnambiguousPremises inc Prem tw.T₁)
    (hU₂ : UnambiguousPremises inc Prem tw.T₂) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK ℂ tw.Dom (inc e)),
      (∀ e y, T'₁ e y = 0 ↔ tw.T₁ e y = 0) ∧ (∀ e y, T'₂ e y = 0 ↔ tw.T₂ e y = 0) ∧
      (∀ p ∈ Prem, evalSubTNK inc T'₁ p.1 p.2 = evalSubTNK inc T'₂ p.1 p.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  have _ : (p : F) = 0 := CharP.cast_eq_zero F p
  exact unambiguous_lift tw hU₁ hU₂

/-- Finite-field single-summand lifting to `AlgebraicClosure ℚ`. -/
theorem unambiguous_finiteField_lift_to_algClosure
    {F : Type} [Field F] [Fintype F]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (hU₁ : UnambiguousPremises inc Prem tw.T₁)
    (hU₂ : UnambiguousPremises inc Prem tw.T₂) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK (AlgebraicClosure ℚ) tw.Dom (inc e)),
      (∀ e y, T'₁ e y = 0 ↔ tw.T₁ e y = 0) ∧ (∀ e y, T'₂ e y = 0 ↔ tw.T₂ e y = 0) ∧
      (∀ p ∈ Prem, evalSubTNK inc T'₁ p.1 p.2 = evalSubTNK inc T'₂ p.1 p.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  have _ : 0 < Fintype.card F := Fintype.card_pos
  exact unambiguous_lift tw hU₁ hU₂

/-- Finite-field single-summand lifting to `ℂ`. -/
theorem unambiguous_finiteField_lift_to_complex
    {F : Type} [Field F] [Fintype F]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (hU₁ : UnambiguousPremises inc Prem tw.T₁)
    (hU₂ : UnambiguousPremises inc Prem tw.T₂) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK ℂ tw.Dom (inc e)),
      (∀ e y, T'₁ e y = 0 ↔ tw.T₁ e y = 0) ∧ (∀ e y, T'₂ e y = 0 ↔ tw.T₂ e y = 0) ∧
      (∀ p ∈ Prem, evalSubTNK inc T'₁ p.1 p.2 = evalSubTNK inc T'₂ p.1 p.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  have _ : 0 < Fintype.card F := Fintype.card_pos
  exact unambiguous_lift tw hU₁ hU₂

end Part1UnambiguousLift

/-! ==========================================================================
## Part 2 — Connected Degree-2 Graph `ℂ → ℚ` Trace-Dual Descent
========================================================================== -/

section Part2Deg2ComplexToRat

private lemma deg_le_two_of_isDegTwo {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E} (hDeg : IsDegTwo inc ep₁ ep₂) (l : L) :
    (Finset.univ.filter (fun e : E => l ∈ inc e)).card ≤ 2 := by
  have hSub : Finset.univ.filter (fun e : E => l ∈ inc e) ⊆ {ep₁ l, ep₂ l} := fun e he => by
    simpa [Finset.mem_insert, Finset.mem_singleton] using (hDeg l).2 e |>.mp (Finset.mem_filter.mp he).2
  exact le_trans (Finset.card_le_card hSub) Finset.card_le_two

/-- **HEADLINE THEOREM 2A (`connectedDeg2_charZeroTwin_to_rat`):**
On any degree-2 hypergraph (`IsDegTwo`) with factor-connected exact-boundary premises, any
separating twin over any characteristic-zero field `K` descends (via Module `#134`'s Zariski
residue-field specialization + trace-dual basis tensoring) to a separating twin over `ℚ`. -/
theorem connectedDeg2_charZeroTwin_to_rat
    {K : Type} [Field K] [CharZero K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E} {Prem : Finset (Finset E × Finset L)}
    (hDeg : IsDegTwo inc ep₁ ep₂)
    (hConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hExact : ∀ p ∈ Prem, p.2 = boundaryLegs inc p.1)
    (tw : HyperTNTwinK K inc Prem) :
    Nonempty (HyperTNTwinK ℚ inc Prem) := by
  classical
  have hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2 := fun p hp => by
    rw [hExact p hp]; exact isBoundaryClosedAny_boundaryLegs inc p.1
  have hIntConn : PremInternallyConnected inc Prem := by
    intro p hp B hBmem
    rw [hExact p hp] at hBmem
    rcases Finset.mem_image.mp hBmem with ⟨e₀, he₀, rfl⟩
    refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun e heA =>
      Finset.mem_filter.mpr ⟨heA, ?_⟩
    have hpath := (hConn p hp).2 e₀ he₀ e heA; clear heA
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      by_cases huvEq : u = v
      · subst huvEq; exact ih
      · rcases huv with ⟨huA, hvA, ⟨l, hl⟩⟩
        have hlu : l ∈ inc u := (Finset.mem_inter.mp hl).1
        have hlv : l ∈ inc v := (Finset.mem_inter.mp hl).2
        have hlInt : l ∈ (p.1.biUnion inc) \ boundaryLegs inc p.1 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huA, hlu⟩,
            boundaryLegs_not_mem_of_two_distinct_inside (deg_le_two_of_isDegTwo hDeg l) huA hvA huvEq hlu hlv⟩
        exact ih.tail ⟨huA, hvA, l, hlInt, hlu, hlv⟩
  let twC : ComponentTensorTwin K inc Prem :=
    { Dom := tw.Dom, fin := tw.fin, dec := tw.dec, T₁ := tw.T₁, T₂ := tw.T₂,
      compPremEq := fun p hp B hB => by rw [hIntConn p hp B hB]; exact tw.premEq p hp,
      fullNeq := tw.fullNeq }
  rcases charZeroComponentTwin_to_rat hBnd twC with ⟨twQ⟩
  exact ⟨{
    Dom := twQ.Dom, fin := twQ.fin, dec := twQ.dec, T₁ := twQ.T₁, T₂ := twQ.T₂,
    premEq := fun p hp => funext fun x => by
      rw [evalSubTNK_eq_prod_internalComps, evalSubTNK_eq_prod_internalComps]
      exact Finset.prod_congr rfl fun B hB => congrFun (twQ.compPremEq p hp B hB) x,
    fullNeq := twQ.fullNeq }⟩

/-- **HEADLINE THEOREM 2B (`connectedDeg2_complexTwin_to_rat`):**
Complex-to-rational trace-dual descent on any degree-2 hypergraph with connected exact-boundary
premises. -/
theorem connectedDeg2_complexTwin_to_rat
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E} {Prem : Finset (Finset E × Finset L)}
    (hDeg : IsDegTwo inc ep₁ ep₂)
    (hConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hExact : ∀ p ∈ Prem, p.2 = boundaryLegs inc p.1)
    (tw : HyperTNTwinK ℂ inc Prem) :
    Nonempty (HyperTNTwinK ℚ inc Prem) :=
  connectedDeg2_charZeroTwin_to_rat hDeg hConn hExact tw

end Part2Deg2ComplexToRat

/-! ==========================================================================
## Part 3 — Nonlinear Finite-Field Chevalley–Warning Weighted-Syndrome Vanishing
========================================================================== -/

section Part3ChevalleyWarningSyndrome

private lemma card_units_eq_card_sub_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card Fˣ = Fintype.card F - 1 := by
  let e : Fˣ ≃ { x : F // x ≠ 0 } :=
    ⟨fun u => ⟨u.val, u.ne_zero⟩, fun x => Units.mk0 x.1 x.2, fun _ => Units.ext rfl, fun _ => Subtype.ext rfl⟩
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hFilt : (Finset.univ.filter (fun x : F => x ≠ 0)) = Finset.univ.erase (0 : F) := by
    ext x; simp [Finset.mem_erase]
  rw [hFilt, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]

/-- **HEADLINE THEOREM 3A (`sum_pow_lt_card_sub_one`):**
Over any finite field `F` (`q = Fintype.card F`), `∀ k < q - 1, ∑ x : F, x ^ k = 0` (including `k = 0`). -/
theorem sum_pow_lt_card_sub_one {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : k < Fintype.card F - 1) :
    (∑ x : F, x ^ k) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · simp only [pow_zero, Finset.sum_const, Finset.card_univ]
    rcases addOrderOf_dvd_card (x := (1 : F)) with ⟨m, hm⟩
    rw [hm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  · let e : Fˣ ≃ { x : F // x ∈ Finset.univ.erase (0 : F) } :=
      ⟨fun u => ⟨u.val, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩⟩,
       fun x => Units.mk0 x.1 (Finset.mem_erase.mp x.2).1,
       fun _ => Units.ext rfl, fun _ => Subtype.ext rfl⟩
    have hSumUnits : (∑ x : F, x ^ k) = ∑ u : Fˣ, (u : F) ^ k := by
      rw [← Finset.add_sum_erase Finset.univ (fun x : F => x ^ k) (Finset.mem_univ (0 : F)),
        zero_pow (by omega), zero_add, ← Finset.sum_coe_sort (Finset.univ.erase (0 : F)),
        ← Equiv.sum_comp e]; rfl
    rw [hSumUnits]
    have hExUnit : ∃ u : Fˣ, (u : F) ^ k ≠ 1 := by
      by_contra hAll1; push Not at hAll1
      let p : Polynomial F := Polynomial.X ^ k - 1
      have hpDeg : p.natDegree = k := by
        dsimp only [p]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; exact hkPos
      have hpNe0 : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hpDeg; omega
      let S : Finset F := Finset.univ.image (fun u : Fˣ => (u : F))
      have hCardS : S.card = Fintype.card F - 1 := by
        rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ, card_units_eq_card_sub_one]
      have hSub : S ⊆ p.roots.toFinset := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpNe0]; simp [p, hAll1 u]
      have hLe : S.card ≤ k :=
        (Finset.card_le_card hSub).trans ((Multiset.toFinset_card_le p.roots).trans
          ((Polynomial.card_roots' p).trans_eq hpDeg))
      omega
    rcases hExUnit with ⟨u, hu⟩
    have hShift : (u : F) ^ k * (∑ x : Fˣ, (x : F) ^ k) = ∑ x : Fˣ, (x : F) ^ k := by
      rw [Finset.mul_sum]
      calc (∑ x : Fˣ, (u : F) ^ k * (x : F) ^ k)
          = ∑ x : Fˣ, ((u * x : Fˣ) : F) ^ k :=
              Finset.sum_congr rfl fun x _ => by rw [Units.val_mul, mul_pow]
        _ = ∑ x : Fˣ, (x : F) ^ k := Equiv.sum_comp (Equiv.mulLeft u) (fun x : Fˣ => (x : F) ^ k)
    have hMul0 : ((u : F) ^ k - 1) * (∑ x : Fˣ, (x : F) ^ k) = 0 := by
      rw [sub_mul, one_mul, hShift, sub_self]
    exact (mul_eq_zero.mp hMul0).resolve_left (sub_ne_zero.mpr hu)

/-- Total degree of a multivariate polynomial `P` in the coordinate subset `U : Finset (Fin N)`. -/
def degOn {N : ℕ} {R : Type*} [CommSemiring R] (U : Finset (Fin N))
    (P : MvPolynomial (Fin N) R) : ℕ :=
  P.support.sup (fun d => ∑ i ∈ U, d i)

private lemma degOn_C {N : ℕ} {R : Type*} [CommSemiring R] (U : Finset (Fin N)) (c : R) :
    degOn U (MvPolynomial.C c) = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [degOn, Finset.sup_le_iff]
  intro d hd
  have hd0 : d = 0 := by
    by_contra hNe
    have hc := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_C] at hc; simp only [Ne.symm hNe, ↓reduceIte] at hc; exact hc rfl
  subst hd0; simp

private lemma degOn_add_le {N : ℕ} {R : Type*} [CommSemiring R] (U : Finset (Fin N))
    (P Q : MvPolynomial (Fin N) R) : degOn U (P + Q) ≤ max (degOn U P) (degOn U Q) := by
  rw [degOn, Finset.sup_le_iff]; intro d hd
  have hNe : (P + Q).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hAdd : (P + Q).coeff d = P.coeff d + Q.coeff d := congrArg (fun f => f d) (AddMonoidAlgebra.coeff_add P Q)
  rw [hAdd] at hNe
  by_cases hP : P.coeff d = 0
  · exact le_max_of_le_right (Finset.le_sup (f := fun m => ∑ i ∈ U, m i)
      (MvPolynomial.mem_support_iff.mpr fun hQ => hNe (by rw [hP, hQ, add_zero])))
  · exact le_max_of_le_left (Finset.le_sup (f := fun m => ∑ i ∈ U, m i)
      (MvPolynomial.mem_support_iff.mpr hP))

private lemma degOn_sub_le {N : ℕ} {R : Type*} [CommRing R] (U : Finset (Fin N))
    (P Q : MvPolynomial (Fin N) R) : degOn U (P - Q) ≤ max (degOn U P) (degOn U Q) := by
  have hNeg : degOn U (-Q) = degOn U Q := by
    unfold degOn; congr 1; ext d; simp [MvPolynomial.mem_support_iff]
  rw [sub_eq_add_neg, ← hNeg]; exact degOn_add_le U P (-Q)

private lemma degOn_sum_le {N : ℕ} {R ι : Type*} [CommSemiring R] (U : Finset (Fin N))
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) R) (B : ℕ)
    (hB : ∀ a ∈ s, degOn U (f a) ≤ B) : degOn U (∑ a ∈ s, f a) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degOn]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degOn_add_le U _ _).trans (max_le (hB a (Finset.mem_insert_self a s))
      (ih fun x hx => hB x (Finset.mem_insert_of_mem hx)))

private lemma degOn_mul_le {N : ℕ} {R : Type*} [CommSemiring R] (U : Finset (Fin N))
    (P Q : MvPolynomial (Fin N) R) : degOn U (P * Q) ≤ degOn U P + degOn U Q := by
  rw [degOn, Finset.sup_le_iff]; intro d hd
  have hNe : (P * Q).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_mul] at hNe
  obtain ⟨x, hxMem, hxNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNe
  have hAdd : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hxMem
  calc (∑ i ∈ U, d i)
      = (∑ i ∈ U, x.1 i) + (∑ i ∈ U, x.2 i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [← hAdd, Finsupp.add_apply]
    _ ≤ degOn U P + degOn U Q :=
        Nat.add_le_add
          (Finset.le_sup (f := fun m => ∑ i ∈ U, m i) (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxNe)))
          (Finset.le_sup (f := fun m => ∑ i ∈ U, m i) (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxNe)))

private lemma degOn_prod_le {N : ℕ} {R ι : Type*} [CommSemiring R] (U : Finset (Fin N))
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) R) :
    degOn U (∏ a ∈ s, f a) ≤ ∑ a ∈ s, degOn U (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact le_of_eq (degOn_C U (1 : R))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degOn_mul_le U (f a) _).trans (Nat.add_le_add_left ih _)

private lemma degOn_pow_le {N : ℕ} {R : Type*} [CommSemiring R] (U : Finset (Fin N))
    (P : MvPolynomial (Fin N) R) (k : ℕ) : degOn U (P ^ k) ≤ k * degOn U P := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact le_of_eq (degOn_C U (1 : R))
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (degOn_mul_le U _ P).trans (Nat.add_le_add_right ih _)

private lemma degOn_map_le {N : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (U : Finset (Fin N)) (φ : R →+* S) (P : MvPolynomial (Fin N) R) :
    degOn U (MvPolynomial.map φ P) ≤ degOn U P := by
  rw [degOn, Finset.sup_le_iff]; intro d hd
  have hNe : (MvPolynomial.map φ P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_map] at hNe
  exact Finset.le_sup (f := fun m => ∑ i ∈ U, m i)
    (MvPolynomial.mem_support_iff.mpr fun h0 => hNe (by rw [h0, map_zero]))

private lemma eval_map_alg {N : ℕ} {F E : Type*} [CommSemiring F] [CommSemiring E]
    (φ : F →+* E) (x : Fin N → F) (P : MvPolynomial (Fin N) F) :
    MvPolynomial.eval (fun i => φ (x i)) (MvPolynomial.map φ P) = φ (MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.map_C, MvPolynomial.eval_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hp]

/-- Patch coordinates in `U` onto a background assignment `b : Fin N → α`. -/
def patchOn {N : ℕ} {α : Type*} (U : Finset (Fin N)) (b : Fin N → α) (u : U → α) : Fin N → α :=
  fun i => if h : i ∈ U then u ⟨i, h⟩ else b i

/-- Partial sum over `U` of any multivariate polynomial with `degOn U Q < U.card * (q - 1)` vanishes. -/
theorem mvPoly_partialSum_eq_zero_of_degOn_lt
    {N : ℕ} {F E : Type*} [Field F] [Fintype F] [CommRing E] [Algebra F E]
    (U : Finset (Fin N)) (Q : MvPolynomial (Fin N) E)
    (hdeg : degOn U Q < U.card * (Fintype.card F - 1)) (b : Fin N → F) :
    (∑ u : U → F, MvPolynomial.eval (fun i => algebraMap F E (patchOn U b u i)) Q) = 0 := by
  classical
  let q := Fintype.card F
  have hExpand : ∀ u : U → F,
      MvPolynomial.eval (fun i => algebraMap F E (patchOn U b u i)) Q =
      ∑ d ∈ Q.support, MvPolynomial.eval (fun i => algebraMap F E (patchOn U b u i))
        (MvPolynomial.monomial d (Q.coeff d)) := fun u => by
    conv_lhs => rw [MvPolynomial.as_sum Q]; rw [map_sum]
  simp_rw [hExpand]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdSum : (∑ i ∈ U, d i) < U.card * (q - 1) :=
    lt_of_le_of_lt (Finset.le_sup (f := fun m => ∑ i ∈ U, m i) hd) hdeg
  have hExLt : ∃ i₀ ∈ U, d i₀ < q - 1 := by
    by_contra hAllGe; push Not at hAllGe
    have : U.card * (q - 1) ≤ ∑ i ∈ U, d i :=
      calc U.card * (q - 1) = ∑ _i ∈ U, (q - 1) := by simp
        _ ≤ ∑ i ∈ U, d i := Finset.sum_le_sum hAllGe
    omega
  rcases hExLt with ⟨i₀, hi₀U, hdi₀⟩
  have hMon : ∀ u : U → F,
      MvPolynomial.eval (fun i => algebraMap F E (patchOn U b u i))
        (MvPolynomial.monomial d (Q.coeff d)) =
      (Q.coeff d * ∏ i ∈ Finset.univ \ U, algebraMap F E (b i) ^ d i) *
      (∏ i : U, algebraMap F E (u i ^ d i.val)) := by
    intro u
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
    have hProdFull : (∏ i ∈ d.support, algebraMap F E (patchOn U b u i) ^ d i) =
        ∏ i : Fin N, algebraMap F E (patchOn U b u i) ^ d i :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hiNot => by
        rw [Finsupp.notMem_support_iff.mp hiNot, pow_zero]
    rw [hProdFull]
    have hSplit : (∏ i : Fin N, algebraMap F E (patchOn U b u i) ^ d i) =
        (∏ i ∈ Finset.univ \ U, algebraMap F E (patchOn U b u i) ^ d i) *
        (∏ i ∈ U, algebraMap F E (patchOn U b u i) ^ d i) := by
      rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ U)]
    rw [hSplit, ← mul_assoc]
    congr 1
    · congr 1; refine Finset.prod_congr rfl fun i hi => ?_
      simp only [patchOn, (Finset.mem_sdiff.mp hi).2, ↓reduceDIte]
    · rw [← Finset.prod_coe_sort U]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [patchOn, i.2, ↓reduceDIte, map_pow]
  simp_rw [hMon]
  have hPS : (∑ u : U → F, ∏ i : U, algebraMap F E (u i ^ d i.val)) =
      ∏ i : U, ∑ x : F, algebraMap F E (x ^ d i.val) :=
    (Fintype.prod_sum (fun (i : U) (x : F) => algebraMap F E (x ^ d i.val))).symm
  rw [← Finset.mul_sum, hPS]
  have hZeroF : (∑ x : F, algebraMap F E (x ^ d i₀)) = 0 := by
    rw [← map_sum, sum_pow_lt_card_sub_one hdi₀, map_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hi₀U⟩) hZeroF, mul_zero]

private lemma eval_pointIndicator {N : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin N) F) (a : F) (x : Fin N → F) :
    MvPolynomial.eval x (1 - (P - MvPolynomial.C a) ^ (Fintype.card F - 1)) =
      if MvPolynomial.eval x P = a then 1 else 0 := by
  have hCardGe2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  simp only [map_sub, map_one, map_pow, MvPolynomial.eval_C]
  by_cases h : MvPolynomial.eval x P = a
  · rw [h, sub_self, zero_pow (by omega), sub_zero]; simp
  · simp only [h, ↓reduceIte]
    let u : Fˣ := Units.mk0 (MvPolynomial.eval x P - a) (sub_ne_zero.mpr h)
    have hu : u ^ Fintype.card Fˣ = 1 := by
      rcases orderOf_dvd_card (x := u) with ⟨m, hm⟩
      rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [card_units_eq_card_sub_one] at hu
    have hPow1 : (MvPolynomial.eval x P - a) ^ (Fintype.card F - 1) = 1 := by
      simpa [u] using congrArg Units.val hu
    rw [hPow1, sub_self]

/-- **HEADLINE THEOREM 3B (`weighted_syndrome_sum_zero`):**
Nonlinear finite-field Chevalley–Warning weighted-syndrome vanishing over ANY `F`-algebra `E`.
If `U` is nonempty and `∑ v, ∑ j, degOn U (P v j) < U.card`, then for arbitrary local weights
`w v : (Fin (s v) → F) → E`, summing over `U` conditional on any `b` equals `0`. -/
theorem weighted_syndrome_sum_zero
    {N : ℕ} {F E V : Type*} [Field F] [Fintype F] [CommRing E] [Algebra F E] [Fintype V]
    (s : V → ℕ)
    (P : ∀ v : V, Fin (s v) → MvPolynomial (Fin N) F)
    (w : ∀ v : V, (Fin (s v) → F) → E)
    (U : Finset (Fin N)) (_hne : U.Nonempty)
    (hdeg : (∑ v : V, ∑ j : Fin (s v), degOn U (P v j)) < U.card)
    (b : Fin N → F) :
    (∑ u : U → F,
      ∏ v : V, w v (fun j => MvPolynomial.eval (patchOn U b u) (P v j))) = 0 := by
  classical
  let q := Fintype.card F
  have hqPos : 0 < q - 1 := by have : 2 ≤ Fintype.card F := Fintype.one_lt_card; omega
  let indE (v : V) (j : Fin (s v)) (a : F) : MvPolynomial (Fin N) E :=
    MvPolynomial.map (algebraMap F E) (1 - (P v j - MvPolynomial.C a) ^ (q - 1))
  let Qv (v : V) : MvPolynomial (Fin N) E :=
    ∑ a : Fin (s v) → F, MvPolynomial.C (w v a) * ∏ j : Fin (s v), indE v j (a j)
  let Qall : MvPolynomial (Fin N) E := ∏ v : V, Qv v
  have hEvalAll : ∀ x : Fin N → F,
      MvPolynomial.eval (fun i => algebraMap F E (x i)) Qall =
        ∏ v : V, w v (fun j => MvPolynomial.eval x (P v j)) := by
    intro x; dsimp only [Qall]; rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    dsimp only [Qv]; rw [map_sum]
    let a₀ : Fin (s v) → F := fun j => MvPolynomial.eval x (P v j)
    rw [Finset.sum_eq_single a₀ _ (fun h => (h (Finset.mem_univ a₀)).elim)]
    · rw [map_mul, MvPolynomial.eval_C, map_prod]
      have h1 : (∏ j : Fin (s v), MvPolynomial.eval (fun i => algebraMap F E (x i)) (indE v j (a₀ j))) = 1 :=
        Finset.prod_eq_one fun j _ => by
          dsimp only [indE, a₀]; rw [eval_map_alg, eval_pointIndicator]; simp
      rw [h1, mul_one]
    · intro a _ haNe
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      have hEx : ∃ j : Fin (s v), MvPolynomial.eval x (P v j) ≠ a j := by
        by_contra hAll; push Not at hAll; exact haNe (funext fun j => (hAll j).symm)
      rcases hEx with ⟨j₀, hj₀⟩
      have h0 : MvPolynomial.eval (fun i => algebraMap F E (x i)) (indE v j₀ (a j₀)) = 0 := by
        dsimp only [indE]; rw [eval_map_alg, eval_pointIndicator]; simp [hj₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, mul_zero]
  have hDegAll : degOn U Qall < U.card * (q - 1) := by
    have hDegQv : ∀ v : V, degOn U (Qv v) ≤ (q - 1) * ∑ j : Fin (s v), degOn U (P v j) := fun v =>
      degOn_sum_le U Finset.univ _ _ fun a _ => by
        refine (degOn_mul_le U (MvPolynomial.C (w v a)) _).trans ?_
        rw [degOn_C, zero_add]
        refine (degOn_prod_le U Finset.univ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => (degOn_map_le U (algebraMap F E) _).trans ?_
        refine (degOn_sub_le U 1 _).trans (max_le (by rw [show (1 : MvPolynomial (Fin N) F) = MvPolynomial.C 1 from rfl, degOn_C]; exact Nat.zero_le _) ?_)
        refine (degOn_pow_le U _ (q - 1)).trans (Nat.mul_le_mul_left _ ?_)
        refine (degOn_sub_le U (P v j) (MvPolynomial.C (a j))).trans ?_
        rw [degOn_C]; exact max_le le_rfl (Nat.zero_le _)
    calc degOn U Qall
        ≤ ∑ v : V, degOn U (Qv v) := degOn_prod_le U Finset.univ Qv
      _ ≤ ∑ v : V, (q - 1) * ∑ j : Fin (s v), degOn U (P v j) := Finset.sum_le_sum fun v _ => hDegQv v
      _ = (q - 1) * ∑ v : V, ∑ j : Fin (s v), degOn U (P v j) := (Finset.mul_sum ..).symm
      _ < (q - 1) * U.card := Nat.mul_lt_mul_of_pos_left hdeg hqPos
      _ = U.card * (q - 1) := Nat.mul_comm _ _
  simp_rw [← hEvalAll]
  exact mvPoly_partialSum_eq_zero_of_degOn_lt U Qall hDegAll b

/-- Specialization of `weighted_syndrome_sum_zero` to weights in `F` itself (`E = F`). -/
theorem weighted_syndrome_sum_zero_self
    {N : ℕ} {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (s : V → ℕ)
    (P : ∀ v : V, Fin (s v) → MvPolynomial (Fin N) F)
    (w : ∀ v : V, (Fin (s v) → F) → F)
    (U : Finset (Fin N)) (hne : U.Nonempty)
    (hdeg : (∑ v : V, ∑ j : Fin (s v), degOn U (P v j)) < U.card)
    (b : Fin N → F) :
    (∑ u : U → F,
      ∏ v : V, w v (fun j => MvPolynomial.eval (patchOn U b u) (P v j))) = 0 :=
  weighted_syndrome_sum_zero (E := F) s P w U hne hdeg b

/-- `K₆` quadratic-syndrome corollary: 6 sites with one degree-`≤ 2` syndrome each on 15 wires
(`6 * 2 = 12 < 15`) always have vanishing finite-field full contraction. -/
theorem k6_quadratic_syndrome_sum_zero
    {F E : Type*} [Field F] [Fintype F] [CommRing E] [Algebra F E]
    (P : Fin 6 → MvPolynomial (Fin 15) F)
    (hQuad : ∀ v : Fin 6, degOn Finset.univ (P v) ≤ 2)
    (w : Fin 6 → F → E) :
    (∑ x : Fin 15 → F, ∏ v : Fin 6, w v (MvPolynomial.eval x (P v))) = 0 := by
  have hDeg : (∑ v : Fin 6, ∑ _j : Fin 1, degOn Finset.univ (P v)) <
      (Finset.univ : Finset (Fin 15)).card := by
    have hLe : (∑ v : Fin 6, ∑ _j : Fin 1, degOn Finset.univ (P v)) ≤ 12 :=
      calc (∑ v : Fin 6, ∑ _j : Fin 1, degOn Finset.univ (P v))
          = ∑ v : Fin 6, degOn Finset.univ (P v) := by simp
        _ ≤ ∑ _v : Fin 6, 2 := Finset.sum_le_sum fun v _ => hQuad v
        _ = 12 := by decide
    have hCard : (Finset.univ : Finset (Fin 15)).card = 15 := by decide
    omega
  let Uall : Finset (Fin 15) := Finset.univ
  have hMain := weighted_syndrome_sum_zero (N := 15) (F := F) (E := E) (V := Fin 6)
    (fun _ => 1) (fun v _ => P v) (fun v a => w v (a 0))
    Uall ⟨0, Finset.mem_univ 0⟩ hDeg (fun _ => 0)
  let e : (Uall → F) ≃ (Fin 15 → F) :=
    ⟨fun u i => u ⟨i, Finset.mem_univ i⟩, fun x i => x i.val, fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp e]
  convert hMain using 1
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  have hEq : e u = patchOn Uall (fun _ => 0) u := funext fun i => by simp [patchOn, Uall, e]
  rw [hEq]

end Part3ChevalleyWarningSyndrome

/-! ==========================================================================
## Part 4 — Six-Site `ℝP²` Face-Test Lower Bound & Exact Surviving Support Counts
========================================================================== -/

section Part4RP2FaceTest

/-- Indexed listing of the 10 triangular faces of `rp2Faces`. -/
def rp2FaceAt : Fin 10 → Finset (Fin 6)
  | 0 => {0, 1, 2} | 1 => {0, 1, 3} | 2 => {0, 2, 4} | 3 => {0, 3, 5} | 4 => {0, 4, 5}
  | 5 => {1, 2, 5} | 6 => {1, 3, 4} | 7 => {1, 4, 5} | 8 => {2, 3, 4} | 9 => {2, 3, 5}

private lemma rp2FaceAt_mem (f : Fin 10) : rp2FaceAt f ∈ rp2Faces := by fin_cases f <;> decide
private lemma rp2Faces_eq_image : rp2Faces = Finset.univ.image rp2FaceAt := by decide

/-! ### 4a. Signed Face Walks & `rp2_proportional_entails` -/

/-- The 6 explicit 4-move signed face walks (`(faceIdx, dir)` with `true` = `+`, `false` = `-`)
for each projectively fixed site `h : Fin 6`. -/
def rp2SignedWalk : Fin 6 → List (Fin 10 × Bool)
  | 0 => [(0, true), (4, true), (2, false), (8, true)]
  | 1 => [(0, true), (7, true), (5, false), (9, true)]
  | 2 => [(0, true), (8, true), (2, false), (4, true)]
  | 3 => [(0, true), (1, false), (3, true), (6, true)]
  | 4 => [(0, true), (2, false), (4, true), (8, true)]
  | 5 => [(0, true), (5, false), (7, true), (9, true)]

private def mixedTensor {K : Type} [Field K] {Dom : RP2Edge → Type}
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (col : Fin 6 → Bool) :
    ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v) :=
  fun v => if col v then T₁ v else T₀ v

private noncomputable def mixedVal {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (col : Fin 6 → Bool) : K :=
  evalFullTNK rp2Inc (mixedTensor T₀ T₁ col) ∅ emptyLegAssign

private lemma evalFullTNK_scale_site {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)]
    (T T' : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (h : Fin 6) (c : K)
    (hAt : T' h = c • T h) (hOther : ∀ v : Fin 6, v ≠ h → T' v = T v) :
    evalFullTNK rp2Inc T' ∅ emptyLegAssign = c * evalFullTNK rp2Inc T ∅ emptyLegAssign := by
  unfold evalFullTNK evalSubTNK; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let fT' (v : (Finset.univ : Finset (Fin 6))) : K :=
    T' v.val (fun l => if hO : l.val ∈ (∅ : Finset RP2Edge) then emptyLegAssign ⟨l.val, hO⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩, hO⟩⟩)
  let fT (v : (Finset.univ : Finset (Fin 6))) : K :=
    T v.val (fun l => if hO : l.val ∈ (∅ : Finset RP2Edge) then emptyLegAssign ⟨l.val, hO⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩, hO⟩⟩)
  let hMem : (Finset.univ : Finset (Fin 6)) := ⟨h, Finset.mem_univ h⟩
  change (∏ v, fT' v) = c * ∏ v, fT v
  rw [← Finset.mul_prod_erase Finset.univ fT' (Finset.mem_univ hMem),
      ← Finset.mul_prod_erase Finset.univ fT (Finset.mem_univ hMem), ← mul_assoc]
  congr 1
  · change T' h _ = c * T h _; rw [hAt]; rfl
  · refine Finset.prod_congr rfl fun v hv => ?_
    change T' v.val _ = T v.val _
    rw [hOther v.val (fun hEq => (Finset.mem_erase.mp hv).1 (Subtype.ext hEq))]

private def applyStep (h : Fin 6) (col : Fin 6 → Bool) (step : Fin 10 × Bool) : Fin 6 → Bool :=
  fun v => if v ∈ rp2FaceAt step.1 ∧ v ≠ h then step.2 else col v

private def stepValid (h : Fin 6) (col : Fin 6 → Bool) (step : Fin 10 × Bool) : Bool :=
  (List.finRange 6).all fun v =>
    if v ∈ rp2FaceAt step.1 ∧ v ≠ h then col v == !step.2 else true

private def stepCharge (h : Fin 6) (step : Fin 10 × Bool) : ℤ :=
  if h ∈ rp2FaceAt step.1 then (if step.2 then 1 else -1) else 0

private def replayWalk (h : Fin 6) (steps : List (Fin 10 × Bool))
    (col : Fin 6 → Bool) (chg : ℤ) : Bool × (Fin 6 → Bool) × ℤ :=
  match steps with
  | [] => (true, col, chg)
  | st :: rest =>
    if stepValid h col st then replayWalk h rest (applyStep h col st) (chg + stepCharge h st)
    else (false, col, chg)

private lemma rp2SignedWalk_valid :
    (List.finRange 6).all (fun h =>
      let res := replayWalk h (rp2SignedWalk h) (fun _ => false) 0
      res.1 && ((List.finRange 6).all fun v => res.2.1 v == decide (v ≠ h)) && (res.2.2 == 1)) = true := by
  decide

private lemma mixedVal_applyStep {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2)
    (h : Fin 6) (c : K) (hc : c ≠ 0) (hScale : T₁ h = c • T₀ h)
    (col : Fin 6 → Bool) (hColH : col h = false)
    (step : Fin 10 × Bool) (hValid : stepValid h col step = true) :
    mixedVal T₀ T₁ (applyStep h col step) = c ^ (-stepCharge h step) * mixedVal T₀ T₁ col := by
  let F := rp2FaceAt step.1
  have hFEq : evalSubTNK rp2Inc T₀ F (boundaryLegs rp2Inc F) =
      evalSubTNK rp2Inc T₁ F (boundaryLegs rp2Inc F) :=
    hPrem _ (Finset.mem_image.mpr ⟨F, rp2FaceAt_mem step.1, rfl⟩)
  have hValidV : ∀ v ∈ F, v ≠ h → col v = !step.2 := fun v hvF hvNe => by
    have hAll := List.all_eq_true.mp hValid v (List.mem_finRange v)
    split_ifs at hAll with hC
    · exact beq_iff_eq.mp hAll
    · exact (hC ⟨hvF, hvNe⟩).elim
  by_cases hhF : h ∈ F
  · cases hDir : step.2 with
    | true =>
      let Taux : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v) :=
        fun v => if v = h then T₁ v else mixedTensor T₀ T₁ (applyStep h col step) v
      have hFlip := evalFullTNK_eq_of_monoFlip rp2Inc F (boundaryLegs rp2Inc F)
        (Finset.Subset.refl _) (boundaryLegs_subset_biUnion rp2Inc F) T₀ T₁ (mixedTensor T₀ T₁ col) Taux hFEq
        (fun v hvF => by
          by_cases hvH : v = h
          · subst hvH; simp [mixedTensor, hColH]
          · have hvC := hValidV v hvF hvH; rw [hDir] at hvC; simp [mixedTensor, hvC])
        (fun v hvF => by
          by_cases hvH : v = h
          · subst hvH; simp [Taux]
          · simp [Taux, hvH, mixedTensor, applyStep, F, hvF, hDir])
        (fun v hvNot => by
          have hvNe : v ≠ h := fun hEq => hvNot (hEq ▸ hhF)
          simp [Taux, hvNe, mixedTensor, applyStep, F, hvNot])
      have hSc := evalFullTNK_scale_site (mixedTensor T₀ T₁ (applyStep h col step)) Taux h c
        (by simp [Taux, mixedTensor, applyStep, hColH, hScale]) (fun v hvNe => by simp [Taux, hvNe])
      have hEq1 : mixedVal T₀ T₁ col = c * mixedVal T₀ T₁ (applyStep h col step) := by
        unfold mixedVal; rw [congrFun hFlip emptyLegAssign, hSc]
      have hChg : stepCharge h step = 1 := by simp [stepCharge, F, hhF, hDir]
      rw [hChg, zpow_neg_one, hEq1, inv_mul_cancel_left₀ hc]
    | false =>
      let Taux : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v) :=
        fun v => if v = h then T₁ v else mixedTensor T₀ T₁ col v
      have hFlip := evalFullTNK_eq_of_monoFlip rp2Inc F (boundaryLegs rp2Inc F)
        (Finset.Subset.refl _) (boundaryLegs_subset_biUnion rp2Inc F) T₁ T₀ Taux
        (mixedTensor T₀ T₁ (applyStep h col step)) hFEq.symm
        (fun v hvF => by
          by_cases hvH : v = h
          · subst hvH; simp [Taux]
          · have hvC := hValidV v hvF hvH; rw [hDir] at hvC; simp [Taux, hvH, mixedTensor, hvC])
        (fun v hvF => by
          by_cases hvH : v = h
          · subst hvH; simp [mixedTensor, applyStep, hColH]
          · simp [mixedTensor, applyStep, F, hvF, hvH, hDir])
        (fun v hvNot => by
          have hvNe : v ≠ h := fun hEq => hvNot (hEq ▸ hhF)
          simp [Taux, hvNe, mixedTensor, applyStep, F, hvNot])
      have hSc := evalFullTNK_scale_site (mixedTensor T₀ T₁ col) Taux h c
        (by simp [Taux, mixedTensor, hColH, hScale]) (fun v hvNe => by simp [Taux, hvNe])
      have hChg : stepCharge h step = -1 := by simp [stepCharge, F, hhF, hDir]
      rw [hChg, neg_neg, zpow_one]; unfold mixedVal; rw [← hSc]; exact (congrFun hFlip emptyLegAssign).symm
  · have hChg : stepCharge h step = 0 := by simp [stepCharge, F, hhF]
    rw [hChg, neg_zero, zpow_zero, one_mul]
    have hFlip : evalFullTNK rp2Inc (mixedTensor T₀ T₁ col) ∅ =
        evalFullTNK rp2Inc (mixedTensor T₀ T₁ (applyStep h col step)) ∅ := by
      cases hDir : step.2 with
      | true =>
        refine evalFullTNK_eq_of_monoFlip rp2Inc F (boundaryLegs rp2Inc F)
          (Finset.Subset.refl _) (boundaryLegs_subset_biUnion rp2Inc F) T₀ T₁ _ _ hFEq
          (fun v hvF => by
            have hvC := hValidV v hvF (fun hEq => hhF (hEq ▸ hvF)); rw [hDir] at hvC; simp [mixedTensor, hvC])
          (fun v hvF => by
            have hvNe : v ≠ h := fun hEq => hhF (hEq ▸ hvF); simp [mixedTensor, applyStep, F, hvF, hvNe, hDir])
          (fun v hvNot => by simp [mixedTensor, applyStep, F, hvNot])
      | false =>
        refine evalFullTNK_eq_of_monoFlip rp2Inc F (boundaryLegs rp2Inc F)
          (Finset.Subset.refl _) (boundaryLegs_subset_biUnion rp2Inc F) T₁ T₀ _ _ hFEq.symm
          (fun v hvF => by
            have hvC := hValidV v hvF (fun hEq => hhF (hEq ▸ hvF)); rw [hDir] at hvC; simp [mixedTensor, hvC])
          (fun v hvF => by
            have hvNe : v ≠ h := fun hEq => hhF (hEq ▸ hvF); simp [mixedTensor, applyStep, F, hvF, hvNe, hDir])
          (fun v hvNot => by simp [mixedTensor, applyStep, F, hvNot])
    exact (congrFun hFlip emptyLegAssign).symm

private lemma replayWalk_sound {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2)
    (h : Fin 6) (c : K) (hc : c ≠ 0) (hScale : T₁ h = c • T₀ h) :
    ∀ (steps : List (Fin 10 × Bool)) (col : Fin 6 → Bool) (chg : ℤ),
      col h = false → (replayWalk h steps col chg).1 = true →
      mixedVal T₀ T₁ (replayWalk h steps col chg).2.1 =
        c ^ (-(replayWalk h steps col chg).2.2 + chg) * mixedVal T₀ T₁ col := by
  intro steps; induction steps with
  | nil => intro col chg _ _; simp [replayWalk]
  | cons st rest ih =>
    intro col chg hColH hOk; dsimp only [replayWalk] at hOk ⊢
    by_cases hVal : stepValid h col st = true
    · simp only [hVal, ↓reduceIte] at hOk ⊢
      have hIH := ih (applyStep h col st) (chg + stepCharge h st) (by simp [applyStep, hColH]) hOk
      have hStep := mixedVal_applyStep T₀ T₁ hPrem h c hc hScale col hColH st hVal
      rw [hIH, hStep, ← mul_assoc, ← zpow_add₀ hc]; congr 2; omega
    · simp only [hVal] at hOk; cases hOk

/-- **HEADLINE THEOREM 4A (`rp2_proportional_entails`, `17a-characteristic-frontier.md`):**
On `rp2Inc`/`rp2Prem` over ANY field `K`, if `T₀, T₁` agree on all 10 faces and some site `h`
satisfies `T₁ h = c • T₀ h` with `c ≠ 0`, then `evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅`. -/
theorem rp2_proportional_entails {K : Type} [Field K]
    {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2)
    (hProp : ∃ (h : Fin 6) (c : K), c ≠ 0 ∧ T₁ h = c • T₀ h) :
    evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ := by
  rcases hProp with ⟨h, c, hc, hScale⟩
  have hCheck := List.all_eq_true.mp rp2SignedWalk_valid h (List.mem_finRange h)
  simp only [Bool.and_eq_true, beq_iff_eq] at hCheck
  rcases hCheck with ⟨⟨hOk, hEndCol⟩, hEndChg⟩
  have hSound := replayWalk_sound T₀ T₁ hPrem h c hc hScale (rp2SignedWalk h) (fun _ => false) 0 rfl hOk
  have hColEq : (replayWalk h (rp2SignedWalk h) (fun _ => false) 0).2.1 = fun v => decide (v ≠ h) :=
    funext fun v => by simpa [beq_iff_eq] using List.all_eq_true.mp hEndCol v (List.mem_finRange v)
  rw [hEndChg, hColEq] at hSound
  unfold mixedVal at hSound
  have hEndScale := evalFullTNK_scale_site (mixedTensor T₀ T₁ (fun v => decide (v ≠ h))) T₁ h c
    (by simp [mixedTensor, hScale]) (fun v hvNe => by simp [mixedTensor, hvNe])
  have hEmptyEq : evalFullTNK rp2Inc T₀ ∅ emptyLegAssign = evalFullTNK rp2Inc T₁ ∅ emptyLegAssign := by
    rw [hEndScale, hSound]; change evalFullTNK rp2Inc T₀ ∅ emptyLegAssign =
      c * (c ^ (-(1 : ℤ) + 0) * evalFullTNK rp2Inc T₀ ∅ emptyLegAssign)
    simp only [add_zero, zpow_neg_one]; rw [mul_inv_cancel_left₀ hc]
  funext x
  have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  rw [hx]; exact hEmptyEq

/-! ### 4b. Live-Edge Lower Bound (`rp2_live_edges_ge_ten`) -/

/-- The set of nontrivial (`card ≥ 2`) wires of a domain family on `RP2Edge`. -/
def rp2LiveEdges (Dom : RP2Edge → Type) [∀ e, Fintype (Dom e)] : Finset RP2Edge :=
  Finset.univ.filter fun e => 2 ≤ Fintype.card (Dom e)

/-- Admissible deleted-edge mask: every triangular face of `rp2Faces` contains at most 1 deleted edge. -/
def rp2AdmissibleDel (S : Finset RP2Edge) : Prop :=
  ∀ F ∈ rp2Faces, (S.filter fun e => e.val.1 ∈ F ∧ e.val.2 ∈ F).card ≤ 1

instance instDecidablePredRp2AdmissibleDel : DecidablePred rp2AdmissibleDel := fun S => by
  unfold rp2AdmissibleDel; infer_instance

private lemma rp2_edge_in_univ_biUnion (e : RP2Edge) :
    e ∈ (Finset.univ : Finset (Fin 6)).biUnion rp2Inc :=
  Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩

private lemma evalFullTNK_eq_zero_of_sub_zero {K : Type} [Field K]
    {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (F : Finset (Fin 6)) (hF : F.Nonempty)
    (hSub0 : ∀ x, evalSubTNK rp2Inc T F (boundaryLegs rp2Inc F) x = 0) :
    evalFullTNK rp2Inc T ∅ emptyLegAssign = 0 := by
  obtain ⟨v₀, hv₀⟩ := hF
  let Tzero : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v) := fun _ _ => 0
  have hZeroSub : evalSubTNK rp2Inc T F (boundaryLegs rp2Inc F) =
      evalSubTNK rp2Inc Tzero F (boundaryLegs rp2Inc F) := funext fun x => by
    rw [hSub0 x]; unfold evalSubTNK
    exact (Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero (Finset.mem_univ ⟨v₀, hv₀⟩) rfl).symm
  let Tright : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v) := fun v => if v ∈ F then Tzero v else T v
  have hFlip := evalFullTNK_eq_of_monoFlip rp2Inc F (boundaryLegs rp2Inc F)
    (Finset.Subset.refl _) (boundaryLegs_subset_biUnion rp2Inc F) T Tzero T Tright hZeroSub
    (fun _ _ => rfl) (fun v hv => by simp [Tright, hv]) (fun v hv => by simp [Tright, hv])
  rw [congrFun hFlip emptyLegAssign]
  unfold evalFullTNK evalSubTNK
  refine Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero (Finset.mem_univ ⟨v₀, Finset.mem_univ v₀⟩) ?_
  simp [Tright, hv₀, Tzero]

private lemma mem_boundaryLegs_iff {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] (inc : E → Finset L) (F : Finset E) (e : L) :
    e ∈ boundaryLegs inc F ↔ (∃ u ∈ F, e ∈ inc u) ∧ (∃ w ∉ F, e ∈ inc w) := by
  simp [boundaryLegs]

private lemma rp2_boundary_disjoint_other (F : Finset (Fin 6)) (h v : Fin 6)
    (hhF : h ∈ F) (hvF : v ∈ F) (hvNe : v ≠ h) (e : RP2Edge)
    (heB : e ∈ boundaryLegs rp2Inc F) (heH : e ∈ rp2Inc h) :
    e ∉ rp2Inc v := by
  intro heV
  rcases ((mem_boundaryLegs_iff rp2Inc F e).mp heB).2 with ⟨w, hwNot, heW⟩
  have hH := (Finset.mem_filter.mp heH).2
  have hV := (Finset.mem_filter.mp heV).2
  have hW := (Finset.mem_filter.mp heW).2
  rcases hH with h1 | h2 <;> rcases hV with h3 | h4 <;> rcases hW with h5 | h6
  · exact hvNe (h3.symm.trans h1)
  · exact hvNe (h3.symm.trans h1)
  · exact hwNot (h5.symm.trans h1 ▸ hhF)
  · exact hwNot (h6.symm.trans h4 ▸ hvF)
  · exact hwNot (h5.symm.trans h3 ▸ hvF)
  · exact hwNot (h6.symm.trans h2 ▸ hhF)
  · exact hvNe (h4.symm.trans h2)
  · exact hvNe (h4.symm.trans h2)

private lemma rp2_internal_endpoints_in_face (F : Finset (Fin 6)) (e : RP2Edge)
    (heInt : e ∈ F.biUnion rp2Inc \ boundaryLegs rp2Inc F) :
    e.val.1 ∈ F ∧ e.val.2 ∈ F := by
  rcases Finset.mem_sdiff.mp heInt with ⟨heU, heNotB⟩
  rcases Finset.mem_biUnion.mp heU with ⟨v, hvF, heV⟩
  refine ⟨by by_contra hNot; exact heNotB ((mem_boundaryLegs_iff rp2Inc F e).mpr
      ⟨⟨v, hvF, heV⟩, ⟨e.val.1, hNot, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩⟩),
    by by_contra hNot; exact heNotB ((mem_boundaryLegs_iff rp2Inc F e).mpr
      ⟨⟨v, hvF, heV⟩, ⟨e.val.2, hNot, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩⟩)⟩

private lemma rp2_isolated_vertex_factor {K : Type} [Field K]
    {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (d₀ : ∀ e : RP2Edge, Dom e) (F : Finset (Fin 6)) (h : Fin 6) (hhF : h ∈ F)
    (hSing : ∀ e ∈ rp2Inc h, e ∉ boundaryLegs rp2Inc F → ∀ a : Dom e, a = d₀ e)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (x : LegAssign Dom (boundaryLegs rp2Inc F)) :
    evalSubTNK rp2Inc T F (boundaryLegs rp2Inc F) x =
      T h (fun l => if hl : l.val ∈ boundaryLegs rp2Inc F then x ⟨l.val, hl⟩ else d₀ l.val) *
      ∑ w : LegAssign Dom (F.biUnion rp2Inc \ boundaryLegs rp2Inc F),
        ∏ v : (F.erase h), T v.val (fun l =>
          if hl : l.val ∈ boundaryLegs rp2Inc F then x ⟨l.val, hl⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨v.val, (Finset.mem_erase.mp v.2).2, l.2⟩, hl⟩⟩) := by
  unfold evalSubTNK; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let f : F → K := fun v => T v.val (fun l => if hl : l.val ∈ boundaryLegs rp2Inc F then x ⟨l.val, hl⟩
    else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩, hl⟩⟩)
  change (∏ v : F, f v) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (⟨h, hhF⟩ : F))]
  congr 1
  · change T h _ = T h _; congr 1; funext l
    by_cases hl : l.val ∈ boundaryLegs rp2Inc F
    · simp only [hl, ↓reduceDIte]
    · simp only [hl, ↓reduceDIte]; exact hSing l.val l.2 hl _
  · let eEquiv : { v : F // v ∈ Finset.univ.erase (⟨h, hhF⟩ : F) } ≃ (F.erase h) :=
      ⟨fun v => ⟨v.1.1, Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_erase.mp v.2).1 (Subtype.ext hEq), v.1.2⟩⟩,
       fun v => ⟨⟨v.1, (Finset.mem_erase.mp v.2).2⟩, Finset.mem_erase.mpr
         ⟨fun hEq => (Finset.mem_erase.mp v.2).1 (congrArg Subtype.val hEq), Finset.mem_univ _⟩⟩,
       fun _ => Subtype.ext (Subtype.ext rfl), fun _ => Subtype.ext rfl⟩
    have hCoe : (∏ v ∈ Finset.univ.erase (⟨h, hhF⟩ : F), f v) =
        ∏ v : { v : F // v ∈ Finset.univ.erase (⟨h, hhF⟩ : F) }, f v.val :=
      (Finset.prod_coe_sort (Finset.univ.erase (⟨h, hhF⟩ : F)) f).symm
    rw [hCoe]
    exact Fintype.prod_equiv eEquiv _ _ (fun _ => rfl)

private lemma rp2_edge_face_deg (e : RP2Edge) :
    (rp2Faces.filter fun F => e.val.1 ∈ F ∧ e.val.2 ∈ F).card = 2 := by
  revert e; decide

private def rp2FindIsolated (e₁ e₂ : RP2Edge) : Fin 6 :=
  if e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 then e₁.val.1 else e₁.val.2

private lemma rp2_face_two_edges_isolate_fin (f : Fin 10) (e₁ e₂ : RP2Edge)
    (hNe : e₁ ≠ e₂) (h1 : e₁.val.1 ∈ rp2FaceAt f ∧ e₁.val.2 ∈ rp2FaceAt f)
    (h2 : e₂.val.1 ∈ rp2FaceAt f ∧ e₂.val.2 ∈ rp2FaceAt f) :
    rp2FindIsolated e₁ e₂ ∈ rp2FaceAt f ∧
    ∀ e : RP2Edge, e ∈ rp2Inc (rp2FindIsolated e₁ e₂) →
      (e.val.1 ∈ rp2FaceAt f ∧ e.val.2 ∈ rp2FaceAt f) → e = e₁ ∨ e = e₂ := by
  revert f e₁ e₂; decide

/-- Double-counting bound: any admissible deletion mask `S` on `rp2Faces` has `S.card ≤ 5`. -/
theorem rp2AdmissibleDel_card_le_five (S : Finset RP2Edge) (hAdm : rp2AdmissibleDel S) :
    S.card ≤ 5 := by
  have hDouble : 2 * S.card = ∑ F ∈ rp2Faces, (S.filter fun e => e.val.1 ∈ F ∧ e.val.2 ∈ F).card := by
    have hL : 2 * S.card = ∑ e ∈ S, (rp2Faces.filter fun F => e.val.1 ∈ F ∧ e.val.2 ∈ F).card := by
      simp_rw [rp2_edge_face_deg]; simp [mul_comm]
    rw [hL]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have hLe : ∑ F ∈ rp2Faces, (S.filter fun e => e.val.1 ∈ F ∧ e.val.2 ∈ F).card ≤ 10 :=
    calc (∑ F ∈ rp2Faces, (S.filter fun e => e.val.1 ∈ F ∧ e.val.2 ∈ F).card)
        ≤ ∑ _F ∈ rp2Faces, 1 := Finset.sum_le_sum fun F hF => hAdm F hF
      _ = rp2Faces.card := by simp
      _ = 10 := by decide
  omega

/-- Every separating twin on `rp2Inc`/`rp2Prem` has its deleted-edge set admissible. -/
theorem rp2_twin_delEdges_admissible {K : Type} [Field K]
    (tw : HyperTNTwinK K rp2Inc rp2Prem) :
    rp2AdmissibleDel (Finset.univ \ rp2LiveEdges tw.Dom) := by
  have hNE : ∀ e : RP2Edge, Nonempty (tw.Dom e) := by
    intro e; by_contra hEmp
    have hIsEmp : IsEmpty (LegAssign tw.Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅)) :=
      ⟨fun w => hEmp ⟨w ⟨e, Finset.mem_sdiff.mpr ⟨rp2_edge_in_univ_biUnion e, Finset.notMem_empty e⟩⟩⟩⟩
    have h0 : ∀ T : ∀ v : Fin 6, HNTensorK K tw.Dom (rp2Inc v), evalFullTNK rp2Inc T ∅ emptyLegAssign = 0 := by
      intro _; unfold evalFullTNK evalSubTNK; exact Finset.sum_eq_zero fun w _ => (hIsEmp.false w).elim
    exact ((evalFullTNK_ne_iff_empty rp2Inc tw.T₁ tw.T₂).mp tw.fullNeq) ((h0 tw.T₁).trans (h0 tw.T₂).symm)
  let d₀ : ∀ e : RP2Edge, tw.Dom e := fun e => Classical.choice (hNE e)
  let del := Finset.univ \ rp2LiveEdges tw.Dom
  have hDelSub : ∀ e ∈ del, ∀ a : tw.Dom e, a = d₀ e := fun e he a => by
    have hNotLive : ¬ (2 ≤ Fintype.card (tw.Dom e)) := fun h2 =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩)
    have hSub : Subsingleton (tw.Dom e) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim a (d₀ e)
  intro F hF; by_contra hNotLe1
  change ¬ (del.filter fun e => e.val.1 ∈ F ∧ e.val.2 ∈ F).card ≤ 1 at hNotLe1
  have h1lt : 1 < (del.filter fun e => e.val.1 ∈ F ∧ e.val.2 ∈ F).card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨e₁, he₁, e₂, he₂, hNe⟩
  rw [rp2Faces_eq_image] at hF
  rcases Finset.mem_image.mp hF with ⟨f, _, rfl⟩
  rcases rp2_face_two_edges_isolate_fin f e₁ e₂ hNe (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    with ⟨hhF, hIso⟩
  let h := rp2FindIsolated e₁ e₂
  have hSing : ∀ e ∈ rp2Inc h, e ∉ boundaryLegs rp2Inc (rp2FaceAt f) → ∀ a : tw.Dom e, a = d₀ e := by
    intro e heH heNotB a
    have heInt : e ∈ (rp2FaceAt f).biUnion rp2Inc \ boundaryLegs rp2Inc (rp2FaceAt f) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhF, heH⟩, heNotB⟩
    rcases hIso e heH (rp2_internal_endpoints_in_face (rp2FaceAt f) e heInt) with rfl | rfl
    · exact hDelSub e (Finset.mem_filter.mp he₁).1 a
    · exact hDelSub e (Finset.mem_filter.mp he₂).1 a
  let B := boundaryLegs rp2Inc (rp2FaceAt f)
  have hFEq : evalSubTNK rp2Inc tw.T₁ (rp2FaceAt f) B = evalSubTNK rp2Inc tw.T₂ (rp2FaceAt f) B :=
    tw.premEq _ (Finset.mem_image.mpr ⟨rp2FaceAt f, rp2FaceAt_mem f, rfl⟩)
  have hExNz : ∃ x₀ : LegAssign tw.Dom B, evalSubTNK rp2Inc tw.T₁ (rp2FaceAt f) B x₀ ≠ 0 := by
    by_contra hAll0; push Not at hAll0
    have h1 := evalFullTNK_eq_zero_of_sub_zero tw.T₁ (rp2FaceAt f) ⟨h, hhF⟩ hAll0
    have h2 := evalFullTNK_eq_zero_of_sub_zero tw.T₂ (rp2FaceAt f) ⟨h, hhF⟩
      (fun x => by rw [← congrFun hFEq x]; exact hAll0 x)
    exact ((evalFullTNK_ne_iff_empty rp2Inc tw.T₁ tw.T₂).mp tw.fullNeq) (h1.trans h2.symm)
  rcases hExNz with ⟨x₀, hx₀Nz⟩
  let R (T : ∀ v : Fin 6, HNTensorK K tw.Dom (rp2Inc v)) (x : LegAssign tw.Dom B) : K :=
    ∑ w : LegAssign tw.Dom ((rp2FaceAt f).biUnion rp2Inc \ B),
      ∏ v : ((rp2FaceAt f).erase h), T v.val (fun l =>
        if hl : l.val ∈ B then x ⟨l.val, hl⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, (Finset.mem_erase.mp v.2).2, l.2⟩, hl⟩⟩)
  have hFac₁ := rp2_isolated_vertex_factor d₀ (rp2FaceAt f) h hhF hSing tw.T₁
  have hFac₂ := rp2_isolated_vertex_factor d₀ (rp2FaceAt f) h hhF hSing tw.T₂
  have hR1Nz : R tw.T₁ x₀ ≠ 0 := right_ne_zero_of_mul (by rwa [← hFac₁ x₀])
  have hR2Nz : R tw.T₂ x₀ ≠ 0 := right_ne_zero_of_mul (by rwa [← hFac₂ x₀, ← congrFun hFEq x₀])
  let c : K := R tw.T₁ x₀ * (R tw.T₂ x₀)⁻¹
  have hScale : tw.T₂ h = c • tw.T₁ h := by
    funext z
    let xz : LegAssign tw.Dom B := fun l => if hlH : l.val ∈ rp2Inc h then z ⟨l.val, hlH⟩ else x₀ l
    have hExtZ : (fun l : rp2Inc h => if hl : l.val ∈ B then xz ⟨l.val, hl⟩ else d₀ l.val) = z :=
      funext fun l => by
        by_cases hl : l.val ∈ B
        · simp only [hl, ↓reduceDIte, xz, l.2]
        · simp only [hl, ↓reduceDIte]; exact (hSing l.val l.2 hl (z l)).symm
    have hREq : ∀ T : ∀ v : Fin 6, HNTensorK K tw.Dom (rp2Inc v), R T xz = R T x₀ := fun T =>
      Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun v _ => congrArg (T v.val) (funext fun l => by
        by_cases hl : l.val ∈ B
        · simp only [hl, ↓reduceDIte, xz]
          have hlNotH : l.val ∉ rp2Inc h := fun hlH =>
            rp2_boundary_disjoint_other (rp2FaceAt f) h v.val hhF
              (Finset.mem_erase.mp v.2).2 (Finset.mem_erase.mp v.2).1 l.val hl hlH l.2
          simp only [hlNotH, ↓reduceDIte]
        · simp only [hl, ↓reduceDIte])
    have hEqAt := congrFun hFEq xz
    rw [hFac₁ xz, hFac₂ xz, hExtZ] at hEqAt
    change tw.T₁ h z * R tw.T₁ xz = tw.T₂ h z * R tw.T₂ xz at hEqAt
    rw [hREq tw.T₁, hREq tw.T₂] at hEqAt
    change tw.T₂ h z = c * tw.T₁ h z; dsimp only [c]
    calc tw.T₂ h z = (tw.T₂ h z * R tw.T₂ x₀) * (R tw.T₂ x₀)⁻¹ := (mul_inv_cancel_right₀ hR2Nz _).symm
      _ = (tw.T₁ h z * R tw.T₁ x₀) * (R tw.T₂ x₀)⁻¹ := by rw [← hEqAt]
      _ = R tw.T₁ x₀ * (R tw.T₂ x₀)⁻¹ * tw.T₁ h z := by ring
  exact tw.fullNeq (rp2_proportional_entails tw.T₁ tw.T₂ tw.premEq
    ⟨h, c, mul_ne_zero hR1Nz (inv_ne_zero hR2Nz), hScale⟩)

/-- **HEADLINE THEOREM 4B (`rp2_live_edges_ge_ten`, `17a-characteristic-frontier.md`):**
Every separating twin on the 6-site, 10-face `ℝP²` triangulation over ANY field `K` must have at
least `10` nontrivial (dimension `≥ 2`) wires. -/
theorem rp2_live_edges_ge_ten {K : Type} [Field K]
    (tw : HyperTNTwinK K rp2Inc rp2Prem) :
    10 ≤ (rp2LiveEdges tw.Dom).card := by
  have hDelLe : (Finset.univ \ rp2LiveEdges tw.Dom).card ≤ 5 :=
    rp2AdmissibleDel_card_le_five _ (rp2_twin_delEdges_admissible tw)
  have hCardAll : (Finset.univ : Finset RP2Edge).card = 15 := by decide
  have hCardSdiff : (Finset.univ \ rp2LiveEdges tw.Dom).card =
      (Finset.univ : Finset RP2Edge).card - (rp2LiveEdges tw.Dom).card :=
    Finset.card_sdiff_of_subset (Finset.subset_univ _)
  have hLe15 : (rp2LiveEdges tw.Dom).card ≤ 15 := by
    rw [← hCardAll]; exact Finset.card_le_card (Finset.subset_univ _)
  omega

/-! ### 4c. Exact Surviving Support Counts `[1, 15, 75, 145, 90, 6]` via Dual Petersen Recurrence -/

private def dualFaces (e : RP2Edge) : Fin 10 × Fin 10 :=
  match e.val.1.val, e.val.2.val with
  | 0, 1 => (0, 1) | 0, 2 => (0, 2) | 0, 3 => (1, 3) | 0, 4 => (2, 4) | 0, 5 => (3, 4)
  | 1, 2 => (0, 5) | 1, 3 => (1, 6) | 1, 4 => (6, 7) | 1, 5 => (5, 7) | 2, 3 => (8, 9)
  | 2, 4 => (2, 8) | 2, 5 => (5, 9) | 3, 4 => (6, 8) | 3, 5 => (3, 9) | 4, 5 => (4, 7)
  | _, _ => (0, 1)

private def dualU (e : RP2Edge) : Fin 10 := (dualFaces e).1
private def dualV (e : RP2Edge) : Fin 10 := (dualFaces e).2

private def lowerDualAdj : ℕ → List ℕ
  | 1 => [0] | 2 => [0] | 3 => [1] | 4 => [2, 3] | 5 => [0]
  | 6 => [1] | 7 => [4, 5, 6] | 8 => [2, 6] | 9 => [3, 5, 8] | _ => []

private lemma dualU_lt_dualV (e : RP2Edge) : (dualU e).val < (dualV e).val := by revert e; decide
private lemma dual_inc_iff (e : RP2Edge) (f : Fin 10) :
    (e.val.1 ∈ rp2FaceAt f ∧ e.val.2 ∈ rp2FaceAt f) ↔ f = dualU e ∨ f = dualV e := by revert e f; decide
private lemma dual_edge_inj (e₁ e₂ : RP2Edge) :
    dualU e₁ = dualU e₂ → dualV e₁ = dualV e₂ → e₁ = e₂ := by revert e₁ e₂; decide
private lemma lowerDualAdj_nodup (v : Fin 10) : (lowerDualAdj v.val).Nodup := by fin_cases v <;> decide

private lemma mem_lowerDualAdj_iff (v : Fin 10) (u : ℕ) :
    u ∈ lowerDualAdj v.val ↔ ∃ e : RP2Edge, (dualU e).val = u ∧ dualV e = v := by
  have h1 : ∀ (v u : Fin 10),
      u.val ∈ lowerDualAdj v.val ↔ ∃ e : RP2Edge, (dualU e).val = u.val ∧ dualV e = v := by decide
  by_cases hu : u < 10
  · exact h1 v ⟨u, hu⟩
  · have hLt : ∀ x ∈ lowerDualAdj v.val, x < 10 := by revert v; decide
    exact ⟨fun hM => (hu (hLt u hM)).elim, fun ⟨e, hU, _⟩ => (hu (hU ▸ (dualU e).isLt)).elim⟩

private lemma rp2AdmissibleDel_iff_dual (S : Finset RP2Edge) :
    rp2AdmissibleDel S ↔ ∀ f : Fin 10, (S.filter fun e => f = dualU e ∨ f = dualV e).card ≤ 1 := by
  unfold rp2AdmissibleDel; rw [rp2Faces_eq_image]
  refine ⟨fun h f => ?_, fun h F hF => ?_⟩
  · convert h (rp2FaceAt f) (Finset.mem_image_of_mem rp2FaceAt (Finset.mem_univ f)) using 2
    ext e; simp [dual_inc_iff]
  · rcases Finset.mem_image.mp hF with ⟨f, _, rfl⟩
    convert h f using 2; ext e; simp [dual_inc_iff]

private def clearBit (m i : ℕ) : ℕ := if m.testBit i then m ^^^ 2 ^ i else m

private lemma testBit_clearBit (m i j : ℕ) :
    (clearBit m i).testBit j = (decide (j ≠ i) && m.testBit j) := by
  unfold clearBit
  by_cases h : m.testBit i = true
  · simp only [h, ↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hji : j = i
    · subst hji; simp [h]
    · simp [hji, Ne.symm hji]
  · have hf : m.testBit i = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hji : j = i
    · subst hji; simp [hf]
    · simp [hji]

private structure Count6 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
deriving DecidableEq

private def Count6.one : Count6 := ⟨1, 0, 0, 0, 0, 0⟩
private def Count6.add (a b : Count6) : Count6 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩
private def Count6.shift (a : Count6) : Count6 := ⟨0, a.c0, a.c1, a.c2, a.c3, a.c4⟩
private def Count6.get (a : Count6) : Fin 6 → ℕ
  | 0 => a.c0 | 1 => a.c1 | 2 => a.c2 | 3 => a.c3 | 4 => a.c4 | 5 => a.c5

private lemma Count6.get_add (a b : Count6) (k : Fin 6) : (a.add b).get k = a.get k + b.get k := by
  fin_cases k <;> rfl
private lemma Count6.get_shift_succ (a : Count6) {k : ℕ} (hk : k + 1 < 6) :
    a.shift.get ⟨k + 1, hk⟩ = a.get ⟨k, by omega⟩ := by
  match k with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl

private def matchCountsAux : ℕ → ℕ → Count6
  | 0, _ => Count6.one
  | v + 1, mask =>
    if !mask.testBit v then matchCountsAux v mask
    else
      let m1 := clearBit mask v
      (lowerDualAdj v).foldl
        (fun acc u => if m1.testBit u then acc.add (matchCountsAux v (clearBit m1 u)).shift else acc)
        (matchCountsAux v m1)

/-- Kernel-checked Petersen matching-polynomial evaluation (~150 calls, <20ms). -/
private lemma matchCountsAux_eval : matchCountsAux 10 1023 = ⟨1, 15, 75, 145, 90, 6⟩ := by decide

private def admissibleSets (v mask : ℕ) : Finset (Finset RP2Edge) :=
  Finset.univ.filter fun S : Finset RP2Edge =>
    rp2AdmissibleDel S ∧ ∀ e ∈ S, (dualU e).val < v ∧ (dualV e).val < v ∧
      mask.testBit (dualU e).val = true ∧ mask.testBit (dualV e).val = true

private lemma mem_admissibleSets {v mask : ℕ} {S : Finset RP2Edge} :
    S ∈ admissibleSets v mask ↔
      rp2AdmissibleDel S ∧ ∀ e ∈ S, (dualU e).val < v ∧ (dualV e).val < v ∧
        mask.testBit (dualU e).val = true ∧ mask.testBit (dualV e).val = true := by
  simp [admissibleSets]
private lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] (l : List α)
    (hNd : l.Nodup) (f : α → ℕ) : (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rcases List.nodup_cons.mp hNd with ⟨ha, hNd'⟩
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using ha), ih hNd']

private lemma foldl_count6_get (l : List ℕ) (f : ℕ → Count6) (init : Count6) (k : Fin 6) :
    (l.foldl (fun acc u => acc.add (f u)) init).get k =
      init.get k + (l.map fun u => (f u).get k).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Count6.get_add]; omega

private lemma matchCountsAux_sound : ∀ (v : ℕ) (_hv : v ≤ 10) (mask : ℕ) (k : Fin 6),
    (matchCountsAux v mask).get k = ((admissibleSets v mask).filter fun S => S.card = k.val).card := by
  classical
  intro v; induction v with
  | zero =>
    intro _ mask k
    have hSet : admissibleSets 0 mask = {∅} := by
      ext S; simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨_, hAll⟩ => Finset.ext fun e => ⟨fun he => (Nat.not_lt_zero _ (hAll e he).1).elim,
        fun he => (Finset.notMem_empty e he).elim⟩, fun h => h ▸ ⟨fun _ _ => by simp, fun _ he => (Finset.notMem_empty _ he).elim⟩⟩
    rw [hSet]; fin_cases k <;> simp [matchCountsAux, Count6.one, Count6.get, Finset.filter_singleton]
  | succ v ih =>
    intro hv mask k
    have hvLt : v < 10 := by omega
    let vf : Fin 10 := ⟨v, hvLt⟩
    dsimp only [matchCountsAux]
    by_cases hBit : mask.testBit v = true
    · simp only [hBit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let m1 := clearBit mask v
      let g (u : ℕ) : Count6 := if m1.testBit u then (matchCountsAux v (clearBit m1 u)).shift else ⟨0, 0, 0, 0, 0, 0⟩
      have hFoldEq : ∀ (l : List ℕ) (init : Count6),
          l.foldl (fun acc u => if m1.testBit u then acc.add (matchCountsAux v (clearBit m1 u)).shift else acc) init =
          l.foldl (fun acc u => acc.add (g u)) init := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a rest ihr =>
          intro init; dsimp only [List.foldl_cons, g]
          by_cases ha : m1.testBit a = true
          · simp only [ha, ↓reduceIte]; exact ihr _
          · have haf : m1.testBit a = false := Bool.eq_false_iff.mpr ha
            simp only [haf, Bool.false_eq_true, ↓reduceIte]
            rw [show init.add ⟨0, 0, 0, 0, 0, 0⟩ = init by cases init; simp [Count6.add]]; exact ihr _
      rw [hFoldEq, foldl_count6_get, ih (by omega) m1 k, list_map_sum_eq_toFinset_sum _ (lowerDualAdj_nodup vf)]
      let All := (admissibleSets (v + 1) mask).filter fun S => S.card = k.val
      let A0 := (admissibleSets v m1).filter fun S => S.card = k.val
      let Au (u : ℕ) := All.filter fun S => ∃ e ∈ S, (dualU e).val = u ∧ dualV e = vf
      have hCardAu : ∀ u ∈ (lowerDualAdj v).toFinset, (g u).get k = (Au u).card := by
        intro u huMem
        rcases (mem_lowerDualAdj_iff vf u).mp (List.mem_toFinset.mp huMem) with ⟨e₀, he₀U, he₀V⟩
        dsimp only [g]
        by_cases huBit : m1.testBit u = true
        · simp only [huBit, ↓reduceIte]
          have huNeV : u ≠ v := ne_of_lt (by have := dualU_lt_dualV e₀; rwa [he₀U, he₀V] at this)
          have huMask : mask.testBit u = true := by
            have := testBit_clearBit mask v u; rw [show m1 = clearBit mask v from rfl] at huBit
            rw [this] at huBit; simpa [huNeV] using huBit
          cases hk : k.val with
          | zero =>
            rw [show k = 0 from Fin.ext hk]; change 0 = (Au u).card; symm
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            rintro S hS
            have hCard0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
            rcases (Finset.mem_filter.mp hS).2 with ⟨e, heS, _⟩
            have := Finset.card_pos.mpr ⟨e, heS⟩; omega
          | succ j =>
            rw [show k = ⟨j + 1, by omega⟩ from Fin.ext hk, Count6.get_shift_succ,
              ih (by omega) (clearBit m1 u) ⟨j, by omega⟩]
            let Dom := (admissibleSets v (clearBit m1 u)).filter fun S => S.card = j
            have hIm : Dom.image (insert e₀) = Au u := by
              ext S
              simp only [Finset.mem_image, Dom, Au, All, admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨S', ⟨⟨hAdm', hBound'⟩, hCard'⟩, rfl⟩
                have he₀Not : e₀ ∉ S' := fun hIn => by
                  have hlt := (hBound' e₀ hIn).2.1; rw [he₀V] at hlt; exact lt_irrefl v hlt
                have hAdmIns : rp2AdmissibleDel (insert e₀ S') := by
                  rw [rp2AdmissibleDel_iff_dual] at hAdm' ⊢; intro f
                  by_cases hf : f = dualU e₀ ∨ f = dualV e₀
                  · have hF1 : ((insert e₀ S').filter fun e => f = dualU e ∨ f = dualV e) = {e₀} := by
                      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro ⟨rfl | heS', hfe⟩; · rfl
                        exfalso; have hb := hBound' e heS'
                        rcases hf with rfl | rfl <;> rcases hfe with h1 | h2
                        · have := hb.2.2.1; rw [← h1, he₀U, testBit_clearBit] at this; simp at this
                        · have := hb.2.2.2; rw [← h2, he₀U, testBit_clearBit] at this; simp at this
                        · exact lt_irrefl v (by have := hb.1; rwa [← h1, he₀V] at this)
                        · exact lt_irrefl v (by have := hb.2.1; rwa [← h2, he₀V] at this)
                      · rintro rfl; exact ⟨Or.inl rfl, hf⟩
                    rw [hF1, Finset.card_singleton]
                  · have hF2 : ((insert e₀ S').filter fun e => f = dualU e ∨ f = dualV e) =
                        S'.filter fun e => f = dualU e ∨ f = dualV e := by
                      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left fun hEq => hf (hEq ▸ h2), h2⟩,
                        fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                    rw [hF2]; exact hAdm' f
                refine ⟨⟨⟨hAdmIns, fun e he => ?_⟩, ?_⟩, ⟨e₀, Finset.mem_insert_self e₀ S', he₀U, he₀V⟩⟩
                · rcases Finset.mem_insert.mp he with rfl | heS'
                  · refine ⟨Nat.lt_succ_of_lt (by have := dualU_lt_dualV e; rwa [he₀V] at this),
                      by rw [he₀V]; exact Nat.lt_succ_self v, by rw [he₀U]; exact huMask, by rw [he₀V]; exact hBit⟩
                  · have hb := hBound' e heS'
                    have h1 := hb.2.2.1; rw [testBit_clearBit, testBit_clearBit] at h1
                    have h2 := hb.2.2.2; rw [testBit_clearBit, testBit_clearBit] at h2
                    simp only [Bool.and_eq_true] at h1 h2
                    exact ⟨Nat.lt_succ_of_lt hb.1, Nat.lt_succ_of_lt hb.2.1, h1.2.2, h2.2.2⟩
                · rw [Finset.card_insert_of_notMem he₀Not, hCard', hk]
              · rintro ⟨⟨⟨hAdm, hBound⟩, hCard⟩, ⟨e, heS, heU, heV⟩⟩
                have heEq : e = e₀ := dual_edge_inj e e₀ (Fin.ext (heU.trans he₀U.symm)) (heV.trans he₀V.symm)
                subst heEq
                refine ⟨S.erase e, ⟨⟨?_, ?_⟩, ?_⟩, Finset.insert_erase heS⟩
                · rw [rp2AdmissibleDel_iff_dual] at hAdm ⊢
                  exact fun f => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset e S))).trans (hAdm f)
                · intro e' he'
                  have he'Ne := (Finset.mem_erase.mp he').1; have he'S := (Finset.mem_erase.mp he').2
                  have hb := hBound e' he'S; rw [rp2AdmissibleDel_iff_dual] at hAdm
                  have hNoSh : ∀ f : Fin 10, (f = dualU e ∨ f = dualV e) → ¬ (f = dualU e' ∨ f = dualV e') := fun f hf1 hf2 => by
                    have hSub : ({e, e'} : Finset RP2Edge) ⊆ S.filter fun x => f = dualU x ∨ f = dualV x := by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨heS, hf1⟩
                      · exact Finset.mem_filter.mpr ⟨he'S, hf2⟩
                    have hC2 : ({e, e'} : Finset RP2Edge).card = 2 := by
                      rw [Finset.card_insert_of_notMem (by simp [he'Ne.symm]), Finset.card_singleton]
                    have := Finset.card_le_card hSub; have := hAdm f; omega
                  have hNeU1 : (dualU e').val ≠ u := fun hE => hNoSh (dualU e) (Or.inl rfl) (Or.inl (Fin.ext (he₀U.trans hE.symm)))
                  have hNeU2 : (dualV e').val ≠ u := fun hE => hNoSh (dualU e) (Or.inl rfl) (Or.inr (Fin.ext (he₀U.trans hE.symm)))
                  have hNeV1 : (dualU e').val ≠ v := fun hE => hNoSh (dualV e) (Or.inr rfl) (Or.inl (Fin.ext (by rw [he₀V]; exact hE.symm)))
                  have hNeV2 : (dualV e').val ≠ v := fun hE => hNoSh (dualV e) (Or.inr rfl) (Or.inr (Fin.ext (by rw [he₀V]; exact hE.symm)))
                  exact ⟨by omega, by omega,
                    by rw [testBit_clearBit, testBit_clearBit]; simp [hNeU1, hNeV1, hb.2.2.1],
                    by rw [testBit_clearBit, testBit_clearBit]; simp [hNeU2, hNeV2, hb.2.2.2]⟩
                · have := Finset.card_erase_of_mem heS; omega
            rw [← hIm, Finset.card_image_of_injOn]
            intro S₁ hS₁ S₂ hS₂ hEq
            have hNot1 : e₀ ∉ S₁ := fun hIn => by
              have hlt := ((mem_admissibleSets.mp (Finset.mem_filter.mp hS₁).1).2 e₀ hIn).2.1
              rw [he₀V] at hlt; exact lt_irrefl v hlt
            have hNot2 : e₀ ∉ S₂ := fun hIn => by
              have hlt := ((mem_admissibleSets.mp (Finset.mem_filter.mp hS₂).1).2 e₀ hIn).2.1
              rw [he₀V] at hlt; exact lt_irrefl v hlt
            simpa [Finset.erase_insert hNot1, Finset.erase_insert hNot2] using congrArg (fun X => X.erase e₀) hEq
        · have huf : m1.testBit u = false := Bool.eq_false_iff.mpr huBit
          simp only [huf, Bool.false_eq_true, ↓reduceIte]
          rw [show (⟨0, 0, 0, 0, 0, 0⟩ : Count6).get k = 0 by fin_cases k <;> rfl]
          symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          rintro S hS; rcases (Finset.mem_filter.mp hS).2 with ⟨e, heS, heU, heV⟩
          have hb := (mem_admissibleSets.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2 e heS
          have huNeV : u ≠ v := ne_of_lt (by have := dualU_lt_dualV e; rwa [heU, heV] at this)
          have hm1 : m1.testBit u = true := by
            dsimp only [m1]; rw [testBit_clearBit]; simp [huNeV, heU ▸ hb.2.2.1]
          exact huBit hm1
      rw [Finset.sum_congr rfl hCardAu]
      have hDisj0 : Disjoint A0 ((lowerDualAdj v).toFinset.biUnion Au) := Finset.disjoint_left.mpr fun S hS0 hSU => by
        rcases Finset.mem_biUnion.mp hSU with ⟨u, _, hSu⟩
        rcases (Finset.mem_filter.mp hSu).2 with ⟨e, heS, _, heV⟩
        have hlt := ((mem_admissibleSets.mp (Finset.mem_filter.mp hS0).1).2 e heS).2.1
        rw [heV] at hlt; exact lt_irrefl v hlt
      have hPairDisj : Set.PairwiseDisjoint (↑(lowerDualAdj v).toFinset : Set ℕ) Au := fun u₁ _ u₂ _ hNe =>
        Finset.disjoint_left.mpr fun S hS1 hS2 => by
          rcases (Finset.mem_filter.mp hS1).2 with ⟨e₁, he₁S, he₁U, he₁V⟩
          rcases (Finset.mem_filter.mp hS2).2 with ⟨e₂, he₂S, he₂U, he₂V⟩
          have heNe : e₁ ≠ e₂ := fun hEq => hNe (by rw [← he₁U, hEq, he₂U])
          have hAdm := (rp2AdmissibleDel_iff_dual S).mp (mem_admissibleSets.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS1).1).1).1 vf
          have hSub : ({e₁, e₂} : Finset RP2Edge) ⊆ S.filter fun e => vf = dualU e ∨ vf = dualV e := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨he₁S, Or.inr he₁V.symm⟩
            · exact Finset.mem_filter.mpr ⟨he₂S, Or.inr he₂V.symm⟩
          have hC2 : ({e₁, e₂} : Finset RP2Edge).card = 2 := by rw [Finset.card_insert_of_notMem (by simp [heNe]), Finset.card_singleton]
          have := Finset.card_le_card hSub; omega
      have hUnion : All = A0 ∪ (lowerDualAdj v).toFinset.biUnion Au := by
        ext S; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · intro hS
          have hSAdm := (mem_admissibleSets.mp (Finset.mem_filter.mp hS).1).1
          have hSBnd := (mem_admissibleSets.mp (Finset.mem_filter.mp hS).1).2
          have hSCard := (Finset.mem_filter.mp hS).2
          by_cases hHitV : ∃ e ∈ S, dualV e = vf
          · right; rcases hHitV with ⟨e, heS, heV⟩
            exact ⟨(dualU e).val, (mem_lowerDualAdj_iff vf (dualU e).val).mpr ⟨e, rfl, heV⟩,
              Finset.mem_filter.mpr ⟨hS, ⟨e, heS, rfl, heV⟩⟩⟩
          · left; push Not at hHitV
            refine Finset.mem_filter.mpr ⟨mem_admissibleSets.mpr ⟨hSAdm, fun e he => ?_⟩, hSCard⟩
            have hb := hSBnd e he
            have hVne : (dualV e).val ≠ v := fun hEq => hHitV e he (Fin.ext hEq)
            have hVlt : (dualV e).val < v := by omega
            have hUlt : (dualU e).val < v := lt_trans (dualU_lt_dualV e) hVlt
            exact ⟨hUlt, hVlt, by dsimp only [m1]; rw [testBit_clearBit]; simp [ne_of_lt hUlt, hb.2.2.1],
              by dsimp only [m1]; rw [testBit_clearBit]; simp [hVne, hb.2.2.2]⟩
        · rintro (hS0 | ⟨_, _, hSu⟩)
          · have hSAdm := (mem_admissibleSets.mp (Finset.mem_filter.mp hS0).1).1
            have hSBnd := (mem_admissibleSets.mp (Finset.mem_filter.mp hS0).1).2
            have hSCard := (Finset.mem_filter.mp hS0).2
            refine Finset.mem_filter.mpr ⟨mem_admissibleSets.mpr ⟨hSAdm, fun e he => ?_⟩, hSCard⟩
            have hb := hSBnd e he
            have h1 := hb.2.2.1; dsimp only [m1] at h1; rw [testBit_clearBit] at h1
            have h2 := hb.2.2.2; dsimp only [m1] at h2; rw [testBit_clearBit] at h2
            simp only [Bool.and_eq_true] at h1 h2
            exact ⟨Nat.lt_succ_of_lt hb.1, Nat.lt_succ_of_lt hb.2.1, h1.2, h2.2⟩
          · exact (Finset.mem_filter.mp hSu).1
      rw [← Finset.card_biUnion hPairDisj, ← Finset.card_union_of_disjoint hDisj0, ← hUnion]
    · have hFalse : mask.testBit v = false := Bool.eq_false_iff.mpr hBit
      simp only [hFalse, Bool.not_false, ↓reduceIte]; rw [ih (by omega) mask k]
      congr 2; ext S; simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => forall₂_congr fun e _ =>
        ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, h3, h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => by
          have hNe1 : (dualU e).val ≠ v := fun hEq => by rw [hEq, hFalse] at h3; cases h3
          have hNe2 : (dualV e).val ≠ v := fun hEq => by rw [hEq, hFalse] at h4; cases h4
          exact ⟨by omega, by omega, h3, h4⟩⟩

/-- **HEADLINE THEOREM 4C (`rp2_surviving_support_counts`, `17a-characteristic-frontier.md`, `17a-rp2-check.py`):**
The exact counts of admissible deletion masks `S ⊆ RP2Edge` (equivalently, surviving support masks
on `K₆` avoiding isolated sites in all 10 `ℝP²` faces) by deletion size `0..5` are
`[1, 15, 75, 145, 90, 6]`, with `0` admissible masks of size `≥ 6`. -/
theorem rp2_surviving_support_counts :
    (List.finRange 6).map (fun k =>
      ((Finset.univ : Finset (Finset RP2Edge)).filter
        fun S => rp2AdmissibleDel S ∧ S.card = k.val).card) =
      [1, 15, 75, 145, 90, 6] ∧
    (∀ S : Finset RP2Edge, rp2AdmissibleDel S → S.card ≤ 5) := by
  have hAllEq : admissibleSets 10 1023 = Finset.univ.filter rp2AdmissibleDel := by
    ext S; simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _ e _
    have hBitAll : ∀ f : Fin 10, (1023 : ℕ).testBit f.val = true := by decide
    exact ⟨(dualU e).isLt, (dualV e).isLt, hBitAll (dualU e), hBitAll (dualV e)⟩
  have hAt : ∀ k : Fin 6,
      ((Finset.univ : Finset (Finset RP2Edge)).filter fun S => rp2AdmissibleDel S ∧ S.card = k.val).card =
      (matchCountsAux 10 1023).get k := fun k => by
    rw [matchCountsAux_sound 10 le_rfl 1023 k, hAllEq, Finset.filter_filter]
  refine ⟨?_, rp2AdmissibleDel_card_le_five⟩
  simp_rw [hAt, matchCountsAux_eval]; decide

end Part4RP2FaceTest

end Causality.R17.CharTransferAndRP2
