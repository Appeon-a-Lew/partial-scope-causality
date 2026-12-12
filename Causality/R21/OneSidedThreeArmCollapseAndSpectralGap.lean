import Causality.R19.DecidabilityCollapseAndLCS

/-!
# Round 21 (Track 21B, Module #155): Universal One-Sided 3-Arm `Θ` Collapse, 3-Arm Character Splitting & 4-Arm Abelian-4th-Arm Collapse, and Unconditional No-Width-3 Spectral Gap
(`Causality.R21.OneSidedThreeArmCollapseAndSpectralGap`)

Formalizes Track 21B (`21b-mihailova-multiarm-decidability.md` & `21b-mihailova-multiarm-verify.py`)
with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO
`Mathlib.Analysis.*` imports:

1. **Part 1 — Universal Abelian Character Extension (Arbitrary Groups, Finite or Infinite):**
   - `commChar_extend`: every homomorphism `χ : H →* Kˣ` from a subgroup `H` of an arbitrary
     (finite or infinite) `CommGroup G` into an algebraically closed field `K` extends to `G →* Kˣ`.
   - `exists_commChar_ne_one`: separates any `d ≠ 1` in any `CommGroup G` over any
     `[Field K] [CharZero K] [IsAlgClosed K]` (in particular `ℂ`).

2. **Part 2 — Theorem 1 & Theorem 2: 3-Arm Character Splitting, Universal One-Sided (`V = {1}`)
   3-Arm `Θ` Scalar Collapse (ZERO Connectivity Hypotheses!), and 4-Arm Abelian-4th-Arm Collapse:**
   - `threeArm_subgroup_char_splits` & `threeArm_subgroup_char_splits_complex` (**Theorem 2.1**):
     every 1D character `Φ : H →* Kˣ` (and `ℂˣ`) on any subgroup `H ≤ G₁ × G₂ × G₃` splits as
     `Φ ⟨(a, b, c), h⟩ = f₁ a * f₂ b * f₃ c`.
   - `universal_oneSided_threeArm_scalar_collapse` &
     `universal_oneSided_threeArm_scalar_collapse_complex` (**Theorem 1.1**):
     for every three groups `G₁, G₂, G₃` (finite or infinite), every `U ≤ G₁ × G₂ × G₃`, and
     every `r₀ ∉ U`, there exist `f₁, f₂, f₃` into `Kˣ` (and `ℂˣ`) equal to `1` on `U` and `≠ 1`
     on `r₀`.
   - Unconditional separate-hub 3-arm `Θ` tensor-network consequences (ZERO connectivity
     hypotheses and ZERO target restrictions):
     `universal_oneSided_intLattice_implies_invEntails`,
     `universal_oneSided_inv_iff_intLattice`,
     `universal_oneSided_scalar_collapse_complex`,
     `universal_oneSided_inv_decidable`.
   - `fourArm_abelian_fourth_collapse` & `fourArm_abelian_fourth_collapse_complex`
     (**Corollary 2.2**): 4-arm `V = {1}` collapse whenever `π₄(U) / N₄` is abelian.

3. **Part 3 — Sharp `ℝ`-vs-`ℂ` Contrast on `C₄³`:**
   - `c4Cubed_no_real_d1_separator`: ZERO real `d = 1` separators on `U = {(a, b, a + b)}`, `r₀ = (0, 0, 2)`.
   - `c4Cubed_complex_d1_separator`: explicit complex `d = 1` separator via `i^x`.
   - `c4Cubed_real_d2_integer_witness` & `c4CubedProblem_R_vs_C_contrast`: explicit real `d = 2`
     integer rotation witness (`Z⁰ = 4 ≠ -4 = Z¹`) and full tensor-network certification
     `¬ InvTwinLE ℝ c4CubedProblem 1 ∧ InvTwinLE ℂ c4CubedProblem 1 ∧ InvTwinLE ℝ c4CubedProblem 2`.

4. **Part 4 — Theorem 3: Unconditional No-Width-3 Spectral Gap Theorem & Sharp `d = 4` Witness:**
   - Upper-triangularization over `[Field K] [IsAlgClosed K]` and Newton's identities for `d ≤ 3`.
   - `no_width3_spectral_gap_charpoly`, `no_width3_spectral_gap_similar`,
     `no_width3_spectral_gap_power_trace`, `no_width3_spectral_gap_complex`: for every
     `P : Finset ℕ+` with `¬ HasWidth2Partition P`, NO `d ≤ 3` matrix pair separates `P`.
   - `P1_not_hasWidth2Partition`, `P1_no_sep_le_three`, `P1_sharp_d4_witness_of_primRoot30`, and
     `P1_sharp_d4_witness_complex`: sharp `d = 4` witness for `P₁ = {6, 10, 14, 15, 21, 35}` over
     `ℚ(ζ₃₀)` and `ℂ`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace R21
namespace OneSidedThreeArmCollapseAndSpectralGap

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCTwoLongArmDecidableAndNonabelian
open Causality.R17.ThreeArmCosetsAndA5
open Causality.R18.ThreeArmProperProjAndLattice
open Causality.R19.DecidabilityCollapseAndLCS

/-! ==========================================================================
## Part 1 — Universal Abelian Character Extension (Arbitrary Groups)
========================================================================== -/

section UniversalAbelianCharExtension

private lemma neg_one_units_ne_one {K : Type*} [Field K] [CharZero K] : (-1 : Kˣ) ≠ 1 := by
  intro h
  have hK : (-1 : K) = 1 := congrArg Units.val h
  have h0 : (1 : K) + (-1 : K) = 0 := add_neg_cancel 1
  rw [hK, one_add_one_eq_two] at h0
  exact two_ne_zero h0

/-- In an algebraically closed field `K`, every unit admits an `m`-th root for `m > 0`. -/
lemma exists_pow_eq_units {K : Type*} [Field K] [IsAlgClosed K]
    (c : Kˣ) {m : ℕ} (hm : 0 < m) : ∃ ζ : Kˣ, ζ ^ m = c := by
  let p : Polynomial K := Polynomial.X ^ m - Polynomial.C (c : K)
  have hpNat : p.natDegree = m := by
    dsimp only [p]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
    exact hm
  have hpDeg : p.degree ≠ 0 := fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  rcases IsAlgClosed.exists_root p hpDeg with ⟨ζ, hζ⟩
  have hPow : ζ ^ m = (c : K) := by
    have hEv : Polynomial.eval ζ p = 0 := hζ
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hEv
    exact sub_eq_zero.mp hEv
  have hζNe : ζ ≠ 0 := fun h0 => c.ne_zero (by rw [← hPow, h0, zero_pow (by omega)])
  exact ⟨Units.mk0 ζ hζNe, Units.ext (by simpa using hPow)⟩

/-- In an algebraically closed characteristic-0 field `K`, every `m ≥ 2` admits a nontrivial
`m`-th root of unity `ζ ∈ Kˣ`. -/
lemma exists_nontrivial_root_of_unity {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {m : ℕ} (hm : 2 ≤ m) : ∃ ζ : Kˣ, ζ ^ m = 1 ∧ ζ ≠ 1 := by
  let f : Polynomial K := ∑ j ∈ Finset.range m, Polynomial.X ^ j
  have hfNat : f.natDegree = m - 1 := by
    have hSplit :
        f = (∑ j ∈ Finset.range (m - 1), Polynomial.X ^ j) + Polynomial.X ^ (m - 1) := by
      dsimp only [f]
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact Finset.sum_range_succ _ _
    rw [hSplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_lt]
    exact ⟨by omega, fun j hj => by
      dsimp only [Function.comp_apply]; rw [Polynomial.natDegree_X_pow]
      exact Finset.mem_range.mp hj⟩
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
    rw [hSum0, mul_zero] at hGeom
    exact sub_eq_zero.mp hGeom.symm
  have hζNe0 : ζ ≠ 0 := fun h0 => one_ne_zero (by rw [← hPow1, h0, zero_pow (by omega)])
  have hζNe1 : ζ ≠ 1 := fun h1 => by
    rw [h1] at hSum0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hSum0
    exact Nat.cast_ne_zero.mpr (by omega) hSum0
  exact ⟨Units.mk0 ζ hζNe0, Units.ext (by simpa using hPow1),
    fun hEq => hζNe1 (congrArg Units.val hEq)⟩

/-- One-step character extension from `H ≤ G` to `H ⊔ ⟨a⟩` in an arbitrary `CommGroup G`. -/
private lemma commChar_extend_one {K G : Type*} [Field K] [IsAlgClosed K] [CommGroup G]
    (H : Subgroup G) (χ : H →* Kˣ) (a : G) :
    ∃ χ' : (H ⊔ Subgroup.zpowers a : Subgroup G) →* Kˣ,
      ∀ h : H, χ' ⟨h.1, Subgroup.mem_sup_left h.2⟩ = χ h := by
  classical
  have hRep : ∀ x : (H ⊔ Subgroup.zpowers a : Subgroup G),
      ∃ p : H × ℤ, p.1.1 * a ^ p.2 = x.1 := fun x => by
    rcases Subgroup.mem_sup.mp x.2 with ⟨h, hh, y, hy, hxy⟩
    rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
    exact ⟨(⟨h, hh⟩, k), hxy⟩
  have hMulRep : ∀ x y : (H ⊔ Subgroup.zpowers a : Subgroup G),
      (hRep (x * y)).choose.1.1 * a ^ (hRep (x * y)).choose.2 =
        ((hRep x).choose.1 * (hRep y).choose.1).1 *
          a ^ ((hRep x).choose.2 + (hRep y).choose.2) := fun x y => by
    rw [(hRep (x * y)).choose_spec]
    change x.1 * y.1 =
      ((hRep x).choose.1.1 * (hRep y).choose.1.1) * a ^ ((hRep x).choose.2 + (hRep y).choose.2)
    conv_lhs => rw [← (hRep x).choose_spec, ← (hRep y).choose_spec]
    rw [zpow_add]; ac_rfl
  by_cases hTor : ∃ n : ℕ, 0 < n ∧ a ^ n ∈ H
  · let m := Nat.find hTor
    have hmPos : 0 < m := (Nat.find_spec hTor).1
    have hmMem : a ^ m ∈ H := (Nat.find_spec hTor).2
    rcases exists_pow_eq_units (χ ⟨a ^ m, hmMem⟩) hmPos with ⟨ζ, hζPow⟩
    have hWD : ∀ {h₁ h₂ : H} {k₁ k₂ : ℤ},
        h₁.1 * a ^ k₁ = h₂.1 * a ^ k₂ → χ h₁ * ζ ^ k₁ = χ h₂ * ζ ^ k₂ := fun {h₁ h₂ k₁ k₂} hEq => by
      have hDiff : a ^ (k₁ - k₂) = h₁.1⁻¹ * h₂.1 := by
        rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, hEq, mul_inv_cancel_right]
      let r : ℤ := (k₁ - k₂) % (m : ℤ)
      let q : ℤ := (k₁ - k₂) / (m : ℤ)
      have hDiv : k₁ - k₂ = (m : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have hrLt : r < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hrMem : a ^ r ∈ H := by
        have : a ^ r = a ^ (k₁ - k₂) * ((a ^ m) ^ q)⁻¹ := by
          rw [hDiv, zpow_add, zpow_mul, zpow_natCast, mul_comm ((a ^ m) ^ q), mul_inv_cancel_right]
        rw [this]
        exact H.mul_mem (hDiff ▸ H.mul_mem (H.inv_mem h₁.2) h₂.2)
          (H.inv_mem (H.zpow_mem hmMem q))
      have hrZero : r = 0 := by
        by_contra hrNe
        exact Nat.find_min hTor (show r.toNat < m by omega)
          ⟨by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrMem⟩
      have hDq : k₁ - k₂ = (m : ℤ) * q := by rw [hDiv, hrZero, add_zero]
      have hRelH : (⟨a ^ m, hmMem⟩ : H) ^ q = h₁⁻¹ * h₂ := Subtype.ext <| by
        change (a ^ m) ^ q = h₁.1⁻¹ * h₂.1
        rw [← zpow_natCast, ← zpow_mul, ← hDq, hDiff]
      have hZetaRel : ζ ^ (k₁ - k₂) = (χ h₁)⁻¹ * χ h₂ := by
        rw [hDq, zpow_mul, zpow_natCast, hζPow, ← map_zpow, hRelH, map_mul, map_inv]
      calc χ h₁ * ζ ^ k₁ = (χ h₁ * ζ ^ (k₁ - k₂)) * ζ ^ k₂ := by
            rw [mul_assoc, ← zpow_add, sub_add_cancel]
        _ = χ h₂ * ζ ^ k₂ := by rw [hZetaRel, mul_inv_cancel_left]
    refine ⟨{
      toFun := fun x => χ (hRep x).choose.1 * ζ ^ (hRep x).choose.2
      map_one' := by
        simpa using hWD (h₁ := (hRep 1).choose.1) (h₂ := 1) (k₁ := (hRep 1).choose.2) (k₂ := 0)
          (by simpa using (hRep 1).choose_spec)
      map_mul' := fun x y => by
        have hW := hWD (hMulRep x y)
        rw [map_mul, zpow_add] at hW
        calc χ (hRep (x * y)).choose.1 * ζ ^ (hRep (x * y)).choose.2
            = (χ (hRep x).choose.1 * χ (hRep y).choose.1) *
                (ζ ^ (hRep x).choose.2 * ζ ^ (hRep y).choose.2) := hW
          _ = (χ (hRep x).choose.1 * ζ ^ (hRep x).choose.2) *
                (χ (hRep y).choose.1 * ζ ^ (hRep y).choose.2) := by ac_rfl }, ?_⟩
    intro h
    simpa using hWD (h₁ := (hRep ⟨h.1, Subgroup.mem_sup_left h.2⟩).choose.1) (h₂ := h)
      (k₁ := (hRep ⟨h.1, Subgroup.mem_sup_left h.2⟩).choose.2) (k₂ := 0)
      (by simpa using (hRep ⟨h.1, Subgroup.mem_sup_left h.2⟩).choose_spec)
  · push Not at hTor
    have hNoZ : ∀ k : ℤ, a ^ k ∈ H → k = 0 := fun k hk => by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · exact hTor (-k).toNat (by omega) (by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]; exact H.inv_mem hk)
      · exact hTor k.toNat (by omega) (by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact hk)
    have hWD : ∀ {h₁ h₂ : H} {k₁ k₂ : ℤ},
        h₁.1 * a ^ k₁ = h₂.1 * a ^ k₂ → χ h₁ = χ h₂ := fun {h₁ h₂ k₁ k₂} hEq => by
      have hDiff : a ^ (k₁ - k₂) = h₁.1⁻¹ * h₂.1 := by
        rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, hEq, mul_inv_cancel_right]
      have hkEq : k₁ - k₂ = 0 := hNoZ (k₁ - k₂) (hDiff ▸ H.mul_mem (H.inv_mem h₁.2) h₂.2)
      have hhEq : h₁ = h₂ := Subtype.ext <|
        inv_mul_eq_one.mp (by rw [← hDiff, hkEq, zpow_zero])
      rw [hhEq]
    refine ⟨{
      toFun := fun x => χ (hRep x).choose.1
      map_one' := by
        simpa using hWD (h₁ := (hRep 1).choose.1) (h₂ := 1) (k₁ := (hRep 1).choose.2) (k₂ := 0)
          (by simpa using (hRep 1).choose_spec)
      map_mul' := fun x y => by simpa [map_mul] using hWD (hMulRep x y) }, ?_⟩
    intro h
    exact hWD (h₁ := (hRep ⟨h.1, Subgroup.mem_sup_left h.2⟩).choose.1) (h₂ := h)
      (k₁ := (hRep ⟨h.1, Subgroup.mem_sup_left h.2⟩).choose.2) (k₂ := 0)
      (by simpa using (hRep ⟨h.1, Subgroup.mem_sup_left h.2⟩).choose_spec)

private structure PartialChar (G K : Type*) [CommGroup G] [Field K] where
  dom : Subgroup G
  hom : dom →* Kˣ

private instance partialCharPartialOrder {G K : Type*} [CommGroup G] [Field K] :
    PartialOrder (PartialChar G K) where
  le p q := ∃ hle : p.dom ≤ q.dom, ∀ x : p.dom, q.hom ⟨x.1, hle x.2⟩ = p.hom x
  le_refl _ := ⟨le_rfl, fun _ => rfl⟩
  le_trans _ _ _ := fun ⟨h1, e1⟩ ⟨h2, e2⟩ =>
    ⟨h1.trans h2, fun x => (e2 ⟨x.1, h1 x.2⟩).trans (e1 x)⟩
  le_antisymm p q := fun ⟨h1, e1⟩ ⟨h2, _⟩ => by
    cases p with | mk dp hp =>
    cases q with | mk dq hq =>
    dsimp only at h1 h2 e1
    have hdom : dp = dq := le_antisymm h1 h2
    subst hdom
    congr 1
    exact MonoidHom.ext fun x => (e1 x).symm

/-- **Universal Abelian Character Extension Theorem (Finite or Infinite `CommGroup G`):**
Every homomorphism `χ : H →* Kˣ` from a subgroup `H` of an arbitrary commutative group `G`
into the units of an algebraically closed field `K` extends to a homomorphism `χ' : G →* Kˣ`. -/
theorem commChar_extend {K G : Type*} [Field K] [IsAlgClosed K] [CommGroup G]
    (H : Subgroup G) (χ : H →* Kˣ) :
    ∃ χ' : G →* Kˣ, ∀ h : H, χ' h.1 = χ h := by
  classical
  let p₀ : PartialChar G K := ⟨H, χ⟩
  let ExtType := { p : PartialChar G K // p₀ ≤ p }
  have : Nonempty ExtType := ⟨⟨p₀, le_rfl⟩⟩
  have hZorn : ∃ m : ExtType, IsMax m := by
    apply zorn_le_nonempty
    intro c hc ⟨p₁, hp₁⟩
    let D : Subgroup G :=
      { carrier := { g : G | ∃ p ∈ c, g ∈ p.1.dom }
        one_mem' := ⟨p₁, hp₁, p₁.1.dom.one_mem⟩
        mul_mem' := fun {a b} ⟨pa, hpa, ha⟩ ⟨pb, hpb, hb⟩ => by
          rcases hc.total hpa hpb with hab | hba
          · exact ⟨pb, hpb, pb.1.dom.mul_mem (hab.1 ha) hb⟩
          · exact ⟨pa, hpa, pa.1.dom.mul_mem ha (hba.1 hb)⟩
        inv_mem' := fun {a} ⟨pa, hpa, ha⟩ => ⟨pa, hpa, pa.1.dom.inv_mem ha⟩ }
    have hAgree : ∀ {p q : ExtType}, p ∈ c → q ∈ c →
        ∀ {g : G} (hp : g ∈ p.1.dom) (hq : g ∈ q.1.dom),
          p.1.hom ⟨g, hp⟩ = q.1.hom ⟨g, hq⟩ := fun {p q} hpc hqc {g} hp hq => by
      rcases hc.total hpc hqc with hpq | hqp
      · exact (hpq.2 ⟨g, hp⟩).symm
      · exact hqp.2 ⟨g, hq⟩
    let ψ : D →* Kˣ :=
      { toFun := fun x => x.2.choose.1.hom ⟨x.1, x.2.choose_spec.2⟩
        map_one' := by
          change (1 : D).2.choose.1.hom (1 : (1 : D).2.choose.1.dom) = 1
          exact map_one _
        map_mul' := fun x y => by
          let px := x.2.choose; let py := y.2.choose; let pxy := (x * y).2.choose
          rcases hc.total x.2.choose_spec.1 y.2.choose_spec.1 with h1 | h2
          · have hx' : x.1 ∈ py.1.dom := h1.1 x.2.choose_spec.2
            have hmul : (x * y).1 ∈ py.1.dom := py.1.dom.mul_mem hx' y.2.choose_spec.2
            rw [hAgree (x * y).2.choose_spec.1 y.2.choose_spec.1 (x * y).2.choose_spec.2 hmul,
              show (⟨(x * y).1, hmul⟩ : py.1.dom) = ⟨x.1, hx'⟩ * ⟨y.1, y.2.choose_spec.2⟩ from rfl,
              map_mul, hAgree x.2.choose_spec.1 y.2.choose_spec.1 x.2.choose_spec.2 hx']
          · have hy' : y.1 ∈ px.1.dom := h2.1 y.2.choose_spec.2
            have hmul : (x * y).1 ∈ px.1.dom := px.1.dom.mul_mem x.2.choose_spec.2 hy'
            rw [hAgree (x * y).2.choose_spec.1 x.2.choose_spec.1 (x * y).2.choose_spec.2 hmul,
              show (⟨(x * y).1, hmul⟩ : px.1.dom) = ⟨x.1, x.2.choose_spec.2⟩ * ⟨y.1, hy'⟩ from rfl,
              map_mul, hAgree y.2.choose_spec.1 x.2.choose_spec.1 y.2.choose_spec.2 hy'] }
    let ubRaw : PartialChar G K := ⟨D, ψ⟩
    have hLeUb : ∀ p ∈ c, p.1 ≤ ubRaw := fun p hpc =>
      ⟨fun g hg => ⟨p, hpc, hg⟩, fun x => by
        have hxD : x.1 ∈ D := ⟨p, hpc, x.2⟩
        exact hAgree hxD.choose_spec.1 hpc hxD.choose_spec.2 x.2⟩
    exact ⟨⟨ubRaw, p₁.2.trans (hLeUb p₁ hp₁)⟩, fun p hpc => hLeUb p hpc⟩
  rcases hZorn with ⟨m, hmMax⟩
  have hTop : ∀ a : G, a ∈ m.1.dom := fun a => by
    by_contra ha
    rcases commChar_extend_one m.1.dom m.1.hom a with ⟨χ', hχ'⟩
    have hmLe : m.1 ≤ ⟨m.1.dom ⊔ Subgroup.zpowers a, χ'⟩ := ⟨le_sup_left, hχ'⟩
    have hBack : (⟨⟨m.1.dom ⊔ Subgroup.zpowers a, χ'⟩, m.2.trans hmLe⟩ : ExtType) ≤ m :=
      hmMax hmLe
    exact ha (hBack.1 (Subgroup.mem_sup_right (Subgroup.mem_zpowers a)))
  exact ⟨{
    toFun := fun g => m.1.hom ⟨g, hTop g⟩
    map_one' := map_one m.1.hom
    map_mul' := fun x y => map_mul m.1.hom ⟨x, hTop x⟩ ⟨y, hTop y⟩ }, fun h => m.2.2 h⟩

/-- Every nontrivial element `d ≠ 1` in an **arbitrary** (finite or infinite) commutative group `G`
is separated by a character `χ : G →* Kˣ` over any `[Field K] [CharZero K] [IsAlgClosed K]`. -/
theorem exists_commChar_ne_one {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] {d : G} (hd : d ≠ 1) :
    ∃ χ : G →* Kˣ, χ d ≠ 1 := by
  classical
  have hRep : ∀ x : Subgroup.zpowers d, ∃ k : ℤ, d ^ k = x.1 := fun x =>
    Subgroup.mem_zpowers_iff.mp x.2
  have hBase : ∃ χ₀ : Subgroup.zpowers d →* Kˣ, χ₀ ⟨d, Subgroup.mem_zpowers d⟩ ≠ 1 := by
    by_cases hTor : ∃ n : ℕ, 0 < n ∧ d ^ n = 1
    · let m := Nat.find hTor
      have hmPos : 0 < m := (Nat.find_spec hTor).1
      have hmPow : d ^ m = 1 := (Nat.find_spec hTor).2
      have hmGe2 : 2 ≤ m := by
        by_contra hlt; have hm1 : m = 1 := by omega
        rw [hm1, pow_one] at hmPow; exact hd hmPow
      rcases exists_nontrivial_root_of_unity (K := K) hmGe2 with ⟨ζ, hζPow, hζNe1⟩
      have hWD : ∀ {k₁ k₂ : ℤ}, d ^ k₁ = d ^ k₂ → ζ ^ k₁ = ζ ^ k₂ := fun {k₁ k₂} hEq => by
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
          exact Nat.find_min hTor (show r.toNat < m by omega)
            ⟨by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrPow⟩
        have hζDiff : ζ ^ (k₁ - k₂) = 1 := by
          rw [hDiv, hrZero, add_zero, zpow_mul, zpow_natCast, hζPow, one_zpow]
        exact mul_inv_eq_one.mp (by rwa [← zpow_sub])
      refine ⟨{
        toFun := fun x => ζ ^ (hRep x).choose
        map_one' := by
          rw [hWD (k₂ := 0) (by rw [zpow_zero]; exact (hRep 1).choose_spec), zpow_zero]
        map_mul' := fun x y => by
          rw [hWD (k₂ := (hRep x).choose + (hRep y).choose) (by
            rw [zpow_add, (hRep (x * y)).choose_spec, (hRep x).choose_spec, (hRep y).choose_spec]; rfl),
            zpow_add] }, ?_⟩
      change ζ ^ (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose ≠ 1
      rw [hWD (k₂ := 1) (by rw [zpow_one]; exact (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose_spec),
        zpow_one]
      exact hζNe1
    · push Not at hTor
      have hInj : ∀ {k₁ k₂ : ℤ}, d ^ k₁ = d ^ k₂ → k₁ = k₂ := fun {k₁ k₂} hEq => by
        by_contra hne
        have hDiff : d ^ (k₁ - k₂) = 1 := by rw [zpow_sub, hEq, mul_inv_cancel]
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
        · exact hTor (-(k₁ - k₂)).toNat (by omega) (by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, hDiff, inv_one])
        · exact hTor (k₁ - k₂).toNat (by omega) (by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact hDiff)
      refine ⟨{
        toFun := fun x => (-1 : Kˣ) ^ (hRep x).choose
        map_one' := by
          have h0 : (hRep 1).choose = 0 := hInj (by rw [zpow_zero]; exact (hRep 1).choose_spec)
          rw [h0, zpow_zero]
        map_mul' := fun x y => by
          have hM : (hRep (x * y)).choose = (hRep x).choose + (hRep y).choose := hInj (by
            rw [zpow_add, (hRep (x * y)).choose_spec, (hRep x).choose_spec, (hRep y).choose_spec]; rfl)
          rw [hM, zpow_add] }, ?_⟩
      have h1 : (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose = 1 :=
        hInj (by rw [zpow_one]; exact (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose_spec)
      change (-1 : Kˣ) ^ (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose ≠ 1
      rw [h1, zpow_one]
      exact neg_one_units_ne_one
  rcases hBase with ⟨χ₀, hχ₀⟩
  rcases commChar_extend (Subgroup.zpowers d) χ₀ with ⟨χ, hχ⟩
  exact ⟨χ, by rw [hχ ⟨d, Subgroup.mem_zpowers d⟩]; exact hχ₀⟩

end UniversalAbelianCharExtension

/-! ==========================================================================
## Part 2 — Unified Core: 3-Arm Character Splitting (Theorem 2), Universal
One-Sided 3-Arm `Θ` Collapse (Theorem 1), and 4-Arm Abelian-4th-Arm Collapse
========================================================================== -/

section ThreeArmCharSplitAndCollapse

/-- Arm-3 kernel `N₃ = { z ∈ G₃ | (1, 1, z) ∈ H }`. -/
def arm3Ker {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) : Subgroup G₃ where
  carrier := { z | ((1 : G₁), (1 : G₂), z) ∈ H }
  one_mem' := H.one_mem
  mul_mem' ha hb := by simpa using H.mul_mem ha hb
  inv_mem' ha := by simpa using H.inv_mem ha

/-- Arm-3 lift subgroup `M₁₃ = { z ∈ G₃ | ∃ b : G₂, (1, b, z) ∈ H }`. -/
def arm3Lift13 {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) : Subgroup G₃ where
  carrier := { z | ∃ b : G₂, ((1 : G₁), b, z) ∈ H }
  one_mem' := ⟨1, H.one_mem⟩
  mul_mem' := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ => ⟨b₁ * b₂, by simpa using H.mul_mem h₁ h₂⟩
  inv_mem' := fun ⟨b₁, h₁⟩ => ⟨b₁⁻¹, by simpa using H.inv_mem h₁⟩

/-- Arm-3 lift subgroup `M₂₃ = { z ∈ G₃ | ∃ a : G₁, (a, 1, z) ∈ H }`. -/
def arm3Lift23 {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) : Subgroup G₃ where
  carrier := { z | ∃ a : G₁, (a, (1 : G₂), z) ∈ H }
  one_mem' := ⟨1, H.one_mem⟩
  mul_mem' := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ => ⟨a₁ * a₂, by simpa using H.mul_mem h₁ h₂⟩
  inv_mem' := fun ⟨a₁, h₁⟩ => ⟨a₁⁻¹, by simpa using H.inv_mem h₁⟩

/-- Arm-3 projection `H₃ = π₃(H) ≤ G₃`. -/
def arm3Proj {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) : Subgroup G₃ where
  carrier := { z | ∃ a : G₁, ∃ b : G₂, (a, b, z) ∈ H }
  one_mem' := ⟨1, 1, H.one_mem⟩
  mul_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ =>
    ⟨a₁ * a₂, b₁ * b₂, by simpa using H.mul_mem h₁ h₂⟩
  inv_mem' := fun ⟨a₁, b₁, h₁⟩ => ⟨a₁⁻¹, b₁⁻¹, by simpa using H.inv_mem h₁⟩

private lemma arm3Ker_le_inter {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) :
    arm3Ker H ≤ arm3Lift13 H ⊓ arm3Lift23 H := fun _ hz => ⟨⟨1, hz⟩, ⟨1, hz⟩⟩

private lemma arm3Lift13_le_proj {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) : arm3Lift13 H ≤ arm3Proj H := fun _ ⟨b, hb⟩ => ⟨1, b, hb⟩

private lemma arm3Lift23_le_proj {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) : arm3Lift23 H ≤ arm3Proj H := fun _ ⟨a, ha⟩ => ⟨a, 1, ha⟩

private lemma arm3Lift23_conj_mem {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) {h z : G₃} (hh : h ∈ arm3Proj H) (hz : z ∈ arm3Lift23 H) :
    h * z * h⁻¹ ∈ arm3Lift23 H := by
  rcases hh with ⟨a, b, hab⟩; rcases hz with ⟨a', ha'⟩
  exact ⟨a * a' * a⁻¹, by simpa [mul_assoc] using H.mul_mem (H.mul_mem hab ha') (H.inv_mem hab)⟩

private lemma arm3Ker_conj_mem {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) {h z : G₃} (hh : h ∈ arm3Proj H) (hz : z ∈ arm3Ker H) :
    h * z * h⁻¹ ∈ arm3Ker H := by
  rcases hh with ⟨a, b, hab⟩
  simpa [arm3Ker, mul_assoc] using H.mul_mem (H.mul_mem hab hz) (H.inv_mem hab)

/-- **Commutator Sandwich `[M₁₃, M₂₃] ≤ N₃`:**
For any `x ∈ M₁₃` and `y ∈ M₂₃`, their commutator `x * y * x⁻¹ * y⁻¹` lies in `N₃`. -/
lemma arm3_commutator_mem_ker {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) {x y : G₃} (hx : x ∈ arm3Lift13 H) (hy : y ∈ arm3Lift23 H) :
    x * y * x⁻¹ * y⁻¹ ∈ arm3Ker H := by
  rcases hx with ⟨b, hb⟩; rcases hy with ⟨a, ha⟩
  have hC := H.mul_mem (H.mul_mem (H.mul_mem hb ha) (H.inv_mem hb)) (H.inv_mem ha)
  have hEq : ((1 : G₁), (1 : G₂), x * y * x⁻¹ * y⁻¹) =
      (1, b, x) * (a, 1, y) * (1, b, x)⁻¹ * (a, 1, y)⁻¹ := by ext <;> simp [mul_assoc]
  change ((1 : G₁), (1 : G₂), x * y * x⁻¹ * y⁻¹) ∈ H
  rw [hEq]; exact hC

private lemma mem_sup_lift23_lift13_iff {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) (u : G₃) :
    u ∈ arm3Lift23 H ⊔ arm3Lift13 H ↔ ∃ a ∈ arm3Lift23 H, ∃ b ∈ arm3Lift13 H, u = a * b := by
  constructor
  · intro hu
    let S : Subgroup G₃ :=
      { carrier := { w | ∃ a ∈ arm3Lift23 H, ∃ b ∈ arm3Lift13 H, w = a * b }
        one_mem' := ⟨1, (arm3Lift23 H).one_mem, 1, (arm3Lift13 H).one_mem, by simp⟩
        mul_mem' := fun ⟨a₁, ha₁, b₁, hb₁, hw₁⟩ ⟨a₂, ha₂, b₂, hb₂, hw₂⟩ =>
          ⟨a₁ * (b₁ * a₂ * b₁⁻¹),
            (arm3Lift23 H).mul_mem ha₁ (arm3Lift23_conj_mem H (arm3Lift13_le_proj H hb₁) ha₂),
            b₁ * b₂, (arm3Lift13 H).mul_mem hb₁ hb₂, by rw [hw₁, hw₂]; group⟩
        inv_mem' := fun ⟨a, ha, b, hb, hw⟩ =>
          ⟨b⁻¹ * a⁻¹ * (b⁻¹)⁻¹,
            arm3Lift23_conj_mem H (arm3Lift13_le_proj H ((arm3Lift13 H).inv_mem hb))
              ((arm3Lift23 H).inv_mem ha),
            b⁻¹, (arm3Lift13 H).inv_mem hb, by rw [hw]; group⟩ }
    exact (sup_le (fun a ha => ⟨a, ha, 1, (arm3Lift13 H).one_mem, by simp⟩)
      (fun b hb => ⟨1, (arm3Lift23 H).one_mem, b, hb, by simp⟩) : _ ≤ S) hu
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

/-- Left-coset representative helper: `(Quotient.out (QuotientGroup.mk z))⁻¹ * z ∈ K`. -/
private lemma coset_rep_mem {G : Type*} [Group G] (K : Subgroup G) (z : G) :
    (Quotient.out (QuotientGroup.mk z : G ⧸ K))⁻¹ * z ∈ K := by
  have h : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk z : G ⧸ K)) : G ⧸ K) =
      QuotientGroup.mk z := Quotient.out_eq _
  exact QuotientGroup.eq.mp h

/-- Shared commutator-vanishing helper: if `χ` agrees with `Φ(1, 1, ·)` on `N₃`, then `χ` kills
`[M₁₃, M₂₃]`. -/
private lemma arm3_chi_comm_one {G₁ G₂ G₃ K : Type*}
    [Group G₁] [Group G₂] [Group G₃] [Field K]
    (H : Subgroup (G₁ × G₂ × G₃)) (Φ : H →* Kˣ)
    (χ : (arm3Lift13 H ⊓ arm3Lift23 H : Subgroup G₃) →* Kˣ)
    (hχN₃ : ∀ (z : G₃) (hz : z ∈ arm3Ker H),
      χ ⟨z, arm3Ker_le_inter H hz⟩ = Φ ⟨(1, 1, z), hz⟩)
    {x y : G₃} (hx : x ∈ arm3Lift13 H) (hy : y ∈ arm3Lift23 H) :
    χ ⟨x * y * x⁻¹ * y⁻¹, arm3Ker_le_inter H (arm3_commutator_mem_ker H hx hy)⟩ = 1 := by
  rcases hx with ⟨b, hb⟩; rcases hy with ⟨a, ha⟩
  rw [hχN₃ _ (arm3_commutator_mem_ker H ⟨b, hb⟩ ⟨a, ha⟩)]
  have hEq : (⟨(1, 1, x * y * x⁻¹ * y⁻¹), arm3_commutator_mem_ker H ⟨b, hb⟩ ⟨a, ha⟩⟩ : H) =
      ⟨(1, b, x), hb⟩ * ⟨(a, 1, y), ha⟩ * (⟨(1, b, x), hb⟩)⁻¹ * (⟨(a, 1, y), ha⟩)⁻¹ :=
    Subtype.ext (by ext <;> simp [mul_assoc])
  rw [hEq, map_mul, map_mul, map_mul, map_inv, map_inv]
  calc Φ ⟨(1, b, x), hb⟩ * Φ ⟨(a, 1, y), ha⟩ * (Φ ⟨(1, b, x), hb⟩)⁻¹ * (Φ ⟨(a, 1, y), ha⟩)⁻¹
      = (Φ ⟨(1, b, x), hb⟩ * (Φ ⟨(1, b, x), hb⟩)⁻¹) *
          (Φ ⟨(a, 1, y), ha⟩ * (Φ ⟨(a, 1, y), ha⟩)⁻¹) := by ac_rfl
    _ = 1 := by simp

/-- First stage of `threeArm_build_f3`: constructs `f₃0 : P₃ → Kˣ` on `P₃ = M₂₃ ⊔ M₁₃`. -/
private lemma threeArm_build_f30 {G₁ G₂ G₃ K : Type*}
    [Group G₁] [Group G₂] [Group G₃] [Field K]
    (H : Subgroup (G₁ × G₂ × G₃)) (Φ : H →* Kˣ)
    (χ : (arm3Lift13 H ⊓ arm3Lift23 H : Subgroup G₃) →* Kˣ)
    (hχN₃ : ∀ (z : G₃) (hz : z ∈ arm3Ker H),
      χ ⟨z, arm3Ker_le_inter H hz⟩ = Φ ⟨(1, 1, z), hz⟩) :
    ∃ (χ1 : arm3Lift23 H → Kˣ) (χ2 : arm3Lift13 H → Kˣ)
      (f₃0 : (arm3Lift23 H ⊔ arm3Lift13 H : Subgroup G₃) → Kˣ),
      (∀ (z : arm3Lift13 H) (m : (arm3Lift13 H ⊓ arm3Lift23 H : Subgroup G₃)),
        χ2 (z * ⟨m.1, m.2.1⟩) = χ2 z * χ m) ∧
      (∀ (a : arm3Lift23 H) (b : arm3Lift13 H) (hab : a.1 * b.1 ∈ arm3Lift23 H ⊔ arm3Lift13 H),
        f₃0 ⟨a.1 * b.1, hab⟩ = χ1 a * χ2 b) := by
  classical
  let M : Subgroup G₃ := arm3Lift13 H ⊓ arm3Lift23 H
  have hχCommRev : ∀ {x y : G₃} (hx : x ∈ arm3Lift23 H) (hy : y ∈ arm3Lift13 H)
      (hMem : x * y * x⁻¹ * y⁻¹ ∈ M), χ ⟨x * y * x⁻¹ * y⁻¹, hMem⟩ = 1 := by
    intro x y hx hy hMem
    have hEq : (⟨x * y * x⁻¹ * y⁻¹, hMem⟩ : M) =
        (⟨y * x * y⁻¹ * x⁻¹, arm3Ker_le_inter H (arm3_commutator_mem_ker H hy hx)⟩ : M)⁻¹ :=
      Subtype.ext (by change x * y * x⁻¹ * y⁻¹ = (y * x * y⁻¹ * x⁻¹)⁻¹; group)
    rw [hEq, map_inv, arm3_chi_comm_one H Φ χ hχN₃ hy hx, inv_one]
  let M_in_23 : Subgroup (arm3Lift23 H) := M.subgroupOf (arm3Lift23 H)
  let M_in_13 : Subgroup (arm3Lift13 H) := M.subgroupOf (arm3Lift13 H)
  let rep23 (z : arm3Lift23 H) : arm3Lift23 H :=
    Quotient.out (QuotientGroup.mk z : arm3Lift23 H ⧸ M_in_23)
  let rep13 (z : arm3Lift13 H) : arm3Lift13 H :=
    Quotient.out (QuotientGroup.mk z : arm3Lift13 H ⧸ M_in_13)
  let χ1 (z : arm3Lift23 H) : Kˣ := χ ⟨((rep23 z)⁻¹ * z).1, coset_rep_mem M_in_23 z⟩
  let χ2 (z : arm3Lift13 H) : Kˣ := χ ⟨((rep13 z)⁻¹ * z).1, coset_rep_mem M_in_13 z⟩
  have hχ1MulM : ∀ (z : arm3Lift23 H) (m : M), χ1 (z * ⟨m.1, m.2.2⟩) = χ1 z * χ m := fun z m => by
    have hRepEq : rep23 (z * ⟨m.1, m.2.2⟩) = rep23 z := congrArg Quotient.out <|
      QuotientGroup.eq.mpr (by
        change ((z * ⟨m.1, m.2.2⟩)⁻¹ * z).1 ∈ M
        rw [show ((z * ⟨m.1, m.2.2⟩)⁻¹ * z).1 = m.1⁻¹ by simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group]
        exact M.inv_mem m.2)
    dsimp only [χ1]
    have hSub : (⟨((rep23 (z * ⟨m.1, m.2.2⟩))⁻¹ * (z * ⟨m.1, m.2.2⟩)).1,
        coset_rep_mem M_in_23 (z * ⟨m.1, m.2.2⟩)⟩ : M) =
        ⟨((rep23 z)⁻¹ * z).1, coset_rep_mem M_in_23 z⟩ * m := Subtype.ext <| by
      change ((rep23 (z * ⟨m.1, m.2.2⟩))⁻¹ * (z * ⟨m.1, m.2.2⟩)).1 = ((rep23 z)⁻¹ * z).1 * m.1
      rw [hRepEq]; simp [mul_assoc]
    rw [hSub, map_mul]
  have hχ2MulM : ∀ (z : arm3Lift13 H) (m : M), χ2 (z * ⟨m.1, m.2.1⟩) = χ2 z * χ m := fun z m => by
    have hRepEq : rep13 (z * ⟨m.1, m.2.1⟩) = rep13 z := congrArg Quotient.out <|
      QuotientGroup.eq.mpr (by
        change ((z * ⟨m.1, m.2.1⟩)⁻¹ * z).1 ∈ M
        rw [show ((z * ⟨m.1, m.2.1⟩)⁻¹ * z).1 = m.1⁻¹ by simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group]
        exact M.inv_mem m.2)
    dsimp only [χ2]
    have hSub : (⟨((rep13 (z * ⟨m.1, m.2.1⟩))⁻¹ * (z * ⟨m.1, m.2.1⟩)).1,
        coset_rep_mem M_in_13 (z * ⟨m.1, m.2.1⟩)⟩ : M) =
        ⟨((rep13 z)⁻¹ * z).1, coset_rep_mem M_in_13 z⟩ * m := Subtype.ext <| by
      change ((rep13 (z * ⟨m.1, m.2.1⟩))⁻¹ * (z * ⟨m.1, m.2.1⟩)).1 = ((rep13 z)⁻¹ * z).1 * m.1
      rw [hRepEq]; simp [mul_assoc]
    rw [hSub, map_mul]
  have hProdWD : ∀ {a₁ a₂ : arm3Lift23 H} {b₁ b₂ : arm3Lift13 H},
      a₁.1 * b₁.1 = a₂.1 * b₂.1 → χ1 a₁ * χ2 b₁ = χ1 a₂ * χ2 b₂ := fun {a₁ a₂ b₁ b₂} hEq => by
    have hcEq : a₁.1⁻¹ * a₂.1 = b₁.1 * b₂.1⁻¹ := by
      calc a₁.1⁻¹ * a₂.1 = a₁.1⁻¹ * (a₂.1 * b₂.1) * b₂.1⁻¹ := by group
        _ = a₁.1⁻¹ * (a₁.1 * b₁.1) * b₂.1⁻¹ := by rw [← hEq]
        _ = b₁.1 * b₂.1⁻¹ := by group
    let c : M := ⟨a₁.1⁻¹ * a₂.1,
      ⟨hcEq ▸ (arm3Lift13 H).mul_mem b₁.2 ((arm3Lift13 H).inv_mem b₂.2),
       (arm3Lift23 H).mul_mem ((arm3Lift23 H).inv_mem a₁.2) a₂.2⟩⟩
    have ha₂ : a₂ = a₁ * ⟨c.1, c.2.2⟩ := Subtype.ext (by change a₂.1 = a₁.1 * (a₁.1⁻¹ * a₂.1); group)
    let k : G₃ := c.1 * b₁.1⁻¹ * c.1⁻¹ * (b₁.1⁻¹)⁻¹
    have hkKer : k ∈ arm3Ker H := by
      have h' := (arm3Ker H).inv_mem (arm3_commutator_mem_ker H ((arm3Lift13 H).inv_mem b₁.2) c.2.2)
      rwa [show (b₁.1⁻¹ * c.1 * (b₁.1⁻¹)⁻¹ * c.1⁻¹)⁻¹ = k by dsimp only [k]; group] at h'
    have hkM : k ∈ M := arm3Ker_le_inter H hkKer
    have hχk : χ ⟨k, hkM⟩ = 1 := hχCommRev c.2.2 ((arm3Lift13 H).inv_mem b₁.2) hkM
    have hb₂ : b₂ = b₁ * ⟨(c⁻¹ * ⟨k, hkM⟩).1, (M.mul_mem (M.inv_mem c.2) hkM).1⟩ := Subtype.ext <| by
      change b₂.1 = b₁.1 * (c.1⁻¹ * (c.1 * b₁.1⁻¹ * c.1⁻¹ * (b₁.1⁻¹)⁻¹))
      have hcb : c.1⁻¹ * b₁.1 = b₂.1 := by
        change (a₁.1⁻¹ * a₂.1)⁻¹ * b₁.1 = b₂.1; rw [hcEq]; group
      calc b₂.1 = c.1⁻¹ * b₁.1 := hcb.symm
        _ = b₁.1 * (c.1⁻¹ * (c.1 * b₁.1⁻¹ * c.1⁻¹ * (b₁.1⁻¹)⁻¹)) := by group
    rw [ha₂, hb₂, hχ1MulM a₁ c, hχ2MulM b₁ (c⁻¹ * ⟨k, hkM⟩), map_mul, map_inv, hχk, mul_one]
    calc χ1 a₁ * χ2 b₁ = (χ1 a₁ * χ2 b₁) * (χ c * (χ c)⁻¹) := by simp
      _ = (χ1 a₁ * χ c) * (χ2 b₁ * (χ c)⁻¹) := by ac_rfl
  let P₃ : Subgroup G₃ := arm3Lift23 H ⊔ arm3Lift13 H
  have hP₃Fac : ∀ u : P₃, ∃ p : arm3Lift23 H × arm3Lift13 H, u.1 = p.1.1 * p.2.1 := fun u => by
    rcases (mem_sup_lift23_lift13_iff H u.1).mp u.2 with ⟨a, ha, b, hb, hab⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  let f₃0 (u : P₃) : Kˣ := χ1 (hP₃Fac u).choose.1 * χ2 (hP₃Fac u).choose.2
  exact ⟨χ1, χ2, f₃0, hχ2MulM, fun a b hab => hProdWD (hP₃Fac ⟨a.1 * b.1, hab⟩).choose_spec.symm⟩

/-- Helper for `threeArm_char_split_of_M_char`: extends `f₃0` from `P₃ = M₂₃ ⊔ M₁₃` to `G₃`. -/
private lemma threeArm_build_f3 {G₁ G₂ G₃ K : Type*}
    [Group G₁] [Group G₂] [Group G₃] [Field K]
    (H : Subgroup (G₁ × G₂ × G₃)) (Φ : H →* Kˣ)
    (χ : (arm3Lift13 H ⊓ arm3Lift23 H : Subgroup G₃) →* Kˣ)
    (hχN₃ : ∀ (z : G₃) (hz : z ∈ arm3Ker H),
      χ ⟨z, arm3Ker_le_inter H hz⟩ = Φ ⟨(1, 1, z), hz⟩) :
    ∃ f₃ : G₃ → Kˣ,
      (∀ (z : arm3Proj H) (m : (arm3Lift13 H ⊓ arm3Lift23 H : Subgroup G₃)),
        f₃ (z.1 * m.1) = f₃ z.1 * χ m) ∧
      (∀ (z : arm3Proj H) (z₁ : arm3Lift23 H) (z₂ : arm3Lift13 H),
        f₃ (z.1 * z₁.1) * f₃ (z.1 * z₂.1) = f₃ z.1 * f₃ (z.1 * z₁.1 * z₂.1)) := by
  classical
  rcases threeArm_build_f30 H Φ χ hχN₃ with ⟨χ1, χ2, f₃0, hχ2MulM, hf₃0_eq⟩
  let H₃ : Subgroup G₃ := arm3Proj H
  let P₃ : Subgroup G₃ := arm3Lift23 H ⊔ arm3Lift13 H
  let P₃_in_H₃ : Subgroup H₃ := P₃.subgroupOf H₃
  have hχConjOne : ∀ {h z : G₃} (hh : h ∈ H₃) (hz : z ∈ arm3Ker H),
      χ ⟨z, arm3Ker_le_inter H hz⟩ = 1 →
      χ ⟨h * z * h⁻¹, arm3Ker_le_inter H (arm3Ker_conj_mem H hh hz)⟩ = 1 := by
    intro h z ⟨a, b, hab⟩ hz hz1
    rw [hχN₃ _ (arm3Ker_conj_mem H ⟨a, b, hab⟩ hz)]
    rw [hχN₃ _ hz] at hz1
    have hEq : (⟨(1, 1, h * z * h⁻¹), arm3Ker_conj_mem H ⟨a, b, hab⟩ hz⟩ : H) =
        ⟨(a, b, h), hab⟩ * ⟨(1, 1, z), hz⟩ * (⟨(a, b, h), hab⟩)⁻¹ :=
      Subtype.ext (by ext <;> simp [mul_assoc])
    rw [hEq, map_mul, map_mul, map_inv, hz1, mul_one, mul_inv_cancel]
  let rep₃ (z : H₃) : H₃ := Quotient.out (QuotientGroup.mk z : H₃ ⧸ P₃_in_H₃)
  have hRep₃Mem : ∀ z : H₃, ((rep₃ z)⁻¹ * z).1 ∈ P₃ := fun z => coset_rep_mem P₃_in_H₃ z
  let f₃ (z : G₃) : Kˣ :=
    if hz : z ∈ H₃ then f₃0 ⟨((rep₃ ⟨z, hz⟩)⁻¹ * ⟨z, hz⟩).1, hRep₃Mem ⟨z, hz⟩⟩ else 1
  have hf₃Shift : ∀ (z : H₃) (u : P₃) (a : arm3Lift23 H) (b : arm3Lift13 H),
      ((rep₃ z)⁻¹ * z).1 * u.1 = a.1 * b.1 → f₃ (z.1 * u.1) = χ1 a * χ2 b := by
    intro z u a b hEq
    have huH₃ : u.1 ∈ H₃ := by
      rcases (mem_sup_lift23_lift13_iff H u.1).mp u.2 with ⟨x, hx, y, hy, hxy⟩
      rw [hxy]; exact H₃.mul_mem (arm3Lift23_le_proj H hx) (arm3Lift13_le_proj H hy)
    have hzuH₃ : z.1 * u.1 ∈ H₃ := H₃.mul_mem z.2 huH₃
    have hRepEq : rep₃ ⟨z.1 * u.1, hzuH₃⟩ = rep₃ z := congrArg Quotient.out <|
      QuotientGroup.eq.mpr (by
        change ((⟨z.1 * u.1, hzuH₃⟩ : H₃)⁻¹ * z).1 ∈ P₃
        rw [show ((⟨z.1 * u.1, hzuH₃⟩ : H₃)⁻¹ * z).1 = u.1⁻¹ by simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group]
        exact P₃.inv_mem u.2)
    have hProd : ((rep₃ ⟨z.1 * u.1, hzuH₃⟩)⁻¹ * ⟨z.1 * u.1, hzuH₃⟩).1 = a.1 * b.1 := by
      rw [hRepEq]; simpa [mul_assoc] using hEq
    simp only [f₃, hzuH₃, ↓reduceDIte]
    have hSub : (⟨((rep₃ ⟨z.1 * u.1, hzuH₃⟩)⁻¹ * ⟨z.1 * u.1, hzuH₃⟩).1,
        hRep₃Mem ⟨z.1 * u.1, hzuH₃⟩⟩ : P₃) =
        ⟨a.1 * b.1, hProd ▸ hRep₃Mem ⟨z.1 * u.1, hzuH₃⟩⟩ := Subtype.ext hProd
    rw [hSub]; exact hf₃0_eq a b _
  have hf₃MulM : ∀ (z : arm3Proj H) (m : (arm3Lift13 H ⊓ arm3Lift23 H : Subgroup G₃)),
      f₃ (z.1 * m.1) = f₃ z.1 * χ m := fun z m => by
    rcases (mem_sup_lift23_lift13_iff H _).mp (hRep₃Mem z) with ⟨a₀, ha₀, b₀, hb₀, hu₀⟩
    have h1 : f₃ z.1 = χ1 ⟨a₀, ha₀⟩ * χ2 ⟨b₀, hb₀⟩ := by
      simpa using hf₃Shift z 1 ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ (by simpa using hu₀)
    have h2 : f₃ (z.1 * m.1) = χ1 ⟨a₀, ha₀⟩ * χ2 (⟨b₀, hb₀⟩ * ⟨m.1, m.2.1⟩) :=
      hf₃Shift z ⟨m.1, Subgroup.mem_sup_right m.2.1⟩ ⟨a₀, ha₀⟩ (⟨b₀, hb₀⟩ * ⟨m.1, m.2.1⟩)
        (by rw [hu₀, mul_assoc]; rfl)
    rw [h1, h2, hχ2MulM ⟨b₀, hb₀⟩ m, mul_assoc]
  have hf₃FourCycle : ∀ (z : arm3Proj H) (z₁ : arm3Lift23 H) (z₂ : arm3Lift13 H),
      f₃ (z.1 * z₁.1) * f₃ (z.1 * z₂.1) = f₃ z.1 * f₃ (z.1 * z₁.1 * z₂.1) := fun z z₁ z₂ => by
    rcases (mem_sup_lift23_lift13_iff H _).mp (hRep₃Mem z) with ⟨a₀, ha₀, b₀, hb₀, hu₀⟩
    let k₁ : G₃ := b₀⁻¹ * z₁.1⁻¹ * (b₀⁻¹)⁻¹ * (z₁.1⁻¹)⁻¹
    have hk₁Ker : k₁ ∈ arm3Ker H :=
      arm3_commutator_mem_ker H ((arm3Lift13 H).inv_mem hb₀) ((arm3Lift23 H).inv_mem z₁.2)
    have hχk₁ : χ ⟨k₁, arm3Ker_le_inter H hk₁Ker⟩ = 1 :=
      arm3_chi_comm_one H Φ χ hχN₃ ((arm3Lift13 H).inv_mem hb₀) ((arm3Lift23 H).inv_mem z₁.2)
    let k₂ : G₃ := z₂.1⁻¹ * k₁ * z₂.1
    have hk₂Ker : k₂ ∈ arm3Ker H := by
      simpa [k₂] using arm3Ker_conj_mem H (H₃.inv_mem (arm3Lift13_le_proj H z₂.2)) hk₁Ker
    have hχk₂ : χ ⟨k₂, arm3Ker_le_inter H hk₂Ker⟩ = 1 := by
      simpa [k₂] using hχConjOne (H₃.inv_mem (arm3Lift13_le_proj H z₂.2)) hk₁Ker hχk₁
    have hfz : f₃ z.1 = χ1 ⟨a₀, ha₀⟩ * χ2 ⟨b₀, hb₀⟩ := by
      simpa using hf₃Shift z 1 ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ (by simpa using hu₀)
    have hfz1 : f₃ (z.1 * z₁.1) = χ1 (⟨a₀, ha₀⟩ * z₁) * χ2 ⟨b₀, hb₀⟩ := by
      have hS := hf₃Shift z ⟨z₁.1, Subgroup.mem_sup_left z₁.2⟩ (⟨a₀, ha₀⟩ * z₁)
        (⟨b₀, hb₀⟩ * ⟨k₁, (arm3Ker_le_inter H hk₁Ker).1⟩)
        (by rw [hu₀]; change a₀ * b₀ * z₁.1 = (a₀ * z₁.1) * (b₀ * k₁); dsimp only [k₁]; group)
      rwa [hχ2MulM ⟨b₀, hb₀⟩ ⟨k₁, arm3Ker_le_inter H hk₁Ker⟩, hχk₁, mul_one] at hS
    have hfz2 : f₃ (z.1 * z₂.1) = χ1 ⟨a₀, ha₀⟩ * χ2 (⟨b₀, hb₀⟩ * z₂) :=
      hf₃Shift z ⟨z₂.1, Subgroup.mem_sup_right z₂.2⟩ ⟨a₀, ha₀⟩ (⟨b₀, hb₀⟩ * z₂)
        (by rw [hu₀, mul_assoc]; rfl)
    have hfz12 : f₃ (z.1 * z₁.1 * z₂.1) = χ1 (⟨a₀, ha₀⟩ * z₁) * χ2 (⟨b₀, hb₀⟩ * z₂) := by
      have hS := hf₃Shift z ⟨z₁.1 * z₂.1, P₃.mul_mem (Subgroup.mem_sup_left z₁.2)
          (Subgroup.mem_sup_right z₂.2)⟩
        (⟨a₀, ha₀⟩ * z₁) ((⟨b₀, hb₀⟩ * z₂) * ⟨k₂, (arm3Ker_le_inter H hk₂Ker).1⟩)
        (by rw [hu₀]; change a₀ * b₀ * (z₁.1 * z₂.1) = (a₀ * z₁.1) * (b₀ * z₂.1 * k₂)
            dsimp only [k₂, k₁]; group)
      rw [hχ2MulM (⟨b₀, hb₀⟩ * z₂) ⟨k₂, arm3Ker_le_inter H hk₂Ker⟩, hχk₂, mul_one] at hS
      simpa [mul_assoc] using hS
    rw [hfz, hfz1, hfz2, hfz12]; ac_rfl
  exact ⟨f₃, hf₃MulM, hf₃FourCycle⟩

/-- **Unified Core Theorem (`threeArm_char_split_of_M_char`):**
Given `H ≤ G₁ × G₂ × G₃`, a 1D character `Φ : H →* Kˣ`, and ANY homomorphism `χ : M →* Kˣ`
(`M = M₁₃ ⊓ M₂₃`) agreeing with `Φ(1, 1, ·)` on `N₃`, there exist `f₁, f₂, f₃` such that:
1. `f₁ a * f₂ b * f₃ c = Φ ⟨(a, b, c), h⟩` for all `(a, b, c) ∈ H`, AND
2. `f₃ m = f₃ 1 * χ m` for all `m ∈ M`. -/
theorem threeArm_char_split_of_M_char {G₁ G₂ G₃ K : Type*}
    [Group G₁] [Group G₂] [Group G₃] [Field K]
    (H : Subgroup (G₁ × G₂ × G₃)) (Φ : H →* Kˣ)
    (χ : (arm3Lift13 H ⊓ arm3Lift23 H : Subgroup G₃) →* Kˣ)
    (hχN₃ : ∀ (z : G₃) (hz : z ∈ arm3Ker H),
      χ ⟨z, arm3Ker_le_inter H hz⟩ = Φ ⟨(1, 1, z), hz⟩) :
    ∃ (f₁ : G₁ → Kˣ) (f₂ : G₂ → Kˣ) (f₃ : G₃ → Kˣ),
      (∀ h : H, f₁ h.1.1 * f₂ h.1.2.1 * f₃ h.1.2.2 = Φ h) ∧
      (∀ m : (arm3Lift13 H ⊓ arm3Lift23 H : Subgroup G₃), f₃ m.1 = f₃ 1 * χ m) := by
  classical
  rcases threeArm_build_f3 H Φ χ hχN₃ with ⟨f₃, hf₃MulM, hf₃FourCycle⟩
  -- Define `Ψ : π₁₂(H) → Kˣ` and split it across Goursat coset boxes!
  let pi12 : Subgroup (G₁ × G₂) :=
    { carrier := { p | ∃ c : G₃, (p.1, p.2, c) ∈ H }
      one_mem' := ⟨1, H.one_mem⟩
      mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ * c₂, by simpa using H.mul_mem h₁ h₂⟩
      inv_mem' := fun ⟨c, hc⟩ => ⟨c⁻¹, by simpa using H.inv_mem hc⟩ }
  have hΨWD : ∀ {a : G₁} {b : G₂} {c₁ c₂ : G₃} (h₁ : (a, b, c₁) ∈ H) (h₂ : (a, b, c₂) ∈ H),
      Φ ⟨(a, b, c₁), h₁⟩ * (f₃ c₁)⁻¹ = Φ ⟨(a, b, c₂), h₂⟩ * (f₃ c₂)⁻¹ := by
    intro a b c₁ c₂ h₁ h₂
    have hn : c₁⁻¹ * c₂ ∈ arm3Ker H := by simpa [arm3Ker] using H.mul_mem (H.inv_mem h₁) h₂
    have hΦ2 : Φ ⟨(a, b, c₂), h₂⟩ = Φ ⟨(a, b, c₁), h₁⟩ * Φ ⟨(1, 1, c₁⁻¹ * c₂), hn⟩ := by
      have hEq : (⟨(a, b, c₂), h₂⟩ : H) = ⟨(a, b, c₁), h₁⟩ * ⟨(1, 1, c₁⁻¹ * c₂), hn⟩ := by
        apply Subtype.ext; ext <;> simp
      rw [hEq, map_mul]
    have hf2 : f₃ c₂ = f₃ c₁ * Φ ⟨(1, 1, c₁⁻¹ * c₂), hn⟩ := by
      have hc2 : c₂ = c₁ * (c₁⁻¹ * c₂) := by group
      conv_lhs => rw [hc2]
      rw [hf₃MulM ⟨c₁, ⟨a, b, h₁⟩⟩ ⟨c₁⁻¹ * c₂, arm3Ker_le_inter H hn⟩, hχN₃ _ hn]
    rw [hΦ2, hf2, mul_inv]
    calc Φ ⟨(a, b, c₁), h₁⟩ * (f₃ c₁)⁻¹
        = (Φ ⟨(a, b, c₁), h₁⟩ * (f₃ c₁)⁻¹) *
            (Φ ⟨(1, 1, c₁⁻¹ * c₂), hn⟩ * (Φ ⟨(1, 1, c₁⁻¹ * c₂), hn⟩)⁻¹) := by simp
      _ = Φ ⟨(a, b, c₁), h₁⟩ * Φ ⟨(1, 1, c₁⁻¹ * c₂), hn⟩ *
            ((f₃ c₁)⁻¹ * (Φ ⟨(1, 1, c₁⁻¹ * c₂), hn⟩)⁻¹) := by ac_rfl
  let Ψ (p : pi12) : Kˣ := Φ ⟨(p.1.1, p.1.2, p.2.choose), p.2.choose_spec⟩ * (f₃ p.2.choose)⁻¹
  have hΨ_eq : ∀ {a : G₁} {b : G₂} {c : G₃} (h : (a, b, c) ∈ H),
      Ψ ⟨(a, b), ⟨c, h⟩⟩ = Φ ⟨(a, b, c), h⟩ * (f₃ c)⁻¹ := fun h =>
    hΨWD (⟨_, h⟩ : (_, _) ∈ pi12).choose_spec h
  have hΨBox : ∀ {a : G₁} {b : G₂} {k₁ : G₁} {k₂ : G₂}
      (hab : (a, b) ∈ pi12) (hk₁ : (k₁, (1 : G₂)) ∈ pi12) (hk₂ : ((1 : G₁), k₂) ∈ pi12),
      Ψ ⟨(a * k₁, b * k₂), by simpa using pi12.mul_mem (pi12.mul_mem hab hk₁) hk₂⟩ * Ψ ⟨(a, b), hab⟩ =
      Ψ ⟨(a * k₁, b), by simpa using pi12.mul_mem hab hk₁⟩ *
        Ψ ⟨(a, b * k₂), by simpa using pi12.mul_mem hab hk₂⟩ := by
    intro a b k₁ k₂ ⟨c, hc⟩ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    have hc1 : (a * k₁, b, c * z₁) ∈ H := by simpa using H.mul_mem hc hz₁
    have hc2 : (a, b * k₂, c * z₂) ∈ H := by simpa using H.mul_mem hc hz₂
    have hc12 : (a * k₁, b * k₂, c * z₁ * z₂) ∈ H := by simpa [mul_assoc] using H.mul_mem hc1 hz₂
    rw [hΨ_eq hc12, hΨ_eq hc, hΨ_eq hc1, hΨ_eq hc2]
    have hΦ1 : Φ ⟨(a * k₁, b, c * z₁), hc1⟩ = Φ ⟨(a, b, c), hc⟩ * Φ ⟨(k₁, 1, z₁), hz₁⟩ := by
      rw [show (⟨(a * k₁, b, c * z₁), hc1⟩ : H) = ⟨(a, b, c), hc⟩ * ⟨(k₁, 1, z₁), hz₁⟩ from Subtype.ext (by ext <;> simp), map_mul]
    have hΦ2 : Φ ⟨(a, b * k₂, c * z₂), hc2⟩ = Φ ⟨(a, b, c), hc⟩ * Φ ⟨(1, k₂, z₂), hz₂⟩ := by
      rw [show (⟨(a, b * k₂, c * z₂), hc2⟩ : H) = ⟨(a, b, c), hc⟩ * ⟨(1, k₂, z₂), hz₂⟩ from Subtype.ext (by ext <;> simp), map_mul]
    have hΦ12 : Φ ⟨(a * k₁, b * k₂, c * z₁ * z₂), hc12⟩ =
        Φ ⟨(a, b, c), hc⟩ * Φ ⟨(k₁, 1, z₁), hz₁⟩ * Φ ⟨(1, k₂, z₂), hz₂⟩ := by
      rw [show (⟨(a * k₁, b * k₂, c * z₁ * z₂), hc12⟩ : H) = ⟨(a, b, c), hc⟩ * ⟨(k₁, 1, z₁), hz₁⟩ * ⟨(1, k₂, z₂), hz₂⟩ from Subtype.ext (by ext <;> simp [mul_assoc]), map_mul, map_mul]
    have hF4Inv : (f₃ (c * z₁ * z₂))⁻¹ * (f₃ c)⁻¹ = (f₃ (c * z₁))⁻¹ * (f₃ (c * z₂))⁻¹ := by
      rw [← mul_inv, ← mul_inv, mul_comm (f₃ (c * z₁ * z₂)),
        hf₃FourCycle ⟨c, ⟨a, b, hc⟩⟩ ⟨z₁, ⟨k₁, hz₁⟩⟩ ⟨z₂, ⟨k₂, hz₂⟩⟩]
    rw [hΦ12, hΦ1, hΦ2]
    calc Φ ⟨(a, b, c), hc⟩ * Φ ⟨(k₁, 1, z₁), hz₁⟩ * Φ ⟨(1, k₂, z₂), hz₂⟩ * (f₃ (c * z₁ * z₂))⁻¹ * (Φ ⟨(a, b, c), hc⟩ * (f₃ c)⁻¹)
        = (Φ ⟨(a, b, c), hc⟩ * Φ ⟨(a, b, c), hc⟩ * Φ ⟨(k₁, 1, z₁), hz₁⟩ * Φ ⟨(1, k₂, z₂), hz₂⟩) * ((f₃ (c * z₁ * z₂))⁻¹ * (f₃ c)⁻¹) := by ac_rfl
      _ = (Φ ⟨(a, b, c), hc⟩ * Φ ⟨(a, b, c), hc⟩ * Φ ⟨(k₁, 1, z₁), hz₁⟩ * Φ ⟨(1, k₂, z₂), hz₂⟩) * ((f₃ (c * z₁))⁻¹ * (f₃ (c * z₂))⁻¹) := by rw [hF4Inv]
      _ = Φ ⟨(a, b, c), hc⟩ * Φ ⟨(k₁, 1, z₁), hz₁⟩ * (f₃ (c * z₁))⁻¹ * (Φ ⟨(a, b, c), hc⟩ * Φ ⟨(1, k₂, z₂), hz₂⟩ * (f₃ (c * z₂))⁻¹) := by ac_rfl
  let H₁ : Subgroup G₁ :=
    { carrier := { a | ∃ b : G₂, (a, b) ∈ pi12 }, one_mem' := ⟨1, pi12.one_mem⟩
      mul_mem' := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ => ⟨b₁ * b₂, by simpa using pi12.mul_mem h₁ h₂⟩
      inv_mem' := fun ⟨b, hb⟩ => ⟨b⁻¹, by simpa using pi12.inv_mem hb⟩ }
  let H₂ : Subgroup G₂ :=
    { carrier := { b | ∃ a : G₁, (a, b) ∈ pi12 }, one_mem' := ⟨1, pi12.one_mem⟩
      mul_mem' := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ => ⟨a₁ * a₂, by simpa using pi12.mul_mem h₁ h₂⟩
      inv_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, by simpa using pi12.inv_mem ha⟩ }
  let K₁ : Subgroup H₁ :=
    { carrier := { k : H₁ | (k.1, (1 : G₂)) ∈ pi12 }, one_mem' := pi12.one_mem
      mul_mem' := fun hx hy => by simpa using pi12.mul_mem hx hy
      inv_mem' := fun hx => by simpa using pi12.inv_mem hx }
  let rep1 (a : H₁) : H₁ := Quotient.out (QuotientGroup.mk a : H₁ ⧸ K₁)
  have hRep1K₁ : ∀ a : H₁, (((rep1 a)⁻¹ * a).1, (1 : G₂)) ∈ pi12 := fun a =>
    coset_rep_mem K₁ a
  let pairB (a₀ : H₁) : G₂ := a₀.2.choose
  have hPairB : ∀ a₀ : H₁, (a₀.1, pairB a₀) ∈ pi12 := fun a₀ => a₀.2.choose_spec
  have hAPairB : ∀ a : H₁, (a.1, pairB (rep1 a)) ∈ pi12 := fun a => by
    have hM := pi12.mul_mem (hPairB (rep1 a)) (hRep1K₁ a)
    have hEq : (rep1 a).1 * ((rep1 a)⁻¹ * a).1 = a.1 := by
      simp [Subgroup.coe_mul, InvMemClass.coe_inv]
    simpa [hEq] using hM
  have hRep1Unique : ∀ {a₁ a₂ : H₁} {b : G₂},
      (a₁.1, b) ∈ pi12 → (a₂.1, b) ∈ pi12 → rep1 a₁ = rep1 a₂ := fun {a₁ a₂ b} h1 h2 =>
    congrArg Quotient.out <| QuotientGroup.eq.mpr (by
      change ((a₁⁻¹ * a₂).1, (1 : G₂)) ∈ pi12
      simpa using pi12.mul_mem (pi12.inv_mem h1) h2)
  have hRepBMem : ∀ {a : H₁} {b : G₂}, (a.1, b) ∈ pi12 → ((rep1 a).1, b) ∈ pi12 := fun {a b} hab => by
    have hM := pi12.mul_mem hab (pi12.inv_mem (hRep1K₁ a))
    have hEq : a.1 * (((rep1 a)⁻¹ * a).1)⁻¹ = (rep1 a).1 := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
    simpa [hEq] using hM
  let f₁ (a : G₁) : Kˣ :=
    if ha : a ∈ H₁ then
      Ψ ⟨(a, pairB (rep1 ⟨a, ha⟩)), hAPairB ⟨a, ha⟩⟩ *
        (Ψ ⟨((rep1 ⟨a, ha⟩).1, pairB (rep1 ⟨a, ha⟩)), hPairB (rep1 ⟨a, ha⟩)⟩)⁻¹
    else 1
  let f₂ (b : G₂) : Kˣ :=
    if hb : b ∈ H₂ then
      Ψ ⟨((rep1 ⟨hb.choose, ⟨b, hb.choose_spec⟩⟩).1, b),
        hRepBMem (a := ⟨hb.choose, ⟨b, hb.choose_spec⟩⟩) hb.choose_spec⟩
    else 1
  refine ⟨f₁, f₂, f₃, ?_, fun m => by simpa using hf₃MulM 1 m⟩
  intro ⟨⟨a, b, c⟩, h⟩
  have hab : (a, b) ∈ pi12 := ⟨c, h⟩
  have ha : a ∈ H₁ := ⟨b, hab⟩
  have hb : b ∈ H₂ := ⟨a, hab⟩
  let aSub : H₁ := ⟨a, ha⟩
  let a₀ : H₁ := rep1 aSub
  let b₀ : G₂ := pairB a₀
  have hRepEq : rep1 ⟨hb.choose, ⟨b, hb.choose_spec⟩⟩ = a₀ := hRep1Unique hb.choose_spec hab
  have hf₂Eq : f₂ b = Ψ ⟨(a₀.1, b), hRepBMem (a := aSub) hab⟩ := by
    simp only [f₂, hb, ↓reduceDIte]
    congr 1; exact Subtype.ext (Prod.ext (congrArg Subtype.val hRepEq) rfl)
  have hf₁Eq : f₁ a = Ψ ⟨(a, b₀), hAPairB aSub⟩ * (Ψ ⟨(a₀.1, b₀), hPairB a₀⟩)⁻¹ := by
    simp only [f₁, ha, ↓reduceDIte, aSub, a₀, b₀]
  have hk₁ : (a₀.1⁻¹ * a, (1 : G₂)) ∈ pi12 := hRep1K₁ aSub
  have hk₂ : ((1 : G₁), b₀⁻¹ * b) ∈ pi12 := by
    simpa [a₀, b₀] using pi12.mul_mem (pi12.inv_mem (hPairB a₀)) (hRepBMem (a := aSub) hab)
  have hBox := hΨBox (hPairB a₀) hk₁ hk₂
  have hΨCongr : ∀ {p q : pi12}, p.1 = q.1 → Ψ p = Ψ q := fun h => congrArg Ψ (Subtype.ext h)
  have hEqA : a₀.1 * (a₀.1⁻¹ * a) = a := by group
  have hEqB : b₀ * (b₀⁻¹ * b) = b := by group
  have hBox' : Ψ ⟨(a, b), hab⟩ * Ψ ⟨(a₀.1, b₀), hPairB a₀⟩ =
      Ψ ⟨(a, b₀), hAPairB aSub⟩ * Ψ ⟨(a₀.1, b), hRepBMem (a := aSub) hab⟩ := by
    rw [← hΨCongr (p := ⟨(a₀.1 * (a₀.1⁻¹ * a), b₀ * (b₀⁻¹ * b)), _⟩) (q := ⟨(a, b), hab⟩)
          (Prod.ext hEqA hEqB),
        ← hΨCongr (p := ⟨(a₀.1 * (a₀.1⁻¹ * a), b₀), _⟩) (q := ⟨(a, b₀), hAPairB aSub⟩)
          (Prod.ext hEqA rfl),
        ← hΨCongr (p := ⟨(a₀.1, b₀ * (b₀⁻¹ * b)), _⟩) (q := ⟨(a₀.1, b), hRepBMem (a := aSub) hab⟩)
          (Prod.ext rfl hEqB)]
    exact hBox
  have hProd12 : f₁ a * f₂ b = Ψ ⟨(a, b), hab⟩ := by
    rw [hf₁Eq, hf₂Eq]
    calc Ψ ⟨(a, b₀), hAPairB aSub⟩ * (Ψ ⟨(a₀.1, b₀), hPairB a₀⟩)⁻¹ *
          Ψ ⟨(a₀.1, b), hRepBMem (a := aSub) hab⟩
        = (Ψ ⟨(a, b₀), hAPairB aSub⟩ * Ψ ⟨(a₀.1, b), hRepBMem (a := aSub) hab⟩) *
            (Ψ ⟨(a₀.1, b₀), hPairB a₀⟩)⁻¹ := by ac_rfl
      _ = (Ψ ⟨(a, b), hab⟩ * Ψ ⟨(a₀.1, b₀), hPairB a₀⟩) *
            (Ψ ⟨(a₀.1, b₀), hPairB a₀⟩)⁻¹ := by rw [← hBox']
      _ = Ψ ⟨(a, b), hab⟩ := mul_inv_cancel_right _ _
  rw [hProd12, hΨ_eq h, inv_mul_cancel_right]

/-- **Theorem 2.1 (`21b-mihailova-multiarm-decidability.md` §3 — 3-Arm Character-Splitting Theorem):**
For EVERY three groups `G₁, G₂, G₃` (finite or infinite!), EVERY subgroup `H ≤ G₁ × G₂ × G₃`,
and EVERY 1D character `Φ : H →* Kˣ` into an algebraically closed field `K`, there exist set
functions `f₁ : G₁ → Kˣ`, `f₂ : G₂ → Kˣ`, `f₃ : G₃ → Kˣ` such that
`Φ ⟨(a, b, c), h⟩ = f₁ a * f₂ b * f₃ c` for all `(a, b, c) ∈ H`. -/
theorem threeArm_subgroup_char_splits {G₁ G₂ G₃ K : Type*}
    [Group G₁] [Group G₂] [Group G₃] [Field K] [IsAlgClosed K]
    (H : Subgroup (G₁ × G₂ × G₃)) (Φ : H →* Kˣ) :
    ∃ (f₁ : G₁ → Kˣ) (f₂ : G₂ → Kˣ) (f₃ : G₃ → Kˣ),
      ∀ h : H, Φ h = f₁ h.1.1 * f₂ h.1.2.1 * f₃ h.1.2.2 := by
  let M : Subgroup G₃ := arm3Lift13 H ⊓ arm3Lift23 H
  let K₃ : Subgroup M :=
    { carrier := { m : M | ∃ hm : m.1 ∈ arm3Ker H, Φ ⟨(1, 1, m.1), hm⟩ = 1 }
      one_mem' := ⟨(arm3Ker H).one_mem, map_one Φ⟩
      mul_mem' := fun {x y} ⟨hx, hΦx⟩ ⟨hy, hΦy⟩ =>
        ⟨(arm3Ker H).mul_mem hx hy, by
          have hEq : (⟨(1, 1, (x * y).1), (arm3Ker H).mul_mem hx hy⟩ : H) =
              ⟨(1, 1, x.1), hx⟩ * ⟨(1, 1, y.1), hy⟩ := Subtype.ext (by ext <;> simp)
          rw [hEq, map_mul, hΦx, hΦy, mul_one]⟩
      inv_mem' := fun {x} ⟨hx, hΦx⟩ =>
        ⟨(arm3Ker H).inv_mem hx, by
          have hEq : (⟨(1, 1, x⁻¹.1), (arm3Ker H).inv_mem hx⟩ : H) =
              (⟨(1, 1, x.1), hx⟩ : H)⁻¹ := Subtype.ext (by ext <;> simp)
          rw [hEq, map_inv, hΦx, inv_one]⟩ }
  have hK₃Norm : K₃.Normal :=
    { conj_mem := fun n ⟨hnKer, hnΦ⟩ g => by
        have hgH₃ : g.1 ∈ arm3Proj H := arm3Lift13_le_proj H g.2.1
        have hConjKer : (g * n * g⁻¹).1 ∈ arm3Ker H := arm3Ker_conj_mem H hgH₃ hnKer
        refine ⟨hConjKer, ?_⟩
        rcases hgH₃ with ⟨a, b, hab⟩
        have hEq : (⟨(1, 1, (g * n * g⁻¹).1), hConjKer⟩ : H) =
            ⟨(a, b, g.1), hab⟩ * ⟨(1, 1, n.1), hnKer⟩ * (⟨(a, b, g.1), hab⟩)⁻¹ :=
          Subtype.ext (by ext <;> simp [mul_assoc])
        rw [hEq, map_mul, map_mul, map_inv, hnΦ, mul_one, mul_inv_cancel] }
  have : K₃.Normal := hK₃Norm
  let Q := M ⧸ K₃
  have hQComm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁ := fun q₁ q₂ => by
    induction q₁ using QuotientGroup.induction_on with
    | H x =>
      induction q₂ using QuotientGroup.induction_on with
      | H y =>
        apply QuotientGroup.eq.mpr
        have hCommKer : ((x * y)⁻¹ * (y * x)).1 ∈ arm3Ker H := by
          have h1 := arm3_commutator_mem_ker H ((arm3Lift13 H).inv_mem y.2.1)
            ((arm3Lift23 H).inv_mem x.2.2)
          have hEq : y.1⁻¹ * x.1⁻¹ * (y.1⁻¹)⁻¹ * (x.1⁻¹)⁻¹ = ((x * y)⁻¹ * (y * x)).1 := by
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
          rwa [hEq] at h1
        refine ⟨hCommKer, ?_⟩
        rcases (arm3Lift13 H).inv_mem y.2.1 with ⟨b, hb⟩
        rcases (arm3Lift23 H).inv_mem x.2.2 with ⟨a, ha⟩
        have hEq : (⟨(1, 1, ((x * y)⁻¹ * (y * x)).1), hCommKer⟩ : H) =
            ⟨(1, b, y.1⁻¹), hb⟩ * ⟨(a, 1, x.1⁻¹), ha⟩ *
              (⟨(1, b, y.1⁻¹), hb⟩)⁻¹ * (⟨(a, 1, x.1⁻¹), ha⟩)⁻¹ := by
          apply Subtype.ext; ext
          · simp [mul_assoc]
          · simp [mul_assoc]
          · simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Prod.snd_mul, Prod.snd_inv]; group
        rw [hEq, map_mul, map_mul, map_mul, map_inv, map_inv]
        calc Φ ⟨(1, b, y.1⁻¹), hb⟩ * Φ ⟨(a, 1, x.1⁻¹), ha⟩ * (Φ ⟨(1, b, y.1⁻¹), hb⟩)⁻¹ *
              (Φ ⟨(a, 1, x.1⁻¹), ha⟩)⁻¹
            = (Φ ⟨(1, b, y.1⁻¹), hb⟩ * (Φ ⟨(1, b, y.1⁻¹), hb⟩)⁻¹) *
                (Φ ⟨(a, 1, x.1⁻¹), ha⟩ * (Φ ⟨(a, 1, x.1⁻¹), ha⟩)⁻¹) := by ac_rfl
          _ = 1 := by simp
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQComm }
  let N₃_in_M : Subgroup M := (arm3Ker H).subgroupOf M
  let N₃Q : Subgroup Q := N₃_in_M.map (QuotientGroup.mk' K₃)
  have hDescWD : ∀ {n₁ n₂ : N₃_in_M},
      QuotientGroup.mk' K₃ n₁.1 = QuotientGroup.mk' K₃ n₂.1 →
      Φ ⟨(1, 1, n₁.1.1), n₁.2⟩ = Φ ⟨(1, 1, n₂.1.1), n₂.2⟩ := fun {n₁ n₂} hEq => by
    rcases QuotientGroup.eq.mp hEq with ⟨hdKer, hdΦ⟩
    have hSubEq : (⟨(1, 1, n₂.1.1), n₂.2⟩ : H) =
        ⟨(1, 1, n₁.1.1), n₁.2⟩ * ⟨(1, 1, (n₁.1⁻¹ * n₂.1).1), hdKer⟩ :=
      Subtype.ext (by ext <;> simp)
    rw [hSubEq, map_mul, hdΦ, mul_one]
  let χQ0 : N₃Q →* Kˣ :=
    { toFun := fun q => Φ ⟨(1, 1, (Subgroup.mem_map.mp q.2).choose.1),
        (Subgroup.mem_map.mp q.2).choose_spec.1⟩
      map_one' := by
        have hpre := (Subgroup.mem_map.mp (1 : N₃Q).2).choose_spec
        have hEq : QuotientGroup.mk' K₃ (Subgroup.mem_map.mp (1 : N₃Q).2).choose =
            QuotientGroup.mk' K₃ (1 : M) := hpre.2.trans (map_one _).symm
        exact (hDescWD (n₁ := ⟨_, hpre.1⟩) (n₂ := 1) hEq).trans (map_one Φ)
      map_mul' := fun q₁ q₂ => by
        have h1 := (Subgroup.mem_map.mp q₁.2).choose_spec
        have h2 := (Subgroup.mem_map.mp q₂.2).choose_spec
        have h12 := (Subgroup.mem_map.mp (q₁ * q₂).2).choose_spec
        have hEq : QuotientGroup.mk' K₃ (Subgroup.mem_map.mp (q₁ * q₂).2).choose =
            QuotientGroup.mk' K₃ ((Subgroup.mem_map.mp q₁.2).choose *
              (Subgroup.mem_map.mp q₂.2).choose) := by rw [map_mul, h1.2, h2.2]; exact h12.2
        have hW := hDescWD (n₁ := ⟨_, h12.1⟩) (n₂ := ⟨_, N₃_in_M.mul_mem h1.1 h2.1⟩) hEq
        have hMul : (⟨(1, 1, ((Subgroup.mem_map.mp q₁.2).choose *
            (Subgroup.mem_map.mp q₂.2).choose).1), N₃_in_M.mul_mem h1.1 h2.1⟩ : H) =
            ⟨(1, 1, (Subgroup.mem_map.mp q₁.2).choose.1), h1.1⟩ *
            ⟨(1, 1, (Subgroup.mem_map.mp q₂.2).choose.1), h2.1⟩ := Subtype.ext (by ext <;> simp)
        rw [hW, hMul, map_mul] }
  rcases commChar_extend N₃Q χQ0 with ⟨χQ, hχQ⟩
  let χ : M →* Kˣ := χQ.comp (QuotientGroup.mk' K₃)
  have hχN₃ : ∀ (z : G₃) (hz : z ∈ arm3Ker H),
      χ ⟨z, arm3Ker_le_inter H hz⟩ = Φ ⟨(1, 1, z), hz⟩ := fun z hz => by
    let mz : M := ⟨z, arm3Ker_le_inter H hz⟩
    have hMem : QuotientGroup.mk' K₃ mz ∈ N₃Q := Subgroup.mem_map.mpr ⟨mz, hz, rfl⟩
    change χQ (QuotientGroup.mk' K₃ mz) = Φ ⟨(1, 1, z), hz⟩
    rw [hχQ ⟨QuotientGroup.mk' K₃ mz, hMem⟩]
    exact hDescWD (n₁ := ⟨_, (Subgroup.mem_map.mp hMem).choose_spec.1⟩) (n₂ := ⟨mz, hz⟩)
      (Subgroup.mem_map.mp hMem).choose_spec.2
  rcases threeArm_char_split_of_M_char H Φ χ hχN₃ with ⟨f₁, f₂, f₃, hSplit, _⟩
  exact ⟨f₁, f₂, f₃, fun h => (hSplit h).symm⟩

/-- Complex specialization of Theorem 2.1 (`threeArm_subgroup_char_splits`). -/
theorem threeArm_subgroup_char_splits_complex {G₁ G₂ G₃ : Type*}
    [Group G₁] [Group G₂] [Group G₃]
    (H : Subgroup (G₁ × G₂ × G₃)) (Φ : H →* ℂˣ) :
    ∃ (f₁ : G₁ → ℂˣ) (f₂ : G₂ → ℂˣ) (f₃ : G₃ → ℂˣ),
      ∀ h : H, Φ h = f₁ h.1.1 * f₂ h.1.2.1 * f₃ h.1.2.2 :=
  threeArm_subgroup_char_splits H Φ

/-- Goursat 2-arm `{±1}` separator for any subgroup `P ≤ A × B` and `(x, y) ∉ P`. -/
private lemma twoArm_pm1_separator {A B K : Type*} [Group A] [Group B] [Field K] [CharZero K]
    (P : Subgroup (A × B)) {x : A} {y : B} (hxy : (x, y) ∉ P) :
    ∃ (f : A → Kˣ) (g : B → Kˣ),
      (∀ p ∈ P, f p.1 * g p.2 = 1) ∧ f x * g y ≠ 1 := by
  classical
  let f : A → Kˣ := fun a => if (x⁻¹ * a, (1 : B)) ∈ P then (-1 : Kˣ) else 1
  let g : B → Kˣ := fun b => if (x, b) ∈ P then (-1 : Kˣ) else 1
  refine ⟨f, g, ?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    have hIff : (x⁻¹ * a, (1 : B)) ∈ P ↔ (x, b) ∈ P := by
      constructor
      · intro h1
        have hM := P.mul_mem hab (P.inv_mem h1)
        have hEq : (a, b) * (x⁻¹ * a, (1 : B))⁻¹ = (x, b) := by ext <;> simp
        rwa [hEq] at hM
      · intro h2
        have hM := P.mul_mem (P.inv_mem h2) hab
        have hEq : (x, b)⁻¹ * (a, b) = (x⁻¹ * a, (1 : B)) := by ext <;> simp
        rwa [hEq] at hM
    dsimp only [f, g]
    by_cases h1 : (x⁻¹ * a, (1 : B)) ∈ P
    · simp [h1, hIff.mp h1]
    · have h2 : (x, b) ∉ P := fun h => h1 (hIff.mpr h)
      simp [h1, h2]
  · have h1 : (x⁻¹ * x, (1 : B)) ∈ P := by rw [inv_mul_cancel]; exact P.one_mem
    dsimp only [f, g]
    simp only [h1, hxy, ↓reduceIte, mul_one]
    exact neg_one_units_ne_one

/-- **Theorem 1.1 (`21b-mihailova-multiarm-decidability.md` §2 — Universal One-Sided 3-Arm `Θ`
Scalar Collapse, ZERO Connectivity Hypotheses, Arbitrary Finite or Infinite Groups):**
For EVERY three groups `G₁, G₂, G₃` (finite or infinite!), EVERY subgroup `U ≤ G₁ × G₂ × G₃`,
and EVERY `r₀ ∉ U`, there exist set functions `f₁ : G₁ → Kˣ`, `f₂ : G₂ → Kˣ`, `f₃ : G₃ → Kˣ`
over any `[Field K] [CharZero K] [IsAlgClosed K]` such that
`f₁ u.1 * f₂ u.2.1 * f₃ u.2.2 = 1` for all `u ∈ U` and `f₁ r₀.1 * f₂ r₀.2.1 * f₃ r₀.2.2 ≠ 1`. -/
theorem universal_oneSided_threeArm_scalar_collapse {G₁ G₂ G₃ K : Type*}
    [Group G₁] [Group G₂] [Group G₃] [Field K] [CharZero K] [IsAlgClosed K]
    (U : Subgroup (G₁ × G₂ × G₃)) {r₀ : G₁ × G₂ × G₃} (hr₀ : r₀ ∉ U) :
    ∃ (f₁ : G₁ → Kˣ) (f₂ : G₂ → Kˣ) (f₃ : G₃ → Kˣ),
      (∀ u ∈ U, f₁ u.1 * f₂ u.2.1 * f₃ u.2.2 = 1) ∧
      f₁ r₀.1 * f₂ r₀.2.1 * f₃ r₀.2.2 ≠ 1 := by
  classical
  rcases r₀ with ⟨y₁, y₂, y₃⟩
  let pi12 : Subgroup (G₁ × G₂) :=
    { carrier := { p | ∃ c : G₃, (p.1, p.2, c) ∈ U }, one_mem' := ⟨1, U.one_mem⟩
      mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ * c₂, U.mul_mem h₁ h₂⟩
      inv_mem' := fun ⟨c, hc⟩ => ⟨c⁻¹, U.inv_mem hc⟩ }
  let pi13 : Subgroup (G₁ × G₃) :=
    { carrier := { p | ∃ b : G₂, (p.1, b, p.2) ∈ U }, one_mem' := ⟨1, U.one_mem⟩
      mul_mem' := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ => ⟨b₁ * b₂, U.mul_mem h₁ h₂⟩
      inv_mem' := fun ⟨b, hb⟩ => ⟨b⁻¹, U.inv_mem hb⟩ }
  let pi23 : Subgroup (G₂ × G₃) :=
    { carrier := { p | ∃ a : G₁, (a, p.1, p.2) ∈ U }, one_mem' := ⟨1, U.one_mem⟩
      mul_mem' := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ => ⟨a₁ * a₂, U.mul_mem h₁ h₂⟩
      inv_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, U.inv_mem ha⟩ }
  by_cases h12 : (y₁, y₂) ∈ pi12
  · by_cases h13 : (y₁, y₃) ∈ pi13
    · by_cases h23 : (y₂, y₃) ∈ pi23
      · rcases h12 with ⟨z₃, hz₃⟩
        let w : G₃ := z₃⁻¹ * y₃
        have hwNotKer : w ∉ arm3Ker U := fun hw => by
          have hMem := U.mul_mem hz₃ hw
          have hEq : (y₁, y₂, z₃) * ((1 : G₁), (1 : G₂), w) = (y₁, y₂, y₃) := by
            ext <;> simp [w]
          rw [hEq] at hMem; exact hr₀ hMem
        have hwM₁₃ : w ∈ arm3Lift13 U := by
          rcases h13 with ⟨b, hb⟩
          exact ⟨y₂⁻¹ * b, by simpa [w] using U.mul_mem (U.inv_mem hz₃) hb⟩
        have hwM₂₃ : w ∈ arm3Lift23 U := by
          rcases h23 with ⟨a, ha⟩
          exact ⟨y₁⁻¹ * a, by simpa [w] using U.mul_mem (U.inv_mem hz₃) ha⟩
        let M : Subgroup G₃ := arm3Lift13 U ⊓ arm3Lift23 U
        let N₃M : Subgroup M := (arm3Ker U).subgroupOf M
        have hN₃Norm : N₃M.Normal :=
          { conj_mem := fun n hn g => arm3Ker_conj_mem U (arm3Lift13_le_proj U g.2.1) hn }
        have : N₃M.Normal := hN₃Norm
        let Q := M ⧸ N₃M
        have hQComm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁ := fun q₁ q₂ => by
          induction q₁ using QuotientGroup.induction_on with
          | H x =>
            induction q₂ using QuotientGroup.induction_on with
            | H y =>
              apply QuotientGroup.eq.mpr
              change ((x * y)⁻¹ * (y * x)).1 ∈ arm3Ker U
              have h1 := arm3_commutator_mem_ker U ((arm3Lift13 U).inv_mem y.2.1)
                ((arm3Lift23 U).inv_mem x.2.2)
              have hEq : y.1⁻¹ * x.1⁻¹ * (y.1⁻¹)⁻¹ * (x.1⁻¹)⁻¹ = ((x * y)⁻¹ * (y * x)).1 := by
                simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
              rwa [hEq] at h1
        let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQComm }
        let wM : M := ⟨w, ⟨hwM₁₃, hwM₂₃⟩⟩
        have hwQNe : (QuotientGroup.mk' N₃M wM : Q) ≠ 1 := fun h1 =>
          hwNotKer ((QuotientGroup.eq_one_iff wM).mp h1)
        rcases exists_commChar_ne_one (K := K) hwQNe with ⟨χQ, hχQ⟩
        let χ : M →* Kˣ := χQ.comp (QuotientGroup.mk' N₃M)
        have hχN₃ : ∀ (z : G₃) (hz : z ∈ arm3Ker U),
            χ ⟨z, arm3Ker_le_inter U hz⟩ = (1 : U →* Kˣ) ⟨(1, 1, z), hz⟩ := fun z hz => by
          change χQ (QuotientGroup.mk (⟨z, arm3Ker_le_inter U hz⟩ : M)) = 1
          rw [(QuotientGroup.eq_one_iff (⟨z, arm3Ker_le_inter U hz⟩ : M)).mpr hz, map_one]
        rcases threeArm_char_split_of_M_char U (1 : U →* Kˣ) χ hχN₃ with
          ⟨g₁, g₂, g₃, hSplit, hShiftM⟩
        refine ⟨fun a => g₁ (y₁⁻¹ * a), fun b => g₂ (y₂⁻¹ * b), fun c => g₃ (z₃⁻¹ * c), ?_, ?_⟩
        · intro u hu
          have hShifted : (y₁⁻¹ * u.1, y₂⁻¹ * u.2.1, z₃⁻¹ * u.2.2) ∈ U :=
            U.mul_mem (U.inv_mem hz₃) hu
          simpa using hSplit ⟨(y₁⁻¹ * u.1, y₂⁻¹ * u.2.1, z₃⁻¹ * u.2.2), hShifted⟩
        · have h111 : g₁ 1 * g₂ 1 * g₃ 1 = 1 := by simpa using hSplit 1
          simp only [inv_mul_cancel]
          change g₁ 1 * g₂ 1 * g₃ w ≠ 1
          rw [hShiftM wM, ← mul_assoc, h111, one_mul]
          exact hχQ
      · rcases twoArm_pm1_separator (K := K) pi23 h23 with ⟨f₂, f₃, hP, hSep⟩
        exact ⟨fun _ => 1, f₂, f₃, fun u hu => by simpa using hP (u.2.1, u.2.2) ⟨u.1, hu⟩,
          by simpa using hSep⟩
    · rcases twoArm_pm1_separator (K := K) pi13 h13 with ⟨f₁, f₃, hP, hSep⟩
      exact ⟨f₁, fun _ => 1, f₃, fun u hu => by simpa using hP (u.1, u.2.2) ⟨u.2.1, hu⟩,
        by simpa using hSep⟩
  · rcases twoArm_pm1_separator (K := K) pi12 h12 with ⟨f₁, f₂, hP, hSep⟩
    exact ⟨f₁, f₂, fun _ => 1, fun u hu => by simpa using hP (u.1, u.2.1) ⟨u.2.2, hu⟩,
      by simpa using hSep⟩

/-- Complex specialization of Theorem 1.1 (`universal_oneSided_threeArm_scalar_collapse`). -/
theorem universal_oneSided_threeArm_scalar_collapse_complex {G₁ G₂ G₃ : Type*}
    [Group G₁] [Group G₂] [Group G₃]
    (U : Subgroup (G₁ × G₂ × G₃)) {r₀ : G₁ × G₂ × G₃} (hr₀ : r₀ ∉ U) :
    ∃ (f₁ : G₁ → ℂˣ) (f₂ : G₂ → ℂˣ) (f₃ : G₃ → ℂˣ),
      (∀ u ∈ U, f₁ u.1 * f₂ u.2.1 * f₃ u.2.2 = 1) ∧
      f₁ r₀.1 * f₂ r₀.2.1 * f₃ r₀.2.2 ≠ 1 :=
  universal_oneSided_threeArm_scalar_collapse U hr₀

/-! ### Unconditional Separate-Hub 3-Arm `Θ` Tensor-Network Collapse (ZERO Connectivity Hypotheses!) -/

/-- **Unconditional One-Sided (`V = {1}`) Integral-Lattice Sufficiency (ALL Fields `K`, ZERO
Connectivity Hypotheses):**
For ANY 3-arm separate-hub `Θ` problem `P` with `o ∈ P.srcPrems` and `P.snkPrems = {r}`,
`IntLatticeEntails P` unconditionally implies `ThreeArmInvEntails K P` over every field `K`. -/
theorem universal_oneSided_intLattice_implies_invEntails {K : Type} [Field K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    {o r : ∀ a : Fin 3, Fin (armLen a + 1)}
    (ho : o ∈ P.srcPrems) (hSnkEq : P.snkPrems = {r})
    (hLat : IntLatticeEntails P) :
    ThreeArmInvEntails K P := by
  have hr : r ∈ P.snkPrems := by rw [hSnkEq]; simp
  intro D _ _ T₀ T₁ hInv hAgree
  by_contra hSep
  rcases invMultiArmTwin_implies_cosets_disjoint P o r ho hr T₀ T₁ hInv hAgree hSep with
    ⟨h, hInt, hDisj⟩
  let toProd : (∀ a : Fin 3, Matrix.GeneralLinearGroup (D a) K) →*
      Matrix.GeneralLinearGroup (D 0) K × Matrix.GeneralLinearGroup (D 1) K ×
        Matrix.GeneralLinearGroup (D 2) K :=
    { toFun := fun g => (g 0, g 1, g 2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let U := (srcSubgroup P h o).map toProd
  let r₀ := toProd ((cutElem h o)⁻¹ * cutElem h r)
  have hr₀NotMem : r₀ ∉ U := fun hMem => by
    rcases Subgroup.mem_map.mp hMem with ⟨u, hu, huEq⟩
    have hEqU : u = (cutElem h o)⁻¹ * cutElem h r := funext fun a => by
      fin_cases a
      · exact congrArg Prod.fst huEq
      · exact congrArg (fun p => p.2.1) huEq
      · exact congrArg (fun p => p.2.2) huEq
    exact Set.disjoint_left.mp hDisj (show (cutElem h o)⁻¹ * cutElem h r ∈ srcSubgroup P h o from
      hEqU ▸ hu) (cutElem_mem_snkCoset hr)
  rcases universal_oneSided_threeArm_scalar_collapse_complex U hr₀NotMem with
    ⟨f₁, f₂, f₃, hU1, hNe1⟩
  let fArm : ∀ a : Fin 3, Matrix.GeneralLinearGroup (D a) K → ℂˣ
    | ⟨0, _⟩ => f₁ | ⟨1, _⟩ => f₂ | ⟨2, _⟩ => f₃
  let coordVal (p : TotalPos armLen) : ℂˣ := fArm p.1 ((h p.1 (o p.1))⁻¹ * h p.1 p.2)
  let Φ : (TotalPos armLen → ℤ) → ℂˣ := fun v => ∏ p : TotalPos armLen, (coordVal p) ^ (v p)
  have hΦAdd : ∀ v₁ v₂, Φ (v₁ + v₂) = Φ v₁ * Φ v₂ := fun v₁ v₂ => by
    simp only [Φ, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  have hΦNeg : ∀ v, Φ (-v) = (Φ v)⁻¹ := fun v => by
    simp only [Φ, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
  have hΦCut : ∀ c : ∀ a : Fin 3, Fin (armLen a + 1),
      Φ (cutVec P c) = f₁ ((h 0 (o 0))⁻¹ * h 0 (c 0)) *
        f₂ ((h 1 (o 1))⁻¹ * h 1 (c 1)) * f₃ ((h 2 (o 2))⁻¹ * h 2 (c 2)) := fun c => by
    dsimp only [Φ]; rw [Fintype.prod_sigma, Fin.prod_univ_three]
    have hArm : ∀ a : Fin 3,
        (∏ k : Fin (armLen a + 1), (coordVal ⟨a, k⟩) ^ (cutVec P c ⟨a, k⟩)) =
          coordVal ⟨a, armRep P a (c a)⟩ := fun a => by
      rw [Finset.prod_eq_single (armRep P a (c a))]
      · simp [cutVec]
      · intro k _ hne; simp [cutVec, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hArm 0, hArm 1, hArm 2]
    have hRep : ∀ a, h a (armRep P a (c a)) = h a (c a) := fun a =>
      ((respectsIntervals_iff_armRep P h).mp hInt a (c a)).symm
    simp [coordVal, fArm, hRep]
  have hΦSrc : ∀ s ∈ P.srcPrems, Φ (cutVec P s) = 1 := fun s hs => by
    rw [hΦCut s]
    exact hU1 (toProd ((cutElem h o)⁻¹ * cutElem h s))
      (Subgroup.mem_map.mpr ⟨_, Subgroup.subset_closure ⟨s, hs, rfl⟩, rfl⟩)
  have hΦKill : ∀ v ∈ diffLattice P o r, Φ v = 1 := fun v hv => by
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [sub_eq_add_neg, hΦAdd, hΦNeg, hΦSrc s hs, hΦSrc o ho, inv_one, mul_one]
      · have htEq : t = r := by simpa [hSnkEq] using ht
        subst htEq; simp [Φ]
    | zero => simp [Φ]
    | add _ _ _ _ ih1 ih2 => rw [hΦAdd, ih1, ih2, mul_one]
    | neg _ _ ih => rw [hΦNeg, ih, inv_one]
  have hVal := hΦKill _ ((intLatticeEntails_iff_at P ho hr).mp hLat)
  rw [sub_eq_add_neg, hΦAdd, hΦNeg, hΦSrc o ho, one_mul, inv_eq_one, hΦCut r] at hVal
  exact hNe1 hVal

/-- **Corollary 1.2A:** Unconditional integral-lattice equivalence for one-sided `V = {1}` 3-arm `Θ`. -/
theorem universal_oneSided_inv_iff_intLattice {K : Type} [Field K] [CharZero K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    {o r : ∀ a : Fin 3, Fin (armLen a + 1)}
    (ho : o ∈ P.srcPrems) (hSnkEq : P.snkPrems = {r}) :
    ThreeArmInvEntails K P ↔ IntLatticeEntails P := by
  have hSrcNE : P.srcPrems.Nonempty := ⟨o, ho⟩
  have hSnkNE : P.snkPrems.Nonempty := ⟨r, by rw [hSnkEq]; simp⟩
  constructor
  · intro hEnt
    have hSpec := pairwiseConnectedInvDecide_spec P hSrcNE hSnkNE
    cases hB : pairwiseConnectedInvDecide P with
    | true => exact hSpec.1 hB
    | false =>
      rcases (hSpec.2 hB).2 with ⟨m, hm2, φ, o', r', _, _, hIntφ, hSrcφ, hSnkφ, hSepφ⟩
      exact absurd hEnt
        (cyclicPermInvTwin_of_zmodGauge (K := K) hm2 P φ hIntφ o' r' hSrcφ hSnkφ hSepφ).not_invEntails
  · exact universal_oneSided_intLattice_implies_invEntails P ho hSnkEq

/-- **Corollary 1.2B:** Unconditional complex scalar `d = 1` collapse for one-sided `V = {1}` 3-arm `Θ`. -/
theorem universal_oneSided_scalar_collapse_complex {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) {o r : ∀ a : Fin 3, Fin (armLen a + 1)}
    (ho : o ∈ P.srcPrems) (hSnkEq : P.snkPrems = {r}) :
    (¬ ThreeArmInvEntails ℂ P ↔ InvTwinLE ℂ P 1) ∧
    (¬ ThreeArmInvEntails ℂ P → TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 1) := by
  have hSrcNE : P.srcPrems.Nonempty := ⟨o, ho⟩
  have hSnkNE : P.snkPrems.Nonempty := ⟨r, by rw [hSnkEq]; simp⟩
  have hMain : ¬ ThreeArmInvEntails ℂ P ↔ InvTwinLE ℂ P 1 := by
    constructor
    · intro hNot
      have hNotLat : ¬ IntLatticeEntails P := fun hLat =>
        hNot ((universal_oneSided_inv_iff_intLattice (K := ℂ) P ho hSnkEq).mpr hLat)
      have hSpec := pairwiseConnectedInvDecide_spec P hSrcNE hSnkNE
      cases hB : pairwiseConnectedInvDecide P with
      | true => exact absurd (hSpec.1 hB) hNotLat
      | false =>
        rcases (hSpec.2 hB).2 with ⟨m, hm2, φ, o', r', _, _, hIntφ, hSrcφ, hSnkφ, hSepφ⟩
        exact dim1_of_zmodGauge_gen (K := ℂ) hm2 P φ hIntφ o' r' hSrcφ hSnkφ hSepφ
    · exact InvTwinLE.not_invEntails
  exact ⟨hMain, fun hNot => (hMain.mp hNot).toTwinLE⟩

/-- **Corollary 1.2C:** Unconditional decidability of one-sided `V = {1}` 3-arm `Θ` entailment. -/
def universal_oneSided_inv_decidable {K : Type} [Field K] [CharZero K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    {o r : ∀ a : Fin 3, Fin (armLen a + 1)}
    (ho : o ∈ P.srcPrems) (hSnkEq : P.snkPrems = {r}) :
    Decidable (ThreeArmInvEntails K P) := by
  have hSrcNE : P.srcPrems.Nonempty := ⟨o, ho⟩
  have hSnkNE : P.snkPrems.Nonempty := ⟨r, by rw [hSnkEq]; simp⟩
  have hIff : pairwiseConnectedInvDecide P = true ↔ ThreeArmInvEntails K P := by
    rw [universal_oneSided_inv_iff_intLattice (K := K) P ho hSnkEq]
    have hSpec := pairwiseConnectedInvDecide_spec P hSrcNE hSnkNE
    constructor
    · exact hSpec.1
    · intro hLat
      cases hB : pairwiseConnectedInvDecide P with
      | true => rfl
      | false => exact absurd hLat (hSpec.2 hB).1
  exact decidable_of_iff (pairwiseConnectedInvDecide P = true) hIff

/-! ### Corollary 2.2 — Universal 4-Arm `V = {1}` Abelian-4th-Arm Collapse -/

/-- **Corollary 2.2 (`21b-mihailova-multiarm-decidability.md` §3 — Universal 4-Arm `V = {1}`
Abelian-4th-Arm Complex Scalar Collapse, General Target `r₀ ∉ U`):**
For EVERY four groups `G₁, G₂, G₃, G₄` (finite or infinite!), EVERY subgroup
`U ≤ G₁ × G₂ × G₃ × G₄` whose Arm-4 projection modulo `N₄ = { z | (1,1,1,z) ∈ U }` is abelian,
and EVERY `r₀ ∉ U`, there exist set functions `f₁, f₂, f₃, f₄` into `Kˣ` equal to `1` on `U`
and `≠ 1` on `r₀`. -/
theorem fourArm_abelian_fourth_collapse {G₁ G₂ G₃ G₄ K : Type*}
    [Group G₁] [Group G₂] [Group G₃] [Group G₄]
    [Field K] [CharZero K] [IsAlgClosed K]
    (U : Subgroup (G₁ × G₂ × G₃ × G₄))
    (hAb4 : ∀ x y : G₄,
      (∃ a₁ b₁ c₁, (a₁, b₁, c₁, x) ∈ U) →
      (∃ a₂ b₂ c₂, (a₂, b₂, c₂, y) ∈ U) →
      ((1 : G₁), (1 : G₂), (1 : G₃), x * y * x⁻¹ * y⁻¹) ∈ U)
    {r₀ : G₁ × G₂ × G₃ × G₄} (hr₀ : r₀ ∉ U) :
    ∃ (f₁ : G₁ → Kˣ) (f₂ : G₂ → Kˣ) (f₃ : G₃ → Kˣ) (f₄ : G₄ → Kˣ),
      (∀ u ∈ U, f₁ u.1 * f₂ u.2.1 * f₃ u.2.2.1 * f₄ u.2.2.2 = 1) ∧
      f₁ r₀.1 * f₂ r₀.2.1 * f₃ r₀.2.2.1 * f₄ r₀.2.2.2 ≠ 1 := by
  classical
  rcases r₀ with ⟨y₁, y₂, y₃, y₄⟩
  let pi123 : Subgroup (G₁ × G₂ × G₃) :=
    { carrier := { p | ∃ d : G₄, (p.1, p.2.1, p.2.2, d) ∈ U }, one_mem' := ⟨1, U.one_mem⟩
      mul_mem' := fun ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ => ⟨d₁ * d₂, U.mul_mem h₁ h₂⟩
      inv_mem' := fun ⟨d, hd⟩ => ⟨d⁻¹, U.inv_mem hd⟩ }
  by_cases h123 : (y₁, y₂, y₃) ∈ pi123
  · rcases h123 with ⟨z₄, hz₄⟩
    let w : G₄ := z₄⁻¹ * y₄
    have hwNotN4 : ((1 : G₁), (1 : G₂), (1 : G₃), w) ∉ U := fun hw => by
      have hM := U.mul_mem hz₄ hw
      have hEq : (y₁, y₂, y₃, z₄) * ((1 : G₁), (1 : G₂), (1 : G₃), w) = (y₁, y₂, y₃, y₄) := by ext <;> simp [w]
      rw [hEq] at hM; exact hr₀ hM
    let H₄ : Subgroup G₄ :=
      { carrier := { z | ∃ a b c, (a, b, c, z) ∈ U }, one_mem' := ⟨1, 1, 1, U.one_mem⟩
        mul_mem' := fun ⟨a₁, b₁, c₁, h₁⟩ ⟨a₂, b₂, c₂, h₂⟩ => ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂, U.mul_mem h₁ h₂⟩
        inv_mem' := fun ⟨a, b, c, h⟩ => ⟨a⁻¹, b⁻¹, c⁻¹, U.inv_mem h⟩ }
    by_cases hwH₄ : w ∈ H₄
    · let N₄ : Subgroup H₄ :=
        { carrier := { z : H₄ | ((1 : G₁), (1 : G₂), (1 : G₃), z.1) ∈ U }, one_mem' := U.one_mem
          mul_mem' := fun ha hb => by simpa using U.mul_mem ha hb
          inv_mem' := fun ha => by simpa using U.inv_mem ha }
      have hN₄Norm : N₄.Normal :=
        { conj_mem := fun n hn g => by
            rcases g.2 with ⟨a, b, c, habc⟩
            simpa [N₄, mul_assoc] using U.mul_mem (U.mul_mem habc hn) (U.inv_mem habc) }
      have : N₄.Normal := hN₄Norm
      let Q₄ := H₄ ⧸ N₄
      have hQ₄Comm : ∀ q₁ q₂ : Q₄, q₁ * q₂ = q₂ * q₁ := fun q₁ q₂ => by
        induction q₁ using QuotientGroup.induction_on with
        | H x =>
          induction q₂ using QuotientGroup.induction_on with
          | H y =>
            apply QuotientGroup.eq.mpr
            change ((1 : G₁), (1 : G₂), (1 : G₃), ((x * y)⁻¹ * (y * x)).1) ∈ U
            have hC := hAb4 y.1⁻¹ x.1⁻¹ (H₄.inv_mem y.2) (H₄.inv_mem x.2)
            have hEq : y.1⁻¹ * x.1⁻¹ * (y.1⁻¹)⁻¹ * (x.1⁻¹)⁻¹ = ((x * y)⁻¹ * (y * x)).1 := by
              simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
            rwa [hEq] at hC
      let : CommGroup Q₄ := { (inferInstance : Group Q₄) with mul_comm := hQ₄Comm }
      have hwQNe : (QuotientGroup.mk' N₄ ⟨w, hwH₄⟩ : Q₄) ≠ 1 := fun h1 =>
        hwNotN4 ((QuotientGroup.eq_one_iff (⟨w, hwH₄⟩ : H₄)).mp h1)
      rcases exists_commChar_ne_one (K := K) hwQNe with ⟨ψQ, hψQ⟩
      let ψ : H₄ →* Kˣ := ψQ.comp (QuotientGroup.mk' N₄)
      have hψKill : ∀ z : H₄, ((1 : G₁), (1 : G₂), (1 : G₃), z.1) ∈ U → ψ z = 1 := fun z hz => by
        change ψQ (QuotientGroup.mk z) = 1
        rw [(QuotientGroup.eq_one_iff z).mpr hz, map_one]
      have hΦWD : ∀ {a : G₁} {b : G₂} {c : G₃} {d₁ d₂ : G₄}
          (h₁ : (a, b, c, d₁) ∈ U) (h₂ : (a, b, c, d₂) ∈ U),
          ψ ⟨d₁, ⟨a, b, c, h₁⟩⟩ = ψ ⟨d₂, ⟨a, b, c, h₂⟩⟩ := fun {a b c d₁ d₂} h₁ h₂ => by
        have hD : ((1 : G₁), (1 : G₂), (1 : G₃), d₁⁻¹ * d₂) ∈ U := by
          simpa using U.mul_mem (U.inv_mem h₁) h₂
        have h1 := hψKill ⟨d₁⁻¹ * d₂, H₄.mul_mem (H₄.inv_mem ⟨a, b, c, h₁⟩) ⟨a, b, c, h₂⟩⟩ hD
        rw [show (⟨d₁⁻¹ * d₂, _⟩ : H₄) = (⟨d₁, ⟨a, b, c, h₁⟩⟩ : H₄)⁻¹ * ⟨d₂, ⟨a, b, c, h₂⟩⟩ from rfl,
          map_mul, map_inv] at h1
        exact inv_mul_eq_one.mp h1
      let Φ : pi123 →* Kˣ :=
        { toFun := fun p => ψ ⟨p.2.choose, ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.choose_spec⟩⟩
          map_one' := (hΦWD (1 : pi123).2.choose_spec U.one_mem).trans (map_one ψ)
          map_mul' := fun p q => by
            have hM : (p.1.1 * q.1.1, p.1.2.1 * q.1.2.1, p.1.2.2 * q.1.2.2,
                p.2.choose * q.2.choose) ∈ U := U.mul_mem p.2.choose_spec q.2.choose_spec
            rw [hΦWD (p * q).2.choose_spec hM,
              show (⟨p.2.choose * q.2.choose, ⟨_, _, _, hM⟩⟩ : H₄) =
                ⟨p.2.choose, ⟨_, _, _, p.2.choose_spec⟩⟩ * ⟨q.2.choose, ⟨_, _, _, q.2.choose_spec⟩⟩ from rfl,
              map_mul] }
      have hΦEq : ∀ {a : G₁} {b : G₂} {c : G₃} {d : G₄} (h : (a, b, c, d) ∈ U),
          Φ ⟨(a, b, c), ⟨d, h⟩⟩ = ψ ⟨d, ⟨a, b, c, h⟩⟩ := fun h =>
        hΦWD (⟨_, h⟩ : (_, _, _) ∈ pi123).choose_spec h
      rcases threeArm_subgroup_char_splits pi123 Φ with ⟨g₁, g₂, g₃, hSplit⟩
      let g₄ (d : G₄) : Kˣ := if hd : d ∈ H₄ then (ψ ⟨d, hd⟩)⁻¹ else 1
      refine ⟨fun a => g₁ (y₁⁻¹ * a), fun b => g₂ (y₂⁻¹ * b), fun c => g₃ (y₃⁻¹ * c),
        fun d => g₄ (z₄⁻¹ * d), ?_, ?_⟩
      · intro u hu
        have hSh : (y₁⁻¹ * u.1, y₂⁻¹ * u.2.1, y₃⁻¹ * u.2.2.1, z₄⁻¹ * u.2.2.2) ∈ U :=
          U.mul_mem (U.inv_mem hz₄) hu
        have hS := hSplit ⟨(y₁⁻¹ * u.1, y₂⁻¹ * u.2.1, y₃⁻¹ * u.2.2.1), ⟨z₄⁻¹ * u.2.2.2, hSh⟩⟩
        rw [hΦEq hSh] at hS
        have hdH₄ : z₄⁻¹ * u.2.2.2 ∈ H₄ := ⟨_, _, _, hSh⟩
        simp only [g₄, hdH₄, ↓reduceDIte]
        rw [← hS, mul_inv_cancel]
      · simp only [inv_mul_cancel]
        change g₁ 1 * g₂ 1 * g₃ 1 * g₄ w ≠ 1
        have h1 : g₁ 1 * g₂ 1 * g₃ 1 = 1 := by
          have hS := hSplit 1; rw [map_one] at hS; exact hS.symm
        rw [h1, one_mul]
        simp only [g₄, hwH₄, ↓reduceDIte]
        exact inv_ne_one.mpr hψQ
    · refine ⟨fun _ => 1, fun _ => 1, fun _ => 1,
        fun d => if z₄⁻¹ * d = w then (-1 : Kˣ) else 1, ?_, ?_⟩
      · intro u hu
        have hSh : (y₁⁻¹ * u.1, y₂⁻¹ * u.2.1, y₃⁻¹ * u.2.2.1, z₄⁻¹ * u.2.2.2) ∈ U :=
          U.mul_mem (U.inv_mem hz₄) hu
        have hNe : z₄⁻¹ * u.2.2.2 ≠ w := fun hEq => hwH₄ (hEq ▸ ⟨_, _, _, hSh⟩)
        simp [hNe]
      · simp only [w, ↓reduceIte, mul_one, one_mul]
        exact neg_one_units_ne_one
  · rcases universal_oneSided_threeArm_scalar_collapse (K := K) pi123 h123 with
      ⟨f₁, f₂, f₃, hP, hSep⟩
    exact ⟨f₁, f₂, f₃, fun _ => 1,
      fun u hu => by simpa using hP (u.1, u.2.1, u.2.2.1) ⟨u.2.2.2, hu⟩,
      by simpa using hSep⟩

/-- Complex specialization of Corollary 2.2 (`fourArm_abelian_fourth_collapse`). -/
theorem fourArm_abelian_fourth_collapse_complex {G₁ G₂ G₃ G₄ : Type*}
    [Group G₁] [Group G₂] [Group G₃] [Group G₄]
    (U : Subgroup (G₁ × G₂ × G₃ × G₄))
    (hAb4 : ∀ x y : G₄,
      (∃ a₁ b₁ c₁, (a₁, b₁, c₁, x) ∈ U) →
      (∃ a₂ b₂ c₂, (a₂, b₂, c₂, y) ∈ U) →
      ((1 : G₁), (1 : G₂), (1 : G₃), x * y * x⁻¹ * y⁻¹) ∈ U)
    {r₀ : G₁ × G₂ × G₃ × G₄} (hr₀ : r₀ ∉ U) :
    ∃ (f₁ : G₁ → ℂˣ) (f₂ : G₂ → ℂˣ) (f₃ : G₃ → ℂˣ) (f₄ : G₄ → ℂˣ),
      (∀ u ∈ U, f₁ u.1 * f₂ u.2.1 * f₃ u.2.2.1 * f₄ u.2.2.2 = 1) ∧
      f₁ r₀.1 * f₂ r₀.2.1 * f₃ r₀.2.2.1 * f₄ r₀.2.2.2 ≠ 1 :=
  fourArm_abelian_fourth_collapse U hAb4 hr₀

end ThreeArmCharSplitAndCollapse

/-! ==========================================================================
## Part 3 — Sharp `ℝ`-vs-`ℂ` Contrast on `C₄³`
========================================================================== -/

section C4CubedRealVsComplex

/-- **No Real `d = 1` Separator on `C₄³` (`U = {(a, b, a + b)}`, `r₀ = (0, 0, 2)`):**
For ANY `f₁, f₂, f₃ : ZMod 4 → ℝˣ` with `∀ a b, f₁ a * f₂ b * f₃ (a + b) = 1`, we necessarily
have `f₁ 0 * f₂ 0 * f₃ 2 = 1`. -/
theorem c4Cubed_no_real_d1_separator (f₁ f₂ f₃ : ZMod 4 → ℝˣ)
    (hU : ∀ a b : ZMod 4, f₁ a * f₂ b * f₃ (a + b) = 1) :
    f₁ 0 * f₂ 0 * f₃ 2 = 1 := by
  have h00 : (f₁ 0 : ℝ) * (f₂ 0 : ℝ) * (f₃ 0 : ℝ) = 1 := congrArg Units.val (hU 0 0)
  have h10 : (f₁ 1 : ℝ) * (f₂ 0 : ℝ) * (f₃ 1 : ℝ) = 1 := congrArg Units.val (hU 1 0)
  have h01 : (f₁ 0 : ℝ) * (f₂ 1 : ℝ) * (f₃ 1 : ℝ) = 1 := congrArg Units.val (hU 0 1)
  have h11 : (f₁ 1 : ℝ) * (f₂ 1 : ℝ) * (f₃ 2 : ℝ) = 1 := by simpa [show (1 : ZMod 4) + 1 = 2 by decide] using congrArg Units.val (hU 1 1)
  have h20 : (f₁ 2 : ℝ) * (f₂ 0 : ℝ) * (f₃ 2 : ℝ) = 1 := congrArg Units.val (hU 2 0)
  have h02 : (f₁ 0 : ℝ) * (f₂ 2 : ℝ) * (f₃ 2 : ℝ) = 1 := congrArg Units.val (hU 0 2)
  have h22 : (f₁ 2 : ℝ) * (f₂ 2 : ℝ) * (f₃ 0 : ℝ) = 1 := by simpa [show (2 : ZMod 4) + 2 = 0 by decide] using congrArg Units.val (hU 2 2)
  have hPos : (f₃ 2 : ℝ) * (f₃ 0 : ℝ) = (f₃ 1 : ℝ) ^ 2 :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (f₁ 1).ne_zero (f₂ 1).ne_zero) (f₁ 0).ne_zero) (f₂ 0).ne_zero) <| by
      calc ((f₁ 1 : ℝ) * (f₂ 1 : ℝ) * (f₁ 0 : ℝ) * (f₂ 0 : ℝ)) * ((f₃ 2 : ℝ) * (f₃ 0 : ℝ))
          = ((f₁ 1 : ℝ) * (f₂ 1 : ℝ) * (f₃ 2 : ℝ)) * ((f₁ 0 : ℝ) * (f₂ 0 : ℝ) * (f₃ 0 : ℝ)) := by ring
        _ = ((f₁ 1 : ℝ) * (f₂ 0 : ℝ) * (f₃ 1 : ℝ)) * ((f₁ 0 : ℝ) * (f₂ 1 : ℝ) * (f₃ 1 : ℝ)) := by rw [h11, h00, h10, h01]
        _ = ((f₁ 1 : ℝ) * (f₂ 1 : ℝ) * (f₁ 0 : ℝ) * (f₂ 0 : ℝ)) * ((f₃ 1 : ℝ) ^ 2) := by ring
  have hSq : (f₃ 2 : ℝ) ^ 2 = (f₃ 0 : ℝ) ^ 2 :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (f₁ 2).ne_zero (f₂ 2).ne_zero) (f₁ 0).ne_zero) (f₂ 0).ne_zero) <| by
      calc ((f₁ 2 : ℝ) * (f₂ 2 : ℝ) * (f₁ 0 : ℝ) * (f₂ 0 : ℝ)) * ((f₃ 2 : ℝ) ^ 2)
          = ((f₁ 2 : ℝ) * (f₂ 0 : ℝ) * (f₃ 2 : ℝ)) * ((f₁ 0 : ℝ) * (f₂ 2 : ℝ) * (f₃ 2 : ℝ)) := by ring
        _ = ((f₁ 2 : ℝ) * (f₂ 2 : ℝ) * (f₃ 0 : ℝ)) * ((f₁ 0 : ℝ) * (f₂ 0 : ℝ) * (f₃ 0 : ℝ)) := by rw [h20, h02, h22, h00]
        _ = ((f₁ 2 : ℝ) * (f₂ 2 : ℝ) * (f₁ 0 : ℝ) * (f₂ 0 : ℝ)) * ((f₃ 0 : ℝ) ^ 2) := by ring
  have hf3Eq : (f₃ 2 : ℝ) = (f₃ 0 : ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with hEq | hNeg
    · exact hEq
    · exfalso; rw [hNeg] at hPos
      have h1 : 0 < (f₃ 0 : ℝ) ^ 2 := sq_pos_of_ne_zero (f₃ 0).ne_zero
      have h2 : 0 ≤ (f₃ 1 : ℝ) ^ 2 := sq_nonneg _
      linarith
  apply Units.ext
  change (f₁ 0 : ℝ) * (f₂ 0 : ℝ) * (f₃ 2 : ℝ) = 1
  rw [hf3Eq, h00]

/-- **Complex `d = 1` Separator on `C₄³` via `i^x`:**
`f₁(a) = i^a`, `f₂(b) = i^b`, `f₃(c) = (-i)^c` satisfy `f₁ a * f₂ b * f₃ (a + b) = 1` for all
`a, b : ZMod 4` and `f₁ 0 * f₂ 0 * f₃ 2 = -1 ≠ 1`. -/
theorem c4Cubed_complex_d1_separator :
    ∃ f₁ f₂ f₃ : ZMod 4 → ℂˣ,
      (∀ a b : ZMod 4, f₁ a * f₂ b * f₃ (a + b) = 1) ∧
      f₁ 0 * f₂ 0 * f₃ 2 ≠ 1 := by
  let iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let miu : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  have hMI4 : miu ^ 4 = 1 := Units.ext <| by
    change (-Complex.I) ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  have hProd : iu * miu = 1 := Units.ext <| by
    change Complex.I * (-Complex.I) = 1; simp
  refine ⟨fun a => iu ^ a.val, fun b => iu ^ b.val, fun c => miu ^ c.val, ?_, ?_⟩
  · intro a b
    dsimp only
    have hMod : (a + b).val = (a.val + b.val) % 4 := ZMod.val_add a b
    have hPowMod : miu ^ ((a.val + b.val) % 4) = miu ^ (a.val + b.val) := by
      conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 4]
      rw [pow_add, pow_mul, hMI4, one_pow, one_mul]
    rw [hMod, hPowMod, pow_add]
    calc iu ^ a.val * iu ^ b.val * (miu ^ a.val * miu ^ b.val)
        = (iu * miu) ^ a.val * (iu * miu) ^ b.val := by rw [mul_pow, mul_pow]; ac_rfl
      _ = 1 := by rw [hProd, one_pow, one_pow, mul_one]
  · intro h1
    have hVal : ((-Complex.I) ^ 2 : ℂ) = 1 := by
      have hv := congrArg Units.val h1
      simpa [iu, miu, show (2 : ZMod 4).val = 2 by decide] using hv
    have hNeg1 : ((-Complex.I) ^ 2 : ℂ) = -1 := by rw [neg_sq, Complex.I_sq]
    rw [hNeg1] at hVal; norm_num at hVal

/-- Integer `90°` rotation matrix `J = [[0, -1], [1, 0]]` over any ring `R`. -/
def rotJ (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, -1; 1, 0]

private lemma rotJ_sq (R : Type*) [CommRing R] : rotJ R * rotJ R = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotJ, Matrix.mul_apply]

private lemma rotJ_pow_four (R : Type*) [CommRing R] : rotJ R ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, rotJ_sq]; simp

/-- Exact integer vector `v_re = Re((|0⟩ + i|1⟩)^⊗3)` on `(Fin 3 → Fin 2)` (`[1, 0, 0, -1, 0, -1, -1, 0]`). -/
def c4Vre (R : Type*) [Ring R] : (Fin 3 → Fin 2) → R := fun x =>
  match (x 0).val + (x 1).val + (x 2).val with
  | 0 => 1
  | 2 => -1
  | _ => 0

private lemma sum_fin3_fin2 {R : Type} [AddCommMonoid R] (f : (Fin 3 → Fin 2) → R) :
    (∑ j : Fin 3 → Fin 2, f j) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
      invFun := fun g => (g 0, g 1, g 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun g => funext fun k => by fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.coe_fn_mk, add_assoc]

private lemma multiRectKron_comp_R {R : Type} [CommRing R]
    (N M : Fin 3 → Matrix (Fin 2) (Fin 2) R) (v : (Fin 3 → Fin 2) → R) :
    multiRectKron (fun a => N a * M a) v = multiRectKron N (multiRectKron M v) := by
  funext i; unfold multiRectKron
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [Finset.prod_mul_distrib]; ring

/-- **Exact Real `d = 2` Integer Witness on `C₄³` (`Z⁰ = 4 ≠ -4 = Z¹`):**
Over every commutative ring `R` (in particular `ℤ` and `ℝ`), the `2 × 2` rotation representation
`a ↦ J^a`, `b ↦ J^b`, `c ↦ J^(-c)` fixes `v_re` identically on all 16 elements `(a, b, a + b)`
of `U ≤ C₄³`, negates `v_re` at `r₀ = (0, 0, 2)`, and achieves `Z⁰ = 4`, `Z¹ = -4`. -/
theorem c4Cubed_real_d2_integer_witness (R : Type) [CommRing R] :
    (∀ a b : ZMod 4,
      multiRectKron (fun k : Fin 3 =>
        match k with
        | ⟨0, _⟩ => rotJ R ^ a.val
        | ⟨1, _⟩ => rotJ R ^ b.val
        | ⟨2, _⟩ => rotJ R ^ ((-(a + b) : ZMod 4).val)) (c4Vre R) = c4Vre R) ∧
    (multiRectKron (fun k : Fin 3 =>
      match k with
      | ⟨0, _⟩ => (1 : Matrix (Fin 2) (Fin 2) R)
      | ⟨1, _⟩ => (1 : Matrix (Fin 2) (Fin 2) R)
      | ⟨2, _⟩ => rotJ R ^ (2 : ℕ)) (c4Vre R) = -c4Vre R) ∧
    dotProduct (c4Vre R) (c4Vre R) = (4 : R) ∧
    dotProduct (-c4Vre R) (c4Vre R) = (-4 : R) := by
  have hJ2 : rotJ R ^ 2 = -1 := by rw [sq, rotJ_sq]
  have hJ3 : rotJ R ^ 3 = -rotJ R := by rw [pow_succ, hJ2]; simp
  have hPowMod : ∀ n : ℕ, rotJ R ^ (n % 4) = rotJ R ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 4]
    rw [pow_add, pow_mul, rotJ_pow_four, one_pow, one_mul]
  have hGen1 : multiRectKron ![rotJ R, 1, -rotJ R] (c4Vre R) = c4Vre R := by
    funext x; rw [show x = ![x 0, x 1, x 2] from funext fun k => by fin_cases k <;> rfl]
    generalize x 0 = i0; generalize x 1 = i1; generalize x 2 = i2
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp [multiRectKron, sum_fin3_fin2, Fin.prod_univ_three, rotJ, c4Vre, Matrix.one_apply]
  have hGen2 : multiRectKron ![1, rotJ R, -rotJ R] (c4Vre R) = c4Vre R := by
    funext x; rw [show x = ![x 0, x 1, x 2] from funext fun k => by fin_cases k <;> rfl]
    generalize x 0 = i0; generalize x 1 = i1; generalize x 2 = i2
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp [multiRectKron, sum_fin3_fin2, Fin.prod_univ_three, rotJ, c4Vre, Matrix.one_apply]
  have hId : multiRectKron ![(1 : Matrix (Fin 2) (Fin 2) R), 1, 1] (c4Vre R) = c4Vre R := by
    funext x; rw [show x = ![x 0, x 1, x 2] from funext fun k => by fin_cases k <;> rfl]
    generalize x 0 = i0; generalize x 1 = i1; generalize x 2 = i2
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp [multiRectKron, sum_fin3_fin2, Fin.prod_univ_three, c4Vre, Matrix.one_apply]
  have hIter1 : ∀ n : ℕ, multiRectKron ![rotJ R ^ n, 1, (-rotJ R) ^ n] (c4Vre R) = c4Vre R := by
    intro n; induction n with
    | zero => simpa using hId
    | succ n ih =>
      have hEq : (fun k : Fin 3 => (![rotJ R, 1, -rotJ R] k) * (![rotJ R ^ n, 1, (-rotJ R) ^ n] k)) =
          ![rotJ R ^ (n + 1), 1, (-rotJ R) ^ (n + 1)] := by
        funext k; fin_cases k <;> simp [pow_succ']
      rw [← hEq, multiRectKron_comp_R, ih, hGen1]
  have hIter2 : ∀ n : ℕ, multiRectKron ![1, rotJ R ^ n, (-rotJ R) ^ n] (c4Vre R) = c4Vre R := by
    intro n; induction n with
    | zero => simpa using hId
    | succ n ih =>
      have hEq : (fun k : Fin 3 => (![1, rotJ R, -rotJ R] k) * (![1, rotJ R ^ n, (-rotJ R) ^ n] k)) =
          ![1, rotJ R ^ (n + 1), (-rotJ R) ^ (n + 1)] := by
        funext k; fin_cases k <;> simp [pow_succ']
      rw [← hEq, multiRectKron_comp_R, ih, hGen2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    have hNegPow : ∀ n : ℕ, (-rotJ R) ^ n = rotJ R ^ (3 * n) := fun n => by
      rw [pow_mul, hJ3]
    have hMatEq : (fun k : Fin 3 => match k with
        | ⟨0, _⟩ => rotJ R ^ a.val
        | ⟨1, _⟩ => rotJ R ^ b.val
        | ⟨2, _⟩ => rotJ R ^ ((-(a + b) : ZMod 4).val)) =
        (fun k : Fin 3 => (![rotJ R ^ a.val, 1, (-rotJ R) ^ a.val] k) *
          (![1, rotJ R ^ b.val, (-rotJ R) ^ b.val] k)) := by
      funext k; fin_cases k
      · simp
      · simp
      · change rotJ R ^ ((-(a + b) : ZMod 4).val) = (-rotJ R) ^ a.val * (-rotJ R) ^ b.val
        rw [hNegPow, hNegPow, ← pow_add]
        have hModEq : (-(a + b) : ZMod 4).val = (3 * a.val + 3 * b.val) % 4 := by
          fin_cases a <;> fin_cases b <;> decide
        rw [hModEq, hPowMod]
    rw [hMatEq, multiRectKron_comp_R, hIter2 b.val, hIter1 a.val]
  · funext x
    rw [show x = ![x 0, x 1, x 2] from funext fun k => by fin_cases k <;> rfl]
    generalize x 0 = i0; generalize x 1 = i1; generalize x 2 = i2
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp [multiRectKron, sum_fin3_fin2, Fin.prod_univ_three, c4Vre, hJ2, Matrix.one_apply]
  · simp [dotProduct, sum_fin3_fin2, c4Vre]; norm_num
  · simp [dotProduct, sum_fin3_fin2, c4Vre]; norm_num

private def c4Cut (a b c : Fin 4) : ∀ _ : Fin 3, Fin (3 + 1)
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

/-- The explicit one-sided 3-arm `Θ` problem for `C₄³`: `L = {(a, b, a + b mod 4)}`, `R = {(0, 0, 2)}`. -/
def c4CubedProblem : MultiArmThetaProblem 3 (fun _ => 3) where
  armLen_pos := fun _ => by decide
  intervals := ∅
  intervals_lt := by simp
  srcPrems := Finset.univ.image (fun p : Fin 4 × Fin 4 =>
    c4Cut p.1 p.2 ⟨(p.1.val + p.2.val) % 4, Nat.mod_lt _ (by decide)⟩)
  snkPrems := {c4Cut 0 0 2}

/-- **Sharp `ℝ`-vs-`ℂ` Tensor-Network Separation Theorem on `C₄³`:**
1. Zero real `d = 1` invertible separators (`¬ InvTwinLE ℝ c4CubedProblem 1`);
2. Complex `d = 1` invertible separator exists (`InvTwinLE ℂ c4CubedProblem 1`);
3. Real `d = 2` invertible separator exists (`InvTwinLE ℝ c4CubedProblem 2`). -/
theorem c4CubedProblem_R_vs_C_contrast :
    ¬ InvTwinLE ℝ c4CubedProblem 1 ∧
    InvTwinLE ℂ c4CubedProblem 1 ∧
    InvTwinLE ℝ c4CubedProblem 2 := by
  have hIntEmpty : ∀ {G : Fin 3 → Type} [∀ a, Group (G a)]
      (h : ∀ a : Fin 3, Fin (3 + 1) → G a), RespectsIntervals c4CubedProblem h :=
    fun _ _ hiv => by simp [c4CubedProblem] at hiv
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): No real `d = 1` invertible twin!
    rintro ⟨D, _, _, hCard, T₀, T₁, hInv, hAgree, hSep⟩
    have ho : c4Cut 0 0 0 ∈ c4CubedProblem.srcPrems :=
      Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩
    have hr : c4Cut 0 0 2 ∈ c4CubedProblem.snkPrems := by simp [c4CubedProblem]
    have hNonempty : ∀ a : Fin 3, Nonempty (D a) := fun a => by
      by_contra hEmpty
      have : IsEmpty (D a) := not_nonempty_iff.mp hEmpty
      have : IsEmpty (∀ b : Fin 3, D b) := ⟨fun f => isEmptyElim (f a)⟩
      apply hSep; funext x; rw [evalFullTNK_uniform, evalFullTNK_uniform]; simp [dotProduct]
    have hSub : ∀ a : Fin 3, Subsingleton (D a) := fun a =>
      Fintype.card_le_one_iff_subsingleton.mp (hCard a)
    let d0 : ∀ a : Fin 3, D a := fun a => Classical.choice (hNonempty a)
    have hEqD0 : ∀ x : ∀ a : Fin 3, D a, x = d0 := fun x => funext fun a => (hSub a).elim _ _
    have hSumD0 : ∀ (f : (∀ a : Fin 3, D a) → ℝ), (∑ x, f x) = f d0 := fun f =>
      Finset.sum_eq_single d0 (fun x _ hne => absurd (hEqD0 x) hne)
        (fun h => absurd (Finset.mem_univ d0) h)
    have hUnitSeg : ∀ (T : ∀ e, HNTensorK ℝ (fun l : MultiArmLeg 3 (fun _ => 3) => D l.1)
        (multiArmThetaInc 3 (fun _ => 3) e)), (∀ a k, IsUnit (uniformSiteMat T a k)) →
        ∀ a k, IsUnit (uniformArmSeg T a 0 k (Nat.zero_le _)) := fun T hT a k => by
      have hGo : ∀ (d : ℕ) (hd : 0 + d ≤ 3), IsUnit (uniformArmSegGo T a 0 d hd) := by
        intro d; induction d with
        | zero => intro _; simp [uniformArmSegGo]
        | succ d ih => intro hd; exact (hT a ⟨0 + d, by omega⟩).mul (ih (by omega))
      simpa [uniformArmSeg] using hGo k.val (by have := k.isLt; omega)
    have hDet1 : ∀ (a : Fin 3) (M : Matrix (D a) (D a) ℝ), IsUnit M → M (d0 a) (d0 a) ≠ 0 := by
      intro a M ⟨u, hu⟩ hZero
      have := hSub a
      have hM0 : M = 0 := by
        ext i j; rw [Subsingleton.elim i (d0 a), Subsingleton.elim j (d0 a)]; exact hZero
      have h1 := congrFun (congrFun u.mul_inv (d0 a)) (d0 a)
      rw [hu, hM0] at h1; simp at h1
    let gVal (a : Fin 3) (k : Fin 4) : ℝˣ :=
      (Units.mk0 (uniformArmSeg T₀ a 0 k (Nat.zero_le _) (d0 a) (d0 a))
        (hDet1 a _ (hUnitSeg T₀ (fun a k => (hInv a k).1) a k)))⁻¹ *
      Units.mk0 (uniformArmSeg T₁ a 0 k (Nat.zero_le _) (d0 a) (d0 a))
        (hDet1 a _ (hUnitSeg T₁ (fun a k => (hInv a k).2) a k))
    have hSrcEq : ∀ s ∈ c4CubedProblem.srcPrems,
        uniformSrcVec T₀ d0 =
          (gVal 0 (s 0) * gVal 1 (s 1) * gVal 2 (s 2) : ℝˣ) * uniformSrcVec T₁ d0 := by
      intro s hs
      have hEq := hAgree (multiSrcScope s)
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)))
      rw [boundaryLegs_multiSrcScope' s] at hEq
      have hc := congrFun hEq (fun l => d0 l.1.1)
      rw [evalSubTNK_uniform_src, evalSubTNK_uniform_src] at hc
      have hc' : (∏ a : Fin 3, uniformArmSeg T₀ a 0 (s a) (Nat.zero_le _) (d0 a) (d0 a)) *
            uniformSrcVec T₀ d0 =
          (∏ a : Fin 3, uniformArmSeg T₁ a 0 (s a) (Nat.zero_le _) (d0 a) (d0 a)) *
            uniformSrcVec T₁ d0 := by
        simpa [multiRectKron, hSumD0] using hc
      rw [Fin.prod_univ_three, Fin.prod_univ_three] at hc'
      have hNe0 : ∀ a, uniformArmSeg T₀ a 0 (s a) (Nat.zero_le _) (d0 a) (d0 a) ≠ 0 :=
        fun a => hDet1 a _ (hUnitSeg T₀ (fun a k => (hInv a k).1) a (s a))
      dsimp only [gVal]; simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp [hNe0 0, hNe0 1, hNe0 2]; linarith
    have hL1Ne : uniformSrcVec T₁ d0 ≠ 0 := fun hZero => by
      have hL0 : uniformSrcVec T₀ d0 = 0 := by rw [hSrcEq _ ho, hZero, mul_zero]
      apply hSep; funext x
      rw [evalFullTNK_uniform, evalFullTNK_uniform]
      simp [dotProduct, multiRectKron, hSumD0, hL0, hZero]
    have hL0Ne : uniformSrcVec T₀ d0 ≠ 0 := by
      rw [hSrcEq _ ho]; exact mul_ne_zero (Units.ne_zero _) hL1Ne
    let lam : ℝˣ := Units.mk0 (uniformSrcVec T₀ d0) hL0Ne * (Units.mk0 (uniformSrcVec T₁ d0) hL1Ne)⁻¹
    let f₁ : ZMod 4 → ℝˣ := fun a => gVal 0 ⟨a.val, a.val_lt⟩
    let f₂ : ZMod 4 → ℝˣ := fun b => gVal 1 ⟨b.val, b.val_lt⟩
    let f₃ : ZMod 4 → ℝˣ := fun c => lam⁻¹ * gVal 2 ⟨c.val, c.val_lt⟩
    have hAtR := c4Cubed_no_real_d1_separator f₁ f₂ f₃ fun a b => by
      let s := c4Cut ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩
        ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
      have hEq := hSrcEq s (Finset.mem_image.mpr ⟨(⟨a.val, a.val_lt⟩, ⟨b.val, b.val_lt⟩),
        Finset.mem_univ _, rfl⟩)
      have hFin : (⟨(a + b).val, (a + b).val_lt⟩ : Fin 4) =
          ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext (ZMod.val_add a b)
      apply Units.ext; dsimp only [f₁, f₂, f₃, lam]; rw [hFin]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
      have hEq' : (gVal 0 ⟨a.val, a.val_lt⟩ : ℝ) * (gVal 1 ⟨b.val, b.val_lt⟩ : ℝ) *
          (gVal 2 ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩ : ℝ) * uniformSrcVec T₁ d0 =
          uniformSrcVec T₀ d0 := by simpa [s, c4Cut] using hEq.symm
      field_simp [hL0Ne, hL1Ne]; linarith
    have hR_src : (gVal 0 0 * gVal 1 0 * gVal 2 2 : ℝˣ) * uniformSrcVec T₁ d0 = uniformSrcVec T₀ d0 := by
      have hv := congrArg Units.val hAtR
      dsimp only [f₁, f₂, f₃, lam] at hv
      simp only [ZMod.val_zero, show (2 : ZMod 4).val = 2 by decide,
        Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one] at hv
      rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
        show (⟨2, by decide⟩ : Fin 4) = 2 from rfl] at hv
      field_simp [hL0Ne, hL1Ne] at hv; simp only [Units.val_mul]; linarith
    have hSnkEq := hAgree (multiSnkScope (c4Cut 0 0 2))
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c4Cut 0 0 2, hr, rfl⟩))
    rw [boundaryLegs_multiSnkScope' (c4Cut 0 0 2)] at hSnkEq
    have hcR := congrFun hSnkEq (fun l => d0 l.1.1)
    rw [evalSubTNK_uniform_snk, evalSubTNK_uniform_snk] at hcR
    have hcR' : uniformSnkVec T₀ d0 *
          (∏ a : Fin 3, uniformArmSeg T₀ a (c4Cut 0 0 2 a) (Fin.last 3)
            (by have := (c4Cut 0 0 2 a).isLt; simp; omega) (d0 a) (d0 a)) =
        uniformSnkVec T₁ d0 *
          (∏ a : Fin 3, uniformArmSeg T₁ a (c4Cut 0 0 2 a) (Fin.last 3)
            (by have := (c4Cut 0 0 2 a).isLt; simp; omega) (d0 a) (d0 a)) := by
      simpa [multiRectKronR, hSumD0] using hcR
    have hComp1 : ∀ (T : ∀ e, HNTensorK ℝ (fun l : MultiArmLeg 3 (fun _ => 3) => D l.1)
        (multiArmThetaInc 3 (fun _ => 3) e)) (a : Fin 3),
        uniformArmSeg T a (c4Cut 0 0 2 a) (Fin.last 3)
          (by have := (c4Cut 0 0 2 a).isLt; simp; omega) (d0 a) (d0 a) *
        uniformArmSeg T a 0 (c4Cut 0 0 2 a) (Nat.zero_le _) (d0 a) (d0 a) =
        uniformArmSeg T a 0 (Fin.last 3) (Nat.zero_le _) (d0 a) (d0 a) := fun T a => by
      have hc := uniformArmSeg_comp T a (i := 0) (j := c4Cut 0 0 2 a) (l := Fin.last 3)
        (Nat.zero_le _) (by have := (c4Cut 0 0 2 a).isLt; simp; omega)
      have hEntry := congrFun (congrFun hc (d0 a)) (d0 a)
      rw [Matrix.mul_apply, Finset.sum_eq_single (d0 a)] at hEntry
      · exact hEntry
      · intro x _ hne; exact absurd ((hSub a).elim x (d0 a)) hne
      · intro h'; exact absurd (Finset.mem_univ (d0 a)) h'
    apply hSep; funext x
    rw [evalFullTNK_uniform, evalFullTNK_uniform]
    simp only [dotProduct, multiRectKron, hSumD0]
    simp_rw [← hComp1]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hNe0 : ∀ a, uniformArmSeg T₀ a 0 (c4Cut 0 0 2 a) (Nat.zero_le _) (d0 a) (d0 a) ≠ 0 :=
      fun a => hDet1 a _ (hUnitSeg T₀ (fun a k => (hInv a k).1) a (c4Cut 0 0 2 a))
    have hR_src' :
        (∏ a : Fin 3, uniformArmSeg T₁ a 0 (c4Cut 0 0 2 a) (Nat.zero_le _) (d0 a) (d0 a)) *
          uniformSrcVec T₁ d0 =
        (∏ a : Fin 3, uniformArmSeg T₀ a 0 (c4Cut 0 0 2 a) (Nat.zero_le _) (d0 a) (d0 a)) *
          uniformSrcVec T₀ d0 := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      dsimp only [gVal, c4Cut] at hR_src ⊢
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at hR_src
      have h0Ne := hNe0 0; have h1Ne := hNe0 1; have h2Ne := hNe0 2
      simp only [c4Cut] at h0Ne h1Ne h2Ne
      field_simp [h0Ne, h1Ne, h2Ne] at hR_src; linarith
    have hMulEq : (uniformSnkVec T₀ d0 *
          (∏ a : Fin 3, uniformArmSeg T₀ a (c4Cut 0 0 2 a) (Fin.last 3)
            (by have := (c4Cut 0 0 2 a).isLt; simp; omega) (d0 a) (d0 a))) *
        ((∏ a : Fin 3, uniformArmSeg T₀ a 0 (c4Cut 0 0 2 a) (Nat.zero_le _) (d0 a) (d0 a)) *
          uniformSrcVec T₀ d0) =
        (uniformSnkVec T₁ d0 *
          (∏ a : Fin 3, uniformArmSeg T₁ a (c4Cut 0 0 2 a) (Fin.last 3)
            (by have := (c4Cut 0 0 2 a).isLt; simp; omega) (d0 a) (d0 a))) *
        ((∏ a : Fin 3, uniformArmSeg T₁ a 0 (c4Cut 0 0 2 a) (Nat.zero_le _) (d0 a) (d0 a)) *
          uniformSrcVec T₁ d0) := by rw [hcR', ← hR_src']
    linarith
  · -- Part (2): Complex `d = 1` invertible separator via `matRepTwin_of_equivariant`!
    rcases c4Cubed_complex_d1_separator with ⟨f₁, f₂, f₃, hU, hSep⟩
    let toGL1 : ℂˣ →* Matrix.GeneralLinearGroup Unit ℂ :=
      { toFun := fun z =>
          { val := Matrix.of fun _ _ => (z : ℂ)
            inv := Matrix.of fun _ _ => (z⁻¹ : ℂ)
            val_inv := by ext i j; simp [Matrix.mul_apply]
            inv_val := by ext i j; simp [Matrix.mul_apply] }
        map_one' := Units.ext (by ext i j; simp)
        map_mul' := fun x y => Units.ext (by ext i j; simp [Matrix.mul_apply]) }
    let hMap : ∀ a : Fin 3, Fin 4 → ℂˣ
      | ⟨0, _⟩, k => f₁ (k.val : ZMod 4)
      | ⟨1, _⟩, k => f₂ (k.val : ZMod 4)
      | ⟨2, _⟩, k => f₃ (k.val : ZMod 4)
    refine matRepTwin_of_equivariant (K := ℂ) (D := fun _ => Unit) (d := 1)
      (fun _ => le_rfl) c4CubedProblem hMap (hIntEmpty hMap) (fun _ => toGL1)
      (fun _ => 1) (fun _ => 1) (fun _ => ((f₁ 0 * f₂ 0 * f₃ 2)⁻¹ : ℂˣ)) (fun _ => 1) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, _, rfl⟩
      funext y
      simp only [multiRectKron, Fintype.sum_unique, Fin.prod_univ_three, mul_one, toGL1,
        MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
      have hVal := congrArg Units.val (hU (a.val : ZMod 4) (b.val : ZMod 4))
      have hAdd : (a.val : ZMod 4) + (b.val : ZMod 4) = (((a.val + b.val) % 4 : ℕ) : ZMod 4) := by
        rw [← Nat.cast_add, ZMod.natCast_mod]
      rw [hAdd] at hVal
      simpa [hMap, c4Cut] using hVal
    · intro t ht
      have htEq : t = c4Cut 0 0 2 := by simpa [c4CubedProblem] using ht
      subst htEq; funext y
      simp [multiRectKronR, Fin.prod_univ_three, toGL1, hMap, c4Cut, mul_assoc]
    · intro hEq
      have h1 : (((f₁ 0 * f₂ 0 * f₃ 2)⁻¹ : ℂˣ) : ℂ) = 1 := by
        simpa [dotProduct] using hEq
      exact hSep (inv_eq_one.mp (Units.ext h1))
  · -- Part (3): Real `d = 2` invertible separator via `c4Cubed_real_d2_integer_witness ℝ`!
    let Jgl : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      { val := rotJ ℝ
        inv := -rotJ ℝ
        val_inv := by rw [Matrix.mul_neg, rotJ_sq, neg_neg]
        inv_val := by rw [Matrix.neg_mul, rotJ_sq, neg_neg] }
    have hJgl4 : Jgl ^ 4 = 1 := Units.ext (rotJ_pow_four ℝ)
    let ρArm : ∀ _ : Fin 3, Multiplicative (ZMod 4) →* Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      fun _ =>
      { toFun := fun g => Jgl ^ (Multiplicative.toAdd g).val
        map_one' := by simp
        map_mul' := fun x y => by
          change Jgl ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
            Jgl ^ (Multiplicative.toAdd x).val * Jgl ^ (Multiplicative.toAdd y).val
          rw [ZMod.val_add, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 4]
          rw [pow_add, pow_mul, hJgl4, one_pow, one_mul] }
    let hMap : ∀ a : Fin 3, Fin 4 → Multiplicative (ZMod 4)
      | ⟨0, _⟩, k => Multiplicative.ofAdd (k.val : ZMod 4)
      | ⟨1, _⟩, k => Multiplicative.ofAdd (k.val : ZMod 4)
      | ⟨2, _⟩, k => Multiplicative.ofAdd (-(k.val : ZMod 4))
    have hW := c4Cubed_real_d2_integer_witness ℝ
    refine matRepTwin_of_equivariant (K := ℝ) (D := fun _ => Fin 2) (d := 2)
      (fun _ => by simp) c4CubedProblem hMap (hIntEmpty hMap) ρArm
      (c4Vre ℝ) (c4Vre ℝ) (c4Vre ℝ) (-c4Vre ℝ) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, _, rfl⟩
      have hAdd : (a.val : ZMod 4) + (b.val : ZMod 4) =
          (((a.val + b.val) % 4 : ℕ) : ZMod 4) := by rw [← Nat.cast_add, ZMod.natCast_mod]
      have hEqMat : (fun k : Fin 3 => (ρArm k (hMap k (c4Cut a b
            ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩ k))).1) =
          (fun k : Fin 3 =>
            match k with
            | ⟨0, _⟩ => rotJ ℝ ^ (a.val : ZMod 4).val
            | ⟨1, _⟩ => rotJ ℝ ^ (b.val : ZMod 4).val
            | ⟨2, _⟩ => rotJ ℝ ^ ((-( (a.val : ZMod 4) + (b.val : ZMod 4) ) : ZMod 4).val)) := by
        funext k; fin_cases k
        · change (Jgl ^ (a.val : ZMod 4).val).1 = _; simp [Jgl]
        · change (Jgl ^ (b.val : ZMod 4).val).1 = _; simp [Jgl]
        · change (Jgl ^ (-(((a.val + b.val) % 4 : ℕ) : ZMod 4)).val).1 = _
          rw [hAdd]; simp [Jgl]
      rw [hEqMat]; exact hW.1 (a.val : ZMod 4) (b.val : ZMod 4)
    · intro t ht
      have htEq : t = c4Cut 0 0 2 := by simpa [c4CubedProblem] using ht
      subst htEq
      have hJ2Inv : ((ρArm 2 (hMap 2 2))⁻¹).1 = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        have hJ2 : ρArm 2 (hMap 2 2) = Jgl ^ 2 := by
          change Jgl ^ (-(2 : ZMod 4)).val = Jgl ^ 2; rw [show (-(2 : ZMod 4)).val = 2 by decide]
        rw [hJ2]
        have hSq : (Jgl ^ 2).1 = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          change (rotJ ℝ) ^ 2 = -1; rw [sq, rotJ_sq]
        have hInvEq : (Jgl ^ 2)⁻¹ = Jgl ^ 2 := inv_eq_of_mul_eq_one_left (Units.ext <| by
          change (Jgl ^ 2).1 * (Jgl ^ 2).1 = 1; rw [hSq]; simp)
        rw [hInvEq, hSq]
      have h0Inv : ((ρArm 0 (hMap 0 0))⁻¹).1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp [hMap, ρArm]
      have h1Inv : ((ρArm 1 (hMap 1 0))⁻¹).1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp [hMap, ρArm]
      funext y; unfold multiRectKronR
      rw [Finset.sum_eq_single y]
      · simp only [Pi.neg_apply, Fin.prod_univ_three, c4Cut, h0Inv, h1Inv, hJ2Inv]
        simp
      · intro i _ hne
        have ⟨a, ha⟩ : ∃ a : Fin 3, i a ≠ y a := by
          by_contra hAll; push Not at hAll; exact hne (funext hAll)
        have hZero : (∏ k : Fin 3, ((ρArm k (hMap k (c4Cut 0 0 2 k)))⁻¹).1 (i k) (y k)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ a)
          fin_cases a
          · change ((ρArm 0 (hMap 0 0))⁻¹).1 (i 0) (y 0) = 0
            rw [h0Inv]; exact Matrix.one_apply_ne ha
          · change ((ρArm 1 (hMap 1 0))⁻¹).1 (i 1) (y 1) = 0
            rw [h1Inv]; exact Matrix.one_apply_ne ha
          · change ((ρArm 2 (hMap 2 2))⁻¹).1 (i 2) (y 2) = 0
            rw [hJ2Inv]; simp only [Matrix.neg_apply, neg_eq_zero]; exact Matrix.one_apply_ne ha
        rw [hZero, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ y) h'
    · rw [hW.2.2.1, hW.2.2.2]; norm_num

end C4CubedRealVsComplex

/-! ==========================================================================
## Part 4 — Theorem 3: Unconditional No-Width-3 Spectral Gap Theorem & Sharp
`d = 4` Witness for `P₁ = {6, 10, 14, 15, 21, 35}`
========================================================================== -/

section NoWidthThreeSpectralGap

/-- Upper-triangularization over an algebraically closed field `K`: every `d × d` matrix `A`
is conjugate via `U : GL (Fin d) K` to an upper-triangular matrix `T` (`∀ i j, j < i → T i j = 0`). -/
theorem exists_upperTriangular_conj {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K),
      ∃ (U : Matrix.GeneralLinearGroup (Fin d) K),
        (U⁻¹.1 * A * U.1).BlockTriangular id
  | 0, _ => ⟨1, fun i => Fin.elim0 i⟩
  | d + 1, A => by
    classical
    have hpDeg : A.charpoly.degree ≠ 0 := fun h0 => by
      have hNat := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hNat; omega
    rcases IsAlgClosed.exists_root A.charpoly hpDeg with ⟨μ, hμ⟩
    have hDet0 : (Matrix.scalar (Fin (d + 1)) μ - A).det = 0 := by
      have hEv : A.charpoly.eval μ = 0 := hμ
      rwa [Matrix.eval_charpoly] at hEv
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hDet0 with ⟨v, hvNe, hvZero⟩
    have hvEig : A.mulVec v = μ • v := by
      have hSub : (Matrix.scalar (Fin (d + 1)) μ).mulVec v - A.mulVec v = 0 := by
        simpa [Matrix.sub_mulVec] using hvZero
      rw [← sub_eq_zero.mp hSub]
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    have hExK : ∃ k : Fin (d + 1), v k ≠ 0 := by
      by_contra hAll; push Not at hAll; exact hvNe (funext hAll)
    rcases hExK with ⟨k, hvk⟩
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 k
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j => if j = 0 then v (σ i) else if i = j then 1 else 0
    have hQLow : Q.BlockTriangular OrderDual.toDual := fun i j hij => by
      have hlt : i < j := hij
      have hj0 : j ≠ 0 := fun h => by subst h; exact (Fin.not_lt_zero i) hlt
      simp [Q, hj0, ne_of_lt hlt]
    have hQDet : Q.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular Q hQLow, Fin.prod_univ_succ]
      have h0 : Q 0 0 = v k := by simp [Q, σ]
      have hRest : (∏ i : Fin d, Q i.succ i.succ) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [Q, Fin.succ_ne_zero]
      rw [h0, hRest, mul_one]; exact hvk
    let Pmat : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Q.submatrix σ id
    have hPDet : Pmat.det ≠ 0 := by
      dsimp only [Pmat]; rw [Matrix.det_permute]
      have hSignNe : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · rw [h1]; simp
        · rw [hm1]; simp
      exact mul_ne_zero hSignNe hQDet
    let P : Matrix.GeneralLinearGroup (Fin (d + 1)) K :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPDet
    have hPCol0 : ∀ i, P.1 i 0 = v i := fun i => by change Q (σ i) 0 = v i; simp [Q, σ]
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := P⁻¹.1 * A * P.1
    have hMCol0 : ∀ i : Fin (d + 1), M i 0 = if i = 0 then μ else 0 := by
      have hPM : ∀ r, (P.1 * M) r 0 = μ * P.1 r 0 := fun r => by
        have h1 : P.1 * M = A * P.1 := by
          dsimp only [M]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
        rw [h1]
        have hMul : (A * P.1) r 0 = A.mulVec v r := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hPCol0]
        rw [hMul, hvEig]; simp [hPCol0]
      have hEqVec : M.mulVec (Pi.single 0 1) = μ • Pi.single 0 1 := by
        have h1 : P.1.mulVec (M.mulVec (Pi.single 0 1)) = P.1.mulVec (μ • Pi.single 0 1) := by
          ext r
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul]
          have hL : (P.1 * M).mulVec (Pi.single 0 1) r = (P.1 * M) r 0 := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          have hR : (μ • P.1.mulVec (Pi.single 0 1)) r = μ * P.1 r 0 := by simp
          rw [hL, hR, hPM r]
        have h2 := congrArg (Matrix.mulVec P⁻¹.1) h1
        simpa [Matrix.mulVec_mulVec] using h2
      intro i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hEqVec i
    let B : Matrix (Fin d) (Fin d) K := M.submatrix Fin.succ Fin.succ
    rcases exists_upperTriangular_conj d B with ⟨R, hR⟩
    let embed (X : Matrix (Fin d) (Fin d) K) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
        (fun i' => Fin.cases 0 (fun j' => X i' j') j) i
    have hEmbedMul : ∀ X Y : Matrix (Fin d) (Fin d) K, embed X * embed Y = embed (X * Y) :=
      fun X Y => by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp [embed, Matrix.mul_apply, Fin.sum_univ_succ]
    have hEmbedOne : embed (1 : Matrix (Fin d) (Fin d) K) = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp [embed, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
    let Rbig : Matrix.GeneralLinearGroup (Fin (d + 1)) K :=
      { val := embed R.1
        inv := embed R⁻¹.1
        val_inv := by rw [hEmbedMul, Units.mul_inv, hEmbedOne]
        inv_val := by rw [hEmbedMul, Units.inv_mul, hEmbedOne] }
    refine ⟨P * Rbig, ?_⟩
    have hConj : (P * Rbig)⁻¹.1 * A * (P * Rbig).1 = Rbig⁻¹.1 * M * Rbig.1 := by
      simp only [mul_inv_rev, Units.val_mul, M, Matrix.mul_assoc]
    rw [hConj]
    intro i j hij
    refine Fin.cases (by intro hj; exact absurd hj (Fin.not_lt_zero j)) (fun i' => ?_) i hij
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro _
      change (embed R⁻¹.1 * M * embed R.1) i'.succ 0 = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, embed, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, mul_zero, zero_mul, add_zero, zero_add, mul_one, Finset.sum_const_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [hMCol0 k.succ]; simp
    · intro hij'
      have hSub : (embed R⁻¹.1 * M * embed R.1) i'.succ j'.succ = (R⁻¹.1 * B * R.1) i' j' := by
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, embed, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, zero_mul, mul_zero, zero_add, B, Matrix.submatrix_apply]
      change (embed R⁻¹.1 * M * embed R.1) i'.succ j'.succ = 0
      rw [hSub]
      exact hR (Fin.succ_lt_succ_iff.mp hij')

private lemma blockTriangular_pow {K : Type*} [CommRing K] {d : ℕ}
    {T : Matrix (Fin d) (Fin d) K} (hT : T.BlockTriangular id) :
    ∀ m : ℕ, (T ^ m).BlockTriangular id ∧ ∀ i : Fin d, (T ^ m) i i = (T i i) ^ m := by
  intro m; induction m with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => by simp⟩
    have hne : i ≠ j := ne_of_gt hij
    simp [hne]
  | succ m ih =>
    rcases ih with ⟨hTm, hDiag⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro k _
      by_cases hik : k < i
      · rw [hTm hik, zero_mul]
      · rw [hT (lt_of_lt_of_le hij (not_lt.mp hik)), mul_zero]
    · rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hDiag i, pow_succ]
      · intro k _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hTm hlt, zero_mul]
        · rw [hT hgt, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ i) h'

private lemma charpoly_of_blockTriangular {K : Type*} [Field K] {d : ℕ}
    {T : Matrix (Fin d) (Fin d) K} (hT : T.BlockTriangular id) :
    T.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (T i i)) := by
  unfold Matrix.charpoly Matrix.charmatrix
  have hTri : (Matrix.scalar (Fin d) Polynomial.X - Polynomial.C.mapMatrix T).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.scalar_apply, hne, hT hij]
  rw [Matrix.det_of_isUpperTriangular hTri]
  exact Finset.prod_congr rfl fun i _ => by simp [Matrix.scalar_apply]

/-- Over an algebraically closed field `K`, every `d × d` matrix `A` has eigenvalues `α : Fin d → K`
computing `(A ^ m).charpoly` and `(A ^ m).trace` for EVERY `m : ℕ`. -/
theorem exists_eigs_charpoly_and_trace_pow {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} (A : Matrix (Fin d) (Fin d) K) :
    ∃ α : Fin d → K, ∀ m : ℕ,
      (A ^ m).charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (α i ^ m)) ∧
      (A ^ m).trace = ∑ i : Fin d, α i ^ m := by
  rcases exists_upperTriangular_conj d A with ⟨U, hT⟩
  let T : Matrix (Fin d) (Fin d) K := U⁻¹.1 * A * U.1
  have hPowConj : ∀ m : ℕ, T ^ m = U⁻¹.1 * (A ^ m) * U.1 := fun m => by
    induction m with
    | zero => simp [T]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]; dsimp only [T]
      calc U⁻¹.1 * A ^ m * U.1 * (U⁻¹.1 * A * U.1)
          = U⁻¹.1 * A ^ m * (U.1 * U⁻¹.1) * A * U.1 := by simp only [Matrix.mul_assoc]
        _ = U⁻¹.1 * (A ^ m * A) * U.1 := by simp [Matrix.mul_assoc]
  refine ⟨fun i => T i i, fun m => ?_⟩
  have hTm := blockTriangular_pow hT m
  constructor
  · have hCh : (T ^ m).charpoly = (A ^ m).charpoly := by
      rw [hPowConj m, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [← hCh, charpoly_of_blockTriangular hTm.1]
    exact Finset.prod_congr rfl fun i _ => by rw [hTm.2 i]
  · have hTr : (T ^ m).trace = (A ^ m).trace := by
      rw [hPowConj m, Matrix.trace_mul_cycle, Units.mul_inv, Matrix.one_mul]
    rw [← hTr, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => hTm.2 i

/-- Newton's identities for `d ≤ 3` in characteristic `0`. -/
lemma prod_X_sub_C_eq_of_power_sums_le_three {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : d ≤ 3) {α β : Fin d → K}
    (hPow : ∀ k : ℕ, 1 ≤ k → k ≤ d → (∑ i : Fin d, α i ^ k) = ∑ i : Fin d, β i ^ k) :
    (∏ i : Fin d, (Polynomial.X - Polynomial.C (α i))) =
    (∏ i : Fin d, (Polynomial.X - Polynomial.C (β i))) := by
  match d with
  | 0 => simp
  | 1 =>
    have h1 : α 0 = β 0 := by simpa using hPow 1 le_rfl le_rfl
    simp [h1]
  | 2 =>
    have h1 : α 0 + α 1 = β 0 + β 1 := by simpa [Fin.sum_univ_two] using hPow 1 (by decide) (by decide)
    have h2 : α 0 ^ 2 + α 1 ^ 2 = β 0 ^ 2 + β 1 ^ 2 := by simpa [Fin.sum_univ_two] using hPow 2 (by decide) (by decide)
    have he2 : α 0 * α 1 = β 0 * β 1 := mul_left_cancel₀ two_ne_zero <| by
      calc (2 : K) * (α 0 * α 1) = (α 0 + α 1) ^ 2 - (α 0 ^ 2 + α 1 ^ 2) := by ring
        _ = (β 0 + β 1) ^ 2 - (β 0 ^ 2 + β 1 ^ 2) := by rw [h1, h2]
        _ = (2 : K) * (β 0 * β 1) := by ring
    simp only [Fin.prod_univ_two]
    calc (Polynomial.X - Polynomial.C (α 0)) * (Polynomial.X - Polynomial.C (α 1))
        = Polynomial.X ^ 2 - Polynomial.C (α 0 + α 1) * Polynomial.X + Polynomial.C (α 0 * α 1) := by simp only [map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 - Polynomial.C (β 0 + β 1) * Polynomial.X + Polynomial.C (β 0 * β 1) := by rw [h1, he2]
      _ = (Polynomial.X - Polynomial.C (β 0)) * (Polynomial.X - Polynomial.C (β 1)) := by simp only [map_add, map_mul]; ring
  | 3 =>
    have h1 : α 0 + α 1 + α 2 = β 0 + β 1 + β 2 := by simpa [Fin.sum_univ_three] using hPow 1 (by decide) (by decide)
    have h2 : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2 := by simpa [Fin.sum_univ_three] using hPow 2 (by decide) (by decide)
    have h3 : α 0 ^ 3 + α 1 ^ 3 + α 2 ^ 3 = β 0 ^ 3 + β 1 ^ 3 + β 2 ^ 3 := by simpa [Fin.sum_univ_three] using hPow 3 (by decide) (by decide)
    have he2 : α 0 * α 1 + α 0 * α 2 + α 1 * α 2 = β 0 * β 1 + β 0 * β 2 + β 1 * β 2 :=
      mul_left_cancel₀ two_ne_zero <| by
        calc (2 : K) * (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) = (α 0 + α 1 + α 2) ^ 2 - (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) := by ring
          _ = (β 0 + β 1 + β 2) ^ 2 - (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) := by rw [h1, h2]
          _ = (2 : K) * (β 0 * β 1 + β 0 * β 2 + β 1 * β 2) := by ring
    have he3 : α 0 * α 1 * α 2 = β 0 * β 1 * β 2 :=
      mul_left_cancel₀ (by norm_num : (6 : K) ≠ 0) <| by
        calc (6 : K) * (α 0 * α 1 * α 2) = (α 0 + α 1 + α 2) ^ 3 - 3 * (α 0 + α 1 + α 2) * (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) + 2 * (α 0 ^ 3 + α 1 ^ 3 + α 2 ^ 3) := by ring
          _ = (β 0 + β 1 + β 2) ^ 3 - 3 * (β 0 + β 1 + β 2) * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) + 2 * (β 0 ^ 3 + β 1 ^ 3 + β 2 ^ 3) := by rw [h1, h2, h3]
          _ = (6 : K) * (β 0 * β 1 * β 2) := by ring
    simp only [Fin.prod_univ_three]
    calc (Polynomial.X - Polynomial.C (α 0)) * (Polynomial.X - Polynomial.C (α 1)) * (Polynomial.X - Polynomial.C (α 2))
        = Polynomial.X ^ 3 - Polynomial.C (α 0 + α 1 + α 2) * Polynomial.X ^ 2 + Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * Polynomial.X - Polynomial.C (α 0 * α 1 * α 2) := by simp only [map_add, map_mul]; ring
      _ = Polynomial.X ^ 3 - Polynomial.C (β 0 + β 1 + β 2) * Polynomial.X ^ 2 + Polynomial.C (β 0 * β 1 + β 0 * β 2 + β 1 * β 2) * Polynomial.X - Polynomial.C (β 0 * β 1 * β 2) := by rw [h1, he2, he3]
      _ = (Polynomial.X - Polynomial.C (β 0)) * (Polynomial.X - Polynomial.C (β 1)) * (Polynomial.X - Polynomial.C (β 2)) := by simp only [map_add, map_mul]; ring
  | d + 4 => omega

lemma multiset_eq_of_prod_X_sub_C_eq {K : Type*} [Field K] {d : ℕ} {x y : Fin d → K}
    (hEq : (∏ i : Fin d, (Polynomial.X - Polynomial.C (x i))) =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (y i))) :
    (Finset.univ.val.map x : Multiset K) = Finset.univ.val.map y := by
  have hRoots := congrArg Polynomial.roots hEq
  have hR : ∀ z : Fin d → K,
      (∏ i : Fin d, (Polynomial.X - Polynomial.C (z i))).roots = Finset.univ.val.map z := fun z => by
    have hP : (∏ i : Fin d, (Polynomial.X - Polynomial.C (z i))) =
        ((Finset.univ.val.map z).map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]; rfl
    rw [hP]; exact Polynomial.roots_multiset_prod_X_sub_C _
  rwa [hR x, hR y] at hRoots

lemma exists_perm_of_multiset_map_eq {α : Type*} :
    ∀ {d : ℕ} {x y : Fin d → α},
      (Finset.univ.val.map x : Multiset α) = Finset.univ.val.map y →
      ∃ σ : Equiv.Perm (Fin d), ∀ i, x i = y (σ i)
  | 0, _, _, _ => ⟨1, fun i => Fin.elim0 i⟩
  | d + 1, x, y, hEq => by
    classical
    have hMem0 : x 0 ∈ (Finset.univ.val.map y : Multiset α) := by
      rw [← hEq]; exact Multiset.mem_map.mpr ⟨0, Finset.mem_univ (0 : Fin (d + 1)), rfl⟩
    rcases Multiset.mem_map.mp hMem0 with ⟨j0, _, hj0⟩
    let sw : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 j0
    let y' : Fin (d + 1) → α := fun i => y (sw i)
    have hSwapMap : (Finset.univ.val.map y' : Multiset α) = Finset.univ.val.map y := by
      have hUniv : (Finset.univ.val.map sw : Multiset (Fin (d + 1))) = Finset.univ.val :=
        congrArg Finset.val (Finset.map_univ_equiv sw)
      calc (Finset.univ.val.map y' : Multiset α) = (Finset.univ.val.map sw).map y := by
            rw [Multiset.map_map]; rfl
        _ = Finset.univ.val.map y := by rw [hUniv]
    have hEq' : (Finset.univ.val.map x : Multiset α) = Finset.univ.val.map y' :=
      hEq.trans hSwapMap.symm
    have hSplit : ∀ f : Fin (d + 1) → α,
        (Finset.univ.val.map f : Multiset α) =
          f 0 ::ₘ (Finset.univ.val.map (fun i : Fin d => f i.succ)) := fun f => by
      have hU : (Finset.univ : Finset (Fin (d + 1))) =
          insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective d⟩) := by
        ext k; refine Fin.cases ?_ (fun k' => ?_) k <;> simp
      rw [hU, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
        Multiset.map_map]; rfl
    rw [hSplit x, hSplit y'] at hEq'
    have hy0 : y' 0 = x 0 := by simp [y', sw, hj0]
    rw [hy0] at hEq'
    rcases exists_perm_of_multiset_map_eq ((Multiset.cons_inj_right (x 0)).mp hEq') with ⟨τ, hτ⟩
    let τBig : Equiv.Perm (Fin (d + 1)) :=
      { toFun := Fin.cases 0 (fun i => (τ i).succ)
        invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
        left_inv := fun i => Fin.cases rfl (fun k => by simp) i
        right_inv := fun i => Fin.cases rfl (fun k => by simp) i }
    refine ⟨τBig.trans sw, fun i => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [τBig, sw, hj0]
    · simpa [τBig, y'] using hτ k

/-- A finite set `P : Finset ℕ+` has a width-1 divisor (`gcd(P) > 1`). -/
def HasWidth1Partition (P : Finset ℕ+) : Prop :=
  ∃ g : ℕ, 2 ≤ g ∧ ∀ p ∈ P, g ∣ (p : ℕ)

/-- A finite set `P : Finset ℕ+` admits a 2-partition `P ⊆ P₁ ∪ P₂` with `gcd(P₁) > 1` and `gcd(P₂) > 1`. -/
def HasWidth2Partition (P : Finset ℕ+) : Prop :=
  ∃ P₁ P₂ : Finset ℕ+, P ⊆ P₁ ∪ P₂ ∧
    (∃ g₁ : ℕ, 2 ≤ g₁ ∧ ∀ p ∈ P₁, g₁ ∣ (p : ℕ)) ∧
    (∃ g₂ : ℕ, 2 ≤ g₂ ∧ ∀ p ∈ P₂, g₂ ∣ (p : ℕ))

lemma hasWidth1_implies_hasWidth2 {P : Finset ℕ+} (h : HasWidth1Partition P) :
    HasWidth2Partition P :=
  ⟨P, ∅, by simp, h, ⟨2, le_rfl, by simp⟩⟩

/-- Positive `d = 2` construction: if `HasWidth2Partition P`, then diagonal `2 × 2` matrices
separate `P` over any `[Field K] [CharZero K] [IsAlgClosed K]`. -/
theorem exists_mat_sep_dim2_of_width2 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P : Finset ℕ+} (h2 : HasWidth2Partition P) :
    ∃ X0 X1 : Matrix (Fin 2) (Fin 2) K,
      (∀ p ∈ P, ∃ U : Matrix.GeneralLinearGroup (Fin 2) K,
        U.1 * (X0 ^ (p : ℕ)) * U⁻¹.1 = X1 ^ (p : ℕ)) ∧
      X0.trace ≠ X1.trace := by
  rcases h2 with ⟨P₁, P₂, hSub, ⟨g₁, hg₁, hDvd₁⟩, ⟨g₂, hg₂, hDvd₂⟩⟩
  rcases exists_nontrivial_root_of_unity (K := K) hg₁ with ⟨ζ₁, hζ₁Pow, hζ₁Ne⟩
  rcases exists_nontrivial_root_of_unity (K := K) hg₂ with ⟨ζ₂, hζ₂Pow, hζ₂Ne⟩
  let X0 : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![1, (ζ₁ : K) * (ζ₂ : K)]
  let X1 : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![(ζ₁ : K), (ζ₂ : K)]
  let S : Matrix.GeneralLinearGroup (Fin 2) K :=
    { val := !![0, 1; 1, 0]
      inv := !![0, 1; 1, 0]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
  refine ⟨X0, X1, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp (hSub hp) with hp₁ | hp₂
    · rcases hDvd₁ p hp₁ with ⟨k, hk⟩
      have h1 : (ζ₁ : K) ^ (p : ℕ) = 1 := by
        rw [hk, pow_mul, ← Units.val_pow_eq_pow_val, hζ₁Pow]; simp
      refine ⟨1, ?_⟩
      simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one, X0, X1, Matrix.diagonal_pow]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_pow, h1]
    · rcases hDvd₂ p hp₂ with ⟨k, hk⟩
      have h2 : (ζ₂ : K) ^ (p : ℕ) = 1 := by
        rw [hk, pow_mul, ← Units.val_pow_eq_pow_val, hζ₂Pow]; simp
      refine ⟨S, ?_⟩
      have hSInv : S⁻¹.1 = !![(0 : K), 1; 1, 0] := rfl
      simp only [X0, X1, Matrix.diagonal_pow, hSInv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_pow, h2]
  · intro hTr
    have hDiff : X0.trace - X1.trace = (1 - (ζ₁ : K)) * (1 - (ζ₂ : K)) := by
      simp [X0, X1, Matrix.trace, Fin.sum_univ_two]; ring
    rw [hTr, sub_self] at hDiff
    exact mul_ne_zero (sub_ne_zero.mpr (fun h => hζ₁Ne (Units.ext h.symm)))
      (sub_ne_zero.mpr (fun h => hζ₂Ne (Units.ext h.symm))) hDiff.symm

private lemma no_width1_eig_sep {K : Type*} [Field K] {P : Finset ℕ+}
    (hNo2 : ¬ HasWidth2Partition P) {α β : Fin 1 → K}
    (hMatch : ∀ p ∈ P,
      (Finset.univ.val.map (fun i => α i ^ (p : ℕ)) : Multiset K) =
      Finset.univ.val.map (fun i => β i ^ (p : ℕ))) :
    (∑ i : Fin 1, α i) = ∑ i : Fin 1, β i := by
  by_contra hNe
  have hPne : P.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    exact hNo2 (hasWidth1_implies_hasWidth2 ⟨2, le_rfl, by simp [hEmp]⟩)
  rcases hPne with ⟨p₀, hp₀⟩
  have hPowEq : ∀ p ∈ P, α 0 ^ (p : ℕ) = β 0 ^ (p : ℕ) := fun p hp => by
    have hm := hMatch p hp
    have hU : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
    rw [hU] at hm; simpa using hm
  have hNe0 : α 0 ≠ β 0 := by simpa using hNe
  have hα0 : α 0 ≠ 0 := fun h0 => by
    have hbp := hPowEq p₀ hp₀; rw [h0, zero_pow (PNat.ne_zero p₀)] at hbp
    exact hNe0 (h0.trans (eq_zero_of_pow_eq_zero hbp.symm).symm)
  have hβ0 : β 0 ≠ 0 := fun h0 => by
    have hbp := hPowEq p₀ hp₀; rw [h0, zero_pow (PNat.ne_zero p₀)] at hbp
    exact hNe0 ((eq_zero_of_pow_eq_zero hbp).trans h0.symm)
  let r : Kˣ := Units.mk0 (α 0) hα0 * (Units.mk0 (β 0) hβ0)⁻¹
  have hrNe : r ≠ 1 := fun h1 => by
    have hv : α 0 * (β 0)⁻¹ = 1 := by simpa [r] using congrArg Units.val h1
    exact hNe0 (by calc α 0 = (α 0 * (β 0)⁻¹) * β 0 := by field_simp [hβ0]
      _ = β 0 := by rw [hv, one_mul])
  have hrPow : ∀ p ∈ P, r ^ (p : ℕ) = 1 := fun p hp => Units.ext <| by
    simp only [r, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, Units.val_one, mul_pow, inv_pow, hPowEq p hp]
    exact mul_inv_cancel₀ (pow_ne_zero _ hβ0)
  have hOrdPos : 0 < orderOf r := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨(p₀ : ℕ), p₀.pos, hrPow p₀ hp₀⟩)
  have hOrdGe2 : 2 ≤ orderOf r := by
    by_contra hlt; exact hrNe (orderOf_eq_one_iff.mp (by omega))
  exact hNo2 (hasWidth1_implies_hasWidth2
    ⟨orderOf r, hOrdGe2, fun p hp => orderOf_dvd_of_pow_eq_one (hrPow p hp)⟩)

private lemma fin_multiset_split {α : Type*} {n : ℕ} (c : Fin (n + 1)) (f : Fin (n + 1) → α) :
    (Finset.univ.val.map f : Multiset α) =
      f c ::ₘ (Finset.univ.val.map (fun k : Fin n => f (c.succAbove k))) := by
  have hU : (Finset.univ : Finset (Fin (n + 1))) =
      insert c (Finset.univ.map ⟨c.succAbove, Fin.succAbove_right_injective⟩) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, true_iff]
    by_cases hxc : x = c
    · exact Or.inl hxc
    · exact Or.inr (Fin.exists_succAbove_eq hxc)
  have hNotMem : c ∉ Finset.univ.map ⟨c.succAbove, Fin.succAbove_right_injective⟩ := by
    simp [Fin.succAbove_ne]
  rw [hU, Finset.insert_val_of_notMem hNotMem, Multiset.map_cons, Finset.map_val, Multiset.map_map]
  rfl

private lemma no_width2_eig_sep {K : Type*} [Field K] {P : Finset ℕ+}
    (hNo2 : ¬ HasWidth2Partition P) {α β : Fin 2 → K}
    (hMatch : ∀ p ∈ P,
      (Finset.univ.val.map (fun i => α i ^ (p : ℕ)) : Multiset K) =
      Finset.univ.val.map (fun i => β i ^ (p : ℕ))) :
    (∑ i : Fin 2, α i) = ∑ i : Fin 2, β i := by
  classical
  by_contra hNe
  have hPne : P.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    exact hNo2 (hasWidth1_implies_hasWidth2 ⟨2, le_rfl, by simp [hEmp]⟩)
  rcases hPne with ⟨p₀, hp₀⟩
  by_cases hCommon : ∃ i₀ j₀ : Fin 2, α i₀ = β j₀
  · rcases hCommon with ⟨i₀, j₀, hEq⟩
    have hCancel : ∀ p ∈ P,
        (Finset.univ.val.map (fun k : Fin 1 => α (i₀.succAbove k) ^ (p : ℕ)) : Multiset K) =
        Finset.univ.val.map (fun k : Fin 1 => β (j₀.succAbove k) ^ (p : ℕ)) := fun p hp => by
      have hm := hMatch p hp
      rw [fin_multiset_split i₀ (fun i => α i ^ (p : ℕ)),
        fin_multiset_split j₀ (fun j => β j ^ (p : ℕ)), hEq] at hm
      exact (Multiset.cons_inj_right _).mp hm
    have hSum1 := no_width1_eig_sep hNo2 hCancel
    rw [Fin.sum_univ_succAbove α i₀, Fin.sum_univ_succAbove β j₀, hEq, hSum1] at hNe
    exact hNe rfl
  · push Not at hCommon
    have hαNe0 : ∀ i : Fin 2, α i ≠ 0 := fun i h0 => by
      rcases exists_perm_of_multiset_map_eq (hMatch p₀ hp₀) with ⟨σ, hσ⟩
      have hEq0 := hσ i; rw [h0, zero_pow (PNat.ne_zero p₀)] at hEq0
      exact hCommon i (σ i) (h0.trans (eq_zero_of_pow_eq_zero hEq0.symm).symm)
    have hβNe0 : ∀ j : Fin 2, β j ≠ 0 := fun j h0 => by
      rcases exists_perm_of_multiset_map_eq (hMatch p₀ hp₀) with ⟨σ, hσ⟩
      have hEq0 := hσ (σ.symm j); simp only [Equiv.apply_symm_apply] at hEq0
      rw [h0, zero_pow (PNat.ne_zero p₀)] at hEq0
      exact hCommon (σ.symm j) j ((eq_zero_of_pow_eq_zero hEq0).trans h0.symm)
    let P₁ : Finset ℕ+ := P.filter (fun p => α 0 ^ (p : ℕ) = β 0 ^ (p : ℕ))
    let P₂ : Finset ℕ+ := P.filter (fun p => α 0 ^ (p : ℕ) = β 1 ^ (p : ℕ))
    have hCov : P ⊆ P₁ ∪ P₂ := fun p hp => by
      rcases exists_perm_of_multiset_map_eq (hMatch p hp) with ⟨σ, hσ⟩
      have h0 := hσ 0
      rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with hZ | hO
      · have hZ' : σ 0 = 0 := Fin.ext hZ
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, by simpa [hZ'] using h0⟩)
      · have hO' : σ 0 = 1 := Fin.ext hO
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by simpa [hO'] using h0⟩)
    have hDiv : ∀ (j : Fin 2) (S : Finset ℕ+),
        (∀ p ∈ S, α 0 ^ (p : ℕ) = β j ^ (p : ℕ)) →
        ∃ g : ℕ, 2 ≤ g ∧ ∀ p ∈ S, g ∣ (p : ℕ) := fun j S hS => by
      by_cases hEmp : S = ∅
      · exact ⟨2, le_rfl, by simp [hEmp]⟩
      · rcases Finset.nonempty_iff_ne_empty.mpr hEmp with ⟨ps, hps⟩
        let r : Kˣ := Units.mk0 (α 0) (hαNe0 0) * (Units.mk0 (β j) (hβNe0 j))⁻¹
        have hrNe : r ≠ 1 := fun h1 => by
          have hv : α 0 * (β j)⁻¹ = 1 := by simpa [r] using congrArg Units.val h1
          exact hCommon 0 j (by calc α 0 = (α 0 * (β j)⁻¹) * β j := by field_simp [hβNe0 j]
            _ = β j := by rw [hv, one_mul])
        have hrPow : ∀ p ∈ S, r ^ (p : ℕ) = 1 := fun p hp => Units.ext <| by
          simp only [r, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_mk0, Units.val_one, mul_pow, inv_pow, hS p hp]
          exact mul_inv_cancel₀ (pow_ne_zero _ (hβNe0 j))
        have hOrdPos : 0 < orderOf r := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨(ps : ℕ), ps.pos, hrPow ps hps⟩)
        have hOrdGe2 : 2 ≤ orderOf r := by
          by_contra hlt; exact hrNe (orderOf_eq_one_iff.mp (by omega))
        exact ⟨orderOf r, hOrdGe2, fun p hp => orderOf_dvd_of_pow_eq_one (hrPow p hp)⟩
    exact hNo2 ⟨P₁, P₂, hCov,
      hDiv 0 P₁ (fun p hp => (Finset.mem_filter.mp hp).2),
      hDiv 1 P₂ (fun p hp => (Finset.mem_filter.mp hp).2)⟩

/-- Helper for `no_width3_eig_sep`: given 3 buckets covering `P` with orders `m 0, m 1, m 2 ≥ 2`,
absence of a `d ≤ 2` partition forces pairwise coprimality of `m k₁, m k₂` for `k₁ ≠ k₂`. -/
private lemma fin3_buckets_coprime {P : Finset ℕ+} (hNo2 : ¬ HasWidth2Partition P)
    (bucket : ℕ+ → Fin 3) (ord : Fin 3 → ℕ)
    (hOrdGe2 : ∀ k, 2 ≤ ord k) (hDvd : ∀ p ∈ P, ord (bucket p) ∣ (p : ℕ))
    {k₁ k₂ : Fin 3} (hne : k₁ ≠ k₂) : Nat.Coprime (ord k₁) (ord k₂) := by
  classical
  by_contra hNotCop
  have hGcdPos : 0 < Nat.gcd (ord k₁) (ord k₂) :=
    Nat.gcd_pos_of_pos_left _ (by have := hOrdGe2 k₁; omega)
  have hGcdGe2 : 2 ≤ Nat.gcd (ord k₁) (ord k₂) := by
    have hNe1 : Nat.gcd (ord k₁) (ord k₂) ≠ 1 := hNotCop; omega
  let k₃ : Fin 3 := ⟨3 - k₁.val - k₂.val, by omega⟩
  have hk3 : ∀ k : Fin 3, k = k₁ ∨ k = k₂ ∨ k = k₃ := fun k => by
    have h1 := k₁.isLt; have h2 := k₂.isLt; have h3 := k.isLt
    have hneVal : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    by_cases e1 : k = k₁
    · exact Or.inl e1
    · by_cases e2 : k = k₂
      · exact Or.inr (Or.inl e2)
      · right; right; exact Fin.ext (by
          have ne1 : k.val ≠ k₁.val := fun h => e1 (Fin.ext h)
          have ne2 : k.val ≠ k₂.val := fun h => e2 (Fin.ext h)
          dsimp only [k₃]; omega)
  let P₁ : Finset ℕ+ := P.filter (fun p => bucket p = k₁ ∨ bucket p = k₂)
  let P₂ : Finset ℕ+ := P.filter (fun p => bucket p = k₃)
  have hCov : P ⊆ P₁ ∪ P₂ := fun p hp => by
    rcases hk3 (bucket p) with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, Or.inl h1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, Or.inr h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h3⟩)
  exact hNo2 ⟨P₁, P₂, hCov,
    ⟨Nat.gcd (ord k₁) (ord k₂), hGcdGe2, fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpP, h1 | h2⟩
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (h1 ▸ hDvd p hpP)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (h2 ▸ hDvd p hpP)⟩,
    ⟨ord k₃, hOrdGe2 k₃, fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpP, h3⟩
      exact h3 ▸ hDvd p hpP⟩⟩

/-- **Core 10-line $3 \times 3$ Order-Matrix 4-Cycle Proof (`d = 3`):**
If `¬ HasWidth2Partition P`, then NO `d = 3` eigenvalue pair `(α, β)` separates `P`. -/
private lemma no_width3_eig_sep {K : Type*} [Field K] {P : Finset ℕ+}
    (hNo2 : ¬ HasWidth2Partition P) {α β : Fin 3 → K}
    (hMatch : ∀ p ∈ P,
      (Finset.univ.val.map (fun i => α i ^ (p : ℕ)) : Multiset K) =
      Finset.univ.val.map (fun i => β i ^ (p : ℕ))) :
    (∑ i : Fin 3, α i) = ∑ i : Fin 3, β i := by
  classical
  by_contra hNe
  have hPne : P.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    exact hNo2 (hasWidth1_implies_hasWidth2 ⟨2, le_rfl, by simp [hEmp]⟩)
  rcases hPne with ⟨p₀, hp₀⟩
  by_cases hCommon : ∃ i₀ j₀ : Fin 3, α i₀ = β j₀
  · rcases hCommon with ⟨i₀, j₀, hEq⟩
    have hCancel : ∀ p ∈ P,
        (Finset.univ.val.map (fun k : Fin 2 => α (i₀.succAbove k) ^ (p : ℕ)) : Multiset K) =
        Finset.univ.val.map (fun k : Fin 2 => β (j₀.succAbove k) ^ (p : ℕ)) := fun p hp => by
      have hm := hMatch p hp
      rw [fin_multiset_split i₀ (fun i => α i ^ (p : ℕ)),
        fin_multiset_split j₀ (fun j => β j ^ (p : ℕ)), hEq] at hm
      exact (Multiset.cons_inj_right _).mp hm
    have hSum2 := no_width2_eig_sep hNo2 hCancel
    rw [Fin.sum_univ_succAbove α i₀, Fin.sum_univ_succAbove β j₀, hEq, hSum2] at hNe
    exact hNe rfl
  · push Not at hCommon
    have hαNe0 : ∀ i : Fin 3, α i ≠ 0 := fun i h0 => by
      rcases exists_perm_of_multiset_map_eq (hMatch p₀ hp₀) with ⟨σ, hσ⟩
      have hEq0 := hσ i; rw [h0, zero_pow (PNat.ne_zero p₀)] at hEq0
      exact hCommon i (σ i) (h0.trans (eq_zero_of_pow_eq_zero hEq0.symm).symm)
    have hβNe0 : ∀ j : Fin 3, β j ≠ 0 := fun j h0 => by
      rcases exists_perm_of_multiset_map_eq (hMatch p₀ hp₀) with ⟨σ, hσ⟩
      have hEq0 := hσ (σ.symm j); simp only [Equiv.apply_symm_apply] at hEq0
      rw [h0, zero_pow (PNat.ne_zero p₀)] at hEq0
      exact hCommon (σ.symm j) j ((eq_zero_of_pow_eq_zero hEq0).trans h0.symm)
    let r (i j : Fin 3) : Kˣ := Units.mk0 (α i) (hαNe0 i) * (Units.mk0 (β j) (hβNe0 j))⁻¹
    have hrNe1 : ∀ i j : Fin 3, r i j ≠ 1 := fun i j h1 => by
      have hv : α i * (β j)⁻¹ = 1 := by simpa [r] using congrArg Units.val h1
      exact hCommon i j (by calc α i = (α i * (β j)⁻¹) * β j := by field_simp [hβNe0 j]
        _ = β j := by rw [hv, one_mul])
    let m (i j : Fin 3) : ℕ := orderOf (r i j)
    have hExPerm : ∀ p : ℕ+, p ∈ P → ∃ σ : Equiv.Perm (Fin 3), ∀ i, r i (σ i) ^ (p : ℕ) = 1 :=
      fun p hp => by
      rcases exists_perm_of_multiset_map_eq (hMatch p hp) with ⟨σ, hσ⟩
      refine ⟨σ, fun i => Units.ext ?_⟩
      simp only [r, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0, Units.val_one, mul_pow, inv_pow, hσ i]
      exact mul_inv_cancel₀ (pow_ne_zero _ (hβNe0 (σ i)))
    let σ (p : ℕ+) : Equiv.Perm (Fin 3) := if hp : p ∈ P then (hExPerm p hp).choose else 1
    have hσSpec : ∀ p ∈ P, ∀ i : Fin 3, r i (σ p i) ^ (p : ℕ) = 1 := fun p hp i => by
      simp only [σ, hp, ↓reduceDIte]; exact (hExPerm p hp).choose_spec i
    have hDivEntry : ∀ (i j : Fin 3) (S : Finset ℕ+),
        (∀ p ∈ S, r i j ^ (p : ℕ) = 1) → ∃ g : ℕ, 2 ≤ g ∧ ∀ p ∈ S, g ∣ (p : ℕ) := fun i j S hS => by
      by_cases hEmp : S = ∅
      · exact ⟨2, le_rfl, by simp [hEmp]⟩
      · rcases Finset.nonempty_iff_ne_empty.mpr hEmp with ⟨ps, hps⟩
        have hOrdPos : 0 < m i j := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨(ps : ℕ), ps.pos, hS ps hps⟩)
        have hOrdGe2 : 2 ≤ m i j := by
          have hne1 : m i j ≠ 1 := fun h1 => hrNe1 i j (orderOf_eq_one_iff.mp h1)
          omega
        exact ⟨m i j, hOrdGe2, fun p hp => orderOf_dvd_of_pow_eq_one (hS p hp)⟩
    have hmGe2 : ∀ i j : Fin 3, 2 ≤ m i j := fun i j => by
      let S (k : Fin 3) : Finset ℕ+ := P.filter (fun p => σ p i = k)
      have hSne : (S j).Nonempty := by
        by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        let k₁ : Fin 3 := j.succAbove 0; let k₂ : Fin 3 := j.succAbove 1
        have hCov : P ⊆ S k₁ ∪ S k₂ := fun p hp => by
          have hne : σ p i ≠ j := fun hEq => by
            have hm : p ∈ S j := Finset.mem_filter.mpr ⟨hp, hEq⟩; simp [hEmp] at hm
          rcases Fin.exists_succAbove_eq hne with ⟨idx, hidx⟩
          fin_cases idx
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hidx.symm⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hidx.symm⟩)
        exact hNo2 ⟨S k₁, S k₂, hCov,
          hDivEntry i k₁ (S k₁) (fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpP, hEq⟩; simpa [hEq] using hσSpec p hpP i),
          hDivEntry i k₂ (S k₂) (fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpP, hEq⟩; simpa [hEq] using hσSpec p hpP i)⟩
      rcases hSne with ⟨ps, hps⟩
      rcases Finset.mem_filter.mp hps with ⟨hpP, hEq⟩
      have hOrdPos : 0 < m i j := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨(ps : ℕ), ps.pos, by simpa [hEq] using hσSpec ps hpP i⟩)
      have hne1 : m i j ≠ 1 := fun h1 => hrNe1 i j (orderOf_eq_one_iff.mp h1)
      omega
    have hRowCoprime : ∀ (i j₁ j₂ : Fin 3), j₁ ≠ j₂ → Nat.Coprime (m i j₁) (m i j₂) :=
      fun i _ _ hne => fin3_buckets_coprime hNo2 (fun p => σ p i) (m i) (hmGe2 i)
        (fun p hp => orderOf_dvd_of_pow_eq_one (hσSpec p hp i)) hne
    have hColCoprime : ∀ (j i₁ i₂ : Fin 3), i₁ ≠ i₂ → Nat.Coprime (m i₁ j) (m i₂ j) :=
      fun j _ _ hne => fin3_buckets_coprime hNo2 (fun p => (σ p).symm j) (fun i => m i j)
        (fun i => hmGe2 i j)
        (fun p hp => orderOf_dvd_of_pow_eq_one (by simpa using hσSpec p hp ((σ p).symm j))) hne
    -- The 10-line 4-cycle prime-order contradiction!
    rcases Nat.exists_prime_and_dvd (show m 0 0 ≠ 1 by have := hmGe2 0 0; omega) with ⟨q, hqPrime, hq00⟩
    have hNotDvd : ∀ {a : ℕ}, Nat.Coprime (m 0 0) a → ¬ q ∣ a := fun hCop hqa =>
      hqPrime.not_dvd_one (hCop.gcd_eq_one ▸ Nat.dvd_gcd hq00 hqa)
    have hNot01 : ¬ q ∣ m 0 1 := hNotDvd (hRowCoprime 0 0 1 (by decide))
    have hNot02 : ¬ q ∣ m 0 2 := hNotDvd (hRowCoprime 0 0 2 (by decide))
    have hNot10 : ¬ q ∣ m 1 0 := hNotDvd (hColCoprime 0 0 1 (by decide))
    have hFourCycleDvd : ∀ j : Fin 3, m 0 0 ∣ m 0 j * m 1 0 * m 1 j := fun j => by
      have hId : r 0 0 * r 1 j = r 0 j * r 1 0 := Units.ext <| by
        dsimp only [r]; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; ring
      let L : ℕ := m 0 j * m 1 0 * m 1 j
      have hPowEq := congrArg (· ^ L) hId
      simp only [mul_pow] at hPowEq
      have h0j : r 0 j ^ L = 1 := by
        dsimp only [L]; rw [mul_assoc, pow_mul, pow_orderOf_eq_one, one_pow]
      have h10 : r 1 0 ^ L = 1 := by
        rw [show L = m 1 0 * (m 0 j * m 1 j) by dsimp only [L]; ring,
          pow_mul, pow_orderOf_eq_one, one_pow]
      have h1j : r 1 j ^ L = 1 := by
        rw [show L = m 1 j * (m 0 j * m 1 0) by dsimp only [L]; ring,
          pow_mul, pow_orderOf_eq_one, one_pow]
      rw [h0j, h10, h1j, mul_one, mul_one] at hPowEq
      exact orderOf_dvd_of_pow_eq_one hPowEq
    have hq11 : q ∣ m 1 1 := by
      rcases hqPrime.dvd_mul.mp (dvd_trans hq00 (hFourCycleDvd 1)) with h1 | h2
      · rcases hqPrime.dvd_mul.mp h1 with ha | hb
        · exact absurd ha hNot01
        · exact absurd hb hNot10
      · exact h2
    have hq12 : q ∣ m 1 2 := by
      rcases hqPrime.dvd_mul.mp (dvd_trans hq00 (hFourCycleDvd 2)) with h1 | h2
      · rcases hqPrime.dvd_mul.mp h1 with ha | hb
        · exact absurd ha hNot02
        · exact absurd hb hNot10
      · exact h2
    exact hqPrime.not_dvd_one
      ((hRowCoprime 1 1 2 (by decide)).gcd_eq_one ▸ Nat.dvd_gcd hq11 hq12)

/-- **Theorem 3.1A (Unconditional No-Width-3 Spectral Gap — Characteristic Polynomial Form):** -/
theorem no_width3_spectral_gap_charpoly {K : Type*} [Field K] [IsAlgClosed K]
    {P : Finset ℕ+} (hNo2 : ¬ HasWidth2Partition P)
    {d : ℕ} (hd : d ≤ 3) (X0 X1 : Matrix (Fin d) (Fin d) K)
    (hChar : ∀ p ∈ P, (X0 ^ (p : ℕ)).charpoly = (X1 ^ (p : ℕ)).charpoly) :
    X0.trace = X1.trace := by
  rcases exists_eigs_charpoly_and_trace_pow X0 with ⟨α, hα⟩
  rcases exists_eigs_charpoly_and_trace_pow X1 with ⟨β, hβ⟩
  have hMatch : ∀ p ∈ P,
      (Finset.univ.val.map (fun i => α i ^ (p : ℕ)) : Multiset K) =
      Finset.univ.val.map (fun i => β i ^ (p : ℕ)) := fun p hp => by
    have hEq := hChar p hp
    rw [(hα (p : ℕ)).1, (hβ (p : ℕ)).1] at hEq
    exact multiset_eq_of_prod_X_sub_C_eq hEq
  rw [show X0.trace = ∑ i : Fin d, α i by simpa using (hα 1).2,
    show X1.trace = ∑ i : Fin d, β i by simpa using (hβ 1).2]
  match d with
  | 0 => simp
  | 1 => exact no_width1_eig_sep hNo2 hMatch
  | 2 => exact no_width2_eig_sep hNo2 hMatch
  | 3 => exact no_width3_eig_sep hNo2 hMatch
  | d + 4 => omega

/-- **Theorem 3.1B (Unconditional No-Width-3 Spectral Gap — Power-Similarity Form):** -/
theorem no_width3_spectral_gap_similar {K : Type*} [Field K] [IsAlgClosed K]
    {P : Finset ℕ+} (hNo2 : ¬ HasWidth2Partition P)
    {d : ℕ} (hd : d ≤ 3) (X0 X1 : Matrix (Fin d) (Fin d) K)
    (hSim : ∀ p ∈ P, ∃ U : Matrix.GeneralLinearGroup (Fin d) K,
      U.1 * (X0 ^ (p : ℕ)) * U⁻¹.1 = X1 ^ (p : ℕ)) :
    X0.trace = X1.trace :=
  no_width3_spectral_gap_charpoly hNo2 hd X0 X1 fun p hp => by
    rcases hSim p hp with ⟨U, hU⟩
    rw [← hU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- **Theorem 3.1C (Unconditional No-Width-3 Spectral Gap — Power-Trace Form):** -/
theorem no_width3_spectral_gap_power_trace {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P : Finset ℕ+} (hNo2 : ¬ HasWidth2Partition P)
    {d : ℕ} (hd : d ≤ 3) (X0 X1 : Matrix (Fin d) (Fin d) K)
    (hTr : ∀ p ∈ P, ∀ k : ℕ, 1 ≤ k → k ≤ d →
      (X0 ^ (k * (p : ℕ))).trace = (X1 ^ (k * (p : ℕ))).trace) :
    X0.trace = X1.trace := by
  rcases exists_eigs_charpoly_and_trace_pow X0 with ⟨α, hα⟩
  rcases exists_eigs_charpoly_and_trace_pow X1 with ⟨β, hβ⟩
  refine no_width3_spectral_gap_charpoly hNo2 hd X0 X1 fun p hp => ?_
  rw [(hα (p : ℕ)).1, (hβ (p : ℕ)).1]
  refine prod_X_sub_C_eq_of_power_sums_le_three hd fun k hk1 hkd => ?_
  have hT := hTr p hp k hk1 hkd
  rw [(hα (k * (p : ℕ))).2, (hβ (k * (p : ℕ))).2] at hT
  have hPow : ∀ f : Fin d → K, (∑ i : Fin d, (f i ^ (p : ℕ)) ^ k) =
      ∑ i : Fin d, f i ^ (k * (p : ℕ)) := fun f =>
    Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
  rw [hPow α, hPow β]; exact hT

/-- Complex specialization of Theorem 3.1 (both similarity and power-trace forms). -/
theorem no_width3_spectral_gap_complex {P : Finset ℕ+} (hNo2 : ¬ HasWidth2Partition P)
    {d : ℕ} (hd : d ≤ 3) (X0 X1 : Matrix (Fin d) (Fin d) ℂ) :
    ((∀ p ∈ P, ∃ U : Matrix.GeneralLinearGroup (Fin d) ℂ,
        U.1 * (X0 ^ (p : ℕ)) * U⁻¹.1 = X1 ^ (p : ℕ)) → X0.trace = X1.trace) ∧
    ((∀ p ∈ P, ∀ k : ℕ, 1 ≤ k → k ≤ d →
        (X0 ^ (k * (p : ℕ))).trace = (X1 ^ (k * (p : ℕ))).trace) → X0.trace = X1.trace) :=
  ⟨no_width3_spectral_gap_similar hNo2 hd X0 X1,
   no_width3_spectral_gap_power_trace hNo2 hd X0 X1⟩

/-! ### Sharp `d = 4` Witness for `P₁ = {6, 10, 14, 15, 21, 35}` over `ℚ(ζ₃₀)` / `ℂ` -/

/-- The 6-element pairwise-product set `P₁ = {6, 10, 14, 15, 21, 35}` (products of `{2, 3, 5, 7}`). -/
def P1_set : Finset ℕ+ :=
  {⟨6, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩,
   ⟨15, by decide⟩, ⟨21, by decide⟩, ⟨35, by decide⟩}

/-- General 4-distinct-primes obstruction via pigeonhole on `{a, b, c, d} \ {q₁, q₂}`. -/
lemma four_distinct_primes_not_hasWidth2Partition {a b c d : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {P : Finset ℕ+}
    (hAll : ∀ x ∈ ({a, b, c, d} : Finset ℕ), ∀ y ∈ ({a, b, c, d} : Finset ℕ), x ≠ y →
      ∃ p ∈ P, (p : ℕ) = x * y) :
    ¬ HasWidth2Partition P := by
  rintro ⟨S₁, S₂, hCov, ⟨g₁, hg₁, hDvd₁⟩, ⟨g₂, hg₂, hDvd₂⟩⟩
  rcases Nat.exists_prime_and_dvd (show g₁ ≠ 1 by omega) with ⟨q₁, hq₁P, hq₁⟩
  rcases Nat.exists_prime_and_dvd (show g₂ ≠ 1 by omega) with ⟨q₂, hq₂P, hq₂⟩
  let S : Finset ℕ := {a, b, c, d}
  have hCardS : S.card = 4 := by
    simp [S, hab, hac, had, hbc, hbd, hcd]
  let rem : Finset ℕ := S \ {q₁, q₂}
  have hCardRem : 2 ≤ rem.card := by
    have h1 := Finset.card_sdiff_add_card_inter S ({q₁, q₂} : Finset ℕ)
    have h2 : (S ∩ {q₁, q₂}).card ≤ ({q₁, q₂} : Finset ℕ).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : ({q₁, q₂} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    dsimp only [rem]; omega
  rcases Finset.one_lt_card.mp (by omega : 1 < rem.card) with ⟨x, hxRem, y, hyRem, hxy⟩
  rcases Finset.mem_sdiff.mp hxRem with ⟨hxS, hxQ⟩
  rcases Finset.mem_sdiff.mp hyRem with ⟨hyS, hyQ⟩
  have hPrimeS : ∀ z ∈ S, Nat.Prime z := fun z hz => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  rcases hAll x hxS y hyS hxy with ⟨p, hpP, hpEq⟩
  have hKill : ∀ q, Nat.Prime q → q ∣ (p : ℕ) → q = x ∨ q = y := fun q hq hqp => by
    rw [hpEq] at hqp
    rcases hq.dvd_mul.mp hqp with hqx | hqy
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hPrimeS x hxS)).mp hqx)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (hPrimeS y hyS)).mp hqy)
  rcases Finset.mem_union.mp (hCov hpP) with hp₁ | hp₂
  · rcases hKill q₁ hq₁P (dvd_trans hq₁ (hDvd₁ p hp₁)) with rfl | rfl
    · exact hxQ (by simp)
    · exact hyQ (by simp)
  · rcases hKill q₂ hq₂P (dvd_trans hq₂ (hDvd₂ p hp₂)) with rfl | rfl
    · exact hxQ (by simp)
    · exact hyQ (by simp)

/-- `P₁ = {6, 10, 14, 15, 21, 35}` has NO `d ≤ 2` partition (`¬ HasWidth2Partition P1_set`). -/
theorem P1_not_hasWidth2Partition : ¬ HasWidth2Partition P1_set :=
  four_distinct_primes_not_hasWidth2Partition
    (a := 2) (b := 3) (c := 5) (d := 7)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    fun x hx y hy hxy => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      all_goals first
        | exact ⟨⟨6, by decide⟩, by simp [P1_set], rfl⟩
        | exact ⟨⟨10, by decide⟩, by simp [P1_set], rfl⟩
        | exact ⟨⟨14, by decide⟩, by simp [P1_set], rfl⟩
        | exact ⟨⟨15, by decide⟩, by simp [P1_set], rfl⟩
        | exact ⟨⟨21, by decide⟩, by simp [P1_set], rfl⟩
        | exact ⟨⟨35, by decide⟩, by simp [P1_set], rfl⟩

/-- Consequence of Theorem 3.1: NO `d ≤ 3` matrix pair separates `P₁ = {6, 10, 14, 15, 21, 35}`. -/
theorem P1_no_sep_le_three {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : d ≤ 3) (X0 X1 : Matrix (Fin d) (Fin d) K)
    (hSim : ∀ p ∈ P1_set, ∃ U : Matrix.GeneralLinearGroup (Fin d) K,
      U.1 * (X0 ^ (p : ℕ)) * U⁻¹.1 = X1 ^ (p : ℕ)) :
    X0.trace = X1.trace :=
  no_width3_spectral_gap_similar P1_not_hasWidth2Partition hd X0 X1 hSim

/-- Permutation matrix in `GL (Fin 4) K` associated to `σ : Equiv.Perm (Fin 4)`. -/
private def permGL4 {K : Type*} [Field K] (σ : Equiv.Perm (Fin 4)) :
    Matrix.GeneralLinearGroup (Fin 4) K where
  val := Matrix.of fun i j => if σ i = j then 1 else 0
  inv := Matrix.of fun i j => if i = σ j then 1 else 0
  val_inv := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hne; simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  inv_val := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hne
      have hne' : i ≠ σ k := fun h => hne (by rw [h]; simp)
      simp [hne']
    · intro h'; exact absurd (Finset.mem_univ _) h'

private lemma permGL4_conj_diagonal {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin 4)) (d : Fin 4 → K) :
    (permGL4 σ).1 * Matrix.diagonal d * (permGL4 σ)⁻¹.1 =
      Matrix.diagonal (fun i => d (σ i)) := by
  ext i j
  have hInv : (permGL4 σ)⁻¹.1 = Matrix.of (fun r c : Fin 4 => if r = σ c then (1 : K) else 0) := rfl
  rw [hInv]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, permGL4, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hne; simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro k _ hne
    have hZ : (∑ x : Fin 4, (if σ i = x then (1 : K) else 0) *
        (if x = k then d x else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      by_cases hix : σ i = x
      · subst hix; simp [Ne.symm hne]
      · simp [hix]
    rw [hZ, zero_mul]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **Sharp `d = 4` Witness for `P₁ = {6, 10, 14, 15, 21, 35}` over ANY Field Containing a
Primitive 30th Root of Unity (e.g. `ℚ(ζ₃₀)` and `ℂ`):**
`X0 = diag(1, ζ²⁵, ζ²¹, ζ¹⁶)` and `X1 = diag(ζ¹⁵, ζ¹⁰, ζ⁶, ζ)` satisfy:
1. `(X0)^p` is permutation-similar to `(X1)^p` for EVERY `p ∈ P₁`, AND
2. `tr(X0) - tr(X1) = (1 - ζ¹⁵) * (1 - ζ¹⁰) * (1 - ζ⁶) ≠ 0`! -/
theorem P1_sharp_d4_witness_of_primRoot30 {K : Type*} [Field K]
    {ζ : K} (hζ30 : ζ ^ 30 = 1) (hζ15 : ζ ^ 15 ≠ 1) (hζ10 : ζ ^ 10 ≠ 1) (hζ6 : ζ ^ 6 ≠ 1) :
    let X0 : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal ![1, ζ ^ 25, ζ ^ 21, ζ ^ 16]
    let X1 : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal ![ζ ^ 15, ζ ^ 10, ζ ^ 6, ζ]
    (∀ p ∈ P1_set, ∃ U : Matrix.GeneralLinearGroup (Fin 4) K,
      U.1 * (X0 ^ (p : ℕ)) * U⁻¹.1 = X1 ^ (p : ℕ)) ∧
    X0.trace - X1.trace = (1 - ζ ^ 15) * (1 - ζ ^ 10) * (1 - ζ ^ 6) ∧
    X0.trace ≠ X1.trace := by
  have hPowMod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % 30) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 30]
    rw [pow_add, pow_mul, hζ30, one_pow, one_mul]
  let X0 : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal ![1, ζ ^ 25, ζ ^ 21, ζ ^ 16]
  let X1 : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal ![ζ ^ 15, ζ ^ 10, ζ ^ 6, ζ]
  have hTrDiff : X0.trace - X1.trace = (1 - ζ ^ 15) * (1 - ζ ^ 10) * (1 - ζ ^ 6) := by
    have h31 : ζ ^ 31 = ζ := by rw [hPowMod 31]; simp
    have h25 : ζ ^ 15 * ζ ^ 10 = ζ ^ 25 := by rw [← pow_add]
    have h21 : ζ ^ 15 * ζ ^ 6 = ζ ^ 21 := by rw [← pow_add]
    have h16 : ζ ^ 10 * ζ ^ 6 = ζ ^ 16 := by rw [← pow_add]
    have h31' : ζ ^ 15 * ζ ^ 10 * ζ ^ 6 = ζ := by rw [← pow_add, ← pow_add, h31]
    simp only [X0, X1, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val]
    calc (1 + ζ ^ 25 + ζ ^ 21 + ζ ^ 16) - (ζ ^ 15 + ζ ^ 10 + ζ ^ 6 + ζ)
        = (1 + ζ ^ 15 * ζ ^ 10 + ζ ^ 15 * ζ ^ 6 + ζ ^ 10 * ζ ^ 6) -
            (ζ ^ 15 + ζ ^ 10 + ζ ^ 6 + ζ ^ 15 * ζ ^ 10 * ζ ^ 6) := by
          rw [h31', h25, h21, h16]
      _ = (1 - ζ ^ 15) * (1 - ζ ^ 10) * (1 - ζ ^ 6) := by ring
  refine ⟨?_, hTrDiff, ?_⟩
  · intro p hp
    let σ3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let σ5 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let v0 : Fin 4 → ℕ := ![0, 25, 21, 16]
    let v1 : Fin 4 → ℕ := ![15, 10, 6, 1]
    have hv0 : (![(1 : K), ζ ^ 25, ζ ^ 21, ζ ^ 16] : Fin 4 → K) = fun i => ζ ^ v0 i := by
      funext i; fin_cases i <;> simp [v0]
    have hv1 : (![ζ ^ 15, ζ ^ 10, ζ ^ 6, ζ] : Fin 4 → K) = fun i => ζ ^ v1 i := by
      funext i; fin_cases i <;> simp [v1]
    have hCheck : ∀ (σ : Equiv.Perm (Fin 4)),
        (∀ i : Fin 4, (v0 (σ i) * (p : ℕ)) % 30 = (v1 i * (p : ℕ)) % 30) →
        (permGL4 σ).1 * (X0 ^ (p : ℕ)) * (permGL4 σ)⁻¹.1 = X1 ^ (p : ℕ) := fun σ hσ => by
      simp only [X0, X1, Matrix.diagonal_pow, hv0, hv1]
      rw [permGL4_conj_diagonal]
      congr 1; funext i
      simp only [Pi.pow_apply]
      rw [← pow_mul, ← pow_mul, hPowMod (v0 (σ i) * (p : ℕ)), hPowMod (v1 i * (p : ℕ)), hσ i]
    have hp' : p = ⟨6, by decide⟩ ∨ p = ⟨10, by decide⟩ ∨ p = ⟨14, by decide⟩ ∨
        p = ⟨15, by decide⟩ ∨ p = ⟨21, by decide⟩ ∨ p = ⟨35, by decide⟩ := by
      simpa [P1_set] using hp
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨permGL4 1, hCheck 1 (by decide)⟩
    · exact ⟨permGL4 1, hCheck 1 (by decide)⟩
    · exact ⟨permGL4 1, hCheck 1 (by decide)⟩
    · exact ⟨permGL4 σ3, hCheck σ3 (by decide)⟩
    · exact ⟨permGL4 σ3, hCheck σ3 (by decide)⟩
    · exact ⟨permGL4 σ5, hCheck σ5 (by decide)⟩
  · intro hTr; rw [hTr, sub_self] at hTrDiff
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hζ15.symm) (sub_ne_zero.mpr hζ10.symm))
      (sub_ne_zero.mpr hζ6.symm) hTrDiff.symm

/-- Every algebraically closed characteristic-0 field `K` (in particular `ℂ`) admits a 30th root
of unity `ζ` with `ζ³⁰ = 1`, `ζ¹⁵ ≠ 1`, `ζ¹⁰ ≠ 1`, `ζ⁶ ≠ 1` (hence primitive of order `30`),
constructed purely algebraically from `ω₂ = -1, ω₃, ω₅` with ZERO `Mathlib.Analysis.*` imports! -/
lemma exists_primRoot30_algClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ ζ : K, ζ ^ 30 = 1 ∧ ζ ^ 15 ≠ 1 ∧ ζ ^ 10 ≠ 1 ∧ ζ ^ 6 ≠ 1 := by
  rcases exists_nontrivial_root_of_unity (K := K) (m := 3) (by decide) with ⟨u3, hu3Pow, hu3Ne⟩
  rcases exists_nontrivial_root_of_unity (K := K) (m := 5) (by decide) with ⟨u5, hu5Pow, hu5Ne⟩
  let ω₂ : K := -1; let ω₃ : K := u3; let ω₅ : K := u5
  have hω2_2 : ω₂ ^ 2 = 1 := by simp [ω₂]
  have hω2_ne : ω₂ ≠ 1 := fun h => neg_one_units_ne_one (K := K) (Units.ext h)
  have hω3_3 : ω₃ ^ 3 = 1 := by simpa [ω₃, Units.val_pow_eq_pow_val] using congrArg Units.val hu3Pow
  have hω3_ne : ω₃ ≠ 1 := fun h => hu3Ne (Units.ext h)
  have hω5_5 : ω₅ ^ 5 = 1 := by simpa [ω₅, Units.val_pow_eq_pow_val] using congrArg Units.val hu5Pow
  have hω5_ne : ω₅ ≠ 1 := fun h => hu5Ne (Units.ext h)
  have h2_30 : ω₂ ^ 30 = 1 := by rw [show (30 : ℕ) = 2 * 15 by rfl, pow_mul, hω2_2, one_pow]
  have h3_30 : ω₃ ^ 30 = 1 := by rw [show (30 : ℕ) = 3 * 10 by rfl, pow_mul, hω3_3, one_pow]
  have h5_30 : ω₅ ^ 30 = 1 := by rw [show (30 : ℕ) = 5 * 6 by rfl, pow_mul, hω5_5, one_pow]
  have h2_15 : ω₂ ^ 15 = ω₂ := by rw [show (15 : ℕ) = 2 * 7 + 1 by rfl, pow_add, pow_mul, hω2_2, one_pow, one_mul, pow_one]
  have h3_15 : ω₃ ^ 15 = 1 := by rw [show (15 : ℕ) = 3 * 5 by rfl, pow_mul, hω3_3, one_pow]
  have h5_15 : ω₅ ^ 15 = 1 := by rw [show (15 : ℕ) = 5 * 3 by rfl, pow_mul, hω5_5, one_pow]
  have h2_10 : ω₂ ^ 10 = 1 := by rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, hω2_2, one_pow]
  have h3_10 : ω₃ ^ 10 = ω₃ := by rw [show (10 : ℕ) = 3 * 3 + 1 by rfl, pow_add, pow_mul, hω3_3, one_pow, one_mul, pow_one]
  have h5_10 : ω₅ ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, hω5_5, one_pow]
  have h2_6 : ω₂ ^ 6 = 1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hω2_2, one_pow]
  have h3_6 : ω₃ ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hω3_3, one_pow]
  have h5_6 : ω₅ ^ 6 = ω₅ := by rw [show (6 : ℕ) = 5 * 1 + 1 by rfl, pow_add, pow_mul, hω5_5, one_pow, one_mul, pow_one]
  refine ⟨ω₂ * ω₃ * ω₅, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, mul_pow, h2_30, h3_30, h5_30, one_mul, one_mul]
  · rw [mul_pow, mul_pow, h2_15, h3_15, h5_15, mul_one, mul_one]; exact hω2_ne
  · rw [mul_pow, mul_pow, h2_10, h3_10, h5_10, one_mul, mul_one]; exact hω3_ne
  · rw [mul_pow, mul_pow, h2_6, h3_6, h5_6, one_mul, one_mul]; exact hω5_ne

/-- **Sharp `d = 4` Complex Witness for `P₁ = {6, 10, 14, 15, 21, 35}` (`d_min(P₁) = 4`):**
Combines `P1_no_sep_le_three` (zero `d ≤ 3` complex separators) with an explicit `d = 4`
separator over `ℂ`! -/
theorem P1_sharp_d4_witness_complex :
    (∀ (d : ℕ), d ≤ 3 → ∀ X0 X1 : Matrix (Fin d) (Fin d) ℂ,
      (∀ p ∈ P1_set, ∃ U : Matrix.GeneralLinearGroup (Fin d) ℂ,
        U.1 * (X0 ^ (p : ℕ)) * U⁻¹.1 = X1 ^ (p : ℕ)) →
      X0.trace = X1.trace) ∧
    (∃ X0 X1 : Matrix (Fin 4) (Fin 4) ℂ,
      (∀ p ∈ P1_set, ∃ U : Matrix.GeneralLinearGroup (Fin 4) ℂ,
        U.1 * (X0 ^ (p : ℕ)) * U⁻¹.1 = X1 ^ (p : ℕ)) ∧
      X0.trace ≠ X1.trace) := by
  refine ⟨fun d hd X0 X1 hSim => P1_no_sep_le_three hd X0 X1 hSim, ?_⟩
  rcases exists_primRoot30_algClosed (K := ℂ) with ⟨ζ, h30, h15, h10, h6⟩
  rcases P1_sharp_d4_witness_of_primRoot30 h30 h15 h10 h6 with ⟨hSim, _, hNe⟩
  exact ⟨_, _, hSim, hNe⟩

end NoWidthThreeSpectralGap

end OneSidedThreeArmCollapseAndSpectralGap
end R21
end Causality
