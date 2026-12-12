import Causality.R19.PSL27Dichotomy

/-!
# Round 19c, Part 2 (Module #153): Centerless `A₄`/`S₄`/`PSL(2,7)` Affine-Orbit Dichotomies,
`SL(2,3)`/`SL(2,5)` Double-Cover Breakdown, and the First 5-Cut Borromean `Θ(5,5,5)`
Sharp `d = 1 → 2` Theorem
(`Causality.R19.BorromeanDoubleCoverAndPSL27`)

Formalizes `19c-ternary-3arm.md` and `19c-ternary-check.py` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Section 1 — Centerless `A₄`, `S₄`, and `PSL(2,7) ≅ GL(3, ZMod 2)` Affine-Orbit Dichotomies (`d = 1`):**
   - `centerless_A4_S4_PSL27_affine_orbit_dichotomies` (unifying `a4_holomorph_orbit_dichotomy`,
     `s4_holomorph_orbit_dichotomy`, `psl27_holomorph_orbit_dichotomy` and referencing the
     `d = 1` collapse theorems `diagonalBlockA4_implies_cyclic_perm_twin`,
     `diagonalBlockS4_implies_cyclic_perm_twin`, `fullProjectionPSL27_implies_cyclic_perm_twin`).

2. **Section 2 — `SL(2,3)` and `SL(2,5)` Double-Cover Breakdown (`Z ≅ C₂`):**
   - `center_SL2ZMod_eq_pmOne`, `center_SL23_eq_pmOne`, `card_center_SL23`,
     `SL25`, `card_SL25`, `center_SL25_eq_pmOne`, `card_center_SL25`.
   - `centralInvolution_fixedQuotient_lifts_to_twoOrbit`: structural `-I` lifting obstruction.
   - `sl23_doubleCover_breaks_dichotomy`: explicit order-6 `K ≅ S₃ ≤ Hol(SL(2,3))` with no fixed
     point, a 2-orbit `{x0, -x0}` lifting a quotient fixed point in `SL(2,3)/{±I}`, and a 3-orbit,
     so no prime divides all orbit sizes.
   - `sl25_doubleCover_inner_breaks_dichotomy`: explicit INNER order-6 `K ≅ S₃ ≤ SL(2,5) × SL(2,5)`
     with no fixed point (pure quadratic non-residue proof `3a² ≠ 1 (mod 5)`), identity-coset
     2-orbit `{1, -I}`, and explicit 3-orbit, so no prime divides all orbit sizes.

3. **Section 3 — First 5-Cut Borromean `Θ(5,5,5)` Sharp `d = 1 → 2` Theorem (Parts (a), (b), (c)):**
   - **(a) Pairwise 2-Arm Entailment:** `complementaryScopes_hyperTNEntailsK`,
     `commonCut_hyperTNEntailsK`, `borromean5_all_twoArm_projections_entail` (every 2-arm
     projection entails identically over every field `K`, every dimension `d`, even singular!).
   - **(b) Zero Dimension-1 Twins (Even Singular!):** `s3Menu_no_dim1_twin`,
     `borromean5_no_dim1_twin` (zero `d = 1` twins over every field `K`, every characteristic,
     even arbitrary singular/zero maps!).
   - **(c) Exact `Q₈` Witness at Shape `(1, 2, 2)` Over `ℤ[i]` / `ℚ(i)` / `ℂ`:**
     Explicit `Q₈` Pauli/quaternion matrix representation over any `[CommRing R]` with `I² = -1`,
     proving zero premise residuals on all 5 left cuts and all 5 right cuts and exact target gap
     `Z₀ - Z₁ = 4 * I` (`≠ 0` whenever `(4 : R) ≠ 0`), instantiated to `GaussianInt19` (`ℤ[i]`),
     `GaussianRat19` (`ℚ(i)`), and `ℂ` (`borromean5_q8_invTwinLE_two_complex`,
     `borromean5_sharp_d1_to_d2_complex`).

4. **Section 4 — Part (d): Pullback to 24-Cut `SL(2,3)` and 120-Cut `SL(2,5)` & Master Theorem:**
   - `exists_s3_equivariant_map_to_fin5`: constructive `S₃`-equivariant map `π : X → Fin 5` for
     any fixed-point-free `S₃`-set `(X, σ, τ)`.
   - `s3Menu_pullback_q8_invTwinLE_two`: lifts the exact `(1, 2, 2)` `Q₈` witness to any
     fixed-point-free `S₃`-menu `Fin (n + 1)`.
   - `sl23Menu24_sharp_d1_to_d2`, `sl25Menu120_sharp_d1_to_d2`, and `borromean5_full_four_part_theorem`.
-/

set_option autoImplicit false

namespace Causality
namespace R19
namespace BorromeanDoubleCoverAndPSL27

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCTwoLongArmDecidableAndNonabelian
open Causality.R17.ThreeArmCosetsAndA5
open Causality.R18.ThreeArmProperProjAndLattice
open Causality.R19.PSL27Dichotomy

/-! ==========================================================================
## Section 1: Centerless `A₄`, `S₄`, and `PSL(2,7)` Affine-Orbit Dichotomies
========================================================================== -/

/-- **Unified Centerless Affine-Orbit Dichotomy (`A₄`, `S₄`, `PSL(2,7)`):**
Every subgroup of `Hol(G)` for `G ∈ {A₄, S₄, PSL(2,7) ≅ GL(3, ZMod 2)}` acting affinely on `G`
either fixes a point of `G` OR has a prime divisor of `|G|` dividing every orbit length. -/
theorem centerless_A4_S4_PSL27_affine_orbit_dichotomies :
    (∀ K : Subgroup (EvenPair A4),
      (∃ x : A4, ∀ k : K, k • x = x) ∨
        (∃ p ∈ ({2, 3} : Finset ℕ), ∀ x : A4, p ∣ Nat.card (MulAction.orbit K x))) ∧
    (∀ K : Subgroup (EvenPair (⊤ : Subgroup S4)),
      (∃ x : (⊤ : Subgroup S4), ∀ k : K, k • x = x) ∨
        (∃ p ∈ ({2, 3} : Finset ℕ), ∀ x : (⊤ : Subgroup S4), p ∣ Nat.card (MulAction.orbit K x))) ∧
    (∀ K : Subgroup (EvenPair gl32Sub),
      (∃ x : gl32Sub, ∀ k : K, k • x = x) ∨
        (∃ p ∈ ({2, 3, 7} : Finset ℕ), ∀ x : gl32Sub, p ∣ Nat.card (MulAction.orbit K x))) :=
  ⟨a4_holomorph_orbit_dichotomy, s4_holomorph_orbit_dichotomy, psl27_holomorph_orbit_dichotomy⟩

/-! ==========================================================================
## Section 2: `SL(2,3)` and `SL(2,5)` Double-Cover Breakdown (`Z ≅ C₂`)
========================================================================== -/

/-- The scalar matrix `-I ∈ SL(2, ZMod p)` for any `p`. -/
def negOneSL2ZMod (p : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![(-1 : ZMod p), 0; 0, -1], by rw [Matrix.det_fin_two]; simp⟩

lemma negOneSL2ZMod_sq (p : ℕ) : negOneSL2ZMod p * negOneSL2ZMod p = 1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [negOneSL2ZMod, Matrix.mul_apply, Fin.sum_univ_two]

lemma negOneSL2ZMod_central (p : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    negOneSL2ZMod p * g = g * negOneSL2ZMod p := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [negOneSL2ZMod, Matrix.mul_apply, Fin.sum_univ_two]

/-- For every prime `p`, the center of `SL(2, ZMod p)` consists strictly of `{I, -I}`. -/
theorem center_SL2ZMod_eq_pmOne (p : ℕ) [Fact p.Prime]
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ↔
      g = 1 ∨ g = negOneSL2ZMod p := by
  constructor
  · intro hg
    let E12 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
      ⟨!![(1 : ZMod p), 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
    let E21 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
      ⟨!![(1 : ZMod p), 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩
    have h12 : E12 * g = g * E12 := (Subgroup.mem_center_iff.mp hg) E12
    have h21 : E21 * g = g * E21 := (Subgroup.mem_center_iff.mp hg) E21
    have h12_00 : (E12 * g).1 0 0 = (g * E12).1 0 0 := congrArg (fun M => M.1 0 0) h12
    have h12_01 : (E12 * g).1 0 1 = (g * E12).1 0 1 := congrArg (fun M => M.1 0 1) h12
    have h21_00 : (E21 * g).1 0 0 = (g * E21).1 0 0 := congrArg (fun M => M.1 0 0) h21
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h12_00 h12_01 h21_00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E12, E21, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h12_00 h12_01 h21_00
    have hg10 : g.1 1 0 = 0 := by linear_combination h12_00
    have hg01 : g.1 0 1 = 0 := by linear_combination -h21_00
    have hgdiag : g.1 0 0 = g.1 1 1 := by linear_combination -h12_01
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have := g.2; rwa [Matrix.det_fin_two] at this
    rw [hg01, hg10, ← hgdiag] at hdet
    have hsq : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hsq with h1 | hm1
    · left
      have hc : g.1 0 0 = 1 := sub_eq_zero.mp h1
      ext i j; fin_cases i <;> fin_cases j <;> simp [hc, ← hgdiag, hg01, hg10]
    · right
      have hc : g.1 0 0 = -1 := eq_neg_of_add_eq_zero_left hm1
      ext i j; fin_cases i <;> fin_cases j <;> simp [negOneSL2ZMod, hc, ← hgdiag, hg01, hg10]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]; intro h; exact (negOneSL2ZMod_central p h).symm

/-- `Z(SL(2,3)) = {1, -I}`. -/
theorem center_SL23_eq_pmOne (g : SL23) :
    g ∈ Subgroup.center SL23 ↔ g = 1 ∨ g = negOneSL23 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hNeg : negOneSL2ZMod 3 = negOneSL23 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  simpa [SL23, hNeg] using center_SL2ZMod_eq_pmOne 3 g

/-- `|Z(SL(2,3))| = 2`, so `Z(SL(2,3)) ≅ C₂`. -/
theorem card_center_SL23 : Nat.card (Subgroup.center SL23) = 2 := by
  classical
  let e : Subgroup.center SL23 ≃ Bool :=
    { toFun := fun g => decide (g.1 = 1)
      invFun := fun b => if b then ⟨1, Subgroup.one_mem _⟩
        else ⟨negOneSL23, (center_SL23_eq_pmOne negOneSL23).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨g, hg⟩ => by
        rcases (center_SL23_eq_pmOne g).mp hg with rfl | rfl
        · simp
        · simp [negOneSL23_ne_one]
      right_inv := fun b => by cases b <;> simp [negOneSL23_ne_one] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- The double cover `SL(2,5) = 2.A₅` of order 120. -/
abbrev SL25 : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)

/-- The unique central involution `-I ∈ SL(2,5)`. -/
def negOneSL25 : SL25 := negOneSL2ZMod 5

lemma negOneSL25_ne_one : negOneSL25 ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : SL25 => M.1 0 0) h
  revert h00; decide

lemma negOneSL25_sq : negOneSL25 * negOneSL25 = 1 := negOneSL2ZMod_sq 5

lemma negOneSL25_central (g : SL25) : negOneSL25 * g = g * negOneSL25 :=
  negOneSL2ZMod_central 5 g

private lemma card_nzRow5 : Fintype.card { p : ZMod 5 × ZMod 5 // p ≠ (0, 0) } = 24 := by
  decide

/-- `|SL(2,5)| = 120` via explicit row parameterization `{ (a, b) ≠ (0, 0) } × ZMod 5`. -/
theorem card_SL25 : Fintype.card SL25 = 120 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let nzRow := { p : ZMod 5 × ZMod 5 // p ≠ (0, 0) }
  let toParam : SL25 → nzRow × ZMod 5 := fun M =>
    (⟨(M.1 0 0, M.1 0 1), fun h => by
      have h00 : M.1 0 0 = 0 := congrArg Prod.fst h
      have h01 : M.1 0 1 = 0 := congrArg Prod.snd h
      have hdet := M.2
      rw [Matrix.det_fin_two, h00, h01] at hdet
      simp at hdet⟩,
     if M.1 0 0 ≠ 0 then M.1 1 0 else M.1 1 1)
  let fromParam : nzRow × ZMod 5 → SL25 := fun ⟨⟨⟨a, b⟩, hne⟩, t⟩ =>
    if ha : a ≠ 0 then
      ⟨!![a, b; t, a⁻¹ * (1 + b * t)], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; ring⟩
    else
      have hb : b ≠ 0 := fun hb0 => hne (Prod.ext (not_not.mp ha) hb0)
      ⟨!![a, b; -b⁻¹, t], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [not_not.mp ha, zero_mul, zero_sub, mul_neg, neg_neg, mul_inv_cancel₀ hb]⟩
  let e : SL25 ≃ nzRow × ZMod 5 :=
    { toFun := toParam
      invFun := fromParam
      left_inv := fun M => by
        dsimp only [toParam, fromParam]
        have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
          have := M.2; rwa [Matrix.det_fin_two] at this
        by_cases ha : M.1 0 0 ≠ 0
        · simp [ha]
          ext i j; fin_cases i <;> fin_cases j <;> try rfl
          change (M.1 0 0)⁻¹ * (1 + M.1 0 1 * M.1 1 0) = M.1 1 1
          have h1 : 1 + M.1 0 1 * M.1 1 0 = M.1 0 0 * M.1 1 1 := by linear_combination -hdet
          rw [h1, inv_mul_cancel_left₀ ha]
        · have ha0 : M.1 0 0 = 0 := not_not.mp ha
          have hb : M.1 0 1 ≠ 0 := by
            intro hb0; rw [ha0, hb0] at hdet; simp at hdet
          simp [ha]
          ext i j; fin_cases i <;> fin_cases j <;> try rfl
          change -(M.1 0 1)⁻¹ = M.1 1 0
          have h1 : M.1 0 1 * M.1 1 0 = -1 := by
            rw [ha0] at hdet; linear_combination -hdet
          have h2 : M.1 1 0 = - (M.1 0 1)⁻¹ := by
            apply mul_left_cancel₀ hb
            rw [h1, mul_neg, mul_inv_cancel₀ hb]
          exact h2.symm
      right_inv := fun ⟨⟨⟨a, b⟩, hne⟩, t⟩ => by
        dsimp only [toParam, fromParam]
        by_cases ha : a ≠ 0
        · simp [ha]
        · simp [ha] }
  rw [Fintype.card_congr e, Fintype.card_prod, card_nzRow5, ZMod.card]

/-- `Z(SL(2,5)) = {1, -I}`. -/
theorem center_SL25_eq_pmOne (g : SL25) :
    g ∈ Subgroup.center SL25 ↔ g = 1 ∨ g = negOneSL25 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact center_SL2ZMod_eq_pmOne 5 g

/-- `|Z(SL(2,5))| = 2`, so `Z(SL(2,5)) ≅ C₂`. -/
theorem card_center_SL25 : Nat.card (Subgroup.center SL25) = 2 := by
  classical
  let e : Subgroup.center SL25 ≃ Bool :=
    { toFun := fun g => decide (g.1 = 1)
      invFun := fun b => if b then ⟨1, Subgroup.one_mem _⟩
        else ⟨negOneSL25, (center_SL25_eq_pmOne negOneSL25).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨g, hg⟩ => by
        rcases (center_SL25_eq_pmOne g).mp hg with rfl | rfl
        · simp
        · simp [negOneSL25_ne_one]
      right_inv := fun b => by cases b <;> simp [negOneSL25_ne_one] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- **Central-Involution Double-Cover Obstruction Lemma:**
If a group `G` has a central involution `z` (`z ≠ 1`) and a subgroup `K ≤ Equiv.Perm G`
fixes the coset `{x, z * x}` in `G / {1, z}` while some element `k₀ ∈ K` sends `x ↦ z * x`,
then the `K`-orbit of `x` in `G` is literally `{x, z * x}` of cardinality `2`.
This is the exact mechanism by which a fixed point in the centerless quotient (`A₄` or `A₅`)
lifts to a fixed-point-free 2-orbit in its double cover (`SL(2,3)` or `SL(2,5)`). -/
theorem centralInvolution_fixedQuotient_lifts_to_twoOrbit {G : Type*} [Group G]
    (z : G) (hz_ne : z ≠ 1) (K : Subgroup (Equiv.Perm G)) (x : G)
    (hFixQuot : ∀ k : K, k.1 x = x ∨ k.1 x = z * x)
    (hFlip : ∃ k₀ : K, k₀.1 x = z * x) :
    (MulAction.orbit K x : Set G) = {x, z * x} ∧
      Nat.card (MulAction.orbit K x) = 2 := by
  have hEqSet : (MulAction.orbit K x : Set G) = {x, z * x} := by
    ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact hFixQuot k
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · rcases hFlip with ⟨k₀, hk₀⟩
        exact ⟨k₀, hk₀⟩
  refine ⟨hEqSet, ?_⟩
  have hxz : x ≠ z * x := fun h => hz_ne (by
    have := congrArg (· * x⁻¹) h.symm; simpa [mul_assoc] using this)
  classical
  let e : MulAction.orbit K x ≃ Bool :=
    { toFun := fun y => decide (y.1 = x)
      invFun := fun b => if b then ⟨x, by rw [hEqSet]; simp⟩
        else ⟨z * x, by rw [hEqSet]; simp⟩
      left_inv := fun ⟨y, hy⟩ => by
        have hy' : y = x ∨ y = z * x := by simpa [hEqSet] using hy
        rcases hy' with rfl | rfl
        · simp
        · simp [hxz.symm]
      right_inv := fun b => by cases b <;> simp [hxz.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- Helper: if `σ² = 1` and `τ³ = 1` both preserve a set `S : Set X`, then every element
of `Subgroup.closure {σ, τ}` preserves `S`. -/
lemma closure_s3_preserves_set {X : Type*} {σ τ : Equiv.Perm X}
    (hσ2 : σ * σ = 1) (hτ3 : τ * τ * τ = 1)
    (S : Set X) (hσS : ∀ x ∈ S, σ x ∈ S) (hτS : ∀ x ∈ S, τ x ∈ S) :
    ∀ k ∈ Subgroup.closure ({σ, τ} : Set (Equiv.Perm X)), ∀ x ∈ S, k x ∈ S := by
  have hσ_inv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ2
  have hτ_inv : τ⁻¹ = τ * τ := inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using hτ3)
  have hBoth : ∀ k ∈ Subgroup.closure ({σ, τ} : Set (Equiv.Perm X)),
      (∀ x ∈ S, k x ∈ S) ∧ (∀ x ∈ S, k⁻¹ x ∈ S) := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨hσS, by rw [hσ_inv]; exact hσS⟩
      · exact ⟨hτS, by rw [hτ_inv]; intro x hx; exact hτS _ (hτS _ hx)⟩
    | one => exact ⟨fun x hx => hx, fun x hx => hx⟩
    | mul a b _ _ ha hb =>
      exact ⟨fun x hx => ha.1 _ (hb.1 _ hx),
             fun x hx => by rw [mul_inv_rev]; exact hb.2 _ (ha.2 _ hx)⟩
    | inv a _ ih => exact ⟨ih.2, by simpa using ih.1⟩
  exact fun k hk => (hBoth k hk).1

/-- For an `S₃`-action `K = ⟨σ, τ⟩`, an element `y` with `σ y = y` and `τ y ≠ y` has
exact 3-element orbit `{y, τ y, τ (τ y)}`. -/
lemma s3_threeOrbit_card {X : Type*} {σ τ : Equiv.Perm X}
    (hσ2 : σ * σ = 1) (hτ3 : τ * τ * τ = 1) (hRel : σ * τ * σ = τ⁻¹)
    {y : X} (hσy : σ y = y) (hτy : τ y ≠ y) :
    let K := Subgroup.closure ({σ, τ} : Set (Equiv.Perm X))
    (MulAction.orbit K y : Set X) = {y, τ y, τ (τ y)} ∧
      Nat.card (MulAction.orbit K y) = 3 := by
  intro K
  have hτ_inv : τ⁻¹ = τ * τ := inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using hτ3)
  have hστ : ∀ u : X, σ (τ u) = τ (τ (σ u)) := fun u => by
    have h1 : σ * τ = τ⁻¹ * σ := by
      have := congrArg (· * σ) hRel; simpa [mul_assoc, hσ2] using this
    rw [hτ_inv] at h1
    exact congrArg (fun p : Equiv.Perm X => p u) h1
  have hτ3_ap : ∀ u : X, τ (τ (τ u)) = u := fun u =>
    congrArg (fun p : Equiv.Perm X => p u) hτ3
  have hσ_inv_ap : ∀ u : X, σ (σ u) = u := fun u =>
    congrArg (fun p : Equiv.Perm X => p u) hσ2
  let S : Set X := {y, τ y, τ (τ y)}
  have hσS : ∀ u ∈ S, σ u ∈ S := by
    rintro u (rfl | rfl | rfl)
    · simp [S, hσy]
    · simp [S, hστ, hσy]
    · have : σ (τ (τ y)) = τ y := by
        calc σ (τ (τ y)) = τ (τ (σ (τ y))) := hστ (τ y)
          _ = τ (τ (τ (τ (σ y)))) := by rw [hστ y]
          _ = τ (τ (τ (τ y))) := by rw [hσy]
          _ = τ y := by rw [hτ3_ap]
      simp [S, this]
  have hτS : ∀ u ∈ S, τ u ∈ S := by
    rintro u (rfl | rfl | rfl)
    · simp [S]
    · simp [S]
    · simp [S, hτ3_ap]
  have hOrb : (MulAction.orbit K y : Set X) = S := by
    ext u
    simp only [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      exact closure_s3_preserves_set hσ2 hτ3 S hσS hτS k hk y (by simp [S])
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨⟨τ, Subgroup.subset_closure (by simp)⟩, rfl⟩
      · exact ⟨⟨τ * τ, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))⟩, rfl⟩
  refine ⟨hOrb, ?_⟩
  have h12 : y ≠ τ y := hτy.symm
  have h13 : y ≠ τ (τ y) := fun h => hτy (by
    have := congrArg τ h; rwa [hτ3_ap] at this)
  have h23 : τ y ≠ τ (τ y) := fun h => h12 (τ.injective h)
  classical
  let e : MulAction.orbit K y ≃ Fin 3 :=
    { toFun := fun u =>
        if u.1 = y then 0 else if u.1 = τ y then 1 else 2
      invFun := fun i => match i with
        | 0 => ⟨y, by rw [hOrb]; simp [S]⟩
        | 1 => ⟨τ y, by rw [hOrb]; simp [S]⟩
        | 2 => ⟨τ (τ y), by rw [hOrb]; simp [S]⟩
      left_inv := fun ⟨u, hu⟩ => by
        have hu' : u = y ∨ u = τ y ∨ u = τ (τ y) := by simpa [hOrb, S] using hu
        rcases hu' with rfl | rfl | rfl
        · simp
        · simp [h12.symm]
        · simp [h13.symm, h23.symm]
      right_inv := fun i => by
        fin_cases i
        · simp
        · simp [h12.symm]
        · simp [h13.symm, h23.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-! ### Explicit `SL(2,3)` Double-Cover Breakdown (`K ≅ S₃ ≤ Hol(SL(2,3))`) -/

private def sl23A0 : SL23 := ⟨!![(0 : ZMod 3), 1; 2, 0], by rw [Matrix.det_fin_two]; decide⟩
private def sl23M1 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![(0 : ZMod 3), 1; 1, 0]
private def sl23M2 : SL23 := ⟨!![(0 : ZMod 3), 1; 2, 1], by rw [Matrix.det_fin_two]; decide⟩

private lemma sl23M1_sq : sl23M1 * sl23M1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma sl23M1_det : sl23M1.det = 2 := by rw [Matrix.det_fin_two]; decide

/-- Outer automorphism `x ↦ M₁ x M₁⁻¹` of `SL(2,3)` (`det M₁ = 2 ∈ (ZMod 3)ˣ`). -/
def sl23Aut1 : MulAut SL23 where
  toFun x := ⟨sl23M1 * x.1 * sl23M1, by
    rw [Matrix.det_mul, Matrix.det_mul, sl23M1_det, x.2]; decide⟩
  invFun x := ⟨sl23M1 * x.1 * sl23M1, by
    rw [Matrix.det_mul, Matrix.det_mul, sl23M1_det, x.2]; decide⟩
  left_inv x := by
    ext i j; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc sl23M1 sl23M1, sl23M1_sq,
      Matrix.one_mul, Matrix.mul_one]
  right_inv x := by
    ext i j; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc sl23M1 sl23M1, sl23M1_sq,
      Matrix.one_mul, Matrix.mul_one]
  map_mul' x y := by
    ext i j
    have hEq : sl23M1 * (x.1 * y.1) * sl23M1 =
        (sl23M1 * x.1 * sl23M1) * (sl23M1 * y.1 * sl23M1) := by
      calc sl23M1 * (x.1 * y.1) * sl23M1
          = sl23M1 * x.1 * (1 * y.1) * sl23M1 := by simp [Matrix.mul_assoc]
        _ = sl23M1 * x.1 * ((sl23M1 * sl23M1) * y.1) * sl23M1 := by rw [sl23M1_sq]
        _ = (sl23M1 * x.1 * sl23M1) * (sl23M1 * y.1 * sl23M1) := by simp [Matrix.mul_assoc]
    exact congrArg (fun M => M i j) hEq

/-- Inner automorphism `x ↦ M₂ x M₂⁻¹` of `SL(2,3)`. -/
def sl23Aut2 : MulAut SL23 := MulAut.conj sl23M2

/-- Generator `g₁(x) = a₀ * aut₁(x)` of the holomorph subgroup `K ≅ S₃ ≤ Hol(SL(2,3))`. -/
def sl23G1 : Equiv.Perm SL23 where
  toFun x := sl23A0 * sl23Aut1 x
  invFun x := sl23Aut1.symm (sl23A0⁻¹ * x)
  left_inv x := by simp
  right_inv x := by simp

/-- Generator `g₂(x) = a₀ * aut₂(x)` of the holomorph subgroup `K ≅ S₃ ≤ Hol(SL(2,3))`. -/
def sl23G2 : Equiv.Perm SL23 where
  toFun x := sl23A0 * sl23Aut2 x
  invFun x := sl23Aut2.symm (sl23A0⁻¹ * x)
  left_inv x := by simp
  right_inv x := by simp

private lemma sl23M2_inv_mat : sl23M2⁻¹.1 = !![(1 : ZMod 3), 2; 1, 0] := by
  have hmul : sl23M2.1 * !![(1 : ZMod 3), 2; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h1 := congrArg (sl23M2⁻¹.1 * ·) hmul
  rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
  exact h1.symm

private lemma sl23G1_coe (x : SL23) :
    (sl23G1 x).1 = (sl23A0.1 * sl23M1) * x.1 * sl23M1 := by
  change sl23A0.1 * (sl23M1 * x.1 * sl23M1) = _
  simp [Matrix.mul_assoc]

private lemma sl23G2_coe (x : SL23) :
    (sl23G2 x).1 = (sl23A0.1 * sl23M2.1) * x.1 * sl23M2⁻¹.1 := by
  change sl23A0.1 * (sl23M2.1 * x.1 * sl23M2⁻¹.1) = _
  simp [Matrix.mul_assoc]

private lemma sl23G1_apply_mat (x : SL23) :
    (sl23G1 x).1 = !![x.1 0 1, x.1 0 0; 2 * x.1 1 1, 2 * x.1 1 0] := by
  rw [sl23G1_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl23A0, sl23M1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma sl23G2_apply_11 (x : SL23) : (sl23G2 x).1 1 1 = x.1 1 0 := by
  rw [sl23G2_coe, sl23M2_inv_mat]
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp [sl23A0, sl23M2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (x.1 1 0) * h3

lemma sl23G1_sq : sl23G1 * sl23G1 = 1 := by
  have hL : (sl23A0.1 * sl23M1) * (sl23A0.1 * sl23M1) = 1 := by
    change (!![(0 : ZMod 3), 1; 2, 0] * !![0, 1; 1, 0]) *
      (!![0, 1; 2, 0] * !![0, 1; 1, 0]) = 1
    ext i j; fin_cases i <;> fin_cases j <;> decide
  ext x i j
  change (sl23G1 (sl23G1 x)).1 i j = x.1 i j
  rw [sl23G1_coe, sl23G1_coe]
  have hEq : (sl23A0.1 * sl23M1) * ((sl23A0.1 * sl23M1) * x.1 * sl23M1) * sl23M1 = x.1 := by
    calc (sl23A0.1 * sl23M1) * ((sl23A0.1 * sl23M1) * x.1 * sl23M1) * sl23M1
        = ((sl23A0.1 * sl23M1) * (sl23A0.1 * sl23M1)) * x.1 * (sl23M1 * sl23M1) := by
            simp [Matrix.mul_assoc]
      _ = x.1 := by rw [hL, sl23M1_sq, Matrix.one_mul, Matrix.mul_one]
  exact congrArg (fun M => M i j) hEq

lemma sl23G2_cube : sl23G2 * sl23G2 * sl23G2 = 1 := by
  let L := sl23A0.1 * sl23M2.1
  let R := sl23M2⁻¹.1
  have hL3 : L * L * L = negOneSL23.1 := by
    change (!![(0 : ZMod 3), 1; 2, 0] * !![0, 1; 2, 1]) *
      (!![0, 1; 2, 0] * !![0, 1; 2, 1]) *
      (!![0, 1; 2, 0] * !![0, 1; 2, 1]) = !![2, 0; 0, 2]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hR3 : R * R * R = negOneSL23.1 := by
    dsimp only [R]; rw [sl23M2_inv_mat]
    change !![(1 : ZMod 3), 2; 1, 0] * !![1, 2; 1, 0] * !![1, 2; 1, 0] = !![2, 0; 0, 2]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  ext x i j
  change (sl23G2 (sl23G2 (sl23G2 x))).1 i j = x.1 i j
  rw [sl23G2_coe, sl23G2_coe, sl23G2_coe]
  have hEq : L * (L * (L * x.1 * R) * R) * R = x.1 := by
    calc L * (L * (L * x.1 * R) * R) * R
        = (L * L * L) * x.1 * (R * R * R) := by simp [Matrix.mul_assoc]
      _ = negOneSL23.1 * x.1 * negOneSL23.1 := by rw [hL3, hR3]
      _ = (negOneSL23 * x * negOneSL23).1 := rfl
      _ = x.1 := by
          rw [mul_assoc, ← negOneSL23_central, ← mul_assoc, ← sq, negOneSL23_sq, one_mul]
  exact congrArg (fun M => M i j) hEq

lemma sl23_s3_rel : sl23G1 * sl23G2 * sl23G1 = sl23G2⁻¹ := by
  have hinv : sl23G2⁻¹ = sl23G2 * sl23G2 :=
    inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using sl23G2_cube)
  rw [hinv]
  let L1 := sl23A0.1 * sl23M1
  let L2 := sl23A0.1 * sl23M2.1
  let R2 := sl23M2⁻¹.1
  have hL : L1 * L2 * L1 = L2 * L2 * negOneSL23.1 := by
    change (!![(0 : ZMod 3), 1; 2, 0] * !![0, 1; 1, 0]) *
      (!![0, 1; 2, 0] * !![0, 1; 2, 1]) *
      (!![0, 1; 2, 0] * !![0, 1; 1, 0]) =
      (!![0, 1; 2, 0] * !![0, 1; 2, 1]) *
      (!![0, 1; 2, 0] * !![0, 1; 2, 1]) * !![2, 0; 0, 2]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hR : sl23M1 * R2 * sl23M1 = negOneSL23.1 * (R2 * R2) := by
    dsimp only [R2]; rw [sl23M2_inv_mat]
    change !![(0 : ZMod 3), 1; 1, 0] * !![1, 2; 1, 0] * !![0, 1; 1, 0] =
      !![2, 0; 0, 2] * (!![1, 2; 1, 0] * !![1, 2; 1, 0])
    ext i j; fin_cases i <;> fin_cases j <;> decide
  ext x i j
  change (sl23G1 (sl23G2 (sl23G1 x))).1 i j = (sl23G2 (sl23G2 x)).1 i j
  rw [sl23G1_coe, sl23G2_coe, sl23G1_coe, sl23G2_coe, sl23G2_coe]
  have hEq : L1 * (L2 * (L1 * x.1 * sl23M1) * R2) * sl23M1 = L2 * (L2 * x.1 * R2) * R2 := by
    calc L1 * (L2 * (L1 * x.1 * sl23M1) * R2) * sl23M1
        = (L1 * L2 * L1) * x.1 * (sl23M1 * R2 * sl23M1) := by simp [Matrix.mul_assoc]
      _ = (L2 * L2 * negOneSL23.1) * x.1 * (negOneSL23.1 * (R2 * R2)) := by rw [hL, hR]
      _ = L2 * L2 * (negOneSL23 * x * negOneSL23).1 * (R2 * R2) := by
          simp [Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
      _ = L2 * L2 * x.1 * (R2 * R2) := by
          have hx : negOneSL23 * x * negOneSL23 = x := by
            rw [mul_assoc, ← negOneSL23_central, ← mul_assoc, ← sq, negOneSL23_sq, one_mul]
          rw [hx]
      _ = L2 * (L2 * x.1 * R2) * R2 := by simp [Matrix.mul_assoc]
  exact congrArg (fun M => M i j) hEq

/-- The holomorph subgroup `K = ⟨g₁, g₂⟩ ≅ S₃ ≤ Hol(SL(2,3))`. -/
def sl23K : Subgroup (Equiv.Perm SL23) := Subgroup.closure ({sl23G1, sl23G2} : Set (Equiv.Perm SL23))

/-- `sl23K` acts fixed-point-freely on `SL(2,3)`. -/
lemma sl23_no_fixed_point (x : SL23) : sl23G1 x ≠ x ∨ sl23G2 x ≠ x := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have h1m := congrArg Subtype.val h1
  rw [sl23G1_apply_mat] at h1m
  have h10 := congrArg (fun M => M 1 0) h1m
  have h2_11 : x.1 1 0 = x.1 1 1 := by
    have := congrArg (fun M : SL23 => M.1 1 1) h2
    rwa [sl23G2_apply_11] at this
  have hdet := x.2
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10
  have hd : x.1 1 1 = 0 := by linear_combination h10 + h2_11
  have hc : x.1 1 0 = 0 := by rw [h2_11, hd]
  rw [hd, hc] at hdet
  simp at hdet

/-- Explicit quotient-fixed point `x₀ ∈ SL(2,3)` whose `sl23K`-orbit is the 2-orbit `{x₀, -x₀}`. -/
def sl23X0 : SL23 := ⟨!![(1 : ZMod 3), 2; 2, 2], by rw [Matrix.det_fin_two]; decide⟩

lemma sl23G1_x0 : sl23G1 sl23X0 = negOneSL23 * sl23X0 := by
  ext i j
  rw [sl23G1_coe, Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl23A0, sl23M1, sl23X0, negOneSL23]
  fin_cases i <;> fin_cases j <;> decide

lemma sl23G2_x0 : sl23G2 sl23X0 = sl23X0 := by
  ext i j
  rw [sl23G2_coe, sl23M2_inv_mat]
  simp only [sl23A0, sl23M2, sl23X0]
  fin_cases i <;> fin_cases j <;> decide

lemma sl23G1_neg_x0 : sl23G1 (negOneSL23 * sl23X0) = sl23X0 := by
  rw [← sl23G1_x0]
  exact congrArg (fun p : Equiv.Perm SL23 => p sl23X0) sl23G1_sq

lemma sl23G2_neg_x0 : sl23G2 (negOneSL23 * sl23X0) = negOneSL23 * sl23X0 := by
  ext i j
  rw [sl23G2_coe, sl23M2_inv_mat, Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl23A0, sl23M2, sl23X0, negOneSL23]
  fin_cases i <;> fin_cases j <;> decide

/-- The `sl23K`-orbit of `sl23X0` is `{sl23X0, -sl23X0}` of exact cardinality `2`,
lifting a fixed point of `A₄ = SL(2,3)/{±I}` via the central involution `-I`. -/
theorem sl23_orbit_x0_card_two :
    (MulAction.orbit sl23K sl23X0 : Set SL23) = {sl23X0, negOneSL23 * sl23X0} ∧
      Nat.card (MulAction.orbit sl23K sl23X0) = 2 := by
  apply centralInvolution_fixedQuotient_lifts_to_twoOrbit negOneSL23 negOneSL23_ne_one sl23K sl23X0
  · intro ⟨k, hk⟩
    have hPres := closure_s3_preserves_set sl23G1_sq sl23G2_cube
      ({sl23X0, negOneSL23 * sl23X0} : Set SL23)
      (by rintro u (rfl | rfl); simp [sl23G1_x0]; simp [sl23G1_neg_x0])
      (by rintro u (rfl | rfl); simp [sl23G2_x0]; simp [sl23G2_neg_x0])
    exact hPres k hk sl23X0 (by simp)
  · exact ⟨⟨sl23G1, Subgroup.subset_closure (by simp)⟩, sl23G1_x0⟩

/-- Explicit element `y₀ ∈ SL(2,3)` fixed by `g₁`, generating the 3-orbit `{y₀, 1, a₀}`. -/
def sl23Y0 : SL23 := ⟨!![(1 : ZMod 3), 1; 1, 2], by rw [Matrix.det_fin_two]; decide⟩

lemma sl23G1_y0 : sl23G1 sl23Y0 = sl23Y0 := by
  ext i j
  rw [sl23G1_coe]
  simp only [sl23A0, sl23M1, sl23Y0]
  fin_cases i <;> fin_cases j <;> decide

lemma sl23G2_y0 : sl23G2 sl23Y0 = 1 := by
  ext i j
  rw [sl23G2_coe, sl23M2_inv_mat]
  simp only [sl23A0, sl23M2, sl23Y0, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> decide

lemma sl23G2_y0_ne : sl23G2 sl23Y0 ≠ sl23Y0 := by
  rw [sl23G2_y0]; intro h
  have h01 := congrArg (fun M : SL23 => M.1 0 1) h
  revert h01; decide

theorem sl23_orbit_y0_card_three :
    Nat.card (MulAction.orbit sl23K sl23Y0) = 3 :=
  (s3_threeOrbit_card sl23G1_sq sl23G2_cube sl23_s3_rel sl23G1_y0 sl23G2_y0_ne).2

/-- **Double-Cover Breakdown for `SL(2,3)` (`19c-ternary-3arm.md` §3.1):**
The explicit order-6 holomorph subgroup `sl23K ≅ S₃ ≤ Hol(SL(2,3))` has NO fixed point in
`SL(2,3)` AND NO prime `p` dividing every orbit size (since it has both the 2-orbit `{x₀, -x₀}`
lifting a quotient fixed point of `A₄ = SL(2,3)/{±I}` and the 3-orbit of `y₀`). -/
theorem sl23_doubleCover_breaks_dichotomy :
    (¬ ∃ x : SL23, ∀ k : sl23K, k • x = x) ∧
    (¬ ∃ p : ℕ, p.Prime ∧ ∀ x : SL23, p ∣ Nat.card (MulAction.orbit sl23K x)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    rcases sl23_no_fixed_point x with h1 | h2
    · exact h1 (hx ⟨sl23G1, Subgroup.subset_closure (by simp)⟩)
    · exact h2 (hx ⟨sl23G2, Subgroup.subset_closure (by simp)⟩)
  · rintro ⟨p, hp, hAll⟩
    have h2 : p ∣ 2 := sl23_orbit_x0_card_two.2 ▸ hAll sl23X0
    have h3 : p ∣ 3 := sl23_orbit_y0_card_three ▸ hAll sl23Y0
    have h1 : p ∣ 1 := by
      have := Nat.dvd_sub h3 h2
      simpa using this
    exact hp.ne_one (Nat.dvd_one.mp h1)

/-! ### Explicit INNER `SL(2,5)` Double-Cover Breakdown (`K ≅ S₃ ≤ SL(2,5) × SL(2,5)`) -/

def sl25U1 : SL25 := ⟨!![(0 : ZMod 5), 2; 2, 0], by rw [Matrix.det_fin_two]; decide⟩
def sl25U2 : SL25 := ⟨!![(0 : ZMod 5), 3; 3, 0], by rw [Matrix.det_fin_two]; decide⟩
def sl25T0 : SL25 := ⟨!![(0 : ZMod 5), 1; 4, 4], by rw [Matrix.det_fin_two]; decide⟩

/-- Purely INNER generator `p₁(x) = u₁ * x * u₂⁻¹` on `SL(2,5)` (`u₁, u₂ ∈ SL(2,5)`). -/
def sl25P1 : Equiv.Perm SL25 where
  toFun x := sl25U1 * x * sl25U2⁻¹
  invFun x := sl25U1⁻¹ * x * sl25U2
  left_inv x := by group
  right_inv x := by group

/-- Purely INNER generator `p₂(x) = t₀ * x * t₀⁻¹` on `SL(2,5)` (`t₀ ∈ SL(2,5)`). -/
def sl25P2 : Equiv.Perm SL25 where
  toFun x := sl25T0 * x * sl25T0⁻¹
  invFun x := sl25T0⁻¹ * x * sl25T0
  left_inv x := by group
  right_inv x := by group

lemma sl25U1_sq : sl25U1 * sl25U1 = negOneSL25 := by
  ext i j; rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl25U1, negOneSL25, negOneSL2ZMod]
  fin_cases i <;> fin_cases j <;> decide

lemma sl25U2_eq : sl25U2 = negOneSL25 * sl25U1 := by
  ext i j; rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl25U1, sl25U2, negOneSL25, negOneSL2ZMod]
  fin_cases i <;> fin_cases j <;> decide

lemma sl25U2_sq : sl25U2 * sl25U2 = negOneSL25 := by
  ext i j; rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl25U2, negOneSL25, negOneSL2ZMod]
  fin_cases i <;> fin_cases j <;> decide

lemma sl25T0_cube : sl25T0 * sl25T0 * sl25T0 = 1 := by
  ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_one]
  simp only [sl25T0]
  fin_cases i <;> fin_cases j <;> decide

lemma sl25U1_conj_T0 : sl25U1 * sl25T0 * sl25U1⁻¹ = sl25T0⁻¹ := by
  have hTinv : sl25T0⁻¹ = sl25T0 * sl25T0 :=
    inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using sl25T0_cube)
  rw [hTinv, mul_inv_eq_iff_eq_mul]
  ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl25U1, sl25T0]
  fin_cases i <;> fin_cases j <;> decide

lemma sl25P1_sq : sl25P1 * sl25P1 = 1 := by
  refine Equiv.ext fun x => ?_
  change sl25U1 * (sl25U1 * x * sl25U2⁻¹) * sl25U2⁻¹ = x
  have h1 : sl25U1 * sl25U1 = negOneSL25 := sl25U1_sq
  have h2 : sl25U2⁻¹ * sl25U2⁻¹ = negOneSL25 := by
    rw [← mul_inv_rev, sl25U2_sq]
    exact inv_eq_of_mul_eq_one_right negOneSL25_sq
  calc sl25U1 * (sl25U1 * x * sl25U2⁻¹) * sl25U2⁻¹
      = (sl25U1 * sl25U1) * x * (sl25U2⁻¹ * sl25U2⁻¹) := by group
    _ = negOneSL25 * x * negOneSL25 := by rw [h1, h2]
    _ = negOneSL25 * negOneSL25 * x := by rw [mul_assoc, ← negOneSL25_central, ← mul_assoc]
    _ = x := by rw [negOneSL25_sq, one_mul]

lemma sl25P2_cube : sl25P2 * sl25P2 * sl25P2 = 1 := by
  refine Equiv.ext fun x => ?_
  change sl25T0 * (sl25T0 * (sl25T0 * x * sl25T0⁻¹) * sl25T0⁻¹) * sl25T0⁻¹ = x
  have hinv : sl25T0⁻¹ * sl25T0⁻¹ * sl25T0⁻¹ = 1 := by
    rw [← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, sl25T0_cube, inv_one]
  calc sl25T0 * (sl25T0 * (sl25T0 * x * sl25T0⁻¹) * sl25T0⁻¹) * sl25T0⁻¹
      = (sl25T0 * sl25T0 * sl25T0) * x * (sl25T0⁻¹ * sl25T0⁻¹ * sl25T0⁻¹) := by group
    _ = x := by rw [sl25T0_cube, hinv, one_mul, mul_one]

lemma sl25_s3_rel : sl25P1 * sl25P2 * sl25P1 = sl25P2⁻¹ := by
  have hNegInv : negOneSL25⁻¹ = negOneSL25 := inv_eq_of_mul_eq_one_right negOneSL25_sq
  have hU12 : sl25U2⁻¹ * sl25T0 * sl25U2 = sl25T0⁻¹ := by
    rw [sl25U2_eq, mul_inv_rev, hNegInv]
    calc sl25U1⁻¹ * negOneSL25 * sl25T0 * (negOneSL25 * sl25U1)
        = sl25U1⁻¹ * (negOneSL25 * sl25T0) * (negOneSL25 * sl25U1) := by group
      _ = sl25U1⁻¹ * (sl25T0 * negOneSL25) * (negOneSL25 * sl25U1) := by
            rw [negOneSL25_central sl25T0]
      _ = sl25U1⁻¹ * sl25T0 * (negOneSL25 * negOneSL25) * sl25U1 := by group
      _ = sl25U1⁻¹ * sl25T0 * sl25U1 := by rw [negOneSL25_sq, mul_one]
      _ = sl25T0⁻¹ := by
            have h1 := sl25U1_conj_T0
            have hU1inv : sl25U1⁻¹ = negOneSL25 * sl25U1 := by
              apply inv_eq_of_mul_eq_one_left
              rw [mul_assoc, sl25U1_sq, negOneSL25_sq]
            rw [hU1inv] at h1 ⊢
            simpa [mul_assoc, negOneSL25_central, negOneSL25_sq] using h1
  refine Equiv.ext fun x => ?_
  change sl25U1 * (sl25T0 * (sl25U1 * x * sl25U2⁻¹) * sl25T0⁻¹) * sl25U2⁻¹ =
    sl25T0⁻¹ * x * sl25T0
  have hL : sl25U1 * sl25T0 * sl25U1 = sl25T0⁻¹ * negOneSL25 := by
    calc sl25U1 * sl25T0 * sl25U1
        = (sl25U1 * sl25T0 * sl25U1⁻¹) * (sl25U1 * sl25U1) := by group
      _ = sl25T0⁻¹ * negOneSL25 := by rw [sl25U1_conj_T0, sl25U1_sq]
  have hR : sl25U2⁻¹ * sl25T0⁻¹ * sl25U2⁻¹ = negOneSL25 * sl25T0 := by
    have h1 := congrArg (fun g => g⁻¹) hU12
    have h2 : sl25U2⁻¹ * sl25T0⁻¹ * sl25U2 = sl25T0 := by simpa [mul_assoc] using h1
    have hU2invSq : sl25U2⁻¹ * sl25U2⁻¹ = negOneSL25 := by
      rw [← mul_inv_rev, sl25U2_sq]; exact hNegInv
    calc sl25U2⁻¹ * sl25T0⁻¹ * sl25U2⁻¹
        = sl25U2⁻¹ * sl25T0⁻¹ * sl25U2 * (sl25U2⁻¹ * sl25U2⁻¹) := by group
      _ = sl25T0 * negOneSL25 := by rw [h2, hU2invSq]
      _ = negOneSL25 * sl25T0 := (negOneSL25_central sl25T0).symm
  calc sl25U1 * (sl25T0 * (sl25U1 * x * sl25U2⁻¹) * sl25T0⁻¹) * sl25U2⁻¹
      = (sl25U1 * sl25T0 * sl25U1) * x * (sl25U2⁻¹ * sl25T0⁻¹ * sl25U2⁻¹) := by group
    _ = (sl25T0⁻¹ * negOneSL25) * x * (negOneSL25 * sl25T0) := by rw [hL, hR]
    _ = sl25T0⁻¹ * (negOneSL25 * x) * (negOneSL25 * sl25T0) := by group
    _ = sl25T0⁻¹ * (x * negOneSL25) * (negOneSL25 * sl25T0) := by rw [negOneSL25_central x]
    _ = sl25T0⁻¹ * x * (negOneSL25 * negOneSL25) * sl25T0 := by group
    _ = sl25T0⁻¹ * x * sl25T0 := by rw [negOneSL25_sq, mul_one]

/-- The INNER subgroup `K = ⟨p₁, p₂⟩ ≅ S₃ ≤ SL(2,5) × SL(2,5)`. -/
def sl25K : Subgroup (Equiv.Perm SL25) := Subgroup.closure ({sl25P1, sl25P2} : Set (Equiv.Perm SL25))

private lemma zmod5_five : (5 : ZMod 5) = 0 := by decide
private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_no_3sq_eq_one (a : ZMod 5) : (3 : ZMod 5) * a ^ 2 ≠ 1 := by
  fin_cases a <;> decide

/-- Pure algebraic proof that `sl25K` acts fixed-point-freely on `SL(2,5)`:
any common fixed point forces `det x = 3 * a² = 1` in `ZMod 5`, which has no solution! -/
lemma sl25_no_fixed_point (x : SL25) : sl25P1 x ≠ x ∨ sl25P2 x ≠ x := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have h1' : sl25U1 * x = x * sl25U2 := by
    have := congrArg (· * sl25U2) h1; simpa [sl25P1, mul_assoc] using this
  have h2' : sl25T0 * x = x * sl25T0 := by
    have := congrArg (· * sl25T0) h2; simpa [sl25P2, mul_assoc] using this
  have e1_00 := congrArg (fun M : SL25 => M.1 0 0) h1'
  have e1_01 := congrArg (fun M : SL25 => M.1 0 1) h1'
  have e2_01 := congrArg (fun M : SL25 => M.1 0 1) h2'
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at e1_00 e1_01 e2_01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, sl25U1, sl25U2, sl25T0, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at e1_00 e1_01 e2_01
  have hdet := x.2
  rw [Matrix.det_fin_two] at hdet
  have h5 : (5 : ZMod 5) = 0 := zmod5_five
  have h2nz : (2 : ZMod 5) ≠ 0 := zmod5_two_ne_zero
  have hc : x.1 1 0 = -x.1 0 1 := by
    have : 2 * (x.1 1 0 + x.1 0 1) = 0 := by linear_combination e1_00 + x.1 0 1 * h5
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h2nz)
  have hd : x.1 1 1 = -x.1 0 0 := by
    have : 2 * (x.1 1 1 + x.1 0 0) = 0 := by linear_combination e1_01 + x.1 0 0 * h5
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h2nz)
  have hb : x.1 0 1 = 2 * x.1 0 0 := by
    rw [hd] at e2_01; linear_combination e2_01 + x.1 0 1 * h5
  rw [hc, hd, hb] at hdet
  have h3sq : (3 : ZMod 5) * (x.1 0 0) ^ 2 = 1 := by linear_combination hdet
  exact zmod5_no_3sq_eq_one (x.1 0 0) h3sq

/-- Explicit element `y₀ = !![0, 1; 4, 0] ∈ SL(2,5)` fixed by `p₁`, generating a 3-orbit. -/
def sl25Y0 : SL25 := ⟨!![(0 : ZMod 5), 1; 4, 0], by rw [Matrix.det_fin_two]; decide⟩

lemma sl25P1_one : sl25P1 1 = negOneSL25 := by
  change sl25U1 * 1 * sl25U2⁻¹ = negOneSL25
  rw [mul_one, sl25U2_eq, mul_inv_rev]
  have hNegInv : negOneSL25⁻¹ = negOneSL25 := inv_eq_of_mul_eq_one_right negOneSL25_sq
  rw [hNegInv, ← mul_assoc, mul_inv_cancel, one_mul]

lemma sl25P1_neg_one : sl25P1 negOneSL25 = 1 := by
  rw [← sl25P1_one]
  exact congrArg (fun p : Equiv.Perm SL25 => p 1) sl25P1_sq

lemma sl25P2_one : sl25P2 1 = 1 := by
  change sl25T0 * 1 * sl25T0⁻¹ = 1; group

lemma sl25P2_neg_one : sl25P2 negOneSL25 = negOneSL25 := by
  change sl25T0 * negOneSL25 * sl25T0⁻¹ = negOneSL25
  rw [← negOneSL25_central sl25T0, mul_assoc, mul_inv_cancel, mul_one]

/-- The `sl25K`-orbit of `1 ∈ SL(2,5)` is `{1, -I}` of exact cardinality `2`,
lifting the identity fixed point of `A₅ = SL(2,5)/{±I}` via the central involution `-I`. -/
theorem sl25_orbit_one_card_two :
    (MulAction.orbit sl25K (1 : SL25) : Set SL25) = {1, negOneSL25} ∧
      Nat.card (MulAction.orbit sl25K (1 : SL25)) = 2 := by
  simpa [mul_one] using
    centralInvolution_fixedQuotient_lifts_to_twoOrbit negOneSL25 negOneSL25_ne_one sl25K (1 : SL25)
      (fun ⟨k, hk⟩ => by
        have hPres := closure_s3_preserves_set sl25P1_sq sl25P2_cube
          ({(1 : SL25), negOneSL25 * 1} : Set SL25)
          (by rintro u (rfl | rfl); simp [sl25P1_one]; simp [sl25P1_neg_one])
          (by rintro u (rfl | rfl); simp [sl25P2_one]; simp [sl25P2_neg_one])
        exact hPres k hk 1 (by simp))
      ⟨⟨sl25P1, Subgroup.subset_closure (by simp)⟩, by simpa using sl25P1_one⟩

lemma sl25P1_y0 : sl25P1 sl25Y0 = sl25Y0 := by
  change sl25U1 * sl25Y0 * sl25U2⁻¹ = sl25Y0
  rw [mul_inv_eq_iff_eq_mul]
  ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl25U1, sl25U2, sl25Y0]
  fin_cases i <;> fin_cases j <;> decide

lemma sl25P2_y0_ne : sl25P2 sl25Y0 ≠ sl25Y0 := by
  intro h
  have h' : sl25T0 * sl25Y0 = sl25Y0 * sl25T0 := by
    have := congrArg (· * sl25T0) h; simpa [sl25P2, mul_assoc] using this
  have h01 := congrArg (fun M : SL25 => M.1 0 1) h'
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h01
  simp only [sl25T0, sl25Y0] at h01
  revert h01; decide

theorem sl25_orbit_y0_card_three :
    Nat.card (MulAction.orbit sl25K sl25Y0) = 3 :=
  (s3_threeOrbit_card sl25P1_sq sl25P2_cube sl25_s3_rel sl25P1_y0 sl25P2_y0_ne).2

/-- **INNER Double-Cover Breakdown for `SL(2,5)` (`19c-ternary-3arm.md` §3.1):**
The explicit purely INNER order-6 subgroup `sl25K ≅ S₃ ≤ SL(2,5) × SL(2,5)` has NO fixed point
in `SL(2,5)` AND NO prime `p` dividing every orbit size (since it has both the identity-coset
2-orbit `{1, -I}` and the 3-orbit of `y₀`). -/
theorem sl25_doubleCover_inner_breaks_dichotomy :
    (¬ ∃ x : SL25, ∀ k : sl25K, k • x = x) ∧
    (¬ ∃ p : ℕ, p.Prime ∧ ∀ x : SL25, p ∣ Nat.card (MulAction.orbit sl25K x)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    rcases sl25_no_fixed_point x with h1 | h2
    · exact h1 (hx ⟨sl25P1, Subgroup.subset_closure (by simp)⟩)
    · exact h2 (hx ⟨sl25P2, Subgroup.subset_closure (by simp)⟩)
  · rintro ⟨p, hp, hAll⟩
    have h2 : p ∣ 2 := sl25_orbit_one_card_two.2 ▸ hAll 1
    have h3 : p ∣ 3 := sl25_orbit_y0_card_three ▸ hAll sl25Y0
    have h1 : p ∣ 1 := by
      have := Nat.dvd_sub h3 h2
      simpa using this
    exact hp.ne_one (Nat.dvd_one.mp h1)

/-! ==========================================================================
## Section 3: First 5-Cut Borromean `Θ(5,5,5)` Sharp `d = 1 → 2` Theorem
========================================================================== -/

/-! ### Part (a): General Complementary-Scope & Common-Cut Entailment (All Fields, All Dimensions, Even Singular!) -/

/-- **General Complementary-Scope Factorization:**
On ANY hypergraph `(E, L, inc)`, if `A, B : Finset E` partition `Finset.univ` (`Disjoint A B`
and `A ∪ B = Finset.univ`), then `boundaryLegs inc A = boundaryLegs inc B` and the full
contraction `evalFullTNK inc T ∅` factors identically as the inner product of the sub-contractions
`evalSubTNK inc T A O` and `evalSubTNK inc T B O` over the shared boundary `O = boundaryLegs inc A`.
Works for arbitrary wire dimensions and arbitrary singular/zero tensors over every field `K`. -/
lemma evalFullTNK_split_complementary {K E L : Type} [Field K] [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A B : Finset E) (hDisj : Disjoint A B) (hUnion : A ∪ B = Finset.univ)
    (x : LegAssign Dom ∅) :
    let O := boundaryLegs inc A
    evalFullTNK inc T ∅ x =
      ∑ y : LegAssign Dom O, evalSubTNK inc T A O y * evalSubTNK inc T B O y := by
  intro O
  have hMemB : ∀ e : E, e ∈ B ↔ e ∉ A := fun e => by
    constructor
    · intro hB hA; exact Finset.disjoint_left.mp hDisj hA hB
    · intro hNA
      have : e ∈ A ∪ B := by rw [hUnion]; exact Finset.mem_univ e
      exact (Finset.mem_union.mp this).resolve_left hNA
  let U : Finset L := (Finset.univ : Finset E).biUnion inc
  let IA : Finset L := (A.biUnion inc) \ O
  let IB : Finset L := (B.biUnion inc) \ O
  have hO_sub_A : O ⊆ A.biUnion inc := fun l hl => by
    simp only [O, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_biUnion.mpr hl.1
  have hO_sub_B : O ⊆ B.biUnion inc := fun l hl => by
    simp only [O, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rcases hl.2 with ⟨e, heNA, hel⟩
    exact Finset.mem_biUnion.mpr ⟨e, (hMemB e).mpr heNA, hel⟩
  have hIA_not_B : ∀ l ∈ IA, l ∉ B.biUnion inc := fun l hl hB => by
    have hlA : l ∈ A.biUnion inc := (Finset.mem_sdiff.mp hl).1
    have hlNO : l ∉ O := (Finset.mem_sdiff.mp hl).2
    apply hlNO
    simp only [O, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.mem_biUnion.mp hlA, ?_⟩
    rcases Finset.mem_biUnion.mp hB with ⟨e, heB, hel⟩
    exact ⟨e, (hMemB e).mp heB, hel⟩
  have hU_mem : ∀ l ∈ U, l ∈ O ∨ l ∈ IA ∨ l ∈ IB := fun l hl => by
    rcases Finset.mem_biUnion.mp hl with ⟨e, _, hel⟩
    by_cases hO : l ∈ O
    · exact Or.inl hO
    · by_cases hA : e ∈ A
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, hA, hel⟩, hO⟩))
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨e, (hMemB e).mpr hA, hel⟩, hO⟩))
  let eSplit : LegAssign Dom (U \ ∅) ≃ LegAssign Dom O × LegAssign Dom IA × LegAssign Dom IB :=
    { toFun := fun w =>
        (fun l => w ⟨l.1, Finset.mem_sdiff.mpr
            ⟨Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ A) (hO_sub_A l.2),
             Finset.notMem_empty _⟩⟩,
         fun l => w ⟨l.1, Finset.mem_sdiff.mpr
            ⟨Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ A)
              (Finset.mem_sdiff.mp l.2).1, Finset.notMem_empty _⟩⟩,
         fun l => w ⟨l.1, Finset.mem_sdiff.mpr
            ⟨Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ B)
              (Finset.mem_sdiff.mp l.2).1, Finset.notMem_empty _⟩⟩)
      invFun := fun ⟨y, wA, wB⟩ l =>
        if hO : l.1 ∈ O then y ⟨l.1, hO⟩
        else if hA : l.1 ∈ IA then wA ⟨l.1, hA⟩
        else wB ⟨l.1, by
          rcases hU_mem l.1 (Finset.mem_sdiff.mp l.2).1 with h1 | h2 | h3
          · exact absurd h1 hO
          · exact absurd h2 hA
          · exact h3⟩
      left_inv := fun w => by
        funext l
        by_cases hO : l.1 ∈ O
        · simp [hO]
        · by_cases hA : l.1 ∈ IA
          · simp [hO, hA]
          · simp [hO, hA]
      right_inv := fun ⟨y, wA, wB⟩ => by
        refine Prod.ext (funext fun l => by simp [l.2]) (Prod.ext ?_ ?_)
        · funext l
          have hNO : l.1 ∉ O := (Finset.mem_sdiff.mp l.2).2
          simp [hNO, l.2]
        · funext l
          have hNO : l.1 ∉ O := (Finset.mem_sdiff.mp l.2).2
          have hNIA : l.1 ∉ IA := fun hIA => hIA_not_B l.1 hIA (Finset.mem_sdiff.mp l.2).1
          simp [hNO, hNIA] }
  unfold evalFullTNK evalSubTNK
  change (∑ w : LegAssign Dom (U \ ∅), _) = _
  rw [← Fintype.sum_equiv eSplit.symm
    (fun p : LegAssign Dom O × LegAssign Dom IA × LegAssign Dom IB =>
      (∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then p.1 ⟨l.val, h⟩
        else p.2.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
      (∏ e : B, T e.val (fun l =>
        if h : l.val ∈ O then p.1 ⟨l.val, h⟩
        else p.2.2 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)))
    _]
  · simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  · intro ⟨y, wA, wB⟩
    let fFull : E → K := fun e =>
      T e (fun l =>
        if h : l.val ∈ (∅ : Finset L) then x ⟨l.val, h⟩
        else (eSplit.symm (y, wA, wB))
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, l.2⟩, h⟩⟩)
    let fA : A → K := fun e =>
      T e.val (fun l =>
        if h : l.val ∈ O then y ⟨l.val, h⟩
        else wA ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)
    let fB : B → K := fun e =>
      T e.val (fun l =>
        if h : l.val ∈ O then y ⟨l.val, h⟩
        else wB ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)
    change (∏ e : A, fA e) * (∏ e : B, fB e) = ∏ e : (Finset.univ : Finset E), fFull e.val
    have hA_eq : (∏ e : A, fA e) = ∏ e : A, fFull e.val := by
      apply Finset.prod_congr rfl; intro e _
      dsimp only [fA, fFull]
      congr 1; funext l
      simp only [Finset.notMem_empty, ↓reduceDIte, eSplit, Equiv.coe_fn_symm_mk]
      by_cases hO : l.1 ∈ O
      · simp [hO]
      · have hIA : l.1 ∈ IA := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩
        simp [hO, hIA]
    have hB_eq : (∏ e : B, fB e) = ∏ e : B, fFull e.val := by
      apply Finset.prod_congr rfl; intro e _
      dsimp only [fB, fFull]
      congr 1; funext l
      simp only [Finset.notMem_empty, ↓reduceDIte, eSplit, Equiv.coe_fn_symm_mk]
      by_cases hO : l.1 ∈ O
      · simp [hO]
      · have hNIA : l.1 ∉ IA := fun hIA =>
          hIA_not_B l.1 hIA (Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩)
        simp [hO, hNIA]
    rw [hA_eq, hB_eq, Finset.prod_coe_sort A fFull, Finset.prod_coe_sort B fFull,
      Finset.prod_coe_sort (Finset.univ : Finset E) fFull, ← hUnion, Finset.prod_union hDisj]

/-- If a premise set `P` contains complementary scopes `A, B ∈ P` (`Disjoint A B`, `A ∪ B = univ`),
then `HyperTNEntailsK K inc (exactPremSet inc P)` holds over EVERY field `K` (and hence
`¬ TwinLE K inc P d` for every dimension `d`, even for arbitrary singular/zero tensors!). -/
theorem complementaryScopes_hyperTNEntailsK (K : Type) [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (P : Finset (Finset E))
    (A B : Finset E) (hA : A ∈ P) (hB : B ∈ P)
    (hDisj : Disjoint A B) (hUnion : A ∪ B = Finset.univ) :
    HyperTNEntailsK K inc (exactPremSet inc P) := by
  have hBdry : boundaryLegs inc B = boundaryLegs inc A := by
    ext l
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hMemB : ∀ e : E, e ∈ B ↔ e ∉ A := fun e => by
      constructor
      · intro hb ha; exact Finset.disjoint_left.mp hDisj ha hb
      · intro hna
        have : e ∈ A ∪ B := by rw [hUnion]; exact Finset.mem_univ e
        exact (Finset.mem_union.mp this).resolve_left hna
    simp_rw [hMemB, not_not]
    exact and_comm
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₁ T₂ hAgree
  funext x
  rw [evalFullTNK_split_complementary inc T₁ A B hDisj hUnion x,
      evalFullTNK_split_complementary inc T₂ A B hDisj hUnion x]
  have h1 := hAgree A hA
  have h2 := hAgree B hB
  rw [hBdry] at h2
  rw [h1, h2]

/-- **Common-Cut Entailment on Any `r`-Arm `Θ` Graph:**
If `P : MultiArmThetaProblem r armLen` shares a common cut `c ∈ P.srcPrems ∩ P.snkPrems`,
then `multiSrcScope c` and `multiSnkScope c` partition `Finset.univ`, so `P` entails
unconditionally over EVERY field `K` (and has zero separating twins at every dimension `d`,
including arbitrary singular/zero maps!). -/
theorem commonCut_hyperTNEntailsK (K : Type) [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    (P : MultiArmThetaProblem r armLen) (c : ∀ a : Fin r, Fin (armLen a + 1))
    (hSrc : c ∈ P.srcPrems) (hSnk : c ∈ P.snkPrems) :
    HyperTNEntailsK K (multiArmThetaInc r armLen)
      (exactPremSet (multiArmThetaInc r armLen) P.toPremSet) := by
  apply complementaryScopes_hyperTNEntailsK K (multiArmThetaInc r armLen) P.toPremSet
    (multiSrcScope c) (multiSnkScope c)
  · simp only [MultiArmThetaProblem.toPremSet, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨c, hSrc, rfl⟩)
  · simp only [MultiArmThetaProblem.toPremSet, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨c, hSnk, rfl⟩
  · rw [Finset.disjoint_left]
    intro e heSrc heSnk
    cases e with
    | src => simp [multiSnkScope] at heSnk
    | snk => simp [multiSrcScope] at heSrc
    | site a k =>
      simp only [multiSrcScope, multiSnkScope, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_univ, Finset.mem_image, Finset.mem_filter, true_and, reduceCtorEq, false_or] at heSrc heSnk
      rcases heSrc with ⟨a', k', hk', hEq⟩
      rcases heSnk with ⟨a'', k'', hk'', hEq'⟩
      cases hEq; cases hEq'
      omega
  · ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    cases e with
    | src => left; simp [multiSrcScope]
    | snk => right; simp [multiSnkScope]
    | site a k =>
      by_cases hk : k.val < (c a).val
      · left
        simp only [multiSrcScope, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_image, Finset.mem_filter, true_and, reduceCtorEq, false_or]
        exact ⟨a, k, hk, rfl⟩
      · right
        simp only [multiSnkScope, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_image, Finset.mem_filter, true_and, reduceCtorEq, false_or]
        exact ⟨a, k, Nat.le_of_not_lt hk, rfl⟩

/-- 2-arm projection of a 3-arm separate-hub problem obtained by dropping arm `drop : Fin 3`. -/
def projectTwoArm {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (drop : Fin 3) :
    MultiArmThetaProblem 2 (fun i => armLen (drop.succAbove i)) where
  armLen_pos i := P.armLen_pos (drop.succAbove i)
  intervals := ∅
  intervals_lt := by simp
  srcPrems := P.srcPrems.image (fun s i => s (drop.succAbove i))
  snkPrems := P.snkPrems.image (fun t i => t (drop.succAbove i))

/-! ### Part (b): General Dimension-1 Orbit-Product Collapse (Even Singular, Every Field!) -/

/-- Uniform `(n + 1)`-cut 3-arm menu generated by two permutations `σ, τ : Equiv.Perm (Fin (n + 1))`:
`L = {(i, i, i)}` and `R = {(i, σ i, τ i)}`. -/
def permMenu3Problem (n : ℕ) (hn : 0 < n) (σ τ : Equiv.Perm (Fin (n + 1))) :
    MultiArmThetaProblem 3 (fun _ => n) where
  armLen_pos _ := hn
  intervals := ∅
  intervals_lt := by simp
  srcPrems := Finset.univ.image (fun i : Fin (n + 1) => fun _ : Fin 3 => i)
  snkPrems := Finset.univ.image (fun i : Fin (n + 1) => ![i, σ i, τ i])

private lemma multiSrcScope_prod {K : Type} [CommMonoid K] {r : ℕ} {armLen : Fin r → ℕ}
    (v : MultiArmSite r armLen → K) (c : ∀ a : Fin r, Fin (armLen a + 1)) :
    (∏ e ∈ multiSrcScope c, v e) =
      v .src * ∏ a : Fin r, ∏ k ∈ Finset.univ.filter (fun k : Fin (armLen a) => k.val < (c a).val),
        v (.site a k) := by
  unfold multiSrcScope
  rw [Finset.prod_insert (by simp)]
  congr 1
  rw [Finset.prod_biUnion]
  · apply Finset.prod_congr rfl; intro a _
    rw [Finset.prod_image (fun k₁ _ k₂ _ h => by cases h; rfl)]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e heA heB
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
    rcases heA with ⟨k₁, _, rfl⟩
    rcases heB with ⟨k₂, _, hEq⟩
    cases hEq; exact hab rfl

private lemma multiSnkScope_prod {K : Type} [CommMonoid K] {r : ℕ} {armLen : Fin r → ℕ}
    (v : MultiArmSite r armLen → K) (c : ∀ a : Fin r, Fin (armLen a + 1)) :
    (∏ e ∈ multiSnkScope c, v e) =
      v .snk * ∏ a : Fin r, ∏ k ∈ Finset.univ.filter (fun k : Fin (armLen a) => (c a).val ≤ k.val),
        v (.site a k) := by
  unfold multiSnkScope
  rw [Finset.prod_insert (by simp)]
  congr 1
  rw [Finset.prod_biUnion]
  · apply Finset.prod_congr rfl; intro a _
    rw [Finset.prod_image (fun k₁ _ k₂ _ h => by cases h; rfl)]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e heA heB
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
    rcases heA with ⟨k₁, _, rfl⟩
    rcases heB with ⟨k₂, _, hEq⟩
    cases hEq; exact hab rfl

private lemma multiFull_prod {K : Type} [CommMonoid K] {r : ℕ} {armLen : Fin r → ℕ}
    (v : MultiArmSite r armLen → K) :
    (∏ e : MultiArmSite r armLen, v e) =
      v .src * v .snk * ∏ a : Fin r, ∏ k : Fin (armLen a), v (.site a k) := by
  let c0 : ∀ a : Fin r, Fin (armLen a + 1) := fun _ => 0
  have hDisj : Disjoint (multiSrcScope c0) (multiSnkScope c0) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    cases e with
    | src => simp [multiSnkScope] at h2
    | snk => simp [multiSrcScope] at h1
    | site a k => simp [multiSrcScope, c0] at h1
  have hUnion : multiSrcScope c0 ∪ multiSnkScope c0 = Finset.univ := by
    ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    cases e with
    | src => left; simp [multiSrcScope]
    | snk => right; simp [multiSnkScope]
    | site a k =>
      right; simp only [multiSnkScope, c0, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_image, Finset.mem_filter, true_and, reduceCtorEq, false_or]
      exact ⟨a, k, Nat.zero_le _, rfl⟩
  rw [← hUnion, Finset.prod_union hDisj, multiSrcScope_prod, multiSnkScope_prod]
  have hSrc0 : ∀ a : Fin r,
      Finset.univ.filter (fun k : Fin (armLen a) => k.val < (c0 a).val) = ∅ := fun a => by
    ext k; simp [c0]
  have hSnk0 : ∀ a : Fin r,
      Finset.univ.filter (fun k : Fin (armLen a) => (c0 a).val ≤ k.val) = Finset.univ := fun a => by
    ext k; simp [c0]
  simp only [hSrc0, hSnk0, Finset.prod_empty, Finset.prod_const_one, mul_one]
  rw [mul_assoc]

private lemma orbit_prod_eq_full_pow {K : Type} [CommMonoid K] {n : ℕ}
    (σ τ : Equiv.Perm (Fin (n + 1))) (O : Finset (Fin (n + 1)))
    (hσO : ∀ i ∈ O, σ i ∈ O) (hτO : ∀ i ∈ O, τ i ∈ O)
    (v : MultiArmSite 3 (fun _ => n) → K) :
    (∏ i ∈ O, (∏ e ∈ multiSrcScope (fun _ : Fin 3 => i), v e) *
              (∏ e ∈ multiSnkScope (![i, σ i, τ i]), v e)) =
      (∏ e : MultiArmSite 3 (fun _ => n), v e) ^ O.card := by
  let armPre : Fin 3 → Fin (n + 1) → K := fun a i =>
    ∏ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), v (.site a k)
  let armSuf : Fin 3 → Fin (n + 1) → K := fun a i =>
    ∏ k ∈ Finset.univ.filter (fun k : Fin n => i.val ≤ k.val), v (.site a k)
  have hArmFull : ∀ (a : Fin 3) (i : Fin (n + 1)),
      armPre a i * armSuf a i = ∏ k : Fin n, v (.site a k) := fun a i => by
    dsimp only [armPre, armSuf]
    rw [← Finset.prod_union]
    · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    · rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hReindex : ∀ (π : Equiv.Perm (Fin (n + 1))) (hπ : ∀ i ∈ O, π i ∈ O) (f : Fin (n + 1) → K),
      (∏ i ∈ O, f (π i)) = ∏ i ∈ O, f i := fun π hπ f => by
    refine Finset.prod_bij (fun i _ => π i) (fun i hi => hπ i hi)
      (fun _ _ _ _ h => π.injective h) ?_ (fun _ _ => rfl)
    intro y hy
    have hInjOn : Set.InjOn π (O : Set (Fin (n + 1))) := fun _ _ _ _ h => π.injective h
    have hImg : O.image π = O :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hπ)
        (by rw [Finset.card_image_of_injOn hInjOn])
    have hy' : y ∈ O.image π := hImg.symm ▸ hy
    rcases Finset.mem_image.mp hy' with ⟨x, hx, hxy⟩
    exact ⟨x, hx, hxy⟩
  have hStep : ∀ i : Fin (n + 1),
      (∏ e ∈ multiSrcScope (fun _ : Fin 3 => i), v e) *
        (∏ e ∈ multiSnkScope (![i, σ i, τ i]), v e) =
      (v .src * v .snk) *
        (armPre 0 i * armSuf 0 i) *
        (armPre 1 i * armSuf 1 (σ i)) *
        (armPre 2 i * armSuf 2 (τ i)) := fun i => by
    rw [multiSrcScope_prod, multiSnkScope_prod, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [armPre, armSuf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    ac_rfl
  simp_rw [hStep]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
  rw [hReindex σ hσO (armSuf 1), hReindex τ hτO (armSuf 2)]
  rw [Finset.prod_const, Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  simp_rw [hArmFull, Finset.prod_const, multiFull_prod, Fin.prod_univ_three]
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  ac_rfl

/-- **Zero Dimension-1 Twins for Any `permMenu3Problem` with Coprime 2- and 3-Invariant Sets (Even Singular!):**
Over EVERY field `K` (every characteristic, arbitrary singular/zero tensors), if `σ, τ` stabilize
a subset `O₂` of size `2` and a subset `O₃` of size `3`, then `Z₀² = Z₁²` and `Z₀³ = Z₁³`, forcing
`Z₀ = Z₁`. Hence `¬ TwinLE K (multiArmThetaInc 3 (fun _ => n)) (permMenu3Problem n hn σ τ).toPremSet 1`! -/
theorem s3Menu_no_dim1_twin (K : Type) [Field K] {n : ℕ} (hn : 0 < n)
    (σ τ : Equiv.Perm (Fin (n + 1)))
    (O₂ O₃ : Finset (Fin (n + 1)))
    (hO₂_card : O₂.card = 2) (hO₂_σ : ∀ i ∈ O₂, σ i ∈ O₂) (hO₂_τ : ∀ i ∈ O₂, τ i ∈ O₂)
    (hO₃_card : O₃.card = 3) (hO₃_σ : ∀ i ∈ O₃, σ i ∈ O₃) (hO₃_τ : ∀ i ∈ O₃, τ i ∈ O₃) :
    ¬ TwinLE K (multiArmThetaInc 3 (fun _ => n)) (permMenu3Problem n hn σ τ).toPremSet 1 := by
  rintro ⟨Dom, hF, hD, hCard, T₁, T₂, hAgree, hSep⟩
  by_cases hEmpty : ∃ l : MultiArmLeg 3 (fun _ => n), IsEmpty (Dom l)
  · rcases hEmpty with ⟨⟨a, j⟩, hE⟩
    have hLegMem : (⟨a, j⟩ : MultiArmLeg 3 (fun _ => n)) ∈
        (Finset.univ : Finset (MultiArmSite 3 (fun _ => n))).biUnion (multiArmThetaInc 3 (fun _ => n)) := by
      refine Finset.mem_biUnion.mpr ?_
      by_cases hj : j.val = 0
      · refine ⟨.src, Finset.mem_univ _, ?_⟩
        simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext hj.symm))⟩
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
        have hjlt : j.val < n + 1 := j.isLt
        have hlt : j.val - 1 < n := by omega
        refine ⟨.site a ⟨j.val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
        simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]
        right
        have hSucc : (⟨j.val - 1, hlt⟩ : Fin n).succ = j := Fin.ext (by simp; omega)
        exact Sigma.ext rfl (heq_of_eq hSucc.symm)
    have hEmptyAssign : IsEmpty (LegAssign Dom
        (((Finset.univ : Finset (MultiArmSite 3 (fun _ => n))).biUnion
          (multiArmThetaInc 3 (fun _ => n))) \ ∅)) :=
      ⟨fun w => hE.false (w ⟨⟨a, j⟩, Finset.mem_sdiff.mpr ⟨hLegMem, Finset.notMem_empty _⟩⟩)⟩
    apply hSep; funext x
    simp [evalFullTNK, evalSubTNK, Finset.univ_eq_empty]
  · push Not at hEmpty
    have hCard1 : ∀ l, Fintype.card (Dom l) = 1 := fun l => by
      have hpos : 0 < Fintype.card (Dom l) := Fintype.card_pos_iff.mpr (hEmpty l)
      have hle : Fintype.card (Dom l) ≤ 1 := hCard l
      omega
    let eDom : ∀ l, Dom l ≃ PUnit := fun l => Fintype.equivOfCardEq (by simp [hCard1 l])
    let T₁' : ∀ e : MultiArmSite 3 (fun _ => n),
        HNTensorK K (fun _ => PUnit) (multiArmThetaInc 3 (fun _ => n) e) :=
      fun e x => T₁ e (fun l => (eDom l.1).symm (x l))
    let T₂' : ∀ e : MultiArmSite 3 (fun _ => n),
        HNTensorK K (fun _ => PUnit) (multiArmThetaInc 3 (fun _ => n) e) :=
      fun e x => T₂ e (fun l => (eDom l.1).symm (x l))
    let v₁ : MultiArmSite 3 (fun _ => n) → K := fun e => T₁' e (fun _ => PUnit.unit)
    let v₂ : MultiArmSite 3 (fun _ => n) → K := fun e => T₂' e (fun _ => PUnit.unit)
    have hScopeEq : ∀ A ∈ (permMenu3Problem n hn σ τ).toPremSet,
        (∏ e ∈ A, v₁ e) = ∏ e ∈ A, v₂ e := fun A hA => by
      have h1 := evalSubTNK_domEquiv (multiArmThetaInc 3 (fun _ => n))
        (fun l => (eDom l).symm) T₁ A
        (boundaryLegs (multiArmThetaInc 3 (fun _ => n)) A) (fun _ => PUnit.unit)
      have h2 := evalSubTNK_domEquiv (multiArmThetaInc 3 (fun _ => n))
        (fun l => (eDom l).symm) T₂ A
        (boundaryLegs (multiArmThetaInc 3 (fun _ => n)) A) (fun _ => PUnit.unit)
      have hEq : evalSubTNK (multiArmThetaInc 3 (fun _ => n)) T₁' A
          (boundaryLegs (multiArmThetaInc 3 (fun _ => n)) A) (fun _ => PUnit.unit) =
        evalSubTNK (multiArmThetaInc 3 (fun _ => n)) T₂' A
          (boundaryLegs (multiArmThetaInc 3 (fun _ => n)) A) (fun _ => PUnit.unit) := by
        rw [show T₁' = fun e y => T₁ e (fun l => (eDom l.val).symm (y l)) from rfl,
            show T₂' = fun e y => T₂ e (fun l => (eDom l.val).symm (y l)) from rfl, h1, h2]
        exact congrFun (hAgree A hA) _
      simpa only [evalSubTNK_dim1] using hEq
    have hSrcEq : ∀ i : Fin (n + 1),
        (∏ e ∈ multiSrcScope (fun _ : Fin 3 => i), v₁ e) =
        (∏ e ∈ multiSrcScope (fun _ : Fin 3 => i), v₂ e) := fun i =>
      hScopeEq _ (by
        simp only [MultiArmThetaProblem.toPremSet, permMenu3Problem, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨fun _ => i, ⟨i, rfl⟩, rfl⟩))
    have hSnkEq : ∀ i : Fin (n + 1),
        (∏ e ∈ multiSnkScope (![i, σ i, τ i]), v₁ e) =
        (∏ e ∈ multiSnkScope (![i, σ i, τ i]), v₂ e) := fun i =>
      hScopeEq _ (by
        simp only [MultiArmThetaProblem.toPremSet, permMenu3Problem, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨![i, σ i, τ i], ⟨i, rfl⟩, rfl⟩)
    let Z₁ : K := ∏ e : MultiArmSite 3 (fun _ => n), v₁ e
    let Z₂ : K := ∏ e : MultiArmSite 3 (fun _ => n), v₂ e
    have hPow2 : Z₁ ^ 2 = Z₂ ^ 2 := by
      rw [← hO₂_card, ← orbit_prod_eq_full_pow σ τ O₂ hO₂_σ hO₂_τ v₁,
          ← orbit_prod_eq_full_pow σ τ O₂ hO₂_σ hO₂_τ v₂]
      exact Finset.prod_congr rfl fun i _ => by rw [hSrcEq i, hSnkEq i]
    have hPow3 : Z₁ ^ 3 = Z₂ ^ 3 := by
      rw [← hO₃_card, ← orbit_prod_eq_full_pow σ τ O₃ hO₃_σ hO₃_τ v₁,
          ← orbit_prod_eq_full_pow σ τ O₃ hO₃_σ hO₃_τ v₂]
      exact Finset.prod_congr rfl fun i _ => by rw [hSrcEq i, hSnkEq i]
    have hZeq : Z₁ = Z₂ := by
      by_cases h0 : Z₁ = 0
      · rw [h0, zero_pow (by decide)] at hPow2
        exact h0.trans (eq_zero_of_pow_eq_zero hPow2.symm).symm
      · have hsq_ne : Z₁ ^ 2 ≠ 0 := pow_ne_zero 2 h0
        have hmul : Z₁ * Z₁ ^ 2 = Z₂ * Z₁ ^ 2 := by
          calc Z₁ * Z₁ ^ 2 = Z₁ ^ 3 := by ring
            _ = Z₂ ^ 3 := hPow3
            _ = Z₂ * Z₂ ^ 2 := by ring
            _ = Z₂ * Z₁ ^ 2 := by rw [hPow2]
        exact mul_right_cancel₀ hsq_ne hmul
    apply hSep; funext x
    have h1 := evalSubTNK_domEquiv (multiArmThetaInc 3 (fun _ => n))
      (fun l => (eDom l).symm) T₁ Finset.univ ∅ (fun l => eDom l.1 (x l))
    have h2 := evalSubTNK_domEquiv (multiArmThetaInc 3 (fun _ => n))
      (fun l => (eDom l).symm) T₂ Finset.univ ∅ (fun l => eDom l.1 (x l))
    have hSubEq : (fun l : ↥(∅ : Finset (MultiArmLeg 3 (fun _ => n))) =>
        (eDom l.1).symm (eDom l.1 (x l))) = x := funext fun l => (eDom l.1).symm_apply_apply (x l)
    rw [hSubEq] at h1 h2
    change evalSubTNK (multiArmThetaInc 3 (fun _ => n)) T₁ Finset.univ ∅ x =
      evalSubTNK (multiArmThetaInc 3 (fun _ => n)) T₂ Finset.univ ∅ x
    rw [← h1, ← h2, evalSubTNK_dim1, evalSubTNK_dim1]
    exact hZeq

/-! ### Exact 5-Cut Borromean `Θ(5,5,5)` Menu -/

/-- Involutive permutation `σ₅ = (0 1)(2 3)(4)` on `Fin 5`. -/
def sigma5 : Equiv.Perm (Fin 5) where
  toFun := ![1, 0, 3, 2, 4]
  invFun := ![1, 0, 3, 2, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Order-3 permutation `τ₅ = (0)(1)(2 4 3)` on `Fin 5`. -/
def tau5 : Equiv.Perm (Fin 5) where
  toFun := ![0, 1, 4, 2, 3]
  invFun := ![0, 1, 3, 4, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Arm lengths `4` on each of the 3 arms (so `Fin 5` cuts per arm: `Θ(5,5,5)`). -/
def borromean5ArmLen : Fin 3 → ℕ := fun _ => 4

/-- The 5-cut Borromean `Θ(5,5,5)` separate-hub problem (`19c-ternary-3arm.md` §3.2):
`L₅ = {(0,0,0), (1,1,1), (2,2,2), (3,3,3), (4,4,4)}`,
`R₅ = {(0,1,0), (1,0,1), (2,3,4), (3,2,2), (4,4,3)}`. -/
def borromean5Problem : MultiArmThetaProblem 3 borromean5ArmLen :=
  permMenu3Problem 4 (by decide) sigma5 tau5

lemma borromean5_src_snk_disjoint :
    Disjoint borromean5Problem.srcPrems borromean5Problem.snkPrems := by
  rw [Finset.disjoint_left]
  intro c hcL hcR
  change c ∈ Finset.univ.image (fun i : Fin 5 => fun _ : Fin 3 => i) at hcL
  change c ∈ Finset.univ.image (fun i : Fin 5 => ![i, sigma5 i, tau5 i]) at hcR
  rcases Finset.mem_image.mp hcL with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hcR with ⟨j, _, hj⟩
  have h0 : j = i := congrFun hj 0
  have h1 : sigma5 j = i := congrFun hj 1
  have h2 : tau5 j = i := congrFun hj 2
  subst h0
  fin_cases j <;> simp [sigma5, tau5] at h1 h2

/-- **Part (a) — Pairwise 2-Arm Entailment (`19c-ternary-3arm.md` Theorem 3.1(1)):**
Every 2-arm projection of `borromean5Problem` (dropping any arm `drop : Fin 3`) shares a
common cut (`(2, 2)` on arms `(1, 2)`, `(0, 0)` on arms `(0, 2)`, `(4, 4)` on arms `(0, 1)`),
and therefore entails unconditionally over EVERY field `K` (and has ZERO separating twins at
EVERY dimension `d`, even arbitrary singular/zero maps!). -/
theorem borromean5_all_twoArm_projections_entail (K : Type) [Field K] (drop : Fin 3) :
    HyperTNEntailsK K
      (multiArmThetaInc 2 (fun i => borromean5ArmLen (drop.succAbove i)))
      (exactPremSet (multiArmThetaInc 2 (fun i => borromean5ArmLen (drop.succAbove i)))
        (projectTwoArm borromean5Problem drop).toPremSet) ∧
    (∀ d : ℕ, ¬ TwinLE K
      (multiArmThetaInc 2 (fun i => borromean5ArmLen (drop.succAbove i)))
      (projectTwoArm borromean5Problem drop).toPremSet d) := by
  have hEnt : HyperTNEntailsK K
      (multiArmThetaInc 2 (fun i => borromean5ArmLen (drop.succAbove i)))
      (exactPremSet (multiArmThetaInc 2 (fun i => borromean5ArmLen (drop.succAbove i)))
        (projectTwoArm borromean5Problem drop).toPremSet) := by
    fin_cases drop
    · -- drop = 0 (arms 1, 2): common cut (2, 2) from L(2,2,2) and R(3,2,2)
      refine commonCut_hyperTNEntailsK K (projectTwoArm borromean5Problem 0) (fun _ => 2) ?_ ?_
      · refine Finset.mem_image.mpr ⟨fun _ => 2, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, rfl⟩
      · refine Finset.mem_image.mpr
          ⟨![3, sigma5 3, tau5 3], Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩, funext fun i => ?_⟩
        fin_cases i <;> rfl
    · -- drop = 1 (arms 0, 2): common cut (0, 0) from L(0,0,0) and R(0,1,0)
      refine commonCut_hyperTNEntailsK K (projectTwoArm borromean5Problem 1) (fun _ => 0) ?_ ?_
      · refine Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, rfl⟩
      · refine Finset.mem_image.mpr
          ⟨![0, sigma5 0, tau5 0], Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, funext fun i => ?_⟩
        fin_cases i <;> rfl
    · -- drop = 2 (arms 0, 1): common cut (4, 4) from L(4,4,4) and R(4,4,3)
      refine commonCut_hyperTNEntailsK K (projectTwoArm borromean5Problem 2) (fun _ => 4) ?_ ?_
      · refine Finset.mem_image.mpr ⟨fun _ => 4, Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩, rfl⟩
      · refine Finset.mem_image.mpr
          ⟨![4, sigma5 4, tau5 4], Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩, funext fun i => ?_⟩
        fin_cases i <;> rfl
  exact ⟨hEnt, fun d hT => hT.not_hyperTNEntailsK hEnt⟩

/-- **Part (b) — Zero Dimension-1 Twins (Even Singular!) (`19c-ternary-3arm.md` Theorem 3.1(2)):**
Over EVERY field `K` (every characteristic, including arbitrary singular/zero maps), there are
ZERO separating twins at dimension `d = 1` on `borromean5Problem`. -/
theorem borromean5_no_dim1_twin (K : Type) [Field K] :
    ¬ TwinLE K (multiArmThetaInc 3 borromean5ArmLen) borromean5Problem.toPremSet 1 :=
  s3Menu_no_dim1_twin K (by decide) sigma5 tau5
    ({0, 1} : Finset (Fin 5)) ({2, 3, 4} : Finset (Fin 5))
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ### Part (c): Exact `Q₈` Witness at Shape `(1, 2, 2)` Over Any Ring with `I² = -1` (`ℤ[i]`, `ℚ(i)`, `ℂ`) -/

/-- Explicit quaternion group `Q₈ = {±1, ±i, ±j, ±k}`. -/
inductive Q8 : Type
  | one | negOne | qi | negI | qj | negJ | qk | negK
  deriving DecidableEq

/-- Multiplication table of `Q₈`. -/
def q8Mul : Q8 → Q8 → Q8
  | .one, y => y
  | .negOne, .one => .negOne | .negOne, .negOne => .one
  | .negOne, .qi => .negI | .negOne, .negI => .qi
  | .negOne, .qj => .negJ | .negOne, .negJ => .qj
  | .negOne, .qk => .negK | .negOne, .negK => .qk
  | .qi, .one => .qi | .qi, .negOne => .negI
  | .qi, .qi => .negOne | .qi, .negI => .one
  | .qi, .qj => .qk | .qi, .negJ => .negK
  | .qi, .qk => .negJ | .qi, .negK => .qj
  | .negI, .one => .negI | .negI, .negOne => .qi
  | .negI, .qi => .one | .negI, .negI => .negOne
  | .negI, .qj => .negK | .negI, .negJ => .qk
  | .negI, .qk => .qj | .negI, .negK => .negJ
  | .qj, .one => .qj | .qj, .negOne => .negJ
  | .qj, .qi => .negK | .qj, .negI => .qk
  | .qj, .qj => .negOne | .qj, .negJ => .one
  | .qj, .qk => .qi | .qj, .negK => .negI
  | .negJ, .one => .negJ | .negJ, .negOne => .qj
  | .negJ, .qi => .qk | .negJ, .negI => .negK
  | .negJ, .qj => .one | .negJ, .negJ => .negOne
  | .negJ, .qk => .negI | .negJ, .negK => .qi
  | .qk, .one => .qk | .qk, .negOne => .negK
  | .qk, .qi => .qj | .qk, .negI => .negJ
  | .qk, .qj => .negI | .qk, .negJ => .qi
  | .qk, .qk => .negOne | .qk, .negK => .one
  | .negK, .one => .negK | .negK, .negOne => .qk
  | .negK, .qi => .negJ | .negK, .negI => .qj
  | .negK, .qj => .qi | .negK, .negJ => .negI
  | .negK, .qk => .one | .negK, .negK => .negOne

/-- Inverse map of `Q₈`. -/
def q8Inv : Q8 → Q8
  | .one => .one | .negOne => .negOne
  | .qi => .negI | .negI => .qi
  | .qj => .negJ | .negJ => .qj
  | .qk => .negK | .negK => .qk

instance instGroupQ8 : Group Q8 where
  mul := q8Mul
  one := .one
  inv := q8Inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- 1D character `χ_j : Q₈ →* GL(1, R)` sending `{1, -1, j, -j} ↦ 1` and `{i, -i, k, -k} ↦ -1`. -/
def q8ChiJVal (R : Type) [CommRing R] : Q8 → R
  | .one => 1 | .negOne => 1 | .qi => -1 | .negI => -1
  | .qj => 1 | .negJ => 1 | .qk => -1 | .negK => -1

def q8ChiJMat (R : Type) [CommRing R] (g : Q8) : Matrix (Fin 1) (Fin 1) R :=
  !![q8ChiJVal R g]

lemma q8ChiJMat_mul (R : Type) [CommRing R] (a b : Q8) :
    q8ChiJMat R (a * b) = q8ChiJMat R a * q8ChiJMat R b := by
  ext i j; fin_cases i; fin_cases j
  change q8ChiJMat R (q8Mul a b) 0 0 = (q8ChiJMat R a * q8ChiJMat R b) 0 0
  cases a <;> cases b <;>
    simp [q8ChiJMat, q8ChiJVal, q8Mul, Matrix.mul_apply]

def q8ChiJ (R : Type) [CommRing R] : Q8 →* Matrix.GeneralLinearGroup (Fin 1) R where
  toFun g :=
    { val := q8ChiJMat R g
      inv := q8ChiJMat R g⁻¹
      val_inv := by
        rw [← q8ChiJMat_mul, mul_inv_cancel]
        ext i j; fin_cases i; fin_cases j; simp [q8ChiJMat, q8ChiJVal]
      inv_val := by
        rw [← q8ChiJMat_mul, inv_mul_cancel]
        ext i j; fin_cases i; fin_cases j; simp [q8ChiJMat, q8ChiJVal] }
  map_one' := by ext i j; fin_cases i; fin_cases j; simp [q8ChiJMat, q8ChiJVal]
  map_mul' a b := by ext i j; exact congrArg (fun M => M i j) (q8ChiJMat_mul R a b)

/-- Faithful 2D Pauli/quaternion representation `ρ₂ : Q₈ →* GL(2, R)` over any commutative ring `R`
equipped with `I : R` satisfying `I * I = -1`. -/
def q8Rep2Mat (R : Type) [CommRing R] (I : R) : Q8 → Matrix (Fin 2) (Fin 2) R
  | .one => !![1, 0; 0, 1]
  | .negOne => !![-1, 0; 0, -1]
  | .qi => !![I, 0; 0, -I]
  | .negI => !![-I, 0; 0, I]
  | .qj => !![0, 1; -1, 0]
  | .negJ => !![0, -1; 1, 0]
  | .qk => !![0, I; I, 0]
  | .negK => !![0, -I; -I, 0]

lemma q8Rep2Mat_mul (R : Type) [CommRing R] (I : R) (hI : I * I = -1) (a b : Q8) :
    q8Rep2Mat R I (a * b) = q8Rep2Mat R I a * q8Rep2Mat R I b := by
  ext i j
  change q8Rep2Mat R I (q8Mul a b) i j = (q8Rep2Mat R I a * q8Rep2Mat R I b) i j
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    simp [q8Rep2Mat, q8Mul, Matrix.mul_apply, Fin.sum_univ_two, hI]

def q8Rep2 (R : Type) [CommRing R] (I : R) (hI : I * I = -1) :
    Q8 →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun g :=
    { val := q8Rep2Mat R I g
      inv := q8Rep2Mat R I g⁻¹
      val_inv := by
        rw [← q8Rep2Mat_mul R I hI, mul_inv_cancel]
        ext i j; fin_cases i <;> fin_cases j <;> simp [q8Rep2Mat]
      inv_val := by
        rw [← q8Rep2Mat_mul R I hI, inv_mul_cancel]
        ext i j; fin_cases i <;> fin_cases j <;> simp [q8Rep2Mat] }
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Rep2Mat]
  map_mul' a b := by ext i j; exact congrArg (fun M => M i j) (q8Rep2Mat_mul R I hI a b)

/-- Wire dimensions `(1, 2, 2)` of the sharp Borromean `Q₈` witness. -/
abbrev q8Shape : Fin 3 → Type
  | 0 => Fin 1
  | 1 => Fin 2
  | 2 => Fin 2

instance instFintypeQ8Shape : ∀ a : Fin 3, Fintype (q8Shape a)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype (Fin 2))

instance instDecidableEqQ8Shape : ∀ a : Fin 3, DecidableEq (q8Shape a)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | 1 => inferInstanceAs (DecidableEq (Fin 2))
  | 2 => inferInstanceAs (DecidableEq (Fin 2))

lemma q8Shape_card_le_two (a : Fin 3) : Fintype.card (q8Shape a) ≤ 2 := by
  fin_cases a <;> decide

/-- The 3-arm representation `(χ_j, ρ₂, ρ₂)` of `Q₈³` on wire dimensions `(1, 2, 2)`. -/
def q8Rep3 (R : Type) [CommRing R] (I : R) (hI : I * I = -1) :
    ∀ a : Fin 3, Q8 →* Matrix.GeneralLinearGroup (q8Shape a) R
  | 0 => q8ChiJ R
  | 1 => q8Rep2 R I hI
  | 2 => q8Rep2 R I hI

/-- Exact `Q₈` arm labels on `Fin 5` (`19c-ternary-3arm.md` Theorem 3.1(4)):
`a = (1, k, j, k, 1)`, `b = (1, -1, 1, k, i)`, `c = (1, 1, 1, -i, j)`. -/
def q8ArmLabel : ∀ _ : Fin 3, Fin 5 → Q8
  | 0 => ![.one, .qk, .qj, .qk, .one]
  | 1 => ![.one, .negOne, .one, .qk, .qi]
  | 2 => ![.one, .one, .one, .negI, .qj]

/-- Exact source hub vector `L₀ = L₁` on `Fin 1 × Fin 2 × Fin 2`:
`(0,0) ↦ I`, `(0,1) ↦ 1`, `(1,0) ↦ -I`, `(1,1) ↦ 1`. -/
def borromeanL (R : Type) [CommRing R] (I : R) (x : ∀ a : Fin 3, q8Shape a) : R :=
  match x 1, x 2 with
  | 0, 0 => I
  | 0, 1 => 1
  | 1, 0 => -I
  | 1, 1 => 1

/-- Exact sink hub covector `R₁` on `Fin 1 × Fin 2 × Fin 2`:
`(0,0) ↦ 0`, `(0,1) ↦ -I`, `(1,0) ↦ 1`, `(1,1) ↦ 0`. -/
def borromeanR1 (R : Type) [CommRing R] (I : R) (x : ∀ a : Fin 3, q8Shape a) : R :=
  match x 1, x 2 with
  | 0, 0 => 0
  | 0, 1 => -I
  | 1, 0 => 1
  | 1, 1 => 0

/-- Exact sink hub covector `R₀ = -R₁` on `Fin 1 × Fin 2 × Fin 2`. -/
def borromeanR0 (R : Type) [CommRing R] (I : R) (x : ∀ a : Fin 3, q8Shape a) : R :=
  -(borromeanR1 R I x)

/-- Helper to expand `∑ y : ∀ a : Fin 3, q8Shape a, f y` into the 4 explicit `(p, q) ∈ Fin 2 × Fin 2` terms. -/
private lemma sum_q8Shape {R : Type} [AddCommMonoid R] (f : (∀ a : Fin 3, q8Shape a) → R) :
    (∑ y : ∀ a : Fin 3, q8Shape a, f y) =
      f (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0) +
      f (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 1) +
      f (fun a => match a with | 0 => 0 | 1 => 1 | 2 => 0) +
      f (fun a => match a with | 0 => 0 | 1 => 1 | 2 => 1) := by
  let e : (Fin 2 × Fin 2) ≃ (∀ a : Fin 3, q8Shape a) :=
    { toFun := fun ⟨p, q⟩ a => match a with | 0 => 0 | 1 => p | 2 => q
      invFun := fun y => (y 1, y 2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun y => by
        funext a; fin_cases a
        · exact Subsingleton.elim _ _
        · rfl
        · rfl }
  rw [← Fintype.sum_equiv e (fun pq => f (e pq)) f (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_mk, add_assoc]

/-- **Zero Left-Cut Residuals (All 5 Cuts):**
Over ANY commutative ring `R` with `I * I = -1`, every left cut `i : Fin 5` satisfies
`(χ_j(a_i) ⊗ ρ₂(b_i) ⊗ ρ₂(c_i)) L₁ = L₀` identically (residual = `0`). -/
theorem borromean5_q8_zero_src_residual (R : Type) [CommRing R] (I : R) (hI : I * I = -1)
    (i : Fin 5) :
    multiRectKron (fun a : Fin 3 => (q8Rep3 R I hI a (q8ArmLabel a i)).1) (borromeanL R I) =
      borromeanL R I := by
  funext x
  have hx0 : x 0 = 0 := Subsingleton.elim _ _
  generalize hx1 : x 1 = p
  generalize hx2 : x 2 = q
  unfold multiRectKron borromeanL
  rw [sum_q8Shape]
  simp only [Fin.prod_univ_three, hx0, hx1, hx2]
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
    simp [q8Rep3, q8ChiJ, q8ChiJMat, q8ChiJVal, q8Rep2, q8Rep2Mat, q8ArmLabel, hI]

/-- **Zero Right-Cut Residuals (Inverse Action Form for `matRepTwin_of_equivariant`, All 5 Cuts):**
Over ANY commutative ring `R` with `I * I = -1`, every right cut `i : Fin 5` satisfies
`multiRectKronR R₁ (ρ(h(t_i))⁻¹) = R₀` identically (residual = `0`). -/
theorem borromean5_q8_zero_snk_inv_residual (R : Type) [CommRing R] (I : R) (hI : I * I = -1)
    (i : Fin 5) :
    multiRectKronR (borromeanR1 R I)
        (fun a : Fin 3 => (q8Rep3 R I hI a (q8ArmLabel a (![i, sigma5 i, tau5 i] a)))⁻¹.1) =
      borromeanR0 R I := by
  funext x
  have hx0 : x 0 = 0 := Subsingleton.elim _ _
  generalize hx1 : x 1 = p
  generalize hx2 : x 2 = q
  unfold multiRectKronR borromeanR0 borromeanR1
  rw [sum_q8Shape]
  simp only [Fin.prod_univ_three, hx0, hx1, hx2]
  have hInv : ∀ (a : Fin 3) (g : Q8), (q8Rep3 R I hI a g)⁻¹.1 = (q8Rep3 R I hI a (q8Inv g)).1 :=
    fun a g => by rw [← map_inv]; rfl
  simp_rw [hInv]
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
    simp [q8Rep3, q8ChiJ, q8ChiJMat, q8ChiJVal, q8Rep2, q8Rep2Mat, q8ArmLabel,
      sigma5, tau5, q8Inv, hI]

/-- **Zero Right-Cut Residuals (Direct Action Form `R₀ ∘ ρ(h(t_i)) = R₁`, All 5 Cuts):** -/
theorem borromean5_q8_zero_snk_residual (R : Type) [CommRing R] (I : R) (hI : I * I = -1)
    (i : Fin 5) :
    multiRectKronR (borromeanR0 R I)
        (fun a : Fin 3 => (q8Rep3 R I hI a (q8ArmLabel a (![i, sigma5 i, tau5 i] a))).1) =
      borromeanR1 R I := by
  funext x
  have hx0 : x 0 = 0 := Subsingleton.elim _ _
  generalize hx1 : x 1 = p
  generalize hx2 : x 2 = q
  unfold multiRectKronR borromeanR0 borromeanR1
  rw [sum_q8Shape]
  simp only [Fin.prod_univ_three, hx0, hx1, hx2]
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
    simp [q8Rep3, q8ChiJ, q8ChiJMat, q8ChiJVal, q8Rep2, q8Rep2Mat, q8ArmLabel,
      sigma5, tau5, hI]

/-- **Exact Target Contractions & Gap `4 * I ≠ 0`:**
Over ANY commutative ring `R` with `I * I = -1`, `Z₀ = 2 * I`, `Z₁ = -2 * I`, and
`Z₀ - Z₁ = 4 * I` (which is nonzero whenever `(4 : R) ≠ 0`). -/
theorem borromean5_q8_target_gap (R : Type) [CommRing R] (I : R) (hI : I * I = -1) :
    dotProduct (borromeanR0 R I) (borromeanL R I) = 2 * I ∧
    dotProduct (borromeanR1 R I) (borromeanL R I) = -(2 * I) ∧
    dotProduct (borromeanR0 R I) (borromeanL R I) -
      dotProduct (borromeanR1 R I) (borromeanL R I) = 4 * I ∧
    ((4 : R) ≠ 0 → dotProduct (borromeanR0 R I) (borromeanL R I) ≠
      dotProduct (borromeanR1 R I) (borromeanL R I)) := by
  have hZ1 : dotProduct (borromeanR1 R I) (borromeanL R I) = -(2 * I) := by
    unfold dotProduct
    rw [sum_q8Shape]
    simp [borromeanR1, borromeanL]
    ring
  have hZ0 : dotProduct (borromeanR0 R I) (borromeanL R I) = 2 * I := by
    unfold dotProduct
    rw [sum_q8Shape]
    simp [borromeanR0, borromeanR1, borromeanL]
    ring
  refine ⟨hZ0, hZ1, by rw [hZ0, hZ1]; ring, ?_⟩
  intro h4 hEq
  rw [hZ0, hZ1] at hEq
  have h4I : (4 : R) * I = 0 := by linear_combination hEq
  have hNeg4 : -(4 : R) = 0 := by
    calc -(4 : R) = (4 : R) * (I * I) := by rw [hI]; ring
      _ = ((4 : R) * I) * I := by ring
      _ = 0 := by rw [h4I, zero_mul]
  exact h4 (neg_eq_zero.mp hNeg4)

/-- **Field-Generic `InvTwinLE K borromean5Problem 2` Theorem:**
Over EVERY field `K` containing `I` with `I² = -1` and `4 ≠ 0` (in particular `ℚ(i)` and `ℂ`),
the exact `Q₈` shape-`(1, 2, 2)` witness yields `InvTwinLE K borromean5Problem 2`. -/
theorem borromean5_q8_invTwinLE_two (K : Type) [Field K] (I : K) (hI : I * I = -1)
    (h4 : (4 : K) ≠ 0) :
    InvTwinLE K borromean5Problem 2 := by
  refine matRepTwin_of_equivariant (K := K) (G := fun _ => Q8) (D := q8Shape)
    q8Shape_card_le_two borromean5Problem q8ArmLabel
    (fun iv hiv => absurd hiv (Finset.notMem_empty _))
    (q8Rep3 K I hI) (borromeanL K I) (borromeanL K I) (borromeanR0 K I) (borromeanR1 K I)
    ?_ ?_ ((borromean5_q8_target_gap K I hI).2.2.2 h4)
  · intro s hs
    change s ∈ Finset.univ.image (fun i : Fin 5 => fun _ : Fin 3 => i) at hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact borromean5_q8_zero_src_residual K I hI i
  · intro t ht
    change t ∈ Finset.univ.image (fun i : Fin 5 => ![i, sigma5 i, tau5 i]) at ht
    rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
    exact borromean5_q8_zero_snk_inv_residual K I hI i

/-! ### Explicit Instantiations Over `ℤ[i]`, `ℚ(i)`, and `ℂ` -/

/-- The Gaussian integers `ℤ[i]`. -/
@[ext]
structure GaussianInt19 where
  re : ℤ
  im : ℤ
deriving DecidableEq

instance : Zero GaussianInt19 := ⟨⟨0, 0⟩⟩
instance : One GaussianInt19 := ⟨⟨1, 0⟩⟩
instance : Add GaussianInt19 := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg GaussianInt19 := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub GaussianInt19 := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul GaussianInt19 := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : NatCast GaussianInt19 := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GaussianInt19 := ⟨fun n => ⟨n, 0⟩⟩

@[simp] private lemma gi_zero_re : (0 : GaussianInt19).re = 0 := rfl
@[simp] private lemma gi_zero_im : (0 : GaussianInt19).im = 0 := rfl
@[simp] private lemma gi_one_re : (1 : GaussianInt19).re = 1 := rfl
@[simp] private lemma gi_one_im : (1 : GaussianInt19).im = 0 := rfl
@[simp] private lemma gi_add_re (a b : GaussianInt19) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma gi_add_im (a b : GaussianInt19) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma gi_neg_re (a : GaussianInt19) : (-a).re = -a.re := rfl
@[simp] private lemma gi_neg_im (a : GaussianInt19) : (-a).im = -a.im := rfl
@[simp] private lemma gi_sub_re (a b : GaussianInt19) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma gi_sub_im (a b : GaussianInt19) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma gi_mul_re (a b : GaussianInt19) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private lemma gi_mul_im (a b : GaussianInt19) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] private lemma gi_natCast_re (n : ℕ) : (n : GaussianInt19).re = n := rfl
@[simp] private lemma gi_natCast_im (n : ℕ) : (n : GaussianInt19).im = 0 := rfl
@[simp] private lemma gi_intCast_re (n : ℤ) : (n : GaussianInt19).re = n := rfl
@[simp] private lemma gi_intCast_im (n : ℤ) : (n : GaussianInt19).im = 0 := rfl

instance : CommRing GaussianInt19 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> simp; omega

/-- The imaginary unit `i ∈ ℤ[i]`. -/
def GaussianInt19.I : GaussianInt19 := ⟨0, 1⟩

lemma GaussianInt19.I_mul_I : GaussianInt19.I * GaussianInt19.I = -1 := by
  ext <;> simp [GaussianInt19.I]

lemma GaussianInt19.four_ne_zero : (4 : GaussianInt19) ≠ 0 := by
  intro h
  have hre : (4 : GaussianInt19).re = (0 : GaussianInt19).re := congrArg GaussianInt19.re h
  change (4 : ℤ) = 0 at hre
  omega

/-- Exact `ℤ[i]` witness: zero premise residuals on all 5 left & 5 right cuts, gap `4i ≠ 0`. -/
theorem borromean5_q8_witness_gaussianInt :
    (∀ i : Fin 5,
      multiRectKron (fun a : Fin 3 =>
          (q8Rep3 GaussianInt19 GaussianInt19.I GaussianInt19.I_mul_I a (q8ArmLabel a i)).1)
        (borromeanL GaussianInt19 GaussianInt19.I) =
      borromeanL GaussianInt19 GaussianInt19.I) ∧
    (∀ i : Fin 5,
      multiRectKronR (borromeanR0 GaussianInt19 GaussianInt19.I)
        (fun a : Fin 3 =>
          (q8Rep3 GaussianInt19 GaussianInt19.I GaussianInt19.I_mul_I a
            (q8ArmLabel a (![i, sigma5 i, tau5 i] a))).1) =
      borromeanR1 GaussianInt19 GaussianInt19.I) ∧
    dotProduct (borromeanR0 GaussianInt19 GaussianInt19.I)
      (borromeanL GaussianInt19 GaussianInt19.I) -
    dotProduct (borromeanR1 GaussianInt19 GaussianInt19.I)
      (borromeanL GaussianInt19 GaussianInt19.I) = 4 * GaussianInt19.I ∧
    dotProduct (borromeanR0 GaussianInt19 GaussianInt19.I)
      (borromeanL GaussianInt19 GaussianInt19.I) ≠
    dotProduct (borromeanR1 GaussianInt19 GaussianInt19.I)
      (borromeanL GaussianInt19 GaussianInt19.I) :=
  ⟨borromean5_q8_zero_src_residual GaussianInt19 GaussianInt19.I GaussianInt19.I_mul_I,
   borromean5_q8_zero_snk_residual GaussianInt19 GaussianInt19.I GaussianInt19.I_mul_I,
   (borromean5_q8_target_gap GaussianInt19 GaussianInt19.I GaussianInt19.I_mul_I).2.2.1,
   (borromean5_q8_target_gap GaussianInt19 GaussianInt19.I GaussianInt19.I_mul_I).2.2.2
     GaussianInt19.four_ne_zero⟩

/-- The Gaussian rationals `ℚ(i)`. -/
@[ext]
structure GaussianRat19 where
  re : ℚ
  im : ℚ
deriving DecidableEq

instance : Zero GaussianRat19 := ⟨⟨0, 0⟩⟩
instance : One GaussianRat19 := ⟨⟨1, 0⟩⟩
instance : Add GaussianRat19 := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg GaussianRat19 := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub GaussianRat19 := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul GaussianRat19 := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : Inv GaussianRat19 := ⟨fun z =>
  let n := z.re * z.re + z.im * z.im
  ⟨z.re / n, -z.im / n⟩⟩
instance : NatCast GaussianRat19 := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GaussianRat19 := ⟨fun n => ⟨n, 0⟩⟩
instance : NNRatCast GaussianRat19 := ⟨fun q => ⟨(q : ℚ), 0⟩⟩
instance : RatCast GaussianRat19 := ⟨fun q => ⟨q, 0⟩⟩

@[simp] private lemma gr_zero_re : (0 : GaussianRat19).re = 0 := rfl
@[simp] private lemma gr_zero_im : (0 : GaussianRat19).im = 0 := rfl
@[simp] private lemma gr_one_re : (1 : GaussianRat19).re = 1 := rfl
@[simp] private lemma gr_one_im : (1 : GaussianRat19).im = 0 := rfl
@[simp] private lemma gr_add_re (a b : GaussianRat19) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma gr_add_im (a b : GaussianRat19) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma gr_neg_re (a : GaussianRat19) : (-a).re = -a.re := rfl
@[simp] private lemma gr_neg_im (a : GaussianRat19) : (-a).im = -a.im := rfl
@[simp] private lemma gr_sub_re (a b : GaussianRat19) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma gr_sub_im (a b : GaussianRat19) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma gr_mul_re (a b : GaussianRat19) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private lemma gr_mul_im (a b : GaussianRat19) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] private lemma gr_inv_re (a : GaussianRat19) : a⁻¹.re = a.re / (a.re * a.re + a.im * a.im) := rfl
@[simp] private lemma gr_inv_im (a : GaussianRat19) : a⁻¹.im = -a.im / (a.re * a.re + a.im * a.im) := rfl
@[simp] private lemma gr_natCast_re (n : ℕ) : (n : GaussianRat19).re = n := rfl
@[simp] private lemma gr_natCast_im (n : ℕ) : (n : GaussianRat19).im = 0 := rfl
@[simp] private lemma gr_intCast_re (n : ℤ) : (n : GaussianRat19).re = n := rfl
@[simp] private lemma gr_intCast_im (n : ℤ) : (n : GaussianRat19).im = 0 := rfl
@[simp] private lemma gr_nnratCast_re (q : ℚ≥0) : (q : GaussianRat19).re = (q : ℚ) := rfl
@[simp] private lemma gr_nnratCast_im (q : ℚ≥0) : (q : GaussianRat19).im = 0 := rfl
@[simp] private lemma gr_ratCast_re (q : ℚ) : (q : GaussianRat19).re = q := rfl
@[simp] private lemma gr_ratCast_im (q : ℚ) : (q : GaussianRat19).im = 0 := rfl

instance : Field GaussianRat19 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  qsmul := (Rat.cast · * ·)
  nnqsmul := (NNRat.cast · * ·)
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> simp
  nnratCast_def q := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    ext
    · change (q : ℚ) = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) * (q.den : ℚ) + 0 * 0)) -
        0 * (-0 / ((q.den : ℚ) * (q.den : ℚ) + 0 * 0))
      have hq : (q.num : ℚ) / (q.den : ℚ) = (q : ℚ) := (NNRat.cast_def q).symm
      conv_lhs => rw [← hq]
      field_simp; ring
    · change (0 : ℚ) = (q.num : ℚ) * (-0 / ((q.den : ℚ) * (q.den : ℚ) + 0 * 0)) +
        0 * ((q.den : ℚ) / ((q.den : ℚ) * (q.den : ℚ) + 0 * 0))
      ring
  ratCast_def q := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    ext
    · change q = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) * (q.den : ℚ) + 0 * 0)) -
        0 * (-0 / ((q.den : ℚ) * (q.den : ℚ) + 0 * 0))
      have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      conv_lhs => rw [← hq]
      field_simp; ring
    · change (0 : ℚ) = (q.num : ℚ) * (-0 / ((q.den : ℚ) * (q.den : ℚ) + 0 * 0)) +
        0 * ((q.den : ℚ) / ((q.den : ℚ) * (q.den : ℚ) + 0 * 0))
      ring
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg GaussianRat19.re h; simp at this⟩
  mul_inv_cancel a ha := by
    have hnorm : a.re * a.re + a.im * a.im ≠ 0 := by
      intro h0
      have hre : 0 ≤ a.re * a.re := mul_self_nonneg a.re
      have him : 0 ≤ a.im * a.im := mul_self_nonneg a.im
      have hre0 : a.re * a.re = 0 := by linarith
      have him0 : a.im * a.im = 0 := by linarith
      exact ha (GaussianRat19.ext (mul_self_eq_zero.mp hre0) (mul_self_eq_zero.mp him0))
    ext
    · simp only [gr_mul_re, gr_inv_re, gr_inv_im, gr_one_re]
      have hnorm' : a.re ^ 2 + a.im ^ 2 ≠ 0 := by simpa [sq] using hnorm
      field_simp [hnorm, hnorm']
      ring
    · simp only [gr_mul_im, gr_inv_re, gr_inv_im, gr_one_im]
      field_simp [hnorm]; ring
  inv_zero := by ext <;> simp
  nnqsmul_def := fun _ _ => rfl
  qsmul_def := fun _ _ => rfl

/-- The imaginary unit `i ∈ ℚ(i)`. -/
def GaussianRat19.I : GaussianRat19 := ⟨0, 1⟩

lemma GaussianRat19.I_mul_I : GaussianRat19.I * GaussianRat19.I = -1 := by
  ext <;> simp [GaussianRat19.I]

lemma GaussianRat19.four_ne_zero : (4 : GaussianRat19) ≠ 0 := by
  intro h
  have hre : (4 : GaussianRat19).re = (0 : GaussianRat19).re := congrArg GaussianRat19.re h
  change (4 : ℚ) = 0 at hre
  norm_num at hre

/-- Exact `ℚ(i)` width-2 invertible twin on `borromean5Problem`. -/
theorem borromean5_q8_invTwinLE_two_gaussianRat :
    InvTwinLE GaussianRat19 borromean5Problem 2 :=
  borromean5_q8_invTwinLE_two GaussianRat19 GaussianRat19.I GaussianRat19.I_mul_I
    GaussianRat19.four_ne_zero

/-- Exact `ℂ` width-2 invertible twin on `borromean5Problem`. -/
theorem borromean5_q8_invTwinLE_two_complex :
    InvTwinLE ℂ borromean5Problem 2 :=
  borromean5_q8_invTwinLE_two ℂ Complex.I Complex.I_mul_I (by norm_num)

/-- **Sharp `d = 1 → 2` Separation on `borromean5Problem` Over `ℂ` (and `ℚ(i)`):** -/
theorem borromean5_sharp_d1_to_d2 :
    (∀ (K : Type) [Field K], ¬ TwinLE K (multiArmThetaInc 3 borromean5ArmLen) borromean5Problem.toPremSet 1) ∧
    InvTwinLE GaussianRat19 borromean5Problem 2 ∧
    TwinLE GaussianRat19 (multiArmThetaInc 3 borromean5ArmLen) borromean5Problem.toPremSet 2 ∧
    InvTwinLE ℂ borromean5Problem 2 ∧
    TwinLE ℂ (multiArmThetaInc 3 borromean5ArmLen) borromean5Problem.toPremSet 2 :=
  ⟨borromean5_no_dim1_twin,
   borromean5_q8_invTwinLE_two_gaussianRat,
   borromean5_q8_invTwinLE_two_gaussianRat.toTwinLE,
   borromean5_q8_invTwinLE_two_complex,
   borromean5_q8_invTwinLE_two_complex.toTwinLE⟩

/-! ==========================================================================
## Section 4: Part (d) — General `S₃`-Equivariant Pullback to 24-Cut `SL(2,3)`
and 120-Cut `SL(2,5)` & Master Four-Part Theorem
========================================================================== -/

/-- **General `S₃`-Equivariant Map to `Fin 5`:**
Every fixed-point-free `S₃`-set `(X, σ, τ)` (with `σ² = 1`, `τ³ = 1`, `σ τ σ = τ⁻¹`, and no
common fixed point) admits an `S₃`-equivariant map `π : X → Fin 5` intertwining `(σ, τ)` with
`(sigma5, tau5)`.
- Every 2-orbit `{r, σ r}` maps onto `{0, 1}`.
- Every 3-orbit `{y, τ y, τ² y}` (with `σ y = y`) maps onto `{4, 3, 2}`.
- Every free 6-orbit `{r, τ r, τ² r} ⊔ {σ r, σ τ r, σ τ² r}` collapses its two `⟨τ⟩`-orbits
  equivariantly onto `{0, 1}`. -/
theorem exists_s3_equivariant_map_to_fin5 {X : Type*} (σ τ : Equiv.Perm X)
    (hσ2 : σ * σ = 1) (hτ3 : τ * τ * τ = 1) (hRel : σ * τ * σ = τ⁻¹)
    (hNoFix : ∀ x : X, σ x ≠ x ∨ τ x ≠ x) :
    ∃ π : X → Fin 5, (∀ x, π (σ x) = sigma5 (π x)) ∧ (∀ x, π (τ x) = tau5 (π x)) := by
  classical
  have hσ_ap : ∀ u : X, σ (σ u) = u := fun u => congrArg (fun p : Equiv.Perm X => p u) hσ2
  have hτ_ap : ∀ u : X, τ (τ (τ u)) = u := fun u => congrArg (fun p : Equiv.Perm X => p u) hτ3
  have hτ_inv : τ⁻¹ = τ * τ := inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using hτ3)
  have hστ : ∀ u : X, σ (τ u) = τ (τ (σ u)) := fun u => by
    have h1 : σ * τ = τ⁻¹ * σ := by
      have := congrArg (· * σ) hRel; simpa [mul_assoc, hσ2] using this
    rw [hτ_inv] at h1
    exact congrArg (fun p : Equiv.Perm X => p u) h1
  have hτσ : ∀ u : X, τ (σ u) = σ (τ (τ u)) := fun u => by
    calc τ (σ u) = σ (σ (τ (σ u))) := (hσ_ap _).symm
      _ = σ (τ (τ (σ (σ u)))) := by rw [hστ]
      _ = σ (τ (τ u)) := by rw [hσ_ap]
  have hστ2 : ∀ u : X, σ (τ (τ u)) = τ (σ u) := fun u => (hτσ u).symm
  -- Canonical representatives for 2-orbits and 6-orbits
  let pick : (s : Set X) → s.Nonempty → X := fun _ h => Classical.choose h
  have hpick : ∀ {s t : Set X} (hs : s.Nonempty) (ht : t.Nonempty), s = t →
      pick s hs = pick t ht := by rintro s _ hs ht rfl; rfl
  let orb2 : X → Set X := fun x => {x, σ x}
  have horb2_ne : ∀ x : X, (orb2 x).Nonempty := fun x => ⟨x, by simp [orb2]⟩
  let rep2 : X → X := fun x => pick (orb2 x) (horb2_ne x)
  have hrep2_mem : ∀ x, rep2 x ∈ orb2 x := fun x => Classical.choose_spec (horb2_ne x)
  have horb2_σ : ∀ x, orb2 (σ x) = orb2 x := fun x => by
    ext u; simp [orb2, hσ_ap, or_comm]
  have hrep2_σ : ∀ x, rep2 (σ x) = rep2 x := fun x => hpick _ _ (horb2_σ x)
  let orb6 : X → Set X := fun x => {x, τ x, τ (τ x), σ x, σ (τ x), σ (τ (τ x))}
  have horb6_ne : ∀ x : X, (orb6 x).Nonempty := fun x => ⟨x, by simp [orb6]⟩
  let rep6 : X → X := fun x => pick (orb6 x) (horb6_ne x)
  have hrep6_mem : ∀ x, rep6 x ∈ orb6 x := fun x => Classical.choose_spec (horb6_ne x)
  have horb6_τ : ∀ x, orb6 (τ x) = orb6 x := fun x => by
    ext u
    simp only [orb6, Set.mem_insert_iff, Set.mem_singleton_iff, hτ_ap]
    tauto
  have horb6_σ : ∀ x, orb6 (σ x) = orb6 x := fun x => by
    ext u
    simp only [orb6, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hτσ x)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hτσ, hτσ, hτ_ap])))))
      · exact Or.inl (hσ_ap x)
      · exact Or.inr (Or.inr (Or.inl (by rw [hτσ, hσ_ap])))
      · exact Or.inr (Or.inl (by rw [hτσ, hτσ, hτ_ap, hσ_ap]))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hσ_ap _).symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hτσ, hτσ, hτ_ap, hσ_ap])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hτσ, hσ_ap])))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (by rw [hτσ, hτσ, hτ_ap])))
      · exact Or.inr (Or.inl (hτσ _).symm)
  have hrep6_τ : ∀ x, rep6 (τ x) = rep6 x := fun x => hpick _ _ (horb6_τ x)
  have hrep6_σ : ∀ x, rep6 (σ x) = rep6 x := fun x => hpick _ _ (horb6_σ x)
  -- Define π : X → Fin 5
  let π : X → Fin 5 := fun x =>
    if τ x = x then
      if x = rep2 x then 0 else 1
    else if σ x = x then 4
    else if σ (τ (τ x)) = τ (τ x) then 3
    else if σ (τ x) = τ x then 2
    else
      if x ∈ ({rep6 x, τ (rep6 x), τ (τ (rep6 x))} : Set X) then 0 else 1
  -- Auxiliary: in the free 6-orbit case, σ never maps {r, τ r, τ² r} into {r, τ r, τ² r}
  have hFlip : ∀ u, (σ (σ u) = σ u → σ u = u) ∧
      (σ (τ (σ u)) = τ (σ u) → σ (τ (τ u)) = τ (τ u)) ∧
      (σ (τ (τ (σ u))) = τ (τ (σ u)) → σ (τ u) = τ u) := fun u =>
    ⟨fun h => by rw [hσ_ap] at h; exact h.symm,
     fun h => by rw [hτσ, hσ_ap] at h; exact h.symm,
     fun h => by rw [hτσ, hτσ, hτ_ap, hσ_ap] at h; exact h.symm⟩
  have hFreeNoCross : ∀ x, τ x ≠ x → σ x ≠ x → σ (τ (τ x)) ≠ τ (τ x) → σ (τ x) ≠ τ x →
      ∀ u ∈ orb6 x, σ u ≠ u ∧ σ (τ u) ≠ τ u ∧ σ (τ (τ u)) ≠ τ (τ u) := by
    intro x hτx hσ0 hσ2x hσ1x
    have hNoneX : ¬ (σ x = x ∨ σ (τ x) = τ x ∨ σ (τ (τ x)) = τ (τ x)) := by tauto
    have hNoneOf : ∀ u ∈ orb6 x, ¬ (σ u = u ∨ σ (τ u) = τ u ∨ σ (τ (τ u)) = τ (τ u)) := by
      intro u hu
      simp only [orb6, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hNoneX
      · intro h; apply hNoneX; rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · rw [hτ_ap] at h; exact Or.inl h
      · intro h; apply hNoneX; rcases h with h | h | h
        · exact Or.inr (Or.inr h)
        · rw [hτ_ap] at h; exact Or.inl h
        · rw [hτ_ap] at h; exact Or.inr (Or.inl h)
      · intro h; apply hNoneX; rcases h with h | h | h
        · exact Or.inl ((hFlip x).1 h)
        · exact Or.inr (Or.inr ((hFlip x).2.1 h))
        · exact Or.inr (Or.inl ((hFlip x).2.2 h))
      · intro h; apply hNoneX; rcases h with h | h | h
        · exact Or.inr (Or.inl ((hFlip (τ x)).1 h))
        · have h' := (hFlip (τ x)).2.1 h; rw [hτ_ap] at h'; exact Or.inl h'
        · exact Or.inr (Or.inr ((hFlip (τ x)).2.2 h))
      · intro h; apply hNoneX; rcases h with h | h | h
        · exact Or.inr (Or.inr ((hFlip (τ (τ x))).1 h))
        · have h' := (hFlip (τ (τ x))).2.1 h; rw [hτ_ap] at h'; exact Or.inr (Or.inl h')
        · have h' := (hFlip (τ (τ x))).2.2 h; rw [hτ_ap] at h'; exact Or.inl h'
    intro u hu
    have hN := hNoneOf u hu
    exact ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr (Or.inl h)),
      fun h => hN (Or.inr (Or.inr h))⟩
  have hFreeDisj : ∀ x, τ x ≠ x → σ x ≠ x → σ (τ (τ x)) ≠ τ (τ x) → σ (τ x) ≠ τ x →
      let r := rep6 x
      (σ x ∈ ({r, τ r, τ (τ r)} : Set X) ↔ x ∉ ({r, τ r, τ (τ r)} : Set X)) := by
    intro x hτx hσ0 hσ2x hσ1x r
    have hrOrb : r ∈ orb6 x := hrep6_mem x
    have hSameOrb : orb6 r = orb6 x := by
      have hsub : ∀ u ∈ orb6 x, orb6 u = orb6 x := by
        intro u hu
        simp only [orb6, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact horb6_τ x
        · rw [horb6_τ, horb6_τ]
        · exact horb6_σ x
        · rw [horb6_σ, horb6_τ]
        · rw [horb6_σ, horb6_τ, horb6_τ]
      exact hsub r hrOrb
    have hxInR : x ∈ orb6 r := by rw [hSameOrb]; simp [orb6]
    have hRfree := hFreeNoCross x hτx hσ0 hσ2x hσ1x r hrOrb
    have hNoCrossR : ∀ a ∈ ({r, τ r, τ (τ r)} : Set X),
        σ a ∉ ({r, τ r, τ (τ r)} : Set X) := by
      intro a ha hσa
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hσa
      rcases ha with rfl | rfl | rfl <;> rcases hσa with h | h | h
      · exact hRfree.1 h
      · exact hRfree.2.2 (by rw [hστ2, h])
      · exact hRfree.2.1 (by rw [hστ, h, hτ_ap])
      · have hsr : σ r = τ r := by
          have := congrArg σ h; rw [hσ_ap] at this; exact this.symm
        exact hRfree.2.2 (by rw [hστ2, hsr])
      · exact hRfree.2.1 h
      · exact hRfree.1 (by
          have h1 : τ (τ (σ r)) = τ (τ r) := by rwa [hστ] at h
          exact τ.injective (τ.injective h1))
      · have hsr : σ r = τ (τ r) := by
          have := congrArg σ h; rw [hσ_ap] at this; exact this.symm
        exact hRfree.2.1 (by rw [hστ, hsr, hτ_ap])
      · exact hRfree.1 (by
          have h1 : τ (σ r) = τ r := by rwa [hστ2] at h
          exact τ.injective h1)
      · exact hRfree.2.2 h
    constructor
    · intro hσx hx
      exact hNoCrossR x hx hσx
    · intro hnx
      simp only [orb6, Set.mem_insert_iff, Set.mem_singleton_iff] at hxInR
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnx ⊢
      rcases hxInR with h | h | h | h | h | h
      · exact absurd (Or.inl h) hnx
      · exact absurd (Or.inr (Or.inl h)) hnx
      · exact absurd (Or.inr (Or.inr h)) hnx
      · left; rw [h, hσ_ap]
      · right; left; rw [h, hσ_ap]
      · right; right; rw [h, hσ_ap]
  refine ⟨π, ?_, ?_⟩
  · -- Equivariance under σ
    intro x
    by_cases hτx : τ x = x
    · have hτσx : τ (σ x) = σ x := by rw [hτσ, hτx, hτx]
      have hσx_ne : σ x ≠ x := (hNoFix x).resolve_right (not_not.mpr hτx)
      have hrx : rep2 x = x ∨ rep2 x = σ x := by simpa [orb2] using hrep2_mem x
      dsimp only [π]
      simp only [hτx, hτσx, ↓reduceIte, hrep2_σ]
      rcases hrx with h | h
      · simp [h, hσx_ne, sigma5]
      · simp [h, hσx_ne.symm, sigma5]
    · have hτσx : τ (σ x) ≠ σ x := fun h => hτx (by
        rw [hτσ] at h
        have h1 : τ (τ x) = x := σ.injective h
        have h2 := congrArg τ h1; rw [hτ_ap] at h2; exact h2.symm)
      by_cases hσ0 : σ x = x
      · dsimp only [π]; simp [hτx, hσ0, sigma5]
      · by_cases hσ2x : σ (τ (τ x)) = τ (τ x)
        · have hσ1_σx : σ (τ (σ x)) = τ (σ x) := by rw [hτσ, hσ_ap, hσ2x]
          have hσ0_σx : σ (σ x) ≠ σ x := by rw [hσ_ap]; exact Ne.symm hσ0
          have hσ2_σx : σ (τ (τ (σ x))) ≠ τ (τ (σ x)) := fun h => hτx (by
            have h1 : σ (τ x) = τ x := (hFlip x).2.2 h
            have h2 : τ (τ (σ x)) = τ x := by rwa [hστ] at h1
            have h3 : τ (σ x) = τ (τ x) := by rwa [hστ2] at hσ2x
            have h4 : τ (τ (τ x)) = τ x := by rw [← h3]; exact h2
            rw [hτ_ap] at h4; exact h4.symm)
          dsimp only [π]; simp [hτx, hτσx, hσ0, hσ2x, hσ0_σx, hσ2_σx, hσ1_σx, sigma5]
        · by_cases hσ1x : σ (τ x) = τ x
          · have hσ2_σx : σ (τ (τ (σ x))) = τ (τ (σ x)) := by
              rw [hτσ, hτσ, hτ_ap, hσ_ap, hσ1x]
            have hσ0_σx : σ (σ x) ≠ σ x := by rw [hσ_ap]; exact Ne.symm hσ0
            dsimp only [π]; simp [hτx, hτσx, hσ0, hσ2x, hσ1x, hσ0_σx, hσ2_σx, sigma5]
          · have hFree := hFreeNoCross x hτx hσ0 hσ2x hσ1x (σ x) (by simp [orb6])
            have hDisj := hFreeDisj x hτx hσ0 hσ2x hσ1x
            dsimp only [π]
            simp only [hτx, hτσx, hσ0, hσ2x, hσ1x, hFree.1, hFree.2.1, hFree.2.2,
              ↓reduceIte, hrep6_σ]
            by_cases hx : x ∈ ({rep6 x, τ (rep6 x), τ (τ (rep6 x))} : Set X)
            · have hσx : σ x ∉ ({rep6 x, τ (rep6 x), τ (τ (rep6 x))} : Set X) :=
                fun h => (hDisj.mp h) hx
              simp [hx, hσx, sigma5]
            · have hσx : σ x ∈ ({rep6 x, τ (rep6 x), τ (τ (rep6 x))} : Set X) := hDisj.mpr hx
              simp [hx, hσx, sigma5]
  · -- Equivariance under τ
    intro x
    by_cases hτx : τ x = x
    · dsimp only [π]; simp only [hτx, ↓reduceIte]
      split_ifs <;> rfl
    · have hτ2x : τ (τ x) ≠ τ x := fun h => hτx (τ.injective h)
      by_cases hσ0 : σ x = x
      · have hσ2_τx : σ (τ (τ (τ x))) = τ (τ (τ x)) := by rw [hτ_ap, hσ0]
        have hσ0_τx : σ (τ x) ≠ τ x := fun h => hτx (by
          rw [hστ, hσ0] at h; exact τ.injective h)
        dsimp only [π]; simp [hτx, hτ2x, hσ0, hσ0_τx, hσ2_τx, tau5]
      · by_cases hσ2x : σ (τ (τ x)) = τ (τ x)
        · have hσ0_τx : σ (τ x) ≠ τ x := fun h => hτx (by
            have h2 : τ (τ (σ x)) = τ x := by rwa [hστ] at h
            have h3 : τ (σ x) = τ (τ x) := by rwa [hστ2] at hσ2x
            have h4 : τ (τ (τ x)) = τ x := by rw [← h3]; exact h2
            rw [hτ_ap] at h4; exact h4.symm)
          have hσ2_τx : σ (τ (τ (τ x))) ≠ τ (τ (τ x)) := by rw [hτ_ap]; exact hσ0
          dsimp only [π]; simp [hτx, hτ2x, hσ0, hσ2x, hσ0_τx, hσ2_τx, tau5]
        · by_cases hσ1x : σ (τ x) = τ x
          · dsimp only [π]; simp [hτx, hτ2x, hσ0, hσ2x, hσ1x, tau5]
          · have hFree := hFreeNoCross x hτx hσ0 hσ2x hσ1x (τ x) (by simp [orb6])
            dsimp only [π]
            simp only [hτx, hτ2x, hσ0, hσ2x, hσ1x, hFree.2.2, ↓reduceIte, hrep6_τ]
            have hMemIff : τ x ∈ ({rep6 x, τ (rep6 x), τ (τ (rep6 x))} : Set X) ↔
                x ∈ ({rep6 x, τ (rep6 x), τ (τ (rep6 x))} : Set X) := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro (h | h | h)
                · right; right; exact τ.injective (by rw [h, hτ_ap])
                · left; exact τ.injective h
                · right; left; exact τ.injective h
              · rintro (h | h | h)
                · exact Or.inr (Or.inl (congrArg τ h))
                · exact Or.inr (Or.inr (congrArg τ h))
                · exact Or.inl ((congrArg τ h).trans (hτ_ap _))
            by_cases hx : x ∈ ({rep6 x, τ (rep6 x), τ (τ (rep6 x))} : Set X)
            · simp [hx, hMemIff.mpr hx, tau5]
            · simp [hx, mt hMemIff.mp hx, tau5]

/-- **General `S₃`-Pullback Theorem (`19c-ternary-3arm.md` Theorem 3.1(5)):**
Pulling back the 5-cut `Q₈` shape-`(1, 2, 2)` witness along `π : Fin (n + 1) → Fin 5` lifts it
to ANY fixed-point-free `S₃`-menu `permMenu3Problem n hn σ τ`, yielding `InvTwinLE K ... 2`
over EVERY field `K` with `I² = -1` and `4 ≠ 0` (in particular `ℚ(i)` and `ℂ`). -/
theorem s3Menu_pullback_q8_invTwinLE_two (K : Type) [Field K] (I : K) (hI : I * I = -1)
    (h4 : (4 : K) ≠ 0) {n : ℕ} (hn : 0 < n) (σ τ : Equiv.Perm (Fin (n + 1)))
    (hσ2 : σ * σ = 1) (hτ3 : τ * τ * τ = 1) (hRel : σ * τ * σ = τ⁻¹)
    (hNoFix : ∀ i : Fin (n + 1), σ i ≠ i ∨ τ i ≠ i) :
    InvTwinLE K (permMenu3Problem n hn σ τ) 2 := by
  obtain ⟨π, hπσ, hπτ⟩ := exists_s3_equivariant_map_to_fin5 σ τ hσ2 hτ3 hRel hNoFix
  let hPull : ∀ _ : Fin 3, Fin (n + 1) → Q8 := fun a i => q8ArmLabel a (π i)
  refine matRepTwin_of_equivariant (K := K) (G := fun _ => Q8) (D := q8Shape)
    q8Shape_card_le_two (permMenu3Problem n hn σ τ) hPull
    (fun iv hiv => absurd hiv (Finset.notMem_empty _))
    (q8Rep3 K I hI) (borromeanL K I) (borromeanL K I) (borromeanR0 K I) (borromeanR1 K I)
    ?_ ?_ ((borromean5_q8_target_gap K I hI).2.2.2 h4)
  · intro s hs
    simp only [permMenu3Problem, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨i, rfl⟩
    exact borromean5_q8_zero_src_residual K I hI (π i)
  · intro t ht
    simp only [permMenu3Problem, Finset.mem_image, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨i, rfl⟩
    have hPullEq : (fun a : Fin 3 =>
        (q8Rep3 K I hI a (hPull a (![i, σ i, τ i] a)))⁻¹.1) =
      (fun a : Fin 3 =>
        (q8Rep3 K I hI a (q8ArmLabel a (![π i, sigma5 (π i), tau5 (π i)] a)))⁻¹.1) := by
      funext a; fin_cases a
      · rfl
      · simp [hPull, hπσ]
      · simp [hPull, hπτ]
    rw [hPullEq]
    exact borromean5_q8_zero_snk_inv_residual K I hI (π i)

/-! ### Explicit Pullbacks to the 24-Cut `SL(2,3)` Menu and 120-Cut `SL(2,5)` Menu -/

/-- Polymorphic sharp `d = 1 → 2` pullback theorem for ANY finite fixed-point-free `S₃`-set
`(X, σ, τ)` equipped with an enumeration `e : Fin (n + 1) ≃ X`, a 2-orbit witness `x₀`,
and a 3-orbit witness `y₀`. -/
theorem s3Menu_sharp_d1_to_d2_of_equiv {X : Type*} {n : ℕ} (hn : 0 < n)
    (e : Fin (n + 1) ≃ X) (σ τ : Equiv.Perm X)
    (hσ2 : σ * σ = 1) (hτ3 : τ * τ * τ = 1) (hRel : σ * τ * σ = τ⁻¹)
    (hNoFix : ∀ x : X, σ x ≠ x ∨ τ x ≠ x)
    (x₀ y₀ : X) (hσx₀ : σ x₀ ≠ x₀) (hτx₀ : τ x₀ = x₀)
    (hσy₀ : σ y₀ = y₀) (hτy₀ : τ y₀ ≠ y₀) :
    let P := permMenu3Problem n hn (e.symm.permCongr σ) (e.symm.permCongr τ)
    (∀ (K : Type) [Field K], ¬ TwinLE K (multiArmThetaInc 3 (fun _ => n)) P.toPremSet 1) ∧
    InvTwinLE GaussianRat19 P 2 ∧
    InvTwinLE ℂ P 2 ∧
    TwinLE ℂ (multiArmThetaInc 3 (fun _ => n)) P.toPremSet 2 := by
  intro P
  let sig : Equiv.Perm (Fin (n + 1)) := e.symm.permCongr σ
  let tau : Equiv.Perm (Fin (n + 1)) := e.symm.permCongr τ
  have hσ_ap : ∀ u : X, σ (σ u) = u := fun u => congrArg (fun p : Equiv.Perm X => p u) hσ2
  have hτ_ap : ∀ u : X, τ (τ (τ u)) = u := fun u => congrArg (fun p : Equiv.Perm X => p u) hτ3
  have hστ : ∀ u : X, σ (τ u) = τ (τ (σ u)) := fun u => by
    have hτinv : τ⁻¹ = τ * τ := inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using hτ3)
    have h1 : σ * τ = τ⁻¹ * σ := by
      have := congrArg (· * σ) hRel; simpa [mul_assoc, hσ2] using this
    rw [hτinv] at h1; exact congrArg (fun p : Equiv.Perm X => p u) h1
  have hσ2' : sig * sig = 1 := Equiv.ext fun i => by
    simp only [sig, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, hσ_ap, Equiv.symm_apply_apply]
  have hτ3' : tau * tau * tau = 1 := Equiv.ext fun i => by
    simp only [tau, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, hτ_ap, Equiv.symm_apply_apply]
  have hRel' : sig * tau * sig = tau⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    refine Equiv.ext fun i => ?_
    have hmul : (σ * τ * σ) * τ = 1 := by rw [hRel, inv_mul_cancel]
    have hap : ∀ u : X, σ (τ (σ (τ u))) = u := fun u => congrArg (fun p : Equiv.Perm X => p u) hmul
    simp only [sig, tau, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, hap, Equiv.symm_apply_apply]
  have hNoFix' : ∀ i : Fin (n + 1), sig i ≠ i ∨ tau i ≠ i := fun i => by
    rcases hNoFix (e i) with h1 | h2
    · left; intro h; apply h1
      have := congrArg e h
      simpa only [sig, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using this
    · right; intro h; apply h2
      have := congrArg e h
      simpa only [tau, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using this
  have hNoDim1 : ∀ (K : Type) [Field K], ¬ TwinLE K (multiArmThetaInc 3 (fun _ => n)) P.toPremSet 1 := by
    intro K _
    let O₂ : Finset (Fin (n + 1)) := {e.symm x₀, e.symm (σ x₀)}
    let O₃ : Finset (Fin (n + 1)) := {e.symm y₀, e.symm (τ y₀), e.symm (τ (τ y₀))}
    have hO₂_card : O₂.card = 2 :=
      Finset.card_pair (fun h => hσx₀.symm (e.symm.injective h))
    have hy12 : y₀ ≠ τ y₀ := hτy₀.symm
    have hy13 : y₀ ≠ τ (τ y₀) := fun h => hτy₀ (by have := congrArg τ h; rwa [hτ_ap] at this)
    have hy23 : τ y₀ ≠ τ (τ y₀) := fun h => hy12 (τ.injective h)
    have hO₃_card : O₃.card = 3 := by
      dsimp only [O₃]
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => hy23 (e.symm.injective h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hy12 (e.symm.injective h), fun h => hy13 (e.symm.injective h)⟩
    have hτ_σx₀ : τ (σ x₀) = σ x₀ := by
      have h1 : σ (τ (σ x₀)) = τ (τ (σ (σ x₀))) := hστ (σ x₀)
      rw [hσ_ap, hτx₀, hτx₀] at h1
      have h2 := congrArg σ h1; rwa [hσ_ap] at h2
    apply s3Menu_no_dim1_twin K hn sig tau O₂ O₃ hO₂_card
    · intro i hi; simp only [O₂, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl
      · right; simp only [sig, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      · left; simp only [sig, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hσ_ap]
    · intro i hi; simp only [O₂, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl
      · left; simp only [tau, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hτx₀]
      · right; simp only [tau, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hτ_σx₀]
    · exact hO₃_card
    · intro i hi; simp only [O₃, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl
      · left; simp only [sig, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hσy₀]
      · right; right; simp only [sig, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hστ, hσy₀]
      · right; left; simp only [sig, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hστ, hσy₀, hτ_ap]
    · intro i hi; simp only [O₃, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl
      · right; left; simp only [tau, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      · right; right; simp only [tau, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      · left; simp only [tau, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hτ_ap]
  have hQ : InvTwinLE GaussianRat19 P 2 :=
    s3Menu_pullback_q8_invTwinLE_two GaussianRat19 GaussianRat19.I GaussianRat19.I_mul_I
      GaussianRat19.four_ne_zero hn sig tau hσ2' hτ3' hRel' hNoFix'
  have hC : InvTwinLE ℂ P 2 :=
    s3Menu_pullback_q8_invTwinLE_two ℂ Complex.I Complex.I_mul_I (by norm_num)
      hn sig tau hσ2' hτ3' hRel' hNoFix'
  exact ⟨hNoDim1, hQ, hC, hC.toTwinLE⟩

/-- Canonical enumeration `Fin 24 ≃ SL23`. -/
noncomputable def equivFin24SL23 : Fin 24 ≃ SL23 :=
  (Fintype.equivFinOfCardEq card_SL23).symm

/-- Conjugated `S₃`-generators on `Fin 24` induced by `sl23G1, sl23G2` on `SL(2,3)`. -/
noncomputable def sl23Sig24 : Equiv.Perm (Fin 24) := equivFin24SL23.symm.permCongr sl23G1
noncomputable def sl23Tau24 : Equiv.Perm (Fin 24) := equivFin24SL23.symm.permCongr sl23G2

/-- The full 24-cut `SL(2,3)` double-cover menu on `Θ(24, 24, 24)`. -/
noncomputable def sl23Menu24Problem : MultiArmThetaProblem 3 (fun _ => 23) :=
  permMenu3Problem 23 (by decide) sl23Sig24 sl23Tau24

/-- **24-Cut `SL(2,3)` Menu — Zero `d = 1` Twins (Even Singular!) & Sharp Width-2 `Q₈` Pullback:** -/
theorem sl23Menu24_sharp_d1_to_d2 :
    (∀ (K : Type) [Field K],
      ¬ TwinLE K (multiArmThetaInc 3 (fun _ => 23)) sl23Menu24Problem.toPremSet 1) ∧
    InvTwinLE GaussianRat19 sl23Menu24Problem 2 ∧
    InvTwinLE ℂ sl23Menu24Problem 2 ∧
    TwinLE ℂ (multiArmThetaInc 3 (fun _ => 23)) sl23Menu24Problem.toPremSet 2 :=
  s3Menu_sharp_d1_to_d2_of_equiv (by decide) equivFin24SL23 sl23G1 sl23G2
    sl23G1_sq sl23G2_cube sl23_s3_rel sl23_no_fixed_point sl23X0 sl23Y0
    (by
      rw [sl23G1_x0]; intro h
      exact negOneSL23_ne_one (by have := congrArg (· * sl23X0⁻¹) h; simpa [mul_assoc] using this))
    sl23G2_x0 sl23G1_y0 sl23G2_y0_ne

/-- Canonical enumeration `Fin 120 ≃ SL25`. -/
noncomputable def equivFin120SL25 : Fin 120 ≃ SL25 :=
  (Fintype.equivFinOfCardEq card_SL25).symm

/-- Conjugated INNER `S₃`-generators on `Fin 120` induced by `sl25P1, sl25P2` on `SL(2,5)`. -/
noncomputable def sl25Sig120 : Equiv.Perm (Fin 120) := equivFin120SL25.symm.permCongr sl25P1
noncomputable def sl25Tau120 : Equiv.Perm (Fin 120) := equivFin120SL25.symm.permCongr sl25P2

/-- The full 120-cut INNER `SL(2,5)` double-cover menu on `Θ(120, 120, 120)`. -/
noncomputable def sl25Menu120Problem : MultiArmThetaProblem 3 (fun _ => 119) :=
  permMenu3Problem 119 (by decide) sl25Sig120 sl25Tau120

/-- **120-Cut `SL(2,5)` Menu — Zero `d = 1` Twins (Even Singular!) & Sharp Width-2 `Q₈` Pullback:** -/
theorem sl25Menu120_sharp_d1_to_d2 :
    (∀ (K : Type) [Field K],
      ¬ TwinLE K (multiArmThetaInc 3 (fun _ => 119)) sl25Menu120Problem.toPremSet 1) ∧
    InvTwinLE GaussianRat19 sl25Menu120Problem 2 ∧
    InvTwinLE ℂ sl25Menu120Problem 2 ∧
    TwinLE ℂ (multiArmThetaInc 3 (fun _ => 119)) sl25Menu120Problem.toPremSet 2 :=
  s3Menu_sharp_d1_to_d2_of_equiv (by decide) equivFin120SL25 sl25P1 sl25P2
    sl25P1_sq sl25P2_cube sl25_s3_rel sl25_no_fixed_point 1 sl25Y0
    (by rw [sl25P1_one]; exact negOneSL25_ne_one)
    sl25P2_one sl25P1_y0 sl25P2_y0_ne

/-- **Master Theorem — First 5-Cut Borromean `Θ(5,5,5)` Sharp `d = 1 → 2` Theorem (All Four Parts):**
1. **(a) Pairwise 2-Arm Entailment:** Every 2-arm projection of `borromean5Problem` entails
   identically over every field `K` and every dimension `d` (even singular!).
2. **(b) Zero Dimension-1 Twins (Even Singular!):** Over every field `K`, there are zero
   separating twins at dimension `d = 1` on `borromean5Problem`.
3. **(c) Exact `Q₈` Witness at Shape `(1, 2, 2)` Over `ℤ[i]` / `ℚ(i)` / `ℂ`:** Zero premise
   residuals on all 5 left & 5 right cuts, exact target gap `4i ≠ 0`, yielding `InvTwinLE ℚ(i) ... 2`
   and `InvTwinLE ℂ ... 2`.
4. **(d) Pullback to 24-Cut `SL(2,3)` and 120-Cut `SL(2,5)`:** Sharp `d = 1 → 2` separation
   (zero `d = 1` twins even singular, plus exact width-2 `Q₈` witness over `ℚ(i)` and `ℂ`) on
   both the full 24-cut `SL(2,3)` menu and the full 120-cut `SL(2,5)` menu! -/
theorem borromean5_full_four_part_theorem :
    (∀ (K : Type) [Field K] (drop : Fin 3),
      HyperTNEntailsK K
        (multiArmThetaInc 2 (fun i => borromean5ArmLen (drop.succAbove i)))
        (exactPremSet (multiArmThetaInc 2 (fun i => borromean5ArmLen (drop.succAbove i)))
          (projectTwoArm borromean5Problem drop).toPremSet)) ∧
    (∀ (K : Type) [Field K],
      ¬ TwinLE K (multiArmThetaInc 3 borromean5ArmLen) borromean5Problem.toPremSet 1) ∧
    (InvTwinLE GaussianRat19 borromean5Problem 2 ∧ InvTwinLE ℂ borromean5Problem 2) ∧
    ((∀ (K : Type) [Field K],
        ¬ TwinLE K (multiArmThetaInc 3 (fun _ => 23)) sl23Menu24Problem.toPremSet 1) ∧
      InvTwinLE ℂ sl23Menu24Problem 2 ∧
      (∀ (K : Type) [Field K],
        ¬ TwinLE K (multiArmThetaInc 3 (fun _ => 119)) sl25Menu120Problem.toPremSet 1) ∧
      InvTwinLE ℂ sl25Menu120Problem 2) :=
  ⟨fun K _ drop => (borromean5_all_twoArm_projections_entail K drop).1,
   borromean5_no_dim1_twin,
   ⟨borromean5_q8_invTwinLE_two_gaussianRat, borromean5_q8_invTwinLE_two_complex⟩,
   ⟨sl23Menu24_sharp_d1_to_d2.1, sl23Menu24_sharp_d1_to_d2.2.2.1,
    sl25Menu120_sharp_d1_to_d2.1, sl25Menu120_sharp_d1_to_d2.2.2.1⟩⟩

end BorromeanDoubleCoverAndPSL27
end R19
end Causality
