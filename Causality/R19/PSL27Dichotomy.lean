import Causality.R18.ThreeArmProperProjAndLattice

/-!
# Round 19c, Part 2 (Module #153): Centerless `A₄`/`S₄`/`PSL(2,7)` Affine-Orbit Dichotomies, `SL(2,3)`/`SL(2,5)` Double-Cover Breakdown, and the First 5-Cut Borromean `Θ(5,5,5)` Sharp `d = 1 → 2` Theorem
(`Causality.R19.BorromeanDoubleCoverAndPSL27`)

Formalizes `19c-ternary-3arm.md` and `19c-ternary-check.py` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — General Sylow Fixed-Point & Trivial-Kernel Graph Reduction (`EvenPair` Framework):**
   - `pSubgroup_fixes_point_of_not_prime_div_all_orbits`
   - `evenPair_dichotomy_contra_graph`

2. **Part 2 — Centerless `A₄`, `S₄`, and `PSL(2,7) ≅ GL(3, ZMod 2)` Affine-Orbit Dichotomies & `d = 1` Collapse:**
   - `a4_holomorph_orbit_dichotomy`, `s4_holomorph_orbit_dichotomy`,
     `diagonalBlockA4_implies_cyclic_perm_twin`, `diagonalBlockS4_implies_cyclic_perm_twin`.
   - `GL32` (order `168`), `PGL27` (order `336`), `gl32_isSimple`, `gl32_aut_eq_pgl27`,
     `psl27_holomorph_orbit_dichotomy`, `fullProjectionPSL27_implies_cyclic_perm_twin`.

3. **Part 3 — `SL(2,3)` and `SL(2,5)` Double-Cover Breakdown:**
   - `center_SL23_eq_pmOne`, `card_SL25`, `center_SL25_eq_pmOne`.
   - `centralInvolution_fixedQuotient_lifts_to_twoOrbit`.
   - `sl23_doubleCover_breaks_dichotomy`, `sl25_doubleCover_inner_breaks_dichotomy`.

4. **Part 4 — First 5-Cut Borromean `Θ(5,5,5)` Sharp `d = 1 → 2` Theorem:**
   - (a) `borromean5_all_twoArm_projections_entail`.
   - (b) `borromean5_no_dim1_twin` (zero `d = 1` twins, even singular, over every field `K`).
   - (c) Exact `Q₈` shape-`(1, 2, 2)` witness over any commutative ring with `I² = -1` and `4 ≠ 0`
     (instantiated to `ℤ[i]`, `ℚ(i)`, and `ℂ`) with zero premise residuals and target gap `4 * I ≠ 0`.
   - `borromean5_sharp_d1_to_d2_complex`.

5. **Part 5 — General `S₃`-Equivariant Pullback to 24-Cut `SL(2,3)` and 120-Cut `SL(2,5)`:**
   - `exists_s3_equivariant_map_to_fin5`, `s3Menu_pullback_q8_invTwinLE_two`.
   - `sl23_24cut_q8_invTwinLE_two_complex`, `sl25_120cut_q8_invTwinLE_two_complex`,
     `sl23_24cut_no_dim1_twin`, `sl25_120cut_no_dim1_twin`.
-/

set_option autoImplicit false

namespace Causality
namespace R19
namespace PSL27Dichotomy

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCTwoLongArmDecidableAndNonabelian
open Causality.R17.ThreeArmCosetsAndA5
open Causality.R18.ThreeArmProperProjAndLattice

/-! ==========================================================================
## Part 1 — General Sylow Fixed-Point & Trivial-Kernel Graph Reduction
========================================================================== -/

section SylowGraphReduction

/-- Equal-coset pair subgroup `EvenPair G = { (a, b) ∈ P × P | a * b⁻¹ ∈ G }` for `G ⊴ P`. -/
def EvenPair {P : Type*} [Group P] (G : Subgroup P) [hN : G.Normal] : Subgroup (P × P) where
  carrier := { p | p.1 * p.2⁻¹ ∈ G }
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy => by
    change (x.1 * y.1) * (x.2 * y.2)⁻¹ ∈ G
    have hEq : (x.1 * y.1) * (x.2 * y.2)⁻¹ = (x.1 * x.2⁻¹) * (x.2 * (y.1 * y.2⁻¹) * x.2⁻¹) := by
      group
    rw [hEq]
    exact G.mul_mem hx (hN.conj_mem _ hy x.2)
  inv_mem' := fun {x} hx => by
    change x.1⁻¹ * (x.2⁻¹)⁻¹ ∈ G
    have hEq : x.1⁻¹ * (x.2⁻¹)⁻¹ = x.1⁻¹ * (x.1 * x.2⁻¹)⁻¹ * x.1 := by group
    rw [hEq]
    have h1 := hN.conj_mem _ (G.inv_mem hx) x.1⁻¹
    simpa [inv_inv] using h1

/-- Affine action of `EvenPair G` on `G` via `(a, b) • x = a * x * b⁻¹`. -/
instance instMulActionEvenPair {P : Type*} [Group P] (G : Subgroup P) [hN : G.Normal] :
    MulAction (EvenPair G) G where
  smul k x := ⟨k.1.1 * x.1 * k.1.2⁻¹, by
    have hEq : k.1.1 * x.1 * k.1.2⁻¹ = (k.1.1 * x.1 * k.1.1⁻¹) * (k.1.1 * k.1.2⁻¹) := by group
    rw [hEq]
    exact G.mul_mem (hN.conj_mem _ x.2 k.1.1) k.2⟩
  one_smul x := Subtype.ext (by change (1 : P) * x.1 * (1 : P)⁻¹ = x.1; simp)
  mul_smul k₁ k₂ x := Subtype.ext (by
    change (k₁.1.1 * k₂.1.1) * x.1 * (k₁.1.2 * k₂.1.2)⁻¹ =
      k₁.1.1 * (k₂.1.1 * x.1 * k₂.1.2⁻¹) * k₁.1.2⁻¹
    group)

lemma evenPair_smul_val {P : Type*} [Group P] (G : Subgroup P) [G.Normal]
    (k : EvenPair G) (x : G) :
    (k • x).1 = k.1.1 * x.1 * k.1.2⁻¹ := rfl

private lemma perm_inv_apply {α : Type*} (e : Equiv.Perm α) (x : α) : e⁻¹ (e x) = x :=
  e.symm_apply_apply x

private lemma perm_apply_inv {α : Type*} (e : Equiv.Perm α) (x : α) : e (e⁻¹ x) = x :=
  e.apply_symm_apply x

/-- **Sylow Fixed-Point Criterion:** If a finite group `K` acts on a finite type `X` and a prime
`p` does not divide every orbit length, then every `p`-subgroup `Q ≤ K` fixes a point of `X`. -/
lemma pSubgroup_fixes_point_of_not_prime_div_all_orbits
    {K X : Type*} [Group K] [Fintype K] [Fintype X] [MulAction K X]
    {p : ℕ} [hp : Fact p.Prime]
    (hNotDiv : ¬ ∀ x : X, p ∣ Nat.card (MulAction.orbit K x))
    (Q : Subgroup K) (hQ : IsPGroup p Q) :
    ∃ x : X, ∀ q ∈ Q, q • x = x := by
  classical
  push Not at hNotDiv
  rcases hNotDiv with ⟨x₀, hx₀⟩
  rw [Nat.card_eq_fintype_card] at hx₀
  let stab : Subgroup K := MulAction.stabilizer K x₀
  have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K x₀
  obtain ⟨Q₀⟩ := Sylow.nonempty (p := p) (G := stab)
  let Qs : Subgroup K := Q₀.toSubgroup.map stab.subtype
  have hQsc : Nat.card Qs = p ^ Nat.factorization (Nat.card K) p := by
    rw [Subgroup.card_map_of_injective stab.subtype_injective, Q₀.card_eq_multiplicity,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hOS,
      Nat.factorization_mul (Fintype.card_pos_iff.mpr ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩).ne'
        (Fintype.card_pos_iff.mpr ⟨1⟩).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hx₀, zero_add]
  obtain ⟨R, hQR⟩ := hQ.exists_le_sylow
  obtain ⟨Qsy, hQQ⟩ := (Q₀.isPGroup.map stab.subtype).exists_le_sylow
  have hQeq : Qs = Qsy.toSubgroup :=
    Subgroup.eq_of_le_of_card_ge hQQ (by rw [hQsc, Qsy.card_eq_multiplicity])
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K Qsy R
  refine ⟨k • x₀, fun q hq => ?_⟩
  have hInR : q ∈ R.toSubgroup := hQR hq
  rw [← hk] at hInR
  rcases hInR with ⟨r, hr, hrEq⟩
  have hInQs : k⁻¹ * q * k ∈ Qs := hQeq.symm ▸ (by
    have hrEq' : k * r * k⁻¹ = q := hrEq
    have hEq : r = k⁻¹ * q * k := by
      calc r = k⁻¹ * (k * r * k⁻¹) * k := by group
        _ = k⁻¹ * q * k := by rw [hrEq']
    exact hEq ▸ hr)
  rcases Subgroup.mem_map.mp hInQs with ⟨r', _, hr'⟩
  have hFix0 : (k⁻¹ * q * k) • x₀ = x₀ := hr' ▸ r'.2
  simpa [← mul_smul, mul_assoc] using congrArg (fun z : X => k • z) hFix0

/-- **Trivial-Kernel Graph Reduction for `EvenPair G`:**
Suppose `K ≤ EvenPair G` acts on `G` with no global fixed point and no prime dividing `|G|`
divides all orbit sizes of `K` on `G`. Then `K` is the graph of an injective parity-preserving
homomorphism `ψ : H →* P` from a subgroup `H ≤ P` such that:
1. Every `p`-subgroup of `H` (for `p ∣ |G|`) is `G`-conjugate to its `ψ`-image,
2. `H` is not a `p`-group for any prime `p ∣ |G|`,
3. `ψ` is NOT globally `G`-conjugation. -/
theorem evenPair_dichotomy_contra_graph {P : Type*} [Group P] [Fintype P]
    (G : Subgroup P) [G.Normal] (K : Subgroup (EvenPair G))
    (hNoFix : ¬ ∃ x : G, ∀ k : K, k • x = x)
    (hNoPrime : ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      ¬ ∀ x : G, p ∣ Nat.card (MulAction.orbit K x)) :
    ∃ (H : Subgroup P) (ψ : H →* P),
      Function.Injective ψ ∧
      (∀ a : H, a.1 * (ψ a)⁻¹ ∈ G) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        ∀ (Q : Subgroup H), IsPGroup p Q → ∃ x : G, ∀ a ∈ Q, ψ a = x.1⁻¹ * a.1 * x.1) ∧
      (∀ (p : ℕ), p.Prime → p ∣ Nat.card G → ¬ IsPGroup p H) ∧
      (∀ x : G, ∃ a : H, ψ a ≠ x.1⁻¹ * a.1 * x.1) := by
  classical
  let K0 : Subgroup (P × P) := K.map (EvenPair G).subtype
  have hK0_mem : ∀ p : P × P, p ∈ K0 ↔ ∃ hG : p.1 * p.2⁻¹ ∈ G, (⟨p, hG⟩ : EvenPair G) ∈ K := by
    intro p; constructor
    · intro hp; rcases Subgroup.mem_map.mp hp with ⟨⟨q, hq⟩, hqK, hEq⟩; cases hEq; exact ⟨hq, hqK⟩
    · rintro ⟨hG, hK⟩; exact Subgroup.mem_map.mpr ⟨⟨p, hG⟩, hK, rfl⟩
  have hPrimeOrderFix : ∀ (k : K) (p : ℕ), p.Prime → p ∣ Nat.card G → orderOf k = p →
      ∃ x : G, k • x = x := fun k p hp hpG hOrd => by
    have : Fact p.Prime := ⟨hp⟩
    let Q : Subgroup K := Subgroup.zpowers k
    have hQ : IsPGroup p Q := IsPGroup.of_card (n := 1) (by
      rw [Nat.card_zpowers, hOrd, pow_one])
    obtain ⟨x, hx⟩ := pSubgroup_fixes_point_of_not_prime_div_all_orbits (hNoPrime p hp hpG) Q hQ
    exact ⟨x, hx k (Subgroup.mem_zpowers k)⟩
  -- Step 1: Trivial left and right kernels.
  have hKer1 : ∀ a : P, (a, (1 : P)) ∈ K0 → a = 1 := fun a ha => by
    by_contra ha1
    rcases (hK0_mem (a, 1)).mp ha with ⟨haG', haK⟩
    have haG : a ∈ G := by simpa using haG'
    obtain ⟨p, hpP, hpD⟩ := Nat.exists_prime_and_dvd (fun h => ha1 (orderOf_eq_one_iff.mp h))
    have : Fact p.Prime := ⟨hpP⟩
    have hpG : p ∣ Nat.card G := dvd_trans hpD (by
      have hOrdG : orderOf a = orderOf (⟨a, haG⟩ : G) :=
        orderOf_injective G.subtype Subtype.coe_injective ⟨a, haG⟩
      rw [hOrdG, Nat.card_eq_fintype_card]; exact orderOf_dvd_card)
    let m := orderOf a / p
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (orderOf_pos a) hpD) hpP.pos
    have hm_lt : m < orderOf a := Nat.div_lt_self (orderOf_pos a) hpP.one_lt
    have ham_ne : a ^ m ≠ 1 := fun hEq =>
      (not_le.mpr hm_lt) (Nat.le_of_dvd hm_pos (orderOf_dvd_of_pow_eq_one hEq))
    have ham_pow : (a ^ m) ^ p = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hpD, pow_orderOf_eq_one]
    have hMemEP : (a ^ m, (1 : P)) ∈ EvenPair G := by
      change a ^ m * (1 : P)⁻¹ ∈ G; simpa using G.pow_mem haG m
    have hPowMem : (⟨(a ^ m, 1), hMemEP⟩ : EvenPair G) ∈ K := by
      have hPow := pow_mem haK m
      exact (show (⟨(a, 1), haG'⟩ : EvenPair G) ^ m = ⟨(a ^ m, 1), hMemEP⟩ from
        Subtype.ext (Prod.ext rfl (one_pow _))) ▸ hPow
    let k : K := ⟨⟨(a ^ m, 1), hMemEP⟩, hPowMem⟩
    have hkOrd : orderOf k = p := orderOf_eq_prime
      (Subtype.ext <| Subtype.ext <| Prod.ext ham_pow (one_pow p))
      (fun h1 => ham_ne (congrArg (fun u : K => u.1.1.1) h1))
    obtain ⟨x, hx⟩ := hPrimeOrderFix k p hpP hpG hkOrd
    have h1 : a ^ m * x.1 * (1 : P)⁻¹ = x.1 := by
      simpa [k, evenPair_smul_val] using congrArg Subtype.val hx
    rw [inv_one, mul_one] at h1
    exact ham_ne (mul_right_cancel (h1.trans (one_mul x.1).symm))
  have hKer2 : ∀ b : P, ((1 : P), b) ∈ K0 → b = 1 := fun b hb => by
    by_contra hb1
    rcases (hK0_mem (1, b)).mp hb with ⟨hbG', hbK⟩
    have hbG : b ∈ G := by
      have : b⁻¹ ∈ G := by simpa using hbG'
      exact inv_inv b ▸ G.inv_mem this
    obtain ⟨p, hpP, hpD⟩ := Nat.exists_prime_and_dvd (fun h => hb1 (orderOf_eq_one_iff.mp h))
    have : Fact p.Prime := ⟨hpP⟩
    have hpG : p ∣ Nat.card G := dvd_trans hpD (by
      have hOrdG : orderOf b = orderOf (⟨b, hbG⟩ : G) :=
        orderOf_injective G.subtype Subtype.coe_injective ⟨b, hbG⟩
      rw [hOrdG, Nat.card_eq_fintype_card]; exact orderOf_dvd_card)
    let m := orderOf b / p
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (orderOf_pos b) hpD) hpP.pos
    have hm_lt : m < orderOf b := Nat.div_lt_self (orderOf_pos b) hpP.one_lt
    have hbm_ne : b ^ m ≠ 1 := fun hEq =>
      (not_le.mpr hm_lt) (Nat.le_of_dvd hm_pos (orderOf_dvd_of_pow_eq_one hEq))
    have hbm_pow : (b ^ m) ^ p = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hpD, pow_orderOf_eq_one]
    have hMemEP : ((1 : P), b ^ m) ∈ EvenPair G := by
      change (1 : P) * (b ^ m)⁻¹ ∈ G; simpa using G.inv_mem (G.pow_mem hbG m)
    have hPowMem : (⟨(1, b ^ m), hMemEP⟩ : EvenPair G) ∈ K := by
      have hPow := pow_mem hbK m
      exact (show (⟨(1, b), hbG'⟩ : EvenPair G) ^ m = ⟨(1, b ^ m), hMemEP⟩ from
        Subtype.ext (Prod.ext (one_pow _) rfl)) ▸ hPow
    let k : K := ⟨⟨(1, b ^ m), hMemEP⟩, hPowMem⟩
    have hkOrd : orderOf k = p := orderOf_eq_prime
      (Subtype.ext <| Subtype.ext <| Prod.ext (one_pow p) hbm_pow)
      (fun h1 => hbm_ne (congrArg (fun u : K => u.1.1.2) h1))
    obtain ⟨x, hx⟩ := hPrimeOrderFix k p hpP hpG hkOrd
    have h1 : (1 : P) * x.1 * (b ^ m)⁻¹ = x.1 := by
      simpa [k, evenPair_smul_val] using congrArg Subtype.val hx
    rw [one_mul] at h1
    exact hbm_ne (inv_eq_one.mp (mul_left_cancel (h1.trans (mul_one x.1).symm)))
  -- Step 2: Build the graph isomorphism `H ≃* K` and injective `ψ : H →* P`.
  let H : Subgroup P := K0.map (MonoidHom.fst P P)
  have hUniq : ∀ a : H, ∃! b : P, (a.1, b) ∈ K0 := fun ⟨a, ha⟩ => by
    rcases Subgroup.mem_map.mp ha with ⟨⟨_, b⟩, hab, hEq⟩; cases hEq
    exact ⟨b, hab, fun b' hb' => mul_inv_eq_one.mp (hKer2 _ (by simpa using mul_mem hb' (inv_mem hab)))⟩
  let ψ : H →* P :=
    ⟨⟨fun a => (hUniq a).choose, ((hUniq 1).choose_spec.2 1 K0.one_mem).symm⟩,
     fun a b => ((hUniq (a * b)).choose_spec.2 ((hUniq a).choose * (hUniq b).choose)
       (mul_mem (hUniq a).choose_spec.1 (hUniq b).choose_spec.1)).symm⟩
  have hψM : ∀ a : H, (a.1, ψ a) ∈ K0 := fun a => (hUniq a).choose_spec.1
  have hψI : Function.Injective ψ := fun a b hab =>
    Subtype.ext <| mul_inv_eq_one.mp <| hKer1 _ (by simpa [hab] using mul_mem (hψM a) (inv_mem (hψM b)))
  have hψG : ∀ a : H, a.1 * (ψ a)⁻¹ ∈ G := fun a => ((hK0_mem (a.1, ψ a)).mp (hψM a)).1
  let eHK : H ≃* K :=
    { toFun := fun a => ⟨⟨(a.1, ψ a), hψG a⟩, ((hK0_mem (a.1, ψ a)).mp (hψM a)).2⟩
      invFun := fun k => ⟨k.1.1.1, Subgroup.mem_map.mpr ⟨k.1.1, Subgroup.mem_map.mpr ⟨k.1, k.2, rfl⟩, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨⟨a, b⟩, hEqG⟩, hab⟩ => Subtype.ext <| Subtype.ext <| Prod.ext rfl <|
        ((hUniq ⟨a, Subgroup.mem_map.mpr ⟨(a, b), Subgroup.mem_map.mpr ⟨⟨(a, b), hEqG⟩, hab, rfl⟩, rfl⟩⟩).choose_spec.2 b
          (Subgroup.mem_map.mpr ⟨⟨(a, b), hEqG⟩, hab, rfl⟩)).symm
      map_mul' := fun a b => Subtype.ext <| Subtype.ext <| Prod.ext rfl (map_mul ψ a b) }
  -- Step 3: Every `p`-subgroup of `H` (`p ∣ |G|`) is `G`-conjugate onto its `ψ`-image.
  have hSylow : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
      ∀ (Q : Subgroup H), IsPGroup p Q → ∃ x : G, ∀ a ∈ Q, ψ a = x.1⁻¹ * a.1 * x.1 := by
    intro p hp hpG Q hQ
    obtain ⟨x, hx⟩ := pSubgroup_fixes_point_of_not_prime_div_all_orbits
      (hNoPrime p hp.out hpG) (Q.map eHK.toMonoidHom) (hQ.map eHK.toMonoidHom)
    refine ⟨x, fun a ha => ?_⟩
    have hFix := hx (eHK a) (Subgroup.mem_map.mpr ⟨a, ha, rfl⟩)
    have hPerm : a.1 * x.1 * (ψ a)⁻¹ = x.1 := by
      simpa [eHK, evenPair_smul_val] using congrArg Subtype.val hFix
    calc ψ a = x.1⁻¹ * (a.1 * x.1 * (ψ a)⁻¹) * ψ a := by rw [hPerm]; group
      _ = x.1⁻¹ * a.1 * x.1 := by group
  -- Step 4: `ψ` is not globally `G`-conjugation.
  have hContra : ∀ x : G, ∃ a : H, ψ a ≠ x.1⁻¹ * a.1 * x.1 := fun x => by
    by_contra hAll; push Not at hAll
    apply hNoFix
    refine ⟨x, fun k => ?_⟩
    let a : H := eHK.symm k
    have hEq : eHK a = k := eHK.apply_symm_apply k
    have hk1 : k.1.1.1 = a.1 := (congrArg (fun u : K => u.1.1.1) hEq).symm
    have hk2 : k.1.1.2 = ψ a := (congrArg (fun u : K => u.1.1.2) hEq).symm
    apply Subtype.ext
    change k.1.1.1 * x.1 * k.1.1.2⁻¹ = x.1
    rw [hk1, hk2, hAll a]; group
  -- Step 5: `H` is not a `p`-group for any prime `p ∣ |G|`.
  have hNotPGroup : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ¬ IsPGroup p H := by
    intro p hp hpG hPG
    have : Fact p.Prime := ⟨hp⟩
    have hTop : IsPGroup p (⊤ : Subgroup H) := by
      intro ⟨a, ha⟩
      obtain ⟨k, hk⟩ := hPG a
      exact ⟨k, Subtype.ext hk⟩
    obtain ⟨x, hx⟩ := hSylow p hpG ⊤ hTop
    obtain ⟨a, ha⟩ := hContra x
    exact ha (hx a trivial)
  exact ⟨H, ψ, hψI, hψG, hSylow, hNotPGroup, hContra⟩

/-- Over any algebraically closed field `K` of characteristic `0`, there is a nontrivial `p`-th
root of unity for every prime `p` (zero `Mathlib.Analysis.*` imports). -/
lemma exists_primRoot_of_isAlgClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} (hp : p.Prime) :
    ∃ ζ : K, ζ ^ p = 1 ∧ ζ ≠ 1 := by
  classical
  let f : Polynomial K := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hDeg : f.natDegree = p - 1 := by
    have hLead : f = Polynomial.X ^ (p - 1) + ∑ i ∈ Finset.range (p - 1), Polynomial.X ^ i := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
      dsimp only [f]
      conv_lhs => rw [hp1]
      rw [Finset.sum_range_succ, add_comm]
    rw [hLead]
    have hLt : (∑ i ∈ Finset.range (p - 1), (Polynomial.X : Polynomial K) ^ i).degree <
        ((Polynomial.X : Polynomial K) ^ (p - 1)).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hLt, Polynomial.natDegree_X_pow]
  have hDegNe : f.degree ≠ 0 := by
    intro h0
    have hnd : f.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have := hp.two_le
    omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root f hDegNe
  have hEval : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    have h1 : Polynomial.evalRingHom ζ f = 0 := hζ
    dsimp only [f] at h1
    rw [map_sum] at h1
    simpa using h1
  refine ⟨ζ, ?_, ?_⟩
  · have hGeom : (ζ - 1) * (∑ i ∈ Finset.range p, ζ ^ i) = ζ ^ p - 1 := by
      simpa [mul_comm] using geom_sum_mul ζ p
    rw [hEval, mul_zero] at hGeom
    exact sub_eq_zero.mp hGeom.symm
  · intro h1
    rw [h1] at hEval
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hEval
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hEval

end SylowGraphReduction

/-! ==========================================================================
## Part 2A — Centerless `A₄` and `S₄` Affine-Orbit Dichotomies & `d = 1` Collapse
========================================================================== -/

section A4S4Dichotomy

abbrev S4 := Equiv.Perm (Fin 4)
abbrev A4 := alternatingGroup (Fin 4)

lemma card_S4 : Fintype.card S4 = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

lemma card_A4 : Fintype.card A4 = 12 := by
  have hF : (Finset.univ.filter (fun g : S4 => Equiv.Perm.sign g = 1)).card = 12 := by decide
  rw [← hF]
  refine Fintype.card_of_subtype (Finset.univ.filter (fun g : S4 => Equiv.Perm.sign g = 1)) fun g => ?_
  simp [Equiv.Perm.mem_alternatingGroup]

lemma prime_dvd_24_mem {p : ℕ} (hp : p.Prime) (h24 : p ∣ 24) : p ∈ ({2, 3} : Finset ℕ) := by
  have hLe : p ≤ 24 := Nat.le_of_dvd (by decide) h24
  interval_cases p <;> first | exact absurd hp (by decide) | exact absurd h24 (by decide) | decide

lemma prime_dvd_12_mem {p : ℕ} (hp : p.Prime) (h12 : p ∣ 12) : p ∈ ({2, 3} : Finset ℕ) :=
  prime_dvd_24_mem hp (dvd_trans h12 (by decide))

/-- Point stabilizer `Stab_{S₄}(i) ≅ S₃` inside `S₄`. -/
def pointStabS4 (i : Fin 4) : Subgroup S4 where
  carrier := { g | g i = i }
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb => by change a (b i) = i; rw [hb, ha]
  inv_mem' := fun {a} ha => by change a⁻¹ i = i; exact a.symm_apply_eq.mpr ha.symm

lemma card_pointStabS4 (i : Fin 4) : Nat.card (pointStabS4 i) = 6 := by
  classical
  have hTrans : ∀ j : Fin 4, ∃ g : S4, g i = j := fun j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩
  have hOrb : Fintype.card (MulAction.orbit S4 i) = 4 := by
    have hEq : (Finset.univ : Finset (MulAction.orbit S4 i)).image Subtype.val = Finset.univ := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      obtain ⟨g, hg⟩ := hTrans j; exact ⟨⟨j, ⟨g, hg⟩⟩, rfl⟩
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ Subtype.val_injective, hEq,
      Finset.card_univ, Fintype.card_fin]
  have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group S4 i
  rw [hOrb, card_S4] at hOS
  rw [Nat.card_eq_fintype_card]
  have hStabEq : Fintype.card (pointStabS4 i) = Fintype.card (MulAction.stabilizer S4 i) :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- Every 3-cycle in `S₄` lies in `A₄`, fixes a unique point of `Fin 4`, and its centralizer in
`S₄` is cyclic of order 3 (`{1, c, c²}`). -/
lemma s4_order3_props (c : S4) (hc : orderOf c = 3) :
    c ∈ A4 ∧ (∃! i : Fin 4, c i = i) ∧
    (∀ z : S4, z * c = c * z → z = 1 ∨ z = c ∨ z = c * c) := by
  have hc3 : c * c * c = 1 := by
    have := pow_orderOf_eq_one c
    rw [hc] at this
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using this
  have hc1 : c ≠ 1 := fun h => by rw [h, orderOf_one] at hc; omega
  have hA4_fix : ∀ g : S4, g * g * g = 1 → g ≠ 1 →
      Equiv.Perm.sign g = 1 ∧ ∃ i : Fin 4, g i = i ∧ ∀ y : Fin 4, g y = y → y = i := by decide
  obtain ⟨hSgn, ⟨i, hci, hUniq⟩⟩ := hA4_fix c hc3 hc1
  refine ⟨Equiv.Perm.mem_alternatingGroup.mpr hSgn, ⟨i, hci, hUniq⟩, fun z hz => ?_⟩
  -- `z` fixes `i`, and on any `a ≠ i`, `z a ∈ {a, c a, c (c a)}` uniquely determines `z`!
  have hzi : z i = i := by
    have h1 := Equiv.Perm.congr_fun hz i
    simp only [Equiv.Perm.mul_apply, hci] at h1
    exact hUniq (z i) h1.symm
  have hExA : ∃ a : Fin 4, a ≠ i := (show ∀ k : Fin 4, ∃ a : Fin 4, a ≠ k by decide) i
  rcases hExA with ⟨a, hai⟩
  have hOrbit : ∀ x : Fin 4, x = i ∨ x = a ∨ x = c a ∨ x = c (c a) := by
    have hDec : ∀ g : S4, g * g * g = 1 → g ≠ 1 → ∀ i a : Fin 4, g i = i → a ≠ i →
        ∀ x : Fin 4, x = i ∨ x = a ∨ x = g a ∨ x = g (g a) := by decide
    exact hDec c hc3 hc1 i a hci hai
  have hza_ne : z a ≠ i := fun h => hai (z.injective (h.trans hzi.symm))
  have hComm : ∀ x : Fin 4, z (c x) = c (z x) := fun x => Equiv.Perm.congr_fun hz x
  have hMatch : ∀ x : Fin 4,
      (z a = a → z x = x) ∧
      (z a = c a → z x = c x) ∧
      (z a = c (c a) → z x = c (c x)) := fun x => by
    rcases hOrbit x with rfl | rfl | rfl | rfl
    · refine ⟨fun _ => hzi, fun _ => hzi.trans hci.symm, fun _ => hzi.trans (by rw [hci, hci])⟩
    · exact ⟨fun h => h, fun h => h, fun h => h⟩
    · refine ⟨fun h => by rw [hComm a, h], fun h => by rw [hComm a, h], fun h => by rw [hComm a, h]⟩
    · refine ⟨fun h => by rw [hComm (c a), hComm a, h],
        fun h => by rw [hComm (c a), hComm a, h],
        fun h => by rw [hComm (c a), hComm a, h]⟩
  rcases (hOrbit (z a)).resolve_left hza_ne with h0 | h1 | h2
  · left; exact Equiv.ext fun x => (hMatch x).1 h0
  · right; left; exact Equiv.ext fun x => (hMatch x).2.1 h1
  · right; right; exact Equiv.ext fun x => (hMatch x).2.2 h2

/-- Normalizer of an order-3 element `c ∈ S₄` is the point stabilizer of its unique fixed point. -/
lemma s4_norm_order3_le_pointStab {c : S4} {i : Fin 4}
    (hc : orderOf c = 3) (hci : c i = i)
    {g : S4} (hg : g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) :
    g i = i := by
  have hUniq := (s4_order3_props c hc).2.1
  have hFix : c (g i) = g i := by
    rcases hg with h | h
    · have h1 := Equiv.Perm.congr_fun h (g i)
      simp only [Equiv.Perm.mul_apply, perm_inv_apply, hci] at h1
      exact h1.symm
    · have h1 := Equiv.Perm.congr_fun h (g i)
      simp only [Equiv.Perm.mul_apply, perm_inv_apply, hci] at h1
      have h2 := congrArg c h1
      simpa [perm_apply_inv] using h2
  exact hUniq.unique hFix hci

/-- Every subgroup `H ≤ S₄` of order `6` is a point stabilizer `pointStabS4 i`. -/
lemma s4_subgroup_card6_eq_pointStab {H : Subgroup S4} (hCard : Nat.card H = 6) :
    ∃ i : Fin 4, H = pointStabS4 i := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3dvd : 3 ∣ Fintype.card H := by rw [← Nat.card_eq_fintype_card, hCard]; norm_num
  obtain ⟨cH, hcH⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hcOrd : orderOf cH.1 = 3 :=
    (orderOf_injective H.subtype Subtype.coe_injective cH).trans hcH
  obtain ⟨i, hci, _⟩ := (s4_order3_props cH.1 hcOrd).2.1
  let P3 : Subgroup H := Subgroup.zpowers cH
  have hP3Card : Nat.card P3 = 3 := by rw [Nat.card_zpowers, hcH]
  have hP3Idx : P3.index = 2 := by
    have hLag := Subgroup.card_mul_index P3
    rw [hP3Card, hCard] at hLag; omega
  have hP3Norm : P3.Normal := Subgroup.normal_of_index_eq_two hP3Idx
  have hLe : H ≤ pointStabS4 i := fun g hg => by
    have hConjMem : (⟨g, hg⟩ : H) * cH * (⟨g, hg⟩ : H)⁻¹ ∈ P3 :=
      hP3Norm.conj_mem cH (Subgroup.mem_zpowers cH) ⟨g, hg⟩
    rcases Subgroup.mem_zpowers_iff.mp hConjMem with ⟨k, hk⟩
    have hMod : cH ^ k = 1 ∨ cH ^ k = cH ∨ cH ^ k = cH⁻¹ := by
      have hk3 : cH ^ (3 : ℕ) = 1 := hcH ▸ pow_orderOf_eq_one cH
      have hMod' : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hDiv : k = 3 * (k / 3) + k % 3 := by omega
      have hPow : cH ^ k = cH ^ (k % 3) := by
        conv_lhs => rw [hDiv]
        rw [zpow_add, zpow_mul, show cH ^ (3 : ℤ) = 1 from by exact_mod_cast hk3,
          one_zpow, one_mul]
      rw [hPow]
      rcases hMod' with h0 | h1 | h2
      · left; rw [h0]; rfl
      · right; left; rw [h1]; exact zpow_one cH
      · right; right; rw [h2]
        have hInv : cH ^ (2 : ℤ) * cH = 1 := by
          have : cH ^ (2 : ℤ) * cH = cH ^ (3 : ℕ) := by
            rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, ← pow_succ]
          rw [this, hk3]
        exact eq_inv_of_mul_eq_one_left hInv
    have hNe1 : (⟨g, hg⟩ : H) * cH * (⟨g, hg⟩ : H)⁻¹ ≠ 1 := fun h1 => by
      have hc1 : cH = 1 := by
        calc cH = (⟨g, hg⟩ : H)⁻¹ * ((⟨g, hg⟩ : H) * cH * (⟨g, hg⟩ : H)⁻¹) * ⟨g, hg⟩ := by group
          _ = 1 := by rw [h1]; group
      rw [hc1, orderOf_one] at hcH; omega
    have hCases : g * cH.1 * g⁻¹ = cH.1 ∨ g * cH.1 * g⁻¹ = cH.1⁻¹ := by
      rcases hMod with h0 | h1 | h2
      · exfalso; exact hNe1 (hk.symm.trans h0)
      · left; exact congrArg Subtype.val (hk.symm.trans h1)
      · right; exact congrArg Subtype.val (hk.symm.trans h2)
    exact s4_norm_order3_le_pointStab hcOrd hci hCases
  exact ⟨i, Subgroup.eq_of_le_of_card_ge hLe (by rw [hCard, card_pointStabS4])⟩

/-- Every subgroup `H ≤ S₄` of order `12` equals `A₄`. -/
lemma s4_subgroup_card12_eq_A4 {H : Subgroup S4} (hCard : Nat.card H = 12) : H = A4 := by
  have hGen : ∀ x : S4, Equiv.Perm.sign x = 1 →
      ∃ a b : S4, a * a * a = 1 ∧ b * b * b = 1 ∧ x = a * b := by decide
  classical
  have hIdx : H.index = 2 := by
    have hLag := Subgroup.card_mul_index H
    rw [hCard, Nat.card_eq_fintype_card, card_S4] at hLag; omega
  have hNorm : H.Normal := Subgroup.normal_of_index_eq_two hIdx
  have hSqMem : ∀ g : S4, g * g ∈ H := fun g => by
    let q : S4 ⧸ H := QuotientGroup.mk g
    have hq2 : q ^ 2 = 1 := by
      have hCardQ : Fintype.card (S4 ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hIdx]
      simpa [hCardQ] using pow_card_eq_one (x := q)
    have hKer : g * g ∈ (QuotientGroup.mk' H).ker := by
      change QuotientGroup.mk' H (g * g) = 1
      simpa [sq, QuotientGroup.mk'_apply, QuotientGroup.mk_mul] using hq2
    rwa [QuotientGroup.ker_mk'] at hKer
  have h3Sq : ∀ c : S4, c * c * c = 1 → c ∈ H := fun c hc => by
    have hEq : c = (c * c) * (c * c) := by
      calc c = c * (c * c * c) := by rw [hc, mul_one]
        _ = (c * c) * (c * c) := by group
    rw [hEq]; exact hSqMem (c * c)
  have hA4Le : A4 ≤ H := fun g hg => by
    rcases hGen g (Equiv.Perm.mem_alternatingGroup.mp hg) with ⟨a, b, ha, hb, rfl⟩
    exact H.mul_mem (h3Sq a ha) (h3Sq b hb)
  exact (Subgroup.eq_of_le_of_card_ge hA4Le (by
    rw [hCard, Nat.card_eq_fintype_card, card_A4])).symm

/-- Every injective homomorphism `ψ : pointStabS4 i →* S4` is conjugation by some `s : S4`. -/
lemma s4_pointStab_inj_hom_is_conj (i : Fin 4) (ψ : pointStabS4 i →* S4)
    (hInj : Function.Injective ψ) :
    ∃ s : S4, ∀ a : pointStabS4 i, ψ a = s⁻¹ * a.1 * s := by
  have hImCard : Nat.card ψ.range = 6 := by
    rw [Nat.card_congr (Equiv.ofBijective (fun a : pointStabS4 i => (⟨ψ a, ⟨a, rfl⟩⟩ : ψ.range))
      ⟨fun a b h => hInj (congrArg Subtype.val h), fun ⟨y, ⟨a, ha⟩⟩ => ⟨a, Subtype.ext ha⟩⟩).symm,
      card_pointStabS4]
  obtain ⟨j, hj⟩ := s4_subgroup_card6_eq_pointStab hImCard
  have hTransp : ∀ (j' : Fin 4) (t : S4), t j' = j' → t * t = 1 → t ≠ 1 →
      ∃ x : Fin 4, (x ≠ j' ∧ t x = x) ∧ ∀ y : Fin 4, (y ≠ j' ∧ t y = y) → y = x := by decide
  have hUniqT : ∀ (j' : Fin 4) (t₁ t₂ : S4) (x : Fin 4),
      t₁ j' = j' → t₁ * t₁ = 1 → t₁ ≠ 1 → t₁ x = x →
      t₂ j' = j' → t₂ * t₂ = 1 → t₂ ≠ 1 → t₂ x = x →
      x ≠ j' → t₁ = t₂ := by
    intro j' t₁ t₂ x h1j h1s h1n h1x h2j h2s h2n h2x hxj
    refine Equiv.ext fun y => ?_
    by_cases hyj : y = j'
    · rw [hyj, h1j, h2j]
    · by_cases hyx : y = x
      · rw [hyx, h1x, h2x]
      · have hNe1 : t₁ y ≠ j' := fun h => hyj (t₁.injective (h.trans h1j.symm))
        have hNe2 : t₁ y ≠ x := fun h => hyx (t₁.injective (h.trans h1x.symm))
        have hNe3 : t₁ y ≠ y := fun h => by
          obtain ⟨w, _, hw⟩ := hTransp j' t₁ h1j h1s h1n
          exact hyx ((hw y ⟨hyj, h⟩).trans (hw x ⟨hxj, h1x⟩).symm)
        have hNe1' : t₂ y ≠ j' := fun h => hyj (t₂.injective (h.trans h2j.symm))
        have hNe2' : t₂ y ≠ x := fun h => hyx (t₂.injective (h.trans h2x.symm))
        have hNe3' : t₂ y ≠ y := fun h => by
          obtain ⟨w, _, hw⟩ := hTransp j' t₂ h2j h2s h2n
          exact hyx ((hw y ⟨hyj, h⟩).trans (hw x ⟨hxj, h2x⟩).symm)
        have hFin4 : ∀ a b c u v : Fin 4, a ≠ b → c ≠ a → c ≠ b →
            u ≠ a → u ≠ b → u ≠ c → v ≠ a → v ≠ b → v ≠ c → u = v := by decide
        exact hFin4 j' x y (t₁ y) (t₂ y) hxj.symm hyj hyx hNe1 hNe2 hNe3 hNe1' hNe2' hNe3'
  have hExPair : ∀ a : Fin 4, a ≠ i → ∃ u v : Fin 4, u ≠ i ∧ v ≠ i ∧ u ≠ a ∧ v ≠ a ∧ u ≠ v :=
    (show ∀ k a : Fin 4, a ≠ k → ∃ u v : Fin 4, u ≠ k ∧ v ≠ k ∧ u ≠ a ∧ v ≠ a ∧ u ≠ v by decide) i
  let tOf (a : Fin 4) : pointStabS4 i :=
    if ha : a = i then 1
    else
      let u := (hExPair a ha).choose
      let v := (hExPair a ha).choose_spec.choose
      ⟨Equiv.swap u v, by
        have h := (hExPair a ha).choose_spec.choose_spec
        change Equiv.swap u v i = i
        exact Equiv.swap_apply_of_ne_of_ne h.1.symm h.2.1.symm⟩
  have htOf_prop : ∀ a : Fin 4, a ≠ i →
      (tOf a).1 * (tOf a).1 = 1 ∧ (tOf a).1 ≠ 1 ∧ (tOf a).1 a = a := fun a ha => by
    simp only [tOf, ha, ↓reduceDIte]
    have h := (hExPair a ha).choose_spec.choose_spec
    refine ⟨Equiv.swap_mul_self _ _, fun h1 => ?_, Equiv.swap_apply_of_ne_of_ne h.2.2.1.symm h.2.2.2.1.symm⟩
    have := Equiv.Perm.congr_fun h1 (hExPair a ha).choose
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
    exact h.2.2.2.2.symm this
  have hψFixJ : ∀ x : pointStabS4 i, ψ x j = j := fun x => by
    have hMem : ψ x ∈ ψ.range := ⟨x, rfl⟩
    rw [hj] at hMem; exact hMem
  have hf_prop : ∀ a : Fin 4, a ≠ i →
      ψ (tOf a) j = j ∧ ψ (tOf a) * ψ (tOf a) = 1 ∧ ψ (tOf a) ≠ 1 := fun a ha =>
    ⟨hψFixJ (tOf a),
     by rw [← map_mul, show tOf a * tOf a = 1 from Subtype.ext (htOf_prop a ha).1, map_one],
     fun h1 => (htOf_prop a ha).2.1 (congrArg Subtype.val (hInj (h1.trans (map_one ψ).symm)))⟩
  let g : Fin 4 → Fin 4 := fun a =>
    if ha : a = i then j
    else (hTransp j (ψ (tOf a)) (hf_prop a ha).1 (hf_prop a ha).2.1 (hf_prop a ha).2.2).choose
  have hg_spec : ∀ a : Fin 4, a ≠ i → g a ≠ j ∧ ψ (tOf a) (g a) = g a := fun a ha => by
    simp only [g, ha, ↓reduceDIte]
    exact (hTransp j (ψ (tOf a)) (hf_prop a ha).1 (hf_prop a ha).2.1 (hf_prop a ha).2.2).choose_spec.1
  have hg_inj : Function.Injective g := fun a b hab => by
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · exfalso; have h1 : g a = j := by simp [g, ha]
      exact (hg_spec b hb).1 (hab.symm.trans h1)
    · exfalso; have h1 : g b = j := by simp [g, hb]
      exact (hg_spec a ha).1 (hab.trans h1)
    · have hEqF : ψ (tOf a) = ψ (tOf b) :=
        hUniqT j (ψ (tOf a)) (ψ (tOf b)) (g a)
          (hf_prop a ha).1 (hf_prop a ha).2.1 (hf_prop a ha).2.2 (hg_spec a ha).2
          (hf_prop b hb).1 (hf_prop b hb).2.1 (hf_prop b hb).2.2 (hab ▸ (hg_spec b hb).2)
          (hg_spec a ha).1
      have htEq : (tOf a).1 = (tOf b).1 := congrArg Subtype.val (hInj hEqF)
      obtain ⟨w, _, hw⟩ := hTransp i (tOf a).1 (tOf a).2 (htOf_prop a ha).1 (htOf_prop a ha).2.1
      exact (hw a ⟨ha, (htOf_prop a ha).2.2⟩).trans (hw b ⟨hb, htEq ▸ (htOf_prop b hb).2.2⟩).symm
  let sInv : S4 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let s : S4 := sInv⁻¹
  refine ⟨s, fun x => ?_⟩
  have hOnSwap : ∀ u v : Fin 4, u ≠ i → v ≠ i → u ≠ v →
      ∀ hMem : Equiv.swap u v ∈ pointStabS4 i, ψ ⟨Equiv.swap u v, hMem⟩ = s⁻¹ * Equiv.swap u v * s := by
    intro u v hui hvi huv hMem
    have hExA : ∃ a : Fin 4, a ≠ i ∧ a ≠ u ∧ a ≠ v :=
      (show ∀ k u v : Fin 4, ∃ a : Fin 4, a ≠ k ∧ a ≠ u ∧ a ≠ v by decide) i u v
    rcases hExA with ⟨a, hai, hau, hav⟩
    have hSwapEq : (⟨Equiv.swap u v, hMem⟩ : pointStabS4 i) = tOf a := Subtype.ext <|
      hUniqT i (Equiv.swap u v) (tOf a).1 a hMem (Equiv.swap_mul_self u v)
        (fun h1 => huv.symm (by
          have h2 := Equiv.Perm.congr_fun h1 u
          simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
          exact h2))
        (Equiv.swap_apply_of_ne_of_ne hau hav)
        (tOf a).2 (htOf_prop a hai).1 (htOf_prop a hai).2.1 (htOf_prop a hai).2.2 hai
    rw [hSwapEq]
    have hsInv_eq : s⁻¹ = sInv := inv_inv sInv
    have hsj : s j = i := by
      have hgi : sInv i = j := by change g i = j; simp [g]
      calc s j = sInv⁻¹ (sInv i) := by rw [hgi]
        _ = i := perm_inv_apply sInv i
    have hsga : s (g a) = a := perm_inv_apply sInv a
    have hFixJ : (s⁻¹ * Equiv.swap u v * s) j = j := by
      simp only [Equiv.Perm.mul_apply, hsj, Equiv.swap_apply_of_ne_of_ne hui.symm hvi.symm,
        hsInv_eq]; change g i = j; simp [g]
    have hFixGA : (s⁻¹ * Equiv.swap u v * s) (g a) = g a := by
      simp only [Equiv.Perm.mul_apply, hsga, Equiv.swap_apply_of_ne_of_ne hau hav,
        hsInv_eq]; rfl
    have hSq : (s⁻¹ * Equiv.swap u v * s) * (s⁻¹ * Equiv.swap u v * s) = 1 := by
      calc (s⁻¹ * Equiv.swap u v * s) * (s⁻¹ * Equiv.swap u v * s)
          = s⁻¹ * (Equiv.swap u v * Equiv.swap u v) * s := by group
        _ = 1 := by rw [Equiv.swap_mul_self]; group
    have hNe1 : s⁻¹ * Equiv.swap u v * s ≠ 1 := fun h1 => by
      have hSw : Equiv.swap u v = 1 := by
        calc Equiv.swap u v = s * (s⁻¹ * Equiv.swap u v * s) * s⁻¹ := by group
          _ = 1 := by rw [h1]; group
      have h2 := Equiv.Perm.congr_fun hSw u
      simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
      exact huv.symm h2
    exact hUniqT j (ψ (tOf a)) (s⁻¹ * Equiv.swap u v * s) (g a)
      (hf_prop a hai).1 (hf_prop a hai).2.1 (hf_prop a hai).2.2 (hg_spec a hai).2
      hFixJ hSq hNe1 hFixGA (hg_spec a hai).1
  have hGen : ∀ g : S4, g i = i →
      g = 1 ∨
      (∃ u v : Fin 4, u ≠ i ∧ v ≠ i ∧ u ≠ v ∧ g = Equiv.swap u v) ∨
      (∃ u₁ v₁ u₂ v₂ : Fin 4, u₁ ≠ i ∧ v₁ ≠ i ∧ u₁ ≠ v₁ ∧ u₂ ≠ i ∧ v₂ ≠ i ∧ u₂ ≠ v₂ ∧
        g = Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂) :=
    (show ∀ k : Fin 4, ∀ g : S4, g k = k →
      g = 1 ∨
      (∃ u v : Fin 4, u ≠ k ∧ v ≠ k ∧ u ≠ v ∧ g = Equiv.swap u v) ∨
      (∃ u₁ v₁ u₂ v₂ : Fin 4, u₁ ≠ k ∧ v₁ ≠ k ∧ u₁ ≠ v₁ ∧ u₂ ≠ k ∧ v₂ ≠ k ∧ u₂ ≠ v₂ ∧
        g = Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂) by decide) i
  rcases hGen x.1 x.2 with h1 | ⟨u, v, hui, hvi, huv, hEq⟩ | ⟨u₁, v₁, u₂, v₂, hu1, hv1, huv1, hu2, hv2, huv2, hEq⟩
  · have hx1 : x = 1 := Subtype.ext h1
    rw [hx1, map_one]; simp
  · have hM : Equiv.swap u v ∈ pointStabS4 i := hEq ▸ x.2
    have hxEq : x = ⟨Equiv.swap u v, hM⟩ := Subtype.ext hEq
    rw [hxEq, hOnSwap u v hui hvi huv hM]
  · have hM1 : Equiv.swap u₁ v₁ ∈ pointStabS4 i := by
      change Equiv.swap u₁ v₁ i = i; exact Equiv.swap_apply_of_ne_of_ne hu1.symm hv1.symm
    have hM2 : Equiv.swap u₂ v₂ ∈ pointStabS4 i := by
      change Equiv.swap u₂ v₂ i = i; exact Equiv.swap_apply_of_ne_of_ne hu2.symm hv2.symm
    have hxEq : x = ⟨Equiv.swap u₁ v₁, hM1⟩ * ⟨Equiv.swap u₂ v₂, hM2⟩ := Subtype.ext hEq
    rw [hxEq, map_mul, hOnSwap u₁ v₁ hu1 hv1 huv1 hM1, hOnSwap u₂ v₂ hu2 hv2 huv2 hM2]
    change (s⁻¹ * Equiv.swap u₁ v₁ * s) * (s⁻¹ * Equiv.swap u₂ v₂ * s) =
      s⁻¹ * (Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂) * s
    group

/-- Every injective homomorphism `ψ : A4 →* S4` is conjugation by some `s : S4`. -/
lemma s4_A4_inj_hom_is_conj (ψ : A4 →* S4) (hInj : Function.Injective ψ) :
    ∃ s : S4, ∀ a : A4, ψ a = s⁻¹ * a.1 * s := by
  have hImCard : Nat.card ψ.range = 12 := by
    rw [Nat.card_congr (Equiv.ofBijective (fun a : A4 => (⟨ψ a, ⟨a, rfl⟩⟩ : ψ.range))
      ⟨fun a b h => hInj (congrArg Subtype.val h), fun ⟨y, ⟨a, ha⟩⟩ => ⟨a, Subtype.ext ha⟩⟩).symm,
      Nat.card_eq_fintype_card, card_A4]
  have hRange : ψ.range = A4 := s4_subgroup_card12_eq_A4 hImCard
  have hExC : ∀ i : Fin 4, ∃ c : A4, orderOf c.1 = 3 ∧ c.1 i = i := by
    intro i
    have hDec : ∀ i : Fin 4, ∃ c : S4, Equiv.Perm.sign c = 1 ∧ c * c * c = 1 ∧ c ≠ 1 ∧ c i = i := by
      decide
    rcases hDec i with ⟨c, hcA, hc3, hc1, hci⟩
    refine ⟨⟨c, Equiv.Perm.mem_alternatingGroup.mpr hcA⟩,
      orderOf_eq_prime (by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hc3) hc1, hci⟩
  let cOf (i : Fin 4) : A4 := (hExC i).choose
  have hcOf_ord : ∀ i : Fin 4, orderOf (cOf i).1 = 3 := fun i => (hExC i).choose_spec.1
  have hcOf_fix : ∀ i : Fin 4, (cOf i).1 i = i := fun i => (hExC i).choose_spec.2
  have hψc_ord : ∀ i : Fin 4, orderOf (ψ (cOf i)) = 3 := fun i => by
    rw [orderOf_injective ψ hInj (cOf i), ← orderOf_injective A4.subtype Subtype.coe_injective (cOf i)]
    exact hcOf_ord i
  let g : Fin 4 → Fin 4 := fun i => (s4_order3_props (ψ (cOf i)) (hψc_ord i)).2.1.choose
  have hg_fix : ∀ i : Fin 4, ψ (cOf i) (g i) = g i := fun i =>
    (s4_order3_props (ψ (cOf i)) (hψc_ord i)).2.1.choose_spec.1
  have hg_uniq : ∀ i x : Fin 4, ψ (cOf i) x = x → x = g i := fun i x hx =>
    (s4_order3_props (ψ (cOf i)) (hψc_ord i)).2.1.choose_spec.2 x hx
  have hA4_stab_cyc : ∀ (k : Fin 4) (x c : S4),
      Equiv.Perm.sign x = 1 → x k = k → orderOf c = 3 → c k = k →
      x = 1 ∨ x = c ∨ x = c * c := fun k x c hxA hxk hcOrd hck => by
    have hCard3 : (Finset.univ.filter (fun y : S4 => Equiv.Perm.sign y = 1 ∧ y k = k)).card = 3 :=
      (show ∀ m : Fin 4, (Finset.univ.filter (fun y : S4 => Equiv.Perm.sign y = 1 ∧ y m = m)).card = 3 by decide) k
    have hcA : Equiv.Perm.sign c = 1 := Equiv.Perm.mem_alternatingGroup.mp (s4_order3_props c hcOrd).1
    have hcNe1 : c ≠ 1 := fun h => by rw [h, orderOf_one] at hcOrd; omega
    have hc2Ne1 : c * c ≠ 1 := fun h => by
      have hDvd : 3 ∣ 2 := hcOrd ▸ orderOf_dvd_of_pow_eq_one (by simpa [sq] using h)
      omega
    have hcNeC2 : c ≠ c * c := fun h => hcNe1 (mul_left_cancel (a := c) (by simpa using h.symm))
    let S := Finset.univ.filter (fun y : S4 => Equiv.Perm.sign y = 1 ∧ y k = k)
    let T : Finset S4 := {1, c, c * c}
    have hTSub : T ⊆ S := fun y hy => by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hy with rfl | rfl | rfl
      · exact ⟨map_one _, rfl⟩
      · exact ⟨hcA, hck⟩
      · exact ⟨by rw [map_mul, hcA, mul_one], by simp [Equiv.Perm.mul_apply, hck]⟩
    have hTCard : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcNeC2]
      · simp [hcNe1.symm, hc2Ne1.symm]
    have hEqST : T = S := Finset.eq_of_subset_of_card_le hTSub (by rw [hTCard, hCard3])
    have hxInT : x ∈ T := hEqST.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hxk⟩
    simpa [T] using hxInT
  have hStabMap : ∀ (a : A4) (i : Fin 4), a.1 i = i → ψ a (g i) = g i := fun a i hai => by
    rcases hA4_stab_cyc i a.1 (cOf i).1 (Equiv.Perm.mem_alternatingGroup.mp a.2) hai
        (hcOf_ord i) (hcOf_fix i) with h | h | h
    · have ha1 : a = 1 := Subtype.ext h; rw [ha1, map_one]; rfl
    · have haC : a = cOf i := Subtype.ext h; rw [haC]; exact hg_fix i
    · have haC2 : a = cOf i * cOf i := Subtype.ext h
      rw [haC2, map_mul, Equiv.Perm.mul_apply, hg_fix i, hg_fix i]
  have hg_inj : Function.Injective g := fun i j hij => by
    by_contra hne
    have hψj : ψ (cOf j) (g i) = g i := hij ▸ hg_fix j
    have hInA4 : ∀ a : A4, Equiv.Perm.sign (ψ a) = 1 := fun a => by
      have hM : ψ a ∈ A4 := (SetLike.ext_iff.mp hRange (ψ a)).mp ⟨a, rfl⟩
      exact Equiv.Perm.mem_alternatingGroup.mp hM
    have hComm : ψ (cOf i) * ψ (cOf j) = ψ (cOf j) * ψ (cOf i) := by
      rcases hA4_stab_cyc (g i) (ψ (cOf j)) (ψ (cOf i)) (hInA4 _) hψj (hψc_ord i) (hg_fix i) with h | h | h
      · rw [h]; group
      · rw [h]
      · rw [h]; group
    have hCommA : cOf i * cOf j = cOf j * cOf i := hInj (by rw [map_mul, map_mul, hComm])
    have hComm0 : (cOf i).1 * (cOf j).1 = (cOf j).1 * (cOf i).1 := congrArg Subtype.val hCommA
    have hFixIJ : (cOf i).1 ((cOf j).1 i) = (cOf j).1 i := by
      have h1 := Equiv.Perm.congr_fun hComm0 i
      simp only [Equiv.Perm.mul_apply, hcOf_fix i] at h1
      exact h1
    have hEqIJ : (cOf j).1 i = i :=
      (s4_order3_props (cOf i).1 (hcOf_ord i)).2.1.unique hFixIJ (hcOf_fix i)
    exact hne ((s4_order3_props (cOf j).1 (hcOf_ord j)).2.1.unique hEqIJ (hcOf_fix j))
  let sInv : S4 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨sInv⁻¹, fun a => Equiv.ext fun x => ?_⟩
  let y : Fin 4 := sInv⁻¹ x
  have hxy : g y = x := sInv.apply_symm_apply x
  have hFixConj : (a * cOf y * a⁻¹).1 (a.1 y) = a.1 y := by
    change a.1 ((cOf y).1 (a.1⁻¹ (a.1 y))) = a.1 y
    rw [perm_inv_apply, hcOf_fix y]
  have hψConj := hStabMap (a * cOf y * a⁻¹) (a.1 y) hFixConj
  rw [map_mul, map_mul, map_inv] at hψConj
  have hFixY : ψ (cOf y) ((ψ a)⁻¹ (g (a.1 y))) = (ψ a)⁻¹ (g (a.1 y)) := by
    have h1 := congrArg (fun u : Fin 4 => (ψ a)⁻¹ u) hψConj
    simpa [Equiv.Perm.mul_apply, perm_inv_apply] using h1
  have hEqY : (ψ a)⁻¹ (g (a.1 y)) = g y := hg_uniq y _ hFixY
  have hFinal : ψ a x = g (a.1 y) := by
    rw [← hxy, ← hEqY, perm_apply_inv]
  simpa [sInv, y, Equiv.Perm.mul_apply] using hFinal

/-- Every injective homomorphism `ψ : H →* S4` from a non-prime-power subgroup `H ≤ S4`
(`|H| ∈ {6, 12, 24}`) is conjugation by some `s : S4`. -/
lemma s4_nonPrimePower_inj_hom_is_conj (H : Subgroup S4) (ψ : H →* S4)
    (hInj : Function.Injective ψ)
    (hNot2 : ¬ IsPGroup 2 H) (hNot3 : ¬ IsPGroup 3 H) :
    ∃ s : S4, ∀ a : H, ψ a = s⁻¹ * a.1 * s := by
  have hDvd : Nat.card H ∣ 24 := by
    rw [← card_S4, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card H
  have hNotPow2 : ¬ ∃ k, Nat.card H = 2 ^ k := fun ⟨k, hk⟩ => hNot2 (IsPGroup.of_card hk)
  have hNotPow3 : ¬ ∃ k, Nat.card H = 3 ^ k := fun ⟨k, hk⟩ => hNot3 (IsPGroup.of_card hk)
  have hCases : Nat.card H = 6 ∨ Nat.card H = 12 ∨ Nat.card H = 24 := by
    have hPos : 0 < Nat.card H := Nat.card_pos
    have hLe : Nat.card H ≤ 24 := Nat.le_of_dvd (by decide) hDvd
    interval_cases hC : Nat.card H
    · exact absurd ⟨0, by norm_num⟩ hNotPow2
    · exact absurd ⟨1, by norm_num⟩ hNotPow2
    · exact absurd ⟨1, by norm_num⟩ hNotPow3
    · exact absurd ⟨2, by norm_num⟩ hNotPow2
    · omega
    · left; rfl
    · omega
    · exact absurd ⟨3, by norm_num⟩ hNotPow2
    · omega
    · omega
    · omega
    · right; left; rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · right; right; rfl
  rcases hCases with h6 | h12 | h24
  · obtain ⟨i, hi⟩ := s4_subgroup_card6_eq_pointStab h6
    subst hi; exact s4_pointStab_inj_hom_is_conj i ψ hInj
  · have hEq : H = A4 := s4_subgroup_card12_eq_A4 h12
    subst hEq; exact s4_A4_inj_hom_is_conj ψ hInj
  · have hTop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [h24, Nat.card_eq_fintype_card, card_S4])
    subst hTop
    let inc : A4 →* (⊤ : Subgroup S4) := ⟨⟨fun a => ⟨a.1, trivial⟩, rfl⟩, fun _ _ => rfl⟩
    let ψA4 : A4 →* S4 := ψ.comp inc
    have hInjA4 : Function.Injective ψA4 := fun a b h =>
      Subtype.ext (congrArg (fun u : (⊤ : Subgroup S4) => u.1) (hInj h))
    obtain ⟨s, hs⟩ := s4_A4_inj_hom_is_conj ψA4 hInjA4
    refine ⟨s, fun a => ?_⟩
    let z : S4 := a.1⁻¹ * s * ψ a * s⁻¹
    have hzCent : ∀ b : A4, z * b.1 = b.1 * z := fun b => by
      let bT : (⊤ : Subgroup S4) := ⟨b.1, trivial⟩
      have hConjA : a.1 * b.1 * a.1⁻¹ ∈ A4 := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Equiv.Perm.mem_alternatingGroup.mp b.2]; simp
      have h1 := hs ⟨a.1 * b.1 * a.1⁻¹, hConjA⟩
      have h2 : ψA4 ⟨a.1 * b.1 * a.1⁻¹, hConjA⟩ = ψ a * ψA4 b * (ψ a)⁻¹ := by
        change ψ (a * bT * a⁻¹) = ψ a * ψ bT * (ψ a)⁻¹
        rw [map_mul, map_mul, map_inv]
      rw [h2, hs b] at h1
      calc z * b.1 = a.1⁻¹ * s * (ψ a * (s⁻¹ * b.1 * s) * (ψ a)⁻¹) * (ψ a * s⁻¹) := by
            simp only [z]; group
        _ = a.1⁻¹ * s * (s⁻¹ * (a.1 * b.1 * a.1⁻¹) * s) * (ψ a * s⁻¹) := by rw [h1]
        _ = b.1 * z := by simp only [z]; group
    have hz1 : z = 1 := by
      have hDec : ∀ x : S4,
          x * (Equiv.swap 0 1 * Equiv.swap 1 2) = (Equiv.swap 0 1 * Equiv.swap 1 2) * x →
          x * (Equiv.swap 1 2 * Equiv.swap 2 3) = (Equiv.swap 1 2 * Equiv.swap 2 3) * x →
          x = 1 := by decide
      exact hDec z
        (hzCent ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩)
        (hzCent ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩)
    calc ψ a = s⁻¹ * a.1 * z * s := by simp only [z]; group
      _ = s⁻¹ * a.1 * s := by rw [hz1, mul_one]

/-- **Centerless `S₄` Affine-Orbit Dichotomy (`19c-ternary-3arm.md` §2.1):**
Every subgroup `K ≤ Hol(S₄) = EvenPair ⊤ ≤ S₄ × S₄` acting affinely on `S₄` by
`(a, b) • x = a * x * b⁻¹` either fixes a point of `S₄` OR has a prime `p ∈ {2, 3}` dividing
every orbit length. -/
theorem s4_holomorph_orbit_dichotomy (K : Subgroup (EvenPair (⊤ : Subgroup S4))) :
    (∃ x : (⊤ : Subgroup S4), ∀ k : K, k • x = x) ∨
      (∃ p ∈ ({2, 3} : Finset ℕ),
        ∀ x : (⊤ : Subgroup S4), p ∣ Nat.card (MulAction.orbit K x)) := by
  by_contra hNeither
  push Not at hNeither
  rcases hNeither with ⟨hNoFix, hNoPrime⟩
  have hCardTop : Nat.card (⊤ : Subgroup S4) = 24 := by
    rw [Nat.card_congr (Subgroup.topEquiv.toEquiv), Nat.card_eq_fintype_card, card_S4]
  have hNoPrime' : ∀ p : ℕ, p.Prime → p ∣ Nat.card (⊤ : Subgroup S4) →
      ¬ ∀ x : (⊤ : Subgroup S4), p ∣ Nat.card (MulAction.orbit K x) := fun p hp hp24 hAll => by
    obtain ⟨x, hx⟩ := hNoPrime p (prime_dvd_24_mem hp (hCardTop ▸ hp24))
    exact hx (hAll x)
  obtain ⟨H, ψ, hInj, _, _, hNotPG, hContra⟩ :=
    evenPair_dichotomy_contra_graph (⊤ : Subgroup S4) K
      (fun ⟨x, hx⟩ => by obtain ⟨k, hk⟩ := hNoFix x; exact hk (hx k)) hNoPrime'
  obtain ⟨s, hs⟩ := s4_nonPrimePower_inj_hom_is_conj H ψ hInj
    (hNotPG 2 Nat.prime_two (by rw [hCardTop]; decide))
    (hNotPG 3 Nat.prime_three (by rw [hCardTop]; decide))
  obtain ⟨a, ha⟩ := hContra ⟨s, trivial⟩
  exact ha (hs a)

private lemma dvd_24_not_dvd3 (n : ℕ) (h1 : n ∣ 24) (h2 : ¬ 3 ∣ n) :
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  have hLe : n ≤ 24 := Nat.le_of_dvd (by decide) h1
  interval_cases n <;> simp_all

private lemma odd_dvd_24 (n : ℕ) (h1 : n ∣ 24) (h2 : Odd n) : n = 1 ∨ n = 3 := by
  have hLe : n ≤ 24 := Nat.le_of_dvd (by decide) h1
  have hNot2 : ¬ 2 ∣ n := fun h => by rcases h2 with ⟨k, hk⟩; omega
  interval_cases n <;> simp_all

private lemma dvd_16_pow2 (n : ℕ) (h : n ∣ 16) : ∃ k, n = 2 ^ k := by
  have hLe : n ≤ 16 := Nat.le_of_dvd (by decide) h
  interval_cases n
  · exact absurd h (by decide)
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact absurd h (by decide)
  · exact ⟨2, by norm_num⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨4, by norm_num⟩

private lemma subgroup_orderOf_dvd_natCard {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) {x : G} (hx : x ∈ K) : orderOf x ∣ Nat.card K := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card,
    show orderOf x = orderOf (⟨x, hx⟩ : K) from orderOf_injective K.subtype Subtype.coe_injective ⟨x, hx⟩]
  exact orderOf_dvd_card

private lemma zmod7_units_subgroup_cyclic (S : Subgroup (ZMod 7)ˣ) :
    ∃ u ∈ S, ∀ x ∈ S, ∃ n : ℕ, u ^ n = x := by
  classical
  let gen3 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  have hGenAll : ∀ x : (ZMod 7)ˣ, ∃ k : Fin 6, gen3 ^ k.val = x := by decide
  by_cases hBot : S = ⊥
  · exact ⟨1, S.one_mem, fun x hx => ⟨0, by rw [pow_zero]; exact (hBot ▸ hx).symm⟩⟩
  have hExPos : ∃ d : ℕ, 0 < d ∧ gen3 ^ d ∈ S := by
    have : ∃ x ∈ S, x ≠ 1 := by by_contra hAll; push Not at hAll; exact hBot (eq_bot_iff.mpr fun x hx => hAll x hx)
    rcases this with ⟨x, hxS, hx1⟩; obtain ⟨k, hk⟩ := hGenAll x
    exact ⟨k.val, by by_contra h0; rw [show k.val = 0 by omega, pow_zero] at hk; exact hx1 hk.symm, hk ▸ hxS⟩
  let d := Nat.find hExPos; have hdSpec := Nat.find_spec hExPos
  refine ⟨gen3 ^ d, hdSpec.2, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hGenAll x
  have hdDvd : d ∣ k.val := by
    by_contra hnd
    have hRemMem : gen3 ^ (k.val % d) ∈ S := by
      have hEq : gen3 ^ (k.val % d) = x * ((gen3 ^ d) ^ (k.val / d))⁻¹ := by
        rw [← hk, ← pow_mul]
        have hDM : d * (k.val / d) + k.val % d = k.val := Nat.div_add_mod k.val d
        have hP : gen3 ^ k.val = gen3 ^ (d * (k.val / d)) * gen3 ^ (k.val % d) := by rw [← pow_add, hDM]
        rw [hP]; group
      rw [hEq]; exact S.mul_mem hx (S.inv_mem (S.pow_mem hdSpec.2 _))
    exact Nat.find_min hExPos (Nat.mod_lt _ hdSpec.1) ⟨Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h), hRemMem⟩
  rcases hdDvd with ⟨q, hq⟩; exact ⟨q, by rw [← pow_mul, ← hq, hk]⟩

private lemma sylow2_normal_of_card56_n7_eq8 {G : Type*} [Group G] [Finite G]
    (hCard : Nat.card G = 56) (hN7 : Nat.card (Sylow 7 G) = 8)
    (hSy7 : ∀ S : Sylow 7 G, Nat.card S = 7) (Q : Sylow 2 G) (hQ : Nat.card Q = 8) :
    ∀ (m : G), ∀ q ∈ Q.toSubgroup, m * q * m⁻¹ ∈ Q.toSubgroup := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 7 G) := Fintype.ofFinite (Sylow 7 G)
  let U7 : Finset G := Finset.univ.biUnion fun S : Sylow 7 G =>
    Finset.univ.filter (fun x : G => x ∈ S.toSubgroup ∧ x ≠ 1)
  have hDisj7 : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 7 G))
      (fun S : Sylow 7 G => Finset.univ.filter (fun x : G => x ∈ S.toSubgroup ∧ x ≠ 1)) := fun S₁ _ S₂ _ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_filter.mp hx₁ with ⟨_, hxS1, hx1⟩; rcases Finset.mem_filter.mp hx₂ with ⟨_, hxS2, _⟩
    have hOrdX : orderOf x = 7 := by
      have hDvd : orderOf x ∣ 7 := by
        rw [← show Nat.card S₁.toSubgroup = 7 from hSy7 S₁]
        exact subgroup_orderOf_dvd_natCard S₁.toSubgroup hxS1
      exact ((Nat.dvd_prime Nat.prime_seven).mp hDvd).resolve_left (fun h1 => hx1 (orderOf_eq_one_iff.mp h1))
    exact hne (Sylow.ext <|
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxS1) (by rw [Nat.card_zpowers, hOrdX]; exact le_of_eq (hSy7 S₁))).symm.trans
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxS2) (by rw [Nat.card_zpowers, hOrdX]; exact le_of_eq (hSy7 S₂))))
  have hU7card : U7.card = 48 := by
    rw [Finset.card_biUnion hDisj7]
    have hEach : ∀ S : Sylow 7 G, (Finset.univ.filter (fun x : G => x ∈ S.toSubgroup ∧ x ≠ 1)).card = 6 := fun S => by
      let : Fintype S.toSubgroup := Fintype.ofFinite S.toSubgroup
      have hF : (Finset.univ.filter (fun x : S.toSubgroup => x ≠ 1)).card = 6 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
          ← Nat.card_eq_fintype_card, show Nat.card S.toSubgroup = 7 from hSy7 S]
      rw [← hF]
      exact Finset.card_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2.1⟩ : S.toSubgroup))
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 => (Finset.mem_filter.mp hx).2.2 (congrArg Subtype.val h1)⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, fun h1 => (Finset.mem_filter.mp hy).2 (Subtype.ext h1)⟩, rfl⟩)
    simp [hEach, ← Nat.card_eq_fintype_card, hN7]
  let QF : Finset G := Finset.univ.filter (fun x : G => x ∈ Q.toSubgroup)
  have hQFcard : QF.card = 8 := by
    let : Fintype Q.toSubgroup := Fintype.ofFinite Q.toSubgroup
    rw [← show Nat.card Q.toSubgroup = 8 from hQ, Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype QF (by simp [QF])).symm
  have hDisjQU : Disjoint QF U7 := by
    rw [Finset.disjoint_left]; intro x hxQ hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨S, _, hxS⟩
    have hDvd8 : orderOf x ∣ 8 := by rw [← show Nat.card Q.toSubgroup = 8 from hQ]; exact subgroup_orderOf_dvd_natCard Q.toSubgroup (Finset.mem_filter.mp hxQ).2
    have hDvd7 : orderOf x ∣ 7 := by rw [← show Nat.card S.toSubgroup = 7 from hSy7 S]; exact subgroup_orderOf_dvd_natCard S.toSubgroup (Finset.mem_filter.mp hxS).2.1
    exact (Finset.mem_filter.mp hxS).2.2 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) hDvd8 hDvd7))
  have hUnion : QF ∪ U7 = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_union_of_disjoint hDisjQU, hQFcard, hU7card, ← Nat.card_eq_fintype_card, hCard]
  have hMemQ : ∀ x : G, x ∈ Q.toSubgroup ↔ x ∉ U7 := fun x =>
    ⟨fun hx => Finset.disjoint_left.mp hDisjQU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩),
     fun hx => (Finset.mem_filter.mp ((Finset.mem_union.mp (hUnion.symm ▸ Finset.mem_univ x)).resolve_right hx)).2⟩
  intro m q hq
  rw [hMemQ]; intro hInU; rcases Finset.mem_biUnion.mp hInU with ⟨S, _, hxS⟩
  exact (hMemQ q).mp hq <| Finset.mem_biUnion.mpr ⟨m⁻¹ • S, Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m * q * m⁻¹, (Finset.mem_filter.mp hxS).2.1, by simp; group⟩,
      fun h1 => (Finset.mem_filter.mp hxS).2.2 (by rw [h1]; group)⟩⟩

private lemma normal_unique_sylow7_card_le_49 {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [hN : N.Normal] (S : Sylow 7 N) (hS : Nat.card S = 7)
    (gN : N) (hgOrd : orderOf gN.1 = 7)
    (hSub : Subsingleton (Sylow 7 N))
    (hCent : ∀ x₀ x : G, x * gN.1 * x⁻¹ = x₀ * gN.1 * x₀⁻¹ → ∃ k : Fin 7, x = x₀ * gN.1 ^ k.val) :
    Nat.card G ≤ 49 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let Ssub : Subgroup N := S.toSubgroup
  let : Fintype Ssub := Fintype.ofFinite Ssub
  let f : G → Ssub := fun x =>
    let y : N := ⟨x * gN.1 * x⁻¹, hN.conj_mem gN.1 gN.2 x⟩
    have hyOrd : orderOf y = 7 := (orderOf_injective N.subtype Subtype.coe_injective y).symm.trans <| by
      change orderOf (x * gN.1 * x⁻¹) = 7
      rw [show x * gN.1 * x⁻¹ = MulAut.conj x gN.1 from rfl, MulEquiv.orderOf_eq]; exact hgOrd
    ⟨y, by
      have hP : IsPGroup 7 (Subgroup.zpowers y) :=
        IsPGroup.of_card (G := Subgroup.zpowers y) (n := 1) (by rw [Nat.card_zpowers, hyOrd, pow_one])
      obtain ⟨S', hS'⟩ := hP.exists_le_sylow
      change y ∈ S.toSubgroup
      rw [Subsingleton.elim S S']; exact hS' (Subgroup.mem_zpowers y)⟩
  have hFibLe7 : ∀ y : Ssub, (Finset.univ.filter (fun x : G => f x = y)).card ≤ 7 := fun y => by
    by_cases hEm : (Finset.univ.filter (fun x : G => f x = y)).Nonempty
    · rcases hEm with ⟨x₀, hx₀⟩
      refine (Finset.card_le_card (t := (Finset.univ : Finset (Fin 7)).image (fun k => x₀ * gN.1 ^ k.val)) fun x hx => ?_).trans
        (Finset.card_image_le.trans (by simp))
      have hEq : x * gN.1 * x⁻¹ = x₀ * gN.1 * x₀⁻¹ :=
        congrArg (fun u : Ssub => u.1.1) ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)
      obtain ⟨k, hk⟩ := hCent x₀ x hEq
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEm]; simp
  calc Nat.card G = (Finset.univ : Finset G).card := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ = ∑ y : Ssub, (Finset.univ.filter (fun x : G => f x = y)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset Ssub)) (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ _y : Ssub, 7 := Finset.sum_le_sum fun y _ => hFibLe7 y
    _ = 49 := by simp [← Nat.card_eq_fintype_card, show Nat.card Ssub = 7 from hS]

/-- **Centerless `A₄` Affine-Orbit Dichotomy (`19c-ternary-3arm.md` §2.1):**
Every subgroup `K ≤ Hol(A₄) = EvenPair A₄ ≤ S₄ × S₄` acting affinely on `A₄` by
`(a, b) • x = a * x * b⁻¹` either fixes a point of `A₄` OR has a prime `p ∈ {2, 3}` dividing
every orbit length. -/
theorem a4_holomorph_orbit_dichotomy (K : Subgroup (EvenPair A4)) :
    (∃ x : A4, ∀ k : K, k • x = x) ∨
      (∃ p ∈ ({2, 3} : Finset ℕ),
        ∀ x : A4, p ∣ Nat.card (MulAction.orbit K x)) := by
  by_contra hNeither
  push Not at hNeither
  rcases hNeither with ⟨hNoFix, hNoPrime⟩
  have hCardA4 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card, card_A4]
  have hNoPrime' : ∀ p : ℕ, p.Prime → p ∣ Nat.card A4 →
      ¬ ∀ x : A4, p ∣ Nat.card (MulAction.orbit K x) := fun p hp hp12 hAll => by
    obtain ⟨x, hx⟩ := hNoPrime p (prime_dvd_12_mem hp (hCardA4 ▸ hp12))
    exact hx (hAll x)
  obtain ⟨H, ψ, hInj, _, hSylow, hNotPG, hContra⟩ :=
    evenPair_dichotomy_contra_graph A4 K
      (fun ⟨x, hx⟩ => by obtain ⟨k, hk⟩ := hNoFix x; exact hk (hx k)) hNoPrime'
  obtain ⟨s, hs⟩ := s4_nonPrimePower_inj_hom_is_conj H ψ hInj
    (hNotPG 2 Nat.prime_two (by rw [hCardA4]; decide))
    (hNotPG 3 Nat.prime_three (by rw [hCardA4]; decide))
  classical
  have h3dvdH : 3 ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    by_contra hnd
    have hDvd : Nat.card H ∣ 24 := by
      rw [← card_S4, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card H
    have hPow2 : ∃ k, Nat.card H = 2 ^ k := by
      rcases dvd_24_not_dvd3 (Nat.card H) hDvd hnd with h | h | h | h
      · exact ⟨0, by rw [h]; norm_num⟩
      · exact ⟨1, by rw [h]; norm_num⟩
      · exact ⟨2, by rw [h]; norm_num⟩
      · exact ⟨3, by rw [h]; norm_num⟩
    rcases hPow2 with ⟨k, hk⟩
    exact hNotPG 2 Nat.prime_two (by rw [hCardA4]; decide) (IsPGroup.of_card hk)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨cH, hcH⟩ := exists_prime_orderOf_dvd_card 3 h3dvdH
  have hcOrd : orderOf cH.1 = 3 := (orderOf_injective H.subtype Subtype.coe_injective cH).trans hcH
  let Q3 : Subgroup H := Subgroup.zpowers cH
  have hQ3 : IsPGroup 3 Q3 := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hcH, pow_one])
  obtain ⟨x, hx⟩ := hSylow 3 (by rw [hCardA4]; decide) Q3 hQ3
  have hEqC : s⁻¹ * cH.1 * s = x.1⁻¹ * cH.1 * x.1 :=
    (hs cH).symm.trans (hx cH (Subgroup.mem_zpowers cH))
  have hComm : (s * x.1⁻¹) * cH.1 = cH.1 * (s * x.1⁻¹) := by
    have h1 := congrArg (fun u => s * u * x.1⁻¹) hEqC
    simpa [mul_assoc] using h1.symm
  have hProps := s4_order3_props cH.1 hcOrd
  have hsxMem : s * x.1⁻¹ ∈ A4 := by
    rcases hProps.2.2 (s * x.1⁻¹) hComm with h | h | h
    · rw [h]; exact A4.one_mem
    · rw [h]; exact hProps.1
    · rw [h]; exact A4.mul_mem hProps.1 hProps.1
  have hsMem : s ∈ A4 := by
    have : s = (s * x.1⁻¹) * x.1 := by group
    rw [this]; exact A4.mul_mem hsxMem x.2
  obtain ⟨a, ha⟩ := hContra ⟨s, hsMem⟩
  exact ha (hs a)

/-- **Diagonal-Block `A₄` `d = 1` Collapse (`19c-ternary-3arm.md` §2.1):**
Any diagonal-block affine `A₄` separator collapses to a rational cyclic permutation twin of
width `p ∈ {2, 3}` and a complex dimension-1 character twin. -/
theorem diagonalBlockA4_implies_cyclic_perm_twin {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (h : ∀ a : Fin 3, Fin (armLen a + 1) → A4)
    (hInt : RespectsIntervals P h) (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (linksU linksV : List (Fin 3 × Fin 3 × EvenPair A4))
    (hU : ∀ s ∈ P.srcPrems, ∀ e ∈ linksU, cutElem h s e.2.1 = e.2.2 • cutElem h s e.1)
    (hV : ∀ t ∈ P.snkPrems, ∀ e ∈ linksV, cutElem h t e.2.1 = e.2.2 • cutElem h t e.1)
    (hNoCompat : ¬ ∃ x : Fin 3 → A4,
      ∀ e ∈ linksU ++ linksV, x e.2.1 = e.2.2 • x e.1) :
    ∃ p ∈ ({2, 3} : Finset ℕ),
      TwinLE ℚ (multiArmThetaInc 3 armLen) P.toPremSet p ∧
      TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 1 := by
  classical
  obtain ⟨v, hvNoFix⟩ : ∃ v : Fin 3, ¬ ∃ g : A4, ∀ k ∈ holSubgroup (linksU ++ linksV) v, k • g = g := by
    by_contra hAll; push Not at hAll
    exact hNoCompat ((links_compatible_iff_forall_hol_fixed (linksU ++ linksV)).mpr hAll)
  let HolV := holSubgroup (linksU ++ linksV) v
  rcases (a4_holomorph_orbit_dichotomy HolV).resolve_left
      (fun ⟨x, hx⟩ => hvNoFix ⟨x, fun k hk => hx ⟨k, hk⟩⟩) with ⟨p, hpMem, hDiv⟩
  have : Fact p.Prime := ⟨by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpMem
    rcases hpMem with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  have hDivF : ∀ x : A4, p ∣ Fintype.card (MulAction.orbit HolV x) := fun x => by
    rw [← Nat.card_eq_fintype_card]; exact hDiv x
  obtain ⟨hRat, hChar⟩ := affineHolonomy_primeDivOrbits_implies_cyclicTwin P h hInt o r ho hr
    linksU linksV hU hV v p hDivF
  have hp235 : p ∈ ({2, 3, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpMem ⊢
    rcases hpMem with rfl | rfl <;> simp
  obtain ⟨ζ, hζp, hζne⟩ := exists_complex_primRoot_235 hp235
  exact ⟨p, hpMem, hRat, hChar ℂ ζ hζp hζne⟩

/-- **Diagonal-Block `S₄` `d = 1` Collapse (`19c-ternary-3arm.md` §2.1):**
Any diagonal-block affine `S₄` separator collapses to a rational cyclic permutation twin of width
`p ∈ {2, 3}` and a complex dimension-1 character twin. -/
theorem diagonalBlockS4_implies_cyclic_perm_twin {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (h : ∀ a : Fin 3, Fin (armLen a + 1) → (⊤ : Subgroup S4))
    (hInt : RespectsIntervals P h) (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (linksU linksV : List (Fin 3 × Fin 3 × EvenPair (⊤ : Subgroup S4)))
    (hU : ∀ s ∈ P.srcPrems, ∀ e ∈ linksU, cutElem h s e.2.1 = e.2.2 • cutElem h s e.1)
    (hV : ∀ t ∈ P.snkPrems, ∀ e ∈ linksV, cutElem h t e.2.1 = e.2.2 • cutElem h t e.1)
    (hNoCompat : ¬ ∃ x : Fin 3 → (⊤ : Subgroup S4),
      ∀ e ∈ linksU ++ linksV, x e.2.1 = e.2.2 • x e.1) :
    ∃ p ∈ ({2, 3} : Finset ℕ),
      TwinLE ℚ (multiArmThetaInc 3 armLen) P.toPremSet p ∧
      TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 1 := by
  classical
  obtain ⟨v, hvNoFix⟩ : ∃ v : Fin 3,
      ¬ ∃ g : (⊤ : Subgroup S4), ∀ k ∈ holSubgroup (linksU ++ linksV) v, k • g = g := by
    by_contra hAll; push Not at hAll
    exact hNoCompat ((links_compatible_iff_forall_hol_fixed (linksU ++ linksV)).mpr hAll)
  let HolV := holSubgroup (linksU ++ linksV) v
  rcases (s4_holomorph_orbit_dichotomy HolV).resolve_left
      (fun ⟨x, hx⟩ => hvNoFix ⟨x, fun k hk => hx ⟨k, hk⟩⟩) with ⟨p, hpMem, hDiv⟩
  have : Fact p.Prime := ⟨by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpMem
    rcases hpMem with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  have hDivF : ∀ x : (⊤ : Subgroup S4), p ∣ Fintype.card (MulAction.orbit HolV x) := fun x => by
    rw [← Nat.card_eq_fintype_card]; exact hDiv x
  obtain ⟨hRat, hChar⟩ := affineHolonomy_primeDivOrbits_implies_cyclicTwin P h hInt o r ho hr
    linksU linksV hU hV v p hDivF
  have hp235 : p ∈ ({2, 3, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpMem ⊢
    rcases hpMem with rfl | rfl <;> simp
  obtain ⟨ζ, hζp, hζne⟩ := exists_complex_primRoot_235 hp235
  exact ⟨p, hpMem, hRat, hChar ℂ ζ hζp hζne⟩

end A4S4Dichotomy


/-! ==========================================================================
## Part 2B — Centerless `PSL(2,7) ≅ GL(3, ZMod 2)` Affine-Orbit Dichotomy & `d = 1` Collapse
========================================================================== -/

section PSL27Dichotomy

/-- `PSL(2, 7)` realized concretely as `GL(3, ZMod 2)` (order `168`). -/
abbrev GL32 := Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)
abbrev Vec3 := Fin 3 → ZMod 2

def vecE0 : Vec3 := ![1, 0, 0]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma vecE0_ne_zero : vecE0 ≠ 0 := fun h => by have := congrFun h 0; revert this; decide

lemma gl32_det_eq_one (g : GL32) : g.1.det = 1 := by
  rcases (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit with ⟨u, hu⟩
  rw [← hu]
  exact (show ∀ x : ZMod 2, (∃ y : ZMod 2, x * y = 1) → x = 1 by decide) u.1 ⟨u.2, u.3⟩

def gl32Mk (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : M.det = 1) : GL32 :=
  ⟨M, M.adjugate, by rw [Matrix.mul_adjugate, h, one_smul], by rw [Matrix.adjugate_mul, h, one_smul]⟩

lemma gl32_inv_val (g : GL32) : g⁻¹.1 = g.1.adjugate := by
  have h1 : g.1 * g.1.adjugate = 1 := by rw [Matrix.mul_adjugate, gl32_det_eq_one g, one_smul]
  calc g⁻¹.1 = g⁻¹.1 * (g.1 * g.1.adjugate) := by rw [h1, Matrix.mul_one]
    _ = (g⁻¹.1 * g.1) * g.1.adjugate := by rw [Matrix.mul_assoc]
    _ = g.1.adjugate := by rw [show g⁻¹.1 * g.1 = 1 from Units.inv_mul g, Matrix.one_mul]

private lemma gl32_inv_mulVec (g : GL32) (v : Vec3) : g⁻¹.1 *ᵥ (g.1 *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, show g⁻¹.1 * g.1 = 1 from Units.inv_mul g, Matrix.one_mulVec]

private lemma gl32_mulVec_inv (g : GL32) (v : Vec3) : g.1 *ᵥ (g⁻¹.1 *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, show g.1 * g⁻¹.1 = 1 from Units.mul_inv g, Matrix.one_mulVec]

private lemma gl32_mulVec_ne_zero (g : GL32) {v : Vec3} (hv : v ≠ 0) : g.1 *ᵥ v ≠ 0 := fun h0 =>
  hv (by simpa [gl32_inv_mulVec] using congrArg (g⁻¹.1 *ᵥ ·) h0)

instance instMulActionGL32Vec3 : MulAction GL32 Vec3 where
  smul g v := g.1 *ᵥ v
  one_smul v := Matrix.one_mulVec v
  mul_smul g h v := (Matrix.mulVec_mulVec v g.1 h.1).symm

private abbrev NzVec3 := { v : Vec3 // v ≠ 0 }

private instance instMulActionGL32Nz : MulAction GL32 NzVec3 where
  smul g v := ⟨g.1 *ᵥ v.1, gl32_mulVec_ne_zero g v.2⟩
  one_smul v := Subtype.ext (Matrix.one_mulVec v.1)
  mul_smul g h v := Subtype.ext (Matrix.mulVec_mulVec v.1 g.1 h.1).symm

private abbrev Block24 := { p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 //
  p.2.2.1 * p.2.2.2.2.2 - p.2.2.2.1 * p.2.2.2.2.1 = 1 }

private lemma block24_fix_card_le_four (a b c : ZMod 2) (hbc : b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter (fun p : Block24 =>
      a + p.1.1 * b + p.1.2.1 * c = a ∧ p.1.2.2.1 * b + p.1.2.2.2.1 * c = b ∧
      p.1.2.2.2.2.1 * b + p.1.2.2.2.2.2 * c = c)).card ≤ 4 := by
  revert a b c hbc; decide

/-- Point stabilizer `Stab_{GL(3,2)}(v)` of a vector `v ∈ 𝔽₂³`. -/
def pointStabGL32 (v : Vec3) : Subgroup GL32 where
  carrier := { g | g.1 *ᵥ v = v }
  one_mem' := Matrix.one_mulVec v
  mul_mem' := fun {a b} ha hb => by change (a.1 * b.1) *ᵥ v = v; rw [← Matrix.mulVec_mulVec, hb, ha]
  inv_mem' := fun {a} ha => by
    change a⁻¹.1 *ᵥ v = v; simpa [gl32_inv_mulVec] using (congrArg (a⁻¹.1 *ᵥ ·) ha).symm

/-- `GL(3, ZMod 2)` acts transitively on the 7 nonzero vectors of `𝔽₂³`. -/
lemma gl32_transitive_nonzero (v : Vec3) (hv : v ≠ 0) : ∃ g : GL32, g.1 *ᵥ vecE0 = v := by
  have hEx : ∀ a b c : ZMod 2, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∃ M : Matrix (Fin 3) (Fin 3) (ZMod 2), M.det = 1 ∧ M *ᵥ vecE0 = ![a, b, c] := by
    intro a b c hne; fin_cases a <;> fin_cases b <;> fin_cases c
    · exfalso; rcases hne with h | h | h <;> exact h rfl
    · exact ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by decide, by decide⟩
    · exact ⟨!![0, 1, 0; 1, 0, 0; 0, 0, 1], by decide, by decide⟩
    · exact ⟨!![0, 1, 0; 1, 0, 0; 1, 0, 1], by decide, by decide⟩
    · exact ⟨!![1, 0, 0; 0, 1, 0; 0, 0, 1], by decide, by decide⟩
    · exact ⟨!![1, 0, 0; 0, 1, 0; 1, 0, 1], by decide, by decide⟩
    · exact ⟨!![1, 0, 0; 1, 1, 0; 0, 0, 1], by decide, by decide⟩
    · exact ⟨!![1, 0, 0; 1, 1, 0; 1, 0, 1], by decide, by decide⟩
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hAll; push Not at hAll
    exact hv (funext fun i => by fin_cases i <;> simp [hAll.1, hAll.2.1, hAll.2.2])
  rcases hEx (v 0) (v 1) (v 2) hne with ⟨M, hDet, hMul⟩
  refine ⟨gl32Mk M hDet, ?_⟩
  have hvEq : ![v 0, v 1, v 2] = v := funext fun i => by fin_cases i <;> rfl
  rwa [hvEq] at hMul

private def rowOfFin4 : Fin 4 → Vec3
  | 0 => ![1, 0, 0] | 1 => ![1, 1, 0] | 2 => ![1, 0, 1] | 3 => ![1, 1, 1]

private def fin4OfPair (a b : ZMod 2) : Fin 4 :=
  if a = 0 then (if b = 0 then 0 else 2) else (if b = 0 then 1 else 3)

private lemma rowOfFin4_fin4OfPair (a b : ZMod 2) : rowOfFin4 (fin4OfPair a b) = ![1, a, b] := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin4OfPair_rowOfFin4 (i : Fin 4) : fin4OfPair (rowOfFin4 i 1) (rowOfFin4 i 2) = i := by
  fin_cases i <;> decide

private lemma pointStabGL32_e0_col0 (g : pointStabGL32 vecE0) :
    g.1.1 0 0 = 1 ∧ g.1.1 1 0 = 0 ∧ g.1.1 2 0 = 0 := by
  have h0 := congrFun g.2 0; have h1 := congrFun g.2 1; have h2 := congrFun g.2 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, vecE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    mul_one, mul_zero, add_zero] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

private lemma vecMul_first_eq_one (g : pointStabGL32 vecE0) (r : Vec3) (hr : r 0 = 1) :
    (r ᵥ* g.1.1) 0 = 1 := by
  have hc := pointStabGL32_e0_col0 g
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hr, hc.1, hc.2.1, hc.2.2,
    mul_one, mul_zero, add_zero]

/-- Explicit isomorphism `pointStabGL32 vecE0 ≃* S4` via left action on the 4 hyperplanes `![1, a, b]`. -/
noncomputable def pointStabGL32_e0_iso_S4 : pointStabGL32 vecE0 ≃* S4 := by
  classical
  let actFun (g : pointStabGL32 vecE0) (i : Fin 4) : Fin 4 :=
    fin4OfPair ((rowOfFin4 i ᵥ* g⁻¹.1.1) 1) ((rowOfFin4 i ᵥ* g⁻¹.1.1) 2)
  have hActRow : ∀ g : pointStabGL32 vecE0, ∀ i : Fin 4,
      rowOfFin4 (actFun g i) = rowOfFin4 i ᵥ* g⁻¹.1.1 := fun g i => by
    have h0 : (rowOfFin4 i ᵥ* g⁻¹.1.1) 0 = 1 := vecMul_first_eq_one g⁻¹ _ (by fin_cases i <;> rfl)
    dsimp only [actFun]; rw [rowOfFin4_fin4OfPair]
    funext k; fin_cases k
    · exact h0.symm
    · rfl
    · rfl
  have hActOne : ∀ i : Fin 4, actFun 1 i = i := fun i => by
    simpa [actFun, Matrix.vecMul_one] using fin4OfPair_rowOfFin4 i
  have hActMul : ∀ g h : pointStabGL32 vecE0, ∀ i : Fin 4, actFun (g * h) i = actFun g (actFun h i) := fun g h i => by
    have hRow : rowOfFin4 (actFun (g * h) i) = rowOfFin4 (actFun g (actFun h i)) := by
      rw [hActRow, hActRow, hActRow, Matrix.vecMul_vecMul]; rfl
    simpa [fin4OfPair_rowOfFin4] using congrArg (fun r : Vec3 => fin4OfPair (r 1) (r 2)) hRow
  let φ : pointStabGL32 vecE0 →* S4 :=
    ⟨⟨fun g => ⟨actFun g, actFun g⁻¹, fun i => by rw [← hActMul, inv_mul_cancel, hActOne],
        fun i => by rw [← hActMul, mul_inv_cancel, hActOne]⟩, Equiv.ext hActOne⟩,
     fun g h => Equiv.ext (hActMul g h)⟩
  have hInj : Function.Injective φ := fun g h hEq => by
    have hRowEq : ∀ i : Fin 4, rowOfFin4 i ᵥ* g⁻¹.1.1 = rowOfFin4 i ᵥ* h⁻¹.1.1 := fun i => by
      rw [← hActRow, ← hActRow]; exact congrArg rowOfFin4 (Equiv.Perm.congr_fun hEq i)
    refine inv_injective (Subtype.ext (Units.ext <| Matrix.ext fun j k => ?_))
    fin_cases j
    · simpa [rowOfFin4, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun (hRowEq 0) k
    · have h0 := congrFun (hRowEq 0) k; have h1 := congrFun (hRowEq 1) k
      simp only [rowOfFin4, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero] at h0 h1
      rw [h0] at h1; exact add_left_cancel h1
    · have h0 := congrFun (hRowEq 0) k; have h2 := congrFun (hRowEq 2) k
      simp only [rowOfFin4, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero] at h0 h2
      rw [h0] at h2; exact add_left_cancel h2
  let Block24 := { p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 //
    p.2.2.1 * p.2.2.2.2.2 - p.2.2.2.1 * p.2.2.2.2.1 = 1 }
  have hCardB24 : Fintype.card Block24 = 24 := by decide
  let eB24 : pointStabGL32 vecE0 ≃ Block24 :=
    { toFun := fun g => ⟨(g.1.1 0 1, g.1.1 0 2, g.1.1 1 1, g.1.1 1 2, g.1.1 2 1, g.1.1 2 2), by
        have hc := pointStabGL32_e0_col0 g; have hd := gl32_det_eq_one g.1
        rw [Matrix.det_fin_three] at hd
        simpa [hc.1, hc.2.1, hc.2.2] using hd⟩
      invFun := fun ⟨(u0, u1, a, b, c, d), hd⟩ =>
        ⟨gl32Mk !![1, u0, u1; 0, a, b; 0, c, d] (by rw [Matrix.det_fin_three]; simpa using hd), by
          funext k; fin_cases k <;> simp [gl32Mk, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vecE0]⟩
      left_inv := fun g => Subtype.ext <| Units.ext <| Matrix.ext fun r s => by
        have hc := pointStabGL32_e0_col0 g; fin_cases r <;> fin_cases s <;> simp [gl32Mk, hc.1, hc.2.1, hc.2.2]
      right_inv := fun ⟨(_, _, _, _, _, _), _⟩ => Subtype.ext rfl }
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hInj, by rw [Fintype.card_congr eB24, hCardB24, card_S4]⟩)

lemma card_pointStabGL32 (v : Vec3) (hv : v ≠ 0) : Nat.card (pointStabGL32 v) = 24 := by
  classical
  obtain ⟨g, hg⟩ := gl32_transitive_nonzero v hv
  let e : pointStabGL32 vecE0 ≃ pointStabGL32 v :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, by
        change (g.1 * x.1.1 * g⁻¹.1) *ᵥ v = v
        rw [← hg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_inv_mulVec, x.2]⟩
      invFun := fun y => ⟨g⁻¹ * y.1 * g, by
        change (g⁻¹.1 * y.1.1 * g.1) *ᵥ vecE0 = vecE0
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, y.2, ← hg, gl32_inv_mulVec]⟩
      left_inv := fun _ => Subtype.ext (by group)
      right_inv := fun _ => Subtype.ext (by group) }
  rw [← Nat.card_congr e, Nat.card_congr pointStabGL32_e0_iso_S4.toEquiv, Nat.card_eq_fintype_card, card_S4]

lemma card_GL32 : Fintype.card GL32 = 168 := by
  classical
  have hOrbSet : (Finset.univ : Finset (MulAction.orbit GL32 vecE0)).image Subtype.val =
      Finset.univ.filter (fun v : Vec3 => v ≠ 0) := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨⟨_, ⟨g, rfl⟩⟩, rfl⟩; exact gl32_mulVec_ne_zero g vecE0_ne_zero,
           fun hv => by obtain ⟨g, hg⟩ := gl32_transitive_nonzero v hv; exact ⟨⟨v, ⟨g, hg⟩⟩, rfl⟩⟩
  have hOrbCard : Fintype.card (MulAction.orbit GL32 vecE0) = 7 := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ Subtype.val_injective, hOrbSet]; decide
  have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group GL32 vecE0
  have hStab : Fintype.card (MulAction.stabilizer GL32 vecE0) = 24 := by
    rw [Fintype.card_congr (Equiv.refl _ : MulAction.stabilizer GL32 vecE0 ≃ pointStabGL32 vecE0),
      ← Nat.card_eq_fintype_card]
    exact card_pointStabGL32 vecE0 vecE0_ne_zero
  rw [hOrbCard, hStab] at hOS; omega

/-- Outer inverse-transpose involution `τ(M) = (M⁻¹)ᵀ` on `GL(3, ZMod 2)`. -/
def invTransp : MulAut GL32 where
  toFun g := ⟨g⁻¹.1ᵀ, g.1ᵀ,
    by rw [← Matrix.transpose_mul, show g.1 * g⁻¹.1 = 1 from Units.mul_inv g, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, show g⁻¹.1 * g.1 = 1 from Units.inv_mul g, Matrix.transpose_one]⟩
  invFun g := ⟨g⁻¹.1ᵀ, g.1ᵀ,
    by rw [← Matrix.transpose_mul, show g.1 * g⁻¹.1 = 1 from Units.mul_inv g, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, show g⁻¹.1 * g.1 = 1 from Units.inv_mul g, Matrix.transpose_one]⟩
  left_inv g := Units.ext (Matrix.transpose_transpose g.1)
  right_inv g := Units.ext (Matrix.transpose_transpose g.1)
  map_mul' g h := Units.ext (by change ((g * h)⁻¹.1)ᵀ = g⁻¹.1ᵀ * h⁻¹.1ᵀ; rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

lemma invTransp_invol (g : GL32) : invTransp (invTransp g) = g := invTransp.left_inv g

/-- `PGL(2, 7) = GL(3, ZMod 2) ⋊ ⟨τ⟩` of order `336`. -/
@[ext]
structure PGL27 where
  mat : GL32
  out : Bool
deriving DecidableEq

private def pgl27Mul (x y : PGL27) : PGL27 :=
  ⟨if x.out then x.mat * invTransp y.mat else x.mat * y.mat, xor x.out y.out⟩

private def pgl27Inv (x : PGL27) : PGL27 :=
  ⟨if x.out then invTransp x.mat⁻¹ else x.mat⁻¹, x.out⟩

instance instMulPGL27 : Mul PGL27 := ⟨pgl27Mul⟩
instance instOnePGL27 : One PGL27 := ⟨⟨1, false⟩⟩
instance instInvPGL27 : Inv PGL27 := ⟨pgl27Inv⟩

@[simp] lemma pgl27_one_mat : (1 : PGL27).mat = 1 := rfl
@[simp] lemma pgl27_one_out : (1 : PGL27).out = false := rfl
@[simp] lemma pgl27_mul_mat (x y : PGL27) :
    (x * y).mat = if x.out then x.mat * invTransp y.mat else x.mat * y.mat := rfl
@[simp] lemma pgl27_mul_out (x y : PGL27) : (x * y).out = xor x.out y.out := rfl
@[simp] lemma pgl27_inv_mat (x : PGL27) :
    x⁻¹.mat = if x.out then invTransp x.mat⁻¹ else x.mat⁻¹ := rfl
@[simp] lemma pgl27_inv_out (x : PGL27) : x⁻¹.out = x.out := rfl

instance instGroupPGL27 : Group PGL27 where
  mul := (· * ·); one := 1; inv := Inv.inv
  mul_assoc x y z := by
    cases hx : x.out <;> cases hy : y.out <;> cases hz : z.out <;>
      apply PGL27.ext <;> simp [hx, hy, hz, mul_assoc, map_mul, invTransp_invol]
  one_mul x := by apply PGL27.ext <;> simp
  mul_one x := by cases hx : x.out <;> apply PGL27.ext <;> simp [hx]
  inv_mul_cancel x := by
    cases hx : x.out <;> apply PGL27.ext <;> simp [hx, map_inv]

instance instFintypePGL27 : Fintype PGL27 :=
  Fintype.ofEquiv (GL32 × Bool) ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.mat, x.out), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

lemma card_PGL27 : Fintype.card PGL27 = 336 := by
  rw [Fintype.card_congr (⟨fun x : PGL27 => (x.mat, x.out), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩),
    Fintype.card_prod, card_GL32, Fintype.card_bool]

/-- Index-2 normal subgroup `GL(3, ZMod 2) ⊴ PGL(2, 7)`. -/
def gl32Sub : Subgroup PGL27 where
  carrier := { x | x.out = false }
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb => by
    have ha' : a.out = false := ha; have hb' : b.out = false := hb
    change (a * b).out = false; simp [ha', hb']
  inv_mem' := fun {a} ha => ha

instance instNormalGL32Sub : gl32Sub.Normal where
  conj_mem x hx g := by
    have hx' : x.out = false := hx
    change (g * x * g⁻¹).out = false
    cases hg : g.out <;> simp [hx', hg]

def gl32SubEquiv : gl32Sub ≃* GL32 where
  toFun x := x.1.mat; invFun g := ⟨⟨g, false⟩, rfl⟩
  left_inv x := Subtype.ext (PGL27.ext rfl x.2.symm); right_inv _ := rfl
  map_mul' x y := by
    have hx : x.1.out = false := x.2
    change (x.1 * y.1).mat = x.1.mat * y.1.mat; simp [hx]

lemma card_gl32Sub : Nat.card gl32Sub = 168 := by
  rw [Nat.card_congr gl32SubEquiv.toEquiv, Nat.card_eq_fintype_card, card_GL32]

def pglTau : PGL27 := ⟨1, true⟩

private lemma pgl27_pow_gl32 (g : GL32) (n : ℕ) : (⟨g, false⟩ : PGL27) ^ n = ⟨g ^ n, false⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ih]; apply PGL27.ext <;> simp

private lemma pgl27_zpow_gl32 (g : GL32) (z : ℤ) : (⟨g, false⟩ : PGL27) ^ z = ⟨g ^ z, false⟩ := by
  cases z with
  | ofNat n => exact pgl27_pow_gl32 g n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, pgl27_pow_gl32]
    exact PGL27.ext (by simp) (by simp)

private lemma pgl27_out_pow (x : PGL27) (n : ℕ) :
    (x ^ n).out = if n % 2 = 0 then false else x.out := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pgl27_mul_out, ih]
    cases hx : x.out <;> by_cases hmod : n % 2 = 0 <;>
      simp [hmod, show (n + 1) % 2 = 0 ↔ n % 2 ≠ 0 by omega]

private lemma zpow_mod_orderOf {G : Type*} [Group G] {g : G} {m : ℕ} (hm : 0 < m)
    (hOrd : g ^ m = 1) (z : ℤ) : g ^ z = g ^ (z % (m : ℤ)).toNat := by
  have hDiv : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
  have hNN : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
  conv_lhs =>
    rw [hDiv, zpow_add, zpow_mul, show g ^ (m : ℤ) = 1 from by exact_mod_cast hOrd,
      one_zpow, one_mul, ← Int.toNat_of_nonneg hNN, zpow_natCast]

noncomputable def fixSpaceCard (Q : Subgroup GL32) : ℕ := by
  classical exact (Finset.univ.filter (fun v : Vec3 => ∀ g ∈ Q, g.1 *ᵥ v = v)).card

lemma fixSpaceCard_conj (x : GL32) (Q : Subgroup GL32) :
    fixSpaceCard (Q.map (MulAut.conj x).toMonoidHom) = fixSpaceCard Q := by
  classical
  unfold fixSpaceCard
  have hImg : (Finset.univ.filter (fun v : Vec3 => ∀ g ∈ Q, g.1 *ᵥ v = v)).image (fun v => x.1 *ᵥ v) =
      Finset.univ.filter (fun v : Vec3 => ∀ g ∈ Q.map (MulAut.conj x).toMonoidHom, g.1 *ᵥ v = v) := by
    ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩ g hg; rcases Subgroup.mem_map.mp hg with ⟨q, hq, rfl⟩
      change (x.1 * q.1 * x⁻¹.1) *ᵥ (x.1 *ᵥ v) = x.1 *ᵥ v
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_inv_mulVec, hv q hq]
    · intro hw; refine ⟨x⁻¹.1 *ᵥ w, fun q hq => ?_, gl32_mulVec_inv x w⟩
      have h1 := hw (x * q * x⁻¹) (Subgroup.mem_map.mpr ⟨q, hq, rfl⟩)
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, gl32_inv_mulVec] using congrArg (x⁻¹.1 *ᵥ ·) h1
  rw [← hImg, Finset.card_image_of_injective]
  intro u v huv; simpa [gl32_inv_mulVec] using congrArg (x⁻¹.1 *ᵥ ·) huv

/-- Normal Klein-4 transvection subgroup `V₄(e₀) ⊴ pointStabGL32 e₀` (`fixSpaceCard = 2`). -/
def V4_e0 : Subgroup GL32 where
  carrier := { g | g.1 0 0 = 1 ∧ g.1 1 0 = 0 ∧ g.1 2 0 = 0 ∧
                   g.1 1 1 = 1 ∧ g.1 1 2 = 0 ∧ g.1 2 1 = 0 ∧ g.1 2 2 = 1 }
  one_mem' := by decide
  mul_mem' := fun {a b} ⟨a00, a10, a20, a11, a12, a21, a22⟩ ⟨b00, b10, b20, b11, b12, b21, b22⟩ =>
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_three, a00, b00, b10, b20],
     by simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a11, a12, b00, b10, b20],
     by simp [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22, b00, b10, b20],
     by simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a11, a12, b11, b21],
     by simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a11, a12, b12, b22],
     by simp [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22, b11, b21],
     by simp [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22, b12, b22]⟩
  inv_mem' := fun {a} ha => by
    have hSq : a * a = 1 := Units.ext <| Matrix.ext fun r s => by
      rcases ha with ⟨a00, a10, a20, a11, a12, a21, a22⟩
      fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, a00, a10, a20, a11, a12, a21, a22, CharTwo.add_self_eq_zero]
    rwa [inv_eq_of_mul_eq_one_right hSq]

lemma V4_e0_le_pointStab : V4_e0 ≤ pointStabGL32 vecE0 := fun _ ⟨g00, g10, g20, _, _, _, _⟩ =>
  funext fun k => by fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, vecE0, g00, g10, g20]

private lemma V4_e0_conj_pointStab (s0 : pointStabGL32 vecE0) {g : GL32} (hg : g ∈ V4_e0) :
    s0.1 * g * s0.1⁻¹ ∈ V4_e0 := by
  have hc := pointStabGL32_e0_col0 s0
  have hcI : s0.1⁻¹.1 0 0 = 1 ∧ s0.1⁻¹.1 1 0 = 0 ∧ s0.1⁻¹.1 2 0 = 0 := pointStabGL32_e0_col0 s0⁻¹
  rcases hg with ⟨g00, g10, g20, g11, g12, g21, g22⟩
  have hId : s0.1.1 * s0.1⁻¹.1 = 1 := Units.mul_inv s0.1
  have hS0 : ∀ r s : Fin 3, (s0.1 * g * s0.1⁻¹).1 r s =
      ∑ k : Fin 3, (∑ j : Fin 3, s0.1.1 r j * g.1 j k) * s0.1⁻¹.1 k s := fun r s => by
    simp [Units.val_mul, Matrix.mul_apply]
  have hOne11 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 1 = 1 := rfl
  have hOne12 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 2 = 0 := rfl
  have hOne21 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 2 1 = 0 := rfl
  have hOne22 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 2 2 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS0]; simp only [Fin.sum_univ_three, hc.1, hcI.1, hcI.2.1, hcI.2.2, g00, g10, g20,
      one_mul, mul_one, mul_zero, add_zero]
  · rw [hS0]; simp only [Fin.sum_univ_three, hc.2.1, hcI.2.1, hcI.2.2, g10, g20,
      zero_mul, mul_zero, add_zero, zero_add]
  · rw [hS0]; simp only [Fin.sum_univ_three, hc.2.2, hcI.2.1, hcI.2.2, g10, g20,
      zero_mul, mul_zero, add_zero, zero_add]
  · rw [hS0]; simpa only [Matrix.mul_apply, Fin.sum_univ_three, hc.2.1, g10, g20, g11, g12, g21, g22,
      hOne11, zero_mul, mul_one, mul_zero, add_zero, zero_add] using congrFun (congrFun hId 1) 1
  · rw [hS0]; simpa only [Matrix.mul_apply, Fin.sum_univ_three, hc.2.1, g10, g20, g11, g12, g21, g22,
      hOne12, zero_mul, mul_one, mul_zero, add_zero, zero_add] using congrFun (congrFun hId 1) 2
  · rw [hS0]; simpa only [Matrix.mul_apply, Fin.sum_univ_three, hc.2.2, g10, g20, g11, g12, g21, g22,
      hOne21, zero_mul, mul_one, mul_zero, add_zero, zero_add] using congrFun (congrFun hId 2) 1
  · rw [hS0]; simpa only [Matrix.mul_apply, Fin.sum_univ_three, hc.2.2, g10, g20, g11, g12, g21, g22,
      hOne22, zero_mul, mul_one, mul_zero, add_zero, zero_add] using congrFun (congrFun hId 2) 2

lemma card_V4_e0 : Nat.card V4_e0 = 4 := by
  let e : V4_e0 ≃ (ZMod 2 × ZMod 2) :=
    { toFun := fun g => (g.1.1 0 1, g.1.1 0 2)
      invFun := fun (u0, u1) =>
        ⟨gl32Mk !![1, u0, u1; 0, 1, 0; 0, 0, 1] (by rw [Matrix.det_fin_three]; simp),
         ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun g => Subtype.ext <| Units.ext <| Matrix.ext fun r s => by
        rcases g.2 with ⟨g00, g10, g20, g11, g12, g21, g22⟩
        fin_cases r <;> fin_cases s <;> simp [gl32Mk, g00, g10, g20, g11, g12, g21, g22]
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

lemma fixSpace_V4_e0_iff (v : Vec3) : (∀ g ∈ V4_e0, g.1 *ᵥ v = v) ↔ v = 0 ∨ v = vecE0 := by
  constructor
  · intro hv
    have h1 := congrFun (hv (gl32Mk !![1, 1, 0; 0, 1, 0; 0, 0, 1] (by decide)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) 0
    have h2 := congrFun (hv (gl32Mk !![1, 0, 1; 0, 1, 0; 0, 0, 1] (by decide)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) 0
    simp only [gl32Mk, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_mul, zero_mul, add_zero] at h1 h2
    have hv1 : v 1 = 0 := add_left_cancel (by simpa using h1 : v 0 + v 1 = v 0 + 0)
    have hv2 : v 2 = 0 := add_left_cancel (by simpa using h2 : v 0 + v 2 = v 0 + 0)
    rcases zmod2_cases (v 0) with hv0 | hv0
    · left; funext i; fin_cases i <;> simp [hv0, hv1, hv2]
    · right; funext i; fin_cases i <;> simp [vecE0, hv0, hv1, hv2]
  · rintro (rfl | rfl) g hg
    · exact Matrix.mulVec_zero _
    · exact V4_e0_le_pointStab hg

lemma fixSpaceCard_V4_e0 : fixSpaceCard V4_e0 = 2 := by
  classical
  unfold fixSpaceCard
  rw [show Finset.univ.filter (fun v : Vec3 => ∀ g ∈ V4_e0, g.1 *ᵥ v = v) = {0, vecE0} from
    by ext v; simp [fixSpace_V4_e0_iff], Finset.card_pair vecE0_ne_zero.symm]

lemma fixSpaceCard_invTransp_V4_e0 : fixSpaceCard (V4_e0.map invTransp.toMonoidHom) = 4 := by
  classical
  unfold fixSpaceCard
  have hEq : Finset.univ.filter (fun v : Vec3 => ∀ g ∈ V4_e0.map invTransp.toMonoidHom, g.1 *ᵥ v = v) =
      Finset.univ.filter (fun v : Vec3 => v 0 = 0) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      let m1 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
      have h1 := hv _ (Subgroup.mem_map.mpr ⟨gl32Mk m1 (by decide), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
      have hInv : (gl32Mk m1 (by decide))⁻¹.1 = m1 := by rw [gl32_inv_val]; decide
      change (gl32Mk m1 (by decide))⁻¹.1ᵀ *ᵥ v = v at h1
      rw [hInv] at h1
      have hRow := congrFun h1 1
      simp only [m1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero] at hRow
      exact add_right_cancel (by simpa using hRow : v 0 + v 1 = 0 + v 1)
    · intro hv0 g hg; rcases Subgroup.mem_map.mp hg with ⟨q, hq, rfl⟩
      have hSq : q⁻¹ = q := inv_eq_of_mul_eq_one_right (Units.ext <| Matrix.ext fun r s => by
        rcases hq with ⟨a00, a10, a20, a11, a12, a21, a22⟩
        fin_cases r <;> fin_cases s <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, a00, a10, a20, a11, a12, a21, a22, CharTwo.add_self_eq_zero])
      rcases hq with ⟨q00, q10, q20, q11, q12, q21, q22⟩
      funext k; change (q⁻¹.1ᵀ *ᵥ v) k = v k; rw [hSq]
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        hv0, q00, q10, q20, q11, q12, q21, q22]
  rw [hEq]; decide

/-- Over `ZMod 2`, any `3×3` matrix `A` with `det A = 1` satisfies `det(A + I) = tr(A) + tr(adj(A))`. -/
lemma gl32_det_add_one (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hDet : A.det = 1) :
    (A + 1).det = A.trace + A.adjugate.trace := by
  have hA0 : (A.updateRow 0 (Pi.single 0 1)).det = A 1 1 * A 2 2 - A 1 2 * A 2 1 := by
    rw [Matrix.det_fin_three]; simp [Matrix.updateRow_apply]
  have hA1 : (A.updateRow 1 (Pi.single 1 1)).det = A 0 0 * A 2 2 - A 0 2 * A 2 0 := by
    rw [Matrix.det_fin_three]; simp [Matrix.updateRow_apply]
  have hA2 : (A.updateRow 2 (Pi.single 2 1)).det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    rw [Matrix.det_fin_three]; simp [Matrix.updateRow_apply]
  rw [Matrix.det_fin_three] at hDet ⊢
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.adjugate_apply, Matrix.add_apply,
    hA0, hA1, hA2, Matrix.one_apply_eq,
    show (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1 = 0 from rfl,
    show (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 2 = 0 from rfl,
    show (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 0 = 0 from rfl,
    show (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 2 = 0 from rfl,
    show (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 2 0 = 0 from rfl,
    show (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 2 1 = 0 from rfl, add_zero]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination hDet + h2

/-- An order-7 element `g ∈ GL(3, ZMod 2)` fixes no nonzero vector and has `C_{PGL(2,7)}(⟨g, false⟩) = ⟨⟨g, false⟩⟩`. -/
lemma gl32_order7_cent_in_PGL27 (g : GL32) (hg : orderOf g = 7) :
    (∀ v : Vec3, v ≠ 0 → g.1 *ᵥ v ≠ v) ∧
    (∀ y : PGL27, y * ⟨g, false⟩ = ⟨g, false⟩ * y → y ∈ Subgroup.zpowers (⟨g, false⟩ : PGL27)) := by
  classical
  have hNoFix : ∀ v : Vec3, v ≠ 0 → g.1 *ᵥ v ≠ v := fun v hv hFix => by
    have hDvd : 7 ∣ 24 := by
      rw [← hg, ← card_pointStabGL32 v hv, Nat.card_eq_fintype_card]
      have hOrd := orderOf_injective (pointStabGL32 v).subtype Subtype.coe_injective ⟨g, hFix⟩
      rw [show orderOf g = orderOf (⟨g, hFix⟩ : pointStabGL32 v) from hOrd]
      exact orderOf_dvd_card
    exact absurd hDvd (by decide)
  refine ⟨hNoFix, fun y hy => ?_⟩
  have hyOut : y.out = false := by
    by_contra hOut
    have hTrue : y.out = true := by cases h : y.out <;> simp_all
    have hConj : y.mat * invTransp g = g * y.mat := by
      simpa [hTrue] using congrArg PGL27.mat hy
    have hTrEq : (invTransp g).1.trace = g.1.trace := by
      have h1 : (invTransp g).1 = y.mat⁻¹.1 * g.1 * y.mat.1 := by
        calc (invTransp g).1 = (y.mat⁻¹ * (y.mat * invTransp g)).1 := by group
          _ = (y.mat⁻¹ * (g * y.mat)).1 := by rw [hConj]
          _ = y.mat⁻¹.1 * g.1 * y.mat.1 := by simp [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_cycle, show y.mat.1 * y.mat⁻¹.1 = 1 from Units.mul_inv y.mat, Matrix.one_mul]
    have hAddDet : (g.1 + 1).det = 0 := by
      rw [gl32_det_add_one g.1 (gl32_det_eq_one g),
        show g.1.adjugate.trace = (invTransp g).1.trace by change _ = g⁻¹.1ᵀ.trace; rw [Matrix.trace_transpose, gl32_inv_val],
        hTrEq, CharTwo.add_self_eq_zero]
    have hNotInj : ¬ Function.Injective (g.1 + 1).mulVec := fun hInj => by
      let e : Vec3 ≃ₗ[ZMod 2] Vec3 := LinearEquiv.ofBijective (Matrix.toLin' (g.1 + 1)) (Finite.injective_iff_bijective.mp hInj)
      have hInv : LinearMap.toMatrix' e.symm.toLinearMap * (g.1 + 1) = 1 := by
        have hEq : e.toLinearMap = Matrix.toLin' (g.1 + 1) := rfl
        rw [← LinearMap.toMatrix'_toLin' (g.1 + 1), ← hEq, ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
      have hDetMul : (LinearMap.toMatrix' e.symm.toLinearMap).det * (g.1 + 1).det = 1 := by
        rw [← Matrix.det_mul, hInv, Matrix.det_one]
      rw [hAddDet, mul_zero] at hDetMul
      exact zero_ne_one hDetMul
    have hExV : ∃ v : Vec3, v ≠ 0 ∧ (g.1 + 1) *ᵥ v = 0 := by
      by_contra hAll; push Not at hAll
      exact hNotInj fun u w huw => by_contra fun hne => hAll (u - w) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, huw, sub_self])
    rcases hExV with ⟨v, hv, hgv⟩
    apply hNoFix v hv
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hgv
    calc g.1 *ᵥ v = g.1 *ᵥ v + v + v := funext fun i => by simp [add_assoc, CharTwo.add_self_eq_zero]
      _ = v := by rw [hgv, zero_add]
  have hComm : y.mat * g = g * y.mat := by simpa [hyOut] using congrArg PGL27.mat hy
  have hPowInj : Function.Injective (fun k : Fin 7 => (g ^ k.val).1 *ᵥ vecE0) := fun k₁ k₂ hEq => by
    dsimp only at hEq
    by_contra hne
    wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
    · exact this k₂ k₁ hEq.symm (Ne.symm hne) (by omega)
    let d := k₂.val - k₁.val
    have hFixD : (g ^ d).1 *ᵥ vecE0 = vecE0 := by
      have hMul : (g ^ k₁.val)⁻¹ * g ^ k₂.val = g ^ d := by rw [show k₂.val = k₁.val + d by omega, pow_add]; group
      have h1 := congrArg ((g ^ k₁.val)⁻¹.1 *ᵥ ·) hEq
      rw [gl32_inv_mulVec, Matrix.mulVec_mulVec, show (g ^ k₁.val)⁻¹.1 * (g ^ k₂.val).1 = (g ^ d).1 from congrArg Units.val hMul] at h1
      exact h1.symm
    have hOrdD : orderOf (g ^ d) = 7 := by
      rw [orderOf_pow, hg, Nat.Coprime.gcd_eq_one ((Nat.prime_seven.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))), Nat.div_one]
    have hDvd : 7 ∣ 24 := by
      rw [← hOrdD, ← card_pointStabGL32 vecE0 vecE0_ne_zero, Nat.card_eq_fintype_card]
      have hOrd := orderOf_injective (pointStabGL32 vecE0).subtype Subtype.coe_injective ⟨g ^ d, hFixD⟩
      rw [show orderOf (g ^ d) = orderOf (⟨g ^ d, hFixD⟩ : pointStabGL32 vecE0) from hOrd]
      exact orderOf_dvd_card
    exact absurd hDvd (by decide)
  have hImgNz : (Finset.univ.image (fun k : Fin 7 => (g ^ k.val).1 *ᵥ vecE0)) =
      Finset.univ.filter (fun v : Vec3 => v ≠ 0) :=
    Finset.eq_of_subset_of_card_le
      (fun v hv => by rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gl32_mulVec_ne_zero _ vecE0_ne_zero⟩)
      (by rw [Finset.card_image_of_injective _ hPowInj, Finset.card_univ, Fintype.card_fin]
          exact le_of_eq (by decide : (Finset.univ.filter (fun v : Vec3 => v ≠ 0)).card = 7).symm)
  have hyMem : y.mat.1 *ᵥ vecE0 ∈ Finset.univ.image (fun k : Fin 7 => (g ^ k.val).1 *ᵥ vecE0) := by
    rw [hImgNz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gl32_mulVec_ne_zero y.mat vecE0_ne_zero⟩
  rcases Finset.mem_image.mp hyMem with ⟨k, _, hk⟩
  have hMatEq : y.mat = g ^ k.val := Units.ext <| Matrix.ext_of_mulVec_single fun i => by
    have hiNz : (Pi.single i (1 : ZMod 2) : Vec3) ≠ 0 := fun h0 => by have := congrFun h0 i; simp at this
    have hiMem : (Pi.single i (1 : ZMod 2) : Vec3) ∈ Finset.univ.image (fun m : Fin 7 => (g ^ m.val).1 *ᵥ vecE0) := by
      rw [hImgNz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNz⟩
    rcases Finset.mem_image.mp hiMem with ⟨m, _, hm⟩
    rw [← hm]
    calc y.mat.1 *ᵥ ((g ^ m.val).1 *ᵥ vecE0) = (y.mat * g ^ m.val).1 *ᵥ vecE0 := by rw [Matrix.mulVec_mulVec]; rfl
      _ = (g ^ m.val * y.mat).1 *ᵥ vecE0 := by rw [Commute.pow_right hComm m.val]
      _ = (g ^ m.val).1 *ᵥ ((g ^ k.val).1 *ᵥ vecE0) := by rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hk]
      _ = (g ^ k.val).1 *ᵥ ((g ^ m.val).1 *ᵥ vecE0) := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← pow_add, add_comm, pow_add, Units.val_mul, ← Matrix.mulVec_mulVec]
  exact Subgroup.mem_zpowers_iff.mpr ⟨(k.val : ℤ), by rw [zpow_natCast, pgl27_pow_gl32]; exact PGL27.ext hMatEq.symm hyOut.symm⟩

/-- Every `p`-subgroup `Q ≤ GL(3, ZMod 2)` with `p ∤ 7` fixes a nonzero vector of `𝔽₂³`. -/
lemma gl32_pGroup_fixes_nonzero {p : ℕ} [hp : Fact p.Prime] (hp7 : ¬ p ∣ 7)
    (Q : Subgroup GL32) (hQ : IsPGroup p Q) :
    ∃ v : Vec3, v ≠ 0 ∧ ∀ q ∈ Q, q.1 *ᵥ v = v := by
  classical
  by_contra hNoFix; push Not at hNoFix
  obtain ⟨k, hk⟩ := hQ.exists_card_eq
  have hDivAll : ∀ v : NzVec3, p ∣ Fintype.card (MulAction.orbit Q v) := fun v => by
    have hDvdQ : Fintype.card (MulAction.orbit Q v) ∣ p ^ k := by
      rw [← hk, Nat.card_eq_fintype_card]
      exact ⟨Fintype.card (MulAction.stabilizer Q v), (MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q v).symm⟩
    have hGt1 : 1 < Fintype.card (MulAction.orbit Q v) := by
      by_contra hLe1
      have : Subsingleton (MulAction.orbit Q v) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨q, hq, hqNe⟩ := hNoFix v.1 v.2
      exact hqNe (congrArg (fun u => u.1.1) (Subsingleton.elim (⟨(⟨q, hq⟩ : Q) • v, ⟨⟨q, hq⟩, rfl⟩⟩ : MulAction.orbit Q v) ⟨v, MulAction.mem_orbit_self v⟩))
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp.out).mp hDvdQ
    rw [hj] at hGt1 ⊢
    have hjPos : 0 < j := by by_contra h0; rw [show j = 0 by omega, pow_zero] at hGt1; omega
    exact dvd_pow_self p (by omega)
  let OQ := MulAction.orbitRel.Quotient Q NzVec3
  have hSum7 : ∑ q : OQ, Fintype.card (MulAction.orbit Q (Quotient.out q)) = 7 := by
    have hCardNz : Fintype.card NzVec3 = 7 := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (fun v : Vec3 => v ≠ 0)) (by simp)]; decide
    rw [← hCardNz]
    let e : (Σ q : OQ, MulAction.orbit Q (Quotient.out q)) ≃ NzVec3 :=
      { toFun := fun ⟨_, y⟩ => y.1
        invFun := fun y => ⟨Quotient.mk (MulAction.orbitRel Q NzVec3) y,
          ⟨y, (MulAction.orbitRel Q NzVec3).symm (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Q NzVec3) y)))⟩⟩
        left_inv := fun ⟨q, ⟨y, hy⟩⟩ => by
          have hq : Quotient.mk (MulAction.orbitRel Q NzVec3) y = q := (Quotient.sound hy).trans (Quotient.out_eq q)
          refine Sigma.ext hq ?_; subst hq; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_congr e, Fintype.card_sigma]
  exact hp7 (hSum7 ▸ Finset.dvd_sum fun q _ => hDivAll (Quotient.out q))

/-- Every element `t ∈ GL(3, ZMod 2)` of order `3` has centralizer `C_{GL(3,2)}(t) = ⟨t⟩`. -/
lemma gl32_order3_cent_in_GL32 (t : GL32) (ht : orderOf t = 3) :
    ∀ h : GL32, h * t = t * h → h = 1 ∨ h = t ∨ h = t * t := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, hv, hvFix⟩ := gl32_pGroup_fixes_nonzero (p := 3) (by decide) (Subgroup.zpowers t)
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht, pow_one]))
  obtain ⟨g, hg⟩ := gl32_transitive_nonzero v hv
  let t' : pointStabGL32 vecE0 := ⟨g⁻¹ * t * g, by
    change (g⁻¹.1 * t.1 * g.1) *ᵥ vecE0 = vecE0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hvFix t (Subgroup.mem_zpowers t), ← hg, gl32_inv_mulVec]⟩
  have ht'Ord : orderOf t'.1 = 3 := by
    rw [show t'.1 = MulAut.conj g⁻¹ t by simp [t'], MulEquiv.orderOf_eq]; exact ht
  -- `t'` fixes no nonzero vector other than `vecE0` (its `2×2` block has order 3, fixing only `0` in `𝔽₂²`).
  have hUniqFix : ∀ w : Vec3, t'.1.1 *ᵥ w = w → w = 0 ∨ w = vecE0 := fun w hw => by
    have ht3 : t'.1.1 * t'.1.1 * t'.1.1 = 1 := by
      have hP : t'.1 ^ 3 = 1 := by simpa [ht'Ord] using pow_orderOf_eq_one t'.1
      have h3 : t'.1 * t'.1 * t'.1 = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hP
      exact congrArg Units.val h3
    have hc := pointStabGL32_e0_col0 t'
    have hA_ne1 : ¬ (t'.1.1 1 1 = 1 ∧ t'.1.1 1 2 = 0 ∧ t'.1.1 2 1 = 0 ∧ t'.1.1 2 2 = 1) := by
      rintro ⟨h11, h12, h21, h22⟩
      have hSq : t'.1 * t'.1 = 1 := Units.ext <| Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2, h11, h12, h21, h22, CharTwo.add_self_eq_zero]
      exact absurd (ht'Ord ▸ orderOf_dvd_of_pow_eq_one (n := 2) (by simpa [sq] using hSq)) (by decide)
    have h22 : ∀ a b c d x y : ZMod 2,
        (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![a, b; c, d] * !![a, b; c, d] = 1 →
        ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) → a * x + b * y = x → c * x + d * y = y → x = 0 ∧ y = 0 := by decide
    have hA3 : (!![t'.1.1 1 1, t'.1.1 1 2; t'.1.1 2 1, t'.1.1 2 2] : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
        !![t'.1.1 1 1, t'.1.1 1 2; t'.1.1 2 1, t'.1.1 2 2] * !![t'.1.1 1 1, t'.1.1 1 2; t'.1.1 2 1, t'.1.1 2 2] = 1 := by
      ext r s; have hE := congrFun (congrFun ht3 r.succ) s.succ
      fin_cases r <;> fin_cases s <;> simpa [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hc.1, hc.2.1, hc.2.2] using hE
    have hw1 := congrFun hw 1; have hw2 := congrFun hw 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc.2.1, hc.2.2, zero_mul, zero_add] at hw1 hw2
    obtain ⟨hw1z, hw2z⟩ := h22 _ _ _ _ (w 1) (w 2) hA3 hA_ne1 hw1 hw2
    rcases zmod2_cases (w 0) with hw0 | hw0
    · left; funext i; fin_cases i <;> simp [hw0, hw1z, hw2z]
    · right; funext i; fin_cases i <;> simp [vecE0, hw0, hw1z, hw2z]
  intro h hComm
  let h' : GL32 := g⁻¹ * h * g
  have hh'Comm : h' * t'.1 = t'.1 * h' := by
    calc h' * t'.1 = g⁻¹ * (h * t) * g := by simp [h', t']; group
      _ = g⁻¹ * (t * h) * g := by rw [hComm]
      _ = t'.1 * h' := by simp [h', t']; group
  have hh'Mem : h' ∈ pointStabGL32 vecE0 :=
    (hUniqFix _ (by rw [Matrix.mulVec_mulVec, show t'.1.1 * h'.1 = (t'.1 * h').1 from rfl, ← hh'Comm,
      show (h' * t'.1).1 = h'.1 * t'.1.1 from rfl, ← Matrix.mulVec_mulVec, t'.2])).resolve_left (gl32_mulVec_ne_zero h' vecE0_ne_zero)
  let e := pointStabGL32_e0_iso_S4
  have het'Ord : orderOf (e t') = 3 := by
    rw [MulEquiv.orderOf_eq, ← orderOf_injective (pointStabGL32 vecE0).subtype Subtype.coe_injective t']; exact ht'Ord
  rcases (s4_order3_props (e t') het'Ord).2.2 (e ⟨h', hh'Mem⟩)
      (by rw [← map_mul, ← map_mul]; exact congrArg e (Subtype.ext hh'Comm)) with h0 | h1 | h2
  · left; have hEq : g⁻¹ * h * g = 1 := congrArg Subtype.val (e.injective (h0.trans (map_one e).symm))
    calc h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      _ = 1 := by rw [hEq]; group
  · right; left; have hEq : g⁻¹ * h * g = g⁻¹ * t * g := congrArg Subtype.val (e.injective h1)
    calc h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      _ = g * (g⁻¹ * t * g) * g⁻¹ := by rw [hEq]
      _ = t := by group
  · right; right; have hEq : g⁻¹ * h * g = (g⁻¹ * t * g) * (g⁻¹ * t * g) :=
      congrArg Subtype.val (e.injective (h2.trans (map_mul e t' t').symm))
    calc h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      _ = g * ((g⁻¹ * t * g) * (g⁻¹ * t * g)) * g⁻¹ := by rw [hEq]
      _ = t * t := by group

/-- Any order-8 subgroup `Q ≤ GL(3, ZMod 2)` fixes a UNIQUE nonzero vector of `𝔽₂³`. -/
lemma gl32_order8_unique_nonzero_fix (Q : Subgroup GL32) (hCard : Nat.card Q = 8) :
    ∃! v : Vec3, v ≠ 0 ∧ ∀ q ∈ Q, q.1 *ᵥ v = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv, hvFix⟩ := gl32_pGroup_fixes_nonzero (p := 2) (by decide) Q (IsPGroup.of_card (n := 3) (by rw [hCard]; norm_num))
  refine ⟨v, ⟨hv, hvFix⟩, fun w ⟨hw, hwFix⟩ => by_contra fun hne => ?_⟩
  obtain ⟨g, hg⟩ := gl32_transitive_nonzero v hv
  let w' : Vec3 := g⁻¹.1 *ᵥ w
  have hw'Nz : w' ≠ 0 := gl32_mulVec_ne_zero g⁻¹ hw
  have hw'NeE0 : w' ≠ vecE0 := fun h0 => hne (by simpa [w', gl32_mulVec_inv, hg] using congrArg (g.1 *ᵥ ·) h0)
  have hB4 := block24_fix_card_le_four (w' 0) (w' 1) (w' 2)
  have hbc : w' 1 ≠ 0 ∨ w' 2 ≠ 0 := by
    by_contra hAll; push Not at hAll
    rcases zmod2_cases (w' 0) with hw0 | hw0
    · exact hw'Nz (funext fun i => by fin_cases i <;> simp [hw0, hAll.1, hAll.2])
    · exact hw'NeE0 (funext fun i => by fin_cases i <;> simp [vecE0, hw0, hAll.1, hAll.2])
  let f : Q → { p : Block24 //
      w' 0 + p.1.1 * w' 1 + p.1.2.1 * w' 2 = w' 0 ∧ p.1.2.2.1 * w' 1 + p.1.2.2.2.1 * w' 2 = w' 1 ∧
      p.1.2.2.2.2.1 * w' 1 + p.1.2.2.2.2.2 * w' 2 = w' 2 } := fun q =>
    let x : pointStabGL32 vecE0 := ⟨g⁻¹ * q.1 * g, by
      change (g⁻¹.1 * q.1.1 * g.1) *ᵥ vecE0 = vecE0
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hvFix q.1 q.2, ← hg, gl32_inv_mulVec]⟩
    have hxW : x.1.1 *ᵥ w' = w' := by
      change (g⁻¹.1 * q.1.1 * g.1) *ᵥ (g⁻¹.1 *ᵥ w) = g⁻¹.1 *ᵥ w
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_mulVec_inv, hwFix q.1 q.2]
    ⟨⟨(x.1.1 0 1, x.1.1 0 2, x.1.1 1 1, x.1.1 1 2, x.1.1 2 1, x.1.1 2 2), by
      have hc := pointStabGL32_e0_col0 x; have hd := gl32_det_eq_one x.1
      rw [Matrix.det_fin_three] at hd; simpa [hc.1, hc.2.1, hc.2.2] using hd⟩, by
      have hc := pointStabGL32_e0_col0 x
      have h0 := congrFun hxW 0; have h1 := congrFun hxW 1; have h2 := congrFun hxW 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2, one_mul, zero_mul, zero_add] at h0 h1 h2
      exact ⟨h0, h1, h2⟩⟩
  have hfInj : Function.Injective f := fun q₁ q₂ hEq => Subtype.ext <| by
    have hT := congrArg (fun z => z.1.1) hEq
    have hMat : (g⁻¹ * q₁.1 * g).1 = (g⁻¹ * q₂.1 * g).1 := Matrix.ext fun r s => by
      have hx1 : g⁻¹ * q₁.1 * g ∈ pointStabGL32 vecE0 := by
        change (g⁻¹.1 * q₁.1.1 * g.1) *ᵥ vecE0 = vecE0
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hvFix q₁.1 q₁.2, ← hg, gl32_inv_mulVec]
      have hx2 : g⁻¹ * q₂.1 * g ∈ pointStabGL32 vecE0 := by
        change (g⁻¹.1 * q₂.1.1 * g.1) *ᵥ vecE0 = vecE0
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hvFix q₂.1 q₂.2, ← hg, gl32_inv_mulVec]
      have hc1 : (g⁻¹ * q₁.1 * g).1 0 0 = 1 ∧ (g⁻¹ * q₁.1 * g).1 1 0 = 0 ∧ (g⁻¹ * q₁.1 * g).1 2 0 = 0 :=
        pointStabGL32_e0_col0 ⟨_, hx1⟩
      have hc2 : (g⁻¹ * q₂.1 * g).1 0 0 = 1 ∧ (g⁻¹ * q₂.1 * g).1 1 0 = 0 ∧ (g⁻¹ * q₂.1 * g).1 2 0 = 0 :=
        pointStabGL32_e0_col0 ⟨_, hx2⟩
      simp only [f, Prod.mk.injEq] at hT
      rcases hT with ⟨h01, h02, h11, h12, h21, h22⟩
      fin_cases r <;> fin_cases s <;>
        first | exact hc1.1.trans hc2.1.symm | exact hc1.2.1.trans hc2.2.1.symm
              | exact hc1.2.2.trans hc2.2.2.symm | exact h01 | exact h02
              | exact h11 | exact h12 | exact h21 | exact h22
    have hConj : g⁻¹ * q₁.1 * g = g⁻¹ * q₂.1 * g := Units.ext hMat
    calc q₁.1 = g * (g⁻¹ * q₁.1 * g) * g⁻¹ := by group
      _ = g * (g⁻¹ * q₂.1 * g) * g⁻¹ := by rw [hConj]
      _ = q₂.1 := by group
  classical
  have h8le4 : 8 ≤ 4 := calc 8 = Fintype.card Q := by rw [← Nat.card_eq_fintype_card, hCard]
    _ ≤ Fintype.card { p : Block24 //
          w' 0 + p.1.1 * w' 1 + p.1.2.1 * w' 2 = w' 0 ∧ p.1.2.2.1 * w' 1 + p.1.2.2.2.1 * w' 2 = w' 1 ∧
          p.1.2.2.2.2.1 * w' 1 + p.1.2.2.2.2.2 * w' 2 = w' 2 } := Fintype.card_le_of_injective f hfInj
    _ = (Finset.univ.filter _).card := Fintype.card_of_subtype _ (by simp)
    _ ≤ 4 := hB4 hbc
  omega

/-- Shared Sylow-7 theorem: any subgroup `M ≤ GL(3, ZMod 2)` with `7 ∣ |M|` and `n_7(M) > 1`
equals ALL of `GL(3, ZMod 2)` (ruling out `|M| = 56` via the unique fixed vector of Sylow-2)! -/
lemma gl32_subgroup_of_7_and_n7_gt_one (M : Subgroup GL32) (h7 : 7 ∣ Nat.card M)
    (hN7Gt1 : 1 < Nat.card (Sylow 7 M)) : M = ⊤ := by
  classical
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hDvd168 : Nat.card M ∣ 168 := by
    rw [← card_GL32, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card M
  have hSy7Card : ∀ S : Sylow 7 M, Nat.card S = 7 := fun S => by
    rw [S.card_eq_multiplicity]
    have hGe : 1 ≤ (Nat.card M).factorization 7 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_seven Nat.card_pos.ne').mp h7
    have hLt : (Nat.card M).factorization 7 < 2 := by
      by_contra h2; push Not at h2
      exact absurd (dvd_trans ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_seven Nat.card_pos.ne').mpr h2) hDvd168) (by decide)
    rw [show (Nat.card M).factorization 7 = 1 by omega, pow_one]
  obtain ⟨S₀⟩ := Sylow.nonempty (p := 7) (G := M)
  have hN7DvdIdx : Nat.card (Sylow 7 M) ∣ S₀.toSubgroup.index := Sylow.card_dvd_index S₀
  have hLag : 7 * S₀.toSubgroup.index = Nat.card M := by
    have hL := Subgroup.card_mul_index S₀.toSubgroup
    rwa [show Nat.card S₀.toSubgroup = 7 from hSy7Card S₀] at hL
  have hN7Dvd24 : Nat.card (Sylow 7 M) ∣ 24 :=
    dvd_trans hN7DvdIdx (by
      rcases hDvd168 with ⟨c, hc⟩
      refine ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) ?_⟩
      rw [← mul_assoc, hLag, ← hc])
  have hN7Mod : Nat.card (Sylow 7 M) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 M
  have hN7Eq8 : Nat.card (Sylow 7 M) = 8 := by
    have hLe : Nat.card (Sylow 7 M) ≤ 24 := Nat.le_of_dvd (by decide) hN7Dvd24
    interval_cases hN : Nat.card (Sylow 7 M) <;>
      first | rfl | omega | exact absurd hN7Mod (by decide)
  have h56dvd : 56 ∣ Nat.card M := by rcases (hN7Eq8 ▸ hN7DvdIdx) with ⟨k, hk⟩; exact ⟨k, by linarith⟩
  rcases h56dvd with ⟨k, hk⟩
  have hk3 : k ∣ 3 := by
    rcases hDvd168 with ⟨c, hc⟩
    refine ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 56) ?_⟩
    rw [← mul_assoc, ← hk, ← hc]
  rcases (Nat.dvd_prime Nat.prime_three).mp hk3 with rfl | rfl
  · exfalso
    have hCard56 : Nat.card M = 56 := by omega
    obtain ⟨Q⟩ := Sylow.nonempty (p := 2) (G := M)
    have hQcard : Nat.card Q = 8 := by
      rw [Q.card_eq_multiplicity, hCard56]
      have hGe3 : 3 ≤ (56 : ℕ).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by decide)).mp (by decide)
      have hLt4 : ¬ 4 ≤ (56 : ℕ).factorization 2 := fun h4 =>
        absurd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by decide)).mpr h4) (by decide)
      rw [show (56 : ℕ).factorization 2 = 3 by omega]; norm_num
    have hQnorm := sylow2_normal_of_card56_n7_eq8 hCard56 hN7Eq8 hSy7Card Q hQcard
    let QG : Subgroup GL32 := Q.toSubgroup.map M.subtype
    obtain ⟨v, ⟨hv, hvFix⟩, hvUniq⟩ := gl32_order8_unique_nonzero_fix QG
      (by rw [Subgroup.card_map_of_injective M.subtype_injective, show Nat.card Q.toSubgroup = 8 from hQcard])
    obtain ⟨gM, hgM⟩ := exists_prime_orderOf_dvd_card 7 (by rw [← Nat.card_eq_fintype_card, hCard56]; decide : 7 ∣ Fintype.card M)
    have hgOrd : orderOf gM.1 = 7 := (orderOf_injective M.subtype Subtype.coe_injective gM).trans hgM
    have hgvFix : ∀ q ∈ QG, q.1 *ᵥ (gM.1.1 *ᵥ v) = gM.1.1 *ᵥ v := fun q hq => by
      rcases Subgroup.mem_map.mp hq with ⟨qM, hqM, rfl⟩
      have h1 := hvFix (gM⁻¹ * qM * gM).1 (Subgroup.mem_map.mpr ⟨gM⁻¹ * qM * gM, by simpa [inv_inv] using hQnorm gM⁻¹ qM hqM, rfl⟩)
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, gl32_mulVec_inv] using congrArg (gM.1.1 *ᵥ ·) h1
    exact (gl32_order7_cent_in_PGL27 gM.1 hgOrd).1 v hv (hvUniq _ ⟨gl32_mulVec_ne_zero gM.1 hv, hgvFix⟩)
  · exact Subgroup.eq_top_of_card_eq M (by rw [hk, Nat.card_eq_fintype_card, card_GL32])

/-- **5-Line Odd-Orbit Lemma:** Every subgroup `M ≤ GL(3, ZMod 2)` with `|M| ∣ 24` lies in either
a point stabilizer `pointStabGL32 v` or a hyperplane stabilizer `(pointStabGL32 α).map invTransp`. -/
lemma gl32_subgroup_div24_le_point_or_hyp (M : Subgroup GL32) (h24 : Nat.card M ∣ 24) :
    (∃ v : Vec3, v ≠ 0 ∧ M ≤ pointStabGL32 v) ∨
    (∃ v : Vec3, v ≠ 0 ∧ M.map invTransp.toMonoidHom ≤ pointStabGL32 v) := by
  classical
  have hExOdd : ∃ v : NzVec3, Odd (Fintype.card (MulAction.orbit M v)) := by
    by_contra hAllEven; push Not at hAllEven
    let Q := MulAction.orbitRel.Quotient M NzVec3
    have hSum7 : ∑ q : Q, Fintype.card (MulAction.orbit M (Quotient.out q)) = 7 := by
      have hCardNz : Fintype.card NzVec3 = 7 := by
        rw [Fintype.card_of_subtype (Finset.univ.filter (fun v : Vec3 => v ≠ 0)) (by simp)]; decide
      rw [← hCardNz]
      let e : (Σ q : Q, MulAction.orbit M (Quotient.out q)) ≃ NzVec3 :=
        { toFun := fun ⟨_, y⟩ => y.1
          invFun := fun y => ⟨Quotient.mk (MulAction.orbitRel M NzVec3) y,
            ⟨y, (MulAction.orbitRel M NzVec3).symm (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel M NzVec3) y)))⟩⟩
          left_inv := fun ⟨q, ⟨y, hy⟩⟩ => by
            have hq : Quotient.mk (MulAction.orbitRel M NzVec3) y = q := (Quotient.sound hy).trans (Quotient.out_eq q)
            refine Sigma.ext hq ?_; subst hq; rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_congr e, Fintype.card_sigma]
    exact absurd (hSum7 ▸ Finset.dvd_sum fun q _ => even_iff_two_dvd.mp (hAllEven (Quotient.out q))) (by decide)
  rcases hExOdd with ⟨v₀, hOdd⟩
  have hOrbDvd24 : Fintype.card (MulAction.orbit M v₀) ∣ 24 :=
    dvd_trans ⟨Fintype.card (MulAction.stabilizer M v₀), (MulAction.card_orbit_mul_card_stabilizer_eq_card_group M v₀).symm⟩
      (by rwa [← Nat.card_eq_fintype_card])
  have hOrb13 : Fintype.card (MulAction.orbit M v₀) = 1 ∨ Fintype.card (MulAction.orbit M v₀) = 3 :=
    odd_dvd_24 _ hOrbDvd24 hOdd
  rcases hOrb13 with h1 | h3
  · left; refine ⟨v₀.1, v₀.2, fun m hm => ?_⟩
    have : Subsingleton (MulAction.orbit M v₀) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    exact congrArg (fun u => u.1.1) (Subsingleton.elim (⟨(⟨m, hm⟩ : M) • v₀, ⟨⟨m, hm⟩, rfl⟩⟩ : MulAction.orbit M v₀) ⟨v₀, MulAction.mem_orbit_self v₀⟩)
  · let O : Finset Vec3 := Finset.univ.filter (fun w : Vec3 => ∃ m ∈ M, m.1 *ᵥ v₀.1 = w)
    have hOcard : O.card = 3 := by
      rw [← h3]
      refine Finset.card_bij (fun w hw =>
          ⟨⟨w, by rcases (Finset.mem_filter.mp hw).2 with ⟨m, _, rfl⟩; exact gl32_mulVec_ne_zero m v₀.2⟩,
           by rcases (Finset.mem_filter.mp hw).2 with ⟨m, hm, rfl⟩; exact ⟨⟨m, hm⟩, rfl⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => congrArg (fun u : MulAction.orbit M v₀ => u.1.1) hEq)
        (fun ⟨y, ⟨m, hm⟩⟩ _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.1, m.2, congrArg Subtype.val hm⟩,
          Subtype.ext (Subtype.ext rfl)⟩)
    have hOinv : ∀ m ∈ M, O.image (fun x => m.1 *ᵥ x) = O := fun m hm => by
      ext y; simp only [O, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨m', hm', rfl⟩, rfl⟩
        exact ⟨m * m', M.mul_mem hm hm', by rw [Units.val_mul, ← Matrix.mulVec_mulVec]⟩
      · rintro ⟨m', hm', rfl⟩
        exact ⟨(m⁻¹ * m').1 *ᵥ v₀.1, ⟨m⁻¹ * m', M.mul_mem (M.inv_mem hm) hm', rfl⟩, by
          rw [Units.val_mul, ← Matrix.mulVec_mulVec, gl32_mulVec_inv]⟩
    let s : Vec3 := ∑ x ∈ O, x
    have hsFix : ∀ m ∈ M, m.1 *ᵥ s = s := fun m hm => by
      calc m.1 *ᵥ s = ∑ x ∈ O, m.1 *ᵥ x := by dsimp only [s]; rw [Matrix.mulVec_sum]
        _ = ∑ y ∈ O.image (fun x => m.1 *ᵥ x), y :=
          (Finset.sum_image (f := id) (g := fun x => m.1 *ᵥ x) (fun a _ b _ hab => by
            simpa [gl32_inv_mulVec] using congrArg (m⁻¹.1 *ᵥ ·) hab)).symm
        _ = s := by rw [hOinv m hm]
    by_cases hs0 : s ≠ 0
    · left; exact ⟨s, hs0, hsFix⟩
    · right; push Not at hs0
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
      obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₁, hOcard]; decide : 0 < (O.erase u₁).card)
      obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₂, Finset.card_erase_of_mem hu₁, hOcard]; decide : 0 < ((O.erase u₁).erase u₂).card)
      have hu₂O : u₂ ∈ O := (Finset.mem_erase.mp hu₂).2; have hne12 : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂).1
      have hu₃O : u₃ ∈ O := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).2
      have hne32 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃).1; have hne31 : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).1
      have hNotMem1 : u₁ ∉ ({u₂, u₃} : Finset Vec3) := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h1
        · exact hne12 h1.symm
        · exact hne31 (Finset.mem_singleton.mp h1).symm
      have hNotMem2 : u₂ ∉ ({u₃} : Finset Vec3) := fun h => hne32 (Finset.mem_singleton.mp h).symm
      have hCard3 : ({u₁, u₂, u₃} : Finset Vec3).card = 3 := by
        rw [Finset.card_insert_of_notMem hNotMem1, Finset.card_insert_of_notMem hNotMem2, Finset.card_singleton]
      have hOeq : O = {u₁, u₂, u₃} := (Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu₁
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hu₂O
            · rw [Finset.mem_singleton.mp hx]; exact hu₃O)
        (by rw [hOcard, hCard3])).symm
      have hu₃Eq : u₃ = u₁ + u₂ := by
        have hSum0 : ∑ x ∈ ({u₁, u₂, u₃} : Finset Vec3), x = 0 := hOeq ▸ hs0
        rw [Finset.sum_insert hNotMem1, Finset.sum_insert hNotMem2, Finset.sum_singleton] at hSum0
        have hZ2 : ∀ a b c : ZMod 2, a + (b + c) = 0 → c = a + b := by decide
        exact funext fun i => hZ2 (u₁ i) (u₂ i) (u₃ i) (congrFun hSum0 i)
      obtain ⟨α, hα, hα1, hα2⟩ := (show ∀ a b : Vec3, ∃ α : Vec3, α ≠ 0 ∧ dotProduct α a = 0 ∧ dotProduct α b = 0 by decide) u₁ u₂
      have hαO : ∀ x ∈ O, dotProduct α x = 0 := fun x hx => by
        rw [hOeq] at hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hα1
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hα2
          · rw [Finset.mem_singleton.mp hx, hu₃Eq, dotProduct_add, hα1, hα2, add_zero]
      refine ⟨α, hα, fun g hg => ?_⟩
      rcases Subgroup.mem_map.mp hg with ⟨m, hm, rfl⟩
      have hβO : ∀ x ∈ O, dotProduct ((invTransp m).1 *ᵥ α) x = 0 := fun x hx => by
        change dotProduct (m⁻¹.1ᵀ *ᵥ α) x = 0
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        exact hαO _ (by rw [← hOinv m⁻¹ (M.inv_mem hm)]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      have hu₁Nz : u₁ ≠ 0 := by rcases (Finset.mem_filter.mp hu₁).2 with ⟨m, _, rfl⟩; exact gl32_mulVec_ne_zero m v₀.2
      have hu₂Nz : u₂ ≠ 0 := by rcases (Finset.mem_filter.mp hu₂O).2 with ⟨m, _, rfl⟩; exact gl32_mulVec_ne_zero m v₀.2
      exact (show ∀ a b α β : Vec3, a ≠ 0 → b ≠ 0 → b ≠ a → α ≠ 0 → β ≠ 0 →
        dotProduct α a = 0 → dotProduct α b = 0 → dotProduct β a = 0 → dotProduct β b = 0 → β = α by decide)
        u₁ u₂ α _ hu₁Nz hu₂Nz hne12 hα (gl32_mulVec_ne_zero _ hα) (hαO u₁ hu₁) (hαO u₂ hu₂O) (hβO u₁ hu₁) (hβO u₂ hu₂O)

/-- `GL(3, ZMod 2) ≅ PSL(2, 7)` is a finite simple group of order `168`! -/
theorem gl32_isSimple : IsSimpleGroup GL32 := by
  classical
  have : Nontrivial GL32 := Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_GL32]; decide)
  refine ⟨fun N hN => ?_⟩
  by_cases hBot : N = ⊥
  · exact Or.inl hBot
  · right
    by_cases h7 : 7 ∣ Nat.card N
    · refine gl32_subgroup_of_7_and_n7_gt_one N h7 ?_
      have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
      obtain ⟨gN, hgN⟩ := exists_prime_orderOf_dvd_card 7 (by rwa [← Nat.card_eq_fintype_card] : 7 ∣ Fintype.card N)
      have hgOrd : orderOf gN.1 = 7 := (orderOf_injective N.subtype Subtype.coe_injective gN).trans hgN
      by_contra hLe1
      have hSub : Subsingleton (Sylow 7 N) := Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      obtain ⟨S⟩ := Sylow.nonempty (p := 7) (G := N)
      have hDvd168 : Nat.card N ∣ 168 := by rw [← card_GL32, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card N
      have hScard : Nat.card S = 7 := by
        rw [S.card_eq_multiplicity]
        have hGe : 1 ≤ (Nat.card N).factorization 7 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_seven Nat.card_pos.ne').mp h7
        have hLt : (Nat.card N).factorization 7 < 2 := by
          by_contra h2; push Not at h2
          exact absurd (dvd_trans ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_seven Nat.card_pos.ne').mpr h2) hDvd168) (by decide)
        rw [show (Nat.card N).factorization 7 = 1 by omega, pow_one]
      have h168 : 168 ≤ 49 := by
        rw [← card_GL32, ← Nat.card_eq_fintype_card]
        refine normal_unique_sylow7_card_le_49 N S hScard gN hgOrd hSub fun x₀ x hEq => ?_
        have hComm : (⟨x₀⁻¹ * x, false⟩ : PGL27) * ⟨gN.1, false⟩ = ⟨gN.1, false⟩ * ⟨x₀⁻¹ * x, false⟩ := by
          apply PGL27.ext
          · change (x₀⁻¹ * x) * gN.1 = gN.1 * (x₀⁻¹ * x)
            calc (x₀⁻¹ * x) * gN.1 = x₀⁻¹ * (x * gN.1 * x⁻¹) * x := by group
              _ = x₀⁻¹ * (x₀ * gN.1 * x₀⁻¹) * x := by rw [hEq]
              _ = gN.1 * (x₀⁻¹ * x) := by group
          · simp
        rcases Subgroup.mem_zpowers_iff.mp ((gl32_order7_cent_in_PGL27 gN.1 hgOrd).2 _ hComm) with ⟨k, hk⟩
        rw [pgl27_zpow_gl32] at hk
        have hkMat : gN.1 ^ k = x₀⁻¹ * x := congrArg PGL27.mat hk
        have hMod : gN.1 ^ k = gN.1 ^ (k % 7).toNat :=
          zpow_mod_orderOf (by decide : 0 < 7) (hgOrd ▸ pow_orderOf_eq_one gN.1) k
        refine ⟨⟨(k % 7).toNat, by omega⟩, ?_⟩
        dsimp only; rw [← hMod, hkMat]; group
      omega
    · have hDvd24 : Nat.card N ∣ 24 :=
        Nat.Coprime.dvd_of_dvd_mul_left (Nat.prime_seven.coprime_iff_not_dvd.mpr h7).symm
          (by rw [show (7 * 24 : ℕ) = 168 by rfl, ← card_GL32, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card N)
      exfalso; apply hBot
      rcases gl32_subgroup_div24_le_point_or_hyp N hDvd24 with ⟨v, hv, hLe⟩ | ⟨v, hv, hLe⟩
      · refine eq_bot_iff.mpr fun n hn => Subgroup.mem_bot.mpr <| Units.ext <| Matrix.ext_of_mulVec_single fun i => ?_
        obtain ⟨g₁, hg₁⟩ := gl32_transitive_nonzero v hv
        obtain ⟨g₂, hg₂⟩ := gl32_transitive_nonzero (Pi.single i 1) (fun h0 => by have := congrFun h0 i; simp at this)
        let g : GL32 := g₂ * g₁⁻¹
        have hgv : g.1 *ᵥ v = Pi.single i 1 := by
          change (g₂.1 * g₁⁻¹.1) *ᵥ v = _; rw [← Matrix.mulVec_mulVec, ← hg₁, gl32_inv_mulVec, hg₂]
        have hMem : g⁻¹ * n * g ∈ N := by simpa [inv_inv] using hN.conj_mem n hn g⁻¹
        have hFix : (g⁻¹ * n * g).1 *ᵥ v = v := hLe hMem
        rw [Units.val_mul, Units.val_mul] at hFix
        rw [← hgv, Units.val_one, Matrix.one_mulVec]
        calc n.1 *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ ((g⁻¹.1 * n.1 * g.1) *ᵥ v) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_mulVec_inv]
          _ = g.1 *ᵥ v := by rw [hFix]
      · refine eq_bot_iff.mpr fun n hn => Subgroup.mem_bot.mpr <| invTransp.injective <| by
          rw [map_one]; refine Units.ext <| Matrix.ext_of_mulVec_single fun i => ?_
          obtain ⟨g₁, hg₁⟩ := gl32_transitive_nonzero v hv
          obtain ⟨g₂, hg₂⟩ := gl32_transitive_nonzero (Pi.single i 1) (fun h0 => by have := congrFun h0 i; simp at this)
          let g : GL32 := g₂ * g₁⁻¹
          have hgv : g.1 *ᵥ v = Pi.single i 1 := by
            change (g₂.1 * g₁⁻¹.1) *ᵥ v = _; rw [← Matrix.mulVec_mulVec, ← hg₁, gl32_inv_mulVec, hg₂]
          have hMap : g⁻¹ * invTransp n * g ∈ N.map invTransp.toMonoidHom :=
            Subgroup.mem_map.mpr ⟨invTransp g⁻¹ * n * invTransp g, by simpa [inv_inv] using hN.conj_mem n hn (invTransp g⁻¹),
              by simp [map_mul, invTransp_invol]⟩
          have hFix : (g⁻¹ * invTransp n * g).1 *ᵥ v = v := hLe hMap
          rw [Units.val_mul, Units.val_mul] at hFix
          rw [← hgv, Units.val_one, Matrix.one_mulVec]
          calc (invTransp n).1 *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ ((g⁻¹.1 * (invTransp n).1 * g.1) *ᵥ v) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_mulVec_inv]
            _ = g.1 *ᵥ v := by rw [hFix]

/-- Any automorphism `φ : MulAut GL32` mapping every point stabilizer to a point stabilizer is INNER. -/
lemma gl32_aut_inner_of_pointStab_map (φ : MulAut GL32)
    (hPointMap : ∀ u : Vec3, u ≠ 0 → ∃ w : Vec3, w ≠ 0 ∧ (pointStabGL32 u).map φ.toMonoidHom = pointStabGL32 w) :
    ∃ f : GL32, ∀ h : GL32, φ h = f * h * f⁻¹ := by
  classical
  let fFun : Vec3 → Vec3 := fun u => if hu : u = 0 then 0 else (hPointMap u hu).choose
  have hfNz : ∀ u : Vec3, u ≠ 0 → fFun u ≠ 0 := fun u hu => by simp only [fFun, hu, ↓reduceDIte]; exact (hPointMap u hu).choose_spec.1
  have hfStab : ∀ u : Vec3, u ≠ 0 → (pointStabGL32 u).map φ.toMonoidHom = pointStabGL32 (fFun u) := fun u hu => by
    simp only [fFun, hu, ↓reduceDIte]; exact (hPointMap u hu).choose_spec.2
  have hStabInj : ∀ u v : Vec3, u ≠ 0 → v ≠ 0 → pointStabGL32 u = pointStabGL32 v → u = v := fun u v hu hv hEq => by
    obtain ⟨a, ha⟩ := gl32_transitive_nonzero u hu
    have hFix : ∀ g ∈ V4_e0, g.1 *ᵥ (a⁻¹.1 *ᵥ v) = a⁻¹.1 *ᵥ v := fun g hg => by
      have hM : a * g * a⁻¹ ∈ pointStabGL32 v := hEq ▸ (by
        change (a.1 * g.1 * a⁻¹.1) *ᵥ u = u
        rw [← ha, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_inv_mulVec, V4_e0_le_pointStab hg])
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, gl32_inv_mulVec] using congrArg (a⁻¹.1 *ᵥ ·) hM
    have hEqE0 := ((fixSpace_V4_e0_iff _).mp hFix).resolve_left (gl32_mulVec_ne_zero a⁻¹ hv)
    simpa [ha, gl32_mulVec_inv] using (congrArg (a.1 *ᵥ ·) hEqE0).symm
  have hfInj : Function.Injective fFun := fun u v huv => by
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · exact hu.trans hv.symm
    · exact absurd (huv.symm.trans (by simp [fFun, hu])) (hfNz v hv)
    · exact absurd (huv.trans (by simp [fFun, hv])) (hfNz u hu)
    · refine hStabInj u v hu hv (SetLike.ext fun g => ?_)
      have h1 := SetLike.ext_iff.mp ((hfStab u hu).trans (huv ▸ (hfStab v hv).symm)) (φ g)
      simpa [Subgroup.mem_map, φ.injective.eq_iff] using h1
  have hInterFix : ∀ u v w : Vec3, u ≠ 0 → v ≠ 0 → u ≠ v →
      pointStabGL32 u ⊓ pointStabGL32 v ≤ pointStabGL32 w → w = 0 ∨ w = u ∨ w = v ∨ w = u + v := by
    intro u v w hu hv huv hLe
    obtain ⟨c, hMdet⟩ := (show ∀ a b : Vec3, a ≠ 0 → b ≠ 0 → a ≠ b →
      ∃ c : Vec3, (Matrix.of ![a, b, c])ᵀ.det = 1 by decide) u v hu hv huv
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := (Matrix.of ![u, v, c])ᵀ
    let e1 : Vec3 := ![0, 1, 0]
    let gM : GL32 := gl32Mk M hMdet
    have hMu : gM.1 *ᵥ vecE0 = u := funext fun i => by
      fin_cases i <;> simp [gM, gl32Mk, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vecE0]
    have hMv : gM.1 *ᵥ e1 = v := funext fun i => by
      fin_cases i <;> simp [gM, gl32Mk, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1]
    let m1 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
    have ht1 : gM * gl32Mk m1 (by decide) * gM⁻¹ ∈ pointStabGL32 u ⊓ pointStabGL32 v :=
      ⟨by change (gM.1 * m1 * gM⁻¹.1) *ᵥ u = u
          rw [← hMu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_inv_mulVec, show m1 *ᵥ vecE0 = vecE0 by decide],
       by change (gM.1 * m1 * gM⁻¹.1) *ᵥ v = v
          rw [← hMv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_inv_mulVec, show m1 *ᵥ e1 = e1 by decide]⟩
    let w' : Vec3 := gM⁻¹.1 *ᵥ w
    have hw'1 : m1 *ᵥ w' = w' := by
      simpa [w', gl32Mk, Matrix.mulVec_mulVec, Matrix.mul_assoc, gl32_inv_mulVec] using congrArg (gM⁻¹.1 *ᵥ ·) (hLe ht1)
    have hw'2z : w' 2 = 0 := by
      have h0 := congrFun hw'1 0
      simp only [m1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        one_mul, zero_mul, add_zero] at h0
      exact add_left_cancel (by simpa using h0 : w' 0 + w' 2 = w' 0 + 0)
    have hwEq : w = gM.1 *ᵥ w' := (gl32_mulVec_inv gM w).symm
    rcases zmod2_cases (w' 0) with h0 | h0 <;> rcases zmod2_cases (w' 1) with h1 | h1
    · left; rw [hwEq, show w' = 0 from funext fun i => by fin_cases i <;> simp [h0, h1, hw'2z], Matrix.mulVec_zero]
    · right; right; left; rw [hwEq, show w' = e1 from funext fun i => by fin_cases i <;> simp [e1, h0, h1, hw'2z], hMv]
    · right; left; rw [hwEq, show w' = vecE0 from funext fun i => by fin_cases i <;> simp [vecE0, h0, h1, hw'2z], hMu]
    · right; right; right
      rw [hwEq, show w' = vecE0 + e1 from funext fun i => by fin_cases i <;> simp [vecE0, e1, h0, h1, hw'2z],
        Matrix.mulVec_add, hMu, hMv]
  have hfAdd : ∀ u v : Vec3, fFun (u + v) = fFun u + fFun v := fun u v => by
    by_cases hu : u = 0; · subst hu; simp [fFun]
    by_cases hv : v = 0; · subst hv; simp [fFun]
    by_cases huv : u = v
    · subst huv
      rw [show u + u = 0 from funext fun i => CharTwo.add_self_eq_zero _,
        show fFun u + fFun u = 0 from funext fun i => CharTwo.add_self_eq_zero _]; simp [fFun]
    have huvNz : u + v ≠ 0 := fun h0 => huv <| funext fun i => by
      calc u i = u i + v i + v i := by simp [add_assoc, CharTwo.add_self_eq_zero]
        _ = v i := by rw [show u i + v i = (u + v) i from rfl, h0]; simp
    have hLe : pointStabGL32 (fFun u) ⊓ pointStabGL32 (fFun v) ≤ pointStabGL32 (fFun (u + v)) := fun y ⟨hyu, hyv⟩ => by
      rw [← hfStab u hu] at hyu; rw [← hfStab v hv] at hyv; rw [← hfStab (u + v) huvNz]
      rcases Subgroup.mem_map.mp hyu with ⟨g, hgu, rfl⟩; rcases Subgroup.mem_map.mp hyv with ⟨g', hgv, hgEq⟩
      have hgg : g' = g := φ.injective hgEq; rw [hgg] at hgv
      exact Subgroup.mem_map.mpr ⟨g, by change g.1 *ᵥ (u + v) = u + v; rw [Matrix.mulVec_add, hgu, hgv], rfl⟩
    rcases hInterFix _ _ _ (hfNz u hu) (hfNz v hv) (fun h => huv (hfInj h)) hLe with h | h | h | h
    · exact absurd h (hfNz _ huvNz)
    · exact absurd (add_left_cancel (by simpa using hfInj h : u + v = u + 0)) hv
    · exact absurd (add_right_cancel (by simpa using hfInj h : u + v = 0 + v)) hu
    · exact h
  let fLin : Vec3 →ₗ[ZMod 2] Vec3 := ⟨⟨fFun, hfAdd⟩, fun c v => by rcases zmod2_cases c with rfl | rfl <;> simp [fFun]⟩
  let fMat : Matrix (Fin 3) (Fin 3) (ZMod 2) := LinearMap.toMatrix' fLin
  have hfMulVec : ∀ v : Vec3, fMat *ᵥ v = fFun v := fun v => by
    change Matrix.toLin' (LinearMap.toMatrix' fLin) v = fFun v; rw [Matrix.toLin'_toMatrix']; rfl
  let fEquiv : Vec3 ≃ₗ[ZMod 2] Vec3 := LinearEquiv.ofBijective fLin (Finite.injective_iff_bijective.mp hfInj)
  have hfDet : fMat.det = 1 := by
    have hInv : LinearMap.toMatrix' fEquiv.symm.toLinearMap * fMat = 1 := by
      have hEq : fEquiv.toLinearMap = fLin := rfl
      dsimp only [fMat]; rw [← hEq, ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    have hDetMul : (LinearMap.toMatrix' fEquiv.symm.toLinearMap).det * fMat.det = 1 := by
      rw [← Matrix.det_mul, hInv, Matrix.det_one]
    rcases zmod2_cases fMat.det with h0 | h1
    · rw [h0, mul_zero] at hDetMul; exact absurd hDetMul zero_ne_one
    · exact h1
  let f : GL32 := gl32Mk fMat hfDet
  refine ⟨f, fun h => Units.ext <| Matrix.ext_of_mulVec_single fun i => ?_⟩
  have hActEq : ∀ u : Vec3, u ≠ 0 → (φ h).1 *ᵥ fFun u = fFun (h.1 *ᵥ u) := fun u hu => by
    have hhu := gl32_mulVec_ne_zero h hu
    refine hStabInj _ _ (gl32_mulVec_ne_zero (φ h) (hfNz u hu)) (hfNz _ hhu) (SetLike.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · rw [← hfStab _ hhu]
      have hInU : (φ h)⁻¹ * x * φ h ∈ (pointStabGL32 u).map φ.toMonoidHom := by
        rw [hfStab u hu]; change ((φ h)⁻¹.1 * x.1 * (φ h).1) *ᵥ fFun u = fFun u
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, gl32_inv_mulVec]
      rcases Subgroup.mem_map.mp hInU with ⟨s, hs, hsEq⟩
      refine Subgroup.mem_map.mpr ⟨h * s * h⁻¹, by
        change (h.1 * s.1 * h⁻¹.1) *ᵥ (h.1 *ᵥ u) = _; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_inv_mulVec, hs],
        by simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, hsEq]; group⟩
    · rw [← hfStab _ hhu] at hx; rcases Subgroup.mem_map.mp hx with ⟨s, hs, rfl⟩
      have hφFix : φ (h⁻¹ * s * h) ∈ pointStabGL32 (fFun u) := by
        rw [← hfStab u hu]
        exact Subgroup.mem_map.mpr ⟨_, by
          change (h⁻¹.1 * s.1 * h.1) *ᵥ u = _; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hs, gl32_inv_mulVec], rfl⟩
      rw [map_mul, map_mul, map_inv] at hφFix
      change ((φ h)⁻¹.1 * (φ s).1 * (φ h).1) *ᵥ fFun u = fFun u at hφFix
      change (φ s).1 *ᵥ ((φ h).1 *ᵥ fFun u) = (φ h).1 *ᵥ fFun u
      calc (φ s).1 *ᵥ ((φ h).1 *ᵥ fFun u) = (φ h).1 *ᵥ (((φ h)⁻¹.1 * (φ s).1 * (φ h).1) *ᵥ fFun u) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_mulVec_inv]
        _ = (φ h).1 *ᵥ fFun u := by rw [hφFix]
  let e_i : Vec3 := Pi.single i (1 : ZMod 2)
  have heiNz : e_i ≠ 0 := fun h0 => by have := congrFun h0 i; simp [e_i] at this
  have hfu : fFun (f⁻¹.1 *ᵥ e_i) = e_i := by rw [← hfMulVec]; exact gl32_mulVec_inv f e_i
  calc (φ h).1 *ᵥ e_i = (φ h).1 *ᵥ fFun (f⁻¹.1 *ᵥ e_i) := by rw [hfu]
    _ = fFun (h.1 *ᵥ (f⁻¹.1 *ᵥ e_i)) := hActEq _ (gl32_mulVec_ne_zero f⁻¹ heiNz)
    _ = (f * h * f⁻¹).1 *ᵥ e_i := by rw [← hfMulVec]; simp [f, gl32Mk, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **`Aut(GL(3, ZMod 2)) ≅ PGL(2, 7)`:** Every automorphism of `GL(3, ZMod 2)` is conjugation
by a unique element of `PGL(2, 7)`. -/
theorem gl32_aut_eq_pgl27 (φ : MulAut GL32) :
    ∃ y : PGL27, ∀ g : GL32, (⟨φ g, false⟩ : PGL27) = y * ⟨g, false⟩ * y⁻¹ := by
  have hCard24 : Nat.card ((pointStabGL32 vecE0).map φ.toMonoidHom) = 24 := by
    rw [Subgroup.card_map_of_injective φ.injective, card_pointStabGL32 vecE0 vecE0_ne_zero]
  have hPropagate : ∀ (ψ : MulAut GL32) (w₀ : Vec3), w₀ ≠ 0 →
      (pointStabGL32 vecE0).map ψ.toMonoidHom ≤ pointStabGL32 w₀ →
      ∃ f : GL32, ∀ h : GL32, ψ h = f * h * f⁻¹ := fun ψ w₀ hw₀ hLe => by
    have hEq0 : (pointStabGL32 vecE0).map ψ.toMonoidHom = pointStabGL32 w₀ :=
      Subgroup.eq_of_le_of_card_ge hLe (by
        rw [Subgroup.card_map_of_injective ψ.injective, card_pointStabGL32 vecE0 vecE0_ne_zero, card_pointStabGL32 w₀ hw₀])
    refine gl32_aut_inner_of_pointStab_map ψ fun u hu => ?_
    obtain ⟨a, ha⟩ := gl32_transitive_nonzero u hu
    refine ⟨(ψ a).1 *ᵥ w₀, gl32_mulVec_ne_zero _ hw₀, SetLike.ext fun x => ?_⟩
    have hConjStab : ∀ g : GL32, g ∈ pointStabGL32 u ↔ a⁻¹ * g * a ∈ pointStabGL32 vecE0 := fun g =>
      ⟨fun hg => by change (a⁻¹.1 * g.1 * a.1) *ᵥ vecE0 = _; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, hg, ← ha, gl32_inv_mulVec],
       fun hg => by change g.1 *ᵥ u = _; rw [← ha]; simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, gl32_mulVec_inv] using congrArg (a.1 *ᵥ ·) hg⟩
    constructor
    · intro hx; rcases Subgroup.mem_map.mp hx with ⟨g, hg, rfl⟩
      have hInW0 : ψ (a⁻¹ * g * a) ∈ pointStabGL32 w₀ := hEq0 ▸ Subgroup.mem_map.mpr ⟨_, (hConjStab g).mp hg, rfl⟩
      rw [map_mul, map_mul, map_inv] at hInW0
      change ((ψ a)⁻¹.1 * (ψ g).1 * (ψ a).1) *ᵥ w₀ = w₀ at hInW0
      change (ψ g).1 *ᵥ ((ψ a).1 *ᵥ w₀) = (ψ a).1 *ᵥ w₀
      calc (ψ g).1 *ᵥ ((ψ a).1 *ᵥ w₀) = (ψ a).1 *ᵥ (((ψ a)⁻¹.1 * (ψ g).1 * (ψ a).1) *ᵥ w₀) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_mulVec_inv]
        _ = (ψ a).1 *ᵥ w₀ := by rw [hInW0]
    · intro hx
      have hInW0 : (ψ a)⁻¹ * x * ψ a ∈ (pointStabGL32 vecE0).map ψ.toMonoidHom := by
        rw [hEq0]; change ((ψ a)⁻¹.1 * x.1 * (ψ a).1) *ᵥ w₀ = _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, gl32_inv_mulVec]
      rcases Subgroup.mem_map.mp hInW0 with ⟨s, hs, hsEq⟩
      refine Subgroup.mem_map.mpr ⟨a * s * a⁻¹, (hConjStab _).mpr (by simpa [mul_assoc] using hs),
        by simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, hsEq]; group⟩
  rcases gl32_subgroup_div24_le_point_or_hyp _ (by rw [hCard24]) with ⟨w₀, hw₀, hLe⟩ | ⟨w₀, hw₀, hLe⟩
  · obtain ⟨f, hf⟩ := hPropagate φ w₀ hw₀ hLe
    exact ⟨⟨f, false⟩, fun g => by apply PGL27.ext <;> simp [hf]⟩
  · have hLe' : (pointStabGL32 vecE0).map (φ.trans invTransp).toMonoidHom ≤ pointStabGL32 w₀ := by
      have hMapEq : (pointStabGL32 vecE0).map (φ.trans invTransp).toMonoidHom =
          ((pointStabGL32 vecE0).map φ.toMonoidHom).map invTransp.toMonoidHom := by
        ext x; simp [Subgroup.mem_map]
      rw [hMapEq]; exact hLe
    obtain ⟨f, hf⟩ := hPropagate (φ.trans invTransp) w₀ hw₀ hLe'
    refine ⟨⟨invTransp f, true⟩, fun g => ?_⟩
    have hfg : φ g = invTransp f * invTransp g * (invTransp f)⁻¹ := by
      have h1 := congrArg invTransp (hf g)
      simpa [invTransp_invol, map_mul, map_inv] using h1
    apply PGL27.ext
    · simp [map_inv, invTransp_invol, hfg, mul_assoc]
    · simp

/-- Centralizer of `gl32Sub` in `PGL(2, 7)` is trivial. -/
lemma pgl27_cent_gl32Sub_eq_one (c : PGL27)
    (hCent : ∀ g : GL32, c * ⟨g, false⟩ = ⟨g, false⟩ * c) : c = 1 := by
  have hcOut : c.out = false := by
    by_contra hOut; have hTrue : c.out = true := by cases h : c.out <;> simp_all
    have hEqV4 : (V4_e0.map invTransp.toMonoidHom).map (MulAut.conj c.mat).toMonoidHom = V4_e0 := by
      ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        have h1 : c.mat * invTransp q = q * c.mat := by simpa [hTrue] using congrArg PGL27.mat (hCent q)
        rwa [show c.mat * invTransp q * c.mat⁻¹ = q by rw [h1]; group]
      · intro hg; refine ⟨invTransp g, ⟨g, hg, rfl⟩, ?_⟩
        have h1 : c.mat * invTransp g = g * c.mat := by simpa [hTrue] using congrArg PGL27.mat (hCent g)
        rw [h1]; group
    have : (4 : ℕ) = 2 := by rw [← fixSpaceCard_invTransp_V4_e0, ← fixSpaceCard_conj c.mat, hEqV4, fixSpaceCard_V4_e0]
    omega
  have hComm : ∀ g : GL32, c.mat * g = g * c.mat := fun g => by
    simpa [hcOut] using congrArg PGL27.mat (hCent g)
  let m1 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
  let m3 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 1, 1, 0; 0, 0, 1]
  let m4 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 1, 0; 1, 0, 1]
  have h1 : c.mat.1 * m1 = m1 * c.mat.1 := congrArg Units.val (hComm (gl32Mk m1 (by decide)))
  have h3 : c.mat.1 * m3 = m3 * c.mat.1 := congrArg Units.val (hComm (gl32Mk m3 (by decide)))
  have h4 : c.mat.1 * m4 = m4 * c.mat.1 := congrArg Units.val (hComm (gl32Mk m4 (by decide)))
  have hcMat1 : c.mat = 1 := Units.ext <| by
    have e10 : c.mat.1 1 0 = 0 := by
      have hE := congrFun (congrFun h1 1) 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hE
      have hE' : c.mat.1 1 0 + c.mat.1 1 1 = 0 + c.mat.1 1 1 := by
        simpa [m1] using hE
      exact add_right_cancel hE'
    have e20 : c.mat.1 2 0 = 0 := by
      have hE := congrFun (congrFun h1 2) 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hE
      have hE' : c.mat.1 2 0 + c.mat.1 2 1 = 0 + c.mat.1 2 1 := by
        simpa [m1] using hE
      exact add_right_cancel hE'
    have e01 : c.mat.1 0 1 = 0 := by
      have hE := congrFun (congrFun h3 0) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hE
      have hE' : c.mat.1 0 0 + c.mat.1 0 1 = c.mat.1 0 0 + 0 := by
        simpa [m3] using hE
      exact add_left_cancel hE'
    have e02 : c.mat.1 0 2 = 0 := by
      have hE := congrFun (congrFun h4 0) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hE
      have hE' : c.mat.1 0 0 + c.mat.1 0 2 = c.mat.1 0 0 + 0 := by
        simpa [m4] using hE
      exact add_left_cancel hE'
    have e12 : c.mat.1 1 2 = 0 := by
      have hE := congrFun (congrFun h4 1) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hE
      simpa [m4, e10] using hE
    have e21 : c.mat.1 2 1 = 0 := by
      have hE := congrFun (congrFun h3 2) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hE
      simpa [m3, e20] using hE
    have hDet := gl32_det_eq_one c.mat; rw [Matrix.det_fin_three] at hDet
    simp only [e01, e02, e10, e12, e20, e21, zero_mul, mul_zero, sub_zero, add_zero] at hDet
    obtain ⟨e00, e11, e22⟩ := (show ∀ x y z : ZMod 2, x * y * z = 1 → x = 1 ∧ y = 1 ∧ z = 1 by decide) _ _ _ hDet
    ext r s; fin_cases r <;> fin_cases s <;> simp [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  exact PGL27.ext hcMat1 hcOut

private lemma V4_e0_characteristic_in_order12_or_24
    (M : Subgroup GL32) (hLe : M ≤ pointStabGL32 vecE0) (hCard : Nat.card M = 12 ∨ Nat.card M = 24) :
    V4_e0 ≤ M ∧ (∀ g ∈ M, g ∈ V4_e0 ↔ g * g = 1 ∧ ∀ h ∈ M, (h * g * h⁻¹) * g = g * (h * g * h⁻¹)) := by
  classical
  let e := pointStabGL32_e0_iso_S4
  let M₀ : Subgroup (pointStabGL32 vecE0) := M.comap (pointStabGL32 vecE0).subtype
  have hM₀Card : Nat.card M₀ = Nat.card M :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hLe y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  let MS : Subgroup S4 := M₀.map e.toMonoidHom
  have hMSCard : Nat.card MS = Nat.card M := by rw [Subgroup.card_map_of_injective e.injective, hM₀Card]
  have hMS_cases : MS = A4 ∨ MS = ⊤ := by
    rcases hCard with h12 | h24
    · exact Or.inl (s4_subgroup_card12_eq_A4 (hMSCard.trans h12))
    · exact Or.inr (Subgroup.eq_top_of_card_eq MS (by rw [hMSCard, h24, Nat.card_eq_fintype_card, card_S4]))
  let V4S : Subgroup S4 :=
    { carrier := { x | Equiv.Perm.sign x = 1 ∧ x * x = 1 }
      one_mem' := ⟨map_one _, mul_one 1⟩
      mul_mem' := fun {a b} ha hb => (show ∀ x y : S4, Equiv.Perm.sign x = 1 → x * x = 1 →
        Equiv.Perm.sign y = 1 → y * y = 1 → Equiv.Perm.sign (x * y) = 1 ∧ (x * y) * (x * y) = 1 by decide) a b ha.1 ha.2 hb.1 hb.2
      inv_mem' := fun {a} ha => by rwa [inv_eq_of_mul_eq_one_right ha.2] }
  have hV4_maps : ∀ g : pointStabGL32 vecE0, g.1 ∈ V4_e0 → e g ∈ V4S := fun g hg => by
    have hSq : g * g = 1 := Subtype.ext <| Units.ext <| Matrix.ext fun r s => by
      rcases hg with ⟨a00, a10, a20, a11, a12, a21, a22⟩
      fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, a00, a10, a20, a11, a12, a21, a22, CharTwo.add_self_eq_zero]
    have hPermSq : e g * e g = 1 := by rw [← map_mul, hSq, map_one]
    refine ⟨?_, hPermSq⟩
    by_cases h1 : g = 1; · rw [h1, map_one, map_one]
    refine (show ∀ p : S4, p * p = 1 → (∀ i : Fin 4, p i ≠ i) → Equiv.Perm.sign p = 1 by decide) (e g) hPermSq fun i hFix => ?_
    have hInv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hSq
    have hAct : fin4OfPair ((rowOfFin4 i ᵥ* g⁻¹.1.1) 1) ((rowOfFin4 i ᵥ* g⁻¹.1.1) 2) = i := hFix
    have hR := congrArg rowOfFin4 hAct; rw [rowOfFin4_fin4OfPair, hInv] at hR
    rcases hg with ⟨g00, g10, g20, g11, g12, g21, g22⟩
    have hr1 := (congrFun hR 1).symm; have hr2 := (congrFun hR 2).symm
    have hi0 : rowOfFin4 i 0 = 1 := by fin_cases i <;> rfl
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hi0, g11, g12, g21, g22,
      one_mul, mul_one, mul_zero, add_zero] at hr1 hr2
    have hu0 : g.1.1 0 1 = 0 := add_right_cancel (by simpa using hr1 : g.1.1 0 1 + rowOfFin4 i 1 = 0 + rowOfFin4 i 1)
    have hu1 : g.1.1 0 2 = 0 := add_right_cancel (by simpa using hr2 : g.1.1 0 2 + rowOfFin4 i 2 = 0 + rowOfFin4 i 2)
    exact h1 (Subtype.ext <| Units.ext <| Matrix.ext fun r s => by
      fin_cases r <;> fin_cases s <;> simp [g00, g10, g20, g11, g12, g21, g22, hu0, hu1])
  have hV4_eq : (V4_e0.comap (pointStabGL32 vecE0).subtype).map e.toMonoidHom = V4S :=
    Subgroup.eq_of_le_of_card_ge (fun x hx => by rcases Subgroup.mem_map.mp hx with ⟨g, hg, rfl⟩; exact hV4_maps g hg) (by
      rw [Subgroup.card_map_of_injective e.injective,
        Nat.card_congr (⟨fun x : V4_e0.comap (pointStabGL32 vecE0).subtype => (⟨x.1.1, x.2⟩ : V4_e0),
          fun y => ⟨⟨y.1, V4_e0_le_pointStab y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩), card_V4_e0,
        Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (Finset.univ.filter (fun x : S4 => Equiv.Perm.sign x = 1 ∧ x * x = 1)) (by simp [V4S])]
      decide)
  have hV4LeM : V4_e0 ≤ M := fun g hg => by
    have hgP := V4_e0_le_pointStab hg
    have heMem : e ⟨g, hgP⟩ ∈ MS := by
      rcases hMS_cases with hA | hT
      · rw [hA]; exact Equiv.Perm.mem_alternatingGroup.mpr (hV4_maps ⟨g, hgP⟩ hg).1
      · rw [hT]; trivial
    rcases Subgroup.mem_map.mp heMem with ⟨x, hx, hxEq⟩
    have hVal : x.1 = g := congrArg Subtype.val (e.injective hxEq)
    exact hVal ▸ hx
  refine ⟨hV4LeM, fun g hg => ?_⟩
  have hgP := hLe hg
  have hMemIff : g ∈ V4_e0 ↔ e ⟨g, hgP⟩ ∈ V4S := by
    rw [← hV4_eq, Subgroup.mem_map]
    exact ⟨fun h => ⟨⟨g, hgP⟩, h, rfl⟩, fun ⟨x, hx, hxEq⟩ => by
      have hVal : x.1 = g := congrArg Subtype.val (e.injective hxEq)
      exact hVal ▸ hx⟩
  rw [hMemIff]
  have hSqIff : e ⟨g, hgP⟩ * e ⟨g, hgP⟩ = 1 ↔ g * g = 1 :=
    ⟨fun h => congrArg Subtype.val (e.injective (show e (⟨g, hgP⟩ * ⟨g, hgP⟩) = e 1 by rw [map_mul, h, map_one])),
     fun h => by rw [← map_mul, show (⟨g, hgP⟩ : pointStabGL32 vecE0) * ⟨g, hgP⟩ = 1 from Subtype.ext h, map_one]⟩
  have hConjIff : (∀ h ∈ MS, (h * e ⟨g, hgP⟩ * h⁻¹) * e ⟨g, hgP⟩ = e ⟨g, hgP⟩ * (h * e ⟨g, hgP⟩ * h⁻¹)) ↔
      (∀ h ∈ M, (h * g * h⁻¹) * g = g * (h * g * h⁻¹)) :=
    ⟨fun hAll h hh => by
        have hE : e ((⟨h, hLe hh⟩ * ⟨g, hgP⟩ * ⟨h, hLe hh⟩⁻¹) * ⟨g, hgP⟩) =
            e (⟨g, hgP⟩ * (⟨h, hLe hh⟩ * ⟨g, hgP⟩ * ⟨h, hLe hh⟩⁻¹)) := by
          rw [map_mul, map_mul, map_mul, map_inv, map_mul, map_mul, map_mul, map_inv]
          exact hAll (e ⟨h, hLe hh⟩) (Subgroup.mem_map.mpr ⟨⟨h, hLe hh⟩, hh, rfl⟩)
        exact congrArg Subtype.val (e.injective hE),
     fun hAll y hy => by
        rcases Subgroup.mem_map.mp hy with ⟨h, hh, rfl⟩
        have hE := congrArg e (Subtype.ext (hAll h.1 hh) :
          (h * ⟨g, hgP⟩ * h⁻¹) * ⟨g, hgP⟩ = ⟨g, hgP⟩ * (h * ⟨g, hgP⟩ * h⁻¹))
        rw [map_mul, map_mul, map_mul, map_inv, map_mul, map_mul, map_mul, map_inv] at hE
        exact hE⟩
  rcases hMS_cases with hA | hT
  · have hMemA : e ⟨g, hgP⟩ ∈ A4 := hA ▸ Subgroup.mem_map.mpr ⟨⟨g, hgP⟩, hg, rfl⟩
    have hgA : Equiv.Perm.sign (e ⟨g, hgP⟩) = 1 := Equiv.Perm.mem_alternatingGroup.mp hMemA
    rw [← hSqIff, ← hConjIff, hA]
    change (Equiv.Perm.sign (e ⟨g, hgP⟩) = 1 ∧ e ⟨g, hgP⟩ * e ⟨g, hgP⟩ = 1) ↔ _
    simpa [Equiv.Perm.mem_alternatingGroup] using (show ∀ x : S4, Equiv.Perm.sign x = 1 →
      ((Equiv.Perm.sign x = 1 ∧ x * x = 1) ↔
        x * x = 1 ∧ ∀ h : S4, Equiv.Perm.sign h = 1 → (h * x * h⁻¹) * x = x * (h * x * h⁻¹)) by decide) _ hgA
  · rw [← hSqIff, ← hConjIff, hT]
    change (Equiv.Perm.sign (e ⟨g, hgP⟩) = 1 ∧ e ⟨g, hgP⟩ * e ⟨g, hgP⟩ = 1) ↔ _
    simpa using (show ∀ x : S4, ((Equiv.Perm.sign x = 1 ∧ x * x = 1) ↔
      x * x = 1 ∧ ∀ h : S4, (h * x * h⁻¹) * x = x * (h * x * h⁻¹)) by decide) (e ⟨g, hgP⟩)

private lemma mulAut_conj_comm {G : Type*} [Group G] (φ : MulAut G) (u q : G)
    (hC : u * q * u⁻¹ * q = q * (u * q * u⁻¹)) :
    φ u * φ q * (φ u)⁻¹ * φ q = φ q * (φ u * φ q * (φ u)⁻¹) := by
  have h1 := congrArg φ hC
  simpa only [map_mul, map_inv] using h1

/-- Helper for `psl27_pointStab_case`: when `V4v ≤ MG = H' ∩ GL(3,2)` is characteristic in `MG`,
`H'` cannot contain any outer element of `PGL(2,7)` (else `invTransp` conjugates `V₄(v)` to `V₄(v)`,
contradicting `fixSpaceCard = 4 ≠ 2`). -/
private lemma psl27_pointStab_out_false (H' : Subgroup PGL27) (g0 : GL32)
    (hV4vLeMG : V4_e0.map (MulAut.conj g0).toMonoidHom ≤ (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom)
    (hV4vChar : ∀ g ∈ (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom,
      g ∈ V4_e0.map (MulAut.conj g0).toMonoidHom ↔
        g * g = 1 ∧ ∀ h ∈ (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom,
          (h * g * h⁻¹) * g = g * (h * g * h⁻¹)) :
    ∀ a : H', a.1.out = false := by
  let MG : Subgroup GL32 := (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom
  let V4v : Subgroup GL32 := V4_e0.map (MulAut.conj g0).toMonoidHom
  have hOuterConjV4 : ∀ (b : H'), b.1.out = true → ∀ q ∈ V4v, b.1.mat * invTransp q * b.1.mat⁻¹ ∈ V4v := by
    intro b hTrue q hq
    have hConjMG : ∀ m ∈ MG, b.1.mat * invTransp m * b.1.mat⁻¹ ∈ MG := fun m hm => by
      rcases Subgroup.mem_map.mp hm with ⟨⟨x, hx⟩, hxH, rfl⟩
      have hM : (b.1 * x * b.1⁻¹).mat = b.1.mat * invTransp x.mat * b.1.mat⁻¹ := by
        have hx0 : x.out = false := hx
        simp [hTrue, hx0, mul_assoc, map_inv, invTransp_invol]
      exact hM ▸ Subgroup.mem_map.mpr ⟨⟨b.1 * x * b.1⁻¹, instNormalGL32Sub.conj_mem x hx b.1⟩,
        H'.mul_mem (H'.mul_mem b.2 hxH) (H'.inv_mem b.2), rfl⟩
    have hInMG := hConjMG q (hV4vLeMG hq)
    rw [hV4vChar _ hInMG]; obtain ⟨hqSq, hqComm⟩ := (hV4vChar q (hV4vLeMG hq)).mp hq
    refine ⟨by rw [show (b.1.mat * invTransp q * b.1.mat⁻¹) * (b.1.mat * invTransp q * b.1.mat⁻¹) =
        b.1.mat * invTransp (q * q) * b.1.mat⁻¹ by rw [map_mul]; group, hqSq, map_one]; group,
      fun h hh => ?_⟩
    have hInvB : b⁻¹.1.mat * invTransp h * b⁻¹.1.mat⁻¹ ∈ MG := by
      rcases Subgroup.mem_map.mp hh with ⟨⟨x, hx⟩, hxH, rfl⟩
      have hM : (b.1⁻¹ * x * b.1).mat = b⁻¹.1.mat * invTransp x.mat * b⁻¹.1.mat⁻¹ := by
        have hx0 : x.out = false := hx
        simp [hTrue, hx0, mul_assoc, map_inv]
      exact hM ▸ Subgroup.mem_map.mpr ⟨⟨b.1⁻¹ * x * b.1, by simpa using instNormalGL32Sub.conj_mem x hx b.1⁻¹⟩,
        H'.mul_mem (H'.mul_mem (H'.inv_mem b.2) hxH) b.2, rfl⟩
    have hEqH : h = b.1.mat * invTransp (b⁻¹.1.mat * invTransp h * b⁻¹.1.mat⁻¹) * b.1.mat⁻¹ := by
      have hbInv : b⁻¹.1.mat = invTransp b.1.mat⁻¹ := by change (if b.1.out then invTransp b.1.mat⁻¹ else _) = _; simp [hTrue]
      simp only [hbInv, map_mul, map_inv, invTransp_invol]; group
    rw [hEqH]
    let φ : MulAut GL32 := invTransp.trans (MulAut.conj b.1.mat)
    exact mulAut_conj_comm φ (b⁻¹.1.mat * invTransp h * b⁻¹.1.mat⁻¹) q (hqComm _ hInvB)
  intro a
  by_contra hOut; have hTrue : a.1.out = true := by cases h : a.1.out <;> simp_all
  have haInvOut : a⁻¹.1.out = true := by change a.1.out = true; exact hTrue
  have haInvMat : a⁻¹.1.mat = invTransp a.1.mat⁻¹ := by change (if a.1.out then invTransp a.1.mat⁻¹ else _) = _; simp [hTrue]
  have hConjV4 : (V4v.map invTransp.toMonoidHom).map (MulAut.conj a.1.mat).toMonoidHom = V4v := by
    ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact hOuterConjV4 a hTrue q hq
    · intro hy
      refine ⟨invTransp (a⁻¹.1.mat * invTransp y * a⁻¹.1.mat⁻¹),
        ⟨a⁻¹.1.mat * invTransp y * a⁻¹.1.mat⁻¹, hOuterConjV4 a⁻¹ haInvOut y hy, rfl⟩, ?_⟩
      simp only [haInvMat, map_mul, map_inv, invTransp_invol]; group
  have hCard4 : fixSpaceCard (V4v.map invTransp.toMonoidHom) = 4 := by
    have hMapEq : V4v.map invTransp.toMonoidHom =
        (V4_e0.map invTransp.toMonoidHom).map (MulAut.conj (invTransp g0)).toMonoidHom := by
      ext x; simp only [V4v, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨invTransp q, ⟨q, hq, rfl⟩, by simp [map_mul, map_inv]⟩,
             by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨g0 * q * g0⁻¹, ⟨q, hq, rfl⟩, by simp [map_mul, map_inv]⟩⟩
    rw [hMapEq, fixSpaceCard_conj, fixSpaceCard_invTransp_V4_e0]
  have : (4 : ℕ) = 2 := by rw [← hCard4, ← fixSpaceCard_conj a.1.mat, hConjV4, fixSpaceCard_conj, fixSpaceCard_V4_e0]
  omega

/-- Helper for `psl27_pointStab_case`: normalizing `V₄(v)` forces `(ψ2 a).mat ∈ pointStabGL32 v`. -/
private lemma gl32_norm_V4_mem_pointStab {v : Vec3} (hv : v ≠ 0) {g0 : GL32} (hg0 : g0.1 *ᵥ vecE0 = v)
    {x : GL32} (hEqV : (V4_e0.map (MulAut.conj g0).toMonoidHom).map (MulAut.conj x).toMonoidHom =
      V4_e0.map (MulAut.conj g0).toMonoidHom) :
    x ∈ pointStabGL32 v := by
  have hFixV4 : ∀ q ∈ V4_e0, q.1 *ᵥ (g0⁻¹.1 *ᵥ (x.1 *ᵥ v)) = g0⁻¹.1 *ᵥ (x.1 *ᵥ v) := fun q hq => by
    rcases Subgroup.mem_map.mp ((SetLike.ext_iff.mp hEqV (g0 * q * g0⁻¹)).mpr (Subgroup.mem_map.mpr ⟨q, hq, rfl⟩)) with ⟨z, hz, hzEq⟩
    rcases Subgroup.mem_map.mp hz with ⟨q', hq', rfl⟩
    have hAct : (g0 * q * g0⁻¹) * x = x * (g0 * q' * g0⁻¹) := by
      have h1 : x * (g0 * q' * g0⁻¹) * x⁻¹ = g0 * q * g0⁻¹ := hzEq
      rw [← h1]; group
    have hFixV' : g0.1 *ᵥ (q'.1 *ᵥ (g0⁻¹.1 *ᵥ v)) = v := by
      rw [← hg0, gl32_inv_mulVec, V4_e0_le_pointStab hq']
    calc q.1 *ᵥ (g0⁻¹.1 *ᵥ (x.1 *ᵥ v))
        = g0⁻¹.1 *ᵥ (((g0 * q * g0⁻¹) * x).1 *ᵥ v) := by
          simp only [Units.val_mul, ← Matrix.mulVec_mulVec, gl32_inv_mulVec]
      _ = g0⁻¹.1 *ᵥ ((x * (g0 * q' * g0⁻¹)).1 *ᵥ v) := by rw [hAct]
      _ = g0⁻¹.1 *ᵥ (x.1 *ᵥ v) := by
          simp only [Units.val_mul, ← Matrix.mulVec_mulVec]; rw [hFixV']
  have hEqE0 := ((fixSpace_V4_e0_iff _).mp hFixV4).resolve_left (gl32_mulVec_ne_zero g0⁻¹ (gl32_mulVec_ne_zero _ hv))
  change x.1 *ᵥ v = v
  simpa [hg0, gl32_mulVec_inv] using congrArg (g0.1 *ᵥ ·) hEqE0

private noncomputable def pointStabGL32_iso_S4 {v : Vec3} {g0 : GL32} (hg0 : g0.1 *ᵥ vecE0 = v) :
    pointStabGL32 v ≃* S4 :=
  { toFun := fun y => pointStabGL32_e0_iso_S4 ⟨g0⁻¹ * y.1 * g0, by
      change (g0⁻¹.1 * y.1.1 * g0.1) *ᵥ vecE0 = _; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg0, y.2, ← hg0, gl32_inv_mulVec]⟩
    invFun := fun p => ⟨g0 * (pointStabGL32_e0_iso_S4.symm p).1 * g0⁻¹, by
      change (g0.1 * _ * g0⁻¹.1) *ᵥ v = _; rw [← hg0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl32_inv_mulVec, (pointStabGL32_e0_iso_S4.symm p).2]⟩
    left_inv := fun _ => Subtype.ext (by simp; group)
    right_inv := fun p =>
      (congrArg pointStabGL32_e0_iso_S4 (Subtype.ext (by group))).trans (pointStabGL32_e0_iso_S4.apply_symm_apply p)
    map_mul' := fun a b => by
      rw [← map_mul]; refine congrArg pointStabGL32_e0_iso_S4 (Subtype.ext ?_)
      change g0⁻¹ * (a.1 * b.1) * g0 = (g0⁻¹ * a.1 * g0) * (g0⁻¹ * b.1 * g0); group }

/-- Second half of `psl27_pointStab_case`: once `ψ2` maps `H' ≤ gl32Sub` into `pointStabGL32 v ≃* S₄`,
`s4_nonPrimePower_inj_hom_is_conj` forces `ψ2` to be conjugation by an element of `pointStabGL32 v`. -/
private lemma psl27_pointStab_s4_contra (H' : Subgroup PGL27) (ψ' : H' →* PGL27)
    (hInj' : Function.Injective ψ')
    (hNoConj' : ∀ x : gl32Sub, ∃ a : H', ψ' a ≠ x.1⁻¹ * a.1 * x.1)
    {v : Vec3} (eV : pointStabGL32 v ≃* S4)
    (hMGCard : Nat.card ((H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom) = 12 ∨
               Nat.card ((H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom) = 24)
    (hMGLe : (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom ≤ pointStabGL32 v)
    (hH'InGL : ∀ a : H', a.1.out = false)
    (x2 : gl32Sub)
    (hψ2_out : ∀ a : H', (((MulAut.conj x2.1).toMonoidHom.comp ψ') a).out = false)
    (hψ2_stab : ∀ a : H', (((MulAut.conj x2.1).toMonoidHom.comp ψ') a).mat ∈ pointStabGL32 v) : False := by
  let MG : Subgroup GL32 := (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom
  let ψ2 : H' →* PGL27 := (MulAut.conj x2.1).toMonoidHom.comp ψ'
  have hMG_memH' : ∀ {q : GL32}, q ∈ MG → (⟨q, false⟩ : PGL27) ∈ H' := fun {q} hq => by
    rcases Subgroup.mem_map.mp hq with ⟨⟨x, hx⟩, hxH, hxEq⟩
    have hxMat : x.mat = q := hxEq
    have hxOut : x.out = false := hx
    have hEq : x = ⟨q, false⟩ := PGL27.ext hxMat hxOut
    exact hEq ▸ hxH
  let toH' : MG →* H' :=
    ⟨⟨fun m => ⟨⟨m.1, false⟩, hMG_memH' m.2⟩, Subtype.ext rfl⟩,
     fun _ _ => Subtype.ext (PGL27.ext (by simp) rfl)⟩
  let HS : Subgroup S4 := (MG.comap (pointStabGL32 v).subtype).map eV.toMonoidHom
  have hHSCard : Nat.card HS = Nat.card MG := by
    rw [Subgroup.card_map_of_injective eV.injective]
    exact Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hMGLe y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eMG_HS : MG ≃* HS :=
    { toFun := fun m => ⟨eV ⟨m.1, hMGLe m.2⟩, Subgroup.mem_map.mpr ⟨⟨m.1, hMGLe m.2⟩, m.2, rfl⟩⟩
      invFun := fun s => ⟨(eV.symm s.1).1, by rcases Subgroup.mem_map.mp s.2 with ⟨y, hy, hyEq⟩; exact (hyEq ▸ eV.symm_apply_apply y) ▸ hy⟩
      left_inv := fun m => Subtype.ext (show (eV.symm (eV ⟨m.1, hMGLe m.2⟩)).1 = m.1 from
        congrArg Subtype.val (eV.symm_apply_apply ⟨m.1, hMGLe m.2⟩))
      right_inv := fun s => Subtype.ext (eV.apply_symm_apply s.1)
      map_mul' := fun a b => Subtype.ext (map_mul eV ⟨a.1, hMGLe a.2⟩ ⟨b.1, hMGLe b.2⟩) }
  let ψS : HS →* S4 :=
    ⟨⟨fun s => eV ⟨(ψ2 (toH' (eMG_HS.symm s))).mat, hψ2_stab _⟩, by simp [map_one]⟩,
     fun s₁ s₂ => by
      rw [← map_mul]; refine congrArg eV (Subtype.ext ?_)
      change (ψ2 (toH' (eMG_HS.symm (s₁ * s₂)))).mat = (ψ2 (toH' (eMG_HS.symm s₁))).mat * (ψ2 (toH' (eMG_HS.symm s₂))).mat
      rw [map_mul, map_mul, map_mul]
      change (if (ψ2 _).out then _ else _ * _) = _
      have hOut : (ψ2 (toH' (eMG_HS.symm s₁))).out = false := hψ2_out _
      simp [hOut]⟩
  have hψSInj : Function.Injective ψS := fun s₁ s₂ hEq =>
    eMG_HS.symm.injective <| Subtype.ext <| congrArg (fun u : H' => u.1.mat) <|
      ((MulAut.conj x2.1).injective.comp hInj') <|
        PGL27.ext (congrArg Subtype.val (eV.injective hEq)) ((hψ2_out _).trans (hψ2_out _).symm)
  obtain ⟨s, hs⟩ := s4_nonPrimePower_inj_hom_is_conj HS ψS hψSInj
    (fun hP => by obtain ⟨k, hk⟩ := hP.exists_card_eq; rw [hHSCard] at hk
                  rcases hMGCard with h12 | h24
                  · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (by rw [← hk, h12]; decide)) (by decide)
                  · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (by rw [← hk, h24]; decide)) (by decide))
    (fun hP => by obtain ⟨k, hk⟩ := hP.exists_card_eq; rw [hHSCard] at hk
                  rcases hMGCard with h12 | h24
                  · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rw [← hk, h12]; decide)) (by decide)
                  · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rw [← hk, h24]; decide)) (by decide))
  let sG : GL32 := (eV.symm s).1
  obtain ⟨a, ha⟩ := hNoConj' ⟨⟨sG, false⟩ * x2.1, gl32Sub.mul_mem rfl x2.2⟩
  apply ha
  have haMG : a.1.mat ∈ MG := Subgroup.mem_map.mpr ⟨⟨a.1, hH'InGL a⟩, a.2, rfl⟩
  have hS := hs (eMG_HS ⟨a.1.mat, haMG⟩)
  have hLHS : ψS (eMG_HS ⟨a.1.mat, haMG⟩) = eV ⟨(ψ2 a).mat, hψ2_stab a⟩ := by
    dsimp only [ψS, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [eMG_HS.symm_apply_apply, show toH' ⟨a.1.mat, haMG⟩ = a from Subtype.ext (PGL27.ext rfl (hH'InGL a).symm)]
  rw [hLHS, show s⁻¹ * (eMG_HS ⟨a.1.mat, haMG⟩).1 * s = eV ((eV.symm s)⁻¹ * ⟨a.1.mat, hMGLe haMG⟩ * eV.symm s) by
    simp [eMG_HS, map_mul, map_inv]] at hS
  have hPGLConj : ψ2 a = (⟨sG, false⟩ : PGL27)⁻¹ * a.1 * ⟨sG, false⟩ := by
    apply PGL27.ext
    · simpa [hH'InGL a] using congrArg Subtype.val (eV.injective hS)
    · simp [hH'InGL a]; exact hψ2_out a
  change ψ' a = (⟨sG, false⟩ * x2.1)⁻¹ * a.1 * (⟨sG, false⟩ * x2.1)
  have hEq2 : x2.1 * ψ' a * x2.1⁻¹ = (⟨sG, false⟩ : PGL27)⁻¹ * a.1 * ⟨sG, false⟩ := hPGLConj
  calc ψ' a = x2.1⁻¹ * (x2.1 * ψ' a * x2.1⁻¹) * x2.1 := by group
    _ = x2.1⁻¹ * ((⟨sG, false⟩ : PGL27)⁻¹ * a.1 * ⟨sG, false⟩) * x2.1 := by rw [hEq2]
    _ = (⟨sG, false⟩ * x2.1)⁻¹ * a.1 * (⟨sG, false⟩ * x2.1) := by group

/-- Point-stabilizer contradiction helper (used in Case 2b for both point and hyperplane stabilizers via `pglTau`). -/
private lemma psl27_pointStab_case (H' : Subgroup PGL27) (ψ' : H' →* PGL27)
    (hInj' : Function.Injective ψ') (hPar' : ∀ a : H', (ψ' a).out = a.1.out)
    (hSyl' : ∀ (p : ℕ) [Fact p.Prime], p ∣ 168 →
      ∀ (Q : Subgroup H'), IsPGroup p Q → ∃ x : gl32Sub, ∀ a ∈ Q, ψ' a = x.1⁻¹ * a.1 * x.1)
    (hNoConj' : ∀ x : gl32Sub, ∃ a : H', ψ' a ≠ x.1⁻¹ * a.1 * x.1)
    (v : Vec3) (hv : v ≠ 0)
    (hMGCard : Nat.card ((H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom) = 12 ∨
               Nat.card ((H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom) = 24)
    (hMGLe : (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom ≤ pointStabGL32 v) : False := by
  classical
  let MG : Subgroup GL32 := (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom
  obtain ⟨g0, hg0⟩ := gl32_transitive_nonzero v hv
  let M0 : Subgroup GL32 := MG.map (MulAut.conj g0⁻¹).toMonoidHom
  have hM0Le : M0 ≤ pointStabGL32 vecE0 := fun x hx => by
    rcases Subgroup.mem_map.mp hx with ⟨m, hm, rfl⟩
    change (g0⁻¹.1 * m.1 * g0.1) *ᵥ vecE0 = _; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg0, hMGLe hm, ← hg0, gl32_inv_mulVec]
  obtain ⟨hV4LeM0, hV4Char⟩ := V4_e0_characteristic_in_order12_or_24 M0 hM0Le
    (by rwa [Subgroup.card_map_of_injective (MulAut.conj g0⁻¹).injective])
  let V4v : Subgroup GL32 := V4_e0.map (MulAut.conj g0).toMonoidHom
  have hV4vLeMG : V4v ≤ MG := fun x hx => by
    rcases Subgroup.mem_map.mp hx with ⟨q, hq, rfl⟩
    rcases Subgroup.mem_map.mp (hV4LeM0 hq) with ⟨m, hm, hmEq⟩
    have hmEq' : g0⁻¹ * m * g0 = q := hmEq
    have hEq : g0 * q * g0⁻¹ = m := by rw [← hmEq']; group
    change g0 * q * g0⁻¹ ∈ MG
    rwa [hEq]
  have hV4vChar : ∀ g ∈ MG, g ∈ V4v ↔ g * g = 1 ∧ ∀ h ∈ MG, (h * g * h⁻¹) * g = g * (h * g * h⁻¹) := fun g hg => by
    have hMemIff : g ∈ V4v ↔ g0⁻¹ * g * g0 ∈ V4_e0 := by
      simp only [V4v, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨by rintro ⟨q, hq, rfl⟩; simpa [mul_assoc] using hq, fun h => ⟨g0⁻¹ * g * g0, h, by group⟩⟩
    have hChar0 := hV4Char (g0⁻¹ * g * g0) (Subgroup.mem_map.mpr ⟨g, hg, rfl⟩)
    rw [hMemIff, hChar0]
    constructor
    · rintro ⟨hSq, hAll⟩
      refine ⟨by calc g * g = g0 * ((g0⁻¹ * g * g0) * (g0⁻¹ * g * g0)) * g0⁻¹ := by group
        _ = 1 := by rw [hSq]; group, fun h hh => by
          have hC := mulAut_conj_comm (MulAut.conj g0) (g0⁻¹ * h * g0) (g0⁻¹ * g * g0)
            (hAll _ (Subgroup.mem_map.mpr ⟨h, hh, rfl⟩))
          rw [show MulAut.conj g0 (g0⁻¹ * h * g0) = h by change g0 * (g0⁻¹ * h * g0) * g0⁻¹ = h; group,
              show MulAut.conj g0 (g0⁻¹ * g * g0) = g by change g0 * (g0⁻¹ * g * g0) * g0⁻¹ = g; group] at hC
          exact hC⟩
    · rintro ⟨hSq, hAll⟩
      refine ⟨by calc (g0⁻¹ * g * g0) * (g0⁻¹ * g * g0) = g0⁻¹ * (g * g) * g0 := by group
        _ = 1 := by rw [hSq]; group, fun h hh => by
          rcases Subgroup.mem_map.mp hh with ⟨m, hm, rfl⟩
          have hC := mulAut_conj_comm (MulAut.conj g0⁻¹) m g (hAll m hm)
          simpa [MulAut.conj_apply] using hC⟩
  have hH'InGL : ∀ a : H', a.1.out = false :=
    psl27_pointStab_out_false H' g0 hV4vLeMG hV4vChar
  have hMG_memH' : ∀ {q : GL32}, q ∈ MG → (⟨q, false⟩ : PGL27) ∈ H' := fun {q} hq => by
    rcases Subgroup.mem_map.mp hq with ⟨⟨x, hx⟩, hxH, hxEq⟩
    have hxMat : x.mat = q := hxEq
    have hxOut : x.out = false := hx
    have hEq : x = ⟨q, false⟩ := PGL27.ext hxMat hxOut
    exact hEq ▸ hxH
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V4H : Subgroup H' :=
    { carrier := { a | a.1.mat ∈ V4v }
      one_mem' := V4v.one_mem
      mul_mem' := fun {a b} ha hb => by
        change (a * b).1.mat ∈ V4v
        rw [show (a * b).1.mat = a.1.mat * b.1.mat by change (if a.1.out then _ else _) = _; simp [hH'InGL a]]
        exact V4v.mul_mem ha hb
      inv_mem' := fun {a} ha => by
        change a⁻¹.1.mat ∈ V4v
        rw [show a⁻¹.1.mat = a.1.mat⁻¹ by change (if a.1.out then _ else _) = _; simp [hH'InGL a]]
        exact V4v.inv_mem ha }
  have hV4HCard : Nat.card V4H = 4 := by
    rw [← (by rw [Subgroup.card_map_of_injective (MulAut.conj g0).injective, card_V4_e0] : Nat.card V4v = 4)]
    refine Nat.card_congr
      ⟨fun a => ⟨a.1.1.mat, a.2⟩,
       fun q => ⟨⟨⟨q.1, false⟩, hMG_memH' (hV4vLeMG q.2)⟩, q.2⟩,
       fun a => Subtype.ext (Subtype.ext (PGL27.ext rfl (hH'InGL a.1).symm)),
       fun _ => Subtype.ext rfl⟩
  obtain ⟨x2, hx2⟩ := hSyl' 2 (by decide) V4H (IsPGroup.of_card (n := 2) (by rw [hV4HCard]; norm_num))
  let ψ2 : H' →* PGL27 := (MulAut.conj x2.1).toMonoidHom.comp ψ'
  have hψ2_fix : ∀ a ∈ V4H, ψ2 a = a.1 := fun a ha => by change x2.1 * ψ' a * x2.1⁻¹ = a.1; rw [hx2 a ha]; group
  have hψ2_out : ∀ a : H', (ψ2 a).out = false := fun a => by
    change xor (xor x2.1.out (ψ' a).out) x2.1.out = false; simp [hPar' a, hH'InGL a]
  have hψ2_norm : ∀ (a : H'), ∀ q ∈ V4v, (ψ2 a).mat * q * (ψ2 a).mat⁻¹ ∈ V4v := fun a q hq => by
    let qH : H' := ⟨⟨q, false⟩, hMG_memH' (hV4vLeMG hq)⟩
    have hConjV4 : a.1.mat * q * a.1.mat⁻¹ ∈ V4v := by
      have haMG : a.1.mat ∈ MG := Subgroup.mem_map.mpr ⟨⟨a.1, hH'InGL a⟩, a.2, rfl⟩
      rw [hV4vChar _ (MG.mul_mem (MG.mul_mem haMG (hV4vLeMG hq)) (MG.inv_mem haMG))]
      obtain ⟨hqSq, hqComm⟩ := (hV4vChar q (hV4vLeMG hq)).mp hq
      exact ⟨by rw [show (a.1.mat * q * a.1.mat⁻¹) * (a.1.mat * q * a.1.mat⁻¹) = a.1.mat * (q * q) * a.1.mat⁻¹ by group, hqSq]; group,
        fun h hh => by
          have hC := mulAut_conj_comm (MulAut.conj a.1.mat) (a.1.mat⁻¹ * h * a.1.mat) q
            (hqComm _ (MG.mul_mem (MG.mul_mem (MG.inv_mem haMG) hh) haMG))
          rw [show MulAut.conj a.1.mat (a.1.mat⁻¹ * h * a.1.mat) = h by
            change a.1.mat * (a.1.mat⁻¹ * h * a.1.mat) * a.1.mat⁻¹ = h; group] at hC
          exact hC⟩
    have hEq := hψ2_fix (a * qH * a⁻¹) (by
      change (a.1 * qH.1 * a.1⁻¹).mat ∈ V4v
      simpa [qH, hH'InGL a, mul_assoc] using hConjV4)
    rw [map_mul, map_mul, map_inv, hψ2_fix qH hq] at hEq
    have hEqM : (ψ2 a).mat * q * (ψ2 a).mat⁻¹ = a.1.mat * q * a.1.mat⁻¹ := by
      simpa [qH, hψ2_out a, hH'InGL a, mul_assoc] using congrArg PGL27.mat hEq
    rwa [hEqM]
  have hψ2_stab : ∀ a : H', (ψ2 a).mat ∈ pointStabGL32 v := fun a => by
    have hInvMat : (ψ2 a⁻¹).mat = (ψ2 a).mat⁻¹ := by
      rw [map_inv]; change (if (ψ2 a).out then _ else (ψ2 a).mat⁻¹) = _; simp [hψ2_out a]
    have hEqV : V4v.map (MulAut.conj (ψ2 a).mat).toMonoidHom = V4v := by
      ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hψ2_norm a z hz
      · intro hy
        refine ⟨(ψ2 a).mat⁻¹ * y * (ψ2 a).mat, ?_, by group⟩
        have h1 := hψ2_norm a⁻¹ y hy
        rw [hInvMat, inv_inv] at h1
        exact h1
    exact gl32_norm_V4_mem_pointStab hv hg0 hEqV
  exact psl27_pointStab_s4_contra H' ψ' hInj' hNoConj' (pointStabGL32_iso_S4 hg0) hMGCard hMGLe hH'InGL x2 hψ2_out hψ2_stab

/-- Case 1 (`7 ∣ |H|`) of `psl27_holomorph_orbit_dichotomy`. -/
private lemma psl27_case_dvd7 (H : Subgroup PGL27) (ψ : H →* PGL27)
    (hInj : Function.Injective ψ) (hParOut : ∀ a : H, (ψ a).out = a.1.out)
    (hSylow : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card gl32Sub →
      ∀ (Q : Subgroup H), IsPGroup p Q → ∃ x : gl32Sub, ∀ a ∈ Q, ψ a = x.1⁻¹ * a.1 * x.1)
    (hNotPG : ∀ p : ℕ, p.Prime → p ∣ Nat.card gl32Sub → ¬ IsPGroup p H)
    (hContra : ∀ x : gl32Sub, ∃ a : H, ψ a ≠ x.1⁻¹ * a.1 * x.1)
    (h7H : 7 ∣ Nat.card H) : False := by
  classical
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨gH, hgH⟩ := exists_prime_orderOf_dvd_card 7 (by rwa [← Nat.card_eq_fintype_card] : 7 ∣ Fintype.card H)
  have hgOrd : orderOf gH.1 = 7 := (orderOf_injective H.subtype Subtype.coe_injective gH).trans hgH
  have hgOut : gH.1.out = false := by
    have h1 : (gH.1 ^ 7).out = false := by rw [← hgOrd, pow_orderOf_eq_one]; rfl
    simpa [pgl27_out_pow] using h1
  have hEqG : gH.1 = ⟨gH.1.mat, false⟩ := PGL27.ext rfl hgOut
  have hgMatOrd : orderOf gH.1.mat = 7 := orderOf_eq_prime
    (by have h7 := hEqG ▸ (hgOrd ▸ pow_orderOf_eq_one gH.1); rw [pgl27_pow_gl32] at h7; exact congrArg PGL27.mat h7)
    (fun h1 => by rw [h1] at hEqG; rw [hEqG, show (⟨1, false⟩ : PGL27) = 1 from rfl, orderOf_one] at hgOrd; omega)
  obtain ⟨x7, hx7⟩ := hSylow 7 (by rw [card_gl32Sub]; decide) (Subgroup.zpowers gH)
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hgH, pow_one]))
  let ψ1 : H →* PGL27 := (MulAut.conj x7.1).toMonoidHom.comp ψ
  have hψ1_g : ψ1 gH = gH.1 := by change x7.1 * ψ gH * x7.1⁻¹ = gH.1; rw [hx7 gH (Subgroup.mem_zpowers gH)]; group
  have hNoConj1 : ∀ y : gl32Sub, ∃ a : H, ψ1 a ≠ y.1⁻¹ * a.1 * y.1 := fun y => by
    obtain ⟨a, ha⟩ := hContra (y * x7)
    refine ⟨a, fun hEq => ha ?_⟩
    change x7.1 * ψ a * x7.1⁻¹ = y.1⁻¹ * a.1 * y.1 at hEq
    calc ψ a = x7.1⁻¹ * (x7.1 * ψ a * x7.1⁻¹) * x7.1 := by group
      _ = x7.1⁻¹ * (y.1⁻¹ * a.1 * y.1) * x7.1 := by rw [hEq]
      _ = (y.1 * x7.1)⁻¹ * a.1 * (y.1 * x7.1) := by group
  by_cases hNorm7 : ∀ a : H, a.1 * gH.1 * a.1⁻¹ ∈ Subgroup.zpowers gH.1
  · -- Subcase 1a: `H ≤ N_{PGL27}(⟨gH.1⟩)` — cyclic quotient into `(ZMod 7)ˣ`, solved over `ZMod 7`!
    have hExK : ∀ a : H, ∃ k : (ZMod 7)ˣ, a.1 * gH.1 * a.1⁻¹ = gH.1 ^ k.1.val := fun a => by
      rcases Subgroup.mem_zpowers_iff.mp (hNorm7 a) with ⟨z, hz⟩
      have hMod : gH.1 ^ z = gH.1 ^ (z % 7).toNat :=
        zpow_mod_orderOf (by decide : 0 < 7) (hgOrd ▸ pow_orderOf_eq_one gH.1) z
      have hNe0 : (z % 7).toNat ≠ 0 := fun h0 => by
        rw [hMod, h0, pow_zero] at hz
        have : gH.1 = 1 := by calc gH.1 = a.1⁻¹ * (a.1 * gH.1 * a.1⁻¹) * a.1 := by group
          _ = 1 := by rw [← hz]; group
        rw [this, orderOf_one] at hgOrd; omega
      have hkzNe : ((z % 7).toNat : ZMod 7) ≠ 0 := fun h0 => by
        have := (ZMod.natCast_eq_zero_iff _ _).mp h0; omega
      refine ⟨Units.mk0 _ hkzNe, ?_⟩; rw [← hz, hMod]; congr 1; exact (ZMod.val_natCast_of_lt (by omega)).symm
    let χ : H →* (ZMod 7)ˣ :=
      { toFun := fun a => (hExK a).choose
        map_one' := by
          let k1 : (ZMod 7)ˣ := (hExK 1).choose
          have h1 : gH.1 = gH.1 ^ k1.1.val := by
            have h0 : (1 : H).1 * gH.1 * (1 : H).1⁻¹ = gH.1 ^ k1.1.val := (hExK 1).choose_spec
            rw [Subgroup.coe_one, one_mul, inv_one, mul_one] at h0
            exact h0
          have hPos : 1 ≤ k1.1.val := by
            by_contra h0; exact k1.ne_zero (by rw [← ZMod.natCast_zmod_val k1.1, show k1.1.val = 0 by omega]; rfl)
          have hDvd : 7 ∣ (k1.1.val - 1) := by
            have hPow1 : gH.1 ^ (k1.1.val - 1) = 1 :=
              mul_right_cancel (b := gH.1) (by
                rw [← pow_succ, Nat.sub_add_cancel hPos, one_mul]; exact h1.symm)
            have hD := orderOf_dvd_of_pow_eq_one hPow1
            rwa [hgOrd] at hD
          have hLt : k1.1.val < 7 := ZMod.val_lt _
          rcases hDvd with ⟨c, hc⟩
          exact Units.ext (by rw [← ZMod.natCast_zmod_val k1.1, show k1.1.val = 1 by omega]; rfl)
        map_mul' := fun a b => by
          have ha := (hExK a).choose_spec; have hb := (hExK b).choose_spec; have hab := (hExK (a * b)).choose_spec
          have hCP : ∀ n : ℕ, (a.1 * gH.1 * a.1⁻¹) ^ n = a.1 * gH.1 ^ n * a.1⁻¹ := fun n => by
            induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ih]; group
          have hMul : gH.1 ^ (hExK (a * b)).choose.1.val = gH.1 ^ ((hExK a).choose.1.val * (hExK b).choose.1.val) := by
            rw [pow_mul, ← ha, ← hab, hCP, ← hb]; simp [mul_assoc]
          have hMod := pow_eq_pow_iff_modEq.mp hMul; rw [hgOrd] at hMod
          exact Units.ext (by rw [Units.val_mul, ← ZMod.natCast_zmod_val (hExK (a * b)).choose.1,
            ← ZMod.natCast_zmod_val (hExK a).choose.1, ← ZMod.natCast_zmod_val (hExK b).choose.1,
            ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]; exact hMod) }
    obtain ⟨u, ⟨h₀, hh₀⟩, huGen⟩ := zmod7_units_subgroup_cyclic χ.range
    have huNe1 : u ≠ 1 := fun h1 => hNotPG 7 Nat.prime_seven (by rw [card_gl32Sub]; decide) <| by
      have hEqTop : (⊤ : Subgroup H) = Subgroup.zpowers gH := (eq_top_iff.mpr fun a _ => by
        obtain ⟨n, hn⟩ := huGen (χ a) ⟨a, rfl⟩
        have hS := (hExK a).choose_spec
        have hCh1 : (hExK a).choose = 1 := by change χ a = 1; rw [← hn, h1, one_pow]
        rw [hCh1] at hS
        have hConj1 : a.1 * gH.1 * a.1⁻¹ = gH.1 := by simpa [ZMod.val_one] using hS
        have hComm : a.1 * ⟨gH.1.mat, false⟩ = ⟨gH.1.mat, false⟩ * a.1 := by
          rw [← hEqG]; calc a.1 * gH.1 = (a.1 * gH.1 * a.1⁻¹) * a.1 := by group
            _ = gH.1 * a.1 := by rw [hConj1]
        rcases Subgroup.mem_zpowers_iff.mp ((gl32_order7_cent_in_PGL27 gH.1.mat hgMatOrd).2 a.1 hComm) with ⟨z, hz⟩
        exact Subgroup.mem_zpowers_iff.mpr ⟨z, Subtype.ext (by rwa [← hEqG] at hz)⟩).symm
      exact IsPGroup.of_card (n := 1) (by rw [← Nat.card_congr Subgroup.topEquiv.toEquiv, hEqTop, Nat.card_zpowers, hgH, pow_one])
    have hh₀Conj : h₀.1 * gH.1 * h₀.1⁻¹ = gH.1 ^ u.1.val := by rw [← hh₀]; exact (hExK h₀).choose_spec
    have hψ1Conj : ψ1 h₀ * gH.1 * (ψ1 h₀)⁻¹ = h₀.1 * gH.1 * h₀.1⁻¹ := by
      have h1 := congrArg ψ1 (show h₀ * gH * h₀⁻¹ = gH ^ u.1.val from Subtype.ext hh₀Conj)
      rw [map_mul, map_mul, map_inv, map_pow, hψ1_g] at h1; exact h1.trans hh₀Conj.symm
    rcases Subgroup.mem_zpowers_iff.mp ((gl32_order7_cent_in_PGL27 gH.1.mat hgMatOrd).2 (h₀.1⁻¹ * ψ1 h₀) (by
      rw [← hEqG]; calc (h₀.1⁻¹ * ψ1 h₀) * gH.1 = h₀.1⁻¹ * (ψ1 h₀ * gH.1 * (ψ1 h₀)⁻¹) * ψ1 h₀ := by group
        _ = h₀.1⁻¹ * (h₀.1 * gH.1 * h₀.1⁻¹) * ψ1 h₀ := by rw [hψ1Conj]
        _ = gH.1 * (h₀.1⁻¹ * ψ1 h₀) := by group)) with ⟨mZ, hmZ⟩
    rw [← hEqG] at hmZ
    have hmMod : gH.1 ^ mZ = gH.1 ^ (mZ % 7).toNat :=
      zpow_mod_orderOf (by decide : 0 < 7) (hgOrd ▸ pow_orderOf_eq_one gH.1) mZ
    let m : ZMod 7 := ((mZ % 7).toNat : ZMod 7)
    have h1SubNe : (1 : ZMod 7) - u⁻¹.1 ≠ 0 := fun h0 =>
      huNe1 (inv_eq_one.mp (Units.ext (sub_eq_zero.mp h0).symm))
    let r : ZMod 7 := m * (1 - u⁻¹.1)⁻¹
    have hrEq : r * (1 - u⁻¹.1) = m := by dsimp only [r]; rw [mul_assoc, inv_mul_cancel₀ h1SubNe, mul_one]
    let xR : gl32Sub := ⟨gH.1 ^ r.val, gl32Sub.pow_mem hgOut r.val⟩
    have hConj_gH : xR.1⁻¹ * gH.1 * xR.1 = ψ1 gH := by
      rw [hψ1_g]; dsimp only [xR]; rw [mul_assoc, ← pow_mul_comm' gH.1 r.val, ← mul_assoc, inv_mul_cancel, one_mul]
    have hConj_h0 : xR.1⁻¹ * h₀.1 * xR.1 = ψ1 h₀ := by
      have hCP : ∀ n : ℕ, h₀.1 * gH.1 ^ n * h₀.1⁻¹ = (h₀.1 * gH.1 * h₀.1⁻¹) ^ n := fun n => by
        induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ← ih]; group
      have hInvConj : h₀.1⁻¹ * gH.1 * h₀.1 = gH.1 ^ u⁻¹.1.val := by
        have h1 : h₀.1 * gH.1 ^ u⁻¹.1.val * h₀.1⁻¹ = gH.1 := by
          rw [hCP, hh₀Conj, ← pow_mul]
          have hMod1 : u.1.val * u⁻¹.1.val ≡ 1 [MOD 7] := by
            rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.mul_inv, Nat.cast_one]
          have hPow1 : gH.1 ^ (u.1.val * u⁻¹.1.val) = gH.1 ^ 1 :=
            (pow_eq_pow_iff_modEq (x := gH.1)).mpr (by rw [hgOrd]; exact hMod1)
          simpa only [pow_one] using hPow1
        calc h₀.1⁻¹ * gH.1 * h₀.1 = h₀.1⁻¹ * (h₀.1 * gH.1 ^ u⁻¹.1.val * h₀.1⁻¹) * h₀.1 := by rw [h1]
          _ = gH.1 ^ u⁻¹.1.val := by group
      have hCP2 : ∀ n : ℕ, h₀.1⁻¹ * gH.1 ^ n * h₀.1 = gH.1 ^ (u⁻¹.1.val * n) := fun n => by
        induction n with
        | zero => rw [mul_zero, pow_zero]; group
        | succ n ih => rw [pow_succ, show h₀.1⁻¹ * (gH.1 ^ n * gH.1) * h₀.1 = (h₀.1⁻¹ * gH.1 ^ n * h₀.1) * (h₀.1⁻¹ * gH.1 * h₀.1) by group,
            ih, hInvConj, ← pow_add, mul_add, mul_one]
      have hPowEq : gH.1 ^ (u⁻¹.1.val * r.val) * gH.1 ^ (mZ % 7).toNat = gH.1 ^ r.val := by
        rw [← pow_add]
        exact (pow_eq_pow_iff_modEq (x := gH.1)).mpr (by
          rw [hgOrd, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          change u⁻¹.1 * r + m = r; rw [← hrEq]; ring)
      have hψ1_h0 : ψ1 h₀ = h₀.1 * gH.1 ^ (mZ % 7).toNat := by
        calc ψ1 h₀ = h₀.1 * (h₀.1⁻¹ * ψ1 h₀) := by group
          _ = h₀.1 * gH.1 ^ (mZ % 7).toNat := by rw [← hmZ, hmMod]
      rw [hψ1_h0]; dsimp only [xR]
      have hMove : h₀.1⁻¹ * (gH.1 ^ r.val)⁻¹ * h₀.1 = (gH.1 ^ (u⁻¹.1.val * r.val))⁻¹ := by
        rw [← hCP2 r.val]; group
      calc (gH.1 ^ r.val)⁻¹ * h₀.1 * gH.1 ^ r.val = h₀.1 * (h₀.1⁻¹ * (gH.1 ^ r.val)⁻¹ * h₀.1) * gH.1 ^ r.val := by group
        _ = h₀.1 * ((gH.1 ^ (u⁻¹.1.val * r.val))⁻¹ * gH.1 ^ r.val) := by rw [hMove, mul_assoc]
        _ = h₀.1 * gH.1 ^ (mZ % 7).toNat := by congr 1; rw [← hPowEq]; group
    obtain ⟨a, ha⟩ := hNoConj1 xR; apply ha
    obtain ⟨n, hn⟩ := huGen (χ a) ⟨a, rfl⟩
    have hKer : χ ((h₀ ^ n)⁻¹ * a) = 1 := by rw [map_mul, map_inv, map_pow, hh₀, hn, inv_mul_cancel]
    have hS := (hExK ((h₀ ^ n)⁻¹ * a)).choose_spec; rw [show (hExK _).choose = 1 from hKer] at hS
    rcases Subgroup.mem_zpowers_iff.mp ((gl32_order7_cent_in_PGL27 gH.1.mat hgMatOrd).2 ((h₀ ^ n)⁻¹ * a).1 (by
      rw [← hEqG]
      calc ((h₀ ^ n)⁻¹ * a).1 * gH.1 = (((h₀ ^ n)⁻¹ * a).1 * gH.1 * ((h₀ ^ n)⁻¹ * a).1⁻¹) * ((h₀ ^ n)⁻¹ * a).1 := by group
        _ = gH.1 * ((h₀ ^ n)⁻¹ * a).1 := by rw [show ((h₀ ^ n)⁻¹ * a).1 * gH.1 * ((h₀ ^ n)⁻¹ * a).1⁻¹ = gH.1 by simpa [ZMod.val_one] using hS])) with ⟨k, hk⟩
    rw [← hEqG, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at hk
    have haDecomp : a = h₀ ^ n * gH ^ k := Subtype.ext <| by
      calc a.1 = h₀.1 ^ n * ((h₀.1 ^ n)⁻¹ * a.1) := by group
        _ = h₀.1 ^ n * gH.1 ^ k := by rw [← hk]
        _ = (h₀ ^ n * gH ^ k).1 := by simp
    have hConjPow : ∀ (y : PGL27) (m : ℕ), (xR.1⁻¹ * y * xR.1) ^ m = xR.1⁻¹ * y ^ m * xR.1 := fun y m => by
      induction m with | zero => simp | succ m ih => rw [pow_succ, pow_succ, ih]; group
    have hConjZPow : ∀ (y : PGL27) (z : ℤ), (xR.1⁻¹ * y * xR.1) ^ z = xR.1⁻¹ * y ^ z * xR.1 := fun y z => by
      cases z with | ofNat m => exact hConjPow y m | negSucc m => rw [zpow_negSucc, zpow_negSucc, hConjPow]; group
    rw [haDecomp, map_mul, map_pow, map_zpow, ← hConj_h0, ← hConj_gH, hConjPow, hConjZPow]; simp [mul_assoc]
  · -- Subcase 1b: `¬ H ≤ N_{PGL27}(⟨gH.1⟩)` ⇒ `gl32Sub ≤ H` ⇒ `gl32_aut_eq_pgl27` + trace!
    let M : Subgroup GL32 := (H.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom
    have hgInM : gH.1.mat ∈ M := Subgroup.mem_map.mpr ⟨⟨gH.1, hgOut⟩, gH.2, rfl⟩
    have h7M : 7 ∣ Nat.card M := by rw [← hgMatOrd]; exact subgroup_orderOf_dvd_natCard M hgInM
    have hN7Gt1 : 1 < Nat.card (Sylow 7 M) := by
      by_contra hLe1; apply hNorm7; intro a
      have hSub : Subsingleton (Sylow 7 M) := Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      obtain ⟨S⟩ := Sylow.nonempty (p := 7) (G := M)
      have hDvd168 : Nat.card M ∣ 168 := by rw [← card_GL32, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card M
      have hScard : Nat.card S = 7 := by
        rw [S.card_eq_multiplicity]
        have hGe : 1 ≤ (Nat.card M).factorization 7 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_seven Nat.card_pos.ne').mp h7M
        have hLt : (Nat.card M).factorization 7 < 2 := by
          by_contra h2; push Not at h2
          exact absurd (dvd_trans ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_seven Nat.card_pos.ne').mpr h2) hDvd168) (by decide)
        rw [show (Nat.card M).factorization 7 = 1 by omega, pow_one]
      let gM : M := ⟨gH.1.mat, hgInM⟩
      have hgMOrd : orderOf gM = 7 := (orderOf_injective M.subtype Subtype.coe_injective gM).symm.trans hgMatOrd
      have hSeq : S.toSubgroup = Subgroup.zpowers gM := by
        have hPg : IsPGroup 7 (Subgroup.zpowers gM) :=
          IsPGroup.of_card (G := Subgroup.zpowers gM) (n := 1) (by rw [Nat.card_zpowers, hgMOrd, pow_one])
        obtain ⟨S', hS'⟩ := hPg.exists_le_sylow
        have hSS : S' = S := Subsingleton.elim S' S; subst hSS
        exact (Subgroup.eq_of_le_of_card_ge hS' (by rw [Nat.card_zpowers, hgMOrd, hScard])).symm
      let yP : PGL27 := a.1 * gH.1 * a.1⁻¹
      have hyOut : yP.out = false := instNormalGL32Sub.conj_mem gH.1 hgOut a.1
      let yM : M := ⟨yP.mat, Subgroup.mem_map.mpr ⟨⟨yP, hyOut⟩, H.mul_mem (H.mul_mem a.2 gH.2) (H.inv_mem a.2), rfl⟩⟩
      have hyMOrd : orderOf yM = 7 := (orderOf_injective M.subtype Subtype.coe_injective yM).symm.trans <| by
        have hyPOrd : orderOf yP = 7 := by rw [show yP = MulAut.conj a.1 gH.1 by simp [yP, MulAut.conj_apply], MulEquiv.orderOf_eq]; exact hgOrd
        have hEqY : yP = ⟨yP.mat, false⟩ := PGL27.ext rfl hyOut
        exact orderOf_eq_prime
          (by have h7 := hEqY ▸ (hyPOrd ▸ pow_orderOf_eq_one yP); rw [pgl27_pow_gl32] at h7; exact congrArg PGL27.mat h7)
          (fun h1 => by have h1' : yP.mat = 1 := h1; rw [h1'] at hEqY; rw [hEqY, show (⟨1, false⟩ : PGL27) = 1 from rfl, orderOf_one] at hyPOrd; omega)
      have hPy : IsPGroup 7 (Subgroup.zpowers yM) :=
        IsPGroup.of_card (G := Subgroup.zpowers yM) (n := 1) (by rw [Nat.card_zpowers, hyMOrd, pow_one])
      obtain ⟨S', hS'⟩ := hPy.exists_le_sylow
      have hyInS : yM ∈ Subgroup.zpowers gM := hSeq ▸ (Subsingleton.elim S S') ▸ hS' (Subgroup.mem_zpowers yM)
      rcases Subgroup.mem_zpowers_iff.mp hyInS with ⟨k, hk⟩
      have hyEq : (⟨gH.1.mat ^ k, false⟩ : PGL27) = yP :=
        PGL27.ext (by simpa [gM, yM] using congrArg Subtype.val hk) hyOut.symm
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by conv_lhs => rw [hEqG, pgl27_zpow_gl32]; exact hyEq⟩
    have hMtop : M = ⊤ := gl32_subgroup_of_7_and_n7_gt_one M h7M hN7Gt1
    have hGLleH : ∀ g : GL32, (⟨g, false⟩ : PGL27) ∈ H := fun g => by
      rcases Subgroup.mem_map.mp (hMtop ▸ trivial : g ∈ M) with ⟨⟨x, hx⟩, hxH, hxEq⟩
      have hxMat : x.mat = g := hxEq; have hxOut : x.out = false := hx
      have hEq : x = ⟨g, false⟩ := PGL27.ext hxMat hxOut
      exact hEq ▸ hxH
    let ψGL_hom : GL32 →* GL32 :=
      ⟨⟨fun g => (ψ ⟨⟨g, false⟩, hGLleH g⟩).mat, by show (ψ 1).mat = 1; rw [map_one]; rfl⟩,
       fun g₁ g₂ => by
        dsimp only
        have hEq : (⟨⟨g₁ * g₂, false⟩, hGLleH (g₁ * g₂)⟩ : H) = ⟨⟨g₁, false⟩, hGLleH g₁⟩ * ⟨⟨g₂, false⟩, hGLleH g₂⟩ :=
          Subtype.ext (PGL27.ext (by simp) rfl)
        rw [hEq, map_mul]; change (if (ψ _).out then _ else _ * _) = _; simp [hParOut]⟩
    have hψGLInj : Function.Injective ψGL_hom := fun g₁ g₂ hEq => by
      have hOut12 : (ψ ⟨⟨g₁, false⟩, hGLleH g₁⟩).out = (ψ ⟨⟨g₂, false⟩, hGLleH g₂⟩).out :=
        (hParOut ⟨⟨g₁, false⟩, hGLleH g₁⟩).trans (hParOut ⟨⟨g₂, false⟩, hGLleH g₂⟩).symm
      have hEqH : (⟨⟨g₁, false⟩, hGLleH g₁⟩ : H) = ⟨⟨g₂, false⟩, hGLleH g₂⟩ :=
        hInj (PGL27.ext hEq hOut12)
      exact congrArg (fun u : H => u.1.mat) hEqH
    obtain ⟨y, hy⟩ := gl32_aut_eq_pgl27 (MulEquiv.ofBijective ψGL_hom (Finite.injective_iff_bijective.mp hψGLInj))
    have hOnGL : ∀ g : GL32, ψ ⟨⟨g, false⟩, hGLleH g⟩ = y * ⟨g, false⟩ * y⁻¹ := fun g => by
      have h1 := hy g
      have hL : (⟨ψGL_hom g, false⟩ : PGL27) = ψ ⟨⟨g, false⟩, hGLleH g⟩ :=
        PGL27.ext rfl (hParOut ⟨⟨g, false⟩, hGLleH g⟩).symm
      exact hL.symm.trans h1
    -- Show `y.out = false`: else `y⁻¹ * x7⁻¹` commutes with `gH` yet is outer, contradicting `gl32_order7_cent_in_PGL27`!
    have hyOut : y.out = false := by
      have hEqG1 : y * ⟨gH.1.mat, false⟩ * y⁻¹ = x7.1⁻¹ * ⟨gH.1.mat, false⟩ * x7.1 := by
        have h1 := hOnGL gH.1.mat
        have h2 := hx7 gH (Subgroup.mem_zpowers gH)
        rw [show (⟨⟨gH.1.mat, false⟩, hGLleH gH.1.mat⟩ : H) = gH from Subtype.ext hEqG.symm] at h1
        rw [← h1, h2, hEqG]
      have hComm : (x7.1 * y) * ⟨gH.1.mat, false⟩ = ⟨gH.1.mat, false⟩ * (x7.1 * y) := by
        calc (x7.1 * y) * ⟨gH.1.mat, false⟩ = x7.1 * (y * ⟨gH.1.mat, false⟩ * y⁻¹) * y := by group
          _ = x7.1 * (x7.1⁻¹ * ⟨gH.1.mat, false⟩ * x7.1) * y := by rw [hEqG1]
          _ = ⟨gH.1.mat, false⟩ * (x7.1 * y) := by group
      rcases Subgroup.mem_zpowers_iff.mp ((gl32_order7_cent_in_PGL27 gH.1.mat hgMatOrd).2 _ hComm) with ⟨k, hk⟩
      rw [pgl27_zpow_gl32] at hk
      have hOut0 : (x7.1 * y).out = false := by rw [← hk]
      change xor x7.1.out y.out = false at hOut0
      have hx7Out : x7.1.out = false := x7.2
      simpa [hx7Out] using hOut0
    -- Now `c := y⁻¹ * ψ a * y * a.1⁻¹` centralizes `gl32Sub`, so `c = 1`!
    obtain ⟨a, ha⟩ := hContra ⟨y⁻¹, hyOut⟩; apply ha
    have hc1 : a.1⁻¹ * y⁻¹ * ψ a * y = 1 := pgl27_cent_gl32Sub_eq_one _ fun g => by
      have hConjMem : a.1 * ⟨g, false⟩ * a.1⁻¹ ∈ gl32Sub := instNormalGL32Sub.conj_mem _ rfl a.1
      let g' : GL32 := (a.1 * ⟨g, false⟩ * a.1⁻¹).mat
      have hg'Eq : (⟨g', false⟩ : PGL27) = a.1 * ⟨g, false⟩ * a.1⁻¹ := PGL27.ext rfl hConjMem.symm
      have h1 := hOnGL g'
      have h2 : ψ ⟨⟨g', false⟩, hGLleH g'⟩ = ψ a * ψ ⟨⟨g, false⟩, hGLleH g⟩ * (ψ a)⁻¹ := by
        rw [show (⟨⟨g', false⟩, hGLleH g'⟩ : H) = a * ⟨⟨g, false⟩, hGLleH g⟩ * a⁻¹ from Subtype.ext hg'Eq,
          map_mul, map_mul, map_inv]
      rw [h2, hOnGL g] at h1
      calc (a.1⁻¹ * y⁻¹ * ψ a * y) * ⟨g, false⟩
          = a.1⁻¹ * y⁻¹ * (ψ a * (y * ⟨g, false⟩ * y⁻¹) * (ψ a)⁻¹) * (ψ a * y) := by group
        _ = a.1⁻¹ * y⁻¹ * (y * ⟨g', false⟩ * y⁻¹) * (ψ a * y) := by rw [h1]
        _ = a.1⁻¹ * (a.1 * ⟨g, false⟩ * a.1⁻¹) * y⁻¹ * ψ a * y := by rw [hg'Eq]; group
        _ = ⟨g, false⟩ * (a.1⁻¹ * y⁻¹ * ψ a * y) := by group
    change ψ a = (y⁻¹)⁻¹ * a.1 * y⁻¹
    calc ψ a = y * a.1 * (a.1⁻¹ * y⁻¹ * ψ a * y) * y⁻¹ := by group
      _ = (y⁻¹)⁻¹ * a.1 * y⁻¹ := by rw [hc1, mul_one, inv_inv]

/-- Case 2 (`¬ 7 ∣ |H|`) of `psl27_holomorph_orbit_dichotomy`. -/
private lemma psl27_case_not_dvd7 (H : Subgroup PGL27) (ψ : H →* PGL27)
    (hInj : Function.Injective ψ) (hParOut : ∀ a : H, (ψ a).out = a.1.out)
    (hSylow : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card gl32Sub →
      ∀ (Q : Subgroup H), IsPGroup p Q → ∃ x : gl32Sub, ∀ a ∈ Q, ψ a = x.1⁻¹ * a.1 * x.1)
    (hNotPG : ∀ p : ℕ, p.Prime → p ∣ Nat.card gl32Sub → ¬ IsPGroup p H)
    (hContra : ∀ x : gl32Sub, ∃ a : H, ψ a ≠ x.1⁻¹ * a.1 * x.1)
    (h7H : ¬ 7 ∣ Nat.card H) : False := by
  classical
  have hDvd336 : Nat.card H ∣ 7 * 48 := by
    rw [show (7 * 48 : ℕ) = 336 by rfl, ← card_PGL27, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card H
  have hDvd48 : Nat.card H ∣ 48 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.prime_seven.coprime_iff_not_dvd.mpr h7H).symm hDvd336
  have h3H : 3 ∣ Nat.card H := by
    by_contra hnd
    have hDvd16 : Nat.card H ∣ 16 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.prime_three.coprime_iff_not_dvd.mpr hnd).symm
      (by rwa [show (3 * 16 : ℕ) = 48 by rfl])
    obtain ⟨k, hk⟩ := dvd_16_pow2 (Nat.card H) hDvd16
    exact hNotPG 2 Nat.prime_two (by rw [card_gl32Sub]; decide) (IsPGroup.of_card hk)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨tH, htH⟩ := exists_prime_orderOf_dvd_card 3 (by rwa [← Nat.card_eq_fintype_card] : 3 ∣ Fintype.card H)
  have htOrd : orderOf tH.1 = 3 := (orderOf_injective H.subtype Subtype.coe_injective tH).trans htH
  have htOut : tH.1.out = false := by
    have h1 : (tH.1 ^ 3).out = false := by rw [← htOrd, pow_orderOf_eq_one]; rfl
    simpa [pgl27_out_pow] using h1
  have hEqT : tH.1 = ⟨tH.1.mat, false⟩ := PGL27.ext rfl htOut
  have htMatOrd : orderOf tH.1.mat = 3 := orderOf_eq_prime
    (by have h3 := hEqT ▸ (htOrd ▸ pow_orderOf_eq_one tH.1); rw [pgl27_pow_gl32] at h3; exact congrArg PGL27.mat h3)
    (fun h1 => by rw [h1] at hEqT; rw [hEqT, show (⟨1, false⟩ : PGL27) = 1 from rfl, orderOf_one] at htOrd; omega)
  have ht3 : tH.1 * tH.1 * tH.1 = 1 := by
    have hP : tH.1 ^ 3 = 1 := by simpa [htOrd] using pow_orderOf_eq_one tH.1
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hP
  obtain ⟨x3, hx3⟩ := hSylow 3 (by rw [card_gl32Sub]; decide) (Subgroup.zpowers tH)
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, htH, pow_one]))
  let ψ1 : H →* PGL27 := (MulAut.conj x3.1).toMonoidHom.comp ψ
  have hψ1_t : ψ1 tH = tH.1 := by change x3.1 * ψ tH * x3.1⁻¹ = tH.1; rw [hx3 tH (Subgroup.mem_zpowers tH)]; group
  have hψ1_par : ∀ a : H, (ψ1 a).out = a.1.out := fun a => by
    change xor (xor x3.1.out (ψ a).out) x3.1.out = a.1.out
    rw [hParOut a]; cases x3.1.out <;> cases a.1.out <;> rfl
  have hNoConj1 : ∀ y : gl32Sub, ∃ a : H, ψ1 a ≠ y.1⁻¹ * a.1 * y.1 := fun y => by
    obtain ⟨a, ha⟩ := hContra (y * x3); refine ⟨a, fun hEq => ha ?_⟩
    change x3.1 * ψ a * x3.1⁻¹ = y.1⁻¹ * a.1 * y.1 at hEq
    calc ψ a = x3.1⁻¹ * (x3.1 * ψ a * x3.1⁻¹) * x3.1 := by group
      _ = x3.1⁻¹ * (y.1⁻¹ * a.1 * y.1) * x3.1 := by rw [hEq]
      _ = (y.1 * x3.1)⁻¹ * a.1 * (y.1 * x3.1) := by group
  by_cases hNorm3 : ∀ a : H, a.1 * tH.1 * a.1⁻¹ = tH.1 ∨ a.1 * tH.1 * a.1⁻¹ = tH.1⁻¹
  · -- Subcase 2a: `H ≤ N_{PGL27}(⟨tH.1⟩)`!
    have hCentGL : ∀ d : PGL27, d.out = false → d * tH.1 = tH.1 * d → d = 1 ∨ d = tH.1 ∨ d = tH.1 * tH.1 := fun d hdOut hComm => by
      have hC : d.mat * tH.1.mat = tH.1.mat * d.mat := by
        simpa [hdOut, htOut] using congrArg PGL27.mat hComm
      rcases gl32_order3_cent_in_GL32 tH.1.mat htMatOrd d.mat hC with h0 | h1 | h2
      · left; exact PGL27.ext h0 hdOut
      · right; left; exact PGL27.ext h1 (hdOut.trans htOut.symm)
      · right; right; exact PGL27.ext (by simpa [htOut] using h2)
          (by simpa [htOut] using hdOut)
    have hFixCent : ∀ a : H, a.1 * tH.1 = tH.1 * a.1 → ψ1 a = a.1 := fun a haComm => by
      have hψComm : ψ1 a * tH.1 = tH.1 * ψ1 a := by
        have := congrArg ψ1 (show a * tH = tH * a from Subtype.ext haComm); simpa [map_mul, hψ1_t] using this
      by_cases haOut : a.1.out = false
      · rcases hCentGL a.1 haOut haComm with h0 | h1 | h2
        · have hA : a = 1 := Subtype.ext h0; rw [hA, map_one]; rfl
        · have hA : a = tH := Subtype.ext h1; rw [hA, hψ1_t]
        · have hA : a = tH * tH := Subtype.ext h2; rw [hA, map_mul, hψ1_t]; rfl
      · -- `a.out = true`: `a^2` is in `C_{GL32}(tH) = {1, tH, tH²}`, and `z = a^3` satisfies `z^2 = 1`, `ψ1 z = z`!
        have ha2Out : (a.1 * a.1).out = false := by change xor a.1.out a.1.out = false; cases a.1.out <;> rfl
        have ha2Comm : (a.1 * a.1) * tH.1 = tH.1 * (a.1 * a.1) := by
          calc (a.1 * a.1) * tH.1 = a.1 * (a.1 * tH.1) := by group
            _ = a.1 * (tH.1 * a.1) := by rw [haComm]
            _ = (a.1 * tH.1) * a.1 := by group
            _ = tH.1 * (a.1 * a.1) := by rw [haComm]; group
        have ha2_eq : a * a = 1 ∨ a * a = tH ∨ a * a = tH * tH := by
          rcases hCentGL _ ha2Out ha2Comm with h0 | h1 | h2
          · exact Or.inl (Subtype.ext h0)
          · exact Or.inr (Or.inl (Subtype.ext h1))
          · exact Or.inr (Or.inr (Subtype.ext h2))
        have hψa2 : ψ1 (a * a) = (a * a).1 := by
          rcases ha2_eq with h0 | h1 | h2
          · rw [h0, map_one]; rfl
          · rw [h1, hψ1_t]
          · rw [h2, map_mul, hψ1_t]; rfl
        let z : H := a * a * a
        have hzSq : z * z = 1 := by
          have h6 : z * z = (a * a) * (a * a) * (a * a) := by simp only [z]; group
          rw [h6]; rcases ha2_eq with h0 | h1 | h2
          · rw [h0]; simp
          · rw [h1]; exact Subtype.ext ht3
          · rw [h2]; exact Subtype.ext (by calc (tH.1 * tH.1) * (tH.1 * tH.1) * (tH.1 * tH.1)
              = (tH.1 * tH.1 * tH.1) * (tH.1 * tH.1 * tH.1) := by group
              _ = 1 := by rw [ht3, one_mul])
        have hzComm : z.1 * tH.1 = tH.1 * z.1 := by
          change (a.1 * a.1 * a.1) * tH.1 = tH.1 * (a.1 * a.1 * a.1)
          calc (a.1 * a.1 * a.1) * tH.1 = (a.1 * a.1) * (a.1 * tH.1) := by group
            _ = (a.1 * a.1) * (tH.1 * a.1) := by rw [haComm]
            _ = ((a.1 * a.1) * tH.1) * a.1 := by group
            _ = tH.1 * (a.1 * a.1 * a.1) := by rw [ha2Comm]; group
        have hψzComm : ψ1 z * tH.1 = tH.1 * ψ1 z := by
          have := congrArg ψ1 (show z * tH = tH * z from Subtype.ext hzComm); simpa [map_mul, hψ1_t] using this
        have hdOut : (z.1⁻¹ * ψ1 z).out = false := by
          change xor z.1.out (ψ1 z).out = false; rw [hψ1_par z]; cases z.1.out <;> rfl
        have hdComm : (z.1⁻¹ * ψ1 z) * tH.1 = tH.1 * (z.1⁻¹ * ψ1 z) := by
          have hzInvComm : z.1⁻¹ * tH.1 = tH.1 * z.1⁻¹ := by
            calc z.1⁻¹ * tH.1 = z.1⁻¹ * (tH.1 * z.1) * z.1⁻¹ := by group
              _ = z.1⁻¹ * (z.1 * tH.1) * z.1⁻¹ := by rw [← hzComm]
              _ = tH.1 * z.1⁻¹ := by group
          calc (z.1⁻¹ * ψ1 z) * tH.1 = z.1⁻¹ * (ψ1 z * tH.1) := by group
            _ = z.1⁻¹ * (tH.1 * ψ1 z) := by rw [hψzComm]
            _ = (z.1⁻¹ * tH.1) * ψ1 z := by group
            _ = tH.1 * (z.1⁻¹ * ψ1 z) := by rw [hzInvComm]; group
        have hψzSq : ψ1 z * ψ1 z = 1 := by rw [← map_mul, hzSq, map_one]
        have hz1Sq : z.1 * z.1 = 1 := congrArg Subtype.val hzSq
        have hψzEq : ψ1 z = z.1 := by
          rcases hCentGL _ hdOut hdComm with h0 | h1 | h2
          · calc ψ1 z = z.1 * (z.1⁻¹ * ψ1 z) := by group
              _ = z.1 := by rw [h0, mul_one]
          · exfalso
            have hEq : ψ1 z = z.1 * tH.1 := by calc ψ1 z = z.1 * (z.1⁻¹ * ψ1 z) := by group
              _ = z.1 * tH.1 := by rw [h1]
            have hSq2 : tH.1 * tH.1 = 1 := by
              have := hψzSq; rw [hEq] at this
              calc tH.1 * tH.1 = (z.1 * z.1) * (tH.1 * tH.1) := by rw [hz1Sq, one_mul]
                _ = z.1 * (z.1 * tH.1) * tH.1 := by group
                _ = z.1 * (tH.1 * z.1) * tH.1 := by rw [hzComm]
                _ = (z.1 * tH.1) * (z.1 * tH.1) := by group
                _ = 1 := this
            have hDvd2 : orderOf tH.1 ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using hSq2)
            rw [htOrd] at hDvd2; exact absurd hDvd2 (by decide)
          · exfalso
            have hEq : ψ1 z = z.1 * (tH.1 * tH.1) := by calc ψ1 z = z.1 * (z.1⁻¹ * ψ1 z) := by group
              _ = z.1 * (tH.1 * tH.1) := by rw [h2]
            have ht1 : tH.1 = 1 := by
              have := hψzSq; rw [hEq] at this
              have h4 : (tH.1 * tH.1) * (tH.1 * tH.1) = 1 := by
                calc (tH.1 * tH.1) * (tH.1 * tH.1) = (z.1 * z.1) * ((tH.1 * tH.1) * (tH.1 * tH.1)) := by rw [hz1Sq, one_mul]
                  _ = z.1 * (z.1 * tH.1) * (tH.1 * tH.1 * tH.1) := by group
                  _ = z.1 * (tH.1 * z.1) * (tH.1 * tH.1 * tH.1) := by rw [hzComm]
                  _ = z.1 * tH.1 * (z.1 * tH.1) * (tH.1 * tH.1) := by group
                  _ = z.1 * tH.1 * (tH.1 * z.1) * (tH.1 * tH.1) := by rw [hzComm]
                  _ = (z.1 * (tH.1 * tH.1)) * (z.1 * (tH.1 * tH.1)) := by group
                  _ = 1 := this
              calc tH.1 = (tH.1 * tH.1 * tH.1) * tH.1 := by rw [ht3, one_mul]
                _ = (tH.1 * tH.1) * (tH.1 * tH.1) := by group
                _ = 1 := h4
            rw [ht1, orderOf_one] at htOrd; omega
        have haEq : a = z * (a * a)⁻¹ := by simp only [z]; group
        rw [haEq, map_mul, map_inv, hψzEq, hψa2]; simp [z]
    by_cases hAllComm : ∀ a : H, a.1 * tH.1 = tH.1 * a.1
    · obtain ⟨a, ha⟩ := hNoConj1 1; exact ha (by simpa using hFixCent a (hAllComm a))
    · push Not at hAllComm; rcases hAllComm with ⟨u, huNe⟩
      have huInv : u.1 * tH.1 * u.1⁻¹ = tH.1⁻¹ :=
        (hNorm3 u).resolve_left (fun h => huNe (by calc u.1 * tH.1 = (u.1 * tH.1 * u.1⁻¹) * u.1 := by group
          _ = tH.1 * u.1 := by rw [h]))
      have hψuInv : ψ1 u * tH.1 * (ψ1 u)⁻¹ = tH.1⁻¹ := by
        have := congrArg ψ1 (show u * tH * u⁻¹ = tH⁻¹ from Subtype.ext huInv)
        simpa [map_mul, map_inv, hψ1_t] using this
      have hdOut : (ψ1 u * u.1⁻¹).out = false := by
        change xor (ψ1 u).out u.1.out = false; rw [hψ1_par u]; cases u.1.out <;> rfl
      have hdComm : (ψ1 u * u.1⁻¹) * tH.1 = tH.1 * (ψ1 u * u.1⁻¹) := by
        calc (ψ1 u * u.1⁻¹) * tH.1 = ψ1 u * (u.1⁻¹ * tH.1 * u.1) * u.1⁻¹ := by group
          _ = ψ1 u * tH.1⁻¹ * u.1⁻¹ := by
              congr 2; calc u.1⁻¹ * tH.1 * u.1 = (u.1⁻¹ * tH.1⁻¹ * u.1)⁻¹ := by group
                _ = (u.1⁻¹ * (u.1 * tH.1 * u.1⁻¹) * u.1)⁻¹ := by rw [← huInv]
                _ = tH.1⁻¹ := by group
          _ = (ψ1 u * tH.1 * (ψ1 u)⁻¹)⁻¹ * (ψ1 u * u.1⁻¹) := by group
          _ = tH.1 * (ψ1 u * u.1⁻¹) := by rw [hψuInv, inv_inv]
      -- Pick `x ∈ {1, tH, tH²}` with `x⁻¹ * u * x = ψ1 u`!
      have hExX : ∃ x : gl32Sub, x.1 * tH.1 = tH.1 * x.1 ∧ x.1⁻¹ * u.1 * x.1 = ψ1 u := by
        have huMove : u.1⁻¹ * tH.1 * u.1 = tH.1⁻¹ := by
          calc u.1⁻¹ * tH.1 * u.1 = (u.1⁻¹ * (u.1 * tH.1 * u.1⁻¹) * u.1)⁻¹ := by rw [huInv]; group
            _ = tH.1⁻¹ := by group
        have htInvEq : tH.1⁻¹ = tH.1 * tH.1 := (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using ht3)).symm
        rcases hCentGL _ hdOut hdComm with h0 | h1 | h2
        · refine ⟨1, by simp, ?_⟩
          calc (1 : PGL27)⁻¹ * u.1 * 1 = u.1 := by group
            _ = (ψ1 u * u.1⁻¹) * u.1 := by rw [h0, one_mul]
            _ = ψ1 u := by group
        · refine ⟨⟨tH.1, htOut⟩, rfl, ?_⟩
          have hψu : ψ1 u = tH.1 * u.1 := by calc ψ1 u = (ψ1 u * u.1⁻¹) * u.1 := by group
            _ = tH.1 * u.1 := by rw [h1]
          rw [hψu]
          calc tH.1⁻¹ * u.1 * tH.1 = tH.1⁻¹ * (u.1 * tH.1 * u.1⁻¹) * u.1 := by group
            _ = (tH.1⁻¹ * tH.1⁻¹) * u.1 := by rw [huInv]
            _ = tH.1 * u.1 := by congr 1; rw [htInvEq]; calc (tH.1 * tH.1) * (tH.1 * tH.1) = (tH.1 * tH.1 * tH.1) * tH.1 := by group
                _ = tH.1 := by rw [ht3, one_mul]
        · refine ⟨⟨tH.1 * tH.1, gl32Sub.mul_mem htOut htOut⟩, by change (tH.1 * tH.1) * tH.1 = tH.1 * (tH.1 * tH.1); exact mul_assoc _ _ _, ?_⟩
          have hψu : ψ1 u = (tH.1 * tH.1) * u.1 := by calc ψ1 u = (ψ1 u * u.1⁻¹) * u.1 := by group
            _ = (tH.1 * tH.1) * u.1 := by rw [h2]
          rw [hψu]
          have hLHS : (tH.1 * tH.1)⁻¹ = tH.1 := by rw [← htInvEq, inv_inv]
          calc (tH.1 * tH.1)⁻¹ * u.1 * (tH.1 * tH.1)
              = tH.1 * (u.1 * tH.1 * u.1⁻¹) * (u.1 * tH.1 * u.1⁻¹) * u.1 := by
                rw [hLHS]; group
            _ = tH.1 * tH.1⁻¹ * tH.1⁻¹ * u.1 := by rw [huInv]
            _ = (tH.1 * tH.1) * u.1 := by rw [mul_inv_cancel, one_mul, htInvEq]
      rcases hExX with ⟨x, hxComm, hxu⟩
      obtain ⟨a, ha⟩ := hNoConj1 x; apply ha
      rcases hNorm3 a with haC | haI
      · have haComm : a.1 * tH.1 = tH.1 * a.1 := by
          calc a.1 * tH.1 = (a.1 * tH.1 * a.1⁻¹) * a.1 := by group
            _ = tH.1 * a.1 := by rw [haC]
        have hax : x.1⁻¹ * a.1 * x.1 = a.1 := by
          have hxInT : x.1 = 1 ∨ x.1 = tH.1 ∨ x.1 = tH.1 * tH.1 := hCentGL x.1 x.2 hxComm
          rcases hxInT with hx1 | hx2 | hx3
          · rw [hx1]; group
          · rw [hx2]; calc tH.1⁻¹ * a.1 * tH.1 = tH.1⁻¹ * (tH.1 * a.1) := by rw [← haComm]; group
              _ = a.1 := by group
          · rw [hx3]; calc (tH.1 * tH.1)⁻¹ * a.1 * (tH.1 * tH.1) = tH.1⁻¹ * (tH.1⁻¹ * (a.1 * tH.1)) * tH.1 := by group
              _ = tH.1⁻¹ * (tH.1⁻¹ * (tH.1 * a.1)) * tH.1 := by rw [haComm]
              _ = tH.1⁻¹ * (a.1 * tH.1) := by group
              _ = a.1 := by rw [haComm]; group
        rw [hax]; exact hFixCent a haComm
      · have hauComm : (a.1 * u.1⁻¹) * tH.1 = tH.1 * (a.1 * u.1⁻¹) := by
          calc (a.1 * u.1⁻¹) * tH.1 = a.1 * (u.1⁻¹ * tH.1 * u.1) * u.1⁻¹ := by group
            _ = a.1 * tH.1⁻¹ * u.1⁻¹ := by congr 2; calc u.1⁻¹ * tH.1 * u.1 = (u.1⁻¹ * (u.1 * tH.1 * u.1⁻¹) * u.1)⁻¹ := by rw [huInv]; group
                _ = tH.1⁻¹ := by group
            _ = (a.1 * tH.1 * a.1⁻¹)⁻¹ * (a.1 * u.1⁻¹) := by group
            _ = tH.1 * (a.1 * u.1⁻¹) := by rw [haI, inv_inv]
        have hψau : ψ1 (a * u⁻¹) = a.1 * u.1⁻¹ := hFixCent (a * u⁻¹) hauComm
        have haux : x.1⁻¹ * (a.1 * u.1⁻¹) * x.1 = a.1 * u.1⁻¹ := by
          rcases hCentGL x.1 x.2 hxComm with hx1 | hx2 | hx3
          · rw [hx1]; group
          · rw [hx2]; calc tH.1⁻¹ * (a.1 * u.1⁻¹) * tH.1 = tH.1⁻¹ * (tH.1 * (a.1 * u.1⁻¹)) := by rw [← hauComm]; group
              _ = a.1 * u.1⁻¹ := by group
          · rw [hx3]; calc (tH.1 * tH.1)⁻¹ * (a.1 * u.1⁻¹) * (tH.1 * tH.1)
              = tH.1⁻¹ * (tH.1⁻¹ * ((a.1 * u.1⁻¹) * tH.1)) * tH.1 := by group
              _ = tH.1⁻¹ * (tH.1⁻¹ * (tH.1 * (a.1 * u.1⁻¹))) * tH.1 := by rw [hauComm]
              _ = tH.1⁻¹ * ((a.1 * u.1⁻¹) * tH.1) := by group
              _ = a.1 * u.1⁻¹ := by rw [hauComm]; group
        calc ψ1 a = ψ1 (a * u⁻¹) * ψ1 u := by rw [← map_mul]; simp
          _ = (a.1 * u.1⁻¹) * (x.1⁻¹ * u.1 * x.1) := by rw [hψau, hxu]
          _ = (x.1⁻¹ * (a.1 * u.1⁻¹) * x.1) * (x.1⁻¹ * u.1 * x.1) := by rw [haux]
          _ = x.1⁻¹ * a.1 * x.1 := by group
  · -- Subcase 2b: `¬ H ≤ N_{PGL27}(⟨tH.1⟩)` ⇒ `|M| ∈ {12, 24}` ⇒ `M ≤ pointStab` or `hypStab` ⇒ `psl27_pointStab_case`!
    let M : Subgroup GL32 := (H.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom
    have htInM : tH.1.mat ∈ M := Subgroup.mem_map.mpr ⟨⟨tH.1, htOut⟩, tH.2, rfl⟩
    have hM3 : 3 ∣ Nat.card M := by
      have hD := subgroup_orderOf_dvd_natCard M htInM; rwa [htMatOrd] at hD
    have hMDvdH : Nat.card M ∣ Nat.card H := by
      rw [Subgroup.card_map_of_injective gl32SubEquiv.injective]
      have hEqC : Nat.card (H.comap gl32Sub.subtype) = Nat.card (gl32Sub.comap H.subtype) :=
        Nat.card_congr ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [hEqC]; exact Subgroup.card_subgroup_dvd_card _
    have hM24 : Nat.card M ∣ 24 := by
      have h168 : Nat.card M ∣ 168 := by rw [← card_GL32, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card M
      have hNot7 : ¬ 7 ∣ Nat.card M := fun h7 => h7H (dvd_trans h7 hMDvdH)
      exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.prime_seven.coprime_iff_not_dvd.mpr hNot7).symm (by rwa [show (7 * 24 : ℕ) = 168 by rfl])
    have hN3Gt1 : 1 < Nat.card (Sylow 3 M) := by
      by_contra hLe1; apply hNorm3; intro a
      have hSub : Subsingleton (Sylow 3 M) := Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := M)
      have hScard : Nat.card S = 3 := by
        rw [S.card_eq_multiplicity]
        have hGe : 1 ≤ (Nat.card M).factorization 3 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three Nat.card_pos.ne').mp hM3
        have hLt : (Nat.card M).factorization 3 < 2 := by
          by_contra h2; push Not at h2
          exact absurd (dvd_trans ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Nat.card_pos.ne').mpr h2) hM24) (by decide)
        rw [show (Nat.card M).factorization 3 = 1 by omega, pow_one]
      let tM : M := ⟨tH.1.mat, htInM⟩
      have htMOrd : orderOf tM = 3 := (orderOf_injective M.subtype Subtype.coe_injective tM).symm.trans htMatOrd
      have hSeq : S.toSubgroup = Subgroup.zpowers tM := by
        have hPt : IsPGroup 3 (Subgroup.zpowers tM) :=
          IsPGroup.of_card (G := Subgroup.zpowers tM) (n := 1) (by rw [Nat.card_zpowers, htMOrd, pow_one])
        obtain ⟨S', hS'⟩ := hPt.exists_le_sylow
        have hSS : S' = S := Subsingleton.elim S' S; subst hSS
        exact (Subgroup.eq_of_le_of_card_ge hS' (by rw [Nat.card_zpowers, htMOrd, hScard])).symm
      let yP : PGL27 := a.1 * tH.1 * a.1⁻¹
      have hyOut : yP.out = false := instNormalGL32Sub.conj_mem tH.1 htOut a.1
      let yM : M := ⟨yP.mat, Subgroup.mem_map.mpr ⟨⟨yP, hyOut⟩, H.mul_mem (H.mul_mem a.2 tH.2) (H.inv_mem a.2), rfl⟩⟩
      have hyMOrd : orderOf yM = 3 := (orderOf_injective M.subtype Subtype.coe_injective yM).symm.trans <| by
        have hyPOrd : orderOf yP = 3 := by rw [show yP = MulAut.conj a.1 tH.1 by simp [yP, MulAut.conj_apply], MulEquiv.orderOf_eq]; exact htOrd
        have hEqY : yP = ⟨yP.mat, false⟩ := PGL27.ext rfl hyOut
        exact orderOf_eq_prime
          (by have h3 := hEqY ▸ (hyPOrd ▸ pow_orderOf_eq_one yP); rw [pgl27_pow_gl32] at h3; exact congrArg PGL27.mat h3)
          (fun h1 => by have h1' : yP.mat = 1 := h1; rw [h1'] at hEqY; rw [hEqY, show (⟨1, false⟩ : PGL27) = 1 from rfl, orderOf_one] at hyPOrd; omega)
      have hPy : IsPGroup 3 (Subgroup.zpowers yM) :=
        IsPGroup.of_card (G := Subgroup.zpowers yM) (n := 1) (by rw [Nat.card_zpowers, hyMOrd, pow_one])
      obtain ⟨S', hS'⟩ := hPy.exists_le_sylow
      rcases Subgroup.mem_zpowers_iff.mp (hSeq ▸ (Subsingleton.elim S S') ▸ hS' (Subgroup.mem_zpowers yM)) with ⟨k, hk⟩
      have hMod : tH.1 ^ k = tH.1 ^ (k % 3).toNat :=
        zpow_mod_orderOf (by decide : 0 < 3) (htOrd ▸ pow_orderOf_eq_one tH.1) k
      have hyEq : yP = tH.1 ^ (k % 3).toNat := by
        rw [← hMod, hEqT, pgl27_zpow_gl32]; exact PGL27.ext (by simpa [tM, yM] using (congrArg Subtype.val hk).symm) hyOut
      have hLt3 : (k % 3).toNat < 3 := by omega
      interval_cases hR : (k % 3).toNat
      · rw [pow_zero] at hyEq
        have ht1 : tH.1 = 1 := by calc tH.1 = a.1⁻¹ * yP * a.1 := by simp only [yP]; group
          _ = 1 := by rw [hyEq]; group
        rw [ht1, orderOf_one] at htOrd; omega
      · left; simpa [yP] using hyEq
      · right
        exact hyEq.trans (eq_inv_of_mul_eq_one_left (by simpa [sq, mul_assoc] using ht3))
    obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := M)
    have hScard : Nat.card S = 3 := by
      rw [S.card_eq_multiplicity]
      have hGe : 1 ≤ (Nat.card M).factorization 3 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three Nat.card_pos.ne').mp hM3
      have hLt : (Nat.card M).factorization 3 < 2 := by
        by_contra h2; push Not at h2
        exact absurd (dvd_trans ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Nat.card_pos.ne').mpr h2) hM24) (by decide)
      rw [show (Nat.card M).factorization 3 = 1 by omega, pow_one]
    have hN3DvdIdx : Nat.card (Sylow 3 M) ∣ S.toSubgroup.index := Sylow.card_dvd_index S
    have hLag : 3 * S.toSubgroup.index = Nat.card M := by
      have hL := Subgroup.card_mul_index S.toSubgroup
      rwa [show Nat.card S.toSubgroup = 3 from hScard] at hL
    have hN3Dvd8 : Nat.card (Sylow 3 M) ∣ 8 :=
      dvd_trans hN3DvdIdx (by
        rcases hM24 with ⟨c, hc⟩
        refine ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) ?_⟩
        rw [← mul_assoc, hLag, ← hc])
    have hN3Mod : Nat.card (Sylow 3 M) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 M
    have hN3Eq4 : Nat.card (Sylow 3 M) = 4 := by
      have hLe : Nat.card (Sylow 3 M) ≤ 8 := Nat.le_of_dvd (by decide) hN3Dvd8
      interval_cases hN : Nat.card (Sylow 3 M) <;>
        first | rfl | omega | exact absurd hN3Mod (by decide)
    have hM12or24 : Nat.card M = 12 ∨ Nat.card M = 24 := by
      rcases (hN3Eq4 ▸ hN3DvdIdx) with ⟨k, hk⟩
      have h12k : Nat.card M = 12 * k := by linarith
      have hk2 : k ∣ 2 := by
        rcases hM24 with ⟨c, hc⟩
        refine ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) ?_⟩
        rw [← mul_assoc, ← h12k, ← hc]
      rcases (Nat.dvd_prime Nat.prime_two).mp hk2 with rfl | rfl
      · left; omega
      · right; omega
    rcases gl32_subgroup_div24_le_point_or_hyp M hM24 with ⟨v, hv, hLe⟩ | ⟨v, hv, hLe⟩
    · exact psl27_pointStab_case H ψ hInj hParOut (fun p _ hp Q hQ => hSylow p (card_gl32Sub.symm ▸ hp) Q hQ) hContra v hv hM12or24 hLe
    · -- Hyperplane stabilizer: conjugate `(H, ψ)` by `pglTau = ⟨1, true⟩` to reduce to the point-stabilizer case!
      let τAut : MulAut PGL27 := MulAut.conj pglTau
      have hτOut : ∀ x : PGL27, (τAut x).out = x.out := fun x => by
        change xor (xor true x.out) true = x.out; cases x.out <;> rfl
      have hτGL : ∀ g : GL32, τAut ⟨g, false⟩ = ⟨invTransp g, false⟩ := fun g => by
        apply PGL27.ext <;> simp [τAut, pglTau, MulAut.conj_apply]
      let H' : Subgroup PGL27 := H.map τAut.toMonoidHom
      let eHH' : H ≃* H' :=
        { toFun := fun a => ⟨τAut a.1, Subgroup.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
          invFun := fun b => ⟨τAut.symm b.1, by rcases Subgroup.mem_map.mp b.2 with ⟨x, hx, hxEq⟩; rw [← hxEq]; simpa using hx⟩
          left_inv := fun _ => Subtype.ext (τAut.symm_apply_apply _)
          right_inv := fun _ => Subtype.ext (τAut.apply_symm_apply _)
          map_mul' := fun _ _ => Subtype.ext (map_mul τAut _ _) }
      let ψ' : H' →* PGL27 := τAut.toMonoidHom.comp (ψ.comp eHH'.symm.toMonoidHom)
      have hM'Eq : (H'.comap gl32Sub.subtype).map gl32SubEquiv.toMonoidHom = M.map invTransp.toMonoidHom := by
        ext g; simp only [M, H', Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, gl32SubEquiv,
          MulEquiv.coe_mk, Equiv.coe_fn_mk, Subgroup.coe_subtype]
        constructor
        · rintro ⟨⟨x, hx⟩, ⟨y, hyH, hyEq⟩, rfl⟩
          have hyOut : y.out = false := by rw [← hτOut y, hyEq]; exact hx
          refine ⟨y.mat, ⟨⟨y, hyOut⟩, hyH, rfl⟩, ?_⟩
          have h1 := hτGL y.mat; rw [show (⟨y.mat, false⟩ : PGL27) = y from PGL27.ext rfl hyOut.symm, hyEq] at h1
          exact (congrArg PGL27.mat h1).symm
        · rintro ⟨_, ⟨⟨y, hy⟩, hyH, rfl⟩, rfl⟩
          have hyEq : (⟨y.mat, false⟩ : PGL27) = y := PGL27.ext rfl hy.symm
          refine ⟨⟨⟨invTransp y.mat, false⟩, rfl⟩, ⟨y, hyH, by rw [← hyEq, hτGL]⟩, rfl⟩
      refine psl27_pointStab_case H' ψ' (τAut.injective.comp (hInj.comp eHH'.symm.injective))
        (fun b => by change (τAut (ψ (eHH'.symm b))).out = b.1.out; rw [hτOut, hParOut, ← hτOut]; exact congrArg PGL27.out (τAut.apply_symm_apply b.1))
        (fun p _ hp Q hQ => by
          obtain ⟨x, hx⟩ := hSylow p (card_gl32Sub.symm ▸ hp) (Q.map eHH'.symm.toMonoidHom) (hQ.map eHH'.symm.toMonoidHom)
          refine ⟨⟨τAut x.1, by change (τAut x.1).out = false; exact (hτOut x.1).trans x.2⟩, fun b hb => ?_⟩
          have h1 := hx (eHH'.symm b) (Subgroup.mem_map.mpr ⟨b, hb, rfl⟩)
          change τAut (ψ (eHH'.symm b)) = (τAut x.1)⁻¹ * b.1 * τAut x.1
          rw [h1, map_mul, map_mul, map_inv]; congr 2; exact τAut.apply_symm_apply b.1)
        (fun x => by
          obtain ⟨a, ha⟩ := hContra ⟨τAut.symm x.1, by
            have hS : (τAut.symm x.1).out = x.1.out := by rw [← hτOut (τAut.symm x.1), τAut.apply_symm_apply]
            exact hS.trans x.2⟩
          refine ⟨eHH' a, fun hEq => ha ?_⟩
          change τAut (ψ (eHH'.symm (eHH' a))) = x.1⁻¹ * (τAut a.1) * x.1 at hEq
          rw [eHH'.symm_apply_apply] at hEq
          have h1 := congrArg τAut.symm hEq
          simpa [map_mul, map_inv] using h1)
        v hv (by rw [hM'Eq, Subgroup.card_map_of_injective invTransp.injective]; exact hM12or24) (hM'Eq ▸ hLe)

/-- **Centerless `PSL(2,7) ≅ GL(3, ZMod 2)` Affine-Orbit Dichotomy (`19c-ternary-3arm.md` Theorem 1.1):**
Every subgroup `K ≤ Hol(PSL(2,7)) = EvenPair gl32Sub ≤ PGL(2,7) × PGL(2,7)` acting affinely on
`PSL(2,7)` by `(L, R) • x = L * x * R⁻¹` either fixes a point of `PSL(2,7)` OR has a prime
`p ∈ {2, 3, 7}` dividing every orbit length. -/
theorem psl27_holomorph_orbit_dichotomy (K : Subgroup (EvenPair gl32Sub)) :
    (∃ x : gl32Sub, ∀ k : K, k • x = x) ∨
      (∃ p ∈ ({2, 3, 7} : Finset ℕ),
        ∀ x : gl32Sub, p ∣ Nat.card (MulAction.orbit K x)) := by
  classical
  by_contra hNeither; push Not at hNeither; rcases hNeither with ⟨hNoFix, hNoPrime⟩
  have hPrime168 : ∀ {p : ℕ}, p.Prime → p ∣ 168 → p ∈ ({2, 3, 7} : Finset ℕ) := fun {p} hp h168 => by
    have h237 : p ∣ 2 * (3 * 7) := by
      change p ∣ 8 * 21 at h168
      rcases hp.dvd_mul.mp h168 with h8 | h21
      · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow (n := 3) (by simpa [show (8 : ℕ) = 2 ^ 3 by rfl] using h8)) _
      · exact dvd_mul_of_dvd_right h21 _
    rcases hp.dvd_mul.mp h237 with h2 | h21
    · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | rfl; exact absurd h1 hp.ne_one; simp
    · rcases hp.dvd_mul.mp h21 with h3 | h7
      · rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h1 | rfl; exact absurd h1 hp.ne_one; simp
      · rcases (Nat.dvd_prime Nat.prime_seven).mp h7 with h1 | rfl; exact absurd h1 hp.ne_one; simp
  obtain ⟨H, ψ, hInj, hParity, hSylow, hNotPG, hContra⟩ :=
    evenPair_dichotomy_contra_graph gl32Sub K
      (fun ⟨x, hx⟩ => by obtain ⟨k, hk⟩ := hNoFix x; exact hk (hx k))
      (fun p hp hp168 hAll => by obtain ⟨x, hx⟩ := hNoPrime p (hPrime168 hp (card_gl32Sub ▸ hp168)); exact hx (hAll x))
  have hParOut : ∀ a : H, (ψ a).out = a.1.out := fun a => by
    have hM : xor a.1.out (ψ a).out = false := hParity a
    cases ha : a.1.out <;> cases hb : (ψ a).out <;> simp_all
  by_cases h7H : 7 ∣ Nat.card H
  · exact psl27_case_dvd7 H ψ hInj hParOut hSylow hNotPG hContra h7H
  · exact psl27_case_not_dvd7 H ψ hInj hParOut hSylow hNotPG hContra h7H

/-- **Full-Projection `PSL(2,7)` Collapse (`19c-ternary-3arm.md` Corollary 1.2):**
Every invertible separate-hub 3-arm `PSL(2,7) ≅ GL(3, ZMod 2)` separating twin whose left and right
hub differences project onto `PSL(2,7)` on every arm collapses to a rational cyclic permutation twin
of prime width `p ∈ {2, 3, 7}` AND a dimension-1 character twin over every field containing a
nontrivial `p`-th root of unity (in particular every algebraically closed field of characteristic `0`). -/
theorem fullProjectionPSL27_implies_cyclic_perm_twin {armLen : Fin 3 → ℕ}
    {W K : Type} (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → GL32) (hInt : RespectsIntervals P h)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1)) (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (hSurjU : ∀ a : Fin 3, Function.Surjective (fun u : srcSubgroup P h o => u.1 a))
    (hSurjV : ∀ a : Fin 3, Function.Surjective (fun v : snkSubgroup P h r => v.1 a))
    (ρ : (∀ _ : Fin 3, GL32) →* Equiv.Perm W) (L₀ L₁ : W) (R₀ R₁ : W → K)
    (hSrc : ∀ s ∈ P.srcPrems, ρ (cutElem h s) L₁ = L₀)
    (hSnk : ∀ t ∈ P.snkPrems, ∀ w : W, R₀ (ρ (cutElem h t) w) = R₁ w)
    (hSep : R₀ L₀ ≠ R₁ L₁) :
    ∃ p ∈ ({2, 3, 7} : Finset ℕ),
      TwinLE ℚ (multiArmThetaInc 3 armLen) P.toPremSet p ∧
      (∀ (F : Type) [Field F] (ζ : F), ζ ^ p = 1 → ζ ≠ 1 → TwinLE F (multiArmThetaInc 3 armLen) P.toPremSet 1) ∧
      (∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F], TwinLE F (multiArmThetaInc 3 armLen) P.toPremSet 1) := by
  classical
  have hDisj := threeArm_inv_sep_implies_cosets_disjoint P h o r ho hr ρ L₀ L₁ R₀ R₁ hSrc hSnk hSep
  let toCube : (Fin 3 → GL32) ≃* (GL32 × GL32 × GL32) :=
    ⟨⟨fun f => (f 0, f 1, f 2), fun ⟨a, b, c⟩ => ![a, b, c], fun f => by funext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ => rfl⟩, fun _ _ => rfl⟩
  have hNonAb : ¬ ∀ a b : GL32, a * b = b * a := fun hC => by
    have h1 := congrArg Units.val (hC (gl32Mk !![1, 1, 0; 0, 1, 0; 0, 0, 1] (by decide))
      (gl32Mk !![1, 0, 0; 1, 1, 0; 0, 0, 1] (by decide)))
    revert h1; decide
  have : IsSimpleGroup GL32 := gl32_isSimple
  obtain ⟨BU, hBU⟩ := simple_cube_subdirect_blocks hNonAb ((srcSubgroup P h o).map toCube.toMonoidHom)
    (fun g => by obtain ⟨⟨u, hu⟩, rfl⟩ := hSurjU 0 g; exact ⟨⟨toCube u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩, rfl⟩)
    (fun g => by obtain ⟨⟨u, hu⟩, rfl⟩ := hSurjU 1 g; exact ⟨⟨toCube u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩, rfl⟩)
    (fun g => by obtain ⟨⟨u, hu⟩, rfl⟩ := hSurjU 2 g; exact ⟨⟨toCube u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩, rfl⟩)
  obtain ⟨BV, hBV⟩ := simple_cube_subdirect_blocks hNonAb ((snkSubgroup P h r).map toCube.toMonoidHom)
    (fun g => by obtain ⟨⟨v, hv⟩, rfl⟩ := hSurjV 0 g; exact ⟨⟨toCube v, Subgroup.mem_map.mpr ⟨v, hv, rfl⟩⟩, rfl⟩)
    (fun g => by obtain ⟨⟨v, hv⟩, rfl⟩ := hSurjV 1 g; exact ⟨⟨toCube v, Subgroup.mem_map.mpr ⟨v, hv, rfl⟩⟩, rfl⟩)
    (fun g => by obtain ⟨⟨v, hv⟩, rfl⟩ := hSurjV 2 g; exact ⟨⟨toCube v, Subgroup.mem_map.mpr ⟨v, hv, rfl⟩⟩, rfl⟩)
  let mkLink (o_i o_j : GL32) (α : MulAut GL32) : EvenPair gl32Sub :=
    let y := (gl32_aut_eq_pgl27 α).choose
    ⟨(⟨o_j, false⟩ * y * (⟨o_i, false⟩ : PGL27)⁻¹, y), by
      change (⟨o_j, false⟩ * y * (⟨o_i, false⟩ : PGL27)⁻¹ * y⁻¹).out = false
      have h1 : (⟨o_j, false⟩ : PGL27) * (y * (⟨o_i, false⟩ : PGL27)⁻¹ * y⁻¹) ∈ gl32Sub :=
        gl32Sub.mul_mem rfl (instNormalGL32Sub.conj_mem _ rfl y)
      simp [mul_assoc]⟩
  have hLinkSmul : ∀ (o_i o_j : GL32) (α : MulAut GL32) (x : gl32Sub),
      (mkLink o_i o_j α • x).1 = ⟨o_j * α (o_i⁻¹ * x.1.mat), false⟩ := fun o_i o_j α x => by
    let y := (gl32_aut_eq_pgl27 α).choose
    have hy := (gl32_aut_eq_pgl27 α).choose_spec (o_i⁻¹ * x.1.mat)
    have hxEq : x.1 = ⟨x.1.mat, false⟩ := PGL27.ext rfl x.2
    have hProd : (⟨o_i, false⟩ : PGL27)⁻¹ * x.1 = ⟨o_i⁻¹ * x.1.mat, false⟩ := by
      rw [hxEq]; apply PGL27.ext <;> simp
    change (⟨o_j, false⟩ * y * (⟨o_i, false⟩ : PGL27)⁻¹) * x.1 * y⁻¹ = _
    calc (⟨o_j, false⟩ * y * (⟨o_i, false⟩ : PGL27)⁻¹) * x.1 * y⁻¹
        = ⟨o_j, false⟩ * (y * ((⟨o_i, false⟩ : PGL27)⁻¹ * x.1) * y⁻¹) := by group
      _ = ⟨o_j, false⟩ * ⟨α (o_i⁻¹ * x.1.mat), false⟩ := by rw [hProd, ← hy]
      _ = ⟨o_j * α (o_i⁻¹ * x.1.mat), false⟩ := by apply PGL27.ext <;> simp
  let blockLinks (c0 : Fin 3 → GL32) : SimpleCubeBlocks GL32 → List (Fin 3 × Fin 3 × EvenPair gl32Sub)
    | .all3 α₁ α₂ => [(0, 1, mkLink (c0 0) (c0 1) α₁), (0, 2, mkLink (c0 0) (c0 2) α₂)]
    | .pair01 α => [(0, 1, mkLink (c0 0) (c0 1) α)] | .pair02 α => [(0, 2, mkLink (c0 0) (c0 2) α)]
    | .pair12 α => [(1, 2, mkLink (c0 1) (c0 2) α)] | .discrete => []
  have hMemLinks : ∀ (c0 : Fin 3 → GL32) (B : SimpleCubeBlocks GL32) (x : Fin 3 → gl32Sub),
      (∀ e ∈ blockLinks c0 B, x e.2.1 = e.2.2 • x e.1) ↔
        B.mem ((c0 0)⁻¹ * (x 0).1.mat, (c0 1)⁻¹ * (x 1).1.mat, (c0 2)⁻¹ * (x 2).1.mat) := fun c0 B x => by
    have hEq1 : ∀ i j α, x j = mkLink (c0 i) (c0 j) α • x i ↔ (c0 j)⁻¹ * (x j).1.mat = α ((c0 i)⁻¹ * (x i).1.mat) := fun i j α => by
      rw [Subtype.ext_iff, hLinkSmul, show (x j).1 = ⟨(x j).1.mat, false⟩ from PGL27.ext rfl (x j).2, PGL27.ext_iff]
      simp only [and_true]
      exact ⟨fun h => by rw [h]; group, fun h => by rw [← h]; group⟩
    cases B with
    | all3 α₁ α₂ => simp only [blockLinks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SimpleCubeBlocks.mem, hEq1]
    | pair01 α => simp only [blockLinks, List.mem_singleton, forall_eq, SimpleCubeBlocks.mem, hEq1]
    | pair02 α => simp only [blockLinks, List.mem_singleton, forall_eq, SimpleCubeBlocks.mem, hEq1]
    | pair12 α => simp only [blockLinks, List.mem_singleton, forall_eq, SimpleCubeBlocks.mem, hEq1]
    | discrete => simp [blockLinks, SimpleCubeBlocks.mem]
  let hSub : ∀ a : Fin 3, Fin (armLen a + 1) → gl32Sub := fun a k => ⟨⟨h a k, false⟩, rfl⟩
  let linksU := blockLinks (cutElem h o) BU; let linksV := blockLinks (cutElem h r) BV
  have hMemU : ∀ x : Fin 3 → gl32Sub, (∀ e ∈ linksU, x e.2.1 = e.2.2 • x e.1) ↔
      (fun a => (x a).1.mat) ∈ leftCosetSet (cutElem h o) (srcSubgroup P h o) := fun x => by
    rw [hMemLinks, ← hBU]
    exact ⟨fun hx => by rcases Subgroup.mem_map.mp hx with ⟨u, hu, huEq⟩
                        have hEq : (cutElem h o)⁻¹ * (fun a => (x a).1.mat) = u := toCube.injective huEq.symm
                        change (cutElem h o)⁻¹ * (fun a => (x a).1.mat) ∈ srcSubgroup P h o; rwa [hEq],
           fun hx => Subgroup.mem_map.mpr ⟨(cutElem h o)⁻¹ * (fun a => (x a).1.mat), hx, rfl⟩⟩
  have hMemV : ∀ x : Fin 3 → gl32Sub, (∀ e ∈ linksV, x e.2.1 = e.2.2 • x e.1) ↔
      (fun a => (x a).1.mat) ∈ leftCosetSet (cutElem h r) (snkSubgroup P h r) := fun x => by
    rw [hMemLinks, ← hBV]
    exact ⟨fun hx => by rcases Subgroup.mem_map.mp hx with ⟨v, hv, hvEq⟩
                        have hEq : (cutElem h r)⁻¹ * (fun a => (x a).1.mat) = v := toCube.injective hvEq.symm
                        change (cutElem h r)⁻¹ * (fun a => (x a).1.mat) ∈ snkSubgroup P h r; rwa [hEq],
           fun hx => Subgroup.mem_map.mpr ⟨(cutElem h r)⁻¹ * (fun a => (x a).1.mat), hx, rfl⟩⟩
  have hNoCompat : ¬ ∃ x : Fin 3 → gl32Sub, ∀ e ∈ linksU ++ linksV, x e.2.1 = e.2.2 • x e.1 := fun ⟨x, hx⟩ =>
    Set.disjoint_left.mp hDisj ((hMemU x).mp fun e he => hx e (List.mem_append_left _ he))
      ((hMemV x).mp fun e he => hx e (List.mem_append_right _ he))
  obtain ⟨v, hvNoFix⟩ : ∃ v : Fin 3, ¬ ∃ g : gl32Sub, ∀ k ∈ holSubgroup (linksU ++ linksV) v, k • g = g := by
    by_contra hAll; push Not at hAll
    exact hNoCompat ((links_compatible_iff_forall_hol_fixed (linksU ++ linksV)).mpr hAll)
  let HolV := holSubgroup (linksU ++ linksV) v
  rcases (psl27_holomorph_orbit_dichotomy HolV).resolve_left
      (fun ⟨x, hx⟩ => hvNoFix ⟨x, fun k hk => hx ⟨k, hk⟩⟩) with ⟨p, hpMem, hDiv⟩
  have hpPrime : p.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpMem
    rcases hpMem with rfl | rfl | rfl; exact Nat.prime_two; exact Nat.prime_three; exact Nat.prime_seven
  have : Fact p.Prime := ⟨hpPrime⟩
  have hDivF : ∀ x : gl32Sub, p ∣ Fintype.card (MulAction.orbit HolV x) := fun x => by
    rw [← Nat.card_eq_fintype_card]; exact hDiv x
  obtain ⟨hRat, hChar⟩ := affineHolonomy_primeDivOrbits_implies_cyclicTwin P hSub
    (fun iv hiv => Subtype.ext (PGL27.ext (hInt iv hiv) rfl)) o r ho hr linksU linksV
    (fun s hs => (hMemU _).mpr (cutElem_mem_srcCoset hs))
    (fun t ht => (hMemV _).mpr (cutElem_mem_snkCoset ht)) v p hDivF
  refine ⟨p, hpMem, hRat, hChar, fun F _ _ _ => ?_⟩
  obtain ⟨ζ, hζp, hζne⟩ := exists_primRoot_of_isAlgClosed (K := F) hpPrime
  exact hChar F ζ hζp hζne

end PSL27Dichotomy

end PSL27Dichotomy
end R19
end Causality
