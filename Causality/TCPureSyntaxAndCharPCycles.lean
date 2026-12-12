import Causality.TCCycleDichotomyAndNestedMarkov
import Causality.TCGeneralTNGenInv
import Causality.TCMultiPortNoGoAndTheta122
import Causality.TCTheta222AndFigure8ClosedLobes
import Causality.TCAllDomainGoal2AComplete
import Causality.TCRationalTransportAndFieldAffRelNoGo
import Causality.TCDAGObsAndOneForkGapB

/-!
# Module #136: Characteristic-`p` Cycle Dichotomy, Pure Syntactic `GenInvTNEq` Compilation (`Θ(1,2,2)`, Bounded-Excursion Cycles, Closed-Lobe `C₃ ∨ C₄`, District-Guard Bridge), and All-Characteristic Field-SEM Soundness & Prime-Field Restrictions (`TCPureSyntaxAndCharPCycles`)

Formalizes Round 14a (`14a.md`, `14a-closed-lobe-syntax.md`, `14a-cycle-strip.md`,
`14a-finite-field-guard.md`) with ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms,
and ZERO `Analysis` imports:

## Part 1 — Characteristic-`p` Cycle Dichotomy (`14a.md` §§1–2)
- `trace_frobenius_pow`: in prime characteristic `p`, `(M ^ (p ^ a)).trace = M.trace ^ (p ^ a)`
  for every finite square matrix `M` over `K` (purely algebraic cyclic-necklace orbit proof).
- `cycle_openArc_entailsK_of_pPowerWinding`, `cycle_openArc_not_entailsK_of_no_pPowerWinding`,
  and **`cycle_openArc_entailsK_iff_pPowerWinding`**: over any field `K` of prime characteristic `p`,
  `HyperTNEntailsK K (cycleInc n) (openArcPremSet arcs) ↔ ∃ u : Fin n, ∃ a : ℕ, ArcWalk arcs u u ((p : ℤ) ^ a)`.
- Concrete `C₃` witness: `c3_winding2_entails_char2` and `c3_winding2_not_entails_charNe2`.

## Part 2 — Pure Syntactic `GenInvTNEq` Compilation (`14a.md` §3, `14a-closed-lobe-syntax.md`, `14a-cycle-strip.md`)
- Unified 4-factor chord-inverse 4-swap engine (`fourFactor_chord_genInvTNEq`) and general exact-boundary
  switch compilation (`genInvTNEq_switch_step`).
- `theta122_sliced_genInvTNEq`, `genInvTNEq_of_isSwitchEntailing`, and **`theta122_genInvTNEq_iff_entails`**
  (compiling all 7,553 entailing families on `Θ(1,2,2)` into pure `GenInvTNEq`!).
- General bounded-excursion strip compiler **`cycle_genInvTNEq_of_shortBacktrack`** (`walk.maxDrop < n`),
  short-cycle completeness **`shortCycle_genInvTNEq_iff_entails`** (`n = 3, 4`), closed-lobe substitution
  **`closedLobe_genInvTNEq_of_projected`**, and **`closedLobe34_genInvTNEq_iff_entails`**.
- Graph-level district-guard compilation **`eqOnly_of_guardGenInvTNEq`**, plus corollaries
  **`eqOnly_of_guardTheta122`** and **`eqOnly_of_guardClosedLobe34`**.

## Part 3 — All-Characteristic Field-SEM Soundness & Finite-Field Restrictions (`14a.md` §4 & `14a-finite-field-guard.md`)
- **`EqGeneralTNGenInvDerivable.sound_fieldSEM_allChar`**: integer-polynomial clearing transfers
  all 10 constructors of `EqGeneralTNGenInvDerivable` to regular `FieldCausalModel k G D` over
  **every** field `k` of arbitrary characteristic.
- **`regular_F2_cannot_separate`** and **`regular_F3_binary_cannot_separate`**.
- **`cyclicAnchor_rejection_char2`**, explicit **`𝔽₁₆` ternary bow regular-SEM witness**
  (`f16Bow_regular_separating_twin`), and **`separateHub_charP_lifts_to_rat`**.
-/

set_option autoImplicit false

namespace Causality.TCPureSyntaxAndCharPCycles

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCSyntacticGraphSeparation
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCTwoPortNoGoAndAbelianCompiler
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCRealificationAndAffRel
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCMultiPortNoGoAndTheta122
  hiding theta122Inc
open Causality.TCTheta222AndFigure8ClosedLobes
  hiding theta122Inc

/-! ==========================================================================
## Part 1 — Characteristic-`p` Cycle Dichotomy (`14a.md` §§1–2)
========================================================================== -/

section CharPCycleDichotomy

/-! ### 1a. Frobenius Trace Identity `(M ^ (p ^ a)).trace = M.trace ^ (p ^ a)` -/

private lemma prime_not_dvd_factorial_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ k < p, ¬ p ∣ k.factorial := by
  intro k; induction k with
  | zero =>
    intro _ hd
    rw [Nat.factorial_zero] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by have := hp.two_le; omega)
  | succ k ih =>
    intro hlt hd
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · exact ih (by omega) h2

/-- Freshman's dream `(x + y) ^ p = x ^ p + y ^ p` in any commutative semiring of prime
characteristic `p`. -/
lemma add_pow_prime_char {K : Type*} [CommSemiring K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (x y : K) : (x + y) ^ p = x ^ p + y ^ p := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  rw [add_pow, Finset.sum_range_succ]
  rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, one_mul, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_self, Nat.sub_zero]
  have hmid :
      (∑ k ∈ Finset.range (p - 1),
        x ^ (k + 1) * y ^ ((p - 1) + 1 - (k + 1)) * (((p - 1) + 1).choose (k + 1) : K)) = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    have hklt : k < p - 1 := Finset.mem_range.mp hk
    have hpeq : (p - 1) + 1 = p := by omega
    rw [hpeq]
    have hdvd : p ∣ p.choose (k + 1) := by
      have hfact : p.choose (k + 1) * (k + 1).factorial * (p - (k + 1)).factorial = p.factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      have hp_dvd : p ∣ p.choose (k + 1) * (k + 1).factorial * (p - (k + 1)).factorial := by
        rw [hfact]; exact Nat.dvd_factorial hp.pos (le_refl p)
      have hnot1 : ¬ p ∣ (k + 1).factorial := prime_not_dvd_factorial_of_lt hp (k + 1) (by omega)
      have hnot2 : ¬ p ∣ (p - (k + 1)).factorial := prime_not_dvd_factorial_of_lt hp (p - (k + 1)) (by omega)
      exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hp_dvd).resolve_right hnot2)).resolve_right hnot1
    have hzero : (p.choose (k + 1) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
    rw [hzero, mul_zero]
  rw [hmid, zero_add, add_comm]

/-- Freshman's dream for finite sums in prime characteristic `p`. -/
lemma sum_pow_prime_char {K α : Type*} [CommSemiring K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (s : Finset α) (f : α → K) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_prime_char, ih]

/-- Injectivity of `x ↦ x ^ (p ^ a)` in any field of prime characteristic `p`. -/
lemma pow_prime_pow_injective {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (a : ℕ) {x y : K} (h : x ^ (p ^ a) = y ^ (p ^ a)) : x = y := by
  induction a generalizing x y with
  | zero => simpa using h
  | succ a ih =>
    have hstep : (x ^ (p ^ a)) ^ p = (y ^ (p ^ a)) ^ p := by
      simpa [pow_succ, pow_mul] using h
    have hsub : (x ^ (p ^ a) - y ^ (p ^ a)) ^ p = 0 := by
      have h1 : (x ^ (p ^ a) - y ^ (p ^ a) + y ^ (p ^ a)) ^ p =
          (x ^ (p ^ a) - y ^ (p ^ a)) ^ p + (y ^ (p ^ a)) ^ p :=
        add_pow_prime_char _ _
      rw [sub_add_cancel, hstep] at h1
      linear_combination -h1
    exact ih (sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp hsub))

/-- Path-expansion formula for entries of matrix powers `(M ^ m) a b`. -/
private lemma matrix_pow_apply_eq_sum_paths {K : Type*} [CommSemiring K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) :
    ∀ (m : ℕ) (a b : ι),
      (M ^ m) a b = ∑ f : Fin (m + 1) → ι,
        if f 0 = a ∧ f (Fin.last m) = b then
          ∏ t : Fin m, M (f t.castSucc) (f t.succ)
        else 0 := by
  intro m
  induction m with
  | zero =>
    intro a b
    let e : ι ≃ (Fin 1 → ι) :=
      { toFun := fun x _ => x
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => by fin_cases i; rfl }
    rw [← Equiv.sum_comp e]
    simp only [pow_zero, Matrix.one_apply, e, Equiv.coe_fn_mk, Finset.univ_eq_empty,
      Finset.prod_empty]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, Finset.sum_eq_single a]
      · simp
      · intro x _ hxa; simp [hxa]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [ite_eq_right hab]
      symm; apply Finset.sum_eq_zero; intro x _
      have hne : ¬ (x = a ∧ x = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      simp [hne]
  | succ m ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    let eSnoc : ((Fin (m + 1) → ι) × ι) ≃ (Fin (m + 2) → ι) :=
      { toFun := fun p i => if h : i.val < m + 1 then p.1 ⟨i.val, h⟩ else p.2
        invFun := fun f => (fun j => f j.castSucc, f (Fin.last (m + 1)))
        left_inv := fun ⟨g, x⟩ => Prod.ext
          (funext fun j => by simp only [Fin.val_castSucc, j.2, ↓reduceDIte])
          (by simp)
        right_inv := fun f => funext fun i => by
          by_cases h : i.val < m + 1
          · simp only [h, ↓reduceDIte]; rfl
          · simp only [h, ↓reduceDIte]
            have hi : i = Fin.last (m + 1) := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
            rw [hi] }
    symm
    rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
    have hInner : ∀ g : Fin (m + 1) → ι,
        (∑ x : ι,
          if eSnoc (g, x) 0 = a ∧ eSnoc (g, x) (Fin.last (m + 1)) = b then
            ∏ t : Fin (m + 1), M (eSnoc (g, x) t.castSucc) (eSnoc (g, x) t.succ)
          else 0) =
        if g 0 = a then (∏ t : Fin m, M (g t.castSucc) (g t.succ)) * M (g (Fin.last m)) b else 0 := by
      intro g
      rw [Finset.sum_eq_single b]
      · have h0 : eSnoc (g, b) 0 = g 0 := by simp [eSnoc]
        have hlast : eSnoc (g, b) (Fin.last (m + 1)) = b := by simp [eSnoc]
        have hprod : (∏ t : Fin (m + 1), M (eSnoc (g, b) t.castSucc) (eSnoc (g, b) t.succ)) =
            (∏ t : Fin m, M (g t.castSucc) (g t.succ)) * M (g (Fin.last m)) b := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · apply Finset.prod_congr rfl; intro t _
            have h1 : eSnoc (g, b) t.castSucc.castSucc = g t.castSucc := by
              dsimp only [eSnoc, Equiv.coe_fn_mk]
              have hlt : t.castSucc.castSucc.val < m + 1 := by simp
              rw [dite_eq_left hlt]; rfl
            have h2 : eSnoc (g, b) t.castSucc.succ = g t.succ := by
              dsimp only [eSnoc, Equiv.coe_fn_mk]
              have hlt : t.castSucc.succ.val < m + 1 := by simp
              rw [dite_eq_left hlt]; rfl
            rw [h1, h2]
          · have h1 : eSnoc (g, b) (Fin.last m).castSucc = g (Fin.last m) := by
              dsimp only [eSnoc, Equiv.coe_fn_mk]
              have hlt : (Fin.last m).castSucc.val < m + 1 := by simp
              rw [dite_eq_left hlt]; rfl
            have h2 : eSnoc (g, b) (Fin.last m).succ = b := by
              dsimp only [eSnoc, Equiv.coe_fn_mk]
              have hge : ¬ ((Fin.last m).succ.val < m + 1) := by simp
              rw [dite_eq_right hge]
            rw [h1, h2]
        rw [h0, hlast, hprod]
        by_cases hga : g 0 = a <;> simp [hga]
      · intro x _ hxb
        have hlast : eSnoc (g, x) (Fin.last (m + 1)) = x := by simp [eSnoc]
        rw [hlast]; simp [hxb]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp_rw [hInner]
    have hRHS : (∑ c : ι,
        (∑ g : Fin (m + 1) → ι,
          if g 0 = a ∧ g (Fin.last m) = c then ∏ t : Fin m, M (g t.castSucc) (g t.succ) else 0) * M c b) =
        ∑ g : Fin (m + 1) → ι,
          if g 0 = a then (∏ t : Fin m, M (g t.castSucc) (g t.succ)) * M (g (Fin.last m)) b else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [Finset.sum_eq_single (g (Fin.last m))]
      · by_cases hga : g 0 = a <;> simp [hga]
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hRHS.symm

/-- Trace of `M ^ k` (`k ≥ 1`) equals the sum over all closed `k`-cycles `f : Fin k → ι`. -/
private lemma matrix_pow_trace_eq_sum_cycles {K : Type*} [CommSemiring K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    {k : ℕ} [NeZero k] (hk : 1 ≤ k) :
    (M ^ k).trace = ∑ f : Fin k → ι, ∏ t : Fin k, M (f t) (f (t + 1)) := by
  change (∑ a : ι, (M ^ k) a a) = _
  simp_rw [matrix_pow_apply_eq_sum_paths M k]
  rw [Finset.sum_comm]
  have hCol : ∀ f : Fin (k + 1) → ι,
      (∑ a : ι,
        if f 0 = a ∧ f (Fin.last k) = a then ∏ t : Fin k, M (f t.castSucc) (f t.succ) else 0) =
      if f (Fin.last k) = f 0 then ∏ t : Fin k, M (f t.castSucc) (f t.succ) else 0 := by
    intro f
    rw [Finset.sum_eq_single (f 0)]
    · by_cases h : f (Fin.last k) = f 0 <;> simp [h]
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hCol]
  let eSnoc : ((Fin k → ι) × ι) ≃ (Fin (k + 1) → ι) :=
    { toFun := fun p i => if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2
      invFun := fun f => (fun j => f j.castSucc, f (Fin.last k))
      left_inv := fun ⟨g, x⟩ => Prod.ext
        (funext fun j => by simp only [Fin.val_castSucc, j.2, ↓reduceDIte])
        (by simp)
      right_inv := fun f => funext fun i => by
        by_cases h : i.val < k
        · simp only [h, ↓reduceDIte]; rfl
        · simp only [h, ↓reduceDIte]
          have hi : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
          rw [hi] }
  rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro g _
  rw [Finset.sum_eq_single (g 0)]
  · have h0 : eSnoc (g, g 0) 0 = g 0 := by
      dsimp only [eSnoc, Equiv.coe_fn_mk]
      have hpos : (0 : Fin (k + 1)).val < k := by simp; omega
      rw [dite_eq_left hpos]; rfl
    have hlast : eSnoc (g, g 0) (Fin.last k) = g 0 := by simp [eSnoc]
    rw [h0, hlast, ite_eq_left rfl]
    apply Finset.prod_congr rfl; intro t _
    have h1 : eSnoc (g, g 0) t.castSucc = g t := by
      dsimp only [eSnoc, Equiv.coe_fn_mk]
      have hlt : t.castSucc.val < k := t.2
      rw [dite_eq_left hlt]
      exact congrArg g (Fin.ext rfl)
    have h2 : eSnoc (g, g 0) t.succ = g (t + 1) := by
      dsimp only [eSnoc, Equiv.coe_fn_mk]
      by_cases hlt : t.val + 1 < k
      · have hlt' : t.succ.val < k := hlt
        rw [dite_eq_left hlt']
        congr 1; apply Fin.ext
        simp only [Fin.val_succ, Fin.val_add]
        have h1v : (1 : Fin k).val = 1 := by
          rw [← finNat_one k, finNat_val, Nat.mod_eq_of_lt (by omega)]
        rw [h1v, Nat.mod_eq_of_lt hlt]
      · have hge' : ¬ (t.succ.val < k) := hlt
        rw [dite_eq_right hge']
        have htk : t.val + 1 = k := by have := t.2; omega
        congr 1; apply Fin.ext
        have h1v : (1 : Fin k).val = 1 % k := by rw [← finNat_one k, finNat_val]
        simp only [Fin.val_zero, Fin.val_add, h1v]
        by_cases hk1 : k = 1
        · subst hk1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < k), htk, Nat.mod_self]
    rw [h1, h2]
  · intro x _ hne
    have h0 : eSnoc (g, x) 0 = g 0 := by
      dsimp only [eSnoc, Equiv.coe_fn_mk]
      have hpos : (0 : Fin (k + 1)).val < k := by simp; omega
      rw [dite_eq_left hpos]; rfl
    have hlast : eSnoc (g, x) (Fin.last k) = x := by simp [eSnoc]
    rw [h0, hlast, ite_eq_right hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Frobenius trace identity for a prime exponent `p`: `(M ^ p).trace = M.trace ^ p` in any
commutative semiring of prime characteristic `p` (cyclic-necklace orbit proof). -/
lemma trace_frobenius_prime {K : Type*} [CommSemiring K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) :
    (M ^ p).trace = M.trace ^ p := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [matrix_pow_trace_eq_sum_cycles M hp.one_le]
  let W : (Fin p → ι) → K := fun f => ∏ t : Fin p, M (f t) (f (t + 1))
  let rot : Fin p → (Fin p → ι) → (Fin p → ι) := fun r f t => f (t + r)
  have hrot_add : ∀ r₁ r₂ f, rot r₂ (rot r₁ f) = rot (r₁ + r₂) f := fun r₁ r₂ f => by
    funext t; dsimp only [rot]; congr 1; abel
  have hrot_zero : ∀ f, rot 0 f = f := fun f => by funext t; simp [rot]
  have hW_rot : ∀ r f, W (rot r f) = W f := by
    intro r f; dsimp only [W, rot]
    have hEq : (∏ t : Fin p, M (f (t + r)) (f (t + 1 + r))) =
        ∏ t : Fin p, M (f (t + r)) (f ((t + r) + 1)) := by
      apply Finset.prod_congr rfl; intro t _
      rw [add_right_comm]
    rw [hEq]
    exact Equiv.prod_comp (Equiv.addRight r) (fun u => M (f u) (f (u + 1)))
  let orb : (Fin p → ι) → Finset (Fin p → ι) := fun f => Finset.univ.image (fun r => rot r f)
  have hmem_self : ∀ f, f ∈ orb f := fun f =>
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, hrot_zero f⟩
  have horb_eq : ∀ {f g}, g ∈ orb f → orb g = orb f := by
    intro f g hg
    rcases Finset.mem_image.mp hg with ⟨r, _, rfl⟩
    ext h; simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨r + s, (hrot_add r s f).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨s - r, ?_⟩
      rw [hrot_add, add_sub_cancel]
  let orbits : Finset (Finset (Fin p → ι)) := Finset.univ.image orb
  have hCover : orbits.biUnion id = Finset.univ := by
    ext f; simp only [orbits, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      id_eq, iff_true]
    exact ⟨orb f, ⟨f, rfl⟩, hmem_self f⟩
  have hDisj : Set.PairwiseDisjoint (orbits : Set (Finset (Fin p → ι))) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨f₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨f₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg1 hg2
    exact hne ((horb_eq hg1).symm.trans (horb_eq hg2))
  -- Non-constant necklaces have orbit size `p`, so their orbit sum vanishes in char `p`!
  have hNonConst_zero : ∀ f : Fin p → ι, (¬ ∃ i : ι, f = fun _ => i) →
      (∑ g ∈ orb f, W g) = 0 := by
    intro f hnc
    have hinj : Function.Injective (fun r : Fin p => rot r f) := by
      intro r₁ r₂ hEq
      by_contra hne
      set d : Fin p := r₁ - r₂
      have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
      have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd0 (Fin.ext h))
      have hnotdvd : ¬ p ∣ d.val := Nat.not_dvd_of_pos_of_lt hd_pos d.2
      have hper : ∀ t : Fin p, f (t + d) = f t := by
        intro t
        have ht := congrFun hEq (t - r₂)
        dsimp only [rot] at ht
        have h1 : t - r₂ + r₁ = t + d := by dsimp only [d]; abel
        have h2 : t - r₂ + r₂ = t := sub_add_cancel t r₂
        rwa [h1, h2] at ht
      have hmul_per : ∀ (m : ℕ) (t : Fin p), f (t + finNat p (m * d.val)) = f t := by
        intro m; induction m with
        | zero => intro t; simp
        | succ m ihm =>
          intro t
          have hstep : finNat p ((m + 1) * d.val) = finNat p (m * d.val) + d := by
            rw [Nat.add_mul, one_mul, finNat_add, finNat_val_eq]
          rw [hstep, ← add_assoc, hper, ihm]
      -- `m ↦ finNat p (m.val * d.val)` is injective on `Fin p`, hence surjective!
      have hgInj : Function.Injective (fun m : Fin p => finNat p (m.val * d.val)) := by
        intro m₁ m₂ hm
        have hmod : (m₁.val * d.val) % p = (m₂.val * d.val) % p := congrArg Fin.val hm
        wlog hle : m₁.val ≤ m₂.val generalizing m₁ m₂
        · exact (this hm.symm hmod.symm (by omega)).symm
        have hdvd : p ∣ (m₂.val - m₁.val) * d.val := by
          refine ⟨(m₂.val * d.val) / p - (m₁.val * d.val) / p, ?_⟩
          have h1 := Nat.div_add_mod (m₁.val * d.val) p
          have h2 := Nat.div_add_mod (m₂.val * d.val) p
          have hle' : m₁.val * d.val ≤ m₂.val * d.val := Nat.mul_le_mul_right d.val hle
          have hqle : (m₁.val * d.val) / p ≤ (m₂.val * d.val) / p := Nat.div_le_div_right hle'
          rw [Nat.sub_mul, Nat.mul_sub]
          omega
        have hdvd1 : p ∣ (m₂.val - m₁.val) := (hp.dvd_mul.mp hdvd).resolve_right hnotdvd
        have hsub0 : m₂.val - m₁.val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd1 (by have := m₂.2; omega)
        exact Fin.ext (by omega)
      have hgSurj : Function.Surjective (fun m : Fin p => finNat p (m.val * d.val)) :=
        Finite.injective_iff_surjective.mp hgInj
      apply hnc
      refine ⟨f 0, funext fun t => ?_⟩
      rcases hgSurj t with ⟨m, rfl⟩
      simpa using hmul_per m.val 0
    have hWconst : ∀ g ∈ orb f, W g = W f := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨r, _, rfl⟩; exact hW_rot r f
    calc (∑ g ∈ orb f, W g)
        = ∑ _g ∈ orb f, W f := Finset.sum_congr rfl hWconst
      _ = (orb f).card • W f := Finset.sum_const _
      _ = p • W f := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ = (p : K) * W f := nsmul_eq_mul p (W f)
      _ = 0 := by rw [CharP.cast_eq_zero K p, zero_mul]
  -- Constant necklaces `{fun _ => i}` have orbit `{fun _ => i}` and weight `(M i i) ^ p`!
  have hConstOrb : ∀ i : ι, orb (fun _ => i) = {fun _ => i} := by
    intro i; ext g; simp [orb, rot, eq_comm]
  have hSumOrbits : (∑ f : Fin p → ι, W f) = ∑ i : ι, (M i i) ^ p := by
    rw [← hCover, Finset.sum_biUnion hDisj]
    let constOrbs : Finset (Finset (Fin p → ι)) := Finset.univ.image (fun i : ι => orb (fun _ => i))
    have hSub : constOrbs ⊆ orbits := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
      exact Finset.mem_image.mpr ⟨fun _ => i, Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_subset hSub]
    · rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro i _
        dsimp only [id]
        rw [hConstOrb i, Finset.sum_singleton]
        dsimp only [W]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro i₁ _ i₂ _ hEq
        dsimp only at hEq
        rw [hConstOrb i₁, hConstOrb i₂, Finset.singleton_inj] at hEq
        exact congrFun hEq 0
    · intro C hC hNotConst
      rcases Finset.mem_image.mp hC with ⟨f, _, rfl⟩
      apply hNonConst_zero f
      rintro ⟨i, rfl⟩
      exact hNotConst (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  change (∑ f : Fin p → ι, W f) = M.trace ^ p
  rw [hSumOrbits, Matrix.trace, sum_pow_prime_char]
  rfl

/-- **HEADLINE THEOREM 1A (`trace_frobenius_pow`):**
In any field `K` of prime characteristic `p`, `(M ^ (p ^ a)).trace = M.trace ^ (p ^ a)`
for every finite square matrix `M` and every `a : ℕ`. -/
theorem trace_frobenius_pow {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (a : ℕ) :
    (M ^ (p ^ a)).trace = M.trace ^ (p ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, pow_mul, trace_frobenius_prime, ih]

/-- Link between `basisTraceK (Pi.basisFun K α)` and `Matrix.trace` of the coordinate matrix. -/
private lemma basisTraceK_pow_frobenius {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → K) →ₗ[K] (α → K)) (a : ℕ) :
    basisTraceK (Pi.basisFun K α) (f ^ (p ^ a)) =
      (basisTraceK (Pi.basisFun K α) f) ^ (p ^ a) := by
  let M : Matrix α α K := Matrix.of fun y x => f (Pi.single x 1) y
  have hMatPow : ∀ (k : ℕ) (x y : α), (M ^ k) y x = (f ^ k) (Pi.single x 1) y := by
    intro k; induction k with
    | zero =>
      intro x y
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    | succ k ih =>
      intro x y
      rw [pow_succ', Matrix.mul_apply]
      have hVec : (f ^ k) (Pi.single x 1) = ∑ z : α, ((f ^ k) (Pi.single x 1) z) • Pi.single z (1 : K) := by
        funext u
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hStep : (f ^ (k + 1)) (Pi.single x 1) y =
          ∑ z : α, ((f ^ k) (Pi.single x 1) z) * f (Pi.single z 1) y := by
        rw [pow_succ']
        change f ((f ^ k) (Pi.single x 1)) y = _
        conv_lhs => rw [hVec]
        rw [map_sum, Finset.sum_apply]
        apply Finset.sum_congr rfl; intro z _
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hStep]
      apply Finset.sum_congr rfl; intro z _
      rw [ih x z]; dsimp only [M, Matrix.of_apply]; ring
  have hTrPow : ∀ k : ℕ, basisTraceK (Pi.basisFun K α) (f ^ k) = (M ^ k).trace := by
    intro k
    unfold basisTraceK Matrix.trace Matrix.diag
    apply Finset.sum_congr rfl; intro x _
    simp only [Pi.basisFun_repr, Pi.basisFun_apply]
    exact (hMatPow k x x).symm
  rw [hTrPow (p ^ a), trace_frobenius_pow M a, ← pow_one M, ← hTrPow 1, pow_one]

/-! ### 1b. Field-Generic Cycle Monodromy & Sufficiency (`cycle_openArc_entailsK_of_pPowerWinding`) -/

/-- Dependent fiber transport along `h : a = b` from `D b` to `D a`. -/
private def eqRecDom {L : Type} (D : L → Type) {a b : L} (h : a = b) (v : D b) : D a :=
  h.symm ▸ v

/-- Field-generic transport `Dom a → K ≃ₗ[K] Dom b → K` along `a = b`. -/
private def domEquivK {K : Type} [Field K] {L : ℕ} {Dom : Fin L → Type} {a b : Fin L} (h : a = b) :
    (Dom a → K) ≃ₗ[K] (Dom b → K) :=
  h ▸ LinearEquiv.refl K (Dom a → K)

private lemma domEquivK_rfl {K : Type} [Field K] {L : ℕ} {Dom : Fin L → Type} {a : Fin L}
    (v : Dom a → K) : domEquivK (K := K) (Dom := Dom) (rfl : a = a) v = v := rfl

private lemma domEquivK_trans {K : Type} [Field K] {L : ℕ} {Dom : Fin L → Type} {a b c : Fin L}
    (h₁ : a = b) (h₂ : b = c) (v : Dom a → K) :
    domEquivK (K := K) (Dom := Dom) h₂ (domEquivK h₁ v) = domEquivK (h₁.trans h₂) v := by
  subst h₁; subst h₂; rfl

private lemma domEquivK_apply {K : Type} [Field K] {L : ℕ} {Dom : Fin L → Type} {a b : Fin L}
    (h : a = b) (f : Dom a → K) (y : Dom b) :
    domEquivK h f y = f (eqRecDom Dom h y) := by
  subst h; rfl

private lemma eqRecDom_transK {L : Type} (D : L → Type) {a b c : L}
    (h₁ : a = b) (h₂ : b = c) (v : D c) :
    eqRecDom D h₁ (eqRecDom D h₂ v) = eqRecDom D (h₁.trans h₂) v := by
  subst h₁; subst h₂; rfl

/-- Field-generic site linear operator `M_i : (Dom i → K) →ₗ[K] (Dom (i + 1) → K)`. -/
private noncomputable def siteMapK {K : Type} [Field K] {L : ℕ} [NeZero L] (_hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (i : Fin L) :
    (Dom i → K) →ₗ[K] (Dom (i + 1) → K) where
  toFun v y := ∑ x : Dom i, T i (fun l =>
    if h : l.val = i then eqRecDom Dom h x
    else eqRecDom Dom (by
      have hm : l.val = i ∨ l.val = i + 1 := by simpa [cycleInc] using l.2
      exact hm.resolve_left h) y) * v x
  map_add' v₁ v₂ := by
    funext y; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring

/-- Field-generic `k`-step arc operator starting at `u`. -/
private noncomputable def arcMapK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) :
    (u : Fin L) → (k : ℕ) → (Dom u → K) →ₗ[K] (Dom (u + finNat L k) → K)
  | u, 0 => (domEquivK (K := K) (Dom := Dom) (by simp : u = u + finNat L 0)).toLinearMap
  | u, k + 1 =>
    let step := siteMapK hL T (u + finNat L k)
    let castEq := domEquivK (K := K) (Dom := Dom)
      (by rw [finNat_add, finNat_one, add_assoc] : u + finNat L k + 1 = u + finNat L (k + 1))
    castEq.toLinearMap.comp (step.comp (arcMapK hL T u k))

/-- Field-generic monodromy operator at leg `u : Fin L`. -/
private noncomputable def monodromyK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) :
    (Dom u → K) →ₗ[K] (Dom u → K) :=
  (domEquivK (K := K) (Dom := Dom) (by simp : u + finNat L L = u)).toLinearMap.comp
    (arcMapK hL T u L)

private lemma siteMapK_domEquiv {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) {a b : Fin L} (hab : a = b) (w : Dom a → K) :
    siteMapK hL T b (domEquivK hab w) = domEquivK (congrArg (· + 1) hab) (siteMapK hL T a w) := by
  subst hab; rfl

private lemma arcMapK_domEquiv {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) {a b : Fin L} (hab : a = b) (k : ℕ)
    (w : Dom a → K) :
    arcMapK hL T b k (domEquivK hab w) =
      domEquivK (congrArg (· + finNat L k) hab) (arcMapK hL T a k w) := by
  subst hab; rfl

private lemma monodromyK_pow_domEquiv {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) {a b : Fin L} (hab : a = b) (m : ℕ)
    (w : Dom a → K) :
    ((monodromyK hL T b) ^ m) (domEquivK hab w) = domEquivK hab (((monodromyK hL T a) ^ m) w) := by
  subst hab; rfl

private lemma arcMapK_congr_len {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (v : Dom u → K) :
    arcMapK hL T u k₁ v =
      domEquivK (K := K) (Dom := Dom) (congrArg (fun k => u + finNat L k) hk.symm)
        (arcMapK hL T u k₂ v) := by
  subst hk; rfl

private lemma arcMapK_add {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) (k₁ k₂ : ℕ) (v : Dom u → K) :
    arcMapK hL T u (k₁ + k₂) v =
      domEquivK (by rw [finNat_add, add_assoc] : (u + finNat L k₁) + finNat L k₂ = u + finNat L (k₁ + k₂))
        (arcMapK hL T (u + finNat L k₁) k₂ (arcMapK hL T u k₁ v)) := by
  induction k₂ with
  | zero =>
    dsimp only [arcMapK]
    simp only [LinearEquiv.coe_toLinearMap]
    rw [domEquivK_trans]; simp [domEquivK_rfl]
  | succ k₂ ih =>
    change arcMapK hL T u ((k₁ + k₂) + 1) v = _
    dsimp only [arcMapK]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [ih, siteMapK_domEquiv, domEquivK_trans, domEquivK_trans]

private lemma siteMapK_comp_monodromyK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) (v : Dom u → K) :
    siteMapK hL T u (monodromyK hL T u v) = monodromyK hL T (u + 1) (siteMapK hL T u v) := by
  have hL1 : L + 1 = 1 + L := by omega
  have h1 : ∀ (a : Fin L) (w : Dom a → K),
      arcMapK hL T a 1 w = domEquivK (congrArg (a + ·) (finNat_one L).symm) (siteMapK hL T a w) := by
    intro a w
    dsimp only [arcMapK]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [siteMapK_domEquiv, domEquivK_trans]
  have hA := arcMapK_add hL T u L 1 v
  have hB := arcMapK_add hL T u 1 L v
  have hAB : arcMapK hL T u (L + 1) v =
      domEquivK (congrArg (fun k => u + finNat L k) hL1.symm)
        (arcMapK hL T u (1 + L) v) := arcMapK_congr_len hL T u hL1 v
  have hLHS : arcMapK hL T u (L + 1) v =
      domEquivK (by simp [finNat_add] : u + 1 = u + finNat L (L + 1))
        (siteMapK hL T u (monodromyK hL T u v)) := by
    rw [hA, h1, domEquivK_trans]
    unfold monodromyK; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [siteMapK_domEquiv, domEquivK_trans]
  have hRHS : domEquivK (congrArg (fun k => u + finNat L k) hL1.symm)
        (arcMapK hL T u (1 + L) v) =
      domEquivK (by simp [finNat_add] : u + 1 = u + finNat L (L + 1))
        (monodromyK hL T (u + 1) (siteMapK hL T u v)) := by
    rw [hB, h1, arcMapK_domEquiv, domEquivK_trans, domEquivK_trans]
    unfold monodromyK; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [domEquivK_trans]
  rw [hLHS, hRHS] at hAB
  exact (domEquivK _).injective hAB

private lemma evalSubTNK_openArc_eq_arcMapK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    (a : OpenArc L) (x₀ : Dom a.start) (y₀ : Dom a.arcEnd) :
    arcMapK hL T a.start a.len (Pi.single x₀ 1) y₀ =
      evalSubTNK (cycleInc L) T a.arcFactors a.arcBoundary (fun l =>
        if h : l.val = a.start then h ▸ x₀
        else (by
          have hm : l.val = a.start ∨ l.val = a.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
          exact hm.resolve_left h) ▸ y₀) := by
  rcases a with ⟨u, len, hpos, hlt⟩
  revert y₀
  induction len with
  | zero => omega
  | succ m ih =>
    intro y₀
    by_cases hm0 : m = 0
    · subst hm0
      have hfac : (OpenArc.mk u 1 hpos hlt).arcFactors = {u} := by
        ext e; simp [OpenArc.arcFactors]
      have hbd : (OpenArc.mk u 1 hpos hlt).arcBoundary = {u, u + 1} := by
        simp [OpenArc.arcBoundary, OpenArc.arcEnd]
      have hWempty : (OpenArc.mk u 1 hpos hlt).arcFactors.biUnion (cycleInc L) \ (OpenArc.mk u 1 hpos hlt).arcBoundary = ∅ := by
        rw [hfac, hbd]; ext l; simp [cycleInc]
      unfold evalSubTNK
      let w₀ : LegAssign Dom ((OpenArc.mk u 1 hpos hlt).arcFactors.biUnion (cycleInc L) \ (OpenArc.mk u 1 hpos hlt).arcBoundary) :=
        fun l => absurd (by rw [← hWempty]; exact l.2) (Finset.notMem_empty _)
      rw [Finset.sum_eq_single w₀]
      · dsimp only [arcMapK, siteMapK]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [OpenArc.arcEnd] at y₀
        rw [domEquivK_apply]
        have hStepU : ∀ (v : Fin L) (hv : v = u),
            (∑ x : Dom v,
              T v (fun l =>
                if h : l.val = v then eqRecDom Dom h x
                else eqRecDom Dom (by
                  have hm : l.val = v ∨ l.val = v + 1 := by simpa [cycleInc] using l.2
                  exact hm.resolve_left h) (eqRecDom Dom (by rw [hv] : v + 1 = u + 1) (eqRecDom Dom (by simp [OpenArc.arcEnd] : u + 1 = (OpenArc.mk u 1 hpos hlt).arcEnd) y₀))) *
              (domEquivK (K := K) (Dom := Dom) hv.symm (Pi.single x₀ 1) x)) =
            T u (fun l => if h : l.val = u then eqRecDom Dom h x₀
              else eqRecDom Dom (by
                have hm : l.val = u ∨ l.val = u + 1 := by simpa [cycleInc] using l.2
                exact hm.resolve_left h) (eqRecDom Dom (by simp [OpenArc.arcEnd] : u + 1 = (OpenArc.mk u 1 hpos hlt).arcEnd) y₀)) := by
          intro v hv; subst hv
          simp only [domEquivK_rfl, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          apply congrArg (T v); funext l
          by_cases hl : l.val = v
          · simp only [hl, ↓reduceDIte]
          · simp only [hl, ↓reduceDIte, eqRecDom_transK]
        have hsum : (∑ x : Dom (u + finNat L 0),
            T (u + finNat L 0) (fun l =>
              if h : l.val = u + finNat L 0 then eqRecDom Dom h x
              else eqRecDom Dom (by
                have hm : l.val = u + finNat L 0 ∨ l.val = u + finNat L 0 + 1 := by simpa [cycleInc] using l.2
                exact hm.resolve_left h) (eqRecDom Dom (by rw [finNat_zero, finNat_one, add_zero] : u + finNat L 0 + 1 = u + finNat L 1) y₀)) *
              (domEquivK (K := K) (Dom := Dom) (by simp : u = u + finNat L 0) (Pi.single x₀ 1) x)) =
            T u (fun l => if h : l.val = u then eqRecDom Dom h x₀
              else eqRecDom Dom (by
                have hm : l.val = u ∨ l.val = u + 1 := by simpa [cycleInc] using l.2
                exact hm.resolve_left h) (eqRecDom Dom (by simp [OpenArc.arcEnd] : u + 1 = (OpenArc.mk u 1 hpos hlt).arcEnd) y₀)) := by
          rw [← hStepU (u + finNat L 0) (by simp)]
          apply Finset.sum_congr rfl; intro x _
          refine congrArg (· * _) (congrArg (T _) (funext fun l => ?_))
          by_cases hl : l.val = u + finNat L 0
          · simp only [hl, ↓reduceDIte]
          · simp only [hl, ↓reduceDIte]
            have hEqRec23 : ∀ {a b c₁ c₂ d : Fin L}
                (h1 : a = b) (h2 : b = d) (h3 : a = c₁) (h4 : c₁ = c₂) (h5 : c₂ = d) (v : Dom d),
                eqRecDom Dom h1 (eqRecDom Dom h2 v) =
                  eqRecDom Dom h3 (eqRecDom Dom h4 (eqRecDom Dom h5 v)) := by
              intro a b c₁ c₂ d h1 h2 h3 h4 h5 v; subst h1; subst h2; subst h3; subst h4; rfl
            exact hEqRec23 _ _ _ _ _ y₀
        have huMem : u ∈ (OpenArc.mk u 1 hpos hlt).arcFactors := by rw [hfac]; exact Finset.mem_singleton_self u
        rw [Finset.prod_eq_single (⟨u, huMem⟩ : ↥(OpenArc.mk u 1 hpos hlt).arcFactors)]
        · convert hsum using 1
          congr 1; funext l
          have hlmem : l.val ∈ (OpenArc.mk u 1 hpos hlt).arcBoundary := by
            rw [hbd]; simpa [cycleInc] using l.2
          simp only [hlmem, ↓reduceDIte]
          by_cases hl : l.val = u
          · rcases l with ⟨lv, hlv⟩; dsimp only at hl ⊢; subst hl; simp [eqRecDom]
          · rcases l with ⟨lv, hlv⟩; dsimp only at hl ⊢
            have hm : lv = u ∨ lv = u + 1 := by simpa [cycleInc] using hlv
            have h1 : lv = u + 1 := hm.resolve_left hl
            subst h1; simp [hl, eqRecDom]; rfl
        · intro e _ hne'; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hfac ▸ e.2))) hne'
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hne'; exfalso; apply hne'; funext l
        exact absurd (by rw [← hWempty]; exact l.2) (Finset.notMem_empty _)
      · intro h; exact absurd (Finset.mem_univ w₀) h
    · have hm_pos : 1 ≤ m := by omega
      have hm_lt : m < L := by omega
      let aPrev : OpenArc L := ⟨u, m, hm_pos, hm_lt⟩
      let aCur : OpenArc L := ⟨u, m + 1, hpos, hlt⟩
      let eLast : Fin L := u + (finNat L m)
      have heLastEnd : eLast + 1 = aCur.arcEnd := by
        simp [eLast, aCur, OpenArc.arcEnd, finNat_add, finNat_one, add_assoc]
      have hLHS : arcMapK hL T u (m + 1) (Pi.single x₀ 1) y₀ =
          ∑ z : Dom eLast,
            T eLast (fun l =>
              if h : l.val = eLast then eqRecDom Dom h z
              else eqRecDom Dom ((by
                have hm : l.val = eLast ∨ l.val = eLast + 1 := by simpa [cycleInc] using l.2
                exact (hm.resolve_left h).trans heLastEnd)) y₀) *
            arcMapK hL T u m (Pi.single x₀ 1) z := by
        dsimp only [arcMapK, siteMapK]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [OpenArc.arcEnd] at y₀
        rw [domEquivK_apply]
        apply Finset.sum_congr rfl; intro z _
        congr 1; apply congrArg (T eLast); funext l
        by_cases hl : l.val = eLast
        · simp [hl, eLast]
        · simp only [hl, ↓reduceDIte, eLast, eqRecDom_transK]
      rw [hLHS]
      have hIH : ∀ z : Dom eLast, arcMapK hL T u m (Pi.single x₀ 1) z =
          evalSubTNK (cycleInc L) T aPrev.arcFactors aPrev.arcBoundary (fun l =>
            if h : l.val = aPrev.start then h ▸ x₀
            else (by
              have hm : l.val = aPrev.start ∨ l.val = aPrev.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
              exact hm.resolve_left h) ▸ z) := fun z => ih hm_pos hm_lt x₀ z
      simp_rw [hIH]
      have hFacSplit : aCur.arcFactors = insert eLast aPrev.arcFactors := by
        ext e; simp [aCur, aPrev, OpenArc.arcFactors, Finset.range_add_one, eLast]
      have heLast_notMem : eLast ∉ aPrev.arcFactors := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨t, ht, hteq⟩
        have htlt : t < m := Finset.mem_range.mp ht
        have hv := congrArg Fin.val (add_left_cancel hteq)
        simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans htlt hm_lt),
          Nat.mod_eq_of_lt hm_lt] at hv
        omega
      have heLast_ne_u : eLast ≠ u := aPrev.start_ne_end.symm
      have heLast_ne_end : eLast ≠ aCur.arcEnd := by
        intro h
        have hv := congrArg Fin.val (add_left_cancel (show u + finNat L m = u + finNat L (m + 1) from h))
        simp only [finNat_val, Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hlt] at hv
        omega
      have hu_ne_end : u ≠ aCur.arcEnd := aCur.start_ne_end
      have hIntSplit : (aCur.arcFactors.biUnion (cycleInc L)) \ aCur.arcBoundary =
          insert eLast ((aPrev.arcFactors.biUnion (cycleInc L)) \ aPrev.arcBoundary) := by
        ext l
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
          OpenArc.arcBoundary, OpenArc.arcFactors, Finset.mem_singleton, not_or]
        have hMemU : ∀ (k : ℕ), 1 ≤ k → k < L → ∀ l : Fin L,
            (∃ e ∈ (Finset.range k).image (fun t => u + (finNat L t)), l ∈ cycleInc L e) ↔
            ∃ t < k + 1, u + (finNat L t) = l := by
          intro k _ _ l
          constructor
          · rintro ⟨e, he, hle⟩
            rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
            have htlt : t < k := Finset.mem_range.mp ht
            rcases (by simpa [cycleInc] using hle : l = u + (finNat L t) ∨ l = u + (finNat L t) + 1) with rfl | rfl
            · exact ⟨t, by omega, rfl⟩
            · exact ⟨t + 1, by omega, by rw [finNat_add, finNat_one, add_assoc]⟩
          · rintro ⟨t, ht, rfl⟩
            by_cases ht0 : t = 0
            · subst ht0
              refine ⟨u, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩, by simp [cycleInc]⟩
            · refine ⟨u + (finNat L (t - 1)),
                Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
              have h1 : u + (finNat L (t - 1)) + 1 = u + (finNat L t) := by
                rw [add_assoc, ← finNat_one L, ← finNat_add, show t - 1 + 1 = t by omega]
              simp [cycleInc, h1]
        dsimp only [aCur, aPrev]
        rw [hMemU (m + 1) hpos hlt l, hMemU m hm_pos hm_lt l]
        change ((∃ t < m + 1 + 1, u + finNat L t = l) ∧ ¬l = u ∧ ¬l = aCur.arcEnd) ↔
            l = eLast ∨ (∃ t < m + 1, u + finNat L t = l) ∧ ¬l = u ∧ ¬l = eLast
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hnu, hne⟩
          by_cases htm : t = m
          · subst htm; exact Or.inl rfl
          · right
            have ht_ne_end : t ≠ m + 1 := fun h => by subst h; exact hne rfl
            refine ⟨⟨t, by omega, rfl⟩, hnu, fun heq => htm ?_⟩
            have hv := congrArg Fin.val (add_left_cancel heq)
            simp only [finNat_val, Nat.mod_eq_of_lt (by omega : t < L),
              Nat.mod_eq_of_lt hm_lt] at hv
            exact hv
        · rintro (rfl | ⟨⟨t, ht, rfl⟩, hnu, hne⟩)
          · exact ⟨⟨m, by omega, rfl⟩, heLast_ne_u, heLast_ne_end⟩
          · refine ⟨⟨t, by omega, rfl⟩, hnu, fun heq => ?_⟩
            have hv := congrArg Fin.val (add_left_cancel (show u + finNat L t = u + finNat L (m + 1) from heq))
            simp only [finNat_val, Nat.mod_eq_of_lt (by omega : t < L),
              Nat.mod_eq_of_lt hlt] at hv
            omega
      have heLast_notMem_int : eLast ∉ (aPrev.arcFactors.biUnion (cycleInc L)) \ aPrev.arcBoundary := by
        intro h; exact (Finset.mem_sdiff.mp h).2 (by simp [aPrev, OpenArc.arcBoundary, OpenArc.arcEnd, eLast])
      symm; unfold evalSubTNK
      let Wcur := (aCur.arcFactors.biUnion (cycleInc L)) \ aCur.arcBoundary
      let Wprev := (aPrev.arcFactors.biUnion (cycleInc L)) \ aPrev.arcBoundary
      let eW : (Dom eLast × LegAssign Dom Wprev) ≃ LegAssign Dom Wcur :=
        { toFun := fun p l =>
            if h : l.val = eLast then eqRecDom Dom h p.1
            else p.2 ⟨l.val, by
              have hm : l.val ∈ insert eLast Wprev := by rw [← hIntSplit]; exact l.2
              exact (Finset.mem_insert.mp hm).resolve_left h⟩
          invFun := fun w =>
            (w ⟨eLast, by dsimp only [Wcur]; rw [hIntSplit]; exact Finset.mem_insert_self eLast Wprev⟩,
             fun l => w ⟨l.val, by dsimp only [Wcur]; rw [hIntSplit]; exact Finset.mem_insert_of_mem l.2⟩)
          left_inv := fun ⟨z, wp⟩ => by
            ext
            · simp [eqRecDom]
            · rename_i l
              have hne : l.val ≠ eLast := fun h => heLast_notMem_int (h ▸ l.2)
              simp [hne]
          right_inv := fun w => by
            funext l
            by_cases h : l.val = eLast
            · rcases l with ⟨lv, hlv⟩; dsimp only at h; subst h; simp [eqRecDom]
            · simp [h] }
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro wp _
      have heIn : (⟨eLast, by rw [hFacSplit]; exact Finset.mem_insert_self eLast aPrev.arcFactors⟩ : ↥aCur.arcFactors) ∈
          Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ heIn]
      congr 1
      · apply congrArg (T eLast); funext l
        rcases l with ⟨lv, hlv⟩
        by_cases hl : lv = eLast
        · subst hl
          have hnB : eLast ∉ aCur.arcBoundary := by
            simp [aCur, OpenArc.arcBoundary, heLast_ne_u, heLast_ne_end]
          change (if h : eLast ∈ aCur.arcBoundary then _ else _) = _
          simp [hnB, eW, eqRecDom]
        · have hm : lv = eLast ∨ lv = eLast + 1 := by simpa [cycleInc] using hlv
          have hlEnd : lv = aCur.arcEnd := (hm.resolve_left hl).trans heLastEnd
          have hB : lv ∈ aCur.arcBoundary := by simp [OpenArc.arcBoundary, hlEnd]
          have hnu : lv ≠ u := by rw [hlEnd]; exact hu_ne_end.symm
          change (if h : lv ∈ aCur.arcBoundary then _ else _) = _
          simp only [hB, ↓reduceDIte, hnu, hl]
          subst hlEnd; rfl
      · refine Finset.prod_bij
          (fun e he => ⟨e.val, by
            have hm : e.val ∈ insert eLast aPrev.arcFactors := by rw [← hFacSplit]; exact e.2
            exact (Finset.mem_insert.mp hm).resolve_left (fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h))⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun e _ => ⟨⟨e.val, by rw [hFacSplit]; exact Finset.mem_insert_of_mem e.2⟩,
            Finset.mem_erase.mpr ⟨fun h => heLast_notMem ((Subtype.mk.inj h) ▸ e.2), Finset.mem_univ _⟩,
            rfl⟩)
          (fun e he => by
            apply congrArg (T e.val); funext l
            rcases l with ⟨lv, hlv⟩
            have hePrev : e.val ∈ aPrev.arcFactors :=
              (Finset.mem_insert.mp (by rw [← hFacSplit]; exact e.2)).resolve_left
                (fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h))
            have hneEnd : lv ≠ aCur.arcEnd := by
              intro hlEnd
              rcases Finset.mem_image.mp hePrev with ⟨t, ht, hteq⟩
              have htlt : t < m := Finset.mem_range.mp ht
              have hcl : lv = e.val ∨ lv = e.val + 1 := by simpa [cycleInc] using hlv
              rcases hcl with h1 | h2
              · have hv := congrArg Fin.val
                  (add_left_cancel (show u + finNat L t = u + finNat L (m + 1) from hteq.trans (h1.symm.trans hlEnd)))
                simp only [finNat_val, Nat.mod_eq_of_lt (by omega : t < L),
                  Nat.mod_eq_of_lt hlt] at hv
                omega
              · have hstep : u + finNat L (t + 1) = (u + finNat L t) + 1 := by
                  rw [finNat_add, finNat_one, add_assoc]
                have hv := congrArg Fin.val
                  (add_left_cancel (show u + finNat L (t + 1) = u + finNat L (m + 1) by rw [hstep, hteq, ← h2, hlEnd]))
                simp only [finNat_val, Nat.mod_eq_of_lt (by omega : t + 1 < L),
                  Nat.mod_eq_of_lt hlt] at hv
                omega
            change (if h : lv ∈ aCur.arcBoundary then _ else _) = (if h : lv ∈ aPrev.arcBoundary then _ else _)
            by_cases hlu : lv = u
            · rcases hlu with rfl
              have hB1 : lv ∈ aCur.arcBoundary := by simp [OpenArc.arcBoundary, aCur]
              have hB2 : lv ∈ aPrev.arcBoundary := by simp [OpenArc.arcBoundary, aPrev]
              simp only [hB1, hB2, ↓reduceDIte]
              have hS1 : lv = aCur.start := rfl
              have hS2 : aCur.start = aPrev.start := rfl
              simp only [hS1, hS2, ↓reduceDIte]; rfl
            · by_cases hle : lv = eLast
              · rcases hle with rfl
                have hnB1 : eLast ∉ aCur.arcBoundary := by simp [OpenArc.arcBoundary, aCur, hlu, hneEnd]
                have hB2 : eLast ∈ aPrev.arcBoundary := by
                  simp [aPrev, OpenArc.arcBoundary, OpenArc.arcEnd, eLast]
                simp only [hnB1, hB2, ↓reduceDIte]
                have hneS : eLast ≠ aPrev.start := hlu
                simp only [hneS, ↓reduceDIte, eW, Equiv.coe_fn_mk, eqRecDom]; rfl
              · have hnB1 : lv ∉ aCur.arcBoundary := by simp [OpenArc.arcBoundary, aCur, hlu, hneEnd]
                have hnB2 : lv ∉ aPrev.arcBoundary := by
                  simp [aPrev, OpenArc.arcBoundary, OpenArc.arcEnd, hlu, hle, eLast]
                simp [hnB1, hnB2, hle, eW])

private lemma evalFullTNK_cycle_eq_basisTraceK_monodromyK {K : Type} [Field K]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) :
    evalFullTNK (cycleInc L) T ∅ emptyLegAssign =
      basisTraceK (Pi.basisFun K (Dom u)) (monodromyK hL T u) := by
  have hLm1_pos : 1 ≤ L - 1 := by omega
  have hLm1_lt : L - 1 < L := by omega
  let aLast : OpenArc L := ⟨u, L - 1, hLm1_pos, hLm1_lt⟩
  let eLast : Fin L := u + (finNat L (L - 1))
  have heLast1 : eLast + 1 = u := by
    have hL0 : finNat L L = 0 := finNat_self L
    calc eLast + 1 = u + finNat L (L - 1 + 1) := by simp [eLast, finNat_add, finNat_one, add_assoc]
      _ = u + finNat L L := by rw [show L - 1 + 1 = L by omega]
      _ = u := by rw [hL0, add_zero]
  have hTrace : basisTraceK (Pi.basisFun K (Dom u)) (monodromyK hL T u) =
      ∑ x : Dom u, ∑ z : Dom eLast,
        T eLast (fun l =>
          if h : l.val = eLast then eqRecDom Dom h z
          else eqRecDom Dom ((by
            have hm : l.val = eLast ∨ l.val = eLast + 1 := by simpa [cycleInc] using l.2
            exact (hm.resolve_left h).trans heLast1)) x) *
        arcMapK hL T u (L - 1) (Pi.single x 1) z := by
    unfold basisTraceK
    apply Finset.sum_congr rfl; intro x _
    simp only [Pi.basisFun_repr, Pi.basisFun_apply]
    unfold monodromyK
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hLsucc : L = (L - 1) + 1 := by omega
    have h1 := arcMapK_congr_len hL T u hLsucc (Pi.single x 1)
    rw [h1, domEquivK_apply, domEquivK_apply]
    dsimp only [arcMapK, siteMapK]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [domEquivK_apply]
    apply Finset.sum_congr rfl; intro z _
    congr 1; apply congrArg (T eLast); funext l
    by_cases hl : l.val = eLast
    · simp [hl, eLast]
    · simp only [hl, ↓reduceDIte, eLast, eqRecDom_transK]
  rw [hTrace]
  have hSubL : ∀ (x : Dom u) (z : Dom eLast), arcMapK hL T u (L - 1) (Pi.single x 1) z =
      evalSubTNK (cycleInc L) T aLast.arcFactors aLast.arcBoundary (fun l =>
        if h : l.val = aLast.start then h ▸ x
        else (by
          have hm : l.val = aLast.start ∨ l.val = aLast.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
          exact hm.resolve_left h) ▸ z) := fun x z => evalSubTNK_openArc_eq_arcMapK hL T aLast x z
  simp_rw [hSubL]
  have hFacFull : (Finset.univ : Finset (Fin L)) = insert eLast aLast.arcFactors := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, true_iff, aLast, OpenArc.arcFactors, Finset.mem_image,
      Finset.mem_range, eLast]
    by_cases h : e = u + (finNat L (L - 1))
    · exact Or.inl h
    · right
      let t := (e - u).val
      have htlt : t < L := (e - u).2
      have hne : t ≠ L - 1 := by
        intro ht; apply h
        have : (e - u : Fin L) = finNat L (L - 1) := by ext; simp [t, ht, Nat.mod_eq_of_lt hLm1_lt]
        rw [← this]; abel
      refine ⟨t, by omega, ?_⟩
      have : finNat L t = e - u := by ext; simp [t]
      rw [this]; abel
  have heLast_notMem : eLast ∉ aLast.arcFactors := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, hteq⟩
    have htlt : t < L - 1 := Finset.mem_range.mp ht
    have hv := congrArg Fin.val (add_left_cancel hteq)
    simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans htlt hLm1_lt), Nat.mod_eq_of_lt hLm1_lt] at hv
    omega
  have hLegsFull : (Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅ = Finset.univ := by
    ext l; simp only [Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨l, by simp [cycleInc]⟩
  have hWLast : (aLast.arcFactors.biUnion (cycleInc L)) \ aLast.arcBoundary =
      Finset.univ \ {u, eLast} := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, aLast, OpenArc.arcBoundary,
      OpenArc.arcEnd, eLast, Finset.mem_biUnion]
    constructor
    · exact fun h => h.2
    · intro hnB
      refine ⟨?_, hnB⟩
      by_cases hlu : l = u
      · exact absurd (by simp [hlu]) hnB
      · let t := (l - u).val
        have htlt : t < L := (l - u).2
        have htm : t ≠ L - 1 := by
          intro hm; apply hnB
          have : l - u = finNat L (L - 1) := by ext; simp [t, hm, Nat.mod_eq_of_lt hLm1_lt]
          have hle : l = u + finNat L (L - 1) := by rw [← this]; abel
          simp [hle]
        refine ⟨l, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by dsimp; omega), ?_⟩, by simp [cycleInc]⟩
        have : finNat L t = l - u := by ext; simp [t]
        rw [this]; abel
  have hu_ne_eLast : u ≠ eLast := aLast.start_ne_end
  unfold evalFullTNK evalSubTNK
  let Wfull := (Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅
  let Wlast := (aLast.arcFactors.biUnion (cycleInc L)) \ aLast.arcBoundary
  let eW : (Dom u × Dom eLast × LegAssign Dom Wlast) ≃ LegAssign Dom Wfull :=
    { toFun := fun p l =>
        if h1 : l.val = u then eqRecDom Dom h1 p.1
        else if h2 : l.val = eLast then eqRecDom Dom h2 p.2.1
        else p.2.2 ⟨l.val, by dsimp only [Wlast]; rw [hWLast]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩⟩
      invFun := fun w =>
        (w ⟨u, by dsimp only [Wfull]; rw [hLegsFull]; exact Finset.mem_univ u⟩,
         w ⟨eLast, by dsimp only [Wfull]; rw [hLegsFull]; exact Finset.mem_univ eLast⟩,
         fun l => w ⟨l.val, by dsimp only [Wfull]; rw [hLegsFull]; exact Finset.mem_univ l.val⟩)
      left_inv := fun ⟨x, z, wl⟩ => by
        ext
        · simp [eqRecDom]
        · simp [hu_ne_eLast.symm, eqRecDom]
        · rename_i l
          have hmem : l.val ∈ Finset.univ \ {u, eLast} := by rw [← hWLast]; exact l.2
          have h1 : l.val ≠ u := fun h => by have := (Finset.mem_sdiff.mp hmem).2; simp [h] at this
          have h2 : l.val ≠ eLast := fun h => by have := (Finset.mem_sdiff.mp hmem).2; simp [h] at this
          simp [h1, h2]
      right_inv := fun w => by
        funext l
        by_cases h1 : l.val = u
        · rcases l with ⟨lv, hlv⟩; dsimp only at h1; subst h1; simp [eqRecDom]
        · by_cases h2 : l.val = eLast
          · rcases l with ⟨lv, hlv⟩; dsimp only at h2; subst h2; simp [h1, eqRecDom]
          · simp [h1, h2] }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro wl _
  have heIn : (⟨eLast, Finset.mem_univ eLast⟩ : ↥(Finset.univ : Finset (Fin L))) ∈ Finset.univ :=
    Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ heIn]
  congr 1
  · apply congrArg (T eLast); funext l
    rcases l with ⟨lv, hlv⟩
    simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
    by_cases h2 : lv = eLast
    · subst h2; simp [hu_ne_eLast.symm, eqRecDom]
    · have hm : lv = eLast ∨ lv = eLast + 1 := by simpa [cycleInc] using hlv
      have h1 : lv = u := (hm.resolve_left h2).trans heLast1
      subst h1; simp [h2, eqRecDom]
  · refine Finset.prod_bij
      (fun e he => ⟨e.val, (Finset.mem_insert.mp (by rw [← hFacFull]; exact e.2)).resolve_left
        (fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h))⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun e _ => ⟨⟨e.val, Finset.mem_univ e.val⟩,
        Finset.mem_erase.mpr ⟨fun h => heLast_notMem ((Subtype.mk.inj h) ▸ e.2), Finset.mem_univ _⟩,
        rfl⟩)
      (fun e _ => by
        apply congrArg (T e.val); funext l
        rcases l with ⟨lv, hlv⟩
        simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
        by_cases h1 : lv = u
        · rcases h1 with rfl
          have hB : lv ∈ aLast.arcBoundary := by simp [aLast, OpenArc.arcBoundary]
          simp only [hB, ↓reduceDIte]
          have hS : lv = aLast.start := rfl
          simp only [hS, ↓reduceDIte, eqRecDom]; rfl
        · by_cases h2 : lv = eLast
          · rcases h2 with rfl
            have hB : eLast ∈ aLast.arcBoundary := by
              simp [aLast, OpenArc.arcBoundary, OpenArc.arcEnd, eLast]
            simp only [h1, hB, ↓reduceDIte]
            have hneS : eLast ≠ aLast.start := h1
            simp only [hneS, ↓reduceDIte, eqRecDom]; rfl
          · have hnB : lv ∉ aLast.arcBoundary := by
              simp [aLast, OpenArc.arcBoundary, OpenArc.arcEnd, h1, h2, eLast]
            simp [h1, h2, hnB])

private lemma isCompl_proj_addK' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U N : Submodule K V} (hUN : IsCompl U N) (x : V) :
    (U.projectionOnto N hUN x).val + (N.projectionOnto U hUN.symm x).val = x := by
  have hx : x ∈ U ⊔ N := by rw [hUN.codisjoint.eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, n, hn, rfl⟩
  rw [map_add, map_add, Submodule.projectionOnto_apply_left hUN ⟨u, hu⟩,
    Submodule.projectionOnto_apply_right hUN ⟨n, hn⟩,
    Submodule.projectionOnto_apply_right hUN.symm ⟨u, hu⟩,
    Submodule.projectionOnto_apply_left hUN.symm ⟨n, hn⟩]
  simp

private lemma end_pow_succ_applyK' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (m : ℕ) (x : V) : (f ^ (m + 1)) x = f ((f ^ m) x) := by
  rw [pow_succ']; rfl

private lemma end_pow_succ_apply_rightK' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (m : ℕ) (x : V) : (f ^ (m + 1)) x = (f ^ m) (f x) := by
  rw [pow_succ]; rfl

/-- Helper 1 for `cycle_openArc_monodromyPow_trace_eq`: site/arc commutation with monodromy powers
and Fitting range/kernel preservation + bijectivity on the stable Fitting block. -/
private lemma cycle_fitting_arc_structK
    (K : Type) [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    {N : ℕ} (hNpos : 1 ≤ N) (hNge : ∀ i : Fin L, Module.finrank K (Dom i → K) ≤ N) :
    (∀ (m k : ℕ) (i : Fin L) (v : Dom i → K),
      arcMapK hL T i k (((monodromyK hL T i) ^ m) v) =
        ((monodromyK hL T (i + (finNat L k))) ^ m) (arcMapK hL T i k v)) ∧
    (∀ i : Fin L,
      (∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), monodromyK hL T i v ∈ LinearMap.range ((monodromyK hL T i) ^ N)) ∧
      (∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), monodromyK hL T i v = 0 → v = 0) ∧
      (∀ y ∈ LinearMap.range ((monodromyK hL T i) ^ N), ∃ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), monodromyK hL T i v = y)) ∧
    (∀ (i : Fin L) (k : ℕ), k ≤ L →
      (∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N),
        arcMapK hL T i k v ∈ LinearMap.range ((monodromyK hL T (i + (finNat L k))) ^ N)) ∧
      (∀ v ∈ LinearMap.ker ((monodromyK hL T i) ^ N),
        arcMapK hL T i k v ∈ LinearMap.ker ((monodromyK hL T (i + (finNat L k))) ^ N)) ∧
      (∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), arcMapK hL T i k v = 0 → v = 0) ∧
      (∀ y ∈ LinearMap.range ((monodromyK hL T (i + (finNat L k))) ^ N),
        ∃ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), arcMapK hL T i k v = y)) := by
  classical
  have hSitePow : ∀ (m : ℕ) (i : Fin L) (v : Dom i → K),
      siteMapK hL T i (((monodromyK hL T i) ^ m) v) = ((monodromyK hL T (i + 1)) ^ m) (siteMapK hL T i v) := by
    intro m; induction m with
    | zero => intro i v; rfl
    | succ m ih =>
      intro i v
      rw [end_pow_succ_applyK', end_pow_succ_applyK', siteMapK_comp_monodromyK, ih]
  have hArcPow : ∀ (m k : ℕ) (i : Fin L) (v : Dom i → K),
      arcMapK hL T i k (((monodromyK hL T i) ^ m) v) =
        ((monodromyK hL T (i + (finNat L k))) ^ m) (arcMapK hL T i k v) := by
    intro m k; induction k with
    | zero =>
      intro i v
      dsimp only [arcMapK]; simp only [LinearEquiv.coe_toLinearMap]
      exact (monodromyK_pow_domEquiv hL T (by simp : i = i + finNat L 0) m v).symm
    | succ k ih =>
      intro i v
      dsimp only [arcMapK]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [ih i v, hSitePow m (i + (finNat L k))]
      exact (monodromyK_pow_domEquiv hL T
        (by rw [finNat_add, finNat_one, add_assoc] : i + finNat L k + 1 = i + finNat L (k + 1)) m _).symm
  have hMonoBij : ∀ i : Fin L,
      (∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), monodromyK hL T i v ∈ LinearMap.range ((monodromyK hL T i) ^ N)) ∧
      (∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), monodromyK hL T i v = 0 → v = 0) ∧
      (∀ y ∈ LinearMap.range ((monodromyK hL T i) ^ N), ∃ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), monodromyK hL T i v = y) := by
    intro i
    have hF := fitting_isComplK (monodromyK hL T i) (hNge i)
    have hinv : ∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N),
        monodromyK hL T i v ∈ LinearMap.range ((monodromyK hL T i) ^ N) := by
      rintro _ ⟨x, rfl⟩; refine ⟨monodromyK hL T i x, ?_⟩
      rw [← end_pow_succ_applyK', ← end_pow_succ_apply_rightK']
    have hinj : ∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), monodromyK hL T i v = 0 → v = 0 := by
      intro v hv h0
      have hvN : v ∈ LinearMap.ker ((monodromyK hL T i) ^ N) := by
        rw [LinearMap.mem_ker, show N = (N - 1) + 1 by omega, end_pow_succ_apply_rightK', h0, map_zero]
      exact Submodule.disjoint_def.mp hF.disjoint v hv hvN
    have hsurj : ∀ y ∈ LinearMap.range ((monodromyK hL T i) ^ N),
        ∃ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), monodromyK hL T i v = y := by
      let fR := (monodromyK hL T i).restrict (fun v hv => hinv v hv)
      have hfRinj : Function.Injective fR := by
        rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0
        exact Subtype.ext (hinj v hv (congrArg Subtype.val h0))
      intro y hy
      rcases (LinearMap.injective_iff_surjective.mp hfRinj) ⟨y, hy⟩ with ⟨⟨v, hv⟩, heq⟩
      exact ⟨v, hv, congrArg Subtype.val heq⟩
    exact ⟨hinv, hinj, hsurj⟩
  have hArcStruct : ∀ (i : Fin L) (k : ℕ), k ≤ L →
      (∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N),
        arcMapK hL T i k v ∈ LinearMap.range ((monodromyK hL T (i + (finNat L k))) ^ N)) ∧
      (∀ v ∈ LinearMap.ker ((monodromyK hL T i) ^ N),
        arcMapK hL T i k v ∈ LinearMap.ker ((monodromyK hL T (i + (finNat L k))) ^ N)) ∧
      (∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), arcMapK hL T i k v = 0 → v = 0) ∧
      (∀ y ∈ LinearMap.range ((monodromyK hL T (i + (finNat L k))) ^ N),
        ∃ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), arcMapK hL T i k v = y) := by
    intro i k hkL
    have hR : ∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N),
        arcMapK hL T i k v ∈ LinearMap.range ((monodromyK hL T (i + (finNat L k))) ^ N) := by
      rintro _ ⟨x, rfl⟩; exact ⟨arcMapK hL T i k x, (hArcPow N k i x).symm⟩
    have hK : ∀ v ∈ LinearMap.ker ((monodromyK hL T i) ^ N),
        arcMapK hL T i k v ∈ LinearMap.ker ((monodromyK hL T (i + (finNat L k))) ^ N) := by
      intro v hv; rw [LinearMap.mem_ker] at hv ⊢
      rw [← hArcPow N k i v, hv, map_zero]
    have hInj : ∀ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), arcMapK hL T i k v = 0 → v = 0 := by
      intro v hv h0
      have hcomp := arcMapK_add hL T i k (L - k) v
      rw [h0, map_zero, map_zero] at hcomp
      have hadd : k + (L - k) = L := by omega
      have hmono0 : monodromyK hL T i v = 0 := by
        unfold monodromyK; simp only [LinearMap.comp_apply]
        have hEq : arcMapK hL T i L v = 0 := by
          rw [arcMapK_congr_len hL T i hadd.symm v, hcomp, map_zero]
        rw [hEq, map_zero]
      exact (hMonoBij i).2.1 v hv hmono0
    have hSurj : ∀ y ∈ LinearMap.range ((monodromyK hL T (i + (finNat L k))) ^ N),
        ∃ v ∈ LinearMap.range ((monodromyK hL T i) ^ N), arcMapK hL T i k v = y := by
      intro y hy
      rcases (hMonoBij (i + (finNat L k))).2.2 y hy with ⟨w', hw', hmw'⟩
      have hcomp := arcMapK_add hL T (i + (finNat L k)) (L - k) k w'
      have hadd : (L - k) + k = L := by omega
      have hEqI : (i + finNat L k) + finNat L (L - k) = i := by
        rw [add_assoc, ← finNat_add, show k + (L - k) = L by omega, finNat_self, add_zero]
      let eI : (Dom ((i + (finNat L k)) + (finNat L (L - k))) → K) ≃ₗ[K] (Dom i → K) :=
        domEquivK (K := K) (Dom := Dom) hEqI
      let v : Dom i → K := eI (arcMapK hL T (i + (finNat L k)) (L - k) w')
      have hvR : v ∈ LinearMap.range ((monodromyK hL T i) ^ N) := by
        rcases hw' with ⟨x, rfl⟩
        refine ⟨eI (arcMapK hL T (i + (finNat L k)) (L - k) x), ?_⟩
        dsimp only [v, eI]
        rw [monodromyK_pow_domEquiv hL T hEqI N, ← hArcPow N (L - k)]
      refine ⟨v, hvR, ?_⟩
      have hLHS : arcMapK hL T i k v = monodromyK hL T (i + (finNat L k)) w' := by
        dsimp only [v, eI]
        rw [arcMapK_domEquiv hL T hEqI k]
        unfold monodromyK; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hL' := arcMapK_congr_len hL T (i + (finNat L k)) hadd.symm w'
        rw [hL', hcomp, domEquivK_trans, domEquivK_trans]
      rw [hLHS, hmw']
    exact ⟨hR, hK, hInj, hSurj⟩
  exact ⟨hArcPow, hMonoBij, hArcStruct⟩

/-- Helper 2 for `cycle_openArc_monodromyPow_trace_eq`: nilpotency-depth telescope proving
`im(M_A^N) ∩ ker(M_B^N) = ⊥` at any basepoint `u₀` carrying a positive-winding closed walk. -/
private lemma cycle_cross_range_ker_disjointK
    (K : Type) [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (arcs : Finset (OpenArc L)) {u₀ : Fin L} {w : ℕ} (hw : 1 ≤ w)
    (hWalk₀ : ArcWalk arcs u₀ u₀ (w : ℤ))
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (TA TB : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    (hEqAB : ∀ a ∈ arcs, arcMapK hL TA a.start a.len = arcMapK hL TB a.start a.len)
    {N : ℕ} (hNpos : 1 ≤ N) (hNge : ∀ i : Fin L, Module.finrank K (Dom i → K) ≤ N) :
    LinearMap.range ((monodromyK hL TA u₀) ^ N) ⊓ LinearMap.ker ((monodromyK hL TB u₀) ^ N) = ⊥ := by
  classical
  have hStructA := (cycle_fitting_arc_structK K hL TA hNpos hNge).2.2
  have hStructB := (cycle_fitting_arc_structK K hL TB hNpos hNge).2.2
  have hKillsNL : ∀ (i : Fin L) (x : Dom i → K),
      x ∈ LinearMap.ker ((monodromyK hL TB i) ^ N) → arcMapK hL TB i (N * L) x = 0 := by
    intro i x hx
    have hpow : ∀ m : ℕ, ∀ (y : Dom i → K),
        arcMapK hL TB i (m * L) y =
          domEquivK (K := K) (Dom := Dom) (by simp [finNat_mul_self] : i = i + finNat L (m * L))
            (((monodromyK hL TB i) ^ m) y) := by
      intro m; induction m with
      | zero =>
        intro y
        rw [arcMapK_congr_len hL TB i (zero_mul L) y]
        dsimp only [arcMapK]
        simp only [LinearEquiv.coe_toLinearMap, pow_zero, one_apply_eq_self]
        rw [domEquivK_trans]
      | succ m ihm =>
        intro y
        have h1 : (m + 1) * L = m * L + L := by ring
        rw [arcMapK_congr_len hL TB i h1 y, arcMapK_add, ihm, arcMapK_domEquiv, end_pow_succ_applyK']
        unfold monodromyK; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [domEquivK_trans, domEquivK_trans, domEquivK_trans]
    rw [hpow N x, LinearMap.mem_ker.mp hx, map_zero]
  have hStepK : ∀ (a : OpenArc L), a ∈ arcs →
      (∀ x ∈ LinearMap.range ((monodromyK hL TA a.start) ^ N) ⊓ LinearMap.ker ((monodromyK hL TB a.start) ^ N),
        let y := arcMapK hL TA a.start a.len x
        y ∈ LinearMap.range ((monodromyK hL TA a.arcEnd) ^ N) ⊓ LinearMap.ker ((monodromyK hL TB a.arcEnd) ^ N) ∧
        (x ≠ 0 → y ≠ 0) ∧
        (∀ r : ℕ, arcMapK hL TB a.arcEnd r y = 0 ↔ arcMapK hL TB a.start (a.len + r) x = 0)) ∧
      (∀ y ∈ LinearMap.range ((monodromyK hL TA a.arcEnd) ^ N) ⊓ LinearMap.ker ((monodromyK hL TB a.arcEnd) ^ N),
        ∃ x ∈ LinearMap.range ((monodromyK hL TA a.start) ^ N) ⊓ LinearMap.ker ((monodromyK hL TB a.start) ^ N),
          arcMapK hL TA a.start a.len x = y) := by
    intro a ha
    have hlen := le_of_lt a.hlen_lt
    have hSA := hStructA a.start a.len hlen
    have hSB := hStructB a.start a.len hlen
    have hEq := hEqAB a ha
    constructor
    · intro x hx
      refine ⟨⟨hSA.1 x hx.1, by rw [hEq]; exact hSB.2.1 x hx.2⟩,
        fun hnz h0 => hnz (hSA.2.2.1 x hx.1 h0), fun r => ?_⟩
      rw [arcMapK_add hL TB a.start a.len r x, ← hEq]
      exact ⟨fun h => by rw [h, map_zero],
        fun h => (domEquivK (K := K) (Dom := Dom) (by rw [finNat_add, add_assoc] :
          (a.start + finNat L a.len) + finNat L r = a.start + finNat L (a.len + r))).injective (by simpa using h)⟩
    · intro y hy
      rcases hSA.2.2.2 y hy.1 with ⟨x, hxR, hxy⟩
      have hFB := fitting_isComplK (monodromyK hL TB a.start) (hNge a.start)
      let πI := (LinearMap.range ((monodromyK hL TB a.start) ^ N)).projectionOnto
        (LinearMap.ker ((monodromyK hL TB a.start) ^ N)) hFB
      let πK := (LinearMap.ker ((monodromyK hL TB a.start) ^ N)).projectionOnto
        (LinearMap.range ((monodromyK hL TB a.start) ^ N)) hFB.symm
      have hxDec : x = (πI x).val + (πK x).val := (isCompl_proj_addK' hFB x).symm
      have hIm0 : arcMapK hL TB a.start a.len (πI x).val = 0 := by
        have h1 := hSB.1 _ (πI x).2
        have h2 := hSB.2.1 _ (πK x).2
        have hsum : arcMapK hL TB a.start a.len (πI x).val + arcMapK hL TB a.start a.len (πK x).val = y := by
          rw [← map_add, ← hxDec, ← hEq, hxy]
        have hInKer : arcMapK hL TB a.start a.len (πI x).val ∈
            LinearMap.ker ((monodromyK hL TB a.arcEnd) ^ N) := by
          dsimp only [OpenArc.arcEnd] at hy h2 ⊢
          rw [eq_sub_of_add_eq hsum]; exact Submodule.sub_mem _ hy.2 h2
        exact Submodule.disjoint_def.mp (fitting_isComplK (monodromyK hL TB a.arcEnd) (hNge a.arcEnd)).disjoint
          _ h1 hInKer
      have hπI0 : (πI x).val = 0 := hSB.2.2.1 _ (πI x).2 hIm0
      have hxK : x ∈ LinearMap.ker ((monodromyK hL TB a.start) ^ N) := by
        rw [hxDec, hπI0, zero_add]; exact (πK x).2
      exact ⟨x, ⟨hxR, hxK⟩, hxy⟩
  have hWalkDepth : ∀ {v₁ v₂ : Fin L} {wt : ℤ}, ArcWalk arcs v₁ v₂ wt →
      ∀ (x₁ : Dom v₁ → K),
        x₁ ∈ LinearMap.range ((monodromyK hL TA v₁) ^ N) ⊓ LinearMap.ker ((monodromyK hL TB v₁) ^ N) →
        x₁ ≠ 0 →
        ∀ (d₁ : ℕ), arcMapK hL TB v₁ d₁ x₁ = 0 → (∀ d' < d₁, arcMapK hL TB v₁ d' x₁ ≠ 0) →
        ∃ (x₂ : Dom v₂ → K) (d₂ : ℕ),
          x₂ ∈ LinearMap.range ((monodromyK hL TA v₂) ^ N) ⊓ LinearMap.ker ((monodromyK hL TB v₂) ^ N) ∧
          x₂ ≠ 0 ∧
          arcMapK hL TB v₂ d₂ x₂ = 0 ∧ (∀ d' < d₂, arcMapK hL TB v₂ d' x₂ ≠ 0) ∧
          (d₂ : ℤ) + (v₂.val : ℤ) + (L : ℤ) * wt = (d₁ : ℤ) + (v₁.val : ℤ) := by
    intro v₁ v₂ wt hW
    induction hW with
    | nil v => intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁; exact ⟨x₁, d₁, hx₁, hnz₁, hd₁, hmin₁, by ring⟩
    | @fwd v₁ v_mid v₂ wt' a ha hs he _ ih =>
      subst hs; subst he
      intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁
      have hS := (hStepK a ha).1 x₁ hx₁
      set y := arcMapK hL TA a.start a.len x₁
      have hynz : y ≠ 0 := hS.2.1 hnz₁
      have hlen_lt_d1 : a.len < d₁ := by
        by_contra hle
        have hge : d₁ ≤ a.len := by omega
        have h0 : arcMapK hL TB a.start a.len x₁ = 0 := by
          have hadd : d₁ + (a.len - d₁) = a.len := by omega
          have h1 : arcMapK hL TB a.start (d₁ + (a.len - d₁)) x₁ = 0 := by
            rw [arcMapK_add, hd₁, map_zero, map_zero]
          have hcast0 : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → arcMapK hL TB a.start k₁ x₁ = 0 →
              arcMapK hL TB a.start k₂ x₁ = 0 := by rintro k₁ _ rfl h; exact h
          exact hcast0 hadd h1
        rw [← hEqAB a ha] at h0; exact hynz h0
      have hd_y : arcMapK hL TB a.arcEnd (d₁ - a.len) y = 0 :=
        (hS.2.2 (d₁ - a.len)).mpr (by rw [show a.len + (d₁ - a.len) = d₁ by omega]; exact hd₁)
      have hmin_y : ∀ d' < d₁ - a.len, arcMapK hL TB a.arcEnd d' y ≠ 0 := fun d' hd' h0 =>
        hmin₁ (a.len + d') (by omega) ((hS.2.2 d').mp h0)
      rcases ih y hS.1 hynz (d₁ - a.len) hd_y hmin_y with
        ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, hbal⟩
      refine ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, ?_⟩
      have hlenW := a.length_eq_winding
      have hsub : ((d₁ - a.len : ℕ) : ℤ) = (d₁ : ℤ) - (a.len : ℤ) := by omega
      linarith
    | @bwd v₁ v_mid v₂ wt' a ha hs he _ ih =>
      subst hs; subst he
      intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁
      rcases (hStepK a ha).2 x₁ hx₁ with ⟨x_mid, hx_mid, hmap⟩
      have hS := (hStepK a ha).1 x_mid hx_mid
      have hmid_nz : x_mid ≠ 0 := fun h0 => hnz₁ (by rw [h0, map_zero] at hmap; exact hmap.symm)
      have hd_mid : arcMapK hL TB a.start (a.len + d₁) x_mid = 0 :=
        (hS.2.2 d₁).mp (by simpa [hmap] using hd₁)
      have hmin_mid : ∀ d' < a.len + d₁, arcMapK hL TB a.start d' x_mid ≠ 0 := by
        intro d' hd' h0
        by_cases hlt : d' < a.len
        · have h1 : arcMapK hL TB a.start a.len x_mid = 0 := by
            have hadd : d' + (a.len - d') = a.len := by omega
            have h0' : arcMapK hL TB a.start (d' + (a.len - d')) x_mid = 0 := by
              rw [arcMapK_add, h0, map_zero, map_zero]
            have hcast0 : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → arcMapK hL TB a.start k₁ x_mid = 0 →
                arcMapK hL TB a.start k₂ x_mid = 0 := by rintro k₁ _ rfl h; exact h
            exact hcast0 hadd h0'
          rw [← hEqAB a ha, hmap] at h1; exact hnz₁ h1
        · have h2 : arcMapK hL TB a.arcEnd (d' - a.len) x₁ = 0 := by
            rw [← hmap]; exact (hS.2.2 (d' - a.len)).mpr (by rw [show a.len + (d' - a.len) = d' by omega]; exact h0)
          exact hmin₁ (d' - a.len) (by omega) h2
      rcases ih x_mid hx_mid hmid_nz (a.len + d₁) hd_mid hmin_mid with
        ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, hbal⟩
      refine ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, ?_⟩
      have hlenW := a.length_eq_winding
      push_cast at hbal
      linarith
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hnz
  have hexD : ∃ d : ℕ, arcMapK hL TB u₀ d x = 0 := ⟨N * L, hKillsNL u₀ x hx.2⟩
  let d := Nat.find hexD
  have hd0 : arcMapK hL TB u₀ d x = 0 := Nat.find_spec hexD
  have hdmin : ∀ d' < d, arcMapK hL TB u₀ d' x ≠ 0 := fun d' hlt => Nat.find_min hexD hlt
  have hWbig : ArcWalk arcs u₀ u₀ (((d + 1 : ℕ) : ℤ) * (w : ℤ)) :=
    hWalk₀.zsmul ((d + 1 : ℕ) : ℤ)
  rcases hWalkDepth hWbig x hx hnz d hd0 hdmin with ⟨_, d₂, _, _, _, _, hbal⟩
  have hLpos : (2 : ℤ) ≤ (L : ℤ) := by omega
  have hwpos : (1 : ℤ) ≤ (w : ℤ) := by omega
  have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hd2_nn : (0 : ℤ) ≤ (d₂ : ℤ) := Int.natCast_nonneg d₂
  have hdw : (d : ℤ) + 1 ≤ ((d : ℤ) + 1) * (w : ℤ) := by nlinarith
  have hmul : (2 : ℤ) * ((d : ℤ) + 1) ≤ (L : ℤ) * (((d : ℤ) + 1) * (w : ℤ)) := by nlinarith
  push_cast at hbal
  linarith

/-- Helper 3 for `cycle_openArc_monodromyPow_trace_eq`: relating the full trace of `monodromyK T u₀ ^ w`
to the trace of `M0 ^ w` on the stable Fitting block at `0` (killing the nilpotent block). -/
private lemma cycle_monodromy_pow_trace_eq_invPartK
    (K : Type) [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    {N w : ℕ} (hNpos : 1 ≤ N) (hNge : ∀ i : Fin L, Module.finrank K (Dom i → K) ≤ N) (hw : 1 ≤ w)
    (u₀ : Fin L)
    (ePhi : LinearMap.range ((monodromyK hL T 0) ^ N) ≃ₗ[K] LinearMap.range ((monodromyK hL T u₀) ^ N))
    (hePhi : ∀ x, (ePhi x).val =
      domEquivK (K := K) (Dom := Dom) (by simp : (0 : Fin L) + finNat L u₀.val = u₀)
        (arcMapK hL T 0 u₀.val x.val))
    (M0 : LinearMap.range ((monodromyK hL T 0) ^ N) ≃ₗ[K] LinearMap.range ((monodromyK hL T 0) ^ N))
    (hM0 : ∀ x, (M0 x).val = monodromyK hL T 0 x.val) :
    basisTraceK (Pi.basisFun K (Dom u₀)) ((monodromyK hL T u₀) ^ w) =
      basisTraceK (Module.finBasis K (LinearMap.range ((monodromyK hL T 0) ^ N))) (M0.toLinearMap ^ w) := by
  classical
  have hStruct := cycle_fitting_arc_structK K hL T hNpos hNge
  have hArcPow := hStruct.1
  have hMonoBij := hStruct.2.1
  have hF := fitting_isComplK (monodromyK hL T u₀) (hNge u₀)
  have hUinv1 : ∀ v ∈ LinearMap.range ((monodromyK hL T u₀) ^ N),
      monodromyK hL T u₀ v ∈ LinearMap.range ((monodromyK hL T u₀) ^ N) := (hMonoBij u₀).1
  have hUinvPow : ∀ m : ℕ, ∀ v ∈ LinearMap.range ((monodromyK hL T u₀) ^ N),
      ((monodromyK hL T u₀) ^ m) v ∈ LinearMap.range ((monodromyK hL T u₀) ^ N) := by
    intro m; induction m with
    | zero => intro v hv; exact hv
    | succ m ihm => intro v hv; rw [end_pow_succ_applyK']; exact hUinv1 _ (ihm v hv)
  rw [basisTraceK_add_of_isCompl (Pi.basisFun K (Dom u₀)) hF ((monodromyK hL T u₀) ^ w) (hUinvPow w)]
  let Rnil := LinearMap.ker ((monodromyK hL T u₀) ^ N)
  let Rinv := LinearMap.range ((monodromyK hL T u₀) ^ N)
  let πN : (Dom u₀ → K) →ₗ[K] Rnil := Rnil.projectionOnto Rinv hF.symm
  let fN : Rnil →ₗ[K] Rnil := πN.comp (((monodromyK hL T u₀) ^ w).comp Rnil.subtype)
  have hNilPres : ∀ m : ℕ, ∀ v ∈ Rnil, ((monodromyK hL T u₀) ^ m) v ∈ Rnil := by
    intro m v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hcomm : ((monodromyK hL T u₀) ^ N) (((monodromyK hL T u₀) ^ m) v) =
        ((monodromyK hL T u₀) ^ m) (((monodromyK hL T u₀) ^ N) v) := by
      change (((monodromyK hL T u₀) ^ N) * ((monodromyK hL T u₀) ^ m)) v =
        (((monodromyK hL T u₀) ^ m) * ((monodromyK hL T u₀) ^ N)) v
      rw [← pow_add, ← pow_add, add_comm]
    rw [hcomm, hv, map_zero]
  have hfN_eq : ∀ v : Rnil, (fN v).val = ((monodromyK hL T u₀) ^ w) v.val := fun v =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hF.symm ⟨_, hNilPres w v.val v.2⟩)
  have hfN_pow : ∀ m : ℕ, ∀ v : Rnil, ((fN ^ m) v).val = ((monodromyK hL T u₀) ^ (m * w)) v.val := by
    intro m; induction m with
    | zero => intro v; simp
    | succ m ihm =>
      intro v
      rw [end_pow_succ_applyK', hfN_eq, ihm, show (m + 1) * w = w + m * w by ring, pow_add]
      rfl
  have hfN_nil : fN ^ N = 0 := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    rw [hfN_pow N v]
    have hmul : N * w = N + N * (w - 1) := by
      calc N * w = N * (1 + (w - 1)) := by rw [show 1 + (w - 1) = w by omega]
        _ = N + N * (w - 1) := by ring
    rw [hmul, add_comm, pow_add]
    change ((monodromyK hL T u₀) ^ (N * (w - 1))) (((monodromyK hL T u₀) ^ N) v.val) = 0
    rw [LinearMap.mem_ker.mp v.2, map_zero]
  rw [basisTraceK_nilpotent_eq_zero (Module.finrank K Rnil) rfl fN N hfN_nil, add_zero]
  apply basisTraceK_conj (Module.finBasis K Rinv)
    (Module.finBasis K (LinearMap.range ((monodromyK hL T 0) ^ N))) ePhi.symm
  intro y
  apply ePhi.injective
  simp only [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  set x := ePhi.symm y
  have hyx : ePhi x = y := ePhi.apply_symm_apply y
  rw [← hyx]
  simp only [LinearMap.restrict_apply]
  have hM0Pow : ∀ m : ℕ, ((M0.toLinearMap ^ m) x).val = ((monodromyK hL T 0) ^ m) x.val := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm =>
      rw [end_pow_succ_applyK', end_pow_succ_applyK']
      change (M0 ((M0.toLinearMap ^ m) x)).val = _
      rw [hM0, ihm]
  rw [hePhi ((M0.toLinearMap ^ w) x), hePhi x, hM0Pow w]
  rw [hArcPow w u₀.val 0 x.val]
  exact monodromyK_pow_domEquiv hL T (by simp : (0 : Fin L) + finNat L u₀.val = u₀) w
    (arcMapK hL T 0 u₀.val x.val)

/-- **Universal Invertible Monodromy-Power Trace Equality (Any Field `K`, Any Winding `w ≥ 1`):**
Over ANY field `K` and for ANY singular or nonsingular site matrices agreeing on `arcs`, a closed
walk at `u₀` of positive winding `w : ℕ` (`1 ≤ w`) forces
`tr(monodromy(T₁, u₀) ^ w) = tr(monodromy(T₂, u₀) ^ w)`. -/
theorem cycle_openArc_monodromyPow_trace_eq
    (K : Type) [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (arcs : Finset (OpenArc L)) {u₀ : Fin L} {w : ℕ} (hw : 1 ≤ w)
    (hWalk₀ : ArcWalk arcs u₀ u₀ (w : ℤ))
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    (hPrem : ∀ p ∈ openArcPremSet arcs,
      evalSubTNK (cycleInc L) T₁ p.1 p.2 = evalSubTNK (cycleInc L) T₂ p.1 p.2) :
    basisTraceK (Pi.basisFun K (Dom u₀)) ((monodromyK hL T₁ u₀) ^ w) =
      basisTraceK (Pi.basisFun K (Dom u₀)) ((monodromyK hL T₂ u₀) ^ w) := by
  classical
  have hArcEq : ∀ a ∈ arcs, arcMapK hL T₁ a.start a.len = arcMapK hL T₂ a.start a.len := by
    intro a ha
    have hp := hPrem (a.arcFactors, a.arcBoundary) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    apply LinearMap.ext; intro v
    have hv : v = ∑ x : Dom a.start, v x • Pi.single x (1 : K) := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hv, map_sum, map_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [map_smul, map_smul]; congr 1
    funext y
    have h1 := evalSubTNK_openArc_eq_arcMapK hL T₁ a x y
    have h2 := evalSubTNK_openArc_eq_arcMapK hL T₂ a x y
    exact (h1.trans (congrFun hp _)).trans h2.symm
  let N : ℕ := (∑ i : Fin L, Fintype.card (Dom i)) + 1
  have hNpos : 1 ≤ N := by omega
  have hNge : ∀ i : Fin L, Module.finrank K (Dom i → K) ≤ N := by
    intro i
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one,
      Finset.card_univ]
    have hle := Finset.single_le_sum (f := fun j => Fintype.card (Dom j))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let Rinv1 (i : Fin L) : Submodule K (Dom i → K) := LinearMap.range ((monodromyK hL T₁ i) ^ N)
  let Rnil1 (i : Fin L) : Submodule K (Dom i → K) := LinearMap.ker ((monodromyK hL T₁ i) ^ N)
  let Rinv2 (i : Fin L) : Submodule K (Dom i → K) := LinearMap.range ((monodromyK hL T₂ i) ^ N)
  let Rnil2 (i : Fin L) : Submodule K (Dom i → K) := LinearMap.ker ((monodromyK hL T₂ i) ^ N)
  have hFit1 : ∀ i, IsCompl (Rinv1 i) (Rnil1 i) := fun i => fitting_isComplK (monodromyK hL T₁ i) (hNge i)
  have hFit2 : ∀ i, IsCompl (Rinv2 i) (Rnil2 i) := fun i => fitting_isComplK (monodromyK hL T₂ i) (hNge i)
  have hMonoBij := fun T => (cycle_fitting_arc_structK K hL T hNpos hNge).2.1
  have hArcStruct := fun T => (cycle_fitting_arc_structK K hL T hNpos hNge).2.2
  have hD12 : Rinv1 u₀ ⊓ Rnil2 u₀ = ⊥ :=
    cycle_cross_range_ker_disjointK K hL arcs hw hWalk₀ T₁ T₂ hArcEq hNpos hNge
  have hD21 : Rinv2 u₀ ⊓ Rnil1 u₀ = ⊥ :=
    cycle_cross_range_ker_disjointK K hL arcs hw hWalk₀ T₂ T₁ (fun a ha => (hArcEq a ha).symm) hNpos hNge
  let proj2 (i : Fin L) : (Dom i → K) →ₗ[K] Rinv2 i := (Rinv2 i).projectionOnto (Rnil2 i) (hFit2 i)
  let proj1 (i : Fin L) : (Dom i → K) →ₗ[K] Rinv1 i := (Rinv1 i).projectionOnto (Rnil1 i) (hFit1 i)
  have hπ2_inj : Function.Injective ((proj2 u₀).comp (Rinv1 u₀).subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0
    have hvNil : v ∈ Rnil2 u₀ := by
      have hdec := (isCompl_proj_addK' (hFit2 u₀) v).symm
      have h0' : ((Rinv2 u₀).projectionOnto (Rnil2 u₀) (hFit2 u₀) v).val = 0 := congrArg Subtype.val h0
      rw [h0', zero_add] at hdec
      rw [hdec]; exact ((Rnil2 u₀).projectionOnto (Rinv2 u₀) (hFit2 u₀).symm v).2
    have hbot : v ∈ Rinv1 u₀ ⊓ Rnil2 u₀ := ⟨hv, hvNil⟩
    rw [hD12, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hπ1_inj : Function.Injective ((proj1 u₀).comp (Rinv2 u₀).subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0
    have hvNil : v ∈ Rnil1 u₀ := by
      have hdec := (isCompl_proj_addK' (hFit1 u₀) v).symm
      have h0' : ((Rinv1 u₀).projectionOnto (Rnil1 u₀) (hFit1 u₀) v).val = 0 := congrArg Subtype.val h0
      rw [h0', zero_add] at hdec
      rw [hdec]; exact ((Rnil1 u₀).projectionOnto (Rinv1 u₀) (hFit1 u₀).symm v).2
    have hbot : v ∈ Rinv2 u₀ ⊓ Rnil1 u₀ := ⟨hv, hvNil⟩
    rw [hD21, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hRankEq : Module.finrank K (Rinv1 u₀) = Module.finrank K (Rinv2 u₀) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hπ2_inj)
      (LinearMap.finrank_le_finrank_of_injective hπ1_inj)
  let eInv : Rinv1 u₀ ≃ₗ[K] Rinv2 u₀ :=
    LinearEquiv.ofBijective ((proj2 u₀).comp (Rinv1 u₀).subtype)
      ⟨hπ2_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRankEq).mp hπ2_inj⟩
  have hProjIntertwine : ∀ a ∈ arcs, ∀ x : Dom a.start → K,
      (proj2 a.arcEnd (arcMapK hL T₁ a.start a.len x)).val =
        arcMapK hL T₂ a.start a.len (proj2 a.start x).val := by
    intro a ha x
    rw [hArcEq a ha]
    have hF := hFit2 a.start
    have hdec := (isCompl_proj_addK' hF x).symm
    have hS := hArcStruct T₂ a.start a.len (le_of_lt a.hlen_lt)
    have hR : arcMapK hL T₂ a.start a.len (proj2 a.start x).val ∈ Rinv2 a.arcEnd :=
      hS.1 _ (proj2 a.start x).2
    have hK : arcMapK hL T₂ a.start a.len ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).val ∈
        Rnil2 a.arcEnd := hS.2.1 _ ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).2
    have h0 : proj2 a.arcEnd (arcMapK hL T₂ a.start a.len
        ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).val) = 0 :=
      Submodule.projectionOnto_apply_right (hFit2 a.arcEnd) ⟨_, hK⟩
    have h1 : proj2 a.arcEnd (arcMapK hL T₂ a.start a.len (proj2 a.start x).val) = ⟨_, hR⟩ :=
      Submodule.projectionOnto_apply_left (hFit2 a.arcEnd) ⟨_, hR⟩
    have hL' : proj2 a.arcEnd (arcMapK hL T₂ a.start a.len x) = ⟨_, hR⟩ := by
      have h1' : arcMapK hL T₂ a.start a.len x =
          arcMapK hL T₂ a.start a.len (proj2 a.start x).val +
          arcMapK hL T₂ a.start a.len ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).val := by
        conv_lhs => rw [hdec]
        exact map_add _ _ _
      dsimp only [OpenArc.arcEnd] at hR hK h0 h1 ⊢
      rw [h1', map_add, h0, h1, add_zero]
    rw [hL']
  let mkPhi := fun (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (i : Fin L) =>
    let Rinv (j : Fin L) := LinearMap.range ((monodromyK hL T j) ^ N)
    let hS := hArcStruct T 0 i.val (le_of_lt i.2)
    have hi0 : (0 : Fin L) + (finNat L i.val) = i := by simp
    let f : Rinv 0 →ₗ[K] Rinv i :=
      { toFun := fun x =>
          ⟨domEquivK (K := K) (Dom := Dom) hi0 (arcMapK hL T 0 i.val x.val), by
            rcases hS.1 x.val x.2 with ⟨z, hz⟩
            exact ⟨domEquivK (K := K) (Dom := Dom) hi0 z, by
              rw [monodromyK_pow_domEquiv hL T hi0 N z, hz]⟩⟩
        map_add' := fun a b => Subtype.ext (by simp)
        map_smul' := fun c a => Subtype.ext (by simp) }
    LinearEquiv.ofBijective f
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ h0
          have h0' := (domEquivK (K := K) (Dom := Dom) hi0).injective (by simpa [f] using congrArg Subtype.val h0)
          exact Subtype.ext (hS.2.2.1 x hx h0'),
       by intro ⟨y, hy⟩
          have hy' : domEquivK (K := K) (Dom := Dom) hi0.symm y ∈ Rinv ((0 : Fin L) + (finNat L i.val)) := by
            rcases hy with ⟨z, rfl⟩
            exact ⟨domEquivK (K := K) (Dom := Dom) hi0.symm z, monodromyK_pow_domEquiv hL T hi0.symm N z⟩
          rcases hS.2.2.2 _ hy' with ⟨x, hx, hxy⟩
          refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
          change domEquivK (K := K) (Dom := Dom) hi0 (arcMapK hL T 0 i.val x) = y
          rw [hxy, domEquivK_trans, domEquivK_rfl]⟩
  have hmkPhi_val : ∀ (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (i : Fin L)
      (x : LinearMap.range ((monodromyK hL T 0) ^ N)),
      (mkPhi T i x).val = domEquivK (K := K) (Dom := Dom) (by simp : (0 : Fin L) + finNat L i.val = i)
        (arcMapK hL T 0 i.val x.val) := fun _ _ _ => rfl
  have hCanonical : ∀ (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)),
      let Rinv (i : Fin L) := LinearMap.range ((monodromyK hL T i) ^ N)
      let M0 : Rinv 0 ≃ₗ[K] Rinv 0 :=
        LinearEquiv.ofBijective ((monodromyK hL T 0).restrict (fun v hv => (hMonoBij T 0).1 v hv))
          ⟨by rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; exact Subtype.ext ((hMonoBij T 0).2.1 v hv (congrArg Subtype.val h0)),
           by intro ⟨y, hy⟩; rcases (hMonoBij T 0).2.2 y hy with ⟨v, hv, hvw⟩; exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩
      ∀ (a : OpenArc L) (x : Rinv 0),
        arcMapK hL T a.start a.len (mkPhi T a.start x).val =
          (mkPhi T a.arcEnd (if a.arcWinding = 1 then M0 x else x)).val := by
    intro T Rinv M0 a x
    have hW := a.length_eq_winding
    rw [hmkPhi_val T a.start x, hmkPhi_val T a.arcEnd]
    rw [arcMapK_domEquiv hL T (by simp : (0 : Fin L) + finNat L a.start.val = a.start) a.len]
    have hadd1 := arcMapK_add hL T 0 a.start.val a.len x.val
    have hLHS : domEquivK (K := K) (Dom := Dom)
        (congrArg (· + finNat L a.len) (by simp : (0 : Fin L) + finNat L a.start.val = a.start))
        (arcMapK hL T ((0 : Fin L) + (finNat L a.start.val)) a.len (arcMapK hL T 0 a.start.val x.val)) =
        domEquivK (K := K) (Dom := Dom)
          (by simp [OpenArc.arcEnd, finNat_add] : (0 : Fin L) + finNat L (a.start.val + a.len) = a.arcEnd)
          (arcMapK hL T 0 (a.start.val + a.len) x.val) := by
      rw [hadd1, domEquivK_trans]
    rw [hLHS]
    by_cases hc : L ≤ a.start.val + a.len
    · have hW1 : a.arcWinding = 1 := by simp [OpenArc.arcWinding, hc]
      rw [hW1]; simp only [↓reduceIte]
      have hsum : a.start.val + a.len = L + a.arcEnd.val := by rw [hW1] at hW; omega
      rw [arcMapK_congr_len hL T 0 hsum x.val, arcMapK_add hL T 0 L a.arcEnd.val x.val]
      change domEquivK (K := K) (Dom := Dom) _ (domEquivK (K := K) (Dom := Dom) _ (domEquivK (K := K) (Dom := Dom) _ _)) =
        domEquivK (K := K) (Dom := Dom) _ (arcMapK hL T 0 a.arcEnd.val (monodromyK hL T 0 x.val))
      unfold monodromyK; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [arcMapK_domEquiv hL T (by simp : (0 : Fin L) + finNat L L = 0) a.arcEnd.val,
        domEquivK_trans, domEquivK_trans, domEquivK_trans]
    · have hW0 : a.arcWinding = 0 := by simp [OpenArc.arcWinding, hc]
      rw [hW0]; simp only [zero_ne_one, ↓reduceIte]
      have hsum : a.start.val + a.len = a.arcEnd.val := by rw [hW0] at hW; omega
      rw [arcMapK_congr_len hL T 0 hsum x.val, domEquivK_trans]
  let M0_1 : Rinv1 0 ≃ₗ[K] Rinv1 0 :=
    LinearEquiv.ofBijective ((monodromyK hL T₁ 0).restrict (fun v hv => (hMonoBij T₁ 0).1 v hv))
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; exact Subtype.ext ((hMonoBij T₁ 0).2.1 v hv (congrArg Subtype.val h0)),
       by intro ⟨y, hy⟩; rcases (hMonoBij T₁ 0).2.2 y hy with ⟨v, hv, hvw⟩; exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩
  let M0_2 : Rinv2 0 ≃ₗ[K] Rinv2 0 :=
    LinearEquiv.ofBijective ((monodromyK hL T₂ 0).restrict (fun v hv => (hMonoBij T₂ 0).1 v hv))
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; exact Subtype.ext ((hMonoBij T₂ 0).2.1 v hv (congrArg Subtype.val h0)),
       by intro ⟨y, hy⟩; rcases (hMonoBij T₂ 0).2.2 y hy with ⟨v, hv, hvw⟩; exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩
  let φ1 : ∀ i : Fin L, Rinv1 0 ≃ₗ[K] Rinv1 i := mkPhi T₁
  let φ2 : ∀ i : Fin L, Rinv2 0 ≃ₗ[K] Rinv2 i := mkPhi T₂
  let ψ (i : Fin L) : Rinv1 0 →ₗ[K] Rinv2 0 :=
    (φ2 i).symm.toLinearMap.comp ((proj2 i).comp ((Rinv1 i).subtype.comp (φ1 i).toLinearMap))
  have hCan1 := hCanonical T₁
  have hCan2 := hCanonical T₂
  let zpowM {V : Type} [AddCommGroup V] [Module K V] (M : V ≃ₗ[K] V) (wt : ℤ) : V ≃ₗ[K] V := M ^ wt
  have hStepFwd : ∀ a ∈ arcs, ∀ x : Rinv1 0,
      ψ a.arcEnd (zpowM M0_1 a.arcWinding x) = zpowM M0_2 a.arcWinding (ψ a.start x) := by
    intro a ha x
    have h1 : (φ1 a.arcEnd (zpowM M0_1 a.arcWinding x)).val =
        arcMapK hL T₁ a.start a.len (φ1 a.start x).val := by
      have hc := hCan1 a x
      by_cases hle : L ≤ a.start.val + a.len
      · have hW : a.arcWinding = 1 := by simp [OpenArc.arcWinding, hle]
        rw [hW] at hc ⊢; simpa [zpowM, M0_1, φ1, mkPhi] using hc.symm
      · have hW : a.arcWinding = 0 := by simp [OpenArc.arcWinding, hle]
        rw [hW] at hc ⊢; simpa [zpowM, M0_1, φ1, mkPhi] using hc.symm
    have h2 : (φ2 a.arcEnd (zpowM M0_2 a.arcWinding (ψ a.start x))).val =
        arcMapK hL T₂ a.start a.len (φ2 a.start (ψ a.start x)).val := by
      have hc := hCan2 a (ψ a.start x)
      by_cases hle : L ≤ a.start.val + a.len
      · have hW : a.arcWinding = 1 := by simp [OpenArc.arcWinding, hle]
        rw [hW] at hc ⊢; simpa [zpowM, M0_2, φ2, mkPhi] using hc.symm
      · have hW : a.arcWinding = 0 := by simp [OpenArc.arcWinding, hle]
        rw [hW] at hc ⊢; simpa [zpowM, M0_2, φ2, mkPhi] using hc.symm
    apply (φ2 a.arcEnd).injective; apply Subtype.ext
    rw [h2]; dsimp only [ψ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
      LinearEquiv.apply_symm_apply]
    rw [h1, hProjIntertwine a ha (φ1 a.start x).val]
  have hWalkConj : ∀ {v₁ v₂ : Fin L} {wt : ℤ}, ArcWalk arcs v₁ v₂ wt →
      ∀ x : Rinv1 0, ψ v₂ (zpowM M0_1 wt x) = zpowM M0_2 wt (ψ v₁ x) := by
    intro v₁ v₂ wt hW
    induction hW with
    | nil v => intro x; simp [zpowM]
    | @fwd v₁ v_mid v₂ wt' a ha hs he _ ih =>
      subst hs; subst he; intro x
      have hp1 : zpowM M0_1 (a.arcWinding + wt') x = zpowM M0_1 wt' (zpowM M0_1 a.arcWinding x) := by
        simp [zpowM, zpow_add, add_comm]
      have hp2 : zpowM M0_2 (a.arcWinding + wt') (ψ a.start x) =
          zpowM M0_2 wt' (zpowM M0_2 a.arcWinding (ψ a.start x)) := by
        simp [zpowM, zpow_add, add_comm]
      rw [hp1, hp2, ih, hStepFwd a ha x]
    | @bwd v₁ v_mid v₂ wt' a ha hs he _ ih =>
      subst hs; subst he; intro x
      have hStepBwd : ∀ y : Rinv1 0,
          ψ a.start (zpowM M0_1 (-a.arcWinding) y) = zpowM M0_2 (-a.arcWinding) (ψ a.arcEnd y) := by
        intro y
        have h := hStepFwd a ha (zpowM M0_1 (-a.arcWinding) y)
        have h1 : zpowM M0_1 a.arcWinding (zpowM M0_1 (-a.arcWinding) y) = y := by simp [zpowM]
        rw [h1] at h
        simpa [zpowM] using (congrArg (zpowM M0_2 (-a.arcWinding)) h).symm
      have hp1 : zpowM M0_1 (-a.arcWinding + wt') x = zpowM M0_1 wt' (zpowM M0_1 (-a.arcWinding) x) := by
        simp [zpowM, zpow_add, add_comm]
      have hp2 : zpowM M0_2 (-a.arcWinding + wt') (ψ a.arcEnd x) =
          zpowM M0_2 wt' (zpowM M0_2 (-a.arcWinding) (ψ a.arcEnd x)) := by
        simp [zpowM, zpow_add, add_comm]
      rw [hp1, hp2, ih, hStepBwd x]
  let e0 : Rinv1 0 ≃ₗ[K] Rinv2 0 := (φ1 u₀).trans (eInv.trans (φ2 u₀).symm)
  have hConj0 : ∀ x : Rinv1 0, e0 ((M0_1.toLinearMap ^ w) x) = (M0_2.toLinearMap ^ w) (e0 x) := by
    intro x
    have h := hWalkConj hWalk₀ x
    have hPowEq : ∀ {V : Type} [AddCommGroup V] [Module K V] (M : V ≃ₗ[K] V) (m : ℕ) (v : V),
        (M ^ (m : ℤ)) v = (M.toLinearMap ^ m) v := by
      intro V _ _ M m; induction m with
      | zero => intro v; simp
      | succ m ihm =>
        intro v
        rw [Nat.cast_succ, add_comm, zpow_one_add, end_pow_succ_applyK']
        change M ((M ^ (m : ℤ)) v) = M ((M.toLinearMap ^ m) v)
        rw [ihm]
    change (φ2 u₀).symm (proj2 u₀ ((φ1 u₀ ((M0_1.toLinearMap ^ w) x)).val)) =
      (M0_2.toLinearMap ^ w) ((φ2 u₀).symm (proj2 u₀ ((φ1 u₀ x).val)))
    dsimp only [ψ, zpowM] at h
    rw [hPowEq M0_1 w x, hPowEq M0_2 w] at h
    simpa using h
  rw [cycle_monodromy_pow_trace_eq_invPartK K hL T₁ hNpos hNge hw u₀ (mkPhi T₁ u₀) (hmkPhi_val T₁ u₀) M0_1 (fun _ => rfl),
      cycle_monodromy_pow_trace_eq_invPartK K hL T₂ hNpos hNge hw u₀ (mkPhi T₂ u₀) (hmkPhi_val T₂ u₀) M0_2 (fun _ => rfl)]
  exact basisTraceK_conj (Module.finBasis K (Rinv1 0)) (Module.finBasis K (Rinv2 0)) e0
    (M0_1.toLinearMap ^ w) (M0_2.toLinearMap ^ w) hConj0

/-- **HEADLINE THEOREM 1B (`cycle_openArc_entailsK_of_pPowerWinding`):**
Over any field `K` of prime characteristic `p`, if some component of the open-arc boundary graph
on `C_n` (`n ≥ 2`) admits a closed walk of winding `p ^ a`, then `HyperTNEntailsK K` holds for
arbitrary (even singular!) site matrices. -/
theorem cycle_openArc_entailsK_of_pPowerWinding
    (K : Type) [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime] [CharP K p]
    (hn : 2 ≤ n) (arcs : Finset (OpenArc n))
    (hPow : ∃ u : Fin n, ∃ a : ℕ, ArcWalk arcs u u ((p : ℤ) ^ a)) :
    HyperTNEntailsK K (cycleInc n) (openArcPremSet arcs) := by
  intro Dom _ _ T₁ T₂ hPrem
  rcases hPow with ⟨u₀, a, hWalk⟩
  have hp : p.Prime := Fact.out
  have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  have hWalkNat : ArcWalk arcs u₀ u₀ ((p ^ a : ℕ) : ℤ) := by
    simpa [Nat.cast_pow] using hWalk
  have hTrPow := cycle_openArc_monodromyPow_trace_eq K hn arcs hpa hWalkNat T₁ T₂ hPrem
  rw [basisTraceK_pow_frobenius, basisTraceK_pow_frobenius] at hTrPow
  have hTrEq : basisTraceK (Pi.basisFun K (Dom u₀)) (monodromyK hn T₁ u₀) =
      basisTraceK (Pi.basisFun K (Dom u₀)) (monodromyK hn T₂ u₀) :=
    pow_prime_pow_injective a hTrPow
  funext x₀
  have hx₀ : x₀ = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.val l.2)
  rw [hx₀, evalFullTNK_cycle_eq_basisTraceK_monodromyK hn T₁ u₀,
      evalFullTNK_cycle_eq_basisTraceK_monodromyK hn T₂ u₀]
  exact hTrEq

/-! ### 1c. Separating Permutation Pair Outside the `p^a` Threshold (`14a.md` §2) -/

/-- Every positive integer not equal to a power of a prime `p` has a prime divisor `q ≠ p`. -/
private lemma exists_prime_dvd_ne {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → (∀ a : ℕ, m ≠ p ^ a) → ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hne
    by_cases hdvd : p ∣ m
    · rcases hdvd with ⟨k, rfl⟩
      have hk_pos : 0 < k := by
        by_contra h0; have : k = 0 := by omega
        subst this; simp at hm
      have hk_lt : k < p * k := by
        have := hp.two_le; nlinarith
      have hkne : ∀ a : ℕ, k ≠ p ^ a := fun a h => hne (a + 1) (by rw [h, pow_succ'])
      rcases ih k hk_lt hk_pos hkne with ⟨q, hq, hqp, hqk⟩
      exact ⟨q, hq, hqp, dvd_mul_of_dvd_right hqk p⟩
    · have hm_ne1 : m ≠ 1 := by simpa using hne 0
      have hq : m.minFac.Prime := Nat.minFac_prime hm_ne1
      have hqm : m.minFac ∣ m := Nat.minFac_dvd m
      have hqp : m.minFac ≠ p := fun h => hdvd (h ▸ hqm)
      exact ⟨m.minFac, hq, hqp, hqm⟩

/-- Field-generic `{0, 1}` permutation-matrix tensor on `C_L`. -/
private def permSiteTensorK (K : Type) [Field K] {L : ℕ} [NeZero L] {α : Type} [DecidableEq α]
    (perm : Fin L → Equiv.Perm α) (e : Fin L) : HNTensorK K (fun _ : Fin L => α) (cycleInc L e) :=
  fun x =>
    if perm e (x ⟨e, by simp [cycleInc]⟩) = x ⟨e + 1, by simp [cycleInc]⟩ then 1 else 0

private lemma eqRecDom_constK {L : Type} {α : Type} {a b : L} (h : a = b) (x : α) :
    eqRecDom (fun _ => α) h x = x := by
  subst h; rfl

private lemma arcMapK_permSiteTensorK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {α : Type} [Fintype α] [DecidableEq α]
    (perm : Fin L → Equiv.Perm α) (u : Fin L) (k : ℕ) (x₀ y₀ : α) :
    arcMapK hL (Dom := fun _ => α) (permSiteTensorK K perm) u k (Pi.single x₀ 1) y₀ =
      if composePerm perm u k x₀ = y₀ then 1 else 0 := by
  induction k generalizing y₀ with
  | zero =>
    dsimp only [arcMapK, composePerm]
    simp only [LinearEquiv.coe_toLinearMap, Equiv.refl_apply]
    rw [domEquivK_apply, eqRecDom_constK]
    simp only [Pi.single_apply, eq_comm]
    by_cases h : x₀ = y₀ <;> simp only [h, ↓reduceIte]
  | succ k ih =>
    dsimp only [arcMapK, siteMapK, composePerm]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.trans_apply]
    rw [domEquivK_apply, eqRecDom_constK]
    simp_rw [ih]
    have hsite : ∀ (e : Fin L) (x y : α),
        permSiteTensorK K perm e (fun l =>
          if h : l.val = e then eqRecDom (fun _ => α) h x
          else eqRecDom (fun _ => α) (by
            have hm : l.val = e ∨ l.val = e + 1 := by simpa [cycleInc] using l.2
            exact hm.resolve_left h) y) =
        if perm e x = y then 1 else 0 := by
      intro e x y
      unfold permSiteTensorK
      have hne : e + 1 ≠ e := by
        intro h; have := add_left_cancel (h.trans (add_zero e).symm)
        have hv := congrArg Fin.val this
        have hv1 : (1 : Fin L).val = 1 := by
          rw [← finNat_one L, finNat_val, Nat.mod_eq_of_lt (by omega : 1 < L)]
        rw [hv1, Fin.val_zero] at hv; omega
      simp [hne, eqRecDom_constK]
    simp_rw [hsite]
    rw [Finset.sum_eq_single (composePerm perm u k x₀)]
    · rw [ite_eq_left rfl, mul_one]
      by_cases h : perm (u + finNat L k) (composePerm perm u k x₀) = y₀ <;> simp only [h, ↓reduceIte]
    · intro x _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma evalFullTNK_permSiteTensorK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {α : Type} [Fintype α] [DecidableEq α] (perm : Fin L → Equiv.Perm α) :
    evalFullTNK (cycleInc L) (Dom := fun _ => α) (permSiteTensorK K perm) ∅ emptyLegAssign =
      ((Finset.univ.filter (fun x : α => composePerm perm 0 L x = x)).card : K) := by
  rw [evalFullTNK_cycle_eq_basisTraceK_monodromyK hL (permSiteTensorK K perm) 0]
  unfold basisTraceK monodromyK
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hcast : ∀ x : α,
      domEquivK (K := K) (Dom := fun _ : Fin L => α) (by simp : (0 : Fin L) + finNat L L = 0)
        (arcMapK hL (Dom := fun _ => α) (permSiteTensorK K perm) 0 L (Pi.single x 1)) x =
      arcMapK hL (Dom := fun _ => α) (permSiteTensorK K perm) 0 L (Pi.single x 1) x := by
    intro x; rw [domEquivK_apply]; simp [eqRecDom]
  simp_rw [hcast, arcMapK_permSiteTensorK hL perm 0 L]
  simp [Finset.sum_boole]

/-- **HEADLINE THEOREM 1C (`cycle_openArc_not_entailsK_of_no_pPowerWinding`):**
Over any field `K` of prime characteristic `p`, if NO component of the open-arc boundary graph on
`C_n` (`n ≥ 2`) has a closed walk of winding `p ^ a`, then `¬ HyperTNEntailsK K (cycleInc n)
(openArcPremSet arcs)` — witnessed by explicit `{0, 1}` permutation matrices whose trace gap is
`∏ q_c ≠ 0` in `K`. -/
theorem cycle_openArc_not_entailsK_of_no_pPowerWinding
    (K : Type) [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime] [CharP K p]
    (hn : 2 ≤ n) (arcs : Finset (OpenArc n))
    (hNo : ¬ ∃ u : Fin n, ∃ a : ℕ, ArcWalk arcs u u ((p : ℤ) ^ a)) :
    ¬ HyperTNEntailsK K (cycleInc n) (openArcPremSet arcs) := by
  classical
  have hp : p.Prime := Fact.out
  let hasPosW (u : Fin n) : Prop := ∃ m : ℕ, 0 < m ∧ ArcWalk arcs u u (m : ℤ)
  let mGen (u : Fin n) : ℕ := if h : hasPosW u then Nat.find h else 0
  have hmGen_dvd : ∀ u (w : ℤ), ArcWalk arcs u u w → (mGen u : ℤ) ∣ w := by
    intro u w hw
    dsimp only [mGen]; split_ifs with h
    · set m := Nat.find h
      have hm_pos : 0 < m := (Nat.find_spec h).1
      have hm_walk : ArcWalk arcs u u (m : ℤ) := (Nat.find_spec h).2
      have hrem : ArcWalk arcs u u (w % (m : ℤ)) := by
        have hq := hm_walk.zsmul (-(w / (m : ℤ)))
        have hcomb := ArcWalk.trans hw hq
        convert hcomb using 1
        have := Int.mul_ediv_add_emod w (m : ℤ)
        linarith
      have hr0 : w % (m : ℤ) = 0 := by
        by_contra hne
        have hge : 0 ≤ w % (m : ℤ) := Int.emod_nonneg w (by omega)
        have hlt : w % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos w (by omega)
        let r : ℕ := (w % (m : ℤ)).toNat
        have hr_eq : (r : ℤ) = w % (m : ℤ) := Int.toNat_of_nonneg hge
        exact Nat.find_min h (by omega : r < m) ⟨by omega, hr_eq.symm ▸ hrem⟩
      exact Int.dvd_of_emod_eq_zero hr0
    · have hw0 : w = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq : ((-w).toNat : ℤ) = -w := Int.toNat_of_nonneg (by omega)
          exact h ⟨(-w).toNat, by omega, heq.symm ▸ hw.symm⟩
        · have heq : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by omega)
          exact h ⟨w.toNat, by omega, heq.symm ▸ hw⟩
      rw [hw0]; exact dvd_zero _
  -- Assign a prime `qOf u ≠ p` dividing `mGen u` to EVERY vertex `u : Fin n`!
  have hExQ : ∀ u : Fin n, ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ mGen u := by
    intro u
    by_cases h0 : mGen u = 0
    · rw [h0]
      by_cases hp2 : p = 2
      · exact ⟨3, Nat.prime_three, by omega, dvd_zero 3⟩
      · exact ⟨2, Nat.prime_two, Ne.symm hp2, dvd_zero 2⟩
    · have hpos : 0 < mGen u := Nat.pos_of_ne_zero h0
      have hne : ∀ a : ℕ, mGen u ≠ p ^ a := by
        intro a heq
        have hhas : hasPosW u := by
          by_contra hno
          dsimp only [mGen] at h0
          rw [dite_eq_right hno] at h0
          exact h0 rfl
        have hspec := (Nat.find_spec hhas).2
        have hmEq : Nat.find hhas = mGen u := by dsimp only [mGen]; rw [dite_eq_left hhas]
        rw [hmEq, heq, Nat.cast_pow] at hspec
        exact hNo ⟨u, a, hspec⟩
      exact exists_prime_dvd_ne hp (mGen u) hpos hne
  let qOf (u : Fin n) : ℕ := (hExQ u).choose
  have hqPrime : ∀ u, (qOf u).Prime := fun u => (hExQ u).choose_spec.1
  have hqNeP : ∀ u, qOf u ≠ p := fun u => (hExQ u).choose_spec.2.1
  have hqDvd : ∀ u, qOf u ∣ mGen u := fun u => (hExQ u).choose_spec.2.2
  have : ∀ u : Fin n, NeZero (qOf u) := fun u => ⟨(hqPrime u).ne_zero⟩
  -- Connected components & seam potentials `φ`
  let CanReach (u v : Fin n) : Prop := ∃ w : ℤ, ArcWalk arcs u v w
  have hRefl : ∀ u, CanReach u u := fun u => ⟨0, ArcWalk.nil u⟩
  have hSymm : ∀ {u v}, CanReach u v → CanReach v u := fun ⟨w, h⟩ => ⟨-w, h.symm⟩
  have hTrans : ∀ {u v x}, CanReach u v → CanReach v x → CanReach u x :=
    fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, h₁.trans h₂⟩
  let compSet (u : Fin n) : Finset (Fin n) := Finset.univ.filter (fun v => CanReach u v)
  have hCompNE : ∀ u, (compSet u).Nonempty := fun u => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hRefl u⟩⟩
  let rep (u : Fin n) : Fin n := (compSet u).min' (hCompNE u)
  have hRepEq : ∀ {u v}, CanReach u v → rep u = rep v := by
    intro u v huv
    have hset : compSet u = compSet v := by
      ext x; simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hTrans (hSymm huv) h, fun h => hTrans huv h⟩
    simp [rep, hset]
  have hRepReach : ∀ u, CanReach (rep u) u := fun u =>
    hSymm (Finset.mem_filter.mp (Finset.min'_mem (compSet u) (hCompNE u))).2
  let φ (u : Fin n) : ℤ := Classical.choose (hRepReach u)
  have hφ_walk : ∀ u, ArcWalk arcs (rep u) u (φ u) := fun u => Classical.choose_spec (hRepReach u)
  have hEdgeDvd : ∀ a ∈ arcs, rep a.start = rep a.arcEnd ∧
      (qOf (rep a.start) : ℤ) ∣ (φ a.start + a.arcWinding - φ a.arcEnd) := by
    intro a ha
    have hReach : CanReach a.start a.arcEnd :=
      ⟨a.arcWinding, by simpa using ArcWalk.fwd a ha rfl rfl (ArcWalk.nil _)⟩
    have hreq := hRepEq hReach
    refine ⟨hreq, dvd_trans (Int.ofNat_dvd.mpr (hqDvd (rep a.start))) (hmGen_dvd (rep a.start) _ ?_)⟩
    have h1 := hφ_walk a.start
    have h2 : ArcWalk arcs a.start a.arcEnd a.arcWinding :=
      by simpa using ArcWalk.fwd a ha rfl rfl (ArcWalk.nil _)
    have h3 : ArcWalk arcs a.arcEnd (rep a.start) (-φ a.arcEnd) := hreq ▸ (hφ_walk a.arcEnd).symm
    have htot := (h1.trans h2).trans h3
    convert htot using 1; ring
  -- Nonempty set of all component representatives
  let allReps : Finset (Fin n) := Finset.univ.image rep
  let r₀ : allReps := ⟨rep 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  let parity (b : allReps → Bool) : Bool :=
    (Finset.univ.filter (fun r : allReps => b r = true)).card % 2 == 1
  let EvenBits := {b : allReps → Bool // parity b = false}
  let flipAt (r : allReps) (b : allReps → Bool) : allReps → Bool := Function.update b r (!b r)
  have hFlipInv : ∀ r b, flipAt r (flipAt r b) = b := by
    intro r b; funext s; unfold flipAt
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]
  have hFlipParity : ∀ r b, parity (flipAt r b) = !parity b := by
    intro r b; unfold parity
    by_cases hb : b r = true
    · have hfilt : Finset.univ.filter (fun s : allReps => flipAt r b s = true) =
          (Finset.univ.filter (fun s : allReps => b s = true)).erase r := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipAt]
        by_cases hs : s = r
        · subst hs; simp [hb]
        · simp [hs]
      have hmem : r ∈ Finset.univ.filter (fun s : allReps => b s = true) := by simp [hb]
      have hpos : 1 ≤ (Finset.univ.filter (fun s : allReps => b s = true)).card :=
        Finset.one_le_card.mpr ⟨r, hmem⟩
      rw [hfilt, Finset.card_erase_of_mem hmem]
      set c := (Finset.univ.filter (fun s : allReps => b s = true)).card
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
      · have : (c - 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (c - 1) % 2 = 0 := by omega
        simp [h1, this]
    · have hbf : b r = false := Bool.eq_false_iff.mpr hb
      have hfilt : Finset.univ.filter (fun s : allReps => flipAt r b s = true) =
          insert r (Finset.univ.filter (fun s : allReps => b s = true)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipAt]
        by_cases hs : s = r
        · subst hs; simp [hbf]
        · simp [hs]
      have hnmem : r ∉ Finset.univ.filter (fun s : allReps => b s = true) := by simp [hbf]
      rw [hfilt, Finset.card_insert_of_notMem hnmem]
      set c := (Finset.univ.filter (fun s : allReps => b s = true)).card
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
      · have : (c + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (c + 1) % 2 = 0 := by omega
        simp [h1, this]
  let flipEven (r : allReps) : EvenBits ≃ EvenBits :=
    { toFun := fun b => ⟨flipAt r (flipAt r₀ b.val), by rw [hFlipParity, hFlipParity, b.2]; rfl⟩
      invFun := fun b => ⟨flipAt r₀ (flipAt r b.val), by rw [hFlipParity, hFlipParity, b.2]; rfl⟩
      left_inv := fun b => Subtype.ext (by dsimp only; rw [hFlipInv, hFlipInv])
      right_inv := fun b => Subtype.ext (by dsimp only; rw [hFlipInv, hFlipInv]) }
  let α := EvenBits × (∀ r : allReps, Fin (qOf r.val))
  let shiftOf (b : allReps → Bool) : Equiv.Perm (∀ r : allReps, Fin (qOf r.val)) :=
    { toFun := fun c r => if b r then c r + 1 else c r
      invFun := fun c r => if b r then c r - 1 else c r
      left_inv := fun c => by funext r; dsimp only; split_ifs <;> simp
      right_inv := fun c => by funext r; dsimp only; split_ifs <;> simp }
  let P₁ : Equiv.Perm α :=
    { toFun := fun x => (x.1, shiftOf x.1.val x.2)
      invFun := fun x => (x.1, (shiftOf x.1.val).symm x.2)
      left_inv := fun ⟨b, c⟩ => Prod.ext rfl ((shiftOf b.val).symm_apply_apply c)
      right_inv := fun ⟨b, c⟩ => Prod.ext rfl ((shiftOf b.val).apply_symm_apply c) }
  let P₂ : Equiv.Perm α :=
    { toFun := fun x => (x.1, shiftOf (flipAt r₀ x.1.val) x.2)
      invFun := fun x => (x.1, (shiftOf (flipAt r₀ x.1.val)).symm x.2)
      left_inv := fun ⟨b, c⟩ => Prod.ext rfl ((shiftOf (flipAt r₀ b.val)).symm_apply_apply c)
      right_inv := fun ⟨b, c⟩ => Prod.ext rfl ((shiftOf (flipAt r₀ b.val)).apply_symm_apply c) }
  let σ (r : allReps) : Equiv.Perm α :=
    { toFun := fun x => (flipEven r x.1, x.2)
      invFun := fun x => ((flipEven r).symm x.1, x.2)
      left_inv := fun ⟨b, c⟩ => Prod.ext ((flipEven r).symm_apply_apply b) rfl
      right_inv := fun ⟨b, c⟩ => Prod.ext ((flipEven r).apply_symm_apply b) rfl }
  have hZpowShift : ∀ (b : allReps → Bool) (z : ℤ) (c : ∀ r : allReps, Fin (qOf r.val)) (r : allReps),
      ((shiftOf b) ^ z) c r = if b r then c r + finInt (qOf r.val) z else c r := by
    intro b z c r
    have hNat : ∀ (k : ℕ) (c' : ∀ r : allReps, Fin (qOf r.val)) (r' : allReps),
        ((shiftOf b) ^ k) c' r' = if b r' then c' r' + finNat (qOf r'.val) k else c' r' := by
      intro k; induction k with
      | zero => intro c' r'; simp
      | succ k ih =>
        intro c' r'
        rw [pow_succ', Equiv.Perm.mul_apply]
        dsimp only [shiftOf, Equiv.coe_fn_mk]
        rw [ih]
        by_cases hb : b r' = true
        · simp only [hb, ↓reduceIte, finNat_add, finNat_one, add_assoc]
        · simp [hb]
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · simpa [finInt_natCast] using hNat k c r
    · rw [zpow_neg, zpow_natCast]
      have hinv : ((shiftOf b ^ k)⁻¹) c r = if b r then c r - finNat (qOf r.val) k else c r := by
        let d : ∀ s : allReps, Fin (qOf s.val) :=
          fun s => if b s then c s - finNat (qOf s.val) k else c s
        have hd : (shiftOf b ^ k) d = c := by
          funext s; rw [hNat k d s]; dsimp only [d]; split_ifs <;> simp
        exact congrFun (Equiv.Perm.inv_eq_iff_eq.mpr hd.symm) r
      rw [hinv, finInt_neg_natCast]; split_ifs <;> simp [sub_eq_add_neg]
  have hP1Pow : ∀ (z : ℤ) (x : α), (P₁ ^ z) x = (x.1, ((shiftOf x.1.val) ^ z) x.2) := by
    have hNat : ∀ (k : ℕ) (y : α), (P₁ ^ k) y = (y.1, ((shiftOf y.1.val) ^ k) y.2) := by
      intro k; induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y; rw [pow_succ', Equiv.Perm.mul_apply, ih]
        dsimp only [P₁, Equiv.coe_fn_mk]; congr 1; rw [pow_succ', Equiv.Perm.mul_apply]
    intro z x
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · exact hNat k x
    · rw [zpow_neg, zpow_natCast]; apply Equiv.Perm.inv_eq_iff_eq.mpr; rw [hNat k]; ext <;> simp
  have hP2Pow : ∀ (z : ℤ) (x : α), (P₂ ^ z) x = (x.1, ((shiftOf (flipAt r₀ x.1.val)) ^ z) x.2) := by
    have hNat : ∀ (k : ℕ) (y : α), (P₂ ^ k) y = (y.1, ((shiftOf (flipAt r₀ y.1.val)) ^ k) y.2) := by
      intro k; induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y; rw [pow_succ', Equiv.Perm.mul_apply, ih]
        dsimp only [P₂, Equiv.coe_fn_mk]; congr 1; rw [pow_succ', Equiv.Perm.mul_apply]
    intro z x
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · exact hNat k x
    · rw [zpow_neg, zpow_natCast]; apply Equiv.Perm.inv_eq_iff_eq.mpr; rw [hNat k]; ext <;> simp
  have hConjPow : ∀ (r : allReps) (z : ℤ), (qOf r.val : ℤ) ∣ z →
      (σ r).symm.trans ((P₂ ^ z).trans (σ r)) = P₁ ^ z := by
    intro r z ⟨k, hk⟩
    subst hk
    ext ⟨b, c⟩
    · simp [σ, hP2Pow, hP1Pow]
    · rename_i s
      simp only [Equiv.trans_apply, σ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        hP2Pow, hP1Pow, hZpowShift]
      have hbit : flipAt r₀ ((flipEven r).symm b).val = flipAt r b.val := by
        dsimp only [flipEven]; exact hFlipInv r₀ (flipAt r b.val)
      rw [hbit]
      by_cases hsr : s = r
      · subst hsr; simp [finInt_self_mul]
      · simp [flipAt, hsr]
  -- Define vertex gauges `G₂ u := P₂^(-φ u) ∘ σ(rep u) ∘ P₁^(φ u)` (applied left-to-right via `trans`).
  let repSub (u : Fin n) : allReps := ⟨rep u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
  let G₂ (u : Fin n) : Equiv.Perm α :=
    (P₂ ^ (-φ u)).trans ((σ (repSub u)).trans (P₁ ^ (φ u)))
  let perm₁ : Fin n → Equiv.Perm α := gaugedCyclePerm P₁ (fun _ => Equiv.refl α)
  let perm₂ : Fin n → Equiv.Perm α := gaugedCyclePerm P₂ G₂
  let T₁ := permSiteTensorK K perm₁
  let T₂ := permSiteTensorK K perm₂
  intro hEnt
  have hPremEq : ∀ q ∈ openArcPremSet arcs,
      evalSubTNK (cycleInc n) T₁ q.1 q.2 = evalSubTNK (cycleInc n) T₂ q.1 q.2 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    have hCompEq : composePerm perm₁ a.start a.len = composePerm perm₂ a.start a.len := by
      rw [composePerm_gaugedCyclePerm_arc hn P₁ (fun _ => Equiv.refl α) a,
          composePerm_gaugedCyclePerm_arc hn P₂ G₂ a]
      rcases hEdgeDvd a ha with ⟨hRep, hDvd⟩
      have hRepSub : repSub a.arcEnd = repSub a.start := Subtype.ext hRep.symm
      set r := repSub a.start
      have hMid : ∀ (T : Equiv.Perm α),
          (if a.arcWinding = 1 then T else Equiv.refl α) = T ^ a.arcWinding := by
        intro T; unfold OpenArc.arcWinding
        by_cases hle : n ≤ a.start.val + a.len
        · simp [hle]
        · simp [hle]; rfl
      rw [hMid P₁, hMid P₂]
      have hConj := hConjPow r (φ a.start + a.arcWinding - φ a.arcEnd) hDvd
      have hPermSymm : ∀ (P : Equiv.Perm α) (z : ℤ), (P ^ (-z)).symm = P ^ z := fun P z => by
        change (P ^ (-z))⁻¹ = P ^ z; rw [zpow_neg, inv_inv]
      have hPermSymm' : ∀ (P : Equiv.Perm α) (z : ℤ), (P ^ z).symm = P ^ (-z) := fun P z => by
        change (P ^ z)⁻¹ = P ^ (-z); rw [zpow_neg]
      have hInvG : (G₂ a.start).symm = (P₁ ^ (-φ a.start)).trans ((σ r).symm.trans (P₂ ^ (φ a.start))) := by
        dsimp only [G₂, r]
        rw [Equiv.symm_trans, Equiv.symm_trans, hPermSymm, hPermSymm', Equiv.trans_assoc]
      apply Equiv.ext; intro x
      symm
      rw [hInvG]
      dsimp only [G₂]; rw [hRepSub]
      simp only [Equiv.trans_apply, Equiv.refl_symm, Equiv.refl_apply]
      have hP2comb : ∀ y, (P₂ ^ (-φ a.arcEnd)) ((P₂ ^ a.arcWinding) ((P₂ ^ φ a.start) y)) =
          (P₂ ^ (φ a.start + a.arcWinding - φ a.arcEnd)) y := by
        intro y
        have h1 : P₂ ^ (-φ a.arcEnd) * P₂ ^ a.arcWinding * P₂ ^ φ a.start =
            P₂ ^ (φ a.start + a.arcWinding - φ a.arcEnd) := by
          rw [← zpow_add, ← zpow_add]; congr 1; ring
        have h2 := Equiv.Perm.ext_iff.mp h1 y
        simpa [Equiv.Perm.mul_apply] using h2
      rw [hP2comb]
      have h3 := Equiv.Perm.ext_iff.mp hConj ((P₁ ^ (-φ a.start)) x)
      simp only [Equiv.trans_apply] at h3
      rw [h3]
      have hP1comb : P₁ ^ φ a.arcEnd * P₁ ^ (φ a.start + a.arcWinding - φ a.arcEnd) * P₁ ^ (-φ a.start) =
          P₁ ^ a.arcWinding := by
        rw [← zpow_add, ← zpow_add]; congr 1; ring
      have h4 := Equiv.Perm.ext_iff.mp hP1comb x
      simpa [Equiv.Perm.mul_apply] using h4
    funext x
    let x₀ : α := x ⟨a.start, by simp [OpenArc.arcBoundary]⟩
    let y₀ : α := x ⟨a.arcEnd, by simp [OpenArc.arcBoundary]⟩
    have hxEq : x = (fun l =>
        if h : l.val = a.start then h ▸ x₀
        else (by
          have hm : l.val = a.start ∨ l.val = a.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
          exact hm.resolve_left h) ▸ y₀) := by
      funext ⟨lv, hlv⟩
      by_cases h1 : lv = a.start
      · subst h1; simp [x₀]
      · have h2 : lv = a.arcEnd := (by simpa [OpenArc.arcBoundary] using hlv : lv = a.start ∨ lv = a.arcEnd).resolve_left h1
        subst h2; simp [h1, y₀]
    rw [hxEq, ← evalSubTNK_openArc_eq_arcMapK hn T₁ a x₀ y₀,
        ← evalSubTNK_openArc_eq_arcMapK hn T₂ a x₀ y₀,
        arcMapK_permSiteTensorK hn perm₁, arcMapK_permSiteTensorK hn perm₂, hCompEq]
  have hFull := congrFun (hEnt (fun _ => α) T₁ T₂ hPremEq) emptyLegAssign
  rw [evalFullTNK_permSiteTensorK hn perm₁, evalFullTNK_permSiteTensorK hn perm₂,
      composePerm_gaugedCyclePerm_full hn P₁, composePerm_gaugedCyclePerm_full hn P₂] at hFull
  -- Count fixed points of `P₁` (= `∏ q_r`) and of `(G₂ 0)⁻¹ ∘ P₂ ∘ G₂ 0` (= `0`)!
  have hFix2 : (Finset.univ.filter (fun x : α => ((G₂ 0).symm.trans (P₂.trans (G₂ 0))) x = x)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hfix
    have hfix' : P₂ ((G₂ 0).symm x) = (G₂ 0).symm x := by
      have := congrArg (G₂ 0).symm hfix
      simpa [Equiv.trans_apply] using this
    set y := (G₂ 0).symm x
    have hOdd : parity (flipAt r₀ y.1.val) = true := by rw [hFlipParity, y.1.2]; rfl
    have hExTrue : ∃ r : allReps, flipAt r₀ y.1.val r = true := by
      by_contra hall; push Not at hall
      have hEmp : Finset.univ.filter (fun r : allReps => flipAt r₀ y.1.val r = true) = ∅ := by
        ext r; simp [hall r]
      dsimp only [parity] at hOdd
      rw [hEmp] at hOdd
      simp at hOdd
    rcases hExTrue with ⟨r, hr⟩
    have hC := congrFun (congrArg Prod.snd hfix') r
    simp only [P₂, Equiv.coe_fn_mk, shiftOf, hr, ↓reduceIte] at hC
    have h1 : (1 : Fin (qOf r.val)) = 0 := by
      have := add_left_cancel (hC.trans (add_zero (y.2 r)).symm)
      exact this
    have hv := congrArg Fin.val h1
    have hq2 : 2 ≤ qOf r.val := (hqPrime r.val).two_le
    have hv1 : (1 : Fin (qOf r.val)).val = 1 := by
      rw [← finNat_one, finNat_val, Nat.mod_eq_of_lt (by omega)]
    rw [hv1, Fin.val_zero] at hv; omega
  have hFix1 : (Finset.univ.filter (fun x : α => ((Equiv.refl α).symm.trans (P₁.trans (Equiv.refl α))) x = x)).card =
      ∏ r : allReps, qOf r.val := by
    let b0 : EvenBits := ⟨fun _ => false, by simp [parity]⟩
    have hSet : Finset.univ.filter (fun x : α => ((Equiv.refl α).symm.trans (P₁.trans (Equiv.refl α))) x = x) =
        Finset.univ.image (fun c : ∀ r : allReps, Fin (qOf r.val) => (b0, c)) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Equiv.trans_apply, Equiv.refl_symm, Equiv.refl_apply]
      rcases x with ⟨b, c⟩
      constructor
      · intro hfix
        have hb0 : b = b0 := by
          apply Subtype.ext; funext r
          by_contra hne
          have hbt : b.val r = true := by
            cases h : b.val r
            · exact absurd h hne
            · rfl
          have hC := congrFun (congrArg Prod.snd hfix) r
          simp only [P₁, Equiv.coe_fn_mk, shiftOf, hbt, ↓reduceIte] at hC
          have h1 : (1 : Fin (qOf r.val)) = 0 := add_left_cancel (hC.trans (add_zero (c r)).symm)
          have hv := congrArg Fin.val h1
          have hq2 : 2 ≤ qOf r.val := (hqPrime r.val).two_le
          have hv1 : (1 : Fin (qOf r.val)).val = 1 := by
            rw [← finNat_one, finNat_val, Nat.mod_eq_of_lt (by omega)]
          rw [hv1, Fin.val_zero] at hv; omega
        exact ⟨c, Prod.ext hb0.symm rfl⟩
      · rintro ⟨c', hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        apply Prod.ext rfl; funext r; simp [P₁, shiftOf, b0]
    rw [hSet, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_pi]
    apply Finset.prod_congr rfl; intro r _; exact Fintype.card_fin _
  rw [hFix1, hFix2, Nat.cast_zero, Nat.cast_prod] at hFull
  have hNe0 : (∏ r : allReps, (qOf r.val : K)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r _ hzero
    have hdvd : p ∣ qOf r.val := (CharP.cast_eq_zero_iff K p _).mp hzero
    exact hqNeP r.val (((Nat.prime_dvd_prime_iff_eq hp (hqPrime r.val)).mp hdvd).symm)
  exact hNe0 hFull

/-- **HEADLINE THEOREM 1D (`cycle_openArc_entailsK_iff_pPowerWinding`):**
Complete characteristic-`p` single-cycle open-arc dichotomy (`14a.md` §§1–2):
for `n ≥ 3`, prime `p`, and any field `K` of characteristic `p`, an open-arc family entails the full
contraction over `K` (for arbitrary singular site matrices) **if and only if** some component of the
boundary graph has a closed walk of winding `p ^ a`. -/
theorem cycle_openArc_entailsK_iff_pPowerWinding
    (K : Type) [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime] [CharP K p]
    (hn : 3 ≤ n) (arcs : Finset (OpenArc n)) :
    HyperTNEntailsK K (cycleInc n) (openArcPremSet arcs) ↔
      ∃ u : Fin n, ∃ a : ℕ, ArcWalk arcs u u ((p : ℤ) ^ a) :=
  ⟨fun hEnt => by
    by_contra hNo
    exact cycle_openArc_not_entailsK_of_no_pPowerWinding K (by omega) arcs hNo hEnt,
   cycle_openArc_entailsK_of_pPowerWinding K (by omega) arcs⟩

/-! ### 1d. Concrete `C₃` Winding-2 Witness (`14a.md` §2) -/

/-- All three length-2 open arcs on `C₃` (winding gcd `2`). -/
def c3Winding2Arcs : Finset (OpenArc 3) :=
  {⟨0, 2, by omega, by omega⟩, ⟨1, 2, by omega, by omega⟩, ⟨2, 2, by omega, by omega⟩}

/-- On `C₃`, the three length-2 arcs entail the full contraction over EVERY field of characteristic `2`. -/
theorem c3_winding2_entails_char2 (K : Type) [Field K] [CharP K 2] :
    HyperTNEntailsK K (cycleInc 3) (openArcPremSet c3Winding2Arcs) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine cycle_openArc_entailsK_of_pPowerWinding K (by omega) c3Winding2Arcs ⟨0, 1, ?_⟩
  let a0 : OpenArc 3 := ⟨0, 2, by omega, by omega⟩
  let a1 : OpenArc 3 := ⟨1, 2, by omega, by omega⟩
  let a2 : OpenArc 3 := ⟨2, 2, by omega, by omega⟩
  have h0 : a0 ∈ c3Winding2Arcs := by simp [c3Winding2Arcs, a0]
  have h1 : a1 ∈ c3Winding2Arcs := by simp [c3Winding2Arcs, a1]
  have h2 : a2 ∈ c3Winding2Arcs := by simp [c3Winding2Arcs, a2]
  have hw := ArcWalk.fwd a0 h0 rfl (by dsimp only [a0]; decide : a0.arcEnd = 2)
    (ArcWalk.fwd a2 h2 rfl (by dsimp only [a2]; decide : a2.arcEnd = 1)
      (ArcWalk.fwd a1 h1 rfl (by dsimp only [a1]; decide : a1.arcEnd = 0)
        (ArcWalk.nil 0)))
  have hsum : a0.arcWinding + (a2.arcWinding + (a1.arcWinding + 0)) = (2 : ℤ) ^ 1 := by
    dsimp only [a0, a1, a2]; decide
  rwa [hsum] at hw

/-- On `C₃`, the three length-2 arcs do NOT entail the full contraction over ANY field `K` with
`(2 : K) ≠ 0` (covering characteristic `0` and every odd prime characteristic `p` via the
2-dimensional `{I₂, swap}` permutation twin with targets `2 ≠ 0`). -/
theorem c3_winding2_not_entails_charNe2 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ HyperTNEntailsK K (cycleInc 3) (openArcPremSet c3Winding2Arcs) := by
  intro hEnt
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsw2 : sw.trans sw = Equiv.refl (Fin 2) := by
    ext x; fin_cases x <;> decide
  let perm₁ : Fin 3 → Equiv.Perm (Fin 2) := fun _ => Equiv.refl (Fin 2)
  let perm₂ : Fin 3 → Equiv.Perm (Fin 2) := fun _ => sw
  let T₁ := permSiteTensorK K perm₁
  let T₂ := permSiteTensorK K perm₂
  have hPremEq : ∀ q ∈ openArcPremSet c3Winding2Arcs,
      evalSubTNK (cycleInc 3) T₁ q.1 q.2 = evalSubTNK (cycleInc 3) T₂ q.1 q.2 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    have hlen2 : a.len = 2 := by
      simp only [c3Winding2Arcs, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> rfl
    have hComp : composePerm perm₁ a.start a.len = composePerm perm₂ a.start a.len := by
      rw [hlen2]
      dsimp only [composePerm, perm₁, perm₂]
      ext x; simp [hsw2]
    funext x
    let x₀ : Fin 2 := x ⟨a.start, by simp [OpenArc.arcBoundary]⟩
    let y₀ : Fin 2 := x ⟨a.arcEnd, by simp [OpenArc.arcBoundary]⟩
    have hxEq : x = (fun l =>
        if h : l.val = a.start then h ▸ x₀
        else (by
          have hm : l.val = a.start ∨ l.val = a.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
          exact hm.resolve_left h) ▸ y₀) := by
      funext ⟨lv, hlv⟩
      by_cases h1 : lv = a.start
      · subst h1; simp [x₀]
      · have h2' : lv = a.arcEnd :=
          (by simpa [OpenArc.arcBoundary] using hlv : lv = a.start ∨ lv = a.arcEnd).resolve_left h1
        subst h2'; simp [h1, y₀]
    rw [hxEq, ← evalSubTNK_openArc_eq_arcMapK (by omega) T₁ a x₀ y₀,
        ← evalSubTNK_openArc_eq_arcMapK (by omega) T₂ a x₀ y₀,
        arcMapK_permSiteTensorK (by omega) perm₁, arcMapK_permSiteTensorK (by omega) perm₂, hComp]
  have hFull := congrFun (hEnt (fun _ => Fin 2) T₁ T₂ hPremEq) emptyLegAssign
  rw [evalFullTNK_permSiteTensorK (by omega) perm₁,
      evalFullTNK_permSiteTensorK (by omega) perm₂] at hFull
  have hC1 : (Finset.univ.filter (fun x : Fin 2 => composePerm perm₁ 0 3 x = x)).card = 2 := by
    decide
  have hC2 : (Finset.univ.filter (fun x : Fin 2 => composePerm perm₂ 0 3 x = x)).card = 0 := by
    decide
  rw [hC1, hC2] at hFull
  exact h2 (by simpa using hFull)

end CharPCycleDichotomy


/-! ==========================================================================
## Part 2 — Pure Syntactic `GenInvTNEq` Compilation (`14a.md` §3, `14a-closed-lobe-syntax.md`, `14a-cycle-strip.md`)
========================================================================== -/

section PureSyntacticCompilation

open scoped BigOperators

/-! ### 2a. General `GenInvTNEq` Combinators, Monochromatic Switches, and Hypergraph Transport -/

section GenInvCombinators

variable {E L : Type} [DecidableEq E] [DecidableEq L]

private lemma finset_sdiff_sdiff {α : Type} [DecidableEq α] (s t u : Finset α) :
    (s \ t) \ u = s \ (t ∪ u) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

/-- Monotonicity of `GenInvTNEq` in the premise set. -/
lemma GenInvTNEq.mono {inc : E → Finset L} {Prem₁ Prem₂ : Finset (Finset E × Finset L)}
    (hSub : Prem₁ ⊆ Prem₂) {S : Finset L} {e₁ e₂ : TNExpr inc S}
    (h : GenInvTNEq inc Prem₁ e₁ e₂) : GenInvTNEq inc Prem₂ e₁ e₂ := by
  induction h with
  | refl e => exact .refl e
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cast_congr h _ ih => exact .cast_congr h ih
  | cast_rfl e => exact .cast_rfl e
  | cast_cast h₁ h₂ e => exact .cast_cast h₁ h₂ e
  | mul_congr _ _ ih₁ ih₂ => exact .mul_congr ih₁ ih₂
  | sumOut_congr W _ ih => exact .sumOut_congr W ih
  | genInv_congr hRC hS₁C hRS₂ h12 _ _ _ ih₁ ih₂ ih₃ =>
      exact .genInv_congr hRC hS₁C hRS₂ h12 ih₁ ih₂ ih₃
  | mul_comm a b => exact .mul_comm a b
  | mul_assoc a b c => exact .mul_assoc a b c
  | mul_one a => exact .mul_one a
  | sumOut_empty e => exact .sumOut_empty e
  | sumOut_sumOut W₁ W₂ e => exact .sumOut_sumOut W₁ W₂ e
  | sumOut_mul_pull_left W hd a b => exact .sumOut_mul_pull_left W hd a b
  | sumOut_cast h W e => exact .sumOut_cast h W e
  | mul_cast_left h a b => exact .mul_cast_left h a b
  | mul_cast_right h a b => exact .mul_cast_right h a b
  | premiseSwap hP hO => exact .premiseSwap (hSub hP) hO
  | genInv_self hRC body => exact .genInv_self hRC body
  | genInv_mul_left hRC hS₁C hRS₂ h12 hUC hUS₂ u e₁ body e₂ =>
      exact .genInv_mul_left hRC hS₁C hRS₂ h12 hUC hUS₂ u e₁ body e₂
  | genInv_mul_right hRC hS₁C hRS₂ h12 hRV hS₁V e₁ body e₂ v =>
      exact .genInv_mul_right hRC hS₁C hRS₂ h12 hRV hS₁V e₁ body e₂ v
  | genInv_sumOut_left hRC hS₁C hRS₂ h12 W hWC hWS₂ e₁ body e₂ =>
      exact .genInv_sumOut_left hRC hS₁C hRS₂ h12 W hWC hWS₂ e₁ body e₂
  | genInv_sumOut_right hRC hS₁C hRS₂ h12 W hWR hWS₁ e₁ body e₂ =>
      exact .genInv_sumOut_right hRC hS₁C hRS₂ h12 W hWR hWS₁ e₁ body e₂

lemma sumOut_cast_set {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S W₁ W₂ T : Finset L} (hW : W₁ = W₂) (h1 : S \ W₁ = T) (h2 : S \ W₂ = T)
    (e : TNExpr inc S) :
    GenInvTNEq inc Prem (.cast h1 (.sumOut W₁ e)) (.cast h2 (.sumOut W₂ e)) := by
  subst hW; exact .refl _

lemma genInvContr_cast_S1 {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S₁ S₁' S₂ R C T : Finset L} (hS : S₁ = S₁')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hS₁'C : Disjoint S₁' C) (h12' : Disjoint S₁' S₂)
    (h1 : S₁ ∪ S₂ = T) (h2 : S₁' ∪ S₂ = T)
    (e₁ : TNExpr inc (S₁ ∪ C)) (body : TNExpr inc (R ∪ C)) (e₂ : TNExpr inc (R ∪ S₂)) :
    GenInvTNEq inc Prem
      (.cast h1 (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast h2 (.genInvContr hRC hS₁'C hRS₂ h12' (.cast (by rw [hS]) e₁) body e₂)) := by
  subst hS
  exact .cast_congr h1 (.genInv_congr hRC hS₁C hRS₂ h12 (GenInvTNEq.cast_rfl e₁).symm (.refl _) (.refl _))

lemma genInvContr_cast_S2 {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S₁ S₂ S₂' R C T : Finset L} (hS : S₂ = S₂')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hRS₂' : Disjoint R S₂') (h12' : Disjoint S₁ S₂')
    (h1 : S₁ ∪ S₂ = T) (h2 : S₁ ∪ S₂' = T)
    (e₁ : TNExpr inc (S₁ ∪ C)) (body : TNExpr inc (R ∪ C)) (e₂ : TNExpr inc (R ∪ S₂)) :
    GenInvTNEq inc Prem
      (.cast h1 (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast h2 (.genInvContr hRC hS₁C hRS₂' h12' e₁ body (.cast (by rw [hS]) e₂))) := by
  subst hS
  exact .cast_congr h1 (.genInv_congr hRC hS₁C hRS₂ h12 (.refl _) (.refl _) (GenInvTNEq.cast_rfl e₂).symm)

/-- Product expression of a list of factor blocks with per-site coloring `c : E → Bool`. -/
def listProdExprMixed (inc : E → Finset L) (c : E → Bool) :
    (l : List E) → TNExpr inc (l.toFinset.biUnion inc)
  | [] => .cast (by simp) .one
  | e :: es =>
      .cast (by ext v; simp [Finset.mem_biUnion]) (.mul (.factor e (c e)) (listProdExprMixed inc c es))

/-- Product expression over a `Finset E` with per-site coloring `c : E → Bool`. -/
noncomputable def finsetProdExprMixed (inc : E → Finset L) (A : Finset E) (c : E → Bool) :
    TNExpr inc (A.biUnion inc) :=
  .cast (by rw [Finset.toList_toFinset]) (listProdExprMixed inc c A.toList)

/-- Full scalar contraction expression with per-site coloring `c : E → Bool`. -/
noncomputable def fullExprMixed [Fintype E] (inc : E → Finset L) (c : E → Bool) : TNExpr inc ∅ :=
  .cast (Finset.sdiff_sdiff_eq_self (Finset.empty_subset _))
    (.sumOut (((Finset.univ : Finset E).biUnion inc) \ ∅)
      (finsetProdExprMixed inc Finset.univ c))

lemma listProdExprMixed_congr {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {c₁ c₂ : E → Bool} :
    ∀ (l : List E), (∀ e ∈ l, c₁ e = c₂ e) →
      GenInvTNEq inc Prem (listProdExprMixed inc c₁ l) (listProdExprMixed inc c₂ l)
  | [], _ => .refl _
  | a :: es, h => by
      have ha : c₁ a = c₂ a := h a (List.mem_cons_self ..)
      have hes : ∀ e ∈ es, c₁ e = c₂ e := fun e he => h e (List.mem_cons_of_mem a he)
      dsimp only [listProdExprMixed]
      rw [ha]
      exact .cast_congr _ (.mul_congr (.refl _) (listProdExprMixed_congr es hes))

lemma listProdExprMixed_const {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (b : Bool) :
    ∀ (l : List E),
      GenInvTNEq inc Prem (listProdExprMixed inc (fun _ => b) l) (listProdExpr inc b l)
  | [] => .refl _
  | a :: es => by
      dsimp only [listProdExprMixed, listProdExpr]
      exact .cast_congr _ (.mul_congr (.refl _) (listProdExprMixed_const b es))

lemma finsetProdExprMixed_congr {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {A : Finset E} {c₁ c₂ : E → Bool} (h : ∀ e ∈ A, c₁ e = c₂ e) :
    GenInvTNEq inc Prem (finsetProdExprMixed inc A c₁) (finsetProdExprMixed inc A c₂) :=
  .cast_congr _ (listProdExprMixed_congr A.toList (fun e he => h e (Finset.mem_toList.mp he)))

lemma finsetProdExprMixed_const {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (A : Finset E) (b : Bool) :
    GenInvTNEq inc Prem (finsetProdExprMixed inc A (fun _ => b)) (finsetProdExpr inc A b) :=
  .cast_congr _ (listProdExprMixed_const b A.toList)

lemma fullExprMixed_const [Fintype E] {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (b : Bool) :
    GenInvTNEq inc Prem (fullExprMixed inc (fun _ => b)) (fullExpr inc b) :=
  .cast_congr _ (.sumOut_congr _ (finsetProdExprMixed_const Finset.univ b))

lemma listProdExprMixed_perm {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (c : E → Bool) {l₁ l₂ : List E} (hp : l₁.Perm l₂) :
    GenInvTNEq inc Prem (listProdExprMixed inc c l₁)
      (.cast (by congr 1; ext e; simp [hp.mem_iff]) (listProdExprMixed inc c l₂)) := by
  induction hp with
  | nil => exact (GenInvTNEq.cast_rfl _).symm
  | @cons a l₁ l₂ hp ih =>
    have heq : l₁.toFinset.biUnion inc = l₂.toFinset.biUnion inc := by
      congr 1; ext e; simp [hp.mem_iff]
    dsimp only [listProdExprMixed]
    have hstep1 : GenInvTNEq inc Prem
        (.mul (.factor a (c a)) (listProdExprMixed inc c l₁))
        (.mul (.factor a (c a)) (.cast heq.symm (listProdExprMixed inc c l₂))) :=
      .mul_congr (.refl _) ih
    have hstep2 := GenInvTNEq.mul_cast_right (inc := inc) (Prem := Prem)
      heq.symm (.factor a (c a)) (listProdExprMixed inc c l₂)
    have hbl₁ : inc a ∪ l₁.toFinset.biUnion inc = (a :: l₁).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have hbl₂ : inc a ∪ l₂.toFinset.biUnion inc = (a :: l₂).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have htop : (a :: l₂).toFinset.biUnion inc = (a :: l₁).toFinset.biUnion inc := by
      congr 1; ext e; simp [hp.mem_iff]
    exact ((GenInvTNEq.cast_congr hbl₁ (hstep1.trans hstep2)).trans
      (.cast_cast (by rw [heq]) hbl₁ _)).trans (GenInvTNEq.cast_cast hbl₂ htop _).symm
  | @swap b a l =>
    dsimp only [listProdExprMixed]
    have hbl : inc b ∪ l.toFinset.biUnion inc = (b :: l).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have hal : inc a ∪ l.toFinset.biUnion inc = (a :: l).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have h1 : GenInvTNEq inc Prem
        (.mul (.factor a (c a)) (.cast hbl (.mul (.factor b (c b)) (listProdExprMixed inc c l))))
        (.cast (by rw [hbl]) (.mul (.factor a (c a)) (.mul (.factor b (c b)) (listProdExprMixed inc c l)))) :=
      .mul_cast_right hbl _ _
    have h2 := GenInvTNEq.mul_swap_left (inc := inc) (Prem := Prem)
      (.factor a (c a)) (.factor b (c b)) (listProdExprMixed inc c l)
    have h3 : GenInvTNEq inc Prem
        (.mul (.factor b (c b)) (.cast hal (.mul (.factor a (c a)) (listProdExprMixed inc c l))))
        (.cast (by rw [hal]) (.mul (.factor b (c b)) (.mul (.factor a (c a)) (listProdExprMixed inc c l)))) :=
      .mul_cast_right hal _ _
    have htop₁ : inc a ∪ (b :: l).toFinset.biUnion inc = (a :: b :: l).toFinset.biUnion inc := by
      conv_rhs => rw [List.toFinset_cons, Finset.biUnion_insert]
    have htop₂ : inc b ∪ (a :: l).toFinset.biUnion inc = (b :: a :: l).toFinset.biUnion inc := by
      conv_rhs => rw [List.toFinset_cons, Finset.biUnion_insert]
    have hpermSet : (b :: a :: l).toFinset.biUnion inc = (a :: b :: l).toFinset.biUnion inc := by
      ext v; simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ⟨e, rfl | rfl | he, hv⟩
        · exact ⟨e, Or.inr (Or.inl rfl), hv⟩
        · exact ⟨e, Or.inl rfl, hv⟩
        · exact ⟨e, Or.inr (Or.inr he), hv⟩
      · rintro ⟨e, rfl | rfl | he, hv⟩
        · exact ⟨e, Or.inr (Or.inl rfl), hv⟩
        · exact ⟨e, Or.inl rfl, hv⟩
        · exact ⟨e, Or.inr (Or.inr he), hv⟩
    have hchain : GenInvTNEq inc Prem
        (.cast htop₁ (.mul (.factor a (c a)) (.cast hbl (.mul (.factor b (c b)) (listProdExprMixed inc c l)))))
        (.cast (by rw [← htop₁, ← hbl]; ext v; simp only [Finset.mem_union]; tauto)
          (.mul (.factor b (c b)) (.mul (.factor a (c a)) (listProdExprMixed inc c l)))) :=
      ((GenInvTNEq.cast_congr htop₁ (h1.trans (.cast_congr _ h2))).trans
        ((GenInvTNEq.cast_congr htop₁ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))
    have hback : GenInvTNEq inc Prem
        (.cast hpermSet (.cast htop₂ (.mul (.factor b (c b)) (.cast hal (.mul (.factor a (c a)) (listProdExprMixed inc c l))))))
        (.cast (by rw [← htop₁, ← hbl]; ext v; simp only [Finset.mem_union]; tauto)
          (.mul (.factor b (c b)) (.mul (.factor a (c a)) (listProdExprMixed inc c l)))) :=
      ((GenInvTNEq.cast_congr hpermSet ((GenInvTNEq.cast_congr htop₂ h3).trans (.cast_cast _ _ _))).trans
        (.cast_cast _ _ _))
    exact hchain.trans hback.symm
  | @trans l₁ l₂ l₃ hp₁₂ hp₂₃ ih₁₂ ih₂₃ =>
    exact ih₁₂.trans ((GenInvTNEq.cast_congr _ ih₂₃).trans (.cast_cast _ _ _))

lemma listProdExprMixed_append {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (c : E → Bool) :
    ∀ (l₁ l₂ : List E),
      GenInvTNEq inc Prem (listProdExprMixed inc c (l₁ ++ l₂))
        (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
          (.mul (listProdExprMixed inc c l₁) (listProdExprMixed inc c l₂)))
  | [], l₂ => by
      dsimp only [List.nil_append, listProdExprMixed]
      have h1 := GenInvTNEq.mul_one (inc := inc) (Prem := Prem) (listProdExprMixed inc c l₂)
      have h2 := GenInvTNEq.mul_comm (inc := inc) (Prem := Prem) (.one) (listProdExprMixed inc c l₂)
      have h3 := GenInvTNEq.mul_cast_left (inc := inc) (Prem := Prem)
        (by simp : (∅ : Finset L) = ([] : List E).toFinset.biUnion inc) .one (listProdExprMixed inc c l₂)
      have h0 : GenInvTNEq inc Prem
          (.cast (by simp : ([] : List E).toFinset.biUnion inc ∪ l₂.toFinset.biUnion inc = l₂.toFinset.biUnion inc)
            (.mul (.cast (by simp : (∅ : Finset L) = ([] : List E).toFinset.biUnion inc) .one)
              (listProdExprMixed inc c l₂)))
          (listProdExprMixed inc c l₂) :=
        ((GenInvTNEq.cast_congr _ (h3.trans (.cast_congr _ (h2.trans (.cast_congr _ h1))))).trans
          ((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans
            (.cast_cast _ _ _))).trans (.cast_cast _ _ _))).trans (.cast_rfl _)
      exact h0.symm
  | a :: es, l₂ => by
      dsimp only [List.cons_append, listProdExprMixed]
      have ih := listProdExprMixed_append (inc := inc) (Prem := Prem) c es l₂
      have h1 : GenInvTNEq inc Prem
          (.mul (.factor a (c a)) (listProdExprMixed inc c (es ++ l₂)))
          (.cast _ (.mul (.factor a (c a)) (.mul (listProdExprMixed inc c es) (listProdExprMixed inc c l₂)))) :=
        (GenInvTNEq.mul_congr (.refl _) ih).trans (.mul_cast_right _ _ _)
      have h2 := GenInvTNEq.mul_assoc_symm (inc := inc) (Prem := Prem)
        (.factor a (c a)) (listProdExprMixed inc c es) (listProdExprMixed inc c l₂)
      have haes : inc a ∪ es.toFinset.biUnion inc = (a :: es).toFinset.biUnion inc := by
        conv_rhs => rw [List.toFinset_cons, Finset.biUnion_insert]
      have htopL : inc a ∪ (es ++ l₂).toFinset.biUnion inc = (a :: (es ++ l₂)).toFinset.biUnion inc := by
        conv_rhs => rw [List.toFinset_cons, Finset.biUnion_insert]
      have htopR : (a :: es).toFinset.biUnion inc ∪ l₂.toFinset.biUnion inc = (a :: (es ++ l₂)).toFinset.biUnion inc := by
        rw [← List.cons_append, List.toFinset_append, Finset.union_biUnion]
      have h3 : GenInvTNEq inc Prem
          (.mul (.cast haes (.mul (.factor a (c a)) (listProdExprMixed inc c es))) (listProdExprMixed inc c l₂))
          (.cast (by rw [haes]) (.mul (.mul (.factor a (c a)) (listProdExprMixed inc c es)) (listProdExprMixed inc c l₂))) :=
        .mul_cast_left haes _ _
      have hL : GenInvTNEq inc Prem
          (.cast htopL (.mul (.factor a (c a)) (listProdExprMixed inc c (es ++ l₂))))
          (.cast (by rw [← htopR, ← haes, Finset.union_assoc])
            (.mul (.mul (.factor a (c a)) (listProdExprMixed inc c es)) (listProdExprMixed inc c l₂))) :=
        (GenInvTNEq.cast_congr htopL (h1.trans (.cast_congr _ h2))).trans
          ((GenInvTNEq.cast_congr htopL (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
      have hR : GenInvTNEq inc Prem
          (.cast htopR (.mul (.cast haes (.mul (.factor a (c a)) (listProdExprMixed inc c es))) (listProdExprMixed inc c l₂)))
          (.cast (by rw [← htopR, ← haes, Finset.union_assoc])
            (.mul (.mul (.factor a (c a)) (listProdExprMixed inc c es)) (listProdExprMixed inc c l₂))) :=
        (GenInvTNEq.cast_congr htopR h3).trans (.cast_cast _ _ _)
      exact hL.trans hR.symm

/-- **Pure Syntactic Monochromatic Switch Step (`genInvTNEq_switch_step`):**
If `(A, O) ∈ Prem` has exact boundary `IsExactBoundary inc A O`, and colorings `c₁, c₂ : E → Bool`
agree outside `A` while `c₁` is constantly `b` on `A` and `c₂` is constantly `!b` on `A`, then
`fullExprMixed inc c₁ = fullExprMixed inc c₂` is derivable in `GenInvTNEq` (using ONLY Fubini,
list permutations, and 1 `premiseSwap` — ZERO generalized inverses)! -/
theorem genInvTNEq_switch_step [Fintype E] [Fintype L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {A : Finset E} {O : Finset L}
    (hP : (A, O) ∈ Prem) (hBdry : IsExactBoundary inc A O)
    {c₁ c₂ : E → Bool} {b : Bool}
    (h1 : ∀ e ∈ A, c₁ e = b) (h2 : ∀ e ∈ A, c₂ e = !b) (hout : ∀ e ∉ A, c₁ e = c₂ e) :
    GenInvTNEq inc Prem (fullExprMixed inc c₁) (fullExprMixed inc c₂) := by
  have hO : O ⊆ A.biUnion inc := fun l hl => ((hBdry l).mp hl).1
  let R : Finset E := Finset.univ \ A
  have hPerm : (Finset.univ : Finset E).toList.Perm (R.toList ++ A.toList) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun e heR e' heA hEq => ?_⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp heR)).2 (hEq ▸ Finset.mem_toList.mp heA))).mpr fun e => by
      simp only [Finset.mem_toList, Finset.mem_univ, List.mem_append, R, Finset.mem_sdiff,
        true_and, true_iff]
      tauto
  let Wint : Finset L := A.biUnion inc \ O
  let Wfull : Finset L := (Finset.univ : Finset E).biUnion inc \ ∅
  let Wrest : Finset L := Wfull \ Wint
  have hWintSub : Wint ⊆ Wfull := by
    intro l hl
    simp only [Wfull, Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, _, hle⟩
    exact ⟨e, hle⟩
  have hWunion : Wint ∪ Wrest = Wfull := Finset.union_sdiff_of_subset hWintSub
  have hDisjR : Disjoint (R.biUnion inc) Wint := by
    rw [Finset.disjoint_left]
    intro l hlR hlW
    rcases Finset.mem_biUnion.mp hlR with ⟨e, heR, hle⟩
    have heNotA : e ∉ A := (Finset.mem_sdiff.mp heR).2
    have hlO : l ∈ O := (hBdry l).mpr ⟨(Finset.mem_sdiff.mp hlW).1, e, heNotA, hle⟩
    exact (Finset.mem_sdiff.mp hlW).2 hlO
  -- Factor `fullExprMixed inc c` as `sumOut Wrest (mul (finsetProdExprMixed R c) (subExpr A O hO m))`!
  have hFactor : ∀ (c : E → Bool) (m : Bool), (∀ e ∈ A, c e = m) →
      GenInvTNEq inc Prem (fullExprMixed inc c)
        (.cast (by
          have hSub : R.biUnion inc ∪ O ⊆ Wfull := by
            intro l hl
            simp only [Wfull, Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and]
            rcases Finset.mem_union.mp hl with hlR | hlO
            · rcases Finset.mem_biUnion.mp hlR with ⟨e, _, hle⟩; exact ⟨e, hle⟩
            · rcases Finset.mem_biUnion.mp (hO hlO) with ⟨e, _, hle⟩; exact ⟨e, hle⟩
          rw [Finset.sdiff_eq_empty_iff_subset]
          intro l hl
          refine Finset.mem_sdiff.mpr ⟨hSub hl, ?_⟩
          rcases Finset.mem_union.mp hl with hlR | hlO
          · exact Finset.disjoint_left.mp hDisjR hlR
          · intro hW; exact (Finset.mem_sdiff.mp hW).2 hlO)
          (.sumOut Wrest (.mul (finsetProdExprMixed inc R c) (subExpr inc A O hO m)))) := by
    intro c m hcA
    have hProdSplit : GenInvTNEq inc Prem (finsetProdExprMixed inc Finset.univ c)
        (.cast (by
          ext l; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, R,
            Finset.mem_sdiff]
          constructor
          · rintro (⟨e, _, hle⟩ | ⟨e, _, hle⟩) <;> exact ⟨e, hle⟩
          · rintro ⟨e, hle⟩
            by_cases he : e ∈ A
            · exact Or.inr ⟨e, he, hle⟩
            · exact Or.inl ⟨e, he, hle⟩)
          (.mul (finsetProdExprMixed inc R c) (finsetProdExpr inc A m))) := by
      have p1 : GenInvTNEq inc Prem (finsetProdExprMixed inc Finset.univ c)
          (.cast _ (listProdExprMixed inc c (R.toList ++ A.toList))) :=
        (GenInvTNEq.cast_congr _ (listProdExprMixed_perm c hPerm)).trans (.cast_cast _ _ _)
      have p2 := listProdExprMixed_append (inc := inc) (Prem := Prem) c R.toList A.toList
      have p3 : GenInvTNEq inc Prem
          (.mul (listProdExprMixed inc c R.toList) (listProdExprMixed inc c A.toList))
          (.cast (by rw [Finset.toList_toFinset, Finset.toList_toFinset])
            (.mul (finsetProdExprMixed inc R c) (finsetProdExpr inc A m))) := by
        have hL : GenInvTNEq inc Prem (listProdExprMixed inc c R.toList)
            (.cast (by rw [Finset.toList_toFinset]) (finsetProdExprMixed inc R c)) :=
          (GenInvTNEq.cast_inv _ _).symm
        have hR : GenInvTNEq inc Prem (listProdExprMixed inc c A.toList)
            (.cast (by rw [Finset.toList_toFinset]) (finsetProdExpr inc A m)) := by
          have hA1 : GenInvTNEq inc Prem (listProdExprMixed inc c A.toList)
              (listProdExpr inc m A.toList) :=
            (listProdExprMixed_congr A.toList (fun e he => hcA e (Finset.mem_toList.mp he))).trans
              (listProdExprMixed_const m A.toList)
          exact hA1.trans (GenInvTNEq.cast_inv _ _).symm
        exact ((GenInvTNEq.mul_congr hL hR).trans
          ((GenInvTNEq.mul_cast_left _ _ _).trans
            (.cast_congr _ (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
      exact p1.trans ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans
        (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
    unfold fullExprMixed
    have hEmptyW : (R.biUnion inc ∪ A.biUnion inc) \ Wfull = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro l hl; simp only [Wfull, Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hl with hlR | hlA
      · rcases Finset.mem_biUnion.mp hlR with ⟨e, _, hle⟩; exact ⟨e, hle⟩
      · rcases Finset.mem_biUnion.mp hlA with ⟨e, _, hle⟩; exact ⟨e, hle⟩
    have hEmptyWR : (R.biUnion inc ∪ A.biUnion inc) \ (Wint ∪ Wrest) = ∅ := by
      rw [hWunion]; exact hEmptyW
    have s1 : GenInvTNEq inc Prem
        (.cast (Finset.sdiff_sdiff_eq_self (Finset.empty_subset _)) (.sumOut Wfull (finsetProdExprMixed inc Finset.univ c)))
        (.cast hEmptyW (.sumOut Wfull (.mul (finsetProdExprMixed inc R c) (finsetProdExpr inc A m)))) :=
      (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr Wfull hProdSplit).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
    have s2 := sumOut_cast_set (inc := inc) (Prem := Prem) hWunion.symm hEmptyW hEmptyWR
      (.mul (finsetProdExprMixed inc R c) (finsetProdExpr inc A m))
    have s3 : GenInvTNEq inc Prem
        (.cast hEmptyWR (.sumOut (Wint ∪ Wrest) (.mul (finsetProdExprMixed inc R c) (finsetProdExpr inc A m))))
        (.cast (by rw [finset_sdiff_sdiff]; exact hEmptyWR)
          (.sumOut Wrest (.sumOut Wint (.mul (finsetProdExprMixed inc R c) (finsetProdExpr inc A m))))) :=
      (GenInvTNEq.cast_congr hEmptyWR (GenInvTNEq.sumOut_split (inc := inc) (Prem := Prem) Wint Wrest
        (.mul (finsetProdExprMixed inc R c) (finsetProdExpr inc A m)))).trans (.cast_cast _ _ _)
    have s4 := GenInvTNEq.sumOut_mul_pull_left (inc := inc) (Prem := Prem)
      Wint hDisjR (finsetProdExprMixed inc R c) (finsetProdExpr inc A m)
    have s5 : GenInvTNEq inc Prem
        (.mul (finsetProdExprMixed inc R c) (.sumOut Wint (finsetProdExpr inc A m)))
        (.cast (by rw [Finset.sdiff_sdiff_eq_self hO])
          (.mul (finsetProdExprMixed inc R c) (subExpr inc A O hO m))) :=
      (GenInvTNEq.mul_congr (.refl _) (GenInvTNEq.cast_inv (Finset.sdiff_sdiff_eq_self hO) _).symm).trans
        (.mul_cast_right _ _ _)
    have sInner : GenInvTNEq inc Prem
        (.sumOut Wrest (.sumOut Wint (.mul (finsetProdExprMixed inc R c) (finsetProdExpr inc A m))))
        (.cast _ (.sumOut Wrest (.mul (finsetProdExprMixed inc R c) (subExpr inc A O hO m)))) :=
      ((GenInvTNEq.sumOut_congr Wrest (s4.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans
        (.sumOut_cast _ _ _))
    exact s1.trans (s2.trans (s3.trans ((GenInvTNEq.cast_congr _ sInner).trans (.cast_cast _ _ _))))
  have hF1 := hFactor c₁ b h1
  have hF2 := hFactor c₂ (!b) h2
  have hReq : GenInvTNEq inc Prem (finsetProdExprMixed inc R c₁) (finsetProdExprMixed inc R c₂) :=
    finsetProdExprMixed_congr (fun e he => hout e (Finset.mem_sdiff.mp he).2)
  have hSwap : GenInvTNEq inc Prem (subExpr inc A O hO b) (subExpr inc A O hO (!b)) := by
    cases b
    · exact .premiseSwap hP hO
    · exact (GenInvTNEq.premiseSwap hP hO).symm
  exact hF1.trans ((GenInvTNEq.cast_congr _ (.sumOut_congr Wrest (.mul_congr hReq hSwap))).trans hF2.symm)

/-! #### Hypergraph Isomorphism Transport (`genInvTNEq_of_iso`) -/

section HypergraphIso

variable {E₁ L₁ E₂ L₂ : Type} [DecidableEq E₁] [DecidableEq L₁] [DecidableEq E₂] [DecidableEq L₂]

/-- Functorial transport of a `TNExpr` along a hypergraph isomorphism `(eE, eL)`. -/
def mapTNExpr {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e, inc₂ (eE e) = (inc₁ e).map eL.toEmbedding) :
    ∀ {S : Finset L₁}, TNExpr inc₁ S → TNExpr inc₂ (S.map eL.toEmbedding)
  | _, .factor e m => .cast (hInc e) (.factor (eE e) m)
  | _, .one => .cast (by simp) .one
  | _, .cast h e => .cast (by rw [h]) (mapTNExpr eE eL hInc e)
  | _, .mul e₁ e₂ => .cast (Finset.map_union ..).symm
      (.mul (mapTNExpr eE eL hInc e₁) (mapTNExpr eE eL hInc e₂))
  | _, .sumOut W e => .cast (Finset.map_sdiff ..).symm
      (.sumOut (W.map eL.toEmbedding) (mapTNExpr eE eL hInc e))
  | _, .genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂ =>
      .cast (Finset.map_union ..).symm
        (.genInvContr
          (Finset.disjoint_map eL.toEmbedding |>.mpr hRC)
          (Finset.disjoint_map eL.toEmbedding |>.mpr hS₁C)
          (Finset.disjoint_map eL.toEmbedding |>.mpr hRS₂)
          (Finset.disjoint_map eL.toEmbedding |>.mpr h12)
          (.cast (Finset.map_union ..) (mapTNExpr eE eL hInc e₁))
          (.cast (Finset.map_union ..) (mapTNExpr eE eL hInc body))
          (.cast (Finset.map_union ..) (mapTNExpr eE eL hInc e₂)))

private lemma mapTNExpr_listProdExpr {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    {Prem₂ : Finset (Finset E₂ × Finset L₂)}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e, inc₂ (eE e) = (inc₁ e).map eL.toEmbedding) (m : Bool) :
    ∀ (l : List E₁),
      GenInvTNEq inc₂ Prem₂ (mapTNExpr eE eL hInc (listProdExpr inc₁ m l))
        (.cast (by
          ext y; simp only [Finset.mem_map, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
            Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨e₂, ⟨e₁, he₁, rfl⟩, hy⟩
            rw [hInc e₁] at hy
            rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
            exact ⟨x, ⟨e₁, he₁, hx⟩, rfl⟩
          · rintro ⟨x, ⟨e₁, he₁, hx⟩, rfl⟩
            exact ⟨eE e₁, ⟨e₁, he₁, rfl⟩, by rw [hInc e₁]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩)
          (listProdExpr inc₂ m (l.map eE)))
  | [] => by
      dsimp only [listProdExpr, mapTNExpr]
      exact (GenInvTNEq.cast_cast _ _ _).trans (GenInvTNEq.cast_cast _ _ _).symm
  | a :: es => by
      dsimp only [listProdExpr, List.map_cons, mapTNExpr]
      have ih := mapTNExpr_listProdExpr (Prem₂ := Prem₂) eE eL hInc m es
      have h1 : GenInvTNEq inc₂ Prem₂
          (.mul (.cast (hInc a) (.factor (eE a) m)) (mapTNExpr eE eL hInc (listProdExpr inc₁ m es)))
          (.cast _ (.mul (.factor (eE a) m) (listProdExpr inc₂ m (es.map eE)))) :=
        ((GenInvTNEq.mul_congr (.refl _) ih).trans
          ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans
          (.cast_cast _ _ _)
      exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ h1).trans (.cast_cast _ _ _))).trans
        (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm

private lemma mapTNExpr_subExpr {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    {Prem₂ : Finset (Finset E₂ × Finset L₂)}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e, inc₂ (eE e) = (inc₁ e).map eL.toEmbedding)
    (A : Finset E₁) (O : Finset L₁) (hO : O ⊆ A.biUnion inc₁) (m : Bool)
    (hO₂ : O.map eL.toEmbedding ⊆ (A.map eE.toEmbedding).biUnion inc₂) :
    GenInvTNEq inc₂ Prem₂ (mapTNExpr eE eL hInc (subExpr inc₁ A O hO m))
      (subExpr inc₂ (A.map eE.toEmbedding) (O.map eL.toEmbedding) hO₂ m) := by
  have hBi : (A.map eE.toEmbedding).biUnion inc₂ = (A.biUnion inc₁).map eL.toEmbedding := by
    ext y; simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hy⟩
      rw [hInc a] at hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
    · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩
      exact ⟨eE a, ⟨a, ha, rfl⟩, by rw [hInc a]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hPerm : (A.toList.map eE).Perm (A.map eE.toEmbedding).toList :=
    (List.perm_ext_iff_of_nodup ((Finset.nodup_toList A).map eE.injective) (Finset.nodup_toList _)).mpr
      fun x => by
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_map, Equiv.toEmbedding_apply]
  have hFin : GenInvTNEq inc₂ Prem₂ (mapTNExpr eE eL hInc (finsetProdExpr inc₁ A m))
      (.cast hBi (finsetProdExpr inc₂ (A.map eE.toEmbedding) m)) := by
    unfold finsetProdExpr
    dsimp only [mapTNExpr]
    have h1 := mapTNExpr_listProdExpr (Prem₂ := Prem₂) eE eL hInc m A.toList
    have h2 := GenInvTNEq.listProdExpr_perm (inc := inc₂) (Prem := Prem₂) m hPerm
    exact ((GenInvTNEq.cast_congr _ (h1.trans ((GenInvTNEq.cast_congr _ h2).trans (.cast_cast _ _ _)))).trans
      (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
  unfold subExpr
  dsimp only [mapTNExpr]
  have hS1 := (GenInvTNEq.sumOut_congr ((A.biUnion inc₁ \ O).map eL.toEmbedding) hFin).trans
    (.sumOut_cast hBi ((A.biUnion inc₁ \ O).map eL.toEmbedding) _)
  have hW : ((A.biUnion inc₁) \ O).map eL.toEmbedding =
      (A.map eE.toEmbedding).biUnion inc₂ \ O.map eL.toEmbedding := by
    rw [Finset.map_sdiff, hBi]
  have hS2 := sumOut_cast_set (inc := inc₂) (Prem := Prem₂) hW
    (by rw [hW]; exact Finset.sdiff_sdiff_eq_self hO₂) (Finset.sdiff_sdiff_eq_self hO₂)
    (finsetProdExpr inc₂ (A.map eE.toEmbedding) m)
  exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ hS1).trans (.cast_cast _ _ _))).trans
    (.cast_cast _ _ _)).trans hS2

/-- **Hypergraph Isomorphism Transport for `GenInvTNEq` (`genInvTNEq_of_iso`):**
Every pure `GenInvTNEq` derivation transports functorially along any hypergraph isomorphism `(eE, eL)`. -/
theorem genInvTNEq_of_iso [Fintype E₁] [Fintype E₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    {Prem₁ : Finset (Finset E₁ × Finset L₁)} {Prem₂ : Finset (Finset E₂ × Finset L₂)}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e, inc₂ (eE e) = (inc₁ e).map eL.toEmbedding)
    (hPrem : ∀ p ∈ Prem₁, (p.1.map eE.toEmbedding, p.2.map eL.toEmbedding) ∈ Prem₂)
    (hEq : GenInvTNEq inc₁ Prem₁ (fullExpr inc₁ false) (fullExpr inc₁ true)) :
    GenInvTNEq inc₂ Prem₂ (fullExpr inc₂ false) (fullExpr inc₂ true) := by
  have hStep : ∀ {S : Finset L₁} {e₁ e₂ : TNExpr inc₁ S},
      GenInvTNEq inc₁ Prem₁ e₁ e₂ →
      GenInvTNEq inc₂ Prem₂ (mapTNExpr eE eL hInc e₁) (mapTNExpr eE eL hInc e₂) := by
    intro S e₁ e₂ h
    induction h with
    | refl _ => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cast_congr h _ ih => exact .cast_congr _ ih
    | cast_rfl _ => exact .cast_rfl _
    | cast_cast _ _ _ => exact .cast_cast _ _ _
    | mul_congr _ _ ih₁ ih₂ => exact .cast_congr _ (.mul_congr ih₁ ih₂)
    | sumOut_congr W _ ih => exact .cast_congr _ (.sumOut_congr _ ih)
    | genInv_congr hRC hS₁C hRS₂ h12 _ _ _ ih₁ ih₂ ih₃ =>
        exact .cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ ih₁) (.cast_congr _ ih₂) (.cast_congr _ ih₃))
    | mul_comm a b =>
        dsimp only [mapTNExpr]
        exact ((GenInvTNEq.cast_congr _ (.mul_comm _ _)).trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_cast _ _ _).symm)
    | mul_assoc a b c =>
        dsimp only [mapTNExpr]
        exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_left _ _ _).trans
          (.cast_congr _ (.mul_assoc (mapTNExpr eE eL hInc a) (mapTNExpr eE eL hInc b) (mapTNExpr eE eL hInc c))))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans
            (.cast_cast _ _ _))).trans (.cast_cast _ _ _)).symm)
    | mul_one a =>
        dsimp only [mapTNExpr]
        exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans
          (.cast_congr _ (.mul_one _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))
    | @sumOut_empty S₀ e =>
        dsimp only [mapTNExpr]
        have h1 := sumOut_cast_set (inc := inc₂) (Prem := Prem₂)
          (by simp : (∅ : Finset L₁).map eL.toEmbedding = ∅)
          (by rw [Finset.map_sdiff] : S₀.map eL.toEmbedding \ (∅ : Finset L₁).map eL.toEmbedding = (S₀ \ ∅).map eL.toEmbedding)
          (by rw [Finset.sdiff_empty, Finset.sdiff_empty] : S₀.map eL.toEmbedding \ ∅ = (S₀ \ ∅).map eL.toEmbedding)
          (mapTNExpr eE eL hInc e)
        exact h1.trans ((GenInvTNEq.cast_congr _ (.sumOut_empty _)).trans (.cast_cast _ _ _))
    | @sumOut_sumOut S₀ W₁ W₂ e =>
        dsimp only [mapTNExpr]
        have h2 := sumOut_cast_set (inc := inc₂) (Prem := Prem₂)
          (by rw [Finset.map_union] : W₁.map eL.toEmbedding ∪ W₂.map eL.toEmbedding = (W₁ ∪ W₂).map eL.toEmbedding)
          (by rw [← Finset.map_union, ← Finset.map_sdiff, ← finset_sdiff_sdiff] :
            S₀.map eL.toEmbedding \ (W₁.map eL.toEmbedding ∪ W₂.map eL.toEmbedding) = ((S₀ \ W₁) \ W₂).map eL.toEmbedding)
          (by rw [← Finset.map_sdiff, ← finset_sdiff_sdiff] :
            S₀.map eL.toEmbedding \ (W₁ ∪ W₂).map eL.toEmbedding = ((S₀ \ W₁) \ W₂).map eL.toEmbedding)
          (mapTNExpr eE eL hInc e)
        exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_cast _ _ _).trans
          (.cast_congr _ (.sumOut_sumOut _ _ _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (h2.trans (GenInvTNEq.cast_cast _ _ _).symm)
    | sumOut_mul_pull_left W hdisj a b =>
        dsimp only [mapTNExpr]
        have hd' := Finset.disjoint_map eL.toEmbedding |>.mpr hdisj
        exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_cast _ _ _).trans
          (.cast_congr _ (.sumOut_mul_pull_left _ hd' _ _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans
            (.cast_cast _ _ _))).trans (.cast_cast _ _ _)).symm)
    | sumOut_cast h W e =>
        dsimp only [mapTNExpr]
        exact ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _)).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | mul_cast_left h a b =>
        dsimp only [mapTNExpr]
        exact ((GenInvTNEq.cast_congr _ (.mul_cast_left _ _ _)).trans (.cast_cast _ _ _)).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | mul_cast_right h a b =>
        dsimp only [mapTNExpr]
        exact ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans (.cast_cast _ _ _)).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | @premiseSwap A O hP hO =>
        have hO₂ : O.map eL.toEmbedding ⊆ (A.map eE.toEmbedding).biUnion inc₂ := by
          intro y hy
          rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
          rcases Finset.mem_biUnion.mp (hO hx) with ⟨a, ha, hxa⟩
          exact Finset.mem_biUnion.mpr ⟨eE a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
            by rw [hInc a]; exact Finset.mem_map.mpr ⟨x, hxa, rfl⟩⟩
        exact (mapTNExpr_subExpr eE eL hInc A O hO false hO₂).trans
          ((GenInvTNEq.premiseSwap (hPrem (A, O) hP) hO₂).trans
            (mapTNExpr_subExpr eE eL hInc A O hO true hO₂).symm)
    | genInv_self hRC body =>
        dsimp only [mapTNExpr]
        exact (GenInvTNEq.cast_congr _ (.genInv_self _ _)).trans (.cast_inv _ _)
    | @genInv_mul_left U S₁ S₂ R C hRC hS₁C hRS₂ h12 hUC hUS₂ u e₁ body e₂ =>
        dsimp only [mapTNExpr]
        have hUC' : Disjoint (U.map eL.toEmbedding) (C.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hUC
        have hUS₂' : Disjoint (U.map eL.toEmbedding) (S₂.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hUS₂
        have hS₁C' : Disjoint (S₁.map eL.toEmbedding) (C.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hS₁C
        have h12' : Disjoint (S₁.map eL.toEmbedding) (S₂.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr h12
        exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans
          (.cast_congr _ (.genInv_mul_left _ _ _ _ hUC' hUS₂' _ _ _ _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (genInvContr_cast_S1 (inc := inc₂) (Prem := Prem₂)
            (by rw [Finset.map_union] : U.map eL.toEmbedding ∪ S₁.map eL.toEmbedding = (U ∪ S₁).map eL.toEmbedding)
            _ (Finset.disjoint_union_left.mpr ⟨hUC', hS₁C'⟩) _ (Finset.disjoint_union_left.mpr ⟨hUS₂', h12'⟩)
            _ _ _ _ _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _
            (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans
              (.cast_cast _ _ _))).trans
              ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)).symm)
            (.refl _) (.refl _))).trans (GenInvTNEq.cast_cast _ _ _).symm)
    | @genInv_mul_right S₁ S₂ V R C hRC hS₁C hRS₂ h12 hRV hS₁V e₁ body e₂ v =>
        dsimp only [mapTNExpr]
        have hRV' : Disjoint (R.map eL.toEmbedding) (V.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hRV
        have hS₁V' : Disjoint (S₁.map eL.toEmbedding) (V.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hS₁V
        have hRS₂' : Disjoint (R.map eL.toEmbedding) (S₂.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hRS₂
        have h12' : Disjoint (S₁.map eL.toEmbedding) (S₂.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr h12
        exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_left _ _ _).trans
          (.cast_congr _ (.genInv_mul_right _ _ _ _ hRV' hS₁V' _ _ _ _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (genInvContr_cast_S2 (inc := inc₂) (Prem := Prem₂)
            (by rw [Finset.map_union] : S₂.map eL.toEmbedding ∪ V.map eL.toEmbedding = (S₂ ∪ V).map eL.toEmbedding)
            _ _ (Finset.disjoint_union_right.mpr ⟨hRS₂', hRV'⟩) (Finset.disjoint_union_right.mpr ⟨h12', hS₁V'⟩)
            _ _ _ _ _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _)
            (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ (.mul_cast_left _ _ _)).trans
              (.cast_cast _ _ _))).trans
              ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)).symm))).trans
            (GenInvTNEq.cast_cast _ _ _).symm)
    | @genInv_sumOut_left S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWC hWS₂ e₁ body e₂ =>
        dsimp only [mapTNExpr]
        have hWC' : Disjoint (W.map eL.toEmbedding) (C.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hWC
        have hWS₂' : Disjoint (W.map eL.toEmbedding) (S₂.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hWS₂
        exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_cast _ _ _).trans
          (.cast_congr _ (.genInv_sumOut_left _ _ _ _ _ hWC' hWS₂' _ _ _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (genInvContr_cast_S1 (inc := inc₂) (Prem := Prem₂)
            (by rw [Finset.map_sdiff] : S₁.map eL.toEmbedding \ W.map eL.toEmbedding = (S₁ \ W).map eL.toEmbedding)
            _ _ _ _ _ _ _ _ _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _
            (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans
              (.cast_cast _ _ _))).trans
              ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)).symm)
            (.refl _) (.refl _))).trans (GenInvTNEq.cast_cast _ _ _).symm)
    | @genInv_sumOut_right S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWR hWS₁ e₁ body e₂ =>
        dsimp only [mapTNExpr]
        have hWR' : Disjoint (W.map eL.toEmbedding) (R.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hWR
        have hWS₁' : Disjoint (W.map eL.toEmbedding) (S₁.map eL.toEmbedding) :=
          (Finset.disjoint_map eL.toEmbedding).mpr hWS₁
        exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_cast _ _ _).trans
          (.cast_congr _ (.genInv_sumOut_right _ _ _ _ _ hWR' hWS₁' _ _ _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (genInvContr_cast_S2 (inc := inc₂) (Prem := Prem₂)
            (by rw [Finset.map_sdiff] : S₂.map eL.toEmbedding \ W.map eL.toEmbedding = (S₂ \ W).map eL.toEmbedding)
            _ _ _ _ _ _ _ _ _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _)
            (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans
              (.cast_cast _ _ _))).trans
              ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)).symm))).trans
            (GenInvTNEq.cast_cast _ _ _).symm)
  have hU : (Finset.univ : Finset E₁).map eE.toEmbedding = Finset.univ := by
    ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact ⟨eE.symm y, eE.apply_symm_apply y⟩
  have hE0 : (∅ : Finset L₁).map eL.toEmbedding = ∅ := by simp
  have hMapFull : ∀ m : Bool,
      GenInvTNEq inc₂ Prem₂ (.cast hE0 (mapTNExpr eE eL hInc (fullExpr inc₁ m))) (fullExpr inc₂ m) := by
    intro m
    have hSub := mapTNExpr_subExpr (Prem₂ := Prem₂) eE eL hInc Finset.univ ∅ (Finset.empty_subset _) m
      (by simp)
    have hEqSub : ∀ (A₁ A₂ : Finset E₂) (O₁ O₂ : Finset L₂)
        (hA : A₁ = A₂) (hO : O₁ = O₂) (h1 : O₁ ⊆ A₁.biUnion inc₂) (h2 : O₂ ⊆ A₂.biUnion inc₂),
        GenInvTNEq inc₂ Prem₂ (.cast hO (subExpr inc₂ A₁ O₁ h1 m)) (subExpr inc₂ A₂ O₂ h2 m) := by
      intro A₁ A₂ O₁ O₂ hA hO h1 h2; subst hA; subst hO; exact .cast_rfl _
    exact (GenInvTNEq.cast_congr hE0 hSub).trans (hEqSub _ _ _ _ hU hE0 _ _)
  exact (hMapFull false).symm.trans ((GenInvTNEq.cast_congr hE0 (hStep hEq)).trans (hMapFull true))

end HypergraphIso

end GenInvCombinators

/-! ### 2b. Unified 4-Factor Chord Proof & Complete Pure `Θ(1,2,2)` Compilation (`14a.md` §3) -/

section Theta122PureCompilation

open Causality.TCRationalTransportAndFieldAffRelNoGo

private structure FourFactorChordData (E L : Type) [Fintype E] [DecidableEq E] [DecidableEq L] where
  inc : E → Finset L
  Prem : Finset (Finset E × Finset L)
  eA : E
  eB : E
  eC : E
  eD : E
  hAB : eA ≠ eB
  hAC : eA ≠ eC
  hAD : eA ≠ eD
  hBC : eB ≠ eC
  hBD : eB ≠ eD
  hCD : eC ≠ eD
  hUniv : ({eA, eB, eC, eD} : Finset E) = Finset.univ
  la : L
  lb : L
  lc : L
  ld : L
  S : Finset L
  hab : la ≠ lb
  hac : la ≠ lc
  had : la ≠ ld
  hbc : lb ≠ lc
  hbd : lb ≠ ld
  hcd : lc ≠ ld
  hSa : la ∉ S
  hSb : lb ∉ S
  hSc : lc ∉ S
  hSd : ld ∉ S
  hIncA : inc eA = S ∪ {la, lb}
  hIncB : inc eB = {lb, lc}
  hIncC : inc eC = S ∪ {lc, ld}
  hIncD : inc eD = {ld, la}

namespace FourFactorChordData

variable {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L] (d : FourFactorChordData E L)

private abbrev R : Finset L := d.S ∪ {d.ld}
private abbrev C : Finset L := {d.lc}
private abbrev S₁ : Finset L := d.S ∪ {d.la}
private abbrev S₂ : Finset L := {d.lb}

private lemma hRC : Disjoint d.R d.C := by simp [R, C, d.hSc, d.hcd]
private lemma hS₁C : Disjoint d.S₁ d.C := by simp [S₁, C, d.hSc, d.hac.symm]
private lemma hRS₂ : Disjoint d.R d.S₂ := by simp [R, S₂, d.hSb, d.hbd]
private lemma h12 : Disjoint d.S₁ d.S₂ := by simp [S₁, S₂, d.hSb, d.hab.symm]

private lemma hBiX : ({d.eA, d.eB} : Finset E).biUnion d.inc = d.S ∪ {d.la, d.lb, d.lc} := by
  ext l; simp only [Finset.biUnion_insert, Finset.singleton_biUnion, d.hIncA, d.hIncB,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma hBiY : ({d.eD, d.eA} : Finset E).biUnion d.inc = d.S ∪ {d.ld, d.la, d.lb} := by
  ext l; simp only [Finset.biUnion_insert, Finset.singleton_biUnion, d.hIncD, d.hIncA,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma hBiU : ({d.eD, d.eA, d.eB} : Finset E).biUnion d.inc = d.S ∪ {d.ld, d.la, d.lb, d.lc} := by
  rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, d.hIncD, d.hIncA, d.hIncB]
  ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | (hS | rfl | rfl) | (rfl | rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl hS
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (hS | rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl (Or.inl hS))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma hBiV : ({d.eB, d.eC, d.eD} : Finset E).biUnion d.inc = d.S ∪ {d.lb, d.lc, d.ld, d.la} := by
  rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, d.hIncB, d.hIncC, d.hIncD]
  ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | (hS | rfl | rfl) | (rfl | rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl hS
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (hS | rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl (Or.inl hS))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma hBiAll : (Finset.univ : Finset E).biUnion d.inc = d.S ∪ {d.la, d.lb, d.lc, d.ld} := by
  rw [← d.hUniv, Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert,
    Finset.singleton_biUnion, d.hIncA, d.hIncB, d.hIncC, d.hIncD]
  ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((hS | rfl | rfl) | (rfl | rfl) | (hS | rfl | rfl) | (rfl | rfl))
    · exact Or.inl hS
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl hS
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inl rfl)
  · rintro (hS | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl hS)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

private lemma hOX : d.S ∪ {d.la, d.lc} ⊆ ({d.eA, d.eB} : Finset E).biUnion d.inc := by
  rw [d.hBiX]; intro l hl; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl ⊢; tauto

private lemma hOY : d.S ∪ {d.ld, d.lb} ⊆ ({d.eD, d.eA} : Finset E).biUnion d.inc := by
  rw [d.hBiY]; intro l hl; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl ⊢; tauto

private lemma hOU : d.S ∪ {d.ld, d.lc} ⊆ ({d.eD, d.eA, d.eB} : Finset E).biUnion d.inc := by
  rw [d.hBiU]; intro l hl; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl ⊢; tauto

private lemma hOV : d.S ∪ {d.lb, d.la} ⊆ ({d.eB, d.eC, d.eD} : Finset E).biUnion d.inc := by
  rw [d.hBiV]; intro l hl; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl ⊢; tauto

private lemma hEqX : d.S ∪ {d.la, d.lc} = d.S₁ ∪ d.C := by
  ext l; simp only [S₁, C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma hEqY : d.S ∪ {d.ld, d.lb} = d.R ∪ d.S₂ := by
  ext l; simp only [R, S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma hEqU : d.S ∪ {d.ld, d.lc} = d.R ∪ d.C := by
  ext l; simp only [R, C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma hSandCast : ((d.S ∪ {d.lb, d.la}) ∪ (d.S₁ ∪ d.S₂)) \ (d.S ∪ {d.la, d.lb}) = ∅ := by
  ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    S₁, S₂, Finset.notMem_empty, iff_false, not_and, not_not]
  rintro ((hS | rfl | rfl) | ((hS | rfl) | rfl)) <;> simp [*]

private lemma hEmpty1 :
    (d.inc d.eC ∪ (d.inc d.eD ∪ (d.inc d.eB ∪ (d.S₁ ∪ d.S₂)))) \ (d.S ∪ {d.la, d.lb, d.lc, d.ld}) = ∅ := by
  rw [d.hIncC, d.hIncD, d.hIncB]; ext l
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    S₁, S₂, Finset.notMem_empty, iff_false, not_and, not_not]
  rintro ((hS | rfl | rfl) | (rfl | rfl) | (rfl | rfl) | ((hS | rfl) | rfl)) <;> simp [*]

private lemma hEmpty2 : (d.inc d.eC ∪ (d.R ∪ d.C)) \ (d.S ∪ {d.lc, d.ld}) = ∅ := by
  rw [d.hIncC]; ext l
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    R, C, Finset.notMem_empty, iff_false, not_and, not_not]
  rintro ((hS | rfl | rfl) | ((hS | rfl) | rfl)) <;> simp [*]

private noncomputable def eX (m : Bool) : TNExpr d.inc (d.S₁ ∪ d.C) :=
  .cast d.hEqX (subExpr d.inc {d.eA, d.eB} (d.S ∪ {d.la, d.lc}) d.hOX m)

private noncomputable def eU (m : Bool) : TNExpr d.inc (d.R ∪ d.C) :=
  .cast d.hEqU (subExpr d.inc {d.eD, d.eA, d.eB} (d.S ∪ {d.ld, d.lc}) d.hOU m)

private noncomputable def eY (m : Bool) : TNExpr d.inc (d.R ∪ d.S₂) :=
  .cast d.hEqY (subExpr d.inc {d.eD, d.eA} (d.S ∪ {d.ld, d.lb}) d.hOY m)

private noncomputable def sand (m : Bool) : TNExpr d.inc (d.S₁ ∪ d.S₂) :=
  .genInvContr d.hRC d.hS₁C d.hRS₂ d.h12 (d.eX m) (d.eU m) (d.eY m)

private noncomputable def sand' (m : Bool) : TNExpr d.inc (d.S₁ ∪ d.C) :=
  .genInvContr d.hRC d.hS₁C d.hRC d.hS₁C (d.eX m) (d.eU m) (d.eU m)

private noncomputable def sandExpr (mV mX mU mY : Bool) : TNExpr d.inc ∅ :=
  .cast d.hSandCast
    (.sumOut (d.S ∪ {d.la, d.lb})
      (.mul (subExpr d.inc {d.eB, d.eC, d.eD} (d.S ∪ {d.lb, d.la}) d.hOV mV)
        (.genInvContr d.hRC d.hS₁C d.hRS₂ d.h12 (d.eX mX) (d.eU mU) (d.eY mY))))

private lemma listProd (A : Finset E) (l : List E) (hnd : l.Nodup) (hset : l.toFinset = A) (m : Bool) :
    GenInvTNEq d.inc d.Prem (finsetProdExpr d.inc A m)
      (.cast (by rw [hset]) (listProdExpr d.inc m l)) := by
  have hP : A.toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList A) hnd).mpr fun e => by
      rw [Finset.mem_toList, ← hset, List.mem_toFinset]
  exact (GenInvTNEq.cast_congr _ (GenInvTNEq.listProdExpr_perm m hP)).trans (.cast_cast _ _ _)

private lemma U_eq_YB (m : Bool) :
    GenInvTNEq d.inc d.Prem
      (.cast (by
        ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, R, S₂, C, d.hIncB]
        constructor
        · rintro ⟨((hS | rfl) | rfl) | (rfl | rfl), hnb⟩
          · exact Or.inl (Or.inl hS)
          · exact Or.inl (Or.inr rfl)
          · exact absurd rfl hnb
          · exact absurd rfl hnb
          · exact Or.inr rfl
        · rintro ((hS | rfl) | rfl)
          · exact ⟨Or.inl (Or.inl (Or.inl hS)), fun h => d.hSb (h ▸ hS)⟩
          · exact ⟨Or.inl (Or.inl (Or.inr rfl)), d.hbd.symm⟩
          · exact ⟨Or.inr (Or.inr rfl), d.hbc.symm⟩)
        (.sumOut {d.lb} (.mul (d.eY m) (.factor d.eB m))))
      (d.eU m) := by
  have hW_Y : ({d.eD, d.eA} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lb}) = {d.la} := by
    rw [d.hBiY]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hS | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl hS) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · rfl
      · exact absurd (Or.inr (Or.inr rfl)) hnot
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), by push Not; exact ⟨d.hSa, d.had, d.hab⟩⟩
  have hW_U : ({d.eD, d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lc}) = {d.la, d.lb} := by
    rw [d.hBiU]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hS | rfl | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl hS) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Or.inr (Or.inr rfl)) hnot
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by push Not; exact ⟨d.hSa, d.had, d.hac⟩⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by push Not; exact ⟨d.hSb, d.hbd, d.hbc⟩⟩
  have hDisjB_a : Disjoint (d.inc d.eB) {d.la} := by rw [d.hIncB]; simp [d.hab, d.hac]
  have hProdU : GenInvTNEq d.inc d.Prem
      (.mul (finsetProdExpr d.inc {d.eD, d.eA} m) (.factor d.eB m))
      (.cast (by
          rw [d.hBiY, d.hIncB, d.hBiU]; ext l
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with hS | rfl | rfl | rfl | rfl <;> simp [*],
                 fun h => by rcases h with (hS | rfl | rfl | rfl) | (rfl | rfl) <;> simp [*]⟩)
        (finsetProdExpr d.inc {d.eD, d.eA, d.eB} m)) := by
    have pY := d.listProd {d.eD, d.eA} [d.eD, d.eA] (by simp [d.hAD.symm]) (by ext e; simp) m
    have pU := d.listProd {d.eD, d.eA, d.eB} [d.eB, d.eD, d.eA] (by simp [d.hBD, d.hAB.symm, d.hAD.symm])
      (by ext e; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl <;> simp⟩) m
    have hL := (GenInvTNEq.mul_congr pY (.refl (.factor d.eB m))).trans (.mul_cast_left _ _ _)
    have hComm := GenInvTNEq.mul_comm (inc := d.inc) (Prem := d.Prem) (listProdExpr d.inc m [d.eD, d.eA]) (.factor d.eB m)
    have hCons : GenInvTNEq d.inc d.Prem (.mul (.factor d.eB m) (listProdExpr d.inc m [d.eD, d.eA]))
        (.cast (by rw [List.toFinset_cons, Finset.biUnion_insert]) (listProdExpr d.inc m [d.eB, d.eD, d.eA])) := by
      dsimp only [listProdExpr]; exact (GenInvTNEq.cast_inv _ _).symm
    exact (hL.trans ((GenInvTNEq.cast_congr _ (hComm.trans ((GenInvTNEq.cast_congr _ hCons).trans
      (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))).trans
      ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ pU.symm))
  dsimp only [eY, eU, subExpr]
  have c1 : GenInvTNEq d.inc d.Prem
      (.mul (.cast d.hEqY (.cast (Finset.sdiff_sdiff_eq_self d.hOY)
        (.sumOut (({d.eD, d.eA} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lb})) (finsetProdExpr d.inc {d.eD, d.eA} m))))
        (.factor d.eB m))
      (.cast (by
          rw [Finset.union_sdiff_distrib, hDisjB_a.sdiff_eq_left, ← hW_Y,
              Finset.sdiff_sdiff_eq_self d.hOY, d.hEqY])
        (.sumOut {d.la} (.mul (finsetProdExpr d.inc {d.eD, d.eA} m) (.factor d.eB m)))) := by
    have t0 := GenInvTNEq.cast_cast (inc := d.inc) (Prem := d.Prem) (Finset.sdiff_sdiff_eq_self d.hOY) d.hEqY
      (.sumOut (({d.eD, d.eA} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lb})) (finsetProdExpr d.inc {d.eD, d.eA} m))
    have t1 := sumOut_cast_set (inc := d.inc) (Prem := d.Prem) hW_Y
      ((Finset.sdiff_sdiff_eq_self d.hOY).trans d.hEqY)
      (by rw [← hW_Y]; exact (Finset.sdiff_sdiff_eq_self d.hOY).trans d.hEqY)
      (finsetProdExpr d.inc {d.eD, d.eA} m)
    have t2 := (GenInvTNEq.mul_congr (t0.trans t1) (.refl (.factor d.eB m))).trans (.mul_cast_left _ _ _)
    have t3 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_right (inc := d.inc) (Prem := d.Prem) {d.la} hDisjB_a
        (finsetProdExpr d.inc {d.eD, d.eA} m) (.factor d.eB m)).symm
    exact t2.trans ((GenInvTNEq.cast_congr _ t3).trans (.cast_cast _ _ _))
  have hCastYB : ((d.R ∪ d.S₂) ∪ d.inc d.eB) \ {d.lb} = d.R ∪ d.C := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, R, S₂, C, d.hIncB]
    constructor
    · rintro ⟨((hS | rfl) | rfl) | (rfl | rfl), hnb⟩
      · exact Or.inl (Or.inl hS)
      · exact Or.inl (Or.inr rfl)
      · exact absurd rfl hnb
      · exact absurd rfl hnb
      · exact Or.inr rfl
    · rintro ((hS | rfl) | rfl)
      · exact ⟨Or.inl (Or.inl (Or.inl hS)), fun h => d.hSb (h ▸ hS)⟩
      · exact ⟨Or.inl (Or.inl (Or.inr rfl)), d.hbd.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), d.hbc.symm⟩
  have c2 := (GenInvTNEq.cast_congr hCastYB ((GenInvTNEq.sumOut_congr {d.lb} c1).trans (.sumOut_cast _ _ _))).trans
    (.cast_cast _ _ _)
  have c3 := c2.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_sumOut {d.la} {d.lb} _)).trans
    (.cast_cast _ _ _))
  have c4 := c3.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hProdU).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
  have c5 := sumOut_cast_set (inc := d.inc) (Prem := d.Prem)
    (by rw [hW_U]; ext l; simp : ({d.la} : Finset L) ∪ {d.lb} = ({d.eD, d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lc}))
    (by
      rw [d.hBiU]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, R, C]
      constructor
      · rintro ⟨hS | rfl | rfl | rfl | rfl, hnot⟩
        · exact Or.inl (Or.inl hS)
        · exact Or.inl (Or.inr rfl)
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr rfl) hnot
        · exact Or.inr rfl
      · rintro ((hS | rfl) | rfl)
        · exact ⟨Or.inl hS, by push Not; exact ⟨fun h => d.hSa (h ▸ hS), fun h => d.hSb (h ▸ hS)⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), by push Not; exact ⟨d.had.symm, d.hbd.symm⟩⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by push Not; exact ⟨d.hac.symm, d.hbc.symm⟩⟩)
    ((Finset.sdiff_sdiff_eq_self d.hOU).trans d.hEqU)
    (finsetProdExpr d.inc {d.eD, d.eA, d.eB} m)
  exact c4.trans (c5.trans (GenInvTNEq.cast_cast _ _ _).symm)

private lemma U_eq_DX (m : Bool) :
    GenInvTNEq d.inc d.Prem
      (.cast (by
        ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, S₁, C, R, d.hIncD]
        constructor
        · rintro ⟨(rfl | rfl) | ((hS | rfl) | rfl), hna⟩
          · exact Or.inl (Or.inr rfl)
          · exact absurd rfl hna
          · exact Or.inl (Or.inl hS)
          · exact absurd rfl hna
          · exact Or.inr rfl
        · rintro ((hS | rfl) | rfl)
          · exact ⟨Or.inr (Or.inl (Or.inl hS)), fun h => d.hSa (h ▸ hS)⟩
          · exact ⟨Or.inl (Or.inl rfl), d.had.symm⟩
          · exact ⟨Or.inr (Or.inr rfl), d.hac.symm⟩)
        (.sumOut {d.la} (.mul (.factor d.eD m) (d.eX m))))
      (d.eU m) := by
  have hW_X : ({d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.la, d.lc}) = {d.lb} := by
    rw [d.hBiX]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hS | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl hS) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · rfl
      · exact absurd (Or.inr (Or.inr rfl)) hnot
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), by push Not; exact ⟨d.hSb, d.hab.symm, d.hbc⟩⟩
  have hW_U : ({d.eD, d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lc}) = {d.lb, d.la} := by
    rw [d.hBiU]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hS | rfl | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl hS) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact absurd (Or.inr (Or.inr rfl)) hnot
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by push Not; exact ⟨d.hSb, d.hbd, d.hbc⟩⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by push Not; exact ⟨d.hSa, d.had, d.hac⟩⟩
  have hDisjD_b : Disjoint (d.inc d.eD) {d.lb} := by
    rw [d.hIncD, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨d.hbd, d.hab.symm⟩
  have hProdU : GenInvTNEq d.inc d.Prem
      (.mul (.factor d.eD m) (finsetProdExpr d.inc {d.eA, d.eB} m))
      (.cast (by
          rw [d.hIncD, d.hBiX, d.hBiU]; ext l
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with hS | rfl | rfl | rfl | rfl <;> simp [*],
                 fun h => by rcases h with (rfl | rfl) | (hS | rfl | rfl | rfl) <;> simp [*]⟩)
        (finsetProdExpr d.inc {d.eD, d.eA, d.eB} m)) := by
    have pX := d.listProd {d.eA, d.eB} [d.eA, d.eB] (by simp [d.hAB]) (by ext e; simp) m
    have pU := d.listProd {d.eD, d.eA, d.eB} [d.eD, d.eA, d.eB] (by simp [d.hAD.symm, d.hBD.symm, d.hAB]) (by ext e; simp) m
    have h1 := (GenInvTNEq.mul_congr (.refl (.factor d.eD m)) pX).trans (.mul_cast_right _ _ _)
    have h2 : GenInvTNEq d.inc d.Prem (.mul (.factor d.eD m) (listProdExpr d.inc m [d.eA, d.eB]))
        (.cast (by rw [List.toFinset_cons, Finset.biUnion_insert]) (listProdExpr d.inc m [d.eD, d.eA, d.eB])) := by
      dsimp only [listProdExpr]; exact (GenInvTNEq.cast_inv _ _).symm
    exact (h1.trans ((GenInvTNEq.cast_congr _ h2).trans (.cast_cast _ _ _))).trans
      ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ pU.symm))
  dsimp only [eX, eU, subExpr]
  have c1 : GenInvTNEq d.inc d.Prem
      (.mul (.factor d.eD m)
        (.cast d.hEqX (.cast (Finset.sdiff_sdiff_eq_self d.hOX)
          (.sumOut (({d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.la, d.lc})) (finsetProdExpr d.inc {d.eA, d.eB} m)))))
      (.cast (by
          rw [Finset.union_sdiff_distrib, hDisjD_b.sdiff_eq_left, ← hW_X,
              Finset.sdiff_sdiff_eq_self d.hOX, d.hEqX])
        (.sumOut {d.lb} (.mul (.factor d.eD m) (finsetProdExpr d.inc {d.eA, d.eB} m)))) := by
    have t0 := GenInvTNEq.cast_cast (inc := d.inc) (Prem := d.Prem) (Finset.sdiff_sdiff_eq_self d.hOX) d.hEqX
      (.sumOut (({d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.la, d.lc})) (finsetProdExpr d.inc {d.eA, d.eB} m))
    have t1 := sumOut_cast_set (inc := d.inc) (Prem := d.Prem) hW_X
      ((Finset.sdiff_sdiff_eq_self d.hOX).trans d.hEqX)
      (by rw [← hW_X]; exact (Finset.sdiff_sdiff_eq_self d.hOX).trans d.hEqX)
      (finsetProdExpr d.inc {d.eA, d.eB} m)
    have t2 := (GenInvTNEq.mul_congr (.refl (.factor d.eD m)) (t0.trans t1)).trans (.mul_cast_right _ _ _)
    have t3 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_left (inc := d.inc) (Prem := d.Prem) {d.lb} hDisjD_b
        (.factor d.eD m) (finsetProdExpr d.inc {d.eA, d.eB} m)).symm
    exact t2.trans ((GenInvTNEq.cast_congr _ t3).trans (.cast_cast _ _ _))
  have hCastDX : (d.inc d.eD ∪ (d.S₁ ∪ d.C)) \ {d.la} = d.R ∪ d.C := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, S₁, C, R, d.hIncD]
    constructor
    · rintro ⟨(rfl | rfl) | ((hS | rfl) | rfl), hna⟩
      · exact Or.inl (Or.inr rfl)
      · exact absurd rfl hna
      · exact Or.inl (Or.inl hS)
      · exact absurd rfl hna
      · exact Or.inr rfl
    · rintro ((hS | rfl) | rfl)
      · exact ⟨Or.inr (Or.inl (Or.inl hS)), fun h => d.hSa (h ▸ hS)⟩
      · exact ⟨Or.inl (Or.inl rfl), d.had.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), d.hac.symm⟩
  have c2 := (GenInvTNEq.cast_congr hCastDX ((GenInvTNEq.sumOut_congr {d.la} c1).trans (.sumOut_cast _ _ _))).trans
    (.cast_cast _ _ _)
  have c3 := c2.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_sumOut {d.lb} {d.la} _)).trans
    (.cast_cast _ _ _))
  have c4 := c3.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hProdU).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
  have c5 := sumOut_cast_set (inc := d.inc) (Prem := d.Prem)
    (by rw [hW_U]; ext l; simp : ({d.lb} : Finset L) ∪ {d.la} = ({d.eD, d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lc}))
    (by
      rw [d.hBiU]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, R, C]
      constructor
      · rintro ⟨hS | rfl | rfl | rfl | rfl, hnot⟩
        · exact Or.inl (Or.inl hS)
        · exact Or.inl (Or.inr rfl)
        · exact absurd (Or.inr rfl) hnot
        · exact absurd (Or.inl rfl) hnot
        · exact Or.inr rfl
      · rintro ((hS | rfl) | rfl)
        · exact ⟨Or.inl hS, by push Not; exact ⟨fun h => d.hSb (h ▸ hS), fun h => d.hSa (h ▸ hS)⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), by push Not; exact ⟨d.hbd.symm, d.had.symm⟩⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by push Not; exact ⟨d.hbc.symm, d.hac.symm⟩⟩)
    ((Finset.sdiff_sdiff_eq_self d.hOU).trans d.hEqU)
    (finsetProdExpr d.inc {d.eD, d.eA, d.eB} m)
  exact c4.trans (c5.trans (GenInvTNEq.cast_cast _ _ _).symm)

private lemma step1 (m : Bool) :
    GenInvTNEq d.inc d.Prem (d.sandExpr m m m m)
      (.cast d.hEmpty1
        (.sumOut (d.S ∪ {d.la, d.lb, d.lc, d.ld})
          (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.mul (.factor d.eB m) (d.sand m)))))) := by
  have hW_V : ({d.eB, d.eC, d.eD} : Finset E).biUnion d.inc \ (d.S ∪ {d.lb, d.la}) = {d.lc, d.ld} := by
    rw [d.hBiV]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hS | rfl | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl hS) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Or.inr (Or.inr rfl)) hnot
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by push Not; exact ⟨d.hSc, d.hbc.symm, d.hac.symm⟩⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by push Not; exact ⟨d.hSd, d.hbd.symm, d.had.symm⟩⟩
  have hProdV : GenInvTNEq d.inc d.Prem (finsetProdExpr d.inc {d.eB, d.eC, d.eD} m)
      (.cast (by
          rw [d.hBiV, d.hIncC, d.hIncD, d.hIncB]; ext l
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with (hS | rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> simp [*],
                 fun h => by rcases h with hS | rfl | rfl | rfl | rfl <;> simp [*]⟩)
        (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.factor d.eB m)))) := by
    have pV := d.listProd {d.eB, d.eC, d.eD} [d.eC, d.eD, d.eB] (by simp [d.hCD, d.hBC.symm, d.hBD.symm])
      (by ext e; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl <;> simp⟩) m
    have hTail : GenInvTNEq d.inc d.Prem (listProdExpr d.inc m [d.eC, d.eD, d.eB])
        (.cast (by simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
            Finset.biUnion_empty, Finset.union_empty])
          (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.factor d.eB m)))) := by
      dsimp only [listProdExpr]
      have hB : d.inc d.eB ∪ ([] : List E).toFinset.biUnion d.inc = ([d.eB] : List E).toFinset.biUnion d.inc := by
        simp
      have hDB : d.inc d.eD ∪ ([d.eB] : List E).toFinset.biUnion d.inc = ([d.eD, d.eB] : List E).toFinset.biUnion d.inc := by
        simp
      have hCDB : d.inc d.eC ∪ ([d.eD, d.eB] : List E).toFinset.biUnion d.inc = ([d.eC, d.eD, d.eB] : List E).toFinset.biUnion d.inc := by
        simp
      have tB : GenInvTNEq d.inc d.Prem
          (.mul (.factor d.eB m) (.cast (by simp : (∅ : Finset L) = ([] : List E).toFinset.biUnion d.inc) .one))
          (.cast (by simp) (.factor d.eB m)) :=
        ((GenInvTNEq.mul_cast_right _ _ _).trans (.cast_congr _ (.mul_one _))).trans (.cast_cast _ _ _)
      have tDB := (GenInvTNEq.mul_congr (.refl (.factor d.eD m)) ((GenInvTNEq.cast_congr hB tB).trans (.cast_cast _ hB _))).trans
        (.mul_cast_right _ _ _)
      have tCDB := (GenInvTNEq.mul_congr (.refl (.factor d.eC m)) ((GenInvTNEq.cast_congr hDB tDB).trans (.cast_cast _ hDB _))).trans
        (.mul_cast_right _ _ _)
      exact (GenInvTNEq.cast_congr hCDB tCDB).trans (.cast_cast _ hCDB _)
    exact pV.trans ((GenInvTNEq.cast_congr _ hTail).trans (.cast_cast _ _ _))
  have hDisjSandCD : Disjoint (d.S₁ ∪ d.S₂) {d.lc, d.ld} := by
    rw [Finset.disjoint_right]; intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_singleton]
    rcases hl with rfl | rfl
    · rintro ((h | h) | h)
      · exact d.hSc h
      · exact d.hac.symm h
      · exact d.hbc.symm h
    · rintro ((h | h) | h)
      · exact d.hSd h
      · exact d.had.symm h
      · exact d.hbd.symm h
  have v0 : GenInvTNEq d.inc d.Prem (subExpr d.inc {d.eB, d.eC, d.eD} (d.S ∪ {d.lb, d.la}) d.hOV m)
      (.cast (by
        rw [d.hIncC, d.hIncD, d.hIncB]; ext l
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(hS | rfl | rfl) | (rfl | rfl) | (rfl | rfl), hnot⟩
          · exact Or.inl hS
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr rfl) hnot
          · exact absurd (Or.inr rfl) hnot
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact absurd (Or.inl rfl) hnot
        · rintro (hS | rfl | rfl)
          · exact ⟨Or.inl (Or.inl hS), by push Not; exact ⟨fun h => d.hSc (h ▸ hS), fun h => d.hSd (h ▸ hS)⟩⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by push Not; exact ⟨d.hbc, d.hbd⟩⟩
          · exact ⟨Or.inr (Or.inl (Or.inr rfl)), by push Not; exact ⟨d.hac, d.had⟩⟩)
        (.sumOut {d.lc, d.ld} (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.factor d.eB m))))) := by
    unfold subExpr
    have a1 := sumOut_cast_set (inc := d.inc) (Prem := d.Prem) hW_V (Finset.sdiff_sdiff_eq_self d.hOV)
      (by rw [← hW_V]; exact Finset.sdiff_sdiff_eq_self d.hOV) (finsetProdExpr d.inc {d.eB, d.eC, d.eD} m)
    have a2 := (GenInvTNEq.sumOut_congr {d.lc, d.ld} hProdV).trans (.sumOut_cast _ _ _)
    exact a1.trans ((GenInvTNEq.cast_congr _ a2).trans (.cast_cast _ _ _))
  dsimp only [sandExpr]
  change GenInvTNEq d.inc d.Prem
    (.cast d.hSandCast (.sumOut (d.S ∪ {d.la, d.lb}) (.mul (subExpr d.inc {d.eB, d.eC, d.eD} (d.S ∪ {d.lb, d.la}) d.hOV m) (d.sand m)))) _
  have v1 := (GenInvTNEq.mul_congr v0 (.refl (d.sand m))).trans (.mul_cast_left _ _ _)
  have v2 := GenInvTNEq.cast_move_right _
    (GenInvTNEq.sumOut_mul_pull_right (inc := d.inc) (Prem := d.Prem) {d.lc, d.ld} hDisjSandCD
      (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.factor d.eB m))) (d.sand m)).symm
  have v3 : GenInvTNEq d.inc d.Prem
      (.mul (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.factor d.eB m))) (d.sand m))
      (.cast (by simp only [Finset.union_assoc])
        (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.mul (.factor d.eB m) (d.sand m))))) :=
    ((GenInvTNEq.mul_assoc _ _ _).trans
      (.cast_congr _ ((GenInvTNEq.mul_congr (.refl _) (.mul_assoc _ _ _)).trans
        (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
  have v13 := v1.trans ((GenInvTNEq.cast_congr _ (v2.trans ((GenInvTNEq.cast_congr _
    ((GenInvTNEq.sumOut_congr {d.lc, d.ld} v3).trans (.sumOut_cast _ _ _))).trans
      (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
  have v4 := (GenInvTNEq.cast_congr d.hSandCast ((GenInvTNEq.sumOut_congr (d.S ∪ {d.la, d.lb}) v13).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
  have v5 := v4.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut {d.lc, d.ld} (d.S ∪ {d.la, d.lb}) _)).trans
    (.cast_cast _ _ _))
  exact v5.trans (sumOut_cast_set (inc := d.inc) (Prem := d.Prem)
    (by ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with (rfl | rfl) | (hS | rfl | rfl) <;> simp [*],
               fun h => by rcases h with hS | rfl | rfl | rfl | rfl <;> simp [*]⟩ :
      ({d.lc, d.ld} : Finset L) ∪ (d.S ∪ {d.la, d.lb}) = d.S ∪ {d.la, d.lb, d.lc, d.ld})
    _ d.hEmpty1 _)

private lemma hPullBGoal : d.S₁ ∪ d.C = (d.inc d.eB ∪ (d.S₁ ∪ d.S₂)) \ {d.lb} := by
  rw [d.hIncB]; ext l
  simp only [S₁, S₂, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((hS | rfl) | rfl)
    · exact ⟨Or.inr (Or.inl (Or.inl hS)), fun h => d.hSb (h ▸ hS)⟩
    · exact ⟨Or.inr (Or.inl (Or.inr rfl)), d.hab⟩
    · exact ⟨Or.inl (Or.inr rfl), d.hbc.symm⟩
  · rintro ⟨(rfl | rfl) | ((hS | rfl) | rfl), hnb⟩
    · exact absurd rfl hnb
    · exact Or.inr rfl
    · exact Or.inl (Or.inl hS)
    · exact Or.inl (Or.inr rfl)
    · exact absurd rfl hnb

private lemma pullB (m : Bool) :
    GenInvTNEq d.inc d.Prem (.sumOut {d.lb} (.mul (.factor d.eB m) (d.sand m)))
      (.cast d.hPullBGoal (d.sand' m)) := by
  have hRV : Disjoint d.R (d.inc d.eB) := by
    rw [d.hIncB, Finset.disjoint_right]; intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [R, Finset.mem_union, Finset.mem_singleton]
    rcases hl with rfl | rfl
    · rintro (h | h); exact d.hSb h; exact d.hbd h
    · rintro (h | h); exact d.hSc h; exact d.hcd h
  have hS₁V : Disjoint d.S₁ (d.inc d.eB) := by
    rw [d.hIncB, Finset.disjoint_right]; intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [S₁, Finset.mem_union, Finset.mem_singleton]
    rcases hl with rfl | rfl
    · rintro (h | h); exact d.hSb h; exact d.hab.symm h
    · rintro (h | h); exact d.hSc h; exact d.hac.symm h
  dsimp only [sand, sand']
  have b0 := (GenInvTNEq.sumOut_congr (Prem := d.Prem) {d.lb}
    (.mul_comm (.factor d.eB m) (.genInvContr d.hRC d.hS₁C d.hRS₂ d.h12 (d.eX m) (d.eU m) (d.eY m)))).trans
    (.sumOut_cast _ _ _)
  have b1 := GenInvTNEq.genInv_mul_right (inc := d.inc) (Prem := d.Prem)
    d.hRC d.hS₁C d.hRS₂ d.h12 hRV hS₁V (d.eX m) (d.eU m) (d.eY m) (.factor d.eB m)
  have b2 := (GenInvTNEq.sumOut_congr {d.lb} b1).trans (.sumOut_cast _ _ _)
  have b3 := GenInvTNEq.genInv_sumOut_right (inc := d.inc) (Prem := d.Prem)
    d.hRC d.hS₁C (Finset.disjoint_union_right.mpr ⟨d.hRS₂, hRV⟩)
    (Finset.disjoint_union_right.mpr ⟨d.h12, hS₁V⟩)
    {d.lb} d.hRS₂.symm d.h12.symm
    (d.eX m) (d.eU m) (.cast (Finset.union_assoc d.R d.S₂ (d.inc d.eB)) (.mul (d.eY m) (.factor d.eB m)))
  have hS2New : (d.S₂ ∪ d.inc d.eB) \ {d.lb} = d.C := by
    rw [d.hIncB]; ext l
    simp only [S₂, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnb⟩
      · exact absurd rfl hnb
      · exact absurd rfl hnb
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), d.hbc.symm⟩
  have hB_cast : (d.R ∪ (d.S₂ ∪ d.inc d.eB)) \ {d.lb} = d.R ∪ ((d.S₂ ∪ d.inc d.eB) \ {d.lb}) := by
    rw [Finset.union_sdiff_distrib, d.hRS₂.sdiff_eq_left]
  have b4 := genInvContr_cast_S2 (inc := d.inc) (Prem := d.Prem) hS2New
    d.hRC d.hS₁C (Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨d.hRS₂, hRV⟩))
    (Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨d.h12, hS₁V⟩))
    d.hRC d.hS₁C (by rw [hS2New]; exact d.hPullBGoal) d.hPullBGoal (d.eX m) (d.eU m)
    (.cast hB_cast (.sumOut {d.lb} (.cast (Finset.union_assoc d.R d.S₂ (d.inc d.eB)) (.mul (d.eY m) (.factor d.eB m)))))
  have bFlank : GenInvTNEq d.inc d.Prem
      (.cast (by rw [hS2New])
        (.cast hB_cast (.sumOut {d.lb} (.cast (Finset.union_assoc d.R d.S₂ (d.inc d.eB)) (.mul (d.eY m) (.factor d.eB m))))))
      (d.eU m) := by
    have c1 : GenInvTNEq d.inc d.Prem
        (.cast (by rw [hS2New])
          (.cast hB_cast (.sumOut {d.lb} (.cast (Finset.union_assoc d.R d.S₂ (d.inc d.eB)) (.mul (d.eY m) (.factor d.eB m))))))
        (.cast (by rw [Finset.union_assoc, hB_cast, hS2New])
          (.sumOut {d.lb} (.mul (d.eY m) (.factor d.eB m)))) :=
      (GenInvTNEq.cast_cast _ _ _).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))
    exact c1.trans (d.U_eq_YB m)
  exact (b0.trans ((GenInvTNEq.cast_congr _ (b2.trans ((GenInvTNEq.cast_congr _ b3).trans
    (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))).trans
    (b4.trans (.cast_congr d.hPullBGoal (.genInv_congr d.hRC d.hS₁C d.hRC d.hS₁C (.refl _) (.refl _) bFlank)))

private lemma hPullDGoal : d.R ∪ d.C = (d.inc d.eD ∪ (d.S₁ ∪ d.C)) \ {d.la} := by
  rw [d.hIncD]; ext l
  simp only [S₁, C, R, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((hS | rfl) | rfl)
    · exact ⟨Or.inr (Or.inl (Or.inl hS)), fun h => d.hSa (h ▸ hS)⟩
    · exact ⟨Or.inl (Or.inl rfl), d.had.symm⟩
    · exact ⟨Or.inr (Or.inr rfl), d.hac.symm⟩
  · rintro ⟨(rfl | rfl) | ((hS | rfl) | rfl), hna⟩
    · exact Or.inl (Or.inr rfl)
    · exact absurd rfl hna
    · exact Or.inl (Or.inl hS)
    · exact absurd rfl hna
    · exact Or.inr rfl

private lemma pullD (m : Bool) :
    GenInvTNEq d.inc d.Prem (.sumOut {d.la} (.mul (.factor d.eD m) (d.sand' m)))
      (.cast d.hPullDGoal (d.eU m)) := by
  have hUC : Disjoint (d.inc d.eD) d.C := by
    rw [d.hIncD, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨d.hcd, d.hac.symm⟩
  dsimp only [sand']
  have d1 := GenInvTNEq.genInv_mul_left (inc := d.inc) (Prem := d.Prem)
    d.hRC d.hS₁C d.hRC d.hS₁C hUC hUC (.factor d.eD m) (d.eX m) (d.eU m) (d.eU m)
  have d2 := (GenInvTNEq.sumOut_congr {d.la} d1).trans (.sumOut_cast _ _ _)
  have d3 := GenInvTNEq.genInv_sumOut_left (inc := d.inc) (Prem := d.Prem)
    d.hRC (Finset.disjoint_union_left.mpr ⟨hUC, d.hS₁C⟩) d.hRC
    (Finset.disjoint_union_left.mpr ⟨hUC, d.hS₁C⟩)
    {d.la} (Finset.disjoint_singleton.mpr d.hac) (Finset.disjoint_singleton.mpr d.hac)
    (.cast (Finset.union_assoc (d.inc d.eD) d.S₁ d.C).symm (.mul (.factor d.eD m) (d.eX m))) (d.eU m) (d.eU m)
  have hS1New : (d.inc d.eD ∪ d.S₁) \ {d.la} = d.R := by
    rw [d.hIncD]; ext l
    simp only [S₁, R, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl) | (hS | rfl), hna⟩
      · exact Or.inr rfl
      · exact absurd rfl hna
      · exact Or.inl hS
      · exact absurd rfl hna
    · rintro (hS | rfl)
      · exact ⟨Or.inr (Or.inl hS), fun h => d.hSa (h ▸ hS)⟩
      · exact ⟨Or.inl (Or.inl rfl), d.had.symm⟩
  have hD_cast : ((d.inc d.eD ∪ d.S₁) ∪ d.C) \ {d.la} = ((d.inc d.eD ∪ d.S₁) \ {d.la}) ∪ d.C := by
    rw [Finset.union_sdiff_distrib, (Finset.disjoint_singleton.mpr d.hac.symm).sdiff_eq_left]
  have d4 := genInvContr_cast_S1 (inc := d.inc) (Prem := d.Prem) hS1New
    d.hRC (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_union_left.mpr ⟨hUC, d.hS₁C⟩))
    d.hRC (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_union_left.mpr ⟨hUC, d.hS₁C⟩))
    d.hRC d.hRC (by rw [hS1New]; exact d.hPullDGoal) d.hPullDGoal
    (.cast hD_cast (.sumOut {d.la} (.cast (Finset.union_assoc (d.inc d.eD) d.S₁ d.C).symm (.mul (.factor d.eD m) (d.eX m)))))
    (d.eU m) (d.eU m)
  have dFlank : GenInvTNEq d.inc d.Prem
      (.cast (by rw [hS1New])
        (.cast hD_cast (.sumOut {d.la} (.cast (Finset.union_assoc (d.inc d.eD) d.S₁ d.C).symm (.mul (.factor d.eD m) (d.eX m))))))
      (d.eU m) := by
    have c1 : GenInvTNEq d.inc d.Prem
        (.cast (by rw [hS1New])
          (.cast hD_cast (.sumOut {d.la} (.cast (Finset.union_assoc (d.inc d.eD) d.S₁ d.C).symm (.mul (.factor d.eD m) (d.eX m))))))
        (.cast (by rw [← Finset.union_assoc, hD_cast, hS1New])
          (.sumOut {d.la} (.mul (.factor d.eD m) (d.eX m)))) :=
      (GenInvTNEq.cast_cast _ _ _).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))
    exact c1.trans (d.U_eq_DX m)
  exact (d2.trans ((GenInvTNEq.cast_congr _ d3).trans (.cast_cast _ _ _))).trans
    (d4.trans (.cast_congr d.hPullDGoal
      ((GenInvTNEq.genInv_congr d.hRC d.hRC d.hRC d.hRC dFlank (.refl _) (.refl _)).trans
        (.genInv_self d.hRC (d.eU m)))))

private lemma step2 (m : Bool) :
    GenInvTNEq d.inc d.Prem
      (.cast d.hEmpty1
        (.sumOut (d.S ∪ {d.la, d.lb, d.lc, d.ld})
          (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.mul (.factor d.eB m) (d.sand m))))))
      (.cast d.hEmpty2
        (.sumOut (d.S ∪ {d.lc, d.ld}) (.mul (.factor d.eC m) (d.eU m)))) := by
  have hDisjCD_b : Disjoint (d.inc d.eC ∪ d.inc d.eD) {d.lb} := by
    rw [d.hIncC, d.hIncD, Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rintro ((h | h | h) | (h | h))
    · exact d.hSb h
    · exact d.hbc h
    · exact d.hbd h
    · exact d.hbd h
    · exact d.hab.symm h
  have hDisjC_a : Disjoint (d.inc d.eC) {d.la} := by
    rw [d.hIncC, Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact d.hSa h
    · exact d.hac h
    · exact d.had h
  have hSplit1 : d.S ∪ {d.la, d.lb, d.lc, d.ld} = ({d.lb} : Finset L) ∪ (({d.la} : Finset L) ∪ (d.S ∪ {d.lc, d.ld})) := by
    ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with hS | rfl | rfl | rfl | rfl <;> simp [*],
           fun h => by rcases h with rfl | rfl | (hS | rfl | rfl) <;> simp [*]⟩
  have p1 := sumOut_cast_set (inc := d.inc) (Prem := d.Prem) hSplit1 d.hEmpty1
    (by rw [← hSplit1]; exact d.hEmpty1)
    (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.mul (.factor d.eB m) (d.sand m))))
  have p2 := p1.trans ((GenInvTNEq.cast_congr _ (.sumOut_split {d.lb} ({d.la} ∪ (d.S ∪ {d.lc, d.ld})) _)).trans (.cast_cast _ _ _))
  have p3_in : GenInvTNEq d.inc d.Prem
      (.sumOut {d.lb} (.mul (.factor d.eC m) (.mul (.factor d.eD m) (.mul (.factor d.eB m) (d.sand m)))))
      (.cast (by
          rw [Finset.union_sdiff_distrib,
              (Finset.disjoint_of_subset_left Finset.subset_union_left hDisjCD_b).sdiff_eq_left,
              Finset.union_sdiff_distrib,
              (Finset.disjoint_of_subset_left Finset.subset_union_right hDisjCD_b).sdiff_eq_left,
              d.hPullBGoal])
        (.mul (.factor d.eC m) (.mul (.factor d.eD m) (d.sand' m)))) := by
    have a1 := GenInvTNEq.sumOut_mul_pull_left (inc := d.inc) (Prem := d.Prem) {d.lb}
      (Finset.disjoint_of_subset_left Finset.subset_union_left hDisjCD_b)
      (.factor d.eC m) (.mul (.factor d.eD m) (.mul (.factor d.eB m) (d.sand m)))
    have a2 := GenInvTNEq.sumOut_mul_pull_left (inc := d.inc) (Prem := d.Prem) {d.lb}
      (Finset.disjoint_of_subset_left Finset.subset_union_right hDisjCD_b)
      (.factor d.eD m) (.mul (.factor d.eB m) (d.sand m))
    have a3 := (GenInvTNEq.mul_congr (.refl (.factor d.eD m)) (d.pullB m)).trans (.mul_cast_right _ _ _)
    have a23 := a2.trans ((GenInvTNEq.cast_congr _ a3).trans (.cast_cast _ _ _))
    have a4 := (GenInvTNEq.mul_congr (.refl (.factor d.eC m)) a23).trans (.mul_cast_right _ _ _)
    exact a1.trans ((GenInvTNEq.cast_congr _ a4).trans (.cast_cast _ _ _))
  have p3 := p2.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr ({d.la} ∪ (d.S ∪ {d.lc, d.ld})) p3_in).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
  have p4 := p3.trans ((GenInvTNEq.cast_congr _ (.sumOut_split {d.la} (d.S ∪ {d.lc, d.ld}) _)).trans (.cast_cast _ _ _))
  have p5_in : GenInvTNEq d.inc d.Prem
      (.sumOut {d.la} (.mul (.factor d.eC m) (.mul (.factor d.eD m) (d.sand' m))))
      (.cast (by rw [Finset.union_sdiff_distrib, hDisjC_a.sdiff_eq_left, d.hPullDGoal])
        (.mul (.factor d.eC m) (d.eU m))) := by
    have a1 := GenInvTNEq.sumOut_mul_pull_left (inc := d.inc) (Prem := d.Prem) {d.la} hDisjC_a
      (.factor d.eC m) (.mul (.factor d.eD m) (d.sand' m))
    have a2 := (GenInvTNEq.mul_congr (.refl (.factor d.eC m)) (d.pullD m)).trans (.mul_cast_right _ _ _)
    exact a1.trans ((GenInvTNEq.cast_congr _ a2).trans (.cast_cast _ _ _))
  exact p4.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr (d.S ∪ {d.lc, d.ld}) p5_in).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))

private lemma step3 (m : Bool) :
    GenInvTNEq d.inc d.Prem
      (.cast d.hEmpty2 (.sumOut (d.S ∪ {d.lc, d.ld}) (.mul (.factor d.eC m) (d.eU m))))
      (fullExpr d.inc m) := by
  have hW_U : ({d.eD, d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lc}) = {d.la, d.lb} := by
    rw [d.hBiU]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hS | rfl | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl hS) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Or.inr (Or.inr rfl)) hnot
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by push Not; exact ⟨d.hSa, d.had, d.hac⟩⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by push Not; exact ⟨d.hSb, d.hbd, d.hbc⟩⟩
  have hDisjC_ab : Disjoint (d.inc d.eC) {d.la, d.lb} := by
    rw [d.hIncC, Finset.disjoint_right]; intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hl with rfl | rfl
    · rintro (h | h | h); exact d.hSa h; exact d.hac h; exact d.had h
    · rintro (h | h | h); exact d.hSb h; exact d.hbc h; exact d.hbd h
  have hProdAll : GenInvTNEq d.inc d.Prem
      (.mul (.factor d.eC m) (finsetProdExpr d.inc {d.eD, d.eA, d.eB} m))
      (.cast (by
          rw [d.hIncC, d.hBiU, d.hBiAll]; ext l
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with hS | rfl | rfl | rfl | rfl <;> simp [*],
                 fun h => by rcases h with (hS | rfl | rfl) | (hS | rfl | rfl | rfl | rfl) <;> simp [*]⟩)
        (finsetProdExpr d.inc Finset.univ m)) := by
    have pU := d.listProd {d.eD, d.eA, d.eB} [d.eD, d.eA, d.eB] (by simp [d.hAD.symm, d.hBD.symm, d.hAB])
      (by ext e; simp) m
    have pAll := d.listProd Finset.univ [d.eC, d.eD, d.eA, d.eB]
      (by simp [d.hCD, d.hAC.symm, d.hBC.symm, d.hAD.symm, d.hBD.symm, d.hAB])
      (by rw [← d.hUniv]; ext e
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩) m
    have h1 := (GenInvTNEq.mul_congr (.refl (.factor d.eC m)) pU).trans (.mul_cast_right _ _ _)
    have h2 : GenInvTNEq d.inc d.Prem (.mul (.factor d.eC m) (listProdExpr d.inc m [d.eD, d.eA, d.eB]))
        (.cast (by rw [List.toFinset_cons, Finset.biUnion_insert]) (listProdExpr d.inc m [d.eC, d.eD, d.eA, d.eB])) := by
      dsimp only [listProdExpr]; exact (GenInvTNEq.cast_inv _ _).symm
    exact (h1.trans ((GenInvTNEq.cast_congr _ h2).trans (.cast_cast _ _ _))).trans
      ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ pAll.symm))
  dsimp only [eU, subExpr]
  have t0 := GenInvTNEq.cast_cast (inc := d.inc) (Prem := d.Prem) (Finset.sdiff_sdiff_eq_self d.hOU) d.hEqU
    (.sumOut (({d.eD, d.eA, d.eB} : Finset E).biUnion d.inc \ (d.S ∪ {d.ld, d.lc})) (finsetProdExpr d.inc {d.eD, d.eA, d.eB} m))
  have t1 := sumOut_cast_set (inc := d.inc) (Prem := d.Prem) hW_U
    ((Finset.sdiff_sdiff_eq_self d.hOU).trans d.hEqU)
    (by rw [← hW_U]; exact (Finset.sdiff_sdiff_eq_self d.hOU).trans d.hEqU)
    (finsetProdExpr d.inc {d.eD, d.eA, d.eB} m)
  have t2 := (GenInvTNEq.mul_congr (.refl (.factor d.eC m)) (t0.trans t1)).trans (.mul_cast_right _ _ _)
  have t3 := GenInvTNEq.cast_move_right _
    (GenInvTNEq.sumOut_mul_pull_left (inc := d.inc) (Prem := d.Prem) {d.la, d.lb} hDisjC_ab
      (.factor d.eC m) (finsetProdExpr d.inc {d.eD, d.eA, d.eB} m)).symm
  have t4 := (GenInvTNEq.cast_congr d.hEmpty2 ((GenInvTNEq.sumOut_congr (d.S ∪ {d.lc, d.ld})
    (t2.trans ((GenInvTNEq.cast_congr _ t3).trans (.cast_cast _ _ _)))).trans (.sumOut_cast _ _ _))).trans
    (.cast_cast _ _ _)
  have t5 := t4.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut {d.la, d.lb} (d.S ∪ {d.lc, d.ld}) _)).trans
    (.cast_cast _ _ _))
  have t6 := t5.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hProdAll).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
  unfold fullExpr subExpr
  exact t6.trans (sumOut_cast_set (inc := d.inc) (Prem := d.Prem)
    (by rw [d.hBiAll, Finset.sdiff_empty]; ext l
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with (rfl | rfl) | (hS | rfl | rfl) <;> simp [*],
               fun h => by rcases h with hS | rfl | rfl | rfl | rfl <;> simp [*]⟩) _ _ _)

end FourFactorChordData

/-- **Unified 4-Factor Chord Theorem (`fourFactor_chord_genInvTNEq`):**
On ANY 4-factor hypergraph `(E, L, inc)` with 4 distinct factors `{eA, eB, eC, eD} = univ`,
4 distinct cycle legs `la, lb, lc, ld`, and an arbitrary chord leg set `S` disjoint from
`{la, lb, lc, ld}` (`inc eA = S ∪ {la, lb}`, `inc eB = {lb, lc}`, `inc eC = S ∪ {lc, ld}`,
`inc eD = {ld, la}`), the 4 exact-boundary premises `{eA, eB}`, `{eD, eA}`, `{eD, eA, eB}`,
`{eB, eC, eD}` yield a pure 1-inverse + 4-swap `GenInvTNEq` derivation of
`fullExpr inc false = fullExpr inc true`!
This simultaneously proves BOTH exceptional sliced families (`6240` and `6528`) on `Θ(1,2,2)`
(with `S = {0}`) AND the non-switch `{3, 6, 7, 13}` orbit on `C₄` (with `S = ∅`). -/
theorem fourFactor_chord_genInvTNEq {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (eA eB eC eD : E)
    (hAB : eA ≠ eB) (hAC : eA ≠ eC) (hAD : eA ≠ eD)
    (hBC : eB ≠ eC) (hBD : eB ≠ eD) (hCD : eC ≠ eD)
    (hUniv : ({eA, eB, eC, eD} : Finset E) = Finset.univ)
    (la lb lc ld : L) (S : Finset L)
    (hab : la ≠ lb) (hac : la ≠ lc) (had : la ≠ ld)
    (hbc : lb ≠ lc) (hbd : lb ≠ ld) (hcd : lc ≠ ld)
    (hSa : la ∉ S) (hSb : lb ∉ S) (hSc : lc ∉ S) (hSd : ld ∉ S)
    (hIncA : inc eA = S ∪ {la, lb}) (hIncB : inc eB = {lb, lc})
    (hIncC : inc eC = S ∪ {lc, ld}) (hIncD : inc eD = {ld, la})
    (hPX : ({eA, eB}, S ∪ {la, lc}) ∈ Prem)
    (hPY : ({eD, eA}, S ∪ {ld, lb}) ∈ Prem)
    (hPU : ({eD, eA, eB}, S ∪ {ld, lc}) ∈ Prem)
    (hPV : ({eB, eC, eD}, S ∪ {lb, la}) ∈ Prem) :
    GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true) := by
  let d : FourFactorChordData E L :=
    ⟨inc, Prem, eA, eB, eC, eD, hAB, hAC, hAD, hBC, hBD, hCD, hUniv,
     la, lb, lc, ld, S, hab, hac, had, hbc, hbd, hcd, hSa, hSb, hSc, hSd,
     hIncA, hIncB, hIncC, hIncD⟩
  have hSandF : GenInvTNEq inc Prem (d.sandExpr false false false false) (fullExpr inc false) :=
    (d.step1 false).trans ((d.step2 false).trans (d.step3 false))
  have hSandT : GenInvTNEq inc Prem (d.sandExpr true true true true) (fullExpr inc true) :=
    (d.step1 true).trans ((d.step2 true).trans (d.step3 true))
  have hSwap : GenInvTNEq inc Prem (d.sandExpr false false false false) (d.sandExpr true true true true) := by
    dsimp only [FourFactorChordData.sandExpr, FourFactorChordData.eX, FourFactorChordData.eU, FourFactorChordData.eY]
    exact .cast_congr _ (.sumOut_congr (S ∪ {la, lb})
      (.mul_congr (.premiseSwap hPV d.hOV)
        (.genInv_congr d.hRC d.hS₁C d.hRS₂ d.h12
          (.cast_congr d.hEqX (.premiseSwap hPX d.hOX))
          (.cast_congr d.hEqU (.premiseSwap hPU d.hOU))
          (.cast_congr d.hEqY (.premiseSwap hPY d.hOY)))))
  exact hSandF.symm.trans (hSwap.trans hSandT)

private lemma theta122_mem_boundaryLegs_iff (S : Finset (Fin 4)) (l : Fin 5) :
    l ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc S ↔
      (theta122Ep1 l ∈ S ∧ theta122Ep2 l ∉ S) ∨ (theta122Ep2 l ∈ S ∧ theta122Ep1 l ∉ S) := by
  have hDeg := theta122_isDegTwo l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨e1, he1S, hl1⟩, ⟨e2, he2S, hl2⟩⟩
    rcases (hDeg.2 e1).mp hl1 with rfl | rfl <;> rcases (hDeg.2 e2).mp hl2 with rfl | rfl
    · exact absurd he1S he2S
    · exact Or.inl ⟨he1S, he2S⟩
    · exact Or.inr ⟨he1S, he2S⟩
    · exact absurd he1S he2S
  · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact ⟨⟨theta122Ep1 l, h1, (hDeg.2 _).mpr (Or.inl rfl)⟩,
             ⟨theta122Ep2 l, h2, (hDeg.2 _).mpr (Or.inr rfl)⟩⟩
    · exact ⟨⟨theta122Ep2 l, h2, (hDeg.2 _).mpr (Or.inr rfl)⟩,
             ⟨theta122Ep1 l, h1, (hDeg.2 _).mpr (Or.inl rfl)⟩⟩

private lemma theta122_boundaryLegs_eq (S : Finset (Fin 4)) (O : Finset (Fin 5))
    (h : ∀ l : Fin 5, l ∈ O ↔
      (theta122Ep1 l ∈ S ∧ theta122Ep2 l ∉ S) ∨ (theta122Ep2 l ∈ S ∧ theta122Ep1 l ∉ S)) :
    boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc S = O := by
  ext l; rw [theta122_mem_boundaryLegs_iff, h]

/-- **Pure `GenInvTNEq` Compilation of BOTH Exceptional Sliced Families (`6240` and `6528`) on `Θ(1,2,2)`:**
Uses `fourFactor_chord_genInvTNEq` with chord `S = {0}` (1 inner inverse + 4 swaps)! -/
theorem theta122_sliced_genInvTNEq
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary TCMultiPortNoGoAndTheta122.theta122Inc p.1 p.2)
    {inc' : Nat} (hSub : inc' &&& premMask13 Prem = inc')
    (hSl : isSlicedSuperset inc' = true) :
    GenInvTNEq TCMultiPortNoGoAndTheta122.theta122Inc Prem
      (fullExpr TCMultiPortNoGoAndTheta122.theta122Inc false)
      (fullExpr TCMultiPortNoGoAndTheta122.theta122Inc true) := by
  have hMemOfBit : ∀ j < 13, inc'.testBit j = true →
      (maskToFinset4 (scopeMask13 j),
       boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (maskToFinset4 (scopeMask13 j))) ∈ Prem := by
    intro j hj hbit
    have hPmBit : (premMask13 Prem).testBit j = true := by
      have h := congrArg (fun n => n.testBit j) hSub
      rw [Nat.testBit_and, hbit, Bool.true_and] at h
      exact h
    rcases (testBit_premMask13 Prem hj).mp hPmBit with ⟨p, hpMem, hpMask⟩
    have hA : maskToFinset4 (scopeMask13 j) = p.1 := by rw [← hpMask, maskToFinset4_fin4Mask]
    have hO : p.2 = boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc p.1 :=
      (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry p hpMem)
    rcases p with ⟨A, O⟩; dsimp only at hA hO
    subst hO; rw [hA]; exact hpMem
  have hBitOfAnd : ∀ m : Nat, (m &&& inc' == m) = true → ∀ j, m.testBit j = true → inc'.testBit j = true := by
    intro m hm j hj
    have heq : m &&& inc' = m := by simpa [beq_iff_eq] using hm
    have h := congrArg (fun n => n.testBit j) heq
    rw [Nat.testBit_and, hj, Bool.true_and] at h
    exact h
  unfold isSlicedSuperset at hSl
  rcases Bool.or_eq_true _ _ |>.mp hSl with h1 | h2
  · -- Family 1 (`6240`): scopes `{5, 9, 13, 14}` = bits `{5, 6, 11, 12}`!
    -- `eA = 0, eB = 2, eC = 1, eD = 3`, `la = 2, lb = 1, lc = 3, ld = 4`, `S = {0}`!
    have hp5 := hMemOfBit 5 (by omega) (hBitOfAnd 6240 h1 5 (by decide))
    have hp6 := hMemOfBit 6 (by omega) (hBitOfAnd 6240 h1 6 (by decide))
    have hp11 := hMemOfBit 11 (by omega) (hBitOfAnd 6240 h1 11 (by decide))
    have hp12 := hMemOfBit 12 (by omega) (hBitOfAnd 6240 h1 12 (by decide))
    refine fourFactor_chord_genInvTNEq TCMultiPortNoGoAndTheta122.theta122Inc Prem
      0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      2 1 3 4 {0} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_
    · have hA : maskToFinset4 (scopeMask13 5) = ({0, 2} : Finset (Fin 4)) := by decide
      rw [hA] at hp5
      rwa [theta122_boundaryLegs_eq {0, 2} ({0} ∪ {2, 3}) (by decide)] at hp5
    · have hA : maskToFinset4 (scopeMask13 6) = ({3, 0} : Finset (Fin 4)) := by decide
      rw [hA] at hp6
      rwa [theta122_boundaryLegs_eq {3, 0} ({0} ∪ {4, 1}) (by decide)] at hp6
    · have hA : maskToFinset4 (scopeMask13 11) = ({3, 0, 2} : Finset (Fin 4)) := by decide
      rw [hA] at hp11
      rwa [theta122_boundaryLegs_eq {3, 0, 2} ({0} ∪ {4, 3}) (by decide)] at hp11
    · have hA : maskToFinset4 (scopeMask13 12) = ({2, 1, 3} : Finset (Fin 4)) := by decide
      rw [hA] at hp12
      rwa [theta122_boundaryLegs_eq {2, 1, 3} ({0} ∪ {1, 2}) (by decide)] at hp12
  · -- Family 2 (`6528`): scopes `{6, 10, 13, 14}` = bits `{7, 8, 11, 12}`!
    -- `eA = 1, eB = 2, eC = 0, eD = 3`, `la = 4, lb = 3, lc = 1, ld = 2`, `S = {0}`!
    have hp7 := hMemOfBit 7 (by omega) (hBitOfAnd 6528 h2 7 (by decide))
    have hp8 := hMemOfBit 8 (by omega) (hBitOfAnd 6528 h2 8 (by decide))
    have hp11 := hMemOfBit 11 (by omega) (hBitOfAnd 6528 h2 11 (by decide))
    have hp12 := hMemOfBit 12 (by omega) (hBitOfAnd 6528 h2 12 (by decide))
    refine fourFactor_chord_genInvTNEq TCMultiPortNoGoAndTheta122.theta122Inc Prem
      1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      4 3 1 2 {0} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_
    · have hA : maskToFinset4 (scopeMask13 7) = ({1, 2} : Finset (Fin 4)) := by decide
      rw [hA] at hp7
      rwa [theta122_boundaryLegs_eq {1, 2} ({0} ∪ {4, 1}) (by decide)] at hp7
    · have hA : maskToFinset4 (scopeMask13 8) = ({3, 1} : Finset (Fin 4)) := by decide
      rw [hA] at hp8
      rwa [theta122_boundaryLegs_eq {3, 1} ({0} ∪ {2, 3}) (by decide)] at hp8
    · have hA : maskToFinset4 (scopeMask13 12) = ({3, 1, 2} : Finset (Fin 4)) := by decide
      rw [hA] at hp12
      rwa [theta122_boundaryLegs_eq {3, 1, 2} ({0} ∪ {2, 1}) (by decide)] at hp12
    · have hA : maskToFinset4 (scopeMask13 11) = ({2, 0, 3} : Finset (Fin 4)) := by decide
      rw [hA] at hp11
      rwa [theta122_boundaryLegs_eq {2, 0, 3} ({0} ∪ {3, 4}) (by decide)] at hp11

/-- **Pure `GenInvTNEq` Compilation of `isSwitchEntailing` on `Θ(1,2,2)` (`genInvTNEq_of_isSwitchEntailing`):**
Compiles the computable BFS switch verifier directly into `GenInvTNEq` via `genInvTNEq_switch_step`! -/
theorem genInvTNEq_of_isSwitchEntailing
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary TCMultiPortNoGoAndTheta122.theta122Inc p.1 p.2)
    {inc' : Nat} (hSub : inc' &&& premMask13 Prem = inc')
    (hSw : isSwitchEntailing inc' = true) :
    GenInvTNEq TCMultiPortNoGoAndTheta122.theta122Inc Prem
      (fullExpr TCMultiPortNoGoAndTheta122.theta122Inc false)
      (fullExpr TCMultiPortNoGoAndTheta122.theta122Inc true) := by
  let colorOf (w : Nat) : Fin 4 → Bool := fun e => w.testBit e.val
  let reachEq (w : Nat) : Prop :=
    GenInvTNEq TCMultiPortNoGoAndTheta122.theta122Inc Prem
      (fullExprMixed TCMultiPortNoGoAndTheta122.theta122Inc (colorOf 0))
      (fullExprMixed TCMultiPortNoGoAndTheta122.theta122Inc (colorOf w))
  have hScopePrem : ∀ j < 13, ((inc' >>> j) &&& 1 == 1) = true →
      (maskToFinset4 (scopeMask13 j),
       boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (maskToFinset4 (scopeMask13 j))) ∈ Prem := by
    intro j hj hbit
    have hIncBit : inc'.testBit j = true := by
      have h1 : (inc' >>> j) &&& 1 = 1 := by simpa [beq_iff_eq] using hbit
      have := congrArg (fun x => x.testBit 0) h1
      simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
    have hPmBit : (premMask13 Prem).testBit j = true := by
      have h := congrArg (fun n => n.testBit j) hSub
      rw [Nat.testBit_and, hIncBit, Bool.true_and] at h
      exact h
    rcases (testBit_premMask13 Prem hj).mp hPmBit with ⟨p, hpMem, hpMask⟩
    have hA : maskToFinset4 (scopeMask13 j) = p.1 := by rw [← hpMask, maskToFinset4_fin4Mask]
    have hO : p.2 = boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc p.1 :=
      (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry p hpMem)
    rcases p with ⟨A, O⟩; dsimp only at hA hO
    subst hO; rw [hA]; exact hpMem
  have hTestBitOfShr : ∀ (x k : Nat), (((x >>> k) &&& 1) == 1) = true ↔ x.testBit k = true := by
    intro x k
    rw [beq_iff_eq]
    constructor
    · intro h
      have := congrArg (fun y => y.testBit 0) h
      simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
    · intro h
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      cases i with
      | zero => simpa using h
      | succ i =>
        have h1 : (1 : Nat).testBit (i + 1) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (show 1 < 2 ^ (i + 1) by have := Nat.one_le_two_pow (n := i); rw [pow_succ]; omega)]
          rfl
        simp [h1]
  have hSwitchLoop : ∀ (s : Nat), s < 16 →
      (maskToFinset4 s, boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (maskToFinset4 s)) ∈ Prem →
      ∀ (seen : Nat), (∀ w < 16, seen.testBit w = true → reachEq w) →
      ∀ (k acc : Nat), k ≤ 16 → (∀ w < 16, acc.testBit w = true → reachEq w) →
      ∀ w < 16, (switchStepLoop s seen k acc).testBit w = true → reachEq w := by
    intro s hs16 hPremS seen hSeen k
    induction k with
    | zero => intro acc _ hAcc w hw hbit; exact hAcc w hw hbit
    | succ k ih =>
      intro acc hk hAcc w hw hbit
      unfold switchStepLoop at hbit
      apply ih _ (by omega) _ w hw hbit
      intro w' hw' hbit'
      by_cases hCond : ((((seen >>> k) &&& 1 == 1) && (((k &&& s) == 0) || ((k &&& s) == s))) = true)
      · simp only [hCond, ↓reduceIte] at hbit'
        have hOr : acc.testBit w' = true ∨ (1 <<< (k ^^^ s)).testBit w' = true := by
          rw [Nat.testBit_or] at hbit'; exact Bool.or_eq_true _ _ |>.mp hbit'
        rcases hOr with hOld | hNew
        · exact hAcc w' hw' hOld
        · have hwEq : w' = k ^^^ s := by
            rw [Nat.testBit_shiftLeft] at hNew
            have hge : k ^^^ s ≤ w' := by
              by_contra hlt
              simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true] at hNew
            have h0 : (1 : Nat).testBit (w' - (k ^^^ s)) = true := by simpa [hge] using hNew
            have hsub0 : w' - (k ^^^ s) = 0 := by
              by_contra hne
              cases hd : w' - (k ^^^ s) with
              | zero => exact hne hd
              | succ d =>
                rw [hd] at h0
                have h1 : (1 : Nat).testBit (d + 1) = false := by
                  rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
                    Nat.div_eq_of_lt (show 1 < 2 ^ (d + 1) by have := Nat.one_le_two_pow (n := d); rw [pow_succ]; omega)]
                  rfl
                simp [h1] at h0
            omega
          subst hwEq
          rcases Bool.and_eq_true _ _ |>.mp hCond with ⟨hSeenK, hMono⟩
          have hBase : reachEq k := hSeen k (by omega) ((hTestBitOfShr seen k).mp hSeenK)
          have hBdry : IsExactBoundary TCMultiPortNoGoAndTheta122.theta122Inc (maskToFinset4 s)
              (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (maskToFinset4 s)) :=
            (isExactBoundary_iff_eq_boundaryLegs _ _ _).mpr rfl
          have hMemS : ∀ e : Fin 4, e ∈ maskToFinset4 s ↔ s.testBit e.val = true := by
            intro e
            rw [mem_maskToFinset4]
            exact beq_iff_eq.symm.trans (hTestBitOfShr s e.val)
          have hOut : ∀ e ∉ maskToFinset4 s, colorOf k e = colorOf (k ^^^ s) e := by
            intro e he
            have hsf : s.testBit e.val = false := Bool.eq_false_iff.mpr (fun h => he ((hMemS e).mpr h))
            simp [colorOf, Nat.testBit_xor, hsf]
          rcases Bool.or_eq_true _ _ |>.mp hMono with hZero | hFull
          · have hZero' : k &&& s = 0 := by simpa [beq_iff_eq] using hZero
            have h1 : ∀ e ∈ maskToFinset4 s, colorOf k e = false := by
              intro e he
              have hst := (hMemS e).mp he
              have := congrArg (fun x => x.testBit e.val) hZero'
              rw [Nat.testBit_and, hst, Bool.and_true, Nat.zero_testBit] at this
              exact this
            have h2 : ∀ e ∈ maskToFinset4 s, colorOf (k ^^^ s) e = !false := by
              intro e he
              simp [colorOf, Nat.testBit_xor, h1 e he, (hMemS e).mp he]
            exact hBase.trans (genInvTNEq_switch_step hPremS hBdry h1 h2 hOut)
          · have hFull' : k &&& s = s := by simpa [beq_iff_eq] using hFull
            have h1 : ∀ e ∈ maskToFinset4 s, colorOf k e = true := by
              intro e he
              have hst := (hMemS e).mp he
              have := congrArg (fun x => x.testBit e.val) hFull'
              rw [Nat.testBit_and, hst, Bool.and_true] at this
              exact this
            have h2 : ∀ e ∈ maskToFinset4 s, colorOf (k ^^^ s) e = !true := by
              intro e he
              simp [colorOf, Nat.testBit_xor, h1 e he, (hMemS e).mp he]
            exact hBase.trans (genInvTNEq_switch_step hPremS hBdry h1 h2 hOut)
      · simp only [hCond] at hbit'; exact hAcc w' hw' hbit'
  have hStepAll : ∀ (k seen : Nat), k ≤ 13 →
      (∀ w < 16, seen.testBit w = true → reachEq w) →
      ∀ w < 16, (switchStepAllLoop inc' k seen).testBit w = true → reachEq w := by
    intro k; induction k with
    | zero => intro seen _ hSeen w hw hbit; exact hSeen w hw hbit
    | succ k ih =>
      intro seen hk hSeen w hw hbit
      unfold switchStepAllLoop at hbit
      apply ih _ (by omega) _ w hw hbit
      by_cases hJ : ((inc' >>> k) &&& 1 == 1) = true
      · simp only [hJ, ↓reduceIte]
        have hk13 : k < 13 := by omega
        have hs16 : scopeMask13 k < 16 := by interval_cases k <;> decide
        exact hSwitchLoop (scopeMask13 k) hs16 (hScopePrem k (by omega) hJ) seen hSeen 16 seen le_rfl hSeen
      · simp only [hJ]; exact hSeen
  have hReach : ∀ (fuel seen : Nat),
      (∀ w < 16, seen.testBit w = true → reachEq w) →
      switchReachLoop inc' fuel seen = true → reachEq 15 := by
    intro fuel; induction fuel with
    | zero =>
      intro seen hSeen hr
      unfold switchReachLoop at hr
      exact hSeen 15 (by omega) ((hTestBitOfShr seen 15).mp hr)
    | succ fuel ih =>
      intro seen hSeen hr
      unfold switchReachLoop at hr
      by_cases h15 : (((seen >>> 15) &&& 1 == 1) = true)
      · exact hSeen 15 (by omega) ((hTestBitOfShr seen 15).mp h15)
      · simp only [h15] at hr
        by_cases hfix : (switchStepAllLoop inc' 13 seen == seen) = true
        · simp only [hfix, ↓reduceIte] at hr; exact absurd hr Bool.false_ne_true
        · simp only [hfix] at hr; exact ih _ (hStepAll 13 seen le_rfl hSeen) hr
  have hInit : ∀ w < 16, (1 : Nat).testBit w = true → reachEq w := by
    intro w hw hbit
    have hw0 : w = 0 := by revert hbit; interval_cases w <;> decide
    subst hw0; exact .refl _
  have hFin : reachEq 15 := hReach 15 1 hInit hSw
  have hC0 : colorOf 0 = fun _ => false := funext fun e => by fin_cases e <;> decide
  have hC15 : colorOf 15 = fun _ => true := funext fun e => by fin_cases e <;> decide
  dsimp only [reachEq] at hFin
  rw [hC0, hC15] at hFin
  exact (fullExprMixed_const false).symm.trans (hFin.trans (fullExprMixed_const true))

/-- Helper: refuting `HyperTNEntails theta122Inc Prem` from any of the 47 separating certificates
in `allSepCerts` (using 1D dyadic/sign, `ZMod 3` `FinAbAffRelTwin` for cubic, and diagonal 2D for
the 6 triangle families). -/
private lemma theta122_not_entails_of_sepCert
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremProp : ∀ p ∈ Prem, p.1 ≠ Finset.univ)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn TCMultiPortNoGoAndTheta122.theta122Inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary TCMultiPortNoGoAndTheta122.theta122Inc p.1 p.2)
    {c : SepCert} (hcMem : c ∈ allSepCerts)
    (hcSub : premMask13 Prem &&& c.allowedMask = premMask13 Prem) :
    ¬ HyperTNEntails TCMultiPortNoGoAndTheta122.theta122Inc Prem := by
  have hcVal : c.FullValid = true := List.all_eq_true.mp allSepCerts_fullValid c hcMem
  have hPremBit : ∀ p ∈ Prem, ∃ j < 13, scopeMask13 j = fin4Mask p.1 ∧ c.allowedMask.testBit j = true := by
    intro p hp
    rcases theta122_properConn_mem_scopeMask13 (hPremProp p hp) (hPremConn p hp) with ⟨j, hj, hmj⟩
    have hPm : (premMask13 Prem).testBit j = true := (testBit_premMask13 Prem hj).mpr ⟨p, hp, hmj.symm⟩
    have hC := congrArg (fun n => n.testBit j) hcSub
    rw [Nat.testBit_and, hPm, Bool.true_and] at hC
    exact ⟨j, hj, hmj, hC⟩
  have hEvalDim1 : ∀ (T : ∀ e : Fin 4, HNTensor (fun _ : Fin 5 => PUnit) (TCMultiPortNoGoAndTheta122.theta122Inc e))
      (A : Finset (Fin 4)) (O : Finset (Fin 5)) (x : LegAssign (fun _ : Fin 5 => PUnit) O),
      evalSubTN TCMultiPortNoGoAndTheta122.theta122Inc T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := by
    intro T A O x; unfold evalSubTN
    rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
    · rw [← Finset.prod_coe_sort A]
    · intro w _ hne; exfalso; apply hne; funext l; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  cases c with
  | dyadic v0 v1 v2 v3 =>
    intro hEnt
    have hSumNe : v0 + v1 + v2 + v3 ≠ 0 := by simpa [SepCert.FullValid] using hcVal
    let v : Fin 4 → ℤ := ![v0, v1, v2, v3]
    let T₁ : ∀ e : Fin 4, HNTensor (fun _ : Fin 5 => PUnit) (TCMultiPortNoGoAndTheta122.theta122Inc e) :=
      fun _ _ => (1 : ℝ)
    let T₂ : ∀ e : Fin 4, HNTensor (fun _ : Fin 5 => PUnit) (TCMultiPortNoGoAndTheta122.theta122Inc e) :=
      fun e _ => (2 : ℝ) ^ (v e)
    have hSumMask : ∀ A : Finset (Fin 4), (∑ e ∈ A, v e) = maskSumInt v0 v1 v2 v3 (fin4Mask A) := by
      intro A
      have h2 : ∑ e ∈ A, v e = ∑ e : Fin 4, if e ∈ A then v e else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext e; simp
      rw [h2, Fin.sum_univ_four]
      unfold maskSumInt
      have h0 := fin4Mask_bit A 0; have h1' := fin4Mask_bit A 1
      have h2' := fin4Mask_bit A 2; have h3' := fin4Mask_bit A 3
      change ((fin4Mask A &&& 1) == 1) = decide ((0 : Fin 4) ∈ A) at h0
      change (((fin4Mask A >>> 1) &&& 1) == 1) = decide ((1 : Fin 4) ∈ A) at h1'
      change (((fin4Mask A >>> 2) &&& 1) == 1) = decide ((2 : Fin 4) ∈ A) at h2'
      change (((fin4Mask A >>> 3) &&& 1) == 1) = decide ((3 : Fin 4) ∈ A) at h3'
      rw [h0, h1', h2', h3']
      simp [v]
    have hProdZpow : ∀ A : Finset (Fin 4), (∏ e ∈ A, (2 : ℝ) ^ (v e)) = (2 : ℝ) ^ (∑ e ∈ A, v e) := by
      intro A; induction A using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ih]
    have hPremEq : ∀ p ∈ Prem,
        evalSubTN TCMultiPortNoGoAndTheta122.theta122Inc T₁ p.1 p.2 =
        evalSubTN TCMultiPortNoGoAndTheta122.theta122Inc T₂ p.1 p.2 := by
      intro p hp
      rcases hPremBit p hp with ⟨j, hj, hmj, hbit⟩
      simp only [SepCert.allowedMask, testBit_mask13Of _ hj, hmj, beq_iff_eq] at hbit
      funext x; rw [hEvalDim1, hEvalDim1]
      have h1 : (∏ e ∈ p.1, T₁ e (fun _ => PUnit.unit)) = 1 := Finset.prod_const_one
      have h2 : (∏ e ∈ p.1, T₂ e (fun _ => PUnit.unit)) = (2 : ℝ) ^ (∑ e ∈ p.1, v e) :=
        hProdZpow p.1
      rw [h1, h2, hSumMask, hbit, zpow_zero]
    have hFull := congrFun (hEnt (fun _ => PUnit) T₁ T₂ hPremEq) emptyLegAssign
    unfold evalFullTN at hFull
    rw [hEvalDim1, hEvalDim1] at hFull
    have h1 : (∏ e ∈ (Finset.univ : Finset (Fin 4)), T₁ e (fun _ => PUnit.unit)) = 1 := Finset.prod_const_one
    have h2 : (∏ e ∈ (Finset.univ : Finset (Fin 4)), T₂ e (fun _ => PUnit.unit)) = (2 : ℝ) ^ (v0 + v1 + v2 + v3) := by
      dsimp only [T₂]; rw [hProdZpow, Fin.sum_univ_four]
      congr 1
    rw [h1, h2] at hFull
    have hInj : (2 : ℝ) ^ (v0 + v1 + v2 + v3) = (2 : ℝ) ^ (0 : ℤ) := by simpa using hFull.symm
    have hExp : v0 + v1 + v2 + v3 = 0 := by
      rcases lt_trichotomy (v0 + v1 + v2 + v3) 0 with hlt | heq | hgt
      · exfalso
        have hlt1 : (2 : ℝ) ^ (v0 + v1 + v2 + v3) < (2 : ℝ) ^ (0 : ℤ) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
        linarith
      · exact heq
      · exfalso
        have hgt1 : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (v0 + v1 + v2 + v3) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt
        linarith
    exact hSumNe hExp
  | sign v0 v1 v2 v3 =>
    intro hEnt
    have hOdd : (v0 + v1 + v2 + v3) % 2 = 1 := by simpa [SepCert.FullValid] using hcVal
    let v : Fin 4 → ℕ := ![v0, v1, v2, v3]
    let T₁ : ∀ e : Fin 4, HNTensor (fun _ : Fin 5 => PUnit) (TCMultiPortNoGoAndTheta122.theta122Inc e) :=
      fun _ _ => (1 : ℝ)
    let T₂ : ∀ e : Fin 4, HNTensor (fun _ : Fin 5 => PUnit) (TCMultiPortNoGoAndTheta122.theta122Inc e) :=
      fun e _ => (-1 : ℝ) ^ (v e)
    have hSumMask : ∀ A : Finset (Fin 4), (∑ e ∈ A, v e) = maskSumNat v0 v1 v2 v3 (fin4Mask A) := by
      intro A
      have h2 : ∑ e ∈ A, v e = ∑ e : Fin 4, if e ∈ A then v e else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext e; simp
      rw [h2, Fin.sum_univ_four]
      unfold maskSumNat
      have h0 := fin4Mask_bit A 0; have h1' := fin4Mask_bit A 1
      have h2' := fin4Mask_bit A 2; have h3' := fin4Mask_bit A 3
      change ((fin4Mask A &&& 1) == 1) = decide ((0 : Fin 4) ∈ A) at h0
      change (((fin4Mask A >>> 1) &&& 1) == 1) = decide ((1 : Fin 4) ∈ A) at h1'
      change (((fin4Mask A >>> 2) &&& 1) == 1) = decide ((2 : Fin 4) ∈ A) at h2'
      change (((fin4Mask A >>> 3) &&& 1) == 1) = decide ((3 : Fin 4) ∈ A) at h3'
      rw [h0, h1', h2', h3']
      simp [v]
    have hPremEq : ∀ p ∈ Prem,
        evalSubTN TCMultiPortNoGoAndTheta122.theta122Inc T₁ p.1 p.2 =
        evalSubTN TCMultiPortNoGoAndTheta122.theta122Inc T₂ p.1 p.2 := by
      intro p hp
      rcases hPremBit p hp with ⟨j, hj, hmj, hbit⟩
      simp only [SepCert.allowedMask, testBit_mask13Of _ hj, hmj, beq_iff_eq] at hbit
      funext x; rw [hEvalDim1, hEvalDim1]
      have h1 : (∏ e ∈ p.1, T₁ e (fun _ => PUnit.unit)) = 1 := Finset.prod_const_one
      have h2 : (∏ e ∈ p.1, T₂ e (fun _ => PUnit.unit)) = (-1 : ℝ) ^ (∑ e ∈ p.1, v e) := by
        dsimp only [T₂]; rw [Finset.prod_pow_eq_pow_sum]
      rw [h1, h2, hSumMask]
      have hEven : Even (maskSumNat v0 v1 v2 v3 (fin4Mask p.1)) := Nat.even_iff.mpr hbit
      rw [hEven.neg_one_pow]
    have hFull := congrFun (hEnt (fun _ => PUnit) T₁ T₂ hPremEq) emptyLegAssign
    unfold evalFullTN at hFull
    rw [hEvalDim1, hEvalDim1] at hFull
    have h1 : (∏ e ∈ (Finset.univ : Finset (Fin 4)), T₁ e (fun _ => PUnit.unit)) = 1 := Finset.prod_const_one
    have h2 : (∏ e ∈ (Finset.univ : Finset (Fin 4)), T₂ e (fun _ => PUnit.unit)) = (-1 : ℝ) ^ (v0 + v1 + v2 + v3) := by
      dsimp only [T₂]; rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_four]
      congr 1
    rw [h1, h2, (Nat.odd_iff.mpr hOdd).neg_one_pow] at hFull
    linarith
  | cubic v0 v1 v2 v3 =>
    -- Use `FinAbAffRelTwin` over `ZMod 3` + `#134`'s `finiteAffRelTwin_not_hyperTNEntails`!
    have hMod : (v0 + v1 + v2 + v3) % 3 ≠ 0 := by simpa [SepCert.FullValid] using hcVal
    let v : Fin 4 → ZMod 3 := ![(v0 : ZMod 3), (v1 : ZMod 3), (v2 : ZMod 3), (v3 : ZMod 3)]
    have hSumNe : v 0 + v 1 + v 2 + v 3 ≠ 0 := by
      intro h0
      have hnat : ((v0 + v1 + v2 + v3 : ℕ) : ZMod 3) = 0 := by
        push_cast; simpa [v, add_assoc] using h0
      have hdvd : 3 ∣ v0 + v1 + v2 + v3 := (ZMod.natCast_eq_zero_iff _ 3).mp hnat
      exact hMod (Nat.mod_eq_zero_of_dvd hdvd)
    -- Oriented coboundary sum at each site `e : Fin 4`
    let siteSum : (e : Fin 4) → LegAssign (fun _ : Fin 5 => ZMod 3) (TCMultiPortNoGoAndTheta122.theta122Inc e) → ZMod 3
      | 0, x => x ⟨0, by decide⟩ + x ⟨1, by decide⟩ + x ⟨2, by decide⟩
      | 1, x => -x ⟨0, by decide⟩ + x ⟨3, by decide⟩ + x ⟨4, by decide⟩
      | 2, x => -x ⟨1, by decide⟩ - x ⟨3, by decide⟩
      | 3, x => -x ⟨2, by decide⟩ - x ⟨4, by decide⟩
    have hSiteAdd : ∀ e x y, siteSum e (x + y) = siteSum e x + siteSum e y := by
      intro e x y; fin_cases e <;> simp [siteSum, Pi.add_apply] <;> ring
    have hSiteSub : ∀ e x y, siteSum e (x - y) = siteSum e x - siteSum e y := by
      intro e x y; fin_cases e <;> simp [siteSum, Pi.sub_apply] <;> ring
    let Arel : ∀ e : Fin 4, AffRelTensor (fun _ : Fin 5 => ZMod 3) (TCMultiPortNoGoAndTheta122.theta122Inc e) :=
      fun e => { x | siteSum e x = 0 }
    let Brel : ∀ e : Fin 4, AffRelTensor (fun _ : Fin 5 => ZMod 3) (TCMultiPortNoGoAndTheta122.theta122Inc e) :=
      fun e => { x | siteSum e x = v e }
    have hMalcev : ∀ (rhs : Fin 4 → ZMod 3) (e : Fin 4), IsMalcev { x | siteSum e x = rhs e } := by
      intro rhs e x hx y hy z hz
      change siteSum e (x - y + z) = rhs e
      rw [hSiteAdd, hSiteSub, hx, hy, hz]; ring
    have hSumMask : ∀ A : Finset (Fin 4), (∑ e ∈ A, v e) = (maskSumNat v0 v1 v2 v3 (fin4Mask A) : ZMod 3) := by
      intro A
      have h2 : ∑ e ∈ A, v e = ∑ e : Fin 4, if e ∈ A then v e else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext e; simp
      rw [h2, Fin.sum_univ_four]
      unfold maskSumNat
      have h0 := fin4Mask_bit A 0; have h1' := fin4Mask_bit A 1
      have h2' := fin4Mask_bit A 2; have h3' := fin4Mask_bit A 3
      change ((fin4Mask A &&& 1) == 1) = decide ((0 : Fin 4) ∈ A) at h0
      change (((fin4Mask A >>> 1) &&& 1) == 1) = decide ((1 : Fin 4) ∈ A) at h1'
      change (((fin4Mask A >>> 2) &&& 1) == 1) = decide ((2 : Fin 4) ∈ A) at h2'
      change (((fin4Mask A >>> 3) &&& 1) == 1) = decide ((3 : Fin 4) ∈ A) at h3'
      rw [h0, h1', h2', h3']
      simp [v, apply_ite Nat.cast]
    -- Any internal shift `w₀` solving `Brel` on `(S, O)` with `x = 0` proves `evalSubAffRel Arel = evalSubAffRel Brel`!
    have hEqOfShift : ∀ (S : Finset (Fin 4)) (O : Finset (Fin 5)),
        (∃ w₀ : LegAssign (fun _ : Fin 5 => ZMod 3) ((S.biUnion TCMultiPortNoGoAndTheta122.theta122Inc) \ O),
          ∀ e : S, siteSum e.val (patchAff TCMultiPortNoGoAndTheta122.theta122Inc 0 w₀ e) = v e.val) →
        evalSubAffRel TCMultiPortNoGoAndTheta122.theta122Inc Arel S O =
        evalSubAffRel TCMultiPortNoGoAndTheta122.theta122Inc Brel S O := by
      rintro S O ⟨w₀, hw₀⟩
      ext x; constructor
      · rintro ⟨w, hw⟩
        refine ⟨w + w₀, fun e => ?_⟩
        change siteSum e.val (patchAff TCMultiPortNoGoAndTheta122.theta122Inc x (w + w₀) e) = v e.val
        have hwe : siteSum e.val (patchAff TCMultiPortNoGoAndTheta122.theta122Inc x w e) = 0 := hw e
        have hPA : patchAff TCMultiPortNoGoAndTheta122.theta122Inc x (w + w₀) e =
            patchAff TCMultiPortNoGoAndTheta122.theta122Inc x w e +
            patchAff TCMultiPortNoGoAndTheta122.theta122Inc 0 w₀ e := by
          funext l; simp only [patchAff, Pi.add_apply, Pi.zero_apply]; split_ifs <;> simp
        rw [hPA, hSiteAdd, hwe, hw₀ e, zero_add]
      · rintro ⟨w, hw⟩
        refine ⟨w - w₀, fun e => ?_⟩
        change siteSum e.val (patchAff TCMultiPortNoGoAndTheta122.theta122Inc x (w - w₀) e) = 0
        have hwe : siteSum e.val (patchAff TCMultiPortNoGoAndTheta122.theta122Inc x w e) = v e.val := hw e
        have hPS : patchAff TCMultiPortNoGoAndTheta122.theta122Inc x (w - w₀) e =
            patchAff TCMultiPortNoGoAndTheta122.theta122Inc x w e -
            patchAff TCMultiPortNoGoAndTheta122.theta122Inc 0 w₀ e := by
          funext l; simp only [patchAff, Pi.sub_apply, Pi.zero_apply]; split_ifs <;> simp
        rw [hPS, hSiteSub, hwe, hw₀ e, sub_self]
    refine finiteAffRelTwin_not_hyperTNEntails
      { G := fun _ => ZMod 3
        grp := fun _ => inferInstance
        fin := fun _ => inferInstance
        dec := fun _ => inferInstance
        A := Arel
        B := Brel
        malcevA := hMalcev (fun _ => 0)
        malcevB := hMalcev v
        premEq := fun p hp => ?_
        fullNeq := ?_ }
    · rcases hPremBit p hp with ⟨j, hj, hmj, hbit⟩
      simp only [SepCert.allowedMask, testBit_mask13Of _ hj, hmj, beq_iff_eq] at hbit
      have hZeroSum : (∑ e ∈ p.1, v e) = 0 := by
        rw [hSumMask]
        exact (ZMod.natCast_eq_zero_iff _ 3).mpr (Nat.dvd_of_mod_eq_zero hbit)
      have hO : p.2 = boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc p.1 :=
        (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry p hp)
      have hA : p.1 = maskToFinset4 (scopeMask13 j) := by rw [hmj, maskToFinset4_fin4Mask]
      rcases p with ⟨S, O⟩; dsimp only at hO hA hZeroSum ⊢
      subst hO; rw [hA] at hZeroSum ⊢
      apply hEqOfShift
      -- Provide explicit internal shift `w₀` for each of the 13 connected proper scopes!
      interval_cases j
      · -- `{0}`: `v 0 = 0`, `w₀ = 0`
        have hM : maskToFinset4 (scopeMask13 0) = ({0} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_singleton] at hZeroSum
        exact ⟨0, fun ⟨e, he⟩ => by
          have : e = 0 := Finset.mem_singleton.mp he
          subst this; simpa [siteSum, patchAff] using hZeroSum.symm⟩
      · -- `{1}`: `v 1 = 0`, `w₀ = 0`
        have hM : maskToFinset4 (scopeMask13 1) = ({1} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_singleton] at hZeroSum
        exact ⟨0, fun ⟨e, he⟩ => by
          have : e = 1 := Finset.mem_singleton.mp he
          subst this; simpa [siteSum, patchAff] using hZeroSum.symm⟩
      · -- `{2}`: `v 2 = 0`, `w₀ = 0`
        have hM : maskToFinset4 (scopeMask13 2) = ({2} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_singleton] at hZeroSum
        exact ⟨0, fun ⟨e, he⟩ => by
          have : e = 2 := Finset.mem_singleton.mp he
          subst this; simpa [siteSum, patchAff] using hZeroSum.symm⟩
      · -- `{3}`: `v 3 = 0`, `w₀ = 0`
        have hM : maskToFinset4 (scopeMask13 3) = ({3} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_singleton] at hZeroSum
        exact ⟨0, fun ⟨e, he⟩ => by
          have : e = 3 := Finset.mem_singleton.mp he
          subst this; simpa [siteSum, patchAff] using hZeroSum.symm⟩
      · -- `{0, 1}`: internal leg `0` gets `v 0`!
        have hM : maskToFinset4 (scopeMask13 4) = ({0, 1} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 0 then v 0 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
        · exact absurd he (by decide)
        · exact absurd he (by decide)
      · -- `{0, 2}`: internal leg `1` gets `v 0`!
        have hM : maskToFinset4 (scopeMask13 5) = ({0, 2} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 1 then v 0 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · exact absurd he (by decide)
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
        · exact absurd he (by decide)
      · -- `{0, 3}`: internal leg `2` gets `v 0`!
        have hM : maskToFinset4 (scopeMask13 6) = ({0, 3} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 2 then v 0 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · exact absurd he (by decide)
        · exact absurd he (by decide)
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
      · -- `{1, 2}`: internal leg `3` gets `v 1`!
        have hM : maskToFinset4 (scopeMask13 7) = ({1, 2} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 3 then v 1 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · exact absurd he (by decide)
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
        · exact absurd he (by decide)
      · -- `{1, 3}`: internal leg `4` gets `v 1`!
        have hM : maskToFinset4 (scopeMask13 8) = ({1, 3} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢; rw [Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 4 then v 1 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · exact absurd he (by decide)
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · exact absurd he (by decide)
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
      · -- `{0, 1, 2}`: internal legs `{0, 1, 3}` — put `v 0` on `0`, `-v 2` on `3`, `0` on `1`!
        have hM : maskToFinset4 (scopeMask13 9) = ({0, 1, 2} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 0 then v 0 else if l.val = 3 then -v 2 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · exact absurd he (by decide)
      · -- `{0, 1, 3}`: internal legs `{0, 2, 4}` — put `v 0` on `0`, `-v 3` on `4`, `0` on `2`!
        have hM : maskToFinset4 (scopeMask13 10) = ({0, 1, 3} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 0 then v 0 else if l.val = 4 then -v 3 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
        · exact absurd he (by decide)
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
      · -- `{0, 2, 3}`: internal legs `{1, 2}` — put `-v 2` on `1`, `-v 3` on `2`!
        have hM : maskToFinset4 (scopeMask13 11) = ({0, 2, 3} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 1 then -v 2 else if l.val = 2 then -v 3 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
        · exact absurd he (by decide)
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
      · -- `{1, 2, 3}`: internal legs `{3, 4}` — put `-v 2` on `3`, `-v 3` on `4`!
        have hM : maskToFinset4 (scopeMask13 12) = ({1, 2, 3} : Finset (Fin 4)) := by decide
        rw [hM] at hZeroSum ⊢
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hZeroSum
        refine ⟨fun l => if l.val = 3 then -v 2 else if l.val = 4 then -v 3 else 0, fun ⟨e, he⟩ => ?_⟩
        fin_cases e
        · exact absurd he (by decide)
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
          linear_combination -hZeroSum
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
        · simp [siteSum, patchAff, theta122_mem_boundaryLegs_iff, theta122Ep1, theta122Ep2]
    · -- Full target: `emptyLegAssign ∈ evalSubAffRel Arel univ ∅`, while `evalSubAffRel Brel univ ∅ = ∅`!
      intro hEq
      have hMemA : emptyLegAssign ∈ evalSubAffRel TCMultiPortNoGoAndTheta122.theta122Inc Arel Finset.univ ∅ := by
        refine ⟨0, fun ⟨e, _⟩ => ?_⟩
        fin_cases e <;> simp [Arel, siteSum]
      rw [hEq] at hMemA
      rcases hMemA with ⟨w, hw⟩
      have h0 := hw ⟨0, Finset.mem_univ 0⟩
      have h1 := hw ⟨1, Finset.mem_univ 1⟩
      have h2 := hw ⟨2, Finset.mem_univ 2⟩
      have h3 := hw ⟨3, Finset.mem_univ 3⟩
      simp only [Brel, Set.mem_ofPred_eq, siteSum, Finset.notMem_empty, ↓reduceDIte] at h0 h1 h2 h3
      exact hSumNe (by linear_combination -(h0 + h1 + h2 + h3))
  | triangle a b c d =>
    -- Diagonal 2D real witness (`a₀=(3,-1), b₀=c₀=(1,1), wd₀=1` vs `a₁=(6,2), b₁=c₁=(1/2,-1/2), wd₁=4`)!
    simp only [SepCert.FullValid, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.or_eq_true,
      beq_iff_eq] at hcVal
    rcases hcVal with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha4, hb4⟩, hc4⟩, hd4⟩, hab⟩, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, hd23⟩
    let aF : Fin 4 := ⟨a, ha4⟩; let bF : Fin 4 := ⟨b, hb4⟩; let cF : Fin 4 := ⟨c, hc4⟩; let dF : Fin 4 := ⟨d, hd4⟩
    have hMask2 : ∀ x y : Fin 4, x ≠ y → fin4Mask ({x, y} : Finset (Fin 4)) = (1 <<< x.val) ||| (1 <<< y.val) := by
      decide
    have hMask3 : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
        fin4Mask ({x, y, z} : Finset (Fin 4)) = (1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val) := by
      decide
    have hPremSub : ∀ p ∈ Prem,
        p.1 = ({aF, bF} : Finset (Fin 4)) ∨ p.1 = ({aF, cF} : Finset (Fin 4)) ∨
        p.1 = ({aF, bF, cF} : Finset (Fin 4)) ∨ p.1 = ({bF, cF, dF} : Finset (Fin 4)) := by
      intro p hp
      rcases hPremBit p hp with ⟨j, hj, hmj, hbit⟩
      simp only [SepCert.allowedMask, testBit_mask13Of _ hj, hmj, Bool.or_eq_true, beq_iff_eq] at hbit
      rcases hbit with ((h1 | h2) | h3) | h4
      · left; exact fin4Mask_injective (h1.trans (hMask2 aF bF (fun h => hab (congrArg Fin.val h))).symm)
      · right; left; exact fin4Mask_injective (h2.trans (hMask2 aF cF (fun h => hac (congrArg Fin.val h))).symm)
      · right; right; left
        exact fin4Mask_injective (h3.trans (hMask3 aF bF cF
          (fun h => hab (congrArg Fin.val h)) (fun h => hac (congrArg Fin.val h))
          (fun h => hbc (congrArg Fin.val h))).symm)
      · right; right; right
        exact fin4Mask_injective (h4.trans (hMask3 bF cF dF
          (fun h => hbc (congrArg Fin.val h)) (fun h => hbd (congrArg Fin.val h))
          (fun h => hcd (congrArg Fin.val h))).symm)
    -- Uniform diagonal 2D real witness on `Dom := fun _ => Fin 2`:
    -- legs in `triL` carry the diagonal index `i : Fin 2`; legs outside `triL` are pinned to `0`!
    let triL : Finset (Fin 5) := if dF = 3 then {0, 1, 3} else {0, 2, 4}
    have hd23F : dF = 2 ∨ dF = 3 := hd23.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    have habF : aF ≠ bF := fun h => hab (congrArg Fin.val h)
    have hacF : aF ≠ cF := fun h => hac (congrArg Fin.val h)
    have hadF : aF ≠ dF := fun h => had (congrArg Fin.val h)
    have hbcF : bF ≠ cF := fun h => hbc (congrArg Fin.val h)
    have hbdF : bF ≠ dF := fun h => hbd (congrArg Fin.val h)
    have hcdF : cF ≠ dF := fun h => hcd (congrArg Fin.val h)
    let T' (w : Fin 4 → Fin 2 → ℝ) (wd : ℝ) :
        ∀ e : Fin 4, HNTensor (fun _ : Fin 5 => Fin 2) (TCMultiPortNoGoAndTheta122.theta122Inc e) :=
      fun e x =>
        if e = dF then
          if ∀ l : TCMultiPortNoGoAndTheta122.theta122Inc e, x l = 0 then wd else 0
        else
          if h : (∀ l : TCMultiPortNoGoAndTheta122.theta122Inc e, l.val ∉ triL → x l = 0) ∧
              (∃ i : Fin 2, ∀ l : TCMultiPortNoGoAndTheta122.theta122Inc e, l.val ∈ triL → x l = i)
          then w e h.2.choose else 0
    -- Key connectivity property: for any `e ≠ dF`, `inc e ∩ triL` has size 2, and any two distinct
    -- sites in `{e | e ≠ dF}` share a leg in `triL`!
    have hTriEdge : ∀ e₁ e₂ : Fin 4, e₁ ≠ dF → e₂ ≠ dF → e₁ ≠ e₂ →
        ∃ l ∈ triL, l ∈ TCMultiPortNoGoAndTheta122.theta122Inc e₁ ∧
          l ∈ TCMultiPortNoGoAndTheta122.theta122Inc e₂ := by
      intro e₁ e₂ h1 h2 hne
      rcases hd23F with hd | hd
      · dsimp only [triL]; rw [hd] at h1 h2 ⊢
        revert h1 h2 hne; fin_cases e₁ <;> fin_cases e₂ <;> decide
      · dsimp only [triL]; rw [hd] at h1 h2 ⊢
        revert h1 h2 hne; fin_cases e₁ <;> fin_cases e₂ <;> decide
    have hTriHas : ∀ e : Fin 4, e ≠ dF → ∃ l ∈ triL, l ∈ TCMultiPortNoGoAndTheta122.theta122Inc e := by
      intro e he
      rcases hd23F with hd | hd
      · dsimp only [triL]; rw [hd] at he ⊢
        revert he; fin_cases e <;> decide
      · dsimp only [triL]; rw [hd] at he ⊢
        revert he; fin_cases e <;> decide
    have hD_notTri : ∀ l ∈ TCMultiPortNoGoAndTheta122.theta122Inc dF, l ∉ triL := by
      intro l hl
      rcases hd23F with hd | hd
      · dsimp only [triL]; rw [hd] at hl ⊢
        revert hl; fin_cases l <;> decide
      · dsimp only [triL]; rw [hd] at hl ⊢
        revert hl; fin_cases l <;> decide
    -- General evaluation formula for `T' w wd` on any `A` with `(A.erase dF).Nonempty`!
    have hEvalDiag : ∀ (w : Fin 4 → Fin 2 → ℝ) (wd : ℝ) (A : Finset (Fin 4)) (O : Finset (Fin 5)),
        (A.erase dF).Nonempty →
        ∀ x : LegAssign (fun _ : Fin 5 => Fin 2) O,
          evalSubTN TCMultiPortNoGoAndTheta122.theta122Inc (T' w wd) A O x =
          ∑ i : Fin 2,
            if (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc →
                  l.val ∉ triL → x l = 0) ∧
               (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc →
                  l.val ∈ triL → x l = i)
            then ∏ e ∈ A, (if e = dF then wd else w e i) else 0 := by
      intro w wd A O hANE x
      let W := (A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc) \ O
      let wConst (i : Fin 2) : LegAssign (fun _ : Fin 5 => Fin 2) W :=
        fun l => if l.val ∈ triL then i else 0
      -- Helper: any `f` giving nonzero product must equal `wConst i` for some `i`!
      have hTermEq : ∀ (u : LegAssign (fun _ : Fin 5 => Fin 2) W) (i : Fin 2),
          (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∉ triL → x l = 0) →
          (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∈ triL → x l = i) →
          u = wConst i →
          (∏ e : A, T' w wd e.val (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else u ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
          ∏ e ∈ A, (if e = dF then wd else w e i) := by
        intro u i hx0 hxi hu
        subst hu
        rw [← Finset.prod_coe_sort A]
        apply Finset.prod_congr rfl; intro ⟨e, heA⟩ _
        dsimp only [T']
        by_cases hed : e = dF
        · subst hed
          simp only [↓reduceIte]
          have hall0 : ∀ l : TCMultiPortNoGoAndTheta122.theta122Inc dF,
              (if h : l.val ∈ O then x ⟨l.val, h⟩
               else wConst i ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨dF, heA, l.2⟩, h⟩⟩) = 0 := by
            intro l
            have hnt : l.val ∉ triL := hD_notTri l.val l.2
            by_cases hlO : l.val ∈ O
            · simp only [hlO, ↓reduceDIte]
              exact hx0 ⟨l.val, hlO⟩ (Finset.mem_biUnion.mpr ⟨dF, heA, l.2⟩) hnt
            · simp only [hlO, ↓reduceDIte, wConst, hnt, ↓reduceIte]
          rw [ite_eq_left hall0]
        · simp only [hed, ↓reduceIte]
          have hCond : (∀ l : TCMultiPortNoGoAndTheta122.theta122Inc e, l.val ∉ triL →
              (if h : l.val ∈ O then x ⟨l.val, h⟩
               else wConst i ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heA, l.2⟩, h⟩⟩) = 0) ∧
              (∃ j : Fin 2, ∀ l : TCMultiPortNoGoAndTheta122.theta122Inc e, l.val ∈ triL →
                (if h : l.val ∈ O then x ⟨l.val, h⟩
                 else wConst i ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heA, l.2⟩, h⟩⟩) = j) := by
            refine ⟨fun l hnt => ?_, ⟨i, fun l ht => ?_⟩⟩
            · by_cases hlO : l.val ∈ O
              · simp only [hlO, ↓reduceDIte]; exact hx0 ⟨l.val, hlO⟩ (Finset.mem_biUnion.mpr ⟨e, heA, l.2⟩) hnt
              · simp only [hlO, ↓reduceDIte, wConst, hnt, ↓reduceIte]
            · by_cases hlO : l.val ∈ O
              · simp only [hlO, ↓reduceDIte]; exact hxi ⟨l.val, hlO⟩ (Finset.mem_biUnion.mpr ⟨e, heA, l.2⟩) ht
              · simp only [hlO, ↓reduceDIte, wConst, ht, ↓reduceIte]
          rw [dite_eq_left hCond]
          rcases hTriHas e hed with ⟨l₀, hl₀T, hl₀Inc⟩
          have hCh := hCond.2.choose_spec ⟨l₀, hl₀Inc⟩ hl₀T
          have hVal : (if h : l₀ ∈ O then x ⟨l₀, h⟩
              else wConst i ⟨l₀, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heA, hl₀Inc⟩, h⟩⟩) = i := by
            by_cases hlO : l₀ ∈ O
            · simp only [hlO, ↓reduceDIte]; exact hxi ⟨l₀, hlO⟩ (Finset.mem_biUnion.mpr ⟨e, heA, hl₀Inc⟩) hl₀T
            · simp only [hlO, ↓reduceDIte, wConst, hl₀T, ↓reduceIte]
          rw [hCh.symm.trans hVal]
      -- Extract the unique `i : Fin 2` whenever a summand `u` has nonzero product!
      have hSupp : ∀ u : LegAssign (fun _ : Fin 5 => Fin 2) W,
          (∏ e : A, T' w wd e.val (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else u ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ≠ 0 →
          ∃ i : Fin 2,
            (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∉ triL → x l = 0) ∧
            (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∈ triL → x l = i) ∧
            u = wConst i := by
        intro u hnz
        have hEach : ∀ e : A, T' w wd e.val (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else u ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ≠ 0 :=
          fun e he => hnz (Finset.prod_eq_zero (Finset.mem_univ e) he)
        rcases hANE with ⟨e₀, he₀⟩
        have he₀A : e₀ ∈ A := (Finset.mem_erase.mp he₀).2
        have he₀Ne : e₀ ≠ dF := (Finset.mem_erase.mp he₀).1
        have h0 := hEach ⟨e₀, he₀A⟩
        simp only [T', he₀Ne, ↓reduceIte] at h0
        have h0C : (∀ l : TCMultiPortNoGoAndTheta122.theta122Inc e₀, l.val ∉ triL →
            (if h : l.val ∈ O then x ⟨l.val, h⟩
             else u ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, he₀A, l.2⟩, h⟩⟩) = 0) ∧
            (∃ i : Fin 2, ∀ l : TCMultiPortNoGoAndTheta122.theta122Inc e₀, l.val ∈ triL →
              (if h : l.val ∈ O then x ⟨l.val, h⟩
               else u ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, he₀A, l.2⟩, h⟩⟩) = i) := by
          by_contra hno; exact h0 (dite_eq_right hno)
        rcases h0C.2 with ⟨i, hi0⟩
        -- Every site `e ∈ A \ {dF}` has the SAME `i` because it shares a `triL` leg with `e₀`!
        have hAllI : ∀ (e : Fin 4) (heA : e ∈ A) (hne : e ≠ dF) (l : TCMultiPortNoGoAndTheta122.theta122Inc e),
            (l.val ∉ triL → (if h : l.val ∈ O then x ⟨l.val, h⟩
              else u ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heA, l.2⟩, h⟩⟩) = 0) ∧
            (l.val ∈ triL → (if h : l.val ∈ O then x ⟨l.val, h⟩
              else u ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heA, l.2⟩, h⟩⟩) = i) := by
          intro e heA hne l
          have hE := hEach ⟨e, heA⟩
          simp only [T', hne, ↓reduceIte] at hE
          have hEC : (∀ l' : TCMultiPortNoGoAndTheta122.theta122Inc e, l'.val ∉ triL →
              (if h : l'.val ∈ O then x ⟨l'.val, h⟩
               else u ⟨l'.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heA, l'.2⟩, h⟩⟩) = 0) ∧
              (∃ j : Fin 2, ∀ l' : TCMultiPortNoGoAndTheta122.theta122Inc e, l'.val ∈ triL →
                (if h : l'.val ∈ O then x ⟨l'.val, h⟩
                 else u ⟨l'.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heA, l'.2⟩, h⟩⟩) = j) := by
            by_contra hno; exact hE (dite_eq_right hno)
          refine ⟨hEC.1 l, fun hlT => ?_⟩
          rcases hEC.2 with ⟨j, hj⟩
          have hji : j = i := by
            by_cases hee₀ : e = e₀
            · subst hee₀
              rcases hTriHas e hne with ⟨ls, hlsT, hlsI⟩
              exact (hj ⟨ls, hlsI⟩ hlsT).symm.trans (hi0 ⟨ls, hlsI⟩ hlsT)
            · rcases hTriEdge e e₀ hne he₀Ne hee₀ with ⟨ls, hlsT, hls1, hls2⟩
              exact (hj ⟨ls, hls1⟩ hlsT).symm.trans (hi0 ⟨ls, hls2⟩ hlsT)
          exact (hj l hlT).trans hji
        have hAll0D : ∀ (hdA : dF ∈ A) (l : TCMultiPortNoGoAndTheta122.theta122Inc dF),
            (if h : l.val ∈ O then x ⟨l.val, h⟩
             else u ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨dF, hdA, l.2⟩, h⟩⟩) = 0 := by
          intro hdA l
          have hD := hEach ⟨dF, hdA⟩
          simp only [T', ↓reduceIte] at hD
          by_contra hne0
          have hno : ¬ ∀ l' : TCMultiPortNoGoAndTheta122.theta122Inc dF,
              (if h : l'.val ∈ O then x ⟨l'.val, h⟩
               else u ⟨l'.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨dF, hdA, l'.2⟩, h⟩⟩) = 0 :=
            fun hall => hne0 (hall l)
          exact hD (ite_eq_right hno)
        refine ⟨i, ?_, ?_, ?_⟩
        · intro ⟨lv, hlO⟩ hlBi hlnt
          rcases Finset.mem_biUnion.mp hlBi with ⟨e, heA, hle⟩
          by_cases hed : e = dF
          · subst hed; simpa [hlO] using hAll0D heA ⟨lv, hle⟩
          · simpa [hlO] using (hAllI e heA hed ⟨lv, hle⟩).1 hlnt
        · intro ⟨lv, hlO⟩ hlBi hlt
          rcases Finset.mem_biUnion.mp hlBi with ⟨e, heA, hle⟩
          by_cases hed : e = dF
          · subst hed; exact absurd hlt (hD_notTri lv hle)
          · simpa [hlO] using (hAllI e heA hed ⟨lv, hle⟩).2 hlt
        · funext ⟨lv, hlW⟩
          obtain ⟨hlBi, hlNotO⟩ := Finset.mem_sdiff.mp hlW
          rcases Finset.mem_biUnion.mp hlBi with ⟨e, heA, hle⟩
          dsimp only [wConst]
          by_cases hlt : lv ∈ triL
          · simp only [hlt, ↓reduceIte]
            by_cases hed : e = dF
            · subst hed; exact absurd hlt (hD_notTri lv hle)
            · simpa [hlNotO] using (hAllI e heA hed ⟨lv, hle⟩).2 hlt
          · simp only [hlt, ↓reduceIte]
            by_cases hed : e = dF
            · subst hed; simpa [hlNotO] using hAll0D heA ⟨lv, hle⟩
            · simpa [hlNotO] using (hAllI e heA hed ⟨lv, hle⟩).1 hlt
      -- Split depending on whether `W` contains a `triL` leg (so `wConst 0 ≠ wConst 1`) or not!
      unfold evalSubTN
      by_cases hWTri : ∃ l : W, l.val ∈ triL
      · have hwNe : wConst 0 ≠ wConst 1 := by
          rcases hWTri with ⟨l, hlT⟩
          intro hEq; have := congrFun hEq l; simp [wConst, hlT] at this
        have hSub : ({wConst 0, wConst 1} : Finset (LegAssign (fun _ : Fin 5 => Fin 2) W)) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hSub (fun u _ hu => by
          by_contra hnz
          rcases hSupp u hnz with ⟨i, _, _, rfl⟩
          fin_cases i <;> simp at hu)]
        rw [Finset.sum_pair hwNe, Fin.sum_univ_two]
        congr 1
        · by_cases hC : (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∉ triL → x l = 0) ∧
              (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∈ triL → x l = 0)
          · rw [ite_eq_left hC]; exact hTermEq (wConst 0) 0 hC.1 hC.2 rfl
          · rw [ite_eq_right hC]
            by_contra hnz
            rcases hSupp (wConst 0) hnz with ⟨i, h0, hi, hEq⟩
            have hi0 : i = 0 := by
              rcases hWTri with ⟨l, hlT⟩
              have := congrFun hEq l; simp [wConst, hlT] at this; exact this.symm
            subst hi0; exact hC ⟨h0, hi⟩
        · by_cases hC : (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∉ triL → x l = 0) ∧
              (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∈ triL → x l = 1)
          · rw [ite_eq_left hC]; exact hTermEq (wConst 1) 1 hC.1 hC.2 rfl
          · rw [ite_eq_right hC]
            by_contra hnz
            rcases hSupp (wConst 1) hnz with ⟨i, h0, hi, hEq⟩
            have hi1 : i = 1 := by
              rcases hWTri with ⟨l, hlT⟩
              have := congrFun hEq l; simp [wConst, hlT] at this; exact this.symm
            subst hi1; exact hC ⟨h0, hi⟩
      · -- No `triL` leg in `W`: so `wConst 0 = wConst 1 = 0`, and some `triL` leg lies in `O`!
        push Not at hWTri
        have hwEq : wConst 0 = wConst 1 := by
          funext l; simp [wConst, hWTri l]
        have hOTri : ∃ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc ∧ l.val ∈ triL := by
          rcases hANE with ⟨e₀, he₀⟩
          rcases hTriHas e₀ (Finset.mem_erase.mp he₀).1 with ⟨l₀, hl₀T, hl₀I⟩
          have hlBi : l₀ ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc :=
            Finset.mem_biUnion.mpr ⟨e₀, (Finset.mem_erase.mp he₀).2, hl₀I⟩
          by_cases hlO : l₀ ∈ O
          · exact ⟨⟨l₀, hlO⟩, hlBi, hl₀T⟩
          · exact absurd hl₀T (hWTri ⟨l₀, Finset.mem_sdiff.mpr ⟨hlBi, hlO⟩⟩)
        rw [Finset.sum_eq_single (wConst 0)]
        · rcases hOTri with ⟨l₀, hl₀Bi, hl₀T⟩
          rw [Fin.sum_univ_two]
          by_cases hC0 : (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∉ triL → x l = 0) ∧
              (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∈ triL → x l = 0)
          · have hNot1 : ¬ ((∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∉ triL → x l = 0) ∧
                (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∈ triL → x l = 1)) := by
              rintro ⟨_, h1⟩
              have := (hC0.2 l₀ hl₀Bi hl₀T).symm.trans (h1 l₀ hl₀Bi hl₀T)
              exact absurd this (by decide : (0 : Fin 2) ≠ 1)
            rw [ite_eq_left hC0, ite_eq_right hNot1, add_zero]
            exact hTermEq (wConst 0) 0 hC0.1 hC0.2 rfl
          · by_cases hC1 : (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∉ triL → x l = 0) ∧
                (∀ l : O, l.val ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc → l.val ∈ triL → x l = 1)
            · rw [ite_eq_right hC0, ite_eq_left hC1, zero_add]
              exact hTermEq (wConst 0) 1 hC1.1 hC1.2 hwEq
            · rw [ite_eq_right hC0, ite_eq_right hC1, add_zero]
              by_contra hnz
              rcases hSupp (wConst 0) hnz with ⟨i, h0, hi, _⟩
              fin_cases i
              · exact hC0 ⟨h0, hi⟩
              · exact hC1 ⟨h0, hi⟩
        · intro u _ hne
          by_contra hnz
          rcases hSupp u hnz with ⟨i, _, _, rfl⟩
          fin_cases i
          · exact hne rfl
          · exact hne hwEq.symm
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Now instantiate `w0', 1` vs `w1', 4`!
    let w0 : Fin 4 → Fin 2 → ℝ := fun e i => if e = aF then (if i = 0 then 3 else -1) else 1
    let w1 : Fin 4 → Fin 2 → ℝ := fun e i =>
      if e = aF then (if i = 0 then 6 else 2) else (if i = 0 then (1 : ℝ) / 2 else -(1 : ℝ) / 2)
    intro hEnt
    have hPremEq : ∀ p ∈ Prem,
        evalSubTN TCMultiPortNoGoAndTheta122.theta122Inc (T' w0 1) p.1 p.2 =
        evalSubTN TCMultiPortNoGoAndTheta122.theta122Inc (T' w1 4) p.1 p.2 := by
      intro p hp
      funext x
      rcases hPremSub p hp with hEq | hEq | hEq | hEq
      · rw [hEq]
        rw [hEvalDiag w0 1 {aF, bF} p.2 ⟨aF, Finset.mem_erase.mpr ⟨hadF, by simp⟩⟩ x,
            hEvalDiag w1 4 {aF, bF} p.2 ⟨aF, Finset.mem_erase.mpr ⟨hadF, by simp⟩⟩ x]
        apply Finset.sum_congr rfl; intro i _
        split_ifs
        · rw [Finset.prod_pair habF, Finset.prod_pair habF]
          fin_cases i <;> simp [w0, w1, hadF, hbdF, habF.symm] <;> norm_num
        · rfl
      · rw [hEq]
        rw [hEvalDiag w0 1 {aF, cF} p.2 ⟨aF, Finset.mem_erase.mpr ⟨hadF, by simp⟩⟩ x,
            hEvalDiag w1 4 {aF, cF} p.2 ⟨aF, Finset.mem_erase.mpr ⟨hadF, by simp⟩⟩ x]
        apply Finset.sum_congr rfl; intro i _
        split_ifs
        · rw [Finset.prod_pair hacF, Finset.prod_pair hacF]
          fin_cases i <;> simp [w0, w1, hadF, hcdF, hacF.symm] <;> norm_num
        · rfl
      · rw [hEq]
        have hO_notTri : ∀ l ∈ p.2, l ∉ triL := by
          have hO : p.2 = boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc {aF, bF, cF} := by
            rw [← hEq]; exact (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry p hp)
          intro l hl; rw [hO] at hl
          have hTriEq : ({aF, bF, cF} : Finset (Fin 4)) = Finset.univ.erase dF := by
            apply Finset.eq_of_subset_of_card_le
            · intro e he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              rcases he with rfl | rfl | rfl <;> assumption
            · have hna : aF ∉ ({bF, cF} : Finset (Fin 4)) := by simp [habF, hacF]
              rw [Finset.card_erase_of_mem (Finset.mem_univ dF), Finset.card_univ, Fintype.card_fin,
                Finset.card_insert_of_notMem hna, Finset.card_pair hbcF]
          rw [hTriEq, theta122_mem_boundaryLegs_iff] at hl
          have hDeg := theta122_isDegTwo l
          rcases hl with ⟨_, h2⟩ | ⟨_, h2⟩
          · have he₂d : theta122Ep2 l = dF := by
              by_contra hne; exact h2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            exact hD_notTri l (he₂d ▸ (hDeg.2 _).mpr (Or.inr rfl))
          · have he₁d : theta122Ep1 l = dF := by
              by_contra hne; exact h2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            exact hD_notTri l (he₁d ▸ (hDeg.2 _).mpr (Or.inl rfl))
        rw [hEvalDiag w0 1 {aF, bF, cF} p.2 ⟨aF, Finset.mem_erase.mpr ⟨hadF, by simp⟩⟩ x,
            hEvalDiag w1 4 {aF, bF, cF} p.2 ⟨aF, Finset.mem_erase.mpr ⟨hadF, by simp⟩⟩ x]
        have hVac : ∀ i : Fin 2, ∀ l : p.2,
            l.val ∈ ({aF, bF, cF} : Finset (Fin 4)).biUnion TCMultiPortNoGoAndTheta122.theta122Inc →
            l.val ∈ triL → x l = i := fun _ l _ ht => absurd ht (hO_notTri l.val l.2)
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        by_cases hx0 : ∀ l : p.2,
            l.val ∈ ({aF, bF, cF} : Finset (Fin 4)).biUnion TCMultiPortNoGoAndTheta122.theta122Inc →
            l.val ∉ triL → x l = 0
        · rw [ite_eq_left ⟨hx0, hVac 0⟩, ite_eq_left ⟨hx0, hVac 1⟩,
              ite_eq_left ⟨hx0, hVac 0⟩, ite_eq_left ⟨hx0, hVac 1⟩]
          have hnotA : aF ∉ ({bF, cF} : Finset (Fin 4)) := by simp [habF, hacF]
          rw [Finset.prod_insert hnotA, Finset.prod_pair hbcF,
              Finset.prod_insert hnotA, Finset.prod_pair hbcF,
              Finset.prod_insert hnotA, Finset.prod_pair hbcF,
              Finset.prod_insert hnotA, Finset.prod_pair hbcF]
          simp [w0, w1, hadF, hbdF, hcdF, habF.symm, hacF.symm]; norm_num
        · rw [ite_eq_right (fun h => hx0 h.1), ite_eq_right (fun h => hx0 h.1),
              ite_eq_right (fun h => hx0 h.1), ite_eq_right (fun h => hx0 h.1)]
      · rw [hEq]
        rw [hEvalDiag w0 1 {bF, cF, dF} p.2 ⟨bF, Finset.mem_erase.mpr ⟨hbdF, by simp⟩⟩ x,
            hEvalDiag w1 4 {bF, cF, dF} p.2 ⟨bF, Finset.mem_erase.mpr ⟨hbdF, by simp⟩⟩ x]
        apply Finset.sum_congr rfl; intro i _
        split_ifs
        · have hnotB : bF ∉ ({cF, dF} : Finset (Fin 4)) := by simp [hbcF, hbdF]
          rw [Finset.prod_insert hnotB, Finset.prod_pair hcdF,
              Finset.prod_insert hnotB, Finset.prod_pair hcdF]
          fin_cases i <;> simp [w0, w1, hbdF, hcdF, habF.symm, hacF.symm] <;> norm_num
        · rfl
    have hFull := congrFun (hEnt (fun _ => Fin 2) (T' w0 1) (T' w1 4) hPremEq) emptyLegAssign
    unfold evalFullTN at hFull
    rw [hEvalDiag w0 1 Finset.univ ∅ ⟨aF, Finset.mem_erase.mpr ⟨hadF, Finset.mem_univ _⟩⟩ emptyLegAssign,
        hEvalDiag w1 4 Finset.univ ∅ ⟨aF, Finset.mem_erase.mpr ⟨hadF, Finset.mem_univ _⟩⟩ emptyLegAssign] at hFull
    have hUnivEq : (Finset.univ : Finset (Fin 4)) = {aF, bF, cF, dF} := by
      symm
      apply Finset.eq_univ_of_card
      have hna : aF ∉ ({bF, cF, dF} : Finset (Fin 4)) := by simp [habF, hacF, hadF]
      have hnb : bF ∉ ({cF, dF} : Finset (Fin 4)) := by simp [hbcF, hbdF]
      rw [Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb, Finset.card_pair hcdF,
        Fintype.card_fin]
    have hEmptyC : ∀ i : Fin 2,
        (∀ l : (∅ : Finset (Fin 5)), l.val ∈ (Finset.univ : Finset (Fin 4)).biUnion TCMultiPortNoGoAndTheta122.theta122Inc →
          l.val ∉ triL → emptyLegAssign (Dom := fun _ : Fin 5 => Fin 2) l = 0) ∧
        (∀ l : (∅ : Finset (Fin 5)), l.val ∈ (Finset.univ : Finset (Fin 4)).biUnion TCMultiPortNoGoAndTheta122.theta122Inc →
          l.val ∈ triL → emptyLegAssign (Dom := fun _ : Fin 5 => Fin 2) l = i) := fun _ =>
      ⟨fun l => False.elim (Finset.notMem_empty l.val l.2),
       fun l => False.elim (Finset.notMem_empty l.val l.2)⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two, ite_eq_left (hEmptyC 0), ite_eq_left (hEmptyC 1),
        ite_eq_left (hEmptyC 0), ite_eq_left (hEmptyC 1), hUnivEq] at hFull
    have hna : aF ∉ ({bF, cF, dF} : Finset (Fin 4)) := by simp [habF, hacF, hadF]
    have hnb : bF ∉ ({cF, dF} : Finset (Fin 4)) := by simp [hbcF, hbdF]
    rw [Finset.prod_insert hna, Finset.prod_insert hnb, Finset.prod_pair hcdF,
        Finset.prod_insert hna, Finset.prod_insert hnb, Finset.prod_pair hcdF,
        Finset.prod_insert hna, Finset.prod_insert hnb, Finset.prod_pair hcdF,
        Finset.prod_insert hna, Finset.prod_insert hnb, Finset.prod_pair hcdF] at hFull
    simp [w0, w1, hadF, hbdF, hcdF, habF.symm, hacF.symm] at hFull
    norm_num at hFull

/-- **HEADLINE THEOREM 2A (`theta122_genInvTNEq_iff_entails`):**
Complete pure syntactic completeness on `Θ(1,2,2)` (all `7,553` entailing families out of `8,192`):
for EVERY proper connected exact-boundary premise family `Prem` on `Θ(1,2,2)`, pure equational
derivability `GenInvTNEq` is **EXACTLY EQUIVALENT** to real all-dimension entailment `HyperTNEntails`
(and hence holds uniformly over EVERY field `K` of every characteristic)! -/
theorem theta122_genInvTNEq_iff_entails
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremProp : ∀ p ∈ Prem, p.1 ≠ Finset.univ)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn TCMultiPortNoGoAndTheta122.theta122Inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary TCMultiPortNoGoAndTheta122.theta122Inc p.1 p.2) :
    GenInvTNEq TCMultiPortNoGoAndTheta122.theta122Inc Prem
      (fullExpr TCMultiPortNoGoAndTheta122.theta122Inc false)
      (fullExpr TCMultiPortNoGoAndTheta122.theta122Inc true) ↔
    HyperTNEntails TCMultiPortNoGoAndTheta122.theta122Inc Prem := by
  constructor
  · exact fun h => GenInvTNProof.sound (.ofEq h)
  · intro hEnt
    rcases theta122_census_complete (premMask13_lt Prem) with ⟨inc', hSub, hE⟩ | ⟨c, hcMem, hcSub⟩
    · rcases isEntailMask_eq_true hE with hSw | hSl
      · exact genInvTNEq_of_isSwitchEntailing Prem hPremBdry hSub hSw
      · exact theta122_sliced_genInvTNEq Prem hPremBdry hSub hSl
    · exact absurd hEnt (theta122_not_entails_of_sepCert Prem hPremProp hPremConn hPremBdry hcMem hcSub)

end Theta122PureCompilation


/-! ### 2c. Bounded-Excursion Cycle Strip Compiler (`14a-cycle-strip.md`) -/

section CycleStripCompiler

private lemma boundaryLegs_openArc {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : OpenArc n) :
    boundaryLegs (cycleInc n) a.arcFactors = a.arcBoundary := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, OpenArc.arcBoundary,
    Finset.mem_insert, Finset.mem_singleton]
  have hMemFac : ∀ e : Fin n, e ∈ a.arcFactors ↔ (e - a.start).val < a.len := by
    intro e
    simp only [OpenArc.arcFactors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hsub : a.start + finNat n t - a.start = finNat n t := by abel
      rw [hsub, finNat_val, Nat.mod_eq_of_lt (lt_trans ht a.hlen_lt)]
      exact ht
    · intro hlt
      refine ⟨(e - a.start).val, hlt, ?_⟩
      rw [finNat_val_eq]; abel
  have hInc : ∀ e : Fin n, l ∈ cycleInc n e ↔ e = l ∨ e = l - 1 := by
    intro e; simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by abel)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by abel)
  have hPredVal : ((l - 1) - a.start).val =
      if (l - a.start).val = 0 then n - 1 else (l - a.start).val - 1 := by
    have h1 : (l - 1) - a.start = (l - a.start) - 1 := by abel
    rw [h1]
    set d := l - a.start
    have hdv : d.val < n := d.2
    by_cases hd0 : d.val = 0
    · simp only [hd0, ↓reduceIte]
      have hdZero : d = 0 := Fin.ext hd0
      have hEq : d - 1 = finNat n (n - 1) := by
        apply add_right_cancel (b := (1 : Fin n))
        rw [sub_add_cancel, hdZero, ← finNat_one n, ← finNat_add, show n - 1 + 1 = n by omega, finNat_self]
      rw [hEq, finNat_val, Nat.mod_eq_of_lt (by omega)]
    · simp only [hd0, ↓reduceIte]
      have hEq : d - 1 = finNat n (d.val - 1) := by
        apply add_right_cancel (b := (1 : Fin n))
        rw [sub_add_cancel, ← finNat_one n, ← finNat_add, show d.val - 1 + 1 = d.val by omega, finNat_val_eq]
      rw [hEq, finNat_val, Nat.mod_eq_of_lt (by omega)]
  have hStartIff : l = a.start ↔ (l - a.start).val = 0 := by
    constructor
    · intro h; rw [h, sub_self]; rfl
    · intro h
      have h0 : l - a.start = 0 := Fin.ext h
      exact sub_eq_zero.mp h0
  have hEndIff : l = a.arcEnd ↔ (l - a.start).val = a.len := by
    constructor
    · intro h
      have hsub : l - a.start = finNat n a.len := by
        rw [h, OpenArc.arcEnd]; abel
      rw [hsub, finNat_val, Nat.mod_eq_of_lt a.hlen_lt]
    · intro h
      have hsub : l - a.start = finNat n a.len := by
        rw [← finNat_val_eq n (l - a.start), h]
      calc l = a.start + (l - a.start) := by abel
        _ = a.start + finNat n a.len := by rw [hsub]
        _ = a.arcEnd := rfl
  have hLen1 := a.hlen_pos
  have hLenLt := a.hlen_lt
  have hValLt : (l - a.start).val < n := (l - a.start).2
  constructor
  · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
    rw [hStartIff, hEndIff]
    rcases (hInc e₁).mp hl₁ with he₁l | he₁l <;> rcases (hInc e₂).mp hl₂ with he₂l | he₂l
    · rw [he₁l] at he₁; rw [he₂l] at he₂; exact absurd he₁ he₂
    · rw [he₁l] at he₁; rw [he₂l] at he₂
      have h1 := (hMemFac l).mp he₁
      have h2 := (mt (hMemFac (l - 1)).mpr) he₂
      rw [hPredVal] at h2
      split_ifs at h2 with hz
      · exact Or.inl hz
      · omega
    · rw [he₁l] at he₁; rw [he₂l] at he₂
      have h1 := (hMemFac (l - 1)).mp he₁
      have h2 := (mt (hMemFac l).mpr) he₂
      rw [hPredVal] at h1
      split_ifs at h1 with hz
      · omega
      · exact Or.inr (by omega)
    · rw [he₁l] at he₁; rw [he₂l] at he₂; exact absurd he₁ he₂
  · rw [hStartIff, hEndIff]
    rintro (hz | he)
    · refine ⟨⟨l, (hMemFac l).mpr (by omega), (hInc l).mpr (Or.inl rfl)⟩,
              ⟨l - 1, fun hm => ?_, (hInc (l - 1)).mpr (Or.inr rfl)⟩⟩
      have h1 := (hMemFac (l - 1)).mp hm
      rw [hPredVal, hz] at h1; simp only [↓reduceIte] at h1; omega
    · refine ⟨⟨l - 1, (hMemFac (l - 1)).mpr (by rw [hPredVal]; split_ifs <;> omega),
                (hInc (l - 1)).mpr (Or.inr rfl)⟩,
              ⟨l, fun hm => by have := (hMemFac l).mp hm; omega, (hInc l).mpr (Or.inl rfl)⟩⟩

/-- Periodically lifted closed walk of winding `w : ℕ` in the open-arc boundary graph on `C_n`. -/
structure PeriodicArcLift {n : ℕ} [NeZero n] (arcs : Finset (OpenArc n)) (w : ℕ) where
  len : ℕ
  hlen : 0 < len
  base : Fin n
  steps : Fin len → ArcStep arcs
  src_zero : (steps ⟨0, hlen⟩).src = base
  chain : ∀ i : ℕ, (hi : i + 1 < len) → (steps ⟨i, by omega⟩).dst = (steps ⟨i + 1, hi⟩).src
  dst_last : (steps ⟨len - 1, by omega⟩).dst = base
  sum_slen : (∑ i : Fin len, (steps i).slen) = (w : ℤ) * (n : ℤ)

/-- Prefix signed displacement `∑_{i < r} slen(i)` for `r ≤ len`. -/
def PeriodicArcLift.prefHeight {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin walk.len => i.val < r), (walk.steps i).slen

/-- Integer lifted height `b_k` for arbitrary `k : ℤ`, satisfying `b_{k + len} = b_k + w * n`. -/
def PeriodicArcLift.liftHeight {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (k : ℤ) : ℤ :=
  (k / (walk.len : ℤ)) * ((w : ℤ) * (n : ℤ)) + walk.prefHeight (k % (walk.len : ℤ)).toNat

/-- Maximum backward excursion `max_{i ≤ j} (b_i - b_j)` of a winding-`w` periodic lift
(attained with `0 ≤ i < len` and `0 ≤ j - i < len` when `w ≥ 1`). -/
def PeriodicArcLift.maxDrop {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) : ℕ :=
  (Finset.range walk.len ×ˢ Finset.range walk.len).sup
    (fun p => (walk.liftHeight (p.1 : ℤ) - walk.liftHeight ((p.1 + p.2 : ℕ) : ℤ)).toNat)

private lemma PeriodicArcLift.prefHeight_zero {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) : walk.prefHeight 0 = 0 := by
  simp [PeriodicArcLift.prefHeight]

private lemma PeriodicArcLift.prefHeight_succ {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) {r : ℕ} (hr : r < walk.len) :
    walk.prefHeight (r + 1) = walk.prefHeight r + (walk.steps ⟨r, hr⟩).slen := by
  unfold PeriodicArcLift.prefHeight
  have hSet : Finset.univ.filter (fun i : Fin walk.len => i.val < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin walk.len => i.val < r)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hNot : (⟨r, hr⟩ : Fin walk.len) ∉ Finset.univ.filter (fun i : Fin walk.len => i.val < r) := by
    simp
  rw [hSet, Finset.sum_insert hNot, add_comm]

private lemma PeriodicArcLift.prefHeight_len {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) : walk.prefHeight walk.len = (w : ℤ) * (n : ℤ) := by
  unfold PeriodicArcLift.prefHeight
  have hAll : Finset.univ.filter (fun i : Fin walk.len => i.val < walk.len) = Finset.univ := by
    ext i; simp
  rw [hAll, walk.sum_slen]

private lemma PeriodicArcLift.liftHeight_add_len {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (k : ℤ) :
    walk.liftHeight (k + walk.len) = walk.liftHeight k + (w : ℤ) * (n : ℤ) := by
  have hLpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
  unfold PeriodicArcLift.liftHeight
  rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (ne_of_gt hLpos),
      Int.add_emod_right]
  ring

private lemma PeriodicArcLift.liftHeight_add_mul_len {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (k : ℤ) (q : ℤ) :
    walk.liftHeight (k + q * walk.len) = walk.liftHeight k + q * ((w : ℤ) * (n : ℤ)) := by
  have hLpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
  unfold PeriodicArcLift.liftHeight
  rw [Int.add_ediv_of_dvd_right (dvd_mul_left _ _), Int.mul_ediv_cancel _ (ne_of_gt hLpos),
      Int.add_mul_emod_self_right]
  ring

private lemma PeriodicArcLift.liftHeight_step {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (k : ℤ) :
    let r : ℕ := (k % (walk.len : ℤ)).toNat
    have hr : r < walk.len := by
      have hpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
      have h1 : 0 ≤ k % (walk.len : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
      have h2 : k % (walk.len : ℤ) < walk.len := Int.emod_lt_of_pos k hpos
      omega
    walk.liftHeight (k + 1) = walk.liftHeight k + (walk.steps ⟨r, hr⟩).slen := by
  intro r hr
  have hLpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
  have hr_eq : (r : ℤ) = k % (walk.len : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hLpos))
  set q := k / (walk.len : ℤ)
  have hk_eq : k = q * walk.len + r := by
    have := Int.mul_ediv_add_emod k (walk.len : ℤ)
    linarith
  by_cases hlast : r + 1 = walk.len
  · have hk1 : k + 1 = (q + 1) * walk.len := by
      have h1 : (r : ℤ) + 1 = walk.len := by exact_mod_cast hlast
      linarith
    have hLH1 : walk.liftHeight (k + 1) = (q + 1) * ((w : ℤ) * (n : ℤ)) := by
      unfold PeriodicArcLift.liftHeight
      rw [hk1, Int.mul_ediv_cancel _ (ne_of_gt hLpos), Int.mul_emod_left, Int.toNat_zero,
          walk.prefHeight_zero, add_zero]
    have hLH0 : walk.liftHeight k = q * ((w : ℤ) * (n : ℤ)) + walk.prefHeight r := rfl
    have hP : walk.prefHeight r + (walk.steps ⟨r, hr⟩).slen = (w : ℤ) * (n : ℤ) := by
      rw [← walk.prefHeight_succ hr, hlast, walk.prefHeight_len]
    linarith
  · have hr1_lt : r + 1 < walk.len := by omega
    have hk1_div : (k + 1) / (walk.len : ℤ) = q := by
      have hk1 : k + 1 = (r + 1 : ℕ) + q * walk.len := by push_cast; linarith
      rw [hk1, Int.add_mul_ediv_right _ _ (ne_of_gt hLpos),
          Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr1_lt), zero_add]
    have hk1_mod : (k + 1) % (walk.len : ℤ) = ((r + 1 : ℕ) : ℤ) := by
      have hk1 : k + 1 = (r + 1 : ℕ) + q * walk.len := by push_cast; linarith
      rw [hk1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr1_lt)]
    unfold PeriodicArcLift.liftHeight
    rw [hk1_div, hk1_mod, Int.toNat_natCast, walk.prefHeight_succ hr]
    change q * ((w : ℤ) * (n : ℤ)) + (walk.prefHeight r + (walk.steps ⟨r, hr⟩).slen) =
      q * ((w : ℤ) * (n : ℤ)) + walk.prefHeight r + (walk.steps ⟨r, hr⟩).slen
    ring

private lemma finInt_zero (m : ℕ) [NeZero m] : finInt m 0 = 0 := by
  simpa using finInt_natCast m 0

private lemma finInt_add (m : ℕ) [NeZero m] (a b : ℤ) :
    finInt m (a + b) = finInt m a + finInt m b := by
  have hPosNeg : ∀ x y : ℕ, finInt m ((x : ℤ) + -(y : ℤ)) = finNat m x + -finNat m y := by
    intro x y
    by_cases h : y ≤ x
    · rw [show (x : ℤ) + -(y : ℤ) = ((x - y : ℕ) : ℤ) by omega, finInt_natCast]
      exact eq_add_neg_iff_add_eq.mpr (by rw [← finNat_add, Nat.sub_add_cancel h])
    · rw [show (x : ℤ) + -(y : ℤ) = -((y - x : ℕ) : ℤ) by omega, finInt_neg_natCast]
      have h1 : finNat m x + finNat m (y - x) = finNat m y := by
        rw [← finNat_add, Nat.add_sub_cancel' (by omega)]
      have h2 := congrArg (fun z => z + (-finNat m (y - x)) + (-finNat m y)) h1
      simpa [add_assoc, add_comm, add_left_comm] using h2.symm
  rcases Int.eq_nat_or_neg a with ⟨x, rfl | rfl⟩ <;> rcases Int.eq_nat_or_neg b with ⟨y, rfl | rfl⟩
  · rw [← Nat.cast_add, finInt_natCast, finInt_natCast, finInt_natCast, finNat_add]
  · rw [finInt_natCast, finInt_neg_natCast]; exact hPosNeg x y
  · rw [finInt_neg_natCast, finInt_natCast, add_comm (-(x : ℤ)), add_comm (-finNat m x)]; exact hPosNeg y x
  · rw [← neg_add, ← Nat.cast_add, finInt_neg_natCast, finInt_neg_natCast, finInt_neg_natCast,
        finNat_add, neg_add]

private lemma PeriodicArcLift.src_eq_base_add {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (k : ℤ) :
    let r : ℕ := (k % (walk.len : ℤ)).toNat
    have hr : r < walk.len := by
      have hpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
      have h1 : 0 ≤ k % (walk.len : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
      have h2 : k % (walk.len : ℤ) < walk.len := Int.emod_lt_of_pos k hpos
      omega
    walk.base + finInt n (walk.liftHeight k) = (walk.steps ⟨r, hr⟩).src := by
  intro r hr
  have hStepFin : ∀ (s : ArcStep arcs), s.src + finInt n s.slen = s.dst := by
    intro s
    have hb := s.balance
    have hEq : finInt n ((s.src.val : ℤ) + s.slen) = finInt n ((s.dst.val : ℤ) + (n : ℤ) * s.wind) :=
      congrArg (finInt n) hb
    rw [finInt_add, finInt_add, finInt_self_mul, add_zero, finInt_natCast, finInt_natCast,
        finNat_val_eq, finNat_val_eq] at hEq
    exact hEq
  have hPref : ∀ (t : ℕ) (ht : t < walk.len),
      walk.base + finInt n (walk.prefHeight t) = (walk.steps ⟨t, ht⟩).src := by
    intro t; induction t with
    | zero => intro _; rw [walk.prefHeight_zero, finInt_zero, add_zero, walk.src_zero]
    | succ t ih =>
      intro ht
      rw [walk.prefHeight_succ (by omega), finInt_add, ← add_assoc, ih (by omega),
          hStepFin, walk.chain t ht]
  unfold PeriodicArcLift.liftHeight
  have hMulN : finInt n ((k / (walk.len : ℤ)) * ((w : ℤ) * (n : ℤ))) = 0 := by
    have h1 : (k / (walk.len : ℤ)) * ((w : ℤ) * (n : ℤ)) = (n : ℤ) * ((k / (walk.len : ℤ)) * (w : ℤ)) := by ring
    rw [h1, finInt_self_mul]
  rw [finInt_add, hMulN, zero_add]
  exact hPref r hr

private lemma PeriodicArcLift.drop_le_maxDrop {n : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs 1) {a b : ℤ} (hab : a ≤ b) :
    walk.liftHeight a - walk.liftHeight b ≤ (walk.maxDrop : ℤ) := by
  have hLpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
  set qa := a / (walk.len : ℤ)
  set ra : ℕ := (a % (walk.len : ℤ)).toNat
  have hra_lt : ra < walk.len := by
    have h1 := Int.emod_nonneg a (ne_of_gt hLpos)
    have h2 := Int.emod_lt_of_pos a hLpos; omega
  have ha_eq : a = (ra : ℤ) + qa * walk.len := by
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hLpos))
    have h2 := Int.mul_ediv_add_emod a (walk.len : ℤ); linarith
  set dAll : ℤ := b - a
  have hdAll_nn : 0 ≤ dAll := by omega
  set qd := dAll / (walk.len : ℤ)
  set rd : ℕ := (dAll % (walk.len : ℤ)).toNat
  have hrd_lt : rd < walk.len := by
    have h1 := Int.emod_nonneg dAll (ne_of_gt hLpos)
    have h2 := Int.emod_lt_of_pos dAll hLpos; omega
  have hqd_nn : 0 ≤ qd := Int.ediv_nonneg hdAll_nn (le_of_lt hLpos)
  have hb_eq : b = ((ra + rd : ℕ) : ℤ) + (qa + qd) * walk.len := by
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg dAll (ne_of_gt hLpos))
    have h2 := Int.mul_ediv_add_emod dAll (walk.len : ℤ)
    push_cast; linarith
  rw [ha_eq, hb_eq, walk.liftHeight_add_mul_len, walk.liftHeight_add_mul_len]
  have hMem : (ra, rd) ∈ Finset.range walk.len ×ˢ Finset.range walk.len :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hra_lt, Finset.mem_range.mpr hrd_lt⟩
  have hSup : (walk.liftHeight (ra : ℤ) - walk.liftHeight ((ra + rd : ℕ) : ℤ)).toNat ≤ walk.maxDrop :=
    Finset.le_sup (f := fun p : ℕ × ℕ =>
      (walk.liftHeight (p.1 : ℤ) - walk.liftHeight ((p.1 + p.2 : ℕ) : ℤ)).toNat) hMem
  have hLe : walk.liftHeight (ra : ℤ) - walk.liftHeight ((ra + rd : ℕ) : ℤ) ≤ (walk.maxDrop : ℤ) := by
    have h1 : walk.liftHeight (ra : ℤ) - walk.liftHeight ((ra + rd : ℕ) : ℤ) ≤
        ((walk.liftHeight (ra : ℤ) - walk.liftHeight ((ra + rd : ℕ) : ℤ)).toNat : ℤ) := Int.self_le_toNat _
    exact le_trans h1 (Int.ofNat_le.mpr hSup)
  have hqn : 0 ≤ qd * (n : ℤ) := mul_nonneg hqd_nn (by omega)
  simp only [Nat.cast_one, one_mul]
  have hSub : qa * (n : ℤ) - (qa + qd) * (n : ℤ) = -(qd * (n : ℤ)) := by ring
  linarith

private lemma PeriodicArcLift.exists_maxDrop_pair {n : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs 1) (hDpos : 0 < walk.maxDrop) :
    ∃ i₀ j₀ : ℤ, i₀ ≤ j₀ ∧ j₀ - i₀ < walk.len ∧
      walk.liftHeight i₀ - walk.liftHeight j₀ = (walk.maxDrop : ℤ) := by
  have hNE : (Finset.range walk.len ×ˢ Finset.range walk.len).Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr walk.hlen, Finset.mem_range.mpr walk.hlen⟩⟩
  rcases Finset.exists_mem_eq_sup _ hNE (fun p : ℕ × ℕ =>
      (walk.liftHeight (p.1 : ℤ) - walk.liftHeight ((p.1 + p.2 : ℕ) : ℤ)).toNat) with ⟨⟨r, d⟩, hMem, hEq⟩
  have hd_lt : d < walk.len := Finset.mem_range.mp (Finset.mem_product.mp hMem).2
  refine ⟨(r : ℤ), ((r + d : ℕ) : ℤ), by omega, by omega, ?_⟩
  have hpos : 0 < (walk.liftHeight (r : ℤ) - walk.liftHeight ((r + d : ℕ) : ℤ)).toNat := by
    rw [← hEq]; exact hDpos
  have hnn : 0 ≤ walk.liftHeight (r : ℤ) - walk.liftHeight ((r + d : ℕ) : ℤ) := by omega
  have hCast := Int.toNat_of_nonneg hnn
  have hEq' : (walk.liftHeight (r : ℤ) - walk.liftHeight ((r + d : ℕ) : ℤ)).toNat = walk.maxDrop := hEq.symm
  rw [← hCast, hEq']

/-! #### Shifted Cycle Interval Expressions (`cycArc`) & Cut-Sliding Machinery (`cycCutState`) -/

/-- Shifted vertex/leg index `off + k mod n` on `C_n`. -/
def cycFin {n : ℕ} [NeZero n] (off : Fin n) (k : ℕ) : Fin n :=
  off + finNat n k

private lemma cycFin_zero {n : ℕ} [NeZero n] (off : Fin n) : cycFin off 0 = off := by
  simp [cycFin]

private lemma cycFin_add {n : ℕ} [NeZero n] (off : Fin n) (a b : ℕ) :
    cycFin off (a + b) = cycFin off a + finNat n b := by
  simp [cycFin, finNat_add, add_assoc]

private lemma cycFin_succ {n : ℕ} [NeZero n] (off : Fin n) (a : ℕ) :
    cycFin off (a + 1) = cycFin off a + 1 := by
  rw [cycFin_add, finNat_one]

private lemma cycFin_add_n {n : ℕ} [NeZero n] (off : Fin n) (a : ℕ) :
    cycFin off (a + n) = cycFin off a := by
  rw [cycFin_add, finNat_self, add_zero]

private lemma cycFin_ne_of_lt {n : ℕ} [NeZero n] (off : Fin n) {a b : ℕ}
    (h1 : a < b) (h2 : b < a + n) : cycFin off a ≠ cycFin off b := by
  intro h
  have hsub : finNat n (b - a) = 0 := by
    have heq : off + finNat n a + finNat n (b - a) = off + finNat n a := by
      rw [add_assoc, ← finNat_add, show a + (b - a) = b by omega]; exact h.symm
    exact add_left_cancel (heq.trans (add_zero _).symm)
  have hv := congrArg Fin.val hsub
  rw [finNat_val, Nat.mod_eq_of_lt (by omega : b - a < n), Fin.val_zero] at hv
  omega

private lemma cycInc_cycFin {n : ℕ} [NeZero n] (off : Fin n) (a : ℕ) :
    cycleInc n (cycFin off a) = {cycFin off a, cycFin off (a + 1)} := by
  simp [cycleInc, cycFin_succ]

private lemma cycArc_step_legs {n : ℕ} [NeZero n] (off : Fin n) (a k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    (cycleInc n (cycFin off a) ∪ {cycFin off (a + 1), cycFin off (a + 1 + k)}) \ {cycFin off (a + 1)} =
      {cycFin off a, cycFin off (a + (k + 1))} := by
  rw [cycInc_cycFin]
  have h1 : cycFin off a ≠ cycFin off (a + 1) := cycFin_ne_of_lt off (by omega) (by omega)
  have h2 : cycFin off (a + (k + 1)) ≠ cycFin off (a + 1) :=
    (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have ha : a + 1 + k = a + (k + 1) := by omega
  rw [ha]
  ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inl rfl), h1⟩
    · exact ⟨Or.inr (Or.inr rfl), h2⟩

/-- Proper contiguous arc expression `[a, a + len)` (`1 ≤ len < n`) on `C_n` with coloring `cs : ℕ → Bool`
and leg shift `off : Fin n`. -/
def cycArc {n : ℕ} [NeZero n] (off : Fin n) (cs : ℕ → Bool) :
    (a len : ℕ) → 1 ≤ len → len < n → TNExpr (cycleInc n) {cycFin off a, cycFin off (a + len)}
  | a, 0, h1, _ => absurd h1 (by omega)
  | a, 1, _, _ => .cast (cycInc_cycFin off a) (.factor (cycFin off a) (cs a))
  | a, k + 2, _, hlt =>
      .cast (cycArc_step_legs off a (k + 1) (by omega) hlt)
        (.sumOut {cycFin off (a + 1)}
          (.mul (.factor (cycFin off a) (cs a)) (cycArc off cs (a + 1) (k + 1) (by omega) (by omega))))

private lemma cycArc_congr_color {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (off : Fin n) {cs₁ cs₂ : ℕ → Bool} :
    ∀ (len a : ℕ) (h1 : 1 ≤ len) (h2 : len < n),
      (∀ t < len, cs₁ (a + t) = cs₂ (a + t)) →
      GenInvTNEq (cycleInc n) Prem (cycArc off cs₁ a len h1 h2) (cycArc off cs₂ a len h1 h2)
  | 0, _, h1, _, _ => absurd h1 (by omega)
  | 1, a, _, _, h => by
      dsimp only [cycArc]
      have h0 : cs₁ a = cs₂ a := by simpa using h 0 (by omega)
      rw [h0]; exact .refl _
  | k + 2, a, _, h2, h => by
      dsimp only [cycArc]
      have h0 : cs₁ a = cs₂ a := by simpa using h 0 (by omega)
      rw [h0]
      exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _)
        (cycArc_congr_color off (k + 1) (a + 1) (by omega) (by omega)
          (fun t ht => by rw [show a + 1 + t = a + (t + 1) by omega]; exact h (t + 1) (by omega)))))

private lemma cycArc_shift_n {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (off : Fin n) (b : Bool) :
    ∀ (len a : ℕ) (h1 : 1 ≤ len) (h2 : len < n),
      GenInvTNEq (cycleInc n) Prem
        (.cast (by rw [show a + n + len = (a + len) + n by omega, cycFin_add_n, cycFin_add_n])
          (cycArc off (fun _ => b) (a + n) len h1 h2))
        (cycArc off (fun _ => b) a len h1 h2)
  | 0, _, h1, _ => absurd h1 (by omega)
  | 1, a, _, _ => by
      dsimp only [cycArc]
      have hSub : ∀ (e₁ e₂ : Fin n) (he : e₁ = e₂) {T : Finset (Fin n)}
          (h₁ : cycleInc n e₁ = T) (h₂ : cycleInc n e₂ = T),
          GenInvTNEq (cycleInc n) Prem (.cast h₁ (.factor e₁ b)) (.cast h₂ (.factor e₂ b)) := by
        intro e₁ e₂ he _ _ _; subst he; exact .refl _
      exact (GenInvTNEq.cast_cast _ _ _).trans (hSub (cycFin off (a + n)) (cycFin off a) (cycFin_add_n off a) _ _)
  | k + 2, a, _, h2 => by
      dsimp only [cycArc]
      have ih := cycArc_shift_n (Prem := Prem) off b (k + 1) (a + 1) (by omega) (by omega)
      have hF : ∀ (e₁ e₂ : Fin n) (he : e₁ = e₂),
          GenInvTNEq (cycleInc n) Prem (.cast (by rw [he]) (.factor e₁ b)) (.factor e₂ b) := by
        intro e₁ e₂ he; subst he; exact .cast_rfl _
      have hStep : GenInvTNEq (cycleInc n) Prem
          (.mul (.factor (cycFin off (a + n)) b) (cycArc off (fun _ => b) (a + n + 1) (k + 1) (by omega) (by omega)))
          (.cast (by
            rw [cycFin_add_n, show a + n + 1 = (a + 1) + n by omega,
                show (a + 1) + n + (k + 1) = (a + 1 + (k + 1)) + n by omega, cycFin_add_n, cycFin_add_n])
            (.mul (.factor (cycFin off a) b) (cycArc off (fun _ => b) (a + 1) (k + 1) (by omega) (by omega)))) := by
        have hL := GenInvTNEq.cast_move_right (by rw [cycFin_add_n off a]) (hF _ _ (cycFin_add_n off a))
        have hR : GenInvTNEq (cycleInc n) Prem
            (cycArc off (fun _ => b) (a + n + 1) (k + 1) (by omega) (by omega))
            (.cast (by
              rw [show a + n + 1 = (a + 1) + n by omega,
                  show (a + 1) + n + (k + 1) = (a + 1 + (k + 1)) + n by omega, cycFin_add_n, cycFin_add_n])
              (cycArc off (fun _ => b) (a + 1) (k + 1) (by omega) (by omega))) := by
          have hSubA : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂)
              (hc : {cycFin off (a + 1), cycFin off (a + 1 + (k + 1))} = {cycFin off x₁, cycFin off (x₁ + (k + 1))})
              (hc' : {cycFin off (a + 1), cycFin off (a + 1 + (k + 1))} = {cycFin off x₂, cycFin off (x₂ + (k + 1))}),
              GenInvTNEq (cycleInc n) Prem (cycArc off (fun _ => b) x₁ (k + 1) (by omega) (by omega))
                (.cast hc (cycArc off (fun _ => b) (a + 1) (k + 1) (by omega) (by omega))) ↔
              GenInvTNEq (cycleInc n) Prem (cycArc off (fun _ => b) x₂ (k + 1) (by omega) (by omega))
                (.cast hc' (cycArc off (fun _ => b) (a + 1) (k + 1) (by omega) (by omega))) := by
            intro x₁ x₂ hx _ _; subst hx; exact Iff.rfl
          exact (hSubA (a + n + 1) ((a + 1) + n) (by omega) _ _).mpr
            (GenInvTNEq.cast_move_right _ ih)
        exact ((GenInvTNEq.mul_congr hL hR).trans
          ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans
          (.cast_cast _ _ _)
      have hW : ({cycFin off (a + n + 1)} : Finset (Fin n)) = {cycFin off (a + 1)} := by
        rw [show a + n + 1 = (a + 1) + n by omega, cycFin_add_n]
      have hOuter : ({cycFin off (a + n), cycFin off (a + n + (k + 2))} : Finset (Fin n)) =
          {cycFin off a, cycFin off (a + (k + 2))} := by
        rw [show a + n + (k + 2) = (a + (k + 2)) + n by omega, cycFin_add_n, cycFin_add_n]
      have h1 : GenInvTNEq (cycleInc n) Prem
          (.cast hOuter
            (.cast (cycArc_step_legs off (a + n) (k + 1) (by omega) (by omega))
              (.sumOut {cycFin off (a + n + 1)}
                (.mul (.factor (cycFin off (a + n)) b)
                  (cycArc off (fun _ => b) (a + n + 1) (k + 1) (by omega) (by omega))))))
          (.cast (by rw [hW]; exact cycArc_step_legs off a (k + 1) (by omega) (by omega))
            (.sumOut {cycFin off (a + n + 1)}
              (.mul (.factor (cycFin off a) b)
                (cycArc off (fun _ => b) (a + 1) (k + 1) (by omega) (by omega))))) :=
        ((GenInvTNEq.cast_cast (cycArc_step_legs off (a + n) (k + 1) (by omega) (by omega)) hOuter _).trans
          ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr {cycFin off (a + n + 1)} hStep).trans
            (.sumOut_cast _ {cycFin off (a + n + 1)} _))).trans
            (.cast_cast _ _ _)))
      exact h1.trans (sumOut_cast_set hW
        (by rw [hW]; exact cycArc_step_legs off a (k + 1) (by omega) (by omega))
        (cycArc_step_legs off a (k + 1) (by omega) (by omega)) _)

private lemma cycArc_concat_legs {n : ℕ} [NeZero n] (off : Fin n) (a k₁ k₂ : ℕ)
    (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hlt : k₁ + k₂ < n) :
    (({cycFin off a, cycFin off (a + k₁)} : Finset (Fin n)) ∪ {cycFin off (a + k₁), cycFin off (a + k₁ + k₂)}) \
      {cycFin off (a + k₁)} = {cycFin off a, cycFin off (a + (k₁ + k₂))} := by
  have ha : cycFin off a ≠ cycFin off (a + k₁) := cycFin_ne_of_lt off (by omega) (by omega)
  have hb : cycFin off (a + (k₁ + k₂)) ≠ cycFin off (a + k₁) :=
    (cycFin_ne_of_lt off (by omega) (by omega)).symm
  rw [show a + k₁ + k₂ = a + (k₁ + k₂) by omega]
  ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inl rfl), ha⟩
    · exact ⟨Or.inr (Or.inr rfl), hb⟩

/-- **General Interval Splitting/Concatenation (`cycArc_concat`):**
Splits `[a, a + k₁ + k₂)` into `[a, a + k₁)` and `[a + k₁, a + k₁ + k₂)` summed over `{a + k₁}`
using only associativity, commutativity, and Fubini. -/
private lemma cycArc_concat {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (off : Fin n) (cs : ℕ → Bool) :
    ∀ (k₁ k₂ a : ℕ) (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hlt : k₁ + k₂ < n),
      GenInvTNEq (cycleInc n) Prem
        (cycArc off cs a (k₁ + k₂) (by omega) hlt)
        (.cast (cycArc_concat_legs off a k₁ k₂ h1 h2 hlt)
          (.sumOut {cycFin off (a + k₁)}
            (.mul (cycArc off cs a k₁ h1 (by omega))
              (cycArc off cs (a + k₁) k₂ h2 (by omega)))))
  | 0, _, _, h1, _, _ => absurd h1 (by omega)
  | 1, k₂, a, _, h2, hlt => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
      have hSub : ∀ (len₁ len₂ : ℕ) (he : len₁ = len₂) (hA : 1 ≤ len₁) (hB : len₁ < n)
          (hA' : 1 ≤ len₂) (hB' : len₂ < n),
          GenInvTNEq (cycleInc n) Prem (cycArc off cs a len₁ hA hB)
            (.cast (by rw [he]) (cycArc off cs a len₂ hA' hB')) := by
        intro l₁ l₂ he _ _ _ _; subst he; exact (GenInvTNEq.cast_rfl _).symm
      have h1 := hSub (1 + (m + 1)) (m + 2) (by omega) (by omega) hlt (by omega) (by omega)
      dsimp only [cycArc] at h1 ⊢
      have hL : GenInvTNEq (cycleInc n) Prem
          (.mul (.cast (cycInc_cycFin off a) (.factor (cycFin off a) (cs a)))
            (cycArc off cs (a + 1) (m + 1) (by omega) (by omega)))
          (.cast (by rw [cycInc_cycFin])
            (.mul (.factor (cycFin off a) (cs a))
              (cycArc off cs (a + 1) (m + 1) (by omega) (by omega)))) :=
        .mul_cast_left _ _ _
      have hR := ((GenInvTNEq.cast_congr (cycArc_concat_legs off a 1 (m + 1) (by omega) (by omega) hlt)
        ((GenInvTNEq.sumOut_congr {cycFin off (a + 1)} hL).trans (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      exact (h1.trans (.cast_cast _ _ _)).trans hR.symm
  | m + 2, k₂, a, _, h2, hlt => by
      have hSub : ∀ (len₁ len₂ : ℕ) (he : len₁ = len₂) (hA : 1 ≤ len₁) (hB : len₁ < n)
          (hA' : 1 ≤ len₂) (hB' : len₂ < n),
          GenInvTNEq (cycleInc n) Prem (cycArc off cs a len₁ hA hB)
            (.cast (by rw [he]) (cycArc off cs a len₂ hA' hB')) := by
        intro l₁ l₂ he _ _ _ _; subst he; exact (GenInvTNEq.cast_rfl _).symm
      have hUnf : GenInvTNEq (cycleInc n) Prem
          (cycArc off cs a ((m + 2) + k₂) (by omega) hlt)
          (.cast (by rw [show (m + 2) + k₂ = (m + 1 + k₂) + 1 by omega]; exact cycArc_step_legs off a (m + 1 + k₂) (by omega) (by omega))
            (.sumOut {cycFin off (a + 1)}
              (.mul (.factor (cycFin off a) (cs a))
                (cycArc off cs (a + 1) ((m + 1) + k₂) (by omega) (by omega))))) := by
        have h0 := hSub ((m + 2) + k₂) ((m + k₂) + 2) (by omega) (by omega) hlt (by omega) (by omega)
        have hTail : GenInvTNEq (cycleInc n) Prem
            (cycArc off cs (a + 1) (m + k₂ + 1) (by omega) (by omega))
            (.cast (by rw [show m + k₂ + 1 = (m + 1) + k₂ by omega])
              (cycArc off cs (a + 1) ((m + 1) + k₂) (by omega) (by omega))) := by
          have hA : ∀ (l₁ l₂ : ℕ) (he : l₁ = l₂) (h1' : 1 ≤ l₁) (h2' : l₁ < n) (h1'' : 1 ≤ l₂) (h2'' : l₂ < n),
              GenInvTNEq (cycleInc n) Prem (cycArc off cs (a + 1) l₁ h1' h2')
                (.cast (by rw [he]) (cycArc off cs (a + 1) l₂ h1'' h2'')) := by
            intro l₁ l₂ he _ _ _ _; subst he; exact (GenInvTNEq.cast_rfl _).symm
          exact hA (m + k₂ + 1) ((m + 1) + k₂) (by omega) _ _ _ _
        dsimp only [cycArc] at h0
        exact (h0.trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
            ((GenInvTNEq.mul_congr (.refl _) hTail).trans (.mul_cast_right _ _ _))).trans
              (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      have ih := cycArc_concat (Prem := Prem) off cs (m + 1) k₂ (a + 1) (by omega) h2 (by omega)
      have hDisjF : Disjoint (cycleInc n (cycFin off a)) {cycFin off (a + 1 + (m + 1))} := by
        rw [cycInc_cycFin, Finset.disjoint_singleton_right]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(cycFin_ne_of_lt off (by omega) (by omega)).symm,
               (cycFin_ne_of_lt off (by omega) (by omega)).symm⟩
      have hDisjR : Disjoint ({cycFin off (a + 1 + (m + 1)), cycFin off (a + 1 + (m + 1) + k₂)} : Finset (Fin n))
          {cycFin off (a + 1)} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨cycFin_ne_of_lt off (by omega) (by omega), cycFin_ne_of_lt off (by omega) (by omega)⟩
      -- Pull `sumOut {a + 1 + (m + 1)}` out past `factor a`, swap `sumOut`, pull `sumOut {a + 1}` inside!
      let fA := TNExpr.factor (inc := cycleInc n) (cycFin off a) (cs a)
      let eM := cycArc off cs (a + 1) (m + 1) (by omega) (by omega)
      let eR := cycArc off cs (a + 1 + (m + 1)) k₂ h2 (by omega)
      have p1 : GenInvTNEq (cycleInc n) Prem
          (.mul fA (cycArc off cs (a + 1) ((m + 1) + k₂) (by omega) (by omega)))
          (.cast (by
            rw [Finset.union_assoc, Finset.union_sdiff_distrib, hDisjF.sdiff_eq_left,
                cycArc_concat_legs off (a + 1) (m + 1) k₂ (by omega) h2 (by omega)])
            (.sumOut {cycFin off (a + 1 + (m + 1))} (.mul (.mul fA eM) eR))) := by
        have s1 := (GenInvTNEq.mul_congr (.refl fA) ih).trans (.mul_cast_right _ _ _)
        have s2 := GenInvTNEq.cast_move_right _
          (GenInvTNEq.sumOut_mul_pull_left (inc := cycleInc n) (Prem := Prem)
            {cycFin off (a + 1 + (m + 1))} hDisjF fA (.mul eM eR)).symm
        have s3 := (GenInvTNEq.sumOut_congr (Prem := Prem) {cycFin off (a + 1 + (m + 1))}
          (GenInvTNEq.mul_assoc_symm fA eM eR)).trans (.sumOut_cast _ _ _)
        exact s1.trans ((GenInvTNEq.cast_congr _ (s2.trans ((GenInvTNEq.cast_congr _ s3).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
      have p2 := hUnf.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ p1).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      have p3 := p2.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _))
      have hSwapW : ({cycFin off (a + 1 + (m + 1))} : Finset (Fin n)) ∪ {cycFin off (a + 1)} =
          {cycFin off (a + 1)} ∪ {cycFin off (a + 1 + (m + 1))} := Finset.union_comm _ _
      have hOut4a : ((cycleInc n (cycFin off a) ∪ {cycFin off (a + 1), cycFin off (a + 1 + (m + 1))}) ∪
          {cycFin off (a + 1 + (m + 1)), cycFin off (a + 1 + (m + 1) + k₂)}) \
          ({cycFin off (a + 1 + (m + 1))} ∪ {cycFin off (a + 1)}) =
          {cycFin off a, cycFin off (a + (m + 2 + k₂))} := by
        rw [← finset_sdiff_sdiff, Finset.union_assoc, Finset.union_sdiff_distrib,
            hDisjF.sdiff_eq_left, cycArc_concat_legs off (a + 1) (m + 1) k₂ (by omega) h2 (by omega)]
        have h := cycArc_step_legs off a (m + 1 + k₂) (by omega) (by omega)
        rwa [show m + 1 + k₂ + 1 = m + 2 + k₂ by omega] at h
      have hOut4b : ((cycleInc n (cycFin off a) ∪ {cycFin off (a + 1), cycFin off (a + 1 + (m + 1))}) ∪
          {cycFin off (a + 1 + (m + 1)), cycFin off (a + 1 + (m + 1) + k₂)}) \
          ({cycFin off (a + 1)} ∪ {cycFin off (a + 1 + (m + 1))}) =
          {cycFin off a, cycFin off (a + (m + 2 + k₂))} := by
        rw [← hSwapW]; exact hOut4a
      have p4 := p3.trans (sumOut_cast_set hSwapW hOut4a hOut4b (.mul (.mul fA eM) eR))
      have p5 := p4.trans ((GenInvTNEq.cast_congr _ (.sumOut_split _ _ _)).trans (.cast_cast _ _ _))
      have p6 := GenInvTNEq.sumOut_mul_pull_right (inc := cycleInc n) (Prem := Prem)
        {cycFin off (a + 1)} hDisjR (.mul fA eM) eR
      have p7 := p5.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ p6).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      -- Match `.sumOut {a + 1} (.mul fA eM)` with `cycArc off cs a (m + 2)` and `a + 1 + (m + 1) = a + (m + 2)`!
      have hL_eq : GenInvTNEq (cycleInc n) Prem
          (.mul (.sumOut {cycFin off (a + 1)} (.mul fA eM)) eR)
          (.cast (by rw [cycArc_step_legs off a (m + 1) (by omega) (by omega)])
            (.mul (cycArc off cs a (m + 2) (by omega) (by omega)) eR)) := by
        dsimp only [cycArc]
        exact (GenInvTNEq.mul_congr (GenInvTNEq.cast_inv _ _).symm (.refl eR)).trans (.mul_cast_left _ _ _)
      have p8 := p7.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hL_eq).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      have hIdx : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂) {T : Finset (Fin n)}
          (hc1 : (({cycFin off a, cycFin off (a + (m + 2))} : Finset (Fin n)) ∪ {cycFin off x₁, cycFin off (x₁ + k₂)}) \ {cycFin off x₁} = T)
          (hc2 : (({cycFin off a, cycFin off (a + (m + 2))} : Finset (Fin n)) ∪ {cycFin off x₂, cycFin off (x₂ + k₂)}) \ {cycFin off x₂} = T),
          GenInvTNEq (cycleInc n) Prem
            (.cast hc1 (.sumOut {cycFin off x₁} (.mul (cycArc off cs a (m + 2) (by omega) (by omega))
              (cycArc off cs x₁ k₂ h2 (by omega)))))
            (.cast hc2 (.sumOut {cycFin off x₂} (.mul (cycArc off cs a (m + 2) (by omega) (by omega))
              (cycArc off cs x₂ k₂ h2 (by omega))))) := by
        intro x₁ x₂ hx _ _ _; subst hx; exact .refl _
      exact p8.trans (hIdx (a + 1 + (m + 1)) (a + (m + 2)) (by omega) _ _)

/-- A monochromatic `cycArc` equals the corresponding `subExpr` of `OpenArc n`! -/
private lemma cycArc_eq_subExpr {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (off : Fin n) (b : Bool) :
    ∀ (len a : ℕ) (h1 : 1 ≤ len) (h2 : len < n),
      let arc : OpenArc n := ⟨cycFin off a, len, h1, h2⟩
      have hBd : arc.arcBoundary = {cycFin off a, cycFin off (a + len)} := by
        simp [arc, OpenArc.arcBoundary, OpenArc.arcEnd, cycFin_add]
      have hSub : arc.arcBoundary ⊆ arc.arcFactors.biUnion (cycleInc n) := by
        rw [← boundaryLegs_openArc (by omega : 2 ≤ n) arc]; exact boundaryLegs_subset_biUnion _ _
      GenInvTNEq (cycleInc n) Prem
        (cycArc off (fun _ => b) a len h1 h2)
        (.cast hBd (subExpr (cycleInc n) arc.arcFactors arc.arcBoundary hSub b))
  | 0, _, h1, _ => absurd h1 (by omega)
  | 1, a, h1, h2 => by
      intro arc hBd hSub
      have hFac : arc.arcFactors = {cycFin off a} := by ext e; simp [arc, OpenArc.arcFactors]
      have hW : arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary = ∅ := by
        rw [hFac, hBd, Finset.singleton_biUnion, cycInc_cycFin]; simp
      have hPerm : arc.arcFactors.toList.Perm [cycFin off a] := by
        rw [hFac]; simp
      have hFP : GenInvTNEq (cycleInc n) Prem (finsetProdExpr (cycleInc n) arc.arcFactors b)
          (.cast (by rw [hFac]; simp) (.factor (cycFin off a) b)) := by
        unfold finsetProdExpr
        have p1 := GenInvTNEq.listProdExpr_perm (inc := cycleInc n) (Prem := Prem) b hPerm
        dsimp only [listProdExpr] at p1
        have p2 := ((GenInvTNEq.mul_cast_right (inc := cycleInc n) (Prem := Prem)
          (by simp : (∅ : Finset (Fin n)) = ([] : List (Fin n)).toFinset.biUnion (cycleInc n))
          (.factor (cycFin off a) b) .one).trans (.cast_congr _ (.mul_one _))).trans (.cast_cast _ _ _)
        exact ((GenInvTNEq.cast_congr _ p1).trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ p2).trans (.cast_cast _ _ _))).trans
            (.cast_cast _ _ _))
      dsimp only [cycArc, subExpr]
      have s1 := (GenInvTNEq.cast_cast (Prem := Prem) (Finset.sdiff_sdiff_eq_self hSub) hBd
        (.sumOut (arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary)
          (finsetProdExpr (cycleInc n) arc.arcFactors b))).trans
        (sumOut_cast_set (Prem := Prem) hW ((Finset.sdiff_sdiff_eq_self hSub).trans hBd)
          (by rw [← hW]; exact (Finset.sdiff_sdiff_eq_self hSub).trans hBd)
          (finsetProdExpr (cycleInc n) arc.arcFactors b))
      have s2 := s1.trans ((GenInvTNEq.cast_congr _ (.sumOut_empty _)).trans (.cast_cast _ _ _))
      exact (s2.trans ((GenInvTNEq.cast_congr _ hFP).trans (.cast_cast _ _ _))).symm
  | k + 2, a, h1, h2 => by
      intro arc hBd hSub
      let arcT : OpenArc n := ⟨cycFin off (a + 1), k + 1, by omega, by omega⟩
      have hBdT : arcT.arcBoundary = {cycFin off (a + 1), cycFin off (a + 1 + (k + 1))} := by
        simp [arcT, OpenArc.arcBoundary, OpenArc.arcEnd, cycFin_add]
      have hSubT : arcT.arcBoundary ⊆ arcT.arcFactors.biUnion (cycleInc n) := by
        rw [← boundaryLegs_openArc (by omega : 2 ≤ n) arcT]; exact boundaryLegs_subset_biUnion _ _
      have ih := cycArc_eq_subExpr (Prem := Prem) off b (k + 1) (a + 1) (by omega) (by omega)
      dsimp only at ih
      have hNotMem : cycFin off a ∉ arcT.arcFactors := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨t, ht, hteq⟩
        have htlt : t < k + 1 := Finset.mem_range.mp ht
        rw [← cycFin_add] at hteq
        exact cycFin_ne_of_lt off (by omega : a < a + 1 + t) (by omega) hteq.symm
      have hFacEq : arc.arcFactors = insert (cycFin off a) arcT.arcFactors := by
        ext e; simp only [arc, arcT, OpenArc.arcFactors, Finset.mem_image, Finset.mem_range,
          Finset.mem_insert]
        constructor
        · rintro ⟨t, ht, rfl⟩
          cases t with
          | zero => left; simp
          | succ t => right; exact ⟨t, by omega, by rw [← cycFin_add, ← cycFin_add]; congr 1; omega⟩
        · rintro (rfl | ⟨t, ht, rfl⟩)
          · exact ⟨0, by omega, by simp⟩
          · exact ⟨t + 1, by omega, by rw [← cycFin_add, ← cycFin_add]; congr 1; omega⟩
      have hWT_disj : Disjoint (cycleInc n (cycFin off a)) (arcT.arcFactors.biUnion (cycleInc n) \ arcT.arcBoundary) := by
        rw [cycInc_cycFin, Finset.disjoint_left]
        intro l hl hWT
        have hNotBd := (Finset.mem_sdiff.mp hWT).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · -- `cycFin off a ∈ arcT.arcFactors.biUnion (cycleInc n)` is impossible since `k + 2 < n`!
          rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hWT).1 with ⟨e, heT, hle⟩
          rcases Finset.mem_image.mp heT with ⟨t, ht, rfl⟩
          have htlt : t < k + 1 := Finset.mem_range.mp ht
          rw [← cycFin_add, cycInc_cycFin] at hle
          simp only [Finset.mem_insert, Finset.mem_singleton] at hle
          rcases hle with h | h
          · exact cycFin_ne_of_lt off (by omega : a < a + 1 + t) (by omega) h
          · exact cycFin_ne_of_lt off (by omega : a < a + 1 + t + 1) (by omega) h
        · exact hNotBd (by rw [hBdT]; exact Finset.mem_insert_self _ _)
      have hW_split : (arcT.arcFactors.biUnion (cycleInc n) \ arcT.arcBoundary) ∪ {cycFin off (a + 1)} =
          arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary := by
        ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, hFacEq,
          Finset.biUnion_insert, hBd, hBdT, Finset.mem_insert, not_or]
        have hne1 : cycFin off (a + 1) ≠ cycFin off a := (cycFin_ne_of_lt off (by omega) (by omega)).symm
        have hne2 : cycFin off (a + 1) ≠ cycFin off (a + (k + 2)) := cycFin_ne_of_lt off (by omega) (by omega)
        have haEq : a + 1 + (k + 1) = a + (k + 2) := by omega
        rw [haEq]
        constructor
        · rintro (⟨hlT, h1', h2'⟩ | rfl)
          · exact ⟨Or.inr hlT, fun heq => by
              have hIn : cycFin off a ∈ cycleInc n (cycFin off a) := by simp [cycleInc]
              exact Finset.disjoint_left.mp hWT_disj hIn
                (Finset.mem_sdiff.mpr ⟨heq ▸ hlT, by
                  rw [hBdT, haEq, ← heq]
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨h1', h2'⟩⟩), h2'⟩
          · exact ⟨Or.inl (by rw [cycInc_cycFin]; simp), hne1, hne2⟩
        · rintro ⟨hlF | hlT, hna, hne⟩
          · rw [cycInc_cycFin] at hlF; simp only [Finset.mem_insert, Finset.mem_singleton] at hlF
            rcases hlF with rfl | rfl
            · exact absurd rfl hna
            · exact Or.inr rfl
          · by_cases hl1 : l = cycFin off (a + 1)
            · exact Or.inr hl1
            · exact Or.inl ⟨hlT, hl1, hne⟩
      have hProd : GenInvTNEq (cycleInc n) Prem
          (.mul (.factor (cycFin off a) b) (finsetProdExpr (cycleInc n) arcT.arcFactors b))
          (.cast (by rw [hFacEq, Finset.biUnion_insert]) (finsetProdExpr (cycleInc n) arc.arcFactors b)) := by
        have hPerm : (cycFin off a :: arcT.arcFactors.toList).Perm arc.arcFactors.toList :=
          (List.perm_ext_iff_of_nodup
            (by rw [List.nodup_cons]; exact ⟨fun h => hNotMem (Finset.mem_toList.mp h), Finset.nodup_toList _⟩)
            (Finset.nodup_toList _)).mpr fun e => by simp [hFacEq]
        unfold finsetProdExpr
        have p1 := (GenInvTNEq.mul_cast_right (inc := cycleInc n) (Prem := Prem)
          (by rw [Finset.toList_toFinset]) (.factor (cycFin off a) b)
          (listProdExpr (cycleInc n) b arcT.arcFactors.toList))
        have p2 : GenInvTNEq (cycleInc n) Prem
            (.mul (.factor (cycFin off a) b) (listProdExpr (cycleInc n) b arcT.arcFactors.toList))
            (.cast (by rw [List.toFinset_cons, Finset.biUnion_insert])
              (listProdExpr (cycleInc n) b (cycFin off a :: arcT.arcFactors.toList))) := by
          dsimp only [listProdExpr]; exact (GenInvTNEq.cast_inv _ _).symm
        have p3 := GenInvTNEq.listProdExpr_perm (inc := cycleInc n) (Prem := Prem) b hPerm
        exact (p1.trans ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
      dsimp only [cycArc]
      have s1 := (GenInvTNEq.mul_congr (.refl (.factor (cycFin off a) b)) ih).trans (.mul_cast_right _ _ _)
      have s2 : GenInvTNEq (cycleInc n) Prem
          (.mul (.factor (cycFin off a) b) (subExpr (cycleInc n) arcT.arcFactors arcT.arcBoundary hSubT b))
          (.cast (by
            rw [Finset.union_sdiff_distrib, hWT_disj.sdiff_eq_left, Finset.sdiff_sdiff_eq_self hSubT])
            (.sumOut (arcT.arcFactors.biUnion (cycleInc n) \ arcT.arcBoundary)
              (.mul (.factor (cycFin off a) b) (finsetProdExpr (cycleInc n) arcT.arcFactors b)))) := by
        unfold subExpr
        have t1 := GenInvTNEq.mul_cast_right (inc := cycleInc n) (Prem := Prem)
          (Finset.sdiff_sdiff_eq_self hSubT) (.factor (cycFin off a) b)
          (.sumOut (arcT.arcFactors.biUnion (cycleInc n) \ arcT.arcBoundary)
            (finsetProdExpr (cycleInc n) arcT.arcFactors b))
        have t2 := GenInvTNEq.cast_move_right _
          (GenInvTNEq.sumOut_mul_pull_left (inc := cycleInc n) (Prem := Prem)
            (arcT.arcFactors.biUnion (cycleInc n) \ arcT.arcBoundary) hWT_disj
            (.factor (cycFin off a) b) (finsetProdExpr (cycleInc n) arcT.arcFactors b)).symm
        exact t1.trans ((GenInvTNEq.cast_congr _ t2).trans (.cast_cast _ _ _))
      have s3 := (GenInvTNEq.cast_congr (cycArc_step_legs off a (k + 1) (by omega) h2)
        ((GenInvTNEq.sumOut_congr {cycFin off (a + 1)}
          (s1.trans ((GenInvTNEq.cast_congr _ s2).trans (.cast_cast _ _ _)))).trans
            (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
      have s4 := s3.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _))
      have s5 := s4.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hProd).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      unfold subExpr
      exact (s5.trans (sumOut_cast_set hW_split _ ((Finset.sdiff_sdiff_eq_self hSub).trans hBd) _)).trans
        (GenInvTNEq.cast_cast _ _ _).symm

/-- **Interior Monochromatic Sub-Arc Flip (`cycArc_flip_subarc`):**
Flips a monochromatic contiguous premise subarc `[l, r)` (`a ≤ l < r ≤ a + len`, `r - l < n`)
inside `cycArc off cs a len`! -/
private lemma cycArc_flip_subarc {n : ℕ} [NeZero n] (arcs : Finset (OpenArc n))
    (off : Fin n) {a len l r : ℕ} (h1 : 1 ≤ len) (h2 : len < n)
    (hal : a ≤ l) (hlr : l < r) (hra : r ≤ a + len)
    (hArc : (⟨cycFin off l, r - l, by omega, by omega⟩ : OpenArc n) ∈ arcs)
    {cs₁ cs₂ : ℕ → Bool} {b : Bool}
    (hIn1 : ∀ t, l ≤ t → t < r → cs₁ t = b)
    (hIn2 : ∀ t, l ≤ t → t < r → cs₂ t = !b)
    (hOut : ∀ t, a ≤ t → t < a + len → (t < l ∨ r ≤ t) → cs₁ t = cs₂ t) :
    GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (cycArc off cs₁ a len h1 h2) (cycArc off cs₂ a len h1 h2) := by
  let arc : OpenArc n := ⟨cycFin off l, r - l, by omega, by omega⟩
  have hPrem : (arc.arcFactors, arc.arcBoundary) ∈ openArcPremSet arcs :=
    Finset.mem_image.mpr ⟨arc, hArc, rfl⟩
  have hSub : arc.arcBoundary ⊆ arc.arcFactors.biUnion (cycleInc n) := by
    rw [← boundaryLegs_openArc (by omega : 2 ≤ n) arc]; exact boundaryLegs_subset_biUnion _ _
  have hSwapMid : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (cycArc off cs₁ l (r - l) (by omega) (by omega))
      (cycArc off cs₂ l (r - l) (by omega) (by omega)) := by
    have hL := (cycArc_congr_color (Prem := openArcPremSet arcs) off (r - l) l (by omega) (by omega)
      (fun t ht => hIn1 (l + t) (by omega) (by omega))).trans
      (cycArc_eq_subExpr (Prem := openArcPremSet arcs) off b (r - l) l (by omega) (by omega))
    have hR := (cycArc_congr_color (Prem := openArcPremSet arcs) off (r - l) l (by omega) (by omega)
      (fun t ht => hIn2 (l + t) (by omega) (by omega))).trans
      (cycArc_eq_subExpr (Prem := openArcPremSet arcs) off (!b) (r - l) l (by omega) (by omega))
    have hSw : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (subExpr (cycleInc n) arc.arcFactors arc.arcBoundary hSub b)
        (subExpr (cycleInc n) arc.arcFactors arc.arcBoundary hSub (!b)) := by
      cases b
      · exact .premiseSwap hPrem hSub
      · exact (GenInvTNEq.premiseSwap hPrem hSub).symm
    exact hL.trans ((GenInvTNEq.cast_congr _ hSw).trans hR.symm)
  -- Helper for splitting at `[a, l)` if `a < l`, and `[r, a + len)` if `r < a + len`:
  have hRight : ∀ (cs : ℕ → Bool),
      a = l →
      GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs₁ l (r - l) (by omega) (by omega))
        (cycArc off cs₂ l (r - l) (by omega) (by omega)) →
      GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (cycArc off cs₁ a len h1 h2) (cycArc off cs₂ a len h1 h2) := by
    intro _ heq hMid
    subst heq
    by_cases hEnd : r = a + len
    · have hLen : r - a = len := by omega
      have hSubL : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
          GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs₁ a k₁ ha1 hb1) (cycArc off cs₂ a k₁ ha1 hb1) →
          GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs₁ a k₂ ha2 hb2) (cycArc off cs₂ a k₂ ha2 hb2) := by
        intro k₁ k₂ hk _ _ _ _ h; subst hk; exact h
      exact hSubL (r - a) len hLen _ _ _ _ hMid
    · have hLenEq : (r - a) + (a + len - r) = len := by omega
      have hRe : ∀ (cs : ℕ → Bool),
          GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs a len h1 h2)
            (.cast (by rw [hLenEq]) (cycArc off cs a ((r - a) + (a + len - r)) (by omega) (by omega))) := by
        intro cs
        have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
            GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs a k₁ ha1 hb1)
              (.cast (by rw [hk]) (cycArc off cs a k₂ ha2 hb2)) := by
          intro k₁ k₂ hk _ _ _ _; subst hk; exact (GenInvTNEq.cast_rfl _).symm
        exact hAux len ((r - a) + (a + len - r)) hLenEq.symm _ _ _ _
      have hC1 := (hRe cs₁).trans ((GenInvTNEq.cast_congr _
        (cycArc_concat off cs₁ (r - a) (a + len - r) a (by omega) (by omega) (by omega))).trans
          (.cast_cast _ _ _))
      have hC2 := (hRe cs₂).trans ((GenInvTNEq.cast_congr _
        (cycArc_concat off cs₂ (r - a) (a + len - r) a (by omega) (by omega) (by omega))).trans
          (.cast_cast _ _ _))
      have hTailEq := cycArc_congr_color (Prem := openArcPremSet arcs) off (a + len - r) (a + (r - a))
        (by omega) (by omega) (fun t ht => hOut (a + (r - a) + t) (by omega) (by omega) (Or.inr (by omega)))
      exact hC1.trans ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hMid hTailEq))).trans hC2.symm)
  by_cases hStart : a = l
  · exact hRight cs₁ hStart hSwapMid
  · -- Split off `[a, l)` on the left and apply `hRight` to `[l, a + len)`!
    have hLenEq : (l - a) + (a + len - l) = len := by omega
    have hRe : ∀ (cs : ℕ → Bool),
        GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs a len h1 h2)
          (.cast (by rw [hLenEq]) (cycArc off cs a ((l - a) + (a + len - l)) (by omega) (by omega))) := by
      intro cs
      have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
          GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs a k₁ ha1 hb1)
            (.cast (by rw [hk]) (cycArc off cs a k₂ ha2 hb2)) := by
        intro k₁ k₂ hk _ _ _ _; subst hk; exact (GenInvTNEq.cast_rfl _).symm
      exact hAux len ((l - a) + (a + len - l)) hLenEq.symm _ _ _ _
    have hC1 := (hRe cs₁).trans ((GenInvTNEq.cast_congr _
      (cycArc_concat off cs₁ (l - a) (a + len - l) a (by omega) (by omega) (by omega))).trans
        (.cast_cast _ _ _))
    have hC2 := (hRe cs₂).trans ((GenInvTNEq.cast_congr _
      (cycArc_concat off cs₂ (l - a) (a + len - l) a (by omega) (by omega) (by omega))).trans
        (.cast_cast _ _ _))
    have hHeadEq := cycArc_congr_color (Prem := openArcPremSet arcs) off (l - a) a
      (by omega) (by omega) (fun t ht => hOut (a + t) (by omega) (by omega) (Or.inl (by omega)))
    have hRestEq : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (cycArc off cs₁ (a + (l - a)) (a + len - l) (by omega) (by omega))
        (cycArc off cs₂ (a + (l - a)) (a + len - l) (by omega) (by omega)) := by
      have hSubA : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂),
          GenInvTNEq (cycleInc n) (openArcPremSet arcs)
            (cycArc off cs₁ x₁ (a + len - l) (by omega) (by omega))
            (cycArc off cs₂ x₁ (a + len - l) (by omega) (by omega)) →
          GenInvTNEq (cycleInc n) (openArcPremSet arcs)
            (cycArc off cs₁ x₂ (a + len - l) (by omega) (by omega))
            (cycArc off cs₂ x₂ (a + len - l) (by omega) (by omega)) := by
        intro x₁ x₂ hx h; subst hx; exact h
      refine hSubA l (a + (l - a)) (by omega) ?_
      by_cases hEnd : r = l + (a + len - l)
      · have hLen : r - l = a + len - l := by omega
        have hSubL : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
            GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs₁ l k₁ ha1 hb1) (cycArc off cs₂ l k₁ ha1 hb1) →
            GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs₁ l k₂ ha2 hb2) (cycArc off cs₂ l k₂ ha2 hb2) := by
          intro k₁ k₂ hk _ _ _ _ h; subst hk; exact h
        exact hSubL (r - l) (a + len - l) hLen _ _ _ _ hSwapMid
      · have hLen2 : (r - l) + (a + len - r) = a + len - l := by omega
        have hRe2 : ∀ (cs : ℕ → Bool),
            GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs l (a + len - l) (by omega) (by omega))
              (.cast (by rw [hLen2]) (cycArc off cs l ((r - l) + (a + len - r)) (by omega) (by omega))) := by
          intro cs
          have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
              GenInvTNEq (cycleInc n) (openArcPremSet arcs) (cycArc off cs l k₁ ha1 hb1)
                (.cast (by rw [hk]) (cycArc off cs l k₂ ha2 hb2)) := by
            intro k₁ k₂ hk _ _ _ _; subst hk; exact (GenInvTNEq.cast_rfl _).symm
          exact hAux (a + len - l) ((r - l) + (a + len - r)) hLen2.symm _ _ _ _
        have d1 := (hRe2 cs₁).trans ((GenInvTNEq.cast_congr _
          (cycArc_concat off cs₁ (r - l) (a + len - r) l (by omega) (by omega) (by omega))).trans (.cast_cast _ _ _))
        have d2 := (hRe2 cs₂).trans ((GenInvTNEq.cast_congr _
          (cycArc_concat off cs₂ (r - l) (a + len - r) l (by omega) (by omega) (by omega))).trans (.cast_cast _ _ _))
        have hTail2 := cycArc_congr_color (Prem := openArcPremSet arcs) off (a + len - r) (l + (r - l))
          (by omega) (by omega) (fun t ht => hOut (l + (r - l) + t) (by omega) (by omega) (Or.inr (by omega)))
        exact d1.trans ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hSwapMid hTail2))).trans d2.symm)
    exact hC1.trans ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hHeadEq hRestEq))).trans hC2.symm)

/-- Legal cut predicate `(q, p)` for the 1-inverse strip on `[0, n + D]` (`1 ≤ D < n`):
`1 ≤ q ≤ n - 1`, `D + 1 ≤ p ≤ n + D - 1`, `1 ≤ p - q ≤ n - 1`. -/
def IsLegalStripCut (n D q p : ℕ) : Prop :=
  1 ≤ q ∧ q < n ∧ D < p ∧ p < n + D ∧ q < p ∧ p < q + n

private lemma cycCut_left_legs {n D p : ℕ} [NeZero n] (off : Fin n) (_hp1 : D < p) (hp2 : p < n + D) :
    {cycFin off p, cycFin off (p + (n + D - p))} = ({cycFin off p} : Finset (Fin n)) ∪ {cycFin off D} := by
  have h1 : p + (n + D - p) = D + n := by omega
  rw [h1, cycFin_add_n]; ext l; simp

private lemma cycCut_right_legs {n q : ℕ} [NeZero n] (off : Fin n) :
    {cycFin off 0, cycFin off (0 + q)} = ({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off q} := by
  simp

private lemma cycCut_body_legs {n D : ℕ} [NeZero n] (off : Fin n) :
    {cycFin off 0, cycFin off (0 + D)} = ({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off D} := by
  simp

private lemma cycCut_total_legs {n q p : ℕ} [NeZero n] (off : Fin n) (hqp : q < p) :
    (({cycFin off q, cycFin off (q + (p - q))} : Finset (Fin n)) ∪ (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off q})) \
      (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off q}) = ∅ := by
  have h1 : q + (p - q) = p := by omega
  rw [h1, Finset.sdiff_eq_empty_iff_subset]
  intro l hl; simp at hl ⊢; tauto

/-- Strip state `cycCutState` at legal cut `(q, p)` with expanded-word coloring `cs : ℕ → Bool`
and inverse-body model `bodyM : Bool`. -/
def cycCutState {n : ℕ} [NeZero n] (D : ℕ) (hD1 : 1 ≤ D) (hDn : D < n) (off : Fin n)
    (cs : ℕ → Bool) (bodyM : Bool) (q p : ℕ) (hCut : IsLegalStripCut n D q p) :
    TNExpr (cycleInc n) ∅ :=
  have ⟨hq1, hqn, hpD, hpnD, hqp, hpqn⟩ := hCut
  have h0D : cycFin off 0 ≠ cycFin off D := cycFin_ne_of_lt off (by omega) (by omega)
  have hPD : cycFin off p ≠ cycFin off D := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have h0Q : cycFin off 0 ≠ cycFin off q := cycFin_ne_of_lt off (by omega) (by omega)
  have hPQ : cycFin off p ≠ cycFin off q := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  .cast (cycCut_total_legs off hqp)
    (.sumOut (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off q})
      (.mul (cycArc off cs q (p - q) (by omega) (by omega))
        (.genInvContr (R := {cycFin off 0}) (C := {cycFin off D})
          (S₁ := {cycFin off p}) (S₂ := {cycFin off q})
          (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hPD)
          (Finset.disjoint_singleton.mpr h0Q) (Finset.disjoint_singleton.mpr hPQ)
          (.cast (cycCut_left_legs off hpD hpnD)
            (cycArc off cs p (n + D - p) (by omega) (by omega)))
          (.cast (cycCut_body_legs off) (cycArc off (fun _ => bodyM) 0 D hD1 hDn))
          (.cast (cycCut_right_legs off) (cycArc off cs 0 q hq1 hqn)))))

/-- **Unit Right-Cut Slide (`cycCut_slideRight`):** `(q, p) → (q + 1, p)` whenever both cuts are legal. -/
private lemma cycCut_slideRight {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (D : ℕ) (hD1 : 1 ≤ D) (hDn : D < n) (off : Fin n) (cs : ℕ → Bool) (bodyM : Bool)
    (q p : ℕ) (hC1 : IsLegalStripCut n D q p) (hC2 : IsLegalStripCut n D (q + 1) p) :
    GenInvTNEq (cycleInc n) Prem
      (cycCutState D hD1 hDn off cs bodyM q p hC1)
      (cycCutState D hD1 hDn off cs bodyM (q + 1) p hC2) := by
  have ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩ := hC1
  have ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩ := hC2
  have h0D : cycFin off 0 ≠ cycFin off D := cycFin_ne_of_lt off (by omega) (by omega)
  have hPD : cycFin off p ≠ cycFin off D := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have h0Q : cycFin off 0 ≠ cycFin off q := cycFin_ne_of_lt off (by omega) (by omega)
  have h0Q1 : cycFin off 0 ≠ cycFin off (q + 1) := cycFin_ne_of_lt off (by omega) (by omega)
  have hPQ : cycFin off p ≠ cycFin off q := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have hPQ1 : cycFin off p ≠ cycFin off (q + 1) := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have hQQ1 : cycFin off q ≠ cycFin off (q + 1) := cycFin_ne_of_lt off (by omega) (by omega)
  let fq := TNExpr.factor (inc := cycleInc n) (cycFin off q) (cs q)
  let eOut' := cycArc off cs (q + 1) (p - (q + 1)) (by omega) (by omega)
  let eL : TNExpr (cycleInc n) (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off D}) :=
    .cast (cycCut_left_legs off hC1.2.2.1 hC1.2.2.2.1) (cycArc off cs p (n + D - p) (by omega) (by omega))
  let body : TNExpr (cycleInc n) (({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off D}) :=
    .cast (cycCut_body_legs off) (cycArc off (fun _ => bodyM) 0 D hD1 hDn)
  let eR : TNExpr (cycleInc n) (({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off q}) :=
    .cast (cycCut_right_legs off) (cycArc off cs 0 q hC1.1 hC1.2.1)
  let sand : TNExpr (cycleInc n) (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off q}) :=
    .genInvContr (R := {cycFin off 0}) (C := {cycFin off D})
      (S₁ := {cycFin off p}) (S₂ := {cycFin off q})
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hPD)
      (Finset.disjoint_singleton.mpr h0Q) (Finset.disjoint_singleton.mpr hPQ)
      eL body eR
  -- Step 1: peel `fq` off the left of `cycArc off cs q (p - q)` via `cycArc_concat 1 (p - (q + 1))`!
  have hOutLeg : (cycleInc n (cycFin off q) ∪ {cycFin off (q + 1), cycFin off (q + 1 + (p - (q + 1)))}) \
      {cycFin off (q + 1)} = {cycFin off q, cycFin off (q + (p - q))} := by
    have h := cycArc_step_legs off q (p - (q + 1)) (by omega) (by omega)
    rwa [show p - (q + 1) + 1 = p - q by omega] at h
  have hOutSplit : GenInvTNEq (cycleInc n) Prem
      (cycArc off cs q (p - q) (by omega) (by omega))
      (.cast hOutLeg (.sumOut {cycFin off (q + 1)} (.mul fq eOut'))) := by
    have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
        GenInvTNEq (cycleInc n) Prem (cycArc off cs q k₁ ha1 hb1)
          (.cast (by rw [hk]) (cycArc off cs q k₂ ha2 hb2)) := by
      intro k₁ k₂ hk _ _ _ _; subst hk; exact (GenInvTNEq.cast_rfl _).symm
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p - (q + 1) ≠ 0)
    have h1 := hAux (p - q) (m + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [cycArc] at h1
    have hTail : GenInvTNEq (cycleInc n) Prem
        (cycArc off cs (q + 1) (m + 1) (by omega) (by omega))
        (.cast (by rw [hm]) eOut') := by
      have hA : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
          GenInvTNEq (cycleInc n) Prem (cycArc off cs (q + 1) k₁ ha1 hb1)
            (.cast (by rw [hk]) (cycArc off cs (q + 1) k₂ ha2 hb2)) := by
        intro k₁ k₂ hk _ _ _ _; subst hk; exact (GenInvTNEq.cast_rfl _).symm
      exact hA (m + 1) (p - (q + 1)) hm.symm _ _ _ _
    exact (h1.trans (.cast_cast _ _ _)).trans
      ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
        ((GenInvTNEq.mul_congr (.refl fq) hTail).trans (.mul_cast_right _ _ _))).trans
          (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
  -- Step 2: pull `sumOut {q + 1}` out past `sand`, and rearrange `((fq * eOut') * sand) = (eOut' * (sand * fq))`!
  have hDisjSandQ1 : Disjoint (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off q}) {cycFin off (q + 1)} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hPQ1.symm, hQQ1.symm⟩
  have hMulOut : GenInvTNEq (cycleInc n) Prem
      (.mul (cycArc off cs q (p - q) (by omega) (by omega)) sand)
      (.cast (by rw [Finset.union_sdiff_distrib, hDisjSandQ1.sdiff_eq_left, hOutLeg])
        (.sumOut {cycFin off (q + 1)} (.mul (.mul fq eOut') sand))) := by
    have p1 := (GenInvTNEq.mul_congr hOutSplit (.refl sand)).trans (.mul_cast_left _ _ _)
    have p2 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_right (inc := cycleInc n) (Prem := Prem)
        {cycFin off (q + 1)} hDisjSandQ1 (.mul fq eOut') sand).symm
    exact p1.trans ((GenInvTNEq.cast_congr _ p2).trans (.cast_cast _ _ _))
  have hRearr : GenInvTNEq (cycleInc n) Prem
      (.mul (.mul fq eOut') sand)
      (.cast (by conv_rhs => rw [Finset.union_comm (cycleInc n (cycFin off q)), Finset.union_assoc,
                                 Finset.union_comm (cycleInc n (cycFin off q))])
        (.mul eOut' (.mul sand fq))) := by
    have r1 := (GenInvTNEq.mul_congr (GenInvTNEq.mul_comm (Prem := Prem) fq eOut') (.refl sand)).trans
      (.mul_cast_left _ _ _)
    have r2 := GenInvTNEq.mul_assoc (inc := cycleInc n) (Prem := Prem) eOut' fq sand
    have r3 := (GenInvTNEq.mul_congr (.refl eOut') (GenInvTNEq.mul_comm (Prem := Prem) fq sand)).trans
      (.mul_cast_right _ _ _)
    exact r1.trans ((GenInvTNEq.cast_congr _ (r2.trans ((GenInvTNEq.cast_congr _ r3).trans
      (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
  -- Step 3: pull `fq` and `sumOut {q}` into the RIGHT flank of `sand`!
  have hRV : Disjoint ({cycFin off 0} : Finset (Fin n)) (cycleInc n (cycFin off q)) := by
    rw [cycInc_cycFin, Finset.disjoint_singleton_left]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h0Q, h0Q1⟩
  have hS1V : Disjoint ({cycFin off p} : Finset (Fin n)) (cycleInc n (cycFin off q)) := by
    rw [cycInc_cycFin, Finset.disjoint_singleton_left]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hPQ, hPQ1⟩
  have hS2New : (({cycFin off q} : Finset (Fin n)) ∪ cycleInc n (cycFin off q)) \ {cycFin off q} =
      {cycFin off (q + 1)} := by
    rw [cycInc_cycFin]
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact absurd rfl hne
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hQQ1.symm⟩
  have hPullSand : GenInvTNEq (cycleInc n) Prem
      (.sumOut {cycFin off q} (.mul sand fq))
      (.cast (by
        rw [cycInc_cycFin]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), hPQ⟩
          · exact ⟨Or.inr (Or.inr rfl), hQQ1.symm⟩
        · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact absurd rfl hne
          · exact Or.inr rfl)
        (.genInvContr (R := {cycFin off 0}) (C := {cycFin off D})
          (S₁ := {cycFin off p}) (S₂ := {cycFin off (q + 1)})
          (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hPD)
          (Finset.disjoint_singleton.mpr h0Q1) (Finset.disjoint_singleton.mpr hPQ1)
          eL body (.cast (cycCut_right_legs off) (cycArc off cs 0 (q + 1) (by omega) hC2.2.1)))) := by
    have g1 := GenInvTNEq.genInv_mul_right (inc := cycleInc n) (Prem := Prem)
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hPD)
      (Finset.disjoint_singleton.mpr h0Q) (Finset.disjoint_singleton.mpr hPQ)
      hRV hS1V eL body eR fq
    have g2 := (GenInvTNEq.sumOut_congr {cycFin off q} g1).trans (.sumOut_cast _ _ _)
    have g3 := GenInvTNEq.genInv_sumOut_right (inc := cycleInc n) (Prem := Prem)
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hPD)
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr h0Q, hRV⟩)
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hPQ, hS1V⟩)
      {cycFin off q} (Finset.disjoint_singleton.mpr h0Q.symm) (Finset.disjoint_singleton.mpr hPQ.symm)
      eL body (.cast (Finset.union_assoc _ _ _) (.mul eR fq))
    have hR_cast : (({cycFin off 0} : Finset (Fin n)) ∪ ({cycFin off q} ∪ cycleInc n (cycFin off q))) \ {cycFin off q} =
        ({cycFin off 0} : Finset (Fin n)) ∪ (({cycFin off q} ∪ cycleInc n (cycFin off q)) \ {cycFin off q}) := by
      rw [Finset.union_sdiff_distrib, (Finset.disjoint_singleton.mpr h0Q).sdiff_eq_left]
    have hPullGoal : ({cycFin off p} : Finset (Fin n)) ∪ {cycFin off (q + 1)} =
        (({cycFin off p} ∪ {cycFin off q}) ∪ cycleInc n (cycFin off q)) \ {cycFin off q} := by
      rw [cycInc_cycFin]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inl (Or.inl rfl), hPQ⟩
        · exact ⟨Or.inr (Or.inr rfl), hQQ1.symm⟩
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact absurd rfl hne
        · exact Or.inr rfl
    have g4 := genInvContr_cast_S2 (inc := cycleInc n) (Prem := Prem) hS2New
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hPD)
      (Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr h0Q, hRV⟩))
      (Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hPQ, hS1V⟩))
      (Finset.disjoint_singleton.mpr h0Q1) (Finset.disjoint_singleton.mpr hPQ1)
      (by rw [hS2New]; exact hPullGoal) hPullGoal eL body
      (.cast hR_cast (.sumOut {cycFin off q} (.cast (Finset.union_assoc _ _ _) (.mul eR fq))))
    have hFlank : GenInvTNEq (cycleInc n) Prem
        (.cast (by rw [hS2New]) (.cast hR_cast (.sumOut {cycFin off q} (.cast (Finset.union_assoc _ _ _) (.mul eR fq)))))
        (.cast (cycCut_right_legs off) (cycArc off cs 0 (q + 1) (by omega) hC2.2.1)) := by
      have c1 : GenInvTNEq (cycleInc n) Prem
          (.cast (by rw [hS2New]) (.cast hR_cast (.sumOut {cycFin off q} (.cast (Finset.union_assoc _ _ _) (.mul eR fq)))))
          (.cast (by rw [Finset.union_assoc, hR_cast, hS2New]) (.sumOut {cycFin off q} (.mul eR fq))) :=
        (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))
      have c2 : GenInvTNEq (cycleInc n) Prem (.mul eR fq)
          (.cast (by rw [cycCut_right_legs, cycInc_cycFin]; simp)
            (.mul (cycArc off cs 0 q hC1.1 hC1.2.1) (cycArc off cs (0 + q) 1 (by omega) (by omega)))) := by
        have hF1 : GenInvTNEq (cycleInc n) Prem fq
            (.cast (by simp [cycInc_cycFin]) (cycArc off cs (0 + q) 1 (by omega) (by omega))) := by
          dsimp only [cycArc]
          have hSub : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂),
              GenInvTNEq (cycleInc n) Prem (.factor (cycFin off x₁) (cs x₁))
                (.cast (by rw [hx, cycInc_cycFin]) (.cast (cycInc_cycFin off x₂) (.factor (cycFin off x₂) (cs x₂)))) := by
            intro x₁ x₂ hx; subst hx; exact (GenInvTNEq.cast_inv _ _).symm
          exact hSub q (0 + q) (by omega)
        exact ((GenInvTNEq.mul_congr (.refl _) hF1).trans
          ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans
          (.cast_cast _ _ _)
      have c3 := c1.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ c2).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      have hCat := (cycArc_concat (Prem := Prem) off cs q 1 0 hC1.1 (by omega) hC2.2.1).symm
      have hCatOut : ({cycFin off 0, cycFin off (0 + q)} ∪ {cycFin off (0 + q), cycFin off (0 + q + 1)}) \
          {cycFin off (0 + q)} = ({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off (q + 1)} :=
        (cycArc_concat_legs off 0 q 1 hC1.1 (by omega) hC2.2.1).trans (cycCut_right_legs off)
      have c4 := c3.trans (sumOut_cast_set (by simp : ({cycFin off q} : Finset (Fin n)) = {cycFin off (0 + q)})
        (by rw [show cycFin off q = cycFin off (0 + q) by simp]; exact hCatOut) hCatOut _)
      exact c4.trans ((GenInvTNEq.cast_cast (cycArc_concat_legs off 0 q 1 hC1.1 (by omega) hC2.2.1)
        (cycCut_right_legs off) _).symm.trans (.cast_congr _ hCat))
    exact (g2.trans ((GenInvTNEq.cast_congr _ g3).trans (.cast_cast _ _ _))).trans
      (g4.trans (.cast_congr hPullGoal (.genInv_congr _ _ _ _ (.refl _) (.refl _) hFlank)))
  -- Step 4: assemble outer `sumOut` chain!
  have hDisjOutQ : Disjoint ({cycFin off (q + 1), cycFin off (q + 1 + (p - (q + 1)))} : Finset (Fin n))
      {cycFin off q} := by
    rw [show q + 1 + (p - (q + 1)) = p by omega, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hQQ1, hPQ.symm⟩
  have hW_eq : ({cycFin off (q + 1)} : Finset (Fin n)) ∪ (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off q}) =
      {cycFin off q} ∪ (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off (q + 1)}) := by
    rw [← Finset.union_assoc, Finset.union_comm {cycFin off (q + 1)}, Finset.union_assoc,
        Finset.union_comm {cycFin off (q + 1)}, ← Finset.union_assoc,
        Finset.union_comm {cycFin off p}, Finset.union_assoc]
  unfold cycCutState
  have c1 := (GenInvTNEq.cast_congr (cycCut_total_legs off hC1.2.2.2.2.1)
    ((GenInvTNEq.sumOut_congr (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off q}) hMulOut).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
  have c2 := c1.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _))
  have hEmpty2 : ((cycleInc n (cycFin off q) ∪ {cycFin off (q + 1), cycFin off (q + 1 + (p - (q + 1)))}) ∪
      (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off q})) \
      (({cycFin off q} : Finset (Fin n)) ∪ (({cycFin off p} : Finset (Fin n)) ∪ {cycFin off (q + 1)})) = ∅ := by
    rw [← hW_eq, ← finset_sdiff_sdiff, Finset.union_sdiff_distrib, hDisjSandQ1.sdiff_eq_left, hOutLeg]
    exact cycCut_total_legs off hC1.2.2.2.2.1
  have c3 := c2.trans (sumOut_cast_set hW_eq _ hEmpty2 _)
  have c4 := c3.trans ((GenInvTNEq.cast_congr _ (.sumOut_split _ _ _)).trans (.cast_cast _ _ _))
  have c5 := (GenInvTNEq.sumOut_congr {cycFin off q} hRearr).trans (.sumOut_cast _ _ _)
  have c6 := GenInvTNEq.sumOut_mul_pull_left (inc := cycleInc n) (Prem := Prem)
    {cycFin off q} hDisjOutQ eOut' (.mul sand fq)
  have c7 := (GenInvTNEq.mul_congr (.refl eOut') hPullSand).trans (.mul_cast_right _ _ _)
  have cInner := c5.trans ((GenInvTNEq.cast_congr _ (c6.trans ((GenInvTNEq.cast_congr _ c7).trans
    (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
  exact c4.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ cInner).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))

/-- **Unit Left-Cut Slide (`cycCut_slideLeft`):** `(q, p' + 1) → (q, p')` whenever both cuts are legal. -/
private lemma cycCut_slideLeft {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (D : ℕ) (hD1 : 1 ≤ D) (hDn : D < n) (off : Fin n) (cs : ℕ → Bool) (bodyM : Bool)
    (q p' : ℕ) (hC1 : IsLegalStripCut n D q (p' + 1)) (hC2 : IsLegalStripCut n D q p') :
    GenInvTNEq (cycleInc n) Prem
      (cycCutState D hD1 hDn off cs bodyM q (p' + 1) hC1)
      (cycCutState D hD1 hDn off cs bodyM q p' hC2) := by
  have ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩ := hC1
  have ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩ := hC2
  have h0D : cycFin off 0 ≠ cycFin off D := cycFin_ne_of_lt off (by omega) (by omega)
  have hPD : cycFin off (p' + 1) ≠ cycFin off D := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have hP'D : cycFin off p' ≠ cycFin off D := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have h0Q : cycFin off 0 ≠ cycFin off q := cycFin_ne_of_lt off (by omega) (by omega)
  have hPQ : cycFin off (p' + 1) ≠ cycFin off q := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have hP'Q : cycFin off p' ≠ cycFin off q := (cycFin_ne_of_lt off (by omega) (by omega)).symm
  have hPP' : cycFin off p' ≠ cycFin off (p' + 1) := cycFin_ne_of_lt off (by omega) (by omega)
  let fp := TNExpr.factor (inc := cycleInc n) (cycFin off p') (cs p')
  let eOut' := cycArc off cs q (p' - q) (by omega) (by omega)
  let eL : TNExpr (cycleInc n) (({cycFin off (p' + 1)} : Finset (Fin n)) ∪ {cycFin off D}) :=
    .cast (cycCut_left_legs off hC1.2.2.1 hC1.2.2.2.1) (cycArc off cs (p' + 1) (n + D - (p' + 1)) (by omega) (by omega))
  let body : TNExpr (cycleInc n) (({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off D}) :=
    .cast (cycCut_body_legs off) (cycArc off (fun _ => bodyM) 0 D hD1 hDn)
  let eR : TNExpr (cycleInc n) (({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off q}) :=
    .cast (cycCut_right_legs off) (cycArc off cs 0 q hC1.1 hC1.2.1)
  let sand : TNExpr (cycleInc n) (({cycFin off (p' + 1)} : Finset (Fin n)) ∪ {cycFin off q}) :=
    .genInvContr (R := {cycFin off 0}) (C := {cycFin off D})
      (S₁ := {cycFin off (p' + 1)}) (S₂ := {cycFin off q})
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hPD)
      (Finset.disjoint_singleton.mpr h0Q) (Finset.disjoint_singleton.mpr hPQ)
      eL body eR
  -- Step 1: peel `fp` off the right of `cycArc off cs q (p' + 1 - q)` via `cycArc_concat (p' - q) 1`!
  have hOutLeg : ({cycFin off q, cycFin off (q + (p' - q))} ∪ cycleInc n (cycFin off p')) \ {cycFin off p'} =
      {cycFin off q, cycFin off (q + (p' + 1 - q))} := by
    have h := cycArc_concat_legs off q (p' - q) 1 (by omega) (by omega) (by omega)
    rw [show p' - q + 1 = p' + 1 - q by omega] at h
    have hp' : q + (p' - q) = p' := by omega
    calc ({cycFin off q, cycFin off (q + (p' - q))} ∪ cycleInc n (cycFin off p')) \ {cycFin off p'}
        = ({cycFin off q, cycFin off (q + (p' - q))} ∪ {cycFin off (q + (p' - q)), cycFin off (q + (p' - q) + 1)}) \
            {cycFin off (q + (p' - q))} := by rw [hp', cycInc_cycFin]
      _ = {cycFin off q, cycFin off (q + (p' + 1 - q))} := h
  have hOutSplit : GenInvTNEq (cycleInc n) Prem
      (cycArc off cs q (p' + 1 - q) (by omega) (by omega))
      (.cast hOutLeg (.sumOut {cycFin off p'} (.mul eOut' fp))) := by
    have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
        GenInvTNEq (cycleInc n) Prem (cycArc off cs q k₁ ha1 hb1)
          (.cast (by rw [hk]) (cycArc off cs q k₂ ha2 hb2)) := by
      intro k₁ k₂ hk _ _ _ _; subst hk; exact (GenInvTNEq.cast_rfl _).symm
    have h1 := (hAux (p' + 1 - q) ((p' - q) + 1) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((GenInvTNEq.cast_congr _ (cycArc_concat off cs (p' - q) 1 q (by omega) (by omega) (by omega))).trans
        (.cast_cast _ _ _))
    have hF1 : GenInvTNEq (cycleInc n) Prem (cycArc off cs (q + (p' - q)) 1 (by omega) (by omega))
        (.cast (by rw [show q + (p' - q) = p' by omega, cycInc_cycFin]) fp) := by
      dsimp only [cycArc]
      have hSub : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂),
          GenInvTNEq (cycleInc n) Prem (.cast (cycInc_cycFin off x₁) (.factor (cycFin off x₁) (cs x₁)))
            (.cast (by rw [hx, cycInc_cycFin]) (.factor (cycFin off x₂) (cs x₂))) := by
        intro x₁ x₂ hx; subst hx; exact .refl _
      exact hSub (q + (p' - q)) p' (by omega)
    have h2 := h1.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
      ((GenInvTNEq.mul_congr (.refl eOut') hF1).trans (.mul_cast_right _ _ _))).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
    exact h2.trans (sumOut_cast_set (by rw [show q + (p' - q) = p' by omega]) _ _ _)
  -- Step 2: pull `sumOut {p'}` out past `sand`!
  have hDisjSandP' : Disjoint (({cycFin off (p' + 1)} : Finset (Fin n)) ∪ {cycFin off q}) {cycFin off p'} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hPP', hP'Q⟩
  have hMulOut : GenInvTNEq (cycleInc n) Prem
      (.mul (cycArc off cs q (p' + 1 - q) (by omega) (by omega)) sand)
      (.cast (by rw [Finset.union_sdiff_distrib, hDisjSandP'.sdiff_eq_left, hOutLeg])
        (.sumOut {cycFin off p'} (.mul (.mul eOut' fp) sand))) := by
    have p1 := (GenInvTNEq.mul_congr hOutSplit (.refl sand)).trans (.mul_cast_left _ _ _)
    have p2 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_right (inc := cycleInc n) (Prem := Prem)
        {cycFin off p'} hDisjSandP' (.mul eOut' fp) sand).symm
    exact p1.trans ((GenInvTNEq.cast_congr _ p2).trans (.cast_cast _ _ _))
  -- Step 3: pull `fp` and `sumOut {p' + 1}` into the LEFT flank of `sand`!
  have hUC : Disjoint (cycleInc n (cycFin off p')) {cycFin off D} := by
    rw [cycInc_cycFin, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hP'D.symm, hPD.symm⟩
  have hUS2 : Disjoint (cycleInc n (cycFin off p')) {cycFin off q} := by
    rw [cycInc_cycFin, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hP'Q.symm, hPQ.symm⟩
  have hS1New : (cycleInc n (cycFin off p') ∪ ({cycFin off (p' + 1)} : Finset (Fin n))) \ {cycFin off (p' + 1)} =
      {cycFin off p'} := by
    rw [cycInc_cycFin]
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl) | rfl, hne⟩
      · rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
    · rintro rfl; exact ⟨Or.inl (Or.inl rfl), hPP'⟩
  have hPullSand : GenInvTNEq (cycleInc n) Prem
      (.sumOut {cycFin off (p' + 1)} (.mul fp sand))
      (.cast (by
        rw [cycInc_cycFin]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), hPP'⟩
          · exact ⟨Or.inr (Or.inr rfl), hPQ.symm⟩
        · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact absurd rfl hne
          · exact Or.inr rfl)
        (.genInvContr (R := {cycFin off 0}) (C := {cycFin off D})
          (S₁ := {cycFin off p'}) (S₂ := {cycFin off q})
          (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hP'D)
          (Finset.disjoint_singleton.mpr h0Q) (Finset.disjoint_singleton.mpr hP'Q)
          (.cast (cycCut_left_legs off hC2.2.2.1 hC2.2.2.2.1) (cycArc off cs p' (n + D - p') (by omega) (by omega)))
          body eR)) := by
    have g1 := GenInvTNEq.genInv_mul_left (inc := cycleInc n) (Prem := Prem)
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr hPD)
      (Finset.disjoint_singleton.mpr h0Q) (Finset.disjoint_singleton.mpr hPQ)
      hUC hUS2 fp eL body eR
    have g2 := (GenInvTNEq.sumOut_congr {cycFin off (p' + 1)} g1).trans (.sumOut_cast _ _ _)
    have g3 := GenInvTNEq.genInv_sumOut_left (inc := cycleInc n) (Prem := Prem)
      (Finset.disjoint_singleton.mpr h0D)
      (Finset.disjoint_union_left.mpr ⟨hUC, Finset.disjoint_singleton.mpr hPD⟩)
      (Finset.disjoint_singleton.mpr h0Q)
      (Finset.disjoint_union_left.mpr ⟨hUS2, Finset.disjoint_singleton.mpr hPQ⟩)
      {cycFin off (p' + 1)} (Finset.disjoint_singleton.mpr hPD) (Finset.disjoint_singleton.mpr hPQ)
      (.cast (Finset.union_assoc _ _ _).symm (.mul fp eL)) body eR
    have hL_cast : ((cycleInc n (cycFin off p') ∪ ({cycFin off (p' + 1)} : Finset (Fin n))) ∪ {cycFin off D}) \
          {cycFin off (p' + 1)} =
        ((cycleInc n (cycFin off p') ∪ ({cycFin off (p' + 1)} : Finset (Fin n))) \ {cycFin off (p' + 1)}) ∪
          {cycFin off D} := by
      rw [Finset.union_sdiff_distrib, (Finset.disjoint_singleton.mpr hPD.symm).sdiff_eq_left]
    have hPullGoal : ({cycFin off p'} : Finset (Fin n)) ∪ {cycFin off q} =
        (cycleInc n (cycFin off p') ∪ ({cycFin off (p' + 1)} ∪ {cycFin off q})) \ {cycFin off (p' + 1)} := by
      rw [cycInc_cycFin]; ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inl (Or.inl rfl), hPP'⟩
        · exact ⟨Or.inr (Or.inr rfl), hPQ.symm⟩
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact absurd rfl hne
        · exact Or.inr rfl
    have g4 := genInvContr_cast_S1 (inc := cycleInc n) (Prem := Prem) hS1New
      (Finset.disjoint_singleton.mpr h0D)
      (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_union_left.mpr ⟨hUC, Finset.disjoint_singleton.mpr hPD⟩))
      (Finset.disjoint_singleton.mpr h0Q)
      (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_union_left.mpr ⟨hUS2, Finset.disjoint_singleton.mpr hPQ⟩))
      (Finset.disjoint_singleton.mpr hP'D) (Finset.disjoint_singleton.mpr hP'Q)
      (by rw [hS1New]; exact hPullGoal) hPullGoal
      (.cast hL_cast (.sumOut {cycFin off (p' + 1)} (.cast (Finset.union_assoc _ _ _).symm (.mul fp eL))))
      body eR
    have hFlank : GenInvTNEq (cycleInc n) Prem
        (.cast (by rw [hS1New]) (.cast hL_cast (.sumOut {cycFin off (p' + 1)} (.cast (Finset.union_assoc _ _ _).symm (.mul fp eL)))))
        (.cast (cycCut_left_legs off hC2.2.2.1 hC2.2.2.2.1) (cycArc off cs p' (n + D - p') (by omega) (by omega))) := by
      have c1 : GenInvTNEq (cycleInc n) Prem
          (.cast (by rw [hS1New]) (.cast hL_cast (.sumOut {cycFin off (p' + 1)} (.cast (Finset.union_assoc _ _ _).symm (.mul fp eL)))))
          (.cast (by rw [← Finset.union_assoc, hL_cast, hS1New]) (.sumOut {cycFin off (p' + 1)} (.mul fp eL))) :=
        (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))
      have c2 : GenInvTNEq (cycleInc n) Prem (.mul fp eL)
          (.cast (by rw [cycCut_left_legs off hC1.2.2.1 hC1.2.2.2.1])
            (.mul fp (cycArc off cs (p' + 1) (n + D - (p' + 1)) (by omega) (by omega)))) :=
        .mul_cast_right _ _ _
      have c3 := c1.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ c2).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n + D - (p' + 1) ≠ 0)
      have hTail : GenInvTNEq (cycleInc n) Prem
          (cycArc off cs (p' + 1) (n + D - (p' + 1)) (by omega) (by omega))
          (.cast (by rw [hm]) (cycArc off cs (p' + 1) (m + 1) (by omega) (by omega))) := by
        have hA : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
            GenInvTNEq (cycleInc n) Prem (cycArc off cs (p' + 1) k₁ ha1 hb1)
              (.cast (by rw [hk]) (cycArc off cs (p' + 1) k₂ ha2 hb2)) := by
          intro k₁ k₂ hk _ _ _ _; subst hk; exact (GenInvTNEq.cast_rfl _).symm
        exact hA (n + D - (p' + 1)) (m + 1) hm _ _ _ _
      have c4 := c3.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
        ((GenInvTNEq.mul_congr (.refl fp) hTail).trans (.mul_cast_right _ _ _))).trans
          (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      have hStep : GenInvTNEq (cycleInc n) Prem
          (S := ({cycFin off p'} : Finset (Fin n)) ∪ {cycFin off D})
          (.cast (by
              rw [cycArc_step_legs off p' (m + 1) (by omega) (by omega), show m + 1 + 1 = n + D - p' by omega]
              exact cycCut_left_legs off hC2.2.2.1 hC2.2.2.2.1)
            (.sumOut {cycFin off (p' + 1)} (.mul fp (cycArc off cs (p' + 1) (m + 1) (by omega) (by omega)))))
          (.cast (by
              rw [show m + 2 = n + D - p' by omega]
              exact cycCut_left_legs off hC2.2.2.1 hC2.2.2.2.1)
            (cycArc off cs p' (m + 2) (by omega) (by omega))) := by
        dsimp only [cycArc]; exact (GenInvTNEq.cast_cast _ _ _).symm
      have hBack : GenInvTNEq (cycleInc n) Prem
          (.cast (by
              rw [show m + 2 = n + D - p' by omega]
              exact cycCut_left_legs off hC2.2.2.1 hC2.2.2.2.1)
            (cycArc off cs p' (m + 2) (by omega) (by omega)))
          (.cast (cycCut_left_legs off hC2.2.2.1 hC2.2.2.2.1) (cycArc off cs p' (n + D - p') (by omega) (by omega))) := by
        have hA : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n)
            (hc1 : {cycFin off p', cycFin off (p' + k₁)} = ({cycFin off p'} : Finset (Fin n)) ∪ {cycFin off D})
            (hc2 : {cycFin off p', cycFin off (p' + k₂)} = ({cycFin off p'} : Finset (Fin n)) ∪ {cycFin off D}),
            GenInvTNEq (cycleInc n) Prem (.cast hc1 (cycArc off cs p' k₁ ha1 hb1))
              (.cast hc2 (cycArc off cs p' k₂ ha2 hb2)) := by
          intro k₁ k₂ hk _ _ _ _ _ _; subst hk; exact .refl _
        exact hA (m + 2) (n + D - p') (by omega) _ _ _ _ _ _
      exact c4.trans (hStep.trans hBack)
    exact (g2.trans ((GenInvTNEq.cast_congr _ g3).trans (.cast_cast _ _ _))).trans
      (g4.trans (.cast_congr hPullGoal (.genInv_congr _ _ _ _ hFlank (.refl _) (.refl _))))
  -- Step 4: assemble outer `sumOut` chain!
  have hDisjOutP1 : Disjoint ({cycFin off q, cycFin off (q + (p' - q))} : Finset (Fin n))
      {cycFin off (p' + 1)} := by
    rw [show q + (p' - q) = p' by omega, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hPQ, hPP'.symm⟩
  have hW_eq : ({cycFin off p'} : Finset (Fin n)) ∪ (({cycFin off (p' + 1)} : Finset (Fin n)) ∪ {cycFin off q}) =
      {cycFin off (p' + 1)} ∪ (({cycFin off p'} : Finset (Fin n)) ∪ {cycFin off q}) :=
    Finset.union_left_comm _ _ _
  unfold cycCutState
  have c1 := (GenInvTNEq.cast_congr (cycCut_total_legs off hC1.2.2.2.2.1)
    ((GenInvTNEq.sumOut_congr (({cycFin off (p' + 1)} : Finset (Fin n)) ∪ {cycFin off q}) hMulOut).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
  have c2 := c1.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _))
  have hEmpty2 : (({cycFin off q, cycFin off (q + (p' - q))} ∪ cycleInc n (cycFin off p')) ∪
      (({cycFin off (p' + 1)} : Finset (Fin n)) ∪ {cycFin off q})) \
      (({cycFin off (p' + 1)} : Finset (Fin n)) ∪ (({cycFin off p'} : Finset (Fin n)) ∪ {cycFin off q})) = ∅ := by
    rw [← hW_eq, ← finset_sdiff_sdiff, Finset.union_sdiff_distrib, hDisjSandP'.sdiff_eq_left, hOutLeg]
    exact cycCut_total_legs off hC1.2.2.2.2.1
  have c3 := c2.trans (sumOut_cast_set hW_eq _ hEmpty2 _)
  have c4 := c3.trans ((GenInvTNEq.cast_congr _ (.sumOut_split _ _ _)).trans (.cast_cast _ _ _))
  have c5 := (GenInvTNEq.sumOut_congr (Prem := Prem) {cycFin off (p' + 1)} (.mul_assoc eOut' fp sand)).trans (.sumOut_cast _ _ _)
  have c6 := GenInvTNEq.sumOut_mul_pull_left (inc := cycleInc n) (Prem := Prem)
    {cycFin off (p' + 1)} hDisjOutP1 eOut' (.mul fp sand)
  have c7 := (GenInvTNEq.mul_congr (.refl eOut') hPullSand).trans (.mul_cast_right _ _ _)
  have cInner := c5.trans ((GenInvTNEq.cast_congr _ (c6.trans ((GenInvTNEq.cast_congr _ c7).trans
    (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
  exact c4.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ cInner).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))

/-- **Cut-Graph Connectivity (`cycCut_slide`):**
Any two legal cuts `(q₁, p₁)` and `(q₂, p₂)` on `C_n` (`n ≥ 3`, `1 ≤ D < n`) are provably equal
in `GenInvTNEq` by a Manhattan-distance-decreasing chain of unit slides! -/
private lemma cycCut_slide {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 3 ≤ n) (D : ℕ) (hD1 : 1 ≤ D) (hDn : D < n) (off : Fin n) (cs : ℕ → Bool) (bodyM : Bool) :
    ∀ (d : ℕ) (q₁ p₁ q₂ p₂ : ℕ) (hC1 : IsLegalStripCut n D q₁ p₁) (hC2 : IsLegalStripCut n D q₂ p₂),
      (q₁ - q₂) + (q₂ - q₁) + (p₁ - p₂) + (p₂ - p₁) ≤ d →
      GenInvTNEq (cycleInc n) Prem
        (cycCutState D hD1 hDn off cs bodyM q₁ p₁ hC1)
        (cycCutState D hD1 hDn off cs bodyM q₂ p₂ hC2) := by
  intro d; induction d with
  | zero =>
    intro q₁ p₁ q₂ p₂ hC1 hC2 hd
    have hq : q₁ = q₂ := by omega
    have hp : p₁ = p₂ := by omega
    subst hq; subst hp; exact .refl _
  | succ d ih =>
    intro q₁ p₁ q₂ p₂ hC1 hC2 hd
    rcases hC1 with ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩
    rcases hC2 with ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩
    by_cases hqLt : q₁ < q₂
    · by_cases hGap : q₁ + 1 < p₁
      · have hMid : IsLegalStripCut n D (q₁ + 1) p₁ := ⟨by omega, by omega, hp1a, hp1b, hGap, by omega⟩
        exact (cycCut_slideRight D hD1 hDn off cs bodyM q₁ p₁ ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩ hMid).trans
          (ih (q₁ + 1) p₁ q₂ p₂ hMid ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩ (by omega))
      · have hMid : IsLegalStripCut n D q₁ (p₁ + 1) := ⟨hq1a, hq1b, by omega, by omega, by omega, by omega⟩
        exact (cycCut_slideLeft D hD1 hDn off cs bodyM q₁ p₁ hMid ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩).symm.trans
          (ih q₁ (p₁ + 1) q₂ p₂ hMid ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩ (by omega))
    · by_cases hqGt : q₂ < q₁
      · by_cases hGap : p₁ < (q₁ - 1) + n
        · have hMid : IsLegalStripCut n D (q₁ - 1) p₁ := ⟨by omega, by omega, hp1a, hp1b, by omega, hGap⟩
          have hStep := cycCut_slideRight (Prem := Prem) D hD1 hDn off cs bodyM (q₁ - 1) p₁ hMid
            (by rw [show q₁ - 1 + 1 = q₁ by omega]; exact ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩)
          have hSubQ : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (h1 : IsLegalStripCut n D a₁ p₁) (h2 : IsLegalStripCut n D a₂ p₁),
              GenInvTNEq (cycleInc n) Prem
                (cycCutState D hD1 hDn off cs bodyM a₁ p₁ h1)
                (cycCutState D hD1 hDn off cs bodyM a₂ p₁ h2) := by
            intro a₁ a₂ ha _ _; subst ha; exact .refl _
          exact ((hSubQ q₁ (q₁ - 1 + 1) (by omega) _ _).trans hStep.symm).trans
            (ih (q₁ - 1) p₁ q₂ p₂ hMid ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩ (by omega))
        · have hMid : IsLegalStripCut n D q₁ (p₁ - 1) := ⟨hq1a, hq1b, by omega, by omega, by omega, by omega⟩
          have hStep := cycCut_slideLeft (Prem := Prem) D hD1 hDn off cs bodyM q₁ (p₁ - 1)
            (by rw [show p₁ - 1 + 1 = p₁ by omega]; exact ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩) hMid
          have hSubP : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (h1 : IsLegalStripCut n D q₁ a₁) (h2 : IsLegalStripCut n D q₁ a₂),
              GenInvTNEq (cycleInc n) Prem
                (cycCutState D hD1 hDn off cs bodyM q₁ a₁ h1)
                (cycCutState D hD1 hDn off cs bodyM q₁ a₂ h2) := by
            intro a₁ a₂ ha _ _; subst ha; exact .refl _
          exact ((hSubP p₁ (p₁ - 1 + 1) (by omega) _ _).trans hStep).trans
            (ih q₁ (p₁ - 1) q₂ p₂ hMid ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩ (by omega))
      · by_cases hpLt : p₁ < p₂
        · have hMid : IsLegalStripCut n D q₁ (p₁ + 1) := ⟨hq1a, hq1b, by omega, by omega, by omega, by omega⟩
          exact (cycCut_slideLeft D hD1 hDn off cs bodyM q₁ p₁ hMid ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩).symm.trans
            (ih q₁ (p₁ + 1) q₂ p₂ hMid ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩ (by omega))
        · by_cases hpGt : p₂ < p₁
          · have hMid : IsLegalStripCut n D q₁ (p₁ - 1) := ⟨hq1a, hq1b, by omega, by omega, by omega, by omega⟩
            have hStep := cycCut_slideLeft (Prem := Prem) D hD1 hDn off cs bodyM q₁ (p₁ - 1)
              (by rw [show p₁ - 1 + 1 = p₁ by omega]; exact ⟨hq1a, hq1b, hp1a, hp1b, hqp1a, hqp1b⟩) hMid
            have hSubP : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (h1 : IsLegalStripCut n D q₁ a₁) (h2 : IsLegalStripCut n D q₁ a₂),
                GenInvTNEq (cycleInc n) Prem
                  (cycCutState D hD1 hDn off cs bodyM q₁ a₁ h1)
                  (cycCutState D hD1 hDn off cs bodyM q₁ a₂ h2) := by
              intro a₁ a₂ ha _ _; subst ha; exact .refl _
            exact ((hSubP p₁ (p₁ - 1 + 1) (by omega) _ _).trans hStep).trans
              (ih q₁ (p₁ - 1) q₂ p₂ hMid ⟨hq2a, hq2b, hp2a, hp2b, hqp2a, hqp2b⟩ (by omega))
          · have hq : q₁ = q₂ := by omega
            have hp : p₁ = p₂ := by omega
            subst hq; subst hp; exact .refl _

private lemma finsetProdExpr_mul_disjoint {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {A B C : Finset E} (hDisj : Disjoint A B) (hUnion : A ∪ B = C) (b : Bool) :
    GenInvTNEq inc Prem
      (.mul (finsetProdExpr inc A b) (finsetProdExpr inc B b))
      (.cast (by rw [← Finset.union_biUnion, hUnion]) (finsetProdExpr inc C b)) := by
  have hPerm : (A.toList ++ B.toList).Perm C.toList :=
    (List.perm_ext_iff_of_nodup
      (by
        rw [List.nodup_append]
        refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun e h1 e' h2 hEq => ?_⟩
        exact Finset.disjoint_left.mp hDisj (Finset.mem_toList.mp h1) (hEq ▸ Finset.mem_toList.mp h2))
      (Finset.nodup_toList _)).mpr fun e => by
      simp only [List.mem_append, Finset.mem_toList, ← hUnion, Finset.mem_union]
  have h1 := (listProdExprMixed_const (inc := inc) (Prem := Prem) b A.toList).symm
  have h2 := (listProdExprMixed_const (inc := inc) (Prem := Prem) b B.toList).symm
  have hApp := (listProdExprMixed_append (inc := inc) (Prem := Prem) (fun _ => b) A.toList B.toList).symm
  have hP := listProdExprMixed_perm (inc := inc) (Prem := Prem) (fun _ => b) hPerm
  have hC := listProdExprMixed_const (inc := inc) (Prem := Prem) b C.toList
  have hA : A.toList.toFinset.biUnion inc = A.biUnion inc := by rw [Finset.toList_toFinset]
  have hB : B.toList.toFinset.biUnion inc = B.biUnion inc := by rw [Finset.toList_toFinset]
  unfold finsetProdExpr
  have m1 : GenInvTNEq inc Prem
      (.mul (.cast hA (listProdExpr inc b A.toList)) (.cast hB (listProdExpr inc b B.toList)))
      (.cast (by rw [hA, hB])
        (.mul (listProdExprMixed inc (fun _ => b) A.toList)
              (listProdExprMixed inc (fun _ => b) B.toList))) :=
    ((GenInvTNEq.mul_congr (.cast_congr hA h1) (.cast_congr hB h2)).trans
      ((GenInvTNEq.mul_cast_left hA _ _).trans (.cast_congr _ (.mul_cast_right hB _ _)))).trans
      (.cast_cast _ _ _)
  have m3 : GenInvTNEq inc Prem
      (.mul (.cast hA (listProdExpr inc b A.toList)) (.cast hB (listProdExpr inc b B.toList)))
      (.cast (by rw [List.toFinset_append, Finset.union_biUnion, hA, hB])
        (listProdExprMixed inc (fun _ => b) (A.toList ++ B.toList))) :=
    m1.trans ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ hApp))
  exact (m3.trans ((GenInvTNEq.cast_congr _ (hP.trans (.cast_congr _ hC))).trans (.cast_cast _ _ _))).trans
    (GenInvTNEq.cast_cast _ _ _).symm

/-- At the initial/final cut `(D, n)` with constant coloring `b` and `bodyM = b`, `cycCutState`
collapses via `genInv_self` to `fullExpr (cycleInc n) b`! -/
private lemma cycCutState_init_eq_full {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (D : ℕ) (hD1 : 1 ≤ D) (hDn : D < n) (off : Fin n) (b : Bool)
    (hCut : IsLegalStripCut n D D n) :
    GenInvTNEq (cycleInc n) Prem
      (cycCutState D hD1 hDn off (fun _ => b) b D n hCut)
      (fullExpr (cycleInc n) b) := by
  have h0D : cycFin off 0 ≠ cycFin off D := cycFin_ne_of_lt off (by omega) (by omega)
  let body : TNExpr (cycleInc n) (({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off D}) :=
    .cast (cycCut_body_legs off) (cycArc off (fun _ => b) 0 D hD1 hDn)
  -- Step 1: left flank `cycArc off (fun _ => b) n (n + D - n)` = `body` via `cycArc_shift_n`!
  have hL : GenInvTNEq (cycleInc n) Prem
      (.cast (cycCut_left_legs off hCut.2.2.1 hCut.2.2.2.1)
        (cycArc off (fun _ => b) n (n + D - n) (by omega) (by omega)))
      (.cast (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]) body) := by
    have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ha1 : 1 ≤ k₁) (hb1 : k₁ < n) (ha2 : 1 ≤ k₂) (hb2 : k₂ < n),
        GenInvTNEq (cycleInc n) Prem (cycArc off (fun _ => b) n k₁ ha1 hb1)
          (.cast (by rw [hk]) (cycArc off (fun _ => b) n k₂ ha2 hb2)) := by
      intro k₁ k₂ hk _ _ _ _; subst hk; exact (GenInvTNEq.cast_rfl _).symm
    have h1 := (GenInvTNEq.cast_congr (cycCut_left_legs off hCut.2.2.1 hCut.2.2.2.1)
      (hAux (n + D - n) D (by omega) (by omega) (by omega) hD1 hDn)).trans
      (.cast_cast _ _ _)
    have hSh := cycArc_shift_n (Prem := Prem) off b D 0 hD1 hDn
    have h2 : GenInvTNEq (cycleInc n) Prem
        (.cast (by
            rw [show n + D = D + n by omega, cycFin_add_n,
                show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]
            ext l; simp)
          (cycArc off (fun _ => b) n D hD1 hDn))
        body := by
      have hSub : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂)
          (hc1 : {cycFin off x₁, cycFin off (x₁ + D)} = ({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off D})
          (hc2 : {cycFin off x₂, cycFin off (x₂ + D)} = ({cycFin off 0} : Finset (Fin n)) ∪ {cycFin off D}),
          GenInvTNEq (cycleInc n) Prem (.cast hc1 (cycArc off (fun _ => b) x₁ D hD1 hDn))
            (.cast hc2 (cycArc off (fun _ => b) x₂ D hD1 hDn)) := by
        intro x₁ x₂ hx _ _; subst hx; exact .refl _
      exact (hSub n (0 + n) (by omega) _ _).trans
        ((GenInvTNEq.cast_cast _ (cycCut_body_legs off) _).symm.trans (.cast_congr _ hSh))
    exact h1.trans ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ h2))
  -- Step 2: collapse `genInvContr` via `genInv_self`!
  unfold cycCutState
  have hS1eq : ({cycFin off n} : Finset (Fin n)) = {cycFin off 0} := by
    rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]
  have hCol : GenInvTNEq (cycleInc n) Prem
      (.genInvContr (R := {cycFin off 0}) (C := {cycFin off D})
        (S₁ := {cycFin off n}) (S₂ := {cycFin off D})
        (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]; exact h0D))
        (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]; exact h0D))
        (.cast (cycCut_left_legs off hCut.2.2.1 hCut.2.2.2.1) (cycArc off (fun _ => b) n (n + D - n) (by omega) (by omega)))
        body (.cast (cycCut_right_legs off) (cycArc off (fun _ => b) 0 D hD1 hDn)))
      (.cast (by rw [hS1eq]) body) := by
    have g1 := genInvContr_cast_S1 (inc := cycleInc n) (Prem := Prem) hS1eq
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]; exact h0D))
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]; exact h0D))
      (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr h0D)
      rfl (by rw [hS1eq])
      (.cast (cycCut_left_legs off hCut.2.2.1 hCut.2.2.2.1) (cycArc off (fun _ => b) n (n + D - n) (by omega) (by omega)))
      body (.cast (cycCut_right_legs off) (cycArc off (fun _ => b) 0 D hD1 hDn))
    have g2 : GenInvTNEq (cycleInc n) Prem
        (.cast (by rw [hS1eq]) (.cast (cycCut_left_legs off hCut.2.2.1 hCut.2.2.2.1)
          (cycArc off (fun _ => b) n (n + D - n) (by omega) (by omega))))
        body :=
      (GenInvTNEq.cast_congr _ hL).trans (.cast_inv _ _)
    exact (GenInvTNEq.cast_rfl _).symm.trans (g1.trans (.cast_congr _
      ((GenInvTNEq.genInv_congr _ _ _ _ g2 (.refl body) (.refl body)).trans (.genInv_self _ body))))
  -- Step 3: combine `cycArc off (fun _ => b) D (n - D)` and `cycArc off (fun _ => b) 0 D` into `fullExpr`!
  let a1 : OpenArc n := ⟨cycFin off D, n - D, by omega, by omega⟩
  let a2 : OpenArc n := ⟨cycFin off 0, D, hD1, hDn⟩
  have hSub1 : a1.arcBoundary ⊆ a1.arcFactors.biUnion (cycleInc n) := by
    rw [← boundaryLegs_openArc (by omega : 2 ≤ n) a1]; exact boundaryLegs_subset_biUnion _ _
  have hSub2 : a2.arcBoundary ⊆ a2.arcFactors.biUnion (cycleInc n) := by
    rw [← boundaryLegs_openArc (by omega : 2 ≤ n) a2]; exact boundaryLegs_subset_biUnion _ _
  have hPart : Disjoint a1.arcFactors a2.arcFactors ∧ a1.arcFactors ∪ a2.arcFactors = Finset.univ := by
    constructor
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨t1, ht1, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨t2, ht2, hEq⟩
      have h1 := Finset.mem_range.mp ht1; have h2 := Finset.mem_range.mp ht2
      dsimp only [a1, a2] at h1 h2 hEq
      rw [← cycFin_add, ← cycFin_add] at hEq
      exact cycFin_ne_of_lt off (by omega : 0 + t2 < D + t1) (by omega) hEq
    · ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true, a1, a2, OpenArc.arcFactors,
        Finset.mem_image, Finset.mem_range]
      set k := (e - off).val
      have hk : k < n := (e - off).2
      have hek : off + finNat n k = e := by rw [finNat_val_eq]; abel
      by_cases hkd : k < D
      · exact Or.inr ⟨k, hkd, by simpa [cycFin] using hek⟩
      · exact Or.inl ⟨k - D, by omega, by rw [← cycFin_add]; simpa [cycFin, show D + (k - D) = k by omega] using hek⟩
  have hDisjW1 : Disjoint (a1.arcFactors.biUnion (cycleInc n) \ a1.arcBoundary) a2.arcBoundary := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    have hBd : a1.arcBoundary = a2.arcBoundary := by
      simp only [a1, a2, OpenArc.arcBoundary, OpenArc.arcEnd]
      rw [← cycFin_add, show D + (n - D) = n by omega, show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0,
          ← cycFin_add, zero_add]
      ext x; simp; tauto
    exact (Finset.mem_sdiff.mp hl1).2 (hBd ▸ hl2)
  have hDisjA1W2 : Disjoint (a1.arcFactors.biUnion (cycleInc n)) (a2.arcFactors.biUnion (cycleInc n) \ a2.arcBoundary) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    rcases Finset.mem_sdiff.mp hl2 with ⟨hl2U, hl2NotBd⟩
    rcases Finset.mem_biUnion.mp hl1 with ⟨e1, he1, hle1⟩
    have he1Not2 : e1 ∉ a2.arcFactors := Finset.disjoint_left.mp hPart.1 he1
    have hBd2 : l ∈ boundaryLegs (cycleInc n) a2.arcFactors := by
      simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_biUnion.mp hl2U with ⟨e2, he2, hle2⟩
      exact ⟨⟨e2, he2, hle2⟩, ⟨e1, he1Not2, hle1⟩⟩
    rw [boundaryLegs_openArc (by omega : 2 ≤ n) a2] at hBd2
    exact hl2NotBd hBd2
  have hProdFull : GenInvTNEq (cycleInc n) Prem
      (.mul (finsetProdExpr (cycleInc n) a1.arcFactors b) (finsetProdExpr (cycleInc n) a2.arcFactors b))
      (.cast (by rw [← Finset.union_biUnion, hPart.2]) (finsetProdExpr (cycleInc n) Finset.univ b)) :=
    finsetProdExpr_mul_disjoint hPart.1 hPart.2 b
  have hW_all : (a2.arcFactors.biUnion (cycleInc n) \ a2.arcBoundary) ∪
      ((a1.arcFactors.biUnion (cycleInc n) \ a1.arcBoundary) ∪
        (({cycFin off n} : Finset (Fin n)) ∪ {cycFin off D})) =
      (Finset.univ : Finset (Fin n)).biUnion (cycleInc n) \ ∅ := by
    have h1 : cycFin off n = cycFin off 0 := by simpa using cycFin_add_n off 0
    have hBd1 : a1.arcBoundary = {cycFin off D, cycFin off 0} := by
      simp only [a1, OpenArc.arcBoundary, OpenArc.arcEnd]
      rw [← cycFin_add, show D + (n - D) = n by omega, h1]
    have hBd2 : a2.arcBoundary = {cycFin off 0, cycFin off D} := by
      simp only [a2, OpenArc.arcBoundary, OpenArc.arcEnd]
      rw [← cycFin_add, zero_add]
    have h0Mem : cycFin off 0 ∈ a2.arcFactors.biUnion (cycleInc n) :=
      hSub2 (by rw [hBd2]; simp)
    have hDMem : cycFin off D ∈ a2.arcFactors.biUnion (cycleInc n) :=
      hSub2 (by rw [hBd2]; simp)
    rw [← hPart.2, Finset.union_biUnion, Finset.sdiff_empty, h1, hBd1, hBd2]
    ext l
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hl2, _⟩ | ⟨hl1, _⟩ | (rfl | rfl))
      · exact Or.inr hl2
      · exact Or.inl hl1
      · exact Or.inr h0Mem
      · exact Or.inr hDMem
    · intro hl
      by_cases h0 : l = cycFin off 0
      · exact Or.inr (Or.inr (Or.inl h0))
      · by_cases hD' : l = cycFin off D
        · exact Or.inr (Or.inr (Or.inr hD'))
        · rcases hl with hl1 | hl2
          · exact Or.inr (Or.inl ⟨hl1, by push Not; exact ⟨hD', h0⟩⟩)
          · exact Or.inl ⟨hl2, by push Not; exact ⟨h0, hD'⟩⟩
  have e1 := cycArc_eq_subExpr (Prem := Prem) off b (n - D) D (by omega) (by omega)
  have e2 := cycArc_eq_subExpr (Prem := Prem) off b D 0 hD1 hDn
  have hCol2 : GenInvTNEq (cycleInc n) Prem
      (.genInvContr (R := {cycFin off 0}) (C := {cycFin off D})
        (S₁ := {cycFin off n}) (S₂ := {cycFin off D})
        (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]; exact h0D))
        (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]; exact h0D))
        (.cast (cycCut_left_legs off hCut.2.2.1 hCut.2.2.2.1) (cycArc off (fun _ => b) n (n + D - n) (by omega) (by omega)))
        body (.cast (cycCut_right_legs off) (cycArc off (fun _ => b) 0 D hD1 hDn)))
      (.cast (by simp only [a2, OpenArc.arcBoundary, OpenArc.arcEnd, ← cycFin_add, zero_add]; rw [hS1eq]; ext l; simp)
        (subExpr (cycleInc n) a2.arcFactors a2.arcBoundary hSub2 b)) :=
    hCol.trans ((GenInvTNEq.cast_congr _ (.cast_congr _ e2)).trans
      ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))
  have hMulSub : GenInvTNEq (cycleInc n) Prem
      (.mul (cycArc off (fun _ => b) D (n - D) (by omega) (by omega))
        (.genInvContr (R := {cycFin off 0}) (C := {cycFin off D})
          (S₁ := {cycFin off n}) (S₂ := {cycFin off D})
          (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]; exact h0D))
          (Finset.disjoint_singleton.mpr h0D) (Finset.disjoint_singleton.mpr (by rw [show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0]; exact h0D))
          (.cast (cycCut_left_legs off hCut.2.2.1 hCut.2.2.2.1) (cycArc off (fun _ => b) n (n + D - n) (by omega) (by omega)))
          body (.cast (cycCut_right_legs off) (cycArc off (fun _ => b) 0 D hD1 hDn))))
      (.cast (by
          simp only [a1, a2, OpenArc.arcBoundary, OpenArc.arcEnd, ← cycFin_add, zero_add]
          rw [hS1eq]; ext l; simp [show D + (n - D) = n by omega, show cycFin off n = cycFin off 0 by simpa using cycFin_add_n off 0])
        (.mul (subExpr (cycleInc n) a1.arcFactors a1.arcBoundary hSub1 b)
              (subExpr (cycleInc n) a2.arcFactors a2.arcBoundary hSub2 b))) :=
    ((GenInvTNEq.mul_congr e1 hCol2).trans
      ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
  have s1 := (GenInvTNEq.cast_congr (cycCut_total_legs off hCut.2.2.2.2.1)
    ((GenInvTNEq.sumOut_congr (({cycFin off n} : Finset (Fin n)) ∪ {cycFin off D}) hMulSub).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
  have s2 : GenInvTNEq (cycleInc n) Prem
      (.mul (subExpr (cycleInc n) a1.arcFactors a1.arcBoundary hSub1 b)
            (subExpr (cycleInc n) a2.arcFactors a2.arcBoundary hSub2 b))
      (.cast (by
          rw [Finset.union_sdiff_distrib, hDisjA1W2.sdiff_eq_left, Finset.sdiff_sdiff_eq_self hSub2,
              Finset.union_sdiff_distrib, hDisjW1.symm.sdiff_eq_left, Finset.sdiff_sdiff_eq_self hSub1])
        (.sumOut (a1.arcFactors.biUnion (cycleInc n) \ a1.arcBoundary)
          (.sumOut (a2.arcFactors.biUnion (cycleInc n) \ a2.arcBoundary)
            (.mul (finsetProdExpr (cycleInc n) a1.arcFactors b) (finsetProdExpr (cycleInc n) a2.arcFactors b))))) := by
    unfold subExpr
    have q1 := (GenInvTNEq.mul_cast_left (inc := cycleInc n) (Prem := Prem) (Finset.sdiff_sdiff_eq_self hSub1)
        (.sumOut (a1.arcFactors.biUnion (cycleInc n) \ a1.arcBoundary) (finsetProdExpr (cycleInc n) a1.arcFactors b))
        (.cast (Finset.sdiff_sdiff_eq_self hSub2)
          (.sumOut (a2.arcFactors.biUnion (cycleInc n) \ a2.arcBoundary) (finsetProdExpr (cycleInc n) a2.arcFactors b)))).trans
      (.cast_congr _ (.mul_cast_right (Finset.sdiff_sdiff_eq_self hSub2)
        (.sumOut (a1.arcFactors.biUnion (cycleInc n) \ a1.arcBoundary) (finsetProdExpr (cycleInc n) a1.arcFactors b))
        (.sumOut (a2.arcFactors.biUnion (cycleInc n) \ a2.arcBoundary) (finsetProdExpr (cycleInc n) a2.arcFactors b))))
    have q2 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_right (inc := cycleInc n) (Prem := Prem)
        (a1.arcFactors.biUnion (cycleInc n) \ a1.arcBoundary)
        (by rw [Finset.sdiff_sdiff_eq_self hSub2]; exact hDisjW1.symm)
        (finsetProdExpr (cycleInc n) a1.arcFactors b)
        (.sumOut (a2.arcFactors.biUnion (cycleInc n) \ a2.arcBoundary)
          (finsetProdExpr (cycleInc n) a2.arcFactors b))).symm
    have q3 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_left (inc := cycleInc n) (Prem := Prem)
        (a2.arcFactors.biUnion (cycleInc n) \ a2.arcBoundary) hDisjA1W2
        (finsetProdExpr (cycleInc n) a1.arcFactors b) (finsetProdExpr (cycleInc n) a2.arcFactors b)).symm
    have q4 := (GenInvTNEq.sumOut_congr (a1.arcFactors.biUnion (cycleInc n) \ a1.arcBoundary) q3).trans
      (.sumOut_cast _ _ _)
    exact (q1.trans (.cast_cast _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (q2.trans ((GenInvTNEq.cast_congr _ q4).trans (.cast_cast _ _ _)))).trans
        (.cast_cast _ _ _))
  have s3 := s1.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ s2).trans (.sumOut_cast _ _ _))).trans
    (.cast_cast _ _ _))
  have s4 := s3.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _))
  have s5 := s4.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _))
  have s6 := s5.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hProdFull).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
  unfold fullExpr subExpr
  exact s6.trans (sumOut_cast_set hW_all _ _ _)

/-- **HEADLINE THEOREM 2B (`cycle_genInvTNEq_of_shortBacktrack`):**
Pure syntactic `GenInvTNEq` compiler on `C_n` (`n ≥ 3`) for ANY winding-1 periodic walk whose
maximum backward excursion satisfies `walk.maxDrop < n`:
- If `walk.maxDrop = 0`, compiles with ZERO generalized inverses (pure monochromatic switches);
- If `0 < walk.maxDrop < n`, compiles with **1 rectangular generalized inverse** (`R = {off}`,
  `C = {off + D}`, body `[0, D)`) and `walk.len` premise swaps via the 3-row cut table! -/
theorem cycle_genInvTNEq_of_shortBacktrack
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (arcs : Finset (OpenArc n))
    (walk : PeriodicArcLift arcs 1) (hD : walk.maxDrop < n) :
    GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (fullExpr (cycleInc n) false) (fullExpr (cycleInc n) true) := by
  by_cases hD0 : walk.maxDrop = 0
  · -- Case `D = 0`: every step is forward (`slen > 0`), partitioning `Fin n` into disjoint arcs!
    have hFwd : ∀ i : Fin walk.len, (walk.steps i).dir = true := by
      intro i
      have hDrop := walk.drop_le_maxDrop (a := (i.val : ℤ)) (b := (i.val + 1 : ℤ)) (by omega)
      rw [hD0, Nat.cast_zero] at hDrop
      have hStep := walk.liftHeight_step (i.val : ℤ)
      have hMod : ((i.val : ℤ) % (walk.len : ℤ)).toNat = i.val := by
        rw [Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr i.2), Int.toNat_natCast]
      have hSl : (walk.steps i).slen = walk.liftHeight ((i.val : ℤ) + 1) - walk.liftHeight (i.val : ℤ) := by
        have hEq : (⟨((i.val : ℤ) % (walk.len : ℤ)).toNat, by
            have hpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
            have h1 := Int.emod_nonneg (i.val : ℤ) (ne_of_gt hpos)
            have h2 := Int.emod_lt_of_pos (i.val : ℤ) hpos; omega⟩ : Fin walk.len) = i := Fin.ext hMod
        dsimp only at hStep; rw [hEq] at hStep; linarith
      have hnn : 0 ≤ (walk.steps i).slen := by linarith
      cases hd : (walk.steps i).dir
      · simp only [ArcStep.slen, hd, Bool.false_eq_true, ↓reduceIte] at hnn
        have := (walk.steps i).arc.hlen_pos; omega
      · rfl
    -- Prefix height `ph r : ℕ` strictly increases from `0` to `n`!
    let ph (r : ℕ) : ℕ := (walk.prefHeight r).toNat
    have hPhEq : ∀ r ≤ walk.len, (ph r : ℤ) = walk.prefHeight r := by
      intro r; induction r with
      | zero => intro _; simp [ph, walk.prefHeight_zero]
      | succ r ih =>
        intro hr
        rw [walk.prefHeight_succ (by omega)]
        have hprev := ih (by omega)
        have hpos : 0 ≤ (walk.steps ⟨r, by omega⟩).slen := by
          simp [ArcStep.slen, hFwd ⟨r, by omega⟩]
        have hnn : 0 ≤ walk.prefHeight r + (walk.steps ⟨r, by omega⟩).slen := by linarith
        dsimp only [ph]
        rw [walk.prefHeight_succ (by omega)]
        exact Int.toNat_of_nonneg hnn
    have hPh0 : ph 0 = 0 := by simp [ph, walk.prefHeight_zero]
    have hPhLen : ph walk.len = n := by
      have h := hPhEq walk.len le_rfl
      rw [walk.prefHeight_len] at h; omega
    have hPhStep : ∀ r (hr : r < walk.len), ph (r + 1) = ph r + (walk.steps ⟨r, hr⟩).arc.len := by
      intro r hr
      have h1 := hPhEq (r + 1) (by omega); have h2 := hPhEq r (by omega)
      rw [walk.prefHeight_succ hr] at h1
      have hsl : (walk.steps ⟨r, hr⟩).slen = ((walk.steps ⟨r, hr⟩).arc.len : ℤ) := by
        simp [ArcStep.slen, hFwd ⟨r, hr⟩]
      omega
    have hPhMono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ walk.len → ph r₁ ≤ ph r₂ := by
      intro r₁ r₂ h12 h2
      induction h12 with
      | refl => exact le_rfl
      | @step m hm ih =>
        have := hPhStep m (by omega)
        exact le_trans (ih (by omega)) (by dsimp only [Nat.succ_eq_add_one]; omega)
    let colorAt (k : ℕ) : Fin n → Bool := fun e => decide ((e - walk.base).val < ph k)
    have hReach : ∀ k ≤ walk.len,
        GenInvTNEq (cycleInc n) (openArcPremSet arcs)
          (fullExprMixed (cycleInc n) (colorAt 0))
          (fullExprMixed (cycleInc n) (colorAt k)) := by
      intro k; induction k with
      | zero => intro _; exact .refl _
      | succ k ih =>
        intro hk
        let a := (walk.steps ⟨k, by omega⟩).arc
        have haMem : a ∈ arcs := (walk.steps ⟨k, by omega⟩).mem
        have haStart : a.start = walk.base + finNat n (ph k) := by
          have h1 := walk.src_eq_base_add (k : ℤ)
          have hMod : ((k : ℤ) % (walk.len : ℤ)).toNat = k := by
            rw [Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr (by omega)), Int.toNat_natCast]
          have hDiv : (k : ℤ) / (walk.len : ℤ) = 0 :=
            Int.ediv_eq_zero_of_lt (by omega) (Int.ofNat_lt.mpr (by omega))
          have hLH : walk.liftHeight (k : ℤ) = (ph k : ℤ) := by
            unfold PeriodicArcLift.liftHeight; rw [hDiv, hMod, zero_mul, zero_add, hPhEq k (by omega)]
          have hSrc : (walk.steps ⟨k, by omega⟩).src = a.start := by
            simp [a, ArcStep.src, hFwd ⟨k, by omega⟩]
          have hFin : finInt n (ph k : ℤ) = finNat n (ph k) := finInt_natCast n (ph k)
          dsimp only at h1
          have hIdx : (⟨((k : ℤ) % (walk.len : ℤ)).toNat, by
              have hpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
              have h1' := Int.emod_nonneg (k : ℤ) (ne_of_gt hpos)
              have h2' := Int.emod_lt_of_pos (k : ℤ) hpos; omega⟩ : Fin walk.len) = ⟨k, by omega⟩ := Fin.ext hMod
          rw [hLH, hFin, hIdx, hSrc] at h1
          exact h1.symm
        have hPhLe : ph (k + 1) ≤ n := hPhLen ▸ hPhMono hk le_rfl
        have hMemA : ∀ e : Fin n, e ∈ a.arcFactors ↔ ph k ≤ (e - walk.base).val ∧ (e - walk.base).val < ph (k + 1) := by
          intro e
          have hStepK := hPhStep k (by omega)
          have haLen : a.len = (walk.steps ⟨k, by omega⟩).arc.len := rfl
          rw [hStepK, ← haLen]
          simp only [OpenArc.arcFactors, Finset.mem_image, Finset.mem_range, haStart]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have hsub : walk.base + finNat n (ph k) + finNat n t - walk.base = finNat n (ph k + t) := by
              rw [add_assoc, ← finNat_add]; abel
            rw [hsub, finNat_val, Nat.mod_eq_of_lt (by omega)]; omega
          · rintro ⟨hge, hlt⟩
            refine ⟨(e - walk.base).val - ph k, by omega, ?_⟩
            rw [add_assoc, ← finNat_add, show ph k + ((e - walk.base).val - ph k) = (e - walk.base).val by omega,
                finNat_val_eq]; abel
        have hP : (a.arcFactors, a.arcBoundary) ∈ openArcPremSet arcs :=
          Finset.mem_image.mpr ⟨a, haMem, rfl⟩
        have hBdry : IsExactBoundary (cycleInc n) a.arcFactors a.arcBoundary :=
          (isExactBoundary_iff_eq_boundaryLegs _ _ _).mpr (boundaryLegs_openArc (by omega) a).symm
        have hStep : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
            (fullExprMixed (cycleInc n) (colorAt k))
            (fullExprMixed (cycleInc n) (colorAt (k + 1))) := by
          refine genInvTNEq_switch_step hP hBdry (b := false) ?_ ?_ ?_
          · intro e he; have := (hMemA e).mp he; simp only [colorAt, decide_eq_false_iff_not]; omega
          · intro e he; have := (hMemA e).mp he; simp only [colorAt, Bool.not_false, decide_eq_true_eq]; omega
          · intro e he
            have hnot := (mt (hMemA e).mpr) he
            have hStepLe : ph k ≤ ph (k + 1) := by rw [hPhStep k (by omega)]; omega
            dsimp only [colorAt]
            by_cases h1 : (e - walk.base).val < ph k
            · simp [h1, show (e - walk.base).val < ph (k + 1) by omega]
            · simp [h1, show ¬ (e - walk.base).val < ph (k + 1) by omega]
        exact (ih (by omega)).trans hStep
    have hC0 : colorAt 0 = fun _ => false := funext fun e => by simp [colorAt, hPh0]
    have hCn : colorAt walk.len = fun _ => true := funext fun e => by simp [colorAt, hPhLen, (e - walk.base).2]
    have hFin := hReach walk.len le_rfl
    rw [hC0, hCn] at hFin
    exact (fullExprMixed_const false).symm.trans (hFin.trans (fullExprMixed_const true))
  · -- Case `0 < D < n`: 1-inverse strip compiler!
    set D := walk.maxDrop
    have hD1 : 1 ≤ D := by omega
    rcases walk.exists_maxDrop_pair (by omega) with ⟨i₀, j₀, hij, hji_lt, hDropEq⟩
    -- Translated heights `h k := walk.liftHeight k - walk.liftHeight (j₀ - walk.len)`
    let kStart : ℤ := j₀ - walk.len
    let off : Fin n := walk.base + finInt n (walk.liftHeight kStart)
    let h (k : ℤ) : ℤ := walk.liftHeight k - walk.liftHeight kStart
    have hhStart : h kStart = 0 := sub_self _
    have hhJ : h j₀ = (n : ℤ) := by
      dsimp only [h]
      have hEq : j₀ = kStart + walk.len := by omega
      rw [hEq, walk.liftHeight_add_len]; ring
    have hhI : h i₀ = (n : ℤ) + (D : ℤ) := by
      dsimp only [h] at hhJ ⊢; linarith
    have hh_sub : ∀ a b : ℤ, a ≤ b → h a - h b ≤ (D : ℤ) := fun a b hab => by
      dsimp only [h]; linarith [walk.drop_le_maxDrop hab]
    -- Bounds on Segment 1 (`kStart ≤ k ≤ i₀`): `0 ≤ h k ≤ n + D`!
    have hSeg1 : ∀ k : ℤ, kStart ≤ k → k ≤ i₀ → 0 ≤ h k ∧ h k ≤ (n : ℤ) + (D : ℤ) := by
      intro k hk1 hk2
      have hLow : h (i₀ - walk.len) = (D : ℤ) := by
        dsimp only [h]
        have h1 : i₀ = (i₀ - walk.len) + walk.len := by omega
        have h2 := walk.liftHeight_add_len (i₀ - walk.len)
        rw [← h1] at h2; simp only [Nat.cast_one, one_mul] at h2; dsimp only [h] at hhI; linarith
      have h1 := hh_sub (i₀ - walk.len) k (by omega)
      have h2 := hh_sub k j₀ (by omega)
      omega
    -- Bounds on Segment 2 (`i₀ ≤ k ≤ j₀`): `n ≤ h k ≤ n + D`!
    have hSeg2 : ∀ k : ℤ, i₀ ≤ k → k ≤ j₀ → (n : ℤ) ≤ h k ∧ h k ≤ (n : ℤ) + (D : ℤ) := by
      intro k hk1 hk2
      have h1 := hh_sub i₀ k hk1
      have h2 := hh_sub k j₀ hk2
      omega
    -- Every step `k → k + 1` gives an arc in `arcs` with endpoints `min(h k, h(k+1))` and `max(h k, h(k+1))`!
    have hStepArc : ∀ (k : ℤ) (a b : ℕ),
        (a : ℤ) = min (h k) (h (k + 1)) → (b : ℤ) = max (h k) (h (k + 1)) →
        ∃ (hab : a < b) (hbn : b - a < n), (⟨cycFin off a, b - a, by omega, by omega⟩ : OpenArc n) ∈ arcs := by
      intro k a b ha hb
      have hSt := walk.liftHeight_step k
      have hSr := walk.src_eq_base_add k
      set r : ℕ := (k % (walk.len : ℤ)).toNat
      have hr : r < walk.len := by
        have hpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
        have h1 := Int.emod_nonneg k (ne_of_gt hpos)
        have h2 := Int.emod_lt_of_pos k hpos; omega
      let s := walk.steps ⟨r, hr⟩
      have hDiff : h (k + 1) - h k = s.slen := by
        dsimp only [h]; linarith
      have hSrc : walk.base + finInt n (walk.liftHeight k) = s.src := hSr
      have hOffH : ∀ m : ℕ, (m : ℤ) = h k → cycFin off m = s.src := by
        intro m hm
        have h1 : walk.liftHeight kStart + (m : ℤ) = walk.liftHeight k := by dsimp only [h] at hm; linarith
        calc cycFin off m = walk.base + finInt n (walk.liftHeight kStart) + finInt n (m : ℤ) := by
                simp [cycFin, off, finInt_natCast]
          _ = walk.base + finInt n (walk.liftHeight kStart + (m : ℤ)) := by rw [add_assoc, ← finInt_add]
          _ = walk.base + finInt n (walk.liftHeight k) := by rw [h1]
          _ = s.src := hSrc
      have hOffH1 : ∀ m : ℕ, (m : ℤ) = h (k + 1) → cycFin off m = s.dst := by
        intro m hm
        have h1 : walk.liftHeight kStart + (m : ℤ) = walk.liftHeight (k + 1) := by dsimp only [h] at hm; linarith
        have hStepFin : s.src + finInt n s.slen = s.dst := by
          have hb' := s.balance
          have hEq := congrArg (finInt n) hb'
          rw [finInt_add, finInt_add, finInt_self_mul, add_zero, finInt_natCast, finInt_natCast,
              finNat_val_eq, finNat_val_eq] at hEq
          exact hEq
        calc cycFin off m = walk.base + finInt n (walk.liftHeight kStart) + finInt n (m : ℤ) := by
                simp [cycFin, off, finInt_natCast]
          _ = walk.base + finInt n (walk.liftHeight kStart + (m : ℤ)) := by rw [add_assoc, ← finInt_add]
          _ = walk.base + finInt n (walk.liftHeight k + s.slen) := by rw [h1, hSt]
          _ = walk.base + finInt n (walk.liftHeight k) + finInt n s.slen := by rw [finInt_add, add_assoc]
          _ = s.dst := by rw [hSrc, hStepFin]
      have hLenPos := s.arc.hlen_pos
      have hLenLt := s.arc.hlen_lt
      cases hd : s.dir
      · have hsl : s.slen = -(s.arc.len : ℤ) := by simp [ArcStep.slen, hd]
        have hdst : s.dst = s.arc.start := by simp [ArcStep.dst, hd]
        have haEq : (a : ℤ) = h (k + 1) := by rw [ha, min_eq_right (by omega)]
        have hbEq : (b : ℤ) = h k := by rw [hb, max_eq_left (by omega)]
        have hba : b - a = s.arc.len := by omega
        have hStA : cycFin off a = s.arc.start := (hOffH1 a haEq).trans hdst
        refine ⟨by omega, by omega, ?_⟩
        have hArcEq : (⟨cycFin off a, b - a, by omega, by omega⟩ : OpenArc n) = s.arc := by
          cases hA : s.arc; rw [hA] at hStA hba; simp only [OpenArc.mk.injEq]; exact ⟨hStA, hba⟩
        rw [hArcEq]; exact s.mem
      · have hsl : s.slen = (s.arc.len : ℤ) := by simp [ArcStep.slen, hd]
        have hsrc : s.src = s.arc.start := by simp [ArcStep.src, hd]
        have haEq : (a : ℤ) = h k := by rw [ha, min_eq_left (by omega)]
        have hbEq : (b : ℤ) = h (k + 1) := by rw [hb, max_eq_right (by omega)]
        have hba : b - a = s.arc.len := by omega
        have hStA : cycFin off a = s.arc.start := (hOffH a haEq).trans hsrc
        refine ⟨by omega, by omega, ?_⟩
        have hArcEq : (⟨cycFin off a, b - a, by omega, by omega⟩ : OpenArc n) = s.arc := by
          cases hA : s.arc; rw [hA] at hStA hba; simp only [OpenArc.mk.injEq]; exact ⟨hStA, hba⟩
        rw [hArcEq]; exact s.mem
    -- Part A: Body swap (`cycArc off (fun _ => false) 0 D = cycArc off (fun _ => true) 0 D`)
    -- using Segment 2 in reverse (`j₀ → i₀`) shifted by `-n`!
    let col (x : ℕ) : ℕ → Bool := fun t => decide (t < x)
    have hBodySwap : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (cycArc off (fun _ => false) 0 D hD1 hD)
        (cycArc off (fun _ => true) 0 D hD1 hD) := by
      let m2 : ℕ := (j₀ - i₀).toNat
      have hm2 : (m2 : ℤ) = j₀ - i₀ := Int.toNat_of_nonneg (by omega)
      have hWalk2 : ∀ t ≤ m2,
          GenInvTNEq (cycleInc n) (openArcPremSet arcs)
            (cycArc off (col 0) 0 D hD1 hD)
            (cycArc off (col (h (j₀ - t) - n).toNat) 0 D hD1 hD) := by
        intro t; induction t with
        | zero =>
          intro _; simp [hhJ]; exact .refl _
        | succ t ih =>
          intro ht
          obtain ⟨hb1L, hb1U⟩ := hSeg2 (j₀ - t) (by omega) (by omega)
          obtain ⟨hb2L, hb2U⟩ := hSeg2 (j₀ - (t + 1)) (by omega) (by omega)
          set x1 : ℕ := (h (j₀ - t) - n).toNat
          set x2 : ℕ := (h (j₀ - (t + 1)) - n).toNat
          have hx1 : (x1 : ℤ) = h (j₀ - t) - n := Int.toNat_of_nonneg (by omega)
          have hx2 : (x2 : ℤ) = h (j₀ - (t + 1)) - n := Int.toNat_of_nonneg (by omega)
          obtain ⟨hArcLt, hArcSpan, hArcIn⟩ := hStepArc (j₀ - (t + 1)) (n + min x1 x2) (n + max x1 x2)
            (by rw [show j₀ - (t + 1) + 1 = j₀ - t by omega]; push_cast; omega)
            (by rw [show j₀ - (t + 1) + 1 = j₀ - t by omega]; push_cast; omega)
          have hArcSh : (⟨cycFin off (min x1 x2), max x1 x2 - min x1 x2, by omega, by omega⟩ : OpenArc n) ∈ arcs := by
            have hEq : (⟨cycFin off (min x1 x2), max x1 x2 - min x1 x2, by omega, by omega⟩ : OpenArc n) =
                ⟨cycFin off (n + min x1 x2), (n + max x1 x2) - (n + min x1 x2), by omega, by omega⟩ := by
              simp only [OpenArc.mk.injEq]
              exact ⟨by rw [add_comm n, cycFin_add_n], by omega⟩
            rw [hEq]; exact hArcIn
          have hFlip : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
              (cycArc off (col x1) 0 D hD1 hD)
              (cycArc off (col x2) 0 D hD1 hD) := by
            by_cases hlt : x1 < x2
            · refine cycArc_flip_subarc arcs off hD1 hD (by omega) (by omega) (by omega) hArcSh (b := false) ?_ ?_ ?_
              · intro u hu1 _; simp only [col, decide_eq_false_iff_not]; omega
              · intro u _ hu2; simp only [col, Bool.not_false, decide_eq_true_eq]; omega
              · intro u _ _ hu; dsimp only [col]; rcases hu with h' | h'
                · simp [show u < x1 by omega, show u < x2 by omega]
                · simp [show ¬ u < x1 by omega, show ¬ u < x2 by omega]
            · refine cycArc_flip_subarc arcs off hD1 hD (by omega) (by omega) (by omega) hArcSh (b := true) ?_ ?_ ?_
              · intro u _ hu2; simp only [col, decide_eq_true_eq]; omega
              · intro u hu1 _; simp only [col, Bool.not_true, decide_eq_false_iff_not]; omega
              · intro u _ _ hu; dsimp only [col]; rcases hu with h' | h'
                · simp [show u < x1 by omega, show u < x2 by omega]
                · simp [show ¬ u < x1 by omega, show ¬ u < x2 by omega]
          exact (ih (by omega)).trans hFlip
      have hEnd := hWalk2 m2 le_rfl
      rw [show j₀ - (m2 : ℤ) = i₀ by omega, hhI, show (n : ℤ) + (D : ℤ) - (n : ℤ) = (D : ℤ) by ring,
          Int.toNat_natCast] at hEnd
      have hC0 := cycArc_congr_color (Prem := openArcPremSet arcs) off D 0 hD1 hD
        (cs₁ := fun _ => false) (cs₂ := col 0) (fun t _ => by simp [col])
      have hCD := cycArc_congr_color (Prem := openArcPremSet arcs) off D 0 hD1 hD
        (cs₁ := col D) (cs₂ := fun _ => true) (fun t ht => by simp [col, ht])
      exact hC0.trans (hEnd.trans hCD)
    -- Part B: Walk Segment 1 (`kStart → i₀`) from `col 0` to `col (n + D)` at cut `(D, n)`!
    have hCutInit : IsLegalStripCut n D D n := ⟨hD1, hD, by omega, by omega, hD, by omega⟩
    have hCutRight : IsLegalStripCut n D (n - 1) n := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hCutLeft : IsLegalStripCut n D D (D + 1) := ⟨hD1, hD, by omega, by omega, by omega, by omega⟩
    let m1 : ℕ := (i₀ - kStart).toNat
    have hm1 : (m1 : ℤ) = i₀ - kStart := Int.toNat_of_nonneg (by omega)
    have hWalk1 : ∀ t ≤ m1,
        GenInvTNEq (cycleInc n) (openArcPremSet arcs)
          (cycCutState D hD1 hD off (col 0) false D n hCutInit)
          (cycCutState D hD1 hD off (col (h (kStart + t)).toNat) false D n hCutInit) := by
      intro t; induction t with
      | zero => intro _; simp [hhStart]; exact .refl _
      | succ t ih =>
        intro ht
        obtain ⟨hb1L, hb1U⟩ := hSeg1 (kStart + t) (by omega) (by omega)
        obtain ⟨hb2L, hb2U⟩ := hSeg1 (kStart + (t + 1)) (by omega) (by omega)
        set x1 : ℕ := (h (kStart + t)).toNat
        set x2 : ℕ := (h (kStart + (t + 1))).toNat
        have hx1 : (x1 : ℤ) = h (kStart + t) := Int.toNat_of_nonneg hb1L
        have hx2 : (x2 : ℤ) = h (kStart + (t + 1)) := Int.toNat_of_nonneg hb2L
        set l := min x1 x2; set r := max x1 x2
        obtain ⟨hlr, hrl_n, hArcMem⟩ := hStepArc (kStart + t) l r
          (by rw [show kStart + (t : ℤ) + 1 = kStart + ((t + 1 : ℕ) : ℤ) by push_cast; ring]; push_cast; omega)
          (by rw [show kStart + (t : ℤ) + 1 = kStart + ((t + 1 : ℕ) : ℤ) by push_cast; ring]; push_cast; omega)
        have hFlipPiece : ∀ (a len : ℕ) (ha1 : 1 ≤ len) (ha2 : len < n),
            a ≤ l → r ≤ a + len →
            GenInvTNEq (cycleInc n) (openArcPremSet arcs)
              (cycArc off (col x1) a len ha1 ha2) (cycArc off (col x2) a len ha1 ha2) := by
          intro a len ha1 ha2 hal hra
          by_cases hlt : x1 < x2
          · refine cycArc_flip_subarc arcs off ha1 ha2 hal hlr hra hArcMem (b := false) ?_ ?_ ?_
            · intro u hu1 _; simp only [col, decide_eq_false_iff_not]; omega
            · intro u _ hu2; simp only [col, Bool.not_false, decide_eq_true_eq]; omega
            · intro u _ _ hu; dsimp only [col]; rcases hu with h' | h'
              · simp [show u < x1 by omega, show u < x2 by omega]
              · simp [show ¬ u < x1 by omega, show ¬ u < x2 by omega]
          · refine cycArc_flip_subarc arcs off ha1 ha2 hal hlr hra hArcMem (b := true) ?_ ?_ ?_
            · intro u _ hu2; simp only [col, decide_eq_true_eq]; omega
            · intro u hu1 _; simp only [col, Bool.not_true, decide_eq_false_iff_not]; omega
            · intro u _ _ hu; dsimp only [col]; rcases hu with h' | h'
              · simp [show u < x1 by omega, show u < x2 by omega]
              · simp [show ¬ u < x1 by omega, show ¬ u < x2 by omega]
        have hOutEq : ∀ (a len : ℕ) (ha1 : 1 ≤ len) (ha2 : len < n),
            (a + len ≤ l ∨ r ≤ a) →
            GenInvTNEq (cycleInc n) (openArcPremSet arcs)
              (cycArc off (col x1) a len ha1 ha2) (cycArc off (col x2) a len ha1 ha2) := by
          intro a len ha1 ha2 hdisj
          refine cycArc_congr_color off len a ha1 ha2 (fun u hu => ?_)
          dsimp only [col]
          rcases hdisj with h' | h'
          · simp [show a + u < x1 by omega, show a + u < x2 by omega]
          · simp [show ¬ a + u < x1 by omega, show ¬ a + u < x2 by omega]
        -- 3-row cut table from `14a-cycle-strip.md`!
        have hStepCut : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
            (cycCutState D hD1 hD off (col x1) false D n hCutInit)
            (cycCutState D hD1 hD off (col x2) false D n hCutInit) := by
          by_cases hr1 : r ≤ n - 1
          · -- Row 1: cut `(n - 1, n)`, flip in right flank `[0, n - 1)`!
            have s1 := cycCut_slide (Prem := openArcPremSet arcs) hn D hD1 hD off (col x1) false
              ((D - (n - 1)) + ((n - 1) - D) + (n - n) + (n - n)) D n (n - 1) n hCutInit hCutRight le_rfl
            have s2 : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
                (cycCutState D hD1 hD off (col x1) false (n - 1) n hCutRight)
                (cycCutState D hD1 hD off (col x2) false (n - 1) n hCutRight) := by
              unfold cycCutState
              exact .cast_congr _ (.sumOut_congr _ (.mul_congr
                (hOutEq (n - 1) (n - (n - 1)) (by omega) (by omega) (Or.inr (by omega)))
                (.genInv_congr _ _ _ _
                  (.cast_congr _ (hOutEq n (n + D - n) (by omega) (by omega) (Or.inr (by omega))))
                  (.refl _)
                  (.cast_congr _ (hFlipPiece 0 (n - 1) (by omega) (by omega) (by omega) (by omega))))))
            have s3 := cycCut_slide (Prem := openArcPremSet arcs) hn D hD1 hD off (col x2) false
              (((n - 1) - D) + (D - (n - 1)) + (n - n) + (n - n)) (n - 1) n D n hCutRight hCutInit le_rfl
            exact s1.trans (s2.trans s3)
          · by_cases hl2 : D + 1 ≤ l
            · -- Row 2: cut `(D, D + 1)`, flip in left flank `[D + 1, n + D)`!
              have s1 := cycCut_slide (Prem := openArcPremSet arcs) hn D hD1 hD off (col x1) false
                ((D - D) + (D - D) + (n - (D + 1)) + ((D + 1) - n)) D n D (D + 1) hCutInit hCutLeft le_rfl
              have s2 : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
                  (cycCutState D hD1 hD off (col x1) false D (D + 1) hCutLeft)
                  (cycCutState D hD1 hD off (col x2) false D (D + 1) hCutLeft) := by
                unfold cycCutState
                exact .cast_congr _ (.sumOut_congr _ (.mul_congr
                  (hOutEq D (D + 1 - D) (by omega) (by omega) (Or.inl (by omega)))
                  (.genInv_congr _ _ _ _
                    (.cast_congr _ (hFlipPiece (D + 1) (n + D - (D + 1)) (by omega) (by omega) (by omega) (by omega)))
                    (.refl _)
                    (.cast_congr _ (hOutEq 0 D hD1 hD (Or.inl (by omega)))))))
              have s3 := cycCut_slide (Prem := openArcPremSet arcs) hn D hD1 hD off (col x2) false
                ((D - D) + (D - D) + ((D + 1) - n) + (n - (D + 1))) D (D + 1) D n hCutLeft hCutInit le_rfl
              exact s1.trans (s2.trans s3)
            · -- Row 3: cut `(l, r)` is legal, flip IS the exterior `[l, r)`!
              have hCutLR : IsLegalStripCut n D l r :=
                ⟨by omega, by omega, by omega, by omega, hlr, by omega⟩
              have s1 := cycCut_slide (Prem := openArcPremSet arcs) hn D hD1 hD off (col x1) false
                ((D - l) + (l - D) + (n - r) + (r - n)) D n l r hCutInit hCutLR le_rfl
              have s2 : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
                  (cycCutState D hD1 hD off (col x1) false l r hCutLR)
                  (cycCutState D hD1 hD off (col x2) false l r hCutLR) := by
                unfold cycCutState
                exact .cast_congr _ (.sumOut_congr _ (.mul_congr
                  (hFlipPiece l (r - l) (by omega) (by omega) le_rfl (by omega))
                  (.genInv_congr _ _ _ _
                    (.cast_congr _ (hOutEq r (n + D - r) (by omega) (by omega) (Or.inr le_rfl)))
                    (.refl _)
                    (.cast_congr _ (hOutEq 0 l hCutLR.1 hCutLR.2.1 (Or.inl (by omega)))))))
              have s3 := cycCut_slide (Prem := openArcPremSet arcs) hn D hD1 hD off (col x2) false
                ((l - D) + (D - l) + (r - n) + (n - r)) l r D n hCutLR hCutInit le_rfl
              exact s1.trans (s2.trans s3)
        exact (ih (by omega)).trans hStepCut
    -- Assemble: `full false ← cut(col 0, false) → cut(col (n+D), false) → cut(true, true) → full true`!
    have hInitF := cycCutState_init_eq_full (Prem := openArcPremSet arcs) D hD1 hD off false hCutInit
    have hInitT := cycCutState_init_eq_full (Prem := openArcPremSet arcs) D hD1 hD off true hCutInit
    have hCutF_col0 : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (cycCutState D hD1 hD off (fun _ => false) false D n hCutInit)
        (cycCutState D hD1 hD off (col 0) false D n hCutInit) := by
      unfold cycCutState
      exact .cast_congr _ (.sumOut_congr _ (.mul_congr
        (cycArc_congr_color off (n - D) D (by omega) (by omega) (fun _ _ => by simp [col]))
        (.genInv_congr _ _ _ _
          (.cast_congr _ (cycArc_congr_color off (n + D - n) n (by omega) (by omega) (fun _ _ => by simp [col])))
          (.refl _)
          (.cast_congr _ (cycArc_congr_color off D 0 hD1 hD (fun _ _ => by simp [col]))))))
    have hW1 := hWalk1 m1 le_rfl
    rw [show kStart + (m1 : ℤ) = i₀ by omega, hhI,
        show ((n : ℤ) + (D : ℤ)).toNat = n + D by omega] at hW1
    have hCutT_colND : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (cycCutState D hD1 hD off (col (n + D)) false D n hCutInit)
        (cycCutState D hD1 hD off (fun _ => true) true D n hCutInit) := by
      unfold cycCutState
      exact .cast_congr _ (.sumOut_congr _ (.mul_congr
        (cycArc_congr_color off (n - D) D (by omega) (by omega) (fun t ht => by simp [col]; omega))
        (.genInv_congr _ _ _ _
          (.cast_congr _ (cycArc_congr_color off (n + D - n) n (by omega) (by omega) (fun t ht => by simp [col]; omega)))
          (.cast_congr _ hBodySwap)
          (.cast_congr _ (cycArc_congr_color off D 0 hD1 hD (fun t ht => by simp [col]; omega))))))
    exact hInitF.symm.trans (hCutF_col0.trans (hW1.trans (hCutT_colND.trans hInitT)))

end CycleStripCompiler


/-! ### 2d. Complete Pure Compilation on Short Cycles (`n = 3, 4`) & Closed-Lobe Figure-Eight (`14a-cycle-strip.md`, `14a-closed-lobe-syntax.md`) -/

section ShortCyclesAndClosedLobes

/-- Convert a closed `FinArcWalk arcs k` (`k ≥ 1`, `W.winding = w ≥ 1`) into a `PeriodicArcLift arcs w`. -/
private def finArcWalkToPeriodicLift {n w k : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (hk : 0 < k) (W : FinArcWalk arcs k) (hClosed : W.verts 0 = W.verts (Fin.last k))
    (hWind : W.winding = (w : ℤ)) : PeriodicArcLift arcs w where
  len := k
  hlen := hk
  base := W.verts 0
  steps := W.steps
  src_zero := W.src_eq ⟨0, hk⟩
  chain := fun i hi => by
    rw [W.dst_eq ⟨i, by omega⟩, W.src_eq ⟨i + 1, hi⟩]; rfl
  dst_last := by
    rw [W.dst_eq ⟨k - 1, by omega⟩]
    have hLast : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by dsimp; omega)
    rw [hLast, ← hClosed]
  sum_slen := by
    have hTele : ∀ m : ℕ, (hm : m ≤ k) →
        ((W.verts 0).val : ℤ) + ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), (W.steps t).slen =
          ((W.verts ⟨m, by omega⟩).val : ℤ) +
            (n : ℤ) * ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), (W.steps t).wind := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hSp : ∀ f : Fin k → ℤ,
            (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m + 1), f t) =
              (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), f t) + f ⟨m, by omega⟩ := by
          intro f
          have hS : Finset.univ.filter (fun t : Fin k => t.val < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun t : Fin k => t.val < m)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          rw [hS, Finset.sum_insert (by simp), add_comm]
        rw [hSp, hSp]
        have hPrev := ih (by omega)
        have hSt := (W.steps ⟨m, by omega⟩).balance
        rw [W.src_eq ⟨m, by omega⟩, W.dst_eq ⟨m, by omega⟩] at hSt
        change ((W.verts ⟨m, by omega⟩).val : ℤ) + (W.steps ⟨m, by omega⟩).slen =
          ((W.verts ⟨m + 1, by omega⟩).val : ℤ) + (n : ℤ) * (W.steps ⟨m, by omega⟩).wind at hSt
        linarith
    have hAll := hTele k le_rfl
    have hF : Finset.univ.filter (fun t : Fin k => t.val < k) = Finset.univ := by ext t; simp
    rw [hF] at hAll
    have hL : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hL, ← hClosed] at hAll
    have hW : (∑ t : Fin k, (W.steps t).wind) = (w : ℤ) := hWind
    rw [hW] at hAll
    linarith

/-- Reverse a `FinArcWalk arcs k`, negating its winding. -/
private def finArcWalkRev {n k : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (W : FinArcWalk arcs k) : FinArcWalk arcs k where
  verts := fun i => W.verts ⟨k - i.val, by omega⟩
  steps := fun t =>
    let s := W.steps ⟨k - 1 - t.val, by omega⟩
    ⟨s.arc, s.mem, !s.dir⟩
  src_eq := fun t => by
    have h1 := W.dst_eq ⟨k - 1 - t.val, by omega⟩
    have hIdx : (⟨k - 1 - t.val, by omega⟩ : Fin k).succ = ⟨k - t.castSucc.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hIdx] at h1
    cases hd : (W.steps ⟨k - 1 - t.val, by omega⟩).dir <;>
      simp [ArcStep.src, ArcStep.dst, hd] at h1 ⊢ <;> exact h1
  dst_eq := fun t => by
    have h1 := W.src_eq ⟨k - 1 - t.val, by omega⟩
    have hIdx : (⟨k - 1 - t.val, by omega⟩ : Fin k).castSucc = ⟨k - t.succ.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hIdx] at h1
    cases hd : (W.steps ⟨k - 1 - t.val, by omega⟩).dir <;>
      simp [ArcStep.src, ArcStep.dst, hd] at h1 ⊢ <;> exact h1

private lemma finArcWalkRev_winding {n k : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (W : FinArcWalk arcs k) : (finArcWalkRev W).winding = -W.winding := by
  unfold FinArcWalk.winding
  rw [← Finset.sum_neg_distrib]
  let eRev : Fin k ≃ Fin k :=
    { toFun := fun t => ⟨k - 1 - t.val, by omega⟩
      invFun := fun t => ⟨k - 1 - t.val, by omega⟩
      left_inv := fun t => Fin.ext (by dsimp; omega)
      right_inv := fun t => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp eRev]
  apply Finset.sum_congr rfl; intro t _
  dsimp only [finArcWalkRev, eRev, Equiv.coe_fn_mk]
  have hIdx : (⟨k - 1 - (k - 1 - t.val), by omega⟩ : Fin k) = t := Fin.ext (by dsimp; omega)
  rw [hIdx]
  cases hd : (W.steps t).dir <;> simp [ArcStep.wind, hd]

/-- Bound `walk.maxDrop` by the total backward distance `∑_{dir = false} arc.len` over one period! -/
private lemma PeriodicArcLift.maxDrop_le_totalBwd {n : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs 1) :
    walk.maxDrop ≤ ∑ i : Fin walk.len, if (walk.steps i).dir then 0 else (walk.steps i).arc.len := by
  unfold PeriodicArcLift.maxDrop
  rw [Finset.sup_le_iff]
  intro ⟨r, d⟩ hMem
  have hr : r < walk.len := Finset.mem_range.mp (Finset.mem_product.mp hMem).1
  have hd : d < walk.len := Finset.mem_range.mp (Finset.mem_product.mp hMem).2
  -- Telescope `liftHeight r - liftHeight (r + d) = ∑_{t < d} -(steps ((r + t) % len)).slen`
  have hDiff : ∀ m ≤ d,
      walk.liftHeight (r : ℤ) - walk.liftHeight ((r + m : ℕ) : ℤ) ≤
        ((∑ t ∈ Finset.range m,
          let idx : Fin walk.len := ⟨(r + t) % walk.len, Nat.mod_lt _ walk.hlen⟩
          if (walk.steps idx).dir then 0 else (walk.steps idx).arc.len : ℕ) : ℤ) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, Nat.cast_add]
      have hStep := walk.liftHeight_step ((r + m : ℕ) : ℤ)
      have hMod : (((r + m : ℕ) : ℤ) % (walk.len : ℤ)).toNat = (r + m) % walk.len := by
        rw [← Int.natCast_emod, Int.toNat_natCast]
      have hIdxEq : (⟨(((r + m : ℕ) : ℤ) % (walk.len : ℤ)).toNat, by
          have hpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
          have h1 := Int.emod_nonneg ((r + m : ℕ) : ℤ) (ne_of_gt hpos)
          have h2 := Int.emod_lt_of_pos ((r + m : ℕ) : ℤ) hpos; omega⟩ : Fin walk.len) =
          ⟨(r + m) % walk.len, Nat.mod_lt _ walk.hlen⟩ := Fin.ext hMod
      dsimp only at hStep
      rw [hIdxEq] at hStep
      have hPlus : (r : ℤ) + ((m + 1 : ℕ) : ℤ) = ((r + m : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hPlus, hStep]
      have hPrev := ih (by omega)
      cases hdir : (walk.steps ⟨(r + m) % walk.len, Nat.mod_lt _ walk.hlen⟩).dir
      · simp only [ArcStep.slen, hdir, Bool.false_eq_true, ↓reduceIte] at hPrev ⊢
        push_cast at hPrev ⊢
        linarith
      · simp only [ArcStep.slen, hdir, ↓reduceIte, add_zero] at hPrev ⊢
        have := (walk.steps ⟨(r + m) % walk.len, Nat.mod_lt _ walk.hlen⟩).arc.hlen_pos
        linarith
  have hBnd := hDiff d le_rfl
  -- Map `t ∈ Finset.range d` injectively into `Fin walk.len` via `t ↦ (r + t) % walk.len`!
  have hInj : Set.InjOn (fun t : ℕ => (⟨(r + t) % walk.len, Nat.mod_lt _ walk.hlen⟩ : Fin walk.len))
      (Finset.range d : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have h1 : t₁ < d := Finset.mem_range.mp ht₁
    have h2 : t₂ < d := Finset.mem_range.mp ht₂
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    -- Since `r + t₁, r + t₂ < 2 * walk.len` and `|t₁ - t₂| < walk.len`, equal mod `walk.len` forces `t₁ = t₂`!
    by_cases hlt1 : r + t₁ < walk.len <;> by_cases hlt2 : r + t₂ < walk.len
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; omega
    · rw [Nat.mod_eq_of_lt hlt1, show (r + t₂) % walk.len = r + t₂ - walk.len by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hv; omega
    · rw [Nat.mod_eq_of_lt hlt2, show (r + t₁) % walk.len = r + t₁ - walk.len by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hv; omega
    · rw [show (r + t₁) % walk.len = r + t₁ - walk.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          show (r + t₂) % walk.len = r + t₂ - walk.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hv; omega
  have hSumLe : (∑ t ∈ Finset.range d,
        let idx : Fin walk.len := ⟨(r + t) % walk.len, Nat.mod_lt _ walk.hlen⟩
        if (walk.steps idx).dir then 0 else (walk.steps idx).arc.len) ≤
      ∑ i : Fin walk.len, if (walk.steps i).dir then 0 else (walk.steps i).arc.len := by
    rw [← Finset.sum_image (g := fun t => (⟨(r + t) % walk.len, Nat.mod_lt _ walk.hlen⟩ : Fin walk.len))
        (f := fun i => if (walk.steps i).dir then 0 else (walk.steps i).arc.len) hInj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  dsimp only; omega

/-- Every closed `FinArcWalk` with `d ∤ W.winding` contains a SIMPLE closed subwalk (distinct
intermediate vertices, length `1 ≤ k' ≤ n`) whose winding is NOT divisible by `d`! -/
private lemma exists_simple_closed_not_dvd {n : ℕ} [NeZero n] (arcs : Finset (OpenArc n))
    (d : ℕ) :
    ∀ (k : ℕ) (W : FinArcWalk arcs k), W.verts 0 = W.verts (Fin.last k) → ¬ ((d : ℤ) ∣ W.winding) →
      ∃ (k' : ℕ) (W' : FinArcWalk arcs k'),
        1 ≤ k' ∧ k' ≤ n ∧ W'.verts 0 = W'.verts (Fin.last k') ∧ ¬ ((d : ℤ) ∣ W'.winding) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hClosed hNdvd
    have hkPos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; apply hNdvd; simp [FinArcWalk.winding]
    by_cases hSimp : Function.Injective (fun i : Fin k => W.verts i.castSucc)
    · have hkLe : k ≤ n := by
        have h := Fintype.card_le_of_injective _ hSimp
        simpa [Fintype.card_fin] using h
      exact ⟨k, W, hkPos, hkLe, hClosed, hNdvd⟩
    · -- Two distinct indices `i < j < k` share the same vertex: split `W` into `[i, j]` and `[0..i] ++ [j..k]`!
      unfold Function.Injective at hSimp; push Not at hSimp
      rcases hSimp with ⟨i₀, j₀, hEqV, hNe⟩
      have hOrd : ∃ i j : Fin k, i.val < j.val ∧ W.verts i.castSucc = W.verts j.castSucc := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hlt | hgt
        · exact ⟨i₀, j₀, hlt, hEqV⟩
        · exact ⟨j₀, i₀, hgt, hEqV.symm⟩
      rcases hOrd with ⟨i, j, hij, hVij⟩
      let d1 : ℕ := j.val - i.val
      let d2 : ℕ := k - d1
      have hd1_lt : d1 < k := by omega
      have hd2_lt : d2 < k := by omega
      let W1 : FinArcWalk arcs d1 :=
        { verts := fun t => W.verts ⟨i.val + t.val, by omega⟩
          steps := fun t => W.steps ⟨i.val + t.val, by omega⟩
          src_eq := fun t => W.src_eq ⟨i.val + t.val, by omega⟩
          dst_eq := fun t => by
            have h := W.dst_eq ⟨i.val + t.val, by omega⟩
            have hi : (⟨i.val + t.val, by omega⟩ : Fin k).succ = ⟨i.val + t.succ.val, by omega⟩ :=
              Fin.ext (by simp; omega)
            rwa [hi] at h }
      let W2 : FinArcWalk arcs d2 :=
        { verts := fun t => if h : t.val < i.val then W.verts ⟨t.val, by omega⟩
              else W.verts ⟨t.val + d1, by omega⟩
          steps := fun t => if h : t.val < i.val then W.steps ⟨t.val, by omega⟩
              else W.steps ⟨t.val + d1, by omega⟩
          src_eq := fun t => by
            by_cases ht : t.val < i.val
            · simp only [ht, Fin.val_castSucc, ↓reduceDIte]; exact W.src_eq ⟨t.val, by omega⟩
            · simp only [ht, Fin.val_castSucc, ↓reduceDIte]; exact W.src_eq ⟨t.val + d1, by omega⟩
          dst_eq := fun t => by
            by_cases ht : t.val < i.val
            · simp only [ht, ↓reduceDIte]
              have h := W.dst_eq ⟨t.val, by omega⟩
              by_cases ht1 : t.val + 1 < i.val
              · simp only [Fin.val_succ, ht1, ↓reduceDIte]; exact h
              · simp only [Fin.val_succ, ht1, ↓reduceDIte]
                have hEq1 : (⟨t.val, by omega⟩ : Fin k).succ = i.castSucc := Fin.ext (by simp; omega)
                have hEq2 : (⟨t.val + 1 + d1, by omega⟩ : Fin (k + 1)) = j.castSucc := Fin.ext (by simp [d1]; omega)
                rw [hEq1, hVij, ← hEq2] at h; exact h
            · have ht1 : ¬ t.val + 1 < i.val := by omega
              simp only [ht, Fin.val_succ, ht1, ↓reduceDIte]
              have h := W.dst_eq ⟨t.val + d1, by omega⟩
              have hEq : (⟨t.val + d1, by omega⟩ : Fin k).succ = ⟨t.val + 1 + d1, by omega⟩ :=
                Fin.ext (by simp; omega)
              rwa [hEq] at h }
      have hC1 : W1.verts 0 = W1.verts (Fin.last d1) := by
        dsimp only [W1]
        have hA : (⟨i.val + 0, by omega⟩ : Fin (k + 1)) = i.castSucc := Fin.ext (by simp)
        have hB : (⟨i.val + d1, by omega⟩ : Fin (k + 1)) = j.castSucc := Fin.ext (by simp [d1]; omega)
        change W.verts ⟨i.val + 0, _⟩ = W.verts ⟨i.val + d1, _⟩
        rw [hA, hB]; exact hVij
      have hC2 : W2.verts 0 = W2.verts (Fin.last d2) := by
        dsimp only [W2]
        have hL : ¬ d2 < i.val := by omega
        simp only [Fin.val_zero, Fin.val_last, hL, ↓reduceDIte]
        have hEnd : (⟨d2 + d1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [d2]; omega)
        rw [hEnd]
        by_cases hi0 : 0 < i.val
        · simp only [hi0, ↓reduceDIte]; exact hClosed
        · simp only [hi0, ↓reduceDIte]
          have h0i : i.castSucc = (0 : Fin (k + 1)) := Fin.ext (by simp; omega)
          have h0j : (⟨0 + d1, by omega⟩ : Fin (k + 1)) = j.castSucc := Fin.ext (by simp [d1]; omega)
          rw [h0j, ← hVij, h0i]; exact hClosed
      have hSumW : W.winding = W1.winding + W2.winding := by
        unfold FinArcWalk.winding
        let eSplit : Fin d1 ⊕ Fin d2 ≃ Fin k :=
          { toFun := fun s => match s with
              | Sum.inl t => ⟨i.val + t.val, by omega⟩
              | Sum.inr t => if t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + d1, by omega⟩
            invFun := fun t =>
              if h1 : t.val < i.val then Sum.inr ⟨t.val, by omega⟩
              else if h2 : t.val < j.val then Sum.inl ⟨t.val - i.val, by omega⟩
              else Sum.inr ⟨t.val - d1, by omega⟩
            left_inv := fun s => by
              cases s with
              | inl t =>
                have h1 : ¬ i.val + t.val < i.val := by omega
                have h2 : i.val + t.val < j.val := by omega
                simp [h1, h2]
              | inr t =>
                by_cases ht : t.val < i.val
                · simp [ht]
                · have h1 : ¬ t.val + d1 < i.val := by omega
                  have h2 : ¬ t.val + d1 < j.val := by omega
                  simp [ht, h1, h2]
            right_inv := fun t => by
              by_cases h1 : t.val < i.val
              · simp [h1]
              · by_cases h2 : t.val < j.val
                · simp [h1, h2]; exact Fin.ext (by dsimp; omega)
                · have h3 : ¬ t.val - d1 < i.val := by omega
                  simp [h1, h2, h3]; exact Fin.ext (by dsimp; omega) }
        rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
        congr 1
        apply Finset.sum_congr rfl; intro t _
        dsimp only [W2, eSplit, Equiv.coe_fn_mk]
        split_ifs <;> rfl
      by_cases h1 : (d : ℤ) ∣ W1.winding
      · have h2 : ¬ ((d : ℤ) ∣ W2.winding) := fun h2 => hNdvd (hSumW ▸ dvd_add h1 h2)
        exact ih d2 hd2_lt W2 hC2 h2
      · exact ih d1 hd1_lt W1 hC1 h1

/-- Convert an inductive `ArcWalk arcs u v w` into an indexed `FinArcWalk arcs k` with the same
endpoints and total winding. -/
private lemma arcWalkToFinArcWalk {n : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    {u v : Fin n} {w : ℤ} (hW : ArcWalk arcs u v w) :
    ∃ (k : ℕ) (W : FinArcWalk arcs k),
      W.verts 0 = u ∧ W.verts (Fin.last k) = v ∧ W.winding = w := by
  induction hW with
  | nil u₀ =>
    exact ⟨0, ⟨fun _ => u₀, Fin.elim0, fun t => t.elim0, fun t => t.elim0⟩, rfl, rfl, by simp [FinArcWalk.winding]⟩
  | @fwd v₁ v_mid v₂ w' a ha hs he _ ih =>
    rcases ih with ⟨k, W, h0, hlast, hwind⟩
    let s : ArcStep arcs := ⟨a, ha, true⟩
    let W' : FinArcWalk arcs (k + 1) :=
      { verts := Fin.cases v₁ W.verts
        steps := Fin.cases s W.steps
        src_eq := fun t => by
          refine Fin.cases ?_ (fun t' => ?_) t
          · simp [s, ArcStep.src, hs]
          · simpa using W.src_eq t'
        dst_eq := fun t => by
          refine Fin.cases ?_ (fun t' => ?_) t
          · dsimp only [Fin.cases_zero, Fin.cases_succ, s, ArcStep.dst]; exact he.trans h0.symm
          · simpa using W.dst_eq t' }
    refine ⟨k + 1, W', rfl, ?_, ?_⟩
    · dsimp only [W']; rw [← Fin.succ_last k, Fin.cases_succ]; exact hlast
    · unfold FinArcWalk.winding
      rw [Fin.sum_univ_succ]
      simp only [W', Fin.cases_zero, Fin.cases_succ, s, ArcStep.wind, ↓reduceIte]
      exact congrArg (a.arcWinding + ·) hwind
  | @bwd v₁ v_mid v₂ w' a ha hs he _ ih =>
    rcases ih with ⟨k, W, h0, hlast, hwind⟩
    let s : ArcStep arcs := ⟨a, ha, false⟩
    let W' : FinArcWalk arcs (k + 1) :=
      { verts := Fin.cases v₁ W.verts
        steps := Fin.cases s W.steps
        src_eq := fun t => by
          refine Fin.cases ?_ (fun t' => ?_) t
          · dsimp only [Fin.cases_zero, Fin.cases_succ, s, ArcStep.src]; exact he
          · simpa using W.src_eq t'
        dst_eq := fun t => by
          refine Fin.cases ?_ (fun t' => ?_) t
          · dsimp only [Fin.cases_zero, Fin.cases_succ, s, ArcStep.dst]; exact hs.trans h0.symm
          · simpa using W.dst_eq t' }
    refine ⟨k + 1, W', rfl, ?_, ?_⟩
    · dsimp only [W']; rw [← Fin.succ_last k, Fin.cases_succ]; exact hlast
    · unfold FinArcWalk.winding
      rw [Fin.sum_univ_succ]
      simp only [W', Fin.cases_zero, Fin.cases_succ, s, ArcStep.wind, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (-a.arcWinding + ·) hwind

/-- **Short-Cycle Bounded-Excursion Theorem (`shortCycle_exists_shortBacktrack`):**
On `C₃` and `C₄` (`n = 3 ∨ n = 4`), EVERY unit-winding open-arc family admits a winding-1
`PeriodicArcLift arcs 1` with `walk.maxDrop < n` (`14a-cycle-strip.md` lines 31–33)! -/
theorem shortCycle_exists_shortBacktrack {n : ℕ} [NeZero n] (hn : n = 3 ∨ n = 4)
    (arcs : Finset (OpenArc n)) (hUnit : HasUnitWindingComp arcs) :
    ∃ walk : PeriodicArcLift arcs 1, walk.maxDrop < n := by
  rcases hUnit with ⟨u₀, hWalk1⟩
  rcases arcWalkToFinArcWalk hWalk1 with ⟨k₀, W₀, h0, hlast, hwind⟩
  have hClosed0 : W₀.verts 0 = W₀.verts (Fin.last k₀) := h0.trans hlast.symm
  -- Find a simple closed walk with odd winding (`¬ 2 ∣ W.winding`)!
  have hNdvd2 : ¬ ((2 : ℤ) ∣ W₀.winding) := by rw [hwind]; omega
  rcases exists_simple_closed_not_dvd arcs 2 k₀ W₀ hClosed0 hNdvd2 with ⟨k, W, hk1, hkLe, hCl, hOdd⟩
  have hWNe : W.winding ≠ 0 := fun h0' => hOdd (h0' ▸ dvd_zero _)
  have hAbsLt : |W.winding| < (k : ℤ) := W.abs_winding_lt hCl hWNe
  -- Helper: any simple closed walk of length `≤ n` and `|winding| = 1` gives `maxDrop < n`!
  have hOfUnitSimple : ∀ (k' : ℕ) (W' : FinArcWalk arcs k'),
      1 ≤ k' → k' ≤ n → W'.verts 0 = W'.verts (Fin.last k') → W'.winding = 1 →
      ∃ walk : PeriodicArcLift arcs 1, walk.maxDrop < n := by
    intro k' W' hk'1 hk'Le hCl' hW1'
    let lift := finArcWalkToPeriodicLift (by omega : 0 < k') W' hCl' hW1'
    refine ⟨lift, ?_⟩
    have hBnd := lift.maxDrop_le_totalBwd
    -- Count backward steps: `B + F_count = k' ≤ n`, and `F_sum - B_sum = n`!
    let bwdS : Finset (Fin k') := Finset.univ.filter (fun i => (W'.steps i).dir = false)
    let fwdS : Finset (Fin k') := Finset.univ.filter (fun i => (W'.steps i).dir = true)
    have hBwdSum : (∑ i : Fin k', if (W'.steps i).dir then 0 else (W'.steps i).arc.len) =
        ∑ i ∈ bwdS, (W'.steps i).arc.len := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _
      cases (W'.steps i).dir <;> simp
    have hFwdSum : (∑ i : Fin k', if (W'.steps i).dir then (W'.steps i).arc.len else 0) =
        ∑ i ∈ fwdS, (W'.steps i).arc.len := by
      rw [Finset.sum_filter]
    have hNet : ((∑ i ∈ fwdS, (W'.steps i).arc.len : ℕ) : ℤ) -
        ((∑ i ∈ bwdS, (W'.steps i).arc.len : ℕ) : ℤ) = (n : ℤ) := by
      have hS := lift.sum_slen
      simp only [lift, finArcWalkToPeriodicLift, Nat.cast_one, one_mul] at hS
      rw [← hS, ← hFwdSum, ← hBwdSum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      cases hd : (W'.steps i).dir <;> simp [ArcStep.slen, hd]
    have hCardSum : bwdS.card + fwdS.card = k' := by
      have hDisj : Disjoint bwdS fwdS := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by simp [h1] at h2)
      have hU : bwdS ∪ fwdS = Finset.univ := by
        ext i; simp only [bwdS, fwdS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases (W'.steps i).dir <;> simp
      rw [← Finset.card_union_of_disjoint hDisj, hU, Finset.card_univ, Fintype.card_fin]
    have hBwdLe : (∑ i ∈ bwdS, (W'.steps i).arc.len) ≤ bwdS.card * (n - 1) := by
      rw [← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ (fun i _ => by have := (W'.steps i).arc.hlen_lt; omega)
    have hFwdLe : (∑ i ∈ fwdS, (W'.steps i).arc.len) ≤ fwdS.card * (n - 1) := by
      rw [← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ (fun i _ => by have := (W'.steps i).arc.hlen_lt; omega)
    have hTotalLt : (∑ i ∈ bwdS, (W'.steps i).arc.len) < n := by
      by_cases hb1 : bwdS.card ≤ 1
      · have : bwdS.card * (n - 1) ≤ n - 1 := by nlinarith
        omega
      · -- `bwdS.card ≥ 2`, so `fwdS.card ≤ n - 2 ≤ 2` ⇒ `F ≤ 2*(n-1) ⇒ B = F - n ≤ n - 2 < n`!
        have hfc : fwdS.card ≤ n - 2 := by omega
        have : fwdS.card * (n - 1) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) hfc
        rcases hn with rfl | rfl <;> omega
    exact lt_of_le_of_lt (hBwdSum ▸ hBnd) hTotalLt
  -- Check whether `|W.winding| = 1`!
  by_cases hAbs1 : |W.winding| = 1
  · rcases eq_or_eq_neg_of_abs_eq hAbs1 with h1 | hm1
    · exact hOfUnitSimple k W hk1 hkLe hCl h1
    · have hRevCl : (finArcWalkRev W).verts 0 = (finArcWalkRev W).verts (Fin.last k) := by
        dsimp only [finArcWalkRev]
        have h1' : (⟨k - (0 : Fin (k + 1)).val, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
        have h2' : (⟨k - (Fin.last k).val, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
        rw [h1', h2']; exact hCl.symm
      have hRevW : (finArcWalkRev W).winding = 1 := by rw [finArcWalkRev_winding, hm1]; norm_num
      exact hOfUnitSimple k (finArcWalkRev W) hk1 hkLe hRevCl hRevW
  · -- Only remaining case: `n = 4`, `k = 4`, `|W.winding| = 3`!
    have hMod2 : W.winding % 2 ≠ 0 := fun h => hOdd (Int.dvd_of_emod_eq_zero h)
    have hAbsGe3 : 3 ≤ |W.winding| := by
      rcases le_or_gt 0 W.winding with hw | hw
      · rw [abs_of_nonneg hw] at hAbs1 ⊢; omega
      · rw [abs_of_neg hw] at hAbs1 ⊢; omega
    have hn4 : n = 4 := by
      rcases hn with rfl | rfl
      · omega
      · rfl
    subst hn4
    have hAbs3 : |W.winding| = 3 := by omega
    -- Orient positively so `W3.winding = 3`!
    obtain ⟨W3, h3Cl, h3W⟩ : ∃ W3 : FinArcWalk arcs k, W3.verts 0 = W3.verts (Fin.last k) ∧ W3.winding = 3 := by
      rcases eq_or_eq_neg_of_abs_eq hAbs3 with h3 | hm3
      · exact ⟨W, hCl, h3⟩
      · refine ⟨finArcWalkRev W, ?_, by rw [finArcWalkRev_winding, hm3]; norm_num⟩
        dsimp only [finArcWalkRev]
        have h1' : (⟨k - (0 : Fin (k + 1)).val, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
        have h2' : (⟨k - (Fin.last k).val, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
        rw [h1', h2']; exact hCl.symm
    -- Then `∑ slen = 12` with `k ≤ 4` and each `slen ≤ 3`, forcing `k = 4` and ALL 4 length-3 arcs in `arcs`!
    let lift3 := finArcWalkToPeriodicLift (by omega : 0 < k) W3 h3Cl h3W
    have hSum12 : (∑ i : Fin k, (W3.steps i).slen) = 12 := by
      have h : (∑ i : Fin k, (W3.steps i).slen) = ((3 : ℕ) : ℤ) * (4 : ℕ) := lift3.sum_slen
      exact h.trans (by norm_num)
    have hEachLe3 : ∀ i : Fin k, (W3.steps i).slen ≤ 3 := fun i => by
      have hlt := (W3.steps i).arc.hlen_lt
      cases hd : (W3.steps i).dir
      · simp only [ArcStep.slen, hd, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [ArcStep.slen, hd, ↓reduceIte]; omega
    have hSumLe : (∑ i : Fin k, (W3.steps i).slen) ≤ (k : ℤ) * 3 := by
      have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k))
        (fun i => (W3.steps i).slen) 3 (fun i _ => hEachLe3 i)
      simpa [Finset.card_univ, Fintype.card_fin] using h
    have hk4 : k = 4 := by omega
    have hAllEq3 : ∀ i : Fin k, (W3.steps i).slen = 3 := by
      intro i
      by_contra hne
      have hlt : (W3.steps i).slen ≤ 2 := by have := hEachLe3 i; omega
      have hRest : (∑ j ∈ Finset.univ.erase i, (W3.steps j).slen) ≤ (k - 1 : ℕ) * 3 := by
        have h := Finset.sum_le_card_nsmul (Finset.univ.erase i)
          (fun j => (W3.steps j).slen) 3 (fun j _ => hEachLe3 j)
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
        simpa using h
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hSum12
      omega
    have hAllLen3 : ∀ u : Fin 4, (⟨u, 3, by omega, by omega⟩ : OpenArc 4) ∈ arcs := by
      -- Every step has `dir = true` and `arc.len = 3`, so `verts (t + 1) = verts t + 3`, hitting all 4 vertices of `Fin 4`!
      have hStep3 : ∀ i : Fin k, (W3.steps i).dir = true ∧ (W3.steps i).arc.len = 3 := by
        intro i; have h := hAllEq3 i
        cases hd : (W3.steps i).dir
        · simp [ArcStep.slen, hd] at h; have := (W3.steps i).arc.hlen_pos; omega
        · simp [ArcStep.slen, hd] at h; exact ⟨rfl, by omega⟩
      have hVertAdd : ∀ (t : ℕ) (ht : t ≤ k), W3.verts ⟨t, by omega⟩ = W3.verts 0 + finNat 4 (3 * t) := by
        intro t; induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have hSt := (W3.steps ⟨t, by omega⟩).balance
          rw [W3.src_eq ⟨t, by omega⟩, W3.dst_eq ⟨t, by omega⟩, hAllEq3 ⟨t, by omega⟩] at hSt
          have hFin := congrArg (finInt 4) hSt
          rw [finInt_add, finInt_add, finInt_self_mul, add_zero, finInt_natCast, finInt_natCast,
              finNat_val_eq, finNat_val_eq] at hFin
          have hSucc : (⟨t, by omega⟩ : Fin k).succ = ⟨t + 1, by omega⟩ := Fin.ext (by simp)
          have hCast : (⟨t, by omega⟩ : Fin k).castSucc = ⟨t, by omega⟩ := Fin.ext (by simp)
          rw [hSucc, hCast] at hFin
          rw [← hFin, ih (by omega), add_assoc]
          congr 1
          change finNat 4 (3 * t) + finInt 4 3 = finNat 4 (3 * (t + 1))
          rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, finInt_natCast, ← finNat_add]
          congr 1
      intro u
      -- Pick `t : Fin 4` with `finNat 4 (3 * t) = u - W3.verts 0` (namely `t = (-(u - W3.verts 0)).val`!)
      let t : ℕ := (-(u - W3.verts 0)).val
      have ht : t < k := by rw [hk4]; exact (-(u - W3.verts 0)).2
      have hVt : W3.verts ⟨t, by omega⟩ = u := by
        rw [hVertAdd t (by omega)]
        have h3t : finNat 4 (3 * t) = u - W3.verts 0 := by
          have h1 : finNat 4 t = -(u - W3.verts 0) := finNat_val_eq 4 _
          have h2 : finNat 4 (3 * t) = finNat 4 t + finNat 4 t + finNat 4 t := by
            rw [← finNat_add, ← finNat_add]; congr 1; omega
          rw [h2, h1]
          have hAdd4 : ∀ x : Fin 4, (-x) + (-x) + (-x) = x := by decide
          exact hAdd4 (u - W3.verts 0)
        rw [h3t]; abel
      have hSrcU : (W3.steps ⟨t, ht⟩).arc.start = u := by
        have h := W3.src_eq ⟨t, ht⟩
        rw [ArcStep.src, (hStep3 ⟨t, ht⟩).1] at h
        simpa using h.trans hVt
      have hArcEq : (⟨u, 3, by omega, by omega⟩ : OpenArc 4) = (W3.steps ⟨t, ht⟩).arc := by
        cases hA : (W3.steps ⟨t, ht⟩).arc
        have hL := (hStep3 ⟨t, ht⟩).2
        rw [hA] at hSrcU hL
        simp only [OpenArc.mk.injEq]; exact ⟨hSrcU.symm, hL.symm⟩
      rw [hArcEq]; exact (W3.steps ⟨t, ht⟩).mem
    -- Since `W₀.winding = 1` is not divisible by `3`, SOME arc in `arcs` has `a.len ≠ 3`!
    have hExNon3 : ∃ a ∈ arcs, a.len ≠ 3 := by
      by_contra hall; push Not at hall
      have hDvd3 : ∀ t : Fin k₀, (3 : ℤ) ∣ (W₀.steps t).slen := fun t => by
        have h3 := hall (W₀.steps t).arc (W₀.steps t).mem
        cases hd : (W₀.steps t).dir <;> simp [ArcStep.slen, hd, h3]
      let lift0 := finArcWalkToPeriodicLift (by
        by_contra h0'; have : k₀ = 0 := by omega
        subst this; simp [FinArcWalk.winding] at hwind) W₀ hClosed0 hwind
      have hSum4 : (∑ t : Fin k₀, (W₀.steps t).slen) = 4 := by
        have h : (∑ t : Fin k₀, (W₀.steps t).slen) = ((1 : ℕ) : ℤ) * (4 : ℕ) := lift0.sum_slen
        exact h.trans (by norm_num)
      have h4Dvd : (3 : ℤ) ∣ 4 := hSum4 ▸ Finset.dvd_sum (fun t _ => hDvd3 t)
      omega
    rcases hExNon3 with ⟨a, haMem, haNe3⟩
    have haPos := a.hlen_pos; have haLt := a.hlen_lt
    have ha12 : a.len = 1 ∨ a.len = 2 := by omega
    rcases ha12 with ha1 | ha2
    · -- `a.len = 1`: 2-step forward walk `[a, len3(a.arcEnd)]`, `0` backward steps!
      let a3 : OpenArc 4 := ⟨a.arcEnd, 3, by omega, by omega⟩
      let s0 : ArcStep arcs := ⟨a, haMem, true⟩
      let s1 : ArcStep arcs := ⟨a3, hAllLen3 a.arcEnd, true⟩
      have hEnd : a3.arcEnd = a.start := by
        simp only [a3, OpenArc.arcEnd, ha1, add_assoc, ← finNat_add]
        have : finNat 4 (1 + 3) = 0 := finNat_self 4
        rw [this, add_zero]
      let lift : PeriodicArcLift arcs 1 :=
        { len := 2, hlen := by omega, base := a.start
          steps := ![s0, s1]
          src_zero := by simp [s0, ArcStep.src]
          chain := fun i hi => by
            have hi0 : i = 0 := by omega
            subst hi0; simp [s0, s1, a3, ArcStep.src, ArcStep.dst]
          dst_last := by simp [s1, ArcStep.dst, hEnd]
          sum_slen := by
            rw [Fin.sum_univ_two]
            simp [s0, s1, a3, ArcStep.slen, ha1] }
      refine ⟨lift, ?_⟩
      have hBnd := lift.maxDrop_le_totalBwd
      have hZ : (∑ i : Fin lift.len, if (lift.steps i).dir then 0 else (lift.steps i).arc.len) = 0 := by
        change (∑ i : Fin 2, if (lift.steps i).dir then 0 else (lift.steps i).arc.len) = 0
        rw [Fin.sum_univ_two]; simp [lift, s0, s1]
      omega
    · -- `a.len = 2`: 3-step walk `[len3(a.start), len3(a.start + 3), rev(a)]`, `maxDrop ≤ 2 < 4`!
      let a3a : OpenArc 4 := ⟨a.start, 3, by omega, by omega⟩
      let a3b : OpenArc 4 := ⟨a.start + finNat 4 3, 3, by omega, by omega⟩
      let s0 : ArcStep arcs := ⟨a3a, hAllLen3 _, true⟩
      let s1 : ArcStep arcs := ⟨a3b, hAllLen3 _, true⟩
      let s2 : ArcStep arcs := ⟨a, haMem, false⟩
      have hMid : a3b.arcEnd = a.arcEnd := by
        simp only [a3b, OpenArc.arcEnd, ha2, add_assoc, ← finNat_add]; rfl
      let lift : PeriodicArcLift arcs 1 :=
        { len := 3, hlen := by omega, base := a.start
          steps := ![s0, s1, s2]
          src_zero := by simp [s0, a3a, ArcStep.src]
          chain := fun i hi => by
            have hi01 : i = 0 ∨ i = 1 := by omega
            rcases hi01 with rfl | rfl
            · simp [s0, s1, a3a, a3b, OpenArc.arcEnd, ArcStep.src, ArcStep.dst]
            · simp [s1, s2, ArcStep.src, ArcStep.dst, hMid]
          dst_last := by simp [s2, ArcStep.dst]
          sum_slen := by
            rw [Fin.sum_univ_three]
            simp [s0, s1, s2, a3a, a3b, ArcStep.slen, ha2] }
      refine ⟨lift, ?_⟩
      have hBnd := lift.maxDrop_le_totalBwd
      have hZ : (∑ i : Fin lift.len, if (lift.steps i).dir then 0 else (lift.steps i).arc.len) = 2 := by
        change (∑ i : Fin 3, if (lift.steps i).dir then 0 else (lift.steps i).arc.len) = 2
        rw [Fin.sum_univ_three]; simp [lift, s0, s1, s2, ha2]
      omega

/-- **HEADLINE THEOREM 2C (`shortCycle_genInvTNEq_iff_entails`):**
Complete pure syntactic `GenInvTNEq` characterization on `C₃` and `C₄`:
for EVERY connected exact-boundary premise family `Q` on `cycleInc n` (`n = 3 ∨ n = 4`),
pure `GenInvTNEq` derivability is **EXACTLY EQUIVALENT** to real all-dimension entailment! -/
theorem shortCycle_genInvTNEq_iff_entails {n : ℕ} [NeZero n] (hn : n = 3 ∨ n = 4)
    (Q : Finset (Finset (Fin n)))
    (hQConn : ∀ A ∈ Q, IsFactorConn (cycleInc n) A) :
    GenInvTNEq (cycleInc n) (exactPremSet (cycleInc n) Q)
      (fullExpr (cycleInc n) false) (fullExpr (cycleInc n) true) ↔
    HyperTNEntails (cycleInc n) (exactPremSet (cycleInc n) Q) := by
  constructor
  · exact fun h => GenInvTNProof.sound (.ofEq h)
  · intro hEnt
    by_cases hU : Finset.univ ∈ Q
    · have hP : (Finset.univ, (∅ : Finset (Fin n))) ∈ exactPremSet (cycleInc n) Q := by
        rw [← boundaryLegs_univ (cycleInc n)]
        exact Finset.mem_image.mpr ⟨Finset.univ, hU, rfl⟩
      exact .premiseSwap hP (Finset.empty_subset _)
    · have hn3 : 3 ≤ n := by rcases hn with rfl | rfl <;> omega
      have hEachArc : ∀ A ∈ Q, ∃ a : OpenArc n,
          A = a.arcFactors ∧ boundaryLegs (cycleInc n) A = a.arcBoundary :=
        fun A hA => cycle_connected_proper_eq_openArc hn3 (hQConn A hA) (fun h => hU (h ▸ hA))
      let arcs : Finset (OpenArc n) := Q.attach.image (fun A => (hEachArc A.val A.2).choose)
      have hPremEq : exactPremSet (cycleInc n) Q = openArcPremSet arcs := by
        ext ⟨A, O⟩
        simp only [exactPremSet, openArcPremSet, arcs, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨B, hBQ, rfl, rfl⟩
          have ha := (hEachArc B hBQ).choose_spec
          exact ⟨(hEachArc B hBQ).choose, ⟨B, hBQ, rfl⟩, ha.1.symm, ha.2.symm⟩
        · rintro ⟨a, ⟨B, hBQ, rfl⟩, rfl, rfl⟩
          have ha := (hEachArc B hBQ).choose_spec
          exact ⟨B, hBQ, ha.1, ha.2⟩
      rw [hPremEq] at hEnt ⊢
      have hUnit : HasUnitWindingComp arcs := (cycle_openArc_hyperTNEntails_iff (by omega) arcs).mp hEnt
      rcases shortCycle_exists_shortBacktrack hn arcs hUnit with ⟨walk, hDrop⟩
      exact cycle_genInvTNEq_of_shortBacktrack hn3 arcs walk hDrop

/-! #### Closed-Lobe Syntactic Substitution on `C_m ∨ C_n` (`14a-cycle-strip.md`, `14a-closed-lobe-syntax.md`) -/

private def fig8InlEmb (m n : ℕ) : Fin m ↪ Fig8Leg m n := ⟨Sum.inl, Sum.inl_injective⟩
private def fig8InrEmb (m n : ℕ) : Fin n ↪ Fig8Leg m n := ⟨Sum.inr, Sum.inr_injective⟩

private lemma fig8Lobe2_biUnion (m n : ℕ) [NeZero m] [NeZero n] :
    (fig8Lobe2 m n).biUnion (figure8Inc m n) =
      (cycleInc m 0).map (fig8InlEmb m n) ∪ Finset.univ.map (fig8InrEmb m n) := by
  ext l; cases l with
  | inl l₁ =>
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, fig8InlEmb, fig8InrEmb,
      Function.Embedding.coeFn_mk, Sum.inl.injEq, reduceCtorEq, exists_eq_right, and_false,
      exists_false, or_false]
    constructor
    · rintro ⟨e, he2, hle⟩
      rcases (sum_inl_mem_figure8Inc e l₁).mp hle with ⟨i, rfl, hli⟩
      rcases (mem_fig8Lobe2_iff _).mp he2 with h0 | ⟨j, hj⟩
      · have hi0 : i = 0 := by
          by_contra hne; simp only [fig8Emb1, hne, ↓reduceDIte] at h0; cases h0
        exact hi0 ▸ hli
      · by_cases hi0 : i = 0
        · exact hi0 ▸ hli
        · simp only [fig8Emb1, hi0, ↓reduceDIte] at hj; cases hj
    · intro hl0
      exact ⟨none, (mem_fig8Lobe2_iff _).mpr (Or.inl rfl),
        (sum_inl_mem_figure8Inc none l₁).mpr ⟨0, by simp [fig8Emb1], hl0⟩⟩
  | inr l₂ =>
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, fig8InlEmb, fig8InrEmb,
      Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_or,
      Sum.inr.injEq, Finset.mem_univ, true_and, exists_eq, iff_true]
    exact ⟨fig8Emb2 l₂, Finset.mem_image.mpr ⟨l₂, Finset.mem_univ l₂, rfl⟩,
      (sum_inr_mem_figure8Inc (fig8Emb2 l₂) l₂).mpr ⟨l₂, rfl, by simp [cycleInc]⟩⟩

/-- Closed lobe-2 hub atom on `figure8Inc m n` with open legs `(cycleInc m 0).map inl`. -/
private noncomputable def lobe2ClosedAtom (m n : ℕ) [NeZero m] [NeZero n] (c : Bool) :
    TNExpr (figure8Inc m n) ((cycleInc m 0).map (fig8InlEmb m n)) :=
  subExpr (figure8Inc m n) (fig8Lobe2 m n) ((cycleInc m 0).map (fig8InlEmb m n))
    (by rw [fig8Lobe2_biUnion]; exact Finset.subset_union_left) c

/-- Lift a `TNExpr (cycleInc m) S` into `TNExpr (figure8Inc m n) (S.map inl)` by substituting
`lobe2ClosedAtom m n c` for `.factor 0 c` and `.factor (fig8Emb1 i) c` for `i ≠ 0`. -/
private noncomputable def liftFig8Expr1 (m n : ℕ) [NeZero m] [NeZero n] :
    ∀ {S : Finset (Fin m)}, TNExpr (cycleInc m) S →
      TNExpr (figure8Inc m n) (S.map (fig8InlEmb m n))
  | _, .factor i c =>
      if hi : i = 0 then
        .cast (by rw [hi]) (lobe2ClosedAtom m n c)
      else
        .cast (by simp [fig8Emb1, hi, figure8Inc, fig8InlEmb]) (.factor (fig8Emb1 i) c)
  | _, .one => .cast (by simp) .one
  | _, .cast h e => .cast (by rw [h]) (liftFig8Expr1 m n e)
  | _, .mul e₁ e₂ => .cast (Finset.map_union ..).symm (.mul (liftFig8Expr1 m n e₁) (liftFig8Expr1 m n e₂))
  | _, .sumOut W e => .cast (Finset.map_sdiff ..).symm (.sumOut (W.map (fig8InlEmb m n)) (liftFig8Expr1 m n e))
  | _, .genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂ =>
      .cast (Finset.map_union ..).symm
        (.genInvContr
          (Finset.disjoint_map (fig8InlEmb m n) |>.mpr hRC)
          (Finset.disjoint_map (fig8InlEmb m n) |>.mpr hS₁C)
          (Finset.disjoint_map (fig8InlEmb m n) |>.mpr hRS₂)
          (Finset.disjoint_map (fig8InlEmb m n) |>.mpr h12)
          (.cast (Finset.map_union ..) (liftFig8Expr1 m n e₁))
          (.cast (Finset.map_union ..) (liftFig8Expr1 m n body))
          (.cast (Finset.map_union ..) (liftFig8Expr1 m n e₂)))

/-- Helper: lifting `subExpr (cycleInc m) (fig8Pull1 A) O₁ _ c` equals `subExpr (figure8Inc m n) A (O₁.map inl) _ c`
whenever `A` either avoids the hub inside lobe 1 or contains all of lobe 2! -/
private lemma liftFig8Expr1_subExpr {m n : ℕ} [NeZero m] [NeZero n]
    {Prem : Finset (Finset (Fig8Site m n) × Finset (Fig8Leg m n))}
    {A : Finset (Fig8Site m n)}
    (hCond : ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe1 m n) ∨ fig8Lobe2 m n ⊆ A)
    {O₁ : Finset (Fin m)} (hO₁ : O₁ ⊆ (fig8Pull1 A).biUnion (cycleInc m))
    (hO : O₁.map (fig8InlEmb m n) ⊆ A.biUnion (figure8Inc m n)) (c : Bool) :
    GenInvTNEq (figure8Inc m n) Prem
      (liftFig8Expr1 m n (subExpr (cycleInc m) (fig8Pull1 A) O₁ hO₁ c))
      (subExpr (figure8Inc m n) A (O₁.map (fig8InlEmb m n)) hO c) := by
  have hBi1 : ∀ l₁ : Fin m, Sum.inl l₁ ∈ A.biUnion (figure8Inc m n) ↔
      l₁ ∈ (fig8Pull1 A).biUnion (cycleInc m) := by
    intro l₁; simp only [Finset.mem_biUnion, fig8Pull1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, heA, hle⟩
      rcases (sum_inl_mem_figure8Inc e l₁).mp hle with ⟨i, rfl, hli⟩
      exact ⟨i, heA, hli⟩
    · rintro ⟨i, hiA, hli⟩
      exact ⟨fig8Emb1 i, hiA, (sum_inl_mem_figure8Inc _ _).mpr ⟨i, rfl, hli⟩⟩
  -- First prove `liftFig8Expr1 (listProdExpr (cycleInc m) c l)` for a nodup list `l` avoiding `0`!
  have hLiftNo0 : ∀ (l : List (Fin m)) (h0 : (0 : Fin m) ∉ l),
      GenInvTNEq (figure8Inc m n) Prem
        (liftFig8Expr1 m n (listProdExpr (cycleInc m) c l))
        (.cast (by
          ext x; cases x with
          | inl x₁ =>
            simp only [Finset.mem_map, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
              fig8InlEmb, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
            constructor
            · rintro ⟨e, ⟨i, hi, rfl⟩, hx⟩
              rcases (sum_inl_mem_figure8Inc _ _).mp hx with ⟨i', heq, hxi'⟩
              exact ⟨i, hi, (fig8Emb1_injective heq) ▸ hxi'⟩
            · rintro ⟨i, hi, hxi⟩
              exact ⟨fig8Emb1 i, ⟨i, hi, rfl⟩, (sum_inl_mem_figure8Inc _ _).mpr ⟨i, rfl, hxi⟩⟩
          | inr x₂ =>
            simp only [Finset.mem_map, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
              fig8InlEmb, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
              iff_false, not_exists, not_and]
            rintro e ⟨i, hi, rfl⟩ hx
            rcases (sum_inr_mem_figure8Inc _ _).mp hx with ⟨j, hj, _⟩
            have hi0 : i ≠ 0 := fun h => by subst h; exact absurd hi h0
            simp only [fig8Emb1, hi0, ↓reduceDIte] at hj
            by_cases hj0 : j = 0 <;> simp [fig8Emb2, hj0] at hj)
          (listProdExpr (figure8Inc m n) c (l.map (fig8Emb1 (n := n))))) := by
    intro l; induction l with
    | nil =>
      intro _; dsimp only [listProdExpr, List.map_nil, liftFig8Expr1]
      exact (GenInvTNEq.cast_cast _ _ _).trans (GenInvTNEq.cast_cast _ _ _).symm
    | cons a es ih =>
      intro h0
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self ..)
      have hes0 : (0 : Fin m) ∉ es := fun h => h0 (List.mem_cons_of_mem a h)
      dsimp only [listProdExpr, List.map_cons, liftFig8Expr1]
      simp only [ha0, ↓reduceDIte]
      exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _
        (((GenInvTNEq.mul_congr (.refl _) (ih hes0)).trans
          ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans
          (.cast_cast _ _ _))).trans (.cast_cast _ _ _))).trans
        (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
  rcases hCond with ⟨hNoHub, hSub1⟩ | hSup2
  · -- Case 1: `none ∉ A ∧ A ⊆ fig8Lobe1 m n`, so `0 ∉ fig8Pull1 A` and `A = (fig8Pull1 A).image fig8Emb1`!
    have h0NotB : (0 : Fin m) ∉ (fig8Pull1 A).toList := by
      intro hm; have h := (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).2
      exact hNoHub (by simpa [fig8Emb1] using h)
    have hPermA : ((fig8Pull1 A).toList.map (fig8Emb1 (n := n))).Perm A.toList :=
      (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map fig8Emb1_injective) (Finset.nodup_toList _)).mpr
        fun e => by
          simp only [List.mem_map, Finset.mem_toList, fig8Pull1, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hiA, rfl⟩; exact hiA
          · intro heA
            rcases Finset.mem_image.mp (hSub1 heA) with ⟨i, _, rfl⟩
            exact ⟨i, heA, rfl⟩
    have hBiA : A.biUnion (figure8Inc m n) = ((fig8Pull1 A).biUnion (cycleInc m)).map (fig8InlEmb m n) := by
      ext x; cases x with
      | inl x₁ => simp [fig8InlEmb, hBi1 x₁]
      | inr x₂ =>
        simp only [Finset.mem_biUnion, Finset.mem_map, fig8InlEmb, Function.Embedding.coeFn_mk,
          reduceCtorEq, and_false, exists_false, iff_false, not_exists, not_and]
        intro e heA hxe
        rcases (sum_inr_mem_figure8Inc e x₂).mp hxe with ⟨j, rfl, _⟩
        rcases Finset.mem_image.mp (hSub1 heA) with ⟨i, _, hiEq⟩
        by_cases hj0 : j = 0
        · subst hj0; exact hNoHub (by simpa [fig8Emb2] using heA)
        · by_cases hi0 : i = 0
          · subst hi0; simp [fig8Emb1, fig8Emb2, hj0] at hiEq
          · simp [fig8Emb1, fig8Emb2, hi0, hj0] at hiEq
    have hFP : GenInvTNEq (figure8Inc m n) Prem
        (liftFig8Expr1 m n (finsetProdExpr (cycleInc m) (fig8Pull1 A) c))
        (.cast hBiA (finsetProdExpr (figure8Inc m n) A c)) := by
      unfold finsetProdExpr; dsimp only [liftFig8Expr1]
      have p1 := hLiftNo0 (fig8Pull1 A).toList h0NotB
      have p2 := GenInvTNEq.listProdExpr_perm (inc := figure8Inc m n) (Prem := Prem) c hPermA
      exact ((GenInvTNEq.cast_congr _ (p1.trans ((GenInvTNEq.cast_congr _ p2).trans (.cast_cast _ _ _)))).trans
        (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
    unfold subExpr; dsimp only [liftFig8Expr1]
    have s1 := (GenInvTNEq.cast_congr (congrArg (Finset.map (fig8InlEmb m n)) (Finset.sdiff_sdiff_eq_self hO₁))
      ((GenInvTNEq.cast_congr (by simp only [Finset.map_sdiff])
        ((GenInvTNEq.sumOut_congr (((fig8Pull1 A).biUnion (cycleInc m) \ O₁).map (fig8InlEmb m n)) hFP).trans
          (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))).trans
      (.cast_cast _ _ _)
    have hW : (((fig8Pull1 A).biUnion (cycleInc m)) \ O₁).map (fig8InlEmb m n) =
        A.biUnion (figure8Inc m n) \ O₁.map (fig8InlEmb m n) := by
      rw [Finset.map_sdiff, hBiA]
    exact s1.trans (sumOut_cast_set hW _ (Finset.sdiff_sdiff_eq_self hO) _)
  · -- Case 2: `fig8Lobe2 m n ⊆ A`, so `0 ∈ fig8Pull1 A` and `A = fig8Lobe2 m n ∪ ((fig8Pull1 A).erase 0).image fig8Emb1`!
    have h0Mem : (0 : Fin m) ∈ fig8Pull1 A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩
      exact hSup2 (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [fig8Emb1, fig8Emb2]⟩)
    let BRest : Finset (Fin m) := (fig8Pull1 A).erase 0
    have hPermB : (fig8Pull1 A).toList.Perm (0 :: BRest.toList) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        (by rw [List.nodup_cons]; exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl, Finset.nodup_toList _⟩)).mpr
        fun i => by
          simp only [List.mem_cons, Finset.mem_toList, BRest, Finset.mem_erase]
          constructor
          · intro hi
            by_cases h0 : i = 0
            · exact Or.inl h0
            · exact Or.inr ⟨h0, hi⟩
          · rintro (rfl | ⟨_, hi⟩)
            · exact h0Mem
            · exact hi
    have hPermA : ((fig8Lobe2 m n).toList ++ BRest.toList.map (fig8Emb1 (n := n))).Perm A.toList :=
      (List.perm_ext_iff_of_nodup
        (by
          rw [List.nodup_append]
          refine ⟨Finset.nodup_toList _, (Finset.nodup_toList _).map fig8Emb1_injective, fun e he2 e' he1 hEq => ?_⟩
          rcases List.mem_map.mp he1 with ⟨i, hi, rfl⟩
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_toList.mp hi)).1
          rcases (mem_fig8Lobe2_iff _).mp (hEq ▸ Finset.mem_toList.mp he2) with h | ⟨_, h⟩ <;>
            simp [fig8Emb1, hi0] at h)
        (Finset.nodup_toList _)).mpr fun e => by
          simp only [List.mem_append, List.mem_map, Finset.mem_toList, BRest, Finset.mem_erase,
            fig8Pull1, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (he2 | ⟨i, ⟨_, hiA⟩, rfl⟩)
            · exact hSup2 he2
            · exact hiA
          · intro heA
            cases e with
            | none => exact Or.inl ((mem_fig8Lobe2_iff _).mpr (Or.inl rfl))
            | some s =>
              cases s with
              | inl i => exact Or.inr ⟨i.val, ⟨i.2, by simpa [fig8Emb1, i.2] using heA⟩, by simp [fig8Emb1, i.2]⟩
              | inr j => exact Or.inl ((mem_fig8Lobe2_iff _).mpr (Or.inr ⟨j, rfl⟩))
    have hBiA : A.biUnion (figure8Inc m n) =
        ((fig8Pull1 A).biUnion (cycleInc m)).map (fig8InlEmb m n) ∪ Finset.univ.map (fig8InrEmb m n) := by
      ext x; cases x with
      | inl x₁ => simp [fig8InlEmb, fig8InrEmb, hBi1 x₁]
      | inr x₂ =>
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, fig8InlEmb, fig8InrEmb,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_or,
          Sum.inr.injEq, Finset.mem_univ, true_and, exists_eq, iff_true]
        exact ⟨fig8Emb2 x₂, hSup2 (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ x₂, rfl⟩),
          (sum_inr_mem_figure8Inc (fig8Emb2 x₂) x₂).mpr ⟨x₂, rfl, by simp [cycleInc]⟩⟩
    have hW2 : (fig8Lobe2 m n).biUnion (figure8Inc m n) \ (cycleInc m 0).map (fig8InlEmb m n) =
        Finset.univ.map (fig8InrEmb m n) := by
      rw [fig8Lobe2_biUnion]
      ext x; cases x <;> simp [fig8InlEmb, fig8InrEmb]
    have hDisjRestInr : Disjoint ((BRest.toList.map (fig8Emb1 (n := n))).toFinset.biUnion (figure8Inc m n))
        (Finset.univ.map (fig8InrEmb m n)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx2 with ⟨x₂, _, rfl⟩
      rcases Finset.mem_biUnion.mp hx1 with ⟨e, he, hxe⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨i, hi, rfl⟩
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_toList.mp hi)).1
      rcases (sum_inr_mem_figure8Inc _ _).mp hxe with ⟨j, hj, _⟩
      by_cases hj0 : j = 0 <;> simp [fig8Emb1, fig8Emb2, hi0, hj0] at hj
    -- Lift `finsetProdExpr (cycleInc m) (fig8Pull1 A) c` to `sumOut (univ.map inr) (finsetProdExpr A c)`!
    have hFP : GenInvTNEq (figure8Inc m n) Prem
        (liftFig8Expr1 m n (finsetProdExpr (cycleInc m) (fig8Pull1 A) c))
        (.cast (by
          rw [hBiA]; ext x; cases x <;> simp [fig8InlEmb, fig8InrEmb])
          (.sumOut (Finset.univ.map (fig8InrEmb m n)) (finsetProdExpr (figure8Inc m n) A c))) := by
      have hLeg1 : (cycleInc m 0).map (fig8InlEmb m n) ∪
            (BRest.toList.map (fig8Emb1 (n := n))).toFinset.biUnion (figure8Inc m n) =
          ((fig8Pull1 A).biUnion (cycleInc m)).map (fig8InlEmb m n) := by
        ext x; cases x with
        | inl x₁ =>
          simp only [Finset.mem_union, Finset.mem_map, Finset.mem_biUnion, List.mem_toFinset,
            List.mem_map, Finset.mem_toList, BRest, Finset.mem_erase, fig8InlEmb,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
          constructor
          · rintro (hx0 | ⟨e, ⟨i, ⟨_, hiA⟩, rfl⟩, hxe⟩)
            · exact ⟨0, h0Mem, hx0⟩
            · rcases (sum_inl_mem_figure8Inc _ _).mp hxe with ⟨i', hEq, hxi'⟩
              exact ⟨i, hiA, (fig8Emb1_injective hEq) ▸ hxi'⟩
          · rintro ⟨i, hiA, hxi⟩
            by_cases hi0 : i = 0
            · exact Or.inl (hi0 ▸ hxi)
            · exact Or.inr ⟨fig8Emb1 i, ⟨i, ⟨hi0, hiA⟩, rfl⟩,
                (sum_inl_mem_figure8Inc _ _).mpr ⟨i, rfl, hxi⟩⟩
        | inr x₂ =>
          simp only [Finset.mem_union, Finset.mem_map, fig8InlEmb, Function.Embedding.coeFn_mk,
            reduceCtorEq, and_false, exists_false, false_or, iff_false]
          intro h
          exact Finset.disjoint_left.mp hDisjRestInr h
            (Finset.mem_map.mpr ⟨x₂, Finset.mem_univ x₂, rfl⟩)
      have hPermLift : GenInvTNEq (figure8Inc m n) Prem
          (liftFig8Expr1 m n (finsetProdExpr (cycleInc m) (fig8Pull1 A) c))
          (.cast hLeg1 (.mul (lobe2ClosedAtom m n c) (listProdExpr (figure8Inc m n) c (BRest.toList.map (fig8Emb1 (n := n)))))) := by
        -- Use `listProdExpr_perm` on `cycleInc m`, then unfold `liftFig8Expr1` on `0 :: BRest.toList`!
        have hLiftPerm : ∀ {l₁ l₂ : List (Fin m)} (hp : l₁.Perm l₂),
            GenInvTNEq (figure8Inc m n) Prem
              (liftFig8Expr1 m n (listProdExpr (cycleInc m) c l₁))
              (.cast (by congr 1; congr 1; ext e; simp [hp.mem_iff])
                (liftFig8Expr1 m n (listProdExpr (cycleInc m) c l₂))) := by
          intro l₁ l₂ hp
          induction hp with
          | nil => exact (GenInvTNEq.cast_rfl _).symm
          | @cons a l₁ l₂ hp ih =>
            dsimp only [listProdExpr, liftFig8Expr1]
            exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _
              ((GenInvTNEq.mul_congr (.refl _) ih).trans (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _))).trans
              (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm).trans
              (GenInvTNEq.cast_congr _ (GenInvTNEq.cast_cast _ _ _).symm)
          | @swap b a l =>
            dsimp only [listProdExpr, liftFig8Expr1]
            have hbl : cycleInc m b ∪ l.toFinset.biUnion (cycleInc m) = (b :: l).toFinset.biUnion (cycleInc m) := by
              conv_rhs => rw [List.toFinset_cons, Finset.biUnion_insert]
            have hal : cycleInc m a ∪ l.toFinset.biUnion (cycleInc m) = (a :: l).toFinset.biUnion (cycleInc m) := by
              conv_rhs => rw [List.toFinset_cons, Finset.biUnion_insert]
            have htop₁ : cycleInc m a ∪ (b :: l).toFinset.biUnion (cycleInc m) =
                (a :: b :: l).toFinset.biUnion (cycleInc m) := by
              conv_rhs => rw [List.toFinset_cons, Finset.biUnion_insert]
            have htop₂ : cycleInc m b ∪ (a :: l).toFinset.biUnion (cycleInc m) =
                (b :: a :: l).toFinset.biUnion (cycleInc m) := by
              conv_rhs => rw [List.toFinset_cons, Finset.biUnion_insert]
            have hpermSet : (b :: a :: l).toFinset.biUnion (cycleInc m) =
                (a :: b :: l).toFinset.biUnion (cycleInc m) := by
              congr 1; ext e; simp only [List.mem_toFinset, List.mem_cons]; tauto
            have hU_bl : (cycleInc m b).map (fig8InlEmb m n) ∪ (l.toFinset.biUnion (cycleInc m)).map (fig8InlEmb m n) =
                (cycleInc m b ∪ l.toFinset.biUnion (cycleInc m)).map (fig8InlEmb m n) := by rw [Finset.map_union]
            have hU_al : (cycleInc m a).map (fig8InlEmb m n) ∪ (l.toFinset.biUnion (cycleInc m)).map (fig8InlEmb m n) =
                (cycleInc m a ∪ l.toFinset.biUnion (cycleInc m)).map (fig8InlEmb m n) := by rw [Finset.map_union]
            have hU_ab : (cycleInc m a).map (fig8InlEmb m n) ∪ ((b :: l).toFinset.biUnion (cycleInc m)).map (fig8InlEmb m n) =
                (cycleInc m a ∪ (b :: l).toFinset.biUnion (cycleInc m)).map (fig8InlEmb m n) := by rw [Finset.map_union]
            have hU_ba : (cycleInc m b).map (fig8InlEmb m n) ∪ ((a :: l).toFinset.biUnion (cycleInc m)).map (fig8InlEmb m n) =
                (cycleInc m b ∪ (a :: l).toFinset.biUnion (cycleInc m)).map (fig8InlEmb m n) := by rw [Finset.map_union]
            let fa := liftFig8Expr1 m n (.factor a c)
            let fb := liftFig8Expr1 m n (.factor b c)
            let fl := liftFig8Expr1 m n (listProdExpr (cycleInc m) c l)
            have h1 := ((GenInvTNEq.mul_cast_right (Prem := Prem) (congrArg (Finset.map (fig8InlEmb m n)) hbl)
              fa (.cast hU_bl (.mul fb fl))).trans
              (.cast_congr _ (.mul_cast_right hU_bl fa (.mul fb fl)))).trans (.cast_cast _ _ _)
            have h2 := GenInvTNEq.mul_swap_left (inc := figure8Inc m n) (Prem := Prem) fa fb fl
            have h3 := ((GenInvTNEq.mul_cast_right (Prem := Prem) (congrArg (Finset.map (fig8InlEmb m n)) hal)
              fb (.cast hU_al (.mul fa fl))).trans
              (.cast_congr _ (.mul_cast_right hU_al fb (.mul fa fl)))).trans (.cast_cast _ _ _)
            have hL := ((GenInvTNEq.cast_congr (congrArg (Finset.map (fig8InlEmb m n)) htop₁)
              ((GenInvTNEq.cast_congr hU_ab (h1.trans (.cast_congr _ h2))).trans
                ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
            have hR := ((GenInvTNEq.cast_congr (congrArg (Finset.map (fig8InlEmb m n)) hpermSet)
              ((GenInvTNEq.cast_congr (congrArg (Finset.map (fig8InlEmb m n)) htop₂)
                ((GenInvTNEq.cast_congr hU_ba h3).trans (.cast_cast _ _ _))).trans
                (.cast_cast _ _ _))).trans (.cast_cast _ _ _))
            exact hL.trans hR.symm
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ((GenInvTNEq.cast_congr _ ih₂).trans (.cast_cast _ _ _))
        unfold finsetProdExpr; dsimp only [liftFig8Expr1]
        have p1 := hLiftPerm hPermB
        dsimp only [listProdExpr, liftFig8Expr1] at p1 ⊢
        simp only [↓reduceDIte] at p1
        have h0NotR : (0 : Fin m) ∉ BRest.toList := fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
        have p2 := hLiftNo0 BRest.toList h0NotR
        have p3 := (GenInvTNEq.mul_congr (.cast_rfl (lobe2ClosedAtom m n c)) p2).trans
          (.mul_cast_right _ (lobe2ClosedAtom m n c) _)
        exact ((GenInvTNEq.cast_congr _ (p1.trans ((GenInvTNEq.cast_congr _
          ((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _))).trans
            (.cast_cast _ _ _))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
      -- Pull `sumOut (univ.map inr)` out of `lobe2ClosedAtom` and combine factor lists into `finsetProdExpr A c`!
      have hCombine : GenInvTNEq (figure8Inc m n) Prem
          (.mul (lobe2ClosedAtom m n c) (listProdExpr (figure8Inc m n) c (BRest.toList.map (fig8Emb1 (n := n)))))
          (.cast (by rw [hLeg1, hBiA]; ext x; cases x <;> simp [fig8InlEmb, fig8InrEmb])
            (.sumOut (Finset.univ.map (fig8InrEmb m n)) (finsetProdExpr (figure8Inc m n) A c))) := by
        dsimp only [lobe2ClosedAtom, subExpr]
        have s1 := sumOut_cast_set (inc := figure8Inc m n) (Prem := Prem) hW2
          (Finset.sdiff_sdiff_eq_self (by rw [fig8Lobe2_biUnion]; exact Finset.subset_union_left))
          (by rw [fig8Lobe2_biUnion]; ext x; cases x <;> simp [fig8InlEmb, fig8InrEmb])
          (finsetProdExpr (figure8Inc m n) (fig8Lobe2 m n) c)
        have s2 := (GenInvTNEq.mul_congr s1
          (.refl (listProdExpr (figure8Inc m n) c (BRest.toList.map (fig8Emb1 (n := n)))))).trans
          (.mul_cast_left _ _ (listProdExpr (figure8Inc m n) c (BRest.toList.map (fig8Emb1 (n := n)))))
        have s3 := GenInvTNEq.cast_move_right _
          (GenInvTNEq.sumOut_mul_pull_right (inc := figure8Inc m n) (Prem := Prem)
            (Finset.univ.map (fig8InrEmb m n)) hDisjRestInr
            (finsetProdExpr (figure8Inc m n) (fig8Lobe2 m n) c)
            (listProdExpr (figure8Inc m n) c (BRest.toList.map (fig8Emb1 (n := n))))).symm
        have hProdA : GenInvTNEq (figure8Inc m n) Prem
            (.mul (finsetProdExpr (figure8Inc m n) (fig8Lobe2 m n) c)
                  (listProdExpr (figure8Inc m n) c (BRest.toList.map (fig8Emb1 (n := n)))))
            (.cast (by rw [hBiA, ← hLeg1, fig8Lobe2_biUnion]; ext x; simp only [Finset.mem_union]; tauto)
              (finsetProdExpr (figure8Inc m n) A c)) := by
          unfold finsetProdExpr
          have a1 := GenInvTNEq.mul_cast_left (inc := figure8Inc m n) (Prem := Prem)
            (by rw [Finset.toList_toFinset]) (listProdExpr (figure8Inc m n) c (fig8Lobe2 m n).toList)
            (listProdExpr (figure8Inc m n) c (BRest.toList.map (fig8Emb1 (n := n))))
          have a2 := (GenInvTNEq.mul_congr
            (listProdExprMixed_const (inc := figure8Inc m n) (Prem := Prem) c (fig8Lobe2 m n).toList).symm
            (listProdExprMixed_const (inc := figure8Inc m n) (Prem := Prem) c (BRest.toList.map (fig8Emb1 (n := n)))).symm)
          have a3 := GenInvTNEq.cast_move_right _
            (listProdExprMixed_append (inc := figure8Inc m n) (Prem := Prem) (fun _ => c)
              (fig8Lobe2 m n).toList (BRest.toList.map (fig8Emb1 (n := n)))).symm
          have a4 := (listProdExprMixed_perm (inc := figure8Inc m n) (Prem := Prem) (fun _ => c) hPermA).trans
            (.cast_congr _ (listProdExprMixed_const c A.toList))
          exact ((a1.trans (.cast_congr _ (a2.trans (a3.trans ((GenInvTNEq.cast_congr _ a4).trans (.cast_cast _ _ _)))))).trans
            (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
        exact s2.trans ((GenInvTNEq.cast_congr _ (s3.trans ((GenInvTNEq.cast_congr _
          ((GenInvTNEq.sumOut_congr _ hProdA).trans (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)))).trans
          (.cast_cast _ _ _))
      exact hPermLift.trans ((GenInvTNEq.cast_congr _ hCombine).trans (.cast_cast _ _ _))
    unfold subExpr; dsimp only [liftFig8Expr1]
    have s1 := (GenInvTNEq.cast_congr (congrArg (Finset.map (fig8InlEmb m n)) (Finset.sdiff_sdiff_eq_self hO₁))
      ((GenInvTNEq.cast_congr (by simp only [Finset.map_sdiff])
        ((GenInvTNEq.sumOut_congr (((fig8Pull1 A).biUnion (cycleInc m) \ O₁).map (fig8InlEmb m n)) hFP).trans
          (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))).trans
      (.cast_cast _ _ _)
    have s2 := s1.trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _))
    have hWall : Finset.univ.map (fig8InrEmb m n) ∪ (((fig8Pull1 A).biUnion (cycleInc m)) \ O₁).map (fig8InlEmb m n) =
        A.biUnion (figure8Inc m n) \ O₁.map (fig8InlEmb m n) := by
      rw [hBiA]; ext x; cases x <;> simp [fig8InlEmb, fig8InrEmb]
    exact s2.trans (sumOut_cast_set hWall _ (Finset.sdiff_sdiff_eq_self hO) _)

/-- **HEADLINE THEOREM 2D (`closedLobe_genInvTNEq_of_projected`):**
Syntactic closed-lobe substitution on any figure-eight `C_m ∨ C_n` (`m, n ≥ 3`):
if EITHER projected single-cycle problem `fig8Proj1 m n P` or `fig8Proj2 m n P` has a pure
`GenInvTNEq` derivation, then `exactPremSet (figure8Inc m n) P` has a pure `GenInvTNEq` derivation! -/
theorem closedLobe_genInvTNEq_of_projected {m n : ℕ} [NeZero m] [NeZero n]
    (P : Finset (Finset (Fig8Site m n)))
    (hProj :
      GenInvTNEq (cycleInc m) (exactPremSet (cycleInc m) (fig8Proj1 m n P))
        (fullExpr (cycleInc m) false) (fullExpr (cycleInc m) true) ∨
      GenInvTNEq (cycleInc n) (exactPremSet (cycleInc n) (fig8Proj2 m n P))
        (fullExpr (cycleInc n) false) (fullExpr (cycleInc n) true)) :
    GenInvTNEq (figure8Inc m n) (exactPremSet (figure8Inc m n) P)
      (fullExpr (figure8Inc m n) false) (fullExpr (figure8Inc m n) true) := by
  -- First prove the lobe-1 substitution for arbitrary `(m', n', P')`:
  have hLobe1 : ∀ {m' n' : ℕ} [NeZero m'] [NeZero n'] (P' : Finset (Finset (Fig8Site m' n'))),
      GenInvTNEq (cycleInc m') (exactPremSet (cycleInc m') (fig8Proj1 m' n' P'))
        (fullExpr (cycleInc m') false) (fullExpr (cycleInc m') true) →
      GenInvTNEq (figure8Inc m' n') (exactPremSet (figure8Inc m' n') P')
        (fullExpr (figure8Inc m' n') false) (fullExpr (figure8Inc m' n') true) := by
    intro m' n' _ _ P' h1
    have hLift : ∀ {S : Finset (Fin m')} {e₁ e₂ : TNExpr (cycleInc m') S},
        GenInvTNEq (cycleInc m') (exactPremSet (cycleInc m') (fig8Proj1 m' n' P')) e₁ e₂ →
        GenInvTNEq (figure8Inc m' n') (exactPremSet (figure8Inc m' n') P')
          (liftFig8Expr1 m' n' e₁) (liftFig8Expr1 m' n' e₂) := by
      intro S e₁ e₂ h
      induction h with
      | refl _ => exact .refl _
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | cast_congr _ _ ih => exact .cast_congr _ ih
      | cast_rfl _ => exact .cast_rfl _
      | cast_cast _ _ _ => exact .cast_cast _ _ _
      | mul_congr _ _ ih₁ ih₂ => exact .cast_congr _ (.mul_congr ih₁ ih₂)
      | sumOut_congr _ _ ih => exact .cast_congr _ (.sumOut_congr _ ih)
      | genInv_congr _ _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
          exact .cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ ih₁) (.cast_congr _ ih₂) (.cast_congr _ ih₃))
      | mul_comm _ _ =>
          dsimp only [liftFig8Expr1]
          exact ((GenInvTNEq.cast_congr _ (.mul_comm _ _)).trans (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
      | mul_assoc a b c =>
          dsimp only [liftFig8Expr1]
          exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_left _ _ _).trans
            (.cast_congr _ (.mul_assoc (liftFig8Expr1 m' n' a) (liftFig8Expr1 m' n' b) (liftFig8Expr1 m' n' c))))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
            (((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans
              (.cast_cast _ _ _))).trans (.cast_cast _ _ _)).symm)
      | mul_one _ =>
          dsimp only [liftFig8Expr1]
          exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans
            (.cast_congr _ (.mul_one _)))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
      | @sumOut_empty S₀ e =>
          dsimp only [liftFig8Expr1]
          exact (sumOut_cast_set (by simp : (∅ : Finset (Fin m')).map (fig8InlEmb m' n') = ∅)
            (by rw [Finset.map_sdiff] : S₀.map (fig8InlEmb m' n') \ (∅ : Finset (Fin m')).map (fig8InlEmb m' n') = (S₀ \ ∅).map (fig8InlEmb m' n'))
            (by rw [Finset.sdiff_empty, Finset.sdiff_empty] : S₀.map (fig8InlEmb m' n') \ ∅ = (S₀ \ ∅).map (fig8InlEmb m' n'))
            (liftFig8Expr1 m' n' e)).trans
            ((GenInvTNEq.cast_congr _ (.sumOut_empty _)).trans (.cast_cast _ _ _))
      | @sumOut_sumOut S₀ W₁ W₂ e =>
          dsimp only [liftFig8Expr1]
          have a2 := sumOut_cast_set (inc := figure8Inc m' n') (Prem := exactPremSet (figure8Inc m' n') P')
            (by rw [Finset.map_union] : W₁.map (fig8InlEmb m' n') ∪ W₂.map (fig8InlEmb m' n') = (W₁ ∪ W₂).map (fig8InlEmb m' n'))
            (by rw [← Finset.map_union, ← Finset.map_sdiff, ← finset_sdiff_sdiff] :
              S₀.map (fig8InlEmb m' n') \ (W₁.map (fig8InlEmb m' n') ∪ W₂.map (fig8InlEmb m' n')) =
                ((S₀ \ W₁) \ W₂).map (fig8InlEmb m' n'))
            (by rw [← Finset.map_sdiff, ← finset_sdiff_sdiff] :
              S₀.map (fig8InlEmb m' n') \ (W₁ ∪ W₂).map (fig8InlEmb m' n') =
                ((S₀ \ W₁) \ W₂).map (fig8InlEmb m' n'))
            (liftFig8Expr1 m' n' e)
          exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_cast _ _ _).trans
            (.cast_congr _ (.sumOut_sumOut _ _ _)))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
            (a2.trans (GenInvTNEq.cast_cast _ _ _).symm)
      | sumOut_mul_pull_left _ hdisj _ _ =>
          dsimp only [liftFig8Expr1]
          have hd' := Finset.disjoint_map (fig8InlEmb m' n') |>.mpr hdisj
          exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_cast _ _ _).trans
            (.cast_congr _ (.sumOut_mul_pull_left _ hd' _ _)))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
            (((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans
              (.cast_cast _ _ _))).trans (.cast_cast _ _ _)).symm)
      | sumOut_cast _ _ _ =>
          dsimp only [liftFig8Expr1]
          exact ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
      | mul_cast_left _ _ _ =>
          dsimp only [liftFig8Expr1]
          exact ((GenInvTNEq.cast_congr _ (.mul_cast_left _ _ _)).trans (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
      | mul_cast_right _ _ _ =>
          dsimp only [liftFig8Expr1]
          exact ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
      | @premiseSwap B O hP hO =>
          rcases Finset.mem_image.mp hP with ⟨B', hB', hPair⟩
          rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
          rcases Finset.mem_image.mp hB' with ⟨A, hAf, rfl⟩
          rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
          have hBdryEq : boundaryLegs (figure8Inc m' n') A =
              (boundaryLegs (cycleInc m') (fig8Pull1 A)).map (fig8InlEmb m' n') :=
            fig8_boundaryLegs_proj1 hCond
          have hOA : (boundaryLegs (cycleInc m') (fig8Pull1 A)).map (fig8InlEmb m' n') ⊆
              A.biUnion (figure8Inc m' n') := by
            rw [← hBdryEq]; exact boundaryLegs_subset_biUnion _ _
          have hPremA : (A, (boundaryLegs (cycleInc m') (fig8Pull1 A)).map (fig8InlEmb m' n')) ∈
              exactPremSet (figure8Inc m' n') P' := by
            rw [← hBdryEq]; exact Finset.mem_image.mpr ⟨A, hAP, rfl⟩
          exact (liftFig8Expr1_subExpr hCond hO hOA false).trans
            ((GenInvTNEq.premiseSwap hPremA hOA).trans
              (liftFig8Expr1_subExpr hCond hO hOA true).symm)
      | genInv_self _ _ =>
          dsimp only [liftFig8Expr1]
          exact (GenInvTNEq.cast_congr _ (.genInv_self _ _)).trans (.cast_inv _ _)
      | @genInv_mul_left U S₁ S₂ R C _ hS₁C _ h12 hUC hUS₂ _ _ _ _ =>
          dsimp only [liftFig8Expr1]
          have hUC' : Disjoint (U.map (fig8InlEmb m' n')) (C.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hUC
          have hUS₂' : Disjoint (U.map (fig8InlEmb m' n')) (S₂.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hUS₂
          have hS₁C' : Disjoint (S₁.map (fig8InlEmb m' n')) (C.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hS₁C
          have h12' : Disjoint (S₁.map (fig8InlEmb m' n')) (S₂.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr h12
          exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans
            (.cast_congr _ (.genInv_mul_left _ _ _ _ hUC' hUS₂' _ _ _ _)))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
            (genInvContr_cast_S1 (inc := figure8Inc m' n') (Prem := exactPremSet (figure8Inc m' n') P')
              (by rw [Finset.map_union] : U.map (fig8InlEmb m' n') ∪ S₁.map (fig8InlEmb m' n') = (U ∪ S₁).map (fig8InlEmb m' n'))
              _ (Finset.disjoint_union_left.mpr ⟨hUC', hS₁C'⟩) _ (Finset.disjoint_union_left.mpr ⟨hUS₂', h12'⟩)
              _ _ _ _ _ _ _)).trans
            ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _
              (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans
                (.cast_cast _ _ _))).trans
                ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)).symm)
              (.refl _) (.refl _))).trans (GenInvTNEq.cast_cast _ _ _).symm)
      | @genInv_mul_right S₁ S₂ V R C _ _ hRS₂ h12 hRV hS₁V _ _ _ _ =>
          dsimp only [liftFig8Expr1]
          have hRV' : Disjoint (R.map (fig8InlEmb m' n')) (V.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hRV
          have hS₁V' : Disjoint (S₁.map (fig8InlEmb m' n')) (V.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hS₁V
          have hRS₂' : Disjoint (R.map (fig8InlEmb m' n')) (S₂.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hRS₂
          have h12' : Disjoint (S₁.map (fig8InlEmb m' n')) (S₂.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr h12
          exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_left _ _ _).trans
            (.cast_congr _ (.genInv_mul_right _ _ _ _ hRV' hS₁V' _ _ _ _)))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
            (genInvContr_cast_S2 (inc := figure8Inc m' n') (Prem := exactPremSet (figure8Inc m' n') P')
              (by rw [Finset.map_union] : S₂.map (fig8InlEmb m' n') ∪ V.map (fig8InlEmb m' n') = (S₂ ∪ V).map (fig8InlEmb m' n'))
              _ _ (Finset.disjoint_union_right.mpr ⟨hRS₂', hRV'⟩) (Finset.disjoint_union_right.mpr ⟨h12', hS₁V'⟩)
              _ _ _ _ _ _ _)).trans
            ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _)
              (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ (.mul_cast_left _ _ _)).trans
                (.cast_cast _ _ _))).trans
                ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)).symm))).trans
              (GenInvTNEq.cast_cast _ _ _).symm)
      | @genInv_sumOut_left S₁ S₂ R C _ _ _ _ W hWC hWS₂ _ _ _ =>
          dsimp only [liftFig8Expr1]
          have hWC' : Disjoint (W.map (fig8InlEmb m' n')) (C.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hWC
          have hWS₂' : Disjoint (W.map (fig8InlEmb m' n')) (S₂.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hWS₂
          exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_cast _ _ _).trans
            (.cast_congr _ (.genInv_sumOut_left _ _ _ _ _ hWC' hWS₂' _ _ _)))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
            (genInvContr_cast_S1 (inc := figure8Inc m' n') (Prem := exactPremSet (figure8Inc m' n') P')
              (by rw [Finset.map_sdiff] : S₁.map (fig8InlEmb m' n') \ W.map (fig8InlEmb m' n') = (S₁ \ W).map (fig8InlEmb m' n'))
              _ _ _ _ _ _ _ _ _ _ _)).trans
            ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _
              (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans
                (.cast_cast _ _ _))).trans
                ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)).symm)
              (.refl _) (.refl _))).trans (GenInvTNEq.cast_cast _ _ _).symm)
      | @genInv_sumOut_right S₁ S₂ R C _ _ _ _ W hWR hWS₁ _ _ _ =>
          dsimp only [liftFig8Expr1]
          have hWR' : Disjoint (W.map (fig8InlEmb m' n')) (R.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hWR
          have hWS₁' : Disjoint (W.map (fig8InlEmb m' n')) (S₁.map (fig8InlEmb m' n')) :=
            (Finset.disjoint_map (fig8InlEmb m' n')).mpr hWS₁
          exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_cast _ _ _).trans
            (.cast_congr _ (.genInv_sumOut_right _ _ _ _ _ hWR' hWS₁' _ _ _)))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
            (genInvContr_cast_S2 (inc := figure8Inc m' n') (Prem := exactPremSet (figure8Inc m' n') P')
              (by rw [Finset.map_sdiff] : S₂.map (fig8InlEmb m' n') \ W.map (fig8InlEmb m' n') = (S₂ \ W).map (fig8InlEmb m' n'))
              _ _ _ _ _ _ _ _ _ _ _)).trans
            ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _)
              (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans
                (.cast_cast _ _ _))).trans
                ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)).symm))).trans
              (GenInvTNEq.cast_cast _ _ _).symm)
    have hPullU : fig8Pull1 (Finset.univ : Finset (Fig8Site m' n')) = Finset.univ := by
      ext i; simp [fig8Pull1]
    have hEmpMap : (∅ : Finset (Fin m')).map (fig8InlEmb m' n') = ∅ := by simp
    have hFullEq : ∀ c : Bool,
        GenInvTNEq (figure8Inc m' n') (exactPremSet (figure8Inc m' n') P')
          (.cast hEmpMap (liftFig8Expr1 m' n' (fullExpr (cycleInc m') c)))
          (fullExpr (figure8Inc m' n') c) := by
      intro c
      have hSub := liftFig8Expr1_subExpr (Prem := exactPremSet (figure8Inc m' n') P')
        (A := Finset.univ) (Or.inr (Finset.subset_univ _)) (O₁ := ∅) (Finset.empty_subset _)
        (by simp) c
      have hCh : ∀ (A₁ A₂ : Finset (Fin m')) (hA : A₁ = A₂) (h1 : (∅ : Finset (Fin m')) ⊆ A₁.biUnion (cycleInc m'))
          (h2 : (∅ : Finset (Fin m')) ⊆ A₂.biUnion (cycleInc m')),
          GenInvTNEq (figure8Inc m' n') (exactPremSet (figure8Inc m' n') P')
            (liftFig8Expr1 m' n' (subExpr (cycleInc m') A₁ ∅ h1 c))
            (liftFig8Expr1 m' n' (subExpr (cycleInc m') A₂ ∅ h2 c)) := by
        intro A₁ A₂ hA _ _; subst hA; exact .refl _
      have hCh2 : ∀ (O₁ O₂ : Finset (Fig8Leg m' n')) (hO : O₁ = O₂)
          (h1 : O₁ ⊆ (Finset.univ : Finset (Fig8Site m' n')).biUnion (figure8Inc m' n'))
          (h2 : O₂ ⊆ (Finset.univ : Finset (Fig8Site m' n')).biUnion (figure8Inc m' n')),
          GenInvTNEq (figure8Inc m' n') (exactPremSet (figure8Inc m' n') P')
            (.cast hO (subExpr (figure8Inc m' n') Finset.univ O₁ h1 c))
            (subExpr (figure8Inc m' n') Finset.univ O₂ h2 c) := by
        intro O₁ O₂ hO _ _; subst hO; exact .cast_rfl _
      exact (GenInvTNEq.cast_congr hEmpMap ((hCh Finset.univ (fig8Pull1 Finset.univ) hPullU.symm _ _).trans hSub)).trans
        (hCh2 _ ∅ hEmpMap _ _)
    exact (hFullEq false).symm.trans ((GenInvTNEq.cast_congr hEmpMap (hLift h1)).trans (hFullEq true))
  rcases hProj with h1 | h2
  · exact hLobe1 P h1
  · -- Transport lobe 2 to lobe 1 via the figure-eight swap isomorphism `(eE, eL)` + `genInvTNEq_of_iso`!
    let eE : Fig8Site n m ≃ Fig8Site m n :=
      { toFun := fun s => match s with
          | none => none
          | some (Sum.inl j) => some (Sum.inr j)
          | some (Sum.inr i) => some (Sum.inl i)
        invFun := fun s => match s with
          | none => none
          | some (Sum.inl i) => some (Sum.inr i)
          | some (Sum.inr j) => some (Sum.inl j)
        left_inv := fun s => by rcases s with _ | (j | i) <;> rfl
        right_inv := fun s => by rcases s with _ | (i | j) <;> rfl }
    let eL : Fig8Leg n m ≃ Fig8Leg m n := Equiv.sumComm (Fin n) (Fin m)
    have hInc : ∀ e : Fig8Site n m, figure8Inc m n (eE e) = (figure8Inc n m e).map eL.toEmbedding := by
      intro e; rcases e with _ | (j | i)
      · ext x; cases x <;> simp [eE, eL, figure8Inc]
      · ext x; cases x <;> simp [eE, eL, figure8Inc]
      · ext x; cases x <;> simp [eE, eL, figure8Inc]
    let Pswap : Finset (Finset (Fig8Site n m)) := P.image (fun A => A.map eE.symm.toEmbedding)
    have hProjEq : fig8Proj1 n m Pswap = fig8Proj2 m n P := by
      have hEmb : ∀ j : Fin n, eE (fig8Emb1 (m := n) (n := m) j) = fig8Emb2 j := fun j => by
        by_cases hj : j = 0 <;> simp [fig8Emb1, fig8Emb2, hj, eE]
      have hLobe : ∀ A : Finset (Fig8Site m n),
          (fig8Pull1 (A.map eE.symm.toEmbedding) = fig8Pull2 A) ∧
          ((((none : Fig8Site n m) ∉ A.map eE.symm.toEmbedding ∧ A.map eE.symm.toEmbedding ⊆ fig8Lobe1 n m) ∨
              fig8Lobe2 n m ⊆ A.map eE.symm.toEmbedding) ↔
           (((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe2 m n) ∨ fig8Lobe1 m n ⊆ A)) := by
        intro A
        constructor
        · ext j; simp only [fig8Pull1, fig8Pull2, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨a, ha, hEq⟩
            have : a = fig8Emb2 j := by rw [← hEmb j, ← hEq, eE.apply_symm_apply]
            exact this ▸ ha
          · intro h; exact ⟨fig8Emb2 j, h, by rw [← hEmb j, eE.symm_apply_apply]⟩
        · have hN : (none : Fig8Site n m) ∈ A.map eE.symm.toEmbedding ↔ (none : Fig8Site m n) ∈ A := by
            simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            exact ⟨fun ⟨a, ha, hEq⟩ => by have : a = none := by rw [← eE.apply_symm_apply a, hEq]; rfl
                                          exact this ▸ ha,
                   fun h => ⟨none, h, rfl⟩⟩
          have hS1 : A.map eE.symm.toEmbedding ⊆ fig8Lobe1 n m ↔ A ⊆ fig8Lobe2 m n := by
            constructor
            · intro h a ha
              rcases Finset.mem_image.mp (h (Finset.mem_map.mpr ⟨a, ha, rfl⟩)) with ⟨j, _, hj⟩
              simp only [Equiv.toEmbedding_apply] at hj
              have : a = fig8Emb2 j := by rw [← hEmb j, hj, eE.apply_symm_apply]
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, this.symm⟩
            · intro h s hs
              rcases Finset.mem_map.mp hs with ⟨a, ha, rfl⟩
              rcases Finset.mem_image.mp (h ha) with ⟨j, _, rfl⟩
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by
                simp only [Equiv.toEmbedding_apply]; rw [← hEmb j, eE.symm_apply_apply]⟩
          have hS2 : fig8Lobe2 n m ⊆ A.map eE.symm.toEmbedding ↔ fig8Lobe1 m n ⊆ A := by
            have hEmb' : ∀ i : Fin m, eE (fig8Emb2 (m := n) (n := m) i) = fig8Emb1 i := fun i => by
              by_cases hi : i = 0 <;> simp [fig8Emb1, fig8Emb2, hi, eE]
            constructor
            · intro h a ha
              rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
              rcases Finset.mem_map.mp (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)) with ⟨b, hb, hbEq⟩
              simp only [Equiv.toEmbedding_apply] at hbEq
              have : b = fig8Emb1 i := by rw [← hEmb' i, ← hbEq, eE.apply_symm_apply]
              exact this ▸ hb
            · intro h s hs
              rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
              exact Finset.mem_map.mpr ⟨fig8Emb1 i, h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), by
                simp only [Equiv.toEmbedding_apply]; rw [← hEmb' i, eE.symm_apply_apply]⟩
          rw [hN, hS1, hS2]
      ext B; simp only [fig8Proj1, fig8Proj2, Pswap, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨⟨A, hAP, rfl⟩, hC⟩, rfl⟩
        exact ⟨A, ⟨hAP, (hLobe A).2.mp hC⟩, (hLobe A).1.symm⟩
      · rintro ⟨A, ⟨hAP, hC⟩, rfl⟩
        exact ⟨A.map eE.symm.toEmbedding, ⟨⟨A, hAP, rfl⟩, (hLobe A).2.mpr hC⟩, (hLobe A).1⟩
    rw [← hProjEq] at h2
    have hSwapDer := hLobe1 Pswap h2
    refine genInvTNEq_of_iso eE eL hInc (fun p hp => ?_) hSwapDer
    rcases Finset.mem_image.mp hp with ⟨A', hA', rfl⟩
    rcases Finset.mem_image.mp hA' with ⟨A, hAP, rfl⟩
    have hAmap : (A.map eE.symm.toEmbedding).map eE.toEmbedding = A := by
      ext x; simp
    have hBdryMap : (boundaryLegs (figure8Inc n m) (A.map eE.symm.toEmbedding)).map eL.toEmbedding =
        boundaryLegs (figure8Inc m n) A := by
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, boundaryLegs, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨⟨e₁, he₁, hx₁⟩, ⟨e₂, he₂, hx₂⟩⟩, rfl⟩
        rcases he₁ with ⟨a₁, ha₁, rfl⟩
        refine ⟨⟨a₁, ha₁, ?_⟩, ⟨eE e₂, fun h => he₂ ⟨eE e₂, h, eE.symm_apply_apply e₂⟩, ?_⟩⟩
        · have := hInc (eE.symm a₁); rw [eE.apply_symm_apply] at this
          rw [this]; exact Finset.mem_map.mpr ⟨x, hx₁, rfl⟩
        · rw [hInc e₂]; exact Finset.mem_map.mpr ⟨x, hx₂, rfl⟩
      · rintro ⟨⟨a₁, ha₁, hy₁⟩, ⟨a₂, ha₂, hy₂⟩⟩
        refine ⟨eL.symm y, ⟨⟨eE.symm a₁, ⟨a₁, ha₁, rfl⟩, ?_⟩,
          ⟨eE.symm a₂, fun h => ha₂ (by rcases h with ⟨b, hb, hbEq⟩; exact eE.symm.injective hbEq ▸ hb), ?_⟩⟩,
          eL.apply_symm_apply y⟩
        · have := hInc (eE.symm a₁); rw [eE.apply_symm_apply] at this
          rw [this] at hy₁; rcases Finset.mem_map.mp hy₁ with ⟨x, hx, hxEq⟩
          exact (eL.injective (hxEq.trans (eL.apply_symm_apply y).symm)) ▸ hx
        · have := hInc (eE.symm a₂); rw [eE.apply_symm_apply] at this
          rw [this] at hy₂; rcases Finset.mem_map.mp hy₂ with ⟨x, hx, hxEq⟩
          exact (eL.injective (hxEq.trans (eL.apply_symm_apply y).symm)) ▸ hx
    rw [hAmap, hBdryMap]
    exact Finset.mem_image.mpr ⟨A, hAP, rfl⟩

/-- **HEADLINE THEOREM 2E (`closedLobe34_genInvTNEq_iff_entails`):**
Complete pure syntactic `GenInvTNEq` completeness on ALL closed-lobe families on `C_m ∨ C_n`
with `m, n ∈ {3, 4}` (in particular `C₃ ∨ C₃`, `C₃ ∨ C₄`, `C₄ ∨ C₃`, `C₄ ∨ C₄`):
pure `GenInvTNEq` derivability is **EXACTLY EQUIVALENT** to real all-dimension entailment! -/
theorem closedLobe34_genInvTNEq_iff_entails {m n : ℕ} [NeZero m] [NeZero n]
    (hm : m = 3 ∨ m = 4) (hn : n = 3 ∨ n = 4)
    (P : Finset (Finset (Fig8Site m n)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc m n) A)
    (hClosed : EveryHubInputClosesLobe m n P) :
    GenInvTNEq (figure8Inc m n) (exactPremSet (figure8Inc m n) P)
      (fullExpr (figure8Inc m n) false) (fullExpr (figure8Inc m n) true) ↔
    HyperTNEntails (figure8Inc m n) (exactPremSet (figure8Inc m n) P) := by
  constructor
  · exact fun h => GenInvTNProof.sound (.ofEq h)
  · intro hEnt
    rw [← hyperTNEntailsK_real_iff] at hEnt
    have hOr := (figure8_closedHub_entails_iff (K := ℝ) (by norm_num) P hConn hClosed).mp hEnt
    have hQ1Conn : ∀ B ∈ fig8Proj1 m n P, IsFactorConn (cycleInc m) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      exact fig8Pull1_isFactorConn (hConn A hAP) hCond
    have hQ2Conn : ∀ B ∈ fig8Proj2 m n P, IsFactorConn (cycleInc n) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      exact fig8Pull2_isFactorConn (hConn A hAP) hCond
    refine closedLobe_genInvTNEq_of_projected P ?_
    rcases hOr with h1 | h2
    · left
      rw [hyperTNEntailsK_real_iff] at h1
      exact (shortCycle_genInvTNEq_iff_entails hm _ hQ1Conn).mpr h1
    · right
      rw [hyperTNEntailsK_real_iff] at h2
      exact (shortCycle_genInvTNEq_iff_entails hn _ hQ2Conn).mpr h2

end ShortCyclesAndClosedLobes

/-! ### 2e. Graph-Level Bridge: Pure District-Guard `GenInvTNEq` ⇒ `EqGeneralTNGenInvIdentifies` (`14a.md` §3) -/

section GraphLevelEqBridge

open CausalModel GeneralizedQ PartialScope TCCompleteness
open TransferCalculus hiding paSet
open TCSyntacticGraphSeparation TCAllDomainGoal2AComplete

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private lemma shrinkInv_init_eqOnly {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E) :
    let W := dgW G X_T Y_T
    let Q := W \ p.2
    let J₀ := p.1 ∩ W
    let K₀ := G.ancIn Q J₀
    let A := A_E.biUnion dgF
    let C := A ∩ J₀
    ShrinkInv G Q J₀ A C J₀ K₀ := by
  intro W Q J₀ K₀ A C
  have hJ₀Q : J₀ ⊆ Q := fun v hv =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2,
      Finset.disjoint_left.mp hpDisj (Finset.mem_inter.mp hv).1⟩
  refine ⟨dgSurvives_A_sub_K0 hS, G.ancIn_subset Q J₀, ?_, PGIDHorizon.ancIn_ancIn G Q J₀⟩
  exact (Finset.inter_eq_left.mpr (G.subset_ancIn hJ₀Q)).symm

private lemma shrinkStep_preserves_eqOnly {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E)
    {J K : Finset V}
    (hInv : ShrinkInv G (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T)
      (A_E.biUnion dgF) (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T)) J K) :
    let W := dgW G X_T Y_T
    let Q := W \ p.2
    let J₀ := p.1 ∩ W
    let A := A_E.biUnion dgF
    let C := A ∩ J₀
    let JK' := shrinkStep G C (J, K)
    ShrinkInv G Q J₀ A C JK'.1 JK'.2 := by
  intro W Q J₀ A C JK'
  set D := PGIDHorizon.latProjCCompOfSet G (K \ J) J C
  set L := latProjBlock G (K \ J) D
  set K' := G.ancIn L C
  set J' := D ∩ K'
  have hJK : J ⊆ K := hInv.J_eq_inter ▸ Finset.inter_subset_right
  have hC_sub_A : C ⊆ A := Finset.inter_subset_left
  have hC_sub_J : C ⊆ J := by
    rw [hInv.J_eq_inter]
    exact Finset.subset_inter Finset.inter_subset_right (hC_sub_A.trans hInv.A_sub_K)
  have hC_sub_D : C ⊆ D := PGIDHorizon.subset_latProjCCompOfSet G hC_sub_J
  have hD_sub_J : D ⊆ J := PGIDHorizon.latProjCCompOfSet_subset G (K \ J) J C
  have hL_sub_K : L ⊆ K := by
    intro v hv
    simp only [L, latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvD | ⟨hvKJ, _⟩
    · exact hJK (hD_sub_J hvD)
    · exact (Finset.mem_sdiff.mp hvKJ).1
  have hL_inter_J : L ∩ J = D := by
    ext v
    simp only [L, latProjBlock, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hvD | ⟨⟨_, hvNotJ⟩, _⟩, hvJ⟩
      · exact hvD
      · exact absurd hvJ hvNotJ
    · intro hvD; exact ⟨Or.inl hvD, hD_sub_J hvD⟩
  have hAC_sub_KJ : A \ C ⊆ K \ J := by
    intro v hv
    obtain ⟨hvA, hvNotC⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨hInv.A_sub_K hvA, fun hvJ => hvNotC ?_⟩
    exact Finset.mem_inter.mpr ⟨hvA, (Finset.mem_inter.mp (hInv.J_eq_inter ▸ hvJ)).1⟩
  have hA_sub_L : A ⊆ L := by
    intro v hvA
    by_cases hvC : v ∈ C
    · exact PGIDHorizon.subset_latProjBlock G (K \ J) D (hC_sub_D hvC)
    · rcases dgSurvives_reach_C_via_selected hS v hvA with ⟨c, hcC, hvc⟩
      simp only [L, latProjBlock, Finset.mem_union, Finset.mem_filter]
      right
      refine ⟨hAC_sub_KJ (Finset.mem_sdiff.mpr ⟨hvA, hvC⟩), c, hC_sub_D hcC,
        PGIDHorizon.reachVia_mono G hAC_sub_KJ hvc⟩
  have hK'_sub_L : K' ⊆ L := G.ancIn_subset L C
  have hK'_sub_K : K' ⊆ K := hK'_sub_L.trans hL_sub_K
  have hA_sub_K' : A ⊆ K' := by
    intro v hvA
    rcases dgSurvives_reach_C_via_selected hS v hvA with ⟨c, hcC, hvc⟩
    have hpath : Relation.ReflTransGen (G.dirIn L) v c := by
      refine Relation.ReflTransGen.head_induction_on hvc Relation.ReflTransGen.refl ?_
      intro x y ⟨hxAC, hxy⟩ hyc ih
      have hxL : x ∈ L := hA_sub_L (Finset.mem_sdiff.mp hxAC).1
      have hyL : y ∈ L := by
        rcases Relation.ReflTransGen.cases_head hyc with rfl | ⟨_, ⟨hyAC, _⟩, _⟩
        · exact hA_sub_L (hC_sub_A hcC)
        · exact hA_sub_L (Finset.mem_sdiff.mp hyAC).1
      exact Relation.ReflTransGen.head ⟨hxL, hyL, hxy⟩ ih
    exact G.mem_ancIn_iff.mpr ⟨c, Finset.mem_inter.mpr ⟨hcC, hA_sub_L (hC_sub_A hcC)⟩,
      hA_sub_L hvA, hpath⟩
  have hJ'_eq : J' = J₀ ∩ K' := by
    ext v
    simp only [J', Finset.mem_inter]
    constructor
    · rintro ⟨hvD, hvK'⟩
      exact ⟨(Finset.mem_inter.mp (hInv.J_eq_inter ▸ hD_sub_J hvD)).1, hvK'⟩
    · rintro ⟨hvJ₀, hvK'⟩
      have hvJ : v ∈ J := hInv.J_eq_inter.symm ▸ Finset.mem_inter.mpr ⟨hvJ₀, hK'_sub_K hvK'⟩
      exact ⟨hL_inter_J ▸ Finset.mem_inter.mpr ⟨hK'_sub_L hvK', hvJ⟩, hvK'⟩
  have hC_sub_J' : C ⊆ J' := Finset.subset_inter hC_sub_D (hC_sub_A.trans hA_sub_K')
  have hAnc' : G.ancIn K' J' = K' := by
    apply Finset.Subset.antisymm (G.ancIn_subset K' J')
    calc K' = G.ancIn K' C := (PGIDHorizon.ancIn_ancIn G L C).symm
      _ ⊆ G.ancIn K' J' := G.ancIn_mono_right K' hC_sub_J'
  exact ⟨hA_sub_K', hK'_sub_K.trans hInv.K_sub_Q, hJ'_eq, hAnc'⟩

private lemma ancIn_sdiff_W_eq_eqOnly {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {Y J₀ : Finset V} (hJ₀W : J₀ ⊆ dgW G X_T Y_T) :
    G.ancIn (Finset.univ \ Y) J₀ = G.ancIn (dgW G X_T Y_T \ Y) J₀ := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨y, hy, _, hpath⟩
    have hyJ : y ∈ J₀ := (Finset.mem_inter.mp hy).1
    have hyY : y ∈ Finset.univ \ Y := (Finset.mem_inter.mp hy).2
    have hstay : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y)) a y →
        a ∈ dgW G X_T Y_T \ Y ∧ Relation.ReflTransGen (G.dirIn (dgW G X_T Y_T \ Y)) a y := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · exact ⟨Finset.mem_sdiff.mpr ⟨hJ₀W hyJ, (Finset.mem_sdiff.mp hyY).2⟩, Relation.ReflTransGen.refl⟩
      · intro a b hab _ ih
        have haW : a ∈ dgW G X_T Y_T := dgW_ancestral (Finset.mem_sdiff.mp ih.1).1 hab.2.2
        have haWY : a ∈ dgW G X_T Y_T \ Y := Finset.mem_sdiff.mpr ⟨haW, (Finset.mem_sdiff.mp hab.1).2⟩
        exact ⟨haWY, Relation.ReflTransGen.head ⟨haWY, ih.1, hab.2.2⟩ ih.2⟩
    rcases hstay v hpath with ⟨hvWY, hpath'⟩
    exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨hyJ,
      Finset.mem_sdiff.mpr ⟨hJ₀W hyJ, (Finset.mem_sdiff.mp hyY).2⟩⟩, hvWY, hpath'⟩
  · intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨y, hy, hvWY, hpath⟩
    have hsub : dgW G X_T Y_T \ Y ⊆ Finset.univ \ Y :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
      hsub (Finset.mem_inter.mp hy).2⟩, hsub hvWY,
      Relation.ReflTransGen.mono (fun _ _ h => G.dirIn_mono hsub h) _ _ hpath⟩

/-- Every retained district-guard sequent `(C, A)` is derivable inside the pure `ofEq`-only
graph calculus `EqGeneralTNGenInvDerivable` (using only `input`, `r1`, `canon_down`, `r2`)! -/
theorem stabilize_retained_sequent_eqOnly {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} {p : Finset V × Finset V} (hp : p ∈ 𝒟) (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E)
    (hRet : (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
      (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).2 =
      A_E.biUnion dgF) :
    EqGeneralTNGenInvDerivable G 𝒟 (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T)) (A_E.biUnion dgF) := by
  let W := dgW G X_T Y_T
  let Q := W \ p.2
  let J₀ := p.1 ∩ W
  let K₀ := G.ancIn Q J₀
  let A := A_E.biUnion dgF
  let C := A ∩ J₀
  have hInvAll : ∀ m : ℕ,
      ShrinkInv G Q J₀ A C ((shrinkStep G C)^[m] (J₀, K₀)).1
        ((shrinkStep G C)^[m] (J₀, K₀)).2 := by
    intro m; induction m with
    | zero => exact shrinkInv_init_eqOnly hpDisj hS
    | succ m ih => rw [Function.iterate_succ_apply']; exact shrinkStep_preserves_eqOnly hS ih
  have hDer : ∀ k : ℕ,
      EqGeneralTNGenInvDerivable G 𝒟 ((shrinkStep G C)^[k] (J₀, K₀)).1
        ((shrinkStep G C)^[k] (J₀, K₀)).2 := by
    intro k; induction k with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq]
      have hIn : EqGeneralTNGenInvDerivable G 𝒟 p.1 (Finset.univ \ p.2) := .input hp hpDisj
      have hpSub : p.1 ⊆ Finset.univ \ p.2 := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hpDisj hv⟩
      have hR1 : EqGeneralTNGenInvDerivable G 𝒟 J₀ (Finset.univ \ p.2) :=
        .r1 hpSub Finset.inter_subset_left hIn
      have hCD := EqGeneralTNGenInvDerivable.canon_down (Finset.inter_subset_left.trans hpSub) hR1
      rwa [ancIn_sdiff_W_eq_eqOnly Finset.inter_subset_right] at hCD
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set JK := (shrinkStep G C)^[k] (J₀, K₀)
      have hInv := hInvAll k
      set D := PGIDHorizon.latProjCCompOfSet G (JK.2 \ JK.1) JK.1 C
      set L := latProjBlock G (JK.2 \ JK.1) D
      set K' := G.ancIn L C
      set J' := D ∩ K'
      have hJK : JK.1 ⊆ JK.2 := hInv.J_eq_inter ▸ Finset.inter_subset_right
      have hR2 : EqGeneralTNGenInvDerivable G 𝒟 D L := .r2 C hJK hInv.anc_eq ih
      have hDL : D ⊆ L := PGIDHorizon.subset_latProjBlock G (JK.2 \ JK.1) D
      have hR1 : EqGeneralTNGenInvDerivable G 𝒟 J' L := .r1 hDL Finset.inter_subset_left hR2
      have hCD : EqGeneralTNGenInvDerivable G 𝒟 J' (G.ancIn L J') :=
        .canon_down (Finset.inter_subset_left.trans hDL) hR1
      have hC_sub_J : C ⊆ JK.1 := by
        rw [hInv.J_eq_inter]
        exact Finset.subset_inter Finset.inter_subset_right (Finset.inter_subset_left.trans hInv.A_sub_K)
      have hC_sub_J' : C ⊆ J' := by
        have hInv' := hInvAll (k + 1)
        rw [Function.iterate_succ_apply'] at hInv'
        exact Finset.subset_inter (PGIDHorizon.subset_latProjCCompOfSet G hC_sub_J)
          (Finset.inter_subset_left.trans hInv'.A_sub_K)
      have hAncEq : G.ancIn L J' = K' := by
        apply Finset.Subset.antisymm
        · intro v hv
          rcases G.mem_ancIn_iff.mp hv with ⟨y, hy, hvL, hp1⟩
          have hyK' : y ∈ K' := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
          rcases G.mem_ancIn_iff.mp hyK' with ⟨c, hc, _, hp2⟩
          exact G.mem_ancIn_iff.mpr ⟨c, hc, hvL, hp1.trans hp2⟩
        · exact G.ancIn_mono_right L hC_sub_J'
      rwa [hAncEq] at hCD
  have hFinal := hDer (Fintype.card V + 1)
  have hInvF := hInvAll (Fintype.card V + 1)
  have hJ : (stabilize G C J₀ K₀).1 = C := by
    have hRet' : ((shrinkStep G C)^[Fintype.card V + 1] (J₀, K₀)).2 = A := hRet
    change ((shrinkStep G C)^[Fintype.card V + 1] (J₀, K₀)).1 = A ∩ J₀
    rw [hInvF.J_eq_inter, hRet', Finset.inter_comm]
  change EqGeneralTNGenInvDerivable G 𝒟 (stabilize G C J₀ K₀).1 (stabilize G C J₀ K₀).2 at hFinal
  rwa [hJ, hRet] at hFinal

open Classical in
/-- **HEADLINE THEOREM 2F (`eqOnly_of_guardGenInvTNEq`):**
Direct bridge from Module #133's district-guard hypergraph into the pure `ofEq`-only graph
calculus `EqGeneralTNGenInvIdentifies`: whenever the extracted district-guard tensor test
`(dgInc G X_T Y_T, districtGuardPrem G 𝒟 X_T Y_T)` has a pure `GenInvTNEq` derivation,
the target `(X_T, Y_T)` is derivable in `EqGeneralTNGenInvIdentifies`! -/
theorem eqOnly_of_guardGenInvTNEq
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hEq : GenInvTNEq (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T)
      (fullExpr (dgInc G X_T Y_T) false) (fullExpr (dgInc G X_T Y_T) true)) :
    EqGeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  by_cases hXempty : X_T = ∅
  · subst hXempty; exact .empty _
  · have hXP : X_T ⊆ dgP_T Y_T := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hXY hv⟩
    have hXT : X_T ⊆ dgT G X_T Y_T := G.subset_ancIn hXP
    refine .canon_up hXP ?_
    refine .tnHyperGenInv
      (dgF (G := G) (X_T := X_T) (Y_T := Y_T))
      (dgI (G := G) (X_T := X_T) (Y_T := Y_T))
      (dgInc G X_T Y_T)
      (districtGuardPrem G 𝒟 X_T Y_T)
      hXT
      (dgF_biUnion_univ G X_T Y_T)
      (dgF_pairwise_disjoint G X_T Y_T)
      (dgF_pairwise_noCrossLatent G X_T Y_T)
      (dgI_biUnion_univ G X_T Y_T)
      (dgI_pairwise_disjoint G X_T Y_T)
      (dgInc_biUnion_univ G X_T Y_T)
      (dgInc_dep G X_T Y_T)
      ?_ ?_ hEq
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨p, A_E⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨_, hS, _⟩
      dsimp only; rw [dgOpen_internal_eq hS]; exact Finset.sdiff_subset
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨p, A_E⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨hProd, hS, hRet⟩
      have hp : p ∈ 𝒟 := (Finset.mem_product.mp hProd).1
      dsimp only
      rw [dgOpen_internal_eq hS, Finset.sdiff_sdiff_eq_self Finset.inter_subset_left]
      exact stabilize_retained_sequent_eqOnly hp (hD p hp) hS hRet

private lemma hyperTNEntails_pullback_of_iso {E₁ L₁ E₂ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype L₁] [DecidableEq L₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype L₂] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    {Prem₁ : Finset (Finset E₁ × Finset L₁)} {Prem₂ : Finset (Finset E₂ × Finset L₂)}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e, inc₂ (eE e) = (inc₁ e).map eL.toEmbedding)
    (hPremEq : Prem₂ = Prem₁.image (fun p => (p.1.map eE.toEmbedding, p.2.map eL.toEmbedding)))
    (hEnt₂ : HyperTNEntails inc₂ Prem₂) :
    HyperTNEntails inc₁ Prem₁ := by
  intro Dom _ _ T₁ T₂ hPremT
  let Dom' : L₂ → Type := fun l' => Dom (eL.symm l')
  let liftT (T : ∀ e : E₁, HNTensor Dom (inc₁ e)) :
      ∀ e' : E₂, HNTensor Dom' (inc₂ e') := fun e' x =>
    T (eE.symm e') (fun l =>
      let l' := eL l.val
      have hl' : l' ∈ inc₂ e' := by
        have := hInc (eE.symm e'); rw [eE.apply_symm_apply] at this
        rw [this]; exact Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩
      cast (by simp [Dom', l']) (x ⟨l', hl'⟩))
  have hEval : ∀ (T : ∀ e : E₁, HNTensor Dom (inc₁ e))
      (A : Finset E₁) (O : Finset L₁)
      (x : LegAssign Dom' (O.map eL.toEmbedding)),
      evalSubTN inc₂ (liftT T) (A.map eE.toEmbedding) (O.map eL.toEmbedding) x =
      evalSubTN inc₁ T A O (fun l =>
        cast (by simp [Dom']) (x ⟨eL l.val, Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩)) := by
    intro T A O x
    have hBi : (A.map eE.toEmbedding).biUnion inc₂ = (A.biUnion inc₁).map eL.toEmbedding := by
      ext l'; simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hl'⟩
        rw [hInc e] at hl'; rcases Finset.mem_map.mp hl' with ⟨l, hl, rfl⟩
        exact ⟨l, ⟨e, he, hl⟩, rfl⟩
      · rintro ⟨l, ⟨e, he, hl⟩, rfl⟩
        exact ⟨eE e, ⟨e, he, rfl⟩, by rw [hInc e]; exact Finset.mem_map.mpr ⟨l, hl, rfl⟩⟩
    let W1 := A.biUnion inc₁ \ O
    let W2 := (A.map eE.toEmbedding).biUnion inc₂ \ O.map eL.toEmbedding
    have hW : W2 = W1.map eL.toEmbedding := by dsimp only [W1, W2]; rw [hBi, Finset.map_sdiff]
    let eW : LegAssign Dom W1 ≃ LegAssign Dom' W2 :=
      { toFun := fun w l' =>
          have hl : eL.symm l'.val ∈ W1 := by
            have hm : l'.val ∈ W1.map eL.toEmbedding := hW ▸ l'.2
            rcases Finset.mem_map.mp hm with ⟨l0, hl0, hEq⟩
            exact (eL.injective (hEq.trans (eL.apply_symm_apply l'.val).symm)) ▸ hl0
          w ⟨eL.symm l'.val, hl⟩
        invFun := fun w' l =>
          cast (by simp [Dom']) (w' ⟨eL l.val, hW.symm ▸ Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩)
        left_inv := fun w => funext fun l => by
          have hSub : ∀ (l₁ l₂ : L₁) (h : l₁ = l₂) (h1 : l₁ ∈ W1) (h2 : l₂ ∈ W1),
              cast (congrArg Dom h) (w ⟨l₁, h1⟩) = w ⟨l₂, h2⟩ := fun _ _ h _ _ => by subst h; rfl
          exact hSub (eL.symm (eL l.val)) l.val (eL.symm_apply_apply l.val) _ l.2
        right_inv := fun w' => funext fun ⟨l', hl'⟩ => by
          have hSub : ∀ (a b : L₂) (h : a = b) (ha : a ∈ W2) (hb : b ∈ W2),
              cast (by simp [Dom', h]) (w' ⟨a, ha⟩) = w' ⟨b, hb⟩ := fun _ _ h _ _ => by subst h; rfl
          exact hSub (eL (eL.symm l')) l' (eL.apply_symm_apply l') _ hl' }
    let eF : ↥A ≃ ↥(A.map eE.toEmbedding) :=
      { toFun := fun e => ⟨eE e.val, Finset.mem_map.mpr ⟨e.val, e.2, rfl⟩⟩
        invFun := fun e' => ⟨eE.symm e'.val, by
          rcases Finset.mem_map.mp e'.2 with ⟨a, ha, hEq⟩
          exact (eE.injective (hEq.trans (eE.apply_symm_apply e'.val).symm)) ▸ ha⟩
        left_inv := fun e => Subtype.ext (eE.symm_apply_apply e.val)
        right_inv := fun e' => Subtype.ext (eE.apply_symm_apply e'.val) }
    unfold evalSubTN
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w _
    rw [← Equiv.prod_comp eF]
    apply Finset.prod_congr rfl; intro ⟨e, heA⟩ _
    dsimp only [eF, Equiv.coe_fn_mk, liftT]
    have hTeq : ∀ (e₁ e₂ : E₁) (he : e₁ = e₂)
        (f₁ : LegAssign Dom (inc₁ e₁)) (f₂ : LegAssign Dom (inc₁ e₂)),
        (∀ l (h1 : l ∈ inc₁ e₁) (h2 : l ∈ inc₁ e₂), f₁ ⟨l, h1⟩ = f₂ ⟨l, h2⟩) →
        T e₁ f₁ = T e₂ f₂ := fun _ _ he _ _ h => by subst he; exact congrArg (T _) (funext fun l => h l.val l.2 l.2)
    apply hTeq (eE.symm (eE e)) e (eE.symm_apply_apply e)
    intro l h1 h2
    by_cases hlO : l ∈ O
    · have hlO' : eL l ∈ O.map eL.toEmbedding := Finset.mem_map.mpr ⟨l, hlO, rfl⟩
      simp only [hlO, hlO', ↓reduceDIte]
    · have hlO' : eL l ∉ O.map eL.toEmbedding := fun h => by
        rcases Finset.mem_map.mp h with ⟨l0, hl0, hEq⟩; exact hlO (eL.injective hEq ▸ hl0)
      simp only [hlO, hlO', ↓reduceDIte, eW, Equiv.coe_fn_mk]
      have hSub : ∀ (l₁ l₂ : L₁) (h : l₁ = l₂) (ha : l₁ ∈ W1) (hb : l₂ ∈ W1),
          cast (congrArg Dom h) (w ⟨l₁, ha⟩) = w ⟨l₂, hb⟩ := fun _ _ h _ _ => by subst h; rfl
      exact hSub (eL.symm (eL l)) l (eL.symm_apply_apply l) _ _
  have hPrem' : ∀ q ∈ Prem₂, evalSubTN inc₂ (liftT T₁) q.1 q.2 = evalSubTN inc₂ (liftT T₂) q.1 q.2 := by
    intro q hq
    rw [hPremEq] at hq
    rcases Finset.mem_image.mp hq with ⟨⟨A, O⟩, hAO, rfl⟩
    funext x
    rw [hEval T₁ A O x, hEval T₂ A O x, hPremT (A, O) hAO]
  have hFull := congrFun (hEnt₂ Dom' (liftT T₁) (liftT T₂) hPrem') emptyLegAssign
  funext x₀
  have hx₀ : x₀ = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.val l.2)
  rw [hx₀]
  have hU : (Finset.univ : Finset E₁).map eE.toEmbedding = Finset.univ := by
    ext e'; simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact ⟨eE.symm e', eE.apply_symm_apply e'⟩
  have hE0 : (∅ : Finset L₁).map eL.toEmbedding = ∅ := by simp
  have hEqE : ∀ (U' : Finset E₂) (E' : Finset L₂) (hU' : U' = Finset.univ) (hE' : E' = ∅)
      (T : ∀ e' : E₂, HNTensor Dom' (inc₂ e')),
      evalSubTN inc₂ T U' E' (cast (congrArg (LegAssign Dom') hE'.symm) (emptyLegAssign (Dom := Dom'))) =
      evalFullTN inc₂ T ∅ emptyLegAssign := fun _ _ hU' hE' _ => by
    subst hU'; subst hE'; rfl
  have hF1 := hEval T₁ Finset.univ ∅ (cast (congrArg (LegAssign Dom') hE0.symm) (emptyLegAssign (Dom := Dom')))
  have hF2 := hEval T₂ Finset.univ ∅ (cast (congrArg (LegAssign Dom') hE0.symm) (emptyLegAssign (Dom := Dom')))
  have hEqX : (fun l : (∅ : Finset L₁) =>
      cast (by simp [Dom']) ((cast (congrArg (LegAssign Dom') hE0.symm) (emptyLegAssign (Dom := Dom')) :
        LegAssign Dom' ((∅ : Finset L₁).map eL.toEmbedding))
        ⟨eL l.val, Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩)) = (emptyLegAssign (Dom := Dom)) :=
    funext fun l => False.elim (Finset.notMem_empty l.val l.2)
  rw [hEqE _ _ hU hE0, hEqX] at hF1 hF2
  exact hF1.symm.trans (hFull.trans hF2)

/-- **Corollary 2G (`eqOnly_of_guardTheta122`):**
Whenever a causal query `(G, 𝒟, X_T, Y_T)` is `PGIdentifiable` and its district-guard test is
isomorphic to a proper connected exact-boundary `Θ(1,2,2)` instance, it is derivable in the
pure `ofEq`-only graph calculus `EqGeneralTNGenInvIdentifies`! -/
theorem eqOnly_of_guardTheta122
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hPG : PGIdentifiable G 𝒟 X_T Y_T)
    (eE : Fin 4 ≃ DgE G X_T Y_T) (eL : Fin 5 ≃ DgL G X_T Y_T)
    (hInc : ∀ e, dgInc G X_T Y_T (eE e) = (TCMultiPortNoGoAndTheta122.theta122Inc e).map eL.toEmbedding)
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremEq : districtGuardPrem G 𝒟 X_T Y_T =
      Prem.image (fun p => (p.1.map eE.toEmbedding, p.2.map eL.toEmbedding)))
    (hProp : ∀ p ∈ Prem, p.1 ≠ Finset.univ)
    (hConn : ∀ p ∈ Prem, IsFactorConn TCMultiPortNoGoAndTheta122.theta122Inc p.1)
    (hBdry : ∀ p ∈ Prem, IsExactBoundary TCMultiPortNoGoAndTheta122.theta122Inc p.1 p.2) :
    EqGeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  by_cases hXempty : X_T = ∅
  · subst hXempty; exact .empty _
  · have hXne : X_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
    have hEntGuard : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
      by_contra hNot
      exact not_hyperTNEntails_districtGuard_implies_not_PG hD hXY hXne hNot hPG
    have hEntTheta : HyperTNEntails TCMultiPortNoGoAndTheta122.theta122Inc Prem :=
      hyperTNEntails_pullback_of_iso eE eL hInc hPremEq hEntGuard
    have hThetaEq := (theta122_genInvTNEq_iff_entails Prem hProp hConn hBdry).mpr hEntTheta
    have hGuardEq := genInvTNEq_of_iso (Prem₂ := districtGuardPrem G 𝒟 X_T Y_T) eE eL hInc
      (fun p hp => by rw [hPremEq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩) hThetaEq
    exact eqOnly_of_guardGenInvTNEq hD hXY hGuardEq

/-- **Corollary 2H (`eqOnly_of_guardClosedLobe34`):**
Whenever a causal query `(G, 𝒟, X_T, Y_T)` is `PGIdentifiable` and its district-guard test is
isomorphic to a connected closed-lobe figure-eight `C_m ∨ C_n` (`m, n ∈ {3, 4}`), it is derivable
in the pure `ofEq`-only graph calculus `EqGeneralTNGenInvIdentifies`! -/
theorem eqOnly_of_guardClosedLobe34
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hPG : PGIdentifiable G 𝒟 X_T Y_T)
    {m n : ℕ} [NeZero m] [NeZero n] (hm : m = 3 ∨ m = 4) (hn : n = 3 ∨ n = 4)
    (eE : Fig8Site m n ≃ DgE G X_T Y_T) (eL : Fig8Leg m n ≃ DgL G X_T Y_T)
    (hInc : ∀ e, dgInc G X_T Y_T (eE e) = (figure8Inc m n e).map eL.toEmbedding)
    (P : Finset (Finset (Fig8Site m n)))
    (hPremEq : districtGuardPrem G 𝒟 X_T Y_T =
      (exactPremSet (figure8Inc m n) P).image (fun p => (p.1.map eE.toEmbedding, p.2.map eL.toEmbedding)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc m n) A)
    (hClosed : EveryHubInputClosesLobe m n P) :
    EqGeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  by_cases hXempty : X_T = ∅
  · subst hXempty; exact .empty _
  · have hXne : X_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
    have hEntGuard : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
      by_contra hNot
      exact not_hyperTNEntails_districtGuard_implies_not_PG hD hXY hXne hNot hPG
    have hEntFig8 : HyperTNEntails (figure8Inc m n) (exactPremSet (figure8Inc m n) P) :=
      hyperTNEntails_pullback_of_iso eE eL hInc hPremEq hEntGuard
    have hFig8Eq := (closedLobe34_genInvTNEq_iff_entails hm hn P hConn hClosed).mpr hEntFig8
    have hGuardEq := genInvTNEq_of_iso (Prem₂ := districtGuardPrem G 𝒟 X_T Y_T) eE eL hInc
      (fun p hp => by rw [hPremEq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩) hFig8Eq
    exact eqOnly_of_guardGenInvTNEq hD hXY hGuardEq

end GraphLevelEqBridge

end PureSyntacticCompilation


/-! ==========================================================================
## Part 3 — All-Characteristic Field-SEM Soundness, Prime-Field Obstructions, and `𝔽₁₆` Bow Witness
(`14a.md` §4 & `14a-finite-field-guard.md`)
========================================================================== -/

section AllCharFieldSEMSoundnessAndRestrictions

open scoped BigOperators
open CausalModel GeneralizedQ PartialScope TCCompleteness
open TransferCalculus hiding paSet
open TCSyntacticGraphSeparation TCRationalTransportAndFieldAffRelNoGo

/-! ### 3a. Integer Polynomial Clearing & All-Characteristic 10-Constructor Soundness -/

section AllCharSoundness

open scoped Classical

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Integer polynomial latent prior entry `P(u = x)` in `MvPolynomial (ModelParam G D DomU) ℤ`. -/
noncomputable def polyPUInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (u : U) (x : DomU u) : MvPolynomial (ModelParam G D DomU) ℤ :=
  if h : x = Classical.arbitrary (DomU u) then
    1 - ∑ y ∈ Finset.univ.erase (Classical.arbitrary (DomU u)),
      if hy : y = Classical.arbitrary (DomU u) then 0 else MvPolynomial.X (.u u y hy)
  else MvPolynomial.X (.u u x h)

/-- Integer polynomial CPT entry `P(v = obs v | pa(v), uPa(v))` in `MvPolynomial (ModelParam G D DomU) ℤ`. -/
noncomputable def polyPVInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (v : V) (obs : ObsAssign D) (lat : ∀ u : U, DomU u) : MvPolynomial (ModelParam G D DomU) ℤ :=
  let paObs : ∀ w : G.pa v, D.Dom w.val := fun w => obs w.val
  let paLat : ∀ u : G.uPa v, DomU u.val := fun u => lat u.val
  if h : obs v = Classical.arbitrary (D.Dom v) then
    1 - ∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
      if hval : val = Classical.arbitrary (D.Dom v) then 0
      else MvPolynomial.X (.v v paObs paLat val hval)
  else MvPolynomial.X (.v v paObs paLat (obs v) h)

/-- Integer polynomial c-factor `Q[S](obs)`. -/
noncomputable def polyQInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (S : Finset V) (obs : ObsAssign D) : MvPolynomial (ModelParam G D DomU) ℤ :=
  ∑ lat : (∀ u : U, DomU u),
    (∏ v ∈ S, polyPVInt G D DomU v obs lat) * (∏ u : U, polyPUInt G D DomU u (lat u))

/-- Integer polynomial interventional query `Q(X, Y)(obs)`. -/
noncomputable def polyQXYInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (X Y : Finset V) (obs : ObsAssign D) : MvPolynomial (ModelParam G D DomU) ℤ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    polyQInt G D DomU (Finset.univ \ Y) obs'

/-- Integer polynomial sequent query `polyQueryInt X P obs = Q(X, V \ P)(obs)`. -/
noncomputable def polyQueryInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (X P : Finset V) (obs : ObsAssign D) : MvPolynomial (ModelParam G D DomU) ℤ :=
  polyQXYInt G D DomU X (Finset.univ \ P) obs

private lemma map_polyPUInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (u : U) (x : DomU u) :
    MvPolynomial.map (Int.castRingHom ℚ) (polyPUInt G D DomU u x) = polyPU G D DomU u x := by
  unfold polyPUInt polyPU
  by_cases h : x = Classical.arbitrary (DomU u)
  · simp only [h, ↓reduceDIte, map_sub, map_one, map_sum]
    congr 1; apply Finset.sum_congr rfl; intro y _
    split_ifs <;> simp [MvPolynomial.map_X]
  · simp only [h, ↓reduceDIte, MvPolynomial.map_X]

private lemma map_polyPVInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (v : V) (obs : ObsAssign D) (lat : ∀ u : U, DomU u) :
    MvPolynomial.map (Int.castRingHom ℚ) (polyPVInt G D DomU v obs lat) = polyPV G D DomU v obs lat := by
  unfold polyPVInt polyPV; dsimp only
  by_cases h : obs v = Classical.arbitrary (D.Dom v)
  · simp only [h, ↓reduceDIte, map_sub, map_one, map_sum]
    congr 1; apply Finset.sum_congr rfl; intro val _
    split_ifs <;> simp [MvPolynomial.map_X]
  · simp only [h, ↓reduceDIte, MvPolynomial.map_X]

private lemma map_polyQInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (S : Finset V) (obs : ObsAssign D) :
    MvPolynomial.map (Int.castRingHom ℚ) (polyQInt G D DomU S obs) = polyQ G D DomU S obs := by
  unfold polyQInt polyQ
  simp only [map_sum, map_mul, map_prod, map_polyPVInt, map_polyPUInt]

private lemma map_polyQXYInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (X Y : Finset V) (obs : ObsAssign D) :
    MvPolynomial.map (Int.castRingHom ℚ) (polyQXYInt G D DomU X Y obs) = polyQXY G D DomU X Y obs := by
  unfold polyQXYInt polyQXY
  simp only [map_sum, map_polyQInt]

private lemma map_polyQueryInt (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (X P : Finset V) (obs : ObsAssign D) :
    MvPolynomial.map (Int.castRingHom ℚ) (polyQueryInt G D DomU X P obs) = polyQuery G D DomU X P obs :=
  map_polyQXYInt G D DomU X (Finset.univ \ P) obs

private lemma eval₂Hom_polyPUInt {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (u : U) (x : M.DomU u) :
    MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M) (polyPUInt G D M.DomU u x) = M.pU u x := by
  unfold polyPUInt
  by_cases h : x = Classical.arbitrary (M.DomU u)
  · simp only [h, ↓reduceDIte, map_sub, map_one, map_sum]
    have hsum : (∑ y ∈ Finset.univ.erase (Classical.arbitrary (M.DomU u)),
        MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M)
          (if hy : y = Classical.arbitrary (M.DomU u) then 0 else MvPolynomial.X (.u u y hy))) =
        ∑ y ∈ Finset.univ.erase (Classical.arbitrary (M.DomU u)), M.pU u y := by
      apply Finset.sum_congr rfl; intro y hy
      have hne : y ≠ Classical.arbitrary (M.DomU u) := (Finset.mem_erase.mp hy).1
      simp only [hne, ↓reduceDIte, MvPolynomial.eval₂Hom_X', paramOf]
    rw [hsum]
    have htot := M.pU_sum_one u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Classical.arbitrary (M.DomU u)))] at htot
    exact (eq_sub_of_add_eq htot).symm
  · simp only [h, ↓reduceDIte, MvPolynomial.eval₂Hom_X', paramOf]

private lemma eval₂Hom_polyPVInt {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (v : V) (obs : ObsAssign D) (lat : ∀ u : U, M.DomU u) :
    MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M) (polyPVInt G D M.DomU v obs lat) =
      M.pV v obs lat := by
  have hmatch : ∀ (val : D.Dom v) (hval : val ≠ Classical.arbitrary (D.Dom v)),
      paramOf M (.v v (fun w => obs w.val) (fun u => lat u.val) val hval) =
        M.pV v (Function.update obs v val) lat := by
    intro val hval; dsimp only [paramOf]
    apply M.pV_local
    · simp
    · intro w hw
      have hne : w ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hw))
      have hpa : w ∈ G.pa v := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
      rw [Function.update_of_ne hne]; simp only [hne, hpa, ↓reduceDIte]
    · intro u hu
      have hupa : u ∈ G.uPa v := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      simp only [hupa, ↓reduceDIte]
  unfold polyPVInt; dsimp only
  by_cases h : obs v = Classical.arbitrary (D.Dom v)
  · simp only [h, ↓reduceDIte, map_sub, map_one, map_sum]
    have hsum : (∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
        MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M)
          (if hval : val = Classical.arbitrary (D.Dom v) then 0
           else MvPolynomial.X (.v v (fun w => obs w.val) (fun u => lat u.val) val hval))) =
        ∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
          M.pV v (Function.update obs v val) lat := by
      apply Finset.sum_congr rfl; intro val hval
      have hne : val ≠ Classical.arbitrary (D.Dom v) := (Finset.mem_erase.mp hval).1
      simp only [hne, ↓reduceDIte, MvPolynomial.eval₂Hom_X', hmatch val hne]
    rw [hsum]
    have htot := M.pV_sum_one v obs lat
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Classical.arbitrary (D.Dom v)))] at htot
    have hupd : Function.update obs v (Classical.arbitrary (D.Dom v)) = obs := by
      rw [← h, Function.update_eq_self]
    rw [hupd] at htot
    exact (eq_sub_of_add_eq htot).symm
  · simp only [h, ↓reduceDIte, MvPolynomial.eval₂Hom_X', hmatch (obs v) h, Function.update_eq_self]

private lemma eval₂Hom_polyQInt {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (S : Finset V) (obs : ObsAssign D) :
    MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M) (polyQInt G D M.DomU S obs) =
      fieldQ M S obs := by
  unfold polyQInt fieldQ
  simp only [map_sum, map_mul, map_prod, eval₂Hom_polyPVInt, eval₂Hom_polyPUInt]

private lemma eval₂Hom_polyQXYInt {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (X Y : Finset V) (obs : ObsAssign D) :
    MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M) (polyQXYInt G D M.DomU X Y obs) =
      fieldQXY M X Y obs := by
  unfold polyQXYInt fieldQXY
  simp only [map_sum, eval₂Hom_polyQInt]

private lemma eval₂Hom_polyQueryInt {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (X P : Finset V) (obs : ObsAssign D) :
    MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M) (polyQueryInt G D M.DomU X P obs) =
      fieldQuery M X P obs :=
  eval₂Hom_polyQXYInt M X (Finset.univ \ P) obs

/-- **All-Characteristic Integer Polynomial Identity Transfer (`fieldCausalModel_intPoly_transfer`):**
Any identity in `MvPolynomial (ModelParam G D M.DomU) ℤ` that holds on all strictly positive
rational models `posModelOfRat` holds identically in `MvPolynomial _ ℤ` (hence in `M` over EVERY
field `k` of ANY characteristic, including `CharP k p` for every prime `p`!). -/
theorem fieldCausalModel_intPoly_transfer
    {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D)
    (P Q : MvPolynomial (ModelParam G D M.DomU) ℤ)
    (hreal : ∀ (r : ModelParam G D M.DomU → ℚ),
      (∀ i, 0 < r i ∧ r i < paramBound G D M.DomU i) →
      ((MvPolynomial.eval r (MvPolynomial.map (Int.castRingHom ℚ) P) : ℚ) : ℝ) =
      ((MvPolynomial.eval r (MvPolynomial.map (Int.castRingHom ℚ) Q) : ℚ) : ℝ)) :
    MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M) P =
      MvPolynomial.eval₂Hom (Int.castRingHom k) (paramOf M) Q := by
  have hDiffQ : MvPolynomial.map (Int.castRingHom ℚ) P - MvPolynomial.map (Int.castRingHom ℚ) Q = 0 :=
    mvPoly_eq_zero_of_eval_pos_rat (paramBound G D M.DomU) (paramBound_pos G D M.DomU) _
      (fun r hr => by
        rw [map_sub, sub_eq_zero]
        exact Rat.cast_injective (hreal r hr))
  have hEqQ : MvPolynomial.map (Int.castRingHom ℚ) P = MvPolynomial.map (Int.castRingHom ℚ) Q :=
    sub_eq_zero.mp hDiffQ
  have hEqZ : P = Q := MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hEqQ
  rw [hEqZ]

lemma fieldQuery_empty_allChar {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (P : Finset V) (obs : ObsAssign D) :
    fieldQuery M ∅ P obs = 1 := by
  have h := fieldCausalModel_intPoly_transfer M (polyQueryInt G D M.DomU ∅ P obs) 1 (fun r hr => by
    rw [map_polyQueryInt, map_one, map_one, Rat.cast_one, ← posModelOfRat_Query G D M.DomU r hr]
    exact QXY_empty_eq_one (posModelOfRat G D M.DomU r hr) P obs)
  rwa [eval₂Hom_polyQueryInt, map_one] at h

lemma fieldQuery_canon_allChar {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {X P : Finset V} (hXP : X ⊆ P) (obs : ObsAssign D) :
    fieldQuery M X P obs = fieldQuery M X (G.ancIn P X) obs := by
  have h := fieldCausalModel_intPoly_transfer M
    (polyQueryInt G D M.DomU X P obs) (polyQueryInt G D M.DomU X (G.ancIn P X) obs) (fun r hr => by
      rw [map_polyQueryInt, map_polyQueryInt, ← posModelOfRat_Query G D M.DomU r hr,
          ← posModelOfRat_Query G D M.DomU r hr]
      exact QXY_canon (posModelOfRat G D M.DomU r hr) hXP obs)
  rwa [eval₂Hom_polyQueryInt, eval₂Hom_polyQueryInt] at h

lemma fieldQuery_r1_allChar {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {X P X' : Finset V} (hXP : X ⊆ P) (hX'X : X' ⊆ X)
    (obs : ObsAssign D) :
    fieldQuery M X' P obs = fieldSumOver (X \ X') (fieldQuery M X P) obs := by
  let rhs : MvPolynomial (ModelParam G D M.DomU) ℤ :=
    ∑ o ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (X \ X')) obs' obs),
      polyQueryInt G D M.DomU X P o
  have h := fieldCausalModel_intPoly_transfer M (polyQueryInt G D M.DomU X' P obs) rhs (fun r hr => by
    simp only [rhs, map_sum, map_polyQueryInt, Rat.cast_sum, ← posModelOfRat_Query G D M.DomU r hr]
    have hdisj : Disjoint X (Finset.univ \ P) :=
      Finset.disjoint_right.mpr fun v hv hvX => (Finset.mem_sdiff.mp hv).2 (hXP hvX)
    have hm := QXY_marginal (posModelOfRat G D M.DomU r hr) (Z := X \ X') Finset.sdiff_subset hdisj obs
    rw [Finset.sdiff_sdiff_eq_self hX'X] at hm
    exact hm.symm)
  rw [eval₂Hom_polyQueryInt] at h
  simpa only [rhs, map_sum, eval₂Hom_polyQueryInt, fieldSumOver] using h

lemma fieldQ_union_of_no_cross_confounder_allChar {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hlat : NoCrossLatent G S₁ S₂) (obs : ObsAssign D) :
    fieldQ M (S₁ ∪ S₂) obs = fieldQ M S₁ obs * fieldQ M S₂ obs := by
  have h := fieldCausalModel_intPoly_transfer M
    (polyQInt G D M.DomU (S₁ ∪ S₂) obs) (polyQInt G D M.DomU S₁ obs * polyQInt G D M.DomU S₂ obs)
    (fun r hr => by
      simp only [map_mul, map_polyQInt, Rat.cast_mul, ← posModelOfRat_Q G D M.DomU r hr]
      exact (posModelOfRat G D M.DomU r hr).Q_union_of_no_cross_confounder hdisj hlat obs)
  simpa only [map_mul, eval₂Hom_polyQInt] using h

lemma fieldQ_biUnion_factor_allChar {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {ι : Type} [DecidableEq ι] (A : Finset ι) (F : ι → Finset V)
    (hdisj : ∀ e₁ e₂ : ι, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hlat : ∀ e₁ e₂ : ι, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂)) (obs : ObsAssign D) :
    fieldQ M (A.biUnion F) obs = ∏ e ∈ A, fieldQ M (F e) obs := by
  induction A using Finset.induction_on with
  | empty => simp [fieldQ_empty]
  | @insert e A' he ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert he]
    have hd : Disjoint (F e) (A'.biUnion F) := Finset.disjoint_right.mpr fun v hv hve => by
      rcases Finset.mem_biUnion.mp hv with ⟨e', he', hve'⟩
      exact Finset.disjoint_left.mp (hdisj e e' (fun h => he (h ▸ he'))) hve hve'
    have hl : NoCrossLatent G (F e) (A'.biUnion F) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨e', he', hwe'⟩
      exact hlat e e' (fun h => he (h ▸ he')) u ⟨h1, w, hwe', huw⟩
    rw [fieldQ_union_of_no_cross_confounder_allChar M hd hl, ih]

lemma fieldQuery_r4_factor_allChar {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {X S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hlat : NoCrossLatent G S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) (obs : ObsAssign D) :
    fieldQuery M X (S₁ ∪ S₂) obs =
      fieldQuery M (openIdx G X (S₁ ∪ S₂) S₁) S₁ obs *
      fieldQuery M (openIdx G X (S₁ ∪ S₂) S₂) S₂ obs := by
  have h := fieldCausalModel_intPoly_transfer M
    (polyQueryInt G D M.DomU X (S₁ ∪ S₂) obs)
    (polyQueryInt G D M.DomU (openIdx G X (S₁ ∪ S₂) S₁) S₁ obs *
     polyQueryInt G D M.DomU (openIdx G X (S₁ ∪ S₂) S₂) S₂ obs)
    (fun r hr => by
      simp only [map_mul, map_polyQueryInt, Rat.cast_mul, ← posModelOfRat_Query G D M.DomU r hr]
      exact QXY_eq_block_mul_block (posModelOfRat G D M.DomU r hr) hdisj hlat h12 h21 obs)
  simpa only [map_mul, eval₂Hom_polyQueryInt] using h

lemma fieldQuery_latProj_factorize_allChar {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {H W : Finset V} (hHW : Disjoint H W)
    {ℱ : Finset (Finset V)} (hℱ : ℱ ⊆ PGIDHorizon.latProjCComps G W H) (obs : ObsAssign D) :
    fieldQuery M (ℱ.biUnion id) (latProjBlock G W (ℱ.biUnion id)) obs =
      ∏ C ∈ ℱ, fieldQuery M C (latProjBlock G W C) obs := by
  have h := fieldCausalModel_intPoly_transfer M
    (polyQueryInt G D M.DomU (ℱ.biUnion id) (latProjBlock G W (ℱ.biUnion id)) obs)
    (∏ C ∈ ℱ, polyQueryInt G D M.DomU C (latProjBlock G W C) obs)
    (fun r hr => by
      simp only [map_prod, map_polyQueryInt, Rat.cast_prod, ← posModelOfRat_Query G D M.DomU r hr]
      exact PGIDHorizon.QXY_factorize_latProj_subfamily (posModelOfRat G D M.DomU r hr) hHW hℱ obs)
  simpa only [map_prod, eval₂Hom_polyQueryInt] using h

lemma fieldQuery_latProj_telescoping_cleared_allChar {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {H P C : Finset V}
    (hHP : H ⊆ P) (hP_anc : G.ancIn P H = P)
    (hC : C ∈ PGIDHorizon.latProjCComps G (P \ H) H)
    {L : List V} (hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ H)
    (hord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      Relation.TransGen G.dir L[i] L[j] → i < j)
    (obs : ObsAssign D) :
    let F := (Finset.range L.length).filter (fun idx => ∃ hk : idx < L.length, L[idx] ∈ C)
    fieldQuery M C (latProjBlock G (P \ H) C) obs *
      (∏ idx ∈ F, fieldQuery M (CausalModel.listPrefix L idx) P obs) =
    ∏ idx ∈ F, fieldQuery M (CausalModel.listPrefix L (idx + 1)) P obs := by
  intro F
  have h := fieldCausalModel_intPoly_transfer M
    (polyQueryInt G D M.DomU C (latProjBlock G (P \ H) C) obs *
      ∏ idx ∈ F, polyQueryInt G D M.DomU (CausalModel.listPrefix L idx) P obs)
    (∏ idx ∈ F, polyQueryInt G D M.DomU (CausalModel.listPrefix L (idx + 1)) P obs)
    (fun r hr => by
      simp only [map_mul, map_prod, map_polyQueryInt, Rat.cast_mul, Rat.cast_prod,
        ← posModelOfRat_Query G D M.DomU r hr]
      set Mr := posModelOfRat G D M.DomU r hr
      have hpos : Mr.IsPositive := posModelOfRat_isPositive G D M.DomU r hr
      have htel := PGIDHorizon.QXY_latProj_ccomp_telescoping Mr hpos hHP hP_anc hC hnodup hmem hord obs
      rw [htel, Finset.prod_div_distrib]
      have hden_ne : (∏ idx ∈ F, Mr.QXY (CausalModel.listPrefix L idx) (Finset.univ \ P) obs) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro idx _
        exact ne_of_gt (Mr.QXY_pos_of_isPositive hpos _ _ obs)
      exact div_mul_cancel₀ _ hden_ne)
  simpa only [map_mul, map_prod, eval₂Hom_polyQueryInt] using h

private noncomputable def fieldHybridAC {k : Type} [Field k] {G : SemiMarkovianGraph V U}
    {D : ObsDomain V} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ : FieldCausalModel k G D) (X : Finset V) (S : ι → Finset V)
    (σ : ι → Bool) (obs : ObsAssign D) : k :=
  fieldSumOver (Finset.univ.biUnion S \ X)
    (fun o => ∏ i, (if σ i then fieldQ M₂ (S i) o else fieldQ M₁ (S i) o)) obs

private lemma fieldHg_transfer_allChar {k : Type} [Field k] {G : SemiMarkovianGraph V U}
    {D : ObsDomain V} {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V}
    (hP : BlockPartition G S) (M₁ M₂ : FieldCausalModel k G D) (X : Finset V)
    {ok : Finset ι → Prop}
    (hok : ∀ J, ok J → ∀ obs,
      fieldQuery M₁ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs =
      fieldQuery M₂ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs)
    (hr : Relation.ReflTransGen (FlipStep ok) (fun _ => false) (fun _ => true))
    (obs : ObsAssign D) :
    fieldQuery M₁ X (Finset.univ.biUnion S) obs = fieldQuery M₂ X (Finset.univ.biUnion S) obs := by
  have hConst : ∀ b : Bool,
      fieldHybridAC M₁ M₂ X S (fun _ => b) obs =
        fieldQuery (if b then M₂ else M₁) X (Finset.univ.biUnion S) obs := by
    intro b; rw [fieldQuery_eq_fieldSumOver]; unfold fieldHybridAC
    apply fieldSumOver_congr; intro o _
    rw [fieldQ_biUnion_factor_allChar _ Finset.univ S hP.disj hP.noLat]
    cases b <;> rfl
  have hFlip : ∀ (σ : ι → Bool) (J : Finset ι) (b : Bool),
      (∀ i ∈ J, σ i = b) → ok J →
      fieldHybridAC M₁ M₂ X S σ obs = fieldHybridAC M₁ M₂ X S (flipOn σ J) obs := by
    intro σ J b hσ hJ
    set Dset := Finset.univ.biUnion S with hDset
    set SJ := J.biUnion S with hSJ
    set O := openIdx G X Dset SJ with hO
    let Mb : Bool → FieldCausalModel k G D := fun c => if c then M₂ else M₁
    let Gc : ObsAssign D → k := fun o =>
      ∏ i ∈ Jᶜ, (if σ i then fieldQ M₂ (S i) o else fieldQ M₁ (S i) o)
    have hsplit : ∀ τ : ι → Bool, (∀ i ∈ Jᶜ, τ i = σ i) → ∀ c : Bool, (∀ i ∈ J, τ i = c) →
        ∀ o, (∏ i, (if τ i then fieldQ M₂ (S i) o else fieldQ M₁ (S i) o)) =
          fieldQ (Mb c) SJ o * Gc o := by
      intro τ hτc c hτ o
      rw [← Finset.prod_mul_prod_compl J]
      congr 1
      · rw [hSJ, fieldQ_biUnion_factor_allChar (Mb c) J S hP.disj hP.noLat]
        apply Finset.prod_congr rfl; intro i hi; rw [hτ i hi]; cases c <;> rfl
      · apply Finset.prod_congr rfl; intro i hi; rw [hτc i hi]
    unfold fieldHybridAC; rw [← hDset]
    simp_rw [hsplit σ (fun _ _ => rfl) b hσ,
             hsplit (flipOn σ J) (fun i hi => by simp [flipOn, Finset.mem_compl.mp hi]) (!b)
               (fun i hi => by simp [flipOn, hi, hσ i hi])]
    apply fieldSumOver_block_swap (Z₁ := SJ \ O)
    · intro v hv
      obtain ⟨hvSJ, hvO⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨?_, fun hvX => hvO (Finset.mem_inter.mpr ⟨hvSJ, Finset.mem_union_left _ hvX⟩)⟩
      rcases Finset.mem_biUnion.mp hvSJ with ⟨i, _, hvi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩
    · intro o o' hagr
      apply Finset.prod_congr rfl; intro i hi
      have hiJ : i ∉ J := Finset.mem_compl.mp hi
      have hSi : ∀ v ∈ S i, v ∈ Dset \ SJ := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩, fun hvSJ => by
          rcases Finset.mem_biUnion.mp hvSJ with ⟨j, hj, hvj⟩
          exact Finset.disjoint_left.mp (hP.disj i j (fun h => hiJ (h ▸ hj))) hv hvj⟩
      have hag : ∀ v, v ∉ SJ \ O → o v = o' v := fun v hv =>
        hagr v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
      have hQ : ∀ M : FieldCausalModel k G D, fieldQ M (S i) o = fieldQ M (S i) o' := fun M =>
        fieldQ_depends_on_set_and_pa M (S i)
          (fun v hv => hag v (fun hvZ => (Finset.mem_sdiff.mp (hSi v hv)).2 (Finset.mem_sdiff.mp hvZ).1))
          (fun v hv w hw => hag w (fun hwZ => by
            obtain ⟨hwSJ, hwO⟩ := Finset.mem_sdiff.mp hwZ
            exact hwO (Finset.mem_inter.mpr ⟨hwSJ, Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hSi v hv, hw⟩)⟩)))
      rw [hQ M₁, hQ M₂]
    · intro o
      rw [← fieldQuery_eq_fieldSumOver (Mb b) O SJ o, ← fieldQuery_eq_fieldSumOver (Mb (!b)) O SJ o]
      cases b
      · exact hok J hJ o
      · exact (hok J hJ o).symm
  have hreach : ∀ {σ τ : ι → Bool}, Relation.ReflTransGen (FlipStep ok) σ τ →
      fieldHybridAC M₁ M₂ X S σ obs = fieldHybridAC M₁ M₂ X S τ obs := by
    intro σ τ h; induction h with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨J, b, hJ, hσ, rfl⟩ := hstep
      exact ih.trans (hFlip _ J b hσ hJ)
  have h := hreach hr
  rwa [hConst false, hConst true] at h

private noncomputable def fPatchAC {D : ObsDomain V} (S : Finset V) (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) : ObsAssign D :=
  fun v => if h : v ∈ S then x ⟨v, h⟩ else obs v

private noncomputable def fPatchBiUnionAC {L : Type} [DecidableEq L] {D : ObsDomain V}
    (S : Finset L) (I : L → Finset V)
    (_hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D) : ObsAssign D :=
  fun v =>
    if h : ∃ l : S, v ∈ I l.val then x (Classical.choose h) ⟨v, Classical.choose_spec h⟩
    else obs v

omit [Fintype V] in
private lemma fPatchBiUnionAC_mem {L : Type} [DecidableEq L] {D : ObsDomain V}
    {S : Finset L} {I : L → Finset V}
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D)
    {l : L} (hl : l ∈ S) {v : V} (hv : v ∈ I l) :
    fPatchBiUnionAC S I hdisj x obs v = x ⟨l, hl⟩ ⟨v, hv⟩ := by
  unfold fPatchBiUnionAC
  have hex : ∃ l' : S, v ∈ I l'.val := ⟨⟨l, hl⟩, hv⟩
  simp only [hex, ↓reduceDIte]
  have heq : Classical.choose hex = ⟨l, hl⟩ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ (fun h => hne (Subtype.ext h)))
      (Classical.choose_spec hex) hv
  have hApp : ∀ (a b : S) (h : a = b) (h1 : v ∈ I a.val) (h2 : v ∈ I b.val),
      x a ⟨v, h1⟩ = x b ⟨v, h2⟩ := fun _ _ h _ _ => by subst h; rfl
  exact hApp _ _ heq _ _

omit [Fintype V] in
private lemma fPatchBiUnionAC_notMem {L : Type} [DecidableEq L] {D : ObsDomain V}
    {S : Finset L} {I : L → Finset V}
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D)
    {v : V} (hv : v ∉ S.biUnion I) :
    fPatchBiUnionAC S I hdisj x obs v = obs v := by
  unfold fPatchBiUnionAC
  have hno : ¬ ∃ l' : S, v ∈ I l'.val := fun ⟨l', hl'⟩ => hv (Finset.mem_biUnion.mpr ⟨l'.val, l'.2, hl'⟩)
  simp only [hno, ↓reduceDIte]

private lemma fieldSumOver_eq_sum_fPatchAC {k : Type} [Field k] {D : ObsDomain V}
    (Z : Finset V) (f : ObsAssign D → k) (obs : ObsAssign D) :
    fieldSumOver Z f obs = ∑ x : (∀ v : Z, D.Dom v.val), f (fPatchAC Z x obs) := by
  unfold fieldSumOver
  refine Finset.sum_bij' (fun o _ v => o v.val) (fun x _ => fPatchAC Z x obs)
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff]
      intro v hv; simp only [fPatchAC, hv, ↓reduceDIte])
    (fun o ho => by
      have hagr := (Finset.mem_filter.mp ho).2
      funext v; by_cases hv : v ∈ Z
      · simp only [fPatchAC, hv, ↓reduceDIte]
      · simp only [fPatchAC, hv, ↓reduceDIte]
        exact (hagr v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).symm)
    (fun x _ => by funext v; simp only [fPatchAC, v.2, ↓reduceDIte])
    (fun o ho => by
      have hagr := (Finset.mem_filter.mp ho).2
      congr 1; funext v; by_cases hv : v ∈ Z
      · simp only [fPatchAC, hv, ↓reduceDIte]
      · simp only [fPatchAC, hv, ↓reduceDIte]
        exact hagr v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))

/-- **HEADLINE THEOREM 3A (`EqGeneralTNGenInvDerivable.sound_fieldSEM_allChar`):**
All-characteristic extension of Module #134's 10-constructor soundness (`14a.md` §4 &
`14a-finite-field-guard.md`): EVERY derivation in the r.e. `ofEq`-only graph calculus
`EqGeneralTNGenInvDerivable` is sound for pairs of regular (`AllMargNonzero k`) normalized
`FieldCausalModel k G D` over **EVERY** field `k` of **ARBITRARY** characteristic (zero OR prime `p`,
including finite fields `𝔽_q` and `AlgebraicClosure (ZMod p)`)! -/
theorem EqGeneralTNGenInvDerivable.sound_fieldSEM_allChar
    {k : Type} [Field k]
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : EqGeneralTNGenInvDerivable G 𝒟 X P)
    {D : ObsDomain V} (M₁ M₂ : FieldCausalModel k G D)
    (hReg₁ : AllMargNonzero k M₁) (_hReg₂ : AllMargNonzero k M₂)
    (hInput : ∀ p ∈ 𝒟, ∀ obs : ObsAssign D, fieldQXY M₁ p.1 p.2 obs = fieldQXY M₂ p.1 p.2 obs) :
    ∀ obs : ObsAssign D, fieldQuery M₁ X P obs = fieldQuery M₂ X P obs := by
  induction h with
  | @input p hp _ =>
    intro obs; unfold fieldQuery
    have hcc : Finset.univ \ (Finset.univ \ p.2) = p.2 := by ext v; simp
    rw [hcc]; exact hInput p hp obs
  | empty P =>
    intro obs; rw [fieldQuery_empty_allChar M₁ P obs, fieldQuery_empty_allChar M₂ P obs]
  | @canon_down X P hXP _ ih =>
    intro obs; rw [← fieldQuery_canon_allChar M₁ hXP obs, ← fieldQuery_canon_allChar M₂ hXP obs]
    exact ih obs
  | @canon_up X P hXP _ ih =>
    intro obs; rw [fieldQuery_canon_allChar M₁ hXP obs, fieldQuery_canon_allChar M₂ hXP obs]
    exact ih obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro obs; rw [fieldQuery_r1_allChar M₁ hXP hX'X obs, fieldQuery_r1_allChar M₂ hXP hX'X obs]
    exact fieldSumOver_congr (fun o _ => ih o)
  | @r2 X P C hXP hanc _ ih =>
    intro obs
    set W := P \ X
    set K := PGIDHorizon.latProjCCompOfSet G W X C
    set ℱ := (PGIDHorizon.latProjCComps G W X).filter (fun comp => comp ⊆ K)
    have hK_eq : K = ℱ.biUnion id := PGIDHorizon.latProjCCompOfSet_eq_biUnion G W X C
    have hHW : Disjoint X W := Finset.disjoint_sdiff
    have hℱ_sub : ℱ ⊆ PGIDHorizon.latProjCComps G W X := Finset.filter_subset _ _
    rw [hK_eq, fieldQuery_latProj_factorize_allChar M₁ hHW hℱ_sub obs,
        fieldQuery_latProj_factorize_allChar M₂ hHW hℱ_sub obs]
    apply Finset.prod_congr rfl; intro comp hcomp
    rcases PGIDHorizon.exists_latProj_topo_list G X with ⟨L, hnodup, hmem, hord⟩
    set F := (Finset.range L.length).filter (fun idx => ∃ hk : idx < L.length, L[idx] ∈ comp)
    have htel₁ := fieldQuery_latProj_telescoping_cleared_allChar M₁ hXP hanc (hℱ_sub hcomp) hnodup hmem hord obs
    have htel₂ := fieldQuery_latProj_telescoping_cleared_allChar M₂ hXP hanc (hℱ_sub hcomp) hnodup hmem hord obs
    dsimp only at htel₁ htel₂
    have hpref_sub : ∀ m, CausalModel.listPrefix L m ⊆ X := fun m v hv =>
      (hmem v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have hpref_eq : ∀ m,
        fieldQuery M₁ (CausalModel.listPrefix L m) P obs =
        fieldQuery M₂ (CausalModel.listPrefix L m) P obs := fun m => by
      rw [fieldQuery_r1_allChar M₁ hXP (hpref_sub m) obs, fieldQuery_r1_allChar M₂ hXP (hpref_sub m) obs]
      exact fieldSumOver_congr (fun o _ => ih o)
    have hnum : (∏ idx ∈ F, fieldQuery M₁ (CausalModel.listPrefix L (idx + 1)) P obs) =
        ∏ idx ∈ F, fieldQuery M₂ (CausalModel.listPrefix L (idx + 1)) P obs :=
      Finset.prod_congr rfl (fun idx _ => hpref_eq (idx + 1))
    have hden : (∏ idx ∈ F, fieldQuery M₁ (CausalModel.listPrefix L idx) P obs) =
        ∏ idx ∈ F, fieldQuery M₂ (CausalModel.listPrefix L idx) P obs :=
      Finset.prod_congr rfl (fun idx _ => hpref_eq idx)
    have hden_ne : (∏ idx ∈ F, fieldQuery M₁ (CausalModel.listPrefix L idx) P obs) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro idx _; exact hReg₁ _ _ ((hpref_sub idx).trans hXP) obs
    apply mul_right_cancel₀ hden_ne
    rw [htel₁, hnum, ← htel₂, hden]
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro obs
    have eT := ihT obs; have e1 := ih1 obs
    rw [fieldQuery_r4_factor_allChar M₁ hdisj hlat h12 h21 obs,
        fieldQuery_r4_factor_allChar M₂ hdisj hlat h12 h21 obs, ← e1] at eT
    exact mul_left_cancel₀ (hReg₁ _ _ Finset.inter_subset_left obs) eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    intro obs
    let S3 : Fin 3 → Finset V := ![A, Mid, L]
    have hP3 : BlockPartition G S3 :=
      { disj := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [S3, disjoint_comm]
        noLat := fun i j hij => by
          fin_cases i <;> fin_cases j
          all_goals first
            | exact absurd rfl hij
            | exact lAM | exact lAL | exact lML
            | exact lAM.symm | exact lAL.symm | exact lML.symm }
    have hU3 : Finset.univ.biUnion S3 = A ∪ Mid ∪ L := by ext v; simp [S3, Fin.exists_fin_succ]
    have h12 : ({1, 2} : Finset (Fin 3)).biUnion S3 = Mid ∪ L := by ext v; simp [S3]
    have h1 : ({1} : Finset (Fin 3)).biUnion S3 = Mid := by ext v; simp [S3]
    have h01 : ({0, 1} : Finset (Fin 3)).biUnion S3 = A ∪ Mid := by ext v; simp [S3]
    let ok3 : Finset (Fin 3) → Prop := fun J => J = {1, 2} ∨ J = {1} ∨ J = {0, 1}
    have hpath : Relation.ReflTransGen (FlipStep ok3) (fun _ => false) (fun _ => true) := by
      have s1 : FlipStep ok3 (fun _ => false) (flipOn (fun _ => false) {1, 2}) :=
        ⟨{1, 2}, false, Or.inl rfl, fun _ _ => rfl, rfl⟩
      have s2 : FlipStep ok3 (flipOn (fun _ => false) {1, 2})
          (flipOn (flipOn (fun _ => false) {1, 2}) {1}) :=
        ⟨{1}, true, Or.inr (Or.inl rfl), fun i hi => by
          have hi1 : i = 1 := Finset.mem_singleton.mp hi; subst hi1; simp [flipOn], rfl⟩
      have s3 : FlipStep ok3 (flipOn (flipOn (fun _ => false) {1, 2}) {1}) (fun _ => true) :=
        ⟨{0, 1}, false, Or.inr (Or.inr rfl), fun i hi => by fin_cases i <;> simp [flipOn] at hi ⊢,
          by funext i; fin_cases i <;> simp [flipOn]⟩
      exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
    rw [← hU3]
    refine fieldHg_transfer_allChar hP3 M₁ M₂ X (ok := ok3) ?_ hpath obs
    intro J hJ o
    rcases hJ with rfl | rfl | rfl
    · rw [hU3, h12]; exact ih2 o
    · rw [hU3, h1]; exact ih3 o
    · rw [hU3, h01]; exact ih1 o
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    intro obs; exact fieldHg_transfer_allChar hP M₁ M₂ X (fun J hJ o => ih J hJ o) hr obs
  | @tnHyperGenInv E L _ _ _ _ X_T P_T F I inc Prem hX_sub hFp hFdisj hFlat hIp hIdisj hL_cov
      hdep hP_Isub _ hEq ih =>
    intro obs
    let LegDom : L → Type := fun l => ∀ v : I l, D.Dom v.val
    let T : FieldCausalModel k G D → ∀ e : E, HNTensorK k LegDom (inc e) :=
      fun M' e x => fieldQ M' (F e) (fPatchBiUnionAC (inc e) I hIdisj x obs)
    have hI_sub_M : ∀ l : L, I l ⊆ P_T \ X_T := fun l =>
      hIp ▸ Finset.subset_biUnion_of_mem I (Finset.mem_univ l)
    have hSub_eval : ∀ (M' : FieldCausalModel k G D) (A : Finset E) (O : Finset L)
        (hIsub : ((A.biUnion inc) \ O).biUnion I ⊆ A.biUnion F) (x : LegAssign LegDom O),
        fieldQuery M' (A.biUnion F \ ((A.biUnion inc) \ O).biUnion I) (A.biUnion F)
          (fPatchBiUnionAC O I hIdisj x obs) =
        evalSubTNK inc (T M') A O x := by
      intro M' A O hIsub x
      set WA : Finset L := (A.biUnion inc) \ O
      set o0 : ObsAssign D := fPatchBiUnionAC O I hIdisj x obs
      rw [fieldQuery_eq_fieldSumOver, fieldSumOver_eq_sum_fPatchAC]
      have hset : A.biUnion F \ (A.biUnion F \ WA.biUnion I) = WA.biUnion I :=
        Finset.sdiff_sdiff_eq_self hIsub
      have hW_mem : ∀ v : (WA.biUnion I : Finset V), ∃ l : WA, v.val ∈ I l.val := fun v => by
        rcases Finset.mem_biUnion.mp v.2 with ⟨l, hl, hvl⟩; exact ⟨⟨l, hl⟩, hvl⟩
      let eW : LegAssign LegDom WA ≃ (∀ v : (A.biUnion F \ (A.biUnion F \ WA.biUnion I) : Finset V), D.Dom v.val) :=
        { toFun := fun w v =>
            let v' : (WA.biUnion I : Finset V) := ⟨v.val, Eq.mp (congrArg (v.val ∈ ·) hset) v.2⟩
            w (Classical.choose (hW_mem v')) ⟨v.val, Classical.choose_spec (hW_mem v')⟩
          invFun := fun g l v => g ⟨v.val, hset.symm ▸ Finset.mem_biUnion.mpr ⟨l.val, l.2, v.2⟩⟩
          left_inv := fun w => by
            funext l v
            set v' : (WA.biUnion I : Finset V) := ⟨v.val, Finset.mem_biUnion.mpr ⟨l.val, l.2, v.2⟩⟩
            have hEq : Classical.choose (hW_mem v') = l := by
              by_contra hne
              exact Finset.disjoint_left.mp (hIdisj _ _ (fun h => hne (Subtype.ext h)))
                (Classical.choose_spec (hW_mem v')) v.2
            have hApp : ∀ (a b : WA) (h : a = b) (h1 : v.val ∈ I a.val) (h2 : v.val ∈ I b.val),
                w a ⟨v.val, h1⟩ = w b ⟨v.val, h2⟩ := fun _ _ h _ _ => by subst h; rfl
            exact hApp _ _ hEq _ _
          right_inv := fun _ => by funext v; rfl }
      rw [← Equiv.sum_comp eW]
      unfold evalSubTNK
      apply Finset.sum_congr rfl; intro w _
      have hpat : fPatchAC (A.biUnion F \ (A.biUnion F \ WA.biUnion I)) (eW w) o0 =
          fPatchBiUnionAC WA I hIdisj w o0 := by
        funext v; by_cases hv : v ∈ WA.biUnion I
        · rcases Finset.mem_biUnion.mp hv with ⟨l, hl, hvl⟩
          have hv' : v ∈ A.biUnion F \ (A.biUnion F \ WA.biUnion I) := hset.symm ▸ hv
          rw [fPatchBiUnionAC_mem hIdisj w o0 hl hvl]
          simp only [fPatchAC, hv', ↓reduceDIte, eW, Equiv.coe_fn_mk]
          have hEq : Classical.choose (hW_mem ⟨v, hv⟩) = ⟨l, hl⟩ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hIdisj _ _ (fun h => hne (Subtype.ext h)))
              (Classical.choose_spec (hW_mem ⟨v, hv⟩)) hvl
          have hApp : ∀ (a b : WA) (h : a = b) (h1 : v ∈ I a.val) (h2 : v ∈ I b.val),
              w a ⟨v, h1⟩ = w b ⟨v, h2⟩ := fun _ _ h _ _ => by subst h; rfl
          exact hApp _ _ hEq _ _
        · have hv' : v ∉ A.biUnion F \ (A.biUnion F \ WA.biUnion I) := by rwa [hset]
          rw [fPatchBiUnionAC_notMem hIdisj w o0 hv]
          simp only [fPatchAC, hv', ↓reduceDIte]
      rw [hpat, fieldQ_biUnion_factor_allChar M' A F hFdisj hFlat, ← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl; intro e _
      dsimp only [T]
      have hdep_agree : ∀ v ∈ F e.val ∪ TransferCalculus.paSet G (F e.val),
          fPatchBiUnionAC WA I hIdisj w o0 v =
          fPatchBiUnionAC (inc e.val) I hIdisj
            (fun l => if hO : l.val ∈ O then x ⟨l.val, hO⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩) obs v := by
        intro v hv
        by_cases hvM : v ∈ P_T \ X_T
        · have hvInc : v ∈ (inc e.val).biUnion I := hdep e.val (Finset.mem_inter.mpr ⟨hv, hvM⟩)
          rcases Finset.mem_biUnion.mp hvInc with ⟨l, hlInc, hvl⟩
          have hlA : l ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.val, e.2, hlInc⟩
          by_cases hlO : l ∈ O
          · have hvNotWA : v ∉ WA.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨l', hl'WA, hvl'⟩
              exact Finset.disjoint_left.mp (hIdisj l' l (fun h => (Finset.mem_sdiff.mp hl'WA).2 (h ▸ hlO))) hvl' hvl
            rw [fPatchBiUnionAC_notMem hIdisj w o0 hvNotWA]
            dsimp only [o0]
            rw [fPatchBiUnionAC_mem hIdisj x obs hlO hvl, fPatchBiUnionAC_mem hIdisj _ obs hlInc hvl]
            simp only [hlO, ↓reduceDIte]
          · have hlWA : l ∈ WA := Finset.mem_sdiff.mpr ⟨hlA, hlO⟩
            rw [fPatchBiUnionAC_mem hIdisj w o0 hlWA hvl, fPatchBiUnionAC_mem hIdisj _ obs hlInc hvl]
            simp only [hlO, ↓reduceDIte]
        · have hnotWA : v ∉ WA.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvM (hI_sub_M l hvl)
          have hnotO : v ∉ O.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvM (hI_sub_M l hvl)
          have hnotInc : v ∉ (inc e.val).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvM (hI_sub_M l hvl)
          rw [fPatchBiUnionAC_notMem hIdisj w o0 hnotWA]
          dsimp only [o0]
          rw [fPatchBiUnionAC_notMem hIdisj x obs hnotO, fPatchBiUnionAC_notMem hIdisj _ obs hnotInc]
      exact fieldQ_depends_on_set_and_pa M' (F e.val)
        (fun v hv => hdep_agree v (Finset.mem_union_left _ hv))
        (fun v hv w' hw' => hdep_agree w' (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hw'⟩)))
    have hPrem : ∀ p ∈ Prem, evalSubTNK inc (T M₁) p.1 p.2 = evalSubTNK inc (T M₂) p.1 p.2 := by
      intro p hp; funext x
      rw [← hSub_eval M₁ p.1 p.2 (hP_Isub p hp) x, ← hSub_eval M₂ p.1 p.2 (hP_Isub p hp) x]
      exact ih p hp _
    have hFull_Isub : ((Finset.univ.biUnion inc) \ ∅).biUnion I ⊆ Finset.univ.biUnion F := by
      rw [Finset.sdiff_empty, hL_cov, hIp, hFp]; exact Finset.sdiff_subset
    have hFull_X : Finset.univ.biUnion F \ ((Finset.univ.biUnion inc) \ ∅).biUnion I = X_T := by
      rw [Finset.sdiff_empty, hL_cov, hIp, hFp]; exact Finset.sdiff_sdiff_eq_self hX_sub
    have hPat0 : fPatchBiUnionAC (∅ : Finset L) I hIdisj emptyLegAssign obs = obs := by
      funext v; exact fPatchBiUnionAC_notMem hIdisj emptyLegAssign obs (by simp)
    have hT1 := hSub_eval M₁ Finset.univ ∅ hFull_Isub emptyLegAssign
    have hT2 := hSub_eval M₂ Finset.univ ∅ hFull_Isub emptyLegAssign
    rw [hFull_X, hFp, hPat0] at hT1 hT2
    rw [hT1, hT2]
    exact congrFun (genInvTNEq_to_hyperTNEntailsK hEq k LegDom (T M₁) (T M₂) hPrem) emptyLegAssign

end AllCharSoundness

/-! ### 3b. Prime-Field Regular-SEM Restrictions (`𝔽₂` and Binary `𝔽₃`) -/

section PrimeFieldRestrictions

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Every regular `ZMod 2`-SEM has all partial interventional marginals identically equal to `1`. -/
lemma regular_F2_cell_eq_one {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel (ZMod 2) G D) (hReg : AllMargNonzero (ZMod 2) M)
    (X P : Finset V) (hXP : X ⊆ P) (obs : ObsAssign D) :
    fieldQuery M X P obs = 1 := by
  have hne : fieldQuery M X P obs ≠ 0 := hReg X P hXP obs
  have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h2 _ hne

/-- **HEADLINE THEOREM 3B (`regular_F2_cannot_separate`):**
No pair of regular `ZMod 2`-SEMs can separate ANY disjoint query `(X, Y)` on ANY graph and ANY
finite observed domain! -/
theorem regular_F2_cannot_separate {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M₁ M₂ : FieldCausalModel (ZMod 2) G D)
    (hReg₁ : AllMargNonzero (ZMod 2) M₁) (hReg₂ : AllMargNonzero (ZMod 2) M₂)
    (X Y : Finset V) (hXY : Disjoint X Y) (obs : ObsAssign D) :
    fieldQXY M₁ X Y obs = fieldQXY M₂ X Y obs := by
  have hSub : X ⊆ Finset.univ \ Y := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hXY hv⟩
  have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
  have h1 := regular_F2_cell_eq_one M₁ hReg₁ X (Finset.univ \ Y) hSub obs
  have h2 := regular_F2_cell_eq_one M₂ hReg₂ X (Finset.univ \ Y) hSub obs
  unfold fieldQuery at h1 h2; rw [hcc] at h1 h2
  exact h1.trans h2.symm

/-- On binary domains (`|D_v| = 2`), every regular `ZMod 3`-SEM has every cell
`fieldQuery M X P obs = (2 : ZMod 3)⁻¹ ^ X.card`. -/
lemma regular_F3_binary_cell_eq {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (hBin : ∀ v : V, Fintype.card (D.Dom v) = 2)
    (M : FieldCausalModel (ZMod 3) G D) (hReg : AllMargNonzero (ZMod 3) M)
    (X P : Finset V) (hXP : X ⊆ P) :
    ∀ obs : ObsAssign D, fieldQuery M X P obs = (2 : ZMod 3)⁻¹ ^ X.card := by
  have h2inv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have hZ3 : ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c → a = (2 : ZMod 3)⁻¹ * c := by
    rw [h2inv]; decide
  induction X using Finset.induction_on with
  | empty =>
    intro obs; simp [fieldQuery_empty_allChar]
  | @insert w X' hw ih =>
    intro obs
    have hX'P : X' ⊆ P := (Finset.subset_insert w X').trans hXP
    have hR1 := fieldQuery_r1_allChar M hXP (Finset.subset_insert w X') obs
    have hDiff : insert w X' \ X' = insert w ∅ := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hw⟩⟩
    rw [hDiff, fieldSumOver_insert (Finset.notMem_empty w)] at hR1
    simp_rw [fieldSumOver_empty] at hR1
    -- `D.Dom w` has cardinality `2`, so `Finset.univ = {obs w, other}`!
    have hExOther : ∃ val : D.Dom w, val ≠ obs w := by
      by_contra hall; push Not at hall
      have hle : Fintype.card (D.Dom w) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => (hall a).trans (hall b).symm⟩
      have := hBin w; omega
    rcases hExOther with ⟨val₁, hne₁⟩
    have hPair : (Finset.univ : Finset (D.Dom w)) = {obs w, val₁} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_pair hne₁.symm, Finset.card_univ, hBin w]
    rw [hPair, Finset.sum_pair hne₁.symm, Function.update_eq_self] at hR1
    have hcEq : fieldQuery M X' P obs = (2 : ZMod 3)⁻¹ ^ X'.card := ih hX'P obs
    have haNe : fieldQuery M (insert w X') P obs ≠ 0 := hReg (insert w X') P hXP obs
    have hbNe : fieldQuery M (insert w X') P (Function.update obs w val₁) ≠ 0 :=
      hReg (insert w X') P hXP (Function.update obs w val₁)
    have hcNe : fieldQuery M X' P obs ≠ 0 := hReg X' P hX'P obs
    have hEq := hZ3 _ _ _ haNe hbNe hcNe hR1.symm
    rw [hEq, hcEq, Finset.card_insert_of_notMem hw, pow_succ']

/-- **HEADLINE THEOREM 3C (`regular_F3_binary_cannot_separate`):**
On binary observed domains (`∀ v, Fintype.card (D.Dom v) = 2`), NO pair of regular `ZMod 3`-SEMs
can separate ANY disjoint query `(X, Y)` on ANY semi-Markovian graph! -/
theorem regular_F3_binary_cannot_separate {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (hBin : ∀ v : V, Fintype.card (D.Dom v) = 2)
    (M₁ M₂ : FieldCausalModel (ZMod 3) G D)
    (hReg₁ : AllMargNonzero (ZMod 3) M₁) (hReg₂ : AllMargNonzero (ZMod 3) M₂)
    (X Y : Finset V) (hXY : Disjoint X Y) (obs : ObsAssign D) :
    fieldQXY M₁ X Y obs = fieldQXY M₂ X Y obs := by
  have hSub : X ⊆ Finset.univ \ Y := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hXY hv⟩
  have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
  have h1 := regular_F3_binary_cell_eq hBin M₁ hReg₁ X (Finset.univ \ Y) hSub obs
  have h2 := regular_F3_binary_cell_eq hBin M₂ hReg₂ X (Finset.univ \ Y) hSub obs
  unfold fieldQuery at h1 h2; rw [hcc] at h1 h2
  exact h1.trans h2.symm

end PrimeFieldRestrictions

/-! ### 3c. Characteristic-2 Ternary Cyclic-Anchor Rejection & Explicit `𝔽₁₆` Bow Witness -/

section Char2TernaryAnchorAndF16Bow

/-- **HEADLINE THEOREM 3D (`cyclicAnchor_rejection_char2`):**
In characteristic `2`, adjoining a primitive cube root of unity `ω` (`ω ^ 2 + ω + 1 = 0`), the
ternary cyclic-anchor gadget (`μ₃ = ![1, ω, ω ^ 2]`) has:
1. mean-one anchor multiplier `∑ x : Fin 3, M_i(x) = 1`,
2. exact componentwise average `∑ x : Fin 3, L_i(x) * M_i(x) = if σ_i + π_i = 0 then 1 else 0`, and
3. **pointwise vanishing rejection product** `∏ i, ∑ x : Fin 3, L_i(x) * M_i(x) = 0` whenever
   `∑ i, π_i = 0` and `∑ i, σ_i ≠ 0`! -/
theorem cyclicAnchor_rejection_char2 {K : Type} [Field K] [CharP K 2]
    {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    {ι : Type} [Fintype ι]
    (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (π σ : ι → Fin 3) :
    let μ : Fin 3 → K := ![1, ω, ω ^ 2]
    let L (i : ι) (x : Fin 3) : K := 1 + c i * (μ (x + π i) + μ (x + π i + (x + π i)))
    let M (i : ι) (x : Fin 3) : K := 1 + (c i)⁻¹ * (μ (-x + σ i) + μ (-x + σ i + (-x + σ i)))
    (∀ i, (∑ x : Fin 3, M i x) = 1) ∧
    (∀ i, (∑ x : Fin 3, L i x * M i x) = if σ i + π i = 0 then 1 else 0) ∧
    ((∑ i : ι, π i) = 0 → (∑ i : ι, σ i) ≠ 0 → (∏ i : ι, ∑ x : Fin 3, L i x * M i x) = 0) := by
  intro μ L M
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h3 : (3 : K) = 1 := by
    calc (3 : K) = 2 + 1 := by norm_num
      _ = 0 + 1 := by rw [h2]
      _ = 1 := zero_add 1
  have hμSum : μ 0 + μ 1 + μ 2 = 0 := by
    change (1 : K) + ω + ω ^ 2 = 0
    linear_combination hω
  have hCharSum : ∀ z : Fin 3, μ z + μ (z + z) = if z = 0 then 0 else 1 := by
    intro z; fin_cases z
    · change (1 : K) + 1 = 0
      calc (1 : K) + 1 = 2 := by ring
        _ = 0 := h2
    · change ω + ω ^ 2 = 1
      linear_combination hω - h2
    · change ω ^ 2 + ω = 1
      linear_combination hω - h2
  have hMean1 : ∀ i, (∑ x : Fin 3, M i x) = 1 := by
    intro i
    simp only [M, Fin.sum_univ_three]
    have h1 : ∀ s : Fin 3,
        (μ (-0 + s) + μ (-0 + s + (-0 + s))) +
        (μ (-1 + s) + μ (-1 + s + (-1 + s))) +
        (μ (-2 + s) + μ (-2 + s + (-2 + s))) = 0 := by
      intro s
      simp only [hCharSum]
      have hs : s = 0 ∨ s = 1 ∨ s = 2 := by revert s; decide
      rcases hs with rfl | rfl | rfl
      · simp only [show -(0 : Fin 3) + 0 = 0 by decide, show -(1 : Fin 3) + 0 = 2 by decide,
          show -(2 : Fin 3) + 0 = 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        calc (0 : K) + 1 + 1 = 2 := by ring
          _ = 0 := h2
      · simp only [show -(0 : Fin 3) + 1 = 1 by decide, show -(1 : Fin 3) + 1 = 0 by decide,
          show -(2 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        calc (1 : K) + 0 + 1 = 2 := by ring
          _ = 0 := h2
      · simp only [show -(0 : Fin 3) + 2 = 2 by decide, show -(1 : Fin 3) + 2 = 1 by decide,
          show -(2 : Fin 3) + 2 = 0 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        calc (1 : K) + 1 + 0 = 2 := by ring
          _ = 0 := h2
    have hstep := h1 (σ i)
    calc (1 + (c i)⁻¹ * (μ (-0 + σ i) + μ (-0 + σ i + (-0 + σ i)))) +
         (1 + (c i)⁻¹ * (μ (-1 + σ i) + μ (-1 + σ i + (-1 + σ i)))) +
         (1 + (c i)⁻¹ * (μ (-2 + σ i) + μ (-2 + σ i + (-2 + σ i))))
        = 3 + (c i)⁻¹ * ((μ (-0 + σ i) + μ (-0 + σ i + (-0 + σ i))) +
            (μ (-1 + σ i) + μ (-1 + σ i + (-1 + σ i))) +
            (μ (-2 + σ i) + μ (-2 + σ i + (-2 + σ i)))) := by ring
      _ = 1 + (c i)⁻¹ * 0 := by rw [h3, hstep]
      _ = 1 := by ring
  have hAvg : ∀ i, (∑ x : Fin 3, L i x * M i x) = if σ i + π i = 0 then 1 else 0 := by
    intro i
    have hEval : ∀ a b : Fin 3,
        (∑ x : Fin 3,
          (1 + c i * (μ (x + a) + μ (x + a + (x + a)))) *
          (1 + (c i)⁻¹ * (μ (-x + b) + μ (-x + b + (-x + b))))) =
        if b + a = 0 then 1 else 0 := by
      intro a b
      -- Shift `x ↦ x - a` so the first argument is `x` and the second is `-x + (b + a)`!
      let eSh : Fin 3 ≃ Fin 3 :=
        { toFun := fun x => x - a, invFun := fun x => x + a,
          left_inv := fun x => by revert x a; decide, right_inv := fun x => by revert x a; decide }
      rw [← Equiv.sum_comp eSh]
      have hTerm : ∀ x : Fin 3,
          (1 + c i * (μ (eSh x + a) + μ (eSh x + a + (eSh x + a)))) *
          (1 + (c i)⁻¹ * (μ (-eSh x + b) + μ (-eSh x + b + (-eSh x + b)))) =
          (1 + c i * (μ x + μ (x + x))) *
          (1 + (c i)⁻¹ * (μ (-x + (b + a)) + μ (-x + (b + a) + (-x + (b + a))))) := by
        intro x
        have h1 : eSh x + a = x := by dsimp [eSh]; revert x a; decide
        have h2' : -eSh x + b = -x + (b + a) := by dsimp [eSh]; revert x a b; decide
        rw [h1, h2']
      simp_rw [hTerm]
      generalize b + a = s
      rw [Fin.sum_univ_three]
      simp only [hCharSum]
      have hcMul : c i * (c i)⁻¹ = 1 := mul_inv_cancel₀ (hc i)
      have hs : s = 0 ∨ s = 1 ∨ s = 2 := by revert s; decide
      rcases hs with rfl | rfl | rfl
      · simp only [show -(0 : Fin 3) + 0 = 0 by decide, show -(1 : Fin 3) + 0 = 2 by decide,
          show -(2 : Fin 3) + 0 = 1 by decide,
          show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        calc (1 + c i * 0) * (1 + (c i)⁻¹ * 0) + (1 + c i * 1) * (1 + (c i)⁻¹ * 1) +
             (1 + c i * 1) * (1 + (c i)⁻¹ * 1)
            = 1 + 2 * ((1 + c i) * (1 + (c i)⁻¹)) := by ring
          _ = 1 := by rw [h2]; ring
      · simp only [show -(0 : Fin 3) + 1 = 1 by decide, show -(1 : Fin 3) + 1 = 0 by decide,
          show -(2 : Fin 3) + 1 = 2 by decide,
          show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        calc (1 + c i * 0) * (1 + (c i)⁻¹ * 1) + (1 + c i * 1) * (1 + (c i)⁻¹ * 0) +
             (1 + c i * 1) * (1 + (c i)⁻¹ * 1)
            = 3 + c i * (c i)⁻¹ + 2 * c i + 2 * (c i)⁻¹ := by ring
          _ = 1 + 1 + 0 * c i + 0 * (c i)⁻¹ := by rw [h3, hcMul, h2]
          _ = 2 := by ring
          _ = 0 := h2
      · simp only [show -(0 : Fin 3) + 2 = 2 by decide, show -(1 : Fin 3) + 2 = 1 by decide,
          show -(2 : Fin 3) + 2 = 0 by decide,
          show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        calc (1 + c i * 0) * (1 + (c i)⁻¹ * 1) + (1 + c i * 1) * (1 + (c i)⁻¹ * 1) +
             (1 + c i * 1) * (1 + (c i)⁻¹ * 0)
            = 3 + c i * (c i)⁻¹ + 2 * c i + 2 * (c i)⁻¹ := by ring
          _ = 1 + 1 + 0 * c i + 0 * (c i)⁻¹ := by rw [h3, hcMul, h2]
          _ = 2 := by ring
          _ = 0 := h2
    exact hEval (π i) (σ i)
  refine ⟨hMean1, hAvg, fun hπ0 hσne => ?_⟩
  have hEx : ∃ i : ι, σ i + π i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hσne
    have hsum : (∑ i : ι, (σ i + π i)) = 0 := Finset.sum_eq_zero (fun i _ => hall i)
    rw [Finset.sum_add_distrib, hπ0, add_zero] at hsum
    exact hsum
  rcases hEx with ⟨i₀, hi₀⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i₀)
  rw [hAvg i₀]; simp only [hi₀, ↓reduceIte]

/-! #### Explicit `𝔽₁₆ = 𝔽₂[g] / (g⁴ + g + 1)` Ternary Bow Regular-SEM Witness (`14a-finite-field-guard.md` line 41) -/

/-- Explicit 16-element field `𝔽₁₆ = 𝔽₂[g] / (g⁴ + g + 1)` represented by coefficients `(c0, c1, c2, c3)`. -/
@[ext]
structure F16 where
  c0 : ZMod 2
  c1 : ZMod 2
  c2 : ZMod 2
  c3 : ZMod 2
  deriving DecidableEq

instance : Fintype F16 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun x => (x.c0, x.c1, x.c2, x.c3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

def f16Add (x y : F16) : F16 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def f16Mul (x y : F16) : F16 :=
  let a0 := x.c0 * y.c0
  let a1 := x.c0 * y.c1 + x.c1 * y.c0
  let a2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let a3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let a4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let a5 := x.c2 * y.c3 + x.c3 * y.c2
  let a6 := x.c3 * y.c3
  -- Reduce modulo `g^4 = g + 1`, `g^5 = g^2 + g`, `g^6 = g^3 + g^2`!
  ⟨a0 + a4, a1 + a4 + a5, a2 + a5 + a6, a3 + a6⟩

/-- Multiplicative inverse on `𝔽₁₆` via `x¹⁴ = x² · x⁴ · x⁸` (and `0 ↦ 0`). -/
def f16Inv (x : F16) : F16 :=
  let x2 := f16Mul x x
  let x4 := f16Mul x2 x2
  let x8 := f16Mul x4 x4
  f16Mul (f16Mul x2 x4) x8

instance : Zero F16 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One F16 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add F16 := ⟨f16Add⟩
instance : Neg F16 := ⟨id⟩
instance : Sub F16 := ⟨f16Add⟩
instance : Mul F16 := ⟨f16Mul⟩
instance : Inv F16 := ⟨f16Inv⟩

private lemma f16Add_assoc (a b c : F16) : f16Add (f16Add a b) c = f16Add a (f16Add b c) := by
  rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases c with ⟨_,_,_,_⟩
  ext <;> dsimp only [f16Add] <;> ring

private lemma f16Add_comm (a b : F16) : f16Add a b = f16Add b a := by
  rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩
  ext <;> dsimp only [f16Add] <;> ring

private lemma f16Mul_assoc (a b c : F16) : f16Mul (f16Mul a b) c = f16Mul a (f16Mul b c) := by
  rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases c with ⟨_,_,_,_⟩
  ext <;> dsimp only [f16Mul] <;> ring

private lemma f16Left_distrib (a b c : F16) :
    f16Mul a (f16Add b c) = f16Add (f16Mul a b) (f16Mul a c) := by
  rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases c with ⟨_,_,_,_⟩
  ext <;> dsimp only [f16Add, f16Mul] <;> ring

private lemma f16Right_distrib (a b c : F16) :
    f16Mul (f16Add a b) c = f16Add (f16Mul a c) (f16Mul b c) := by
  rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases c with ⟨_,_,_,_⟩
  ext <;> dsimp only [f16Add, f16Mul] <;> ring

private lemma f16Mul_comm (a b : F16) : f16Mul a b = f16Mul b a := by
  rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩
  ext <;> dsimp only [f16Mul] <;> ring

instance : CommRing F16 where
  add := f16Add
  add_assoc := f16Add_assoc
  zero := ⟨0, 0, 0, 0⟩
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  neg := id
  sub := f16Add
  sub_eq_add_neg := fun _ _ => rfl
  zsmul := zsmulRec
  neg_add_cancel := by decide
  add_comm := f16Add_comm
  mul := f16Mul
  mul_assoc := f16Mul_assoc
  one := ⟨1, 0, 0, 0⟩
  one_mul := by decide
  mul_one := by decide
  left_distrib := f16Left_distrib
  right_distrib := f16Right_distrib
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := f16Mul_comm

private lemma f16_mul_inv_cancel : ∀ x : F16, x ≠ 0 → x * f16Inv x = 1 := by
  decide

instance : Field F16 where
  inv := f16Inv
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := f16_mul_inv_cancel
  inv_zero := by decide
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharP F16 2 := ⟨fun n => by
  have h2 : ((2 : ℕ) : F16) = 0 := by decide
  have hmod : ∀ m : ℕ, (m : F16) = ((m % 2 : ℕ) : F16) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m 2]
    rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
  rw [hmod n, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1'
  · simp [h0]
  · simp [h1']⟩

/-- Primitive generator `g ∈ 𝔽₁₆` satisfying `g⁴ + g + 1 = 0`. -/
def f16G : F16 := ⟨0, 1, 0, 0⟩

/-- Ternary multiplicative subgroup `C = {1, g⁵, g¹⁰} ⊂ 𝔽₁₆ˣ`. -/
def f16C : Fin 3 → F16 := ![1, f16G ^ 5, f16G ^ 10]

/-- The 2-vertex 1-latent bow graph `0 → 1, 0 ↔ 1` (`B → A, B ↔ A`). -/
def bowGraph : SemiMarkovianGraph (Fin 2) (Fin 1) where
  dir := fun i j => i = 0 ∧ j = 1
  decDir := fun i j => inferInstanceAs (Decidable (i = 0 ∧ j = 1))
  uChild₁ := fun _ => 0
  uChild₂ := fun _ => 1
  uChild_ne := fun _ => by decide
  acyclic := by
    intro v h
    have h1 : ∀ a b : Fin 2, Relation.TransGen (fun i j : Fin 2 => i = 0 ∧ j = 1) a b → a = 0 ∧ b = 1 := by
      intro a b hp; induction hp with
      | single hab => exact hab
      | tail _ hbc ih => exact ⟨ih.1, hbc.2⟩
    have hv := h1 v v h
    exact absurd (hv.1.symm.trans hv.2) (by decide)

/-- Ternary observed domain `D_0 = D_1 = Fin 3` on the bow graph. -/
abbrev bowDom : ObsDomain (Fin 2) where
  Dom := fun _ => Fin 3
  fin := fun _ => inferInstance
  dec := fun _ => inferInstance
  nonempty := fun _ => inferInstance

/-- Parameterized `𝔽₁₆`-valued bow SEM (`t = 0` for model 0, `t = f16G` for model 1) from
`14a-finite-field-guard.md` line 41! -/
def bowModel (t : F16) : FieldCausalModel F16 bowGraph bowDom where
  DomU := fun _ => Fin 3
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun _ _ => 1
  pU_sum_one := fun _ => by rw [Fin.sum_univ_three]; decide
  pV := fun v obs lat =>
    match v with
    | 0 => 1 + f16G * f16C (obs 0) * (f16C (lat 0))⁻¹
    | 1 => 1 + t * f16C (obs 1) * (1 + f16C (lat 0) * (f16G * f16C (obs 0))⁻¹)
  pV_local := fun v obs₁ obs₂ lat₁ lat₂ hv hpa hupa => by
    have hv01 : v = 0 ∨ v = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) v
    rcases hv01 with rfl | rfl
    · have hu0 : lat₁ 0 = lat₂ 0 := hupa 0 (Or.inl rfl)
      dsimp only; rw [hv, hu0]
    · have hb : obs₁ 0 = obs₂ 0 := hpa 0 ⟨rfl, rfl⟩
      have hu0 : lat₁ 0 = lat₂ 0 := hupa 0 (Or.inr rfl)
      dsimp only; rw [hv, hb, hu0]
  pV_sum_one := fun v obs lat => by
    have hv01 : v = 0 ∨ v = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) v
    rcases hv01 with rfl | rfl
    · rw [Fin.sum_univ_three]
      simp only [Function.update_self]
      have hB : ∀ x : Fin 3,
          (1 + f16G * f16C 0 * (f16C x)⁻¹) +
          (1 + f16G * f16C 1 * (f16C x)⁻¹) +
          (1 + f16G * f16C 2 * (f16C x)⁻¹) = 1 := by decide
      exact hB (lat 0)
    · rw [Fin.sum_univ_three]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      have hCsum : f16C 0 + f16C 1 + f16C 2 = 0 := by decide
      have h3 : (1 : F16) + 1 + 1 = 1 := by decide
      set k := t * (1 + f16C (lat 0) * (f16G * f16C (obs 0))⁻¹)
      calc (1 + t * f16C 0 * (1 + f16C (lat 0) * (f16G * f16C (obs 0))⁻¹)) +
           (1 + t * f16C 1 * (1 + f16C (lat 0) * (f16G * f16C (obs 0))⁻¹)) +
           (1 + t * f16C 2 * (1 + f16C (lat 0) * (f16G * f16C (obs 0))⁻¹))
          = (1 + 1 + 1) + (f16C 0 + f16C 1 + f16C 2) * k := by ring
        _ = 1 + 0 * k := by rw [h3, hCsum]
        _ = 1 := by ring

private def bowLatEquiv : (Fin 1 → Fin 3) ≃ Fin 3 :=
  { toFun := fun f => f 0, invFun := fun x _ => x,
    left_inv := fun f => funext fun u => by fin_cases u; rfl, right_inv := fun _ => rfl }

private lemma f16C_sum : f16C 0 + f16C 1 + f16C 2 = 0 := by decide
private lemma f16C_inv_sum : (f16C 0)⁻¹ + (f16C 1)⁻¹ + (f16C 2)⁻¹ = 0 := by decide
private lemma f16_one_add_one : (1 : F16) + 1 = 0 := by decide
private lemma f16_three_ones : (1 : F16) + 1 + 1 = 1 := by decide
private lemma f16C_mul_inv : ∀ x : Fin 3, f16C x * (f16C x)⁻¹ = 1 := by decide
private lemma f16G_f16C_mul_inv : ∀ y : Fin 3, (f16G * f16C y) * (f16G * f16C y)⁻¹ = 1 := by decide

private lemma bowModel_fieldQ_0 (t : F16) (obs : ObsAssign bowDom) :
    fieldQ (bowModel t) {0} obs = 1 := by
  change (∑ lat : Fin 1 → Fin 3,
    (∏ v ∈ ({0} : Finset (Fin 2)), (bowModel t).pV v obs lat) * ∏ u : Fin 1, (bowModel t).pU u (lat u)) = 1
  rw [← Equiv.sum_comp bowLatEquiv.symm, Fin.sum_univ_three]
  simp only [Finset.prod_singleton, Finset.prod_const_one, mul_one, bowModel, bowLatEquiv]
  set gb := f16G * f16C (obs 0)
  calc (1 + gb * (f16C 0)⁻¹) + (1 + gb * (f16C 1)⁻¹) + (1 + gb * (f16C 2)⁻¹)
      = (1 + 1 + 1) + gb * ((f16C 0)⁻¹ + (f16C 1)⁻¹ + (f16C 2)⁻¹) := by ring
    _ = 1 + gb * 0 := by rw [f16_three_ones, f16C_inv_sum]
    _ = 1 := by ring

private lemma bowModel_fieldQ_1 (t : F16) (obs : ObsAssign bowDom) :
    fieldQ (bowModel t) {1} obs = 1 + t * f16C (obs 1) := by
  change (∑ lat : Fin 1 → Fin 3,
    (∏ v ∈ ({1} : Finset (Fin 2)), (bowModel t).pV v obs lat) * ∏ u : Fin 1, (bowModel t).pU u (lat u)) =
    1 + t * f16C (obs 1)
  rw [← Equiv.sum_comp bowLatEquiv.symm, Fin.sum_univ_three]
  simp only [Finset.prod_singleton, Finset.prod_const_one, mul_one, bowModel, bowLatEquiv]
  set a := f16C (obs 1)
  set invGb := (f16G * f16C (obs 0))⁻¹
  calc (1 + t * a * (1 + f16C 0 * invGb)) +
       (1 + t * a * (1 + f16C 1 * invGb)) +
       (1 + t * a * (1 + f16C 2 * invGb))
      = (1 + 1 + 1) * (1 + t * a) + t * a * invGb * (f16C 0 + f16C 1 + f16C 2) := by ring
    _ = 1 * (1 + t * a) + t * a * invGb * 0 := by rw [f16_three_ones, f16C_sum]
    _ = 1 + t * a := by ring

private lemma bowModel_fieldQ_univ (t : F16) (obs : ObsAssign bowDom) :
    fieldQ (bowModel t) Finset.univ obs = 1 := by
  change (∑ lat : Fin 1 → Fin 3,
    (∏ v : Fin 2, (bowModel t).pV v obs lat) * ∏ u : Fin 1, (bowModel t).pU u (lat u)) = 1
  rw [← Equiv.sum_comp bowLatEquiv.symm, Fin.sum_univ_three]
  simp only [Fin.prod_univ_two, Finset.prod_const_one, mul_one, bowModel, bowLatEquiv, Equiv.coe_fn_symm_mk]
  have hGbMul : (f16G * f16C (obs 0)) * (f16G * f16C (obs 0))⁻¹ = 1 := f16G_f16C_mul_inv (obs 0)
  set gb := f16G * f16C (obs 0)
  set invGb := gb⁻¹
  set ta := t * f16C (obs 1)
  have hTerm : ∀ x : Fin 3,
      (1 + gb * (f16C x)⁻¹) * (1 + ta * (1 + f16C x * invGb)) =
      1 + gb * (f16C x)⁻¹ + ta * (f16C x * invGb + gb * (f16C x)⁻¹) := by
    intro x
    have hxx := f16C_mul_inv x
    calc (1 + gb * (f16C x)⁻¹) * (1 + ta * (1 + f16C x * invGb))
        = 1 + gb * (f16C x)⁻¹ + ta * (1 + f16C x * invGb + gb * (f16C x)⁻¹ +
            (gb * invGb) * (f16C x * (f16C x)⁻¹)) := by ring
      _ = 1 + gb * (f16C x)⁻¹ + ta * ((1 + 1) + f16C x * invGb + gb * (f16C x)⁻¹) := by
            rw [hGbMul, hxx]; ring
      _ = 1 + gb * (f16C x)⁻¹ + ta * (f16C x * invGb + gb * (f16C x)⁻¹) := by
            rw [f16_one_add_one]; ring
  rw [hTerm 0, hTerm 1, hTerm 2]
  calc (1 + gb * (f16C 0)⁻¹ + ta * (f16C 0 * invGb + gb * (f16C 0)⁻¹)) +
       (1 + gb * (f16C 1)⁻¹ + ta * (f16C 1 * invGb + gb * (f16C 1)⁻¹)) +
       (1 + gb * (f16C 2)⁻¹ + ta * (f16C 2 * invGb + gb * (f16C 2)⁻¹))
      = (1 + 1 + 1) + (1 + ta) * gb * ((f16C 0)⁻¹ + (f16C 1)⁻¹ + (f16C 2)⁻¹) +
        ta * invGb * (f16C 0 + f16C 1 + f16C 2) := by ring
    _ = 1 + (1 + ta) * gb * 0 + ta * invGb * 0 := by rw [f16_three_ones, f16C_inv_sum, f16C_sum]
    _ = 1 := by ring

/-- **HEADLINE THEOREM 3E (`f16Bow_regular_separating_twin`):**
Explicit end-to-end characteristic-2 regular-SEM separating twin over `𝔽₁₆` on the ternary bow
graph `B → A, B ↔ A` (`14a-finite-field-guard.md` line 41):
- BOTH `bowModel 0` and `bowModel f16G` are regular (`AllMargNonzero F16` — all 49 partial marginals
  in each model are nonzero!),
- ALL 9 observational cells agree (`fieldQXY _ Finset.univ ∅ obs = 1`), and
- the interventional cut query `Q({1}, {0})` at `(0, 0)` separates: **`1 ≠ 1 + g`**! -/
theorem f16Bow_regular_separating_twin :
    AllMargNonzero F16 (bowModel 0) ∧
    AllMargNonzero F16 (bowModel f16G) ∧
    (∀ obs : ObsAssign bowDom,
      fieldQXY (bowModel 0) Finset.univ ∅ obs = fieldQXY (bowModel f16G) Finset.univ ∅ obs) ∧
    fieldQXY (bowModel 0) {1} {0} (fun _ => 0) = 1 ∧
    fieldQXY (bowModel f16G) {1} {0} (fun _ => 0) = 1 + f16G ∧
    fieldQXY (bowModel 0) {1} {0} (fun _ => 0) ≠ fieldQXY (bowModel f16G) {1} {0} (fun _ => 0) := by
  have hQXY_obs : ∀ (t : F16) (obs : ObsAssign bowDom),
      fieldQXY (bowModel t) Finset.univ ∅ obs = 1 := by
    intro t obs; unfold fieldQXY
    rw [Finset.sum_eq_single obs]
    · rw [Finset.sdiff_empty, bowModel_fieldQ_univ t obs]
    · intro b hb hne
      have hAg := (Finset.mem_filter.mp hb).2
      exact absurd (funext fun v => hAg v (Finset.mem_union_left _ (Finset.mem_univ v))) hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) hnot
  have hQXY_cut : ∀ (t : F16) (obs : ObsAssign bowDom),
      fieldQXY (bowModel t) {1} {0} obs = 1 + t * f16C (obs 1) := by
    intro t obs; unfold fieldQXY
    have hU : ({1} : Finset (Fin 2)) ∪ {0} = Finset.univ := by decide
    have hS : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
    rw [Finset.sum_eq_single obs]
    · rw [hS, bowModel_fieldQ_1 t obs]
    · intro b hb hne
      have hAg := (Finset.mem_filter.mp hb).2
      exact absurd (funext fun v => hAg v (hU.symm ▸ Finset.mem_univ v)) hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) hnot
  have hReg : ∀ (t : F16), (t = 0 ∨ t = f16G) → AllMargNonzero F16 (bowModel t) := by
    intro t ht X P hXP obs
    have hFin2 : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
      intro S
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; right; ext v; fin_cases v <;> simp [h0, h1]
      · right; left; ext v; fin_cases v <;> simp [h0, h1]
      · right; right; left; ext v; fin_cases v <;> simp [h0, h1]
      · left; ext v; fin_cases v <;> simp [h0, h1]
    rcases hFin2 X with rfl | rfl | rfl | rfl
    · rw [fieldQuery_empty_allChar]; exact one_ne_zero
    · rcases hFin2 P with rfl | rfl | rfl | rfl
      · exact absurd (hXP (Finset.mem_singleton_self 0)) (Finset.notMem_empty 0)
      · unfold fieldQuery
        have hS1 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
        rw [hS1]; unfold fieldQXY
        have hU : ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ := by decide
        have hS2 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
        rw [Finset.sum_eq_single obs]
        · rw [hS2, bowModel_fieldQ_0 t obs]; exact one_ne_zero
        · intro b hb hne
          have hAg := (Finset.mem_filter.mp hb).2
          exact absurd (funext fun v => hAg v (hU.symm ▸ Finset.mem_univ v)) hne
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) hnot
      · exact absurd (hXP (Finset.mem_singleton_self 0)) (by decide)
      · rw [fieldQuery_r1_allChar (bowModel t) Finset.Subset.rfl (Finset.subset_univ {0}) obs]
        have hS : (Finset.univ : Finset (Fin 2)) \ {0} = insert 1 ∅ := by decide
        rw [hS, fieldSumOver_insert (Finset.notMem_empty _)]
        simp_rw [fieldSumOver_empty]
        have hEach : ∀ val : Fin 3, fieldQuery (bowModel t) Finset.univ Finset.univ (Function.update obs 1 val) = 1 := by
          intro val; unfold fieldQuery; rw [Finset.sdiff_self]; exact hQXY_obs t _
        simp_rw [hEach]; rw [Fin.sum_univ_three]; decide
    · rcases hFin2 P with rfl | rfl | rfl | rfl
      · exact absurd (hXP (Finset.mem_singleton_self 1)) (Finset.notMem_empty 1)
      · exact absurd (hXP (Finset.mem_singleton_self 1)) (by decide)
      · unfold fieldQuery
        have hS : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
        rw [hS, hQXY_cut t obs]
        rcases ht with rfl | rfl
        · simp
        · have hNe : ∀ a : Fin 3, (1 : F16) + f16G * f16C a ≠ 0 := by decide
          exact hNe (obs 1)
      · rw [fieldQuery_r1_allChar (bowModel t) Finset.Subset.rfl (Finset.subset_univ {1}) obs]
        have hS : (Finset.univ : Finset (Fin 2)) \ {1} = insert 0 ∅ := by decide
        rw [hS, fieldSumOver_insert (Finset.notMem_empty _)]
        simp_rw [fieldSumOver_empty]
        have hEach : ∀ val : Fin 3, fieldQuery (bowModel t) Finset.univ Finset.univ (Function.update obs 0 val) = 1 := by
          intro val; unfold fieldQuery; rw [Finset.sdiff_self]; exact hQXY_obs t _
        simp_rw [hEach]; rw [Fin.sum_univ_three]; decide
    · have hPu : P = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => hXP (Finset.mem_univ v))
      subst hPu; unfold fieldQuery; rw [Finset.sdiff_self, hQXY_obs t obs]; exact one_ne_zero
  have hCut0 : fieldQXY (bowModel 0) {1} {0} (fun _ => 0) = 1 := by
    rw [hQXY_cut]; ring
  have hCut1 : fieldQXY (bowModel f16G) {1} {0} (fun _ => 0) = 1 + f16G := by
    rw [hQXY_cut]; change 1 + f16G * 1 = 1 + f16G; ring
  refine ⟨hReg 0 (Or.inl rfl), hReg f16G (Or.inr rfl), fun obs => ?_, hCut0, hCut1, ?_⟩
  · rw [hQXY_obs 0 obs, hQXY_obs f16G obs]
  · rw [hCut0, hCut1]; decide

end Char2TernaryAnchorAndF16Bow

/-! ### 3d. Positive-Characteristic Separate-Hub Counterexamples Lift to `ℚ` (`14a-finite-field-guard.md` §3) -/

section SeparateHubCharPLift

open TCTheta222AndFigure8ClosedLobes

open Classical in
/-- **HEADLINE THEOREM 3F (`separateHub_charP_lifts_to_rat`):**
Over **ANY** field `K` (arbitrary characteristic `p`!), for any connected separate-hub premise
family `P` on `Θ(2,2,2)` and any compatible `PartialShiftShape S`: if there exists a commuting
invertible realization `R : CommInvRealization K S P` over `K` separating the two target sums,
then SOME live target term has nonzero integer `signedClassCount`, and therefore there exists an
explicit **0/1 separating twin over `ℚ`** refuting `HyperTNEntailsK ℚ theta222Inc (exactPremSet theta222Inc P)`!
In particular, separate-hub guards on `Θ(2,2,2)` CANNOT produce a characteristic-`p` vs
characteristic-`0` separation (`14a-finite-field-guard.md`). -/
theorem separateHub_charP_lifts_to_rat {K : Type} [Field K]
    (S : PartialShiftShape) (P : Finset (Finset (Fin 5)))
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hSep : SeparateHubs P)
    (hFixedArm : ∀ a : Fin 3, ({armSite a} : Finset (Fin 5)) ∈ P → S.isFixed a = true)
    (R : CommInvRealization K S P)
    (hSepK :
      (∑ i : SrcIdx S, ∑ j : SnkIdx S,
        if IsTargetTerm S false i j then
          dotProduct (R.Y (false, j)) (powM R (targetExp S false) *ᵥ R.X (false, i))
        else 0) ≠
      (∑ i : SrcIdx S, ∑ j : SnkIdx S,
        if IsTargetTerm S true i j then
          dotProduct (R.Y (true, j)) (powM R (targetExp S true) *ᵥ R.X (true, i))
        else 0)) :
    ¬ HyperTNEntailsK ℚ theta222Inc (exactPremSet theta222Inc P) := by
  have hExLive : ∃ (bStar : Bool) (iStar : SrcIdx S) (jStar : SnkIdx S),
      IsLiveTerm S P bStar iStar jStar ∧
      signedClassCount S P (targetState S bStar iStar jStar) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hSepK (separateHub_target_eq_of_zeroSignedCount hall R)
  rcases hExLive with ⟨bStar, iStar, jStar, hLive, hCountNe⟩
  rcases separateHub_exists_binaryShiftTwin (K := ℚ) S P hConn hSep hFixedArm bStar iStar jStar hLive hCountNe with
    ⟨Dom, _, _, T₀, T₁, _, hPremQ, hFullNe⟩
  intro hEntQ
  exact hFullNe ((hyperTNEntailsK_exactPremSet_iff ℚ theta222Inc P).mp hEntQ Dom T₀ T₁ hPremQ)

end SeparateHubCharPLift

end AllCharFieldSEMSoundnessAndRestrictions

end Causality.TCPureSyntaxAndCharPCycles
