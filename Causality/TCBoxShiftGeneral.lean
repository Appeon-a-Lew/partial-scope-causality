import Causality.TCDiamondFrontier
import Causality.FixedDomainGeneral
import Causality.FixedDomainDecidable
import Causality.TCTNGenInvL10

/-!
# Generalized Parametric `BoxShift_{a,b,s₀}`, Universal `Π₁⁰` Complexity Reduction & Level-10 Finite-State Decidability (`TCBoxShiftGeneral`)

This module establishes three foundational advances toward solving all-finite-domain partial-scope
identifiability (`PGIdentifiable`):

## Part 1: Generalized Parametric `BoxShift_{a,b,s₀}` Obstruction Engine & Missing-Singleton Frontier
Strictly generalizes `TCDiamondFrontier.boxShift_not_PGIdentifiable` (which fixed `a = b = s₀ = 1`)
to arbitrary integer wire steps `(-a, 0, +b)` and arbitrary target shift `s₀ : ℤ` on the exact
reachable sum predicate `IsBoxSum a b n r`:
1. **`boxShiftGen_not_PGIdentifiable`**: For ANY `k ≥ 1`, ANY hypergraph `ℱ ⊆ 2^{Fin k}`, ANY
   `a b s₀ : ℤ`, and ANY predicate `P : ℤ → Prop` satisfying `P 0`, `¬ P (-s₀)`, and `S`-invariance
   on `IsBoxSum a b (k - S.card) r` for every `S ∈ ℱ`, `diamondPremises k ℱ` fails to identify
   `P(E)` on `diamondGraph k`.
2. **`diamond_mod_s1_univ_not_PGIdentifiable`** (Infinite Missing-Singleton Family):
   For EVERY `k ≥ 1`, `s₁ : ℕ`, `d ≥ 2` with `¬ (d ∣ s₁)`, `¬ (d ∣ k)`, and `¬ (d ∣ (2k - s₁))`
   (over `ℤ`), EVERY hypergraph `ℱ` whose set sizes all satisfy `|S| = k ∨ d ∣ (|S| - s₁)` is
   strictly non-identifiable (`¬ PGIdentifiable`), via `a = b = 1, s₀ = s₁` and the 2-residue
   invariant `P(x) ↔ x % d = 0 ∨ x % d = (k - s₁) % d`!
3. **All 8 Newly Settled Missing-Singleton Symmetric Diamonds (`k ≤ 12`):**
   - `diamond6_256_not_PGIdentifiable` (`k = 6`, `{2, 5, 6}`, `a=1, b=1, s₀=2`, 4-element invariant)
   - `diamond8_258_not_PGIdentifiable` (`k = 8`, `{2, 5, 8}`, `s₁=2, d=3`)
   - `diamond9_269_not_PGIdentifiable` (`k = 9`, `{2, 6, 9}`, `a=1, b=3, s₀=2`, mod-4 invariant)
   - `diamond9_279_not_PGIdentifiable` (`k = 9`, `{2, 7, 9}`, `s₁=2, d=5`)
   - `diamond10_3710_not_PGIdentifiable` (`k = 10`, `{3, 7, 10}`, `s₁=3, d=4`)
   - `diamond11_2711_not_PGIdentifiable` (`k = 11`, `{2, 7, 11}`, `a=2, b=7, s₀=14`, 16-element `IsBoxSum` invariant)
   - `diamond12_2912_not_PGIdentifiable` (`k = 12`, `{2, 9, 12}`, `s₁=2, d=7`)
   - `diamond12_3812_not_PGIdentifiable` (`k = 12`, `{3, 8, 12}`, `s₁=3, d=5`)

## Part 2: Universal `Π₁⁰` Complexity Reduction for All-Finite-Domain `PGIdentifiable`
4. **`finDomain`**: Canonical finite domain `v ↦ Fin (d v)` for `d : V → ℕ` with `∀ v, 1 ≤ d v`.
5. **`PGIdentifiable_iff_forall_fin_PGIdentifiableOn`**: Reduces the type-quantified definition
   `PGIdentifiable G 𝒟 X Y` (quantifying over all `D : ObsDomain V` in `Type`) to an explicit
   countable universal quantification over cardinalities `d : V → ℕ`.
6. **`PGIdentifiable_iff_forall_fin_polySentence`**: Combines with
   `FixedDomain.PGIdentifiableOn_iff_polySentence_pgBound` to prove that all-finite-domain
   identifiability is equivalent to `∀ d : V → ℕ, (∀ v, 1 ≤ d v) → PolySentence ...`, placing
   general `PGIdentifiable` inside `Π₁⁰` (co-r.e.) via Tarski-Seidenberg decidability of each
   fixed-domain first-order real sentence.

## Part 3: Finite-State Decidability of Level-10 `TwoSidedOpSwap`
7. **`card_twoSidedOpKind`** (`= 8`) & **`card_twoSidedOpState`** (`= 4 * 8 ^ Fintype.card K`).
8. **`twoSidedOpSwap_reachable_iff_reachN`**: Reachability in `TwoSidedOpSwapStep 𝒢 ℱ` is equivalent
   to bounded-step reachability in `< 4 * 8 ^ |K|` steps (simple-path pigeonhole shortening),
   establishing exact finite-state decidability of the Level-10 rule.
-/

open scoped BigOperators Classical

namespace Causality
namespace TCBoxShiftGeneral

open CausalModel GeneralizedQ PartialScope TCSwapProj TCFourierObstruction
open TCFactorSwapProj TCGroupGaugeObstruction TCDiamondFrontier
open FixedDomainGeneral FixedDomain TCTNGenInvL10

set_option linter.unusedSectionVars false

/-! ### Part 1: Generalized Parametric `BoxShift_{a,b,s₀}` Engine & Missing-Singleton Frontier -/

section GeneralizedBoxShiftEngine

/-- Parametric 3-valued integer shift: `0 ↦ -a`, `1 ↦ 0`, `2 ↦ b`. -/
def boxValGen (a b : ℤ) (x : Fin 3) : ℤ :=
  match x with
  | ⟨0, _⟩ => -a
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => b

private lemma boxValGen_0 (a b : ℤ) : boxValGen a b 0 = -a := rfl
private lemma boxValGen_1 (a b : ℤ) : boxValGen a b 1 = 0 := rfl
private lemma boxValGen_2 (a b : ℤ) : boxValGen a b 2 = b := rfl

/-- Exact reachable sums of `n` wire values drawn from `{-a, 0, b}`. -/
def IsBoxSum (a b : ℤ) (n : ℕ) (r : ℤ) : Prop :=
  ∃ f : Fin n → Fin 3, r = ∑ i : Fin n, boxValGen a b (f i)

/-- Every `IsBoxSum a b n r` has the explicit count representation `c₂ * b - c₀ * a` with
`c₀ + c₂ ≤ n`. -/
lemma isBoxSum_counts {a b : ℤ} {n : ℕ} {r : ℤ} (hr : IsBoxSum a b n r) :
    ∃ c₀ c₂ : ℕ, c₀ + c₂ ≤ n ∧ r = (c₂ : ℤ) * b - (c₀ : ℤ) * a := by
  rcases hr with ⟨f, rfl⟩
  let S0 : Finset (Fin n) := Finset.univ.filter (fun i => f i = 0)
  let S2 : Finset (Fin n) := Finset.univ.filter (fun i => f i = 2)
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro i hi0 hi2
    simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hi2
    rw [hi0] at hi2
    exact absurd hi2 (by decide)
  have hcard : S0.card + S2.card ≤ n := by
    calc S0.card + S2.card = (S0 ∪ S2).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n
  refine ⟨S0.card, S2.card, hcard, ?_⟩
  have hterm : ∀ i : Fin n, boxValGen a b (f i) =
      (if f i = 2 then b else 0) - (if f i = 0 then a else 0) := by
    intro i
    match hf : f i with
    | ⟨0, _⟩ => simp [boxValGen]
    | ⟨1, _⟩ => simp [boxValGen]
    | ⟨2, _⟩ => simp [boxValGen]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Interval bounds for `IsBoxSum a b n r` when `0 ≤ a` and `0 ≤ b`. -/
lemma isBoxSum_bounds {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} {r : ℤ}
    (hr : IsBoxSum a b n r) :
    -((n : ℤ) * a) ≤ r ∧ r ≤ (n : ℤ) * b := by
  rcases isBoxSum_counts hr with ⟨c₀, c₂, hle, rfl⟩
  have h0 : (0 : ℤ) ≤ (c₀ : ℤ) * a := mul_nonneg (Int.natCast_nonneg c₀) ha
  have h2 : (0 : ℤ) ≤ (c₂ : ℤ) * b := mul_nonneg (Int.natCast_nonneg c₂) hb
  have hc0 : (c₀ : ℤ) ≤ (n : ℤ) := by omega
  have hc2 : (c₂ : ℤ) ≤ (n : ℤ) := by omega
  constructor
  · have h1 : (c₀ : ℤ) * a ≤ (n : ℤ) * a := mul_le_mul_of_nonneg_right hc0 ha
    linarith
  · have h1 : (c₂ : ℤ) * b ≤ (n : ℤ) * b := mul_le_mul_of_nonneg_right hc2 hb
    linarith

private lemma sum_mergeSub_boxValGen {k : ℕ} (a b : ℤ) (S : Finset (Fin k)) (c : Fin 3)
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), Fin 3) :
    ∑ i : Fin k, boxValGen a b (mergeSub (I := fun _ => Fin 3) S (fun _ => c) bR i) =
    (S.card : ℤ) * boxValGen a b c +
      ∑ j : (Finset.univ \ S : Finset (Fin k)), boxValGen a b (bR j) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  congr 1
  · have h1 : ∑ i ∈ S, boxValGen a b (mergeSub (I := fun _ => Fin 3) S (fun _ => c) bR i) =
        ∑ _i ∈ S, boxValGen a b c :=
      Finset.sum_congr rfl fun _i hi => by simp [mergeSub, hi]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  · rw [← Finset.sum_attach (Finset.univ \ S)]
    apply Finset.sum_congr rfl; intro j _
    have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2
    simp [mergeSub, hj]

private lemma sum_coe_isBoxSum {k : ℕ} (a b : ℤ) (T : Finset (Fin k)) (f : T → Fin 3) :
    IsBoxSum a b T.card (∑ j : T, boxValGen a b (f j)) := by
  have hcard : Fintype.card T = T.card := Fintype.card_coe T
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => f (e i), ?_⟩
  exact (Equiv.sum_comp e (fun j => boxValGen a b (f j))).symm

/-- **Generalized Parametric `BoxShift_{a,b,s₀}` Non-Identifiability Engine
(`boxShiftGen_not_PGIdentifiable`):**
For ANY `k ≥ 1`, ANY hypergraph `ℱ ⊆ 2^{Fin k}`, ANY `a b s₀ : ℤ`, and ANY predicate `P : ℤ → Prop`
satisfying `P 0`, `¬ P (-s₀)`, and `S`-invariance on `IsBoxSum a b (k - S.card) r` for every `S ∈ ℱ`,
`diamondPremises k ℱ` fails to identify `P(E)` on `diamondGraph k`! -/
theorem boxShiftGen_not_PGIdentifiable {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) (a b s₀ : ℤ) (P : ℤ → Prop)
    (hP0 : P 0) (hPs0 : ¬ P (-s₀))
    (hInv0 : ∀ S ∈ ℱ, ∀ r : ℤ, IsBoxSum a b (k - S.card) r →
      (P r ↔ P (r + b * (S.card : ℤ) - s₀)))
    (hInv1 : ∀ S ∈ ℱ, ∀ r : ℤ, IsBoxSum a b (k - S.card) r →
      (P (r - a * (S.card : ℤ)) ↔ P (r - s₀))) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let p₁ : Bool → ℝ := fun x => if x then 0 else 1
  let p₂ : Bool → ℝ := fun x => if x then 1 else 0
  let target1 : Bool → Fin 3 := fun x => if x then 0 else 1
  let target2 : Bool → Fin 3 := fun x => if x then 1 else 2
  let B₁ : ∀ _i : Fin k, Bool → Fin 3 → ℝ := fun _ x y => if y = target1 x then 1 else 0
  let B₂ : ∀ _i : Fin k, Bool → Fin 3 → ℝ := fun _ x y => if y = target2 x then 1 else 0
  let W₁ : (Fin k → Fin 3) → ℝ := fun y => if P (∑ i : Fin k, boxValGen a b (y i)) then 1 else 0
  let W₂ : (Fin k → Fin 3) → ℝ :=
    fun y => if P ((∑ i : Fin k, boxValGen a b (y i)) - s₀) then 1 else 0
  have hK : ∀ y : Fin k → Fin 3, signedK p₁ B₁ y = signedK p₂ B₂ y := by
    intro y
    unfold signedK
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [p₁, p₂, B₁, B₂, target1, target2, Bool.false_eq_true, ite_true, ite_false,
      zero_mul, one_mul, zero_add, add_zero]
  have hXS_eval : ∀ (tgt : Bool → Fin 3) (W : (Fin k → Fin 3) → ℝ)
      (S : Finset (Fin k)) (x : Bool) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), Fin 3),
      signedXS (fun _ x' y => if y = tgt x' then (1 : ℝ) else 0) W S x bR =
      W (mergeSub (I := fun _ => Fin 3) S (fun _ => tgt x) bR) := by
    intro tgt W S x bR
    unfold signedXS
    rw [Finset.sum_eq_single (fun _ => tgt x)]
    · simp
    · intro bS _ hne
      have hex : ∃ i : S, bS i ≠ tgt x := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (if bS i₀ = tgt x then (1 : ℝ) else 0) = 0 := by simp [hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX : ∀ S ∈ ℱ, ∀ x bR, signedXS B₁ W₁ S x bR = signedXS B₂ W₂ S x bR := by
    intro S hS x bR
    change signedXS (fun _ x' y => if y = target1 x' then (1 : ℝ) else 0) W₁ S x bR =
      signedXS (fun _ x' y => if y = target2 x' then (1 : ℝ) else 0) W₂ S x bR
    rw [hXS_eval target1 W₁ S x bR, hXS_eval target2 W₂ S x bR]
    dsimp only [W₁, W₂]
    rw [sum_mergeSub_boxValGen a b S (target1 x) bR,
      sum_mergeSub_boxValGen a b S (target2 x) bR]
    set r : ℤ := ∑ j : (Finset.univ \ S : Finset (Fin k)), boxValGen a b (bR j)
    have hcard : (Finset.univ \ S : Finset (Fin k)).card = k - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hbox : IsBoxSum a b (k - S.card) r := by
      rw [← hcard]
      exact sum_coe_isBoxSum a b (Finset.univ \ S) bR
    cases x
    · have ht1 : boxValGen a b (target1 false) = 0 := boxValGen_1 a b
      have ht2 : boxValGen a b (target2 false) = b := boxValGen_2 a b
      rw [ht1, ht2, mul_zero, zero_add]
      have hrew : (S.card : ℤ) * b + r - s₀ = r + b * (S.card : ℤ) - s₀ := by ring
      rw [hrew]
      exact if_congr (hInv0 S hS r hbox) rfl rfl
    · have ht1 : boxValGen a b (target1 true) = -a := boxValGen_0 a b
      have ht2 : boxValGen a b (target2 true) = 0 := boxValGen_1 a b
      rw [ht1, ht2, mul_zero, zero_add]
      have hrew : (S.card : ℤ) * (-a) + r = r - a * (S.card : ℤ) := by ring
      rw [hrew]
      exact if_congr (hInv1 S hS r hbox) rfl rfl
  have hT_eval : ∀ (W : (Fin k → Fin 3) → ℝ),
      ∑ y : Fin k → Fin 3, (∏ i : Fin k, if y i = (1 : Fin 3) then (1 : ℝ) else 0) * W y =
      W (fun _ => 1) := by
    intro W
    rw [Finset.sum_eq_single (fun _ => (1 : Fin 3))]
    · simp
    · intro y _ hne
      have hex : ∃ i : Fin k, y i ≠ 1 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (if y i₀ = (1 : Fin 3) then (1 : ℝ) else 0) = 0 := by simp [hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT : signedT p₁ B₁ W₁ ≠ signedT p₂ B₂ W₂ := by
    unfold signedT
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [p₁, p₂, B₁, B₂, target1, target2, Bool.false_eq_true, ite_true, ite_false,
      zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero]
    rw [hT_eval W₁, hT_eval W₂]
    dsimp only [W₁, W₂]
    have hsum0 : ∑ _i : Fin k, boxValGen a b (1 : Fin 3) = 0 := by simp [boxValGen_1]
    rw [hsum0, zero_sub]
    simp only [hP0, hPs0, ite_true, ite_false]
    norm_num
  exact signed_twin_to_positive_diamond hk ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX hT

/-- Interval-bounded specialization of `boxShiftGen_not_PGIdentifiable` for `0 ≤ a, 0 ≤ b`. -/
theorem boxShiftGen_of_bounds_not_PGIdentifiable {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) (a b s₀ : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (P : ℤ → Prop)
    (hP0 : P 0) (hPs0 : ¬ P (-s₀))
    (hInv0 : ∀ S ∈ ℱ, ∀ r : ℤ, -(((k - S.card : ℕ) : ℤ) * a) ≤ r →
      r ≤ ((k - S.card : ℕ) : ℤ) * b → (P r ↔ P (r + b * (S.card : ℤ) - s₀)))
    (hInv1 : ∀ S ∈ ℱ, ∀ r : ℤ, -(((k - S.card : ℕ) : ℤ) * a) ≤ r →
      r ≤ ((k - S.card : ℕ) : ℤ) * b → (P (r - a * (S.card : ℤ)) ↔ P (r - s₀))) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ :=
  boxShiftGen_not_PGIdentifiable hk ℱ a b s₀ P hP0 hPs0
    (fun S hS r hr => hInv0 S hS r (isBoxSum_bounds ha hb hr).1 (isBoxSum_bounds ha hb hr).2)
    (fun S hS r hr => hInv1 S hS r (isBoxSum_bounds ha hb hr).1 (isBoxSum_bounds ha hb hr).2)

/-- **Infinite Missing-Singleton Modular Non-Identifiability Family
(`diamond_mod_s1_univ_not_PGIdentifiable`):**
For EVERY `k ≥ 1`, base size `s₁ : ℕ`, modulus `d ≥ 2` with `¬ (d ∣ s₁)`, `¬ (d ∣ k)`, and
`¬ (d ∣ (2k - s₁))` over `ℤ`, ANY hypergraph `ℱ` on `Fin k` whose set sizes all satisfy
`|S| = k ∨ d ∣ (|S| - s₁)` fails to identify `P(E)` on `diamondGraph k`!

Setting `s₁ = 1` recovers `diamond_mod_univ_not_PGIdentifiable`; setting `s₁ ≥ 2` simultaneously
settles infinitely many missing-singleton symmetric families including `(8,{2,5,8})`, `(9,{2,7,9})`,
`(10,{3,7,10})`, `(12,{2,9,12})`, and `(12,{3,8,12})`. -/
theorem diamond_mod_s1_univ_not_PGIdentifiable {k s₁ d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hd_s1 : ¬ ((d : ℤ) ∣ (s₁ : ℤ)))
    (hd_k : ¬ ((d : ℤ) ∣ (k : ℤ)))
    (hd_2k : ¬ ((d : ℤ) ∣ (2 * (k : ℤ) - (s₁ : ℤ))))
    (ℱ : Finset (Finset (Fin k)))
    (hℱ : ∀ S ∈ ℱ, S.card = k ∨ (d : ℤ) ∣ ((S.card : ℤ) - (s₁ : ℤ))) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let D : ℤ := (d : ℤ)
  have hDpos : 0 < D := by omega
  let P : ℤ → Prop := fun x => x % D = 0 ∨ x % D = ((k : ℤ) - (s₁ : ℤ)) % D
  have hmod_eq_iff : ∀ u v : ℤ, u % D = v % D ↔ D ∣ (u - v) := by
    intro u v
    constructor
    · intro h
      have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
      exact Int.dvd_of_emod_eq_zero this
    · intro h
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  have hP0 : P 0 := Or.inl (Int.zero_emod D)
  have hPs0 : ¬ P (-(s₁ : ℤ)) := by
    rintro (h1 | h2)
    · have hdvd : D ∣ (-(s₁ : ℤ) - 0) := (hmod_eq_iff _ _).mp (by simpa using h1)
      rw [sub_zero, dvd_neg] at hdvd
      exact hd_s1 hdvd
    · have hdvd : D ∣ (-(s₁ : ℤ) - ((k : ℤ) - (s₁ : ℤ))) := (hmod_eq_iff _ _).mp h2
      have hrew : -(s₁ : ℤ) - ((k : ℤ) - (s₁ : ℤ)) = -(k : ℤ) := by ring
      rw [hrew, dvd_neg] at hdvd
      exact hd_k hdvd
  have hPk_neg : ¬ P (-(k : ℤ)) := by
    rintro (h1 | h2)
    · have hdvd : D ∣ (-(k : ℤ) - 0) := (hmod_eq_iff _ _).mp (by simpa using h1)
      rw [sub_zero, dvd_neg] at hdvd
      exact hd_k hdvd
    · have hdvd : D ∣ (-(k : ℤ) - ((k : ℤ) - (s₁ : ℤ))) := (hmod_eq_iff _ _).mp h2
      have hrew : -(k : ℤ) - ((k : ℤ) - (s₁ : ℤ)) = -(2 * (k : ℤ) - (s₁ : ℤ)) := by ring
      rw [hrew, dvd_neg] at hdvd
      exact hd_2k hdvd
  refine boxShiftGen_of_bounds_not_PGIdentifiable hk ℱ 1 1 (s₁ : ℤ)
    (by omega) (by omega) P hP0 hPs0 ?_ ?_
  · intro S hS r hlo hhi
    rcases hℱ S hS with hSk | hdiv
    · have hr0 : r = 0 := by rw [hSk, Nat.sub_self] at hlo hhi; omega
      subst hr0
      rw [hSk, zero_add, one_mul]
      exact ⟨fun _ => Or.inr rfl, fun _ => hP0⟩
    · have hmod : (r + 1 * (S.card : ℤ) - (s₁ : ℤ)) % D = r % D := by
        rw [hmod_eq_iff]
        have hrew : r + 1 * (S.card : ℤ) - (s₁ : ℤ) - r = (S.card : ℤ) - (s₁ : ℤ) := by ring
        rw [hrew]; exact hdiv
      simp only [P, hmod]
  · intro S hS r hlo hhi
    rcases hℱ S hS with hSk | hdiv
    · have hr0 : r = 0 := by rw [hSk, Nat.sub_self] at hlo hhi; omega
      subst hr0
      rw [hSk, one_mul, zero_sub, zero_sub]
      exact ⟨fun h => absurd h hPk_neg, fun h => absurd h hPs0⟩
    · have hmod : (r - 1 * (S.card : ℤ)) % D = (r - (s₁ : ℤ)) % D := by
        rw [hmod_eq_iff]
        have hrew : r - 1 * (S.card : ℤ) - (r - (s₁ : ℤ)) = -((S.card : ℤ) - (s₁ : ℤ)) := by ring
        rw [hrew, dvd_neg]; exact hdiv
      simp only [P, hmod]

/-- **Newly Settled Missing-Singleton Diamond (`k = 6`, `{2, 5, 6}`):**
Proved via `BoxShift_{1,1,2}` with the exact 4-element invariant `{0, 1, 3, 4}`. -/
theorem diamond6_256_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 6)
      (diamondPremises 6 (Finset.univ.filter fun S : Finset (Fin 6) =>
        S.card = 2 ∨ S.card = 5 ∨ S.card = 6)) {vE 6} ∅ := by
  let P : ℤ → Prop := fun s => s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 4
  refine boxShiftGen_of_bounds_not_PGIdentifiable (by omega) _ 1 1 2 (by omega) (by omega) P
    (Or.inl rfl) (by omega) ?_ ?_
  · intro S hS r hlo hhi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with h | h | h <;> simp only [P, h] at hlo hhi ⊢ <;> omega
  · intro S hS r hlo hhi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with h | h | h <;> simp only [P, h] at hlo hhi ⊢ <;> omega

/-- **Newly Settled Missing-Singleton Diamond (`k = 8`, `{2, 5, 8}`):**
Instant corollary of `diamond_mod_s1_univ_not_PGIdentifiable` (`s₁ = 2, d = 3`). -/
theorem diamond8_258_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 8)
      (diamondPremises 8 (Finset.univ.filter fun S : Finset (Fin 8) =>
        S.card = 2 ∨ S.card = 5 ∨ S.card = 8)) {vE 8} ∅ := by
  refine diamond_mod_s1_univ_not_PGIdentifiable (s₁ := 2) (d := 3)
    (by omega) (by omega) (by decide) (by decide) (by decide) _ ?_
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rcases hS with h2 | h5 | h8
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inr ⟨1, by omega⟩
  · exact Or.inl h8

/-- **Newly Settled Missing-Singleton Diamond (`k = 9`, `{2, 6, 9}`):**
Proved via asymmetric `BoxShift_{1,3,2}` (`a = 1, b = 3, s₀ = 2`) with the mod-4 invariant
`s % 4 = 0 ∨ s % 4 = 1`. -/
theorem diamond9_269_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 9)
      (diamondPremises 9 (Finset.univ.filter fun S : Finset (Fin 9) =>
        S.card = 2 ∨ S.card = 6 ∨ S.card = 9)) {vE 9} ∅ := by
  let P : ℤ → Prop := fun s => s % 4 = 0 ∨ s % 4 = 1
  refine boxShiftGen_of_bounds_not_PGIdentifiable (by omega) _ 1 3 2 (by omega) (by omega) P
    (Or.inl (by norm_num)) (by omega) ?_ ?_
  · intro S hS r hlo hhi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with h | h | h <;> simp only [P, h] at hlo hhi ⊢ <;> omega
  · intro S hS r hlo hhi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with h | h | h <;> simp only [P, h] at hlo hhi ⊢ <;> omega

/-- **Newly Settled Missing-Singleton Diamond (`k = 9`, `{2, 7, 9}`):**
Instant corollary of `diamond_mod_s1_univ_not_PGIdentifiable` (`s₁ = 2, d = 5`). -/
theorem diamond9_279_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 9)
      (diamondPremises 9 (Finset.univ.filter fun S : Finset (Fin 9) =>
        S.card = 2 ∨ S.card = 7 ∨ S.card = 9)) {vE 9} ∅ := by
  refine diamond_mod_s1_univ_not_PGIdentifiable (s₁ := 2) (d := 5)
    (by omega) (by omega) (by decide) (by decide) (by decide) _ ?_
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rcases hS with h2 | h7 | h9
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inr ⟨1, by omega⟩
  · exact Or.inl h9

/-- **Newly Settled Missing-Singleton Diamond (`k = 10`, `{3, 7, 10}`):**
Instant corollary of `diamond_mod_s1_univ_not_PGIdentifiable` (`s₁ = 3, d = 4`). -/
theorem diamond10_3710_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 10)
      (diamondPremises 10 (Finset.univ.filter fun S : Finset (Fin 10) =>
        S.card = 3 ∨ S.card = 7 ∨ S.card = 10)) {vE 10} ∅ := by
  refine diamond_mod_s1_univ_not_PGIdentifiable (s₁ := 3) (d := 4)
    (by omega) (by omega) (by decide) (by decide) (by decide) _ ?_
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rcases hS with h3 | h7 | h10
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inr ⟨1, by omega⟩
  · exact Or.inl h10

private def comp11_2711 : Finset ℤ :=
  {-30, -20, -17, -10, -7, 0, 3, 10, 13, 20, 23, 28, 35, 38, 45, 63}

private lemma comp11_2711_s2_bwd :
    ∀ c₀ c₂ : Fin 10, c₀.val + c₂.val ≤ 9 →
      let r : ℤ := (c₂.val : ℤ) * 7 - (c₀.val : ℤ) * 2
      (r - 4 ∈ comp11_2711 ↔ r - 14 ∈ comp11_2711) := by
  decide

private lemma comp11_2711_s7_fwd :
    ∀ c₀ c₂ : Fin 5, c₀.val + c₂.val ≤ 4 →
      let r : ℤ := (c₂.val : ℤ) * 7 - (c₀.val : ℤ) * 2
      (r ∈ comp11_2711 ↔ r + 35 ∈ comp11_2711) := by
  decide

private lemma comp11_2711_s7_bwd :
    ∀ c₀ c₂ : Fin 5, c₀.val + c₂.val ≤ 4 →
      let r : ℤ := (c₂.val : ℤ) * 7 - (c₀.val : ℤ) * 2
      (r - 14 ∈ comp11_2711 ↔ r - 14 ∈ comp11_2711) := by
  intro _ _ _; exact Iff.rfl

/-- **Newly Settled Missing-Singleton Diamond (`k = 11`, `{2, 7, 11}`):**
Proved via asymmetric `BoxShift_{2,7,14}` (`a = 2, b = 7, s₀ = 14`) using the exact `IsBoxSum`
16-element connected component `comp11_2711`. -/
theorem diamond11_2711_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 11)
      (diamondPremises 11 (Finset.univ.filter fun S : Finset (Fin 11) =>
        S.card = 2 ∨ S.card = 7 ∨ S.card = 11)) {vE 11} ∅ := by
  refine boxShiftGen_not_PGIdentifiable (by omega) _ 2 7 14 (fun s => s ∈ comp11_2711)
    (by decide) (by decide) ?_ ?_
  · intro S hS r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with h2 | h7 | h11
    · rw [h2]; norm_num
    · rw [h7] at hr ⊢
      rcases isBoxSum_counts hr with ⟨c₀, c₂, hle, rfl⟩
      have hspec := comp11_2711_s7_fwd ⟨c₀, by omega⟩ ⟨c₂, by omega⟩ hle
      simpa [show (7 : ℤ) * (7 : ℤ) - 14 = 35 by norm_num, add_sub_assoc] using hspec
    · rw [h11] at hr ⊢
      rcases isBoxSum_counts hr with ⟨c₀, c₂, hle, rfl⟩
      have hc0 : c₀ = 0 := by omega
      have hc2 : c₂ = 0 := by omega
      subst hc0; subst hc2
      decide
  · intro S hS r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with h2 | h7 | h11
    · rw [h2] at hr ⊢
      rcases isBoxSum_counts hr with ⟨c₀, c₂, hle, rfl⟩
      have hspec := comp11_2711_s2_bwd ⟨c₀, by omega⟩ ⟨c₂, by omega⟩ hle
      simpa [show (2 : ℤ) * (2 : ℤ) = 4 by norm_num] using hspec
    · rw [h7]; norm_num
    · rw [h11] at hr ⊢
      rcases isBoxSum_counts hr with ⟨c₀, c₂, hle, rfl⟩
      have hc0 : c₀ = 0 := by omega
      have hc2 : c₂ = 0 := by omega
      subst hc0; subst hc2
      decide

/-- **Newly Settled Missing-Singleton Diamond (`k = 12`, `{2, 9, 12}`):**
Instant corollary of `diamond_mod_s1_univ_not_PGIdentifiable` (`s₁ = 2, d = 7`). -/
theorem diamond12_2912_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 12)
      (diamondPremises 12 (Finset.univ.filter fun S : Finset (Fin 12) =>
        S.card = 2 ∨ S.card = 9 ∨ S.card = 12)) {vE 12} ∅ := by
  refine diamond_mod_s1_univ_not_PGIdentifiable (s₁ := 2) (d := 7)
    (by omega) (by omega) (by decide) (by decide) (by decide) _ ?_
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rcases hS with h2 | h9 | h12
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inr ⟨1, by omega⟩
  · exact Or.inl h12

/-- **Newly Settled Missing-Singleton Diamond (`k = 12`, `{3, 8, 12}`):**
Instant corollary of `diamond_mod_s1_univ_not_PGIdentifiable` (`s₁ = 3, d = 5`). -/
theorem diamond12_3812_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 12)
      (diamondPremises 12 (Finset.univ.filter fun S : Finset (Fin 12) =>
        S.card = 3 ∨ S.card = 8 ∨ S.card = 12)) {vE 12} ∅ := by
  refine diamond_mod_s1_univ_not_PGIdentifiable (s₁ := 3) (d := 5)
    (by omega) (by omega) (by decide) (by decide) (by decide) _ ?_
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rcases hS with h3 | h8 | h12
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inr ⟨1, by omega⟩
  · exact Or.inl h12

end GeneralizedBoxShiftEngine

/-! ### Part 2: Universal `Π₁⁰` Complexity Reduction for All-Finite-Domain `PGIdentifiable` -/

section Pi01Reduction

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Canonical finite observed domain `v ↦ Fin (d v)` for any positive cardinality vector `d`. -/
def finDomain (d : V → ℕ) (hd : ∀ v, 1 ≤ d v) : ObsDomain V where
  Dom := fun v => Fin (d v)
  fin := fun _ => inferInstance
  dec := fun _ => inferInstance
  nonempty := fun v => ⟨⟨0, hd v⟩⟩

/-- **Countable-Domain Reduction (`PGIdentifiable_iff_forall_fin_PGIdentifiableOn`):**
All-finite-domain identifiability `PGIdentifiable G 𝒟 X Y` (quantifying over all `D : ObsDomain V`)
is equivalent to fixed-domain identifiability on every canonical finite domain `finDomain d hd`. -/
theorem PGIdentifiable_iff_forall_fin_PGIdentifiableOn {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔
      ∀ (d : V → ℕ) (hd : ∀ v, 1 ≤ d v), PGIdentifiableOn G (finDomain d hd) 𝒟 X Y := by
  constructor
  · intro h d hd
    exact PGIdentifiableOn_of_PGIdentifiable h (finDomain d hd)
  · intro h D
    let d : V → ℕ := fun v => Fintype.card (D.Dom v)
    have hd : ∀ v, 1 ≤ d v := fun v => Fintype.card_pos (α := D.Dom v)
    refine PGIdentifiableOn_antitone (D := D) (D' := finDomain d hd) ?_ (h d hd)
    intro v
    exact le_of_eq (Fintype.card_fin (d v)).symm

/-- **Universal `Π₁⁰` First-Order Real Reduction (`PGIdentifiable_iff_forall_fin_polySentence`):**
All-finite-domain partial-scope identifiability `PGIdentifiable G 𝒟 X Y` is equivalent to the
countable universal conjunction of explicit Tarski-Seidenberg decidable universal real polynomial
sentences `PolySentence G (finDomain d hd) 𝒟 X Y (pgBound (finDomain d hd) 𝒟 X Y)` over all
positive cardinality tuples `d : V → ℕ`. In particular, general `PGIdentifiable` lies in `Π₁⁰`
(co-r.e.), and every non-identifiable instance has a finite domain cardinality tuple witnessed by
the negation of a decidable first-order real sentence. -/
theorem PGIdentifiable_iff_forall_fin_polySentence {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔
      ∀ (d : V → ℕ) (hd : ∀ v, 1 ≤ d v),
        PolySentence G (finDomain d hd) 𝒟 X Y (pgBound (finDomain d hd) 𝒟 X Y) := by
  rw [PGIdentifiable_iff_forall_fin_PGIdentifiableOn]
  constructor
  · intro h d hd
    exact (PGIdentifiableOn_iff_polySentence_pgBound (G := G) (D := finDomain d hd) 𝒟 X Y).mp (h d hd)
  · intro h d hd
    exact (PGIdentifiableOn_iff_polySentence_pgBound (G := G) (D := finDomain d hd) 𝒟 X Y).mpr (h d hd)

end Pi01Reduction

/-! ### Part 3: Finite-State Decidability of Level-10 `TwoSidedOpSwap` -/

section Level10Decidability

/-- Equivalence between `TwoSidedOpKind` and `Fin 8`. -/
def twoSidedOpKindEquivFin8 : TwoSidedOpKind ≃ Fin 8 where
  toFun
    | .f0 => 0
    | .f1 => 1
    | .op001 => 2
    | .op110 => 3
    | .op100 => 4
    | .op011 => 5
    | .op101 => 6
    | .op010 => 7
  invFun
    | ⟨0, _⟩ => .f0
    | ⟨1, _⟩ => .f1
    | ⟨2, _⟩ => .op001
    | ⟨3, _⟩ => .op110
    | ⟨4, _⟩ => .op100
    | ⟨5, _⟩ => .op011
    | ⟨6, _⟩ => .op101
    | ⟨7, _⟩ => .op010
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintypeTwoSidedOpKind : Fintype TwoSidedOpKind :=
  Fintype.ofEquiv (Fin 8) twoSidedOpKindEquivFin8.symm

theorem card_twoSidedOpKind : Fintype.card TwoSidedOpKind = 8 := by
  rw [Fintype.card_congr twoSidedOpKindEquivFin8, Fintype.card_fin]

/-- Equivalence between `TwoSidedOpState K` and `Bool × Bool × (K → TwoSidedOpKind)`. -/
def twoSidedOpStateEquiv (K : Type) :
    TwoSidedOpState K ≃ Bool × Bool × (K → TwoSidedOpKind) where
  toFun st := (st.sK, st.sE, st.wire)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv st := by cases st; rfl
  right_inv p := by rcases p with ⟨a, b, w⟩; rfl

noncomputable instance instFintypeTwoSidedOpState {K : Type} [Fintype K] :
    Fintype (TwoSidedOpState K) :=
  Fintype.ofEquiv (Bool × Bool × (K → TwoSidedOpKind)) (twoSidedOpStateEquiv K).symm

/-- Exact state-space cardinality of Level-10 `TwoSidedOpState K`: `4 * 8 ^ |K|`. -/
theorem card_twoSidedOpState {K : Type} [Fintype K] :
    Fintype.card (TwoSidedOpState K) = 4 * 8 ^ Fintype.card K := by
  rw [Fintype.card_congr (twoSidedOpStateEquiv K), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fun, card_twoSidedOpKind]
  ring

/-- Exact `n`-step reachability relation for any binary step relation `R`. -/
inductive ReachN {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop where
  | zero (x : α) : ReachN R 0 x x
  | succ {n : ℕ} {x y z : α} : R x y → ReachN R n y z → ReachN R (n + 1) x z

lemma reachN_to_reflTransGen {α : Type*} {R : α → α → Prop} {n : ℕ} {x y : α}
    (h : ReachN R n x y) : Relation.ReflTransGen R x y := by
  induction h with
  | zero _ => exact Relation.ReflTransGen.refl
  | succ hxy _ ih => exact Relation.ReflTransGen.head hxy ih

lemma reachN_trans {α : Type*} {R : α → α → Prop} {n m : ℕ} {x y z : α}
    (h1 : ReachN R n x y) (h2 : ReachN R m y z) : ReachN R (n + m) x z := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hxy _ ih =>
      rw [Nat.succ_add]
      exact ReachN.succ hxy (ih h2)

lemma reflTransGen_to_exists_reachN {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) : ∃ n : ℕ, ReachN R n x y := by
  induction h with
  | refl => exact ⟨0, ReachN.zero _⟩
  | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, reachN_trans hn (ReachN.succ hstep (ReachN.zero _))⟩

/-- Extract the vertex sequence `f : Fin (n + 1) → α` of an `n`-step walk. -/
private lemma reachN_walk {α : Type*} {R : α → α → Prop} {n : ℕ} {x y : α}
    (h : ReachN R n x y) :
    ∃ f : Fin (n + 1) → α, f 0 = x ∧ f ⟨n, Nat.lt_succ_self n⟩ = y ∧
      ∀ i : Fin n, R (f i.castSucc) (f i.succ) := by
  induction h with
  | zero x =>
      refine ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
  | @succ n x y z hxy hrest ih =>
      rcases ih with ⟨g, hg0, hgn, hgstep⟩
      refine ⟨Fin.cons x g, rfl, ?_, ?_⟩
      · have hlast : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) =
            Fin.succ ⟨n, Nat.lt_succ_self n⟩ := rfl
        rw [hlast, Fin.cons_succ]
        exact hgn
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [hg0] using hxy
        · intro j
          simpa using hgstep j

/-- Rebuild a sub-walk `ReachN R (j - i) (f i) (f j)` from a walk `f`. -/
private lemma walk_to_reachN {α : Type*} {R : α → α → Prop} {n : ℕ}
    (f : Fin (n + 1) → α) (hf : ∀ k : Fin n, R (f k.castSucc) (f k.succ)) :
    ∀ (d : ℕ) (i : ℕ) (hi : i + d ≤ n),
      ReachN R d (f ⟨i, by omega⟩) (f ⟨i + d, by omega⟩) := by
  intro d
  induction d with
  | zero =>
      intro i _
      exact ReachN.zero _
  | succ d ih =>
      intro i hi
      have hstep : R (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) := by
        have h := hf ⟨i, by omega⟩
        exact h
      have hrest : ReachN R d (f ⟨i + 1, by omega⟩) (f ⟨i + (d + 1), by omega⟩) := by
        have h := ih (i + 1) (by omega)
        have heq : (⟨i + 1 + d, by omega⟩ : Fin (n + 1)) = ⟨i + (d + 1), by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [← heq]
        exact h
      exact ReachN.succ hstep hrest

/-- On any finite state space `α`, any walk of length `≥ |α|` can be strictly shortened by deleting
a repeated state (pigeonhole principle). -/
lemma reflTransGen_iff_exists_reachN_lt_card {α : Type*} [Fintype α]
    (R : α → α → Prop) (x y : α) :
    Relation.ReflTransGen R x y ↔ ∃ n < Fintype.card α, ReachN R n x y := by
  constructor
  · intro h
    have hex : ∃ n, ReachN R n x y := reflTransGen_to_exists_reachN h
    let n₀ : ℕ := Nat.find hex
    have hn₀ : ReachN R n₀ x y := Nat.find_spec hex
    have hmin : ∀ m < n₀, ¬ ReachN R m x y := fun m hm => Nat.find_min hex hm
    refine ⟨n₀, ?_, hn₀⟩
    by_contra hge
    have hlt_card : Fintype.card α < Fintype.card (Fin (n₀ + 1)) := by
      rw [Fintype.card_fin]; omega
    rcases reachN_walk hn₀ with ⟨f, hf0, hfn, hfstep⟩
    obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
    have hcut : ∀ (a b : Fin (n₀ + 1)), a.val < b.val → f a = f b → False := by
      intro a b hab hfab
      have h1 : ReachN R a.val (f ⟨0, by omega⟩) (f ⟨a.val, a.isLt⟩) := by
        simpa using walk_to_reachN f hfstep a.val 0 (by omega)
      have h2 : ReachN R (n₀ - b.val) (f ⟨b.val, b.isLt⟩) (f ⟨n₀, by omega⟩) := by
        have h := walk_to_reachN f hfstep (n₀ - b.val) b.val (by omega)
        have heq : (⟨b.val + (n₀ - b.val), by omega⟩ : Fin (n₀ + 1)) = ⟨n₀, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [← heq]
        exact h
      have h1' : ReachN R a.val x (f a) := by simpa [hf0] using h1
      have h2' : ReachN R (n₀ - b.val) (f a) y := by
        rw [hfab]; simpa [hfn] using h2
      have hshort : ReachN R (a.val + (n₀ - b.val)) x y := reachN_trans h1' h2'
      exact hmin (a.val + (n₀ - b.val)) (by omega) hshort
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact hcut i j hlt hfij
    · exact hcut j i hgt hfij.symm
  · rintro ⟨_, _, h⟩
    exact reachN_to_reflTransGen h

/-- **Finite-State Decidability Bound for Level-10 `TwoSidedOpSwap`
(`twoSidedOpSwap_reachable_iff_reachN`):**
Reachability in `TwoSidedOpSwapStep 𝒢 ℱ` on any finite wire index type `K` is equivalent to
bounded-step reachability in `< 4 * 8 ^ |K|` steps! -/
theorem twoSidedOpSwap_reachable_iff_reachN {K : Type} [Fintype K] [DecidableEq K]
    (𝒢 ℱ : Finset (Finset K)) (st₁ st₂ : TwoSidedOpState K) :
    Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ) st₁ st₂ ↔
      ∃ n < 4 * 8 ^ Fintype.card K, ReachN (TwoSidedOpSwapStep 𝒢 ℱ) n st₁ st₂ := by
  rw [← card_twoSidedOpState (K := K)]
  exact reflTransGen_iff_exists_reachN_lt_card (TwoSidedOpSwapStep 𝒢 ℱ) st₁ st₂

end Level10Decidability

end TCBoxShiftGeneral
end Causality
