import Causality.TCGroupGaugeObstruction

/-!
# Exact Diamond Hypergraph Frontier: Universal `BoxShift` Obstructions & Level-6 `TensorFactorSwapProj` (`TCDiamondFrontier`)

This module advances both the negative and positive frontiers of all-domain partial-scope causal
identifiability (`PGIdentifiable`) for arbitrary premise hypergraphs `ℱ ⊆ 2^{Fin k}` on
`k`-branch diamonds `diamondGraph k` (`A → B₀, …, B_{k-1} → E`):

## Part 1–2: Universal `BoxShift[-1, 1]` Non-Identifiability Engine & Sharpness Theorems
Using `TCGroupGaugeObstruction.signed_twin_to_positive_diamond`, ANY integer invariant predicate
`P : ℤ → Prop` on the truncated 3-valued shift box `{-1, 0, +1}^k × {0, 1}` (`I_A = Bool`,
`I i = Fin 3`, pure `0/1` branch matrices) yields `¬ PGIdentifiable` (`boxShift_not_PGIdentifiable`).
Instant corollaries (zero trig, zero `sorry`, zero `native_decide`):
1. `diamond_singletons_univ_not_PGIdentifiable`: For ALL `k ≥ 1`, `{singletons, univ}` is non-ID.
2. `diamond2_full_not_PGIdentifiable`: At `k = 2`, ALL non-empty subsets `{{0}, {1}, {0, 1}}`
   fail to identify `P(E)` — proving `3 ≤ |S₁| + |S₂|` in `diamond_dichotomy_disjoint_pair` is sharp!
3. `diamond_large_m_univ_not_PGIdentifiable`: For ALL `m < k` with `2 * k + 2 ≤ 3 * m`,
   `{S : |S| = 1 ∨ |S| = m ∨ |S| = k}` is strictly non-ID (5-element invariant
   `{-(m-1), 0, k-m, m-1, k-1}`).
4. `diamond5_145_not_PGIdentifiable`: `k = 5`, `{1, 4, 5}` (all singletons, all 4-sets, `univ`) is non-ID.
5. `diamond8_168_not_PGIdentifiable`: `k = 8`, `{1, 6, 8}` (settling the headline mystery case
   `{singletons, {0..5}, {0..7}}` — non-ID even with ALL 28 6-sets + `univ`!).
6. `diamond_mod_univ_not_PGIdentifiable`: For ALL `d ≥ 2` with `¬ (d ∣ k)` and `¬ (d ∣ (2 * k - 1))`,
   `{S : |S| ≡ 1 (mod d)} ∪ {univ}` is strictly non-ID.

## Part 3–4: Level-6 Positive Rule — Linear-Factorization Swap-and-Projection (`TensorFactorSwapProj` / `LFS`)
Strictly beyond `SwapStep` / `TCUnified` / `TCMultiSplit` on `diamondGraph k`:
- `linearFactor_exists`: Every premise `S ∈ ℱ` yields a linear matrix factorization `MQ` rewriting
  `⊗_{i ∈ S} B₂ i a` in terms of `⊗_{i ∈ S} B₁ i a` against `W₂` (zero rank/positivity assumptions!).
- `tensorFactorSwapProj_eq` & `diamond_PGIdentifiable_of_LFS`: If a disjoint premise partition `Ps`
  of `M ⊆ Fin k \ J` admits a diagonal `FullSwapStep ℱ` path `(0, false) → (M, true)` and a split
  `SwapStep J ℱ` path `(M ∪ J, true) → (J, true)`, then `PGIdentifiable (diamondGraph k) ...`!
- `diamond4_134_PGIdentifiable` & `diamond4_134_not_SwapStep`: At `k = 4`, `{singletons, {0,1,2}, {0,1,2,3}}`
  is unconditionally `PGIdentifiable` via `LFS`, yet admits NO `SwapStep J ℱ` path for any `J`!
- `diamond5_overlap_cover_PGIdentifiable`: At `k = 5`, `{singletons, {0,1,2}, {0,1,3,4}}`
  (overlapping cover `{1, 3, 4}`, outside `SwapStep`) is unconditionally `PGIdentifiable` via `LFS`!
-/

open scoped BigOperators Classical

namespace Causality
namespace TCDiamondFrontier

open CausalModel GeneralizedQ PartialScope TCSwapProj TCFourierObstruction
open TCFactorSwapProj TCGroupGaugeObstruction

set_option linter.unusedSectionVars false

/-! ### Part 1: Universal `BoxShift[-1, 1]` Non-Identifiability Engine -/

section BoxShiftEngine

/-- Signed integer value of `Fin 3`: `0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`. -/
def boxVal (x : Fin 3) : ℤ := (x.val : ℤ) - 1

private lemma boxVal_bounds (x : Fin 3) : -1 ≤ boxVal x ∧ boxVal x ≤ 1 := by
  fin_cases x <;> simp [boxVal]

private lemma boxVal_0 : boxVal 0 = -1 := by decide
private lemma boxVal_1 : boxVal 1 = 0 := by decide
private lemma boxVal_2 : boxVal 2 = 1 := by decide

private lemma sum_boxVal_bounds {k : ℕ} (T : Finset (Fin k)) (f : T → Fin 3) :
    -(T.card : ℤ) ≤ ∑ j : T, boxVal (f j) ∧ ∑ j : T, boxVal (f j) ≤ (T.card : ℤ) := by
  have hlo : ∑ _j : T, (-1 : ℤ) ≤ ∑ j : T, boxVal (f j) :=
    Finset.sum_le_sum fun j _ => (boxVal_bounds (f j)).1
  have hhi : ∑ j : T, boxVal (f j) ≤ ∑ _j : T, (1 : ℤ) :=
    Finset.sum_le_sum fun j _ => (boxVal_bounds (f j)).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_neg, mul_one]
    at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma sum_mergeSub_boxVal {k : ℕ} (S : Finset (Fin k)) (c : Fin 3)
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), Fin 3) :
    ∑ i : Fin k, boxVal (mergeSub (I := fun _ => Fin 3) S (fun _ => c) bR i) =
    (S.card : ℤ) * boxVal c + ∑ j : (Finset.univ \ S : Finset (Fin k)), boxVal (bR j) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  congr 1
  · have h1 : ∑ i ∈ S, boxVal (mergeSub (I := fun _ => Fin 3) S (fun _ => c) bR i) =
        ∑ _i ∈ S, boxVal c :=
      Finset.sum_congr rfl fun i hi => by simp [mergeSub, hi]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  · rw [← Finset.sum_attach (Finset.univ \ S)]
    apply Finset.sum_congr rfl; intro j _
    have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2
    simp [mergeSub, hj]

/-- **Universal `BoxShift[-1, 1]` Non-Identifiability Theorem (`boxShift_not_PGIdentifiable`):**
For ANY `k ≥ 1`, ANY hypergraph `ℱ ⊆ 2^{Fin k}`, and ANY integer predicate `P : ℤ → Prop`
satisfying `P 0`, `¬ P (-1)`, and `S`-invariance for every `S ∈ ℱ` on the sum range `[-|S^c|, |S^c|]`,
`diamondPremises k ℱ` fails to identify `P(E)` on `diamondGraph k`! -/
theorem boxShift_not_PGIdentifiable {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) (P : ℤ → Prop)
    (hP0 : P 0) (hPm1 : ¬ P (-1))
    (hInv0 : ∀ S ∈ ℱ, ∀ r : ℤ, -((k - S.card : ℕ) : ℤ) ≤ r → r ≤ ((k - S.card : ℕ) : ℤ) →
      (P r ↔ P (r + (S.card : ℤ) - 1)))
    (hInv1 : ∀ S ∈ ℱ, ∀ r : ℤ, -((k - S.card : ℕ) : ℤ) ≤ r → r ≤ ((k - S.card : ℕ) : ℤ) →
      (P (r - (S.card : ℤ)) ↔ P (r - 1))) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let p₁ : Bool → ℝ := fun a => if a then 0 else 1
  let p₂ : Bool → ℝ := fun a => if a then 1 else 0
  let target1 : Bool → Fin 3 := fun a => if a then 0 else 1
  let target2 : Bool → Fin 3 := fun a => if a then 1 else 2
  let B₁ : ∀ _i : Fin k, Bool → Fin 3 → ℝ := fun _ a x => if x = target1 a then 1 else 0
  let B₂ : ∀ _i : Fin k, Bool → Fin 3 → ℝ := fun _ a x => if x = target2 a then 1 else 0
  let W₁ : (Fin k → Fin 3) → ℝ := fun b => if P (∑ i : Fin k, boxVal (b i)) then 1 else 0
  let W₂ : (Fin k → Fin 3) → ℝ := fun b => if P ((∑ i : Fin k, boxVal (b i)) - 1) then 1 else 0
  have hK : ∀ b : Fin k → Fin 3, signedK p₁ B₁ b = signedK p₂ B₂ b := by
    intro b
    unfold signedK
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [p₁, p₂, B₁, B₂, target1, target2, Bool.false_eq_true, ite_true, ite_false,
      zero_mul, one_mul, zero_add, add_zero]
  have hXS_eval : ∀ (tgt : Bool → Fin 3) (W : (Fin k → Fin 3) → ℝ)
      (S : Finset (Fin k)) (a : Bool) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), Fin 3),
      signedXS (fun _ a' x => if x = tgt a' then (1 : ℝ) else 0) W S a bR =
      W (mergeSub (I := fun _ => Fin 3) S (fun _ => tgt a) bR) := by
    intro tgt W S a bR
    unfold signedXS
    rw [Finset.sum_eq_single (fun _ => tgt a)]
    · simp
    · intro bS _ hne
      have hex : ∃ i : S, bS i ≠ tgt a := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (if bS i₀ = tgt a then (1 : ℝ) else 0) = 0 := by simp [hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR := by
    intro S hS a bR
    change signedXS (fun _ a' x => if x = target1 a' then (1 : ℝ) else 0) W₁ S a bR =
      signedXS (fun _ a' x => if x = target2 a' then (1 : ℝ) else 0) W₂ S a bR
    rw [hXS_eval target1 W₁ S a bR, hXS_eval target2 W₂ S a bR]
    dsimp only [W₁, W₂]
    rw [sum_mergeSub_boxVal S (target1 a) bR, sum_mergeSub_boxVal S (target2 a) bR]
    set r : ℤ := ∑ j : (Finset.univ \ S : Finset (Fin k)), boxVal (bR j)
    have hcard : (Finset.univ \ S : Finset (Fin k)).card = k - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hbd := sum_boxVal_bounds (Finset.univ \ S) bR
    rw [hcard] at hbd
    cases a
    · -- `a = false`: `target1 false = 1` (`boxVal = 0`), `target2 false = 2` (`boxVal = 1`)
      have ht1 : boxVal (target1 false) = 0 := boxVal_1
      have ht2 : boxVal (target2 false) = 1 := boxVal_2
      rw [ht1, ht2, mul_zero, zero_add, mul_one]
      have hrew : (S.card : ℤ) + r - 1 = r + (S.card : ℤ) - 1 := by ring
      rw [hrew]
      exact if_congr (hInv0 S hS r hbd.1 hbd.2) rfl rfl
    · -- `a = true`: `target1 true = 0` (`boxVal = -1`), `target2 true = 1` (`boxVal = 0`)
      have ht1 : boxVal (target1 true) = -1 := boxVal_0
      have ht2 : boxVal (target2 true) = 0 := boxVal_1
      rw [ht1, ht2, mul_neg, mul_one, mul_zero, zero_add]
      have hrew : -(S.card : ℤ) + r = r - (S.card : ℤ) := by ring
      rw [hrew]
      exact if_congr (hInv1 S hS r hbd.1 hbd.2) rfl rfl
  have hT_eval : ∀ (W : (Fin k → Fin 3) → ℝ),
      ∑ b : Fin k → Fin 3, (∏ i : Fin k, if b i = (1 : Fin 3) then (1 : ℝ) else 0) * W b =
      W (fun _ => 1) := by
    intro W
    rw [Finset.sum_eq_single (fun _ => (1 : Fin 3))]
    · simp
    · intro b _ hne
      have hex : ∃ i : Fin k, b i ≠ 1 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (if b i₀ = (1 : Fin 3) then (1 : ℝ) else 0) = 0 := by simp [hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT : signedT p₁ B₁ W₁ ≠ signedT p₂ B₂ W₂ := by
    unfold signedT
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [p₁, p₂, B₁, B₂, target1, target2, Bool.false_eq_true, ite_true, ite_false,
      zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero]
    rw [hT_eval W₁, hT_eval W₂]
    dsimp only [W₁, W₂]
    have hsum0 : ∑ _i : Fin k, boxVal (1 : Fin 3) = 0 := by simp [boxVal_1]
    rw [hsum0, zero_sub]
    simp only [hP0, hPm1, ite_true, ite_false]
    norm_num
  exact signed_twin_to_positive_diamond hk ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX hT

end BoxShiftEngine

/-! ### Part 2: Headline Non-Identifiability Corollaries (`k = 2` Sharpness, `2k + 2 ≤ 3m`, `k = 8 {1,6,8}`, Modular) -/

section BoxShiftCorollaries

/-- **All-`k` `{singletons, univ}` Non-Identifiability (`diamond_singletons_univ_not_PGIdentifiable`):**
For EVERY `k ≥ 1`, `diamondGraph k` with `K`, all singletons `{i}`, and `X_{univ}` fails to
identify `P(E)` over strictly positive finite models (proved via `P(s) := 0 ≤ s`). -/
theorem diamond_singletons_univ_not_PGIdentifiable (k : ℕ) (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    (hℱ : ∀ S ∈ ℱ, S.card = 1 ∨ S.card = k) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  refine boxShift_not_PGIdentifiable hk ℱ (fun s => 0 ≤ s) (by omega) (by omega) ?_ ?_
  · intro S hS r hlo hhi
    rcases hℱ S hS with h1 | hkS
    · rw [h1]; simp
    · have hr0 : r = 0 := by rw [hkS, Nat.sub_self] at hlo hhi; omega
      rw [hr0, hkS]; constructor <;> intro _ <;> omega
  · intro S hS r hlo hhi
    rcases hℱ S hS with h1 | hkS
    · rw [h1]; simp
    · have hr0 : r = 0 := by rw [hkS, Nat.sub_self] at hlo hhi; omega
      rw [hr0, hkS]; constructor <;> intro h <;> omega

/-- **Sharpness of `k ≥ 3` in `diamond_dichotomy_disjoint_pair` (`diamond2_full_not_PGIdentifiable`):**
At `k = 2`, the FULL non-empty premise family `ℱ = {{0}, {1}, {0, 1}}` (all non-empty subsets of
`Fin 2`) fails to identify `P(E)` over strictly positive finite models, proving `3 ≤ |S₁| + |S₂|`
in `diamond_dichotomy_disjoint_pair` is literally sharp! -/
theorem diamond2_full_not_PGIdentifiable :
    let ℱ : Finset (Finset (Fin 2)) :=
      (Finset.univ : Finset (Finset (Fin 2))).filter (fun S => S.Nonempty)
    ¬ PGIdentifiable (diamondGraph 2) (diamondPremises 2 ℱ) {vE 2} ∅ := by
  intro ℱ
  refine diamond_singletons_univ_not_PGIdentifiable 2 (by omega) ℱ ?_
  intro S hS
  have hne : 1 ≤ S.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp hS).2
  have hle : S.card ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  omega

/-- **Large-`m` Overlapping-Subset Non-Identifiability (`diamond_large_m_univ_not_PGIdentifiable`):**
For EVERY `k ≥ 2` and `m : ℕ` with `m < k` and `2 * k + 2 ≤ 3 * m`, on `diamondGraph k`,
the premise family containing `K`, ALL singletons, ALL `m`-sets, AND `X_{univ}` fails to
identify `P(E)` — even when `Nat.Coprime (m - 1) (k - 1)`!
Proved via the exact 5-element BoxShift invariant `{-d, 0, k - m, d, k - 1}` (`d = m - 1`). -/
theorem diamond_large_m_univ_not_PGIdentifiable (k m : ℕ) (hm_lt : m < k)
    (h3m : 2 * k + 2 ≤ 3 * m)
    (ℱ : Finset (Finset (Fin k)))
    (hℱ : ∀ S ∈ ℱ, S.card = 1 ∨ S.card = m ∨ S.card = k) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  have hk1 : 1 ≤ k := by omega
  let d : ℤ := (m : ℤ) - 1
  let r0 : ℤ := (k : ℤ) - (m : ℤ)
  let P : ℤ → Prop := fun s => s = -d ∨ s = 0 ∨ s = r0 ∨ s = d ∨ s = (k : ℤ) - 1
  have hd_gt : 2 * r0 < d := by dsimp only [d, r0]; omega
  have hr0_pos : 1 ≤ r0 := by dsimp only [r0]; omega
  refine boxShift_not_PGIdentifiable hk1 ℱ P (Or.inr (Or.inl rfl)) ?_ ?_ ?_
  · dsimp only [P, d, r0]; omega
  · intro S hS r hlo hhi
    rcases hℱ S hS with h1 | hmS | hkS
    · rw [h1]; simp
    · rw [hmS] at hlo hhi ⊢
      have hlo' : -r0 ≤ r := by dsimp only [r0]; omega
      have hhi' : r ≤ r0 := by dsimp only [r0]; omega
      dsimp only [P, d, r0] at hlo' hhi' ⊢
      constructor <;> intro h <;> omega
    · rw [hkS] at hlo hhi ⊢
      have hr : r = 0 := by omega
      rw [hr]; dsimp only [P, d, r0]; constructor <;> intro _ <;> omega
  · intro S hS r hlo hhi
    rcases hℱ S hS with h1 | hmS | hkS
    · rw [h1]; simp
    · rw [hmS] at hlo hhi ⊢
      have hlo' : -r0 ≤ r := by dsimp only [r0]; omega
      have hhi' : r ≤ r0 := by dsimp only [r0]; omega
      dsimp only [P, d, r0] at hlo' hhi' ⊢
      constructor <;> intro h <;> omega
    · rw [hkS] at hlo hhi ⊢
      have hr : r = 0 := by omega
      rw [hr]; dsimp only [P, d, r0]; constructor <;> intro h <;> omega

/-- **`k = 5, {1, 4, 5}` Non-Identifiability (`diamond5_145_not_PGIdentifiable`):**
On `diamondGraph 5`, `K` + ALL singletons + ALL 4-sets + `univ` is strictly non-identifiable! -/
theorem diamond5_145_not_PGIdentifiable :
    let ℱ : Finset (Finset (Fin 5)) :=
      (Finset.univ : Finset (Finset (Fin 5))).filter
        (fun S => S.card = 1 ∨ S.card = 4 ∨ S.card = 5)
    ¬ PGIdentifiable (diamondGraph 5) (diamondPremises 5 ℱ) {vE 5} ∅ := by
  intro ℱ
  exact diamond_large_m_univ_not_PGIdentifiable 5 4 (by omega) (by omega) ℱ
    (fun S hS => (Finset.mem_filter.mp hS).2)

/-- **Resolution of the Headline `k = 8, {1, 6, 8}` Mystery Case (`diamond8_168_not_PGIdentifiable`):**
On `diamondGraph 8`, `K` + ALL singletons + ALL 6-sets + `univ` (and hence in particular
`{singletons, {0..5}, {0..7}}`) is **STRICTLY NON-IDENTIFIABLE** over strictly positive finite models! -/
theorem diamond8_168_not_PGIdentifiable :
    let ℱ : Finset (Finset (Fin 8)) :=
      (Finset.univ : Finset (Finset (Fin 8))).filter
        (fun S => S.card = 1 ∨ S.card = 6 ∨ S.card = 8)
    ¬ PGIdentifiable (diamondGraph 8) (diamondPremises 8 ℱ) {vE 8} ∅ := by
  intro ℱ
  exact diamond_large_m_univ_not_PGIdentifiable 8 6 (by omega) (by omega) ℱ
    (fun S hS => (Finset.mem_filter.mp hS).2)

/-- **Modular `BoxShift` Non-Identifiability with `univ` (`diamond_mod_univ_not_PGIdentifiable`):**
For EVERY `k ≥ 1` and `d ≥ 2` such that `¬ (d ∣ k)` and `¬ (d ∣ (2 * k - 1))`,
`diamondPremises k ℱ` fails to identify `P(E)` whenever every `S ∈ ℱ` satisfies either
`S.card % d = 1 % d` or `S.card = k` (`univ`)! -/
theorem diamond_mod_univ_not_PGIdentifiable (k d : ℕ) (hk : 1 ≤ k) (hd2 : 2 ≤ d)
    (hnd1 : ¬ (d ∣ k)) (hnd2 : ¬ (d ∣ (2 * k - 1)))
    (ℱ : Finset (Finset (Fin k)))
    (hℱ : ∀ S ∈ ℱ, S.card % d = 1 % d ∨ S.card = k) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  have : NeZero d := ⟨by omega⟩
  let P : ℤ → Prop := fun s => (s : ZMod d) = 0 ∨ (s : ZMod d) = ((k : ℤ) - 1 : ZMod d)
  have hcast_dvd : ∀ n : ℕ, ((n : ℤ) : ZMod d) = 0 ↔ d ∣ n := fun n => by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
  have hm1_ne0 : ((-1 : ℤ) : ZMod d) ≠ 0 := by
    intro h
    have h1 : ((1 : ℤ) : ZMod d) = 0 := by
      have := congrArg Neg.neg h; simpa using this
    have hdvd : d ∣ 1 := (hcast_dvd 1).mp h1
    have hle : d ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hk_ne0 : ((k : ℤ) : ZMod d) ≠ 0 := fun h => hnd1 ((hcast_dvd k).mp h)
  have h2k1_ne0 : (((2 * k - 1 : ℕ) : ℤ) : ZMod d) ≠ 0 :=
    fun h => hnd2 ((hcast_dvd (2 * k - 1)).mp h)
  have hPm1 : ¬ P (-1) := by
    rintro (h0 | hk1)
    · exact hm1_ne0 h0
    · apply hk_ne0
      have hsub : ((k : ℤ) : ZMod d) = (((k : ℤ) - 1 : ZMod d) + 1) := by ring
      rw [hsub, ← hk1]; push_cast; ring
  have hmod_cast : ∀ n : ℕ, n % d = 1 % d → ((n : ℤ) - 1 : ZMod d) = 0 := by
    intro n hn
    have h1 : (n : ZMod d) = (1 : ZMod d) := by
      rw [← ZMod.natCast_mod n d, hn, ZMod.natCast_mod, Nat.cast_one]
    have : ((n : ℤ) - 1 : ZMod d) = (n : ZMod d) - (1 : ZMod d) := by push_cast; rfl
    rw [this, h1, sub_self]
  refine boxShift_not_PGIdentifiable hk ℱ P (Or.inl (by simp)) hPm1 ?_ ?_
  · intro S hS r hlo hhi
    rcases hℱ S hS with hmod | hkS
    · have h0 : ((S.card : ℤ) - 1 : ZMod d) = 0 := hmod_cast S.card hmod
      have heq : ((r + (S.card : ℤ) - 1 : ℤ) : ZMod d) = (r : ZMod d) := by
        have h1 : ((r + (S.card : ℤ) - 1 : ℤ) : ZMod d) =
            (r : ZMod d) + ((S.card : ℤ) - 1 : ZMod d) := by push_cast; ring
        rw [h1, h0, add_zero]
      dsimp only [P]; rw [heq]
    · have hr0 : r = 0 := by rw [hkS, Nat.sub_self] at hlo hhi; omega
      rw [hr0, hkS]; dsimp only [P]
      constructor
      · intro _; exact Or.inr (by push_cast; ring)
      · intro _; exact Or.inl (by simp)
  · intro S hS r hlo hhi
    rcases hℱ S hS with hmod | hkS
    · have h0 : ((S.card : ℤ) - 1 : ZMod d) = 0 := hmod_cast S.card hmod
      have heq : ((r - (S.card : ℤ) : ℤ) : ZMod d) = ((r - 1 : ℤ) : ZMod d) := by
        have h1 : ((r - (S.card : ℤ) : ℤ) : ZMod d) =
            ((r - 1 : ℤ) : ZMod d) - ((S.card : ℤ) - 1 : ZMod d) := by push_cast; ring
        rw [h1, h0, sub_zero]
      dsimp only [P]; rw [heq]
    · have hr0 : r = 0 := by rw [hkS, Nat.sub_self] at hlo hhi; omega
      rw [hr0, hkS]
      have hnegk : ¬ P (-(k : ℤ)) := by
        rintro (h0 | hk1)
        · apply hk_ne0
          have := congrArg Neg.neg h0; simpa using this
        · apply h2k1_ne0
          have h2k : (((2 * k - 1 : ℕ) : ℤ) : ZMod d) = ((k : ℤ) - 1 : ZMod d) - (-(k : ℤ) : ZMod d) := by
            have hnat : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
            rw [hnat]; push_cast; ring
          rw [h2k, ← hk1, Int.cast_neg, sub_self]
      have h0sub1 : (0 : ℤ) - (k : ℤ) = -(k : ℤ) := zero_sub _
      have h0m1 : (0 : ℤ) - 1 = -1 := zero_sub _
      rw [h0sub1, h0m1]
      exact iff_of_false hnegk hPm1

end BoxShiftCorollaries

/-! ### Part 3: Level-6 Positive Rule — Linear-Factorization Swap-and-Projection (`TensorFactorSwapProj` / `LFS`) -/

section LinearFactorizationSwap

private lemma splitPi_symm_apply {k : ℕ} {I : Fin k → Type} (S : Finset (Fin k))
    (bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i) :
    (splitPi (I := I) S).symm (bS, bR) = mergeSub (I := I) S bS bR := rfl

/-- **Linear Factorization Lemma (`linearFactor_exists`):**
Given ANY real functions `B₁, B₂ : I_A → X → ℝ` and `W₁, W₂ : X → Y → ℝ` satisfying the
contraction identity `∀ a y, ∑ x, B₁ a x * W₁ x y = ∑ x, B₂ a x * W₂ x y` (ZERO rank or
positivity assumptions!), there exists a matrix `M : X → X → ℝ` rewriting `B₂ a` in terms of
`B₁ a` against `W₂` uniformly over all `(a, y)`:
`∀ a y, ∑ x, B₂ a x * W₂ x y = ∑ x', B₁ a x' * (∑ x, M x x' * W₂ x y)`. -/
theorem linearFactor_exists
    {I_A X Y : Type} [Fintype I_A] [DecidableEq I_A] [Fintype X] [DecidableEq X]
    (B₁ B₂ : I_A → X → ℝ) (W₁ W₂ : X → Y → ℝ)
    (hX : ∀ a y, ∑ x : X, B₁ a x * W₁ x y = ∑ x : X, B₂ a x * W₂ x y) :
    ∃ M : X → X → ℝ, ∀ a y,
      ∑ x : X, B₂ a x * W₂ x y = ∑ x' : X, B₁ a x' * (∑ x : X, M x x' * W₂ x y) := by
  let B₁_lin : (I_A → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun c x => ∑ a : I_A, c a * B₁ a x
      map_add' := fun c₁ c₂ => by
        funext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring }
  let B₂_lin : (I_A → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun c x => ∑ a : I_A, c a * B₂ a x
      map_add' := fun c₁ c₂ => by
        funext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring }
  let K := LinearMap.ker B₁_lin
  obtain ⟨K', hKcompl⟩ := Submodule.exists_isCompl K
  let R := LinearMap.range B₁_lin
  obtain ⟨R', hRcompl⟩ := Submodule.exists_isCompl R
  let πR : (X → ℝ) →ₗ[ℝ] R := Submodule.projectionOnto R R' hRcompl
  let f : K' →ₗ[ℝ] R := B₁_lin.rangeRestrict.comp K'.subtype
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hv
    have hsub : B₁_lin (v₁.val - v₂.val) = 0 := by
      rw [map_sub]
      have h1 : B₁_lin v₁.val = B₁_lin v₂.val := congrArg Subtype.val hv
      exact sub_eq_zero.mpr h1
    have hmemK : v₁.val - v₂.val ∈ K := hsub
    have hmemK' : v₁.val - v₂.val ∈ K' := K'.sub_mem v₁.2 v₂.2
    have hbot : v₁.val - v₂.val ∈ K ⊓ K' := ⟨hmemK, hmemK'⟩
    rw [hKcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext (sub_eq_zero.mp hbot)
  have hf_surj : Function.Surjective f := by
    intro r
    rcases r.2 with ⟨c, hc⟩
    have hmem : c ∈ K ⊔ K' := by rw [hKcompl.sup_eq_top]; trivial
    obtain ⟨k, hkK, k', hkK', hsum⟩ := Submodule.mem_sup.mp hmem
    refine ⟨⟨k', hkK'⟩, Subtype.ext ?_⟩
    change B₁_lin k' = r.val
    have hk0 : B₁_lin k = 0 := hkK
    have h1 : B₁_lin k + B₁_lin k' = B₁_lin c := by rw [← map_add, hsum]
    rw [hk0, zero_add] at h1
    rw [h1, hc]
  let e : K' ≃ₗ[ℝ] R := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let Q : (X → ℝ) →ₗ[ℝ] (X → ℝ) := B₂_lin.comp (K'.subtype.comp (e.symm.toLinearMap.comp πR))
  let M : X → X → ℝ := fun x x' => Q (Pi.single x' (1 : ℝ)) x
  have hQ_eval : ∀ (u : X → ℝ) (x : X), Q u x = ∑ x' : X, M x x' * u x' := by
    intro u x
    have hu : u = ∑ x' : X, u x' • Pi.single x' (1 : ℝ) := by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    conv_lhs => rw [hu]
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro x' _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨M, fun a y => ?_⟩
  let c₀ : I_A → ℝ := Pi.single a (1 : ℝ)
  have hB1c₀ : B₁_lin c₀ = B₁ a := by
    funext x
    simp only [B₁_lin, LinearMap.coe_mk, AddHom.coe_mk, c₀, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hB2c₀ : B₂_lin c₀ = B₂ a := by
    funext x
    simp only [B₂_lin, LinearMap.coe_mk, AddHom.coe_mk, c₀, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmemR : B₁ a ∈ R := ⟨c₀, hB1c₀⟩
  let v : K' := e.symm ⟨B₁ a, hmemR⟩
  have hv_eq : B₁_lin v.val = B₁ a := by
    have h1 : f v = ⟨B₁ a, hmemR⟩ := e.apply_symm_apply ⟨B₁ a, hmemR⟩
    exact congrArg Subtype.val h1
  have hQ_B1 : Q (B₁ a) = B₂_lin v.val := by
    change B₂_lin (e.symm (πR (B₁ a))).val = B₂_lin v.val
    have hπ : πR (B₁ a) = ⟨B₁ a, hmemR⟩ := Submodule.projectionOnto_apply_left hRcompl ⟨B₁ a, hmemR⟩
    rw [hπ]
  have hker_phi : ∀ c : I_A → ℝ, B₁_lin c = 0 → ∑ x : X, B₂_lin c x * W₂ x y = 0 := by
    intro c hc
    calc ∑ x : X, B₂_lin c x * W₂ x y
        = ∑ x : X, ∑ a' : I_A, c a' * B₂ a' x * W₂ x y := by
            apply Finset.sum_congr rfl; intro x _
            dsimp only [B₂_lin, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_mul]
      _ = ∑ a' : I_A, c a' * (∑ x : X, B₂ a' x * W₂ x y) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a' _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ a' : I_A, c a' * (∑ x : X, B₁ a' x * W₁ x y) := by
            apply Finset.sum_congr rfl; intro a' _; rw [hX a' y]
      _ = ∑ a' : I_A, ∑ x : X, c a' * B₁ a' x * W₁ x y := by
            apply Finset.sum_congr rfl; intro a' _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ x : X, B₁_lin c x * W₁ x y := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
            dsimp only [B₁_lin, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_mul]
      _ = 0 := by simp [hc]
  have hdiff_ker : B₁_lin (v.val - c₀) = 0 := by rw [map_sub, hv_eq, hB1c₀, sub_self]
  have hsum_eq : ∑ x : X, B₂ a x * W₂ x y = ∑ x : X, Q (B₁ a) x * W₂ x y := by
    have h0 := hker_phi (v.val - c₀) hdiff_ker
    have hsub : ∑ x : X, B₂_lin (v.val - c₀) x * W₂ x y =
        (∑ x : X, Q (B₁ a) x * W₂ x y) - (∑ x : X, B₂ a x * W₂ x y) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [map_sub, Pi.sub_apply, hQ_B1, hB2c₀]; ring
    linarith
  rw [hsum_eq]
  calc ∑ x : X, Q (B₁ a) x * W₂ x y
      = ∑ x : X, (∑ x' : X, M x x' * B₁ a x') * W₂ x y := by
          apply Finset.sum_congr rfl; intro x _; rw [hQ_eval (B₁ a) x]
    _ = ∑ x' : X, B₁ a x' * (∑ x : X, M x x' * W₂ x y) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _; ring

/-- Inductive annihilation of any residual `r` orthogonal to `K` under a pairwise-disjoint family
`Ps` of linearly factorable branch subsets outside `J`. -/
private lemma disjoint_premise_factor_zero
    {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (J : Finset (Fin k))
    (p₁ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (r : I_A → (∀ i : J, I i) → ℝ)
    (hzero : ∀ (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
      ∑ a : I_A, p₁ a * r a bJ *
        (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) = 0)
    (Ps : Finset (Finset (Fin k))) :
    (Ps : Set (Finset (Fin k))).PairwiseDisjoint id →
    (∀ S ∈ Ps, Disjoint S J) →
    ∀ (W : (∀ i : Fin k, I i) → ℝ),
    (∀ S ∈ Ps,
      ∃ M : (∀ i : S, I i) → (∀ i : S, I i) → ℝ,
        ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
          ∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W (mergeSub (I := I) S bS bR) =
          ∑ bS' : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS' i)) *
            (∑ bS : (∀ i : S, I i), M bS bS' * W (mergeSub (I := I) S bS bR))) →
    ∑ a : I_A, p₁ a *
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
        r a bJ *
        (∏ i : (Finset.univ \ J : Finset (Fin k)),
          (if i.val ∈ Ps.biUnion id then B₂ i.val else B₁ i.val) a (bR i)) *
        W (mergeSub (I := I) J bJ bR) = 0 := by
  induction Ps using Finset.induction_on with
  | empty =>
    intro _ _ W _
    have hrew : ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
        (∏ i : (Finset.univ \ J : Finset (Fin k)),
          (if i.val ∈ (∅ : Finset (Finset (Fin k))).biUnion id then B₂ i.val else B₁ i.val) a (bR i)) =
        ∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i) := fun a bR =>
      Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    have hswap :
        (∑ a : I_A, p₁ a * ∑ bJ : (∀ i : J, I i),
          ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
            r a bJ * (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) *
              W (mergeSub (I := I) J bJ bR)) =
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          (∑ a : I_A, p₁ a * r a bJ *
            (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i))) *
          W (mergeSub (I := I) J bJ bR) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro bJ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro bR _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [hswap]
    apply Finset.sum_eq_zero; intro bJ _
    apply Finset.sum_eq_zero; intro bR _
    rw [hzero bJ bR, zero_mul]
  | @insert S Ps' hS_nmem ih =>
    intro hdisj hJ W hFact
    obtain ⟨MS, hMS⟩ := hFact S (Finset.mem_insert_self S Ps')
    have hSJ : Disjoint S J := hJ S (Finset.mem_insert_self S Ps')
    have hS_disj_Ps' : ∀ S' ∈ Ps', Disjoint S S' := fun S' hS' =>
      hdisj (Finset.mem_insert_self S Ps') (Finset.mem_insert_of_mem hS')
        (fun h => hS_nmem (h ▸ hS'))
    have hdisj' : (Ps' : Set (Finset (Fin k))).PairwiseDisjoint id :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert S Ps'))
    have hJ' : ∀ S' ∈ Ps', Disjoint S' J := fun S' hS' => hJ S' (Finset.mem_insert_of_mem hS')
    have hS_disj_U : Disjoint S (Ps'.biUnion id) :=
      Finset.disjoint_left.mpr fun x hxS hxU => by
        rcases Finset.mem_biUnion.mp hxU with ⟨S', hS', hxS'⟩
        exact Finset.disjoint_left.mp (hS_disj_Ps' S' hS') hxS hxS'
    let W' : (∀ i : Fin k, I i) → ℝ := fun b =>
      ∑ bS : (∀ i : S, I i), MS bS (fun i => b i.val) *
        W (mergeSub (I := I) S bS (fun j => b j.val))
    -- Step A: Rewrite the outer sum from `(insert S Ps', W)` to `(Ps', W')`.
    have hstep : ∀ a : I_A,
        (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          r a bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ (insert S Ps').biUnion id then B₂ i.val else B₁ i.val) a (bR i)) *
          W (mergeSub (I := I) J bJ bR)) =
        (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          r a bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ Ps'.biUnion id then B₂ i.val else B₁ i.val) a (bR i)) *
          W' (mergeSub (I := I) J bJ bR)) := by
      intro a
      -- Rewrite both sides as sums over full `b : ∀ i : Fin k, I i`, then split along `S`.
      have htoFull : ∀ (Mset : Finset (Fin k)) (Wt : (∀ i : Fin k, I i) → ℝ),
          (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
            r a bJ *
            (∏ i : (Finset.univ \ J : Finset (Fin k)),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (bR i)) *
            Wt (mergeSub (I := I) J bJ bR)) =
          ∑ b : (∀ i : Fin k, I i),
            r a (fun i => b i.val) *
            (∏ i : (Finset.univ \ J : Finset (Fin k)),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (b i.val)) *
            Wt b := by
        intro Mset Wt
        symm
        rw [← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type]
        simp_rw [splitPi_symm_apply]
        apply Finset.sum_congr rfl; intro bJ _
        apply Finset.sum_congr rfl; intro bR _
        have h1 : (fun i : J => mergeSub (I := I) J bJ bR i.val) = bJ :=
          funext fun i => by simp [mergeSub, i.2]
        have h2 : (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (mergeSub (I := I) J bJ bR i.val)) =
            (∏ i : (Finset.univ \ J : Finset (Fin k)),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (bR i)) := by
          apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2
          simp [mergeSub, hi]
        rw [h1, h2]
      rw [htoFull ((insert S Ps').biUnion id) W, htoFull (Ps'.biUnion id) W']
      rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type_right]
      conv_rhs => rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type_right]
      simp_rw [splitPi_symm_apply]
      apply Finset.sum_congr rfl; intro bR_S _
      have hS_sub : S ⊆ Finset.univ \ J := by
        intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hSJ hx⟩
      have hfactor : ∀ (Mset : Finset (Fin k)) (Wt : (∀ i : Fin k, I i) → ℝ)
          (hB : ∀ i ∈ S, (if i ∈ Mset then B₂ i else B₁ i) = (if S ⊆ Mset then B₂ i else B₁ i)),
          (∑ bS : (∀ i : S, I i),
            r a (fun i => mergeSub (I := I) S bS bR_S i.val) *
            (∏ i : (Finset.univ \ J : Finset (Fin k)),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (mergeSub (I := I) S bS bR_S i.val)) *
            Wt (mergeSub (I := I) S bS bR_S)) =
          r a (fun i => bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hSJ i.2⟩⟩) *
          (∏ i : ((Finset.univ \ J) \ S : Finset (Fin k)),
            (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a
              (bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩)) *
          (∑ bS : (∀ i : S, I i),
            (∏ i : S, (if S ⊆ Mset then B₂ i.val else B₁ i.val) a (bS i)) *
            Wt (mergeSub (I := I) S bS bR_S)) := by
        intro Mset Wt hB
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro bS _
        have hr_eq : (fun i : J => mergeSub (I := I) S bS bR_S i.val) =
            (fun i : J => bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hSJ i.2⟩⟩) := by
          funext i
          have hi : i.val ∉ S := Finset.disjoint_right.mp hSJ i.2
          simp [mergeSub, hi]
        have hprod_eq :
            (∏ i : (Finset.univ \ J : Finset (Fin k)),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (mergeSub (I := I) S bS bR_S i.val)) =
            (∏ i : ((Finset.univ \ J) \ S : Finset (Fin k)),
              (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a
                (bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩)) *
            (∏ i : S, (if S ⊆ Mset then B₂ i.val else B₁ i.val) a (bS i)) := by
          have hL :
              (∏ i : (Finset.univ \ J : Finset (Fin k)),
                (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (mergeSub (I := I) S bS bR_S i.val)) =
              ∏ i ∈ (Finset.univ \ J : Finset (Fin k)),
                (if i ∈ Mset then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR_S i) :=
            Finset.prod_coe_sort (Finset.univ \ J)
              (fun i => (if i ∈ Mset then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR_S i))
          rw [hL, ← Finset.prod_sdiff hS_sub]
          congr 1
          · rw [← Finset.prod_coe_sort ((Finset.univ \ J) \ S)
              (fun i => (if i ∈ Mset then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR_S i))]
            apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
            simp [mergeSub, hi]
          · rw [← Finset.prod_coe_sort S
              (fun i => (if i ∈ Mset then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR_S i))]
            apply Finset.prod_congr rfl; intro i _
            rw [hB i.val i.2]; simp [mergeSub, i.2]
        rw [hr_eq, hprod_eq]; ring
      have hsub_ins : S ⊆ (insert S Ps').biUnion id := by
        intro x hx; exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_insert_self S Ps', hx⟩
      have hB_ins : ∀ i ∈ S,
          (if i ∈ (insert S Ps').biUnion id then B₂ i else B₁ i) =
          (if S ⊆ (insert S Ps').biUnion id then B₂ i else B₁ i) := fun i hi => by
        simp only [hsub_ins hi, hsub_ins, ite_true]
      have hB_rest : ∀ i ∈ S,
          (if i ∈ Ps'.biUnion id then B₂ i else B₁ i) =
          (if S ⊆ Ps'.biUnion id then B₂ i else B₁ i) := fun i hi => by
        have hni : i ∉ Ps'.biUnion id := Finset.disjoint_left.mp hS_disj_U hi
        have hns : ¬ (S ⊆ Ps'.biUnion id) := fun h => hni (h hi)
        simp only [hni, hns, ite_false]
      rw [hfactor ((insert S Ps').biUnion id) W hB_ins, hfactor (Ps'.biUnion id) W' hB_rest]
      have hprod_out :
          (∏ i : ((Finset.univ \ J) \ S : Finset (Fin k)),
            (if i.val ∈ (insert S Ps').biUnion id then B₂ i.val else B₁ i.val) a
              (bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩)) =
          (∏ i : ((Finset.univ \ J) \ S : Finset (Fin k)),
            (if i.val ∈ Ps'.biUnion id then B₂ i.val else B₁ i.val) a
              (bR_S ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩)) := by
        apply Finset.prod_congr rfl; intro i _
        have hni : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
        have hiff : i.val ∈ (insert S Ps').biUnion id ↔ i.val ∈ Ps'.biUnion id := by
          simp [Finset.biUnion_insert, hni]
        simp only [hiff]
      rw [hprod_out]
      congr 1
      by_cases hS_emp : S = ∅
      · subst hS_emp
        -- When `S = ∅`, `B₁ = B₂` on empty product `1`, and `hMS` still rewrites `W` to `W'`!
        have h1 : (∑ bS : (∀ i : (∅ : Finset (Fin k)), I i),
            (∏ i : (∅ : Finset (Fin k)), (if (∅ : Finset (Fin k)) ⊆ (insert ∅ Ps').biUnion id then B₂ i.val else B₁ i.val) a (bS i)) *
            W (mergeSub (I := I) ∅ bS bR_S)) =
            ∑ bS : (∀ i : (∅ : Finset (Fin k)), I i), (∏ i : (∅ : Finset (Fin k)), B₂ i.val a (bS i)) *
            W (mergeSub (I := I) ∅ bS bR_S) := by
          apply Finset.sum_congr rfl; intro bS _; simp
        have h2 : (∑ bS' : (∀ i : (∅ : Finset (Fin k)), I i),
            (∏ i : (∅ : Finset (Fin k)), (if (∅ : Finset (Fin k)) ⊆ Ps'.biUnion id then B₂ i.val else B₁ i.val) a (bS' i)) *
            W' (mergeSub (I := I) ∅ bS' bR_S)) =
            ∑ bS' : (∀ i : (∅ : Finset (Fin k)), I i), (∏ i : (∅ : Finset (Fin k)), B₁ i.val a (bS' i)) *
            (∑ bS : (∀ i : (∅ : Finset (Fin k)), I i), MS bS bS' * W (mergeSub (I := I) ∅ bS bR_S)) := by
          apply Finset.sum_congr rfl; intro bS' _
          simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, W']
          apply Finset.sum_congr rfl; intro bS _
          have hb1 : (fun i : (∅ : Finset (Fin k)) => mergeSub (I := I) ∅ bS' bR_S i.val) = bS' :=
            funext fun i => False.elim (Finset.notMem_empty i.val i.2)
          have hb2 : (fun j : (Finset.univ \ (∅ : Finset (Fin k)) : Finset (Fin k)) =>
              mergeSub (I := I) ∅ bS' bR_S j.val) = bR_S :=
            funext fun j => by simp [mergeSub]
          rw [hb1, hb2]
        rw [h1, h2]; exact hMS a bR_S
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_emp
        have hns : ¬ (S ⊆ Ps'.biUnion id) := by
          obtain ⟨x, hx⟩ := hS_ne
          exact fun h => Finset.disjoint_left.mp hS_disj_U hx (h hx)
        simp only [hsub_ins, hns, ite_true, ite_false]
        rw [hMS a bR_S]
        apply Finset.sum_congr rfl; intro bS' _
        congr 1
        dsimp only [W']
        apply Finset.sum_congr rfl; intro bS _
        have hb1 : (fun i : S => mergeSub (I := I) S bS' bR_S i.val) = bS' :=
          funext fun i => by simp [mergeSub, i.2]
        have hb2 : (fun j : (Finset.univ \ S : Finset (Fin k)) =>
            mergeSub (I := I) S bS' bR_S j.val) = bR_S :=
          funext fun j => by
            have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2
            simp [mergeSub, hj]
        rw [hb1, hb2]
    -- Step B: Verify `hFact` transfers to `W'` for all `S' ∈ Ps'` (since `Disjoint S S'`).
    have hFact' : ∀ S' ∈ Ps',
        ∃ M' : (∀ i : S', I i) → (∀ i : S', I i) → ℝ,
          ∀ (a : I_A) (bR' : ∀ i : (Finset.univ \ S' : Finset (Fin k)), I i),
            ∑ bS' : (∀ i : S', I i), (∏ i : S', B₂ i.val a (bS' i)) * W' (mergeSub (I := I) S' bS' bR') =
            ∑ bS'1 : (∀ i : S', I i), (∏ i : S', B₁ i.val a (bS'1 i)) *
              (∑ bS' : (∀ i : S', I i), M' bS' bS'1 * W' (mergeSub (I := I) S' bS' bR')) := by
      intro S' hS'
      obtain ⟨M', hM'⟩ := hFact S' (Finset.mem_insert_of_mem hS')
      have hSS' : Disjoint S S' := hS_disj_Ps' S' hS'
      refine ⟨M', fun a bR' => ?_⟩
      let bS_of_bR' : ∀ i : S, I i := fun i =>
        bR' ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hSS' i.2⟩⟩
      let bR'_mod : (∀ i : S, I i) → (∀ j : (Finset.univ \ S' : Finset (Fin k)), I j) :=
        fun bS j => if hjS : j.val ∈ S then bS ⟨j.val, hjS⟩ else bR' j
      have hcomm_merge : ∀ (bS : ∀ i : S, I i) (bS' : ∀ i : S', I i),
          mergeSub (I := I) S bS (fun j => mergeSub (I := I) S' bS' bR' j.val) =
          mergeSub (I := I) S' bS' (bR'_mod bS) := by
        intro bS bS'; funext i
        by_cases hiS : i ∈ S
        · have hiS' : i ∉ S' := Finset.disjoint_left.mp hSS' hiS
          simp [mergeSub, hiS, hiS', bR'_mod]
        · by_cases hiS' : i ∈ S'
          · simp [mergeSub, hiS, hiS']
          · simp [mergeSub, hiS, hiS', bR'_mod]
      have harg_S : ∀ bS' : (∀ i : S', I i),
          (fun i : S => mergeSub (I := I) S' bS' bR' i.val) = bS_of_bR' := by
        intro bS'; funext i
        have hiS' : i.val ∉ S' := Finset.disjoint_left.mp hSS' i.2
        simp [mergeSub, hiS', bS_of_bR']
      calc ∑ bS' : (∀ i : S', I i), (∏ i : S', B₂ i.val a (bS' i)) * W' (mergeSub (I := I) S' bS' bR')
          = ∑ bS' : (∀ i : S', I i), ∑ bS : (∀ i : S, I i),
              MS bS bS_of_bR' * ((∏ i : S', B₂ i.val a (bS' i)) *
                W (mergeSub (I := I) S' bS' (bR'_mod bS))) := by
              apply Finset.sum_congr rfl; intro bS' _
              dsimp only [W']
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bS _
              rw [harg_S bS', hcomm_merge bS bS']; ring
        _ = ∑ bS : (∀ i : S, I i), MS bS bS_of_bR' *
              (∑ bS' : (∀ i : S', I i), (∏ i : S', B₂ i.val a (bS' i)) *
                W (mergeSub (I := I) S' bS' (bR'_mod bS))) := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro bS _; rw [Finset.mul_sum]
        _ = ∑ bS : (∀ i : S, I i), MS bS bS_of_bR' *
              (∑ bS'1 : (∀ i : S', I i), (∏ i : S', B₁ i.val a (bS'1 i)) *
                (∑ bS' : (∀ i : S', I i), M' bS' bS'1 *
                  W (mergeSub (I := I) S' bS' (bR'_mod bS)))) := by
              apply Finset.sum_congr rfl; intro bS _; rw [hM' a (bR'_mod bS)]
        _ = ∑ bS'1 : (∀ i : S', I i), (∏ i : S', B₁ i.val a (bS'1 i)) *
              (∑ bS' : (∀ i : S', I i), M' bS' bS'1 * W' (mergeSub (I := I) S' bS' bR')) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro bS'1 _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro bS' _
              dsimp only [W']
              simp_rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro bS _
              rw [harg_S bS', hcomm_merge bS bS']; ring
    simp_rw [hstep]
    exact ih hdisj' hJ' W' hFact'

/-- **Level-6 Linear-Factorization Swap-and-Projection Theorem (`tensorFactorSwapProj_eq`):**
Over ANY finite `k`, ANY finite types `I_A` and `I : Fin k → Type`, and ANY real functions
(ZERO positivity, ZERO rank, ZERO invertibility assumptions!), if `J ⊆ Fin k` and a pairwise-disjoint
collection `Ps` of premises in `ℱ` (all disjoint from `J`, with union `M := Ps.biUnion id`) satisfy:
1. `(hDiag)` a diagonal `FullSwapStep ℱ` path from `(fun _ => false, false)` to `(· ∈ M, true)`, and
2. `(hSplit)` an off-diagonal `SwapStep J ℱ` path from `(· ∈ M ∪ J, true)` to `(· ∈ J, true)`,
then the signed contractions agree: `signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂`! -/
theorem tensorFactorSwapProj_eq
    {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (J : Finset (Fin k)) (ℱ : Finset (Finset (Fin k)))
    (Ps : Finset (Finset (Fin k)))
    (hPs_mem : ∀ S ∈ Ps, S ∈ ℱ)
    (hPs_disj : (Ps : Set (Finset (Fin k))).PairwiseDisjoint id)
    (hPs_J : ∀ S ∈ Ps, Disjoint S J)
    (p₁ p₂ : I_A → ℝ)
    (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (hDiag : Relation.ReflTransGen (FullSwapStep ℱ)
      (fun _ => false, false) (fun i => decide (i ∈ Ps.biUnion id), true))
    (hSplit : Relation.ReflTransGen (SwapStep J ℱ)
      (fun i => decide (i ∈ Ps.biUnion id ∪ J), true) (fun i => decide (i ∈ J), true)) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ := by
  let M : Finset (Fin k) := Ps.biUnion id
  -- Step 1: Diagonal `FullSwapStep ℱ` invariance at fixed `a`.
  let evalDiag : I_A → ((Fin k → Bool) × Bool) → ℝ := fun a st =>
    ∑ b : (∀ i : Fin k, I i),
      (∏ i : Fin k, (if st.1 i then B₂ i else B₁ i) a (b i)) *
      (if st.2 then W₂ b else W₁ b)
  have hdiag_step : ∀ (a : I_A) {st₁ st₂}, FullSwapStep ℱ st₁ st₂ →
      evalDiag a st₁ = evalDiag a st₂ := by
    intro a st₁ st₂ ⟨S, hS, hmatch, hw2, hs2⟩
    have hsplit : ∀ st : (Fin k → Bool) × Bool,
        evalDiag a st =
        ∑ bR : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
          (∏ i : (Finset.univ \ S : Finset (Fin k)),
            (if st.1 i.val then B₂ i.val else B₁ i.val) a (bR i)) *
          (∑ bS : (∀ i : S, I i),
            (∏ i : S, (if st.1 i.val then B₂ i.val else B₁ i.val) a (bS i)) *
            (if st.2 then W₂ (mergeSub (I := I) S bS bR) else W₁ (mergeSub (I := I) S bS bR))) := by
      intro st; dsimp only [evalDiag]
      rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type_right]
      simp_rw [splitPi_symm_apply]
      apply Finset.sum_congr rfl; intro bR _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bS _
      have hprod :
          (∏ i : Fin k, (if st.1 i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) =
          (∏ i : (Finset.univ \ S : Finset (Fin k)),
            (if st.1 i.val then B₂ i.val else B₁ i.val) a (bR i)) *
          (∏ i : S, (if st.1 i.val then B₂ i.val else B₁ i.val) a (bS i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        congr 1
        · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
        · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
      rw [hprod, mul_assoc]
    rw [hsplit st₁, hsplit st₂]
    apply Finset.sum_congr rfl; intro bR _
    have hout :
        (∏ i : (Finset.univ \ S : Finset (Fin k)),
          (if st₁.1 i.val then B₂ i.val else B₁ i.val) a (bR i)) =
        (∏ i : (Finset.univ \ S : Finset (Fin k)),
          (if st₂.1 i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
      apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
      rw [hs2]; simp [hi]
    rw [hout]; congr 1
    have hin1 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₁.1 i.val then B₂ i.val else B₁ i.val) a (bS i)) =
        (∏ i : S, (if st₁.2 then B₂ i.val else B₁ i.val) a (bS i)) := fun bS =>
      Finset.prod_congr rfl fun i _ => by rw [hmatch i.val i.2]
    have hin2 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₂.1 i.val then B₂ i.val else B₁ i.val) a (bS i)) =
        (∏ i : S, (if !st₁.2 then B₂ i.val else B₁ i.val) a (bS i)) := fun bS =>
      Finset.prod_congr rfl fun i _ => by rw [hs2]; simp [i.2]
    simp_rw [hin1, hin2, hw2]
    cases hst : st₁.2
    · simpa [hst, signedXS] using hX S hS a bR
    · simpa [hst, signedXS] using (hX S hS a bR).symm
  have hdiag_eq : ∀ a : I_A,
      evalDiag a (fun _ => false, false) = evalDiag a (fun i => decide (i ∈ M), true) := by
    intro a
    have hgen : ∀ st, Relation.ReflTransGen (FullSwapStep ℱ) (fun _ => false, false) st →
        evalDiag a (fun _ => false, false) = evalDiag a st := by
      intro st hp; induction hp with
      | refl => rfl
      | tail _ hst ih => exact ih.trans (hdiag_step a hst)
    exact hgen _ hDiag
  -- Step 2: Off-diagonal `SwapStep J ℱ` invariance at fixed `(a, a')`.
  let evalSt : I_A → I_A → ((Fin k → Bool) × Bool) → ℝ := fun a a' st =>
    ∑ b : (∀ i : Fin k, I i),
      (∏ i : Fin k, (if st.1 i then B₂ i else B₁ i) (if i ∈ J then a' else a) (b i)) *
      (if st.2 then W₂ b else W₁ b)
  have hsplit_step : ∀ (a a' : I_A) {st₁ st₂}, SwapStep J ℱ st₁ st₂ →
      evalSt a a' st₁ = evalSt a a' st₂ := by
    intro a a' st₁ st₂ ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
    let a_use : I_A := if S ⊆ J then a' else a
    have ha_use : ∀ i ∈ S, (if i ∈ J then a' else a) = a_use := fun i hi => by
      rcases hSJ with hsub | hdisj
      · simp [a_use, hsub, hsub hi]
      · have hnot : i ∉ J := Finset.disjoint_left.mp hdisj hi
        by_cases hsub : S ⊆ J
        · exact absurd (hsub hi) hnot
        · simp [a_use, hsub, hnot]
    have hsplit : ∀ st : (Fin k → Bool) × Bool,
        evalSt a a' st =
        ∑ bR : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
          (∏ i : (Finset.univ \ S : Finset (Fin k)),
            (if st.1 i.val then B₂ i.val else B₁ i.val) (if i.val ∈ J then a' else a) (bR i)) *
          (∑ bS : (∀ i : S, I i),
            (∏ i : S, (if st.1 i.val then B₂ i.val else B₁ i.val) (if i.val ∈ J then a' else a) (bS i)) *
            (if st.2 then W₂ (mergeSub (I := I) S bS bR) else W₁ (mergeSub (I := I) S bS bR))) := by
      intro st; dsimp only [evalSt]
      rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type_right]
      simp_rw [splitPi_symm_apply]
      apply Finset.sum_congr rfl; intro bR _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bS _
      have hprod :
          (∏ i : Fin k, (if st.1 i then B₂ i else B₁ i) (if i ∈ J then a' else a)
            (mergeSub (I := I) S bS bR i)) =
          (∏ i : (Finset.univ \ S : Finset (Fin k)),
            (if st.1 i.val then B₂ i.val else B₁ i.val) (if i.val ∈ J then a' else a) (bR i)) *
          (∏ i : S,
            (if st.1 i.val then B₂ i.val else B₁ i.val) (if i.val ∈ J then a' else a) (bS i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        congr 1
        · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
        · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
      rw [hprod, mul_assoc]
    rw [hsplit st₁, hsplit st₂]
    apply Finset.sum_congr rfl; intro bR _
    have hout :
        (∏ i : (Finset.univ \ S : Finset (Fin k)),
          (if st₁.1 i.val then B₂ i.val else B₁ i.val) (if i.val ∈ J then a' else a) (bR i)) =
        (∏ i : (Finset.univ \ S : Finset (Fin k)),
          (if st₂.1 i.val then B₂ i.val else B₁ i.val) (if i.val ∈ J then a' else a) (bR i)) := by
      apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
      rw [hs2]; simp [hi]
    rw [hout]; congr 1
    have hin1 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₁.1 i.val then B₂ i.val else B₁ i.val) (if i.val ∈ J then a' else a) (bS i)) =
        (∏ i : S, (if st₁.2 then B₂ i.val else B₁ i.val) a_use (bS i)) := fun bS =>
      Finset.prod_congr rfl fun i _ => by rw [hmatch i.val i.2, ha_use i.val i.2]
    have hin2 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₂.1 i.val then B₂ i.val else B₁ i.val) (if i.val ∈ J then a' else a) (bS i)) =
        (∏ i : S, (if !st₁.2 then B₂ i.val else B₁ i.val) a_use (bS i)) := fun bS =>
      Finset.prod_congr rfl fun i _ => by rw [hs2, ha_use i.val i.2]; simp [i.2]
    simp_rw [hin1, hin2, hw2]
    cases hst : st₁.2
    · simpa [hst, signedXS] using hX S hS a_use bR
    · simpa [hst, signedXS] using (hX S hS a_use bR).symm
  have hsplit_eq : ∀ a a' : I_A,
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
        (∏ i : J, B₂ i.val a' (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset (Fin k)),
          (if i.val ∈ M then B₂ i.val else B₁ i.val) a (bR i)) *
        W₂ (mergeSub (I := I) J bJ bR) =
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
        (∏ i : J, B₂ i.val a' (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) *
        W₂ (mergeSub (I := I) J bJ bR) := by
    intro a a'
    have hgen : ∀ st, Relation.ReflTransGen (SwapStep J ℱ) (fun i => decide (i ∈ M ∪ J), true) st →
        evalSt a a' (fun i => decide (i ∈ M ∪ J), true) = evalSt a a' st := by
      intro st hp; induction hp with
      | refl => rfl
      | tail _ hst ih => exact ih.trans (hsplit_step a a' hst)
    have heq := hgen _ hSplit
    have hrew : ∀ (Mset : Finset (Fin k)),
        evalSt a a' (fun i => decide (i ∈ Mset ∪ J), true) =
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          (∏ i : J, B₂ i.val a' (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (bR i)) *
          W₂ (mergeSub (I := I) J bJ bR) := by
      intro Mset; dsimp only [evalSt]
      rw [← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type]
      simp_rw [splitPi_symm_apply]
      apply Finset.sum_congr rfl; intro bJ _
      apply Finset.sum_congr rfl; intro bR _
      have hprod :
          (∏ i : Fin k, (if decide (i ∈ Mset ∪ J) then B₂ i else B₁ i) (if i ∈ J then a' else a)
            (mergeSub (I := I) J bJ bR i)) =
          (∏ i : J, B₂ i.val a' (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ Mset then B₂ i.val else B₁ i.val) a (bR i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
        congr 1
        · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
          simp [mergeSub, i.2]
        · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2
          simp [mergeSub, hi]
      simp only [ite_true, hprod]
    have h1 := hrew M
    have h2 := hrew ∅
    simp only [Finset.empty_union, Finset.notMem_empty, ite_false] at h2
    rw [← h1, ← h2]
    exact heq
  -- Step 3: Extend `hsplit_eq` by linearity to `V := span ℝ { bJ ↦ ∏ i : J, B₂ i a' (bJ i) }`.
  let gen : I_A → (∀ i : J, I i) → ℝ := fun a' bJ => ∏ i : J, B₂ i.val a' (bJ i)
  let V : Submodule ℝ ((∀ i : J, I i) → ℝ) := Submodule.span ℝ (Set.range gen)
  have hspan : ∀ (a : I_A) (y : (∀ i : J, I i) → ℝ), y ∈ V →
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
        y bJ * (∏ i : (Finset.univ \ J : Finset (Fin k)),
          (if i.val ∈ M then B₂ i.val else B₁ i.val) a (bR i)) *
        W₂ (mergeSub (I := I) J bJ bR) =
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
        y bJ * (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) *
        W₂ (mergeSub (I := I) J bJ bR) := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a', rfl⟩
      exact hsplit_eq a a'
    | zero => simp
    | add x z _ _ ihx ihz =>
      have hl : ∀ (f : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i) → ℝ),
          (∑ bJ, ∑ bR, (x + z) bJ * f bR * W₂ (mergeSub (I := I) J bJ bR)) =
          (∑ bJ, ∑ bR, x bJ * f bR * W₂ (mergeSub (I := I) J bJ bR)) +
          (∑ bJ, ∑ bR, z bJ * f bR * W₂ (mergeSub (I := I) J bJ bR)) := fun f => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hl _, hl _, ihx, ihz]
    | smul c x _ ihx =>
      have hl : ∀ (f : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i) → ℝ),
          (∑ bJ, ∑ bR, (c • x) bJ * f bR * W₂ (mergeSub (I := I) J bJ bR)) =
          c * (∑ bJ, ∑ bR, x bJ * f bR * W₂ (mergeSub (I := I) J bJ bR)) := fun f => by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bJ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bR _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hl _, hl _, ihx]
  -- Step 4: Project `B1J a` onto `V` via `π`, annihilate remainder via `disjoint_premise_factor_zero`!
  obtain ⟨V', hcompl⟩ := Submodule.exists_isCompl V
  let π : ((∀ i : J, I i) → ℝ) →ₗ[ℝ] V := Submodule.projectionOnto V V' hcompl
  let Mπ : (∀ i : J, I i) → (∀ i : J, I i) → ℝ := fun bJ bJ' => (π (Pi.single bJ' (1 : ℝ))).val bJ
  have hπ_eval : ∀ (f : (∀ i : J, I i) → ℝ) (bJ : ∀ i : J, I i),
      (π f).val bJ = ∑ bJ', Mπ bJ bJ' * f bJ' := by
    intro f bJ
    have hf : f = ∑ bJ' : (∀ i : J, I i), f bJ' • Pi.single bJ' (1 : ℝ) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    conv_lhs => rw [hf]
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro bJ' _
    rw [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hprod_split : ∀ (B : ∀ i : Fin k, I_A → I i → ℝ) (a : I_A)
      (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
      (∏ i : Fin k, B i a (mergeSub (I := I) J bJ bR i)) =
      (∏ i : J, B i.val a (bJ i)) *
      (∏ i : (Finset.univ \ J : Finset (Fin k)), B i.val a (bR i)) := by
    intro B a bJ bR
    rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
    · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
  have hK_mem : ∀ (bR : ∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
      (fun bJ => signedK p₂ B₂ (mergeSub (I := I) J bJ bR)) ∈ V := by
    intro bR
    have heq : (fun bJ => signedK p₂ B₂ (mergeSub (I := I) J bJ bR)) =
        ∑ a : I_A, (p₂ a * ∏ i : (Finset.univ \ J : Finset (Fin k)), B₂ i.val a (bR i)) • gen a := by
      funext bJ
      simp only [signedK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen, hprod_split]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [heq]
    exact Submodule.sum_mem V fun a _ => Submodule.smul_mem V _ (Submodule.subset_span ⟨a, rfl⟩)
  let B1J : I_A → (∀ i : J, I i) → ℝ := fun a bJ => ∏ i : J, B₁ i.val a (bJ i)
  have hK_proj : ∀ (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
      signedK p₁ B₁ (mergeSub (I := I) J bJ bR) =
      ∑ a : I_A, p₁ a * (π (B1J a)).val bJ *
        (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) := by
    intro bJ bR
    have hfix : (π (fun bJ' => signedK p₂ B₂ (mergeSub (I := I) J bJ' bR))).val bJ =
        signedK p₂ B₂ (mergeSub (I := I) J bJ bR) :=
      congrArg (fun (v : V) => v.val bJ) (Submodule.projectionOnto_apply_left hcompl ⟨_, hK_mem bR⟩)
    calc signedK p₁ B₁ (mergeSub (I := I) J bJ bR)
        = signedK p₂ B₂ (mergeSub (I := I) J bJ bR) := hK (mergeSub (I := I) J bJ bR)
      _ = (π (fun bJ' => signedK p₂ B₂ (mergeSub (I := I) J bJ' bR))).val bJ := hfix.symm
      _ = ∑ bJ', Mπ bJ bJ' * signedK p₂ B₂ (mergeSub (I := I) J bJ' bR) := hπ_eval _ bJ
      _ = ∑ bJ', Mπ bJ bJ' * signedK p₁ B₁ (mergeSub (I := I) J bJ' bR) := by
            apply Finset.sum_congr rfl; intro bJ' _; rw [← hK (mergeSub (I := I) J bJ' bR)]
      _ = ∑ bJ', ∑ a : I_A, p₁ a * (Mπ bJ bJ' * B1J a bJ') *
            (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) := by
            apply Finset.sum_congr rfl; intro bJ' _
            unfold signedK; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
            rw [hprod_split]; dsimp only [B1J]; ring
      _ = ∑ a : I_A, p₁ a * (π (B1J a)).val bJ *
            (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
            rw [hπ_eval (B1J a) bJ, Finset.mul_sum, Finset.sum_mul]
  let r : I_A → (∀ i : J, I i) → ℝ := fun a bJ => B1J a bJ - (π (B1J a)).val bJ
  have hzero : ∀ (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
      ∑ a : I_A, p₁ a * r a bJ *
        (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) = 0 := by
    intro bJ bR
    have hsplit_r :
        (∑ a : I_A, p₁ a * r a bJ * (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i))) =
        signedK p₁ B₁ (mergeSub (I := I) J bJ bR) -
        (∑ a : I_A, p₁ a * (π (B1J a)).val bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i))) := by
      unfold signedK; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [hprod_split]; dsimp only [r, B1J]; ring
    rw [hsplit_r, hK_proj bJ bR, sub_self]
  have hFactW2 : ∀ S ∈ Ps,
      ∃ MS : (∀ i : S, I i) → (∀ i : S, I i) → ℝ,
        ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
          ∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR) =
          ∑ bS' : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS' i)) *
            (∑ bS : (∀ i : S, I i), MS bS bS' * W₂ (mergeSub (I := I) S bS bR)) := fun S hS =>
    linearFactor_exists
      (fun a (bS : ∀ i : S, I i) => ∏ i : S, B₁ i.val a (bS i))
      (fun a (bS : ∀ i : S, I i) => ∏ i : S, B₂ i.val a (bS i))
      (fun (bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i) =>
        W₁ (mergeSub (I := I) S bS bR))
      (fun (bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i) =>
        W₂ (mergeSub (I := I) S bS bR))
      (fun a bR => by simpa [signedXS] using hX S (hPs_mem S hS) a bR)
  have hrem_zero := disjoint_premise_factor_zero J p₁ B₁ B₂ r hzero Ps hPs_disj hPs_J W₂ hFactW2
  -- Step 5: Assemble `T₁ = T₂`!
  have hMJ_disj : Disjoint M J :=
    Finset.disjoint_left.mpr fun x hxM hxJ => by
      rcases Finset.mem_biUnion.mp hxM with ⟨S, hS, hxS⟩
      exact Finset.disjoint_left.mp (hPs_J S hS) hxS hxJ
  have hT1_rew : signedT p₁ B₁ W₁ =
      ∑ a : I_A, p₁ a *
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          B1J a bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ M then B₂ i.val else B₁ i.val) a (bR i)) *
          W₂ (mergeSub (I := I) J bJ bR) := by
    unfold signedT
    apply Finset.sum_congr rfl; intro a _
    have h1 : (∑ b : (∀ i : Fin k, I i), p₁ a * (∏ i : Fin k, B₁ i a (b i)) * W₁ b) =
        p₁ a * evalDiag a (fun _ => false, false) := by
      dsimp only [evalDiag]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; simp [mul_assoc]
    rw [h1, hdiag_eq a]
    congr 1
    dsimp only [evalDiag]
    rw [← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type]
    simp_rw [splitPi_symm_apply]
    apply Finset.sum_congr rfl; intro bJ _
    apply Finset.sum_congr rfl; intro bR _
    have hprod :
        (∏ i : Fin k, (if decide (i ∈ M) then B₂ i else B₁ i) a (mergeSub (I := I) J bJ bR i)) =
        B1J a bJ *
        (∏ i : (Finset.univ \ J : Finset (Fin k)),
          (if i.val ∈ M then B₂ i.val else B₁ i.val) a (bR i)) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
      congr 1
      · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
        have hiM : i.val ∉ M := Finset.disjoint_right.mp hMJ_disj i.2
        simp [mergeSub, i.2, hiM]
      · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
        have hiJ : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2
        simp [mergeSub, hiJ]
    simp only [ite_true, hprod]
  have hsplit_B1J :
      (∑ a : I_A, p₁ a *
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          B1J a bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ M then B₂ i.val else B₁ i.val) a (bR i)) *
          W₂ (mergeSub (I := I) J bJ bR)) =
      (∑ a : I_A, p₁ a *
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          (π (B1J a)).val bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ M then B₂ i.val else B₁ i.val) a (bR i)) *
          W₂ (mergeSub (I := I) J bJ bR)) +
      (∑ a : I_A, p₁ a *
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          r a bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ M then B₂ i.val else B₁ i.val) a (bR i)) *
          W₂ (mergeSub (I := I) J bJ bR)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
    rw [← mul_add]; congr 1
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro bJ _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro bR _
    dsimp only [r]; ring
  rw [hT1_rew, hsplit_B1J, hrem_zero, add_zero]
  have hmain :
      (∑ a : I_A, p₁ a *
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          (π (B1J a)).val bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)),
            (if i.val ∈ M then B₂ i.val else B₁ i.val) a (bR i)) *
          W₂ (mergeSub (I := I) J bJ bR)) =
      ∑ a : I_A, p₁ a *
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset (Fin k)), I i),
          (π (B1J a)).val bJ *
          (∏ i : (Finset.univ \ J : Finset (Fin k)), B₁ i.val a (bR i)) *
          W₂ (mergeSub (I := I) J bJ bR) := by
    apply Finset.sum_congr rfl; intro a _
    rw [hspan a (π (B1J a)).val (π (B1J a)).2]
  rw [hmain, signedT_eq_sum_K]
  rw [← Equiv.sum_comp (splitPi (I := I) J).symm, Fintype.sum_prod_type]
  simp_rw [splitPi_symm_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro bJ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro bR _
  rw [← hK (mergeSub (I := I) J bJ bR), hK_proj bJ bR, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _; ring

/-- **Diamond Identifiability via Level-6 `TensorFactorSwapProj` (`diamond_PGIdentifiable_of_LFS`):**
Lifts `tensorFactorSwapProj_eq` directly to `PGIdentifiable` on `diamondGraph k` via
`TCGroupGaugeObstruction.diamond_PGIdentifiable_iff_signedTensorID`! -/
theorem diamond_PGIdentifiable_of_LFS {k : ℕ} (hk : 1 ≤ k)
    (J : Finset (Fin k)) (ℱ : Finset (Finset (Fin k)))
    (Ps : Finset (Finset (Fin k)))
    (hPs_mem : ∀ S ∈ Ps, S ∈ ℱ)
    (hPs_disj : (Ps : Set (Finset (Fin k))).PairwiseDisjoint id)
    (hPs_J : ∀ S ∈ Ps, Disjoint S J)
    (hDiag : Relation.ReflTransGen (FullSwapStep ℱ)
      (fun _ => false, false) (fun i => decide (i ∈ Ps.biUnion id), true))
    (hSplit : Relation.ReflTransGen (SwapStep J ℱ)
      (fun i => decide (i ∈ Ps.biUnion id ∪ J), true) (fun i => decide (i ∈ J), true)) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  rw [diamond_PGIdentifiable_iff_signedTensorID hk ℱ]
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  exact tensorFactorSwapProj_eq J ℱ Ps hPs_mem hPs_disj hPs_J p₁ p₂ B₁ B₂ W₁ W₂ hK hX hDiag hSplit

end LinearFactorizationSwap

/-! ### Part 4: Concrete Level-6 Diamond Witnesses & Strict Separation Beyond `SwapStep` -/

section Level6Witnesses

/-- The `k = 4, {1, 3, 4}` nested premise hypergraph `{{0}, {1}, {2}, {3}, {0,1,2}, {0,1,2,3}}`. -/
def F4_134 : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1, 2}, {0, 1, 2, 3}}

/-- **Headline Level-6 Positive Witness (`diamond4_134_PGIdentifiable`):**
On `diamondGraph 4` (6 nodes!), `{singletons, {0,1,2}, {0,1,2,3}}` is unconditionally
`PGIdentifiable` over ALL finite models via `TensorFactorSwapProj` (`J = {3}`, `Ps = {{0}, {1}}`,
`M = {0, 1}`)! -/
theorem diamond4_134_PGIdentifiable :
    PGIdentifiable (diamondGraph 4) (diamondPremises 4 F4_134) {vE 4} ∅ := by
  let J : Finset (Fin 4) := {3}
  let Ps : Finset (Finset (Fin 4)) := {{0}, {1}}
  have hM : Ps.biUnion id = ({0, 1} : Finset (Fin 4)) := by decide
  have hMJ : Ps.biUnion id ∪ J = ({0, 1, 3} : Finset (Fin 4)) := by decide
  refine diamond_PGIdentifiable_of_LFS (by omega) J F4_134 Ps (by decide) ?_ (by decide) ?_ ?_
  · intro s₁ hs₁ s₂ hs₂ hne
    simp only [Finset.mem_coe, Ps, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · rw [hM]
    -- 5-step FullSwapStep path: [0,1,2,3] -> [0,1,2] -> [0] -> [3] -> [1]
    let s0 : (Fin 4 → Bool) × Bool := (fun _ => false, false)
    let s1 : (Fin 4 → Bool) × Bool := (fun _ => true, true)
    let s2 : (Fin 4 → Bool) × Bool := (fun i => decide (i = 3), false)
    let s3 : (Fin 4 → Bool) × Bool := (fun i => decide (i = 0 ∨ i = 3), true)
    let s4 : (Fin 4 → Bool) × Bool := (fun i => decide (i = 0), false)
    let s5 : (Fin 4 → Bool) × Bool := (fun i => decide (i ∈ ({0, 1} : Finset (Fin 4))), true)
    have h01 : FullSwapStep F4_134 s0 s1 :=
      ⟨{0, 1, 2, 3}, by decide, fun i _ => rfl, rfl, by funext i; fin_cases i <;> decide⟩
    have h12 : FullSwapStep F4_134 s1 s2 :=
      ⟨{0, 1, 2}, by decide, fun i _ => rfl, rfl, by funext i; fin_cases i <;> decide⟩
    have h23 : FullSwapStep F4_134 s2 s3 :=
      ⟨{0}, by decide, fun i hi => by fin_cases i <;> simp_all [s2], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h34 : FullSwapStep F4_134 s3 s4 :=
      ⟨{3}, by decide, fun i hi => by fin_cases i <;> simp_all [s3], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h45 : FullSwapStep F4_134 s4 s5 :=
      ⟨{1}, by decide, fun i hi => by fin_cases i <;> simp_all [s4], rfl,
        by funext i; fin_cases i <;> decide⟩
    exact ((((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34).tail h45
  · rw [hMJ]
    -- 4-step SwapStep {3} path: [3] -> [2] -> [0,1,2] -> [3]
    let t0 : (Fin 4 → Bool) × Bool := (fun i => decide (i ∈ ({0, 1, 3} : Finset (Fin 4))), true)
    let t1 : (Fin 4 → Bool) × Bool := (fun i => decide (i ∈ ({0, 1} : Finset (Fin 4))), false)
    let t2 : (Fin 4 → Bool) × Bool := (fun i => decide (i ∈ ({0, 1, 2} : Finset (Fin 4))), true)
    let t3 : (Fin 4 → Bool) × Bool := (fun _ => false, false)
    let t4 : (Fin 4 → Bool) × Bool := (fun i => decide (i ∈ J), true)
    have h01 : SwapStep J F4_134 t0 t1 :=
      ⟨{3}, by decide, Or.inl (by decide), fun i hi => by fin_cases i <;> simp_all [t0], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h12 : SwapStep J F4_134 t1 t2 :=
      ⟨{2}, by decide, Or.inr (by decide), fun i hi => by fin_cases i <;> simp_all [t1], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h23 : SwapStep J F4_134 t2 t3 :=
      ⟨{0, 1, 2}, by decide, Or.inr (by decide), fun i hi => by fin_cases i <;> simp_all [t2], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h34 : SwapStep J F4_134 t3 t4 :=
      ⟨{3}, by decide, Or.inl (by decide), fun i hi => by fin_cases i <;> simp_all [t3], rfl,
        by funext i; fin_cases i <;> decide⟩
    exact (((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34

/-- **Strict Separation of `LFS` Beyond `SwapStep` on `diamondGraph 4` (`diamond4_134_not_SwapStep`):**
For EVERY subset `J : Finset (Fin 4)`, `F4_134` admits NO `SwapStep J F4_134` path from
`(· ∈ J, false)` to `(· ∈ J, true)`! -/
theorem diamond4_134_not_SwapStep (J : Finset (Fin 4)) :
    ¬ Relation.ReflTransGen (SwapStep J F4_134)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) := by
  intro hpath
  by_cases hJ0 : J = ∅
  · subst hJ0
    -- Every `S ∈ F4_134` is nonempty, so no `SwapStep` can end at `(fun _ => false, true)`!
    cases hpath with
    | tail _ hlast =>
      rcases hlast with ⟨S, hS, _, _, hw2, hs2⟩
      have hne : S.Nonempty := by
        simp only [F4_134, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨i, hi⟩ := hne
      have hval := congrFun hs2 i
      simp only [hi, ite_true, Finset.notMem_empty, decide_false] at hval
      rw [← hw2] at hval
      exact Bool.false_ne_true hval
  · by_cases hJall : J = Finset.univ
    · subst hJall
      -- `(fun _ => true, false)` has NO outgoing `SwapStep` because every `S ∈ F4_134` is nonempty!
      have hno : ∀ st, Relation.ReflTransGen (SwapStep Finset.univ F4_134)
          (fun _ => true, false) st → st = (fun _ => true, false) := by
        intro st hp
        induction hp with
        | refl => rfl
        | tail _ hstep ih =>
          rw [ih] at hstep
          rcases hstep with ⟨S, hS, _, hmatch, _, _⟩
          have hne : S.Nonempty := by
            simp only [F4_134, Finset.mem_insert, Finset.mem_singleton] at hS
            rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          obtain ⟨i, hi⟩ := hne
          exact absurd (hmatch i hi) (by simp)
      have heq := hno _ (by simpa using hpath)
      have := congrArg Prod.snd heq
      exact absurd this (by decide)
    · -- Proper nontrivial `J`: `univ = {0,1,2,3}` straddles `J`, so every usable `S` has ODD size!
      -- Thus `invNat st % 2` is invariant, contradicting `invNat (start) = J.card + 1` vs `J.card`!
      have hpar : ∀ {st₁ st₂}, SwapStep J F4_134 st₁ st₂ → invNat st₁ % 2 = invNat st₂ % 2 := by
        intro st₁ st₂ ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
        have hodd : S.card = 1 ∨ S.card = 3 := by
          simp only [F4_134, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            have huniv : ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
            rw [huniv] at hSJ
            rcases hSJ with hsub | hdisj
            · exact hJall (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
            · exact hJ0 (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
                Finset.disjoint_left.mp hdisj (Finset.mem_univ x) hx)
        -- Count how `invNat` changes when flipping `S` from `st₁.2` to `!st₁.2`!
        let T₁ := Finset.univ.filter (fun i : Fin 4 => st₁.1 i = true)
        let T₂ := Finset.univ.filter (fun i : Fin 4 => st₂.1 i = true)
        cases hw : st₁.2
        · -- `st₁.2 = false`, so `S` is disjoint from `T₁` and `T₂ = T₁ ∪ S`!
          have hdisjST : Disjoint S T₁ := by
            rw [Finset.disjoint_left]; intro i hiS hiT
            have h1 : st₁.1 i = true := (Finset.mem_filter.mp hiT).2
            have h2 : st₁.1 i = false := by rw [← hw]; exact hmatch i hiS
            exact absurd (h1.symm.trans h2) (by decide)
          have hT2 : T₂ = T₁ ∪ S := by
            ext i; simp only [T₂, T₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            rw [hs2, hw]; by_cases hi : i ∈ S <;> simp [hi]
          have hcard2 : T₂.card = T₁.card + S.card := by
            rw [hT2, Finset.card_union_of_disjoint hdisjST.symm]
          have hinv1 : invNat st₁ = T₁.card + 1 := by simp [invNat, T₁, hw]
          have hinv2 : invNat st₂ = T₂.card := by simp [invNat, T₂, hw2, hw]
          omega
        · -- `st₁.2 = true`, so `S ⊆ T₁` and `T₂ = T₁ \ S`!
          have hsubST : S ⊆ T₁ := fun i hiS =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [← hw]; exact hmatch i hiS⟩
          have hT2 : T₂ = T₁ \ S := by
            ext i; simp only [T₂, T₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            rw [hs2, hw]; by_cases hi : i ∈ S <;> simp [hi]
          have hcard2 : T₂.card = T₁.card - S.card := by
            rw [hT2, Finset.card_sdiff_of_subset hsubST]
          have hle : S.card ≤ T₁.card := Finset.card_le_card hsubST
          have hinv1 : invNat st₁ = T₁.card := by simp [invNat, T₁, hw]
          have hinv2 : invNat st₂ = T₂.card + 1 := by simp [invNat, T₂, hw2, hw]
          omega
      have hpar_gen : ∀ st, Relation.ReflTransGen (SwapStep J F4_134)
          (fun i => decide (i ∈ J), false) st →
          invNat (fun i => decide (i ∈ J), false) % 2 = invNat st % 2 := by
        intro st hp; induction hp with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans (hpar hstep)
      have heq := hpar_gen _ hpath
      have h1 : invNat (fun i => decide (i ∈ J), false) = J.card + 1 := by
        simp [invNat]
      have h2 : invNat (fun i => decide (i ∈ J), true) = J.card := by
        simp [invNat]
      rw [h1, h2] at heq
      omega

/-- The `k = 5, {1, 3, 4}` overlapping-cover premise hypergraph
`{{0}, {1}, {2}, {3}, {4}, {0,1,2}, {0,1,3,4}}` (strictly outside `SwapStep`!). -/
def F5_overlap : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}, {0, 1, 2}, {0, 1, 3, 4}}

/-- **Second Level-6 Positive Witness (`diamond5_overlap_cover_PGIdentifiable`):**
On `diamondGraph 5`, `{singletons, {0,1,2}, {0,1,3,4}}` (an overlapping cover with NO `univ`
premise, strictly outside `SwapStep`) is unconditionally `PGIdentifiable` over ALL finite models
via `TensorFactorSwapProj` (`J = {2}`, `Ps = {{0}, {3}, {4}}`, `M = {0, 3, 4}`)! -/
theorem diamond5_overlap_cover_PGIdentifiable :
    PGIdentifiable (diamondGraph 5) (diamondPremises 5 F5_overlap) {vE 5} ∅ := by
  let J : Finset (Fin 5) := {2}
  let Ps : Finset (Finset (Fin 5)) := {{0}, {3}, {4}}
  have hM : Ps.biUnion id = ({0, 3, 4} : Finset (Fin 5)) := by decide
  have hMJ : Ps.biUnion id ∪ J = ({0, 2, 3, 4} : Finset (Fin 5)) := by decide
  refine diamond_PGIdentifiable_of_LFS (by omega) J F5_overlap Ps (by decide) ?_ (by decide) ?_ ?_
  · intro s₁ hs₁ s₂ hs₂ hne
    simp only [Finset.mem_coe, Ps, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · exact absurd rfl hne
  · rw [hM]
    -- 5-step FullSwapStep path: [0,1,2] -> [1] -> [3] -> [2] -> [4]
    let s0 : (Fin 5 → Bool) × Bool := (fun _ => false, false)
    let s1 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ ({0, 1, 2} : Finset (Fin 5))), true)
    let s2 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ ({0, 2} : Finset (Fin 5))), false)
    let s3 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ ({0, 2, 3} : Finset (Fin 5))), true)
    let s4 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ ({0, 3} : Finset (Fin 5))), false)
    let s5 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ ({0, 3, 4} : Finset (Fin 5))), true)
    have h01 : FullSwapStep F5_overlap s0 s1 :=
      ⟨{0, 1, 2}, by decide, fun i _ => rfl, rfl, by funext i; fin_cases i <;> decide⟩
    have h12 : FullSwapStep F5_overlap s1 s2 :=
      ⟨{1}, by decide, fun i hi => by fin_cases i <;> simp_all [s1], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h23 : FullSwapStep F5_overlap s2 s3 :=
      ⟨{3}, by decide, fun i hi => by fin_cases i <;> simp_all [s2], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h34 : FullSwapStep F5_overlap s3 s4 :=
      ⟨{2}, by decide, fun i hi => by fin_cases i <;> simp_all [s3], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h45 : FullSwapStep F5_overlap s4 s5 :=
      ⟨{4}, by decide, fun i hi => by fin_cases i <;> simp_all [s4], rfl,
        by funext i; fin_cases i <;> decide⟩
    exact ((((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34).tail h45
  · rw [hMJ]
    -- 4-step SwapStep {2} path: [2] -> [1] -> [0,1,3,4] -> [2]
    let t0 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ ({0, 2, 3, 4} : Finset (Fin 5))), true)
    let t1 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ ({0, 3, 4} : Finset (Fin 5))), false)
    let t2 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ ({0, 1, 3, 4} : Finset (Fin 5))), true)
    let t3 : (Fin 5 → Bool) × Bool := (fun _ => false, false)
    let t4 : (Fin 5 → Bool) × Bool := (fun i => decide (i ∈ J), true)
    have h01 : SwapStep J F5_overlap t0 t1 :=
      ⟨{2}, by decide, Or.inl (by decide), fun i hi => by fin_cases i <;> simp_all [t0], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h12 : SwapStep J F5_overlap t1 t2 :=
      ⟨{1}, by decide, Or.inr (by decide), fun i hi => by fin_cases i <;> simp_all [t1], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h23 : SwapStep J F5_overlap t2 t3 :=
      ⟨{0, 1, 3, 4}, by decide, Or.inr (by decide), fun i hi => by fin_cases i <;> simp_all [t2], rfl,
        by funext i; fin_cases i <;> decide⟩
    have h34 : SwapStep J F5_overlap t3 t4 :=
      ⟨{2}, by decide, Or.inl (by decide), fun i hi => by fin_cases i <;> simp_all [t3], rfl,
        by funext i; fin_cases i <;> decide⟩
    exact (((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34

end Level6Witnesses

end TCDiamondFrontier
end Causality
