import Causality.TCDichotomyAndLinearGenInv
import Causality.TCDiamondGeneral
import Causality.TCBoxShiftGeneral
import Causality.TCOpSwapCollapse
import Mathlib.Computability.Halting

/-!
# Goal 2C on 2-layer diamonds: an exact decider on a strictly larger class than `{1, m, k}`

This module extends `TCDichotomyAndLinearGenInv.Diamond1mkSpec` (the `{1, m, k}` diamond class)
in two steps, by composing theorems that are already in the library. It contains no `sorry`
and no `native_decide`, and it does not `open Classical`. Every decider below is an ordinary
compiled (not `noncomputable`) Lean `def`.

## Part 1. The `{1, m, k}` arithmetic criterion is primitive recursive (Mathlib `Primrec`)
* `Crit1mk k m := (m - 1) ∣ k ∨ ((m - 1) ∣ (2k - 1) ∧ 3m < 2k + 2)`;
  `critB` is its `Bool` form, and `critB_eq_true_iff` proves they agree.
* `critB_primrec : Primrec (fun p : ℕ × ℕ => critB p.1 p.2)`, `critB_computable`,
  `crit1mk_computablePred` (Mathlib's `ComputablePred`).
* `diamond1mkDecide_eq_critB`: the library decider `diamond1mkDecide s` equals
  `critB s.k s.m`, so it is a `Primrec` function of the numeric parameters `(k, m)`.

## Part 2. The arithmetic-progression class `DiamondAPSpec` (structural, strictly contains 1mk)
A diamond family `ℱ ⊆ 2^{Fin k}` (`k ≥ 1`) is in the class iff
* it contains every singleton;
* there is a step `d ≥ 1` such that every `S ∈ ℱ` has `|S| = 1`, `|S| = k`, or
  `|S| ≥ d + 1` and `d ∣ |S| - 1` (the middle sizes lie in `{d+1, 2d+1, 3d+1, …}`);
* either some set of size `d + 1` is in `ℱ` (so `d + 1` is the least middle size, or `= k`),
  or `ℱ` has no middle set.
`univ ∈ ℱ` is NOT required.

`diamond_AP_PGIdentifiable_iff` (Lean-proved):
`PGIdentifiable ↔ (∃ A ∈ ℱ, |A| = d + 1 < k) ∧ ((univ ∈ ℱ ∧ Crit1mk k (d+1)) ∨ (univ ∉ ℱ ∧ d = 1))`.
The decider `diamondAPDecide` factors through `apNum : ℕ × ℕ × Bool × Bool → Bool`, which is
`Primrec` (`apNum_primrec`).

## Part 2b. Symmetric AP families with list parameters
`symFamily k L = {S : |S| ∈ L}`; `diamond_symAP_PGIdentifiable_iff` gives
`PGIdentifiable ↔ symDecide k d L = true` under explicit hypotheses on `(k, d, L)`.
`symDecide_primrec : Primrec (fun p : ℕ × ℕ × List ℕ => symDecide p.1 p.2.1 p.2.2)`.

Corollaries: `diamond_modUniv_PGIdentifiable_iff` (sizes `≡ 1 mod d` plus `univ`, exact for
`d ≥ 2`, `d + 1 < k`), `diamond_oddUniv_PGIdentifiable_iff` (odd sizes plus `univ` is
identifiable iff `k` is even, for `k ≥ 3`), and `modUniv6_not_1mk` (strictness: the family with
sizes `{1, 3, 5, 6}` is not a `Diamond1mkSpec` family).

## Part 3. The certificate-covered class `DiamondCovSpec` (contains the AP class)
`Covered k ℱ` is the disjunction of
* the AP condition;
* a positive certificate `PosCert k ℱ`: the `{1,m,k}` LFS/OpSwap criterion, a disjoint coprime
  pair, a full `≥ s` layer with `3s ≤ k`, or a superset of the unbounded-round OpSwap family
  `{1, 3t+2, 4t+2}` on `k = 5t+1`;
* four negative obstructions from the library: `mod_dvd`, `mod_s1_univ`, `minSize`, `large_m`.

On this class `PGIdentifiable ↔ PosCert k ℱ` (`diamond_covered_PGIdentifiable_iff`). The decider
`diamondCovDecide = posCert` is a `Classical`-free `decide` over finite data. No Mathlib `Primrec`
proof is given for it, because that needs a `Primcodable` encoding of `ℱ`.

`PosCert` is sound for EVERY diamond family (`posCert_sound`), so it can serve as the check of a
sound r.e. calculus once the library's `PGCode` API lands.

**Caveat:** this module deliberately does not use the library's `IsDelta01`/`CompleteOn`
packaging. That packaging is being refactored, and the old `IsDelta01` holds classically for
every predicate. The computability content here is:
* the explicit, `Classical`-free deciders and their iff theorems;
* the Mathlib `Primrec`/`Computable` proofs for `critB`, `apNum` and `symDecide`.
-/

open scoped BigOperators

namespace Causality
namespace TCDiamondDecideExt

open CausalModel TCFourierObstruction TCInfiniteHierarchy TCDichotomyAndLinearGenInv
open TCDiamondComplete TCDiamondFrontier TCDiamondGeneral TCBoxShiftGeneral TCFactorSwapProj
open TCGroupGaugeObstruction

/-! ## Part 1. The arithmetic criterion and its primitive recursiveness -/

section Arithmetic

/-- The `{1, m, k}` arithmetic criterion of `diamond_1mk_PGIdentifiable_iff`. -/
def Crit1mk (k m : ℕ) : Prop :=
  (m - 1) ∣ k ∨ ((m - 1) ∣ (2 * k - 1) ∧ 3 * m < 2 * k + 2)

/-- `Bool` form of `Crit1mk`, using only `%`, `=`, `<` on `ℕ`. -/
def critB (k m : ℕ) : Bool :=
  decide (k % (m - 1) = 0) || (decide ((2 * k - 1) % (m - 1) = 0) && decide (3 * m < 2 * k + 2))

theorem critB_eq_true_iff (k m : ℕ) : critB k m = true ↔ Crit1mk k m := by
  simp [critB, Crit1mk, Nat.dvd_iff_mod_eq_zero]

instance (k m : ℕ) : Decidable (Crit1mk k m) :=
  decidable_of_iff _ (critB_eq_true_iff k m)

/-- **`critB` is primitive recursive** (Mathlib `Primrec`) as a function of `(k, m)`. -/
theorem critB_primrec : Primrec (fun p : ℕ × ℕ => critB p.1 p.2) := by
  have hm1 : Primrec (fun p : ℕ × ℕ => p.2 - 1) :=
    Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
  have hA : Primrec (fun p : ℕ × ℕ => decide (p.1 % (p.2 - 1) = 0)) :=
    (Primrec.eq (α := ℕ)).decide.comp (Primrec.nat_mod.comp Primrec.fst hm1) (Primrec.const 0)
  have h2k1 : Primrec (fun p : ℕ × ℕ => 2 * p.1 - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)
  have hB : Primrec (fun p : ℕ × ℕ => decide ((2 * p.1 - 1) % (p.2 - 1) = 0)) :=
    (Primrec.eq (α := ℕ)).decide.comp (Primrec.nat_mod.comp h2k1 hm1) (Primrec.const 0)
  have hC : Primrec (fun p : ℕ × ℕ => decide (3 * p.2 < 2 * p.1 + 2)) :=
    Primrec.nat_lt.decide.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 2))
  exact (Primrec.or.comp hA (Primrec.and.comp hB hC)).of_eq fun p => rfl

theorem critB_computable : Computable (fun p : ℕ × ℕ => critB p.1 p.2) :=
  critB_primrec.to_comp

/-- **`Crit1mk` is a computable predicate** in Mathlib's sense (`ComputablePred`). -/
theorem crit1mk_computablePred : ComputablePred (fun p : ℕ × ℕ => Crit1mk p.1 p.2) :=
  ⟨fun p => inferInstance, critB_computable.of_eq fun p => by
    rw [Bool.eq_iff_iff, critB_eq_true_iff, decide_eq_true_iff]⟩

/-- The library's `{1, m, k}` decider is the `Primrec` function `critB` of `(k, m)`. -/
theorem diamond1mkDecide_eq_critB (s : Diamond1mkSpec) : diamond1mkDecide s = critB s.k s.m := by
  rw [Bool.eq_iff_iff, critB_eq_true_iff]
  unfold diamond1mkDecide Crit1mk
  exact decide_eq_true_iff

/-- **The `{1, m, k}` decider is primitive recursive in the numeric parameters:** the library
decider `diamond1mkDecide` factors as `critB ∘ (k, m)`, and that function is `Primrec`. -/
theorem diamond1mkDecide_primrec_factor :
    (∀ s : Diamond1mkSpec, diamond1mkDecide s = (fun p : ℕ × ℕ => critB p.1 p.2) (s.k, s.m)) ∧
      Primrec (fun p : ℕ × ℕ => critB p.1 p.2) :=
  ⟨diamond1mkDecide_eq_critB, critB_primrec⟩

end Arithmetic

/-! ## Positive certificates (sound for every diamond family) -/

section PositiveCertificates

/-- The positive certificate, as a decidable `Prop`. Each disjunct comes from a library theorem:
1. singletons + `univ` + one middle `S` with `Crit1mk k |S|`
   (`diamond_1mk_PGIdentifiable_of_dvd_k`, `diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1`);
2. singletons + two disjoint sets with `3 ≤ |S₁| + |S₂|` and `gcd(|S₁|-1, |S₂|-1) = 1`
   (`diamond_PGIdentifiable_of_disjoint_coprime`);
3. every set of size `≥ s` with `1 ≤ s`, `3s ≤ k` (`diamond_minSize_PGIdentifiable_of_ge`);
4. `k = 5t + 1` (`t ≥ 3`) and every set of size `1`, `3t + 2` or `4t + 2`
   (`TCOpSwapCollapse.opSwap_family_PGIdentifiable` plus monotonicity). -/
def PosCert (k : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  ((∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) ∧ (Finset.univ : Finset (Fin k)) ∈ ℱ ∧
      ∃ S ∈ ℱ, 2 ≤ S.card ∧ S.card < k ∧ critB k S.card = true) ∨
  ((∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) ∧
      ∃ S₁ ∈ ℱ, ∃ S₂ ∈ ℱ, Disjoint S₁ S₂ ∧ 1 ≤ S₁.card ∧ 1 ≤ S₂.card ∧
        3 ≤ S₁.card + S₂.card ∧ Nat.Coprime (S₁.card - 1) (S₂.card - 1)) ∨
  (∃ s ∈ Finset.range (k + 1), 1 ≤ s ∧ 3 * s ≤ k ∧
      ∀ S : Finset (Fin k), s ≤ S.card → S ∈ ℱ) ∨
  (∃ t ∈ Finset.range (k + 1), 3 ≤ t ∧ k = 5 * t + 1 ∧
      ∀ S : Finset (Fin k), (S.card = 1 ∨ S.card = 3 * t + 2 ∨ S.card = 4 * t + 2) → S ∈ ℱ)

instance PosCert.decidable (k : ℕ) (ℱ : Finset (Finset (Fin k))) : Decidable (PosCert k ℱ) := by
  unfold PosCert; infer_instance

/-- Computable `Bool` positive certificate check (no `Classical`). -/
def posCert (k : ℕ) (ℱ : Finset (Finset (Fin k))) : Bool := decide (PosCert k ℱ)

/-- **Soundness of the positive certificate for EVERY diamond family.** -/
theorem posCert_sound {k : ℕ} {ℱ : Finset (Finset (Fin k))} (h : PosCert k ℱ) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  rcases h with ⟨hSingle, hUniv, S, hS, h2, hlt, hc⟩ |
      ⟨hSingle, S₁, h₁, S₂, h₂, hdisj, hc1, hc2, h3, hcop⟩ | ⟨s, _, hs, h3s, hall⟩ |
      ⟨t, _, ht, rfl, hall⟩
  · rw [critB_eq_true_iff] at hc
    have hk : 3 ≤ k := by omega
    rcases hc with hd | ⟨hd, h3m⟩
    · exact diamond_1mk_PGIdentifiable_of_dvd_k k S.card hk h2 hlt hd ℱ S rfl hS hSingle hUniv
    · by_cases hm3 : 3 ≤ S.card
      · exact diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1 k S.card hk hm3 hlt hd h3m ℱ S rfl hS
          hSingle hUniv
      · have h1 : S.card - 1 = 1 := by omega
        exact diamond_1mk_PGIdentifiable_of_dvd_k k S.card hk h2 hlt (by rw [h1]; exact one_dvd k)
          ℱ S rfl hS hSingle hUniv
  · exact diamond_PGIdentifiable_of_disjoint_coprime k ℱ S₁ S₂ hc1 hc2 h3 hdisj hcop hSingle h₁ h₂
  · exact diamond_minSize_PGIdentifiable_of_ge hs h3s ℱ hall
  · have hsub : TCOpSwapCollapse.symFamily (5 * t + 1) (3 * t + 2) (4 * t + 2) ⊆ ℱ :=
      fun S hS => hall S (by simpa [TCOpSwapCollapse.symFamily] using hS)
    by_contra hnot
    exact diamond_not_PGIdentifiable_mono (by omega) hsub hnot
      (TCOpSwapCollapse.opSwap_family_PGIdentifiable t ht)

/-- A `2`-set together with all singletons gives a disjoint coprime pair. -/
theorem posCert_of_two_set {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    {A : Finset (Fin k)} (hA : A ∈ ℱ) (hAc : A.card = 2) (hk : 2 < k) : PosCert k ℱ := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ A := by
    by_contra hne
    push Not at hne
    have hAu : A = Finset.univ := Finset.eq_univ_of_forall hne
    rw [hAu, Finset.card_univ, Fintype.card_fin] at hAc
    omega
  refine Or.inr (Or.inl ⟨hSingle, {i}, hSingle i, A, hA,
    Finset.disjoint_singleton_left.mpr hi, ?_, ?_, ?_, ?_⟩) <;>
    simp [hAc]

end PositiveCertificates

/-! ## Part 2. The arithmetic-progression class -/

section APClass

/-- Size hypothesis of the AP class: sizes are `1`, `k`, or `≥ d + 1` and `≡ 1 (mod d)`. -/
def APOnly (k d : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  ∀ S ∈ ℱ, S.card = 1 ∨ S.card = k ∨ (d + 1 ≤ S.card ∧ d ∣ (S.card - 1))

/-- Minimality hypothesis of the AP class: a `(d+1)`-set is present, or there is no middle set. -/
def APMin (k d : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  (∃ A ∈ ℱ, A.card = d + 1) ∨ (∀ S ∈ ℱ, S.card = 1 ∨ S.card = k)

/-- "A genuine middle set of the least size `d + 1` exists." -/
def HasMid (k d : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  ∃ A ∈ ℱ, A.card = d + 1 ∧ d + 1 < k

instance HasMid.decidable (k d : ℕ) (ℱ : Finset (Finset (Fin k))) : Decidable (HasMid k d ℱ) := by
  unfold HasMid; infer_instance

private theorem card_le_k {k : ℕ} (S : Finset (Fin k)) : S.card ≤ k := by
  simpa using Finset.card_le_univ S

private theorem mod_of_ap {d c : ℕ} (hc : 1 ≤ c) (hdv : d ∣ (c - 1)) : c % d = 1 % d := by
  obtain ⟨t, ht⟩ := hdv
  rw [show c = 1 + d * t by omega, Nat.add_mul_mod_self_left]

/-- Negative core, `univ ∈ ℱ` case: `d ≥ 2`, `d + 1 < k`, AP sizes, `¬ Crit1mk k (d+1)`. -/
theorem ap_neg_univ {k d : ℕ} (hd2 : 2 ≤ d) (hdk : d + 1 < k) (ℱ : Finset (Finset (Fin k)))
    (hOnly : APOnly k d ℱ) (hnc : ¬ Crit1mk k (d + 1)) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  unfold Crit1mk at hnc
  rw [Nat.add_sub_cancel] at hnc
  push Not at hnc
  obtain ⟨hndk, h2k⟩ := hnc
  by_cases hd2k : d ∣ (2 * k - 1)
  · have h3 := h2k hd2k
    refine diamond_large_m_univ_not_PGIdentifiable k (d + 1) hdk (by omega) ℱ ?_
    intro S hS
    have hSk := card_le_k S
    rcases hOnly S hS with h1 | hk | ⟨hge, t, ht⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr hk)
    · rcases Nat.lt_or_ge t 2 with ht2 | ht2
      · interval_cases t
        · omega
        · exact Or.inr (Or.inl (by omega))
      · have : d * 2 ≤ d * t := Nat.mul_le_mul_left d ht2
        omega
  · refine diamond_mod_univ_not_PGIdentifiable k d (by omega) hd2 hndk hd2k ℱ ?_
    intro S hS
    rcases hOnly S hS with h1 | hk | ⟨hge, hdv⟩
    · exact Or.inl (by rw [h1])
    · exact Or.inr hk
    · exact Or.inl (mod_of_ap (by omega) hdv)

/-- Negative core, `univ ∉ ℱ` case: `d ≥ 2` and AP sizes give `mod d` non-identifiability. -/
theorem ap_neg_noUniv {k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d) (ℱ : Finset (Finset (Fin k)))
    (hOnly : APOnly k d ℱ) (hU : (Finset.univ : Finset (Fin k)) ∉ ℱ) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  refine diamond_not_PGIdentifiable_of_mod_dvd k d hk hd2 ℱ ?_
  intro S hS
  rcases hOnly S hS with h1 | hkS | ⟨hge, hdv⟩
  · rw [h1]
  · exact absurd (by rw [← Finset.eq_univ_of_card S (by simpa using hkS)]; exact hS) hU
  · exact mod_of_ap (by omega) hdv

/-- **HEADLINE THEOREM A: exact criterion on the AP class (`diamond_AP_PGIdentifiable_iff`).**
For every `k ≥ 1`, every `d ≥ 1`, and every `ℱ ⊆ 2^{Fin k}` that contains all singletons, whose
sizes are `1`, `k` or `≡ 1 (mod d)` and `≥ d + 1`, and that contains a `(d+1)`-set or has no
middle set:
`PGIdentifiable ↔ (∃ A ∈ ℱ, |A| = d + 1 < k) ∧
  ((univ ∈ ℱ ∧ Crit1mk k (d + 1)) ∨ (univ ∉ ℱ ∧ d = 1))`. -/
theorem diamond_AP_PGIdentifiable_iff {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (ℱ : Finset (Finset (Fin k)))
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (hOnly : APOnly k d ℱ) (hMin : APMin k d ℱ) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      HasMid k d ℱ ∧ (((Finset.univ : Finset (Fin k)) ∈ ℱ ∧ Crit1mk k (d + 1)) ∨
        ((Finset.univ : Finset (Fin k)) ∉ ℱ ∧ d = 1)) := by
  constructor
  · intro hID
    by_cases hMid : HasMid k d ℱ
    · obtain ⟨A, hA, hAc, hlt⟩ := hMid
      refine ⟨⟨A, hA, hAc, hlt⟩, ?_⟩
      by_cases hU : (Finset.univ : Finset (Fin k)) ∈ ℱ
      · refine Or.inl ⟨hU, ?_⟩
        by_contra hnc
        have hd2 : 2 ≤ d := by
          by_contra hd1
          apply hnc
          left
          rw [show d + 1 - 1 = 1 by omega]
          exact one_dvd k
        exact ap_neg_univ hd2 hlt ℱ hOnly hnc hID
      · refine Or.inr ⟨hU, ?_⟩
        by_contra hd1
        exact ap_neg_noUniv hk (by omega) ℱ hOnly hU hID
    · exfalso
      refine diamond_singletons_univ_not_PGIdentifiable k hk ℱ ?_ hID
      intro S hS
      rcases hOnly S hS with h1 | hkS | ⟨hge, _⟩
      · exact Or.inl h1
      · exact Or.inr hkS
      · rcases hMin with ⟨A, hA, hAc⟩ | hall
        · by_contra hne
          have hSk := card_le_k S
          exact hMid ⟨A, hA, hAc, by omega⟩
        · exact hall S hS
  · rintro ⟨⟨A, hA, hAc, hlt⟩, ⟨hU, hc⟩ | ⟨_, rfl⟩⟩
    · exact posCert_sound (Or.inl ⟨hSingle, hU, A, hA, by omega, by omega,
        by rw [hAc, critB_eq_true_iff]; exact hc⟩)
    · exact posCert_sound (posCert_of_two_set hSingle hA hAc (by omega))

/-- Specification of an AP-class diamond instance. -/
structure DiamondAPSpec where
  k : ℕ
  hk : 1 ≤ k
  ℱ : Finset (Finset (Fin k))
  hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ
  d : ℕ
  hd : 1 ≤ d
  hOnly : APOnly k d ℱ
  hMin : APMin k d ℱ

/-- The `Fin 0`-latent diamond graph used by all `toPGInstance` maps. -/
abbrev diamondG0 (k : ℕ) : SemiMarkovianGraph (Fin (k + 2)) (Fin 0) :=
  { dir := (diamondGraph k).dir
    decDir := (diamondGraph k).decDir
    acyclic := (diamondGraph k).acyclic
    uChild₁ := Fin.elim0
    uChild₂ := Fin.elim0
    uChild_ne := fun u => Fin.elim0 u }

/-- Canonical `PGInstance` of an AP spec (same shape as `Diamond1mkSpec.toPGInstance`). -/
def DiamondAPSpec.toPGInstance (s : DiamondAPSpec) : PGInstance where
  n := s.k + 2
  m := 0
  G := diamondG0 s.k
  𝒟 := diamondPremises s.k s.ℱ
  X := {vE s.k}
  Y := ∅

/-- Copy of the `private` lemma `TCDichotomyAndLinearGenInv.diamondGraph_fin0_iff`. -/
theorem diamondG0_iff_aux (k : ℕ) (𝒟 : Finset (Finset (Fin (k + 2)) × Finset (Fin (k + 2))))
    (X Y : Finset (Fin (k + 2))) :
    PGIdentifiable
      ({ dir := (diamondGraph k).dir
         decDir := (diamondGraph k).decDir
         acyclic := (diamondGraph k).acyclic
         uChild₁ := Fin.elim0
         uChild₂ := Fin.elim0
         uChild_ne := fun u => Fin.elim0 u } : SemiMarkovianGraph (Fin (k + 2)) (Fin 0)) 𝒟 X Y ↔
    PGIdentifiable (diamondGraph k) 𝒟 X Y := by
  let G0 : SemiMarkovianGraph (Fin (k + 2)) (Fin 0) :=
    { dir := (diamondGraph k).dir
      decDir := (diamondGraph k).decDir
      acyclic := (diamondGraph k).acyclic
      uChild₁ := Fin.elim0
      uChild₂ := Fin.elim0
      uChild_ne := fun u => Fin.elim0 u }
  let toEmpty : ∀ {D : ObsDomain (Fin (k + 2))}, CausalModel G0 D → CausalModel (diamondGraph k) D :=
    fun M =>
      { DomU := fun u => u.elim
        finU := fun u => u.elim
        decU := fun u => u.elim
        nonemptyU := fun u => u.elim
        pU := fun u => u.elim
        pU_nonneg := fun u => u.elim
        pU_sum_one := fun u => u.elim
        pV := fun v o _ => M.pV v o (fun u => Fin.elim0 u)
        pV_nonneg := fun v o _ => M.pV_nonneg v o (fun u => Fin.elim0 u)
        pV_local := fun v o₁ o₂ _ _ hv hpa _ =>
          M.pV_local v o₁ o₂ (fun u => Fin.elim0 u) (fun u => Fin.elim0 u) hv hpa (fun u => Fin.elim0 u)
        pV_sum_one := fun v o _ => M.pV_sum_one v o (fun u => Fin.elim0 u) }
  let fromEmpty : ∀ {D : ObsDomain (Fin (k + 2))}, CausalModel (diamondGraph k) D → CausalModel G0 D :=
    fun M =>
      { DomU := fun u => Fin.elim0 u
        finU := fun u => Fin.elim0 u
        decU := fun u => Fin.elim0 u
        nonemptyU := fun u => Fin.elim0 u
        pU := fun u => Fin.elim0 u
        pU_nonneg := fun u => Fin.elim0 u
        pU_sum_one := fun u => Fin.elim0 u
        pV := fun v o _ => M.pV v o (fun u => u.elim)
        pV_nonneg := fun v o _ => M.pV_nonneg v o (fun u => u.elim)
        pV_local := fun v o₁ o₂ _ _ hv hpa _ =>
          M.pV_local v o₁ o₂ (fun u => u.elim) (fun u => u.elim) hv hpa (fun u => u.elim)
        pV_sum_one := fun v o _ => M.pV_sum_one v o (fun u => u.elim) }
  have hQ_to : ∀ {D} (M : CausalModel G0 D) S o, (toEmpty M).Q S o = M.Q S o := by
    intro D M S o
    unfold CausalModel.Q
    let _ := (toEmpty M).finU
    let _ := M.finU
    rw [Finset.sum_eq_single (fun u : Empty => u.elim)
        (fun f _ h => absurd (funext fun u => u.elim) h)
        (fun h => absurd (@Finset.mem_univ _ Pi.instFintype _) h),
      Finset.sum_eq_single (fun u : Fin 0 => Fin.elim0 u)
        (fun f _ h => absurd (funext fun u => Fin.elim0 u) h)
        (fun h => absurd (@Finset.mem_univ _ Pi.instFintype _) h)]
    have hp1 : (∏ u : Empty, (toEmpty M).pU u u.elim) = 1 := Finset.prod_eq_one (fun u _ => u.elim)
    have hp2 : (∏ u : Fin 0, M.pU u (Fin.elim0 u)) = 1 := Finset.prod_eq_one (fun u _ => Fin.elim0 u)
    rw [hp1, hp2]
  have hQ_from : ∀ {D} (M : CausalModel (diamondGraph k) D) S o, (fromEmpty M).Q S o = M.Q S o := by
    intro D M S o
    unfold CausalModel.Q
    let _ := (fromEmpty M).finU
    let _ := M.finU
    rw [Finset.sum_eq_single (fun u : Fin 0 => Fin.elim0 u)
        (fun f _ h => absurd (funext fun u => Fin.elim0 u) h)
        (fun h => absurd (@Finset.mem_univ _ Pi.instFintype _) h),
      Finset.sum_eq_single (fun u : Empty => u.elim)
        (fun f _ h => absurd (funext fun u => u.elim) h)
        (fun h => absurd (@Finset.mem_univ _ Pi.instFintype _) h)]
    have hp1 : (∏ u : Fin 0, (fromEmpty M).pU u (Fin.elim0 u)) = 1 := Finset.prod_eq_one (fun u _ => Fin.elim0 u)
    have hp2 : (∏ u : Empty, M.pU u u.elim) = 1 := Finset.prod_eq_one (fun u _ => u.elim)
    rw [hp1, hp2]
  constructor
  · intro hid D M₁ M₂ h1 h2 heq obs
    have h1' : (fromEmpty M₁).IsPositive := fun o => by unfold CausalModel.Pobs; rw [hQ_from]; exact h1 o
    have h2' : (fromEmpty M₂).IsPositive := fun o => by unfold CausalModel.Pobs; rw [hQ_from]; exact h2 o
    have heq' : ∀ p ∈ 𝒟, ∀ o, (fromEmpty M₁).QXY p.1 p.2 o = (fromEmpty M₂).QXY p.1 p.2 o := by
      intro p hp o; unfold CausalModel.QXY; simp_rw [hQ_from]; exact heq p hp o
    have ht := hid D (fromEmpty M₁) (fromEmpty M₂) h1' h2' heq' obs
    unfold CausalModel.QXY at ht ⊢; simp_rw [hQ_from] at ht; exact ht
  · intro hid D M₁ M₂ h1 h2 heq obs
    have h1' : (toEmpty M₁).IsPositive := fun o => by unfold CausalModel.Pobs; rw [hQ_to]; exact h1 o
    have h2' : (toEmpty M₂).IsPositive := fun o => by unfold CausalModel.Pobs; rw [hQ_to]; exact h2 o
    have heq' : ∀ p ∈ 𝒟, ∀ o, (toEmpty M₁).QXY p.1 p.2 o = (toEmpty M₂).QXY p.1 p.2 o := by
      intro p hp o; unfold CausalModel.QXY; simp_rw [hQ_to]; exact heq p hp o
    have ht := hid D (toEmpty M₁) (toEmpty M₂) h1' h2' heq' obs
    unfold CausalModel.QXY at ht ⊢; simp_rw [hQ_to] at ht; exact ht

/-- `PGIdentifiable` on `diamondG0 k` agrees with `PGIdentifiable` on `diamondGraph k`. -/
theorem diamondG0_iff (k : ℕ) (𝒟 : Finset (Finset (Fin (k + 2)) × Finset (Fin (k + 2))))
    (X Y : Finset (Fin (k + 2))) :
    PGIdentifiable (diamondG0 k) 𝒟 X Y ↔ PGIdentifiable (diamondGraph k) 𝒟 X Y :=
  diamondG0_iff_aux k 𝒟 X Y

/-- Numeric core of the AP decider: `(k, d, [univ ∈ ℱ], [HasMid])`. -/
def apNum (k d : ℕ) (hasUniv hasMid : Bool) : Bool :=
  hasMid && ((hasUniv && critB k (d + 1)) || (!hasUniv && decide (d = 1)))

/-- **`apNum` is primitive recursive** (Mathlib `Primrec`) on `ℕ × ℕ × Bool × Bool`. -/
theorem apNum_primrec :
    Primrec (fun p : ℕ × ℕ × Bool × Bool => apNum p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hk : Primrec (fun p : ℕ × ℕ × Bool × Bool => p.1) := Primrec.fst
  have hd : Primrec (fun p : ℕ × ℕ × Bool × Bool => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : ℕ × ℕ × Bool × Bool => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hm : Primrec (fun p : ℕ × ℕ × Bool × Bool => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec (fun p : ℕ × ℕ × Bool × Bool => critB p.1 (p.2.1 + 1)) :=
    (critB_primrec.comp (Primrec.pair hk (Primrec.nat_add.comp hd (Primrec.const 1)))).of_eq
      fun p => rfl
  have h1 : Primrec (fun p : ℕ × ℕ × Bool × Bool => decide (p.2.1 = 1)) :=
    (Primrec.eq (α := ℕ)).decide.comp hd (Primrec.const 1)
  exact (Primrec.and.comp hm (Primrec.or.comp (Primrec.and.comp hu hc)
    (Primrec.and.comp (Primrec.not.comp hu) h1))).of_eq fun p => rfl

theorem apNum_computable :
    Computable (fun p : ℕ × ℕ × Bool × Bool => apNum p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  apNum_primrec.to_comp

/-- Explicit computable decider on the AP class. -/
def diamondAPDecide (s : DiamondAPSpec) : Bool :=
  apNum s.k s.d (decide ((Finset.univ : Finset (Fin s.k)) ∈ s.ℱ)) (decide (HasMid s.k s.d s.ℱ))

theorem apNum_eq_true_iff (k d : ℕ) (u m : Bool) :
    apNum k d u m = true ↔ m = true ∧ ((u = true ∧ critB k (d + 1) = true) ∨ (u = false ∧ d = 1)) := by
  cases u <;> cases m <;> simp [apNum]

/-- **HEADLINE THEOREM B (`diamondAPDecide_iff`).** -/
theorem diamondAPDecide_iff (s : DiamondAPSpec) :
    PGIdentifiableInst s.toPGInstance ↔ diamondAPDecide s = true := by
  have key := diamond_AP_PGIdentifiable_iff s.hk s.hd s.ℱ s.hSingle s.hOnly s.hMin
  unfold diamondAPDecide
  rw [apNum_eq_true_iff, critB_eq_true_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  unfold PGIdentifiableInst DiamondAPSpec.toPGInstance
  dsimp only
  rw [← key]
  exact diamondG0_iff s.k _ _ _

/-- The right-hand side of `diamond_AP_PGIdentifiable_iff` yields a positive certificate. -/
theorem ap_rhs_posCert {k d : ℕ} {ℱ : Finset (Finset (Fin k))} (hd : 1 ≤ d)
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (h : HasMid k d ℱ ∧ (((Finset.univ : Finset (Fin k)) ∈ ℱ ∧ Crit1mk k (d + 1)) ∨
        ((Finset.univ : Finset (Fin k)) ∉ ℱ ∧ d = 1))) : PosCert k ℱ := by
  obtain ⟨⟨A, hA, hAc, hlt⟩, ⟨hU, hc⟩ | ⟨_, rfl⟩⟩ := h
  · exact Or.inl ⟨hSingle, hU, A, hA, by omega, by omega,
      by rw [hAc, critB_eq_true_iff]; exact hc⟩
  · exact posCert_of_two_set hSingle hA hAc (by omega)

/-! ### The AP class strictly contains the `{1, m, k}` class -/

/-- Every `Diamond1mkSpec` is an AP spec with step `d = m - 1`. -/
def _root_.Causality.TCDichotomyAndLinearGenInv.Diamond1mkSpec.toAP (s : Diamond1mkSpec) :
    DiamondAPSpec where
  k := s.k
  hk := by have := s.hk; omega
  ℱ := s.ℱ
  hSingle := s.hSingle
  d := s.m - 1
  hd := by have := s.hm2; omega
  hOnly := by
    intro S hS
    have := s.hm2
    rcases s.hOnly S hS with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by omega, by rw [h]⟩)
    · exact Or.inr (Or.inl h)
  hMin := by
    obtain ⟨A, hA, hAc⟩ := s.hHasM
    have := s.hm2
    exact Or.inl ⟨A, hA, by omega⟩

/-- The embedding preserves the `PGInstance` on the nose. -/
theorem Diamond1mkSpec_toAP_toPGInstance (s : Diamond1mkSpec) :
    s.toAP.toPGInstance = s.toPGInstance := rfl

/-- The AP decider agrees with the library `{1, m, k}` decider on the embedded class. -/
theorem diamondAPDecide_toAP (s : Diamond1mkSpec) :
    diamondAPDecide s.toAP = diamond1mkDecide s := by
  rw [Bool.eq_iff_iff, ← diamondAPDecide_iff, ← diamond1mkDecide_iff,
    Diamond1mkSpec_toAP_toPGInstance]

/-- The odd-sizes-plus-`univ` family (more generally: sizes `≡ 1 (mod d)` plus `univ`). -/
def modUnivFamily (k d : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun S => S.card % d = 1 % d ∨ S.card = k)

/-- **Strictness:** `modUnivFamily 6 2` (sizes `{1, 3, 5, 6}`) is not the family of any
`Diamond1mkSpec`, since it has two different middle sizes. It is in the AP class
(`diamond_modUniv_PGIdentifiable_iff` applies with `d = 2`). -/
theorem modUniv6_not_1mk :
    ¬ ∃ t : Diamond1mkSpec, ∃ h : t.k = 6, h ▸ t.ℱ = modUnivFamily 6 2 := by
  rintro ⟨⟨k, m, hk, hm2, hmk, ℱ, hS, hH, hU, hO⟩, h, hF⟩
  dsimp only at h hF
  subst h
  change ℱ = modUnivFamily 6 2 at hF
  subst hF
  have h3 := hO {0, 1, 2}
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by decide)⟩)
  have h5 := hO {0, 1, 2, 3, 4}
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by decide)⟩)
  have c3 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  have c5 : ({0, 1, 2, 3, 4} : Finset (Fin 6)).card = 5 := by decide
  rw [c3] at h3
  rw [c5] at h5
  omega

/-- **Corollary (`diamond_modUniv_PGIdentifiable_iff`).** For `d ≥ 2` and `d + 1 < k`, the family
of all sets of size `≡ 1 (mod d)` together with `univ` identifies `P(E)` iff
`Crit1mk k (d + 1)`, i.e. iff `d ∣ k ∨ (d ∣ 2k - 1 ∧ 3(d + 1) < 2k + 2)`. -/
theorem diamond_modUniv_PGIdentifiable_iff {k d : ℕ} (hd2 : 2 ≤ d) (hdk : d + 1 < k) :
    PGIdentifiable (diamondGraph k) (diamondPremises k (modUnivFamily k d)) {vE k} ∅ ↔
      Crit1mk k (d + 1) := by
  have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
  have hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ modUnivFamily k d := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by rw [Finset.card_singleton])⟩
  have hOnly : APOnly k d (modUnivFamily k d) := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with hm | hkS
    · have hdm := Nat.div_add_mod S.card d
      rw [hm, h1d] at hdm
      by_cases hq : S.card / d = 0
      · rw [hq] at hdm
        exact Or.inl (by omega)
      · have hle : d ≤ d * (S.card / d) := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hq)
        exact Or.inr (Or.inr ⟨by omega, ⟨S.card / d, by omega⟩⟩)
    · exact Or.inr (Or.inl hkS)
  obtain ⟨A, -, hAc⟩ := Finset.exists_subset_card_eq
    (show d + 1 ≤ (Finset.univ : Finset (Fin k)).card by simp; omega)
  have hAmem : A ∈ modUnivFamily k d :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by rw [hAc, Nat.add_mod_left])⟩
  have hUmem : (Finset.univ : Finset (Fin k)) ∈ modUnivFamily k d :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp)⟩
  rw [diamond_AP_PGIdentifiable_iff (by omega) (by omega) _ hSingle hOnly (Or.inl ⟨A, hAmem, hAc⟩)]
  constructor
  · rintro ⟨_, ⟨_, hc⟩ | ⟨hU, _⟩⟩
    · exact hc
    · exact absurd hUmem hU
  · intro hc
    exact ⟨⟨A, hAmem, hAc, hdk⟩, Or.inl ⟨hUmem, hc⟩⟩

/-- **Corollary (`diamond_oddUniv_PGIdentifiable_iff`).** For every `k ≥ 3`, all odd-size
branch sets together with `univ` identify `P(E)` iff `k` is even. -/
theorem diamond_oddUniv_PGIdentifiable_iff {k : ℕ} (hk : 3 ≤ k) :
    PGIdentifiable (diamondGraph k) (diamondPremises k (modUnivFamily k 2)) {vE k} ∅ ↔
      Even k := by
  by_cases he : Even k
  · have hk4 : 2 + 1 < k := by
      rcases he with ⟨r, hr⟩
      omega
    refine iff_of_true ((diamond_modUniv_PGIdentifiable_iff le_rfl hk4).mpr ?_) he
    exact Or.inl (even_iff_two_dvd.mp he)
  · refine iff_of_false ?_ he
    have hodd : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    refine diamond_not_PGIdentifiable_of_mod_dvd k 2 (by omega) le_rfl _ ?_
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with hm | hkS
    · exact hm
    · rw [hkS, hodd]

end APClass

/-! ## Symmetric (size-set) AP families: a `Primrec` decider on list parameters -/

section SymmetricAP

/-- The symmetric family `ℱ_L = {S ⊆ Fin k : |S| ∈ L}` of a list `L` of sizes. -/
def symFamily (k : ℕ) (L : List ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun S => S.card ∈ L)

/-- Decider on the parameters `(k, d, L)`; it only uses `List.any`, `=`, `<` and `critB`. -/
def symDecide (k d : ℕ) (L : List ℕ) : Bool :=
  apNum k d (L.any (fun x => decide (x = k)))
    (L.any (fun x => decide (x = d + 1)) && decide (d + 1 < k))

/-- **`symDecide` is primitive recursive** on `ℕ × ℕ × List ℕ`. -/
theorem symDecide_primrec :
    Primrec (fun p : ℕ × ℕ × List ℕ => symDecide p.1 p.2.1 p.2.2) := by
  have hk : Primrec (fun p : ℕ × ℕ × List ℕ => p.1) := Primrec.fst
  have hd : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hL : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hd1 : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.1 + 1) :=
    Primrec.nat_add.comp hd (Primrec.const 1)
  have hU : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.2.any (fun x => decide (x = p.1))) :=
    Primrec.list_any hL ((Primrec.eq (α := ℕ)).decide.comp Primrec.snd (hk.comp Primrec.fst))
  have hM0 : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.2.any (fun x => decide (x = p.2.1 + 1))) :=
    Primrec.list_any hL ((Primrec.eq (α := ℕ)).decide.comp Primrec.snd (hd1.comp Primrec.fst))
  have hlt : Primrec (fun p : ℕ × ℕ × List ℕ => decide (p.2.1 + 1 < p.1)) :=
    Primrec.nat_lt.decide.comp hd1 hk
  have hM : Primrec (fun p : ℕ × ℕ × List ℕ =>
      p.2.2.any (fun x => decide (x = p.2.1 + 1)) && decide (p.2.1 + 1 < p.1)) :=
    Primrec.and.comp hM0 hlt
  exact (apNum_primrec.comp (Primrec.pair hk (Primrec.pair hd (Primrec.pair hU hM)))).of_eq
    fun p => rfl

theorem symDecide_computable :
    Computable (fun p : ℕ × ℕ × List ℕ => symDecide p.1 p.2.1 p.2.2) :=
  symDecide_primrec.to_comp

private theorem any_eq_decide_mem (L : List ℕ) (a : ℕ) :
    L.any (fun x => decide (x = a)) = decide (a ∈ L) := by
  rw [Bool.eq_iff_iff]
  simp

/-- **HEADLINE THEOREM C (`diamond_symAP_PGIdentifiable_iff`).** Let `k ≥ 1`, `d ≥ 1`, and let
`L` be a list of sizes with `1 ∈ L`, such that every size `x ∈ L` with `x ≤ k` is `1`, `k`,
or `≥ d + 1` and `≡ 1 (mod d)`, and either `d + 1 ∈ L` or `L` has no middle size `≤ k`.
Then `ℱ_L = {S : |S| ∈ L}` identifies `P(E)` iff `symDecide k d L = true`, and
`symDecide` is `Primrec` (`symDecide_primrec`). -/
theorem diamond_symAP_PGIdentifiable_iff {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (L : List ℕ)
    (h1 : 1 ∈ L)
    (hOnlyL : ∀ x ∈ L, x ≤ k → x = 1 ∨ x = k ∨ (d + 1 ≤ x ∧ d ∣ (x - 1)))
    (hMinL : d + 1 ∈ L ∨ ∀ x ∈ L, x ≤ k → x = 1 ∨ x = k) :
    PGIdentifiable (diamondGraph k) (diamondPremises k (symFamily k L)) {vE k} ∅ ↔
      symDecide k d L = true := by
  have hmem : ∀ S : Finset (Fin k), S ∈ symFamily k L ↔ S.card ∈ L := fun S => by
    simp [symFamily]
  have hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ symFamily k L := fun i => by
    rw [hmem, Finset.card_singleton]; exact h1
  have hOnly : APOnly k d (symFamily k L) := fun S hS =>
    hOnlyL S.card ((hmem S).mp hS) (card_le_k S)
  have hexists : ∀ c, c ≤ k → ∃ A : Finset (Fin k), A.card = c := fun c hc => by
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
      (show c ≤ (Finset.univ : Finset (Fin k)).card by simpa using hc)
    exact ⟨A, hA⟩
  have hMin : APMin k d (symFamily k L) := by
    rcases hMinL with hdL | hall
    · by_cases hle : d + 1 ≤ k
      · obtain ⟨A, hA⟩ := hexists (d + 1) hle
        exact Or.inl ⟨A, (hmem A).mpr (by rw [hA]; exact hdL), hA⟩
      · refine Or.inr fun S hS => ?_
        have hSk := card_le_k S
        rcases hOnly S hS with h | h | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · omega
    · exact Or.inr fun S hS => hall S.card ((hmem S).mp hS) (card_le_k S)
  rw [diamond_AP_PGIdentifiable_iff hk hd _ hSingle hOnly hMin]
  have hMid : HasMid k d (symFamily k L) ↔ d + 1 ∈ L ∧ d + 1 < k := by
    constructor
    · rintro ⟨A, hA, hAc, hlt⟩
      exact ⟨hAc ▸ (hmem A).mp hA, hlt⟩
    · rintro ⟨hdL, hlt⟩
      obtain ⟨A, hA⟩ := hexists (d + 1) (by omega)
      exact ⟨A, (hmem A).mpr (by rw [hA]; exact hdL), hA, hlt⟩
  have hUniv : (Finset.univ : Finset (Fin k)) ∈ symFamily k L ↔ k ∈ L := by
    rw [hmem, Finset.card_univ, Fintype.card_fin]
  unfold symDecide
  rw [any_eq_decide_mem, any_eq_decide_mem, apNum_eq_true_iff, critB_eq_true_iff, hMid, hUniv]
  simp only [Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]

end SymmetricAP

/-! ## Part 3. The certificate-covered class -/

section CoveredClass

/-- The AP condition (with an existential step `d`). -/
def APCond (k : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  (∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) ∧ ∃ d, 1 ≤ d ∧ APOnly k d ℱ ∧ APMin k d ℱ

/-- The certificate-covered class: AP, or a positive certificate, or one of the library's
negative obstructions (`mod_dvd`, `mod_s1_univ`, `minSize`, `large_m`). -/
def Covered (k : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  APCond k ℱ ∨ PosCert k ℱ ∨
  (∃ d, 2 ≤ d ∧ ∀ S ∈ ℱ, S.card % d = 1 % d) ∨
  (∃ s₁ d : ℕ, 2 ≤ d ∧ ¬ ((d : ℤ) ∣ (s₁ : ℤ)) ∧ ¬ ((d : ℤ) ∣ (k : ℤ)) ∧
    ¬ ((d : ℤ) ∣ (2 * (k : ℤ) - (s₁ : ℤ))) ∧
    ∀ S ∈ ℱ, S.card = k ∨ (d : ℤ) ∣ ((S.card : ℤ) - (s₁ : ℤ))) ∨
  (∃ s, 1 ≤ s ∧ k < 3 * s ∧ ∀ S ∈ ℱ, s ≤ S.card) ∨
  (∃ m, m < k ∧ 2 * k + 2 ≤ 3 * m ∧ ∀ S ∈ ℱ, S.card = 1 ∨ S.card = m ∨ S.card = k)

/-- **HEADLINE THEOREM D (`diamond_covered_PGIdentifiable_iff`).** On the covered class the
positive certificate is exact: `PGIdentifiable ↔ PosCert k ℱ`. -/
theorem diamond_covered_PGIdentifiable_iff {k : ℕ} (hk : 1 ≤ k) (ℱ : Finset (Finset (Fin k)))
    (hCov : Covered k ℱ) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔ PosCert k ℱ := by
  refine ⟨fun hID => ?_, posCert_sound⟩
  rcases hCov with ⟨hS, d, hd, hO, hM⟩ | hP | ⟨d, hd2, hmod⟩ |
      ⟨s₁, d, hd, h1, h2, h3, hF⟩ | ⟨s, hs, hlt, hF⟩ | ⟨m, hm, h3m, hF⟩
  · exact ap_rhs_posCert hd hS ((diamond_AP_PGIdentifiable_iff hk hd ℱ hS hO hM).mp hID)
  · exact hP
  · exact absurd hID (diamond_not_PGIdentifiable_of_mod_dvd k d hk hd2 ℱ hmod)
  · exact absurd hID (diamond_mod_s1_univ_not_PGIdentifiable hk hd h1 h2 h3 ℱ hF)
  · exact absurd hID (diamond_minSize_not_PGIdentifiable hk hs hlt ℱ hF)
  · exact absurd hID (diamond_large_m_univ_not_PGIdentifiable k m hm h3m ℱ hF)

/-- Specification of a covered diamond instance. -/
structure DiamondCovSpec where
  k : ℕ
  hk : 1 ≤ k
  ℱ : Finset (Finset (Fin k))
  hCov : Covered k ℱ

def DiamondCovSpec.toPGInstance (s : DiamondCovSpec) : PGInstance where
  n := s.k + 2
  m := 0
  G := diamondG0 s.k
  𝒟 := diamondPremises s.k s.ℱ
  X := {vE s.k}
  Y := ∅

/-- Explicit computable decider on the covered class (no `Classical`). -/
def diamondCovDecide (s : DiamondCovSpec) : Bool := posCert s.k s.ℱ

theorem diamondCovDecide_iff (s : DiamondCovSpec) :
    PGIdentifiableInst s.toPGInstance ↔ diamondCovDecide s = true := by
  unfold PGIdentifiableInst DiamondCovSpec.toPGInstance diamondCovDecide posCert
  dsimp only
  rw [diamondG0_iff, decide_eq_true_iff]
  exact diamond_covered_PGIdentifiable_iff s.hk s.ℱ s.hCov

/-- The AP class embeds in the covered class, preserving the instance. -/
def DiamondAPSpec.toCov (s : DiamondAPSpec) : DiamondCovSpec where
  k := s.k
  hk := s.hk
  ℱ := s.ℱ
  hCov := Or.inl ⟨s.hSingle, s.d, s.hd, s.hOnly, s.hMin⟩

theorem DiamondAPSpec_toCov_toPGInstance (s : DiamondAPSpec) :
    s.toCov.toPGInstance = s.toPGInstance := rfl

theorem diamondCovDecide_toCov (s : DiamondAPSpec) :
    diamondCovDecide s.toCov = diamondAPDecide s := by
  rw [Bool.eq_iff_iff, ← diamondAPDecide_iff, ← diamondCovDecide_iff,
    DiamondAPSpec_toCov_toPGInstance]

end CoveredClass

end TCDiamondDecideExt
end Causality
