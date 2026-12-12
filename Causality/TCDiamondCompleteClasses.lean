import Causality.TCDiamondCodeCalculus

/-!
# Complete Unbounded-Arity Diamond Classes on `PGCode`, Full `PosCert` Calculus, and `Primrec` `vBS` Refuter
(`TCDiamondCompleteClasses`)

This module extends `TCDiamondCodeCalculus` (Module #109) and completes the `PGCode`-level
computability packaging of `TCDiamondDecideExt` (Module #104), together with a general
primitive recursive Vector-Box-Shift (`vBS`) refutation checker valid for every arity `k ≥ 1`.

## Headline Results (zero `sorry`, zero `native_decide`, standard axioms only)
1. **Complete `Primrec` implementation of all four `PosCert` clauses on raw `PGCode` lists:**
   - `coprimeB_primrec` / `coprimeB_eq_true_iff` (bounded divisor search, no `Primrec` gcd needed);
   - `allSubsetsL_primrec` / `exists_mem_allSubsetsL` (bitmask enumeration of all `2^k` subsets);
   - `posCertL_primrec` / `posCertL_iff : posCertL k F = true ↔ PosCert k (famOf k F)`.
2. **Exact `Primrec` recognizers for the unbounded-arity `AP` and `Covered` diamond classes on `PGCode`:**
   - `negModS1UnivL_primrec` / `negModS1UnivL_iff`, `apCondL_primrec` / `apCondL_iff`,
     `coveredL_primrec` / `coveredL_iff`;
   - `IsDiamondAPCode`, `IsDiamondCovCode`, with `ComputablePred` proofs.
3. **Full sound r.e. calculus, unbounded-arity `CompleteOn`, and unconditional `Δ₁⁰` decidability:**
   - `diamondFullCalculus : SoundRECalculus` (`posCertL` (all 4 clauses) + all 20 `DupBlockOpSwap`
     path moves), extending `diamondCodeCalculus` and `dupPathCalculus`;
   - `diamondFullCalculus_completeOn_cov : CompleteOn diamondFullCalculus IsDiamondCovCode`;
   - `diamondFullCalculus_completeOn_ap : CompleteOn diamondFullCalculus IsDiamondAPCode`;
   - `diamondCov_isDelta01 : IsDelta01 (fun c => IsDiamondCovCode c ∧ PGIdentifiableCode c)`
     (unconditional, no `TSOracle`), and `diamondAP_isDelta01`;
   - `diamondCheck3Full : PGCode → Option Bool` (`Primrec`, sound both ways, and complete on
     `IsDiamondCovCode`).
4. **General `Primrec` Vector-Box-Shift (`vBS`) refutation checker on `PGCode` for all `k ≥ 1`:**
   - `vbsRefuteCheck_primrec : Primrec₂ vbsRefuteCheck`;
   - `vbsRefuteCheck_sound : vbsRefuteCheck c code = true → ¬ PGIdentifiableCode c`
     (via `TCDiamondGeneral.vectorBoxShift_not_PGIdentifiable`).
-/

set_option autoImplicit false

namespace Causality
namespace TCDiamondCompleteClasses

open TCInfiniteHierarchy TCFourierObstruction TCHorizonComputable TCDichotomyAndLinearGenInv
open TCDiamondDecideExt TCDiamondCodeCalculus TCDiamondGeneral TCBoxShiftGeneral
open TCComputabilityRestored TCGroupGaugeObstruction TCSwapProj

/-! ## 1. Primitive recursive helpers: `coprimeB`, `allSubsetsL`, `memFL` -/

section Helpers

/-- Exact `Primrec` coprimality test on `ℕ`: no common divisor `d ≥ 2` in `range (a + b + 3)`. -/
def coprimeB (a b : ℕ) : Bool :=
  !(List.range (a + b + 3)).any (fun d =>
    decide (2 ≤ d) && decide (a % d = 0) && decide (b % d = 0))

theorem coprimeB_eq_true_iff (a b : ℕ) : coprimeB a b = true ↔ Nat.Coprime a b := by
  simp only [coprimeB, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and]
  constructor
  · intro h
    rw [Nat.Coprime]
    by_contra hne
    have h2 : 2 ≤ Nat.gcd a b ∨ Nat.gcd a b = 0 := by omega
    rcases h2 with hge | h0
    · have hda : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
      have hdb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
      have hle : Nat.gcd a b < a + b + 3 := by
        by_cases ha : a = 0
        · subst ha
          rw [Nat.gcd_zero_left] at hge ⊢
          omega
        · have : Nat.gcd a b ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hda
          omega
      exact h (Nat.gcd a b) hle ⟨hge, Nat.mod_eq_zero_of_dvd hda⟩ (Nat.mod_eq_zero_of_dvd hdb)
    · have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
      have hb0 : b = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      subst ha0; subst hb0
      exact h 2 (by omega) ⟨le_rfl, rfl⟩ rfl
  · intro hcop d _ ⟨hd2, hda⟩ hdb
    have hd : d ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hda) (Nat.dvd_of_mod_eq_zero hdb)
    rw [hcop] at hd
    have := Nat.le_of_dvd Nat.one_pos hd
    omega

theorem primrec_coprimeB {α : Type} [Primcodable α] {a b : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) : Primrec fun x => coprimeB (a x) (b x) := by
  have hbound : Primrec fun x => a x + b x + 3 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp ha hb) (Primrec.const 3)
  exact Primrec.not.comp (Primrec.list_any (Primrec.list_range.comp hbound)
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.snd)
      (Primrec.eq.decide.comp (Primrec.nat_mod.comp (ha.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)))
      (Primrec.eq.decide.comp (Primrec.nat_mod.comp (hb.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))))

/-- Primitive recursive exponentiation `b ^ e` via `List.foldl` over `List.range e`. -/
theorem primrec_nat_pow {α : Type} [Primcodable α] {b e : α → ℕ}
    (hb : Primrec b) (he : Primrec e) : Primrec fun x => (b x) ^ (e x) := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.1 * p.1) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have h : Primrec (fun p : ℕ × ℕ => (List.range p.2).foldl (fun acc _ => acc * p.1) 1) :=
    Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) (Primrec.const 1) hstep
  exact (h.comp (Primrec.pair hb he)).of_eq fun x => by
    have hf : ∀ (acc : ℕ) (l : List ℕ), l.foldl (fun a _ => a * b x) acc = acc * (b x) ^ l.length := by
      intro acc l
      induction l generalizing acc with
      | nil => simp
      | cons _ ys ih => simp [List.foldl_cons, ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
    rw [hf, List.length_range, one_mul]

/-- Subset of `{0, ..., k - 1}` decoded from bitmask `m`. -/
def maskToList (k m : ℕ) : List ℕ :=
  (List.range k).filter (fun i => decide ((m / 2 ^ i) % 2 = 1))

theorem primrec_maskToList {α : Type} [Primcodable α] {k m : α → ℕ}
    (hk : Primrec k) (hm : Primrec m) : Primrec fun x => maskToList (k x) (m x) := by
  exact primrec_list_filter (Primrec.list_range.comp hk)
    (Primrec.eq.decide.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (hm.comp Primrec.fst)
          (primrec_nat_pow (Primrec.const 2) Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1))

/-- Enumeration of all `2^k` subsets of `{0, ..., k - 1}` as sorted lists. -/
def allSubsetsL (k : ℕ) : List (List ℕ) :=
  (List.range (2 ^ k)).map (maskToList k)

theorem primrec_allSubsetsL {α : Type} [Primcodable α] {k : α → ℕ}
    (hk : Primrec k) : Primrec fun x => allSubsetsL (k x) :=
  Primrec.list_map (Primrec.list_range.comp (primrec_nat_pow (Primrec.const 2) hk))
    (primrec_maskToList (hk.comp Primrec.fst) Primrec.snd)

/-- Bitmask encoding of a `Finset (Fin k)`. -/
def finsetMask {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

private theorem card_finset_le {k : ℕ} (S : Finset (Fin k)) : S.card ≤ k := by
  simpa using S.card_le_univ

private theorem sum_pow2_lt (k : ℕ) (S : Finset (Fin k)) :
    finsetMask S < 2 ^ k := by
  have hle : finsetMask S ≤ ∑ i : Fin k, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum : ∀ n, (∑ i : Fin n, 2 ^ i.val) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Nat.pow_succ, Nat.mul_two]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  have := hsum k
  omega

private theorem testBit_finsetMask {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    (finsetMask S / 2 ^ i.val) % 2 = if i ∈ S then 1 else 0 := by
  have hsplit : ∀ (T : Finset (Fin k)) (j : Fin k),
      ((∑ x ∈ T, 2 ^ x.val) / 2 ^ j.val) % 2 = if j ∈ T then 1 else 0 := by
    intro T j
    have hlow : (∑ x ∈ T.filter (fun x => x.val < j.val), 2 ^ x.val) < 2 ^ j.val := by
      have hsub : T.filter (fun x => x.val < j.val) ⊆
          Finset.univ.filter (fun x : Fin k => x.val < j.val) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have h1 : ∑ x ∈ T.filter (fun x => x.val < j.val), 2 ^ x.val ≤
          ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.val < j.val), 2 ^ x.val :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.val < j.val), 2 ^ x.val =
          ∑ x : Fin j.val, 2 ^ x.val := by
        refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun y _ => ⟨⟨y.val, lt_trans y.isLt j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)
          (fun _ _ => rfl)
      have h3 : ∀ n, (∑ x : Fin n, 2 ^ x.val) + 1 = 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc, Nat.pow_succ, Nat.mul_two]
          simp only [Fin.val_castSucc, Fin.val_last]
          omega
      have := h3 j.val
      omega
    have hhi_dvd : 2 ^ (j.val + 1) ∣ ∑ x ∈ T.filter (fun x => j.val < x.val), 2 ^ x.val := by
      refine Finset.dvd_sum fun x hx => ?_
      have hlt : j.val + 1 ≤ x.val := (Finset.mem_filter.mp hx).2
      exact Nat.pow_dvd_pow 2 hlt
    obtain ⟨q, hq⟩ := hhi_dvd
    have hpart : ∑ x ∈ T, 2 ^ x.val =
        (∑ x ∈ T.filter (fun x => x.val < j.val), 2 ^ x.val) +
        (if j ∈ T then 2 ^ j.val else 0) +
        (∑ x ∈ T.filter (fun x => j.val < x.val), 2 ^ x.val) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not T (fun x => x.val < j.val) (fun x => 2 ^ x.val)).symm
      rw [h1]
      have h2 := (Finset.sum_filter_add_sum_filter_not (T.filter (fun x => ¬ x.val < j.val))
        (fun x => x = j) (fun x => 2 ^ x.val)).symm
      rw [h2, ← add_assoc]
      congr 1
      · congr 1
        by_cases hj : j ∈ T
        · have hfilt : (T.filter (fun x => ¬ x.val < j.val)).filter (fun x => x = j) = {j} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, rfl⟩; rfl
            · rintro rfl; exact ⟨⟨hj, Nat.lt_irrefl _⟩, rfl⟩
          rw [hfilt, Finset.sum_singleton]
          simp only [hj, ↓reduceIte]
        · have hfilt : (T.filter (fun x => ¬ x.val < j.val)).filter (fun x => x = j) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨hxT, _⟩, rfl⟩; exact hj hxT
          rw [hfilt, Finset.sum_empty]
          simp only [hj, ↓reduceIte]
      · congr 1
        ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hxT, hnl⟩, hne⟩
          refine ⟨hxT, lt_of_le_of_ne (Nat.le_of_not_lt hnl) (fun h => hne (Fin.ext h.symm))⟩
        · rintro ⟨hxT, hgt⟩
          exact ⟨⟨hxT, Nat.not_lt.mpr (le_of_lt hgt)⟩, fun h => by subst h; exact Nat.lt_irrefl _ hgt⟩
    rw [hpart, hq, Nat.pow_succ]
    set low := ∑ x ∈ T.filter (fun x => x.val < j.val), 2 ^ x.val
    have hpos : 0 < 2 ^ j.val := Nat.pos_of_ne_zero (by positivity)
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceIte]
      have heq : low + 2 ^ j.val + 2 ^ j.val * 2 * q = low + 2 ^ j.val * (1 + 2 * q) := by ring
      rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
      omega
    · simp only [hj, ↓reduceIte, add_zero]
      have heq : low + 2 ^ j.val * 2 * q = low + 2 ^ j.val * (2 * q) := by ring
      rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
      omega
  exact hsplit S i

theorem codeFinset_maskToList_finsetMask {k : ℕ} (S : Finset (Fin k)) :
    codeFinset k (maskToList k (finsetMask S)) = S := by
  ext i
  rw [mem_codeFinset]
  simp only [maskToList, List.mem_filter, List.mem_range, decide_eq_true_eq, i.isLt, true_and]
  rw [testBit_finsetMask]
  by_cases hi : i ∈ S <;> simp [hi]

theorem exists_mem_allSubsetsL {k : ℕ} (S : Finset (Fin k)) :
    ∃ l ∈ allSubsetsL k, codeFinset k l = S :=
  ⟨maskToList k (finsetMask S),
   List.mem_map.mpr ⟨finsetMask S, List.mem_range.mpr (sum_pow2_lt k S), rfl⟩,
   codeFinset_maskToList_finsetMask S⟩

theorem memFL_iff {k : ℕ} {F : List (List ℕ)} {S : List ℕ} :
    memFL k F S = true ↔ codeFinset k S ∈ famOf k F := by
  constructor
  · exact memFL_spec
  · intro h
    obtain ⟨A, hA, hEq⟩ := mem_famOf_iff.mp h
    simp only [memFL, List.any_eq_true]
    exact ⟨A, hA, (setEqL_iff k A S).mpr hEq⟩

theorem all_singletons_iff {k : ℕ} {F : List (List ℕ)} :
    (List.range k).all (fun i => memFL k F [i]) = true ↔
      ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ famOf k F := by
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i
    have := memFL_iff.mp (h i.val i.isLt)
    rwa [codeFinset_singleton] at this
  · intro h i hi
    have := h ⟨i, hi⟩
    rw [← codeFinset_singleton] at this
    exact memFL_iff.mpr this

theorem mem_univ_iff {k : ℕ} {F : List (List ℕ)} :
    memFL k F (List.range k) = true ↔ (Finset.univ : Finset (Fin k)) ∈ famOf k F := by
  rw [memFL_iff]
  have hu : codeFinset k (List.range k) = Finset.univ := by
    ext i; simp [mem_codeFinset, i.isLt]
  rw [hu]

end Helpers

/-! ## 2. Complete `Primrec` `PosCert` (all 4 clauses), `negModS1UnivL`, `APCond`, and `Covered` -/

section CompleteCriteria

/-- `PosCert` clause 1 (exact iff version; reuses `posCert1L` from Module #109). -/
theorem posCert1L_iff {k : ℕ} {F : List (List ℕ)} :
    posCert1L k F = true ↔
      (∀ i : Fin k, ({i} : Finset (Fin k)) ∈ famOf k F) ∧
      (Finset.univ : Finset (Fin k)) ∈ famOf k F ∧
      ∃ S ∈ famOf k F, 2 ≤ S.card ∧ S.card < k ∧ critB k S.card = true := by
  simp only [posCert1L, Bool.and_eq_true, all_singletons_iff, mem_univ_iff, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hs, hu⟩, l, hl, ⟨h2, hlt⟩, hc⟩
    exact ⟨hs, hu, codeFinset k l, mem_famOf_iff.mpr ⟨l, hl, rfl⟩,
      by rw [card_codeFinset]; exact h2, by rw [card_codeFinset]; exact hlt,
      by rw [card_codeFinset]; exact hc⟩
  · rintro ⟨hs, hu, S, hS, h2, hlt, hc⟩
    obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
    rw [card_codeFinset] at h2 hlt hc
    exact ⟨⟨hs, hu⟩, l, hl, ⟨h2, hlt⟩, hc⟩

/-- `PosCert` clause 2: all singletons plus a disjoint coprime pair `S₁, S₂ ∈ F`. -/
def posCert2L (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range k).all (fun i => memFL k F [i]) &&
    F.any (fun l₁ => F.any (fun l₂ =>
      disjL k l₁ l₂ &&
      decide (1 ≤ codeCard k l₁) && decide (1 ≤ codeCard k l₂) &&
      decide (3 ≤ codeCard k l₁ + codeCard k l₂) &&
      coprimeB (codeCard k l₁ - 1) (codeCard k l₂ - 1)))

theorem posCert2L_iff {k : ℕ} {F : List (List ℕ)} :
    posCert2L k F = true ↔
      (∀ i : Fin k, ({i} : Finset (Fin k)) ∈ famOf k F) ∧
      ∃ S₁ ∈ famOf k F, ∃ S₂ ∈ famOf k F, Disjoint S₁ S₂ ∧
        1 ≤ S₁.card ∧ 1 ≤ S₂.card ∧ 3 ≤ S₁.card + S₂.card ∧
        Nat.Coprime (S₁.card - 1) (S₂.card - 1) := by
  simp only [posCert2L, Bool.and_eq_true, all_singletons_iff, List.any_eq_true,
    decide_eq_true_eq, disjL_iff, coprimeB_eq_true_iff]
  constructor
  · rintro ⟨hs, l₁, hl₁, l₂, hl₂, ⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, hc⟩⟩
    refine ⟨hs, codeFinset k l₁, mem_famOf_iff.mpr ⟨l₁, hl₁, rfl⟩,
      codeFinset k l₂, mem_famOf_iff.mpr ⟨l₂, hl₂, rfl⟩, hd, ?_, ?_, ?_, ?_⟩ <;>
      simpa only [card_codeFinset]
  · rintro ⟨hs, S₁, hS₁, S₂, hS₂, hd, h1, h2, h3, hc⟩
    obtain ⟨l₁, hl₁, rfl⟩ := mem_famOf_iff.mp hS₁
    obtain ⟨l₂, hl₂, rfl⟩ := mem_famOf_iff.mp hS₂
    simp only [card_codeFinset] at h1 h2 h3 hc
    exact ⟨hs, l₁, hl₁, l₂, hl₂, ⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, hc⟩⟩

/-- `PosCert` clause 3: full `≥ s` layer with `1 ≤ s`, `3s ≤ k`. -/
def posCert3L (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range (k + 1)).any (fun s =>
    decide (1 ≤ s) && decide (3 * s ≤ k) &&
    (allSubsetsL k).all (fun l => !decide (s ≤ codeCard k l) || memFL k F l))

theorem posCert3L_iff {k : ℕ} {F : List (List ℕ)} :
    posCert3L k F = true ↔
      ∃ s ∈ Finset.range (k + 1), 1 ≤ s ∧ 3 * s ≤ k ∧
        ∀ S : Finset (Fin k), s ≤ S.card → S ∈ famOf k F := by
  simp only [posCert3L, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    memFL_iff, Finset.mem_range]
  constructor
  · rintro ⟨s, hs, ⟨h1, h3⟩, hall⟩
    refine ⟨s, hs, h1, h3, fun S hS => ?_⟩
    obtain ⟨l, hl, rfl⟩ := exists_mem_allSubsetsL S
    rcases hall l hl with hnot | hmem
    · exact absurd (by rwa [← card_codeFinset]) hnot
    · exact hmem
  · rintro ⟨s, hs, h1, h3, hall⟩
    refine ⟨s, hs, ⟨h1, h3⟩, fun l _ => ?_⟩
    by_cases h : s ≤ codeCard k l
    · exact Or.inr (hall (codeFinset k l) (by rwa [card_codeFinset]))
    · exact Or.inl h

/-- `PosCert` clause 4: unbounded-round `OpSwap` family `{1, 3t+2, 4t+2}` on `k = 5t+1`. -/
def posCert4L (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range (k + 1)).any (fun t =>
    decide (3 ≤ t) && decide (k = 5 * t + 1) &&
    (allSubsetsL k).all (fun l =>
      !(decide (codeCard k l = 1) || decide (codeCard k l = 3 * t + 2) ||
        decide (codeCard k l = 4 * t + 2)) || memFL k F l))

theorem posCert4L_iff {k : ℕ} {F : List (List ℕ)} :
    posCert4L k F = true ↔
      ∃ t ∈ Finset.range (k + 1), 3 ≤ t ∧ k = 5 * t + 1 ∧
        ∀ S : Finset (Fin k), (S.card = 1 ∨ S.card = 3 * t + 2 ∨ S.card = 4 * t + 2) →
          S ∈ famOf k F := by
  simp only [posCert4L, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq, memFL_iff, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, ⟨h3, hk⟩, hall⟩
    refine ⟨t, ht, h3, hk, fun S hS => ?_⟩
    obtain ⟨l, hl, rfl⟩ := exists_mem_allSubsetsL S
    rcases hall l hl with ⟨⟨h1, h2⟩, h4⟩ | hmem
    · rw [card_codeFinset] at hS
      rcases hS with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h4
    · exact hmem
  · rintro ⟨t, ht, h3, hk, hall⟩
    refine ⟨t, ht, ⟨h3, hk⟩, fun l _ => ?_⟩
    by_cases h : codeCard k l = 1 ∨ codeCard k l = 3 * t + 2 ∨ codeCard k l = 4 * t + 2
    · exact Or.inr (hall (codeFinset k l) (by rwa [card_codeFinset]))
    · push Not at h
      exact Or.inl ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- **Full `PosCert` check (all 4 clauses) on raw `PGCode` lists.** -/
def posCertL (k : ℕ) (F : List (List ℕ)) : Bool :=
  posCert1L k F || posCert2L k F || posCert3L k F || posCert4L k F

theorem posCertL_iff {k : ℕ} {F : List (List ℕ)} :
    posCertL k F = true ↔ PosCert k (famOf k F) := by
  simp only [posCertL, PosCert, Bool.or_eq_true, posCert1L_iff, posCert2L_iff, posCert3L_iff,
    posCert4L_iff, or_assoc]

/-- Negative obstruction `mod_s1_univ` (`diamond_mod_s1_univ_not_PGIdentifiable`) on raw lists. -/
def negModS1UnivL (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range (k + 1)).any (fun s₁ =>
    (List.range (2 * k + 2)).any (fun d =>
      decide (2 ≤ d) &&
      !decide (s₁ % d = 0) &&
      !decide (k % d = 0) &&
      !decide ((2 * k - s₁) % d = 0) &&
      F.all (fun l => decide (codeCard k l = k) || decide (codeCard k l % d = s₁ % d))))

private theorem int_dvd_sub_iff_mod_eq (d a b : ℕ) :
    ((d : ℤ) ∣ ((a : ℤ) - (b : ℤ))) ↔ a % d = b % d := by
  rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_mod, ← Int.natCast_mod]
  exact Int.ofNat_inj.trans eq_comm

theorem negModS1UnivL_iff {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)} :
    negModS1UnivL k F = true ↔
      ∃ s₁ d : ℕ, 2 ≤ d ∧ ¬ ((d : ℤ) ∣ (s₁ : ℤ)) ∧ ¬ ((d : ℤ) ∣ (k : ℤ)) ∧
        ¬ ((d : ℤ) ∣ (2 * (k : ℤ) - (s₁ : ℤ))) ∧
        ∀ S ∈ famOf k F, S.card = k ∨ (d : ℤ) ∣ ((S.card : ℤ) - (s₁ : ℤ)) := by
  simp only [negModS1UnivL, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · rintro ⟨s₁, hs₁, d, _, ⟨⟨⟨⟨hd2, hs1m⟩, hkm⟩, h2km⟩, hall⟩⟩
    refine ⟨s₁, d, hd2, ?_, ?_, ?_, ?_⟩
    · exact fun h => hs1m (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp h))
    · exact fun h => hkm (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp h))
    · intro h
      have hcast : (2 * (k : ℤ) - (s₁ : ℤ)) = ((2 * k - s₁ : ℕ) : ℤ) := by omega
      rw [hcast] at h
      exact h2km (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp h))
    · intro S hS
      obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
      rw [card_codeFinset]
      rcases hall l hl with hkEq | hmod
      · exact Or.inl hkEq
      · exact Or.inr ((int_dvd_sub_iff_mod_eq d (codeCard k l) s₁).mpr hmod)
  · rintro ⟨s₁, d, hd2, hs1d, hkd, h2kd, hall⟩
    have hs1_nz : s₁ % d ≠ 0 := fun h => hs1d (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
    have hk_nz : k % d ≠ 0 := fun h => hkd (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
    by_cases hle_s : s₁ % d ≤ k
    · by_cases hd_small : d < 2 * k + 2
      · refine ⟨s₁ % d, by omega, d, hd_small, ⟨⟨⟨⟨hd2, ?_⟩, hk_nz⟩, ?_⟩, ?_⟩⟩
        · rwa [Nat.mod_mod]
        · intro h0
          have hdvd : (d : ℤ) ∣ ((2 * k - s₁ % d : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h0)
          have hsub : (2 * (k : ℤ) - (s₁ : ℤ)) = ((2 * k - s₁ % d : ℕ) : ℤ) - (d : ℤ) * (s₁ / d : ℕ) := by
            have hdiv := Nat.div_add_mod s₁ d
            omega
          rw [hsub] at h2kd
          exact h2kd (dvd_sub hdvd (dvd_mul_right _ _))
        · intro l hl
          have hS := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
          rw [card_codeFinset] at hS
          rcases hS with hkEq | hdv
          · exact Or.inl hkEq
          · right
            rw [Nat.mod_mod]
            exact (int_dvd_sub_iff_mod_eq d (codeCard k l) s₁).mp hdv
      · -- `d ≥ 2 * k + 2`, so every non-`k` set in `F` has size literally `s₁ % d`!
        refine ⟨s₁ % d, by omega, 2 * k + 1, by omega, ⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · rw [Nat.mod_eq_of_lt (by omega)]; exact hs1_nz
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · intro l hl
          have hS := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
          have hle_c : codeCard k l ≤ k := by rw [← card_codeFinset]; exact card_finset_le _
          rw [card_codeFinset] at hS
          rcases hS with hkEq | hdv
          · exact Or.inl hkEq
          · right
            have hmod := (int_dvd_sub_iff_mod_eq d (codeCard k l) s₁).mp hdv
            rw [Nat.mod_eq_of_lt (by omega)] at hmod
            rw [hmod]
    · -- `s₁ % d > k`, so `d > k` and EVERY `S ∈ F` has `S.card = k`!
      refine ⟨1, by omega, 2 * k + 1, by omega, ⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · intro l hl
        have hS := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
        have hle_c : codeCard k l ≤ k := by rw [← card_codeFinset]; exact card_finset_le _
        rw [card_codeFinset] at hS
        rcases hS with hkEq | hdv
        · exact Or.inl hkEq
        · exfalso
          have hmod := (int_dvd_sub_iff_mod_eq d (codeCard k l) s₁).mp hdv
          have hd_gt : k < d := lt_of_lt_of_le (Nat.lt_of_not_ge hle_s) (le_of_lt (Nat.mod_lt s₁ (by omega)))
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega

theorem negModS1UnivL_sound {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)}
    (h : negModS1UnivL k F = true) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k (famOf k F)) {vE k} ∅ := by
  obtain ⟨s₁, d, hd2, h1, h2, h3, hall⟩ := (negModS1UnivL_iff hk).mp h
  exact diamond_mod_s1_univ_not_PGIdentifiable hk hd2 h1 h2 h3 _ hall

theorem negModL_iff {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)} :
    negModL k F = true ↔ ∃ d, 2 ≤ d ∧ ∀ S ∈ famOf k F, S.card % d = 1 % d := by
  simp only [negModL, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨d, _, hd2, hall⟩
    refine ⟨d, hd2, fun S hS => ?_⟩
    obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
    rw [card_codeFinset]; exact hall l hl
  · rintro ⟨d, hd2, hall⟩
    by_cases hlt : d < k + 2
    · refine ⟨d, hlt, hd2, fun l hl => ?_⟩
      have := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
      rwa [card_codeFinset] at this
    · refine ⟨k + 1, by omega, by omega, fun l hl => ?_⟩
      have h1 := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
      have hle_c : (codeFinset k l).card ≤ k := card_finset_le _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      rw [card_codeFinset] at h1
      rw [h1]

theorem negMinL_iff {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)} :
    negMinL k F = true ↔ ∃ s, 1 ≤ s ∧ k < 3 * s ∧ ∀ S ∈ famOf k F, s ≤ S.card := by
  simp only [negMinL, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, ⟨hs, hlt⟩, hall⟩
    refine ⟨s, hs, hlt, fun S hS => ?_⟩
    obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
    rw [card_codeFinset]; exact hall l hl
  · rintro ⟨s, hs, hlt, hall⟩
    by_cases hle : s ≤ k
    · refine ⟨s, by omega, ⟨hs, hlt⟩, fun l hl => ?_⟩
      have := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
      rwa [card_codeFinset] at this
    · refine ⟨k, by omega, ⟨hk, by omega⟩, fun l hl => ?_⟩
      have h1 := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
      have hle_c : (codeFinset k l).card ≤ k := card_finset_le _
      omega

theorem negLargeL_iff {k : ℕ} {F : List (List ℕ)} :
    negLargeL k F = true ↔
      ∃ m, m < k ∧ 2 * k + 2 ≤ 3 * m ∧
        ∀ S ∈ famOf k F, S.card = 1 ∨ S.card = m ∨ S.card = k := by
  simp only [negLargeL, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, h3, hall⟩
    refine ⟨m, hm, h3, fun S hS => ?_⟩
    obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
    rw [card_codeFinset]
    rcases hall l hl with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro ⟨m, hm, h3, hall⟩
    refine ⟨m, hm, h3, fun l hl => ?_⟩
    have h1 := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
    rw [card_codeFinset] at h1
    rcases h1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Exact `Primrec` test for `APCond k (famOf k F)`. -/
def apCondL (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range k).all (fun i => memFL k F [i]) &&
    (List.range (k + 2)).any (fun d =>
      decide (1 ≤ d) &&
      F.all (fun l =>
        decide (codeCard k l = 1) || decide (codeCard k l = k) ||
          (decide (d + 1 ≤ codeCard k l) && decide ((codeCard k l - 1) % d = 0))) &&
      (F.any (fun l => decide (codeCard k l = d + 1)) ||
        F.all (fun l => decide (codeCard k l = 1) || decide (codeCard k l = k))))

theorem apCondL_iff {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)} :
    apCondL k F = true ↔ APCond k (famOf k F) := by
  unfold apCondL APCond APOnly APMin
  rw [Bool.and_eq_true, all_singletons_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hsing, d, _, ⟨hd1, honly⟩, hmin⟩
    refine ⟨hsing, d, hd1, fun S hS => ?_, ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
      rw [card_codeFinset]
      rcases honly l hl with (h1 | hkE) | ⟨hge, hmod⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl hkE)
      · exact Or.inr (Or.inr ⟨hge, Nat.dvd_of_mod_eq_zero hmod⟩)
    · rcases hmin with ⟨l, hl, hcard⟩ | hall
      · exact Or.inl ⟨codeFinset k l, mem_famOf_iff.mpr ⟨l, hl, rfl⟩, by rwa [card_codeFinset]⟩
      · refine Or.inr fun S hS => ?_
        obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
        rw [card_codeFinset]; exact hall l hl
  · rintro ⟨hsing, d, hd1, honly, hmin⟩
    refine ⟨hsing, ?_⟩
    rcases hmin with ⟨A, hA, hAc⟩ | hall
    · have hd_lt : d < k + 2 := by have := card_finset_le A; omega
      refine ⟨d, hd_lt, ⟨hd1, fun l hl => ?_⟩, Or.inl ?_⟩
      · have hS := honly (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
        rw [card_codeFinset] at hS
        rcases hS with h1 | hkE | ⟨hge, hdv⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr hkE)
        · exact Or.inr ⟨hge, Nat.mod_eq_zero_of_dvd hdv⟩
      · obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hA
        rw [card_codeFinset] at hAc
        exact ⟨l, hl, hAc⟩
    · refine ⟨1, by omega, ⟨le_rfl, fun l hl => ?_⟩, Or.inr fun l hl => ?_⟩
      · have hS := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
        rw [card_codeFinset] at hS
        rcases hS with h1 | hkE
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr hkE)
      · have hS := hall (codeFinset k l) (mem_famOf_iff.mpr ⟨l, hl, rfl⟩)
        rwa [card_codeFinset] at hS

/-- Exact `Primrec` test for `Covered k (famOf k F)`. -/
def coveredL (k : ℕ) (F : List (List ℕ)) : Bool :=
  apCondL k F || posCertL k F || negModL k F || negModS1UnivL k F || negMinL k F || negLargeL k F

theorem coveredL_iff {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)} :
    coveredL k F = true ↔ Covered k (famOf k F) := by
  simp only [coveredL, Covered, Bool.or_eq_true, apCondL_iff hk, posCertL_iff,
    negModL_iff hk, negModS1UnivL_iff hk, negMinL_iff hk, negLargeL_iff, or_assoc]

/-! ### `Primrec` proofs for Section 2 -/

section PrimrecSec2

variable {α : Type} [Primcodable α] {k : α → ℕ} {F : α → List (List ℕ)}

theorem primrec_posCert2L (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => posCert2L (k x) (F x) := by
  have hk2 : Primrec fun p : (α × List ℕ) × List ℕ => k p.1.1 :=
    hk.comp (Primrec.fst.comp Primrec.fst)
  have hl1 : Primrec fun p : (α × List ℕ) × List ℕ => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hl2 : Primrec fun p : (α × List ℕ) × List ℕ => p.2 := Primrec.snd
  have hc1 : Primrec fun p : (α × List ℕ) × List ℕ => codeCard (k p.1.1) p.1.2 :=
    primrec_codeCard hk2 hl1
  have hc2 : Primrec fun p : (α × List ℕ) × List ℕ => codeCard (k p.1.1) p.2 :=
    primrec_codeCard hk2 hl2
  exact Primrec.and.comp
    (Primrec.list_all (Primrec.list_range.comp hk)
      (primrec_memFL (hk.comp Primrec.fst) (hF.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
    (Primrec.list_any hF
      (Primrec.list_any (hF.comp Primrec.fst)
        (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
          (primrec_disjL hk2 hl1 hl2)
          (Primrec.nat_le.decide.comp (Primrec.const 1) hc1))
          (Primrec.nat_le.decide.comp (Primrec.const 1) hc2))
          (Primrec.nat_le.decide.comp (Primrec.const 3) (Primrec.nat_add.comp hc1 hc2)))
          (primrec_coprimeB (Primrec.nat_sub.comp hc1 (Primrec.const 1))
            (Primrec.nat_sub.comp hc2 (Primrec.const 1))))))

theorem primrec_posCert3L (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => posCert3L (k x) (F x) := by
  have hk2 : Primrec fun p : (α × ℕ) × List ℕ => k p.1.1 :=
    hk.comp (Primrec.fst.comp Primrec.fst)
  have hs2 : Primrec fun p : (α × ℕ) × List ℕ => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hc : Primrec fun p : (α × ℕ) × List ℕ => codeCard (k p.1.1) p.2 :=
    primrec_codeCard hk2 Primrec.snd
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp hk))
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_le.decide.comp (Primrec.const 1) Primrec.snd)
      (Primrec.nat_le.decide.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)
        (hk.comp Primrec.fst)))
      (Primrec.list_all (primrec_allSubsetsL (hk.comp Primrec.fst))
        (Primrec.or.comp
          (Primrec.not.comp (Primrec.nat_le.decide.comp hs2 hc))
          (primrec_memFL hk2 (hF.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))))

theorem primrec_posCert4L (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => posCert4L (k x) (F x) := by
  have hk2 : Primrec fun p : (α × ℕ) × List ℕ => k p.1.1 :=
    hk.comp (Primrec.fst.comp Primrec.fst)
  have ht2 : Primrec fun p : (α × ℕ) × List ℕ => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hc : Primrec fun p : (α × ℕ) × List ℕ => codeCard (k p.1.1) p.2 :=
    primrec_codeCard hk2 Primrec.snd
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp hk))
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_le.decide.comp (Primrec.const 3) Primrec.snd)
      (Primrec.eq.decide.comp (hk.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.snd) (Primrec.const 1))))
      (Primrec.list_all (primrec_allSubsetsL (hk.comp Primrec.fst))
        (Primrec.or.comp
          (Primrec.not.comp (Primrec.or.comp (Primrec.or.comp
            (Primrec.eq.decide.comp hc (Primrec.const 1))
            (Primrec.eq.decide.comp hc
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) ht2) (Primrec.const 2))))
            (Primrec.eq.decide.comp hc
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) ht2) (Primrec.const 2)))))
          (primrec_memFL hk2 (hF.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))))

theorem primrec_posCertL (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => posCertL (k x) (F x) :=
  Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (primrec_posCert1L hk hF) (primrec_posCert2L hk hF))
    (primrec_posCert3L hk hF)) (primrec_posCert4L hk hF)

theorem primrec_negModS1UnivL (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => negModS1UnivL (k x) (F x) := by
  have hk1 : Primrec fun p : (α × ℕ) × ℕ => k p.1.1 := hk.comp (Primrec.fst.comp Primrec.fst)
  have hs1 : Primrec fun p : (α × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hd1 : Primrec fun p : (α × ℕ) × ℕ => p.2 := Primrec.snd
  have hk2 : Primrec fun p : ((α × ℕ) × ℕ) × List ℕ => k p.1.1.1 :=
    hk1.comp Primrec.fst
  have hs2 : Primrec fun p : ((α × ℕ) × ℕ) × List ℕ => p.1.1.2 :=
    hs1.comp Primrec.fst
  have hd2 : Primrec fun p : ((α × ℕ) × ℕ) × List ℕ => p.1.2 :=
    hd1.comp Primrec.fst
  have hc : Primrec fun p : ((α × ℕ) × ℕ) × List ℕ => codeCard (k p.1.1.1) p.2 :=
    primrec_codeCard hk2 Primrec.snd
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp hk))
    (Primrec.list_any (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hk.comp Primrec.fst))
        (Primrec.const 2)))
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.nat_le.decide.comp (Primrec.const 2) hd1)
        (Primrec.not.comp (Primrec.eq.decide.comp (Primrec.nat_mod.comp hs1 hd1) (Primrec.const 0))))
        (Primrec.not.comp (Primrec.eq.decide.comp (Primrec.nat_mod.comp hk1 hd1) (Primrec.const 0))))
        (Primrec.not.comp (Primrec.eq.decide.comp
          (Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) hk1) hs1) hd1)
          (Primrec.const 0))))
        (Primrec.list_all (hF.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.or.comp
            (Primrec.eq.decide.comp hc hk2)
            (Primrec.eq.decide.comp (Primrec.nat_mod.comp hc hd2)
              (Primrec.nat_mod.comp hs2 hd2))))))

theorem primrec_apCondL (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => apCondL (k x) (F x) := by
  have hk2 : Primrec fun p : (α × ℕ) × List ℕ => k p.1.1 :=
    hk.comp (Primrec.fst.comp Primrec.fst)
  have hd2 : Primrec fun p : (α × ℕ) × List ℕ => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hc : Primrec fun p : (α × ℕ) × List ℕ => codeCard (k p.1.1) p.2 :=
    primrec_codeCard hk2 Primrec.snd
  exact Primrec.and.comp
    (Primrec.list_all (Primrec.list_range.comp hk)
      (primrec_memFL (hk.comp Primrec.fst) (hF.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
    (Primrec.list_any (Primrec.list_range.comp (Primrec.nat_add.comp hk (Primrec.const 2)))
      (Primrec.and.comp (Primrec.and.comp
        (Primrec.nat_le.decide.comp (Primrec.const 1) Primrec.snd)
        (Primrec.list_all (hF.comp Primrec.fst)
          (Primrec.or.comp (Primrec.or.comp
            (Primrec.eq.decide.comp hc (Primrec.const 1))
            (Primrec.eq.decide.comp hc hk2))
            (Primrec.and.comp
              (Primrec.nat_le.decide.comp (Primrec.succ.comp hd2) hc)
              (Primrec.eq.decide.comp
                (Primrec.nat_mod.comp (Primrec.nat_sub.comp hc (Primrec.const 1)) hd2)
                (Primrec.const 0))))))
        (Primrec.or.comp
          (Primrec.list_any (hF.comp Primrec.fst)
            (Primrec.eq.decide.comp hc (Primrec.succ.comp hd2)))
          (Primrec.list_all (hF.comp Primrec.fst)
            (Primrec.or.comp
              (Primrec.eq.decide.comp hc (Primrec.const 1))
              (Primrec.eq.decide.comp hc hk2))))))

theorem primrec_coveredL (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => coveredL (k x) (F x) :=
  Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (primrec_apCondL hk hF) (primrec_posCertL hk hF))
    (primrec_negModL hk hF)) (primrec_negModS1UnivL hk hF))
    (primrec_negMinL hk hF)) (primrec_negLargeL hk hF)

end PrimrecSec2

end CompleteCriteria

/-! ## 3. Full diamond calculus, unbounded-arity `CompleteOn`, and unconditional `Δ₁⁰` decidability -/

section FullCalculus

/-- Code-level predicate for arithmetic-progression diamonds (`APCond`). -/
def isDiamondAPCodeB (c : PGCode) : Bool :=
  isDiamondCodeB c && apCondL (c.1 - 2) (readF c)

def IsDiamondAPCode (c : PGCode) : Prop := isDiamondAPCodeB c = true

/-- Code-level predicate for certificate-covered diamonds (`Covered`). -/
def isDiamondCovCodeB (c : PGCode) : Bool :=
  isDiamondCodeB c && coveredL (c.1 - 2) (readF c)

def IsDiamondCovCode (c : PGCode) : Prop := isDiamondCovCodeB c = true

theorem isDiamondAPCodeB_primrec : Primrec isDiamondAPCodeB :=
  Primrec.and.comp isDiamondCodeB_primrec
    (primrec_apCondL (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)) readF_primrec)

theorem isDiamondCovCodeB_primrec : Primrec isDiamondCovCodeB :=
  Primrec.and.comp isDiamondCodeB_primrec
    (primrec_coveredL (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)) readF_primrec)

instance (c : PGCode) : Decidable (IsDiamondAPCode c) := by
  unfold IsDiamondAPCode; infer_instance

instance (c : PGCode) : Decidable (IsDiamondCovCode c) := by
  unfold IsDiamondCovCode; infer_instance

theorem isDiamondAPCode_computablePred : ComputablePred IsDiamondAPCode :=
  ⟨fun c => inferInstance, isDiamondAPCodeB_primrec.to_comp.of_eq fun c => by
    simp [IsDiamondAPCode]⟩

theorem isDiamondCovCode_computablePred : ComputablePred IsDiamondCovCode :=
  ⟨fun c => inferInstance, isDiamondCovCodeB_primrec.to_comp.of_eq fun c => by
    simp [IsDiamondCovCode]⟩

theorem isDiamondAPCode_imp_cov {c : PGCode} (h : IsDiamondAPCode c) : IsDiamondCovCode c := by
  simp only [IsDiamondAPCode, isDiamondAPCodeB, IsDiamondCovCode, isDiamondCovCodeB,
    Bool.and_eq_true] at h ⊢
  exact ⟨h.1, by simp [coveredL, h.2]⟩

/-- **Full diamond calculus (`diamondFullCalculus`)**: accepts any diamond code satisfying
any of the 4 `PosCert` clauses (`posCertL`, proof code ignored) OR accompanied by any valid
20-rule `DupBlockOpSwap` path certificate (`pathOK`). -/
def diamondFullCheck (c : PGCode) (code : ℕ) : Bool :=
  isDiamondCodeB c &&
    (posCertL (c.1 - 2) (readF c) || pathOK (c.1 - 2) (readF c) (certOf code))

theorem diamondFullCheck_primrec : Primrec₂ diamondFullCheck := by
  have hk : Primrec fun p : PGCode × ℕ => p.1.1 - 2 :=
    Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)
  exact Primrec.and.comp (isDiamondCodeB_primrec.comp Primrec.fst)
    (Primrec.or.comp (primrec_posCertL hk (readF_primrec.comp Primrec.fst))
      (primrec_pathOK hk (readF_primrec.comp Primrec.fst) (certOf_primrec.comp Primrec.snd)))

def diamondFullCalculus : SoundRECalculus where
  check := diamondFullCheck
  computable := diamondFullCheck_primrec.to_comp
  sound c code h := by
    simp only [diamondFullCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hc, hpos | hpath⟩ := h
    · have h3 := three_le_of_isDiamondCode hc
      rw [diamondCode_bridge c hc (c.1 - 2) (by omega), readFam_eq_famOf]
      exact posCert_sound (posCertL_iff.mp hpos)
    · exact PGIdentifiableCode_of_pathOK hc hpath

theorem diamondFullCalculus_extends_diamondCodeCalculus (c : PGCode) (code : ℕ)
    (h : diamondCodeCalculus.check c code = true) :
    diamondFullCalculus.check c code = true := by
  change diamondCodeCheck c code = true at h
  change diamondFullCheck c code = true
  simp only [diamondCodeCheck, diamondFullCheck, posCertL, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with ⟨hc, h1 | hp⟩
  · exact ⟨hc, Or.inl (Or.inl (Or.inl (Or.inl h1)))⟩
  · exact ⟨hc, Or.inr hp⟩

theorem diamondFullCalculus_extends_dupPathCalculus (c : PGCode) (code : ℕ)
    (h : dupPathCalculus.check c code = true) :
    diamondFullCalculus.check c code = true :=
  diamondFullCalculus_extends_diamondCodeCalculus c code (diamondCodeCalculus_extends c code h)

/-- **HEADLINE THEOREM 1 — Unbounded-arity Completeness on `IsDiamondCovCode`:**
`diamondFullCalculus` is complete on the entire unbounded-arity certificate-covered diamond
class `IsDiamondCovCode` (all `k ≥ 1`). -/
theorem diamondFullCalculus_completeOn_cov :
    CompleteOn diamondFullCalculus IsDiamondCovCode := by
  intro c hc hID
  simp only [IsDiamondCovCode, isDiamondCovCodeB, Bool.and_eq_true] at hc
  have h3 := three_le_of_isDiamondCode hc.1
  have hcov : Covered (c.1 - 2) (famOf (c.1 - 2) (readF c)) :=
    (coveredL_iff (by omega)).mp hc.2
  rw [diamondCode_bridge c hc.1 (c.1 - 2) (by omega), readFam_eq_famOf] at hID
  have hpos : PosCert (c.1 - 2) (famOf (c.1 - 2) (readF c)) :=
    (diamond_covered_PGIdentifiable_iff (by omega) _ hcov).mp hID
  refine ⟨0, ?_⟩
  change diamondFullCheck c 0 = true
  simp [diamondFullCheck, hc.1, posCertL_iff.mpr hpos]

/-- **HEADLINE THEOREM 2 — Unbounded-arity Completeness on `IsDiamondAPCode`:** -/
theorem diamondFullCalculus_completeOn_ap :
    CompleteOn diamondFullCalculus IsDiamondAPCode :=
  fun c hc hID => diamondFullCalculus_completeOn_cov c (isDiamondAPCode_imp_cov hc) hID

/-- Unconditional `Primrec` decider for `IsDiamondCovCode ∧ PGIdentifiableCode`. -/
def diamondCovDecideCode (c : PGCode) : Bool :=
  isDiamondCovCodeB c && posCertL (c.1 - 2) (readF c)

theorem diamondCovDecideCode_primrec : Primrec diamondCovDecideCode :=
  Primrec.and.comp isDiamondCovCodeB_primrec
    (primrec_posCertL (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)) readF_primrec)

theorem diamondCovDecideCode_iff (c : PGCode) :
    (IsDiamondCovCode c ∧ PGIdentifiableCode c) ↔ diamondCovDecideCode c = true := by
  simp only [diamondCovDecideCode, IsDiamondCovCode, Bool.and_eq_true]
  constructor
  · rintro ⟨hc, hID⟩
    have hcd : isDiamondCodeB c = true := (Bool.and_eq_true _ _ |>.mp hc).1
    have hcv : coveredL (c.1 - 2) (readF c) = true := (Bool.and_eq_true _ _ |>.mp hc).2
    have h3 := three_le_of_isDiamondCode hcd
    rw [diamondCode_bridge c hcd (c.1 - 2) (by omega), readFam_eq_famOf] at hID
    exact ⟨hc, posCertL_iff.mpr ((diamond_covered_PGIdentifiable_iff (by omega) _
      ((coveredL_iff (by omega)).mp hcv)).mp hID)⟩
  · rintro ⟨hc, hpos⟩
    have hcd : isDiamondCodeB c = true := (Bool.and_eq_true _ _ |>.mp hc).1
    have h3 := three_le_of_isDiamondCode hcd
    refine ⟨hc, ?_⟩
    rw [diamondCode_bridge c hcd (c.1 - 2) (by omega), readFam_eq_famOf]
    exact posCert_sound (posCertL_iff.mp hpos)

/-- **HEADLINE THEOREM 3 — Unconditional `Δ₁⁰` Decidability of `IsDiamondCovCode` (no `TSOracle`):** -/
theorem diamondCov_isDelta01 :
    IsDelta01 (fun c : PGCode => IsDiamondCovCode c ∧ PGIdentifiableCode c) :=
  ⟨diamondCovDecideCode, diamondCovDecideCode_primrec.to_comp, diamondCovDecideCode_iff⟩

/-- **HEADLINE THEOREM 4 — Unconditional `Δ₁⁰` Decidability of `IsDiamondAPCode` (no `TSOracle`):** -/
theorem diamondAP_isDelta01 :
    IsDelta01 (fun c : PGCode => IsDiamondAPCode c ∧ PGIdentifiableCode c) := by
  refine ⟨fun c => isDiamondAPCodeB c && posCertL (c.1 - 2) (readF c),
    (Primrec.and.comp isDiamondAPCodeB_primrec
      (primrec_posCertL (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)) readF_primrec)).to_comp,
    fun c => ?_⟩
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hap, hID⟩
    have hcov := isDiamondAPCode_imp_cov hap
    exact ⟨hap, (Bool.and_eq_true _ _ |>.mp ((diamondCovDecideCode_iff c).mp ⟨hcov, hID⟩)).2⟩
  · rintro ⟨hap, hpos⟩
    have hcov : isDiamondCovCodeB c = true := isDiamondAPCode_imp_cov hap
    exact ⟨hap, ((diamondCovDecideCode_iff c).mpr (by simp [diamondCovDecideCode, hcov, hpos])).2⟩

/-- **Full three-valued diamond checker (`diamondCheck3Full`)**: uses all 4 `PosCert` clauses
for `some true` and all 4 general negative obstructions (`mod_dvd`, `mod_s1_univ`, `minSize`,
`large_m`) for `some false`. Sound everywhere and complete on `IsDiamondCovCode`. -/
def diamondCheck3Full (c : PGCode) : Option Bool :=
  cond (isDiamondCodeB c)
    (cond (posCertL (c.1 - 2) (readF c)) (some true)
      (cond (negModL (c.1 - 2) (readF c) || negModS1UnivL (c.1 - 2) (readF c) ||
          negMinL (c.1 - 2) (readF c) || negLargeL (c.1 - 2) (readF c))
        (some false)
        (cond (apCondL (c.1 - 2) (readF c)) (some false) none)))
    none

theorem diamondCheck3Full_primrec : Primrec diamondCheck3Full := by
  have hk : Primrec fun c : PGCode => c.1 - 2 := Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)
  exact Primrec.cond isDiamondCodeB_primrec
    (Primrec.cond (primrec_posCertL hk readF_primrec) (Primrec.const _)
      (Primrec.cond (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
        (primrec_negModL hk readF_primrec) (primrec_negModS1UnivL hk readF_primrec))
        (primrec_negMinL hk readF_primrec)) (primrec_negLargeL hk readF_primrec))
        (Primrec.const _)
        (Primrec.cond (primrec_apCondL hk readF_primrec) (Primrec.const _) (Primrec.const _))))
    (Primrec.const _)

/-- **HEADLINE THEOREM 5 — Both-ways Soundness of `diamondCheck3Full`:** -/
theorem diamondCheck3Full_sound (c : PGCode) :
    (diamondCheck3Full c = some true → PGIdentifiableCode c) ∧
      (diamondCheck3Full c = some false → ¬ PGIdentifiableCode c) := by
  unfold diamondCheck3Full
  cases hc : isDiamondCodeB c
  · simp
  have h3 := three_le_of_isDiamondCode hc
  have hb := diamondCode_bridge c hc (c.1 - 2) (by omega)
  rw [readFam_eq_famOf] at hb
  cases hp : posCertL (c.1 - 2) (readF c)
  · cases hn : (negModL (c.1 - 2) (readF c) || negModS1UnivL (c.1 - 2) (readF c) ||
        negMinL (c.1 - 2) (readF c) || negLargeL (c.1 - 2) (readF c))
    · cases hap : apCondL (c.1 - 2) (readF c)
      · simp
      · refine ⟨by simp, fun _ hID => ?_⟩
        have hID' := hb.mp hID
        have hcov : Covered (c.1 - 2) (famOf (c.1 - 2) (readF c)) :=
          Or.inl ((apCondL_iff (by omega)).mp hap)
        have hpos := (diamond_covered_PGIdentifiable_iff (by omega) _ hcov).mp hID'
        have := posCertL_iff.mpr hpos
        rw [hp] at this; cases this
    · refine ⟨by simp, fun _ hID => ?_⟩
      simp only [Bool.or_eq_true] at hn
      have hID' := hb.mp hID
      rcases hn with ((h | h) | h) | h
      · exact negModL_sound (by omega) h hID'
      · exact negModS1UnivL_sound (by omega) h hID'
      · exact negMinL_sound (by omega) h hID'
      · exact negLargeL_sound h hID'
  · exact ⟨fun _ => hb.mpr (posCert_sound (posCertL_iff.mp hp)), by simp⟩

/-- **HEADLINE THEOREM 6 — Completeness of `diamondCheck3Full` on `IsDiamondCovCode`:** -/
theorem diamondCheck3Full_completeOn_cov (c : PGCode) (hc : IsDiamondCovCode c) :
    (diamondCheck3Full c = some true ↔ PGIdentifiableCode c) ∧
      (diamondCheck3Full c = some false ↔ ¬ PGIdentifiableCode c) := by
  have hsound := diamondCheck3Full_sound c
  simp only [IsDiamondCovCode, isDiamondCovCodeB, coveredL, Bool.and_eq_true, Bool.or_eq_true] at hc
  have hne : diamondCheck3Full c ≠ none := by
    unfold diamondCheck3Full
    rw [hc.1]
    cases hp : posCertL (c.1 - 2) (readF c)
    · cases hn : (negModL (c.1 - 2) (readF c) || negModS1UnivL (c.1 - 2) (readF c) ||
          negMinL (c.1 - 2) (readF c) || negLargeL (c.1 - 2) (readF c))
      · cases hap : apCondL (c.1 - 2) (readF c)
        · exfalso
          simp only [Bool.or_eq_false_iff] at hn
          rcases hc.2 with ((((h | h) | h) | h) | h) | h
          · rw [hap] at h; cases h
          · rw [hp] at h; cases h
          · rw [hn.1.1.1] at h; cases h
          · rw [hn.1.1.2] at h; cases h
          · rw [hn.1.2] at h; cases h
          · rw [hn.2] at h; cases h
        · simp
      · simp
    · simp
  cases hd : diamondCheck3Full c with
  | none => exact absurd hd hne
  | some b =>
    cases b
    · exact ⟨⟨by simp, fun h => absurd h (hsound.2 hd)⟩, ⟨fun _ => hsound.2 hd, fun _ => rfl⟩⟩
    · exact ⟨⟨fun _ => hsound.1 hd, fun _ => rfl⟩, ⟨by simp, fun h => absurd (hsound.1 hd) h⟩⟩

end FullCalculus

/-! ## 4. General `Primrec` Vector-Box-Shift (`vBS`) refutation checker on `PGCode` -/

section VBSRefuter

/-- Base-3 digit `i` of `x`. -/
def digit3 (x i : ℕ) : ℕ := (x / 3 ^ i) % 3

/-- The all-`1` base-3 number `∑_{i < k} 3^i`. -/
def ones3 (k : ℕ) : ℕ :=
  ((List.range k).map (fun i => 3 ^ i)).sum

/-- Replace base-3 digits at indices `i ∈ S` (inside `0..k-1`) by `val`. -/
def setDigits3 (k : ℕ) (S : List ℕ) (val x : ℕ) : ℕ :=
  ((List.range k).map (fun i => (if memL S i then val else digit3 x i) * 3 ^ i)).sum

/-- Test whether every digit `i ∈ S` (inside `0..k-1`) of `x` equals `val`. -/
def allVal3 (k : ℕ) (S : List ℕ) (val x : ℕ) : Bool :=
  (List.range k).all (fun i => !memL S i || decide (digit3 x i = val))

/-- Table lookup with default `false`. -/
def getBool (tbl : List Bool) (idx : ℕ) : Bool :=
  (tbl[idx]?).getD false

/-- Decode a `Nat` certificate code into a `List Bool` table. -/
def tblOf (code : ℕ) : List Bool :=
  (Encodable.decode (α := List Bool) code).getD []

/-- Core `vBS` table checker on `(k, F, tbl)`: checks `hP0`, `hP1`, `hInv0`, `hInv1` of
`TCDiamondGeneral.vectorBoxShift_not_PGIdentifiable`. -/
def vbsTableOK (k : ℕ) (F : List (List ℕ)) (tbl : List Bool) : Bool :=
  let n3 := 3 ^ k
  getBool tbl (ones3 k) &&
  !getBool tbl (n3 + ones3 k) &&
  F.all (fun S =>
    (List.range n3).all (fun x =>
      (!allVal3 k S 1 x ||
        decide (getBool tbl x = getBool tbl (n3 + setDigits3 k S 2 x))) &&
      (!allVal3 k S 0 x ||
        decide (getBool tbl x = getBool tbl (n3 + setDigits3 k S 1 x)))))

/-- **General `Primrec` `vBS` refutation checker on `PGCode` for all `k ≥ 1`.** -/
def vbsRefuteCheck (c : PGCode) (code : ℕ) : Bool :=
  isDiamondCodeB c && vbsTableOK (c.1 - 2) (readF c) (tblOf code)

/-- Base-3 encoding of `b : Fin k → Fin 3`. -/
def encFin3 {k : ℕ} (b : Fin k → Fin 3) : ℕ :=
  ∑ i : Fin k, (b i).val * 3 ^ i.val

private theorem list_sum_range_eq_fin_sum {k : ℕ} (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    simp

private theorem encFin3_lt {k : ℕ} (b : Fin k → Fin 3) : encFin3 b < 3 ^ k := by
  unfold encFin3
  have hle : ∑ i : Fin k, (b i).val * 3 ^ i.val ≤ ∑ i : Fin k, 2 * 3 ^ i.val :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by omega)
  have hsum : ∀ n, (∑ i : Fin n, 2 * 3 ^ i.val) + 1 = 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Nat.pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  have := hsum k
  omega

private theorem digit3_encFin3 {k : ℕ} (b : Fin k → Fin 3) (j : Fin k) :
    digit3 (encFin3 b) j.val = (b j).val := by
  unfold digit3 encFin3
  have hlow : (∑ x ∈ Finset.univ.filter (fun x : Fin k => x.val < j.val), (b x).val * 3 ^ x.val) <
      3 ^ j.val := by
    have hle : ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.val < j.val), (b x).val * 3 ^ x.val ≤
        ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.val < j.val), 2 * 3 ^ x.val :=
      Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (by omega)
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.val < j.val), 2 * 3 ^ x.val =
        ∑ x : Fin j.val, 2 * 3 ^ x.val := by
      refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun y _ => ⟨⟨y.val, lt_trans y.isLt j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    have h3 : ∀ n, (∑ x : Fin n, 2 * 3 ^ x.val) + 1 = 3 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc, Nat.pow_succ]
        simp only [Fin.val_castSucc, Fin.val_last]
        omega
    have := h3 j.val
    omega
  have hhi_dvd : 3 ^ (j.val + 1) ∣
      ∑ x ∈ Finset.univ.filter (fun x : Fin k => j.val < x.val), (b x).val * 3 ^ x.val := by
    refine Finset.dvd_sum fun x hx => ?_
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (Finset.mem_filter.mp hx).2) _
  obtain ⟨q, hq⟩ := hhi_dvd
  have hpart : ∑ x : Fin k, (b x).val * 3 ^ x.val =
      (∑ x ∈ Finset.univ.filter (fun x : Fin k => x.val < j.val), (b x).val * 3 ^ x.val) +
      (b j).val * 3 ^ j.val +
      (∑ x ∈ Finset.univ.filter (fun x : Fin k => j.val < x.val), (b x).val * 3 ^ x.val) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun x => x.val < j.val) (fun x => (b x).val * 3 ^ x.val)).symm
    rw [h1]
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun x : Fin k => ¬ x.val < j.val))
      (fun x => x = j) (fun x => (b x).val * 3 ^ x.val)).symm
    rw [h2, ← add_assoc]
    congr 1
    · congr 1
      have hfilt : (Finset.univ.filter (fun x : Fin k => ¬ x.val < j.val)).filter (fun x => x = j) = {j} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨Nat.lt_irrefl _, rfl⟩
      rw [hfilt, Finset.sum_singleton]
    · congr 1
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hnl, hne⟩
        exact lt_of_le_of_ne (Nat.le_of_not_lt hnl) (fun h => hne (Fin.ext h.symm))
      · intro hgt
        exact ⟨Nat.not_lt.mpr (le_of_lt hgt), fun h => by subst h; exact Nat.lt_irrefl _ hgt⟩
  rw [hpart, hq, Nat.pow_succ]
  set low := ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.val < j.val), (b x).val * 3 ^ x.val
  have hpos : 0 < 3 ^ j.val := Nat.pos_of_ne_zero (by positivity)
  have heq : low + (b j).val * 3 ^ j.val + 3 ^ j.val * 3 * q =
      low + 3 ^ j.val * ((b j).val + 3 * q) := by ring
  rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
  have hbj : (b j).val < 3 := (b j).isLt
  omega

private theorem encFin3_ones (k : ℕ) : encFin3 (fun _ : Fin k => (1 : Fin 3)) = ones3 k := by
  unfold encFin3 ones3
  rw [list_sum_range_eq_fin_sum]
  simp

private theorem setDigits3_merge {k : ℕ} (S : List ℕ) (v1 v2 : Fin 3)
    (bR : ∀ _i : (Finset.univ \ codeFinset k S : Finset (Fin k)), Fin 3) :
    setDigits3 k S v2.val (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k S) (fun _ => v1) bR)) =
      encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k S) (fun _ => v2) bR) := by
  unfold setDigits3
  rw [list_sum_range_eq_fin_sum]
  change (∑ i : Fin k, (if memL S i.val = true then v2.val else
      digit3 (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k S) (fun _ => v1) bR)) i.val) * 3 ^ i.val) =
    ∑ i : Fin k, (mergeSub (I := fun _ => Fin 3) (codeFinset k S) (fun _ => v2) bR i).val * 3 ^ i.val
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [digit3_encFin3]
  by_cases hi : i ∈ codeFinset k S
  · have hm : memL S i.val = true := memL_eq_true.mpr (mem_codeFinset.mp hi)
    simp only [hm, ↓reduceIte, mergeSub, hi, ↓reduceDIte]
  · have hm : memL S i.val = false := by
      cases h : memL S i.val
      · rfl
      · exact absurd (mem_codeFinset.mpr (memL_eq_true.mp h)) hi
    simp only [hm, Bool.false_eq_true, ↓reduceIte, mergeSub, hi, ↓reduceDIte]

private theorem allVal3_merge {k : ℕ} (S : List ℕ) (v1 : Fin 3)
    (bR : ∀ _i : (Finset.univ \ codeFinset k S : Finset (Fin k)), Fin 3) :
    allVal3 k S v1.val (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k S) (fun _ => v1) bR)) = true := by
  simp only [allVal3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  intro i hi
  by_cases hm : memL S i = true
  · right
    let idx : Fin k := ⟨i, hi⟩
    have hmem : idx ∈ codeFinset k S := mem_codeFinset.mpr (memL_eq_true.mp hm)
    change digit3 (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k S) (fun _ => v1) bR)) idx.val = v1.val
    rw [digit3_encFin3]
    simp [mergeSub, hmem]
  · left
    cases h : memL S i
    · rfl
    · exact absurd h hm

theorem vbsTableOK_sound {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)} {tbl : List Bool}
    (h : vbsTableOK k F tbl = true) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k (famOf k F)) {vE k} ∅ := by
  simp only [vbsTableOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, hall⟩ := h
  let P : Bool → (Fin k → Fin 3) → Prop :=
    fun s b => getBool tbl ((if s then 3 ^ k else 0) + encFin3 b) = true
  refine vectorBoxShift_not_PGIdentifiable hk (famOf k F) P ?_ ?_ ?_ ?_
  · simp [P, encFin3_ones, h0]
  · simp [P, encFin3_ones, h1]
  · intro S hS bR
    obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
    have hx := (hall l hl (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k l) (fun _ => 1) bR))
      (encFin3_lt _)).1
    rcases hx with hnot | heq
    · have h1 : allVal3 k l 1 (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k l) (fun _ => 1) bR)) = true :=
        allVal3_merge l (1 : Fin 3) bR
      rw [h1] at hnot; cases hnot
    · change getBool tbl (0 + encFin3 _) = true ↔ getBool tbl (3 ^ k + encFin3 _) = true
      have hm : setDigits3 k l 2 (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k l) (fun _ => 1) bR)) =
          encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k l) (fun _ => 2) bR) :=
        setDigits3_merge l (1 : Fin 3) (2 : Fin 3) bR
      rw [zero_add, ← hm, heq]
  · intro S hS bR
    obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
    have hx := (hall l hl (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k l) (fun _ => 0) bR))
      (encFin3_lt _)).2
    rcases hx with hnot | heq
    · have h0' : allVal3 k l 0 (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k l) (fun _ => 0) bR)) = true :=
        allVal3_merge l (0 : Fin 3) bR
      rw [h0'] at hnot; cases hnot
    · change getBool tbl (0 + encFin3 _) = true ↔ getBool tbl (3 ^ k + encFin3 _) = true
      have hm : setDigits3 k l 1 (encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k l) (fun _ => 0) bR)) =
          encFin3 (mergeSub (I := fun _ => Fin 3) (codeFinset k l) (fun _ => 1) bR) :=
        setDigits3_merge l (0 : Fin 3) (1 : Fin 3) bR
      rw [zero_add, ← hm, heq]

/-! ### `Primrec` proof for `vbsRefuteCheck` -/

private theorem primrec_list_sum {α : Type} [Primcodable α] {f : α → List ℕ}
    (hf : Primrec f) : Primrec fun x => (f x).sum := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (q : ℕ × ℕ) => q.1 + q.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (fun l : List ℕ => l.foldl (fun a b => a + b) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0) hstep
  exact (h.comp hf).of_eq fun x => by
    have : ∀ (acc : ℕ) (xs : List ℕ), xs.foldl (fun a b => a + b) acc = acc + xs.sum := by
      intro acc xs
      induction xs generalizing acc with
      | nil => simp
      | cons y ys ih => simp [List.foldl_cons, List.sum_cons, ih, Nat.add_assoc]
    rw [this, zero_add]

private theorem primrec_digit3 {α : Type} [Primcodable α] {x i : α → ℕ}
    (hx : Primrec x) (hi : Primrec i) : Primrec fun a => digit3 (x a) (i a) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp hx (primrec_nat_pow (Primrec.const 3) hi))
    (Primrec.const 3)

private theorem primrec_ones3 {α : Type} [Primcodable α] {k : α → ℕ}
    (hk : Primrec k) : Primrec fun a => ones3 (k a) :=
  primrec_list_sum (Primrec.list_map (Primrec.list_range.comp hk)
    (primrec_nat_pow (Primrec.const 3) Primrec.snd))

private theorem primrec_setDigits3 {α : Type} [Primcodable α] {k val x : α → ℕ}
    {S : α → List ℕ} (hk : Primrec k) (hS : Primrec S) (hval : Primrec val) (hx : Primrec x) :
    Primrec fun a => setDigits3 (k a) (S a) (val a) (x a) :=
  primrec_list_sum (Primrec.list_map (Primrec.list_range.comp hk)
    (Primrec.nat_mul.comp
      ((Primrec.cond (primrec_memL (hS.comp Primrec.fst) Primrec.snd)
        (hval.comp Primrec.fst)
        (primrec_digit3 (hx.comp Primrec.fst) Primrec.snd)).of_eq fun p => by
          cases memL (S p.1) p.2 <;> rfl)
      (primrec_nat_pow (Primrec.const 3) Primrec.snd)))

private theorem primrec_allVal3 {α : Type} [Primcodable α] {k val x : α → ℕ}
    {S : α → List ℕ} (hk : Primrec k) (hS : Primrec S) (hval : Primrec val) (hx : Primrec x) :
    Primrec fun a => allVal3 (k a) (S a) (val a) (x a) :=
  Primrec.list_all (Primrec.list_range.comp hk)
    (Primrec.or.comp
      (Primrec.not.comp (primrec_memL (hS.comp Primrec.fst) Primrec.snd))
      (Primrec.eq.decide.comp (primrec_digit3 (hx.comp Primrec.fst) Primrec.snd)
        (hval.comp Primrec.fst)))

private theorem primrec_getBool {α : Type} [Primcodable α] {tbl : α → List Bool} {idx : α → ℕ}
    (ht : Primrec tbl) (hi : Primrec idx) : Primrec fun a => getBool (tbl a) (idx a) :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp ht hi) (Primrec.const false)).of_eq fun _ => rfl

theorem tblOf_primrec : Primrec tblOf :=
  Primrec.option_getD.comp (Primrec.decode (α := List Bool)) (Primrec.const [])

theorem tblOf_encode (t : List Bool) : tblOf (Encodable.encode t) = t := by
  simp [tblOf]

theorem primrec_vbsTableOK {α : Type} [Primcodable α] {k : α → ℕ} {F : α → List (List ℕ)}
    {tbl : α → List Bool} (hk : Primrec k) (hF : Primrec F) (ht : Primrec tbl) :
    Primrec fun a => vbsTableOK (k a) (F a) (tbl a) := by
  have hn3 : Primrec fun a => 3 ^ k a := primrec_nat_pow (Primrec.const 3) hk
  have hk2 : Primrec fun p : (α × List ℕ) × ℕ => k p.1.1 := hk.comp (Primrec.fst.comp Primrec.fst)
  have hS2 : Primrec fun p : (α × List ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have ht2 : Primrec fun p : (α × List ℕ) × ℕ => tbl p.1.1 := ht.comp (Primrec.fst.comp Primrec.fst)
  have hn32 : Primrec fun p : (α × List ℕ) × ℕ => 3 ^ k p.1.1 := hn3.comp (Primrec.fst.comp Primrec.fst)
  have hx2 : Primrec fun p : (α × List ℕ) × ℕ => p.2 := Primrec.snd
  exact Primrec.and.comp (Primrec.and.comp
    (primrec_getBool ht (primrec_ones3 hk))
    (Primrec.not.comp (primrec_getBool ht (Primrec.nat_add.comp hn3 (primrec_ones3 hk)))))
    (Primrec.list_all hF
      (Primrec.list_all (Primrec.list_range.comp (hn3.comp Primrec.fst))
        (Primrec.and.comp
          (Primrec.or.comp
            (Primrec.not.comp (primrec_allVal3 hk2 hS2 (Primrec.const 1) hx2))
            (Primrec.eq.decide.comp (primrec_getBool ht2 hx2)
              (primrec_getBool ht2 (Primrec.nat_add.comp hn32
                (primrec_setDigits3 hk2 hS2 (Primrec.const 2) hx2)))))
          (Primrec.or.comp
            (Primrec.not.comp (primrec_allVal3 hk2 hS2 (Primrec.const 0) hx2))
            (Primrec.eq.decide.comp (primrec_getBool ht2 hx2)
              (primrec_getBool ht2 (Primrec.nat_add.comp hn32
                (primrec_setDigits3 hk2 hS2 (Primrec.const 1) hx2))))))))

/-- **HEADLINE THEOREM 7 — `vbsRefuteCheck` is primitive recursive (`Primrec₂`):** -/
theorem vbsRefuteCheck_primrec : Primrec₂ vbsRefuteCheck := by
  have hk : Primrec fun p : PGCode × ℕ => p.1.1 - 2 :=
    Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)
  exact Primrec.and.comp (isDiamondCodeB_primrec.comp Primrec.fst)
    (primrec_vbsTableOK hk (readF_primrec.comp Primrec.fst) (tblOf_primrec.comp Primrec.snd))

/-- **HEADLINE THEOREM 8 — Soundness of `vbsRefuteCheck` for every `k ≥ 1`:** -/
theorem vbsRefuteCheck_sound (c : PGCode) (code : ℕ)
    (h : vbsRefuteCheck c code = true) : ¬ PGIdentifiableCode c := by
  simp only [vbsRefuteCheck, Bool.and_eq_true] at h
  have h3 := three_le_of_isDiamondCode h.1
  rw [diamondCode_bridge c h.1 (c.1 - 2) (by omega), readFam_eq_famOf]
  exact vbsTableOK_sound (by omega) h.2

end VBSRefuter

/-! ## 5. Concrete verified examples separating `diamondFullCalculus` from `diamondCodeCalculus` -/

section Examples

/-- A `k = 4` diamond with `ℱ = {{0}, {1}, {2}, {3}, {0,1}, {2,3}}` (no `univ`, so NOT covered
by `PosCert` clause 1 / `diamondCheck3`, yet covered by `PosCert` clause 2 disjoint coprime pair
and `IsDiamondCovCode`!). -/
def exCodeDisj4 : PGCode :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 5)], [],
    [([1, 2, 3, 4], [5]),
     ([5], [0, 2, 3, 4]), ([5], [0, 1, 3, 4]), ([5], [0, 1, 2, 4]), ([5], [0, 1, 2, 3]),
     ([5], [0, 3, 4]), ([5], [0, 1, 2])], [5], [])

theorem exCodeDisj4_isCov : IsDiamondCovCode exCodeDisj4 := by
  unfold IsDiamondCovCode; decide +kernel

theorem exCodeDisj4_check3Old_none : diamondCheck3 exCodeDisj4 = none := by decide +kernel

theorem exCodeDisj4_check3Full_true : diamondCheck3Full exCodeDisj4 = some true := by
  decide +kernel

theorem exCodeDisj4_PGIdentifiable : PGIdentifiableCode exCodeDisj4 :=
  (diamondCheck3Full_sound exCodeDisj4).1 exCodeDisj4_check3Full_true

/-- A `k = 3` non-ID diamond `ℱ = {{0,1}, {0,2}, {1,2}}` refuted directly by `vbsRefuteCheck`
with an explicit `2 * 3^3 = 54`-bit table (`P(s, x) := (s = false ∧ x = (1,1,1)) ∨ (s = true ∧
x ∈ {(2,2,1), (2,1,2), (1,2,2)})`). -/
def exCodeVBS3 : PGCode :=
  (5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)], [],
    [([1, 2, 3], [4]), ([4], [0, 3]), ([4], [0, 2]), ([4], [0, 1])], [4], [])

/-- Explicit 54-entry `vBS` table certifying `¬ PGIdentifiableCode exCodeVBS3`:
`true` on `(false, 111)` (index 13) and `(true, 221/212/122)` (indices 27+17=44, 27+23=50, 27+25=52). -/
def exTblVBS3 : List Bool :=
  (List.range 54).map (fun i => decide (i = 13 ∨ i = 44 ∨ i = 50 ∨ i = 52))

theorem exCodeVBS3_vbsRefuted :
    vbsRefuteCheck exCodeVBS3 (Encodable.encode exTblVBS3) = true := by
  unfold vbsRefuteCheck
  rw [tblOf_encode]
  decide +kernel

theorem exCodeVBS3_not_PGIdentifiable : ¬ PGIdentifiableCode exCodeVBS3 :=
  vbsRefuteCheck_sound exCodeVBS3 _ exCodeVBS3_vbsRefuted

end Examples

end TCDiamondCompleteClasses
end Causality
