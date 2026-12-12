import Causality.TCTheta222AndFigure8ClosedLobes

/-!
# Round 17b, Subfile 2B (Module #146): Locked-Hub Mixed-Only `Θ(2,2,2)` Sharp Cutoff 1, Anchored-Source Extension, Swallowable-Subdivision Coarsening on `C₃ ∨ C₄`, and Sharp Non-Rectangular 6-Premise Witness (`2 ≠ 8`)
(`Causality.R17.MixedThetaAndSwallowableWedge`)

Formalizes `17b-mixed-and-wedge.md`, `17b-mixed-hub-closure.py`, and `17b-nonrectangular-wedge.py`
with zero `sorry`, zero `native_decide`, zero custom axioms, and zero `Mathlib.Analysis` imports:

1. **Part 1 — Computable 16-State Locked-Hub Reachability & Exact 8-Boundary Classification:**
   - Bitmask 5-step BFS `lockedReachableBool` and 8-boundary checker `lockedHasScalarCert`
     on the 256 three-arm locked-hub menus.
   - `lockedHub_all256_dichotomy`, `lockedHub_exact_counts` (`(0,1,1), (1,2,2), (2,9,7), (3,191,65)`),
     and `lockedHub_maxBoundary_exact` (exact 8 maximal separating boundary menus: 7 parity
     hyperplanes + the unique non-parity boundary `22 = {{0},{1},{2}}`).
   - `lockedReachableBool_sound`: compiles every positive 5-step BFS run into a `lockedStep` path.

2. **Part 2 — Locked-Hub Mixed-Only `Θ(2,2,2)` Sharp Cutoff 1 & Anchored-Source Extension:**
   - `IsMixedOnlyTheta222`, `IsAnchoredSourceTheta222`, and connectivity reductions
     `isMixedOnlyTheta222_of_conn_noSeparateHub` / `isAnchoredSourceTheta222_of_conn_anchored`.
   - Unified state contraction `evalThetaState` with `bothHubScope`, `sinkHubScope`, and midpoint
     singleton flip soundness over every field `K`.
   - Rational dimension-1 scalar witnesses from the 8 maximal boundary menus over every field `K`
     with `(2 : K) ≠ 0` and `(4 : K) ≠ 1` (in particular `ℚ`, `ℝ`, `ℂ`, and every `[CharZero K]`).
   - **Headline Theorems:** `lockedHubTheta222_entailsK_iff`, `lockedHubTheta222_cutoff_one`,
     `lockedHubTheta222_cutoff_one_real_complex`, `anchoredSourceTheta222_entailsK_iff`,
     `anchoredSourceTheta222_cutoff_one`, `anchoredSourceTheta222_cutoff_one_real_complex`,
     and `lockedHub_nonParityBoundary22_witness` (`1 ≠ 4`).

3. **Part 3 — Swallowable-Subdivision Coarsening on `C₃ ∨ C₄` (`figure8Inc 3 4 ↔ figure8Inc 3 3`):**
   - `SwallowableWedge` (both Case 1 co-occurrence of `u, w` and Case 2 observed singleton `{w}`
     with `w ∈ A → u ∈ A` and `u ∈ A ∧ w ∉ A → v ∉ A`) and `coarsenWedge`.
   - Exact contraction/splitting helpers `contractPair_at_boundary`, `appendSharedOuter`,
     `insertIdentity_renameOpen`, and `figure8_33_iso_dtInc`.
   - **Headline Theorems:** `swallowableWedge_twinLE_iff`, `swallowableWedge_entailsK_iff`,
     and `swallowableWedge_cutoff_transfer`.

4. **Part 4 — Sharp Non-Rectangular 6-Premise Witness on `C₃ ∨ C₄` (`2 ≠ 8`):**
   - `nonrectSixPrem` (`xy, hxy, hxuw, hxu, hyv, w`) with `nonrectSixPrem_properties`
     (connected, non-rectangular with no common omitted site on either lobe, swallowable,
     coarsening to the 4-premise double-triangle mask `{6, 7, 11, 21}`).
   - Zero-safe dimension-1 entailment `dtSixCoarsened_entailsLE_one` and `nonrectSix_entailsLE_one`
     over EVERY field `K` via `s₇ · F = s₁₁ · s₂₁ · s₆`.
   - Explicit rational dimension-2 witness `nonrectSix_twinLE_two` (targets `2 ≠ 8`) and
     **Headline Theorems:** `nonrectSix_sharp` and `nonrectSix_sharp_rat_real_complex`.
-/

set_option autoImplicit false

namespace Causality.R17.MixedThetaAndSwallowableWedge

open scoped BigOperators
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCDoubleTriangleCutoffAndWalshObstruction
open Causality.TCTwoPortNoGoAndAbelianCompiler
open Causality.TCTheta222AndFigure8ClosedLobes

/-! ==========================================================================
## Part 1 — Computable 16-State Locked-Hub Reachability & 8-Boundary Census
========================================================================== -/

section LockedHubCombinatorics

/-- Encode a 3-arm subset `U : Finset (Fin 3)` as a 3-bit natural number `< 8`. -/
def encodeMask3 (U : Finset (Fin 3)) : ℕ :=
  (if (0 : Fin 3) ∈ U then 1 else 0) +
  (if (1 : Fin 3) ∈ U then 2 else 0) +
  (if (2 : Fin 3) ∈ U then 4 else 0)

/-- Decode a 3-bit natural number into a subset of `Fin 3`. -/
def decodeMask3 (m : ℕ) : Finset (Fin 3) :=
  Finset.univ.filter (fun i : Fin 3 => m.testBit i.val)

/-- Decode a 4-bit state `x < 16` into `(hubBit, armSet) : Bool × Finset (Fin 3)`. -/
def decodeState (x : ℕ) : Bool × Finset (Fin 3) :=
  (x.testBit 3, decodeMask3 x)

/-- Encode a menu `M : Finset (Finset (Fin 3))` as an 8-bit natural number `< 256`. -/
def menuToNat (M : Finset (Finset (Fin 3))) : ℕ :=
  (List.finRange 8).foldl
    (fun acc j => if decodeMask3 j.val ∈ M then acc ||| (1 <<< j.val) else acc) 0

/-- Balanced binary bitwise-OR over `[lo, lo + 2 ^ d)` (structural recursion of depth `d`). -/
def orPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => orPow2 f d lo ||| orPow2 f d (lo + 2 ^ d)

/-- Balanced binary conjunction over `[lo, lo + 2 ^ d)` (structural recursion of depth `d`). -/
def allPow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => allPow2 p d lo && allPow2 p d (lo + 2 ^ d)

/-- Balanced binary count over `[lo, lo + 2 ^ d)` (structural recursion of depth `d`). -/
def countPow2 (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => if p lo then 1 else 0
  | d + 1, lo => countPow2 p d lo + countPow2 p d (lo + 2 ^ d)

private lemma testBit_orPow2 (f : ℕ → ℕ) (d lo y : ℕ) :
    (orPow2 f d lo).testBit y = true ↔ ∃ k, lo ≤ k ∧ k < lo + 2 ^ d ∧ (f k).testBit y = true := by
  induction d generalizing lo with
  | zero =>
    simp only [orPow2, pow_zero]
    exact ⟨fun h => ⟨lo, le_rfl, by omega, h⟩, fun ⟨k, h1, h2, hk⟩ => by
      have : k = lo := by omega
      subst this; exact hk⟩
  | succ d ih =>
    simp only [orPow2, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, h1, h2, hk⟩ | ⟨k, h1, h2, hk⟩)
      · exact ⟨k, h1, by rw [Nat.pow_succ]; omega, hk⟩
      · exact ⟨k, by omega, by rw [Nat.pow_succ]; omega, hk⟩
    · rintro ⟨k, h1, h2, hk⟩
      by_cases hlt : k < lo + 2 ^ d
      · exact Or.inl ⟨k, h1, hlt, hk⟩
      · exact Or.inr ⟨k, by omega, by rw [Nat.pow_succ] at h2; omega, hk⟩

private lemma allPow2_sound (p : ℕ → Bool) (d lo : ℕ)
    (hAll : allPow2 p d lo = true) :
    ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true := by
  induction d generalizing lo with
  | zero =>
    intro k h1 h2
    have : k = lo := by simp only [pow_zero] at h2; omega
    subst this; exact hAll
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true] at hAll
    intro k h1 h2
    by_cases hlt : k < lo + 2 ^ d
    · exact ih lo hAll.1 k h1 hlt
    · exact ih (lo + 2 ^ d) hAll.2 k (by omega) (by rw [Nat.pow_succ] at h2; omega)

/-- One BFS expansion step on a 16-bit reachability bitmask `S` for locked-hub menu `menu`
(balanced binary tree of depth `4 + 3 = 7`). -/
def lockedExpand (menu S : ℕ) : ℕ :=
  S ||| orPow2 (fun x =>
    if S.testBit x then
      orPow2 (fun j =>
        let m := 8 + j
        if menu.testBit j && ((x &&& m == 0) || (x &&& m == m)) then
          1 <<< (x ^^^ m)
        else 0) 3 0
    else 0) 4 0

/-- Iterated locked-hub BFS reachability bitmask starting from state `0`. -/
def lockedReachMask (menu : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => lockedExpand menu (lockedReachMask menu k)

/-- Computable 5-step locked-hub reachability test on `menu < 256` (max BFS distance is 5). -/
def lockedReachableBool (menu : ℕ) : Bool :=
  (lockedReachMask menu 5).testBit 15

/-- The 8 maximal separating boundary menus at `n = 3`:
7 parity hyperplanes (`15, 51, 85, 60, 90, 102, 105`) and the unique non-parity boundary `22`. -/
def lockedMaxBoundaryMenus : List ℕ :=
  [15, 51, 85, 60, 90, 102, 105, 22]

/-- Computable boundary-certificate test: `menu` is contained in one of the 8 maximal separating
boundary menus. -/
def lockedHasScalarCert (menu : ℕ) : Bool :=
  lockedMaxBoundaryMenus.any (fun b => (menu &&& b) == menu)

/-- Generalized `n`-arm BFS expansion on `(n + 1)`-bit states (for the `n = 0, 1, 2, 3` census). -/
def lockedExpandN (n menu S : ℕ) : ℕ :=
  let nMasks := 1 <<< n
  S ||| orPow2 (fun x =>
    if S.testBit x then
      orPow2 (fun j =>
        let m := nMasks + j
        if menu.testBit j && ((x &&& m == 0) || (x &&& m == m)) then
          1 <<< (x ^^^ m)
        else 0) n 0
    else 0) (n + 1) 0

/-- `n`-arm reachability test from `0` to `(2 <<< n) - 1`. -/
def lockedReachableN (n menu : ℕ) : Bool :=
  let target := (2 <<< n) - 1
  let rec go : ℕ → ℕ → ℕ
    | 0, S => S
    | k + 1, S => go k (lockedExpandN n menu S)
  (go 5 1).testBit target

/-- Exact count of path-positive menus at `n` free arms (`0 ≤ n ≤ 3`). -/
def countPathPositive (n : ℕ) : ℕ :=
  countPow2 (lockedReachableN n) (1 <<< n) 0

/-- Exact count of scalar-separated menus at `n` free arms (`0 ≤ n ≤ 3`). -/
def countScalarSeparated (n : ℕ) : ℕ :=
  countPow2 (fun menu => !lockedReachableN n menu) (1 <<< n) 0

private lemma lockedHub_all256_dichotomy_bool :
    allPow2 (fun menu => lockedReachableBool menu == !lockedHasScalarCert menu) 8 0 = true := by
  decide

/-- **Exact 256-Menu Dichotomy (`lockedHub_all256_dichotomy`):**
Every 3-arm locked-hub menu is either 5-step reachable from `0` to `15` OR contained in one of
the 8 maximal separating boundary menus (and never both). -/
theorem lockedHub_all256_dichotomy :
    ∀ menu : Fin 256, lockedReachableBool menu.val = true ↔ lockedHasScalarCert menu.val = false := by
  intro menu
  have h := allPow2_sound (fun m => lockedReachableBool m == !lockedHasScalarCert m) 8 0
    lockedHub_all256_dichotomy_bool menu.val (Nat.zero_le _) menu.2
  simp only [beq_iff_eq] at h
  cases hr : lockedReachableBool menu.val <;> cases hc : lockedHasScalarCert menu.val <;>
    simp [hr, hc] at h ⊢

/-- **Exact Census for `n = 0, 1, 2, 3` Free Arms (`lockedHub_exact_counts`):**
Matches `17b-mixed-hub-closure.py`:
- `n = 0`: `1` path-positive, `1` scalar-separated
- `n = 1`: `2` path-positive, `2` scalar-separated
- `n = 2`: `9` path-positive, `7` scalar-separated
- `n = 3`: `191` path-positive, `65` scalar-separated. -/
theorem lockedHub_exact_counts :
    (countPathPositive 0 = 1 ∧ countScalarSeparated 0 = 1) ∧
    (countPathPositive 1 = 2 ∧ countScalarSeparated 1 = 2) ∧
    (countPathPositive 2 = 9 ∧ countScalarSeparated 2 = 7) ∧
    (countPathPositive 3 = 191 ∧ countScalarSeparated 3 = 65) := by
  decide

/-- **Exact Maximality of the 8 Boundary Menus (`lockedHub_maxBoundary_exact`):**
Each of the 8 boundary menus in `lockedMaxBoundaryMenus` is unreachable, and adding any missing
mask makes it reachable. -/
theorem lockedHub_maxBoundary_exact :
    lockedMaxBoundaryMenus.all (fun b =>
      !lockedReachableBool b &&
      allPow2 (fun j => b.testBit j || lockedReachableBool (b ||| (1 <<< j))) 3 0) = true := by
  decide

/-- Abstract locked-hub flip relation on `Bool × Finset (Fin 3)` for a mask menu `M`. -/
def lockedStep (M : Finset (Finset (Fin 3))) (s₁ s₂ : Bool × Finset (Fin 3)) : Prop :=
  (s₁.1 = false ∧ s₂.1 = true ∧ ∃ U ∈ M, Disjoint s₁.2 U ∧ s₂.2 = s₁.2 ∪ U) ∨
  (s₁.1 = true ∧ s₂.1 = false ∧ ∃ U ∈ M, Disjoint s₂.2 U ∧ s₁.2 = s₂.2 ∪ U)

private lemma testBit_shiftLeft_one_iff (z y : ℕ) :
    (1 <<< z).testBit y = true ↔ y = z := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

private lemma testBit_menuToNat_iff (M : Finset (Finset (Fin 3))) (j : Fin 8) :
    (menuToNat M).testBit j.val = true ↔ decodeMask3 j.val ∈ M := by
  unfold menuToNat
  have hFold : ∀ (l : List (Fin 8)) (acc : ℕ) (k : Fin 8),
      (l.foldl (fun a i => if decodeMask3 i.val ∈ M then a ||| (1 <<< i.val) else a) acc).testBit k.val = true ↔
        acc.testBit k.val = true ∨ (k ∈ l ∧ decodeMask3 k.val ∈ M) := by
    intro l
    induction l with
    | nil =>
      intro acc k
      simp
    | cons i is ih =>
      intro acc k
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hi : decodeMask3 i.val ∈ M
      · simp only [hi, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_shiftLeft_one_iff]
        constructor
        · rintro ((hacc | hEq) | ⟨hk, hM⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inl (Fin.ext hEq), Fin.ext hEq ▸ hi⟩
          · exact Or.inr ⟨Or.inr hk, hM⟩
        · rintro (hacc | ⟨rfl | hk, hM⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hk, hM⟩
      · simp only [hi, ↓reduceIte]
        constructor
        · rintro (hacc | ⟨hk, hM⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inr hk, hM⟩
        · rintro (hacc | ⟨rfl | hk, hM⟩)
          · exact Or.inl hacc
          · exact absurd hM hi
          · exact Or.inr ⟨hk, hM⟩
  rw [hFold (List.finRange 8) 0 j]
  simp [List.mem_finRange]

private lemma encodeMask3_lt (U : Finset (Fin 3)) : encodeMask3 U < 8 := by
  unfold encodeMask3
  split_ifs <;> omega

private lemma decodeMask3_encodeMask3 (U : Finset (Fin 3)) :
    decodeMask3 (encodeMask3 U) = U := by
  ext i
  fin_cases i <;>
    (by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U <;>
     simp [decodeMask3, encodeMask3, h0, h1, h2] <;> decide)

private lemma menuToNat_lt (M : Finset (Finset (Fin 3))) : menuToNat M < 256 := by
  unfold menuToNat
  have hFold : ∀ (l : List (Fin 8)) (acc : ℕ), acc < 256 →
      l.foldl (fun a i => if decodeMask3 i.val ∈ M then a ||| (1 <<< i.val) else a) acc < 256 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons i is ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · apply Nat.or_lt_two_pow (n := 8) hacc
        have hi : i.val < 8 := i.2
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) hi
      · exact hacc
  exact hFold (List.finRange 8) 0 (by omega)

private lemma bitStep_valid :
    ∀ (x : Fin 16) (j : Fin 8),
      ((x.val &&& (8 + j.val) == 0) || (x.val &&& (8 + j.val) == 8 + j.val)) = true →
      (x.val ^^^ (8 + j.val)) < 16 ∧
      (let s₁ := decodeState x.val
       let s₂ := decodeState (x.val ^^^ (8 + j.val))
       let U := decodeMask3 j.val
       (s₁.1 = false ∧ s₂.1 = true ∧ Disjoint s₁.2 U ∧ s₂.2 = s₁.2 ∪ U) ∨
       (s₁.1 = true ∧ s₂.1 = false ∧ Disjoint s₂.2 U ∧ s₁.2 = s₂.2 ∪ U)) := by
  decide

/-- **Soundness of Computable 5-Step BFS (`lockedReachableBool_sound`):**
Whenever `lockedReachableBool (menuToNat M) = true`, `(true, Finset.univ)` is reachable from
`(false, ∅)` via `lockedStep M`. -/
theorem lockedReachableBool_sound (M : Finset (Finset (Fin 3)))
    (hReach : lockedReachableBool (menuToNat M) = true) :
    Relation.ReflTransGen (lockedStep M) (false, ∅) (true, Finset.univ) := by
  let P (x : ℕ) : Prop :=
    x < 16 ∧ Relation.ReflTransGen (lockedStep M) (false, ∅) (decodeState x)
  have hExpand : ∀ S : ℕ, (∀ y, S.testBit y = true → P y) →
      ∀ y, (lockedExpand (menuToNat M) S).testBit y = true → P y := by
    intro S hS y hy
    unfold lockedExpand at hy
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_orPow2] at hy
    rcases hy with hyS | ⟨x, _, hxLt, hyX⟩
    · exact hS y hyS
    · by_cases hSx : S.testBit x = true
      · simp only [hSx, ↓reduceIte, testBit_orPow2] at hyX
        rcases hyX with ⟨j, _, hjLt, hyJ⟩
        by_cases hCond : ((menuToNat M).testBit j && ((x &&& (8 + j) == 0) || (x &&& (8 + j) == 8 + j))) = true
        · simp only [hCond, ↓reduceIte, testBit_shiftLeft_one_iff] at hyJ
          subst hyJ
          simp only [Bool.and_eq_true] at hCond
          have hMemM : decodeMask3 j ∈ M :=
            (testBit_menuToNat_iff M ⟨j, hjLt⟩).mp hCond.1
          have hValid := bitStep_valid ⟨x, hxLt⟩ ⟨j, hjLt⟩ hCond.2
          refine ⟨hValid.1, (hS x hSx).2.tail ?_⟩
          rcases hValid.2 with ⟨h1, h2, hdisj, hunion⟩ | ⟨h1, h2, hdisj, hunion⟩
          · exact Or.inl ⟨h1, h2, decodeMask3 j, hMemM, hdisj, hunion⟩
          · exact Or.inr ⟨h1, h2, decodeMask3 j, hMemM, hdisj, hunion⟩
        · simp only [hCond, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true] at hyJ
      · simp only [hSx, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true] at hyX
  have hIter : ∀ k y, (lockedReachMask (menuToNat M) k).testBit y = true → P y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      change (1 <<< 0).testBit y = true at hy
      rw [testBit_shiftLeft_one_iff] at hy
      subst hy
      have h0 : decodeState 0 = (false, ∅) := by decide
      exact ⟨by omega, h0 ▸ .refl⟩
    | succ k ih =>
      exact hExpand _ ih
  have h15 : decodeState 15 = (true, Finset.univ) := by decide
  rw [← h15]
  exact (hIter 5 15 hReach).2

end LockedHubCombinatorics

/-! ==========================================================================
## Part 2 — Locked-Hub Mixed-Only `Θ(2,2,2)` Sharp Cutoff 1 & Anchored Extension
========================================================================== -/

section LockedHubTheta222

/-- Sink-only scope on `theta222Inc`: sink hub `1` together with midpoint subset `U`. -/
def sinkHubScope (U : Finset (Fin 3)) : Finset (Fin 5) :=
  {1} ∪ U.image armSite

/-- Mixed-only premise class on `Θ(2,2,2)`: every premise is either a mixed both-hub scope
`bothHubScope U` or a midpoint singleton `{armSite i}`. -/
def IsMixedOnlyTheta222 (P : Finset (Finset (Fin 5))) : Prop :=
  ∀ A ∈ P, (∃ U : Finset (Fin 3), A = bothHubScope U) ∨ (∃ i : Fin 3, A = {armSite i})

/-- Anchored-source premise class on `Θ(2,2,2)`: source hub singleton `{0}` is observed,
and every other premise is mixed (`bothHubScope U`), sink-only (`sinkHubScope U`), or a
midpoint singleton (`{armSite i}`). -/
def IsAnchoredSourceTheta222 (P : Finset (Finset (Fin 5))) : Prop :=
  ({0} : Finset (Fin 5)) ∈ P ∧
  ∀ A ∈ P, A = {0} ∨ (∃ U : Finset (Fin 3), A = bothHubScope U) ∨
    (∃ U : Finset (Fin 3), A = sinkHubScope U) ∨ (∃ i : Fin 3, A = {armSite i})

private lemma conn_noHub_is_armSingleton {A : Finset (Fin 5)}
    (hConn : IsFactorConn theta222Inc A) (h0 : (0 : Fin 5) ∉ A) (h1 : (1 : Fin 5) ∉ A) :
    ∃ i : Fin 3, A = {armSite i} := by
  rcases hConn with ⟨⟨a₀, ha₀⟩, hPath⟩
  have ha₀Arm : ∃ i₀ : Fin 3, a₀ = armSite i₀ := by
    fin_cases a₀
    · exact absurd ha₀ h0
    · exact absurd ha₀ h1
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rcases ha₀Arm with ⟨i₀, rfl⟩
  refine ⟨i₀, ?_⟩
  ext e
  simp only [Finset.mem_singleton]
  constructor
  · intro he
    have hp := hPath (armSite i₀) ha₀ e he
    clear he
    induction hp with
    | refl => rfl
    | @tail a b _ hab ih =>
      subst ih
      rcases hab with ⟨_, hbA, l, hl⟩
      have hl1 := (Finset.mem_inter.mp hl).1
      have hl2 := (Finset.mem_inter.mp hl).2
      fin_cases i₀ <;> fin_cases b <;> first
        | exact absurd hbA h0
        | exact absurd hbA h1
        | rfl
        | (exfalso; fin_cases l <;> simp [armSite, theta222Inc] at hl1 hl2)
  · rintro rfl; exact ha₀

private lemma armSite_injective : Function.Injective armSite := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [armSite] at h ⊢

private lemma armSite_ne_zero (i : Fin 3) : armSite i ≠ 0 := by fin_cases i <;> decide

private lemma armSite_ne_one (i : Fin 3) : armSite i ≠ 1 := by fin_cases i <;> decide

private lemma theta222_armSite_mem_bothHub (U : Finset (Fin 3)) (i : Fin 3) :
    armSite i ∈ bothHubScope U ↔ i ∈ U := by
  simp [bothHubScope, armSite_ne_zero i, armSite_ne_one i, armSite_injective.eq_iff]

private lemma theta222_armSite_mem_sinkHub (U : Finset (Fin 3)) (i : Fin 3) :
    armSite i ∈ sinkHubScope U ↔ i ∈ U := by
  simp [sinkHubScope, armSite_ne_one i, armSite_injective.eq_iff]

/-- Every connected premise family on `Θ(2,2,2)` with no separate-hub observations satisfies
`IsMixedOnlyTheta222`. -/
lemma isMixedOnlyTheta222_of_conn_noSeparateHub {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hNoSep : ∀ A ∈ P, (0 : Fin 5) ∈ A ↔ (1 : Fin 5) ∈ A) :
    IsMixedOnlyTheta222 P := by
  intro A hA
  by_cases h0 : (0 : Fin 5) ∈ A
  · have h1 : (1 : Fin 5) ∈ A := (hNoSep A hA).mp h0
    left
    refine ⟨Finset.univ.filter (fun i : Fin 3 => armSite i ∈ A), ?_⟩
    ext e; fin_cases e
    · simp [bothHubScope, h0]
    · simp [bothHubScope, h1]
    · change armSite 0 ∈ A ↔ armSite 0 ∈ bothHubScope _
      rw [theta222_armSite_mem_bothHub]; simp
    · change armSite 1 ∈ A ↔ armSite 1 ∈ bothHubScope _
      rw [theta222_armSite_mem_bothHub]; simp
    · change armSite 2 ∈ A ↔ armSite 2 ∈ bothHubScope _
      rw [theta222_armSite_mem_bothHub]; simp
  · have h1 : (1 : Fin 5) ∉ A := fun h => h0 ((hNoSep A hA).mpr h)
    right
    exact conn_noHub_is_armSingleton (hConn A hA) h0 h1

/-- Every connected premise family on `Θ(2,2,2)` observing `{0}` with no other source-only
observations satisfies `IsAnchoredSourceTheta222`. -/
lemma isAnchoredSourceTheta222_of_conn_anchored {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (h0Mem : ({0} : Finset (Fin 5)) ∈ P)
    (hNoOtherSource : ∀ A ∈ P, (0 : Fin 5) ∈ A → (1 : Fin 5) ∉ A → A = {0}) :
    IsAnchoredSourceTheta222 P := by
  refine ⟨h0Mem, fun A hA => ?_⟩
  by_cases h0 : (0 : Fin 5) ∈ A
  · by_cases h1 : (1 : Fin 5) ∈ A
    · right; left
      refine ⟨Finset.univ.filter (fun i : Fin 3 => armSite i ∈ A), ?_⟩
      ext e; fin_cases e
      · simp [bothHubScope, h0]
      · simp [bothHubScope, h1]
      · change armSite 0 ∈ A ↔ armSite 0 ∈ bothHubScope _
        rw [theta222_armSite_mem_bothHub]; simp
      · change armSite 1 ∈ A ↔ armSite 1 ∈ bothHubScope _
        rw [theta222_armSite_mem_bothHub]; simp
      · change armSite 2 ∈ A ↔ armSite 2 ∈ bothHubScope _
        rw [theta222_armSite_mem_bothHub]; simp
    · left; exact hNoOtherSource A hA h0 h1
  · by_cases h1 : (1 : Fin 5) ∈ A
    · right; right; left
      refine ⟨Finset.univ.filter (fun i : Fin 3 => armSite i ∈ A), ?_⟩
      ext e; fin_cases e
      · simp [sinkHubScope, h0, armSite_ne_zero]
      · simp [sinkHubScope, h1]
      · change armSite 0 ∈ A ↔ armSite 0 ∈ sinkHubScope _
        rw [theta222_armSite_mem_sinkHub]; simp
      · change armSite 1 ∈ A ↔ armSite 1 ∈ sinkHubScope _
        rw [theta222_armSite_mem_sinkHub]; simp
      · change armSite 2 ∈ A ↔ armSite 2 ∈ sinkHubScope _
        rw [theta222_armSite_mem_sinkHub]; simp
    · right; right; right
      exact conn_noHub_is_armSingleton (hConn A hA) h0 h1

/-- Observed midpoint singletons in `P`. -/
def obsMidpoints (P : Finset (Finset (Fin 5))) : Finset (Fin 3) :=
  Finset.univ.filter (fun i : Fin 3 => ({armSite i} : Finset (Fin 5)) ∈ P)

/-- Mixed both-hub masks present in `P`. -/
def mixedMasks (P : Finset (Finset (Fin 5))) : Finset (Finset (Fin 3)) :=
  Finset.univ.filter (fun U : Finset (Fin 3) => bothHubScope U ∈ P)

/-- Combined mixed and sink-only masks present in `P` (for the anchored-source class). -/
def anchoredMasks (P : Finset (Finset (Fin 5))) : Finset (Finset (Fin 3)) :=
  Finset.univ.filter (fun U : Finset (Fin 3) => bothHubScope U ∈ P ∨ sinkHubScope U ∈ P)

/-- Expand a mask menu `M` by observed midpoints `O`: includes every `U` matching some `U₀ ∈ M`
outside `O`. -/
def expandByObs (O : Finset (Fin 3)) (M : Finset (Finset (Fin 3))) : Finset (Finset (Fin 3)) :=
  Finset.univ.filter (fun U : Finset (Fin 3) => ∃ U₀ ∈ M, U \ O = U₀ \ O)

private def thLeg0 {Dom : Fin 6 → Type} (a : ∀ i : Fin 3, Dom (armLeftLeg i)) :
    LegAssign Dom (theta222Inc 0) := fun l =>
  match l with
  | ⟨0, _⟩ => a 0 | ⟨1, _⟩ => a 1 | ⟨2, _⟩ => a 2
  | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)

private def thLeg1 {Dom : Fin 6 → Type} (c : ∀ i : Fin 3, Dom (armRightLeg i)) :
    LegAssign Dom (theta222Inc 1) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, _⟩ => c 0 | ⟨4, _⟩ => c 1 | ⟨5, _⟩ => c 2

private def thLegArm {Dom : Fin 6 → Type} (i : Fin 3)
    (a : Dom (armLeftLeg i)) (c : Dom (armRightLeg i)) :
    LegAssign Dom (theta222Inc (armSite i)) := fun l =>
  if hL : l.val = armLeftLeg i then hL.symm ▸ a
  else
    have hR : l.val = armRightLeg i := by
      have hl := l.2
      fin_cases i <;>
        (simp only [armSite, theta222Inc, Finset.mem_insert, Finset.mem_singleton] at hl;
         simp only [armLeftLeg, armRightLeg] at hL ⊢;
         exact hl.resolve_left hL)
    hR.symm ▸ c

/-- Unified state contraction on `Θ(2,2,2)`: hub `0` from world `b₀`, hub `1` from world `b₁`,
and arm midpoint `i` from world `1` iff `i ∈ v`. -/
noncomputable def evalThetaState {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (b₀ b₁ : Bool) (v : Finset (Fin 3)) : K :=
  ∑ a : (∀ i : Fin 3, Dom (armLeftLeg i)), ∑ c : (∀ i : Fin 3, Dom (armRightLeg i)),
    (if b₀ then T₁ 0 else T₀ 0) (thLeg0 a) *
    (if b₁ then T₁ 1 else T₀ 1) (thLeg1 c) *
    ∏ i : Fin 3, (if i ∈ v then T₁ (armSite i) else T₀ (armSite i)) (thLegArm i (a i) (c i))

private lemma evalThetaState_endpoints {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) :
    evalFullTNK theta222Inc T₀ ∅ emptyLegAssign = evalThetaState T₀ T₁ false false ∅ ∧
    evalFullTNK theta222Inc T₁ ∅ emptyLegAssign = evalThetaState T₀ T₁ true true Finset.univ := by
  have hGen : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      evalFullTNK theta222Inc T ∅ emptyLegAssign =
        ∑ a : (∀ i : Fin 3, Dom (armLeftLeg i)), ∑ c : (∀ i : Fin 3, Dom (armRightLeg i)),
          T 0 (thLeg0 a) * T 1 (thLeg1 c) *
          ∏ i : Fin 3, T (armSite i) (thLegArm i (a i) (c i)) := by
    intro T
    let W : Finset (Fin 6) := (Finset.univ : Finset (Fin 5)).biUnion theta222Inc \ ∅
    let eW : ((∀ i : Fin 3, Dom (armLeftLeg i)) × (∀ i : Fin 3, Dom (armRightLeg i))) ≃
        LegAssign Dom W :=
      { toFun := fun ⟨a, c⟩ l =>
          match l with
          | ⟨0, _⟩ => a 0 | ⟨1, _⟩ => a 1 | ⟨2, _⟩ => a 2
          | ⟨3, _⟩ => c 0 | ⟨4, _⟩ => c 1 | ⟨5, _⟩ => c 2
        invFun := fun w =>
          (fun i => match i with | 0 => w ⟨0, by decide⟩ | 1 => w ⟨1, by decide⟩ | 2 => w ⟨2, by decide⟩,
           fun i => match i with | 0 => w ⟨3, by decide⟩ | 1 => w ⟨4, by decide⟩ | 2 => w ⟨5, by decide⟩)
        left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)
        right_inv := fun _ => by funext ⟨l, _⟩; fin_cases l <;> rfl }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    have h5 : (∏ e : ↥(Finset.univ : Finset (Fin 5)),
        T e.val (fun l => if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        ∏ e : Fin 5,
          T e (fun l => if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
            else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, h⟩⟩) :=
      Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) _ _ (fun _ => rfl)
    rw [h5, Fin.prod_univ_five, Fin.prod_univ_three]
    have h0 : (fun l : ↥(theta222Inc 0) =>
        if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
        else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        thLeg0 a := by
      funext ⟨l, hl⟩; fin_cases l <;>
        first | (simp only [Finset.notMem_empty, ↓reduceDIte]; rfl) | exact absurd hl (by decide)
    have h1 : (fun l : ↥(theta222Inc 1) =>
        if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
        else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        thLeg1 c := by
      funext ⟨l, hl⟩; fin_cases l <;>
        first | (simp only [Finset.notMem_empty, ↓reduceDIte]; rfl) | exact absurd hl (by decide)
    have hArm : ∀ i : Fin 3, (fun l : ↥(theta222Inc (armSite i)) =>
        if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
        else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨armSite i, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        thLegArm i (a i) (c i) := by
      intro i; funext ⟨l, hl⟩
      fin_cases i <;> fin_cases l <;>
        first | (simp only [Finset.notMem_empty, ↓reduceDIte, thLegArm, armLeftLeg, armRightLeg]; rfl)
              | exact absurd hl (by decide)
    rw [show (2 : Fin 5) = armSite 0 from rfl, show (3 : Fin 5) = armSite 1 from rfl,
        show (4 : Fin 5) = armSite 2 from rfl, h0, h1, hArm 0, hArm 1, hArm 2]
    ring
  exact ⟨by simpa [evalThetaState] using hGen T₀, by simpa [evalThetaState] using hGen T₁⟩

private lemma singleton_tensor_eq_of_prem {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)]
    {T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)}
    {e₀ : E} (hBdry : boundaryLegs inc {e₀} = inc e₀)
    (hEq : evalSubTNK inc T₀ {e₀} (boundaryLegs inc {e₀}) =
      evalSubTNK inc T₁ {e₀} (boundaryLegs inc {e₀})) :
    T₀ e₀ = T₁ e₀ := by
  funext x
  have h1 := evalSubTNK_eq_of_eq_sets inc T₀ T₁ rfl hBdry.symm hEq x
  have hEval : ∀ T : ∀ e : E, HNTensorK K Dom (inc e),
      evalSubTNK inc T {e₀} (inc e₀) x = T e₀ x := by
    intro T
    unfold evalSubTNK
    have hEmp : ({e₀} : Finset E).biUnion inc \ inc e₀ = ∅ := by simp
    let w0 : LegAssign Dom (({e₀} : Finset E).biUnion inc \ inc e₀) := fun ⟨l, hl⟩ =>
      False.elim (by rw [hEmp] at hl; exact Finset.notMem_empty l hl)
    rw [Finset.sum_eq_single w0]
    · rw [Finset.prod_eq_single (⟨e₀, Finset.mem_singleton_self e₀⟩ : ↥({e₀} : Finset E))]
      · apply congrArg (T e₀); funext ⟨l, hl⟩; simp [hl]
      · intro e _ hne; exfalso; exact hne (Subtype.ext (Finset.mem_singleton.mp e.2))
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hne; exfalso; apply hne; funext ⟨l, hl⟩
      exact False.elim (by rw [hEmp] at hl; exact Finset.notMem_empty l hl)
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [hEval T₀, hEval T₁] at h1

private lemma theta222_bdry_singleton (e₀ : Fin 5) :
    boundaryLegs theta222Inc {e₀} = theta222Inc e₀ := by
  fin_cases e₀ <;> decide

private lemma theta222_bothHub_bdry (U : Finset (Fin 3)) :
    (∀ i : Fin 3, armLeftLeg i ∈ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∉ U) ∧
    (∀ i : Fin 3, armRightLeg i ∈ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∉ U) := by
  have hTouch : ∀ (a : Fin 3) (e : Fin 5),
      (armLeftLeg a ∈ theta222Inc e ↔ e = 0 ∨ e = armSite a) ∧
      (armRightLeg a ∈ theta222Inc e ↔ e = 1 ∨ e = armSite a) := by
    intro a e; fin_cases a <;> fin_cases e <;> decide
  constructor
  · intro i
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, e, heNot, hle⟩
      rcases (hTouch i e).1.mp hle with rfl | rfl
      · exact absurd (by simp [bothHubScope]) heNot
      · exact fun hi => heNot ((theta222_armSite_mem_bothHub U i).mpr hi)
    · intro hi
      exact ⟨⟨0, by simp [bothHubScope], (hTouch i 0).1.mpr (Or.inl rfl)⟩,
             ⟨armSite i, fun h => hi ((theta222_armSite_mem_bothHub U i).mp h),
              (hTouch i (armSite i)).1.mpr (Or.inr rfl)⟩⟩
  · intro i
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, e, heNot, hle⟩
      rcases (hTouch i e).2.mp hle with rfl | rfl
      · exact absurd (by simp [bothHubScope]) heNot
      · exact fun hi => heNot ((theta222_armSite_mem_bothHub U i).mpr hi)
    · intro hi
      exact ⟨⟨1, by simp [bothHubScope], (hTouch i 1).2.mpr (Or.inl rfl)⟩,
             ⟨armSite i, fun h => hi ((theta222_armSite_mem_bothHub U i).mp h),
              (hTouch i (armSite i)).2.mpr (Or.inr rfl)⟩⟩

private lemma theta222_sinkHub_bdry (U : Finset (Fin 3)) :
    (∀ i : Fin 3, armLeftLeg i ∈ boundaryLegs theta222Inc (sinkHubScope U) ↔ i ∈ U) ∧
    (∀ i : Fin 3, armRightLeg i ∈ boundaryLegs theta222Inc (sinkHubScope U) ↔ i ∉ U) := by
  have hTouch : ∀ (a : Fin 3) (e : Fin 5),
      (armLeftLeg a ∈ theta222Inc e ↔ e = 0 ∨ e = armSite a) ∧
      (armRightLeg a ∈ theta222Inc e ↔ e = 1 ∨ e = armSite a) := by
    intro a e; fin_cases a <;> fin_cases e <;> decide
  have h0Not : (0 : Fin 5) ∉ sinkHubScope U := by
    simp only [sinkHubScope, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    rintro (h | ⟨i, _, hi⟩)
    · exact absurd h (by decide)
    · fin_cases i <;> exact absurd hi (by decide)
  constructor
  · intro i
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, heIn, hle⟩, _⟩
      rcases (hTouch i e).1.mp hle with rfl | rfl
      · exact absurd heIn h0Not
      · exact (theta222_armSite_mem_sinkHub U i).mp heIn
    · intro hi
      exact ⟨⟨armSite i, (theta222_armSite_mem_sinkHub U i).mpr hi,
              (hTouch i (armSite i)).1.mpr (Or.inr rfl)⟩,
             ⟨0, h0Not, (hTouch i 0).1.mpr (Or.inl rfl)⟩⟩
  · intro i
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, e, heNot, hle⟩
      rcases (hTouch i e).2.mp hle with rfl | rfl
      · exact absurd (by simp [sinkHubScope]) heNot
      · exact fun hi => heNot ((theta222_armSite_mem_sinkHub U i).mpr hi)
    · intro hi
      exact ⟨⟨1, by simp [sinkHubScope], (hTouch i 1).2.mpr (Or.inl rfl)⟩,
             ⟨armSite i, fun h => hi ((theta222_armSite_mem_sinkHub U i).mp h),
              (hTouch i (armSite i)).2.mpr (Or.inr rfl)⟩⟩

/-- Soundness of flipping a matched mixed scope `bothHubScope U` in `evalThetaState`. -/
lemma mixedFlip_sound {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    {T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)}
    {U v : Finset (Fin 3)} (hDisj : Disjoint v U)
    (hPremU : evalSubTNK theta222Inc T₀ (bothHubScope U) (boundaryLegs theta222Inc (bothHubScope U)) =
      evalSubTNK theta222Inc T₁ (bothHubScope U) (boundaryLegs theta222Inc (bothHubScope U))) :
    evalThetaState T₀ T₁ false false v = evalThetaState T₀ T₁ true true (v ∪ U) := by
  have hBi : (bothHubScope U).biUnion theta222Inc = Finset.univ := by
    ext l; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    fin_cases l <;> first | exact ⟨0, by simp [bothHubScope], by decide⟩
                          | exact ⟨1, by simp [bothHubScope], by decide⟩
  have hBdL := (theta222_bothHub_bdry U).1
  have hBdR := (theta222_bothHub_bdry U).2
  have hIntL : ∀ i : Fin 3, armLeftLeg i ∈ (bothHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∈ U := by
    intro i; simp [hBi, hBdL i]
  have hIntR : ∀ i : Fin 3, armRightLeg i ∈ (bothHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∈ U := by
    intro i; simp [hBi, hBdR i]
  let eA : (∀ i : Fin 3, Dom (armLeftLeg i)) ≃
      ((∀ i : ↥U, Dom (armLeftLeg i.val)) × (∀ i : ↥(Finset.univ \ U), Dom (armLeftLeg i.val))) :=
    { toFun := fun a => (fun i => a i.val, fun i => a i.val)
      invFun := fun ⟨aIn, aOut⟩ i => if h : i ∈ U then aIn ⟨i, h⟩ else aOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      left_inv := fun a => funext fun i => by by_cases h : i ∈ U <;> simp [h]
      right_inv := fun ⟨_, _⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2]) }
  let eC : (∀ i : Fin 3, Dom (armRightLeg i)) ≃
      ((∀ i : ↥U, Dom (armRightLeg i.val)) × (∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val))) :=
    { toFun := fun c => (fun i => c i.val, fun i => c i.val)
      invFun := fun ⟨cIn, cOut⟩ i => if h : i ∈ U then cIn ⟨i, h⟩ else cOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      left_inv := fun c => funext fun i => by by_cases h : i ∈ U <;> simp [h]
      right_inv := fun ⟨_, _⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2]) }
  have hEvalBoth : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
      (aOut : ∀ i : ↥(Finset.univ \ U), Dom (armLeftLeg i.val))
      (cOut : ∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val)),
      (∑ aIn : (∀ i : ↥U, Dom (armLeftLeg i.val)), ∑ cIn : (∀ i : ↥U, Dom (armRightLeg i.val)),
        T 0 (thLeg0 (eA.symm (aIn, aOut))) * T 1 (thLeg1 (eC.symm (cIn, cOut))) *
        ∏ i : ↥U, T (armSite i.val) (thLegArm i.val (aIn i) (cIn i))) =
      evalSubTNK theta222Inc T (bothHubScope U) (boundaryLegs theta222Inc (bothHubScope U))
        (fun l => match l with
          | ⟨0, h⟩ => aOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 0).mp h⟩⟩
          | ⟨1, h⟩ => aOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 1).mp h⟩⟩
          | ⟨2, h⟩ => aOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 2).mp h⟩⟩
          | ⟨3, h⟩ => cOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 0).mp h⟩⟩
          | ⟨4, h⟩ => cOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 1).mp h⟩⟩
          | ⟨5, h⟩ => cOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 2).mp h⟩⟩) := by
    intro T aOut cOut
    let xOpen : LegAssign Dom (boundaryLegs theta222Inc (bothHubScope U)) := fun l =>
      match l with
      | ⟨0, h⟩ => aOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 0).mp h⟩⟩
      | ⟨1, h⟩ => aOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 1).mp h⟩⟩
      | ⟨2, h⟩ => aOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 2).mp h⟩⟩
      | ⟨3, h⟩ => cOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 0).mp h⟩⟩
      | ⟨4, h⟩ => cOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 1).mp h⟩⟩
      | ⟨5, h⟩ => cOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 2).mp h⟩⟩
    let W := (bothHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (bothHubScope U)
    let eW : ((∀ i : ↥U, Dom (armLeftLeg i.val)) × (∀ i : ↥U, Dom (armRightLeg i.val))) ≃
        LegAssign Dom W :=
      { toFun := fun ⟨aIn, cIn⟩ l => match l with
          | ⟨0, h⟩ => aIn ⟨0, (hIntL 0).mp h⟩ | ⟨1, h⟩ => aIn ⟨1, (hIntL 1).mp h⟩ | ⟨2, h⟩ => aIn ⟨2, (hIntL 2).mp h⟩
          | ⟨3, h⟩ => cIn ⟨0, (hIntR 0).mp h⟩ | ⟨4, h⟩ => cIn ⟨1, (hIntR 1).mp h⟩ | ⟨5, h⟩ => cIn ⟨2, (hIntR 2).mp h⟩
        invFun := fun w =>
          (fun i => w ⟨armLeftLeg i.val, (hIntL i.val).mpr i.2⟩,
           fun i => w ⟨armRightLeg i.val, (hIntR i.val).mpr i.2⟩)
        left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun ⟨i, _⟩ => by fin_cases i <;> rfl)
          (funext fun ⟨i, _⟩ => by fin_cases i <;> rfl)
        right_inv := fun _ => by funext ⟨l, _⟩; fin_cases l <;> rfl }
    let eFac : (Bool ⊕ ↥U) ≃ ↥(bothHubScope U) :=
      { toFun := fun s => match s with
          | Sum.inl false => ⟨0, by simp [bothHubScope]⟩
          | Sum.inl true => ⟨1, by simp [bothHubScope]⟩
          | Sum.inr i => ⟨armSite i.val, (theta222_armSite_mem_bothHub U i.val).mpr i.2⟩
        invFun := fun e => match e with
          | ⟨0, _⟩ => Sum.inl false | ⟨1, _⟩ => Sum.inl true
          | ⟨2, h⟩ => Sum.inr ⟨0, (theta222_armSite_mem_bothHub U 0).mp h⟩
          | ⟨3, h⟩ => Sum.inr ⟨1, (theta222_armSite_mem_bothHub U 1).mp h⟩
          | ⟨4, h⟩ => Sum.inr ⟨2, (theta222_armSite_mem_bothHub U 2).mp h⟩
        left_inv := fun s => by rcases s with b | ⟨i, _⟩; cases b <;> rfl; fin_cases i <;> rfl
        right_inv := fun ⟨e, _⟩ => by fin_cases e <;> rfl }
    symm; unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro aIn _
    apply Finset.sum_congr rfl; intro cIn _
    rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_bool]
    dsimp only [eFac, Equiv.coe_fn_mk]
    rw [mul_comm (T 1 _)]
    have h0Eq : (fun l : ↥(theta222Inc 0) =>
        if h : l.val ∈ boundaryLegs theta222Inc (bothHubScope U) then xOpen ⟨l.val, h⟩
        else eW (aIn, cIn) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp [bothHubScope], l.2⟩, h⟩⟩) =
        thLeg0 (eA.symm (aIn, aOut)) := by
      funext ⟨l, hl⟩
      fin_cases l
      · by_cases h0 : (0 : Fin 3) ∈ U
        · have hnb : (0 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 0).mp h) h0
          simp [h0, hnb, thLeg0, eA, eW]; rfl
        · have hb : (0 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdL 0).mpr h0
          simp [h0, hb, thLeg0, eA, xOpen]; rfl
      · by_cases h1 : (1 : Fin 3) ∈ U
        · have hnb : (1 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 1).mp h) h1
          simp [h1, hnb, thLeg0, eA, eW]; rfl
        · have hb : (1 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdL 1).mpr h1
          simp [h1, hb, thLeg0, eA, xOpen]; rfl
      · by_cases h2 : (2 : Fin 3) ∈ U
        · have hnb : (2 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 2).mp h) h2
          simp [h2, hnb, thLeg0, eA, eW]; rfl
        · have hb : (2 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdL 2).mpr h2
          simp [h2, hb, thLeg0, eA, xOpen]; rfl
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
    have h1Eq : (fun l : ↥(theta222Inc 1) =>
        if h : l.val ∈ boundaryLegs theta222Inc (bothHubScope U) then xOpen ⟨l.val, h⟩
        else eW (aIn, cIn) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp [bothHubScope], l.2⟩, h⟩⟩) =
        thLeg1 (eC.symm (cIn, cOut)) := by
      funext ⟨l, hl⟩
      fin_cases l
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · by_cases h0 : (0 : Fin 3) ∈ U
        · have hnb : (3 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 0).mp h) h0
          simp [h0, hnb, thLeg1, eC, eW]; rfl
        · have hb : (3 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdR 0).mpr h0
          simp [h0, hb, thLeg1, eC, xOpen]; rfl
      · by_cases h1 : (1 : Fin 3) ∈ U
        · have hnb : (4 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 1).mp h) h1
          simp [h1, hnb, thLeg1, eC, eW]; rfl
        · have hb : (4 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdR 1).mpr h1
          simp [h1, hb, thLeg1, eC, xOpen]; rfl
      · by_cases h2 : (2 : Fin 3) ∈ U
        · have hnb : (5 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 2).mp h) h2
          simp [h2, hnb, thLeg1, eC, eW]; rfl
        · have hb : (5 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdR 2).mpr h2
          simp [h2, hb, thLeg1, eC, xOpen]; rfl
    rw [h0Eq, h1Eq]; congr 1
    apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
    apply congrArg (T (armSite i)); funext ⟨l, hl⟩
    dsimp only at hl
    match i with
    | 0 =>
      have hnb0 : (0 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 0).mp h) hi
      have hnb3 : (3 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 0).mp h) hi
      match l with
      | 0 => simp [hnb0, thLegArm, armLeftLeg, eW]; rfl
      | 3 => simp [hnb3, show (3 : Fin 6) ≠ armLeftLeg 0 by decide, thLegArm, eW]; rfl
      | 1 | 2 | 4 | 5 => exact absurd hl (by decide)
    | 1 =>
      have hnb1 : (1 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 1).mp h) hi
      have hnb4 : (4 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 1).mp h) hi
      match l with
      | 1 => simp [hnb1, thLegArm, armLeftLeg, eW]; rfl
      | 4 => simp [hnb4, show (4 : Fin 6) ≠ armLeftLeg 1 by decide, thLegArm, eW]; rfl
      | 0 | 2 | 3 | 5 => exact absurd hl (by decide)
    | 2 =>
      have hnb2 : (2 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 2).mp h) hi
      have hnb5 : (5 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 2).mp h) hi
      match l with
      | 2 => simp [hnb2, thLegArm, armLeftLeg, eW]; rfl
      | 5 => simp [hnb5, show (5 : Fin 6) ≠ armLeftLeg 2 by decide, thLegArm, eW]; rfl
      | 0 | 1 | 3 | 4 => exact absurd hl (by decide)
  have hFactor : ∀ (b : Bool),
      evalThetaState T₀ T₁ b b (if b then v ∪ U else v) =
        ∑ aOut : (∀ i : ↥(Finset.univ \ U), Dom (armLeftLeg i.val)),
        ∑ cOut : (∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val)),
          (∏ i : ↥(Finset.univ \ U),
            (if i.val ∈ v then T₁ (armSite i.val) else T₀ (armSite i.val))
              (thLegArm i.val (aOut i) (cOut i))) *
          evalSubTNK theta222Inc (if b then T₁ else T₀) (bothHubScope U)
            (boundaryLegs theta222Inc (bothHubScope U))
            (fun l => match l with
              | ⟨0, h⟩ => aOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 0).mp h⟩⟩
              | ⟨1, h⟩ => aOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 1).mp h⟩⟩
              | ⟨2, h⟩ => aOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdL 2).mp h⟩⟩
              | ⟨3, h⟩ => cOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 0).mp h⟩⟩
              | ⟨4, h⟩ => cOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 1).mp h⟩⟩
              | ⟨5, h⟩ => cOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 2).mp h⟩⟩) := by
    intro b
    let eIdx : (↥U ⊕ ↥(Finset.univ \ U)) ≃ Fin 3 :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : i ∈ U then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        left_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩; simp [hi]; simp [(Finset.mem_sdiff.mp hi).2]
        right_inv := fun i => by by_cases h : i ∈ U <;> simp [h] }
    unfold evalThetaState
    rw [← Equiv.sum_comp eA.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eC.symm, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro aOut _
    conv_lhs => arg 2; ext aIn; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro cOut _
    rw [← hEvalBoth (if b then T₁ else T₀) aOut cOut, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro aIn _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro cIn _
    have hInPt : ∀ i : ↥U,
        (if i.val ∈ (if b then v ∪ U else v) then T₁ (armSite i.val) else T₀ (armSite i.val))
          (thLegArm i.val (eA.symm (aIn, aOut) i.val) (eC.symm (cIn, cOut) i.val)) =
        (if b then T₁ else T₀) (armSite i.val) (thLegArm i.val (aIn i) (cIn i)) := fun ⟨i, hi⟩ => by
      have hni : i ∉ v := Finset.disjoint_right.mp hDisj hi
      cases b <;> simp [eA, eC, hi, hni]
    have hOutPt : ∀ i : ↥(Finset.univ \ U),
        (if i.val ∈ (if b then v ∪ U else v) then T₁ (armSite i.val) else T₀ (armSite i.val))
          (thLegArm i.val (eA.symm (aIn, aOut) i.val) (eC.symm (cIn, cOut) i.val)) =
        (if i.val ∈ v then T₁ (armSite i.val) else T₀ (armSite i.val))
          (thLegArm i.val (aOut i) (cOut i)) := fun ⟨i, hi⟩ => by
      have hni : i ∉ U := (Finset.mem_sdiff.mp hi).2
      cases b <;> simp [eA, eC, hni]
    have hProdSplit : (∏ i : Fin 3,
        (if i ∈ (if b then v ∪ U else v) then T₁ (armSite i) else T₀ (armSite i))
          (thLegArm i (eA.symm (aIn, aOut) i) (eC.symm (cIn, cOut) i))) =
      (∏ i : ↥U, (if b then T₁ else T₀) (armSite i.val) (thLegArm i.val (aIn i) (cIn i))) *
      (∏ i : ↥(Finset.univ \ U),
        (if i.val ∈ v then T₁ (armSite i.val) else T₀ (armSite i.val))
          (thLegArm i.val (aOut i) (cOut i))) := by
      rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl; intro i _; exact hInPt i
      · apply Finset.prod_congr rfl; intro i _; exact hOutPt i
    have hH : ∀ (h0 : Fin 5), (if b then T₁ h0 else T₀ h0) = (if b then T₁ else T₀) h0 := fun _ => by
      cases b <;> rfl
    rw [hProdSplit, hH 0, hH 1]
    ring
  have hF := hFactor false; simp only [Bool.false_eq_true, ↓reduceIte] at hF
  have hT := hFactor true; simp only [↓reduceIte] at hT
  rw [hF, hT, hPremU]

/-- Soundness of flipping a matched sink-only scope `sinkHubScope U` when source hub `0` is
anchored (`T₀ 0 = T₁ 0`). -/
lemma anchoredSinkFlip_sound {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    {T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)}
    {U v : Finset (Fin 3)} (hDisj : Disjoint v U)
    (hHub0 : T₀ 0 = T₁ 0)
    (hPremU : evalSubTNK theta222Inc T₀ (sinkHubScope U) (boundaryLegs theta222Inc (sinkHubScope U)) =
      evalSubTNK theta222Inc T₁ (sinkHubScope U) (boundaryLegs theta222Inc (sinkHubScope U))) :
    evalThetaState T₀ T₁ false false v = evalThetaState T₀ T₁ true true (v ∪ U) := by
  have hBdL := (theta222_sinkHub_bdry U).1
  have hBdR := (theta222_sinkHub_bdry U).2
  have hBiL : ∀ i : Fin 3, armLeftLeg i ∈ (sinkHubScope U).biUnion theta222Inc ↔ i ∈ U := by
    intro i; simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨e, he, hle⟩
      have hSite : e = 0 ∨ e = armSite i := by fin_cases i <;> fin_cases e <;> simp [armLeftLeg, armSite, theta222Inc] at hle ⊢
      rcases hSite with rfl | rfl
      · exfalso
        simp only [sinkHubScope, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at he
        rcases he with h | ⟨j, _, hj⟩
        · exact absurd h (by decide)
        · fin_cases j <;> exact absurd hj (by decide)
      · exact (theta222_armSite_mem_sinkHub U i).mp he
    · intro hi
      exact ⟨armSite i, (theta222_armSite_mem_sinkHub U i).mpr hi, by fin_cases i <;> decide⟩
  have hBiR : ∀ i : Fin 3, armRightLeg i ∈ (sinkHubScope U).biUnion theta222Inc := fun i =>
    Finset.mem_biUnion.mpr ⟨1, by simp [sinkHubScope], by fin_cases i <;> decide⟩
  have hIntL : ∀ i : Fin 3, armLeftLeg i ∉ (sinkHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (sinkHubScope U) := by
    intro i h; exact (Finset.mem_sdiff.mp h).2 ((hBdL i).mpr ((hBiL i).mp (Finset.mem_sdiff.mp h).1))
  have hIntR : ∀ i : Fin 3, armRightLeg i ∈ (sinkHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (sinkHubScope U) ↔ i ∈ U := by
    intro i; simp [hBiR i, hBdR i]
  let eC : (∀ i : Fin 3, Dom (armRightLeg i)) ≃
      ((∀ i : ↥U, Dom (armRightLeg i.val)) × (∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val))) :=
    { toFun := fun c => (fun i => c i.val, fun i => c i.val)
      invFun := fun ⟨cIn, cOut⟩ i => if h : i ∈ U then cIn ⟨i, h⟩ else cOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      left_inv := fun c => funext fun i => by by_cases h : i ∈ U <;> simp [h]
      right_inv := fun ⟨_, _⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2]) }
  have hEvalSink : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
      (a : ∀ i : Fin 3, Dom (armLeftLeg i))
      (cOut : ∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val)),
      (∑ cIn : (∀ i : ↥U, Dom (armRightLeg i.val)),
        T 1 (thLeg1 (eC.symm (cIn, cOut))) *
        ∏ i : ↥U, T (armSite i.val) (thLegArm i.val (a i.val) (cIn i))) =
      evalSubTNK theta222Inc T (sinkHubScope U) (boundaryLegs theta222Inc (sinkHubScope U))
        (fun l => match l with
          | ⟨0, _⟩ => a 0 | ⟨1, _⟩ => a 1 | ⟨2, _⟩ => a 2
          | ⟨3, h⟩ => cOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 0).mp h⟩⟩
          | ⟨4, h⟩ => cOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 1).mp h⟩⟩
          | ⟨5, h⟩ => cOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 2).mp h⟩⟩) := by
    intro T a cOut
    let xOpen : LegAssign Dom (boundaryLegs theta222Inc (sinkHubScope U)) := fun l =>
      match l with
      | ⟨0, _⟩ => a 0 | ⟨1, _⟩ => a 1 | ⟨2, _⟩ => a 2
      | ⟨3, h⟩ => cOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 0).mp h⟩⟩
      | ⟨4, h⟩ => cOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 1).mp h⟩⟩
      | ⟨5, h⟩ => cOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 2).mp h⟩⟩
    let W := (sinkHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (sinkHubScope U)
    let eW : (∀ i : ↥U, Dom (armRightLeg i.val)) ≃ LegAssign Dom W :=
      { toFun := fun cIn l => match l with
          | ⟨0, h⟩ => absurd h (hIntL 0) | ⟨1, h⟩ => absurd h (hIntL 1) | ⟨2, h⟩ => absurd h (hIntL 2)
          | ⟨3, h⟩ => cIn ⟨0, (hIntR 0).mp h⟩ | ⟨4, h⟩ => cIn ⟨1, (hIntR 1).mp h⟩ | ⟨5, h⟩ => cIn ⟨2, (hIntR 2).mp h⟩
        invFun := fun w i => w ⟨armRightLeg i.val, (hIntR i.val).mpr i.2⟩
        left_inv := fun cIn => funext fun ⟨i, _⟩ => by fin_cases i <;> rfl
        right_inv := fun w => by
          funext ⟨l, hl⟩
          match l with
          | 0 => exact absurd hl (hIntL 0)
          | 1 => exact absurd hl (hIntL 1)
          | 2 => exact absurd hl (hIntL 2)
          | 3 | 4 | 5 => rfl }
    let eFac : Option ↥U ≃ ↥(sinkHubScope U) :=
      { toFun := fun s => match s with
          | none => ⟨1, by simp [sinkHubScope]⟩
          | some i => ⟨armSite i.val, (theta222_armSite_mem_sinkHub U i.val).mpr i.2⟩
        invFun := fun e => match e with
          | ⟨0, h⟩ => absurd h (by
              simp only [sinkHubScope, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
              rintro (h' | ⟨i, _, hi⟩)
              · exact absurd h' (by decide)
              · fin_cases i <;> exact absurd hi (by decide))
          | ⟨1, _⟩ => none
          | ⟨2, h⟩ => some ⟨0, (theta222_armSite_mem_sinkHub U 0).mp h⟩
          | ⟨3, h⟩ => some ⟨1, (theta222_armSite_mem_sinkHub U 1).mp h⟩
          | ⟨4, h⟩ => some ⟨2, (theta222_armSite_mem_sinkHub U 2).mp h⟩
        left_inv := fun s => by cases s with | none => rfl | some i => rcases i with ⟨i, _⟩; fin_cases i <;> rfl
        right_inv := fun ⟨e, he⟩ => by
          match e with
          | 0 =>
            exfalso
            simp only [sinkHubScope, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at he
            rcases he with h' | ⟨i, _, hi⟩
            · exact absurd h' (by decide)
            · fin_cases i <;> exact absurd hi (by decide)
          | 1 | 2 | 3 | 4 => rfl }
    symm; unfold evalSubTNK
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro cIn _
    rw [← Equiv.prod_comp eFac, Fintype.prod_option]
    dsimp only [eFac, Equiv.coe_fn_mk]
    have h1Eq : (fun l : ↥(theta222Inc 1) =>
        if h : l.val ∈ boundaryLegs theta222Inc (sinkHubScope U) then xOpen ⟨l.val, h⟩
        else eW cIn ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp [sinkHubScope], l.2⟩, h⟩⟩) =
        thLeg1 (eC.symm (cIn, cOut)) := by
      funext ⟨l, hl⟩
      fin_cases l
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · by_cases h0 : (0 : Fin 3) ∈ U
        · have hnb : (3 : Fin 6) ∉ boundaryLegs theta222Inc (sinkHubScope U) := fun h => ((hBdR 0).mp h) h0
          simp [h0, hnb, thLeg1, eC, eW]; rfl
        · have hb : (3 : Fin 6) ∈ boundaryLegs theta222Inc (sinkHubScope U) := (hBdR 0).mpr h0
          simp [h0, hb, thLeg1, eC, xOpen]; rfl
      · by_cases h1 : (1 : Fin 3) ∈ U
        · have hnb : (4 : Fin 6) ∉ boundaryLegs theta222Inc (sinkHubScope U) := fun h => ((hBdR 1).mp h) h1
          simp [h1, hnb, thLeg1, eC, eW]; rfl
        · have hb : (4 : Fin 6) ∈ boundaryLegs theta222Inc (sinkHubScope U) := (hBdR 1).mpr h1
          simp [h1, hb, thLeg1, eC, xOpen]; rfl
      · by_cases h2 : (2 : Fin 3) ∈ U
        · have hnb : (5 : Fin 6) ∉ boundaryLegs theta222Inc (sinkHubScope U) := fun h => ((hBdR 2).mp h) h2
          simp [h2, hnb, thLeg1, eC, eW]; rfl
        · have hb : (5 : Fin 6) ∈ boundaryLegs theta222Inc (sinkHubScope U) := (hBdR 2).mpr h2
          simp [h2, hb, thLeg1, eC, xOpen]; rfl
    rw [h1Eq]; congr 1
    apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
    apply congrArg (T (armSite i)); funext ⟨l, hl⟩
    dsimp only at hl
    match i with
    | 0 =>
      have hb0 : (0 : Fin 6) ∈ boundaryLegs theta222Inc (sinkHubScope U) := (hBdL 0).mpr hi
      have hnb3 : (3 : Fin 6) ∉ boundaryLegs theta222Inc (sinkHubScope U) := fun h => ((hBdR 0).mp h) hi
      match l with
      | 0 => simp [hb0, thLegArm, armLeftLeg]; rfl
      | 3 => simp [hnb3, show (3 : Fin 6) ≠ armLeftLeg 0 by decide, thLegArm, eW]; rfl
      | 1 | 2 | 4 | 5 => exact absurd hl (by decide)
    | 1 =>
      have hb1 : (1 : Fin 6) ∈ boundaryLegs theta222Inc (sinkHubScope U) := (hBdL 1).mpr hi
      have hnb4 : (4 : Fin 6) ∉ boundaryLegs theta222Inc (sinkHubScope U) := fun h => ((hBdR 1).mp h) hi
      match l with
      | 1 => simp [hb1, thLegArm, armLeftLeg]; rfl
      | 4 => simp [hnb4, show (4 : Fin 6) ≠ armLeftLeg 1 by decide, thLegArm, eW]; rfl
      | 0 | 2 | 3 | 5 => exact absurd hl (by decide)
    | 2 =>
      have hb2 : (2 : Fin 6) ∈ boundaryLegs theta222Inc (sinkHubScope U) := (hBdL 2).mpr hi
      have hnb5 : (5 : Fin 6) ∉ boundaryLegs theta222Inc (sinkHubScope U) := fun h => ((hBdR 2).mp h) hi
      match l with
      | 2 => simp [hb2, thLegArm, armLeftLeg]; rfl
      | 5 => simp [hnb5, show (5 : Fin 6) ≠ armLeftLeg 2 by decide, thLegArm, eW]; rfl
      | 0 | 1 | 3 | 4 => exact absurd hl (by decide)
  have hFactor : ∀ (b : Bool),
      evalThetaState T₀ T₁ b b (if b then v ∪ U else v) =
        ∑ a : (∀ i : Fin 3, Dom (armLeftLeg i)),
        ∑ cOut : (∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val)),
          (T₀ 0 (thLeg0 a) *
            ∏ i : ↥(Finset.univ \ U),
              (if i.val ∈ v then T₁ (armSite i.val) else T₀ (armSite i.val))
                (thLegArm i.val (a i.val) (cOut i))) *
          evalSubTNK theta222Inc (if b then T₁ else T₀) (sinkHubScope U)
            (boundaryLegs theta222Inc (sinkHubScope U))
            (fun l => match l with
              | ⟨0, _⟩ => a 0 | ⟨1, _⟩ => a 1 | ⟨2, _⟩ => a 2
              | ⟨3, h⟩ => cOut ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 0).mp h⟩⟩
              | ⟨4, h⟩ => cOut ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 1).mp h⟩⟩
              | ⟨5, h⟩ => cOut ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hBdR 2).mp h⟩⟩) := by
    intro b
    let eIdx : (↥U ⊕ ↥(Finset.univ \ U)) ≃ Fin 3 :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : i ∈ U then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        left_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩; simp [hi]; simp [(Finset.mem_sdiff.mp hi).2]
        right_inv := fun i => by by_cases h : i ∈ U <;> simp [h] }
    unfold evalThetaState
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp eC.symm, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro cOut _
    rw [← hEvalSink (if b then T₁ else T₀) a cOut, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro cIn _
    have hInPt : ∀ i : ↥U,
        (if i.val ∈ (if b then v ∪ U else v) then T₁ (armSite i.val) else T₀ (armSite i.val))
          (thLegArm i.val (a i.val) (eC.symm (cIn, cOut) i.val)) =
        (if b then T₁ else T₀) (armSite i.val) (thLegArm i.val (a i.val) (cIn i)) := fun ⟨i, hi⟩ => by
      have hni : i ∉ v := Finset.disjoint_right.mp hDisj hi
      cases b <;> simp [eC, hi, hni]
    have hOutPt : ∀ i : ↥(Finset.univ \ U),
        (if i.val ∈ (if b then v ∪ U else v) then T₁ (armSite i.val) else T₀ (armSite i.val))
          (thLegArm i.val (a i.val) (eC.symm (cIn, cOut) i.val)) =
        (if i.val ∈ v then T₁ (armSite i.val) else T₀ (armSite i.val))
          (thLegArm i.val (a i.val) (cOut i)) := fun ⟨i, hi⟩ => by
      have hni : i ∉ U := (Finset.mem_sdiff.mp hi).2
      cases b <;> simp [eC, hni]
    have hProdSplit : (∏ i : Fin 3,
        (if i ∈ (if b then v ∪ U else v) then T₁ (armSite i) else T₀ (armSite i))
          (thLegArm i (a i) (eC.symm (cIn, cOut) i))) =
      (∏ i : ↥U, (if b then T₁ else T₀) (armSite i.val) (thLegArm i.val (a i.val) (cIn i))) *
      (∏ i : ↥(Finset.univ \ U),
        (if i.val ∈ v then T₁ (armSite i.val) else T₀ (armSite i.val))
          (thLegArm i.val (a i.val) (cOut i))) := by
      rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl; intro i _; exact hInPt i
      · apply Finset.prod_congr rfl; intro i _; exact hOutPt i
    have hH0 : (if b then T₁ 0 else T₀ 0) = T₀ 0 := by cases b <;> simp [hHub0]
    have hH1 : (if b then T₁ 1 else T₀ 1) = (if b then T₁ else T₀) 1 := by cases b <;> rfl
    rw [hProdSplit, hH0, hH1]
    ring
  have hF := hFactor false; simp only [Bool.false_eq_true, ↓reduceIte] at hF
  have hT := hFactor true; simp only [↓reduceIte] at hT
  rw [hF, hT, hPremU]

private lemma evalThetaState_eq_of_obsMid_diff {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    {T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)}
    {O v₁ v₂ : Finset (Fin 3)}
    (hObsEq : ∀ i ∈ O, T₀ (armSite i) = T₁ (armSite i))
    (hDiff : v₁ \ O = v₂ \ O) (b₀ b₁ : Bool) :
    evalThetaState T₀ T₁ b₀ b₁ v₁ = evalThetaState T₀ T₁ b₀ b₁ v₂ := by
  unfold evalThetaState
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro c _
  congr 1
  apply Finset.prod_congr rfl; intro i _
  by_cases hiO : i ∈ O
  · rw [hObsEq i hiO]; simp
  · have hIff : i ∈ v₁ ↔ i ∈ v₂ := by
      have h := Finset.ext_iff.mp hDiff i
      simpa [Finset.mem_sdiff, hiO] using h
    simp [hIff]

/-- General path-replay soundness for `expandByObs O M` whenever every `i ∈ O` has matching
midpoint singleton and every `U₀ ∈ M` supports a flip `(false,false,v) ↔ (true,true,v ∪ U₀)`. -/
private lemma lockedStep_expand_sound_gen {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    {T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)}
    {O : Finset (Fin 3)} {M : Finset (Finset (Fin 3))}
    (hObsEq : ∀ i ∈ O, T₀ (armSite i) = T₁ (armSite i))
    (hFlip : ∀ U₀ ∈ M, ∀ v : Finset (Fin 3), Disjoint v U₀ →
      evalThetaState T₀ T₁ false false v = evalThetaState T₀ T₁ true true (v ∪ U₀))
    (hReach : Relation.ReflTransGen (lockedStep (expandByObs O M)) (false, ∅) (true, Finset.univ)) :
    evalFullTNK theta222Inc T₀ ∅ = evalFullTNK theta222Inc T₁ ∅ := by
  have hStepEq : ∀ {s₁ s₂ : Bool × Finset (Fin 3)},
      lockedStep (expandByObs O M) s₁ s₂ →
      evalThetaState T₀ T₁ s₁.1 s₁.1 s₁.2 = evalThetaState T₀ T₁ s₂.1 s₂.1 s₂.2 := by
    intro s₁ s₂ hStep
    have hOneDir : ∀ (v U : Finset (Fin 3)), U ∈ expandByObs O M → Disjoint v U →
        evalThetaState T₀ T₁ false false v = evalThetaState T₀ T₁ true true (v ∪ U) := by
      intro v U hU hDisj
      rcases (Finset.mem_filter.mp hU).2 with ⟨U₀, hU₀M, hUdiff⟩
      have hDisj0 : Disjoint (v \ O) U₀ := by
        rw [Finset.disjoint_left]
        intro i hi hv0
        have hiV : i ∈ v := (Finset.mem_sdiff.mp hi).1
        have hiNO : i ∉ O := (Finset.mem_sdiff.mp hi).2
        have hiUdiff : i ∈ U \ O := hUdiff.symm ▸ Finset.mem_sdiff.mpr ⟨hv0, hiNO⟩
        exact Finset.disjoint_left.mp hDisj hiV (Finset.mem_sdiff.mp hiUdiff).1
      have hL : evalThetaState T₀ T₁ false false v = evalThetaState T₀ T₁ false false (v \ O) :=
        evalThetaState_eq_of_obsMid_diff hObsEq (by ext i; simp) false false
      have hR : evalThetaState T₀ T₁ true true ((v \ O) ∪ U₀) = evalThetaState T₀ T₁ true true (v ∪ U) := by
        apply evalThetaState_eq_of_obsMid_diff hObsEq _ true true
        ext i
        have hiDiff := Finset.ext_iff.mp hUdiff i
        simp only [Finset.mem_sdiff, Finset.mem_union] at hiDiff ⊢
        tauto
      exact hL.trans ((hFlip U₀ hU₀M (v \ O) hDisj0).trans hR)
    rcases hStep with ⟨h1, h2, U, hU, hDisj, hUn⟩ | ⟨h1, h2, U, hU, hDisj, hUn⟩
    · rw [h1, h2, hUn]; exact hOneDir s₁.2 U hU hDisj
    · rw [h1, h2, hUn]; exact (hOneDir s₂.2 U hU hDisj).symm
  have hWalk : ∀ s : Bool × Finset (Fin 3),
      Relation.ReflTransGen (lockedStep (expandByObs O M)) (false, ∅) s →
      evalThetaState T₀ T₁ false false ∅ = evalThetaState T₀ T₁ s.1 s.1 s.2 := by
    intro s hs
    induction hs with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hStepEq hstep)
  funext x
  rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x,
      (evalThetaState_endpoints T₀ T₁).1, (evalThetaState_endpoints T₀ T₁).2]
  exact hWalk (true, Finset.univ) hReach

/-- The 4-tuple of scalar ratios `(r₀, r₁, r₂, r_h)` for boundary menu `idx : Fin 8`. -/
def boundaryRatios (K : Type) [Field K] (idx : Fin 8) : (Fin 3 → K) × K :=
  match idx with
  | 0 => (fun | 0 => 1  | 1 => 1  | 2 => -1,  1)       -- boundary 15
  | 1 => (fun | 0 => 1  | 1 => -1 | 2 => 1,   1)       -- boundary 51
  | 2 => (fun | 0 => -1 | 1 => 1  | 2 => 1,   1)       -- boundary 85
  | 3 => (fun | 0 => 1  | 1 => -1 | 2 => -1, -1)       -- boundary 60
  | 4 => (fun | 0 => -1 | 1 => 1  | 2 => -1, -1)       -- boundary 90
  | 5 => (fun | 0 => -1 | 1 => -1 | 2 => 1,  -1)       -- boundary 102
  | 6 => (fun | 0 => -1 | 1 => -1 | 2 => -1,  1)       -- boundary 105
  | 7 => (fun | 0 => 2  | 1 => 2  | 2 => 2,  (2 : K)⁻¹) -- boundary 22

private def boundaryMaskAt : Fin 8 → ℕ
  | 0 => 15 | 1 => 51 | 2 => 85 | 3 => 60
  | 4 => 90 | 5 => 102 | 6 => 105 | 7 => 22

private lemma boundaryRatios_spec {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1)
    (idx : Fin 8) :
    (∀ i : Fin 3, (boundaryRatios K idx).1 i ≠ 0) ∧
    (boundaryRatios K idx).2 ≠ 0 ∧
    (∀ U : Finset (Fin 3), (boundaryMaskAt idx).testBit (encodeMask3 U) = true →
      (boundaryRatios K idx).2 * ∏ i ∈ U, (boundaryRatios K idx).1 i = 1) ∧
    (boundaryRatios K idx).2 * ∏ i : Fin 3, (boundaryRatios K idx).1 i ≠ 1 := by
  have hNeg1Ne1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hInv2Ne0 : (2 : K)⁻¹ ≠ 0 := inv_ne_zero h2
  have hNeg1Ne0 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hProd4 : (2 : K)⁻¹ * (2 * 2 * 2) = 4 := by
    have hMul : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    calc (2 : K)⁻¹ * (2 * 2 * 2) = ((2 : K)⁻¹ * 2) * (2 * 2) := by ring
      _ = 1 * (2 * 2) := by rw [hMul]
      _ = 4 := by norm_num
  have hProd2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  have hProdEval : ∀ (f : Fin 3 → K) (S : Finset (Fin 3)),
      (∏ i ∈ S, f i) =
        (if (0 : Fin 3) ∈ S then f 0 else 1) *
        (if (1 : Fin 3) ∈ S then f 1 else 1) *
        (if (2 : Fin 3) ∈ S then f 2 else 1) := by
    intro f S
    have hS : S = Finset.univ.filter (· ∈ S) := by ext i; simp
    conv_lhs => rw [hS]
    rw [Finset.prod_filter, Fin.prod_univ_three]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases idx <;> fin_cases i <;> simp [boundaryRatios, h2, hNeg1Ne0]
  · fin_cases idx <;> simp [boundaryRatios, hNeg1Ne0, hInv2Ne0]
  · intro U hU
    rw [hProdEval _ U]
    fin_cases idx <;>
      (by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;> by_cases h2' : (2 : Fin 3) ∈ U <;>
       simp only [encodeMask3, h0, h1, h2', ↓reduceIte] at hU ⊢ <;>
       first | (exfalso; revert hU; decide)
             | (simp only [boundaryRatios, mul_one, one_mul, mul_neg, neg_neg, hProd2]))
  · fin_cases idx <;> simp only [boundaryRatios, Fin.prod_univ_three] <;>
      first | (norm_num; exact hNeg1Ne1) | (rw [hProd4]; exact h4)

/-- Construct a dimension-1 (`PUnit`) scalar twin on `theta222Inc` with world 0 equal to `1`
everywhere, and world 1 placing `1` at source hub `0`, `rh` at sink hub `1`, and `r i` at
midpoint `armSite i`. -/
def lockedScalarT (K : Type) [Field K] (r : Fin 3 → K) (rh : K) (w : Bool) :
    ∀ e : Fin 5, HNTensorK K (fun _ : Fin 6 => PUnit) (theta222Inc e) := fun e _ =>
  if !w then 1
  else match e with
    | 0 => 1
    | 1 => rh
    | 2 => r 0
    | 3 => r 1
    | 4 => r 2

private lemma evalSubTNK_lockedScalarT {K : Type} [Field K] (r : Fin 3 → K) (rh : K)
    (A : Finset (Fin 5)) (O : Finset (Fin 6)) (x : LegAssign (fun _ : Fin 6 => PUnit) O) :
    evalSubTNK theta222Inc (lockedScalarT K r rh false) A O x = 1 ∧
    evalSubTNK theta222Inc (lockedScalarT K r rh true) A O x =
      (if (1 : Fin 5) ∈ A then rh else 1) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin 3 => armSite i ∈ A), r i := by
  constructor
  · rw [evalSubTNK_dim1]; apply Finset.prod_eq_one; intro e _; rfl
  · rw [evalSubTNK_dim1]
    have hProd : ∀ S : Finset (Fin 5),
        (∏ e ∈ S, lockedScalarT K r rh true e (fun _ => PUnit.unit)) =
        (if (1 : Fin 5) ∈ S then rh else 1) *
        (if (2 : Fin 5) ∈ S then r 0 else 1) *
        (if (3 : Fin 5) ∈ S then r 1 else 1) *
        (if (4 : Fin 5) ∈ S then r 2 else 1) := by
      intro S
      have hSub : S = (Finset.univ : Finset (Fin 5)).filter (· ∈ S) := by ext e; simp
      rw [hSub, Finset.prod_filter, Fin.prod_univ_five]
      simp only [lockedScalarT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (0 : Fin 5) ∈ S <;> simp [h0]
    rw [hProd A]
    have hArm : (∏ i ∈ Finset.univ.filter (fun i : Fin 3 => armSite i ∈ A), r i) =
        (if (2 : Fin 5) ∈ A then r 0 else 1) *
        (if (3 : Fin 5) ∈ A then r 1 else 1) *
        (if (4 : Fin 5) ∈ A then r 2 else 1) := by
      rw [Finset.prod_filter, Fin.prod_univ_three]; rfl
    rw [hArm]; ring

/-- Core scalar-twin lemma: whenever `lockedHasScalarCert (menuToNat (expandByObs O M)) = true`,
there is an explicit dimension-1 twin on `theta222Inc` agreeing on `{0}`, all `{armSite i}`
(`i ∈ O`), all `bothHubScope U` (`U ∈ M`), and all `sinkHubScope U` (`U ∈ M`), over any field `K`
with `(2 : K) ≠ 0` and `(4 : K) ≠ 1`. -/
private lemma exists_dim1_twin_of_scalarCert {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1)
    (O : Finset (Fin 3)) (M : Finset (Finset (Fin 3)))
    (hCert : lockedHasScalarCert (menuToNat (expandByObs O M)) = true) :
    ∃ (r : Fin 3 → K) (rh : K),
      (∀ i ∈ O, r i = 1) ∧
      (∀ U ∈ M, rh * ∏ i ∈ U, r i = 1) ∧
      rh * ∏ i : Fin 3, r i ≠ 1 := by
  by_cases hMEmp : M = ∅
  · refine ⟨fun _ => 1, -1, fun _ _ => rfl, fun U hU => by simp [hMEmp] at hU, ?_⟩
    simp only [Finset.prod_const_one, mul_one]
    exact fun h => h2 (by linear_combination -h)
  · rcases Finset.nonempty_iff_ne_empty.mpr hMEmp with ⟨U₀, hU₀⟩
    have hExIdx : ∃ idx : Fin 8,
        ((menuToNat (expandByObs O M)) &&& boundaryMaskAt idx) = menuToNat (expandByObs O M) := by
      unfold lockedHasScalarCert lockedMaxBoundaryMenus at hCert
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hCert
      rcases hCert with h | h | h | h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
      · exact ⟨6, h⟩
      · exact ⟨7, h⟩
    rcases hExIdx with ⟨idx, hSubMask⟩
    rcases boundaryRatios_spec (K := K) h2 h4 idx with ⟨hrNe0, hrhNe0, hProd1, hTotalNe1⟩
    have hBitInB : ∀ U ∈ expandByObs O M, (boundaryMaskAt idx).testBit (encodeMask3 U) = true := by
      intro U hU
      have hBitM : (menuToNat (expandByObs O M)).testBit (encodeMask3 U) = true := by
        rw [testBit_menuToNat_iff (expandByObs O M) ⟨encodeMask3 U, encodeMask3_lt U⟩,
            decodeMask3_encodeMask3]
        exact hU
      have hAnd := congrArg (fun n => n.testBit (encodeMask3 U)) hSubMask
      rw [Nat.testBit_and, hBitM] at hAnd
      simpa using hAnd
    refine ⟨(boundaryRatios K idx).1, (boundaryRatios K idx).2, ?_, ?_, hTotalNe1⟩
    · intro i hiO
      have hBase : U₀ \ O ∈ expandByObs O M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, U₀, hU₀, by ext j; simp⟩
      have hIns : insert i (U₀ \ O) ∈ expandByObs O M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, U₀, hU₀, by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hj : j = i
          · subst hj; simp [hiO]
          · simp [hj]⟩
      have hP1 := hProd1 (U₀ \ O) (hBitInB _ hBase)
      have hP2 := hProd1 (insert i (U₀ \ O)) (hBitInB _ hIns)
      have hni : i ∉ U₀ \ O := fun h => (Finset.mem_sdiff.mp h).2 hiO
      rw [Finset.prod_insert hni] at hP2
      have hEq : (boundaryRatios K idx).1 i *
          ((boundaryRatios K idx).2 * ∏ j ∈ U₀ \ O, (boundaryRatios K idx).1 j) = 1 := by
        calc (boundaryRatios K idx).1 i *
            ((boundaryRatios K idx).2 * ∏ j ∈ U₀ \ O, (boundaryRatios K idx).1 j)
            = (boundaryRatios K idx).2 * ((boundaryRatios K idx).1 i *
                ∏ j ∈ U₀ \ O, (boundaryRatios K idx).1 j) := by ring
          _ = 1 := hP2
      rw [hP1, mul_one] at hEq
      exact hEq
    · intro U hUM
      exact hProd1 U (hBitInB U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, U, hUM, rfl⟩))

private lemma build_dim1_twin_theta222 {K : Type} [Field K]
    {P : Finset (Finset (Fin 5))} {r : Fin 3 → K} {rh : K}
    (hPrem : ∀ A ∈ P, (if (1 : Fin 5) ∈ A then rh else 1) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin 3 => armSite i ∈ A), r i = 1)
    (hTotal : rh * ∏ i : Fin 3, r i ≠ 1) :
    TwinLE K theta222Inc P 1 := by
  refine ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => le_rfl, lockedScalarT K r rh false, lockedScalarT K r rh true, ?_, ?_⟩
  · intro A hA; funext x
    rw [(evalSubTNK_lockedScalarT r rh A _ x).1, (evalSubTNK_lockedScalarT r rh A _ x).2, hPrem A hA]
  · intro hEq
    have h0 := congrFun hEq emptyLegAssign
    unfold evalFullTNK at h0
    rw [(evalSubTNK_lockedScalarT r rh Finset.univ ∅ emptyLegAssign).1,
        (evalSubTNK_lockedScalarT r rh Finset.univ ∅ emptyLegAssign).2] at h0
    simp only [Finset.mem_univ, ↓reduceIte, Finset.filter_true] at h0
    exact hTotal h0.symm

/-- **HEADLINE THEOREM 1A (`lockedHubTheta222_entailsK_iff`):**
Over any field `K` with `(2 : K) ≠ 0` and `(4 : K) ≠ 1` (in particular `ℚ`, `ℝ`, `ℂ`, and every
`[CharZero K]`), a mixed-only premise family `P` on `Θ(2,2,2)` entails the full contraction
**if and only if** `(true, univ)` is reachable from `(false, ∅)` via `lockedStep` on its
observed-expanded mask menu (equivalently `lockedReachableBool = true`). -/
theorem lockedHubTheta222_entailsK_iff {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1)
    {P : Finset (Finset (Fin 5))} (hMix : IsMixedOnlyTheta222 P) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) ↔
      Relation.ReflTransGen (lockedStep (expandByObs (obsMidpoints P) (mixedMasks P)))
        (false, ∅) (true, Finset.univ) := by
  let O := obsMidpoints P
  let M := mixedMasks P
  let E := expandByObs O M
  constructor
  · intro hEnt
    by_cases hR : lockedReachableBool (menuToNat E) = true
    · exact lockedReachableBool_sound E hR
    · exfalso
      have hCert : lockedHasScalarCert (menuToNat E) = true := by
        have hD := lockedHub_all256_dichotomy ⟨menuToNat E, menuToNat_lt E⟩
        cases hc : lockedHasScalarCert (menuToNat E) with
        | true => rfl
        | false => exact absurd (hD.mpr hc) hR
      rcases exists_dim1_twin_of_scalarCert h2 h4 O M hCert with ⟨r, rh, hrO, hrM, hTot⟩
      have hTwin : TwinLE K theta222Inc P 1 := by
        apply build_dim1_twin_theta222 _ hTot
        intro A hA
        rcases hMix A hA with ⟨U, rfl⟩ | ⟨i, rfl⟩
        · have h1 : (1 : Fin 5) ∈ bothHubScope U := by simp [bothHubScope]
          have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ bothHubScope U) = U := by
            ext j; simp [theta222_armSite_mem_bothHub]
          simp only [h1, ↓reduceIte, hFilt]
          exact hrM U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
        · have h1 : (1 : Fin 5) ∉ ({armSite i} : Finset (Fin 5)) := by fin_cases i <;> decide
          have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ ({armSite i} : Finset (Fin 5))) = {i} := by
            ext j; fin_cases i <;> fin_cases j <;> decide
          simp only [h1, ↓reduceIte, hFilt, one_mul, Finset.prod_singleton]
          exact hrO i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
      exact hTwin.not_hyperTNEntailsK hEnt
  · intro hReach
    rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₀ T₁ hPrem
    apply lockedStep_expand_sound_gen (O := O) (M := M) _ _ hReach
    · intro i hi
      exact singleton_tensor_eq_of_prem (theta222_bdry_singleton (armSite i))
        (hPrem {armSite i} (Finset.mem_filter.mp hi).2)
    · intro U₀ hU₀ v hDisj
      exact mixedFlip_sound hDisj (hPrem (bothHubScope U₀) (Finset.mem_filter.mp hU₀).2)

/-- **HEADLINE THEOREM 1B (`lockedHubTheta222_cutoff_one`):**
Every mixed-only premise family `P` on `Θ(2,2,2)` has sharp uniform cutoff **1** over every
field `K` with `(2 : K) ≠ 0` and `(4 : K) ≠ 1` (in particular `ℚ`, `ℝ`, `ℂ`, and every `[CharZero K]`). -/
theorem lockedHubTheta222_cutoff_one {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1)
    {P : Finset (Finset (Fin 5))} (hMix : IsMixedOnlyTheta222 P) :
    ¬ HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) ↔
      TwinLE K theta222Inc P 1 := by
  constructor
  · intro hNot
    let O := obsMidpoints P
    let M := mixedMasks P
    let E := expandByObs O M
    have hNotR : lockedReachableBool (menuToNat E) ≠ true := fun hR =>
      hNot ((lockedHubTheta222_entailsK_iff h2 h4 hMix).mpr (lockedReachableBool_sound E hR))
    have hCert : lockedHasScalarCert (menuToNat E) = true := by
      have hD := lockedHub_all256_dichotomy ⟨menuToNat E, menuToNat_lt E⟩
      cases hc : lockedHasScalarCert (menuToNat E) with
      | true => rfl
      | false => exact absurd (hD.mpr hc) hNotR
    rcases exists_dim1_twin_of_scalarCert h2 h4 O M hCert with ⟨r, rh, hrO, hrM, hTot⟩
    apply build_dim1_twin_theta222 _ hTot
    intro A hA
    rcases hMix A hA with ⟨U, rfl⟩ | ⟨i, rfl⟩
    · have h1 : (1 : Fin 5) ∈ bothHubScope U := by simp [bothHubScope]
      have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ bothHubScope U) = U := by
        ext j; simp [theta222_armSite_mem_bothHub]
      simp only [h1, ↓reduceIte, hFilt]
      exact hrM U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
    · have h1 : (1 : Fin 5) ∉ ({armSite i} : Finset (Fin 5)) := by fin_cases i <;> decide
      have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ ({armSite i} : Finset (Fin 5))) = {i} := by
        ext j; fin_cases i <;> fin_cases j <;> decide
      simp only [h1, ↓reduceIte, hFilt, one_mul, Finset.prod_singleton]
      exact hrO i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
  · exact TwinLE.not_hyperTNEntailsK

/-- **HEADLINE COROLLARY 1C (`lockedHubTheta222_cutoff_one_real_complex`):**
Every connected premise family on `Θ(2,2,2)` with no separate-hub observations has sharp uniform
cutoff **1** over `ℚ`, `ℝ`, and `ℂ`. -/
theorem lockedHubTheta222_cutoff_one_real_complex
    {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hNoSep : ∀ A ∈ P, (0 : Fin 5) ∈ A ↔ (1 : Fin 5) ∈ A) :
    (¬ HyperTNEntailsK ℚ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℚ theta222Inc P 1) ∧
    (¬ HyperTNEntailsK ℝ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℝ theta222Inc P 1) ∧
    (¬ HyperTNEntailsK ℂ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℂ theta222Inc P 1) := by
  have hMix := isMixedOnlyTheta222_of_conn_noSeparateHub hConn hNoSep
  exact ⟨lockedHubTheta222_cutoff_one (K := ℚ) (by norm_num) (by norm_num) hMix,
         lockedHubTheta222_cutoff_one (K := ℝ) (by norm_num) (by norm_num) hMix,
         lockedHubTheta222_cutoff_one (K := ℂ) (by norm_num) (by norm_num) hMix⟩

/-- **HEADLINE THEOREM 1D (`anchoredSourceTheta222_entailsK_iff`):**
Anchored-source extension: when `{0} ∈ P` and all other premises are mixed, sink-only, or
midpoint singletons, entailment over any field `K` with `(2 : K) ≠ 0` and `(4 : K) ≠ 1` holds
**if and only if** `(true, univ)` is reachable via `lockedStep` on the observed-expanded union
of mixed and sink-only masks. -/
theorem anchoredSourceTheta222_entailsK_iff {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1)
    {P : Finset (Finset (Fin 5))} (hAnch : IsAnchoredSourceTheta222 P) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) ↔
      Relation.ReflTransGen (lockedStep (expandByObs (obsMidpoints P) (anchoredMasks P)))
        (false, ∅) (true, Finset.univ) := by
  let O := obsMidpoints P
  let M := anchoredMasks P
  let E := expandByObs O M
  constructor
  · intro hEnt
    by_cases hR : lockedReachableBool (menuToNat E) = true
    · exact lockedReachableBool_sound E hR
    · exfalso
      have hCert : lockedHasScalarCert (menuToNat E) = true := by
        have hD := lockedHub_all256_dichotomy ⟨menuToNat E, menuToNat_lt E⟩
        cases hc : lockedHasScalarCert (menuToNat E) with
        | true => rfl
        | false => exact absurd (hD.mpr hc) hR
      rcases exists_dim1_twin_of_scalarCert h2 h4 O M hCert with ⟨r, rh, hrO, hrM, hTot⟩
      have hTwin : TwinLE K theta222Inc P 1 := by
        apply build_dim1_twin_theta222 _ hTot
        intro A hA
        rcases hAnch.2 A hA with rfl | ⟨U, rfl⟩ | ⟨U, rfl⟩ | ⟨i, rfl⟩
        · have h1 : (1 : Fin 5) ∉ ({0} : Finset (Fin 5)) := by decide
          have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ ({0} : Finset (Fin 5))) = ∅ := by decide
          rw [hFilt]; simp [h1]
        · have h1 : (1 : Fin 5) ∈ bothHubScope U := by simp [bothHubScope]
          have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ bothHubScope U) = U := by
            ext j; simp [theta222_armSite_mem_bothHub]
          simp only [h1, ↓reduceIte, hFilt]
          exact hrM U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hA⟩)
        · have h1 : (1 : Fin 5) ∈ sinkHubScope U := by simp [sinkHubScope]
          have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ sinkHubScope U) = U := by
            ext j; simp [theta222_armSite_mem_sinkHub]
          simp only [h1, ↓reduceIte, hFilt]
          exact hrM U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hA⟩)
        · have h1 : (1 : Fin 5) ∉ ({armSite i} : Finset (Fin 5)) := by fin_cases i <;> decide
          have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ ({armSite i} : Finset (Fin 5))) = {i} := by
            ext j; fin_cases i <;> fin_cases j <;> decide
          simp only [h1, ↓reduceIte, hFilt, one_mul, Finset.prod_singleton]
          exact hrO i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
      exact hTwin.not_hyperTNEntailsK hEnt
  · intro hReach
    rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₀ T₁ hPrem
    have hHub0 : T₀ 0 = T₁ 0 :=
      singleton_tensor_eq_of_prem (theta222_bdry_singleton 0) (hPrem {0} hAnch.1)
    apply lockedStep_expand_sound_gen (O := O) (M := M) _ _ hReach
    · intro i hi
      exact singleton_tensor_eq_of_prem (theta222_bdry_singleton (armSite i))
        (hPrem {armSite i} (Finset.mem_filter.mp hi).2)
    · intro U₀ hU₀ v hDisj
      rcases (Finset.mem_filter.mp hU₀).2 with hBoth | hSink
      · exact mixedFlip_sound hDisj (hPrem (bothHubScope U₀) hBoth)
      · exact anchoredSinkFlip_sound hDisj hHub0 (hPrem (sinkHubScope U₀) hSink)

/-- **HEADLINE THEOREM 1E (`anchoredSourceTheta222_cutoff_one`):**
Every anchored-source premise family `P` on `Θ(2,2,2)` has sharp uniform cutoff **1** over every
field `K` with `(2 : K) ≠ 0` and `(4 : K) ≠ 1`. -/
theorem anchoredSourceTheta222_cutoff_one {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1)
    {P : Finset (Finset (Fin 5))} (hAnch : IsAnchoredSourceTheta222 P) :
    ¬ HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) ↔
      TwinLE K theta222Inc P 1 := by
  constructor
  · intro hNot
    let O := obsMidpoints P
    let M := anchoredMasks P
    let E := expandByObs O M
    have hNotR : lockedReachableBool (menuToNat E) ≠ true := fun hR =>
      hNot ((anchoredSourceTheta222_entailsK_iff h2 h4 hAnch).mpr (lockedReachableBool_sound E hR))
    have hCert : lockedHasScalarCert (menuToNat E) = true := by
      have hD := lockedHub_all256_dichotomy ⟨menuToNat E, menuToNat_lt E⟩
      cases hc : lockedHasScalarCert (menuToNat E) with
      | true => rfl
      | false => exact absurd (hD.mpr hc) hNotR
    rcases exists_dim1_twin_of_scalarCert h2 h4 O M hCert with ⟨r, rh, hrO, hrM, hTot⟩
    apply build_dim1_twin_theta222 _ hTot
    intro A hA
    rcases hAnch.2 A hA with rfl | ⟨U, rfl⟩ | ⟨U, rfl⟩ | ⟨i, rfl⟩
    · have h1 : (1 : Fin 5) ∉ ({0} : Finset (Fin 5)) := by decide
      have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ ({0} : Finset (Fin 5))) = ∅ := by decide
      rw [hFilt]; simp [h1]
    · have h1 : (1 : Fin 5) ∈ bothHubScope U := by simp [bothHubScope]
      have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ bothHubScope U) = U := by
        ext j; simp [theta222_armSite_mem_bothHub]
      simp only [h1, ↓reduceIte, hFilt]
      exact hrM U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hA⟩)
    · have h1 : (1 : Fin 5) ∈ sinkHubScope U := by simp [sinkHubScope]
      have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ sinkHubScope U) = U := by
        ext j; simp [theta222_armSite_mem_sinkHub]
      simp only [h1, ↓reduceIte, hFilt]
      exact hrM U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hA⟩)
    · have h1 : (1 : Fin 5) ∉ ({armSite i} : Finset (Fin 5)) := by fin_cases i <;> decide
      have hFilt : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ ({armSite i} : Finset (Fin 5))) = {i} := by
        ext j; fin_cases i <;> fin_cases j <;> decide
      simp only [h1, ↓reduceIte, hFilt, one_mul, Finset.prod_singleton]
      exact hrO i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
  · exact TwinLE.not_hyperTNEntailsK

/-- **HEADLINE COROLLARY 1F (`anchoredSourceTheta222_cutoff_one_real_complex`):**
Connected anchored-source families on `Θ(2,2,2)` have sharp uniform cutoff **1** over `ℚ`, `ℝ`, and `ℂ`. -/
theorem anchoredSourceTheta222_cutoff_one_real_complex
    {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (h0Mem : ({0} : Finset (Fin 5)) ∈ P)
    (hNoOtherSource : ∀ A ∈ P, (0 : Fin 5) ∈ A → (1 : Fin 5) ∉ A → A = {0}) :
    (¬ HyperTNEntailsK ℚ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℚ theta222Inc P 1) ∧
    (¬ HyperTNEntailsK ℝ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℝ theta222Inc P 1) ∧
    (¬ HyperTNEntailsK ℂ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℂ theta222Inc P 1) := by
  have hAnch := isAnchoredSourceTheta222_of_conn_anchored hConn h0Mem hNoOtherSource
  exact ⟨anchoredSourceTheta222_cutoff_one (K := ℚ) (by norm_num) (by norm_num) hAnch,
         anchoredSourceTheta222_cutoff_one (K := ℝ) (by norm_num) (by norm_num) hAnch,
         anchoredSourceTheta222_cutoff_one (K := ℂ) (by norm_num) (by norm_num) hAnch⟩

/-- The unique non-parity maximal separating mixed-only menu on `Θ(2,2,2)` (mask `22 = {{0},{1},{2}}`):
`{bothHubScope {0}, bothHubScope {1}, bothHubScope {2}}`. -/
def lockedNonParityBoundary22 : Finset (Finset (Fin 5)) :=
  {bothHubScope {0}, bothHubScope {1}, bothHubScope {2}}

/-- **HEADLINE WITNESS 1G (`lockedHub_nonParityBoundary22_witness`):**
The unique non-parity maximal separating menu `lockedNonParityBoundary22` admits an explicit
rational dimension-1 twin (`r = (2, 2, 2)`, `rh = 1/2`) matching all 3 premises with zero residual
and achieving exact full targets `1` vs `4` over every field `K` with `(2 : K) ≠ 0` and `(4 : K) ≠ 1`
(in particular `ℚ`, `ℝ`, `ℂ`). -/
theorem lockedHub_nonParityBoundary22_witness {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1) :
    TwinLE K theta222Inc lockedNonParityBoundary22 1 ∧
    ∃ (T₀ T₁ : ∀ e : Fin 5, HNTensorK K (fun _ : Fin 6 => PUnit) (theta222Inc e)),
      (∀ A ∈ lockedNonParityBoundary22,
        evalSubTNK theta222Inc T₀ A (boundaryLegs theta222Inc A) =
          evalSubTNK theta222Inc T₁ A (boundaryLegs theta222Inc A)) ∧
      evalFullTNK theta222Inc T₀ ∅ emptyLegAssign = 1 ∧
      evalFullTNK theta222Inc T₁ ∅ emptyLegAssign = 4 := by
  let r : Fin 3 → K := fun _ => 2
  let rh : K := (2 : K)⁻¹
  have hInv : rh * 2 = 1 := inv_mul_cancel₀ h2
  have hPremEq : ∀ A ∈ lockedNonParityBoundary22,
      evalSubTNK theta222Inc (lockedScalarT K r rh false) A (boundaryLegs theta222Inc A) =
        evalSubTNK theta222Inc (lockedScalarT K r rh true) A (boundaryLegs theta222Inc A) := by
    intro A hA; funext x
    rw [(evalSubTNK_lockedScalarT r rh A _ x).1, (evalSubTNK_lockedScalarT r rh A _ x).2]
    simp only [lockedNonParityBoundary22, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · have h1 : (1 : Fin 5) ∈ bothHubScope {0} := by decide
      have hf : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ bothHubScope {0}) = {0} := by decide
      simp only [h1, ↓reduceIte, hf, Finset.prod_singleton]; exact hInv.symm
    · have h1 : (1 : Fin 5) ∈ bothHubScope {1} := by decide
      have hf : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ bothHubScope {1}) = {1} := by decide
      simp only [h1, ↓reduceIte, hf, Finset.prod_singleton]; exact hInv.symm
    · have h1 : (1 : Fin 5) ∈ bothHubScope {2} := by decide
      have hf : Finset.univ.filter (fun j : Fin 3 => armSite j ∈ bothHubScope {2}) = {2} := by decide
      simp only [h1, ↓reduceIte, hf, Finset.prod_singleton]; exact hInv.symm
  have hT0 : evalFullTNK theta222Inc (lockedScalarT K r rh false) ∅ emptyLegAssign = 1 :=
    (evalSubTNK_lockedScalarT r rh Finset.univ ∅ emptyLegAssign).1
  have hT1 : evalFullTNK theta222Inc (lockedScalarT K r rh true) ∅ emptyLegAssign = 4 := by
    unfold evalFullTNK
    rw [(evalSubTNK_lockedScalarT r rh Finset.univ ∅ emptyLegAssign).2]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.filter_true, Fin.prod_univ_three]
    calc rh * (r 0 * r 1 * r 2) = (rh * 2) * (2 * 2) := by dsimp [r]; ring
      _ = 1 * (2 * 2) := by rw [hInv]
      _ = 4 := by norm_num
  refine ⟨⟨fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance, fun _ => le_rfl,
    lockedScalarT K r rh false, lockedScalarT K r rh true, hPremEq, ?_⟩,
    lockedScalarT K r rh false, lockedScalarT K r rh true, hPremEq, hT0, hT1⟩
  intro hEq
  have h0 := congrFun hEq emptyLegAssign
  rw [hT0, hT1] at h0
  exact h4 h0.symm

end LockedHubTheta222

/-! ==========================================================================
## Part 3 — Swallowable-Subdivision Coarsening on `C₃ ∨ C₄`
========================================================================== -/

section SwallowableWedgeCoarsening

/-- Non-hub sites of the double triangle `C₃ ∨ C₃` (`figure8Inc 3 3`): `x, y` on lobe 1 and
`u', v` on lobe 2. -/
def dtX : Fig8Site 3 3 := some (Sum.inl ⟨1, by decide⟩)
def dtY : Fig8Site 3 3 := some (Sum.inl ⟨2, by decide⟩)
def dtU : Fig8Site 3 3 := some (Sum.inr ⟨1, by decide⟩)
def dtV : Fig8Site 3 3 := some (Sum.inr ⟨2, by decide⟩)

/-- Coarsen `Fig8Site 3 4` (`h, x, y, u=f8a, w=f8b, v=f8c`) to `Fig8Site 3 3` (`h, x, y, u', v`)
by collapsing `u` and `w` into `u'`. -/
def coarsenSite : Fig8Site 3 4 → Fig8Site 3 3
  | none => none
  | some (Sum.inl i) => some (Sum.inl i)
  | some (Sum.inr j) =>
    match j.val with
    | 1 => dtU
    | 2 => dtU
    | _ => dtV

/-- Injective leg embedding `Fig8Leg 3 3 → Fig8Leg 3 4` skipping the contracted `u—w` wire
(`Sum.inr 2`). -/
def coarsenLegEmb : Fig8Leg 3 3 → Fig8Leg 3 4
  | Sum.inl i => Sum.inl i
  | Sum.inr j =>
    match j with
    | 0 => Sum.inr 0
    | 1 => Sum.inr 1
    | 2 => Sum.inr 3

private lemma coarsenLegEmb_injective : Function.Injective coarsenLegEmb := by
  intro a b h
  rcases a with i | j <;> rcases b with i' | j'
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · fin_cases j' <;> cases h
  · fin_cases j <;> cases h
  · fin_cases j <;> fin_cases j' <;> simp [coarsenLegEmb] at h ⊢

/-- Surjective leg lift `Fig8Leg 3 4 → Fig8Leg 3 3` assigning wire `u—w` (`Sum.inr 2`) the same
wire domain as `w—v` (`Sum.inr 3`, i.e., `u'—v` = `Sum.inr 2` in `C₃ ∨ C₃`). -/
def liftLeg34 : Fig8Leg 3 4 → Fig8Leg 3 3
  | Sum.inl i => Sum.inl i
  | Sum.inr j =>
    match j with
    | 0 => Sum.inr 0
    | 1 => Sum.inr 1
    | 2 => Sum.inr 2
    | 3 => Sum.inr 2

private lemma liftLeg34_coarsenLegEmb (l' : Fig8Leg 3 3) :
    liftLeg34 (coarsenLegEmb l') = l' := by
  rcases l' with i | j
  · rfl
  · fin_cases j <;> rfl

/-- Swallowable-subdivision condition on the right 4-cycle lobe `h — u(f8a) — w(f8b) — v(f8c) — h`:
either (1) every scope contains both or neither of `u, w`, or (2) `{w}` is observed, every other
scope containing `w` also contains `u`, and any scope containing `u` without `w` omits `v`. -/
def SwallowableWedge (P : Finset (Finset (Fig8Site 3 4))) : Prop :=
  (∀ A ∈ P, f8a ∈ A ↔ f8b ∈ A) ∨
  (({f8b} : Finset (Fig8Site 3 4)) ∈ P ∧
   ∀ A ∈ P, A ≠ {f8b} → (f8b ∈ A → f8a ∈ A) ∧ (f8a ∈ A → f8b ∉ A → f8c ∉ A))

/-- Coarsen a swallowable premise family on `C₃ ∨ C₄` to `C₃ ∨ C₃`: omit `{w}` (if present) and
map each remaining scope via `coarsenSite`. -/
def coarsenWedge (P : Finset (Finset (Fig8Site 3 4))) : Finset (Finset (Fig8Site 3 3)) :=
  (P.erase {f8b}).image (fun A => A.image coarsenSite)

private lemma fig8Site34_exhaust (e : Fig8Site 3 4) :
    e = none ∨ e = f8x ∨ e = f8y ∨ e = f8a ∨ e = f8b ∨ e = f8c := by
  cases e with
  | none => exact Or.inl rfl
  | some s =>
    cases s with
    | inl i =>
      rcases i with ⟨i, hi⟩; fin_cases i
      · exact absurd rfl hi
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | inr j =>
      rcases j with ⟨j, hj⟩; fin_cases j
      · exact absurd rfl hj
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma fig8Site33_exhaust (e' : Fig8Site 3 3) :
    e' = none ∨ e' = dtX ∨ e' = dtY ∨ e' = dtU ∨ e' = dtV := by
  cases e' with
  | none => exact Or.inl rfl
  | some s =>
    cases s with
    | inl i =>
      rcases i with ⟨i, hi⟩; fin_cases i
      · exact absurd rfl hi
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | inr j =>
      rcases j with ⟨j, hj⟩; fin_cases j
      · exact absurd rfl hj
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma coarsenSite_mem_iff {A : Finset (Fig8Site 3 4)} (hB : f8b ∈ A → f8a ∈ A) :
    (none ∈ A.image coarsenSite ↔ none ∈ A) ∧
    (dtX ∈ A.image coarsenSite ↔ f8x ∈ A) ∧
    (dtY ∈ A.image coarsenSite ↔ f8y ∈ A) ∧
    (dtU ∈ A.image coarsenSite ↔ f8a ∈ A) ∧
    (dtV ∈ A.image coarsenSite ↔ f8c ∈ A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨e, he, hEq⟩ => by
             rcases fig8Site34_exhaust e with rfl | rfl | rfl | rfl | rfl | rfl <;>
               first | exact he | exact absurd hEq (by decide),
           fun h => ⟨none, h, rfl⟩⟩
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨e, he, hEq⟩ => by
             rcases fig8Site34_exhaust e with rfl | rfl | rfl | rfl | rfl | rfl <;>
               first | exact he | exact absurd hEq (by decide),
           fun h => ⟨f8x, h, rfl⟩⟩
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨e, he, hEq⟩ => by
             rcases fig8Site34_exhaust e with rfl | rfl | rfl | rfl | rfl | rfl <;>
               first | exact he | exact absurd hEq (by decide),
           fun h => ⟨f8y, h, rfl⟩⟩
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨e, he, hEq⟩ => by
             rcases fig8Site34_exhaust e with rfl | rfl | rfl | rfl | rfl | rfl <;>
               first | exact he | exact hB he | exact absurd hEq (by decide),
           fun h => ⟨f8a, h, rfl⟩⟩
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨e, he, hEq⟩ => by
             rcases fig8Site34_exhaust e with rfl | rfl | rfl | rfl | rfl | rfl <;>
               first | exact he | exact absurd hEq (by decide),
           fun h => ⟨f8c, h, rfl⟩⟩

private lemma leg34_touch (l : Fig8Leg 3 4) (e : Fig8Site 3 4) :
    l ∈ figure8Inc 3 4 e ↔
      match l with
      | Sum.inl 0 => e = none ∨ e = f8y
      | Sum.inl 1 => e = none ∨ e = f8x
      | Sum.inl 2 => e = f8x ∨ e = f8y
      | Sum.inr 0 => e = none ∨ e = f8c
      | Sum.inr 1 => e = none ∨ e = f8a
      | Sum.inr 2 => e = f8a ∨ e = f8b
      | Sum.inr 3 => e = f8b ∨ e = f8c := by
  rcases fig8Site34_exhaust e with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases l with i | i <;> fin_cases i <;> decide)

private lemma leg33_touch (l' : Fig8Leg 3 3) (e' : Fig8Site 3 3) :
    l' ∈ figure8Inc 3 3 e' ↔
      match l' with
      | Sum.inl 0 => e' = none ∨ e' = dtY
      | Sum.inl 1 => e' = none ∨ e' = dtX
      | Sum.inl 2 => e' = dtX ∨ e' = dtY
      | Sum.inr 0 => e' = none ∨ e' = dtV
      | Sum.inr 1 => e' = none ∨ e' = dtU
      | Sum.inr 2 => e' = dtU ∨ e' = dtV := by
  rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl <;>
    (rcases l' with i | i <;> fin_cases i <;> decide)

private lemma coarsen_boundary_coOccur {A : Finset (Fig8Site 3 4)} (hCo : f8a ∈ A ↔ f8b ∈ A) :
    boundaryLegs (figure8Inc 3 4) A =
      (boundaryLegs (figure8Inc 3 3) (A.image coarsenSite)).map ⟨coarsenLegEmb, coarsenLegEmb_injective⟩ := by
  have hm := coarsenSite_mem_iff hCo.mpr
  ext l
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hCheck : ∀ (l' : Fig8Leg 3 3) (e₁ e₂ : Fig8Site 3 4) (e₁' e₂' : Fig8Site 3 3),
      (∀ e, coarsenLegEmb l' ∈ figure8Inc 3 4 e ↔ e = e₁ ∨ e = e₂) →
      (∀ e', l' ∈ figure8Inc 3 3 e' ↔ e' = e₁' ∨ e' = e₂') →
      (e₁' ∈ A.image coarsenSite ↔ e₁ ∈ A) → (e₂' ∈ A.image coarsenSite ↔ e₂ ∈ A) →
      (((∃ e ∈ A, coarsenLegEmb l' ∈ figure8Inc 3 4 e) ∧ (∃ e ∉ A, coarsenLegEmb l' ∈ figure8Inc 3 4 e)) ↔
       ∃ l'' : Fig8Leg 3 3,
         ((∃ e' ∈ A.image coarsenSite, l'' ∈ figure8Inc 3 3 e') ∧
          (∃ e' ∉ A.image coarsenSite, l'' ∈ figure8Inc 3 3 e')) ∧ coarsenLegEmb l'' = coarsenLegEmb l') := by
    intro l' e₁ e₂ e₁' e₂' hT4 hT3 h1 h2
    simp only [hT4]
    constructor
    · rintro ⟨⟨a, ha, rfl | rfl⟩, ⟨b, hb, rfl | rfl⟩⟩
      · exact absurd ha hb
      · exact ⟨l', ⟨⟨e₁', h1.mpr ha, (hT3 e₁').mpr (Or.inl rfl)⟩,
                    ⟨e₂', fun h => hb (h2.mp h), (hT3 e₂').mpr (Or.inr rfl)⟩⟩, rfl⟩
      · exact ⟨l', ⟨⟨e₂', h2.mpr ha, (hT3 e₂').mpr (Or.inr rfl)⟩,
                    ⟨e₁', fun h => hb (h1.mp h), (hT3 e₁').mpr (Or.inl rfl)⟩⟩, rfl⟩
      · exact absurd ha hb
    · rintro ⟨l'', ⟨⟨a', ha', hla'⟩, ⟨b', hb', hlb'⟩⟩, hEq⟩
      have hll : l'' = l' := coarsenLegEmb_injective hEq
      subst hll
      rcases (hT3 a').mp hla' with rfl | rfl <;> rcases (hT3 b').mp hlb' with rfl | rfl
      · exact absurd ha' hb'
      · exact ⟨⟨e₁, h1.mp ha', Or.inl rfl⟩, ⟨e₂, fun h => hb' (h2.mpr h), Or.inr rfl⟩⟩
      · exact ⟨⟨e₂, h2.mp ha', Or.inr rfl⟩, ⟨e₁, fun h => hb' (h1.mpr h), Or.inl rfl⟩⟩
      · exact absurd ha' hb'
  rcases l with i | j
  · fin_cases i
    · exact hCheck (Sum.inl 0) none f8y none dtY (leg34_touch (Sum.inl 0)) (leg33_touch (Sum.inl 0)) hm.1 hm.2.2.1
    · exact hCheck (Sum.inl 1) none f8x none dtX (leg34_touch (Sum.inl 1)) (leg33_touch (Sum.inl 1)) hm.1 hm.2.1
    · exact hCheck (Sum.inl 2) f8x f8y dtX dtY (leg34_touch (Sum.inl 2)) (leg33_touch (Sum.inl 2)) hm.2.1 hm.2.2.1
  · fin_cases j
    · exact hCheck (Sum.inr 0) none f8c none dtV (leg34_touch (Sum.inr 0)) (leg33_touch (Sum.inr 0)) hm.1 hm.2.2.2.2
    · exact hCheck (Sum.inr 1) none f8a none dtU (leg34_touch (Sum.inr 1)) (leg33_touch (Sum.inr 1)) hm.1 hm.2.2.2.1
    · constructor
      · rintro ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩
        rcases (leg34_touch (Sum.inr 2) a).mp hla with rfl | rfl <;>
          rcases (leg34_touch (Sum.inr 2) b).mp hlb with rfl | rfl
        · exact absurd ha hb
        · exact absurd (hCo.mp ha) hb
        · exact absurd (hCo.mpr ha) hb
        · exact absurd ha hb
      · rintro ⟨l'', _, hEq⟩
        rcases l'' with i'' | j''
        · cases hEq
        · fin_cases j'' <;> simp [coarsenLegEmb] at hEq
    · exact hCheck (Sum.inr 2) f8b f8c dtU dtV (leg34_touch (Sum.inr 3)) (leg33_touch (Sum.inr 2))
        (hm.2.2.2.1.trans hCo) hm.2.2.2.2

private lemma coarsen_biUnion_coOccur {A : Finset (Fig8Site 3 4)} (hCo : f8a ∈ A ↔ f8b ∈ A)
    (l' : Fig8Leg 3 3) :
    coarsenLegEmb l' ∈ A.biUnion (figure8Inc 3 4) ↔
      l' ∈ (A.image coarsenSite).biUnion (figure8Inc 3 3) := by
  have hm := coarsenSite_mem_iff hCo.mpr
  simp only [Finset.mem_biUnion]
  have hCheck : ∀ (e₁ e₂ : Fig8Site 3 4) (e₁' e₂' : Fig8Site 3 3),
      (∀ e, coarsenLegEmb l' ∈ figure8Inc 3 4 e ↔ e = e₁ ∨ e = e₂) →
      (∀ e', l' ∈ figure8Inc 3 3 e' ↔ e' = e₁' ∨ e' = e₂') →
      (e₁' ∈ A.image coarsenSite ↔ e₁ ∈ A) → (e₂' ∈ A.image coarsenSite ↔ e₂ ∈ A) →
      ((∃ e ∈ A, coarsenLegEmb l' ∈ figure8Inc 3 4 e) ↔
       (∃ e' ∈ A.image coarsenSite, l' ∈ figure8Inc 3 3 e')) := by
    intro e₁ e₂ e₁' e₂' hT4 hT3 h1 h2
    constructor
    · rintro ⟨e, he, hle⟩
      rcases (hT4 e).mp hle with rfl | rfl
      · exact ⟨e₁', h1.mpr he, (hT3 e₁').mpr (Or.inl rfl)⟩
      · exact ⟨e₂', h2.mpr he, (hT3 e₂').mpr (Or.inr rfl)⟩
    · rintro ⟨e', he', hle'⟩
      rcases (hT3 e').mp hle' with rfl | rfl
      · exact ⟨e₁, h1.mp he', (hT4 e₁).mpr (Or.inl rfl)⟩
      · exact ⟨e₂, h2.mp he', (hT4 e₂).mpr (Or.inr rfl)⟩
  rcases l' with i | j
  · fin_cases i
    · exact hCheck none f8y none dtY (leg34_touch (Sum.inl 0)) (leg33_touch (Sum.inl 0)) hm.1 hm.2.2.1
    · exact hCheck none f8x none dtX (leg34_touch (Sum.inl 1)) (leg33_touch (Sum.inl 1)) hm.1 hm.2.1
    · exact hCheck f8x f8y dtX dtY (leg34_touch (Sum.inl 2)) (leg33_touch (Sum.inl 2)) hm.2.1 hm.2.2.1
  · fin_cases j
    · exact hCheck none f8c none dtV (leg34_touch (Sum.inr 0)) (leg33_touch (Sum.inr 0)) hm.1 hm.2.2.2.2
    · exact hCheck none f8a none dtU (leg34_touch (Sum.inr 1)) (leg33_touch (Sum.inr 1)) hm.1 hm.2.2.2.1
    · exact hCheck f8b f8c dtU dtV (leg34_touch (Sum.inr 3)) (leg33_touch (Sum.inr 2))
        (hm.2.2.2.1.trans hCo) hm.2.2.2.2

/-- Contract the subdivided pair `(u = f8a, w = f8b)` of a `C₃ ∨ C₄` tensor network along wire
`Sum.inr 2` via matrix multiplication (no inverses required), yielding a `C₃ ∨ C₃` tensor network
on `Dom' l' := Dom (coarsenLegEmb l')`. -/
noncomputable def contractUW {K : Type} [Field K] {Dom : Fig8Leg 3 4 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site 3 4, HNTensorK K Dom (figure8Inc 3 4 e)) :
    ∀ e' : Fig8Site 3 3, HNTensorK K (fun l' => Dom (coarsenLegEmb l')) (figure8Inc 3 3 e') := fun e' x =>
  match e' with
  | none => T none (fun l =>
      match l with
      | ⟨Sum.inl 0, _⟩ => x ⟨Sum.inl 0, by decide⟩
      | ⟨Sum.inl 1, _⟩ => x ⟨Sum.inl 1, by decide⟩
      | ⟨Sum.inl 2, h⟩ => absurd h (by decide)
      | ⟨Sum.inr 0, _⟩ => x ⟨Sum.inr 0, by decide⟩
      | ⟨Sum.inr 1, _⟩ => x ⟨Sum.inr 1, by decide⟩
      | ⟨Sum.inr 2, h⟩ => absurd h (by decide)
      | ⟨Sum.inr 3, h⟩ => absurd h (by decide))
  | some (Sum.inl i) =>
    if h1 : i.val = 1 then
      T f8x (fun l =>
        match l with
        | ⟨Sum.inl 1, _⟩ => x ⟨Sum.inl 1, by have hi : i = ⟨1, by decide⟩ := Subtype.ext h1; rw [hi]; decide⟩
        | ⟨Sum.inl 2, _⟩ => x ⟨Sum.inl 2, by have hi : i = ⟨1, by decide⟩ := Subtype.ext h1; rw [hi]; decide⟩
        | ⟨Sum.inl 0, h⟩ => absurd h (by decide)
        | ⟨Sum.inr k, h⟩ => absurd h (by fin_cases k <;> decide))
    else
      have hi2 : i = ⟨2, by decide⟩ := Subtype.ext (by
        rcases i with ⟨⟨v, hvlt⟩, hv0⟩
        have hv1 : v ≠ 1 := fun h => h1 (Fin.ext h)
        have hv0' : v ≠ 0 := fun h => hv0 (Fin.ext h)
        exact Fin.ext (by dsimp only; omega))
      T f8y (fun l =>
        match l with
        | ⟨Sum.inl 2, _⟩ => x ⟨Sum.inl 2, by rw [hi2]; decide⟩
        | ⟨Sum.inl 0, _⟩ => x ⟨Sum.inl 0, by rw [hi2]; decide⟩
        | ⟨Sum.inl 1, h⟩ => absurd h (by decide)
        | ⟨Sum.inr k, h⟩ => absurd h (by fin_cases k <;> decide))
  | some (Sum.inr j) =>
    if h1 : j.val = 1 then
      ∑ w2 : Dom (Sum.inr 2),
        T f8a (fun l =>
          match l with
          | ⟨Sum.inr 1, _⟩ => x ⟨Sum.inr 1, by have hj : j = ⟨1, by decide⟩ := Subtype.ext h1; rw [hj]; decide⟩
          | ⟨Sum.inr 2, _⟩ => w2
          | ⟨Sum.inr 0, h⟩ => absurd h (by decide)
          | ⟨Sum.inr 3, h⟩ => absurd h (by decide)
          | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide)) *
        T f8b (fun l =>
          match l with
          | ⟨Sum.inr 2, _⟩ => w2
          | ⟨Sum.inr 3, _⟩ => x ⟨Sum.inr 2, by have hj : j = ⟨1, by decide⟩ := Subtype.ext h1; rw [hj]; decide⟩
          | ⟨Sum.inr 0, h⟩ => absurd h (by decide)
          | ⟨Sum.inr 1, h⟩ => absurd h (by decide)
          | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide))
    else
      have hj2 : j = ⟨2, by decide⟩ := Subtype.ext (by
        rcases j with ⟨⟨v, hvlt⟩, hv0⟩
        have hv1 : v ≠ 1 := fun h => h1 (Fin.ext h)
        have hv0' : v ≠ 0 := fun h => hv0 (Fin.ext h)
        exact Fin.ext (by dsimp only; omega))
      T f8c (fun l =>
        match l with
        | ⟨Sum.inr 3, _⟩ => x ⟨Sum.inr 2, by rw [hj2]; decide⟩
        | ⟨Sum.inr 0, _⟩ => x ⟨Sum.inr 0, by rw [hj2]; decide⟩
        | ⟨Sum.inr 1, h⟩ => absurd h (by decide)
        | ⟨Sum.inr 2, h⟩ => absurd h (by decide)
        | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide))

private def expandSite33 : Fig8Site 3 3 → Fig8Site 3 4
  | none => none
  | some (Sum.inl i) => some (Sum.inl i)
  | some (Sum.inr j) => if j.val = 1 then f8a else f8c

private lemma coarsenSite_expandSite33 (e' : Fig8Site 3 3) :
    coarsenSite (expandSite33 e') = e' := by
  rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma expandSite33_coarsenSite {e : Fig8Site 3 4} (hb : e ≠ f8b) :
    expandSite33 (coarsenSite e) = e := by
  rcases fig8Site34_exhaust e with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hb
  · rfl

private lemma expandSite33_mem_iff {A : Finset (Fig8Site 3 4)} (hB : f8b ∈ A → f8a ∈ A)
    (e' : Fig8Site 3 3) :
    expandSite33 e' ∈ A ↔ e' ∈ A.image coarsenSite := by
  have hm := coarsenSite_mem_iff hB
  rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl
  · exact hm.1.symm
  · exact hm.2.1.symm
  · exact hm.2.2.1.symm
  · exact hm.2.2.2.1.symm
  · exact hm.2.2.2.2.symm

private lemma contractPair_at_boundary_mem {K : Type} [Field K] {Dom : Fig8Leg 3 4 → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site 3 4, HNTensorK K Dom (figure8Inc 3 4 e))
    (A : Finset (Fig8Site 3 4)) (hCo : f8a ∈ A ↔ f8b ∈ A) (haA : f8a ∈ A)
    (x : LegAssign Dom (boundaryLegs (figure8Inc 3 4) A)) :
    evalSubTNK (figure8Inc 3 4) T A (boundaryLegs (figure8Inc 3 4) A) x =
      evalSubTNK (figure8Inc 3 3) (contractUW T) (A.image coarsenSite)
        (boundaryLegs (figure8Inc 3 3) (A.image coarsenSite))
        (fun l' => x ⟨coarsenLegEmb l'.val, by
          rw [coarsen_boundary_coOccur hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩) := by
  have hm := coarsenSite_mem_iff hCo.mpr
  let O := boundaryLegs (figure8Inc 3 4) A
  let O' := boundaryLegs (figure8Inc 3 3) (A.image coarsenSite)
  have hOeq : O = O'.map ⟨coarsenLegEmb, coarsenLegEmb_injective⟩ := coarsen_boundary_coOccur hCo
  let x' : LegAssign (fun l' => Dom (coarsenLegEmb l')) O' :=
    fun l' => x ⟨coarsenLegEmb l'.val, by rw [coarsen_boundary_coOccur hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩
  have hOiff : ∀ l' : Fig8Leg 3 3, coarsenLegEmb l' ∈ O ↔ l' ∈ O' := by
    intro l'; rw [hOeq]; simp
  have h2NotO : (Sum.inr 2 : Fig8Leg 3 4) ∉ O := by
    intro h; rw [hOeq] at h; rcases Finset.mem_map.mp h with ⟨l', _, hEq⟩
    rcases l' with i | j
    · cases hEq
    · fin_cases j <;> simp [coarsenLegEmb] at hEq
  have hBiIff := coarsen_biUnion_coOccur hCo
  let W := A.biUnion (figure8Inc 3 4) \ O
  let W' := (A.image coarsenSite).biUnion (figure8Inc 3 3) \ O'
  have hValOfLeg : ∀ (w' : LegAssign (fun l' => Dom (coarsenLegEmb l')) W')
      (l' : Fig8Leg 3 3) (hl : coarsenLegEmb l' ∈ A.biUnion (figure8Inc 3 4)),
      ((if h : coarsenLegEmb l' ∈ O then x ⟨coarsenLegEmb l', h⟩
        else (w' ⟨l', Finset.mem_sdiff.mpr ⟨(hBiIff l').mp hl, fun h' => h ((hOiff l').mpr h')⟩⟩ : Dom (coarsenLegEmb l'))) : Dom (coarsenLegEmb l')) =
      (if h' : l' ∈ O' then (x' ⟨l', h'⟩ : Dom (coarsenLegEmb l'))
       else (w' ⟨l', Finset.mem_sdiff.mpr ⟨(hBiIff l').mp hl, h'⟩⟩ : Dom (coarsenLegEmb l'))) := by
    intro w' l' hl
    by_cases h' : l' ∈ O'
    · have h : coarsenLegEmb l' ∈ O := (hOiff l').mpr h'
      simp only [h, h', ↓reduceDIte, x']
    · have h : coarsenLegEmb l' ∉ O := fun hh => h' ((hOiff l').mp hh)
      simp only [h, h', ↓reduceDIte]
  have hbA : f8b ∈ A := hCo.mp haA
  have h2Bi : (Sum.inr 2 : Fig8Leg 3 4) ∈ A.biUnion (figure8Inc 3 4) :=
    Finset.mem_biUnion.mpr ⟨f8a, haA, by decide⟩
  let eW : (Dom (Sum.inr 2) × LegAssign (fun l' => Dom (coarsenLegEmb l')) W') ≃ LegAssign Dom W :=
    { toFun := fun ⟨w2, w'⟩ l =>
        match l with
        | ⟨Sum.inl i, hl⟩ => w' ⟨Sum.inl i, Finset.mem_sdiff.mpr
            ⟨(hBiIff (Sum.inl i)).mp (Finset.mem_sdiff.mp hl).1,
             fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff (Sum.inl i)).mpr h)⟩⟩
        | ⟨Sum.inr 0, hl⟩ => w' ⟨Sum.inr 0, Finset.mem_sdiff.mpr
            ⟨(hBiIff (Sum.inr 0)).mp (Finset.mem_sdiff.mp hl).1,
             fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff (Sum.inr 0)).mpr h)⟩⟩
        | ⟨Sum.inr 1, hl⟩ => w' ⟨Sum.inr 1, Finset.mem_sdiff.mpr
            ⟨(hBiIff (Sum.inr 1)).mp (Finset.mem_sdiff.mp hl).1,
             fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff (Sum.inr 1)).mpr h)⟩⟩
        | ⟨Sum.inr 2, _⟩ => w2
        | ⟨Sum.inr 3, hl⟩ => w' ⟨Sum.inr 2, Finset.mem_sdiff.mpr
            ⟨(hBiIff (Sum.inr 2)).mp (Finset.mem_sdiff.mp hl).1,
             fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff (Sum.inr 2)).mpr h)⟩⟩
      invFun := fun w =>
        (w ⟨Sum.inr 2, Finset.mem_sdiff.mpr ⟨h2Bi, h2NotO⟩⟩,
         fun l' => w ⟨coarsenLegEmb l'.val, Finset.mem_sdiff.mpr
           ⟨(hBiIff l'.val).mpr (Finset.mem_sdiff.mp l'.2).1,
            fun h => (Finset.mem_sdiff.mp l'.2).2 ((hOiff l'.val).mp h)⟩⟩)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun ⟨l', _⟩ => by
        rcases l' with i | j; rfl; fin_cases j <;> rfl)
      right_inv := fun _ => by
        funext ⟨l, _⟩; rcases l with i | j; rfl; fin_cases j <;> rfl }
  let ARest : Finset (Fig8Site 3 3) := (A.image coarsenSite).erase dtU
  have huA' : dtU ∈ A.image coarsenSite := hm.2.2.2.1.mpr haA
  let eFac : (Bool ⊕ ↥ARest) ≃ ↥A :=
    { toFun := fun s => match s with
        | Sum.inl false => ⟨f8a, haA⟩
        | Sum.inl true => ⟨f8b, hbA⟩
        | Sum.inr ⟨e', he'⟩ => ⟨expandSite33 e', (expandSite33_mem_iff hCo.mpr e').mpr (Finset.mem_erase.mp he').2⟩
      invFun := fun ⟨e, he⟩ =>
        if ha : e = f8a then Sum.inl false
        else if hb : e = f8b then Sum.inl true
        else Sum.inr ⟨coarsenSite e, Finset.mem_erase.mpr
          ⟨fun hU => by
            rcases fig8Site34_exhaust e with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hU (by decide)
            · exact absurd hU (by decide)
            · exact absurd hU (by decide)
            · exact ha rfl
            · exact hb rfl
            · exact absurd hU (by decide),
           Finset.mem_image.mpr ⟨e, he, rfl⟩⟩⟩
      left_inv := fun s => by
        rcases s with b | ⟨e', he'⟩
        · cases b
          · simp
          · simp [show f8b ≠ f8a by decide]
        · have hneU : e' ≠ dtU := (Finset.mem_erase.mp he').1
          have hneA : expandSite33 e' ≠ f8a := by
            rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl
            · decide
            · decide
            · decide
            · exact absurd rfl hneU
            · decide
          have hneB : expandSite33 e' ≠ f8b := by
            rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl <;> decide
          simp only [hneA, hneB, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext (coarsenSite_expandSite33 e'))
      right_inv := fun ⟨e, _⟩ => by
        by_cases ha : e = f8a
        · subst ha; simp
        · by_cases hb : e = f8b
          · subst hb; simp [ha]
          · simp only [ha, hb, ↓reduceDIte]
            exact Subtype.ext (expandSite33_coarsenSite hb) }
  let eFac' : Option ↥ARest ≃ ↥(A.image coarsenSite) :=
    { toFun := fun | none => ⟨dtU, huA'⟩ | some e' => ⟨e'.val, (Finset.mem_erase.mp e'.2).2⟩
      invFun := fun ⟨e', he'⟩ => if h : e' = dtU then none else some ⟨e', Finset.mem_erase.mpr ⟨h, he'⟩⟩
      left_inv := fun s => by cases s with | none => simp | some e' => simp [(Finset.mem_erase.mp e'.2).1]
      right_inv := fun ⟨e', he'⟩ => by by_cases h : e' = dtU <;> simp [h] }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w' _
  rw [← Equiv.prod_comp eFac', Fintype.prod_option]
  have hRestEq : ∀ (w2 : Dom (Sum.inr 2)) (e' : ↥ARest),
      T (expandSite33 e'.val)
        (fun l => if h : l.val ∈ O then x ⟨l.val, h⟩
          else eW (w2, w') ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
            ⟨expandSite33 e'.val, (expandSite33_mem_iff hCo.mpr e'.val).mpr (Finset.mem_erase.mp e'.2).2, l.2⟩, h⟩⟩) =
      contractUW T e'.val
        (fun l' => if h' : l'.val ∈ O' then x' ⟨l'.val, h'⟩
          else w' ⟨l'.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e'.val, (Finset.mem_erase.mp e'.2).2, l'.2⟩, h'⟩⟩) := by
    intro _ ⟨e', he'⟩
    rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl
    · apply congrArg (T none); funext ⟨l, hl⟩; change l ∈ figure8Inc 3 4 none at hl
      rcases l with i | j
      · fin_cases i
        · exact hValOfLeg w' (Sum.inl 0) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp (Finset.mem_erase.mp he').2, hl⟩)
        · exact hValOfLeg w' (Sum.inl 1) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp (Finset.mem_erase.mp he').2, hl⟩)
        · exact absurd hl (by decide)
      · fin_cases j
        · exact hValOfLeg w' (Sum.inr 0) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp (Finset.mem_erase.mp he').2, hl⟩)
        · exact hValOfLeg w' (Sum.inr 1) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp (Finset.mem_erase.mp he').2, hl⟩)
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
    · apply congrArg (T f8x); funext ⟨l, hl⟩; change l ∈ figure8Inc 3 4 f8x at hl
      rcases l with i | j
      · fin_cases i
        · exact absurd hl (by decide)
        · exact hValOfLeg w' (Sum.inl 1) (Finset.mem_biUnion.mpr ⟨f8x, hm.2.1.mp (Finset.mem_erase.mp he').2, hl⟩)
        · exact hValOfLeg w' (Sum.inl 2) (Finset.mem_biUnion.mpr ⟨f8x, hm.2.1.mp (Finset.mem_erase.mp he').2, hl⟩)
      · fin_cases j <;> exact absurd hl (by decide)
    · apply congrArg (T f8y); funext ⟨l, hl⟩; change l ∈ figure8Inc 3 4 f8y at hl
      rcases l with i | j
      · fin_cases i
        · exact hValOfLeg w' (Sum.inl 0) (Finset.mem_biUnion.mpr ⟨f8y, hm.2.2.1.mp (Finset.mem_erase.mp he').2, hl⟩)
        · exact absurd hl (by decide)
        · exact hValOfLeg w' (Sum.inl 2) (Finset.mem_biUnion.mpr ⟨f8y, hm.2.2.1.mp (Finset.mem_erase.mp he').2, hl⟩)
      · fin_cases j <;> exact absurd hl (by decide)
    · exact absurd rfl (Finset.mem_erase.mp he').1
    · apply congrArg (T f8c); funext ⟨l, hl⟩; change l ∈ figure8Inc 3 4 f8c at hl
      rcases l with i | j
      · fin_cases i <;> exact absurd hl (by decide)
      · fin_cases j
        · exact hValOfLeg w' (Sum.inr 0) (Finset.mem_biUnion.mpr ⟨f8c, hm.2.2.2.2.mp (Finset.mem_erase.mp he').2, hl⟩)
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
        · exact hValOfLeg w' (Sum.inr 2) (Finset.mem_biUnion.mpr ⟨f8c, hm.2.2.2.2.mp (Finset.mem_erase.mp he').2, hl⟩)
  have hPair : ∀ w2 : Dom (Sum.inr 2),
      T f8a (fun l => if h : l.val ∈ O then x ⟨l.val, h⟩
          else eW (w2, w') ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f8a, haA, l.2⟩, h⟩⟩) *
      T f8b (fun l => if h : l.val ∈ O then x ⟨l.val, h⟩
          else eW (w2, w') ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f8b, hbA, l.2⟩, h⟩⟩) =
      T f8a (fun l => match l with
        | ⟨Sum.inr 1, _⟩ => if h' : (Sum.inr 1 : Fig8Leg 3 3) ∈ O' then x' ⟨Sum.inr 1, h'⟩
            else w' ⟨Sum.inr 1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨dtU, huA', by decide⟩, h'⟩⟩
        | ⟨Sum.inr 2, _⟩ => w2
        | ⟨Sum.inr 0, h⟩ => absurd h (by decide) | ⟨Sum.inr 3, h⟩ => absurd h (by decide)
        | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide)) *
      T f8b (fun l => match l with
        | ⟨Sum.inr 2, _⟩ => w2
        | ⟨Sum.inr 3, _⟩ => if h' : (Sum.inr 2 : Fig8Leg 3 3) ∈ O' then x' ⟨Sum.inr 2, h'⟩
            else w' ⟨Sum.inr 2, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨dtU, huA', by decide⟩, h'⟩⟩
        | ⟨Sum.inr 0, h⟩ => absurd h (by decide) | ⟨Sum.inr 1, h⟩ => absurd h (by decide)
        | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide)) := by
    intro w2; congr 1
    · apply congrArg (T f8a); funext ⟨l, hl⟩
      rcases l with i | j
      · fin_cases i <;> exact absurd hl (by decide)
      · fin_cases j
        · exact absurd hl (by decide)
        · exact hValOfLeg w' (Sum.inr 1) (Finset.mem_biUnion.mpr ⟨f8a, haA, hl⟩)
        · simp [h2NotO, eW]
        · exact absurd hl (by decide)
    · apply congrArg (T f8b); funext ⟨l, hl⟩
      rcases l with i | j
      · fin_cases i <;> exact absurd hl (by decide)
      · fin_cases j
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
        · simp [h2NotO, eW]
        · exact hValOfLeg w' (Sum.inr 2) (Finset.mem_biUnion.mpr ⟨f8b, hbA, hl⟩)
  have hLhs : (∑ w2 : Dom (Sum.inr 2),
      ∏ e : ↥A, T e.val (fun l => if h : l.val ∈ O then x ⟨l.val, h⟩
        else eW (w2, w') ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      (∑ w2 : Dom (Sum.inr 2),
        T f8a (fun l => match l with
          | ⟨Sum.inr 1, _⟩ => if h' : (Sum.inr 1 : Fig8Leg 3 3) ∈ O' then x' ⟨Sum.inr 1, h'⟩
              else w' ⟨Sum.inr 1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨dtU, huA', by decide⟩, h'⟩⟩
          | ⟨Sum.inr 2, _⟩ => w2
          | ⟨Sum.inr 0, h⟩ => absurd h (by decide) | ⟨Sum.inr 3, h⟩ => absurd h (by decide)
          | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide)) *
        T f8b (fun l => match l with
          | ⟨Sum.inr 2, _⟩ => w2
          | ⟨Sum.inr 3, _⟩ => if h' : (Sum.inr 2 : Fig8Leg 3 3) ∈ O' then x' ⟨Sum.inr 2, h'⟩
              else w' ⟨Sum.inr 2, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨dtU, huA', by decide⟩, h'⟩⟩
          | ⟨Sum.inr 0, h⟩ => absurd h (by decide) | ⟨Sum.inr 1, h⟩ => absurd h (by decide)
          | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide))) *
      (∏ e' : ↥ARest, contractUW T e'.val
        (fun l' => if h' : l'.val ∈ O' then x' ⟨l'.val, h'⟩
          else w' ⟨l'.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e'.val, (Finset.mem_erase.mp e'.2).2, l'.2⟩, h'⟩⟩)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w2 _
    rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_bool]
    dsimp only [eFac, Equiv.coe_fn_mk]
    rw [mul_comm (T f8b _), hPair w2]
    congr 1
    apply Finset.prod_congr rfl; intro e' _; exact hRestEq w2 e'
  rw [hLhs]; rfl

private lemma contractPair_at_boundary_notMem {K : Type} [Field K] {Dom : Fig8Leg 3 4 → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site 3 4, HNTensorK K Dom (figure8Inc 3 4 e))
    (A : Finset (Fig8Site 3 4)) (hCo : f8a ∈ A ↔ f8b ∈ A) (haA : f8a ∉ A)
    (x : LegAssign Dom (boundaryLegs (figure8Inc 3 4) A)) :
    evalSubTNK (figure8Inc 3 4) T A (boundaryLegs (figure8Inc 3 4) A) x =
      evalSubTNK (figure8Inc 3 3) (contractUW T) (A.image coarsenSite)
        (boundaryLegs (figure8Inc 3 3) (A.image coarsenSite))
        (fun l' => x ⟨coarsenLegEmb l'.val, by
          rw [coarsen_boundary_coOccur hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩) := by
  have hm := coarsenSite_mem_iff hCo.mpr
  let O := boundaryLegs (figure8Inc 3 4) A
  let O' := boundaryLegs (figure8Inc 3 3) (A.image coarsenSite)
  have hOeq : O = O'.map ⟨coarsenLegEmb, coarsenLegEmb_injective⟩ := coarsen_boundary_coOccur hCo
  let x' : LegAssign (fun l' => Dom (coarsenLegEmb l')) O' :=
    fun l' => x ⟨coarsenLegEmb l'.val, by rw [coarsen_boundary_coOccur hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩
  have hOiff : ∀ l' : Fig8Leg 3 3, coarsenLegEmb l' ∈ O ↔ l' ∈ O' := by
    intro l'; rw [hOeq]; simp
  have hBiIff := coarsen_biUnion_coOccur hCo
  let W := A.biUnion (figure8Inc 3 4) \ O
  let W' := (A.image coarsenSite).biUnion (figure8Inc 3 3) \ O'
  have hValOfLeg : ∀ (w' : LegAssign (fun l' => Dom (coarsenLegEmb l')) W')
      (l' : Fig8Leg 3 3) (hl : coarsenLegEmb l' ∈ A.biUnion (figure8Inc 3 4)),
      ((if h : coarsenLegEmb l' ∈ O then x ⟨coarsenLegEmb l', h⟩
        else (w' ⟨l', Finset.mem_sdiff.mpr ⟨(hBiIff l').mp hl, fun h' => h ((hOiff l').mpr h')⟩⟩ : Dom (coarsenLegEmb l'))) : Dom (coarsenLegEmb l')) =
      (if h' : l' ∈ O' then (x' ⟨l', h'⟩ : Dom (coarsenLegEmb l'))
       else (w' ⟨l', Finset.mem_sdiff.mpr ⟨(hBiIff l').mp hl, h'⟩⟩ : Dom (coarsenLegEmb l'))) := by
    intro w' l' hl
    by_cases h' : l' ∈ O'
    · have h : coarsenLegEmb l' ∈ O := (hOiff l').mpr h'
      simp only [h, h', ↓reduceDIte, x']
    · have h : coarsenLegEmb l' ∉ O := fun hh => h' ((hOiff l').mp hh)
      simp only [h, h', ↓reduceDIte]
  have hbNot : f8b ∉ A := fun h => haA (hCo.mpr h)
  have h2NotBi : (Sum.inr 2 : Fig8Leg 3 4) ∉ A.biUnion (figure8Inc 3 4) := by
    intro h; rcases Finset.mem_biUnion.mp h with ⟨e, he, hl⟩
    rcases (leg34_touch (Sum.inr 2) e).mp hl with rfl | rfl
    · exact haA he
    · exact hbNot he
  have huNot : dtU ∉ A.image coarsenSite := fun h => haA (hm.2.2.2.1.mp h)
  let eW : LegAssign (fun l' => Dom (coarsenLegEmb l')) W' ≃ LegAssign Dom W :=
    { toFun := fun w' l =>
        match l with
        | ⟨Sum.inl i, hl⟩ => w' ⟨Sum.inl i, Finset.mem_sdiff.mpr
            ⟨(hBiIff (Sum.inl i)).mp (Finset.mem_sdiff.mp hl).1,
             fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff (Sum.inl i)).mpr h)⟩⟩
        | ⟨Sum.inr 0, hl⟩ => w' ⟨Sum.inr 0, Finset.mem_sdiff.mpr
            ⟨(hBiIff (Sum.inr 0)).mp (Finset.mem_sdiff.mp hl).1,
             fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff (Sum.inr 0)).mpr h)⟩⟩
        | ⟨Sum.inr 1, hl⟩ => w' ⟨Sum.inr 1, Finset.mem_sdiff.mpr
            ⟨(hBiIff (Sum.inr 1)).mp (Finset.mem_sdiff.mp hl).1,
             fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff (Sum.inr 1)).mpr h)⟩⟩
        | ⟨Sum.inr 2, hl⟩ => absurd (Finset.mem_sdiff.mp hl).1 h2NotBi
        | ⟨Sum.inr 3, hl⟩ => w' ⟨Sum.inr 2, Finset.mem_sdiff.mpr
            ⟨(hBiIff (Sum.inr 2)).mp (Finset.mem_sdiff.mp hl).1,
             fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff (Sum.inr 2)).mpr h)⟩⟩
      invFun := fun w l' => w ⟨coarsenLegEmb l'.val, Finset.mem_sdiff.mpr
        ⟨(hBiIff l'.val).mpr (Finset.mem_sdiff.mp l'.2).1,
         fun h => (Finset.mem_sdiff.mp l'.2).2 ((hOiff l'.val).mp h)⟩⟩
      left_inv := fun _ => funext fun ⟨l', _⟩ => by rcases l' with i | j; rfl; fin_cases j <;> rfl
      right_inv := fun _ => funext fun ⟨l, hl⟩ => by
        rcases l with i | j
        · rfl
        · fin_cases j
          · rfl
          · rfl
          · exact absurd (Finset.mem_sdiff.mp hl).1 h2NotBi
          · rfl }
  let eFac : ↥(A.image coarsenSite) ≃ ↥A :=
    { toFun := fun ⟨e', he'⟩ => ⟨expandSite33 e', (expandSite33_mem_iff hCo.mpr e').mpr he'⟩
      invFun := fun ⟨e, he⟩ => ⟨coarsenSite e, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
      left_inv := fun ⟨e', _⟩ => Subtype.ext (coarsenSite_expandSite33 e')
      right_inv := fun ⟨e, he⟩ => Subtype.ext (expandSite33_coarsenSite (fun h => hbNot (h ▸ he))) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro w' _
  rw [← Equiv.prod_comp eFac]
  apply Finset.prod_congr rfl; intro ⟨e', he'⟩ _
  rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl
  · apply congrArg (T none); funext ⟨l, hl⟩; change l ∈ figure8Inc 3 4 none at hl
    rcases l with i | j
    · fin_cases i
      · exact hValOfLeg w' (Sum.inl 0) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp he', hl⟩)
      · exact hValOfLeg w' (Sum.inl 1) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp he', hl⟩)
      · exact absurd hl (by decide)
    · fin_cases j
      · exact hValOfLeg w' (Sum.inr 0) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp he', hl⟩)
      · exact hValOfLeg w' (Sum.inr 1) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp he', hl⟩)
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
  · apply congrArg (T f8x); funext ⟨l, hl⟩; change l ∈ figure8Inc 3 4 f8x at hl
    rcases l with i | j
    · fin_cases i
      · exact absurd hl (by decide)
      · exact hValOfLeg w' (Sum.inl 1) (Finset.mem_biUnion.mpr ⟨f8x, hm.2.1.mp he', hl⟩)
      · exact hValOfLeg w' (Sum.inl 2) (Finset.mem_biUnion.mpr ⟨f8x, hm.2.1.mp he', hl⟩)
    · fin_cases j <;> exact absurd hl (by decide)
  · apply congrArg (T f8y); funext ⟨l, hl⟩; change l ∈ figure8Inc 3 4 f8y at hl
    rcases l with i | j
    · fin_cases i
      · exact hValOfLeg w' (Sum.inl 0) (Finset.mem_biUnion.mpr ⟨f8y, hm.2.2.1.mp he', hl⟩)
      · exact absurd hl (by decide)
      · exact hValOfLeg w' (Sum.inl 2) (Finset.mem_biUnion.mpr ⟨f8y, hm.2.2.1.mp he', hl⟩)
    · fin_cases j <;> exact absurd hl (by decide)
  · exact absurd he' huNot
  · apply congrArg (T f8c); funext ⟨l, hl⟩; change l ∈ figure8Inc 3 4 f8c at hl
    rcases l with i | j
    · fin_cases i <;> exact absurd hl (by decide)
    · fin_cases j
      · exact hValOfLeg w' (Sum.inr 0) (Finset.mem_biUnion.mpr ⟨f8c, hm.2.2.2.2.mp he', hl⟩)
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · exact hValOfLeg w' (Sum.inr 2) (Finset.mem_biUnion.mpr ⟨f8c, hm.2.2.2.2.mp he', hl⟩)

/-- **Contraction Preservation (`contractPair_at_boundary`):**
For every scope `A ⊆ Fig8Site 3 4` with `f8a ∈ A ↔ f8b ∈ A`, contracting `(u, w)` via
`contractUW` preserves `evalSubTNK` identically on the exact boundary. -/
theorem contractPair_at_boundary {K : Type} [Field K] {Dom : Fig8Leg 3 4 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site 3 4, HNTensorK K Dom (figure8Inc 3 4 e))
    (A : Finset (Fig8Site 3 4)) (hCo : f8a ∈ A ↔ f8b ∈ A)
    (x : LegAssign Dom (boundaryLegs (figure8Inc 3 4) A)) :
    evalSubTNK (figure8Inc 3 4) T A (boundaryLegs (figure8Inc 3 4) A) x =
      evalSubTNK (figure8Inc 3 3) (contractUW T) (A.image coarsenSite)
        (boundaryLegs (figure8Inc 3 3) (A.image coarsenSite))
        (fun l' => x ⟨coarsenLegEmb l'.val, by
          rw [coarsen_boundary_coOccur hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩) := by
  by_cases haA : f8a ∈ A
  · exact contractPair_at_boundary_mem T A hCo haA x
  · exact contractPair_at_boundary_notMem T A hCo haA x

lemma evalFullTNK_contractUW {K : Type} [Field K] {Dom : Fig8Leg 3 4 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site 3 4, HNTensorK K Dom (figure8Inc 3 4 e)) :
    evalFullTNK (figure8Inc 3 4) T ∅ emptyLegAssign =
      evalFullTNK (figure8Inc 3 3) (contractUW T) ∅ emptyLegAssign := by
  have hUnivImg : (Finset.univ : Finset (Fig8Site 3 4)).image coarsenSite = Finset.univ := by decide
  have hB1 : (∅ : Finset (Fig8Leg 3 4)) = boundaryLegs (figure8Inc 3 4) Finset.univ :=
    (boundaryLegs_univ _).symm
  have hB2 : boundaryLegs (figure8Inc 3 3) ((Finset.univ : Finset (Fig8Site 3 4)).image coarsenSite) = ∅ := by
    rw [hUnivImg]; exact boundaryLegs_univ _
  unfold evalFullTNK
  rw [evalSubTNK_congr_set (figure8Inc 3 4) T rfl hB1 emptyLegAssign,
      contractPair_at_boundary T Finset.univ (by simp),
      evalSubTNK_congr_set (figure8Inc 3 3) (contractUW T) hUnivImg hB2]
  exact congrArg _ (TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq _)

/-- **Appending the Shared Site `w` (`appendSharedOuter`):**
When `A` contains `u = f8a` and omits both `w = f8b` and `v = f8c`, agreeing on `A` and on the
site tensor at `w` implies agreeing on `insert f8b A`. -/
theorem appendSharedOuter {K : Type} [Field K] {Dom : Fig8Leg 3 4 → Type} [∀ l, Fintype (Dom l)]
    {T₁ T₂ : ∀ e : Fig8Site 3 4, HNTensorK K Dom (figure8Inc 3 4 e)}
    {A : Finset (Fig8Site 3 4)} (haA : f8a ∈ A) (hbNot : f8b ∉ A) (hcNot : f8c ∉ A)
    (hEqA : evalSubTNK (figure8Inc 3 4) T₁ A (boundaryLegs (figure8Inc 3 4) A) =
      evalSubTNK (figure8Inc 3 4) T₂ A (boundaryLegs (figure8Inc 3 4) A))
    (hEqW : T₁ f8b = T₂ f8b) :
    evalSubTNK (figure8Inc 3 4) T₁ (insert f8b A) (boundaryLegs (figure8Inc 3 4) (insert f8b A)) =
      evalSubTNK (figure8Inc 3 4) T₂ (insert f8b A) (boundaryLegs (figure8Inc 3 4) (insert f8b A)) := by
  let A' := insert f8b A
  let O := boundaryLegs (figure8Inc 3 4) A
  let O' := boundaryLegs (figure8Inc 3 4) A'
  let W := A.biUnion (figure8Inc 3 4) \ O
  let W' := A'.biUnion (figure8Inc 3 4) \ O'
  have h2O : (Sum.inr 2 : Fig8Leg 3 4) ∈ O :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f8a, haA, by decide⟩, ⟨f8b, hbNot, by decide⟩⟩
  have h2NotO' : (Sum.inr 2 : Fig8Leg 3 4) ∉ O' := by
    intro h
    rcases (Finset.mem_filter.mp h).2.2 with ⟨e, heNot, hle⟩
    rcases (leg34_touch (Sum.inr 2) e).mp hle with rfl | rfl
    · exact heNot (Finset.mem_insert_of_mem haA)
    · exact heNot (Finset.mem_insert_self _ _)
  have h2W' : (Sum.inr 2 : Fig8Leg 3 4) ∈ W' :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f8b, Finset.mem_insert_self _ _, by decide⟩, h2NotO'⟩
  have h3O' : (Sum.inr 3 : Fig8Leg 3 4) ∈ O' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f8b, Finset.mem_insert_self _ _, by decide⟩,
      ⟨f8c, fun h => by
        rcases Finset.mem_insert.mp h with hEq | hMem
        · exact absurd hEq (by decide)
        · exact hcNot hMem, by decide⟩⟩
  have h3NotBi : (Sum.inr 3 : Fig8Leg 3 4) ∉ A.biUnion (figure8Inc 3 4) := by
    intro h; rcases Finset.mem_biUnion.mp h with ⟨e, he, hle⟩
    rcases (leg34_touch (Sum.inr 3) e).mp hle with rfl | rfl
    · exact hbNot he
    · exact hcNot he
  have hNoBOf : ∀ l : Fig8Leg 3 4, l ≠ Sum.inr 2 → l ≠ Sum.inr 3 → l ∉ figure8Inc 3 4 f8b := by
    intro l h2 h3 hl
    rcases l with i | j
    · fin_cases i <;> exact absurd hl (by decide)
    · fin_cases j
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · exact h2 rfl
      · exact h3 rfl
  have hOtherO : ∀ l : Fig8Leg 3 4, l ≠ Sum.inr 2 → l ≠ Sum.inr 3 → (l ∈ O ↔ l ∈ O') := by
    intro l h2 h3
    have hNoB : l ∉ figure8Inc 3 4 f8b := hNoBOf l h2 h3
    simp only [O, O', A', boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e₁, he₁, hle₁⟩, ⟨e₂, he₂, hle₂⟩⟩
      exact ⟨⟨e₁, Finset.mem_insert_of_mem he₁, hle₁⟩,
             ⟨e₂, fun h => by rcases Finset.mem_insert.mp h with rfl | hM; exact hNoB hle₂; exact he₂ hM, hle₂⟩⟩
    · rintro ⟨⟨e₁, he₁, hle₁⟩, ⟨e₂, he₂, hle₂⟩⟩
      exact ⟨⟨e₁, (Finset.mem_insert.mp he₁).resolve_left (fun h => hNoB (h ▸ hle₁)), hle₁⟩,
             ⟨e₂, fun h => he₂ (Finset.mem_insert_of_mem h), hle₂⟩⟩
  have hOtherBi : ∀ l : Fig8Leg 3 4, l ≠ Sum.inr 2 → l ≠ Sum.inr 3 →
      (l ∈ A.biUnion (figure8Inc 3 4) ↔ l ∈ A'.biUnion (figure8Inc 3 4)) := by
    intro l h2 h3
    have hNoB : l ∉ figure8Inc 3 4 f8b := hNoBOf l h2 h3
    simp only [A', Finset.mem_biUnion, Finset.mem_insert]
    exact ⟨fun ⟨e, he, hl⟩ => ⟨e, Or.inr he, hl⟩,
           fun ⟨e, he, hl⟩ => ⟨e, he.resolve_left (fun h => hNoB (h ▸ hl)), hl⟩⟩
  have hW'Iff : ∀ l : Fig8Leg 3 4, l ≠ Sum.inr 2 → (l ∈ W' ↔ l ∈ W) := by
    intro l h2
    by_cases h3 : l = Sum.inr 3
    · subst h3
      exact ⟨fun h => absurd h3O' (Finset.mem_sdiff.mp h).2,
             fun h => absurd (Finset.mem_sdiff.mp h).1 h3NotBi⟩
    · simp only [W, W', Finset.mem_sdiff, hOtherBi l h2 h3, hOtherO l h2 h3]
  have hFactor : ∀ (T : ∀ e : Fig8Site 3 4, HNTensorK K Dom (figure8Inc 3 4 e))
      (x : LegAssign Dom O'),
      evalSubTNK (figure8Inc 3 4) T A' O' x =
        ∑ w2 : Dom (Sum.inr 2),
          T f8b (fun l => match l with
            | ⟨Sum.inr 2, _⟩ => w2
            | ⟨Sum.inr 3, _⟩ => x ⟨Sum.inr 3, h3O'⟩
            | ⟨Sum.inr 0, h⟩ => absurd h (by decide) | ⟨Sum.inr 1, h⟩ => absurd h (by decide)
            | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide)) *
          evalSubTNK (figure8Inc 3 4) T A O (fun l =>
            if h2 : l.val = Sum.inr 2 then h2.symm ▸ w2
            else x ⟨l.val, (hOtherO l.val h2 (fun h3 => h3NotBi (h3 ▸ boundaryLegs_subset_biUnion _ _ l.2))).mp l.2⟩) := by
    intro T x
    let eW : (Dom (Sum.inr 2) × LegAssign Dom W) ≃ LegAssign Dom W' :=
      { toFun := fun ⟨w2, w⟩ l =>
          if h2 : l.val = Sum.inr 2 then h2.symm ▸ w2
          else w ⟨l.val, (hW'Iff l.val h2).mp l.2⟩
        invFun := fun w' =>
          (w' ⟨Sum.inr 2, h2W'⟩,
           fun l => w' ⟨l.val, (hW'Iff l.val (fun h2 => (Finset.mem_sdiff.mp l.2).2 (h2.symm ▸ h2O))).mpr l.2⟩)
        left_inv := fun ⟨w2, w⟩ => Prod.ext (by simp)
          (funext fun ⟨l, hl⟩ => by
            have h2 : l ≠ Sum.inr 2 := fun h => (Finset.mem_sdiff.mp hl).2 (h ▸ h2O)
            simp [h2])
        right_inv := fun w' => funext fun ⟨l, hl⟩ => by
          by_cases h2 : l = Sum.inr 2
          · subst h2; simp
          · simp [h2] }
    let eFac : Option ↥A ≃ ↥A' :=
      { toFun := fun | none => ⟨f8b, Finset.mem_insert_self _ _⟩ | some e => ⟨e.val, Finset.mem_insert_of_mem e.2⟩
        invFun := fun ⟨e, he⟩ => if h : e = f8b then none else some ⟨e, (Finset.mem_insert.mp he).resolve_left h⟩
        left_inv := fun s => by cases s with | none => simp | some e => simp [show e.val ≠ f8b from fun h => hbNot (h ▸ e.2)]
        right_inv := fun ⟨e, he⟩ => by by_cases h : e = f8b <;> simp [h] }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro w2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [← Equiv.prod_comp eFac, Fintype.prod_option]
    congr 1
    · dsimp only [eFac, Equiv.coe_fn_mk]
      apply congrArg (T f8b); funext ⟨l, hl⟩
      rcases l with i | j
      · fin_cases i <;> exact absurd hl (by decide)
      · fin_cases j
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
        · simp [h2NotO', eW]
        · simp [h3O']
    · apply Finset.prod_congr rfl; intro ⟨e, heA⟩ _
      dsimp only [eFac, Equiv.coe_fn_mk]
      apply congrArg (T e); funext ⟨l, hl⟩
      have hlBi : l ∈ A.biUnion (figure8Inc 3 4) := Finset.mem_biUnion.mpr ⟨e, heA, hl⟩
      have h3 : l ≠ Sum.inr 3 := fun h => h3NotBi (h ▸ hlBi)
      by_cases h2 : l = Sum.inr 2
      · subst h2; simp [h2NotO', h2O, eW]
      · by_cases hO : l ∈ O
        · have hO' : l ∈ O' := (hOtherO l h2 h3).mp hO
          simp [hO, hO', h2]
        · have hO' : l ∉ O' := fun h => hO ((hOtherO l h2 h3).mpr h)
          simp [hO, hO', h2, eW]
  funext x
  rw [hFactor T₁ x, hFactor T₂ x, hEqW, hEqA]

/-- Split a `C₃ ∨ C₃` tensor network `T'` into a `C₃ ∨ C₄` tensor network on
`Dom l := Dom' (liftLeg34 l)`, placing `T' dtU` at `u = f8a` and the identity matrix at `w = f8b`. -/
def splitUW {K : Type} [Field K] {Dom' : Fig8Leg 3 3 → Type} [∀ l', DecidableEq (Dom' l')]
    (T' : ∀ e' : Fig8Site 3 3, HNTensorK K Dom' (figure8Inc 3 3 e')) :
    ∀ e : Fig8Site 3 4, HNTensorK K (fun l => Dom' (liftLeg34 l)) (figure8Inc 3 4 e) := fun e x =>
  match e with
  | none => T' none (fun l' =>
      match l' with
      | ⟨Sum.inl 0, _⟩ => x ⟨Sum.inl 0, by decide⟩
      | ⟨Sum.inl 1, _⟩ => x ⟨Sum.inl 1, by decide⟩
      | ⟨Sum.inl 2, h⟩ => absurd h (by decide)
      | ⟨Sum.inr 0, _⟩ => x ⟨Sum.inr 0, by decide⟩
      | ⟨Sum.inr 1, _⟩ => x ⟨Sum.inr 1, by decide⟩
      | ⟨Sum.inr 2, h⟩ => absurd h (by decide))
  | some (Sum.inl i) =>
    if h1 : i.val = 1 then
      T' dtX (fun l' =>
        match l' with
        | ⟨Sum.inl 1, _⟩ => x ⟨Sum.inl 1, by have hi : i = ⟨1, by decide⟩ := Subtype.ext h1; rw [hi]; decide⟩
        | ⟨Sum.inl 2, _⟩ => x ⟨Sum.inl 2, by have hi : i = ⟨1, by decide⟩ := Subtype.ext h1; rw [hi]; decide⟩
        | ⟨Sum.inl 0, h⟩ => absurd h (by decide)
        | ⟨Sum.inr k, h⟩ => absurd h (by fin_cases k <;> decide))
    else
      have hi2 : i = ⟨2, by decide⟩ := Subtype.ext (by
        rcases i with ⟨⟨v, hvlt⟩, hv0⟩; exact Fin.ext (by dsimp only; have : v ≠ 1 := fun h => h1 (Fin.ext h); have : v ≠ 0 := fun h => hv0 (Fin.ext h); omega))
      T' dtY (fun l' =>
        match l' with
        | ⟨Sum.inl 2, _⟩ => x ⟨Sum.inl 2, by rw [hi2]; decide⟩
        | ⟨Sum.inl 0, _⟩ => x ⟨Sum.inl 0, by rw [hi2]; decide⟩
        | ⟨Sum.inl 1, h⟩ => absurd h (by decide)
        | ⟨Sum.inr k, h⟩ => absurd h (by fin_cases k <;> decide))
  | some (Sum.inr j) =>
    if h1 : j.val = 1 then
      T' dtU (fun l' =>
        match l' with
        | ⟨Sum.inr 1, _⟩ => x ⟨Sum.inr 1, by have hj : j = ⟨1, by decide⟩ := Subtype.ext h1; rw [hj]; decide⟩
        | ⟨Sum.inr 2, _⟩ => x ⟨Sum.inr 2, by have hj : j = ⟨1, by decide⟩ := Subtype.ext h1; rw [hj]; decide⟩
        | ⟨Sum.inr 0, h⟩ => absurd h (by decide)
        | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide))
    else if h2 : j.val = 2 then
      have hj2 : j = ⟨2, by decide⟩ := Subtype.ext h2
      let a : Dom' (Sum.inr 2) := x ⟨Sum.inr 2, by rw [hj2]; decide⟩
      let b : Dom' (Sum.inr 2) := x ⟨Sum.inr 3, by rw [hj2]; decide⟩
      if a = b then 1 else 0
    else
      have hj3 : j = ⟨3, by decide⟩ := Subtype.ext (by
        rcases j with ⟨⟨v, hvlt⟩, hv0⟩; exact Fin.ext (by dsimp only; have : v ≠ 1 := fun h => h1 (Fin.ext h); have : v ≠ 2 := fun h => h2 (Fin.ext h); have : v ≠ 0 := fun h => hv0 (Fin.ext h); omega))
      T' dtV (fun l' =>
        match l' with
        | ⟨Sum.inr 2, _⟩ => x ⟨Sum.inr 3, by rw [hj3]; decide⟩
        | ⟨Sum.inr 0, _⟩ => x ⟨Sum.inr 0, by rw [hj3]; decide⟩
        | ⟨Sum.inr 1, h⟩ => absurd h (by decide)
        | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide))

private def liftDomEquiv {Dom' : Fig8Leg 3 3 → Type} (l' : Fig8Leg 3 3) :
    Dom' (liftLeg34 (coarsenLegEmb l')) ≃ Dom' l' :=
  Equiv.cast (congrArg Dom' (liftLeg34_coarsenLegEmb l'))

private lemma contractUW_splitUW {K : Type} [Field K] {Dom' : Fig8Leg 3 3 → Type}
    [∀ l', Fintype (Dom' l')] [∀ l', DecidableEq (Dom' l')]
    (T' : ∀ e' : Fig8Site 3 3, HNTensorK K Dom' (figure8Inc 3 3 e')) :
    contractUW (splitUW T') =
      fun e' y => T' e' (fun l' => liftDomEquiv l'.val (y l')) := by
  funext e' x
  rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl
  · dsimp only [contractUW, splitUW]
    apply congrArg (T' none); funext ⟨l', hl'⟩
    rcases l' with i | j
    · fin_cases i <;> first | rfl | exact absurd hl' (by decide)
    · fin_cases j <;> first | rfl | exact absurd hl' (by decide)
  · dsimp only [contractUW, dtX, splitUW, f8x]; simp only [↓reduceDIte]
    apply congrArg (T' dtX); funext ⟨l', hl'⟩
    rcases l' with i | j
    · fin_cases i <;> first | rfl | exact absurd hl' (by decide)
    · fin_cases j <;> exact absurd hl' (by decide)
  · dsimp only [contractUW, dtY, splitUW, f8y]
    simp only [show ¬ ((2 : Fin 3) = 1) by decide, ↓reduceDIte]
    apply congrArg (T' dtY); funext ⟨l', hl'⟩
    rcases l' with i | j
    · fin_cases i <;> first | rfl | exact absurd hl' (by decide)
    · fin_cases j <;> exact absurd hl' (by decide)
  · let y2 : Dom' (Sum.inr 2) := x ⟨Sum.inr 2, by decide⟩
    have hLhs : contractUW (splitUW T') dtU x =
        ∑ w2 : Dom' (Sum.inr 2),
          T' dtU (fun l' =>
            match l' with
            | ⟨Sum.inr 1, _⟩ => x ⟨Sum.inr 1, by decide⟩
            | ⟨Sum.inr 2, _⟩ => w2
            | ⟨Sum.inr 0, h⟩ => absurd h (by decide)
            | ⟨Sum.inl k, h⟩ => absurd h (by fin_cases k <;> decide)) *
          (if w2 = y2 then 1 else 0) := rfl
    rw [hLhs, Finset.sum_eq_single y2]
    · simp only [↓reduceIte, mul_one]
      apply congrArg (T' dtU); funext ⟨l', hl'⟩
      rcases l' with i | j
      · fin_cases i <;> exact absurd hl' (by decide)
      · fin_cases j
        · exact absurd hl' (by decide)
        · rfl
        · rfl
    · intro w2 _ hne; simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · dsimp only [contractUW, dtV, splitUW, f8c]
    simp only [show ¬ ((2 : Fin 3) = 1) by decide, show ¬ ((3 : Fin 4) = 1) by decide,
      show ¬ ((3 : Fin 4) = 2) by decide, ↓reduceDIte]
    apply congrArg (T' dtV); funext ⟨l', hl'⟩
    rcases l' with i | j
    · fin_cases i <;> exact absurd hl' (by decide)
    · fin_cases j <;> first | rfl | exact absurd hl' (by decide)

/-- **Identity-Insertion Open-Leg Renaming (`insertIdentity_renameOpen`):**
When `A` contains `u = f8a` and omits both `w = f8b` and `v = f8c`, evaluating `splitUW T'`
on `A` equals evaluating `T'` on `A.image coarsenSite` with open leg `Sum.inr 2` renamed. -/
theorem insertIdentity_renameOpen {K : Type} [Field K] {Dom' : Fig8Leg 3 3 → Type}
    [∀ l', Fintype (Dom' l')] [∀ l', DecidableEq (Dom' l')]
    (T' : ∀ e' : Fig8Site 3 3, HNTensorK K Dom' (figure8Inc 3 3 e'))
    (A : Finset (Fig8Site 3 4)) (haA : f8a ∈ A) (hbNot : f8b ∉ A) (hcNot : f8c ∉ A)
    (x : LegAssign (fun l => Dom' (liftLeg34 l)) (boundaryLegs (figure8Inc 3 4) A)) :
    ∃ x' : LegAssign Dom' (boundaryLegs (figure8Inc 3 3) (A.image coarsenSite)),
      evalSubTNK (figure8Inc 3 4) (splitUW T') A (boundaryLegs (figure8Inc 3 4) A) x =
        evalSubTNK (figure8Inc 3 3) T' (A.image coarsenSite)
          (boundaryLegs (figure8Inc 3 3) (A.image coarsenSite)) x' ∧
      ∀ (U' : ∀ e' : Fig8Site 3 3, HNTensorK K Dom' (figure8Inc 3 3 e')),
        evalSubTNK (figure8Inc 3 4) (splitUW U') A (boundaryLegs (figure8Inc 3 4) A) x =
          evalSubTNK (figure8Inc 3 3) U' (A.image coarsenSite)
            (boundaryLegs (figure8Inc 3 3) (A.image coarsenSite)) x' := by
  have hm := coarsenSite_mem_iff (fun hb => absurd hb hbNot)
  let O := boundaryLegs (figure8Inc 3 4) A
  let O' := boundaryLegs (figure8Inc 3 3) (A.image coarsenSite)
  let W := A.biUnion (figure8Inc 3 4) \ O
  let W' := (A.image coarsenSite).biUnion (figure8Inc 3 3) \ O'
  have h3NotBi : (Sum.inr 3 : Fig8Leg 3 4) ∉ A.biUnion (figure8Inc 3 4) := by
    intro h; rcases Finset.mem_biUnion.mp h with ⟨e, he, hl⟩
    rcases (leg34_touch (Sum.inr 3) e).mp hl with rfl | rfl
    · exact hbNot he
    · exact hcNot he
  have h3NotO : (Sum.inr 3 : Fig8Leg 3 4) ∉ O := fun h => h3NotBi (boundaryLegs_subset_biUnion _ _ h)
  -- Leg bijection omitting `Sum.inr 3` (`inr 2 ↔ inr 2`!):
  let legTo34 : Fig8Leg 3 3 → Fig8Leg 3 4
    | Sum.inl i => Sum.inl i
    | Sum.inr 0 => Sum.inr 0
    | Sum.inr 1 => Sum.inr 1
    | Sum.inr 2 => Sum.inr 2
  have hLiftTo : ∀ l' : Fig8Leg 3 3, liftLeg34 (legTo34 l') = l' := fun l' => by
    rcases l' with i | j; rfl; fin_cases j <;> rfl
  have hBiIff : ∀ l' : Fig8Leg 3 3,
      legTo34 l' ∈ A.biUnion (figure8Inc 3 4) ↔ l' ∈ (A.image coarsenSite).biUnion (figure8Inc 3 3) := by
    intro l'
    simp only [Finset.mem_biUnion]
    rcases l' with i | j
    · fin_cases i
      · constructor
        · rintro ⟨e, he, hl⟩; rcases (leg34_touch (Sum.inl 0) e).mp hl with rfl | rfl
          · exact ⟨none, hm.1.mpr he, by decide⟩
          · exact ⟨dtY, hm.2.2.1.mpr he, by decide⟩
        · rintro ⟨e', he', hl'⟩; rcases (leg33_touch (Sum.inl 0) e').mp hl' with rfl | rfl
          · exact ⟨none, hm.1.mp he', by decide⟩
          · exact ⟨f8y, hm.2.2.1.mp he', by decide⟩
      · constructor
        · rintro ⟨e, he, hl⟩; rcases (leg34_touch (Sum.inl 1) e).mp hl with rfl | rfl
          · exact ⟨none, hm.1.mpr he, by decide⟩
          · exact ⟨dtX, hm.2.1.mpr he, by decide⟩
        · rintro ⟨e', he', hl'⟩; rcases (leg33_touch (Sum.inl 1) e').mp hl' with rfl | rfl
          · exact ⟨none, hm.1.mp he', by decide⟩
          · exact ⟨f8x, hm.2.1.mp he', by decide⟩
      · constructor
        · rintro ⟨e, he, hl⟩; rcases (leg34_touch (Sum.inl 2) e).mp hl with rfl | rfl
          · exact ⟨dtX, hm.2.1.mpr he, by decide⟩
          · exact ⟨dtY, hm.2.2.1.mpr he, by decide⟩
        · rintro ⟨e', he', hl'⟩; rcases (leg33_touch (Sum.inl 2) e').mp hl' with rfl | rfl
          · exact ⟨f8x, hm.2.1.mp he', by decide⟩
          · exact ⟨f8y, hm.2.2.1.mp he', by decide⟩
    · fin_cases j
      · constructor
        · rintro ⟨e, he, hl⟩; rcases (leg34_touch (Sum.inr 0) e).mp hl with rfl | rfl
          · exact ⟨none, hm.1.mpr he, by decide⟩
          · exact absurd he hcNot
        · rintro ⟨e', he', hl'⟩; rcases (leg33_touch (Sum.inr 0) e').mp hl' with rfl | rfl
          · exact ⟨none, hm.1.mp he', by decide⟩
          · exact absurd (hm.2.2.2.2.mp he') hcNot
      · constructor
        · rintro ⟨e, he, hl⟩; rcases (leg34_touch (Sum.inr 1) e).mp hl with rfl | rfl
          · exact ⟨none, hm.1.mpr he, by decide⟩
          · exact ⟨dtU, hm.2.2.2.1.mpr he, by decide⟩
        · rintro ⟨e', he', hl'⟩; rcases (leg33_touch (Sum.inr 1) e').mp hl' with rfl | rfl
          · exact ⟨none, hm.1.mp he', by decide⟩
          · exact ⟨f8a, hm.2.2.2.1.mp he', by decide⟩
      · constructor
        · intro _; exact ⟨dtU, hm.2.2.2.1.mpr haA, by decide⟩
        · intro _; exact ⟨f8a, haA, by decide⟩
  have hOIff : ∀ l' : Fig8Leg 3 3, legTo34 l' ∈ O ↔ l' ∈ O' := by
    intro l'
    simp only [O, O', boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l' with i | j
    · fin_cases i
      · constructor
        · rintro ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩
          rcases (leg34_touch (Sum.inl 0) a).mp hla with rfl | rfl <;>
            rcases (leg34_touch (Sum.inl 0) b).mp hlb with rfl | rfl
          · exact absurd ha hb
          · exact ⟨⟨none, hm.1.mpr ha, by decide⟩, ⟨dtY, fun h => hb (hm.2.2.1.mp h), by decide⟩⟩
          · exact ⟨⟨dtY, hm.2.2.1.mpr ha, by decide⟩, ⟨none, fun h => hb (hm.1.mp h), by decide⟩⟩
          · exact absurd ha hb
        · rintro ⟨⟨a', ha', hla'⟩, ⟨b', hb', hlb'⟩⟩
          rcases (leg33_touch (Sum.inl 0) a').mp hla' with rfl | rfl <;>
            rcases (leg33_touch (Sum.inl 0) b').mp hlb' with rfl | rfl
          · exact absurd ha' hb'
          · exact ⟨⟨none, hm.1.mp ha', by decide⟩, ⟨f8y, fun h => hb' (hm.2.2.1.mpr h), by decide⟩⟩
          · exact ⟨⟨f8y, hm.2.2.1.mp ha', by decide⟩, ⟨none, fun h => hb' (hm.1.mpr h), by decide⟩⟩
          · exact absurd ha' hb'
      · constructor
        · rintro ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩
          rcases (leg34_touch (Sum.inl 1) a).mp hla with rfl | rfl <;>
            rcases (leg34_touch (Sum.inl 1) b).mp hlb with rfl | rfl
          · exact absurd ha hb
          · exact ⟨⟨none, hm.1.mpr ha, by decide⟩, ⟨dtX, fun h => hb (hm.2.1.mp h), by decide⟩⟩
          · exact ⟨⟨dtX, hm.2.1.mpr ha, by decide⟩, ⟨none, fun h => hb (hm.1.mp h), by decide⟩⟩
          · exact absurd ha hb
        · rintro ⟨⟨a', ha', hla'⟩, ⟨b', hb', hlb'⟩⟩
          rcases (leg33_touch (Sum.inl 1) a').mp hla' with rfl | rfl <;>
            rcases (leg33_touch (Sum.inl 1) b').mp hlb' with rfl | rfl
          · exact absurd ha' hb'
          · exact ⟨⟨none, hm.1.mp ha', by decide⟩, ⟨f8x, fun h => hb' (hm.2.1.mpr h), by decide⟩⟩
          · exact ⟨⟨f8x, hm.2.1.mp ha', by decide⟩, ⟨none, fun h => hb' (hm.1.mpr h), by decide⟩⟩
          · exact absurd ha' hb'
      · constructor
        · rintro ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩
          rcases (leg34_touch (Sum.inl 2) a).mp hla with rfl | rfl <;>
            rcases (leg34_touch (Sum.inl 2) b).mp hlb with rfl | rfl
          · exact absurd ha hb
          · exact ⟨⟨dtX, hm.2.1.mpr ha, by decide⟩, ⟨dtY, fun h => hb (hm.2.2.1.mp h), by decide⟩⟩
          · exact ⟨⟨dtY, hm.2.2.1.mpr ha, by decide⟩, ⟨dtX, fun h => hb (hm.2.1.mp h), by decide⟩⟩
          · exact absurd ha hb
        · rintro ⟨⟨a', ha', hla'⟩, ⟨b', hb', hlb'⟩⟩
          rcases (leg33_touch (Sum.inl 2) a').mp hla' with rfl | rfl <;>
            rcases (leg33_touch (Sum.inl 2) b').mp hlb' with rfl | rfl
          · exact absurd ha' hb'
          · exact ⟨⟨f8x, hm.2.1.mp ha', by decide⟩, ⟨f8y, fun h => hb' (hm.2.2.1.mpr h), by decide⟩⟩
          · exact ⟨⟨f8y, hm.2.2.1.mp ha', by decide⟩, ⟨f8x, fun h => hb' (hm.2.1.mpr h), by decide⟩⟩
          · exact absurd ha' hb'
    · fin_cases j
      · constructor
        · rintro ⟨⟨a, ha, hla⟩, _⟩
          rcases (leg34_touch (Sum.inr 0) a).mp hla with rfl | rfl
          · exact ⟨⟨none, hm.1.mpr ha, by decide⟩, ⟨dtV, fun h => hcNot (hm.2.2.2.2.mp h), by decide⟩⟩
          · exact absurd ha hcNot
        · rintro ⟨⟨a', ha', hla'⟩, _⟩
          rcases (leg33_touch (Sum.inr 0) a').mp hla' with rfl | rfl
          · exact ⟨⟨none, hm.1.mp ha', by decide⟩, ⟨f8c, hcNot, by decide⟩⟩
          · exact absurd (hm.2.2.2.2.mp ha') hcNot
      · constructor
        · rintro ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩
          rcases (leg34_touch (Sum.inr 1) a).mp hla with rfl | rfl <;>
            rcases (leg34_touch (Sum.inr 1) b).mp hlb with rfl | rfl
          · exact absurd ha hb
          · exact ⟨⟨none, hm.1.mpr ha, by decide⟩, ⟨dtU, fun h => hb (hm.2.2.2.1.mp h), by decide⟩⟩
          · exact ⟨⟨dtU, hm.2.2.2.1.mpr ha, by decide⟩, ⟨none, fun h => hb (hm.1.mp h), by decide⟩⟩
          · exact absurd ha hb
        · rintro ⟨⟨a', ha', hla'⟩, ⟨b', hb', hlb'⟩⟩
          rcases (leg33_touch (Sum.inr 1) a').mp hla' with rfl | rfl <;>
            rcases (leg33_touch (Sum.inr 1) b').mp hlb' with rfl | rfl
          · exact absurd ha' hb'
          · exact ⟨⟨none, hm.1.mp ha', by decide⟩, ⟨f8a, fun h => hb' (hm.2.2.2.1.mpr h), by decide⟩⟩
          · exact ⟨⟨f8a, hm.2.2.2.1.mp ha', by decide⟩, ⟨none, fun h => hb' (hm.1.mpr h), by decide⟩⟩
          · exact absurd ha' hb'
      · exact ⟨fun _ => ⟨⟨dtU, hm.2.2.2.1.mpr haA, by decide⟩, ⟨dtV, fun h => hcNot (hm.2.2.2.2.mp h), by decide⟩⟩,
               fun _ => ⟨⟨f8a, haA, by decide⟩, ⟨f8b, hbNot, by decide⟩⟩⟩
  let x' : LegAssign Dom' O' := fun l' =>
    cast (congrArg Dom' (hLiftTo l'.val)) (x ⟨legTo34 l'.val, (hOIff l'.val).mpr l'.2⟩)
  have hMain : ∀ (U' : ∀ e' : Fig8Site 3 3, HNTensorK K Dom' (figure8Inc 3 3 e')),
      evalSubTNK (figure8Inc 3 4) (splitUW U') A O x =
        evalSubTNK (figure8Inc 3 3) U' (A.image coarsenSite) O' x' := by
    intro U'
    let eW : LegAssign Dom' W' ≃ LegAssign (fun l => Dom' (liftLeg34 l)) W :=
      { toFun := fun w' l =>
          match l with
          | ⟨Sum.inl i, hl⟩ => w' ⟨Sum.inl i, Finset.mem_sdiff.mpr
              ⟨(hBiIff (Sum.inl i)).mp (Finset.mem_sdiff.mp hl).1,
               fun h => (Finset.mem_sdiff.mp hl).2 ((hOIff (Sum.inl i)).mpr h)⟩⟩
          | ⟨Sum.inr 0, hl⟩ => w' ⟨Sum.inr 0, Finset.mem_sdiff.mpr
              ⟨(hBiIff (Sum.inr 0)).mp (Finset.mem_sdiff.mp hl).1,
               fun h => (Finset.mem_sdiff.mp hl).2 ((hOIff (Sum.inr 0)).mpr h)⟩⟩
          | ⟨Sum.inr 1, hl⟩ => w' ⟨Sum.inr 1, Finset.mem_sdiff.mpr
              ⟨(hBiIff (Sum.inr 1)).mp (Finset.mem_sdiff.mp hl).1,
               fun h => (Finset.mem_sdiff.mp hl).2 ((hOIff (Sum.inr 1)).mpr h)⟩⟩
          | ⟨Sum.inr 2, hl⟩ => w' ⟨Sum.inr 2, Finset.mem_sdiff.mpr
              ⟨(hBiIff (Sum.inr 2)).mp (Finset.mem_sdiff.mp hl).1,
               fun h => (Finset.mem_sdiff.mp hl).2 ((hOIff (Sum.inr 2)).mpr h)⟩⟩
          | ⟨Sum.inr 3, hl⟩ => absurd (Finset.mem_sdiff.mp hl).1 h3NotBi
        invFun := fun w l' =>
          cast (congrArg Dom' (hLiftTo l'.val))
            (w ⟨legTo34 l'.val, Finset.mem_sdiff.mpr
              ⟨(hBiIff l'.val).mpr (Finset.mem_sdiff.mp l'.2).1,
               fun h => (Finset.mem_sdiff.mp l'.2).2 ((hOIff l'.val).mp h)⟩⟩)
        left_inv := fun w' => funext fun ⟨l', _⟩ => by rcases l' with i | j; rfl; fin_cases j <;> rfl
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          rcases l with i | j
          · rfl
          · fin_cases j
            · rfl
            · rfl
            · rfl
            · exact absurd (Finset.mem_sdiff.mp hl).1 h3NotBi }
    let eFac : ↥(A.image coarsenSite) ≃ ↥A :=
      { toFun := fun ⟨e', he'⟩ => ⟨expandSite33 e', (expandSite33_mem_iff (fun h => absurd h hbNot) e').mpr he'⟩
        invFun := fun ⟨e, he⟩ => ⟨coarsenSite e, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
        left_inv := fun ⟨e', _⟩ => Subtype.ext (coarsenSite_expandSite33 e')
        right_inv := fun ⟨e, he⟩ => Subtype.ext (expandSite33_coarsenSite (fun h => hbNot (h ▸ he))) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w' _
    rw [← Equiv.prod_comp eFac]
    apply Finset.prod_congr rfl; intro ⟨e', he'⟩ _
    have hLegEq : ∀ (l' : Fig8Leg 3 3) (hl : legTo34 l' ∈ A.biUnion (figure8Inc 3 4)),
        cast (congrArg Dom' (hLiftTo l'))
          (if h : legTo34 l' ∈ O then x ⟨legTo34 l', h⟩
           else eW w' ⟨legTo34 l', Finset.mem_sdiff.mpr ⟨hl, h⟩⟩) =
        if h' : l' ∈ O' then x' ⟨l', h'⟩
        else w' ⟨l', Finset.mem_sdiff.mpr ⟨(hBiIff l').mp hl, h'⟩⟩ := by
      intro l' hl
      by_cases h' : l' ∈ O'
      · have h : legTo34 l' ∈ O := (hOIff l').mpr h'
        simp only [h, h', ↓reduceDIte, x']
      · have h : legTo34 l' ∉ O := fun hh => h' ((hOIff l').mp hh)
        simp only [h, h', ↓reduceDIte]
        rcases l' with i | j
        · rfl
        · fin_cases j <;> rfl
    rcases fig8Site33_exhaust e' with rfl | rfl | rfl | rfl | rfl
    · apply congrArg (U' none); funext ⟨l', hl'⟩
      rcases l' with i | j
      · fin_cases i
        · exact hLegEq (Sum.inl 0) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp he', by decide⟩)
        · exact hLegEq (Sum.inl 1) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp he', by decide⟩)
        · exact absurd hl' (by decide)
      · fin_cases j
        · exact hLegEq (Sum.inr 0) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp he', by decide⟩)
        · exact hLegEq (Sum.inr 1) (Finset.mem_biUnion.mpr ⟨none, hm.1.mp he', by decide⟩)
        · exact absurd hl' (by decide)
    · apply congrArg (U' dtX); funext ⟨l', hl'⟩
      rcases l' with i | j
      · fin_cases i
        · exact absurd hl' (by decide)
        · exact hLegEq (Sum.inl 1) (Finset.mem_biUnion.mpr ⟨f8x, hm.2.1.mp he', by decide⟩)
        · exact hLegEq (Sum.inl 2) (Finset.mem_biUnion.mpr ⟨f8x, hm.2.1.mp he', by decide⟩)
      · fin_cases j <;> exact absurd hl' (by decide)
    · apply congrArg (U' dtY); funext ⟨l', hl'⟩
      rcases l' with i | j
      · fin_cases i
        · exact hLegEq (Sum.inl 0) (Finset.mem_biUnion.mpr ⟨f8y, hm.2.2.1.mp he', by decide⟩)
        · exact absurd hl' (by decide)
        · exact hLegEq (Sum.inl 2) (Finset.mem_biUnion.mpr ⟨f8y, hm.2.2.1.mp he', by decide⟩)
      · fin_cases j <;> exact absurd hl' (by decide)
    · apply congrArg (U' dtU); funext ⟨l', hl'⟩
      rcases l' with i | j
      · fin_cases i <;> exact absurd hl' (by decide)
      · fin_cases j
        · exact absurd hl' (by decide)
        · exact hLegEq (Sum.inr 1) (Finset.mem_biUnion.mpr ⟨f8a, hm.2.2.2.1.mp he', by decide⟩)
        · exact hLegEq (Sum.inr 2) (Finset.mem_biUnion.mpr ⟨f8a, hm.2.2.2.1.mp he', by decide⟩)
    · exact absurd (hm.2.2.2.2.mp he') hcNot
  exact ⟨x', hMain T', hMain⟩

private lemma fig8_34_bdry_f8b :
    boundaryLegs (figure8Inc 3 4) {f8b} = figure8Inc 3 4 f8b := by
  decide

/-- **HEADLINE THEOREM 2A (`swallowableWedge_twinLE_iff`):**
Over **EVERY** field `K` and for **EVERY** wire-dimension bound `d : ℕ`, if `P` is a swallowable
subdivision family on `C₃ ∨ C₄` (`figure8Inc 3 4`), then separating twins of wire dimension `≤ d`
on `(figure8Inc 3 4, P)` are equivalent to separating twins of wire dimension `≤ d` on the
coarsened double-triangle problem `(figure8Inc 3 3, coarsenWedge P)`! -/
theorem swallowableWedge_twinLE_iff {K : Type} [Field K]
    {P : Finset (Finset (Fig8Site 3 4))} (hSw : SwallowableWedge P) (d : ℕ) :
    TwinLE K (figure8Inc 3 4) P d ↔ TwinLE K (figure8Inc 3 3) (coarsenWedge P) d := by
  constructor
  · -- `→`: contract `(u = f8a, w = f8b)` via `contractUW`.
    rintro ⟨Dom, _, _, hCard, T₁, T₂, hPrem, hSep⟩
    refine ⟨fun l' => Dom (coarsenLegEmb l'), fun _ => inferInstance, fun _ => inferInstance,
      fun l' => hCard (coarsenLegEmb l'), contractUW T₁, contractUW T₂, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAErase, rfl⟩
      have hANe : A ≠ {f8b} := (Finset.mem_erase.mp hAErase).1
      have hAP : A ∈ P := (Finset.mem_erase.mp hAErase).2
      have hCoPair : ∀ (A₀ : Finset (Fig8Site 3 4)), (f8a ∈ A₀ ↔ f8b ∈ A₀) →
          evalSubTNK (figure8Inc 3 4) T₁ A₀ (boundaryLegs (figure8Inc 3 4) A₀) =
            evalSubTNK (figure8Inc 3 4) T₂ A₀ (boundaryLegs (figure8Inc 3 4) A₀) →
          evalSubTNK (figure8Inc 3 3) (contractUW T₁) (A₀.image coarsenSite)
              (boundaryLegs (figure8Inc 3 3) (A₀.image coarsenSite)) =
            evalSubTNK (figure8Inc 3 3) (contractUW T₂) (A₀.image coarsenSite)
              (boundaryLegs (figure8Inc 3 3) (A₀.image coarsenSite)) := by
        intro A₀ hCo hEqA₀
        funext x'
        let xFull : LegAssign Dom (boundaryLegs (figure8Inc 3 4) A₀) := fun l =>
          match l with
          | ⟨Sum.inl i, h⟩ => x' ⟨Sum.inl i, by
              rw [coarsen_boundary_coOccur hCo, Finset.mem_map] at h
              rcases h with ⟨l', hl', hEq⟩
              exact (coarsenLegEmb_injective (hEq.trans (show (Sum.inl i : Fig8Leg 3 4) = coarsenLegEmb (Sum.inl i) from rfl))) ▸ hl'⟩
          | ⟨Sum.inr 0, h⟩ => x' ⟨Sum.inr 0, by
              rw [coarsen_boundary_coOccur hCo, Finset.mem_map] at h
              rcases h with ⟨l', hl', hEq⟩
              exact (coarsenLegEmb_injective (hEq.trans (show (Sum.inr 0 : Fig8Leg 3 4) = coarsenLegEmb (Sum.inr 0) from rfl))) ▸ hl'⟩
          | ⟨Sum.inr 1, h⟩ => x' ⟨Sum.inr 1, by
              rw [coarsen_boundary_coOccur hCo, Finset.mem_map] at h
              rcases h with ⟨l', hl', hEq⟩
              exact (coarsenLegEmb_injective (hEq.trans (show (Sum.inr 1 : Fig8Leg 3 4) = coarsenLegEmb (Sum.inr 1) from rfl))) ▸ hl'⟩
          | ⟨Sum.inr 2, h⟩ => False.elim (by
              rw [coarsen_boundary_coOccur hCo, Finset.mem_map] at h
              rcases h with ⟨l', _, hEq⟩
              rcases l' with i | j; cases hEq; fin_cases j <;> simp [coarsenLegEmb] at hEq)
          | ⟨Sum.inr 3, h⟩ => x' ⟨Sum.inr 2, by
              rw [coarsen_boundary_coOccur hCo, Finset.mem_map] at h
              rcases h with ⟨l', hl', hEq⟩
              exact (coarsenLegEmb_injective (hEq.trans (show (Sum.inr 3 : Fig8Leg 3 4) = coarsenLegEmb (Sum.inr 2) from rfl))) ▸ hl'⟩
        have h1 := contractPair_at_boundary T₁ A₀ hCo xFull
        have h2 := contractPair_at_boundary T₂ A₀ hCo xFull
        have hxEq : (fun l' : ↥(boundaryLegs (figure8Inc 3 3) (A₀.image coarsenSite)) =>
            xFull ⟨coarsenLegEmb l'.val, by
              rw [coarsen_boundary_coOccur hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩) = x' := by
          funext ⟨l', _⟩; rcases l' with i | j; rfl; fin_cases j <;> rfl
        rw [hxEq] at h1 h2
        rw [← h1, ← h2, hEqA₀]
      rcases hSw with hCoAll | ⟨hWMem, hCond⟩
      · exact hCoPair A (hCoAll A hAP) (hPrem A hAP)
      · rcases hCond A hAP hANe with ⟨hBA, hNotC⟩
        by_cases hbA : f8b ∈ A
        · exact hCoPair A ⟨fun _ => hbA, hBA⟩ (hPrem A hAP)
        · by_cases haA : f8a ∈ A
          · have hcNot : f8c ∉ A := hNotC haA hbA
            have hEqW : T₁ f8b = T₂ f8b :=
              singleton_tensor_eq_of_prem fig8_34_bdry_f8b (hPrem {f8b} hWMem)
            have hEqIns := appendSharedOuter haA hbA hcNot (hPrem A hAP) hEqW
            have hImgEq : (insert f8b A).image coarsenSite = A.image coarsenSite := by
              rw [Finset.image_insert]
              exact Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨f8a, haA, rfl⟩)
            have hCoIns : f8a ∈ insert f8b A ↔ f8b ∈ insert f8b A := by
              simp [haA]
            have hRes := hCoPair (insert f8b A) hCoIns hEqIns
            funext x
            exact evalSubTNK_eq_of_eq_sets (figure8Inc 3 3) (contractUW T₁) (contractUW T₂)
              hImgEq.symm (congrArg (boundaryLegs (figure8Inc 3 3)) hImgEq.symm) hRes x
          · exact hCoPair A ⟨fun h => absurd h haA, fun h => absurd h hbA⟩ (hPrem A hAP)
    · rw [hnTensorK_empty_ne_iff] at hSep ⊢
      rw [← evalFullTNK_contractUW T₁, ← evalFullTNK_contractUW T₂]
      exact hSep
  · -- `←`: split `u'` into `(u = f8a, w = f8b)` via `splitUW`.
    rintro ⟨Dom', _, _, hCard', T₁', T₂', hPrem', hSep'⟩
    let Dom : Fig8Leg 3 4 → Type := fun l => Dom' (liftLeg34 l)
    refine ⟨Dom, fun _ => inferInstance, fun _ => inferInstance,
      fun l => hCard' (liftLeg34 l), splitUW T₁', splitUW T₂', ?_, ?_⟩
    · intro A hAP
      have hCoSplit : ∀ (hCo : f8a ∈ A ↔ f8b ∈ A), A ≠ {f8b} →
          evalSubTNK (figure8Inc 3 4) (splitUW T₁') A (boundaryLegs (figure8Inc 3 4) A) =
            evalSubTNK (figure8Inc 3 4) (splitUW T₂') A (boundaryLegs (figure8Inc 3 4) A) := by
        intro hCo hANe
        funext x
        have hMemC : A.image coarsenSite ∈ coarsenWedge P :=
          Finset.mem_image.mpr ⟨A, Finset.mem_erase.mpr ⟨hANe, hAP⟩, rfl⟩
        rw [contractPair_at_boundary (splitUW T₁') A hCo x,
            contractPair_at_boundary (splitUW T₂') A hCo x,
            contractUW_splitUW T₁', contractUW_splitUW T₂',
            evalSubTNK_domEquiv (figure8Inc 3 3) liftDomEquiv T₁',
            evalSubTNK_domEquiv (figure8Inc 3 3) liftDomEquiv T₂',
            hPrem' _ hMemC]
      rcases hSw with hCoAll | ⟨_, hCond⟩
      · have hANe : A ≠ {f8b} := fun h => by
          have := (hCoAll A hAP).mpr (by rw [h]; simp)
          rw [h] at this; exact absurd this (by decide)
        exact hCoSplit (hCoAll A hAP) hANe
      · by_cases hAEq : A = {f8b}
        · subst hAEq
          have hSplitW : splitUW T₁' f8b = splitUW T₂' f8b := rfl
          funext x; unfold evalSubTNK
          apply Finset.sum_congr rfl; intro w _
          apply Finset.prod_congr rfl; intro e _
          have he : e = ⟨f8b, Finset.mem_singleton_self f8b⟩ := Subtype.ext (Finset.mem_singleton.mp e.2)
          rw [he, hSplitW]
        · rcases hCond A hAP hAEq with ⟨hBA, hNotC⟩
          by_cases hbA : f8b ∈ A
          · exact hCoSplit ⟨fun _ => hbA, hBA⟩ hAEq
          · by_cases haA : f8a ∈ A
            · have hcNot : f8c ∉ A := hNotC haA hbA
              have hMemC : A.image coarsenSite ∈ coarsenWedge P :=
                Finset.mem_image.mpr ⟨A, Finset.mem_erase.mpr ⟨hAEq, hAP⟩, rfl⟩
              funext x
              rcases insertIdentity_renameOpen T₁' A haA hbA hcNot x with ⟨x', h1, hAll⟩
              rw [h1, hAll T₂', hPrem' _ hMemC]
            · exact hCoSplit ⟨fun h => absurd h haA, fun h => absurd h hbA⟩ hAEq
    · rw [hnTensorK_empty_ne_iff] at hSep' ⊢
      rw [evalFullTNK_contractUW (splitUW T₁'), evalFullTNK_contractUW (splitUW T₂'),
          contractUW_splitUW T₁', contractUW_splitUW T₂']
      unfold evalFullTNK
      have hEmpEq : (fun l : ↥(∅ : Finset (Fig8Leg 3 3)) =>
          liftDomEquiv l.val (emptyLegAssign (Dom := fun l' => Dom' (liftLeg34 (coarsenLegEmb l'))) l)) = emptyLegAssign :=
        funext fun l => absurd l.2 (Finset.notMem_empty _)
      rw [evalSubTNK_domEquiv (figure8Inc 3 3) liftDomEquiv T₁',
          evalSubTNK_domEquiv (figure8Inc 3 3) liftDomEquiv T₂', hEmpEq]
      exact hSep'

private lemma not_hyperTNEntailsK_iff_exists_twinLE {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (P : Finset (Finset E)) :
    ¬ HyperTNEntailsK K inc (exactPremSet inc P) ↔ ∃ d : ℕ, TwinLE K inc P d := by
  constructor
  · intro hNot
    rw [hyperTNEntailsK_exactPremSet_iff] at hNot
    push Not at hNot
    rcases hNot with ⟨Dom, instFin, instDec, T₁, T₂, hPrem, hSep⟩
    refine ⟨Finset.univ.sup (fun l : L => Fintype.card (Dom l)),
      Dom, instFin, instDec, fun l => Finset.le_sup (f := fun l : L => Fintype.card (Dom l)) (Finset.mem_univ l),
      T₁, T₂, hPrem, hSep⟩
  · rintro ⟨_, hTw⟩
    exact hTw.not_hyperTNEntailsK

/-- **HEADLINE THEOREM 2B (`swallowableWedge_entailsK_iff`):**
Over **EVERY** field `K`, all-width tensor-network entailment for a swallowable family `P` on
`C₃ ∨ C₄` is equivalent to all-width entailment for its coarsening `coarsenWedge P` on `C₃ ∨ C₃`. -/
theorem swallowableWedge_entailsK_iff {K : Type} [Field K]
    {P : Finset (Finset (Fig8Site 3 4))} (hSw : SwallowableWedge P) :
    HyperTNEntailsK K (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) P) ↔
      HyperTNEntailsK K (figure8Inc 3 3) (exactPremSet (figure8Inc 3 3) (coarsenWedge P)) := by
  rw [← not_iff_not, not_hyperTNEntailsK_iff_exists_twinLE, not_hyperTNEntailsK_iff_exists_twinLE]
  exact exists_congr (fun d => swallowableWedge_twinLE_iff hSw d)

/-- **HEADLINE COROLLARY 2C (`swallowableWedge_cutoff_transfer`):**
Any dimension cutoff `d` for `coarsenWedge P` on `C₃ ∨ C₃` transfers identically to `P` on `C₃ ∨ C₄`. -/
theorem swallowableWedge_cutoff_transfer {K : Type} [Field K]
    {P : Finset (Finset (Fig8Site 3 4))} (hSw : SwallowableWedge P) {d : ℕ}
    (hCut : ¬ HyperTNEntailsK K (figure8Inc 3 3) (exactPremSet (figure8Inc 3 3) (coarsenWedge P)) ↔
      TwinLE K (figure8Inc 3 3) (coarsenWedge P) d) :
    ¬ HyperTNEntailsK K (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) P) ↔
      TwinLE K (figure8Inc 3 4) P d := by
  rw [swallowableWedge_entailsK_iff hSw, swallowableWedge_twinLE_iff hSw d]
  exact hCut

/-- Explicit site bijection `Fig8Site 3 3 ≃ Fin 5` identifying `figure8Inc 3 3` with `dtInc`
(`none ↦ 0, dtX ↦ 1, dtY ↦ 2, dtU ↦ 3, dtV ↦ 4`). -/
def fig8ToDtSite : Fig8Site 3 3 ≃ Fin 5 where
  toFun
    | none => 0
    | some (Sum.inl i) => if i.val = 1 then 1 else 2
    | some (Sum.inr j) => if j.val = 1 then 3 else 4
  invFun
    | 0 => none | 1 => dtX | 2 => dtY | 3 => dtU | 4 => dtV
  left_inv e := by
    rcases fig8Site33_exhaust e with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv e := by fin_cases e <;> rfl

/-- Explicit leg bijection `Fig8Leg 3 3 ≃ Fin 6` identifying `figure8Inc 3 3` with `dtInc`. -/
def fig8ToDtLeg : Fig8Leg 3 3 ≃ Fin 6 where
  toFun
    | Sum.inl 0 => 1 | Sum.inl 1 => 0 | Sum.inl 2 => 2
    | Sum.inr 0 => 4 | Sum.inr 1 => 3 | Sum.inr 2 => 5
  invFun
    | 0 => Sum.inl 1 | 1 => Sum.inl 0 | 2 => Sum.inl 2
    | 3 => Sum.inr 1 | 4 => Sum.inr 0 | 5 => Sum.inr 2
  left_inv l := by rcases l with i | i <;> fin_cases i <;> rfl
  right_inv l := by fin_cases l <;> rfl

/-- **Double-Triangle Graph Isomorphism (`figure8_33_iso_dtInc`):**
`figure8Inc 3 3` and `dtInc` are isomorphic hypergraphs, transporting `TwinLE` identically
at every wire dimension `d` over every field `K`. -/
theorem figure8_33_iso_dtInc {K : Type} [Field K] (P : Finset (Finset (Fig8Site 3 3))) (d : ℕ) :
    (∀ e : Fig8Site 3 3, (figure8Inc 3 3 e).map fig8ToDtLeg.toEmbedding = dtInc (fig8ToDtSite e)) ∧
    (TwinLE K (figure8Inc 3 3) P d ↔
      TwinLE K dtInc (P.image (fun A => A.map fig8ToDtSite.toEmbedding)) d) := by
  have hInc : ∀ e : Fig8Site 3 3,
      (figure8Inc 3 3 e).map fig8ToDtLeg.toEmbedding = dtInc (fig8ToDtSite e) := fun e => by
    rcases fig8Site33_exhaust e with rfl | rfl | rfl | rfl | rfl <;> decide
  have hIncSymm : ∀ e : Fin 5,
      (dtInc e).map fig8ToDtLeg.symm.toEmbedding = figure8Inc 3 3 (fig8ToDtSite.symm e) := fun e => by
    fin_cases e <;> decide
  refine ⟨hInc, ⟨twinLE_of_graphIso fig8ToDtSite fig8ToDtLeg hInc rfl, ?_⟩⟩
  apply twinLE_of_graphIso fig8ToDtSite.symm fig8ToDtLeg.symm hIncSymm
  ext A; simp only [Finset.mem_image]
  constructor
  · intro hA
    refine ⟨A.map fig8ToDtSite.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
    ext e; simp
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    convert hB using 1; ext e; simp

end SwallowableWedgeCoarsening

/-! ==========================================================================
## Part 4 — Sharp Non-Rectangular 6-Premise Witness on `C₃ ∨ C₄` (`2 ≠ 8`)
========================================================================== -/

section NonrectSixWitness

/-- The sharp non-rectangular 6-premise family on `C₃ ∨ C₄` from `17b-mixed-and-wedge.md`
and `17b-nonrectangular-wedge.py`: `xy, hxy, hxuw, hxu, hyv, w`. -/
def nonrectSixPrem : Finset (Finset (Fig8Site 3 4)) :=
  { {f8x, f8y}, {none, f8x, f8y}, {none, f8x, f8a, f8b},
    {none, f8x, f8a}, {none, f8y, f8c}, {f8b} }

/-- Coarsened 4-premise double-triangle family `{x,y}, {h,x,y}, {h,x,u'}, {h,y,v}`
(masks `6, 7, 11, 21` on `dtInc`). -/
def dtSixCoarsened : Finset (Finset (Fig8Site 3 3)) :=
  { {dtX, dtY}, {none, dtX, dtY}, {none, dtX, dtU}, {none, dtY, dtV} }

private lemma fig8_34_adj (a b : Fig8Site 3 4) (l : Fig8Leg 3 4)
    (ha : l ∈ figure8Inc 3 4 a) (hb : l ∈ figure8Inc 3 4 b)
    {A : Finset (Fig8Site 3 4)} (haA : a ∈ A) (hbA : b ∈ A) :
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ (figure8Inc 3 4 u ∩ figure8Inc 3 4 v).Nonempty) a b :=
  .single ⟨haA, hbA, ⟨l, Finset.mem_inter.mpr ⟨ha, hb⟩⟩⟩

/-- **Structural Properties of `nonrectSixPrem` (`nonrectSixPrem_properties`):**
1. Every scope in `nonrectSixPrem` is connected on `C₃ ∨ C₄`.
2. Non-rectangularity: `{h,x,u,w}` and `{h,y,v}` are both present, neither recombination
   (`{h,x,v}` nor `{h,y,u,w}`) is present, no scope closes the right lobe `{h,u,w,v}`,
   and the two proper cross-lobe scopes share no omitted site on either lobe.
3. `nonrectSixPrem` is swallowable (`SwallowableWedge nonrectSixPrem`) and coarsens to
   `dtSixCoarsened` (corresponding under `fig8ToDtSite` to `dtPrem_6_7_11_21`!). -/
theorem nonrectSixPrem_properties :
    (∀ A ∈ nonrectSixPrem, IsFactorConn (figure8Inc 3 4) A) ∧
    ({none, f8x, f8a, f8b} ∈ nonrectSixPrem ∧ {none, f8y, f8c} ∈ nonrectSixPrem ∧
     ({none, f8x, f8c} : Finset (Fig8Site 3 4)) ∉ nonrectSixPrem ∧
     ({none, f8y, f8a, f8b} : Finset (Fig8Site 3 4)) ∉ nonrectSixPrem ∧
     (∀ A ∈ nonrectSixPrem, ¬ fig8Lobe2 3 4 ⊆ A) ∧
     (∀ e ∈ fig8Lobe1 3 4, e ∈ ({none, f8x, f8a, f8b} : Finset (Fig8Site 3 4)) ∨ e ∈ ({none, f8y, f8c} : Finset (Fig8Site 3 4))) ∧
     (∀ e ∈ fig8Lobe2 3 4, e ∈ ({none, f8x, f8a, f8b} : Finset (Fig8Site 3 4)) ∨ e ∈ ({none, f8y, f8c} : Finset (Fig8Site 3 4)))) ∧
    SwallowableWedge nonrectSixPrem ∧
    coarsenWedge nonrectSixPrem = dtSixCoarsened ∧
    (dtSixCoarsened.image (fun A => A.map fig8ToDtSite.toEmbedding) =
      {{1, 2}, {0, 1, 2}, {0, 1, 3}, {0, 2, 4}}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    simp only [nonrectSixPrem, Finset.mem_insert, Finset.mem_singleton] at hA
    have hConnOf : ∀ (S : Finset (Fig8Site 3 4)) (r : Fig8Site 3 4), r ∈ S →
        (∀ u ∈ S, Relation.ReflTransGen
          (fun a b => a ∈ S ∧ b ∈ S ∧ (figure8Inc 3 4 a ∩ figure8Inc 3 4 b).Nonempty) r u) →
        IsFactorConn (figure8Inc 3 4) S := by
      intro S r hr hFrom
      have hSymm : ∀ {a b}, Relation.ReflTransGen
          (fun u v => u ∈ S ∧ v ∈ S ∧ (figure8Inc 3 4 u ∩ figure8Inc 3 4 v).Nonempty) a b →
          Relation.ReflTransGen
          (fun u v => u ∈ S ∧ v ∈ S ∧ (figure8Inc 3 4 u ∩ figure8Inc 3 4 v).Nonempty) b a := by
        intro a b hp
        induction hp with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨hu, hv, l, hl⟩
          exact .head ⟨hv, hu, l, by rw [Finset.inter_comm]; exact hl⟩ ih
      exact ⟨⟨r, hr⟩, fun u hu v hv => (hSymm (hFrom u hu)).trans (hFrom v hv)⟩
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · apply hConnOf _ f8x (by decide); intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact .refl
      · exact fig8_34_adj f8x f8y (Sum.inl 2) (by decide) (by decide) (by decide) (by decide)
    · apply hConnOf _ none (by decide); intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact .refl
      · exact fig8_34_adj none f8x (Sum.inl 1) (by decide) (by decide) (by decide) (by decide)
      · exact fig8_34_adj none f8y (Sum.inl 0) (by decide) (by decide) (by decide) (by decide)
    · apply hConnOf _ none (by decide); intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact .refl
      · exact fig8_34_adj none f8x (Sum.inl 1) (by decide) (by decide) (by decide) (by decide)
      · exact fig8_34_adj none f8a (Sum.inr 1) (by decide) (by decide) (by decide) (by decide)
      · exact (fig8_34_adj none f8a (Sum.inr 1) (by decide) (by decide) (by decide) (by decide)).trans
          (fig8_34_adj f8a f8b (Sum.inr 2) (by decide) (by decide) (by decide) (by decide))
    · apply hConnOf _ none (by decide); intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact .refl
      · exact fig8_34_adj none f8x (Sum.inl 1) (by decide) (by decide) (by decide) (by decide)
      · exact fig8_34_adj none f8a (Sum.inr 1) (by decide) (by decide) (by decide) (by decide)
    · apply hConnOf _ none (by decide); intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact .refl
      · exact fig8_34_adj none f8y (Sum.inl 0) (by decide) (by decide) (by decide) (by decide)
      · exact fig8_34_adj none f8c (Sum.inr 0) (by decide) (by decide) (by decide) (by decide)
    · apply hConnOf _ f8b (by decide); intro u hu
      rcases Finset.mem_singleton.mp hu with rfl; exact .refl
  · exact ⟨by decide, by decide, by decide, by decide,
      fun A hA => by
        simp only [nonrectSixPrem, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
      by decide, by decide⟩
  · right
    refine ⟨by decide, fun A hA hNe => ?_⟩
    simp only [nonrectSixPrem, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ hnb => absurd (by decide) hnb⟩
    · exact ⟨fun h => absurd h (by decide), fun _ _ => by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact absurd rfl hNe
  · decide
  · decide

/-- **Dimension-1 Entailment on the Coarsened Family (`dtSixCoarsened_entailsLE_one`):**
Over **EVERY** field `K` (arbitrary characteristic!), the 4-premise coarsened family
`dtSixCoarsened` (`{6, 7, 11, 21}`) entails at wire dimension `d = 1` via the zero-safe
four-mask incidence identity `s₇ · F = s₁₁ · s₂₁ · s₆` (`χ_full = χ_11 + χ_21 - χ_7 + χ_6`). -/
theorem dtSixCoarsened_entailsLE_one {K : Type} [Field K] :
    ¬ TwinLE K (figure8Inc 3 3) dtSixCoarsened 1 := by
  rintro ⟨Dom, _, _, hLe1, T₁, T₂, hPrem, hSep⟩
  by_cases hAllPos : ∀ l : Fig8Leg 3 3, 0 < Fintype.card (Dom l)
  · have instU : ∀ l : Fig8Leg 3 3, Unique (Dom l) := fun l =>
      (Fintype.card_eq_one_iff_nonempty_unique.mp (le_antisymm (hLe1 l) (hAllPos l))).some
    let eDom : ∀ l : Fig8Leg 3 3, PUnit ≃ Dom l := fun l =>
      { toFun := fun _ => (instU l).default, invFun := fun _ => PUnit.unit,
        left_inv := fun _ => rfl, right_inv := fun x => ((instU l).uniq x).symm }
    let p (e : Fig8Site 3 3) : K := T₁ e (fun l => eDom l.val PUnit.unit)
    let q (e : Fig8Site 3 3) : K := T₂ e (fun l => eDom l.val PUnit.unit)
    have hProdEq : ∀ A ∈ dtSixCoarsened, (∏ e ∈ A, p e) = (∏ e ∈ A, q e) := by
      intro A hA
      have h1 := congrFun (hPrem A hA) (fun l => eDom l.val PUnit.unit)
      have hL := evalSubTNK_domEquiv (figure8Inc 3 3) eDom T₁ A (boundaryLegs (figure8Inc 3 3) A) (fun _ => PUnit.unit)
      have hR := evalSubTNK_domEquiv (figure8Inc 3 3) eDom T₂ A (boundaryLegs (figure8Inc 3 3) A) (fun _ => PUnit.unit)
      rw [evalSubTNK_dim1] at hL hR
      exact hL.trans (h1.trans hR.symm)
    have h6 : p dtX * p dtY = q dtX * q dtY := by
      have := hProdEq {dtX, dtY} (by decide)
      simpa [Finset.prod_pair (by decide : dtX ≠ dtY)] using this
    have h7 : p none * p dtX * p dtY = q none * q dtX * q dtY := by
      have := hProdEq {none, dtX, dtY} (by decide)
      have hExp : ∀ f : Fig8Site 3 3 → K,
          (∏ e ∈ ({none, dtX, dtY} : Finset (Fig8Site 3 3)), f e) = f none * f dtX * f dtY := fun f => by
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
      rwa [hExp p, hExp q] at this
    have h11 : p none * p dtX * p dtU = q none * q dtX * q dtU := by
      have := hProdEq {none, dtX, dtU} (by decide)
      have hExp : ∀ f : Fig8Site 3 3 → K,
          (∏ e ∈ ({none, dtX, dtU} : Finset (Fig8Site 3 3)), f e) = f none * f dtX * f dtU := fun f => by
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
      rwa [hExp p, hExp q] at this
    have h21 : p none * p dtY * p dtV = q none * q dtY * q dtV := by
      have := hProdEq {none, dtY, dtV} (by decide)
      have hExp : ∀ f : Fig8Site 3 3 → K,
          (∏ e ∈ ({none, dtY, dtV} : Finset (Fig8Site 3 3)), f e) = f none * f dtY * f dtV := fun f => by
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
      rwa [hExp p, hExp q] at this
    have hUniv : (Finset.univ : Finset (Fig8Site 3 3)) = {none, dtX, dtY, dtU, dtV} := by decide
    have hFullExp : ∀ f : Fig8Site 3 3 → K,
        (∏ e : Fig8Site 3 3, f e) = f none * f dtX * f dtY * f dtU * f dtV := fun f => by
      rw [hUniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
    have hFullEq : (∏ e : Fig8Site 3 3, p e) = (∏ e : Fig8Site 3 3, q e) := by
      rw [hFullExp p, hFullExp q]
      by_cases hs7 : p none * p dtX * p dtY = 0
      · have hs7' : q none * q dtX * q dtY = 0 := h7.symm.trans hs7
        calc p none * p dtX * p dtY * p dtU * p dtV
            = (p none * p dtX * p dtY) * (p dtU * p dtV) := by ring
          _ = 0 := by rw [hs7, zero_mul]
          _ = (q none * q dtX * q dtY) * (q dtU * q dtV) := by rw [hs7', zero_mul]
          _ = q none * q dtX * q dtY * q dtU * q dtV := by ring
      · apply mul_left_cancel₀ hs7
        calc (p none * p dtX * p dtY) * (p none * p dtX * p dtY * p dtU * p dtV)
            = (p none * p dtX * p dtU) * (p none * p dtY * p dtV) * (p dtX * p dtY) := by ring
          _ = (q none * q dtX * q dtU) * (q none * q dtY * q dtV) * (q dtX * q dtY) := by rw [h11, h21, h6]
          _ = (q none * q dtX * q dtY) * (q none * q dtX * q dtY * q dtU * q dtV) := by ring
          _ = (p none * p dtX * p dtY) * (q none * q dtX * q dtY * q dtU * q dtV) := by rw [h7]
    apply hSep; funext x
    have hx : x = fun (l : ↥(∅ : Finset (Fig8Leg 3 3))) => eDom l.val PUnit.unit :=
      funext fun l => absurd l.2 (Finset.notMem_empty _)
    rw [hx]
    have hL := evalSubTNK_domEquiv (figure8Inc 3 3) eDom T₁ Finset.univ ∅ (fun _ => PUnit.unit)
    have hR := evalSubTNK_domEquiv (figure8Inc 3 3) eDom T₂ Finset.univ ∅ (fun _ => PUnit.unit)
    rw [evalSubTNK_dim1] at hL hR
    exact hL.symm.trans (hFullEq.trans hR)
  · push Not at hAllPos
    rcases hAllPos with ⟨l₀, hl₀⟩
    have hEmp : IsEmpty (Dom l₀) := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hl₀)
    have hEmptyW : IsEmpty (LegAssign Dom ((Finset.univ : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ ∅)) :=
      ⟨fun w => hEmp.false (w ⟨l₀, by
        have hMem : l₀ ∈ (Finset.univ : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) := by
          rcases l₀ with i | i <;> fin_cases i <;> decide
        exact Finset.mem_sdiff.mpr ⟨hMem, Finset.notMem_empty _⟩⟩)⟩
    apply hSep; funext x
    unfold evalFullTNK evalSubTNK; rw [Fintype.sum_empty, Fintype.sum_empty]

/-- **Sharp Lower Bound on `C₃ ∨ C₄` (`nonrectSix_entailsLE_one`):**
Over **EVERY** field `K`, `nonrectSixPrem` entails at wire dimension `d = 1` (via coarsening
reduction to `dtSixCoarsened`). -/
theorem nonrectSix_entailsLE_one {K : Type} [Field K] :
    ¬ TwinLE K (figure8Inc 3 4) nonrectSixPrem 1 := by
  have hSw := nonrectSixPrem_properties.2.2.1
  have hCoars := nonrectSixPrem_properties.2.2.2.1
  rw [swallowableWedge_twinLE_iff hSw 1, hCoars]
  exact dtSixCoarsened_entailsLE_one

private instance instFintypeSumElimR17 {α β : Type} (D₁ : α → Type) (D₂ : β → Type)
    [∀ a, Fintype (D₁ a)] [∀ b, Fintype (D₂ b)] : ∀ l : α ⊕ β, Fintype (Sum.elim D₁ D₂ l)
  | Sum.inl a => inferInstanceAs (Fintype (D₁ a))
  | Sum.inr b => inferInstanceAs (Fintype (D₂ b))

private instance instDecidableEqSumElimR17 {α β : Type} (D₁ : α → Type) (D₂ : β → Type)
    [∀ a, DecidableEq (D₁ a)] [∀ b, DecidableEq (D₂ b)] : ∀ l : α ⊕ β, DecidableEq (Sum.elim D₁ D₂ l)
  | Sum.inl a => inferInstanceAs (DecidableEq (D₁ a))
  | Sum.inr b => inferInstanceAs (DecidableEq (D₂ b))

/-- Dimension-2 domain on `C₃ ∨ C₃`: `Fin 2` on left-lobe wires, `PUnit` on right-lobe wires. -/
abbrev dtSixDom : Fig8Leg 3 3 → Type :=
  Sum.elim (fun _ : Fin 3 => Fin 2) (fun _ : Fin 3 => PUnit)

/-- Diagonal entries for the left triangle `(h, x, y)` in worlds `false` and `true`
(from `17b-nonrectangular-wedge.py`). -/
def dtSixDiag (K : Type) [Field K] (w : Bool) (v : Fin 3) (i : Fin 2) : K :=
  match w, v, i with
  | false, 0, 0 => 3 | false, 0, 1 => -1
  | false, 1, 0 => 1 | false, 1, 1 => 1
  | false, 2, 0 => 1 | false, 2, 1 => 1
  | true,  0, 0 => (3 : K) / 2 | true, 0, 1 => (1 : K) / 2
  | true,  1, 0 => 2 | true, 1, 1 => -2
  | true,  2, 0 => (1 : K) / 2 | true, 2, 1 => -(1 : K) / 2

/-- Explicit rational dimension-2 tensors on `C₃ ∨ C₃` (`dtSixCoarsened`), placing `v = 4` in
world `true` and diagonal `(3,-1),(1,1),(1,1)` vs `(3/2,1/2),(2,-2),(1/2,-1/2)` on the left lobe. -/
def dtSixT (K : Type) [Field K] (w : Bool) :
    ∀ e : Fig8Site 3 3, HNTensorK K dtSixDom (figure8Inc 3 3 e) := fun e x =>
  match e with
  | none =>
    let i0 : Fin 2 := x ⟨Sum.inl 0, by decide⟩
    let i1 : Fin 2 := x ⟨Sum.inl 1, by decide⟩
    if i0 = i1 then dtSixDiag K w 0 i0 else 0
  | some (Sum.inl i) =>
    if h1 : i.val = 1 then
      let a : Fin 2 := x ⟨Sum.inl 1, by have hi : i = ⟨1, by decide⟩ := Subtype.ext h1; rw [hi]; decide⟩
      let b : Fin 2 := x ⟨Sum.inl 2, by have hi : i = ⟨1, by decide⟩ := Subtype.ext h1; rw [hi]; decide⟩
      if a = b then dtSixDiag K w 1 a else 0
    else
      have hi2 : i = ⟨2, by decide⟩ := Subtype.ext (by
        rcases i with ⟨⟨v, hvlt⟩, hv0⟩; exact Fin.ext (by dsimp only; have : v ≠ 1 := fun h => h1 (Fin.ext h); have : v ≠ 0 := fun h => hv0 (Fin.ext h); omega))
      let a : Fin 2 := x ⟨Sum.inl 2, by rw [hi2]; decide⟩
      let b : Fin 2 := x ⟨Sum.inl 0, by rw [hi2]; decide⟩
      if a = b then dtSixDiag K w 2 a else 0
  | some (Sum.inr j) =>
    if j.val = 2 then (if w then 4 else 1) else 1

/-- **Coarsened Dimension-2 Witness (`dtSixCoarsened_twinLE_two`):**
Over any field `K` with `(2 : K) ≠ 0`, `dtSixT K false` and `dtSixT K true` match all 4 premises
of `dtSixCoarsened` with zero residual and achieve exact full targets `2` and `8`. -/
theorem dtSixCoarsened_twinLE_two {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ A ∈ dtSixCoarsened,
      evalSubTNK (figure8Inc 3 3) (dtSixT K false) A (boundaryLegs (figure8Inc 3 3) A) =
        evalSubTNK (figure8Inc 3 3) (dtSixT K true) A (boundaryLegs (figure8Inc 3 3) A)) ∧
    evalFullTNK (figure8Inc 3 3) (dtSixT K false) ∅ emptyLegAssign = 2 ∧
    evalFullTNK (figure8Inc 3 3) (dtSixT K true) ∅ emptyLegAssign = 8 := by
  have hL0n : (Sum.inl 0 : Fig8Leg 3 3) ∈ figure8Inc 3 3 none := by decide
  have hL1n : (Sum.inl 1 : Fig8Leg 3 3) ∈ figure8Inc 3 3 none := by decide
  have hL1x : (Sum.inl 1 : Fig8Leg 3 3) ∈ figure8Inc 3 3 dtX := by decide
  have hL2x : (Sum.inl 2 : Fig8Leg 3 3) ∈ figure8Inc 3 3 dtX := by decide
  have hL2y : (Sum.inl 2 : Fig8Leg 3 3) ∈ figure8Inc 3 3 dtY := by decide
  have hL0y : (Sum.inl 0 : Fig8Leg 3 3) ∈ figure8Inc 3 3 dtY := by decide
  have hEvalH : ∀ (w : Bool) (f : LegAssign dtSixDom (figure8Inc 3 3 none)),
      dtSixT K w none f =
        let a : Fin 2 := f ⟨Sum.inl 0, hL0n⟩
        let b : Fin 2 := f ⟨Sum.inl 1, hL1n⟩
        if a = b then dtSixDiag K w 0 a else 0 := fun _ _ => rfl
  have hEvalX : ∀ (w : Bool) (f : LegAssign dtSixDom (figure8Inc 3 3 dtX)),
      dtSixT K w dtX f =
        let a : Fin 2 := f ⟨Sum.inl 1, hL1x⟩
        let b : Fin 2 := f ⟨Sum.inl 2, hL2x⟩
        if a = b then dtSixDiag K w 1 a else 0 := fun _ _ => rfl
  have hEvalY : ∀ (w : Bool) (f : LegAssign dtSixDom (figure8Inc 3 3 dtY)),
      dtSixT K w dtY f =
        let a : Fin 2 := f ⟨Sum.inl 2, hL2y⟩
        let b : Fin 2 := f ⟨Sum.inl 0, hL0y⟩
        if a = b then dtSixDiag K w 2 a else 0 := fun w f => by
    dsimp only [dtSixT, dtY]
    simp only [show ¬ ((2 : Fin 3) = 1) by decide, ↓reduceDIte]
  have hEvalU : ∀ (w : Bool) (f : LegAssign dtSixDom (figure8Inc 3 3 dtU)),
      dtSixT K w dtU f = 1 := fun w f => by
    dsimp only [dtSixT, dtU]; simp only [show ¬ ((1 : Fin 3) = 2) by decide, ↓reduceIte]
  have hEvalV : ∀ (w : Bool) (f : LegAssign dtSixDom (figure8Inc 3 3 dtV)),
      dtSixT K w dtV f = if w then 4 else 1 := fun w f => by
    dsimp only [dtSixT, dtV]; simp only [↓reduceIte]
  -- Evaluate the 2-site scope `{dtX, dtY}`: internal leg is `{Sum.inl 2}`, boundary is `{Sum.inl 0, Sum.inl 1}`.
  have hP1 : evalSubTNK (figure8Inc 3 3) (dtSixT K false) {dtX, dtY} (boundaryLegs (figure8Inc 3 3) {dtX, dtY}) =
      evalSubTNK (figure8Inc 3 3) (dtSixT K true) {dtX, dtY} (boundaryLegs (figure8Inc 3 3) {dtX, dtY}) := by
    have hO : boundaryLegs (figure8Inc 3 3) {dtX, dtY} = {Sum.inl 0, Sum.inl 1} := by decide
    have hW : ({dtX, dtY} : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ {Sum.inl 0, Sum.inl 1} = {Sum.inl 2} := by decide
    funext x
    rw [evalSubTNK_congr_set (figure8Inc 3 3) (dtSixT K false) rfl hO x,
        evalSubTNK_congr_set (figure8Inc 3 3) (dtSixT K true) rfl hO x]
    set y := castLeg hO x
    let y0 : Fin 2 := y ⟨Sum.inl 0, by decide⟩
    let y1 : Fin 2 := y ⟨Sum.inl 1, by decide⟩
    have hCalc : ∀ w : Bool, evalSubTNK (figure8Inc 3 3) (dtSixT K w) {dtX, dtY} {Sum.inl 0, Sum.inl 1} y =
        ∑ k : Fin 2,
          (if y1 = k then dtSixDiag K w 1 y1 else 0) *
          (if k = y0 then dtSixDiag K w 2 k else 0) := by
      intro w
      let eW : Fin 2 ≃ LegAssign dtSixDom (({dtX, dtY} : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ {Sum.inl 0, Sum.inl 1}) :=
        { toFun := fun k ⟨l, hl⟩ =>
            match l with
            | Sum.inl 2 => k
            | Sum.inl 0 | Sum.inl 1 | Sum.inr _ => False.elim (by rw [hW] at hl; simp at hl)
          invFun := fun f => f ⟨Sum.inl 2, by rw [hW]; decide⟩
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun ⟨l, hl⟩ => by
            rcases l with i | j
            · fin_cases i
              · rw [hW] at hl; simp at hl
              · rw [hW] at hl; simp at hl
              · rfl
            · rw [hW] at hl; simp at hl }
      let eF : Bool ≃ ↥({dtX, dtY} : Finset (Fig8Site 3 3)) :=
        { toFun := fun | false => ⟨dtX, by decide⟩ | true => ⟨dtY, by decide⟩
          invFun := fun e => decide (e.val = dtY)
          left_inv := fun b => by cases b <;> decide
          right_inv := fun ⟨e, he⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Subtype.ext (by simp only [show dtX ≠ dtY by decide, decide_false])
            · exact Subtype.ext (by simp only [decide_true]) }
      unfold evalSubTNK
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro k _
      rw [← Equiv.prod_comp eF, Fintype.prod_bool, mul_comm]
      dsimp only [eF, Equiv.coe_fn_mk]
      have h0 : (Sum.inl 0 : Fig8Leg 3 3) ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fig8Leg 3 3)) := by decide
      have h1 : (Sum.inl 1 : Fig8Leg 3 3) ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fig8Leg 3 3)) := by decide
      have h2n : (Sum.inl 2 : Fig8Leg 3 3) ∉ ({Sum.inl 0, Sum.inl 1} : Finset (Fig8Leg 3 3)) := by decide
      rw [hEvalX, hEvalY]
      simp only [h0, h1, h2n, ↓reduceDIte]
      rfl
    rw [hCalc false, hCalc true, Fin.sum_univ_two, Fin.sum_univ_two]
    generalize y0 = a
    generalize y1 = b
    fin_cases a <;> fin_cases b <;> simp [dtSixDiag] <;> field_simp [h2]
  -- Evaluate `{none, dtX, dtY}`: internal legs `{Sum.inl 0, Sum.inl 1, Sum.inl 2}`, boundary `{Sum.inr 0, Sum.inr 1}`.
  have hP2 : evalSubTNK (figure8Inc 3 3) (dtSixT K false) {none, dtX, dtY} (boundaryLegs (figure8Inc 3 3) {none, dtX, dtY}) =
      evalSubTNK (figure8Inc 3 3) (dtSixT K true) {none, dtX, dtY} (boundaryLegs (figure8Inc 3 3) {none, dtX, dtY}) := by
    have hO : boundaryLegs (figure8Inc 3 3) {none, dtX, dtY} = {Sum.inr 0, Sum.inr 1} := by decide
    have hW : ({none, dtX, dtY} : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ {Sum.inr 0, Sum.inr 1} =
        {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by decide
    funext x
    rw [evalSubTNK_congr_set (figure8Inc 3 3) (dtSixT K false) rfl hO x,
        evalSubTNK_congr_set (figure8Inc 3 3) (dtSixT K true) rfl hO x]
    set y := castLeg hO x
    have hCalc : ∀ w : Bool, evalSubTNK (figure8Inc 3 3) (dtSixT K w) {none, dtX, dtY} {Sum.inr 0, Sum.inr 1} y =
        ∑ k : Fin 2, dtSixDiag K w 0 k * dtSixDiag K w 1 k * dtSixDiag K w 2 k := by
      intro w
      let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign dtSixDom (({none, dtX, dtY} : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ {Sum.inr 0, Sum.inr 1}) :=
        { toFun := fun ⟨k0, k1, k2⟩ ⟨l, hl⟩ =>
            match l with
            | Sum.inl 0 => k0 | Sum.inl 1 => k1 | Sum.inl 2 => k2
            | Sum.inr _ => False.elim (by rw [hW] at hl; simp at hl)
          invFun := fun f => (f ⟨Sum.inl 0, by rw [hW]; decide⟩, f ⟨Sum.inl 1, by rw [hW]; decide⟩, f ⟨Sum.inl 2, by rw [hW]; decide⟩)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun f => funext fun ⟨l, hl⟩ => by
            rcases l with i | j
            · fin_cases i <;> rfl
            · rw [hW] at hl; simp at hl }
      let eF : Fin 3 ≃ ↥({none, dtX, dtY} : Finset (Fig8Site 3 3)) :=
        { toFun := fun | 0 => ⟨none, by decide⟩ | 1 => ⟨dtX, by decide⟩ | 2 => ⟨dtY, by decide⟩
          invFun := fun e => if e.val = none then 0 else if e.val = dtX then 1 else 2
          left_inv := fun i => by fin_cases i <;> decide
          right_inv := fun ⟨e, he⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact Subtype.ext (by simp only [↓reduceIte])
            · exact Subtype.ext (by simp only [show dtX ≠ none by decide, ↓reduceIte])
            · exact Subtype.ext (by simp only [show dtY ≠ none by decide, show dtY ≠ dtX by decide, ↓reduceIte]) }
      unfold evalSubTNK
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro k0 _
      rw [Finset.sum_eq_single k0]
      · rw [Finset.sum_eq_single k0]
        · rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
          dsimp only [eF, Equiv.coe_fn_mk]
          rw [hEvalH, hEvalX, hEvalY]
          simp [eW]
        · intro k2 _ hne
          rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
          dsimp only [eF, Equiv.coe_fn_mk]
          rw [hEvalH, hEvalX, hEvalY]
          simp [eW, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k1 _ hne
        apply Finset.sum_eq_zero; intro k2 _
        rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
        dsimp only [eF, Equiv.coe_fn_mk]
        rw [hEvalH, hEvalX, hEvalY]
        simp [eW, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hCalc false, hCalc true, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [dtSixDiag]; field_simp [h2]; ring
  -- Evaluate `{none, dtX, dtU}`: internal legs `{Sum.inl 1, Sum.inr 1}`, boundary `{Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2}`.
  have hP3 : evalSubTNK (figure8Inc 3 3) (dtSixT K false) {none, dtX, dtU} (boundaryLegs (figure8Inc 3 3) {none, dtX, dtU}) =
      evalSubTNK (figure8Inc 3 3) (dtSixT K true) {none, dtX, dtU} (boundaryLegs (figure8Inc 3 3) {none, dtX, dtU}) := by
    have hO : boundaryLegs (figure8Inc 3 3) {none, dtX, dtU} = {Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2} := by decide
    have hW : ({none, dtX, dtU} : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ {Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2} =
        {Sum.inl 1, Sum.inr 1} := by decide
    funext x
    rw [evalSubTNK_congr_set (figure8Inc 3 3) (dtSixT K false) rfl hO x,
        evalSubTNK_congr_set (figure8Inc 3 3) (dtSixT K true) rfl hO x]
    set y := castLeg hO x
    let y0 : Fin 2 := y ⟨Sum.inl 0, by decide⟩
    let y2 : Fin 2 := y ⟨Sum.inl 2, by decide⟩
    have hCalc : ∀ w : Bool, evalSubTNK (figure8Inc 3 3) (dtSixT K w) {none, dtX, dtU} {Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2} y =
        ∑ k : Fin 2,
          (if y0 = k then dtSixDiag K w 0 y0 else 0) *
          (if k = y2 then dtSixDiag K w 1 k else 0) := by
      intro w
      let eW : Fin 2 ≃ LegAssign dtSixDom (({none, dtX, dtU} : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ {Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2}) :=
        { toFun := fun k ⟨l, hl⟩ =>
            match l with
            | Sum.inl 1 => k
            | Sum.inr 1 => PUnit.unit
            | Sum.inl 0 | Sum.inl 2 | Sum.inr 0 | Sum.inr 2 => False.elim (by rw [hW] at hl; simp at hl)
          invFun := fun f => f ⟨Sum.inl 1, by rw [hW]; decide⟩
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun ⟨l, hl⟩ => by
            rcases l with i | j
            · fin_cases i
              · rw [hW] at hl; simp at hl
              · rfl
              · rw [hW] at hl; simp at hl
            · fin_cases j
              · rw [hW] at hl; simp at hl
              · rfl
              · rw [hW] at hl; simp at hl }
      let eF : Fin 3 ≃ ↥({none, dtX, dtU} : Finset (Fig8Site 3 3)) :=
        { toFun := fun | 0 => ⟨none, by decide⟩ | 1 => ⟨dtX, by decide⟩ | 2 => ⟨dtU, by decide⟩
          invFun := fun e => if e.val = none then 0 else if e.val = dtX then 1 else 2
          left_inv := fun i => by fin_cases i <;> decide
          right_inv := fun ⟨e, he⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact Subtype.ext (by simp only [↓reduceIte])
            · exact Subtype.ext (by simp only [show dtX ≠ none by decide, ↓reduceIte])
            · exact Subtype.ext (by simp only [show dtU ≠ none by decide, show dtU ≠ dtX by decide, ↓reduceIte]) }
      unfold evalSubTNK
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro k _
      rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
      dsimp only [eF, Equiv.coe_fn_mk]
      have h0 : (Sum.inl 0 : Fig8Leg 3 3) ∈ ({Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2} : Finset (Fig8Leg 3 3)) := by decide
      have h2 : (Sum.inl 2 : Fig8Leg 3 3) ∈ ({Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2} : Finset (Fig8Leg 3 3)) := by decide
      have h1n : (Sum.inl 1 : Fig8Leg 3 3) ∉ ({Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2} : Finset (Fig8Leg 3 3)) := by decide
      rw [hEvalH, hEvalX, hEvalU, mul_one]
      simp only [h0, h2, h1n, ↓reduceDIte]
      rfl
    rw [hCalc false, hCalc true, Fin.sum_univ_two, Fin.sum_univ_two]
    generalize y0 = a
    generalize y2 = b
    fin_cases a <;> fin_cases b <;> simp [dtSixDiag] <;> field_simp [h2]
  -- Evaluate `{none, dtY, dtV}`: internal legs `{Sum.inl 0, Sum.inr 0}`, boundary `{Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2}`.
  have hP4 : evalSubTNK (figure8Inc 3 3) (dtSixT K false) {none, dtY, dtV} (boundaryLegs (figure8Inc 3 3) {none, dtY, dtV}) =
      evalSubTNK (figure8Inc 3 3) (dtSixT K true) {none, dtY, dtV} (boundaryLegs (figure8Inc 3 3) {none, dtY, dtV}) := by
    have hO : boundaryLegs (figure8Inc 3 3) {none, dtY, dtV} = {Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2} := by decide
    have hW : ({none, dtY, dtV} : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ {Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2} =
        {Sum.inl 0, Sum.inr 0} := by decide
    funext x
    rw [evalSubTNK_congr_set (figure8Inc 3 3) (dtSixT K false) rfl hO x,
        evalSubTNK_congr_set (figure8Inc 3 3) (dtSixT K true) rfl hO x]
    set y := castLeg hO x
    let y1 : Fin 2 := y ⟨Sum.inl 1, by decide⟩
    let y2 : Fin 2 := y ⟨Sum.inl 2, by decide⟩
    have hCalc : ∀ w : Bool, evalSubTNK (figure8Inc 3 3) (dtSixT K w) {none, dtY, dtV} {Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2} y =
        ∑ k : Fin 2,
          (if k = y1 then dtSixDiag K w 0 k else 0) *
          (if y2 = k then dtSixDiag K w 2 y2 else 0) *
          (if w then 4 else 1) := by
      intro w
      let eW : Fin 2 ≃ LegAssign dtSixDom (({none, dtY, dtV} : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ {Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2}) :=
        { toFun := fun k ⟨l, hl⟩ =>
            match l with
            | Sum.inl 0 => k
            | Sum.inr 0 => PUnit.unit
            | Sum.inl 1 | Sum.inl 2 | Sum.inr 1 | Sum.inr 2 => False.elim (by rw [hW] at hl; simp at hl)
          invFun := fun f => f ⟨Sum.inl 0, by rw [hW]; decide⟩
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun ⟨l, hl⟩ => by
            rcases l with i | j
            · fin_cases i
              · rfl
              · rw [hW] at hl; simp at hl
              · rw [hW] at hl; simp at hl
            · fin_cases j
              · rfl
              · rw [hW] at hl; simp at hl
              · rw [hW] at hl; simp at hl }
      let eF : Fin 3 ≃ ↥({none, dtY, dtV} : Finset (Fig8Site 3 3)) :=
        { toFun := fun | 0 => ⟨none, by decide⟩ | 1 => ⟨dtY, by decide⟩ | 2 => ⟨dtV, by decide⟩
          invFun := fun e => if e.val = none then 0 else if e.val = dtY then 1 else 2
          left_inv := fun i => by fin_cases i <;> decide
          right_inv := fun ⟨e, he⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact Subtype.ext (by simp only [↓reduceIte])
            · exact Subtype.ext (by simp only [show dtY ≠ none by decide, ↓reduceIte])
            · exact Subtype.ext (by simp only [show dtV ≠ none by decide, show dtV ≠ dtY by decide, ↓reduceIte]) }
      unfold evalSubTNK
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro k _
      rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
      dsimp only [eF, Equiv.coe_fn_mk]
      have h1 : (Sum.inl 1 : Fig8Leg 3 3) ∈ ({Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2} : Finset (Fig8Leg 3 3)) := by decide
      have h2 : (Sum.inl 2 : Fig8Leg 3 3) ∈ ({Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2} : Finset (Fig8Leg 3 3)) := by decide
      have h0n : (Sum.inl 0 : Fig8Leg 3 3) ∉ ({Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2} : Finset (Fig8Leg 3 3)) := by decide
      rw [hEvalH, hEvalY, hEvalV]
      simp only [h1, h2, h0n, ↓reduceDIte]
      rfl
    rw [hCalc false, hCalc true, Fin.sum_univ_two, Fin.sum_univ_two]
    generalize y1 = a
    generalize y2 = b
    fin_cases a <;> fin_cases b <;> simp [dtSixDiag] <;> field_simp [h2] <;> ring
  -- Full target evaluation on `C₃ ∨ C₃`: world `false` gives `2`, world `true` gives `8`.
  have hFull : ∀ w : Bool, evalFullTNK (figure8Inc 3 3) (dtSixT K w) ∅ emptyLegAssign =
      (∑ k : Fin 2, dtSixDiag K w 0 k * dtSixDiag K w 1 k * dtSixDiag K w 2 k) *
      (if w then 4 else 1) := by
    intro w
    let W := (Finset.univ : Finset (Fig8Site 3 3)).biUnion (figure8Inc 3 3) \ ∅
    have hWAll : W = Finset.univ := by decide
    let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign dtSixDom W :=
      { toFun := fun ⟨k0, k1, k2⟩ ⟨l, _⟩ =>
          match l with
          | Sum.inl 0 => k0 | Sum.inl 1 => k1 | Sum.inl 2 => k2
          | Sum.inr _ => PUnit.unit
        invFun := fun f => (f ⟨Sum.inl 0, by rw [hWAll]; simp⟩, f ⟨Sum.inl 1, by rw [hWAll]; simp⟩, f ⟨Sum.inl 2, by rw [hWAll]; simp⟩)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun _ => funext fun ⟨l, _⟩ => by
          rcases l with i | _; fin_cases i <;> rfl; rfl }
    let eF : Fin 5 ≃ ↥(Finset.univ : Finset (Fig8Site 3 3)) :=
      { toFun := fun | 0 => ⟨none, by simp⟩ | 1 => ⟨dtX, by simp⟩ | 2 => ⟨dtY, by simp⟩ | 3 => ⟨dtU, by simp⟩ | 4 => ⟨dtV, by simp⟩
        invFun := fun e => fig8ToDtSite e.val
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨e, _⟩ => by rcases fig8Site33_exhaust e with rfl | rfl | rfl | rfl | rfl <;> rfl }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro k0 _
    rw [Finset.sum_eq_single k0]
    · rw [Finset.sum_eq_single k0]
      · rw [← Equiv.prod_comp eF, Fin.prod_univ_five]
        dsimp only [eF, Equiv.coe_fn_mk]
        rw [hEvalH, hEvalX, hEvalY, hEvalU, hEvalV]
        simp [eW]
      · intro k2 _ hne
        rw [← Equiv.prod_comp eF, Fin.prod_univ_five]
        dsimp only [eF, Equiv.coe_fn_mk]
        rw [hEvalH, hEvalX, hEvalY, hEvalU, hEvalV]
        simp [eW, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k1 _ hne
      apply Finset.sum_eq_zero; intro k2 _
      rw [← Equiv.prod_comp eF, Fin.prod_univ_five]
      dsimp only [eF, Equiv.coe_fn_mk]
      rw [hEvalH, hEvalX, hEvalY, hEvalU, hEvalV]
      simp [eW, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    simp only [dtSixCoarsened, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact hP1
    · exact hP2
    · exact hP3
    · exact hP4
  · rw [hFull false, Fin.sum_univ_two]; simp only [dtSixDiag, Bool.false_eq_true, ↓reduceIte]; ring
  · rw [hFull true, Fin.sum_univ_two]; simp only [dtSixDiag, ↓reduceIte]; field_simp [h2]; ring

/-- Lifted dimension-2 witness on `C₃ ∨ C₄` (`nonrectSixPrem`) obtained by inserting the identity
at `w = f8b` via `splitUW`. -/
def nonrectSixT (K : Type) [Field K] (w : Bool) :
    ∀ e : Fig8Site 3 4, HNTensorK K (fun l => dtSixDom (liftLeg34 l)) (figure8Inc 3 4 e) :=
  splitUW (dtSixT K w)

/-- **HEADLINE WITNESS 2D (`nonrectSix_twinLE_two`):**
Over ANY field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0` (in particular `ℚ`, `ℝ`, `ℂ`),
`nonrectSixT K false` and `nonrectSixT K true` agree on all 6 premises of `nonrectSixPrem`
with zero residual, achieve exact full targets `2` vs `8`, and certify
`TwinLE K (figure8Inc 3 4) nonrectSixPrem 2`! -/
theorem nonrectSix_twinLE_two {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    TwinLE K (figure8Inc 3 4) nonrectSixPrem 2 ∧
    (∀ A ∈ nonrectSixPrem,
      evalSubTNK (figure8Inc 3 4) (nonrectSixT K false) A (boundaryLegs (figure8Inc 3 4) A) =
        evalSubTNK (figure8Inc 3 4) (nonrectSixT K true) A (boundaryLegs (figure8Inc 3 4) A)) ∧
    evalFullTNK (figure8Inc 3 4) (nonrectSixT K false) ∅ emptyLegAssign = 2 ∧
    evalFullTNK (figure8Inc 3 4) (nonrectSixT K true) ∅ emptyLegAssign = 8 := by
  rcases dtSixCoarsened_twinLE_two (K := K) h2 with ⟨hPrem33, hT0_33, hT1_33⟩
  have hSw := nonrectSixPrem_properties.2.2.1
  have hCoars := nonrectSixPrem_properties.2.2.2.1
  have hPrem34 : ∀ A ∈ nonrectSixPrem,
      evalSubTNK (figure8Inc 3 4) (nonrectSixT K false) A (boundaryLegs (figure8Inc 3 4) A) =
        evalSubTNK (figure8Inc 3 4) (nonrectSixT K true) A (boundaryLegs (figure8Inc 3 4) A) := by
    intro A hA
    have hCoSplit : ∀ (hCo : f8a ∈ A ↔ f8b ∈ A), A ≠ {f8b} →
        evalSubTNK (figure8Inc 3 4) (nonrectSixT K false) A (boundaryLegs (figure8Inc 3 4) A) =
          evalSubTNK (figure8Inc 3 4) (nonrectSixT K true) A (boundaryLegs (figure8Inc 3 4) A) := by
      intro hCo hANe; funext x
      have hMemC : A.image coarsenSite ∈ dtSixCoarsened := by
        rw [← hCoars]; exact Finset.mem_image.mpr ⟨A, Finset.mem_erase.mpr ⟨hANe, hA⟩, rfl⟩
      unfold nonrectSixT
      rw [contractPair_at_boundary (splitUW (dtSixT K false)) A hCo x,
          contractPair_at_boundary (splitUW (dtSixT K true)) A hCo x,
          contractUW_splitUW, contractUW_splitUW,
          evalSubTNK_domEquiv (figure8Inc 3 3) liftDomEquiv (dtSixT K false),
          evalSubTNK_domEquiv (figure8Inc 3 3) liftDomEquiv (dtSixT K true),
          hPrem33 _ hMemC]
    rcases hSw with hCoAll | ⟨_, hCond⟩
    · exact absurd (by decide : ({f8b} : Finset (Fig8Site 3 4)) ∈ nonrectSixPrem) (by
        intro h; have := (hCoAll {f8b} h).mpr (by decide)
        exact absurd this (by decide))
    · by_cases hAEq : A = {f8b}
      · subst hAEq; funext x; unfold evalSubTNK nonrectSixT
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        have he : e = ⟨f8b, Finset.mem_singleton_self f8b⟩ := Subtype.ext (Finset.mem_singleton.mp e.2)
        rw [he]; rfl
      · rcases hCond A hA hAEq with ⟨hBA, hNotC⟩
        by_cases hbA : f8b ∈ A
        · exact hCoSplit ⟨fun _ => hbA, hBA⟩ hAEq
        · by_cases haA : f8a ∈ A
          · have hcNot : f8c ∉ A := hNotC haA hbA
            have hMemC : A.image coarsenSite ∈ dtSixCoarsened := by
              rw [← hCoars]; exact Finset.mem_image.mpr ⟨A, Finset.mem_erase.mpr ⟨hAEq, hA⟩, rfl⟩
            funext x; unfold nonrectSixT
            rcases insertIdentity_renameOpen (dtSixT K false) A haA hbA hcNot x with ⟨x', h1, hAll⟩
            rw [h1, hAll (dtSixT K true), hPrem33 _ hMemC]
          · exact hCoSplit ⟨fun h => absurd h haA, fun h => absurd h hbA⟩ hAEq
  have hEmpEq : (fun l : ↥(∅ : Finset (Fig8Leg 3 3)) =>
      liftDomEquiv l.val (emptyLegAssign (Dom := fun l' => dtSixDom (liftLeg34 (coarsenLegEmb l'))) l)) = emptyLegAssign :=
    funext fun l => absurd l.2 (Finset.notMem_empty _)
  have hT0_34 : evalFullTNK (figure8Inc 3 4) (nonrectSixT K false) ∅ emptyLegAssign = 2 := by
    unfold nonrectSixT
    rw [evalFullTNK_contractUW, contractUW_splitUW]
    unfold evalFullTNK
    rw [evalSubTNK_domEquiv (figure8Inc 3 3) liftDomEquiv (dtSixT K false), hEmpEq]
    exact hT0_33
  have hT1_34 : evalFullTNK (figure8Inc 3 4) (nonrectSixT K true) ∅ emptyLegAssign = 8 := by
    unfold nonrectSixT
    rw [evalFullTNK_contractUW, contractUW_splitUW]
    unfold evalFullTNK
    rw [evalSubTNK_domEquiv (figure8Inc 3 3) liftDomEquiv (dtSixT K true), hEmpEq]
    exact hT1_33
  have hCard : ∀ l : Fig8Leg 3 4, Fintype.card (dtSixDom (liftLeg34 l)) ≤ 2 := fun l => by
    rcases l with i | j
    · change Fintype.card (Fin 2) ≤ 2; rw [Fintype.card_fin]
    · fin_cases j <;> (change Fintype.card PUnit ≤ 2; rw [Fintype.card_punit]; omega)
  have h2Ne8 : (2 : K) ≠ 8 := fun h =>
    mul_ne_zero h2 h3 (by linear_combination -h)
  refine ⟨⟨fun l => dtSixDom (liftLeg34 l), fun _ => inferInstance, fun _ => inferInstance, hCard,
    nonrectSixT K false, nonrectSixT K true, hPrem34, ?_⟩, hPrem34, hT0_34, hT1_34⟩
  rw [hnTensorK_empty_ne_iff, hT0_34, hT1_34]
  exact h2Ne8

/-- **HEADLINE THEOREM 2E (`nonrectSix_sharp`):**
Over ANY field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`, the non-rectangular 6-premise
swallowable family `nonrectSixPrem` on `C₃ ∨ C₄` has **sharp** separation dimension `2`:
it admits a dimension-2 separating twin (`2 ≠ 8`) and admits NO dimension-1 separating twin! -/
theorem nonrectSix_sharp {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    TwinLE K (figure8Inc 3 4) nonrectSixPrem 2 ∧
    ¬ TwinLE K (figure8Inc 3 4) nonrectSixPrem 1 ∧
    ¬ HyperTNEntailsK K (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) nonrectSixPrem) := by
  have hTw2 := (nonrectSix_twinLE_two h2 h3).1
  exact ⟨hTw2, nonrectSix_entailsLE_one, hTw2.not_hyperTNEntailsK⟩

/-- **HEADLINE COROLLARY 2F (`nonrectSix_sharp_rat_real_complex`):**
Sharp dimension-2 separation (`2 ≠ 8`, no dimension-1 separation) for `nonrectSixPrem`
over `ℚ`, `ℝ`, and `ℂ`. -/
theorem nonrectSix_sharp_rat_real_complex :
    (TwinLE ℚ (figure8Inc 3 4) nonrectSixPrem 2 ∧ ¬ TwinLE ℚ (figure8Inc 3 4) nonrectSixPrem 1) ∧
    (TwinLE ℝ (figure8Inc 3 4) nonrectSixPrem 2 ∧ ¬ TwinLE ℝ (figure8Inc 3 4) nonrectSixPrem 1) ∧
    (TwinLE ℂ (figure8Inc 3 4) nonrectSixPrem 2 ∧ ¬ TwinLE ℂ (figure8Inc 3 4) nonrectSixPrem 1) :=
  ⟨⟨(nonrectSix_sharp (K := ℚ) (by norm_num) (by norm_num)).1, nonrectSix_entailsLE_one⟩,
   ⟨(nonrectSix_sharp (K := ℝ) (by norm_num) (by norm_num)).1, nonrectSix_entailsLE_one⟩,
   ⟨(nonrectSix_sharp (K := ℂ) (by norm_num) (by norm_num)).1, nonrectSix_entailsLE_one⟩⟩

end NonrectSixWitness

end Causality.R17.MixedThetaAndSwallowableWedge
