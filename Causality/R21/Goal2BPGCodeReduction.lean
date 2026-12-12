import Causality.R21.ThreeCycleSoundnessAndCompleteness
import Causality.TCCodeCoverage
import Causality.TCUndecidabilityReduction
import Causality.TCUniformDomainAndRealAlg
import Causality.TCComputabilityRestored

/-!
# Track 21A, Part 3 (Module #154c): Explicit `Primrec` Reduction of Binary Slofstra LCS to `PGCode` & Goal 2B / Gödel Incompleteness / No Computable Cutoff (`Causality.R21.Goal2BPGCodeReduction`)

Connects `Causality.R21.ThreeCycleSoundnessAndCompleteness` (`#154b`) directly into
`Causality.TCCodeCoverage` (`#106`), `Causality.TCUndecidabilityReduction` (`#105`),
`Causality.TCUniformDomainAndRealAlg`, and `Causality.TCComputabilityRestored`, with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*`:

1. **Part 1 — Effective `Primcodable` Code Type for Binary LCS:**
   - `BinaryLCSCode := ℕ × List (ℕ × ℕ × ℕ × Bool)` (automatically `Primcodable`),
   - `BinaryLCSCode.toLCS`, `SlofstraFiniteDimTrivial`, and `slofstraFiniteDimTrivial_iff_real`.
2. **Part 2 — Canonical Numeric Bijections & Purely `Primrec` Compiler `slofstraToPGCode`:**
   - `hubLeafEquivFin`, `wireEquivFin`, `siteEquivFin`, and `ownedVEquivFin`, indexing wires
     into `0 .. N - 1` and sites into `N .. 2 * N - 1` (`N = 3 + 6 * (n - 1)`), so every directed
     edge strictly increases the vertex index (`u < N ≤ v`) and every latent pair `(k, N + k)` is
     automatically valid (zero dropped edges, zero dropped latents).
   - Purely list-recursive compiler `slofstraToPGCode : BinaryLCSCode → PGCode` with formal
     proofs `slofstraToPGCode_primrec : Primrec slofstraToPGCode` and
     `slofstraToPGCode_computable : Computable slofstraToPGCode`.
3. **Part 3 — Exact Graph/Instance Isomorphism (`#106`) & Semantic Equivalence:**
   - `slofstraToPGCode_graphIso`, `slofstraToPGCode_instIso`, and
     `slofstra_iff_pgIdentifiableCode : SlofstraFiniteDimTrivial c ↔ PGIdentifiableCode (slofstraToPGCode c)`
     (plus `slofstra_real_iff_pgIdentifiableCode`).
4. **Part 4 — Crown-Jewel Goal 2B, Gödel Incompleteness, & No Computable Dimension Cutoff:**
   - `slofstra_manyOneReducible_pgIdentifiableCode : SlofstraFiniteDimTrivial ≤₀ PGIdentifiableCode`
   - `goal2B_of_slofstra : ¬ ComputablePred SlofstraFiniteDimTrivial → TCUndecidabilityReduction.Goal2B`
   - `godel_incompleteness_of_slofstra` (relative to `T : TSOracle`)
   - `no_computable_cutoff_of_slofstra` & `no_computable_upper_bound_cutoff_of_slofstra`
     (relative to `T : TSOracle`).
-/

set_option autoImplicit false

namespace Causality
namespace R21
namespace Goal2BPGCodeReduction

open Causality.TCInfiniteHierarchy
open Causality.TCCodeCoverage
open Causality.TCUndecidabilityReduction
open Causality.TCUniformDomainAndRealAlg
open Causality.TCComputabilityRestored
open Causality.TCGeneralTNGenInv
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCAllCyclesPureSyntaxAndGuardRealization
open Causality.R21.SlofstraLCSAndThreeCycle
open Causality.R21.ThreeCycleSoundnessAndCompleteness

/-! ==========================================================================
## Part 1 — Effective `Primcodable` Code Type for Binary LCS
========================================================================== -/

section BinaryLCSCodeDef

/-- Effective `Primcodable` code type for a finite binary linear constraint system (LCS). -/
abbrev BinaryLCSCode : Type := ℕ × List (ℕ × ℕ × ℕ × Bool)

/-- `BinaryLCSCode` is automatically `Primcodable` in Mathlib. -/
example : Primcodable BinaryLCSCode := inferInstance

/-- Decode a numeric `BinaryLCSCode` into a `BinaryLCS`. -/
def BinaryLCSCode.toLCS (c : BinaryLCSCode) : BinaryLCS := ⟨c.1, c.2⟩

/-- Finite-dimensional triviality problem for binary LCS solution groups over `ℂ`,
stated on the `Primcodable` code type `BinaryLCSCode`. -/
def SlofstraFiniteDimTrivial (c : BinaryLCSCode) : Prop :=
  SlofstraFiniteDimTrivialK ℂ c.toLCS

/-- Exact real/complex equivalence on `BinaryLCSCode`. -/
theorem slofstraFiniteDimTrivial_iff_real (c : BinaryLCSCode) :
    SlofstraFiniteDimTrivial c ↔ SlofstraFiniteDimTrivialK ℝ c.toLCS :=
  (slofstra_real_iff_complex c.toLCS).symm

end BinaryLCSCodeDef

/-! ==========================================================================
## Part 2 — Canonical Bijections & Purely `Primrec` Compiler `slofstraToPGCode`
========================================================================== -/

section NumericIndexing

/-- Order-preserving index compression skipping `t`: maps `{k | k ≠ t}` bijectively to `ℕ`. -/
def skipIdx (t k : ℕ) : ℕ :=
  if k < t then k else k - 1

/-- Inverse of `skipIdx t`: maps `r` into `ℕ \ {t}`. -/
def unskipIdx (t r : ℕ) : ℕ :=
  if r < t then r else r + 1

private lemma skipIdx_lt {n t k : ℕ} (ht : t < n) (hk : k < n) (hne : k ≠ t) :
    skipIdx t k < n - 1 := by
  unfold skipIdx; split_ifs <;> omega

private lemma unskipIdx_lt {n t r : ℕ} (ht : t < n) (hr : r < n - 1) :
    unskipIdx t r < n := by
  unfold unskipIdx; split_ifs <;> omega

private lemma unskipIdx_ne {t r : ℕ} : unskipIdx t r ≠ t := by
  unfold unskipIdx; split_ifs <;> omega

private lemma unskipIdx_skipIdx {t k : ℕ} (hne : k ≠ t) :
    unskipIdx t (skipIdx t k) = k := by
  unfold unskipIdx skipIdx; split_ifs <;> omega

private lemma skipIdx_unskipIdx {t r : ℕ} :
    skipIdx t (unskipIdx t r) = r := by
  unfold skipIdx unskipIdx; split_ifs <;> omega

private lemma skipIdx_inj {t k₁ k₂ : ℕ} (h1 : k₁ ≠ t) (h2 : k₂ ≠ t)
    (h : skipIdx t k₁ = skipIdx t k₂) : k₁ = k₂ := by
  have := congrArg (unskipIdx t) h
  rwa [unskipIdx_skipIdx h1, unskipIdx_skipIdx h2] at this

private lemma div_mul_add_eq {d a b : ℕ} (hb : b < d) : (a * d + b) / d = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma mod_mul_add_eq {d a b : ℕ} (hb : b < d) : (a * d + b) % d = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Numeric top-symbol index of hub `i ∈ {0, 1, 2}`: `1` (`J`) on hub `0`, `0` (`E`) on hubs `1, 2`. -/
def topIdx (i : ℕ) : ℕ := if i = 0 then 1 else 0

/-- Successor mod 3 on `{0, 1, 2}` without division. -/
def next3Nat (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 2 else 0

lemma topIdx_eq_hubTopSym_val (L : BinaryLCS) (i : Fin 3) :
    topIdx i.val = (hubTopSym L i).val := by
  fin_cases i <;> rfl

lemma next3Nat_eq_add1_val (i : Fin 3) :
    next3Nat i.val = (i + 1).val := by
  fin_cases i <;> decide

/-- Canonical bijection `HubLeaf L i ≃ Fin (2 * (L.symCount - 1))`:
- `.left s hs` maps to `skipIdx 0 s.val ∈ [0, n - 1)`,
- `.right s hs` maps to `(n - 1) + skipIdx (topIdx i) s.val ∈ [n - 1, 2 * (n - 1))`. -/
def hubLeafEquivFin (L : BinaryLCS) (i : Fin 3) :
    HubLeaf L i ≃ Fin (2 * (L.symCount - 1)) where
  toFun
    | .left s hs =>
        ⟨skipIdx 0 s.val, by
          have h0 : 0 < L.symCount := lt_of_lt_of_le (by decide : 0 < 4) L.four_le_symCount
          have hne : s.val ≠ 0 := fun h => hs (Fin.ext h)
          have hlt := skipIdx_lt h0 s.isLt hne
          omega⟩
    | .right s hs =>
        ⟨(L.symCount - 1) + skipIdx (topIdx i.val) s.val, by
          have ht : topIdx i.val < L.symCount := by
            rw [topIdx_eq_hubTopSym_val]; exact (hubTopSym L i).isLt
          have hne : s.val ≠ topIdx i.val := by
            rw [topIdx_eq_hubTopSym_val]; exact fun h => hs (Fin.ext h)
          have hlt := skipIdx_lt ht s.isLt hne
          omega⟩
  invFun q :=
    let m := L.symCount - 1
    if hq : q.val < m then
      .left ⟨unskipIdx 0 q.val,
        unskipIdx_lt (lt_of_lt_of_le (by decide : 0 < 4) L.four_le_symCount) hq⟩
        (fun h => by
          have hv : unskipIdx 0 q.val = 0 := congrArg Fin.val h
          exact unskipIdx_ne hv)
    else
      .right ⟨unskipIdx (topIdx i.val) (q.val - m),
        unskipIdx_lt (by rw [topIdx_eq_hubTopSym_val]; exact (hubTopSym L i).isLt)
          (by have := q.isLt; omega)⟩
        (fun h => by
          have hv : unskipIdx (topIdx i.val) (q.val - m) = (hubTopSym L i).val := congrArg Fin.val h
          rw [← topIdx_eq_hubTopSym_val] at hv
          exact unskipIdx_ne hv)
  left_inv ℓ := by
    cases ℓ with
    | left s hs =>
      have hne : s.val ≠ 0 := fun h => hs (Fin.ext h)
      have hlt : skipIdx 0 s.val < L.symCount - 1 :=
        skipIdx_lt (lt_of_lt_of_le (by decide : 0 < 4) L.four_le_symCount) s.isLt hne
      simp only [hlt, ↓reduceDIte]
      congr 1; exact Fin.ext (unskipIdx_skipIdx hne)
    | right s hs =>
      have hne : s.val ≠ topIdx i.val := by
        rw [topIdx_eq_hubTopSym_val]; exact fun h => hs (Fin.ext h)
      have hge : ¬ ((L.symCount - 1) + skipIdx (topIdx i.val) s.val < L.symCount - 1) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      congr 1; exact Fin.ext (unskipIdx_skipIdx hne)
  right_inv q := by
    dsimp only
    by_cases hq : q.val < L.symCount - 1
    · simp only [hq, ↓reduceDIte]
      exact Fin.ext (by dsimp only; exact skipIdx_unskipIdx)
    · simp only [hq, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      rw [skipIdx_unskipIdx]
      omega

private lemma wire_leaf_eq_of_val {L : BinaryLCS} {i₁ i₂ : Fin 3} (hi : i₁ = i₂)
    {ℓ₁ : HubLeaf L i₁} {ℓ₂ : HubLeaf L i₂}
    (hℓ : (hubLeafEquivFin L i₁ ℓ₁).val = (hubLeafEquivFin L i₂ ℓ₂).val) :
    ThreeCycleWire.leaf i₁ ℓ₁ = ThreeCycleWire.leaf i₂ ℓ₂ := by
  subst hi; congr 1; exact (hubLeafEquivFin L i₁).injective (Fin.ext hℓ)

private lemma site_leaf_eq_of_val {L : BinaryLCS} {i₁ i₂ : Fin 3} (hi : i₁ = i₂)
    {ℓ₁ : HubLeaf L i₁} {ℓ₂ : HubLeaf L i₂}
    (hℓ : (hubLeafEquivFin L i₁ ℓ₁).val = (hubLeafEquivFin L i₂ ℓ₂).val) :
    ThreeCycleSite.leaf i₁ ℓ₁ = ThreeCycleSite.leaf i₂ ℓ₂ := by
  subst hi; congr 1; exact (hubLeafEquivFin L i₁).injective (Fin.ext hℓ)

/-- Canonical bijection `ThreeCycleWire L ≃ Fin (3 + 6 * (L.symCount - 1))`. -/
def wireEquivFin (L : BinaryLCS) :
    ThreeCycleWire L ≃ Fin (3 + 6 * (L.symCount - 1)) where
  toFun
    | .cyc i => ⟨i.val, by omega⟩
    | .leaf i ℓ =>
        ⟨3 + i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val, by
          have hℓ := (hubLeafEquivFin L i ℓ).isLt
          have hmul : i.val * (2 * (L.symCount - 1)) ≤ 2 * (2 * (L.symCount - 1)) :=
            Nat.mul_le_mul_right _ (by have := i.isLt; omega)
          omega⟩
  invFun k :=
    let m := L.symCount - 1
    if hk : k.val < 3 then
      .cyc ⟨k.val, hk⟩
    else
      let u := k.val - 3
      let i : Fin 3 := ⟨u / (2 * m), by
        have hm : 0 < 2 * m := by have := L.four_le_symCount; omega
        have hu : u < 3 * (2 * m) := by have := k.isLt; omega
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let q : Fin (2 * m) := ⟨u % (2 * m), Nat.mod_lt u (by have := L.four_le_symCount; omega)⟩
      .leaf i ((hubLeafEquivFin L i).symm q)
  left_inv w := by
    cases w with
    | cyc i =>
      simp only [i.isLt, ↓reduceDIte]
    | leaf i ℓ =>
      have hge : ¬ (3 + i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val < 3) := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : 3 + i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val - 3 =
          i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val := by omega
      have hdiv : (i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val) /
          (2 * (L.symCount - 1)) = i.val := div_mul_add_eq (hubLeafEquivFin L i ℓ).isLt
      have hmod : (i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val) %
          (2 * (L.symCount - 1)) = (hubLeafEquivFin L i ℓ).val := mod_mul_add_eq (hubLeafEquivFin L i ℓ).isLt
      refine wire_leaf_eq_of_val (Fin.ext (by dsimp only; rw [hsub, hdiv])) ?_
      rw [Equiv.apply_symm_apply]
      dsimp only; rw [hsub, hmod]
  right_inv k := by
    dsimp only
    by_cases hk : k.val < 3
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte, Equiv.apply_symm_apply]
      apply Fin.ext
      dsimp only
      have hdm := Nat.div_add_mod' (k.val - 3) (2 * (L.symCount - 1))
      omega

/-- Canonical bijection `ThreeCycleSite L ≃ Fin (3 + 6 * (L.symCount - 1))`. -/
def siteEquivFin (L : BinaryLCS) :
    ThreeCycleSite L ≃ Fin (3 + 6 * (L.symCount - 1)) where
  toFun
    | .hub i => ⟨i.val, by omega⟩
    | .leaf i ℓ =>
        ⟨3 + i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val, by
          have hℓ := (hubLeafEquivFin L i ℓ).isLt
          have hmul : i.val * (2 * (L.symCount - 1)) ≤ 2 * (2 * (L.symCount - 1)) :=
            Nat.mul_le_mul_right _ (by have := i.isLt; omega)
          omega⟩
  invFun k :=
    let m := L.symCount - 1
    if hk : k.val < 3 then
      .hub ⟨k.val, hk⟩
    else
      let u := k.val - 3
      let i : Fin 3 := ⟨u / (2 * m), by
        have hm : 0 < 2 * m := by have := L.four_le_symCount; omega
        have hu : u < 3 * (2 * m) := by have := k.isLt; omega
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let q : Fin (2 * m) := ⟨u % (2 * m), Nat.mod_lt u (by have := L.four_le_symCount; omega)⟩
      .leaf i ((hubLeafEquivFin L i).symm q)
  left_inv e := by
    cases e with
    | hub i =>
      simp only [i.isLt, ↓reduceDIte]
    | leaf i ℓ =>
      have hge : ¬ (3 + i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val < 3) := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : 3 + i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val - 3 =
          i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val := by omega
      have hdiv : (i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val) /
          (2 * (L.symCount - 1)) = i.val := div_mul_add_eq (hubLeafEquivFin L i ℓ).isLt
      have hmod : (i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val) %
          (2 * (L.symCount - 1)) = (hubLeafEquivFin L i ℓ).val := mod_mul_add_eq (hubLeafEquivFin L i ℓ).isLt
      refine site_leaf_eq_of_val (Fin.ext (by dsimp only; rw [hsub, hdiv])) ?_
      rw [Equiv.apply_symm_apply]
      dsimp only; rw [hsub, hmod]
  right_inv k := by
    dsimp only
    by_cases hk : k.val < 3
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte, Equiv.apply_symm_apply]
      apply Fin.ext
      dsimp only
      have hdm := Nat.div_add_mod' (k.val - 3) (2 * (L.symCount - 1))
      omega

private lemma wireEquivFin_cyc_val (L : BinaryLCS) (i : Fin 3) :
    (wireEquivFin L (.cyc i)).val = i.val := rfl

/-- Under `wireEquivFin` and `siteEquivFin`, `threeCycleOwner L` is the identity on `Fin N`! -/
@[simp]
lemma siteEquivFin_threeCycleOwner (L : BinaryLCS) (w : ThreeCycleWire L) :
    siteEquivFin L (threeCycleOwner L w) = wireEquivFin L w := by
  cases w <;> rfl

/-- Canonical topological bijection `OwnedV (ThreeCycleSite L) (ThreeCycleWire L) ≃ Fin (2 * N)`:
- `Sum.inr w` (wire vertex) maps to `0 .. N - 1`,
- `Sum.inl e` (site vertex) maps to `N .. 2 * N - 1`.
Every directed edge goes `Sum.inr w → Sum.inl e`, so it strictly increases the index (`u < N ≤ v`). -/
def ownedVEquivFin (L : BinaryLCS) :
    OwnedV (ThreeCycleSite L) (ThreeCycleWire L) ≃ Fin (2 * (3 + 6 * (L.symCount - 1))) where
  toFun
    | .inr w => ⟨(wireEquivFin L w).val, by have := (wireEquivFin L w).isLt; omega⟩
    | .inl e => ⟨(3 + 6 * (L.symCount - 1)) + (siteEquivFin L e).val, by
        have := (siteEquivFin L e).isLt; omega⟩
  invFun k :=
    let N := 3 + 6 * (L.symCount - 1)
    if hk : k.val < N then
      .inr ((wireEquivFin L).symm ⟨k.val, hk⟩)
    else
      .inl ((siteEquivFin L).symm ⟨k.val - N, by have := k.isLt; omega⟩)
  left_inv x := by
    cases x with
    | inr w =>
      have hlt : (wireEquivFin L w).val < 3 + 6 * (L.symCount - 1) := (wireEquivFin L w).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    | inl e =>
      have hge : ¬ ((3 + 6 * (L.symCount - 1)) + (siteEquivFin L e).val <
          3 + 6 * (L.symCount - 1)) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
  right_inv k := by
    dsimp only
    by_cases hk : k.val < 3 + 6 * (L.symCount - 1)
    · simp only [hk, ↓reduceDIte, Equiv.apply_symm_apply]
    · simp only [hk, ↓reduceDIte, Equiv.apply_symm_apply]
      apply Fin.ext; dsimp only; omega

end NumericIndexing

/-! ### Purely List-Recursive Compiler `slofstraToPGCode` -/

section CompilerDefs

/-- Safe clamping of a raw natural symbol index into `[0, n)` (mirroring `BinaryLCS.toSym`). -/
def clampSym (n k : ℕ) : ℕ :=
  if k < n then k else 0

/-- Exact `ℕ`-valued mirror of `BinaryLCS.relList`. -/
def relListNat (c : BinaryLCSCode) : List (ℕ × ℕ × ℕ × ℕ) :=
  let n := max 4 (c.1 + 2)
  let allSyms := List.range n
  let eRels := (allSyms.filter (fun s => decide (s ≠ 0))).flatMap fun s =>
    [(0, s, s, 0), (s, s, 0, 0)]
  let jRels := (allSyms.filter (fun s => decide (s ≠ 0 ∧ s ≠ 1))).map fun s =>
    (1, s, s, 1)
  let cRels := c.2.flatMap fun con =>
    let a := clampSym n con.1
    let b := clampSym n con.2.1
    let cc := clampSym n con.2.2.1
    let j := if con.2.2.2 then 1 else 0
    [(a, b, b, a), (a, cc, cc, a), (b, cc, cc, b), (a, b, cc, j)]
  eRels ++ jRels ++ cRels

/-- Numeric membership test for `flipLeaves L i a c` on leaf index `q ∈ [0, 2 * (n - 1))`. -/
def inFlipLeaf (n i a c q : ℕ) : Bool :=
  let m := n - 1
  let t := topIdx i
  (decide (a = 0) || decide (q ≠ skipIdx 0 a)) &&
  (decide (c = t) || decide (q ≠ m + skipIdx t c))

/-- List of leaf indices `q ∈ [0, 2 * (n - 1))` belonging to `flipLeaves L i a c`. -/
def flipLeafIdxs (n i a c : ℕ) : List ℕ :=
  (List.range (2 * (n - 1))).filter (fun q => inFlipLeaf n i a c q)

/-- Site indices of `starSites L i (flipLeaves L i a c)`. -/
def starSiteIdxs (n i a c : ℕ) : List ℕ :=
  i :: (flipLeafIdxs n i a c).map (fun q => 3 + i * (2 * (n - 1)) + q)

/-- Site indices of `doubleStarSites L i (flipLeaves L i a c) (flipLeaves L (i + 1) b d)`. -/
def doubleStarSiteIdxs (n i a c b d : ℕ) : List ℕ :=
  starSiteIdxs n i a c ++ starSiteIdxs n (next3Nat i) b d

/-- Code of an owned-incidence premise `(J_{A, O}, V \ P_A)` given site indices `siteIdxs` and the
unique open owned wire index `w_open`. -/
def mkOwnedPremCode (N w_open : ℕ) (siteIdxs : List ℕ) : List ℕ × List ℕ :=
  let J := w_open :: siteIdxs.map (fun k => N + k)
  let Y := ((List.range N).filter (fun k => decide (k ∉ siteIdxs))).flatMap (fun k => [k, N + k])
  (J, Y)

/-- Directed edge list of the two-layer owned-incidence ADMG for symbol count `n`. -/
def slofstraEdges (n : ℕ) : List (ℕ × ℕ) :=
  let m := n - 1
  let N := 3 + 6 * m
  let cycEdges := [(0, N + 1), (1, N + 2), (2, N + 0)]
  let leafEdges := [0, 1, 2].flatMap fun i =>
    (List.range (2 * m)).map fun q => (3 + i * (2 * m) + q, N + i)
  cycEdges ++ leafEdges

/-- Latent pair list of the two-layer owned-incidence ADMG for symbol count `n`: `(k, N + k)`. -/
def slofstraLatents (n : ℕ) : List (ℕ × ℕ) :=
  let N := 3 + 6 * (n - 1)
  (List.range N).map (fun k => (k, N + k))

/-- Premise code list of the 3-cycle Boolean-cube compiler on `c : BinaryLCSCode`. -/
def slofstraPrems (c : BinaryLCSCode) : List (List ℕ × List ℕ) :=
  let n := max 4 (c.1 + 2)
  let N := 3 + 6 * (n - 1)
  let hubPrems := [0, 1, 2].map fun i =>
    mkOwnedPremCode N i [i]
  let eqPrems := [0, 1, 2].flatMap fun i =>
    (List.range n).map fun s =>
      mkOwnedPremCode N i (starSiteIdxs n i s s)
  let rel01Prems := (relListNat c).map fun r =>
    mkOwnedPremCode N 1 (doubleStarSiteIdxs n 0 r.1 r.2.2.1 r.2.1 r.2.2.2)
  let nonE := (List.range n).filter (fun s => decide (s ≠ 0))
  let rel12Prems := nonE.map fun s =>
    mkOwnedPremCode N 2 (doubleStarSiteIdxs n 1 0 s s 0)
  let rel20Prems := nonE.map fun s =>
    mkOwnedPremCode N 0 (doubleStarSiteIdxs n 2 0 s s 0)
  hubPrems ++ eqPrems ++ rel01Prems ++ rel12Prems ++ rel20Prems

/-- Observational target list `{N, …, 2 * N - 1}` of site vertices. -/
def slofstraTargetX (n : ℕ) : List ℕ :=
  let N := 3 + 6 * (n - 1)
  (List.range N).map (fun k => N + k)

/-- **Explicit `Primrec` Compiler (`slofstraToPGCode`):**
Compiles any binary LCS code `c : BinaryLCSCode` into a `PGCode` denoting an isomorphic copy of
the two-layer owned-incidence ADMG of the 3-cycle Boolean-cube hypergraph `G(c.toLCS)` with
premises `threeCyclePrem c.toLCS`. -/
def slofstraToPGCode (c : BinaryLCSCode) : PGCode :=
  let n := max 4 (c.1 + 2)
  let N := 3 + 6 * (n - 1)
  (2 * N, slofstraEdges n, slofstraLatents n, slofstraPrems c, slofstraTargetX n, [])

end CompilerDefs

/-! ### Formal `Primrec` & `Computable` Proofs for `slofstraToPGCode` -/

section PrimrecProofs

private theorem primrec_list_flatMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {xs : α → List β} {f : α → β → List γ} (hxs : Primrec xs) (hf : Primrec₂ f) :
    Primrec fun a => (xs a).flatMap (f a) := by
  have h : (fun a => (xs a).flatMap (f a)) =
      (fun a => ((xs a).map (f a)).foldl (· ++ ·) []) := by
    funext a
    have hfold : ∀ (l : List (List γ)) (acc : List γ),
        l.foldl (· ++ ·) acc = acc ++ l.flatten := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons hd tl ih => intro acc; simp [List.foldl_cons, ih, List.append_assoc]
    simp [List.flatMap, hfold]
  rw [h]
  have happ : Primrec₂ (fun (_ : α) (q : List γ × List γ) => q.1 ++ q.2) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl (Primrec.list_map hxs hf) (Primrec.const []) happ

private theorem primrec_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {xs : α → List β} {p : α → β → Bool} (hxs : Primrec xs) (hp : Primrec₂ p) :
    Primrec fun a => (xs a).filter (p a) := by
  have h : (fun a => (xs a).filter (p a)) =
      (fun a => (xs a).flatMap (fun b => if p a b = true then [b] else [])) := by
    funext a
    induction xs a with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      cases p a hd <;> simp [ih]
  rw [h]
  refine primrec_list_flatMap hxs ?_
  exact Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    (Primrec.const [])

private theorem primrec_nat_mem_list :
    Primrec₂ (fun (B : List ℕ) (k : ℕ) => decide (k ∈ B)) := by
  have h0 : Primrec₂ (fun (B : List ℕ) (k : ℕ) => decide (List.idxOf k B < B.length)) :=
    Primrec.nat_lt.decide.comp (Primrec.list_idxOf.comp Primrec.snd Primrec.fst)
      (Primrec.list_length.comp Primrec.fst)
  exact h0.of_eq fun B k => by simp [List.idxOf_lt_length_iff]

private theorem primrec_symCount : Primrec (fun c : BinaryLCSCode => max 4 (c.1 + 2)) := by
  have hadd : Primrec (fun c : BinaryLCSCode => c.1 + 2) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have hite : Primrec (fun c : BinaryLCSCode => if 4 ≤ c.1 + 2 then c.1 + 2 else 4) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.const 4) hadd) hadd (Primrec.const 4)
  exact hite.of_eq fun c => by
    show (if 4 ≤ c.1 + 2 then c.1 + 2 else 4) = max 4 (c.1 + 2)
    split_ifs <;> omega

private theorem primrec_siteCount : Primrec (fun n : ℕ => 3 + 6 * (n - 1)) :=
  Primrec.nat_add.comp (Primrec.const 3)
    (Primrec.nat_mul.comp (Primrec.const 6) (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))

private theorem primrec_skipIdx : Primrec₂ skipIdx :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
    Primrec.snd (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

private theorem primrec_topIdx : Primrec topIdx :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)

private theorem primrec_next3Nat : Primrec next3Nat :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const 2) (Primrec.const 0))

private theorem primrec_clampSym : Primrec₂ clampSym :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst) Primrec.snd (Primrec.const 0)

private theorem primrec_inFlipLeaf {α : Type} [Primcodable α]
    {fn fi fa fc fq : α → ℕ}
    (hn : Primrec fn) (hi : Primrec fi) (ha : Primrec fa) (hc : Primrec fc) (hq : Primrec fq) :
    Primrec (fun x => inFlipLeaf (fn x) (fi x) (fa x) (fc x) (fq x)) := by
  have hm : Primrec (fun x => fn x - 1) := Primrec.nat_sub.comp hn (Primrec.const 1)
  have ht : Primrec (fun x => topIdx (fi x)) := primrec_topIdx.comp hi
  have h1 : Primrec (fun x => decide (fa x = 0)) := Primrec.eq.decide.comp ha (Primrec.const 0)
  have h2 : Primrec (fun x => decide (fq x ≠ skipIdx 0 (fa x))) :=
    (Primrec.not.comp (Primrec.eq.decide.comp hq (primrec_skipIdx.comp (Primrec.const 0) ha))).of_eq
      fun x => by simp
  have h3 : Primrec (fun x => decide (fc x = topIdx (fi x))) := Primrec.eq.decide.comp hc ht
  have h4 : Primrec (fun x => decide (fq x ≠ (fn x - 1) + skipIdx (topIdx (fi x)) (fc x))) :=
    (Primrec.not.comp (Primrec.eq.decide.comp hq
      (Primrec.nat_add.comp hm (primrec_skipIdx.comp ht hc)))).of_eq
      fun x => by simp
  exact Primrec.and.comp (Primrec.or.comp h1 h2) (Primrec.or.comp h3 h4)

private theorem primrec_flipLeafIdxs {α : Type} [Primcodable α]
    {fn fi fa fc : α → ℕ}
    (hn : Primrec fn) (hi : Primrec fi) (ha : Primrec fa) (hc : Primrec fc) :
    Primrec (fun x => flipLeafIdxs (fn x) (fi x) (fa x) (fc x)) := by
  unfold flipLeafIdxs
  have hlen : Primrec (fun x => 2 * (fn x - 1)) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hn (Primrec.const 1))
  exact primrec_list_filter (Primrec.list_range.comp hlen)
    (primrec_inFlipLeaf (hn.comp Primrec.fst) (hi.comp Primrec.fst)
      (ha.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd)

private theorem primrec_starSiteIdxs {α : Type} [Primcodable α]
    {fn fi fa fc : α → ℕ}
    (hn : Primrec fn) (hi : Primrec fi) (ha : Primrec fa) (hc : Primrec fc) :
    Primrec (fun x => starSiteIdxs (fn x) (fi x) (fa x) (fc x)) := by
  unfold starSiteIdxs
  have h2m : Primrec (fun p : α × ℕ => 2 * (fn p.1 - 1)) :=
    Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp (hn.comp Primrec.fst) (Primrec.const 1))
  have hmap : Primrec (fun x =>
      (flipLeafIdxs (fn x) (fi x) (fa x) (fc x)).map (fun q => 3 + fi x * (2 * (fn x - 1)) + q)) :=
    Primrec.list_map (primrec_flipLeafIdxs hn hi ha hc)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 3)
          (Primrec.nat_mul.comp (hi.comp Primrec.fst) h2m))
        Primrec.snd)
  exact Primrec.list_cons.comp hi hmap

private theorem primrec_doubleStarSiteIdxs {α : Type} [Primcodable α]
    {fn fi fa fc fb fd : α → ℕ}
    (hn : Primrec fn) (hi : Primrec fi) (ha : Primrec fa) (hc : Primrec fc)
    (hb : Primrec fb) (hd : Primrec fd) :
    Primrec (fun x => doubleStarSiteIdxs (fn x) (fi x) (fa x) (fc x) (fb x) (fd x)) :=
  Primrec.list_append.comp
    (primrec_starSiteIdxs hn hi ha hc)
    (primrec_starSiteIdxs hn (primrec_next3Nat.comp hi) hb hd)

private theorem primrec_mkOwnedPremCode {α : Type} [Primcodable α]
    {fN fw : α → ℕ} {fs : α → List ℕ}
    (hN : Primrec fN) (hw : Primrec fw) (hs : Primrec fs) :
    Primrec (fun x => mkOwnedPremCode (fN x) (fw x) (fs x)) := by
  unfold mkOwnedPremCode
  have hJ : Primrec (fun x => fw x :: (fs x).map (fun k => fN x + k)) :=
    Primrec.list_cons.comp hw
      (Primrec.list_map hs (Primrec.nat_add.comp (hN.comp Primrec.fst) Primrec.snd))
  have hnotMem : Primrec₂ (fun (x : α) (k : ℕ) => decide (k ∉ fs x)) :=
    (Primrec.not.comp (primrec_nat_mem_list.comp (hs.comp Primrec.fst) Primrec.snd)).of_eq
      fun p => by simp
  have hfilt : Primrec (fun x => (List.range (fN x)).filter (fun k => decide (k ∉ fs x))) :=
    primrec_list_filter (Primrec.list_range.comp hN) hnotMem
  have hY : Primrec (fun x =>
      ((List.range (fN x)).filter (fun k => decide (k ∉ fs x))).flatMap (fun k => [k, fN x + k])) :=
    primrec_list_flatMap hfilt
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.list_cons.comp (Primrec.nat_add.comp (hN.comp Primrec.fst) Primrec.snd)
          (Primrec.const [])))
  exact Primrec.pair hJ hY

private theorem primrec_relListNat : Primrec relListNat := by
  unfold relListNat
  have hne0 : Primrec₂ (fun (_ : BinaryLCSCode) (s : ℕ) => decide (s ≠ 0)) :=
    (Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))).of_eq
      fun p => by simp
  have hne01 : Primrec₂ (fun (_ : BinaryLCSCode) (s : ℕ) => decide (s ≠ 0 ∧ s ≠ 1)) :=
    (Primrec.and.comp
      (Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0)))
      (Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd (Primrec.const 1)))).of_eq
      fun p => by simp
  have heRels : Primrec (fun c : BinaryLCSCode =>
      ((List.range (max 4 (c.1 + 2))).filter (fun s => decide (s ≠ 0))).flatMap
        (fun s => [(0, s, s, 0), (s, s, 0, 0)])) := by
    have hfilt := primrec_list_filter (Primrec.list_range.comp primrec_symCount) hne0
    refine primrec_list_flatMap hfilt ?_
    have hp1 : Primrec (fun p : BinaryLCSCode × ℕ => (0, p.2, p.2, 0)) :=
      Primrec.pair (Primrec.const 0) (Primrec.pair Primrec.snd (Primrec.pair Primrec.snd (Primrec.const 0)))
    have hp2 : Primrec (fun p : BinaryLCSCode × ℕ => (p.2, p.2, 0, 0)) :=
      Primrec.pair Primrec.snd (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 0) (Primrec.const 0)))
    exact Primrec.list_cons.comp hp1 (Primrec.list_cons.comp hp2 (Primrec.const []))
  have hjRels : Primrec (fun c : BinaryLCSCode =>
      ((List.range (max 4 (c.1 + 2))).filter (fun s => decide (s ≠ 0 ∧ s ≠ 1))).map
        (fun s => (1, s, s, 1))) := by
    have hfilt := primrec_list_filter (Primrec.list_range.comp primrec_symCount) hne01
    exact Primrec.list_map hfilt
      (Primrec.pair (Primrec.const 1)
        (Primrec.pair Primrec.snd (Primrec.pair Primrec.snd (Primrec.const 1))))
  have hcRels : Primrec (fun c : BinaryLCSCode =>
      c.2.flatMap fun con =>
        let a := clampSym (max 4 (c.1 + 2)) con.1
        let b := clampSym (max 4 (c.1 + 2)) con.2.1
        let cc := clampSym (max 4 (c.1 + 2)) con.2.2.1
        let j := if con.2.2.2 then 1 else 0
        [(a, b, b, a), (a, cc, cc, a), (b, cc, cc, b), (a, b, cc, j)]) := by
    refine primrec_list_flatMap Primrec.snd ?_
    have hn' : Primrec (fun p : BinaryLCSCode × (ℕ × ℕ × ℕ × Bool) => max 4 (p.1.1 + 2)) :=
      primrec_symCount.comp Primrec.fst
    have ha : Primrec (fun p : BinaryLCSCode × (ℕ × ℕ × ℕ × Bool) =>
        clampSym (max 4 (p.1.1 + 2)) p.2.1) :=
      primrec_clampSym.comp hn' (Primrec.fst.comp Primrec.snd)
    have hb : Primrec (fun p : BinaryLCSCode × (ℕ × ℕ × ℕ × Bool) =>
        clampSym (max 4 (p.1.1 + 2)) p.2.2.1) :=
      primrec_clampSym.comp hn' (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hc : Primrec (fun p : BinaryLCSCode × (ℕ × ℕ × ℕ × Bool) =>
        clampSym (max 4 (p.1.1 + 2)) p.2.2.2.1) :=
      primrec_clampSym.comp hn' (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hbool : Primrec (fun p : BinaryLCSCode × (ℕ × ℕ × ℕ × Bool) => p.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hj : Primrec (fun p : BinaryLCSCode × (ℕ × ℕ × ℕ × Bool) =>
        if p.2.2.2.2 = true then 1 else 0) :=
      Primrec.ite (Primrec.eq.comp hbool (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
    have ht1 := Primrec.pair ha (Primrec.pair hb (Primrec.pair hb ha))
    have ht2 := Primrec.pair ha (Primrec.pair hc (Primrec.pair hc ha))
    have ht3 := Primrec.pair hb (Primrec.pair hc (Primrec.pair hc hb))
    have ht4 := Primrec.pair ha (Primrec.pair hb (Primrec.pair hc hj))
    exact Primrec.list_cons.comp ht1
      (Primrec.list_cons.comp ht2
        (Primrec.list_cons.comp ht3
          (Primrec.list_cons.comp ht4 (Primrec.const []))))
  exact Primrec.list_append.comp (Primrec.list_append.comp heRels hjRels) hcRels

private theorem primrec_slofstraEdges : Primrec slofstraEdges := by
  unfold slofstraEdges
  have hm : Primrec (fun n : ℕ => n - 1) := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have hN : Primrec (fun n : ℕ => 3 + 6 * (n - 1)) := primrec_siteCount
  have hcyc : Primrec (fun n : ℕ =>
      [(0, (3 + 6 * (n - 1)) + 1), (1, (3 + 6 * (n - 1)) + 2), (2, (3 + 6 * (n - 1)) + 0)]) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 0) (Primrec.nat_add.comp hN (Primrec.const 1)))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 1) (Primrec.nat_add.comp hN (Primrec.const 2)))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 2) (Primrec.nat_add.comp hN (Primrec.const 0)))
          (Primrec.const [])))
  have hleaf : Primrec (fun n : ℕ =>
      [0, 1, 2].flatMap fun i =>
        (List.range (2 * (n - 1))).map fun q => (3 + i * (2 * (n - 1)) + q, (3 + 6 * (n - 1)) + i)) := by
    refine primrec_list_flatMap (Primrec.const [0, 1, 2]) ?_
    have h2m : Primrec (fun p : ℕ × ℕ => 2 * (p.1 - 1)) :=
      Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst)
    refine Primrec.list_map (Primrec.list_range.comp h2m) ?_
    have hsrc : Primrec (fun p : (ℕ × ℕ) × ℕ => 3 + p.1.2 * (2 * (p.1.1 - 1)) + p.2) :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 3)
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (h2m.comp Primrec.fst)))
        Primrec.snd
    have hdst : Primrec (fun p : (ℕ × ℕ) × ℕ => (3 + 6 * (p.1.1 - 1)) + p.1.2) :=
      Primrec.nat_add.comp (hN.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
    exact Primrec.pair hsrc hdst
  exact Primrec.list_append.comp hcyc hleaf

private theorem primrec_slofstraLatents : Primrec slofstraLatents := by
  unfold slofstraLatents
  exact Primrec.list_map (Primrec.list_range.comp primrec_siteCount)
    (Primrec.pair Primrec.snd (Primrec.nat_add.comp (primrec_siteCount.comp Primrec.fst) Primrec.snd))

private theorem primrec_slofstraTargetX : Primrec slofstraTargetX := by
  unfold slofstraTargetX
  exact Primrec.list_map (Primrec.list_range.comp primrec_siteCount)
    (Primrec.nat_add.comp (primrec_siteCount.comp Primrec.fst) Primrec.snd)

private theorem primrec_slofstraPrems : Primrec slofstraPrems := by
  unfold slofstraPrems
  have hn : Primrec (fun c : BinaryLCSCode => max 4 (c.1 + 2)) := primrec_symCount
  have hN : Primrec (fun c : BinaryLCSCode => 3 + 6 * (max 4 (c.1 + 2) - 1)) :=
    primrec_siteCount.comp hn
  have hHub : Primrec (fun c : BinaryLCSCode =>
      [0, 1, 2].map fun i => mkOwnedPremCode (3 + 6 * (max 4 (c.1 + 2) - 1)) i [i]) :=
    Primrec.list_map (Primrec.const [0, 1, 2])
      (primrec_mkOwnedPremCode (hN.comp Primrec.fst) Primrec.snd
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  have hEq : Primrec (fun c : BinaryLCSCode =>
      [0, 1, 2].flatMap fun i =>
        (List.range (max 4 (c.1 + 2))).map fun s =>
          mkOwnedPremCode (3 + 6 * (max 4 (c.1 + 2) - 1)) i
            (starSiteIdxs (max 4 (c.1 + 2)) i s s)) := by
    refine primrec_list_flatMap (Primrec.const [0, 1, 2]) ?_
    refine Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
    exact primrec_mkOwnedPremCode
      (hN.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
      (primrec_starSiteIdxs (hn.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst) Primrec.snd Primrec.snd)
  have hRel01 : Primrec (fun c : BinaryLCSCode =>
      (relListNat c).map fun r =>
        mkOwnedPremCode (3 + 6 * (max 4 (c.1 + 2) - 1)) 1
          (doubleStarSiteIdxs (max 4 (c.1 + 2)) 0 r.1 r.2.2.1 r.2.1 r.2.2.2)) := by
    refine Primrec.list_map primrec_relListNat ?_
    exact primrec_mkOwnedPremCode (hN.comp Primrec.fst) (Primrec.const 1)
      (primrec_doubleStarSiteIdxs (hn.comp Primrec.fst) (Primrec.const 0)
        (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hNonE : Primrec (fun c : BinaryLCSCode =>
      (List.range (max 4 (c.1 + 2))).filter (fun s => decide (s ≠ 0))) :=
    primrec_list_filter (Primrec.list_range.comp hn)
      ((Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))).of_eq
        fun p => by simp)
  have hRel12 : Primrec (fun c : BinaryLCSCode =>
      ((List.range (max 4 (c.1 + 2))).filter (fun s => decide (s ≠ 0))).map fun s =>
        mkOwnedPremCode (3 + 6 * (max 4 (c.1 + 2) - 1)) 2
          (doubleStarSiteIdxs (max 4 (c.1 + 2)) 1 0 s s 0)) :=
    Primrec.list_map hNonE
      (primrec_mkOwnedPremCode (hN.comp Primrec.fst) (Primrec.const 2)
        (primrec_doubleStarSiteIdxs (hn.comp Primrec.fst) (Primrec.const 1)
          (Primrec.const 0) Primrec.snd Primrec.snd (Primrec.const 0)))
  have hRel20 : Primrec (fun c : BinaryLCSCode =>
      ((List.range (max 4 (c.1 + 2))).filter (fun s => decide (s ≠ 0))).map fun s =>
        mkOwnedPremCode (3 + 6 * (max 4 (c.1 + 2) - 1)) 0
          (doubleStarSiteIdxs (max 4 (c.1 + 2)) 2 0 s s 0)) :=
    Primrec.list_map hNonE
      (primrec_mkOwnedPremCode (hN.comp Primrec.fst) (Primrec.const 0)
        (primrec_doubleStarSiteIdxs (hn.comp Primrec.fst) (Primrec.const 2)
          (Primrec.const 0) Primrec.snd Primrec.snd (Primrec.const 0)))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hHub hEq) hRel01)
      hRel12)
    hRel20

/-- **`slofstraToPGCode` is primitive recursive (`Primrec`).** -/
theorem slofstraToPGCode_primrec : Primrec slofstraToPGCode := by
  unfold slofstraToPGCode
  have hn := primrec_symCount
  have hN := primrec_siteCount.comp hn
  exact Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) hN)
    (Primrec.pair (primrec_slofstraEdges.comp hn)
      (Primrec.pair (primrec_slofstraLatents.comp hn)
        (Primrec.pair primrec_slofstraPrems
          (Primrec.pair (primrec_slofstraTargetX.comp hn) (Primrec.const [])))))

/-- **`slofstraToPGCode` is Mathlib-`Computable`.** -/
theorem slofstraToPGCode_computable : Computable slofstraToPGCode :=
  slofstraToPGCode_primrec.to_comp

end PrimrecProofs

/-! ==========================================================================
## Part 3 — Exact Graph/Instance Isomorphism (`#106`) & Semantic Equivalence
========================================================================== -/

section SemanticEquivalence

open scoped Classical

private lemma codeLatents_slofstraLatents (n : ℕ) :
    codeLatents (2 * (3 + 6 * (n - 1))) (slofstraLatents n) = slofstraLatents n := by
  unfold codeLatents slofstraLatents
  rw [List.filter_eq_self]
  intro p hp
  rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk
  simp only [decide_eq_true_eq]
  omega

private lemma length_codeLatents_slofstraLatents (n : ℕ) :
    (codeLatents (2 * (3 + 6 * (n - 1))) (slofstraLatents n)).length = 3 + 6 * (n - 1) := by
  rw [codeLatents_slofstraLatents]
  simp [slofstraLatents]

private lemma mem_slofstraEdges_bounds {n u v : ℕ} (h : (u, v) ∈ slofstraEdges n) :
    u < 3 + 6 * (n - 1) ∧ 3 + 6 * (n - 1) ≤ v := by
  unfold slofstraEdges at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨i, hi, q, hq, h1, h2⟩
  · omega
  · omega
  · omega
  · subst h1; subst h2
    rcases hi with rfl | rfl | rfl <;> omega

/-- Exact graph isomorphism between `ownedIncidenceADMG (threeCycleInc c.toLCS) (threeCycleOwner c.toLCS)`
and the coded graph `(slofstraToPGCode c).toInstance.G`. -/
def slofstraToPGCode_graphIso (c : BinaryLCSCode) :
    GraphIso
      (ownedIncidenceADMG (threeCycleInc c.toLCS) (threeCycleOwner c.toLCS))
      (slofstraToPGCode c).toInstance.G where
  eV := ownedVEquivFin c.toLCS
  eU := (wireEquivFin c.toLCS).trans
    (finCongr (length_codeLatents_slofstraLatents c.toLCS.symCount).symm)
  dir_iff := by
    intro a b
    let L := c.toLCS
    let n := L.symCount
    let m := n - 1
    let N := 3 + 6 * m
    show ((ownedVEquivFin L a).val < (ownedVEquivFin L b).val ∧
          ((ownedVEquivFin L a).val, (ownedVEquivFin L b).val) ∈ slofstraEdges n) ↔
        ownedDir (threeCycleInc L) (threeCycleOwner L) a b
    cases a with
    | inl e₁ =>
      cases b with
      | inl e₂ =>
        simp only [ownedDir, iff_false, not_and]
        intro _ hmem
        have hlt := (mem_slofstraEdges_bounds hmem).1
        dsimp only [ownedVEquivFin, Equiv.coe_fn_mk] at hlt
        omega
      | inr w₂ =>
        simp only [ownedDir, iff_false, not_and]
        intro hlt _
        dsimp only [ownedVEquivFin, Equiv.coe_fn_mk] at hlt
        have := (wireEquivFin L w₂).isLt
        omega
    | inr w =>
      cases b with
      | inr w₂ =>
        simp only [ownedDir, iff_false, not_and]
        intro _ hmem
        have hge := (mem_slofstraEdges_bounds hmem).2
        dsimp only [ownedVEquivFin, Equiv.coe_fn_mk] at hge
        have := (wireEquivFin L w₂).isLt
        omega
      | inl e =>
        have hlt : (ownedVEquivFin L (.inr w)).val < (ownedVEquivFin L (.inl e)).val := by
          dsimp only [ownedVEquivFin, Equiv.coe_fn_mk]
          have := (wireEquivFin L w).isLt
          omega
        simp only [hlt, true_and]
        dsimp only [ownedVEquivFin, Equiv.coe_fn_mk, ownedDir]
        cases w with
        | cyc i =>
          have hOther : ¬ (∀ e' : ThreeCycleSite L,
              ThreeCycleWire.cyc i ∈ threeCycleInc L e' → e' = threeCycleOwner L (.cyc i)) := by
            intro hall
            have h1 := hall (.hub (i + 1)) (cyc_mem_threeCycleInc_hub.mpr (Or.inl (by fin_cases i <;> decide)))
            have h2 := ThreeCycleSite.hub.inj h1
            fin_cases i <;> exact absurd h2 (by decide)
          simp only [hOther, or_false]
          constructor
          · intro hmem
            unfold slofstraEdges at hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              List.mem_flatMap, List.mem_map, List.mem_range] at hmem
            rcases hmem with hCyc | ⟨j, hj, q, hq, h1, _⟩
            · have hiVal : (wireEquivFin L (.cyc i)).val = i.val := rfl
              rw [hiVal] at hCyc
              have heVal : (siteEquivFin L e).val = (i + 1).val := by
                rcases hCyc with ⟨hi0, hv⟩ | ⟨hi1, hv⟩ | ⟨hi2, hv⟩
                · have hiEq : i = 0 := Fin.ext hi0; subst hiEq; omega
                · have hiEq : i = 1 := Fin.ext hi1; subst hiEq; omega
                · have hiEq : i = 2 := Fin.ext hi2; subst hiEq; omega
              have heEq : e = .hub (i + 1) := by
                apply (siteEquivFin L).injective
                exact Fin.ext heVal
              subst heEq
              refine ⟨cyc_mem_threeCycleInc_hub.mpr (Or.inl (by fin_cases i <;> decide)), ?_⟩
              intro h; have h2 := ThreeCycleSite.hub.inj h
              fin_cases i <;> exact absurd h2 (by decide)
            · exfalso
              have hiVal : (wireEquivFin L (.cyc i)).val = i.val := rfl
              rw [hiVal] at h1
              have := i.isLt
              omega
          · rintro ⟨hInc, hNe⟩
            have heEq : e = .hub (i + 1) := by
              cases e with
              | hub j =>
                rw [cyc_mem_threeCycleInc_hub] at hInc
                have hjNe : j ≠ i := fun h => hNe (by subst h; rfl)
                fin_cases i <;> fin_cases j <;> simp_all
              | leaf j ℓ => simp [threeCycleInc] at hInc
            subst heEq
            unfold slofstraEdges
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
            left
            fin_cases i <;> simp [wireEquivFin, siteEquivFin, n]
        | leaf i ℓ =>
          have hOther : ¬ (∀ e' : ThreeCycleSite L,
              ThreeCycleWire.leaf i ℓ ∈ threeCycleInc L e' → e' = threeCycleOwner L (.leaf i ℓ)) := by
            intro hall
            have h1 := hall (.hub i) (leaf_mem_threeCycleInc_hub.mpr rfl)
            exact nomatch h1
          simp only [hOther, or_false]
          constructor
          · intro hmem
            unfold slofstraEdges at hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              List.mem_flatMap, List.mem_map, List.mem_range] at hmem
            rcases hmem with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨j, hj, q, hq, h1, h2⟩
            · exfalso; dsimp only [wireEquivFin, Equiv.coe_fn_mk] at h1; omega
            · exfalso; dsimp only [wireEquivFin, Equiv.coe_fn_mk] at h1; omega
            · exfalso; dsimp only [wireEquivFin, Equiv.coe_fn_mk] at h1; omega
            · dsimp only [wireEquivFin, Equiv.coe_fn_mk] at h1
              have hEq1 : j * (2 * (L.symCount - 1)) + q =
                  i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val := by
                change 3 + j * (2 * (L.symCount - 1)) + q =
                  3 + i.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L i ℓ).val at h1
                omega
              have hjEq : j = i.val := by
                have hdiv := congrArg (fun z => z / (2 * (L.symCount - 1))) hEq1
                have hq' : q < 2 * (L.symCount - 1) := hq
                rw [div_mul_add_eq hq', div_mul_add_eq (hubLeafEquivFin L i ℓ).isLt] at hdiv
                exact hdiv
              have heVal : (siteEquivFin L e).val = i.val := by
                change 3 + 6 * (L.symCount - 1) + j =
                  3 + 6 * (L.symCount - 1) + (siteEquivFin L e).val at h2
                omega
              have heEq : e = .hub i := (siteEquivFin L).injective (Fin.ext heVal)
              subst heEq
              exact ⟨leaf_mem_threeCycleInc_hub.mpr rfl, fun h => nomatch h⟩
          · rintro ⟨hInc, hNe⟩
            have heEq : e = .hub i := by
              cases e with
              | hub j =>
                have hji := leaf_mem_threeCycleInc_hub.mp hInc; subst hji; rfl
              | leaf j ℓ' =>
                have hEq := mem_threeCycleInc_leaf.mp hInc; cases hEq
                exact False.elim (hNe rfl)
            subst heEq
            unfold slofstraEdges
            simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map, List.mem_range, Prod.mk.injEq]
            right
            refine ⟨i.val, by fin_cases i <;> simp, (hubLeafEquivFin L i ℓ).val,
              (hubLeafEquivFin L i ℓ).isLt, rfl, rfl⟩
  child₁ := by
    intro w
    let L := c.toLCS
    let n := L.symCount
    let N := 3 + 6 * (n - 1)
    apply Fin.ext
    show ((codeLatents (2 * N) (slofstraLatents n))[(wireEquivFin L w).val]'(by
      rw [length_codeLatents_slofstraLatents]; exact (wireEquivFin L w).isLt)).1 =
      (wireEquivFin L w).val
    rw [List.getElem_of_eq (codeLatents_slofstraLatents n)]
    simp [slofstraLatents]
  child₂ := by
    intro w
    let L := c.toLCS
    let n := L.symCount
    let N := 3 + 6 * (n - 1)
    apply Fin.ext
    show ((codeLatents (2 * N) (slofstraLatents n))[(wireEquivFin L w).val]'(by
      rw [length_codeLatents_slofstraLatents]; exact (wireEquivFin L w).isLt)).2 =
      N + (siteEquivFin L (threeCycleOwner L w)).val
    rw [List.getElem_of_eq (codeLatents_slofstraLatents n), siteEquivFin_threeCycleOwner]
    simp [slofstraLatents, N]

/-! ### Exact Premise & Target Correspondence (`SetCorr`) -/

private lemma inFlipLeaf_iff (L : BinaryLCS) (i : Fin 3) (a c : Sym L) (ℓ : HubLeaf L i) :
    inFlipLeaf L.symCount i.val a.val c.val (hubLeafEquivFin L i ℓ).val = true ↔
      ℓ ∈ flipLeaves L i a c := by
  unfold inFlipLeaf flipLeaves wPlus wMinus
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_sdiff]
  have hm := L.four_le_symCount
  cases ℓ with
  | left s hs =>
    have hsNe0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
    have hqLt : skipIdx 0 s.val < L.symCount - 1 :=
      skipIdx_lt (t := 0) (lt_of_lt_of_le (by decide : 0 < 4) hm) s.isLt hsNe0
    dsimp only [hubLeafEquivFin, Equiv.coe_fn_mk]
    have hRight : c.val = topIdx i.val ∨
        skipIdx 0 s.val ≠ (L.symCount - 1) + skipIdx (topIdx i.val) c.val :=
      Or.inr (by omega)
    have hInPlus : HubLeaf.left s hs ∈ (if h : c = hubTopSym L i then Finset.univ
        else Finset.univ.erase (HubLeaf.right c h)) := by
      split_ifs with hc
      · exact Finset.mem_univ _
      · exact Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
    simp only [hRight, and_true, hInPlus, true_and]
    by_cases ha : a = symE L
    · subst ha
      simp [symE]
    · have haNe0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
      simp only [ha, ↓reduceDIte, Finset.mem_singleton, haNe0, false_or]
      constructor
      · intro hneq heq
        cases heq
        exact hneq rfl
      · intro hneq hsk
        exact hneq (by congr 1; exact Fin.ext (skipIdx_inj hsNe0 haNe0 hsk))
  | right s hs =>
    have htEq := topIdx_eq_hubTopSym_val L i
    have hsNeT : s.val ≠ topIdx i.val := by rw [htEq]; exact fun h => hs (Fin.ext h)
    dsimp only [hubLeafEquivFin, Equiv.coe_fn_mk]
    have hLeft : a.val = 0 ∨ (L.symCount - 1) + skipIdx (topIdx i.val) s.val ≠ skipIdx 0 a.val := by
      by_cases ha0 : a.val = 0
      · exact Or.inl ha0
      · right
        have := skipIdx_lt (t := 0) (lt_of_lt_of_le (by decide : 0 < 4) hm) a.isLt ha0
        omega
    have hNotMinus : HubLeaf.right s hs ∉
        (if h : a = symE L then (∅ : Finset (HubLeaf L i)) else {HubLeaf.left a h}) := by
      split_ifs with ha
      · exact Finset.notMem_empty _
      · simp
    simp only [hLeft, true_and, hNotMinus, not_false_eq_true, and_true]
    by_cases hc : c = hubTopSym L i
    · simp [hc, htEq]
    · have hcNeT : c.val ≠ topIdx i.val := by rw [htEq]; exact fun h => hc (Fin.ext h)
      simp only [hc, ↓reduceDIte, Finset.mem_erase, Finset.mem_univ, and_true, hcNeT, false_or]
      constructor
      · intro hneq heq
        cases heq
        exact hneq rfl
      · intro hneq hsk
        have hsk' : skipIdx (topIdx i.val) s.val = skipIdx (topIdx i.val) c.val := by omega
        exact hneq (by congr 1; exact Fin.ext (skipIdx_inj hsNeT hcNeT hsk'))

private lemma mem_starSiteIdxs_iff (L : BinaryLCS) (i : Fin 3) (a c : Sym L) (e : ThreeCycleSite L) :
    (siteEquivFin L e).val ∈ starSiteIdxs L.symCount i.val a.val c.val ↔
      e ∈ starSites L i (flipLeaves L i a c) := by
  unfold starSiteIdxs flipLeafIdxs
  simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_range]
  cases e with
  | hub j =>
    rw [hub_mem_starSites_iff]
    dsimp only [siteEquivFin, Equiv.coe_fn_mk]
    constructor
    · rintro (h | ⟨q, _, hq⟩)
      · exact Fin.ext h
      · exfalso; have := j.isLt; omega
    · rintro rfl; exact Or.inl rfl
  | leaf j ℓ =>
    rw [leaf_mem_starSites_iff]
    dsimp only [siteEquivFin, Equiv.coe_fn_mk]
    constructor
    · rintro (h | ⟨q, ⟨hqLt, hqFlip⟩, hEq⟩)
      · exfalso; have := i.isLt; omega
      · have hEq' : i.val * (2 * (L.symCount - 1)) + q =
            j.val * (2 * (L.symCount - 1)) + (hubLeafEquivFin L j ℓ).val := by omega
        have hij : j = i := by
          have hdiv := congrArg (fun z => z / (2 * (L.symCount - 1))) hEq'
          rw [div_mul_add_eq hqLt, div_mul_add_eq (hubLeafEquivFin L j ℓ).isLt] at hdiv
          exact Fin.ext hdiv.symm
        subst hij
        have hqEq : q = (hubLeafEquivFin L j ℓ).val := by omega
        subst hqEq
        exact ⟨rfl, (inFlipLeaf_iff L j a c ℓ).mp hqFlip⟩
    · rintro ⟨rfl, hℓ⟩
      right
      exact ⟨(hubLeafEquivFin L j ℓ).val,
        ⟨(hubLeafEquivFin L j ℓ).isLt, (inFlipLeaf_iff L j a c ℓ).mpr hℓ⟩, rfl⟩

private lemma mem_doubleStarSiteIdxs_iff (L : BinaryLCS) (i : Fin 3) (a c b d : Sym L)
    (e : ThreeCycleSite L) :
    (siteEquivFin L e).val ∈ doubleStarSiteIdxs L.symCount i.val a.val c.val b.val d.val ↔
      e ∈ doubleStarSites L i (flipLeaves L i a c) (flipLeaves L (i + 1) b d) := by
  unfold doubleStarSiteIdxs doubleStarSites
  rw [List.mem_append, Finset.mem_union, next3Nat_eq_add1_val,
    mem_starSiteIdxs_iff, mem_starSiteIdxs_iff]

private lemma mem_ownedP_iff (L : BinaryLCS) (A : Finset (ThreeCycleSite L))
    (x : OwnedV (ThreeCycleSite L) (ThreeCycleWire L)) :
    x ∈ ownedP (threeCycleOwner L) A ↔
      match x with
      | .inl e => e ∈ A
      | .inr w => threeCycleOwner L w ∈ A := by
  unfold ownedP ownedBlock
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases x with
  | inl e =>
    simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
    exact ⟨fun ⟨_, he, h⟩ => h ▸ he, fun he => ⟨e, he, rfl⟩⟩
  | inr w =>
    simp only [reduceCtorEq, Sum.inr.injEq, false_or]
    constructor
    · rintro ⟨e, he, w', hw', hww⟩; cases hww; exact hw' ▸ he
    · intro hw; exact ⟨threeCycleOwner L w, hw, w, rfl, rfl⟩

private lemma mem_ownedJ_iff (L : BinaryLCS) (A : Finset (ThreeCycleSite L))
    (O : Finset (ThreeCycleWire L)) (x : OwnedV (ThreeCycleSite L) (ThreeCycleWire L)) :
    x ∈ ownedJ (threeCycleOwner L) A O ↔
      match x with
      | .inl e => e ∈ A
      | .inr w => w ∈ O ∧ threeCycleOwner L w ∈ A := by
  unfold ownedJ
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  cases x with
  | inl e => simp
  | inr w => simp

private lemma mem_codeFinset_iff (n : ℕ) (l : List ℕ) (i : Fin n) :
    i ∈ codeFinset n l ↔ i.val ∈ l := by
  simp [codeFinset]

/-- Master `SetCorr` lemma for `mkOwnedPremCode`: whenever `siteIdxs` encodes `A` and `w₀` is the
unique open owned wire of `(A, boundaryLegs A)`, `mkOwnedPremCode` encodes `ownedInput (A, boundaryLegs A)`. -/
private lemma setCorr_mkOwnedPremCode (L : BinaryLCS)
    (A : Finset (ThreeCycleSite L)) (siteIdxs : List ℕ) (w₀ : ThreeCycleWire L) (w₀_val : ℕ)
    (hw₀ : (wireEquivFin L w₀).val = w₀_val)
    (hSite : ∀ e : ThreeCycleSite L, (siteEquivFin L e).val ∈ siteIdxs ↔ e ∈ A)
    (hOpen : ∀ w : ThreeCycleWire L,
      (w ∈ boundaryLegs (threeCycleInc L) A ∧ threeCycleOwner L w ∈ A) ↔ w = w₀) :
    SetCorr (ownedVEquivFin L)
      (ownedInput (threeCycleOwner L) (boundaryPrem L A)).1
      (codeFinset (2 * (3 + 6 * (L.symCount - 1)))
        (mkOwnedPremCode (3 + 6 * (L.symCount - 1)) w₀_val siteIdxs).1) ∧
    SetCorr (ownedVEquivFin L)
      (ownedInput (threeCycleOwner L) (boundaryPrem L A)).2
      (codeFinset (2 * (3 + 6 * (L.symCount - 1)))
        (mkOwnedPremCode (3 + 6 * (L.symCount - 1)) w₀_val siteIdxs).2) := by
  subst hw₀
  have hW0Lt : (wireEquivFin L w₀).val < 3 + 6 * (L.symCount - 1) := (wireEquivFin L w₀).isLt
  constructor
  · intro x
    rw [mem_codeFinset_iff]
    simp only [mkOwnedPremCode, ownedInput, boundaryPrem, List.mem_cons, List.mem_map, mem_ownedJ_iff]
    cases x with
    | inl e =>
      dsimp only [ownedVEquivFin, Equiv.coe_fn_mk]
      have hne : (3 + 6 * (L.symCount - 1)) + (siteEquivFin L e).val ≠ (wireEquivFin L w₀).val := by omega
      simp only [hne, false_or]
      constructor
      · rintro ⟨k, hk, hEq⟩
        have hkEq : k = (siteEquivFin L e).val := by omega
        exact (hSite e).mp (hkEq ▸ hk)
      · intro he
        exact ⟨(siteEquivFin L e).val, (hSite e).mpr he, rfl⟩
    | inr w =>
      dsimp only [ownedVEquivFin, Equiv.coe_fn_mk]
      have hNotMap : ¬ ∃ k ∈ siteIdxs, (3 + 6 * (L.symCount - 1)) + k = (wireEquivFin L w).val := by
        rintro ⟨k, _, hEq⟩; have := (wireEquivFin L w).isLt; omega
      simp only [hNotMap, or_false, hOpen w]
      exact ⟨fun h => (wireEquivFin L).injective (Fin.ext h), fun h => by rw [h]⟩
  · intro x
    rw [mem_codeFinset_iff]
    simp only [mkOwnedPremCode, ownedInput, boundaryPrem, Finset.mem_sdiff, Finset.mem_univ,
      true_and, mem_ownedP_iff, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    cases x with
    | inl e =>
      dsimp only [ownedVEquivFin, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨k, ⟨hkLt, hkNot⟩, hEq | hEq⟩
        · omega
        · have hkEq : k = (siteEquivFin L e).val := by omega
          exact fun he => hkNot (hkEq ▸ (hSite e).mpr he)
      · intro heNot
        refine ⟨(siteEquivFin L e).val, ⟨(siteEquivFin L e).isLt,
          fun hmem => heNot ((hSite e).mp hmem)⟩, Or.inr rfl⟩
    | inr w =>
      dsimp only [ownedVEquivFin, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨k, ⟨hkLt, hkNot⟩, hEq | hEq⟩
        · intro hwA
          have hmem := (hSite (threeCycleOwner L w)).mpr hwA
          rw [siteEquivFin_threeCycleOwner] at hmem
          exact hkNot (hEq.symm ▸ hmem)
        · have := (wireEquivFin L w).isLt; omega
      · intro hwNot
        refine ⟨(wireEquivFin L w).val, ⟨(wireEquivFin L w).isLt, fun hmem => ?_⟩, Or.inl rfl⟩
        rw [← siteEquivFin_threeCycleOwner] at hmem
        exact hwNot ((hSite (threeCycleOwner L w)).mp hmem)

private lemma hubSingleton_openOwned (L : BinaryLCS) (i : Fin 3) (w : ThreeCycleWire L) :
    (w ∈ boundaryLegs (threeCycleInc L) ({.hub i} : Finset (ThreeCycleSite L)) ∧
      threeCycleOwner L w ∈ ({.hub i} : Finset (ThreeCycleSite L))) ↔ w = .cyc i := by
  rw [boundaryLegs_hubSingleton, Finset.mem_singleton]
  cases w with
  | cyc j =>
    simp only [threeCycleOwner, ThreeCycleSite.hub.injEq, ThreeCycleWire.cyc.injEq]
    constructor
    · exact And.right
    · rintro rfl; exact ⟨cyc_mem_threeCycleInc_hub.mpr (Or.inr rfl), rfl⟩
  | leaf j ℓ =>
    simp [threeCycleOwner]

private lemma starSites_openOwned (L : BinaryLCS) (i : Fin 3) (F : Finset (HubLeaf L i))
    (w : ThreeCycleWire L) :
    (w ∈ boundaryLegs (threeCycleInc L) (starSites L i F) ∧
      threeCycleOwner L w ∈ starSites L i F) ↔ w = .cyc i := by
  rw [mem_boundaryLegs_starSites_iff]
  cases w with
  | cyc j =>
    simp only [threeCycleOwner, hub_mem_starSites_iff, ThreeCycleWire.cyc.injEq]
    constructor
    · exact And.right
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), rfl⟩
  | leaf j ℓ =>
    simp only [threeCycleOwner, leaf_mem_starSites_iff, reduceCtorEq, false_or, iff_false, not_and]
    rintro ⟨ℓ', hℓ'Not, hEq⟩ ⟨hji, hℓF⟩
    cases hEq
    exact hℓ'Not hℓF

private lemma doubleStarSites_openOwned (L : BinaryLCS) (i : Fin 3)
    (F₁ : Finset (HubLeaf L i)) (F₂ : Finset (HubLeaf L (i + 1))) (w : ThreeCycleWire L) :
    (w ∈ boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) ∧
      threeCycleOwner L w ∈ doubleStarSites L i F₁ F₂) ↔ w = .cyc (i + 1) := by
  rw [mem_boundaryLegs_doubleStarSites_iff]
  cases w with
  | cyc j =>
    simp only [threeCycleOwner, doubleStarSites, Finset.mem_union, hub_mem_starSites_iff,
      ThreeCycleWire.cyc.injEq, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨h1 | h2, h3 | h4⟩
      · cases h1; exfalso; fin_cases i <;> exact absurd h3 (by decide)
      · cases h1; exfalso; fin_cases i <;> exact absurd h4 (by decide)
      · exact h2
      · exact h2
    · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
  | leaf j ℓ =>
    simp only [threeCycleOwner, doubleStarSites, Finset.mem_union, leaf_mem_starSites_iff,
      reduceCtorEq, false_or, iff_false, not_and]
    rintro (⟨ℓ', hℓ'Not, hEq⟩ | ⟨ℓ', hℓ'Not, hEq⟩) (⟨h1, hℓF⟩ | ⟨h2, hℓF⟩)
    · cases hEq; exact hℓ'Not hℓF
    · cases hEq; fin_cases i <;> exact absurd h2 (by decide)
    · cases hEq; fin_cases i <;> exact absurd h1 (by decide)
    · cases hEq; exact hℓ'Not hℓF

private lemma clampSym_eq_toSym_val (L : BinaryLCS) (k : ℕ) :
    clampSym L.symCount k = (L.toSym k).val := by
  unfold clampSym BinaryLCS.toSym
  split_ifs <;> rfl

private lemma mem_relListNat_iff (c : BinaryLCSCode) (a b cc d : ℕ) :
    (a, b, cc, d) ∈ relListNat c ↔
      ∃ r ∈ c.toLCS.relSet, r.1.val = a ∧ r.2.1.val = b ∧ r.2.2.1.val = cc ∧ r.2.2.2.val = d := by
  set L := c.toLCS
  have hn : max 4 (c.1 + 2) = L.symCount := rfl
  unfold relListNat BinaryLCS.relSet BinaryLCS.relList
  simp only [hn, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · intro h
    rcases h with ((⟨s, ⟨hsLt, hsNe0⟩, h1 | h2⟩) | ⟨s, ⟨hsLt, hsNe0, hsNe1⟩, h1⟩) | ⟨con, hcon, hrel⟩
    · rcases h1 with ⟨ha, hb, hcc, hd⟩
      refine ⟨(symE L, ⟨s, hsLt⟩, ⟨s, hsLt⟩, symE L), ?_, ha.symm, hb.symm, hcc.symm, hd.symm⟩
      exact Or.inl (Or.inl ⟨⟨s, hsLt⟩, fun h => hsNe0 (congrArg Fin.val h), Or.inl rfl⟩)
    · rcases h2 with ⟨ha, hb, hcc, hd⟩
      refine ⟨(⟨s, hsLt⟩, ⟨s, hsLt⟩, symE L, symE L), ?_, ha.symm, hb.symm, hcc.symm, hd.symm⟩
      exact Or.inl (Or.inl ⟨⟨s, hsLt⟩, fun h => hsNe0 (congrArg Fin.val h), Or.inr rfl⟩)
    · rcases h1 with ⟨ha, hb, hcc, hd⟩
      refine ⟨(symJ L, ⟨s, hsLt⟩, ⟨s, hsLt⟩, symJ L), ?_, ha, hb, hcc, hd⟩
      exact Or.inl (Or.inr ⟨⟨s, hsLt⟩,
        ⟨fun h => hsNe0 (congrArg Fin.val h), fun h => hsNe1 (congrArg Fin.val h)⟩, rfl⟩)
    · have hcon' : con ∈ L.constraints := hcon
      have hjVal : (if con.2.2.2 = true then (1 : ℕ) else 0) =
          (if con.2.2.2 = true then symJ L else symE L).val := by cases con.2.2.2 <;> rfl
      rcases hrel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                       ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨(L.toSym con.1, L.toSym con.2.1, L.toSym con.2.1, L.toSym con.1),
          Or.inr ⟨con, hcon', Or.inl rfl⟩,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm⟩
      · exact ⟨(L.toSym con.1, L.toSym con.2.2.1, L.toSym con.2.2.1, L.toSym con.1),
          Or.inr ⟨con, hcon', Or.inr (Or.inl rfl)⟩,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm⟩
      · exact ⟨(L.toSym con.2.1, L.toSym con.2.2.1, L.toSym con.2.2.1, L.toSym con.2.1),
          Or.inr ⟨con, hcon', Or.inr (Or.inr (Or.inl rfl))⟩,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm⟩
      · exact ⟨(L.toSym con.1, L.toSym con.2.1, L.toSym con.2.2.1,
            if con.2.2.2 = true then symJ L else symE L),
          Or.inr ⟨con, hcon', Or.inr (Or.inr (Or.inr rfl))⟩,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm,
          (clampSym_eq_toSym_val L _).symm, hjVal.symm⟩
  · rintro ⟨⟨sa, sb, sc, sd⟩, hr, rfl, rfl, rfl, rfl⟩
    rcases hr with ((⟨s, hs, (h1 | h2)⟩) | ⟨s, ⟨hsE, hsJ⟩, h1⟩) | ⟨con, hcon, hrel⟩
    · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
      exact Or.inl (Or.inl ⟨sb.val, ⟨sb.isLt, fun h => hs (Fin.ext h)⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
    · rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
      exact Or.inl (Or.inl ⟨sa.val, ⟨sa.isLt, fun h => hs (Fin.ext h)⟩, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩)
    · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
      exact Or.inl (Or.inr ⟨sb.val, ⟨sb.isLt, fun h => hsE (Fin.ext h), fun h => hsJ (Fin.ext h)⟩,
        ⟨rfl, rfl, rfl, rfl⟩⟩)
    · right
      refine ⟨con, hcon, ?_⟩
      have hjVal : (if con.2.2.2 = true then symJ L else symE L).val =
          (if con.2.2.2 = true then (1 : ℕ) else 0) := by cases con.2.2.2 <;> rfl
      rcases hrel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                       ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl ⟨(clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm⟩
      · exact Or.inr (Or.inl ⟨(clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨(clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm,
          (clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(clampSym_eq_toSym_val L _).symm, (clampSym_eq_toSym_val L _).symm,
          (clampSym_eq_toSym_val L _).symm, hjVal⟩))

/-- **Full Semantic Transport (`slofstraToPGCode_iso`):**
`(slofstraToPGCode c).toInstance` is isomorphic along `slofstraToPGCode_graphIso c` to the
two-layer owned-incidence ADMG instance of `(threeCycleInc c.toLCS, threeCyclePrem c.toLCS)`. -/
theorem slofstraToPGCode_iso (c : BinaryLCSCode) :
    let L := c.toLCS
    let i := slofstraToPGCode_graphIso c
    let 𝒟 := (threeCyclePrem L).image (ownedInput (threeCycleOwner L))
    let X := ownedTarget (ThreeCycleSite L) (ThreeCycleWire L)
    let Y : Finset (OwnedV (ThreeCycleSite L) (ThreeCycleWire L)) := ∅
    (∀ p' ∈ (slofstraToPGCode c).toInstance.𝒟,
      ∃ p ∈ 𝒟, SetCorr i.eV p.1 p'.1 ∧ SetCorr i.eV p.2 p'.2) ∧
    (∀ p ∈ 𝒟,
      ∃ p' ∈ (slofstraToPGCode c).toInstance.𝒟, SetCorr i.eV p.1 p'.1 ∧ SetCorr i.eV p.2 p'.2) ∧
    SetCorr i.eV X (slofstraToPGCode c).toInstance.X ∧
    SetCorr i.eV Y (slofstraToPGCode c).toInstance.Y := by
  let L := c.toLCS
  let n := L.symCount
  let N := 3 + 6 * (n - 1)
  have hn : max 4 (c.1 + 2) = n := rfl
  have hSiteHub : ∀ (i : Fin 3) (e : ThreeCycleSite L),
      (siteEquivFin L e).val ∈ [i.val] ↔ e ∈ ({.hub i} : Finset (ThreeCycleSite L)) := by
    intro i e
    simp only [List.mem_singleton, Finset.mem_singleton]
    exact ⟨fun h => (siteEquivFin L).injective (Fin.ext h), fun h => by subst h; rfl⟩
  have hHubCorr := fun i : Fin 3 =>
    setCorr_mkOwnedPremCode L ({.hub i} : Finset (ThreeCycleSite L)) [i.val] (.cyc i) i.val
      (wireEquivFin_cyc_val L i) (hSiteHub i) (by intro w; exact hubSingleton_openOwned L i w)
  have hEqCorr := fun (i : Fin 3) (s : Sym L) =>
    setCorr_mkOwnedPremCode L (starSites L i (flipLeaves L i s s))
      (starSiteIdxs n i.val s.val s.val) (.cyc i) i.val (wireEquivFin_cyc_val L i)
      (mem_starSiteIdxs_iff L i s s) (by intro w; exact starSites_openOwned L i _ w)
  have hDoubleCorr := fun (i : Fin 3) (a cc b d : Sym L) =>
    setCorr_mkOwnedPremCode L
      (doubleStarSites L i (flipLeaves L i a cc) (flipLeaves L (i + 1) b d))
      (doubleStarSiteIdxs n i.val a.val cc.val b.val d.val) (.cyc (i + 1)) (i + 1).val
      (wireEquivFin_cyc_val L (i + 1))
      (mem_doubleStarSiteIdxs_iff L i a cc b d) (by intro w; exact doubleStarSites_openOwned L i _ _ w)
  have hMemCodeD : ∀ q : List ℕ × List ℕ, q ∈ slofstraPrems c →
      (codeFinset (2 * N) q.1, codeFinset (2 * N) q.2) ∈ (slofstraToPGCode c).toInstance.𝒟 := by
    intro q hq
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Every coded premise comes from `threeCyclePrem L`
    intro p' hp'
    rcases List.mem_map.mp (List.mem_toFinset.mp hp') with ⟨q, hq, rfl⟩
    change q ∈ slofstraPrems c at hq
    unfold slofstraPrems at hq
    simp only [hn, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hq
    rcases hq with ((((⟨i, hi, rfl⟩ | ⟨i, hi, s, hsLt, rfl⟩) | ⟨⟨a, b, cc, d⟩, hr, rfl⟩) |
                     ⟨s, ⟨hsLt, hsNe0⟩, rfl⟩) | ⟨s, ⟨hsLt, hsNe0⟩, rfl⟩)
    · have hiLt : i < 3 := by rcases hi with rfl | rfl | rfl <;> omega
      let i' : Fin 3 := ⟨i, hiLt⟩
      refine ⟨ownedInput (threeCycleOwner L) (boundaryPrem L {.hub i'}), ?_, ?_⟩
      · exact Finset.mem_image_of_mem _ (by
          unfold threeCyclePrem; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i', rfl⟩))))
      · exact hHubCorr i'
    · have hiLt : i < 3 := by rcases hi with rfl | rfl | rfl <;> omega
      let i' : Fin 3 := ⟨i, hiLt⟩
      let s' : Sym L := ⟨s, hsLt⟩
      refine ⟨ownedInput (threeCycleOwner L) (boundaryPrem L (starSites L i' (flipLeaves L i' s' s'))),
        ?_, hEqCorr i' s'⟩
      exact Finset.mem_image_of_mem _ (by
        unfold threeCyclePrem
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(i', s'), rfl⟩))))
    · obtain ⟨r, hrSet, rfl, rfl, rfl, rfl⟩ := (mem_relListNat_iff c a b cc d).mp hr
      refine ⟨ownedInput (threeCycleOwner L) (boundaryPrem L
        (doubleStarSites L 0 (flipLeaves L 0 r.1 r.2.2.1) (flipLeaves L 1 r.2.1 r.2.2.2))),
        ?_, hDoubleCorr 0 r.1 r.2.2.1 r.2.1 r.2.2.2⟩
      exact Finset.mem_image_of_mem _ (by
        unfold threeCyclePrem
        simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl (Or.inr ⟨r, hrSet, rfl⟩)))
    · let s' : Sym L := ⟨s, hsLt⟩
      refine ⟨ownedInput (threeCycleOwner L) (boundaryPrem L
        (doubleStarSites L 1 (flipLeaves L 1 (symE L) s') (flipLeaves L 2 s' (symE L)))),
        ?_, hDoubleCorr 1 (symE L) s' s' (symE L)⟩
      exact Finset.mem_image_of_mem _ (by
        unfold threeCyclePrem
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨s', fun h => hsNe0 (congrArg Fin.val h), rfl⟩))
    · let s' : Sym L := ⟨s, hsLt⟩
      refine ⟨ownedInput (threeCycleOwner L) (boundaryPrem L
        (doubleStarSites L 2 (flipLeaves L 2 (symE L) s') (flipLeaves L 0 s' (symE L)))),
        ?_, hDoubleCorr 2 (symE L) s' s' (symE L)⟩
      exact Finset.mem_image_of_mem _ (by
        unfold threeCyclePrem
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨s', fun h => hsNe0 (congrArg Fin.val h), rfl⟩)
  · -- Every premise of `threeCyclePrem L` appears in `(slofstraToPGCode c).toInstance.𝒟`
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    unfold threeCyclePrem at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and] at hq
    rcases hq with ((((⟨i, rfl⟩ | ⟨⟨i, s⟩, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨s, hsNe, rfl⟩) | ⟨s, hsNe, rfl⟩)
    · refine ⟨_, hMemCodeD (mkOwnedPremCode N i.val [i.val]) ?_, hHubCorr i⟩
      unfold slofstraPrems
      simp only [hn, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i.val, by fin_cases i <;> simp, rfl⟩)))
    · refine ⟨_, hMemCodeD (mkOwnedPremCode N i.val (starSiteIdxs n i.val s.val s.val)) ?_, hEqCorr i s⟩
      unfold slofstraPrems
      simp only [hn, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i.val, by fin_cases i <;> simp, s.val, s.isLt, rfl⟩)))
    · refine ⟨_, hMemCodeD (mkOwnedPremCode N 1
        (doubleStarSiteIdxs n 0 r.1.val r.2.2.1.val r.2.1.val r.2.2.2.val)) ?_,
        hDoubleCorr 0 r.1 r.2.2.1 r.2.1 r.2.2.2⟩
      unfold slofstraPrems
      simp only [hn, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨(r.1.val, r.2.1.val, r.2.2.1.val, r.2.2.2.val),
        (mem_relListNat_iff c _ _ _ _).mpr ⟨r, hr, rfl, rfl, rfl, rfl⟩, rfl⟩))
    · refine ⟨_, hMemCodeD (mkOwnedPremCode N 2
        (doubleStarSiteIdxs n 1 0 s.val s.val 0)) ?_, hDoubleCorr 1 (symE L) s s (symE L)⟩
      unfold slofstraPrems
      simp only [hn, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact Or.inl (Or.inr ⟨s.val, ⟨s.isLt, fun h => hsNe (Fin.ext h)⟩, rfl⟩)
    · refine ⟨_, hMemCodeD (mkOwnedPremCode N 0
        (doubleStarSiteIdxs n 2 0 s.val s.val 0)) ?_, hDoubleCorr 2 (symE L) s s (symE L)⟩
      unfold slofstraPrems
      simp only [hn, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact Or.inr ⟨s.val, ⟨s.isLt, fun h => hsNe (Fin.ext h)⟩, rfl⟩
  · -- Target `X = ownedTarget` ↔ `slofstraTargetX n`
    intro x
    show (ownedVEquivFin L x) ∈ codeFinset (2 * N) (slofstraTargetX n) ↔
      x ∈ ownedTarget (ThreeCycleSite L) (ThreeCycleWire L)
    simp only [codeFinset, Finset.mem_filter, Finset.mem_univ, true_and, slofstraTargetX,
      List.mem_map, List.mem_range, ownedTarget, Finset.mem_image]
    cases x with
    | inl e =>
      dsimp only [ownedVEquivFin, Equiv.coe_fn_mk]
      exact ⟨fun _ => ⟨e, rfl⟩, fun _ => ⟨(siteEquivFin L e).val, (siteEquivFin L e).isLt, rfl⟩⟩
    | inr w =>
      dsimp only [ownedVEquivFin, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨k, _, hEq⟩; have := (wireEquivFin L w).isLt; omega
      · rintro ⟨_, h⟩; exact nomatch h
  · -- Intervention set `Y = ∅` ↔ `[]`
    intro x
    show (ownedVEquivFin L x) ∈ codeFinset (2 * N) [] ↔ x ∈ (∅ : Finset _)
    simp [codeFinset]

/-- The two-layer owned-incidence ADMG of `c.toLCS` packaged directly as a `PGInstance`
via `SemiMarkovianGraph.map` along `ownedVEquivFin` and `wireEquivFin`. -/
def threeCycleOwnedPGInstance (c : BinaryLCSCode) : PGInstance :=
  let L := c.toLCS
  let N := 3 + 6 * (L.symCount - 1)
  { n := 2 * N
    m := N
    G := (ownedIncidenceADMG (threeCycleInc L) (threeCycleOwner L)).map
           (ownedVEquivFin L) (wireEquivFin L)
    𝒟 := ((threeCyclePrem L).image (ownedInput (threeCycleOwner L))).image
           (fun p => (p.1.map (ownedVEquivFin L).toEmbedding,
                      p.2.map (ownedVEquivFin L).toEmbedding))
    X := (ownedTarget (ThreeCycleSite L) (ThreeCycleWire L)).map (ownedVEquivFin L).toEmbedding
    Y := ∅ }

/-- Explicit `TCCodeCoverage.InstIso` between `threeCycleOwnedPGInstance c` and
`(slofstraToPGCode c).toInstance`. -/
theorem slofstraToPGCode_instIso (c : BinaryLCSCode) :
    InstIso (threeCycleOwnedPGInstance c) (slofstraToPGCode c).toInstance := by
  let i0 : GraphIso
      (ownedIncidenceADMG (threeCycleInc c.toLCS) (threeCycleOwner c.toLCS))
      (threeCycleOwnedPGInstance c).G :=
    (ownedIncidenceADMG (threeCycleInc c.toLCS) (threeCycleOwner c.toLCS)).mapIso
      (ownedVEquivFin c.toLCS) (wireEquivFin c.toLCS)
  let i1 := slofstraToPGCode_graphIso c
  obtain ⟨hD1, hD2, hX, hY⟩ := slofstraToPGCode_iso c
  let iComp : GraphIso (threeCycleOwnedPGInstance c).G (slofstraToPGCode c).toInstance.G :=
    { eV := i0.eV.symm.trans i1.eV
      eU := i0.eU.symm.trans i1.eU
      dir_iff := fun a b => (i1.dir_iff (i0.eV.symm a) (i0.eV.symm b)).trans (i0.symm.dir_iff a b)
      child₁ := fun u => (i1.child₁ (i0.eU.symm u)).trans (congrArg i1.eV (i0.symm.child₁ u))
      child₂ := fun u => (i1.child₂ (i0.eU.symm u)).trans (congrArg i1.eV (i0.symm.child₂ u)) }
  have hMapCorr : ∀ (S : Finset (OwnedV (ThreeCycleSite c.toLCS) (ThreeCycleWire c.toLCS)))
      (S' : Finset (Fin (slofstraToPGCode c).toInstance.n)),
      SetCorr i1.eV S S' →
      SetCorr iComp.eV (S.map i0.eV.toEmbedding) S' := by
    intro S S' hS a
    obtain ⟨v, rfl⟩ := i0.eV.surjective a
    change i1.eV (i0.eV.symm (i0.eV v)) ∈ S' ↔ i0.eV v ∈ S.map i0.eV.toEmbedding
    rw [Equiv.symm_apply_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact hS v
  refine ⟨iComp, ?_, ?_, hMapCorr _ _ hX, ?_⟩
  · intro p' hp'
    obtain ⟨p, hp, h1, h2⟩ := hD1 p' hp'
    exact ⟨(p.1.map i0.eV.toEmbedding, p.2.map i0.eV.toEmbedding),
      Finset.mem_image_of_mem _ hp, hMapCorr _ _ h1, hMapCorr _ _ h2⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨p', hp', h1, h2⟩ := hD2 q hq
    exact ⟨p', hp', hMapCorr _ _ h1, hMapCorr _ _ h2⟩
  · have hEmpty : (∅ : Finset (OwnedV (ThreeCycleSite c.toLCS) (ThreeCycleWire c.toLCS))).map
        i0.eV.toEmbedding = (threeCycleOwnedPGInstance c).Y := by
      simp [threeCycleOwnedPGInstance]
    rw [← hEmpty]
    exact hMapCorr ∅ _ hY

/-- **Exact Semantic Equivalence (`slofstra_iff_pgIdentifiableCode`):**
`SlofstraFiniteDimTrivial c ↔ PGIdentifiableCode (slofstraToPGCode c)` for EVERY `c : BinaryLCSCode`! -/
theorem slofstra_iff_pgIdentifiableCode (c : BinaryLCSCode) :
    SlofstraFiniteDimTrivial c ↔ PGIdentifiableCode (slofstraToPGCode c) := by
  obtain ⟨hD1, hD2, hX, hY⟩ := slofstraToPGCode_iso c
  have hIso : PGIdentifiableCode (slofstraToPGCode c) ↔
      PGIdentifiable
        (ownedIncidenceADMG (threeCycleInc c.toLCS) (threeCycleOwner c.toLCS))
        ((threeCyclePrem c.toLCS).image (ownedInput (threeCycleOwner c.toLCS)))
        (ownedTarget (ThreeCycleSite c.toLCS) (ThreeCycleWire c.toLCS)) ∅ :=
    PGIdentifiable_iff_of_iso (slofstraToPGCode_graphIso c) hD1 hD2 hX hY
  exact (threeCycle_ownedPG_iff_slofstra_complex c.toLCS).symm.trans hIso.symm

/-- Real-representation form of the exact semantic equivalence. -/
theorem slofstra_real_iff_pgIdentifiableCode (c : BinaryLCSCode) :
    SlofstraFiniteDimTrivialK ℝ c.toLCS ↔ PGIdentifiableCode (slofstraToPGCode c) :=
  (slofstraFiniteDimTrivial_iff_real c).symm.trans (slofstra_iff_pgIdentifiableCode c)

end SemanticEquivalence

/-! ==========================================================================
## Part 4 — Crown-Jewel Goal 2B, Gödel Incompleteness, & No Computable Cutoff
========================================================================== -/

section CrownJewelTheorems

/-- Bounded-domain identifiability of a coded instance `c` at uniform domain cardinality `B + 1`
(equivalently, on all finite domains of per-variable cardinality `≤ B + 1` by `PGIdentifiableFixed_anti`). -/
def PGIdentifiableBounded (c : PGCode) (B : ℕ) : Prop :=
  PGIdentifiableFixed c.toInstance.G (fun _ => B + 1) (fun _ => Nat.succ_pos B)
    c.toInstance.𝒟 c.toInstance.X c.toInstance.Y

theorem pgIdentifiableBounded_iff_forall_le (c : PGCode) (B : ℕ) :
    PGIdentifiableBounded c B ↔
      ∀ (d : Fin c.toInstance.n → ℕ) (hd : ∀ v, 1 ≤ d v), (∀ v, d v ≤ B + 1) →
        PGIdentifiableFixed c.toInstance.G d hd c.toInstance.𝒟 c.toInstance.X c.toInstance.Y := by
  constructor
  · intro h d hd hle
    exact PGIdentifiableFixed_anti hd (fun _ => Nat.succ_pos B) hle h
  · intro hall
    exact hall (fun _ => B + 1) (fun _ => Nat.succ_pos B) (fun _ => le_refl _)

/-- **Crown Jewel 1 — Explicit Many-One Reduction (`slofstra_manyOneReducible_pgIdentifiableCode`):**
`SlofstraFiniteDimTrivial ≤₀ PGIdentifiableCode` via the primitive-recursive compiler `slofstraToPGCode`. -/
theorem slofstra_manyOneReducible_pgIdentifiableCode :
    SlofstraFiniteDimTrivial ≤₀ PGIdentifiableCode :=
  ⟨slofstraToPGCode, slofstraToPGCode_computable, slofstra_iff_pgIdentifiableCode⟩

/-- **Crown Jewel 2 — Goal 2B (`goal2B_of_slofstra`):**
Non-computability of finite-dimensional triviality for binary LCS solution groups directly implies
`TCUndecidabilityReduction.Goal2B` (`¬ ComputablePred PGIdentifiableCode`). -/
theorem goal2B_of_slofstra (hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial) :
    TCUndecidabilityReduction.Goal2B :=
  goal2B_of_reduction slofstraToPGCode slofstraToPGCode_computable
    slofstra_iff_pgIdentifiableCode hSlofstra

/-- **Crown Jewel 3 — Gödel Incompleteness (`godel_incompleteness_of_slofstra`):**
Relative to a computable Tarski–Seidenberg procedure `T : TSOracle`, under `hSlofstra`, every
sound r.e. proof calculus `C : SoundRECalculus` misses some identifiable `PGCode`. -/
theorem godel_incompleteness_of_slofstra (T : TSOracle)
    (hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial) (C : SoundRECalculus) :
    ∃ c : PGCode, PGIdentifiableCode c ∧ ¬ C.Provable c := by
  obtain ⟨c, hID, hfalse⟩ := godel_incompleteness_of_goal2B T (goal2B_of_slofstra hSlofstra) C
  refine ⟨c, hID, ?_⟩
  rintro ⟨code, hcode⟩
  rw [hfalse code] at hcode
  cases hcode

/-- Checker-level form of Gödel incompleteness (matching `godel_incompleteness_of_goal2B`). -/
theorem godel_incompleteness_check_of_slofstra (T : TSOracle)
    (hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial) (C : SoundRECalculus) :
    ∃ c : PGCode, PGIdentifiableCode c ∧ ∀ code : ℕ, C.check c code = false :=
  godel_incompleteness_of_goal2B T (goal2B_of_slofstra hSlofstra) C

/-- **Crown Jewel 4 — No Computable Dimension Cutoff (`no_computable_cutoff_of_slofstra`):**
Relative to a computable Tarski–Seidenberg procedure `T : TSOracle`, under `hSlofstra`, there is NO
computable domain-size cutoff `D : PGCode → ℕ` reducing all-finite-domain identifiability to
bounded-domain identifiability `PGIdentifiableBounded c (D c)`. -/
theorem no_computable_cutoff_of_slofstra (T : TSOracle)
    (hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial) :
    ¬ ∃ D : PGCode → ℕ, Computable D ∧
      (∀ c : PGCode, PGIdentifiableCode c ↔ PGIdentifiableBounded c (D c)) := by
  rintro ⟨D, hD, hiff⟩
  have hDelta : IsDelta01 PGIdentifiableCode :=
    PGIdentifiable_decidable_of_uniform_cutoff T D hD (fun c hb => (hiff c).mpr hb)
  exact (goal2B_iff_not_isDelta01.mp (goal2B_of_slofstra hSlofstra)) hDelta

/-- Stronger form: not even a non-computable cutoff `bound` pointwise dominated by a computable
function `B` can exist (via `PGIdentifiable_decidable_of_uniform_cutoff_le`). -/
theorem no_computable_upper_bound_cutoff_of_slofstra (T : TSOracle)
    (hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial) :
    ¬ ∃ (bound B : PGCode → ℕ), Computable B ∧ (∀ c : PGCode, bound c ≤ B c) ∧
      (∀ c : PGCode, PGIdentifiableBounded c (bound c) → PGIdentifiableCode c) := by
  rintro ⟨bound, B, hB, hle, hcut⟩
  have hDelta : IsDelta01 PGIdentifiableCode :=
    PGIdentifiable_decidable_of_uniform_cutoff_le T bound B hB hle hcut
  exact (goal2B_iff_not_isDelta01.mp (goal2B_of_slofstra hSlofstra)) hDelta

end CrownJewelTheorems

end Goal2BPGCodeReduction
end R21
end Causality
