import Causality.TCTwoPortNoGoAndAbelianCompiler
import Causality.TCCycleDichotomyAndNestedMarkov

/-!
# Multi-Incidence Two-Port No-Go Dichotomy, Sharp `d = 2` Cutoff on `Θ(1,2,2)`, Signed Grid-Walk Criterion on `C₃ ∨ C₄`, and Synchronized Parallel-Path `Θ`-Reduction
(`TCMultiPortNoGoAndTheta122`)

## Part 1 — Multi-Incidence Two-Port Matrix-Pair Dichotomy & Sharpness Counterexamples
- `erasePorts`, `MultiIncidenceTwoPort`: extends Module #129's `SingleIncidenceTwoPort` to arbitrary
  port multiplicities inside `S`, requiring port-deleted connectivity of `S` and of every contained
  premise `p.1 ⊆ S`.
- `multiPort_null_pair_universal` & `multiPort_matrixPair_dichotomy`: over **ANY** field `K`,
  either every premise-satisfying pair has `twoPortMat T₁ = twoPortMat T₂`, or for every `r : ℕ`,
  every `X Y : Matrix (Fin r) (Fin r) K`, and every separating twin `(T₁, T₂)`, there is an
  enlarged-domain separating twin preserving the exact target difference with `S`-readout matrices
  `Matrix.fromBlocks (twoPortMat T₁) 0 0 X` and `Matrix.fromBlocks (twoPortMat T₂) 0 0 Y`.
- `multiPort_no_nontrivial_fullImage_ratio` & `multiPort_no_projective_involution_ratio`:
  no-go corollaries blocking injective ratio decoders and projective involution decoders.
- `sharpness_drop_S_conn` & `sharpness_drop_prem_conn`: independent sharpness counterexamples
  proving that dropping either port-deleted connectivity hypothesis breaks the dichotomy.

## Part 2 — Complete Sharp `d = 2` Cutoff on the 4-Vertex Theta Graph `Θ(1,2,2)`
- `theta122Inc`: 4-vertex, 5-edge theta graph `Θ(1,2,2)` (hubs `0, 1`, midpoints `2, 3`).
- Computable branch-and-bound census (`theta122_checkSubtree_true`, 100% kernel-checked by `decide`,
  zero `native_decide`) classifying all `2¹³ = 8,192` proper connected exact-boundary premise
  families into switches, 2 sliced-cycle families, dyadic/sign characters (`d = 1`), 3 cubic
  characters (rational `d = 2` trace-dual witness), and 6 triangle families (rational `d = 2`
  diagonal witness).
- `theta122_cutoff_real` & `theta122_cutoff_complex`: sharp uniform cutoff `d = 2` over BOTH `ℝ`
  and `ℂ`, for arbitrary singular tensors and arbitrary finite leg dimensions.
- `theta122_sharp`: explicit triangle family `{0,1}, {0,2}, {0,1,2}, {1,2,3}` where `d = 1` entails
  yet `d = 2` separates over BOTH `ℝ` and `ℂ`.

## Part 3 — Signed Grid-Walk Criterion on `C₃ ∨ C₄` & Synchronized Parallel-Path `Θ`-Reduction
- Field-generic `basisTraceK`, `fitting_isComplK`, `GridQuiver`, `GridWalk`, `HasUnitSignedWalk`,
  `AnchoredGridRep`, and **`anchoredGrid_trace_eq_of_unitWalk`**: arbitrary-field, arbitrary-rank
  signed grid-walk trace equality handling arbitrary singular matrices via Fitting decomposition.
- `c3c4Inc`, `c3c4Prem`, `c3c4_unobservedHub_hyperTNEntailsK` & `c3c4_unobservedHub_hyperTNEntails`:
  instantiation on the 6-vertex unobserved-hub, zero-feedback-cut `C₃ ∨ C₄` family.
- `ThetaVert`, `ThetaLeg`, `thetaParInc`, `zipNet`, `unzipNet`, `theta_parallelPath_entailsK_iff`,
  and **`theta_parallelPath_entails_iff`**: synchronized two-arm `Θ`-graph reduction to a single
  cycle `C_{k+m+2}`, yielding an exact `HyperTNEntails ↔ HasUnitWindingComp` dichotomy via Module
  #120's `cycle_openArc_hyperTNEntails_iff`.
-/

namespace Causality.TCMultiPortNoGoAndTheta122

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCDegree2Realification
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTwoPortNoGoAndAbelianCompiler

set_option autoImplicit false

/-! ==========================================================================
## Section 0 — Computable Branch-and-Bound Census for `Θ(1,2,2)` (No `Classical`!)
========================================================================== -/

section Theta122ComputableCensus

/-- The 13 proper connected 4-bit vertex masks on `Θ(1,2,2)` (all nonempty proper masks except
the disconnected pair `12 = {2, 3}`). -/
def scopeMask13 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 3
  | 5 => 5
  | 6 => 9
  | 7 => 6
  | 8 => 10
  | 9 => 7
  | 10 => 11
  | 11 => 13
  | 12 => 14
  | _ => 0

/-- Build a 13-bit mask of all indices `j < 13` whose 4-bit scope mask satisfies `pred`. -/
def mask13OfLoop (pred : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let acc' := if pred (scopeMask13 j) then acc ||| (1 <<< j) else acc
    mask13OfLoop pred j acc'

def mask13Of (pred : Nat → Bool) : Nat :=
  mask13OfLoop pred 13 0

/-- Signed sum of 4 integer weights over vertices in 4-bit mask `s`. -/
def maskSumInt (v0 v1 v2 v3 : Int) (s : Nat) : Int :=
  (if (s &&& 1) == 1 then v0 else 0) +
  (if ((s >>> 1) &&& 1) == 1 then v1 else 0) +
  (if ((s >>> 2) &&& 1) == 1 then v2 else 0) +
  (if ((s >>> 3) &&& 1) == 1 then v3 else 0)

/-- Nonnegative sum of 4 natural weights over vertices in 4-bit mask `s`. -/
def maskSumNat (v0 v1 v2 v3 : Nat) (s : Nat) : Nat :=
  (if (s &&& 1) == 1 then v0 else 0) +
  (if ((s >>> 1) &&& 1) == 1 then v1 else 0) +
  (if ((s >>> 2) &&& 1) == 1 then v2 else 0) +
  (if ((s >>> 3) &&& 1) == 1 then v3 else 0)

/-- Single monochromatic flip step for 4-bit scope `s` on a 16-bit reachability set `seen`. -/
def switchStepLoop (s seen : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | w + 1, acc =>
    let acc' :=
      if ((seen >>> w) &&& 1 == 1) && ((w &&& s == 0) || (w &&& s == s)) then
        acc ||| (1 <<< (w ^^^ s))
      else acc
    switchStepLoop s seen w acc'

/-- Apply one sweep of all scopes active in 13-bit mask `m13`. -/
def switchStepAllLoop (m13 : Nat) : Nat → Nat → Nat
  | 0, seen => seen
  | j + 1, seen =>
    let seen' :=
      if (m13 >>> j) &&& 1 == 1 then
        switchStepLoop (scopeMask13 j) seen 16 seen
      else seen
    switchStepAllLoop m13 j seen'

/-- Fixed-point switch reachability from `0` to `15` (at most 15 rounds, with early exit). -/
def switchReachLoop (m13 : Nat) : Nat → Nat → Bool
  | 0, seen => (seen >>> 15) &&& 1 == 1
  | fuel + 1, seen =>
    if (seen >>> 15) &&& 1 == 1 then true
    else
      let seen' := switchStepAllLoop m13 13 seen
      if seen' == seen then false
      else switchReachLoop m13 fuel seen'

/-- Decidable test whether 13-bit scope family `m13` reaches `15` from `0` via monochromatic flips. -/
def isSwitchEntailing (m13 : Nat) : Bool :=
  switchReachLoop m13 15 1

/-- The two sliced-cycle 4-scope families `{5, 9, 13, 14}` (`6240`) and `{6, 10, 13, 14}` (`6528`). -/
def slicedMask1 : Nat := 6240
def slicedMask2 : Nat := 6528

def isSlicedSuperset (m13 : Nat) : Bool :=
  ((6240 &&& m13) == 6240) || ((6528 &&& m13) == 6528)

def isEntailMask (m13 : Nat) : Bool :=
  if m13 == 0 then false else isSlicedSuperset m13 || isSwitchEntailing m13

/-- Separating certificate kinds covering all 639 non-entailing families on `Θ(1,2,2)`. -/
inductive SepCert where
  | dyadic (v0 v1 v2 v3 : Int)
  | sign (v0 v1 v2 v3 : Nat)
  | cubic (v0 v1 v2 v3 : Nat)
  | triangle (a b c d : Nat)
  deriving DecidableEq

/-- The maximal 13-bit family of scopes preserved by certificate `c`. -/
def SepCert.allowedMask : SepCert → Nat
  | .dyadic v0 v1 v2 v3 => mask13Of (fun s => maskSumInt v0 v1 v2 v3 s == 0)
  | .sign v0 v1 v2 v3 => mask13Of (fun s => maskSumNat v0 v1 v2 v3 s % 2 == 0)
  | .cubic v0 v1 v2 v3 => mask13Of (fun s => maskSumNat v0 v1 v2 v3 s % 3 == 0)
  | .triangle a b c d =>
    let mA := 1 <<< a
    let mB := 1 <<< b
    let mC := 1 <<< c
    let mD := 1 <<< d
    mask13Of (fun s =>
      s == (mA ||| mB) || s == (mA ||| mC) ||
      s == (mA ||| mB ||| mC) || s == (mB ||| mC ||| mD))

/-- First 24 maximal separating certificates on `Θ(1,2,2)`. -/
def sepCertsA : List SepCert :=
  -- 4 weight-1 dyadic characters
  [ .dyadic 1 0 0 0, .dyadic 0 1 0 0, .dyadic 0 0 1 0, .dyadic 0 0 0 1,
  -- 12 permutations of (1, 1, -1, 0)
    .dyadic 1 1 (-1) 0, .dyadic 1 (-1) 1 0, .dyadic (-1) 1 1 0,
    .dyadic 1 1 0 (-1), .dyadic 1 (-1) 0 1, .dyadic (-1) 1 0 1,
    .dyadic 1 0 1 (-1), .dyadic 1 0 (-1) 1, .dyadic (-1) 0 1 1,
    .dyadic 0 1 1 (-1), .dyadic 0 1 (-1) 1, .dyadic 0 (-1) 1 1,
  -- 4 permutations of (-2, 1, 1, 1)
    .dyadic (-2) 1 1 1, .dyadic 1 (-2) 1 1, .dyadic 1 1 (-2) 1, .dyadic 1 1 1 (-2),
  -- first 4 permutations of (2, 1, -1, -1)
    .dyadic 2 1 (-1) (-1), .dyadic 2 (-1) 1 (-1), .dyadic 2 (-1) (-1) 1,
    .dyadic 1 2 (-1) (-1) ]

/-- Remaining 23 maximal separating certificates on `Θ(1,2,2)`. -/
def sepCertsB : List SepCert :=
  -- remaining 8 permutations of (2, 1, -1, -1)
  [ .dyadic (-1) 2 1 (-1), .dyadic (-1) 2 (-1) 1,
    .dyadic 1 (-1) 2 (-1), .dyadic (-1) 1 2 (-1), .dyadic (-1) (-1) 2 1,
    .dyadic 1 (-1) (-1) 2, .dyadic (-1) 1 (-1) 2, .dyadic (-1) (-1) 1 2,
  -- 2 star dyadic characters
    .dyadic (-1) 1 1 1, .dyadic 1 (-1) 1 1,
  -- 4 weight-3 sign characters
    .sign 0 1 1 1, .sign 1 0 1 1, .sign 1 1 0 1, .sign 1 1 1 0,
  -- 3 cubic characters
    .cubic 1 2 1 1, .cubic 1 2 2 2, .cubic 1 1 1 1,
  -- 6 triangle roles (a, b, c, d)
    .triangle 0 1 2 3, .triangle 1 0 2 3, .triangle 0 1 3 2,
    .triangle 1 0 3 2, .triangle 2 0 1 3, .triangle 3 0 1 2 ]

/-- Explicit list of all 47 maximal separating certificates on `Θ(1,2,2)`. -/
def allSepCerts : List SepCert := sepCertsA ++ sepCertsB

/-- Precomputed 13-bit allowed masks for `sepCertsA` and `sepCertsB` (verified below by `decide`). -/
def sepMasksLitA : List Nat :=
  [ 4494, 2157, 1371, 695,
    6312, 5272, 3128, 6468, 4884, 2644, 5186, 4642, 1634, 3329, 2689, 1921,
    3584, 5632, 6656, 7168,
    2432, 1152, 768, 4192 ]

def sepMasksLitB : List Nat :=
  [ 1056, 576, 4176, 2320, 832, 4144, 2192, 1184,
    112, 400,
    3969, 5730, 6996, 7352,
    2448, 4208, 7680,
    4656, 2704, 5200, 3344, 1696, 1856 ]

def sepMasksLit : List Nat := sepMasksLitA ++ sepMasksLitB

private lemma sepMasksLitA_eq : sepCertsA.map SepCert.allowedMask = sepMasksLitA := by decide
private lemma sepMasksLitB_eq : sepCertsB.map SepCert.allowedMask = sepMasksLitB := by decide

lemma sepMasksLit_eq : allSepCerts.map SepCert.allowedMask = sepMasksLit := by
  unfold allSepCerts sepMasksLit
  rw [List.map_append, sepMasksLitA_eq, sepMasksLitB_eq]

def isSepMask (m13 : Nat) : Bool :=
  sepMasksLit.any (fun cm => (m13 &&& cm) == m13)

/-- Branch-and-bound verifier over all `2^13 = 8,192` 13-bit scope families. -/
def checkSubtree : Nat → Nat → Nat → Bool
  | 0, inc, exc => isEntailMask inc || isSepMask (8191 ^^^ exc)
  | k + 1, inc, exc =>
    if isEntailMask inc then true
    else if decide (k < 7) && isSepMask (8191 ^^^ exc) then true
    else
      checkSubtree k (inc ||| (1 <<< k)) exc &&
      checkSubtree k inc (exc ||| (1 <<< k))

private lemma checkSubtree_succ_of_branches {k inc exc : Nat}
    (hL : checkSubtree k (inc ||| (1 <<< k)) exc = true)
    (hR : checkSubtree k inc (exc ||| (1 <<< k)) = true) :
    checkSubtree (k + 1) inc exc = true := by
  unfold checkSubtree
  split_ifs
  · rfl
  · rfl
  · simp [hL, hR]

-- 21 small `by decide` shards covering all 2^13 = 8,192 families well under 200k heartbeats each!
private lemma chk_9_1111 : checkSubtree 9 (4096 ||| 2048 ||| 1024 ||| 512) 0 = true := by decide
private lemma chk_9_1110 : checkSubtree 9 (4096 ||| 2048 ||| 1024) 512 = true := by decide
private lemma chk_9_1101 : checkSubtree 9 (4096 ||| 2048 ||| 512) 1024 = true := by decide
private lemma chk_9_1100 : checkSubtree 9 (4096 ||| 2048) (1024 ||| 512) = true := by decide
private lemma chk_9_1011 : checkSubtree 9 (4096 ||| 1024 ||| 512) 2048 = true := by decide
private lemma chk_9_1010 : checkSubtree 9 (4096 ||| 1024) (2048 ||| 512) = true := by decide
private lemma chk_9_1001 : checkSubtree 9 (4096 ||| 512) (2048 ||| 1024) = true := by decide
private lemma chk_8_1000_1 : checkSubtree 8 (4096 ||| 256) (2048 ||| 1024 ||| 512) = true := by decide
private lemma chk_8_1000_0 : checkSubtree 8 4096 (2048 ||| 1024 ||| 512 ||| 256) = true := by decide
private lemma chk_9_0111 : checkSubtree 9 (2048 ||| 1024 ||| 512) 4096 = true := by decide
private lemma chk_9_0110 : checkSubtree 9 (2048 ||| 1024) (4096 ||| 512) = true := by decide
private lemma chk_9_0101 : checkSubtree 9 (2048 ||| 512) (4096 ||| 1024) = true := by decide
private lemma chk_8_0100_1 : checkSubtree 8 (2048 ||| 256) (4096 ||| 1024 ||| 512) = true := by decide
private lemma chk_8_0100_0 : checkSubtree 8 2048 (4096 ||| 1024 ||| 512 ||| 256) = true := by decide
private lemma chk_9_0011 : checkSubtree 9 (1024 ||| 512) (4096 ||| 2048) = true := by decide
private lemma chk_8_0010_1 : checkSubtree 8 (1024 ||| 256) (4096 ||| 2048 ||| 512) = true := by decide
private lemma chk_8_0010_0 : checkSubtree 8 1024 (4096 ||| 2048 ||| 512 ||| 256) = true := by decide
private lemma chk_8_0001_1 : checkSubtree 8 (512 ||| 256) (4096 ||| 2048 ||| 1024) = true := by decide
private lemma chk_8_0001_0 : checkSubtree 8 512 (4096 ||| 2048 ||| 1024 ||| 256) = true := by decide
private lemma chk_8_0000_1 : checkSubtree 8 256 (4096 ||| 2048 ||| 1024 ||| 512) = true := by decide
private lemma chk_8_0000_0 : checkSubtree 8 0 (4096 ||| 2048 ||| 1024 ||| 512 ||| 256) = true := by decide

/-- **100% kernel-checked census (`by decide`, zero `native_decide`):**
every one of the `2¹³ = 8,192` proper connected scope families on `Θ(1,2,2)` either contains an
entailing subfamily (switch or sliced-cycle) or is contained in one of the 47 maximal separating
certificates! -/
theorem theta122_checkSubtree_true : checkSubtree 13 0 0 = true := by
  refine checkSubtree_succ_of_branches ?_ ?_
  · refine checkSubtree_succ_of_branches ?_ ?_
    · refine checkSubtree_succ_of_branches ?_ ?_
      · exact checkSubtree_succ_of_branches chk_9_1111 chk_9_1110
      · exact checkSubtree_succ_of_branches chk_9_1101 chk_9_1100
    · refine checkSubtree_succ_of_branches ?_ ?_
      · exact checkSubtree_succ_of_branches chk_9_1011 chk_9_1010
      · exact checkSubtree_succ_of_branches chk_9_1001
          (checkSubtree_succ_of_branches chk_8_1000_1 chk_8_1000_0)
  · refine checkSubtree_succ_of_branches ?_ ?_
    · refine checkSubtree_succ_of_branches ?_ ?_
      · exact checkSubtree_succ_of_branches chk_9_0111 chk_9_0110
      · exact checkSubtree_succ_of_branches chk_9_0101
          (checkSubtree_succ_of_branches chk_8_0100_1 chk_8_0100_0)
    · refine checkSubtree_succ_of_branches ?_ ?_
      · exact checkSubtree_succ_of_branches chk_9_0011
          (checkSubtree_succ_of_branches chk_8_0010_1 chk_8_0010_0)
      · exact checkSubtree_succ_of_branches
          (checkSubtree_succ_of_branches chk_8_0001_1 chk_8_0001_0)
          (checkSubtree_succ_of_branches chk_8_0000_1 chk_8_0000_0)

/-- Bitwise helper: `testBit x i = false` whenever `x < 2 ^ n` and `n ≤ i`. -/
lemma testBit_eq_false_of_lt_two_pow {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false := by
  have hlt : x < 2 ^ i := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

/-- Bitwise helper: `(1 <<< k).testBit j = decide (k = j)`. -/
lemma testBit_one_shiftLeft (k j : Nat) : (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hle : k ≤ j
    · have hgt : 1 ≤ j - k := by omega
      have h1lt : 1 < 2 ^ (j - k) := by
        calc 1 < 2 ^ 1 := by omega
          _ ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by omega) hgt
      have h0 : (1 : Nat).testBit (j - k) = false :=
        testBit_eq_false_of_lt_two_pow h1lt le_rfl
      simp [hle, hkj, h0]
    · simp [hle, hkj]

/-- Bitwise helper: `a &&& 1` equals `if a.testBit 0 then 1 else 0`. -/
lemma and_one_eq_ite (a : Nat) : a &&& 1 = if a.testBit 0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => cases a.testBit 0 <;> rfl
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false :=
      testBit_eq_false_of_lt_two_pow (n := 1) (by omega) (by omega)
    cases a.testBit 0 <;> simp [h1]

/-- Bitwise helper: `(((x >>> j) &&& 1) == 1) = x.testBit j`. -/
lemma shr_and_one_eq_testBit (x j : Nat) :
    (((x >>> j) &&& 1) == 1) = x.testBit j := by
  rw [and_one_eq_ite, Nat.testBit_shiftRight, Nat.add_zero]
  cases x.testBit j <;> rfl

/-- Bitwise helper: `8191.testBit j = true` for `j < 13`. -/
lemma testBit_8191 {j : Nat} (hj : j < 13) : (8191 : Nat).testBit j = true := by
  interval_cases j <;> rfl

/-- Bitwise helper: if `m < 8192` and `exc &&& m = 0`, then `m ⊆ 8191 ^^^ exc`. -/
lemma and_maxMask_eq_self {m exc : Nat} (hm : m < 8192) (hExc : exc &&& m = 0) :
    m &&& (8191 ^^^ exc) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_xor]
  by_cases hj : j < 13
  · rw [testBit_8191 hj]
    cases hmj : m.testBit j
    · simp
    · have h0 := congrArg (fun n => n.testBit j) hExc
      rw [Nat.testBit_and, hmj, Nat.zero_testBit] at h0
      simp only [Bool.and_true] at h0
      simp [h0]
  · have hmj : m.testBit j = false :=
      testBit_eq_false_of_lt_two_pow (n := 13) (by omega) (by omega)
    simp [hmj]

/-- Transitivity of bitwise subset `a &&& b = a`. -/
lemma bitwise_sub_trans {a b c : Nat} (hab : a &&& b = a) (hbc : b &&& c = b) :
    a &&& c = a := by
  calc a &&& c = (a &&& b) &&& c := by rw [hab]
    _ = a &&& (b &&& c) := Nat.and_assoc a b c
    _ = a &&& b := by rw [hbc]
    _ = a := hab

/-- Monotonicity of `mask13OfLoop`: bit `i` of `mask13Of pred` is `pred (scopeMask13 i)` for `i < 13`. -/
lemma testBit_mask13OfLoop (pred : Nat → Bool) :
    ∀ (k acc i : Nat), i < 13 →
      (mask13OfLoop pred k acc).testBit i =
        if i < k then (acc.testBit i || pred (scopeMask13 i)) else acc.testBit i
  | 0, acc, i, _ => by simp [mask13OfLoop]
  | k + 1, acc, i, hi => by
    unfold mask13OfLoop
    rw [testBit_mask13OfLoop pred k _ i hi]
    by_cases hik : i = k
    · subst hik
      have hlt : ¬ (i < i) := Nat.lt_irrefl i
      have hlt' : i < i + 1 := Nat.lt_succ_self i
      simp only [hlt, hlt', ↓reduceIte]
      cases hp : pred (scopeMask13 i)
      · simp
      · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft]; simp
    · have hiff : (i < k) ↔ (i < k + 1) := by omega
      have hor : (if pred (scopeMask13 k) = true then acc ||| (1 <<< k) else acc).testBit i =
          acc.testBit i := by
        cases pred (scopeMask13 k)
        · rfl
        · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft]
          simp [show k ≠ i from Ne.symm hik]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := hiff.mp hlt
        simp only [hlt, hlt', ↓reduceIte, hor]
      · have hlt' : ¬ (i < k + 1) := fun h => hlt (hiff.mpr h)
        simp only [hlt, hlt', ↓reduceIte, hor]

lemma testBit_mask13Of (pred : Nat → Bool) {i : Nat} (hi : i < 13) :
    (mask13Of pred).testBit i = pred (scopeMask13 i) := by
  unfold mask13Of
  rw [testBit_mask13OfLoop pred 13 0 i hi]
  simp [hi]

/-- Soundness of `checkSubtree`: every `m < 8192` consistent with `(inc, exc)` either contains a
subfamily `inc'` with `isEntailMask inc' = true` or is contained in some `c ∈ allSepCerts`. -/
lemma checkSubtree_sound :
    ∀ (k inc exc : Nat), checkSubtree k inc exc = true →
      ∀ m : Nat, m < 8192 → inc &&& m = inc → exc &&& m = 0 →
        (∃ inc', inc' &&& m = inc' ∧ isEntailMask inc' = true) ∨
        (∃ c ∈ allSepCerts, m &&& c.allowedMask = m)
  | 0, inc, exc, hchk, m, hm, hInc, hExc => by
    unfold checkSubtree at hchk
    rcases Bool.or_eq_true _ _ |>.mp hchk with hE | hS
    · exact Or.inl ⟨inc, hInc, hE⟩
    · right
      rcases List.any_eq_true.mp hS with ⟨cm, hcmMem, hcmSub⟩
      rw [← sepMasksLit_eq, List.mem_map] at hcmMem
      rcases hcmMem with ⟨c, hcMem, rfl⟩
      have hSub : (8191 ^^^ exc) &&& c.allowedMask = 8191 ^^^ exc := by
        simpa [beq_iff_eq] using hcmSub
      exact ⟨c, hcMem, bitwise_sub_trans (and_maxMask_eq_self hm hExc) hSub⟩
  | k + 1, inc, exc, hchk, m, hm, hInc, hExc => by
    unfold checkSubtree at hchk
    by_cases hE : isEntailMask inc = true
    · exact Or.inl ⟨inc, hInc, hE⟩
    · simp only [hE] at hchk
      by_cases hS : (decide (k < 7) && isSepMask (8191 ^^^ exc)) = true
      · right
        have hSep : isSepMask (8191 ^^^ exc) = true := (Bool.and_eq_true _ _ |>.mp hS).2
        rcases List.any_eq_true.mp hSep with ⟨cm, hcmMem, hcmSub⟩
        rw [← sepMasksLit_eq, List.mem_map] at hcmMem
        rcases hcmMem with ⟨c, hcMem, rfl⟩
        have hSub : (8191 ^^^ exc) &&& c.allowedMask = 8191 ^^^ exc := by
          simpa [beq_iff_eq] using hcmSub
        exact ⟨c, hcMem, bitwise_sub_trans (and_maxMask_eq_self hm hExc) hSub⟩
      · simp only [hS] at hchk
        rcases Bool.and_eq_true _ _ |>.mp hchk with ⟨hL, hR⟩
        cases hmk : m.testBit k
        · -- `k` is absent from `m`: take right branch `exc ||| (1 <<< k)`
          refine checkSubtree_sound k inc (exc ||| (1 <<< k)) hR m hm hInc ?_
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft, Nat.zero_testBit]
          by_cases hkj : k = j
          · subst hkj; simp [hmk]
          · have h0 := congrArg (fun n => n.testBit j) hExc
            rw [Nat.testBit_and, Nat.zero_testBit] at h0
            simp [hkj, h0]
        · -- `k` is present in `m`: take left branch `inc ||| (1 <<< k)`
          refine checkSubtree_sound k (inc ||| (1 <<< k)) exc hL m hm ?_ hExc
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft]
          by_cases hkj : k = j
          · subst hkj; simp [hmk]
          · have h1 := congrArg (fun n => n.testBit j) hInc
            rw [Nat.testBit_and] at h1
            simp [hkj, h1]

/-- **Complete 8,192-family classification on `Θ(1,2,2)` (100% kernel-checked):**
for EVERY 13-bit mask `m < 8192`, either some subfamily `inc' ⊆ m` is switch- or sliced-cycle-
entailing, or `m` is contained in one of the 47 maximal separating certificates! -/
theorem theta122_census_complete {m : Nat} (hm : m < 8192) :
    (∃ inc', inc' &&& m = inc' ∧ isEntailMask inc' = true) ∨
    (∃ c ∈ allSepCerts, m &&& c.allowedMask = m) :=
  checkSubtree_sound 13 0 0 theta122_checkSubtree_true m hm (Nat.zero_and m) (Nat.zero_and m)

lemma isEntailMask_eq_true {m : Nat} (h : isEntailMask m = true) :
    isSwitchEntailing m = true ∨ isSlicedSuperset m = true := by
  unfold isEntailMask at h
  by_cases h0 : (m == 0) = true
  · simp [h0] at h
  · simp only [h0] at h
    exact (Bool.or_eq_true _ _ |>.mp h).symm

/-- Every certificate in `allSepCerts` has a valid non-vanishing full-target invariant! -/
def SepCert.FullValid : SepCert → Bool
  | .dyadic v0 v1 v2 v3 => (v0 + v1 + v2 + v3) != 0
  | .sign v0 v1 v2 v3 => (v0 + v1 + v2 + v3) % 2 == 1
  | .cubic v0 v1 v2 v3 => (v0 + v1 + v2 + v3) % 3 != 0
  | .triangle a b c d =>
    decide (a < 4) && decide (b < 4) && decide (c < 4) && decide (d < 4) &&
    a != b && a != c && a != d && b != c && b != d && c != d &&
    (d == 2 || d == 3)

theorem allSepCerts_fullValid : allSepCerts.all SepCert.FullValid = true := by decide

end Theta122ComputableCensus

/-! ==========================================================================
## Part 1 — Multi-Incidence Two-Port Matrix-Pair Dichotomy & Sharpness Examples
========================================================================== -/

section MultiPortNoGo

open scoped Classical

/-- Incidence map with the two port legs `u, v` erased from every factor. -/
def erasePorts {E L : Type} [DecidableEq L] (inc : E → Finset L) (u v : L) (e : E) : Finset L :=
  inc e \ {u, v}

/-- A multi-incidence two-port sub-network `S` across distinct boundary legs `u ≠ v`:
the multiplicity of `u` and `v` inside `S` is arbitrary, while deleting `{u, v}` keeps BOTH `S`
and every contained premise `p.1 ⊆ S` factor-connected. -/
structure MultiIncidenceTwoPort {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L) : Prop where
  uv_ne : u ≠ v
  out_nonempty : ∃ e : E, e ∉ S
  bdry_eq : boundaryLegs inc S = {u, v}
  conn_erased : IsFactorConn (erasePorts inc u v) S
  prem_conn_erased : ∀ p ∈ Prem, p.1 ⊆ S → IsFactorConn (erasePorts inc u v) p.1

lemma isFactorConn_of_erasePorts {E L : Type} [DecidableEq L]
    {inc : E → Finset L} {u v : L} {A : Finset E}
    (h : IsFactorConn (erasePorts inc u v) A) : IsFactorConn inc A := by
  refine ⟨h.1, fun e₁ he₁ e₂ he₂ => ?_⟩
  have hp := h.2 e₁ he₁ e₂ he₂
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    rcases hxy with ⟨hxA, hyA, ⟨l, hl⟩⟩
    have hl1 : l ∈ inc x := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hl).1).1
    have hl2 : l ∈ inc y := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hl).2).1
    exact Relation.ReflTransGen.tail (ih hxA) ⟨hxA, hyA, ⟨l, Finset.mem_inter.mpr ⟨hl1, hl2⟩⟩⟩

lemma MultiIncidenceTwoPort.conn {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {u v : L}
    (hTP : MultiIncidenceTwoPort inc Prem S u v) : IsFactorConn inc S :=
  isFactorConn_of_erasePorts hTP.conn_erased

lemma MultiIncidenceTwoPort.u_mem_bdry {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {u v : L}
    (hTP : MultiIncidenceTwoPort inc Prem S u v) : u ∈ boundaryLegs inc S := by
  rw [hTP.bdry_eq]; exact Finset.mem_insert_self u {v}

lemma MultiIncidenceTwoPort.v_mem_bdry {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {u v : L}
    (hTP : MultiIncidenceTwoPort inc Prem S u v) : v ∈ boundaryLegs inc S := by
  rw [hTP.bdry_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)

lemma MultiIncidenceTwoPort.u_out {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {u v : L}
    (hTP : MultiIncidenceTwoPort inc Prem S u v) : ∃ e : E, e ∉ S ∧ u ∈ inc e :=
  (Finset.mem_filter.mp hTP.u_mem_bdry).2.2

lemma MultiIncidenceTwoPort.v_out {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {u v : L}
    (hTP : MultiIncidenceTwoPort inc Prem S u v) : ∃ e : E, e ∉ S ∧ v ∈ inc e :=
  (Finset.mem_filter.mp hTP.v_mem_bdry).2.2

lemma MultiIncidenceTwoPort.uv_subset_biUnion {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {u v : L}
    (hTP : MultiIncidenceTwoPort inc Prem S u v) : ({u, v} : Finset L) ⊆ S.biUnion inc := by
  intro l hl
  have hB : l ∈ boundaryLegs inc S := hTP.bdry_eq.symm ▸ hl
  rcases (Finset.mem_filter.mp hB).2.1 with ⟨e, heS, hle⟩
  exact Finset.mem_biUnion.mpr ⟨e, heS, hle⟩

lemma inc_nonempty_of_conn_multiPort {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {u v : L}
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : MultiIncidenceTwoPort inc Prem S u v) (e : E) :
    (inc e).Nonempty := by
  rcases hTP.conn.1 with ⟨e₁, he₁⟩
  rcases hTP.out_nonempty with ⟨e₂, he₂⟩
  have hne12 : e₁ ≠ e₂ := fun h => he₂ (h ▸ he₁)
  have hex : ∃ e' : E, e' ≠ e := by
    by_cases h : e = e₁
    · exact ⟨e₂, fun h' => hne12 (h.symm.trans h'.symm)⟩
    · exact ⟨e₁, fun h' => h h'.symm⟩
  rcases hex with ⟨e', he'⟩
  have hpath := hAllConn.2 e (Finset.mem_univ e) e' (Finset.mem_univ e')
  cases hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl he'
  | head hstep _ =>
    rcases hstep.2.2 with ⟨l, hl⟩
    exact ⟨l, (Finset.mem_inter.mp hl).1⟩

lemma erasePorts_nonempty_of_card_ge_two {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hConn : IsFactorConn (erasePorts inc u v) S) (hCard : 2 ≤ S.card)
    {e : E} (he : e ∈ S) : (erasePorts inc u v e).Nonempty := by
  have hex : ∃ e' ∈ S, e' ≠ e := by
    have hgt : 1 < S.card := by omega
    rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hab⟩
    by_cases hae : a = e
    · exact ⟨b, hb, fun h => hab (hae.trans h.symm)⟩
    · exact ⟨a, ha, hae⟩
  rcases hex with ⟨e', he', hne⟩
  have hpath := hConn.2 e he e' he'
  cases hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep _ =>
    rcases hstep.2.2 with ⟨l, hl⟩
    exact ⟨l, (Finset.mem_inter.mp hl).1⟩

/-- `twoPortMat` of a `blockSum` is block-diagonal for ANY connected `S` containing `{u, v}`. -/
lemma twoPortMat_blockSum_of_conn {K : Type} [Field K] {E L : Type}
    [DecidableEq L]
    {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    {inc : E → Finset L} {S : Finset E} {u v : L} (huv : u ≠ v)
    (hConn : IsFactorConn inc S)
    (huvSub : ({u, v} : Finset L) ⊆ S.biUnion inc)
    (hIncNE : ∀ e ∈ S, (inc e).Nonempty)
    (T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e)) :
    twoPortMat inc S u v huv (blockSum T₁ T₂) =
      Matrix.fromBlocks (twoPortMat inc S u v huv T₁) 0 0
        (twoPortMat inc S u v huv T₂) := by
  have hBC := (connected_contract_blockSum inc T₁ T₂ S hConn hIncNE).2
    {u, v} (Finset.insert_nonempty u {v}) huvSub
  ext i j
  simp only [twoPortMat, Matrix.of_apply]
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ =>
      have hArg : twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inl i₁) (Sum.inl j₁) =
          fun l => (Sum.inl (twoPortAssign (Dom := Dom₁) huv i₁ j₁ l) : DomSum Dom₁ Dom₂ l.val) := by
        funext ⟨lv, hlp⟩
        rcases Finset.mem_insert.mp hlp with hl | hl
        · subst hl; simp only [twoPortAssign_u]
        · have hlv : lv = v := Finset.mem_singleton.mp hl
          subst hlv; simp only [twoPortAssign_v]
      rw [hArg, hBC.1]; rfl
    | inr j₂ =>
      have hMix : ∃ l₁ l₂ : ({u, v} : Finset L),
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inl i₁) (Sum.inr j₂) l₁) ≠
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inl i₁) (Sum.inr j₂) l₂) := by
        refine ⟨⟨u, Finset.mem_insert_self u {v}⟩,
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, ?_⟩
        rw [twoPortAssign_u, twoPortAssign_v]
        exact Bool.false_ne_true
      rw [hBC.2.2 _ hMix]; rfl
  | inr i₂ =>
    cases j with
    | inl j₁ =>
      have hMix : ∃ l₁ l₂ : ({u, v} : Finset L),
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inr i₂) (Sum.inl j₁) l₁) ≠
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inr i₂) (Sum.inl j₁) l₂) := by
        refine ⟨⟨u, Finset.mem_insert_self u {v}⟩,
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, ?_⟩
        rw [twoPortAssign_u, twoPortAssign_v]
        exact Bool.false_ne_true.symm
      rw [hBC.2.2 _ hMix]; rfl
    | inr j₂ =>
      have hArg : twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inr i₂) (Sum.inr j₂) =
          fun l => (Sum.inr (twoPortAssign (Dom := Dom₂) huv i₂ j₂ l) : DomSum Dom₁ Dom₂ l.val) := by
        funext ⟨lv, hlp⟩
        rcases Finset.mem_insert.mp hlp with hl | hl
        · subst hl; simp only [twoPortAssign_u]
        · have hlv : lv = v := Finset.mem_singleton.mp hl
          subst hlv; simp only [twoPortAssign_v]
      rw [hArg, hBC.2.1]; rfl

/-! #### Multi-Incidence Tagged Construction (`MultiPortDom` & `liftMultiPort`) -/

/-- Tagged leg domain for the multi-incidence null-pair construction:
ports `{u, v}` carry `Fin r`; every non-port leg carries `(Fin r × Fin r) × (Dom₀ l ⊕ PUnit)`. -/
def MultiPortDom {L : Type} [DecidableEq L] (Dom₀ : L → Type) (u v : L) (r : ℕ) (l : L) : Type :=
  if l = u ∨ l = v then Fin r else (Fin r × Fin r) × (Dom₀ l ⊕ PUnit)

instance instFintypeMultiPortDom {L : Type} [DecidableEq L] (Dom₀ : L → Type)
    [∀ l, Fintype (Dom₀ l)] (u v : L) (r : ℕ) (l : L) :
    Fintype (MultiPortDom Dom₀ u v r l) := by
  unfold MultiPortDom; split_ifs <;> infer_instance

instance instDecidableEqMultiPortDom {L : Type} [DecidableEq L] (Dom₀ : L → Type)
    [∀ l, DecidableEq (Dom₀ l)] (u v : L) (r : ℕ) (l : L) :
    DecidableEq (MultiPortDom Dom₀ u v r l) := by
  unfold MultiPortDom; split_ifs <;> infer_instance

def mpEquivU {L : Type} [DecidableEq L] (Dom₀ : L → Type) (u v : L) (r : ℕ) :
    MultiPortDom Dom₀ u v r u ≃ Fin r :=
  Equiv.cast (by unfold MultiPortDom; simp only [true_or, ↓reduceIte])

def mpEquivV {L : Type} [DecidableEq L] (Dom₀ : L → Type) (u v : L) (r : ℕ) :
    MultiPortDom Dom₀ u v r v ≃ Fin r :=
  Equiv.cast (by unfold MultiPortDom; simp only [or_true, ↓reduceIte])

def mpEquivNP {L : Type} [DecidableEq L] (Dom₀ : L → Type) {u v l : L} (r : ℕ)
    (hnu : l ≠ u) (hnv : l ≠ v) :
    MultiPortDom Dom₀ u v r l ≃ (Fin r × Fin r) × (Dom₀ l ⊕ PUnit) :=
  Equiv.cast (by unfold MultiPortDom; simp only [hnu, hnv, or_self, ↓reduceIte])

private abbrev mpTagOf {L : Type} [DecidableEq L] {Dom₀ : L → Type} {u v l : L} {r : ℕ}
    (hnu : l ≠ u) (hnv : l ≠ v) (z : MultiPortDom Dom₀ u v r l) : Fin r × Fin r × Bool :=
  let p := mpEquivNP Dom₀ r hnu hnv z
  (p.1.1, p.1.2, sumTag p.2)

private def mpGetInl {α : Type} : ∀ s : α ⊕ PUnit, sumTag s = false → α
  | Sum.inl a, _ => a
  | Sum.inr _, h => False.elim (Bool.false_ne_true.symm h)

private lemma mpInl_getInl {α : Type} : ∀ (s : α ⊕ PUnit) (h : sumTag s = false),
    Sum.inl (mpGetInl s h) = s
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => False.elim (Bool.false_ne_true.symm h)

private lemma mpInr_of_tag_true {α : Type} : ∀ (s : α ⊕ PUnit),
    sumTag s = true → s = Sum.inr PUnit.unit
  | Sum.inl _, h => False.elim (Bool.false_ne_true h)
  | Sum.inr PUnit.unit, _ => rfl

/-- Pick a canonical non-port leg from `(erasePorts inc u v e).Nonempty` cleanly. -/
private noncomputable def pickNP {E L : Type} [DecidableEq L] (inc : E → Finset L) (u v : L)
    (e : E) (h : (erasePorts inc u v e).Nonempty) : L :=
  Classical.choose (Finset.Nonempty.exists_mem h)

private lemma pickNP_mem {E L : Type} [DecidableEq L] (inc : E → Finset L) (u v : L)
    (e : E) (h : (erasePorts inc u v e).Nonempty) :
    pickNP inc u v e h ∈ erasePorts inc u v e :=
  Classical.choose_spec (Finset.Nonempty.exists_mem h)

private lemma pickNP_inc {E L : Type} [DecidableEq L] (inc : E → Finset L) (u v : L)
    (e : E) (h : (erasePorts inc u v e).Nonempty) :
    pickNP inc u v e h ∈ inc e :=
  (Finset.mem_sdiff.mp (pickNP_mem inc u v e h)).1

private lemma pickNP_ne_u {E L : Type} [DecidableEq L] (inc : E → Finset L) (u v : L)
    (e : E) (h : (erasePorts inc u v e).Nonempty) :
    pickNP inc u v e h ≠ u := fun hEq =>
  (Finset.mem_sdiff.mp (pickNP_mem inc u v e h)).2 (by rw [hEq]; exact Finset.mem_insert_self u {v})

private lemma pickNP_ne_v {E L : Type} [DecidableEq L] (inc : E → Finset L) (u v : L)
    (e : E) (h : (erasePorts inc u v e).Nonempty) :
    pickNP inc u v e h ≠ v := fun hEq =>
  (Finset.mem_sdiff.mp (pickNP_mem inc u v e h)).2
    (by rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))

/-- Multi-incidence tagged factor tensor inside `S` (and `0` outside `S`), scaling distinguished
factor `e₀ ∈ S` by `c0 i j` on tag `(i, j, false)` and `c1 i j` on tag `(i, j, true)`. -/
noncomputable def liftMultiPort {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom₀ : L → Type} (inc : E → Finset L) (S : Finset E) (u v : L) (r : ℕ)
    (hNP : ∀ e ∈ S, (erasePorts inc u v e).Nonempty)
    (e₀ : E) (i₀ : Dom₀ u) (j₀ : Dom₀ v)
    (c0 c1 : Fin r → Fin r → K)
    (T : ∀ e : E, HNTensorK K Dom₀ (inc e)) :
    ∀ e : E, HNTensorK K (MultiPortDom Dom₀ u v r) (inc e) :=
  fun e y =>
    if heS : e ∈ S then
      let t := mpTagOf (pickNP_ne_u inc u v e (hNP e heS)) (pickNP_ne_v inc u v e (hNP e heS))
        (y ⟨pickNP inc u v e (hNP e heS), pickNP_inc inc u v e (hNP e heS)⟩)
      if hCompat :
          (∀ (l : inc e) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (y l) = t) ∧
          (∀ hu : u ∈ inc e, mpEquivU Dom₀ u v r (y ⟨u, hu⟩) = t.1) ∧
          (∀ hv : v ∈ inc e, mpEquivV Dom₀ u v r (y ⟨v, hv⟩) = t.2.1) then
        let sc : K := if e = e₀ then (if t.2.2 then c1 t.1 t.2.1 else c0 t.1 t.2.1) else 1
        if hk : t.2.2 = false then
          sc * T e (fun l =>
            if hu : l.val = u then hu.symm ▸ i₀
            else if hv : l.val = v then hv.symm ▸ j₀
            else
              have hst : sumTag (mpEquivNP Dom₀ r hu hv (y l)).2 = false := by
                have ht := hCompat.1 l hu hv
                have h22 := congrArg (fun z : Fin r × Fin r × Bool => z.2.2) ht
                exact h22.trans hk
              mpGetInl (mpEquivNP Dom₀ r hu hv (y l)).2 hst)
        else sc
      else 0
    else 0

private lemma liftMultiPort_ne_zero_tag {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom₀ : L → Type} {inc : E → Finset L} {S : Finset E} {u v : L} {r : ℕ}
    {hNP : ∀ e ∈ S, (erasePorts inc u v e).Nonempty}
    {e₀ : E} {i₀ : Dom₀ u} {j₀ : Dom₀ v}
    {c0 c1 : Fin r → Fin r → K}
    {T : ∀ e : E, HNTensorK K Dom₀ (inc e)}
    {e : E} (heS : e ∈ S) {y : LegAssign (MultiPortDom Dom₀ u v r) (inc e)}
    (hnz : liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T e y ≠ 0) :
    ∃ t : Fin r × Fin r × Bool,
      (∀ (l : inc e) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (y l) = t) ∧
      (∀ hu : u ∈ inc e, mpEquivU Dom₀ u v r (y ⟨u, hu⟩) = t.1) ∧
      (∀ hv : v ∈ inc e, mpEquivV Dom₀ u v r (y ⟨v, hv⟩) = t.2.1) := by
  unfold liftMultiPort at hnz
  simp only [heS, ↓reduceDIte] at hnz
  let t₀ := mpTagOf (pickNP_ne_u inc u v e (hNP e heS)) (pickNP_ne_v inc u v e (hNP e heS))
    (y ⟨pickNP inc u v e (hNP e heS), pickNP_inc inc u v e (hNP e heS)⟩)
  by_cases hCompat :
      (∀ (l : inc e) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (y l) = t₀) ∧
      (∀ hu : u ∈ inc e, mpEquivU Dom₀ u v r (y ⟨u, hu⟩) = t₀.1) ∧
      (∀ hv : v ∈ inc e, mpEquivV Dom₀ u v r (y ⟨v, hv⟩) = t₀.2.1)
  · exact ⟨t₀, hCompat⟩
  · dsimp only [t₀] at hCompat
    simp only [eq_false hCompat, ↓reduceDIte] at hnz
    exact absurd rfl hnz

private lemma liftMultiPort_eval_compat_false {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom₀ : L → Type} {inc : E → Finset L} {S : Finset E} {u v : L} {r : ℕ}
    {hNP : ∀ e ∈ S, (erasePorts inc u v e).Nonempty}
    {e₀ : E} {i₀ : Dom₀ u} {j₀ : Dom₀ v}
    {c0 c1 : Fin r → Fin r → K}
    {T : ∀ e : E, HNTensorK K Dom₀ (inc e)}
    {e : E} (heS : e ∈ S) {y : LegAssign (MultiPortDom Dom₀ u v r) (inc e)}
    {t : Fin r × Fin r × Bool} (hk : t.2.2 = false)
    (hC : (∀ (l : inc e) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (y l) = t) ∧
      (∀ hu : u ∈ inc e, mpEquivU Dom₀ u v r (y ⟨u, hu⟩) = t.1) ∧
      (∀ hv : v ∈ inc e, mpEquivV Dom₀ u v r (y ⟨v, hv⟩) = t.2.1))
    (z : LegAssign Dom₀ (inc e))
    (hz : ∀ l : inc e,
      z l = if hu : l.val = u then hu.symm ▸ i₀
        else if hv : l.val = v then hv.symm ▸ j₀
        else
          have hst : sumTag (mpEquivNP Dom₀ r hu hv (y l)).2 = false :=
            (congrArg (fun p : Fin r × Fin r × Bool => p.2.2) (hC.1 l hu hv)).trans hk
          mpGetInl (mpEquivNP Dom₀ r hu hv (y l)).2 hst) :
    liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T e y =
      (if e = e₀ then c0 t.1 t.2.1 else 1) * T e z := by
  unfold liftMultiPort
  simp only [heS, ↓reduceDIte]
  let t₀ := mpTagOf (pickNP_ne_u inc u v e (hNP e heS)) (pickNP_ne_v inc u v e (hNP e heS))
    (y ⟨pickNP inc u v e (hNP e heS), pickNP_inc inc u v e (hNP e heS)⟩)
  have htEq : t₀ = t := hC.1 _ _ _
  have h1 : t₀.1 = t.1 := congrArg Prod.fst htEq
  have h2 : t₀.2.1 = t.2.1 := congrArg (fun z => z.2.1) htEq
  have h3 : t₀.2.2 = t.2.2 := congrArg (fun z => z.2.2) htEq
  have hC' :
      (∀ (l : inc e) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (y l) = t₀) ∧
      (∀ hu : u ∈ inc e, mpEquivU Dom₀ u v r (y ⟨u, hu⟩) = t₀.1) ∧
      (∀ hv : v ∈ inc e, mpEquivV Dom₀ u v r (y ⟨v, hv⟩) = t₀.2.1) := by
    rw [htEq]; exact hC
  have hk' : t₀.2.2 = false := by rw [htEq]; exact hk
  dsimp only [t₀, mpTagOf] at h1 h2 h3
  dsimp only [t₀] at hC' hk'
  simp only [eq_true hC', eq_true hk', ↓reduceDIte]
  congr 1
  · rw [h1, h2, h3, hk]; simp only [Bool.false_eq_true, ↓reduceIte]
  · apply congrArg (T e); funext l
    rw [hz l]

private lemma liftMultiPort_eval_compat_true {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom₀ : L → Type} {inc : E → Finset L} {S : Finset E} {u v : L} {r : ℕ}
    {hNP : ∀ e ∈ S, (erasePorts inc u v e).Nonempty}
    {e₀ : E} {i₀ : Dom₀ u} {j₀ : Dom₀ v}
    {c0 c1 : Fin r → Fin r → K}
    {T : ∀ e : E, HNTensorK K Dom₀ (inc e)}
    {e : E} (heS : e ∈ S) {y : LegAssign (MultiPortDom Dom₀ u v r) (inc e)}
    {t : Fin r × Fin r × Bool} (hkt : t.2.2 = true)
    (hC : (∀ (l : inc e) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (y l) = t) ∧
      (∀ hu : u ∈ inc e, mpEquivU Dom₀ u v r (y ⟨u, hu⟩) = t.1) ∧
      (∀ hv : v ∈ inc e, mpEquivV Dom₀ u v r (y ⟨v, hv⟩) = t.2.1)) :
    liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T e y =
      if e = e₀ then c1 t.1 t.2.1 else 1 := by
  unfold liftMultiPort
  simp only [heS, ↓reduceDIte]
  let t₀ := mpTagOf (pickNP_ne_u inc u v e (hNP e heS)) (pickNP_ne_v inc u v e (hNP e heS))
    (y ⟨pickNP inc u v e (hNP e heS), pickNP_inc inc u v e (hNP e heS)⟩)
  have htEq : t₀ = t := hC.1 _ _ _
  have h1 : t₀.1 = t.1 := congrArg Prod.fst htEq
  have h2 : t₀.2.1 = t.2.1 := congrArg (fun z => z.2.1) htEq
  have h3 : t₀.2.2 = t.2.2 := congrArg (fun z => z.2.2) htEq
  have hC' :
      (∀ (l : inc e) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (y l) = t₀) ∧
      (∀ hu : u ∈ inc e, mpEquivU Dom₀ u v r (y ⟨u, hu⟩) = t₀.1) ∧
      (∀ hv : v ∈ inc e, mpEquivV Dom₀ u v r (y ⟨v, hv⟩) = t₀.2.1) := by
    rw [htEq]; exact hC
  have hk' : ¬ (t₀.2.2 = false) := by rw [htEq, hkt]; exact Bool.false_ne_true.symm
  dsimp only [t₀, mpTagOf] at h1 h2 h3
  dsimp only [t₀] at hC' hk'
  simp only [eq_true hC', eq_false hk', ↓reduceDIte]
  rw [h1, h2, h3, hkt]; simp only [↓reduceIte]

/-- **Multi-Incidence Null-Pair Universality (`multiPort_null_pair_universal`):**
Over ANY field `K`, for any connected finite hypergraph `(E, L, inc)` with connected exact-boundary
premises `Prem` and any `MultiIncidenceTwoPort inc Prem S u v`, if some premise-satisfying pair
differs on `twoPortMat inc S u v`, then for EVERY `r : ℕ` and EVERY `X Y : Matrix (Fin r) (Fin r) K`,
there exists a finite domain `Dom'` (with `Dom' u ≃ Fin r`, `Dom' v ≃ Fin r`) and a premise-satisfying
pair `(T₁', T₂')` with BOTH full contractions `0` and `S`-readout matrices `X` and `Y`! -/
theorem multiPort_null_pair_universal {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L)
    (hTP : MultiIncidenceTwoPort inc Prem S u v)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hDiff : ∃ (Dom₀ : L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
        (T₁₀ T₂₀ : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁₀ p.1 p.2 = evalSubTNK inc T₂₀ p.1 p.2) ∧
        twoPortMat inc S u v hTP.uv_ne T₁₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀)
    (r : ℕ) (X Y : Matrix (Fin r) (Fin r) K) :
    ∃ (Dom' : L → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
      (eu : Dom' u ≃ Fin r) (ev : Dom' v ≃ Fin r)
      (T₁' T₂' : ∀ e : E, HNTensorK K Dom' (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2) ∧
      evalFullTNK inc T₁' ∅ = 0 ∧
      evalFullTNK inc T₂' ∅ = 0 ∧
      (twoPortMat inc S u v hTP.uv_ne T₁').submatrix eu.symm ev.symm = X ∧
      (twoPortMat inc S u v hTP.uv_ne T₂').submatrix eu.symm ev.symm = Y := by
  rcases hDiff with ⟨Dom₀, _, _, T₁₀, T₂₀, hPrem₀, hMatNe⟩
  by_cases hCard1 : S.card < 2
  · -- Singleton case `S = {e₀}`: no premise can satisfy `p.1 ⊆ S`, so put `X, Y` directly on `e₀`!
    have hPos : 0 < S.card := Finset.card_pos.mpr hTP.conn_erased.1
    have hEq1 : S.card = 1 := by omega
    rcases Finset.card_eq_one.mp hEq1 with ⟨e₀, hSe₀⟩
    have huIn : u ∈ inc e₀ := by
      have hu := hTP.uv_subset_biUnion (Finset.mem_insert_self u {v})
      rw [hSe₀, Finset.singleton_biUnion] at hu; exact hu
    have hvIn : v ∈ inc e₀ := by
      have hv := hTP.uv_subset_biUnion (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      rw [hSe₀, Finset.singleton_biUnion] at hv; exact hv
    let Dom' : L → Type := fun l => if l = u ∨ l = v then Fin r else PUnit
    have : ∀ l, Fintype (Dom' l) := fun l => by dsimp only [Dom']; split_ifs <;> infer_instance
    have : ∀ l, DecidableEq (Dom' l) := fun l => by dsimp only [Dom']; split_ifs <;> infer_instance
    let eu : Dom' u ≃ Fin r := Equiv.cast (by dsimp only [Dom']; simp only [true_or, ↓reduceIte])
    let ev : Dom' v ≃ Fin r := Equiv.cast (by dsimp only [Dom']; simp only [or_true, ↓reduceIte])
    let mkT (M : Matrix (Fin r) (Fin r) K) : ∀ e : E, HNTensorK K Dom' (inc e) :=
      fun e y =>
        if he : e = e₀ then M (eu (y ⟨u, he ▸ huIn⟩)) (ev (y ⟨v, he ▸ hvIn⟩)) else 0
    have hNoSub : ∀ p ∈ Prem, ∃ e ∈ p.1, e ∉ S := by
      intro p hp
      by_contra hall
      push Not at hall
      have hsub : p.1 ⊆ S := hall
      have hpNE : p.1.Nonempty := (hPremConn p hp).1
      have hpEq : p.1 = S := by
        rw [hSe₀] at hsub ⊢
        rcases Finset.subset_singleton_iff.mp hsub with hEmp | hEq
        · exact absurd hEmp hpNE.ne_empty
        · exact hEq
      have hpO : p.2 = {u, v} := by
        rw [(isExactBoundary_iff_eq_boundaryLegs inc p.1 p.2).mp (hPremBdry p hp), hpEq, hTP.bdry_eq]
      have hEqUV : evalSubTNK inc T₁₀ S {u, v} = evalSubTNK inc T₂₀ S {u, v} := by
        have hP := hPrem₀ p hp
        rwa [hpEq, hpO] at hP
      apply hMatNe
      ext i j
      simp only [twoPortMat, Matrix.of_apply, hEqUV]
    have hKill : ∀ (M : Matrix (Fin r) (Fin r) K) (A : Finset E) (O : Finset L),
        (∃ e ∈ A, e ∉ S) → evalSubTNK inc (mkT M) A O = 0 := by
      intro M A O ⟨e, heA, henS⟩
      have hne : e ≠ e₀ := fun h => henS (hSe₀ ▸ h ▸ Finset.mem_singleton_self e₀)
      funext x; unfold evalSubTNK
      apply Finset.sum_eq_zero; intro w _
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨e, heA⟩ : A))
      simp only [mkT, hne, ↓reduceDIte]
    have hMat : ∀ M : Matrix (Fin r) (Fin r) K,
        (twoPortMat inc S u v hTP.uv_ne (mkT M)).submatrix eu.symm ev.symm = M := by
      intro M; ext i j
      simp only [Matrix.submatrix_apply, twoPortMat, Matrix.of_apply]
      unfold evalSubTNK
      have hWUnit : ∀ l : ↥((S.biUnion inc) \ ({u, v} : Finset L)), Dom' l.val = PUnit := by
        intro l
        have hnot : l.val ≠ u ∧ l.val ≠ v := by
          have hm := (Finset.mem_sdiff.mp l.2).2
          exact ⟨fun h => hm (by rw [h]; exact Finset.mem_insert_self u {v}),
            fun h => hm (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
        dsimp only [Dom']; simp only [hnot.1, hnot.2, or_self, ↓reduceIte]
      let w₀ : LegAssign Dom' ((S.biUnion inc) \ {u, v}) := fun l => (hWUnit l).symm ▸ PUnit.unit
      rw [Finset.sum_eq_single w₀]
      · have he₀S : e₀ ∈ S := hSe₀ ▸ Finset.mem_singleton_self e₀
        rw [Finset.prod_eq_single (⟨e₀, he₀S⟩ : S)]
        · simp only [mkT, ↓reduceDIte, Finset.mem_insert_self, Finset.mem_insert_of_mem,
            Finset.mem_singleton_self]
          rw [twoPortAssign_u, twoPortAssign_v, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · intro e _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hSe₀ ▸ e.2))) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hne; exfalso; apply hne; funext l
        have : Subsingleton (Dom' l.val) := by rw [hWUnit l]; infer_instance
        exact Subsingleton.elim _ _
      · intro h; exact absurd (Finset.mem_univ w₀) h
    rcases hTP.out_nonempty with ⟨eOut, heOut⟩
    refine ⟨Dom', inferInstance, inferInstance, eu, ev, mkT X, mkT Y, ?_, ?_, ?_, hMat X, hMat Y⟩
    · intro p hp
      rw [hKill X p.1 p.2 (hNoSub p hp), hKill Y p.1 p.2 (hNoSub p hp)]
    · exact hKill X Finset.univ ∅ ⟨eOut, Finset.mem_univ eOut, heOut⟩
    · exact hKill Y Finset.univ ∅ ⟨eOut, Finset.mem_univ eOut, heOut⟩
  · -- Main case `2 ≤ S.card`: every `e ∈ S` has a non-port leg; use `liftMultiPort`!
    have hCard2 : 2 ≤ S.card := by omega
    have hNP : ∀ e ∈ S, (erasePorts inc u v e).Nonempty :=
      fun e he => erasePorts_nonempty_of_card_ge_two hTP.conn_erased hCard2 he
    have hExEntry : ∃ (i₀ : Dom₀ u) (j₀ : Dom₀ v),
        twoPortMat inc S u v hTP.uv_ne T₁₀ i₀ j₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀ i₀ j₀ := by
      by_contra hall; push Not at hall
      exact hMatNe (by ext i j; exact hall i j)
    rcases hExEntry with ⟨i₀, j₀, hab⟩
    set a : K := twoPortMat inc S u v hTP.uv_ne T₁₀ i₀ j₀
    set b : K := twoPortMat inc S u v hTP.uv_ne T₂₀ i₀ j₀
    have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
    let c0 : Fin r → Fin r → K := fun i j => (X i j - Y i j) * (a - b)⁻¹
    let c1 : Fin r → Fin r → K := fun i j => Y i j - b * c0 i j
    rcases hTP.conn_erased.1 with ⟨e₀, he₀S⟩
    let Dom' : L → Type := MultiPortDom Dom₀ u v r
    let eu : Dom' u ≃ Fin r := mpEquivU Dom₀ u v r
    let ev : Dom' v ≃ Fin r := mpEquivV Dom₀ u v r
    let T₁' := liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T₁₀
    let T₂' := liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T₂₀
    -- Key unified contraction identity for ANY `A ⊆ S` connected in `erasePorts` with exact boundary `O`!
    have hEvalSub : ∀ (T : ∀ e : E, HNTensorK K Dom₀ (inc e))
        (A : Finset E) (O : Finset L),
        A ⊆ S → IsFactorConn (erasePorts inc u v) A → IsExactBoundary inc A O →
        ∀ x : LegAssign Dom' O,
        evalSubTNK inc (liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T) A O x =
          ∑ t : Fin r × Fin r × Bool,
            if hTC :
                (∀ (l : O) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (x l) = t) ∧
                (∀ hu : u ∈ O, eu (x ⟨u, hu⟩) = t.1) ∧
                (∀ hv : v ∈ O, ev (x ⟨v, hv⟩) = t.2.1) then
              (if e₀ ∈ A then (if t.2.2 then c1 t.1 t.2.1 else c0 t.1 t.2.1) else 1) *
              (if hk : t.2.2 = false then
                evalSubTNK inc T A O (fun l =>
                  if hu : l.val = u then hu.symm ▸ i₀
                  else if hv : l.val = v then hv.symm ▸ j₀
                  else
                    have hst : sumTag (mpEquivNP Dom₀ r hu hv (x l)).2 = false := by
                      have ht := hTC.1 l hu hv
                      exact (congrArg (fun z : Fin r × Fin r × Bool => z.2.2) ht).trans hk
                    mpGetInl (mpEquivNP Dom₀ r hu hv (x l)).2 hst)
              else 1)
            else 0 := by
      intro T A O hAS hAConn hABdry x
      let W : Finset L := (A.biUnion inc) \ O
      -- Ports `u, v` never lie in `W` (whenever they touch `A`, they are in `O` since they touch `Sᶜ`)!
      have hW_np : ∀ l ∈ W, l ≠ u ∧ l ≠ v := by
        intro l hl
        have hlU : l ∈ A.biUnion inc := (Finset.mem_sdiff.mp hl).1
        have hlO : l ∉ O := (Finset.mem_sdiff.mp hl).2
        constructor
        · intro hlu; rw [hlu] at hlU hlO
          rcases hTP.u_out with ⟨eOut, heOutnS, huOut⟩
          exact hlO ((hABdry u).mpr ⟨hlU, eOut, fun h => heOutnS (hAS h), huOut⟩)
        · intro hlv; rw [hlv] at hlU hlO
          rcases hTP.v_out with ⟨eOut, heOutnS, hvOut⟩
          exact hlO ((hABdry v).mpr ⟨hlU, eOut, fun h => heOutnS (hAS h), hvOut⟩)
      -- Helper: any nonzero term `w : LegAssign Dom' W` has a SINGLE common tag `t` across ALL of `A`!
      have hNonzeroTag : ∀ w : LegAssign Dom' W,
          (∏ e : A, liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T e.val (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ≠ 0 →
          ∃ t : Fin r × Fin r × Bool,
            ((∀ (l : O) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (x l) = t) ∧
             (∀ hu : u ∈ O, eu (x ⟨u, hu⟩) = t.1) ∧
             (∀ hv : v ∈ O, ev (x ⟨v, hv⟩) = t.2.1)) ∧
            (∀ l : W, mpTagOf (hW_np l.val l.2).1 (hW_np l.val l.2).2 (w l) = t) := by
        intro w hProd
        -- Define tag on every non-port leg in `A.biUnion inc`
        let legVal (l : A.biUnion inc) : Dom' l.val :=
          if h : l.val ∈ O then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
        have hFacTag : ∀ e : A, ∃ te : Fin r × Fin r × Bool,
            (∀ (l : inc e.val) (hnu : l.val ≠ u) (hnv : l.val ≠ v),
              mpTagOf hnu hnv (legVal ⟨l.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩⟩) = te) ∧
            (∀ hu : u ∈ inc e.val,
              eu (legVal ⟨u, Finset.mem_biUnion.mpr ⟨e.val, e.2, hu⟩⟩) = te.1) ∧
            (∀ hv : v ∈ inc e.val,
              ev (legVal ⟨v, Finset.mem_biUnion.mpr ⟨e.val, e.2, hv⟩⟩) = te.2.1) := by
          intro e
          have hnz : liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T e.val (fun l =>
              legVal ⟨l.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩⟩) ≠ 0 := by
            intro h0; exact hProd (Finset.prod_eq_zero (Finset.mem_univ e) h0)
          exact liftMultiPort_ne_zero_tag (hAS e.2) hnz
        let eTag (e : A) : Fin r × Fin r × Bool := (hFacTag e).choose
        have heTag : ∀ e : A,
            (∀ (l : inc e.val) (hnu : l.val ≠ u) (hnv : l.val ≠ v),
              mpTagOf hnu hnv (legVal ⟨l.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩⟩) = eTag e) ∧
            (∀ hu : u ∈ inc e.val,
              eu (legVal ⟨u, Finset.mem_biUnion.mpr ⟨e.val, e.2, hu⟩⟩) = (eTag e).1) ∧
            (∀ hv : v ∈ inc e.val,
              ev (legVal ⟨v, Finset.mem_biUnion.mpr ⟨e.val, e.2, hv⟩⟩) = (eTag e).2.1) :=
          fun e => (hFacTag e).choose_spec
        have hTagEq : ∀ {a₁ a₂ : E},
            Relation.ReflTransGen (fun x₁ y₁ => x₁ ∈ A ∧ y₁ ∈ A ∧ FactorAdj (erasePorts inc u v) x₁ y₁) a₁ a₂ →
            ∀ (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A), eTag ⟨a₁, ha₁⟩ = eTag ⟨a₂, ha₂⟩ := by
          intro a₁ a₂ hp
          induction hp with
          | refl => intro _ _; rfl
          | @tail x₁ y₁ _ hxy ih =>
            intro ha₁ hy₁
            rcases hxy with ⟨hx₁, _, ⟨l, hl⟩⟩
            have hlx := (Finset.mem_inter.mp hl).1
            have hly := (Finset.mem_inter.mp hl).2
            have hnu : l ≠ u := fun h => (Finset.mem_sdiff.mp hlx).2 (by rw [h]; exact Finset.mem_insert_self u {v})
            have hnv : l ≠ v := fun h =>
              (Finset.mem_sdiff.mp hlx).2 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
            have h1 := ih ha₁ hx₁
            have h2 := (heTag ⟨x₁, hx₁⟩).1 ⟨l, (Finset.mem_sdiff.mp hlx).1⟩ hnu hnv
            have h3 := (heTag ⟨y₁, hy₁⟩).1 ⟨l, (Finset.mem_sdiff.mp hly).1⟩ hnu hnv
            exact h1.trans (h2.symm.trans h3)
        rcases hAConn.1 with ⟨ea, hea⟩
        refine ⟨eTag ⟨ea, hea⟩, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro l hnu hnv
          have hlU : l.val ∈ A.biUnion inc := ((hABdry l.val).mp l.2).1
          rcases Finset.mem_biUnion.mp hlU with ⟨e, heA, hle⟩
          have h1 := (heTag ⟨e, heA⟩).1 ⟨l.val, hle⟩ hnu hnv
          have h2 := hTagEq (hAConn.2 ea hea e heA) hea heA
          simpa only [legVal, l.2, ↓reduceDIte] using h1.trans h2.symm
        · intro huO
          have huU : u ∈ A.biUnion inc := ((hABdry u).mp huO).1
          rcases Finset.mem_biUnion.mp huU with ⟨e, heA, hue⟩
          have h1 := (heTag ⟨e, heA⟩).2.1 hue
          have h2 := hTagEq (hAConn.2 ea hea e heA) hea heA
          simpa only [legVal, huO, ↓reduceDIte] using h1.trans (congrArg Prod.fst h2.symm)
        · intro hvO
          have hvU : v ∈ A.biUnion inc := ((hABdry v).mp hvO).1
          rcases Finset.mem_biUnion.mp hvU with ⟨e, heA, hve⟩
          have h1 := (heTag ⟨e, heA⟩).2.2 hve
          have h2 := hTagEq (hAConn.2 ea hea e heA) hea heA
          simpa only [legVal, hvO, ↓reduceDIte] using h1.trans (congrArg (fun z => z.2.1) h2.symm)
        · intro l
          have hlU : l.val ∈ A.biUnion inc := (Finset.mem_sdiff.mp l.2).1
          have hlO : l.val ∉ O := (Finset.mem_sdiff.mp l.2).2
          rcases Finset.mem_biUnion.mp hlU with ⟨e, heA, hle⟩
          have h1 := (heTag ⟨e, heA⟩).1 ⟨l.val, hle⟩ (hW_np l.val l.2).1 (hW_np l.val l.2).2
          have h2 := hTagEq (hAConn.2 ea hea e heA) hea heA
          simpa only [legVal, hlO, ↓reduceDIte] using h1.trans h2.symm
      -- Now evaluate `evalSubTNK` by partitioning nonzero `w` by its unique tag `t`!
      -- Notice there is ALWAYS at least one non-port leg `lStar ∈ A.biUnion inc` (since `A.Nonempty` & `hNP`).
      rcases hAConn.1 with ⟨ea, hea⟩
      rcases hNP ea (hAS hea) with ⟨lStar, hlStar⟩
      have hlStar_inc : lStar ∈ inc ea := (Finset.mem_sdiff.mp hlStar).1
      have hlStar_U : lStar ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨ea, hea, hlStar_inc⟩
      have hlStar_nu : lStar ≠ u := fun h => (Finset.mem_sdiff.mp hlStar).2 (by rw [h]; exact Finset.mem_insert_self u {v})
      have hlStar_nv : lStar ≠ v := fun h =>
        (Finset.mem_sdiff.mp hlStar).2 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      -- Tag extractor on `w : LegAssign Dom' W`: reads `lStar` (either from `x` if `lStar ∈ O`, or `w` if `lStar ∈ W`)!
      let tagOfW (w : LegAssign Dom' W) : Fin r × Fin r × Bool :=
        if h : lStar ∈ O then mpTagOf hlStar_nu hlStar_nv (x ⟨lStar, h⟩)
        else mpTagOf hlStar_nu hlStar_nv (w ⟨lStar, Finset.mem_sdiff.mpr ⟨hlStar_U, h⟩⟩)
      unfold evalSubTNK
      rw [← Finset.sum_fiberwise Finset.univ tagOfW]
      apply Finset.sum_congr rfl; intro t _
      by_cases hTC :
          (∀ (l : O) (hnu : l.val ≠ u) (hnv : l.val ≠ v), mpTagOf hnu hnv (x l) = t) ∧
          (∀ hu : u ∈ O, eu (x ⟨u, hu⟩) = t.1) ∧
          (∀ hv : v ∈ O, ev (x ⟨v, hv⟩) = t.2.1)
      · simp only [eq_true hTC, ↓reduceDIte]
        -- Compatible tag `t`: compute fiber sum for `t.2.2 = false` vs `t.2.2 = true`!
        by_cases hk : t.2.2 = false
        · simp only [hk, ↓reduceDIte] -- `t.2.2 = false`: bijection between compatible `w` in fiber `t` and `w₀ : LegAssign Dom₀ W`!
          let liftW : LegAssign Dom₀ W → LegAssign Dom' W := fun w₀ l =>
            (mpEquivNP Dom₀ r (hW_np l.val l.2).1 (hW_np l.val l.2).2).symm ((t.1, t.2.1), Sum.inl (w₀ l))
          have hLiftInj : Function.Injective liftW := by
            intro w₁ w₂ h; funext l
            have h1 := congrArg (mpEquivNP Dom₀ r (hW_np l.val l.2).1 (hW_np l.val l.2).2) (congrFun h l)
            simp only [liftW, Equiv.apply_symm_apply] at h1
            exact Sum.inl.inj (congrArg Prod.snd h1)
          have hLiftTag : ∀ (w₀ : LegAssign Dom₀ W) (l : W),
              mpTagOf (hW_np l.val l.2).1 (hW_np l.val l.2).2 (liftW w₀ l) = t := by
            intro w₀ l
            simp only [mpTagOf, liftW, Equiv.apply_symm_apply, sumTag]
            rcases t with ⟨ti, tj, tk⟩; dsimp only at hk; subst hk; rfl
          have hLiftMem : ∀ w₀ : LegAssign Dom₀ W,
              liftW w₀ ∈ Finset.univ.filter (fun w => tagOfW w = t) := by
            intro w₀
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [tagOfW]
            split_ifs with hO
            · exact hTC.1 ⟨lStar, hO⟩ hlStar_nu hlStar_nv
            · exact hLiftTag w₀ ⟨lStar, Finset.mem_sdiff.mpr ⟨hlStar_U, hO⟩⟩
          rw [← Finset.sum_subset (show Finset.univ.image liftW ⊆ Finset.univ.filter (fun w => tagOfW w = t) from by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨w₀, _, rfl⟩; exact hLiftMem w₀)]
          · rw [Finset.sum_image (fun _ _ _ _ h => hLiftInj h), Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w₀ _
            -- Product over `e : A` factors out `if e₀ ∈ A then c0 t.1 t.2.1 else 1`!
            have hFacVal : ∀ e : A,
                liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T e.val (fun l =>
                  if h : l.val ∈ O then x ⟨l.val, h⟩
                  else liftW w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
                (if e.val = e₀ then c0 t.1 t.2.1 else 1) *
                T e.val (fun l =>
                  if h : l.val ∈ O then
                    if hu : l.val = u then hu.symm ▸ i₀
                    else if hv : l.val = v then hv.symm ▸ j₀
                    else
                      have hst : sumTag (mpEquivNP Dom₀ r hu hv (x ⟨l.val, h⟩)).2 = false := by
                        exact (congrArg (fun z : Fin r × Fin r × Bool => z.2.2) (hTC.1 ⟨l.val, h⟩ hu hv)).trans hk
                      mpGetInl (mpEquivNP Dom₀ r hu hv (x ⟨l.val, h⟩)).2 hst
                  else w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) := by
              intro e
              refine liftMultiPort_eval_compat_false (hAS e.2) hk ?_ _ (fun l => ?_)
              · refine ⟨fun l hnu hnv => ?_, fun hu => ?_, fun hv => ?_⟩
                · split_ifs with hO
                  · exact hTC.1 ⟨l.val, hO⟩ hnu hnv
                  · exact hLiftTag w₀ _
                · rcases hTP.u_out with ⟨eOut, heOutnS, huOut⟩
                  have huO : u ∈ O := (hABdry u).mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, hu⟩, eOut, fun h => heOutnS (hAS h), huOut⟩
                  simp only [huO, ↓reduceDIte]; exact hTC.2.1 huO
                · rcases hTP.v_out with ⟨eOut, heOutnS, hvOut⟩
                  have hvO : v ∈ O := (hABdry v).mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, hv⟩, eOut, fun h => heOutnS (hAS h), hvOut⟩
                  simp only [hvO, ↓reduceDIte]; exact hTC.2.2 hvO
              · by_cases hlO : l.val ∈ O
                · simp only [hlO, ↓reduceDIte]
                · have hnp := hW_np l.val (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hlO⟩)
                  simp only [hlO, hnp.1, hnp.2, ↓reduceDIte]
                  dsimp only [liftW]
                  have hCast : ∀ (p : (Fin r × Fin r) × (Dom₀ l.val ⊕ PUnit))
                      (hp : p = ((t.1, t.2.1), Sum.inl (w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hlO⟩⟩)))
                      (hst : sumTag p.2 = false),
                      w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hlO⟩⟩ = mpGetInl p.2 hst := by
                    rintro _ rfl _; rfl
                  exact hCast _ (Equiv.apply_symm_apply _ _) _
            simp_rw [hFacVal, Finset.prod_mul_distrib]
            congr 1
            rw [Finset.prod_coe_sort A (fun e => if e = e₀ then c0 t.1 t.2.1 else 1)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Finset.prod_ite_eq']
          · intro w hwFilt hwNot
            by_contra hnz
            rcases hNonzeroTag w hnz with ⟨t', hTC', hWtag'⟩
            have htt' : t' = t := by
              have hwf : tagOfW w = t := (Finset.mem_filter.mp hwFilt).2
              rw [← hwf]; dsimp only [tagOfW]
              split_ifs with hO
              · exact (hTC'.1 ⟨lStar, hO⟩ hlStar_nu hlStar_nv).symm
              · exact (hWtag' ⟨lStar, Finset.mem_sdiff.mpr ⟨hlStar_U, hO⟩⟩).symm
            subst htt'
            apply hwNot
            have hst : ∀ l : W, sumTag (mpEquivNP Dom₀ r (hW_np l.val l.2).1 (hW_np l.val l.2).2 (w l)).2 = false := fun l =>
              (congrArg (fun z : Fin r × Fin r × Bool => z.2.2) (hWtag' l)).trans hk
            refine Finset.mem_image.mpr ⟨fun l => mpGetInl (mpEquivNP Dom₀ r (hW_np l.val l.2).1 (hW_np l.val l.2).2 (w l)).2 (hst l),
              Finset.mem_univ _, ?_⟩
            funext l
            dsimp only [liftW]
            apply (mpEquivNP Dom₀ r (hW_np l.val l.2).1 (hW_np l.val l.2).2).injective
            rw [Equiv.apply_symm_apply]
            have htL := hWtag' l
            have h1 := congrArg Prod.fst htL
            have h2 := congrArg (fun z : Fin r × Fin r × Bool => z.2.1) htL
            exact Prod.ext (Prod.ext h1.symm h2.symm) (mpInl_getInl _ (hst l))
        · -- `t.2.2 = true`: UNIQUE compatible `w` (all `Sum.inr PUnit.unit`) gives `(if e₀ ∈ A then c1 t.1 t.2.1 else 1) * 1`!
          simp only [eq_false hk, ↓reduceDIte]
          have hkt : t.2.2 = true := Bool.eq_true_of_not_eq_false hk
          let w₁ : LegAssign Dom' W := fun l =>
            (mpEquivNP Dom₀ r (hW_np l.val l.2).1 (hW_np l.val l.2).2).symm ((t.1, t.2.1), Sum.inr PUnit.unit)
          have hw₁Tag : ∀ l : W, mpTagOf (hW_np l.val l.2).1 (hW_np l.val l.2).2 (w₁ l) = t := by
            intro l
            simp only [mpTagOf, w₁, Equiv.apply_symm_apply, sumTag]
            rcases t with ⟨ti, tj, tk⟩; dsimp only at hkt; subst hkt; rfl
          have hw₁Mem : w₁ ∈ Finset.univ.filter (fun w => tagOfW w = t) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [tagOfW]
            split_ifs with hO
            · exact hTC.1 ⟨lStar, hO⟩ hlStar_nu hlStar_nv
            · exact hw₁Tag ⟨lStar, Finset.mem_sdiff.mpr ⟨hlStar_U, hO⟩⟩
          rw [Finset.sum_eq_single w₁]
          · have hFacVal : ∀ e : A,
                liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T e.val (fun l =>
                  if h : l.val ∈ O then x ⟨l.val, h⟩
                  else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
                if e.val = e₀ then c1 t.1 t.2.1 else 1 := by
              intro e
              refine liftMultiPort_eval_compat_true (hAS e.2) hkt ?_
              refine ⟨fun l hnu hnv => ?_, fun hu => ?_, fun hv => ?_⟩
              · split_ifs with hO
                · exact hTC.1 ⟨l.val, hO⟩ hnu hnv
                · exact hw₁Tag _
              · rcases hTP.u_out with ⟨eOut, heOutnS, huOut⟩
                have huO : u ∈ O := (hABdry u).mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, hu⟩, eOut, fun h => heOutnS (hAS h), huOut⟩
                simp only [huO, ↓reduceDIte]; exact hTC.2.1 huO
              · rcases hTP.v_out with ⟨eOut, heOutnS, hvOut⟩
                have hvO : v ∈ O := (hABdry v).mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, hv⟩, eOut, fun h => heOutnS (hAS h), hvOut⟩
                simp only [hvO, ↓reduceDIte]; exact hTC.2.2 hvO
            simp_rw [hFacVal]
            rw [Finset.prod_coe_sort A (fun e => if e = e₀ then c1 t.1 t.2.1 else 1), mul_one,
              Finset.prod_ite_eq']
            simp only [hkt, ↓reduceIte]
          · intro w hwFilt hne
            by_contra hnz
            rcases hNonzeroTag w hnz with ⟨t', hTC', hWtag'⟩
            have htt' : t' = t := by
              have hwf : tagOfW w = t := (Finset.mem_filter.mp hwFilt).2
              rw [← hwf]; dsimp only [tagOfW]
              split_ifs with hO
              · exact (hTC'.1 ⟨lStar, hO⟩ hlStar_nu hlStar_nv).symm
              · exact (hWtag' ⟨lStar, Finset.mem_sdiff.mpr ⟨hlStar_U, hO⟩⟩).symm
            subst htt'
            apply hne; funext l
            apply (mpEquivNP Dom₀ r (hW_np l.val l.2).1 (hW_np l.val l.2).2).injective
            dsimp only [w₁]; rw [Equiv.apply_symm_apply]
            have htL := hWtag' l
            have h1 := congrArg Prod.fst htL
            have h2 := congrArg (fun z : Fin r × Fin r × Bool => z.2.1) htL
            have h3 := (congrArg (fun z : Fin r × Fin r × Bool => z.2.2) htL).trans hkt
            exact Prod.ext (Prod.ext h1 h2) (mpInr_of_tag_true _ h3)
          · intro h; exact absurd hw₁Mem h
      · -- Incompatible tag `t`: every summand in fiber `t` vanishes!
        simp only [eq_false hTC, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro w hwFilt
        by_contra hnz
        rcases hNonzeroTag w hnz with ⟨t', hTC', hWtag'⟩
        have htt' : t' = t := by
          have hwf : tagOfW w = t := (Finset.mem_filter.mp hwFilt).2
          rw [← hwf]; dsimp only [tagOfW]
          split_ifs with hO
          · exact (hTC'.1 ⟨lStar, hO⟩ hlStar_nu hlStar_nv).symm
          · exact (hWtag' ⟨lStar, Finset.mem_sdiff.mpr ⟨hlStar_U, hO⟩⟩).symm
        exact hTC (htt' ▸ hTC')
    -- Outside `S`, every sub-contraction meeting `Sᶜ` is `0`!
    have hKillOut : ∀ (T : ∀ e : E, HNTensorK K Dom₀ (inc e)) (A : Finset E) (O : Finset L),
        (∃ e ∈ A, e ∉ S) →
        evalSubTNK inc (liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T) A O = 0 := by
      intro T A O ⟨e, heA, henS⟩
      funext x; unfold evalSubTNK
      apply Finset.sum_eq_zero; intro w _
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨e, heA⟩ : A))
      simp only [liftMultiPort, henS, ↓reduceDIte]
    -- Compute `twoPortMat` of `liftMultiPort T` using `hEvalSub` on `(S, {u, v})`!
    have hMatLift : ∀ (T : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (twoPortMat inc S u v hTP.uv_ne (liftMultiPort inc S u v r hNP e₀ i₀ j₀ c0 c1 T)).submatrix
          eu.symm ev.symm =
        Matrix.of (fun i j =>
          c0 i j * twoPortMat inc S u v hTP.uv_ne T i₀ j₀ + c1 i j) := by
      intro T; ext i j
      simp only [Matrix.submatrix_apply, twoPortMat, Matrix.of_apply]
      have hSBdry : IsExactBoundary inc S {u, v} :=
        (isExactBoundary_iff_eq_boundaryLegs inc S {u, v}).mpr hTP.bdry_eq.symm
      rw [hEvalSub T S {u, v} Finset.Subset.rfl hTP.conn_erased hSBdry]
      -- Only tags `(i, j, false)` and `(i, j, true)` satisfy `hTC`!
      let tF : Fin r × Fin r × Bool := (i, j, false)
      let tT : Fin r × Fin r × Bool := (i, j, true)
      have hFT : tF ≠ tT := fun h => Bool.false_ne_true (congrArg (fun z => z.2.2) h)
      have hCondIff : ∀ t : Fin r × Fin r × Bool,
          ((∀ (l : ({u, v} : Finset L)) (hnu : l.val ≠ u) (hnv : l.val ≠ v),
              mpTagOf hnu hnv (twoPortAssign hTP.uv_ne (eu.symm i) (ev.symm j) l) = t) ∧
           (∀ hu : u ∈ ({u, v} : Finset L),
              eu (twoPortAssign hTP.uv_ne (eu.symm i) (ev.symm j) ⟨u, hu⟩) = t.1) ∧
           (∀ hv : v ∈ ({u, v} : Finset L),
              ev (twoPortAssign hTP.uv_ne (eu.symm i) (ev.symm j) ⟨v, hv⟩) = t.2.1)) ↔
          (t = tF ∨ t = tT) := by
        intro ⟨ti, tj, tk⟩
        constructor
        · rintro ⟨_, hU, hV⟩
          have hi' := hU (Finset.mem_insert_self u {v})
          rw [twoPortAssign_u, Equiv.apply_symm_apply] at hi'
          have hj' := hV (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          rw [twoPortAssign_v, Equiv.apply_symm_apply] at hj'
          cases tk
          · exact Or.inl (Prod.ext hi'.symm (Prod.ext hj'.symm rfl))
          · exact Or.inr (Prod.ext hi'.symm (Prod.ext hj'.symm rfl))
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            refine ⟨fun l hnu hnv => ?_, fun hu => ?_, fun hv => ?_⟩
            · rcases Finset.mem_insert.mp l.2 with h1 | h2
              · exact absurd h1 hnu
              · exact absurd (Finset.mem_singleton.mp h2) hnv
            · rw [twoPortAssign_u, Equiv.apply_symm_apply]
            · rw [twoPortAssign_v, Equiv.apply_symm_apply]
          · rcases Prod.mk.inj h with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            refine ⟨fun l hnu hnv => ?_, fun hu => ?_, fun hv => ?_⟩
            · rcases Finset.mem_insert.mp l.2 with h1 | h2
              · exact absurd h1 hnu
              · exact absurd (Finset.mem_singleton.mp h2) hnv
            · rw [twoPortAssign_u, Equiv.apply_symm_apply]
            · rw [twoPortAssign_v, Equiv.apply_symm_apply]
      rw [← Finset.sum_subset (Finset.subset_univ ({tF, tT} : Finset (Fin r × Fin r × Bool)))]
      · rw [Finset.sum_pair hFT]
        have hCF := (hCondIff tF).mpr (Or.inl rfl)
        have hCT := (hCondIff tT).mpr (Or.inr rfl)
        have htf : ¬ (true = false) := Bool.false_ne_true.symm
        simp only [eq_true hCF, eq_true hCT, ↓reduceDIte]
        simp only [tF, tT, he₀S, eq_false htf, ↓reduceIte, Bool.false_eq_true, ↓reduceDIte, mul_one]
        congr 1; congr 1
        apply congrArg (evalSubTNK inc T S {u, v}); funext ⟨lv, hlp⟩
        rcases Finset.mem_insert.mp hlp with h1 | h2
        · subst h1; simp only [↓reduceDIte]; exact (twoPortAssign_u hTP.uv_ne i₀ j₀).symm
        · have hlv : lv = v := Finset.mem_singleton.mp h2
          subst hlv; simp only [hTP.uv_ne.symm, ↓reduceDIte]; exact (twoPortAssign_v hTP.uv_ne i₀ j₀).symm
      · intro t _ hnot
        have hnc : ¬ ((∀ (l : ({u, v} : Finset L)) (hnu : l.val ≠ u) (hnv : l.val ≠ v),
            mpTagOf hnu hnv (twoPortAssign hTP.uv_ne (eu.symm i) (ev.symm j) l) = t) ∧
            (∀ hu : u ∈ ({u, v} : Finset L),
              eu (twoPortAssign hTP.uv_ne (eu.symm i) (ev.symm j) ⟨u, hu⟩) = t.1) ∧
            (∀ hv : v ∈ ({u, v} : Finset L),
              ev (twoPortAssign hTP.uv_ne (eu.symm i) (ev.symm j) ⟨v, hv⟩) = t.2.1)) := by
          intro hc
          rcases (hCondIff t).mp hc with rfl | rfl
          · exact hnot (Finset.mem_insert_self tF {tT})
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self tT))
        simp only [hnc, ↓reduceDIte]
    rcases hTP.out_nonempty with ⟨eOut, heOut⟩
    refine ⟨Dom', inferInstance, inferInstance, eu, ev, T₁', T₂', ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hsub : p.1 ⊆ S
      · funext x
        rw [hEvalSub T₁₀ p.1 p.2 hsub (hTP.prem_conn_erased p hp hsub) (hPremBdry p hp) x,
            hEvalSub T₂₀ p.1 p.2 hsub (hTP.prem_conn_erased p hp hsub) (hPremBdry p hp) x,
            hPrem₀ p hp]
      · have hOut : ∃ e ∈ p.1, e ∉ S := by
          rw [Finset.subset_iff] at hsub; push Not at hsub; exact hsub
        rw [hKillOut T₁₀ p.1 p.2 hOut, hKillOut T₂₀ p.1 p.2 hOut]
    · exact hKillOut T₁₀ Finset.univ ∅ ⟨eOut, Finset.mem_univ eOut, heOut⟩
    · exact hKillOut T₂₀ Finset.univ ∅ ⟨eOut, Finset.mem_univ eOut, heOut⟩
    · rw [hMatLift T₁₀]
      ext i j; simp only [Matrix.of_apply, c0, c1]
      calc (X i j - Y i j) * (a - b)⁻¹ * a + (Y i j - b * ((X i j - Y i j) * (a - b)⁻¹))
          = (X i j - Y i j) * ((a - b) * (a - b)⁻¹) + Y i j := by ring
        _ = (X i j - Y i j) * 1 + Y i j := by rw [mul_inv_cancel₀ hd]
        _ = X i j := by ring
    · rw [hMatLift T₂₀]
      ext i j; simp only [Matrix.of_apply, c0, c1]; ring

/-- **HEADLINE THEOREM 1A (`multiPort_matrixPair_dichotomy`):**
Over **ANY field `K`** (in particular `ℝ` and `ℂ`), for any connected finite hypergraph
`(E, L, inc)` with connected exact-boundary premises `Prem` and any `MultiIncidenceTwoPort inc Prem S u v`,
**EITHER**:
1. Every premise-satisfying pair `(T₁, T₂)` satisfies `twoPortMat T₁ = twoPortMat T₂`, **OR**
2. For every `r : ℕ`, every `X Y : Matrix (Fin r) (Fin r) K`, and every separating twin `(T₁, T₂)`,
   there exists an enlarged-domain separating twin preserving the exact target difference with
   `S`-readouts `Matrix.fromBlocks (twoPortMat T₁) 0 0 X` and `Matrix.fromBlocks (twoPortMat T₂) 0 0 Y`! -/
theorem multiPort_matrixPair_dichotomy {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : MultiIncidenceTwoPort inc Prem S u v)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2) :
    (∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
        twoPortMat inc S u v hTP.uv_ne T₁ = twoPortMat inc S u v hTP.uv_ne T₂) ∨
    (∀ (r : ℕ) (X Y : Matrix (Fin r) (Fin r) K)
        (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
        evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅ →
        ∃ (Dom' : L → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
          (eu : Dom' u ≃ Dom u ⊕ Fin r) (ev : Dom' v ≃ Dom v ⊕ Fin r)
          (T₁' T₂' : ∀ e : E, HNTensorK K Dom' (inc e)),
          (∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2) ∧
          evalFullTNK inc T₁' ∅ emptyLegAssign - evalFullTNK inc T₂' ∅ emptyLegAssign =
            evalFullTNK inc T₁ ∅ emptyLegAssign - evalFullTNK inc T₂ ∅ emptyLegAssign ∧
          evalFullTNK inc T₁' ∅ ≠ evalFullTNK inc T₂' ∅ ∧
          (twoPortMat inc S u v hTP.uv_ne T₁').submatrix eu.symm ev.symm =
            Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0 X ∧
          (twoPortMat inc S u v hTP.uv_ne T₂').submatrix eu.symm ev.symm =
            Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₂) 0 0 Y) := by
  by_cases hAllEq :
      ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
        twoPortMat inc S u v hTP.uv_ne T₁ = twoPortMat inc S u v hTP.uv_ne T₂
  · exact Or.inl hAllEq
  · right
    have hDiff : ∃ (Dom₀ : L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
        (T₁₀ T₂₀ : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁₀ p.1 p.2 = evalSubTNK inc T₂₀ p.1 p.2) ∧
        twoPortMat inc S u v hTP.uv_ne T₁₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀ := by
      push Not at hAllEq; exact hAllEq
    have hIncAll : ∀ e : E, (inc e).Nonempty := inc_nonempty_of_conn_multiPort hAllConn hTP
    intro r X Y Dom _ _ T₁ T₂ hPrem hSep
    rcases multiPort_null_pair_universal inc Prem S u v hTP hPremConn hPremBdry hDiff r X Y with
      ⟨DomN, _, _, euN, evN, T₁N, T₂N, hPremN, hFull₁N, hFull₂N, hMat₁N, hMat₂N⟩
    let Dom' : L → Type := DomSum Dom DomN
    let T₁' := blockSum T₁ T₁N
    let T₂' := blockSum T₂ T₂N
    let eu : Dom' u ≃ Dom u ⊕ Fin r := Equiv.sumCongr (Equiv.refl (Dom u)) euN
    let ev : Dom' v ≃ Dom v ⊕ Fin r := Equiv.sumCongr (Equiv.refl (Dom v)) evN
    have hF1 : evalFullTNK inc T₁' ∅ emptyLegAssign = evalFullTNK inc T₁ ∅ emptyLegAssign := by
      unfold evalFullTNK
      rw [(connected_contract_blockSum inc T₁ T₁N Finset.univ hAllConn (fun e _ => hIncAll e)).1]
      rw [show evalSubTNK inc T₁N Finset.univ ∅ emptyLegAssign = 0 from congrFun hFull₁N emptyLegAssign, add_zero]
    have hF2 : evalFullTNK inc T₂' ∅ emptyLegAssign = evalFullTNK inc T₂ ∅ emptyLegAssign := by
      unfold evalFullTNK
      rw [(connected_contract_blockSum inc T₂ T₂N Finset.univ hAllConn (fun e _ => hIncAll e)).1]
      rw [show evalSubTNK inc T₂N Finset.univ ∅ emptyLegAssign = 0 from congrFun hFull₂N emptyLegAssign, add_zero]
    refine ⟨Dom', inferInstance, inferInstance, eu, ev, T₁', T₂',
      fun p hp => blockSum_preserves_prem inc T₁ T₂ T₁N T₂N (hPremConn p hp)
        (fun e _ => hIncAll e) (fun l hl => ((hPremBdry p hp l).mp hl).1) (hPrem p hp) (hPremN p hp),
      by rw [hF1, hF2],
      (hnTensorK_empty_ne_iff _ _).mpr (by rw [hF1, hF2]; exact (hnTensorK_empty_ne_iff _ _).mp hSep),
      ?_, ?_⟩
    · ext i j
      simp only [Matrix.submatrix_apply, T₁', eu, ev,
        twoPortMat_blockSum_of_conn hTP.uv_ne hTP.conn hTP.uv_subset_biUnion (fun e _ => hIncAll e) T₁ T₁N]
      cases i with
      | inl _ => cases j <;> rfl
      | inr i₂ =>
        cases j with
        | inl _ => rfl
        | inr j₂ => exact congrFun (congrFun hMat₁N i₂) j₂
    · ext i j
      simp only [Matrix.submatrix_apply, T₂', eu, ev,
        twoPortMat_blockSum_of_conn hTP.uv_ne hTP.conn hTP.uv_subset_biUnion (fun e _ => hIncAll e) T₂ T₂N]
      cases i with
      | inl _ => cases j <;> rfl
      | inr i₂ =>
        cases j with
        | inl _ => rfl
        | inr j₂ => exact congrFun (congrFun hMat₂N i₂) j₂

private lemma mp_toLin'_single_one {K : Type} [Field K] {m n : Type}
    [Fintype n] [DecidableEq n] (M : Matrix m n K) (j : n) (i : m) :
    Matrix.toLin' M (Pi.single j (1 : K)) i = M i j := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one]
  · intro k _ hne; simp only [Pi.single_eq_of_ne hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **HEADLINE COROLLARY 1B (`multiPort_no_nontrivial_fullImage_ratio`):**
Multi-incidence port analogue blocking every full-image injective ratio decoder `U' = D V'`. -/
theorem multiPort_no_nontrivial_fullImage_ratio {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : MultiIncidenceTwoPort inc Prem S u v)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hDiff : ∃ (Dom₀ : L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
        (T₁₀ T₂₀ : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁₀ p.1 p.2 = evalSubTNK inc T₂₀ p.1 p.2) ∧
        twoPortMat inc S u v hTP.uv_ne T₁₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPrem : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (hSep : evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅) :
    ∃ (Dom' : L → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
      (T₁' T₂' : ∀ e : E, HNTensorK K Dom' (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2) ∧
      evalFullTNK inc T₁' ∅ ≠ evalFullTNK inc T₂' ∅ ∧
      ∀ D : Matrix (Dom' u) (Dom' u) K,
        twoPortMat inc S u v hTP.uv_ne T₁' = D * twoPortMat inc S u v hTP.uv_ne T₂' →
        LinearMap.ker (Matrix.toLin' D) ⊓
          LinearMap.range (Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂')) ≠ ⊥ := by
  have hAlt2 := (multiPort_matrixPair_dichotomy (K := K) inc Prem S u v hAllConn hTP hPremConn hPremBdry).resolve_left
    (fun hAll => by
      rcases hDiff with ⟨Dom₀, _, _, T₁₀, T₂₀, hP₀, hNe⟩
      exact hNe (hAll Dom₀ T₁₀ T₂₀ hP₀))
  rcases hAlt2 1 (0 : Matrix (Fin 1) (Fin 1) K) (1 : Matrix (Fin 1) (Fin 1) K) Dom T₁ T₂ hPrem hSep with
    ⟨Dom', _, _, eu, ev, T₁', T₂', hPrem', _, hSep', hMat₁', hMat₂'⟩
  refine ⟨Dom', inferInstance, inferInstance, T₁', T₂', hPrem', hSep', fun D hD hBot => ?_⟩
  let u₀ : Dom' u := eu.symm (Sum.inr (0 : Fin 1))
  let v₀ : Dom' v := ev.symm (Sum.inr (0 : Fin 1))
  let w : Dom' u → K := Pi.single u₀ (1 : K)
  have hVw : Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂') (Pi.single v₀ (1 : K)) = w := by
    funext i; rw [mp_toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₂' (eu i)) (Sum.inr (0 : Fin 1))
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₂' i v₀ =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₂) 0 0 (1 : Matrix (Fin 1) (Fin 1) K)
          (eu i) (Sum.inr 0) from hEntry]
    dsimp only [w]
    by_cases hi : i = u₀
    · subst hi
      simp only [u₀, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
        Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      cases hEui : eu i with
      | inl _ => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      | inr b =>
        exfalso; apply hi
        have hb : b = (0 : Fin 1) := Subsingleton.elim b 0
        subst hb; exact (eu.eq_symm_apply).mpr hEui
  have hU0 : Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₁') (Pi.single v₀ (1 : K)) = 0 := by
    funext i; rw [mp_toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₁' (eu i)) (Sum.inr (0 : Fin 1))
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₁' i v₀ =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0 (0 : Matrix (Fin 1) (Fin 1) K)
          (eu i) (Sum.inr 0) from hEntry]
    cases eu i <;> simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Pi.zero_apply]
  have hwMem : w ∈ LinearMap.ker (Matrix.toLin' D) ⊓
      LinearMap.range (Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂')) :=
    ⟨by change w ∈ LinearMap.ker (Matrix.toLin' D)
        rw [LinearMap.mem_ker, ← hVw, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hD, hU0],
     ⟨Pi.single v₀ (1 : K), hVw⟩⟩
  rw [hBot, Submodule.mem_bot] at hwMem
  have h10 := congrFun hwMem u₀
  simp only [w, Pi.single_eq_same, Pi.zero_apply] at h10
  exact one_ne_zero h10

/-- **HEADLINE COROLLARY 1C (`multiPort_no_projective_involution_ratio`):**
Multi-incidence port analogue blocking every projective involution decoder `D² = c • I` on `im(V')`
over any field `K` with `(2 : K) ≠ 0`. -/
theorem multiPort_no_projective_involution_ratio {K : Type} [Field K] (hTwo : (2 : K) ≠ 0) {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : MultiIncidenceTwoPort inc Prem S u v)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hDiff : ∃ (Dom₀ : L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
        (T₁₀ T₂₀ : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁₀ p.1 p.2 = evalSubTNK inc T₂₀ p.1 p.2) ∧
        twoPortMat inc S u v hTP.uv_ne T₁₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPrem : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (hSep : evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅) :
    ∃ (Dom' : L → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
      (T₁' T₂' : ∀ e : E, HNTensorK K Dom' (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2) ∧
      evalFullTNK inc T₁' ∅ ≠ evalFullTNK inc T₂' ∅ ∧
      ∀ (D : Matrix (Dom' u) (Dom' u) K),
        twoPortMat inc S u v hTP.uv_ne T₁' = D * twoPortMat inc S u v hTP.uv_ne T₂' →
        ∀ c : K, ∃ w ∈ LinearMap.range (Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂')),
          Matrix.toLin' (D * D) w ≠ c • w := by
  have hAlt2 := (multiPort_matrixPair_dichotomy (K := K) inc Prem S u v hAllConn hTP hPremConn hPremBdry).resolve_left
    (fun hAll => by
      rcases hDiff with ⟨Dom₀, _, _, T₁₀, T₂₀, hP₀, hNe⟩
      exact hNe (hAll Dom₀ T₁₀ T₂₀ hP₀))
  let Xshear : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j => if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
  let Yid : Matrix (Fin 2) (Fin 2) K := (1 : Matrix (Fin 2) (Fin 2) K)
  rcases hAlt2 2 Xshear Yid Dom T₁ T₂ hPrem hSep with
    ⟨Dom', _, _, eu, ev, T₁', T₂', hPrem', _, hSep', hMat₁', hMat₂'⟩
  refine ⟨Dom', inferInstance, inferInstance, T₁', T₂', hPrem', hSep', fun D hD c => ?_⟩
  let u₀ : Dom' u := eu.symm (Sum.inr (0 : Fin 2))
  let u₁ : Dom' u := eu.symm (Sum.inr (1 : Fin 2))
  let v₀ : Dom' v := ev.symm (Sum.inr (0 : Fin 2))
  let v₁ : Dom' v := ev.symm (Sum.inr (1 : Fin 2))
  let w₀ : Dom' u → K := Pi.single u₀ (1 : K)
  let w₁ : Dom' u → K := Pi.single u₁ (1 : K)
  have hu01 : u₀ ≠ u₁ := fun h => by
    have h' := congrArg eu h
    simp only [u₀, u₁, Equiv.apply_symm_apply] at h'
    exact absurd (Sum.inr.inj h') (by decide)
  have hV_col : ∀ k : Fin 2,
      Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂') (Pi.single (ev.symm (Sum.inr k)) (1 : K)) =
      Pi.single (eu.symm (Sum.inr k)) (1 : K) := by
    intro k; funext i; rw [mp_toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₂' (eu i)) (Sum.inr k)
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₂' i (ev.symm (Sum.inr k)) =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₂) 0 0 Yid (eu i) (Sum.inr k) from hEntry]
    by_cases hi : i = eu.symm (Sum.inr k)
    · subst hi
      simp only [Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂, Yid, Matrix.one_apply_eq,
        Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      cases hEui : eu i with
      | inl _ => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      | inr b =>
        have hbk : b ≠ k := fun h => hi ((eu.eq_symm_apply).mpr (h ▸ hEui))
        simp only [Matrix.fromBlocks_apply₂₂, Yid, Matrix.one_apply_ne hbk]
  have hU_col0 : Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₁') (Pi.single v₀ (1 : K)) = w₀ := by
    funext i; rw [mp_toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₁' (eu i)) (Sum.inr (0 : Fin 2))
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₁' i v₀ =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0 Xshear (eu i) (Sum.inr 0) from hEntry]
    dsimp only [w₀]
    by_cases hi : i = u₀
    · subst hi
      simp only [u₀, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂, Xshear, Matrix.of_apply,
        true_or, ↓reduceIte, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      cases hEui : eu i with
      | inl _ => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      | inr b =>
        have hb0 : b ≠ 0 := fun h => hi ((eu.eq_symm_apply).mpr (h ▸ hEui))
        simp only [Matrix.fromBlocks_apply₂₂, Xshear, Matrix.of_apply, hb0, false_or, false_and, ↓reduceIte]
  have hU_col1 : Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₁') (Pi.single v₁ (1 : K)) = w₀ + w₁ := by
    funext i; rw [mp_toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₁' (eu i)) (Sum.inr (1 : Fin 2))
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₁' i v₁ =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0 Xshear (eu i) (Sum.inr 1) from hEntry]
    dsimp only [w₀, w₁]
    simp only [Pi.add_apply]
    by_cases hi0 : i = u₀
    · subst hi0
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hu01, add_zero]
      simp only [u₀, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂, Xshear, Matrix.of_apply,
        and_self, or_true, ↓reduceIte]
    · by_cases hi1 : i = u₁
      · subst hi1
        rw [Pi.single_eq_of_ne hu01.symm, Pi.single_eq_same, zero_add]
        simp only [u₁, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂, Xshear, Matrix.of_apply,
          true_or, ↓reduceIte]
      · rw [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, add_zero]
        cases hEui : eu i with
        | inl _ => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        | inr b =>
          fin_cases b
          · exact absurd ((eu.eq_symm_apply).mpr hEui) hi0
          · exact absurd ((eu.eq_symm_apply).mpr hEui) hi1
  have hDw0 : Matrix.toLin' D w₀ = w₀ := by
    have h := congrArg (fun M => Matrix.toLin' M (Pi.single v₀ (1 : K))) hD
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, hU_col0, hV_col 0] at h
    exact h.symm
  have hDw1 : Matrix.toLin' D w₁ = w₀ + w₁ := by
    have h := congrArg (fun M => Matrix.toLin' M (Pi.single v₁ (1 : K))) hD
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, hU_col1, hV_col 1] at h
    exact h.symm
  have hD2w1 : Matrix.toLin' (D * D) w₁ = (2 : K) • w₀ + w₁ := by
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, hDw1, map_add, hDw0, hDw1]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨w₁, ⟨Pi.single v₁ (1 : K), hV_col 1⟩, fun heq => ?_⟩
  rw [hD2w1] at heq
  have hAt0 := congrFun heq u₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₀, w₁, Pi.single_eq_same,
    Pi.single_eq_of_ne hu01, mul_one, add_zero, mul_zero] at hAt0
  exact hTwo hAt0

/-! #### Sharpness Counterexamples (Independently Indispensable Connectivity Hypotheses) -/

end MultiPortNoGo

section MultiPortSharpness

/-- Counterexample A (`12c-ports.md`): `f(u), g(u,v), h(u,v)` inside `S = {0,1,2}` and exterior `O(u,v)`.
Dropping port-deleted connectivity of `S` breaks the dichotomy even though every contained premise
stays port-deleted connected! -/
def sharpDropSInc : Fin 4 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {0, 1}
  | 3 => {0, 1}

def sharpDropSPrem : Finset (Finset (Fin 4) × Finset (Fin 2)) :=
  {({1}, {0, 1}), ({2}, {0, 1})}

/-- **Sharpness Theorem A (`sharpness_drop_S_conn`):**
On `sharpDropSInc` with `S = {0, 1, 2}` and `Prem = {({1}, {0,1}), ({2}, {0,1})}`:
1. All hypotheses EXCEPT `IsFactorConn (erasePorts inc 0 1) S` hold (full graph connected, `S`
   connected in `inc`, `boundaryLegs = {0, 1}`, every contained premise connected in `erasePorts`).
2. `¬ IsFactorConn (erasePorts sharpDropSInc 0 1) {0, 1, 2}`.
3. A premise-satisfying separating twin exists over every field `K` (with `twoPortMat T₁ ≠ twoPortMat T₂`).
4. Yet over EVERY field `K`, NO premise-satisfying pair `(T₁, T₂)` can realize `(I₂, I₂ + E₀₁)`
   as `twoPortMat` (or even as a `2 × 2` submatrix block)! -/
theorem sharpness_drop_S_conn :
    IsFactorConn sharpDropSInc Finset.univ ∧
    IsFactorConn sharpDropSInc {0, 1, 2} ∧
    boundaryLegs sharpDropSInc {0, 1, 2} = {0, 1} ∧
    (∀ p ∈ sharpDropSPrem, IsFactorConn (erasePorts sharpDropSInc 0 1) p.1) ∧
    (∀ p ∈ sharpDropSPrem, IsExactBoundary sharpDropSInc p.1 p.2) ∧
    ¬ IsFactorConn (erasePorts sharpDropSInc 0 1) {0, 1, 2} ∧
    (∀ (K : Type) [Field K],
      ∃ (Dom : Fin 2 → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
        (T₁ T₂ : ∀ e : Fin 4, HNTensorK K Dom (sharpDropSInc e)),
        (∀ p ∈ sharpDropSPrem, evalSubTNK sharpDropSInc T₁ p.1 p.2 = evalSubTNK sharpDropSInc T₂ p.1 p.2) ∧
        evalFullTNK sharpDropSInc T₁ ∅ ≠ evalFullTNK sharpDropSInc T₂ ∅ ∧
        twoPortMat sharpDropSInc {0, 1, 2} 0 1 (by decide) T₁ ≠
          twoPortMat sharpDropSInc {0, 1, 2} 0 1 (by decide) T₂) ∧
    (∀ (K : Type) [Field K]
        (Dom : Fin 2 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : Fin 4, HNTensorK K Dom (sharpDropSInc e)),
        (∀ p ∈ sharpDropSPrem, evalSubTNK sharpDropSInc T₁ p.1 p.2 = evalSubTNK sharpDropSInc T₂ p.1 p.2) →
        ∀ (i₀ : Dom 0) (j₀ j₁ : Dom 1),
          ¬ (twoPortMat sharpDropSInc {0, 1, 2} 0 1 (by decide) T₁ i₀ j₀ = 1 ∧
             twoPortMat sharpDropSInc {0, 1, 2} 0 1 (by decide) T₁ i₀ j₁ = 0 ∧
             twoPortMat sharpDropSInc {0, 1, 2} 0 1 (by decide) T₂ i₀ j₁ = 1)) := by
  have hAdj0 : ∀ e : Fin 4, FactorAdj sharpDropSInc 0 e := fun e => by
    refine ⟨0, Finset.mem_inter.mpr ⟨by simp [sharpDropSInc], ?_⟩⟩
    fin_cases e <;> simp [sharpDropSInc]
  have hConnU : IsFactorConn sharpDropSInc Finset.univ :=
    ⟨⟨0, Finset.mem_univ 0⟩, fun e₁ _ e₂ _ =>
      Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨Finset.mem_univ e₁, Finset.mem_univ 0, factorAdj_symm _ (hAdj0 e₁)⟩)
        (Relation.ReflTransGen.single ⟨Finset.mem_univ 0, Finset.mem_univ e₂, hAdj0 e₂⟩)⟩
  have hConnS : IsFactorConn sharpDropSInc {0, 1, 2} :=
    ⟨⟨0, by simp⟩, fun e₁ he₁ e₂ he₂ =>
      Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨he₁, by simp, factorAdj_symm _ (hAdj0 e₁)⟩)
        (Relation.ReflTransGen.single ⟨by simp, he₂, hAdj0 e₂⟩)⟩
  have hBdryS : boundaryLegs sharpDropSInc {0, 1, 2} = {0, 1} := by decide
  have hPremConn : ∀ p ∈ sharpDropSPrem, IsFactorConn (erasePorts sharpDropSInc 0 1) p.1 := by
    intro p hp
    simp only [sharpDropSPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨1, by simp⟩, fun a ha b hb => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
    · exact ⟨⟨2, by simp⟩, fun a ha b hb => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
  have hPremBdry : ∀ p ∈ sharpDropSPrem, IsExactBoundary sharpDropSInc p.1 p.2 := by
    intro p hp
    simp only [sharpDropSPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      exact (isExactBoundary_iff_eq_boundaryLegs _ _ _).mpr (by decide)
  have hNotConn : ¬ IsFactorConn (erasePorts sharpDropSInc 0 1) {0, 1, 2} := by
    intro hC
    have hp := hC.2 0 (by simp) 1 (by simp)
    cases hp using Relation.ReflTransGen.head_induction_on with
    | head hstep _ =>
      rcases hstep.2.2 with ⟨l, hl⟩
      have hl0 := (Finset.mem_inter.mp hl).1
      fin_cases l <;> simp [erasePorts, sharpDropSInc] at hl0
  -- Helper: evaluate `twoPortMat` on `sharpDropSInc` explicitly as `f(i) * g(i,j) * h(i,j)`!
  have hMatForm : ∀ (K : Type) [Field K]
      (Dom : Fin 2 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
      (T : ∀ e : Fin 4, HNTensorK K Dom (sharpDropSInc e)) (i : Dom 0) (j : Dom 1),
      twoPortMat sharpDropSInc {0, 1, 2} 0 1 (by decide) T i j =
        T 0 (fun l => (show l.val = 0 by simpa only [sharpDropSInc, Finset.mem_singleton] using l.2).symm ▸ i) *
        (evalSubTNK sharpDropSInc T {1} {0, 1} (twoPortAssign (by decide) i j) *
         evalSubTNK sharpDropSInc T {2} {0, 1} (twoPortAssign (by decide) i j)) := by
    intro K _ Dom _ _ T i j
    have hEval : ∀ (A : Finset (Fin 4)) (hSub : A.biUnion sharpDropSInc ⊆ {0, 1}),
        evalSubTNK sharpDropSInc T A {0, 1} (twoPortAssign (by decide) i j) =
        ∏ e ∈ A, if he : e ∈ A then
          T e (fun l => twoPortAssign (by decide) i j ⟨l.val, hSub (Finset.mem_biUnion.mpr ⟨e, he, l.2⟩)⟩)
        else 1 := by
      intro A hSub
      have hW0 : (A.biUnion sharpDropSInc) \ ({0, 1} : Finset (Fin 2)) = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr hSub
      unfold evalSubTNK
      let w0 : LegAssign Dom ((A.biUnion sharpDropSInc) \ {0, 1}) :=
        fun l => False.elim (Finset.notMem_empty l.val (hW0 ▸ l.2))
      rw [Finset.sum_eq_single w0]
      · rw [← Finset.prod_coe_sort A]
        apply Finset.prod_congr rfl; intro e _
        simp only [e.2, ↓reduceDIte]
        apply congrArg (T e.val); funext l
        have hl : l.val ∈ ({0, 1} : Finset (Fin 2)) := hSub (Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩)
        simp only [hl, ↓reduceDIte]
      · intro w _ hne; exfalso; apply hne; funext l
        exact False.elim (Finset.notMem_empty l.val (hW0 ▸ l.2))
      · intro h; exact absurd (Finset.mem_univ w0) h
    have hSubS : ({0, 1, 2} : Finset (Fin 4)).biUnion sharpDropSInc ⊆ {0, 1} := by decide
    have hSub1 : ({1} : Finset (Fin 4)).biUnion sharpDropSInc ⊆ {0, 1} := by decide
    have hSub2 : ({2} : Finset (Fin 4)).biUnion sharpDropSInc ⊆ {0, 1} := by decide
    simp only [twoPortMat, Matrix.of_apply]
    rw [hEval _ hSubS, hEval _ hSub1, hEval _ hSub2]
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
    simp only [Finset.mem_insert_self, Finset.mem_insert_of_mem, Finset.mem_singleton_self, ↓reduceDIte]
    congr 1
    apply congrArg (T 0); funext ⟨lv, hlv⟩
    have h0 : lv = 0 := by simpa [sharpDropSInc] using hlv
    subst h0; exact twoPortAssign_u (by decide : (0 : Fin 2) ≠ 1) i j
  refine ⟨hConnU, hConnS, hBdryS, hPremConn, hPremBdry, hNotConn, ?_, ?_⟩
  · intro K _
    let T₁ : ∀ e : Fin 4, HNTensorK K (fun _ => PUnit) (sharpDropSInc e) := fun _ _ => 1
    let T₂ : ∀ e : Fin 4, HNTensorK K (fun _ => PUnit) (sharpDropSInc e) :=
      fun e _ => if e = 0 then 0 else 1
    have hEvalUnit : ∀ (T : ∀ e : Fin 4, HNTensorK K (fun _ => PUnit) (sharpDropSInc e))
        (A : Finset (Fin 4)) (O : Finset (Fin 2)) (x : LegAssign (fun _ => PUnit) O),
        evalSubTNK sharpDropSInc T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := by
      intro T A O x; unfold evalSubTNK
      rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
      · rw [← Finset.prod_coe_sort A]
      · intro w _ hne; exact absurd (funext fun _ => rfl) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨fun _ => PUnit, inferInstance, inferInstance, T₁, T₂, ?_, ?_, ?_⟩
    · intro p hp
      simp only [sharpDropSPrem, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> (funext x; rw [hEvalUnit, hEvalUnit]; simp [T₁, T₂])
    · intro h
      have h0 := congrFun h emptyLegAssign
      unfold evalFullTNK at h0
      rw [hEvalUnit, hEvalUnit, Fin.prod_univ_four, Fin.prod_univ_four] at h0
      simp only [T₁, T₂, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul] at h0
      exact one_ne_zero h0
    · intro h
      have h0 := congrFun (congrFun h PUnit.unit) PUnit.unit
      simp only [twoPortMat, Matrix.of_apply] at h0
      rw [hEvalUnit, hEvalUnit] at h0
      have hp1 : (∏ e ∈ ({0, 1, 2} : Finset (Fin 4)), T₁ e (fun _ => PUnit.unit)) = 1 := by
        simp [T₁]
      have hp2 : (∏ e ∈ ({0, 1, 2} : Finset (Fin 4)), T₂ e (fun _ => PUnit.unit)) = 0 := by
        apply Finset.prod_eq_zero (by simp : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))
        simp [T₂]
      rw [hp1, hp2] at h0
      exact one_ne_zero h0
  · intro K _ Dom _ _ T₁ T₂ hPrem i₀ j₀ j₁ ⟨h10, h11, h21⟩
    have hP1 := hPrem ({1}, {0, 1}) (by simp [sharpDropSPrem])
    have hP2 := hPrem ({2}, {0, 1}) (by simp [sharpDropSPrem])
    rw [hMatForm K Dom T₁ i₀ j₀] at h10
    rw [hMatForm K Dom T₁ i₀ j₁] at h11
    rw [hMatForm K Dom T₂ i₀ j₁, ← hP1, ← hP2] at h21
    have hf1_ne : T₁ 0 (fun l => (show l.val = 0 by simpa only [sharpDropSInc, Finset.mem_singleton] using l.2).symm ▸ i₀) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h10; exact zero_ne_one h10
    have hC_eq0 : evalSubTNK sharpDropSInc T₁ {1} {0, 1} (twoPortAssign (by decide) i₀ j₁) *
        evalSubTNK sharpDropSInc T₁ {2} {0, 1} (twoPortAssign (by decide) i₀ j₁) = 0 :=
      (mul_eq_zero.mp h11).resolve_left hf1_ne
    rw [hC_eq0, mul_zero] at h21
    exact zero_ne_one h21

/-- Counterexample B (`12c-ports.md`): `F₁(u,v,w₁), F₂(u,v,w₂), F₃(u,v,w₃), D(w₁,w₂,w₃)` inside
`S = {0,1,2,3}` and exterior `O(u,v)`. Deleting `{u,v}` keeps `S` connected (via `D`), while the
contained pair premises `{0,1}, {1,2}, {0,2}` become disconnected! -/
def sharpDropPremInc : Fin 5 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 3}
  | 2 => {0, 1, 4}
  | 3 => {2, 3, 4}
  | 4 => {0, 1}

def sharpDropPremSet : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  { ({0, 1}, {0, 1, 2, 3}),
    ({1, 2}, {0, 1, 3, 4}),
    ({0, 2}, {0, 1, 2, 4}),
    ({3}, {2, 3, 4}) }

/-- **Sharpness Theorem B (`sharpness_drop_prem_conn`):**
On `sharpDropPremInc` with `S = {0, 1, 2, 3}` and `Prem = sharpDropPremSet`:
1. `IsFactorConn (erasePorts sharpDropPremInc 0 1) {0, 1, 2, 3}` HOLDS (via cap `3 = D`),
   `boundaryLegs = {0, 1}`, full graph connected, all premises connected in `inc` and exact-boundary.
2. `¬ IsFactorConn (erasePorts sharpDropPremInc 0 1) {0, 1}` (dropping contained-premise connectivity).
3. Over any field `K` with `(2 : K) ≠ 0` (in particular `ℝ`), a separating twin exists (`1 ≠ -1`).
4. Yet over **EVERY** field `K` and **EVERY** finite domain `Dom`, every premise-satisfying pair
   satisfies `(twoPortMat T₁ i j) ^ 2 = (twoPortMat T₂ i j) ^ 2` entrywise (ruling out `([1], [0])`)! -/
theorem sharpness_drop_prem_conn :
    IsFactorConn sharpDropPremInc Finset.univ ∧
    IsFactorConn (erasePorts sharpDropPremInc 0 1) {0, 1, 2, 3} ∧
    boundaryLegs sharpDropPremInc {0, 1, 2, 3} = {0, 1} ∧
    (∀ p ∈ sharpDropPremSet, IsFactorConn sharpDropPremInc p.1) ∧
    (∀ p ∈ sharpDropPremSet, IsExactBoundary sharpDropPremInc p.1 p.2) ∧
    ¬ IsFactorConn (erasePorts sharpDropPremInc 0 1) {0, 1} ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∃ (Dom : Fin 5 → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
        (T₁ T₂ : ∀ e : Fin 5, HNTensorK K Dom (sharpDropPremInc e)),
        (∀ p ∈ sharpDropPremSet, evalSubTNK sharpDropPremInc T₁ p.1 p.2 = evalSubTNK sharpDropPremInc T₂ p.1 p.2) ∧
        evalFullTNK sharpDropPremInc T₁ ∅ ≠ evalFullTNK sharpDropPremInc T₂ ∅) ∧
    (∀ (K : Type) [Field K]
        (Dom : Fin 5 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : Fin 5, HNTensorK K Dom (sharpDropPremInc e)),
        (∀ p ∈ sharpDropPremSet, evalSubTNK sharpDropPremInc T₁ p.1 p.2 = evalSubTNK sharpDropPremInc T₂ p.1 p.2) →
        ∀ (i : Dom 0) (j : Dom 1),
          (twoPortMat sharpDropPremInc {0, 1, 2, 3} 0 1 (by decide) T₁ i j) ^ 2 =
          (twoPortMat sharpDropPremInc {0, 1, 2, 3} 0 1 (by decide) T₂ i j) ^ 2) := by
  have hAdj3E : ∀ e ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
      Relation.ReflTransGen (fun a b => a ∈ ({0, 1, 2, 3} : Finset (Fin 5)) ∧
        b ∈ ({0, 1, 2, 3} : Finset (Fin 5)) ∧ FactorAdj (erasePorts sharpDropPremInc 0 1) a b) 3 e := by
    intro e he
    fin_cases e
    · exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨2, by decide⟩⟩
    · exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨3, by decide⟩⟩
    · exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨4, by decide⟩⟩
    · exact Relation.ReflTransGen.refl
    · simp at he
  have hConnSE : IsFactorConn (erasePorts sharpDropPremInc 0 1) {0, 1, 2, 3} := by
    refine ⟨⟨3, by simp⟩, fun e₁ he₁ e₂ he₂ => ?_⟩
    have h1 : Relation.ReflTransGen (fun a b => a ∈ ({0, 1, 2, 3} : Finset (Fin 5)) ∧
        b ∈ ({0, 1, 2, 3} : Finset (Fin 5)) ∧ FactorAdj (erasePorts sharpDropPremInc 0 1) a b) e₁ 3 := by
      have hr := hAdj3E e₁ he₁
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, factorAdj_symm _ hstep.2.2⟩ (ih hstep.1)
    exact Relation.ReflTransGen.trans h1 (hAdj3E e₂ he₂)
  have hConnU : IsFactorConn sharpDropPremInc Finset.univ := by
    have hTo0 : ∀ e : Fin 5,
        Relation.ReflTransGen (fun a b => a ∈ (Finset.univ : Finset (Fin 5)) ∧
          b ∈ (Finset.univ : Finset (Fin 5)) ∧ FactorAdj sharpDropPremInc a b) 0 e := by
      intro e; fin_cases e
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, ⟨0, by decide⟩⟩
      · exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, ⟨0, by decide⟩⟩
      · exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, ⟨2, by decide⟩⟩
      · exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, ⟨0, by decide⟩⟩
    refine ⟨⟨0, Finset.mem_univ 0⟩, fun e₁ _ e₂ _ => ?_⟩
    have h1 : Relation.ReflTransGen (fun a b => a ∈ (Finset.univ : Finset (Fin 5)) ∧
        b ∈ (Finset.univ : Finset (Fin 5)) ∧ FactorAdj sharpDropPremInc a b) e₁ 0 := by
      have hr := hTo0 e₁
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, factorAdj_symm _ hstep.2.2⟩ (ih (Finset.mem_univ _))
    exact Relation.ReflTransGen.trans h1 (hTo0 e₂)
  have hBdryS : boundaryLegs sharpDropPremInc {0, 1, 2, 3} = {0, 1} := by decide
  have hPremConn : ∀ p ∈ sharpDropPremSet, IsFactorConn sharpDropPremInc p.1 := by
    intro p hp
    simp only [sharpDropPremSet, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨⟨0, by simp⟩, fun a ha b hb => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Relation.ReflTransGen.refl
      · rw [Finset.mem_singleton.mp hb']; exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨0, by decide⟩⟩
      · rw [Finset.mem_singleton.mp ha']; exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨0, by decide⟩⟩
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    · refine ⟨⟨1, by simp⟩, fun a ha b hb => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Relation.ReflTransGen.refl
      · rw [Finset.mem_singleton.mp hb']; exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨0, by decide⟩⟩
      · rw [Finset.mem_singleton.mp ha']; exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨0, by decide⟩⟩
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    · refine ⟨⟨0, by simp⟩, fun a ha b hb => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Relation.ReflTransGen.refl
      · rw [Finset.mem_singleton.mp hb']; exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨0, by decide⟩⟩
      · rw [Finset.mem_singleton.mp ha']; exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨0, by decide⟩⟩
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    · exact ⟨⟨3, by simp⟩, fun a ha b hb => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
  have hPremBdry : ∀ p ∈ sharpDropPremSet, IsExactBoundary sharpDropPremInc p.1 p.2 := by
    intro p hp
    simp only [sharpDropPremSet, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact (isExactBoundary_iff_eq_boundaryLegs _ _ _).mpr (by decide)
  have hNotConn01 : ¬ IsFactorConn (erasePorts sharpDropPremInc 0 1) {0, 1} := by
    intro hC
    have hStay : ∀ {a b : Fin 5},
        Relation.ReflTransGen (fun x y => x ∈ ({0, 1} : Finset (Fin 5)) ∧
          y ∈ ({0, 1} : Finset (Fin 5)) ∧ FactorAdj (erasePorts sharpDropPremInc 0 1) x y) a b →
        a = 0 → b = 0 := by
      intro a b hpath
      induction hpath with
      | refl => intro ha; exact ha
      | @tail x y _ hxy ih =>
        intro ha
        have hx0 : x = 0 := ih ha
        subst hx0
        rcases Finset.mem_insert.mp hxy.2.1 with rfl | hy1
        · rfl
        · have hy1' : y = 1 := Finset.mem_singleton.mp hy1
          subst hy1'
          rcases hxy.2.2 with ⟨l', hl'⟩
          have : ¬ (l' ∈ erasePorts sharpDropPremInc 0 1 0 ∧ l' ∈ erasePorts sharpDropPremInc 0 1 1) := by
            fin_cases l' <;> decide
          exact absurd (Finset.mem_inter.mp hl') this
    exact absurd (hStay (hC.2 0 (by simp) 1 (by simp)) rfl) (by decide)
  refine ⟨hConnU, hConnSE, hBdryS, hPremConn, hPremBdry, hNotConn01, ?_, ?_⟩
  · -- Separating twin over any field with `2 ≠ 0`: `F_i = 1` vs `-1`, `D = O = 1`
    intro K _ hTwo
    let T₁ : ∀ e : Fin 5, HNTensorK K (fun _ => PUnit) (sharpDropPremInc e) := fun _ _ => 1
    let T₂ : ∀ e : Fin 5, HNTensorK K (fun _ => PUnit) (sharpDropPremInc e) :=
      fun e _ => if e = 3 ∨ e = 4 then 1 else -1
    have hEvalUnit : ∀ (T : ∀ e : Fin 5, HNTensorK K (fun _ => PUnit) (sharpDropPremInc e))
        (A : Finset (Fin 5)) (O : Finset (Fin 5)) (x : LegAssign (fun _ => PUnit) O),
        evalSubTNK sharpDropPremInc T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := by
      intro T A O x; unfold evalSubTNK
      rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
      · rw [← Finset.prod_coe_sort A]
      · intro w _ hne; exact absurd (funext fun _ => rfl) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨fun _ => PUnit, inferInstance, inferInstance, T₁, T₂, ?_, ?_⟩
    · intro p hp
      simp only [sharpDropPremSet, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> (funext x; rw [hEvalUnit, hEvalUnit]; simp [T₁, T₂])
    · intro h
      have h0 := congrFun h emptyLegAssign
      unfold evalFullTNK at h0
      rw [hEvalUnit, hEvalUnit, Fin.prod_univ_five, Fin.prod_univ_five] at h0
      simp only [T₁, T₂, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte, mul_one, one_mul,
        neg_mul, neg_neg] at h0
      have h20 : (2 : K) = 0 := by
        calc (2 : K) = 1 - (-1) := by ring
          _ = 1 - 1 := by rw [← h0]
          _ = 0 := sub_self 1
      exact hTwo h20
  · -- Universal entrywise square identity `(M₁ i j)^2 = (M₂ i j)^2` over ANY field `K`!
    intro K _ Dom _ _ T₁ T₂ hPrem i j
    -- Define the 3 fiber vectors `f k x` (`T₁`) and `g k x` (`T₂`) and common cap `d`!
    let mk0 (x : Dom 2) : LegAssign Dom (sharpDropPremInc 0) := fun l =>
      if h0 : l.val = 0 then h0.symm ▸ i
      else if h1 : l.val = 1 then h1.symm ▸ j
      else (by have hm : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by
                 simpa only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] using l.2
               exact (hm.resolve_left h0).resolve_left h1 : l.val = 2).symm ▸ x
    let mk1 (x : Dom 3) : LegAssign Dom (sharpDropPremInc 1) := fun l =>
      if h0 : l.val = 0 then h0.symm ▸ i
      else if h1 : l.val = 1 then h1.symm ▸ j
      else (by have hm : l.val = 0 ∨ l.val = 1 ∨ l.val = 3 := by
                 simpa only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] using l.2
               exact (hm.resolve_left h0).resolve_left h1 : l.val = 3).symm ▸ x
    let mk2 (x : Dom 4) : LegAssign Dom (sharpDropPremInc 2) := fun l =>
      if h0 : l.val = 0 then h0.symm ▸ i
      else if h1 : l.val = 1 then h1.symm ▸ j
      else (by have hm : l.val = 0 ∨ l.val = 1 ∨ l.val = 4 := by
                 simpa only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] using l.2
               exact (hm.resolve_left h0).resolve_left h1 : l.val = 4).symm ▸ x
    let mk3 (x : Dom 2 × Dom 3 × Dom 4) : LegAssign Dom (sharpDropPremInc 3) := fun l =>
      if h2 : l.val = 2 then h2.symm ▸ x.1
      else if h3 : l.val = 3 then h3.symm ▸ x.2.1
      else (by have hm : l.val = 2 ∨ l.val = 3 ∨ l.val = 4 := by
                 simpa only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] using l.2
               exact (hm.resolve_left h2).resolve_left h3 : l.val = 4).symm ▸ x.2.2
    -- Extract the 4 premise equalities!
    have hNoInt : ∀ (A O : Finset (Fin 5)) (hSub : A.biUnion sharpDropPremInc ⊆ O)
        (T : ∀ e : Fin 5, HNTensorK K Dom (sharpDropPremInc e)) (x : LegAssign Dom O),
        evalSubTNK sharpDropPremInc T A O x =
          ∏ e ∈ A, if he : e ∈ A then
            T e (fun l => x ⟨l.val, hSub (Finset.mem_biUnion.mpr ⟨e, he, l.2⟩)⟩)
          else 1 := by
      intro A O hSub T x
      have hW0 : (A.biUnion sharpDropPremInc) \ O = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hSub
      unfold evalSubTNK
      let w0 : LegAssign Dom ((A.biUnion sharpDropPremInc) \ O) :=
        fun l => False.elim (Finset.notMem_empty l.val (hW0 ▸ l.2))
      rw [Finset.sum_eq_single w0]
      · rw [← Finset.prod_coe_sort A]
        apply Finset.prod_congr rfl; intro e _
        simp only [e.2, ↓reduceDIte]
        apply congrArg (T e.val); funext l
        have hl : l.val ∈ O := hSub (Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩)
        simp only [hl, ↓reduceDIte]
      · intro w _ hne; exfalso; apply hne; funext l
        exact False.elim (Finset.notMem_empty l.val (hW0 ▸ l.2))
      · intro h; exact absurd (Finset.mem_univ w0) h
    have hEq01 : ∀ (x2 : Dom 2) (x3 : Dom 3),
        T₁ 0 (mk0 x2) * T₁ 1 (mk1 x3) = T₂ 0 (mk0 x2) * T₂ 1 (mk1 x3) := by
      intro x2 x3
      let ass : LegAssign Dom ({0, 1, 2, 3} : Finset (Fin 5)) := fun l =>
        if h0 : l.val = 0 then h0.symm ▸ i
        else if h1 : l.val = 1 then h1.symm ▸ j
        else if h2 : l.val = 2 then h2.symm ▸ x2
        else (by have hm : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by
                   simpa only [Finset.mem_insert, Finset.mem_singleton] using l.2
                 exact ((hm.resolve_left h0).resolve_left h1).resolve_left h2 : l.val = 3).symm ▸ x3
      have h := congrFun (hPrem ({0, 1}, {0, 1, 2, 3}) (by simp [sharpDropPremSet])) ass
      rw [hNoInt _ _ (by decide), hNoInt _ _ (by decide),
          Finset.prod_pair (by decide : (0 : Fin 5) ≠ 1),
          Finset.prod_pair (by decide : (0 : Fin 5) ≠ 1)] at h
      simp only [Finset.mem_insert_self, Finset.mem_insert_of_mem, Finset.mem_singleton_self, ↓reduceDIte] at h
      have ha0 : ∀ hf : ∀ l : sharpDropPremInc 0, l.val ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
          (fun l : sharpDropPremInc 0 => ass ⟨l.val, hf l⟩) = mk0 x2 := by
        intro hf; funext ⟨lv, hlv⟩
        simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        rcases hlv with rfl | rfl | rfl <;> simp [ass, mk0]
      have ha1 : ∀ hf : ∀ l : sharpDropPremInc 1, l.val ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
          (fun l : sharpDropPremInc 1 => ass ⟨l.val, hf l⟩) = mk1 x3 := by
        intro hf; funext ⟨lv, hlv⟩
        simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        rcases hlv with rfl | rfl | rfl <;> simp [ass, mk1]
      rw [ha0, ha1] at h; exact h
    have hEq12 : ∀ (x3 : Dom 3) (x4 : Dom 4),
        T₁ 1 (mk1 x3) * T₁ 2 (mk2 x4) = T₂ 1 (mk1 x3) * T₂ 2 (mk2 x4) := by
      intro x3 x4
      let ass : LegAssign Dom ({0, 1, 3, 4} : Finset (Fin 5)) := fun l =>
        if h0 : l.val = 0 then h0.symm ▸ i
        else if h1 : l.val = 1 then h1.symm ▸ j
        else if h3 : l.val = 3 then h3.symm ▸ x3
        else (by have hm : l.val = 0 ∨ l.val = 1 ∨ l.val = 3 ∨ l.val = 4 := by
                   simpa only [Finset.mem_insert, Finset.mem_singleton] using l.2
                 exact ((hm.resolve_left h0).resolve_left h1).resolve_left h3 : l.val = 4).symm ▸ x4
      have h := congrFun (hPrem ({1, 2}, {0, 1, 3, 4}) (by simp [sharpDropPremSet])) ass
      rw [hNoInt _ _ (by decide), hNoInt _ _ (by decide),
          Finset.prod_pair (by decide : (1 : Fin 5) ≠ 2),
          Finset.prod_pair (by decide : (1 : Fin 5) ≠ 2)] at h
      simp only [Finset.mem_insert_self, Finset.mem_insert_of_mem, Finset.mem_singleton_self, ↓reduceDIte] at h
      have ha1 : ∀ hf : ∀ l : sharpDropPremInc 1, l.val ∈ ({0, 1, 3, 4} : Finset (Fin 5)),
          (fun l : sharpDropPremInc 1 => ass ⟨l.val, hf l⟩) = mk1 x3 := by
        intro hf; funext ⟨lv, hlv⟩
        simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        rcases hlv with rfl | rfl | rfl <;> simp [ass, mk1]
      have ha2 : ∀ hf : ∀ l : sharpDropPremInc 2, l.val ∈ ({0, 1, 3, 4} : Finset (Fin 5)),
          (fun l : sharpDropPremInc 2 => ass ⟨l.val, hf l⟩) = mk2 x4 := by
        intro hf; funext ⟨lv, hlv⟩
        simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        rcases hlv with rfl | rfl | rfl <;> simp [ass, mk2]
      rw [ha1, ha2] at h; exact h
    have hEq02 : ∀ (x2 : Dom 2) (x4 : Dom 4),
        T₁ 0 (mk0 x2) * T₁ 2 (mk2 x4) = T₂ 0 (mk0 x2) * T₂ 2 (mk2 x4) := by
      intro x2 x4
      let ass : LegAssign Dom ({0, 1, 2, 4} : Finset (Fin 5)) := fun l =>
        if h0 : l.val = 0 then h0.symm ▸ i
        else if h1 : l.val = 1 then h1.symm ▸ j
        else if h2 : l.val = 2 then h2.symm ▸ x2
        else (by have hm : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 4 := by
                   simpa only [Finset.mem_insert, Finset.mem_singleton] using l.2
                 exact ((hm.resolve_left h0).resolve_left h1).resolve_left h2 : l.val = 4).symm ▸ x4
      have h := congrFun (hPrem ({0, 2}, {0, 1, 2, 4}) (by simp [sharpDropPremSet])) ass
      rw [hNoInt _ _ (by decide), hNoInt _ _ (by decide),
          Finset.prod_pair (by decide : (0 : Fin 5) ≠ 2),
          Finset.prod_pair (by decide : (0 : Fin 5) ≠ 2)] at h
      simp only [Finset.mem_insert_self, Finset.mem_insert_of_mem, Finset.mem_singleton_self, ↓reduceDIte] at h
      have ha0 : ∀ hf : ∀ l : sharpDropPremInc 0, l.val ∈ ({0, 1, 2, 4} : Finset (Fin 5)),
          (fun l : sharpDropPremInc 0 => ass ⟨l.val, hf l⟩) = mk0 x2 := by
        intro hf; funext ⟨lv, hlv⟩
        simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        rcases hlv with rfl | rfl | rfl <;> simp [ass, mk0]
      have ha2 : ∀ hf : ∀ l : sharpDropPremInc 2, l.val ∈ ({0, 1, 2, 4} : Finset (Fin 5)),
          (fun l : sharpDropPremInc 2 => ass ⟨l.val, hf l⟩) = mk2 x4 := by
        intro hf; funext ⟨lv, hlv⟩
        simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        rcases hlv with rfl | rfl | rfl <;> simp [ass, mk2]
      rw [ha0, ha2] at h; exact h
    have hEq3 : ∀ p : Dom 2 × Dom 3 × Dom 4, T₁ 3 (mk3 p) = T₂ 3 (mk3 p) := by
      intro p
      let ass : LegAssign Dom ({2, 3, 4} : Finset (Fin 5)) := fun l => mk3 p ⟨l.val, l.2⟩
      have h := congrFun (hPrem ({3}, {2, 3, 4}) (by simp [sharpDropPremSet])) ass
      dsimp only at h
      rw [hNoInt {3} {2, 3, 4} (by decide), hNoInt {3} {2, 3, 4} (by decide),
          Finset.prod_singleton, Finset.prod_singleton] at h
      simp only [Finset.mem_singleton_self, ↓reduceDIte] at h
      exact h
    -- Express `twoPortMat` as `∑ p : Dom 2 × Dom 3 × Dom 4, T 0 (mk0 p.1) * T 1 (mk1 p.2.1) * T 2 (mk2 p.2.2) * T 3 (mk3 p)`!
    have hMatSum : ∀ T : ∀ e : Fin 5, HNTensorK K Dom (sharpDropPremInc e),
        twoPortMat sharpDropPremInc {0, 1, 2, 3} 0 1 (by decide) T i j =
          ∑ p : Dom 2 × Dom 3 × Dom 4,
            (T 0 (mk0 p.1) * T 1 (mk1 p.2.1) * T 2 (mk2 p.2.2)) * T 3 (mk3 p) := by
      intro T
      simp only [twoPortMat, Matrix.of_apply]
      unfold evalSubTNK
      have hW : (({0, 1, 2, 3} : Finset (Fin 5)).biUnion sharpDropPremInc) \ ({0, 1} : Finset (Fin 5)) = {2, 3, 4} := by
        decide
      let eW : (Dom 2 × Dom 3 × Dom 4) ≃
          LegAssign Dom ((({0, 1, 2, 3} : Finset (Fin 5)).biUnion sharpDropPremInc) \ {0, 1}) :=
        { toFun := fun p l => mk3 p ⟨l.val, by change l.val ∈ ({2, 3, 4} : Finset (Fin 5)); rw [← hW]; exact l.2⟩
          invFun := fun w =>
            (w ⟨2, by rw [hW]; decide⟩, w ⟨3, by rw [hW]; decide⟩, w ⟨4, by rw [hW]; decide⟩)
          left_inv := fun ⟨a, b, c⟩ => by simp [mk3]
          right_inv := fun w => by
            funext ⟨lv, hlv⟩
            have hlv' : lv ∈ ({2, 3, 4} : Finset (Fin 5)) := hW ▸ hlv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hlv'
            rcases hlv' with rfl | rfl | rfl <;> simp [mk3] }
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro p _
      have hProdCoe :
          (∏ e : ({0, 1, 2, 3} : Finset (Fin 5)),
            T e.val (fun l => if h : l.val ∈ ({0, 1} : Finset (Fin 5)) then
                twoPortAssign (by decide) i j ⟨l.val, h⟩
              else eW p ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
          ∏ e ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
            if he : e ∈ ({0, 1, 2, 3} : Finset (Fin 5)) then
              T e (fun l => if h : l.val ∈ ({0, 1} : Finset (Fin 5)) then
                  twoPortAssign (by decide) i j ⟨l.val, h⟩
                else eW p ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, l.2⟩, h⟩⟩)
            else 1 := by
        rw [← Finset.prod_coe_sort ({0, 1, 2, 3} : Finset (Fin 5))]
        apply Finset.prod_congr rfl; intro e _; simp only [e.2, ↓reduceDIte]
      have h3m : (3 : Fin 5) ∈ ({0, 1, 2, 3} : Finset (Fin 5)) := by decide
      rw [hProdCoe,
          Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5))),
          Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
          Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
          Finset.prod_singleton]
      simp only [Finset.mem_insert_self, Finset.mem_insert_of_mem, h3m, ↓reduceDIte]
      rw [show T 0 _ * (T 1 _ * (T 2 _ * T 3 _)) = (T 0 _ * T 1 _ * T 2 _) * T 3 _ by ring]
      congr 1
      · congr 1
        · congr 1
          · apply congrArg (T 0); funext ⟨lv, hlv⟩
            simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
            rcases hlv with rfl | rfl | rfl <;> simp [mk0, mk3, eW, twoPortAssign_u, twoPortAssign_v]
          · apply congrArg (T 1); funext ⟨lv, hlv⟩
            simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
            rcases hlv with rfl | rfl | rfl <;> simp [mk1, mk3, eW, twoPortAssign_u, twoPortAssign_v]
        · apply congrArg (T 2); funext ⟨lv, hlv⟩
          simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
          rcases hlv with rfl | rfl | rfl <;> simp [mk2, mk3, eW, twoPortAssign_u, twoPortAssign_v]
      · apply congrArg (T 3); funext ⟨lv, hlv⟩
        simp only [sharpDropPremInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        rcases hlv with rfl | rfl | rfl <;> simp [mk3, eW]
    rw [hMatSum T₁, hMatSum T₂, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    rw [← hEq3 p, ← hEq3 q]
    have hCross :
        (T₁ 0 (mk0 p.1) * T₁ 1 (mk1 p.2.1) * T₁ 2 (mk2 p.2.2)) *
        (T₁ 0 (mk0 q.1) * T₁ 1 (mk1 q.2.1) * T₁ 2 (mk2 q.2.2)) =
        (T₂ 0 (mk0 p.1) * T₂ 1 (mk1 p.2.1) * T₂ 2 (mk2 p.2.2)) *
        (T₂ 0 (mk0 q.1) * T₂ 1 (mk1 q.2.1) * T₂ 2 (mk2 q.2.2)) := by
      calc (T₁ 0 (mk0 p.1) * T₁ 1 (mk1 p.2.1) * T₁ 2 (mk2 p.2.2)) *
            (T₁ 0 (mk0 q.1) * T₁ 1 (mk1 q.2.1) * T₁ 2 (mk2 q.2.2))
          = (T₁ 0 (mk0 p.1) * T₁ 1 (mk1 q.2.1)) *
            (T₁ 1 (mk1 p.2.1) * T₁ 2 (mk2 q.2.2)) *
            (T₁ 0 (mk0 q.1) * T₁ 2 (mk2 p.2.2)) := by ring
        _ = (T₂ 0 (mk0 p.1) * T₂ 1 (mk1 q.2.1)) *
            (T₂ 1 (mk1 p.2.1) * T₂ 2 (mk2 q.2.2)) *
            (T₂ 0 (mk0 q.1) * T₂ 2 (mk2 p.2.2)) := by
              rw [hEq01 p.1 q.2.1, hEq12 p.2.1 q.2.2, hEq02 q.1 p.2.2]
        _ = (T₂ 0 (mk0 p.1) * T₂ 1 (mk1 p.2.1) * T₂ 2 (mk2 p.2.2)) *
            (T₂ 0 (mk0 q.1) * T₂ 1 (mk1 q.2.1) * T₂ 2 (mk2 q.2.2)) := by ring
    calc (T₁ 0 (mk0 p.1) * T₁ 1 (mk1 p.2.1) * T₁ 2 (mk2 p.2.2)) * T₁ 3 (mk3 p) *
          ((T₁ 0 (mk0 q.1) * T₁ 1 (mk1 q.2.1) * T₁ 2 (mk2 q.2.2)) * T₁ 3 (mk3 q))
        = ((T₁ 0 (mk0 p.1) * T₁ 1 (mk1 p.2.1) * T₁ 2 (mk2 p.2.2)) *
           (T₁ 0 (mk0 q.1) * T₁ 1 (mk1 q.2.1) * T₁ 2 (mk2 q.2.2))) *
          (T₁ 3 (mk3 p) * T₁ 3 (mk3 q)) := by ring
      _ = ((T₂ 0 (mk0 p.1) * T₂ 1 (mk1 p.2.1) * T₂ 2 (mk2 p.2.2)) *
           (T₂ 0 (mk0 q.1) * T₂ 1 (mk1 q.2.1) * T₂ 2 (mk2 q.2.2))) *
          (T₁ 3 (mk3 p) * T₁ 3 (mk3 q)) := by rw [hCross]
      _ = (T₂ 0 (mk0 p.1) * T₂ 1 (mk1 p.2.1) * T₂ 2 (mk2 p.2.2)) * T₁ 3 (mk3 p) *
          ((T₂ 0 (mk0 q.1) * T₂ 1 (mk1 q.2.1) * T₂ 2 (mk2 q.2.2)) * T₁ 3 (mk3 q)) := by ring

end MultiPortSharpness

/-! ==========================================================================
## Part 2 — Sharp `d = 2` Uniform Cutoff on the 4-Vertex Theta Graph `Θ(1,2,2)`
========================================================================== -/

section Theta122Cutoff

/-- Dimension-`d` bounded hypergraph tensor-network entailment over any field `K`:
every leg domain has cardinality `≤ d`. -/
def HyperTNEntailsDimK (K : Type) [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) (d : ℕ) : Prop :=
  ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)],
    (∀ l, Fintype.card (Dom l) ≤ d) →
    ∀ (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
      evalFullTNK inc T₁ ∅ = evalFullTNK inc T₂ ∅

/-- Real dimension-2 bounded hypergraph tensor-network entailment (`K = ℝ`, `d = 2`). -/
abbrev HyperTNEntailsDim2 {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  HyperTNEntailsDimK ℝ inc Prem 2

lemma hyperTNEntailsK_to_dimK {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {d : ℕ}
    (h : HyperTNEntailsK K inc Prem) : HyperTNEntailsDimK K inc Prem d :=
  fun Dom _ _ _ T₁ T₂ hP => h Dom T₁ T₂ hP

/-- The 4-vertex, 5-edge theta graph `Θ(1,2,2)`:
hubs `0, 1` and midpoints `2, 3`, with edges `0=(0,1), 1=(0,2), 2=(0,3), 3=(1,2), 4=(1,3)`. -/
def theta122Ep1 : Fin 5 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1

def theta122Ep2 : Fin 5 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3

def theta122Inc : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {1, 3}
  | 3 => {2, 4}

lemma theta122_isDegTwo : IsDegTwo theta122Inc theta122Ep1 theta122Ep2 := by
  intro l
  fin_cases l <;>
    exact ⟨by decide, fun e => by fin_cases e <;> decide⟩

lemma isBoundaryClosed_of_exactBoundary {E L : Type} [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E} (hDeg : IsDegTwo inc ep₁ ep₂)
    {A : Finset E} {O : Finset L} (hBdry : IsExactBoundary inc A O) :
    IsBoundaryClosed inc ep₁ ep₂ A O := by
  intro l hl
  have hlU : l ∈ A.biUnion inc := (Finset.mem_sdiff.mp hl).1
  have hlO : l ∉ O := (Finset.mem_sdiff.mp hl).2
  have hAllIn : ∀ e, l ∈ inc e → e ∈ A := by
    intro e hle; by_contra heA
    exact hlO ((hBdry l).mpr ⟨hlU, e, heA, hle⟩)
  exact ⟨hAllIn (ep₁ l) ((hDeg l).2 (ep₁ l) |>.mpr (Or.inl rfl)),
         hAllIn (ep₂ l) ((hDeg l).2 (ep₂ l) |>.mpr (Or.inr rfl))⟩

lemma isConnSub_of_factorConn_exactBoundary {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E} (hDeg : IsDegTwo inc ep₁ ep₂)
    {A : Finset E} {O : Finset L}
    (hConn : IsFactorConn inc A) (hBdry : IsExactBoundary inc A O) :
    IsConnSub inc A O := by
  refine ⟨hConn.1, fun u hu v hv => ?_⟩
  have hp := hConn.2 u hu v hv
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    by_cases heq : a = b
    · subst heq; exact ih hab.1
    · rcases hab with ⟨haA, hbA, ⟨l, hl⟩⟩
      have hla : l ∈ inc a := (Finset.mem_inter.mp hl).1
      have hlb : l ∈ inc b := (Finset.mem_inter.mp hl).2
      have hAllIn : ∀ e, l ∈ inc e → e ∈ A := by
        intro e hle
        rcases (hDeg l).2 a |>.mp hla with rfl | rfl <;>
        rcases (hDeg l).2 b |>.mp hlb with hb1 | hb2 <;>
        rcases (hDeg l).2 e |>.mp hle with rfl | rfl
        · exact haA
        · exact absurd hb1.symm heq
        · exact haA
        · exact hb2 ▸ hbA
        · exact hb1 ▸ hbA
        · exact haA
        · exact absurd hb2.symm heq
        · exact haA
      have hlNotO : l ∉ O := fun hO => by
        rcases ((hBdry l).mp hO).2 with ⟨eOut, heOutA, hleOut⟩
        exact heOutA (hAllIn eOut hleOut)
      have hlInt : l ∈ (A.biUnion inc) \ O :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haA, hla⟩, hlNotO⟩
      exact Relation.ReflTransGen.tail (ih haA) ⟨haA, hbA, l, hlInt, hla, hlb⟩

/-- On `Θ(1,2,2)`, real and complex entailment coincide for every connected exact-boundary premise
family (directly via `TCDegree2Realification.degree2_hyperTNEntails_iff_complex`). -/
lemma theta122_real_iff_complex
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremConn : ∀ p ∈ Prem, IsFactorConn theta122Inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2) :
    HyperTNEntails theta122Inc Prem ↔ HyperTNEntailsK ℂ theta122Inc Prem := by
  have hFullConn : IsFactorConn theta122Inc Finset.univ := by
    have hTo0 : ∀ e : Fin 4,
        Relation.ReflTransGen (fun a b => a ∈ (Finset.univ : Finset (Fin 4)) ∧
          b ∈ (Finset.univ : Finset (Fin 4)) ∧ FactorAdj theta122Inc a b) 0 e := by
      intro e; fin_cases e
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, ⟨0, by decide⟩⟩
      · exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, ⟨1, by decide⟩⟩
      · exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, ⟨2, by decide⟩⟩
    refine ⟨⟨0, Finset.mem_univ 0⟩, fun e₁ _ e₂ _ => ?_⟩
    have h1 : Relation.ReflTransGen (fun a b => a ∈ (Finset.univ : Finset (Fin 4)) ∧
        b ∈ (Finset.univ : Finset (Fin 4)) ∧ FactorAdj theta122Inc a b) e₁ 0 := by
      have hr := hTo0 e₁
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, factorAdj_symm _ hstep.2.2⟩ (ih (Finset.mem_univ _))
    exact Relation.ReflTransGen.trans h1 (hTo0 e₂)
  have hFullBdry : IsExactBoundary theta122Inc Finset.univ ∅ := by
    intro l; simp
  exact degree2_hyperTNEntails_iff_complex theta122_isDegTwo
    (fun p hp => isBoundaryClosed_of_exactBoundary theta122_isDegTwo (hPremBdry p hp))
    (fun p hp => isConnSub_of_factorConn_exactBoundary theta122_isDegTwo (hPremConn p hp) (hPremBdry p hp))
    (isConnSub_of_factorConn_exactBoundary theta122_isDegTwo hFullConn hFullBdry)

/-! #### 4-Bit Vertex Mask Encoding & Premise Mask Extraction -/

def fin4Mask (A : Finset (Fin 4)) : Nat :=
  (if (0 : Fin 4) ∈ A then 1 else 0) +
  (if (1 : Fin 4) ∈ A then 2 else 0) +
  (if (2 : Fin 4) ∈ A then 4 else 0) +
  (if (3 : Fin 4) ∈ A then 8 else 0)

def maskToFinset4 (s : Nat) : Finset (Fin 4) :=
  Finset.univ.filter (fun v : Fin 4 => ((s >>> v.val) &&& 1) == 1)

lemma mem_maskToFinset4 (s : Nat) (v : Fin 4) :
    v ∈ maskToFinset4 s ↔ ((s >>> v.val) &&& 1) = 1 := by
  simp [maskToFinset4]

lemma fin4Mask_lt16 (A : Finset (Fin 4)) : fin4Mask A < 16 := by
  unfold fin4Mask; split_ifs <;> omega

lemma fin4Mask_bit (A : Finset (Fin 4)) (v : Fin 4) :
    (((fin4Mask A >>> v.val) &&& 1) == 1) = decide (v ∈ A) := by
  have h4 : ∀ (b0 b1 b2 b3 : Bool) (i : Fin 4),
      ((((if b0 then 1 else 0) + (if b1 then 2 else 0) +
         (if b2 then 4 else 0) + (if b3 then 8 else 0)) >>> i.val) &&& 1 == 1) =
      match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 := by decide
  have hinst := h4 (decide ((0 : Fin 4) ∈ A)) (decide ((1 : Fin 4) ∈ A))
    (decide ((2 : Fin 4) ∈ A)) (decide ((3 : Fin 4) ∈ A)) v
  unfold fin4Mask
  simp only [decide_eq_true_eq] at hinst
  rw [hinst]
  fin_cases v <;> rfl

lemma maskToFinset4_fin4Mask (A : Finset (Fin 4)) : maskToFinset4 (fin4Mask A) = A := by
  ext v
  rw [mem_maskToFinset4, ← beq_iff_eq, fin4Mask_bit]
  simp

lemma fin4Mask_maskToFinset4 {s : Nat} (hs : s < 16) : fin4Mask (maskToFinset4 s) = s := by
  unfold fin4Mask
  simp only [mem_maskToFinset4]
  interval_cases s <;> decide

lemma fin4Mask_injective : Function.Injective fin4Mask := by
  intro A B h
  rw [← maskToFinset4_fin4Mask A, ← maskToFinset4_fin4Mask B, h]

lemma theta122_properConn_mem_scopeMask13 {A : Finset (Fin 4)}
    (hProp : A ≠ Finset.univ) (hConn : IsFactorConn theta122Inc A) :
    ∃ j < 13, scopeMask13 j = fin4Mask A := by
  have hNE : fin4Mask A ≠ 0 := by
    intro h0
    rcases hConn.1 with ⟨v, hv⟩
    have hv' : v ∈ maskToFinset4 0 := by rw [← h0, maskToFinset4_fin4Mask]; exact hv
    rw [mem_maskToFinset4] at hv'
    fin_cases v <;> simp at hv'
  have hNot15 : fin4Mask A ≠ 15 := by
    intro h15; apply hProp
    rw [← maskToFinset4_fin4Mask A, h15]
    ext v; fin_cases v <;> decide
  have hNot12 : fin4Mask A ≠ 12 := by
    intro h12
    have hA : A = {2, 3} := by
      rw [← maskToFinset4_fin4Mask A, h12]; ext v; fin_cases v <;> decide
    rw [hA] at hConn
    have hStay : ∀ {a b : Fin 4},
        Relation.ReflTransGen (fun x y => x ∈ ({2, 3} : Finset (Fin 4)) ∧
          y ∈ ({2, 3} : Finset (Fin 4)) ∧ FactorAdj theta122Inc x y) a b →
        a = 2 → b = 2 := by
      intro a b hp
      induction hp with
      | refl => intro ha; exact ha
      | @tail x y _ hxy ih =>
        intro ha
        have hx2 := ih ha; subst hx2
        rcases Finset.mem_insert.mp hxy.2.1 with rfl | hy3
        · rfl
        · have hy3' : y = 3 := Finset.mem_singleton.mp hy3; subst hy3'
          rcases hxy.2.2 with ⟨l, hl⟩
          have : ¬ (l ∈ theta122Inc 2 ∧ l ∈ theta122Inc 3) := by fin_cases l <;> decide
          exact absurd (Finset.mem_inter.mp hl) this
    exact absurd (hStay (hConn.2 2 (by simp) 3 (by simp)) rfl) (by decide)
  have hlt := fin4Mask_lt16 A
  generalize hm : fin4Mask A = m at hNE hNot15 hNot12 hlt ⊢
  clear hm
  interval_cases m
  · exact absurd rfl hNE
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨4, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩
  · exact ⟨5, by omega, rfl⟩
  · exact ⟨7, by omega, rfl⟩
  · exact ⟨9, by omega, rfl⟩
  · exact ⟨3, by omega, rfl⟩
  · exact ⟨6, by omega, rfl⟩
  · exact ⟨8, by omega, rfl⟩
  · exact ⟨10, by omega, rfl⟩
  · exact absurd rfl hNot12
  · exact ⟨11, by omega, rfl⟩
  · exact ⟨12, by omega, rfl⟩
  · exact absurd rfl hNot15

def premMask13 (Prem : Finset (Finset (Fin 4) × Finset (Fin 5))) : Nat :=
  mask13Of (fun s => decide (∃ p ∈ Prem, fin4Mask p.1 = s))

lemma mask13OfLoop_lt : ∀ (pred : Nat → Bool) (k acc : Nat),
    k ≤ 13 → acc < 8192 → mask13OfLoop pred k acc < 8192
  | _, 0, acc, _, hacc => hacc
  | pred, k + 1, acc, hk, hacc => by
    unfold mask13OfLoop
    apply mask13OfLoop_lt pred k _ (by omega)
    split_ifs
    · have hacc' : acc < 2 ^ 13 := hacc
      have h1 : (1 <<< k) < 2 ^ 13 := by
        have hk12 : k ≤ 12 := by omega
        interval_cases k <;> decide
      exact Nat.or_lt_two_pow hacc' h1
    · exact hacc

lemma premMask13_lt (Prem : Finset (Finset (Fin 4) × Finset (Fin 5))) :
    premMask13 Prem < 8192 := by
  unfold premMask13 mask13Of
  exact mask13OfLoop_lt _ 13 0 le_rfl (by omega)

lemma testBit_premMask13 (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    {j : Nat} (hj : j < 13) :
    (premMask13 Prem).testBit j = true ↔ ∃ p ∈ Prem, fin4Mask p.1 = scopeMask13 j := by
  unfold premMask13
  rw [testBit_mask13Of _ hj]
  simp

/-! #### Soundness of Monochromatic Switches (Over ANY Field `K`!) -/

/-- Exact-boundary sub-network replacement: swapping `T₁` for `T₂` on `A` while leaving `Aᶜ` fixed
preserves `evalFullTNK inc _ ∅` whenever `evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O` and
`IsExactBoundary inc A O`! -/
theorem evalFullTNK_swap_exactBoundary {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (A : Finset E) (O : Finset L)
    (hBdry : IsExactBoundary inc A O)
    (T₁ T₂ H : ∀ e : E, HNTensorK K Dom (inc e))
    (hEq : evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O) :
    evalFullTNK inc (fun e => if e ∈ A then T₁ e else H e) ∅ =
      evalFullTNK inc (fun e => if e ∈ A then T₂ e else H e) ∅ := by
  have hFactor : ∀ T : ∀ e : E, HNTensorK K Dom (inc e),
      evalFullTNK inc (fun e => if e ∈ A then T e else H e) ∅ emptyLegAssign =
        ∑ wR : LegAssign Dom (((Finset.univ : Finset E).biUnion inc \ ∅) \ ((A.biUnion inc) \ O)),
          (∏ e : (Finset.univ \ A : Finset E),
            H e.val (fun l => wR ⟨l.val, by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨e.val, Finset.mem_univ _, l.2⟩, Finset.notMem_empty _⟩, ?_⟩
              intro hInt
              have heOut : e.val ∉ A := (Finset.mem_sdiff.mp e.2).2
              exact (Finset.mem_sdiff.mp hInt).2
                ((hBdry l.val).mpr ⟨(Finset.mem_sdiff.mp hInt).1, e.val, heOut, l.2⟩)⟩)) *
          evalSubTNK inc T A O (fun l => wR ⟨l.val, by
            have hlU : l.val ∈ A.biUnion inc := ((hBdry l.val).mp l.2).1
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_empty _⟩, ?_⟩
            · rcases Finset.mem_biUnion.mp hlU with ⟨e, _, hle⟩
              exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hle⟩
            · intro hInt; exact (Finset.mem_sdiff.mp hInt).2 l.2⟩) := by
    intro T
    let Wfull : Finset L := (Finset.univ : Finset E).biUnion inc \ ∅
    let Win : Finset L := (A.biUnion inc) \ O
    let Wrest : Finset L := Wfull \ Win
    have hWinSub : Win ⊆ Wfull := by
      intro l hl
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, _, hle⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hle⟩, Finset.notMem_empty _⟩
    let eW : (LegAssign Dom Wrest × LegAssign Dom Win) ≃ LegAssign Dom Wfull :=
      { toFun := fun p l =>
          if h : l.val ∈ Win then p.2 ⟨l.val, h⟩
          else p.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
        invFun := fun w =>
          (fun l => w ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
           fun l => w ⟨l.val, hWinSub l.2⟩)
        left_inv := fun ⟨wR, wI⟩ => by
          ext l
          · have hnot : l.val ∉ Win := (Finset.mem_sdiff.mp l.2).2
            simp only [hnot, ↓reduceDIte]
          · simp only [l.2, ↓reduceDIte]
        right_inv := fun w => by
          funext l; by_cases h : l.val ∈ Win <;> simp only [h, ↓reduceDIte] }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro wR _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro wI _
    -- Split `∏ e : Finset.univ` into `∏ e : Finset.univ \ A` and `∏ e : A`!
    let eE : (↥(Finset.univ \ A : Finset E) ⊕ ↥A) ≃ ↥(Finset.univ : Finset E) :=
      { toFun := fun s => match s with
          | Sum.inl e => ⟨e.val, Finset.mem_univ _⟩
          | Sum.inr e => ⟨e.val, Finset.mem_univ _⟩
        invFun := fun e =>
          if h : e.val ∈ A then Sum.inr ⟨e.val, h⟩
          else Sum.inl ⟨e.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun s => by
          cases s with
          | inl e => simp only [(Finset.mem_sdiff.mp e.2).2, ↓reduceDIte]
          | inr e => simp only [e.2, ↓reduceDIte]
        right_inv := fun e => by
          by_cases h : e.val ∈ A <;> simp only [h, ↓reduceDIte] }
    rw [← Equiv.prod_comp eE, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl; intro e _
      have heOut : e.val ∉ A := (Finset.mem_sdiff.mp e.2).2
      simp only [eE, Equiv.coe_fn_mk, heOut, ↓reduceIte]
      apply congrArg (H e.val); funext l
      have hlNotWin : l.val ∉ Win := fun hInt =>
        (Finset.mem_sdiff.mp hInt).2 ((hBdry l.val).mpr ⟨(Finset.mem_sdiff.mp hInt).1, e.val, heOut, l.2⟩)
      simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk, hlNotWin]
    · apply Finset.prod_congr rfl; intro e _
      simp only [eE, Equiv.coe_fn_mk, e.2, ↓reduceIte]
      apply congrArg (T e.val); funext l
      simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      by_cases hlO : l.val ∈ O
      · have hlNotWin : l.val ∉ Win := fun hInt => (Finset.mem_sdiff.mp hInt).2 hlO
        simp only [hlO, hlNotWin, ↓reduceDIte]
      · have hlWin : l.val ∈ Win := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hlO⟩
        simp only [hlO, hlWin, ↓reduceDIte]
  funext x
  rw [legAssign_empty_eq x, hFactor T₁, hFactor T₂, hEq]

/-- Hybrid network on `Θ(1,2,2)` using `T₂` on vertices with bit `1` in 4-bit word `w`, and `T₁` elsewhere. -/
def hybridNet {K : Type} {Dom : Fin 5 → Type}
    (T₁ T₂ : ∀ e : Fin 4, HNTensorK K Dom (theta122Inc e)) (w : Nat) :
    ∀ e : Fin 4, HNTensorK K Dom (theta122Inc e) :=
  fun e => if ((w >>> e.val) &&& 1) == 1 then T₂ e else T₁ e

lemma switchStepLoop_sound {K : Type} [Field K] {Dom : Fin 5 → Type} [∀ l, Fintype (Dom l)]
    (T₁ T₂ : ∀ e : Fin 4, HNTensorK K Dom (theta122Inc e))
    {s : Nat} (hs : s < 16)
    (hPremS : evalSubTNK theta122Inc T₁ (maskToFinset4 s) (boundaryLegs theta122Inc (maskToFinset4 s)) =
              evalSubTNK theta122Inc T₂ (maskToFinset4 s) (boundaryLegs theta122Inc (maskToFinset4 s)))
    (seen : Nat) (hSeen : ∀ w < 16, seen.testBit w = true → evalFullTNK theta122Inc (hybridNet T₁ T₂ w) ∅ = evalFullTNK theta122Inc T₁ ∅) :
    ∀ (n acc : Nat), n ≤ 16 →
      (∀ w < 16, acc.testBit w = true → evalFullTNK theta122Inc (hybridNet T₁ T₂ w) ∅ = evalFullTNK theta122Inc T₁ ∅) →
      ∀ w < 16, (switchStepLoop s seen n acc).testBit w = true →
        evalFullTNK theta122Inc (hybridNet T₁ T₂ w) ∅ = evalFullTNK theta122Inc T₁ ∅
  | 0, acc, _, hAcc, w, hw, hbit => hAcc w hw hbit
  | n + 1, acc, hn, hAcc, w, hw, hbit => by
    unfold switchStepLoop at hbit
    refine switchStepLoop_sound T₁ T₂ hs hPremS seen hSeen n _ (by omega) ?_ w hw hbit
    intro w' hw' hbit'
    by_cases hCond : (((seen >>> n) &&& 1 == 1) && ((n &&& s == 0) || (n &&& s == s))) = true
    · simp only [hCond, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft] at hbit'
      rcases Bool.or_eq_true _ _ |>.mp hbit' with hOld | hNew
      · exact hAcc w' hw' hOld
      · have hwEq : n ^^^ s = w' := of_decide_eq_true hNew
        subst hwEq
        rcases Bool.and_eq_true _ _ |>.mp hCond with ⟨hSeenN, hMono⟩
        have hSeenBit : seen.testBit n = true := by
          rwa [shr_and_one_eq_testBit] at hSeenN
        have hBase := hSeen n (by omega) hSeenBit
        have hBdry : IsExactBoundary theta122Inc (maskToFinset4 s) (boundaryLegs theta122Inc (maskToFinset4 s)) :=
          (isExactBoundary_iff_eq_boundaryLegs _ _ _).mpr rfl
        have hBitXor : ∀ e : Fin 4,
            ((((n ^^^ s) >>> e.val) &&& 1) == 1) =
              if e ∈ maskToFinset4 s then !(((n >>> e.val) &&& 1) == 1)
              else (((n >>> e.val) &&& 1) == 1) := by
          intro e
          rw [shr_and_one_eq_testBit, shr_and_one_eq_testBit, Nat.testBit_xor]
          by_cases he : e ∈ maskToFinset4 s
          · have hs1 : s.testBit e.val = true := by
              rw [mem_maskToFinset4] at he; rw [← shr_and_one_eq_testBit, beq_iff_eq]; exact he
            simp only [he, ↓reduceIte, hs1, Bool.xor_true]
          · have hs0 : s.testBit e.val = false := by
              cases h : s.testBit e.val
              · rfl
              · exfalso; apply he; rw [mem_maskToFinset4]
                rw [← shr_and_one_eq_testBit, beq_iff_eq] at h; exact h
            simp only [he, ↓reduceIte, hs0, Bool.xor_false]
        rcases Bool.or_eq_true _ _ |>.mp hMono with hZero | hFull
        · -- `n &&& s = 0`: `hybridNet n` is all-`T₁` on `maskToFinset4 s`, `hybridNet (n ^^^ s)` is all-`T₂`!
          have hA0 : ∀ e ∈ maskToFinset4 s, (((n >>> e.val) &&& 1) == 1) = false := by
            intro e he; rw [mem_maskToFinset4] at he
            have hs1 : s.testBit e.val = true := by rw [← shr_and_one_eq_testBit, beq_iff_eq]; exact he
            have hz : n &&& s = 0 := by simpa [beq_iff_eq] using hZero
            have h := congrArg (fun m => m.testBit e.val) hz
            rw [Nat.testBit_and, hs1, Bool.and_true, Nat.zero_testBit] at h
            rw [shr_and_one_eq_testBit, h]
          have h1 : hybridNet T₁ T₂ n = fun e => if e ∈ maskToFinset4 s then T₁ e else hybridNet T₁ T₂ n e := by
            funext e; by_cases he : e ∈ maskToFinset4 s
            · simp only [he, ↓reduceIte, hybridNet, hA0 e he, Bool.false_eq_true]
            · simp only [he, ↓reduceIte]
          have h2 : hybridNet T₁ T₂ (n ^^^ s) = fun e => if e ∈ maskToFinset4 s then T₂ e else hybridNet T₁ T₂ n e := by
            funext e; by_cases he : e ∈ maskToFinset4 s
            · simp only [he, ↓reduceIte, hybridNet, hBitXor e, hA0 e he, Bool.not_false]
            · simp only [he, ↓reduceIte, hybridNet, hBitXor e]
          rw [h2, ← evalFullTNK_swap_exactBoundary theta122Inc _ _ hBdry T₁ T₂ (hybridNet T₁ T₂ n) hPremS, ← h1, hBase]
        · -- `n &&& s = s`: `hybridNet n` is all-`T₂` on `maskToFinset4 s`, `hybridNet (n ^^^ s)` is all-`T₁`!
          have hA1 : ∀ e ∈ maskToFinset4 s, (((n >>> e.val) &&& 1) == 1) = true := by
            intro e he; rw [mem_maskToFinset4] at he
            have hs1 : s.testBit e.val = true := by rw [← shr_and_one_eq_testBit, beq_iff_eq]; exact he
            have hf : n &&& s = s := by simpa [beq_iff_eq] using hFull
            have h := congrArg (fun m => m.testBit e.val) hf
            rw [Nat.testBit_and, hs1, Bool.and_true] at h
            rw [shr_and_one_eq_testBit, h]
          have h1 : hybridNet T₁ T₂ n = fun e => if e ∈ maskToFinset4 s then T₂ e else hybridNet T₁ T₂ n e := by
            funext e; by_cases he : e ∈ maskToFinset4 s
            · simp only [he, ↓reduceIte, hybridNet, hA1 e he]
            · simp only [he, ↓reduceIte]
          have h2 : hybridNet T₁ T₂ (n ^^^ s) = fun e => if e ∈ maskToFinset4 s then T₁ e else hybridNet T₁ T₂ n e := by
            funext e; by_cases he : e ∈ maskToFinset4 s
            · simp only [he, ↓reduceIte, hybridNet, hBitXor e, hA1 e he, Bool.not_true, Bool.false_eq_true]
            · simp only [he, ↓reduceIte, hybridNet, hBitXor e]
          rw [h2, evalFullTNK_swap_exactBoundary theta122Inc _ _ hBdry T₁ T₂ (hybridNet T₁ T₂ n) hPremS, ← h1, hBase]
    · simp only [hCond] at hbit'
      exact hAcc w' hw' hbit'

/-- Soundness of `isSwitchEntailing`: if `inc' ⊆ premMask13 Prem` and `isSwitchEntailing inc' = true`,
then `HyperTNEntailsK K theta122Inc Prem` holds over **EVERY** field `K`! -/
theorem switch_entails_of_isSwitchEntailing {K : Type} [Field K]
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2)
    {inc' : Nat} (hSub : inc' &&& premMask13 Prem = inc')
    (hSw : isSwitchEntailing inc' = true) :
    HyperTNEntailsK K theta122Inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  have hScopeEq : ∀ j < 13, ((inc' >>> j) &&& 1 == 1) = true →
      evalSubTNK theta122Inc T₁ (maskToFinset4 (scopeMask13 j))
        (boundaryLegs theta122Inc (maskToFinset4 (scopeMask13 j))) =
      evalSubTNK theta122Inc T₂ (maskToFinset4 (scopeMask13 j))
        (boundaryLegs theta122Inc (maskToFinset4 (scopeMask13 j))) := by
    intro j hj hbit
    have hIncBit : inc'.testBit j = true := by rwa [shr_and_one_eq_testBit] at hbit
    have hPmBit : (premMask13 Prem).testBit j = true := by
      have h := congrArg (fun n => n.testBit j) hSub
      rw [Nat.testBit_and, hIncBit, Bool.true_and] at h
      exact h
    rcases (testBit_premMask13 Prem hj).mp hPmBit with ⟨p, hpMem, hpMask⟩
    have hA : maskToFinset4 (scopeMask13 j) = p.1 := by rw [← hpMask, maskToFinset4_fin4Mask]
    have hO : p.2 = boundaryLegs theta122Inc p.1 :=
      (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry p hpMem)
    rw [hA, ← hO]
    exact hPrem p hpMem
  have hStepAll : ∀ (k seen : Nat), k ≤ 13 →
      (∀ w < 16, seen.testBit w = true → evalFullTNK theta122Inc (hybridNet T₁ T₂ w) ∅ = evalFullTNK theta122Inc T₁ ∅) →
      ∀ w < 16, (switchStepAllLoop inc' k seen).testBit w = true →
        evalFullTNK theta122Inc (hybridNet T₁ T₂ w) ∅ = evalFullTNK theta122Inc T₁ ∅ := by
    intro k; induction k with
    | zero => intro seen _ hSeen w hw hbit; exact hSeen w hw hbit
    | succ k ih =>
      intro seen hk hSeen w hw hbit
      unfold switchStepAllLoop at hbit
      apply ih _ (by omega) _ w hw hbit
      by_cases hJ : ((inc' >>> k) &&& 1 == 1) = true
      · simp only [hJ]
        have hk13 : k < 13 := by omega
        have hs16 : scopeMask13 k < 16 := by interval_cases k <;> decide
        exact switchStepLoop_sound T₁ T₂ hs16 (hScopeEq k (by omega) hJ) seen hSeen 16 seen le_rfl hSeen
      · simp only [hJ]; exact hSeen
  have hReach : ∀ (fuel seen : Nat),
      (∀ w < 16, seen.testBit w = true → evalFullTNK theta122Inc (hybridNet T₁ T₂ w) ∅ = evalFullTNK theta122Inc T₁ ∅) →
      switchReachLoop inc' fuel seen = true →
      evalFullTNK theta122Inc (hybridNet T₁ T₂ 15) ∅ = evalFullTNK theta122Inc T₁ ∅ := by
    intro fuel; induction fuel with
    | zero =>
      intro seen hSeen hr
      unfold switchReachLoop at hr
      have h15 : seen.testBit 15 = true := by rwa [shr_and_one_eq_testBit] at hr
      exact hSeen 15 (by omega) h15
    | succ fuel ih =>
      intro seen hSeen hr
      unfold switchReachLoop at hr
      by_cases h15 : (((seen >>> 15) &&& 1 == 1) = true)
      · have h15' : seen.testBit 15 = true := by rwa [shr_and_one_eq_testBit] at h15
        exact hSeen 15 (by omega) h15'
      · simp only [h15] at hr
        by_cases hfix : (switchStepAllLoop inc' 13 seen == seen) = true
        · simp only [hfix] at hr; exact absurd hr Bool.false_ne_true
        · simp only [hfix] at hr
          exact ih _ (hStepAll 13 seen le_rfl hSeen) hr
  have hInit : ∀ w < 16, (1 : Nat).testBit w = true →
      evalFullTNK theta122Inc (hybridNet T₁ T₂ w) ∅ = evalFullTNK theta122Inc T₁ ∅ := by
    intro w hw hbit
    have hw0 : w = 0 := by revert hbit; interval_cases w <;> decide
    subst hw0
    have hEq0 : hybridNet T₁ T₂ 0 = T₁ := by
      funext e; unfold hybridNet
      have h0 : (((0 >>> e.val) &&& 1) == 1) = false := by fin_cases e <;> decide
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
    rw [hEq0]
  have hFin := hReach 15 1 hInit hSw
  have hEq15 : hybridNet T₁ T₂ 15 = T₂ := by
    funext e; unfold hybridNet
    have h15 : (((15 >>> e.val) &&& 1) == 1) = true := by fin_cases e <;> decide
    simp only [h15, ↓reduceIte]
  rw [hEq15] at hFin
  exact hFin.symm

/-! #### Sliced-Cycle Entailment on the 2 Remaining Families (`{5,9,13,14}` & `{6,10,13,14}`) -/

/-- Unified sliced-cycle entailment on `Θ(1,2,2)`: given a permutation of the 4 vertices placing
the two hubs `{0, 1}` at cycle positions `0` and `2` (so edge `0` connects them and is open in all
4 premises `{0,1}, {3,0}, {3,0,1}, {1,2,3}` of the 4-cycle!), fixing the value of edge `0` reduces
to Module #120's `cycle_openArc_entails_of_unitWinding` on `C₄`! -/
private lemma theta122_sliced_of_perm
    (vMap : Equiv.Perm (Fin 4)) (lMap : Fin 4 ≃ { l : Fin 5 // l ≠ 0 })
    (hHub0 : vMap 0 = 0 ∨ vMap 0 = 1) (hHub2 : vMap 2 = 0 ∨ vMap 2 = 1)
    (hIncMatch : ∀ (i : Fin 4) (l : Fin 4),
      (lMap l).val ∈ theta122Inc (vMap i) ↔ l ∈ cycleInc 4 i)
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2)
    (hP0 : ∃ p ∈ Prem, p.1 = ({vMap 0, vMap 1} : Finset (Fin 4)))
    (hP1 : ∃ p ∈ Prem, p.1 = ({vMap 3, vMap 0} : Finset (Fin 4)))
    (hP2 : ∃ p ∈ Prem, p.1 = ({vMap 3, vMap 0, vMap 1} : Finset (Fin 4)))
    (hP3 : ∃ p ∈ Prem, p.1 = ({vMap 1, vMap 2, vMap 3} : Finset (Fin 4))) :
    HyperTNEntails theta122Inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x₀
  rw [legAssign_empty_eq x₀]
  have h0_mem : ∀ v : Fin 4, (0 : Fin 5) ∈ theta122Inc v ↔ v = 0 ∨ v = 1 := by
    intro v; fin_cases v <;> decide
  have h0_at : ∀ i : Fin 4, (0 : Fin 5) ∈ theta122Inc (vMap i) ↔ i = 0 ∨ i = 2 := by
    intro i
    rw [h0_mem]
    have h02 : vMap 0 ≠ vMap 2 := fun h => absurd (vMap.injective h) (by decide)
    constructor
    · intro h
      have hOr : vMap i = vMap 0 ∨ vMap i = vMap 2 := by
        rcases hHub0 with h0 | h0 <;> rcases hHub2 with h2 | h2
        · exact absurd (h0.trans h2.symm) h02
        · rcases h with hi | hi
          · exact Or.inl (hi.trans h0.symm)
          · exact Or.inr (hi.trans h2.symm)
        · rcases h with hi | hi
          · exact Or.inr (hi.trans h2.symm)
          · exact Or.inl (hi.trans h0.symm)
        · exact absurd (h0.trans h2.symm) h02
      rcases hOr with h1 | h2
      · exact Or.inl (vMap.injective h1)
      · exact Or.inr (vMap.injective h2)
    · rintro (rfl | rfl)
      · exact hHub0
      · exact hHub2
  -- For any fixed slice `s : Dom 0`, build the sliced `C₄` network!
  let DomC : Fin 4 → Type := fun l => Dom (lMap l).val
  let sliceT (T : ∀ e : Fin 4, HNTensor Dom (theta122Inc e)) (s : Dom 0) :
      ∀ i : Fin 4, HNTensor DomC (cycleInc 4 i) :=
    fun i x => T (vMap i) (fun l =>
      if h0 : l.val = 0 then h0.symm ▸ s
      else
        let l' : Fin 4 := lMap.symm ⟨l.val, h0⟩
        have hl' : l' ∈ cycleInc 4 i := by
          rw [← hIncMatch i l']
          have : (lMap l').val = l.val := congrArg Subtype.val (lMap.apply_symm_apply ⟨l.val, h0⟩)
          exact this.symm ▸ l.2
        have hEq : (lMap l').val = l.val := congrArg Subtype.val (lMap.apply_symm_apply ⟨l.val, h0⟩)
        hEq ▸ x ⟨l', hl'⟩)
  -- For any arc `a : OpenArc 4` containing at least one of `{0, 2}` and omitting the other,
  -- `0` is in the exact boundary of `A = a.arcFactors.image vMap`, and fixing `0 ↦ s` recovers `evalSubTN (cycleInc 4)`!
  have hSliceSub : ∀ (T : ∀ e : Fin 4, HNTensor Dom (theta122Inc e)) (s : Dom 0)
      (a : OpenArc 4) (hOneHub : ((0 : Fin 4) ∈ a.arcFactors ∧ (2 : Fin 4) ∉ a.arcFactors) ∨
        ((2 : Fin 4) ∈ a.arcFactors ∧ (0 : Fin 4) ∉ a.arcFactors)),
      let A := a.arcFactors.image vMap
      let O := boundaryLegs theta122Inc A
      have hBdryC : boundaryLegs (cycleInc 4) a.arcFactors = a.arcBoundary := by
        rcases a with ⟨st, len, hpos, hlt⟩
        fin_cases st <;> interval_cases len <;>
          (simp only [OpenArc.arcFactors, OpenArc.arcBoundary, OpenArc.arcEnd]; decide)
      have hOeq : ∀ l : Fin 5, l ∈ O ↔ l = 0 ∨ ∃ lc ∈ a.arcBoundary, (lMap lc).val = l := by
        intro l
        by_cases hl0 : l = 0
        · subst hl0
          simp only [O, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, true_or, iff_true]
          rcases hOneHub with ⟨hIn, hOut⟩ | ⟨hIn, hOut⟩
          · refine ⟨⟨vMap 0, Finset.mem_image.mpr ⟨0, hIn, rfl⟩, (h0_at 0).mpr (Or.inl rfl)⟩,
              ⟨vMap 2, fun hm => by
                rcases Finset.mem_image.mp hm with ⟨j, hj, hEq⟩
                exact hOut (vMap.injective hEq ▸ hj), (h0_at 2).mpr (Or.inr rfl)⟩⟩
          · refine ⟨⟨vMap 2, Finset.mem_image.mpr ⟨2, hIn, rfl⟩, (h0_at 2).mpr (Or.inr rfl)⟩,
              ⟨vMap 0, fun hm => by
                rcases Finset.mem_image.mp hm with ⟨j, hj, hEq⟩
                exact hOut (vMap.injective hEq ▸ hj), (h0_at 0).mpr (Or.inl rfl)⟩⟩
        · simp only [hl0, false_or]
          let lc := lMap.symm ⟨l, hl0⟩
          have hlc : (lMap lc).val = l := congrArg Subtype.val (lMap.apply_symm_apply ⟨l, hl0⟩)
          have hMemBdry : l ∈ O ↔ lc ∈ boundaryLegs (cycleInc 4) a.arcFactors := by
            simp only [O, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_image]
            constructor
            · rintro ⟨⟨e1, ⟨i1, hi1, rfl⟩, hl1⟩, ⟨e2, he2, hl2⟩⟩
              refine ⟨⟨i1, hi1, (hIncMatch i1 lc).mp (hlc.symm ▸ hl1)⟩,
                ⟨vMap.symm e2, fun hm => he2 ⟨vMap.symm e2, hm, vMap.apply_symm_apply e2⟩,
                 (hIncMatch (vMap.symm e2) lc).mp (by rw [vMap.apply_symm_apply, hlc]; exact hl2)⟩⟩
            · rintro ⟨⟨i1, hi1, hl1⟩, ⟨i2, hi2, hl2⟩⟩
              refine ⟨⟨vMap i1, ⟨i1, hi1, rfl⟩, hlc ▸ (hIncMatch i1 lc).mpr hl1⟩,
                ⟨vMap i2, fun ⟨j, hj, hEq⟩ => hi2 (vMap.injective hEq ▸ hj),
                 hlc ▸ (hIncMatch i2 lc).mpr hl2⟩⟩
          rw [hMemBdry, hBdryC]
          constructor
          · intro h; exact ⟨lc, h, hlc⟩
          · rintro ⟨lc', hlc', hEq⟩
            have hSub : lc' = lc := lMap.injective (Subtype.ext (hEq.trans hlc.symm))
            exact hSub ▸ hlc'
      ∀ x : LegAssign DomC a.arcBoundary,
        evalSubTN (cycleInc 4) (sliceT T s) a.arcFactors a.arcBoundary x =
        evalSubTN theta122Inc T A O (fun l =>
          if h0 : l.val = 0 then h0.symm ▸ s
          else
            let lc := lMap.symm ⟨l.val, h0⟩
            have hlc : (lMap lc).val = l.val := congrArg Subtype.val (lMap.apply_symm_apply ⟨l.val, h0⟩)
            have hlcB : lc ∈ a.arcBoundary := by
              rcases (hOeq l.val).mp l.2 with h0' | ⟨lc', hlc', hEq⟩
              · exact absurd h0' h0
              · have : lc' = lc := lMap.injective (Subtype.ext (hEq.trans hlc.symm))
                exact this ▸ hlc'
            hlc ▸ x ⟨lc, hlcB⟩) := by
    intro T s a hOneHub A O hBdryC hOeq x
    let WinC := a.arcFactors.biUnion (cycleInc 4) \ a.arcBoundary
    let WinT := A.biUnion theta122Inc \ O
    have hIntMap : ∀ l : Fin 5, l ∈ WinT ↔ ∃ (h0 : l ≠ 0), lMap.symm ⟨l, h0⟩ ∈ WinC := by
      intro l
      by_cases h0 : l = 0
      · subst h0
        have h0O : (0 : Fin 5) ∈ O := (hOeq 0).mpr (Or.inl rfl)
        simp [WinT, h0O]
      · simp only [WinT, WinC, Finset.mem_sdiff, Finset.mem_biUnion, A, Finset.mem_image]
        let lc := lMap.symm ⟨l, h0⟩
        have hlc : (lMap lc).val = l := congrArg Subtype.val (lMap.apply_symm_apply ⟨l, h0⟩)
        constructor
        · rintro ⟨⟨e, ⟨i, hi, rfl⟩, hle⟩, hnO⟩
          exact ⟨h0, ⟨i, hi, (hIncMatch i lc).mp (hlc.symm ▸ hle)⟩, fun hB => hnO ((hOeq l).mpr (Or.inr ⟨lc, hB, hlc⟩))⟩
        · rintro ⟨_, ⟨i, hi, hli⟩, hnB⟩
          refine ⟨⟨vMap i, ⟨i, hi, rfl⟩, hlc ▸ (hIncMatch i lc).mpr hli⟩, fun hO => ?_⟩
          rcases (hOeq l).mp hO with h0' | ⟨lc', hlc', hEq⟩
          · exact h0 h0'
          · have hEqL : lc' = lMap.symm ⟨l, h0⟩ := lMap.injective (Subtype.ext (hEq.trans hlc.symm))
            exact hnB (hEqL ▸ hlc')
    let eW : LegAssign DomC WinC ≃ LegAssign Dom WinT :=
      { toFun := fun w l =>
          have h0 : l.val ≠ 0 := ((hIntMap l.val).mp l.2).1
          have hlc : (lMap (lMap.symm ⟨l.val, h0⟩)).val = l.val :=
            congrArg Subtype.val (lMap.apply_symm_apply ⟨l.val, h0⟩)
          hlc ▸ w ⟨lMap.symm ⟨l.val, h0⟩, ((hIntMap l.val).mp l.2).2⟩
        invFun := fun w lc =>
          have hIn : (lMap lc.val).val ∈ WinT := (hIntMap _).mpr ⟨(lMap lc.val).2, by simp [lc.2]⟩
          w ⟨(lMap lc.val).val, hIn⟩
        left_inv := fun w => by
          funext lc
          have hCast : ∀ {lc' : Fin 4} (heq : lc' = lc.val) (hlc' : lc' ∈ WinC)
              (hDom : (lMap lc').val = (lMap lc.val).val),
              (hDom ▸ (w ⟨lc', hlc'⟩ : Dom (lMap lc').val) : Dom (lMap lc.val).val) = w lc := by
            rintro lc' rfl hlc' _; rfl
          exact hCast (lMap.symm_apply_apply lc.val) _ _
        right_inv := fun w => by
          funext l
          have h0 : l.val ≠ 0 := ((hIntMap l.val).mp l.2).1
          have hlc : (lMap (lMap.symm ⟨l.val, h0⟩)).val = l.val :=
            congrArg (fun x : {x : Fin 5 // x ≠ 0} => x.val) (lMap.apply_symm_apply ⟨l.val, h0⟩)
          have hCast : ∀ {lv' : Fin 5} (heq : lv' = l.val) (hlv' : lv' ∈ WinT),
              heq ▸ w ⟨lv', hlv'⟩ = w l := by
            rintro lv' rfl hlv'; rfl
          exact hCast hlc _ }
    unfold evalSubTN
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w _
    refine Finset.prod_bij (fun i _ => ⟨vMap i.val, Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (vMap.injective (Subtype.mk.inj h)))
      (fun e _ => by
        rcases Finset.mem_image.mp e.2 with ⟨i, hi, heq⟩
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext heq⟩)
      (fun i _ => by
        dsimp only [sliceT]
        apply congrArg (T (vMap i.val)); funext l
        by_cases h0 : l.val = 0
        · rcases l with ⟨lv, hlv⟩; dsimp only at h0 ⊢; subst h0
          have h0O : (0 : Fin 5) ∈ O := (hOeq 0).mpr (Or.inl rfl)
          simp only [h0O, ↓reduceDIte]
        · simp only [h0, ↓reduceDIte]
          let lc := lMap.symm ⟨l.val, h0⟩
          have hlc : (lMap lc).val = l.val := congrArg Subtype.val (lMap.apply_symm_apply ⟨l.val, h0⟩)
          by_cases hB : lc ∈ a.arcBoundary
          · have hlO : l.val ∈ O := (hOeq l.val).mpr (Or.inr ⟨lc, hB, hlc⟩)
            dsimp only [lc] at hB
            simp only [hB, hlO, ↓reduceDIte]
          · have hlNotO : l.val ∉ O := fun hO => by
              rcases (hOeq l.val).mp hO with h0' | ⟨lc', hlc', hEq⟩
              · exact h0 h0'
              · exact hB ((lMap.injective (Subtype.ext (hEq.trans hlc.symm))) ▸ hlc')
            dsimp only [lc] at hB
            simp only [hB, hlNotO, ↓reduceDIte, eW, Equiv.coe_fn_mk])
  -- Full contraction equals `∑ s : Dom 0, evalFullTN (cycleInc 4) (sliceT T s) ∅ _`!
  have hSliceFull : ∀ T : ∀ e : Fin 4, HNTensor Dom (theta122Inc e),
      evalFullTN theta122Inc T ∅ emptyLegAssign =
        ∑ s : Dom 0, evalFullTN (cycleInc 4) (sliceT T s) ∅ (fun l => nomatch l.2) := by
    intro T
    unfold evalFullTN evalSubTN
    have hWT : ((Finset.univ : Finset (Fin 4)).biUnion theta122Inc) \ ∅ = Finset.univ := by decide
    have hWC : ((Finset.univ : Finset (Fin 4)).biUnion (cycleInc 4)) \ ∅ = Finset.univ := by decide
    let eW : (Dom 0 × LegAssign DomC ((Finset.univ : Finset (Fin 4)).biUnion (cycleInc 4) \ ∅)) ≃
        LegAssign Dom ((Finset.univ : Finset (Fin 4)).biUnion theta122Inc \ ∅) :=
      { toFun := fun p l =>
          if h0 : l.val = 0 then h0.symm ▸ p.1
          else
            let lc := lMap.symm ⟨l.val, h0⟩
            have hlc : (lMap lc).val = l.val := congrArg Subtype.val (lMap.apply_symm_apply ⟨l.val, h0⟩)
            hlc ▸ p.2 ⟨lc, by rw [hWC]; exact Finset.mem_univ _⟩
        invFun := fun w =>
          (w ⟨0, by rw [hWT]; exact Finset.mem_univ _⟩,
           fun lc => w ⟨(lMap lc.val).val, by rw [hWT]; exact Finset.mem_univ _⟩)
        left_inv := fun ⟨s, wc⟩ => by
          ext
          · simp
          · rename_i lc
            simp only [(lMap lc.val).2, ↓reduceDIte]
            have hCast : ∀ {lc' : Fin 4} (heq : lc' = lc.val)
                (hlc' : lc' ∈ (Finset.univ : Finset (Fin 4)).biUnion (cycleInc 4) \ ∅)
                (hDom : (lMap lc').val = (lMap lc.val).val),
                (hDom ▸ (wc ⟨lc', hlc'⟩ : Dom (lMap lc').val) : Dom (lMap lc.val).val) = wc lc := by
              rintro lc' rfl hlc' _; rfl
            exact hCast (lMap.symm_apply_apply lc.val) _ _
        right_inv := fun w => by
          funext l
          by_cases h0 : l.val = 0
          · rcases l with ⟨lv, hlv⟩; dsimp only at h0; subst h0; simp
          · simp only [h0, ↓reduceDIte]
            have hlc : (lMap (lMap.symm ⟨l.val, h0⟩)).val = l.val :=
              congrArg (fun x : {x : Fin 5 // x ≠ 0} => x.val) (lMap.apply_symm_apply ⟨l.val, h0⟩)
            have hCast : ∀ {lv' : Fin 5} (heq : lv' = l.val)
                (hlv' : lv' ∈ (Finset.univ : Finset (Fin 4)).biUnion theta122Inc \ ∅),
                heq ▸ w ⟨lv', hlv'⟩ = w l := by
              rintro lv' rfl hlv'; rfl
            exact hCast hlc _ }
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro wc _
    refine Finset.prod_bij (fun e _ => ⟨vMap.symm e.val, Finset.mem_univ _⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (vMap.symm.injective (Subtype.mk.inj h)))
      (fun i _ => ⟨⟨vMap i.val, Finset.mem_univ _⟩, Finset.mem_univ _, Subtype.ext (vMap.symm_apply_apply i.val)⟩)
      (fun e _ => by
        dsimp only [sliceT]
        have hve : vMap (vMap.symm e.val) = e.val := vMap.apply_symm_apply e.val
        rcases e with ⟨ev, hev⟩; dsimp only at hve ⊢
        generalize hi : vMap.symm ev = i
        have hvi : vMap i = ev := hi ▸ hve
        subst hvi
        apply congrArg (T (vMap i)); funext l
        simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk])
  -- The 4 open arcs on `C₄` and their winding-1 closed walk!
  let a0 : OpenArc 4 := ⟨0, 2, by omega, by omega⟩
  let a1 : OpenArc 4 := ⟨3, 2, by omega, by omega⟩
  let a2 : OpenArc 4 := ⟨3, 3, by omega, by omega⟩
  let a3 : OpenArc 4 := ⟨1, 3, by omega, by omega⟩
  let arcs : Finset (OpenArc 4) := {a0, a1, a2, a3}
  have hUnit : HasUnitWindingComp arcs := by
    refine ⟨0, ?_⟩
    have h0 : a0 ∈ arcs := by simp [arcs]
    have h1 : a1 ∈ arcs := by simp [arcs]
    have h2 : a2 ∈ arcs := by simp [arcs]
    have h3 : a3 ∈ arcs := by simp [arcs]
    have hw := ArcWalk.fwd a0 h0 rfl (by dsimp only [a0]; decide : a0.arcEnd = 2)
      (ArcWalk.bwd a2 h2 rfl (by dsimp only [a2]; decide : a2.arcEnd = 2)
        (ArcWalk.fwd a1 h1 rfl (by dsimp only [a1]; decide : a1.arcEnd = 1)
          (ArcWalk.fwd a3 h3 rfl (by dsimp only [a3]; decide : a3.arcEnd = 0)
            (ArcWalk.nil 0))))
    have hsum : a0.arcWinding + (-a2.arcWinding + (a1.arcWinding + (a3.arcWinding + 0))) = 1 := by
      dsimp only [a0, a1, a2, a3]; decide
    rwa [hsum] at hw
  have hEnt4 := cycle_openArc_entails_of_unitWinding (L := 4) (by omega) arcs hUnit
  rw [hSliceFull T₁, hSliceFull T₂]
  apply Finset.sum_congr rfl; intro s _
  have hPremS : ∀ p ∈ openArcPremSet arcs,
      evalSubTN (cycleInc 4) (sliceT T₁ s) p.1 p.2 =
      evalSubTN (cycleInc 4) (sliceT T₂ s) p.1 p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    simp only [arcs, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rcases hP0 with ⟨q, hqMem, hq1⟩
      have hF : a0.arcFactors.image vMap = q.1 := by
        rw [hq1]; have : a0.arcFactors = {0, 1} := by dsimp only [a0]; decide
        rw [this, Finset.image_insert, Finset.image_singleton]
      have hO : q.2 = boundaryLegs theta122Inc q.1 :=
        (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry q hqMem)
      funext x
      rw [hSliceSub T₁ s a0 (Or.inl ⟨by dsimp only [a0]; decide, by dsimp only [a0]; decide⟩) x,
          hSliceSub T₂ s a0 (Or.inl ⟨by dsimp only [a0]; decide, by dsimp only [a0]; decide⟩) x]
      have hEq := hPrem q hqMem
      rw [hO, ← hF] at hEq; exact congrFun hEq _
    · rcases hP1 with ⟨q, hqMem, hq1⟩
      have hF : a1.arcFactors.image vMap = q.1 := by
        rw [hq1]; have : a1.arcFactors = {3, 0} := by dsimp only [a1]; decide
        rw [this, Finset.image_insert, Finset.image_singleton]
      have hO : q.2 = boundaryLegs theta122Inc q.1 :=
        (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry q hqMem)
      funext x
      rw [hSliceSub T₁ s a1 (Or.inl ⟨by dsimp only [a1]; decide, by dsimp only [a1]; decide⟩) x,
          hSliceSub T₂ s a1 (Or.inl ⟨by dsimp only [a1]; decide, by dsimp only [a1]; decide⟩) x]
      have hEq := hPrem q hqMem
      rw [hO, ← hF] at hEq; exact congrFun hEq _
    · rcases hP2 with ⟨q, hqMem, hq1⟩
      have hF : a2.arcFactors.image vMap = q.1 := by
        rw [hq1]; have : a2.arcFactors = {3, 0, 1} := by dsimp only [a2]; decide
        rw [this, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      have hO : q.2 = boundaryLegs theta122Inc q.1 :=
        (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry q hqMem)
      funext x
      rw [hSliceSub T₁ s a2 (Or.inl ⟨by dsimp only [a2]; decide, by dsimp only [a2]; decide⟩) x,
          hSliceSub T₂ s a2 (Or.inl ⟨by dsimp only [a2]; decide, by dsimp only [a2]; decide⟩) x]
      have hEq := hPrem q hqMem
      rw [hO, ← hF] at hEq; exact congrFun hEq _
    · rcases hP3 with ⟨q, hqMem, hq1⟩
      have hF : a3.arcFactors.image vMap = q.1 := by
        rw [hq1]; have : a3.arcFactors = {1, 2, 3} := by dsimp only [a3]; decide
        rw [this, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      have hO : q.2 = boundaryLegs theta122Inc q.1 :=
        (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry q hqMem)
      funext x
      rw [hSliceSub T₁ s a3 (Or.inr ⟨by dsimp only [a3]; decide, by dsimp only [a3]; decide⟩) x,
          hSliceSub T₂ s a3 (Or.inr ⟨by dsimp only [a3]; decide, by dsimp only [a3]; decide⟩) x]
      have hEq := hPrem q hqMem
      rw [hO, ← hF] at hEq; exact congrFun hEq _
  exact congrFun (hEnt4 DomC (sliceT T₁ s) (sliceT T₂ s) hPremS) (fun l => nomatch l.2)

lemma theta122_slicedCycle_entails
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2)
    {inc' : Nat} (hSub : inc' &&& premMask13 Prem = inc')
    (hSl : isSlicedSuperset inc' = true) :
    HyperTNEntails theta122Inc Prem := by
  have hHasMask : ∀ {s j : Nat}, j < 13 → scopeMask13 j = s →
      (inc'.testBit j = true) → ∃ p ∈ Prem, p.1 = maskToFinset4 s := by
    intro s j hj hs hbit
    have hPmBit : (premMask13 Prem).testBit j = true := by
      have h := congrArg (fun n => n.testBit j) hSub
      rw [Nat.testBit_and, hbit, Bool.true_and] at h; exact h
    rcases (testBit_premMask13 Prem hj).mp hPmBit with ⟨p, hpMem, hpMask⟩
    exact ⟨p, hpMem, by rw [← hs, ← hpMask, maskToFinset4_fin4Mask]⟩
  rcases Bool.or_eq_true _ _ |>.mp hSl with hS1 | hS2
  · -- Family 1: `{5, 9, 13, 14}` (`{0,2}, {0,3}, {0,2,3}, {1,2,3}`)
    have hS1' : slicedMask1 &&& inc' = slicedMask1 := by
      change 6240 &&& inc' = 6240; simpa [beq_iff_eq] using hS1
    have hBit : ∀ j < 13, slicedMask1.testBit j = true → inc'.testBit j = true := fun j _ h => by
      have h1 := congrArg (fun n => n.testBit j) hS1'
      rw [Nat.testBit_and, h, Bool.true_and] at h1; exact h1
    let vMap : Equiv.Perm (Fin 4) :=
      { toFun := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
        invFun := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    let lMap : Fin 4 ≃ { l : Fin 5 // l ≠ 0 } :=
      { toFun := fun l => match l with
          | 0 => ⟨2, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩
        invFun := fun ⟨lv, hlv⟩ => match lv, hlv with
          | 1, _ => 1 | 2, _ => 0 | 3, _ => 2 | 4, _ => 3 | 0, hlv => False.elim (hlv rfl)
        left_inv := fun l => by fin_cases l <;> rfl
        right_inv := fun ⟨lv, hlv⟩ => by fin_cases lv <;> first | exact absurd rfl hlv | rfl }
    refine theta122_sliced_of_perm vMap lMap (Or.inl rfl) (Or.inr rfl)
      (fun i l => by fin_cases i <;> fin_cases l <;> (dsimp only [vMap, lMap]; decide)) Prem hPremBdry ?_ ?_ ?_ ?_
    · rcases hHasMask (j := 5) (by omega) rfl (hBit 5 (by omega) (by decide)) with ⟨p, hp, h1⟩
      exact ⟨p, hp, h1.trans (by dsimp only [vMap]; decide)⟩
    · rcases hHasMask (j := 6) (by omega) rfl (hBit 6 (by omega) (by decide)) with ⟨p, hp, h1⟩
      exact ⟨p, hp, h1.trans (by dsimp only [vMap]; decide)⟩
    · rcases hHasMask (j := 11) (by omega) rfl (hBit 11 (by omega) (by decide)) with ⟨p, hp, h1⟩
      exact ⟨p, hp, h1.trans (by dsimp only [vMap]; decide)⟩
    · rcases hHasMask (j := 12) (by omega) rfl (hBit 12 (by omega) (by decide)) with ⟨p, hp, h1⟩
      exact ⟨p, hp, h1.trans (by dsimp only [vMap]; decide)⟩
  · -- Family 2: `{6, 10, 13, 14}` (`{1,2}, {1,3}, {1,2,3}, {0,2,3}`)
    have hS2' : slicedMask2 &&& inc' = slicedMask2 := by
      change 6528 &&& inc' = 6528; simpa [beq_iff_eq] using hS2
    have hBit : ∀ j < 13, slicedMask2.testBit j = true → inc'.testBit j = true := fun j _ h => by
      have h1 := congrArg (fun n => n.testBit j) hS2'
      rw [Nat.testBit_and, h, Bool.true_and] at h1; exact h1
    let vMap : Equiv.Perm (Fin 4) :=
      { toFun := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3
        invFun := fun i => match i with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    let lMap : Fin 4 ≃ { l : Fin 5 // l ≠ 0 } :=
      { toFun := fun l => match l with
          | 0 => ⟨4, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨2, by decide⟩
        invFun := fun ⟨lv, hlv⟩ => match lv, hlv with
          | 1, _ => 2 | 2, _ => 3 | 3, _ => 1 | 4, _ => 0 | 0, hlv => False.elim (hlv rfl)
        left_inv := fun l => by fin_cases l <;> rfl
        right_inv := fun ⟨lv, hlv⟩ => by fin_cases lv <;> first | exact absurd rfl hlv | rfl }
    refine theta122_sliced_of_perm vMap lMap (Or.inr rfl) (Or.inl rfl)
      (fun i l => by fin_cases i <;> fin_cases l <;> (dsimp only [vMap, lMap]; decide)) Prem hPremBdry ?_ ?_ ?_ ?_
    · rcases hHasMask (j := 7) (by omega) rfl (hBit 7 (by omega) (by decide)) with ⟨p, hp, h1⟩
      exact ⟨p, hp, h1.trans (by dsimp only [vMap]; decide)⟩
    · rcases hHasMask (j := 8) (by omega) rfl (hBit 8 (by omega) (by decide)) with ⟨p, hp, h1⟩
      exact ⟨p, hp, h1.trans (by dsimp only [vMap]; decide)⟩
    · rcases hHasMask (j := 12) (by omega) rfl (hBit 12 (by omega) (by decide)) with ⟨p, hp, h1⟩
      exact ⟨p, hp, h1.trans (by dsimp only [vMap]; decide)⟩
    · rcases hHasMask (j := 11) (by omega) rfl (hBit 11 (by omega) (by decide)) with ⟨p, hp, h1⟩
      exact ⟨p, hp, h1.trans (by dsimp only [vMap]; decide)⟩

/-! #### Dim `≤ 2` Separating Witnesses Over ANY Characteristic-0 Field `K` (`ℝ` and `ℂ`!) -/

/-- Helper: in any `CharZero` field `K`, `(2 : K) ^ z = 1` implies `z = 0`. -/
private lemma zpow_two_eq_one_iff {K : Type} [Field K] [CharZero K] (z : ℤ) :
    (2 : K) ^ z = 1 → z = 0 := by
  have hNat : ∀ n : ℕ, (2 : K) ^ n = 1 → n = 0 := by
    intro n h
    have hq : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by simpa using h
    have hN : 2 ^ n = 1 := Nat.cast_injective hq
    by_contra hn0
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  intro h
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · have hn := hNat n (by simpa using h); simp [hn]
  · rw [zpow_neg, inv_eq_one] at h
    have hn := hNat n (by simpa using h); simp [hn]

/-- Helper: `evalSubTNK` on singleton domains `Dom _ = PUnit` is the product over `A`. -/
private lemma evalSubTNK_punit {K : Type} [Field K] {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K (fun _ : L => PUnit) (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign (fun _ : L => PUnit) O) :
    evalSubTNK inc T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := by
  unfold evalSubTNK
  rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
  · rw [← Finset.prod_coe_sort A]
  · intro w _ hne; exact absurd (funext fun _ => rfl) hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Dyadic character witness (`d = 1 ≤ 2`) over any `CharZero` field `K`. -/
private lemma theta122_sep_dyadic {K : Type} [Field K] [CharZero K]
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (v0 v1 v2 v3 : ℤ) (hSumNe : v0 + v1 + v2 + v3 ≠ 0)
    (hPremZero : ∀ p ∈ Prem, maskSumInt v0 v1 v2 v3 (fin4Mask p.1) = 0) :
    ¬ HyperTNEntailsDimK K theta122Inc Prem 2 := by
  intro hEnt
  let v : Fin 4 → ℤ := fun e => match e with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  have hSumA : ∀ A : Finset (Fin 4), (∑ e ∈ A, v e) = maskSumInt v0 v1 v2 v3 (fin4Mask A) := by
    intro A
    have h1 : (Finset.univ.filter (· ∈ A)) = A := by ext e; simp
    have h2 : ∑ e ∈ A, v e = ∑ e : Fin 4, if e ∈ A then v e else 0 := by
      rw [← Finset.sum_filter, h1]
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
  let T₁ : ∀ e : Fin 4, HNTensorK K (fun _ : Fin 5 => PUnit) (theta122Inc e) := fun _ _ => 1
  let T₂ : ∀ e : Fin 4, HNTensorK K (fun _ : Fin 5 => PUnit) (theta122Inc e) := fun e _ => (2 : K) ^ (v e)
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hProdZpow : ∀ A : Finset (Fin 4), (∏ e ∈ A, (2 : K) ^ (v e)) = (2 : K) ^ (∑ e ∈ A, v e) := by
    intro A; induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ h2ne, ih]
  have hP : ∀ p ∈ Prem, evalSubTNK theta122Inc T₁ p.1 p.2 = evalSubTNK theta122Inc T₂ p.1 p.2 := by
    intro p hp; funext x
    rw [evalSubTNK_punit, evalSubTNK_punit]
    simp only [T₁, T₂, Finset.prod_const_one, hProdZpow, hSumA, hPremZero p hp, zpow_zero]
  have hFull := congrFun (hEnt (fun _ => PUnit) (fun _ => by simp) T₁ T₂ hP) emptyLegAssign
  unfold evalFullTNK at hFull
  rw [evalSubTNK_punit, evalSubTNK_punit] at hFull
  simp only [T₁, T₂, Finset.prod_const_one, hProdZpow, Fin.sum_univ_four, v] at hFull
  exact hSumNe (zpow_two_eq_one_iff _ hFull.symm)

/-- Sign character witness (`d = 1 ≤ 2`) over any `CharZero` field `K`. -/
private lemma theta122_sep_sign {K : Type} [Field K] [CharZero K]
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (v0 v1 v2 v3 : ℕ) (hSumOdd : (v0 + v1 + v2 + v3) % 2 = 1)
    (hPremEven : ∀ p ∈ Prem, maskSumNat v0 v1 v2 v3 (fin4Mask p.1) % 2 = 0) :
    ¬ HyperTNEntailsDimK K theta122Inc Prem 2 := by
  intro hEnt
  let v : Fin 4 → ℕ := fun e => match e with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  have hSumA : ∀ A : Finset (Fin 4), (∑ e ∈ A, v e) = maskSumNat v0 v1 v2 v3 (fin4Mask A) := by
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
  let T₁ : ∀ e : Fin 4, HNTensorK K (fun _ : Fin 5 => PUnit) (theta122Inc e) := fun _ _ => 1
  let T₂ : ∀ e : Fin 4, HNTensorK K (fun _ : Fin 5 => PUnit) (theta122Inc e) := fun e _ => (-1 : K) ^ (v e)
  have hProdNeg1 : ∀ A : Finset (Fin 4), (∏ e ∈ A, (-1 : K) ^ (v e)) = (-1 : K) ^ (∑ e ∈ A, v e) := by
    intro A; induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
  have hP : ∀ p ∈ Prem, evalSubTNK theta122Inc T₁ p.1 p.2 = evalSubTNK theta122Inc T₂ p.1 p.2 := by
    intro p hp; funext x
    rw [evalSubTNK_punit, evalSubTNK_punit]
    simp only [T₁, T₂, Finset.prod_const_one, hProdNeg1, hSumA]
    have hEv : Even (maskSumNat v0 v1 v2 v3 (fin4Mask p.1)) := Nat.even_iff.mpr (hPremEven p hp)
    rw [hEv.neg_one_pow]
  have hFull := congrFun (hEnt (fun _ => PUnit) (fun _ => by simp) T₁ T₂ hP) emptyLegAssign
  unfold evalFullTNK at hFull
  rw [evalSubTNK_punit, evalSubTNK_punit] at hFull
  simp only [T₁, T₂, Finset.prod_const_one, hProdNeg1, Fin.sum_univ_four, v] at hFull
  have hOdd : Odd (v0 + v1 + v2 + v3) := Nat.odd_iff.mpr hSumOdd
  rw [hOdd.neg_one_pow] at hFull
  have h20 : (2 : K) = 0 := by
    calc (2 : K) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [← hFull]
      _ = 0 := sub_self 1
  exact (by norm_num : (2 : K) ≠ 0) h20

/-! #### Rational Dim-2 Eisenstein Trace-Dual Witness for the 3 Cubic Families -/

/-- Multiplication in `K[ζ]/(1 + ζ + ζ²)` represented as `K × K` (`(a, b) ↔ a + b ζ`). -/
private def eMul {K : Type} [Field K] (x y : K × K) : K × K :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

private def eTr {K : Type} [Field K] (x : K × K) : K :=
  2 * x.1 - x.2

private def eZetaPow {K : Type} [Field K] (n : ℕ) : K × K :=
  match n % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

private def eBasisP {K : Type} [Field K] : Fin 2 → K × K
  | 0 => (1, 0)
  | 1 => (0, 1)

private noncomputable def eDualQ {K : Type} [Field K] : Fin 2 → K × K
  | 0 => (1 / 3, -1 / 3)
  | 1 => (-1 / 3, -2 / 3)

private lemma eMul_comm {K : Type} [Field K] (x y : K × K) : eMul x y = eMul y x := by
  ext <;> simp only [eMul] <;> ring

private lemma eMul_assoc {K : Type} [Field K] (x y z : K × K) :
    eMul (eMul x y) z = eMul x (eMul y z) := by
  ext <;> simp only [eMul] <;> ring

private lemma eMul_one_left {K : Type} [Field K] (x : K × K) : eMul (1, 0) x = x := by
  ext <;> simp only [eMul] <;> ring

private lemma eZetaPow_add {K : Type} [Field K] (m n : ℕ) :
    eMul (eZetaPow (K := K) m) (eZetaPow (K := K) n) = eZetaPow (K := K) (m + n) := by
  unfold eZetaPow
  rw [Nat.add_mod]
  have hm : m % 3 < 3 := Nat.mod_lt m (by omega)
  have hn : n % 3 < 3 := Nat.mod_lt n (by omega)
  generalize ha : m % 3 = a at hm ⊢
  generalize hb : n % 3 = b at hn ⊢
  clear ha hb
  interval_cases a <;> interval_cases b <;> (ext <;> simp [eMul])

/-- Core trace-dual merge identity: `∑ i : Fin 2, Tr(a p_i) * Tr(b q_i) = Tr(a b)`! -/
private lemma eTr_merge {K : Type} [Field K] [CharZero K] (a b : K × K) :
    (∑ i : Fin 2, eTr (eMul a (eBasisP i)) * eTr (eMul b (eDualQ i))) = eTr (eMul a b) := by
  rw [Fin.sum_univ_two]
  simp only [eTr, eMul, eBasisP, eDualQ]
  have h3 : (3 : K) ≠ 0 := by norm_num
  field_simp [h3]; ring

/-- Core trace-dual loop identity: `∑ i : Fin 2, Tr(a * p_i * q_i) = Tr(a)`! -/
private lemma eTr_loop {K : Type} [Field K] [CharZero K] (a : K × K) :
    (∑ i : Fin 2, eTr (eMul a (eMul (eBasisP i) (eDualQ i)))) = eTr a := by
  rw [Fin.sum_univ_two]
  simp only [eTr, eMul, eBasisP, eDualQ]
  have h3 : (3 : K) ≠ 0 := by norm_num
  field_simp [h3]; ring

private noncomputable def cubicF0 {K : Type} [Field K] (z : Fin 4 → K × K) (x0 x1 x2 : Fin 2) : K :=
  eTr (eMul (z 0) (eMul (eBasisP x0) (eMul (eBasisP x1) (eBasisP x2))))

private noncomputable def cubicF1 {K : Type} [Field K] (z : Fin 4 → K × K) (x0 x3 x4 : Fin 2) : K :=
  eTr (eMul (z 1) (eMul (eDualQ x0) (eMul (eBasisP x3) (eBasisP x4))))

private noncomputable def cubicF2 {K : Type} [Field K] (z : Fin 4 → K × K) (x1 x3 : Fin 2) : K :=
  eTr (eMul (z 2) (eMul (eDualQ x1) (eDualQ x3)))

private noncomputable def cubicF3 {K : Type} [Field K] (z : Fin 4 → K × K) (x2 x4 : Fin 2) : K :=
  eTr (eMul (z 3) (eMul (eDualQ x2) (eDualQ x4)))

private noncomputable def cubicSite {K : Type} [Field K] (z : Fin 4 → K × K) :
    ∀ e : Fin 4, HNTensorK K (fun _ : Fin 5 => Fin 2) (theta122Inc e) :=
  fun e x =>
    match e with
    | 0 => cubicF0 z (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
    | 1 => cubicF1 z (x ⟨0, by decide⟩) (x ⟨3, by decide⟩) (x ⟨4, by decide⟩)
    | 2 => cubicF2 z (x ⟨1, by decide⟩) (x ⟨3, by decide⟩)
    | 3 => cubicF3 z (x ⟨2, by decide⟩) (x ⟨4, by decide⟩)

private lemma cubic_hPair01 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x1 x2 x3 x4 : Fin 2) :
    (∑ x0 : Fin 2, cubicF0 z x0 x1 x2 * cubicF1 z x0 x3 x4) =
      eTr (eMul (eMul (z 0) (z 1)) (eMul (eBasisP x1) (eMul (eBasisP x2) (eMul (eBasisP x3) (eBasisP x4))))) := by
  have hEq : ∀ x0 : Fin 2, cubicF0 z x0 x1 x2 * cubicF1 z x0 x3 x4 =
      eTr (eMul (eMul (z 0) (eMul (eBasisP x1) (eBasisP x2))) (eBasisP x0)) *
      eTr (eMul (eMul (z 1) (eMul (eBasisP x3) (eBasisP x4))) (eDualQ x0)) := fun x0 => by
    dsimp only [cubicF0, cubicF1]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
  simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring

private lemma cubic_hPair02 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x0 x2 x3 : Fin 2) :
    (∑ x1 : Fin 2, cubicF0 z x0 x1 x2 * cubicF2 z x1 x3) =
      eTr (eMul (eMul (z 0) (z 2)) (eMul (eBasisP x0) (eMul (eBasisP x2) (eDualQ x3)))) := by
  have hEq : ∀ x1 : Fin 2, cubicF0 z x0 x1 x2 * cubicF2 z x1 x3 =
      eTr (eMul (eMul (z 0) (eMul (eBasisP x0) (eBasisP x2))) (eBasisP x1)) *
      eTr (eMul (eMul (z 2) (eDualQ x3)) (eDualQ x1)) := fun x1 => by
    dsimp only [cubicF0, cubicF2]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
  simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring

private lemma cubic_hPair03 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x0 x1 x4 : Fin 2) :
    (∑ x2 : Fin 2, cubicF0 z x0 x1 x2 * cubicF3 z x2 x4) =
      eTr (eMul (eMul (z 0) (z 3)) (eMul (eBasisP x0) (eMul (eBasisP x1) (eDualQ x4)))) := by
  have hEq : ∀ x2 : Fin 2, cubicF0 z x0 x1 x2 * cubicF3 z x2 x4 =
      eTr (eMul (eMul (z 0) (eMul (eBasisP x0) (eBasisP x1))) (eBasisP x2)) *
      eTr (eMul (eMul (z 3) (eDualQ x4)) (eDualQ x2)) := fun x2 => by
    dsimp only [cubicF0, cubicF3]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
  simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring

private lemma cubic_hPair12 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x0 x1 x4 : Fin 2) :
    (∑ x3 : Fin 2, cubicF1 z x0 x3 x4 * cubicF2 z x1 x3) =
      eTr (eMul (eMul (z 1) (z 2)) (eMul (eDualQ x0) (eMul (eBasisP x4) (eDualQ x1)))) := by
  have hEq : ∀ x3 : Fin 2, cubicF1 z x0 x3 x4 * cubicF2 z x1 x3 =
      eTr (eMul (eMul (z 1) (eMul (eDualQ x0) (eBasisP x4))) (eBasisP x3)) *
      eTr (eMul (eMul (z 2) (eDualQ x1)) (eDualQ x3)) := fun x3 => by
    dsimp only [cubicF1, cubicF2]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
  simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring

private lemma cubic_hPair13 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x0 x2 x3 : Fin 2) :
    (∑ x4 : Fin 2, cubicF1 z x0 x3 x4 * cubicF3 z x2 x4) =
      eTr (eMul (eMul (z 1) (z 3)) (eMul (eDualQ x0) (eMul (eBasisP x3) (eDualQ x2)))) := by
  have hEq : ∀ x4 : Fin 2, cubicF1 z x0 x3 x4 * cubicF3 z x2 x4 =
      eTr (eMul (eMul (z 1) (eMul (eDualQ x0) (eBasisP x3))) (eBasisP x4)) *
      eTr (eMul (eMul (z 3) (eDualQ x2)) (eDualQ x4)) := fun x4 => by
    dsimp only [cubicF1, cubicF3]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
  simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring

private lemma cubic_hTri012 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x2 x4 : Fin 2) :
    (∑ x3 : Fin 2, ∑ x1 : Fin 2, ∑ x0 : Fin 2, cubicF0 z x0 x1 x2 * cubicF1 z x0 x3 x4 * cubicF2 z x1 x3) =
      eTr (eMul (eMul (eMul (z 0) (z 1)) (z 2)) (eMul (eBasisP x2) (eBasisP x4))) := by
  simp_rw [← Finset.sum_mul, cubic_hPair01]
  have hStep2 : ∀ x3 : Fin 2,
      (∑ x1 : Fin 2, eTr (eMul (eMul (z 0) (z 1)) (eMul (eBasisP x1) (eMul (eBasisP x2) (eMul (eBasisP x3) (eBasisP x4))))) * cubicF2 z x1 x3) =
      eTr (eMul (eMul (eMul (eMul (z 0) (z 1)) (z 2)) (eMul (eBasisP x2) (eBasisP x4))) (eMul (eBasisP x3) (eDualQ x3))) := fun x3 => by
    have hEq : ∀ x1 : Fin 2,
        eTr (eMul (eMul (z 0) (z 1)) (eMul (eBasisP x1) (eMul (eBasisP x2) (eMul (eBasisP x3) (eBasisP x4))))) * cubicF2 z x1 x3 =
        eTr (eMul (eMul (eMul (z 0) (z 1)) (eMul (eBasisP x2) (eMul (eBasisP x3) (eBasisP x4)))) (eBasisP x1)) *
        eTr (eMul (eMul (z 2) (eDualQ x3)) (eDualQ x1)) := fun x1 => by
      dsimp only [cubicF2]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
    simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring
  simp_rw [hStep2, eTr_loop]

private lemma cubic_hTri013 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x1 x3 : Fin 2) :
    (∑ x4 : Fin 2, ∑ x2 : Fin 2, ∑ x0 : Fin 2, cubicF0 z x0 x1 x2 * cubicF1 z x0 x3 x4 * cubicF3 z x2 x4) =
      eTr (eMul (eMul (eMul (z 0) (z 1)) (z 3)) (eMul (eBasisP x1) (eBasisP x3))) := by
  simp_rw [← Finset.sum_mul, cubic_hPair01]
  have hStep2 : ∀ x4 : Fin 2,
      (∑ x2 : Fin 2, eTr (eMul (eMul (z 0) (z 1)) (eMul (eBasisP x1) (eMul (eBasisP x2) (eMul (eBasisP x3) (eBasisP x4))))) * cubicF3 z x2 x4) =
      eTr (eMul (eMul (eMul (eMul (z 0) (z 1)) (z 3)) (eMul (eBasisP x1) (eBasisP x3))) (eMul (eBasisP x4) (eDualQ x4))) := fun x4 => by
    have hEq : ∀ x2 : Fin 2,
        eTr (eMul (eMul (z 0) (z 1)) (eMul (eBasisP x1) (eMul (eBasisP x2) (eMul (eBasisP x3) (eBasisP x4))))) * cubicF3 z x2 x4 =
        eTr (eMul (eMul (eMul (z 0) (z 1)) (eMul (eBasisP x1) (eMul (eBasisP x3) (eBasisP x4)))) (eBasisP x2)) *
        eTr (eMul (eMul (z 3) (eDualQ x4)) (eDualQ x2)) := fun x2 => by
      dsimp only [cubicF3]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
    simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring
  simp_rw [hStep2, eTr_loop]

private lemma cubic_hTri023 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x0 x3 x4 : Fin 2) :
    (∑ x2 : Fin 2, ∑ x1 : Fin 2, cubicF0 z x0 x1 x2 * cubicF2 z x1 x3 * cubicF3 z x2 x4) =
      eTr (eMul (eMul (eMul (z 0) (z 2)) (z 3)) (eMul (eBasisP x0) (eMul (eDualQ x3) (eDualQ x4)))) := by
  simp_rw [← Finset.sum_mul, cubic_hPair02]
  have hEq : ∀ x2 : Fin 2,
      eTr (eMul (eMul (z 0) (z 2)) (eMul (eBasisP x0) (eMul (eBasisP x2) (eDualQ x3)))) * cubicF3 z x2 x4 =
      eTr (eMul (eMul (eMul (z 0) (z 2)) (eMul (eBasisP x0) (eDualQ x3))) (eBasisP x2)) *
      eTr (eMul (eMul (z 3) (eDualQ x4)) (eDualQ x2)) := fun x2 => by
    dsimp only [cubicF3]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
  simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring

private lemma cubic_hTri123 {K : Type} [Field K] [CharZero K]
    (z : Fin 4 → K × K) (x0 x1 x2 : Fin 2) :
    (∑ x4 : Fin 2, ∑ x3 : Fin 2, cubicF1 z x0 x3 x4 * cubicF2 z x1 x3 * cubicF3 z x2 x4) =
      eTr (eMul (eMul (eMul (z 1) (z 2)) (z 3)) (eMul (eDualQ x0) (eMul (eDualQ x1) (eDualQ x2)))) := by
  simp_rw [← Finset.sum_mul, cubic_hPair12]
  have hEq : ∀ x4 : Fin 2,
      eTr (eMul (eMul (z 1) (z 2)) (eMul (eDualQ x0) (eMul (eBasisP x4) (eDualQ x1)))) * cubicF3 z x2 x4 =
      eTr (eMul (eMul (eMul (z 1) (z 2)) (eMul (eDualQ x0) (eDualQ x1))) (eBasisP x4)) *
      eTr (eMul (eMul (z 3) (eDualQ x2)) (eDualQ x4)) := fun x4 => by
    dsimp only [cubicF3]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
  simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring

private lemma cubic_hFullSum {K : Type} [Field K] [CharZero K] (z : Fin 4 → K × K) :
    (∑ x4 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x1 : Fin 2, ∑ x0 : Fin 2,
      cubicF0 z x0 x1 x2 * cubicF1 z x0 x3 x4 * cubicF2 z x1 x3 * cubicF3 z x2 x4) =
    eTr (eMul (eMul (eMul (z 0) (z 1)) (z 2)) (z 3)) := by
  have hPull : ∀ x4 x2 : Fin 2,
      (∑ x3 : Fin 2, ∑ x1 : Fin 2, ∑ x0 : Fin 2,
        cubicF0 z x0 x1 x2 * cubicF1 z x0 x3 x4 * cubicF2 z x1 x3 * cubicF3 z x2 x4) =
      (∑ x3 : Fin 2, ∑ x1 : Fin 2, ∑ x0 : Fin 2,
        cubicF0 z x0 x1 x2 * cubicF1 z x0 x3 x4 * cubicF2 z x1 x3) * cubicF3 z x2 x4 := by
    intro x4 x2
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x3 _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x1 _
    rw [Finset.sum_mul]
  simp_rw [hPull, cubic_hTri012]
  have hStep : ∀ x4 : Fin 2,
      (∑ x2 : Fin 2, eTr (eMul (eMul (eMul (z 0) (z 1)) (z 2)) (eMul (eBasisP x2) (eBasisP x4))) * cubicF3 z x2 x4) =
      eTr (eMul (eMul (eMul (eMul (z 0) (z 1)) (z 2)) (z 3)) (eMul (eBasisP x4) (eDualQ x4))) := fun x4 => by
    have hEq : ∀ x2 : Fin 2,
        eTr (eMul (eMul (eMul (z 0) (z 1)) (z 2)) (eMul (eBasisP x2) (eBasisP x4))) * cubicF3 z x2 x4 =
        eTr (eMul (eMul (eMul (eMul (z 0) (z 1)) (z 2)) (eBasisP x4)) (eBasisP x2)) *
        eTr (eMul (eMul (z 3) (eDualQ x4)) (eDualQ x2)) := fun x2 => by
      dsimp only [cubicF3]; congr 2 <;> (ext <;> simp only [eMul] <;> ring)
    simp_rw [hEq, eTr_merge]; congr 1; ext <;> simp only [eMul] <;> ring
  simp_rw [hStep, eTr_loop]

private lemma cubic_eval_m3 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 3))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 3) (boundaryLegs theta122Inc (maskToFinset4 3)) x =
      ∑ x0 : Fin 2, cubicF0 z x0 (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) *
        cubicF1 z x0 (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 3).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 3) = {0} := by decide
  let eW : Fin 2 ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 3).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 3)) :=
    { toFun := fun b _ => b, invFun := fun w => w ⟨0, by rw [hW]; decide⟩,
      left_inv := fun _ => rfl,
      right_inv := fun w => by
        funext ⟨l, hl⟩; have hl0 : l = 0 := Finset.mem_singleton.mp (hW ▸ hl); subst hl0; rfl }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro x0 _
  let eF : Fin 2 ≃ maskToFinset4 3 :=
    { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 0, _ => 0 | 1, _ => 1
        | 2, he => False.elim ((by decide : (2 : Fin 4) ∉ maskToFinset4 3) he)
        | 3, he => False.elim ((by decide : (3 : Fin 4) ∉ maskToFinset4 3) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 3 = {0, 1} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
  have h0n : (0 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 3) := by decide
  have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 3) := by decide
  have h2m : (2 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 3) := by decide
  have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 3) := by decide
  have h4m : (4 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 3) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h0n, h1m, h2m, h3m, h4m, ↓reduceDIte]

private lemma cubic_eval_m5 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 5))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 5) (boundaryLegs theta122Inc (maskToFinset4 5)) x =
      ∑ x1 : Fin 2, cubicF0 z (x ⟨0, by decide⟩) x1 (x ⟨2, by decide⟩) *
        cubicF2 z x1 (x ⟨3, by decide⟩) := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 5).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 5) = {1} := by decide
  let eW : Fin 2 ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 5).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 5)) :=
    { toFun := fun b _ => b, invFun := fun w => w ⟨1, by rw [hW]; decide⟩,
      left_inv := fun _ => rfl,
      right_inv := fun w => by
        funext ⟨l, hl⟩; have hl1 : l = 1 := Finset.mem_singleton.mp (hW ▸ hl); subst hl1; rfl }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro x1 _
  let eF : Fin 2 ≃ maskToFinset4 5 :=
    { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 0, _ => 0 | 2, _ => 1
        | 1, he => False.elim ((by decide : (1 : Fin 4) ∉ maskToFinset4 5) he)
        | 3, he => False.elim ((by decide : (3 : Fin 4) ∉ maskToFinset4 5) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 5 = {0, 2} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
  have h1n : (1 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 5) := by decide
  have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 5) := by decide
  have h2m : (2 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 5) := by decide
  have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 5) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h1n, h0m, h2m, h3m, ↓reduceDIte]

private lemma cubic_eval_m6 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 6))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 6) (boundaryLegs theta122Inc (maskToFinset4 6)) x =
      ∑ x3 : Fin 2, cubicF1 z (x ⟨0, by decide⟩) x3 (x ⟨4, by decide⟩) *
        cubicF2 z (x ⟨1, by decide⟩) x3 := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 6).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 6) = {3} := by decide
  let eW : Fin 2 ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 6).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 6)) :=
    { toFun := fun b _ => b, invFun := fun w => w ⟨3, by rw [hW]; decide⟩,
      left_inv := fun _ => rfl,
      right_inv := fun w => by
        funext ⟨l, hl⟩; have hl3 : l = 3 := Finset.mem_singleton.mp (hW ▸ hl); subst hl3; rfl }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro x3 _
  let eF : Fin 2 ≃ maskToFinset4 6 :=
    { toFun := fun i => match i with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 1, _ => 0 | 2, _ => 1
        | 0, he => False.elim ((by decide : (0 : Fin 4) ∉ maskToFinset4 6) he)
        | 3, he => False.elim ((by decide : (3 : Fin 4) ∉ maskToFinset4 6) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 6 = {1, 2} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
  have h3n : (3 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 6) := by decide
  have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 6) := by decide
  have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 6) := by decide
  have h4m : (4 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 6) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h3n, h0m, h1m, h4m, ↓reduceDIte]

private lemma cubic_eval_m7 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 7))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 7) (boundaryLegs theta122Inc (maskToFinset4 7)) x =
      ∑ x3 : Fin 2, ∑ x1 : Fin 2, ∑ x0 : Fin 2,
        cubicF0 z x0 x1 (x ⟨2, by decide⟩) * cubicF1 z x0 x3 (x ⟨4, by decide⟩) * cubicF2 z x1 x3 := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 7).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 7) = {0, 1, 3} := by decide
  let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 7).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 7)) :=
    { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
        | 0, _ => p.2.2 | 1, _ => p.2.1 | 3, _ => p.1
        | 2, hl => False.elim ((by decide : (2 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5))) (hW ▸ hl))
        | 4, hl => False.elim ((by decide : (4 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5))) (hW ▸ hl))
      invFun := fun w => (w ⟨3, by rw [hW]; decide⟩, w ⟨1, by rw [hW]; decide⟩, w ⟨0, by rw [hW]; decide⟩)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩; rw [hW] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x3 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x0 _
  let eF : Fin 3 ≃ maskToFinset4 7 :=
    { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 0, _ => 0 | 1, _ => 1 | 2, _ => 2
        | 3, he => False.elim ((by decide : (3 : Fin 4) ∉ maskToFinset4 7) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 7 = {0, 1, 2} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
  have h0n : (0 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 7) := by decide
  have h1n : (1 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 7) := by decide
  have h3n : (3 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 7) := by decide
  have h2m : (2 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 7) := by decide
  have h4m : (4 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 7) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h0n, h1n, h3n, h2m, h4m, ↓reduceDIte]

private lemma cubic_eval_m9 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 9))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 9) (boundaryLegs theta122Inc (maskToFinset4 9)) x =
      ∑ x2 : Fin 2, cubicF0 z (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) x2 *
        cubicF3 z x2 (x ⟨4, by decide⟩) := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 9).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 9) = {2} := by decide
  let eW : Fin 2 ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 9).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 9)) :=
    { toFun := fun b _ => b, invFun := fun w => w ⟨2, by rw [hW]; decide⟩,
      left_inv := fun _ => rfl,
      right_inv := fun w => by
        funext ⟨l, hl⟩; have hl2 : l = 2 := Finset.mem_singleton.mp (hW ▸ hl); subst hl2; rfl }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro x2 _
  let eF : Fin 2 ≃ maskToFinset4 9 :=
    { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨3, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 0, _ => 0 | 3, _ => 1
        | 1, he => False.elim ((by decide : (1 : Fin 4) ∉ maskToFinset4 9) he)
        | 2, he => False.elim ((by decide : (2 : Fin 4) ∉ maskToFinset4 9) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 9 = {0, 3} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
  have h2n : (2 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 9) := by decide
  have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 9) := by decide
  have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 9) := by decide
  have h4m : (4 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 9) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h2n, h0m, h1m, h4m, ↓reduceDIte]

private lemma cubic_eval_m10 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 10))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 10) (boundaryLegs theta122Inc (maskToFinset4 10)) x =
      ∑ x4 : Fin 2, cubicF1 z (x ⟨0, by decide⟩) (x ⟨3, by decide⟩) x4 *
        cubicF3 z (x ⟨2, by decide⟩) x4 := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 10).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 10) = {4} := by decide
  let eW : Fin 2 ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 10).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 10)) :=
    { toFun := fun b _ => b, invFun := fun w => w ⟨4, by rw [hW]; decide⟩,
      left_inv := fun _ => rfl,
      right_inv := fun w => by
        funext ⟨l, hl⟩; have hl4 : l = 4 := Finset.mem_singleton.mp (hW ▸ hl); subst hl4; rfl }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro x4 _
  let eF : Fin 2 ≃ maskToFinset4 10 :=
    { toFun := fun i => match i with | 0 => ⟨1, by decide⟩ | 1 => ⟨3, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 1, _ => 0 | 3, _ => 1
        | 0, he => False.elim ((by decide : (0 : Fin 4) ∉ maskToFinset4 10) he)
        | 2, he => False.elim ((by decide : (2 : Fin 4) ∉ maskToFinset4 10) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 10 = {1, 3} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
  have h4n : (4 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 10) := by decide
  have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 10) := by decide
  have h2m : (2 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 10) := by decide
  have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 10) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h4n, h0m, h2m, h3m, ↓reduceDIte]

private lemma cubic_eval_m11 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 11))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 11) (boundaryLegs theta122Inc (maskToFinset4 11)) x =
      ∑ x4 : Fin 2, ∑ x2 : Fin 2, ∑ x0 : Fin 2,
        cubicF0 z x0 (x ⟨1, by decide⟩) x2 * cubicF1 z x0 (x ⟨3, by decide⟩) x4 * cubicF3 z x2 x4 := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 11).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 11) = {0, 2, 4} := by decide
  let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 11).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 11)) :=
    { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
        | 0, _ => p.2.2 | 2, _ => p.2.1 | 4, _ => p.1
        | 1, hl => False.elim ((by decide : (1 : Fin 5) ∉ ({0, 2, 4} : Finset (Fin 5))) (hW ▸ hl))
        | 3, hl => False.elim ((by decide : (3 : Fin 5) ∉ ({0, 2, 4} : Finset (Fin 5))) (hW ▸ hl))
      invFun := fun w => (w ⟨4, by rw [hW]; decide⟩, w ⟨2, by rw [hW]; decide⟩, w ⟨0, by rw [hW]; decide⟩)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩; rw [hW] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x4 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x2 _
  apply Finset.sum_congr rfl; intro x0 _
  let eF : Fin 3 ≃ maskToFinset4 11 :=
    { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 0, _ => 0 | 1, _ => 1 | 3, _ => 2
        | 2, he => False.elim ((by decide : (2 : Fin 4) ∉ maskToFinset4 11) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 11 = {0, 1, 3} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
  have h0n : (0 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 11) := by decide
  have h2n : (2 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 11) := by decide
  have h4n : (4 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 11) := by decide
  have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 11) := by decide
  have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 11) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h0n, h2n, h4n, h1m, h3m, ↓reduceDIte]

private lemma cubic_eval_m13 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 13))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 13) (boundaryLegs theta122Inc (maskToFinset4 13)) x =
      ∑ x2 : Fin 2, ∑ x1 : Fin 2,
        cubicF0 z (x ⟨0, by decide⟩) x1 x2 * cubicF2 z x1 (x ⟨3, by decide⟩) * cubicF3 z x2 (x ⟨4, by decide⟩) := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 13).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 13) = {1, 2} := by decide
  let eW : (Fin 2 × Fin 2) ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 13).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 13)) :=
    { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
        | 1, _ => p.2 | 2, _ => p.1
        | 0, hl => False.elim ((by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))) (hW ▸ hl))
        | 3, hl => False.elim ((by decide : (3 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))) (hW ▸ hl))
        | 4, hl => False.elim ((by decide : (4 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))) (hW ▸ hl))
      invFun := fun w => (w ⟨2, by rw [hW]; decide⟩, w ⟨1, by rw [hW]; decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩; rw [hW] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x2 _
  apply Finset.sum_congr rfl; intro x1 _
  let eF : Fin 3 ≃ maskToFinset4 13 :=
    { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 0, _ => 0 | 2, _ => 1 | 3, _ => 2
        | 1, he => False.elim ((by decide : (1 : Fin 4) ∉ maskToFinset4 13) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 13 = {0, 2, 3} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
  have h1n : (1 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 13) := by decide
  have h2n : (2 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 13) := by decide
  have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 13) := by decide
  have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 13) := by decide
  have h4m : (4 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 13) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h1n, h2n, h0m, h3m, h4m, ↓reduceDIte]

private lemma cubic_eval_m14 {K : Type} [Field K] (z : Fin 4 → K × K)
    (x : LegAssign (fun _ : Fin 5 => Fin 2) (boundaryLegs theta122Inc (maskToFinset4 14))) :
    evalSubTNK theta122Inc (cubicSite z) (maskToFinset4 14) (boundaryLegs theta122Inc (maskToFinset4 14)) x =
      ∑ x4 : Fin 2, ∑ x3 : Fin 2,
        cubicF1 z (x ⟨0, by decide⟩) x3 x4 * cubicF2 z (x ⟨1, by decide⟩) x3 * cubicF3 z (x ⟨2, by decide⟩) x4 := by
  unfold evalSubTNK
  have hW : ((maskToFinset4 14).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 14) = {3, 4} := by decide
  let eW : (Fin 2 × Fin 2) ≃ LegAssign (fun _ : Fin 5 => Fin 2)
      (((maskToFinset4 14).biUnion theta122Inc) \ boundaryLegs theta122Inc (maskToFinset4 14)) :=
    { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
        | 3, _ => p.2 | 4, _ => p.1
        | 0, hl => False.elim ((by decide : (0 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) (hW ▸ hl))
        | 1, hl => False.elim ((by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) (hW ▸ hl))
        | 2, hl => False.elim ((by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) (hW ▸ hl))
      invFun := fun w => (w ⟨4, by rw [hW]; decide⟩, w ⟨3, by rw [hW]; decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩; rw [hW] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x4 _
  apply Finset.sum_congr rfl; intro x3 _
  let eF : Fin 3 ≃ maskToFinset4 14 :=
    { toFun := fun i => match i with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
      invFun := fun ⟨ev, he⟩ => match ev, he with
        | 1, _ => 0 | 2, _ => 1 | 3, _ => 2
        | 0, he => False.elim ((by decide : (0 : Fin 4) ∉ maskToFinset4 14) he)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by
        have hS : maskToFinset4 14 = {1, 2, 3} := by decide
        rw [hS] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
  have h3n : (3 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 14) := by decide
  have h4n : (4 : Fin 5) ∉ boundaryLegs theta122Inc (maskToFinset4 14) := by decide
  have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 14) := by decide
  have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 14) := by decide
  have h2m : (2 : Fin 5) ∈ boundaryLegs theta122Inc (maskToFinset4 14) := by decide
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, h3n, h4n, h0m, h1m, h2m, ↓reduceDIte]

private lemma cubic_eval_full {K : Type} [Field K] [CharZero K] (z : Fin 4 → K × K) :
    evalFullTNK theta122Inc (cubicSite z) ∅ emptyLegAssign =
      eTr (eMul (eMul (eMul (z 0) (z 1)) (z 2)) (z 3)) := by
  rw [← cubic_hFullSum z]
  unfold evalFullTNK evalSubTNK
  have hW : ((Finset.univ : Finset (Fin 4)).biUnion theta122Inc) \ ∅ = Finset.univ := by decide
  let eW : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
      LegAssign (fun _ : Fin 5 => Fin 2) (((Finset.univ : Finset (Fin 4)).biUnion theta122Inc) \ ∅) :=
    { toFun := fun p l => match l.val with
        | 0 => p.2.2.2.2 | 1 => p.2.2.2.1 | 3 => p.2.2.1 | 2 => p.2.1 | 4 => p.1
      invFun := fun w =>
        (w ⟨4, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨2, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨3, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨1, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨0, by rw [hW]; exact Finset.mem_univ _⟩)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x4 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x2 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x3 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x0 _
  let eF : Fin 4 ≃ (Finset.univ : Finset (Fin 4)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ _⟩, invFun := fun e => e.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_four]
  simp only [eF, eW, Equiv.coe_fn_mk, cubicSite, Finset.notMem_empty, ↓reduceDIte]

/-- Rational dim-2 cubic witness on `Θ(1,2,2)` separating ANY family with `∑_{e ∈ A} v_e ≡ 0 (mod 3)`
and `∑ v ≢ 0 (mod 3)` over ANY `CharZero` field `K` (both `ℝ` and `ℂ`!) with targets `2 ≠ -1`! -/
private lemma theta122_sep_cubic {K : Type} [Field K] [CharZero K]
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2)
    (hPremNot12 : ∀ p ∈ Prem, fin4Mask p.1 ≠ 12)
    (v0 v1 v2 v3 : ℕ) (hSumMod : (v0 + v1 + v2 + v3) % 3 ≠ 0)
    (hPremMod : ∀ p ∈ Prem, maskSumNat v0 v1 v2 v3 (fin4Mask p.1) % 3 = 0) :
    ¬ HyperTNEntailsDimK K theta122Inc Prem 2 := by
  intro hEnt
  let z1 : Fin 4 → K × K := fun _ => (1, 0)
  let v : Fin 4 → ℕ := fun e => match e with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  let z2 : Fin 4 → K × K := fun e => eZetaPow (v e)
  let T₁ := cubicSite z1
  let T₂ := cubicSite z2
  have hZetaEq1 : ∀ n : ℕ, n % 3 = 0 → eZetaPow (K := K) n = (1, 0) := by
    intro n hn; unfold eZetaPow; simp [hn]
  have hMaskNatEval : ∀ (m : ℕ) (b0 b1 b2 b3 : Bool),
      ((m &&& 1) == 1) = b0 → (((m >>> 1) &&& 1) == 1) = b1 →
      (((m >>> 2) &&& 1) == 1) = b2 → (((m >>> 3) &&& 1) == 1) = b3 →
      maskSumNat v0 v1 v2 v3 m =
        (if b0 then v0 else 0) + (if b1 then v1 else 0) +
        (if b2 then v2 else 0) + (if b3 then v3 else 0) := by
    intro m b0 b1 b2 b3 h0 h1 h2 h3; unfold maskSumNat; rw [h0, h1, h2, h3]
  have hPremEq : ∀ p ∈ Prem, evalSubTNK theta122Inc T₁ p.1 p.2 = evalSubTNK theta122Inc T₂ p.1 p.2 := by
    intro p hp
    have hO : p.2 = boundaryLegs theta122Inc p.1 :=
      (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPremBdry p hp)
    have hMod0 := hPremMod p hp
    have hNot12 := hPremNot12 p hp
    have hm16 := fin4Mask_lt16 p.1
    have hAeq : p.1 = maskToFinset4 (fin4Mask p.1) := (maskToFinset4_fin4Mask p.1).symm
    rcases p with ⟨A, O⟩; dsimp only at hO hMod0 hNot12 hm16 hAeq ⊢
    subst hO
    generalize hm : fin4Mask A = m at hm16 hMod0 hNot12 hAeq
    clear hm
    subst hAeq
    interval_cases m
    · funext x; unfold evalSubTNK; apply Finset.sum_congr rfl; intro _ _; rfl
    · rw [hMaskNatEval 1 true false false false rfl rfl rfl rfl] at hMod0
      have hz : z2 0 = z1 0 := hZetaEq1 v0 (by simpa using hMod0)
      funext x; unfold evalSubTNK; apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro ⟨e, he⟩ _
      have hS : maskToFinset4 1 = {0} := by decide
      have he0 : e = 0 := Finset.mem_singleton.mp (hS ▸ he)
      subst he0; simp [T₁, T₂, cubicSite, cubicF0, hz]
    · rw [hMaskNatEval 2 false true false false rfl rfl rfl rfl] at hMod0
      have hz : z2 1 = z1 1 := hZetaEq1 v1 (by simpa using hMod0)
      funext x; unfold evalSubTNK; apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro ⟨e, he⟩ _
      have hS : maskToFinset4 2 = {1} := by decide
      have he1 : e = 1 := Finset.mem_singleton.mp (hS ▸ he)
      subst he1; simp [T₁, T₂, cubicSite, cubicF1, hz]
    · rw [hMaskNatEval 3 true true false false rfl rfl rfl rfl] at hMod0
      have hz : eMul (z2 0) (z2 1) = eMul (z1 0) (z1 1) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left]
      funext x; rw [cubic_eval_m3 z1 x, cubic_eval_m3 z2 x, cubic_hPair01, cubic_hPair01, hz]
    · rw [hMaskNatEval 4 false false true false rfl rfl rfl rfl] at hMod0
      have hz : z2 2 = z1 2 := hZetaEq1 v2 (by simpa using hMod0)
      funext x; unfold evalSubTNK; apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro ⟨e, he⟩ _
      have hS : maskToFinset4 4 = {2} := by decide
      have he2 : e = 2 := Finset.mem_singleton.mp (hS ▸ he)
      subst he2; simp [T₁, T₂, cubicSite, cubicF2, hz]
    · rw [hMaskNatEval 5 true false true false rfl rfl rfl rfl] at hMod0
      have hz : eMul (z2 0) (z2 2) = eMul (z1 0) (z1 2) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left]
      funext x; rw [cubic_eval_m5 z1 x, cubic_eval_m5 z2 x, cubic_hPair02, cubic_hPair02, hz]
    · rw [hMaskNatEval 6 false true true false rfl rfl rfl rfl] at hMod0
      have hz : eMul (z2 1) (z2 2) = eMul (z1 1) (z1 2) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left]
      funext x; rw [cubic_eval_m6 z1 x, cubic_eval_m6 z2 x, cubic_hPair12, cubic_hPair12, hz]
    · rw [hMaskNatEval 7 true true true false rfl rfl rfl rfl] at hMod0
      have hz : eMul (eMul (z2 0) (z2 1)) (z2 2) = eMul (eMul (z1 0) (z1 1)) (z1 2) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left, eMul_one_left]
      funext x; rw [cubic_eval_m7 z1 x, cubic_eval_m7 z2 x, cubic_hTri012, cubic_hTri012, hz]
    · rw [hMaskNatEval 8 false false false true rfl rfl rfl rfl] at hMod0
      have hz : z2 3 = z1 3 := hZetaEq1 v3 (by simpa using hMod0)
      funext x; unfold evalSubTNK; apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro ⟨e, he⟩ _
      have hS : maskToFinset4 8 = {3} := by decide
      have he3 : e = 3 := Finset.mem_singleton.mp (hS ▸ he)
      subst he3; simp [T₁, T₂, cubicSite, cubicF3, hz]
    · rw [hMaskNatEval 9 true false false true rfl rfl rfl rfl] at hMod0
      have hz : eMul (z2 0) (z2 3) = eMul (z1 0) (z1 3) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left]
      funext x; rw [cubic_eval_m9 z1 x, cubic_eval_m9 z2 x, cubic_hPair03, cubic_hPair03, hz]
    · rw [hMaskNatEval 10 false true false true rfl rfl rfl rfl] at hMod0
      have hz : eMul (z2 1) (z2 3) = eMul (z1 1) (z1 3) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left]
      funext x; rw [cubic_eval_m10 z1 x, cubic_eval_m10 z2 x, cubic_hPair13, cubic_hPair13, hz]
    · rw [hMaskNatEval 11 true true false true rfl rfl rfl rfl] at hMod0
      have hz : eMul (eMul (z2 0) (z2 1)) (z2 3) = eMul (eMul (z1 0) (z1 1)) (z1 3) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left, eMul_one_left]
      funext x; rw [cubic_eval_m11 z1 x, cubic_eval_m11 z2 x, cubic_hTri013, cubic_hTri013, hz]
    · exact absurd rfl hNot12
    · rw [hMaskNatEval 13 true false true true rfl rfl rfl rfl] at hMod0
      have hz : eMul (eMul (z2 0) (z2 2)) (z2 3) = eMul (eMul (z1 0) (z1 2)) (z1 3) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left, eMul_one_left]
      funext x; rw [cubic_eval_m13 z1 x, cubic_eval_m13 z2 x, cubic_hTri023, cubic_hTri023, hz]
    · rw [hMaskNatEval 14 false true true true rfl rfl rfl rfl] at hMod0
      have hz : eMul (eMul (z2 1) (z2 2)) (z2 3) = eMul (eMul (z1 1) (z1 2)) (z1 3) := by
        dsimp only [z1, z2]; rw [eZetaPow_add, eZetaPow_add, hZetaEq1 _ (by simpa using hMod0), eMul_one_left, eMul_one_left]
      funext x; rw [cubic_eval_m14 z1 x, cubic_eval_m14 z2 x, cubic_hTri123, cubic_hTri123, hz]
    · rw [hMaskNatEval 15 true true true true rfl rfl rfl rfl] at hMod0
      exfalso; exact hSumMod (by simpa using hMod0)
  have hFull := congrFun (hEnt (fun _ => Fin 2) (fun _ => by simp) T₁ T₂ hPremEq) emptyLegAssign
  rw [cubic_eval_full z1, cubic_eval_full z2] at hFull
  have hL : eTr (eMul (eMul (eMul (z1 0) (z1 1)) (z1 2)) (z1 3)) = (2 : K) := by
    simp [z1, eMul, eTr]
  have hR : eTr (eMul (eMul (eMul (z2 0) (z2 1)) (z2 2)) (z2 3)) = (-1 : K) := by
    dsimp only [z2]
    rw [eZetaPow_add, eZetaPow_add, eZetaPow_add]
    unfold eZetaPow
    have hlt : (v0 + v1 + v2 + v3) % 3 < 3 := Nat.mod_lt _ (by omega)
    generalize hr : (v0 + v1 + v2 + v3) % 3 = r at hlt hSumMod ⊢
    clear hr
    interval_cases r
    · exact absurd rfl hSumMod
    · simp [eTr]
    · simp [eTr]; ring
  rw [hL, hR] at hFull
  have h30 : (3 : K) = 0 := by
    calc (3 : K) = 2 - (-1) := by ring
      _ = 2 - 2 := by rw [← hFull]
      _ = 0 := sub_self 2
  exact (by norm_num : (3 : K) ≠ 0) h30

/-! #### Rational Dim-2 Diagonal Witness for the 6 Triangle Families -/

/-- Domain for the `d = 3` triangle witness: `Fin 2` on triangle edges `{0, 1, 3}`, `PUnit` on `{2, 4}`. -/
private abbrev triDom3 : Fin 5 → Type
  | 0 => Fin 2 | 1 => Fin 2 | 2 => PUnit | 3 => Fin 2 | 4 => PUnit

private instance instFintypeTriDom3 : ∀ l, Fintype (triDom3 l)
  | 0 => (inferInstance : Fintype (Fin 2))
  | 1 => (inferInstance : Fintype (Fin 2))
  | 2 => (inferInstance : Fintype PUnit)
  | 3 => (inferInstance : Fintype (Fin 2))
  | 4 => (inferInstance : Fintype PUnit)

private instance instDecidableEqTriDom3 : ∀ l, DecidableEq (triDom3 l)
  | 0 => (inferInstance : DecidableEq (Fin 2))
  | 1 => (inferInstance : DecidableEq (Fin 2))
  | 2 => (inferInstance : DecidableEq PUnit)
  | 3 => (inferInstance : DecidableEq (Fin 2))
  | 4 => (inferInstance : DecidableEq PUnit)

/-- Diagonal triangle tensor on `triDom3`: each vertex in `{0, 1, 2}` acts diagonally on its two
triangle edges with diagonal `w v : Fin 2 → K`, and vertex `3` is scalar `wd : K`. -/
private def triTensor3 {K : Type} [Field K] (w : Fin 3 → Fin 2 → K) (wd : K) :
    ∀ e : Fin 4, HNTensorK K triDom3 (theta122Inc e)
  | 0, x => if x ⟨0, by decide⟩ = x ⟨1, by decide⟩ then w 0 (x ⟨0, by decide⟩) else 0
  | 1, x => if x ⟨0, by decide⟩ = x ⟨3, by decide⟩ then w 1 (x ⟨0, by decide⟩) else 0
  | 2, x => if x ⟨1, by decide⟩ = x ⟨3, by decide⟩ then w 2 (x ⟨1, by decide⟩) else 0
  | 3, _ => wd

/-- Helper: general diagonal evaluation on `triDom3` for the 6 scopes `{0,1}, {0,2}, {1,2}, {0,1,2},
{0,1,3}, {0,2,3}, {1,2,3}` and `Finset.univ`. -/
private lemma triTensor3_eval_all {K : Type} [Field K] (w : Fin 3 → Fin 2 → K) (wd : K) :
    (∀ x, evalSubTNK theta122Inc (triTensor3 w wd) {0, 1} (boundaryLegs theta122Inc {0, 1}) x =
      if x ⟨1, by decide⟩ = x ⟨3, by decide⟩ then w 0 (x ⟨1, by decide⟩) * w 1 (x ⟨1, by decide⟩) else 0) ∧
    (∀ x, evalSubTNK theta122Inc (triTensor3 w wd) {0, 2} (boundaryLegs theta122Inc {0, 2}) x =
      if x ⟨0, by decide⟩ = x ⟨3, by decide⟩ then w 0 (x ⟨0, by decide⟩) * w 2 (x ⟨0, by decide⟩) else 0) ∧
    (∀ x, evalSubTNK theta122Inc (triTensor3 w wd) {1, 2} (boundaryLegs theta122Inc {1, 2}) x =
      if x ⟨0, by decide⟩ = x ⟨1, by decide⟩ then w 1 (x ⟨0, by decide⟩) * w 2 (x ⟨0, by decide⟩) else 0) ∧
    (∀ x, evalSubTNK theta122Inc (triTensor3 w wd) {0, 1, 2} (boundaryLegs theta122Inc {0, 1, 2}) x =
      w 0 0 * w 1 0 * w 2 0 + w 0 1 * w 1 1 * w 2 1) ∧
    (∀ x, evalSubTNK theta122Inc (triTensor3 w wd) {0, 1, 3} (boundaryLegs theta122Inc {0, 1, 3}) x =
      if x ⟨1, by decide⟩ = x ⟨3, by decide⟩ then w 0 (x ⟨1, by decide⟩) * w 1 (x ⟨1, by decide⟩) * wd else 0) ∧
    (∀ x, evalSubTNK theta122Inc (triTensor3 w wd) {0, 2, 3} (boundaryLegs theta122Inc {0, 2, 3}) x =
      if x ⟨0, by decide⟩ = x ⟨3, by decide⟩ then w 0 (x ⟨0, by decide⟩) * w 2 (x ⟨0, by decide⟩) * wd else 0) ∧
    (∀ x, evalSubTNK theta122Inc (triTensor3 w wd) {1, 2, 3} (boundaryLegs theta122Inc {1, 2, 3}) x =
      if x ⟨0, by decide⟩ = x ⟨1, by decide⟩ then w 1 (x ⟨0, by decide⟩) * w 2 (x ⟨0, by decide⟩) * wd else 0) ∧
    (evalFullTNK theta122Inc (triTensor3 w wd) ∅ emptyLegAssign =
      (w 0 0 * w 1 0 * w 2 0 + w 0 1 * w 1 1 * w 2 1) * wd) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `{0, 1}`: internal leg `{0}`
    intro x; unfold evalSubTNK
    have hW : (({0, 1} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 1} = {0} := by decide
    let eW : Fin 2 ≃ LegAssign triDom3 ((({0, 1} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 1}) :=
      { toFun := fun b ⟨lv, hl⟩ => match lv, hl with
          | 0, _ => b
          | 1, hl => False.elim ((by decide : (1 : Fin 5) ∉ ({0} : Finset (Fin 5))) (hW ▸ hl))
          | 2, hl => False.elim ((by decide : (2 : Fin 5) ∉ ({0} : Finset (Fin 5))) (hW ▸ hl))
          | 3, hl => False.elim ((by decide : (3 : Fin 5) ∉ ({0} : Finset (Fin 5))) (hW ▸ hl))
          | 4, hl => False.elim ((by decide : (4 : Fin 5) ∉ ({0} : Finset (Fin 5))) (hW ▸ hl))
        invFun := fun f => f ⟨0, by rw [hW]; decide⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by
          funext ⟨l, hl⟩; rw [hW] at hl
          have : l = 0 := Finset.mem_singleton.mp hl; subst this; rfl }
    rw [← Equiv.sum_comp eW, Fin.sum_univ_two]
    let eF : Fin 2 ≃ ({0, 1} : Finset (Fin 4)) :=
      { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩
        invFun := fun ⟨ev, he⟩ => match ev, he with
          | 0, _ => 0 | 1, _ => 1
          | 2, he => False.elim ((by decide : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) he)
          | 3, he => False.elim ((by decide : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) he)
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨e, he⟩ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> rfl }
    simp_rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
    have h0n : (0 : Fin 5) ∉ boundaryLegs theta122Inc {0, 1} := by decide
    have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc {0, 1} := by decide
    have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc {0, 1} := by decide
    simp only [eF, eW, Equiv.coe_fn_mk, triTensor3, h0n, h1m, h3m, ↓reduceDIte]
    generalize (x ⟨1, h1m⟩ : Fin 2) = b1; generalize (x ⟨3, h3m⟩ : Fin 2) = b3
    fin_cases b1 <;> fin_cases b3 <;> simp
  · -- `{0, 2}`: internal leg `{1}`
    intro x; unfold evalSubTNK
    have hW : (({0, 2} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 2} = {1} := by decide
    let eW : Fin 2 ≃ LegAssign triDom3 ((({0, 2} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 2}) :=
      { toFun := fun b ⟨lv, hl⟩ => match lv, hl with
          | 1, _ => b
          | 0, hl => False.elim ((by decide : (0 : Fin 5) ∉ ({1} : Finset (Fin 5))) (hW ▸ hl))
          | 2, hl => False.elim ((by decide : (2 : Fin 5) ∉ ({1} : Finset (Fin 5))) (hW ▸ hl))
          | 3, hl => False.elim ((by decide : (3 : Fin 5) ∉ ({1} : Finset (Fin 5))) (hW ▸ hl))
          | 4, hl => False.elim ((by decide : (4 : Fin 5) ∉ ({1} : Finset (Fin 5))) (hW ▸ hl))
        invFun := fun f => f ⟨1, by rw [hW]; decide⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by
          funext ⟨l, hl⟩; rw [hW] at hl
          have : l = 1 := Finset.mem_singleton.mp hl; subst this; rfl }
    rw [← Equiv.sum_comp eW, Fin.sum_univ_two]
    let eF : Fin 2 ≃ ({0, 2} : Finset (Fin 4)) :=
      { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩
        invFun := fun ⟨ev, he⟩ => match ev, he with
          | 0, _ => 0 | 2, _ => 1
          | 1, he => False.elim ((by decide : (1 : Fin 4) ∉ ({0, 2} : Finset (Fin 4))) he)
          | 3, he => False.elim ((by decide : (3 : Fin 4) ∉ ({0, 2} : Finset (Fin 4))) he)
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨e, he⟩ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> rfl }
    simp_rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
    have h1n : (1 : Fin 5) ∉ boundaryLegs theta122Inc {0, 2} := by decide
    have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc {0, 2} := by decide
    have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc {0, 2} := by decide
    simp only [eF, eW, Equiv.coe_fn_mk, triTensor3, h1n, h0m, h3m, ↓reduceDIte]
    generalize (x ⟨0, h0m⟩ : Fin 2) = b0; generalize (x ⟨3, h3m⟩ : Fin 2) = b3
    fin_cases b0 <;> fin_cases b3 <;> simp
  · -- `{1, 2}`: internal leg `{3}`
    intro x; unfold evalSubTNK
    have hW : (({1, 2} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {1, 2} = {3} := by decide
    let eW : Fin 2 ≃ LegAssign triDom3 ((({1, 2} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {1, 2}) :=
      { toFun := fun b ⟨lv, hl⟩ => match lv, hl with
          | 3, _ => b
          | 0, hl => False.elim ((by decide : (0 : Fin 5) ∉ ({3} : Finset (Fin 5))) (hW ▸ hl))
          | 1, hl => False.elim ((by decide : (1 : Fin 5) ∉ ({3} : Finset (Fin 5))) (hW ▸ hl))
          | 2, hl => False.elim ((by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))) (hW ▸ hl))
          | 4, hl => False.elim ((by decide : (4 : Fin 5) ∉ ({3} : Finset (Fin 5))) (hW ▸ hl))
        invFun := fun f => f ⟨3, by rw [hW]; decide⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by
          funext ⟨l, hl⟩; rw [hW] at hl
          have : l = 3 := Finset.mem_singleton.mp hl; subst this; rfl }
    rw [← Equiv.sum_comp eW, Fin.sum_univ_two]
    let eF : Fin 2 ≃ ({1, 2} : Finset (Fin 4)) :=
      { toFun := fun i => match i with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩
        invFun := fun ⟨ev, he⟩ => match ev, he with
          | 1, _ => 0 | 2, _ => 1
          | 0, he => False.elim ((by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))) he)
          | 3, he => False.elim ((by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))) he)
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨e, he⟩ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> rfl }
    simp_rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
    have h3n : (3 : Fin 5) ∉ boundaryLegs theta122Inc {1, 2} := by decide
    have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc {1, 2} := by decide
    have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc {1, 2} := by decide
    simp only [eF, eW, Equiv.coe_fn_mk, triTensor3, h3n, h0m, h1m, ↓reduceDIte]
    generalize (x ⟨0, h0m⟩ : Fin 2) = b0; generalize (x ⟨1, h1m⟩ : Fin 2) = b1
    fin_cases b0 <;> fin_cases b1 <;> simp
  · -- `{0, 1, 2}`: internal legs `{0, 1, 3}`
    intro x; unfold evalSubTNK
    have hW : (({0, 1, 2} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 1, 2} = {0, 1, 3} := by decide
    let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign triDom3 ((({0, 1, 2} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 1, 2}) :=
      { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
          | 0, _ => p.1 | 1, _ => p.2.1 | 3, _ => p.2.2
          | 2, hl => False.elim ((by decide : (2 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5))) (hW ▸ hl))
          | 4, hl => False.elim ((by decide : (4 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5))) (hW ▸ hl))
        invFun := fun f => (f ⟨0, by rw [hW]; decide⟩, f ⟨1, by rw [hW]; decide⟩, f ⟨3, by rw [hW]; decide⟩)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun f => by
          funext ⟨l, hl⟩; rw [hW] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl <;> rfl }
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    let eF : Fin 3 ≃ ({0, 1, 2} : Finset (Fin 4)) :=
      { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
        invFun := fun ⟨ev, he⟩ => match ev, he with
          | 0, _ => 0 | 1, _ => 1 | 2, _ => 2
          | 3, he => False.elim ((by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))) he)
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨e, he⟩ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> rfl }
    have h0n : (0 : Fin 5) ∉ boundaryLegs theta122Inc {0, 1, 2} := by decide
    have h1n : (1 : Fin 5) ∉ boundaryLegs theta122Inc {0, 1, 2} := by decide
    have h3n : (3 : Fin 5) ∉ boundaryLegs theta122Inc {0, 1, 2} := by decide
    simp_rw [Fintype.sum_prod_type, ← Equiv.prod_comp eF, Fin.prod_univ_three, Fin.sum_univ_two]
    simp [eF, eW, triTensor3, h0n, h1n, h3n]
  · -- `{0, 1, 3}`: internal legs `{0, 2, 4}` (`2, 4` are `PUnit`)
    intro x; unfold evalSubTNK
    have hW : (({0, 1, 3} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 1, 3} = {0, 2, 4} := by decide
    let eW : Fin 2 ≃ LegAssign triDom3 ((({0, 1, 3} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 1, 3}) :=
      { toFun := fun b ⟨lv, hl⟩ => match lv, hl with
          | 0, _ => b | 2, _ => PUnit.unit | 4, _ => PUnit.unit
          | 1, hl => False.elim ((by decide : (1 : Fin 5) ∉ ({0, 2, 4} : Finset (Fin 5))) (hW ▸ hl))
          | 3, hl => False.elim ((by decide : (3 : Fin 5) ∉ ({0, 2, 4} : Finset (Fin 5))) (hW ▸ hl))
        invFun := fun f => f ⟨0, by rw [hW]; decide⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by
          funext ⟨l, hl⟩; rw [hW] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl <;> rfl }
    rw [← Equiv.sum_comp eW, Fin.sum_univ_two]
    let eF : Fin 3 ≃ ({0, 1, 3} : Finset (Fin 4)) :=
      { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩
        invFun := fun ⟨ev, he⟩ => match ev, he with
          | 0, _ => 0 | 1, _ => 1 | 3, _ => 2
          | 2, he => False.elim ((by decide : (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4))) he)
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨e, he⟩ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> rfl }
    simp_rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
    have h0n : (0 : Fin 5) ∉ boundaryLegs theta122Inc {0, 1, 3} := by decide
    have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc {0, 1, 3} := by decide
    have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc {0, 1, 3} := by decide
    simp only [eF, eW, Equiv.coe_fn_mk, triTensor3, h0n, h1m, h3m, ↓reduceDIte]
    generalize (x ⟨1, h1m⟩ : Fin 2) = b1; generalize (x ⟨3, h3m⟩ : Fin 2) = b3
    fin_cases b1 <;> fin_cases b3 <;> simp
  · -- `{0, 2, 3}`: internal legs `{1, 2}` (`2` is `PUnit`)
    intro x; unfold evalSubTNK
    have hW : (({0, 2, 3} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 2, 3} = {1, 2} := by decide
    let eW : Fin 2 ≃ LegAssign triDom3 ((({0, 2, 3} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {0, 2, 3}) :=
      { toFun := fun b ⟨lv, hl⟩ => match lv, hl with
          | 1, _ => b | 2, _ => PUnit.unit
          | 0, hl => False.elim ((by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))) (hW ▸ hl))
          | 3, hl => False.elim ((by decide : (3 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))) (hW ▸ hl))
          | 4, hl => False.elim ((by decide : (4 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))) (hW ▸ hl))
        invFun := fun f => f ⟨1, by rw [hW]; decide⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by
          funext ⟨l, hl⟩; rw [hW] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl <;> rfl }
    rw [← Equiv.sum_comp eW, Fin.sum_univ_two]
    let eF : Fin 3 ≃ ({0, 2, 3} : Finset (Fin 4)) :=
      { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
        invFun := fun ⟨ev, he⟩ => match ev, he with
          | 0, _ => 0 | 2, _ => 1 | 3, _ => 2
          | 1, he => False.elim ((by decide : (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4))) he)
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨e, he⟩ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> rfl }
    simp_rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
    have h1n : (1 : Fin 5) ∉ boundaryLegs theta122Inc {0, 2, 3} := by decide
    have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc {0, 2, 3} := by decide
    have h3m : (3 : Fin 5) ∈ boundaryLegs theta122Inc {0, 2, 3} := by decide
    simp only [eF, eW, Equiv.coe_fn_mk, triTensor3, h1n, h0m, h3m, ↓reduceDIte]
    generalize (x ⟨0, h0m⟩ : Fin 2) = b0; generalize (x ⟨3, h3m⟩ : Fin 2) = b3
    fin_cases b0 <;> fin_cases b3 <;> simp
  · -- `{1, 2, 3}`: internal legs `{3, 4}` (`4` is `PUnit`)
    intro x; unfold evalSubTNK
    have hW : (({1, 2, 3} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {1, 2, 3} = {3, 4} := by decide
    let eW : Fin 2 ≃ LegAssign triDom3 ((({1, 2, 3} : Finset (Fin 4)).biUnion theta122Inc) \ boundaryLegs theta122Inc {1, 2, 3}) :=
      { toFun := fun b ⟨lv, hl⟩ => match lv, hl with
          | 3, _ => b | 4, _ => PUnit.unit
          | 0, hl => False.elim ((by decide : (0 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) (hW ▸ hl))
          | 1, hl => False.elim ((by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) (hW ▸ hl))
          | 2, hl => False.elim ((by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) (hW ▸ hl))
        invFun := fun f => f ⟨3, by rw [hW]; decide⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by
          funext ⟨l, hl⟩; rw [hW] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl <;> rfl }
    rw [← Equiv.sum_comp eW, Fin.sum_univ_two]
    let eF : Fin 3 ≃ ({1, 2, 3} : Finset (Fin 4)) :=
      { toFun := fun i => match i with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
        invFun := fun ⟨ev, he⟩ => match ev, he with
          | 1, _ => 0 | 2, _ => 1 | 3, _ => 2
          | 0, he => False.elim ((by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) he)
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨e, he⟩ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> rfl }
    simp_rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
    have h3n : (3 : Fin 5) ∉ boundaryLegs theta122Inc {1, 2, 3} := by decide
    have h0m : (0 : Fin 5) ∈ boundaryLegs theta122Inc {1, 2, 3} := by decide
    have h1m : (1 : Fin 5) ∈ boundaryLegs theta122Inc {1, 2, 3} := by decide
    simp only [eF, eW, Equiv.coe_fn_mk, triTensor3, h3n, h0m, h1m, ↓reduceDIte]
    generalize (x ⟨0, h0m⟩ : Fin 2) = b0; generalize (x ⟨1, h1m⟩ : Fin 2) = b1
    fin_cases b0 <;> fin_cases b1 <;> simp
  · -- Full contraction `Finset.univ`
    unfold evalFullTNK evalSubTNK
    have hW : ((Finset.univ : Finset (Fin 4)).biUnion theta122Inc) \ ∅ = Finset.univ := by decide
    let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign triDom3 (((Finset.univ : Finset (Fin 4)).biUnion theta122Inc) \ ∅) :=
      { toFun := fun p ⟨lv, _⟩ => match lv with
          | 0 => p.1 | 1 => p.2.1 | 2 => PUnit.unit | 3 => p.2.2 | 4 => PUnit.unit
        invFun := fun f => (f ⟨0, by rw [hW]; exact Finset.mem_univ _⟩,
          f ⟨1, by rw [hW]; exact Finset.mem_univ _⟩,
          f ⟨3, by rw [hW]; exact Finset.mem_univ _⟩)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun f => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    let eF : Fin 4 ≃ (Finset.univ : Finset (Fin 4)) :=
      { toFun := fun i => ⟨i, Finset.mem_univ _⟩, invFun := fun e => e.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    simp_rw [Fintype.sum_prod_type, ← Equiv.prod_comp eF, Fin.prod_univ_four, Fin.sum_univ_two]
    simp [eF, eW, triTensor3, Finset.notMem_empty]; ring

/-- Automorphism of `Θ(1,2,2)` swapping midpoints `2 ↔ 3` (and edges `1 ↔ 2, 3 ↔ 4`). -/
private def swap23V : Equiv.Perm (Fin 4) :=
  { toFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
    invFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
    left_inv := fun v => by fin_cases v <;> rfl
    right_inv := fun v => by fin_cases v <;> rfl }

private def swap23L : Equiv.Perm (Fin 5) :=
  { toFun := fun l => match l with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3
    invFun := fun l => match l with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3
    left_inv := fun l => by fin_cases l <;> rfl
    right_inv := fun l => by fin_cases l <;> rfl }

private lemma swap23_inc (v : Fin 4) (l : Fin 5) :
    swap23L l ∈ theta122Inc (swap23V v) ↔ l ∈ theta122Inc v := by
  fin_cases v <;> fin_cases l <;> decide

/-- Transporting `¬ HyperTNEntailsDimK` across the `2 ↔ 3` automorphism of `Θ(1,2,2)`. -/
private lemma theta122_sep_swap23 {K : Type} [Field K] {d : ℕ}
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hSep : ¬ HyperTNEntailsDimK K theta122Inc
      (Prem.image (fun p => (p.1.image swap23V, p.2.image swap23L))) d) :
    ¬ HyperTNEntailsDimK K theta122Inc Prem d := by
  intro hEnt; apply hSep
  intro Dom _ _ hCard T₁ T₂ hPrem'
  let Dom' : Fin 5 → Type := fun l => Dom (swap23L l)
  have hCard' : ∀ l, Fintype.card (Dom' l) ≤ d := fun l => hCard (swap23L l)
  let pullT (T : ∀ e : Fin 4, HNTensorK K Dom (theta122Inc e)) :
      ∀ e : Fin 4, HNTensorK K Dom' (theta122Inc e) :=
    fun e x => T (swap23V e) (fun l =>
      let l' := swap23L.symm l.val
      have hl' : l' ∈ theta122Inc e := (swap23_inc e l').mp (by simp [l'])
      have hEq : swap23L l' = l.val := swap23L.apply_symm_apply l.val
      hEq ▸ x ⟨l', hl'⟩)
  have hPullSub : ∀ (T : ∀ e : Fin 4, HNTensorK K Dom (theta122Inc e))
      (A : Finset (Fin 4)) (O : Finset (Fin 5)) (x : LegAssign Dom' O),
      evalSubTNK theta122Inc (pullT T) A O x =
        evalSubTNK theta122Inc T (A.image swap23V) (O.image swap23L)
          (fun l =>
            have hEq : swap23L (swap23L.symm l.val) = l.val := swap23L.apply_symm_apply l.val
            have hm : swap23L.symm l.val ∈ O := by
              rcases Finset.mem_image.mp l.2 with ⟨l0, hl0, hl0eq⟩
              have : swap23L.symm l.val = l0 := by rw [← hl0eq, swap23L.symm_apply_apply]
              exact this ▸ hl0
            hEq ▸ x ⟨swap23L.symm l.val, hm⟩) := by
    intro T A O x
    let W1 := A.biUnion theta122Inc \ O
    let W2 := (A.image swap23V).biUnion theta122Inc \ (O.image swap23L)
    have hWmem : ∀ l : Fin 5, swap23L l ∈ W2 ↔ l ∈ W1 := by
      intro l
      simp only [W1, W2, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, ⟨e, he, rfl⟩, hle⟩, hnO⟩
        exact ⟨⟨e, he, (swap23_inc e l).mp hle⟩, fun h => hnO ⟨l, h, rfl⟩⟩
      · rintro ⟨⟨e, he, hle⟩, hnO⟩
        refine ⟨⟨swap23V e, ⟨e, he, rfl⟩, (swap23_inc e l).mpr hle⟩, ?_⟩
        rintro ⟨l', hl', hEq⟩; exact hnO (swap23L.injective hEq ▸ hl')
    let eW : LegAssign Dom' W1 ≃ LegAssign Dom W2 :=
      { toFun := fun w l =>
          have hEq : swap23L (swap23L.symm l.val) = l.val := swap23L.apply_symm_apply l.val
          have hm : swap23L.symm l.val ∈ W1 := (hWmem _).mp (by simp)
          hEq ▸ w ⟨swap23L.symm l.val, hm⟩
        invFun := fun w l => w ⟨swap23L l.val, (hWmem l.val).mpr l.2⟩
        left_inv := fun w => by
          funext l
          have hEq0 : swap23L.symm (swap23L l.val) = l.val := swap23L.symm_apply_apply l.val
          have hCast : ∀ {x' : Fin 5} (heq : x' = l.val) (hx' : x' ∈ W1)
              (hEq : swap23L x' = swap23L l.val),
              (hEq ▸ (w ⟨x', hx'⟩ : Dom (swap23L x')) : Dom (swap23L l.val)) = w l := by
            rintro x' rfl hx' _; rfl
          exact hCast hEq0 _ _
        right_inv := fun w => by
          funext l
          have hEq : swap23L (swap23L.symm l.val) = l.val := swap23L.apply_symm_apply l.val
          have hCast : ∀ {x' : Fin 5} (heq : x' = l.val) (hx' : x' ∈ W2),
              heq ▸ w ⟨x', hx'⟩ = w l := by
            rintro x' rfl hx'; rfl
          exact hCast hEq _ }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW.symm]
    apply Finset.sum_congr rfl; intro w _
    refine Finset.prod_bij (fun e _ => ⟨swap23V e.val, Finset.mem_image.mpr ⟨e.val, e.2, rfl⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (swap23V.injective (Subtype.mk.inj h)))
      (fun e _ => by
        rcases Finset.mem_image.mp e.2 with ⟨e0, he0, he0eq⟩
        exact ⟨⟨e0, he0⟩, Finset.mem_univ _, Subtype.ext he0eq⟩)
      (fun e _ => by
        dsimp only [pullT]
        apply congrArg (T (swap23V e.val)); funext l
        by_cases hl : l.val ∈ O.image swap23L
        · have hl' : swap23L.symm l.val ∈ O := by
            rcases Finset.mem_image.mp hl with ⟨l0, hl0, hEq⟩
            have : swap23L.symm l.val = l0 := by rw [← hEq, swap23L.symm_apply_apply]
            exact this ▸ hl0
          simp only [hl, hl', ↓reduceDIte]
        · have hl' : swap23L.symm l.val ∉ O := fun h => hl (Finset.mem_image.mpr ⟨_, h, swap23L.apply_symm_apply l.val⟩)
          simp only [hl, hl', ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
          have hEq : swap23L (swap23L.symm l.val) = l.val := swap23L.apply_symm_apply l.val
          have hCast : ∀ {x' : Fin 5} (heq : x' = l.val) (hx' : x' ∈ W2) (hl2 : l.val ∈ W2),
              heq ▸ w ⟨x', hx'⟩ = w ⟨l.val, hl2⟩ := by
            rintro x' rfl hx' hl2; rfl
          exact hCast hEq _ _)
  have hP : ∀ p ∈ Prem, evalSubTNK theta122Inc (pullT T₁) p.1 p.2 = evalSubTNK theta122Inc (pullT T₂) p.1 p.2 := by
    intro p hp; funext x
    rw [hPullSub T₁, hPullSub T₂, hPrem' _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
  have hFull := congrFun (hEnt Dom' hCard' (pullT T₁) (pullT T₂) hP) emptyLegAssign
  unfold evalFullTNK at hFull
  rw [hPullSub T₁, hPullSub T₂] at hFull
  have hU : (Finset.univ : Finset (Fin 4)).image swap23V = Finset.univ := by decide
  have hE : (∅ : Finset (Fin 5)).image swap23L = ∅ := Finset.image_empty _
  have hSubEq : ∀ (T : ∀ e : Fin 4, HNTensorK K Dom (theta122Inc e))
      (O : Finset (Fin 5)) (_ : O = ∅) (f : LegAssign Dom O),
      evalSubTNK theta122Inc T ((Finset.univ : Finset (Fin 4)).image swap23V) O f =
        evalFullTNK theta122Inc T ∅ emptyLegAssign := by
    rintro T O rfl f
    unfold evalFullTNK; rw [hU]
    exact congrArg (evalSubTNK theta122Inc T Finset.univ ∅) (legAssign_empty_eq f)
  rw [hSubEq T₁ _ hE _, hSubEq T₂ _ hE _] at hFull
  funext x; rw [legAssign_empty_eq x]; exact hFull

/-- Triangle witness (`d = 2`) for ANY triangle role `(a, b, c, d)` with `d ∈ {2, 3}` over ANY
`CharZero` field `K` (both `ℝ` and `ℂ`!) with targets `2 ≠ 8`! -/
private lemma theta122_sep_triangle {K : Type} [Field K] [CharZero K]
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hd23 : d = 2 ∨ d = 3)
    (hPremSub : ∀ p ∈ Prem,
      p.1 = ({a, b} : Finset (Fin 4)) ∨ p.1 = ({a, c} : Finset (Fin 4)) ∨
      p.1 = ({a, b, c} : Finset (Fin 4)) ∨ p.1 = ({b, c, d} : Finset (Fin 4))) :
    ¬ HyperTNEntailsDimK K theta122Inc Prem 2 := by
  -- First prove the `d = 3` core lemma for any permutation `(a', b', c')` of `{0, 1, 2}`!
  have hCore3 : ∀ (P : Finset (Finset (Fin 4) × Finset (Fin 5)))
      (_ : ∀ p ∈ P, IsExactBoundary theta122Inc p.1 p.2)
      (a' b' c' : Fin 4) (_ : a' ≠ b') (_ : a' ≠ c') (_ : b' ≠ c')
      (_ : a' ≠ 3) (_ : b' ≠ 3) (_ : c' ≠ 3)
      (_ : ∀ p ∈ P, p.1 = {a', b'} ∨ p.1 = {a', c'} ∨ p.1 = {a', b', c'} ∨ p.1 = {b', c', 3}),
      ¬ HyperTNEntailsDimK K theta122Inc P 2 := by
    intro P hPB a' b' c' hab' hac' hbc' ha3 hb3 hc3 hPSub hEnt
    let valA0 : Fin 2 → K := fun _ => 1
    let valB0 : Fin 2 → K := fun i => if i = 0 then 3 else -1
    let valC0 : Fin 2 → K := fun _ => 1
    let valA1 : Fin 2 → K := fun i => if i = 0 then 2 else -2
    let valB1 : Fin 2 → K := fun i => if i = 0 then 3 / 2 else 1 / 2
    let valC1 : Fin 2 → K := fun i => if i = 0 then 1 / 2 else -1 / 2
    let w0 (v : Fin 3) : Fin 2 → K :=
      if (v.val : ℕ) = a'.val then valA0 else if (v.val : ℕ) = b'.val then valB0 else valC0
    let w1 (v : Fin 3) : Fin 2 → K :=
      if (v.val : ℕ) = a'.val then valA1 else if (v.val : ℕ) = b'.val then valB1 else valC1
    have hs0 : w0 0 0 * w0 1 0 * w0 2 0 + w0 0 1 * w0 1 1 * w0 2 1 = 2 := by
      fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
        first
        | exact absurd rfl hab' | exact absurd rfl hac' | exact absurd rfl hbc'
        | exact absurd rfl ha3 | exact absurd rfl hb3 | exact absurd rfl hc3
        | (simp [w0, valA0, valB0, valC0]; norm_num)
    have hs1 : w1 0 0 * w1 1 0 * w1 2 0 + w1 0 1 * w1 1 1 * w1 2 1 = 2 := by
      fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
        first
        | exact absurd rfl hab' | exact absurd rfl hac' | exact absurd rfl hbc'
        | exact absurd rfl ha3 | exact absurd rfl hb3 | exact absurd rfl hc3
        | (simp [w1, valA1, valB1, valC1]; norm_num)
    have hE0 := triTensor3_eval_all w0 (1 : K)
    have hE1 := triTensor3_eval_all w1 (4 : K)
    have hAB_eq : ∀ i : Fin 2, valA0 i * valB0 i = valA1 i * valB1 i := by
      intro i; fin_cases i <;> (dsimp only [valA0, valB0, valA1, valB1]; norm_num)
    have hAC_eq : ∀ i : Fin 2, valA0 i * valC0 i = valA1 i * valC1 i := by
      intro i; fin_cases i <;> (dsimp only [valA0, valC0, valA1, valC1]; norm_num)
    have hBCD_eq : ∀ i : Fin 2, valB0 i * valC0 i * (1 : K) = valB1 i * valC1 i * (4 : K) := by
      intro i; fin_cases i <;> simp [valB0, valC0, valB1, valC1] <;> norm_num
    have hCard : ∀ l, Fintype.card (triDom3 l) ≤ 2 := fun l => by fin_cases l <;> simp [triDom3]
    have hP : ∀ p ∈ P, evalSubTNK theta122Inc (triTensor3 w0 1) p.1 p.2 =
        evalSubTNK theta122Inc (triTensor3 w1 4) p.1 p.2 := by
      intro p hp
      have hO : p.2 = boundaryLegs theta122Inc p.1 :=
        (isExactBoundary_iff_eq_boundaryLegs _ _ _).mp (hPB p hp)
      rw [hO]
      have hFin4 : ∀ x : Fin 4, x ≠ 3 → x = 0 ∨ x = 1 ∨ x = 2 := by
        intro x hx; fin_cases x
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hx
      have hPairEq : ∀ (u v : Fin 4) (huv : u ≠ v) (hu3 : u ≠ 3) (hv3 : v ≠ 3),
          (∀ i : Fin 2, w0 ⟨u.val, by have := u.2; have : u.val ≠ 3 := fun h => hu3 (Fin.ext h); omega⟩ i *
            w0 ⟨v.val, by have := v.2; have : v.val ≠ 3 := fun h => hv3 (Fin.ext h); omega⟩ i =
            w1 ⟨u.val, by have := u.2; have : u.val ≠ 3 := fun h => hu3 (Fin.ext h); omega⟩ i *
            w1 ⟨v.val, by have := v.2; have : v.val ≠ 3 := fun h => hv3 (Fin.ext h); omega⟩ i) →
          evalSubTNK theta122Inc (triTensor3 w0 1) {u, v} (boundaryLegs theta122Inc {u, v}) =
          evalSubTNK theta122Inc (triTensor3 w1 4) {u, v} (boundaryLegs theta122Inc {u, v}) := by
        intro u v huv hu3 hv3 hEqI
        rcases hFin4 u hu3 with rfl | rfl | rfl <;> rcases hFin4 v hv3 with rfl | rfl | rfl
        · exact absurd rfl huv
        · funext x; rw [hE0.1, hE1.1]; split_ifs <;> first | rfl | exact hEqI _
        · funext x; rw [hE0.2.1, hE1.2.1]; split_ifs <;> first | rfl | exact hEqI _
        · have hS : ({1, 0} : Finset (Fin 4)) = {0, 1} := by decide
          rw [hS]; funext x; rw [hE0.1, hE1.1]
          split_ifs <;> first | rfl | exact (mul_comm _ _).trans ((hEqI _).trans (mul_comm _ _))
        · exact absurd rfl huv
        · funext x; rw [hE0.2.2.1, hE1.2.2.1]; split_ifs <;> first | rfl | exact hEqI _
        · have hS : ({2, 0} : Finset (Fin 4)) = {0, 2} := by decide
          rw [hS]; funext x; rw [hE0.2.1, hE1.2.1]
          split_ifs <;> first | rfl | exact (mul_comm _ _).trans ((hEqI _).trans (mul_comm _ _))
        · have hS : ({2, 1} : Finset (Fin 4)) = {1, 2} := by decide
          rw [hS]; funext x; rw [hE0.2.2.1, hE1.2.2.1]
          split_ifs <;> first | rfl | exact (mul_comm _ _).trans ((hEqI _).trans (mul_comm _ _))
        · exact absurd rfl huv
      have hBCDEq : ∀ (u v : Fin 4) (huv : u ≠ v) (hu3 : u ≠ 3) (hv3 : v ≠ 3),
          (∀ i : Fin 2, w0 ⟨u.val, by have := u.2; have : u.val ≠ 3 := fun h => hu3 (Fin.ext h); omega⟩ i *
            w0 ⟨v.val, by have := v.2; have : v.val ≠ 3 := fun h => hv3 (Fin.ext h); omega⟩ i * (1 : K) =
            w1 ⟨u.val, by have := u.2; have : u.val ≠ 3 := fun h => hu3 (Fin.ext h); omega⟩ i *
            w1 ⟨v.val, by have := v.2; have : v.val ≠ 3 := fun h => hv3 (Fin.ext h); omega⟩ i * (4 : K)) →
          evalSubTNK theta122Inc (triTensor3 w0 1) {u, v, 3} (boundaryLegs theta122Inc {u, v, 3}) =
          evalSubTNK theta122Inc (triTensor3 w1 4) {u, v, 3} (boundaryLegs theta122Inc {u, v, 3}) := by
        intro u v huv hu3 hv3 hEqI
        rcases hFin4 u hu3 with rfl | rfl | rfl <;> rcases hFin4 v hv3 with rfl | rfl | rfl
        · exact absurd rfl huv
        · funext x; rw [hE0.2.2.2.2.1, hE1.2.2.2.2.1]; split_ifs <;> first | rfl | exact hEqI _
        · funext x; rw [hE0.2.2.2.2.2.1, hE1.2.2.2.2.2.1]; split_ifs <;> first | rfl | exact hEqI _
        · have hS : ({1, 0, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
          rw [hS]; funext x; rw [hE0.2.2.2.2.1, hE1.2.2.2.2.1]
          split_ifs <;> first | rfl | (rw [mul_comm (w0 0 _), mul_comm (w1 0 _)]; exact hEqI _)
        · exact absurd rfl huv
        · funext x; rw [hE0.2.2.2.2.2.2.1, hE1.2.2.2.2.2.2.1]; split_ifs <;> first | rfl | exact hEqI _
        · have hS : ({2, 0, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
          rw [hS]; funext x; rw [hE0.2.2.2.2.2.1, hE1.2.2.2.2.2.1]
          split_ifs <;> first | rfl | (rw [mul_comm (w0 0 _), mul_comm (w1 0 _)]; exact hEqI _)
        · have hS : ({2, 1, 3} : Finset (Fin 4)) = {1, 2, 3} := by decide
          rw [hS]; funext x; rw [hE0.2.2.2.2.2.2.1, hE1.2.2.2.2.2.2.1]
          split_ifs <;> first | rfl | (rw [mul_comm (w0 1 _), mul_comm (w1 1 _)]; exact hEqI _)
        · exact absurd rfl huv
      rcases hPSub p hp with hEq | hEq | hEq | hEq <;> rw [hEq]
      · refine hPairEq a' b' hab' ha3 hb3 (fun i => ?_)
        have ha' : w0 ⟨a'.val, by have := a'.2; have : a'.val ≠ 3 := fun h => ha3 (Fin.ext h); omega⟩ i = valA0 i ∧
            w1 ⟨a'.val, by have := a'.2; have : a'.val ≠ 3 := fun h => ha3 (Fin.ext h); omega⟩ i = valA1 i := by
          simp [w0, w1]
        have hb' : w0 ⟨b'.val, by have := b'.2; have : b'.val ≠ 3 := fun h => hb3 (Fin.ext h); omega⟩ i = valB0 i ∧
            w1 ⟨b'.val, by have := b'.2; have : b'.val ≠ 3 := fun h => hb3 (Fin.ext h); omega⟩ i = valB1 i := by
          have hne : b'.val ≠ a'.val := fun h => hab' (Fin.ext h.symm)
          simp [w0, w1, hne]
        rw [ha'.1, ha'.2, hb'.1, hb'.2]; exact hAB_eq i
      · refine hPairEq a' c' hac' ha3 hc3 (fun i => ?_)
        have ha' : w0 ⟨a'.val, by have := a'.2; have : a'.val ≠ 3 := fun h => ha3 (Fin.ext h); omega⟩ i = valA0 i ∧
            w1 ⟨a'.val, by have := a'.2; have : a'.val ≠ 3 := fun h => ha3 (Fin.ext h); omega⟩ i = valA1 i := by
          simp [w0, w1]
        have hc' : w0 ⟨c'.val, by have := c'.2; have : c'.val ≠ 3 := fun h => hc3 (Fin.ext h); omega⟩ i = valC0 i ∧
            w1 ⟨c'.val, by have := c'.2; have : c'.val ≠ 3 := fun h => hc3 (Fin.ext h); omega⟩ i = valC1 i := by
          have hne1 : c'.val ≠ a'.val := fun h => hac' (Fin.ext h.symm)
          have hne2 : c'.val ≠ b'.val := fun h => hbc' (Fin.ext h.symm)
          simp [w0, w1, hne1, hne2]
        rw [ha'.1, ha'.2, hc'.1, hc'.2]; exact hAC_eq i
      · have hTriEq : ({a', b', c'} : Finset (Fin 4)) = {0, 1, 2} := by
          revert hab' hac' hbc' ha3 hb3 hc3
          fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> decide
        rw [hTriEq]; funext x; rw [hE0.2.2.2.1, hE1.2.2.2.1, hs0, hs1]
      · refine hBCDEq b' c' hbc' hb3 hc3 (fun i => ?_)
        have hb' : w0 ⟨b'.val, by have := b'.2; have : b'.val ≠ 3 := fun h => hb3 (Fin.ext h); omega⟩ i = valB0 i ∧
            w1 ⟨b'.val, by have := b'.2; have : b'.val ≠ 3 := fun h => hb3 (Fin.ext h); omega⟩ i = valB1 i := by
          have hne : b'.val ≠ a'.val := fun h => hab' (Fin.ext h.symm)
          simp [w0, w1, hne]
        have hc' : w0 ⟨c'.val, by have := c'.2; have : c'.val ≠ 3 := fun h => hc3 (Fin.ext h); omega⟩ i = valC0 i ∧
            w1 ⟨c'.val, by have := c'.2; have : c'.val ≠ 3 := fun h => hc3 (Fin.ext h); omega⟩ i = valC1 i := by
          have hne1 : c'.val ≠ a'.val := fun h => hac' (Fin.ext h.symm)
          have hne2 : c'.val ≠ b'.val := fun h => hbc' (Fin.ext h.symm)
          simp [w0, w1, hne1, hne2]
        rw [hb'.1, hb'.2, hc'.1, hc'.2]; exact hBCD_eq i
    have hFull := congrFun (hEnt triDom3 hCard (triTensor3 w0 1) (triTensor3 w1 4) hP) emptyLegAssign
    rw [hE0.2.2.2.2.2.2.2, hE1.2.2.2.2.2.2.2] at hFull
    have hT0 : (w0 0 0 * w0 1 0 * w0 2 0 + w0 0 1 * w0 1 1 * w0 2 1) * (1 : K) = 2 := by
      rw [hs0, mul_one]
    have hT1 : (w1 0 0 * w1 1 0 * w1 2 0 + w1 0 1 * w1 1 1 * w1 2 1) * (4 : K) = 8 := by
      rw [hs1]; ring
    rw [hT0, hT1] at hFull
    have h60 : (6 : K) = 0 := by
      calc (6 : K) = 8 - 2 := by ring
        _ = 2 - 2 := by rw [← hFull]
        _ = 0 := sub_self 2
    exact (by norm_num : (6 : K) ≠ 0) h60
  rcases hd23 with rfl | rfl
  · -- `d = 2`: transport via `swap23V, swap23L` to `d' = 3`!
    apply theta122_sep_swap23 Prem
    refine hCore3 (Prem.image (fun p => (p.1.image swap23V, p.2.image swap23L))) ?_
      (swap23V a) (swap23V b) (swap23V c)
      (fun h => hab (swap23V.injective h)) (fun h => hac (swap23V.injective h))
      (fun h => hbc (swap23V.injective h))
      (fun h => had (swap23V.injective (h.trans (by rfl : (3 : Fin 4) = swap23V 2))))
      (fun h => hbd (swap23V.injective (h.trans (by rfl : (3 : Fin 4) = swap23V 2))))
      (fun h => hcd (swap23V.injective (h.trans (by rfl : (3 : Fin 4) = swap23V 2)))) ?_
    · intro p hp l
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hqB := hPremBdry q hq (swap23L.symm l)
      have hl : swap23L (swap23L.symm l) = l := swap23L.apply_symm_apply l
      simp only [Finset.mem_image, Finset.mem_biUnion]
      constructor
      · rintro ⟨l0, hl0, rfl⟩
        rw [swap23L.symm_apply_apply] at hqB
        rcases hqB.mp hl0 with ⟨hlU, ⟨eOut, heOut, hleOut⟩⟩
        rcases Finset.mem_biUnion.mp hlU with ⟨eIn, heIn, hleIn⟩
        exact ⟨⟨swap23V eIn, ⟨eIn, heIn, rfl⟩, (swap23_inc eIn l0).mpr hleIn⟩,
          ⟨swap23V eOut, fun ⟨e', he', hEq⟩ => heOut (swap23V.injective hEq ▸ he'), (swap23_inc eOut l0).mpr hleOut⟩⟩
      · rintro ⟨⟨_, ⟨eIn, heIn, rfl⟩, hleIn⟩, ⟨eOut, heOut, hleOut⟩⟩
        refine ⟨swap23L.symm l, hqB.mpr ⟨Finset.mem_biUnion.mpr ⟨eIn, heIn, (swap23_inc eIn _).mp (hl.symm ▸ hleIn)⟩,
          ⟨swap23V.symm eOut, fun h => heOut ⟨swap23V.symm eOut, h, swap23V.apply_symm_apply eOut⟩,
           (swap23_inc _ _).mp (by rw [swap23V.apply_symm_apply, hl]; exact hleOut)⟩⟩, hl⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases hPremSub q hq with hEq | hEq | hEq | hEq <;> rw [hEq]
      · left; simp
      · right; left; simp
      · right; right; left; simp
      · right; right; right; simp [swap23V]
  · exact hCore3 Prem hPremBdry a b c hab hac hbc had hbd hcd hPremSub

/-! #### Headline Theorems for Part 2 (`theta122_cutoff_real`, `theta122_cutoff_complex`, `theta122_sharp`) -/

/-- Unified cutoff dispatch over `K = ℝ` or `K = ℂ` (for any proper connected exact-boundary `Prem`). -/
private lemma theta122_not_dim2_of_sepCert {K : Type} [Field K] [CharZero K]
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremProp : ∀ p ∈ Prem, p.1 ≠ Finset.univ)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn theta122Inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2)
    {c : SepCert} (hcMem : c ∈ allSepCerts)
    (hcSub : premMask13 Prem &&& c.allowedMask = premMask13 Prem) :
    ¬ HyperTNEntailsDimK K theta122Inc Prem 2 := by
  have hcVal : c.FullValid = true := List.all_eq_true.mp allSepCerts_fullValid c hcMem
  have hPremBit : ∀ p ∈ Prem, ∃ j < 13, scopeMask13 j = fin4Mask p.1 ∧ c.allowedMask.testBit j = true := by
    intro p hp
    rcases theta122_properConn_mem_scopeMask13 (hPremProp p hp) (hPremConn p hp) with ⟨j, hj, hmj⟩
    have hPm : (premMask13 Prem).testBit j = true := (testBit_premMask13 Prem hj).mpr ⟨p, hp, hmj.symm⟩
    have hC := congrArg (fun n => n.testBit j) hcSub
    rw [Nat.testBit_and, hPm, Bool.true_and] at hC
    exact ⟨j, hj, hmj, hC⟩
  have hNot12 : ∀ p ∈ Prem, fin4Mask p.1 ≠ 12 := by
    intro p hp h12
    rcases theta122_properConn_mem_scopeMask13 (hPremProp p hp) (hPremConn p hp) with ⟨j, hj, hmj⟩
    rw [h12] at hmj
    interval_cases j <;> simp_all [scopeMask13]
  cases c with
  | dyadic v0 v1 v2 v3 =>
    have hNe : v0 + v1 + v2 + v3 ≠ 0 := by simpa [SepCert.FullValid] using hcVal
    refine theta122_sep_dyadic Prem v0 v1 v2 v3 hNe (fun p hp => ?_)
    rcases hPremBit p hp with ⟨j, hj, hmj, hbit⟩
    simp only [SepCert.allowedMask, testBit_mask13Of _ hj, hmj, beq_iff_eq] at hbit
    exact hbit
  | sign v0 v1 v2 v3 =>
    have hOdd : (v0 + v1 + v2 + v3) % 2 = 1 := by simpa [SepCert.FullValid] using hcVal
    refine theta122_sep_sign Prem v0 v1 v2 v3 hOdd (fun p hp => ?_)
    rcases hPremBit p hp with ⟨j, hj, hmj, hbit⟩
    simp only [SepCert.allowedMask, testBit_mask13Of _ hj, hmj, beq_iff_eq] at hbit
    exact hbit
  | cubic v0 v1 v2 v3 =>
    have hMod : (v0 + v1 + v2 + v3) % 3 ≠ 0 := by simpa [SepCert.FullValid] using hcVal
    refine theta122_sep_cubic Prem hPremBdry hNot12 v0 v1 v2 v3 hMod (fun p hp => ?_)
    rcases hPremBit p hp with ⟨j, hj, hmj, hbit⟩
    simp only [SepCert.allowedMask, testBit_mask13Of _ hj, hmj, beq_iff_eq] at hbit
    exact hbit
  | triangle a b c d =>
    simp only [SepCert.FullValid, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.or_eq_true,
      beq_iff_eq] at hcVal
    rcases hcVal with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha4, hb4⟩, hc4⟩, hd4⟩, hab⟩, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, hd23⟩
    let aF : Fin 4 := ⟨a, ha4⟩
    let bF : Fin 4 := ⟨b, hb4⟩
    let cF : Fin 4 := ⟨c, hc4⟩
    let dF : Fin 4 := ⟨d, hd4⟩
    have hMask2 : ∀ x y : Fin 4, x ≠ y → fin4Mask ({x, y} : Finset (Fin 4)) = (1 <<< x.val) ||| (1 <<< y.val) := by
      decide
    have hMask3 : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
        fin4Mask ({x, y, z} : Finset (Fin 4)) = (1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val) := by
      decide
    refine theta122_sep_triangle Prem hPremBdry aF bF cF dF
      (fun h => hab (congrArg Fin.val h)) (fun h => hac (congrArg Fin.val h))
      (fun h => had (congrArg Fin.val h)) (fun h => hbc (congrArg Fin.val h))
      (fun h => hbd (congrArg Fin.val h)) (fun h => hcd (congrArg Fin.val h))
      (hd23.imp (fun h => Fin.ext h) (fun h => Fin.ext h)) (fun p hp => ?_)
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

/-- **HEADLINE THEOREM 2A (`theta122_cutoff_real`):**
For **EVERY** proper connected exact-boundary premise family `Prem` on `Θ(1,2,2)`, all-dimension
real entailment is **EXACTLY EQUIVALENT** to dimension-2 real entailment (sharp cutoff `d = 2`,
including arbitrary singular tensors)! -/
theorem theta122_cutoff_real
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremProp : ∀ p ∈ Prem, p.1 ≠ Finset.univ)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn theta122Inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2) :
    HyperTNEntails theta122Inc Prem ↔ HyperTNEntailsDim2 theta122Inc Prem := by
  constructor
  · exact hyperTNEntailsK_to_dimK
  · intro hDim2
    rcases theta122_census_complete (premMask13_lt Prem) with ⟨inc', hSub, hEnt⟩ | ⟨c, hcMem, hcSub⟩
    · rcases isEntailMask_eq_true hEnt with hSw | hSl
      · exact switch_entails_of_isSwitchEntailing (K := ℝ) Prem hPremBdry hSub hSw
      · exact theta122_slicedCycle_entails Prem hPremBdry hSub hSl
    · exact absurd hDim2 (theta122_not_dim2_of_sepCert (K := ℝ) Prem hPremProp hPremConn hPremBdry hcMem hcSub)

/-- **HEADLINE THEOREM 2B (`theta122_cutoff_complex`):**
For **EVERY** proper connected exact-boundary premise family `Prem` on `Θ(1,2,2)`, all-dimension
complex entailment is **EXACTLY EQUIVALENT** to dimension-2 complex entailment (sharp cutoff
`d = 2` over `ℂ` as well)! -/
theorem theta122_cutoff_complex
    (Prem : Finset (Finset (Fin 4) × Finset (Fin 5)))
    (hPremProp : ∀ p ∈ Prem, p.1 ≠ Finset.univ)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn theta122Inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary theta122Inc p.1 p.2) :
    HyperTNEntailsK ℂ theta122Inc Prem ↔ HyperTNEntailsDimK ℂ theta122Inc Prem 2 := by
  constructor
  · exact hyperTNEntailsK_to_dimK
  · intro hDim2
    rcases theta122_census_complete (premMask13_lt Prem) with ⟨inc', hSub, hEnt⟩ | ⟨c, hcMem, hcSub⟩
    · rcases isEntailMask_eq_true hEnt with hSw | hSl
      · exact switch_entails_of_isSwitchEntailing (K := ℂ) Prem hPremBdry hSub hSw
      · exact (theta122_real_iff_complex Prem hPremConn hPremBdry).mp
          (theta122_slicedCycle_entails Prem hPremBdry hSub hSl)
    · exact absurd hDim2 (theta122_not_dim2_of_sepCert (K := ℂ) Prem hPremProp hPremConn hPremBdry hcMem hcSub)

/-- Explicit sharpness family on `Θ(1,2,2)`: the 4 exact-boundary triangle scopes
`{0,1}, {0,2}, {0,1,2}, {1,2,3}` (masks `3, 5, 7, 14`). -/
def theta122SharpPrem : Finset (Finset (Fin 4) × Finset (Fin 5)) :=
  { ({0, 1}, boundaryLegs theta122Inc {0, 1}),
    ({0, 2}, boundaryLegs theta122Inc {0, 2}),
    ({0, 1, 2}, boundaryLegs theta122Inc {0, 1, 2}),
    ({1, 2, 3}, boundaryLegs theta122Inc {1, 2, 3}) }

/-- **HEADLINE THEOREM 2C (`theta122_sharp`):**
The `d = 2` cutoff on `Θ(1,2,2)` is **SHARP** over BOTH `ℝ` and `ℂ`:
on `theta122SharpPrem` (proper, connected, exact-boundary), dimension `d = 1` entails over every
field `K` (`ℝ` and `ℂ`), whereas dimension `d = 2` separates over BOTH `ℝ` and `ℂ`! -/
theorem theta122_sharp :
    (∀ p ∈ theta122SharpPrem, p.1 ≠ Finset.univ) ∧
    (∀ p ∈ theta122SharpPrem, IsFactorConn theta122Inc p.1) ∧
    (∀ p ∈ theta122SharpPrem, IsExactBoundary theta122Inc p.1 p.2) ∧
    HyperTNEntailsDimK ℝ theta122Inc theta122SharpPrem 1 ∧
    ¬ HyperTNEntailsDim2 theta122Inc theta122SharpPrem ∧
    HyperTNEntailsDimK ℂ theta122Inc theta122SharpPrem 1 ∧
    ¬ HyperTNEntailsDimK ℂ theta122Inc theta122SharpPrem 2 := by
  have hProp : ∀ p ∈ theta122SharpPrem, p.1 ≠ Finset.univ := by
    intro p hp; simp only [theta122SharpPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hBdry : ∀ p ∈ theta122SharpPrem, IsExactBoundary theta122Inc p.1 p.2 := by
    intro p hp; simp only [theta122SharpPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact (isExactBoundary_iff_eq_boundaryLegs _ _ _).mpr rfl
  have hConn : ∀ p ∈ theta122SharpPrem, IsFactorConn theta122Inc p.1 := by
    intro p hp; simp only [theta122SharpPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨⟨0, by simp⟩, fun a ha b hb => ?_⟩
      fin_cases a <;> fin_cases b <;> simp_all
      all_goals first
        | exact Relation.ReflTransGen.refl
        | exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨0, by decide⟩⟩
    · refine ⟨⟨0, by simp⟩, fun a ha b hb => ?_⟩
      fin_cases a <;> fin_cases b <;> simp_all
      all_goals first
        | exact Relation.ReflTransGen.refl
        | exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨1, by decide⟩⟩
    · refine ⟨⟨0, by simp⟩, fun a ha b hb => ?_⟩
      fin_cases a <;> fin_cases b <;> simp_all
      all_goals first
        | exact Relation.ReflTransGen.refl
        | exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨0, by decide⟩⟩
        | exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨1, by decide⟩⟩
        | exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨3, by decide⟩⟩
    · refine ⟨⟨1, by simp⟩, fun a ha b hb => ?_⟩
      fin_cases a <;> fin_cases b <;> simp_all
      all_goals first
        | exact Relation.ReflTransGen.refl
        | exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨3, by decide⟩⟩
        | exact Relation.ReflTransGen.single ⟨by simp, by simp, ⟨4, by decide⟩⟩
        | exact Relation.ReflTransGen.trans (b := (1 : Fin 4))
            (Relation.ReflTransGen.single ⟨by simp, by simp, ⟨3, by decide⟩⟩)
            (Relation.ReflTransGen.single ⟨by simp, by simp, ⟨4, by decide⟩⟩)
        | exact Relation.ReflTransGen.trans (b := (1 : Fin 4))
            (Relation.ReflTransGen.single ⟨by simp, by simp, ⟨4, by decide⟩⟩)
            (Relation.ReflTransGen.single ⟨by simp, by simp, ⟨3, by decide⟩⟩)
  -- Dimension-1 entailment over ANY field `K` (including empty domains `card = 0`!):
  have hDim1K : ∀ (K : Type) [Field K], HyperTNEntailsDimK K theta122Inc theta122SharpPrem 1 := by
    intro K _ Dom _ _ hCard T₁ T₂ hPrem
    by_cases hAllNE : ∀ l : Fin 5, Nonempty (Dom l)
    · have hSub : ∀ l : Fin 5, Subsingleton (Dom l) := fun l =>
        Fintype.card_le_one_iff_subsingleton.mp (hCard l)
      let pt (l : Fin 5) : Dom l := (hAllNE l).some
      have hEval1 : ∀ (T : ∀ e : Fin 4, HNTensorK K Dom (theta122Inc e))
          (A : Finset (Fin 4)) (O : Finset (Fin 5)) (x : LegAssign Dom O),
          evalSubTNK theta122Inc T A O x = ∏ e ∈ A, T e (fun l => pt l.val) := by
        intro T A O x; unfold evalSubTNK
        let w0 : LegAssign Dom (A.biUnion theta122Inc \ O) := fun l => pt l.val
        rw [Finset.sum_eq_single w0]
        · rw [← Finset.prod_coe_sort A]
          apply Finset.prod_congr rfl; intro e _
          apply congrArg (T e.val); funext l
          exact (hSub l.val).elim _ _
        · intro w _ hne; exfalso; apply hne; funext l; exact (hSub l.val).elim _ _
        · intro h; exact absurd (Finset.mem_univ w0) h
      have h01 := congrFun (hPrem ({0, 1}, boundaryLegs theta122Inc {0, 1}) (by simp [theta122SharpPrem])) (fun l => pt l.val)
      have h02 := congrFun (hPrem ({0, 2}, boundaryLegs theta122Inc {0, 2}) (by simp [theta122SharpPrem])) (fun l => pt l.val)
      have h012 := congrFun (hPrem ({0, 1, 2}, boundaryLegs theta122Inc {0, 1, 2}) (by simp [theta122SharpPrem])) (fun l => pt l.val)
      have h123 := congrFun (hPrem ({1, 2, 3}, boundaryLegs theta122Inc {1, 2, 3}) (by simp [theta122SharpPrem])) (fun l => pt l.val)
      rw [hEval1, hEval1] at h01 h02 h012 h123
      set a0 := T₁ 0 (fun l => pt l.val); set a1 := T₁ 1 (fun l => pt l.val)
      set a2 := T₁ 2 (fun l => pt l.val); set a3 := T₁ 3 (fun l => pt l.val)
      set b0 := T₂ 0 (fun l => pt l.val); set b1 := T₂ 1 (fun l => pt l.val)
      set b2 := T₂ 2 (fun l => pt l.val); set b3 := T₂ 3 (fun l => pt l.val)
      have e01 : a0 * a1 = b0 * b1 := by simpa [Finset.prod_pair] using h01
      have e02 : a0 * a2 = b0 * b2 := by simpa [Finset.prod_pair] using h02
      have e012 : a0 * (a1 * a2) = b0 * (b1 * b2) := by
        simpa [Finset.prod_insert, Finset.prod_singleton] using h012
      have e123 : a1 * (a2 * a3) = b1 * (b2 * b3) := by
        simpa [Finset.prod_insert, Finset.prod_singleton] using h123
      funext x; unfold evalFullTNK
      rw [hEval1, hEval1, Fin.prod_univ_four, Fin.prod_univ_four]
      by_cases hs : a0 * (a1 * a2) = 0
      · have hs' : b0 * (b1 * b2) = 0 := e012.symm.trans hs
        calc a0 * a1 * a2 * a3 = (a0 * (a1 * a2)) * a3 := by ring
          _ = 0 * a3 := by rw [hs]
          _ = 0 := zero_mul _
          _ = 0 * b3 := (zero_mul _).symm
          _ = (b0 * (b1 * b2)) * b3 := by rw [hs']
          _ = b0 * b1 * b2 * b3 := by ring
      · apply mul_left_cancel₀ hs
        calc a0 * (a1 * a2) * (a0 * a1 * a2 * a3)
            = (a0 * a1) * (a0 * a2) * (a1 * (a2 * a3)) := by ring
          _ = (b0 * b1) * (b0 * b2) * (b1 * (b2 * b3)) := by rw [e01, e02, e123]
          _ = b0 * (b1 * b2) * (b0 * b1 * b2 * b3) := by ring
          _ = a0 * (a1 * a2) * (b0 * b1 * b2 * b3) := by rw [e012]
    · push Not at hAllNE
      rcases hAllNE with ⟨l₀, hl₀⟩
      have hEmptyW : IsEmpty (LegAssign Dom (((Finset.univ : Finset (Fin 4)).biUnion theta122Inc) \ ∅)) :=
        ⟨fun w => hl₀.false (w ⟨l₀, by
          have hU : ((Finset.univ : Finset (Fin 4)).biUnion theta122Inc) \ ∅ = Finset.univ := by decide
          rw [hU]; exact Finset.mem_univ l₀⟩)⟩
      funext x; unfold evalFullTNK evalSubTNK
      rw [Finset.sum_eq_zero (fun w _ => False.elim (hEmptyW.false w)),
          Finset.sum_eq_zero (fun w _ => False.elim (hEmptyW.false w))]
  have hSubTri : ∀ p ∈ theta122SharpPrem,
      p.1 = ({0, 1} : Finset (Fin 4)) ∨ p.1 = ({0, 2} : Finset (Fin 4)) ∨
      p.1 = ({0, 1, 2} : Finset (Fin 4)) ∨ p.1 = ({1, 2, 3} : Finset (Fin 4)) := by
    intro p hp; simp only [theta122SharpPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨hProp, hConn, hBdry, hDim1K ℝ,
    theta122_sep_triangle (K := ℝ) theta122SharpPrem hBdry 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) hSubTri,
    hDim1K ℂ,
    theta122_sep_triangle (K := ℂ) theta122SharpPrem hBdry 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) hSubTri⟩

end Theta122Cutoff

/-! ==========================================================================
## Part 3A — Field-Generic Signed Grid-Walk Criterion & `C₃ ∨ C₄` Application
========================================================================== -/

section AnchoredGridAndC3C4

open scoped Classical

/-! #### Field-Generic Basis-Trace & Fitting Decomposition (Zero `Analysis` Imports!) -/

/-- Basis trace of a `K`-linear endomorphism `f : V →ₗ[K] V` with respect to a finite basis `b`. -/
noncomputable def basisTraceK {K ι V : Type*} [Field K] [Fintype ι] [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) (f : V →ₗ[K] V) : K :=
  ∑ i : ι, b.repr (f (b i)) i

private lemma finsupp_sum_smul_applyK {K ι κ : Type*} [Field K]
    (s : Finset ι) (c : ι → K) (g : ι → κ →₀ K) (k : κ) :
    (∑ i ∈ s, c i • g i) k = ∑ i ∈ s, c i * g i k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, ih]

lemma basisTraceK_comp_comm {K ι₁ ι₂ V W : Type*} [Field K] [Fintype ι₁] [Fintype ι₂]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (b₁ : Module.Basis ι₁ K V) (b₂ : Module.Basis ι₂ K W)
    (f : W →ₗ[K] V) (g : V →ₗ[K] W) :
    basisTraceK b₁ (f.comp g) = basisTraceK b₂ (g.comp f) := by
  unfold basisTraceK
  have hL : ∀ i : ι₁, b₁.repr (f (g (b₁ i))) i =
      ∑ j : ι₂, b₂.repr (g (b₁ i)) j * b₁.repr (f (b₂ j)) i := by
    intro i
    have hg : g (b₁ i) = ∑ j : ι₂, b₂.repr (g (b₁ i)) j • b₂ j := (b₂.sum_repr (g (b₁ i))).symm
    have hfg : b₁.repr (f (g (b₁ i))) = ∑ j : ι₂, b₂.repr (g (b₁ i)) j • b₁.repr (f (b₂ j)) := by
      conv_lhs => rw [hg]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, map_smul]
    rw [hfg, finsupp_sum_smul_applyK]
  have hR : ∀ j : ι₂, b₂.repr (g (f (b₂ j))) j =
      ∑ i : ι₁, b₁.repr (f (b₂ j)) i * b₂.repr (g (b₁ i)) j := by
    intro j
    have hf : f (b₂ j) = ∑ i : ι₁, b₁.repr (f (b₂ j)) i • b₁ i := (b₁.sum_repr (f (b₂ j))).symm
    have hgf : b₂.repr (g (f (b₂ j))) = ∑ i : ι₁, b₁.repr (f (b₂ j)) i • b₂.repr (g (b₁ i)) := by
      conv_lhs => rw [hf]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul, map_smul]
    rw [hgf, finsupp_sum_smul_applyK]
  simp only [LinearMap.comp_apply]
  calc (∑ i : ι₁, b₁.repr (f (g (b₁ i))) i)
      = ∑ i : ι₁, ∑ j : ι₂, b₂.repr (g (b₁ i)) j * b₁.repr (f (b₂ j)) i :=
        Finset.sum_congr rfl (fun i _ => hL i)
    _ = ∑ j : ι₂, ∑ i : ι₁, b₁.repr (f (b₂ j)) i * b₂.repr (g (b₁ i)) j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ j : ι₂, b₂.repr (g (f (b₂ j))) j :=
        (Finset.sum_congr rfl (fun j _ => hR j)).symm

lemma basisTraceK_conj {K ι₁ ι₂ V W : Type*} [Field K] [Fintype ι₁] [Fintype ι₂]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (b₁ : Module.Basis ι₁ K V) (b₂ : Module.Basis ι₂ K W)
    (e : V ≃ₗ[K] W) (f : V →ₗ[K] V) (g : W →ₗ[K] W)
    (hconj : ∀ x : V, e (f x) = g (e x)) :
    basisTraceK b₁ f = basisTraceK b₂ g := by
  have h1 : f = (e.symm.toLinearMap.comp g).comp e.toLinearMap := by
    ext x; simp [← hconj x]
  have h2 : g = e.toLinearMap.comp (e.symm.toLinearMap.comp g) := by
    ext y; simp
  rw [h1, basisTraceK_comp_comm b₁ b₂ (e.symm.toLinearMap.comp g) e.toLinearMap, ← h2]

private lemma isCompl_proj_addK {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U N : Submodule K V} (hUN : IsCompl U N) (x : V) :
    (U.projectionOnto N hUN x).val + (N.projectionOnto U hUN.symm x).val = x := by
  have hx : x ∈ U ⊔ N := by rw [hUN.codisjoint.eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, n, hn, rfl⟩
  rw [map_add, map_add, Submodule.projectionOnto_apply_left hUN ⟨u, hu⟩,
    Submodule.projectionOnto_apply_right hUN ⟨n, hn⟩,
    Submodule.projectionOnto_apply_right hUN.symm ⟨u, hu⟩,
    Submodule.projectionOnto_apply_left hUN.symm ⟨n, hn⟩]
  simp

lemma basisTraceK_add_of_isCompl {K ι V : Type*} [Field K] [Fintype ι]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (b : Module.Basis ι K V)
    {U N : Submodule K V} (hUN : IsCompl U N)
    (f : V →ₗ[K] V) (hU : ∀ u ∈ U, f u ∈ U) :
    let fU : U →ₗ[K] U := f.restrict (fun u hu => hU u hu)
    let πN : V →ₗ[K] N := N.projectionOnto U hUN.symm
    let fN : N →ₗ[K] N := πN.comp (f.comp N.subtype)
    basisTraceK b f =
      basisTraceK (Module.finBasis K U) fU + basisTraceK (Module.finBasis K N) fN := by
  intro fU πN fN
  let e : (U × N) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl U N hUN
  let bU := Module.finBasis K U
  let bN := Module.finBasis K N
  let bProd := bU.prod bN
  let bV := bProd.map e
  have hind : basisTraceK b f = basisTraceK bV f := by
    simpa using basisTraceK_comp_comm b bV f LinearMap.id
  rw [hind]
  unfold basisTraceK
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    have hmap : e (bProd (Sum.inl i)) = (bU i).val := by simp [bProd, e]
    have hfu : f (bV (Sum.inl i)) = e (fU (bU i), 0) := by simp [bV, hmap, e, fU]
    rw [hfu]
    have hrep : bV.repr (e (fU (bU i), 0)) = bProd.repr (fU (bU i), 0) := by simp [bV]
    rw [hrep]; simp only [bProd, Module.Basis.prod_repr_inl]; rfl
  · apply Finset.sum_congr rfl; intro j _
    have hmap : e (bProd (Sum.inr j)) = (bN j).val := by simp [bProd, e]
    let πU : V →ₗ[K] U := U.projectionOnto N hUN
    have hdecomp : f (bN j).val = (πU (f (bN j).val)).val + (πN (f (bN j).val)).val :=
      (isCompl_proj_addK hUN (f (bN j).val)).symm
    have hfe : f (bV (Sum.inr j)) = e (πU (f (bN j).val), fN (bN j)) := by
      change f (e (bProd (Sum.inr j))) = (πU (f (bN j).val)).val + (fN (bN j)).val
      rw [hmap]; exact hdecomp
    rw [hfe]
    have hrep : bV.repr (e (πU (f (bN j).val), fN (bN j))) =
        bProd.repr (πU (f (bN j).val), fN (bN j)) := by simp [bV]
    rw [hrep]; simp only [bProd, Module.Basis.prod_repr_inr]; rfl

private lemma end_pow_succ_applyK {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (m : ℕ) (x : V) : (f ^ (m + 1)) x = f ((f ^ m) x) := by
  rw [pow_succ']; rfl

private lemma end_pow_succ_apply_rightK {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (m : ℕ) (x : V) : (f ^ (m + 1)) x = (f ^ m) (f x) := by
  rw [pow_succ]; rfl

lemma basisTraceK_nilpotent_eq_zero {K : Type*} [Field K] :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (_ : Module.finrank K V = d)
      (f : V →ₗ[K] V) (k : ℕ) (_ : f ^ k = 0),
      basisTraceK (Module.finBasis K V) f = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd f k hk
    by_cases h0 : d = 0
    · unfold basisTraceK
      apply Finset.sum_eq_zero; intro i _
      exact absurd i.2 (by omega)
    · have hK_ne : LinearMap.ker f ≠ ⊥ := by
        intro hbot
        have hnz : ∃ x : V, x ≠ 0 := by
          by_contra hall; push Not at hall
          have : Subsingleton V := ⟨fun a b => by rw [hall a, hall b]⟩
          have : Module.finrank K V = 0 := Module.finrank_zero_of_subsingleton
          omega
        rcases hnz with ⟨x, hx⟩
        have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
        have hpow_nz : ∀ m : ℕ, (f ^ m) x ≠ 0 := by
          intro m; induction m with
          | zero => simpa using hx
          | succ m ihm =>
            intro h0'; apply ihm
            rw [end_pow_succ_applyK] at h0'
            exact hinj (by simpa using h0')
        exact hpow_nz k (by rw [hk]; rfl)
      have hK_pos : 0 < Module.finrank K (LinearMap.ker f) := by
        by_contra hle
        exact hK_ne (Submodule.finrank_eq_zero.mp (by omega))
      rcases Submodule.exists_isCompl (LinearMap.ker f) with ⟨T, hKT⟩
      have hUinv : ∀ u ∈ LinearMap.ker f, f u ∈ LinearMap.ker f := by
        intro u hu; rw [LinearMap.mem_ker] at hu ⊢; rw [hu, map_zero]
      rw [basisTraceK_add_of_isCompl (Module.finBasis K V) hKT f hUinv]
      have htrK : basisTraceK (Module.finBasis K (LinearMap.ker f))
          (f.restrict (fun u hu => hUinv u hu)) = 0 := by
        unfold basisTraceK
        apply Finset.sum_eq_zero; intro i _
        have hi : f (Module.finBasis K (LinearMap.ker f) i).val = 0 :=
          (Module.finBasis K (LinearMap.ker f) i).2
        have hzero : (f.restrict (fun u hu => hUinv u hu)) (Module.finBasis K (LinearMap.ker f) i) = 0 :=
          Subtype.ext hi
        rw [hzero, map_zero]; rfl
      let πT : V →ₗ[K] T := T.projectionOnto (LinearMap.ker f) hKT.symm
      let fT : T →ₗ[K] T := πT.comp (f.comp T.subtype)
      have hcomm : ∀ x : V, fT (πT x) = πT (f x) := by
        intro x
        let πK : V →ₗ[K] LinearMap.ker f := (LinearMap.ker f).projectionOnto T hKT
        have hx : x = (πK x).val + (πT x).val := (isCompl_proj_addK hKT x).symm
        have hfx : f x = f (πT x).val := by
          conv_lhs => rw [hx]; rw [map_add, (πK x).2, zero_add]
        simp [fT, hfx]
      have hpow : ∀ m : ℕ, ∀ x : V, (fT ^ m) (πT x) = πT ((f ^ m) x) := by
        intro m; induction m with
        | zero => intro x; rfl
        | succ m ihm =>
          intro x; rw [end_pow_succ_applyK, end_pow_succ_applyK, ihm, hcomm]
      have hfTk : fT ^ k = 0 := by
        apply LinearMap.ext; intro t
        have ht : πT t.val = t := Submodule.projectionOnto_apply_left hKT.symm t
        rw [← ht, hpow k t.val, hk]; simp
      have hTlt : Module.finrank K T < d := by
        have hadd := Submodule.finrank_add_eq_of_isCompl hKT
        omega
      rw [htrK, ih (Module.finrank K T) hTlt rfl fT k hfTk, add_zero]

lemma fitting_isComplK {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f : V →ₗ[K] V) {N : ℕ} (hN : Module.finrank K V ≤ N) :
    IsCompl (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N)) := by
  have hmono : ∀ m : ℕ, LinearMap.ker (f ^ m) ≤ LinearMap.ker (f ^ (m + 1)) := by
    intro m x hx; rw [LinearMap.mem_ker] at hx ⊢; rw [end_pow_succ_applyK, hx, map_zero]
  have hstab : ∀ m : ℕ, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) →
      ∀ r : ℕ, LinearMap.ker (f ^ (m + r)) = LinearMap.ker (f ^ m) := by
    intro m hm r; induction r with
    | zero => simp
    | succ r ihr =>
      apply le_antisymm
      · intro x hx; rw [LinearMap.mem_ker] at hx
        have hfx : f x ∈ LinearMap.ker (f ^ (m + r)) := by
          rw [LinearMap.mem_ker]
          have : (f ^ (m + r)) (f x) = (f ^ (m + (r + 1))) x := by
            rw [← end_pow_succ_apply_rightK]; congr 1
          rw [this, hx]
        rw [ihr] at hfx
        have hx1 : x ∈ LinearMap.ker (f ^ (m + 1)) := by
          rw [LinearMap.mem_ker, end_pow_succ_apply_rightK]; exact hfx
        rwa [← hm] at hx1
      · intro x hx; rw [← ihr] at hx; exact hmono (m + r) hx
  have hex : ∃ m ≤ Module.finrank K V, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) := by
    by_contra hno; push Not at hno
    have hstrict : ∀ m ≤ Module.finrank K V + 1, m ≤ Module.finrank K (LinearMap.ker (f ^ m)) := by
      intro m; induction m with
      | zero => intro _; omega
      | succ m ihm =>
        intro hm
        have hle := ihm (by omega)
        have hlt : LinearMap.ker (f ^ m) < LinearMap.ker (f ^ (m + 1)) :=
          lt_of_le_of_ne (hmono m) (hno m (by omega))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt
        omega
    have hbig := hstrict (Module.finrank K V + 1) le_rfl
    have hleV := Submodule.finrank_le (LinearMap.ker (f ^ (Module.finrank K V + 1)))
    omega
  rcases hex with ⟨m, hmle, hm⟩
  have hker2N : LinearMap.ker (f ^ (N + N)) = LinearMap.ker (f ^ N) := by
    have h1 := hstab m hm (N - m)
    have h2 := hstab m hm (N + N - m)
    rw [show m + (N - m) = N by omega] at h1
    rw [show m + (N + N - m) = N + N by omega] at h2
    rw [h2, h1]
  have hdisj : Disjoint (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    have hx2 : x ∈ LinearMap.ker (f ^ (N + N)) := by rw [LinearMap.mem_ker, pow_add]; exact hx
    rwa [hker2N] at hx2
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N))
  have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ N)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h1
  omega

/-! #### Anchored Weighted Grid Representations & `anchoredGrid_trace_eq_of_unitWalk` -/

/-- A finite weighted directed multigraph (quiver) with edge weights in `{0, 1}` (`Bool`). -/
structure GridQuiver where
  V : Type
  [instFintypeV : Fintype V]
  [instDecidableEqV : DecidableEq V]
  Edge : Type
  src : Edge → V
  dst : Edge → V
  wt : Edge → Bool

attribute [instance] GridQuiver.instFintypeV GridQuiver.instDecidableEqV

def wtNat (b : Bool) : ℕ := if b then 1 else 0
def wtInt (b : Bool) : ℤ := if b then 1 else 0

/-- Signed walk in a `GridQuiver`, tracking cumulative signed weight `w : ℤ`. -/
inductive GridWalk (Q : GridQuiver) : Q.V → Q.V → ℤ → Prop
  | nil (u : Q.V) : GridWalk Q u u 0
  | fwd (e : Q.Edge) {x : Q.V} {w : ℤ} :
      GridWalk Q (Q.dst e) x w → GridWalk Q (Q.src e) x (wtInt (Q.wt e) + w)
  | bwd (e : Q.Edge) {x : Q.V} {w : ℤ} :
      GridWalk Q (Q.src e) x w → GridWalk Q (Q.dst e) x (-wtInt (Q.wt e) + w)

lemma GridWalk.trans {Q : GridQuiver} {u v x : Q.V} {w₁ w₂ : ℤ}
    (h₁ : GridWalk Q u v w₁) (h₂ : GridWalk Q v x w₂) :
    GridWalk Q u x (w₁ + w₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | fwd e _ ih => rw [add_assoc]; exact GridWalk.fwd e (ih h₂)
  | bwd e _ ih => rw [add_assoc]; exact GridWalk.bwd e (ih h₂)

lemma GridWalk.symm {Q : GridQuiver} {u v : Q.V} {w : ℤ} (h : GridWalk Q u v w) :
    GridWalk Q v u (-w) := by
  induction h with
  | nil u => simpa using GridWalk.nil u
  | fwd e _ ih =>
    have h1 := GridWalk.trans ih (GridWalk.bwd e (GridWalk.nil _))
    convert h1 using 1; ring
  | bwd e _ ih =>
    have h1 := GridWalk.trans ih (GridWalk.fwd e (GridWalk.nil _))
    convert h1 using 1; ring

lemma GridWalk.zsmul {Q : GridQuiver} {u : Q.V} {w : ℤ} (h : GridWalk Q u u w) (k : ℤ) :
    GridWalk Q u u (k * w) := by
  have hnat : ∀ n : ℕ, GridWalk Q u u ((n : ℤ) * w) := by
    intro n; induction n with
    | zero => simpa using GridWalk.nil u
    | succ n ih =>
      have := GridWalk.trans h ih
      convert this using 1; push_cast; ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n
  · have := (hnat n).symm
    convert this using 1; ring

/-- Existence of a closed signed walk of total weight `1` in `Q`. -/
def HasUnitSignedWalk (Q : GridQuiver) : Prop :=
  ∃ u : Q.V, GridWalk Q u u 1

/-- An anchored weighted grid representation over ANY field `K` (`12c.md`):
shares the finite-dimensional coordinate spaces `Space u` while each model carries its own
anchor space `Anchor`, monodromy `T : Anchor →ₗ[K] Anchor`, forward/return factorizations
`P u`, `Qmap u` with `Qmap u ∘ P u = T`, and edge operators `F e`. -/
structure AnchoredGridRep (K : Type) [Field K] (Q : GridQuiver)
    (Space : Q.V → Type) [∀ u, AddCommGroup (Space u)]
    [∀ u, Module K (Space u)] [∀ u, Module.Finite K (Space u)] where
  Anchor : Type
  [instAddCommGroup : AddCommGroup Anchor]
  [instModule : Module K Anchor]
  [instFinite : Module.Finite K Anchor]
  T : Anchor →ₗ[K] Anchor
  P : ∀ u : Q.V, Anchor →ₗ[K] Space u
  Qmap : ∀ u : Q.V, Space u →ₗ[K] Anchor
  F : ∀ e : Q.Edge, Space (Q.src e) →ₗ[K] Space (Q.dst e)
  QP_eq : ∀ u : Q.V, (Qmap u).comp (P u) = T
  FP_eq : ∀ e : Q.Edge, (F e).comp (P (Q.src e)) = (P (Q.dst e)).comp (T ^ wtNat (Q.wt e))
  QF_eq : ∀ e : Q.Edge, (Qmap (Q.dst e)).comp (F e) = (T ^ wtNat (Q.wt e)).comp (Qmap (Q.src e))
  F_wt1 : ∀ e : Q.Edge, Q.wt e = true → F e = (P (Q.dst e)).comp (Qmap (Q.src e))

attribute [instance] AnchoredGridRep.instAddCommGroup AnchoredGridRep.instModule AnchoredGridRep.instFinite

private lemma basisTraceK_eq_fitting_regular {K ι V : Type*} [Field K] [Fintype ι]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (b : Module.Basis ι K V) (T : V →ₗ[K] V) (N : ℕ) (hN : Module.finrank K V ≤ N)
    (MR : LinearMap.range (T ^ N) ≃ₗ[K] LinearMap.range (T ^ N))
    (hMR : ∀ x, (MR x).val = T x.val) :
    basisTraceK b T = basisTraceK (Module.finBasis K (LinearMap.range (T ^ N))) MR.toLinearMap := by
  have hF := fitting_isComplK T hN
  have hUinv : ∀ v ∈ LinearMap.range (T ^ N), T v ∈ LinearMap.range (T ^ N) := by
    rintro _ ⟨z, rfl⟩; exact ⟨T z, by rw [← end_pow_succ_applyK, ← end_pow_succ_apply_rightK]⟩
  rw [basisTraceK_add_of_isCompl b hF T hUinv]
  let Rnil := LinearMap.ker (T ^ N)
  let Rinv := LinearMap.range (T ^ N)
  let πN : V →ₗ[K] Rnil := Rnil.projectionOnto Rinv hF.symm
  let fN : Rnil →ₗ[K] Rnil := πN.comp (T.comp Rnil.subtype)
  have hfN_eq : ∀ v : Rnil, (fN v).val = T v.val := by
    intro v
    have hv : T v.val ∈ Rnil := by
      rw [LinearMap.mem_ker]
      have : (T ^ N) (T v.val) = T ((T ^ N) v.val) := by
        rw [← end_pow_succ_apply_rightK, ← end_pow_succ_applyK]
      rw [this, LinearMap.mem_ker.mp v.2, map_zero]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hF.symm ⟨_, hv⟩)
  have hfN_pow : ∀ m : ℕ, ∀ v : Rnil, ((fN ^ m) v).val = (T ^ m) v.val := by
    intro m; induction m with
    | zero => intro v; rfl
    | succ m ihm => intro v; rw [end_pow_succ_applyK, end_pow_succ_applyK, hfN_eq, ihm]
  have hfN_nil : fN ^ N = 0 := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    rw [hfN_pow N v, LinearMap.mem_ker.mp v.2]; rfl
  rw [basisTraceK_nilpotent_eq_zero (Module.finrank K Rnil) rfl fN N hfN_nil, add_zero]
  have hEqR : T.restrict (fun u hu => hUinv u hu) = MR.toLinearMap := by
    apply LinearMap.ext; intro x; exact Subtype.ext (hMR x).symm
  rw [hEqR]

/-- **HEADLINE THEOREM 3A (`anchoredGrid_trace_eq_of_unitWalk`):**
Over **ANY field `K`**, for any two `AnchoredGridRep K Q Space` models `A, B` (with arbitrary
singular / rectangular maps and arbitrary finite dimensions!) sharing identical edge operators
`∀ e, A.F e = B.F e`, if `Q` contains a closed signed walk of total weight `1` (`HasUnitSignedWalk Q`),
then `basisTraceK bA A.T = basisTraceK bB B.T`! -/
theorem anchoredGrid_trace_eq_of_unitWalk {K : Type} [Field K] {Q : GridQuiver}
    {Space : Q.V → Type} [∀ u, AddCommGroup (Space u)]
    [∀ u, Module K (Space u)] [∀ u, Module.Finite K (Space u)]
    (A B : AnchoredGridRep K Q Space)
    (hF : ∀ e : Q.Edge, A.F e = B.F e)
    (hw : HasUnitSignedWalk Q)
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (bA : Module.Basis ιA K A.Anchor) (bB : Module.Basis ιB K B.Anchor) :
    basisTraceK bA A.T = basisTraceK bB B.T := by
  rcases hw with ⟨u₀, hWalk₀⟩
  -- Uniform Fitting stabilization exponent `N ≥ 1` above all anchor & vertex dimensions!
  let N : ℕ := max (Module.finrank K A.Anchor) (Module.finrank K B.Anchor) +
      (∑ u : Q.V, Module.finrank K (Space u)) + 1
  have hN_pos : 1 ≤ N := by omega
  have hN_A : Module.finrank K A.Anchor ≤ N := by dsimp only [N]; omega
  have hN_B : Module.finrank K B.Anchor ≤ N := by dsimp only [N]; omega
  have hN_V : ∀ u : Q.V, Module.finrank K (Space u) ≤ N := fun u => by
    have hle : Module.finrank K (Space u) ≤ ∑ v : Q.V, Module.finrank K (Space v) :=
      Finset.single_le_sum (f := fun v => Module.finrank K (Space v)) (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
    dsimp only [N]; omega
  -- Vertex endomorphisms `Tu R u := P u ∘ Qmap u` and their basic identities:
  let Tu (R : AnchoredGridRep K Q Space) (u : Q.V) : Space u →ₗ[K] Space u := (R.P u).comp (R.Qmap u)
  have hTu_pow_P : ∀ (R : AnchoredGridRep K Q Space) (u : Q.V) (m : ℕ) (x : R.Anchor),
      ((Tu R u) ^ m) (R.P u x) = R.P u ((R.T ^ m) x) := by
    intro R u m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [end_pow_succ_applyK, end_pow_succ_applyK, ih]
      change R.P u (R.Qmap u (R.P u ((R.T ^ m) x))) = R.P u (R.T ((R.T ^ m) x))
      have hqp := LinearMap.congr_fun (R.QP_eq u) ((R.T ^ m) x)
      simpa using congrArg (R.P u) hqp
  have hQ_Tu_pow : ∀ (R : AnchoredGridRep K Q Space) (u : Q.V) (m : ℕ) (x : Space u),
      R.Qmap u (((Tu R u) ^ m) x) = (R.T ^ m) (R.Qmap u x) := by
    intro R u m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [end_pow_succ_applyK, end_pow_succ_applyK, ← ih]
      have hqp := LinearMap.congr_fun (R.QP_eq u) (R.Qmap u (((Tu R u) ^ m) x))
      simpa [Tu] using hqp
  have hTu_pow_succ : ∀ (R : AnchoredGridRep K Q Space) (u : Q.V) (m : ℕ) (x : Space u),
      ((Tu R u) ^ (m + 1)) x = R.P u ((R.T ^ m) (R.Qmap u x)) := by
    intro R u m x
    rw [end_pow_succ_apply_rightK, show Tu R u x = R.P u (R.Qmap u x) from rfl, hTu_pow_P]
  have hF_comm_Tu : ∀ (R : AnchoredGridRep K Q Space) (e : Q.Edge) (x : Space (Q.src e)),
      R.F e (Tu R (Q.src e) x) = Tu R (Q.dst e) (R.F e x) := by
    intro R e x
    have h1 := LinearMap.congr_fun (R.FP_eq e) (R.Qmap (Q.src e) x)
    have h2 := LinearMap.congr_fun (R.QF_eq e) x
    simp only [LinearMap.comp_apply] at h1 h2
    change R.F e (R.P (Q.src e) (R.Qmap (Q.src e) x)) = R.P (Q.dst e) (R.Qmap (Q.dst e) (R.F e x))
    rw [h1, h2]
  have hF_comm_TuPow : ∀ (R : AnchoredGridRep K Q Space) (e : Q.Edge) (m : ℕ) (x : Space (Q.src e)),
      R.F e (((Tu R (Q.src e)) ^ m) x) = ((Tu R (Q.dst e)) ^ m) (R.F e x) := by
    intro R e m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x; rw [end_pow_succ_applyK, end_pow_succ_applyK, hF_comm_Tu, ih]
  -- Regular/nilpotent Fitting structure for any model `R` with `finrank R.Anchor ≤ N`:
  have hModelStruct : ∀ (R : AnchoredGridRep K Q Space) (_ : Module.finrank K R.Anchor ≤ N),
      let Ranc := LinearMap.range (R.T ^ N)
      let Ru (u : Q.V) := LinearMap.range ((Tu R u) ^ N)
      let Nu (u : Q.V) := LinearMap.ker ((Tu R u) ^ N)
      (∀ x ∈ Ranc, R.T x ∈ Ranc) ∧
      (∀ x ∈ Ranc, R.T x = 0 → x = 0) ∧
      (∀ y ∈ Ranc, ∃ x ∈ Ranc, R.T x = y) ∧
      (∀ u, ∀ x ∈ Ranc, R.P u x ∈ Ru u) ∧
      (∀ u, ∀ x ∈ Ranc, R.P u x = 0 → x = 0) ∧
      (∀ u, ∀ y ∈ Ru u, ∃ x ∈ Ranc, R.P u x = y) ∧
      (∀ e : Q.Edge, ∀ x ∈ Ru (Q.src e), R.F e x ∈ Ru (Q.dst e)) ∧
      (∀ e : Q.Edge, ∀ x ∈ Nu (Q.src e), R.F e x ∈ Nu (Q.dst e)) ∧
      (∀ e : Q.Edge, ∀ x ∈ Ru (Q.src e), R.F e x = 0 → x = 0) ∧
      (∀ e : Q.Edge, ∀ y ∈ Ru (Q.dst e), ∃ x ∈ Ru (Q.src e), R.F e x = y) := by
    intro R hNR Ranc Ru Nu
    have hFA := fitting_isComplK R.T hNR
    have hTinv : ∀ x ∈ Ranc, R.T x ∈ Ranc := by
      rintro _ ⟨z, rfl⟩; exact ⟨R.T z, by rw [← end_pow_succ_applyK, ← end_pow_succ_apply_rightK]⟩
    have hTinj : ∀ x ∈ Ranc, R.T x = 0 → x = 0 := by
      intro x hx h0
      have hxN : x ∈ LinearMap.ker (R.T ^ N) := by
        rw [LinearMap.mem_ker, show N = (N - 1) + 1 by omega, end_pow_succ_apply_rightK, h0, map_zero]
      exact Submodule.disjoint_def.mp hFA.disjoint x hx hxN
    have hTsurj : ∀ y ∈ Ranc, ∃ x ∈ Ranc, R.T x = y := by
      let fR := R.T.restrict (fun x hx => hTinv x hx)
      have hfInj : Function.Injective fR := by
        rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ h0
        exact Subtype.ext (hTinj x hx (congrArg Subtype.val h0))
      intro y hy
      rcases (LinearMap.injective_iff_surjective.mp hfInj) ⟨y, hy⟩ with ⟨⟨x, hx⟩, heq⟩
      exact ⟨x, hx, congrArg Subtype.val heq⟩
    have hPmap : ∀ u, ∀ x ∈ Ranc, R.P u x ∈ Ru u := by
      rintro u _ ⟨z, rfl⟩; exact ⟨R.P u z, hTu_pow_P R u N z⟩
    have hPinj : ∀ u, ∀ x ∈ Ranc, R.P u x = 0 → x = 0 := by
      intro u x hx h0
      apply hTinj x hx
      have hqp := LinearMap.congr_fun (R.QP_eq u) x
      simp only [LinearMap.comp_apply] at hqp
      rw [← hqp, h0, map_zero]
    have hPsurj : ∀ u, ∀ y ∈ Ru u, ∃ x ∈ Ranc, R.P u x = y := by
      intro u y hy
      -- `Tu R u` is injective on `Ru u`, hence surjective on `Ru u`, so `y = Tu R u y' = (Tu R u)^(N+1) z'`!
      have hFu := fitting_isComplK (Tu R u) (hN_V u)
      have hTuInv : ∀ v ∈ Ru u, Tu R u v ∈ Ru u := by
        rintro _ ⟨z, rfl⟩; exact ⟨Tu R u z, by rw [← end_pow_succ_applyK, ← end_pow_succ_apply_rightK]⟩
      have hTuInj : ∀ v ∈ Ru u, Tu R u v = 0 → v = 0 := by
        intro v hv h0
        have hvN : v ∈ Nu u := by
          rw [LinearMap.mem_ker, show N = (N - 1) + 1 by omega, end_pow_succ_apply_rightK, h0, map_zero]
        exact Submodule.disjoint_def.mp hFu.disjoint v hv hvN
      let gR := (Tu R u).restrict (fun v hv => hTuInv v hv)
      have hgInj : Function.Injective gR := by
        rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0
        exact Subtype.ext (hTuInj v hv (congrArg Subtype.val h0))
      rcases (LinearMap.injective_iff_surjective.mp hgInj) ⟨y, hy⟩ with ⟨⟨v, ⟨z, rfl⟩⟩, hgy⟩
      refine ⟨(R.T ^ N) (R.Qmap u z), ⟨R.Qmap u z, rfl⟩, ?_⟩
      have h1 : Tu R u (((Tu R u) ^ N) z) = y := congrArg Subtype.val hgy
      rw [← end_pow_succ_applyK, hTu_pow_succ] at h1
      exact h1
    have hFR : ∀ e : Q.Edge, ∀ x ∈ Ru (Q.src e), R.F e x ∈ Ru (Q.dst e) := by
      rintro e _ ⟨z, rfl⟩; exact ⟨R.F e z, (hF_comm_TuPow R e N z).symm⟩
    have hFN : ∀ e : Q.Edge, ∀ x ∈ Nu (Q.src e), R.F e x ∈ Nu (Q.dst e) := by
      intro e x hx; rw [LinearMap.mem_ker] at hx ⊢
      rw [← hF_comm_TuPow R e N x, hx, map_zero]
    have hFInj : ∀ e : Q.Edge, ∀ x ∈ Ru (Q.src e), R.F e x = 0 → x = 0 := by
      intro e x hx h0
      rcases hPsurj (Q.src e) x hx with ⟨a, ha, rfl⟩
      have hFP := LinearMap.congr_fun (R.FP_eq e) a
      simp only [LinearMap.comp_apply] at hFP
      rw [h0] at hFP
      have hTw : (R.T ^ wtNat (Q.wt e)) a ∈ Ranc := by
        cases Q.wt e
        · simpa [wtNat] using ha
        · simpa [wtNat] using hTinv a ha
      have hTw0 : (R.T ^ wtNat (Q.wt e)) a = 0 := hPinj (Q.dst e) _ hTw hFP.symm
      have ha0 : a = 0 := by
        cases hw : Q.wt e
        · simpa [wtNat, hw] using hTw0
        · rw [hw] at hTw0; exact hTinj a ha (by simpa [wtNat] using hTw0)
      rw [ha0, map_zero]
    have hFSurj : ∀ e : Q.Edge, ∀ y ∈ Ru (Q.dst e), ∃ x ∈ Ru (Q.src e), R.F e x = y := by
      intro e y hy
      rcases hPsurj (Q.dst e) y hy with ⟨b, hb, rfl⟩
      have hexA : ∃ a ∈ Ranc, (R.T ^ wtNat (Q.wt e)) a = b := by
        cases hw : Q.wt e
        · exact ⟨b, hb, by simp [wtNat]⟩
        · rcases hTsurj b hb with ⟨a, ha, hab⟩; exact ⟨a, ha, by simpa [wtNat] using hab⟩
      rcases hexA with ⟨a, ha, hab⟩
      refine ⟨R.P (Q.src e) a, hPmap (Q.src e) a ha, ?_⟩
      have hFP := LinearMap.congr_fun (R.FP_eq e) a
      simp only [LinearMap.comp_apply] at hFP
      rw [hFP, hab]
    exact ⟨hTinv, hTinj, hTsurj, hPmap, hPinj, hPsurj, hFR, hFN, hFInj, hFSurj⟩
  -- **CORE NILPOTENCY-DEPTH TELESCOPE (`12c.md`):**
  -- For any two models `(R1, R2)` with `R1.F = R2.F`, `Ru R1 u₀ ⊓ Nu R2 u₀ = ⊥`!
  have hDisjCross : ∀ (R1 R2 : AnchoredGridRep K Q Space)
      (_ : Module.finrank K R1.Anchor ≤ N) (_ : Module.finrank K R2.Anchor ≤ N)
      (_ : ∀ e : Q.Edge, R1.F e = R2.F e),
      LinearMap.range ((Tu R1 u₀) ^ N) ⊓ LinearMap.ker ((Tu R2 u₀) ^ N) = ⊥ := by
    intro R1 R2 hN1 hN2 hEqF
    rcases hModelStruct R1 hN1 with ⟨_, _, _, _, _, _, hFR1, _, hFInj1, hFSurj1⟩
    rcases hModelStruct R2 hN2 with ⟨_, _, _, _, _, _, hFR2, hFN2, hFInj2, _⟩
    let W (u : Q.V) : Submodule K (Space u) :=
      LinearMap.range ((Tu R1 u) ^ N) ⊓ LinearMap.ker ((Tu R2 u) ^ N)
    -- Every edge `e : u → v` maps `W u` bijectively onto `W v` AND shifts `R2.T`-depth of `R2.Qmap` by `wt e`!
    have hStepW : ∀ e : Q.Edge,
        (∀ x ∈ W (Q.src e),
          R1.F e x ∈ W (Q.dst e) ∧
          (x ≠ 0 → R1.F e x ≠ 0) ∧
          (∀ k : ℕ, (R2.T ^ k) (R2.Qmap (Q.dst e) (R1.F e x)) =
            (R2.T ^ (k + wtNat (Q.wt e))) (R2.Qmap (Q.src e) x))) ∧
        (∀ y ∈ W (Q.dst e), ∃ x ∈ W (Q.src e), R1.F e x = y) := by
      intro e
      constructor
      · intro x hx
        refine ⟨⟨hFR1 e x hx.1, by rw [hEqF e]; exact hFN2 e x hx.2⟩,
          fun hnz h0 => hnz (hFInj1 e x hx.1 h0), fun k => ?_⟩
        rw [hEqF e]
        have hQF := LinearMap.congr_fun (R2.QF_eq e) x
        simp only [LinearMap.comp_apply] at hQF
        rw [hQF]
        change ((R2.T ^ k) * (R2.T ^ wtNat (Q.wt e))) (R2.Qmap (Q.src e) x) = _
        rw [← pow_add]
      · intro y hy
        rcases hFSurj1 e y hy.1 with ⟨x, hxR1, hxy⟩
        have hF2 := fitting_isComplK (Tu R2 (Q.src e)) (hN_V (Q.src e))
        let πI := (LinearMap.range ((Tu R2 (Q.src e)) ^ N)).projectionOnto
          (LinearMap.ker ((Tu R2 (Q.src e)) ^ N)) hF2
        let πK := (LinearMap.ker ((Tu R2 (Q.src e)) ^ N)).projectionOnto
          (LinearMap.range ((Tu R2 (Q.src e)) ^ N)) hF2.symm
        have hxDec : x = (πI x).val + (πK x).val := (isCompl_proj_addK hF2 x).symm
        have hIm0 : R2.F e (πI x).val = 0 := by
          have h1 : R2.F e (πI x).val ∈ LinearMap.range ((Tu R2 (Q.dst e)) ^ N) :=
            hFR2 e _ (πI x).2
          have h2 : R2.F e (πK x).val ∈ LinearMap.ker ((Tu R2 (Q.dst e)) ^ N) :=
            hFN2 e _ (πK x).2
          have hsum : R2.F e (πI x).val + R2.F e (πK x).val = y := by
            rw [← map_add, ← hxDec, ← hEqF e, hxy]
          have hInKer : R2.F e (πI x).val ∈ LinearMap.ker ((Tu R2 (Q.dst e)) ^ N) := by
            rw [eq_sub_of_add_eq hsum]; exact Submodule.sub_mem _ hy.2 h2
          exact Submodule.disjoint_def.mp (fitting_isComplK (Tu R2 (Q.dst e)) (hN_V (Q.dst e))).disjoint
            _ h1 hInKer
        have hπI0 : (πI x).val = 0 := hFInj2 e _ (πI x).2 hIm0
        have hxK : x ∈ LinearMap.ker ((Tu R2 (Q.src e)) ^ N) := by
          rw [hxDec, hπI0, zero_add]; exact (πK x).2
        exact ⟨x, ⟨hxR1, hxK⟩, hxy⟩
    -- Propagate minimal killing depth `k` of `R2.Qmap u x` under `R2.T` along any `GridWalk`!
    have hWalkDepth : ∀ {u v : Q.V} {w : ℤ}, GridWalk Q u v w →
        ∀ (x₁ : Space u), x₁ ∈ W u → x₁ ≠ 0 →
          ∀ (d₁ : ℕ), (R2.T ^ d₁) (R2.Qmap u x₁) = 0 → (∀ d' < d₁, (R2.T ^ d') (R2.Qmap u x₁) ≠ 0) →
          ∃ (x₂ : Space v) (d₂ : ℕ),
            x₂ ∈ W v ∧ x₂ ≠ 0 ∧
            (R2.T ^ d₂) (R2.Qmap v x₂) = 0 ∧ (∀ d' < d₂, (R2.T ^ d') (R2.Qmap v x₂) ≠ 0) ∧
            (d₂ : ℤ) + w = (d₁ : ℤ) := by
      intro u v w hW
      induction hW with
      | nil u =>
        intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁
        exact ⟨x₁, d₁, hx₁, hnz₁, hd₁, hmin₁, by ring⟩
      | @fwd e x_end w' _ ih =>
        intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁
        have hSt := (hStepW e).1 x₁ hx₁
        set y := R1.F e x₁
        have hynz : y ≠ 0 := hSt.2.1 hnz₁
        cases hwt : Q.wt e
        · -- Weight 0: depth unchanged!
          have hd_y : (R2.T ^ d₁) (R2.Qmap (Q.dst e) y) = 0 := by
            rw [hSt.2.2 d₁, hwt]; simpa [wtNat] using hd₁
          have hmin_y : ∀ d' < d₁, (R2.T ^ d') (R2.Qmap (Q.dst e) y) ≠ 0 := by
            intro d' hd'
            rw [hSt.2.2 d', hwt]; simpa [wtNat] using hmin₁ d' hd'
          rcases ih y hSt.1 hynz d₁ hd_y hmin_y with ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, hbal⟩
          refine ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, ?_⟩
          simp only [wtInt, Bool.false_eq_true, ↓reduceIte]; linarith
        · -- Weight 1: `R2.Qmap u x₁ ≠ 0` (since `R2.F e = R2.P v ∘ R2.Qmap u`), so `d₁ ≥ 1` and depth drops by 1!
          have hQnz : R2.Qmap (Q.src e) x₁ ≠ 0 := by
            intro hq0
            apply hynz
            change R1.F e x₁ = 0
            rw [hEqF e, R2.F_wt1 e hwt]
            simp [hq0]
          have hd1_pos : 1 ≤ d₁ := by
            by_contra h0
            have hd0 : d₁ = 0 := by omega
            subst hd0; exact hQnz (by simpa using hd₁)
          have hd_y : (R2.T ^ (d₁ - 1)) (R2.Qmap (Q.dst e) y) = 0 := by
            rw [hSt.2.2 (d₁ - 1), hwt]
            simpa [wtNat, show d₁ - 1 + 1 = d₁ by omega] using hd₁
          have hmin_y : ∀ d' < d₁ - 1, (R2.T ^ d') (R2.Qmap (Q.dst e) y) ≠ 0 := by
            intro d' hd'
            rw [hSt.2.2 d', hwt]
            simpa [wtNat] using hmin₁ (d' + 1) (by omega)
          rcases ih y hSt.1 hynz (d₁ - 1) hd_y hmin_y with ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, hbal⟩
          refine ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, ?_⟩
          have hsub : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
          simp only [wtInt, ↓reduceIte]; linarith
      | @bwd e x_end w' _ ih =>
        intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁
        rcases (hStepW e).2 x₁ hx₁ with ⟨x_mid, hx_mid, hmap⟩
        have hSt := (hStepW e).1 x_mid hx_mid
        have hmid_nz : x_mid ≠ 0 := by
          intro h0; rw [h0, map_zero] at hmap; exact hnz₁ hmap.symm
        cases hwt : Q.wt e
        · -- Weight 0: depth unchanged!
          have hd_m : (R2.T ^ d₁) (R2.Qmap (Q.src e) x_mid) = 0 := by
            have h := hSt.2.2 d₁; rw [hmap, hwt] at h
            simpa [wtNat] using h.symm.trans hd₁
          have hmin_m : ∀ d' < d₁, (R2.T ^ d') (R2.Qmap (Q.src e) x_mid) ≠ 0 := by
            intro d' hd'
            have h := hSt.2.2 d'; rw [hmap, hwt] at h
            simpa [wtNat] using (h.symm ▸ hmin₁ d' hd')
          rcases ih x_mid hx_mid hmid_nz d₁ hd_m hmin_m with ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, hbal⟩
          refine ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, ?_⟩
          simp only [wtInt, Bool.false_eq_true, ↓reduceIte]; linarith
        · -- Weight 1: `R2.Qmap u x_mid ≠ 0` and depth increases by 1!
          have hQnz : R2.Qmap (Q.src e) x_mid ≠ 0 := by
            intro hq0
            apply hnz₁
            rw [← hmap, hEqF e, R2.F_wt1 e hwt]
            simp [hq0]
          have hd_m : (R2.T ^ (d₁ + 1)) (R2.Qmap (Q.src e) x_mid) = 0 := by
            have h := hSt.2.2 d₁; rw [hmap, hwt] at h
            simpa [wtNat] using h.symm.trans hd₁
          have hmin_m : ∀ d' < d₁ + 1, (R2.T ^ d') (R2.Qmap (Q.src e) x_mid) ≠ 0 := by
            intro d' hd'
            by_cases hd'0 : d' = 0
            · subst hd'0; simpa using hQnz
            · have h := hSt.2.2 (d' - 1); rw [hmap, hwt] at h
              have hEq : d' - 1 + wtNat true = d' := by simp [wtNat]; omega
              rw [hEq] at h
              exact h.symm ▸ hmin₁ (d' - 1) (by omega)
          rcases ih x_mid hx_mid hmid_nz (d₁ + 1) hd_m hmin_m with ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, hbal⟩
          refine ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, ?_⟩
          push_cast at hbal; simp only [wtInt, ↓reduceIte]; linarith
    -- Conclude `W u₀ = ⊥` by walking `d + 1` times around `hWalk₀`!
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hnz
    have hexD : ∃ d : ℕ, (R2.T ^ d) (R2.Qmap u₀ x) = 0 :=
      ⟨N, by rw [← hQ_Tu_pow R2 u₀ N x, LinearMap.mem_ker.mp hx.2, map_zero]⟩
    let d := Nat.find hexD
    have hd0 : (R2.T ^ d) (R2.Qmap u₀ x) = 0 := Nat.find_spec hexD
    have hdmin : ∀ d' < d, (R2.T ^ d') (R2.Qmap u₀ x) ≠ 0 := fun d' hlt => Nat.find_min hexD hlt
    have hWbig : GridWalk Q u₀ u₀ ((d + 1 : ℕ) : ℤ) := by
      simpa using hWalk₀.zsmul ((d + 1 : ℕ) : ℤ)
    rcases hWalkDepth hWbig x hx hnz d hd0 hdmin with ⟨_, d₂, _, _, _, _, hbal⟩
    push_cast at hbal; omega
  -- Apply `hDisjCross` in BOTH directions (`A, B` and `B, A`)!
  have hD_AB := hDisjCross A B hN_A hN_B hF
  have hD_BA := hDisjCross B A hN_B hN_A (fun e => (hF e).symm)
  let RancA := LinearMap.range (A.T ^ N)
  let RancB := LinearMap.range (B.T ^ N)
  let RuA (u : Q.V) := LinearMap.range ((Tu A u) ^ N)
  let NuA (u : Q.V) := LinearMap.ker ((Tu A u) ^ N)
  let RuB (u : Q.V) := LinearMap.range ((Tu B u) ^ N)
  let NuB (u : Q.V) := LinearMap.ker ((Tu B u) ^ N)
  have hFitA : ∀ u, IsCompl (RuA u) (NuA u) := fun u => fitting_isComplK (Tu A u) (hN_V u)
  have hFitB : ∀ u, IsCompl (RuB u) (NuB u) := fun u => fitting_isComplK (Tu B u) (hN_V u)
  let projB (u : Q.V) : Space u →ₗ[K] RuB u := (RuB u).projectionOnto (NuB u) (hFitB u)
  let projA (u : Q.V) : Space u →ₗ[K] RuA u := (RuA u).projectionOnto (NuA u) (hFitA u)
  have hπB_inj : Function.Injective ((projB u₀).comp (RuA u₀).subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0
    have hvNil : v ∈ NuB u₀ := by
      have hdec := (isCompl_proj_addK (hFitB u₀) v).symm
      have h0' : (((RuB u₀).projectionOnto (NuB u₀) (hFitB u₀)) v).val = 0 := congrArg Subtype.val h0
      rw [h0', zero_add] at hdec
      rw [hdec]; exact ((NuB u₀).projectionOnto (RuB u₀) (hFitB u₀).symm v).2
    have hbot : v ∈ RuA u₀ ⊓ NuB u₀ := ⟨hv, hvNil⟩
    rw [hD_AB, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hπA_inj : Function.Injective ((projA u₀).comp (RuB u₀).subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0
    have hvNil : v ∈ NuA u₀ := by
      have hdec := (isCompl_proj_addK (hFitA u₀) v).symm
      have h0' : (((RuA u₀).projectionOnto (NuA u₀) (hFitA u₀)) v).val = 0 := congrArg Subtype.val h0
      rw [h0', zero_add] at hdec
      rw [hdec]; exact ((NuA u₀).projectionOnto (RuA u₀) (hFitA u₀).symm v).2
    have hbot : v ∈ RuB u₀ ⊓ NuA u₀ := ⟨hv, hvNil⟩
    rw [hD_BA, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hRankEq : Module.finrank K (RuA u₀) = Module.finrank K (RuB u₀) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hπB_inj)
      (LinearMap.finrank_le_finrank_of_injective hπA_inj)
  let eInv : RuA u₀ ≃ₗ[K] RuB u₀ :=
    LinearEquiv.ofBijective ((projB u₀).comp (RuA u₀).subtype)
      ⟨hπB_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRankEq).mp hπB_inj⟩
  -- Build canonical `LinearEquiv`s `φA u : RancA ≃ₗ[K] RuA u`, `φB u : RancB ≃ₗ[K] RuB u`, and `MA, MB`!
  rcases hModelStruct A hN_A with ⟨hTinvA, hTinjA, hTsurjA, hPmapA, hPinjA, hPsurjA, _, _, _, _⟩
  rcases hModelStruct B hN_B with ⟨hTinvB, hTinjB, hTsurjB, hPmapB, hPinjB, hPsurjB, hFRB, hFNB, _, _⟩
  let φA (u : Q.V) : RancA ≃ₗ[K] RuA u :=
    LinearEquiv.ofBijective (((A.P u).comp RancA.subtype).codRestrict (RuA u) (fun x => hPmapA u x.val x.2))
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ h0
          exact Subtype.ext (hPinjA u x hx (congrArg Subtype.val h0)),
       by intro ⟨y, hy⟩; rcases hPsurjA u y hy with ⟨x, hx, hxy⟩
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let φB (u : Q.V) : RancB ≃ₗ[K] RuB u :=
    LinearEquiv.ofBijective (((B.P u).comp RancB.subtype).codRestrict (RuB u) (fun x => hPmapB u x.val x.2))
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ h0
          exact Subtype.ext (hPinjB u x hx (congrArg Subtype.val h0)),
       by intro ⟨y, hy⟩; rcases hPsurjB u y hy with ⟨x, hx, hxy⟩
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let MA : RancA ≃ₗ[K] RancA :=
    LinearEquiv.ofBijective (A.T.restrict (fun x hx => hTinvA x hx))
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ h0; exact Subtype.ext (hTinjA x hx (congrArg Subtype.val h0)),
       by intro ⟨y, hy⟩; rcases hTsurjA y hy with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let MB : RancB ≃ₗ[K] RancB :=
    LinearEquiv.ofBijective (B.T.restrict (fun x hx => hTinvB x hx))
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ h0; exact Subtype.ext (hTinjB x hx (congrArg Subtype.val h0)),
       by intro ⟨y, hy⟩; rcases hTsurjB y hy with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let ψ (u : Q.V) : RancA →ₗ[K] RancB :=
    (φB u).symm.toLinearMap.comp ((projB u).comp ((RuA u).subtype.comp (φA u).toLinearMap))
  have hProjIntertwine : ∀ (e : Q.Edge) (x : Space (Q.src e)),
      (projB (Q.dst e) (A.F e x)).val = B.F e (projB (Q.src e) x).val := by
    intro e x
    rw [hF e]
    have hdec := (isCompl_proj_addK (hFitB (Q.src e)) x).symm
    have hR : B.F e (projB (Q.src e) x).val ∈ RuB (Q.dst e) :=
      hFRB e _ (projB (Q.src e) x).2
    have hK : B.F e ((NuB (Q.src e)).projectionOnto (RuB (Q.src e)) (hFitB (Q.src e)).symm x).val ∈ NuB (Q.dst e) :=
      hFNB e _ ((NuB (Q.src e)).projectionOnto (RuB (Q.src e)) (hFitB (Q.src e)).symm x).2
    have h1 : B.F e x = B.F e (projB (Q.src e) x).val +
        B.F e ((NuB (Q.src e)).projectionOnto (RuB (Q.src e)) (hFitB (Q.src e)).symm x).val := by
      conv_lhs => rw [hdec]
      rw [map_add]
    rw [h1, map_add,
      Submodule.projectionOnto_apply_left (hFitB (Q.dst e)) ⟨_, hR⟩,
      Submodule.projectionOnto_apply_right (hFitB (Q.dst e)) ⟨_, hK⟩, add_zero]
  have hStepFwd : ∀ (e : Q.Edge) (x : RancA),
      ψ (Q.dst e) ((MA ^ wtInt (Q.wt e)) x) = (MB ^ wtInt (Q.wt e)) (ψ (Q.src e) x) := by
    intro e x
    apply (φB (Q.dst e)).injective; apply Subtype.ext
    have hA_val : (φA (Q.dst e) ((MA ^ wtInt (Q.wt e)) x)).val = A.F e (φA (Q.src e) x).val := by
      have hFP := LinearMap.congr_fun (A.FP_eq e) x.val
      simp only [LinearMap.comp_apply] at hFP
      cases hw : Q.wt e
      · rw [hw] at hFP
        simp only [wtInt, Bool.false_eq_true, ↓reduceIte, zpow_zero]
        change A.P (Q.dst e) x.val = A.F e (A.P (Q.src e) x.val)
        simpa [wtNat] using hFP.symm
      · rw [hw] at hFP
        simp only [wtInt, ↓reduceIte, zpow_one]
        change A.P (Q.dst e) (A.T x.val) = A.F e (A.P (Q.src e) x.val)
        simpa [wtNat] using hFP.symm
    have hB_val : (φB (Q.dst e) ((MB ^ wtInt (Q.wt e)) (ψ (Q.src e) x))).val =
        B.F e (φB (Q.src e) (ψ (Q.src e) x)).val := by
      have hFP := LinearMap.congr_fun (B.FP_eq e) (ψ (Q.src e) x).val
      simp only [LinearMap.comp_apply] at hFP
      cases hw : Q.wt e
      · rw [hw] at hFP
        simp only [wtInt, Bool.false_eq_true, ↓reduceIte, zpow_zero]
        change B.P (Q.dst e) (ψ (Q.src e) x).val = B.F e (B.P (Q.src e) (ψ (Q.src e) x).val)
        simpa [wtNat] using hFP.symm
      · rw [hw] at hFP
        simp only [wtInt, ↓reduceIte, zpow_one]
        change B.P (Q.dst e) (B.T (ψ (Q.src e) x).val) = B.F e (B.P (Q.src e) (ψ (Q.src e) x).val)
        simpa [wtNat] using hFP.symm
    rw [hB_val]
    dsimp only [ψ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype, LinearEquiv.apply_symm_apply]
    rw [hA_val, hProjIntertwine e (φA (Q.src e) x).val]
  have hWalkConj : ∀ {u v : Q.V} {w : ℤ}, GridWalk Q u v w →
      ∀ x : RancA, ψ v ((MA ^ w) x) = (MB ^ w) (ψ u x) := by
    intro u v w hW
    induction hW with
    | nil u => intro x; simp
    | @fwd e _ w' _ ih =>
      intro x
      have hp1 : (MA ^ (wtInt (Q.wt e) + w')) x = (MA ^ w') ((MA ^ wtInt (Q.wt e)) x) := by
        rw [add_comm, zpow_add]; rfl
      have hp2 : (MB ^ (wtInt (Q.wt e) + w')) (ψ (Q.src e) x) =
          (MB ^ w') ((MB ^ wtInt (Q.wt e)) (ψ (Q.src e) x)) := by
        rw [add_comm, zpow_add]; rfl
      rw [hp1, hp2, ih, hStepFwd e x]
    | @bwd e _ w' _ ih =>
      intro x
      have hBwd : ∀ y : RancA, ψ (Q.src e) ((MA ^ (-wtInt (Q.wt e))) y) =
          (MB ^ (-wtInt (Q.wt e))) (ψ (Q.dst e) y) := by
        intro y
        have h := hStepFwd e ((MA ^ (-wtInt (Q.wt e))) y)
        have h1 : (MA ^ wtInt (Q.wt e)) ((MA ^ (-wtInt (Q.wt e))) y) = y := by
          change ((MA ^ wtInt (Q.wt e)) * (MA ^ (-wtInt (Q.wt e)))) y = y
          rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl
        rw [h1] at h
        have h2 := congrArg (MB ^ (-wtInt (Q.wt e))) h
        have h3 : (MB ^ (-wtInt (Q.wt e))) ((MB ^ wtInt (Q.wt e)) (ψ (Q.src e) ((MA ^ (-wtInt (Q.wt e))) y))) =
            ψ (Q.src e) ((MA ^ (-wtInt (Q.wt e))) y) := by
          change ((MB ^ (-wtInt (Q.wt e))) * (MB ^ wtInt (Q.wt e))) _ = _
          rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
        exact h3.symm.trans h2.symm
      have hp1 : (MA ^ (-wtInt (Q.wt e) + w')) x = (MA ^ w') ((MA ^ (-wtInt (Q.wt e))) x) := by
        rw [add_comm, zpow_add]; rfl
      have hp2 : (MB ^ (-wtInt (Q.wt e) + w')) (ψ (Q.dst e) x) =
          (MB ^ w') ((MB ^ (-wtInt (Q.wt e))) (ψ (Q.dst e) x)) := by
        rw [add_comm, zpow_add]; rfl
      rw [hp1, hp2, ih, hBwd x]
  let e0 : RancA ≃ₗ[K] RancB := (φA u₀).trans (eInv.trans (φB u₀).symm)
  have hConj0 : ∀ x : RancA, e0 (MA x) = MB (e0 x) := by
    intro x
    have h := hWalkConj hWalk₀ x
    simp only [zpow_one] at h
    exact h
  rw [basisTraceK_eq_fitting_regular bA A.T N hN_A MA (fun _ => rfl),
      basisTraceK_eq_fitting_regular bB B.T N hN_B MB (fun _ => rfl)]
  exact basisTraceK_conj (Module.finBasis K RancA) (Module.finBasis K RancB) e0
    MA.toLinearMap MB.toLinearMap hConj0

/-! #### Instantiation on the Unobserved-Hub, Zero-Feedback-Cut `C₃ ∨ C₄` Family (`12c.md`) -/

end AnchoredGridAndC3C4

section C3C4Application

/-- Incidence map for the 6-vertex figure-eight `C₃ ∨ C₄`:
hub `0 = h`, 3-cycle chain `1 = x, 2 = y` (wires `0, 1, 2`), 4-cycle chain `3 = a, 4 = b, 5 = c`
(wires `3, 4, 5, 6`). -/
def c3c4Inc : Fin 6 → Finset (Fin 7)
  | 0 => {0, 2, 3, 6}
  | 1 => {0, 1}
  | 2 => {1, 2}
  | 3 => {3, 4}
  | 4 => {4, 5}
  | 5 => {5, 6}

/-- The 5 hub scopes on `C₃ ∨ C₄` from `12c.md` yielding a weight-1 closed grid walk. -/
def c3c4Prem : Finset (Finset (Fin 6) × Finset (Fin 7)) :=
  { ({0, 1, 3, 4}, {1, 2, 5, 6}),
    ({0, 2, 5},    {0, 1, 3, 5}),
    ({0, 5},       {0, 2, 3, 5}),
    ({0, 1, 3, 5}, {1, 2, 4, 5}),
    ({0, 1, 3},    {1, 2, 4, 6}) }

/-- Augmented with off-hub scopes `{1, 2}` and `{4, 5}`, every wire is internal to some premise
(zero feedback cut, unobserved hub `{0}`). -/
def c3c4PremNoCut : Finset (Finset (Fin 6) × Finset (Fin 7)) :=
  c3c4Prem ∪ { ({1, 2}, {0, 2}), ({4, 5}, {4, 6}) }

/-- The 5-arrow weighted quiver on `Fin 3 × Fin 4` induced by `c3c4Prem`. -/
abbrev c3c4Quiver : GridQuiver where
  V := Fin 3 × Fin 4
  Edge := Fin 5
  src := fun e => match e with
    | 0 => (2, 3) | 1 => (1, 2) | 2 => (2, 2) | 3 => (2, 2) | 4 => (2, 3)
  dst := fun e => match e with
    | 0 => (1, 2) | 1 => (0, 0) | 2 => (0, 0) | 3 => (1, 1) | 4 => (1, 1)
  wt := fun _ => true

lemma c3c4Quiver_hasUnitSignedWalk : HasUnitSignedWalk c3c4Quiver := by
  refine ⟨(2, 3), ?_⟩
  have h := GridWalk.fwd (Q := c3c4Quiver) (0 : Fin 5)
    (GridWalk.fwd (Q := c3c4Quiver) (1 : Fin 5)
      (GridWalk.bwd (Q := c3c4Quiver) (2 : Fin 5)
        (GridWalk.fwd (Q := c3c4Quiver) (3 : Fin 5)
          (GridWalk.bwd (Q := c3c4Quiver) (4 : Fin 5)
            (GridWalk.nil (Q := c3c4Quiver) ((2, 3) : Fin 3 × Fin 4))))))
  simpa [wtInt] using h

private abbrev cutLeg1 : Fin 3 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2

private abbrev cutLeg2 : Fin 4 → Fin 7
  | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6

private abbrev c3c4EdgeOpen : Fin 5 → Finset (Fin 7)
  | 0 => {1, 2, 5, 6} | 1 => {0, 1, 3, 5} | 2 => {0, 2, 3, 5}
  | 3 => {1, 2, 4, 5} | 4 => {1, 2, 4, 6}

private lemma c3c4EdgeOpen_fourth (e : Fin 5) (lv : Fin 7) (hlv : lv ∈ c3c4EdgeOpen e)
    (h1 : lv ≠ cutLeg1 (c3c4Quiver.dst e).1) (h2 : lv ≠ cutLeg1 (c3c4Quiver.src e).1)
    (h3 : lv ≠ cutLeg2 (c3c4Quiver.dst e).2) :
    lv = cutLeg2 (c3c4Quiver.src e).2 := by
  revert hlv h1 h2 h3; fin_cases e <;> fin_cases lv <;> decide

private abbrev c3c4Space (K : Type) (Dom : Fin 7 → Type) (u : Fin 3 × Fin 4) : Type :=
  (Dom (cutLeg1 u.1) × Dom (cutLeg2 u.2)) → K

private lemma mem_c3c4Inc_0 (l : Fin 7) (h : l ∈ c3c4Inc 0) : l = 0 ∨ l = 2 ∨ l = 3 ∨ l = 6 := by
  revert h; fin_cases l <;> decide

private lemma mem_c3c4Inc_1 (l : Fin 7) (h : l ∈ c3c4Inc 1) : l = 0 ∨ l = 1 := by
  revert h; fin_cases l <;> decide

private lemma mem_c3c4Inc_2 (l : Fin 7) (h : l ∈ c3c4Inc 2) : l = 1 ∨ l = 2 := by
  revert h; fin_cases l <;> decide

private lemma mem_c3c4Inc_3 (l : Fin 7) (h : l ∈ c3c4Inc 3) : l = 3 ∨ l = 4 := by
  revert h; fin_cases l <;> decide

private lemma mem_c3c4Inc_4 (l : Fin 7) (h : l ∈ c3c4Inc 4) : l = 4 ∨ l = 5 := by
  revert h; fin_cases l <;> decide

private lemma mem_c3c4Inc_5 (l : Fin 7) (h : l ∈ c3c4Inc 5) : l = 5 ∨ l = 6 := by
  revert h; fin_cases l <;> decide

private abbrev c3c4Mk2 {Dom : Fin 7 → Type} {a b : Fin 7} (_ : a ≠ b) (xa : Dom a) (xb : Dom b) :
    LegAssign Dom {a, b} :=
  fun l => if ha : l.val = a then ha.symm ▸ xa
    else (by have hm : l.val = a ∨ l.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using l.2
             exact hm.resolve_left ha : l.val = b).symm ▸ xb

private abbrev c3c4MkH {Dom : Fin 7 → Type} (x0 : Dom 0) (x2 : Dom 2) (x3 : Dom 3) (x6 : Dom 6) :
    LegAssign Dom (c3c4Inc 0) :=
  fun l =>
    if h0 : l.val = 0 then h0.symm ▸ x0
    else if h2 : l.val = 2 then h2.symm ▸ x2
    else if h3 : l.val = 3 then h3.symm ▸ x3
    else (by have hm : l.val = 0 ∨ l.val = 2 ∨ l.val = 3 ∨ l.val = 6 := by
               simpa only [c3c4Inc, Finset.mem_insert, Finset.mem_singleton] using l.2
             exact ((hm.resolve_left h0).resolve_left h2).resolve_left h3 : l.val = 6).symm ▸ x6

private noncomputable def c3c4MkRep {K : Type} [Field K] {Dom : Fin 7 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (c3c4Inc e)) :
    AnchoredGridRep K c3c4Quiver (c3c4Space K Dom) :=
  let sX (x0 : Dom 0) (x1 : Dom 1) : K := T 1 (c3c4Mk2 (by decide) x0 x1)
  let sY (x1 : Dom 1) (x2 : Dom 2) : K := T 2 (c3c4Mk2 (by decide) x1 x2)
  let sA (x3 : Dom 3) (x4 : Dom 4) : K := T 3 (c3c4Mk2 (by decide) x3 x4)
  let sB (x4 : Dom 4) (x5 : Dom 5) : K := T 4 (c3c4Mk2 (by decide) x4 x5)
  let sC (x5 : Dom 5) (x6 : Dom 6) : K := T 5 (c3c4Mk2 (by decide) x5 x6)
  let sH (x0 : Dom 0) (x2 : Dom 2) (x3 : Dom 3) (x6 : Dom 6) : K := T 0 (c3c4MkH x0 x2 x3 x6)
  let pref1 : ∀ i : Fin 3, Dom 0 → Dom (cutLeg1 i) → K
    | 0 => fun a b => if a = b then 1 else 0
    | 1 => sX
    | 2 => fun a c => ∑ b : Dom 1, sX a b * sY b c
  let suff1 : ∀ i : Fin 3, Dom (cutLeg1 i) → Dom 2 → K
    | 0 => fun a c => ∑ b : Dom 1, sX a b * sY b c
    | 1 => sY
    | 2 => fun a b => if a = b then 1 else 0
  let pref2 : ∀ j : Fin 4, Dom 3 → Dom (cutLeg2 j) → K
    | 0 => fun a b => if a = b then 1 else 0
    | 1 => sA
    | 2 => fun a c => ∑ b : Dom 4, sA a b * sB b c
    | 3 => fun a d => ∑ b : Dom 4, ∑ c : Dom 5, sA a b * sB b c * sC c d
  let suff2 : ∀ j : Fin 4, Dom (cutLeg2 j) → Dom 6 → K
    | 0 => fun a d => ∑ b : Dom 4, ∑ c : Dom 5, sA a b * sB b c * sC c d
    | 1 => fun b d => ∑ c : Dom 5, sB b c * sC c d
    | 2 => sC
    | 3 => fun a b => if a = b then 1 else 0
  let P_op (u : Fin 3 × Fin 4) : c3c4Space K Dom (0, 0) →ₗ[K] c3c4Space K Dom u :=
    { toFun := fun f y => ∑ a1 : Dom 0, ∑ a2 : Dom 3, pref1 u.1 a1 y.1 * pref2 u.2 a2 y.2 * f (a1, a2)
      map_add' := fun f g => by
        funext y; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; ring }
  let Q_op (u : Fin 3 × Fin 4) : c3c4Space K Dom u →ₗ[K] c3c4Space K Dom (0, 0) :=
    { toFun := fun g z => ∑ x1 : Dom (cutLeg1 u.1), ∑ x2 : Dom (cutLeg2 u.2),
        (∑ w1 : Dom 2, ∑ w2 : Dom 6, sH z.1 w1 z.2 w2 * suff1 u.1 x1 w1 * suff2 u.2 x2 w2) * g (x1, x2)
      map_add' := fun f g => by
        funext z; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x1 _; apply Finset.sum_congr rfl; intro x2 _; ring }
  let T_op : c3c4Space K Dom (0, 0) →ₗ[K] c3c4Space K Dom (0, 0) :=
    { toFun := fun f z => ∑ a1 : Dom 0, ∑ a2 : Dom 3,
        (∑ w1 : Dom 2, ∑ w2 : Dom 6, sH z.1 w1 z.2 w2 * suff1 0 a1 w1 * suff2 0 a2 w2) * f (a1, a2)
      map_add' := fun f g => by
        funext z; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; ring }
  have hPS1 : ∀ (i : Fin 3) (a : Dom 0) (w : Dom 2),
      (∑ m : Dom (cutLeg1 i), pref1 i a m * suff1 i m w) = suff1 0 a w := by
    intro i a w; fin_cases i
    · simp [pref1, suff1]
    · rfl
    · simp [pref1, suff1]
  have hPS2 : ∀ (j : Fin 4) (a : Dom 3) (w : Dom 6),
      (∑ m : Dom (cutLeg2 j), pref2 j a m * suff2 j m w) = suff2 0 a w := by
    intro j a w; fin_cases j
    · simp [pref2, suff2]
    · dsimp only [pref2, suff2]; apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    · dsimp only [pref2, suff2]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    · simp [pref2, suff2]
  have hSwap4 : ∀ {α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
      (g : α₁ → α₂ → β₁ → β₂ → K),
      (∑ x1, ∑ x2, ∑ a1, ∑ a2, g x1 x2 a1 a2) = ∑ a1, ∑ a2, ∑ x1, ∑ x2, g x1 x2 a1 a2 := by
    intro α₁ α₂ β₁ β₂ _ _ _ _ g
    calc (∑ x1, ∑ x2, ∑ a1, ∑ a2, g x1 x2 a1 a2)
        = ∑ x1, ∑ a1, ∑ x2, ∑ a2, g x1 x2 a1 a2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a1, ∑ x1, ∑ x2, ∑ a2, g x1 x2 a1 a2 := Finset.sum_comm
      _ = ∑ a1, ∑ x1, ∑ a2, ∑ x2, g x1 x2 a1 a2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a1, ∑ a2, ∑ x1, ∑ x2, g x1 x2 a1 a2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hQP : ∀ u : Fin 3 × Fin 4, (Q_op u).comp (P_op u) = T_op := by
    intro ⟨i, j⟩; apply LinearMap.ext; intro f; funext ⟨z1, z2⟩
    simp only [LinearMap.comp_apply, Q_op, P_op, T_op, LinearMap.coe_mk, AddHom.coe_mk]
    calc (∑ x1 : Dom (cutLeg1 i), ∑ x2 : Dom (cutLeg2 j),
            (∑ w1 : Dom 2, ∑ w2 : Dom 6, sH z1 w1 z2 w2 * suff1 i x1 w1 * suff2 j x2 w2) *
            (∑ a1 : Dom 0, ∑ a2 : Dom 3, pref1 i a1 x1 * pref2 j a2 x2 * f (a1, a2)))
        = ∑ x1 : Dom (cutLeg1 i), ∑ x2 : Dom (cutLeg2 j), ∑ a1 : Dom 0, ∑ a2 : Dom 3,
            (∑ w1 : Dom 2, ∑ w2 : Dom 6, sH z1 w1 z2 w2 * suff1 i x1 w1 * suff2 j x2 w2) *
            (pref1 i a1 x1 * pref2 j a2 x2 * f (a1, a2)) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ a1 : Dom 0, ∑ a2 : Dom 3, ∑ x1 : Dom (cutLeg1 i), ∑ x2 : Dom (cutLeg2 j),
            (∑ w1 : Dom 2, ∑ w2 : Dom 6, sH z1 w1 z2 w2 * suff1 i x1 w1 * suff2 j x2 w2) *
            (pref1 i a1 x1 * pref2 j a2 x2 * f (a1, a2)) := hSwap4 _
      _ = ∑ a1 : Dom 0, ∑ a2 : Dom 3,
            (∑ w1 : Dom 2, ∑ w2 : Dom 6, sH z1 w1 z2 w2 *
              (∑ x1 : Dom (cutLeg1 i), pref1 i a1 x1 * suff1 i x1 w1) *
              (∑ x2 : Dom (cutLeg2 j), pref2 j a2 x2 * suff2 j x2 w2)) * f (a1, a2) := by
          apply Finset.sum_congr rfl; intro a1 _
          apply Finset.sum_congr rfl; intro a2 _
          calc (∑ x1, ∑ x2, (∑ w1, ∑ w2, sH z1 w1 z2 w2 * suff1 i x1 w1 * suff2 j x2 w2) *
                  (pref1 i a1 x1 * pref2 j a2 x2 * f (a1, a2)))
              = ∑ x1, ∑ x2, ∑ w1, ∑ w2,
                  sH z1 w1 z2 w2 * (pref1 i a1 x1 * suff1 i x1 w1) *
                  (pref2 j a2 x2 * suff2 j x2 w2) * f (a1, a2) := by
                apply Finset.sum_congr rfl; intro x1 _
                apply Finset.sum_congr rfl; intro x2 _
                simp_rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro w1 _
                apply Finset.sum_congr rfl; intro w2 _; ring
            _ = ∑ w1, ∑ w2, ∑ x1, ∑ x2,
                  sH z1 w1 z2 w2 * (pref1 i a1 x1 * suff1 i x1 w1) *
                  (pref2 j a2 x2 * suff2 j x2 w2) * f (a1, a2) := hSwap4 _
            _ = (∑ w1, ∑ w2, sH z1 w1 z2 w2 *
                  (∑ x1, pref1 i a1 x1 * suff1 i x1 w1) *
                  (∑ x2, pref2 j a2 x2 * suff2 j x2 w2)) * f (a1, a2) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro w1 _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro w2 _
                conv_rhs => arg 1; arg 1; rw [Finset.mul_sum]
                rw [Finset.sum_mul, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro x1 _
                rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a1 : Dom 0, ∑ a2 : Dom 3,
            (∑ w1 : Dom 2, ∑ w2 : Dom 6, sH z1 w1 z2 w2 * suff1 0 a1 w1 * suff2 0 a2 w2) * f (a1, a2) := by
          simp_rw [hPS1, hPS2]
  { Anchor := c3c4Space K Dom (0, 0)
    T := T_op
    P := P_op
    Qmap := Q_op
    F := fun e => (P_op (c3c4Quiver.dst e)).comp (Q_op (c3c4Quiver.src e))
    QP_eq := hQP
    FP_eq := fun e => by
      change ((P_op (c3c4Quiver.dst e)).comp (Q_op (c3c4Quiver.src e))).comp (P_op (c3c4Quiver.src e)) =
        (P_op (c3c4Quiver.dst e)).comp (T_op ^ 1)
      rw [pow_one, LinearMap.comp_assoc]
      exact congrArg (LinearMap.comp (P_op (c3c4Quiver.dst e))) (hQP (c3c4Quiver.src e))
    QF_eq := fun e => by
      change (Q_op (c3c4Quiver.dst e)).comp ((P_op (c3c4Quiver.dst e)).comp (Q_op (c3c4Quiver.src e))) =
        (T_op ^ 1).comp (Q_op (c3c4Quiver.src e))
      rw [pow_one, ← LinearMap.comp_assoc]
      exact congrArg (fun g => LinearMap.comp g (Q_op (c3c4Quiver.src e))) (hQP (c3c4Quiver.dst e))
    F_wt1 := fun _ _ => rfl }

private lemma c3c4_sum_piSingle {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β → K) (a : α) (b : β) :
    (∑ t1 : α, ∑ t2 : β, f t1 t2 * (Pi.single (M := fun _ : α × β => K) (a, b) (1 : K) (t1, t2))) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same, mul_one]
    · intro t2 _ hne
      simp only [Pi.single_eq_of_ne (show (a, t2) ≠ (a, b) from fun h => hne (Prod.mk.inj h).2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro t1 _ hne; apply Finset.sum_eq_zero; intro t2 _
    simp only [Pi.single_eq_of_ne (show (t1, t2) ≠ (a, b) from fun h => hne (Prod.mk.inj h).1), mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma c3c4MkRep_FEntry_012 {K : Type} [Field K] {Dom : Fin 7 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (c3c4Inc e)) (e : Fin 5) (he : e = 0 ∨ e = 1 ∨ e = 2) :
    ∀ (x1 : Dom (cutLeg1 (c3c4Quiver.src e).1)) (x2 : Dom (cutLeg2 (c3c4Quiver.src e).2))
      (y1 : Dom (cutLeg1 (c3c4Quiver.dst e).1)) (y2 : Dom (cutLeg2 (c3c4Quiver.dst e).2)),
    (c3c4MkRep T).F e (Pi.single (x1, x2) 1) (y1, y2) =
      evalSubTNK c3c4Inc T
        (match e with | 0 => {0, 1, 3, 4} | 1 => {0, 2, 5} | 2 => {0, 5} | 3 => {0, 1, 3, 5} | 4 => {0, 1, 3})
        (c3c4EdgeOpen e)
        (fun l =>
          if h1 : l.val = cutLeg1 (c3c4Quiver.dst e).1 then h1.symm ▸ y1
          else if h2 : l.val = cutLeg1 (c3c4Quiver.src e).1 then h2.symm ▸ x1
          else if h3 : l.val = cutLeg2 (c3c4Quiver.dst e).2 then h3.symm ▸ y2
          else (c3c4EdgeOpen_fourth e l.val l.2 h1 h2 h3).symm ▸ x2) := by
    let mk2 := @c3c4Mk2 Dom
    let mkH := @c3c4MkH Dom
    have hSingle := @c3c4_sum_piSingle K
    rcases he with rfl | rfl | rfl
    · -- `e = 0`: `(2, 3) → (1, 2)`, scope `{0, 1, 3, 4}`, open `{1, 2, 5, 6}`, internal `{0, 3, 4}`!
      intro x1 x2 y1 y2
      dsimp only [c3c4Quiver, cutLeg1, cutLeg2] at x1 x2 y1 y2 ⊢
      dsimp only [c3c4MkRep, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hSingle]
      have hLHS : (∑ a1 : Dom 0, ∑ a2 : Dom 3,
            T 1 (mk2 (by decide) a1 y1) * (∑ b : Dom 4, T 3 (mk2 (by decide) a2 b) * T 4 (mk2 (by decide) b y2)) *
            ∑ w1 : Dom 2, ∑ w2 : Dom 6,
              T 0 (mkH a1 w1 a2 w2) * (if x1 = w1 then 1 else 0) * (if x2 = w2 then 1 else 0)) =
          ∑ a1 : Dom 0, ∑ a2 : Dom 3, ∑ b : Dom 4,
            T 0 (mkH a1 x1 a2 x2) * T 1 (mk2 (by decide) a1 y1) * T 3 (mk2 (by decide) a2 b) * T 4 (mk2 (by decide) b y2) := by
        apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro a2 _
        rw [Finset.sum_eq_single x1]
        · rw [Finset.sum_eq_single x2]
          · simp only [↓reduceIte, mul_one, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b _; ring
          · intro w2 _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ x2) h
        · intro w1 _ hne; apply Finset.sum_eq_zero; intro w2 _; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ x1) h
      rw [hLHS]; symm; unfold evalSubTNK
      have hW : (({0, 1, 3, 4} : Finset (Fin 6)).biUnion c3c4Inc) \ ({1, 2, 5, 6} : Finset (Fin 7)) = {0, 3, 4} := by decide
      let eW : (Dom 0 × Dom 3 × Dom 4) ≃ LegAssign Dom ((({0, 1, 3, 4} : Finset (Fin 6)).biUnion c3c4Inc) \ {1, 2, 5, 6}) :=
        { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
            | 0, _ => p.1 | 3, _ => p.2.1 | 4, _ => p.2.2
            | 1, hl => False.elim ((by decide : (1 : Fin 7) ∉ ({0, 3, 4} : Finset (Fin 7))) (hW ▸ hl))
            | 2, hl => False.elim ((by decide : (2 : Fin 7) ∉ ({0, 3, 4} : Finset (Fin 7))) (hW ▸ hl))
            | 5, hl => False.elim ((by decide : (5 : Fin 7) ∉ ({0, 3, 4} : Finset (Fin 7))) (hW ▸ hl))
            | 6, hl => False.elim ((by decide : (6 : Fin 7) ∉ ({0, 3, 4} : Finset (Fin 7))) (hW ▸ hl))
          invFun := fun w => (w ⟨0, by rw [hW]; decide⟩, w ⟨3, by rw [hW]; decide⟩, w ⟨4, by rw [hW]; decide⟩)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun w => by
            funext ⟨l, hl⟩; rw [hW] at hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> rfl }
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a1 _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a2 _
      apply Finset.sum_congr rfl; intro b _
      let eF : Fin 4 ≃ ({0, 1, 3, 4} : Finset (Fin 6)) :=
        { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩
          invFun := fun ⟨fv, hf⟩ => match fv, hf with
            | 0, _ => 0 | 1, _ => 1 | 3, _ => 2 | 4, _ => 3
            | 2, hf => False.elim ((by decide : (2 : Fin 6) ∉ ({0, 1, 3, 4} : Finset (Fin 6))) hf)
            | 5, hf => False.elim ((by decide : (5 : Fin 6) ∉ ({0, 1, 3, 4} : Finset (Fin 6))) hf)
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨f, hf⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl | rfl <;> rfl }
      rw [← Equiv.prod_comp eF, Fin.prod_univ_four]
      congr 1; congr 1; congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_0 l hl with rfl | rfl | rfl | rfl <;> (dsimp only [eW, mkH, c3c4MkH]; simp)
      · apply congrArg (T 1); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_1 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
      · apply congrArg (T 3); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_3 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
      · apply congrArg (T 4); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_4 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
    · -- `e = 1`: `(1, 2) → (0, 0)`, scope `{0, 2, 5}`, open `{0, 1, 3, 5}`, internal `{2, 6}`!
      intro x1 x2 y1 y2
      dsimp only [c3c4Quiver, cutLeg1, cutLeg2] at x1 x2 y1 y2 ⊢
      dsimp only [c3c4MkRep, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hSingle]
      have hLHS : (∑ a1 : Dom 0, ∑ a2 : Dom 3,
            (if a1 = y1 then (1 : K) else 0) * (if a2 = y2 then (1 : K) else 0) *
            ∑ w1 : Dom 2, ∑ w2 : Dom 6,
              T 0 (mkH a1 w1 a2 w2) * T 2 (mk2 (by decide) x1 w1) * T 5 (mk2 (by decide) x2 w2)) =
          ∑ w1 : Dom 2, ∑ w2 : Dom 6,
            T 0 (mkH y1 w1 y2 w2) * T 2 (mk2 (by decide) x1 w1) * T 5 (mk2 (by decide) x2 w2) := by
        rw [Finset.sum_eq_single y1]
        · rw [Finset.sum_eq_single y2]
          · simp
          · intro a2 _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ y2) h
        · intro a1 _ hne; apply Finset.sum_eq_zero; intro a2 _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ y1) h
      rw [hLHS]; symm; unfold evalSubTNK
      have hW : (({0, 2, 5} : Finset (Fin 6)).biUnion c3c4Inc) \ ({0, 1, 3, 5} : Finset (Fin 7)) = {2, 6} := by decide
      let eW : (Dom 2 × Dom 6) ≃ LegAssign Dom ((({0, 2, 5} : Finset (Fin 6)).biUnion c3c4Inc) \ {0, 1, 3, 5}) :=
        { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
            | 2, _ => p.1 | 6, _ => p.2
            | 0, hl => False.elim ((by decide : (0 : Fin 7) ∉ ({2, 6} : Finset (Fin 7))) (hW ▸ hl))
            | 1, hl => False.elim ((by decide : (1 : Fin 7) ∉ ({2, 6} : Finset (Fin 7))) (hW ▸ hl))
            | 3, hl => False.elim ((by decide : (3 : Fin 7) ∉ ({2, 6} : Finset (Fin 7))) (hW ▸ hl))
            | 4, hl => False.elim ((by decide : (4 : Fin 7) ∉ ({2, 6} : Finset (Fin 7))) (hW ▸ hl))
            | 5, hl => False.elim ((by decide : (5 : Fin 7) ∉ ({2, 6} : Finset (Fin 7))) (hW ▸ hl))
          invFun := fun w => (w ⟨2, by rw [hW]; decide⟩, w ⟨6, by rw [hW]; decide⟩)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun w => by
            funext ⟨l, hl⟩; rw [hW] at hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl <;> rfl }
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro w1 _
      apply Finset.sum_congr rfl; intro w2 _
      let eF : Fin 3 ≃ ({0, 2, 5} : Finset (Fin 6)) :=
        { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨5, by decide⟩
          invFun := fun ⟨fv, hf⟩ => match fv, hf with
            | 0, _ => 0 | 2, _ => 1 | 5, _ => 2
            | 1, hf => False.elim ((by decide : (1 : Fin 6) ∉ ({0, 2, 5} : Finset (Fin 6))) hf)
            | 3, hf => False.elim ((by decide : (3 : Fin 6) ∉ ({0, 2, 5} : Finset (Fin 6))) hf)
            | 4, hf => False.elim ((by decide : (4 : Fin 6) ∉ ({0, 2, 5} : Finset (Fin 6))) hf)
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨f, hf⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl <;> rfl }
      rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
      congr 1; congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_0 l hl with rfl | rfl | rfl | rfl <;> (dsimp only [eW, mkH, c3c4MkH]; simp)
      · apply congrArg (T 2); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_2 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
      · apply congrArg (T 5); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_5 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
    · -- `e = 2`: `(2, 2) → (0, 0)`, scope `{0, 5}`, open `{0, 2, 3, 5}`, internal `{6}`!
      intro x1 x2 y1 y2
      dsimp only [c3c4Quiver, cutLeg1, cutLeg2] at x1 x2 y1 y2 ⊢
      dsimp only [c3c4MkRep, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hSingle]
      have hLHS : (∑ a1 : Dom 0, ∑ a2 : Dom 3,
            (if a1 = y1 then (1 : K) else 0) * (if a2 = y2 then (1 : K) else 0) *
            ∑ w1 : Dom 2, ∑ w2 : Dom 6,
              T 0 (mkH a1 w1 a2 w2) * (if x1 = w1 then 1 else 0) * T 5 (mk2 (by decide) x2 w2)) =
          ∑ w2 : Dom 6, T 0 (mkH y1 x1 y2 w2) * T 5 (mk2 (by decide) x2 w2) := by
        rw [Finset.sum_eq_single y1]
        · rw [Finset.sum_eq_single y2]
          · simp only [↓reduceIte, mul_one, one_mul]
            rw [Finset.sum_eq_single x1]
            · simp
            · intro w1 _ hne; apply Finset.sum_eq_zero; intro w2 _; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ x1) h
          · intro a2 _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ y2) h
        · intro a1 _ hne; apply Finset.sum_eq_zero; intro a2 _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ y1) h
      rw [hLHS]; symm; unfold evalSubTNK
      have hW : (({0, 5} : Finset (Fin 6)).biUnion c3c4Inc) \ ({0, 2, 3, 5} : Finset (Fin 7)) = {6} := by decide
      let eW : Dom 6 ≃ LegAssign Dom ((({0, 5} : Finset (Fin 6)).biUnion c3c4Inc) \ {0, 2, 3, 5}) :=
        { toFun := fun w2 ⟨lv, hl⟩ => match lv, hl with
            | 6, _ => w2
            | 0, hl => False.elim ((by decide : (0 : Fin 7) ∉ ({6} : Finset (Fin 7))) (hW ▸ hl))
            | 1, hl => False.elim ((by decide : (1 : Fin 7) ∉ ({6} : Finset (Fin 7))) (hW ▸ hl))
            | 2, hl => False.elim ((by decide : (2 : Fin 7) ∉ ({6} : Finset (Fin 7))) (hW ▸ hl))
            | 3, hl => False.elim ((by decide : (3 : Fin 7) ∉ ({6} : Finset (Fin 7))) (hW ▸ hl))
            | 4, hl => False.elim ((by decide : (4 : Fin 7) ∉ ({6} : Finset (Fin 7))) (hW ▸ hl))
            | 5, hl => False.elim ((by decide : (5 : Fin 7) ∉ ({6} : Finset (Fin 7))) (hW ▸ hl))
          invFun := fun w => w ⟨6, by rw [hW]; decide⟩
          left_inv := fun _ => rfl
          right_inv := fun w => by funext ⟨l, hl⟩; rw [hW] at hl; have : l = 6 := Finset.mem_singleton.mp hl; subst this; rfl }
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro w2 _
      let eF : Fin 2 ≃ ({0, 5} : Finset (Fin 6)) :=
        { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨5, by decide⟩
          invFun := fun ⟨fv, hf⟩ => match fv, hf with
            | 0, _ => 0 | 5, _ => 1
            | 1, hf => False.elim ((by decide : (1 : Fin 6) ∉ ({0, 5} : Finset (Fin 6))) hf)
            | 2, hf => False.elim ((by decide : (2 : Fin 6) ∉ ({0, 5} : Finset (Fin 6))) hf)
            | 3, hf => False.elim ((by decide : (3 : Fin 6) ∉ ({0, 5} : Finset (Fin 6))) hf)
            | 4, hf => False.elim ((by decide : (4 : Fin 6) ∉ ({0, 5} : Finset (Fin 6))) hf)
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨f, hf⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl <;> rfl }
      rw [← Equiv.prod_comp eF, Fin.prod_univ_two]
      congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_0 l hl with rfl | rfl | rfl | rfl <;> (dsimp only [eW, mkH, c3c4MkH]; simp)
      · apply congrArg (T 5); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_5 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)

private lemma c3c4MkRep_FEntry_34 {K : Type} [Field K] {Dom : Fin 7 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (c3c4Inc e)) (e : Fin 5) (he : e = 3 ∨ e = 4) :
    ∀ (x1 : Dom (cutLeg1 (c3c4Quiver.src e).1)) (x2 : Dom (cutLeg2 (c3c4Quiver.src e).2))
      (y1 : Dom (cutLeg1 (c3c4Quiver.dst e).1)) (y2 : Dom (cutLeg2 (c3c4Quiver.dst e).2)),
    (c3c4MkRep T).F e (Pi.single (x1, x2) 1) (y1, y2) =
      evalSubTNK c3c4Inc T
        (match e with | 0 => {0, 1, 3, 4} | 1 => {0, 2, 5} | 2 => {0, 5} | 3 => {0, 1, 3, 5} | 4 => {0, 1, 3})
        (c3c4EdgeOpen e)
        (fun l =>
          if h1 : l.val = cutLeg1 (c3c4Quiver.dst e).1 then h1.symm ▸ y1
          else if h2 : l.val = cutLeg1 (c3c4Quiver.src e).1 then h2.symm ▸ x1
          else if h3 : l.val = cutLeg2 (c3c4Quiver.dst e).2 then h3.symm ▸ y2
          else (c3c4EdgeOpen_fourth e l.val l.2 h1 h2 h3).symm ▸ x2) := by
    let mk2 := @c3c4Mk2 Dom
    let mkH := @c3c4MkH Dom
    have hSingle := @c3c4_sum_piSingle K
    rcases he with rfl | rfl
    · -- `e = 3`: `(2, 2) → (1, 1)`, scope `{0, 1, 3, 5}`, open `{1, 2, 4, 5}`, internal `{0, 3, 6}`!
      intro x1 x2 y1 y2
      dsimp only [c3c4Quiver, cutLeg1, cutLeg2] at x1 x2 y1 y2 ⊢
      dsimp only [c3c4MkRep, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hSingle]
      have hLHS : (∑ a1 : Dom 0, ∑ a2 : Dom 3,
            T 1 (mk2 (by decide) a1 y1) * T 3 (mk2 (by decide) a2 y2) *
            ∑ w1 : Dom 2, ∑ w2 : Dom 6,
              T 0 (mkH a1 w1 a2 w2) * (if x1 = w1 then 1 else 0) * T 5 (mk2 (by decide) x2 w2)) =
          ∑ a1 : Dom 0, ∑ a2 : Dom 3, ∑ w2 : Dom 6,
            T 0 (mkH a1 x1 a2 w2) * T 1 (mk2 (by decide) a1 y1) * T 3 (mk2 (by decide) a2 y2) * T 5 (mk2 (by decide) x2 w2) := by
        apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro a2 _
        rw [Finset.sum_eq_single x1]
        · simp only [↓reduceIte, mul_one, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w2 _; ring
        · intro w1 _ hne; apply Finset.sum_eq_zero; intro w2 _; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ x1) h
      rw [hLHS]; symm; unfold evalSubTNK
      have hW : (({0, 1, 3, 5} : Finset (Fin 6)).biUnion c3c4Inc) \ ({1, 2, 4, 5} : Finset (Fin 7)) = {0, 3, 6} := by decide
      let eW : (Dom 0 × Dom 3 × Dom 6) ≃ LegAssign Dom ((({0, 1, 3, 5} : Finset (Fin 6)).biUnion c3c4Inc) \ {1, 2, 4, 5}) :=
        { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
            | 0, _ => p.1 | 3, _ => p.2.1 | 6, _ => p.2.2
            | 1, hl => False.elim ((by decide : (1 : Fin 7) ∉ ({0, 3, 6} : Finset (Fin 7))) (hW ▸ hl))
            | 2, hl => False.elim ((by decide : (2 : Fin 7) ∉ ({0, 3, 6} : Finset (Fin 7))) (hW ▸ hl))
            | 4, hl => False.elim ((by decide : (4 : Fin 7) ∉ ({0, 3, 6} : Finset (Fin 7))) (hW ▸ hl))
            | 5, hl => False.elim ((by decide : (5 : Fin 7) ∉ ({0, 3, 6} : Finset (Fin 7))) (hW ▸ hl))
          invFun := fun w => (w ⟨0, by rw [hW]; decide⟩, w ⟨3, by rw [hW]; decide⟩, w ⟨6, by rw [hW]; decide⟩)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun w => by
            funext ⟨l, hl⟩; rw [hW] at hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> rfl }
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a1 _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a2 _
      apply Finset.sum_congr rfl; intro w2 _
      let eF : Fin 4 ≃ ({0, 1, 3, 5} : Finset (Fin 6)) :=
        { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨5, by decide⟩
          invFun := fun ⟨fv, hf⟩ => match fv, hf with
            | 0, _ => 0 | 1, _ => 1 | 3, _ => 2 | 5, _ => 3
            | 2, hf => False.elim ((by decide : (2 : Fin 6) ∉ ({0, 1, 3, 5} : Finset (Fin 6))) hf)
            | 4, hf => False.elim ((by decide : (4 : Fin 6) ∉ ({0, 1, 3, 5} : Finset (Fin 6))) hf)
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨f, hf⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl | rfl <;> rfl }
      rw [← Equiv.prod_comp eF, Fin.prod_univ_four]
      congr 1; congr 1; congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_0 l hl with rfl | rfl | rfl | rfl <;> (dsimp only [eW, mkH, c3c4MkH]; simp)
      · apply congrArg (T 1); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_1 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
      · apply congrArg (T 3); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_3 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
      · apply congrArg (T 5); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_5 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
    · -- `e = 4`: `(2, 3) → (1, 1)`, scope `{0, 1, 3}`, open `{1, 2, 4, 6}`, internal `{0, 3}`!
      intro x1 x2 y1 y2
      dsimp only [c3c4Quiver, cutLeg1, cutLeg2] at x1 x2 y1 y2 ⊢
      dsimp only [c3c4MkRep, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hSingle]
      have hLHS : (∑ a1 : Dom 0, ∑ a2 : Dom 3,
            T 1 (mk2 (by decide) a1 y1) * T 3 (mk2 (by decide) a2 y2) *
            ∑ w1 : Dom 2, ∑ w2 : Dom 6,
              T 0 (mkH a1 w1 a2 w2) * (if x1 = w1 then 1 else 0) * (if x2 = w2 then 1 else 0)) =
          ∑ a1 : Dom 0, ∑ a2 : Dom 3,
            T 0 (mkH a1 x1 a2 x2) * T 1 (mk2 (by decide) a1 y1) * T 3 (mk2 (by decide) a2 y2) := by
        apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro a2 _
        rw [Finset.sum_eq_single x1]
        · rw [Finset.sum_eq_single x2]
          · simp only [↓reduceIte, mul_one]; ring
          · intro w2 _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ x2) h
        · intro w1 _ hne; apply Finset.sum_eq_zero; intro w2 _; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ x1) h
      rw [hLHS]; symm; unfold evalSubTNK
      have hW : (({0, 1, 3} : Finset (Fin 6)).biUnion c3c4Inc) \ ({1, 2, 4, 6} : Finset (Fin 7)) = {0, 3} := by decide
      let eW : (Dom 0 × Dom 3) ≃ LegAssign Dom ((({0, 1, 3} : Finset (Fin 6)).biUnion c3c4Inc) \ {1, 2, 4, 6}) :=
        { toFun := fun p ⟨lv, hl⟩ => match lv, hl with
            | 0, _ => p.1 | 3, _ => p.2
            | 1, hl => False.elim ((by decide : (1 : Fin 7) ∉ ({0, 3} : Finset (Fin 7))) (hW ▸ hl))
            | 2, hl => False.elim ((by decide : (2 : Fin 7) ∉ ({0, 3} : Finset (Fin 7))) (hW ▸ hl))
            | 4, hl => False.elim ((by decide : (4 : Fin 7) ∉ ({0, 3} : Finset (Fin 7))) (hW ▸ hl))
            | 5, hl => False.elim ((by decide : (5 : Fin 7) ∉ ({0, 3} : Finset (Fin 7))) (hW ▸ hl))
            | 6, hl => False.elim ((by decide : (6 : Fin 7) ∉ ({0, 3} : Finset (Fin 7))) (hW ▸ hl))
          invFun := fun w => (w ⟨0, by rw [hW]; decide⟩, w ⟨3, by rw [hW]; decide⟩)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun w => by
            funext ⟨l, hl⟩; rw [hW] at hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl <;> rfl }
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a1 _
      apply Finset.sum_congr rfl; intro a2 _
      let eF : Fin 3 ≃ ({0, 1, 3} : Finset (Fin 6)) :=
        { toFun := fun i => match i with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩
          invFun := fun ⟨fv, hf⟩ => match fv, hf with
            | 0, _ => 0 | 1, _ => 1 | 3, _ => 2
            | 2, hf => False.elim ((by decide : (2 : Fin 6) ∉ ({0, 1, 3} : Finset (Fin 6))) hf)
            | 4, hf => False.elim ((by decide : (4 : Fin 6) ∉ ({0, 1, 3} : Finset (Fin 6))) hf)
            | 5, hf => False.elim ((by decide : (5 : Fin 6) ∉ ({0, 1, 3} : Finset (Fin 6))) hf)
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨f, hf⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl <;> rfl }
      rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
      congr 1; congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_0 l hl with rfl | rfl | rfl | rfl <;> (dsimp only [eW, mkH, c3c4MkH]; simp)
      · apply congrArg (T 1); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_1 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)
      · apply congrArg (T 3); funext ⟨l, hl⟩
        dsimp only [eF] at hl ⊢
        rcases mem_c3c4Inc_3 l hl with rfl | rfl <;> (dsimp only [eW, mk2]; simp)

private lemma c3c4MkRep_traceFull {K : Type} [Field K] {Dom : Fin 7 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (c3c4Inc e)) :
    basisTraceK (Pi.basisFun K (Dom 0 × Dom 3)) (c3c4MkRep T).T =
      evalFullTNK c3c4Inc T ∅ emptyLegAssign := by
  let mk2 := @c3c4Mk2 Dom
  let mkH := @c3c4MkH Dom
  unfold basisTraceK
  simp only [Pi.basisFun_repr, Pi.basisFun_apply]
  rw [Fintype.sum_prod_type]
  have hDiag : ∀ (a1 : Dom 0) (a2 : Dom 3),
      (c3c4MkRep T).T (Pi.single (a1, a2) 1) (a1, a2) =
        ∑ w1 : Dom 2, ∑ w2 : Dom 6, ∑ b1 : Dom 1, ∑ b2 : Dom 4, ∑ c2 : Dom 5,
          T 0 (mkH a1 w1 a2 w2) * T 1 (mk2 (by decide) a1 b1) * T 2 (mk2 (by decide) b1 w1) *
          T 3 (mk2 (by decide) a2 b2) * T 4 (mk2 (by decide) b2 c2) * T 5 (mk2 (by decide) c2 w2) := by
    intro a1 a2
    change (∑ t1 : Dom 0, ∑ t2 : Dom 3,
      (∑ w1 : Dom 2, ∑ w2 : Dom 6,
        (T 0 (mkH a1 w1 a2 w2) *
          ∑ b : Dom 1, T 1 (mk2 (by decide) t1 b) * T 2 (mk2 (by decide) b w1)) *
        (∑ b : Dom 4, ∑ c : Dom 5,
          T 3 (mk2 (by decide) t2 b) * T 4 (mk2 (by decide) b c) * T 5 (mk2 (by decide) c w2))) *
      Pi.single (M := fun _ : Dom 0 × Dom 3 => K) (a1, a2) (1 : K) (t1, t2)) = _
    rw [Finset.sum_eq_single a1]
    · rw [Finset.sum_eq_single a2]
      · simp only [Pi.single_eq_same, mul_one]
        apply Finset.sum_congr rfl; intro w1 _
        apply Finset.sum_congr rfl; intro w2 _
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b2 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c2 _; ring
      · intro t2 _ hne
        simp only [Pi.single_eq_of_ne (show (a1, t2) ≠ (a1, a2) from fun h => hne (Prod.mk.inj h).2), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a2) h
    · intro t1 _ hne; apply Finset.sum_eq_zero; intro t2 _
      simp only [Pi.single_eq_of_ne (show (t1, t2) ≠ (a1, a2) from fun h => hne (Prod.mk.inj h).1), mul_zero]
    · intro h; exact absurd (Finset.mem_univ a1) h
  refine (Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => hDiag a1 a2).trans ?_
  symm; unfold evalFullTNK evalSubTNK
  have hW : ((Finset.univ : Finset (Fin 6)).biUnion c3c4Inc) \ ∅ = Finset.univ := by decide
  let eW : (Dom 0 × Dom 3 × Dom 2 × Dom 6 × Dom 1 × Dom 4 × Dom 5) ≃
      LegAssign Dom (((Finset.univ : Finset (Fin 6)).biUnion c3c4Inc) \ ∅) :=
    { toFun := fun p ⟨lv, _⟩ => match lv with
        | 0 => p.1 | 3 => p.2.1 | 2 => p.2.2.1 | 6 => p.2.2.2.1
        | 1 => p.2.2.2.2.1 | 4 => p.2.2.2.2.2.1 | 5 => p.2.2.2.2.2.2
      invFun := fun w =>
        (w ⟨0, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨3, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨2, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨6, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨1, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨4, by rw [hW]; exact Finset.mem_univ _⟩,
         w ⟨5, by rw [hW]; exact Finset.mem_univ _⟩)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a1 _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a2 _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro w1 _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro w2 _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro b1 _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro b2 _
  apply Finset.sum_congr rfl; intro c2 _
  let eF : Fin 6 ≃ (Finset.univ : Finset (Fin 6)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ _⟩, invFun := fun f => f.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_six]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · apply congrArg (T 0); funext ⟨l, hl⟩
    dsimp only [eF] at hl ⊢
    rcases mem_c3c4Inc_0 l hl with rfl | rfl | rfl | rfl <;>
      (dsimp only [eW, Equiv.coe_fn_mk, mkH, c3c4MkH]; simp)
  · apply congrArg (T 1); funext ⟨l, hl⟩
    dsimp only [eF] at hl ⊢
    rcases mem_c3c4Inc_1 l hl with rfl | rfl <;>
      (dsimp only [eW, Equiv.coe_fn_mk, mk2, c3c4Mk2]; simp)
  · apply congrArg (T 2); funext ⟨l, hl⟩
    dsimp only [eF] at hl ⊢
    rcases mem_c3c4Inc_2 l hl with rfl | rfl <;>
      (dsimp only [eW, Equiv.coe_fn_mk, mk2, c3c4Mk2]; simp)
  · apply congrArg (T 3); funext ⟨l, hl⟩
    dsimp only [eF] at hl ⊢
    rcases mem_c3c4Inc_3 l hl with rfl | rfl <;>
      (dsimp only [eW, Equiv.coe_fn_mk, mk2, c3c4Mk2]; simp)
  · apply congrArg (T 4); funext ⟨l, hl⟩
    dsimp only [eF] at hl ⊢
    rcases mem_c3c4Inc_4 l hl with rfl | rfl <;>
      (dsimp only [eW, Equiv.coe_fn_mk, mk2, c3c4Mk2]; simp)
  · apply congrArg (T 5); funext ⟨l, hl⟩
    dsimp only [eF] at hl ⊢
    rcases mem_c3c4Inc_5 l hl with rfl | rfl <;>
      (dsimp only [eW, Equiv.coe_fn_mk, mk2, c3c4Mk2]; simp)

/-- **HEADLINE THEOREM 3B (`c3c4_unobservedHub_hyperTNEntailsK`):**
Over **ANY field `K`** (in particular `ℝ` and `ℂ`), the 5-premise unobserved-hub family `c3c4Prem`
on `C₃ ∨ C₄` (and hence also the zero-feedback-cut family `c3c4PremNoCut`) entails full contraction
equality in ALL finite dimensions, including arbitrary singular and rectangular tensors! -/
theorem c3c4_unobservedHub_hyperTNEntailsK (K : Type) [Field K] :
    HyperTNEntailsK K c3c4Inc c3c4Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x₀; rw [legAssign_empty_eq x₀]
  have hFEq : ∀ e : Fin 5, (c3c4MkRep T₁).F e = (c3c4MkRep T₂).F e := by
    intro e
    have he5 : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by fin_cases e <;> simp
    rcases he5 with rfl | rfl | rfl | rfl | rfl
    · apply (Pi.basisFun K (Dom (cutLeg1 (c3c4Quiver.src (0 : Fin 5)).1) × Dom (cutLeg2 (c3c4Quiver.src (0 : Fin 5)).2))).ext
      intro ⟨x1, x2⟩; funext ⟨y1, y2⟩; simp only [Pi.basisFun_apply]
      rw [c3c4MkRep_FEntry_012 T₁ 0 (Or.inl rfl) x1 x2 y1 y2, c3c4MkRep_FEntry_012 T₂ 0 (Or.inl rfl) x1 x2 y1 y2]
      exact congrFun (hPrem ({0, 1, 3, 4}, {1, 2, 5, 6}) (by decide)) _
    · apply (Pi.basisFun K (Dom (cutLeg1 (c3c4Quiver.src (1 : Fin 5)).1) × Dom (cutLeg2 (c3c4Quiver.src (1 : Fin 5)).2))).ext
      intro ⟨x1, x2⟩; funext ⟨y1, y2⟩; simp only [Pi.basisFun_apply]
      rw [c3c4MkRep_FEntry_012 T₁ 1 (Or.inr (Or.inl rfl)) x1 x2 y1 y2, c3c4MkRep_FEntry_012 T₂ 1 (Or.inr (Or.inl rfl)) x1 x2 y1 y2]
      exact congrFun (hPrem ({0, 2, 5}, {0, 1, 3, 5}) (by decide)) _
    · apply (Pi.basisFun K (Dom (cutLeg1 (c3c4Quiver.src (2 : Fin 5)).1) × Dom (cutLeg2 (c3c4Quiver.src (2 : Fin 5)).2))).ext
      intro ⟨x1, x2⟩; funext ⟨y1, y2⟩; simp only [Pi.basisFun_apply]
      rw [c3c4MkRep_FEntry_012 T₁ 2 (Or.inr (Or.inr rfl)) x1 x2 y1 y2, c3c4MkRep_FEntry_012 T₂ 2 (Or.inr (Or.inr rfl)) x1 x2 y1 y2]
      exact congrFun (hPrem ({0, 5}, {0, 2, 3, 5}) (by decide)) _
    · apply (Pi.basisFun K (Dom (cutLeg1 (c3c4Quiver.src (3 : Fin 5)).1) × Dom (cutLeg2 (c3c4Quiver.src (3 : Fin 5)).2))).ext
      intro ⟨x1, x2⟩; funext ⟨y1, y2⟩; simp only [Pi.basisFun_apply]
      rw [c3c4MkRep_FEntry_34 T₁ 3 (Or.inl rfl) x1 x2 y1 y2, c3c4MkRep_FEntry_34 T₂ 3 (Or.inl rfl) x1 x2 y1 y2]
      exact congrFun (hPrem ({0, 1, 3, 5}, {1, 2, 4, 5}) (by decide)) _
    · apply (Pi.basisFun K (Dom (cutLeg1 (c3c4Quiver.src (4 : Fin 5)).1) × Dom (cutLeg2 (c3c4Quiver.src (4 : Fin 5)).2))).ext
      intro ⟨x1, x2⟩; funext ⟨y1, y2⟩; simp only [Pi.basisFun_apply]
      rw [c3c4MkRep_FEntry_34 T₁ 4 (Or.inr rfl) x1 x2 y1 y2, c3c4MkRep_FEntry_34 T₂ 4 (Or.inr rfl) x1 x2 y1 y2]
      exact congrFun (hPrem ({0, 1, 3}, {1, 2, 4, 6}) (by decide)) _
  rw [← c3c4MkRep_traceFull T₁, ← c3c4MkRep_traceFull T₂]
  exact anchoredGrid_trace_eq_of_unitWalk (c3c4MkRep T₁) (c3c4MkRep T₂) hFEq c3c4Quiver_hasUnitSignedWalk
    (Pi.basisFun K (Dom 0 × Dom 3)) (Pi.basisFun K (Dom 0 × Dom 3))

/-- Real specialization + zero-feedback-cut, unobserved-hub certification on `C₃ ∨ C₄`. -/
theorem c3c4_unobservedHub_hyperTNEntails :
    HyperTNEntails c3c4Inc c3c4Prem ∧
    HyperTNEntails c3c4Inc c3c4PremNoCut ∧
    (∀ p ∈ c3c4PremNoCut, p.1 ≠ {0}) ∧
    (∀ p ∈ c3c4PremNoCut, IsExactBoundary c3c4Inc p.1 p.2) ∧
    (∀ l : Fin 7, ∃ p ∈ c3c4PremNoCut, l ∈ (p.1.biUnion c3c4Inc) \ p.2) := by
  have hEnt := c3c4_unobservedHub_hyperTNEntailsK ℝ
  refine ⟨hEnt, fun Dom _ _ T₁ T₂ hP => hEnt Dom T₁ T₂ (fun p hp => hP p (Finset.mem_union_left _ hp)), ?_, ?_, ?_⟩
  · intro p hp
    simp only [c3c4PremNoCut, c3c4Prem, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide
  · intro p hp
    simp only [c3c4PremNoCut, c3c4Prem, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
      exact (isExactBoundary_iff_eq_boundaryLegs _ _ _).mpr (by decide)
  · intro l; fin_cases l
    · exact ⟨({0, 1, 3, 4}, {1, 2, 5, 6}), by simp [c3c4PremNoCut, c3c4Prem], by decide⟩
    · exact ⟨({1, 2}, {0, 2}), by simp [c3c4PremNoCut], by decide⟩
    · exact ⟨({0, 2, 5}, {0, 1, 3, 5}), by simp [c3c4PremNoCut, c3c4Prem], by decide⟩
    · exact ⟨({0, 1, 3, 4}, {1, 2, 5, 6}), by simp [c3c4PremNoCut, c3c4Prem], by decide⟩
    · exact ⟨({0, 1, 3, 4}, {1, 2, 5, 6}), by simp [c3c4PremNoCut, c3c4Prem], by decide⟩
    · exact ⟨({4, 5}, {4, 6}), by simp [c3c4PremNoCut], by decide⟩
    · exact ⟨({0, 2, 5}, {0, 1, 3, 5}), by simp [c3c4PremNoCut, c3c4Prem], by decide⟩

end C3C4Application

/-! ==========================================================================
## Part 3B — Synchronized Parallel-Path Reduction on `Θ`-Graphs (`12c-parallel-paths.md`)
========================================================================== -/

section ThetaParallelPaths

/-- Vertices of a synchronized two-arm `Θ`-graph with `k ≥ 1` paired layers of block lengths
`b1, b2 : Fin k → ℕ` on arms 1 & 2, and `m` intermediate vertices on arm 3 (`m + 1` wires). -/
inductive ThetaVert (k m : ℕ) (b1 b2 : Fin k → ℕ) : Type
  | hubH : ThetaVert k m b1 b2
  | hubK : ThetaVert k m b1 b2
  | arm1 (j : Fin k) (p : Fin (b1 j)) : ThetaVert k m b1 b2
  | arm2 (j : Fin k) (p : Fin (b2 j)) : ThetaVert k m b1 b2
  | arm3 (t : Fin m) : ThetaVert k m b1 b2
  deriving DecidableEq

/-- Wires of the synchronized `Θ`-graph: `k + 1` interface cuts on each of arms 1 & 2,
internal block wires `int1, int2`, and `m + 1` wires along arm 3. -/
inductive ThetaLeg (k m : ℕ) (b1 b2 : Fin k → ℕ) : Type
  | cut1 (c : Fin (k + 1)) : ThetaLeg k m b1 b2
  | cut2 (c : Fin (k + 1)) : ThetaLeg k m b1 b2
  | int1 (j : Fin k) (q : Fin (b1 j - 1)) : ThetaLeg k m b1 b2
  | int2 (j : Fin k) (q : Fin (b2 j - 1)) : ThetaLeg k m b1 b2
  | wire3 (r : Fin (m + 1)) : ThetaLeg k m b1 b2
  deriving DecidableEq

private def thetaVertEquivSum (k m : ℕ) (b1 b2 : Fin k → ℕ) :
    ThetaVert k m b1 b2 ≃
      (PUnit.{1} ⊕ PUnit.{1} ⊕ (Σ j : Fin k, Fin (b1 j)) ⊕ (Σ j : Fin k, Fin (b2 j)) ⊕ Fin m) where
  toFun
    | .hubH => Sum.inl PUnit.unit
    | .hubK => Sum.inr (Sum.inl PUnit.unit)
    | .arm1 j p => Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))
    | .arm2 j p => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩)))
    | .arm3 t => Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))
  invFun
    | Sum.inl _ => .hubH
    | Sum.inr (Sum.inl _) => .hubK
    | Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩)) => .arm1 j p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))) => .arm2 j p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) => .arm3 t
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨⟩ | ⟨j, p⟩ | ⟨j, p⟩ | t <;> rfl

instance instFintypeThetaVert (k m : ℕ) (b1 b2 : Fin k → ℕ) : Fintype (ThetaVert k m b1 b2) :=
  Fintype.ofEquiv _ (thetaVertEquivSum k m b1 b2).symm

private def thetaLegEquivSum (k m : ℕ) (b1 b2 : Fin k → ℕ) :
    ThetaLeg k m b1 b2 ≃
      (Fin (k + 1) ⊕ Fin (k + 1) ⊕ (Σ j : Fin k, Fin (b1 j - 1)) ⊕
        (Σ j : Fin k, Fin (b2 j - 1)) ⊕ Fin (m + 1)) where
  toFun
    | .cut1 c => Sum.inl c
    | .cut2 c => Sum.inr (Sum.inl c)
    | .int1 j q => Sum.inr (Sum.inr (Sum.inl ⟨j, q⟩))
    | .int2 j q => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, q⟩)))
    | .wire3 r => Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))
  invFun
    | Sum.inl c => .cut1 c
    | Sum.inr (Sum.inl c) => .cut2 c
    | Sum.inr (Sum.inr (Sum.inl ⟨j, q⟩)) => .int1 j q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, q⟩))) => .int2 j q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) => .wire3 r
  left_inv l := by cases l <;> rfl
  right_inv s := by rcases s with c | c | ⟨j, q⟩ | ⟨j, q⟩ | r <;> rfl

instance instFintypeThetaLeg (k m : ℕ) (b1 b2 : Fin k → ℕ) : Fintype (ThetaLeg k m b1 b2) :=
  Fintype.ofEquiv _ (thetaLegEquivSum k m b1 b2).symm

/-- Left and right wires incident to vertex `arm1 j p` (`arm2 j p`). -/
def arm1Left {k m : ℕ} {b1 b2 : Fin k → ℕ} (j : Fin k) (p : Fin (b1 j)) : ThetaLeg k m b1 b2 :=
  if hp : p.val = 0 then .cut1 ⟨j.val, by omega⟩
  else .int1 j ⟨p.val - 1, by omega⟩

def arm1Right {k m : ℕ} {b1 b2 : Fin k → ℕ} (j : Fin k) (p : Fin (b1 j)) : ThetaLeg k m b1 b2 :=
  if hp : p.val + 1 = b1 j then .cut1 ⟨j.val + 1, by omega⟩
  else .int1 j ⟨p.val, by omega⟩

def arm2Left {k m : ℕ} {b1 b2 : Fin k → ℕ} (j : Fin k) (p : Fin (b2 j)) : ThetaLeg k m b1 b2 :=
  if hp : p.val = 0 then .cut2 ⟨j.val, by omega⟩
  else .int2 j ⟨p.val - 1, by omega⟩

def arm2Right {k m : ℕ} {b1 b2 : Fin k → ℕ} (j : Fin k) (p : Fin (b2 j)) : ThetaLeg k m b1 b2 :=
  if hp : p.val + 1 = b2 j then .cut2 ⟨j.val + 1, by omega⟩
  else .int2 j ⟨p.val, by omega⟩

lemma arm1Left_ne_arm1Right {k m : ℕ} {b1 b2 : Fin k → ℕ} (j : Fin k) (p : Fin (b1 j)) :
    arm1Left (m := m) (b2 := b2) j p ≠ arm1Right j p := by
  unfold arm1Left arm1Right
  split_ifs with h1 h2
  · intro h; injection h with hc; have := congrArg Fin.val hc; simp at this
  · intro h; cases h
  · intro h; cases h
  · intro h; injection h with _ hq; have := congrArg Fin.val hq; dsimp at this; omega

lemma arm2Left_ne_arm2Right {k m : ℕ} {b1 b2 : Fin k → ℕ} (j : Fin k) (p : Fin (b2 j)) :
    arm2Left (m := m) (b1 := b1) j p ≠ arm2Right j p := by
  unfold arm2Left arm2Right
  split_ifs with h1 h2
  · intro h; injection h with hc; have := congrArg Fin.val hc; simp at this
  · intro h; cases h
  · intro h; cases h
  · intro h; injection h with _ hq; have := congrArg Fin.val hq; dsimp at this; omega

/-- Incidence map of the synchronized `Θ`-graph. -/
def thetaParInc (k m : ℕ) (b1 b2 : Fin k → ℕ) :
    ThetaVert k m b1 b2 → Finset (ThetaLeg k m b1 b2)
  | .hubH => {.wire3 ⟨m, by omega⟩, .cut1 ⟨0, by omega⟩, .cut2 ⟨0, by omega⟩}
  | .hubK => {.cut1 ⟨k, by omega⟩, .cut2 ⟨k, by omega⟩, .wire3 ⟨0, by omega⟩}
  | .arm1 j p => {arm1Left j p, arm1Right j p}
  | .arm2 j p => {arm2Left j p, arm2Right j p}
  | .arm3 t => {.wire3 ⟨t.val, by omega⟩, .wire3 ⟨t.val + 1, by omega⟩}

/-- Quotient projection `π : ThetaVert → Fin (k + m + 2)` collapsing each paired layer `j` to `j + 1`. -/
def thetaPi {k m : ℕ} {b1 b2 : Fin k → ℕ} : ThetaVert k m b1 b2 → Fin (k + m + 2)
  | .hubH => ⟨0, by omega⟩
  | .hubK => ⟨k + 1, by omega⟩
  | .arm1 j _ => ⟨j.val + 1, by omega⟩
  | .arm2 j _ => ⟨j.val + 1, by omega⟩
  | .arm3 t => ⟨k + 2 + t.val, by omega⟩

/-- Preimage of a cycle scope `C ⊆ Fin (k + m + 2)` on the synchronized `Θ`-graph. -/
def thetaPreimage {k m : ℕ} {b1 b2 : Fin k → ℕ} (C : Finset (Fin (k + m + 2))) :
    Finset (ThetaVert k m b1 b2) :=
  Finset.univ.filter (fun v => thetaPi v ∈ C)

/-- Map an arm-3 wire `r : Fin (m + 1)` to its cycle leg in `Fin (k + m + 2)`. -/
def wire3ToCycle {k m : ℕ} (r : Fin (m + 1)) : Fin (k + m + 2) :=
  if _ : r.val = m then ⟨0, by omega⟩ else ⟨k + 2 + r.val, by omega⟩

/-- Inverse map from non-interface cycle legs (`¬ (1 ≤ l.val ∧ l.val ≤ k + 1)`) to `Fin (m + 1)`. -/
def cycleToWire3 {k m : ℕ} (l : Fin (k + m + 2)) (_h : ¬ (1 ≤ l.val ∧ l.val ≤ k + 1)) : Fin (m + 1) :=
  if _ : l.val = 0 then ⟨m, by omega⟩ else ⟨l.val - (k + 2), by omega⟩

lemma wire3ToCycle_not_cut {k m : ℕ} (r : Fin (m + 1)) :
    ¬ (1 ≤ (wire3ToCycle (k := k) r).val ∧ (wire3ToCycle (k := k) r).val ≤ k + 1) := by
  unfold wire3ToCycle; split_ifs <;> (dsimp only; omega)

lemma cycleToWire3_wire3ToCycle {k m : ℕ} (r : Fin (m + 1)) :
    cycleToWire3 (wire3ToCycle (k := k) r) (wire3ToCycle_not_cut r) = r := by
  unfold wire3ToCycle cycleToWire3
  by_cases h1 : r.val = m
  · simp only [h1, ↓reduceDIte]; ext; exact h1.symm
  · simp only [h1, ↓reduceDIte]
    have h0 : ¬ (k + 2 + r.val = 0) := by omega
    simp only [h0, ↓reduceDIte]; ext; dsimp only; omega

lemma wire3ToCycle_cycleToWire3 {k m : ℕ} (l : Fin (k + m + 2))
    (h : ¬ (1 ≤ l.val ∧ l.val ≤ k + 1)) :
    wire3ToCycle (k := k) (cycleToWire3 l h) = l := by
  unfold wire3ToCycle cycleToWire3
  by_cases h1 : l.val = 0
  · simp only [h1, ↓reduceDIte]; ext; exact h1.symm
  · simp only [h1, ↓reduceDIte]
    have hnm : ¬ (l.val - (k + 2) = m) := by omega
    simp only [hnm, ↓reduceDIte]; ext; dsimp only; omega

lemma wire3ToCycle_injective {k m : ℕ} : Function.Injective (wire3ToCycle (k := k) (m := m)) := by
  intro r₁ r₂ h
  have h1 := cycleToWire3_wire3ToCycle (k := k) r₁
  have h2 := cycleToWire3_wire3ToCycle (k := k) r₂
  have hGen : ∀ (a b : Fin (k + m + 2)) (_ : a = b)
      (ha : ¬ (1 ≤ a.val ∧ a.val ≤ k + 1)) (hb : ¬ (1 ≤ b.val ∧ b.val ≤ k + 1)),
      cycleToWire3 a ha = cycleToWire3 b hb := by
    rintro a _ rfl _ _; rfl
  exact h1.symm.trans ((hGen _ _ h _ _).trans h2)

/-- Helper: endpoints of every `ThetaLeg` under `thetaPi` match `cycleInc (k + m + 2)`! -/
private lemma thetaParInc_endpoints {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (hb1 : ∀ j, 1 ≤ b1 j) (hb2 : ∀ j, 1 ≤ b2 j) :
    (∀ (c : Fin (k + 1)) (i : Fin (k + m + 2)),
      (∃ v : ThetaVert k m b1 b2, thetaPi v = i ∧ ThetaLeg.cut1 c ∈ thetaParInc k m b1 b2 v) ↔
      (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i) ∧
    (∀ (c : Fin (k + 1)) (i : Fin (k + m + 2)),
      (∃ v : ThetaVert k m b1 b2, thetaPi v = i ∧ ThetaLeg.cut2 c ∈ thetaParInc k m b1 b2 v) ↔
      (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i) ∧
    (∀ (r : Fin (m + 1)) (i : Fin (k + m + 2)),
      (∃ v : ThetaVert k m b1 b2, thetaPi v = i ∧ ThetaLeg.wire3 r ∈ thetaParInc k m b1 b2 v) ↔
      wire3ToCycle (k := k) r ∈ cycleInc (k + m + 2) i) ∧
    (∀ (j : Fin k) (q : Fin (b1 j - 1)) (v : ThetaVert k m b1 b2),
      ThetaLeg.int1 j q ∈ thetaParInc k m b1 b2 v → thetaPi v = ⟨j.val + 1, by omega⟩) ∧
    (∀ (j : Fin k) (q : Fin (b2 j - 1)) (v : ThetaVert k m b1 b2),
      ThetaLeg.int2 j q ∈ thetaParInc k m b1 b2 v → thetaPi v = ⟨j.val + 1, by omega⟩) := by
  have hCycMem : ∀ (i l : Fin (k + m + 2)),
      l ∈ cycleInc (k + m + 2) i ↔ l.val = i.val ∨ l.val = (i.val + 1) % (k + m + 2) := by
    intro i l
    simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
    · rintro (h1 | h2)
      · exact Or.inl (Fin.ext h1)
      · right; apply Fin.ext; simpa [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)] using h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `cut1 c`
    intro c i; rw [hCycMem]
    constructor
    · rintro ⟨v, rfl, hv⟩
      cases v with
      | hubH =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false] at hv
        injection hv with hc; have hcv := congrArg Fin.val hc; dsimp only at hcv; simp only [thetaPi]; right
        rw [hcv, Nat.mod_eq_of_lt (by omega)]
      | hubK =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false] at hv
        injection hv with hc; have hcv := congrArg Fin.val hc; dsimp only at hcv; simp only [thetaPi]; left
        omega
      | arm1 j p =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hL | hR
        · unfold arm1Left at hL; by_cases hp : p.val = 0
          · simp only [hp, ↓reduceDIte] at hL
            injection hL with hc; have hcv := congrArg Fin.val hc; dsimp only at hcv; simp only [thetaPi]; left
            omega
          · simp only [hp, ↓reduceDIte] at hL; cases hL
        · unfold arm1Right at hR; by_cases hp : p.val + 1 = b1 j
          · simp only [hp, ↓reduceDIte] at hR
            injection hR with hc; have hcv := congrArg Fin.val hc; dsimp only at hcv; simp only [thetaPi]; right
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · simp only [hp, ↓reduceDIte] at hR; cases hR
      | arm2 j p =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hL | hR
        · unfold arm2Left at hL; split_ifs at hL
        · unfold arm2Right at hR; split_ifs at hR
      | arm3 t =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at hv
    · intro h
      have hMod : (i.val + 1) % (k + m + 2) = if i.val + 1 = k + m + 2 then 0 else i.val + 1 := by
        split_ifs with heq
        · rw [heq, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hMod] at h; dsimp only at h
      rcases h with h1 | h2
      · -- `i.val = c.val + 1`
        by_cases hck : c.val = k
        · refine ⟨.hubK, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
          have hcEq : c = ⟨k, by omega⟩ := Fin.ext hck
          rw [hcEq]; simp [thetaParInc]
        · let j : Fin k := ⟨c.val, by omega⟩
          refine ⟨.arm1 j ⟨0, hb1 j⟩, Fin.ext (by dsimp [thetaPi, j]; omega), ?_⟩
          simp [thetaParInc, arm1Left, j]
      · by_cases hi : i.val + 1 = k + m + 2
        · simp only [hi, ↓reduceIte] at h2; omega
        · simp only [hi, ↓reduceIte] at h2
          by_cases hc0 : c.val = 0
          · refine ⟨.hubH, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
            have hcEq : c = ⟨0, by omega⟩ := Fin.ext hc0
            rw [hcEq]; simp [thetaParInc]
          · let j : Fin k := ⟨c.val - 1, by omega⟩
            refine ⟨.arm1 j ⟨b1 j - 1, by have := hb1 j; omega⟩, Fin.ext (by dsimp [thetaPi, j]; omega), ?_⟩
            simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton]
            right; unfold arm1Right
            have hlast : b1 j - 1 + 1 = b1 j := by have := hb1 j; omega
            simp only [hlast, ↓reduceDIte]; congr 1; ext; dsimp [j]; omega
  · -- `cut2 c` (symmetric to `cut1 c`)
    intro c i; rw [hCycMem]
    constructor
    · rintro ⟨v, rfl, hv⟩
      cases v with
      | hubH =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or] at hv
        injection hv with hc; have hcv := congrArg Fin.val hc; dsimp only at hcv; simp only [thetaPi]; right
        rw [hcv, Nat.mod_eq_of_lt (by omega)]
      | hubK =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false] at hv
        injection hv with hc; have hcv := congrArg Fin.val hc; dsimp only at hcv; simp only [thetaPi]; left
        omega
      | arm1 j p =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hL | hR
        · unfold arm1Left at hL; split_ifs at hL
        · unfold arm1Right at hR; split_ifs at hR
      | arm2 j p =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hL | hR
        · unfold arm2Left at hL; by_cases hp : p.val = 0
          · simp only [hp, ↓reduceDIte] at hL
            injection hL with hc; have hcv := congrArg Fin.val hc; dsimp only at hcv; simp only [thetaPi]; left
            omega
          · simp only [hp, ↓reduceDIte] at hL; cases hL
        · unfold arm2Right at hR; by_cases hp : p.val + 1 = b2 j
          · simp only [hp, ↓reduceDIte] at hR
            injection hR with hc; have hcv := congrArg Fin.val hc; dsimp only at hcv; simp only [thetaPi]; right
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · simp only [hp, ↓reduceDIte] at hR; cases hR
      | arm3 t =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at hv
    · intro h
      have hMod : (i.val + 1) % (k + m + 2) = if i.val + 1 = k + m + 2 then 0 else i.val + 1 := by
        split_ifs with heq
        · rw [heq, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hMod] at h; dsimp only at h
      rcases h with h1 | h2
      · by_cases hck : c.val = k
        · refine ⟨.hubK, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
          have hcEq : c = ⟨k, by omega⟩ := Fin.ext hck
          rw [hcEq]; simp [thetaParInc]
        · let j : Fin k := ⟨c.val, by omega⟩
          refine ⟨.arm2 j ⟨0, hb2 j⟩, Fin.ext (by dsimp [thetaPi, j]; omega), ?_⟩
          simp [thetaParInc, arm2Left, j]
      · by_cases hi : i.val + 1 = k + m + 2
        · simp only [hi, ↓reduceIte] at h2; omega
        · simp only [hi, ↓reduceIte] at h2
          by_cases hc0 : c.val = 0
          · refine ⟨.hubH, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
            have hcEq : c = ⟨0, by omega⟩ := Fin.ext hc0
            rw [hcEq]; simp [thetaParInc]
          · let j : Fin k := ⟨c.val - 1, by omega⟩
            refine ⟨.arm2 j ⟨b2 j - 1, by have := hb2 j; omega⟩, Fin.ext (by dsimp [thetaPi, j]; omega), ?_⟩
            simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton]
            right; unfold arm2Right
            have hlast : b2 j - 1 + 1 = b2 j := by have := hb2 j; omega
            simp only [hlast, ↓reduceDIte]; congr 1; ext; dsimp [j]; omega
  · -- `wire3 r`
    intro r i; rw [hCycMem]
    have hMod : (i.val + 1) % (k + m + 2) = if i.val + 1 = k + m + 2 then 0 else i.val + 1 := by
      split_ifs with heq
      · rw [heq, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hMod]
    constructor
    · rintro ⟨v, rfl, hv⟩
      cases v with
      | hubH =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false] at hv
        injection hv with hr; have hrv := congrArg Fin.val hr; dsimp only at hrv
        left; unfold wire3ToCycle; simp only [hrv, ↓reduceDIte, thetaPi]
      | hubK =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or] at hv
        injection hv with hr; have hrv := congrArg Fin.val hr; dsimp only at hrv
        right; unfold wire3ToCycle; simp only [thetaPi, hrv]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have h1 : ¬ (0 = m) := Ne.symm hm0
          have h2 : ¬ (k + 1 + 1 = k + m + 2) := by omega
          simp only [eq_false h1, eq_false h2, ↓reduceDIte, ↓reduceIte]
      | arm1 j p =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hL | hR
        · unfold arm1Left at hL; split_ifs at hL
        · unfold arm1Right at hR; split_ifs at hR
      | arm2 j p =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hL | hR
        · unfold arm2Left at hL; split_ifs at hL
        · unfold arm2Right at hR; split_ifs at hR
      | arm3 t =>
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h1 | h2
        · injection h1 with hr; have hrv := congrArg Fin.val hr; dsimp only at hrv
          left; unfold wire3ToCycle
          have hlt : ¬ (t.val = m) := Nat.ne_of_lt t.2
          simp only [hrv, eq_false hlt, ↓reduceDIte, thetaPi]
        · injection h2 with hr; have hrv := congrArg Fin.val hr; dsimp only at hrv
          right; unfold wire3ToCycle; simp only [thetaPi, hrv]
          by_cases htm : t.val + 1 = m
          · have h2' : k + 2 + t.val + 1 = k + m + 2 := by omega
            simp only [htm, h2', ↓reduceDIte, ↓reduceIte]
          · have h2' : ¬ (k + 2 + t.val + 1 = k + m + 2) := by omega
            simp only [eq_false htm, eq_false h2', ↓reduceDIte, ↓reduceIte]; omega
    · intro h
      unfold wire3ToCycle at h
      by_cases hrm : r.val = m
      · simp only [hrm, ↓reduceDIte] at h
        rcases h with h1 | h2
        · refine ⟨.hubH, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
          have hrEq : r = ⟨m, by omega⟩ := Fin.ext hrm
          rw [hrEq]; simp [thetaParInc]
        · by_cases hi : i.val + 1 = k + m + 2
          · by_cases hm0 : m = 0
            · refine ⟨.hubK, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
              have hrEq : r = ⟨0, by omega⟩ := Fin.ext (by omega)
              rw [hrEq]; simp [thetaParInc]
            · refine ⟨.arm3 ⟨m - 1, by omega⟩, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
              simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton]; right
              congr 1; ext; dsimp; omega
          · simp only [hi, ↓reduceIte] at h2; omega
      · simp only [hrm, ↓reduceDIte] at h
        rcases h with h1 | h2
        · refine ⟨.arm3 ⟨r.val, by omega⟩, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
          simp [thetaParInc]
        · by_cases hi : i.val + 1 = k + m + 2
          · simp only [hi, ↓reduceIte] at h2; omega
          · simp only [hi, ↓reduceIte] at h2
            by_cases hr0 : r.val = 0
            · refine ⟨.hubK, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
              have hrEq : r = ⟨0, by omega⟩ := Fin.ext hr0
              rw [hrEq]; simp [thetaParInc]
            · refine ⟨.arm3 ⟨r.val - 1, by omega⟩, Fin.ext (by dsimp [thetaPi]; omega), ?_⟩
              simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton]; right
              congr 1; ext; dsimp; omega
  · -- `int1 j q`
    intro j q v hv
    cases v with
    | hubH => simp [thetaParInc] at hv
    | hubK => simp [thetaParInc] at hv
    | arm1 j' p =>
      simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hL | hR
      · unfold arm1Left at hL; by_cases hp : p.val = 0
        · simp only [hp, ↓reduceDIte] at hL; cases hL
        · simp only [hp, ↓reduceDIte] at hL; injection hL with hj _; subst hj; rfl
      · unfold arm1Right at hR; by_cases hp : p.val + 1 = b1 j'
        · simp only [hp, ↓reduceDIte] at hR; cases hR
        · simp only [hp, ↓reduceDIte] at hR; injection hR with hj _; subst hj; rfl
    | arm2 j' p =>
      simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hL | hR
      · unfold arm2Left at hL; split_ifs at hL
      · unfold arm2Right at hR; split_ifs at hR
    | arm3 t => simp [thetaParInc] at hv
  · -- `int2 j q`
    intro j q v hv
    cases v with
    | hubH => simp [thetaParInc] at hv
    | hubK => simp [thetaParInc] at hv
    | arm1 j' p =>
      simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hL | hR
      · unfold arm1Left at hL; split_ifs at hL
      · unfold arm1Right at hR; split_ifs at hR
    | arm2 j' p =>
      simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hL | hR
      · unfold arm2Left at hL; by_cases hp : p.val = 0
        · simp only [hp, ↓reduceDIte] at hL; cases hL
        · simp only [hp, ↓reduceDIte] at hL; injection hL with hj _; subst hj; rfl
      · unfold arm2Right at hR; by_cases hp : p.val + 1 = b2 j'
        · simp only [hp, ↓reduceDIte] at hR; cases hR
        · simp only [hp, ↓reduceDIte] at hR; injection hR with hj _; subst hj; rfl
    | arm3 t => simp [thetaParInc] at hv

/-- Zipped leg domain on `C_{k+m+2}`: pairs `(Dom (cut1 c), Dom (cut2 c))` on interface cuts
`1..k+1`, and `Dom (wire3 r)` on arm-3 wires. -/
def ZipDom {k m : ℕ} {b1 b2 : Fin k → ℕ} (Dom : ThetaLeg k m b1 b2 → Type)
    (l : Fin (k + m + 2)) : Type :=
  if h : 1 ≤ l.val ∧ l.val ≤ k + 1 then
    Dom (.cut1 ⟨l.val - 1, by omega⟩) × Dom (.cut2 ⟨l.val - 1, by omega⟩)
  else
    Dom (.wire3 (cycleToWire3 l h))

instance instFintypeZipDom {k m : ℕ} {b1 b2 : Fin k → ℕ} (Dom : ThetaLeg k m b1 b2 → Type)
    [∀ l, Fintype (Dom l)] (l : Fin (k + m + 2)) : Fintype (ZipDom Dom l) := by
  unfold ZipDom; split_ifs <;> infer_instance

instance instDecidableEqZipDom {k m : ℕ} {b1 b2 : Fin k → ℕ} (Dom : ThetaLeg k m b1 b2 → Type)
    [∀ l, DecidableEq (Dom l)] (l : Fin (k + m + 2)) : DecidableEq (ZipDom Dom l) := by
  unfold ZipDom; split_ifs <;> infer_instance

private def zipEquivCut {k m : ℕ} {b1 b2 : Fin k → ℕ} (Dom : ThetaLeg k m b1 b2 → Type)
    (c : Fin (k + 1)) :
    ZipDom Dom ⟨c.val + 1, by omega⟩ ≃ Dom (.cut1 c) × Dom (.cut2 c) :=
  Equiv.cast (by
    unfold ZipDom
    have h : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ k + 1 := by omega
    simp only [eq_true h, ↓reduceDIte, Nat.add_sub_cancel])

private def zipEquivWire3 {k m : ℕ} {b1 b2 : Fin k → ℕ} (Dom : ThetaLeg k m b1 b2 → Type)
    (r : Fin (m + 1)) :
    ZipDom Dom (wire3ToCycle (k := k) r) ≃ Dom (.wire3 r) :=
  Equiv.cast (by
    unfold ZipDom
    have h : ¬ (1 ≤ (wire3ToCycle (k := k) r).val ∧ (wire3ToCycle (k := k) r).val ≤ k + 1) :=
      wire3ToCycle_not_cut r
    simp only [eq_false h, ↓reduceDIte, cycleToWire3_wire3ToCycle])

/-- Helper: composing a type-level cast with `h.symm ▸ x` collapses to `x`. -/
private lemma cast_eqRec_dom {α : Type*} (F : α → Type) {a b : α} (h : a = b)
    (x : F b) (hF : F a = F b) : Eq.mp hF (h.symm ▸ x) = x := by
  subst h; rfl

private lemma eqRec_equiv_symm_apply {L : Type} {F : L → Type} {O : Finset L} {α : Type}
    {a b : L} (heq : a = b) (ha : a ∈ O) (hb : b ∈ O) (e : F a ≃ α) (y : LegAssign F O) :
    Eq.ndrec (motive := F) (e.symm (e (y ⟨a, ha⟩))) heq = y ⟨b, hb⟩ := by
  subst heq; exact Equiv.symm_apply_apply e _

private def domCast {α : Type} (D : α → Type) {a b : α} (h : a = b) (x : D a) : D b :=
  h ▸ x

private lemma arm1Left_mem_thetaParInc {k m : ℕ} {b1 b2 : Fin k → ℕ} (j : Fin k) (p : Fin (b1 j)) :
    arm1Left (m := m) (b2 := b2) j p ∈ thetaParInc k m b1 b2 (.arm1 j p) := by
  simp [thetaParInc]

private lemma arm1Right_mem_thetaParInc {k m : ℕ} {b1 b2 : Fin k → ℕ} (j : Fin k) (p : Fin (b1 j)) :
    arm1Right (m := m) (b2 := b2) j p ∈ thetaParInc k m b1 b2 (.arm1 j p) := by
  simp [thetaParInc]

/-- Explicit leg assignment on factor `arm1 j p` from boundary cuts `xL, xR` and internal wires `w`. -/
private def arm1Assign {k m : ℕ} {b1 b2 : Fin k → ℕ} {Dom : ThetaLeg k m b1 b2 → Type}
    (j : Fin k) (p : Fin (b1 j))
    (xL : Dom (.cut1 ⟨j.val, by omega⟩)) (xR : Dom (.cut1 ⟨j.val + 1, by omega⟩))
    (w : ∀ q : Fin (b1 j - 1), Dom (.int1 j q)) :
    LegAssign Dom (thetaParInc k m b1 b2 (.arm1 j p)) :=
  fun l =>
    if hL : l.val = arm1Left j p then
      hL.symm ▸ (if hp : p.val = 0 then
          (show arm1Left (m := m) (b2 := b2) j p = .cut1 ⟨j.val, by omega⟩ by
            unfold arm1Left; simp only [hp, ↓reduceDIte]).symm ▸ xL
        else
          (show arm1Left (m := m) (b2 := b2) j p = .int1 j ⟨p.val - 1, by omega⟩ by
            unfold arm1Left; simp only [hp, ↓reduceDIte]).symm ▸ w ⟨p.val - 1, by omega⟩)
    else
      (by have hm : l.val = arm1Left j p ∨ l.val = arm1Right j p := by
            simpa only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] using l.2
          exact hm.resolve_left hL : l.val = arm1Right j p).symm ▸ (if hp : p.val + 1 = b1 j then
          (show arm1Right (m := m) (b2 := b2) j p = .cut1 ⟨j.val + 1, by omega⟩ by
            unfold arm1Right; simp only [hp, ↓reduceDIte]).symm ▸ xR
        else
          (show arm1Right (m := m) (b2 := b2) j p = .int1 j ⟨p.val, by omega⟩ by
            unfold arm1Right; simp only [hp, ↓reduceDIte]).symm ▸ w ⟨p.val, by omega⟩)

/-- Explicit leg assignment on factor `arm2 j p` from boundary cuts `xL, xR` and internal wires `w`. -/
private def arm2Assign {k m : ℕ} {b1 b2 : Fin k → ℕ} {Dom : ThetaLeg k m b1 b2 → Type}
    (j : Fin k) (p : Fin (b2 j))
    (xL : Dom (.cut2 ⟨j.val, by omega⟩)) (xR : Dom (.cut2 ⟨j.val + 1, by omega⟩))
    (w : ∀ q : Fin (b2 j - 1), Dom (.int2 j q)) :
    LegAssign Dom (thetaParInc k m b1 b2 (.arm2 j p)) :=
  fun l =>
    if hL : l.val = arm2Left j p then
      hL.symm ▸ (if hp : p.val = 0 then
          (show arm2Left (m := m) (b1 := b1) j p = .cut2 ⟨j.val, by omega⟩ by
            unfold arm2Left; simp only [hp, ↓reduceDIte]).symm ▸ xL
        else
          (show arm2Left (m := m) (b1 := b1) j p = .int2 j ⟨p.val - 1, by omega⟩ by
            unfold arm2Left; simp only [hp, ↓reduceDIte]).symm ▸ w ⟨p.val - 1, by omega⟩)
    else
      (by have hm : l.val = arm2Left j p ∨ l.val = arm2Right j p := by
            simpa only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] using l.2
          exact hm.resolve_left hL : l.val = arm2Right j p).symm ▸ (if hp : p.val + 1 = b2 j then
          (show arm2Right (m := m) (b1 := b1) j p = .cut2 ⟨j.val + 1, by omega⟩ by
            unfold arm2Right; simp only [hp, ↓reduceDIte]).symm ▸ xR
        else
          (show arm2Right (m := m) (b1 := b1) j p = .int2 j ⟨p.val, by omega⟩ by
            unfold arm2Right; simp only [hp, ↓reduceDIte]).symm ▸ w ⟨p.val, by omega⟩)

/-- Block contraction along arm 1 for layer `j : Fin k`. -/
noncomputable def arm1BlockEval {K : Type} [Field K] {k m : ℕ} {b1 b2 : Fin k → ℕ}
    {Dom : ThetaLeg k m b1 b2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ v : ThetaVert k m b1 b2, HNTensorK K Dom (thetaParInc k m b1 b2 v))
    (j : Fin k) (xL : Dom (.cut1 ⟨j.val, by omega⟩)) (xR : Dom (.cut1 ⟨j.val + 1, by omega⟩)) : K :=
  ∑ w : (∀ q : Fin (b1 j - 1), Dom (.int1 j q)),
    ∏ p : Fin (b1 j), T (.arm1 j p) (arm1Assign j p xL xR w)

/-- Block contraction along arm 2 for layer `j : Fin k`. -/
noncomputable def arm2BlockEval {K : Type} [Field K] {k m : ℕ} {b1 b2 : Fin k → ℕ}
    {Dom : ThetaLeg k m b1 b2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ v : ThetaVert k m b1 b2, HNTensorK K Dom (thetaParInc k m b1 b2 v))
    (j : Fin k) (xL : Dom (.cut2 ⟨j.val, by omega⟩)) (xR : Dom (.cut2 ⟨j.val + 1, by omega⟩)) : K :=
  ∑ w : (∀ q : Fin (b2 j - 1), Dom (.int2 j q)),
    ∏ p : Fin (b2 j), T (.arm2 j p) (arm2Assign j p xL xR w)

/-- Zipped cycle tensor network on `C_{k+m+2}` from any synchronized `Θ`-graph network `T`. -/
noncomputable def zipNet {K : Type} [Field K] {k m : ℕ} {b1 b2 : Fin k → ℕ}
    {Dom : ThetaLeg k m b1 b2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ v : ThetaVert k m b1 b2, HNTensorK K Dom (thetaParInc k m b1 b2 v)) :
    ∀ i : Fin (k + m + 2), HNTensorK K (ZipDom Dom) (cycleInc (k + m + 2) i) :=
  fun i x =>
    if hi0 : i.val = 0 then
      have h0 : (⟨0, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i := by
        rw [show (⟨0, by omega⟩ : Fin (k + m + 2)) = i from Fin.ext hi0.symm]; simp [cycleInc]
      have h1 : (⟨1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i := by
        rw [show (⟨1, by omega⟩ : Fin (k + m + 2)) = i + 1 by
          ext; simp [Fin.val_add, hi0, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]]
        simp [cycleInc]
      let pCut := zipEquivCut Dom ⟨0, by omega⟩ (x ⟨⟨1, by omega⟩, h1⟩)
      let pW3 := zipEquivWire3 Dom ⟨m, by omega⟩ (by
        have hEq : wire3ToCycle (k := k) (m := m) ⟨m, by omega⟩ = ⟨0, by omega⟩ := by simp [wire3ToCycle]
        exact hEq.symm ▸ x ⟨⟨0, by omega⟩, h0⟩)
      T .hubH (fun l =>
        if hA : l.val = .wire3 ⟨m, by omega⟩ then hA.symm ▸ pW3
        else if hB : l.val = .cut1 ⟨0, by omega⟩ then hB.symm ▸ pCut.1
        else (by have hm : l.val = .wire3 ⟨m, by omega⟩ ∨ l.val = .cut1 ⟨0, by omega⟩ ∨ l.val = .cut2 ⟨0, by omega⟩ := by
                   simpa only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] using l.2
                 exact (hm.resolve_left hA).resolve_left hB : l.val = .cut2 ⟨0, by omega⟩).symm ▸ pCut.2)
    else if hik : i.val ≤ k then
      let j : Fin k := ⟨i.val - 1, by omega⟩
      have hL : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i := by
        have : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) = i := Fin.ext (by dsimp [j]; omega)
        rw [this]; simp [cycleInc]
      have hR : (⟨j.val + 2, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i := by
        have : i + 1 = ⟨j.val + 2, by omega⟩ := by
          ext; simp [Fin.val_add, j, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2),
            Nat.mod_eq_of_lt (by omega : i.val + 1 < k + m + 2)]; omega
        rw [← this]; simp [cycleInc]
      let pL := zipEquivCut Dom ⟨j.val, by omega⟩ (x ⟨⟨j.val + 1, by omega⟩, hL⟩)
      let pR := zipEquivCut Dom ⟨j.val + 1, by omega⟩ (x ⟨⟨j.val + 2, by omega⟩, hR⟩)
      arm1BlockEval T j pL.1 pR.1 * arm2BlockEval T j pL.2 pR.2
    else if hiK : i.val = k + 1 then
      have hL : (⟨k + 1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i := by
        rw [show (⟨k + 1, by omega⟩ : Fin (k + m + 2)) = i from Fin.ext hiK.symm]; simp [cycleInc]
      have hR : wire3ToCycle (k := k) ⟨0, by omega⟩ ∈ cycleInc (k + m + 2) i := by
        have : i + 1 = wire3ToCycle (k := k) ⟨0, by omega⟩ := by
          have hOne : (1 : Fin (k + m + 2)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
          ext; unfold wire3ToCycle; split_ifs with hm0
          · dsimp only at hm0 ⊢
            rw [Fin.val_add, hiK, hOne, show k + 1 + 1 = k + m + 2 by omega, Nat.mod_self]
          · dsimp only at hm0 ⊢
            rw [Fin.val_add, hiK, hOne, Nat.mod_eq_of_lt (by omega : k + 1 + 1 < k + m + 2)]
        rw [← this]; simp [cycleInc]
      let pCut := zipEquivCut Dom ⟨k, by omega⟩ (x ⟨⟨k + 1, by omega⟩, hL⟩)
      let pW3 := zipEquivWire3 Dom ⟨0, by omega⟩ (x ⟨wire3ToCycle (k := k) ⟨0, by omega⟩, hR⟩)
      T .hubK (fun l =>
        if hA : l.val = .cut1 ⟨k, by omega⟩ then hA.symm ▸ pCut.1
        else if hB : l.val = .cut2 ⟨k, by omega⟩ then hB.symm ▸ pCut.2
        else (by have hm : l.val = .cut1 ⟨k, by omega⟩ ∨ l.val = .cut2 ⟨k, by omega⟩ ∨ l.val = .wire3 ⟨0, by omega⟩ := by
                   simpa only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] using l.2
                 exact (hm.resolve_left hA).resolve_left hB : l.val = .wire3 ⟨0, by omega⟩).symm ▸ pW3)
    else
      let t : Fin m := ⟨i.val - (k + 2), by omega⟩
      have hL : wire3ToCycle (k := k) ⟨t.val, by omega⟩ ∈ cycleInc (k + m + 2) i := by
        have : wire3ToCycle (k := k) ⟨t.val, by omega⟩ = i := by
          ext; unfold wire3ToCycle
          have hlt : ¬ ((⟨t.val, by omega⟩ : Fin (m + 1)).val = m) := by dsimp only; omega
          simp only [eq_false hlt, ↓reduceDIte]; dsimp only [t]; omega
        rw [this]; simp [cycleInc]
      have hR : wire3ToCycle (k := k) ⟨t.val + 1, by omega⟩ ∈ cycleInc (k + m + 2) i := by
        have : i + 1 = wire3ToCycle (k := k) ⟨t.val + 1, by omega⟩ := by
          have hOne : (1 : Fin (k + m + 2)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
          ext; unfold wire3ToCycle; split_ifs with htm
          · dsimp only [t] at htm ⊢
            rw [Fin.val_add, hOne, show i.val + 1 = k + m + 2 by omega, Nat.mod_self]
          · dsimp only [t] at htm ⊢
            rw [Fin.val_add, hOne, Nat.mod_eq_of_lt (by omega : i.val + 1 < k + m + 2)]
            omega
        rw [← this]; simp [cycleInc]
      let pL := zipEquivWire3 Dom ⟨t.val, by omega⟩ (x ⟨wire3ToCycle (k := k) ⟨t.val, by omega⟩, hL⟩)
      let pR := zipEquivWire3 Dom ⟨t.val + 1, by omega⟩ (x ⟨wire3ToCycle (k := k) ⟨t.val + 1, by omega⟩, hR⟩)
      T (.arm3 t) (fun l =>
        if hA : l.val = .wire3 ⟨t.val, by omega⟩ then hA.symm ▸ pL
        else (by have hm : l.val = .wire3 ⟨t.val, by omega⟩ ∨ l.val = .wire3 ⟨t.val + 1, by omega⟩ := by
                   simpa only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] using l.2
                 exact hm.resolve_left hA : l.val = .wire3 ⟨t.val + 1, by omega⟩).symm ▸ pR)

/-- Exact boundary correspondence between `thetaPreimage C` on the `Θ`-graph and `C` on `C_{k+m+2}`! -/
lemma boundaryLegs_thetaPreimage {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (hb1 : ∀ j, 1 ≤ b1 j) (hb2 : ∀ j, 1 ≤ b2 j) (C : Finset (Fin (k + m + 2))) :
    (∀ c : Fin (k + 1), ThetaLeg.cut1 c ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C) ↔
      (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ boundaryLegs (cycleInc (k + m + 2)) C) ∧
    (∀ c : Fin (k + 1), ThetaLeg.cut2 c ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C) ↔
      (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ boundaryLegs (cycleInc (k + m + 2)) C) ∧
    (∀ r : Fin (m + 1), ThetaLeg.wire3 r ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C) ↔
      wire3ToCycle (k := k) r ∈ boundaryLegs (cycleInc (k + m + 2)) C) ∧
    (∀ (j : Fin k) (q : Fin (b1 j - 1)),
      ThetaLeg.int1 j q ∉ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)) ∧
    (∀ (j : Fin k) (q : Fin (b2 j - 1)),
      ThetaLeg.int2 j q ∉ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)) := by
  have hEp := thetaParInc_endpoints (k := k) (m := m) hb1 hb2
  have hMem : ∀ v : ThetaVert k m b1 b2, v ∈ thetaPreimage C ↔ thetaPi v ∈ C := by
    intro v; simp [thetaPreimage]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, hMem]
    constructor
    · rintro ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩
      exact ⟨⟨thetaPi v1, hv1, (hEp.1 c (thetaPi v1)).mp ⟨v1, rfl, hl1⟩⟩,
             ⟨thetaPi v2, hv2, (hEp.1 c (thetaPi v2)).mp ⟨v2, rfl, hl2⟩⟩⟩
    · rintro ⟨⟨i1, hi1, hl1⟩, ⟨i2, hi2, hl2⟩⟩
      rcases (hEp.1 c i1).mpr hl1 with ⟨v1, rfl, hv1⟩
      rcases (hEp.1 c i2).mpr hl2 with ⟨v2, rfl, hv2⟩
      exact ⟨⟨v1, hi1, hv1⟩, ⟨v2, hi2, hv2⟩⟩
  · intro c
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, hMem]
    constructor
    · rintro ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩
      exact ⟨⟨thetaPi v1, hv1, (hEp.2.1 c (thetaPi v1)).mp ⟨v1, rfl, hl1⟩⟩,
             ⟨thetaPi v2, hv2, (hEp.2.1 c (thetaPi v2)).mp ⟨v2, rfl, hl2⟩⟩⟩
    · rintro ⟨⟨i1, hi1, hl1⟩, ⟨i2, hi2, hl2⟩⟩
      rcases (hEp.2.1 c i1).mpr hl1 with ⟨v1, rfl, hv1⟩
      rcases (hEp.2.1 c i2).mpr hl2 with ⟨v2, rfl, hv2⟩
      exact ⟨⟨v1, hi1, hv1⟩, ⟨v2, hi2, hv2⟩⟩
  · intro r
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, hMem]
    constructor
    · rintro ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩
      exact ⟨⟨thetaPi v1, hv1, (hEp.2.2.1 r (thetaPi v1)).mp ⟨v1, rfl, hl1⟩⟩,
             ⟨thetaPi v2, hv2, (hEp.2.2.1 r (thetaPi v2)).mp ⟨v2, rfl, hl2⟩⟩⟩
    · rintro ⟨⟨i1, hi1, hl1⟩, ⟨i2, hi2, hl2⟩⟩
      rcases (hEp.2.2.1 r i1).mpr hl1 with ⟨v1, rfl, hv1⟩
      rcases (hEp.2.2.1 r i2).mpr hl2 with ⟨v2, rfl, hv2⟩
      exact ⟨⟨v1, hi1, hv1⟩, ⟨v2, hi2, hv2⟩⟩
  · intro j q hB
    rcases (Finset.mem_filter.mp hB).2 with ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩
    rw [hMem] at hv1 hv2
    rw [hEp.2.2.2.1 j q v1 hl1] at hv1
    rw [hEp.2.2.2.1 j q v2 hl2] at hv2
    exact hv2 hv1
  · intro j q hB
    rcases (Finset.mem_filter.mp hB).2 with ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩
    rw [hMem] at hv1 hv2
    rw [hEp.2.2.2.2 j q v1 hl1] at hv1
    rw [hEp.2.2.2.2 j q v2 hl2] at hv2
    exact hv2 hv1

/-- Canonical bijection between boundary leg assignments on `thetaPreimage C` and `C` (with `ZipDom`). -/
noncomputable def zipBoundaryEquiv {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (hb1 : ∀ j, 1 ≤ b1 j) (hb2 : ∀ j, 1 ≤ b2 j)
    (Dom : ThetaLeg k m b1 b2 → Type) (C : Finset (Fin (k + m + 2))) :
    LegAssign Dom (boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)) ≃
      LegAssign (ZipDom Dom) (boundaryLegs (cycleInc (k + m + 2)) C) :=
  let hB := boundaryLegs_thetaPreimage (k := k) (m := m) hb1 hb2 C
  { toFun := fun x l =>
      if h : 1 ≤ l.val.val ∧ l.val.val ≤ k + 1 then
        let c : Fin (k + 1) := ⟨l.val.val - 1, by omega⟩
        have hlEq : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) = l.val := Fin.ext (by dsimp [c]; omega)
        have h1 : ThetaLeg.cut1 c ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C) :=
          (hB.1 c).mpr (hlEq.symm ▸ l.2)
        have h2 : ThetaLeg.cut2 c ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C) :=
          (hB.2.1 c).mpr (hlEq.symm ▸ l.2)
        hlEq ▸ (zipEquivCut Dom c).symm (x ⟨.cut1 c, h1⟩, x ⟨.cut2 c, h2⟩)
      else
        let r := cycleToWire3 l.val h
        have hlEq : wire3ToCycle (k := k) r = l.val := wire3ToCycle_cycleToWire3 l.val h
        have h3 : ThetaLeg.wire3 r ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C) :=
          (hB.2.2.1 r).mpr (hlEq.symm ▸ l.2)
        hlEq ▸ (zipEquivWire3 Dom r).symm (x ⟨.wire3 r, h3⟩)
    invFun := fun y l =>
      match l with
      | ⟨.cut1 c, hl⟩ => (zipEquivCut Dom c (y ⟨⟨c.val + 1, by omega⟩, (hB.1 c).mp hl⟩)).1
      | ⟨.cut2 c, hl⟩ => (zipEquivCut Dom c (y ⟨⟨c.val + 1, by omega⟩, (hB.2.1 c).mp hl⟩)).2
      | ⟨.wire3 r, hl⟩ => zipEquivWire3 Dom r (y ⟨wire3ToCycle (k := k) r, (hB.2.2.1 r).mp hl⟩)
      | ⟨.int1 j q, hl⟩ => False.elim (hB.2.2.2.1 j q hl)
      | ⟨.int2 j q, hl⟩ => False.elim (hB.2.2.2.2 j q hl)
    left_inv := fun x => by
      funext ⟨lv, hlv⟩
      cases lv with
      | cut1 c =>
        dsimp only
        have h : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ k + 1 := by omega
        simp only [eq_true h, ↓reduceDIte]
        have hc : (⟨c.val + 1 - 1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (Nat.add_sub_cancel c.val 1)
        have hCast : ∀ {c' : Fin (k + 1)} (heq : c' = c)
            (hlEq : (⟨c'.val + 1, by omega⟩ : Fin (k + m + 2)) = ⟨c.val + 1, by omega⟩)
            (h1 : ThetaLeg.cut1 c' ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C))
            (h2 : ThetaLeg.cut2 c' ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)),
            (zipEquivCut Dom c (hlEq ▸ (zipEquivCut Dom c').symm (x ⟨.cut1 c', h1⟩, x ⟨.cut2 c', h2⟩))).1 =
            x ⟨.cut1 c, hlv⟩ := by
          intro c' heq hlEq h1 h2; subst heq; simp only [Equiv.apply_symm_apply]
        exact hCast hc (Fin.ext (congrArg (· + 1) (Nat.add_sub_cancel c.val 1))) _ _
      | cut2 c =>
        dsimp only
        have h : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ k + 1 := by omega
        simp only [eq_true h, ↓reduceDIte]
        have hc : (⟨c.val + 1 - 1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (Nat.add_sub_cancel c.val 1)
        have hCast : ∀ {c' : Fin (k + 1)} (heq : c' = c)
            (hlEq : (⟨c'.val + 1, by omega⟩ : Fin (k + m + 2)) = ⟨c.val + 1, by omega⟩)
            (h1 : ThetaLeg.cut1 c' ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C))
            (h2 : ThetaLeg.cut2 c' ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)),
            (zipEquivCut Dom c (hlEq ▸ (zipEquivCut Dom c').symm (x ⟨.cut1 c', h1⟩, x ⟨.cut2 c', h2⟩))).2 =
            x ⟨.cut2 c, hlv⟩ := by
          intro c' heq hlEq h1 h2; subst heq; simp only [Equiv.apply_symm_apply]
        exact hCast hc (Fin.ext (congrArg (· + 1) (Nat.add_sub_cancel c.val 1))) _ _
      | wire3 r =>
        dsimp only
        have h : ¬ (1 ≤ (wire3ToCycle (k := k) r).val ∧ (wire3ToCycle (k := k) r).val ≤ k + 1) :=
          wire3ToCycle_not_cut r
        simp only [eq_false h, ↓reduceDIte]
        have hr : cycleToWire3 (wire3ToCycle (k := k) r) h = r := cycleToWire3_wire3ToCycle r
        have hCast : ∀ {r' : Fin (m + 1)} (heq : r' = r)
            (hlEq : wire3ToCycle (k := k) r' = wire3ToCycle (k := k) r)
            (h3 : ThetaLeg.wire3 r' ∈ boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)),
            zipEquivWire3 Dom r (hlEq ▸ (zipEquivWire3 Dom r').symm (x ⟨.wire3 r', h3⟩)) = x ⟨.wire3 r, hlv⟩ := by
          intro r' heq hlEq h3; subst heq; exact Equiv.apply_symm_apply _ _
        exact hCast hr _ _
      | int1 j q => exact False.elim (hB.2.2.2.1 j q hlv)
      | int2 j q => exact False.elim (hB.2.2.2.2 j q hlv)
    right_inv := fun y => by
      funext ⟨lv, hlv⟩
      dsimp only
      by_cases h : 1 ≤ lv.val ∧ lv.val ≤ k + 1
      · simp only [eq_true h, ↓reduceDIte]
        let c : Fin (k + 1) := ⟨lv.val - 1, by omega⟩
        have hlEq : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) = lv := Fin.ext (by dsimp [c]; omega)
        exact eqRec_equiv_symm_apply hlEq (hlEq.symm ▸ hlv) hlv (zipEquivCut Dom c) y
      · simp only [eq_false h, ↓reduceDIte]
        let r := cycleToWire3 lv h
        have hlEq : wire3ToCycle (k := k) r = lv := wire3ToCycle_cycleToWire3 lv h
        exact eqRec_equiv_symm_apply hlEq (hlEq.symm ▸ hlv) hlv (zipEquivWire3 Dom r) y }

/-- **Core Zipping Contraction Identity (`evalSubTNK_zipNet`):**
Over **ANY field `K`**, for EVERY cycle scope `C : Finset (Fin (k + m + 2))`, evaluating `zipNet T`
on `(C, boundaryLegs C)` matches evaluating `T` on `(thetaPreimage C, boundaryLegs (thetaPreimage C))`
through `zipBoundaryEquiv`! -/
theorem evalSubTNK_zipNet {K : Type} [Field K] {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (hb1 : ∀ j, 1 ≤ b1 j) (hb2 : ∀ j, 1 ≤ b2 j)
    {Dom : ThetaLeg k m b1 b2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ v : ThetaVert k m b1 b2, HNTensorK K Dom (thetaParInc k m b1 b2 v))
    (C : Finset (Fin (k + m + 2)))
    (x : LegAssign Dom (boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C))) :
    evalSubTNK (cycleInc (k + m + 2)) (zipNet T) C (boundaryLegs (cycleInc (k + m + 2)) C)
        (zipBoundaryEquiv hb1 hb2 Dom C x) =
      evalSubTNK (thetaParInc k m b1 b2) T (thetaPreimage C)
        (boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)) x := by
  let S := thetaPreimage (b1 := b1) (b2 := b2) C
  let OS := boundaryLegs (thetaParInc k m b1 b2) S
  let OC := boundaryLegs (cycleInc (k + m + 2)) C
  let WS := S.biUnion (thetaParInc k m b1 b2) \ OS
  let WC := C.biUnion (cycleInc (k + m + 2)) \ OC
  have hEp := thetaParInc_endpoints (k := k) (m := m) hb1 hb2
  have hB := boundaryLegs_thetaPreimage (k := k) (m := m) hb1 hb2 C
  -- Classify legs in `WS` vs `WC` + block-internal wires!
  have hMemWS :
      (∀ c : Fin (k + 1), ThetaLeg.cut1 c ∈ WS ↔ (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ WC) ∧
      (∀ c : Fin (k + 1), ThetaLeg.cut2 c ∈ WS ↔ (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ WC) ∧
      (∀ r : Fin (m + 1), ThetaLeg.wire3 r ∈ WS ↔ wire3ToCycle (k := k) r ∈ WC) ∧
      (∀ (j : Fin k) (q : Fin (b1 j - 1)), ThetaLeg.int1 j q ∈ WS ↔ (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ C) ∧
      (∀ (j : Fin k) (q : Fin (b2 j - 1)), ThetaLeg.int2 j q ∈ WS ↔ (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ C) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c
      simp only [WS, WC, Finset.mem_sdiff, OS, OC, S, hB.1 c]
      simp only [Finset.mem_biUnion, thetaPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨v, hv, hl⟩, hnB⟩; exact ⟨⟨thetaPi v, hv, (hEp.1 c (thetaPi v)).mp ⟨v, rfl, hl⟩⟩, hnB⟩
      · rintro ⟨⟨i, hi, hl⟩, hnB⟩
        rcases (hEp.1 c i).mpr hl with ⟨v, rfl, hv⟩; exact ⟨⟨v, hi, hv⟩, hnB⟩
    · intro c
      simp only [WS, WC, Finset.mem_sdiff, OS, OC, S, hB.2.1 c]
      simp only [Finset.mem_biUnion, thetaPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨v, hv, hl⟩, hnB⟩; exact ⟨⟨thetaPi v, hv, (hEp.2.1 c (thetaPi v)).mp ⟨v, rfl, hl⟩⟩, hnB⟩
      · rintro ⟨⟨i, hi, hl⟩, hnB⟩
        rcases (hEp.2.1 c i).mpr hl with ⟨v, rfl, hv⟩; exact ⟨⟨v, hi, hv⟩, hnB⟩
    · intro r
      simp only [WS, WC, Finset.mem_sdiff, OS, OC, S, hB.2.2.1 r]
      simp only [Finset.mem_biUnion, thetaPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨v, hv, hl⟩, hnB⟩; exact ⟨⟨thetaPi v, hv, (hEp.2.2.1 r (thetaPi v)).mp ⟨v, rfl, hl⟩⟩, hnB⟩
      · rintro ⟨⟨i, hi, hl⟩, hnB⟩
        rcases (hEp.2.2.1 r i).mpr hl with ⟨v, rfl, hv⟩; exact ⟨⟨v, hi, hv⟩, hnB⟩
    · intro j q
      simp only [WS, Finset.mem_sdiff, OS, S, hB.2.2.2.1 j q, not_false_eq_true, and_true]
      simp only [Finset.mem_biUnion, thetaPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, hl⟩; rwa [← hEp.2.2.2.1 j q v hl]
      · intro hjC
        refine ⟨.arm1 j ⟨q.val, by omega⟩, hjC, ?_⟩
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton]; right
        unfold arm1Right
        have hne : q.val + 1 ≠ b1 j := by omega
        simp only [hne, ↓reduceDIte]
    · intro j q
      simp only [WS, Finset.mem_sdiff, OS, S, hB.2.2.2.2 j q, not_false_eq_true, and_true]
      simp only [Finset.mem_biUnion, thetaPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, hl⟩; rwa [← hEp.2.2.2.2 j q v hl]
      · intro hjC
        refine ⟨.arm2 j ⟨q.val, by omega⟩, hjC, ?_⟩
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton]; right
        unfold arm2Right
        have hne : q.val + 1 ≠ b2 j := by omega
        simp only [hne, ↓reduceDIte]
  -- Define per-cycle-vertex internal wire fiber type `IntType i` (`(∀ q, Dom (int1 j q)) × (∀ q, Dom (int2 j q))`
  -- for layer `i = j + 1`, and `PUnit` for hubs and arm-3 vertices)!
  let IntFiber (j : Fin k) : Type :=
    (∀ q : Fin (b1 j - 1), Dom (.int1 j q)) × (∀ q : Fin (b2 j - 1), Dom (.int2 j q))
  let IntType (i : Fin (k + m + 2)) : Type :=
    if h : 1 ≤ i.val ∧ i.val ≤ k then IntFiber ⟨i.val - 1, by omega⟩ else PUnit
  have : ∀ i, Fintype (IntType i) := fun i => by dsimp only [IntType]; split_ifs <;> infer_instance
  let intEquiv (i : Fin (k + m + 2)) (h : 1 ≤ i.val ∧ i.val ≤ k) :
      IntType i ≃ IntFiber ⟨i.val - 1, by omega⟩ :=
    Equiv.cast (by dsimp only [IntType]; simp only [eq_true h, ↓reduceDIte])
  let intEquivUnit (i : Fin (k + m + 2)) (h : ¬ (1 ≤ i.val ∧ i.val ≤ k)) :
      IntType i ≃ PUnit :=
    Equiv.cast (by dsimp only [IntType]; simp only [eq_false h, ↓reduceDIte])
  -- Split `LegAssign Dom WS ≃ LegAssign (ZipDom Dom) WC × (∀ i : C, IntType i.val)`!
  let eSplit : (LegAssign (ZipDom Dom) WC × (∀ i : C, IntType i.val)) ≃ LegAssign Dom WS :=
    { toFun := fun ⟨wC, wInt⟩ l =>
        match l with
        | ⟨.cut1 c, hl⟩ => (zipEquivCut Dom c (wC ⟨⟨c.val + 1, by omega⟩, (hMemWS.1 c).mp hl⟩)).1
        | ⟨.cut2 c, hl⟩ => (zipEquivCut Dom c (wC ⟨⟨c.val + 1, by omega⟩, (hMemWS.2.1 c).mp hl⟩)).2
        | ⟨.wire3 r, hl⟩ => zipEquivWire3 Dom r (wC ⟨wire3ToCycle (k := k) r, (hMemWS.2.2.1 r).mp hl⟩)
        | ⟨.int1 j q, hl⟩ =>
          let i : Fin (k + m + 2) := ⟨j.val + 1, by omega⟩
          have hiC : i ∈ C := (hMemWS.2.2.2.1 j q).mp hl
          have hRange : 1 ≤ i.val ∧ i.val ≤ k := by dsimp [i]; omega
          (intEquiv i hRange (wInt ⟨i, hiC⟩)).1 q
        | ⟨.int2 j q, hl⟩ =>
          let i : Fin (k + m + 2) := ⟨j.val + 1, by omega⟩
          have hiC : i ∈ C := (hMemWS.2.2.2.2 j q).mp hl
          have hRange : 1 ≤ i.val ∧ i.val ≤ k := by dsimp [i]; omega
          (intEquiv i hRange (wInt ⟨i, hiC⟩)).2 q
      invFun := fun wS =>
        (fun l =>
          if h : 1 ≤ l.val.val ∧ l.val.val ≤ k + 1 then
            let c : Fin (k + 1) := ⟨l.val.val - 1, by omega⟩
            have hlEq : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) = l.val := Fin.ext (by dsimp [c]; omega)
            hlEq ▸ (zipEquivCut Dom c).symm
              (wS ⟨.cut1 c, (hMemWS.1 c).mpr (hlEq.symm ▸ l.2)⟩,
               wS ⟨.cut2 c, (hMemWS.2.1 c).mpr (hlEq.symm ▸ l.2)⟩)
          else
            let r := cycleToWire3 l.val h
            have hlEq : wire3ToCycle (k := k) r = l.val := wire3ToCycle_cycleToWire3 l.val h
            hlEq ▸ (zipEquivWire3 Dom r).symm (wS ⟨.wire3 r, (hMemWS.2.2.1 r).mpr (hlEq.symm ▸ l.2)⟩),
         fun i =>
          if h : 1 ≤ i.val.val ∧ i.val.val ≤ k then
            let j : Fin k := ⟨i.val.val - 1, by omega⟩
            have hiEq : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) = i.val := Fin.ext (by dsimp [j]; omega)
            (intEquiv i.val h).symm
              (fun q => wS ⟨.int1 j q, (hMemWS.2.2.2.1 j q).mpr (hiEq.symm ▸ i.2)⟩,
               fun q => wS ⟨.int2 j q, (hMemWS.2.2.2.2 j q).mpr (hiEq.symm ▸ i.2)⟩)
          else
            (intEquivUnit i.val h).symm PUnit.unit)
      left_inv := fun ⟨wC, wInt⟩ => by
        apply Prod.ext
        · funext l
          dsimp only
          by_cases h : 1 ≤ l.val.val ∧ l.val.val ≤ k + 1
          · simp only [eq_true h, ↓reduceDIte]
            let c : Fin (k + 1) := ⟨l.val.val - 1, by omega⟩
            have hlEq : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) = l.val := Fin.ext (by dsimp [c]; omega)
            exact eqRec_equiv_symm_apply hlEq (hlEq.symm ▸ l.2) l.2 (zipEquivCut Dom c) wC
          · simp only [eq_false h, ↓reduceDIte]
            let r := cycleToWire3 l.val h
            have hlEq : wire3ToCycle (k := k) r = l.val := wire3ToCycle_cycleToWire3 l.val h
            exact eqRec_equiv_symm_apply hlEq (hlEq.symm ▸ l.2) l.2 (zipEquivWire3 Dom r) wC
        · funext i
          dsimp only
          by_cases h : 1 ≤ i.val.val ∧ i.val.val ≤ k
          · simp only [eq_true h, ↓reduceDIte]
            apply (intEquiv i.val h).injective
            rw [Equiv.apply_symm_apply]
            let j : Fin k := ⟨i.val.val - 1, by omega⟩
            have hiEq : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) = i.val := Fin.ext (by dsimp [j]; omega)
            have hCast : ∀ {i₁ i₂ : Fin (k + m + 2)} (_ : i₁ = i₂)
                (h1 : i₁ ∈ C) (h2 : i₂ ∈ C)
                (hr1 : 1 ≤ i₁.val ∧ i₁.val ≤ k) (hr2 : 1 ≤ i₂.val ∧ i₂.val ≤ k),
                HEq (intEquiv i₁ hr1 (wInt ⟨i₁, h1⟩)) (intEquiv i₂ hr2 (wInt ⟨i₂, h2⟩)) := by
              rintro i₁ _ rfl _ _ _ _; exact HEq.rfl
            have hEqInt : intEquiv ⟨j.val + 1, by omega⟩ (by dsimp [j]; omega)
                (wInt ⟨⟨j.val + 1, by omega⟩, Eq.mpr (congrArg (· ∈ C) hiEq) i.2⟩) = intEquiv i.val h (wInt i) :=
              eq_of_heq (hCast hiEq _ i.2 (by dsimp [j]; omega) h)
            exact hEqInt
          · simp only [eq_false h, ↓reduceDIte]
            apply (intEquivUnit i.val h).injective
            exact Subsingleton.elim _ _
      right_inv := fun wS => by
        funext ⟨lv, hlv⟩
        cases lv with
        | cut1 c =>
          dsimp only; have h : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ k + 1 := by omega
          simp only [eq_true h, ↓reduceDIte]
          have hc : (⟨c.val + 1 - 1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (Nat.add_sub_cancel c.val 1)
          have hCast : ∀ {c' : Fin (k + 1)} (heq : c' = c)
              (hlEq : (⟨c'.val + 1, by omega⟩ : Fin (k + m + 2)) = ⟨c.val + 1, by omega⟩)
              (h1 : ThetaLeg.cut1 c' ∈ WS) (h2 : ThetaLeg.cut2 c' ∈ WS),
              (zipEquivCut Dom c (hlEq ▸ (zipEquivCut Dom c').symm (wS ⟨.cut1 c', h1⟩, wS ⟨.cut2 c', h2⟩))).1 =
              wS ⟨.cut1 c, hlv⟩ := by
            intro c' heq hlEq h1 h2; subst heq; simp only [Equiv.apply_symm_apply]
          exact hCast hc (Fin.ext (congrArg (· + 1) (Nat.add_sub_cancel c.val 1))) _ _
        | cut2 c =>
          dsimp only; have h : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ k + 1 := by omega
          simp only [eq_true h, ↓reduceDIte]
          have hc : (⟨c.val + 1 - 1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (Nat.add_sub_cancel c.val 1)
          have hCast : ∀ {c' : Fin (k + 1)} (heq : c' = c)
              (hlEq : (⟨c'.val + 1, by omega⟩ : Fin (k + m + 2)) = ⟨c.val + 1, by omega⟩)
              (h1 : ThetaLeg.cut1 c' ∈ WS) (h2 : ThetaLeg.cut2 c' ∈ WS),
              (zipEquivCut Dom c (hlEq ▸ (zipEquivCut Dom c').symm (wS ⟨.cut1 c', h1⟩, wS ⟨.cut2 c', h2⟩))).2 =
              wS ⟨.cut2 c, hlv⟩ := by
            intro c' heq hlEq h1 h2; subst heq; simp only [Equiv.apply_symm_apply]
          exact hCast hc (Fin.ext (congrArg (· + 1) (Nat.add_sub_cancel c.val 1))) _ _
        | wire3 r =>
          dsimp only
          have h : ¬ (1 ≤ (wire3ToCycle (k := k) r).val ∧ (wire3ToCycle (k := k) r).val ≤ k + 1) :=
            wire3ToCycle_not_cut r
          simp only [eq_false h, ↓reduceDIte]
          have hr : cycleToWire3 (wire3ToCycle (k := k) r) h = r := cycleToWire3_wire3ToCycle r
          have hCast : ∀ {r' : Fin (m + 1)} (heq : r' = r)
              (hlEq : wire3ToCycle (k := k) r' = wire3ToCycle (k := k) r)
              (h3 : ThetaLeg.wire3 r' ∈ WS),
              zipEquivWire3 Dom r (hlEq ▸ (zipEquivWire3 Dom r').symm (wS ⟨.wire3 r', h3⟩)) = wS ⟨.wire3 r, hlv⟩ := by
            intro r' heq hlEq h3; subst heq; exact Equiv.apply_symm_apply _ _
          exact hCast hr _ _
        | int1 j q =>
          dsimp only
          have h : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ k := by omega
          simp only [eq_true h, ↓reduceDIte, Equiv.apply_symm_apply]
          have hEq : (⟨j.val + 1 - 1, by omega⟩ : Fin k) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
          have hW : ∀ (j' : Fin k) (_ : j' = j) (q' : Fin (b1 j' - 1)) (_ : HEq q' q)
              (h1 : ThetaLeg.int1 j' q' ∈ WS),
              HEq (wS ⟨.int1 j' q', h1⟩) (wS ⟨.int1 j q, hlv⟩) := by
            rintro j' rfl q' hq h1; cases eq_of_heq hq; exact HEq.rfl
          exact eq_of_heq (hW _ hEq _ HEq.rfl _)
        | int2 j q =>
          dsimp only
          have h : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ k := by omega
          simp only [eq_true h, ↓reduceDIte, Equiv.apply_symm_apply]
          have hEq : (⟨j.val + 1 - 1, by omega⟩ : Fin k) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
          have hW : ∀ (j' : Fin k) (_ : j' = j) (q' : Fin (b2 j' - 1)) (_ : HEq q' q)
              (h1 : ThetaLeg.int2 j' q' ∈ WS),
              HEq (wS ⟨.int2 j' q', h1⟩) (wS ⟨.int2 j q, hlv⟩) := by
            rintro j' rfl q' hq h1; cases eq_of_heq hq; exact HEq.rfl
          exact eq_of_heq (hW _ hEq _ HEq.rfl _) }
  -- Now unfold both sides and match term-by-term via `Fintype.prod_sum`!
  symm; unfold evalSubTNK
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro wC _
  -- For fixed `wC`, define per-cycle-vertex factor `fiberProd i (wi : IntType i)` = product over `thetaPi⁻¹(i)`!
  let fiberVert (i : Fin (k + m + 2)) : Finset (ThetaVert k m b1 b2) :=
    Finset.univ.filter (fun v => thetaPi v = i)
  have hMemS : ∀ {v : ThetaVert k m b1 b2}, thetaPi v ∈ C → v ∈ S :=
    fun hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hPartS : ∀ wInt : (∀ i : C, IntType i.val),
      (∏ v : S, T v.val (fun l =>
        if h : l.val ∈ OS then x ⟨l.val, h⟩
        else eSplit (wC, wInt) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩, h⟩⟩)) =
      ∏ i : C, ∏ v : fiberVert i.val,
        T v.val (fun l =>
          if h : l.val ∈ OS then x ⟨l.val, h⟩
          else eSplit (wC, wInt) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
            ⟨v.val, hMemS (Eq.mpr (congrArg (· ∈ C) (Finset.mem_filter.mp v.2).2) i.2), l.2⟩, h⟩⟩) := by
    intro wInt
    let eV : (Σ i : C, fiberVert i.val) ≃ S :=
      { toFun := fun p => ⟨p.2.val, hMemS (Eq.mpr (congrArg (· ∈ C) (Finset.mem_filter.mp p.2.2).2) p.1.2)⟩
        invFun := fun v => ⟨⟨thetaPi v.val, (Finset.mem_filter.mp v.2).2⟩,
          ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
        left_inv := fun ⟨⟨i, hi⟩, ⟨v, hv⟩⟩ => by
          have hpi : thetaPi v = i := (Finset.mem_filter.mp hv).2
          subst hpi; rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.prod_comp eV, Fintype.prod_sigma]; rfl
  -- Notice each `i : C` only reads `wInt i`! So `∑ wInt, ∏ i, g i (wInt i) = ∏ i, ∑ wi, g i wi`!
  let legValC (i : C) (l : cycleInc (k + m + 2) i.val) : ZipDom Dom l.val :=
    if h : l.val ∈ OC then zipBoundaryEquiv hb1 hb2 Dom C x ⟨l.val, h⟩
    else wC ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i.val, i.2, l.2⟩, h⟩⟩
  have hFiberEq : ∀ (i : C) (wInt : ∀ i' : C, IntType i'.val),
      (∏ v : fiberVert i.val,
        T v.val (fun l =>
          if h : l.val ∈ OS then x ⟨l.val, h⟩
          else eSplit (wC, wInt) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
            ⟨v.val, hMemS (Eq.mpr (congrArg (· ∈ C) (Finset.mem_filter.mp v.2).2) i.2), l.2⟩, h⟩⟩)) =
      if hi0 : i.val.val = 0 then
        zipNet T i.val (legValC i)
      else if hik : i.val.val ≤ k then
        let j : Fin k := ⟨i.val.val - 1, by omega⟩
        have hRange : 1 ≤ i.val.val ∧ i.val.val ≤ k := by omega
        have hL : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val := by
          have : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) = i.val := Fin.ext (by dsimp [j]; omega)
          rw [this]; simp [cycleInc]
        have hR : (⟨j.val + 2, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val := by
          have : i.val + 1 = ⟨j.val + 2, by omega⟩ := by
            ext; simp [Fin.val_add, j, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2),
              Nat.mod_eq_of_lt (by omega : i.val.val + 1 < k + m + 2)]; omega
          rw [← this]; simp [cycleInc]
        let pL := zipEquivCut Dom ⟨j.val, by omega⟩ (legValC i ⟨⟨j.val + 1, by omega⟩, hL⟩)
        let pR := zipEquivCut Dom ⟨j.val + 1, by omega⟩ (legValC i ⟨⟨j.val + 2, by omega⟩, hR⟩)
        let wi := intEquiv i.val hRange (wInt i)
        (∏ p : Fin (b1 j), T (.arm1 j p) (arm1Assign j p pL.1 pR.1 wi.1)) *
        (∏ p : Fin (b2 j), T (.arm2 j p) (arm2Assign j p pL.2 pR.2 wi.2))
      else zipNet T i.val (legValC i) := by
    intro i wInt
    -- Helper: evaluating `x` / `eSplit` on `cut1 c`, `cut2 c`, `wire3 r` matches `zipEquivCut` / `zipEquivWire3` of `legValC i`!
    have hCut1 : ∀ (c : Fin (k + 1)) (hcM : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val)
        (hcU : ThetaLeg.cut1 c ∈ S.biUnion (thetaParInc k m b1 b2)),
        (if h : ThetaLeg.cut1 c ∈ OS then x ⟨.cut1 c, h⟩
         else eSplit (wC, wInt) ⟨.cut1 c, Finset.mem_sdiff.mpr ⟨hcU, h⟩⟩) =
        (zipEquivCut Dom c (legValC i ⟨⟨c.val + 1, by omega⟩, hcM⟩)).1 := by
      intro c hcM hcU
      dsimp only [legValC]
      by_cases hO : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ OC
      · have hOS : ThetaLeg.cut1 c ∈ OS := (hB.1 c).mpr hO
        simp only [hO, hOS, ↓reduceDIte, zipBoundaryEquiv, Equiv.coe_fn_mk]
        have h1 : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ k + 1 := by omega
        simp only [eq_true h1, ↓reduceDIte]
        have hc : (⟨c.val + 1 - 1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (Nat.add_sub_cancel c.val 1)
        have hCast : ∀ {c' : Fin (k + 1)} (heq : c' = c)
            (hlEq : (⟨c'.val + 1, by omega⟩ : Fin (k + m + 2)) = ⟨c.val + 1, by omega⟩)
            (h1' : ThetaLeg.cut1 c' ∈ OS) (h2' : ThetaLeg.cut2 c' ∈ OS),
            x ⟨.cut1 c, hOS⟩ =
            (zipEquivCut Dom c (hlEq ▸ (zipEquivCut Dom c').symm (x ⟨.cut1 c', h1'⟩, x ⟨.cut2 c', h2'⟩))).1 := by
          intro c' heq hlEq h1' h2'; subst heq; simp only [Equiv.apply_symm_apply]
        exact hCast hc (Fin.ext (congrArg (· + 1) (Nat.add_sub_cancel c.val 1))) _ _
      · have hOS : ThetaLeg.cut1 c ∉ OS := fun h => hO ((hB.1 c).mp h)
        simp only [hO, hOS, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
    have hCut2 : ∀ (c : Fin (k + 1)) (hcM : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val)
        (hcU : ThetaLeg.cut2 c ∈ S.biUnion (thetaParInc k m b1 b2)),
        (if h : ThetaLeg.cut2 c ∈ OS then x ⟨.cut2 c, h⟩
         else eSplit (wC, wInt) ⟨.cut2 c, Finset.mem_sdiff.mpr ⟨hcU, h⟩⟩) =
        (zipEquivCut Dom c (legValC i ⟨⟨c.val + 1, by omega⟩, hcM⟩)).2 := by
      intro c hcM hcU
      dsimp only [legValC]
      by_cases hO : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ OC
      · have hOS : ThetaLeg.cut2 c ∈ OS := (hB.2.1 c).mpr hO
        simp only [hO, hOS, ↓reduceDIte, zipBoundaryEquiv, Equiv.coe_fn_mk]
        have h1 : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ k + 1 := by omega
        simp only [eq_true h1, ↓reduceDIte]
        have hc : (⟨c.val + 1 - 1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (Nat.add_sub_cancel c.val 1)
        have hCast : ∀ {c' : Fin (k + 1)} (heq : c' = c)
            (hlEq : (⟨c'.val + 1, by omega⟩ : Fin (k + m + 2)) = ⟨c.val + 1, by omega⟩)
            (h1' : ThetaLeg.cut1 c' ∈ OS) (h2' : ThetaLeg.cut2 c' ∈ OS),
            x ⟨.cut2 c, hOS⟩ =
            (zipEquivCut Dom c (hlEq ▸ (zipEquivCut Dom c').symm (x ⟨.cut1 c', h1'⟩, x ⟨.cut2 c', h2'⟩))).2 := by
          intro c' heq hlEq h1' h2'; subst heq; simp only [Equiv.apply_symm_apply]
        exact hCast hc (Fin.ext (congrArg (· + 1) (Nat.add_sub_cancel c.val 1))) _ _
      · have hOS : ThetaLeg.cut2 c ∉ OS := fun h => hO ((hB.2.1 c).mp h)
        simp only [hO, hOS, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
    have hW3 : ∀ (r : Fin (m + 1)) (hrM : wire3ToCycle (k := k) r ∈ cycleInc (k + m + 2) i.val)
        (hrU : ThetaLeg.wire3 r ∈ S.biUnion (thetaParInc k m b1 b2)),
        (if h : ThetaLeg.wire3 r ∈ OS then x ⟨.wire3 r, h⟩
         else eSplit (wC, wInt) ⟨.wire3 r, Finset.mem_sdiff.mpr ⟨hrU, h⟩⟩) =
        zipEquivWire3 Dom r (legValC i ⟨wire3ToCycle (k := k) r, hrM⟩) := by
      intro r hrM hrU
      dsimp only [legValC]
      by_cases hO : wire3ToCycle (k := k) r ∈ OC
      · have hOS : ThetaLeg.wire3 r ∈ OS := (hB.2.2.1 r).mpr hO
        simp only [hO, hOS, ↓reduceDIte, zipBoundaryEquiv, Equiv.coe_fn_mk]
        have hnc := wire3ToCycle_not_cut (k := k) r
        simp only [eq_false hnc, ↓reduceDIte]
        have hr : cycleToWire3 (wire3ToCycle (k := k) r) hnc = r := cycleToWire3_wire3ToCycle r
        have hCast : ∀ {r' : Fin (m + 1)} (heq : r' = r)
            (hlEq : wire3ToCycle (k := k) r' = wire3ToCycle (k := k) r)
            (h3 : ThetaLeg.wire3 r' ∈ OS),
            zipEquivWire3 Dom r (hlEq ▸ (zipEquivWire3 Dom r').symm (x ⟨.wire3 r', h3⟩)) = x ⟨.wire3 r, hOS⟩ := by
          intro r' heq hlEq h3; subst heq; exact Equiv.apply_symm_apply _ _
        exact (hCast hr _ _).symm
      · have hOS : ThetaLeg.wire3 r ∉ OS := fun h => hO ((hB.2.2.1 r).mp h)
        simp only [hO, hOS, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
    by_cases hi0 : i.val.val = 0
    · simp only [hi0, ↓reduceDIte]
      have hFib : fiberVert i.val = {.hubH} := by
        ext v; simp only [fiberVert, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases v <;> simp [thetaPi, Fin.ext_iff, hi0]
      rw [Finset.prod_eq_single (⟨.hubH, by rw [hFib]; exact Finset.mem_singleton_self _⟩ : fiberVert i.val)]
      · unfold zipNet; simp only [hi0, ↓reduceDIte]
        apply congrArg (T .hubH); funext ⟨lv, hlv⟩
        simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hHubS : ThetaVert.hubH ∈ S :=
          hMemS (Eq.mpr (congrArg (· ∈ C) (Fin.ext (by dsimp [thetaPi]; omega) : thetaPi (b1 := b1) (b2 := b2) .hubH = i.val)) i.2)
        rcases hlv with rfl | rfl | rfl
        · simp only [↓reduceDIte]
          have hEq0 : wire3ToCycle (k := k) (m := m) ⟨m, by omega⟩ = ⟨0, by omega⟩ := by simp [wire3ToCycle]
          have hrM : wire3ToCycle (k := k) ⟨m, by omega⟩ ∈ cycleInc (k + m + 2) i.val := by
            rw [hEq0]; have : i.val = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; simp [cycleInc]
          rw [hW3 ⟨m, by omega⟩ hrM (Finset.mem_biUnion.mpr ⟨.hubH, hHubS, by simp [thetaParInc]⟩)]
          congr 1
          have hCast : ∀ {l' : Fin (k + m + 2)} (heq : l' = ⟨0, by omega⟩)
              (hl' : l' ∈ cycleInc (k + m + 2) i.val)
              (h0' : (⟨0, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val),
              legValC i ⟨l', hl'⟩ = Eq.ndrec (motive := ZipDom Dom) (legValC i ⟨⟨0, by omega⟩, h0'⟩) heq.symm := by
            rintro l' rfl hl' h0'; rfl
          exact hCast hEq0 hrM _
        · simp only [reduceCtorEq, ↓reduceDIte]
          have hcM : (⟨1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val := by
            have : i.val = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]
            have h1 : (⟨0, by omega⟩ : Fin (k + m + 2)) + 1 = ⟨1, by omega⟩ := by
              ext; simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
            rw [← h1]; simp [cycleInc]
          exact hCut1 ⟨0, by omega⟩ hcM (Finset.mem_biUnion.mpr ⟨.hubH, hHubS, by simp [thetaParInc]⟩)
        · simp only [reduceCtorEq, ↓reduceDIte]
          have hcM : (⟨1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val := by
            have : i.val = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]
            have h1 : (⟨0, by omega⟩ : Fin (k + m + 2)) + 1 = ⟨1, by omega⟩ := by
              ext; simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
            rw [← h1]; simp [cycleInc]
          exact hCut2 ⟨0, by omega⟩ hcM (Finset.mem_biUnion.mpr ⟨.hubH, hHubS, by simp [thetaParInc]⟩)
      · intro v _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hFib ▸ v.2))) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hik : i.val.val ≤ k
      · simp only [hi0, hik, ↓reduceDIte]
        let j : Fin k := ⟨i.val.val - 1, by omega⟩
        have hRange : 1 ≤ i.val.val ∧ i.val.val ≤ k := by omega
        have hiEqJ : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) = i.val := Fin.ext (by dsimp [j]; omega)
        have hArm1S : ∀ p : Fin (b1 j), ThetaVert.arm1 j p ∈ S :=
          fun _ => hMemS (Eq.mpr (congrArg (· ∈ C) hiEqJ) i.2)
        have hArm2S : ∀ p : Fin (b2 j), ThetaVert.arm2 j p ∈ S :=
          fun _ => hMemS (Eq.mpr (congrArg (· ∈ C) hiEqJ) i.2)
        let eFib : (Fin (b1 j) ⊕ Fin (b2 j)) ≃ fiberVert i.val :=
          { toFun := fun s => match s with
              | Sum.inl p => ⟨.arm1 j p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiEqJ⟩⟩
              | Sum.inr p => ⟨.arm2 j p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiEqJ⟩⟩
            invFun := fun v =>
              match v with
              | ⟨.arm1 j' p, hv⟩ =>
                have hjj' : j' = j := Fin.ext (by
                  have hpi := (Finset.mem_filter.mp hv).2
                  have := congrArg Fin.val hpi; dsimp [thetaPi, j] at this ⊢; omega)
                Sum.inl (hjj' ▸ p)
              | ⟨.arm2 j' p, hv⟩ =>
                have hjj' : j' = j := Fin.ext (by
                  have hpi := (Finset.mem_filter.mp hv).2
                  have := congrArg Fin.val hpi; dsimp [thetaPi, j] at this ⊢; omega)
                Sum.inr (hjj' ▸ p)
              | ⟨.hubH, hv⟩ => False.elim (by have := congrArg Fin.val (Finset.mem_filter.mp hv).2; dsimp [thetaPi] at this; omega)
              | ⟨.hubK, hv⟩ => False.elim (by have := congrArg Fin.val (Finset.mem_filter.mp hv).2; dsimp [thetaPi] at this; omega)
              | ⟨.arm3 t, hv⟩ => False.elim (by have := congrArg Fin.val (Finset.mem_filter.mp hv).2; dsimp [thetaPi] at this; omega)
            left_inv := fun s => by cases s <;> rfl
            right_inv := fun ⟨v, hv⟩ => by
              cases v with
              | arm1 j' p =>
                have hjj' : j' = j := Fin.ext (by
                  have := congrArg Fin.val (Finset.mem_filter.mp hv).2; dsimp [thetaPi, j] at this ⊢; omega)
                subst hjj'; rfl
              | arm2 j' p =>
                have hjj' : j' = j := Fin.ext (by
                  have := congrArg Fin.val (Finset.mem_filter.mp hv).2; dsimp [thetaPi, j] at this ⊢; omega)
                subst hjj'; rfl
              | hubH => exact False.elim (by have := congrArg Fin.val (Finset.mem_filter.mp hv).2; dsimp [thetaPi] at this; omega)
              | hubK => exact False.elim (by have := congrArg Fin.val (Finset.mem_filter.mp hv).2; dsimp [thetaPi] at this; omega)
              | arm3 t => exact False.elim (by have := congrArg Fin.val (Finset.mem_filter.mp hv).2; dsimp [thetaPi] at this; omega) }
        have hTrans : ∀ {l' l₀ : ThetaLeg k m b1 b2} (heq : l' = l₀)
            (hlU : l' ∈ S.biUnion (thetaParInc k m b1 b2))
            (hcU : l₀ ∈ S.biUnion (thetaParInc k m b1 b2)),
            (if h : l' ∈ OS then x ⟨l', h⟩ else eSplit (wC, wInt) ⟨l', Finset.mem_sdiff.mpr ⟨hlU, h⟩⟩) =
            Eq.ndrec (motive := Dom)
              (if h : l₀ ∈ OS then x ⟨l₀, h⟩ else eSplit (wC, wInt) ⟨l₀, Finset.mem_sdiff.mpr ⟨hcU, h⟩⟩) heq.symm := by
          rintro l' _ rfl _ _; rfl
        have hIntEq : intEquiv ⟨j.val + 1, by omega⟩ (by dsimp [j]; omega)
            (wInt ⟨⟨j.val + 1, by omega⟩, Eq.mpr (congrArg (· ∈ C) hiEqJ) i.2⟩) =
            intEquiv i.val hRange (wInt i) := by
          have hCast : ∀ {i₁ i₂ : Fin (k + m + 2)} (_ : i₁ = i₂)
              (h1 : i₁ ∈ C) (h2 : i₂ ∈ C)
              (hr1 : 1 ≤ i₁.val ∧ i₁.val ≤ k) (hr2 : 1 ≤ i₂.val ∧ i₂.val ≤ k),
              HEq (intEquiv i₁ hr1 (wInt ⟨i₁, h1⟩)) (intEquiv i₂ hr2 (wInt ⟨i₂, h2⟩)) := by
            rintro i₁ _ rfl _ _ _ _; exact HEq.rfl
          exact eq_of_heq (hCast hiEqJ _ i.2 (by dsimp [j]; omega) hRange)
        have hbj1 : b1 ⟨(⟨j.val + 1, by omega⟩ : Fin (k + m + 2)).val - 1, by omega⟩ = b1 j :=
          congrArg b1 (Fin.ext (Nat.add_sub_cancel j.val 1))
        have hbj2 : b2 ⟨(⟨j.val + 1, by omega⟩ : Fin (k + m + 2)).val - 1, by omega⟩ = b2 j :=
          congrArg b2 (Fin.ext (Nat.add_sub_cancel j.val 1))
        rw [← Equiv.prod_comp eFib, Fintype.prod_sum_type]
        congr 1
        · apply Finset.prod_congr rfl; intro p _
          dsimp only [eFib, Equiv.coe_fn_mk]
          apply congrArg (T (.arm1 j p)); funext ⟨lv, hlv⟩
          dsimp only [arm1Assign]
          by_cases hL : lv = arm1Left j p
          · subst hL; rw [dite_eq_left_of_eq_true (eq_true rfl)]
            by_cases hp : p.val = 0
            · rw [dite_eq_left_of_eq_true (eq_true hp)]
              have hEq : arm1Left (m := m) (b2 := b2) j p = .cut1 ⟨j.val, by omega⟩ := by
                unfold arm1Left; simp only [hp, ↓reduceDIte]
              rw [hTrans hEq (Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩)
                (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩)]
              exact congrArg (fun v => Eq.ndrec (motive := Dom) v hEq.symm)
                (hCut1 ⟨j.val, by omega⟩ _ (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩))
            · rw [dite_eq_right_of_eq_false (eq_false hp)]
              have hEq : arm1Left (m := m) (b2 := b2) j p = .int1 j ⟨p.val - 1, by omega⟩ := by
                unfold arm1Left; simp only [hp, ↓reduceDIte]
              rw [hTrans hEq (Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩)
                (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩)]
              apply congrArg (fun v => Eq.ndrec (motive := Dom) v hEq.symm)
              have hnO : ThetaLeg.int1 j ⟨p.val - 1, by omega⟩ ∉ OS := hB.2.2.2.1 j _
              simp only [hnO, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
              exact congrArg (fun z => z.1 ⟨p.val - 1, by have := p.isLt; omega⟩) hIntEq
          · have hR : lv = arm1Right j p := by
              have hm : lv = arm1Left j p ∨ lv = arm1Right j p := by
                simpa only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] using hlv
              exact hm.resolve_left hL
            subst hR; rw [dite_eq_right_of_eq_false (eq_false hL)]
            by_cases hp : p.val + 1 = b1 j
            · rw [dite_eq_left_of_eq_true (eq_true (hp : p.val + 1 = b1 ⟨i.val.val - 1, by omega⟩))]
              have hEq : arm1Right (m := m) (b2 := b2) j p = .cut1 ⟨j.val + 1, by omega⟩ := by
                unfold arm1Right; simp only [hp, ↓reduceDIte]
              rw [hTrans hEq (Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩)
                (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩)]
              exact congrArg (fun v => Eq.ndrec (motive := Dom) v hEq.symm)
                (hCut1 ⟨j.val + 1, by omega⟩ _ (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩))
            · rw [dite_eq_right_of_eq_false (eq_false (hp : ¬ p.val + 1 = b1 ⟨i.val.val - 1, by omega⟩))]
              have hEq : arm1Right (m := m) (b2 := b2) j p = .int1 j ⟨p.val, by omega⟩ := by
                unfold arm1Right; simp only [hp, ↓reduceDIte]
              rw [hTrans hEq (Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩)
                (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm1 j p, hArm1S p, hlv⟩)]
              apply congrArg (fun v => Eq.ndrec (motive := Dom) v hEq.symm)
              have hnO : ThetaLeg.int1 j ⟨p.val, by omega⟩ ∉ OS := hB.2.2.2.1 j _
              simp only [hnO, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
              exact congrArg (fun z => z.1 ⟨p.val, by have := p.isLt; omega⟩) hIntEq
        · apply Finset.prod_congr rfl; intro p _
          dsimp only [eFib, Equiv.coe_fn_mk]
          apply congrArg (T (.arm2 j p)); funext ⟨lv, hlv⟩
          dsimp only [arm2Assign]
          by_cases hL : lv = arm2Left j p
          · subst hL; rw [dite_eq_left_of_eq_true (eq_true rfl)]
            by_cases hp : p.val = 0
            · rw [dite_eq_left_of_eq_true (eq_true hp)]
              have hEq : arm2Left (m := m) (b1 := b1) j p = .cut2 ⟨j.val, by omega⟩ := by
                unfold arm2Left; simp only [hp, ↓reduceDIte]
              rw [hTrans hEq (Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩)
                (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩)]
              exact congrArg (fun v => Eq.ndrec (motive := Dom) v hEq.symm)
                (hCut2 ⟨j.val, by omega⟩ _ (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩))
            · rw [dite_eq_right_of_eq_false (eq_false hp)]
              have hEq : arm2Left (m := m) (b1 := b1) j p = .int2 j ⟨p.val - 1, by omega⟩ := by
                unfold arm2Left; simp only [hp, ↓reduceDIte]
              rw [hTrans hEq (Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩)
                (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩)]
              apply congrArg (fun v => Eq.ndrec (motive := Dom) v hEq.symm)
              have hnO : ThetaLeg.int2 j ⟨p.val - 1, by omega⟩ ∉ OS := hB.2.2.2.2 j _
              simp only [hnO, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
              exact congrArg (fun z => z.2 ⟨p.val - 1, by have := p.isLt; omega⟩) hIntEq
          · have hR : lv = arm2Right j p := by
              have hm : lv = arm2Left j p ∨ lv = arm2Right j p := by
                simpa only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] using hlv
              exact hm.resolve_left hL
            subst hR; rw [dite_eq_right_of_eq_false (eq_false hL)]
            by_cases hp : p.val + 1 = b2 j
            · rw [dite_eq_left_of_eq_true (eq_true (hp : p.val + 1 = b2 ⟨i.val.val - 1, by omega⟩))]
              have hEq : arm2Right (m := m) (b1 := b1) j p = .cut2 ⟨j.val + 1, by omega⟩ := by
                unfold arm2Right; simp only [hp, ↓reduceDIte]
              rw [hTrans hEq (Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩)
                (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩)]
              exact congrArg (fun v => Eq.ndrec (motive := Dom) v hEq.symm)
                (hCut2 ⟨j.val + 1, by omega⟩ _ (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩))
            · rw [dite_eq_right_of_eq_false (eq_false (hp : ¬ p.val + 1 = b2 ⟨i.val.val - 1, by omega⟩))]
              have hEq : arm2Right (m := m) (b1 := b1) j p = .int2 j ⟨p.val, by omega⟩ := by
                unfold arm2Right; simp only [hp, ↓reduceDIte]
              rw [hTrans hEq (Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩)
                (by rw [← hEq]; exact Finset.mem_biUnion.mpr ⟨.arm2 j p, hArm2S p, hlv⟩)]
              apply congrArg (fun v => Eq.ndrec (motive := Dom) v hEq.symm)
              have hnO : ThetaLeg.int2 j ⟨p.val, by omega⟩ ∉ OS := hB.2.2.2.2 j _
              simp only [hnO, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
              exact congrArg (fun z => z.2 ⟨p.val, by have := p.isLt; omega⟩) hIntEq
      · by_cases hiK : i.val.val = k + 1
        · simp only [hi0, hik, ↓reduceDIte]
          have hFib : fiberVert i.val = {.hubK} := by
            ext v; simp only [fiberVert, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            cases v with
            | hubH => exact iff_of_false (fun h => by have := congrArg Fin.val h; dsimp [thetaPi] at this; omega) (fun h => by cases h)
            | hubK => exact iff_of_true (Fin.ext (by dsimp [thetaPi]; omega)) rfl
            | arm1 j _ => exact iff_of_false (fun h => by have := congrArg Fin.val h; dsimp [thetaPi] at this; omega) (fun h => by cases h)
            | arm2 j _ => exact iff_of_false (fun h => by have := congrArg Fin.val h; dsimp [thetaPi] at this; omega) (fun h => by cases h)
            | arm3 t' => exact iff_of_false (fun h => by have := congrArg Fin.val h; dsimp [thetaPi] at this; omega) (fun h => by cases h)
          rw [Finset.prod_eq_single (⟨.hubK, by rw [hFib]; exact Finset.mem_singleton_self _⟩ : fiberVert i.val)]
          · unfold zipNet; simp only [hi0, hik, ↓reduceDIte]; simp only [hiK, ↓reduceDIte]
            apply congrArg (T .hubK); funext ⟨lv, hlv⟩
            simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hlv
            have hHubKS : ThetaVert.hubK ∈ S :=
              hMemS (Eq.mpr (congrArg (· ∈ C) (Fin.ext (by dsimp [thetaPi]; omega) : thetaPi (b1 := b1) (b2 := b2) .hubK = i.val)) i.2)
            rcases hlv with rfl | rfl | rfl
            · simp only [↓reduceDIte]
              exact hCut1 ⟨k, by omega⟩ _ (Finset.mem_biUnion.mpr ⟨.hubK, hHubKS, by simp [thetaParInc]⟩)
            · simp only [reduceCtorEq, ↓reduceDIte]
              exact hCut2 ⟨k, by omega⟩ _ (Finset.mem_biUnion.mpr ⟨.hubK, hHubKS, by simp [thetaParInc]⟩)
            · simp only [reduceCtorEq, ↓reduceDIte]
              exact hW3 ⟨0, by omega⟩ _ (Finset.mem_biUnion.mpr ⟨.hubK, hHubKS, by simp [thetaParInc]⟩)
          · intro v _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hFib ▸ v.2))) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hi0, hik, ↓reduceDIte]
          let t : Fin m := ⟨i.val.val - (k + 2), by omega⟩
          have hFib : fiberVert i.val = {.arm3 t} := by
            ext v; simp only [fiberVert, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            cases v with
            | hubH => exact iff_of_false (fun h => by have := congrArg Fin.val h; dsimp [thetaPi] at this; omega) (fun h => by cases h)
            | hubK => exact iff_of_false (fun h => by have := congrArg Fin.val h; dsimp [thetaPi] at this; omega) (fun h => by cases h)
            | arm1 j _ => exact iff_of_false (fun h => by have := congrArg Fin.val h; dsimp [thetaPi] at this; omega) (fun h => by cases h)
            | arm2 j _ => exact iff_of_false (fun h => by have := congrArg Fin.val h; dsimp [thetaPi] at this; omega) (fun h => by cases h)
            | arm3 t' =>
              constructor
              · intro h; congr 1; apply Fin.ext; have := congrArg Fin.val h; dsimp [thetaPi, t] at this ⊢; omega
              · intro h; injection h with ht'; subst ht'; apply Fin.ext; dsimp [thetaPi, t]; omega
          rw [Finset.prod_eq_single (⟨.arm3 t, by rw [hFib]; exact Finset.mem_singleton_self _⟩ : fiberVert i.val)]
          · unfold zipNet; simp only [hi0, hik, hiK, ↓reduceDIte]
            apply congrArg (T (.arm3 t)); funext ⟨lv, hlv⟩
            simp only [thetaParInc, Finset.mem_insert, Finset.mem_singleton] at hlv
            have hArm3S : ThetaVert.arm3 t ∈ S :=
              hMemS (Eq.mpr (congrArg (· ∈ C) (Fin.ext (by dsimp [thetaPi, t]; omega) : thetaPi (b1 := b1) (b2 := b2) (.arm3 t) = i.val)) i.2)
            rcases hlv with rfl | rfl
            · rw [dite_eq_left_of_eq_true (eq_true rfl)]
              exact hW3 ⟨t.val, by omega⟩ _ (Finset.mem_biUnion.mpr ⟨.arm3 t, hArm3S, by simp [thetaParInc]⟩)
            · have hne : ThetaLeg.wire3 (k := k) (m := m) (b1 := b1) (b2 := b2) ⟨t.val + 1, by omega⟩ ≠
                  .wire3 ⟨t.val, by omega⟩ := fun h => by injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega
              rw [dite_eq_right_of_eq_false (eq_false hne)]
              exact hW3 ⟨t.val + 1, by omega⟩ _ (Finset.mem_biUnion.mpr ⟨.arm3 t, hArm3S, by simp [thetaParInc]⟩)
          · intro v _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hFib ▸ v.2))) hne
          · intro h; exact absurd (Finset.mem_univ _) h
  -- Finally apply `Fintype.prod_sum` across `i : C`!
  refine (Finset.sum_congr rfl fun wInt _ =>
    (hPartS wInt).trans (Finset.prod_congr rfl fun i _ => hFiberEq i wInt)).trans ?_
  let gTerm (i : C) (wi : IntType i.val) : K :=
    if hi0 : i.val.val = 0 then zipNet T i.val (legValC i)
    else if hik : i.val.val ≤ k then
      let j : Fin k := ⟨i.val.val - 1, by omega⟩
      have hRange : 1 ≤ i.val.val ∧ i.val.val ≤ k := by omega
      have hL : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val := by
        have : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) = i.val := Fin.ext (by dsimp [j]; omega)
        rw [this]; simp [cycleInc]
      have hR : (⟨j.val + 2, by omega⟩ : Fin (k + m + 2)) ∈ cycleInc (k + m + 2) i.val := by
        have : i.val + 1 = ⟨j.val + 2, by omega⟩ := by
          ext; simp [Fin.val_add, j, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2),
            Nat.mod_eq_of_lt (by omega : i.val.val + 1 < k + m + 2)]; omega
        rw [← this]; simp [cycleInc]
      let pL := zipEquivCut Dom ⟨j.val, by omega⟩ (legValC i ⟨⟨j.val + 1, by omega⟩, hL⟩)
      let pR := zipEquivCut Dom ⟨j.val + 1, by omega⟩ (legValC i ⟨⟨j.val + 2, by omega⟩, hR⟩)
      let wip := intEquiv i.val hRange wi
      (∏ p : Fin (b1 j), T (.arm1 j p) (arm1Assign j p pL.1 pR.1 wip.1)) *
      (∏ p : Fin (b2 j), T (.arm2 j p) (arm2Assign j p pL.2 pR.2 wip.2))
    else zipNet T i.val (legValC i)
  change (∑ wInt : (∀ i : C, IntType i.val), ∏ i : C, gTerm i (wInt i)) =
      ∏ i : C, zipNet T i.val (legValC i)
  rw [← Fintype.prod_sum gTerm]
  apply Finset.prod_congr rfl; intro i _
  dsimp only [gTerm]
  by_cases hi0 : i.val.val = 0
  · simp only [hi0, ↓reduceDIte]
    have hnf : ¬ (1 ≤ i.val.val ∧ i.val.val ≤ k) := by omega
    rw [← Equiv.sum_comp (intEquivUnit i.val hnf).symm, Fintype.sum_unique]
  · by_cases hik : i.val.val ≤ k
    · simp only [hi0, hik, ↓reduceDIte]
      have hRange : 1 ≤ i.val.val ∧ i.val.val ≤ k := by omega
      rw [← Equiv.sum_comp (intEquiv i.val hRange).symm, Fintype.sum_prod_type]
      simp_rw [Equiv.apply_symm_apply, ← Finset.mul_sum, ← Finset.sum_mul]
      unfold zipNet arm1BlockEval arm2BlockEval
      simp only [hi0, hik, ↓reduceDIte]
    · simp only [hi0, hik, ↓reduceDIte]
      have hnf : ¬ (1 ≤ i.val.val ∧ i.val.val ≤ k) := by omega
      rw [← Equiv.sum_comp (intEquivUnit i.val hnf).symm, Fintype.sum_unique]

/-! #### Reverse Construction (`unzipNet`) & Exact Equivalence -/

/-- Unzipped leg domain on the `Θ`-graph from a cycle domain `DomC : Fin (k + m + 2) → Type`:
arm 2 gets `PUnit`; arm 1 internal wires get the block's output domain `DomC (j + 2)`. -/
def UnzipDom {k m : ℕ} {b1 b2 : Fin k → ℕ} (DomC : Fin (k + m + 2) → Type) :
    ThetaLeg k m b1 b2 → Type
  | .cut1 c => DomC ⟨c.val + 1, by omega⟩
  | .cut2 _ => PUnit.{1}
  | .int1 j _ => DomC ⟨j.val + 2, by omega⟩
  | .int2 _ _ => PUnit.{1}
  | .wire3 r => DomC (wire3ToCycle (k := k) r)

instance instFintypeUnzipDom {k m : ℕ} {b1 b2 : Fin k → ℕ} (DomC : Fin (k + m + 2) → Type)
    [∀ l, Fintype (DomC l)] (l : ThetaLeg k m b1 b2) : Fintype (UnzipDom DomC l) := by
  cases l <;> dsimp only [UnzipDom] <;> infer_instance

instance instDecidableEqUnzipDom {k m : ℕ} {b1 b2 : Fin k → ℕ} (DomC : Fin (k + m + 2) → Type)
    [∀ l, DecidableEq (DomC l)] (l : ThetaLeg k m b1 b2) : DecidableEq (UnzipDom DomC l) := by
  cases l <;> dsimp only [UnzipDom] <;> infer_instance

/-- Canonical equivalence `ZipDom (UnzipDom DomC) l ≃ DomC l`. -/
def zipUnzipDomEquiv {k m : ℕ} {b1 b2 : Fin k → ℕ} (DomC : Fin (k + m + 2) → Type)
    (l : Fin (k + m + 2)) : ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC) l ≃ DomC l :=
  if h : 1 ≤ l.val ∧ l.val ≤ k + 1 then
    let c : Fin (k + 1) := ⟨l.val - 1, by omega⟩
    have hl : l = ⟨c.val + 1, by omega⟩ := Fin.ext (by dsimp [c]; omega)
    (Equiv.cast (congrArg (ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC)) hl)).trans
      ((zipEquivCut (UnzipDom (b1 := b1) (b2 := b2) DomC) c).trans
        ((Equiv.prodPUnit _).trans (Equiv.cast (congrArg DomC hl.symm))))
  else
    let r := cycleToWire3 l h
    have hl : l = wire3ToCycle (k := k) r := (wire3ToCycle_cycleToWire3 l h).symm
    (Equiv.cast (congrArg (ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC)) hl)).trans
      ((zipEquivWire3 (UnzipDom (b1 := b1) (b2 := b2) DomC) r).trans
        (Equiv.cast (congrArg DomC hl.symm)))

private lemma zipUnzipDomEquiv_cut {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (DomC : Fin (k + m + 2) → Type) (c : Fin (k + 1))
    (z : ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC) ⟨c.val + 1, by omega⟩) :
    zipUnzipDomEquiv (b1 := b1) (b2 := b2) DomC ⟨c.val + 1, by omega⟩ z =
      (zipEquivCut (UnzipDom (b1 := b1) (b2 := b2) DomC) c z).1 := by
  unfold zipUnzipDomEquiv
  have h : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ k + 1 := by omega
  simp only [eq_true h, ↓reduceDIte]
  have hc : (⟨c.val + 1 - 1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (Nat.add_sub_cancel c.val 1)
  have hGen : ∀ (c' : Fin (k + 1)) (_ : c' = c)
      (hl : (⟨c.val + 1, by omega⟩ : Fin (k + m + 2)) = ⟨c'.val + 1, by omega⟩),
      ((Equiv.cast (congrArg (ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC)) hl)).trans
        ((zipEquivCut (UnzipDom (b1 := b1) (b2 := b2) DomC) c').trans
          ((Equiv.prodPUnit _).trans (Equiv.cast (congrArg DomC hl.symm))))) z =
      (zipEquivCut (UnzipDom (b1 := b1) (b2 := b2) DomC) c z).1 := by
    rintro c' rfl hl; rfl
  exact hGen _ hc (Fin.ext (congrArg (· + 1) (Nat.add_sub_cancel c.val 1)).symm)

private lemma zipUnzipDomEquiv_wire3 {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (DomC : Fin (k + m + 2) → Type) (r : Fin (m + 1))
    (z : ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC) (wire3ToCycle (k := k) r)) :
    zipUnzipDomEquiv (b1 := b1) (b2 := b2) DomC (wire3ToCycle (k := k) r) z =
      zipEquivWire3 (UnzipDom (b1 := b1) (b2 := b2) DomC) r z := by
  unfold zipUnzipDomEquiv
  have h := wire3ToCycle_not_cut (k := k) r
  simp only [eq_false h, ↓reduceDIte]
  have hr : cycleToWire3 (wire3ToCycle (k := k) r) h = r := cycleToWire3_wire3ToCycle r
  have hGen : ∀ (r' : Fin (m + 1)) (_ : r' = r)
      (hl : wire3ToCycle (k := k) r = wire3ToCycle (k := k) r'),
      ((Equiv.cast (congrArg (ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC)) hl)).trans
        ((zipEquivWire3 (UnzipDom (b1 := b1) (b2 := b2) DomC) r').trans
          (Equiv.cast (congrArg DomC hl.symm)))) z =
      zipEquivWire3 (UnzipDom (b1 := b1) (b2 := b2) DomC) r z := by
    rintro r' rfl hl; rfl
  exact hGen _ hr (wire3ToCycle_cycleToWire3 _ h).symm

/-- Unzipped `Θ`-network from any cycle network `TC` on `C_{k+m+2}`:
arm 2 is constant `1` on `PUnit`, arm 1 places `TC (j + 1)` at position `0` and identity deltas `δ`
on positions `1 .. b1 j - 1`. -/
def unzipNet {K : Type} [Field K] {k m : ℕ} {b1 b2 : Fin k → ℕ}
    {DomC : Fin (k + m + 2) → Type} [∀ l, DecidableEq (DomC l)]
    (TC : ∀ i : Fin (k + m + 2), HNTensorK K DomC (cycleInc (k + m + 2) i)) :
    ∀ v : ThetaVert k m b1 b2, HNTensorK K (UnzipDom DomC) (thetaParInc k m b1 b2 v)
  | .hubH, x =>
    TC ⟨0, by omega⟩ (fun l =>
      if h0 : l.val = ⟨0, by omega⟩ then
        have hEq : wire3ToCycle (k := k) (m := m) ⟨m, by omega⟩ = l.val := by rw [h0]; simp [wire3ToCycle]
        domCast DomC hEq (x ⟨.wire3 ⟨m, by omega⟩, by simp [thetaParInc]⟩)
      else
        have h1 : (⟨1, by omega⟩ : Fin (k + m + 2)) = l.val := by
          have hm : l.val = ⟨0, by omega⟩ ∨ l.val = (⟨0, by omega⟩ : Fin (k + m + 2)) + 1 := by
            simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using l.2
          have h := hm.resolve_left h0
          rw [h]; ext; simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
        domCast DomC h1 (x ⟨.cut1 ⟨0, by omega⟩, by simp [thetaParInc]⟩))
  | .hubK, x =>
    TC ⟨k + 1, by omega⟩ (fun l =>
      if hL : l.val = ⟨k + 1, by omega⟩ then
        domCast DomC hL.symm (x ⟨.cut1 ⟨k, by omega⟩, by simp [thetaParInc]⟩)
      else
        have hR : wire3ToCycle (k := k) ⟨0, by omega⟩ = l.val := by
          have hm : l.val = ⟨k + 1, by omega⟩ ∨ l.val = (⟨k + 1, by omega⟩ : Fin (k + m + 2)) + 1 := by
            simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using l.2
          have hOne : (1 : Fin (k + m + 2)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
          rw [hm.resolve_left hL]; ext; unfold wire3ToCycle; split_ifs with hm0
          · dsimp only at hm0 ⊢
            rw [Fin.val_add, hOne]; dsimp only
            rw [show k + 1 + 1 = k + m + 2 by omega, Nat.mod_self]
          · dsimp only at hm0 ⊢
            rw [Fin.val_add, hOne]; dsimp only
            rw [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < k + m + 2)]
        domCast DomC hR (x ⟨.wire3 ⟨0, by omega⟩, by simp [thetaParInc]⟩))
  | .arm2 _ _, _ => 1
  | .arm3 t, x =>
    TC ⟨k + 2 + t.val, by omega⟩ (fun l =>
      if hL : l.val = wire3ToCycle (k := k) ⟨t.val, by omega⟩ then
        domCast DomC hL.symm (x ⟨.wire3 ⟨t.val, by omega⟩, by simp [thetaParInc]⟩)
      else
        have hR : wire3ToCycle (k := k) ⟨t.val + 1, by omega⟩ = l.val := by
          have hm : l.val = ⟨k + 2 + t.val, by omega⟩ ∨ l.val = (⟨k + 2 + t.val, by omega⟩ : Fin (k + m + 2)) + 1 := by
            simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using l.2
          have hL' : l.val ≠ ⟨k + 2 + t.val, by omega⟩ := by
            intro heq; apply hL; rw [heq]; ext; unfold wire3ToCycle
            have hne : ¬ ((⟨t.val, by omega⟩ : Fin (m + 1)).val = m) := by dsimp only; omega
            simp only [eq_false hne, ↓reduceDIte]
          have hOne : (1 : Fin (k + m + 2)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
          rw [hm.resolve_left hL']; ext; unfold wire3ToCycle; split_ifs with htm
          · dsimp only at htm ⊢
            rw [Fin.val_add, hOne]; dsimp only
            rw [show k + 2 + t.val + 1 = k + m + 2 by omega, Nat.mod_self]
          · dsimp only at htm ⊢
            rw [Fin.val_add, hOne]; dsimp only
            rw [Nat.mod_eq_of_lt (by omega : k + 2 + t.val + 1 < k + m + 2)]; omega
        domCast DomC hR (x ⟨.wire3 ⟨t.val + 1, by omega⟩, by simp [thetaParInc]⟩))
  | .arm1 j p, x =>
    -- Domain of `arm1Right j p` is ALWAYS `DomC ⟨j.val + 2, _⟩`, and domain of `arm1Left j p` is `DomC ⟨j.val + 1, _⟩`
    -- if `p.val = 0`, else `DomC ⟨j.val + 2, _⟩`!
    let lL : Fin (k + m + 2) := ⟨j.val + 1, by omega⟩
    let lR : Fin (k + m + 2) := ⟨j.val + 2, by omega⟩
    have hRdom : UnzipDom (b1 := b1) (b2 := b2) DomC (arm1Right j p) = DomC lR := by
      unfold arm1Right; split_ifs <;> rfl
    let xR : DomC lR := Eq.mp hRdom (x ⟨arm1Right j p, arm1Right_mem_thetaParInc j p⟩)
    if hp : p.val = 0 then
      have hLdom : UnzipDom (b1 := b1) (b2 := b2) DomC (arm1Left j p) = DomC lL := by
        unfold arm1Left; simp only [hp, ↓reduceDIte]; rfl
      let xL : DomC lL := Eq.mp hLdom (x ⟨arm1Left j p, arm1Left_mem_thetaParInc j p⟩)
      TC lL (fun l =>
        if hL : l.val = lL then domCast DomC hL.symm xL
        else
          have hR : lR = l.val := by
            have hm : l.val = lL ∨ l.val = lL + 1 := by
              simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using l.2
            rw [hm.resolve_left hL]; ext; dsimp only [lL, lR]
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2),
              Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < k + m + 2)]
          domCast DomC hR xR)
    else
      have hLdom : UnzipDom (b1 := b1) (b2 := b2) DomC (arm1Left j p) = DomC lR := by
        unfold arm1Left; simp only [hp, ↓reduceDIte]; rfl
      let xL : DomC lR := Eq.mp hLdom (x ⟨arm1Left j p, arm1Left_mem_thetaParInc j p⟩)
      if xL = xR then 1 else 0

/-- Zipping `unzipNet TC` recovers `TC` identically along `zipUnzipDomEquiv`! -/
lemma zipNet_unzipNet_eq {K : Type} [Field K] {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (hb1 : ∀ j, 1 ≤ b1 j)
    {DomC : Fin (k + m + 2) → Type} [∀ l, Fintype (DomC l)] [∀ l, DecidableEq (DomC l)]
    (TC : ∀ i : Fin (k + m + 2), HNTensorK K DomC (cycleInc (k + m + 2) i))
    (i : Fin (k + m + 2)) (x : LegAssign (ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC)) (cycleInc (k + m + 2) i)) :
    zipNet (unzipNet (b1 := b1) (b2 := b2) TC) i x =
      TC i (fun l => zipUnzipDomEquiv (b1 := b1) (b2 := b2) DomC l.val (x l)) := by
  -- Helper: `arm1BlockEval (unzipNet TC) j xL xR = TC (j + 1) (xL, xR)`!
  have hArm1 : ∀ (j : Fin k)
      (xL : UnzipDom (b1 := b1) (b2 := b2) DomC (.cut1 ⟨j.val, by omega⟩))
      (xR : UnzipDom (b1 := b1) (b2 := b2) DomC (.cut1 ⟨j.val + 1, by omega⟩)),
      arm1BlockEval (unzipNet (b1 := b1) (b2 := b2) TC) j xL xR =
        TC ⟨j.val + 1, by omega⟩ (fun l =>
          if hL : l.val = ⟨j.val + 1, by omega⟩ then domCast DomC hL.symm xL
          else domCast DomC (show (⟨j.val + 2, by omega⟩ : Fin (k + m + 2)) = l.val by
            have hm : l.val = ⟨j.val + 1, by omega⟩ ∨ l.val = (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) + 1 := by
              simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using l.2
            rw [hm.resolve_left hL]; ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2),
              Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < k + m + 2)]) xR) := by
    intro j xL xR
    let lL : Fin (k + m + 2) := ⟨j.val + 1, by omega⟩
    let lR : Fin (k + m + 2) := ⟨j.val + 2, by omega⟩
    let xL' : DomC lL := xL
    let xR' : DomC lR := xR
    have hEvalR : ∀ (p : Fin (b1 j)) (w : ∀ q : Fin (b1 j - 1), UnzipDom (b1 := b1) (b2 := b2) DomC (.int1 j q))
        (hRdom : UnzipDom (b1 := b1) (b2 := b2) DomC (arm1Right j p) = DomC lR),
        Eq.mp hRdom (arm1Assign (Dom := UnzipDom (b1 := b1) (b2 := b2) DomC) j p xL xR w
            ⟨arm1Right j p, arm1Right_mem_thetaParInc j p⟩) =
          if hp : p.val + 1 = b1 j then xR' else (w ⟨p.val, by omega⟩ : DomC lR) := by
      intro p w hRdom
      dsimp only [arm1Assign]
      simp only [(arm1Left_ne_arm1Right j p).symm, ↓reduceDIte]
      by_cases hp : p.val + 1 = b1 j
      · simp only [hp, ↓reduceDIte]
        exact cast_eqRec_dom (UnzipDom (b1 := b1) (b2 := b2) DomC) (b := .cut1 ⟨j.val + 1, by omega⟩)
          (by unfold arm1Right; simp only [hp, ↓reduceDIte]) xR hRdom
      · simp only [hp, ↓reduceDIte]
        exact cast_eqRec_dom (UnzipDom (b1 := b1) (b2 := b2) DomC) (b := .int1 j ⟨p.val, by omega⟩)
          (by unfold arm1Right; simp only [hp, ↓reduceDIte]) (w ⟨p.val, by omega⟩) hRdom
    have hEvalL0 : ∀ (p : Fin (b1 j)) (hp : p.val = 0)
        (w : ∀ q : Fin (b1 j - 1), UnzipDom (b1 := b1) (b2 := b2) DomC (.int1 j q))
        (hLdom : UnzipDom (b1 := b1) (b2 := b2) DomC (arm1Left j p) = DomC lL),
        Eq.mp hLdom (arm1Assign (Dom := UnzipDom (b1 := b1) (b2 := b2) DomC) j p xL xR w
            ⟨arm1Left j p, arm1Left_mem_thetaParInc j p⟩) = xL' := by
      intro p hp w hLdom
      dsimp only [arm1Assign]; simp only [hp, ↓reduceDIte]
      exact cast_eqRec_dom (UnzipDom (b1 := b1) (b2 := b2) DomC) (b := .cut1 ⟨j.val, by omega⟩)
        (by unfold arm1Left; simp only [hp, ↓reduceDIte]) xL hLdom
    have hEvalLpos : ∀ (p : Fin (b1 j)) (hp : p.val ≠ 0)
        (w : ∀ q : Fin (b1 j - 1), UnzipDom (b1 := b1) (b2 := b2) DomC (.int1 j q))
        (hLdom : UnzipDom (b1 := b1) (b2 := b2) DomC (arm1Left j p) = DomC lR),
        Eq.mp hLdom (arm1Assign (Dom := UnzipDom (b1 := b1) (b2 := b2) DomC) j p xL xR w
            ⟨arm1Left j p, arm1Left_mem_thetaParInc j p⟩) = (w ⟨p.val - 1, by omega⟩ : DomC lR) := by
      intro p hp w hLdom
      dsimp only [arm1Assign]; simp only [hp, ↓reduceDIte]
      exact cast_eqRec_dom (UnzipDom (b1 := b1) (b2 := b2) DomC) (b := .int1 j ⟨p.val - 1, by omega⟩)
        (by unfold arm1Left; simp only [hp, ↓reduceDIte]) (w ⟨p.val - 1, by omega⟩) hLdom
    unfold arm1BlockEval
    let wConst : ∀ q : Fin (b1 j - 1), UnzipDom (b1 := b1) (b2 := b2) DomC (.int1 j q) := fun _ => xR
    rw [Finset.sum_eq_single wConst]
    · -- At `w = wConst`, `p = 0` gives `TC (j + 1) (xL, xR)` and all `p > 0` give `1`!
      rw [Finset.prod_eq_single (⟨0, hb1 j⟩ : Fin (b1 j))]
      · dsimp only [unzipNet]
        simp only [↓reduceDIte]
        rw [hEvalL0 ⟨0, hb1 j⟩ rfl wConst, hEvalR ⟨0, hb1 j⟩ wConst]
        have hRconst : (if hp : (⟨0, hb1 j⟩ : Fin (b1 j)).val + 1 = b1 j then xR' else (wConst ⟨0, by omega⟩ : DomC lR)) = xR' := by
          by_cases hp : (⟨0, hb1 j⟩ : Fin (b1 j)).val + 1 = b1 j
          · exact dite_eq_left_of_eq_true (eq_true hp)
          · exact dite_eq_right_of_eq_false (eq_false hp)
        rw [hRconst]
      · intro p _ hp0
        have hpv : p.val ≠ 0 := fun h => hp0 (Fin.ext h)
        dsimp only [unzipNet]
        simp only [hpv, ↓reduceDIte]
        rw [hEvalLpos p hpv wConst, hEvalR p wConst]
        have hRconst : (if hp : p.val + 1 = b1 j then xR' else (wConst ⟨p.val, by omega⟩ : DomC lR)) = xR' := by
          by_cases hp : p.val + 1 = b1 j
          · exact dite_eq_left_of_eq_true (eq_true hp)
          · exact dite_eq_right_of_eq_false (eq_false hp)
        rw [hRconst]
        change (if xR' = xR' then (1 : K) else 0) = 1
        exact ite_eq_left_iff.mpr (fun h => absurd rfl h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hne
      -- Some `q` has `w q ≠ xR`; pick the LARGEST `q` with `w q ≠ xR`, then factor `p = q + 1` vanishes!
      let w' : Fin (b1 j - 1) → DomC lR := fun q => w q
      have hex : ∃ q : Fin (b1 j - 1), w' q ≠ xR' := by
        by_contra hall; push Not at hall
        exact hne (funext fun q => hall q)
      let bad : Finset (Fin (b1 j - 1)) := Finset.univ.filter (fun q => w' q ≠ xR')
      have hBadNE : bad.Nonempty := by rcases hex with ⟨q, hq⟩; exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
      let qMax := bad.max' hBadNE
      have hqMaxBad : w' qMax ≠ xR' := (Finset.mem_filter.mp (Finset.max'_mem bad hBadNE)).2
      let p : Fin (b1 j) := ⟨qMax.val + 1, by omega⟩
      apply Finset.prod_eq_zero (Finset.mem_univ p)
      have hpv : p.val ≠ 0 := by dsimp [p]; omega
      dsimp only [unzipNet]
      simp only [hpv, ↓reduceDIte]
      rw [hEvalLpos p hpv w, hEvalR p w]
      have hLval : (w ⟨p.val - 1, by omega⟩ : DomC lR) = w' qMax :=
        congrArg w' (Fin.ext (Nat.add_sub_cancel qMax.val 1))
      have hRval : (if hp : p.val + 1 = b1 j then xR' else (w ⟨p.val, by omega⟩ : DomC lR)) = xR' := by
        change (if hp : p.val + 1 = b1 j then xR' else w' ⟨p.val, by omega⟩) = xR'
        by_cases hp : p.val + 1 = b1 j
        · exact dite_eq_left_of_eq_true (eq_true hp)
        · rw [dite_eq_right_of_eq_false (eq_false hp)]
          by_contra hbad'
          have hmem : (⟨p.val, by omega⟩ : Fin (b1 j - 1)) ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad'⟩
          have hle : p.val ≤ qMax.val := Finset.le_max' bad ⟨p.val, by omega⟩ hmem
          dsimp [p] at hle; omega
      rw [hLval, hRval]
      exact ite_eq_right_iff.mpr (fun h => absurd h hqMaxBad)
    · intro h; exact absurd (Finset.mem_univ wConst) h
  have hArm2 : ∀ (j : Fin k)
      (xL : UnzipDom (b1 := b1) (b2 := b2) DomC (.cut2 ⟨j.val, by omega⟩))
      (xR : UnzipDom (b1 := b1) (b2 := b2) DomC (.cut2 ⟨j.val + 1, by omega⟩)),
      arm2BlockEval (unzipNet (b1 := b1) (b2 := b2) TC) j xL xR = 1 := by
    intro j xL xR; unfold arm2BlockEval
    let w0 : ∀ q : Fin (b2 j - 1), UnzipDom (b1 := b1) (b2 := b2) DomC (.int2 j q) := fun _ => PUnit.unit
    rw [Finset.sum_eq_single w0]
    · exact Finset.prod_eq_one fun _ _ => rfl
    · intro w _ hne
      exact absurd (funext fun q => Subsingleton.elim (α := PUnit.{1}) (w q) PUnit.unit) hne
    · intro h; exact absurd (Finset.mem_univ w0) h
  have hGen : ∀ (i₀ : Fin (k + m + 2)) (_ : i₀ = i)
      (f : LegAssign DomC (cycleInc (k + m + 2) i₀))
      (g : LegAssign DomC (cycleInc (k + m + 2) i)),
      (∀ (lv : Fin (k + m + 2)) (h1 : lv ∈ cycleInc (k + m + 2) i₀) (h2 : lv ∈ cycleInc (k + m + 2) i),
        f ⟨lv, h1⟩ = g ⟨lv, h2⟩) → TC i₀ f = TC i g := by
    rintro i₀ rfl f g hfg
    exact congrArg (TC i₀) (funext fun ⟨lv, hlv⟩ => hfg lv hlv hlv)
  unfold zipNet
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte]
    have hiEq : (⟨0, by omega⟩ : Fin (k + m + 2)) = i := Fin.ext hi0.symm
    dsimp only [unzipNet]
    refine hGen ⟨0, by omega⟩ hiEq _ _ (fun lv hlv1 hlv2 => ?_)
    by_cases h0 : lv = ⟨0, by omega⟩
    · subst h0; simp only [↓reduceDIte]
      have hEq : wire3ToCycle (k := k) (m := m) ⟨m, by omega⟩ = ⟨0, by omega⟩ := by simp [wire3ToCycle]
      have hW : ∀ (l0 : Fin (k + m + 2)) (heq : wire3ToCycle (k := k) (m := m) ⟨m, by omega⟩ = l0)
          (hl0 : l0 ∈ cycleInc (k + m + 2) i),
          domCast DomC heq (zipEquivWire3 (UnzipDom (b1 := b1) (b2 := b2) DomC) ⟨m, by omega⟩
            (Eq.ndrec (motive := ZipDom (UnzipDom (b1 := b1) (b2 := b2) DomC)) (x ⟨l0, hl0⟩) heq.symm)) =
            zipUnzipDomEquiv (b1 := b1) (b2 := b2) DomC l0 (x ⟨l0, hl0⟩) := by
        rintro l0 rfl hl0; exact (zipUnzipDomEquiv_wire3 DomC ⟨m, by omega⟩ _).symm
      exact hW ⟨0, by omega⟩ hEq hlv2
    · have h1 : lv = ⟨1, by omega⟩ := by
        have hm : lv = ⟨0, by omega⟩ ∨ lv = (⟨0, by omega⟩ : Fin (k + m + 2)) + 1 := by
          simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using hlv1
        rw [hm.resolve_left h0]; ext; simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
      subst h1; simp only [h0, reduceCtorEq, ↓reduceDIte]
      exact (zipUnzipDomEquiv_cut DomC ⟨0, by omega⟩ _).symm
  · by_cases hik : i.val ≤ k
    · simp only [hi0, hik, ↓reduceDIte]
      let j : Fin k := ⟨i.val - 1, by omega⟩
      have hiEq : (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) = i := Fin.ext (by dsimp [j]; omega)
      rw [hArm1 j, hArm2 j, mul_one]
      refine hGen ⟨j.val + 1, by omega⟩ hiEq _ _ (fun lv hlv1 hlv2 => ?_)
      by_cases hL : lv = ⟨j.val + 1, by omega⟩
      · subst hL; simp only [↓reduceDIte]
        exact (zipUnzipDomEquiv_cut DomC ⟨j.val, by omega⟩ _).symm
      · have hR : lv = ⟨j.val + 2, by omega⟩ := by
          have hm : lv = ⟨j.val + 1, by omega⟩ ∨ lv = (⟨j.val + 1, by omega⟩ : Fin (k + m + 2)) + 1 := by
            simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using hlv1
          rw [hm.resolve_left hL]; ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + m + 2),
            Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < k + m + 2)]
        subst hR; simp only [hL, ↓reduceDIte]
        exact (zipUnzipDomEquiv_cut DomC ⟨j.val + 1, by omega⟩ _).symm
    · by_cases hiK : i.val = k + 1
      · simp only [hi0, hik, ↓reduceDIte]; simp only [hiK, ↓reduceDIte]
        have hiEq : (⟨k + 1, by omega⟩ : Fin (k + m + 2)) = i := Fin.ext hiK.symm
        dsimp only [unzipNet]
        refine hGen ⟨k + 1, by omega⟩ hiEq _ _ (fun lv hlv1 hlv2 => ?_)
        by_cases hL : lv = ⟨k + 1, by omega⟩
        · subst hL; simp only [↓reduceDIte]
          exact (zipUnzipDomEquiv_cut DomC ⟨k, by omega⟩ _).symm
        · have hR : lv = wire3ToCycle (k := k) ⟨0, by omega⟩ := by
            have hm : lv = ⟨k + 1, by omega⟩ ∨ lv = (⟨k + 1, by omega⟩ : Fin (k + m + 2)) + 1 := by
              simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using hlv1
            have hOne : (1 : Fin (k + m + 2)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
            rw [hm.resolve_left hL]; ext; unfold wire3ToCycle; split_ifs with hm0
            · dsimp only at hm0 ⊢
              rw [Fin.val_add, hOne]; dsimp only
              rw [show k + 1 + 1 = k + m + 2 by omega, Nat.mod_self]
            · dsimp only at hm0 ⊢
              rw [Fin.val_add, hOne]; dsimp only
              rw [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < k + m + 2)]
          subst hR; simp only [hL, reduceCtorEq, ↓reduceDIte]
          exact (zipUnzipDomEquiv_wire3 DomC ⟨0, by omega⟩ _).symm
      · simp only [hi0, hik, hiK, ↓reduceDIte]
        let t : Fin m := ⟨i.val - (k + 2), by omega⟩
        have htEq : (⟨k + 2 + t.val, by omega⟩ : Fin (k + m + 2)) = i := Fin.ext (by dsimp [t]; omega)
        dsimp only [unzipNet]
        refine hGen ⟨k + 2 + t.val, by omega⟩ htEq _ _ (fun lv hlv1 hlv2 => ?_)
        by_cases hL : lv = wire3ToCycle (k := k) ⟨t.val, by omega⟩
        · subst hL; dsimp only [t]; simp only [↓reduceDIte]
          exact (zipUnzipDomEquiv_wire3 DomC ⟨t.val, by omega⟩ _).symm
        · have hR : lv = wire3ToCycle (k := k) ⟨t.val + 1, by omega⟩ := by
            have hm : lv = ⟨k + 2 + t.val, by omega⟩ ∨ lv = (⟨k + 2 + t.val, by omega⟩ : Fin (k + m + 2)) + 1 := by
              simpa only [cycleInc, Finset.mem_insert, Finset.mem_singleton] using hlv1
            have hL' : lv ≠ ⟨k + 2 + t.val, by omega⟩ := by
              intro h; apply hL; rw [h]; ext; unfold wire3ToCycle
              have hne : ¬ ((⟨t.val, by omega⟩ : Fin (m + 1)).val = m) := by dsimp only; omega
              simp only [eq_false hne, ↓reduceDIte]
            have hOne : (1 : Fin (k + m + 2)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k + m + 2)]
            rw [hm.resolve_left hL']; ext; unfold wire3ToCycle; split_ifs with htm
            · dsimp only at htm ⊢
              rw [Fin.val_add, hOne]; dsimp only
              rw [show k + 2 + t.val + 1 = k + m + 2 by omega, Nat.mod_self]
            · dsimp only at htm ⊢
              rw [Fin.val_add, hOne]; dsimp only
              rw [Nat.mod_eq_of_lt (by omega : k + 2 + t.val + 1 < k + m + 2)]; omega
          have hneW : ThetaLeg.wire3 (k := k) (m := m) (b1 := b1) (b2 := b2) ⟨t.val + 1, by omega⟩ ≠
              .wire3 ⟨t.val, by omega⟩ := fun h => by
            injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega
          subst hR; dsimp only [t] at hL hneW ⊢; simp only [hL, hneW, ↓reduceDIte]
          exact (zipUnzipDomEquiv_wire3 DomC ⟨t.val + 1, by omega⟩ _).symm

/-- Helper: reindexing a leg domain along equivalences `e l : Dom₁ l ≃ Dom₂ l` preserves `evalSubTNK`. -/
private lemma evalSubTNK_domEquiv {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (inc : E → Finset L) (e : ∀ l, Dom₁ l ≃ Dom₂ l)
    (T₁ : ∀ a : E, HNTensorK K Dom₁ (inc a)) (T₂ : ∀ a : E, HNTensorK K Dom₂ (inc a))
    (hT : ∀ a x, T₁ a x = T₂ a (fun l => e l.val (x l)))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom₁ O) :
    evalSubTNK inc T₁ A O x = evalSubTNK inc T₂ A O (fun l => e l.val (x l)) := by
  let eW : LegAssign Dom₁ (A.biUnion inc \ O) ≃ LegAssign Dom₂ (A.biUnion inc \ O) :=
    { toFun := fun w l => e l.val (w l)
      invFun := fun w l => (e l.val).symm (w l)
      left_inv := fun w => by funext l; exact Equiv.symm_apply_apply _ _
      right_inv := fun w => by funext l; exact Equiv.apply_symm_apply _ _ }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW.symm]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.prod_congr rfl; intro a _
  rw [hT a.val]
  apply congrArg (T₂ a.val); funext l
  by_cases hO : l.val ∈ O
  · simp only [hO, ↓reduceDIte]
  · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]

/-- **HEADLINE THEOREM 3C (`theta_parallelPath_entailsK_iff`):**
Over **ANY field `K`**, for ANY synchronized two-arm `Θ`-graph (`k ≥ 1` paired layers of block
lengths `b1, b2 ≥ 1` and `m ≥ 0` third-arm vertices) and ANY family `C_Prem` of cycle scopes on
`C_{k+m+2}`, all-dimension tensor entailment on the synchronized `Θ`-graph is **EXACTLY EQUIVALENT**
to all-dimension tensor entailment on the single cycle `C_{k+m+2}`! -/
theorem theta_parallelPath_entailsK_iff (K : Type) [Field K]
    {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (hb1 : ∀ j, 1 ≤ b1 j) (hb2 : ∀ j, 1 ≤ b2 j)
    (C_Prem : Finset (Finset (Fin (k + m + 2)))) :
    HyperTNEntailsK K (thetaParInc k m b1 b2)
      (C_Prem.image (fun C => (thetaPreimage C, boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)))) ↔
    HyperTNEntailsK K (cycleInc (k + m + 2))
      (C_Prem.image (fun C => (C, boundaryLegs (cycleInc (k + m + 2)) C))) := by
  have hPreUniv : thetaPreimage (k := k) (m := m) (b1 := b1) (b2 := b2) Finset.univ = Finset.univ := by
    ext v; simp [thetaPreimage]
  have hBdryUnivC : boundaryLegs (cycleInc (k + m + 2)) Finset.univ = ∅ := by
    ext l; simp [boundaryLegs]
  have hBdryUnivT : boundaryLegs (thetaParInc k m b1 b2) Finset.univ = ∅ := by
    ext l; simp [boundaryLegs]
  constructor
  · -- `Θ`-entailment → Cycle entailment (via `unzipNet` + `evalSubTNK_zipNet`!)
    intro hEntT DomC _ _ TC₁ TC₂ hPremC
    have hUnzipEq : ∀ (TC : ∀ i, HNTensorK K DomC (cycleInc (k + m + 2) i))
        (C : Finset (Fin (k + m + 2)))
        (x : LegAssign (UnzipDom (b1 := b1) (b2 := b2) DomC) (boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C))),
        evalSubTNK (thetaParInc k m b1 b2) (unzipNet TC) (thetaPreimage C)
            (boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)) x =
          evalSubTNK (cycleInc (k + m + 2)) TC C (boundaryLegs (cycleInc (k + m + 2)) C)
            (fun l => zipUnzipDomEquiv DomC l.val (zipBoundaryEquiv hb1 hb2 (UnzipDom DomC) C x l)) := by
      intro TC C x
      rw [← evalSubTNK_zipNet hb1 hb2 (unzipNet TC) C x]
      exact evalSubTNK_domEquiv (cycleInc (k + m + 2)) (zipUnzipDomEquiv DomC)
        (zipNet (unzipNet TC)) TC (zipNet_unzipNet_eq hb1 TC) C _ _
    have hPremT : ∀ p ∈ C_Prem.image (fun C => (thetaPreimage C, boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C))),
        evalSubTNK (thetaParInc k m b1 b2) (unzipNet TC₁) p.1 p.2 =
        evalSubTNK (thetaParInc k m b1 b2) (unzipNet TC₂) p.1 p.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨C, hC, rfl⟩
      funext x
      rw [hUnzipEq TC₁ C x, hUnzipEq TC₂ C x,
          hPremC (C, boundaryLegs (cycleInc (k + m + 2)) C) (Finset.mem_image.mpr ⟨C, hC, rfl⟩)]
    have hFullT := congrFun (hEntT (UnzipDom DomC) (unzipNet TC₁) (unzipNet TC₂) hPremT) emptyLegAssign
    funext x₀; rw [legAssign_empty_eq x₀]
    have hEqF : ∀ (TC : ∀ i, HNTensorK K DomC (cycleInc (k + m + 2) i)),
        evalFullTNK (thetaParInc k m b1 b2) (unzipNet TC) ∅ emptyLegAssign =
        evalFullTNK (cycleInc (k + m + 2)) TC ∅ emptyLegAssign := by
      intro TC
      have hGenT : ∀ (S : Finset (ThetaVert k m b1 b2)) (O : Finset (ThetaLeg k m b1 b2))
          (_ : S = Finset.univ) (_ : O = ∅) (f : LegAssign (UnzipDom (b1 := b1) (b2 := b2) DomC) O),
          evalSubTNK (thetaParInc k m b1 b2) (unzipNet TC) S O f =
            evalFullTNK (thetaParInc k m b1 b2) (unzipNet TC) ∅ emptyLegAssign := by
        rintro S O rfl rfl f
        exact congrArg (evalSubTNK (thetaParInc k m b1 b2) (unzipNet TC) Finset.univ ∅) (legAssign_empty_eq f)
      have hGenC : ∀ (O : Finset (Fin (k + m + 2))) (_ : O = ∅) (f : LegAssign DomC O),
          evalSubTNK (cycleInc (k + m + 2)) TC Finset.univ O f =
            evalFullTNK (cycleInc (k + m + 2)) TC ∅ emptyLegAssign := by
        rintro O rfl f
        exact congrArg (evalSubTNK (cycleInc (k + m + 2)) TC Finset.univ ∅) (legAssign_empty_eq f)
      have hBdryPre : boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage Finset.univ) = ∅ := by
        rw [hPreUniv]; exact hBdryUnivT
      let xEmp : LegAssign (UnzipDom (b1 := b1) (b2 := b2) DomC)
          (boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage Finset.univ)) :=
        fun l => False.elim (Finset.notMem_empty l.val (hBdryPre ▸ l.2))
      have h := hUnzipEq TC Finset.univ xEmp
      exact (hGenT _ _ hPreUniv hBdryPre xEmp).symm.trans (h.trans (hGenC _ hBdryUnivC _))
    rw [← hEqF TC₁, ← hEqF TC₂]
    exact hFullT
  · -- Cycle entailment → `Θ`-entailment (via `zipNet` + `evalSubTNK_zipNet`!)
    intro hEntC Dom _ _ T₁ T₂ hPremT
    have hPremC : ∀ p ∈ C_Prem.image (fun C => (C, boundaryLegs (cycleInc (k + m + 2)) C)),
        evalSubTNK (cycleInc (k + m + 2)) (zipNet T₁) p.1 p.2 =
        evalSubTNK (cycleInc (k + m + 2)) (zipNet T₂) p.1 p.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨C, hC, rfl⟩
      funext y
      let x := (zipBoundaryEquiv hb1 hb2 Dom C).symm y
      have hy : y = zipBoundaryEquiv hb1 hb2 Dom C x := ((zipBoundaryEquiv hb1 hb2 Dom C).apply_symm_apply y).symm
      rw [hy, evalSubTNK_zipNet hb1 hb2 T₁ C x, evalSubTNK_zipNet hb1 hb2 T₂ C x,
          hPremT _ (Finset.mem_image.mpr ⟨C, hC, rfl⟩)]
    have hFullC := congrFun (hEntC (ZipDom Dom) (zipNet T₁) (zipNet T₂) hPremC) emptyLegAssign
    funext x₀; rw [legAssign_empty_eq x₀]
    have hEqF : ∀ (T : ∀ v, HNTensorK K Dom (thetaParInc k m b1 b2 v)),
        evalFullTNK (cycleInc (k + m + 2)) (zipNet T) ∅ emptyLegAssign =
        evalFullTNK (thetaParInc k m b1 b2) T ∅ emptyLegAssign := by
      intro T
      have hGenC : ∀ (O : Finset (Fin (k + m + 2))) (_ : O = ∅) (f : LegAssign (ZipDom Dom) O),
          evalSubTNK (cycleInc (k + m + 2)) (zipNet T) Finset.univ O f =
            evalFullTNK (cycleInc (k + m + 2)) (zipNet T) ∅ emptyLegAssign := by
        rintro O rfl f
        exact congrArg (evalSubTNK (cycleInc (k + m + 2)) (zipNet T) Finset.univ ∅) (legAssign_empty_eq f)
      have hGenT : ∀ (S : Finset (ThetaVert k m b1 b2)) (O : Finset (ThetaLeg k m b1 b2))
          (_ : S = Finset.univ) (_ : O = ∅) (f : LegAssign Dom O),
          evalSubTNK (thetaParInc k m b1 b2) T S O f =
            evalFullTNK (thetaParInc k m b1 b2) T ∅ emptyLegAssign := by
        rintro S O rfl rfl f
        exact congrArg (evalSubTNK (thetaParInc k m b1 b2) T Finset.univ ∅) (legAssign_empty_eq f)
      have hBdryPre : boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage Finset.univ) = ∅ := by
        rw [hPreUniv]; exact hBdryUnivT
      let xEmp : LegAssign Dom (boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage Finset.univ)) :=
        fun l => False.elim (Finset.notMem_empty l.val (hBdryPre ▸ l.2))
      have h := evalSubTNK_zipNet hb1 hb2 T Finset.univ xEmp
      exact (hGenC _ hBdryUnivC _).symm.trans (h.trans (hGenT _ _ hPreUniv hBdryPre xEmp))
    rw [← hEqF T₁, ← hEqF T₂]
    exact hFullC

/-- Helper: every proper open arc `a : OpenArc L` (`L ≥ 2`) has exact boundary `a.arcBoundary`. -/
lemma boundaryLegs_openArc {L : ℕ} [NeZero L] (hL : 2 ≤ L) (a : OpenArc L) :
    boundaryLegs (cycleInc L) a.arcFactors = a.arcBoundary := by
  have hMemFac : ∀ e : Fin L, e ∈ a.arcFactors ↔ (e - a.start).val < a.len := by
    intro e; simp only [OpenArc.arcFactors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hsub : a.start + finNat L t - a.start = finNat L t := by abel
      rw [hsub, finNat_val, Nat.mod_eq_of_lt (lt_trans ht a.hlen_lt)]; exact ht
    · intro hlt
      refine ⟨(e - a.start).val, hlt, ?_⟩
      have : finNat L (e - a.start).val = e - a.start := finNat_val_eq L (e - a.start)
      rw [this]; abel
  have hIncIff : ∀ (l e : Fin L), l ∈ cycleInc L e ↔ e = l ∨ e = l - 1 := by
    intro l e; simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by abel)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by abel)
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, hIncIff, OpenArc.arcBoundary,
    Finset.mem_insert, Finset.mem_singleton]
  have h1 : (∃ e ∈ a.arcFactors, e = l ∨ e = l - 1) ↔ l ∈ a.arcFactors ∨ l - 1 ∈ a.arcFactors := by
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (h | h)
      · exact ⟨l, h, Or.inl rfl⟩
      · exact ⟨l - 1, h, Or.inr rfl⟩
  have h2 : (∃ e, e ∉ a.arcFactors ∧ (e = l ∨ e = l - 1)) ↔ l ∉ a.arcFactors ∨ l - 1 ∉ a.arcFactors := by
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (h | h)
      · exact ⟨l, h, Or.inl rfl⟩
      · exact ⟨l - 1, h, Or.inr rfl⟩
  rw [h1, h2, hMemFac l, hMemFac (l - 1)]
  set d := (l - a.start).val
  have hd_lt : d < L := (l - a.start).2
  have hStart : l = a.start ↔ d = 0 := by
    constructor
    · rintro rfl; simp [d]
    · intro h; have : l - a.start = 0 := Fin.ext h
      calc l = (l - a.start) + a.start := by abel
        _ = a.start := by rw [this, zero_add]
  have hEnd : l = a.arcEnd ↔ d = a.len := by
    constructor
    · rintro rfl
      have hsub : a.arcEnd - a.start = finNat L a.len := by simp [OpenArc.arcEnd]
      simp [d, hsub, Nat.mod_eq_of_lt a.hlen_lt]
    · intro h
      have : l - a.start = finNat L a.len :=
        Fin.ext (by rw [finNat_val, Nat.mod_eq_of_lt a.hlen_lt]; exact h)
      calc l = a.start + (l - a.start) := by abel
        _ = a.arcEnd := by rw [this]
  have hPred : (l - 1 - a.start).val = if d = 0 then L - 1 else d - 1 := by
    have hEq : l - 1 - a.start = (l - a.start) - 1 := by abel
    rw [hEq]
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte]
      have h0 : l - a.start = 0 := Fin.ext hd0
      have hInv : (0 : Fin L) - 1 = ⟨L - 1, by omega⟩ := by
        apply eq_of_sub_eq_zero
        have : (0 : Fin L) - 1 - ⟨L - 1, by omega⟩ = -((⟨L - 1, by omega⟩ : Fin L) + 1) := by abel
        rw [this, neg_eq_zero]
        apply Fin.ext
        rw [Fin.val_add, ← finNat_one L, finNat_val, Nat.mod_eq_of_lt (by omega : 1 < L)]
        simp [show L - 1 + 1 = L by omega]
      rw [h0, hInv]
    · simp only [hd0, ↓reduceIte]
      have hSub : (l - a.start) - 1 = ⟨d - 1, by omega⟩ := by
        apply eq_of_sub_eq_zero
        have : (l - a.start) - 1 - ⟨d - 1, by omega⟩ = (l - a.start) - ((⟨d - 1, by omega⟩ : Fin L) + 1) := by abel
        rw [this, sub_eq_zero]
        apply Fin.ext
        have hd1 : d - 1 + 1 = d := by omega
        rw [Fin.val_add, ← finNat_one L, finNat_val, Nat.mod_eq_of_lt (by omega : 1 < L)]
        change d = (d - 1 + 1) % L
        rw [hd1, Nat.mod_eq_of_lt hd_lt]
      rw [hSub]
  rw [hStart, hEnd, hPred]
  have hlen1 := a.hlen_pos; have hlenL := a.hlen_lt
  split_ifs with hd0 <;> omega

/-- **HEADLINE THEOREM 3D (`theta_parallelPath_entails_iff`):**
For ANY synchronized two-arm `Θ`-graph (`k ≥ 1` paired layers, `b1, b2 ≥ 1`, `m ≥ 0` third-arm
vertices) and ANY finite family of proper open arcs `arcs : Finset (OpenArc (k + m + 2))`,
real all-dimension tensor-network entailment holds **IF AND ONLY IF** `HasUnitWindingComp arcs`
(via Module #120's `cycle_openArc_hyperTNEntails_iff`)! -/
theorem theta_parallelPath_entails_iff {k m : ℕ} {b1 b2 : Fin k → ℕ}
    (hb1 : ∀ j, 1 ≤ b1 j) (hb2 : ∀ j, 1 ≤ b2 j)
    (arcs : Finset (OpenArc (k + m + 2))) :
    HyperTNEntails (thetaParInc k m b1 b2)
      ((arcs.image OpenArc.arcFactors).image
        (fun C => (thetaPreimage C, boundaryLegs (thetaParInc k m b1 b2) (thetaPreimage C)))) ↔
    HasUnitWindingComp arcs := by
  have hL : 2 ≤ k + m + 2 := by omega
  rw [← hyperTNEntailsK_real_iff,
      theta_parallelPath_entailsK_iff ℝ hb1 hb2 (arcs.image OpenArc.arcFactors),
      hyperTNEntailsK_real_iff]
  have hPremEq : (arcs.image OpenArc.arcFactors).image
      (fun C => (C, boundaryLegs (cycleInc (k + m + 2)) C)) = openArcPremSet arcs := by
    ext p; simp only [Finset.mem_image, openArcPremSet]
    constructor
    · rintro ⟨C, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by rw [boundaryLegs_openArc hL a]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.arcFactors, ⟨a, ha, rfl⟩, by rw [boundaryLegs_openArc hL a]⟩
  rw [hPremEq]
  exact cycle_openArc_hyperTNEntails_iff hL arcs

end ThetaParallelPaths

end Causality.TCMultiPortNoGoAndTheta122
