import Causality.TCOneLongArmCutoffAndPrefixBarriers

/-!
# Module #146 (Subfile 3C): Conditional Long-Arm Compression, Layered Word-Module Realization,
# Reversible-Petri Counter Lifting, and One-Long-Arm Decidability / Cutoff
(`Causality.R17.LongArmCompression`)

Formalizes Round 17b (`17b-long-arm-compression.md`, `17b-one-long-decidability.md`,
`17b-presburger-cutoff.md`, and companion checks `17b-long-arm-compression.py`,
`17b-long-word-module.py`) with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, and ZERO `Mathlib.Analysis` imports:

## Part 1 — Universal Contraction Bridge on `oneLongThetaInc m r`
- `extractLongMat`, `extractSrcVec`, `extractSnkVec`, `extractShortMat`, `longProd`,
  `prefixVec`, `suffixVec`, `srcSlice`, `snkSlice`.
- `eval_longInterval_eq`, `eval_shortSingleton_eq`, `eval_srcPrefix_eq`, `eval_snkSuffix_eq`,
  `eval_fullTN_eq`: exact algebraic evaluation of every connected exact-boundary premise and
  full scalar contraction for an arbitrary singular/rectangular tensor network on
  `oneLongThetaInc m r` over ANY field `K`.
- `compressLongTN`: replacing every long wire via linear maps `(I_k, P_k)` while leaving all
  short wires and short-arm tensors unchanged.

## Part 2 — Conditional Long-Arm Compression (`17b-long-arm-compression.md`)
- `SplitPreserves`, `exists_split_rank_le`: coordinate-free finite-dimensional split-projection
  lemma (`rank ≤ finrank U + rank C`) over ANY field `K`.
- `prefix_postcompose`, `suffix_precompose`, `restricted_interval_intertwines`,
  `separating_longWire_pos`.
- **`noInterior_longArm_compress_gen`** & **`noInterior_longArm_compress`**:
  for any separating pair on `oneLongThetaInc m 2` (`Θ(m + 1, 2, 2)`) with no interior
  long-arm observations (`P.intervals = ∅`) and short-wire cap `D`, compresses all long wires
  to width `≤ 4 * D ^ 2` (independent of `m`), preserving all premises and both full targets.
- **`withInterior_longArm_compress_gen`**, **`withInterior_longArm_compress`**, &
  **`withInterior_longArm_compress_length`**:
  with arbitrary interior long-arm observations on `Θ(k, 2, 2)` (`k = m + 1` long wires) and
  short-wire cap `D`, compresses all long wires to width `≤ 2 ^ k * D ^ 2`, preserving all
  premises and both full targets.

## Part 3 — Layered Word-Module Realization (`17b-one-long-decidability.md`)
- `FreeLayer`, `LayerRel`, `LayeredSpace`, `append_respects_rel`, `appendLin`, `layeredSegLin`,
  `interval_on_spanning_words`, `sink_descends`, `layeredWord_realization_of_readout`,
  `layeredWord_twin_of_readout`.
- Elementary finite-group character detection over ANY `[Field K] [CharZero K] [IsAlgClosed K]`
  (zero `Mathlib.Analysis`, root-of-unity characters).
- **`layeredWord_unbalanced_separates`** & **`layeredWord_unbalanced_iff_realizable`**:
  every unbalanced live target class realizes an explicit layered quotient word-module twin on
  `oneLongThetaInc m r` with scalar unit arms and exact quotient long wires.

## Part 4 — Reversible-Petri Counter Lifting & One-Long-Arm Decidability / Cutoff
  (`17b-one-long-decidability.md`, `17b-presburger-cutoff.md`)
- `RevPetriNet`, `RevPetriReach`, `RevPetriReach.symm`, `WordCounterStep`,
  **`projWalk_iff_offset_counterReach`**: exact equivalence between labeled walks with
  prescribed integer displacement and nonnegative counter reachability with existential offset.
- **`oneLong_decidable_implies_computable_cutoff`** & **`noInterior_scalarShort_width_four`**:
  connects effective entailment deciders, `oneLongUnrestrictedCutoff`, char-0 field transfer,
  and the sharp conditional compression bounds.
-/

set_option autoImplicit false

namespace Causality
namespace R17
namespace LongArmCompression

open scoped BigOperators Matrix
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCRealificationAndAffRel
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCFieldEquivPointJoinAndSaturatedNoGo
open Causality.TCOneLongArmCutoffAndPrefixBarriers

/-! ==========================================================================
## Part 1 — Universal Contraction Bridge on `oneLongThetaInc m r`
========================================================================== -/

section ContractionBridge

/-- Short-arm input tuple type for arbitrary leg domains on `oneLongThetaInc m r`. -/
abbrev GenShortIn {m r : ℕ} (Dom : OneLongLeg m r → Type) : Type :=
  ∀ a : Fin r, Dom (.shortIn a)

/-- Short-arm output tuple type for arbitrary leg domains on `oneLongThetaInc m r`. -/
abbrev GenShortOut {m r : ℕ} (Dom : OneLongLeg m r → Type) : Type :=
  ∀ a : Fin r, Dom (.shortOut a)

/-- Assemble a leg assignment on `oneLongThetaInc m r (.long j)` from its two endpoints. -/
def mkLongEdgeAssign {m r : ℕ} {Dom : OneLongLeg m r → Type} (j : Fin m)
    (u : Dom (.longWire j.castSucc)) (v : Dom (.longWire j.succ)) :
    LegAssign Dom (oneLongThetaInc m r (.long j)) :=
  fun l =>
    if h : l.val = .longWire j.castSucc then cast (congrArg Dom h.symm) u
    else
      have h2 : l.val = .longWire j.succ := by
        have hm := l.2
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left h
      cast (congrArg Dom h2.symm) v

private lemma mkLongEdgeAssign_eta {m r : ℕ} {Dom : OneLongLeg m r → Type} (j : Fin m)
    (f : LegAssign Dom (oneLongThetaInc m r (.long j))) :
    f = mkLongEdgeAssign j
      (f ⟨.longWire j.castSucc, by simp [oneLongThetaInc]⟩)
      (f ⟨.longWire j.succ, by simp [oneLongThetaInc]⟩) := by
  funext ⟨lv, hlv⟩
  dsimp only [mkLongEdgeAssign]
  by_cases h1 : lv = .longWire j.castSucc
  · subst h1; simp
  · have h2 : lv = .longWire j.succ := by
      simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
      exact hlv.resolve_left h1
    subst h2; simp [h1]

/-- Assemble a leg assignment on `oneLongThetaInc m r (.short a)` from its input and output. -/
def mkShortEdgeAssign {m r : ℕ} {Dom : OneLongLeg m r → Type} (a : Fin r)
    (x : Dom (.shortIn a)) (y : Dom (.shortOut a)) :
    LegAssign Dom (oneLongThetaInc m r (.short a)) :=
  fun l =>
    if h : l.val = .shortIn a then cast (congrArg Dom h.symm) x
    else
      have h2 : l.val = .shortOut a := by
        have hm := l.2
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left h
      cast (congrArg Dom h2.symm) y

private lemma mkShortEdgeAssign_eta {m r : ℕ} {Dom : OneLongLeg m r → Type} (a : Fin r)
    (f : LegAssign Dom (oneLongThetaInc m r (.short a))) :
    f = mkShortEdgeAssign a
      (f ⟨.shortIn a, by simp [oneLongThetaInc]⟩)
      (f ⟨.shortOut a, by simp [oneLongThetaInc]⟩) := by
  funext ⟨lv, hlv⟩
  dsimp only [mkShortEdgeAssign]
  by_cases h1 : lv = .shortIn a
  · subst h1; simp
  · have h2 : lv = .shortOut a := by
      simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
      exact hlv.resolve_left h1
    subst h2; simp [h1]

/-- Assemble a leg assignment on `oneLongThetaInc m r .src`. -/
def mkSrcAssign {m r : ℕ} {Dom : OneLongLeg m r → Type}
    (w0 : Dom (.longWire 0)) (p : GenShortIn Dom) :
    LegAssign Dom (oneLongThetaInc m r .src) :=
  fun l =>
    match hlv : l.val with
    | .longWire k =>
      have hk : k = 0 := by
        have hm := l.2; rw [hlv] at hm
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hm
        exact hm
      cast (congrArg (fun t => Dom (.longWire t)) hk.symm) w0
    | .shortIn a => p a
    | .shortOut a =>
      absurd (hlv ▸ l.2) (by simp [oneLongThetaInc])

private lemma mkSrcAssign_eta {m r : ℕ} {Dom : OneLongLeg m r → Type}
    (f : LegAssign Dom (oneLongThetaInc m r .src)) :
    f = mkSrcAssign (f ⟨.longWire 0, by simp [oneLongThetaInc]⟩)
      (fun a => f ⟨.shortIn a, by simp [oneLongThetaInc]⟩) := by
  funext ⟨lv, hlv⟩
  cases lv with
  | longWire k =>
    have hk : k = 0 := by
      simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hlv
      exact hlv
    subst hk; rfl
  | shortIn a => rfl
  | shortOut a => exact absurd hlv (by simp [oneLongThetaInc])

/-- Assemble a leg assignment on `oneLongThetaInc m r .snk`. -/
def mkSnkAssign {m r : ℕ} {Dom : OneLongLeg m r → Type}
    (wm : Dom (.longWire (Fin.last m))) (q : GenShortOut Dom) :
    LegAssign Dom (oneLongThetaInc m r .snk) :=
  fun l =>
    match hlv : l.val with
    | .longWire k =>
      have hk : k = Fin.last m := by
        have hm := l.2; rw [hlv] at hm
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hm
        exact hm
      cast (congrArg (fun t => Dom (.longWire t)) hk.symm) wm
    | .shortOut a => q a
    | .shortIn a =>
      absurd (hlv ▸ l.2) (by simp [oneLongThetaInc])

private lemma mkSnkAssign_eta {m r : ℕ} {Dom : OneLongLeg m r → Type}
    (f : LegAssign Dom (oneLongThetaInc m r .snk)) :
    f = mkSnkAssign (f ⟨.longWire (Fin.last m), by simp [oneLongThetaInc]⟩)
      (fun a => f ⟨.shortOut a, by simp [oneLongThetaInc]⟩) := by
  funext ⟨lv, hlv⟩
  cases lv with
  | longWire k =>
    have hk : k = Fin.last m := by
      simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hlv
      exact hlv
    subst hk; rfl
  | shortOut a => rfl
  | shortIn a => exact absurd hlv (by simp [oneLongThetaInc])

/-- Extract the rectangular long-arm matrix at site `j : Fin m`. -/
def extractLongMat {K : Type} {m r : ℕ} {Dom : OneLongLeg m r → Type}
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (j : Fin m) : Matrix (Dom (.longWire j.succ)) (Dom (.longWire j.castSucc)) K :=
  Matrix.of fun v u => T (.long j) (mkLongEdgeAssign j u v)

/-- Extract the source-hub column vector indexed by short-input tuple `p`. -/
def extractSrcVec {K : Type} {m r : ℕ} {Dom : OneLongLeg m r → Type}
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (p : GenShortIn Dom) : Dom (.longWire 0) → K :=
  fun w0 => T .src (mkSrcAssign w0 p)

/-- Extract the sink-hub row covector indexed by short-output tuple `q`. -/
def extractSnkVec {K : Type} {m r : ℕ} {Dom : OneLongLeg m r → Type}
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (q : GenShortOut Dom) : Dom (.longWire (Fin.last m)) → K :=
  fun wm => T .snk (mkSnkAssign wm q)

/-- Extract the short-arm matrix at short site `a : Fin r`. -/
def extractShortMat {K : Type} {m r : ℕ} {Dom : OneLongLeg m r → Type}
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (a : Fin r) : Matrix (Dom (.shortOut a)) (Dom (.shortIn a)) K :=
  Matrix.of fun y x => T (.short a) (mkShortEdgeAssign a x y)

/-- Single-world ordered matrix product along the long arm from cut `i` to cut `j`. -/
def longProd {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (M : ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val) : Matrix (W j) (W i) K :=
  longSegMat (fun _ => M) (fun _ => false) i j hij

lemma longProd_self {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (M : ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K) (i : Fin (m + 1)) :
    longProd M i i le_rfl = 1 :=
  longSegMat_self (fun _ => M) (fun _ => false) i

lemma longProd_succ {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (M : ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K)
    (i : Fin (m + 1)) (k : Fin m) (hik : i.val ≤ k.castSucc.val) :
    longProd M i k.succ (by simp only [Fin.val_castSucc] at hik; simp only [Fin.val_succ]; omega) =
      M k * longProd M i k.castSucc hik :=
  longSegMat_succ (fun _ => M) (fun _ => false) i k hik

lemma longProd_mul {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (M : ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K)
    (i j l : Fin (m + 1)) (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val) :
    longProd M j l hjl * longProd M i j hij = longProd M i l (le_trans hij hjl) :=
  longSegMat_mul (fun _ => M) (fun _ => false) i j l hij hjl

lemma longProd_step_left {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (M : ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K)
    (k : Fin m) (j : Fin (m + 1)) (hkj : k.succ.val ≤ j.val) :
    longProd M k.castSucc j (by simp only [Fin.val_succ] at hkj; simp only [Fin.val_castSucc]; omega) =
      longProd M k.succ j hkj * M k := by
  have hStep : longProd M k.castSucc k.succ (by simp) = M k := by
    rw [longProd_succ M k.castSucc k le_rfl, longProd_self, Matrix.mul_one]
  rw [← hStep, longProd_mul]

private lemma fin_zero_val_le {m : ℕ} (j : Fin (m + 1)) : (0 : Fin (m + 1)).val ≤ j.val :=
  Nat.zero_le j.val

/-- Propagated source column vector at long wire `j` for short-input tuple `p`. -/
def prefixVec {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (j : Fin (m + 1)) (p : GenShortIn Dom) : Dom (.longWire j) → K :=
  longProd (W := fun k => Dom (.longWire k)) (extractLongMat T) 0 j (fin_zero_val_le j) *ᵥ extractSrcVec T p

/-- Propagated sink row covector at long wire `j` for short-output tuple `q`. -/
def suffixVec {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (j : Fin (m + 1)) (q : GenShortOut Dom) : Dom (.longWire j) → K :=
  extractSnkVec T q ᵥ*
    longProd (W := fun k => Dom (.longWire k)) (extractLongMat T) j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt)

lemma prefixVec_zero {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (p : GenShortIn Dom) :
    prefixVec T 0 p = extractSrcVec T p := by
  unfold prefixVec; rw [longProd_self, Matrix.one_mulVec]

lemma prefixVec_succ {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (k : Fin m) (p : GenShortIn Dom) :
    prefixVec T k.succ p = extractLongMat T k *ᵥ prefixVec T k.castSucc p := by
  unfold prefixVec; rw [longProd_succ _ 0 k (fin_zero_val_le k.castSucc), Matrix.mulVec_mulVec]

lemma suffixVec_last {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (q : GenShortOut Dom) :
    suffixVec T (Fin.last m) q = extractSnkVec T q := by
  unfold suffixVec; rw [longProd_self, Matrix.vecMul_one]

lemma suffixVec_castSucc {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (k : Fin m) (q : GenShortOut Dom) :
    suffixVec T k.castSucc q = suffixVec T k.succ q ᵥ* extractLongMat T k := by
  unfold suffixVec
  rw [longProd_step_left _ k (Fin.last m) (Nat.lt_succ_iff.mp k.succ.isLt), Matrix.vecMul_vecMul]

/-- Source-prefix slice vector in `Dom (.longWire j) → K` at fixed short-boundary `(bdO, bdI)`. -/
def srcSlice {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (j : Fin (m + 1)) (U : Finset (Fin r))
    (bdO : ∀ a : ↥U, Dom (.shortOut a.val))
    (bdI : ∀ a : ↥(Finset.univ \ U), Dom (.shortIn a.val)) : Dom (.longWire j) → K :=
  fun w =>
    ∑ pU : (∀ a : ↥U, Dom (.shortIn a.val)),
      (∏ a : ↥U, extractShortMat T a.val (bdO a) (pU a)) *
        prefixVec T j (fun a => if h : a ∈ U then pU ⟨a, h⟩
          else bdI ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩) w

/-- Sink-suffix slice covector in `Dom (.longWire j) → K` at fixed short-boundary `(bdI, bdO)`. -/
def snkSlice {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (j : Fin (m + 1)) (U : Finset (Fin r))
    (bdI : ∀ a : ↥U, Dom (.shortIn a.val))
    (bdO : ∀ a : ↥(Finset.univ \ U), Dom (.shortOut a.val)) : Dom (.longWire j) → K :=
  fun w =>
    ∑ qU : (∀ a : ↥U, Dom (.shortOut a.val)),
      (∏ a : ↥U, extractShortMat T a.val (qU a) (bdI a)) *
        suffixVec T j (fun a => if h : a ∈ U then qU ⟨a, h⟩
          else bdO ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩) w

/-! ### Exact Boundary Leg Characterizations on `oneLongThetaInc m r` -/

lemma boundaryLegs_shortSingleton {m r : ℕ} (a : Fin r) :
    boundaryLegs (oneLongThetaInc m r) ({.short a} : Finset (OneLongSite m r)) =
      {.shortIn a, .shortOut a} := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨e, he, hle⟩, _⟩
    subst he; simpa [oneLongThetaInc] using hle
  · rintro (rfl | rfl)
    · exact ⟨⟨.short a, rfl, by simp [oneLongThetaInc]⟩,
        ⟨.src, (by intro h; cases h), (by simp [oneLongThetaInc])⟩⟩
    · exact ⟨⟨.short a, rfl, by simp [oneLongThetaInc]⟩,
        ⟨.snk, (by intro h; cases h), (by simp [oneLongThetaInc])⟩⟩

lemma boundaryLegs_longInterval {m r : ℕ} {i j : Fin (m + 1)} (hij : i.val < j.val) :
    boundaryLegs (oneLongThetaInc m r) (longIntervalScope (r := r) i j) =
      {.longWire i, .longWire j} := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  cases l with
  | shortIn a =>
    constructor
    · rintro ⟨⟨e, he, hle⟩, _⟩
      rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩; simp [oneLongThetaInc] at hle
    · rintro (h | h) <;> cases h
  | shortOut a =>
    constructor
    · rintro ⟨⟨e, he, hle⟩, _⟩
      rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩; simp [oneLongThetaInc] at hle
    · rintro (h | h) <;> cases h
  | longWire k =>
    constructor
    · rintro ⟨⟨e₁, he₁, hle₁⟩, ⟨e₂, he₂, hle₂⟩⟩
      rcases Finset.mem_image.mp he₁ with ⟨k₁, hk₁, rfl⟩
      have hk₁B := (Finset.mem_filter.mp hk₁).2
      simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
        OneLongLeg.longWire.injEq] at hle₁
      have hkBounds : i.val ≤ k.val ∧ k.val ≤ j.val := by
        rcases hle₁ with h | h <;> (have hv := congrArg Fin.val h; simp at hv; omega)
      by_cases hki : k = i
      · exact Or.inl (congrArg OneLongLeg.longWire hki)
      · by_cases hkj : k = j
        · exact Or.inr (congrArg OneLongLeg.longWire hkj)
        · exfalso
          have hneI : k.val ≠ i.val := fun h => hki (Fin.ext h)
          have hneJ : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          cases e₂ with
          | src =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
            have hv := congrArg Fin.val hle₂; simp only [Fin.val_zero] at hv
            have := hkBounds.1; omega
          | snk =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
            have hv := congrArg Fin.val hle₂; simp at hv; have := j.isLt; omega
          | short _ => simp [oneLongThetaInc] at hle₂
          | long k₂ =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
              OneLongLeg.longWire.injEq] at hle₂
            apply he₂
            refine Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rcases hle₂ with h | h <;> (have hv := congrArg Fin.val h; simp at hv; omega)
    · rintro (h | h)
      · cases h
        have him : i.val < m := by have := j.isLt; omega
        refine ⟨⟨.long ⟨i.val, him⟩, Finset.mem_image.mpr
          ⟨⟨i.val, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij⟩, rfl⟩,
          (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext rfl)⟩, ?_⟩
        by_cases hi0 : i.val = 0
        · exact ⟨.src, (fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hc⟩; cases hc),
            (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext hi0)⟩
        · have hi1 : i.val - 1 < m := by omega
          exact ⟨.long ⟨i.val - 1, hi1⟩,
            (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, hk, hc⟩; cases hc; have := (Finset.mem_filter.mp hk).2; dsimp at this; omega),
            (by simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]; right; exact Fin.ext (by simp; omega))⟩
      · cases h
        have hjm : j.val - 1 < m := by have := j.isLt; omega
        refine ⟨⟨.long ⟨j.val - 1, hjm⟩, Finset.mem_image.mpr
          ⟨⟨j.val - 1, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by dsimp; omega), (by dsimp; omega)⟩, rfl⟩,
          (by simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]; right; exact Fin.ext (by simp; omega))⟩, ?_⟩
        by_cases hjmEq : j.val = m
        · exact ⟨.snk, (fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hc⟩; cases hc),
            (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext (by simp; exact hjmEq))⟩
        · have hjlt : j.val < m := by have := j.isLt; omega
          exact ⟨.long ⟨j.val, hjlt⟩,
            (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, hk, hc⟩; cases hc; have := (Finset.mem_filter.mp hk).2; dsimp at this; omega),
            (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext rfl)⟩

lemma boundaryLegs_srcPrefix {m r : ℕ} (j : Fin (m + 1)) (U : Finset (Fin r)) :
    boundaryLegs (oneLongThetaInc m r) (srcPrefixScope (r := r) j U) =
      insert (.longWire j) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn) := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
  cases l with
  | shortIn a =>
    constructor
    · rintro ⟨_, ⟨e₂, he₂, hle₂⟩⟩
      refine Or.inr (Or.inr ⟨a, fun haU => ?_, rfl⟩)
      cases e₂ with
      | src => exact he₂ (Finset.mem_insert_self _ _)
      | snk => simp [oneLongThetaInc] at hle₂
      | long _ => simp [oneLongThetaInc] at hle₂
      | short a' =>
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
          OneLongLeg.shortIn.injEq, reduceCtorEq, or_false] at hle₂
        subst hle₂
        exact he₂ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haU, rfl⟩)))
    · rintro (h | ⟨_, _, h⟩ | ⟨a', ha', h⟩)
      · cases h
      · cases h
      · cases h
        refine ⟨⟨.src, Finset.mem_insert_self _ _, by simp [oneLongThetaInc]⟩,
          ⟨.short a, fun hm => ?_, by simp [oneLongThetaInc]⟩⟩
        rcases Finset.mem_insert.mp hm with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS
          · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
          · rcases Finset.mem_image.mp hS with ⟨b, hb, hc⟩; cases hc; exact ha' hb
  | shortOut a =>
    constructor
    · rintro ⟨⟨e₁, he₁, hle₁⟩, _⟩
      refine Or.inr (Or.inl ⟨a, ?_, rfl⟩)
      cases e₁ with
      | src => simp [oneLongThetaInc] at hle₁
      | snk =>
        rcases Finset.mem_insert.mp he₁ with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)
      | long _ => simp [oneLongThetaInc] at hle₁
      | short a' =>
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
          OneLongLeg.shortOut.injEq, reduceCtorEq, false_or] at hle₁
        subst hle₁
        rcases Finset.mem_insert.mp he₁ with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS
          · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
          · rcases Finset.mem_image.mp hS with ⟨b, hb, hc⟩; cases hc; exact hb
    · rintro (h | ⟨a', ha', h⟩ | ⟨_, _, h⟩)
      · cases h
      · cases h
        refine ⟨⟨.short a, Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, ha', rfl⟩)), by simp [oneLongThetaInc]⟩,
          ⟨.snk, fun hm => ?_, by simp [oneLongThetaInc]⟩⟩
        rcases Finset.mem_insert.mp hm with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)
      · cases h
  | longWire k =>
    constructor
    · rintro ⟨⟨e₁, he₁, hle₁⟩, ⟨e₂, he₂, hle₂⟩⟩
      refine Or.inl (congrArg OneLongLeg.longWire (Fin.ext ?_))
      have hkLe : k.val ≤ j.val := by
        cases e₁ with
        | src =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₁
          have hv := congrArg Fin.val hle₁; simp only [Fin.val_zero] at hv; omega
        | snk =>
          rcases Finset.mem_insert.mp he₁ with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)
        | short _ => simp [oneLongThetaInc] at hle₁
        | long k₁ =>
          have hk₁j : k₁.val < j.val := by
            rcases Finset.mem_insert.mp he₁ with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨c, hc, hEq⟩; cases hEq; exact (Finset.mem_filter.mp hc).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq] at hle₁
          rcases hle₁ with h | h <;> (have hv := congrArg Fin.val h; simp at hv; omega)
      have hkGe : j.val ≤ k.val := by
        cases e₂ with
        | src => exact absurd (Finset.mem_insert_self _ _) he₂
        | snk =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
          have hv := congrArg Fin.val hle₂; simp at hv; have := j.isLt; omega
        | short _ => simp [oneLongThetaInc] at hle₂
        | long k₂ =>
          have hk₂ge : j.val ≤ k₂.val := by
            by_contra hlt; apply he₂
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩))
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq] at hle₂
          rcases hle₂ with h | h <;> (have hv := congrArg Fin.val h; simp at hv; omega)
      omega
    · rintro (h | ⟨_, _, h⟩ | ⟨_, _, h⟩)
      · cases h; constructor
        · by_cases hj0 : j.val = 0
          · exact ⟨.src, Finset.mem_insert_self _ _,
              (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext hj0)⟩
          · have hjm : j.val - 1 < m := by have := j.isLt; omega
            exact ⟨.long ⟨j.val - 1, hjm⟩, Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨j.val - 1, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by dsimp; omega)⟩, rfl⟩)),
              (by simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]; right; exact Fin.ext (by simp; omega))⟩
        · by_cases hjm : j.val = m
          · exact ⟨.snk, (fun hm => by
                rcases Finset.mem_insert.mp hm with h1 | h2
                · cases h1
                · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)),
              (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext (by simp; exact hjm))⟩
          · have hjlt : j.val < m := by have := j.isLt; omega
            exact ⟨.long ⟨j.val, hjlt⟩, (fun hm => by
                rcases Finset.mem_insert.mp hm with h1 | h2
                · cases h1
                · rcases Finset.mem_union.mp h2 with hL | hS
                  · rcases Finset.mem_image.mp hL with ⟨c, hc, hEq⟩; cases hEq; have := (Finset.mem_filter.mp hc).2; dsimp at this; omega
                  · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc),
              (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext rfl)⟩
      · cases h
      · cases h

lemma boundaryLegs_snkSuffix {m r : ℕ} (j : Fin (m + 1)) (U : Finset (Fin r)) :
    boundaryLegs (oneLongThetaInc m r) (snkSuffixScope (r := r) j U) =
      insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut) := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
  cases l with
  | shortOut a =>
    constructor
    · rintro ⟨_, ⟨e₂, he₂, hle₂⟩⟩
      refine Or.inr (Or.inr ⟨a, fun haU => ?_, rfl⟩)
      cases e₂ with
      | snk => exact he₂ (Finset.mem_insert_self _ _)
      | src => simp [oneLongThetaInc] at hle₂
      | long _ => simp [oneLongThetaInc] at hle₂
      | short a' =>
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
          OneLongLeg.shortOut.injEq, reduceCtorEq, false_or] at hle₂
        subst hle₂
        exact he₂ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haU, rfl⟩)))
    · rintro (h | ⟨_, _, h⟩ | ⟨a', ha', h⟩)
      · cases h
      · cases h
      · cases h
        refine ⟨⟨.snk, Finset.mem_insert_self _ _, by simp [oneLongThetaInc]⟩,
          ⟨.short a, fun hm => ?_, by simp [oneLongThetaInc]⟩⟩
        rcases Finset.mem_insert.mp hm with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS
          · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
          · rcases Finset.mem_image.mp hS with ⟨b, hb, hc⟩; cases hc; exact ha' hb
  | shortIn a =>
    constructor
    · rintro ⟨⟨e₁, he₁, hle₁⟩, _⟩
      refine Or.inr (Or.inl ⟨a, ?_, rfl⟩)
      cases e₁ with
      | snk => simp [oneLongThetaInc] at hle₁
      | src =>
        rcases Finset.mem_insert.mp he₁ with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)
      | long _ => simp [oneLongThetaInc] at hle₁
      | short a' =>
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
          OneLongLeg.shortIn.injEq, reduceCtorEq, or_false] at hle₁
        subst hle₁
        rcases Finset.mem_insert.mp he₁ with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS
          · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
          · rcases Finset.mem_image.mp hS with ⟨b, hb, hc⟩; cases hc; exact hb
    · rintro (h | ⟨a', ha', h⟩ | ⟨_, _, h⟩)
      · cases h
      · cases h
        refine ⟨⟨.short a, Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, ha', rfl⟩)), by simp [oneLongThetaInc]⟩,
          ⟨.src, fun hm => ?_, by simp [oneLongThetaInc]⟩⟩
        rcases Finset.mem_insert.mp hm with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)
      · cases h
  | longWire k =>
    constructor
    · rintro ⟨⟨e₁, he₁, hle₁⟩, ⟨e₂, he₂, hle₂⟩⟩
      refine Or.inl (congrArg OneLongLeg.longWire (Fin.ext ?_))
      have hkGe : j.val ≤ k.val := by
        cases e₁ with
        | snk =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₁
          have hv := congrArg Fin.val hle₁; simp at hv; have := j.isLt; omega
        | src =>
          rcases Finset.mem_insert.mp he₁ with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)
        | short _ => simp [oneLongThetaInc] at hle₁
        | long k₁ =>
          have hk₁ge : j.val ≤ k₁.val := by
            rcases Finset.mem_insert.mp he₁ with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨c, hc, hEq⟩; cases hEq; exact (Finset.mem_filter.mp hc).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq] at hle₁
          rcases hle₁ with h | h <;> (have hv := congrArg Fin.val h; simp at hv; omega)
      have hkLe : k.val ≤ j.val := by
        cases e₂ with
        | snk => exact absurd (Finset.mem_insert_self _ _) he₂
        | src =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
          have hv := congrArg Fin.val hle₂; simp only [Fin.val_zero] at hv; omega
        | short _ => simp [oneLongThetaInc] at hle₂
        | long k₂ =>
          have hk₂lt : k₂.val < j.val := by
            by_contra hge; apply he₂
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩))
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq] at hle₂
          rcases hle₂ with h | h <;> (have hv := congrArg Fin.val h; simp at hv; omega)
      omega
    · rintro (h | ⟨_, _, h⟩ | ⟨_, _, h⟩)
      · cases h; constructor
        · by_cases hjm : j.val = m
          · exact ⟨.snk, Finset.mem_insert_self _ _,
              (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext (by simp; exact hjm))⟩
          · have hjlt : j.val < m := by have := j.isLt; omega
            exact ⟨.long ⟨j.val, hjlt⟩, Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)),
              (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext rfl)⟩
        · by_cases hj0 : j.val = 0
          · exact ⟨.src, (fun hm => by
                rcases Finset.mem_insert.mp hm with h1 | h2
                · cases h1
                · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)),
              (by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext hj0)⟩
          · have hjm : j.val - 1 < m := by have := j.isLt; omega
            exact ⟨.long ⟨j.val - 1, hjm⟩, (fun hm => by
                rcases Finset.mem_insert.mp hm with h1 | h2
                · cases h1
                · rcases Finset.mem_union.mp h2 with hL | hS
                  · rcases Finset.mem_image.mp hL with ⟨c, hc, hEq⟩; cases hEq; have := (Finset.mem_filter.mp hc).2; dsimp at this; omega
                  · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc),
              (by simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]; right; exact Fin.ext (by simp; omega))⟩
      · cases h
      · cases h

/-! ### Step-Contraction Helper for `evalSubTNK` -/

/-- Generic one-site contraction peeling lemma: if `e₀ ∉ A` and the newly internalized legs
`I_new := (inc e₀ \ O) \ (A.biUnion inc \ O')` satisfy that `O' = (O \ inc e₀) ∪ C` where
`C = (inc e₀ ∩ A.biUnion inc) \ O` is the cut between `e₀` and `A` (and every leg of `A` in `O`
stays in `O'`, while every leg of `e₀` is in `O ∪ C`), then `evalSubTNK` peels `e₀` off `A`! -/
private lemma evalSubTNK_peel_one {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    (e₀ : E) (A : Finset E) (he₀ : e₀ ∉ A)
    (O O' C : Finset L)
    (hCDisjO : Disjoint C O)
    (_hCSubA : C ⊆ A.biUnion inc)
    (hCSubE0 : C ⊆ inc e₀)
    (hE0Sub : inc e₀ ⊆ O ∪ C)
    (hO'Eq : O' = (O ∩ A.biUnion inc) ∪ C)
    (_hDisjE0Int : Disjoint (inc e₀) (A.biUnion inc \ O'))
    (x : LegAssign Dom O) :
    evalSubTNK inc T (insert e₀ A) O x =
      ∑ c : LegAssign Dom C,
        T e₀ (fun l =>
          if h : l.val ∈ O then x ⟨l.val, h⟩
          else c ⟨l.val, (Finset.mem_union.mp (hE0Sub l.2)).resolve_left h⟩) *
        evalSubTNK inc T A O' (fun l =>
          if h : l.val ∈ C then c ⟨l.val, h⟩
          else x ⟨l.val, (Finset.mem_inter.mp ((Finset.mem_union.mp (by rw [← hO'Eq]; exact l.2)).resolve_right h)).1⟩) := by
  classical
  let IntFull := (insert e₀ A).biUnion inc \ O
  let IntA := A.biUnion inc \ O'
  have hIntDisj : Disjoint C IntA := Finset.disjoint_left.mpr fun l hlC hlA =>
    (Finset.mem_sdiff.mp hlA).2 (hO'Eq ▸ Finset.mem_union_right _ hlC)
  have hIntSplit : IntFull = C ∪ IntA := by
    ext l
    simp only [IntFull, IntA, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨e, rfl | heA, hle⟩, hlNotO⟩
      · exact Or.inl ((Finset.mem_union.mp (hE0Sub hle)).resolve_left hlNotO)
      · by_cases hlC : l ∈ C
        · exact Or.inl hlC
        · refine Or.inr ⟨⟨e, heA, hle⟩, fun hlO' => ?_⟩
          rw [hO'Eq] at hlO'
          rcases Finset.mem_union.mp hlO' with h1 | h2
          · exact hlNotO (Finset.mem_inter.mp h1).1
          · exact hlC h2
    · rintro (hlC | ⟨⟨e, heA, hle⟩, hlNotO'⟩)
      · exact ⟨⟨e₀, Or.inl rfl, hCSubE0 hlC⟩, Finset.disjoint_left.mp hCDisjO hlC⟩
      · refine ⟨⟨e, Or.inr heA, hle⟩, fun hlO => hlNotO' ?_⟩
        rw [hO'Eq]
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hlO, Finset.mem_biUnion.mpr ⟨e, heA, hle⟩⟩)
  let eInt : (LegAssign Dom C × LegAssign Dom IntA) ≃ LegAssign Dom IntFull :=
    { toFun := fun ⟨c, wA⟩ l =>
        if h : l.val ∈ C then c ⟨l.val, h⟩
        else wA ⟨l.val, (Finset.mem_union.mp (hIntSplit ▸ l.2)).resolve_left h⟩
      invFun := fun w =>
        (fun l => w ⟨l.val, hIntSplit ▸ Finset.mem_union_left _ l.2⟩,
         fun l => w ⟨l.val, hIntSplit ▸ Finset.mem_union_right _ l.2⟩)
      left_inv := fun ⟨c, wA⟩ => Prod.ext (funext fun l => by simp [l.2])
        (funext fun l => by
          have hNotC : l.val ∉ C := Finset.disjoint_right.mp hIntDisj l.2
          simp [hNotC])
      right_inv := fun w => funext fun l => by
        by_cases h : l.val ∈ C <;> simp [h] }
  let eSites : ↥(insert e₀ A) ≃ Option ↥A :=
    { toFun := fun e =>
        if h : e.val = e₀ then none
        else some ⟨e.val, (Finset.mem_insert.mp e.2).resolve_left h⟩
      invFun := fun o => match o with
        | none => ⟨e₀, Finset.mem_insert_self _ _⟩
        | some e => ⟨e.val, Finset.mem_insert_of_mem e.2⟩
      left_inv := fun e => by
        by_cases h : e.val = e₀
        · simp [h]; exact Subtype.ext h.symm
        · simp [h]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some e =>
          have hne : e.val ≠ e₀ := fun h => he₀ (h ▸ e.2)
          simp [hne] }
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IntFull, _) = _
  rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun wA _ => ?_
  rw [← Equiv.prod_comp eSites.symm, Fintype.prod_option]
  congr 1
  · dsimp only [eSites, Equiv.coe_fn_symm_mk]
    congr 1; funext l
    by_cases hO : l.val ∈ O
    · simp [hO]
    · have hC : l.val ∈ C := (Finset.mem_union.mp (hE0Sub l.2)).resolve_left hO
      simp [hO, eInt, hC]
  · refine Finset.prod_congr rfl fun e _ => ?_
    dsimp only [eSites, Equiv.coe_fn_symm_mk]
    congr 1; funext l
    have hlA : l.val ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩
    by_cases hO : l.val ∈ O
    · have hNotC : l.val ∉ C := Finset.disjoint_right.mp hCDisjO hO
      have hO' : l.val ∈ O' := hO'Eq ▸ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hO, hlA⟩)
      simp [hO, hO', hNotC]
    · by_cases hC : l.val ∈ C
      · have hO' : l.val ∈ O' := hO'Eq ▸ Finset.mem_union_right _ hC
        simp [hO, hO', hC, eInt]
      · have hNotO' : l.val ∉ O' := by
          rw [hO'Eq]; rintro hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hO (Finset.mem_inter.mp h1).1
          · exact hC h2
        simp [hO, hNotO', hC, eInt]

/-- Universal contraction 1: short-arm singleton `{.short a}`. -/
lemma eval_shortSingleton_eq {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (a : Fin r) (x : LegAssign Dom {.shortIn a, .shortOut a}) :
    evalSubTNK (oneLongThetaInc m r) T {.short a} {.shortIn a, .shortOut a} x =
      extractShortMat T a (x ⟨.shortOut a, by simp⟩) (x ⟨.shortIn a, by simp⟩) := by
  have hEmpty : (({.short a} : Finset (OneLongSite m r)).biUnion (oneLongThetaInc m r)) \
      {.shortIn a, .shortOut a} = ∅ := by
    simp [oneLongThetaInc]
  unfold evalSubTNK
  rw [Finset.sum_eq_single (fun l => absurd (show l.val ∈ (∅ : Finset (OneLongLeg m r)) by rw [← hEmpty]; exact l.2) (Finset.notMem_empty _))]
  · rw [Finset.prod_eq_single (⟨.short a, Finset.mem_singleton_self _⟩ : ↥({.short a} : Finset (OneLongSite m r)))]
    · dsimp only [extractShortMat, Matrix.of_apply]
      apply congrArg (T (.short a))
      refine (mkShortEdgeAssign_eta a _).trans ?_
      simp
    · intro e _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp e.2)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hne; exfalso; apply hne; funext l
    exact absurd (show l.val ∈ (∅ : Finset (OneLongLeg m r)) by rw [← hEmpty]; exact l.2) (Finset.notMem_empty _)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Universal contraction 2: long-arm interval `longIntervalScope i j` (`i < j`). -/
lemma eval_longInterval_eq {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (x : LegAssign Dom {.longWire i, .longWire j}) :
    evalSubTNK (oneLongThetaInc m r) T (longIntervalScope (r := r) i j) {.longWire i, .longWire j} x =
      longProd (W := fun t => Dom (.longWire t)) (extractLongMat T) i j (le_of_lt hij)
        (x ⟨.longWire j, by simp⟩) (x ⟨.longWire i, by simp⟩) := by
  suffices hGen : ∀ (d : ℕ) (i j : Fin (m + 1)) (hd : j.val = i.val + d + 1)
      (x : LegAssign Dom {.longWire i, .longWire j}),
      evalSubTNK (oneLongThetaInc m r) T (longIntervalScope (r := r) i j) {.longWire i, .longWire j} x =
        longProd (W := fun t => Dom (.longWire t)) (extractLongMat T) i j (by omega)
          (x ⟨.longWire j, by simp⟩) (x ⟨.longWire i, by simp⟩) by
    exact hGen (j.val - i.val - 1) i j (by omega) x
  intro d; induction d with
  | zero =>
    intro i j hd x
    have him : i.val < m := by have := j.isLt; omega
    let k0 : Fin m := ⟨i.val, him⟩
    have hCast : k0.castSucc = i := Fin.ext rfl
    have hSucc : k0.succ = j := Fin.ext (by simp [k0]; omega)
    have hScope : longIntervalScope (r := r) i j = {.long k0} := by
      ext e; simp only [longIntervalScope, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      exact ⟨fun ⟨k, ⟨h1, h2⟩, hEq⟩ => hEq ▸ congrArg OneLongSite.long (Fin.ext (by dsimp [k0]; omega)),
             fun h => h ▸ ⟨k0, ⟨le_rfl, by dsimp [k0]; omega⟩, rfl⟩⟩
    have hEmpty : ((longIntervalScope (r := r) i j).biUnion (oneLongThetaInc m r)) \
        {.longWire i, .longWire j} = ∅ := by
      rw [hScope, Finset.singleton_biUnion, oneLongThetaInc, hCast, hSucc, Finset.sdiff_self]
    unfold evalSubTNK
    rw [Finset.sum_eq_single (fun l => absurd (show l.val ∈ (∅ : Finset (OneLongLeg m r)) by rw [← hEmpty]; exact l.2) (Finset.notMem_empty _))]
    · rw [Finset.prod_eq_single (⟨.long k0, by rw [hScope]; exact Finset.mem_singleton_self _⟩ : ↥(longIntervalScope i j))]
      · have hMain : ∀ (i' j' : Fin (m + 1)) (hi' : k0.castSucc = i') (hj' : k0.succ = j')
            (hle : i'.val ≤ j'.val) (x' : LegAssign Dom {.longWire i', .longWire j'}),
            T (.long k0) (fun l =>
              if h : l.val ∈ ({.longWire i', .longWire j'} : Finset (OneLongLeg m r)) then x' ⟨l.val, h⟩
              else absurd (show l.val ∈ (∅ : Finset (OneLongLeg m r)) by
                rw [← Finset.sdiff_self ({.longWire i', .longWire j'} : Finset (OneLongLeg m r))]
                refine Finset.mem_sdiff.mpr ⟨?_, h⟩
                rw [← hi', ← hj']; exact l.2) (Finset.notMem_empty _)) =
              longProd (W := fun t => Dom (.longWire t)) (extractLongMat T) i' j' hle
                (x' ⟨.longWire j', by simp⟩) (x' ⟨.longWire i', by simp⟩) := by
          rintro _ _ rfl rfl hle x'
          rw [longProd_succ _ k0.castSucc k0 le_rfl, longProd_self, Matrix.mul_one]
          dsimp only [extractLongMat, Matrix.of_apply]
          apply congrArg (T (.long k0))
          refine (mkLongEdgeAssign_eta k0 _).trans ?_
          simp
        exact hMain i j hCast hSucc _ x
      · intro e _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp (by rw [← hScope]; exact e.2))) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hne; exfalso; apply hne; funext l
      exact absurd (show l.val ∈ (∅ : Finset (OneLongLeg m r)) by rw [← hEmpty]; exact l.2) (Finset.notMem_empty _)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ d ih =>
    intro i j hd x
    obtain ⟨kLast, rfl⟩ : ∃ k : Fin m, j = k.succ :=
      ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩
    have hkVal : kLast.val = i.val + d + 1 := by simp only [Fin.val_succ] at hd; omega
    have hNotMem : OneLongSite.long kLast ∉ longIntervalScope (r := r) i kLast.castSucc := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨k, hk, hEq⟩
      cases hEq; have := (Finset.mem_filter.mp hk).2; simp at this
    have hScopeSplit : longIntervalScope (r := r) i kLast.succ =
        insert (.long kLast) (longIntervalScope (r := r) i kLast.castSucc) := by
      ext e; simp only [longIntervalScope, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        by_cases hk : k = kLast
        · exact Or.inl (congrArg OneLongSite.long hk)
        · exact Or.inr ⟨k, ⟨h1, by have : k.val ≠ kLast.val := fun h => hk (Fin.ext h); simp only [Fin.val_succ, Fin.val_castSucc] at h2 ⊢; omega⟩, rfl⟩
      · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩)
        · exact ⟨kLast, ⟨by omega, by simp⟩, rfl⟩
        · exact ⟨k, ⟨h1, by simp only [Fin.val_succ, Fin.val_castSucc] at h2 ⊢; omega⟩, rfl⟩
    have hBiUnion : ∀ l, l ∈ (longIntervalScope (r := r) i kLast.castSucc).biUnion (oneLongThetaInc m r) ↔
        ∃ t : Fin (m + 1), i.val ≤ t.val ∧ t.val ≤ kLast.castSucc.val ∧ l = .longWire t := by
      intro l; simp only [Finset.mem_biUnion, longIntervalScope, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨k, ⟨h1, h2⟩, rfl⟩, hle⟩
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
        rcases hle with rfl | rfl
        · exact ⟨k.castSucc, h1, by simp at h2 ⊢; omega, rfl⟩
        · exact ⟨k.succ, by simp; omega, by simp at h2 ⊢; omega, rfl⟩
      · rintro ⟨t, ht1, ht2, rfl⟩
        simp only [Fin.val_castSucc] at ht2
        by_cases hteq : t.val = kLast.val
        · have htm : kLast.val - 1 < m := by have := kLast.isLt; omega
          refine ⟨.long ⟨kLast.val - 1, htm⟩, ⟨⟨kLast.val - 1, htm⟩, ⟨by dsimp only; omega, by simp only [Fin.val_castSucc]; omega⟩, rfl⟩, ?_⟩
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          exact Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))
        · have htm : t.val < m := by have := kLast.isLt; omega
          refine ⟨.long ⟨t.val, htm⟩, ⟨⟨t.val, htm⟩, ⟨ht1, by simp only [Fin.val_castSucc]; omega⟩, rfl⟩, ?_⟩
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          exact Or.inl (Fin.ext rfl)
    rw [hScopeSplit]
    have hPeel := evalSubTNK_peel_one (oneLongThetaInc m r) T (.long kLast)
      (longIntervalScope (r := r) i kLast.castSucc) hNotMem
      {.longWire i, .longWire kLast.succ} {.longWire i, .longWire kLast.castSucc} {.longWire kLast.castSucc}
      (Finset.disjoint_left.mpr fun l hlC hlO => by
        rw [Finset.mem_singleton.mp hlC] at hlO
        simp only [Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq] at hlO
        rcases hlO with h | h
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv)
      (Finset.singleton_subset_iff.mpr ((hBiUnion _).mpr ⟨kLast.castSucc, by simp; omega, le_rfl, rfl⟩))
      (Finset.singleton_subset_iff.mpr (by simp [oneLongThetaInc]))
      (fun l hl => by
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ (by simp))
      (by
        ext l; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_inter, hBiUnion]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl ⟨Or.inl rfl, ⟨i, le_rfl, by simp; omega, rfl⟩⟩
          · exact Or.inr rfl
        · rintro (⟨rfl | rfl, ⟨t, _, ht2, hEq⟩⟩ | rfl)
          · exact Or.inl rfl
          · cases hEq; simp at ht2
          · exact Or.inr rfl)
      (Finset.disjoint_left.mpr fun l hlE hlInt => by
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlE
        rcases Finset.mem_sdiff.mp hlInt with ⟨hlA, hlNotO'⟩
        rcases hlE with rfl | rfl
        · exact hlNotO' (by simp)
        · rcases (hBiUnion _).mp hlA with ⟨t, _, ht2, hEq⟩
          cases hEq; simp at ht2)
      x
    rw [hPeel]
    let eMid : Dom (.longWire kLast.castSucc) ≃ LegAssign Dom {.longWire kLast.castSucc} :=
      { toFun := fun mid l => cast (congrArg Dom (Finset.mem_singleton.mp l.2).symm) mid
        invFun := fun c => c ⟨.longWire kLast.castSucc, Finset.mem_singleton_self _⟩
        left_inv := fun _ => rfl
        right_inv := fun c => funext fun ⟨lv, hlv⟩ => by
          have h := Finset.mem_singleton.mp hlv; subst h; rfl }
    rw [← Equiv.sum_comp eMid]
    have hTerm : ∀ mid : Dom (.longWire kLast.castSucc),
        T (.long kLast) (fun l =>
          if h : l.val ∈ ({.longWire i, .longWire kLast.succ} : Finset (OneLongLeg m r)) then x ⟨l.val, h⟩
          else eMid mid ⟨l.val, (Finset.mem_union.mp (by
            have hl := l.2; simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with h1 | h1
            · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · rw [h1]; exact Finset.mem_union_left _ (by simp))).resolve_left h⟩) *
        evalSubTNK (oneLongThetaInc m r) T (longIntervalScope (r := r) i kLast.castSucc) {.longWire i, .longWire kLast.castSucc}
          (fun l =>
            if h : l.val ∈ ({.longWire kLast.castSucc} : Finset (OneLongLeg m r)) then eMid mid ⟨l.val, h⟩
            else x ⟨l.val, by
              have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl h
              rw [hl.resolve_right h]; simp⟩) =
        extractLongMat T kLast (x ⟨.longWire kLast.succ, by simp⟩) mid *
        longProd (W := fun t => Dom (.longWire t)) (extractLongMat T) i kLast.castSucc (by simp; omega) mid (x ⟨.longWire i, by simp⟩) := by
      intro mid
      refine congrArg₂ (· * ·) ?_ ?_
      · dsimp only [extractLongMat, Matrix.of_apply]
        apply congrArg (T (.long kLast))
        refine (mkLongEdgeAssign_eta kLast _).trans ?_
        have hNotIn : OneLongLeg.longWire kLast.castSucc ∉ ({.longWire i, .longWire kLast.succ} : Finset (OneLongLeg m r)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          rintro (h | h)
          · have hv := congrArg Fin.val h; simp at hv; omega
          · have hv := congrArg Fin.val h; simp at hv
        have hInOut : OneLongLeg.longWire kLast.succ ∈ ({.longWire i, .longWire kLast.succ} : Finset (OneLongLeg m r)) := by simp
        simp only [hNotIn, hInOut, ↓reduceDIte, eMid, Equiv.coe_fn_mk]
        rfl
      · have hIH := ih i kLast.castSucc (by simp; omega) (fun l =>
          if h : l.val ∈ ({.longWire kLast.castSucc} : Finset (OneLongLeg m r)) then eMid mid ⟨l.val, h⟩
          else x ⟨l.val, by
            have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl h
            rw [hl.resolve_right h]; simp⟩)
        have hNe : (OneLongLeg.longWire i : OneLongLeg m r) ≠ .longWire kLast.castSucc := fun h => by
          have hv := congrArg (fun u => match u with | .longWire t => t.val | _ => 0) h
          simp at hv; omega
        simpa [eMid, hNe] using hIH
    trans (∑ mid : Dom (.longWire kLast.castSucc),
        extractLongMat T kLast (x ⟨.longWire kLast.succ, by simp⟩) mid *
          longProd (W := fun t => Dom (.longWire t)) (extractLongMat T) i kLast.castSucc (by simp; omega) mid (x ⟨.longWire i, by simp⟩))
    · exact Finset.sum_congr rfl fun mid _ => hTerm mid
    rw [longProd_succ _ i kLast (by simp; omega), Matrix.mul_apply]

/-- Universal contraction 3: source-hub prefix `srcPrefixScope j U`. -/
lemma eval_srcPrefix_eq {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (j : Fin (m + 1)) (U : Finset (Fin r))
    (x : LegAssign Dom (insert (.longWire j) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn))) :
    evalSubTNK (oneLongThetaInc m r) T (srcPrefixScope (r := r) j U)
        (insert (.longWire j) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn)) x =
      srcSlice T j U
        (fun a => x ⟨.shortOut a.val, by simp [a.2]⟩)
        (fun a => x ⟨.shortIn a.val, by simp [Finset.mem_sdiff.mp a.2]⟩)
        (x ⟨.longWire j, by simp⟩) := by
  classical
  -- Induct on `j.val`!
  suffices hInd : ∀ (n : ℕ) (hn : n < m + 1)
      (x : LegAssign Dom (insert (.longWire ⟨n, hn⟩) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn))),
      evalSubTNK (oneLongThetaInc m r) T (srcPrefixScope (r := r) ⟨n, hn⟩ U)
          (insert (.longWire ⟨n, hn⟩) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn)) x =
        srcSlice T ⟨n, hn⟩ U
          (fun a => x ⟨.shortOut a.val, by simp [a.2]⟩)
          (fun a => x ⟨.shortIn a.val, by simp [Finset.mem_sdiff.mp a.2]⟩)
          (x ⟨.longWire ⟨n, hn⟩, by simp⟩) by
    exact hInd j.val j.isLt x
  intro n; induction n with
  | zero =>
    intro hn x
    let j0 : Fin (m + 1) := ⟨0, hn⟩
    have hj0 : j0 = 0 := Fin.ext rfl
    let O0 : Finset (OneLongLeg m r) := insert (.longWire j0) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn)
    have hScope0 : srcPrefixScope (r := r) j0 U = insert .src (U.image .short) := by
      ext e; simp only [srcPrefixScope, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, j0, Nat.not_lt_zero, false_and, exists_false, false_or]
    have hInt0 : ((srcPrefixScope (r := r) j0 U).biUnion (oneLongThetaInc m r)) \ O0 = U.image .shortIn := by
      ext l
      rw [hScope0]
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image,
        O0, Finset.mem_union, Finset.mem_univ, true_and]
      cases l with
      | longWire k =>
        constructor
        · rintro ⟨⟨e, rfl | ⟨_, _, rfl⟩, hle⟩, hnot⟩
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle
            exact absurd (Or.inl (congrArg OneLongLeg.longWire (hle.trans hj0.symm))) hnot
          · simp [oneLongThetaInc] at hle
        · rintro ⟨_, _, hc⟩; cases hc
      | shortOut a =>
        constructor
        · rintro ⟨⟨e, rfl | ⟨a', ha', rfl⟩, hle⟩, hnot⟩
          · simp [oneLongThetaInc] at hle
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
              OneLongLeg.shortOut.injEq, reduceCtorEq, false_or] at hle
            subst hle; exact absurd (Or.inr (Or.inl ⟨a, ha', rfl⟩)) hnot
        · rintro ⟨_, _, hc⟩; cases hc
      | shortIn a =>
        constructor
        · rintro ⟨_, hnot⟩
          refine ⟨a, ?_, rfl⟩
          by_contra ha; exact hnot (Or.inr (Or.inr ⟨a, ha, rfl⟩))
        · rintro ⟨a', ha', hEq⟩; cases hEq
          refine ⟨⟨.src, Or.inl rfl, by simp [oneLongThetaInc]⟩, ?_⟩
          rintro (h1 | ⟨_, _, h1⟩ | ⟨b, hb, h1⟩)
          · cases h1
          · cases h1
          · cases h1; exact hb ha'
    let eInt0 : (∀ a : ↥U, Dom (.shortIn a.val)) ≃
        LegAssign Dom (((srcPrefixScope (r := r) j0 U).biUnion (oneLongThetaInc m r)) \ O0) :=
      { toFun := fun pU l =>
          match hlv : l.val with
          | .shortIn a =>
            have ha : a ∈ U := by
              have hm : (OneLongLeg.shortIn a : OneLongLeg m r) ∈ U.image .shortIn := by rw [← hInt0, ← hlv]; exact l.2
              rcases Finset.mem_image.mp hm with ⟨b, hb, hEq⟩; cases hEq; exact hb
            pU ⟨a, ha⟩
          | .shortOut a => absurd (show (OneLongLeg.shortOut a : OneLongLeg m r) ∈ U.image .shortIn by rw [← hInt0, ← hlv]; exact l.2) (by simp)
          | .longWire k => absurd (show (OneLongLeg.longWire k : OneLongLeg m r) ∈ U.image .shortIn by rw [← hInt0, ← hlv]; exact l.2) (by simp)
        invFun := fun w a => w ⟨.shortIn a.val, hInt0 ▸ Finset.mem_image.mpr ⟨a.val, a.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
          have hm : lv ∈ U.image .shortIn := hInt0 ▸ hlv
          rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩; rfl }
    let eSites0 : ↥(srcPrefixScope (r := r) j0 U) ≃ Option ↥U :=
      { toFun := fun e =>
          match hev : e.val with
          | .src => none
          | .short a =>
            have ha : a ∈ U := by
              have hm : (OneLongSite.short a : OneLongSite m r) ∈ insert .src (U.image .short) := by rw [← hScope0, ← hev]; exact e.2
              rcases Finset.mem_insert.mp hm with h1 | h2
              · cases h1
              · rcases Finset.mem_image.mp h2 with ⟨b, hb, hEq⟩; cases hEq; exact hb
            some ⟨a, ha⟩
          | .snk => absurd (show (OneLongSite.snk : OneLongSite m r) ∈ insert .src (U.image .short) by rw [← hScope0, ← hev]; exact e.2) (by simp)
          | .long k => absurd (show (OneLongSite.long k : OneLongSite m r) ∈ insert .src (U.image .short) by rw [← hScope0, ← hev]; exact e.2) (by simp)
        invFun := fun o => match o with
          | none => ⟨.src, hScope0 ▸ Finset.mem_insert_self _ _⟩
          | some a => ⟨.short a.val, hScope0 ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a.val, a.2, rfl⟩)⟩
        left_inv := fun ⟨ev, hev⟩ => by
          have hm : ev ∈ insert .src (U.image .short) := hScope0 ▸ hev
          rcases Finset.mem_insert.mp hm with rfl | h2
          · rfl
          · rcases Finset.mem_image.mp h2 with ⟨a, _, rfl⟩; rfl
        right_inv := fun o => by cases o <;> rfl }
    unfold evalSubTNK srcSlice
    rw [← Equiv.sum_comp eInt0]
    refine Finset.sum_congr rfl fun pU _ => ?_
    rw [← Equiv.prod_comp eSites0.symm, Fintype.prod_option, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      dsimp only [eSites0, Equiv.coe_fn_symm_mk, extractShortMat, Matrix.of_apply]
      apply congrArg (T (.short a.val))
      refine (mkShortEdgeAssign_eta a.val _).trans ?_
      simp [eInt0]
    · dsimp only [eSites0, Equiv.coe_fn_symm_mk]
      change _ = prefixVec T 0 _ _
      rw [prefixVec_zero]
      dsimp only [extractSrcVec]
      apply congrArg (T .src)
      refine (mkSrcAssign_eta _).trans ?_
      congr 1
      · have hIn0 : OneLongLeg.longWire 0 ∈
            insert (.longWire ⟨0, hn⟩) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn) :=
          Finset.mem_insert_self _ _
        simp only [hIn0, ↓reduceDIte]
        rfl
      · funext a
        by_cases ha : a ∈ U
        · simp [ha, eInt0]
        · simp [ha]
  | succ n ih =>
    intro hn x
    let k : Fin m := ⟨n, by omega⟩
    have hNotMem : OneLongSite.long k ∉ srcPrefixScope (r := r) k.castSucc U := by
      intro hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · cases h1
      · rcases Finset.mem_union.mp h2 with hL | hS
        · rcases Finset.mem_image.mp hL with ⟨c, hc, hEq⟩
          cases hEq; have := (Finset.mem_filter.mp hc).2; simp [k] at this
        · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
    have hScopeSplit : srcPrefixScope (r := r) k.succ U =
        insert (.long k) (srcPrefixScope (r := r) k.castSucc U) := by
      ext e; simp only [srcPrefixScope, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · by_cases hck : c = k
          · exact Or.inl (congrArg OneLongSite.long hck)
          · exact Or.inr (Or.inr (Or.inl ⟨c, by
              change c.val < n
              have hcn : c.val ≠ n := fun h => hck (Fin.ext h)
              change c.val < n + 1 at hc
              omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
      · rintro (rfl | rfl | ⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inr (Or.inl ⟨k, by simp [k], rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨c, by simp [k] at hc ⊢; omega, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    let SRest : Finset (OneLongLeg m r) := U.image .shortOut ∪ (Finset.univ \ U).image .shortIn
    have hBiUnion : ∀ l, l ∈ (srcPrefixScope (r := r) k.castSucc U).biUnion (oneLongThetaInc m r) ↔
        (∃ t : Fin (m + 1), t.val ≤ k.val ∧ l = .longWire t) ∨
        (∃ a : Fin r, l = .shortIn a) ∨ (∃ a ∈ U, l = .shortOut a) := by
      intro l; simp only [Finset.mem_biUnion, srcPrefixScope, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      cases l with
      | shortIn a =>
        constructor
        · intro _; exact Or.inr (Or.inl ⟨a, rfl⟩)
        · intro _; exact ⟨.src, Or.inl rfl, by simp [oneLongThetaInc]⟩
      | shortOut a =>
        constructor
        · rintro ⟨_, rfl | ⟨_, _, rfl⟩ | ⟨a', ha', rfl⟩, hle⟩
          · simp [oneLongThetaInc] at hle
          · simp [oneLongThetaInc] at hle
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
              OneLongLeg.shortOut.injEq, reduceCtorEq, false_or] at hle
            subst hle; exact Or.inr (Or.inr ⟨a, ha', rfl⟩)
        · rintro (⟨_, _, hc⟩ | ⟨_, hc⟩ | ⟨a', ha', hEq⟩)
          · cases hc
          · cases hc
          · cases hEq; exact ⟨.short a, Or.inr (Or.inr ⟨a, ha', rfl⟩), by simp [oneLongThetaInc]⟩
      | longWire t =>
        constructor
        · rintro ⟨_, rfl | ⟨c, hc, rfl⟩ | ⟨_, _, rfl⟩, hle⟩
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle
            exact Or.inl ⟨t, by have hv := congrArg Fin.val hle; simp only [Fin.val_zero] at hv; omega, rfl⟩
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq] at hle
            refine Or.inl ⟨t, ?_, rfl⟩
            rcases hle with h | h <;> (have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv hc; omega)
          · simp [oneLongThetaInc] at hle
        · rintro (⟨t', ht', hEq⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩)
          · cases hEq
            by_cases ht0 : t.val = 0
            · exact ⟨.src, Or.inl rfl, by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext ht0⟩
            · have htm : t.val - 1 < m := by have := t.isLt; omega
              exact ⟨.long ⟨t.val - 1, htm⟩, Or.inr (Or.inl ⟨⟨t.val - 1, htm⟩, by simp; omega, rfl⟩),
                by simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]; right; exact Fin.ext (by simp; omega)⟩
          · cases hc
          · cases hc
    have hPeel := evalSubTNK_peel_one (oneLongThetaInc m r) T (.long k)
      (srcPrefixScope (r := r) k.castSucc U) hNotMem
      (insert (.longWire k.succ) SRest) (insert (.longWire k.castSucc) SRest) {.longWire k.castSucc}
      (Finset.disjoint_left.mpr fun l hlC hlO => by
        rw [Finset.mem_singleton.mp hlC] at hlO
        simp only [SRest, Finset.mem_insert, Finset.mem_union, Finset.mem_image, OneLongLeg.longWire.injEq] at hlO
        rcases hlO with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · have hv := congrArg Fin.val h; simp at hv
        · cases h
        · cases h)
      (Finset.singleton_subset_iff.mpr ((hBiUnion _).mpr (Or.inl ⟨k.castSucc, by simp, rfl⟩)))
      (Finset.singleton_subset_iff.mpr (by simp [oneLongThetaInc]))
      (fun l hl => by
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      (by
        ext l
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
          hBiUnion, SRest, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
        cases l with
        | longWire t =>
          constructor
          · rintro (h | ⟨_, _, hc⟩ | ⟨_, _, hc⟩)
            · cases h; exact Or.inr rfl
            · cases hc
            · cases hc
          · rintro (⟨h | ⟨_, _, hc⟩ | ⟨_, _, hc⟩, hA⟩ | h)
            · cases h
              rcases hA with ⟨t', ht', hEq⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩
              · cases hEq; simp at ht'
              · cases hc
              · cases hc
            · cases hc
            · cases hc
            · cases h; exact Or.inl rfl
        | shortIn a =>
          constructor
          · rintro (h | ⟨_, _, hc⟩ | ⟨a', ha', hEq⟩)
            · cases h
            · cases hc
            · cases hEq; exact Or.inl ⟨Or.inr (Or.inr ⟨a, ha', rfl⟩), Or.inr (Or.inl ⟨a, rfl⟩)⟩
          · rintro (⟨h | ⟨_, _, hc⟩ | ⟨a', ha', hEq⟩, _⟩ | h)
            · cases h
            · cases hc
            · cases hEq; exact Or.inr (Or.inr ⟨a, ha', rfl⟩)
            · cases h
        | shortOut a =>
          constructor
          · rintro (h | ⟨a', ha', hEq⟩ | ⟨_, _, hc⟩)
            · cases h
            · cases hEq; exact Or.inl ⟨Or.inr (Or.inl ⟨a, ha', rfl⟩), Or.inr (Or.inr ⟨a, ha', rfl⟩)⟩
            · cases hc
          · rintro (⟨h | ⟨a', ha', hEq⟩ | ⟨_, _, hc⟩, _⟩ | h)
            · cases h
            · cases hEq; exact Or.inr (Or.inl ⟨a, ha', rfl⟩)
            · cases hc
            · cases h)
      (Finset.disjoint_left.mpr fun l hlE hlInt => by
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlE
        rcases Finset.mem_sdiff.mp hlInt with ⟨hlA, hlNotO'⟩
        rcases hlE with rfl | rfl
        · exact hlNotO' (Finset.mem_insert_self _ _)
        · rcases (hBiUnion _).mp hlA with ⟨t, ht, hEq⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩
          · cases hEq; simp at ht
          · cases hc
          · cases hc)
      x
    change evalSubTNK (oneLongThetaInc m r) T (srcPrefixScope (r := r) k.succ U)
        (insert (.longWire k.succ) SRest) x = _
    rw [hScopeSplit, hPeel]
    let eMid : Dom (.longWire k.castSucc) ≃ LegAssign Dom {.longWire k.castSucc} :=
      { toFun := fun mid l => cast (congrArg Dom (Finset.mem_singleton.mp l.2).symm) mid
        invFun := fun c => c ⟨.longWire k.castSucc, Finset.mem_singleton_self _⟩
        left_inv := fun _ => rfl
        right_inv := fun c => funext fun ⟨lv, hlv⟩ => by
          have h := Finset.mem_singleton.mp hlv; subst h; rfl }
    rw [← Equiv.sum_comp eMid]
    have hTerm : ∀ mid : Dom (.longWire k.castSucc),
        T (.long k) (fun l =>
          if h : l.val ∈ insert (.longWire k.succ) SRest then x ⟨l.val, h⟩
          else eMid mid ⟨l.val, (Finset.mem_union.mp (by
            have hl := l.2; simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with h1 | h1
            · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _))).resolve_left h⟩) *
        evalSubTNK (oneLongThetaInc m r) T (srcPrefixScope (r := r) k.castSucc U) (insert (.longWire k.castSucc) SRest)
          (fun l =>
            if h : l.val ∈ ({.longWire k.castSucc} : Finset (OneLongLeg m r)) then eMid mid ⟨l.val, h⟩
            else x ⟨l.val, by
              have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl h
              exact Finset.mem_insert_of_mem (hl.resolve_left h)⟩) =
        extractLongMat T k (x ⟨.longWire k.succ, Finset.mem_insert_self _ _⟩) mid *
        srcSlice T k.castSucc U
          (fun a => x ⟨.shortOut a.val, by simp [a.2]⟩)
          (fun a => x ⟨.shortIn a.val, by simp [Finset.mem_sdiff.mp a.2]⟩) mid := by
      intro mid
      refine congrArg₂ (· * ·) ?_ ?_
      · dsimp only [extractLongMat, Matrix.of_apply]
        apply congrArg (T (.long k))
        refine (mkLongEdgeAssign_eta k _).trans ?_
        have hNotIn : OneLongLeg.longWire k.castSucc ∉ insert (.longWire k.succ) SRest := by
          simp only [SRest, Finset.mem_insert, Finset.mem_union, Finset.mem_image, OneLongLeg.longWire.injEq]
          rintro (h | ⟨_, _, h⟩ | ⟨_, _, h⟩)
          · have hv := congrArg Fin.val h; simp at hv
          · cases h
          · cases h
        have hInOut : OneLongLeg.longWire k.succ ∈ insert (.longWire k.succ) SRest := Finset.mem_insert_self _ _
        simp only [hNotIn, hInOut, ↓reduceDIte, eMid, Equiv.coe_fn_mk]
        rfl
      · have hIH := ih (by omega) (fun l =>
          if h : l.val ∈ ({.longWire k.castSucc} : Finset (OneLongLeg m r)) then eMid mid ⟨l.val, h⟩
          else x ⟨l.val, by
            have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl h
            exact Finset.mem_insert_of_mem (hl.resolve_left h)⟩)
        simpa [k, eMid] using hIH
    trans (∑ mid : Dom (.longWire k.castSucc),
        extractLongMat T k (x ⟨.longWire k.succ, Finset.mem_insert_self _ _⟩) mid *
          srcSlice T k.castSucc U
            (fun a => x ⟨.shortOut a.val, by simp [a.2]⟩)
            (fun a => x ⟨.shortIn a.val, by simp [Finset.mem_sdiff.mp a.2]⟩) mid)
    · exact Finset.sum_congr rfl fun mid _ => hTerm mid
    unfold srcSlice
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pU _ => ?_
    change _ = _ * prefixVec T k.succ _ (x ⟨.longWire k.succ, Finset.mem_insert_self _ _⟩)
    rw [prefixVec_succ, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mid _ => by ring

/-- Universal contraction 4: sink-hub suffix `snkSuffixScope j U`. -/
lemma eval_snkSuffix_eq {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (j : Fin (m + 1)) (U : Finset (Fin r))
    (x : LegAssign Dom (insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut))) :
    evalSubTNK (oneLongThetaInc m r) T (snkSuffixScope (r := r) j U)
        (insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut)) x =
      snkSlice T j U
        (fun a => x ⟨.shortIn a.val, by simp [a.2]⟩)
        (fun a => x ⟨.shortOut a.val, by simp [Finset.mem_sdiff.mp a.2]⟩)
        (x ⟨.longWire j, by simp⟩) := by
  classical
  -- Downward induction on `d = m - j.val`!
  suffices hInd : ∀ (d : ℕ) (j : Fin (m + 1)) (hd : j.val + d = m)
      (x : LegAssign Dom (insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut))),
      evalSubTNK (oneLongThetaInc m r) T (snkSuffixScope (r := r) j U)
          (insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut)) x =
        snkSlice T j U
          (fun a => x ⟨.shortIn a.val, by simp [a.2]⟩)
          (fun a => x ⟨.shortOut a.val, by simp [Finset.mem_sdiff.mp a.2]⟩)
          (x ⟨.longWire j, by simp⟩) by
    exact hInd (m - j.val) j (by have := j.isLt; omega) x
  intro d; induction d with
  | zero =>
    intro j hd x
    have hjm : j = Fin.last m := Fin.ext (by simp; omega)
    subst hjm
    let Om : Finset (OneLongLeg m r) := insert (.longWire (Fin.last m)) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut)
    have hScopeM : snkSuffixScope (r := r) (Fin.last m) U = insert .snk (U.image .short) := by
      ext e; simp only [snkSuffixScope, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inl rfl
        · exfalso; have := k.isLt; omega
        · exact Or.inr ⟨a, ha, rfl⟩
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    have hIntM : ((snkSuffixScope (r := r) (Fin.last m) U).biUnion (oneLongThetaInc m r)) \ Om = U.image .shortOut := by
      ext l; rw [hScopeM]
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image,
        Om, Finset.mem_union, Finset.mem_univ, true_and]
      cases l with
      | longWire k =>
        constructor
        · rintro ⟨⟨e, rfl | ⟨_, _, rfl⟩, hle⟩, hnot⟩
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle
            exact absurd (Or.inl (congrArg OneLongLeg.longWire hle)) hnot
          · simp [oneLongThetaInc] at hle
        · rintro ⟨_, _, hc⟩; cases hc
      | shortIn a =>
        constructor
        · rintro ⟨⟨e, rfl | ⟨a', ha', rfl⟩, hle⟩, hnot⟩
          · simp [oneLongThetaInc] at hle
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
              OneLongLeg.shortIn.injEq, reduceCtorEq, or_false] at hle
            subst hle; exact absurd (Or.inr (Or.inl ⟨a, ha', rfl⟩)) hnot
        · rintro ⟨_, _, hc⟩; cases hc
      | shortOut a =>
        constructor
        · rintro ⟨_, hnot⟩
          refine ⟨a, ?_, rfl⟩
          by_contra ha; exact hnot (Or.inr (Or.inr ⟨a, ha, rfl⟩))
        · rintro ⟨a', ha', hEq⟩; cases hEq
          refine ⟨⟨.snk, Or.inl rfl, by simp [oneLongThetaInc]⟩, ?_⟩
          rintro (h1 | ⟨_, _, h1⟩ | ⟨b, hb, h1⟩)
          · cases h1
          · cases h1
          · cases h1; exact hb ha'
    let eIntM : (∀ a : ↥U, Dom (.shortOut a.val)) ≃
        LegAssign Dom (((snkSuffixScope (r := r) (Fin.last m) U).biUnion (oneLongThetaInc m r)) \ Om) :=
      { toFun := fun qU l =>
          match hlv : l.val with
          | .shortOut a =>
            have ha : a ∈ U := by
              have hm : (OneLongLeg.shortOut a : OneLongLeg m r) ∈ U.image .shortOut := by rw [← hIntM, ← hlv]; exact l.2
              rcases Finset.mem_image.mp hm with ⟨b, hb, hEq⟩; cases hEq; exact hb
            qU ⟨a, ha⟩
          | .shortIn a => absurd (show (OneLongLeg.shortIn a : OneLongLeg m r) ∈ U.image .shortOut by rw [← hIntM, ← hlv]; exact l.2) (by simp)
          | .longWire k => absurd (show (OneLongLeg.longWire k : OneLongLeg m r) ∈ U.image .shortOut by rw [← hIntM, ← hlv]; exact l.2) (by simp)
        invFun := fun w a => w ⟨.shortOut a.val, hIntM ▸ Finset.mem_image.mpr ⟨a.val, a.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
          have hm : lv ∈ U.image .shortOut := hIntM ▸ hlv
          rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩; rfl }
    let eSitesM : ↥(snkSuffixScope (r := r) (Fin.last m) U) ≃ Option ↥U :=
      { toFun := fun e =>
          match hev : e.val with
          | .snk => none
          | .short a =>
            have ha : a ∈ U := by
              have hm : (OneLongSite.short a : OneLongSite m r) ∈ insert .snk (U.image .short) := by rw [← hScopeM, ← hev]; exact e.2
              rcases Finset.mem_insert.mp hm with h1 | h2
              · cases h1
              · rcases Finset.mem_image.mp h2 with ⟨b, hb, hEq⟩; cases hEq; exact hb
            some ⟨a, ha⟩
          | .src => absurd (show (OneLongSite.src : OneLongSite m r) ∈ insert .snk (U.image .short) by rw [← hScopeM, ← hev]; exact e.2) (by simp)
          | .long k => absurd (show (OneLongSite.long k : OneLongSite m r) ∈ insert .snk (U.image .short) by rw [← hScopeM, ← hev]; exact e.2) (by simp)
        invFun := fun o => match o with
          | none => ⟨.snk, hScopeM ▸ Finset.mem_insert_self _ _⟩
          | some a => ⟨.short a.val, hScopeM ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a.val, a.2, rfl⟩)⟩
        left_inv := fun ⟨ev, hev⟩ => by
          have hm : ev ∈ insert .snk (U.image .short) := hScopeM ▸ hev
          rcases Finset.mem_insert.mp hm with rfl | h2
          · rfl
          · rcases Finset.mem_image.mp h2 with ⟨a, _, rfl⟩; rfl
        right_inv := fun o => by cases o <;> rfl }
    unfold evalSubTNK snkSlice
    rw [← Equiv.sum_comp eIntM]
    refine Finset.sum_congr rfl fun qU _ => ?_
    rw [← Equiv.prod_comp eSitesM.symm, Fintype.prod_option, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      dsimp only [eSitesM, Equiv.coe_fn_symm_mk, extractShortMat, Matrix.of_apply]
      apply congrArg (T (.short a.val))
      refine (mkShortEdgeAssign_eta a.val _).trans ?_
      simp [eIntM]
    · dsimp only [eSitesM, Equiv.coe_fn_symm_mk]
      rw [suffixVec_last]
      dsimp only [extractSnkVec]
      apply congrArg (T .snk)
      refine (mkSnkAssign_eta _).trans ?_
      congr 1
      · have hInM : OneLongLeg.longWire (Fin.last m) ∈
            insert (.longWire (Fin.last m)) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut) :=
          Finset.mem_insert_self _ _
        simp only [hInM, ↓reduceDIte]
      · funext a
        by_cases ha : a ∈ U
        · simp [ha, eIntM]
        · simp [ha]
  | succ d ih =>
    intro j hd x
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.castSucc := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
    have hNotMem : OneLongSite.long k ∉ snkSuffixScope (r := r) k.succ U := by
      intro hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · cases h1
      · rcases Finset.mem_union.mp h2 with hL | hS
        · rcases Finset.mem_image.mp hL with ⟨c, hc, hEq⟩
          cases hEq; have := (Finset.mem_filter.mp hc).2; simp at this
        · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
    have hScopeSplit : snkSuffixScope (r := r) k.castSucc U =
        insert (.long k) (snkSuffixScope (r := r) k.succ U) := by
      ext e; simp only [snkSuffixScope, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · by_cases hck : c = k
          · exact Or.inl (congrArg OneLongSite.long hck)
          · exact Or.inr (Or.inr (Or.inl ⟨c, by have : c.val ≠ k.val := fun h => hck (Fin.ext h); simp only [Fin.val_castSucc, Fin.val_succ] at hc ⊢; omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
      · rintro (rfl | rfl | ⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inr (Or.inl ⟨k, by simp, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨c, by simp only [Fin.val_castSucc, Fin.val_succ] at hc ⊢; omega, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    let SRest : Finset (OneLongLeg m r) := U.image .shortIn ∪ (Finset.univ \ U).image .shortOut
    have hBiUnion : ∀ l, l ∈ (snkSuffixScope (r := r) k.succ U).biUnion (oneLongThetaInc m r) ↔
        (∃ t : Fin (m + 1), k.succ.val ≤ t.val ∧ l = .longWire t) ∨
        (∃ a : Fin r, l = .shortOut a) ∨ (∃ a ∈ U, l = .shortIn a) := by
      intro l; simp only [Finset.mem_biUnion, snkSuffixScope, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      cases l with
      | shortOut a =>
        constructor
        · intro _; exact Or.inr (Or.inl ⟨a, rfl⟩)
        · intro _; exact ⟨.snk, Or.inl rfl, by simp [oneLongThetaInc]⟩
      | shortIn a =>
        constructor
        · rintro ⟨_, rfl | ⟨_, _, rfl⟩ | ⟨a', ha', rfl⟩, hle⟩
          · simp [oneLongThetaInc] at hle
          · simp [oneLongThetaInc] at hle
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
              OneLongLeg.shortIn.injEq, reduceCtorEq, or_false] at hle
            subst hle; exact Or.inr (Or.inr ⟨a, ha', rfl⟩)
        · rintro (⟨_, _, hc⟩ | ⟨_, hc⟩ | ⟨a', ha', hEq⟩)
          · cases hc
          · cases hc
          · cases hEq; exact ⟨.short a, Or.inr (Or.inr ⟨a, ha', rfl⟩), by simp [oneLongThetaInc]⟩
      | longWire t =>
        constructor
        · rintro ⟨_, rfl | ⟨c, hc, rfl⟩ | ⟨_, _, rfl⟩, hle⟩
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle
            exact Or.inl ⟨t, by have hv := congrArg Fin.val hle; simp at hv; have := k.isLt; omega, rfl⟩
          · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq] at hle
            refine Or.inl ⟨t, ?_, rfl⟩
            rcases hle with h | h <;> (have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv hc ⊢; omega)
          · simp [oneLongThetaInc] at hle
        · rintro (⟨t', ht', hEq⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩)
          · cases hEq
            by_cases htm : t.val = m
            · exact ⟨.snk, Or.inl rfl, by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext (by simp; exact htm)⟩
            · have htlt : t.val < m := by have := t.isLt; omega
              exact ⟨.long ⟨t.val, htlt⟩, Or.inr (Or.inl ⟨⟨t.val, htlt⟩, by simp at ht' ⊢; exact ht', rfl⟩),
                by simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext rfl⟩
          · cases hc
          · cases hc
    have hPeel := evalSubTNK_peel_one (oneLongThetaInc m r) T (.long k)
      (snkSuffixScope (r := r) k.succ U) hNotMem
      (insert (.longWire k.castSucc) SRest) (insert (.longWire k.succ) SRest) {.longWire k.succ}
      (Finset.disjoint_left.mpr fun l hlC hlO => by
        rw [Finset.mem_singleton.mp hlC] at hlO
        simp only [SRest, Finset.mem_insert, Finset.mem_union, Finset.mem_image, OneLongLeg.longWire.injEq] at hlO
        rcases hlO with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · have hv := congrArg Fin.val h; simp at hv
        · cases h
        · cases h)
      (Finset.singleton_subset_iff.mpr ((hBiUnion _).mpr (Or.inl ⟨k.succ, le_rfl, rfl⟩)))
      (Finset.singleton_subset_iff.mpr (by simp [oneLongThetaInc]))
      (fun l hl => by
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
      (by
        ext l
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
          hBiUnion, SRest, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
        cases l with
        | longWire t =>
          constructor
          · rintro (h | ⟨_, _, hc⟩ | ⟨_, _, hc⟩)
            · cases h; exact Or.inr rfl
            · cases hc
            · cases hc
          · rintro (⟨h | ⟨_, _, hc⟩ | ⟨_, _, hc⟩, hA⟩ | h)
            · cases h
              rcases hA with ⟨t', ht', hEq⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩
              · cases hEq; simp at ht'
              · cases hc
              · cases hc
            · cases hc
            · cases hc
            · cases h; exact Or.inl rfl
        | shortOut a =>
          constructor
          · rintro (h | ⟨_, _, hc⟩ | ⟨a', ha', hEq⟩)
            · cases h
            · cases hc
            · cases hEq; exact Or.inl ⟨Or.inr (Or.inr ⟨a, ha', rfl⟩), Or.inr (Or.inl ⟨a, rfl⟩)⟩
          · rintro (⟨h | ⟨_, _, hc⟩ | ⟨a', ha', hEq⟩, _⟩ | h)
            · cases h
            · cases hc
            · cases hEq; exact Or.inr (Or.inr ⟨a, ha', rfl⟩)
            · cases h
        | shortIn a =>
          constructor
          · rintro (h | ⟨a', ha', hEq⟩ | ⟨_, _, hc⟩)
            · cases h
            · cases hEq; exact Or.inl ⟨Or.inr (Or.inl ⟨a, ha', rfl⟩), Or.inr (Or.inr ⟨a, ha', rfl⟩)⟩
            · cases hc
          · rintro (⟨h | ⟨a', ha', hEq⟩ | ⟨_, _, hc⟩, _⟩ | h)
            · cases h
            · cases hEq; exact Or.inr (Or.inl ⟨a, ha', rfl⟩)
            · cases hc
            · cases h)
      (Finset.disjoint_left.mpr fun l hlE hlInt => by
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlE
        rcases Finset.mem_sdiff.mp hlInt with ⟨hlA, hlNotO'⟩
        rcases hlE with rfl | rfl
        · rcases (hBiUnion _).mp hlA with ⟨t, ht, hEq⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩
          · cases hEq; simp at ht
          · cases hc
          · cases hc
        · exact hlNotO' (Finset.mem_insert_self _ _))
      x
    rw [hScopeSplit, hPeel]
    let eMid : Dom (.longWire k.succ) ≃ LegAssign Dom {.longWire k.succ} :=
      { toFun := fun mid l => cast (congrArg Dom (Finset.mem_singleton.mp l.2).symm) mid
        invFun := fun c => c ⟨.longWire k.succ, Finset.mem_singleton_self _⟩
        left_inv := fun _ => rfl
        right_inv := fun c => funext fun ⟨lv, hlv⟩ => by
          have h := Finset.mem_singleton.mp hlv; subst h; rfl }
    rw [← Equiv.sum_comp eMid]
    have hTerm : ∀ mid : Dom (.longWire k.succ),
        T (.long k) (fun l =>
          if h : l.val ∈ insert (.longWire k.castSucc) SRest then x ⟨l.val, h⟩
          else eMid mid ⟨l.val, (Finset.mem_union.mp (by
            have hl := l.2; simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with h1 | h1
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))).resolve_left h⟩) *
        evalSubTNK (oneLongThetaInc m r) T (snkSuffixScope (r := r) k.succ U) (insert (.longWire k.succ) SRest)
          (fun l =>
            if h : l.val ∈ ({.longWire k.succ} : Finset (OneLongLeg m r)) then eMid mid ⟨l.val, h⟩
            else x ⟨l.val, by
              have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl h
              exact Finset.mem_insert_of_mem (hl.resolve_left h)⟩) =
        extractLongMat T k mid (x ⟨.longWire k.castSucc, by simp⟩) *
        snkSlice T k.succ U
          (fun a => x ⟨.shortIn a.val, by simp [a.2]⟩)
          (fun a => x ⟨.shortOut a.val, by simp [Finset.mem_sdiff.mp a.2]⟩) mid := by
      intro mid
      refine congrArg₂ (· * ·) ?_ ?_
      · dsimp only [extractLongMat, Matrix.of_apply]
        apply congrArg (T (.long k))
        refine (mkLongEdgeAssign_eta k _).trans ?_
        have hInIn : OneLongLeg.longWire k.castSucc ∈ insert (.longWire k.castSucc) SRest := Finset.mem_insert_self _ _
        have hNotOut : OneLongLeg.longWire k.succ ∉ insert (.longWire k.castSucc) SRest := by
          simp only [SRest, Finset.mem_insert, Finset.mem_union, Finset.mem_image, OneLongLeg.longWire.injEq]
          rintro (h | ⟨_, _, h⟩ | ⟨_, _, h⟩)
          · have hv := congrArg Fin.val h; simp at hv
          · cases h
          · cases h
        simp only [hInIn, hNotOut, ↓reduceDIte, eMid, Equiv.coe_fn_mk]
        rfl
      · have hIH := ih k.succ (by simp at hd ⊢; omega) (fun l =>
          if h : l.val ∈ ({.longWire k.succ} : Finset (OneLongLeg m r)) then eMid mid ⟨l.val, h⟩
          else x ⟨l.val, by
            have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl h
            exact Finset.mem_insert_of_mem (hl.resolve_left h)⟩)
        simpa [eMid] using hIH
    trans (∑ mid : Dom (.longWire k.succ),
        extractLongMat T k mid (x ⟨.longWire k.castSucc, by simp⟩) *
          snkSlice T k.succ U
            (fun a => x ⟨.shortIn a.val, by simp [a.2]⟩)
            (fun a => x ⟨.shortOut a.val, by simp [Finset.mem_sdiff.mp a.2]⟩) mid)
    · exact Finset.sum_congr rfl fun mid _ => hTerm mid
    unfold snkSlice
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qU _ => ?_
    rw [suffixVec_castSucc, Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mid _ => by ring

/-- Universal contraction 5: full scalar contraction `evalFullTNK T ∅ emptyLegAssign`. -/
lemma eval_fullTN_eq {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e)) :
    evalFullTNK (oneLongThetaInc m r) T ∅ emptyLegAssign =
      ∑ p : GenShortIn Dom, ∑ q : GenShortOut Dom,
        (∏ a : Fin r, extractShortMat T a (q a) (p a)) *
          dotProduct (extractSnkVec T q) (prefixVec T (Fin.last m) p) := by
  classical
  let A : Finset (OneLongSite m r) := srcPrefixScope (r := r) (Fin.last m) Finset.univ
  have hNotSnk : (OneLongSite.snk : OneLongSite m r) ∉ A := by
    intro hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · cases h1
    · rcases Finset.mem_union.mp h2 with hL | hS <;> (rcases Finset.mem_image.mp ‹_› with ⟨_, _, hc⟩; cases hc)
  have hUniv : (Finset.univ : Finset (OneLongSite m r)) = insert .snk A := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, A, srcPrefixScope, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, true_and, true_iff]
    cases e with
    | snk => exact Or.inl rfl
    | src => exact Or.inr (Or.inl rfl)
    | long k => exact Or.inr (Or.inr (Or.inl ⟨k, k.isLt, rfl⟩))
    | short a => exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))
  have hSnkSubA : oneLongThetaInc m r .snk ⊆ A.biUnion (oneLongThetaInc m r) := by
    intro l hl
    simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hl
    rcases hl with rfl | ⟨a, rfl⟩
    · by_cases hm : m = 0
      · subst hm
        exact Finset.mem_biUnion.mpr ⟨.src, Finset.mem_insert_self _ _, by simp [oneLongThetaInc]⟩
      · have hPos : m - 1 < m := by omega
        refine Finset.mem_biUnion.mpr ⟨.long ⟨m - 1, hPos⟩, Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨m - 1, hPos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPos⟩, rfl⟩)), ?_⟩
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
        exact Or.inr (Fin.ext (by simp; omega))
    · exact Finset.mem_biUnion.mpr ⟨.short a, Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)), by simp [oneLongThetaInc]⟩
  unfold evalFullTNK
  rw [hUniv]
  have hPeel := evalSubTNK_peel_one (oneLongThetaInc m r) T .snk A hNotSnk
    ∅ (oneLongThetaInc m r .snk) (oneLongThetaInc m r .snk)
    (Finset.disjoint_empty_right _) hSnkSubA (Finset.Subset.refl _) Finset.subset_union_right
    (by simp) (Finset.disjoint_sdiff) emptyLegAssign
  rw [hPeel]
  have hSnkEq : oneLongThetaInc m r .snk =
      insert (.longWire (Fin.last m)) (Finset.univ.image .shortOut ∪ (Finset.univ \ Finset.univ).image .shortIn) := by
    simp [oneLongThetaInc]
  let eSnk : (Dom (.longWire (Fin.last m)) × GenShortOut Dom) ≃ LegAssign Dom (oneLongThetaInc m r .snk) :=
    { toFun := fun ⟨wm, q⟩ => mkSnkAssign wm q
      invFun := fun c => (c ⟨.longWire (Fin.last m), by simp [oneLongThetaInc]⟩,
                          fun a => c ⟨.shortOut a, by simp [oneLongThetaInc]⟩)
      left_inv := fun ⟨wm, q⟩ => Prod.ext rfl (funext fun a => rfl)
      right_inv := fun c => (mkSnkAssign_eta c).symm }
  rw [← Equiv.sum_comp eSnk, Fintype.sum_prod_type]
  have hTerm : ∀ (wm : Dom (.longWire (Fin.last m))) (q : GenShortOut Dom),
      T .snk (fun l => if h : l.val ∈ (∅ : Finset (OneLongLeg m r)) then emptyLegAssign ⟨l.val, h⟩
        else eSnk (wm, q) ⟨l.val, (Finset.mem_union.mp (Finset.subset_union_right l.2)).resolve_left h⟩) *
      evalSubTNK (oneLongThetaInc m r) T A (oneLongThetaInc m r .snk)
        (fun l => if h : l.val ∈ oneLongThetaInc m r .snk then eSnk (wm, q) ⟨l.val, h⟩
          else emptyLegAssign ⟨l.val, by exact absurd l.2 h⟩) =
      extractSnkVec T q wm *
        ∑ p : GenShortIn Dom, (∏ a : Fin r, extractShortMat T a (q a) (p a)) * prefixVec T (Fin.last m) p wm := by
    intro wm q
    refine congrArg₂ (· * ·) ?_ ?_
    · dsimp only [extractSnkVec, eSnk, Equiv.coe_fn_mk]
      apply congrArg (T .snk); funext l; simp
    · have hEv := eval_srcPrefix_eq T (Fin.last m) Finset.univ (castLeg hSnkEq (mkSnkAssign wm q))
      have hCong := evalSubTNK_congr_set (oneLongThetaInc m r) T (A₁ := A) (A₂ := A) rfl hSnkEq (mkSnkAssign wm q)
      have hArg : (fun l : ↥(oneLongThetaInc m r .snk) =>
          if h : l.val ∈ oneLongThetaInc m r .snk then eSnk (wm, q) ⟨l.val, h⟩
          else emptyLegAssign ⟨l.val, absurd l.2 h⟩) = mkSnkAssign wm q := by
        funext l; simp [eSnk, l.2]
      rw [hArg, hCong, hEv]
      unfold srcSlice
      let eP : GenShortIn Dom ≃ (∀ a : ↥(Finset.univ : Finset (Fin r)), Dom (.shortIn a.val)) :=
        { toFun := fun p a => p a.val
          invFun := fun pU a => pU ⟨a, Finset.mem_univ a⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eP]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine congrArg₂ (· * ·) ?_ ?_
      · let eU : Fin r ≃ ↥(Finset.univ : Finset (Fin r)) :=
          { toFun := fun a => ⟨a, Finset.mem_univ a⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eU]
        refine Finset.prod_congr rfl fun a _ => rfl
      · apply congrFun
        apply congrArg (prefixVec T (Fin.last m))
        funext a; simp [eP]
  trans (∑ wm : Dom (.longWire (Fin.last m)), ∑ q : GenShortOut Dom,
      extractSnkVec T q wm *
        ∑ p : GenShortIn Dom, (∏ a : Fin r, extractShortMat T a (q a) (p a)) * prefixVec T (Fin.last m) p wm)
  · exact Finset.sum_congr rfl fun wm _ => Finset.sum_congr rfl fun q _ => hTerm wm q
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans (∑ q : GenShortOut Dom, ∑ p : GenShortIn Dom,
      (∏ a : Fin r, extractShortMat T a (q a) (p a)) *
        dotProduct (extractSnkVec T q) (prefixVec T (Fin.last m) p))
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wm _ => by ring
  · exact Finset.sum_comm

/-! ### Compressed Network Construction `compressLongTN` -/

/-- Leg domains with long wires replaced by `W' : Fin (m + 1) → Type` and short wires preserved. -/
@[reducible] def compressedDom {m r : ℕ} (Dom : OneLongLeg m r → Type) (W' : Fin (m + 1) → Type) :
    OneLongLeg m r → Type
  | .longWire k => W' k
  | .shortIn a => Dom (.shortIn a)
  | .shortOut a => Dom (.shortOut a)

instance instFintypeCompressedDom {m r : ℕ} (Dom : OneLongLeg m r → Type) [∀ l, Fintype (Dom l)]
    (W' : Fin (m + 1) → Type) [∀ k, Fintype (W' k)] : ∀ l, Fintype (compressedDom Dom W' l)
  | .longWire k => inferInstanceAs (Fintype (W' k))
  | .shortIn a => inferInstanceAs (Fintype (Dom (.shortIn a)))
  | .shortOut a => inferInstanceAs (Fintype (Dom (.shortOut a)))

instance instDecEqCompressedDom {m r : ℕ} (Dom : OneLongLeg m r → Type) [∀ l, DecidableEq (Dom l)]
    (W' : Fin (m + 1) → Type) [∀ k, DecidableEq (W' k)] : ∀ l, DecidableEq (compressedDom Dom W' l)
  | .longWire k => inferInstanceAs (DecidableEq (W' k))
  | .shortIn a => inferInstanceAs (DecidableEq (Dom (.shortIn a)))
  | .shortOut a => inferInstanceAs (DecidableEq (Dom (.shortOut a)))

/-- Compress the long wires of `T` via `(I_k : Matrix (Dom_k) (W'_k) K, P_k : Matrix (W'_k) (Dom_k) K)`,
leaving all short wires and short-arm tensors untouched. -/
def compressLongTN {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {W' : Fin (m + 1) → Type} [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K)
    (P : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K) :
    ∀ e : OneLongSite m r, HNTensorK K (compressedDom Dom W') (oneLongThetaInc m r e)
  | .src => fun x =>
      let w0 : W' 0 := x ⟨.longWire 0, by simp [oneLongThetaInc]⟩
      let p : GenShortIn Dom := fun a => x ⟨.shortIn a, by simp [oneLongThetaInc]⟩
      (P 0 *ᵥ extractSrcVec T p) w0
  | .snk => fun x =>
      let wm : W' (Fin.last m) := x ⟨.longWire (Fin.last m), by simp [oneLongThetaInc]⟩
      let q : GenShortOut Dom := fun a => x ⟨.shortOut a, by simp [oneLongThetaInc]⟩
      (extractSnkVec T q ᵥ* I (Fin.last m)) wm
  | .long j => fun x =>
      let u : W' j.castSucc := x ⟨.longWire j.castSucc, by simp [oneLongThetaInc]⟩
      let v : W' j.succ := x ⟨.longWire j.succ, by simp [oneLongThetaInc]⟩
      (P j.succ * extractLongMat T j * I j.castSucc) v u
  | .short a => fun x =>
      extractShortMat T a
        (x ⟨.shortOut a, by simp [oneLongThetaInc]⟩)
        (x ⟨.shortIn a, by simp [oneLongThetaInc]⟩)

lemma extractLongMat_compress {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {W' : Fin (m + 1) → Type} [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K)
    (P : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K) (j : Fin m) :
    extractLongMat (compressLongTN T I P) j = P j.succ * extractLongMat T j * I j.castSucc := by
  ext v u
  have hne : (OneLongLeg.longWire j.succ : OneLongLeg m r) ≠ .longWire j.castSucc := fun h => by
    have hv := congrArg (fun l => match l with | .longWire t => t.val | _ => 0) h; simp at hv
  simp [extractLongMat, compressLongTN, mkLongEdgeAssign, hne]

lemma extractSrcVec_compress {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {W' : Fin (m + 1) → Type} [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K)
    (P : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K)
    (p : GenShortIn (compressedDom Dom W')) :
    extractSrcVec (compressLongTN T I P) p = P 0 *ᵥ extractSrcVec T p := by
  funext w0; rfl

lemma extractSnkVec_compress {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {W' : Fin (m + 1) → Type} [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K)
    (P : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K)
    (q : GenShortOut (compressedDom Dom W')) :
    extractSnkVec (compressLongTN T I P) q = extractSnkVec T q ᵥ* I (Fin.last m) := by
  funext wm; rfl

lemma extractShortMat_compress {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {W' : Fin (m + 1) → Type} [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K)
    (P : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K) (a : Fin r) :
    extractShortMat (compressLongTN T I P) a = extractShortMat T a := by
  ext y x
  simp [extractShortMat, compressLongTN, mkShortEdgeAssign]

end ContractionBridge

/-! ==========================================================================
## Part 2 — Conditional Long-Arm Compression (`17b-long-arm-compression.md`)
========================================================================== -/

section LongArmCompression

/-- Coordinate-free split projection preserving subspace `U` and linear readout `C`. -/
structure SplitPreserves {K E Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Y] [Module K Y] (U : Submodule K E) (C : E →ₗ[K] Y) where
  W : Submodule K E
  ι : W →ₗ[K] E
  π : E →ₗ[K] W
  π_comp_ι : π.comp ι = LinearMap.id
  fixes_U : ∀ u ∈ U, ι (π u) = u
  preserves_C : C.comp (ι.comp π) = C

/-- **Coordinate-Free Split-Rank Lemma (`exists_split_rank_le`):**
For any finite-dimensional space `E`, subspace `U ≤ E`, and linear map `C : E →ₗ[K] Y`,
there exists a split projection `S : SplitPreserves U C` of rank
`Module.finrank K S.W ≤ Module.finrank K U + Module.finrank K (LinearMap.range C)`. -/
theorem exists_split_rank_le {K E Y : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    (U : Submodule K E) (C : E →ₗ[K] Y) :
    ∃ S : SplitPreserves U C,
      Module.finrank K S.W ≤ Module.finrank K U + Module.finrank K (LinearMap.range C) := by
  let K0 : Submodule K E := LinearMap.ker C
  let UK : Submodule K K0 := (U ⊓ K0).comap K0.subtype
  obtain ⟨F', hF'⟩ := Submodule.exists_isCompl UK
  let F : Submodule K E := F'.map K0.subtype
  have hFLeK0 : F ≤ K0 := by
    intro x hx; rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hDisjUF : Disjoint U F := by
    rw [Submodule.disjoint_def]
    intro x hxU hxF
    rcases Submodule.mem_map.mp hxF with ⟨y, hyF', rfl⟩
    have hyUK : y ∈ UK := ⟨hxU, y.2⟩
    have hyBot : y ∈ UK ⊓ F' := ⟨hyUK, hyF'⟩
    rw [hF'.inf_eq_bot, Submodule.mem_bot] at hyBot
    exact congrArg Subtype.val hyBot
  have hSupUF : U ⊔ F = U ⊔ K0 := by
    apply le_antisymm
    · exact sup_le le_sup_left (le_trans hFLeK0 le_sup_right)
    · refine sup_le le_sup_left fun x hxK => ?_
      have hTop : (⟨x, hxK⟩ : K0) ∈ UK ⊔ F' := by rw [hF'.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hTop with ⟨a, haUK, b, hbF', hEq⟩
      have hxEq : x = a.1 + b.1 := congrArg Subtype.val hEq.symm
      rw [hxEq]
      exact Submodule.add_mem_sup haUK.1 (Submodule.mem_map.mpr ⟨b, hbF', rfl⟩)
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (U ⊔ K0)
  let W : Submodule K E := U ⊔ H
  have hComplWF : IsCompl W F := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxW hxF
      rcases Submodule.mem_sup.mp hxW with ⟨u, hu, h, hh, rfl⟩
      have hhIn : h ∈ (U ⊔ K0) ⊓ H := by
        refine ⟨?_, hh⟩
        have h1 : u + h ∈ U ⊔ K0 := Submodule.mem_sup_right (hFLeK0 hxF)
        have h2 : u ∈ U ⊔ K0 := Submodule.mem_sup_left hu
        simpa using (U ⊔ K0).sub_mem h1 h2
      rw [hH.inf_eq_bot, Submodule.mem_bot] at hhIn
      subst hhIn; rw [add_zero] at hxF ⊢
      exact Submodule.disjoint_def.mp hDisjUF u hu hxF
    · rw [codisjoint_iff]
      calc (U ⊔ H) ⊔ F = (U ⊔ F) ⊔ H := by ac_rfl
        _ = (U ⊔ K0) ⊔ H := by rw [hSupUF]
        _ = ⊤ := hH.sup_eq_top
  let ι : W →ₗ[K] E := W.subtype
  let π : E →ₗ[K] W := Submodule.projectionOnto W F hComplWF
  refine ⟨⟨W, ι, π, ?_, ?_, ?_⟩, ?_⟩
  · apply LinearMap.ext; intro w; exact Submodule.projectionOnto_apply_left hComplWF w
  · intro u hu
    have huW : u ∈ W := Submodule.mem_sup_left hu
    have hp : π u = ⟨u, huW⟩ := Submodule.projectionOnto_apply_left hComplWF ⟨u, huW⟩
    simp [ι, hp]
  · apply LinearMap.ext; intro x
    have hTop : x ∈ W ⊔ F := by rw [hComplWF.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hTop with ⟨w, hw, f, hf, rfl⟩
    have hp : π (w + f) = ⟨w, hw⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_left hComplWF ⟨w, hw⟩,
          Submodule.projectionOnto_apply_right hComplWF ⟨f, hf⟩, add_zero]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hp]
    simp only [ι, Submodule.coe_subtype, map_add]
    have hCf : C f = 0 := LinearMap.mem_ker.mp (hFLeK0 hf)
    rw [hCf, add_zero]
  · have hWH := Submodule.finrank_sup_add_finrank_inf_eq U H
    have hUKH := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ K0) H
    rw [hH.sup_eq_top, hH.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hUKH
    have hK0Le : Module.finrank K K0 ≤ Module.finrank K ↥(U ⊔ K0) :=
      Submodule.finrank_mono (le_sup_right : K0 ≤ U ⊔ K0)
    have hRN := LinearMap.finrank_range_add_finrank_ker C
    change Module.finrank K (LinearMap.range C) + Module.finrank K K0 = Module.finrank K E at hRN
    change Module.finrank K ↥(U ⊔ H) ≤ _
    omega

/-- Helper: finrank of the span of a finitely indexed family is at most the index cardinality. -/
private lemma finrank_span_range_le {K α E : Type*} [Field K] [Fintype α]
    [AddCommGroup E] [Module K E] [Module.Finite K E] (f : α → E) :
    Module.finrank K (Submodule.span K (Set.range f)) ≤ Fintype.card α := by
  let g : (α → K) →ₗ[K] E :=
    { toFun := fun c => ∑ a : α, c a • f a
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hSub : Submodule.span K (Set.range f) ≤ LinearMap.range g := by
    classical
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single a 1, ?_⟩
    dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  calc Module.finrank K (Submodule.span K (Set.range f))
      ≤ Module.finrank K (LinearMap.range g) := Submodule.finrank_mono hSub
    _ ≤ Module.finrank K (α → K) := LinearMap.finrank_range_le g
    _ = Fintype.card α := Module.finrank_fintype_fun_eq_card K

/-- Prefix post-composition identity (`prefix_postcompose`):
if `(I k * P k) *ᵥ prefixVec T k p = prefixVec T k p` at every cut `k`,
then `prefixVec (compressLongTN T I P) j p = P j *ᵥ prefixVec T j p` for every `j`. -/
lemma prefix_postcompose {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {W' : Fin (m + 1) → Type} [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K)
    (P : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K)
    (hFix : ∀ (k : Fin (m + 1)) (p : GenShortIn Dom),
      (I k * P k) *ᵥ prefixVec T k p = prefixVec T k p)
    (j : Fin (m + 1)) (p : GenShortIn Dom) :
    prefixVec (compressLongTN T I P) j p = P j *ᵥ prefixVec T j p := by
  suffices hInd : ∀ (n : ℕ) (hn : n < m + 1),
      prefixVec (compressLongTN T I P) ⟨n, hn⟩ p = P ⟨n, hn⟩ *ᵥ prefixVec T ⟨n, hn⟩ p by
    exact hInd j.val j.isLt
  intro n; induction n with
  | zero =>
    intro hn
    have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    rw [h0, prefixVec_zero, prefixVec_zero, extractSrcVec_compress]
  | succ n ih =>
    intro hn
    let k : Fin m := ⟨n, by omega⟩
    have hIH : prefixVec (compressLongTN T I P) k.castSucc p = P k.castSucc *ᵥ prefixVec T k.castSucc p :=
      ih (by omega)
    change prefixVec (compressLongTN T I P) k.succ p = P k.succ *ᵥ prefixVec T k.succ p
    rw [prefixVec_succ, extractLongMat_compress, hIH]
    calc (P k.succ * extractLongMat T k * I k.castSucc) *ᵥ (P k.castSucc *ᵥ prefixVec T k.castSucc p)
        = P k.succ *ᵥ (extractLongMat T k *ᵥ ((I k.castSucc * P k.castSucc) *ᵥ prefixVec T k.castSucc p)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = P k.succ *ᵥ (extractLongMat T k *ᵥ prefixVec T k.castSucc p) := by rw [hFix k.castSucc p]
      _ = P k.succ *ᵥ prefixVec T k.succ p := by rw [prefixVec_succ]

/-- Suffix pre-composition identity (`suffix_precompose`):
if `suffixVec T k q ᵥ* (I k * P k) = suffixVec T k q` at every cut `k`,
then `suffixVec (compressLongTN T I P) j q = suffixVec T j q ᵥ* I j` for every `j`. -/
lemma suffix_precompose {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {W' : Fin (m + 1) → Type} [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    (T : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K)
    (P : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K)
    (hFix : ∀ (k : Fin (m + 1)) (q : GenShortOut Dom),
      suffixVec T k q ᵥ* (I k * P k) = suffixVec T k q)
    (j : Fin (m + 1)) (q : GenShortOut Dom) :
    suffixVec (compressLongTN T I P) j q = suffixVec T j q ᵥ* I j := by
  suffices hInd : ∀ (d : ℕ) (j : Fin (m + 1)), j.val + d = m →
      suffixVec (compressLongTN T I P) j q = suffixVec T j q ᵥ* I j by
    exact hInd (m - j.val) j (by have := j.isLt; omega)
  intro d; induction d with
  | zero =>
    intro j hd
    have hjm : j = Fin.last m := Fin.ext (by simp; omega)
    rw [hjm, suffixVec_last, suffixVec_last, extractSnkVec_compress]
  | succ d ih =>
    intro j hd
    let k : Fin m := ⟨j.val, by omega⟩
    have hkCast : k.castSucc = j := Fin.ext rfl
    rw [← hkCast, suffixVec_castSucc, extractLongMat_compress, ih k.succ (by simp [k]; omega)]
    rw [← Matrix.vecMul_vecMul _ (P k.succ * extractLongMat T k),
        ← Matrix.vecMul_vecMul _ (P k.succ),
        Matrix.vecMul_vecMul _ (I k.succ) (P k.succ), hFix k.succ q, ← suffixVec_castSucc]

/-- Restricted interval intertwining (`restricted_interval_intertwines`):
if `I k.succ * (P k.succ * M k * I k.castSucc) = M k * I k.castSucc` at every step `k`
and `P j * I j = 1`, then for every `i ≤ j`:
`I j * longProd M' i j = longProd M i j * I i` and `longProd M' i j = P j * longProd M i j * I i`. -/
lemma restricted_interval_intertwines {K : Type} [Field K] {m : ℕ}
    {W W' : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    (M : ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K)
    (I : ∀ k : Fin (m + 1), Matrix (W k) (W' k) K)
    (P : ∀ k : Fin (m + 1), Matrix (W' k) (W k) K)
    (hPI : ∀ k, P k * I k = 1)
    (hStep : ∀ k : Fin m, I k.succ * (P k.succ * M k * I k.castSucc) = M k * I k.castSucc)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val) :
    let M' := fun k : Fin m => P k.succ * M k * I k.castSucc
    I j * longProd M' i j hij = longProd M i j hij * I i ∧
      longProd M' i j hij = P j * longProd M i j hij * I i := by
  intro M'
  have hInt : I j * longProd M' i j hij = longProd M i j hij * I i := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have hEq : j = i := Fin.ext (by omega)
      subst hEq; simp [longProd_self]
    | succ d ih =>
      have hjPos : 0 < j.val := by omega
      obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
        ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩
      have hik : i.val ≤ k.castSucc.val := by simp at hd ⊢; omega
      rw [longProd_succ M' i k hik, longProd_succ M i k hik, ← Matrix.mul_assoc, hStep k,
          Matrix.mul_assoc, ih k.castSucc hik (by simp at hd ⊢; omega), ← Matrix.mul_assoc]
  refine ⟨hInt, ?_⟩
  calc longProd M' i j hij = 1 * longProd M' i j hij := (Matrix.one_mul _).symm
    _ = (P j * I j) * longProd M' i j hij := by rw [hPI j]
    _ = P j * (I j * longProd M' i j hij) := Matrix.mul_assoc ..
    _ = P j * (longProd M i j hij * I i) := by rw [hInt]
    _ = P j * longProd M i j hij * I i := (Matrix.mul_assoc ..).symm

/-- Short-wire dimension cap `D` on `oneLongThetaInc m r`. -/
def ShortCap {m r : ℕ} (Dom : OneLongLeg m r → Type) [∀ l, Fintype (Dom l)] (D : ℕ) : Prop :=
  ∀ a : Fin r, Fintype.card (Dom (.shortIn a)) ≤ D ∧ Fintype.card (Dom (.shortOut a)) ≤ D

/-- Long-wire dimension cap `B` on `oneLongThetaInc m r`. -/
def LongCap {m r : ℕ} (Dom : OneLongLeg m r → Type) [∀ l, Fintype (Dom l)] (B : ℕ) : Prop :=
  ∀ k : Fin (m + 1), Fintype.card (Dom (.longWire k)) ≤ B

/-- Separating pair of tensor networks on `oneLongThetaInc m r` for `P : OneLongSeparateTheta m r`. -/
def SeparatesOneLong (K : Type) [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (Dom : OneLongLeg m r → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e)) : Prop :=
  (∀ A ∈ P.toPremSet,
    evalSubTNK (oneLongThetaInc m r) T₀ A (boundaryLegs (oneLongThetaInc m r) A) =
      evalSubTNK (oneLongThetaInc m r) T₁ A (boundaryLegs (oneLongThetaInc m r) A)) ∧
  evalFullTNK (oneLongThetaInc m r) T₀ ∅ ≠ evalFullTNK (oneLongThetaInc m r) T₁ ∅

/-- In any separating pair on `oneLongThetaInc m r`, every wire automatically has positive
cardinality `1 ≤ Fintype.card (Dom l)` (no zero-width padding is required). -/
lemma separating_longWire_pos {K : Type} [Field K] {m r : ℕ} {P : OneLongSeparateTheta m r}
    {Dom : OneLongLeg m r → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e)}
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (l : OneLongLeg m r) :
    1 ≤ Fintype.card (Dom l) := by
  by_contra h0
  have hCard0 : Fintype.card (Dom l) = 0 := by omega
  have hEmptyDom : IsEmpty (Dom l) := Fintype.card_eq_zero_iff.mp hCard0
  have hlMem : l ∈ (Finset.univ : Finset (OneLongSite m r)).biUnion (oneLongThetaInc m r) := by
    cases l with
    | shortIn a => exact Finset.mem_biUnion.mpr ⟨.src, Finset.mem_univ _, by simp [oneLongThetaInc]⟩
    | shortOut a => exact Finset.mem_biUnion.mpr ⟨.snk, Finset.mem_univ _, by simp [oneLongThetaInc]⟩
    | longWire k =>
      by_cases hk : k.val = 0
      · exact Finset.mem_biUnion.mpr ⟨.src, Finset.mem_univ _, by
          simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]; left; exact Fin.ext hk⟩
      · have hkm : k.val - 1 < m := by have := k.isLt; omega
        exact Finset.mem_biUnion.mpr ⟨.long ⟨k.val - 1, hkm⟩, Finset.mem_univ _, by
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          right; exact Fin.ext (by simp; omega)⟩
  have hEmptyAssign : IsEmpty (LegAssign Dom ((Finset.univ : Finset (OneLongSite m r)).biUnion (oneLongThetaInc m r) \ ∅)) :=
    ⟨fun w => hEmptyDom.false (w ⟨l, Finset.mem_sdiff.mpr ⟨hlMem, Finset.notMem_empty l⟩⟩)⟩
  apply hSep.2
  funext x
  unfold evalFullTNK evalSubTNK
  rw [@Fintype.sum_empty _ _ _ _ hEmptyAssign, @Fintype.sum_empty _ _ _ _ hEmptyAssign]

private lemma card_genShortIn_le {m r : ℕ} {Dom : OneLongLeg m r → Type} [∀ l, Fintype (Dom l)]
    {D : ℕ} (hS : ShortCap Dom D) : Fintype.card (GenShortIn Dom) ≤ D ^ r := by
  rw [Fintype.card_pi]
  calc (∏ a : Fin r, Fintype.card (Dom (.shortIn a)))
      ≤ ∏ _a : Fin r, D := Finset.prod_le_prod (fun a _ => (hS a).1)
    _ = D ^ r := by simp

private lemma card_genShortOut_le {m r : ℕ} {Dom : OneLongLeg m r → Type} [∀ l, Fintype (Dom l)]
    {D : ℕ} (hS : ShortCap Dom D) : Fintype.card (GenShortOut Dom) ≤ D ^ r := by
  rw [Fintype.card_pi]
  calc (∏ a : Fin r, Fintype.card (Dom (.shortOut a)))
      ≤ ∏ _a : Fin r, D := Finset.prod_le_prod (fun a _ => (hS a).2)
    _ = D ^ r := by simp

private lemma dotProduct_vecMul_eq_mulVec {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : α → K) (A : Matrix α β K) (u : β → K) :
    dotProduct (v ᵥ* A) u = dotProduct v (A *ᵥ u) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Helper: preserve all premises (except possibly interior intervals) and both full targets
under `compressLongTN` given prefix/suffix preservation. -/
private lemma compressLongTN_preserves_nonInterior {K : Type} [Field K] {m r : ℕ}
    {P : OneLongSeparateTheta m r} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {W' : Fin (m + 1) → Type} [∀ k, Fintype (W' k)] [∀ k, DecidableEq (W' k)]
    {T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e)}
    (I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K)
    (Proj : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K)
    (hPref0 : ∀ j p, prefixVec (compressLongTN T₀ I Proj) j p = Proj j *ᵥ prefixVec T₀ j p)
    (hPref1 : ∀ j p, prefixVec (compressLongTN T₁ I Proj) j p = Proj j *ᵥ prefixVec T₁ j p)
    (hSuff0 : ∀ j q, suffixVec (compressLongTN T₀ I Proj) j q = suffixVec T₀ j q ᵥ* I j)
    (hSuff1 : ∀ j q, suffixVec (compressLongTN T₁ I Proj) j q = suffixVec T₁ j q ᵥ* I j)
    (hFixLast0 : ∀ p, (I (Fin.last m) * Proj (Fin.last m)) *ᵥ prefixVec T₀ (Fin.last m) p =
      prefixVec T₀ (Fin.last m) p)
    (hFixLast1 : ∀ p, (I (Fin.last m) * Proj (Fin.last m)) *ᵥ prefixVec T₁ (Fin.last m) p =
      prefixVec T₁ (Fin.last m) p)
    (hPrem : ∀ A ∈ P.toPremSet,
      evalSubTNK (oneLongThetaInc m r) T₀ A (boundaryLegs (oneLongThetaInc m r) A) =
        evalSubTNK (oneLongThetaInc m r) T₁ A (boundaryLegs (oneLongThetaInc m r) A)) :
    (∀ a : Fin r, P.fixedShort a = true →
      evalSubTNK (oneLongThetaInc m r) (compressLongTN T₀ I Proj) {.short a} (boundaryLegs (oneLongThetaInc m r) {.short a}) =
        evalSubTNK (oneLongThetaInc m r) (compressLongTN T₁ I Proj) {.short a} (boundaryLegs (oneLongThetaInc m r) {.short a})) ∧
    (∀ pr ∈ P.srcPrems,
      evalSubTNK (oneLongThetaInc m r) (compressLongTN T₀ I Proj) (srcPrefixScope pr.1 pr.2)
          (boundaryLegs (oneLongThetaInc m r) (srcPrefixScope pr.1 pr.2)) =
        evalSubTNK (oneLongThetaInc m r) (compressLongTN T₁ I Proj) (srcPrefixScope pr.1 pr.2)
          (boundaryLegs (oneLongThetaInc m r) (srcPrefixScope pr.1 pr.2))) ∧
    (∀ pr ∈ P.snkPrems,
      evalSubTNK (oneLongThetaInc m r) (compressLongTN T₀ I Proj) (snkSuffixScope pr.1 pr.2)
          (boundaryLegs (oneLongThetaInc m r) (snkSuffixScope pr.1 pr.2)) =
        evalSubTNK (oneLongThetaInc m r) (compressLongTN T₁ I Proj) (snkSuffixScope pr.1 pr.2)
          (boundaryLegs (oneLongThetaInc m r) (snkSuffixScope pr.1 pr.2))) ∧
    evalFullTNK (oneLongThetaInc m r) (compressLongTN T₀ I Proj) ∅ emptyLegAssign =
      evalFullTNK (oneLongThetaInc m r) T₀ ∅ emptyLegAssign ∧
    evalFullTNK (oneLongThetaInc m r) (compressLongTN T₁ I Proj) ∅ emptyLegAssign =
      evalFullTNK (oneLongThetaInc m r) T₁ ∅ emptyLegAssign := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hMem : ({.short a} : Finset (OneLongSite m r)) ∈ P.toPremSet := by
      unfold OneLongSeparateTheta.toPremSet
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩)))
    have hEq := hPrem _ hMem
    have hBd := boundaryLegs_shortSingleton (m := m) a
    funext x
    rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
        eval_shortSingleton_eq, eval_shortSingleton_eq,
        extractShortMat_compress, extractShortMat_compress]
    let x' := castLeg hBd x
    let xOrig : LegAssign Dom {.shortIn a, .shortOut a} :=
      mkShortEdgeAssign a (x' ⟨.shortIn a, by simp⟩) (x' ⟨.shortOut a, by simp⟩)
    have hOrig := congrFun hEq (castLeg hBd.symm xOrig)
    rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
        castLeg_castLeg, castLeg_rfl, eval_shortSingleton_eq, eval_shortSingleton_eq] at hOrig
    have hIn : xOrig ⟨.shortIn a, by simp⟩ = x' ⟨.shortIn a, by simp⟩ := by simp [xOrig, mkShortEdgeAssign]
    have hOut : xOrig ⟨.shortOut a, by simp⟩ = x' ⟨.shortOut a, by simp⟩ := by simp [xOrig, mkShortEdgeAssign]
    rw [hIn, hOut] at hOrig
    exact hOrig
  · intro pr hpr
    have hMem : srcPrefixScope pr.1 pr.2 ∈ P.toPremSet := by
      unfold OneLongSeparateTheta.toPremSet
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pr, hpr, rfl⟩))
    have hEq := hPrem _ hMem
    have hBd := boundaryLegs_srcPrefix pr.1 pr.2
    funext x
    rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
        eval_srcPrefix_eq, eval_srcPrefix_eq]
    let x' := castLeg hBd x
    let bdO : ∀ a : ↥pr.2, Dom (.shortOut a.val) := fun a => x' ⟨.shortOut a.val, by simp [a.2]⟩
    let bdI : ∀ a : ↥(Finset.univ \ pr.2), Dom (.shortIn a.val) :=
      fun a => x' ⟨.shortIn a.val, by simp [Finset.mem_sdiff.mp a.2]⟩
    have hSliceEq : srcSlice T₀ pr.1 pr.2 bdO bdI = srcSlice T₁ pr.1 pr.2 bdO bdI := by
      funext w
      let xOrig : LegAssign Dom (insert (.longWire pr.1) (pr.2.image .shortOut ∪ (Finset.univ \ pr.2).image .shortIn)) :=
        fun l =>
          match hlv : l.val with
          | .longWire k =>
            have hk : k = pr.1 := by
              have hm := l.2; rw [hlv] at hm
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, OneLongLeg.longWire.injEq] at hm
              rcases hm with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
              · exact h
              · cases h
              · cases h
            cast (congrArg (fun t => Dom (.longWire t)) hk.symm) w
          | .shortOut a => x' ⟨.shortOut a, hlv ▸ l.2⟩
          | .shortIn a => x' ⟨.shortIn a, hlv ▸ l.2⟩
      have hOrig := congrFun hEq (castLeg hBd.symm xOrig)
      rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
          castLeg_castLeg, castLeg_rfl, eval_srcPrefix_eq, eval_srcPrefix_eq] at hOrig
      simpa [xOrig, bdO, bdI] using hOrig
    have hS0 : srcSlice (compressLongTN T₀ I Proj) pr.1 pr.2 bdO bdI =
        Proj pr.1 *ᵥ srcSlice T₀ pr.1 pr.2 bdO bdI := by
      funext v; unfold srcSlice
      simp_rw [extractShortMat_compress, hPref0]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun pU _ => by ring
    have hS1 : srcSlice (compressLongTN T₁ I Proj) pr.1 pr.2 bdO bdI =
        Proj pr.1 *ᵥ srcSlice T₁ pr.1 pr.2 bdO bdI := by
      funext v; unfold srcSlice
      simp_rw [extractShortMat_compress, hPref1]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun pU _ => by ring
    change srcSlice (compressLongTN T₀ I Proj) pr.1 pr.2 bdO bdI (x' ⟨.longWire pr.1, by simp⟩) =
      srcSlice (compressLongTN T₁ I Proj) pr.1 pr.2 bdO bdI (x' ⟨.longWire pr.1, by simp⟩)
    rw [hS0, hS1, hSliceEq]
  · intro pr hpr
    have hMem : snkSuffixScope pr.1 pr.2 ∈ P.toPremSet := by
      unfold OneLongSeparateTheta.toPremSet
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pr, hpr, rfl⟩)
    have hEq := hPrem _ hMem
    have hBd := boundaryLegs_snkSuffix pr.1 pr.2
    funext x
    rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
        eval_snkSuffix_eq, eval_snkSuffix_eq]
    let x' := castLeg hBd x
    let bdI : ∀ a : ↥pr.2, Dom (.shortIn a.val) := fun a => x' ⟨.shortIn a.val, by simp [a.2]⟩
    let bdO : ∀ a : ↥(Finset.univ \ pr.2), Dom (.shortOut a.val) :=
      fun a => x' ⟨.shortOut a.val, by simp [Finset.mem_sdiff.mp a.2]⟩
    have hSliceEq : snkSlice T₀ pr.1 pr.2 bdI bdO = snkSlice T₁ pr.1 pr.2 bdI bdO := by
      funext w
      let xOrig : LegAssign Dom (insert (.longWire pr.1) (pr.2.image .shortIn ∪ (Finset.univ \ pr.2).image .shortOut)) :=
        fun l =>
          match hlv : l.val with
          | .longWire k =>
            have hk : k = pr.1 := by
              have hm := l.2; rw [hlv] at hm
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, OneLongLeg.longWire.injEq] at hm
              rcases hm with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
              · exact h
              · cases h
              · cases h
            cast (congrArg (fun t => Dom (.longWire t)) hk.symm) w
          | .shortIn a => x' ⟨.shortIn a, hlv ▸ l.2⟩
          | .shortOut a => x' ⟨.shortOut a, hlv ▸ l.2⟩
      have hOrig := congrFun hEq (castLeg hBd.symm xOrig)
      rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
          castLeg_castLeg, castLeg_rfl, eval_snkSuffix_eq, eval_snkSuffix_eq] at hOrig
      simpa [xOrig, bdI, bdO] using hOrig
    have hS0 : snkSlice (compressLongTN T₀ I Proj) pr.1 pr.2 bdI bdO =
        snkSlice T₀ pr.1 pr.2 bdI bdO ᵥ* I pr.1 := by
      funext v; unfold snkSlice
      simp_rw [extractShortMat_compress, hSuff0]
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun qU _ => by ring
    have hS1 : snkSlice (compressLongTN T₁ I Proj) pr.1 pr.2 bdI bdO =
        snkSlice T₁ pr.1 pr.2 bdI bdO ᵥ* I pr.1 := by
      funext v; unfold snkSlice
      simp_rw [extractShortMat_compress, hSuff1]
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun qU _ => by ring
    change snkSlice (compressLongTN T₀ I Proj) pr.1 pr.2 bdI bdO (x' ⟨.longWire pr.1, by simp⟩) =
      snkSlice (compressLongTN T₁ I Proj) pr.1 pr.2 bdI bdO (x' ⟨.longWire pr.1, by simp⟩)
    rw [hS0, hS1, hSliceEq]
  · rw [eval_fullTN_eq, eval_fullTN_eq]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp_rw [extractShortMat_compress, extractSnkVec_compress, hPref0]
    rw [dotProduct_vecMul_eq_mulVec, Matrix.mulVec_mulVec, hFixLast0 p]
  · rw [eval_fullTN_eq, eval_fullTN_eq]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp_rw [extractShortMat_compress, extractSnkVec_compress, hPref1]
    rw [dotProduct_vecMul_eq_mulVec, Matrix.mulVec_mulVec, hFixLast1 p]

/-- **HEADLINE THEOREM 1A (`noInterior_longArm_compress_gen`):**
Over ANY field `K`, for any separate-hub `P : OneLongSeparateTheta m r` with NO interior
long-arm observations (`P.intervals = ∅`), every separating pair `(Dom, T₀, T₁)` with short-wire
cap `D` compresses to an equivalent separating pair `(Dom', T'₀, T'₁)` with the exact same short
wires (`ShortCap Dom' D`), long wires bounded by `4 * D ^ r` (independent of `m`!), and
identical world-0 and world-1 full scalar contractions! -/
theorem noInterior_longArm_compress_gen {K : Type} [Field K] {m r D : ℕ}
    (P : OneLongSeparateTheta m r) (hNoInt : P.intervals = ∅)
    (Dom : OneLongLeg m r → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom D) :
    ∃ (W' : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W' k)) (_ : ∀ k, DecidableEq (W' k))
      (T'₀ T'₁ : ∀ e : OneLongSite m r, HNTensorK K (compressedDom Dom W') (oneLongThetaInc m r e)),
      ShortCap (compressedDom Dom W') D ∧
      LongCap (compressedDom Dom W') (4 * D ^ r) ∧
      SeparatesOneLong K P (compressedDom Dom W') T'₀ T'₁ ∧
      evalFullTNK (oneLongThetaInc m r) T'₀ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m r) T₀ ∅ emptyLegAssign ∧
      evalFullTNK (oneLongThetaInc m r) T'₁ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m r) T₁ ∅ emptyLegAssign := by
  classical
  -- At each cut `k`, build the prefix span `U k` and suffix readout `C k`.
  let U : ∀ k : Fin (m + 1), Submodule K (Dom (.longWire k) → K) := fun k =>
    Submodule.span K (Set.range (fun sp : Bool × GenShortIn Dom =>
      if sp.1 then prefixVec T₁ k sp.2 else prefixVec T₀ k sp.2))
  let C : ∀ k : Fin (m + 1), (Dom (.longWire k) → K) →ₗ[K] (Bool × GenShortOut Dom → K) := fun k =>
    { toFun := fun v sq => dotProduct (if sq.1 then suffixVec T₁ k sq.2 else suffixVec T₀ k sq.2) v
      map_add' := fun v₁ v₂ => funext fun sq => dotProduct_add _ v₁ v₂
      map_smul' := fun c v => funext fun sq => by simp [dotProduct_smul] }
  have hSplit : ∀ k : Fin (m + 1),
      ∃ S : SplitPreserves (U k) (C k),
        Module.finrank K S.W ≤ 4 * D ^ r := fun k => by
    rcases exists_split_rank_le (U k) (C k) with ⟨S, hRank⟩
    have hU : Module.finrank K (U k) ≤ 2 * D ^ r := by
      calc Module.finrank K (U k)
          ≤ Fintype.card (Bool × GenShortIn Dom) := finrank_span_range_le _
        _ = 2 * Fintype.card (GenShortIn Dom) := by rw [Fintype.card_prod, Fintype.card_bool]
        _ ≤ 2 * D ^ r := Nat.mul_le_mul_left 2 (card_genShortIn_le hShort)
    have hC : Module.finrank K (LinearMap.range (C k)) ≤ 2 * D ^ r := by
      calc Module.finrank K (LinearMap.range (C k))
          ≤ Module.finrank K (Bool × GenShortOut Dom → K) := Submodule.finrank_le _
        _ = Fintype.card (Bool × GenShortOut Dom) := Module.finrank_fintype_fun_eq_card K
        _ = 2 * Fintype.card (GenShortOut Dom) := by rw [Fintype.card_prod, Fintype.card_bool]
        _ ≤ 2 * D ^ r := Nat.mul_le_mul_left 2 (card_genShortOut_le hShort)
    exact ⟨S, by omega⟩
  let S : ∀ k : Fin (m + 1), SplitPreserves (U k) (C k) := fun k => (hSplit k).choose
  have hRankLe : ∀ k, Module.finrank K (S k).W ≤ 4 * D ^ r := fun k => (hSplit k).choose_spec
  let W' : Fin (m + 1) → Type := fun k => Fin (Module.finrank K (S k).W)
  let e : ∀ k : Fin (m + 1), (S k).W ≃ₗ[K] (W' k → K) := fun k => (Module.finBasis K (S k).W).equivFun
  let I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K := fun k =>
    Matrix.toLin'.symm ((S k).ι.comp (e k).symm.toLinearMap)
  let Proj : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K := fun k =>
    Matrix.toLin'.symm ((e k).toLinearMap.comp (S k).π)
  have hIP : ∀ k (v : Dom (.longWire k) → K), (I k * Proj k) *ᵥ v = (S k).ι ((S k).π v) := by
    intro k v
    rw [← Matrix.toLin'_apply, Matrix.toLin'_mul]
    simp only [I, Proj, LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
    change (S k).ι ((e k).symm ((e k) ((S k).π v))) = _
    rw [(e k).symm_apply_apply]
  have hFixPref0 : ∀ k p, (I k * Proj k) *ᵥ prefixVec T₀ k p = prefixVec T₀ k p := by
    intro k p; rw [hIP]
    exact (S k).fixes_U _ (Submodule.subset_span ⟨(false, p), rfl⟩)
  have hFixPref1 : ∀ k p, (I k * Proj k) *ᵥ prefixVec T₁ k p = prefixVec T₁ k p := by
    intro k p; rw [hIP]
    exact (S k).fixes_U _ (Submodule.subset_span ⟨(true, p), rfl⟩)
  have hFixSuff0 : ∀ k q, suffixVec T₀ k q ᵥ* (I k * Proj k) = suffixVec T₀ k q := by
    intro k q; funext x
    have hDot : ∀ v, dotProduct (suffixVec T₀ k q) ((I k * Proj k) *ᵥ v) = dotProduct (suffixVec T₀ k q) v := by
      intro v; rw [hIP]
      have hC := congrFun (congrArg (fun f => f v) (S k).preserves_C) (false, q)
      simpa [C] using hC
    have hSingle := hDot (Pi.single x (1 : K))
    rw [← dotProduct_vecMul_eq_mulVec] at hSingle
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hSingle
    exact hSingle
  have hFixSuff1 : ∀ k q, suffixVec T₁ k q ᵥ* (I k * Proj k) = suffixVec T₁ k q := by
    intro k q; funext x
    have hDot : ∀ v, dotProduct (suffixVec T₁ k q) ((I k * Proj k) *ᵥ v) = dotProduct (suffixVec T₁ k q) v := by
      intro v; rw [hIP]
      have hC := congrFun (congrArg (fun f => f v) (S k).preserves_C) (true, q)
      simpa [C] using hC
    have hSingle := hDot (Pi.single x (1 : K))
    rw [← dotProduct_vecMul_eq_mulVec] at hSingle
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hSingle
    exact hSingle
  let T'₀ := compressLongTN T₀ I Proj
  let T'₁ := compressLongTN T₁ I Proj
  have hPres := compressLongTN_preserves_nonInterior (P := P) I Proj
    (prefix_postcompose T₀ I Proj hFixPref0)
    (prefix_postcompose T₁ I Proj hFixPref1)
    (suffix_precompose T₀ I Proj hFixSuff0)
    (suffix_precompose T₁ I Proj hFixSuff1)
    (hFixPref0 (Fin.last m)) (hFixPref1 (Fin.last m)) hSep.1
  refine ⟨W', inferInstance, inferInstance, T'₀, T'₁, hShort, ?_, ⟨?_, ?_⟩, hPres.2.2.2.1, hPres.2.2.2.2⟩
  · intro k; change Fintype.card (Fin (Module.finrank K (S k).W)) ≤ 4 * D ^ r
    rw [Fintype.card_fin]; exact hRankLe k
  · intro A hA
    unfold OneLongSeparateTheta.toPremSet at hA
    rcases Finset.mem_union.mp hA with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rw [hNoInt] at h1; simp at h1
        · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
          exact hPres.1 a (Finset.mem_filter.mp ha).2
      · rcases Finset.mem_image.mp h3 with ⟨pr, hpr, rfl⟩
        exact hPres.2.1 pr hpr
    · rcases Finset.mem_image.mp h4 with ⟨pr, hpr, rfl⟩
      exact hPres.2.2.1 pr hpr
  · intro hEq
    apply hSep.2
    funext x
    have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
    subst hx
    rw [← hPres.2.2.2.1, ← hPres.2.2.2.2]
    exact congrFun hEq emptyLegAssign

/-- **HEADLINE THEOREM 1B (`noInterior_longArm_compress`):**
On separate-hub `Θ(m + 1, 2, 2)` (`oneLongThetaInc m 2`) over ANY field `K`, if there are no
interior long-arm observations (`P.intervals = ∅`), every separating pair with short-wire cap `D`
compresses to long-wire width `≤ 4 * D ^ 2`, independent of `m`! -/
theorem noInterior_longArm_compress {K : Type} [Field K] {m D : ℕ}
    (P : OneLongSeparateTheta m 2) (hNoInt : P.intervals = ∅)
    (Dom : OneLongLeg m 2 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m 2, HNTensorK K Dom (oneLongThetaInc m 2 e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom D) :
    ∃ (W' : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W' k)) (_ : ∀ k, DecidableEq (W' k))
      (T'₀ T'₁ : ∀ e : OneLongSite m 2, HNTensorK K (compressedDom Dom W') (oneLongThetaInc m 2 e)),
      ShortCap (compressedDom Dom W') D ∧
      LongCap (compressedDom Dom W') (4 * D ^ 2) ∧
      SeparatesOneLong K P (compressedDom Dom W') T'₀ T'₁ ∧
      evalFullTNK (oneLongThetaInc m 2) T'₀ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m 2) T₀ ∅ emptyLegAssign ∧
      evalFullTNK (oneLongThetaInc m 2) T'₁ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m 2) T₁ ∅ emptyLegAssign :=
  noInterior_longArm_compress_gen P hNoInt Dom T₀ T₁ hSep hShort

/-- `TwinLE` corollary of `noInterior_longArm_compress`: for `1 ≤ D`, total width is `≤ 4 * D ^ 2`. -/
theorem noInterior_shortCap_twinLE {K : Type} [Field K] {m D : ℕ}
    (P : OneLongSeparateTheta m 2) (hNoInt : P.intervals = ∅)
    (Dom : OneLongLeg m 2 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m 2, HNTensorK K Dom (oneLongThetaInc m 2 e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom D) :
    TwinLE K (oneLongThetaInc m 2) P.toPremSet (max D (4 * D ^ 2)) := by
  rcases noInterior_longArm_compress P hNoInt Dom T₀ T₁ hSep hShort with
    ⟨W', _, _, T'₀, T'₁, hS', hL', hSep', _, _⟩
  refine ⟨compressedDom Dom W', inferInstance, inferInstance, ?_, T'₀, T'₁, hSep'.1, hSep'.2⟩
  intro l
  cases l with
  | longWire k => exact le_trans (hL' k) (le_max_right _ _)
  | shortIn a => exact le_trans (hS' a).1 (le_max_left _ _)
  | shortOut a => exact le_trans (hS' a).2 (le_max_left _ _)

/-- Inductively defined reachable subspaces `W_0 = span(U_{0,0}, U_{1,0})`,
`W_{k+1} = M_{0,k}(W_k) ⊔ M_{1,k}(W_k)` along the long arm. -/
private def reachableSubspace {K : Type} [Field K] {m r : ℕ} {Dom : OneLongLeg m r → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e)) :
    ∀ (n : ℕ) (hn : n < m + 1), Submodule K (Dom (.longWire ⟨n, hn⟩) → K)
  | 0, _ =>
    Submodule.span K (Set.range (fun sp : Bool × GenShortIn Dom =>
      if sp.1 then extractSrcVec T₁ sp.2 else extractSrcVec T₀ sp.2))
  | n + 1, hn =>
    let k : Fin m := ⟨n, by omega⟩
    let prev := reachableSubspace T₀ T₁ n (by omega)
    let f0 : (Dom (.longWire ⟨n, by omega⟩) → K) →ₗ[K] (Dom (.longWire ⟨n + 1, hn⟩) → K) :=
      Matrix.toLin' (extractLongMat T₀ k)
    let f1 : (Dom (.longWire ⟨n, by omega⟩) → K) →ₗ[K] (Dom (.longWire ⟨n + 1, hn⟩) → K) :=
      Matrix.toLin' (extractLongMat T₁ k)
    prev.map f0 ⊔ prev.map f1

private lemma reachableSubspace_finrank_le {K : Type} [Field K] {m r : ℕ}
    {Dom : OneLongLeg m r → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (n : ℕ) (hn : n < m + 1) :
    Module.finrank K (reachableSubspace T₀ T₁ n hn) ≤ 2 ^ (n + 1) * Fintype.card (GenShortIn Dom) := by
  induction n with
  | zero =>
    dsimp only [reachableSubspace]
    calc Module.finrank K (Submodule.span K (Set.range (fun sp : Bool × GenShortIn Dom =>
            if sp.1 then extractSrcVec T₁ sp.2 else extractSrcVec T₀ sp.2)))
        ≤ Fintype.card (Bool × GenShortIn Dom) := finrank_span_range_le _
      _ = 2 ^ 1 * Fintype.card (GenShortIn Dom) := by rw [Fintype.card_prod, Fintype.card_bool]; ring
  | succ n ih =>
    dsimp only [reachableSubspace]
    set k : Fin m := ⟨n, by omega⟩
    set prev := reachableSubspace T₀ T₁ n (by omega)
    set f0 := Matrix.toLin' (extractLongMat T₀ k)
    set f1 := Matrix.toLin' (extractLongMat T₁ k)
    have hSup := Submodule.finrank_sup_add_finrank_inf_eq (prev.map f0) (prev.map f1)
    have hMap0 : Module.finrank K (prev.map f0) ≤ Module.finrank K prev := by
      have hEq : prev.map f0 = LinearMap.range (f0.comp prev.subtype) := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
          Submodule.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩⟩
      rw [hEq]; exact LinearMap.finrank_range_le (f0.comp prev.subtype)
    have hMap1 : Module.finrank K (prev.map f1) ≤ Module.finrank K prev := by
      have hEq : prev.map f1 = LinearMap.range (f1.comp prev.subtype) := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
          Submodule.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩⟩
      rw [hEq]; exact LinearMap.finrank_range_le (f1.comp prev.subtype)
    have hIH := ih (by omega)
    change Module.finrank K ↥(prev.map f0 ⊔ prev.map f1) ≤ 2 ^ (n + 1 + 1) * Fintype.card (GenShortIn Dom)
    calc Module.finrank K ↥(prev.map f0 ⊔ prev.map f1)
        ≤ Module.finrank K (prev.map f0) + Module.finrank K (prev.map f1) := by omega
      _ ≤ Module.finrank K prev + Module.finrank K prev := Nat.add_le_add hMap0 hMap1
      _ ≤ 2 ^ (n + 1) * Fintype.card (GenShortIn Dom) + 2 ^ (n + 1) * Fintype.card (GenShortIn Dom) :=
            Nat.add_le_add hIH hIH
      _ = 2 ^ (n + 1 + 1) * Fintype.card (GenShortIn Dom) := by ring

private lemma prefixVec_mem_reachable {K : Type} [Field K] {m r : ℕ}
    {Dom : OneLongLeg m r → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (n : ℕ) (hn : n < m + 1) (p : GenShortIn Dom) :
    prefixVec T₀ ⟨n, hn⟩ p ∈ reachableSubspace T₀ T₁ n hn ∧
      prefixVec T₁ ⟨n, hn⟩ p ∈ reachableSubspace T₀ T₁ n hn := by
  induction n with
  | zero =>
    dsimp only [reachableSubspace]
    change prefixVec T₀ 0 p ∈ _ ∧ prefixVec T₁ 0 p ∈ _
    rw [prefixVec_zero, prefixVec_zero]
    exact ⟨Submodule.subset_span ⟨(false, p), rfl⟩, Submodule.subset_span ⟨(true, p), rfl⟩⟩
  | succ n ih =>
    rcases ih (by omega) with ⟨h0, h1⟩
    let k : Fin m := ⟨n, by omega⟩
    dsimp only [reachableSubspace]
    change prefixVec T₀ k.succ p ∈ _ ∧ prefixVec T₁ k.succ p ∈ _
    rw [prefixVec_succ, prefixVec_succ]
    exact ⟨Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨prefixVec T₀ k.castSucc p, h0, rfl⟩),
           Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨prefixVec T₁ k.castSucc p, h1, rfl⟩)⟩

/-- **HEADLINE THEOREM 2A (`withInterior_longArm_compress_gen`):**
Over ANY field `K`, for ANY separate-hub `P : OneLongSeparateTheta m r` (allowing ARBITRARY
interior long-arm interval premises `P.intervals`!), every separating pair `(Dom, T₀, T₁)` with
short-wire cap `D` compresses to an equivalent separating pair `(Dom', T'₀, T'₁)` with the exact
same short wires (`ShortCap Dom' D`), long wires bounded by `2 ^ (m + 1) * D ^ r`, and identical
world-0 and world-1 full scalar contractions! -/
theorem withInterior_longArm_compress_gen {K : Type} [Field K] {m r D : ℕ}
    (P : OneLongSeparateTheta m r)
    (Dom : OneLongLeg m r → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom D) :
    ∃ (W' : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W' k)) (_ : ∀ k, DecidableEq (W' k))
      (T'₀ T'₁ : ∀ e : OneLongSite m r, HNTensorK K (compressedDom Dom W') (oneLongThetaInc m r e)),
      ShortCap (compressedDom Dom W') D ∧
      LongCap (compressedDom Dom W') (2 ^ (m + 1) * D ^ r) ∧
      SeparatesOneLong K P (compressedDom Dom W') T'₀ T'₁ ∧
      evalFullTNK (oneLongThetaInc m r) T'₀ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m r) T₀ ∅ emptyLegAssign ∧
      evalFullTNK (oneLongThetaInc m r) T'₁ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m r) T₁ ∅ emptyLegAssign := by
  classical
  let W : ∀ k : Fin (m + 1), Submodule K (Dom (.longWire k) → K) :=
    fun k => reachableSubspace T₀ T₁ k.val k.isLt
  have hCompl : ∀ k : Fin (m + 1), ∃ Q : Submodule K (Dom (.longWire k) → K), IsCompl (W k) Q :=
    fun k => Submodule.exists_isCompl (W k)
  let Q : ∀ k : Fin (m + 1), Submodule K (Dom (.longWire k) → K) := fun k => (hCompl k).choose
  have hWQ : ∀ k, IsCompl (W k) (Q k) := fun k => (hCompl k).choose_spec
  let W' : Fin (m + 1) → Type := fun k => Fin (Module.finrank K (W k))
  let e : ∀ k : Fin (m + 1), W k ≃ₗ[K] (W' k → K) := fun k => (Module.finBasis K (W k)).equivFun
  let ι : ∀ k : Fin (m + 1), W k →ₗ[K] (Dom (.longWire k) → K) := fun k => (W k).subtype
  let π : ∀ k : Fin (m + 1), (Dom (.longWire k) → K) →ₗ[K] W k := fun k => Submodule.projectionOnto (W k) (Q k) (hWQ k)
  let I : ∀ k : Fin (m + 1), Matrix (Dom (.longWire k)) (W' k) K := fun k =>
    Matrix.toLin'.symm ((ι k).comp (e k).symm.toLinearMap)
  let Proj : ∀ k : Fin (m + 1), Matrix (W' k) (Dom (.longWire k)) K := fun k =>
    Matrix.toLin'.symm ((e k).toLinearMap.comp (π k))
  have hPI : ∀ k, Proj k * I k = 1 := by
    intro k; apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext; intro x
    simp only [I, Proj, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
    change (e k) ((π k) ((ι k) ((e k).symm x))) = x
    have hp : (π k) ((ι k) ((e k).symm x)) = (e k).symm x :=
      Submodule.projectionOnto_apply_left (hWQ k) ((e k).symm x)
    rw [hp, (e k).apply_symm_apply]
  have hIP : ∀ k (v : Dom (.longWire k) → K), (I k * Proj k) *ᵥ v = (ι k) ((π k) v) := by
    intro k v
    rw [← Matrix.toLin'_apply, Matrix.toLin'_mul]
    simp only [I, Proj, LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
    change (ι k) ((e k).symm ((e k) ((π k) v))) = _
    rw [(e k).symm_apply_apply]
  have hFixesW : ∀ k (v : Dom (.longWire k) → K), v ∈ W k → (I k * Proj k) *ᵥ v = v := by
    intro k v hv
    rw [hIP]
    have hp : π k v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left (hWQ k) ⟨v, hv⟩
    simp [ι, hp]
  have hImI : ∀ k (x : W' k → K), I k *ᵥ x ∈ W k := by
    intro k x
    rw [← Matrix.toLin'_apply]
    simp only [I, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
    exact ((e k).symm x).2
  have hStep0 : ∀ k : Fin m,
      I k.succ * (Proj k.succ * extractLongMat T₀ k * I k.castSucc) =
        extractLongMat T₀ k * I k.castSucc := by
    intro k; apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have hMem : extractLongMat T₀ k *ᵥ (I k.castSucc *ᵥ x) ∈ W k.succ :=
      Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨I k.castSucc *ᵥ x, hImI k.castSucc x, rfl⟩)
    calc (I k.succ * (Proj k.succ * extractLongMat T₀ k * I k.castSucc)) *ᵥ x
        = (I k.succ * Proj k.succ) *ᵥ (extractLongMat T₀ k *ᵥ (I k.castSucc *ᵥ x)) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = extractLongMat T₀ k *ᵥ (I k.castSucc *ᵥ x) := hFixesW k.succ _ hMem
      _ = (extractLongMat T₀ k * I k.castSucc) *ᵥ x := Matrix.mulVec_mulVec ..
  have hStep1 : ∀ k : Fin m,
      I k.succ * (Proj k.succ * extractLongMat T₁ k * I k.castSucc) =
        extractLongMat T₁ k * I k.castSucc := by
    intro k; apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have hMem : extractLongMat T₁ k *ᵥ (I k.castSucc *ᵥ x) ∈ W k.succ :=
      Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨I k.castSucc *ᵥ x, hImI k.castSucc x, rfl⟩)
    calc (I k.succ * (Proj k.succ * extractLongMat T₁ k * I k.castSucc)) *ᵥ x
        = (I k.succ * Proj k.succ) *ᵥ (extractLongMat T₁ k *ᵥ (I k.castSucc *ᵥ x)) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = extractLongMat T₁ k *ᵥ (I k.castSucc *ᵥ x) := hFixesW k.succ _ hMem
      _ = (extractLongMat T₁ k * I k.castSucc) *ᵥ x := Matrix.mulVec_mulVec ..
  have hFixPref0 : ∀ k p, (I k * Proj k) *ᵥ prefixVec T₀ k p = prefixVec T₀ k p :=
    fun k p => hFixesW k _ (prefixVec_mem_reachable T₀ T₁ k.val k.isLt p).1
  have hFixPref1 : ∀ k p, (I k * Proj k) *ᵥ prefixVec T₁ k p = prefixVec T₁ k p :=
    fun k p => hFixesW k _ (prefixVec_mem_reachable T₀ T₁ k.val k.isLt p).2
  let T'₀ := compressLongTN T₀ I Proj
  let T'₁ := compressLongTN T₁ I Proj
  have hSuff0 : ∀ j q, suffixVec T'₀ j q = suffixVec T₀ j q ᵥ* I j := by
    intro j q
    unfold suffixVec
    rw [extractSnkVec_compress]
    have hM : extractLongMat T'₀ = fun k => Proj k.succ * extractLongMat T₀ k * I k.castSucc :=
      funext (extractLongMat_compress T₀ I Proj)
    have hInt := (restricted_interval_intertwines (W := fun t => Dom (.longWire t)) (W' := W')
      (extractLongMat T₀) I Proj hPI hStep0 j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt)).1
    rw [hM, Matrix.vecMul_vecMul, hInt, ← Matrix.vecMul_vecMul]
  have hSuff1 : ∀ j q, suffixVec T'₁ j q = suffixVec T₁ j q ᵥ* I j := by
    intro j q
    unfold suffixVec
    rw [extractSnkVec_compress]
    have hM : extractLongMat T'₁ = fun k => Proj k.succ * extractLongMat T₁ k * I k.castSucc :=
      funext (extractLongMat_compress T₁ I Proj)
    have hInt := (restricted_interval_intertwines (W := fun t => Dom (.longWire t)) (W' := W')
      (extractLongMat T₁) I Proj hPI hStep1 j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt)).1
    rw [hM, Matrix.vecMul_vecMul, hInt, ← Matrix.vecMul_vecMul]
  have hPres := compressLongTN_preserves_nonInterior (P := P) I Proj
    (prefix_postcompose T₀ I Proj hFixPref0)
    (prefix_postcompose T₁ I Proj hFixPref1)
    hSuff0 hSuff1
    (hFixPref0 (Fin.last m)) (hFixPref1 (Fin.last m)) hSep.1
  refine ⟨W', inferInstance, inferInstance, T'₀, T'₁, hShort, ?_, ⟨?_, ?_⟩, hPres.2.2.2.1, hPres.2.2.2.2⟩
  · intro k
    change Fintype.card (Fin (Module.finrank K (W k))) ≤ 2 ^ (m + 1) * D ^ r
    rw [Fintype.card_fin]
    calc Module.finrank K (W k)
        ≤ 2 ^ (k.val + 1) * Fintype.card (GenShortIn Dom) := reachableSubspace_finrank_le T₀ T₁ k.val k.isLt
      _ ≤ 2 ^ (m + 1) * D ^ r :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)) (card_genShortIn_le hShort)
  · intro A hA
    unfold OneLongSeparateTheta.toPremSet at hA
    rcases Finset.mem_union.mp hA with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · -- Interior long-arm interval preserved via `restricted_interval_intertwines`!
          rcases Finset.mem_image.mp h1 with ⟨iv, hiv, rfl⟩
          have hlt := P.intervals_lt iv hiv
          have hBd := boundaryLegs_longInterval (r := r) hlt
          have hOrigEq : longProd (W := fun t => Dom (.longWire t)) (extractLongMat T₀) iv.1 iv.2 (le_of_lt hlt) =
              longProd (W := fun t => Dom (.longWire t)) (extractLongMat T₁) iv.1 iv.2 (le_of_lt hlt) := by
            ext v u
            have hMemIv : longIntervalScope (r := r) iv.1 iv.2 ∈ P.toPremSet := by
              unfold OneLongSeparateTheta.toPremSet
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨iv, hiv, rfl⟩)))
            let xOrig : LegAssign Dom {.longWire iv.1, .longWire iv.2} := fun l =>
              if h : l.val = .longWire iv.1 then cast (congrArg Dom h.symm) u
              else
                have h2 : l.val = .longWire iv.2 := by
                  have hm := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  exact hm.resolve_left h
                cast (congrArg Dom h2.symm) v
            have hOrig := congrFun (hSep.1 _ hMemIv) (castLeg hBd.symm xOrig)
            rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
                castLeg_castLeg, castLeg_rfl, eval_longInterval_eq T₀ iv.1 iv.2 hlt,
                eval_longInterval_eq T₁ iv.1 iv.2 hlt] at hOrig
            have hne : (OneLongLeg.longWire iv.2 : OneLongLeg m r) ≠ .longWire iv.1 := fun h => by
              have hv := congrArg (fun l => match l with | .longWire t => t.val | _ => 0) h
              dsimp only at hv; omega
            simpa [xOrig, hne] using hOrig
          funext x
          rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
              eval_longInterval_eq T'₀ iv.1 iv.2 hlt, eval_longInterval_eq T'₁ iv.1 iv.2 hlt]
          have hM0 : extractLongMat T'₀ = fun k => Proj k.succ * extractLongMat T₀ k * I k.castSucc :=
            funext (extractLongMat_compress T₀ I Proj)
          have hM1 : extractLongMat T'₁ = fun k => Proj k.succ * extractLongMat T₁ k * I k.castSucc :=
            funext (extractLongMat_compress T₁ I Proj)
          have hInt0 := (restricted_interval_intertwines (W := fun t => Dom (.longWire t)) (W' := W')
            (extractLongMat T₀) I Proj hPI hStep0 iv.1 iv.2 (le_of_lt hlt)).2
          have hInt1 := (restricted_interval_intertwines (W := fun t => Dom (.longWire t)) (W' := W')
            (extractLongMat T₁) I Proj hPI hStep1 iv.1 iv.2 (le_of_lt hlt)).2
          rw [hM0, hM1, hInt0, hInt1, hOrigEq]
        · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
          exact hPres.1 a (Finset.mem_filter.mp ha).2
      · rcases Finset.mem_image.mp h3 with ⟨pr, hpr, rfl⟩
        exact hPres.2.1 pr hpr
    · rcases Finset.mem_image.mp h4 with ⟨pr, hpr, rfl⟩
      exact hPres.2.2.1 pr hpr
  · intro hEq
    apply hSep.2
    funext x
    have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
    subst hx
    rw [← hPres.2.2.2.1, ← hPres.2.2.2.2]
    exact congrFun hEq emptyLegAssign

/-- **HEADLINE THEOREM 2B (`withInterior_longArm_compress`):**
On separate-hub `Θ(m + 1, 2, 2)` (`k = m + 1` long wires, `oneLongThetaInc m 2`) over ANY field `K`,
allowing arbitrary interior long-arm observations, every separating pair with short-wire cap `D`
compresses to long-wire width `≤ 2 ^ (m + 1) * D ^ 2` (`= 2 ^ k * D ^ 2`)! -/
theorem withInterior_longArm_compress {K : Type} [Field K] {m D : ℕ}
    (P : OneLongSeparateTheta m 2)
    (Dom : OneLongLeg m 2 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m 2, HNTensorK K Dom (oneLongThetaInc m 2 e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom D) :
    ∃ (W' : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W' k)) (_ : ∀ k, DecidableEq (W' k))
      (T'₀ T'₁ : ∀ e : OneLongSite m 2, HNTensorK K (compressedDom Dom W') (oneLongThetaInc m 2 e)),
      ShortCap (compressedDom Dom W') D ∧
      LongCap (compressedDom Dom W') (2 ^ (m + 1) * D ^ 2) ∧
      SeparatesOneLong K P (compressedDom Dom W') T'₀ T'₁ ∧
      evalFullTNK (oneLongThetaInc m 2) T'₀ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m 2) T₀ ∅ emptyLegAssign ∧
      evalFullTNK (oneLongThetaInc m 2) T'₁ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m 2) T₁ ∅ emptyLegAssign :=
  withInterior_longArm_compress_gen P Dom T₀ T₁ hSep hShort

/-- Arm-length-indexed form of `withInterior_longArm_compress` for `Θ(k, 2, 2)` (`1 ≤ k`),
explicitly exhibiting `LongCap ... (2 ^ k * D ^ 2)`. -/
theorem withInterior_longArm_compress_length {K : Type} [Field K] {k D : ℕ} (hk : 1 ≤ k)
    (P : OneLongSeparateTheta (k - 1) 2)
    (Dom : OneLongLeg (k - 1) 2 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite (k - 1) 2, HNTensorK K Dom (oneLongThetaInc (k - 1) 2 e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom D) :
    ∃ (W' : Fin ((k - 1) + 1) → Type) (_ : ∀ i, Fintype (W' i)) (_ : ∀ i, DecidableEq (W' i))
      (T'₀ T'₁ : ∀ e : OneLongSite (k - 1) 2, HNTensorK K (compressedDom Dom W') (oneLongThetaInc (k - 1) 2 e)),
      ShortCap (compressedDom Dom W') D ∧
      LongCap (compressedDom Dom W') (2 ^ k * D ^ 2) ∧
      SeparatesOneLong K P (compressedDom Dom W') T'₀ T'₁ ∧
      evalFullTNK (oneLongThetaInc (k - 1) 2) T'₀ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc (k - 1) 2) T₀ ∅ emptyLegAssign ∧
      evalFullTNK (oneLongThetaInc (k - 1) 2) T'₁ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc (k - 1) 2) T₁ ∅ emptyLegAssign := by
  have hkEq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  simpa [hkEq] using withInterior_longArm_compress P Dom T₀ T₁ hSep hShort

/-- `TwinLE` corollary of `withInterior_longArm_compress`. -/
theorem withInterior_shortCap_twinLE {K : Type} [Field K] {m D : ℕ}
    (P : OneLongSeparateTheta m 2)
    (Dom : OneLongLeg m 2 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m 2, HNTensorK K Dom (oneLongThetaInc m 2 e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom D) :
    TwinLE K (oneLongThetaInc m 2) P.toPremSet (max D (2 ^ (m + 1) * D ^ 2)) := by
  rcases withInterior_longArm_compress P Dom T₀ T₁ hSep hShort with
    ⟨W', _, _, T'₀, T'₁, hS', hL', hSep', _, _⟩
  refine ⟨compressedDom Dom W', inferInstance, inferInstance, ?_, T'₀, T'₁, hSep'.1, hSep'.2⟩
  intro l
  cases l with
  | longWire k => exact le_trans (hL' k) (le_max_right _ _)
  | shortIn a => exact le_trans (hS' a).1 (le_max_left _ _)
  | shortOut a => exact le_trans (hS' a).2 (le_max_left _ _)

/-- Concrete corollary: with scalar short wires (`D = 1`) and no interior long observations,
every separating pair on `Θ(m + 1, 2, 2)` compresses to total wire width `≤ 4`, for ALL `m`! -/
theorem noInterior_scalarShort_width_four {K : Type} [Field K] {m : ℕ}
    (P : OneLongSeparateTheta m 2) (hNoInt : P.intervals = ∅)
    (Dom : OneLongLeg m 2 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m 2, HNTensorK K Dom (oneLongThetaInc m 2 e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom 1) :
    TwinLE K (oneLongThetaInc m 2) P.toPremSet 4 := by
  simpa using noInterior_shortCap_twinLE P hNoInt Dom T₀ T₁ hSep hShort

end LongArmCompression

/-! ==========================================================================
## Part 3 — Layered Word-Module Realization (`17b-one-long-decidability.md`)
========================================================================== -/

section LayeredWordModule

/-- Character power `χ^z = ∏_{a : unit} (χ a)^{z a}` in `Kˣ`. -/
def charPow {K : Type*} [Field K] {r : ℕ} (S : ShortPencilShape r)
    (χ : Fin r → Kˣ) (z : Fin r → ℤ) : Kˣ :=
  ∏ a : Fin r, if S.isUnit a = true then (χ a) ^ (z a) else 1

lemma charPow_zero {K : Type*} [Field K] {r : ℕ} (S : ShortPencilShape r) (χ : Fin r → Kˣ) :
    charPow S χ 0 = 1 := by
  unfold charPow; apply Finset.prod_eq_one; intro a _; simp

lemma charPow_add {K : Type*} [Field K] {r : ℕ} (S : ShortPencilShape r) (χ : Fin r → Kˣ)
    (z₁ z₂ : Fin r → ℤ) :
    charPow S χ (z₁ + z₂) = charPow S χ z₁ * charPow S χ z₂ := by
  unfold charPow; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases h : S.isUnit a = true
  · simp [h, zpow_add]
  · simp [h]

lemma charPow_neg {K : Type*} [Field K] {r : ℕ} (S : ShortPencilShape r) (χ : Fin r → Kˣ)
    (z : Fin r → ℤ) :
    charPow S χ (-z) = (charPow S χ z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← charPow_add, neg_add_cancel, charPow_zero]

lemma charPow_sub {K : Type*} [Field K] {r : ℕ} (S : ShortPencilShape r) (χ : Fin r → Kˣ)
    (z₁ z₂ : Fin r → ℤ) :
    charPow S χ (z₁ - z₂) = charPow S χ z₁ * (charPow S χ z₂)⁻¹ := by
  rw [sub_eq_add_neg, charPow_add, charPow_neg]

private lemma units_val_prod {K α : Type*} [Field K] (s : Finset α) (f : α → Kˣ) :
    ((∏ a ∈ s, f a : Kˣ) : K) = ∏ a ∈ s, (f a : K) :=
  map_prod (Units.coeHom K) f s

/-- Basis symbol `(a, x, u)` at layer `j : Fin (m + 1)` of the layered word module. -/
abbrev LayerSym (m : ℕ) {r : ℕ} (S : ShortPencilShape r) (j : Fin (m + 1)) : Type :=
  Bool × ShortSrcIdx S × (Fin j.val → Bool)

/-- Free `K`-vector space on basis symbols `[a, x, u]` at layer `j`. -/
abbrev FreeLayer (K : Type) (m : ℕ) {r : ℕ} (S : ShortPencilShape r) (j : Fin (m + 1)) : Type :=
  LayerSym m S j → K

/-- Standard basis vector `e_sym` in `FreeLayer K m S j`. -/
def layerBasis {K : Type} [Field K] {m r : ℕ} {S : ShortPencilShape r} {j : Fin (m + 1)}
    (sym : LayerSym m S j) : FreeLayer K m S j :=
  Pi.single sym 1

/-- Append one bit `s` to a layer symbol at cut `k.castSucc` to obtain one at `k.succ`. -/
def appendLayerSym {m r : ℕ} {S : ShortPencilShape r} (k : Fin m) (s : Bool)
    (sym : LayerSym m S k.castSucc) : LayerSym m S k.succ :=
  (sym.1, sym.2.1, appendPrefixWord sym.2.2 s)

/-- Extend a layer symbol at cut `i` to cut `j` (`i ≤ j`) using bits of `w : Fin m → Bool`. -/
def extendLayerSym {m r : ℕ} {S : ShortPencilShape r} (i j : Fin (m + 1)) (_hij : i.val ≤ j.val)
    (sym : LayerSym m S i) (w : Fin m → Bool) : LayerSym m S j :=
  (sym.1, sym.2.1, fun idx =>
    if h : idx.val < i.val then sym.2.2 ⟨idx.val, h⟩
    else w ⟨idx.val, by have := j.isLt; omega⟩)

/-- Generating set of linear relations at layer `j` (source paired/kill prefix relations and
interior interval relations ending at or before `j`, closed under arbitrary continuations). -/
def LayerGenSet (K : Type) [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (j : Fin (m + 1)) : Set (FreeLayer K m S j) :=
  -- (1) Paired source-prefix relations at length `l ≤ j` with arbitrary continuation
  { v | ∃ pr ∈ P.srcPrems, pr.1.val ≤ j.val ∧
      ∃ (b : Bool) (p₁ p₂ : ShortSrcIdx S)
        (bdO : LegAssign S.OutIdx pr.2) (bdI : LegAssign S.InIdx (Finset.univ \ pr.2)),
        ShortSrcMatches S pr.2 b p₁ bdO bdI ∧ ShortSrcMatches S pr.2 (!b) p₂ bdO bdI ∧
        ∃ u : Fin j.val → Bool, (∀ idx : Fin j.val, idx.val < pr.1.val → u idx = b) ∧
          v = layerBasis (b, p₁, u) -
              (charPow S χ (shortUnitDiff S pr.2 b) : K) •
                layerBasis (!b, p₂, fun idx => if idx.val < pr.1.val then !(u idx) else u idx) } ∪
  -- (2) One-sided source-prefix kill relations at length `l ≤ j` with arbitrary continuation
  { v | ∃ pr ∈ P.srcPrems, pr.1.val ≤ j.val ∧
      ∃ (b : Bool) (p : ShortSrcIdx S)
        (bdO : LegAssign S.OutIdx pr.2) (bdI : LegAssign S.InIdx (Finset.univ \ pr.2)),
        ShortSrcMatches S pr.2 b p bdO bdI ∧ (¬ ∃ p', ShortSrcMatches S pr.2 (!b) p' bdO bdI) ∧
        ∃ u : Fin j.val → Bool, (∀ idx : Fin j.val, idx.val < pr.1.val → u idx = b) ∧
          v = layerBasis (b, p, u) } ∪
  -- (3) Interior interval relations ending at `iv.2 ≤ j` with arbitrary prefix and continuation
  { v | ∃ iv ∈ P.intervals, iv.2.val ≤ j.val ∧
      ∃ (a : Bool) (x : ShortSrcIdx S) (u : Fin j.val → Bool),
        (∀ idx : Fin j.val, iv.1.val ≤ idx.val → idx.val < iv.2.val → u idx = false) ∧
        v = layerBasis (a, x, u) -
            layerBasis (a, x, fun idx => if iv.1.val ≤ idx.val ∧ idx.val < iv.2.val then !(u idx) else u idx) }

/-- Relation submodule at layer `j`. -/
def LayerRel (K : Type) [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (j : Fin (m + 1)) :
    Submodule K (FreeLayer K m S j) :=
  Submodule.span K (LayerGenSet K P S χ j)

/-- Layered quotient word-module space at cut `j : Fin (m + 1)`. -/
abbrev LayeredSpace (K : Type) [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (j : Fin (m + 1)) : Type :=
  FreeLayer K m S j ⧸ LayerRel K P S χ j

instance instModuleFiniteLayeredSpace {K : Type} [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (χ : Fin r → Kˣ) (j : Fin (m + 1)) :
    Module.Finite K (LayeredSpace K P S χ j) :=
  Module.Finite.of_surjective (LayerRel K P S χ j).mkQ (Submodule.mkQ_surjective _)

/-- Explicit dimension bound on each layered quotient wire space:
`Module.finrank K (LayeredSpace K P S χ j) ≤ 2 * Fintype.card (ShortSrcIdx S) * 2 ^ j.val`. -/
lemma finrank_layeredSpace_le {K : Type} [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (χ : Fin r → Kˣ) (j : Fin (m + 1)) :
    Module.finrank K (LayeredSpace K P S χ j) ≤ 2 * Fintype.card (ShortSrcIdx S) * 2 ^ j.val := by
  have hTop : LinearMap.range (LayerRel K P S χ j).mkQ = ⊤ :=
    LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
  have hLe := LinearMap.finrank_range_le (LayerRel K P S χ j).mkQ
  rw [hTop, finrank_top, Module.finrank_fintype_fun_eq_card] at hLe
  calc Module.finrank K (LayeredSpace K P S χ j)
      ≤ Fintype.card (LayerSym m S j) := hLe
    _ = 2 * Fintype.card (ShortSrcIdx S) * 2 ^ j.val := by
        simp only [LayerSym, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- Linear map on free spaces appending bit `s` to each symbol `[a, x, u] ↦ [a, x, u ++ s]`. -/
def freeAppendLin (K : Type) [Field K] {m r : ℕ} (S : ShortPencilShape r)
    (k : Fin m) (s : Bool) : FreeLayer K m S k.castSucc →ₗ[K] FreeLayer K m S k.succ where
  toFun v := ∑ sym : LayerSym m S k.castSucc, v sym • layerBasis (appendLayerSym k s sym)
  map_add' v₁ v₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

lemma freeAppendLin_basis {K : Type} [Field K] {m r : ℕ} (S : ShortPencilShape r)
    (k : Fin m) (s : Bool) (sym : LayerSym m S k.castSucc) :
    freeAppendLin K S k s (layerBasis sym) = layerBasis (appendLayerSym k s sym) := by
  dsimp only [freeAppendLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single sym]
  · simp [layerBasis]
  · intro sym' _ hne; simp [layerBasis, Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ sym) h

/-- **Key Lemma (`append_respects_rel`):**
Appending bit `s` maps every relation in `LayerRel k.castSucc` into `LayerRel k.succ`. -/
lemma append_respects_rel {K : Type} [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (k : Fin m) (s : Bool) :
    LayerRel K P S χ k.castSucc ≤
      LinearMap.ker ((LayerRel K P S χ k.succ).mkQ.comp (freeAppendLin K S k s)) := by
  unfold LayerRel
  rw [Submodule.span_le]
  intro v hv
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  rcases hv with (hSrc | hKill) | hIv
  · rcases hSrc with ⟨pr, hpr, hle, b, p₁, p₂, bdO, bdI, hm₁, hm₂, u, hpref, rfl⟩
    rw [map_sub, map_smul, freeAppendLin_basis, freeAppendLin_basis]
    apply Submodule.subset_span
    refine Or.inl (Or.inl ⟨pr, hpr, Nat.le_succ_of_le hle, b, p₁, p₂, bdO, bdI, hm₁, hm₂,
      appendPrefixWord u s, fun idx hlt => ?_, ?_⟩)
    · have hjlt : idx.val < k.val := lt_of_lt_of_le hlt hle
      simpa [appendPrefixWord, hjlt] using hpref ⟨idx.val, hjlt⟩ hlt
    · have hW : appendLayerSym k s (!b, p₂, fun idx => if idx.val < pr.1.val then !(u idx) else u idx) =
          (!b, p₂, fun idx => if idx.val < pr.1.val then !(appendPrefixWord u s idx) else appendPrefixWord u s idx) :=
        Prod.ext rfl (Prod.ext rfl (funext fun idx => by
          by_cases hjlt : idx.val < k.val
          · simp [appendLayerSym, appendPrefixWord, hjlt]
          · simp only [Fin.val_castSucc] at hle
            have hnot : ¬ (idx.val < pr.1.val) := by omega
            simp [appendLayerSym, appendPrefixWord, hjlt, hnot]))
      rw [hW]; rfl
  · rcases hKill with ⟨pr, hpr, hle, b, p, bdO, bdI, hm, hno, u, hpref, rfl⟩
    rw [freeAppendLin_basis]
    apply Submodule.subset_span
    refine Or.inl (Or.inr ⟨pr, hpr, Nat.le_succ_of_le hle, b, p, bdO, bdI, hm, hno,
      appendPrefixWord u s, fun idx hlt => ?_, rfl⟩)
    have hjlt : idx.val < k.val := lt_of_lt_of_le hlt hle
    simpa [appendPrefixWord, hjlt] using hpref ⟨idx.val, hjlt⟩ hlt
  · rcases hIv with ⟨iv, hiv, hle, a, x, u, hu, rfl⟩
    rw [map_sub, freeAppendLin_basis, freeAppendLin_basis]
    apply Submodule.subset_span
    refine Or.inr ⟨iv, hiv, Nat.le_succ_of_le hle, a, x, appendPrefixWord u s, fun idx h1 h2 => ?_, ?_⟩
    · have hjlt : idx.val < k.val := lt_of_lt_of_le h2 hle
      simpa [appendPrefixWord, hjlt] using hu ⟨idx.val, hjlt⟩ h1 h2
    · have hW : appendLayerSym k s (a, x, fun idx => if iv.1.val ≤ idx.val ∧ idx.val < iv.2.val then !(u idx) else u idx) =
          (a, x, fun idx => if iv.1.val ≤ idx.val ∧ idx.val < iv.2.val then !(appendPrefixWord u s idx) else appendPrefixWord u s idx) :=
        Prod.ext rfl (Prod.ext rfl (funext fun idx => by
          by_cases hjlt : idx.val < k.val
          · simp [appendLayerSym, appendPrefixWord, hjlt]
          · simp only [Fin.val_castSucc] at hle
            have hnot : ¬ (iv.1.val ≤ idx.val ∧ idx.val < iv.2.val) := by omega
            simp [appendLayerSym, appendPrefixWord, hjlt, hnot]))
      rw [hW]; rfl

/-- Well-defined transition linear map `LayeredSpace k.castSucc →ₗ[K] LayeredSpace k.succ`
for world `s : Bool` at internal site `k : Fin m`. -/
def appendLin (K : Type) [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (k : Fin m) (s : Bool) :
    LayeredSpace K P S χ k.castSucc →ₗ[K] LayeredSpace K P S χ k.succ :=
  (LayerRel K P S χ k.castSucc).liftQ
    ((LayerRel K P S χ k.succ).mkQ.comp (freeAppendLin K S k s))
    (append_respects_rel P S χ k s)

lemma appendLin_mkQ {K : Type} [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (k : Fin m) (s : Bool)
    (sym : LayerSym m S k.castSucc) :
    appendLin K P S χ k s ((LayerRel K P S χ k.castSucc).mkQ (layerBasis sym)) =
      (LayerRel K P S χ k.succ).mkQ (layerBasis (appendLayerSym k s sym)) := by
  simp [appendLin, freeAppendLin_basis]

/-- Ordered composition of `appendLin` along word `w` from cut `i` to cut `j`. -/
private def layeredSegLinAux (K : Type) [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (w : Fin m → Bool)
    (i : Fin (m + 1)) : ∀ (d : ℕ) (j : Fin (m + 1)), i.val + d = j.val →
      LayeredSpace K P S χ i →ₗ[K] LayeredSpace K P S χ j
  | 0, j, h =>
    have hij : i = j := Fin.ext (by omega)
    hij ▸ LinearMap.id
  | d + 1, j, h =>
    let k : Fin m := ⟨i.val + d, by have := j.isLt; omega⟩
    have hkj : k.succ = j := Fin.ext (by dsimp [k]; omega)
    hkj ▸ (appendLin K P S χ k (w k)).comp (layeredSegLinAux K P S χ w i d k.castSucc rfl)

/-- Ordered composition of `appendLin` along word `w` from cut `i` to cut `j` (`i ≤ j`). -/
def layeredSegLin (K : Type) [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (w : Fin m → Bool)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val) :
    LayeredSpace K P S χ i →ₗ[K] LayeredSpace K P S χ j :=
  layeredSegLinAux K P S χ w i (j.val - i.val) j (by omega)

lemma layeredSegLin_mkQ {K : Type} [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (w : Fin m → Bool)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val) (sym : LayerSym m S i) :
    layeredSegLin K P S χ w i j hij ((LayerRel K P S χ i).mkQ (layerBasis sym)) =
      (LayerRel K P S χ j).mkQ (layerBasis (extendLayerSym i j hij sym w)) := by
  unfold layeredSegLin
  suffices hGen : ∀ (d : ℕ) (j : Fin (m + 1)) (hd : i.val + d = j.val) (hij' : i.val ≤ j.val),
      layeredSegLinAux K P S χ w i d j hd ((LayerRel K P S χ i).mkQ (layerBasis sym)) =
        (LayerRel K P S χ j).mkQ (layerBasis (extendLayerSym i j hij' sym w)) by
    exact hGen (j.val - i.val) j (by omega) hij
  intro d; induction d with
  | zero =>
    intro j hd hij'
    have hijEq : i = j := Fin.ext (by omega)
    subst hijEq
    have hExt : extendLayerSym i i hij' sym w = sym := by
      rcases sym with ⟨a, x, u⟩
      exact Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [extendLayerSym]))
    rw [hExt]; rfl
  | succ d ih =>
    intro j hd hij'
    let k : Fin m := ⟨i.val + d, by have := j.isLt; omega⟩
    have hkj : k.succ = j := Fin.ext (by dsimp [k]; omega)
    have hMain : ∀ (j' : Fin (m + 1)) (hEq : k.succ = j') (hd' : i.val + (d + 1) = j'.val)
        (hij'' : i.val ≤ j'.val),
        (hEq ▸ (appendLin K P S χ k (w k)).comp (layeredSegLinAux K P S χ w i d k.castSucc rfl))
          ((LayerRel K P S χ i).mkQ (layerBasis sym)) =
        (LayerRel K P S χ j').mkQ (layerBasis (extendLayerSym i j' hij'' sym w)) := by
      rintro _ rfl hd' hij''
      simp only [LinearMap.comp_apply]
      rw [ih k.castSucc rfl (by simp [k]), appendLin_mkQ]
      congr 2
      rcases sym with ⟨a, x, u⟩
      refine Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_))
      by_cases hlt : idx.val < k.val
      · simp [appendLayerSym, appendPrefixWord, extendLayerSym, hlt]
      · have hNotI : ¬ idx.val < i.val := by simp [k] at hlt; omega
        have hEqK : idx.val = k.val := by have := idx.isLt; simp [k] at hlt this ⊢; omega
        simp only [appendLayerSym, appendPrefixWord, extendLayerSym, hlt, hNotI, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
    exact hMain j hkj hd hij'

/-- **Key Lemma (`interval_on_spanning_words`):**
For every observed interior interval `iv ∈ P.intervals`, the world-0 and world-1 segment linear
maps agree on ALL of `LayeredSpace iv.1`. -/
lemma interval_on_spanning_words {K : Type} [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) {iv : Fin (m + 1) × Fin (m + 1)} (hiv : iv ∈ P.intervals) :
    layeredSegLin K P S χ (fun _ => false) iv.1 iv.2 (le_of_lt (P.intervals_lt iv hiv)) =
      layeredSegLin K P S χ (fun _ => true) iv.1 iv.2 (le_of_lt (P.intervals_lt iv hiv)) := by
  apply LinearMap.ext; intro v
  refine Submodule.Quotient.induction_on _ v fun f => ?_
  have hDecomp : f = ∑ sym : LayerSym m S iv.1, f sym • layerBasis sym := by
    funext sym'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, layerBasis]
    rw [Finset.sum_eq_single sym']
    · simp
    · intro s _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ sym') h
  rw [hDecomp]
  change layeredSegLin K P S χ (fun _ => false) iv.1 iv.2 _ ((LayerRel K P S χ iv.1).mkQ _) =
    layeredSegLin K P S χ (fun _ => true) iv.1 iv.2 _ ((LayerRel K P S χ iv.1).mkQ _)
  simp only [map_sum, map_smul, layeredSegLin_mkQ]
  refine Finset.sum_congr rfl fun sym _ => ?_
  congr 1
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply Submodule.subset_span
  refine Or.inr ⟨iv, hiv, le_rfl, sym.1, sym.2.1, (extendLayerSym iv.1 iv.2 (le_of_lt (P.intervals_lt iv hiv)) sym (fun _ => false)).2.2,
    fun idx h1 _ => by simp [extendLayerSym, not_lt.mpr h1], ?_⟩
  apply congrArg (fun z =>
    layerBasis (extendLayerSym iv.1 iv.2 (le_of_lt (P.intervals_lt iv hiv)) sym (fun _ => false)) - layerBasis z)
  rcases sym with ⟨a, x, u⟩
  refine Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_))
  by_cases hlt : idx.val < iv.1.val
  · simp [extendLayerSym, hlt]
  · have hIn : iv.1.val ≤ idx.val ∧ idx.val < iv.2.val := ⟨by omega, idx.isLt⟩
    simp [extendLayerSym, hlt, hIn]

/-- A graph readout `q : WordCtrl m S → K` compatible with character `χ` on all `ProjMove` edges
and vanishing on every `WordZeroMark`. -/
def ValidGraphReadout {K : Type} [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) (q : WordCtrl m S → K) : Prop :=
  (∀ c₁ c₂ d, ProjMove P S c₁ c₂ d → q c₁ = (charPow S χ d : K) * q c₂) ∧
  (∀ c, WordZeroMark P S c → q c = 0)

/-- Raw sink linear functional on `FreeLayer (Fin.last m)` induced by readout `q`. -/
def freeSinkCovec {K : Type} [Field K] {m r : ℕ} {S : ShortPencilShape r}
    (q : WordCtrl m S → K) (c : Bool) (y : ShortSnkIdx S) :
    FreeLayer K m S (Fin.last m) →ₗ[K] K where
  toFun v := ∑ sym : LayerSym m S (Fin.last m), v sym * q (sym.1, sym.2.1, c, y, sym.2.2)
  map_add' v₁ v₂ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

lemma freeSinkCovec_basis {K : Type} [Field K] {m r : ℕ} {S : ShortPencilShape r}
    (q : WordCtrl m S → K) (c : Bool) (y : ShortSnkIdx S)
    (sym : LayerSym m S (Fin.last m)) :
    freeSinkCovec q c y (layerBasis sym) = q (sym.1, sym.2.1, c, y, sym.2.2) := by
  dsimp only [freeSinkCovec, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single sym]
  · simp [layerBasis]
  · intro sym' _ hne; simp [layerBasis, Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ sym) h

/-- **Key Lemma (`sink_descends`):**
Every `ValidGraphReadout` annihilates `LayerRel (Fin.last m)` and descends to a linear covector
`sinkCovec : LayeredSpace (Fin.last m) →ₗ[K] K`. -/
lemma sink_descends {K : Type} [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) {q : WordCtrl m S → K}
    (hq : ValidGraphReadout P S χ q) (c : Bool) (y : ShortSnkIdx S) :
    LayerRel K P S χ (Fin.last m) ≤ LinearMap.ker (freeSinkCovec q c y) := by
  unfold LayerRel
  rw [Submodule.span_le]
  intro v hv
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  rcases hv with (hSrc | hKill) | hIv
  · rcases hSrc with ⟨pr, hpr, _, b, p₁, p₂, bdO, bdI, hm₁, hm₂, u, hpref, rfl⟩
    rw [map_sub, map_smul, freeSinkCovec_basis, freeSinkCovec_basis, smul_eq_mul]
    have hMove : ProjMove P S (b, p₁, c, y, u) (!b, p₂, c, y, flipPrefix pr.1 u)
        (shortUnitDiff S pr.2 b) :=
      Or.inr (Or.inl ⟨rfl, rfl, rfl, pr, hpr, hpref, rfl, rfl, bdO, bdI, hm₁, hm₂⟩)
    have hEq := hq.1 _ _ _ hMove
    exact sub_eq_zero.mpr hEq
  · rcases hKill with ⟨pr, hpr, _, b, p, bdO, bdI, hm, hno, u, hpref, rfl⟩
    rw [freeSinkCovec_basis]
    exact hq.2 _ (Or.inl ⟨pr, hpr, hpref, bdO, bdI, hm, hno⟩)
  · rcases hIv with ⟨iv, hiv, _, a, x, u, hu, rfl⟩
    rw [map_sub, freeSinkCovec_basis, freeSinkCovec_basis]
    have hMove : ProjMove P S (a, x, c, y, u) (a, x, c, y, flipInterval iv.1 iv.2 u) 0 :=
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl, iv, hiv, ⟨false, hu⟩, rfl⟩
    have hEq := hq.1 _ _ _ hMove
    rw [charPow_zero, Units.val_one, one_mul] at hEq
    exact sub_eq_zero.mpr hEq

/-- Descended sink covector on `LayeredSpace (Fin.last m)`. -/
def sinkCovec {K : Type} [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) {q : WordCtrl m S → K}
    (hq : ValidGraphReadout P S χ q) (c : Bool) (y : ShortSnkIdx S) :
    LayeredSpace K P S χ (Fin.last m) →ₗ[K] K :=
  (LayerRel K P S χ (Fin.last m)).liftQ (freeSinkCovec q c y) (sink_descends P S χ hq c y)

lemma sinkCovec_mkQ {K : Type} [Field K] {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (χ : Fin r → Kˣ) {q : WordCtrl m S → K}
    (hq : ValidGraphReadout P S χ q) (c : Bool) (y : ShortSnkIdx S)
    (sym : LayerSym m S (Fin.last m)) :
    sinkCovec P S χ hq c y ((LayerRel K P S χ (Fin.last m)).mkQ (layerBasis sym)) =
      q (sym.1, sym.2.1, c, y, sym.2.2) := by
  simp [sinkCovec, freeSinkCovec_basis]

/-- Choose finite bases on each `LayeredSpace K P S χ j` to obtain a genuine `OneLongRealization`
with 1-dimensional unit space `V = PUnit` and scalar unit eigenvalues `(1, χ a)`. -/
theorem layeredWord_realization_of_readout {K : Type} [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (χ : Fin r → Kˣ)
    {q : WordCtrl m S → K} (hq : ValidGraphReadout P S χ q) :
    ∃ R : OneLongRealization K P S,
      (∀ j, Fintype.card (R.W j) = Module.finrank K (LayeredSpace K P S χ j)) ∧
      Fintype.card R.V = 1 ∧
      (∀ (z : Fin r → ℤ) (v : R.V), powMGen R.M R.Minv z v v = (charPow S χ z : K)) ∧
      (∀ (b : Bool) (p : ShortSrcIdx S) (c : Bool) (y : ShortSnkIdx S) (w : Fin m → Bool) (z : Fin r → ℤ),
        evalWordState R ((b, p, c, y, w), z) = (charPow S χ z : K) * q (b, p, c, y, w)) := by
  classical
  let W : Fin (m + 1) → Type := fun j => Fin (Module.finrank K (LayeredSpace K P S χ j))
  let e : ∀ j : Fin (m + 1), LayeredSpace K P S χ j ≃ₗ[K] (W j → K) :=
    fun j => (Module.finBasis K (LayeredSpace K P S χ j)).equivFun
  let matA : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K := fun s k =>
    Matrix.toLin'.symm ((e k.succ).toLinearMap.comp
      ((appendLin K P S χ k s).comp (e k.castSucc).symm.toLinearMap))
  have hSegLin : ∀ (w : Fin m → Bool) (i j : Fin (m + 1)) (hij : i.val ≤ j.val)
      (v : LayeredSpace K P S χ i),
      longSegMat matA w i j hij *ᵥ (e i v) = e j (layeredSegLin K P S χ w i j hij v) := by
    intro w i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have hEq : j = i := Fin.ext (by omega)
      cases hEq; intro v
      rw [longSegMat_self, Matrix.one_mulVec]
      have hId : layeredSegLin K P S χ w i i hij = LinearMap.id := by
        unfold layeredSegLin
        have hSub : i.val - i.val = 0 := Nat.sub_self _
        have hAux : ∀ (n : ℕ) (hn : n = 0) (h : i.val + n = i.val),
            layeredSegLinAux K P S χ w i n i h = LinearMap.id := by
          rintro _ rfl _; rfl
        exact hAux (i.val - i.val) hSub _
      rw [hId]; rfl
    | succ d ih =>
      intro v
      have hjPos : 0 < j.val := by omega
      obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
        ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩
      have hik : i.val ≤ k.castSucc.val := by simp at hd ⊢; omega
      rw [longSegMat_succ matA w i k hik, ← Matrix.mulVec_mulVec, ih k.castSucc hik (by simp at hd ⊢; omega) v]
      rw [← Matrix.toLin'_apply]
      simp only [matA, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
      change (e k.succ) (appendLin K P S χ k (w k) ((e k.castSucc).symm ((e k.castSucc) (layeredSegLin K P S χ w i k.castSucc hik v)))) = _
      rw [(e k.castSucc).symm_apply_apply]
      apply congrArg (e k.succ)
      -- Show `appendLin k (w k) (layeredSegLin w i k.castSucc v) = layeredSegLin w i k.succ v`
      refine Submodule.Quotient.induction_on _ v fun f => ?_
      have hDecomp : f = ∑ sym : LayerSym m S i, f sym • layerBasis sym := by
        funext sym'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, layerBasis]
        rw [Finset.sum_eq_single sym']
        · simp
        · intro s _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact absurd (Finset.mem_univ sym') h
      rw [hDecomp]
      change appendLin K P S χ k (w k) (layeredSegLin K P S χ w i k.castSucc hik ((LayerRel K P S χ i).mkQ _)) =
        layeredSegLin K P S χ w i k.succ hij ((LayerRel K P S χ i).mkQ _)
      simp only [map_sum, map_smul, layeredSegLin_mkQ, appendLin_mkQ]
      refine Finset.sum_congr rfl fun sym _ => ?_
      congr 3
      rcases sym with ⟨a, x, u⟩
      refine Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_))
      by_cases hlt : idx.val < k.val
      · simp [appendLayerSym, appendPrefixWord, extendLayerSym, hlt]
      · have hNotI : ¬ idx.val < i.val := by simp at hik; omega
        have hEqK : idx.val = k.val := by have := idx.isLt; simp at this; omega
        simp only [appendLayerSym, appendPrefixWord, extendLayerSym, hlt, hNotI, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
  let matM : Fin r → Matrix PUnit PUnit K := fun a =>
    Matrix.of fun _ _ => if S.isUnit a = true then (χ a : K) else 1
  let matMinv : Fin r → Matrix PUnit PUnit K := fun a =>
    Matrix.of fun _ _ => if S.isUnit a = true then ((χ a)⁻¹ : K) else 1
  have hMulInv : ∀ a, matM a * matMinv a = 1 := fun a => by
    ext ⟨⟩ ⟨⟩; simp only [matM, matMinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_unique, ↓reduceIte]
    by_cases h : S.isUnit a = true <;> simp [h]
  have hInvMul : ∀ a, matMinv a * matM a = 1 := fun a => by
    ext ⟨⟩ ⟨⟩; simp only [matM, matMinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_unique, ↓reduceIte]
    by_cases h : S.isUnit a = true <;> simp [h]
  have hComm : ∀ a b, matM a * matM b = matM b * matM a := fun a b => by
    ext ⟨⟩ ⟨⟩; simp [matM, Matrix.mul_apply, mul_comm]
  have hPowM : ∀ (z : Fin r → ℤ),
      powMGen matM matMinv z PUnit.unit PUnit.unit = (charPow S χ z : K) := by
    have hMatZ : ∀ (a : Fin r) (n : ℤ),
        matZPow (matM a) (matMinv a) n PUnit.unit PUnit.unit =
          ((if S.isUnit a = true then (χ a) ^ n else (1 : Kˣ)) : K) := by
      intro a n
      have hPowNat : ∀ (t : ℕ) (c : K),
          ((Matrix.of fun (_ _ : PUnit) => c) ^ t) PUnit.unit PUnit.unit = c ^ t := by
        intro t c; induction t with
        | zero => simp
        | succ t ih => rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, ih, Matrix.of_apply, pow_succ]
      unfold matZPow
      by_cases hn : 0 ≤ n
      · simp only [hn, ↓reduceIte]
        rw [show matM a = Matrix.of (fun _ _ => if S.isUnit a = true then (χ a : K) else 1) from rfl, hPowNat]
        by_cases hu : S.isUnit a = true
        · simp only [hu, ↓reduceIte, ← zpow_natCast, Int.toNat_of_nonneg hn]
        · simp [hu]
      · simp only [hn, ↓reduceIte]
        rw [show matMinv a = Matrix.of (fun _ _ => if S.isUnit a = true then ((χ a)⁻¹ : K) else 1) from rfl, hPowNat]
        by_cases hu : S.isUnit a = true
        · simp only [hu, ↓reduceIte]
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow, zpow_neg, inv_inv]
        · simp [hu]
    have hFold : ∀ (l : List (Fin r)) (z : Fin r → ℤ),
        (l.foldr (fun a acc => matZPow (matM a) (matMinv a) (z a) * acc) (1 : Matrix PUnit PUnit K)) PUnit.unit PUnit.unit =
          (l.map (fun a => ((if S.isUnit a = true then (χ a) ^ (z a) else (1 : Kˣ)) : K))).prod := by
      intro l z; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.foldr, Matrix.mul_apply, Fintype.sum_unique, ih, hMatZ, List.map_cons, List.prod_cons]
    intro z; unfold powMGen charPow
    rw [hFold (List.finRange r) z, units_val_prod]
    have hProd : (∏ a : Fin r, ((if S.isUnit a = true then (χ a) ^ (z a) else (1 : Kˣ)) : K)) =
        ((List.finRange r).map (fun a => ((if S.isUnit a = true then (χ a) ^ (z a) else (1 : Kˣ)) : K))).prod := by
      rw [← List.prod_toFinset _ (List.nodup_finRange r)]
      congr 1; ext a; simp
    rw [← hProd]
    refine Finset.prod_congr rfl fun a _ => by split_ifs <;> simp
  let emptyW : Fin (0 : Fin (m + 1)).val → Bool := fun idx => Fin.elim0 idx
  let vecX : Bool → ShortSrcIdx S → (W 0 × PUnit → K) := fun b p ⟨i, _⟩ =>
    e 0 ((LayerRel K P S χ 0).mkQ (layerBasis (b, p, emptyW))) i
  let vecY : Bool → ShortSnkIdx S → (W (Fin.last m) × PUnit → K) := fun c y ⟨i, _⟩ =>
    sinkCovec P S χ hq c y ((e (Fin.last m)).symm (Pi.single i 1))
  have hDotY : ∀ (c : Bool) (y : ShortSnkIdx S) (v : LayeredSpace K P S χ (Fin.last m)),
      dotProduct (fun i => vecY c y (i, PUnit.unit)) (e (Fin.last m) v) = sinkCovec P S χ hq c y v := by
    intro c y v
    have hSum : (∑ i : W (Fin.last m), (e (Fin.last m) v i) • Pi.single i (1 : K)) = e (Fin.last m) v := by
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ j) h
    calc dotProduct (fun i => vecY c y (i, PUnit.unit)) (e (Fin.last m) v)
        = ∑ i : W (Fin.last m), (e (Fin.last m) v i) * sinkCovec P S χ hq c y ((e (Fin.last m)).symm (Pi.single i 1)) := by
          unfold dotProduct; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = sinkCovec P S χ hq c y ((e (Fin.last m)).symm (∑ i : W (Fin.last m), (e (Fin.last m) v i) • Pi.single i (1 : K))) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = sinkCovec P S χ hq c y v := by rw [hSum, (e (Fin.last m)).symm_apply_apply]
  have hSrcApply : ∀ (b : Bool) (p : ShortSrcIdx S) (j : Fin (m + 1)) (z : Fin r → ℤ) (i : W j),
      (rectKron (longSegMat matA (fun _ => b) 0 j (fin_zero_val_le j)) (powMGen matM matMinv z) *ᵥ vecX b p) (i, PUnit.unit) =
      (charPow S χ z : K) * e j ((LayerRel K P S χ j).mkQ (layerBasis (b, p, fun _ => b))) i := by
    intro b p j z i
    simp only [Matrix.mulVec, dotProduct, rectKron, Matrix.of_apply, Fintype.sum_prod_type,
      Fintype.sum_unique, hPowM]
    have hMul : (∑ u : W 0, longSegMat matA (fun _ => b) 0 j (fin_zero_val_le j) i u * (charPow S χ z : K) * vecX b p (u, PUnit.unit)) =
        (charPow S χ z : K) * (longSegMat matA (fun _ => b) 0 j (fin_zero_val_le j) *ᵥ
          (e 0 ((LayerRel K P S χ 0).mkQ (layerBasis (b, p, emptyW))))) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by dsimp only [vecX]; ring
    rw [hMul, hSegLin, layeredSegLin_mkQ]
    have hExt : extendLayerSym 0 j (fin_zero_val_le j) (b, p, emptyW) (fun _ => b) = (b, p, fun _ => b) :=
      Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [extendLayerSym]))
    rw [hExt]
  have hSnkApply : ∀ (c : Bool) (y : ShortSnkIdx S) (j : Fin (m + 1)) (z : Fin r → ℤ)
      (sym : LayerSym m S j),
      dotProduct (fun i => (vecY c y ᵥ* rectKron (longSegMat matA (fun _ => c) j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt))
        (powMGen matM matMinv z)) (i, PUnit.unit)) (e j ((LayerRel K P S χ j).mkQ (layerBasis sym))) =
      (charPow S χ z : K) * q (sym.1, sym.2.1, c, y, (extendLayerSym j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) sym (fun _ => c)).2.2) := by
    intro c y j z sym
    have hL : dotProduct (fun i => (vecY c y ᵥ* rectKron (longSegMat matA (fun _ => c) j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt))
        (powMGen matM matMinv z)) (i, PUnit.unit)) (e j ((LayerRel K P S χ j).mkQ (layerBasis sym))) =
        (charPow S χ z : K) * dotProduct (fun v => vecY c y (v, PUnit.unit))
          (longSegMat matA (fun _ => c) j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) *ᵥ
            e j ((LayerRel K P S χ j).mkQ (layerBasis sym))) := by
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, rectKron, Matrix.of_apply,
        Fintype.sum_prod_type, Fintype.sum_unique, hPowM, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hL, hSegLin, layeredSegLin_mkQ, hDotY, sinkCovec_mkQ]; rfl
  let R : OneLongRealization K P S :=
    { W := W
      instFinW := fun _ => inferInstance
      instDecW := fun _ => inferInstance
      V := PUnit
      instFinV := inferInstance
      instDecV := inferInstance
      M := matM
      Minv := matMinv
      mul_inv := hMulInv
      inv_mul := hInvMul
      comm := hComm
      A := matA
      X := vecX
      Y := vecY
      iv_eq := fun iv hiv => by
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
        have hx : x = e iv.1 ((e iv.1).symm x) := ((e iv.1).apply_symm_apply x).symm
        rw [hx, hSegLin, hSegLin, interval_on_spanning_words P S χ hiv]
      src_eq := fun pr hpr b p₁ p₂ bdO bdI hm₁ hm₂ => by
        funext ⟨i, ⟨⟩⟩
        have h1 := hSrcApply b p₁ pr.1 0 i
        have h2 := hSrcApply (!b) p₂ pr.1 (shortUnitDiff S pr.2 b) i
        rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at h1
        rw [h1, h2]
        have hRel : (LayerRel K P S χ pr.1).mkQ (layerBasis (b, p₁, fun _ => b)) =
            (charPow S χ (shortUnitDiff S pr.2 b) : K) •
              (LayerRel K P S χ pr.1).mkQ (layerBasis (!b, p₂, fun _ => !b)) := by
          apply sub_eq_zero.mp
          rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          apply Submodule.subset_span
          refine Or.inl (Or.inl ⟨pr, hpr, le_rfl, b, p₁, p₂, bdO, bdI, hm₁, hm₂, fun _ => b, fun _ _ => rfl, ?_⟩)
          have hSymEq : ((!b, p₂, fun _ : Fin pr.1.val => !b) : LayerSym m S pr.1) =
              (!b, p₂, fun idx : Fin pr.1.val => if idx.val < pr.1.val then !b else b) :=
            Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [idx.isLt]))
          rw [← hSymEq]
        rw [hRel, map_smul, Pi.smul_apply, smul_eq_mul]
      src_zero := fun pr hpr b p bdO bdI hm hno => by
        funext ⟨i, ⟨⟩⟩
        have h1 := hSrcApply b p pr.1 0 i
        rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at h1
        rw [h1]
        have hRel0 : (LayerRel K P S χ pr.1).mkQ (layerBasis (b, p, fun _ => b)) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          apply Submodule.subset_span
          exact Or.inl (Or.inr ⟨pr, hpr, le_rfl, b, p, bdO, bdI, hm, hno, fun _ => b, fun _ _ => rfl, rfl⟩)
        rw [hRel0, map_zero]; rfl
      snk_eq := fun pr hpr c q₁ q₂ bdI bdO hm₁ hm₂ => by
        -- Equal covectors iff equal on every basis vector `e pr.1 [sym]`, which span `W pr.1 → K`!
        suffices hAll : ∀ v : LayeredSpace K P S χ pr.1,
            dotProduct (fun i => (vecY c q₁ ᵥ* rectKron (longSegMat matA (fun _ => c) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt)) 1) (i, PUnit.unit)) (e pr.1 v) =
            dotProduct (fun i => (vecY (!c) q₂ ᵥ* rectKron (longSegMat matA (fun _ => !c) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt))
              (powMGen matM matMinv (shortUnitDiff S pr.2 c))) (i, PUnit.unit)) (e pr.1 v) by
          funext ⟨i, ⟨⟩⟩
          have hSingle := hAll ((e pr.1).symm (Pi.single i (1 : K)))
          rw [(e pr.1).apply_symm_apply] at hSingle
          simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hSingle
          exact hSingle
        intro v
        refine Submodule.Quotient.induction_on _ v fun f => ?_
        have hDecomp : f = ∑ sym : LayerSym m S pr.1, f sym • layerBasis sym := by
          funext sym'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, layerBasis]
          rw [Finset.sum_eq_single sym']
          · simp
          · intro s _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact absurd (Finset.mem_univ sym') h
        rw [hDecomp]
        change dotProduct _ (e pr.1 ((LayerRel K P S χ pr.1).mkQ _)) = dotProduct _ (e pr.1 ((LayerRel K P S χ pr.1).mkQ _))
        simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun sym _ => ?_
        congr 1
        have h1 := hSnkApply c q₁ pr.1 0 sym
        have h2 := hSnkApply (!c) q₂ pr.1 (shortUnitDiff S pr.2 c) sym
        rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at h1
        rw [h1, h2]
        have hMove : ProjMove P S
            (sym.1, sym.2.1, c, q₁, (extendLayerSym pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) sym (fun _ => c)).2.2)
            (sym.1, sym.2.1, !c, q₂, (extendLayerSym pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) sym (fun _ => !c)).2.2)
            (shortUnitDiff S pr.2 c) := by
          refine Or.inr (Or.inr ⟨rfl, rfl, rfl, pr, hpr, fun k hk => by simp [extendLayerSym, not_lt.mpr hk], ?_, rfl, bdI, bdO, hm₁, hm₂⟩)
          funext k
          by_cases hk : pr.1.val ≤ k.val
          · simp [extendLayerSym, flipSuffix, hk, not_lt.mpr hk]
          · simp [extendLayerSym, flipSuffix, hk, not_le.mp hk]
        exact hq.1 _ _ _ hMove
      snk_zero := fun pr hpr c q₁ bdI bdO hm hno => by
        suffices hAll : ∀ v : LayeredSpace K P S χ pr.1,
            dotProduct (fun i => (vecY c q₁ ᵥ* rectKron (longSegMat matA (fun _ => c) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt)) 1) (i, PUnit.unit)) (e pr.1 v) = 0 by
          funext ⟨i, ⟨⟩⟩
          have hSingle := hAll ((e pr.1).symm (Pi.single i (1 : K)))
          rw [(e pr.1).apply_symm_apply] at hSingle
          simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hSingle
          exact hSingle
        intro v
        refine Submodule.Quotient.induction_on _ v fun f => ?_
        have hDecomp : f = ∑ sym : LayerSym m S pr.1, f sym • layerBasis sym := by
          funext sym'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, layerBasis]
          rw [Finset.sum_eq_single sym']
          · simp
          · intro s _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact absurd (Finset.mem_univ sym') h
        rw [hDecomp]
        change dotProduct _ (e pr.1 ((LayerRel K P S χ pr.1).mkQ _)) = 0
        simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        apply Finset.sum_eq_zero; intro sym _
        have h1 := hSnkApply c q₁ pr.1 0 sym
        rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at h1
        rw [h1]
        have hMark : WordZeroMark P S
            (sym.1, sym.2.1, c, q₁, (extendLayerSym pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) sym (fun _ => c)).2.2) :=
          Or.inr ⟨pr, hpr, fun k hk => by simp [extendLayerSym, not_lt.mpr hk], bdI, bdO, hm, hno⟩
        rw [hq.2 _ hMark, mul_zero] }
  refine ⟨R, fun j => Fintype.card_fin _, Fintype.card_punit, fun z _ => hPowM z, ?_⟩
  intro b p c y w z
  dsimp only [evalWordState, R]
  simp only [dotProduct, Matrix.mulVec, rectKron, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, hPowM]
  have hRew : (∑ v : W (Fin.last m), vecY c y (v, PUnit.unit) *
      ∑ u : W 0, longSegMat matA w 0 (Fin.last m) (fin_zero_val_le (Fin.last m)) v u * (charPow S χ z : K) * vecX b p (u, PUnit.unit)) =
      (charPow S χ z : K) * dotProduct (fun v => vecY c y (v, PUnit.unit))
        (longSegMat matA w 0 (Fin.last m) (fin_zero_val_le (Fin.last m)) *ᵥ
          e 0 ((LayerRel K P S χ 0).mkQ (layerBasis (b, p, emptyW)))) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by dsimp only [vecX]; ring
  rw [hRew, hSegLin, layeredSegLin_mkQ, hDotY, sinkCovec_mkQ]
  have hExt : (extendLayerSym 0 (Fin.last m) (fin_zero_val_le (Fin.last m)) (b, p, emptyW) w).2.2 = w :=
    funext fun idx => by simp [extendLayerSym]
  rw [hExt]; rfl

/-- Lift a `OneLongRealization K P S` with 1D unit space (`V = PUnit`, scalar unit `(1, χ a)`)
to an actual `HNTensorK K` tensor network on `oneLongThetaInc m r` whose short arms have exact
domains `S.InIdx a, S.OutIdx a` (width `1` on every unit arm!). -/
@[reducible] def layeredDom {m r : ℕ} (W : Fin (m + 1) → Type) (S : ShortPencilShape r) : OneLongLeg m r → Type
  | .longWire k => W k
  | .shortIn a => S.InIdx a
  | .shortOut a => S.OutIdx a

instance instFintypeLayeredDom {m r : ℕ} (W : Fin (m + 1) → Type) [∀ k, Fintype (W k)]
    (S : ShortPencilShape r) : ∀ l, Fintype (layeredDom W S l)
  | .longWire k => inferInstanceAs (Fintype (W k))
  | .shortIn a => inferInstanceAs (Fintype (S.InIdx a))
  | .shortOut a => inferInstanceAs (Fintype (S.OutIdx a))

instance instDecEqLayeredDom {m r : ℕ} (W : Fin (m + 1) → Type) [∀ k, DecidableEq (W k)]
    (S : ShortPencilShape r) : ∀ l, DecidableEq (layeredDom W S l)
  | .longWire k => inferInstanceAs (DecidableEq (W k))
  | .shortIn a => inferInstanceAs (DecidableEq (S.InIdx a))
  | .shortOut a => inferInstanceAs (DecidableEq (S.OutIdx a))

open Classical in
/-- Lift a layered `OneLongRealization` with scalar units `χ` to a genuine tensor network on
`oneLongThetaInc m r`, reusing Part 1's universal contraction bridge! -/
theorem layeredWord_twin_of_readout {K : Type} [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (χ : Fin r → Kˣ)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    {q : WordCtrl m S → K} (hq : ValidGraphReadout P S χ q)
    (hTargetNe : (∑ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
      if IsShortTargetTerm S t.1 t.2.1 t.2.2 then
        (if t.1 then (-1 : K) else 1) * (charPow S χ (shortTargetExp S t.1) : K) *
          q (wordTargetCtrl m S t.1 t.2.1 t.2.2)
      else 0) ≠ 0) :
    ∃ (W : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W k)) (_ : ∀ k, DecidableEq (W k))
      (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K (layeredDom W S) (oneLongThetaInc m r e)),
      (∀ k, Fintype.card (W k) = Module.finrank K (LayeredSpace K P S χ k)) ∧
      SeparatesOneLong K P (layeredDom W S) T₀ T₁ := by
  classical
  rcases layeredWord_realization_of_readout P S χ hq with ⟨R, hCardW, hCardV, hPowR, hEval⟩
  rcases (Fintype.card_pos_iff.mp (by omega) : Nonempty R.V) with ⟨v0⟩
  have hVuniq : ∀ v : R.V, v = v0 := fun v =>
    (Fintype.card_le_one_iff.mp (le_of_eq hCardV)) v v0
  let T : Bool → ∀ e : OneLongSite m r, HNTensorK K (layeredDom R.W S) (oneLongThetaInc m r e) :=
    fun b e => match e with
    | .src => fun x => R.X b (fun a => x ⟨.shortIn a, by simp [oneLongThetaInc]⟩)
        (x ⟨.longWire 0, by simp [oneLongThetaInc]⟩, v0)
    | .snk => fun x => R.Y b (fun a => x ⟨.shortOut a, by simp [oneLongThetaInc]⟩)
        (x ⟨.longWire (Fin.last m), by simp [oneLongThetaInc]⟩, v0)
    | .long j => fun x => R.A b j
        (x ⟨.longWire j.succ, by simp [oneLongThetaInc]⟩)
        (x ⟨.longWire j.castSucc, by simp [oneLongThetaInc]⟩)
    | .short a => fun x =>
        if S.mapArm b a (x ⟨.shortIn a, by simp [oneLongThetaInc]⟩) =
            some (x ⟨.shortOut a, by simp [oneLongThetaInc]⟩) then
          if b = true ∧ S.isUnit a = true then (χ a : K) else 1
        else 0
  have hExtLong : ∀ b j, extractLongMat (T b) j = R.A b j := fun b j => by
    ext v u
    have hne : (OneLongLeg.longWire j.succ : OneLongLeg m r) ≠ .longWire j.castSucc := fun h => by
      have hv := congrArg (fun l => match l with | .longWire t => t.val | _ => 0) h; simp at hv
    simp [extractLongMat, T, mkLongEdgeAssign, hne]
  have hExtSrc : ∀ b p, extractSrcVec (T b) p = fun w => R.X b p (w, v0) := fun _ _ => rfl
  have hExtSnk : ∀ b q', extractSnkVec (T b) q' = fun w => R.Y b q' (w, v0) := fun _ _ => rfl
  have hExtShort : ∀ b a y x, extractShortMat (T b) a y x =
      if S.mapArm b a x = some y then (if b = true ∧ S.isUnit a = true then (χ a : K) else 1) else 0 := by
    intro b a y x; simp [extractShortMat, T, mkShortEdgeAssign]
  have hLongProdEq : ∀ b i j hij,
      longProd (W := R.W) (extractLongMat (T b)) i j hij = longSegMat R.A (fun _ => b) i j hij := by
    intro b i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have hEq : j = i := Fin.ext (by omega)
      subst hEq; rw [longProd_self, longSegMat_self]
    | succ d ih =>
      have hjPos : 0 < j.val := by omega
      obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
        ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩
      have hik : i.val ≤ k.castSucc.val := by simp at hd ⊢; omega
      rw [longProd_succ _ i k hik, longSegMat_succ _ _ i k hik, hExtLong, ih k.castSucc hik (by simp at hd ⊢; omega)]
  have hShortProdU : ∀ (b : Bool) (U : Finset (Fin r))
      (bdO : ∀ a : ↥U, S.OutIdx a.val) (pU : ∀ a : ↥U, S.InIdx a.val),
      (∏ a : ↥U, extractShortMat (T b) a.val (bdO a) (pU a)) =
        if ∀ a : ↥U, S.mapArm b a.val (pU a) = some (bdO a) then
          if b then (charPow S χ (shortUnitInd S U) : K) else 1
        else 0 := by
    intro b U bdO pU
    by_cases hAll : ∀ a : ↥U, S.mapArm b a.val (pU a) = some (bdO a)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hAll h)]
      trans (∏ a : ↥U, if b = true ∧ S.isUnit a.val = true then (χ a.val : K) else 1)
      · refine Finset.prod_congr rfl fun a _ => by rw [hExtShort]; simp [hAll a]
      · cases b with
        | false => simp
        | true =>
          simp only [true_and]
          unfold charPow shortUnitInd
          rw [units_val_prod, Finset.prod_coe_sort U (fun a => if S.isUnit a = true then (χ a : K) else 1)]
          trans (∏ a ∈ U, Units.val (if S.isUnit a = true then (χ a) ^ (if a ∈ U ∧ S.isUnit a = true then (1 : ℤ) else 0) else (1 : Kˣ)))
          · refine Finset.prod_congr rfl fun a ha => ?_
            by_cases hu : S.isUnit a = true <;> simp [ha, hu]
          · exact Finset.prod_subset (Finset.subset_univ U) fun a _ ha => by
              by_cases hu : S.isUnit a = true <;> simp [ha, hu]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hAll)]
      push Not at hAll; rcases hAll with ⟨a₀, ha₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by rw [hExtShort]; simp [ha₀])
  have hShortProdSnk : ∀ (b : Bool) (U : Finset (Fin r))
      (bdI : ∀ a : ↥U, S.InIdx a.val) (qU : ∀ a : ↥U, S.OutIdx a.val),
      (∏ a : ↥U, extractShortMat (T b) a.val (qU a) (bdI a)) =
        if ∀ a : ↥U, S.mapArm b a.val (bdI a) = some (qU a) then
          if b then (charPow S χ (shortUnitInd S U) : K) else 1
        else 0 := by
    intro b U bdI qU
    by_cases hAll : ∀ a : ↥U, S.mapArm b a.val (bdI a) = some (qU a)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hAll h)]
      trans (∏ a : ↥U, if b = true ∧ S.isUnit a.val = true then (χ a.val : K) else 1)
      · refine Finset.prod_congr rfl fun a _ => by rw [hExtShort]; simp [hAll a]
      · cases b with
        | false => simp
        | true =>
          simp only [true_and]
          unfold charPow shortUnitInd
          rw [units_val_prod, Finset.prod_coe_sort U (fun a => if S.isUnit a = true then (χ a : K) else 1)]
          trans (∏ a ∈ U, Units.val (if S.isUnit a = true then (χ a) ^ (if a ∈ U ∧ S.isUnit a = true then (1 : ℤ) else 0) else (1 : Kˣ)))
          · refine Finset.prod_congr rfl fun a ha => ?_
            by_cases hu : S.isUnit a = true <;> simp [ha, hu]
          · exact Finset.prod_subset (Finset.subset_univ U) fun a _ ha => by
              by_cases hu : S.isUnit a = true <;> simp [ha, hu]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hAll)]
      push Not at hAll; rcases hAll with ⟨a₀, ha₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by rw [hExtShort]; simp [ha₀])
  have hPrefR : ∀ (b : Bool) (j : Fin (m + 1)) (p : ShortSrcIdx S) (z : Fin r → ℤ) (w : R.W j),
      (rectKron (longSegMat R.A (fun _ => b) 0 j (fin_zero_val_le j)) (powMGen R.M R.Minv z) *ᵥ R.X b p) (w, v0) =
        (charPow S χ z : K) * prefixVec (T b) j p w := by
    intro b j p z w
    unfold prefixVec
    rw [hLongProdEq, hExtSrc]
    simp only [Matrix.mulVec, dotProduct, rectKron, Matrix.of_apply, Fintype.sum_prod_type]
    have hVSum : ∀ u : R.W 0,
        (∑ v : R.V, longSegMat R.A (fun _ => b) 0 j (fin_zero_val_le j) w u *
          powMGen R.M R.Minv z v0 v * R.X b p (u, v)) =
        (charPow S χ z : K) * (longSegMat R.A (fun _ => b) 0 j (fin_zero_val_le j) w u * R.X b p (u, v0)) := by
      intro u
      rw [Finset.sum_eq_single v0]
      · rw [hPowR z v0]; ring
      · intro v _ hne; exact absurd (hVuniq v) hne
      · intro h; exact absurd (Finset.mem_univ v0) h
    simp_rw [hVSum, ← Finset.mul_sum]
  have hSuffR : ∀ (c : Bool) (j : Fin (m + 1)) (q' : ShortSnkIdx S) (z : Fin r → ℤ) (w : R.W j),
      (R.Y c q' ᵥ* rectKron (longSegMat R.A (fun _ => c) j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt))
        (powMGen R.M R.Minv z)) (w, v0) =
        (charPow S χ z : K) * suffixVec (T c) j q' w := by
    intro c j q' z w
    unfold suffixVec
    rw [hLongProdEq, hExtSnk]
    simp only [Matrix.vecMul, dotProduct, rectKron, Matrix.of_apply, Fintype.sum_prod_type]
    have hVSum : ∀ u : R.W (Fin.last m),
        (∑ v : R.V, R.Y c q' (u, v) *
          (longSegMat R.A (fun _ => c) j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) u w *
            powMGen R.M R.Minv z v v0)) =
        (charPow S χ z : K) * (R.Y c q' (u, v0) *
          longSegMat R.A (fun _ => c) j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) u w) := by
      intro u
      rw [Finset.sum_eq_single v0]
      · rw [hPowR z v0]; ring
      · intro v _ hne; exact absurd (hVuniq v) hne
      · intro h; exact absurd (Finset.mem_univ v0) h
    simp_rw [hVSum, ← Finset.mul_sum]
  refine ⟨R.W, inferInstance, inferInstance, T false, T true, hCardW, ?_, ?_⟩
  · -- Agreement on every premise in `P.toPremSet`!
    intro A hA
    unfold OneLongSeparateTheta.toPremSet at hA
    rcases Finset.mem_union.mp hA with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · -- Long-arm interval premise
          rcases Finset.mem_image.mp h1 with ⟨iv, hiv, rfl⟩
          have hlt := P.intervals_lt iv hiv
          have hBd := boundaryLegs_longInterval (r := r) hlt
          funext x
          rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
              eval_longInterval_eq (T false) iv.1 iv.2 hlt, eval_longInterval_eq (T true) iv.1 iv.2 hlt,
              hLongProdEq, hLongProdEq, R.iv_eq iv hiv]
        · -- Fixed short-arm singleton premise
          rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
          have hFix := S.fixed_spec a (hFixedShort a (Finset.mem_filter.mp ha).2)
          have hBd := boundaryLegs_shortSingleton (m := m) a
          funext x
          rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
              eval_shortSingleton_eq, eval_shortSingleton_eq, hExtShort, hExtShort, hFix.2, hFix.1]
          simp
      · -- Source-prefix premise
        rcases Finset.mem_image.mp h3 with ⟨pr, hpr, rfl⟩
        have hBd := boundaryLegs_srcPrefix (r := r) pr.1 pr.2
        funext x
        rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
            eval_srcPrefix_eq, eval_srcPrefix_eq]
        let x' := castLeg hBd x
        let w : R.W pr.1 := x' ⟨.longWire pr.1, by simp⟩
        let bdO : LegAssign S.OutIdx pr.2 := fun a => x' ⟨.shortOut a.val, by simp [a.2]⟩
        let bdI : LegAssign S.InIdx (Finset.univ \ pr.2) :=
          fun a => x' ⟨.shortIn a.val, by simp [Finset.mem_sdiff.mp a.2]⟩
        let pEmb (pU : ∀ a : ↥pr.2, S.InIdx a.val) : ShortSrcIdx S :=
          fun a => if h : a ∈ pr.2 then pU ⟨a, h⟩ else bdI ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩
        have hpMatchIff : ∀ (b : Bool) (pU : ∀ a : ↥pr.2, S.InIdx a.val),
            (∀ a : ↥pr.2, S.mapArm b a.val (pU a) = some (bdO a)) ↔
              ShortSrcMatches S pr.2 b (pEmb pU) bdO bdI := by
          intro b pU; unfold ShortSrcMatches
          exact ⟨fun h => ⟨fun a => by simpa [pEmb, a.2] using h a,
              fun a => by have hn : a.val ∉ pr.2 := (Finset.mem_sdiff.mp a.2).2; simp [pEmb, hn]⟩,
            fun h a => by simpa [pEmb, a.2] using h.1 a⟩
        have hEvalSide : ∀ b : Bool,
            srcSlice (T b) pr.1 pr.2 bdO bdI w =
              ∑ pU : (∀ a : ↥pr.2, S.InIdx a.val),
                if ShortSrcMatches S pr.2 b (pEmb pU) bdO bdI then
                  (if b then (charPow S χ (shortUnitInd S pr.2) : K) else 1) * prefixVec (T b) pr.1 (pEmb pU) w
                else 0 := by
          intro b; unfold srcSlice
          refine Finset.sum_congr rfl fun pU _ => ?_
          rw [hShortProdU b pr.2 bdO pU]
          by_cases hm : ShortSrcMatches S pr.2 b (pEmb pU) bdO bdI
          · have hm' := (hpMatchIff b pU).mpr hm
            simp [hm, hm', pEmb]
          · have hm' : ¬ (∀ a : ↥pr.2, S.mapArm b a.val (pU a) = some (bdO a)) :=
              fun h => hm ((hpMatchIff b pU).mp h)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hm),
              ite_eq_right_iff.mpr (fun h => absurd h hm'), zero_mul]
        change srcSlice (T false) pr.1 pr.2 bdO bdI w = srcSlice (T true) pr.1 pr.2 bdO bdI w
        rw [hEvalSide false, hEvalSide true]
        by_cases h0 : ∃ p₀ : ShortSrcIdx S, ShortSrcMatches S pr.2 false p₀ bdO bdI
        · rcases h0 with ⟨p₀, hp₀⟩
          let pU₀ : ∀ a : ↥pr.2, S.InIdx a.val := fun a => p₀ a.val
          have hp₀Eq : pEmb pU₀ = p₀ := funext fun a => by
            by_cases ha : a ∈ pr.2
            · simp [pEmb, pU₀, ha]
            · simp [pEmb, ha, hp₀.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩]
          have hpU₀M : ShortSrcMatches S pr.2 false (pEmb pU₀) bdO bdI := hp₀Eq.symm ▸ hp₀
          by_cases h1 : ∃ p₁ : ShortSrcIdx S, ShortSrcMatches S pr.2 true p₁ bdO bdI
          · rcases h1 with ⟨p₁, hp₁⟩
            let pU₁ : ∀ a : ↥pr.2, S.InIdx a.val := fun a => p₁ a.val
            have hp₁Eq : pEmb pU₁ = p₁ := funext fun a => by
              by_cases ha : a ∈ pr.2
              · simp [pEmb, pU₁, ha]
              · simp [pEmb, ha, hp₁.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩]
            have hpU₁M : ShortSrcMatches S pr.2 true (pEmb pU₁) bdO bdI := hp₁Eq.symm ▸ hp₁
            rw [Finset.sum_eq_single pU₀, Finset.sum_eq_single pU₁]
            · simp only [hp₀Eq, hp₁Eq, hp₀, hp₁, ↓reduceIte, Bool.false_eq_true, one_mul]
              have hReq := congrFun (R.src_eq pr hpr false p₀ p₁ bdO bdI hp₀ hp₁) (w, v0)
              have hL := hPrefR false pr.1 p₀ 0 w
              have hR := hPrefR true pr.1 p₁ (shortUnitDiff S pr.2 false) w
              rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at hL
              simp only [shortUnitDiff, Bool.false_eq_true, ↓reduceIte] at hR
              rw [← hL, ← hR]; exact hReq
            · intro pU _ hne
              have hNot : ¬ ShortSrcMatches S pr.2 true (pEmb pU) bdO bdI := fun h => hne (funext fun a => by
                have := congrFun (h.unique hpU₁M) a.val; simpa [pEmb, a.2] using this)
              simp [hNot]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro pU _ hne
              have hNot : ¬ ShortSrcMatches S pr.2 false (pEmb pU) bdO bdI := fun h => hne (funext fun a => by
                have := congrFun (h.unique hpU₀M) a.val; simpa [pEmb, a.2] using this)
              simp [hNot]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single pU₀]
            · simp only [hp₀Eq, hp₀, ↓reduceIte, Bool.false_eq_true, one_mul]
              have hReq := congrFun (R.src_zero pr hpr false p₀ bdO bdI hp₀ h1) (w, v0)
              have hL := hPrefR false pr.1 p₀ 0 w
              rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at hL
              rw [← hL, hReq, Pi.zero_apply]; symm; apply Finset.sum_eq_zero; intro pU _
              simp [show ¬ ShortSrcMatches S pr.2 true (pEmb pU) bdO bdI from fun h => h1 ⟨_, h⟩]
            · intro pU _ hne
              have hNot : ¬ ShortSrcMatches S pr.2 false (pEmb pU) bdO bdI := fun h => hne (funext fun a => by
                have := congrFun (h.unique hpU₀M) a.val; simpa [pEmb, a.2] using this)
              simp [hNot]
            · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases h1 : ∃ p₁ : ShortSrcIdx S, ShortSrcMatches S pr.2 true p₁ bdO bdI
          · rcases h1 with ⟨p₁, hp₁⟩
            let pU₁ : ∀ a : ↥pr.2, S.InIdx a.val := fun a => p₁ a.val
            have hp₁Eq : pEmb pU₁ = p₁ := funext fun a => by
              by_cases ha : a ∈ pr.2
              · simp [pEmb, pU₁, ha]
              · simp [pEmb, ha, hp₁.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩]
            have hpU₁M : ShortSrcMatches S pr.2 true (pEmb pU₁) bdO bdI := hp₁Eq.symm ▸ hp₁
            symm; rw [Finset.sum_eq_single pU₁]
            · simp only [hp₁Eq, hp₁, ↓reduceIte]
              have hReq := congrFun (R.src_zero pr hpr true p₁ bdO bdI hp₁ (by simpa using h0)) (w, v0)
              have hR := hPrefR true pr.1 p₁ 0 w
              rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at hR
              rw [← hR, hReq, Pi.zero_apply, mul_zero]; symm; apply Finset.sum_eq_zero; intro pU _
              simp [show ¬ ShortSrcMatches S pr.2 false (pEmb pU) bdO bdI from fun h => h0 ⟨_, h⟩]
            · intro pU _ hne
              have hNot : ¬ ShortSrcMatches S pr.2 true (pEmb pU) bdO bdI := fun h => hne (funext fun a => by
                have := congrFun (h.unique hpU₁M) a.val; simpa [pEmb, a.2] using this)
              simp [hNot]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero (fun pU _ => by simp [show ¬ ShortSrcMatches S pr.2 false (pEmb pU) bdO bdI from fun h => h0 ⟨_, h⟩]),
                Finset.sum_eq_zero (fun pU _ => by simp [show ¬ ShortSrcMatches S pr.2 true (pEmb pU) bdO bdI from fun h => h1 ⟨_, h⟩])]
    · -- Sink-suffix premise
      rcases Finset.mem_image.mp h4 with ⟨pr, hpr, rfl⟩
      have hBd := boundaryLegs_snkSuffix (r := r) pr.1 pr.2
      funext x
      rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
          eval_snkSuffix_eq, eval_snkSuffix_eq]
      let x' := castLeg hBd x
      let w : R.W pr.1 := x' ⟨.longWire pr.1, by simp⟩
      let bdI : LegAssign S.InIdx pr.2 := fun a => x' ⟨.shortIn a.val, by simp [a.2]⟩
      let bdO : LegAssign S.OutIdx (Finset.univ \ pr.2) :=
        fun a => x' ⟨.shortOut a.val, by simp [Finset.mem_sdiff.mp a.2]⟩
      let qEmb (qU : ∀ a : ↥pr.2, S.OutIdx a.val) : ShortSnkIdx S :=
        fun a => if h : a ∈ pr.2 then qU ⟨a, h⟩ else bdO ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩
      have hqMatchIff : ∀ (c : Bool) (qU : ∀ a : ↥pr.2, S.OutIdx a.val),
          (∀ a : ↥pr.2, S.mapArm c a.val (bdI a) = some (qU a)) ↔
            ShortSnkMatches S pr.2 c (qEmb qU) bdI bdO := by
        intro c qU; unfold ShortSnkMatches
        exact ⟨fun h => ⟨fun a => by simpa [qEmb, a.2] using h a,
            fun a => by have hn : a.val ∉ pr.2 := (Finset.mem_sdiff.mp a.2).2; simp [qEmb, hn]⟩,
          fun h a => by simpa [qEmb, a.2] using h.1 a⟩
      have hEvalSide : ∀ c : Bool,
          snkSlice (T c) pr.1 pr.2 bdI bdO w =
            ∑ qU : (∀ a : ↥pr.2, S.OutIdx a.val),
              if ShortSnkMatches S pr.2 c (qEmb qU) bdI bdO then
                (if c then (charPow S χ (shortUnitInd S pr.2) : K) else 1) * suffixVec (T c) pr.1 (qEmb qU) w
              else 0 := by
        intro c; unfold snkSlice
        refine Finset.sum_congr rfl fun qU _ => ?_
        rw [hShortProdSnk c pr.2 bdI qU]
        by_cases hm : ShortSnkMatches S pr.2 c (qEmb qU) bdI bdO
        · have hm' := (hqMatchIff c qU).mpr hm
          simp [hm, hm', qEmb]
        · have hm' : ¬ (∀ a : ↥pr.2, S.mapArm c a.val (bdI a) = some (qU a)) :=
            fun h => hm ((hqMatchIff c qU).mp h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hm),
              ite_eq_right_iff.mpr (fun h => absurd h hm'), zero_mul]
      change snkSlice (T false) pr.1 pr.2 bdI bdO w = snkSlice (T true) pr.1 pr.2 bdI bdO w
      rw [hEvalSide false, hEvalSide true]
      by_cases h0 : ∃ q₀ : ShortSnkIdx S, ShortSnkMatches S pr.2 false q₀ bdI bdO
      · rcases h0 with ⟨q₀, hq₀⟩
        let qU₀ : ∀ a : ↥pr.2, S.OutIdx a.val := fun a => q₀ a.val
        have hq₀Eq : qEmb qU₀ = q₀ := funext fun a => by
          by_cases ha : a ∈ pr.2
          · simp [qEmb, qU₀, ha]
          · simp [qEmb, ha, hq₀.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩]
        have hqU₀M : ShortSnkMatches S pr.2 false (qEmb qU₀) bdI bdO := hq₀Eq.symm ▸ hq₀
        by_cases h1 : ∃ q₁ : ShortSnkIdx S, ShortSnkMatches S pr.2 true q₁ bdI bdO
        · rcases h1 with ⟨q₁, hq₁⟩
          let qU₁ : ∀ a : ↥pr.2, S.OutIdx a.val := fun a => q₁ a.val
          have hq₁Eq : qEmb qU₁ = q₁ := funext fun a => by
            by_cases ha : a ∈ pr.2
            · simp [qEmb, qU₁, ha]
            · simp [qEmb, ha, hq₁.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩]
          have hqU₁M : ShortSnkMatches S pr.2 true (qEmb qU₁) bdI bdO := hq₁Eq.symm ▸ hq₁
          rw [Finset.sum_eq_single qU₀, Finset.sum_eq_single qU₁]
          · simp only [hq₀Eq, hq₁Eq, hq₀, hq₁, ↓reduceIte, Bool.false_eq_true, one_mul]
            have hReq := congrFun (R.snk_eq pr hpr false q₀ q₁ bdI bdO hq₀ hq₁) (w, v0)
            have hL := hSuffR false pr.1 q₀ 0 w
            have hR := hSuffR true pr.1 q₁ (shortUnitDiff S pr.2 false) w
            rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at hL
            simp only [shortUnitDiff, Bool.false_eq_true, ↓reduceIte] at hR
            rw [← hL, ← hR]; exact hReq
          · intro qU _ hne
            have hNot : ¬ ShortSnkMatches S pr.2 true (qEmb qU) bdI bdO := fun h => hne (funext fun a => by
              have := congrFun (h.unique hqU₁M) a.val; simpa [qEmb, a.2] using this)
            simp [hNot]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro qU _ hne
            have hNot : ¬ ShortSnkMatches S pr.2 false (qEmb qU) bdI bdO := fun h => hne (funext fun a => by
              have := congrFun (h.unique hqU₀M) a.val; simpa [qEmb, a.2] using this)
            simp [hNot]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single qU₀]
          · simp only [hq₀Eq, hq₀, ↓reduceIte, Bool.false_eq_true, one_mul]
            have hReq := congrFun (R.snk_zero pr hpr false q₀ bdI bdO hq₀ h1) (w, v0)
            have hL := hSuffR false pr.1 q₀ 0 w
            rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at hL
            rw [← hL, hReq, Pi.zero_apply]; symm; apply Finset.sum_eq_zero; intro qU _
            simp [show ¬ ShortSnkMatches S pr.2 true (qEmb qU) bdI bdO from fun h => h1 ⟨_, h⟩]
          · intro qU _ hne
            have hNot : ¬ ShortSnkMatches S pr.2 false (qEmb qU) bdI bdO := fun h => hne (funext fun a => by
              have := congrFun (h.unique hqU₀M) a.val; simpa [qEmb, a.2] using this)
            simp [hNot]
          · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h1 : ∃ q₁ : ShortSnkIdx S, ShortSnkMatches S pr.2 true q₁ bdI bdO
        · rcases h1 with ⟨q₁, hq₁⟩
          let qU₁ : ∀ a : ↥pr.2, S.OutIdx a.val := fun a => q₁ a.val
          have hq₁Eq : qEmb qU₁ = q₁ := funext fun a => by
            by_cases ha : a ∈ pr.2
            · simp [qEmb, qU₁, ha]
            · simp [qEmb, ha, hq₁.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩]
          have hqU₁M : ShortSnkMatches S pr.2 true (qEmb qU₁) bdI bdO := hq₁Eq.symm ▸ hq₁
          symm; rw [Finset.sum_eq_single qU₁]
          · simp only [hq₁Eq, hq₁, ↓reduceIte]
            have hReq := congrFun (R.snk_zero pr hpr true q₁ bdI bdO hq₁ (by simpa using h0)) (w, v0)
            have hR := hSuffR true pr.1 q₁ 0 w
            rw [powMGen_zero, charPow_zero, Units.val_one, one_mul] at hR
            rw [← hR, hReq, Pi.zero_apply, mul_zero]; symm; apply Finset.sum_eq_zero; intro qU _
            simp [show ¬ ShortSnkMatches S pr.2 false (qEmb qU) bdI bdO from fun h => h0 ⟨_, h⟩]
          · intro qU _ hne
            have hNot : ¬ ShortSnkMatches S pr.2 true (qEmb qU) bdI bdO := fun h => hne (funext fun a => by
              have := congrFun (h.unique hqU₁M) a.val; simpa [qEmb, a.2] using this)
            simp [hNot]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero (fun qU _ => by simp [show ¬ ShortSnkMatches S pr.2 false (qEmb qU) bdI bdO from fun h => h0 ⟨_, h⟩]),
              Finset.sum_eq_zero (fun qU _ => by simp [show ¬ ShortSnkMatches S pr.2 true (qEmb qU) bdI bdO from fun h => h1 ⟨_, h⟩])]
  · -- Full target separation!
    intro hEq
    have hValEq := congrFun hEq emptyLegAssign
    have hWorld : ∀ b : Bool,
        evalFullTNK (oneLongThetaInc m r) (T b) ∅ emptyLegAssign =
          ∑ p : ShortSrcIdx S, ∑ y : ShortSnkIdx S,
            if IsShortTargetTerm S b p y then
              (charPow S χ (shortTargetExp S b) : K) * q (wordTargetCtrl m S b p y)
            else 0 := by
      intro b
      rw [eval_fullTN_eq]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => ?_
      have hProdAll : (∏ a : Fin r, extractShortMat (T b) a (y a) (p a)) =
          if IsShortTargetTerm S b p y then (charPow S χ (shortTargetExp S b) : K) else 0 := by
        have hU := hShortProdU b Finset.univ (fun a => y a.val) (fun a => p a.val)
        let eU : Fin r ≃ ↥(Finset.univ : Finset (Fin r)) :=
          { toFun := fun a => ⟨a, Finset.mem_univ a⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eU] at hU
        change (∏ i : Fin r, extractShortMat (T b) (eU i).val (y (eU i).val) (p (eU i).val)) = _
        rw [hU]
        by_cases ht : IsShortTargetTerm S b p y
        · have hAll : ∀ a : ↥(Finset.univ : Finset (Fin r)), S.mapArm b a.val (p a.val) = some (y a.val) :=
            fun a => ht a.val
          simp only [ht, hAll, ↓reduceIte]
          cases b <;> simp [shortTargetExp, charPow_zero]
        · have hNot : ¬ (∀ a : ↥(Finset.univ : Finset (Fin r)), S.mapArm b a.val (p a.val) = some (y a.val)) :=
            fun h => ht (fun a => h ⟨a, Finset.mem_univ a⟩)
          rw [ite_eq_right_iff.mpr (fun h => absurd h ht),
              ite_eq_right_iff.mpr (fun h => absurd h hNot)]
      rw [hProdAll]
      by_cases ht : IsShortTargetTerm S b p y
      · simp only [ht, ↓reduceIte]
        have hDot : (charPow S χ (shortTargetExp S b) : K) *
            dotProduct (extractSnkVec (T b) y) (prefixVec (T b) (Fin.last m) p) =
            evalWordState R (wordTargetState m S b p y) := by
          dsimp only [evalWordState, wordTargetState, wordTargetCtrl]
          simp only [dotProduct, Fintype.sum_prod_type]
          have hSumV : ∀ w : R.W (Fin.last m),
              (∑ v : R.V, R.Y b y (w, v) *
                (rectKron (longSegMat R.A (fun _ => b) 0 (Fin.last m) (fin_zero_val_le (Fin.last m)))
                  (powMGen R.M R.Minv (shortTargetExp S b)) *ᵥ R.X b p) (w, v)) =
              (charPow S χ (shortTargetExp S b) : K) *
                (extractSnkVec (T b) y w * prefixVec (T b) (Fin.last m) p w) := by
            intro w
            rw [Finset.sum_eq_single v0]
            · rw [hPrefR b (Fin.last m) p (shortTargetExp S b) w, hExtSnk]; ring
            · intro v _ hne; exact absurd (hVuniq v) hne
            · intro h; exact absurd (Finset.mem_univ v0) h
          simp_rw [hSumV, ← Finset.mul_sum]
        rw [hDot, hEval]; rfl
      · simp [ht]
    apply hTargetNe
    have hDiff : (∑ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
        if IsShortTargetTerm S t.1 t.2.1 t.2.2 then
          (if t.1 then (-1 : K) else 1) * (charPow S χ (shortTargetExp S t.1) : K) *
            q (wordTargetCtrl m S t.1 t.2.1 t.2.2)
        else 0) =
      evalFullTNK (oneLongThetaInc m r) (T false) ∅ emptyLegAssign -
        evalFullTNK (oneLongThetaInc m r) (T true) ∅ emptyLegAssign := by
      rw [hWorld false, hWorld true, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      simp_rw [Fintype.sum_prod_type]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
      have hNeg : (∑ p : ShortSrcIdx S, ∑ y : ShortSnkIdx S,
          if IsShortTargetTerm S true p y then
            -((charPow S χ (shortTargetExp S true) : K) * q (wordTargetCtrl m S true p y))
          else 0) =
        -(∑ p : ShortSrcIdx S, ∑ y : ShortSnkIdx S,
          if IsShortTargetTerm S true p y then
            (charPow S χ (shortTargetExp S true) : K) * q (wordTargetCtrl m S true p y)
          else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
      rw [hNeg, ← sub_eq_add_neg]
    rw [hDiff, hValEq, sub_self]

/-! ### Self-Contained Character Detection over `[Field K] [CharZero K] [IsAlgClosed K]` -/

private lemma exists_pow_eq_units {K : Type*} [Field K] [IsAlgClosed K]
    (c : Kˣ) {m : ℕ} (hm : 0 < m) : ∃ ζ : Kˣ, ζ ^ m = c := by
  let p : Polynomial K := Polynomial.X ^ m - Polynomial.C (c : K)
  have hpNat : p.natDegree = m := by
    dsimp only [p]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]; exact hm
  have hpDeg : p.degree ≠ 0 := fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  rcases IsAlgClosed.exists_root p hpDeg with ⟨ζ, hζ⟩
  have hPow : ζ ^ m = (c : K) := by
    have hEv : Polynomial.eval ζ p = 0 := hζ
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hEv
    exact sub_eq_zero.mp hEv
  have hζNe : ζ ≠ 0 := fun h0 => c.ne_zero (by rw [← hPow, h0, zero_pow (by omega)])
  exact ⟨Units.mk0 ζ hζNe, Units.ext (by simpa using hPow)⟩

private lemma exists_prime_root_of_unity {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} (hp : Nat.Prime p) : ∃ ζ : Kˣ, ζ ^ p = 1 ∧ ζ ≠ 1 := by
  let f : Polynomial K := ∑ j ∈ Finset.range p, Polynomial.X ^ j
  have hfNat : f.natDegree = p - 1 := by
    have hP1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hp.one_lt)).symm
    have hSplit : f = (∑ j ∈ Finset.range (p - 1), Polynomial.X ^ j) + Polynomial.X ^ (p - 1) := by
      dsimp only [f]; conv_lhs => rw [hP1]; exact Finset.sum_range_succ _ _
    rw [hSplit, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (p - 1)
    · rw [Polynomial.natDegree_X_pow]
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      change (Finset.range (p - 1)).sup (fun j => (Polynomial.X ^ j : Polynomial K).natDegree) < p - 1
      rw [Finset.sup_lt_iff (show (⊥ : ℕ) < p - 1 by change 0 < p - 1; have := hp.two_le; omega)]
      intro j hj; rw [Polynomial.natDegree_X_pow]; exact Finset.mem_range.mp hj
  have hfDeg : f.degree ≠ 0 := fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have := hp.two_le; omega
  rcases IsAlgClosed.exists_root f hfDeg with ⟨ζ, hζ⟩
  have hζNe1 : ζ ≠ 1 := fun h1 => by
    have hEv : Polynomial.eval 1 f = 0 := h1 ▸ hζ
    dsimp only [f] at hEv
    rw [← Polynomial.coe_evalRingHom, map_sum] at hEv
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hEv
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp.pos)) hEv
  have hζPow : ζ ^ p = 1 := by
    have hMul : (ζ - 1) * Polynomial.eval ζ f = ζ ^ p - 1 := by
      dsimp only [f]; rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_geom_sum ζ p
    exact sub_eq_zero.mp (by rw [← hMul, hζ, mul_zero])
  have hζNe0 : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow (Nat.ne_of_gt hp.pos)] at hζPow; exact zero_ne_one hζPow
  exact ⟨Units.mk0 ζ hζNe0, Units.ext (by simpa using hζPow), fun h => hζNe1 (congrArg Units.val h)⟩

private lemma finChar_extend_one {K G : Type*} [Field K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (H : Subgroup G) (χ : H →* Kˣ) (g : G) :
    ∃ χ' : (H ⊔ Subgroup.zpowers g : Subgroup G) →* Kˣ,
      ∀ h : H, χ' ⟨h.val, Subgroup.mem_sup_left h.2⟩ = χ h := by
  classical
  have hEx : ∃ n : ℕ, 0 < n ∧ g ^ n ∈ H :=
    ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; exact H.one_mem⟩
  let m := Nat.find hEx
  have hmPos : 0 < m := (Nat.find_spec hEx).1
  have hmMem : g ^ m ∈ H := (Nat.find_spec hEx).2
  have hmMin : ∀ k : ℕ, 0 < k → k < m → g ^ k ∉ H := fun k hk hlt hMem =>
    Nat.find_min hEx hlt ⟨hk, hMem⟩
  rcases exists_pow_eq_units (χ ⟨g ^ m, hmMem⟩) hmPos with ⟨ζ, hζPow⟩
  have hMemRep : ∀ x : (H ⊔ Subgroup.zpowers g : Subgroup G),
      ∃ h : H, ∃ k : ℤ, h.val * g ^ k = x.val := by
    intro x
    rcases Subgroup.mem_sup.mp x.2 with ⟨a, ha, b, hb, hEq⟩
    rcases Subgroup.mem_zpowers_iff.mp hb with ⟨k, rfl⟩
    exact ⟨⟨a, ha⟩, k, hEq⟩
  have hWD : ∀ {h₁ h₂ : H} {k₁ k₂ : ℤ}, h₁.val * g ^ k₁ = h₂.val * g ^ k₂ →
      χ h₁ * ζ ^ k₁ = χ h₂ * ζ ^ k₂ := by
    intro h₁ h₂ k₁ k₂ hEq
    have hgMem : g ^ (k₁ - k₂) ∈ H := by
      have hG : g ^ (k₁ - k₂) = h₁.val⁻¹ * h₂.val := by
        rw [zpow_sub]
        calc g ^ k₁ * (g ^ k₂)⁻¹ = h₁.val⁻¹ * (h₁.val * g ^ k₁) * (g ^ k₂)⁻¹ := by group
          _ = h₁.val⁻¹ * (h₂.val * g ^ k₂) * (g ^ k₂)⁻¹ := by rw [hEq]
          _ = h₁.val⁻¹ * h₂.val := by group
      rw [hG]; exact H.mul_mem (H.inv_mem h₁.2) h₂.2
    have hDvd : (m : ℤ) ∣ (k₁ - k₂) := by
      set q := (k₁ - k₂) / (m : ℤ)
      set r := (k₁ - k₂) % (m : ℤ)
      have hrNonneg : 0 ≤ r := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hmPos))
      have hrLt : r < (m : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hmPos)
      have hDivEq : (m : ℤ) * q + r = k₁ - k₂ := Int.mul_ediv_add_emod _ _
      have hrMem : g ^ r.toNat ∈ H := by
        have hEqR : g ^ r.toNat = g ^ (k₁ - k₂) * ((g ^ m) ^ q)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hrNonneg, ← hDivEq, zpow_add, ← zpow_natCast g m,
              ← zpow_mul]; group
        rw [hEqR]; exact H.mul_mem hgMem (H.inv_mem (H.zpow_mem hmMem q))
      have hr0 : r.toNat = 0 := by
        by_contra hne
        exact hmMin r.toNat (Nat.pos_of_ne_zero hne) (by omega) hrMem
      have hrZ : r = 0 := by omega
      exact ⟨q, by omega⟩
    rcases hDvd with ⟨q, hq⟩
    have hH : h₁⁻¹ * h₂ = ⟨g ^ m, hmMem⟩ ^ q := by
      apply Subtype.ext
      change h₁.val⁻¹ * h₂.val = (g ^ m) ^ q
      rw [← zpow_natCast g m, ← zpow_mul, ← hq, zpow_sub]
      calc h₁.val⁻¹ * h₂.val = h₁.val⁻¹ * (h₂.val * g ^ k₂) * (g ^ k₂)⁻¹ := by group
        _ = h₁.val⁻¹ * (h₁.val * g ^ k₁) * (g ^ k₂)⁻¹ := by rw [hEq]
        _ = g ^ k₁ * (g ^ k₂)⁻¹ := by group
    have hChi : (χ h₁)⁻¹ * χ h₂ = ζ ^ (k₁ - k₂) := by
      rw [← map_inv, ← map_mul, hH, map_zpow, ← hζPow, ← zpow_natCast, ← zpow_mul, hq]
    calc χ h₁ * ζ ^ k₁ = χ h₁ * (ζ ^ (k₁ - k₂) * ζ ^ k₂) := by rw [← zpow_add, sub_add_cancel]
      _ = χ h₁ * (((χ h₁)⁻¹ * χ h₂) * ζ ^ k₂) := by rw [hChi]
      _ = χ h₂ * ζ ^ k₂ := by group
  refine ⟨{ toFun := fun x => χ (hMemRep x).choose * ζ ^ (hMemRep x).choose_spec.choose
            map_one' := by
              have hEq := (hMemRep 1).choose_spec.choose_spec
              have h1 := hWD (hEq.trans (by simp : (1 : G) = (1 : H).val * g ^ (0 : ℤ)))
              simpa using h1
            map_mul' := fun x y => by
              have hx := (hMemRep x).choose_spec.choose_spec
              have hy := (hMemRep y).choose_spec.choose_spec
              have hxy := (hMemRep (x * y)).choose_spec.choose_spec
              have hEq : (hMemRep (x * y)).choose.val * g ^ (hMemRep (x * y)).choose_spec.choose =
                  ((hMemRep x).choose * (hMemRep y).choose).val *
                    g ^ ((hMemRep x).choose_spec.choose + (hMemRep y).choose_spec.choose) := by
                rw [hxy, Subgroup.coe_mul, Subgroup.coe_mul, zpow_add]
                conv_lhs => rw [← hx, ← hy]
                ac_rfl
              have hW := hWD hEq
              rw [hW, map_mul, zpow_add]; ac_rfl }, fun h => ?_⟩
  have hx := (hMemRep ⟨h.val, Subgroup.mem_sup_left h.2⟩).choose_spec.choose_spec
  have hW := hWD (hx.trans (by simp : h.val = h.val * g ^ (0 : ℤ)))
  simpa using hW

private lemma exists_char_ne_one_fin {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] {g : G} (hg : g ≠ 1) : ∃ χ : G →* Kˣ, χ g ≠ 1 := by
  classical
  let d := orderOf g
  have hdPos : 0 < d := orderOf_pos g
  have hdNe1 : d ≠ 1 := fun h1 => hg (by
    have hP : g ^ d = 1 := pow_orderOf_eq_one g
    rw [h1, pow_one] at hP
    exact hP)
  rcases Nat.exists_prime_and_dvd hdNe1 with ⟨p, hp, hpd⟩
  let g' : G := g ^ (d / p)
  have hOrd : orderOf g' = p := by
    have hpG : g' ^ p = 1 := by
      dsimp only [g']; rw [← pow_mul, Nat.div_mul_cancel hpd]; exact pow_orderOf_eq_one g
    have hDvd : orderOf g' ∣ p := orderOf_dvd_of_pow_eq_one hpG
    have hNot1 : orderOf g' ≠ 1 := fun h1 => by
      have hg'1 : g' = 1 := by simpa [h1] using pow_orderOf_eq_one g'
      have hDvdDiv : d ∣ d / p := orderOf_dvd_of_pow_eq_one hg'1
      have hPosDiv : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hdPos hpd) hp.pos
      have hLtDiv : d / p < d := Nat.div_lt_self hdPos hp.one_lt
      exact absurd (Nat.le_of_dvd hPosDiv hDvdDiv) (by omega)
    exact (hp.eq_one_or_self_of_dvd _ hDvd).resolve_left hNot1
  rcases exists_prime_root_of_unity (K := K) hp with ⟨ζ, hζPow, hζNe1⟩
  let H0 : Subgroup G := Subgroup.zpowers g'
  have hRep0 : ∀ x : H0, ∃ k : ℤ, g' ^ k = x.val := fun x => Subgroup.mem_zpowers_iff.mp x.2
  have hWD0 : ∀ {k₁ k₂ : ℤ}, g' ^ k₁ = g' ^ k₂ → ζ ^ k₁ = ζ ^ k₂ := by
    intro k₁ k₂ hEq
    have h1 : g' ^ (k₁ - k₂) = 1 := by rw [zpow_sub, hEq, mul_inv_cancel]
    have hDvd : (p : ℤ) ∣ (k₁ - k₂) := by rw [← hOrd]; exact orderOf_dvd_iff_zpow_eq_one.mpr h1
    rcases hDvd with ⟨q, hq⟩
    calc ζ ^ k₁ = ζ ^ (k₁ - k₂) * ζ ^ k₂ := by rw [← zpow_add, sub_add_cancel]
      _ = (ζ ^ (p : ℤ)) ^ q * ζ ^ k₂ := by rw [hq, zpow_mul]
      _ = ζ ^ k₂ := by rw [zpow_natCast, hζPow, one_zpow, one_mul]
  let χ0 : H0 →* Kˣ :=
    { toFun := fun x => ζ ^ (hRep0 x).choose
      map_one' := by rw [hWD0 ((hRep0 1).choose_spec.trans (zpow_zero g').symm), zpow_zero]
      map_mul' := fun x y => by
        rw [hWD0 ((hRep0 (x * y)).choose_spec.trans (by
          change x.val * y.val = _; rw [← (hRep0 x).choose_spec, ← (hRep0 y).choose_spec, ← zpow_add])), zpow_add] }
  have hExt : ∀ (n : ℕ) (H : Subgroup G), Fintype.card G - Fintype.card H ≤ n →
      ∀ χH : H →* Kˣ, ∃ χG : G →* Kˣ, ∀ h : H, χG h.val = χH h := by
    intro n; induction n with
    | zero =>
      intro H hCard χH
      have hTop : ∀ a : G, a ∈ H := by
        have hLe : Fintype.card G ≤ Fintype.card H := by omega
        have hEq : (Finset.univ.filter (fun a : G => a ∈ H)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by
            have hC : (Finset.univ.filter (fun a : G => a ∈ H)).card = Fintype.card H := (Fintype.card_subtype _).symm
            have hLe2 : Fintype.card H ≤ Fintype.card G := Fintype.card_subtype_le _
            omega)
        intro a; exact (Finset.mem_filter.mp (hEq.symm ▸ Finset.mem_univ a)).2
      exact ⟨{ toFun := fun a => χH ⟨a, hTop a⟩
               map_one' := χH.map_one
               map_mul' := fun a b => χH.map_mul ⟨a, hTop a⟩ ⟨b, hTop b⟩ }, fun _ => rfl⟩
    | succ n ih =>
      intro H hCard χH
      by_cases hAll : ∀ a : G, a ∈ H
      · exact ⟨{ toFun := fun a => χH ⟨a, hAll a⟩
                 map_one' := χH.map_one
                 map_mul' := fun a b => χH.map_mul ⟨a, hAll a⟩ ⟨b, hAll b⟩ }, fun _ => rfl⟩
      · push Not at hAll; rcases hAll with ⟨a, haNot⟩
        rcases finChar_extend_one H χH a with ⟨χ', hχ'⟩
        have hLt : Fintype.card H < Fintype.card (H ⊔ Subgroup.zpowers a : Subgroup G) := by
          have hSub : (Finset.univ.filter (fun x : G => x ∈ H)) ⊂
              Finset.univ.filter (fun x : G => x ∈ (H ⊔ Subgroup.zpowers a : Subgroup G)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Subgroup.mem_sup_left (Finset.mem_filter.mp hx).2⟩, fun hEq => ?_⟩
            have haIn : a ∈ Finset.univ.filter (fun x : G => x ∈ (H ⊔ Subgroup.zpowers a : Subgroup G)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.mem_sup_right (Subgroup.mem_zpowers a)⟩
            rw [← hEq] at haIn; exact haNot (Finset.mem_filter.mp haIn).2
          simpa [Fintype.card_subtype] using Finset.card_lt_card hSub
        rcases ih (H ⊔ Subgroup.zpowers a) (by omega) χ' with ⟨χG, hχG⟩
        exact ⟨χG, fun h => (hχG ⟨h.val, Subgroup.mem_sup_left h.2⟩).trans (hχ' h)⟩
  rcases hExt (Fintype.card G) H0 (Nat.sub_le _ _) χ0 with ⟨χG, hχG⟩
  refine ⟨χG, fun h1 => ?_⟩
  have hG'1 : χG g' = 1 := by dsimp only [g']; rw [map_pow, h1, one_pow]
  have hG'ζ : χG g' = ζ := by
    rw [hχG ⟨g', Subgroup.mem_zpowers g'⟩]
    have hW := hWD0 ((hRep0 ⟨g', Subgroup.mem_zpowers g'⟩).choose_spec.trans (zpow_one g').symm)
    simpa [χ0] using hW
  exact hζNe1 (hG'ζ.symm.trans hG'1)

private lemma exists_char_sum_ne_zero_fin {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] [DecidableEq G] :
    ∀ (n : ℕ) (T : Finset G), T.card = n →
      ∀ (c : G → K), (∃ g₀ ∈ T, c g₀ ≠ 0) →
      ∃ χ : G →* Kˣ, (∑ g ∈ T, c g * (χ g : K)) ≠ 0 := by
  intro n; induction n with
  | zero =>
    intro T hc _ ⟨g₀, hg₀, _⟩
    rw [Finset.card_eq_zero.mp hc] at hg₀; exact (Finset.notMem_empty g₀ hg₀).elim
  | succ n ih =>
    intro T hc c ⟨g₀, hg₀, hc₀⟩
    by_contra hAll0; push Not at hAll0
    by_cases hOnly : T = {g₀}
    · have h1 := hAll0 1
      rw [hOnly, Finset.sum_singleton] at h1
      simp only [MonoidHom.one_apply, Units.val_one, mul_one] at h1
      exact hc₀ h1
    · have hEx1 : ∃ g₁ ∈ T, g₁ ≠ g₀ := by
        by_contra hNo; push Not at hNo
        exact hOnly (Finset.ext fun g => ⟨fun hg => Finset.mem_singleton.mpr (hNo g hg),
          fun h => Finset.mem_singleton.mp h ▸ hg₀⟩)
      rcases hEx1 with ⟨g₁, hg₁, hg₁Ne⟩
      rcases exists_char_ne_one_fin (K := K) (g := g₀ * g₁⁻¹)
        (fun h => hg₁Ne (mul_inv_eq_one.mp h).symm) with ⟨χ₀, hχ₀⟩
      have hχ₀Ne : (χ₀ g₀ : K) ≠ (χ₀ g₁ : K) := fun hEq => hχ₀ (Units.ext (by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one, hEq,
          mul_inv_cancel₀ (χ₀ g₁).ne_zero]))
      let c' : G → K := fun g => c g * ((χ₀ g : K) - (χ₀ g₁ : K))
      have hCard' : (T.erase g₁).card = n := by have := Finset.card_erase_of_mem hg₁; omega
      rcases ih (T.erase g₁) hCard' c' ⟨g₀, Finset.mem_erase.mpr ⟨hg₁Ne.symm, hg₀⟩,
        mul_ne_zero hc₀ (sub_ne_zero.mpr hχ₀Ne)⟩ with ⟨χ, hχNe⟩
      apply hχNe
      have hComb : (∑ g ∈ T, c g * ((χ₀ * χ) g : K)) - (χ₀ g₁ : K) * (∑ g ∈ T, c g * (χ g : K)) = 0 := by
        rw [hAll0 (χ₀ * χ), hAll0 χ, mul_zero, sub_zero]
      have hRew : (∑ g ∈ T, c g * ((χ₀ * χ) g : K)) - (χ₀ g₁ : K) * (∑ g ∈ T, c g * (χ g : K)) =
          ∑ g ∈ T, c' g * (χ g : K) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_; simp only [MonoidHom.mul_apply, Units.val_mul, c']; ring
      rw [hRew, ← Finset.add_sum_erase T (fun g => c' g * (χ g : K)) hg₁] at hComb
      simpa [c'] using hComb

/-- **HEADLINE THEOREM 3A (`layeredWord_unbalanced_separates`):**
Over ANY algebraically closed characteristic-0 field `K` (e.g. `AlgebraicClosure ℚ` or `ℂ`),
for any `P : OneLongSeparateTheta m r` and compatible short-pencil shape `S`, whenever some
live target term `(bStar, pStar, qStar)` has nonzero signed count `wordSignedCount ≠ 0`:
1. There exists a **root-of-unity character** `χ : Fin r → Kˣ` (with `(χ a) ^ N = 1` for some `N > 0`),
2. An explicit **layered quotient word-module twin** `(W, T₀, T₁)` over `K` on `oneLongThetaInc m r`
   with **scalar unit arms** (`Dom (.shortIn a) = S.InIdx a`, `Dom (.shortOut a) = S.OutIdx a`)
   and long-wire dimensions `Fintype.card (W k) = Module.finrank K (LayeredSpace K P S χ k) ≤
   2 * Fintype.card (ShortSrcIdx S) * 2 ^ k.val`,
3. Agreeing on every exact-boundary premise in `P.toPremSet` and strictly separating `evalFullTNK`! -/
theorem layeredWord_unbalanced_separates {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    (bStar : Bool) (pStar : ShortSrcIdx S) (qStar : ShortSnkIdx S)
    (hLive : IsLiveWordTerm P S bStar pStar qStar)
    (hCount : wordSignedCount P S (wordTargetState m S bStar pStar qStar) ≠ 0) :
    ∃ (N : ℕ) (_ : 0 < N) (χ : Fin r → Kˣ)
      (W : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W k)) (_ : ∀ k, DecidableEq (W k))
      (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K (layeredDom W S) (oneLongThetaInc m r e)),
      (∀ a : Fin r, (χ a) ^ N = 1) ∧
      (∀ k, Fintype.card (W k) = Module.finrank K (LayeredSpace K P S χ k)) ∧
      (∀ k, Fintype.card (W k) ≤ 2 * Fintype.card (ShortSrcIdx S) * 2 ^ k.val) ∧
      SeparatesOneLong K P (layeredDom W S) T₀ T₁ := by
  classical
  let ctrlStar : WordCtrl m S := wordTargetCtrl m S bStar pStar qStar
  let zStar : Fin r → ℤ := shortTargetExp S bStar
  let inComp (ctrl : WordCtrl m S) : Prop := ∃ e, ProjWalk P S ctrlStar ctrl e
  let π (ctrl : WordCtrl m S) : Fin r → ℤ := if h : inComp ctrl then h.choose else 0
  have hπWalk : ∀ ctrl, inComp ctrl → ProjWalk P S ctrlStar ctrl (π ctrl) := fun ctrl h => by
    simp only [π, h, ↓reduceDIte]; exact h.choose_spec
  let L : AddSubgroup (Fin r → ℤ) :=
    { carrier := { e | ProjWalk P S ctrlStar ctrlStar e }
      zero_mem' := ProjWalk.nil ctrlStar
      add_mem' := fun h1 h2 => h1.trans h2
      neg_mem' := fun h => h.symm }
  have hReachIff : ∀ ctrl z, inComp ctrl →
      (Relation.ReflTransGen (WordMove P S) (ctrlStar, zStar) (ctrl, z) ↔ z - zStar - π ctrl ∈ L) := by
    intro ctrl z hc
    rw [wordMove_reachable_iff_projWalk]
    constructor
    · intro hw
      have hLoop : ProjWalk P S ctrlStar ctrlStar ((z - zStar) + -(π ctrl)) :=
        hw.trans (hπWalk ctrl hc).symm
      change ProjWalk P S ctrlStar ctrlStar (z - zStar - π ctrl)
      have hEq : (z - zStar) + -(π ctrl) = z - zStar - π ctrl := by abel
      exact hEq ▸ hLoop
    · intro hL
      have hw : ProjWalk P S ctrlStar ctrl ((z - zStar - π ctrl) + π ctrl) :=
        hL.trans (hπWalk ctrl hc)
      have hEq : (z - zStar - π ctrl) + π ctrl = z - zStar := by abel
      exact hEq ▸ hw
  let disp (t : Bool × ShortSrcIdx S × ShortSnkIdx S) : Fin r → ℤ :=
    shortTargetExp S t.1 - π (wordTargetCtrl m S t.1 t.2.1 t.2.2)
  let dispStar : Fin r → ℤ := disp (bStar, pStar, qStar)
  have hDispStarDiff : ∀ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
      disp t - dispStar - (shortTargetExp S t.1 - zStar - π (wordTargetCtrl m S t.1 t.2.1 t.2.2)) ∈ L := by
    intro t
    have hPiStar : π ctrlStar ∈ L := hπWalk ctrlStar ⟨0, ProjWalk.nil ctrlStar⟩
    have hEq : disp t - dispStar - (shortTargetExp S t.1 - zStar - π (wordTargetCtrl m S t.1 t.2.1 t.2.2)) =
        π ctrlStar := by dsimp [disp, dispStar, zStar, ctrlStar]; abel
    rw [hEq]; exact hPiStar
  let Bad : Finset (Fin r → ℤ) :=
    (Finset.univ.filter (fun t : Bool × ShortSrcIdx S × ShortSnkIdx S =>
      IsShortTargetTerm S t.1 t.2.1 t.2.2 ∧
      inComp (wordTargetCtrl m S t.1 t.2.1 t.2.2) ∧
      disp t - dispStar ∉ L)).image (fun t => disp t - dispStar)
  have hBad : ∀ d ∈ Bad, d ∉ L := by
    intro d hd; rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩; exact (Finset.mem_filter.mp ht).2.2.2
  rcases exists_modulus_separating_subgroup L Bad hBad with ⟨N, hNpos, hNsep⟩
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let red : (Fin r → ℤ) →+ (Fin r → ZMod N) :=
    { toFun := fun v a => if S.isUnit a = true then (v a : ZMod N) else 0
      map_zero' := by funext a; simp
      map_add' := fun x y => by funext a; by_cases h : S.isUnit a = true <;> simp [h] }
  have hProjMoveUnit : ∀ c₁ c₂ d, ProjMove P S c₁ c₂ d → ∀ a, S.isUnit a = false → d a = 0 := by
    intro c₁ c₂ d hm a ha
    rcases c₁ with ⟨b₁, p₁, cc₁, q₁, w₁⟩
    rcases c₂ with ⟨b₂, p₂, cc₂, q₂, w₂⟩
    rcases hm with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, pr, _, _, _, rfl, _⟩ | ⟨_, _, _, pr, _, _, _, rfl, _⟩
    · rfl
    · cases b₁ <;> simp [shortUnitDiff, shortUnitInd, ha]
    · cases cc₁ <;> simp [shortUnitDiff, shortUnitInd, ha]
  have hProjWalkUnit : ∀ {c₁ c₂ d}, ProjWalk P S c₁ c₂ d → ∀ a, S.isUnit a = false → d a = 0 := by
    intro c₁ c₂ d hw; induction hw with
    | nil _ => intro _ _; rfl
    | cons hm _ ih => intro a ha; simp [Pi.add_apply, hProjMoveUnit _ _ _ hm a ha, ih a ha]
  let Lmod : AddSubgroup (Fin r → ZMod N) := L.map red
  let Q := (Fin r → ZMod N) ⧸ Lmod
  have : Finite Q := Finite.of_surjective QuotientAddGroup.mk QuotientAddGroup.mk_surjective
  let : Fintype Q := Fintype.ofFinite Q
  let qMap : (Fin r → ℤ) →+ Q := (QuotientAddGroup.mk' Lmod).comp red
  have hqMapL : ∀ ℓ ∈ L, qMap ℓ = 0 := fun ℓ hℓ =>
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨ℓ, hℓ, rfl⟩
  have hqMapSep : ∀ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
      IsShortTargetTerm S t.1 t.2.1 t.2.2 → inComp (wordTargetCtrl m S t.1 t.2.1 t.2.2) →
      (qMap (disp t) = qMap dispStar ↔
        Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
          (wordTargetState m S t.1 t.2.1 t.2.2)) := by
    intro t ht hc
    have hDiffL : disp t - dispStar ∈ L ↔
        Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
          (wordTargetState m S t.1 t.2.1 t.2.2) := by
      change disp t - dispStar ∈ L ↔
        Relation.ReflTransGen (WordMove P S) (ctrlStar, zStar)
          (wordTargetCtrl m S t.1 t.2.1 t.2.2, shortTargetExp S t.1)
      rw [hReachIff _ _ hc]
      have hSub := hDispStarDiff t
      exact ⟨fun h => by have := L.sub_mem h hSub; simpa using this,
             fun h => by have := L.add_mem h hSub; simpa using this⟩
    rw [← hDiffL]
    constructor
    · intro hEq
      by_contra hNotL
      have h0 : qMap (disp t - dispStar) = 0 := by rw [map_sub, hEq, sub_self]
      rcases (QuotientAddGroup.eq_zero_iff _).mp h0 with ⟨ℓ, hℓL, hℓEq⟩
      apply hNsep (disp t - dispStar)
        (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hc, hNotL⟩, rfl⟩) ℓ hℓL
      intro a
      by_cases hu : S.isUnit a = true
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
        have h1 := congrFun hℓEq a
        simp only [red, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hu, ↓reduceIte] at h1
        rw [Int.cast_sub, h1, sub_self]
      · have hf : S.isUnit a = false := Bool.eq_false_iff.mpr hu
        have h1 : disp t a = 0 := by
          dsimp [disp]; rw [hProjWalkUnit (hπWalk _ hc) a hf]
          cases t.1 <;> simp [shortTargetExp, shortUnitInd, hf]
        have h2 : dispStar a = 0 := by
          dsimp [dispStar, disp]; rw [hProjWalkUnit (hπWalk _ ⟨0, .nil _⟩) a hf]
          cases bStar <;> simp [shortTargetExp, shortUnitInd, hf]
        have h3 : ℓ a = 0 := hProjWalkUnit hℓL a hf
        simp [h1, h2, h3]
    · intro hL
      have h0 : qMap (disp t - dispStar) = 0 := hqMapL _ hL
      rw [map_sub] at h0; exact sub_eq_zero.mp h0
  let G := Multiplicative Q
  let coeff (g : G) : K :=
    ∑ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
      if IsShortTargetTerm S t.1 t.2.1 t.2.2 ∧ inComp (wordTargetCtrl m S t.1 t.2.1 t.2.2) ∧
          Multiplicative.ofAdd (qMap (disp t)) = g then
        if t.1 then (-1 : K) else 1
      else 0
  have hCoeffStar : coeff (Multiplicative.ofAdd (qMap dispStar)) =
      (wordSignedCount P S (wordTargetState m S bStar pStar qStar) : K) := by
    dsimp only [coeff, wordSignedCount]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : IsShortTargetTerm S t.1 t.2.1 t.2.2
    · by_cases hc : inComp (wordTargetCtrl m S t.1 t.2.1 t.2.2)
      · have hIff := hqMapSep t ht hc
        have hEqIff : Multiplicative.ofAdd (qMap (disp t)) = Multiplicative.ofAdd (qMap dispStar) ↔
            Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
              (wordTargetState m S t.1 t.2.1 t.2.2) := by
          rw [← hIff]; exact ⟨fun h => Multiplicative.ofAdd.injective h, congrArg _⟩
        have hLiveIff : IsLiveWordTerm P S t.1 t.2.1 t.2.2 := ⟨ht, fun ⟨c₀, hM, e, hw⟩ => by
          rcases hc with ⟨e₁, hw₁⟩; exact hLive.2 ⟨c₀, hM, e₁ + e, hw₁.trans hw⟩⟩
        simp only [ht, hc, hLiveIff, true_and, hEqIff]
        split_ifs <;> simp
      · have hNotR : ¬ Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
            (wordTargetState m S t.1 t.2.1 t.2.2) := fun hR =>
          hc ⟨_, (wordMove_reachable_iff_projWalk _ _ _ _).mp hR⟩
        simp [ht, hc, hNotR]
    · have hNotL : ¬ IsLiveWordTerm P S t.1 t.2.1 t.2.2 := fun h => ht h.1
      simp [ht, hNotL]
  have hCoeffNe : coeff (Multiplicative.ofAdd (qMap dispStar)) ≠ 0 := by
    rw [hCoeffStar]; exact Int.cast_ne_zero.mpr hCount
  rcases exists_char_sum_ne_zero_fin (K := K) (G := G) (Fintype.card G) Finset.univ rfl coeff
    ⟨Multiplicative.ofAdd (qMap dispStar), Finset.mem_univ _, hCoeffNe⟩ with ⟨ψ, hψNe⟩
  let χ : Fin r → Kˣ := fun a =>
    if S.isUnit a = true then ψ (Multiplicative.ofAdd (qMap (Pi.single a 1))) else 1
  have hχPowN : ∀ a : Fin r, (χ a) ^ N = 1 := by
    intro a; dsimp only [χ]
    by_cases hu : S.isUnit a = true
    · simp only [hu, ↓reduceIte, ← map_pow]
      have h0 : (Multiplicative.ofAdd (qMap (Pi.single a 1)) : G) ^ N = 1 := by
        change Multiplicative.ofAdd (N • qMap (Pi.single a 1)) = Multiplicative.ofAdd 0
        congr 1; rw [← map_nsmul]
        have hRed0 : red (N • Pi.single a (1 : ℤ)) = 0 := by
          funext b
          change (if S.isUnit b = true then (((N • (Pi.single a (1 : ℤ) : Fin r → ℤ)) b : ℤ) : ZMod N) else 0) = 0
          by_cases hb : S.isUnit b = true
          · simp [hb]
          · simp [hb]
        change QuotientAddGroup.mk (red (N • Pi.single a 1)) = 0
        rw [hRed0]; rfl
      rw [h0, map_one]
    · simp [hu]
  have hCharPowEq : ∀ z : Fin r → ℤ, charPow S χ z = ψ (Multiplicative.ofAdd (qMap z)) := by
    intro z
    have hDecomp : qMap z = ∑ a : Fin r, z a • qMap (Pi.single a 1) := by
      have hZ : z = ∑ a : Fin r, z a • Pi.single a (1 : ℤ) := by
        funext b; simp only [Finset.sum_apply, zsmul_eq_mul]
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact absurd (Finset.mem_univ b) h
      conv_lhs => rw [hZ]
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ => map_zsmul qMap (z a) _
    rw [hDecomp]
    have hOfAdd : Multiplicative.ofAdd (∑ a : Fin r, z a • qMap (Pi.single a 1)) =
        ∏ a : Fin r, (Multiplicative.ofAdd (qMap (Pi.single a 1)) : G) ^ (z a) := by
      rw [ofAdd_sum]; refine Finset.prod_congr rfl fun a _ => ofAdd_zsmul _ _
    rw [hOfAdd, map_prod]
    unfold charPow
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases hu : S.isUnit a = true
    · simp [χ, hu, map_zpow]
    · have hRed0 : red (Pi.single a (1 : ℤ)) = 0 := by
        funext b; dsimp only [red]
        by_cases hba : b = a
        · subst hba; simp [hu]
        · by_cases hub : S.isUnit b = true <;> simp [hub, Pi.single_eq_of_ne hba]
      have hq0 : qMap (Pi.single a 1) = 0 := by
        change QuotientAddGroup.mk (red (Pi.single a 1)) = 0; rw [hRed0]; rfl
      simp [hu, hq0]
  let q : WordCtrl m S → K := fun ctrl =>
    if inComp ctrl then ((charPow S χ (π ctrl))⁻¹ : Kˣ) else 0
  have hValidQ : ValidGraphReadout P S χ q := by
    refine ⟨fun c₁ c₂ d hm => ?_, fun c hM => ?_⟩
    · have hCompIff : inComp c₁ ↔ inComp c₂ :=
        ⟨fun ⟨e, hw⟩ => ⟨e + d, hw.trans (.single hm)⟩,
         fun ⟨e, hw⟩ => ⟨e + -d, hw.trans (.single hm.symm)⟩⟩
      by_cases hc1 : inComp c₁
      · have hc2 : inComp c₂ := hCompIff.mp hc1
        simp only [q, hc1, hc2, ↓reduceIte]
        have hLoop : π c₁ + d - π c₂ ∈ L := by
          have hw := (hπWalk c₁ hc1).trans ((ProjWalk.single hm).trans (hπWalk c₂ hc2).symm)
          change ProjWalk P S ctrlStar ctrlStar (π c₁ + d - π c₂)
          have hEq : π c₁ + (d + -(π c₂)) = π c₁ + d - π c₂ := by abel
          exact hEq ▸ hw
        have hUnit1 : charPow S χ (π c₁ + d - π c₂) = 1 := by
          rw [hCharPowEq, hqMapL _ hLoop]; exact map_one ψ
        rw [charPow_sub, charPow_add] at hUnit1
        have hEqU : (charPow S χ (π c₁))⁻¹ = charPow S χ d * (charPow S χ (π c₂))⁻¹ := by
          have hMul := congrArg (fun u => (charPow S χ (π c₁))⁻¹ * u) hUnit1
          simpa [mul_assoc] using hMul.symm
        exact congrArg Units.val hEqU
      · have hc2 : ¬ inComp c₂ := fun h => hc1 (hCompIff.mpr h)
        simp [q, hc1, hc2]
    · have hNot : ¬ inComp c := fun ⟨e, hw⟩ => hLive.2 ⟨c, hM, e, hw⟩
      simp [q, hNot]
  have hTargetNe : (∑ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
      if IsShortTargetTerm S t.1 t.2.1 t.2.2 then
        (if t.1 then (-1 : K) else 1) * (charPow S χ (shortTargetExp S t.1) : K) *
          q (wordTargetCtrl m S t.1 t.2.1 t.2.2)
      else 0) ≠ 0 := by
    have hEqSum : (∑ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
        if IsShortTargetTerm S t.1 t.2.1 t.2.2 then
          (if t.1 then (-1 : K) else 1) * (charPow S χ (shortTargetExp S t.1) : K) *
            q (wordTargetCtrl m S t.1 t.2.1 t.2.2)
        else 0) =
      ∑ g : G, coeff g * (ψ g : K) := by
      dsimp only [coeff]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single (Multiplicative.ofAdd (qMap (disp t)))]
      · by_cases ht : IsShortTargetTerm S t.1 t.2.1 t.2.2
        · by_cases hc : inComp (wordTargetCtrl m S t.1 t.2.1 t.2.2)
          · simp only [ht, hc, true_and, ↓reduceIte, q, ← hCharPowEq, disp, charPow_sub, Units.val_mul]
            ring
          · simp [ht, hc, q]
        · simp [ht]
      · intro g _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEqSum]; exact hψNe
  rcases layeredWord_twin_of_readout P S χ hFixedShort hValidQ hTargetNe with
    ⟨W, _, _, T₀, T₁, hCardW, hSep⟩
  exact ⟨N, hNpos, χ, W, inferInstance, inferInstance, T₀, T₁, hχPowN, hCardW,
    fun k => hCardW k ▸ finrank_layeredSpace_le P S χ k, hSep⟩

/-- **HEADLINE THEOREM 3B (`layeredWord_unbalanced_iff_realizable`):**
Over ANY algebraically closed characteristic-0 field `K`, a separating singular/rectangular
`OneLongRealization K P S` exists **IF AND ONLY IF** some live target term has nonzero signed
count, **IF AND ONLY IF** the layered quotient word-module realizes a separating twin! -/
theorem layeredWord_unbalanced_iff_realizable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true) :
    (∃ R : OneLongRealization K P S, R.fullSum false ≠ R.fullSum true) ↔
      (∃ (b : Bool) (p : ShortSrcIdx S) (q : ShortSnkIdx S),
        IsLiveWordTerm P S b p q ∧ wordSignedCount P S (wordTargetState m S b p q) ≠ 0) ∧
      (∃ (χ : Fin r → Kˣ)
        (W : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W k)) (_ : ∀ k, DecidableEq (W k))
        (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K (layeredDom W S) (oneLongThetaInc m r e)),
        (∀ k, Fintype.card (W k) = Module.finrank K (LayeredSpace K P S χ k)) ∧
        SeparatesOneLong K P (layeredDom W S) T₀ T₁) := by
  rw [longPrefix_wordTest_iff P S]
  constructor
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨b, p, q, hLive, hCount⟩
    rcases layeredWord_unbalanced_separates (K := K) P S hFixedShort b p q hLive hCount with
      ⟨_, _, χ, W, hFin, hDec, T₀, T₁, _, hCard, _, hSep⟩
    exact ⟨χ, W, hFin, hDec, T₀, T₁, hCard, hSep⟩
  · exact And.left

end LayeredWordModule

/-! ==========================================================================
## Part 4 — Reversible-Petri Counter Lifting & One-Long-Arm Decidability / Cutoff
  (`17b-one-long-decidability.md`, `17b-presburger-cutoff.md`)
========================================================================== -/

section PetriAndCutoff

/-- A reversible Petri net on `n` nonnegative places: every transition `(pre, post)` has its
exact reverse `(post, pre)`. -/
structure RevPetriNet (n : ℕ) where
  trans : Finset ((Fin n → ℕ) × (Fin n → ℕ))
  rev_closed : ∀ t ∈ trans, (t.2, t.1) ∈ trans

/-- Single firing step `u → v` in a reversible Petri net: `pre ≤ u` and `v = u - pre + post`. -/
def RevPetriStep {n : ℕ} (net : RevPetriNet n) (u v : Fin n → ℕ) : Prop :=
  ∃ t ∈ net.trans, (∀ i, t.1 i ≤ u i) ∧ (∀ i, v i = u i - t.1 i + t.2 i)

/-- Multi-step reachability in a reversible Petri net. -/
def RevPetriReach {n : ℕ} (net : RevPetriNet n) : (Fin n → ℕ) → (Fin n → ℕ) → Prop :=
  Relation.ReflTransGen (RevPetriStep net)

lemma RevPetriStep.symm {n : ℕ} {net : RevPetriNet n} {u v : Fin n → ℕ}
    (h : RevPetriStep net u v) : RevPetriStep net v u := by
  rcases h with ⟨t, ht, hle, heq⟩
  refine ⟨(t.2, t.1), net.rev_closed t ht, fun i => ?_, fun i => ?_⟩
  · have := heq i; dsimp only; omega
  · have h1 := hle i; have h2 := heq i; dsimp only; omega

/-- Reachability in a reversible Petri net is symmetric (hence equals mutual reachability). -/
theorem RevPetriReach.symm {n : ℕ} {net : RevPetriNet n} {u v : Fin n → ℕ}
    (h : RevPetriReach net u v) : RevPetriReach net v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

/-- Nonnegative displacement-register counter transition on `WordCtrl m S × (Fin r → ℕ)`
implementing `ProjMove` without negative counter values (`17b-presburger-cutoff.md` §3 &
`17b-one-long-decidability.md` §3). -/
def WordCounterStep {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (s₁ s₂ : WordCtrl m S × (Fin r → ℕ)) : Prop :=
  ∃ d : Fin r → ℤ, ProjMove P S s₁.1 s₂.1 d ∧ ∀ a : Fin r, (s₂.2 a : ℤ) = (s₁.2 a : ℤ) + d a

lemma WordCounterStep.symm {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {s₁ s₂ : WordCtrl m S × (Fin r → ℕ)} (h : WordCounterStep P S s₁ s₂) :
    WordCounterStep P S s₂ s₁ := by
  rcases h with ⟨d, hm, hEq⟩
  exact ⟨-d, hm.symm, fun a => by have := hEq a; simp only [Pi.neg_apply]; omega⟩

lemma wordCounterReach_symm {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {s₁ s₂ : WordCtrl m S × (Fin r → ℕ)}
    (h : Relation.ReflTransGen (WordCounterStep P S) s₁ s₂) :
    Relation.ReflTransGen (WordCounterStep P S) s₂ s₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

lemma wordCounterReach_add {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {c₁ c₂ : WordCtrl m S} {u v : Fin r → ℕ} (shift : Fin r → ℕ)
    (h : Relation.ReflTransGen (WordCounterStep P S) (c₁, u) (c₂, v)) :
    Relation.ReflTransGen (WordCounterStep P S) (c₁, u + shift) (c₂, v + shift) := by
  generalize hs₁ : (c₁, u) = s₁ at h
  generalize hs₂ : (c₂, v) = s₂ at h
  induction h generalizing c₂ v with
  | refl =>
    subst hs₁; rcases Prod.mk.inj hs₂ with ⟨rfl, rfl⟩; exact .refl
  | @tail mid s₂' _ hstep ih =>
    rcases mid with ⟨cm, vm⟩
    have hPrev := ih rfl
    subst hs₂
    rcases hstep with ⟨d, hm, hEq⟩
    refine hPrev.tail ⟨d, hm, fun a => ?_⟩
    have := hEq a
    dsimp only at this
    simp only [Pi.add_apply, Nat.cast_add]; omega

/-- **HEADLINE THEOREM 3C (`projWalk_iff_offset_counterReach`):**
Exact Presburger offset-lifting reduction (`17b-presburger-cutoff.md` §3,
`17b-one-long-decidability.md` §3): a labeled walk `ProjWalk P S c₁ c₂ d` with prescribed
integer displacement `d : Fin r → ℤ` exists **IF AND ONLY IF** there exist nonnegative counter
vectors `h₁, h₂ : Fin r → ℕ` with `h₂ = h₁ + d` and nonnegative counter reachability
`(c₁, h₁) ⟶* (c₂, h₂)`! -/
theorem projWalk_iff_offset_counterReach {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (c₁ c₂ : WordCtrl m S) (d : Fin r → ℤ) :
    ProjWalk P S c₁ c₂ d ↔
      ∃ (h₁ h₂ : Fin r → ℕ), (∀ a : Fin r, (h₂ a : ℤ) = (h₁ a : ℤ) + d a) ∧
        Relation.ReflTransGen (WordCounterStep P S) (c₁, h₁) (c₂, h₂) := by
  constructor
  · intro hw
    induction hw with
    | nil c =>
      exact ⟨0, 0, fun a => by simp, .refl⟩
    | @cons a b c Δ e hm _ ih =>
      rcases ih with ⟨hb, hc, hbc, hReach⟩
      let shift : Fin r → ℕ := fun i => (Δ i).natAbs
      let ha : Fin r → ℕ := fun i => ((hb i + shift i : ℤ) - Δ i).toNat
      have hNonneg : ∀ i : Fin r, 0 ≤ (hb i + shift i : ℤ) - Δ i := fun i => by
        dsimp only [shift]
        have := le_abs_self (Δ i)
        have hAbs : (Δ i).natAbs = |Δ i| := Int.natCast_natAbs (Δ i)
        omega
      have hStep1 : WordCounterStep P S (a, ha) (b, hb + shift) := by
        refine ⟨Δ, hm, fun i => ?_⟩
        dsimp only [ha]
        rw [Int.toNat_of_nonneg (hNonneg i)]
        simp only [Pi.add_apply, Nat.cast_add]; ring
      refine ⟨ha, hc + shift, fun i => ?_, .head hStep1 (wordCounterReach_add shift hReach)⟩
      have h1 := hbc i
      have h2 : (ha i : ℤ) = (hb i : ℤ) + (shift i : ℤ) - Δ i := by
        dsimp only [ha]; exact Int.toNat_of_nonneg (hNonneg i)
      simp only [Pi.add_apply, Nat.cast_add]; omega
  · rintro ⟨h₁, h₂, hEq, hReach⟩
    have hGen : ∀ {s₁ s₂ : WordCtrl m S × (Fin r → ℕ)},
        Relation.ReflTransGen (WordCounterStep P S) s₁ s₂ →
        ProjWalk P S s₁.1 s₂.1 (fun a => (s₂.2 a : ℤ) - (s₁.2 a : ℤ)) := by
      intro s₁ s₂ hr
      induction hr with
      | refl =>
        have h0 : (fun a => (s₁.2 a : ℤ) - (s₁.2 a : ℤ)) = 0 := funext fun a => sub_self _
        rw [h0]
        exact ProjWalk.nil s₁.1
      | @tail mid s₂' _ hstep ih =>
        rcases hstep with ⟨Δ, hm, hS⟩
        have hComb := ih.trans (.single hm)
        have hEqD : (fun a => (mid.2 a : ℤ) - (s₁.2 a : ℤ)) + Δ =
            fun a => (s₂'.2 a : ℤ) - (s₁.2 a : ℤ) := by
          funext a; have := hS a; simp only [Pi.add_apply]; omega
        exact hEqD ▸ hComb
    have hW := hGen hReach
    have hD : (fun a => (h₂ a : ℤ) - (h₁ a : ℤ)) = d := by
      funext a; have := hEq a; omega
    exact hD ▸ hW

/-- Characteristic-0 field-transfer equivalence on `oneLongThetaInc m r`: entailment over EVERY
characteristic-0 field `K` (including `ℝ`, `ℂ`, `AlgebraicClosure ℚ`) coincides with entailment
over `ℚ` and with the negation of `TwinLE K ... (oneLongUnrestrictedCutoff m r)`. -/
theorem oneLong_charZero_entails_iff_rat {K : Type} [Field K] [CharZero K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) :
    HyperTNEntailsK K (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) ↔
      HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) :=
  degreeTwo_charZero_entails_equiv
    (oneLongThetaInc_deg_le_two m r)
    (fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
      exact oneLongSeparateTheta_toPremSet_conn P A hA)
    (fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨A, _, rfl⟩; rfl)

/-- **HEADLINE THEOREM 3D (`oneLong_decidable_implies_computable_cutoff`):**
Given any decision procedure `dec : OneLongSeparateTheta m r → Bool` deciding rational
all-width entailment on `oneLongThetaInc m r` (e.g., via the Leroux reversible-Petri + Woods
rational-generating-function reduction of `17b-one-long-decidability.md` &
`17b-presburger-cutoff.md`), `dec` simultaneously decides entailment over EVERY characteristic-0
field `K` (including `ℝ` and `ℂ`), and every negative instance admits a separating `K`-twin
at the uniform cutoff `oneLongUnrestrictedCutoff m r`! -/
theorem oneLong_decidable_implies_computable_cutoff {m r : ℕ}
    (dec : OneLongSeparateTheta m r → Bool)
    (hDec : ∀ P : OneLongSeparateTheta m r,
      dec P = true ↔
        HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet))
    {K : Type} [Field K] [CharZero K] (P : OneLongSeparateTheta m r) :
    (dec P = true ↔
      HyperTNEntailsK K (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet)) ∧
    (dec P = false ↔
      TwinLE K (oneLongThetaInc m r) P.toPremSet (oneLongUnrestrictedCutoff m r)) := by
  have h1 : dec P = true ↔
      HyperTNEntailsK K (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) :=
    (hDec P).trans (oneLong_charZero_entails_iff_rat (K := K) P).symm
  refine ⟨h1, ?_⟩
  rw [← oneLongSeparateTheta_unrestricted_cutoff (K := K) P, ← h1]
  cases dec P <;> simp

end PetriAndCutoff

end LongArmCompression
end R17
end Causality

