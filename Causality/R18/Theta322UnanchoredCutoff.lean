import Causality.TCFourArmCutoffAndTheta322Ranks
import Causality.R18.Theta322BorderData
import Causality.R18.Theta322Semantics
import Causality.R18.Theta322WordsAndWitnesses

/-!
# Module 149 (Subfile 1) — Sharp Uniform Cutoff `2` for Unanchored Separate-Hub `Θ(3,2,2)`

This module formalizes Round 18b (`18b-322-sharp.md`, `18b-322-hankel.py`, `18b-322.cpp`,
`18b-322-words.cpp`) with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
and ZERO `Mathlib.Analysis.*` imports:

1. **Unanchored `Θ(3,2,2)` Tensor-Network Semantics & `ℤ₂ × ℤ₂` Symmetry Engine:**
   - Reuses `oneLongThetaInc 2 2` and `OneLongSeparateTheta 2 2` (Module `#141`), covering ALL
     29 connected separate-hub scopes (12 source stars, 12 sink stars, long-arm composite `BA`,
     2 long singletons `A, B`, and 2 short singletons `C, D`), with arbitrary rectangular and
     singular matrices on all wires.
   - Unified contraction formulas `evalSubTNK_srcPrefixScope`, `evalSubTNK_snkSuffixScope`,
     `evalSubTNK_longPair`, `evalFullTNK_theta322`, and O(1) bit-twiddle `ℤ₂ × ℤ₂` symmetries
     `gShort` (short-arm swap) and `gRev` (source-sink reversal).

2. **Unified Positive Word-Calculus Engine (`checkWordPath_sound`):**
   - Handles ALL positive cases (complementary tilings, elementary color flips, and typed
     inner-inverse path words of length `≤ 4` on the long arm and `≤ 3` on the short arms, both
     with and without observed `BA`) in a single field-polymorphic soundness theorem over EVERY
     field `K` (`checkWordPath_sound`).

3. **Negative Width-`≤ 2` Witness Soundness (`checkCharCert`, Realification, & Exact Hankel):**
   - Modular scalar characters (`q ∈ {2, 3, 4}`) give `TwinLE ℂ ... 1` (`checkCharCert_sound_complex`)
     and via degree-2 realification (`TCDegree2Realification.evalSubTN_realifyT`) give
     `TwinLE ℝ ... 2` (`checkCharCert_sound_real`).
   - Exact pure-integer width-2 Hankel witnesses for the 3 residual orbits `(256, 2708)`,
     `(1, 713)`, and `(16, 2633)` with exact full targets `4 ≠ 2` over EVERY field `K` with
     `(2 : K) ≠ 0` (`checkHankelSpec_sound`, `theta322_hankel_targets`).
   - Sharpness at `(1, 713)` (both hubs observed as singletons): width-1 entailment over EVERY
     field `K` + width-2 separation over `ℚ, ℝ, ℂ` (`theta322_residual_1_713_sharp`).

4. **Kernel-Checked Exhaustive `2^24` Border + Interval-Cover Classification:**
   - Verifies all `689 + 332 = 1,021` minimal positive border word paths, all `53 + 14 = 67`
     maximal negative character certificates, the 3 exact Hankel witnesses, and both `2^24`
     orbit-splitting coverage trees (`eq = false` and `eq = true`) purely by kernel `by decide`.

5. **Observed-Singleton Reductions & Headline Sharp Cutoff `2` Theorems:**
   - Observed short singletons reduce immediately via `#143`'s `oneLong_observedShort_cutoff_one`.
   - Observed long singletons `A` or `B` contract via rank factorization (`linearMap_rankFactor`)
     and reversal symmetry to `Θ(2,2,2)` (`thetaMArmInc 3` / `theta222Inc`, cutoff `≤ 2`).
   - Headline theorems: `theta322_unanchored_cutoff_two_real`,
     `theta322_unanchored_cutoff_two_complex`, `theta322_unanchored_sharp_two`, and
     `theta322_residual_1_713_sharp`.
-/

set_option autoImplicit false

namespace Causality
namespace R18
namespace Theta322UnanchoredCutoff

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCDegree2Realification
open Causality.TCTheta222AndFigure8ClosedLobes hiding theta122Inc
open Causality.TCMultiPortNoGoAndTheta122 hiding theta122Inc
open Causality.TCTwoPortNoGoAndAbelianCompiler (hnTensorK_empty_ne_iff)
open Causality.TCSharpDimJumpAndFieldSqrtNegOne
open Causality.TCSeparateTheta222AndMixedWedge
open Causality.TCOneLongArmCutoffAndPrefixBarriers
open Causality.TCFourArmCutoffAndTheta322Ranks
open Causality.R18.Theta322BorderData
open Causality.TCPartialDepolAndDoubleTriangle (boundaryLegs)
open Causality.R18.Theta322Semantics
open Causality.R18.Theta322WordsAndWitnesses

section ResidualSharpLowerBound

/-! ### 3c. Sharp Lower Bound at Residual Orbit `(1, 713)` (Both Hubs Observed as Singletons!) -/

/-- **HEADLINE THEOREM (`theta322_residual_1_713_sharp`):**
The residual family `(f = 1, g = 713)` (which observes BOTH hubs `{src}` and `{snk}` as singletons,
plus `KCD, KBD, KBCD, KABC`) forces full-contraction equality for EVERY width-`1` realization over
EVERY field `K`, yet admits an explicit integer width-`2` separating twin (exact targets `4 ≠ 2`)
over EVERY field `K` with `(2 : K) ≠ 0` (in particular `ℚ`, `ℝ`, and `ℂ`)! -/
theorem theta322_residual_1_713_sharp :
    (∀ (K : Type) [Field K], ¬ TwinLE K (oneLongThetaInc 2 2) (theta322Prem false 1 713) 1) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      TwinLE K (oneLongThetaInc 2 2) (theta322Prem false 1 713) 2) := by
  refine ⟨fun K _ => ?_, fun K _ h2 => (theta322_hankel_targets h2).2.1.2.2⟩
  rintro ⟨Dom, _, _, hCard, T₀, T₁, hPrem, hSep⟩
  by_cases hEmp : ∃ l : OneLongLeg 2 2, IsEmpty (Dom l)
  · rcases hEmp with ⟨l₀, hEmpty⟩
    apply hSep; funext x
    have hZero : ∀ T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e),
        evalFullTNK (oneLongThetaInc 2 2) T ∅ x = 0 := fun T => by
      have hx : x = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
      rw [hx, evalFullTNK_theta322]
      cases l₀ with
      | longWire k =>
        fin_cases k
        · exact Finset.sum_eq_zero fun x0 _ => hEmpty.elim x0
        · refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          rw [Finset.sum_eq_zero (s := Finset.univ) fun (x1 : Dom (.longWire 1)) _ => hEmpty.elim x1]; ring
        · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun x2 _ => hEmpty.elim x2
      | shortIn a =>
        fin_cases a
        · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun c0 _ => hEmpty.elim c0
        · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun d0 _ => hEmpty.elim d0
      | shortOut a =>
        fin_cases a
        · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun c1 _ => hEmpty.elim c1
        · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun d1 _ => hEmpty.elim d1
    rw [hZero T₀, hZero T₁]
  · push Not at hEmp
    have hUniq : ∀ l : OneLongLeg 2 2, ∃ u : Dom l, ∀ v : Dom l, v = u := fun l => by
      have hpos : 0 < Fintype.card (Dom l) := Fintype.card_pos_iff.mpr (hEmp l)
      exact Fintype.card_eq_one_iff.mp (by have := hCard l; omega)
    let u : ∀ l : OneLongLeg 2 2, Dom l := fun l => (hUniq l).choose
    have hu : ∀ l (v : Dom l), v = u l := fun l => (hUniq l).choose_spec
    have hSub : ∀ (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
        (A : Finset (OneLongSite 2 2)) (O : Finset (OneLongLeg 2 2)) (b : LegAssign Dom O),
        evalSubTNK (oneLongThetaInc 2 2) T A O b = ∏ e ∈ A, T e (fun l => u l.1) := by
      intro T A O b; unfold evalSubTNK
      rw [Finset.sum_eq_single (fun l : ↥((A.biUnion (oneLongThetaInc 2 2)) \ O) => u l.1)]
      · have hEq : ∀ e : ↥A,
            T e.1 (fun l => if h : l.1 ∈ O then b ⟨l.1, h⟩ else u l.1) = T e.1 (fun l => u l.1) :=
          fun e => congrArg (T e.1) (funext fun l => by split_ifs <;> exact hu l.1 _)
        simp_rw [hEq]; exact Finset.prod_coe_sort A (fun e => T e (fun l => u l.1))
      · intro w _ hne; exfalso; exact hne (funext fun l => hu l.1 (w l))
      · intro h; exact absurd (Finset.mem_univ _) h
    let v (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e)) (e : OneLongSite 2 2) : K :=
      T e (fun l => u l.1)
    have hP : ∀ A ∈ theta322Prem false 1 713, (∏ e ∈ A, v T₀ e) = ∏ e ∈ A, v T₁ e := by
      intro A hA
      have hEq := congrFun (hPrem A hA) (fun l => u l.1)
      rwa [hSub T₀, hSub T₁] at hEq
    have hMemS : srcMaskScope 0 ∈ theta322Prem false 1 713 := by
      simp only [theta322Prem, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact Or.inl ⟨0, ⟨by decide, by decide⟩, rfl⟩
    have hMemR : ∀ j ∈ ([0, 3, 6, 7, 9] : List Nat), snkMaskScope j ∈ theta322Prem false 1 713 := by
      intro j hj
      simp only [theta322Prem, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine Or.inr ⟨j, ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    have hSrc : v T₀ .src = v T₁ .src := by
      have h := hP _ hMemS; have hSc : srcMaskScope 0 = {.src} := by decide
      rw [hSc] at h; simpa using h
    have hSnk : v T₀ .snk = v T₁ .snk := by
      have h := hP _ (hMemR 0 (by simp)); have hSc : snkMaskScope 0 = {.snk} := by decide
      rw [hSc] at h; simpa using h
    have hCD : v T₀ .snk * v T₀ (.short 0) * v T₀ (.short 1) =
        v T₁ .snk * v T₁ (.short 0) * v T₁ (.short 1) := by
      have h := hP _ (hMemR 3 (by simp))
      have hSc : snkMaskScope 3 = {.snk, .short 0, .short 1} := by decide
      rw [hSc, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    have hBD : v T₀ .snk * v T₀ (.long 1) * v T₀ (.short 1) =
        v T₁ .snk * v T₁ (.long 1) * v T₁ (.short 1) := by
      have h := hP _ (hMemR 6 (by simp))
      have hSc : snkMaskScope 6 = {.snk, .long 1, .short 1} := by decide
      rw [hSc, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    have hBCD : v T₀ .snk * v T₀ (.long 1) * v T₀ (.short 0) * v T₀ (.short 1) =
        v T₁ .snk * v T₁ (.long 1) * v T₁ (.short 0) * v T₁ (.short 1) := by
      have h := hP _ (hMemR 7 (by simp))
      have hSc : snkMaskScope 7 = {.snk, .long 1, .short 0, .short 1} := by decide
      rw [hSc, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    have hABC : v T₀ .snk * v T₀ (.long 0) * v T₀ (.long 1) * v T₀ (.short 0) =
        v T₁ .snk * v T₁ (.long 0) * v T₁ (.long 1) * v T₁ (.short 0) := by
      have h := hP _ (hMemR 9 (by simp))
      have hSc : snkMaskScope 9 = {.snk, .long 0, .long 1, .short 0} := by decide
      rw [hSc, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    apply hSep; funext x; unfold evalFullTNK
    rw [hSub T₀, hSub T₁, prod_univ_oneLongSite22, prod_univ_oneLongSite22]
    change v T₀ .src * v T₀ .snk * v T₀ (.long 0) * v T₀ (.long 1) * v T₀ (.short 0) * v T₀ (.short 1) =
      v T₁ .src * v T₁ .snk * v T₁ (.long 0) * v T₁ (.long 1) * v T₁ (.short 0) * v T₁ (.short 1)
    by_cases hZero : v T₀ .snk * v T₀ (.long 1) * v T₀ (.short 0) * v T₀ (.short 1) = 0
    · have hZero1 : v T₁ .snk * v T₁ (.long 1) * v T₁ (.short 0) * v T₁ (.short 1) = 0 := hBCD ▸ hZero
      calc v T₀ .src * v T₀ .snk * v T₀ (.long 0) * v T₀ (.long 1) * v T₀ (.short 0) * v T₀ (.short 1)
          = (v T₀ .src * v T₀ (.long 0)) * (v T₀ .snk * v T₀ (.long 1) * v T₀ (.short 0) * v T₀ (.short 1)) := by ring
        _ = (v T₁ .src * v T₁ (.long 0)) * (v T₁ .snk * v T₁ (.long 1) * v T₁ (.short 0) * v T₁ (.short 1)) := by
            rw [hZero, hZero1, mul_zero, mul_zero]
        _ = v T₁ .src * v T₁ .snk * v T₁ (.long 0) * v T₁ (.long 1) * v T₁ (.short 0) * v T₁ (.short 1) := by ring
    · have hK0 : v T₀ .snk ≠ 0 := fun h => hZero (by simp [h])
      have hB0 : v T₀ (.long 1) ≠ 0 := fun h => hZero (by simp [h])
      have hC0 : v T₀ (.short 0) ≠ 0 := fun h => hZero (by simp [h])
      have hD0 : v T₀ (.short 1) ≠ 0 := fun h => hZero (by simp [h])
      have hBDne : v T₀ .snk * v T₀ (.long 1) * v T₀ (.short 1) ≠ 0 := mul_ne_zero (mul_ne_zero hK0 hB0) hD0
      have hEqC : v T₀ (.short 0) = v T₁ (.short 0) := by
        apply mul_left_cancel₀ hBDne
        calc (v T₀ .snk * v T₀ (.long 1) * v T₀ (.short 1)) * v T₀ (.short 0)
            = v T₀ .snk * v T₀ (.long 1) * v T₀ (.short 0) * v T₀ (.short 1) := by ring
          _ = v T₁ .snk * v T₁ (.long 1) * v T₁ (.short 0) * v T₁ (.short 1) := hBCD
          _ = (v T₁ .snk * v T₁ (.long 1) * v T₁ (.short 1)) * v T₁ (.short 0) := by ring
          _ = (v T₀ .snk * v T₀ (.long 1) * v T₀ (.short 1)) * v T₁ (.short 0) := by rw [← hBD]
      have hKCne : v T₀ .snk * v T₀ (.short 0) ≠ 0 := mul_ne_zero hK0 hC0
      have hEqD : v T₀ (.short 1) = v T₁ (.short 1) := by
        apply mul_left_cancel₀ hKCne
        calc (v T₀ .snk * v T₀ (.short 0)) * v T₀ (.short 1)
            = v T₀ .snk * v T₀ (.short 0) * v T₀ (.short 1) := by ring
          _ = v T₁ .snk * v T₁ (.short 0) * v T₁ (.short 1) := hCD
          _ = (v T₀ .snk * v T₀ (.short 0)) * v T₁ (.short 1) := by rw [← hSnk, ← hEqC]
      calc v T₀ .src * v T₀ .snk * v T₀ (.long 0) * v T₀ (.long 1) * v T₀ (.short 0) * v T₀ (.short 1)
          = v T₀ .src * (v T₀ .snk * v T₀ (.long 0) * v T₀ (.long 1) * v T₀ (.short 0)) * v T₀ (.short 1) := by ring
        _ = v T₁ .src * (v T₁ .snk * v T₁ (.long 0) * v T₁ (.long 1) * v T₁ (.short 0)) * v T₁ (.short 1) := by
            rw [hSrc, hABC, hEqD]
        _ = v T₁ .src * v T₁ .snk * v T₁ (.long 0) * v T₁ (.long 1) * v T₁ (.short 0) * v T₁ (.short 1) := by ring

end ResidualSharpLowerBound


/-! ==========================================================================
## Section 4 — Kernel-Checked Border + Exhaustive `2^24` Coverage Verification
========================================================================== -/

section KernelBorderAndCoverage

def checkPosEntry (eq : Bool) (e : Nat × Nat × List Nat) : Bool :=
  (e.1 < 4096) && (e.2.1 < 4096) && checkWordPath eq e.1 e.2.1 e.2.2

def checkNegCharEntry (eq : Bool) (e : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (f, g, q, a, b, c, e', l, r) := e
  checkCharCert eq f g q a b c e' l r

private lemma pack24_lt {f g : Nat} (hf : f < 4096) (hg : g < 4096) : f ||| (g <<< 12) < 2 ^ 24 := by
  refine Nat.or_lt_two_pow (n := 24) (by omega) ?_
  rw [Nat.shiftLeft_eq]; omega

private lemma pack24_lo {f g : Nat} (hf : f < 4096) : (f ||| (g <<< 12)) &&& 4095 = f := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 12
  · have h12 : ∀ j : Fin 12, (4095 : Nat).testBit j.val = true := by decide
    have hnot : ¬ (12 ≤ k) := by omega
    simp [hnot, h12 ⟨k, hk⟩]
  · have h4 : (4095 : Nat).testBit k = false :=
      testBit_eq_false_of_lt_two_pow (x := 4095) (n := 12) (by norm_num) (by omega)
    have hf0 : f.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 12) (by omega) (by omega)
    simp [h4, hf0]

private lemma pack24_hi {f g : Nat} (hf : f < 4096) : (f ||| (g <<< 12)) >>> 12 = g := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hf0 : f.testBit (12 + k) = false := testBit_eq_false_of_lt_two_pow (n := 12) (by omega) (by omega)
  simp [hf0]

private lemma checkPosEntry_sound {eq : Bool} {e : Nat × Nat × List Nat}
    (h : checkPosEntry eq e = true) :
    let x := e.1 ||| (e.2.1 <<< 12)
    x < 2 ^ 24 ∧ PosEntails eq x := by
  rcases e with ⟨f, g, p⟩
  simp only [checkPosEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨pack24_lt h.1.1 h.1.2, ?_⟩
  intro K _; rw [pack24_lo h.1.1, pack24_hi h.1.1]
  exact checkWordPath_sound h.2

private lemma checkNegCharEntry_sound {eq : Bool}
    {e : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    (h : checkNegCharEntry eq e = true) :
    let x := e.1 ||| (e.2.1 <<< 12)
    x < 2 ^ 24 ∧ NegSep eq x := by
  rcases e with ⟨f, g, q, a, b, c, e', l, r⟩
  have hf : f < 4096 := by
    unfold checkNegCharEntry checkCharCert at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hg : g < 4096 := by
    unfold checkNegCharEntry checkCharCert at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨pack24_lt hf hg, ?_⟩
  unfold NegSep; rw [pack24_lo hf, pack24_hi hf]
  exact ⟨checkCharCert_sound_real h, TwinLE.mono (by omega) (checkCharCert_sound_complex h)⟩

private lemma btree_get_mem_toList {α : Type} (t : BTree α) (i : Nat) {a : α}
    (h : t.get i = some a) : a ∈ t.toList := by
  induction t generalizing i with
  | l x =>
    unfold BTree.get at h
    by_cases hi : i = 0
    · simp only [hi, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; simp [BTree.toList, h]
    · simp [hi] at h
  | n nL l r ihl ihr =>
    unfold BTree.get at h; simp only [BTree.toList, List.mem_append]
    by_cases hi : i < nL
    · simp only [hi, ↓reduceIte] at h; exact Or.inl (ihl i h)
    · simp only [hi, ↓reduceIte] at h; exact Or.inr (ihr (i - nL) h)

-- 12 kernel-checked positive border chunks for `eq = false` (689 orbits)
private lemma pos0Chunk0_ok : pos0Chunk0.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk1_ok : pos0Chunk1.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk2_ok : pos0Chunk2.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk3_ok : pos0Chunk3.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk4_ok : pos0Chunk4.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk5_ok : pos0Chunk5.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk6_ok : pos0Chunk6.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk7_ok : pos0Chunk7.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk8_ok : pos0Chunk8.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk9_ok : pos0Chunk9.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk10_ok : pos0Chunk10.all (checkPosEntry false) = true := by decide
private lemma pos0Chunk11_ok : pos0Chunk11.all (checkPosEntry false) = true := by decide

-- 6 kernel-checked positive border chunks for `eq = true` (332 orbits)
private lemma pos1Chunk0_ok : pos1Chunk0.all (checkPosEntry true) = true := by decide
private lemma pos1Chunk1_ok : pos1Chunk1.all (checkPosEntry true) = true := by decide
private lemma pos1Chunk2_ok : pos1Chunk2.all (checkPosEntry true) = true := by decide
private lemma pos1Chunk3_ok : pos1Chunk3.all (checkPosEntry true) = true := by decide
private lemma pos1Chunk4_ok : pos1Chunk4.all (checkPosEntry true) = true := by decide
private lemma pos1Chunk5_ok : pos1Chunk5.all (checkPosEntry true) = true := by decide

-- Kernel-checked negative character border chunks (`53` for `eq = false`, `14` for `eq = true`)
private lemma neg0CharCerts_ok : neg0CharCerts.all (checkNegCharEntry false) = true := by decide
private lemma neg1CharCerts_ok : neg1CharCerts.all (checkNegCharEntry true) = true := by decide

private def allPos0Certs : List (Nat × Nat × List Nat) :=
  pos0Chunk0 ++ pos0Chunk1 ++ pos0Chunk2 ++ pos0Chunk3 ++ pos0Chunk4 ++ pos0Chunk5 ++
  pos0Chunk6 ++ pos0Chunk7 ++ pos0Chunk8 ++ pos0Chunk9 ++ pos0Chunk10 ++ pos0Chunk11

private def allPos1Certs : List (Nat × Nat × List Nat) :=
  pos1Chunk0 ++ pos1Chunk1 ++ pos1Chunk2 ++ pos1Chunk3 ++ pos1Chunk4 ++ pos1Chunk5

set_option maxRecDepth 4096 in
private lemma pos0MaskTree_eq_map :
    pos0MaskTree.toList = allPos0Certs.map (fun e => e.1 ||| (e.2.1 <<< 12)) := by decide

set_option maxRecDepth 4096 in
private lemma pos1MaskTree_eq_map :
    pos1MaskTree.toList = allPos1Certs.map (fun e => e.1 ||| (e.2.1 <<< 12)) := by decide

private lemma neg0MaskTree_eq_map :
    neg0MaskTree.toList =
      neg0CharCerts.map (fun e => e.1 ||| (e.2.1 <<< 12)) ++
        [256 ||| (2708 <<< 12), 1 ||| (713 <<< 12), 16 ||| (2633 <<< 12)] := by decide

private lemma neg1MaskTree_eq_map :
    neg1MaskTree.toList = neg1CharCerts.map (fun e => e.1 ||| (e.2.1 <<< 12)) := by decide

private lemma pos0MaskTree_get_sound {i x : Nat} (h : pos0MaskTree.get i = some x) :
    x < 2 ^ 24 ∧ PosEntails false x := by
  have hMem : x ∈ allPos0Certs.map (fun e => e.1 ||| (e.2.1 <<< 12)) := by
    rw [← pos0MaskTree_eq_map]; exact btree_get_mem_toList pos0MaskTree i h
  rcases List.mem_map.mp hMem with ⟨e, he, rfl⟩
  have hAll : allPos0Certs.all (checkPosEntry false) = true := by
    simp only [allPos0Certs, List.all_append, pos0Chunk0_ok, pos0Chunk1_ok, pos0Chunk2_ok,
      pos0Chunk3_ok, pos0Chunk4_ok, pos0Chunk5_ok, pos0Chunk6_ok, pos0Chunk7_ok, pos0Chunk8_ok,
      pos0Chunk9_ok, pos0Chunk10_ok, pos0Chunk11_ok, Bool.and_self]
  exact checkPosEntry_sound (List.all_eq_true.mp hAll e he)

private lemma pos1MaskTree_get_sound {i x : Nat} (h : pos1MaskTree.get i = some x) :
    x < 2 ^ 24 ∧ PosEntails true x := by
  have hMem : x ∈ allPos1Certs.map (fun e => e.1 ||| (e.2.1 <<< 12)) := by
    rw [← pos1MaskTree_eq_map]; exact btree_get_mem_toList pos1MaskTree i h
  rcases List.mem_map.mp hMem with ⟨e, he, rfl⟩
  have hAll : allPos1Certs.all (checkPosEntry true) = true := by
    simp only [allPos1Certs, List.all_append, pos1Chunk0_ok, pos1Chunk1_ok, pos1Chunk2_ok,
      pos1Chunk3_ok, pos1Chunk4_ok, pos1Chunk5_ok, Bool.and_self]
  exact checkPosEntry_sound (List.all_eq_true.mp hAll e he)

private lemma neg0MaskTree_get_sound {i x : Nat} (h : neg0MaskTree.get i = some x) :
    x < 2 ^ 24 ∧ NegSep false x := by
  have hMem := btree_get_mem_toList neg0MaskTree i h
  rw [neg0MaskTree_eq_map, List.mem_append] at hMem
  rcases hMem with hCh | hHk
  · rcases List.mem_map.mp hCh with ⟨e, he, rfl⟩
    exact checkNegCharEntry_sound (List.all_eq_true.mp neg0CharCerts_ok e he)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hHk
    have hR2 : (2 : ℝ) ≠ 0 := by norm_num
    have hC2 : (2 : ℂ) ≠ 0 := by norm_num
    rcases hHk with rfl | rfl | rfl
    · refine ⟨pack24_lt (by omega) (by omega), ?_⟩
      unfold NegSep; rw [pack24_lo (by omega), pack24_hi (by omega)]
      exact ⟨(theta322_hankel_targets hR2).1.2.2, (theta322_hankel_targets hC2).1.2.2⟩
    · refine ⟨pack24_lt (by omega) (by omega), ?_⟩
      unfold NegSep; rw [pack24_lo (by omega), pack24_hi (by omega)]
      exact ⟨(theta322_hankel_targets hR2).2.1.2.2, (theta322_hankel_targets hC2).2.1.2.2⟩
    · refine ⟨pack24_lt (by omega) (by omega), ?_⟩
      unfold NegSep; rw [pack24_lo (by omega), pack24_hi (by omega)]
      exact ⟨(theta322_hankel_targets hR2).2.2.2.2, (theta322_hankel_targets hC2).2.2.2.2⟩

private lemma neg1MaskTree_get_sound {i x : Nat} (h : neg1MaskTree.get i = some x) :
    x < 2 ^ 24 ∧ NegSep true x := by
  have hMem : x ∈ neg1CharCerts.map (fun e => e.1 ||| (e.2.1 <<< 12)) := by
    rw [← neg1MaskTree_eq_map]; exact btree_get_mem_toList neg1MaskTree i h
  rcases List.mem_map.mp hMem with ⟨e, he, rfl⟩
  exact checkNegCharEntry_sound (List.all_eq_true.mp neg1CharCerts_ok e he)

/-! ### 4b. Unified `2^24` Orbit-Splitting Coverage Verifier (`checkStream`) -/

def checkOrbitSyms (lo hi b : Nat) : Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, accOm, rest => some (accOm, rest)
  | k + 1, accOm, s :: rest =>
    if s < 4 && applySym s lo == lo && applySym s hi == hi then
      checkOrbitSyms lo hi b k (accOm ||| applySym s (1 <<< b)) rest
    else none
  | _ + 1, _, [] => none

def checkStream (posTree negTree : BTree Nat) (frontBox : Nat → Nat × Nat) (nFront : Nat) :
    Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, lo, hi, code :: rest =>
    let tag := code &&& 7
    let arg := code >>> 3
    if tag == 0 then
      let ps := arg % 4; let pi := arg / 4
      match posTree.get pi with
      | some pm => let p := applySym ps pm; if (p &&& lo) == p then some rest else none
      | none => none
    else if tag == 1 then
      let ns := arg % 4; let ni := arg / 4
      match negTree.get ni with
      | some nm => let n := applySym ns nm; if (hi &&& n) == hi then some rest else none
      | none => none
    else if tag == 2 then
      if arg < 24 then
        match checkStream posTree negTree frontBox nFront fuel lo (hi &&& (all24 ^^^ (1 <<< arg))) rest with
        | some rest1 => checkStream posTree negTree frontBox nFront fuel (lo ||| (1 <<< arg)) hi rest1
        | none => none
      else none
    else if tag == 3 then
      let b := arg % 24; let k := arg / 24
      match checkOrbitSyms lo hi b k (1 <<< b) rest with
      | some (om, rest0) =>
        match checkStream posTree negTree frontBox nFront fuel lo (hi &&& (all24 ^^^ om)) rest0 with
        | some rest1 => checkStream posTree negTree frontBox nFront fuel (lo ||| (1 <<< b)) hi rest1
        | none => none
      | none => none
    else if tag == 4 then
      if arg < nFront && frontBox arg == (lo, hi) then some rest else none
    else none
  | _ + 1, _, _, [] => none

def IntervalCovered (eq : Bool) (lo hi : Nat) : Prop :=
  ∀ x : Nat, x < 2 ^ 24 → (lo &&& x) = lo → (x &&& hi) = x → Theta322Covered eq x

private lemma bit_sub_trans {a b c : Nat} (h1 : (a &&& b) = a) (h2 : (b &&& c) = b) : (a &&& c) = a := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1k := congrArg (fun n => n.testBit k) h1
  have h2k := congrArg (fun n => n.testBit k) h2
  rw [Nat.testBit_and] at h1k h2k ⊢
  revert h1k h2k; cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> decide

private lemma bit_clear_sub {x hi m : Nat} (hx : x < 2 ^ 24) (hhi : (x &&& hi) = x) (hzero : (x &&& m) = 0) :
    (x &&& (hi &&& (all24 ^^^ m))) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  have hhk := congrArg (fun n => n.testBit k) hhi
  have hzk := congrArg (fun n => n.testBit k) hzero
  rw [Nat.testBit_and] at hhk; rw [Nat.testBit_and, Nat.zero_testBit] at hzk
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor]
  by_cases hk : k < 24
  · have ha24 : ∀ j : Fin 24, all24.testBit j.val = true := by decide
    rw [ha24 ⟨k, hk⟩]
    revert hhk hzk; cases x.testBit k <;> cases hi.testBit k <;> cases m.testBit k <;> decide
  · have hx0 : x.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 24) hx (by omega)
    simp [hx0]

private lemma bit_set_sub {lo x b : Nat} (hlo : (lo &&& x) = lo) (hb : x.testBit b = true) :
    ((lo ||| (1 <<< b)) &&& x) = lo ||| (1 <<< b) := by
  apply Nat.eq_of_testBit_eq; intro k
  have hlk := congrArg (fun n => n.testBit k) hlo
  rw [Nat.testBit_and] at hlk; rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hbk : b = k
  · subst hbk; simp [hb]
  · have hsh : (decide (b ≤ k) && (1 : Nat).testBit (k - b)) = false := by
      by_cases hle : b ≤ k
      · simp [hle, testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (i := k - b) (by norm_num) (by omega)]
      · simp [hle]
    rw [hsh]; simpa using hlk

private lemma and_one_shiftLeft_ne_zero_iff {x b : Nat} : (x &&& (1 <<< b)) ≠ 0 ↔ x.testBit b = true := by
  constructor
  · intro hne; by_contra hF; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hbk : b = k
    · subst hbk; simp [Bool.eq_false_iff.mpr hF]
    · by_cases hle : b ≤ k
      · simp [hle, testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (i := k - b) (by norm_num) (by omega)]
      · simp [hle]
  · intro hb h0; have hk := congrArg (fun n => n.testBit b) h0
    simp [Nat.testBit_and, Nat.testBit_shiftLeft, hb] at hk

private lemma one_shiftLeft_lt24 {b : Nat} (hb : b < 24) : 1 <<< b < 2 ^ 24 := by
  rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hb

private lemma checkOrbitSyms_sound (lo hi b : Nat) :
    ∀ (k accOm : Nat) (rest : List Nat) (om : Nat) (rest0 : List Nat),
      checkOrbitSyms lo hi b k accOm rest = some (om, rest0) →
      ∀ x : Nat, x < 2 ^ 24 → (x &&& om) ≠ 0 →
        (x &&& accOm) ≠ 0 ∨
        ∃ s, s < 4 ∧ applySym s lo = lo ∧ applySym s hi = hi ∧ (x &&& applySym s (1 <<< b)) ≠ 0 := by
  intro k; induction k with
  | zero =>
    intro accOm rest om rest0 h x _ hx
    simp only [checkOrbitSyms, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact Or.inl hx
  | succ k ih =>
    intro accOm rest om rest0 h x hx hne
    cases rest with
    | nil => simp [checkOrbitSyms] at h
    | cons s rs =>
      unfold checkOrbitSyms at h
      by_cases hcond : (s < 4 && applySym s lo == lo && applySym s hi == hi) = true
      · simp only [hcond, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases ih (accOm ||| applySym s (1 <<< b)) rs om rest0 h x hx hne with hAcc | hEx
        · by_cases hA : (x &&& accOm) = 0
          · right; refine ⟨s, hcond.1.1, hcond.1.2, hcond.2, ?_⟩
            intro hS; apply hAcc; apply Nat.eq_of_testBit_eq; intro j
            have hAj := congrArg (fun n => n.testBit j) hA
            have hSj := congrArg (fun n => n.testBit j) hS
            rw [Nat.testBit_and, Nat.zero_testBit] at hAj hSj
            rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
            revert hAj hSj; cases x.testBit j <;> cases accOm.testBit j <;> cases (applySym s (1 <<< b)).testBit j <;> decide
          · exact Or.inl hA
        · exact Or.inr hEx
      · simp [Bool.eq_false_iff.mpr hcond] at h

private lemma checkStream_sound (eq : Bool) (posTree negTree : BTree Nat)
    (hPosTree : ∀ i pm, posTree.get i = some pm → pm < 2 ^ 24 ∧ PosEntails eq pm)
    (hNegTree : ∀ i nm, negTree.get i = some nm → nm < 2 ^ 24 ∧ NegSep eq nm)
    (frontBox : Nat → Nat × Nat) (nFront : Nat)
    (hFront : ∀ k, k < nFront → IntervalCovered eq (frontBox k).1 (frontBox k).2) :
    ∀ (fuel lo hi : Nat) (stream rest : List Nat),
      lo < 2 ^ 24 → hi < 2 ^ 24 →
      checkStream posTree negTree frontBox nFront fuel lo hi stream = some rest →
      IntervalCovered eq lo hi := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [checkStream] at h
  | succ fuel ih =>
    intro lo hi stream rest hlo hhi h
    cases stream with
    | nil => simp [checkStream] at h
    | cons code rs =>
      unfold checkStream at h
      set tag := code &&& 7; set arg := code >>> 3
      by_cases h0 : tag = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte] at h
        cases hget : posTree.get (arg / 4) with
        | none => rw [hget] at h; simp at h
        | some pm =>
          rw [hget] at h; dsimp only at h
          by_cases hsub : ((applySym (arg % 4) pm &&& lo) == applySym (arg % 4) pm) = true
          · simp only [hsub, ↓reduceIte] at h
            rcases hPosTree _ _ hget with ⟨hpmLt, hpmPos⟩
            have hpPos := (applySym_pos_iff eq (arg % 4) hpmLt).mpr hpmPos
            intro x _ hloX _
            exact Or.inl (posEntails_mono (bit_sub_trans (beq_iff_eq.mp hsub) hloX) hpPos)
          · simp [Bool.eq_false_iff.mpr hsub] at h
      · simp only [h0, beq_iff_eq, ↓reduceIte] at h
        by_cases h1 : tag = 1
        · simp only [h1, ↓reduceIte] at h
          cases hget : negTree.get (arg / 4) with
          | none => rw [hget] at h; simp at h
          | some nm =>
            rw [hget] at h; dsimp only at h
            by_cases hsub : (hi &&& applySym (arg % 4) nm) = hi
            · rcases hNegTree _ _ hget with ⟨hnmLt, hnmNeg⟩
              have hnNeg := (applySym_neg_iff eq (arg % 4) hnmLt).mpr hnmNeg
              intro x _ _ hxHi
              exact Or.inr (negSep_anti (bit_sub_trans hxHi hsub) hnNeg)
            · simp [hsub] at h
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : tag = 2
          · simp only [h2, ↓reduceIte] at h
            by_cases hb : arg < 24
            · simp only [hb, ↓reduceIte] at h
              cases hc0 : checkStream posTree negTree frontBox nFront fuel lo (hi &&& (all24 ^^^ (1 <<< arg))) rs with
              | none => rw [hc0] at h; simp at h
              | some rs1 =>
                rw [hc0] at h; dsimp only at h
                have hHi0 : hi &&& (all24 ^^^ (1 <<< arg)) < 2 ^ 24 := lt_of_le_of_lt Nat.and_le_left hhi
                have hLo1 : lo ||| (1 <<< arg) < 2 ^ 24 := Nat.or_lt_two_pow (n := 24) hlo (one_shiftLeft_lt24 hb)
                have hCov0 := ih lo _ rs rs1 hlo hHi0 hc0
                have hCov1 := ih _ hi rs1 rest hLo1 hhi h
                intro x hx hloX hxHi
                by_cases htb : x.testBit arg = true
                · exact hCov1 x hx (bit_set_sub hloX htb) hxHi
                · have hzero : (x &&& (1 <<< arg)) = 0 := by
                    by_contra hne; exact htb (and_one_shiftLeft_ne_zero_iff.mp hne)
                  exact hCov0 x hx hloX (bit_clear_sub hx hxHi hzero)
            · simp [hb] at h
          · simp only [h2, ↓reduceIte] at h
            by_cases h3 : tag = 3
            · simp only [h3, ↓reduceIte] at h
              set b := arg % 24
              have hb : b < 24 := Nat.mod_lt arg (by omega)
              cases horb : checkOrbitSyms lo hi b (arg / 24) (1 <<< b) rs with
              | none => rw [horb] at h; simp at h
              | some pair =>
                rcases pair with ⟨om, rs0⟩
                rw [horb] at h; dsimp only at h
                cases hc0 : checkStream posTree negTree frontBox nFront fuel lo (hi &&& (all24 ^^^ om)) rs0 with
                | none => rw [hc0] at h; simp at h
                | some rs1 =>
                  rw [hc0] at h; dsimp only at h
                  have hHi0 : hi &&& (all24 ^^^ om) < 2 ^ 24 := lt_of_le_of_lt Nat.and_le_left hhi
                  have hLo1 : lo ||| (1 <<< b) < 2 ^ 24 := Nat.or_lt_two_pow (n := 24) hlo (one_shiftLeft_lt24 hb)
                  have hCov0 := ih lo _ rs0 rs1 hlo hHi0 hc0
                  have hCov1 := ih _ hi rs1 rest hLo1 hhi h
                  intro x hx hloX hxHi
                  by_cases hOm0 : (x &&& om) = 0
                  · exact hCov0 x hx hloX (bit_clear_sub hx hxHi hOm0)
                  · rcases checkOrbitSyms_sound lo hi b (arg / 24) (1 <<< b) rs om rs0 horb x hx hOm0 with
                      hBase | ⟨s, hs4, hSlo, hShi, hSbit⟩
                    · exact hCov1 x hx (bit_set_sub hloX (and_one_shiftLeft_ne_zero_iff.mp hBase)) hxHi
                    · set x' := applySym s x
                      have hx'Lt : x' < 2 ^ 24 := applySym_lt s hx
                      have hloX' : (lo &&& x') = lo := by
                        rw [← hSlo, ← applySym_and hs4 hlo hx, hloX]
                      have hx'Hi : (x' &&& hi) = x' := by
                        rw [← hShi, ← applySym_and hs4 hx hhi, hxHi]
                      have htb' : x'.testBit b = true := by
                        apply and_one_shiftLeft_ne_zero_iff.mp
                        intro h0; apply hSbit
                        have hBitLt : 1 <<< b < 2 ^ 24 := one_shiftLeft_lt24 hb
                        have hSymBitLt : applySym s (1 <<< b) < 2 ^ 24 := applySym_lt s hBitLt
                        have hInvAnd : applySym s (x &&& applySym s (1 <<< b)) = x' &&& (1 <<< b) := by
                          rw [applySym_and hs4 hx hSymBitLt, applySym_invol hs4 hBitLt]
                        have hInv0 : applySym s (x &&& applySym s (1 <<< b)) = 0 := hInvAnd.trans h0
                        rw [← applySym_invol hs4 (lt_of_le_of_lt Nat.and_le_left hx), hInv0]
                        exact applySym_zero s
                      exact (applySym_covered_iff eq s hx).mp
                        (hCov1 x' hx'Lt (bit_set_sub hloX' htb') hx'Hi)
            · simp only [h3, ↓reduceIte] at h
              by_cases h4 : tag = 4
              · simp only [h4, ↓reduceIte] at h
                by_cases hf : (arg < nFront && frontBox arg == (lo, hi)) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
                  have hC := hFront arg hf.1; rwa [hf.2] at hC
                · simp [Bool.eq_false_iff.mpr hf] at h
              · simp [h4] at h

-- 23 kernel-checked coverage chunks for `eq = false`
private lemma cover0Chunk0_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 0).1 (cover0Box 0).2 cover0Chunk0 = some [] := by decide
private lemma cover0Chunk1_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 1).1 (cover0Box 1).2 cover0Chunk1 = some [] := by decide
private lemma cover0Chunk2_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 2).1 (cover0Box 2).2 cover0Chunk2 = some [] := by decide
private lemma cover0Chunk3_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 3).1 (cover0Box 3).2 cover0Chunk3 = some [] := by decide
private lemma cover0Chunk4_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 4).1 (cover0Box 4).2 cover0Chunk4 = some [] := by decide
private lemma cover0Chunk5_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 5).1 (cover0Box 5).2 cover0Chunk5 = some [] := by decide
private lemma cover0Chunk6_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 6).1 (cover0Box 6).2 cover0Chunk6 = some [] := by decide
private lemma cover0Chunk7_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 7).1 (cover0Box 7).2 cover0Chunk7 = some [] := by decide
private lemma cover0Chunk8_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 8).1 (cover0Box 8).2 cover0Chunk8 = some [] := by decide
private lemma cover0Chunk9_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 9).1 (cover0Box 9).2 cover0Chunk9 = some [] := by decide
private lemma cover0Chunk10_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 10).1 (cover0Box 10).2 cover0Chunk10 = some [] := by decide
private lemma cover0Chunk11_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 11).1 (cover0Box 11).2 cover0Chunk11 = some [] := by decide
private lemma cover0Chunk12_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 12).1 (cover0Box 12).2 cover0Chunk12 = some [] := by decide
private lemma cover0Chunk13_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 13).1 (cover0Box 13).2 cover0Chunk13 = some [] := by decide
private lemma cover0Chunk14_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 14).1 (cover0Box 14).2 cover0Chunk14 = some [] := by decide
private lemma cover0Chunk15_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 15).1 (cover0Box 15).2 cover0Chunk15 = some [] := by decide
private lemma cover0Chunk16_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 16).1 (cover0Box 16).2 cover0Chunk16 = some [] := by decide
private lemma cover0Chunk17_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 17).1 (cover0Box 17).2 cover0Chunk17 = some [] := by decide
private lemma cover0Chunk18_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 18).1 (cover0Box 18).2 cover0Chunk18 = some [] := by decide
private lemma cover0Chunk19_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 19).1 (cover0Box 19).2 cover0Chunk19 = some [] := by decide
private lemma cover0Chunk20_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 20).1 (cover0Box 20).2 cover0Chunk20 = some [] := by decide
private lemma cover0Chunk21_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 21).1 (cover0Box 21).2 cover0Chunk21 = some [] := by decide
private lemma cover0Chunk22_ok : checkStream pos0MaskTree neg0MaskTree (fun _ => (0, 0)) 0 64 (cover0Box 22).1 (cover0Box 22).2 cover0Chunk22 = some [] := by decide
private lemma cover0Root_ok : checkStream pos0MaskTree neg0MaskTree cover0Box numcover0Chunks 64 0 all24 cover0RootStream = some [] := by decide
private lemma cover0Box_lt : ∀ k : Fin 23, (cover0Box k.val).1 < 2 ^ 24 ∧ (cover0Box k.val).2 < 2 ^ 24 := by decide

-- 8 kernel-checked coverage chunks for `eq = true`
private lemma cover1Chunk0_ok : checkStream pos1MaskTree neg1MaskTree (fun _ => (0, 0)) 0 64 (cover1Box 0).1 (cover1Box 0).2 cover1Chunk0 = some [] := by decide
private lemma cover1Chunk1_ok : checkStream pos1MaskTree neg1MaskTree (fun _ => (0, 0)) 0 64 (cover1Box 1).1 (cover1Box 1).2 cover1Chunk1 = some [] := by decide
private lemma cover1Chunk2_ok : checkStream pos1MaskTree neg1MaskTree (fun _ => (0, 0)) 0 64 (cover1Box 2).1 (cover1Box 2).2 cover1Chunk2 = some [] := by decide
private lemma cover1Chunk3_ok : checkStream pos1MaskTree neg1MaskTree (fun _ => (0, 0)) 0 64 (cover1Box 3).1 (cover1Box 3).2 cover1Chunk3 = some [] := by decide
private lemma cover1Chunk4_ok : checkStream pos1MaskTree neg1MaskTree (fun _ => (0, 0)) 0 64 (cover1Box 4).1 (cover1Box 4).2 cover1Chunk4 = some [] := by decide
private lemma cover1Chunk5_ok : checkStream pos1MaskTree neg1MaskTree (fun _ => (0, 0)) 0 64 (cover1Box 5).1 (cover1Box 5).2 cover1Chunk5 = some [] := by decide
private lemma cover1Chunk6_ok : checkStream pos1MaskTree neg1MaskTree (fun _ => (0, 0)) 0 64 (cover1Box 6).1 (cover1Box 6).2 cover1Chunk6 = some [] := by decide
private lemma cover1Chunk7_ok : checkStream pos1MaskTree neg1MaskTree (fun _ => (0, 0)) 0 64 (cover1Box 7).1 (cover1Box 7).2 cover1Chunk7 = some [] := by decide
private lemma cover1Root_ok : checkStream pos1MaskTree neg1MaskTree cover1Box numcover1Chunks 64 0 all24 cover1RootStream = some [] := by decide
private lemma cover1Box_lt : ∀ k : Fin 8, (cover1Box k.val).1 < 2 ^ 24 ∧ (cover1Box k.val).2 < 2 ^ 24 := by decide

private lemma cover0Front_covered (k : Nat) (hk : k < numcover0Chunks) :
    IntervalCovered false (cover0Box k).1 (cover0Box k).2 := by
  have hlt := cover0Box_lt ⟨k, hk⟩
  have hVac : ∀ j, j < 0 → IntervalCovered false ((fun _ => (0, 0)) j).1 ((fun _ => (0, 0)) j).2 :=
    fun _ hj => absurd hj (Nat.not_lt_zero _)
  match k, hk, hlt with
  | 0, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk0_ok
  | 1, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk1_ok
  | 2, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk2_ok
  | 3, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk3_ok
  | 4, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk4_ok
  | 5, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk5_ok
  | 6, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk6_ok
  | 7, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk7_ok
  | 8, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk8_ok
  | 9, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk9_ok
  | 10, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk10_ok
  | 11, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk11_ok
  | 12, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk12_ok
  | 13, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk13_ok
  | 14, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk14_ok
  | 15, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk15_ok
  | 16, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk16_ok
  | 17, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk17_ok
  | 18, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk18_ok
  | 19, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk19_ok
  | 20, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk20_ok
  | 21, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk21_ok
  | 22, _, hlt => exact checkStream_sound false _ _ (fun _ _ => pos0MaskTree_get_sound) (fun _ _ => neg0MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover0Chunk22_ok
  | _ + 23, hk, _ => exfalso; simp only [numcover0Chunks] at hk; omega

private lemma cover1Front_covered (k : Nat) (hk : k < numcover1Chunks) :
    IntervalCovered true (cover1Box k).1 (cover1Box k).2 := by
  have hlt := cover1Box_lt ⟨k, hk⟩
  have hVac : ∀ j, j < 0 → IntervalCovered true ((fun _ => (0, 0)) j).1 ((fun _ => (0, 0)) j).2 :=
    fun _ hj => absurd hj (Nat.not_lt_zero _)
  match k, hk, hlt with
  | 0, _, hlt => exact checkStream_sound true _ _ (fun _ _ => pos1MaskTree_get_sound) (fun _ _ => neg1MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover1Chunk0_ok
  | 1, _, hlt => exact checkStream_sound true _ _ (fun _ _ => pos1MaskTree_get_sound) (fun _ _ => neg1MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover1Chunk1_ok
  | 2, _, hlt => exact checkStream_sound true _ _ (fun _ _ => pos1MaskTree_get_sound) (fun _ _ => neg1MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover1Chunk2_ok
  | 3, _, hlt => exact checkStream_sound true _ _ (fun _ _ => pos1MaskTree_get_sound) (fun _ _ => neg1MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover1Chunk3_ok
  | 4, _, hlt => exact checkStream_sound true _ _ (fun _ _ => pos1MaskTree_get_sound) (fun _ _ => neg1MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover1Chunk4_ok
  | 5, _, hlt => exact checkStream_sound true _ _ (fun _ _ => pos1MaskTree_get_sound) (fun _ _ => neg1MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover1Chunk5_ok
  | 6, _, hlt => exact checkStream_sound true _ _ (fun _ _ => pos1MaskTree_get_sound) (fun _ _ => neg1MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover1Chunk6_ok
  | 7, _, hlt => exact checkStream_sound true _ _ (fun _ _ => pos1MaskTree_get_sound) (fun _ _ => neg1MaskTree_get_sound) _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 cover1Chunk7_ok
  | _ + 8, hk, _ => exfalso; simp only [numcover1Chunks] at hk; omega

/-- **Exhaustive `2^24` Coverage Theorem (Both `eq = false` and `eq = true`):**
EVERY 24-bit mask pair `x < 2^24` (with or without observed `BA`) either entails over EVERY field `K`
or admits width-`≤ 2` separating twins over BOTH `ℝ` and `ℂ`! -/
theorem theta322_all_covered (eq : Bool) (x : Nat) (hx : x < 2 ^ 24) : Theta322Covered eq x := by
  have hAndAll : (x &&& all24) = x := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
    by_cases hk : k < 24
    · have ha24 : ∀ j : Fin 24, all24.testBit j.val = true := by decide
      simp [ha24 ⟨k, hk⟩]
    · have hx0 : x.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 24) hx (by omega)
      simp [hx0]
  cases eq
  · have hRoot : IntervalCovered false 0 all24 :=
      checkStream_sound false pos0MaskTree neg0MaskTree (fun _ _ => pos0MaskTree_get_sound)
        (fun _ _ => neg0MaskTree_get_sound) cover0Box numcover0Chunks cover0Front_covered 64 0 all24
        cover0RootStream [] (by norm_num) (by decide) cover0Root_ok
    exact hRoot x hx (by simp) hAndAll
  · have hRoot : IntervalCovered true 0 all24 :=
      checkStream_sound true pos1MaskTree neg1MaskTree (fun _ _ => pos1MaskTree_get_sound)
        (fun _ _ => neg1MaskTree_get_sound) cover1Box numcover1Chunks cover1Front_covered 64 0 all24
        cover1RootStream [] (by norm_num) (by decide) cover1Root_ok
    exact hRoot x hx (by simp) hAndAll

/-- No-singleton cutoff `2` over `ℝ` (all `2 × 2^24` suites). -/
theorem theta322_noSingleton_cutoff_two_real (eq : Bool) (f g : Nat) (hf : f < 4096) (hg : g < 4096) :
    ¬ HyperTNEntailsK ℝ (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) (theta322Prem eq f g)) ↔
      TwinLE ℝ (oneLongThetaInc 2 2) (theta322Prem eq f g) 2 := by
  refine ⟨fun hNot => ?_, TwinLE.not_hyperTNEntailsK⟩
  rcases theta322_all_covered eq (f ||| (g <<< 12)) (pack24_lt hf hg) with hPos | hNeg
  · exfalso; apply hNot; have hR := hPos ℝ; rwa [pack24_lo hf, pack24_hi hf] at hR
  · have hTw := hNeg.1; rwa [pack24_lo hf, pack24_hi hf] at hTw

/-- No-singleton cutoff `2` over `ℂ` (all `2 × 2^24` suites). -/
theorem theta322_noSingleton_cutoff_two_complex (eq : Bool) (f g : Nat) (hf : f < 4096) (hg : g < 4096) :
    ¬ HyperTNEntailsK ℂ (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) (theta322Prem eq f g)) ↔
      TwinLE ℂ (oneLongThetaInc 2 2) (theta322Prem eq f g) 2 := by
  refine ⟨fun hNot => ?_, TwinLE.not_hyperTNEntailsK⟩
  rcases theta322_all_covered eq (f ||| (g <<< 12)) (pack24_lt hf hg) with hPos | hNeg
  · exfalso; apply hNot; have hC := hPos ℂ; rwa [pack24_lo hf, pack24_hi hf] at hC
  · have hTw := hNeg.2; rwa [pack24_lo hf, pack24_hi hf] at hTw

end KernelBorderAndCoverage


/-! ==========================================================================
## Section 5 — Observed-Singleton Reductions & Headline Sharp Cutoff `2` Theorems
========================================================================== -/

section ObservedSingletonsAndHeadlines

/-! ### 5a. Deleting an Observed Serial Site `long 0` via Rank Factorization `A = ι ∘ π` -/

/-- Drop arm `0` from `U' : Finset (Fin 3)` to obtain a short-arm subset of `Fin 2`. -/
def dropArm0 (U' : Finset (Fin 3)) : Finset (Fin 2) :=
  Finset.univ.filter fun a : Fin 2 => (⟨a.val + 1, by omega⟩ : Fin 3) ∈ U'

/-- Lift a short-arm subset `U : Finset (Fin 2)` into `Fin 3` (with optional arm `0`). -/
def liftShortArm (has0 : Bool) (U : Finset (Fin 2)) : Finset (Fin 3) :=
  (if has0 then {0} else ∅) ∪ U.image (fun a : Fin 2 => ⟨a.val + 1, by omega⟩)

lemma dropArm0_liftShortArm (has0 : Bool) (U : Finset (Fin 2)) :
    dropArm0 (liftShortArm has0 U) = U := by
  ext a; fin_cases a <;> simp [dropArm0, liftShortArm] <;> cases has0 <;> simp

lemma mem0_liftShortArm (has0 : Bool) (U : Finset (Fin 2)) :
    (0 : Fin 3) ∈ liftShortArm has0 U ↔ has0 = true := by
  cases has0 <;> simp [liftShortArm]

lemma mem1_liftShortArm (has0 : Bool) (U : Finset (Fin 2)) :
    (1 : Fin 3) ∈ liftShortArm has0 U ↔ (0 : Fin 2) ∈ U := by
  unfold liftShortArm; cases has0 <;> simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, Finset.mem_image, false_or]
  · constructor
    · rintro ⟨a, ha, h⟩; fin_cases a; exact ha; exact absurd (congrArg Fin.val h) (by decide)
    · intro ha; exact ⟨0, ha, rfl⟩
  · constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact absurd h (by decide)
      · fin_cases a; exact ha; exact absurd (congrArg Fin.val h) (by decide)
    · intro ha; exact Or.inr ⟨0, ha, rfl⟩

lemma mem2_liftShortArm (has0 : Bool) (U : Finset (Fin 2)) :
    (2 : Fin 3) ∈ liftShortArm has0 U ↔ (1 : Fin 2) ∈ U := by
  unfold liftShortArm; cases has0 <;> simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, Finset.mem_image, false_or]
  · constructor
    · rintro ⟨a, ha, h⟩; fin_cases a; exact absurd (congrArg Fin.val h) (by decide); exact ha
    · intro ha; exact ⟨1, ha, rfl⟩
  · constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact absurd h (by decide)
      · fin_cases a; exact absurd (congrArg Fin.val h) (by decide); exact ha
    · intro ha; exact Or.inr ⟨1, ha, rfl⟩

/-- Reduced `Θ(2,2,2)` (`thetaMArmInc 3`) source/sink/midpoint premise family after contracting
an observed serial site `{long 0}` (`A`). -/
def contractLong0Src (P : OneLongSeparateTheta 2 2) : Finset (Finset (Fin 3)) :=
  P.srcPrems.image fun p => liftShortArm (decide (p.1 = 2)) p.2

def contractLong0Snk (P : OneLongSeparateTheta 2 2) : Finset (Finset (Fin 3)) :=
  P.snkPrems.image fun p => liftShortArm (decide (p.1 ≠ 2)) p.2

def contractLong0Fix (P : OneLongSeparateTheta 2 2) : Finset (Fin 3) :=
  (if ((1 : Fin 3), (2 : Fin 3)) ∈ P.intervals ∨ ((0 : Fin 3), (2 : Fin 3)) ∈ P.intervals then {0} else ∅) ∪
  (if P.fixedShort 0 = true then {1} else ∅) ∪
  (if P.fixedShort 1 = true then {2} else ∅)

private lemma boundaryLegs_short0 :
    boundaryLegs (oneLongThetaInc 2 2) {.short 0} = {.shortIn 0, .shortOut 0} := by decide

private lemma boundaryLegs_short1 :
    boundaryLegs (oneLongThetaInc 2 2) {.short 1} = {.shortIn 1, .shortOut 1} := by decide

private lemma evalSubTNK_short0 {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    {O : Finset (OneLongLeg 2 2)} (b : LegAssign Dom O)
    (hO : O = {.shortIn 0, .shortOut 0}) :
    evalSubTNK (oneLongThetaInc 2 2) T {.short 0} O b =
      t322C T (b ⟨.shortIn 0, by rw [hO]; simp⟩)
        (b ⟨.shortOut 0, by rw [hO]; simp⟩) := by
  have hInt : (({.short 0} : Finset (OneLongSite 2 2)).biUnion (oneLongThetaInc 2 2)) \ O = ∅ := by
    rw [hO]; decide
  unfold evalSubTNK
  let w0 : LegAssign Dom ((({.short 0} : Finset (OneLongSite 2 2)).biUnion (oneLongThetaInc 2 2)) \ O) :=
    fun l => False.elim (Finset.notMem_empty l.1 (hInt ▸ l.2))
  rw [Finset.sum_eq_single w0]
  · rw [Finset.prod_eq_single ⟨.short 0, Finset.mem_singleton_self _⟩]
    · unfold t322C; congr 1; funext ⟨leg, hleg⟩
      cases leg with
      | shortIn a =>
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases ha with rfl | rfl
        · have hIn : OneLongLeg.shortIn 0 ∈ O := by rw [hO]; simp
          simp only [hIn, ↓reduceDIte]; rfl
        · exact False.elim (by simp [oneLongThetaInc] at hleg)
      | shortOut a =>
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases ha with rfl | rfl
        · have hIn : OneLongLeg.shortOut 0 ∈ O := by rw [hO]; simp
          simp only [hIn, ↓reduceDIte]; rfl
        · exact False.elim (by simp [oneLongThetaInc] at hleg)
      | longWire _ => exact False.elim (by simp [oneLongThetaInc] at hleg)
    · intro ⟨e, he⟩ _ hne; exfalso; exact hne (Subtype.ext (Finset.mem_singleton.mp he))
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hne; exfalso; exact hne (funext fun l => False.elim (Finset.notMem_empty l.1 (hInt ▸ l.2)))
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma evalSubTNK_short1 {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    {O : Finset (OneLongLeg 2 2)} (b : LegAssign Dom O)
    (hO : O = {.shortIn 1, .shortOut 1}) :
    evalSubTNK (oneLongThetaInc 2 2) T {.short 1} O b =
      t322D T (b ⟨.shortIn 1, by rw [hO]; simp⟩)
        (b ⟨.shortOut 1, by rw [hO]; simp⟩) := by
  have hInt : (({.short 1} : Finset (OneLongSite 2 2)).biUnion (oneLongThetaInc 2 2)) \ O = ∅ := by
    rw [hO]; decide
  unfold evalSubTNK
  let w0 : LegAssign Dom ((({.short 1} : Finset (OneLongSite 2 2)).biUnion (oneLongThetaInc 2 2)) \ O) :=
    fun l => False.elim (Finset.notMem_empty l.1 (hInt ▸ l.2))
  rw [Finset.sum_eq_single w0]
  · rw [Finset.prod_eq_single ⟨.short 1, Finset.mem_singleton_self _⟩]
    · unfold t322D; congr 1; funext ⟨leg, hleg⟩
      cases leg with
      | shortIn a =>
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases ha with rfl | rfl
        · exact False.elim (by simp [oneLongThetaInc] at hleg)
        · have hIn : OneLongLeg.shortIn 1 ∈ O := by rw [hO]; simp
          simp only [hIn, ↓reduceDIte]; rfl
      | shortOut a =>
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases ha with rfl | rfl
        · exact False.elim (by simp [oneLongThetaInc] at hleg)
        · have hIn : OneLongLeg.shortOut 1 ∈ O := by rw [hO]; simp
          simp only [hIn, ↓reduceDIte]; rfl
      | longWire _ => exact False.elim (by simp [oneLongThetaInc] at hleg)
    · intro ⟨e, he⟩ _ hne; exfalso; exact hne (Subtype.ext (Finset.mem_singleton.mp he))
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hne; exfalso; exact hne (funext fun l => False.elim (Finset.notMem_empty l.1 (hInt ▸ l.2)))
  · intro h; exact absurd (Finset.mem_univ _) h

private abbrev redDom3 (Dom : OneLongLeg 2 2 → Type) (r : Nat) : Fin 3 × Bool → Type
  | (⟨0, _⟩, false) => Fin r
  | (⟨0, _⟩, true)  => Dom (.longWire 2)
  | (⟨1, _⟩, false) => Dom (.shortIn 0)
  | (⟨1, _⟩, true)  => Dom (.shortOut 0)
  | (⟨2, _⟩, false) => Dom (.shortIn 1)
  | (⟨2, _⟩, true)  => Dom (.shortOut 1)

@[instance_reducible]
private def instFintypeRedDom3 (Dom : OneLongLeg 2 2 → Type) [∀ l, Fintype (Dom l)] (r : Nat) :
    ∀ l : Fin 3 × Bool, Fintype (redDom3 Dom r l)
  | (⟨0, _⟩, false) => inferInstanceAs (Fintype (Fin r))
  | (⟨0, _⟩, true)  => inferInstanceAs (Fintype (Dom (.longWire 2)))
  | (⟨1, _⟩, false) => inferInstanceAs (Fintype (Dom (.shortIn 0)))
  | (⟨1, _⟩, true)  => inferInstanceAs (Fintype (Dom (.shortOut 0)))
  | (⟨2, _⟩, false) => inferInstanceAs (Fintype (Dom (.shortIn 1)))
  | (⟨2, _⟩, true)  => inferInstanceAs (Fintype (Dom (.shortOut 1)))

@[instance_reducible]
private def instDecEqRedDom3 (Dom : OneLongLeg 2 2 → Type) [∀ l, DecidableEq (Dom l)] (r : Nat) :
    ∀ l : Fin 3 × Bool, DecidableEq (redDom3 Dom r l)
  | (⟨0, _⟩, false) => inferInstanceAs (DecidableEq (Fin r))
  | (⟨0, _⟩, true)  => inferInstanceAs (DecidableEq (Dom (.longWire 2)))
  | (⟨1, _⟩, false) => inferInstanceAs (DecidableEq (Dom (.shortIn 0)))
  | (⟨1, _⟩, true)  => inferInstanceAs (DecidableEq (Dom (.shortOut 0)))
  | (⟨2, _⟩, false) => inferInstanceAs (DecidableEq (Dom (.shortIn 1)))
  | (⟨2, _⟩, true)  => inferInstanceAs (DecidableEq (Dom (.shortOut 1)))

attribute [local instance] instFintypeRedDom3 instDecEqRedDom3

private def redArm {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    {r : Nat} (d : Fin r → Dom (.longWire 1) → K)
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e)) :
    ∀ i : Fin 3, redDom3 Dom r (i, false) → redDom3 Dom r (i, true) → K
  | ⟨0, _⟩ => fun j x2 => ∑ x1 : Dom (.longWire 1), d j x1 * t322B T x1 x2
  | ⟨1, _⟩ => fun c0 c1 => t322C T c0 c1
  | ⟨2, _⟩ => fun d0 d1 => t322D T d0 d1

private def redMkRed {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    {r : Nat} (c : Fin r → Dom (.longWire 0) → K) (d : Fin r → Dom (.longWire 1) → K)
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e)) :
    ∀ e : Fin (3 + 2), HNTensorK K (redDom3 Dom r) (thetaMArmInc 3 e) :=
  mkThetaTN
    (fun x => ∑ x0 : Dom (.longWire 0), t322Src T x0 (x 1) (x 2) * c (x 0) x0)
    (fun y => t322Snk T (y 0) (y 1) (y 2))
    (redArm d T)

private lemma contractLong0_redSrcFormula {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {r : Nat} {c : Fin r → Dom (.longWire 0) → K} {d : Fin r → Dom (.longWire 1) → K}
    (T₀ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (hFac : ∀ x y, t322A T₀ x y = ∑ j : Fin r, c j x * d j y)
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (has0 : Bool) (U : Finset (Fin 2))
    (b : LegAssign (redDom3 Dom r) (boundaryLegs (thetaMArmInc 3) (sourceScope (liftShortArm has0 U)))) :
    let bc : Dom (srcShortLeg U 0) :=
      if h0 : (0 : Fin 2) ∈ U then
        cast (by rw [srcShortLeg]; simp only [h0, ↓reduceIte]) (b ⟨(1, true), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem1_liftShortArm, h0])⟩)
      else cast (by rw [srcShortLeg]; simp only [h0, ↓reduceIte]) (b ⟨(1, false), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem1_liftShortArm, h0])⟩)
    let bd : Dom (srcShortLeg U 1) :=
      if h1 : (1 : Fin 2) ∈ U then
        cast (by rw [srcShortLeg]; simp only [h1, ↓reduceIte]) (b ⟨(2, true), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem2_liftShortArm, h1])⟩)
      else cast (by rw [srcShortLeg]; simp only [h1, ↓reduceIte]) (b ⟨(2, false), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem2_liftShortArm, h1])⟩)
    evalSubTNK (thetaMArmInc 3) (redMkRed c d T) (sourceScope (liftShortArm has0 U))
        (boundaryLegs (thetaMArmInc 3) (sourceScope (liftShortArm has0 U))) b =
      if h0 : has0 = true then
        let x2 : Dom (.longWire 2) := b ⟨(0, true), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem0_liftShortArm, h0])⟩
        ∑ x0 : Dom (.longWire 0), ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
          t322Src T x0 c0 d0 * (∑ x1 : Dom (.longWire 1), t322A T₀ x0 x1 * t322B T x1 x2) *
          (if hC : (0 : Fin 2) ∈ U then t322C T c0 (cast (by rw [srcShortLeg]; simp only [hC, ↓reduceIte]) bc)
           else if c0 = cast (by rw [srcShortLeg]; simp only [hC, ↓reduceIte]) bc then 1 else 0) *
          (if hD : (1 : Fin 2) ∈ U then t322D T d0 (cast (by rw [srcShortLeg]; simp only [hD, ↓reduceIte]) bd)
           else if d0 = cast (by rw [srcShortLeg]; simp only [hD, ↓reduceIte]) bd then 1 else 0)
      else
        let j : Fin r := b ⟨(0, false), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem0_liftShortArm, h0])⟩
        ∑ x0 : Dom (.longWire 0), c j x0 * srcPrefixVal T 0 U x0 bc bd := by
  intro bc bd
  rw [evalSubTNK_thetaMArm_sourceScope]
  simp only [redMkRed, thetaSrc_mkThetaTN, thetaArm_mkThetaTN]
  let V := liftShortArm has0 U
  have h0V : (0 : Fin 3) ∈ V ↔ has0 = true := mem0_liftShortArm has0 U
  have h1V : (1 : Fin 3) ∈ V ↔ (0 : Fin 2) ∈ U := mem1_liftShortArm has0 U
  have h2V : (2 : Fin 3) ∈ V ↔ (1 : Fin 2) ∈ U := mem2_liftShortArm has0 U
  let W0 : Type := if has0 = true then Fin r else PUnit
  let W1 : Type := if (0 : Fin 2) ∈ U then Dom (.shortIn 0) else PUnit
  let W2 : Type := if (1 : Fin 2) ∈ U then Dom (.shortIn 1) else PUnit
  have : Fintype W0 := by dsimp [W0]; split_ifs <;> infer_instance
  have : Fintype W1 := by dsimp [W1]; split_ifs <;> infer_instance
  have : Fintype W2 := by dsimp [W2]; split_ifs <;> infer_instance
  let eW : (W0 × W1 × W2) ≃ (∀ i : ↥V, redDom3 Dom r (i.1, false)) :=
    { toFun := fun ⟨w0, w1, w2⟩ ⟨i, hi⟩ => match i, hi with
        | ⟨0, _⟩, hi => cast (by simp [W0, h0V.mp hi, redDom3]) w0
        | ⟨1, _⟩, hi => cast (by simp [W1, h1V.mp hi, redDom3]) w1
        | ⟨2, _⟩, hi => cast (by simp [W2, h2V.mp hi, redDom3]) w2
      invFun := fun w =>
        (if h : has0 = true then cast (by simp [W0, h, redDom3]) (w ⟨0, h0V.mpr h⟩) else cast (by simp [W0, h]) PUnit.unit,
         if h : (0 : Fin 2) ∈ U then cast (by simp [W1, h, redDom3]) (w ⟨1, h1V.mpr h⟩) else cast (by simp [W1, h]) PUnit.unit,
         if h : (1 : Fin 2) ∈ U then cast (by simp [W2, h, redDom3]) (w ⟨2, h2V.mpr h⟩) else cast (by simp [W2, h]) PUnit.unit)
      left_inv := fun ⟨w0, w1, w2⟩ => Prod.ext
        (by
          by_cases h : has0 = true
          · simp [W0, h]
          · have : Subsingleton W0 := by dsimp [W0]; simp [h]; infer_instance
            exact Subsingleton.elim _ _)
        (Prod.ext
          (by
            by_cases h : (0 : Fin 2) ∈ U
            · simp [W1, h]
            · have : Subsingleton W1 := by dsimp [W1]; simp [h]; infer_instance
              exact Subsingleton.elim _ _)
          (by
            by_cases h : (1 : Fin 2) ∈ U
            · simp [W2, h]
            · have : Subsingleton W2 := by dsimp [W2]; simp [h]; infer_instance
              exact Subsingleton.elim _ _))
      right_inv := fun w => by
        funext ⟨i, hi⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi3 with rfl | rfl | rfl
        · simp [h0V.mp hi, W0]
        · simp [h1V.mp hi, W1]
        · simp [h2V.mp hi, W2] }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext w0; rw [Fintype.sum_prod_type]
  have hProdV : ∀ (f : Fin 3 → K),
      (∏ i : ↥V, f i.1) =
        (if has0 = true then f 0 else 1) * (if (0 : Fin 2) ∈ U then f 1 else 1) *
        (if (1 : Fin 2) ∈ U then f 2 else 1) := by
    intro f; rw [Finset.prod_coe_sort V]
    have hF : (∏ i ∈ V, f i) = ∏ i : Fin 3, if i ∈ V then f i else 1 := by
      rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hF, Fin.prod_univ_three]; simp only [h0V, h1V, h2V]
  -- Collapse short sums `w1, w2` cleanly into `c0, d0` sums!
  have hC_sum : ∀ (g : Dom (.shortIn 0) → K),
      (∑ w1 : W1,
        g (if h : (0 : Fin 2) ∈ U then cast (by simp [W1, h]) w1
           else b ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, h])⟩) *
        (if h : (0 : Fin 2) ∈ U then
           t322C T (cast (by simp [W1, h]) w1) (b ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, h])⟩)
         else 1)) =
      ∑ c0 : Dom (.shortIn 0), g c0 *
        (if hC : (0 : Fin 2) ∈ U then
           t322C T c0 (b ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, hC])⟩)
         else if c0 = b ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, hC])⟩ then 1 else 0) := by
    intro g; by_cases hC : (0 : Fin 2) ∈ U
    · simp only [hC, ↓reduceDIte]
      let e1 : Dom (.shortIn 0) ≃ W1 := Equiv.cast (by simp [W1, hC])
      rw [← Equiv.sum_comp e1]; refine Finset.sum_congr rfl fun c0 _ => by
        have hct : cast (by simp [W1, hC]) (e1 c0) = c0 := by dsimp [e1]; simp
        rw [hct]
    · simp only [hC, ↓reduceDIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let e1 : PUnit ≃ W1 := Equiv.cast (by simp [W1, hC])
      rw [← Equiv.sum_comp e1, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
  have hD_sum : ∀ (g : Dom (.shortIn 1) → K),
      (∑ w2 : W2,
        g (if h : (1 : Fin 2) ∈ U then cast (by simp [W2, h]) w2
           else b ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, h])⟩) *
        (if h : (1 : Fin 2) ∈ U then
           t322D T (cast (by simp [W2, h]) w2) (b ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, h])⟩)
         else 1)) =
      ∑ d0 : Dom (.shortIn 1), g d0 *
        (if hD : (1 : Fin 2) ∈ U then
           t322D T d0 (b ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, hD])⟩)
         else if d0 = b ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, hD])⟩ then 1 else 0) := by
    intro g; by_cases hD : (1 : Fin 2) ∈ U
    · simp only [hD, ↓reduceDIte]
      let e2 : Dom (.shortIn 1) ≃ W2 := Equiv.cast (by simp [W2, hD])
      rw [← Equiv.sum_comp e2]; refine Finset.sum_congr rfl fun d0 _ => by
        have hct : cast (by simp [W2, hD]) (e2 d0) = d0 := by dsimp [e2]; simp
        rw [hct]
    · simp only [hD, ↓reduceDIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let e2 : PUnit ≃ W2 := Equiv.cast (by simp [W2, hD])
      rw [← Equiv.sum_comp e2, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
  let valW1 (w1 : W1) : Dom (.shortIn 0) :=
    if h : (0 : Fin 2) ∈ U then cast (by simp [W1, h]) w1
    else b ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, h])⟩
  let valW2 (w2 : W2) : Dom (.shortIn 1) :=
    if h : (1 : Fin 2) ∈ U then cast (by simp [W2, h]) w2
    else b ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, h])⟩
  let armC (w1 : W1) : K :=
    if h : (0 : Fin 2) ∈ U then
      t322C T (cast (by simp [W1, h]) w1) (b ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, h])⟩)
    else 1
  let armD (w2 : W2) : K :=
    if h : (1 : Fin 2) ∈ U then
      t322D T (cast (by simp [W2, h]) w2) (b ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, h])⟩)
    else 1
  let fC (c0 : Dom (.shortIn 0)) : K :=
    if hC : (0 : Fin 2) ∈ U then
      t322C T c0 (b ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, hC])⟩)
    else if c0 = b ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, hC])⟩ then 1 else 0
  let fD (d0 : Dom (.shortIn 1)) : K :=
    if hD : (1 : Fin 2) ∈ U then
      t322D T d0 (b ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, hD])⟩)
    else if d0 = b ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, hD])⟩ then 1 else 0
  let core (w0 : W0) (c0 : Dom (.shortIn 0)) (d0 : Dom (.shortIn 1)) : K :=
    (∑ x0 : Dom (.longWire 0),
      t322Src T x0 c0 d0 *
      c (if h : has0 = true then cast (by simp [W0, h]) w0
         else b ⟨(0, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h])⟩) x0) *
    (if h : has0 = true then
      ∑ x1 : Dom (.longWire 1), d (cast (by simp [W0, h]) w0) x1 *
        t322B T x1 (b ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h])⟩)
     else 1)
  have hTerm : ∀ (w0 : W0) (w1 : W1) (w2 : W2),
      (∑ x0 : Dom (.longWire 0),
        t322Src T x0
          (if h : (1 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨1, h⟩
           else b ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩)
          (if h : (2 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨2, h⟩
           else b ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩) *
        c (if h : (0 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨0, h⟩
           else b ⟨(0, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩) x0) *
      (∏ i : ↥V, redArm d T i.1
        (eW (w0, w1, w2) i)
        (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [i.2])⟩)) =
      core w0 (valW1 w1) (valW2 w2) * armC w1 * armD w2 := by
    intro w0 w1 w2
    have hP := hProdV (fun i =>
      if hi : i ∈ V then
        redArm d T i
          (eW (w0, w1, w2) ⟨i, hi⟩)
          (b ⟨(i, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [hi])⟩)
      else 1)
    have hProdEq : (∏ i : ↥V, redArm d T i.1 (eW (w0, w1, w2) i)
        (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [i.2])⟩)) =
      (∏ i : ↥V,
        if hi : i.1 ∈ V then
          redArm d T i.1
            (eW (w0, w1, w2) ⟨i.1, hi⟩)
            (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [hi])⟩)
        else 1) := Finset.prod_congr rfl fun i _ => by simp [i.2]
    rw [hProdEq, hP]
    have h0s : (if h : (0 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨0, h⟩
        else b ⟨(0, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩) =
        (if h : has0 = true then cast (by simp [W0, h]) w0
         else b ⟨(0, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h])⟩) := by
      by_cases h : has0 = true <;> simp [h, h0V, eW]
    have h1s : (if h : (1 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨1, h⟩
        else b ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩) = valW1 w1 := by
      dsimp only [valW1]; by_cases h : (0 : Fin 2) ∈ U <;> simp [h, h1V, eW]
    have h2s : (if h : (2 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨2, h⟩
        else b ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩) = valW2 w2 := by
      dsimp only [valW2]; by_cases h : (1 : Fin 2) ∈ U <;> simp [h, h2V, eW]
    rw [h0s, h1s, h2s]
    have hf0 : (if has0 = true then
        if hi : (0 : Fin 3) ∈ V then
          redArm d T 0 (eW (w0, w1, w2) ⟨0, hi⟩)
            (b ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [hi])⟩)
        else 1 else 1) =
        if h : has0 = true then ∑ x1 : Dom (.longWire 1), d (cast (by simp [W0, h]) w0) x1 *
          t322B T x1 (b ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h])⟩) else 1 := by
      by_cases h : has0 = true <;> simp [h, h0V, eW, redArm]
    have hf1 : (if (0 : Fin 2) ∈ U then
        if hi : (1 : Fin 3) ∈ V then
          redArm d T 1 (eW (w0, w1, w2) ⟨1, hi⟩)
            (b ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [hi])⟩)
        else 1 else 1) = armC w1 := by
      dsimp only [armC]; by_cases h : (0 : Fin 2) ∈ U <;> simp [h, h1V, eW, redArm]
    have hf2 : (if (1 : Fin 2) ∈ U then
        if hi : (2 : Fin 3) ∈ V then
          redArm d T 2 (eW (w0, w1, w2) ⟨2, hi⟩)
            (b ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [hi])⟩)
        else 1 else 1) = armD w2 := by
      dsimp only [armD]; by_cases h : (1 : Fin 2) ∈ U <;> simp [h, h2V, eW, redArm]
    rw [hf0, hf1, hf2]; dsimp only [core]; ring
  trans (∑ w0 : W0, ∑ w1 : W1, ∑ w2 : W2, core w0 (valW1 w1) (valW2 w2) * armC w1 * armD w2)
  · exact Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => hTerm w0 w1 w2
  have hInnerCD : ∀ w0 : W0,
      (∑ w1 : W1, ∑ w2 : W2, core w0 (valW1 w1) (valW2 w2) * armC w1 * armD w2) =
      ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1), core w0 c0 d0 * fC c0 * fD d0 := by
    intro w0
    calc (∑ w1 : W1, ∑ w2 : W2, core w0 (valW1 w1) (valW2 w2) * armC w1 * armD w2)
        = ∑ w1 : W1, ∑ d0 : Dom (.shortIn 1), (core w0 (valW1 w1) d0 * armC w1) * fD d0 :=
          Finset.sum_congr rfl fun w1 _ => hD_sum (fun d0 => core w0 (valW1 w1) d0 * armC w1)
      _ = ∑ d0 : Dom (.shortIn 1), ∑ w1 : W1, (core w0 (valW1 w1) d0 * fD d0) * armC w1 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ d0 : Dom (.shortIn 1), ∑ c0 : Dom (.shortIn 0), (core w0 c0 d0 * fD d0) * fC c0 :=
          Finset.sum_congr rfl fun d0 _ => hC_sum (fun c0 => core w0 c0 d0 * fD d0)
      _ = ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1), core w0 c0 d0 * fC c0 * fD d0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  trans (∑ w0 : W0, ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1), core w0 c0 d0 * fC c0 * fD d0)
  · exact Finset.sum_congr rfl fun w0 _ => hInnerCD w0
  have hCastBC_in : ∀ (hC : (0 : Fin 2) ∈ U) (hEq : Dom (srcShortLeg U 0) = Dom (.shortOut 0)),
      cast hEq bc = b ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, hC])⟩ :=
    fun hC _ => by dsimp only [bc]; simp [hC]
  have hCastBC_out : ∀ (hC : (0 : Fin 2) ∉ U) (hEq : Dom (srcShortLeg U 0) = Dom (.shortIn 0)),
      cast hEq bc = b ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1V, hC])⟩ :=
    fun hC _ => by dsimp only [bc]; simp [hC]
  have hCastBD_in : ∀ (hD : (1 : Fin 2) ∈ U) (hEq : Dom (srcShortLeg U 1) = Dom (.shortOut 1)),
      cast hEq bd = b ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, hD])⟩ :=
    fun hD _ => by dsimp only [bd]; simp [hD]
  have hCastBD_out : ∀ (hD : (1 : Fin 2) ∉ U) (hEq : Dom (srcShortLeg U 1) = Dom (.shortIn 1)),
      cast hEq bd = b ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2V, hD])⟩ :=
    fun hD _ => by dsimp only [bd]; simp [hD]
  have hEqC : ∀ (c0 : Dom (.shortIn 0)),
      (if hC : (0 : Fin 2) ∈ U then t322C T c0 (cast (by rw [srcShortLeg]; simp only [hC, ↓reduceIte]) bc)
       else if c0 = cast (by rw [srcShortLeg]; simp only [hC, ↓reduceIte]) bc then 1 else 0) = fC c0 := by
    intro c0; dsimp only [fC]
    by_cases hC : (0 : Fin 2) ∈ U
    · rw [dite_eq_left_of_eq_true (eq_true hC), dite_eq_left_of_eq_true (eq_true hC), hCastBC_in hC]
    · rw [dite_eq_right_of_eq_false (eq_false hC), dite_eq_right_of_eq_false (eq_false hC), hCastBC_out hC]
  have hEqD : ∀ (d0 : Dom (.shortIn 1)),
      (if hD : (1 : Fin 2) ∈ U then t322D T d0 (cast (by rw [srcShortLeg]; simp only [hD, ↓reduceIte]) bd)
       else if d0 = cast (by rw [srcShortLeg]; simp only [hD, ↓reduceIte]) bd then 1 else 0) = fD d0 := by
    intro d0; dsimp only [fD]
    by_cases hD : (1 : Fin 2) ∈ U
    · rw [dite_eq_left_of_eq_true (eq_true hD), dite_eq_left_of_eq_true (eq_true hD), hCastBD_in hD]
    · rw [dite_eq_right_of_eq_false (eq_false hD), dite_eq_right_of_eq_false (eq_false hD), hCastBD_out hD]
  by_cases h0 : has0 = true
  · conv_lhs => dsimp only [core]; simp only [h0, ↓reduceDIte]
    conv_rhs => rw [dite_eq_left_of_eq_true (eq_true h0)]
    let e0 : Fin r ≃ W0 := Equiv.cast (by simp [W0, h0])
    rw [← Equiv.sum_comp e0]
    have hct0 : ∀ j : Fin r, cast (by simp [W0, h0]) (e0 j) = j := fun j => by dsimp [e0]; simp
    conv_lhs => simp only [hct0]
    let G (x0 : Dom (.longWire 0)) (c0 : Dom (.shortIn 0)) (d0 : Dom (.shortIn 1)) : K :=
      t322Src T x0 c0 d0 *
        (∑ x1 : Dom (.longWire 1), t322A T₀ x0 x1 *
          t322B T x1 (b ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h0])⟩)) *
        fC c0 * fD d0
    rw [Finset.sum_comm]
    trans (∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1), ∑ x0 : Dom (.longWire 0), G x0 c0 d0)
    · refine Finset.sum_congr rfl fun c0 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d0 _ => ?_
      have hSumJ : ∀ (vC vD : K),
          (∑ j : Fin r, ((∑ x0 : Dom (.longWire 0), t322Src T x0 c0 d0 * c j x0) *
            (∑ x1 : Dom (.longWire 1), d j x1 *
              t322B T x1 (b ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h0])⟩))) * vC * vD) =
          ∑ x0 : Dom (.longWire 0), t322Src T x0 c0 d0 *
            (∑ x1 : Dom (.longWire 1), t322A T₀ x0 x1 *
              t322B T x1 (b ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h0])⟩)) * vC * vD := by
        intro vC vD
        trans (∑ x0 : Dom (.longWire 0), ∑ x1 : Dom (.longWire 1),
          (∑ j : Fin r, c j x0 * d j x1) * t322Src T x0 c0 d0 *
          t322B T x1 (b ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h0])⟩) * vC * vD)
        · trans (∑ j : Fin r, ∑ x0 : Dom (.longWire 0), ∑ x1 : Dom (.longWire 1),
            (c j x0 * d j x1) * t322Src T x0 c0 d0 *
            t322B T x1 (b ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h0])⟩) * vC * vD)
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => by ring
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x1 _ => ?_
            simp only [Finset.sum_mul]
        · refine Finset.sum_congr rfl fun x0 _ => ?_
          simp only [← hFac, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x1 _ => by ring
      exact hSumJ (fC c0) (fD d0)
    · trans (∑ c0 : Dom (.shortIn 0), ∑ x0 : Dom (.longWire 0), ∑ d0 : Dom (.shortIn 1), G x0 c0 d0)
      · exact Finset.sum_congr rfl fun c0 _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun d0 _ => ?_
        dsimp only [G]; rw [hEqC, hEqD]
  · conv_lhs => dsimp only [core]; simp only [h0, Bool.false_eq_true, ↓reduceDIte, mul_one]
    conv_rhs => rw [dite_eq_right_of_eq_false (eq_false h0)]
    let e0 : PUnit ≃ W0 := Equiv.cast (by simp [W0, h0])
    rw [← Equiv.sum_comp e0, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
    let G (x0 : Dom (.longWire 0)) (c0 : Dom (.shortIn 0)) (d0 : Dom (.shortIn 1)) : K :=
      c (b ⟨(0, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0V, h0])⟩) x0 *
        (t322Src T x0 c0 d0 * fC c0 * fD d0)
    trans (∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1), ∑ x0 : Dom (.longWire 0), G x0 c0 d0)
    · refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun d0 _ => ?_
      dsimp only [G]; simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun x0 _ => by ring
    · trans (∑ c0 : Dom (.shortIn 0), ∑ x0 : Dom (.longWire 0), ∑ d0 : Dom (.shortIn 1), G x0 c0 d0)
      · exact Finset.sum_congr rfl fun c0 _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x0 _ => ?_
        have hDelta : srcPrefixVal T 0 U x0 bc bd =
            ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
              t322Src T x0 c0 d0 * fC c0 * fD d0 := by
          unfold srcPrefixVal
          rw [Finset.sum_comm]
          trans (∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1), ∑ x0' : Dom (.longWire 0),
              if x0' = x0 then t322Src T x0' c0 d0 * fC c0 * fD d0 else 0)
          · refine Finset.sum_congr rfl fun c0 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun x0' _ => ?_
            rw [hEqC, hEqD]
            by_cases h : x0' = x0 <;> simp only [h, ↓reduceIte, mul_one, mul_zero, zero_mul]
          · simp
        rw [hDelta]; simp_rw [Finset.mul_sum]; rfl

private lemma contractLong0_redSnkFormula {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {r : Nat} {c : Fin r → Dom (.longWire 0) → K} {d : Fin r → Dom (.longWire 1) → K}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (has0 : Bool) (U : Finset (Fin 2))
    (b : LegAssign (redDom3 Dom r) (boundaryLegs (thetaMArmInc 3) (sinkScope (liftShortArm has0 U)))) :
    let bc : Dom (snkShortLeg U 0) :=
      if h0 : (0 : Fin 2) ∈ U then
        cast (by rw [snkShortLeg]; simp only [h0, ↓reduceIte]) (b ⟨(1, false), (mem_boundaryLegs_sinkScope _ _).mpr (by simp [mem1_liftShortArm, h0])⟩)
      else cast (by rw [snkShortLeg]; simp only [h0, ↓reduceIte]) (b ⟨(1, true), (mem_boundaryLegs_sinkScope _ _).mpr (by simp [mem1_liftShortArm, h0])⟩)
    let bd : Dom (snkShortLeg U 1) :=
      if h1 : (1 : Fin 2) ∈ U then
        cast (by rw [snkShortLeg]; simp only [h1, ↓reduceIte]) (b ⟨(2, false), (mem_boundaryLegs_sinkScope _ _).mpr (by simp [mem2_liftShortArm, h1])⟩)
      else cast (by rw [snkShortLeg]; simp only [h1, ↓reduceIte]) (b ⟨(2, true), (mem_boundaryLegs_sinkScope _ _).mpr (by simp [mem2_liftShortArm, h1])⟩)
    evalSubTNK (thetaMArmInc 3) (redMkRed c d T) (sinkScope (liftShortArm has0 U))
        (boundaryLegs (thetaMArmInc 3) (sinkScope (liftShortArm has0 U))) b =
      if h0 : has0 = true then
        let j : Fin r := b ⟨(0, false), (mem_boundaryLegs_sinkScope _ _).mpr (by simp [mem0_liftShortArm, h0])⟩
        ∑ x1 : Dom (.longWire 1), d j x1 * snkSuffixVal T 1 U x1 bc bd
      else
        let x2 : Dom (.longWire 2) := b ⟨(0, true), (mem_boundaryLegs_sinkScope _ _).mpr (by simp [mem0_liftShortArm, h0])⟩
        snkSuffixVal T 2 U x2 bc bd := by
  intro bc bd
  rw [evalSubTNK_thetaMArm_sinkScope]
  simp only [redMkRed, thetaSnk_mkThetaTN, thetaArm_mkThetaTN]
  let V := liftShortArm has0 U
  have h0V : (0 : Fin 3) ∈ V ↔ has0 = true := mem0_liftShortArm has0 U
  have h1V : (1 : Fin 3) ∈ V ↔ (0 : Fin 2) ∈ U := mem1_liftShortArm has0 U
  have h2V : (2 : Fin 3) ∈ V ↔ (1 : Fin 2) ∈ U := mem2_liftShortArm has0 U
  let W0 : Type := if has0 = true then Dom (.longWire 2) else PUnit
  let W1 : Type := if (0 : Fin 2) ∈ U then Dom (.shortOut 0) else PUnit
  let W2 : Type := if (1 : Fin 2) ∈ U then Dom (.shortOut 1) else PUnit
  have : Fintype W0 := by dsimp [W0]; split_ifs <;> infer_instance
  have : Fintype W1 := by dsimp [W1]; split_ifs <;> infer_instance
  have : Fintype W2 := by dsimp [W2]; split_ifs <;> infer_instance
  let eW : (W0 × W1 × W2) ≃ (∀ i : ↥V, redDom3 Dom r (i.1, true)) :=
    { toFun := fun ⟨w0, w1, w2⟩ ⟨i, hi⟩ => match i, hi with
        | ⟨0, _⟩, hi => cast (by simp [W0, h0V.mp hi, redDom3]) w0
        | ⟨1, _⟩, hi => cast (by simp [W1, h1V.mp hi, redDom3]) w1
        | ⟨2, _⟩, hi => cast (by simp [W2, h2V.mp hi, redDom3]) w2
      invFun := fun w =>
        (if h : has0 = true then cast (by simp [W0, h, redDom3]) (w ⟨0, h0V.mpr h⟩) else cast (by simp [W0, h]) PUnit.unit,
         if h : (0 : Fin 2) ∈ U then cast (by simp [W1, h, redDom3]) (w ⟨1, h1V.mpr h⟩) else cast (by simp [W1, h]) PUnit.unit,
         if h : (1 : Fin 2) ∈ U then cast (by simp [W2, h, redDom3]) (w ⟨2, h2V.mpr h⟩) else cast (by simp [W2, h]) PUnit.unit)
      left_inv := fun ⟨w0, w1, w2⟩ => Prod.ext
        (by
          by_cases h : has0 = true
          · simp [W0, h]
          · have : Subsingleton W0 := by dsimp [W0]; simp [h]; infer_instance
            exact Subsingleton.elim _ _)
        (Prod.ext
          (by
            by_cases h : (0 : Fin 2) ∈ U
            · simp [W1, h]
            · have : Subsingleton W1 := by dsimp [W1]; simp [h]; infer_instance
              exact Subsingleton.elim _ _)
          (by
            by_cases h : (1 : Fin 2) ∈ U
            · simp [W2, h]
            · have : Subsingleton W2 := by dsimp [W2]; simp [h]; infer_instance
              exact Subsingleton.elim _ _))
      right_inv := fun w => by
        funext ⟨i, hi⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi3 with rfl | rfl | rfl
        · simp [h0V.mp hi, W0]
        · simp [h1V.mp hi, W1]
        · simp [h2V.mp hi, W2] }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext w0; rw [Fintype.sum_prod_type]
  have hProdV : ∀ (f : Fin 3 → K),
      (∏ i : ↥V, f i.1) =
        (if has0 = true then f 0 else 1) * (if (0 : Fin 2) ∈ U then f 1 else 1) *
        (if (1 : Fin 2) ∈ U then f 2 else 1) := by
    intro f; rw [Finset.prod_coe_sort V]
    have hF : (∏ i ∈ V, f i) = ∏ i : Fin 3, if i ∈ V then f i else 1 := by
      rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hF, Fin.prod_univ_three]; simp only [h0V, h1V, h2V]
  have hC_sum : ∀ (g : Dom (.shortOut 0) → K),
      (∑ w1 : W1,
        g (if h : (0 : Fin 2) ∈ U then cast (by simp [W1, h]) w1
           else b ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, h])⟩) *
        (if h : (0 : Fin 2) ∈ U then
           t322C T (b ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, h])⟩) (cast (by simp [W1, h]) w1)
         else 1)) =
      ∑ c1 : Dom (.shortOut 0), g c1 *
        (if hC : (0 : Fin 2) ∈ U then
           t322C T (b ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, hC])⟩) c1
         else if c1 = b ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, hC])⟩ then 1 else 0) := by
    intro g; by_cases hC : (0 : Fin 2) ∈ U
    · simp only [hC, ↓reduceDIte]
      let e1 : Dom (.shortOut 0) ≃ W1 := Equiv.cast (by simp [W1, hC])
      rw [← Equiv.sum_comp e1]; refine Finset.sum_congr rfl fun c1 _ => by
        have hct : cast (by simp [W1, hC]) (e1 c1) = c1 := by dsimp [e1]; simp
        rw [hct]
    · simp only [hC, ↓reduceDIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let e1 : PUnit ≃ W1 := Equiv.cast (by simp [W1, hC])
      rw [← Equiv.sum_comp e1, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
  have hD_sum : ∀ (g : Dom (.shortOut 1) → K),
      (∑ w2 : W2,
        g (if h : (1 : Fin 2) ∈ U then cast (by simp [W2, h]) w2
           else b ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, h])⟩) *
        (if h : (1 : Fin 2) ∈ U then
           t322D T (b ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, h])⟩) (cast (by simp [W2, h]) w2)
         else 1)) =
      ∑ d1 : Dom (.shortOut 1), g d1 *
        (if hD : (1 : Fin 2) ∈ U then
           t322D T (b ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, hD])⟩) d1
         else if d1 = b ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, hD])⟩ then 1 else 0) := by
    intro g; by_cases hD : (1 : Fin 2) ∈ U
    · simp only [hD, ↓reduceDIte]
      let e2 : Dom (.shortOut 1) ≃ W2 := Equiv.cast (by simp [W2, hD])
      rw [← Equiv.sum_comp e2]; refine Finset.sum_congr rfl fun d1 _ => by
        have hct : cast (by simp [W2, hD]) (e2 d1) = d1 := by dsimp [e2]; simp
        rw [hct]
    · simp only [hD, ↓reduceDIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let e2 : PUnit ≃ W2 := Equiv.cast (by simp [W2, hD])
      rw [← Equiv.sum_comp e2, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
  let valW1 (w1 : W1) : Dom (.shortOut 0) :=
    if h : (0 : Fin 2) ∈ U then cast (by simp [W1, h]) w1
    else b ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, h])⟩
  let valW2 (w2 : W2) : Dom (.shortOut 1) :=
    if h : (1 : Fin 2) ∈ U then cast (by simp [W2, h]) w2
    else b ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, h])⟩
  let armC (w1 : W1) : K :=
    if h : (0 : Fin 2) ∈ U then
      t322C T (b ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, h])⟩) (cast (by simp [W1, h]) w1)
    else 1
  let armD (w2 : W2) : K :=
    if h : (1 : Fin 2) ∈ U then
      t322D T (b ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, h])⟩) (cast (by simp [W2, h]) w2)
    else 1
  let fC (c1 : Dom (.shortOut 0)) : K :=
    if hC : (0 : Fin 2) ∈ U then
      t322C T (b ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, hC])⟩) c1
    else if c1 = b ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, hC])⟩ then 1 else 0
  let fD (d1 : Dom (.shortOut 1)) : K :=
    if hD : (1 : Fin 2) ∈ U then
      t322D T (b ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, hD])⟩) d1
    else if d1 = b ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, hD])⟩ then 1 else 0
  let core (w0 : W0) (c1 : Dom (.shortOut 0)) (d1 : Dom (.shortOut 1)) : K :=
    t322Snk T
      (if h : has0 = true then cast (by simp [W0, h]) w0
       else b ⟨(0, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0V, h])⟩) c1 d1 *
    (if h : has0 = true then
      ∑ x1 : Dom (.longWire 1),
        d (b ⟨(0, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0V, h])⟩) x1 *
        t322B T x1 (cast (by simp [W0, h]) w0)
     else 1)
  have hTerm : ∀ (w0 : W0) (w1 : W1) (w2 : W2),
      t322Snk T
        (if h : (0 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨0, h⟩
         else b ⟨(0, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩)
        (if h : (1 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨1, h⟩
         else b ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩)
        (if h : (2 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨2, h⟩
         else b ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) *
      (∏ i : ↥V, redArm d T i.1
        (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [i.2])⟩)
        (eW (w0, w1, w2) i)) =
      core w0 (valW1 w1) (valW2 w2) * armC w1 * armD w2 := by
    intro w0 w1 w2
    have hP := hProdV (fun i =>
      if hi : i ∈ V then
        redArm d T i
          (b ⟨(i, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [hi])⟩)
          (eW (w0, w1, w2) ⟨i, hi⟩)
      else 1)
    have hProdEq : (∏ i : ↥V, redArm d T i.1
        (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [i.2])⟩)
        (eW (w0, w1, w2) i)) =
      (∏ i : ↥V,
        if hi : i.1 ∈ V then
          redArm d T i.1
            (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [hi])⟩)
            (eW (w0, w1, w2) ⟨i.1, hi⟩)
        else 1) := Finset.prod_congr rfl fun i _ => by simp [i.2]
    rw [hProdEq, hP]
    have h0s : (if h : (0 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨0, h⟩
        else b ⟨(0, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) =
        (if h : has0 = true then cast (by simp [W0, h]) w0
         else b ⟨(0, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0V, h])⟩) := by
      by_cases h : has0 = true <;> simp [h, h0V, eW]
    have h1s : (if h : (1 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨1, h⟩
        else b ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) = valW1 w1 := by
      dsimp only [valW1]; by_cases h : (0 : Fin 2) ∈ U <;> simp [h, h1V, eW]
    have h2s : (if h : (2 : Fin 3) ∈ V then eW (w0, w1, w2) ⟨2, h⟩
        else b ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) = valW2 w2 := by
      dsimp only [valW2]; by_cases h : (1 : Fin 2) ∈ U <;> simp [h, h2V, eW]
    rw [h0s, h1s, h2s]
    have hf0 : (if has0 = true then
        if hi : (0 : Fin 3) ∈ V then
          redArm d T 0
            (b ⟨(0, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [hi])⟩)
            (eW (w0, w1, w2) ⟨0, hi⟩)
        else 1 else 1) =
        if h : has0 = true then ∑ x1 : Dom (.longWire 1),
          d (b ⟨(0, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0V, h])⟩) x1 *
          t322B T x1 (cast (by simp [W0, h]) w0) else 1 := by
      by_cases h : has0 = true <;> simp [h, h0V, eW, redArm]
    have hf1 : (if (0 : Fin 2) ∈ U then
        if hi : (1 : Fin 3) ∈ V then
          redArm d T 1
            (b ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [hi])⟩)
            (eW (w0, w1, w2) ⟨1, hi⟩)
        else 1 else 1) = armC w1 := by
      dsimp only [armC]; by_cases h : (0 : Fin 2) ∈ U <;> simp [h, h1V, eW, redArm]
    have hf2 : (if (1 : Fin 2) ∈ U then
        if hi : (2 : Fin 3) ∈ V then
          redArm d T 2
            (b ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [hi])⟩)
            (eW (w0, w1, w2) ⟨2, hi⟩)
        else 1 else 1) = armD w2 := by
      dsimp only [armD]; by_cases h : (1 : Fin 2) ∈ U <;> simp [h, h2V, eW, redArm]
    rw [hf0, hf1, hf2]; dsimp only [core]; ring
  trans (∑ w0 : W0, ∑ w1 : W1, ∑ w2 : W2, core w0 (valW1 w1) (valW2 w2) * armC w1 * armD w2)
  · exact Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => hTerm w0 w1 w2
  have hInnerCD : ∀ w0 : W0,
      (∑ w1 : W1, ∑ w2 : W2, core w0 (valW1 w1) (valW2 w2) * armC w1 * armD w2) =
      ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1), core w0 c1 d1 * fC c1 * fD d1 := by
    intro w0
    calc (∑ w1 : W1, ∑ w2 : W2, core w0 (valW1 w1) (valW2 w2) * armC w1 * armD w2)
        = ∑ w1 : W1, ∑ d1 : Dom (.shortOut 1), (core w0 (valW1 w1) d1 * armC w1) * fD d1 :=
          Finset.sum_congr rfl fun w1 _ => hD_sum (fun d1 => core w0 (valW1 w1) d1 * armC w1)
      _ = ∑ d1 : Dom (.shortOut 1), ∑ w1 : W1, (core w0 (valW1 w1) d1 * fD d1) * armC w1 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ d1 : Dom (.shortOut 1), ∑ c1 : Dom (.shortOut 0), (core w0 c1 d1 * fD d1) * fC c1 :=
          Finset.sum_congr rfl fun d1 _ => hC_sum (fun c1 => core w0 c1 d1 * fD d1)
      _ = ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1), core w0 c1 d1 * fC c1 * fD d1 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  trans (∑ w0 : W0, ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1), core w0 c1 d1 * fC c1 * fD d1)
  · exact Finset.sum_congr rfl fun w0 _ => hInnerCD w0
  have hCastBC_in : ∀ (hC : (0 : Fin 2) ∈ U) (hEq : Dom (snkShortLeg U 0) = Dom (.shortIn 0)),
      cast hEq bc = b ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, hC])⟩ :=
    fun hC _ => by dsimp only [bc]; simp [hC]
  have hCastBC_out : ∀ (hC : (0 : Fin 2) ∉ U) (hEq : Dom (snkShortLeg U 0) = Dom (.shortOut 0)),
      cast hEq bc = b ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1V, hC])⟩ :=
    fun hC _ => by dsimp only [bc]; simp [hC]
  have hCastBD_in : ∀ (hD : (1 : Fin 2) ∈ U) (hEq : Dom (snkShortLeg U 1) = Dom (.shortIn 1)),
      cast hEq bd = b ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, hD])⟩ :=
    fun hD _ => by dsimp only [bd]; simp [hD]
  have hCastBD_out : ∀ (hD : (1 : Fin 2) ∉ U) (hEq : Dom (snkShortLeg U 1) = Dom (.shortOut 1)),
      cast hEq bd = b ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2V, hD])⟩ :=
    fun hD _ => by dsimp only [bd]; simp [hD]
  have hEqC : ∀ (c1 : Dom (.shortOut 0)),
      (if hC : (0 : Fin 2) ∈ U then t322C T (cast (by rw [snkShortLeg]; simp only [hC, ↓reduceIte]) bc) c1
       else if c1 = cast (by rw [snkShortLeg]; simp only [hC, ↓reduceIte]) bc then 1 else 0) = fC c1 := by
    intro c1; dsimp only [fC]
    by_cases hC : (0 : Fin 2) ∈ U
    · rw [dite_eq_left_of_eq_true (eq_true hC), dite_eq_left_of_eq_true (eq_true hC), hCastBC_in hC]
    · rw [dite_eq_right_of_eq_false (eq_false hC), dite_eq_right_of_eq_false (eq_false hC), hCastBC_out hC]
  have hEqD : ∀ (d1 : Dom (.shortOut 1)),
      (if hD : (1 : Fin 2) ∈ U then t322D T (cast (by rw [snkShortLeg]; simp only [hD, ↓reduceIte]) bd) d1
       else if d1 = cast (by rw [snkShortLeg]; simp only [hD, ↓reduceIte]) bd then 1 else 0) = fD d1 := by
    intro d1; dsimp only [fD]
    by_cases hD : (1 : Fin 2) ∈ U
    · rw [dite_eq_left_of_eq_true (eq_true hD), dite_eq_left_of_eq_true (eq_true hD), hCastBD_in hD]
    · rw [dite_eq_right_of_eq_false (eq_false hD), dite_eq_right_of_eq_false (eq_false hD), hCastBD_out hD]
  by_cases h0 : has0 = true
  · conv_lhs => dsimp only [core]; simp only [h0, ↓reduceDIte]
    conv_rhs => rw [dite_eq_left_of_eq_true (eq_true h0)]
    let e0 : Dom (.longWire 2) ≃ W0 := Equiv.cast (by simp [W0, h0])
    rw [← Equiv.sum_comp e0]
    have hct0 : ∀ x2 : Dom (.longWire 2), cast (by simp [W0, h0]) (e0 x2) = x2 := fun x2 => by dsimp [e0]; simp
    conv_lhs => simp only [hct0]
    unfold snkSuffixVal
    let G (x1 : Dom (.longWire 1)) (x2 : Dom (.longWire 2)) (c1 : Dom (.shortOut 0)) (d1 : Dom (.shortOut 1)) : K :=
      d (b ⟨(0, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0V, h0])⟩) x1 *
        (t322Snk T x2 c1 d1 * t322B T x1 x2 * fC c1 * fD d1)
    trans (∑ x2 : Dom (.longWire 2), ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1), ∑ x1 : Dom (.longWire 1),
        G x1 x2 c1 d1)
    · refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun d1 _ => ?_
      dsimp only [G]; simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x1 _ => by ring
    · trans (∑ x1 : Dom (.longWire 1), ∑ x2 : Dom (.longWire 2), ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1),
          G x1 x2 c1 d1)
      · trans (∑ x2 : Dom (.longWire 2), ∑ x1 : Dom (.longWire 1), ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1),
            G x1 x2 c1 d1)
        · refine Finset.sum_congr rfl fun x2 _ => ?_
          trans (∑ c1 : Dom (.shortOut 0), ∑ x1 : Dom (.longWire 1), ∑ d1 : Dom (.shortOut 1), G x1 x2 c1 d1)
          · exact Finset.sum_congr rfl fun c1 _ => Finset.sum_comm
          · exact Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun x1 _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun d1 _ => ?_
        dsimp only [G]; rw [hEqC, hEqD]
  · conv_lhs => dsimp only [core]; simp only [h0, Bool.false_eq_true, ↓reduceDIte, mul_one]
    conv_rhs => rw [dite_eq_right_of_eq_false (eq_false h0)]
    let e0 : PUnit ≃ W0 := Equiv.cast (by simp [W0, h0])
    rw [← Equiv.sum_comp e0, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
    unfold snkSuffixVal
    symm; rw [Finset.sum_comm]
    trans (∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1), ∑ x2 : Dom (.longWire 2),
        if b ⟨(0, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0V, h0])⟩ = x2 then
          t322Snk T x2 c1 d1 * fC c1 * fD d1
        else 0)
    · refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun x2 _ => ?_
      rw [hEqC, hEqD]
      by_cases h : b ⟨(0, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0V, h0])⟩ = x2 <;>
        simp only [h, ↓reduceIte, mul_one, mul_zero, zero_mul]
    · simp
-- Now verify ALL reduced premises on `thetaMArmInc 3`!

private lemma contractLong0_downward {K : Type} [Field K] (P : OneLongSeparateTheta 2 2)
    (hObs0 : ((0 : Fin 3), (1 : Fin 3)) ∈ P.intervals) :
    ¬ HyperTNEntailsK K (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) P.toPremSet) →
      ¬ HyperTNEntailsK K (thetaMArmInc 3)
        (exactPremSet (thetaMArmInc 3) (sepHubPremM (contractLong0Src P) (contractLong0Snk P) (contractLong0Fix P))) := by
  intro hNotEnt hEnt3
  apply hNotEnt
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hPrem
  have hAeq : t322A T₀ = t322A T₁ := by
    funext x0 x1
    have hP0 := hPrem (longIntervalScope 0 1) (by
      unfold OneLongSeparateTheta.toPremSet
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(0, 1), hObs0, rfl⟩))))
    let b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 0 1)) :=
      fun ⟨leg, hleg⟩ =>
        if h0 : leg = .longWire 0 then h0 ▸ x0
        else if h1 : leg = .longWire 1 then h1 ▸ x1
        else False.elim (by rw [boundaryLegs_long0] at hleg; simp [h0, h1] at hleg)
    have hE := congrFun hP0 b
    rw [evalSubTNK_long0, evalSubTNK_long0] at hE
    have hne : (OneLongLeg.longWire 1 : OneLongLeg 2 2) ≠ .longWire 0 := by decide
    simpa [b, hne] using hE
  rcases linearMap_rankFactor (t322A T₀) with ⟨r, c, d, u, ψ, _, _, hFac, hCU, hΨD⟩
  let Dom3 := redDom3 Dom r
  let mkRed := redMkRed c d
  have hSrcPremEq : ∀ (l : Fin 3) (U : Finset (Fin 2)), (l, U) ∈ P.srcPrems →
      ∀ xl bc bd, srcPrefixVal T₀ l U xl bc bd = srcPrefixVal T₁ l U xl bc bd := by
    intro l U hLU xl bc bd
    have hP := hPrem (srcPrefixScope l U) (by
      unfold OneLongSeparateTheta.toPremSet
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(l, U), hLU, rfl⟩)))
    let b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) :=
      fun ⟨leg, hleg⟩ =>
        if hL : leg = .longWire l then hL ▸ xl
        else if hC : leg = srcShortLeg U 0 then hC ▸ bc
        else if hD : leg = srcShortLeg U 1 then hD ▸ bd
        else False.elim (by rw [boundaryLegs_srcPrefixScope] at hleg; simp [hL, hC, hD] at hleg)
    have hE := congrFun hP b
    rw [evalSubTNK_srcPrefixScope, evalSubTNK_srcPrefixScope] at hE
    have hneC : srcShortLeg U 0 ≠ .longWire l := by unfold srcShortLeg; split_ifs <;> simp
    have hneD1 : srcShortLeg U 1 ≠ .longWire l := by unfold srcShortLeg; split_ifs <;> simp
    have hneD2 : srcShortLeg U 1 ≠ srcShortLeg U 0 := by unfold srcShortLeg; split_ifs <;> simp
    simpa [b, hneC, hneD1, hneD2] using hE
  have hSnkPremEq : ∀ (l : Fin 3) (U : Finset (Fin 2)), (l, U) ∈ P.snkPrems →
      ∀ xl bc bd, snkSuffixVal T₀ l U xl bc bd = snkSuffixVal T₁ l U xl bc bd := by
    intro l U hLU xl bc bd
    have hP := hPrem (snkSuffixScope l U) (by
      unfold OneLongSeparateTheta.toPremSet
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(l, U), hLU, rfl⟩))
    let b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope l U)) :=
      fun ⟨leg, hleg⟩ =>
        if hL : leg = .longWire l then hL ▸ xl
        else if hC : leg = snkShortLeg U 0 then hC ▸ bc
        else if hD : leg = snkShortLeg U 1 then hD ▸ bd
        else False.elim (by rw [boundaryLegs_snkSuffixScope] at hleg; simp [hL, hC, hD] at hleg)
    have hE := congrFun hP b
    rw [evalSubTNK_snkSuffixScope, evalSubTNK_snkSuffixScope] at hE
    have hneC : snkShortLeg U 0 ≠ .longWire l := by unfold snkShortLeg; split_ifs <;> simp
    have hneD1 : snkShortLeg U 1 ≠ .longWire l := by unfold snkShortLeg; split_ifs <;> simp
    have hneD2 : snkShortLeg U 1 ≠ snkShortLeg U 0 := by unfold snkShortLeg; split_ifs <;> simp
    simpa [b, hneC, hneD1, hneD2] using hE
  have hRedSrcFormula := contractLong0_redSrcFormula T₀ hFac
  have hRedSnkFormula := contractLong0_redSnkFormula (c := c) (d := d)
  have hPrem3 : ∀ A ∈ sepHubPremM (contractLong0Src P) (contractLong0Snk P) (contractLong0Fix P),
      evalSubTNK (thetaMArmInc 3) (mkRed T₀) A (boundaryLegs (thetaMArmInc 3) A) =
      evalSubTNK (thetaMArmInc 3) (mkRed T₁) A (boundaryLegs (thetaMArmInc 3) A) := by
    intro A hA
    simp only [sepHubPremM, Finset.mem_union, Finset.mem_image] at hA
    rcases hA with (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨i, hi, rfl⟩
    · -- Source premise on `thetaMArmInc 3`
      rcases Finset.mem_image.mp hV with ⟨⟨l, U⟩, hLU, rfl⟩
      dsimp only at *
      have hl3 : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
      rcases hl3 with rfl | rfl | rfl
      · -- l = 0 (`decide (0 = 2) = false`)
        funext b
        rw [hRedSrcFormula T₀ _ U b, hRedSrcFormula T₁ _ U b]
        simp only [show (decide ((0 : Fin 3) = 2)) = false by decide, Bool.false_eq_true, ↓reduceDIte]
        exact Finset.sum_congr rfl fun x0 _ => by rw [hSrcPremEq 0 U hLU]
      · -- l = 1 (`decide (1 = 2) = false`): recover via `ψ` biorthogonality!
        funext b
        rw [hRedSrcFormula T₀ _ U b, hRedSrcFormula T₁ _ U b]
        simp only [show (decide ((1 : Fin 3) = 2)) = false by decide, Bool.false_eq_true, ↓reduceDIte]
        set j0 : Fin r := b ⟨(0, false), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem0_liftShortArm])⟩
        have hRecover : ∀ (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
            (hAT : t322A T = t322A T₀) bc bd,
            (∑ x0 : Dom (.longWire 0), c j0 x0 * srcPrefixVal T 0 U x0 bc bd) =
              ∑ x1 : Dom (.longWire 1), ψ j0 x1 * srcPrefixVal T 1 U x1 bc bd := by
          intro T hAT bc bd
          have hL1 : ∀ x1 : Dom (.longWire 1),
              srcPrefixVal T 1 U x1 bc bd =
                ∑ j : Fin r, d j x1 * (∑ x0 : Dom (.longWire 0), c j x0 * srcPrefixVal T 0 U x0 bc bd) := by
            intro x1
            let fC (c0 : Dom (.shortIn 0)) : K :=
              if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
              else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0
            let fD (d0 : Dom (.shortIn 1)) : K :=
              if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
              else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0
            have hS0 : ∀ x0 : Dom (.longWire 0),
                srcPrefixVal T 0 U x0 bc bd =
                  ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
                    t322Src T x0 c0 d0 * fC c0 * fD d0 := by
              intro x0; unfold srcPrefixVal
              change (∑ x0', ∑ c0, ∑ d0, t322Src T x0' c0 d0 * (if x0' = x0 then 1 else 0) * fC c0 * fD d0) =
                ∑ c0, ∑ d0, t322Src T x0 c0 d0 * fC c0 * fD d0
              rw [Finset.sum_comm]
              trans (∑ c0, ∑ d0, ∑ x0', if x0' = x0 then t322Src T x0' c0 d0 * fC c0 * fD d0 else 0)
              · refine Finset.sum_congr rfl fun c0 _ => ?_; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun x0' _ => by split_ifs <;> ring
              · simp
            simp_rw [hS0]; unfold srcPrefixVal
            trans (∑ x0 : Dom (.longWire 0), (∑ j : Fin r, c j x0 * d j x1) *
                (∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1), t322Src T x0 c0 d0 * fC c0 * fD d0))
            · refine Finset.sum_congr rfl fun x0 _ => ?_
              rw [← hFac x0 x1, ← hAT, Finset.mul_sum]; refine Finset.sum_congr rfl fun c0 _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d0 _ => by dsimp only [fC, fD]; ring
            · trans (∑ x0 : Dom (.longWire 0), ∑ j : Fin r,
                  d j x1 * (c j x0 * (∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1), t322Src T x0 c0 d0 * fC c0 * fD d0)))
              · refine Finset.sum_congr rfl fun x0 _ => ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
          simp_rw [hL1, Finset.mul_sum]
          rw [Finset.sum_comm]
          trans (∑ j : Fin r, (∑ x1 : Dom (.longWire 1), ψ j0 x1 * d j x1) *
              (∑ x0 : Dom (.longWire 0), c j x0 * srcPrefixVal T 0 U x0 bc bd))
          · simp_rw [hΨD]; simp [Finset.sum_ite_eq']
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x0 _ => by ring
        rw [hRecover T₀ rfl, hRecover T₁ hAeq.symm]
        exact Finset.sum_congr rfl fun x1 _ => by rw [hSrcPremEq 1 U hLU]
      · -- l = 2 (`decide (2 = 2) = true`)
        funext b
        rw [hRedSrcFormula T₀ _ U b, hRedSrcFormula T₁ _ U b]
        simp only [decide_eq_true_eq, ↓reduceDIte]
        have hE := hSrcPremEq 2 U hLU
          (b ⟨(0, true), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem0_liftShortArm])⟩)
          (if h0 : (0 : Fin 2) ∈ U then
            cast (by simp [srcShortLeg, h0, redDom3]) (b ⟨(1, true), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem1_liftShortArm, h0])⟩)
          else cast (by simp [srcShortLeg, h0, redDom3]) (b ⟨(1, false), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem1_liftShortArm, h0])⟩))
          (if h1 : (1 : Fin 2) ∈ U then
            cast (by simp [srcShortLeg, h1, redDom3]) (b ⟨(2, true), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem2_liftShortArm, h1])⟩)
          else cast (by simp [srcShortLeg, h1, redDom3]) (b ⟨(2, false), (mem_boundaryLegs_sourceScope _ _).mpr (by simp [mem2_liftShortArm, h1])⟩))
        simpa only [srcPrefixVal, ← hAeq] using hE
    · -- Sink premise on `thetaMArmInc 3`
      rcases Finset.mem_image.mp hV with ⟨⟨l, U⟩, hLU, rfl⟩
      dsimp only at *
      have hl3 : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
      rcases hl3 with rfl | rfl | rfl
      · -- l = 0 (`decide (0 ≠ 2) = true`): recover via `u` biorthogonality!
        funext b
        rw [hRedSnkFormula T₀ _ U b, hRedSnkFormula T₁ _ U b]
        simp only [show (decide ((0 : Fin 3) ≠ 2)) = true by decide, ↓reduceDIte]
        set j0 : Fin r := b ⟨(0, false), (mem_boundaryLegs_sinkScope _ _).mpr (by simp [mem0_liftShortArm])⟩
        have hRecover : ∀ (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
            (hAT : t322A T = t322A T₀) bc bd,
            (∑ x1 : Dom (.longWire 1), d j0 x1 * snkSuffixVal T 1 U x1 bc bd) =
              ∑ x0 : Dom (.longWire 0), u j0 x0 * snkSuffixVal T 0 U x0 bc bd := by
          intro T hAT bc bd
          have hL0 : ∀ x0 : Dom (.longWire 0),
              snkSuffixVal T 0 U x0 bc bd =
                ∑ j : Fin r, c j x0 * (∑ x1 : Dom (.longWire 1), d j x1 * snkSuffixVal T 1 U x1 bc bd) := by
            intro x0; unfold snkSuffixVal
            let fC (c1 : Dom (.shortOut 0)) : K :=
              if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [snkShortLeg, h0]) bc) c1
              else if c1 = cast (by simp [snkShortLeg, h0]) bc then 1 else 0
            let fD (d1 : Dom (.shortOut 1)) : K :=
              if h1 : (1 : Fin 2) ∈ U then t322D T (cast (by simp [snkShortLeg, h1]) bd) d1
              else if d1 = cast (by simp [snkShortLeg, h1]) bd then 1 else 0
            trans (∑ x2 : Dom (.longWire 2), ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1),
                ∑ x1 : Dom (.longWire 1), ∑ j : Fin r,
                (c j x0 * d j x1) * (t322Snk T x2 c1 d1 * t322B T x1 x2 * fC c1 * fD d1))
            · refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun d1 _ => ?_
              simp only [hAT, hFac, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun j _ => by dsimp only [fC, fD]; ring
            · trans (∑ j : Fin r, ∑ x1 : Dom (.longWire 1), ∑ x2 : Dom (.longWire 2),
                  ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1),
                  (c j x0 * d j x1) * (t322Snk T x2 c1 d1 * t322B T x1 x2 * fC c1 * fD d1))
              · let F (p : Dom (.longWire 2) × Dom (.shortOut 0) × Dom (.shortOut 1))
                      (q : Dom (.longWire 1) × Fin r) : K :=
                  (c q.2 x0 * d q.2 q.1) * (t322Snk T p.1 p.2.1 p.2.2 * t322B T q.1 p.1 * fC p.2.1 * fD p.2.2)
                have hSw : (∑ p, ∑ q, F p q) = ∑ q, ∑ p, F p q := Finset.sum_comm
                simp only [Fintype.sum_prod_type] at hSw
                rw [hSw, Finset.sum_comm]
              · refine Finset.sum_congr rfl fun j _ => ?_
                simp only [Finset.mul_sum]
                exact Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
                  Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun d1 _ => by
                    dsimp only [fC, fD]; ring
          simp_rw [hL0, Finset.mul_sum]
          rw [Finset.sum_comm]
          trans (∑ j : Fin r, (∑ x0 : Dom (.longWire 0), c j x0 * u j0 x0) *
              (∑ x1 : Dom (.longWire 1), d j x1 * snkSuffixVal T 1 U x1 bc bd))
          · simp_rw [hCU]; simp [Finset.sum_ite_eq']
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x1 _ => by ring
        rw [hRecover T₀ rfl, hRecover T₁ hAeq.symm]
        exact Finset.sum_congr rfl fun x0 _ => by rw [hSnkPremEq 0 U hLU]
      · -- l = 1 (`decide (1 ≠ 2) = true`)
        funext b
        rw [hRedSnkFormula T₀ _ U b, hRedSnkFormula T₁ _ U b]
        simp only [show (decide ((1 : Fin 3) ≠ 2)) = true by decide, ↓reduceDIte]
        exact Finset.sum_congr rfl fun x1 _ => by rw [hSnkPremEq 1 U hLU]
      · -- l = 2 (`decide (2 ≠ 2) = false`)
        funext b
        rw [hRedSnkFormula T₀ _ U b, hRedSnkFormula T₁ _ U b]
        simp only [show (decide ((2 : Fin 3) ≠ 2)) = false by decide, Bool.false_eq_true, ↓reduceDIte]
        exact hSnkPremEq 2 U hLU _ _ _
    · -- Observed midpoint singleton on `thetaMArmInc 3`
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi3 with rfl | rfl | rfl
      · -- arm 0: comes from `(1, 2) ∈ P.intervals` OR `(0, 2) ∈ P.intervals`!
        funext b
        rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton]
        simp only [mkRed, redMkRed, thetaArm_mkThetaTN, redArm]
        have h0Mem : ((1 : Fin 3), (2 : Fin 3)) ∈ P.intervals ∨ ((0 : Fin 3), (2 : Fin 3)) ∈ P.intervals := by
          unfold contractLong0Fix at hi
          by_contra hN; simp [hN] at hi; split_ifs at hi <;> simp at hi
        rcases h0Mem with h12 | h02
        · have hBeq : t322B T₀ = t322B T₁ := by
            funext x1 x2
            have hP := hPrem (longIntervalScope 1 2) (by
              unfold OneLongSeparateTheta.toPremSet
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨(1, 2), h12, rfl⟩))))
            let b' : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 1 2)) :=
              fun ⟨leg, hleg⟩ =>
                if h1 : leg = .longWire 1 then h1 ▸ x1
                else if h2 : leg = .longWire 2 then h2 ▸ x2
                else False.elim (by rw [boundaryLegs_long1] at hleg; simp [h1, h2] at hleg)
            have hE := congrFun hP b'
            rw [evalSubTNK_long1, evalSubTNK_long1] at hE
            have hne : (OneLongLeg.longWire 2 : OneLongLeg 2 2) ≠ .longWire 1 := by decide
            simpa [b', hne] using hE
          simp [hBeq]
        · have hABeq : ∀ x0 x2, (∑ x1 : Dom (.longWire 1), t322A T₀ x0 x1 * t322B T₀ x1 x2) =
              ∑ x1 : Dom (.longWire 1), t322A T₁ x0 x1 * t322B T₁ x1 x2 := by
            intro x0 x2
            have hP := hPrem longPairScope (by
              unfold OneLongSeparateTheta.toPremSet longPairScope
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨(0, 2), h02, rfl⟩))))
            let b' : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) longPairScope) :=
              fun ⟨leg, hleg⟩ =>
                if h0 : leg = .longWire 0 then h0 ▸ x0
                else if h2 : leg = .longWire 2 then h2 ▸ x2
                else False.elim (by rw [boundaryLegs_longPairScope] at hleg; simp [h0, h2] at hleg)
            have hE := congrFun hP b'
            rw [evalSubTNK_longPairScope, evalSubTNK_longPairScope] at hE
            have hne : (OneLongLeg.longWire 2 : OneLongLeg 2 2) ≠ .longWire 0 := by decide
            simpa [b', hne] using hE
          set j0 : Fin r := b ⟨(0, false), by rw [boundaryLegs_mArmSite]; simp⟩
          set x2 : Dom (.longWire 2) := b ⟨(0, true), by rw [boundaryLegs_mArmSite]; simp⟩
          have hRec : ∀ (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
              (hAT : t322A T = t322A T₀),
              (∑ x1 : Dom (.longWire 1), d j0 x1 * t322B T x1 x2) =
                ∑ x0 : Dom (.longWire 0), u j0 x0 * (∑ x1 : Dom (.longWire 1), t322A T x0 x1 * t322B T x1 x2) := by
            intro T hAT
            have hExp : ∀ x0, (∑ x1 : Dom (.longWire 1), t322A T x0 x1 * t322B T x1 x2) =
                ∑ j : Fin r, c j x0 * (∑ x1 : Dom (.longWire 1), d j x1 * t322B T x1 x2) := by
              intro x0; simp_rw [hAT, hFac, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x1 _ => by ring
            simp_rw [hExp, Finset.mul_sum]; rw [Finset.sum_comm]
            trans (∑ j : Fin r, (∑ x0 : Dom (.longWire 0), c j x0 * u j0 x0) *
                (∑ x1 : Dom (.longWire 1), d j x1 * t322B T x1 x2))
            · simp_rw [hCU]; simp [Finset.sum_ite_eq']
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x0 _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x1 _ => by ring
          rw [hRec T₀ rfl, hRec T₁ hAeq.symm]
          exact Finset.sum_congr rfl fun x0 _ => by rw [hABeq x0 x2]
      · -- arm 1: `P.fixedShort 0 = true`
        funext b
        rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton]
        simp only [mkRed, redMkRed, thetaArm_mkThetaTN, redArm]
        have hS0 : P.fixedShort 0 = true := by
          unfold contractLong0Fix at hi; by_contra hN
          have hF : P.fixedShort 0 = false := Bool.eq_false_iff.mpr hN
          simp [hF] at hi; split_ifs at hi <;> simp at hi
        have hP := hPrem {.short 0} (by
          unfold OneLongSeparateTheta.toPremSet
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩, rfl⟩))))
        set c0 : Dom (.shortIn 0) := b ⟨(1, false), by rw [boundaryLegs_mArmSite]; simp⟩
        set c1 : Dom (.shortOut 0) := b ⟨(1, true), by rw [boundaryLegs_mArmSite]; simp⟩
        let bC : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) {.short 0}) :=
          fun ⟨leg, hleg⟩ =>
            if h0 : leg = .shortIn 0 then h0 ▸ c0
            else if h1 : leg = .shortOut 0 then h1 ▸ c1
            else False.elim (by rw [boundaryLegs_short0] at hleg; simp [h0, h1] at hleg)
        have hE := congrFun hP bC
        rw [evalSubTNK_short0 T₀ bC (by rw [boundaryLegs_short0]),
            evalSubTNK_short0 T₁ bC (by rw [boundaryLegs_short0])] at hE
        have hne : (OneLongLeg.shortOut 0 : OneLongLeg 2 2) ≠ .shortIn 0 := by decide
        simpa [bC, hne] using hE
      · -- arm 2: `P.fixedShort 1 = true`
        funext b
        rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton]
        simp only [mkRed, redMkRed, thetaArm_mkThetaTN, redArm]
        have hS1 : P.fixedShort 1 = true := by
          unfold contractLong0Fix at hi; by_contra hN
          have hF : P.fixedShort 1 = false := Bool.eq_false_iff.mpr hN
          simp [hF] at hi; split_ifs at hi <;> simp at hi
        have hP := hPrem {.short 1} (by
          unfold OneLongSeparateTheta.toPremSet
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS1⟩, rfl⟩))))
        set d0 : Dom (.shortIn 1) := b ⟨(2, false), by rw [boundaryLegs_mArmSite]; simp⟩
        set d1 : Dom (.shortOut 1) := b ⟨(2, true), by rw [boundaryLegs_mArmSite]; simp⟩
        let bD : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) {.short 1}) :=
          fun ⟨leg, hleg⟩ =>
            if h0 : leg = .shortIn 1 then h0 ▸ d0
            else if h1 : leg = .shortOut 1 then h1 ▸ d1
            else False.elim (by rw [boundaryLegs_short1] at hleg; simp [h0, h1] at hleg)
        have hE := congrFun hP bD
        rw [evalSubTNK_short1 T₀ bD (by rw [boundaryLegs_short1]),
            evalSubTNK_short1 T₁ bD (by rw [boundaryLegs_short1])] at hE
        have hne : (OneLongLeg.shortOut 1 : OneLongLeg 2 2) ≠ .shortIn 1 := by decide
        simpa [bD, hne] using hE
  -- Apply `hEnt3` to `mkRed T₀, mkRed T₁` and deduce full-target equality!
  have hFull3 := congrFun ((hyperTNEntailsK_exactPremSet_iff K _ _).mp hEnt3 Dom3 (mkRed T₀) (mkRed T₁) hPrem3) emptyLegAssign
  have hFullEq : ∀ (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
      (hAT : t322A T = t322A T₀),
      evalFullTNK (thetaMArmInc 3) (mkRed T) ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc 2 2) T ∅ emptyLegAssign := by
    intro T hAT
    rw [evalFullTNK_thetaMArm, evalFullTNK_theta322]
    simp only [mkRed, redMkRed, thetaSrc_mkThetaTN, thetaSnk_mkThetaTN, thetaArm_mkThetaTN]
    let eX : (Fin r × Dom (.shortIn 0) × Dom (.shortIn 1)) ≃ (∀ i : Fin 3, redDom3 Dom r (i, false)) :=
      { toFun := fun ⟨j, c0, d0⟩ i => match i with | ⟨0, _⟩ => j | ⟨1, _⟩ => c0 | ⟨2, _⟩ => d0
        invFun := fun x => (x 0, x 1, x 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun x => by funext i; fin_cases i <;> rfl }
    let eY : (Dom (.longWire 2) × Dom (.shortOut 0) × Dom (.shortOut 1)) ≃ (∀ i : Fin 3, redDom3 Dom r (i, true)) :=
      { toFun := fun ⟨x2, c1, d1⟩ i => match i with | ⟨0, _⟩ => x2 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => d1
        invFun := fun y => (y 0, y 1, y 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun y => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp eX]
    conv_lhs => arg 2; ext x; rw [← Equiv.sum_comp eY]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_three, eX, eY, Equiv.coe_fn_mk, redArm]
    trans (∑ j : Fin r, ∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
        ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
        ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1), ∑ x1 : Dom (.longWire 1),
        (c j x0 * d j x1) * (t322Src T x0 c0 d0 * t322Snk T x2 c1 d1 * t322B T x1 x2 * t322C T c0 c1 * t322D T d0 d1))
    · refine Finset.sum_congr rfl fun j _ => ?_
      let G (x0 : Dom (.longWire 0)) (x2 : Dom (.longWire 2)) (c0 : Dom (.shortIn 0))
          (c1 : Dom (.shortOut 0)) (d0 : Dom (.shortIn 1)) (d1 : Dom (.shortOut 1)) : K :=
        ∑ x1 : Dom (.longWire 1),
          (c j x0 * d j x1) * (t322Src T x0 c0 d0 * t322Snk T x2 c1 d1 * t322B T x1 x2 * t322C T c0 c1 * t322D T d0 d1)
      have h1 : ∀ c0 d0 x2 c1 d1,
          (∑ x0 : Dom (.longWire 0), t322Src T x0 c0 d0 * c j x0) * t322Snk T x2 c1 d1 *
            ((∑ x1 : Dom (.longWire 1), d j x1 * t322B T x1 x2) * t322C T c0 c1 * t322D T d0 d1) =
          ∑ x0 : Dom (.longWire 0), G x0 x2 c0 c1 d0 d1 := by
        intro c0 d0 x2 c1 d1; dsimp [G]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => by ring
      simp_rw [h1]
      -- Reorder `(c0, d0, x2, c1, d1, x0)` to `(x0, x2, c0, c1, d0, d1)` via a single `Equiv.sum_comp`!
      let ePerm : (Dom (.longWire 0) × Dom (.longWire 2) × Dom (.shortIn 0) × Dom (.shortOut 0) ×
          Dom (.shortIn 1) × Dom (.shortOut 1)) ≃
          (Dom (.shortIn 0) × Dom (.shortIn 1) × Dom (.longWire 2) × Dom (.shortOut 0) ×
          Dom (.shortOut 1) × Dom (.longWire 0)) :=
        { toFun := fun ⟨x0, x2, c0, c1, d0, d1⟩ => (c0, d0, x2, c1, d1, x0)
          invFun := fun ⟨c0, d0, x2, c1, d1, x0⟩ => (x0, x2, c0, c1, d0, d1)
          left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
      have hRe := Equiv.sum_comp ePerm (fun p => G p.2.2.2.2.2 p.2.2.1 p.1 p.2.2.2.1 p.2.1 p.2.2.2.2.1)
      simp only [Fintype.sum_prod_type, ePerm, Equiv.coe_fn_mk] at hRe
      exact hRe.symm
    · let H (j : Fin r) (p : Dom (.longWire 0) × Dom (.longWire 2) × Dom (.shortIn 0) ×
          Dom (.shortOut 0) × Dom (.shortIn 1) × Dom (.shortOut 1)) : K :=
        ∑ x1 : Dom (.longWire 1),
          (c j p.1 * d j x1) * (t322Src T p.1 p.2.2.1 p.2.2.2.2.1 * t322Snk T p.2.1 p.2.2.2.1 p.2.2.2.2.2 *
            t322B T x1 p.2.1 * t322C T p.2.2.1 p.2.2.2.1 * t322D T p.2.2.2.2.1 p.2.2.2.2.2)
      have hSw : (∑ j : Fin r, ∑ p, H j p) = ∑ p, ∑ j : Fin r, H j p := Finset.sum_comm
      simp only [Fintype.sum_prod_type, H] at hSw
      rw [hSw]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x2 _ =>
        Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
        Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← hFac, ← hAT]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x1 _ => by ring
  funext x
  have hx : x = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
  rw [hx, ← hFullEq T₀ rfl, ← hFullEq T₁ hAeq.symm]; exact hFull3

private lemma evalSubTNK_thetaMArm_sourceScope_expanded {K : Type} [Field K]
    {Dom3 : Fin 3 × Bool → Type} [∀ l, Fintype (Dom3 l)] [∀ l, DecidableEq (Dom3 l)]
    (S : ∀ e : Fin (3 + 2), HNTensorK K Dom3 (thetaMArmInc 3 e))
    (V : Finset (Fin 3))
    (b3 : LegAssign Dom3 (boundaryLegs (thetaMArmInc 3) (sourceScope V))) :
    evalSubTNK (thetaMArmInc 3) S (sourceScope V) (boundaryLegs (thetaMArmInc 3) (sourceScope V)) b3 =
      ∑ x0 : Dom3 (0, false), ∑ c0 : Dom3 (1, false), ∑ d0 : Dom3 (2, false),
        thetaSrc S (fun i => match i with | ⟨0, _⟩ => x0 | ⟨1, _⟩ => c0 | ⟨2, _⟩ => d0) *
        (if h0 : (0 : Fin 3) ∈ V then thetaArm S 0 x0 (b3 ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0])⟩)
         else if x0 = b3 ⟨(0, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h0])⟩ then 1 else 0) *
        (if h1 : (1 : Fin 3) ∈ V then thetaArm S 1 c0 (b3 ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1])⟩)
         else if c0 = b3 ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1])⟩ then 1 else 0) *
        (if h2 : (2 : Fin 3) ∈ V then thetaArm S 2 d0 (b3 ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2])⟩)
         else if d0 = b3 ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2])⟩ then 1 else 0) := by
  rw [evalSubTNK_thetaMArm_sourceScope]
  let W0 : Type := if (0 : Fin 3) ∈ V then Dom3 (0, false) else PUnit
  let W1 : Type := if (1 : Fin 3) ∈ V then Dom3 (1, false) else PUnit
  let W2 : Type := if (2 : Fin 3) ∈ V then Dom3 (2, false) else PUnit
  have : Fintype W0 := by dsimp [W0]; split_ifs <;> infer_instance
  have : Fintype W1 := by dsimp [W1]; split_ifs <;> infer_instance
  have : Fintype W2 := by dsimp [W2]; split_ifs <;> infer_instance
  let hPos0 : (0 : Fin 3) ∈ V → W0 = Dom3 (0, false) := fun h => by simp [W0, h]
  let hNeg0 : (0 : Fin 3) ∉ V → W0 = PUnit := fun h => by simp [W0, h]
  let hPos1 : (1 : Fin 3) ∈ V → W1 = Dom3 (1, false) := fun h => by simp [W1, h]
  let hNeg1 : (1 : Fin 3) ∉ V → W1 = PUnit := fun h => by simp [W1, h]
  let hPos2 : (2 : Fin 3) ∈ V → W2 = Dom3 (2, false) := fun h => by simp [W2, h]
  let hNeg2 : (2 : Fin 3) ∉ V → W2 = PUnit := fun h => by simp [W2, h]
  let eW : (W0 × W1 × W2) ≃ (∀ i : ↥V, Dom3 (i.1, false)) :=
    { toFun := fun ⟨w0, w1, w2⟩ ⟨i, hi⟩ => match i, hi with
        | ⟨0, _⟩, hi => cast (hPos0 hi) w0
        | ⟨1, _⟩, hi => cast (hPos1 hi) w1
        | ⟨2, _⟩, hi => cast (hPos2 hi) w2
      invFun := fun w =>
        (if h : (0 : Fin 3) ∈ V then cast (hPos0 h).symm (w ⟨0, h⟩) else cast (hNeg0 h).symm PUnit.unit,
         if h : (1 : Fin 3) ∈ V then cast (hPos1 h).symm (w ⟨1, h⟩) else cast (hNeg1 h).symm PUnit.unit,
         if h : (2 : Fin 3) ∈ V then cast (hPos2 h).symm (w ⟨2, h⟩) else cast (hNeg2 h).symm PUnit.unit)
      left_inv := fun ⟨w0, w1, w2⟩ => Prod.ext
        (by
          by_cases h : (0 : Fin 3) ∈ V
          · simp [h]
          · have : Subsingleton W0 := by dsimp [W0]; simp [h]; infer_instance
            exact Subsingleton.elim _ _)
        (Prod.ext
          (by
            by_cases h : (1 : Fin 3) ∈ V
            · simp [h]
            · have : Subsingleton W1 := by dsimp [W1]; simp [h]; infer_instance
              exact Subsingleton.elim _ _)
          (by
            by_cases h : (2 : Fin 3) ∈ V
            · simp [h]
            · have : Subsingleton W2 := by dsimp [W2]; simp [h]; infer_instance
              exact Subsingleton.elim _ _))
      right_inv := fun w => by
        funext ⟨i, hi⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi3 with rfl | rfl | rfl
        · simp [hi]
        · simp [hi]
        · simp [hi] }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext w0; rw [Fintype.sum_prod_type]
  have hProdV : ∀ (f : Fin 3 → K), (∏ i : ↥V, f i.1) =
      (if (0 : Fin 3) ∈ V then f 0 else 1) * (if (1 : Fin 3) ∈ V then f 1 else 1) * (if (2 : Fin 3) ∈ V then f 2 else 1) := by
    intro f; rw [Finset.prod_coe_sort V]
    have hF : (∏ i ∈ V, f i) = ∏ i : Fin 3, if i ∈ V then f i else 1 := by
      rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hF, Fin.prod_univ_three]
  have hCol : ∀ {α W : Type} [Fintype α] [DecidableEq α] [Fintype W] (P : Prop) [Decidable P]
      (hPos : P → W = α) (hNeg : ¬ P → W = PUnit)
      (a₀ : ¬ P → α) (f : α → K) (g : P → α → K),
      (∑ w : W,
        f (if h : P then cast (hPos h) w else a₀ h) *
        (if h : P then g h (cast (hPos h) w) else 1)) =
      ∑ a : α, f a * (if h : P then g h a else if a = a₀ h then 1 else 0) := by
    intro α W _ _ _ P _ hPos hNeg a₀ f g; by_cases hP : P
    · simp only [hP, ↓reduceDIte]
      let e : α ≃ W := Equiv.cast (hPos hP).symm
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun a _ => by
        have hct : cast (hPos hP) (e a) = a := by dsimp [e]; simp
        rw [hct]
    · simp only [hP, ↓reduceDIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let e : PUnit ≃ W := Equiv.cast (hNeg hP).symm
      rw [← Equiv.sum_comp e, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
  let a0 : (0 : Fin 3) ∉ V → Dom3 (0, false) := fun h => b3 ⟨(0, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩
  let a1 : (1 : Fin 3) ∉ V → Dom3 (1, false) := fun h => b3 ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩
  let a2 : (2 : Fin 3) ∉ V → Dom3 (2, false) := fun h => b3 ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩
  let g0 : (0 : Fin 3) ∈ V → Dom3 (0, false) → K := fun h x0 => thetaArm S 0 x0 (b3 ⟨(0, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩)
  let g1 : (1 : Fin 3) ∈ V → Dom3 (1, false) → K := fun h c0 => thetaArm S 1 c0 (b3 ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩)
  let g2 : (2 : Fin 3) ∈ V → Dom3 (2, false) → K := fun h d0 => thetaArm S 2 d0 (b3 ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩)
  let val0 (w0 : W0) : Dom3 (0, false) := if h : (0 : Fin 3) ∈ V then cast (hPos0 h) w0 else a0 h
  let val1 (w1 : W1) : Dom3 (1, false) := if h : (1 : Fin 3) ∈ V then cast (hPos1 h) w1 else a1 h
  let val2 (w2 : W2) : Dom3 (2, false) := if h : (2 : Fin 3) ∈ V then cast (hPos2 h) w2 else a2 h
  let arm0 (w0 : W0) : K := if h : (0 : Fin 3) ∈ V then g0 h (cast (hPos0 h) w0) else 1
  let arm1 (w1 : W1) : K := if h : (1 : Fin 3) ∈ V then g1 h (cast (hPos1 h) w1) else 1
  let arm2 (w2 : W2) : K := if h : (2 : Fin 3) ∈ V then g2 h (cast (hPos2 h) w2) else 1
  let f0 (x0 : Dom3 (0, false)) : K := if h : (0 : Fin 3) ∈ V then g0 h x0 else if x0 = a0 h then 1 else 0
  let f1 (c0 : Dom3 (1, false)) : K := if h : (1 : Fin 3) ∈ V then g1 h c0 else if c0 = a1 h then 1 else 0
  let f2 (d0 : Dom3 (2, false)) : K := if h : (2 : Fin 3) ∈ V then g2 h d0 else if d0 = a2 h then 1 else 0
  let srcV (x0 : Dom3 (0, false)) (c0 : Dom3 (1, false)) (d0 : Dom3 (2, false)) : K :=
    thetaSrc S (fun i => match i with | ⟨0, _⟩ => x0 | ⟨1, _⟩ => c0 | ⟨2, _⟩ => d0)
  have hStep : ∀ (w0 : W0) (w1 : W1) (w2 : W2),
      thetaSrc S (fun i => if h : i ∈ V then eW (w0, w1, w2) ⟨i, h⟩ else b3 ⟨(i, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩) *
      (∏ i : ↥V, thetaArm S i.1 (eW (w0, w1, w2) i) (b3 ⟨(i.1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [i.2])⟩)) =
      (srcV (val0 w0) (val1 w1) (val2 w2) * arm0 w0 * arm1 w1) * arm2 w2 := by
    intro w0 w1 w2
    have hVec : ((fun i : Fin 3 => if h : i ∈ V then eW (w0, w1, w2) ⟨i, h⟩ else b3 ⟨(i, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h])⟩) : ∀ i : Fin 3, Dom3 (i, false)) =
        (fun i => match i with | ⟨0, _⟩ => val0 w0 | ⟨1, _⟩ => val1 w1 | ⟨2, _⟩ => val2 w2) := by
      funext i
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi3 with rfl | rfl | rfl
      · simp [eW, val0, a0]
      · simp [eW, val1, a1]
      · simp [eW, val2, a2]
    rw [hVec]
    have hP := hProdV (fun i => if hi : i ∈ V then thetaArm S i (eW (w0, w1, w2) ⟨i, hi⟩) (b3 ⟨(i, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [hi])⟩) else 1)
    have hPE : (∏ i : ↥V, thetaArm S i.1 (eW (w0, w1, w2) i) (b3 ⟨(i.1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [i.2])⟩)) =
        (∏ i : ↥V, if hi : i.1 ∈ V then thetaArm S i.1 (eW (w0, w1, w2) ⟨i.1, hi⟩) (b3 ⟨(i.1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [hi])⟩) else 1) :=
      Finset.prod_congr rfl fun i _ => by simp [i.2]
    rw [hPE, hP]
    dsimp only [srcV, arm0, arm1, arm2, g0, g1, g2]
    by_cases h0 : (0 : Fin 3) ∈ V <;> by_cases h1 : (1 : Fin 3) ∈ V <;> by_cases h2 : (2 : Fin 3) ∈ V <;>
      simp [h0, h1, h2, eW] <;> ring
  trans (∑ w0 : W0, ∑ w1 : W1, ∑ w2 : W2, (srcV (val0 w0) (val1 w1) (val2 w2) * arm0 w0 * arm1 w1) * arm2 w2)
  · exact Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => hStep w0 w1 w2
  calc (∑ w0 : W0, ∑ w1 : W1, ∑ w2 : W2, (srcV (val0 w0) (val1 w1) (val2 w2) * arm0 w0 * arm1 w1) * arm2 w2)
      = ∑ w0 : W0, ∑ w1 : W1, ∑ d0 : Dom3 (2, false),
          (srcV (val0 w0) (val1 w1) d0 * arm0 w0 * arm1 w1) * f2 d0 :=
        Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ =>
          hCol ((2 : Fin 3) ∈ V) hPos2 hNeg2 a2 (fun d0 => srcV (val0 w0) (val1 w1) d0 * arm0 w0 * arm1 w1) g2
    _ = ∑ w0 : W0, ∑ d0 : Dom3 (2, false), ∑ w1 : W1,
          (srcV (val0 w0) (val1 w1) d0 * arm0 w0 * f2 d0) * arm1 w1 := by
        refine Finset.sum_congr rfl fun w0 _ => ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w0 : W0, ∑ d0 : Dom3 (2, false), ∑ c0 : Dom3 (1, false),
          (srcV (val0 w0) c0 d0 * arm0 w0 * f2 d0) * f1 c0 :=
        Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun d0 _ =>
          hCol ((1 : Fin 3) ∈ V) hPos1 hNeg1 a1 (fun c0 => srcV (val0 w0) c0 d0 * arm0 w0 * f2 d0) g1
    _ = ∑ d0 : Dom3 (2, false), ∑ c0 : Dom3 (1, false), ∑ w0 : W0,
          (srcV (val0 w0) c0 d0 * f1 c0 * f2 d0) * arm0 w0 := by
        trans (∑ d0 : Dom3 (2, false), ∑ w0 : W0, ∑ c0 : Dom3 (1, false),
            (srcV (val0 w0) c0 d0 * f1 c0 * f2 d0) * arm0 w0)
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d0 : Dom3 (2, false), ∑ c0 : Dom3 (1, false), ∑ x0 : Dom3 (0, false),
          (srcV x0 c0 d0 * f1 c0 * f2 d0) * f0 x0 :=
        Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun c0 _ =>
          hCol ((0 : Fin 3) ∈ V) hPos0 hNeg0 a0 (fun x0 => srcV x0 c0 d0 * f1 c0 * f2 d0) g0
    _ = ∑ x0 : Dom3 (0, false), ∑ c0 : Dom3 (1, false), ∑ d0 : Dom3 (2, false),
          srcV x0 c0 d0 * f0 x0 * f1 c0 * f2 d0 := by
        trans (∑ d0 : Dom3 (2, false), ∑ x0 : Dom3 (0, false), ∑ c0 : Dom3 (1, false),
            srcV x0 c0 d0 * f0 x0 * f1 c0 * f2 d0)
        · refine Finset.sum_congr rfl fun d0 _ => ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma evalSubTNK_thetaMArm_sinkScope_expanded {K : Type} [Field K]
    {Dom3 : Fin 3 × Bool → Type} [∀ l, Fintype (Dom3 l)] [∀ l, DecidableEq (Dom3 l)]
    (S : ∀ e : Fin (3 + 2), HNTensorK K Dom3 (thetaMArmInc 3 e))
    (V : Finset (Fin 3))
    (b3 : LegAssign Dom3 (boundaryLegs (thetaMArmInc 3) (sinkScope V))) :
    evalSubTNK (thetaMArmInc 3) S (sinkScope V) (boundaryLegs (thetaMArmInc 3) (sinkScope V)) b3 =
      ∑ x2 : Dom3 (0, true), ∑ c1 : Dom3 (1, true), ∑ d1 : Dom3 (2, true),
        thetaSnk S (fun i => match i with | ⟨0, _⟩ => x2 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => d1) *
        (if h0 : (0 : Fin 3) ∈ V then thetaArm S 0 (b3 ⟨(0, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0])⟩) x2
         else if b3 ⟨(0, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h0])⟩ = x2 then 1 else 0) *
        (if h1 : (1 : Fin 3) ∈ V then thetaArm S 1 (b3 ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1])⟩) c1
         else if c1 = b3 ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1])⟩ then 1 else 0) *
        (if h2 : (2 : Fin 3) ∈ V then thetaArm S 2 (b3 ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2])⟩) d1
         else if d1 = b3 ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2])⟩ then 1 else 0) := by
  rw [evalSubTNK_thetaMArm_sinkScope]
  let W0 : Type := if (0 : Fin 3) ∈ V then Dom3 (0, true) else PUnit
  let W1 : Type := if (1 : Fin 3) ∈ V then Dom3 (1, true) else PUnit
  let W2 : Type := if (2 : Fin 3) ∈ V then Dom3 (2, true) else PUnit
  have : Fintype W0 := by dsimp [W0]; split_ifs <;> infer_instance
  have : Fintype W1 := by dsimp [W1]; split_ifs <;> infer_instance
  have : Fintype W2 := by dsimp [W2]; split_ifs <;> infer_instance
  let hPos0 : (0 : Fin 3) ∈ V → W0 = Dom3 (0, true) := fun h => by simp [W0, h]
  let hNeg0 : (0 : Fin 3) ∉ V → W0 = PUnit := fun h => by simp [W0, h]
  let hPos1 : (1 : Fin 3) ∈ V → W1 = Dom3 (1, true) := fun h => by simp [W1, h]
  let hNeg1 : (1 : Fin 3) ∉ V → W1 = PUnit := fun h => by simp [W1, h]
  let hPos2 : (2 : Fin 3) ∈ V → W2 = Dom3 (2, true) := fun h => by simp [W2, h]
  let hNeg2 : (2 : Fin 3) ∉ V → W2 = PUnit := fun h => by simp [W2, h]
  let eW : (W0 × W1 × W2) ≃ (∀ i : ↥V, Dom3 (i.1, true)) :=
    { toFun := fun ⟨w0, w1, w2⟩ ⟨i, hi⟩ => match i, hi with
        | ⟨0, _⟩, hi => cast (hPos0 hi) w0
        | ⟨1, _⟩, hi => cast (hPos1 hi) w1
        | ⟨2, _⟩, hi => cast (hPos2 hi) w2
      invFun := fun w =>
        (if h : (0 : Fin 3) ∈ V then cast (hPos0 h).symm (w ⟨0, h⟩) else cast (hNeg0 h).symm PUnit.unit,
         if h : (1 : Fin 3) ∈ V then cast (hPos1 h).symm (w ⟨1, h⟩) else cast (hNeg1 h).symm PUnit.unit,
         if h : (2 : Fin 3) ∈ V then cast (hPos2 h).symm (w ⟨2, h⟩) else cast (hNeg2 h).symm PUnit.unit)
      left_inv := fun ⟨w0, w1, w2⟩ => Prod.ext
        (by
          by_cases h : (0 : Fin 3) ∈ V
          · simp [h]
          · have : Subsingleton W0 := by dsimp [W0]; simp [h]; infer_instance
            exact Subsingleton.elim _ _)
        (Prod.ext
          (by
            by_cases h : (1 : Fin 3) ∈ V
            · simp [h]
            · have : Subsingleton W1 := by dsimp [W1]; simp [h]; infer_instance
              exact Subsingleton.elim _ _)
          (by
            by_cases h : (2 : Fin 3) ∈ V
            · simp [h]
            · have : Subsingleton W2 := by dsimp [W2]; simp [h]; infer_instance
              exact Subsingleton.elim _ _))
      right_inv := fun w => by
        funext ⟨i, hi⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi3 with rfl | rfl | rfl
        · simp [hi]
        · simp [hi]
        · simp [hi] }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext w0; rw [Fintype.sum_prod_type]
  have hProdV : ∀ (f : Fin 3 → K), (∏ i : ↥V, f i.1) =
      (if (0 : Fin 3) ∈ V then f 0 else 1) * (if (1 : Fin 3) ∈ V then f 1 else 1) * (if (2 : Fin 3) ∈ V then f 2 else 1) := by
    intro f; rw [Finset.prod_coe_sort V]
    have hF : (∏ i ∈ V, f i) = ∏ i : Fin 3, if i ∈ V then f i else 1 := by
      rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hF, Fin.prod_univ_three]
  have hCol : ∀ {α W : Type} [Fintype α] [DecidableEq α] [Fintype W] (P : Prop) [Decidable P]
      (hPos : P → W = α) (hNeg : ¬ P → W = PUnit)
      (a₀ : ¬ P → α) (f : α → K) (g : P → α → K),
      (∑ w : W,
        f (if h : P then cast (hPos h) w else a₀ h) *
        (if h : P then g h (cast (hPos h) w) else 1)) =
      ∑ a : α, f a * (if h : P then g h a else if a = a₀ h then 1 else 0) := by
    intro α W _ _ _ P _ hPos hNeg a₀ f g; by_cases hP : P
    · simp only [hP, ↓reduceDIte]
      let e : α ≃ W := Equiv.cast (hPos hP).symm
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun a _ => by
        have hct : cast (hPos hP) (e a) = a := by dsimp [e]; simp
        rw [hct]
    · simp only [hP, ↓reduceDIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let e : PUnit ≃ W := Equiv.cast (hNeg hP).symm
      rw [← Equiv.sum_comp e, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
  let a0 : (0 : Fin 3) ∉ V → Dom3 (0, true) := fun h => b3 ⟨(0, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩
  let a1 : (1 : Fin 3) ∉ V → Dom3 (1, true) := fun h => b3 ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩
  let a2 : (2 : Fin 3) ∉ V → Dom3 (2, true) := fun h => b3 ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩
  let g0 : (0 : Fin 3) ∈ V → Dom3 (0, true) → K := fun h x2 => thetaArm S 0 (b3 ⟨(0, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) x2
  let g1 : (1 : Fin 3) ∈ V → Dom3 (1, true) → K := fun h c1 => thetaArm S 1 (b3 ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) c1
  let g2 : (2 : Fin 3) ∈ V → Dom3 (2, true) → K := fun h d1 => thetaArm S 2 (b3 ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) d1
  let val0 (w0 : W0) : Dom3 (0, true) := if h : (0 : Fin 3) ∈ V then cast (hPos0 h) w0 else a0 h
  let val1 (w1 : W1) : Dom3 (1, true) := if h : (1 : Fin 3) ∈ V then cast (hPos1 h) w1 else a1 h
  let val2 (w2 : W2) : Dom3 (2, true) := if h : (2 : Fin 3) ∈ V then cast (hPos2 h) w2 else a2 h
  let arm0 (w0 : W0) : K := if h : (0 : Fin 3) ∈ V then g0 h (cast (hPos0 h) w0) else 1
  let arm1 (w1 : W1) : K := if h : (1 : Fin 3) ∈ V then g1 h (cast (hPos1 h) w1) else 1
  let arm2 (w2 : W2) : K := if h : (2 : Fin 3) ∈ V then g2 h (cast (hPos2 h) w2) else 1
  let f0 (x2 : Dom3 (0, true)) : K := if h : (0 : Fin 3) ∈ V then g0 h x2 else if x2 = a0 h then 1 else 0
  let f0' (x2 : Dom3 (0, true)) : K := if h : (0 : Fin 3) ∈ V then g0 h x2 else if a0 h = x2 then 1 else 0
  let f1 (c1 : Dom3 (1, true)) : K := if h : (1 : Fin 3) ∈ V then g1 h c1 else if c1 = a1 h then 1 else 0
  let f2 (d1 : Dom3 (2, true)) : K := if h : (2 : Fin 3) ∈ V then g2 h d1 else if d1 = a2 h then 1 else 0
  let snkV (x2 : Dom3 (0, true)) (c1 : Dom3 (1, true)) (d1 : Dom3 (2, true)) : K :=
    thetaSnk S (fun i => match i with | ⟨0, _⟩ => x2 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => d1)
  have hStep : ∀ (w0 : W0) (w1 : W1) (w2 : W2),
      thetaSnk S (fun i => if h : i ∈ V then eW (w0, w1, w2) ⟨i, h⟩ else b3 ⟨(i, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) *
      (∏ i : ↥V, thetaArm S i.1 (b3 ⟨(i.1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [i.2])⟩) (eW (w0, w1, w2) i)) =
      (snkV (val0 w0) (val1 w1) (val2 w2) * arm0 w0 * arm1 w1) * arm2 w2 := by
    intro w0 w1 w2
    have hVec : ((fun i : Fin 3 => if h : i ∈ V then eW (w0, w1, w2) ⟨i, h⟩ else b3 ⟨(i, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h])⟩) : ∀ i : Fin 3, Dom3 (i, true)) =
        (fun i => match i with | ⟨0, _⟩ => val0 w0 | ⟨1, _⟩ => val1 w1 | ⟨2, _⟩ => val2 w2) := by
      funext i
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi3 with rfl | rfl | rfl
      · simp [eW, val0, a0]
      · simp [eW, val1, a1]
      · simp [eW, val2, a2]
    rw [hVec]
    have hP := hProdV (fun i => if hi : i ∈ V then thetaArm S i (b3 ⟨(i, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [hi])⟩) (eW (w0, w1, w2) ⟨i, hi⟩) else 1)
    have hPE : (∏ i : ↥V, thetaArm S i.1 (b3 ⟨(i.1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [i.2])⟩) (eW (w0, w1, w2) i)) =
        (∏ i : ↥V, if hi : i.1 ∈ V then thetaArm S i.1 (b3 ⟨(i.1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [hi])⟩) (eW (w0, w1, w2) ⟨i.1, hi⟩) else 1) :=
      Finset.prod_congr rfl fun i _ => by simp [i.2]
    rw [hPE, hP]
    dsimp only [snkV, arm0, arm1, arm2, g0, g1, g2]
    by_cases h0 : (0 : Fin 3) ∈ V <;> by_cases h1 : (1 : Fin 3) ∈ V <;> by_cases h2 : (2 : Fin 3) ∈ V <;>
      simp [h0, h1, h2, eW] <;> ring
  trans (∑ w0 : W0, ∑ w1 : W1, ∑ w2 : W2, (snkV (val0 w0) (val1 w1) (val2 w2) * arm0 w0 * arm1 w1) * arm2 w2)
  · exact Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => hStep w0 w1 w2
  calc (∑ w0 : W0, ∑ w1 : W1, ∑ w2 : W2, (snkV (val0 w0) (val1 w1) (val2 w2) * arm0 w0 * arm1 w1) * arm2 w2)
      = ∑ w0 : W0, ∑ w1 : W1, ∑ d1 : Dom3 (2, true),
          (snkV (val0 w0) (val1 w1) d1 * arm0 w0 * arm1 w1) * f2 d1 :=
        Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ =>
          hCol ((2 : Fin 3) ∈ V) hPos2 hNeg2 a2 (fun d1 => snkV (val0 w0) (val1 w1) d1 * arm0 w0 * arm1 w1) g2
    _ = ∑ w0 : W0, ∑ d1 : Dom3 (2, true), ∑ w1 : W1,
          (snkV (val0 w0) (val1 w1) d1 * arm0 w0 * f2 d1) * arm1 w1 := by
        refine Finset.sum_congr rfl fun w0 _ => ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w0 : W0, ∑ d1 : Dom3 (2, true), ∑ c1 : Dom3 (1, true),
          (snkV (val0 w0) c1 d1 * arm0 w0 * f2 d1) * f1 c1 :=
        Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun d1 _ =>
          hCol ((1 : Fin 3) ∈ V) hPos1 hNeg1 a1 (fun c1 => snkV (val0 w0) c1 d1 * arm0 w0 * f2 d1) g1
    _ = ∑ d1 : Dom3 (2, true), ∑ c1 : Dom3 (1, true), ∑ w0 : W0,
          (snkV (val0 w0) c1 d1 * f1 c1 * f2 d1) * arm0 w0 := by
        trans (∑ d1 : Dom3 (2, true), ∑ w0 : W0, ∑ c1 : Dom3 (1, true),
            (snkV (val0 w0) c1 d1 * f1 c1 * f2 d1) * arm0 w0)
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d1 : Dom3 (2, true), ∑ c1 : Dom3 (1, true), ∑ x2 : Dom3 (0, true),
          (snkV x2 c1 d1 * f1 c1 * f2 d1) * f0 x2 :=
        Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun c1 _ =>
          hCol ((0 : Fin 3) ∈ V) hPos0 hNeg0 a0 (fun x2 => snkV x2 c1 d1 * f1 c1 * f2 d1) g0
    _ = ∑ x2 : Dom3 (0, true), ∑ c1 : Dom3 (1, true), ∑ d1 : Dom3 (2, true),
          snkV x2 c1 d1 * f0' x2 * f1 c1 * f2 d1 := by
        trans (∑ d1 : Dom3 (2, true), ∑ x2 : Dom3 (0, true), ∑ c1 : Dom3 (1, true),
            snkV x2 c1 d1 * f0' x2 * f1 c1 * f2 d1)
        · refine Finset.sum_congr rfl fun d1 _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun c1 _ => ?_
          have hf0eq : f0 x2 = f0' x2 := by
            dsimp only [f0, f0']
            by_cases h0 : (0 : Fin 3) ∈ V
            · simp only [h0, ↓reduceDIte]
            · simp only [h0, ↓reduceDIte]
              by_cases hEq : x2 = a0 h0
              · simp only [hEq, ↓reduceIte]
              · have hNe : a0 h0 ≠ x2 := Ne.symm hEq
                simp only [hEq, hNe, ↓reduceIte]
          rw [hf0eq]; ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma contractLong0_upward {K : Type} [Field K] (P : OneLongSeparateTheta 2 2) :
    ∀ d : ℕ, TwinLE K (thetaMArmInc 3)
        (sepHubPremM (contractLong0Src P) (contractLong0Snk P) (contractLong0Fix P)) d →
      TwinLE K (oneLongThetaInc 2 2) P.toPremSet d := by
  intro d ⟨Dom3, hF3, hD3, hCard3, S₀, S₁, hPrem3, hSep3⟩
  let Dom : OneLongLeg 2 2 → Type
    | .longWire ⟨0, _⟩ => Dom3 (0, false)
    | .longWire ⟨1, _⟩ => Dom3 (0, false)
    | .longWire ⟨2, _⟩ => Dom3 (0, true)
    | .shortIn ⟨0, _⟩  => Dom3 (1, false)
    | .shortOut ⟨0, _⟩ => Dom3 (1, true)
    | .shortIn ⟨1, _⟩  => Dom3 (2, false)
    | .shortOut ⟨1, _⟩ => Dom3 (2, true)
  let instF : ∀ l : OneLongLeg 2 2, Fintype (Dom l) := fun
    | .longWire ⟨0, _⟩ => hF3 (0, false)
    | .longWire ⟨1, _⟩ => hF3 (0, false)
    | .longWire ⟨2, _⟩ => hF3 (0, true)
    | .shortIn ⟨0, _⟩  => hF3 (1, false)
    | .shortOut ⟨0, _⟩ => hF3 (1, true)
    | .shortIn ⟨1, _⟩  => hF3 (2, false)
    | .shortOut ⟨1, _⟩ => hF3 (2, true)
  let instD : ∀ l : OneLongLeg 2 2, DecidableEq (Dom l) := fun
    | .longWire ⟨0, _⟩ => hD3 (0, false)
    | .longWire ⟨1, _⟩ => hD3 (0, false)
    | .longWire ⟨2, _⟩ => hD3 (0, true)
    | .shortIn ⟨0, _⟩  => hD3 (1, false)
    | .shortOut ⟨0, _⟩ => hD3 (1, true)
    | .shortIn ⟨1, _⟩  => hD3 (2, false)
    | .shortOut ⟨1, _⟩ => hD3 (2, true)
  let mkLift (S : ∀ e : Fin (3 + 2), HNTensorK K Dom3 (thetaMArmInc 3 e)) :
      ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e) :=
    mkT322
      (fun x0 c0 d0 => thetaSrc S (fun i => match i with | ⟨0, _⟩ => x0 | ⟨1, _⟩ => c0 | ⟨2, _⟩ => d0))
      (fun x2 c1 d1 => thetaSnk S (fun i => match i with | ⟨0, _⟩ => x2 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => d1))
      (fun x0 x1 => if x0 = x1 then 1 else 0)
      (fun x1 x2 => thetaArm S 0 x1 x2)
      (fun c0 c1 => thetaArm S 1 c0 c1)
      (fun d0 d1 => thetaArm S 2 d0 d1)
  refine ⟨Dom, instF, instD, fun l => ?_, mkLift S₀, mkLift S₁, ?_, ?_⟩
  · match l with
    | .longWire ⟨0, _⟩ => exact hCard3 (0, false)
    | .longWire ⟨1, _⟩ => exact hCard3 (0, false)
    | .longWire ⟨2, _⟩ => exact hCard3 (0, true)
    | .shortIn ⟨0, _⟩  => exact hCard3 (1, false)
    | .shortOut ⟨0, _⟩ => exact hCard3 (1, true)
    | .shortIn ⟨1, _⟩  => exact hCard3 (2, false)
    | .shortOut ⟨1, _⟩ => exact hCard3 (2, true)
  · intro A hA
    unfold OneLongSeparateTheta.toPremSet at hA
    rcases Finset.mem_union.mp hA with h123 | hSnk
    · rcases Finset.mem_union.mp h123 with h12 | hSrc
      · rcases Finset.mem_union.mp h12 with hIv | hFixS
        · rcases Finset.mem_image.mp hIv with ⟨⟨a, b'⟩, hab, rfl⟩
          dsimp only at *
          have hlt := P.intervals_lt (a, b') hab
          have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
          have hb3 : b' = 0 ∨ b' = 1 ∨ b' = 2 := by fin_cases b' <;> simp
          rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;> try (simp at hlt; done)
          · -- `(0, 1)`: `A = δ` in both worlds!
            funext bd; rw [evalSubTNK_long0, evalSubTNK_long0]; rfl
          · -- `(0, 2)`: `∑ x1, δ x0 x1 * arm0 x1 x2 = arm0 x0 x2`, equal via `0 ∈ contractLong0Fix P`!
            change evalSubTNK (oneLongThetaInc 2 2) (mkLift S₀) longPairScope
                (boundaryLegs (oneLongThetaInc 2 2) longPairScope) =
              evalSubTNK (oneLongThetaInc 2 2) (mkLift S₁) longPairScope
                (boundaryLegs (oneLongThetaInc 2 2) longPairScope)
            funext bd; rw [evalSubTNK_longPairScope, evalSubTNK_longPairScope]
            simp only [mkLift, t322A_mkT322, t322B_mkT322, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
            have hP0 := hPrem3 {mArmSite 0} (by
              simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
              exact Or.inr ⟨0, by unfold contractLong0Fix; simp [hab], rfl⟩)
            let b3 : LegAssign Dom3 (boundaryLegs (thetaMArmInc 3) {mArmSite 0}) :=
              fun ⟨l, hl⟩ => match l, hl with
                | (⟨0, _⟩, false), _ => bd ⟨.longWire 0, by rw [boundaryLegs_longPairScope]; simp⟩
                | (⟨0, _⟩, true), _ => bd ⟨.longWire 2, by rw [boundaryLegs_longPairScope]; simp⟩
                | (⟨1, _⟩, _), hl => False.elim (by rw [boundaryLegs_mArmSite] at hl; simp at hl)
                | (⟨2, _⟩, _), hl => False.elim (by rw [boundaryLegs_mArmSite] at hl; simp at hl)
            have hE := congrFun hP0 b3
            rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton] at hE
            exact hE
          · -- `(1, 2)`: `arm0`, equal via `0 ∈ contractLong0Fix P`!
            funext bd; rw [evalSubTNK_long1, evalSubTNK_long1]
            simp only [mkLift, t322B_mkT322]
            have hP0 := hPrem3 {mArmSite 0} (by
              simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
              exact Or.inr ⟨0, by unfold contractLong0Fix; simp [hab], rfl⟩)
            let b3 : LegAssign Dom3 (boundaryLegs (thetaMArmInc 3) {mArmSite 0}) :=
              fun ⟨l, hl⟩ => match l, hl with
                | (⟨0, _⟩, false), _ => bd ⟨.longWire 1, by rw [boundaryLegs_long1]; simp⟩
                | (⟨0, _⟩, true), _ => bd ⟨.longWire 2, by rw [boundaryLegs_long1]; simp⟩
                | (⟨1, _⟩, _), hl => False.elim (by rw [boundaryLegs_mArmSite] at hl; simp at hl)
                | (⟨2, _⟩, _), hl => False.elim (by rw [boundaryLegs_mArmSite] at hl; simp at hl)
            have hE := congrFun hP0 b3
            rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton] at hE
            exact hE
        · rcases Finset.mem_image.mp hFixS with ⟨a, ha, rfl⟩
          have hfa : P.fixedShort a = true := (Finset.mem_filter.mp ha).2
          have ha2 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
          rcases ha2 with rfl | rfl
          · have hP1 := hPrem3 {mArmSite 1} (by
              simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
              exact Or.inr ⟨1, by unfold contractLong0Fix; simp [hfa], rfl⟩)
            funext bd
            rw [evalSubTNK_short0 (mkLift S₀) bd (by rw [boundaryLegs_short0]),
                evalSubTNK_short0 (mkLift S₁) bd (by rw [boundaryLegs_short0])]
            simp only [mkLift, t322C_mkT322]
            let b3 : LegAssign Dom3 (boundaryLegs (thetaMArmInc 3) {mArmSite 1}) :=
              fun ⟨l, hl⟩ => match l, hl with
                | (⟨1, _⟩, false), _ => bd ⟨.shortIn 0, by rw [boundaryLegs_short0]; simp⟩
                | (⟨1, _⟩, true), _ => bd ⟨.shortOut 0, by rw [boundaryLegs_short0]; simp⟩
                | (⟨0, _⟩, _), hl => False.elim (by rw [boundaryLegs_mArmSite] at hl; simp at hl)
                | (⟨2, _⟩, _), hl => False.elim (by rw [boundaryLegs_mArmSite] at hl; simp at hl)
            have hE := congrFun hP1 b3
            rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton] at hE
            exact hE
          · have hP2 := hPrem3 {mArmSite 2} (by
              simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
              exact Or.inr ⟨2, by unfold contractLong0Fix; simp [hfa], rfl⟩)
            funext bd
            rw [evalSubTNK_short1 (mkLift S₀) bd (by rw [boundaryLegs_short1]),
                evalSubTNK_short1 (mkLift S₁) bd (by rw [boundaryLegs_short1])]
            simp only [mkLift, t322D_mkT322]
            let b3 : LegAssign Dom3 (boundaryLegs (thetaMArmInc 3) {mArmSite 2}) :=
              fun ⟨l, hl⟩ => match l, hl with
                | (⟨2, _⟩, false), _ => bd ⟨.shortIn 1, by rw [boundaryLegs_short1]; simp⟩
                | (⟨2, _⟩, true), _ => bd ⟨.shortOut 1, by rw [boundaryLegs_short1]; simp⟩
                | (⟨0, _⟩, _), hl => False.elim (by rw [boundaryLegs_mArmSite] at hl; simp at hl)
                | (⟨1, _⟩, _), hl => False.elim (by rw [boundaryLegs_mArmSite] at hl; simp at hl)
            have hE := congrFun hP2 b3
            rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton] at hE
            exact hE
      · -- Source prefix premise `(l, U) ∈ P.srcPrems`
        rcases Finset.mem_image.mp hSrc with ⟨⟨l, U⟩, hLU, rfl⟩
        set V := liftShortArm (decide (l = 2)) U
        have hPV := hPrem3 (sourceScope V) (by
          simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inl ⟨V, Finset.mem_image.mpr ⟨(l, U), hLU, rfl⟩, rfl⟩))
        funext bd
        rw [evalSubTNK_srcPrefixScope, evalSubTNK_srcPrefixScope]
        have h0V : (0 : Fin 3) ∈ V ↔ l = 2 := by rw [mem0_liftShortArm]; simp
        have h1V : (1 : Fin 3) ∈ V ↔ (0 : Fin 2) ∈ U := mem1_liftShortArm (decide (l = 2)) U
        have h2V : (2 : Fin 3) ∈ V ↔ (1 : Fin 2) ∈ U := mem2_liftShortArm (decide (l = 2)) U
        let xl := bd ⟨.longWire l, by rw [boundaryLegs_srcPrefixScope]; simp⟩
        let bc := bd ⟨srcShortLeg U 0, by rw [boundaryLegs_srcPrefixScope]; simp⟩
        let bd1 := bd ⟨srcShortLeg U 1, by rw [boundaryLegs_srcPrefixScope]; simp⟩
        let b3 : LegAssign Dom3 (boundaryLegs (thetaMArmInc 3) (sourceScope V)) :=
          fun ⟨leg, hleg⟩ => match leg, hleg with
            | (⟨0, _⟩, false), hleg =>
              have hne2 : l ≠ 2 := by
                have := (mem_boundaryLegs_sourceScope V (0, false)).mp hleg
                simp [h0V] at this; exact this
              cast (by fin_cases l <;> first | rfl | exact absurd rfl hne2) xl
            | (⟨0, _⟩, true), hleg =>
              have heq2 : l = 2 := by
                have := (mem_boundaryLegs_sourceScope V (0, true)).mp hleg
                simp [h0V] at this; exact this
              cast (by subst heq2; rfl) xl
            | (⟨1, _⟩, false), hleg =>
              have h0 : (0 : Fin 2) ∉ U := by
                have := (mem_boundaryLegs_sourceScope V (1, false)).mp hleg
                simp [h1V] at this; exact this
              cast (by simp [srcShortLeg, h0, Dom]) bc
            | (⟨1, _⟩, true), hleg =>
              have h0 : (0 : Fin 2) ∈ U := by
                have := (mem_boundaryLegs_sourceScope V (1, true)).mp hleg
                simp [h1V] at this; exact this
              cast (by simp [srcShortLeg, h0, Dom]) bc
            | (⟨2, _⟩, false), hleg =>
              have h1 : (1 : Fin 2) ∉ U := by
                have := (mem_boundaryLegs_sourceScope V (2, false)).mp hleg
                simp [h2V] at this; exact this
              cast (by simp [srcShortLeg, h1, Dom]) bd1
            | (⟨2, _⟩, true), hleg =>
              have h1 : (1 : Fin 2) ∈ U := by
                have := (mem_boundaryLegs_sourceScope V (2, true)).mp hleg
                simp [h2V] at this; exact this
              cast (by simp [srcShortLeg, h1, Dom]) bd1
        have hEvS : ∀ S : ∀ e : Fin (3 + 2), HNTensorK K Dom3 (thetaMArmInc 3 e),
            srcPrefixVal (mkLift S) l U xl bc bd1 =
              evalSubTNK (thetaMArmInc 3) S (sourceScope V) (boundaryLegs (thetaMArmInc 3) (sourceScope V)) b3 := by
          intro S
          rw [evalSubTNK_thetaMArm_sourceScope_expanded]
          unfold srcPrefixVal
          simp only [mkLift, t322Src_mkT322, t322A_mkT322, t322B_mkT322, t322C_mkT322, t322D_mkT322]
          refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun d0 _ => ?_
          have hCPart : (if h0 : (0 : Fin 2) ∈ U then thetaArm S 1 c0 (cast (by simp [srcShortLeg, h0, Dom]) bc)
              else if c0 = cast (by simp [srcShortLeg, h0]) bc then (1 : K) else 0) =
              (if h1 : (1 : Fin 3) ∈ V then thetaArm S 1 c0 (b3 ⟨(1, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1])⟩)
               else if c0 = b3 ⟨(1, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h1])⟩ then 1 else 0) := by
            by_cases h0 : (0 : Fin 2) ∈ U <;> simp [h0, h1V, b3]
          have hDPart : (if h1 : (1 : Fin 2) ∈ U then thetaArm S 2 d0 (cast (by simp [srcShortLeg, h1, Dom]) bd1)
              else if d0 = cast (by simp [srcShortLeg, h1]) bd1 then (1 : K) else 0) =
              (if h2 : (2 : Fin 3) ∈ V then thetaArm S 2 d0 (b3 ⟨(2, true), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2])⟩)
               else if d0 = b3 ⟨(2, false), (mem_boundaryLegs_sourceScope V _).mpr (by simp [h2])⟩ then 1 else 0) := by
            by_cases h1 : (1 : Fin 2) ∈ U <;> simp [h1, h2V, b3]
          rw [hCPart, hDPart]
          congr 1; congr 1; congr 1
          have hl3 : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
          rcases hl3 with rfl | rfl | rfl
          · simp [h0V, b3]
          · simp [h0V, b3]
          · simp [h0V, b3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
        rw [hEvS S₀, hEvS S₁, hPV]
    · -- Sink suffix premise `(l, U) ∈ P.snkPrems`
      rcases Finset.mem_image.mp hSnk with ⟨⟨l, U⟩, hLU, rfl⟩
      set V := liftShortArm (decide (l ≠ 2)) U
      have hPV := hPrem3 (sinkScope V) (by
        simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨V, Finset.mem_image.mpr ⟨(l, U), hLU, rfl⟩, rfl⟩))
      funext bd
      rw [evalSubTNK_snkSuffixScope, evalSubTNK_snkSuffixScope]
      have h0V : (0 : Fin 3) ∈ V ↔ l ≠ 2 := by rw [mem0_liftShortArm]; simp
      have h1V : (1 : Fin 3) ∈ V ↔ (0 : Fin 2) ∈ U := mem1_liftShortArm (decide (l ≠ 2)) U
      have h2V : (2 : Fin 3) ∈ V ↔ (1 : Fin 2) ∈ U := mem2_liftShortArm (decide (l ≠ 2)) U
      let xl := bd ⟨.longWire l, by rw [boundaryLegs_snkSuffixScope]; simp⟩
      let bc := bd ⟨snkShortLeg U 0, by rw [boundaryLegs_snkSuffixScope]; simp⟩
      let bd1 := bd ⟨snkShortLeg U 1, by rw [boundaryLegs_snkSuffixScope]; simp⟩
      let b3 : LegAssign Dom3 (boundaryLegs (thetaMArmInc 3) (sinkScope V)) :=
        fun ⟨leg, hleg⟩ => match leg, hleg with
          | (⟨0, _⟩, false), hleg =>
            have hne2 : l ≠ 2 := by
              have := (mem_boundaryLegs_sinkScope V (0, false)).mp hleg
              simp [h0V] at this; exact this
            cast (by fin_cases l <;> first | rfl | exact absurd rfl hne2) xl
          | (⟨0, _⟩, true), hleg =>
            have heq2 : l = 2 := by
              have := (mem_boundaryLegs_sinkScope V (0, true)).mp hleg
              simp [h0V] at this; exact this
            cast (by subst heq2; rfl) xl
          | (⟨1, _⟩, false), hleg =>
            have h0 : (0 : Fin 2) ∈ U := by
              have := (mem_boundaryLegs_sinkScope V (1, false)).mp hleg
              simp [h1V] at this; exact this
            cast (by simp [snkShortLeg, h0, Dom]) bc
          | (⟨1, _⟩, true), hleg =>
            have h0 : (0 : Fin 2) ∉ U := by
              have := (mem_boundaryLegs_sinkScope V (1, true)).mp hleg
              simp [h1V] at this; exact this
            cast (by simp [snkShortLeg, h0, Dom]) bc
          | (⟨2, _⟩, false), hleg =>
            have h1 : (1 : Fin 2) ∈ U := by
              have := (mem_boundaryLegs_sinkScope V (2, false)).mp hleg
              simp [h2V] at this; exact this
            cast (by simp [snkShortLeg, h1, Dom]) bd1
          | (⟨2, _⟩, true), hleg =>
            have h1 : (1 : Fin 2) ∉ U := by
              have := (mem_boundaryLegs_sinkScope V (2, true)).mp hleg
              simp [h2V] at this; exact this
            cast (by simp [snkShortLeg, h1, Dom]) bd1
      have hEvS : ∀ S : ∀ e : Fin (3 + 2), HNTensorK K Dom3 (thetaMArmInc 3 e),
          snkSuffixVal (mkLift S) l U xl bc bd1 =
            evalSubTNK (thetaMArmInc 3) S (sinkScope V) (boundaryLegs (thetaMArmInc 3) (sinkScope V)) b3 := by
        intro S
        rw [evalSubTNK_thetaMArm_sinkScope_expanded]
        unfold snkSuffixVal
        simp only [mkLift, t322Snk_mkT322, t322A_mkT322, t322B_mkT322, t322C_mkT322, t322D_mkT322]
        refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun d1 _ => ?_
        have hCPart : (if h0 : (0 : Fin 2) ∈ U then thetaArm S 1 (cast (by simp [snkShortLeg, h0, Dom]) bc) c1
            else if c1 = cast (by simp [snkShortLeg, h0]) bc then (1 : K) else 0) =
            (if h1 : (1 : Fin 3) ∈ V then thetaArm S 1 (b3 ⟨(1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1])⟩) c1
             else if c1 = b3 ⟨(1, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h1])⟩ then 1 else 0) := by
          by_cases h0 : (0 : Fin 2) ∈ U <;> simp [h0, h1V, b3]
        have hDPart : (if h1 : (1 : Fin 2) ∈ U then thetaArm S 2 (cast (by simp [snkShortLeg, h1, Dom]) bd1) d1
            else if d1 = cast (by simp [snkShortLeg, h1]) bd1 then (1 : K) else 0) =
            (if h2 : (2 : Fin 3) ∈ V then thetaArm S 2 (b3 ⟨(2, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2])⟩) d1
             else if d1 = b3 ⟨(2, true), (mem_boundaryLegs_sinkScope V _).mpr (by simp [h2])⟩ then 1 else 0) := by
          by_cases h1 : (1 : Fin 2) ∈ U <;> simp [h1, h2V, b3]
        rw [hCPart, hDPart]
        congr 1; congr 1; congr 1
        have hl3 : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
        rcases hl3 with rfl | rfl | rfl
        · simp [h0V, b3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
        · simp [h0V, b3]
        · simp [h0V, b3]
      rw [hEvS S₀, hEvS S₁, hPV]
  · -- Full contraction preserved by `mkLift`!
    rw [hnTensorK_empty_ne_iff] at hSep3 ⊢
    have hFullLift : ∀ S : ∀ e : Fin (3 + 2), HNTensorK K Dom3 (thetaMArmInc 3 e),
        evalFullTNK (oneLongThetaInc 2 2) (mkLift S) ∅ emptyLegAssign =
          evalFullTNK (thetaMArmInc 3) S ∅ emptyLegAssign := by
      intro S; rw [evalFullTNK_theta322, evalFullTNK_thetaMArm]
      simp only [mkLift, t322Src_mkT322, t322Snk_mkT322, t322A_mkT322, t322B_mkT322,
        t322C_mkT322, t322D_mkT322, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      let eX : (Dom3 (0, false) × Dom3 (1, false) × Dom3 (2, false)) ≃ (∀ i : Fin 3, Dom3 (i, false)) :=
        { toFun := fun ⟨x0, c0, d0⟩ i => match i with | ⟨0, _⟩ => x0 | ⟨1, _⟩ => c0 | ⟨2, _⟩ => d0
          invFun := fun x => (x 0, x 1, x 2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun x => by funext i; fin_cases i <;> rfl }
      let eY : (Dom3 (0, true) × Dom3 (1, true) × Dom3 (2, true)) ≃ (∀ i : Fin 3, Dom3 (i, true)) :=
        { toFun := fun ⟨x2, c1, d1⟩ i => match i with | ⟨0, _⟩ => x2 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => d1
          invFun := fun y => (y 0, y 1, y 2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun y => by funext i; fin_cases i <;> rfl }
      rw [← Equiv.sum_comp eX]; simp_rw [← Equiv.sum_comp eY]
      simp only [Fintype.sum_prod_type, Fin.prod_univ_three, eX, eY, Equiv.coe_fn_mk]
      let ePerm : (Dom3 (0, false) × Dom3 (0, true) × Dom3 (1, false) × Dom3 (1, true) ×
          Dom3 (2, false) × Dom3 (2, true)) ≃
          (Dom3 (0, false) × Dom3 (1, false) × Dom3 (2, false) ×
          Dom3 (0, true) × Dom3 (1, true) × Dom3 (2, true)) :=
        { toFun := fun ⟨x0, x2, c0, c1, d0, d1⟩ => (x0, c0, d0, x2, c1, d1)
          invFun := fun ⟨x0, c0, d0, x2, c1, d1⟩ => (x0, x2, c0, c1, d0, d1)
          left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
      have hRe := Equiv.sum_comp ePerm (fun p =>
        thetaSrc S (fun i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2.1) *
        thetaSnk S (fun i => match i with | ⟨0, _⟩ => p.2.2.2.1 | ⟨1, _⟩ => p.2.2.2.2.1 | ⟨2, _⟩ => p.2.2.2.2.2) *
        (thetaArm S 0 p.1 p.2.2.2.1 * thetaArm S 1 p.2.1 p.2.2.2.2.1 * thetaArm S 2 p.2.2.1 p.2.2.2.2.2))
      simp only [Fintype.sum_prod_type, ePerm, Equiv.coe_fn_mk] at hRe
      rw [← hRe]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hFullLift S₀, hFullLift S₁]; exact hSep3

/-- **Observed Serial Site Contraction (`contractLong0_reduces`):**
Over ANY field `K`, whenever `{long 0}` (`(0, 1) ∈ P.intervals`) is observed on `oneLongThetaInc 2 2`,
entailment failure transfers down to `thetaMArmInc 3` via rank factorization `A = ι ∘ π`
(`linearMap_rankFactor`, arbitrary singular/rectangular `A`!), and any `thetaMArmInc 3` twin of
width `≤ d` lifts back to `oneLongThetaInc 2 2` at the EXACT same width `≤ d` via `A = I`! -/
theorem contractLong0_reduces {K : Type} [Field K] (P : OneLongSeparateTheta 2 2)
    (hObs0 : ((0 : Fin 3), (1 : Fin 3)) ∈ P.intervals) :
    (¬ HyperTNEntailsK K (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) P.toPremSet) →
      ¬ HyperTNEntailsK K (thetaMArmInc 3)
        (exactPremSet (thetaMArmInc 3) (sepHubPremM (contractLong0Src P) (contractLong0Snk P) (contractLong0Fix P)))) ∧
    (∀ d : ℕ, TwinLE K (thetaMArmInc 3)
        (sepHubPremM (contractLong0Src P) (contractLong0Snk P) (contractLong0Fix P)) d →
      TwinLE K (oneLongThetaInc 2 2) P.toPremSet d) :=
  ⟨contractLong0_downward P hObs0, contractLong0_upward P⟩

/-! ### 5b. Source-Sink Reversal on `OneLongSeparateTheta 2 2` & No-Singleton Mask Encoding -/

/-- Reverse `P : OneLongSeparateTheta 2 2` along `revSite` (`src ↔ snk`, `long 0 ↔ long 1`). -/
def revP (P : OneLongSeparateTheta 2 2) : OneLongSeparateTheta 2 2 where
  intervals := P.intervals.image fun p => (⟨2 - p.2.val, by omega⟩, ⟨2 - p.1.val, by omega⟩)
  intervals_lt := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have := P.intervals_lt p hp; have := p.2.isLt; dsimp only; omega
  fixedShort := P.fixedShort
  srcPrems := P.snkPrems.image fun p => (⟨2 - p.1.val, by omega⟩, p.2)
  snkPrems := P.srcPrems.image fun p => (⟨2 - p.1.val, by omega⟩, p.2)

private lemma revP_toPremSet (P : OneLongSeparateTheta 2 2) :
    (revP P).toPremSet = P.toPremSet.image (fun A => A.map revSite.toEmbedding) := by
  have hMapIv : ∀ a b : Fin 3, a.val < b.val →
      (longIntervalScope (m := 2) (r := 2) a b).map revSite.toEmbedding =
        longIntervalScope ⟨2 - b.val, by omega⟩ ⟨2 - a.val, by omega⟩ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | (simp at hab; done) | decide
  have hMapSrc : ∀ (l : Fin 3) (U : Finset (Fin 2)),
      (srcPrefixScope l U).map revSite.toEmbedding = snkSuffixScope ⟨2 - l.val, by omega⟩ U := by
    intro l U; revert l U; decide
  have hMapSnk : ∀ (l : Fin 3) (U : Finset (Fin 2)),
      (snkSuffixScope l U).map revSite.toEmbedding = srcPrefixScope ⟨2 - l.val, by omega⟩ U := by
    intro l U; revert l U; decide
  have hMapSh : ∀ a : Fin 2, ({.short a} : Finset (OneLongSite 2 2)).map revSite.toEmbedding = {.short a} := by
    intro a; fin_cases a <;> decide
  ext A
  simp only [OneLongSeparateTheta.toPremSet, revP, Finset.image_union, Finset.mem_union, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (((⟨q, ⟨p, hp, rfl⟩, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨q, ⟨p, hp, rfl⟩, rfl⟩) | ⟨q, ⟨p, hp, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨_, ⟨p, hp, rfl⟩, hMapIv p.1 p.2 (P.intervals_lt p hp)⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩, hMapSh a⟩))
    · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, hMapSnk p.1 p.2⟩
    · exact Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, hMapSrc p.1 p.2⟩)
  · rintro (((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨_, ⟨p, hp, rfl⟩, (hMapIv p.1 p.2 (P.intervals_lt p hp)).symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, (hMapSh a).symm⟩))
    · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, (hMapSrc p.1 p.2).symm⟩
    · exact Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, (hMapSnk p.1 p.2).symm⟩)

private lemma revP_entails_iff {K : Type} [Field K] (P : OneLongSeparateTheta 2 2) :
    HyperTNEntailsK K (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) (revP P).toPremSet) ↔
      HyperTNEntailsK K (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) P.toPremSet) := by
  rw [revP_toPremSet]; exact (hyperTNEntailsK_equiv revSite revLeg rev_inc P.toPremSet).symm

private lemma revP_twinLE_iff {K : Type} [Field K] (P : OneLongSeparateTheta 2 2) (d : ℕ) :
    TwinLE K (oneLongThetaInc 2 2) (revP P).toPremSet d ↔
      TwinLE K (oneLongThetaInc 2 2) P.toPremSet d := by
  rw [revP_toPremSet]; exact (twinLE_equiv revSite revLeg rev_inc P.toPremSet d).symm

/-- Encode `srcPrems` / `snkPrems` of `OneLongSeparateTheta 2 2` into 12-bit integers `< 4096`. -/
def encodeSrcMenu (S : Finset (Fin 3 × Finset (Fin 2))) : Nat :=
  (List.range 12).foldl (fun acc j =>
    if decide ((⟨min (j / 4) 2, by omega⟩, shortFinset (j % 4)) ∈ S) then acc ||| (1 <<< j) else acc) 0

def encodeSnkMenu (T : Finset (Fin 3 × Finset (Fin 2))) : Nat :=
  (List.range 12).foldl (fun acc j =>
    if decide ((⟨2 - min (j / 4) 2, by omega⟩, shortFinset (j % 4)) ∈ T) then acc ||| (1 <<< j) else acc) 0

private lemma testBit_one_shl (k j : Nat) : (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hle : k ≤ j
    · simp [hle, hkj, testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (i := j - k) (by norm_num) (by omega)]
    · simp [hle, hkj]

private lemma foldl_mask12_lt (p : Nat → Bool) :
    (List.range 12).foldl (fun acc j => if p j then acc ||| (1 <<< j) else acc) 0 < 4096 := by
  have hAux : ∀ (l : List Nat) (acc : Nat), (∀ x ∈ l, x < 12) → acc < 2 ^ 12 →
      l.foldl (fun a j => if p j then a ||| (1 <<< j) else a) acc < 2 ^ 12 := by
    intro l; induction l with
    | nil => intro acc _ h; exact h
    | cons x xs ih =>
      intro acc hlt hacc; simp only [List.foldl_cons]
      apply ih _ (fun y hy => hlt y (List.mem_cons_of_mem x hy))
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte]
        have hsh : 1 <<< x < 2 ^ 12 := by
          rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (hlt x (List.mem_cons_self ..))
        exact Nat.or_lt_two_pow (n := 12) hacc hsh
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]; exact hacc
  exact hAux (List.range 12) 0 (fun x hx => List.mem_range.mp hx) (by norm_num)

private lemma testBit_foldl_mask12 (p : Nat → Bool) (k : Nat) :
    ((List.range 12).foldl (fun acc j => if p j then acc ||| (1 <<< j) else acc) 0).testBit k =
      (decide (k < 12) && p k) := by
  have hAux : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun a j => if p j then a ||| (1 <<< j) else a) acc).testBit k =
        (acc.testBit k || (k ∈ l && p k)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte, Nat.testBit_or, testBit_one_shl]
        by_cases hkx : k = x
        · subst hkx; simp [hp]
        · have hxk : x ≠ k := fun h => hkx h.symm; simp [hkx, hxk]
      · have hpF : p x = false := Bool.eq_false_iff.mpr hp
        simp only [hpF, Bool.false_eq_true, ↓reduceIte]
        by_cases hkx : k = x
        · subst hkx; simp [hpF]
        · simp [hkx]
  simpa [List.mem_range] using hAux (List.range 12) 0

private lemma testBit_encodeSrcMenu (S : Finset (Fin 3 × Finset (Fin 2))) (k : Nat) :
    (encodeSrcMenu S).testBit k =
      (decide (k < 12) && decide ((⟨min (k / 4) 2, by omega⟩, shortFinset (k % 4)) ∈ S)) :=
  testBit_foldl_mask12 _ k

private lemma testBit_encodeSnkMenu (T : Finset (Fin 3 × Finset (Fin 2))) (k : Nat) :
    (encodeSnkMenu T).testBit k =
      (decide (k < 12) && decide ((⟨2 - min (k / 4) 2, by omega⟩, shortFinset (k % 4)) ∈ T)) :=
  testBit_foldl_mask12 _ k

private lemma noSingleton_toPremSet_eq (P : OneLongSeparateTheta 2 2)
    (hS0 : P.fixedShort 0 = false) (hS1 : P.fixedShort 1 = false)
    (h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ P.intervals)
    (h12 : ((1 : Fin 3), (2 : Fin 3)) ∉ P.intervals) :
    P.toPremSet =
      theta322Prem (decide (((0 : Fin 3), (2 : Fin 3)) ∈ P.intervals))
        (encodeSrcMenu P.srcPrems) (encodeSnkMenu P.snkPrems) := by
  have hShEmpty : Finset.univ.filter (fun a : Fin 2 => P.fixedShort a = true) = ∅ := by
    ext a; fin_cases a <;> simp [hS0, hS1]
  have hIvEq : P.intervals = if ((0 : Fin 3), (2 : Fin 3)) ∈ P.intervals then {(0, 2)} else ∅ := by
    ext ⟨a, b⟩; by_cases h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ P.intervals
    · simp only [h02, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hab; have hlt := P.intervals_lt (a, b) hab
        fin_cases a <;> fin_cases b <;> first | exact ⟨rfl, rfl⟩ | (simp at hlt; done) | exact absurd hab h01 | exact absurd hab h12
      · rintro ⟨rfl, rfl⟩; exact h02
    · simp only [h02, ↓reduceIte, Finset.notMem_empty, iff_false]
      intro hab; have hlt := P.intervals_lt (a, b) hab
      fin_cases a <;> fin_cases b <;> first | (simp at hlt; done) | exact absurd hab h01 | exact absurd hab h12 | exact absurd hab h02
  ext A
  simp only [OneLongSeparateTheta.toPremSet, hShEmpty, Finset.image_empty, Finset.union_empty,
    theta322Prem, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    testBit_encodeSrcMenu, testBit_encodeSnkMenu, Bool.and_eq_true, decide_eq_true_eq]
  have hIvMem : (∃ x ∈ P.intervals, longIntervalScope x.1 x.2 = A) ↔
      A ∈ (if ((0 : Fin 3), (2 : Fin 3)) ∈ P.intervals then ({longPairScope} : Finset _) else ∅) := by
    rw [hIvEq]; by_cases h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ P.intervals
    · simp [h02, longPairScope, eq_comm]
    · simp [h02]
  have hSrcMem : (∃ x ∈ P.srcPrems, srcPrefixScope x.1 x.2 = A) ↔
      ∃ j, (j < 12 ∧ j < 12 ∧ (⟨min (j / 4) 2, by omega⟩, shortFinset (j % 4)) ∈ P.srcPrems) ∧ srcMaskScope j = A := by
    constructor
    · rintro ⟨⟨l, U⟩, hLU, rfl⟩
      let j := 4 * l.val + shortMask U
      have hm := shortMask_lt U
      have hj : j < 12 := by omega
      have hdiv : j / 4 = l.val := by omega
      have hmod : j % 4 = shortMask U := by omega
      refine ⟨j, ⟨hj, hj, ?_⟩, ?_⟩
      · have hEqL : (⟨min (j / 4) 2, by omega⟩ : Fin 3) = l := Fin.ext (by dsimp; omega)
        rw [hEqL, hmod, shortFinset_shortMask]; exact hLU
      · unfold srcMaskScope; have hEqL : (⟨min (j / 4) 2, by omega⟩ : Fin 3) = l := Fin.ext (by dsimp; omega)
        rw [hEqL, hmod, shortFinset_shortMask]
    · rintro ⟨j, ⟨_, _, hJ⟩, rfl⟩; exact ⟨_, hJ, rfl⟩
  have hSnkMem : (∃ x ∈ P.snkPrems, snkSuffixScope x.1 x.2 = A) ↔
      ∃ j, (j < 12 ∧ j < 12 ∧ (⟨2 - min (j / 4) 2, by omega⟩, shortFinset (j % 4)) ∈ P.snkPrems) ∧ snkMaskScope j = A := by
    constructor
    · rintro ⟨⟨l, U⟩, hLU, rfl⟩
      let j := 4 * (2 - l.val) + shortMask U
      have hm := shortMask_lt U
      have hj : j < 12 := by omega
      have hdiv : j / 4 = 2 - l.val := by omega
      have hmod : j % 4 = shortMask U := by omega
      refine ⟨j, ⟨hj, hj, ?_⟩, ?_⟩
      · have hEqL : (⟨2 - min (j / 4) 2, by omega⟩ : Fin 3) = l := Fin.ext (by dsimp; omega)
        rw [hEqL, hmod, shortFinset_shortMask]; exact hLU
      · unfold snkMaskScope; have hEqL : (⟨2 - min (j / 4) 2, by omega⟩ : Fin 3) = l := Fin.ext (by dsimp; omega)
        rw [hEqL, hmod, shortFinset_shortMask]
    · rintro ⟨j, ⟨_, _, hJ⟩, rfl⟩; exact ⟨_, hJ, rfl⟩
  rw [hIvMem, hSrcMem, hSnkMem]
  constructor
  · rintro ((h1 | h2) | h3)
    · exact Or.inr h1
    · exact Or.inl (Or.inl h2)
    · exact Or.inl (Or.inr h3)
  · rintro ((h2 | h3) | h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
    · exact Or.inl (Or.inl h1)

/-! ### 5c. Headline Sharp Uniform Cutoff `2` Theorems -/

/-- Polymorphic dispatcher reducing ALL `P : OneLongSeparateTheta 2 2` (with arbitrary optional
interior singleton and `BA` observations!) to the no-singleton `2^24` classification + `#143`
short-singleton cutoff `1` + `#137` `Θ(2,2,2)` cutoff `≤ 2`. -/
private theorem theta322_unanchored_cutoff_two_of_noSingleton {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (h3Cut : ∀ (S T : Finset (Finset (Fin 3))) (M : Finset (Fin 3)),
      ¬ HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M)) →
        TwinLE K theta222Inc (sepHubPrem S T M) 2)
    (hNoSing : ∀ (eq : Bool) (f g : Nat), f < 4096 → g < 4096 →
      ¬ HyperTNEntailsK K (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) (theta322Prem eq f g)) →
        TwinLE K (oneLongThetaInc 2 2) (theta322Prem eq f g) 2)
    (P : OneLongSeparateTheta 2 2) :
    ¬ HyperTNEntailsK K (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) P.toPremSet) ↔
      TwinLE K (oneLongThetaInc 2 2) P.toPremSet 2 := by
  refine ⟨fun hNot => ?_, TwinLE.not_hyperTNEntailsK⟩
  by_cases hSh : P.fixedShort 0 = true ∨ P.fixedShort 1 = true
  · exact TwinLE.mono (by omega) ((oneLong_observedShort_cutoff_one K h2 P hSh).mp hNot)
  · push Not at hSh
    have hS0 : P.fixedShort 0 = false := Bool.eq_false_iff.mpr hSh.1
    have hS1 : P.fixedShort 1 = false := Bool.eq_false_iff.mpr hSh.2
    by_cases h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ P.intervals
    · have hRed := contractLong0_reduces (K := K) P h01
      have hNot3 := hRed.1 hNot
      rw [thetaMArm3_equiv_theta222_entails] at hNot3
      have hTw222 := h3Cut _ _ _ hNot3
      rw [← thetaMArm3_equiv_theta222_twinLE] at hTw222
      exact hRed.2 2 hTw222
    · by_cases h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ P.intervals
      · have h01Rev : ((0 : Fin 3), (1 : Fin 3)) ∈ (revP P).intervals := by
          unfold revP; exact Finset.mem_image.mpr ⟨(1, 2), h12, by decide⟩
        have hNotRev : ¬ HyperTNEntailsK K (oneLongThetaInc 2 2)
            (exactPremSet (oneLongThetaInc 2 2) (revP P).toPremSet) :=
          fun h => hNot ((revP_entails_iff P).mp h)
        have hRed := contractLong0_reduces (K := K) (revP P) h01Rev
        have hNot3 := hRed.1 hNotRev
        rw [thetaMArm3_equiv_theta222_entails] at hNot3
        have hTw222 := h3Cut _ _ _ hNot3
        rw [← thetaMArm3_equiv_theta222_twinLE] at hTw222
        exact (revP_twinLE_iff P 2).mp (hRed.2 2 hTw222)
      · have hEq := noSingleton_toPremSet_eq P hS0 hS1 h01 h12
        rw [hEq] at hNot ⊢
        exact hNoSing _ _ _ (foldl_mask12_lt _) (foldl_mask12_lt _) hNot

/-- **HEADLINE THEOREM (`theta322_unanchored_cutoff_two_real`):**
Over `ℝ`, EVERY unanchored separate-hub premise family `P : OneLongSeparateTheta 2 2` on `Θ(3,2,2)`
(with arbitrary subsets of the 12 source stars, 12 sink stars, long composite `BA`, long singletons
`A, B`, and short singletons `C, D`, allowing arbitrary singular & rectangular maps on ALL wires!)
satisfies uniform separator width cutoff `2`! -/
theorem theta322_unanchored_cutoff_two_real (P : OneLongSeparateTheta 2 2) :
    ¬ HyperTNEntailsK ℝ (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) P.toPremSet) ↔
      TwinLE ℝ (oneLongThetaInc 2 2) P.toPremSet 2 :=
  theta322_unanchored_cutoff_two_of_noSingleton (K := ℝ) (by norm_num)
    (fun S T M h => (theta222_separateHub_cutoff_real S T M).mp h)
    (fun eq f g hf hg h => (theta322_noSingleton_cutoff_two_real eq f g hf hg).mp h) P

/-- **HEADLINE THEOREM (`theta322_unanchored_cutoff_two_complex`):**
Over `ℂ`, EVERY unanchored separate-hub premise family `P : OneLongSeparateTheta 2 2` on `Θ(3,2,2)`
(with arbitrary subsets of all 29 connected separate-hub scopes and arbitrary singular & rectangular
maps on ALL wires!) satisfies uniform separator width cutoff `2`! -/
theorem theta322_unanchored_cutoff_two_complex (P : OneLongSeparateTheta 2 2) :
    ¬ HyperTNEntailsK ℂ (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) P.toPremSet) ↔
      TwinLE ℂ (oneLongThetaInc 2 2) P.toPremSet 2 :=
  theta322_unanchored_cutoff_two_of_noSingleton (K := ℂ) (by norm_num)
    (fun S T M h => TwinLE.mono (by omega) ((theta222_separateHub_cutoff_complex S T M).mp h))
    (fun eq f g hf hg h => (theta322_noSingleton_cutoff_two_complex eq f g hf hg).mp h) P

/-- **HEADLINE THEOREM (`theta322_unanchored_sharp_two`):**
The least uniform separate-hub separator cutoff on `Θ(3,2,2)` is **EXACTLY `2`** over BOTH `ℝ`
and `ℂ`:
1. Every failing `P : OneLongSeparateTheta 2 2` admits a separating twin of width `≤ 2` over `ℝ`
   and over `ℂ`; and
2. The residual family `(f = 1, g = 713)` (which observes BOTH hubs as singletons!) forces
   full-contraction equality at width `1` over EVERY field `K`, yet admits an explicit integer
   width-`2` separating twin (exact targets `4 ≠ 2`) over `ℚ`, `ℝ`, and `ℂ`! -/
theorem theta322_unanchored_sharp_two :
    (∀ P : OneLongSeparateTheta 2 2,
      ¬ HyperTNEntailsK ℝ (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) P.toPremSet) ↔
        TwinLE ℝ (oneLongThetaInc 2 2) P.toPremSet 2) ∧
    (∀ P : OneLongSeparateTheta 2 2,
      ¬ HyperTNEntailsK ℂ (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) P.toPremSet) ↔
        TwinLE ℂ (oneLongThetaInc 2 2) P.toPremSet 2) ∧
    (∀ (K : Type) [Field K], ¬ TwinLE K (oneLongThetaInc 2 2) (theta322Prem false 1 713) 1) ∧
    TwinLE ℚ (oneLongThetaInc 2 2) (theta322Prem false 1 713) 2 ∧
    TwinLE ℝ (oneLongThetaInc 2 2) (theta322Prem false 1 713) 2 ∧
    TwinLE ℂ (oneLongThetaInc 2 2) (theta322Prem false 1 713) 2 :=
  ⟨theta322_unanchored_cutoff_two_real,
   theta322_unanchored_cutoff_two_complex,
   theta322_residual_1_713_sharp.1,
   theta322_residual_1_713_sharp.2 ℚ (by norm_num),
   theta322_residual_1_713_sharp.2 ℝ (by norm_num),
   theta322_residual_1_713_sharp.2 ℂ (by norm_num)⟩

end ObservedSingletonsAndHeadlines

end Theta322UnanchoredCutoff
end R18
end Causality

