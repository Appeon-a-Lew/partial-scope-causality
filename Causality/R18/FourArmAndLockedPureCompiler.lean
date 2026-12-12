import Causality.R17.FourArmBorderCert
import Causality.R17.MixedThetaAndSwallowableWedge
import Causality.TCPureTheta222AndIntegralNoGo

/-!
# Module 148 (Subfile 1 of Round 18a) — Universal Pure Fixed-Leg `GenInvTNEq` Compilers for
# All `2^32` Separate-Hub Four-Arm Families (+ Midpoints), Locked-Hub `Θ(2,2,2)`,
# and the 6-Premise Unanchored Non-Rectangular `C₃ ∨ C₄` Hub-Cut Witness

Formalizes Round 18a (`18a-syntax-four-arm.md`, `18a-locked-compile.py`, and the 6-premise
unanchored `C₃ ∨ C₄` pure `GenInvTNEq` section of `18b-wedge-unanchored.md`) with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis` imports:

1. **Part 1 — Universal Pure Fixed-Leg `GenInvTNEq` Compiler for All `2^32` Separate-Hub
   Four-Arm Families (+ Arbitrary Observed Midpoints `O`):**
   - Compiles the abstract `'F'` flip-path (`checkFlipPath`) and `'P'` 3-letter alternating
     word-path (`checkWordPath`) validators directly into pure fixed-leg `GenInvTNEq` with
     arbitrary observed midpoint singletons `O` (`checkFlipPath_genInvTNEq_obs`,
     `checkWordPath_genInvTNEq_obs`).
   - Reuses Module `#146`'s 840 positive border certs, 51 negative border certs, and 31-chunk
     orbit-splitting coverage stream to establish `fourArm_all_hasPosPath_or_neg` across all
     `2^32 = 4,294,967,296` mask pairs.
   - Combines `S₄ × ℤ₂` isomorphism transport (`fourArm_orbit_genInvTNEq`) and the diagonal-slice
     midpoint padding projection (`fourArm_padObs_entailsK`) to prove:
     `fourArm_noMid_entails_iff_genInvTNEq`, `fourArm_separate_entails_iff_genInvTNEq`,
     `fourArm_separate_entails_iff_genInvTNEq_complex`, `fourArm_separate_entails_allChar`,
     and the owned-district ADMG lift `owned_eqOnly_of_fourArmSeparate`.
2. **Part 2 — Locked-Hub Mixed-Only & Anchored-Source `Θ(2,2,2)` Pure `GenInvTNEq` Compiler:**
   - Compiles every `lockedStep` reachability path on `expandByObs O M` directly into pure
     fixed-leg `GenInvTNEq` via `genInvTNEq_switch_step` (`lockedHubTheta222_entails_iff_genInvTNEq`,
     `lockedHubTheta222_entails_real_complex_iff_genInvTNEq`,
     `anchoredSourceTheta222_entails_iff_genInvTNEq`, `lockedHubTheta222_physical_counts`,
     `owned_eqOnly_of_lockedHubTheta222`).
3. **Part 3 — 6-Premise Unanchored Non-Rectangular `C₃ ∨ C₄` Hub-Tensor Duplication:**
   - Compiles the 12-step hub-cut proof for `{hxu, hxywv, hyu, hywv, huv, huw}` into pure
     fixed-leg `GenInvTNEq` via one inner inverse `J` of `huw` (`unanchoredC3C4_genInvTNEq`,
     `unanchoredC3C4_entailsK_allChar`, `owned_eqOnly_of_unanchoredC3C4`).
   - Proves single-copy monochrome switch disconnection (`unanchoredC3C4_not_singleCopy_reachable`,
     17-state closed orbit) and inclusion-minimality via 6 exact power-of-2 scalar deletion twins
     (`unanchoredC3C4_dropAny_scalar_twin`, `unanchoredC3C4_dropAny_not_entails`).
-/

set_option autoImplicit false

namespace Causality
namespace R18
namespace FourArmAndLockedPureCompiler

open scoped BigOperators
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCSyntacticGraphSeparation
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCTheta222AndFigure8ClosedLobes hiding theta122Inc
open Causality.TCMultiPortNoGoAndTheta122 hiding theta122Inc
open Causality.TCSharpDimJumpAndFieldSqrtNegOne
open Causality.TCPureSyntaxAndCharPCycles
open Causality.TCAllCyclesPureSyntaxAndGuardRealization
open Causality.TCSeparateTheta222AndMixedWedge
open Causality.TCFourArmCutoffAndTheta322Ranks
open Causality.TCPureTheta222AndIntegralNoGo
open Causality.R17.FourArmWordsAndWitnesses
open Causality.R17.FourArmBorderData
open Causality.R17.FourArmBorderCert
open Causality.R17.MixedThetaAndSwallowableWedge

/-! ==========================================================================
## Section 0 — Shared `GenInvTNEq` Combinators & Sub-Network Split/Switch Engine
========================================================================== -/

section SharedCombinators

variable {E L : Type} [DecidableEq E] [DecidableEq L]

private lemma mul_cast_both {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S₁ S₁' S₂ S₂' : Finset L} (h₁ : S₁ = S₁') (h₂ : S₂ = S₂')
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.mul (.cast h₁ a) (.cast h₂ b))
      (.cast (by rw [h₁, h₂]) (.mul a b)) :=
  ((GenInvTNEq.mul_cast_left h₁ a (.cast h₂ b)).trans
    (.cast_congr _ (.mul_cast_right h₂ a b))).trans (.cast_cast _ _ _)

private lemma sumOut_cast_congr {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S S' W T : Finset L} (hS : S = S') (hT : S' \ W = T)
    {a : TNExpr inc S'} {b : TNExpr inc S} (heq : GenInvTNEq inc Prem a (.cast hS b)) :
    GenInvTNEq inc Prem (.cast hT (.sumOut W a)) (.cast (by rw [hS, hT]) (.sumOut W b)) :=
  ((GenInvTNEq.cast_congr hT (.sumOut_congr W heq)).trans
    (.cast_congr hT (.sumOut_cast hS W b))).trans (.cast_cast _ _ _)

private lemma mul_sumOut_left {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S₁ S₂ : Finset L} (W : Finset L) (hdisj : Disjoint S₁ W)
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.mul a (.sumOut W b))
      (.cast (by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨by rintro ⟨h1 | h2, hW⟩; exact Or.inl h1; exact Or.inr ⟨h2, hW⟩,
               by rintro (h1 | ⟨h2, hW⟩); exact ⟨Or.inl h1, Finset.disjoint_left.mp hdisj h1⟩; exact ⟨Or.inr h2, hW⟩⟩)
        (.sumOut W (.mul a b))) :=
  GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_mul_pull_left W hdisj a b).symm

private lemma mul_sumOut_right {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S₁ S₂ : Finset L} (W : Finset L) (hdisj : Disjoint S₂ W)
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.mul (.sumOut W a) b)
      (.cast (by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨by rintro ⟨h1 | h2, hW⟩; exact Or.inl ⟨h1, hW⟩; exact Or.inr h2,
               by rintro (⟨h1, hW⟩ | h2); exact ⟨Or.inl h1, hW⟩; exact ⟨Or.inr h2, Finset.disjoint_left.mp hdisj h2⟩⟩)
        (.sumOut W (.mul a b))) :=
  GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_mul_pull_right W hdisj a b).symm

/-- Mixed-color sub-network expression over `B : Finset E` with open boundary `O_B ⊆ B.biUnion inc`. -/
private noncomputable def subExprMixed (inc : E → Finset L) (B : Finset E) (O_B : Finset L)
    (hOB : O_B ⊆ B.biUnion inc) (c : E → Bool) : TNExpr inc O_B :=
  .cast (Finset.sdiff_sdiff_eq_self hOB)
    (.sumOut (B.biUnion inc \ O_B) (finsetProdExprMixed inc B c))

private lemma subExprMixed_const {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (B : Finset E) (O_B : Finset L) (hOB : O_B ⊆ B.biUnion inc) (b : Bool) :
    GenInvTNEq inc Prem (subExprMixed inc B O_B hOB (fun _ => b)) (subExpr inc B O_B hOB b) :=
  .cast_congr _ (.sumOut_congr _ (finsetProdExprMixed_const B b))

private lemma subExprMixed_congr {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (B : Finset E) (O_B : Finset L) (hOB : O_B ⊆ B.biUnion inc) {c₁ c₂ : E → Bool}
    (h : ∀ e ∈ B, c₁ e = c₂ e) :
    GenInvTNEq inc Prem (subExprMixed inc B O_B hOB c₁) (subExprMixed inc B O_B hOB c₂) :=
  .cast_congr _ (.sumOut_congr _ (finsetProdExprMixed_congr h))

private lemma subExprMixed_eq_of_eq {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {B₁ B₂ : Finset E} (hB : B₁ = B₂) (O_B : Finset L)
    (h1 : O_B ⊆ B₁.biUnion inc) (h2 : O_B ⊆ B₂.biUnion inc) (c : E → Bool) :
    GenInvTNEq inc Prem (subExprMixed inc B₁ O_B h1 c) (subExprMixed inc B₂ O_B h2 c) := by
  subst hB; exact .refl _

/-- General sub-network split: decomposes `subExprMixed inc (B₁ ∪ B₂) O` into the contraction
of `subExprMixed inc B₁ O₁` and `subExprMixed inc B₂ O₂` across `(O₁ ∪ O₂) \ O`. -/
private lemma subExprMixed_split {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {B₁ B₂ : Finset E} {O₁ O₂ O : Finset L}
    (hDisjB : Disjoint B₁ B₂)
    (hO₁ : O₁ ⊆ B₁.biUnion inc) (hO₂ : O₂ ⊆ B₂.biUnion inc)
    (hO : O ⊆ (B₁ ∪ B₂).biUnion inc)
    (hDisj1 : Disjoint (B₁.biUnion inc \ O₁) (B₂.biUnion inc))
    (hDisj2 : Disjoint (B₂.biUnion inc \ O₂) (B₁.biUnion inc))
    (hDisjO1 : Disjoint (B₁.biUnion inc \ O₁) O)
    (hDisjO2 : Disjoint (B₂.biUnion inc \ O₂) O)
    (c : E → Bool) :
    GenInvTNEq inc Prem
      (subExprMixed inc (B₁ ∪ B₂) O hO c)
      (.cast (Finset.sdiff_sdiff_eq_self (show O ⊆ O₁ ∪ O₂ by
        intro l hl
        have hlU := Finset.mem_union.mp (by simpa only [Finset.union_biUnion] using hO hl)
        rcases hlU with hl1 | hl2
        · by_contra hno
          exact Finset.disjoint_left.mp hDisjO1
            (Finset.mem_sdiff.mpr ⟨hl1, fun h => hno (Finset.mem_union_left O₂ h)⟩) hl
        · by_contra hno
          exact Finset.disjoint_left.mp hDisjO2
            (Finset.mem_sdiff.mpr ⟨hl2, fun h => hno (Finset.mem_union_right O₁ h)⟩) hl))
        (.sumOut ((O₁ ∪ O₂) \ O)
          (.mul (subExprMixed inc B₁ O₁ hO₁ c) (subExprMixed inc B₂ O₂ hO₂ c)))) := by
  let W₁ := B₁.biUnion inc \ O₁
  let W₂ := B₂.biUnion inc \ O₂
  let Wj := (O₁ ∪ O₂) \ O
  let Wtot := (B₁ ∪ B₂).biUnion inc \ O
  have hSubO : O ⊆ O₁ ∪ O₂ := by
    intro l hl
    have hlU := Finset.mem_union.mp (by simpa only [Finset.union_biUnion] using hO hl)
    rcases hlU with hl1 | hl2
    · by_contra hno
      exact Finset.disjoint_left.mp hDisjO1
        (Finset.mem_sdiff.mpr ⟨hl1, fun h => hno (Finset.mem_union_left O₂ h)⟩) hl
    · by_contra hno
      exact Finset.disjoint_left.mp hDisjO2
        (Finset.mem_sdiff.mpr ⟨hl2, fun h => hno (Finset.mem_union_right O₁ h)⟩) hl
  have hWUnion : (W₁ ∪ W₂) ∪ Wj = Wtot := by
    ext l
    simp only [W₁, W₂, Wj, Wtot, Finset.mem_union, Finset.mem_sdiff, Finset.union_biUnion]
    constructor
    · rintro ((⟨h1, hno1⟩ | ⟨h2, hno2⟩) | ⟨h12, hno⟩)
      · exact ⟨Or.inl h1, fun h => Finset.disjoint_left.mp hDisjO1 (Finset.mem_sdiff.mpr ⟨h1, hno1⟩) h⟩
      · exact ⟨Or.inr h2, fun h => Finset.disjoint_left.mp hDisjO2 (Finset.mem_sdiff.mpr ⟨h2, hno2⟩) h⟩
      · exact ⟨h12.elim (fun h => Or.inl (hO₁ h)) (fun h => Or.inr (hO₂ h)), hno⟩
    · rintro ⟨h1 | h2, hno⟩
      · by_cases hl1 : l ∈ O₁
        · exact Or.inr ⟨Or.inl hl1, hno⟩
        · exact Or.inl (Or.inl ⟨h1, hl1⟩)
      · by_cases hl2 : l ∈ O₂
        · exact Or.inr ⟨Or.inr hl2, hno⟩
        · exact Or.inl (Or.inr ⟨h2, hl2⟩)
  have hPerm : (B₁ ∪ B₂).toList.Perm (B₁.toList ++ B₂.toList) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun e => ?_
    · rw [List.nodup_append]
      exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb hEq =>
        Finset.disjoint_left.mp hDisjB (Finset.mem_toList.mp ha) (hEq ▸ Finset.mem_toList.mp hb)⟩
    · simp only [Finset.mem_toList, Finset.mem_union, List.mem_append]
  have hProd : GenInvTNEq inc Prem (finsetProdExprMixed inc (B₁ ∪ B₂) c)
      (.cast (Finset.union_biUnion (s₁ := B₁) (s₂ := B₂) (t := inc)).symm
        (.mul (finsetProdExprMixed inc B₁ c) (finsetProdExprMixed inc B₂ c))) := by
    unfold finsetProdExprMixed
    refine ((GenInvTNEq.cast_congr _ (listProdExprMixed_perm c hPerm)).trans (.cast_cast _ _ _)).trans ?_
    refine ((GenInvTNEq.cast_congr _ (listProdExprMixed_append c B₁.toList B₂.toList)).trans (.cast_cast _ _ _)).trans ?_
    exact (GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _
      (mul_cast_both
        (by rw [Finset.toList_toFinset] : B₁.toList.toFinset.biUnion inc = B₁.biUnion inc)
        (by rw [Finset.toList_toFinset] : B₂.toList.toFinset.biUnion inc = B₂.biUnion inc)
        (listProdExprMixed inc c B₁.toList) (listProdExprMixed inc c B₂.toList)).symm)).trans (.cast_cast _ _ _)
  have hDisj12 : Disjoint (B₁.biUnion inc \ W₁) W₂ :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset hDisj2.symm
  have hRight : GenInvTNEq inc Prem
      (.cast (Finset.sdiff_sdiff_eq_self hSubO)
        (.sumOut Wj (.mul (subExprMixed inc B₁ O₁ hO₁ c) (subExprMixed inc B₂ O₂ hO₂ c))))
      (.cast (by rw [← Finset.union_biUnion, hWUnion]; exact Finset.sdiff_sdiff_eq_self hO)
        (.sumOut ((W₁ ∪ W₂) ∪ Wj) (.mul (finsetProdExprMixed inc B₁ c) (finsetProdExprMixed inc B₂ c)))) := by
    unfold subExprMixed
    have hM := mul_cast_both (Prem := Prem) (Finset.sdiff_sdiff_eq_self hO₁) (Finset.sdiff_sdiff_eq_self hO₂)
      (.sumOut W₁ (finsetProdExprMixed inc B₁ c)) (.sumOut W₂ (finsetProdExprMixed inc B₂ c))
    have hP2 := mul_sumOut_left (Prem := Prem) W₂ hDisj12
      (.sumOut W₁ (finsetProdExprMixed inc B₁ c)) (finsetProdExprMixed inc B₂ c)
    have hP1 := mul_sumOut_right (Prem := Prem) W₁ hDisj1.symm
      (finsetProdExprMixed inc B₁ c) (finsetProdExprMixed inc B₂ c)
    refine (sumOut_cast_congr _ _ hM).trans ?_
    refine (sumOut_cast_congr _ _ hP2).trans ?_
    refine ((GenInvTNEq.cast_congr _ (.sumOut_sumOut W₂ Wj _)).trans (.cast_cast _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ hP1).trans ?_
    refine ((GenInvTNEq.cast_congr _ (.sumOut_sumOut W₁ (W₂ ∪ Wj) _)).trans (.cast_cast _ _ _)).trans ?_
    exact sumOut_cast_set (Finset.union_assoc W₁ W₂ Wj).symm _ _ _
  unfold subExprMixed
  exact (sumOut_cast_congr _ _ hProd).trans
    ((sumOut_cast_set hWUnion.symm _ _ _).trans hRight.symm)

/-- Monochromatic premise switch inside any mixed-color sub-network `subExprMixed inc B O_B`. -/
private lemma subExprMixed_switch_step {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {B A : Finset E} {O_B O : Finset L}
    (hOB : O_B ⊆ B.biUnion inc) (hAB : A ⊆ B) (hO : O ⊆ A.biUnion inc)
    (hP : (A, O) ∈ Prem)
    (hDisjOut : Disjoint ((B \ A).biUnion inc) (A.biUnion inc \ O))
    (hDisjOB : Disjoint O_B (A.biUnion inc \ O))
    {c₁ c₂ : E → Bool} {b : Bool}
    (h1 : ∀ e ∈ A, c₁ e = b) (h2 : ∀ e ∈ A, c₂ e = !b) (hout : ∀ e ∈ B \ A, c₁ e = c₂ e) :
    GenInvTNEq inc Prem (subExprMixed inc B O_B hOB c₁) (subExprMixed inc B O_B hOB c₂) := by
  have hBU : (B \ A) ∪ A = B := Finset.sdiff_union_of_subset hAB
  have hOB' : O_B ⊆ ((B \ A) ∪ A).biUnion inc := hBU.symm ▸ hOB
  have hS1 := subExprMixed_split (Prem := Prem) (inc := inc) (B₁ := B \ A) (B₂ := A)
    (O₁ := (B \ A).biUnion inc) (O₂ := O) (O := O_B)
    Finset.sdiff_disjoint (Finset.Subset.refl _) hO hOB'
    (by simp) hDisjOut.symm (by simp) hDisjOB.symm c₁
  have hS2 := subExprMixed_split (Prem := Prem) (inc := inc) (B₁ := B \ A) (B₂ := A)
    (O₁ := (B \ A).biUnion inc) (O₂ := O) (O := O_B)
    Finset.sdiff_disjoint (Finset.Subset.refl _) hO hOB'
    (by simp) hDisjOut.symm (by simp) hDisjOB.symm c₂
  have hOutEq : GenInvTNEq inc Prem
      (subExprMixed inc (B \ A) ((B \ A).biUnion inc) (Finset.Subset.refl _) c₁)
      (subExprMixed inc (B \ A) ((B \ A).biUnion inc) (Finset.Subset.refl _) c₂) :=
    subExprMixed_congr _ _ _ hout
  have hSwapA : GenInvTNEq inc Prem (subExprMixed inc A O hO c₁) (subExprMixed inc A O hO c₂) := by
    have ha1 : GenInvTNEq inc Prem (subExprMixed inc A O hO c₁) (subExpr inc A O hO b) :=
      (subExprMixed_congr A O hO h1).trans (subExprMixed_const A O hO b)
    have ha2 : GenInvTNEq inc Prem (subExprMixed inc A O hO c₂) (subExpr inc A O hO (!b)) :=
      (subExprMixed_congr A O hO h2).trans (subExprMixed_const A O hO (!b))
    have hP' : GenInvTNEq inc Prem (subExpr inc A O hO b) (subExpr inc A O hO (!b)) := by
      cases b
      · exact .premiseSwap hP hO
      · exact (GenInvTNEq.premiseSwap hP hO).symm
    exact ha1.trans (hP'.trans ha2.symm)
  exact (subExprMixed_eq_of_eq hBU.symm O_B hOB hOB' c₁).trans
    (hS1.trans ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hOutEq hSwapA))).trans
      (hS2.symm.trans (subExprMixed_eq_of_eq hBU O_B hOB' hOB c₂))))

end SharedCombinators


/-! ==========================================================================
## Part 1 — Universal Pure Fixed-Leg `GenInvTNEq` Compiler for All `2^32`
##          Separate-Hub Four-Arm Families (+ Arbitrary Observed Midpoints)
========================================================================== -/

section FourArmPureCompiler

/-! ### 1a. `thetaStateExpr 4` Congruence, Endpoints, & Observed-Midpoint Hub Recoloring -/

private lemma cons_arm_listProd {Prem : Finset (Finset (Fin 6) × Finset (Fin 4 × Bool))}
    (b : Bool) (i : Fin 4) (li : List (Fin 4)) (le : List (Fin 6))
    (hTail : le.toFinset.biUnion (thetaMArmInc 4) = li.toFinset.biUnion armLegs)
    (hCons : (mArmSite i :: le).toFinset.biUnion (thetaMArmInc 4) = (i :: li).toFinset.biUnion armLegs)
    (hC : armLegs i ∪ li.toFinset.biUnion armLegs = (i :: li).toFinset.biUnion armLegs)
    {e : TNExpr (thetaMArmInc 4) (li.toFinset.biUnion armLegs)}
    (he : GenInvTNEq (thetaMArmInc 4) Prem e (.cast hTail (listProdExpr (thetaMArmInc 4) b le))) :
    GenInvTNEq (thetaMArmInc 4) Prem
      (.cast hC (.mul (armSpecExpr 4 i (.plain b)) e))
      (.cast hCons (listProdExpr (thetaMArmInc 4) b (mArmSite i :: le))) := by
  have hArm : thetaMArmInc 4 (mArmSite i) = armLegs i := by fin_cases i <;> decide
  dsimp only [armSpecExpr, armExpr, listProdExpr]
  refine (GenInvTNEq.cast_congr hC (.mul_congr (.refl _) he)).trans ?_
  refine (GenInvTNEq.cast_congr hC (mul_cast_both hArm hTail (.factor (mArmSite i) b)
    (listProdExpr (thetaMArmInc 4) b le))).trans ?_
  exact (GenInvTNEq.cast_cast _ _ _).trans (GenInvTNEq.cast_cast _ _ _).symm

private lemma thetaStateExpr4_congr
    {Prem : Finset (Finset (Fin 6) × Finset (Fin 4 × Bool))}
    {s w : Bool} {spec₁ spec₂ : Fin 4 → ArmSpec}
    (h : ∀ i : Fin 4, GenInvTNEq (thetaMArmInc 4) Prem
      (armSpecExpr 4 i (spec₁ i)) (armSpecExpr 4 i (spec₂ i))) :
    GenInvTNEq (thetaMArmInc 4) Prem (thetaStateExpr 4 s w spec₁) (thetaStateExpr 4 s w spec₂) :=
  .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
    (.cast_congr _ (.mul_congr (h 0)
      (.cast_congr _ (.mul_congr (h 1)
        (.cast_congr _ (.mul_congr (h 2)
          (.cast_congr _ (.mul_congr (h 3) (.refl _))))))))))))

private lemma axisDecorExpr4_self
    {Prem : Finset (Finset (Fin 6) × Finset (Fin 4 × Bool))} (i : Fin 4) (c : Bool) :
    GenInvTNEq (thetaMArmInc 4) Prem (axisDecorExpr 4 i c c c) (armExpr 4 i c) := by
  unfold axisDecorExpr
  exact (GenInvTNEq.cast_congr _ (.genInv_self _ _)).trans (.cast_inv _ _)

private lemma thetaStateExpr4_plain_eq_fullExpr
    {Prem : Finset (Finset (Fin 6) × Finset (Fin 4 × Bool))} (b : Bool) :
    GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 b b (fun _ => .plain b)) (fullExpr (thetaMArmInc 4) b) := by
  have hBase : GenInvTNEq (thetaMArmInc 4) Prem
      (.cast (by simp : (∅ : Finset (Fin 4 × Bool)) = ([] : List (Fin 4)).toFinset.biUnion armLegs) .one)
      (.cast (by simp : ([] : List (Fin 6)).toFinset.biUnion (thetaMArmInc 4) =
          ([] : List (Fin 4)).toFinset.biUnion armLegs)
        (listProdExpr (thetaMArmInc 4) b [])) := by
    dsimp only [listProdExpr]
    exact (GenInvTNEq.cast_cast _ _ _).symm
  have h3 := cons_arm_listProd b 3 [] [] (by decide) (by decide) (by decide) hBase
  have h2 := cons_arm_listProd b 2 [3] [5] (by decide) (by decide) (by decide) h3
  have h1 := cons_arm_listProd b 1 [2, 3] [4, 5] (by decide) (by decide) (by decide) h2
  have h0 := cons_arm_listProd b 0 [1, 2, 3] [3, 4, 5] (by decide) (by decide) (by decide) h1
  have hP1 : GenInvTNEq (thetaMArmInc 4) Prem
      (.mul (.factor 1 b) (.cast (by decide : ([2, 3, 4, 5] : List (Fin 6)).toFinset.biUnion (thetaMArmInc 4) =
          ([0, 1, 2, 3] : List (Fin 4)).toFinset.biUnion armLegs)
        (listProdExpr (thetaMArmInc 4) b [2, 3, 4, 5])))
      (.cast (by decide : ([1, 2, 3, 4, 5] : List (Fin 6)).toFinset.biUnion (thetaMArmInc 4) =
          thetaMArmInc 4 1 ∪ ([0, 1, 2, 3] : List (Fin 4)).toFinset.biUnion armLegs)
        (listProdExpr (thetaMArmInc 4) b [1, 2, 3, 4, 5])) := by
    dsimp only [listProdExpr]
    exact (GenInvTNEq.mul_cast_right _ (.factor 1 b) _).trans (GenInvTNEq.cast_cast _ _ _).symm
  have hP0 : GenInvTNEq (thetaMArmInc 4) Prem
      (.mul (.factor 0 b) (.cast (by decide : ([1, 2, 3, 4, 5] : List (Fin 6)).toFinset.biUnion (thetaMArmInc 4) =
          thetaMArmInc 4 1 ∪ ([0, 1, 2, 3] : List (Fin 4)).toFinset.biUnion armLegs)
        (listProdExpr (thetaMArmInc 4) b [1, 2, 3, 4, 5])))
      (.cast (by decide : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).toFinset.biUnion (thetaMArmInc 4) =
          thetaMArmInc 4 0 ∪ (thetaMArmInc 4 1 ∪ ([0, 1, 2, 3] : List (Fin 4)).toFinset.biUnion armLegs))
        (listProdExpr (thetaMArmInc 4) b [0, 1, 2, 3, 4, 5])) := by
    dsimp only [listProdExpr]
    exact (GenInvTNEq.mul_cast_right _ (.factor 0 b) _).trans (GenInvTNEq.cast_cast _ _ _).symm
  have hFullList : GenInvTNEq (thetaMArmInc 4) Prem
      (listProdExpr (thetaMArmInc 4) b [0, 1, 2, 3, 4, 5])
      (.cast (by decide : (Finset.univ : Finset (Fin 6)).biUnion (thetaMArmInc 4) =
          ([0, 1, 2, 3, 4, 5] : List (Fin 6)).toFinset.biUnion (thetaMArmInc 4))
        (finsetProdExpr (thetaMArmInc 4) Finset.univ b)) :=
    GenInvTNEq.cast_move_right _
      (GenInvTNEq.finsetProdExpr_eq_listProd (inc := thetaMArmInc 4) (Prem := Prem)
        Finset.univ b [0, 1, 2, 3, 4, 5] (by decide) (by decide)).symm
  have hInner : GenInvTNEq (thetaMArmInc 4) Prem
      (.mul (.factor 0 b) (.mul (.factor 1 b)
        (.cast (by decide : armLegs 0 ∪ ([1, 2, 3] : List (Fin 4)).toFinset.biUnion armLegs =
            ([0, 1, 2, 3] : List (Fin 4)).toFinset.biUnion armLegs)
          (.mul (armSpecExpr 4 0 (.plain b))
            (.cast (by decide : armLegs 1 ∪ ([2, 3] : List (Fin 4)).toFinset.biUnion armLegs =
                ([1, 2, 3] : List (Fin 4)).toFinset.biUnion armLegs)
              (.mul (armSpecExpr 4 1 (.plain b))
                (.cast (by decide : armLegs 2 ∪ ([3] : List (Fin 4)).toFinset.biUnion armLegs =
                    ([2, 3] : List (Fin 4)).toFinset.biUnion armLegs)
                  (.mul (armSpecExpr 4 2 (.plain b))
                    (.cast (by decide : armLegs 3 ∪ ([] : List (Fin 4)).toFinset.biUnion armLegs =
                        ([3] : List (Fin 4)).toFinset.biUnion armLegs)
                      (.mul (armSpecExpr 4 3 (.plain b))
                        (.cast (by simp : (∅ : Finset (Fin 4 × Bool)) =
                            ([] : List (Fin 4)).toFinset.biUnion armLegs) .one)))))))))))
      (.cast (by decide) (finsetProdExpr (thetaMArmInc 4) Finset.univ b)) := by
    have s1 := (GenInvTNEq.mul_congr (.refl (.factor 1 b)) h0).trans hP1
    have s2 := (GenInvTNEq.mul_congr (.refl (.factor 0 b)) s1).trans hP0
    exact s2.trans ((GenInvTNEq.cast_congr _ hFullList).trans (.cast_cast _ _ _))
  unfold thetaStateExpr fullExpr subExpr
  exact (sumOut_cast_congr _ _ hInner).trans
    (sumOut_cast_set (by decide : (Finset.univ : Finset (Fin 4 × Bool)) =
      (Finset.univ : Finset (Fin 6)).biUnion (thetaMArmInc 4) \ ∅) _ _ _)

private lemma bdry_sourceScope4 (U : Finset (Fin 4)) :
    boundaryLegs (thetaMArmInc 4) (sourceScope U) = sourceBdry U := by
  ext ⟨i, b⟩; rw [mem_boundaryLegs_sourceScope]
  simp only [sourceBdry, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun h => ⟨i, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2.symm⟩

private lemma bdry_sinkScope4 (V : Finset (Fin 4)) :
    boundaryLegs (thetaMArmInc 4) (sinkScope V) = sinkBdry V := by
  ext ⟨i, b⟩; rw [mem_boundaryLegs_sinkScope]
  simp only [sinkBdry, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun h => ⟨i, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2.symm⟩

private lemma bdry_midScope4 (i : Fin 4) :
    boundaryLegs (thetaMArmInc 4) {mArmSite i} = armLegs i := by
  rw [boundaryLegs_mArmSite]; rfl

private lemma sourcePrem_mem_sep {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)}
    {U : Finset (Fin 4)} (hU : U ∈ S) :
    (sourceScope U, sourceBdry U) ∈ exactPremSet (thetaMArmInc 4) (sepHubPremM S T O) := by
  rw [← bdry_sourceScope4]
  refine Finset.mem_image.mpr ⟨sourceScope U, ?_, rfl⟩
  simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl ⟨U, hU, rfl⟩)

private lemma sinkPrem_mem_sep {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)}
    {V : Finset (Fin 4)} (hV : V ∈ T) :
    (sinkScope V, sinkBdry V) ∈ exactPremSet (thetaMArmInc 4) (sepHubPremM S T O) := by
  rw [← bdry_sinkScope4]
  refine Finset.mem_image.mpr ⟨sinkScope V, ?_, rfl⟩
  simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨V, hV, rfl⟩)

private lemma midPrem_mem_sep {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)}
    {i : Fin 4} (hi : i ∈ O) :
    ({mArmSite i}, armLegs i) ∈ exactPremSet (thetaMArmInc 4) (sepHubPremM S T O) := by
  rw [← bdry_midScope4]
  refine Finset.mem_image.mpr ⟨{mArmSite i}, ?_, rfl⟩
  simp only [sepHubPremM, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨i, hi, rfl⟩

/-- Observed-midpoint source recoloring: uses `(sourceScope U, sourceBdry U)` with `U \ O = U' \ O`
while keeping every observed arm `i ∈ O` at `.plain false` before and after the step. -/
private lemma sourceRecolor_obs
    {Prem : Finset (Finset (Fin 6) × Finset (Fin 4 × Bool))}
    {O U U' : Finset (Fin 4)}
    (hPremU : (sourceScope U, sourceBdry U) ∈ Prem)
    (hObs : ∀ i ∈ O, ({mArmSite i}, armLegs i) ∈ Prem)
    (hEqDiff : U' \ O = U \ O)
    (ds : List (Fin 4)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ U' \ O)
    (s₁ s₂ w : Bool) (j k : Fin 4 → Bool) (spec₁ spec₂ : Fin 4 → ArmSpec)
    (hObsSpec : ∀ i ∈ O, spec₁ i = .plain false ∧ spec₂ i = .plain false)
    (hOn1 : ∀ i ∈ U' \ O, spec₁ i = leftArmSpec ds s₁ j k i)
    (hOn2 : ∀ i ∈ U' \ O, spec₂ i = leftArmSpec ds s₂ j k i)
    (hOff : ∀ i, i ∉ U' → i ∉ O → spec₁ i = spec₂ i) :
    GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 s₁ w spec₁) (thetaStateExpr 4 s₂ w spec₂) := by
  let sp₁ : Fin 4 → ArmSpec := fun i => if i ∈ U ∩ O then .plain s₁ else spec₁ i
  let sp₂ : Fin 4 → ArmSpec := fun i => if i ∈ U ∩ O then .plain s₂ else spec₂ i
  have hPrep : GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 s₁ w spec₁) (thetaStateExpr 4 s₁ w sp₁) := by
    apply thetaStateExpr4_congr; intro i
    by_cases hi : i ∈ U ∩ O
    · have hiO : i ∈ O := (Finset.mem_inter.mp hi).2
      simp only [sp₁, hi, ↓reduceIte, (hObsSpec i hiO).1, armSpecExpr]
      exact observedAxis_lift_endpointSwap i (hObs i hiO) false s₁
    · simp only [sp₁, hi, ↓reduceIte]; exact .refl _
  have hPost : GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 s₂ w sp₂) (thetaStateExpr 4 s₂ w spec₂) := by
    apply thetaStateExpr4_congr; intro i
    by_cases hi : i ∈ U ∩ O
    · have hiO : i ∈ O := (Finset.mem_inter.mp hi).2
      simp only [sp₂, hi, ↓reduceIte, (hObsSpec i hiO).2, armSpecExpr]
      exact observedAxis_lift_endpointSwap i (hObs i hiO) s₂ false
    · simp only [sp₂, hi, ↓reduceIte]; exact .refl _
  have hMemU : ∀ i ∈ ds, i ∈ U := fun i hi =>
    (Finset.mem_sdiff.mp (hEqDiff ▸ hMem i hi)).1
  have hNotDsO : ∀ i ∈ O, i ∉ ds := fun i hiO hids =>
    (Finset.mem_sdiff.mp (hMem i hids)).2 hiO
  have hCore : GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 s₁ w sp₁) (thetaStateExpr 4 s₂ w sp₂) := by
    refine sourceRecolor_decorated U hPremU ds hnd hMemU s₁ s₂ w j k sp₁ sp₂ ?_ ?_ ?_
    · intro i hiU
      by_cases hiO : i ∈ O
      · have hiUO : i ∈ U ∩ O := Finset.mem_inter.mpr ⟨hiU, hiO⟩
        simp only [sp₁, hiUO, ↓reduceIte, leftArmSpec, hNotDsO i hiO]
      · have hiUO : i ∉ U ∩ O := fun h => hiO (Finset.mem_inter.mp h).2
        have hiU'O : i ∈ U' \ O := hEqDiff.symm ▸ Finset.mem_sdiff.mpr ⟨hiU, hiO⟩
        simp only [sp₁, hiUO, ↓reduceIte]; exact hOn1 i hiU'O
    · intro i hiU
      by_cases hiO : i ∈ O
      · have hiUO : i ∈ U ∩ O := Finset.mem_inter.mpr ⟨hiU, hiO⟩
        simp only [sp₂, hiUO, ↓reduceIte, leftArmSpec, hNotDsO i hiO]
      · have hiUO : i ∉ U ∩ O := fun h => hiO (Finset.mem_inter.mp h).2
        have hiU'O : i ∈ U' \ O := hEqDiff.symm ▸ Finset.mem_sdiff.mpr ⟨hiU, hiO⟩
        simp only [sp₂, hiUO, ↓reduceIte]; exact hOn2 i hiU'O
    · intro i hiNotU
      have hiUO : i ∉ U ∩ O := fun h => hiNotU (Finset.mem_inter.mp h).1
      simp only [sp₁, sp₂, hiUO, ↓reduceIte]
      by_cases hiO : i ∈ O
      · rw [(hObsSpec i hiO).1, (hObsSpec i hiO).2]
      · have hiNotU' : i ∉ U' := fun hU' =>
          hiNotU (Finset.mem_sdiff.mp (hEqDiff ▸ Finset.mem_sdiff.mpr ⟨hU', hiO⟩)).1
        exact hOff i hiNotU' hiO
  exact hPrep.trans (hCore.trans hPost)

/-- Observed-midpoint sink recoloring: symmetric mirror of `sourceRecolor_obs`. -/
private lemma sinkRecolor_obs
    {Prem : Finset (Finset (Fin 6) × Finset (Fin 4 × Bool))}
    {O V V' : Finset (Fin 4)}
    (hPremV : (sinkScope V, sinkBdry V) ∈ Prem)
    (hObs : ∀ i ∈ O, ({mArmSite i}, armLegs i) ∈ Prem)
    (hEqDiff : V' \ O = V \ O)
    (ds : List (Fin 4)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ V' \ O)
    (s0 w₁ w₂ : Bool) (s j : Fin 4 → Bool) (spec₁ spec₂ : Fin 4 → ArmSpec)
    (hObsSpec : ∀ i ∈ O, spec₁ i = .plain false ∧ spec₂ i = .plain false)
    (hOn1 : ∀ i ∈ V' \ O, spec₁ i = rightArmSpec ds s j w₁ i)
    (hOn2 : ∀ i ∈ V' \ O, spec₂ i = rightArmSpec ds s j w₂ i)
    (hOff : ∀ i, i ∉ V' → i ∉ O → spec₁ i = spec₂ i) :
    GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 s0 w₁ spec₁) (thetaStateExpr 4 s0 w₂ spec₂) := by
  let sp₁ : Fin 4 → ArmSpec := fun i => if i ∈ V ∩ O then .plain w₁ else spec₁ i
  let sp₂ : Fin 4 → ArmSpec := fun i => if i ∈ V ∩ O then .plain w₂ else spec₂ i
  have hPrep : GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 s0 w₁ spec₁) (thetaStateExpr 4 s0 w₁ sp₁) := by
    apply thetaStateExpr4_congr; intro i
    by_cases hi : i ∈ V ∩ O
    · have hiO : i ∈ O := (Finset.mem_inter.mp hi).2
      simp only [sp₁, hi, ↓reduceIte, (hObsSpec i hiO).1, armSpecExpr]
      exact observedAxis_lift_endpointSwap i (hObs i hiO) false w₁
    · simp only [sp₁, hi, ↓reduceIte]; exact .refl _
  have hPost : GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 s0 w₂ sp₂) (thetaStateExpr 4 s0 w₂ spec₂) := by
    apply thetaStateExpr4_congr; intro i
    by_cases hi : i ∈ V ∩ O
    · have hiO : i ∈ O := (Finset.mem_inter.mp hi).2
      simp only [sp₂, hi, ↓reduceIte, (hObsSpec i hiO).2, armSpecExpr]
      exact observedAxis_lift_endpointSwap i (hObs i hiO) w₂ false
    · simp only [sp₂, hi, ↓reduceIte]; exact .refl _
  have hMemV : ∀ i ∈ ds, i ∈ V := fun i hi =>
    (Finset.mem_sdiff.mp (hEqDiff ▸ hMem i hi)).1
  have hNotDsO : ∀ i ∈ O, i ∉ ds := fun i hiO hids =>
    (Finset.mem_sdiff.mp (hMem i hids)).2 hiO
  have hCore : GenInvTNEq (thetaMArmInc 4) Prem
      (thetaStateExpr 4 s0 w₁ sp₁) (thetaStateExpr 4 s0 w₂ sp₂) := by
    refine sinkRecolor_decorated V hPremV ds hnd hMemV s0 w₁ w₂ s j sp₁ sp₂ ?_ ?_ ?_
    · intro i hiV
      by_cases hiO : i ∈ O
      · have hiVO : i ∈ V ∩ O := Finset.mem_inter.mpr ⟨hiV, hiO⟩
        simp only [sp₁, hiVO, ↓reduceIte, rightArmSpec, hNotDsO i hiO]
      · have hiVO : i ∉ V ∩ O := fun h => hiO (Finset.mem_inter.mp h).2
        have hiV'O : i ∈ V' \ O := hEqDiff.symm ▸ Finset.mem_sdiff.mpr ⟨hiV, hiO⟩
        simp only [sp₁, hiVO, ↓reduceIte]; exact hOn1 i hiV'O
    · intro i hiV
      by_cases hiO : i ∈ O
      · have hiVO : i ∈ V ∩ O := Finset.mem_inter.mpr ⟨hiV, hiO⟩
        simp only [sp₂, hiVO, ↓reduceIte, rightArmSpec, hNotDsO i hiO]
      · have hiVO : i ∉ V ∩ O := fun h => hiO (Finset.mem_inter.mp h).2
        have hiV'O : i ∈ V' \ O := hEqDiff.symm ▸ Finset.mem_sdiff.mpr ⟨hiV, hiO⟩
        simp only [sp₂, hiVO, ↓reduceIte]; exact hOn2 i hiV'O
    · intro i hiNotV
      have hiVO : i ∉ V ∩ O := fun h => hiNotV (Finset.mem_inter.mp h).1
      simp only [sp₁, sp₂, hiVO, ↓reduceIte]
      by_cases hiO : i ∈ O
      · rw [(hObsSpec i hiO).1, (hObsSpec i hiO).2]
      · have hiNotV' : i ∉ V' := fun hV' =>
          hiNotV (Finset.mem_sdiff.mp (hEqDiff ▸ Finset.mem_sdiff.mpr ⟨hV', hiO⟩)).1
        exact hOff i hiNotV' hiO
  exact hPrep.trans (hCore.trans hPost)

/-! ### 1b. Pure `GenInvTNEq` Compilers for `'F'` Flip Paths & `'P'` 3-Letter Word Paths -/

private def flipArmSpec (O : Finset (Fin 4)) (x : Nat) (i : Fin 4) : ArmSpec :=
  .plain (if i ∈ O then false else x.testBit i.val)

private noncomputable def flipStateExpr (O : Finset (Fin 4)) (x : Nat) :
    TNExpr (thetaMArmInc 4) ∅ :=
  thetaStateExpr 4 (x.testBit 4) (x.testBit 5) (flipArmSpec O x)

private lemma flipStep_bits' {x y : Nat}
    (hMono : (x &&& (x ^^^ y)) = 0 ∨ (x &&& (x ^^^ y)) = (x ^^^ y))
    (k j : Nat) (hk : (x ^^^ y).testBit k = true) (hj : (x ^^^ y).testBit j = true) :
    x.testBit j = x.testBit k ∧ y.testBit j = !(x.testBit k) := by
  have h1 : x.testBit j = x.testBit k := by
    rcases hMono with h0 | hd
    · have hj0 := congrArg (fun n => n.testBit j) h0
      have hk0 := congrArg (fun n => n.testBit k) h0
      simp [Nat.testBit_and, hj, hk] at hj0 hk0; rw [hj0, hk0]
    · have hj1 := congrArg (fun n => n.testBit j) hd
      have hk1 := congrArg (fun n => n.testBit k) hd
      simp [Nat.testBit_and, hj, hk] at hj1 hk1; rw [hj1, hk1]
  have hxor : xor (x.testBit j) (y.testBit j) = true := by rw [← Nat.testBit_xor]; exact hj
  rw [h1] at hxor
  exact ⟨h1, by cases hxk : x.testBit k <;> cases hyj : y.testBit j <;> simp_all⟩

private lemma checkFlipStep_genInvTNEq_obs
    {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)} {f g x y : Nat}
    (hS : ∀ U' ∈ maskMenu f, ∃ U ∈ S, U' \ O = U \ O)
    (hT : ∀ V' ∈ maskMenu g, ∃ V ∈ T, V' \ O = V \ O)
    (hStep : checkFlipStep f g x y = true) :
    GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
      (flipStateExpr O x) (flipStateExpr O y) := by
  unfold checkFlipStep at hStep
  by_cases hy : y < 64
  · simp only [hy, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStep
    rcases hStep with ⟨⟨hMono, hHub⟩, hMaskBit⟩
    set d := x ^^^ y
    let U' : Finset (Fin 4) := natToFin4 (d &&& 15)
    have hlt16 : d &&& 15 < 16 := Nat.lt_succ_of_le Nat.and_le_right
    have hUmem : ∀ i : Fin 4, i ∈ U' ↔ d.testBit i.val = true := fun i => by
      have h15 : (15 : Nat).testBit i.val = true := by fin_cases i <;> decide
      simp [U', natToFin4, Nat.testBit_and, h15]
    have hEqOfFalse : ∀ k, d.testBit k = false → y.testBit k = x.testBit k := fun k hk => by
      have hxor : xor (x.testBit k) (y.testBit k) = false := by rw [← Nat.testBit_xor]; exact hk
      cases hxk : x.testBit k <;> cases hyk : y.testBit k <;> simp_all
    rcases hHub with hHub1 | hHub2
    · have h4 : d.testBit 4 = true := by
        have hsr : (d >>> 4).testBit 0 = d.testBit (4 + 0) := Nat.testBit_shiftRight d
        have h10 : (1 : Nat).testBit 0 = true := by decide
        rw [hHub1, h10] at hsr; exact hsr.symm
      have h5 : d.testBit 5 = false := by
        have hsr : (d >>> 4).testBit 1 = d.testBit (4 + 1) := Nat.testBit_shiftRight d
        have h11 : (1 : Nat).testBit 1 = false := by decide
        rw [hHub1, h11] at hsr; exact hsr.symm
      have hU'Mem : U' ∈ maskMenu f := by
        rw [mem_maskMenu_iff, fin4ToNat_natToFin4 hlt16]; simpa [hHub1] using hMaskBit
      rcases hS U' hU'Mem with ⟨U, hUS, hDiff⟩
      unfold flipStateExpr
      rw [(flipStep_bits' hMono 4 4 h4 h4).2, hEqOfFalse 5 h5]
      refine sourceRecolor_obs (sourcePrem_mem_sep hUS) (fun i hi => midPrem_mem_sep hi)
        hDiff [] List.nodup_nil (fun _ h => absurd h (by simp))
        (x.testBit 4) (!(x.testBit 4)) (x.testBit 5) (fun _ => false) (fun _ => false)
        (flipArmSpec O x) (flipArmSpec O y)
        (fun i hiO => by simp [flipArmSpec, hiO])
        (fun i hi => by
          have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hi
          simp [flipArmSpec, hiNO, leftArmSpec, (flipStep_bits' hMono 4 i.val h4 ((hUmem i).mp hiU')).1])
        (fun i hi => by
          have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hi
          simp [flipArmSpec, hiNO, leftArmSpec, (flipStep_bits' hMono 4 i.val h4 ((hUmem i).mp hiU')).2])
        (fun i hniU' hiNO => by
          have hF : d.testBit i.val = false := Bool.eq_false_iff.mpr fun ht => hniU' ((hUmem i).mpr ht)
          simp [flipArmSpec, hiNO, hEqOfFalse i.val hF])
    · have h4 : d.testBit 4 = false := by
        have hsr : (d >>> 4).testBit 0 = d.testBit (4 + 0) := Nat.testBit_shiftRight d
        have h20 : (2 : Nat).testBit 0 = false := by decide
        rw [hHub2, h20] at hsr; exact hsr.symm
      have h5 : d.testBit 5 = true := by
        have hsr : (d >>> 4).testBit 1 = d.testBit (4 + 1) := Nat.testBit_shiftRight d
        have h21 : (2 : Nat).testBit 1 = true := by decide
        rw [hHub2, h21] at hsr; exact hsr.symm
      have hU'Mem : U' ∈ maskMenu g := by
        rw [mem_maskMenu_iff, fin4ToNat_natToFin4 hlt16]; simpa [hHub2] using hMaskBit
      rcases hT U' hU'Mem with ⟨V, hVT, hDiff⟩
      unfold flipStateExpr
      rw [hEqOfFalse 4 h4, (flipStep_bits' hMono 5 5 h5 h5).2]
      refine sinkRecolor_obs (sinkPrem_mem_sep hVT) (fun i hi => midPrem_mem_sep hi)
        hDiff [] List.nodup_nil (fun _ h => absurd h (by simp))
        (x.testBit 4) (x.testBit 5) (!(x.testBit 5)) (fun _ => false) (fun _ => false)
        (flipArmSpec O x) (flipArmSpec O y)
        (fun i hiO => by simp [flipArmSpec, hiO])
        (fun i hi => by
          have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hi
          simp [flipArmSpec, hiNO, rightArmSpec, (flipStep_bits' hMono 5 i.val h5 ((hUmem i).mp hiU')).1])
        (fun i hi => by
          have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hi
          simp [flipArmSpec, hiNO, rightArmSpec, (flipStep_bits' hMono 5 i.val h5 ((hUmem i).mp hiU')).2])
        (fun i hniU' hiNO => by
          have hF : d.testBit i.val = false := Bool.eq_false_iff.mpr fun ht => hniU' ((hUmem i).mpr ht)
          simp [flipArmSpec, hiNO, hEqOfFalse i.val hF])
  · simp [hy] at hStep

/-- **Pure Fixed-Leg `'F'` Flip-Path Compiler (with Optional Observed Midpoints `O`):** -/
theorem checkFlipPath_genInvTNEq_obs
    {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)} {f g : Nat} {path : List Nat}
    (hS : ∀ U' ∈ maskMenu f, ∃ U ∈ S, U' \ O = U \ O)
    (hT : ∀ V' ∈ maskMenu g, ∃ V ∈ T, V' \ O = V \ O)
    (hPath : checkFlipPath f g path = true) :
    GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  let Prem := exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)
  have hAux : ∀ (p : List Nat) (curr : Nat),
      checkFlipPathAux f g curr p = true →
      GenInvTNEq (thetaMArmInc 4) Prem (flipStateExpr O curr) (flipStateExpr O 63) := by
    intro p; induction p with
    | nil =>
      intro curr hp; simp only [checkFlipPathAux, beq_iff_eq] at hp; rw [hp]; exact .refl _
    | cons y rest ih =>
      intro curr hp; simp only [checkFlipPathAux, Bool.and_eq_true] at hp
      exact (checkFlipStep_genInvTNEq_obs hS hT hp.1).trans (ih y hp.2)
  have hStart : GenInvTNEq (thetaMArmInc 4) Prem
      (fullExpr (thetaMArmInc 4) false) (flipStateExpr O 0) :=
    (thetaStateExpr4_plain_eq_fullExpr false).symm.trans
      (thetaStateExpr4_congr fun i => by by_cases hi : i ∈ O <;> simp [flipArmSpec, hi] <;> exact .refl _)
  have hEnd : GenInvTNEq (thetaMArmInc 4) Prem
      (flipStateExpr O 63) (fullExpr (thetaMArmInc 4) true) := by
    have h4 : (63 : Nat).testBit 4 = true := by decide
    have h5 : (63 : Nat).testBit 5 = true := by decide
    have hi63 : ∀ i : Fin 4, (63 : Nat).testBit i.val = true := by decide
    unfold flipStateExpr; rw [h4, h5]
    refine (thetaStateExpr4_congr fun i => ?_).trans (thetaStateExpr4_plain_eq_fullExpr true)
    by_cases hiO : i ∈ O
    · simp only [flipArmSpec, hiO, ↓reduceIte, armSpecExpr]
      exact observedAxis_lift_endpointSwap i (midPrem_mem_sep hiO) false true
    · simp only [flipArmSpec, hiO, hi63 i, ↓reduceIte]; exact .refl _
  exact hStart.trans ((hAux path 0 hPath).trans hEnd)

/-- **Pure Fixed-Leg `'F'` Flip-Path Compiler (No-Midpoint Special Case):** -/
theorem checkFlipPath_genInvTNEq {f g : Nat} {path : List Nat}
    (hPath : checkFlipPath f g path = true) :
    GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) :=
  checkFlipPath_genInvTNEq_obs (S := maskMenu f) (T := maskMenu g) (O := ∅)
    (fun U hU => ⟨U, hU, rfl⟩) (fun V hV => ⟨V, hV, rfl⟩) hPath

private def wordArmSpec (O : Finset (Fin 4)) (s : Nat) (i : Fin 4) : ArmSpec :=
  if i ∈ O then .plain false
  else
    let u := (s >>> (3 * i.val)) &&& 7
    .decor (u.testBit 0) (u.testBit 1) (u.testBit 2)

private noncomputable def wordStateExpr (O : Finset (Fin 4)) (s : Nat) :
    TNExpr (thetaMArmInc 4) ∅ :=
  thetaStateExpr 4 (s.testBit 12) (s.testBit 13) (wordArmSpec O s)

private lemma wordArm_src_cases' :
    ∀ (a b : Fin 8) (w : Bool), a.val ≠ b.val →
      (((a.val >>> 0) &&& 1) == (if w then 1 else 0)) = true →
      ((a.val ^^^ b.val) == 1 || ((a.val ^^^ b.val) == 7 && (a.val == 0 || a.val == 7))) = true →
      (a.val ^^^ b.val ≠ 7 ∧ a.val.testBit 0 = w ∧ b.val.testBit 0 = !w ∧
        a.val.testBit 1 = b.val.testBit 1 ∧ a.val.testBit 2 = b.val.testBit 2) ∨
      (a.val ^^^ b.val = 7 ∧
        a.val.testBit 0 = w ∧ a.val.testBit 1 = w ∧ a.val.testBit 2 = w ∧
        b.val.testBit 0 = !w ∧ b.val.testBit 1 = !w ∧ b.val.testBit 2 = !w) := by
  decide

private lemma wordArm_snk_cases' :
    ∀ (a b : Fin 8) (w : Bool), a.val ≠ b.val →
      (((a.val >>> 2) &&& 1) == (if w then 1 else 0)) = true →
      ((a.val ^^^ b.val) == 4 || ((a.val ^^^ b.val) == 7 && (a.val == 0 || a.val == 7))) = true →
      (a.val ^^^ b.val ≠ 7 ∧ a.val.testBit 2 = w ∧ b.val.testBit 2 = !w ∧
        a.val.testBit 0 = b.val.testBit 0 ∧ a.val.testBit 1 = b.val.testBit 1) ∨
      (a.val ^^^ b.val = 7 ∧
        a.val.testBit 0 = w ∧ a.val.testBit 1 = w ∧ a.val.testBit 2 = w ∧
        b.val.testBit 0 = !w ∧ b.val.testBit 1 = !w ∧ b.val.testBit 2 = !w) := by
  decide

private lemma and_one_eq_ite_testBit' (n k : Nat) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  cases j with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]
    cases n.testBit k <;> simp
  | succ j' =>
    have h1 : (1 : Nat).testBit (j' + 1) = false :=
      testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (by omega) (by omega)
    rw [Nat.testBit_and, h1, Bool.and_false]
    cases n.testBit k <;> simp [h1]

private lemma checkWordStep_genInvTNEq_obs
    {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)} {f g s t : Nat}
    (hS : ∀ U' ∈ maskMenu f, ∃ U ∈ S, U' \ O = U \ O)
    (hT : ∀ V' ∈ maskMenu g, ∃ V ∈ T, V' \ O = V \ O)
    (hStep : checkWordStep f g s t = true) :
    GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
      (wordStateExpr O s) (wordStateExpr O t) := by
  let Prem := exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)
  unfold checkWordStep at hStep
  by_cases ht : t < 16384
  · simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
    set hub := (s ^^^ t) >>> 12 with hhub_def
    by_cases hhubCases : hub = 1 ∨ hub = 2
    · have hhubB : (hub == 1 || hub == 2) = true := by
        rcases hhubCases with h | h <;> simp [h]
      simp only [hhubB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      set side := hub - 1
      set w := (s >>> (12 + side)) &&& 1
      set sh := 2 * side
      let checkArm (i : Nat) : Option Bool :=
        let a := (s >>> (3 * i)) &&& 7
        let b := (t >>> (3 * i)) &&& 7
        if a == b then some false
        else if (((a >>> sh) &&& 1) == w) &&
                ((a ^^^ b) == (1 <<< sh) || ((a ^^^ b) == 7 && (a == 0 || a == 7))) then
          some true
        else none
      have hStep' : (match checkArm 0, checkArm 1, checkArm 2, checkArm 3 with
        | some m0, some m1, some m2, some m3 =>
          (if side == 1 then g else f).testBit
            ((if m0 then 1 else 0) + (if m1 then 2 else 0) +
             (if m2 then 4 else 0) + (if m3 then 8 else 0))
        | _, _, _, _ => false) = true := hStep
      cases h0 : checkArm 0 with | none => rw [h0] at hStep'; simp at hStep' | some m0 =>
      cases h1 : checkArm 1 with | none => rw [h0, h1] at hStep'; simp at hStep' | some m1 =>
      cases h2 : checkArm 2 with | none => rw [h0, h1, h2] at hStep'; simp at hStep' | some m2 =>
      cases h3 : checkArm 3 with | none => rw [h0, h1, h2, h3] at hStep'; simp at hStep' | some m3 =>
      rw [h0, h1, h2, h3] at hStep'; dsimp only at hStep'
      let maskB : Fin 4 → Bool := fun i => match i with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3
      let U' : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 => maskB i = true
      have hMaskEq : fin4ToNat U' = (if m0 then 1 else 0) + (if m1 then 2 else 0) +
          (if m2 then 4 else 0) + (if m3 then 8 else 0) := by unfold fin4ToNat U' maskB; simp
      have hCheckI : ∀ i : Fin 4, checkArm i.val = some (decide (i ∈ U')) := fun i => by
        fin_cases i <;> simp [U', maskB, h0, h1, h2, h3]
      have hArmLt : ∀ n k : Nat, (n >>> k) &&& 7 < 8 := fun n k => Nat.lt_succ_of_le Nat.and_le_right
      have hOutArm : ∀ i ∉ U', ((s >>> (3 * i.val)) &&& 7) = ((t >>> (3 * i.val)) &&& 7) := by
        intro i hni
        have hci := hCheckI i; simp only [hni, decide_false] at hci; dsimp only [checkArm] at hci
        by_cases hab : ((s >>> (3 * i.val)) &&& 7) = ((t >>> (3 * i.val)) &&& 7)
        · exact hab
        · simp only [hab, beq_iff_eq, ↓reduceIte] at hci; split_ifs at hci; simp at hci
      have hHubBit : ∀ k, hub.testBit k = xor (s.testBit (12 + k)) (t.testBit (12 + k)) := fun k => by
        rw [hhub_def, Nat.testBit_shiftRight, Nat.testBit_xor]
      let armA (i : Fin 4) : Nat := (s >>> (3 * i.val)) &&& 7
      let armB (i : Fin 4) : Nat := (t >>> (3 * i.val)) &&& 7
      let dsSet : Finset (Fin 4) := (U' \ O).filter (fun i => armA i ^^^ armB i ≠ 7)
      let ds : List (Fin 4) := dsSet.toList
      have hDsMem : ∀ i ∈ ds, i ∈ U' \ O := fun i hi => (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1
      rcases hhubCases with hHub1 | hHub2
      · have hSide0 : side = 0 := by omega
        have hSh0 : sh = 0 := by omega
        have h12 : t.testBit 12 = !(s.testBit 12) := by
          have hb := hHubBit 0; rw [hHub1] at hb
          have h10 : (1 : Nat).testBit 0 = true := by decide
          rw [h10] at hb
          cases hs : s.testBit 12 <;> cases ht' : t.testBit 12 <;> simp [hs, ht'] at hb ⊢
        have h13 : t.testBit 13 = s.testBit 13 := by
          have hb := hHubBit 1; rw [hHub1] at hb
          have h11 : (1 : Nat).testBit 1 = false := by decide
          rw [h11] at hb
          cases hs : s.testBit 13 <;> cases ht' : t.testBit 13 <;> simp [hs, ht'] at hb ⊢
        have hU'Mem : U' ∈ maskMenu f := by
          rw [mem_maskMenu_iff, hMaskEq]; simpa [hSide0] using hStep'
        rcases hS U' hU'Mem with ⟨U, hUS, hDiff⟩
        have hArm : ∀ i ∈ U',
            armA i ≠ armB i ∧ (((armA i >>> 0) &&& 1) == (if s.testBit 12 then 1 else 0)) = true ∧
            ((armA i ^^^ armB i) == 1 || ((armA i ^^^ armB i) == 7 && (armA i == 0 || armA i == 7))) = true := by
          intro i hi
          have hci := hCheckI i; simp only [hi, decide_true] at hci; dsimp only [checkArm] at hci
          have hne : armA i ≠ armB i := fun heq => by simp [armA, armB, heq] at hci
          change (if (armA i == armB i) = true then some false
            else if (((armA i >>> sh) &&& 1) == w &&
              ((armA i ^^^ armB i) == (1 <<< sh) ||
               ((armA i ^^^ armB i) == 7 && (armA i == 0 || armA i == 7)))) = true then some true
            else none) = some true at hci
          simp only [beq_iff_eq, hne, ↓reduceIte] at hci
          by_cases hcond : ((((armA i >>> sh) &&& 1) == w) &&
              ((armA i ^^^ armB i) == (1 <<< sh) ||
               ((armA i ^^^ armB i) == 7 && (armA i == 0 || armA i == 7)))) = true
          · have hcond' := Bool.and_eq_true_iff.mp hcond
            have hwEq : w = if s.testBit 12 then 1 else 0 := by
              dsimp only [w]; rw [hSide0, Nat.add_zero, and_one_eq_ite_testBit']
            exact ⟨hne, by simpa [hSh0, hwEq] using hcond'.1, by simpa [hSh0] using hcond'.2⟩
          · rw [Bool.eq_false_iff.mpr hcond] at hci; simp at hci
        let jF : Fin 4 → Bool := fun i => (armA i).testBit 1
        let kF : Fin 4 → Bool := fun i => (armA i).testBit 2
        let mid1 : Fin 4 → ArmSpec := fun i =>
          if i ∈ (U' \ O) \ dsSet then .plain (s.testBit 12) else wordArmSpec O s i
        let mid2 : Fin 4 → ArmSpec := fun i =>
          if i ∈ (U' \ O) \ dsSet then .plain (!(s.testBit 12)) else wordArmSpec O t i
        have hRed : GenInvTNEq (thetaMArmInc 4) Prem
            (thetaStateExpr 4 (s.testBit 12) (s.testBit 13) (wordArmSpec O s))
            (thetaStateExpr 4 (s.testBit 12) (s.testBit 13) mid1) := by
          apply thetaStateExpr4_congr; intro i
          by_cases hm : i ∈ (U' \ O) \ dsSet
          · have ⟨hiUO, hiNotDs⟩ := Finset.mem_sdiff.mp hm
            have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hiUO
            have hEq7 : armA i ^^^ armB i = 7 := by
              by_contra hne7; exact hiNotDs (Finset.mem_filter.mpr ⟨hiUO, hne7⟩)
            have hc := wordArm_src_cases' ⟨armA i, hArmLt s _⟩ ⟨armB i, hArmLt t _⟩ (s.testBit 12)
              (hArm i hiU').1 (hArm i hiU').2.1 (hArm i hiU').2.2
            rcases hc with ⟨hne7, _⟩ | ⟨_, ha0, ha1, ha2, _⟩
            · exact absurd hEq7 hne7
            · simp only [mid1, hm, ↓reduceIte, wordArmSpec, hiNO, armSpecExpr]
              change GenInvTNEq _ _ (axisDecorExpr 4 i ((armA i).testBit 0) ((armA i).testBit 1) ((armA i).testBit 2))
                (armExpr 4 i (s.testBit 12))
              rw [ha0, ha1, ha2]; exact axisDecorExpr4_self i (s.testBit 12)
          · simp only [mid1, hm, ↓reduceIte]; exact .refl _
        have hExp : GenInvTNEq (thetaMArmInc 4) Prem
            (thetaStateExpr 4 (!(s.testBit 12)) (s.testBit 13) mid2)
            (thetaStateExpr 4 (!(s.testBit 12)) (s.testBit 13) (wordArmSpec O t)) := by
          apply thetaStateExpr4_congr; intro i
          by_cases hm : i ∈ (U' \ O) \ dsSet
          · have ⟨hiUO, hiNotDs⟩ := Finset.mem_sdiff.mp hm
            have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hiUO
            have hEq7 : armA i ^^^ armB i = 7 := by
              by_contra hne7; exact hiNotDs (Finset.mem_filter.mpr ⟨hiUO, hne7⟩)
            have hc := wordArm_src_cases' ⟨armA i, hArmLt s _⟩ ⟨armB i, hArmLt t _⟩ (s.testBit 12)
              (hArm i hiU').1 (hArm i hiU').2.1 (hArm i hiU').2.2
            rcases hc with ⟨hne7, _⟩ | ⟨_, _, _, _, hb0, hb1, hb2⟩
            · exact absurd hEq7 hne7
            · simp only [mid2, hm, ↓reduceIte, wordArmSpec, hiNO, armSpecExpr]
              change GenInvTNEq _ _ (armExpr 4 i (!(s.testBit 12)))
                (axisDecorExpr 4 i ((armB i).testBit 0) ((armB i).testBit 1) ((armB i).testBit 2))
              rw [hb0, hb1, hb2]; exact (axisDecorExpr4_self i (!(s.testBit 12))).symm
          · simp only [mid2, hm, ↓reduceIte]; exact .refl _
        have hSw : GenInvTNEq (thetaMArmInc 4) Prem
            (thetaStateExpr 4 (s.testBit 12) (s.testBit 13) mid1)
            (thetaStateExpr 4 (!(s.testBit 12)) (s.testBit 13) mid2) := by
          refine sourceRecolor_obs (sourcePrem_mem_sep hUS) (fun i hi => midPrem_mem_sep hi)
            hDiff ds (Finset.nodup_toList _) hDsMem
            (s.testBit 12) (!(s.testBit 12)) (s.testBit 13) jF kF mid1 mid2 ?_ ?_ ?_ ?_
          · intro i hiO
            simp [mid1, mid2, wordArmSpec, hiO]
          · intro i hiUO
            have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hiUO
            by_cases hids : i ∈ dsSet
            · have hiDs : i ∈ ds := Finset.mem_toList.mpr hids
              have hni : i ∉ (U' \ O) \ dsSet := fun h => (Finset.mem_sdiff.mp h).2 hids
              have hne7 : armA i ^^^ armB i ≠ 7 := (Finset.mem_filter.mp hids).2
              have hc := wordArm_src_cases' ⟨armA i, hArmLt s _⟩ ⟨armB i, hArmLt t _⟩ (s.testBit 12)
                (hArm i hiU').1 (hArm i hiU').2.1 (hArm i hiU').2.2
              rcases hc with ⟨_, ha0, _, _, _⟩ | ⟨h7, _⟩
              · simp only [mid1, hni, ↓reduceIte, wordArmSpec, hiNO, leftArmSpec, hiDs, jF, kF]
                change ArmSpec.decor ((armA i).testBit 0) _ _ = _; rw [ha0]
              · exact absurd h7 hne7
            · have hiNotDs : i ∉ ds := fun h => hids (Finset.mem_toList.mp h)
              have hm : i ∈ (U' \ O) \ dsSet := Finset.mem_sdiff.mpr ⟨hiUO, hids⟩
              simp only [mid1, hm, ↓reduceIte, leftArmSpec, hiNotDs]
          · intro i hiUO
            have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hiUO
            by_cases hids : i ∈ dsSet
            · have hiDs : i ∈ ds := Finset.mem_toList.mpr hids
              have hni : i ∉ (U' \ O) \ dsSet := fun h => (Finset.mem_sdiff.mp h).2 hids
              have hne7 : armA i ^^^ armB i ≠ 7 := (Finset.mem_filter.mp hids).2
              have hc := wordArm_src_cases' ⟨armA i, hArmLt s _⟩ ⟨armB i, hArmLt t _⟩ (s.testBit 12)
                (hArm i hiU').1 (hArm i hiU').2.1 (hArm i hiU').2.2
              rcases hc with ⟨_, _, hb0, h1eq, h2eq⟩ | ⟨h7, _⟩
              · simp only [mid2, hni, ↓reduceIte, wordArmSpec, hiNO, leftArmSpec, hiDs, jF, kF]
                change ArmSpec.decor ((armB i).testBit 0) ((armB i).testBit 1) ((armB i).testBit 2) = _
                rw [hb0, ← h1eq, ← h2eq]
              · exact absurd h7 hne7
            · have hiNotDs : i ∉ ds := fun h => hids (Finset.mem_toList.mp h)
              have hm : i ∈ (U' \ O) \ dsSet := Finset.mem_sdiff.mpr ⟨hiUO, hids⟩
              simp only [mid2, hm, ↓reduceIte, leftArmSpec, hiNotDs]
          · intro i hniU' hiNO
            have hni : i ∉ (U' \ O) \ dsSet := fun h => hniU' (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
            simp only [mid1, mid2, hni, ↓reduceIte, wordArmSpec, hiNO]
            rw [hOutArm i hniU']
        unfold wordStateExpr; rw [h12, h13]
        exact hRed.trans (hSw.trans hExp)
      · have hSide1 : side = 1 := by omega
        have hSh2 : sh = 2 := by omega
        have h12 : t.testBit 12 = s.testBit 12 := by
          have hb := hHubBit 0; rw [hHub2] at hb
          have h20 : (2 : Nat).testBit 0 = false := by decide
          rw [h20] at hb
          cases hs : s.testBit 12 <;> cases ht' : t.testBit 12 <;> simp [hs, ht'] at hb ⊢
        have h13 : t.testBit 13 = !(s.testBit 13) := by
          have hb := hHubBit 1; rw [hHub2] at hb
          have h21 : (2 : Nat).testBit 1 = true := by decide
          rw [h21] at hb
          cases hs : s.testBit 13 <;> cases ht' : t.testBit 13 <;> simp [hs, ht'] at hb ⊢
        have hU'Mem : U' ∈ maskMenu g := by
          rw [mem_maskMenu_iff, hMaskEq]; simpa [hSide1] using hStep'
        rcases hT U' hU'Mem with ⟨V, hVT, hDiff⟩
        have hArm : ∀ i ∈ U',
            armA i ≠ armB i ∧ (((armA i >>> 2) &&& 1) == (if s.testBit 13 then 1 else 0)) = true ∧
            ((armA i ^^^ armB i) == 4 || ((armA i ^^^ armB i) == 7 && (armA i == 0 || armA i == 7))) = true := by
          intro i hi
          have hci := hCheckI i; simp only [hi, decide_true] at hci; dsimp only [checkArm] at hci
          have hne : armA i ≠ armB i := fun heq => by simp [armA, armB, heq] at hci
          change (if (armA i == armB i) = true then some false
            else if (((armA i >>> sh) &&& 1) == w &&
              ((armA i ^^^ armB i) == (1 <<< sh) ||
               ((armA i ^^^ armB i) == 7 && (armA i == 0 || armA i == 7)))) = true then some true
            else none) = some true at hci
          simp only [beq_iff_eq, hne, ↓reduceIte] at hci
          by_cases hcond : ((((armA i >>> sh) &&& 1) == w) &&
              ((armA i ^^^ armB i) == (1 <<< sh) ||
               ((armA i ^^^ armB i) == 7 && (armA i == 0 || armA i == 7)))) = true
          · have hcond' := Bool.and_eq_true_iff.mp hcond
            have hwEq : w = if s.testBit 13 then 1 else 0 := by
              dsimp only [w]; rw [hSide1, and_one_eq_ite_testBit']
            exact ⟨hne, by simpa [hSh2, hwEq] using hcond'.1, by simpa [hSh2] using hcond'.2⟩
          · rw [Bool.eq_false_iff.mpr hcond] at hci; simp at hci
        let sF : Fin 4 → Bool := fun i => (armA i).testBit 0
        let jF : Fin 4 → Bool := fun i => (armA i).testBit 1
        let mid1 : Fin 4 → ArmSpec := fun i =>
          if i ∈ (U' \ O) \ dsSet then .plain (s.testBit 13) else wordArmSpec O s i
        let mid2 : Fin 4 → ArmSpec := fun i =>
          if i ∈ (U' \ O) \ dsSet then .plain (!(s.testBit 13)) else wordArmSpec O t i
        have hRed : GenInvTNEq (thetaMArmInc 4) Prem
            (thetaStateExpr 4 (s.testBit 12) (s.testBit 13) (wordArmSpec O s))
            (thetaStateExpr 4 (s.testBit 12) (s.testBit 13) mid1) := by
          apply thetaStateExpr4_congr; intro i
          by_cases hm : i ∈ (U' \ O) \ dsSet
          · have ⟨hiUO, hiNotDs⟩ := Finset.mem_sdiff.mp hm
            have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hiUO
            have hEq7 : armA i ^^^ armB i = 7 := by
              by_contra hne7; exact hiNotDs (Finset.mem_filter.mpr ⟨hiUO, hne7⟩)
            have hc := wordArm_snk_cases' ⟨armA i, hArmLt s _⟩ ⟨armB i, hArmLt t _⟩ (s.testBit 13)
              (hArm i hiU').1 (hArm i hiU').2.1 (hArm i hiU').2.2
            rcases hc with ⟨hne7, _⟩ | ⟨_, ha0, ha1, ha2, _⟩
            · exact absurd hEq7 hne7
            · simp only [mid1, hm, ↓reduceIte, wordArmSpec, hiNO, armSpecExpr]
              change GenInvTNEq _ _ (axisDecorExpr 4 i ((armA i).testBit 0) ((armA i).testBit 1) ((armA i).testBit 2))
                (armExpr 4 i (s.testBit 13))
              rw [ha0, ha1, ha2]; exact axisDecorExpr4_self i (s.testBit 13)
          · simp only [mid1, hm, ↓reduceIte]; exact .refl _
        have hExp : GenInvTNEq (thetaMArmInc 4) Prem
            (thetaStateExpr 4 (s.testBit 12) (!(s.testBit 13)) mid2)
            (thetaStateExpr 4 (s.testBit 12) (!(s.testBit 13)) (wordArmSpec O t)) := by
          apply thetaStateExpr4_congr; intro i
          by_cases hm : i ∈ (U' \ O) \ dsSet
          · have ⟨hiUO, hiNotDs⟩ := Finset.mem_sdiff.mp hm
            have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hiUO
            have hEq7 : armA i ^^^ armB i = 7 := by
              by_contra hne7; exact hiNotDs (Finset.mem_filter.mpr ⟨hiUO, hne7⟩)
            have hc := wordArm_snk_cases' ⟨armA i, hArmLt s _⟩ ⟨armB i, hArmLt t _⟩ (s.testBit 13)
              (hArm i hiU').1 (hArm i hiU').2.1 (hArm i hiU').2.2
            rcases hc with ⟨hne7, _⟩ | ⟨_, _, _, _, hb0, hb1, hb2⟩
            · exact absurd hEq7 hne7
            · simp only [mid2, hm, ↓reduceIte, wordArmSpec, hiNO, armSpecExpr]
              change GenInvTNEq _ _ (armExpr 4 i (!(s.testBit 13)))
                (axisDecorExpr 4 i ((armB i).testBit 0) ((armB i).testBit 1) ((armB i).testBit 2))
              rw [hb0, hb1, hb2]; exact (axisDecorExpr4_self i (!(s.testBit 13))).symm
          · simp only [mid2, hm, ↓reduceIte]; exact .refl _
        have hSw : GenInvTNEq (thetaMArmInc 4) Prem
            (thetaStateExpr 4 (s.testBit 12) (s.testBit 13) mid1)
            (thetaStateExpr 4 (s.testBit 12) (!(s.testBit 13)) mid2) := by
          refine sinkRecolor_obs (sinkPrem_mem_sep hVT) (fun i hi => midPrem_mem_sep hi)
            hDiff ds (Finset.nodup_toList _) hDsMem
            (s.testBit 12) (s.testBit 13) (!(s.testBit 13)) sF jF mid1 mid2 ?_ ?_ ?_ ?_
          · intro i hiO
            simp [mid1, mid2, wordArmSpec, hiO]
          · intro i hiUO
            have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hiUO
            by_cases hids : i ∈ dsSet
            · have hiDs : i ∈ ds := Finset.mem_toList.mpr hids
              have hni : i ∉ (U' \ O) \ dsSet := fun h => (Finset.mem_sdiff.mp h).2 hids
              have hne7 : armA i ^^^ armB i ≠ 7 := (Finset.mem_filter.mp hids).2
              have hc := wordArm_snk_cases' ⟨armA i, hArmLt s _⟩ ⟨armB i, hArmLt t _⟩ (s.testBit 13)
                (hArm i hiU').1 (hArm i hiU').2.1 (hArm i hiU').2.2
              rcases hc with ⟨_, ha2, _, _, _⟩ | ⟨h7, _⟩
              · simp only [mid1, hni, ↓reduceIte, wordArmSpec, hiNO, rightArmSpec, hiDs, sF, jF]
                change ArmSpec.decor _ _ ((armA i).testBit 2) = _; rw [ha2]
              · exact absurd h7 hne7
            · have hiNotDs : i ∉ ds := fun h => hids (Finset.mem_toList.mp h)
              have hm : i ∈ (U' \ O) \ dsSet := Finset.mem_sdiff.mpr ⟨hiUO, hids⟩
              simp only [mid1, hm, ↓reduceIte, rightArmSpec, hiNotDs]
          · intro i hiUO
            have ⟨hiU', hiNO⟩ := Finset.mem_sdiff.mp hiUO
            by_cases hids : i ∈ dsSet
            · have hiDs : i ∈ ds := Finset.mem_toList.mpr hids
              have hni : i ∉ (U' \ O) \ dsSet := fun h => (Finset.mem_sdiff.mp h).2 hids
              have hne7 : armA i ^^^ armB i ≠ 7 := (Finset.mem_filter.mp hids).2
              have hc := wordArm_snk_cases' ⟨armA i, hArmLt s _⟩ ⟨armB i, hArmLt t _⟩ (s.testBit 13)
                (hArm i hiU').1 (hArm i hiU').2.1 (hArm i hiU').2.2
              rcases hc with ⟨_, _, hb2, h0eq, h1eq⟩ | ⟨h7, _⟩
              · simp only [mid2, hni, ↓reduceIte, wordArmSpec, hiNO, rightArmSpec, hiDs, sF, jF]
                change ArmSpec.decor ((armB i).testBit 0) ((armB i).testBit 1) ((armB i).testBit 2) = _
                rw [hb2, ← h0eq, ← h1eq]
              · exact absurd h7 hne7
            · have hiNotDs : i ∉ ds := fun h => hids (Finset.mem_toList.mp h)
              have hm : i ∈ (U' \ O) \ dsSet := Finset.mem_sdiff.mpr ⟨hiUO, hids⟩
              simp only [mid2, hm, ↓reduceIte, rightArmSpec, hiNotDs]
          · intro i hniU' hiNO
            have hni : i ∉ (U' \ O) \ dsSet := fun h => hniU' (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
            simp only [mid1, mid2, hni, ↓reduceIte, wordArmSpec, hiNO]
            rw [hOutArm i hniU']
        unfold wordStateExpr; rw [h12, h13]
        exact hRed.trans (hSw.trans hExp)
    · have hhubF : (hub == 1 || hub == 2) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h1 => hhubCases (Or.inl h1), fun h2 => hhubCases (Or.inr h2)⟩
      simp [hhubF] at hStep
  · simp [ht] at hStep

/-- **Pure Fixed-Leg `'P'` 3-Letter Word-Path Compiler (with Optional Observed Midpoints `O`):** -/
theorem checkWordPath_genInvTNEq_obs
    {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)} {f g : Nat} {path : List Nat}
    (hS : ∀ U' ∈ maskMenu f, ∃ U ∈ S, U' \ O = U \ O)
    (hT : ∀ V' ∈ maskMenu g, ∃ V ∈ T, V' \ O = V \ O)
    (hPath : checkWordPath f g path = true) :
    GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  let Prem := exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)
  have hAux : ∀ (p : List Nat) (curr : Nat),
      checkWordPathAux f g curr p = true →
      GenInvTNEq (thetaMArmInc 4) Prem (wordStateExpr O curr) (wordStateExpr O 16383) := by
    intro p; induction p with
    | nil =>
      intro curr hp; simp only [checkWordPathAux, beq_iff_eq] at hp; rw [hp]; exact .refl _
    | cons t rest ih =>
      intro curr hp; simp only [checkWordPathAux, Bool.and_eq_true] at hp
      exact (checkWordStep_genInvTNEq_obs hS hT hp.1).trans (ih t hp.2)
  have hStart : GenInvTNEq (thetaMArmInc 4) Prem
      (fullExpr (thetaMArmInc 4) false) (wordStateExpr O 0) := by
    refine (thetaStateExpr4_plain_eq_fullExpr false).symm.trans (thetaStateExpr4_congr fun i => ?_)
    by_cases hiO : i ∈ O
    · simp only [wordArmSpec, hiO, ↓reduceIte]; exact .refl _
    · simp only [wordArmSpec, hiO, ↓reduceIte, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, armSpecExpr]
      exact (axisDecorExpr4_self i false).symm
  have hEnd : GenInvTNEq (thetaMArmInc 4) Prem
      (wordStateExpr O 16383) (fullExpr (thetaMArmInc 4) true) := by
    have hb12 : (16383 : Nat).testBit 12 = true := by decide
    have hb13 : (16383 : Nat).testBit 13 = true := by decide
    have hbArm : ∀ i : Fin 4, (16383 >>> (3 * i.val)) &&& 7 = 7 := by decide
    have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
    unfold wordStateExpr; rw [hb12, hb13]
    refine (thetaStateExpr4_congr fun i => ?_).trans (thetaStateExpr4_plain_eq_fullExpr true)
    by_cases hiO : i ∈ O
    · simp only [wordArmSpec, hiO, ↓reduceIte, armSpecExpr]
      exact observedAxis_lift_endpointSwap i (midPrem_mem_sep hiO) false true
    · simp only [wordArmSpec, hiO, ↓reduceIte, hbArm i, h7, armSpecExpr]
      exact axisDecorExpr4_self i true
  exact hStart.trans ((hAux path 0 hPath).trans hEnd)

/-- **Pure Fixed-Leg `'P'` 3-Letter Word-Path Compiler (No-Midpoint Special Case):** -/
theorem checkWordPath_genInvTNEq {f g : Nat} {path : List Nat}
    (hPath : checkWordPath f g path = true) :
    GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) :=
  checkWordPath_genInvTNEq_obs (S := maskMenu f) (T := maskMenu g) (O := ∅)
    (fun U hU => ⟨U, hU, rfl⟩) (fun V hV => ⟨V, hV, rfl⟩) hPath

/-! ### 1c. `S₄ × ℤ₂` Hypergraph-Isomorphism Transport for `GenInvTNEq` -/

private def theta4PermSite (σ : Equiv.Perm (Fin 4)) : Fin 6 ≃ Fin 6 where
  toFun e := match e with
    | 0 => 0 | 1 => 1
    | 2 => mArmSite (σ 0) | 3 => mArmSite (σ 1) | 4 => mArmSite (σ 2) | 5 => mArmSite (σ 3)
  invFun e := match e with
    | 0 => 0 | 1 => 1
    | 2 => mArmSite (σ.symm 0) | 3 => mArmSite (σ.symm 1) | 4 => mArmSite (σ.symm 2) | 5 => mArmSite (σ.symm 3)
  left_inv e := by
    fin_cases e
    · rfl
    · rfl
    · change (match mArmSite (σ 0) with
        | 0 => 0 | 1 => 1 | 2 => mArmSite (σ.symm 0) | 3 => mArmSite (σ.symm 1)
        | 4 => mArmSite (σ.symm 2) | 5 => mArmSite (σ.symm 3)) = 2
      have h := σ.symm_apply_apply 0; generalize σ 0 = a at h ⊢; fin_cases a <;> simpa [mArmSite] using congrArg mArmSite h
    · change (match mArmSite (σ 1) with
        | 0 => 0 | 1 => 1 | 2 => mArmSite (σ.symm 0) | 3 => mArmSite (σ.symm 1)
        | 4 => mArmSite (σ.symm 2) | 5 => mArmSite (σ.symm 3)) = 3
      have h := σ.symm_apply_apply 1; generalize σ 1 = a at h ⊢; fin_cases a <;> simpa [mArmSite] using congrArg mArmSite h
    · change (match mArmSite (σ 2) with
        | 0 => 0 | 1 => 1 | 2 => mArmSite (σ.symm 0) | 3 => mArmSite (σ.symm 1)
        | 4 => mArmSite (σ.symm 2) | 5 => mArmSite (σ.symm 3)) = 4
      have h := σ.symm_apply_apply 2; generalize σ 2 = a at h ⊢; fin_cases a <;> simpa [mArmSite] using congrArg mArmSite h
    · change (match mArmSite (σ 3) with
        | 0 => 0 | 1 => 1 | 2 => mArmSite (σ.symm 0) | 3 => mArmSite (σ.symm 1)
        | 4 => mArmSite (σ.symm 2) | 5 => mArmSite (σ.symm 3)) = 5
      have h := σ.symm_apply_apply 3; generalize σ 3 = a at h ⊢; fin_cases a <;> simpa [mArmSite] using congrArg mArmSite h
  right_inv e := by
    fin_cases e
    · rfl
    · rfl
    · change (match mArmSite (σ.symm 0) with
        | 0 => 0 | 1 => 1 | 2 => mArmSite (σ 0) | 3 => mArmSite (σ 1)
        | 4 => mArmSite (σ 2) | 5 => mArmSite (σ 3)) = 2
      have h := σ.apply_symm_apply 0; generalize σ.symm 0 = a at h ⊢; fin_cases a <;> simpa [mArmSite] using congrArg mArmSite h
    · change (match mArmSite (σ.symm 1) with
        | 0 => 0 | 1 => 1 | 2 => mArmSite (σ 0) | 3 => mArmSite (σ 1)
        | 4 => mArmSite (σ 2) | 5 => mArmSite (σ 3)) = 3
      have h := σ.apply_symm_apply 1; generalize σ.symm 1 = a at h ⊢; fin_cases a <;> simpa [mArmSite] using congrArg mArmSite h
    · change (match mArmSite (σ.symm 2) with
        | 0 => 0 | 1 => 1 | 2 => mArmSite (σ 0) | 3 => mArmSite (σ 1)
        | 4 => mArmSite (σ 2) | 5 => mArmSite (σ 3)) = 4
      have h := σ.apply_symm_apply 2; generalize σ.symm 2 = a at h ⊢; fin_cases a <;> simpa [mArmSite] using congrArg mArmSite h
    · change (match mArmSite (σ.symm 3) with
        | 0 => 0 | 1 => 1 | 2 => mArmSite (σ 0) | 3 => mArmSite (σ 1)
        | 4 => mArmSite (σ 2) | 5 => mArmSite (σ 3)) = 5
      have h := σ.apply_symm_apply 3; generalize σ.symm 3 = a at h ⊢; fin_cases a <;> simpa [mArmSite] using congrArg mArmSite h

private def theta4PermLeg (σ : Equiv.Perm (Fin 4)) : (Fin 4 × Bool) ≃ (Fin 4 × Bool) where
  toFun p := (σ p.1, p.2)
  invFun p := (σ.symm p.1, p.2)
  left_inv p := Prod.ext (σ.symm_apply_apply p.1) rfl
  right_inv p := Prod.ext (σ.apply_symm_apply p.1) rfl

private lemma theta4PermSite_arm (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    theta4PermSite σ (mArmSite i) = mArmSite (σ i) := by
  fin_cases i <;> rfl

private lemma theta4Perm_inc (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    thetaMArmInc 4 (theta4PermSite σ e) =
      (thetaMArmInc 4 e).map (theta4PermLeg σ).toEmbedding := by
  fin_cases e
  · change thetaMArmInc 4 0 = (thetaMArmInc 4 0).map _
    ext ⟨i, b⟩
    simp only [mem_thetaMArmInc_zero, Finset.mem_map, Equiv.toEmbedding_apply, theta4PermLeg,
      Equiv.coe_fn_mk, Prod.mk.injEq, Prod.exists]
    exact ⟨fun hb => ⟨σ.symm i, false, rfl, σ.apply_symm_apply i, hb.symm⟩,
           fun ⟨_, _, h, _, h2⟩ => h2.symm.trans h⟩
  · change thetaMArmInc 4 1 = (thetaMArmInc 4 1).map _
    ext ⟨i, b⟩
    simp only [mem_thetaMArmInc_one, Finset.mem_map, Equiv.toEmbedding_apply, theta4PermLeg,
      Equiv.coe_fn_mk, Prod.mk.injEq, Prod.exists]
    exact ⟨fun hb => ⟨σ.symm i, true, rfl, σ.apply_symm_apply i, hb.symm⟩,
           fun ⟨_, _, h, _, h2⟩ => h2.symm.trans h⟩
  · change thetaMArmInc 4 (mArmSite (σ 0)) = (thetaMArmInc 4 (mArmSite 0)).map _
    ext ⟨i, b⟩
    simp only [mem_thetaMArmInc_arm, Finset.mem_map, Equiv.toEmbedding_apply, theta4PermLeg,
      Equiv.coe_fn_mk, Prod.mk.injEq, Prod.exists]
    exact ⟨fun h => ⟨0, b, rfl, h.symm, rfl⟩, fun ⟨_, _, h1, h2, _⟩ => h2.symm.trans (congrArg σ h1)⟩
  · change thetaMArmInc 4 (mArmSite (σ 1)) = (thetaMArmInc 4 (mArmSite 1)).map _
    ext ⟨i, b⟩
    simp only [mem_thetaMArmInc_arm, Finset.mem_map, Equiv.toEmbedding_apply, theta4PermLeg,
      Equiv.coe_fn_mk, Prod.mk.injEq, Prod.exists]
    exact ⟨fun h => ⟨1, b, rfl, h.symm, rfl⟩, fun ⟨_, _, h1, h2, _⟩ => h2.symm.trans (congrArg σ h1)⟩
  · change thetaMArmInc 4 (mArmSite (σ 2)) = (thetaMArmInc 4 (mArmSite 2)).map _
    ext ⟨i, b⟩
    simp only [mem_thetaMArmInc_arm, Finset.mem_map, Equiv.toEmbedding_apply, theta4PermLeg,
      Equiv.coe_fn_mk, Prod.mk.injEq, Prod.exists]
    exact ⟨fun h => ⟨2, b, rfl, h.symm, rfl⟩, fun ⟨_, _, h1, h2, _⟩ => h2.symm.trans (congrArg σ h1)⟩
  · change thetaMArmInc 4 (mArmSite (σ 3)) = (thetaMArmInc 4 (mArmSite 3)).map _
    ext ⟨i, b⟩
    simp only [mem_thetaMArmInc_arm, Finset.mem_map, Equiv.toEmbedding_apply, theta4PermLeg,
      Equiv.coe_fn_mk, Prod.mk.injEq, Prod.exists]
    exact ⟨fun h => ⟨3, b, rfl, h.symm, rfl⟩, fun ⟨_, _, h1, h2, _⟩ => h2.symm.trans (congrArg σ h1)⟩

private lemma bdry_map_iso {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} (eE : E ≃ E) (eL : L ≃ L)
    (hInc : ∀ e, inc (eE e) = (inc e).map eL.toEmbedding) (A : Finset E) :
    (boundaryLegs inc A).map eL.toEmbedding = boundaryLegs inc (A.map eE.toEmbedding) := by
  ext l
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, boundaryLegs, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l₀, ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩, rfl⟩
    refine ⟨⟨eE e₁, ⟨e₁, he₁, rfl⟩, ?_⟩, ⟨eE e₂, ?_, ?_⟩⟩
    · rw [hInc]; exact Finset.mem_map.mpr ⟨l₀, hl₁, rfl⟩
    · rintro ⟨x, hx, hEq⟩; exact he₂ (eE.injective hEq ▸ hx)
    · rw [hInc]; exact Finset.mem_map.mpr ⟨l₀, hl₂, rfl⟩
  · rintro ⟨⟨e₁, ⟨a₁, ha₁, rfl⟩, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
    let a₂ := eE.symm e₂
    have he₂' : e₂ = eE a₂ := (eE.apply_symm_apply e₂).symm
    rw [he₂'] at he₂ hl₂
    rw [hInc] at hl₁ hl₂
    rcases Finset.mem_map.mp hl₁ with ⟨l₀, hl₀₁, rfl⟩
    rcases Finset.mem_map.mp hl₂ with ⟨l₀', hl₀₂, hEqL⟩
    have hlEq : l₀' = l₀ := eL.injective hEqL
    subst hlEq
    exact ⟨l₀', ⟨⟨a₁, ha₁, hl₀₁⟩, ⟨a₂, fun h => he₂ ⟨a₂, h, rfl⟩, hl₀₂⟩⟩, rfl⟩

/-- **Arm-Permutation Transport for 4-Arm Pure `GenInvTNEq`:** -/
theorem fourArm_perm_genInvTNEq (σ : Equiv.Perm (Fin 4))
    {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)}
    (h : GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true)) :
    GenInvTNEq (thetaMArmInc 4)
      (exactPremSet (thetaMArmInc 4)
        (sepHubPremM (S.image (·.image σ)) (T.image (·.image σ)) (O.image σ)))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  refine genInvTNEq_of_iso (theta4PermSite σ) (theta4PermLeg σ) (theta4Perm_inc σ) ?_ h
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
  rw [bdry_map_iso (theta4PermSite σ) (theta4PermLeg σ) (theta4Perm_inc σ) A]
  refine Finset.mem_image.mpr ⟨A.map (theta4PermSite σ).toEmbedding, ?_, rfl⟩
  have hMapArm : ∀ U : Finset (Fin 4),
      (U.image mArmSite).map (theta4PermSite σ).toEmbedding = (U.image σ).image mArmSite := by
    intro U; ext e
    simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨σ i, ⟨i, hi, rfl⟩, (theta4PermSite_arm σ i).symm⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨mArmSite i, ⟨i, hi, rfl⟩, theta4PermSite_arm σ i⟩
  simp only [sepHubPremM, Finset.mem_union, Finset.mem_image] at hA ⊢
  rcases hA with (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨i, hiO, rfl⟩
  · left; left; refine ⟨U.image σ, ⟨U, hU, rfl⟩, ?_⟩
    simp only [sourceScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]; rfl
  · left; right; refine ⟨V.image σ, ⟨V, hV, rfl⟩, ?_⟩
    simp only [sinkScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]; rfl
  · right; refine ⟨σ i, ⟨i, hiO, rfl⟩, ?_⟩
    simp only [Finset.map_singleton, Equiv.toEmbedding_apply, theta4PermSite_arm]

private lemma theta4HubSwap_inc (e : Fin 6) :
    thetaMArmInc 4 (thetaMHubSwapSite 4 e) =
      (thetaMArmInc 4 e).map (thetaMHubSwapLeg 4).toEmbedding := by
  fin_cases e <;> decide

/-- **Hub-Transpose Transport for 4-Arm Pure `GenInvTNEq`:** -/
theorem fourArm_transpose_genInvTNEq
    {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)}
    (h : GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true)) :
    GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM T S O))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  refine genInvTNEq_of_iso (thetaMHubSwapSite 4) (thetaMHubSwapLeg 4) theta4HubSwap_inc ?_ h
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
  rw [bdry_map_iso (thetaMHubSwapSite 4) (thetaMHubSwapLeg 4) theta4HubSwap_inc A]
  refine Finset.mem_image.mpr ⟨A.map (thetaMHubSwapSite 4).toEmbedding, ?_, rfl⟩
  have hSwapArm : ∀ i : Fin 4, thetaMHubSwapSite 4 (mArmSite i) = mArmSite i := by
    intro i; fin_cases i <;> decide
  have hMapArm : ∀ U : Finset (Fin 4),
      (U.image mArmSite).map (thetaMHubSwapSite 4).toEmbedding = U.image mArmSite := by
    intro U; ext e
    simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (hSwapArm i).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨mArmSite i, ⟨i, hi, rfl⟩, hSwapArm i⟩
  simp only [sepHubPremM, Finset.mem_union, Finset.mem_image] at hA ⊢
  rcases hA with (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨i, hiO, rfl⟩
  · left; right; refine ⟨U, hU, ?_⟩
    simp only [sourceScope, sinkScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]
    have h01 : thetaMHubSwapSite 4 0 = 1 := by decide
    rw [h01]
  · left; left; refine ⟨V, hV, ?_⟩
    simp only [sourceScope, sinkScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]
    have h10 : thetaMHubSwapSite 4 1 = 0 := by decide
    rw [h10]
  · right; refine ⟨i, hiO, ?_⟩
    simp only [Finset.map_singleton, Equiv.toEmbedding_apply, hSwapArm]

/-- **Combined `S₄ × ℤ₂` Orbit Transport for 4-Arm Pure `GenInvTNEq`:** -/
theorem fourArm_orbit_genInvTNEq (σ : Equiv.Perm (Fin 4)) (sw : Bool)
    {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)}
    (h : GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true)) :
    GenInvTNEq (thetaMArmInc 4)
      (exactPremSet (thetaMArmInc 4)
        (if sw then sepHubPremM (T.image (·.image σ)) (S.image (·.image σ)) (O.image σ)
         else sepHubPremM (S.image (·.image σ)) (T.image (·.image σ)) (O.image σ)))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  cases sw
  · exact fourArm_perm_genInvTNEq σ h
  · exact fourArm_perm_genInvTNEq σ (fourArm_transpose_genInvTNEq h)

/-! ### 1d. Exhaustive `2^32` Border Coverage Carrying Explicit Positive Paths (`HasPosPath`) -/

/-- Existence of a symmetry-transported positive border path (`'F'` or `'P'`) whose premises are
contained in `fourArmPrem f g`. -/
def HasPosPath (f g : Nat) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (sw : Bool) (f₀ g₀ : Nat) (path : List Nat),
    (checkFlipPath f₀ g₀ path = true ∨ checkWordPath f₀ g₀ path = true) ∧
    (if sw then fourArmPrem (permMenu σ g₀) (permMenu σ f₀)
     else fourArmPrem (permMenu σ f₀) (permMenu σ g₀)) ⊆ fourArmPrem f g

/-- 32-bit packed version of `HasPosPath`. -/
def HasPosPath32 (x : Nat) : Prop :=
  HasPosPath (x &&& 65535) (x >>> 16)

/-- Combined `2^32` dichotomy predicate: either an explicit positive border path or a width-`≤ 2`
separating twin over both `ℝ` and `ℂ`. -/
def PureOrNeg32 (x : Nat) : Prop :=
  HasPosPath32 x ∨ NegSep x

private def IntervalPureOrNeg (lo hi : Nat) : Prop :=
  ∀ x : Nat, x < 2 ^ 32 → (lo &&& x) = lo → (x &&& hi) = x → PureOrNeg32 x

private lemma genBit_lt' : ∀ (g : SymGen) (k : Fin 32), genBit g k.val < 32 := by
  intro g; cases g <;> decide

private lemma genBit_invol' : ∀ (g : SymGen) (k : Fin 32), genBit g (genBit g k.val) = k.val := by
  intro g; cases g <;> decide

private lemma testBit_twiddle' (c0 c1 c2 sh : Nat) (f : Nat → Nat)
    (hSpec : ∀ k : Fin 32,
      (c0.testBit k.val = true ∧ (decide (sh ≤ k.val) && c1.testBit (k.val - sh)) = false ∧
        c2.testBit (k.val + sh) = false ∧ f k.val = k.val) ∨
      (c0.testBit k.val = false ∧ (decide (sh ≤ k.val) && c1.testBit (k.val - sh)) = true ∧
        c2.testBit (k.val + sh) = false ∧ f k.val = k.val - sh) ∨
      (c0.testBit k.val = false ∧ (decide (sh ≤ k.val) && c1.testBit (k.val - sh)) = false ∧
        c2.testBit (k.val + sh) = true ∧ f k.val = k.val + sh))
    (x : Nat) (k : Fin 32) :
    ((x &&& c0) ||| ((x &&& c1) <<< sh) ||| ((x &&& c2) >>> sh)).testBit k.val = x.testBit (f k.val) := by
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, Nat.add_comm sh k.val]
  rcases hSpec k with ⟨h0, h1, h2, hf⟩ | ⟨h0, h1, h2, hf⟩ | ⟨h0, h1, h2, hf⟩
  · have hsh : (decide (sh ≤ k.val) && (x.testBit (k.val - sh) && c1.testBit (k.val - sh))) = false := by
      cases hc : decide (sh ≤ k.val) <;> cases h1c : c1.testBit (k.val - sh) <;> simp_all
    rw [h0, h2, hsh, hf]; simp
  · have hsh : (decide (sh ≤ k.val) && (x.testBit (k.val - sh) && c1.testBit (k.val - sh))) =
        x.testBit (k.val - sh) := by
      cases hc : decide (sh ≤ k.val) <;> cases h1c : c1.testBit (k.val - sh) <;> simp_all
    rw [h0, h2, hsh, hf]; simp
  · have hsh : (decide (sh ≤ k.val) && (x.testBit (k.val - sh) && c1.testBit (k.val - sh))) = false := by
      cases hc : decide (sh ≤ k.val) <;> cases h1c : c1.testBit (k.val - sh) <;> simp_all
    rw [h0, h2, hsh, hf]; simp

private lemma tw_s01 : ∀ k : Fin 32,
    ((0x99999999 : Nat).testBit k.val = true ∧
      (decide (1 ≤ k.val) && (0x22222222 : Nat).testBit (k.val - 1)) = false ∧
      (0x44444444 : Nat).testBit (k.val + 1) = false ∧ s01Bit k.val = k.val) ∨
    ((0x99999999 : Nat).testBit k.val = false ∧
      (decide (1 ≤ k.val) && (0x22222222 : Nat).testBit (k.val - 1)) = true ∧
      (0x44444444 : Nat).testBit (k.val + 1) = false ∧ s01Bit k.val = k.val - 1) ∨
    ((0x99999999 : Nat).testBit k.val = false ∧
      (decide (1 ≤ k.val) && (0x22222222 : Nat).testBit (k.val - 1)) = false ∧
      (0x44444444 : Nat).testBit (k.val + 1) = true ∧ s01Bit k.val = k.val + 1) := by decide

private lemma tw_s12 : ∀ k : Fin 32,
    ((0xC3C3C3C3 : Nat).testBit k.val = true ∧
      (decide (2 ≤ k.val) && (0x0C0C0C0C : Nat).testBit (k.val - 2)) = false ∧
      (0x30303030 : Nat).testBit (k.val + 2) = false ∧ s12Bit k.val = k.val) ∨
    ((0xC3C3C3C3 : Nat).testBit k.val = false ∧
      (decide (2 ≤ k.val) && (0x0C0C0C0C : Nat).testBit (k.val - 2)) = true ∧
      (0x30303030 : Nat).testBit (k.val + 2) = false ∧ s12Bit k.val = k.val - 2) ∨
    ((0xC3C3C3C3 : Nat).testBit k.val = false ∧
      (decide (2 ≤ k.val) && (0x0C0C0C0C : Nat).testBit (k.val - 2)) = false ∧
      (0x30303030 : Nat).testBit (k.val + 2) = true ∧ s12Bit k.val = k.val + 2) := by decide

private lemma tw_s23 : ∀ k : Fin 32,
    ((0xF00FF00F : Nat).testBit k.val = true ∧
      (decide (4 ≤ k.val) && (0x00F000F0 : Nat).testBit (k.val - 4)) = false ∧
      (0x0F000F00 : Nat).testBit (k.val + 4) = false ∧ s23Bit k.val = k.val) ∨
    ((0xF00FF00F : Nat).testBit k.val = false ∧
      (decide (4 ≤ k.val) && (0x00F000F0 : Nat).testBit (k.val - 4)) = true ∧
      (0x0F000F00 : Nat).testBit (k.val + 4) = false ∧ s23Bit k.val = k.val - 4) ∨
    ((0xF00FF00F : Nat).testBit k.val = false ∧
      (decide (4 ≤ k.val) && (0x00F000F0 : Nat).testBit (k.val - 4)) = false ∧
      (0x0F000F00 : Nat).testBit (k.val + 4) = true ∧ s23Bit k.val = k.val + 4) := by decide

private lemma applyGen_lt' (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) : applyGen g x < 2 ^ 32 := by
  have hAnd : ∀ a b, a &&& b ≤ b := fun _ _ => Nat.and_le_right
  cases g
  · unfold applyGen gS01
    refine Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) ?_ ?_) ?_
    · have := hAnd x 0x99999999; omega
    · rw [Nat.shiftLeft_eq]; have := hAnd x 0x22222222; omega
    · rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self (x &&& 0x44444444) (2 ^ 1); have := hAnd x 0x44444444; omega
  · unfold applyGen gS12
    refine Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) ?_ ?_) ?_
    · have := hAnd x 0xC3C3C3C3; omega
    · rw [Nat.shiftLeft_eq]; have := hAnd x 0x0C0C0C0C; omega
    · rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self (x &&& 0x30303030) (2 ^ 2); have := hAnd x 0x30303030; omega
  · unfold applyGen gS23
    refine Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) ?_ ?_) ?_
    · have := hAnd x 0xF00FF00F; omega
    · rw [Nat.shiftLeft_eq]; have := hAnd x 0x00F000F0; omega
    · rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self (x &&& 0x0F000F00) (2 ^ 4); have := hAnd x 0x0F000F00; omega
  · unfold applyGen gSwap
    refine Nat.or_lt_two_pow (n := 32) ?_ ?_
    · rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self x (2 ^ 16); omega
    · rw [Nat.shiftLeft_eq]; have := hAnd x 0xFFFF; omega

private lemma testBit_applyGen' (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) (k : Nat) :
    (applyGen g x).testBit k = if k < 32 then x.testBit (genBit g k) else false := by
  by_cases hk : k < 32
  · simp only [hk, ↓reduceIte]
    cases g
    · exact testBit_twiddle' _ _ _ 1 s01Bit tw_s01 x ⟨k, hk⟩
    · exact testBit_twiddle' _ _ _ 2 s12Bit tw_s12 x ⟨k, hk⟩
    · exact testBit_twiddle' _ _ _ 4 s23Bit tw_s23 x ⟨k, hk⟩
    · unfold applyGen gSwap genBit swapBit
      rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and]
      have hSwapCases : ∀ j : Fin 32,
          (j.val < 16 ∧ j.val ^^^ 16 = 16 + j.val) ∨
          (16 ≤ j.val ∧ (0xFFFF : Nat).testBit (j.val - 16) = true ∧ j.val ^^^ 16 = j.val - 16) := by decide
      rcases hSwapCases ⟨k, hk⟩ with ⟨h16, hxor⟩ | ⟨h16, hff, hxor⟩
      · dsimp only at h16 hxor
        have hnot : ¬ (16 ≤ k) := by omega
        simp [hnot, hxor]
      · dsimp only at h16 hff hxor
        have hhi : x.testBit (16 + k) = false := testBit_eq_false_of_lt_two_pow (n := 32) hx (by omega)
        simp [h16, hff, hhi, hxor]
  · simp only [hk, ↓reduceIte]
    exact testBit_eq_false_of_lt_two_pow (n := 32) (applyGen_lt' g hx) (by omega)

private lemma applyGen_invol' (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    applyGen g (applyGen g x) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_applyGen' g (applyGen_lt' g hx) k]
  by_cases hk : k < 32
  · simp only [hk, ↓reduceIte, testBit_applyGen' g hx (genBit g k), genBit_lt' g ⟨k, hk⟩, genBit_invol' g ⟨k, hk⟩]
  · simp only [hk, ↓reduceIte]
    exact (testBit_eq_false_of_lt_two_pow (n := 32) hx (by omega)).symm

private lemma applyGen_and' (g : SymGen) {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    applyGen g (x &&& y) = applyGen g x &&& applyGen g y := by
  have hxy : x &&& y < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hx
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, testBit_applyGen' g hxy k, testBit_applyGen' g hx k, testBit_applyGen' g hy k]
  by_cases hk : k < 32 <;> simp [hk, Nat.testBit_and]

private lemma applyGen_zero' (g : SymGen) : applyGen g 0 = 0 := by cases g <;> decide

private lemma applyGen_fourArmPrem_perm (g : SymGen) (σ : Equiv.Perm (Fin 4))
    (hInv : ∀ i, σ (σ i) = i)
    (hLo : ∀ j : Fin 16, genBit g j.val = permArmMask σ j.val)
    (hHi : ∀ j : Fin 16, genBit g (16 + j.val) = 16 + permArmMask σ j.val)
    {x : Nat} (hx : x < 2 ^ 32) :
    fourArmPrem ((applyGen g x) &&& 65535) ((applyGen g x) >>> 16) =
      fourArmPrem (permMenu σ (x &&& 65535)) (permMenu σ (x >>> 16)) := by
  have h16 : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
  have hSwapM : ∀ f U, U ∈ maskMenu (permMenu σ f) ↔ f.testBit (permArmMask σ (fin4ToNat U)) = true := by
    intro f U; rw [maskMenu_permMenu, Finset.mem_image]
    constructor
    · rintro ⟨V, hV, rfl⟩
      rw [mem_maskMenu_iff] at hV
      have hEq : (V.image σ).image σ = V := by
        ext i; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ => by rw [hInv] at h; rwa [← h], fun hi => ⟨σ i, ⟨i, hi, rfl⟩, hInv i⟩⟩
      rw [permArmMask_fin4ToNat, hEq]; exact hV
    · intro hf
      refine ⟨U.image σ, ?_, ?_⟩
      · rw [mem_maskMenu_iff, ← permArmMask_fin4ToNat]; exact hf
      · ext i; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ => by rw [hInv] at h; rwa [← h], fun hi => ⟨σ i, ⟨i, hi, rfl⟩, hInv i⟩⟩
  have hL : maskMenu ((applyGen g x) &&& 65535) = maskMenu (permMenu σ (x &&& 65535)) := by
    ext U; rw [mem_maskMenu_iff, hSwapM]
    have hlt := fin4ToNat_lt U; have hplt := permArmMask_lt σ (fin4ToNat U)
    rw [Nat.testBit_and, h16 ⟨_, hlt⟩, Bool.and_true, testBit_applyGen' g hx (fin4ToNat U)]
    have h32 : fin4ToNat U < 32 := by omega
    simp only [h32, ↓reduceIte, hLo ⟨_, hlt⟩, Nat.testBit_and, h16 ⟨_, hplt⟩, Bool.and_true]
  have hR : maskMenu ((applyGen g x) >>> 16) = maskMenu (permMenu σ (x >>> 16)) := by
    ext U; rw [mem_maskMenu_iff, hSwapM]
    have hlt := fin4ToNat_lt U
    rw [Nat.testBit_shiftRight, testBit_applyGen' g hx (16 + fin4ToNat U)]
    have h32 : 16 + fin4ToNat U < 32 := by omega
    simp only [h32, ↓reduceIte, hHi ⟨_, hlt⟩, Nat.testBit_shiftRight]
  simp [fourArmPrem, hL, hR]

private lemma sourceScope_inj {U U' : Finset (Fin 4)}
    (h : sourceScope U = sourceScope U') : U = U' := by
  ext i
  have hm := Finset.ext_iff.mp h (mArmSite i)
  simp only [sourceScope, Finset.mem_insert, Finset.mem_image, mArmSite_ne_zero, false_or,
    mArmSite_injective.eq_iff, exists_eq_right] at hm
  exact hm

private lemma sinkScope_inj {V V' : Finset (Fin 4)}
    (h : sinkScope V = sinkScope V') : V = V' := by
  ext i
  have hm := Finset.ext_iff.mp h (mArmSite i)
  simp only [sinkScope, Finset.mem_insert, Finset.mem_image, mArmSite_ne_one, false_or,
    mArmSite_injective.eq_iff, exists_eq_right] at hm
  exact hm

private lemma sourceScope_ne_sinkScope (U V : Finset (Fin 4)) :
    sourceScope U ≠ sinkScope V := by
  intro hEq
  have h0 := Finset.ext_iff.mp hEq 0
  simp only [sourceScope, sinkScope, Finset.mem_insert, Finset.mem_image, true_or] at h0
  rcases h0.mp trivial with h1 | ⟨i, _, hi⟩
  · exact absurd h1 (by decide)
  · exact absurd hi (mArmSite_ne_zero i)

private lemma sepHubPremM_empty_subset_iff {A B C D : Finset (Finset (Fin 4))} :
    sepHubPremM A B ∅ ⊆ sepHubPremM C D ∅ ↔ A ⊆ C ∧ B ⊆ D := by
  constructor
  · intro hAB
    refine ⟨fun U hU => ?_, fun V hV => ?_⟩
    · have hIn := hAB (by simp only [sepHubPremM, Finset.image_empty, Finset.union_empty,
        Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨U, hU, rfl⟩)
      simp only [sepHubPremM, Finset.image_empty, Finset.union_empty, Finset.mem_union,
        Finset.mem_image] at hIn
      rcases hIn with ⟨U', hU', hEq⟩ | ⟨V', _, hEq⟩
      · exact (sourceScope_inj hEq) ▸ hU'
      · exact absurd hEq.symm (sourceScope_ne_sinkScope U V')
    · have hIn := hAB (by simp only [sepHubPremM, Finset.image_empty, Finset.union_empty,
        Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨V, hV, rfl⟩)
      simp only [sepHubPremM, Finset.image_empty, Finset.union_empty, Finset.mem_union,
        Finset.mem_image] at hIn
      rcases hIn with ⟨U', _, hEq⟩ | ⟨V', hV', hEq⟩
      · exact absurd hEq (sourceScope_ne_sinkScope U' V)
      · exact (sinkScope_inj hEq) ▸ hV'
  · rintro ⟨hAC, hBD⟩ X hX
    simp only [sepHubPremM, Finset.image_empty, Finset.union_empty, Finset.mem_union,
      Finset.mem_image] at hX ⊢
    rcases hX with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
    · exact Or.inl ⟨U, hAC hU, rfl⟩
    · exact Or.inr ⟨V, hBD hV, rfl⟩

private lemma fourArmPrem_perm_subset (τ : Equiv.Perm (Fin 4)) {f₁ g₁ f₂ g₂ : Nat}
    (h : fourArmPrem f₁ g₁ ⊆ fourArmPrem f₂ g₂) :
    fourArmPrem (permMenu τ f₁) (permMenu τ g₁) ⊆ fourArmPrem (permMenu τ f₂) (permMenu τ g₂) := by
  simp only [fourArmPrem, sepHubPremM_empty_subset_iff, maskMenu_permMenu] at h ⊢
  exact ⟨Finset.image_subset_image h.1, Finset.image_subset_image h.2⟩

private lemma fourArmPrem_perm_comp (τ σ : Equiv.Perm (Fin 4)) (f g : Nat) :
    fourArmPrem (permMenu τ (permMenu σ f)) (permMenu τ (permMenu σ g)) =
      fourArmPrem (permMenu (τ * σ) f) (permMenu (τ * σ) g) := by
  have hM : ∀ h : Nat, maskMenu (permMenu τ (permMenu σ h)) = maskMenu (permMenu (τ * σ) h) := fun h => by
    simp only [maskMenu_permMenu]
    ext U; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      refine ⟨V, hV, ?_⟩; ext i; simp only [Finset.mem_image, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨σ j, ⟨j, hj, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨V, hV, rfl⟩
      refine ⟨V.image σ, ⟨V, hV, rfl⟩, ?_⟩; ext i; simp only [Finset.mem_image, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨σ j, ⟨j, hj, rfl⟩, rfl⟩
  simp [fourArmPrem, hM]

private lemma hasPosPath_perm (τ : Equiv.Perm (Fin 4)) {f g : Nat}
    (h : HasPosPath f g) : HasPosPath (permMenu τ f) (permMenu τ g) := by
  rcases h with ⟨σ, sw, f₀, g₀, path, hp, hSub⟩
  refine ⟨τ * σ, sw, f₀, g₀, path, hp, ?_⟩
  cases sw
  · simp only [Bool.false_eq_true, ↓reduceIte] at hSub ⊢
    rw [← fourArmPrem_perm_comp]; exact fourArmPrem_perm_subset τ hSub
  · simp only [↓reduceIte] at hSub ⊢
    rw [← fourArmPrem_perm_comp]; exact fourArmPrem_perm_subset τ hSub

private lemma hasPosPath_swap {f g : Nat} (h : HasPosPath f g) : HasPosPath g f := by
  rcases h with ⟨σ, sw, f₀, g₀, path, hp, hSub⟩
  refine ⟨σ, !sw, f₀, g₀, path, hp, ?_⟩
  cases sw
  · simp only [Bool.false_eq_true, ↓reduceIte, fourArmPrem, sepHubPremM_empty_subset_iff] at hSub
    simp only [Bool.not_false, ↓reduceIte, fourArmPrem, sepHubPremM_empty_subset_iff]
    exact ⟨hSub.2, hSub.1⟩
  · simp only [↓reduceIte, fourArmPrem, sepHubPremM_empty_subset_iff] at hSub
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fourArmPrem, sepHubPremM_empty_subset_iff]
    exact ⟨hSub.2, hSub.1⟩

private lemma hasPosPath_of_fourArmPrem_eq {f₁ g₁ f₂ g₂ : Nat}
    (hEq : fourArmPrem f₁ g₁ = fourArmPrem f₂ g₂) :
    HasPosPath f₁ g₁ ↔ HasPosPath f₂ g₂ := by
  unfold HasPosPath; rw [hEq]

private lemma applyGen_swap_fourArmPrem {y : Nat} (hy : y < 2 ^ 32) :
    fourArmPrem ((applyGen .swap y) &&& 65535) ((applyGen .swap y) >>> 16) =
      fourArmPrem (y >>> 16) (y &&& 65535) := by
  have h16 : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
  have hLo : maskMenu ((applyGen .swap y) &&& 65535) = maskMenu (y >>> 16) := by
    ext U; simp only [mem_maskMenu_iff]
    have hlt := fin4ToNat_lt U
    rw [Nat.testBit_and, h16 ⟨_, hlt⟩, Bool.and_true, testBit_applyGen' .swap hy (fin4ToNat U)]
    have h32 : fin4ToNat U < 32 := by omega
    have hxor : ∀ a : Fin 16, swapBit a.val = 16 + a.val := by decide
    simp [h32, genBit, hxor ⟨_, hlt⟩, Nat.testBit_shiftRight]
  have hHi : maskMenu ((applyGen .swap y) >>> 16) = maskMenu (y &&& 65535) := by
    ext U; simp only [mem_maskMenu_iff]
    have hlt := fin4ToNat_lt U
    rw [Nat.testBit_shiftRight, testBit_applyGen' .swap hy (16 + fin4ToNat U)]
    have h32 : 16 + fin4ToNat U < 32 := by omega
    have hxor : ∀ a : Fin 16, swapBit (16 + a.val) = a.val := by decide
    simp [h32, genBit, hxor ⟨_, hlt⟩, Nat.testBit_and, h16 ⟨_, hlt⟩]
  simp [fourArmPrem, hLo, hHi]

private lemma applyGen_hasPosPath (g : SymGen) {y : Nat} (hy : y < 2 ^ 32)
    (hPos : HasPosPath32 y) : HasPosPath32 (applyGen g y) := by
  cases g
  · have hEq := applyGen_fourArmPrem_perm .s01 (Equiv.swap (0 : Fin 4) 1)
      (fun i => by fin_cases i <;> decide) (by decide) (by decide) hy
    unfold HasPosPath32; rw [hasPosPath_of_fourArmPrem_eq hEq]
    exact hasPosPath_perm (Equiv.swap 0 1) hPos
  · have hEq := applyGen_fourArmPrem_perm .s12 (Equiv.swap (1 : Fin 4) 2)
      (fun i => by fin_cases i <;> decide) (by decide) (by decide) hy
    unfold HasPosPath32; rw [hasPosPath_of_fourArmPrem_eq hEq]
    exact hasPosPath_perm (Equiv.swap 1 2) hPos
  · have hEq := applyGen_fourArmPrem_perm .s23 (Equiv.swap (2 : Fin 4) 3)
      (fun i => by fin_cases i <;> decide) (by decide) (by decide) hy
    unfold HasPosPath32; rw [hasPosPath_of_fourArmPrem_eq hEq]
    exact hasPosPath_perm (Equiv.swap 2 3) hPos
  · unfold HasPosPath32; rw [hasPosPath_of_fourArmPrem_eq (applyGen_swap_fourArmPrem hy)]
    exact hasPosPath_swap hPos

private lemma applyGen_negSep (g : SymGen) {y : Nat} (hy : y < 2 ^ 32)
    (hNeg : NegSep y) : NegSep (applyGen g y) := by
  cases g
  · have hEq := applyGen_fourArmPrem_perm .s01 (Equiv.swap (0 : Fin 4) 1)
      (fun i => by fin_cases i <;> decide) (by decide) (by decide) hy
    unfold NegSep; rw [hEq]
    exact ⟨(fourArm_perm_twinLE_iff (Equiv.swap 0 1) _ _ 2).mp hNeg.1,
           (fourArm_perm_twinLE_iff (Equiv.swap 0 1) _ _ 2).mp hNeg.2⟩
  · have hEq := applyGen_fourArmPrem_perm .s12 (Equiv.swap (1 : Fin 4) 2)
      (fun i => by fin_cases i <;> decide) (by decide) (by decide) hy
    unfold NegSep; rw [hEq]
    exact ⟨(fourArm_perm_twinLE_iff (Equiv.swap 1 2) _ _ 2).mp hNeg.1,
           (fourArm_perm_twinLE_iff (Equiv.swap 1 2) _ _ 2).mp hNeg.2⟩
  · have hEq := applyGen_fourArmPrem_perm .s23 (Equiv.swap (2 : Fin 4) 3)
      (fun i => by fin_cases i <;> decide) (by decide) (by decide) hy
    unfold NegSep; rw [hEq]
    exact ⟨(fourArm_perm_twinLE_iff (Equiv.swap 2 3) _ _ 2).mp hNeg.1,
           (fourArm_perm_twinLE_iff (Equiv.swap 2 3) _ _ 2).mp hNeg.2⟩
  · unfold NegSep; rw [applyGen_swap_fourArmPrem hy]
    exact ⟨(fourArm_transpose_twinLE_iff _ _ 2).mp hNeg.1,
           (fourArm_transpose_twinLE_iff _ _ 2).mp hNeg.2⟩

private lemma applyGen_pureOrNeg_iff (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    PureOrNeg32 (applyGen g x) ↔ PureOrNeg32 x := by
  have hFwd : ∀ {y : Nat}, y < 2 ^ 32 → PureOrNeg32 y → PureOrNeg32 (applyGen g y) :=
    fun hy hP => hP.elim (fun h => Or.inl (applyGen_hasPosPath g hy h))
      (fun h => Or.inr (applyGen_negSep g hy h))
  exact ⟨fun h => by simpa [applyGen_invol' g hx] using hFwd (applyGen_lt' g hx) h, hFwd hx⟩

private lemma applyWord_lt' (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    applyWord w x < 2 ^ 32 := by
  induction w generalizing x with
  | nil => exact hx
  | cons g gs ih => exact ih (applyGen_lt' g hx)

private lemma applyWord_hasPosPath (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32)
    (h : HasPosPath32 x) : HasPosPath32 (applyWord w x) := by
  induction w generalizing x with
  | nil => exact h
  | cons g gs ih => exact ih (applyGen_lt' g hx) (applyGen_hasPosPath g hx h)

private lemma applyWord_negSep (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32)
    (h : NegSep x) : NegSep (applyWord w x) := by
  induction w generalizing x with
  | nil => exact h
  | cons g gs ih => exact ih (applyGen_lt' g hx) (applyGen_negSep g hx h)

private lemma applyWord_zero' (w : List SymGen) : applyWord w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons g gs ih => exact (congrArg (applyWord gs) (applyGen_zero' g)).trans ih

private lemma applyWord_reverse_left' (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    applyWord w.reverse (applyWord w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g gs ih =>
    unfold applyWord at ih ⊢
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    rw [ih (applyGen_lt' g hx), applyGen_invol' g hx]

private lemma applyWord_and' (w : List SymGen) {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    applyWord w (x &&& y) = applyWord w x &&& applyWord w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons g gs ih =>
    change applyWord gs (applyGen g (x &&& y)) = applyWord gs (applyGen g x) &&& applyWord gs (applyGen g y)
    rw [applyGen_and' g hx hy]; exact ih (applyGen_lt' g hx) (applyGen_lt' g hy)

private lemma applyWord_pureOrNeg_iff (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    PureOrNeg32 (applyWord w x) ↔ PureOrNeg32 x := by
  induction w generalizing x with
  | nil => exact Iff.rfl
  | cons g gs ih =>
    change PureOrNeg32 (applyWord gs (applyGen g x)) ↔ PureOrNeg32 x
    exact (ih (applyGen_lt' g hx)).trans (applyGen_pureOrNeg_iff g hx)

private lemma pack32_lt' {f g : Nat} (hf : f < 65536) (hg : g < 65536) :
    f ||| (g <<< 16) < 2 ^ 32 := by
  refine Nat.or_lt_two_pow (n := 32) (by omega) ?_; rw [Nat.shiftLeft_eq]; omega

private lemma pack32_lo' {f g : Nat} (hf : f < 65536) : (f ||| (g <<< 16)) &&& 65535 = f := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 16
  · have h65 : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
    have hnot : ¬ (16 ≤ k) := by omega
    simp [hnot, h65 ⟨k, hk⟩]
  · have h65 : (65535 : Nat).testBit k = false :=
      testBit_eq_false_of_lt_two_pow (x := 65535) (n := 16) (by norm_num) (by omega)
    have hf0 : f.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 16) (by omega) (by omega)
    simp [h65, hf0]

private lemma pack32_hi' {f g : Nat} (hf : f < 65536) : (f ||| (g <<< 16)) >>> 16 = g := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hf0 : f.testBit (16 + k) = false := testBit_eq_false_of_lt_two_pow (n := 16) (by omega) (by omega)
  simp [hf0]

private lemma checkPosEntry_hasPosPath {e : Nat × Nat × Bool × List Nat} (h : checkPosEntry e = true) :
    let x := e.1 ||| (e.2.1 <<< 16)
    x < 2 ^ 32 ∧ HasPosPath32 x := by
  rcases e with ⟨f, g, isP, d⟩
  simp only [checkPosEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hf, hg⟩, hcert⟩
  refine ⟨pack32_lt' hf hg, ?_⟩
  unfold HasPosPath32; rw [pack32_lo' hf, pack32_hi' hf]
  refine ⟨1, false, f, g, d, ?_, ?_⟩
  · cases isP
    · exact Or.inl (by simpa using hcert)
    · exact Or.inr (by simpa using hcert)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hId : ∀ m : Nat, maskMenu (permMenu 1 m) = maskMenu m := fun m => by
      rw [maskMenu_permMenu]; ext U; simp
    simp [fourArmPrem, hId]

private lemma checkNegEntry_negSep {e : Nat × Nat × Bool × List Nat} (h : checkNegEntry e = true) :
    let x := e.1 ||| (e.2.1 <<< 16)
    x < 2 ^ 32 ∧ NegSep x := by
  rcases e with ⟨f, g, isC, d⟩
  simp only [checkNegEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hf, hg⟩, hcert⟩
  refine ⟨pack32_lt' hf hg, ?_⟩
  unfold NegSep; rw [pack32_lo' hf, pack32_hi' hf]
  cases isC
  · have hA : checkAtomCert f g d = true := by simpa using hcert
    exact ⟨checkAtomCert_sound hA, checkAtomCert_sound hA⟩
  · have hC : checkCyclicCert f g d = true := by simpa using hcert
    exact ⟨checkCyclicCert_sound_real hC, TwinLE.mono (by omega) (checkCyclicCert_sound_complex hC)⟩

private lemma btree_get_mem_toList' {α : Type} (t : BTree α) (i : Nat) {a : α}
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

private lemma posCert0_ok : posCertChunk0.all checkPosEntry = true := by decide
private lemma posCert1_ok : posCertChunk1.all checkPosEntry = true := by decide
private lemma posCert2_ok : posCertChunk2.all checkPosEntry = true := by decide
private lemma posCert3_ok : posCertChunk3.all checkPosEntry = true := by decide
private lemma posCert4_ok : posCertChunk4.all checkPosEntry = true := by decide
private lemma posCert5_ok : posCertChunk5.all checkPosEntry = true := by decide
private lemma posCert6_ok : posCertChunk6.all checkPosEntry = true := by decide
private lemma posCert7_ok : posCertChunk7.all checkPosEntry = true := by decide
private lemma posCert8_ok : posCertChunk8.all checkPosEntry = true := by decide
private lemma posCert9_ok : posCertChunk9.all checkPosEntry = true := by decide
private lemma posCert10_ok : posCertChunk10.all checkPosEntry = true := by decide
private lemma posCert11_ok : posCertChunk11.all checkPosEntry = true := by decide
private lemma posCert12_ok : posCertChunk12.all checkPosEntry = true := by decide
private lemma posCert13_ok : posCertChunk13.all checkPosEntry = true := by decide
private lemma negCert0_ok : negCertChunk0.all checkNegEntry = true := by decide
private lemma negCert1_ok : negCertChunk1.all checkNegEntry = true := by decide

private def allPosCerts' : List (Nat × Nat × Bool × List Nat) :=
  posCertChunk0 ++ posCertChunk1 ++ posCertChunk2 ++ posCertChunk3 ++
  posCertChunk4 ++ posCertChunk5 ++ posCertChunk6 ++ posCertChunk7 ++
  posCertChunk8 ++ posCertChunk9 ++ posCertChunk10 ++ posCertChunk11 ++
  posCertChunk12 ++ posCertChunk13

private def allNegCerts' : List (Nat × Nat × Bool × List Nat) :=
  negCertChunk0 ++ negCertChunk1

set_option maxRecDepth 4096 in
private lemma posMaskTree_eq_map' :
    posMaskTree.toList = allPosCerts'.map (fun e => e.1 ||| (e.2.1 <<< 16)) := by decide

private lemma negMaskTree_eq_map' :
    negMaskTree.toList = allNegCerts'.map (fun e => e.1 ||| (e.2.1 <<< 16)) := by decide

private lemma posMaskTree_get_hasPosPath {i x : Nat} (h : posMaskTree.get i = some x) :
    x < 2 ^ 32 ∧ HasPosPath32 x := by
  have hMem : x ∈ allPosCerts'.map (fun e => e.1 ||| (e.2.1 <<< 16)) := by
    rw [← posMaskTree_eq_map']; exact btree_get_mem_toList' posMaskTree i h
  rcases List.mem_map.mp hMem with ⟨e, he, rfl⟩
  have hAll : allPosCerts'.all checkPosEntry = true := by
    simp only [allPosCerts', List.all_append, posCert0_ok, posCert1_ok, posCert2_ok,
      posCert3_ok, posCert4_ok, posCert5_ok, posCert6_ok, posCert7_ok, posCert8_ok,
      posCert9_ok, posCert10_ok, posCert11_ok, posCert12_ok, posCert13_ok, Bool.and_self]
  exact checkPosEntry_hasPosPath (List.all_eq_true.mp hAll e he)

private lemma negMaskTree_get_negSep {i x : Nat} (h : negMaskTree.get i = some x) :
    x < 2 ^ 32 ∧ NegSep x := by
  have hMem : x ∈ allNegCerts'.map (fun e => e.1 ||| (e.2.1 <<< 16)) := by
    rw [← negMaskTree_eq_map']; exact btree_get_mem_toList' negMaskTree i h
  rcases List.mem_map.mp hMem with ⟨e, he, rfl⟩
  have hAll : allNegCerts'.all checkNegEntry = true := by
    simp only [allNegCerts', List.all_append, negCert0_ok, negCert1_ok, Bool.and_self]
  exact checkNegEntry_negSep (List.all_eq_true.mp hAll e he)

private lemma bit_sub_trans' {a b c : Nat} (h1 : (a &&& b) = a) (h2 : (b &&& c) = b) :
    (a &&& c) = a := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1k := congrArg (fun n => n.testBit k) h1
  have h2k := congrArg (fun n => n.testBit k) h2
  rw [Nat.testBit_and] at h1k h2k ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all

private lemma bit_clear_sub' {x hi m : Nat} (hx : x < 2 ^ 32)
    (hhi : (x &&& hi) = x) (hzero : (x &&& m) = 0) :
    (x &&& (hi &&& (all32 ^^^ m))) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  have hhk := congrArg (fun n => n.testBit k) hhi
  have hzk := congrArg (fun n => n.testBit k) hzero
  rw [Nat.testBit_and] at hhk hzk
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor]
  by_cases hk : k < 32
  · have ha32 : ∀ j : Fin 32, all32.testBit j.val = true := by decide
    rw [ha32 ⟨k, hk⟩]
    cases hx' : x.testBit k <;> cases hh' : hi.testBit k <;> cases hm' : m.testBit k <;> simp_all
  · have hx0 : x.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 32) hx (by omega)
    simp [hx0]

private lemma bit_set_sub' {lo x b : Nat} (hlo : (lo &&& x) = lo) (hb : x.testBit b = true) :
    ((lo ||| (1 <<< b)) &&& x) = lo ||| (1 <<< b) := by
  apply Nat.eq_of_testBit_eq; intro k
  have hlk := congrArg (fun n => n.testBit k) hlo
  rw [Nat.testBit_and] at hlk
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hbk : b = k
  · subst hbk; simp [hb]
  · have hsh : (decide (b ≤ k) && (1 : Nat).testBit (k - b)) = false := by
      by_cases hle : b ≤ k
      · simp [hle, testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (i := k - b) (by norm_num) (by omega)]
      · simp [hle]
    rw [hsh]; simpa using hlk

private lemma and_one_shiftLeft_ne_zero_iff' {x b : Nat} :
    (x &&& (1 <<< b)) ≠ 0 ↔ x.testBit b = true := by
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

private lemma hasPosPath32_mono {p x : Nat} (hp : (p &&& x) = p) (h : HasPosPath32 p) :
    HasPosPath32 x := by
  have hbit : ∀ k, p.testBit k = true → x.testBit k = true := fun k hk => by
    have h1 := congrArg (fun n => n.testBit k) hp; rw [Nat.testBit_and, hk] at h1; simpa using h1
  rcases h with ⟨σ, sw, f₀, g₀, path, hpath, hSub⟩
  refine ⟨σ, sw, f₀, g₀, path, hpath, hSub.trans (fourArmPrem_subset ?_ ?_)⟩
  · intro j _ htb; rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢; exact ⟨hbit j htb.1, htb.2⟩
  · intro j _ htb; rw [Nat.testBit_shiftRight] at htb ⊢; exact hbit (16 + j) htb

private lemma negSep_anti' {x n : Nat} (hn : (x &&& n) = x) (h : NegSep n) : NegSep x := by
  have hbit : ∀ k, x.testBit k = true → n.testBit k = true := fun k hk => by
    have h1 := congrArg (fun m => m.testBit k) hn; rw [Nat.testBit_and, hk] at h1; simpa using h1
  refine ⟨fourArm_twinLE_anti ?_ ?_ h.1, fourArm_twinLE_anti ?_ ?_ h.2⟩
  all_goals intro j _ htb
  · rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢; exact ⟨hbit j htb.1, htb.2⟩
  · rw [Nat.testBit_shiftRight] at htb ⊢; exact hbit (16 + j) htb
  · rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢; exact ⟨hbit j htb.1, htb.2⟩
  · rw [Nat.testBit_shiftRight] at htb ⊢; exact hbit (16 + j) htb

private lemma checkOrbitSyms_sound' (lo hi b : Nat) :
    ∀ (k accOm : Nat) (rest : List Nat) (om : Nat) (rest0 : List Nat),
      checkOrbitSyms lo hi b k accOm rest = some (om, rest0) →
      ∀ x : Nat, x < 2 ^ 32 → (x &&& om) ≠ 0 →
        (x &&& accOm) ≠ 0 ∨
        ∃ s, applySym s lo = lo ∧ applySym s hi = hi ∧ (x &&& applySym s (1 <<< b)) ≠ 0 := by
  intro k; induction k with
  | zero =>
    intro accOm rest om rest0 h x _ hx
    simp only [checkOrbitSyms, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]; exact Or.inl hx
  | succ k ih =>
    intro accOm rest om rest0 h x hx hne
    cases rest with
    | nil => simp [checkOrbitSyms] at h
    | cons s rs =>
      unfold checkOrbitSyms at h
      by_cases hcond : (s < 48 && applySym s lo == lo && applySym s hi == hi) = true
      · simp only [hcond, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases ih (accOm ||| applySym s (1 <<< b)) rs om rest0 h x hx hne with hAcc | hEx
        · by_cases hA : (x &&& accOm) = 0
          · right; refine ⟨s, hcond.1.2, hcond.2, ?_⟩
            intro hS; apply hAcc; apply Nat.eq_of_testBit_eq; intro j
            have hAj := congrArg (fun n => n.testBit j) hA
            have hSj := congrArg (fun n => n.testBit j) hS
            rw [Nat.testBit_and, Nat.zero_testBit] at hAj hSj
            rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
            cases hx' : x.testBit j <;> cases ha' : accOm.testBit j <;>
              cases hs' : (applySym s (1 <<< b)).testBit j <;> simp_all
          · exact Or.inl hA
        · exact Or.inr hEx
      · simp [Bool.eq_false_iff.mpr hcond] at h

private lemma checkStream_sound_pure (frontBox : Nat → Nat × Nat) (nFront : Nat)
    (hFront : ∀ k, k < nFront → IntervalPureOrNeg (frontBox k).1 (frontBox k).2) :
    ∀ (fuel lo hi : Nat) (stream rest : List Nat),
      lo < 2 ^ 32 → hi < 2 ^ 32 →
      checkStream frontBox nFront fuel lo hi stream = some rest →
      IntervalPureOrNeg lo hi := by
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
        cases hget : posMaskTree.get (arg / 48) with
        | none => rw [hget] at h; simp at h
        | some pm =>
          rw [hget] at h; dsimp only at h
          by_cases hsub : ((applySym (arg % 48) pm &&& lo) == applySym (arg % 48) pm) = true
          · have hsub' : (applySym (arg % 48) pm &&& lo) = applySym (arg % 48) pm := beq_iff_eq.mp hsub
            rcases posMaskTree_get_hasPosPath hget with ⟨hpmLt, hpmPos⟩
            have hpPos : HasPosPath32 (applySym (arg % 48) pm) :=
              applyWord_hasPosPath (symWord (arg % 48)) hpmLt hpmPos
            intro x _ hloX _
            exact Or.inl (hasPosPath32_mono (bit_sub_trans' hsub' hloX) hpPos)
          · simp [Bool.eq_false_iff.mpr hsub] at h
      · simp only [h0, beq_iff_eq, ↓reduceIte] at h
        by_cases h1 : tag = 1
        · simp only [h1, ↓reduceIte] at h
          cases hget : negMaskTree.get (arg / 48) with
          | none => rw [hget] at h; simp at h
          | some nm =>
            rw [hget] at h; dsimp only at h
            by_cases hsub : (hi &&& applySym (arg % 48) nm) = hi
            · rcases negMaskTree_get_negSep hget with ⟨hnmLt, hnmNeg⟩
              have hnNeg : NegSep (applySym (arg % 48) nm) :=
                applyWord_negSep (symWord (arg % 48)) hnmLt hnmNeg
              intro x _ _ hxHi
              exact Or.inr (negSep_anti' (bit_sub_trans' hxHi hsub) hnNeg)
            · simp [hsub] at h
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : tag = 2
          · simp only [h2, ↓reduceIte] at h
            by_cases hb : arg < 32
            · simp only [hb, ↓reduceIte] at h
              cases hc0 : checkStream frontBox nFront fuel lo (hi &&& (all32 ^^^ (1 <<< arg))) rs with
              | none => rw [hc0] at h; simp at h
              | some rs1 =>
                rw [hc0] at h; dsimp only at h
                have hBitLt : 1 <<< arg < 2 ^ 32 := by
                  rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hb
                have hHi0 : hi &&& (all32 ^^^ (1 <<< arg)) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hhi
                have hLo1 : lo ||| (1 <<< arg) < 2 ^ 32 := Nat.or_lt_two_pow (n := 32) hlo hBitLt
                have hCov0 := ih lo _ rs rs1 hlo hHi0 hc0
                have hCov1 := ih _ hi rs1 rest hLo1 hhi h
                intro x hx hloX hxHi
                by_cases htb : x.testBit arg = true
                · exact hCov1 x hx (bit_set_sub' hloX htb) hxHi
                · have hzero : (x &&& (1 <<< arg)) = 0 := by
                    by_contra hne; exact htb (and_one_shiftLeft_ne_zero_iff'.mp hne)
                  exact hCov0 x hx hloX (bit_clear_sub' hx hxHi hzero)
            · simp [hb] at h
          · simp only [h2, ↓reduceIte] at h
            by_cases h3 : tag = 3
            · simp only [h3, ↓reduceIte] at h
              set b := arg % 32
              have hb : b < 32 := Nat.mod_lt arg (by omega)
              have hBitLt : 1 <<< b < 2 ^ 32 := by
                rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hb
              cases horb : checkOrbitSyms lo hi b (arg / 32) (1 <<< b) rs with
              | none => rw [horb] at h; simp at h
              | some pair =>
                rcases pair with ⟨om, rs0⟩
                rw [horb] at h; dsimp only at h
                cases hc0 : checkStream frontBox nFront fuel lo (hi &&& (all32 ^^^ om)) rs0 with
                | none => rw [hc0] at h; simp at h
                | some rs1 =>
                  rw [hc0] at h; dsimp only at h
                  have hHi0 : hi &&& (all32 ^^^ om) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hhi
                  have hLo1 : lo ||| (1 <<< b) < 2 ^ 32 := Nat.or_lt_two_pow (n := 32) hlo hBitLt
                  have hCov0 := ih lo _ rs0 rs1 hlo hHi0 hc0
                  have hCov1 := ih _ hi rs1 rest hLo1 hhi h
                  intro x hx hloX hxHi
                  by_cases hOm0 : (x &&& om) = 0
                  · exact hCov0 x hx hloX (bit_clear_sub' hx hxHi hOm0)
                  · rcases checkOrbitSyms_sound' lo hi b (arg / 32) (1 <<< b) rs om rs0 horb x hx hOm0 with
                      hBase | ⟨s, hSlo, hShi, hSbit⟩
                    · exact hCov1 x hx (bit_set_sub' hloX (and_one_shiftLeft_ne_zero_iff'.mp hBase)) hxHi
                    · set x' := applySymInv s x
                      have hx'Lt : x' < 2 ^ 32 := applyWord_lt' (symWord s).reverse hx
                      have hSloInv : applySymInv s lo = lo := by
                        calc applySymInv s lo = applySymInv s (applySym s lo) := by rw [hSlo]
                          _ = lo := applyWord_reverse_left' (symWord s) hlo
                      have hShiInv : applySymInv s hi = hi := by
                        calc applySymInv s hi = applySymInv s (applySym s hi) := by rw [hShi]
                          _ = hi := applyWord_reverse_left' (symWord s) hhi
                      have hloX' : (lo &&& x') = lo := by
                        rw [← hSloInv]; dsimp only [x', applySymInv]
                        rw [← applyWord_and' (symWord s).reverse hlo hx, hloX]
                      have hx'Hi : (x' &&& hi) = x' := by
                        rw [← hShiInv]; dsimp only [x', applySymInv]
                        rw [← applyWord_and' (symWord s).reverse hx hhi, hxHi]
                      have htb' : x'.testBit b = true := by
                        apply and_one_shiftLeft_ne_zero_iff'.mp; intro h0; apply hSbit
                        have hSymBitLt : applySym s (1 <<< b) < 2 ^ 32 := applyWord_lt' (symWord s) hBitLt
                        have hInvAnd : applySymInv s (x &&& applySym s (1 <<< b)) = x' &&& (1 <<< b) := by
                          dsimp only [x', applySymInv, applySym] at hSymBitLt ⊢
                          rw [applyWord_and' (symWord s).reverse hx hSymBitLt,
                            applyWord_reverse_left' (symWord s) hBitLt]
                        have hInv0 : applySymInv s (x &&& applySym s (1 <<< b)) = 0 := hInvAnd.trans h0
                        have hCancel : applyWord (symWord s) (applyWord (symWord s).reverse
                            (x &&& applySym s (1 <<< b))) = x &&& applySym s (1 <<< b) := by
                          simpa only [List.reverse_reverse] using
                            applyWord_reverse_left' (symWord s).reverse
                              (x := x &&& applySym s (1 <<< b)) (lt_of_le_of_lt Nat.and_le_left hx)
                        rw [← hCancel]
                        change applyWord (symWord s) (applySymInv s (x &&& applySym s (1 <<< b))) = 0
                        rw [hInv0]; exact applyWord_zero' (symWord s)
                      exact (applyWord_pureOrNeg_iff (symWord s).reverse hx).mp
                        (hCov1 x' hx'Lt (bit_set_sub' hloX' htb') hx'Hi)
            · simp only [h3, ↓reduceIte] at h
              by_cases h4 : tag = 4
              · simp only [h4, ↓reduceIte] at h
                by_cases hf : (arg < nFront && frontBox arg == (lo, hi)) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
                  have hC := hFront arg hf.1; rwa [hf.2] at hC
                · simp [Bool.eq_false_iff.mpr hf] at h
              · simp [h4] at h

private lemma covChunk0_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 0).1 (coverBox 0).2 coverChunk0 = some [] := by decide
private lemma covChunk1_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 1).1 (coverBox 1).2 coverChunk1 = some [] := by decide
private lemma covChunk2_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 2).1 (coverBox 2).2 coverChunk2 = some [] := by decide
private lemma covChunk3_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 3).1 (coverBox 3).2 coverChunk3 = some [] := by decide
private lemma covChunk4_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 4).1 (coverBox 4).2 coverChunk4 = some [] := by decide
private lemma covChunk5_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 5).1 (coverBox 5).2 coverChunk5 = some [] := by decide
private lemma covChunk6_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 6).1 (coverBox 6).2 coverChunk6 = some [] := by decide
private lemma covChunk7_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 7).1 (coverBox 7).2 coverChunk7 = some [] := by decide
private lemma covChunk8_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 8).1 (coverBox 8).2 coverChunk8 = some [] := by decide
private lemma covChunk9_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 9).1 (coverBox 9).2 coverChunk9 = some [] := by decide
private lemma covChunk10_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 10).1 (coverBox 10).2 coverChunk10 = some [] := by decide
private lemma covChunk11_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 11).1 (coverBox 11).2 coverChunk11 = some [] := by decide
private lemma covChunk12_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 12).1 (coverBox 12).2 coverChunk12 = some [] := by decide
private lemma covChunk13_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 13).1 (coverBox 13).2 coverChunk13 = some [] := by decide
private lemma covChunk14_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 14).1 (coverBox 14).2 coverChunk14 = some [] := by decide
private lemma covChunk15_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 15).1 (coverBox 15).2 coverChunk15 = some [] := by decide
private lemma covChunk16_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 16).1 (coverBox 16).2 coverChunk16 = some [] := by decide
private lemma covChunk17_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 17).1 (coverBox 17).2 coverChunk17 = some [] := by decide
private lemma covChunk18_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 18).1 (coverBox 18).2 coverChunk18 = some [] := by decide
private lemma covChunk19_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 19).1 (coverBox 19).2 coverChunk19 = some [] := by decide
private lemma covChunk20_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 20).1 (coverBox 20).2 coverChunk20 = some [] := by decide
private lemma covChunk21_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 21).1 (coverBox 21).2 coverChunk21 = some [] := by decide
private lemma covChunk22_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 22).1 (coverBox 22).2 coverChunk22 = some [] := by decide
private lemma covChunk23_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 23).1 (coverBox 23).2 coverChunk23 = some [] := by decide
private lemma covChunk24_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 24).1 (coverBox 24).2 coverChunk24 = some [] := by decide
private lemma covChunk25_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 25).1 (coverBox 25).2 coverChunk25 = some [] := by decide
private lemma covChunk26_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 26).1 (coverBox 26).2 coverChunk26 = some [] := by decide
private lemma covChunk27_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 27).1 (coverBox 27).2 coverChunk27 = some [] := by decide
private lemma covChunk28_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 28).1 (coverBox 28).2 coverChunk28 = some [] := by decide
private lemma covChunk29_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 29).1 (coverBox 29).2 coverChunk29 = some [] := by decide
private lemma covRoot_ok : checkStream coverBox numCoverChunks 64 0 all32 coverRootStream = some [] := by decide
private lemma covBox_lt : ∀ k : Fin 30, (coverBox k.val).1 < 2 ^ 32 ∧ (coverBox k.val).2 < 2 ^ 32 := by decide

private lemma covFront_pureOrNeg (k : Nat) (hk : k < numCoverChunks) :
    IntervalPureOrNeg (coverBox k).1 (coverBox k).2 := by
  have hlt := covBox_lt ⟨k, hk⟩
  have hVac : ∀ j, j < 0 → IntervalPureOrNeg ((fun _ => (0, 0)) j).1 ((fun _ => (0, 0)) j).2 :=
    fun _ hj => absurd hj (Nat.not_lt_zero _)
  match k, hk, hlt with
  | 0, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk0_ok
  | 1, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk1_ok
  | 2, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk2_ok
  | 3, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk3_ok
  | 4, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk4_ok
  | 5, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk5_ok
  | 6, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk6_ok
  | 7, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk7_ok
  | 8, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk8_ok
  | 9, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk9_ok
  | 10, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk10_ok
  | 11, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk11_ok
  | 12, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk12_ok
  | 13, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk13_ok
  | 14, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk14_ok
  | 15, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk15_ok
  | 16, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk16_ok
  | 17, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk17_ok
  | 18, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk18_ok
  | 19, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk19_ok
  | 20, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk20_ok
  | 21, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk21_ok
  | 22, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk22_ok
  | 23, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk23_ok
  | 24, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk24_ok
  | 25, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk25_ok
  | 26, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk26_ok
  | 27, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk27_ok
  | 28, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk28_ok
  | 29, _, hlt => exact checkStream_sound_pure _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 covChunk29_ok
  | _ + 30, hk, _ => exfalso; simp only [numCoverChunks] at hk; omega

/-- **Exhaustive `2^32` Border Coverage with Explicit Positive Paths (`fourArm_all_hasPosPath_or_neg`):**
EVERY 32-bit mask pair `x < 2^32` either carries a symmetry-transported positive border path
(`'F'` or `'P'`) OR admits width-`≤ 2` separating twins over BOTH `ℝ` and `ℂ`! -/
theorem fourArm_all_hasPosPath_or_neg (x : Nat) (hx : x < 2 ^ 32) : PureOrNeg32 x := by
  have hRoot : IntervalPureOrNeg 0 all32 :=
    checkStream_sound_pure coverBox numCoverChunks covFront_pureOrNeg 64 0 all32 coverRootStream []
      (by norm_num) (by decide) covRoot_ok
  apply hRoot x hx (by simp)
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 32
  · have ha32 : ∀ j : Fin 32, all32.testBit j.val = true := by decide
    simp [ha32 ⟨k, hk⟩]
  · have hx0 : x.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 32) hx (by omega)
    simp [hx0]

/-! ### 1e. Diagonal-Slice Midpoint Padding & Complete 4-Arm Separate-Hub Pure Compiler -/

private def PadDom (O : Finset (Fin 4)) (Dom : Fin 4 × Bool → Type) (l : Fin 4 × Bool) : Type :=
  if l.1 ∈ O then PUnit else Dom l

private instance instFintypePadDom (O : Finset (Fin 4)) (Dom : Fin 4 × Bool → Type)
    [∀ l, Fintype (Dom l)] (l : Fin 4 × Bool) : Fintype (PadDom O Dom l) := by
  unfold PadDom; split_ifs <;> infer_instance

private instance instDecidableEqPadDom (O : Finset (Fin 4)) (Dom : Fin 4 × Bool → Type)
    [∀ l, DecidableEq (Dom l)] (l : Fin 4 × Bool) : DecidableEq (PadDom O Dom l) := by
  unfold PadDom; split_ifs <;> infer_instance

/-- **Diagonal-Slice Midpoint Padding Projection (`fourArm_padObs_entailsK`, `18a-syntax-four-arm.md` §3):**
Over EVERY field `K`, if `(S, T, O)` entails on `thetaMArmInc 4`, then the no-midpoint padded suite
`(S.image (· ∪ O), T.image (· \ O), ∅)` (putting dummy arms `O` in all left masks and no right masks)
also entails over `K`! -/
theorem fourArm_padObs_entailsK (K : Type) [Field K]
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4))
    (hEnt : HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))) :
    HyperTNEntailsK K (thetaMArmInc 4)
      (exactPremSet (thetaMArmInc 4) (sepHubPremM (S.image (· ∪ O)) (T.image (· \ O)) ∅)) := by
  classical
  rw [hyperTNEntailsK_exactPremSet_iff] at hEnt ⊢
  intro Dom _ _ T₀ T₁ hPrem
  let slice (s : Bool) (z : ∀ i : ↥O, Dom (i.1, true)) : K :=
    ∑ xC : (∀ i : ↥(Finset.univ \ O), Dom (i.1, false)),
    ∑ yC : (∀ i : ↥(Finset.univ \ O), Dom (i.1, true)),
      (∑ w : (∀ i : ↥O, Dom (i.1, false)),
        thetaSrc (if s then T₁ else T₀)
          (fun i => if h : i ∈ O then w ⟨i, h⟩ else xC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) *
        ∏ i : ↥O, thetaArm (if s then T₁ else T₀) i.1 (w i) (z i)) *
      thetaSnk (if s then T₁ else T₀)
        (fun i => if h : i ∈ O then z ⟨i, h⟩ else yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) *
      ∏ i : ↥(Finset.univ \ O), thetaArm (if s then T₁ else T₀) i.1 (xC i) (yC i)
  have hFullSlice : ∀ s : Bool,
      evalFullTNK (thetaMArmInc 4) (if s then T₁ else T₀) ∅ emptyLegAssign =
        ∑ z : (∀ i : ↥O, Dom (i.1, true)), slice s z := by
    intro s
    let eX : (∀ i : Fin 4, Dom (i, false)) ≃
        ((∀ i : ↥O, Dom (i.1, false)) × (∀ i : ↥(Finset.univ \ O), Dom (i.1, false))) :=
      { toFun := fun x => (fun i => x i.1, fun i => x i.1)
        invFun := fun ⟨w, xC⟩ i => if h : i ∈ O then w ⟨i, h⟩ else xC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun x => funext fun i => by by_cases h : i ∈ O <;> simp [h]
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by simp [i.2])
          (funext fun i => by simp [(Finset.mem_sdiff.mp i.2).2]) }
    let eY : (∀ i : Fin 4, Dom (i, true)) ≃
        ((∀ i : ↥O, Dom (i.1, true)) × (∀ i : ↥(Finset.univ \ O), Dom (i.1, true))) :=
      { toFun := fun y => (fun i => y i.1, fun i => y i.1)
        invFun := fun ⟨z, yC⟩ i => if h : i ∈ O then z ⟨i, h⟩ else yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun y => funext fun i => by by_cases h : i ∈ O <;> simp [h]
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by simp [i.2])
          (funext fun i => by simp [(Finset.mem_sdiff.mp i.2).2]) }
    let eIdx : (↥O ⊕ ↥(Finset.univ \ O)) ≃ Fin 4 :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : i ∈ O then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩; simp [hi]; simp [(Finset.mem_sdiff.mp hi).2]
        right_inv := fun i => by by_cases h : i ∈ O <;> simp [h] }
    rw [evalFullTNK_thetaMArm, ← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext w; arg 2; ext xC
      rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext xC; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro xC _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro yC _
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w _
    have hProd : (∏ i : Fin 4, thetaArm (if s then T₁ else T₀) i (eX.symm (w, xC) i) (eY.symm (z, yC) i)) =
        (∏ i : ↥O, thetaArm (if s then T₁ else T₀) i.1 (w i) (z i)) *
        (∏ i : ↥(Finset.univ \ O), thetaArm (if s then T₁ else T₀) i.1 (xC i) (yC i)) := by
      rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl; intro i _; simp [eIdx, eX, eY, i.2]
      · apply Finset.prod_congr rfl; intro i _; simp [eIdx, eX, eY, (Finset.mem_sdiff.mp i.2).2]
    rw [hProd]; dsimp only [eX, eY, Equiv.coe_fn_symm_mk]; ring
  funext emp
  have hemp : emp = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
  rw [hemp]
  have hL0 := hFullSlice false; simp only [Bool.false_eq_true, ↓reduceIte] at hL0
  have hL1 := hFullSlice true; simp only [↓reduceIte] at hL1
  rw [hL0, hL1]
  apply Finset.sum_congr rfl; intro z₀ _
  let toDom {i : Fin 4} {b : Bool} (hno : i ∉ O) (v : PadDom O Dom (i, b)) : Dom (i, b) :=
    cast (by unfold PadDom; simp [hno]) v
  let ofDom {i : Fin 4} {b : Bool} (hno : i ∉ O) (v : Dom (i, b)) : PadDom O Dom (i, b) :=
    cast (by unfold PadDom; simp [hno]) v
  let srcStar (s : Bool) (x : ∀ i : Fin 4, PadDom O Dom (i, false)) : K :=
    ∑ w : (∀ i : ↥O, Dom (i.1, false)),
      thetaSrc (if s then T₁ else T₀)
        (fun i => if h : i ∈ O then w ⟨i, h⟩ else toDom h (x i)) *
      ∏ i : ↥O, thetaArm (if s then T₁ else T₀) i.1 (w i) (z₀ i)
  let snkStar (s : Bool) (y : ∀ i : Fin 4, PadDom O Dom (i, true)) : K :=
    thetaSnk (if s then T₁ else T₀)
      (fun i => if h : i ∈ O then z₀ ⟨i, h⟩ else toDom h (y i))
  let armStar (s : Bool) (i : Fin 4) (a : PadDom O Dom (i, false)) (b : PadDom O Dom (i, true)) : K :=
    if h : i ∈ O then 1 else thetaArm (if s then T₁ else T₀) i (toDom h a) (toDom h b)
  let TS (s : Bool) := mkThetaTN (srcStar s) (snkStar s) (armStar s)
  have hPremStar : ∀ A ∈ sepHubPremM S T O,
      evalSubTNK (thetaMArmInc 4) (TS false) A (boundaryLegs (thetaMArmInc 4) A) =
      evalSubTNK (thetaMArmInc 4) (TS true) A (boundaryLegs (thetaMArmInc 4) A) := by
    intro A hA
    simp only [sepHubPremM, Finset.mem_union, Finset.mem_image] at hA
    rcases hA with (⟨U, hUS, rfl⟩ | ⟨V, hVT, rfl⟩) | ⟨i, hiO, rfl⟩
    · funext bStar
      have hEvalS : ∀ s : Bool,
          evalSubTNK (thetaMArmInc 4) (TS s) (sourceScope U) (boundaryLegs (thetaMArmInc 4) (sourceScope U)) bStar =
          evalSubTNK (thetaMArmInc 4) (if s then T₁ else T₀) (sourceScope (U ∪ O))
            (boundaryLegs (thetaMArmInc 4) (sourceScope (U ∪ O)))
            (fun l => match hl : l.1.2 with
              | false =>
                have hni : l.1.1 ∉ U ∪ O := by
                  have hb := (mem_boundaryLegs_sourceScope (U ∪ O) l.1).mp l.2
                  rw [hl] at hb; by_contra hm; simp [hm] at hb
                have hno : l.1.1 ∉ O := fun h => hni (Finset.mem_union_right U h)
                have hnu : l.1.1 ∉ U := fun h => hni (Finset.mem_union_left O h)
                have hEq : (l.1.1, false) = l.1 := Prod.ext rfl hl.symm
                hEq ▸ toDom hno (bStar ⟨(l.1.1, false), (mem_boundaryLegs_sourceScope U _).mpr (by simp [hnu])⟩)
              | true =>
                have hiUO : l.1.1 ∈ U ∪ O := by
                  have hb := (mem_boundaryLegs_sourceScope (U ∪ O) l.1).mp l.2
                  rw [hl] at hb; simpa using hb
                have hEq : (l.1.1, true) = l.1 := Prod.ext rfl hl.symm
                hEq ▸ if hO : l.1.1 ∈ O then z₀ ⟨l.1.1, hO⟩
                  else toDom hO (bStar ⟨(l.1.1, true), (mem_boundaryLegs_sourceScope U _).mpr
                    (by simp [(Finset.mem_union.mp hiUO).resolve_right hO])⟩)) := by
        intro s
        rw [evalSubTNK_thetaMArm_sourceScope, evalSubTNK_thetaMArm_sourceScope]
        let eU : (∀ i : ↥U, PadDom O Dom (i.1, false)) ≃ (∀ i : ↥(U \ O), Dom (i.1, false)) :=
          { toFun := fun xU i => toDom (Finset.mem_sdiff.mp i.2).2 (xU ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
            invFun := fun xD i => if hO : i.1 ∈ O then cast (by unfold PadDom; simp [hO]) PUnit.unit
              else ofDom hO (xD ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hO⟩⟩)
            left_inv := fun xU => funext fun ⟨i, hi⟩ => by
              by_cases hO : i ∈ O
              · simp only [hO, ↓reduceDIte]
                have hCast : PadDom O Dom (i, false) = PUnit := by unfold PadDom; simp [hO]
                exact (Equiv.cast hCast).injective (Subsingleton.elim _ _)
              · simp [hO, ofDom, toDom]
            right_inv := fun xD => funext fun ⟨i, hi⟩ => by
              have hno := (Finset.mem_sdiff.mp hi).2; simp [hno, ofDom, toDom] }
        let eUO : ((∀ i : ↥(U \ O), Dom (i.1, false)) × (∀ i : ↥O, Dom (i.1, false))) ≃
            (∀ i : ↥(U ∪ O), Dom (i.1, false)) :=
          { toFun := fun ⟨xD, w⟩ i => if hO : i.1 ∈ O then w ⟨i.1, hO⟩
              else xD ⟨i.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp i.2).resolve_right hO, hO⟩⟩
            invFun := fun xUO => (fun i => xUO ⟨i.1, Finset.mem_union_left O (Finset.mem_sdiff.mp i.2).1⟩,
              fun i => xUO ⟨i.1, Finset.mem_union_right U i.2⟩)
            left_inv := fun ⟨_, _⟩ => Prod.ext
              (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2])
              (funext fun ⟨i, hi⟩ => by simp [hi])
            right_inv := fun xUO => funext fun ⟨i, hi⟩ => by by_cases hO : i ∈ O <;> simp [hO] }
        rw [← Equiv.sum_comp eU.symm, ← Equiv.sum_comp eUO, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xD _
        rw [thetaSrc_mkThetaTN]; dsimp only [srcStar]; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro w _
        have hSrcEq :
            (fun i : Fin 4 => if h : i ∈ O then w ⟨i, h⟩
              else toDom h (if hU : i ∈ U then eU.symm xD ⟨i, hU⟩
                else bStar ⟨(i, false), (mem_boundaryLegs_sourceScope U _).mpr (by simp [hU])⟩)) =
            (fun i : Fin 4 => if h : i ∈ U ∪ O then eUO (xD, w) ⟨i, h⟩
              else toDom (fun hO => h (Finset.mem_union_right U hO))
                (bStar ⟨(i, false), (mem_boundaryLegs_sourceScope U _).mpr
                  (by simp; exact fun hU => h (Finset.mem_union_left O hU))⟩)) := by
          funext i; by_cases hO : i ∈ O
          · simp [hO, eUO]
          · by_cases hU : i ∈ U
            · simp [hO, hU, eU, eUO, toDom, ofDom]
            · simp [hO, hU]
        let eP : (↥(U \ O) ⊕ ↥O) ≃ ↥(U ∪ O) :=
          { toFun := fun s => match s with
              | Sum.inl i => ⟨i.1, Finset.mem_union_left O (Finset.mem_sdiff.mp i.2).1⟩
              | Sum.inr i => ⟨i.1, Finset.mem_union_right U i.2⟩
            invFun := fun i => if hO : i.1 ∈ O then Sum.inr ⟨i.1, hO⟩
              else Sum.inl ⟨i.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp i.2).resolve_right hO, hO⟩⟩
            left_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩; simp [(Finset.mem_sdiff.mp hi).2]; simp [hi]
            right_inv := fun ⟨i, hi⟩ => by by_cases hO : i ∈ O <;> simp [hO] }
        have hArmU : (∏ i : ↥U, thetaArm (TS s) i.1 (eU.symm xD i)
            (bStar ⟨(i.1, true), (mem_boundaryLegs_sourceScope U _).mpr (by simp [i.2])⟩)) =
            ∏ i : ↥(U \ O), thetaArm (if s then T₁ else T₀) i.1 (xD i)
              (toDom (Finset.mem_sdiff.mp i.2).2
                (bStar ⟨(i.1, true), (mem_boundaryLegs_sourceScope U _).mpr (by simp [(Finset.mem_sdiff.mp i.2).1])⟩)) := by
          let eSplitU : (↥(U \ O) ⊕ ↥(U ∩ O)) ≃ ↥U :=
            { toFun := fun s => match s with
                | Sum.inl i => ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩
                | Sum.inr i => ⟨i.1, (Finset.mem_inter.mp i.2).1⟩
              invFun := fun i => if hO : i.1 ∈ O then Sum.inr ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hO⟩⟩
                else Sum.inl ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hO⟩⟩
              left_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩; simp [(Finset.mem_sdiff.mp hi).2]; simp [(Finset.mem_inter.mp hi).2]
              right_inv := fun ⟨i, hi⟩ => by by_cases hO : i ∈ O <;> simp [hO] }
          rw [← Equiv.prod_comp eSplitU, Fintype.prod_sum_type]
          have hOne : (∏ i : ↥(U ∩ O), thetaArm (TS s) (eSplitU (Sum.inr i)).1 (eU.symm xD (eSplitU (Sum.inr i)))
              (bStar ⟨((eSplitU (Sum.inr i)).1, true), (mem_boundaryLegs_sourceScope U _).mpr (by simp [(eSplitU (Sum.inr i)).2])⟩)) = 1 :=
            Finset.prod_eq_one fun i _ => by
              rw [thetaArm_mkThetaTN]; dsimp only [armStar, eSplitU]; simp [(Finset.mem_inter.mp i.2).2]
          rw [hOne, mul_one]
          apply Finset.prod_congr rfl; intro i _
          rw [thetaArm_mkThetaTN]; dsimp only [armStar, eSplitU, eU]
          simp [(Finset.mem_sdiff.mp i.2).2, toDom, ofDom]
        have hArmUO : (∏ i : ↥(U ∪ O), thetaArm (if s then T₁ else T₀) i.1 (eUO (xD, w) i)
            (if hO : i.1 ∈ O then z₀ ⟨i.1, hO⟩
             else toDom hO (bStar ⟨(i.1, true), (mem_boundaryLegs_sourceScope U _).mpr
               (by simp [(Finset.mem_union.mp i.2).resolve_right hO])⟩))) =
            (∏ i : ↥(U \ O), thetaArm (if s then T₁ else T₀) i.1 (xD i)
              (toDom (Finset.mem_sdiff.mp i.2).2
                (bStar ⟨(i.1, true), (mem_boundaryLegs_sourceScope U _).mpr (by simp [(Finset.mem_sdiff.mp i.2).1])⟩))) *
            (∏ i : ↥O, thetaArm (if s then T₁ else T₀) i.1 (w i) (z₀ i)) := by
          rw [← Equiv.prod_comp eP, Fintype.prod_sum_type]
          congr 1
          · apply Finset.prod_congr rfl; intro i _; simp [eP, eUO, (Finset.mem_sdiff.mp i.2).2]
          · apply Finset.prod_congr rfl; intro i _; simp [eP, eUO, i.2]
        rw [hSrcEq, hArmU, hArmUO]; ring
      rw [hEvalS false, hEvalS true]
      have hP := hPrem (sourceScope (U ∪ O)) (by
        simp only [sepHubPremM, Finset.image_empty, Finset.union_empty, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨U ∪ O, ⟨U, hUS, rfl⟩, rfl⟩)
      exact congrFun hP _
    · funext bStar
      have hEvalS : ∀ s : Bool,
          evalSubTNK (thetaMArmInc 4) (TS s) (sinkScope V) (boundaryLegs (thetaMArmInc 4) (sinkScope V)) bStar =
          evalSubTNK (thetaMArmInc 4) (if s then T₁ else T₀) (sinkScope (V \ O))
            (boundaryLegs (thetaMArmInc 4) (sinkScope (V \ O)))
            (fun l => match hl : l.1.2 with
              | false =>
                have hiVO : l.1.1 ∈ V \ O := by
                  have hb := (mem_boundaryLegs_sinkScope (V \ O) l.1).mp l.2
                  rw [hl] at hb; by_contra hni; simp [hni] at hb
                have hEq : (l.1.1, false) = l.1 := Prod.ext rfl hl.symm
                hEq ▸ toDom (Finset.mem_sdiff.mp hiVO).2
                  (bStar ⟨(l.1.1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [(Finset.mem_sdiff.mp hiVO).1])⟩)
              | true =>
                have hniVO : l.1.1 ∉ V \ O := by
                  have hb := (mem_boundaryLegs_sinkScope (V \ O) l.1).mp l.2
                  rw [hl] at hb; by_contra hmem; simp [hmem] at hb
                have hEq : (l.1.1, true) = l.1 := Prod.ext rfl hl.symm
                hEq ▸ if hO : l.1.1 ∈ O then z₀ ⟨l.1.1, hO⟩
                  else toDom hO (bStar ⟨(l.1.1, true), (mem_boundaryLegs_sinkScope V _).mpr
                    (by simp; exact fun hV => hniVO (Finset.mem_sdiff.mpr ⟨hV, hO⟩))⟩)) := by
        intro s
        rw [evalSubTNK_thetaMArm_sinkScope, evalSubTNK_thetaMArm_sinkScope]
        let eV : (∀ i : ↥V, PadDom O Dom (i.1, true)) ≃ (∀ i : ↥(V \ O), Dom (i.1, true)) :=
          { toFun := fun yV i => toDom (Finset.mem_sdiff.mp i.2).2 (yV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
            invFun := fun yD i => if hO : i.1 ∈ O then cast (by unfold PadDom; simp [hO]) PUnit.unit
              else ofDom hO (yD ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hO⟩⟩)
            left_inv := fun yV => funext fun ⟨i, hi⟩ => by
              by_cases hO : i ∈ O
              · simp only [hO, ↓reduceDIte]
                have hCast : PadDom O Dom (i, true) = PUnit := by unfold PadDom; simp [hO]
                exact (Equiv.cast hCast).injective (Subsingleton.elim _ _)
              · simp [hO, ofDom, toDom]
            right_inv := fun yD => funext fun ⟨i, hi⟩ => by
              have hno := (Finset.mem_sdiff.mp hi).2; simp [hno, ofDom, toDom] }
        rw [← Equiv.sum_comp eV.symm]
        apply Finset.sum_congr rfl; intro yD _
        rw [thetaSnk_mkThetaTN]; dsimp only [snkStar]
        congr 1
        · apply congrArg (thetaSnk (if s then T₁ else T₀)); funext i
          by_cases hO : i ∈ O
          · simp [hO]
          · by_cases hV : i ∈ V
            · simp [hO, hV, eV, toDom, ofDom]
            · simp [hO, hV]
        · let eSplitV : (↥(V \ O) ⊕ ↥(V ∩ O)) ≃ ↥V :=
            { toFun := fun s => match s with
                | Sum.inl i => ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩
                | Sum.inr i => ⟨i.1, (Finset.mem_inter.mp i.2).1⟩
              invFun := fun i => if hO : i.1 ∈ O then Sum.inr ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hO⟩⟩
                else Sum.inl ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hO⟩⟩
              left_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩; simp [(Finset.mem_sdiff.mp hi).2]; simp [(Finset.mem_inter.mp hi).2]
              right_inv := fun ⟨i, hi⟩ => by by_cases hO : i ∈ O <;> simp [hO] }
          rw [← Equiv.prod_comp eSplitV, Fintype.prod_sum_type]
          have hOne : (∏ i : ↥(V ∩ O), thetaArm (TS s) (eSplitV (Sum.inr i)).1
              (bStar ⟨((eSplitV (Sum.inr i)).1, false), (mem_boundaryLegs_sinkScope V _).mpr (by simp [(eSplitV (Sum.inr i)).2])⟩)
              (eV.symm yD (eSplitV (Sum.inr i)))) = 1 :=
            Finset.prod_eq_one fun i _ => by
              rw [thetaArm_mkThetaTN]; dsimp only [armStar, eSplitV]; simp [(Finset.mem_inter.mp i.2).2]
          rw [hOne, mul_one]
          apply Finset.prod_congr rfl; intro i _
          rw [thetaArm_mkThetaTN]; dsimp only [armStar, eSplitV, eV]
          simp [(Finset.mem_sdiff.mp i.2).2, toDom, ofDom]
      rw [hEvalS false, hEvalS true]
      have hP := hPrem (sinkScope (V \ O)) (by
        simp only [sepHubPremM, Finset.image_empty, Finset.union_empty, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨V \ O, ⟨V, hVT, rfl⟩, rfl⟩)
      exact congrFun hP _
    · funext bStar
      rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton,
        thetaArm_mkThetaTN, thetaArm_mkThetaTN]
      simp [armStar, hiO]
  have hEqStar := congrFun (hEnt (PadDom O Dom) (TS false) (TS true) hPremStar) emptyLegAssign
  have hEvalFullStar : ∀ s : Bool,
      evalFullTNK (thetaMArmInc 4) (TS s) ∅ emptyLegAssign = slice s z₀ := by
    intro s
    rw [evalFullTNK_thetaMArm]
    let eX : (∀ i : Fin 4, PadDom O Dom (i, false)) ≃ (∀ i : ↥(Finset.univ \ O), Dom (i.1, false)) :=
      { toFun := fun x i => toDom (Finset.mem_sdiff.mp i.2).2 (x i.1)
        invFun := fun xC i => if hO : i ∈ O then cast (by unfold PadDom; simp [hO]) PUnit.unit
          else ofDom hO (xC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hO⟩⟩)
        left_inv := fun x => funext fun i => by
          by_cases hO : i ∈ O
          · simp only [hO, ↓reduceDIte]
            have hCast : PadDom O Dom (i, false) = PUnit := by unfold PadDom; simp [hO]
            exact (Equiv.cast hCast).injective (Subsingleton.elim _ _)
          · simp [hO, ofDom, toDom]
        right_inv := fun xC => funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2, ofDom, toDom] }
    let eY : (∀ i : Fin 4, PadDom O Dom (i, true)) ≃ (∀ i : ↥(Finset.univ \ O), Dom (i.1, true)) :=
      { toFun := fun y i => toDom (Finset.mem_sdiff.mp i.2).2 (y i.1)
        invFun := fun yC i => if hO : i ∈ O then cast (by unfold PadDom; simp [hO]) PUnit.unit
          else ofDom hO (yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hO⟩⟩)
        left_inv := fun y => funext fun i => by
          by_cases hO : i ∈ O
          · simp only [hO, ↓reduceDIte]
            have hCast : PadDom O Dom (i, true) = PUnit := by unfold PadDom; simp [hO]
            exact (Equiv.cast hCast).injective (Subsingleton.elim _ _)
          · simp [hO, ofDom, toDom]
        right_inv := fun yC => funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2, ofDom, toDom] }
    let eIdx : (↥O ⊕ ↥(Finset.univ \ O)) ≃ Fin 4 :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : i ∈ O then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩; simp [hi]; simp [(Finset.mem_sdiff.mp hi).2]
        right_inv := fun i => by by_cases h : i ∈ O <;> simp [h] }
    rw [← Equiv.sum_comp eX.symm]
    apply Finset.sum_congr rfl; intro xC _
    rw [← Equiv.sum_comp eY.symm]
    apply Finset.sum_congr rfl; intro yC _
    rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]; dsimp only [srcStar, snkStar, slice]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro w _
        congr 1; apply congrArg (thetaSrc (if s then T₁ else T₀)); funext i
        by_cases hO : i ∈ O <;> simp [hO, eX, toDom, ofDom]
      · apply congrArg (thetaSnk (if s then T₁ else T₀)); funext i
        by_cases hO : i ∈ O <;> simp [hO, eY, toDom, ofDom]
    · rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
      have hOne : (∏ i : ↥O, thetaArm (TS s) (eIdx (Sum.inl i)) (eX.symm xC _) (eY.symm yC _)) = 1 :=
        Finset.prod_eq_one fun i _ => by rw [thetaArm_mkThetaTN]; simp [armStar, eIdx, i.2]
      rw [hOne, one_mul]
      apply Finset.prod_congr rfl; intro i _
      rw [thetaArm_mkThetaTN]; dsimp only [armStar, eIdx, eX, eY]
      simp [(Finset.mem_sdiff.mp i.2).2, toDom, ofDom]
  rwa [hEvalFullStar false, hEvalFullStar true] at hEqStar

private lemma fourArm_hasPosPath_to_genInvTNEq_obs
    {S T : Finset (Finset (Fin 4))} {O : Finset (Fin 4)}
    (hPath : HasPosPath (menuMask (S.image (· ∪ O))) (menuMask (T.image (· \ O)))) :
    GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  rcases hPath with ⟨σ, sw, f₀, g₀, path, hCert, hSub⟩
  let S_pad := S.image (· ∪ O)
  let T_pad := T.image (· \ O)
  have hSub' : (if sw then fourArmPrem (permMenu σ g₀) (permMenu σ f₀)
      else fourArmPrem (permMenu σ f₀) (permMenu σ g₀)) ⊆ sepHubPremM S_pad T_pad ∅ := by
    simpa [fourArmPrem, maskMenu_menuMask, S_pad, T_pad] using hSub
  let S₁ : Finset (Finset (Fin 4)) := if sw then T.image (·.image σ.symm) else S.image (·.image σ.symm)
  let T₁ : Finset (Finset (Fin 4)) := if sw then S.image (·.image σ.symm) else T.image (·.image σ.symm)
  let O₁ : Finset (Fin 4) := O.image σ.symm
  have hPullImg : ∀ (U' U : Finset (Fin 4)),
      (U'.image σ = U ∪ O ∨ U'.image σ = U \ O) → U' \ O₁ = (U.image σ.symm) \ O₁ := by
    intro U' U hEq
    ext i; simp only [O₁, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hiU', hniO⟩
      have hσ : σ i ∈ U'.image σ := Finset.mem_image.mpr ⟨i, hiU', rfl⟩
      have hσNO : σ i ∉ O := fun hO => hniO ⟨σ i, hO, σ.symm_apply_apply i⟩
      have hσU : σ i ∈ U := by
        rcases hEq with h1 | h2
        · rw [h1, Finset.mem_union] at hσ; exact hσ.resolve_right hσNO
        · rw [h2, Finset.mem_sdiff] at hσ; exact hσ.1
      exact ⟨⟨σ i, hσU, σ.symm_apply_apply i⟩, hniO⟩
    · rintro ⟨⟨j, hjU, rfl⟩, hniO⟩
      have hjNO : j ∉ O := fun hO => hniO ⟨j, hO, rfl⟩
      have hjImg : j ∈ U'.image σ := by
        rcases hEq with h1 | h2
        · rw [h1]; exact Finset.mem_union_left O hjU
        · rw [h2]; exact Finset.mem_sdiff.mpr ⟨hjU, hjNO⟩
      rcases Finset.mem_image.mp hjImg with ⟨k, hkU', rfl⟩
      rw [σ.symm_apply_apply] at hniO ⊢; exact ⟨hkU', hniO⟩
  have hST₁ : (∀ U' ∈ maskMenu f₀, ∃ U ∈ S₁, U' \ O₁ = U \ O₁) ∧
      (∀ V' ∈ maskMenu g₀, ∃ V ∈ T₁, V' \ O₁ = V \ O₁) := by
    cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte, fourArmPrem, sepHubPremM_empty_subset_iff] at hSub'
      rcases hSub' with ⟨hF, hG⟩
      constructor
      · intro U' hU'
        have hMem : U'.image σ ∈ S_pad := hF (by rw [maskMenu_permMenu]; exact Finset.mem_image.mpr ⟨U', hU', rfl⟩)
        rcases Finset.mem_image.mp hMem with ⟨U, hUS, hEq⟩
        exact ⟨U.image σ.symm, by simp only [S₁, Bool.false_eq_true, ↓reduceIte]; exact Finset.mem_image.mpr ⟨U, hUS, rfl⟩,
          hPullImg U' U (Or.inl hEq.symm)⟩
      · intro V' hV'
        have hMem : V'.image σ ∈ T_pad := hG (by rw [maskMenu_permMenu]; exact Finset.mem_image.mpr ⟨V', hV', rfl⟩)
        rcases Finset.mem_image.mp hMem with ⟨V, hVT, hEq⟩
        exact ⟨V.image σ.symm, by simp only [T₁, Bool.false_eq_true, ↓reduceIte]; exact Finset.mem_image.mpr ⟨V, hVT, rfl⟩,
          hPullImg V' V (Or.inr hEq.symm)⟩
    · simp only [↓reduceIte, fourArmPrem, sepHubPremM_empty_subset_iff] at hSub'
      rcases hSub' with ⟨hG, hF⟩
      constructor
      · intro U' hU'
        have hMem : U'.image σ ∈ T_pad := hF (by rw [maskMenu_permMenu]; exact Finset.mem_image.mpr ⟨U', hU', rfl⟩)
        rcases Finset.mem_image.mp hMem with ⟨V, hVT, hEq⟩
        exact ⟨V.image σ.symm, by simp only [S₁, ↓reduceIte]; exact Finset.mem_image.mpr ⟨V, hVT, rfl⟩,
          hPullImg U' V (Or.inr hEq.symm)⟩
      · intro V' hV'
        have hMem : V'.image σ ∈ S_pad := hG (by rw [maskMenu_permMenu]; exact Finset.mem_image.mpr ⟨V', hV', rfl⟩)
        rcases Finset.mem_image.mp hMem with ⟨U, hUS, hEq⟩
        exact ⟨U.image σ.symm, by simp only [T₁, ↓reduceIte]; exact Finset.mem_image.mpr ⟨U, hUS, rfl⟩,
          hPullImg V' U (Or.inl hEq.symm)⟩
  have hDer₁ : GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S₁ T₁ O₁))
      (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) :=
    hCert.elim (checkFlipPath_genInvTNEq_obs hST₁.1 hST₁.2) (checkWordPath_genInvTNEq_obs hST₁.1 hST₁.2)
  have hBack := fourArm_orbit_genInvTNEq σ sw hDer₁
  have hImgCancel : ∀ F : Finset (Finset (Fin 4)),
      (F.image (·.image σ.symm)).image (·.image σ) = F := fun F => by
    ext U; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      have hE : (V.image σ.symm).image σ = V := by ext i; simp [Finset.mem_image]
      rwa [hE]
    · intro hU
      exact ⟨U.image σ.symm, ⟨U, hU, rfl⟩, by ext i; simp [Finset.mem_image]⟩
  have hOCancel : O₁.image σ = O := by ext i; simp [O₁, Finset.mem_image]
  cases sw <;> simpa [S₁, T₁, hImgCancel, hOCancel] using hBack

/-- **HEADLINE THEOREM 1A (`fourArm_noMid_entails_iff_genInvTNEq`):**
Across ALL `2^32 = 4,294,967,296` no-midpoint separate-hub 4-arm families `(S, T)`, unrestricted
tensor-network entailment holds **if and only if** `fullExpr false = fullExpr true` is derivable
in the pure fixed-leg `GenInvTNEq` calculus! -/
theorem fourArm_noMid_entails_iff_genInvTNEq (S T : Finset (Finset (Fin 4))) :
    HyperTNEntails (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T ∅)) ↔
      GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T ∅))
        (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  constructor
  · intro hEnt
    let x := menuMask S ||| (menuMask T <<< 16)
    have hlt : x < 2 ^ 32 := pack32_lt' (menuMask_lt S) (menuMask_lt T)
    rcases fourArm_all_hasPosPath_or_neg x hlt with hPos | hNeg
    · unfold HasPosPath32 at hPos
      rw [pack32_lo' (menuMask_lt S), pack32_hi' (menuMask_lt S)] at hPos
      have hSEq : S.image (· ∪ ∅) = S := by ext U; simp
      have hTEq : T.image (· \ ∅) = T := by ext V; simp
      rw [← hSEq, ← hTEq] at hPos
      exact fourArm_hasPosPath_to_genInvTNEq_obs hPos
    · exfalso
      have hTw := hNeg.1
      rw [pack32_lo' (menuMask_lt S), pack32_hi' (menuMask_lt S)] at hTw
      have hEq : fourArmPrem (menuMask S) (menuMask T) = sepHubPremM S T ∅ := by
        simp [fourArmPrem, maskMenu_menuMask]
      rw [hEq] at hTw
      exact hTw.not_hyperTNEntailsK (hyperTNEntailsK_real_iff.mpr hEnt)
  · intro hDer
    exact hyperTNEntailsK_real_iff.mp (genInvTNEq_to_hyperTNEntailsK hDer ℝ)

/-- **HEADLINE THEOREM 1B (`fourArm_separate_entails_iff_genInvTNEq`):**
For EVERY separate-hub 4-arm family `(S, T, O)` with arbitrary optional observed midpoint
singletons `O : Finset (Fin 4)`, real tensor-network entailment holds **if and only if**
`fullExpr false = fullExpr true` is derivable in pure fixed-leg `GenInvTNEq`! -/
theorem fourArm_separate_entails_iff_genInvTNEq
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4)) :
    HyperTNEntails (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) ↔
      GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
        (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  constructor
  · intro hEnt
    have hPad := fourArm_padObs_entailsK ℝ S T O (hyperTNEntailsK_real_iff.mpr hEnt)
    let Sp := S.image (· ∪ O); let Tp := T.image (· \ O)
    let x := menuMask Sp ||| (menuMask Tp <<< 16)
    have hlt : x < 2 ^ 32 := pack32_lt' (menuMask_lt Sp) (menuMask_lt Tp)
    rcases fourArm_all_hasPosPath_or_neg x hlt with hPos | hNeg
    · unfold HasPosPath32 at hPos
      rw [pack32_lo' (menuMask_lt Sp), pack32_hi' (menuMask_lt Sp)] at hPos
      exact fourArm_hasPosPath_to_genInvTNEq_obs hPos
    · exfalso
      have hTw := hNeg.1
      rw [pack32_lo' (menuMask_lt Sp), pack32_hi' (menuMask_lt Sp)] at hTw
      have hEq : fourArmPrem (menuMask Sp) (menuMask Tp) = sepHubPremM Sp Tp ∅ := by
        simp [fourArmPrem, maskMenu_menuMask]
      rw [hEq] at hTw
      exact hTw.not_hyperTNEntailsK hPad
  · intro hDer
    exact hyperTNEntailsK_real_iff.mp (genInvTNEq_to_hyperTNEntailsK hDer ℝ)

/-- **HEADLINE THEOREM 1C (`fourArm_separate_entails_iff_genInvTNEq_complex`):**
Complex tensor-network entailment on EVERY separate-hub 4-arm family `(S, T, O)` is also
equivalent to pure fixed-leg `GenInvTNEq` (and hence equivalent to real entailment)! -/
theorem fourArm_separate_entails_iff_genInvTNEq_complex
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4)) :
    HyperTNEntailsK ℂ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) ↔
      GenInvTNEq (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))
        (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true) := by
  constructor
  · intro hEnt
    have hPad := fourArm_padObs_entailsK ℂ S T O hEnt
    let Sp := S.image (· ∪ O); let Tp := T.image (· \ O)
    let x := menuMask Sp ||| (menuMask Tp <<< 16)
    have hlt : x < 2 ^ 32 := pack32_lt' (menuMask_lt Sp) (menuMask_lt Tp)
    rcases fourArm_all_hasPosPath_or_neg x hlt with hPos | hNeg
    · unfold HasPosPath32 at hPos
      rw [pack32_lo' (menuMask_lt Sp), pack32_hi' (menuMask_lt Sp)] at hPos
      exact fourArm_hasPosPath_to_genInvTNEq_obs hPos
    · exfalso
      have hTw := hNeg.2
      rw [pack32_lo' (menuMask_lt Sp), pack32_hi' (menuMask_lt Sp)] at hTw
      have hEq : fourArmPrem (menuMask Sp) (menuMask Tp) = sepHubPremM Sp Tp ∅ := by
        simp [fourArmPrem, maskMenu_menuMask]
      rw [hEq] at hTw
      exact hTw.not_hyperTNEntailsK hPad
  · intro hDer
    exact genInvTNEq_to_hyperTNEntailsK hDer ℂ

/-- **HEADLINE THEOREM 1D (`fourArm_separate_entails_allChar`):**
Every separate-hub 4-arm family `(S, T, O)` entailing over `ℝ` entails over **EVERY** field `K`
of arbitrary characteristic (`0` or prime `p`)! -/
theorem fourArm_separate_entails_allChar (K : Type) [Field K]
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4))
    (hEnt : HyperTNEntails (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))) :
    HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) :=
  genInvTNEq_to_hyperTNEntailsK ((fourArm_separate_entails_iff_genInvTNEq S T O).mp hEnt) K

/-- **HEADLINE THEOREM 1E (`owned_eqOnly_of_fourArmSeparate`):**
Owned-district ADMG realization lift via Module `#140`'s `owned_eqOnly_of_genInvTNEq`: every
entailing separate-hub 4-arm family `(S, T, O)` compiles into `EqGeneralTNGenInvIdentifies`! -/
theorem owned_eqOnly_of_fourArmSeparate
    (owner : Fin 4 × Bool → Fin 6) (hOwn : ∀ l, l ∈ thetaMArmInc 4 (owner l))
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4))
    (hWF : IsWellFormedInternalPrem (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)))
    (hEnt : HyperTNEntails (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O))) :
    EqGeneralTNGenInvIdentifies (ownedIncidenceADMG (thetaMArmInc 4) owner)
      ((exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)).image (ownedInput owner))
      (ownedTarget (Fin 6) (Fin 4 × Bool)) ∅ :=
  owned_eqOnly_of_genInvTNEq (thetaMArmInc 4) owner hOwn
    (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) hWF
    ((fourArm_separate_entails_iff_genInvTNEq S T O).mp hEnt)

end FourArmPureCompiler


/-! ==========================================================================
## Part 2 — Locked-Hub Mixed-Only & Anchored-Source `Θ(2,2,2)` Pure Fixed-Leg
##          `GenInvTNEq` Compiler (`18a-locked-compile.py`)
========================================================================== -/

section LockedHubPureCompiler

private def lockedColor (s : Bool × Finset (Fin 3)) (e : Fin 5) : Bool :=
  match e with
  | 0 => s.1
  | 1 => s.1
  | 2 => decide ((0 : Fin 3) ∈ s.2)
  | 3 => decide ((1 : Fin 3) ∈ s.2)
  | 4 => decide ((2 : Fin 3) ∈ s.2)

private lemma isExactBoundary_boundaryLegs {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] (inc : E → Finset L) (A : Finset E) :
    IsExactBoundary inc A (boundaryLegs inc A) := by
  intro l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]

private lemma lockedColor_obs_recolor
    {P : Finset (Finset (Fin 5))} {O : Finset (Fin 3)}
    (hObs : ∀ i ∈ O, ({armSite i} : Finset (Fin 5)) ∈ P)
    (b : Bool) {v₁ v₂ : Finset (Fin 3)} (hDiff : v₁ \ O = v₂ \ O) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
      (fullExprMixed theta222Inc (lockedColor (b, v₁)))
      (fullExprMixed theta222Inc (lockedColor (b, v₂))) := by
  let Prem := exactPremSet theta222Inc P
  have hFlipOne : ∀ (i : Fin 3) (hiO : i ∈ O) (c : Fin 5 → Bool),
      GenInvTNEq theta222Inc Prem
        (fullExprMixed theta222Inc c)
        (fullExprMixed theta222Inc (Function.update c (armSite i) (!(c (armSite i))))) := by
    intro i hiO c
    have hPM : ({armSite i}, boundaryLegs theta222Inc {armSite i}) ∈ Prem :=
      Finset.mem_image.mpr ⟨{armSite i}, hObs i hiO, rfl⟩
    refine genInvTNEq_switch_step hPM (isExactBoundary_boundaryLegs theta222Inc _) (b := c (armSite i))
      (fun e he => by rw [Finset.mem_singleton.mp he])
      (fun e he => by rw [Finset.mem_singleton.mp he, Function.update_self])
      (fun e he => by rw [Function.update_of_ne (fun h => he (Finset.mem_singleton.mpr h))])
  have hStepArm : ∀ (i : Fin 3) (c₁ c₂ : Fin 5 → Bool),
      (∀ e, e ≠ armSite i → c₁ e = c₂ e) → (c₁ (armSite i) = c₂ (armSite i) ∨ i ∈ O) →
      GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc c₁) (fullExprMixed theta222Inc c₂) := by
    intro i c₁ c₂ hOut hAt
    by_cases hEq : c₁ (armSite i) = c₂ (armSite i)
    · have hFun : c₁ = c₂ := funext fun e => if he : e = armSite i then he ▸ hEq else hOut e he
      rw [hFun]; exact .refl _
    · have hiO : i ∈ O := hAt.resolve_left hEq
      have hFun : Function.update c₁ (armSite i) (!(c₁ (armSite i))) = c₂ := by
        funext e; by_cases he : e = armSite i
        · subst he; rw [Function.update_self]
          cases h1 : c₁ (armSite i) <;> cases h2 : c₂ (armSite i) <;> simp_all
        · rw [Function.update_of_ne he, hOut e he]
      rw [← hFun]; exact hFlipOne i hiO c₁
  have hAtI : ∀ i : Fin 3,
      lockedColor (b, v₁) (armSite i) = lockedColor (b, v₂) (armSite i) ∨ i ∈ O := by
    intro i; by_cases hiO : i ∈ O
    · exact Or.inr hiO
    · left
      have hIff : i ∈ v₁ ↔ i ∈ v₂ := by
        have h := Finset.ext_iff.mp hDiff i; simpa [Finset.mem_sdiff, hiO] using h
      fin_cases i <;> (dsimp only [lockedColor, armSite] at hIff ⊢; exact decide_eq_decide.mpr hIff)
  let c0 := lockedColor (b, v₁)
  let c1 := Function.update c0 (armSite 0) (lockedColor (b, v₂) (armSite 0))
  let c2 := Function.update c1 (armSite 1) (lockedColor (b, v₂) (armSite 1))
  let c3 := Function.update c2 (armSite 2) (lockedColor (b, v₂) (armSite 2))
  have s01 : GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc c0) (fullExprMixed theta222Inc c1) :=
    hStepArm 0 c0 c1 (fun e he => (Function.update_of_ne he _ _).symm)
      (by simpa [c0, c1] using hAtI 0)
  have s12 : GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc c1) (fullExprMixed theta222Inc c2) :=
    hStepArm 1 c1 c2 (fun e he => (Function.update_of_ne he _ _).symm)
      (by
        have hne : armSite 1 ≠ armSite 0 := by decide
        simpa [c0, c1, c2, Function.update_of_ne hne] using hAtI 1)
  have s23 : GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc c2) (fullExprMixed theta222Inc c3) :=
    hStepArm 2 c2 c3 (fun e he => (Function.update_of_ne he _ _).symm)
      (by
        have hne1 : armSite 2 ≠ armSite 1 := by decide
        have hne0 : armSite 2 ≠ armSite 0 := by decide
        simpa [c0, c1, c2, c3, Function.update_of_ne hne1, Function.update_of_ne hne0] using hAtI 2)
  have hEndEq : c3 = lockedColor (b, v₂) := by
    funext e; fin_cases e
    · simp [c3, c2, c1, c0, armSite, lockedColor]
    · simp [c3, c2, c1, c0, armSite, lockedColor]
    · have h01 : armSite 0 ≠ armSite 1 := by decide
      have h02 : armSite 0 ≠ armSite 2 := by decide
      change c3 (armSite 0) = lockedColor (b, v₂) (armSite 0)
      simp [c3, c2, c1, Function.update_of_ne h02, Function.update_of_ne h01]
    · have h12 : armSite 1 ≠ armSite 2 := by decide
      change c3 (armSite 1) = lockedColor (b, v₂) (armSite 1)
      simp [c3, c2, Function.update_of_ne h12]
    · change c3 (armSite 2) = lockedColor (b, v₂) (armSite 2)
      simp [c3]
  rw [← hEndEq]; exact s01.trans (s12.trans s23)

/-- General pure fixed-leg `GenInvTNEq` compiler for any `lockedStep (expandByObs O M)` path
on `theta222Inc` whenever every `U₀ ∈ M` supports a syntactic flip `(false, v) ↔ (true, v ∪ U₀)`. -/
private lemma lockedStep_expand_genInvTNEq_gen
    {P : Finset (Finset (Fin 5))} {O : Finset (Fin 3)} {M : Finset (Finset (Fin 3))}
    (hObs : ∀ i ∈ O, ({armSite i} : Finset (Fin 5)) ∈ P)
    (hFlip : ∀ U₀ ∈ M, ∀ v : Finset (Fin 3), Disjoint v U₀ →
      GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
        (fullExprMixed theta222Inc (lockedColor (false, v)))
        (fullExprMixed theta222Inc (lockedColor (true, v ∪ U₀))))
    (hReach : Relation.ReflTransGen (lockedStep (expandByObs O M)) (false, ∅) (true, Finset.univ)) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  let Prem := exactPremSet theta222Inc P
  have hOneDir : ∀ (v U : Finset (Fin 3)), U ∈ expandByObs O M → Disjoint v U →
      GenInvTNEq theta222Inc Prem
        (fullExprMixed theta222Inc (lockedColor (false, v)))
        (fullExprMixed theta222Inc (lockedColor (true, v ∪ U))) := by
    intro v U hU hDisj
    rcases (Finset.mem_filter.mp hU).2 with ⟨U₀, hU₀M, hUdiff⟩
    have hDisj0 : Disjoint (v \ O) U₀ := by
      rw [Finset.disjoint_left]; intro i hi hv0
      have hiV := (Finset.mem_sdiff.mp hi).1
      have hiNO := (Finset.mem_sdiff.mp hi).2
      have hiUdiff : i ∈ U \ O := hUdiff.symm ▸ Finset.mem_sdiff.mpr ⟨hv0, hiNO⟩
      exact Finset.disjoint_left.mp hDisj hiV (Finset.mem_sdiff.mp hiUdiff).1
    have hL := lockedColor_obs_recolor hObs false (v₁ := v) (v₂ := v \ O) (by ext i; simp)
    have hR := lockedColor_obs_recolor hObs true (v₁ := (v \ O) ∪ U₀) (v₂ := v ∪ U) (by
      ext i; have hi := Finset.ext_iff.mp hUdiff i
      simp only [Finset.mem_sdiff, Finset.mem_union] at hi ⊢; tauto)
    exact hL.trans ((hFlip U₀ hU₀M (v \ O) hDisj0).trans hR)
  have hStep : ∀ {s₁ s₂ : Bool × Finset (Fin 3)},
      lockedStep (expandByObs O M) s₁ s₂ →
      GenInvTNEq theta222Inc Prem
        (fullExprMixed theta222Inc (lockedColor s₁))
        (fullExprMixed theta222Inc (lockedColor s₂)) := by
    intro s₁ s₂ hSt
    rcases hSt with ⟨h1, h2, U, hU, hDisj, hUn⟩ | ⟨h1, h2, U, hU, hDisj, hUn⟩
    · rcases s₁ with ⟨b₁, v₁⟩; rcases s₂ with ⟨b₂, v₂⟩
      dsimp only at h1 h2 hUn; subst h1; subst h2; subst hUn
      exact hOneDir v₁ U hU hDisj
    · rcases s₁ with ⟨b₁, v₁⟩; rcases s₂ with ⟨b₂, v₂⟩
      dsimp only at h1 h2 hUn; subst h1; subst h2; subst hUn
      exact (hOneDir v₂ U hU hDisj).symm
  have hWalk : ∀ {s : Bool × Finset (Fin 3)},
      Relation.ReflTransGen (lockedStep (expandByObs O M)) (false, ∅) s →
      GenInvTNEq theta222Inc Prem
        (fullExprMixed theta222Inc (lockedColor (false, ∅)))
        (fullExprMixed theta222Inc (lockedColor s)) := by
    intro s hs; induction hs with
    | refl => exact .refl _
    | tail _ hst ih => exact ih.trans (hStep hst)
  have hStartEq : lockedColor (false, ∅) = fun _ => false := by
    funext e; fin_cases e <;> rfl
  have hEndEq : lockedColor (true, Finset.univ) = fun _ => true := by
    funext e; fin_cases e <;> decide
  have hStart : GenInvTNEq theta222Inc Prem (fullExpr theta222Inc false)
      (fullExprMixed theta222Inc (lockedColor (false, ∅))) := by
    rw [hStartEq]; exact (fullExprMixed_const false).symm
  have hEnd : GenInvTNEq theta222Inc Prem
      (fullExprMixed theta222Inc (lockedColor (true, Finset.univ))) (fullExpr theta222Inc true) := by
    rw [hEndEq]; exact fullExprMixed_const true
  exact hStart.trans ((hWalk hReach).trans hEnd)

private lemma mem_bothHubScope_arm (U : Finset (Fin 3)) (i : Fin 3) :
    armSite i ∈ bothHubScope U ↔ i ∈ U := by
  simp only [bothHubScope, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ((h | h) | ⟨j, hj, hEq⟩)
    · exact absurd h (by fin_cases i <;> decide)
    · exact absurd h (by fin_cases i <;> decide)
    · have hji : j = i := by fin_cases i <;> fin_cases j <;> simp_all [armSite]
      exact hji ▸ hj
  · intro hi; exact Or.inr ⟨i, hi, rfl⟩

private lemma mem_sinkHubScope_arm (U : Finset (Fin 3)) (i : Fin 3) :
    armSite i ∈ sinkHubScope U ↔ i ∈ U := by
  simp only [sinkHubScope, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, hEq⟩)
    · exact absurd h (by fin_cases i <;> decide)
    · have hji : j = i := by fin_cases i <;> fin_cases j <;> simp_all [armSite]
      exact hji ▸ hj
  · intro hi; exact Or.inr ⟨i, hi, rfl⟩

private lemma bothHub_switch_genInvTNEq {P : Finset (Finset (Fin 5))}
    {U₀ v : Finset (Fin 3)} (hMem : bothHubScope U₀ ∈ P) (hDisj : Disjoint v U₀) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
      (fullExprMixed theta222Inc (lockedColor (false, v)))
      (fullExprMixed theta222Inc (lockedColor (true, v ∪ U₀))) := by
  have hP : (bothHubScope U₀, boundaryLegs theta222Inc (bothHubScope U₀)) ∈ exactPremSet theta222Inc P :=
    Finset.mem_image.mpr ⟨bothHubScope U₀, hMem, rfl⟩
  refine genInvTNEq_switch_step hP (isExactBoundary_boundaryLegs theta222Inc _) (b := false) ?_ ?_ ?_
  · intro e he
    fin_cases e
    · rfl
    · rfl
    · have h0 : (0 : Fin 3) ∈ U₀ := (mem_bothHubScope_arm U₀ 0).mp he
      have hni : (0 : Fin 3) ∉ v := Finset.disjoint_right.mp hDisj h0
      simp [lockedColor, hni]
    · have h1 : (1 : Fin 3) ∈ U₀ := (mem_bothHubScope_arm U₀ 1).mp he
      have hni : (1 : Fin 3) ∉ v := Finset.disjoint_right.mp hDisj h1
      simp [lockedColor, hni]
    · have h2 : (2 : Fin 3) ∈ U₀ := (mem_bothHubScope_arm U₀ 2).mp he
      have hni : (2 : Fin 3) ∉ v := Finset.disjoint_right.mp hDisj h2
      simp [lockedColor, hni]
  · intro e he
    fin_cases e
    · rfl
    · rfl
    · have h0 : (0 : Fin 3) ∈ U₀ := (mem_bothHubScope_arm U₀ 0).mp he
      simp [lockedColor, h0]
    · have h1 : (1 : Fin 3) ∈ U₀ := (mem_bothHubScope_arm U₀ 1).mp he
      simp [lockedColor, h1]
    · have h2 : (2 : Fin 3) ∈ U₀ := (mem_bothHubScope_arm U₀ 2).mp he
      simp [lockedColor, h2]
  · intro e he
    fin_cases e
    · exact absurd (by simp [bothHubScope]) he
    · exact absurd (by simp [bothHubScope]) he
    · have h0 : (0 : Fin 3) ∉ U₀ := fun h => he ((mem_bothHubScope_arm U₀ 0).mpr h)
      simp [lockedColor, h0]
    · have h1 : (1 : Fin 3) ∉ U₀ := fun h => he ((mem_bothHubScope_arm U₀ 1).mpr h)
      simp [lockedColor, h1]
    · have h2 : (2 : Fin 3) ∉ U₀ := fun h => he ((mem_bothHubScope_arm U₀ 2).mpr h)
      simp [lockedColor, h2]

private lemma anchoredSink_switch_genInvTNEq {P : Finset (Finset (Fin 5))}
    {U₀ v : Finset (Fin 3)} (h0Mem : ({0} : Finset (Fin 5)) ∈ P)
    (hSinkMem : sinkHubScope U₀ ∈ P) (hDisj : Disjoint v U₀) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
      (fullExprMixed theta222Inc (lockedColor (false, v)))
      (fullExprMixed theta222Inc (lockedColor (true, v ∪ U₀))) := by
  let Prem := exactPremSet theta222Inc P
  let midColor : Fin 5 → Bool := Function.update (lockedColor (false, v)) 0 true
  have hP0 : ({0}, boundaryLegs theta222Inc {0}) ∈ Prem := Finset.mem_image.mpr ⟨{0}, h0Mem, rfl⟩
  have hPS : (sinkHubScope U₀, boundaryLegs theta222Inc (sinkHubScope U₀)) ∈ Prem :=
    Finset.mem_image.mpr ⟨sinkHubScope U₀, hSinkMem, rfl⟩
  have s1 : GenInvTNEq theta222Inc Prem
      (fullExprMixed theta222Inc (lockedColor (false, v)))
      (fullExprMixed theta222Inc midColor) :=
    genInvTNEq_switch_step hP0 (isExactBoundary_boundaryLegs theta222Inc _) (b := false)
      (fun e he => by rw [Finset.mem_singleton.mp he]; rfl)
      (fun e he => by rw [Finset.mem_singleton.mp he]; simp [midColor])
      (fun e he => by simp [midColor, Function.update_of_ne (fun h => he (Finset.mem_singleton.mpr h))])
  have s2 : GenInvTNEq theta222Inc Prem
      (fullExprMixed theta222Inc midColor)
      (fullExprMixed theta222Inc (lockedColor (true, v ∪ U₀))) := by
    refine genInvTNEq_switch_step hPS (isExactBoundary_boundaryLegs theta222Inc _) (b := false) ?_ ?_ ?_
    · intro e he
      fin_cases e
      · exfalso; simp only [sinkHubScope, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at he
        rcases he with h | ⟨i, _, hi⟩
        · exact absurd h (by decide)
        · fin_cases i <;> exact absurd hi (by decide)
      · simp [midColor, lockedColor]
      · have h0 : (0 : Fin 3) ∈ U₀ := (mem_sinkHubScope_arm U₀ 0).mp he
        have hni : (0 : Fin 3) ∉ v := Finset.disjoint_right.mp hDisj h0
        simp [midColor, lockedColor, hni]
      · have h1 : (1 : Fin 3) ∈ U₀ := (mem_sinkHubScope_arm U₀ 1).mp he
        have hni : (1 : Fin 3) ∉ v := Finset.disjoint_right.mp hDisj h1
        simp [midColor, lockedColor, hni]
      · have h2 : (2 : Fin 3) ∈ U₀ := (mem_sinkHubScope_arm U₀ 2).mp he
        have hni : (2 : Fin 3) ∉ v := Finset.disjoint_right.mp hDisj h2
        simp [midColor, lockedColor, hni]
    · intro e he
      fin_cases e
      · exfalso; simp only [sinkHubScope, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at he
        rcases he with h | ⟨i, _, hi⟩
        · exact absurd h (by decide)
        · fin_cases i <;> exact absurd hi (by decide)
      · rfl
      · have h0 : (0 : Fin 3) ∈ U₀ := (mem_sinkHubScope_arm U₀ 0).mp he
        simp [lockedColor, h0]
      · have h1 : (1 : Fin 3) ∈ U₀ := (mem_sinkHubScope_arm U₀ 1).mp he
        simp [lockedColor, h1]
      · have h2 : (2 : Fin 3) ∈ U₀ := (mem_sinkHubScope_arm U₀ 2).mp he
        simp [lockedColor, h2]
    · intro e he
      fin_cases e
      · simp [midColor, lockedColor]
      · exact absurd (by simp [sinkHubScope]) he
      · have h0 : (0 : Fin 3) ∉ U₀ := fun h => he ((mem_sinkHubScope_arm U₀ 0).mpr h)
        simp [midColor, lockedColor, h0]
      · have h1 : (1 : Fin 3) ∉ U₀ := fun h => he ((mem_sinkHubScope_arm U₀ 1).mpr h)
        simp [midColor, lockedColor, h1]
      · have h2 : (2 : Fin 3) ∉ U₀ := fun h => he ((mem_sinkHubScope_arm U₀ 2).mpr h)
        simp [midColor, lockedColor, h2]
  exact s1.trans s2

/-- **Single-Copy Pure `GenInvTNEq` Compiler for Locked-Hub `Θ(2,2,2)` Reachability:** -/
theorem lockedHubTheta222_genInvTNEq_of_reach {P : Finset (Finset (Fin 5))}
    (hReach : Relation.ReflTransGen (lockedStep (expandByObs (obsMidpoints P) (mixedMasks P)))
      (false, ∅) (true, Finset.univ)) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) :=
  lockedStep_expand_genInvTNEq_gen
    (fun _ hi => (Finset.mem_filter.mp hi).2)
    (fun _ hU₀ _ hDisj => bothHub_switch_genInvTNEq (Finset.mem_filter.mp hU₀).2 hDisj)
    hReach

/-- **HEADLINE THEOREM 2A (`lockedHubTheta222_entails_iff_genInvTNEq`):**
Over every field `K` with `(2 : K) ≠ 0` and `(4 : K) ≠ 1` (in particular `ℚ`, `ℝ`, `ℂ`, and every
`[CharZero K]`), a mixed-only premise family `P` on `Θ(2,2,2)` (covering all 191 positive menus,
arbitrary midpoint singletons, and all 888 physical connected suites) entails the full contraction
**if and only if** `fullExpr false = fullExpr true` is derivable in pure fixed-leg `GenInvTNEq`! -/
theorem lockedHubTheta222_entails_iff_genInvTNEq {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1)
    {P : Finset (Finset (Fin 5))} (hMix : IsMixedOnlyTheta222 P) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) ↔
      GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
        (fullExpr theta222Inc false) (fullExpr theta222Inc true) :=
  ⟨fun hEnt => lockedHubTheta222_genInvTNEq_of_reach ((lockedHubTheta222_entailsK_iff h2 h4 hMix).mp hEnt),
   fun hDer => genInvTNEq_to_hyperTNEntailsK hDer K⟩

/-- **HEADLINE COROLLARY 2B (`lockedHubTheta222_entails_real_complex_iff_genInvTNEq`):**
Every connected premise family on `Θ(2,2,2)` with no separate-hub observations satisfies
`HyperTNEntails ↔ HyperTNEntailsK ℂ ↔ GenInvTNEq`. -/
theorem lockedHubTheta222_entails_real_complex_iff_genInvTNEq
    {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hNoSep : ∀ A ∈ P, (0 : Fin 5) ∈ A ↔ (1 : Fin 5) ∈ A) :
    (HyperTNEntails theta222Inc (exactPremSet theta222Inc P) ↔
      GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
        (fullExpr theta222Inc false) (fullExpr theta222Inc true)) ∧
    (HyperTNEntailsK ℂ theta222Inc (exactPremSet theta222Inc P) ↔
      GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
        (fullExpr theta222Inc false) (fullExpr theta222Inc true)) := by
  have hMix := isMixedOnlyTheta222_of_conn_noSeparateHub hConn hNoSep
  exact ⟨hyperTNEntailsK_real_iff.symm.trans
           (lockedHubTheta222_entails_iff_genInvTNEq (K := ℝ) (by norm_num) (by norm_num) hMix),
         lockedHubTheta222_entails_iff_genInvTNEq (K := ℂ) (by norm_num) (by norm_num) hMix⟩

/-- **HEADLINE THEOREM 2C (`anchoredSourceTheta222_entails_iff_genInvTNEq`):**
Anchored-source extension: when `{0} ∈ P` and all other premises are mixed, sink-only, or
midpoint singletons, entailment over any field `K` with `(2 : K) ≠ 0` and `(4 : K) ≠ 1` holds
**if and only if** `fullExpr false = fullExpr true` is derivable in pure fixed-leg `GenInvTNEq`! -/
theorem anchoredSourceTheta222_entails_iff_genInvTNEq {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1)
    {P : Finset (Finset (Fin 5))} (hAnch : IsAnchoredSourceTheta222 P) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) ↔
      GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
        (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  refine ⟨fun hEnt => ?_, fun hDer => genInvTNEq_to_hyperTNEntailsK hDer K⟩
  have hReach := (anchoredSourceTheta222_entailsK_iff h2 h4 hAnch).mp hEnt
  refine lockedStep_expand_genInvTNEq_gen (fun _ hi => (Finset.mem_filter.mp hi).2) ?_ hReach
  intro U₀ hU₀ v hDisj
  rcases (Finset.mem_filter.mp hU₀).2 with hBoth | hSink
  · exact bothHub_switch_genInvTNEq hBoth hDisj
  · exact anchoredSink_switch_genInvTNEq hAnch.1 hSink hDisj

/-- O(1) bitwise expansion of an 8-bit menu `menu` by a 3-bit observed-midpoint mask `obs`. -/
def expandMenuBits (obs menu : ℕ) : ℕ :=
  let m1 := if (obs &&& 1) != 0 then menu ||| ((menu &&& 0x55) <<< 1) ||| ((menu &&& 0xAA) >>> 1) else menu
  let m2 := if (obs &&& 2) != 0 then m1 ||| ((m1 &&& 0x33) <<< 2) ||| ((m1 &&& 0xCC) >>> 2) else m1
  if (obs &&& 4) != 0 then m2 ||| ((m2 &&& 0x0F) <<< 4) ||| ((m2 &&& 0xF0) >>> 4) else m2

private def physReachPred (k : ℕ) : Bool :=
  lockedReachableBool (expandMenuBits (k >>> 7) ((k &&& 127) * 2))

private lemma locked256_lo_cnt : countPow2 lockedReachableBool 7 0 = 63 := by decide
private lemma locked256_hi_cnt : countPow2 lockedReachableBool 7 128 = 128 := by decide
private lemma phys_obs0_cnt : countPow2 physReachPred 7 0 = 86 := by decide
private lemma phys_obs1_cnt : countPow2 physReachPred 7 128 = 105 := by decide
private lemma phys_obs2_cnt : countPow2 physReachPred 7 256 = 105 := by decide
private lemma phys_obs3_cnt : countPow2 physReachPred 7 384 = 120 := by decide
private lemma phys_obs4_cnt : countPow2 physReachPred 7 512 = 105 := by decide
private lemma phys_obs5_cnt : countPow2 physReachPred 7 640 = 120 := by decide
private lemma phys_obs6_cnt : countPow2 physReachPred 7 768 = 120 := by decide
private lemma phys_obs7_cnt : countPow2 physReachPred 7 896 = 127 := by decide

private lemma countPow2_succ_eq (f : ℕ → Bool) (k lo : ℕ) :
    countPow2 f (k + 1) lo = countPow2 f k lo + countPow2 f k (lo + 2 ^ k) := rfl

/-- **Exact Census (`lockedHubTheta222_physical_counts`, `18a-locked-compile.py`):**
`191` abstract 3-midpoint positive menus (out of 256) and `888` physical connected mixed-only
suites with optional midpoint singletons (out of `128 × 8 = 1024`). -/
theorem lockedHubTheta222_physical_counts :
    (countPow2 lockedReachableBool 8 0 = 191) ∧
    (countPow2 physReachPred 10 0 = 888) := by
  constructor
  · rw [countPow2_succ_eq lockedReachableBool 7 0]
    norm_num only [locked256_lo_cnt, locked256_hi_cnt]
  · rw [countPow2_succ_eq physReachPred 9 0,
      countPow2_succ_eq physReachPred 8 0,
      countPow2_succ_eq physReachPred 8 (0 + 2 ^ 9),
      countPow2_succ_eq physReachPred 7 0,
      countPow2_succ_eq physReachPred 7 (0 + 2 ^ 8),
      countPow2_succ_eq physReachPred 7 (0 + 2 ^ 9),
      countPow2_succ_eq physReachPred 7 (0 + 2 ^ 9 + 2 ^ 8)]
    norm_num only
    rw [phys_obs0_cnt, phys_obs1_cnt, phys_obs2_cnt, phys_obs3_cnt,
      phys_obs4_cnt, phys_obs5_cnt, phys_obs6_cnt, phys_obs7_cnt]

/-- **HEADLINE THEOREM 2D (`owned_eqOnly_of_lockedHubTheta222`):**
Owned-district ADMG realization lift for every entailing mixed-only locked-hub `Θ(2,2,2)` family! -/
theorem owned_eqOnly_of_lockedHubTheta222
    (owner : Fin 6 → Fin 5) (hOwn : ∀ l, l ∈ theta222Inc (owner l))
    {P : Finset (Finset (Fin 5))} (hMix : IsMixedOnlyTheta222 P)
    (hWF : IsWellFormedInternalPrem theta222Inc (exactPremSet theta222Inc P))
    (hEnt : HyperTNEntails theta222Inc (exactPremSet theta222Inc P)) :
    EqGeneralTNGenInvIdentifies (ownedIncidenceADMG theta222Inc owner)
      ((exactPremSet theta222Inc P).image (ownedInput owner))
      (ownedTarget (Fin 5) (Fin 6)) ∅ :=
  owned_eqOnly_of_genInvTNEq theta222Inc owner hOwn (exactPremSet theta222Inc P) hWF
    ((lockedHubTheta222_entails_iff_genInvTNEq (K := ℝ) (by norm_num) (by norm_num) hMix).mp
      (hyperTNEntailsK_real_iff.mpr hEnt))

end LockedHubPureCompiler


/-! ==========================================================================
## Part 3 — 6-Premise Unanchored Non-Rectangular `C₃ ∨ C₄` Hub-Cut Pure
##          `GenInvTNEq` Proof, Single-Copy Disconnection, & Minimality
========================================================================== -/

section UnanchoredC3C4HubCut

/-! ### 3a. Sites, Legs, 6-Premise Family, & 3 Normal Forms of the Duplicated Diagram -/

/-- The 6 sites of `C₃ ∨ C₄` (`figure8Inc 3 4`): `h, x, y, u, w, v`. -/
def uH : Fig8Site 3 4 := none
def uX : Fig8Site 3 4 := some (Sum.inl ⟨1, by decide⟩)
def uY : Fig8Site 3 4 := some (Sum.inl ⟨2, by decide⟩)
def uU : Fig8Site 3 4 := some (Sum.inr ⟨1, by decide⟩)
def uW : Fig8Site 3 4 := some (Sum.inr ⟨2, by decide⟩)
def uV : Fig8Site 3 4 := some (Sum.inr ⟨3, by decide⟩)

/-- The 7 original legs of `C₃ ∨ C₄` in path order `hx, xy, yh, hu, uw, wv, vh`. -/
def lA : Fig8Leg 3 4 := Sum.inl 1
def lB : Fig8Leg 3 4 := Sum.inl 2
def lC : Fig8Leg 3 4 := Sum.inl 0
def lD : Fig8Leg 3 4 := Sum.inr 1
def lE : Fig8Leg 3 4 := Sum.inr 2
def lF : Fig8Leg 3 4 := Sum.inr 3
def lG : Fig8Leg 3 4 := Sum.inr 0

/-- The 6 observed scopes `{hxu, hxywv, hyu, hywv, huv, huw}` on `C₃ ∨ C₄` (`18b-wedge-unanchored.md`). -/
def scHxu   : Finset (Fig8Site 3 4) := {uH, uX, uU}
def scHxywv : Finset (Fig8Site 3 4) := {uH, uX, uY, uW, uV}
def scHyu   : Finset (Fig8Site 3 4) := {uH, uY, uU}
def scHywv  : Finset (Fig8Site 3 4) := {uH, uY, uW, uV}
def scHuv   : Finset (Fig8Site 3 4) := {uH, uU, uV}
def scHuw   : Finset (Fig8Site 3 4) := {uH, uU, uW}

/-- The 6-scope unanchored non-rectangular family on `figure8Inc 3 4`. -/
def unanchoredC3C4Scopes : Finset (Finset (Fig8Site 3 4)) :=
  {scHxu, scHxywv, scHyu, scHywv, scHuv, scHuw}

/-- Exact-boundary premise set of the 6-scope unanchored `C₃ ∨ C₄` family. -/
def unanchoredC3C4Prem : Finset (Finset (Fig8Site 3 4) × Finset (Fig8Leg 3 4)) :=
  exactPremSet (figure8Inc 3 4) unanchoredC3C4Scopes

private abbrev cutR : Finset (Fig8Leg 3 4) := {lA, lC, lG}
private abbrev cutC : Finset (Fig8Leg 3 4) := {lF}
private abbrev cutRC : Finset (Fig8Leg 3 4) := {lA, lC, lG, lF}

private lemma cutR_union_cutC : cutR ∪ cutC = cutRC := by decide

/-- 9-bit world assignment on the hub-duplicated diagram (`H, U, W` upper copy; `h, u, w` lower copy;
`x, y, v` exterior). -/
structure SplicedC3C4State where
  cH : Bool
  cU : Bool
  cW : Bool
  ch : Bool
  cu : Bool
  cw : Bool
  cx : Bool
  cy : Bool
  cv : Bool
  deriving DecidableEq

private def SplicedC3C4State.const (b : Bool) : SplicedC3C4State :=
  ⟨b, b, b, b, b, b, b, b, b⟩

private def colCopy1 (s : SplicedC3C4State) (e : Fig8Site 3 4) : Bool :=
  if e = uH then s.cH else if e = uU then s.cU else s.cW

private def colCopy2 (s : SplicedC3C4State) (e : Fig8Site 3 4) : Bool :=
  if e = uH then s.ch else if e = uU then s.cu else s.cw

private def colExt (s : SplicedC3C4State) (e : Fig8Site 3 4) : Bool :=
  if e = uX then s.cx else if e = uY then s.cy else s.cv

private def colCore1Out (s : SplicedC3C4State) (e : Fig8Site 3 4) : Bool :=
  if e = uH then s.cH else if e = uU then s.cU else if e = uX then s.cx else if e = uY then s.cy else s.cv

private def colCore2Out (s : SplicedC3C4State) (e : Fig8Site 3 4) : Bool :=
  if e = uH then s.cH else if e = uX then s.cx else if e = uY then s.cy else if e = uW then s.cw else s.cv

/-- World-0 cut tensor `K₀ = subExpr scHuw cutRC false`, fixed as the body of `genInvContr`. -/
private noncomputable def cutBodyK0 : TNExpr (figure8Inc 3 4) cutRC :=
  subExpr (figure8Inc 3 4) scHuw cutRC (by decide) false

/-- **Form A (`splicedMain`):** `HUW` in `e₁`, `huw` in `e₂`, exterior `{x, y, v}` outside. -/
private noncomputable def splicedMain (s : SplicedC3C4State) : TNExpr (figure8Inc 3 4) ∅ :=
  .cast (by decide)
    (.sumOut cutRC
      (.mul (subExprMixed (figure8Inc 3 4) {uX, uY, uV} cutRC (by decide) (colExt s))
        (.cast cutR_union_cutC
          (.genInvContr (R := cutR) (C := cutC) (S₁ := cutR) (S₂ := cutC)
            (by decide) (by decide) (by decide) (by decide)
            (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s)))
            (.cast cutR_union_cutC.symm cutBodyK0)
            (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s)))))))

/-- **Form B (`splicedCore1`):** `W` in `e₁`, `huw` in `e₂`, `{H, U, x, y, v}` outside (for `HxU, HyU, HvU`). -/
private noncomputable def splicedCore1 (s : SplicedC3C4State) : TNExpr (figure8Inc 3 4) ∅ :=
  .cast (by decide)
    (.sumOut {lE, lF}
      (.mul (subExprMixed (figure8Inc 3 4) {uH, uU, uX, uY, uV} {lE, lF} (by decide) (colCore1Out s))
        (.cast (by decide : ({lE} : Finset (Fig8Leg 3 4)) ∪ cutC = {lE, lF})
          (.genInvContr (R := cutR) (C := cutC) (S₁ := {lE}) (S₂ := cutC)
            (by decide) (by decide) (by decide) (by decide)
            (.cast (by decide) (subExprMixed (figure8Inc 3 4) {uW} {lE, lF} (by decide) (colCopy1 s)))
            (.cast cutR_union_cutC.symm cutBodyK0)
            (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s)))))))

/-- **Form C (`splicedCore2`):** `UW` in `e₁`, `hu` in `e₂`, `{H, x, y, w, v}` outside (for `Hywv, Hxywv`). -/
private noncomputable def splicedCore2 (s : SplicedC3C4State) : TNExpr (figure8Inc 3 4) ∅ :=
  .cast (by decide)
    (.sumOut {lD, lE}
      (.mul (subExprMixed (figure8Inc 3 4) {uH, uX, uY, uW, uV} {lD, lE} (by decide) (colCore2Out s))
        (.cast (by decide : ({lD} : Finset (Fig8Leg 3 4)) ∪ {lE} = {lD, lE})
          (.genInvContr (R := cutR) (C := cutC) (S₁ := {lD}) (S₂ := {lE})
            (by decide) (by decide) (by decide) (by decide)
            (.cast (by decide) (subExprMixed (figure8Inc 3 4) {uU, uW} {lD, lF} (by decide) (colCopy1 s)))
            (.cast cutR_union_cutC.symm cutBodyK0)
            (.cast (by decide) (subExprMixed (figure8Inc 3 4) {uH, uU} {lA, lC, lE, lG} (by decide) (colCopy2 s)))))))

/-- **Bridge A ↔ B (`splicedMain_eq_core1`):** pulls `H, U` out of `e₁` via `genInv_mul_left` +
`genInv_sumOut_left` and merges them with `{x, y, v}` into `{H, U, x, y, v}`. -/
private lemma splicedMain_eq_core1 (s : SplicedC3C4State) :
    GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s) (splicedCore1 s) := by
  let Prem := unanchoredC3C4Prem
  let huExpr := subExprMixed (figure8Inc 3 4) {uH, uU} {lA, lC, lE, lG} (by decide) (colCopy1 s)
  let wExpr := subExprMixed (figure8Inc 3 4) {uW} {lE, lF} (by decide) (colCopy1 s)
  let extExpr := subExprMixed (figure8Inc 3 4) {uX, uY, uV} cutRC (by decide) (colExt s)
  let copy2Expr := subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s)
  let coreB : TNExpr (figure8Inc 3 4) ({lE} ∪ cutC) :=
    .genInvContr (R := cutR) (C := cutC) (S₁ := {lE}) (S₂ := cutC)
      (by decide) (by decide) (by decide) (by decide)
      (.cast (by decide) wExpr) (.cast cutR_union_cutC.symm cutBodyK0) (.cast cutR_union_cutC.symm copy2Expr)
  -- Pull `huExpr` into `coreB` on the left via `genInv_mul_left` + `genInv_sumOut_left`
  have hSplit1 : GenInvTNEq (figure8Inc 3 4) Prem
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s))
      (.cast (by decide) (.sumOut {lE} (.mul huExpr wExpr))) := by
    have hEqU : ({uH, uU} : Finset (Fig8Site 3 4)) ∪ {uW} = scHuw := by decide
    have hS := subExprMixed_split (Prem := Prem) (inc := figure8Inc 3 4)
      (B₁ := {uH, uU}) (B₂ := {uW}) (O₁ := {lA, lC, lE, lG}) (O₂ := {lE, lF}) (O := cutRC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (colCopy1 s)
    exact (subExprMixed_eq_of_eq hEqU.symm cutRC (by decide) (by decide) (colCopy1 s)).trans
      (hS.trans (sumOut_cast_set (by decide) _ _ _))
  have hPullL : GenInvTNEq (figure8Inc 3 4) Prem
      (.cast (by decide) (.sumOut {lE} (.mul huExpr coreB)))
      (.cast cutR_union_cutC
        (.genInvContr (R := cutR) (C := cutC) (S₁ := cutR) (S₂ := cutC)
          (by decide) (by decide) (by decide) (by decide)
          (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s)))
          (.cast cutR_union_cutC.symm cutBodyK0)
          (.cast cutR_union_cutC.symm copy2Expr))) := by
    have hMul := GenInvTNEq.genInv_mul_left (Prem := Prem) (inc := figure8Inc 3 4)
      (U := {lA, lC, lE, lG}) (S₁ := {lE}) (S₂ := cutC) (R := cutR) (C := cutC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      huExpr (.cast (by decide) wExpr) (.cast cutR_union_cutC.symm cutBodyK0) (.cast cutR_union_cutC.symm copy2Expr)
    have hSum := GenInvTNEq.genInv_sumOut_left (Prem := Prem) (inc := figure8Inc 3 4)
      (S₁ := ({lA, lC, lE, lG} : Finset _) ∪ {lE}) (S₂ := cutC) (R := cutR) (C := cutC)
      (by decide) (by decide) (by decide) (by decide)
      {lE} (by decide) (by decide)
      (.cast (Finset.union_assoc _ _ _).symm (.mul huExpr (.cast (by decide) wExpr)))
      (.cast cutR_union_cutC.symm cutBodyK0) (.cast cutR_union_cutC.symm copy2Expr)
    have hS1 : (({lA, lC, lE, lG} : Finset (Fig8Leg 3 4)) ∪ {lE}) \ {lE} = cutR := by decide
    let e1Sum : TNExpr (figure8Inc 3 4) ((({lA, lC, lE, lG} : Finset (Fig8Leg 3 4)) ∪ {lE}) \ {lE} ∪ cutC) :=
      .cast (by decide) (.sumOut {lE} (.cast (Finset.union_assoc _ _ _).symm
        (.mul huExpr (.cast (by decide : ({lE, lF} : Finset (Fig8Leg 3 4)) = {lE} ∪ cutC) wExpr))))
    have hCastS1 := genInvContr_cast_S1 (Prem := Prem) (inc := figure8Inc 3 4) hS1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide : (({lA, lC, lE, lG} ∪ {lE}) \ {lE}) ∪ cutC = cutRC) cutR_union_cutC
      e1Sum (.cast cutR_union_cutC.symm cutBodyK0) (.cast cutR_union_cutC.symm copy2Expr)
    have hInnerE1 : GenInvTNEq (figure8Inc 3 4) Prem
        (.cast (by rw [hS1]) e1Sum)
        (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s))) := by
      have c1 : GenInvTNEq (figure8Inc 3 4) Prem
          (.cast (by decide : (({lA, lC, lE, lG} ∪ {lE}) ∪ cutC) \ {lE} = cutRC)
            (.sumOut {lE} (.cast (Finset.union_assoc _ _ _).symm
              (.mul huExpr (.cast (by decide : ({lE, lF} : Finset (Fig8Leg 3 4)) = {lE} ∪ cutC) wExpr)))))
          (.cast (by decide) (.sumOut {lE} (.mul huExpr wExpr))) :=
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ {lE} _)).trans (.cast_cast _ _ _)).trans
          (sumOut_cast_congr _ _ (.mul_cast_right _ huExpr wExpr))
      exact (GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_cast _ _ _).symm.trans
        (.cast_congr _ (c1.trans hSplit1.symm)))
    exact ((sumOut_cast_congr _ _ hMul).trans
      ((GenInvTNEq.cast_congr _ hSum).trans (.cast_cast _ _ _))).trans
      (hCastS1.trans (.cast_congr _ (.genInv_congr _ _ _ _ hInnerE1 (.refl _) (.refl _))))
  -- Merge `extExpr * huExpr` into `subExprMixed {uH, uU, uX, uY, uV} {lE, lF}`
  have hMergeOut : GenInvTNEq (figure8Inc 3 4) Prem
      (.cast (by decide) (.sumOut {lA, lC, lG} (.mul extExpr huExpr)))
      (subExprMixed (figure8Inc 3 4) {uH, uU, uX, uY, uV} {lE, lF} (by decide) (colCore1Out s)) := by
    have hEqU : ({uX, uY, uV} : Finset (Fig8Site 3 4)) ∪ {uH, uU} = {uH, uU, uX, uY, uV} := by decide
    have hS := subExprMixed_split (Prem := Prem) (inc := figure8Inc 3 4)
      (B₁ := {uX, uY, uV}) (B₂ := {uH, uU}) (O₁ := cutRC) (O₂ := {lA, lC, lE, lG}) (O := {lE, lF})
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (colCore1Out s)
    have hC1 : GenInvTNEq (figure8Inc 3 4) Prem extExpr
        (subExprMixed (figure8Inc 3 4) {uX, uY, uV} cutRC (by decide) (colCore1Out s)) :=
      subExprMixed_congr _ _ _ (fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rfl)
    have hC2 : GenInvTNEq (figure8Inc 3 4) Prem huExpr
        (subExprMixed (figure8Inc 3 4) {uH, uU} {lA, lC, lE, lG} (by decide) (colCore1Out s)) :=
      subExprMixed_congr _ _ _ (fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rfl)
    exact ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hC1 hC2))).trans
      (sumOut_cast_set (by decide) _ _ _)).trans
      (hS.symm.trans (subExprMixed_eq_of_eq hEqU {lE, lF} (by decide) (by decide) (colCore1Out s)))
  -- Assemble `splicedMain s` ↔ `splicedCore1 s`
  have hLHS : GenInvTNEq (figure8Inc 3 4) Prem (splicedMain s)
      (.cast (by decide) (.sumOut ({lA, lC, lG} ∪ {lE, lF}) (.mul (.mul extExpr huExpr) coreB))) := by
    unfold splicedMain
    refine (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) hPullL.symm))).trans ?_
    refine (sumOut_cast_congr _ _ (.mul_cast_right _ extExpr _)).trans ?_
    refine (sumOut_cast_congr _ _ (mul_sumOut_left {lE} (by decide) extExpr (.mul huExpr coreB))).trans ?_
    refine ((GenInvTNEq.cast_congr _ (.sumOut_sumOut {lE} cutRC _)).trans (.cast_cast _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ (.mul_assoc_symm extExpr huExpr coreB)).trans ?_
    exact sumOut_cast_set (by decide) _ _ _
  have hRHS : GenInvTNEq (figure8Inc 3 4) Prem (splicedCore1 s)
      (.cast (by decide) (.sumOut ({lA, lC, lG} ∪ {lE, lF}) (.mul (.mul extExpr huExpr) coreB))) := by
    unfold splicedCore1
    refine (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hMergeOut.symm (.refl _)))).trans ?_
    refine (sumOut_cast_congr _ _ (mul_cast_both _ _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ (mul_sumOut_right {lA, lC, lG} (by decide) (.mul extExpr huExpr) coreB)).trans ?_
    exact (GenInvTNEq.cast_congr _ (.sumOut_sumOut {lA, lC, lG} {lE, lF} _)).trans (.cast_cast _ _ _)
  exact hLHS.trans hRHS.symm

/-- **Bridge A ↔ C (`splicedMain_eq_core2`):** pulls `H` out of `e₁`, pulls `w` out of `e₂`,
and merges `{H, w}` with `{x, y, v}` into `{H, x, y, w, v}`! -/
private lemma splicedMain_eq_core2 (s : SplicedC3C4State) :
    GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s) (splicedCore2 s) := by
  let Prem := unanchoredC3C4Prem
  let hExpr := subExprMixed (figure8Inc 3 4) {uH} {lA, lC, lD, lG} (by decide) (colCopy1 s)
  let uwExpr := subExprMixed (figure8Inc 3 4) {uU, uW} {lD, lF} (by decide) (colCopy1 s)
  let hu2Expr := subExprMixed (figure8Inc 3 4) {uH, uU} {lA, lC, lE, lG} (by decide) (colCopy2 s)
  let w2Expr := subExprMixed (figure8Inc 3 4) {uW} {lE, lF} (by decide) (colCopy2 s)
  let extExpr := subExprMixed (figure8Inc 3 4) {uX, uY, uV} cutRC (by decide) (colExt s)
  let coreC : TNExpr (figure8Inc 3 4) ({lD} ∪ {lE}) :=
    .genInvContr (R := cutR) (C := cutC) (S₁ := {lD}) (S₂ := {lE})
      (by decide) (by decide) (by decide) (by decide)
      (.cast (by decide) uwExpr) (.cast cutR_union_cutC.symm cutBodyK0) (.cast (by decide) hu2Expr)
  let midGen : TNExpr (figure8Inc 3 4) (cutR ∪ {lE}) :=
    .genInvContr (R := cutR) (C := cutC) (S₁ := cutR) (S₂ := {lE})
      (by decide) (by decide) (by decide) (by decide)
      (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s)))
      (.cast cutR_union_cutC.symm cutBodyK0) (.cast (by decide) hu2Expr)
  -- Step 1: Pull `hExpr` into `coreC` on the left → `midGen`
  have hSplitH : GenInvTNEq (figure8Inc 3 4) Prem
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s))
      (.cast (by decide) (.sumOut {lD} (.mul hExpr uwExpr))) := by
    have hEqU : ({uH} : Finset (Fig8Site 3 4)) ∪ {uU, uW} = scHuw := by decide
    have hS := subExprMixed_split (Prem := Prem) (inc := figure8Inc 3 4)
      (B₁ := {uH}) (B₂ := {uU, uW}) (O₁ := {lA, lC, lD, lG}) (O₂ := {lD, lF}) (O := cutRC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (colCopy1 s)
    exact (subExprMixed_eq_of_eq hEqU.symm cutRC (by decide) (by decide) (colCopy1 s)).trans
      (hS.trans (sumOut_cast_set (by decide) _ _ _))
  have hPullH : GenInvTNEq (figure8Inc 3 4) Prem
      (.cast (by decide) (.sumOut {lD} (.mul hExpr coreC)))
      (.cast rfl midGen) := by
    have hMul := GenInvTNEq.genInv_mul_left (Prem := Prem) (inc := figure8Inc 3 4)
      (U := {lA, lC, lD, lG}) (S₁ := {lD}) (S₂ := {lE}) (R := cutR) (C := cutC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hExpr (.cast (by decide) uwExpr) (.cast cutR_union_cutC.symm cutBodyK0) (.cast (by decide) hu2Expr)
    have hSum := GenInvTNEq.genInv_sumOut_left (Prem := Prem) (inc := figure8Inc 3 4)
      (S₁ := ({lA, lC, lD, lG} : Finset _) ∪ {lD}) (S₂ := {lE}) (R := cutR) (C := cutC)
      (by decide) (by decide) (by decide) (by decide)
      {lD} (by decide) (by decide)
      (.cast (Finset.union_assoc _ _ _).symm (.mul hExpr (.cast (by decide) uwExpr)))
      (.cast cutR_union_cutC.symm cutBodyK0) (.cast (by decide) hu2Expr)
    have hS1 : (({lA, lC, lD, lG} : Finset (Fig8Leg 3 4)) ∪ {lD}) \ {lD} = cutR := by decide
    let e1Sum : TNExpr (figure8Inc 3 4) ((({lA, lC, lD, lG} : Finset (Fig8Leg 3 4)) ∪ {lD}) \ {lD} ∪ cutC) :=
      .cast (by decide) (.sumOut {lD} (.cast (Finset.union_assoc _ _ _).symm
        (.mul hExpr (.cast (by decide : ({lD, lF} : Finset (Fig8Leg 3 4)) = {lD} ∪ cutC) uwExpr))))
    have hCastS1 := genInvContr_cast_S1 (Prem := Prem) (inc := figure8Inc 3 4) hS1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide : (({lA, lC, lD, lG} ∪ {lD}) \ {lD}) ∪ {lE} = cutR ∪ {lE}) rfl
      e1Sum (.cast cutR_union_cutC.symm cutBodyK0) (.cast (by decide) hu2Expr)
    have hInnerE1 : GenInvTNEq (figure8Inc 3 4) Prem
        (.cast (by rw [hS1]) e1Sum)
        (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s))) := by
      have c1 : GenInvTNEq (figure8Inc 3 4) Prem
          (.cast (by decide : (({lA, lC, lD, lG} ∪ {lD}) ∪ cutC) \ {lD} = cutRC)
            (.sumOut {lD} (.cast (Finset.union_assoc _ _ _).symm
              (.mul hExpr (.cast (by decide : ({lD, lF} : Finset (Fig8Leg 3 4)) = {lD} ∪ cutC) uwExpr)))))
          (.cast (by decide) (.sumOut {lD} (.mul hExpr uwExpr))) :=
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ {lD} _)).trans (.cast_cast _ _ _)).trans
          (sumOut_cast_congr _ _ (.mul_cast_right _ hExpr uwExpr))
      exact (GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_cast _ _ _).symm.trans
        (.cast_congr _ (c1.trans hSplitH.symm)))
    exact ((sumOut_cast_congr _ _ hMul).trans
      ((GenInvTNEq.cast_congr _ hSum).trans (.cast_cast _ _ _))).trans
      (hCastS1.trans (.cast_congr _ (.genInv_congr _ _ _ _ hInnerE1 (.refl _) (.refl _))))
  -- Step 2: Pull `w2Expr` into `midGen` on the right → `Form A`'s `genInvContr`
  have hSplitW2 : GenInvTNEq (figure8Inc 3 4) Prem
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s))
      (.cast (by decide) (.sumOut {lE} (.mul hu2Expr w2Expr))) := by
    have hEqU : ({uH, uU} : Finset (Fig8Site 3 4)) ∪ {uW} = scHuw := by decide
    have hS := subExprMixed_split (Prem := Prem) (inc := figure8Inc 3 4)
      (B₁ := {uH, uU}) (B₂ := {uW}) (O₁ := {lA, lC, lE, lG}) (O₂ := {lE, lF}) (O := cutRC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (colCopy2 s)
    exact (subExprMixed_eq_of_eq hEqU.symm cutRC (by decide) (by decide) (colCopy2 s)).trans
      (hS.trans (sumOut_cast_set (by decide) _ _ _))
  have hPullW2 : GenInvTNEq (figure8Inc 3 4) Prem
      (.cast (by decide) (.sumOut {lE} (.mul midGen w2Expr)))
      (.cast cutR_union_cutC
        (.genInvContr (R := cutR) (C := cutC) (S₁ := cutR) (S₂ := cutC)
          (by decide) (by decide) (by decide) (by decide)
          (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s)))
          (.cast cutR_union_cutC.symm cutBodyK0)
          (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s))))) := by
    have hMul := GenInvTNEq.genInv_mul_right (Prem := Prem) (inc := figure8Inc 3 4)
      (S₁ := cutR) (S₂ := {lE}) (V := {lE, lF}) (R := cutR) (C := cutC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s)))
      (.cast cutR_union_cutC.symm cutBodyK0) (.cast (by decide) hu2Expr) w2Expr
    have hSum := GenInvTNEq.genInv_sumOut_right (Prem := Prem) (inc := figure8Inc 3 4)
      (S₁ := cutR) (S₂ := ({lE} : Finset _) ∪ {lE, lF}) (R := cutR) (C := cutC)
      (by decide) (by decide) (by decide) (by decide)
      {lE} (by decide) (by decide)
      (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s)))
      (.cast cutR_union_cutC.symm cutBodyK0)
      (.cast (Finset.union_assoc _ _ _) (.mul (.cast (by decide) hu2Expr) w2Expr))
    have hS2 : (({lE} : Finset (Fig8Leg 3 4)) ∪ {lE, lF}) \ {lE} = cutC := by decide
    let e2Sum : TNExpr (figure8Inc 3 4) (cutR ∪ ((({lE} : Finset (Fig8Leg 3 4)) ∪ {lE, lF}) \ {lE})) :=
      .cast (by decide) (.sumOut {lE} (.cast (Finset.union_assoc _ _ _)
        (.mul (.cast (by decide : ({lA, lC, lE, lG} : Finset (Fig8Leg 3 4)) = cutR ∪ {lE}) hu2Expr) w2Expr)))
    have hCastS2 := genInvContr_cast_S2 (Prem := Prem) (inc := figure8Inc 3 4) hS2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide : cutR ∪ (({lE} ∪ {lE, lF}) \ {lE}) = cutRC) cutR_union_cutC
      (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s)))
      (.cast cutR_union_cutC.symm cutBodyK0) e2Sum
    have hInnerE2 : GenInvTNEq (figure8Inc 3 4) Prem
        (.cast (by rw [hS2]) e2Sum)
        (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s))) := by
      have c1 : GenInvTNEq (figure8Inc 3 4) Prem
          (.cast (by decide : (cutR ∪ ({lE} ∪ {lE, lF})) \ {lE} = cutRC)
            (.sumOut {lE} (.cast (Finset.union_assoc _ _ _)
              (.mul (.cast (by decide : ({lA, lC, lE, lG} : Finset (Fig8Leg 3 4)) = cutR ∪ {lE}) hu2Expr) w2Expr))))
          (.cast (by decide) (.sumOut {lE} (.mul hu2Expr w2Expr))) :=
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ {lE} _)).trans (.cast_cast _ _ _)).trans
          (sumOut_cast_congr _ _ (.mul_cast_left _ hu2Expr w2Expr))
      exact (GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_cast _ _ _).symm.trans
        (.cast_congr _ (c1.trans hSplitW2.symm)))
    exact ((sumOut_cast_congr _ _ hMul).trans
      ((GenInvTNEq.cast_congr _ hSum).trans (.cast_cast _ _ _))).trans
      (hCastS2.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) hInnerE2)))
  -- Step 3: Merge `extExpr * hExpr * w2Expr` into `subExprMixed {uH, uX, uY, uW, uV} {lD, lE}`
  have hMergeHxyv : GenInvTNEq (figure8Inc 3 4) Prem
      (.cast (by decide) (.sumOut {lA, lC, lG} (.mul extExpr hExpr)))
      (subExprMixed (figure8Inc 3 4) {uH, uX, uY, uV} {lD, lF} (by decide) (colCore2Out s)) := by
    have hEqU : ({uX, uY, uV} : Finset (Fig8Site 3 4)) ∪ {uH} = {uH, uX, uY, uV} := by decide
    have hS := subExprMixed_split (Prem := Prem) (inc := figure8Inc 3 4)
      (B₁ := {uX, uY, uV}) (B₂ := {uH}) (O₁ := cutRC) (O₂ := {lA, lC, lD, lG}) (O := {lD, lF})
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (colCore2Out s)
    have hC1 : GenInvTNEq (figure8Inc 3 4) Prem extExpr
        (subExprMixed (figure8Inc 3 4) {uX, uY, uV} cutRC (by decide) (colCore2Out s)) :=
      subExprMixed_congr _ _ _ (fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rfl)
    have hC2 : GenInvTNEq (figure8Inc 3 4) Prem hExpr
        (subExprMixed (figure8Inc 3 4) {uH} {lA, lC, lD, lG} (by decide) (colCore2Out s)) :=
      subExprMixed_congr _ _ _ (fun e he => by rw [Finset.mem_singleton.mp he]; rfl)
    exact ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hC1 hC2))).trans
      (sumOut_cast_set (by decide) _ _ _)).trans
      (hS.symm.trans (subExprMixed_eq_of_eq hEqU {lD, lF} (by decide) (by decide) (colCore2Out s)))
  have hMergeAll : GenInvTNEq (figure8Inc 3 4) Prem
      (.cast (by decide) (.sumOut ({lA, lC, lG} ∪ {lF}) (.mul (.mul extExpr hExpr) w2Expr)))
      (subExprMixed (figure8Inc 3 4) {uH, uX, uY, uW, uV} {lD, lE} (by decide) (colCore2Out s)) := by
    have hEqU : ({uH, uX, uY, uV} : Finset (Fig8Site 3 4)) ∪ {uW} = {uH, uX, uY, uW, uV} := by decide
    have hS := subExprMixed_split (Prem := Prem) (inc := figure8Inc 3 4)
      (B₁ := {uH, uX, uY, uV}) (B₂ := {uW}) (O₁ := {lD, lF}) (O₂ := {lE, lF}) (O := {lD, lE})
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (colCore2Out s)
    have hCW : GenInvTNEq (figure8Inc 3 4) Prem w2Expr
        (subExprMixed (figure8Inc 3 4) {uW} {lE, lF} (by decide) (colCore2Out s)) :=
      subExprMixed_congr _ _ _ (fun e he => by rw [Finset.mem_singleton.mp he]; rfl)
    have h1 : GenInvTNEq (figure8Inc 3 4) Prem
        (.cast (by decide : ((cutRC ∪ {lA, lC, lD, lG}) ∪ {lE, lF}) \ ({lA, lC, lG} ∪ {lF}) = {lD, lE})
          (.sumOut ({lA, lC, lG} ∪ {lF}) (.mul (.mul extExpr hExpr) w2Expr)))
        (.cast (by decide : (({lD, lF} : Finset (Fig8Leg 3 4)) ∪ {lE, lF}) \ {lF} = {lD, lE})
          (.sumOut {lF} (.mul (.cast (by decide : (cutRC ∪ {lA, lC, lD, lG}) \ {lA, lC, lG} = {lD, lF})
            (.sumOut {lA, lC, lG} (.mul extExpr hExpr))) w2Expr))) := by
      refine ((GenInvTNEq.cast_congr _ (.sumOut_split {lA, lC, lG} {lF} _)).trans (.cast_cast _ _ _)).trans ?_
      refine (sumOut_cast_congr _ _ (GenInvTNEq.sumOut_mul_pull_right {lA, lC, lG} (by decide) (.mul extExpr hExpr) w2Expr)).trans ?_
      exact (sumOut_cast_congr _ _ (GenInvTNEq.mul_cast_left
        (by decide : (cutRC ∪ {lA, lC, lD, lG}) \ {lA, lC, lG} = {lD, lF}) _ w2Expr)).symm
    exact h1.trans (((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hMergeHxyv hCW))).trans
      (sumOut_cast_set (by decide) _ _ _)).trans
      (hS.symm.trans (subExprMixed_eq_of_eq hEqU {lD, lE} (by decide) (by decide) (colCore2Out s))))
  -- Step 4: Match both sides at `sumOut ({lA,lC,lG,lF} ∪ {lD,lE}) (((extExpr * hExpr) * w2Expr) * coreC)`
  have hReassoc : GenInvTNEq (figure8Inc 3 4) Prem
      (.mul extExpr (.mul (.mul hExpr coreC) w2Expr))
      (.cast (by decide) (.mul (.mul (.mul extExpr hExpr) w2Expr) coreC)) := by
    have a1 : GenInvTNEq (figure8Inc 3 4) Prem (.mul (.mul hExpr coreC) w2Expr)
        (.cast (by decide) (.mul hExpr (.mul w2Expr coreC))) :=
      (GenInvTNEq.mul_assoc hExpr coreC w2Expr).trans
        ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr (.refl hExpr) (.mul_comm coreC w2Expr)).trans
          (.mul_cast_right _ hExpr _))).trans (.cast_cast _ _ _))
    have a2 : GenInvTNEq (figure8Inc 3 4) Prem (.mul extExpr (.mul hExpr (.mul w2Expr coreC)))
        (.cast (by decide) (.mul (.mul (.mul extExpr hExpr) w2Expr) coreC)) :=
      (GenInvTNEq.mul_assoc_symm extExpr hExpr (.mul w2Expr coreC)).trans
        ((GenInvTNEq.cast_congr _ (.mul_assoc_symm (.mul extExpr hExpr) w2Expr coreC)).trans (.cast_cast _ _ _))
    exact ((GenInvTNEq.mul_congr (.refl extExpr) a1).trans (.mul_cast_right _ extExpr _)).trans
      ((GenInvTNEq.cast_congr _ a2).trans (.cast_cast _ _ _))
  have hLHS : GenInvTNEq (figure8Inc 3 4) Prem (splicedMain s)
      (.cast (by decide) (.sumOut (({lA, lC, lG} ∪ {lF}) ∪ {lD, lE})
        (.mul (.mul (.mul extExpr hExpr) w2Expr) coreC))) := by
    unfold splicedMain
    have hPullH' : GenInvTNEq (figure8Inc 3 4) Prem midGen
        (.cast (by decide) (.sumOut {lD} (.mul hExpr coreC))) :=
      (GenInvTNEq.cast_rfl midGen).symm.trans hPullH.symm
    refine (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (.refl extExpr) hPullW2.symm))).trans ?_
    refine (sumOut_cast_congr _ _ (.mul_cast_right _ extExpr _)).trans ?_
    refine (sumOut_cast_congr _ _ (mul_sumOut_left {lE} (by decide) extExpr (.mul midGen w2Expr))).trans ?_
    refine ((GenInvTNEq.cast_congr _ (.sumOut_sumOut {lE} cutRC _)).trans (.cast_cast _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr (.refl extExpr)
      ((GenInvTNEq.mul_congr hPullH' (.refl w2Expr)).trans (.mul_cast_left _ _ w2Expr))).trans
      (.mul_cast_right _ extExpr _))).trans ?_
    refine (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr (.refl extExpr)
      (mul_sumOut_right {lD} (by decide) (.mul hExpr coreC) w2Expr)).trans (.mul_cast_right _ extExpr _))).trans ?_
    refine (sumOut_cast_congr _ _ (mul_sumOut_left {lD} (by decide) extExpr (.mul (.mul hExpr coreC) w2Expr))).trans ?_
    refine ((GenInvTNEq.cast_congr _ (.sumOut_sumOut {lD} ({lE} ∪ cutRC) _)).trans (.cast_cast _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ hReassoc).trans ?_
    exact sumOut_cast_set (by decide) _ _ _
  have hRHS : GenInvTNEq (figure8Inc 3 4) Prem (splicedCore2 s)
      (.cast (by decide) (.sumOut (({lA, lC, lG} ∪ {lF}) ∪ {lD, lE})
        (.mul (.mul (.mul extExpr hExpr) w2Expr) coreC))) := by
    unfold splicedCore2
    refine (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hMergeAll.symm (.refl _)))).trans ?_
    refine (sumOut_cast_congr _ _ (mul_cast_both _ _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ (mul_sumOut_right ({lA, lC, lG} ∪ {lF}) (by decide)
      (.mul (.mul extExpr hExpr) w2Expr) coreC)).trans ?_
    exact (GenInvTNEq.cast_congr _ (.sumOut_sumOut ({lA, lC, lG} ∪ {lF}) {lD, lE} _)).trans (.cast_cast _ _ _)
  exact hLHS.trans hRHS.symm

/-- Endpoint closure: at both monochromatic states `const false` and `const true`, `splicedMain`
collapses to `fullExpr (figure8Inc 3 4) b` via `genInv_self` (and 1 `premiseSwap` on `huw` at `true`). -/
private lemma splicedMain_const (b : Bool) :
    GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem
      (splicedMain (.const b)) (fullExpr (figure8Inc 3 4) b) := by
  let Prem := unanchoredC3C4Prem
  have hP_huw : (scHuw, cutRC) ∈ Prem := by
    have hB : boundaryLegs (figure8Inc 3 4) scHuw = cutRC := by decide
    rw [← hB]; exact Finset.mem_image.mpr ⟨scHuw, by simp [unanchoredC3C4Scopes], rfl⟩
  have hCopy1 : GenInvTNEq (figure8Inc 3 4) Prem
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 (.const b)))
      (subExpr (figure8Inc 3 4) scHuw cutRC (by decide) b) :=
    (subExprMixed_congr _ _ _ (fun e _ => by simp [colCopy1, SplicedC3C4State.const])).trans
      (subExprMixed_const _ _ _ b)
  have hCopy2 : GenInvTNEq (figure8Inc 3 4) Prem
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 (.const b)))
      (subExpr (figure8Inc 3 4) scHuw cutRC (by decide) b) :=
    (subExprMixed_congr _ _ _ (fun e _ => by simp [colCopy2, SplicedC3C4State.const])).trans
      (subExprMixed_const _ _ _ b)
  have hBody : GenInvTNEq (figure8Inc 3 4) Prem cutBodyK0
      (subExpr (figure8Inc 3 4) scHuw cutRC (by decide) b) := by
    cases b
    · exact .refl _
    · exact .premiseSwap hP_huw (by decide)
  have hExt : GenInvTNEq (figure8Inc 3 4) Prem
      (subExprMixed (figure8Inc 3 4) {uX, uY, uV} cutRC (by decide) (colExt (.const b)))
      (subExprMixed (figure8Inc 3 4) {uX, uY, uV} cutRC (by decide) (fun _ => b)) :=
    subExprMixed_congr _ _ _ (fun e _ => by simp [colExt, SplicedC3C4State.const])
  have hG : GenInvTNEq (figure8Inc 3 4) Prem
      (.cast cutR_union_cutC
        (.genInvContr (R := cutR) (C := cutC) (S₁ := cutR) (S₂ := cutC)
          (by decide) (by decide) (by decide) (by decide)
          (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 (.const b))))
          (.cast cutR_union_cutC.symm cutBodyK0)
          (.cast cutR_union_cutC.symm (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 (.const b))))))
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (fun _ => b)) := by
    refine ((GenInvTNEq.cast_congr _ (.genInv_congr _ _ _ _
      (.cast_congr _ hCopy1) (.cast_congr _ hBody) (.cast_congr _ hCopy2))).trans
      ((GenInvTNEq.cast_congr _ (.genInv_self _ _)).trans (.cast_inv _ _))).trans
      (subExprMixed_const scHuw cutRC (by decide) b).symm
  have hEqU : ({uX, uY, uV} : Finset (Fig8Site 3 4)) ∪ scHuw = Finset.univ := by decide
  have hSplit := subExprMixed_split (Prem := Prem) (inc := figure8Inc 3 4)
    (B₁ := {uX, uY, uV}) (B₂ := scHuw) (O₁ := cutRC) (O₂ := cutRC) (O := ∅)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => b)
  unfold splicedMain
  refine (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hExt hG))).trans ?_
  refine (sumOut_cast_set (by decide : cutRC = (cutRC ∪ cutRC) \ ∅)
    _ (by decide : (cutRC ∪ cutRC) \ ((cutRC ∪ cutRC) \ ∅) = ∅) _).trans ?_
  exact hSplit.symm.trans ((subExprMixed_eq_of_eq hEqU ∅ (by decide) (by decide) (fun _ => b)).trans
    (subExprMixed_const Finset.univ ∅ (Finset.empty_subset _) b))

/-! ### 3b. The 7 Legal Spliced Step Rules & 12-Step Pure `GenInvTNEq` Proof -/

private lemma step_huw {s₁ s₂ : SplicedC3C4State} {b : Bool}
    (h1 : s₁.ch = b ∧ s₁.cu = b ∧ s₁.cw = b)
    (h2 : s₂ = { s₁ with ch := !b, cu := !b, cw := !b }) :
    GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s₁) (splicedMain s₂) := by
  subst h2
  have hP : (scHuw, cutRC) ∈ unanchoredC3C4Prem := by
    have hB : boundaryLegs (figure8Inc 3 4) scHuw = cutRC := by decide
    rw [← hB]; exact Finset.mem_image.mpr ⟨scHuw, by simp [unanchoredC3C4Scopes], rfl⟩
  have hSw : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s₁))
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 { s₁ with ch := !b, cu := !b, cw := !b })) :=
    subExprMixed_switch_step (by decide) (Finset.Subset.refl _) (by decide) hP (by decide) (by decide)
      (b := b)
      (fun e he => by
        simp only [scHuw, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp [colCopy2, h1.1, h1.2.1, h1.2.2])
      (fun e he => by
        simp only [scHuw, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp [colCopy2])
      (fun e he => by simp at he)
  unfold splicedMain
  exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _)
    (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) (.cast_congr _ hSw)))))

private lemma step_HUW {s₁ s₂ : SplicedC3C4State} {b : Bool}
    (h1 : s₁.cH = b ∧ s₁.cU = b ∧ s₁.cW = b)
    (h2 : s₂ = { s₁ with cH := !b, cU := !b, cW := !b }) :
    GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s₁) (splicedMain s₂) := by
  subst h2
  have hP : (scHuw, cutRC) ∈ unanchoredC3C4Prem := by
    have hB : boundaryLegs (figure8Inc 3 4) scHuw = cutRC := by decide
    rw [← hB]; exact Finset.mem_image.mpr ⟨scHuw, by simp [unanchoredC3C4Scopes], rfl⟩
  have hSw : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 s₁))
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy1 { s₁ with cH := !b, cU := !b, cW := !b })) :=
    subExprMixed_switch_step (by decide) (Finset.Subset.refl _) (by decide) hP (by decide) (by decide)
      (b := b)
      (fun e he => by
        simp only [scHuw, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp [colCopy1, h1.1, h1.2.1, h1.2.2])
      (fun e he => by
        simp only [scHuw, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp [colCopy1])
      (fun e he => by simp at he)
  unfold splicedMain
  exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _)
    (.cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ hSw) (.refl _) (.refl _)))))

private lemma step_core1_generic {A : Finset (Fig8Site 3 4)} {O : Finset (Fig8Leg 3 4)}
    (hASub : A ⊆ {uH, uU, uX, uY, uV}) (hOA : O ⊆ A.biUnion (figure8Inc 3 4))
    (hP : (A, O) ∈ unanchoredC3C4Prem)
    (hD1 : Disjoint (({uH, uU, uX, uY, uV} \ A).biUnion (figure8Inc 3 4)) (A.biUnion (figure8Inc 3 4) \ O))
    (hD2 : Disjoint ({lE, lF} : Finset (Fig8Leg 3 4)) (A.biUnion (figure8Inc 3 4) \ O))
    {s₁ s₂ : SplicedC3C4State} {b : Bool}
    (hW : s₁.cW = s₂.cW) (h2 : s₁.ch = s₂.ch ∧ s₁.cu = s₂.cu ∧ s₁.cw = s₂.cw)
    (hc1 : ∀ e ∈ A, colCore1Out s₁ e = b)
    (hc2 : ∀ e ∈ A, colCore1Out s₂ e = !b)
    (hout : ∀ e ∈ ({uH, uU, uX, uY, uV} : Finset (Fig8Site 3 4)) \ A, colCore1Out s₁ e = colCore1Out s₂ e) :
    GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s₁) (splicedMain s₂) := by
  have hSw := subExprMixed_switch_step (Prem := unanchoredC3C4Prem) (inc := figure8Inc 3 4)
    (B := {uH, uU, uX, uY, uV}) (O_B := {lE, lF}) (by decide) hASub hOA hP hD1 hD2 hc1 hc2 hout
  have hCW : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem
      (subExprMixed (figure8Inc 3 4) {uW} {lE, lF} (by decide) (colCopy1 s₁))
      (subExprMixed (figure8Inc 3 4) {uW} {lE, lF} (by decide) (colCopy1 s₂)) :=
    subExprMixed_congr _ _ _ (fun e he => by
      have hWH : uW ≠ uH := by decide
      have hWU : uW ≠ uU := by decide
      rw [Finset.mem_singleton.mp he]; simp [colCopy1, hWH, hWU, hW])
  have hC2 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s₁))
      (subExprMixed (figure8Inc 3 4) scHuw cutRC (by decide) (colCopy2 s₂)) :=
    subExprMixed_congr _ _ _ (fun e he => by
      simp only [scHuw, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [colCopy2, h2.1, h2.2.1, h2.2.2])
  have hCore : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedCore1 s₁) (splicedCore1 s₂) := by
    unfold splicedCore1
    exact .cast_congr _ (.sumOut_congr _ (.mul_congr hSw
      (.cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ hCW) (.refl _) (.cast_congr _ hC2)))))
  exact (splicedMain_eq_core1 s₁).trans (hCore.trans (splicedMain_eq_core1 s₂).symm)

private lemma step_core2_generic {A : Finset (Fig8Site 3 4)} {O : Finset (Fig8Leg 3 4)}
    (hASub : A ⊆ {uH, uX, uY, uW, uV}) (hOA : O ⊆ A.biUnion (figure8Inc 3 4))
    (hP : (A, O) ∈ unanchoredC3C4Prem)
    (hD1 : Disjoint (({uH, uX, uY, uW, uV} \ A).biUnion (figure8Inc 3 4)) (A.biUnion (figure8Inc 3 4) \ O))
    (hD2 : Disjoint ({lD, lE} : Finset (Fig8Leg 3 4)) (A.biUnion (figure8Inc 3 4) \ O))
    {s₁ s₂ : SplicedC3C4State} {b : Bool}
    (hUW : s₁.cU = s₂.cU ∧ s₁.cW = s₂.cW) (hhu : s₁.ch = s₂.ch ∧ s₁.cu = s₂.cu)
    (hc1 : ∀ e ∈ A, colCore2Out s₁ e = b)
    (hc2 : ∀ e ∈ A, colCore2Out s₂ e = !b)
    (hout : ∀ e ∈ ({uH, uX, uY, uW, uV} : Finset (Fig8Site 3 4)) \ A, colCore2Out s₁ e = colCore2Out s₂ e) :
    GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s₁) (splicedMain s₂) := by
  have hSw := subExprMixed_switch_step (Prem := unanchoredC3C4Prem) (inc := figure8Inc 3 4)
    (B := {uH, uX, uY, uW, uV}) (O_B := {lD, lE}) (by decide) hASub hOA hP hD1 hD2 hc1 hc2 hout
  have hCUW : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem
      (subExprMixed (figure8Inc 3 4) {uU, uW} {lD, lF} (by decide) (colCopy1 s₁))
      (subExprMixed (figure8Inc 3 4) {uU, uW} {lD, lF} (by decide) (colCopy1 s₂)) :=
    subExprMixed_congr _ _ _ (fun e he => by
      have hUH : uU ≠ uH := by decide
      have hWH : uW ≠ uH := by decide
      have hWU : uW ≠ uU := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp [colCopy1, hUH, hUW.1]
      · simp [colCopy1, hWH, hWU, hUW.2])
  have hChu : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem
      (subExprMixed (figure8Inc 3 4) {uH, uU} {lA, lC, lE, lG} (by decide) (colCopy2 s₁))
      (subExprMixed (figure8Inc 3 4) {uH, uU} {lA, lC, lE, lG} (by decide) (colCopy2 s₂)) :=
    subExprMixed_congr _ _ _ (fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [colCopy2, hhu.1, hhu.2])
  have hCore : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedCore2 s₁) (splicedCore2 s₂) := by
    unfold splicedCore2
    exact .cast_congr _ (.sumOut_congr _ (.mul_congr hSw
      (.cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ hCUW) (.refl _) (.cast_congr _ hChu)))))
  exact (splicedMain_eq_core2 s₁).trans (hCore.trans (splicedMain_eq_core2 s₂).symm)

private lemma mem_unanchoredPrem {A : Finset (Fig8Site 3 4)} {O : Finset (Fig8Leg 3 4)}
    (hA : A ∈ unanchoredC3C4Scopes) (hO : boundaryLegs (figure8Inc 3 4) A = O) :
    (A, O) ∈ unanchoredC3C4Prem :=
  Finset.mem_image.mpr ⟨A, hA, by rw [hO]⟩

/-- **HEADLINE THEOREM 3A (`unanchoredC3C4_genInvTNEq`, `18b-wedge-unanchored.md`):**
The 6-premise unanchored non-rectangular `C₃ ∨ C₄` family `{hxu, hxywv, hyu, hywv, huv, huw}`
compiles via the 12-step hub-duplicated trace
`[Hxywv, Hywv, HyU, HxU, HvU, huw, Hywv, Hxywv, HxU, HUW, Hywv, Hxywv]`
into pure fixed-leg `GenInvTNEq`! -/
theorem unanchoredC3C4_genInvTNEq :
    GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem
      (fullExpr (figure8Inc 3 4) false) (fullExpr (figure8Inc 3 4) true) := by
  let s0  : SplicedC3C4State := ⟨false, false, false, false, false, false, false, false, false⟩
  let s1  : SplicedC3C4State := ⟨true,  false, false, false, false, true,  true,  true,  true⟩
  let s2  : SplicedC3C4State := ⟨false, false, false, false, false, false, true,  false, false⟩
  let s3  : SplicedC3C4State := ⟨true,  true,  false, false, false, false, true,  true,  false⟩
  let s4  : SplicedC3C4State := ⟨false, false, false, false, false, false, false, true,  false⟩
  let s5  : SplicedC3C4State := ⟨true,  true,  false, false, false, false, false, true,  true⟩
  let s6  : SplicedC3C4State := ⟨true,  true,  false, true,  true,  true,  false, true,  true⟩
  let s7  : SplicedC3C4State := ⟨false, true,  false, true,  true,  false, false, false, false⟩
  let s8  : SplicedC3C4State := ⟨true,  true,  false, true,  true,  true,  true,  true,  true⟩
  let s9  : SplicedC3C4State := ⟨false, false, false, true,  true,  true,  false, true,  true⟩
  let s10 : SplicedC3C4State := ⟨true,  true,  true,  true,  true,  true,  false, true,  true⟩
  let s11 : SplicedC3C4State := ⟨false, true,  true,  true,  true,  false, false, false, false⟩
  let s12 : SplicedC3C4State := ⟨true,  true,  true,  true,  true,  true,  true,  true,  true⟩
  have hP_hxu   : (scHxu,   {lB, lC, lE, lG}) ∈ unanchoredC3C4Prem := mem_unanchoredPrem (by simp [unanchoredC3C4Scopes]) (by decide)
  have hP_hxywv : (scHxywv, {lD, lE})         ∈ unanchoredC3C4Prem := mem_unanchoredPrem (by simp [unanchoredC3C4Scopes]) (by decide)
  have hP_hyu   : (scHyu,   {lA, lB, lE, lG}) ∈ unanchoredC3C4Prem := mem_unanchoredPrem (by simp [unanchoredC3C4Scopes]) (by decide)
  have hP_hywv  : (scHywv,  {lA, lB, lD, lE}) ∈ unanchoredC3C4Prem := mem_unanchoredPrem (by simp [unanchoredC3C4Scopes]) (by decide)
  have hP_huv   : (scHuv,   {lA, lC, lE, lF}) ∈ unanchoredC3C4Prem := mem_unanchoredPrem (by simp [unanchoredC3C4Scopes]) (by decide)
  have st1 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s0) (splicedMain s1) :=
    step_core2_generic (by decide) (by decide) hP_hxywv (by decide) (by decide) (b := false)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st2 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s1) (splicedMain s2) :=
    step_core2_generic (by decide) (by decide) hP_hywv (by decide) (by decide) (b := true)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st3 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s2) (splicedMain s3) :=
    step_core1_generic (by decide) (by decide) hP_hyu (by decide) (by decide) (b := false)
      rfl ⟨rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st4 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s3) (splicedMain s4) :=
    step_core1_generic (by decide) (by decide) hP_hxu (by decide) (by decide) (b := true)
      rfl ⟨rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st5 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s4) (splicedMain s5) :=
    step_core1_generic (by decide) (by decide) hP_huv (by decide) (by decide) (b := false)
      rfl ⟨rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st6 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s5) (splicedMain s6) :=
    step_huw (b := false) ⟨rfl, rfl, rfl⟩ rfl
  have st7 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s6) (splicedMain s7) :=
    step_core2_generic (by decide) (by decide) hP_hywv (by decide) (by decide) (b := true)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st8 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s7) (splicedMain s8) :=
    step_core2_generic (by decide) (by decide) hP_hxywv (by decide) (by decide) (b := false)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st9 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s8) (splicedMain s9) :=
    step_core1_generic (by decide) (by decide) hP_hxu (by decide) (by decide) (b := true)
      rfl ⟨rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st10 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s9) (splicedMain s10) :=
    step_HUW (b := false) ⟨rfl, rfl, rfl⟩ rfl
  have st11 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s10) (splicedMain s11) :=
    step_core2_generic (by decide) (by decide) hP_hywv (by decide) (by decide) (b := true)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
  have st12 : GenInvTNEq (figure8Inc 3 4) unanchoredC3C4Prem (splicedMain s11) (splicedMain s12) :=
    step_core2_generic (by decide) (by decide) hP_hxywv (by decide) (by decide) (b := false)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
  exact (splicedMain_const false).symm.trans
    (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans
      (st7.trans (st8.trans (st9.trans (st10.trans (st11.trans
        (st12.trans (splicedMain_const true)))))))))))))

/-- **Corollary 3A' (`unanchoredC3C4_entailsK_allChar`):**
The 6-premise unanchored `C₃ ∨ C₄` family entails over **EVERY** field `K` (arbitrary characteristic). -/
theorem unanchoredC3C4_entailsK_allChar (K : Type) [Field K] :
    HyperTNEntailsK K (figure8Inc 3 4) unanchoredC3C4Prem :=
  genInvTNEq_to_hyperTNEntailsK unanchoredC3C4_genInvTNEq K

set_option synthInstance.maxSize 1024 in
/-- **Corollary 3A'' (`owned_eqOnly_of_unanchoredC3C4`):**
Owned-district ADMG realization lift for the 6-premise unanchored `C₃ ∨ C₄` hub-cut witness! -/
theorem owned_eqOnly_of_unanchoredC3C4
    (owner : Fig8Leg 3 4 → Fig8Site 3 4) (hOwn : ∀ l, l ∈ figure8Inc 3 4 (owner l))
    (hWF : IsWellFormedInternalPrem (figure8Inc 3 4) unanchoredC3C4Prem) :
    EqGeneralTNGenInvIdentifies (ownedIncidenceADMG (figure8Inc 3 4) owner)
      (unanchoredC3C4Prem.image (ownedInput owner))
      (ownedTarget (Fig8Site 3 4) (Fig8Leg 3 4)) ∅ :=
  owned_eqOnly_of_genInvTNEq (figure8Inc 3 4) owner hOwn unanchoredC3C4Prem hWF
    unanchoredC3C4_genInvTNEq

/-! ### 3c. Single-Copy Monochrome Switch Disconnection (17-State Closed Orbit) -/

private def mask6 (h x y u w v : Bool) : ℕ :=
  (if h then 1 else 0) + (if x then 2 else 0) + (if y then 4 else 0) +
  (if u then 8 else 0) + (if w then 16 else 0) + (if v then 32 else 0)

private def uC3C4ColorMask (c : Fig8Site 3 4 → Bool) : ℕ :=
  mask6 (c uH) (c uX) (c uY) (c uU) (c uW) (c uV)

/-- The exact 17-state closed single-copy monochrome switch orbit of all-`false` (`0`) under
`unanchoredC3C4Prem`, omitting all-`true` (`63`). -/
def unanchoredC3C4SingleCopyOrbit : List ℕ :=
  [0, 2, 4, 11, 13, 15, 16, 25, 27, 29, 32, 41, 43, 45, 53, 55, 57]

private lemma uOrb_hxu : ∀ h x y u w v b : Bool,
    mask6 h x y u w v ∈ unanchoredC3C4SingleCopyOrbit → h = b → x = b → u = b →
    mask6 (!b) (!b) y (!b) w v ∈ unanchoredC3C4SingleCopyOrbit := by decide

private lemma uOrb_hxywv : ∀ h x y u w v b : Bool,
    mask6 h x y u w v ∈ unanchoredC3C4SingleCopyOrbit → h = b → x = b → y = b → w = b → v = b →
    mask6 (!b) (!b) (!b) u (!b) (!b) ∈ unanchoredC3C4SingleCopyOrbit := by decide

private lemma uOrb_hyu : ∀ h x y u w v b : Bool,
    mask6 h x y u w v ∈ unanchoredC3C4SingleCopyOrbit → h = b → y = b → u = b →
    mask6 (!b) x (!b) (!b) w v ∈ unanchoredC3C4SingleCopyOrbit := by decide

private lemma uOrb_hywv : ∀ h x y u w v b : Bool,
    mask6 h x y u w v ∈ unanchoredC3C4SingleCopyOrbit → h = b → y = b → w = b → v = b →
    mask6 (!b) x (!b) u (!b) (!b) ∈ unanchoredC3C4SingleCopyOrbit := by decide

private lemma uOrb_huv : ∀ h x y u w v b : Bool,
    mask6 h x y u w v ∈ unanchoredC3C4SingleCopyOrbit → h = b → u = b → v = b →
    mask6 (!b) x y (!b) w (!b) ∈ unanchoredC3C4SingleCopyOrbit := by decide

private lemma uOrb_huw : ∀ h x y u w v b : Bool,
    mask6 h x y u w v ∈ unanchoredC3C4SingleCopyOrbit → h = b → u = b → w = b →
    mask6 (!b) x y (!b) (!b) v ∈ unanchoredC3C4SingleCopyOrbit := by decide

/-- **HEADLINE THEOREM 3B (`unanchoredC3C4_not_singleCopy_reachable`):**
Ordinary single-copy monochrome physical-site flips (`MonoSwitchReach`) on the 6-premise
unanchored `C₃ ∨ C₄` family trap all-`false` inside a 17-state closed orbit and NEVER reach
all-`true` (`63`). -/
theorem unanchoredC3C4_not_singleCopy_reachable :
    ¬ MonoSwitchReach (figure8Inc 3 4) unanchoredC3C4Prem := by
  intro hReach
  have hPres : ∀ {c₁ c₂ : Fig8Site 3 4 → Bool},
      Relation.ReflTransGen (MonoSwitchStep (figure8Inc 3 4) unanchoredC3C4Prem) c₁ c₂ →
      uC3C4ColorMask c₁ ∈ unanchoredC3C4SingleCopyOrbit →
      uC3C4ColorMask c₂ ∈ unanchoredC3C4SingleCopyOrbit := by
    intro c₁ c₂ hP; induction hP with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro hx0; have hx := ih hx0
      rcases hxy with ⟨⟨A, O⟩, hAO, b, _, _, hX, hY, hOut⟩
      simp only [unanchoredC3C4Prem, exactPremSet, unanchoredC3C4Scopes,
        Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hAO
      rcases hAO with ⟨A', rfl | rfl | rfl | rfl | rfl | rfl, rfl, rfl⟩ <;>
        (dsimp only at hX hY hOut; unfold uC3C4ColorMask at hx ⊢)
      · rw [hY uH (by decide), hY uX (by decide), ← hOut uY (by decide),
            hY uU (by decide), ← hOut uW (by decide), ← hOut uV (by decide)]
        exact uOrb_hxu _ _ _ _ _ _ b hx (hX uH (by decide)) (hX uX (by decide)) (hX uU (by decide))
      · rw [hY uH (by decide), hY uX (by decide), hY uY (by decide),
            ← hOut uU (by decide), hY uW (by decide), hY uV (by decide)]
        exact uOrb_hxywv _ _ _ _ _ _ b hx (hX uH (by decide)) (hX uX (by decide))
          (hX uY (by decide)) (hX uW (by decide)) (hX uV (by decide))
      · rw [hY uH (by decide), ← hOut uX (by decide), hY uY (by decide),
            hY uU (by decide), ← hOut uW (by decide), ← hOut uV (by decide)]
        exact uOrb_hyu _ _ _ _ _ _ b hx (hX uH (by decide)) (hX uY (by decide)) (hX uU (by decide))
      · rw [hY uH (by decide), ← hOut uX (by decide), hY uY (by decide),
            ← hOut uU (by decide), hY uW (by decide), hY uV (by decide)]
        exact uOrb_hywv _ _ _ _ _ _ b hx (hX uH (by decide)) (hX uY (by decide))
          (hX uW (by decide)) (hX uV (by decide))
      · rw [hY uH (by decide), ← hOut uX (by decide), ← hOut uY (by decide),
            hY uU (by decide), ← hOut uW (by decide), hY uV (by decide)]
        exact uOrb_huv _ _ _ _ _ _ b hx (hX uH (by decide)) (hX uU (by decide)) (hX uV (by decide))
      · rw [hY uH (by decide), ← hOut uX (by decide), ← hOut uY (by decide),
            hY uU (by decide), hY uW (by decide), ← hOut uV (by decide)]
        exact uOrb_huw _ _ _ _ _ _ b hx (hX uH (by decide)) (hX uU (by decide)) (hX uW (by decide))
  exact absurd (hPres hReach (by decide)) (by decide)

/-! ### 3d. Inclusion-Minimality: Removing Any 1 of the 6 Premises Admits a Scalar Twin -/

private def delExp (idx : Fin 6) (e : Fig8Site 3 4) : ℤ :=
  match idx with
  | 0 => if e = uH then -3 else if e = uX then 0 else if e = uY then 1 else if e = uU then 2 else if e = uW then 1 else 1
  | 1 => if e = uH then -3 else if e = uX then 1 else if e = uY then 1 else if e = uU then 2 else if e = uW then 1 else 1
  | 2 => if e = uH then -1 else if e = uX then 0 else if e = uY then 1 else if e = uU then 1 else if e = uW then 0 else 0
  | 3 => if e = uH then -4 else if e = uX then 1 else if e = uY then 1 else if e = uU then 3 else if e = uW then 1 else 1
  | 4 => if e = uH then -1 else if e = uX then 0 else if e = uY then 0 else if e = uU then 1 else if e = uW then 0 else 1
  | 5 => if e = uH then -1 else if e = uX then 0 else if e = uY then 0 else if e = uU then 1 else if e = uW then 1 else 0

private def scopeAt : Fin 6 → Finset (Fig8Site 3 4)
  | 0 => scHxu | 1 => scHxywv | 2 => scHyu | 3 => scHywv | 4 => scHuv | 5 => scHuw

private lemma delExp_spec :
    (∀ i j : Fin 6, i ≠ j → (∑ e ∈ scopeAt j, delExp i e) = 0) ∧
    (∀ i : Fin 6, 0 < ∑ e : Fig8Site 3 4, delExp i e) := by
  decide

private lemma prod_zpow_two {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (S : Finset (Fig8Site 3 4)) (q : Fig8Site 3 4 → ℤ) :
    (∏ e ∈ S, (2 : K) ^ (q e)) = (2 : K) ^ (∑ e ∈ S, q e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ h2]

/-- **HEADLINE THEOREM 3C (`unanchoredC3C4_dropAny_scalar_twin`):**
Removing ANY one of the 6 premises of `unanchoredC3C4Scopes` admits an explicit positive rational
power-of-2 width-`1` separating twin over EVERY characteristic-0 field `K` (in particular `ℚ`,
`ℝ`, and `ℂ`)! -/
theorem unanchoredC3C4_dropAny_scalar_twin (K : Type) [Field K] [CharZero K]
    {A : Finset (Fig8Site 3 4)} (hA : A ∈ unanchoredC3C4Scopes) :
    TwinLE K (figure8Inc 3 4) (unanchoredC3C4Scopes.erase A) 1 := by
  have hEx : ∃ idx : Fin 6, A = scopeAt idx := by
    simp only [unanchoredC3C4Scopes, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  rcases hEx with ⟨idx, rfl⟩
  have h2ne : (2 : K) ≠ 0 := by norm_num
  let T₀ : ∀ e : Fig8Site 3 4, HNTensorK K (fun _ : Fig8Leg 3 4 => PUnit) (figure8Inc 3 4 e) :=
    fun _ _ => 1
  let T₁ : ∀ e : Fig8Site 3 4, HNTensorK K (fun _ : Fig8Leg 3 4 => PUnit) (figure8Inc 3 4 e) :=
    fun e _ => (2 : K) ^ (delExp idx e)
  refine ⟨fun _ => PUnit, inferInstance, inferInstance, fun _ => le_rfl, T₀, T₁, ?_, ?_⟩
  · intro B hB; funext x
    rw [evalSubTNK_dim1, evalSubTNK_dim1]
    simp only [T₀, T₁, Finset.prod_const_one]
    rw [prod_zpow_two h2ne B (delExp idx)]
    have ⟨hBne, hBmem⟩ := Finset.mem_erase.mp hB
    have hExJ : ∃ j : Fin 6, B = scopeAt j := by
      simp only [unanchoredC3C4Scopes, Finset.mem_insert, Finset.mem_singleton] at hBmem
      rcases hBmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    rcases hExJ with ⟨j, rfl⟩
    have hij : idx ≠ j := fun h => hBne (by rw [h])
    rw [delExp_spec.1 idx j hij, zpow_zero]
  · intro hEq
    have h0 := congrFun hEq emptyLegAssign
    unfold evalFullTNK at h0
    rw [evalSubTNK_dim1, evalSubTNK_dim1] at h0
    simp only [T₀, T₁, Finset.prod_const_one] at h0
    rw [prod_zpow_two h2ne Finset.univ (delExp idx)] at h0
    have hPos : 0 < ∑ e : Fig8Site 3 4, delExp idx e := delExp_spec.2 idx
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hPos)
    have hnPos : 1 ≤ n := by omega
    rw [hn, zpow_natCast] at h0
    have hCast : ((2 ^ n : ℕ) : K) = (1 : K) := by simpa using h0.symm
    have hNat : 2 ^ n = 1 := by exact_mod_cast hCast
    have hGe2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hnPos
    omega

/-- **Corollary 3C' (`unanchoredC3C4_dropAny_not_entails`):**
Removing any 1 of the 6 premises destroys entailment over `ℚ`, `ℝ`, and `ℂ`. -/
theorem unanchoredC3C4_dropAny_not_entails (K : Type) [Field K] [CharZero K]
    {A : Finset (Fig8Site 3 4)} (hA : A ∈ unanchoredC3C4Scopes) :
    ¬ HyperTNEntailsK K (figure8Inc 3 4)
        (exactPremSet (figure8Inc 3 4) (unanchoredC3C4Scopes.erase A)) :=
  (unanchoredC3C4_dropAny_scalar_twin K hA).not_hyperTNEntailsK

end UnanchoredC3C4HubCut

end FourArmAndLockedPureCompiler
end R18
end Causality
