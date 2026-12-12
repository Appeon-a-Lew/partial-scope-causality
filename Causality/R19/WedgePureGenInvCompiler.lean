import Causality.R19.WedgePureCertData
import Causality.R18.WedgeCensusAndMixedTheta
import Causality.TCAllCyclesPureSyntaxAndGuardRealization

/-!
# Round 19a, Part 1 (Module #151): 100% Pure Fixed-Leg `GenInvTNEq` Compilation of All `24,770` Entailing Crossing `C₃ ∨ C₄` Menus (`Causality.R19.WedgePureGenInvCompiler`)

Formalizes Part 1 of `19a-pure-syntax-wedge-nil.md` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, ZERO `ofEq`, ZERO fresh leg names, and ZERO
`Mathlib.Analysis.*` imports:

1. **Part 1 — General No-Duplicate-Site 3-Partition `GenInvTNEq` Engine:**
   - Defines the canonical closed fixed-leg 3-partition expression `part3Expr` around a single
     `TCGeneralTNGenInv.TNExpr.genInvContr` over the original hypergraph labels `(E, L, inc)`.
   - Proves soundness of opening/closing (`part3Expr_open`, `part3Expr_close`), local monochromatic
     scope flips inside any of `A₀, A₁, A₂` (`part3Expr_flip0/1/2`), body flip (`part3Expr_flipBody`),
     and bidirectional subset transport between `A₀` and `A₁`/`A₂` (`part3Expr_move_A0_to_A1`,
     `part3Expr_move_A0_to_A2` and their `.symm` reverses) using ONLY the primitive constructors
     of `TCGeneralTNGenInv.GenInvTNEq`.

2. **Part 2 — Reflective Computable Checker & Soundness on `C₃ ∨ C₄` (`w6Inc`):**
   - Compiles both Round 18's direct-flip paths (`w15CheckFlipPath_genInvTNEq`) and the pure
     3-partition segment certificates (`w15CheckPureSegs_genInvTNEq`) literally into
     `GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu)) (fullExpr w6Inc false) (fullExpr w6Inc true)`.
   - Verifies all `10` observed-block inverse orbit representatives (`w15PureInvCerts_valid`) and
     both `2` hybrid mixed-color chain orbit representatives (`w15PureChainCerts_valid`) in the
     Lean kernel via `by decide`, establishing `w15PosMaskTree_get_genInvTNEq` for ALL `83`
     minimal positive orbit representatives.

3. **Part 3 — Complete Pure Fixed-Leg Coverage of All `24,770 / 24,770` Entailing Crossing Menus:**
   - Transports derivations across `D₂ = ℤ₂ × ℤ₂` symmetry (`w15_applySym_genInvTNEq`), upward
     monotonicity (`w15_mono_genInvTNEq`), and the canonical isomorphism `w6Inc ≃ figure8Inc 3 4`
     (`w15_toFig8_genInvTNEq`).
   - Replays Round 18's 8-chunk cube-splitting streams (`w15CoverChunk0..7`) directly into
     `GenInvTNEq`, matching the exact `24,770 / 7,986 / 12` census partition.
   - **Headline Theorems:**
     - `wedge15_pureGenInv_census_counts`: exact `24,770 / 7,986 / 12` partition of `Fin 32768`
       with literal fixed-leg `GenInvTNEq` derivations on BOTH `w6Inc` and `figure8Inc 3 4` for
       every one of the `24,770` entailing menus.
     - `wedge15_entails_iff_genInvTNEq`, `wedge15_entails_iff_genInvTNEq_real`,
       `wedge15_entails_iff_genInvTNEq_complex`, `wedge15_w6_entails_iff_genInvTNEq`:
       100% syntactic completeness of pure fixed-leg `GenInvTNEq` on the crossing `C₃ ∨ C₄` grid.
     - `wedge15_entails_allChar`: arbitrary-characteristic field entailment for all `24,770` menus.
     - `owned_eqOnly_of_wedge15_entails`: owned-district ADMG realization lift (`EqGeneralTNGenInvIdentifies`)
       for every one of the `24,770` entailing menus.
-/

set_option autoImplicit false

namespace Causality
namespace R19
namespace WedgePureGenInvCompiler

open scoped BigOperators
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCSyntacticGraphSeparation
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCPureSyntaxAndCharPCycles
open Causality.TCAllCyclesPureSyntaxAndGuardRealization
open Causality.R18.WedgeCensusData
open Causality.R18.WedgeCensusAndMixedTheta hiding w6BdryMask
open Causality.R19.WedgePureCertData

/-! ==========================================================================
## Part 1 — General Fixed-Leg No-Duplicate-Site 3-Partition `GenInvTNEq` Engine
========================================================================== -/

section Part3Engine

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

/-- Canonical closed no-duplicate-site 3-partition expression around a single `genInvContr`
over the original hypergraph legs `(E, L, inc)`. -/
private noncomputable def part3Expr (inc : E → Finset L)
    {R C : Finset L} (hRC : Disjoint R C) (body : TNExpr inc (R ∪ C))
    (A₀ A₁ A₂ : Finset E) (S₁ S₂ : Finset L)
    (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hO₀ : S₁ ∪ S₂ ⊆ A₀.biUnion inc)
    (hO₁ : S₁ ∪ C ⊆ A₁.biUnion inc)
    (hO₂ : R ∪ S₂ ⊆ A₂.biUnion inc)
    (c₀ c₁ c₂ : E → Bool) : TNExpr inc ∅ :=
  .cast (by simp : ((S₁ ∪ S₂) ∪ (S₁ ∪ S₂)) \ (S₁ ∪ S₂) = ∅)
    (.sumOut (S₁ ∪ S₂)
      (.mul (subExprMixed inc A₀ (S₁ ∪ S₂) hO₀ c₀)
        (.genInvContr hRC hS₁C hRS₂ h12
          (subExprMixed inc A₁ (S₁ ∪ C) hO₁ c₁)
          body
          (subExprMixed inc A₂ (R ∪ S₂) hO₂ c₂))))

private lemma part3Expr_congr {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {R C : Finset L} (hRC : Disjoint R C) {body₁ body₂ : TNExpr inc (R ∪ C)}
    (A₀ A₁ A₂ : Finset E) (S₁ S₂ : Finset L)
    (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hO₀ : S₁ ∪ S₂ ⊆ A₀.biUnion inc)
    (hO₁ : S₁ ∪ C ⊆ A₁.biUnion inc)
    (hO₂ : R ∪ S₂ ⊆ A₂.biUnion inc)
    {c₀ c₀' c₁ c₁' c₂ c₂' : E → Bool}
    (h0 : ∀ e ∈ A₀, c₀ e = c₀' e)
    (h1 : ∀ e ∈ A₁, c₁ e = c₁' e)
    (h2 : ∀ e ∈ A₂, c₂ e = c₂' e)
    (hb : GenInvTNEq inc Prem body₁ body₂) :
    GenInvTNEq inc Prem
      (part3Expr inc hRC body₁ A₀ A₁ A₂ S₁ S₂ hS₁C hRS₂ h12 hO₀ hO₁ hO₂ c₀ c₁ c₂)
      (part3Expr inc hRC body₂ A₀ A₁ A₂ S₁ S₂ hS₁C hRS₂ h12 hO₀ hO₁ hO₂ c₀' c₁' c₂') :=
  .cast_congr _ (.sumOut_congr _ (.mul_congr (subExprMixed_congr A₀ _ hO₀ h0)
    (.genInv_congr hRC hS₁C hRS₂ h12
      (subExprMixed_congr A₁ _ hO₁ h1) hb (subExprMixed_congr A₂ _ hO₂ h2))))

private lemma part3Expr_eq_of_eq {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {R C : Finset L} (hRC : Disjoint R C) (body : TNExpr inc (R ∪ C))
    {A₀ A₀' A₁ A₁' A₂ A₂' : Finset E} {S₁ S₁' S₂ S₂' : Finset L}
    (hA₀ : A₀ = A₀') (hA₁ : A₁ = A₁') (hA₂ : A₂ = A₂') (hS₁ : S₁ = S₁') (hS₂ : S₂ = S₂')
    (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hO₀ : S₁ ∪ S₂ ⊆ A₀.biUnion inc) (hO₁ : S₁ ∪ C ⊆ A₁.biUnion inc) (hO₂ : R ∪ S₂ ⊆ A₂.biUnion inc)
    (hS₁C' : Disjoint S₁' C) (hRS₂' : Disjoint R S₂') (h12' : Disjoint S₁' S₂')
    (hO₀' : S₁' ∪ S₂' ⊆ A₀'.biUnion inc) (hO₁' : S₁' ∪ C ⊆ A₁'.biUnion inc) (hO₂' : R ∪ S₂' ⊆ A₂'.biUnion inc)
    (c₀ c₁ c₂ : E → Bool) :
    GenInvTNEq inc Prem
      (part3Expr inc hRC body A₀ A₁ A₂ S₁ S₂ hS₁C hRS₂ h12 hO₀ hO₁ hO₂ c₀ c₁ c₂)
      (part3Expr inc hRC body A₀' A₁' A₂' S₁' S₂' hS₁C' hRS₂' h12' hO₀' hO₁' hO₂' c₀ c₁ c₂) := by
  subst hA₀; subst hA₁; subst hA₂; subst hS₁; subst hS₂; exact .refl _

/-- Open a closed `subExprMixed inc Finset.univ ∅ c` into the canonical 3-partition form around
block `G` with cut `(R, C)` via `genInv_self.symm`. -/
private lemma part3Expr_open [Fintype E] {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (G : Finset E) {R C : Finset L} (hRC : Disjoint R C)
    (hComp : R ∪ C ⊆ (Finset.univ \ G).biUnion inc)
    (hG : R ∪ C ⊆ G.biUnion inc)
    (hDisj1 : Disjoint ((Finset.univ \ G).biUnion inc \ (R ∪ C)) (G.biUnion inc))
    (hDisj2 : Disjoint (G.biUnion inc \ (R ∪ C)) ((Finset.univ \ G).biUnion inc))
    (c : E → Bool) :
    GenInvTNEq inc Prem
      (subExprMixed inc Finset.univ ∅ (Finset.empty_subset _) c)
      (part3Expr inc hRC (subExprMixed inc G (R ∪ C) hG c)
        (Finset.univ \ G) G G R C hRC hRC hRC hComp hG hG c c c) := by
  have hU : (Finset.univ \ G) ∪ G = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ G)
  have hSp := subExprMixed_split (Prem := Prem) (inc := inc) (B₁ := Finset.univ \ G) (B₂ := G)
    (O₁ := R ∪ C) (O₂ := R ∪ C) (O := ∅)
    Finset.sdiff_disjoint hComp hG (Finset.empty_subset _)
    hDisj1 hDisj2 (by simp) (by simp) c
  have hW : ((R ∪ C) ∪ (R ∪ C)) \ ∅ = R ∪ C := by simp
  have hSelf := (GenInvTNEq.genInv_self (Prem := Prem) hRC (subExprMixed inc G (R ∪ C) hG c)).symm
  refine (subExprMixed_eq_of_eq hU.symm ∅ (Finset.empty_subset _) (Finset.empty_subset _) c).trans ?_
  refine hSp.trans ?_
  have hCast1 : ((R ∪ C) ∪ (R ∪ C)) \ (((R ∪ C) ∪ (R ∪ C)) \ ∅) = ∅ :=
    Finset.sdiff_sdiff_eq_self (Finset.empty_subset _)
  have hCast2 : ((R ∪ C) ∪ (R ∪ C)) \ (R ∪ C) = ∅ := by simp
  refine (sumOut_cast_set hW hCast1 hCast2
    (.mul (subExprMixed inc (Finset.univ \ G) (R ∪ C) hComp c)
          (subExprMixed inc G (R ∪ C) hG c))).trans ?_
  exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) hSelf))

/-- Move a disjoint subset `U ⊆ A₀` from `A₀` into `A₁` via `genInv_mul_left` + `genInv_sumOut_left`!
Moving `U` back out of `A₁` to `A₀` is simply `.symm` of this lemma. -/
private lemma part3Expr_move_A0_to_A1 {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {R C : Finset L} (hRC : Disjoint R C) (body : TNExpr inc (R ∪ C))
    (A₀ A₁ A₂ U : Finset E) (S₁ S₁' S₂ O_U : Finset L)
    (hU_sub : U ⊆ A₀) (hDisjUA1 : Disjoint U A₁)
    (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hS₁'C : Disjoint S₁' C) (h12' : Disjoint S₁' S₂)
    (hO₀ : S₁ ∪ S₂ ⊆ A₀.biUnion inc)
    (hO₁ : S₁ ∪ C ⊆ A₁.biUnion inc)
    (hO₂ : R ∪ S₂ ⊆ A₂.biUnion inc)
    (hO₀' : S₁' ∪ S₂ ⊆ (A₀ \ U).biUnion inc)
    (hO₁' : S₁' ∪ C ⊆ (U ∪ A₁).biUnion inc)
    (hOU : O_U ⊆ U.biUnion inc)
    (hSp0_1 : Disjoint ((A₀ \ U).biUnion inc \ (S₁' ∪ S₂)) (U.biUnion inc))
    (hSp0_2 : Disjoint (U.biUnion inc \ O_U) ((A₀ \ U).biUnion inc))
    (hSp0_O1 : Disjoint ((A₀ \ U).biUnion inc \ (S₁' ∪ S₂)) (S₁ ∪ S₂))
    (hSp0_O2 : Disjoint (U.biUnion inc \ O_U) (S₁ ∪ S₂))
    (hOU_C : Disjoint O_U C) (hOU_S2 : Disjoint O_U S₂)
    (hS1'_sub : S₁' ⊆ O_U ∪ S₁)
    (hSp1_1 : Disjoint (U.biUnion inc \ O_U) (A₁.biUnion inc))
    (hSp1_2 : Disjoint (A₁.biUnion inc \ (S₁ ∪ C)) (U.biUnion inc))
    (hSp1_O1 : Disjoint (U.biUnion inc \ O_U) (S₁' ∪ C))
    (hSp1_O2 : Disjoint (A₁.biUnion inc \ (S₁ ∪ C)) (S₁' ∪ C))
    {c₀ c₁ c₁' c₂ : E → Bool}
    (hcU : ∀ e ∈ U, c₀ e = c₁' e) (hcA1 : ∀ e ∈ A₁, c₁ e = c₁' e) :
    GenInvTNEq inc Prem
      (part3Expr inc hRC body A₀ A₁ A₂ S₁ S₂ hS₁C hRS₂ h12 hO₀ hO₁ hO₂ c₀ c₁ c₂)
      (part3Expr inc hRC body (A₀ \ U) (U ∪ A₁) A₂ S₁' S₂ hS₁'C hRS₂ h12' hO₀' hO₁' hO₂ c₀ c₁' c₂) := by
  let A₀' := A₀ \ U
  let e₀' := subExprMixed inc A₀' (S₁' ∪ S₂) hO₀' c₀
  let eU := subExprMixed inc U O_U hOU c₀
  let e₁ := subExprMixed inc A₁ (S₁ ∪ C) hO₁ c₁
  let e₂ := subExprMixed inc A₂ (R ∪ S₂) hO₂ c₂
  let G := TNExpr.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂
  let W₀ := ((S₁' ∪ S₂) ∪ O_U) \ (S₁ ∪ S₂)
  let W_join := (O_U ∪ S₁) \ S₁'
  let W_top := S₁ ∪ S₂
  let W_top' := S₁' ∪ S₂
  have hA0U : A₀' ∪ U = A₀ := Finset.sdiff_union_of_subset hU_sub
  have hO₀U : W_top ⊆ (A₀' ∪ U).biUnion inc := hA0U.symm ▸ hO₀
  -- Step 1: Split `A₀ = A₀' ∪ U`
  have hSubWtop : W_top ⊆ (S₁' ∪ S₂) ∪ O_U := by
    intro l hl
    have hlU := Finset.mem_union.mp (by simpa only [Finset.union_biUnion] using hO₀U hl)
    rcases hlU with h1 | h2
    · by_contra hno
      exact Finset.disjoint_left.mp hSp0_O1
        (Finset.mem_sdiff.mpr ⟨h1, fun h => hno (Finset.mem_union_left _ h)⟩) hl
    · by_contra hno
      exact Finset.disjoint_left.mp hSp0_O2
        (Finset.mem_sdiff.mpr ⟨h2, fun h => hno (Finset.mem_union_right _ h)⟩) hl
  have hSp0Cast : ((S₁' ∪ S₂) ∪ O_U) \ W₀ = W_top := Finset.sdiff_sdiff_eq_self hSubWtop
  have hSplit0 : GenInvTNEq inc Prem
      (subExprMixed inc A₀ W_top hO₀ c₀)
      (.cast hSp0Cast (.sumOut W₀ (.mul e₀' eU))) :=
    (subExprMixed_eq_of_eq hA0U.symm W_top hO₀ hO₀U c₀).trans
      (subExprMixed_split Finset.sdiff_disjoint hO₀' hOU hO₀U hSp0_1 hSp0_2 hSp0_O1 hSp0_O2 c₀)
  -- Step 2: Pull `W₀` out of `mul _ G` and combine with outer `sumOut W_top`
  have hDisjW0 : Disjoint W_top W₀ := Finset.disjoint_sdiff
  have hPullW0 : GenInvTNEq inc Prem
      (.mul (subExprMixed inc A₀ W_top hO₀ c₀) G)
      (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, W₀, W_top]
          constructor
          · rintro ⟨(h1 | h2) | h3, hno⟩
            · exact Or.inr (by by_contra h; exact hno ⟨Or.inl h1, h⟩)
            · exact Or.inr (by by_contra h; exact hno ⟨Or.inr h2, h⟩)
            · exact Or.inr h3
          · rintro (h | h) <;> exact ⟨Or.inr h, fun ⟨_, hn⟩ => hn h⟩)
        (.sumOut W₀ (.mul (.mul e₀' eU) G))) := by
    have q1 := GenInvTNEq.mul_congr (Prem := Prem) hSplit0 (.refl G)
    have q2 := GenInvTNEq.mul_cast_left (Prem := Prem) hSp0Cast (.sumOut W₀ (.mul e₀' eU)) G
    have q3 := mul_sumOut_right (Prem := Prem) W₀ hDisjW0 (.mul e₀' eU) G
    exact (q1.trans q2).trans ((GenInvTNEq.cast_congr _ q3).trans (.cast_cast _ _ _))
  -- Step 3: Reassociate `mul (mul e₀' eU) G` -> `mul e₀' (mul eU G)` -> `mul e₀' G_left`
  have hUC1 : Disjoint (O_U ∪ S₁) C := Finset.disjoint_union_left.mpr ⟨hOU_C, hS₁C⟩
  have hU12 : Disjoint (O_U ∪ S₁) S₂ := Finset.disjoint_union_left.mpr ⟨hOU_S2, h12⟩
  let G_left := TNExpr.genInvContr hRC hUC1 hRS₂ hU12
    (.cast (Finset.union_assoc O_U S₁ C).symm (.mul eU e₁)) body e₂
  have hAssocGL : GenInvTNEq inc Prem
      (.mul (.mul e₀' eU) G)
      (.cast (by simp only [Finset.union_assoc]) (.mul e₀' G_left)) := by
    have q1 := GenInvTNEq.mul_assoc (Prem := Prem) e₀' eU G
    have q2 := GenInvTNEq.genInv_mul_left (Prem := Prem) hRC hS₁C hRS₂ h12 hOU_C hOU_S2 eU e₁ body e₂
    have q3 := GenInvTNEq.mul_congr (Prem := Prem) (.refl e₀') q2
    have q4 := GenInvTNEq.mul_cast_right (Prem := Prem) (Finset.union_assoc O_U S₁ S₂) e₀' G_left
    exact q1.trans ((GenInvTNEq.cast_congr _ (q3.trans q4)).trans (.cast_cast _ _ _))
  -- Step 4: Set equality `W₀ ∪ W_top = W_join ∪ W_top'`
  have hW_eq : W₀ ∪ W_top = W_join ∪ W_top' := by
    dsimp only [W₀, W_top, W_join, W_top']
    rw [Finset.sdiff_union_self_eq_union]
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; constructor
    · rintro ((h1 | h2) | (h3 | h4))
      · exact h1.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
      · by_cases h : v ∈ S₁'
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨Or.inl h2, h⟩
      · by_cases h : v ∈ S₁'
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨Or.inr h3, h⟩
      · exact Or.inr (Or.inr h4)
    · rintro (⟨h1 | h2, _⟩ | (h3 | h4))
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inl (Or.inl h3))
      · exact Or.inr (Or.inr h4)
  -- Step 5: Pull `e₀'` past `W_join` and push `W_join` into `G_left` via `genInv_sumOut_left`
  have hDisjTop'Join : Disjoint W_top' W_join := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_sdiff.mp hv2 with ⟨hvU, hvNotS1'⟩
    rcases Finset.mem_union.mp hv1 with hS1' | hS2
    · exact hvNotS1' hS1'
    · exact Finset.disjoint_left.mp hU12 hvU hS2
  have hWjoin_C : Disjoint W_join C := Finset.disjoint_of_subset_left Finset.sdiff_subset hUC1
  have hWjoin_S2 : Disjoint W_join S₂ := Finset.disjoint_of_subset_left Finset.sdiff_subset hU12
  have hS1'_eq : (O_U ∪ S₁) \ W_join = S₁' := Finset.sdiff_sdiff_eq_self hS1'_sub
  -- Step 6: Inside the left slot of `genInvContr`, merge `sumOut W_join (mul eU e₁)` into `subExprMixed (U ∪ A₁)`!
  have hWjoin_split : (O_U ∪ (S₁ ∪ C)) \ (S₁' ∪ C) = W_join := by
    ext v; simp only [W_join, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2 | hC, hno⟩
      · exact ⟨Or.inl h1, fun h => hno (Or.inl h)⟩
      · exact ⟨Or.inr h2, fun h => hno (Or.inl h)⟩
      · exact absurd (Or.inr hC) hno
    · rintro ⟨h1 | h2, hno⟩
      · exact ⟨Or.inl h1, fun h => h.elim hno (Finset.disjoint_left.mp hOU_C h1)⟩
      · exact ⟨Or.inr (Or.inl h2), fun h => h.elim hno (Finset.disjoint_left.mp hS₁C h2)⟩
  let e₁_mid : TNExpr inc (((O_U ∪ S₁) \ W_join) ∪ C) := TNExpr.cast (by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩; exact Or.inl ⟨h1, hW⟩; exact Or.inr h2
      · rintro (⟨h1, hW⟩ | h2); exact ⟨Or.inl h1, hW⟩
        exact ⟨Or.inr h2, Finset.disjoint_right.mp hWjoin_C h2⟩)
    (.sumOut W_join (.cast (Finset.union_assoc O_U S₁ C).symm (.mul eU e₁)))
  have hMergeE1 : GenInvTNEq inc Prem
      (.cast (by rw [hS1'_eq]) e₁_mid)
      (subExprMixed inc (U ∪ A₁) (S₁' ∪ C) hO₁' c₁') := by
    have hSp1 := subExprMixed_split (Prem := Prem) (inc := inc) (B₁ := U) (B₂ := A₁)
      (O₁ := O_U) (O₂ := S₁ ∪ C) (O := S₁' ∪ C)
      hDisjUA1 hOU hO₁ hO₁' hSp1_1 hSp1_2 hSp1_O1 hSp1_O2 c₁'
    have hCongr : GenInvTNEq inc Prem
        (.mul eU e₁)
        (.mul (subExprMixed inc U O_U hOU c₁') (subExprMixed inc A₁ (S₁ ∪ C) hO₁ c₁')) :=
      .mul_congr (subExprMixed_congr U O_U hOU hcU) (subExprMixed_congr A₁ (S₁ ∪ C) hO₁ hcA1)
    have q1 : GenInvTNEq inc Prem
        (.cast (by rw [hS1'_eq]) e₁_mid)
        (.cast (by rw [← hWjoin_split]; exact Finset.sdiff_sdiff_eq_self (by
            intro l hl; rcases Finset.mem_union.mp hl with h1 | h2
            · rcases Finset.mem_union.mp (hS1'_sub h1) with hu | hs
              · exact Finset.mem_union_left _ hu
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ hs)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)))
          (.sumOut W_join (.mul (subExprMixed inc U O_U hOU c₁') (subExprMixed inc A₁ (S₁ ∪ C) hO₁ c₁')))) := by
      dsimp only [e₁_mid]
      refine (GenInvTNEq.cast_cast _ _ _).trans ?_
      refine ((GenInvTNEq.cast_congr _ (.sumOut_cast (Finset.union_assoc O_U S₁ C).symm W_join (.mul eU e₁))).trans
        (.cast_cast _ _ _)).trans ?_
      exact .cast_congr _ (.sumOut_congr W_join hCongr)
    exact q1.trans ((sumOut_cast_set hWjoin_split.symm _ _ _).trans hSp1.symm)
  -- Step 7: Assemble the complete chain from `part3Expr ... A₀ A₁` to `part3Expr ... A₀' (U ∪ A₁)`!
  have hTop1Cast : (((S₁' ∪ S₂) ∪ O_U) ∪ (S₁ ∪ S₂)) \ (W₀ ∪ W_top) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]; intro v hv
    dsimp only [W₀, W_top]; rw [Finset.sdiff_union_self_eq_union]; exact hv
  have hTop2Cast : ((S₁' ∪ S₂) ∪ ((O_U ∪ S₁) ∪ S₂)) \ (W_join ∪ W_top') = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]; intro v hv
    rw [← hW_eq]; dsimp only [W₀, W_top]; rw [Finset.sdiff_union_self_eq_union]
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · rcases Finset.mem_union.mp h2 with h21 | h22
      · rcases Finset.mem_union.mp h21 with hu | hs
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hs)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h22)
  have hTop3Cast : (((S₁' ∪ S₂) ∪ ((O_U ∪ S₁) ∪ S₂)) \ W_join) \ W_top' = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]; intro v hv
    have h2 := Finset.sdiff_eq_empty_iff_subset.mp hTop2Cast (Finset.mem_sdiff.mp hv).1
    exact (Finset.mem_union.mp h2).resolve_left (Finset.mem_sdiff.mp hv).2
  have hTop1 : GenInvTNEq inc Prem
      (part3Expr inc hRC body A₀ A₁ A₂ S₁ S₂ hS₁C hRS₂ h12 hO₀ hO₁ hO₂ c₀ c₁ c₂)
      (.cast hTop1Cast (.sumOut (W₀ ∪ W_top) (.mul (.mul e₀' eU) G))) := by
    unfold part3Expr
    exact (sumOut_cast_congr _ _ hPullW0).trans
      ((GenInvTNEq.cast_congr _ (.sumOut_sumOut W₀ W_top _)).trans (.cast_cast _ _ _))
  have hTop2 : GenInvTNEq inc Prem
      (.cast hTop1Cast (.sumOut (W₀ ∪ W_top) (.mul (.mul e₀' eU) G)))
      (.cast hTop2Cast (.sumOut (W_join ∪ W_top') (.mul e₀' G_left))) :=
    (sumOut_cast_congr _ _ hAssocGL).trans (sumOut_cast_set hW_eq _ hTop2Cast _)
  have hTop3 : GenInvTNEq inc Prem
      (.cast hTop2Cast (.sumOut (W_join ∪ W_top') (.mul e₀' G_left)))
      (.cast hTop3Cast (.sumOut W_top' (.sumOut W_join (.mul e₀' G_left)))) :=
    ((GenInvTNEq.cast_congr hTop3Cast (.sumOut_sumOut W_join W_top' (.mul e₀' G_left))).trans
      (.cast_cast _ _ _)).symm
  have hInnerPull : GenInvTNEq inc Prem
      (.sumOut W_join (.mul e₀' G_left))
      (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro (h1 | (h2 | h3))
            · exact ⟨Or.inl h1, Finset.disjoint_left.mp hDisjTop'Join (Finset.mem_union.mpr h1)⟩
            · exact ⟨Or.inr (Or.inl (Finset.mem_union.mp (hS1'_sub h2))),
                Finset.disjoint_left.mp hDisjTop'Join (Finset.mem_union_left _ h2)⟩
            · exact ⟨Or.inr (Or.inr h3),
                Finset.disjoint_left.mp hDisjTop'Join (Finset.mem_union_right _ h3)⟩
          · rintro ⟨h1 | h2 | h3, hW⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl (by
                by_contra hno
                exact hW (Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr h2, hno⟩)))
            · exact Or.inr (Or.inr h3))
        (.mul e₀' (.genInvContr hRC hS₁'C hRS₂ h12'
          (subExprMixed inc (U ∪ A₁) (S₁' ∪ C) hO₁' c₁') body e₂))) := by
    have p1 := GenInvTNEq.sumOut_mul_pull_left (Prem := Prem) W_join hDisjTop'Join e₀' G_left
    have p2 := GenInvTNEq.genInv_sumOut_left (Prem := Prem) hRC hUC1 hRS₂ hU12 W_join hWjoin_C hWjoin_S2
      (.cast (Finset.union_assoc O_U S₁ C).symm (.mul eU e₁)) body e₂
    have p3 := genInvContr_cast_S1 (Prem := Prem) hS1'_eq hRC
      (Finset.disjoint_of_subset_left Finset.sdiff_subset hUC1) hRS₂
      (Finset.disjoint_of_subset_left Finset.sdiff_subset hU12)
      hS₁'C h12' rfl (by rw [hS1'_eq]) e₁_mid body e₂
    have p4 : GenInvTNEq inc Prem
        (.sumOut W_join G_left)
        (.cast (by rw [← hS1'_eq]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
                   exact ⟨by rintro (⟨h1, hW⟩ | h2); exact ⟨Or.inl h1, hW⟩; exact ⟨Or.inr h2, Finset.disjoint_right.mp hWjoin_S2 h2⟩,
                          by rintro ⟨h1 | h2, hW⟩; exact Or.inl ⟨h1, hW⟩; exact Or.inr h2⟩)
          (.genInvContr hRC hS₁'C hRS₂ h12' (subExprMixed inc (U ∪ A₁) (S₁' ∪ C) hO₁' c₁') body e₂)) :=
      (p2.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_rfl _).symm).trans
        ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
        (.cast_congr _ (.genInv_congr hRC hS₁'C hRS₂ h12' hMergeE1 (.refl _) (.refl _)))
    exact p1.trans ((GenInvTNEq.cast_congr _
      ((GenInvTNEq.mul_congr (.refl e₀') p4).trans (GenInvTNEq.mul_cast_right _ e₀' _))).trans
      (.cast_cast _ _ _))
  exact hTop1.trans (hTop2.trans (hTop3.trans (sumOut_cast_congr _ _ hInnerPull)))

/-- Move a disjoint subset `U ⊆ A₀` from `A₀` into `A₂` via `genInv_mul_right` + `genInv_sumOut_right`!
Moving `U` back out of `A₂` to `A₀` is simply `.symm` of this lemma. -/
private lemma part3Expr_move_A0_to_A2 {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {R C : Finset L} (hRC : Disjoint R C) (body : TNExpr inc (R ∪ C))
    (A₀ A₁ A₂ U : Finset E) (S₁ S₂ S₂' O_U : Finset L)
    (hU_sub : U ⊆ A₀) (hDisjA2U : Disjoint A₂ U)
    (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hRS₂' : Disjoint R S₂') (h12' : Disjoint S₁ S₂')
    (hO₀ : S₁ ∪ S₂ ⊆ A₀.biUnion inc)
    (hO₁ : S₁ ∪ C ⊆ A₁.biUnion inc)
    (hO₂ : R ∪ S₂ ⊆ A₂.biUnion inc)
    (hO₀' : S₁ ∪ S₂' ⊆ (A₀ \ U).biUnion inc)
    (hO₂' : R ∪ S₂' ⊆ (A₂ ∪ U).biUnion inc)
    (hOU : O_U ⊆ U.biUnion inc)
    (hSp0_1 : Disjoint ((A₀ \ U).biUnion inc \ (S₁ ∪ S₂')) (U.biUnion inc))
    (hSp0_2 : Disjoint (U.biUnion inc \ O_U) ((A₀ \ U).biUnion inc))
    (hSp0_O1 : Disjoint ((A₀ \ U).biUnion inc \ (S₁ ∪ S₂')) (S₁ ∪ S₂))
    (hSp0_O2 : Disjoint (U.biUnion inc \ O_U) (S₁ ∪ S₂))
    (hR_OU : Disjoint R O_U) (hS1_OU : Disjoint S₁ O_U)
    (hS2'_sub : S₂' ⊆ S₂ ∪ O_U)
    (hSp2_1 : Disjoint (A₂.biUnion inc \ (R ∪ S₂)) (U.biUnion inc))
    (hSp2_2 : Disjoint (U.biUnion inc \ O_U) (A₂.biUnion inc))
    (hSp2_O1 : Disjoint (A₂.biUnion inc \ (R ∪ S₂)) (R ∪ S₂'))
    (hSp2_O2 : Disjoint (U.biUnion inc \ O_U) (R ∪ S₂'))
    {c₀ c₁ c₂ c₂' : E → Bool}
    (hcU : ∀ e ∈ U, c₀ e = c₂' e) (hcA2 : ∀ e ∈ A₂, c₂ e = c₂' e) :
    GenInvTNEq inc Prem
      (part3Expr inc hRC body A₀ A₁ A₂ S₁ S₂ hS₁C hRS₂ h12 hO₀ hO₁ hO₂ c₀ c₁ c₂)
      (part3Expr inc hRC body (A₀ \ U) A₁ (A₂ ∪ U) S₁ S₂' hS₁C hRS₂' h12' hO₀' hO₁ hO₂' c₀ c₁ c₂') := by
  let A₀' := A₀ \ U
  let e₀' := subExprMixed inc A₀' (S₁ ∪ S₂') hO₀' c₀
  let eU := subExprMixed inc U O_U hOU c₀
  let e₁ := subExprMixed inc A₁ (S₁ ∪ C) hO₁ c₁
  let e₂ := subExprMixed inc A₂ (R ∪ S₂) hO₂ c₂
  let G := TNExpr.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂
  let W₀ := ((S₁ ∪ S₂') ∪ O_U) \ (S₁ ∪ S₂)
  let W_join := (S₂ ∪ O_U) \ S₂'
  let W_top := S₁ ∪ S₂
  let W_top' := S₁ ∪ S₂'
  have hA0U : A₀' ∪ U = A₀ := Finset.sdiff_union_of_subset hU_sub
  have hO₀U : W_top ⊆ (A₀' ∪ U).biUnion inc := hA0U.symm ▸ hO₀
  have hSubWtop : W_top ⊆ (S₁ ∪ S₂') ∪ O_U := by
    intro l hl
    have hlU := Finset.mem_union.mp (by simpa only [Finset.union_biUnion] using hO₀U hl)
    rcases hlU with h1 | h2
    · by_contra hno
      exact Finset.disjoint_left.mp hSp0_O1
        (Finset.mem_sdiff.mpr ⟨h1, fun h => hno (Finset.mem_union_left _ h)⟩) hl
    · by_contra hno
      exact Finset.disjoint_left.mp hSp0_O2
        (Finset.mem_sdiff.mpr ⟨h2, fun h => hno (Finset.mem_union_right _ h)⟩) hl
  have hSp0Cast : ((S₁ ∪ S₂') ∪ O_U) \ W₀ = W_top := Finset.sdiff_sdiff_eq_self hSubWtop
  have hSplit0 : GenInvTNEq inc Prem
      (subExprMixed inc A₀ W_top hO₀ c₀)
      (.cast hSp0Cast (.sumOut W₀ (.mul e₀' eU))) :=
    (subExprMixed_eq_of_eq hA0U.symm W_top hO₀ hO₀U c₀).trans
      (subExprMixed_split Finset.sdiff_disjoint hO₀' hOU hO₀U hSp0_1 hSp0_2 hSp0_O1 hSp0_O2 c₀)
  have hDisjW0 : Disjoint W_top W₀ := Finset.disjoint_sdiff
  have hPullW0 : GenInvTNEq inc Prem
      (.mul (subExprMixed inc A₀ W_top hO₀ c₀) G)
      (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, W₀, W_top]
          constructor
          · rintro ⟨(h1 | h2) | h3, hno⟩
            · exact Or.inr (by by_contra h; exact hno ⟨Or.inl h1, h⟩)
            · exact Or.inr (by by_contra h; exact hno ⟨Or.inr h2, h⟩)
            · exact Or.inr h3
          · rintro (h | h) <;> exact ⟨Or.inr h, fun ⟨_, hn⟩ => hn h⟩)
        (.sumOut W₀ (.mul (.mul e₀' eU) G))) := by
    have q1 := GenInvTNEq.mul_congr (Prem := Prem) hSplit0 (.refl G)
    have q2 := GenInvTNEq.mul_cast_left (Prem := Prem) hSp0Cast (.sumOut W₀ (.mul e₀' eU)) G
    have q3 := mul_sumOut_right (Prem := Prem) W₀ hDisjW0 (.mul e₀' eU) G
    exact (q1.trans q2).trans ((GenInvTNEq.cast_congr _ q3).trans (.cast_cast _ _ _))
  have hRS2U : Disjoint R (S₂ ∪ O_U) := Finset.disjoint_union_right.mpr ⟨hRS₂, hR_OU⟩
  have hS1S2U : Disjoint S₁ (S₂ ∪ O_U) := Finset.disjoint_union_right.mpr ⟨h12, hS1_OU⟩
  let G_right := TNExpr.genInvContr hRC hS₁C hRS2U hS1S2U e₁ body
    (.cast (Finset.union_assoc R S₂ O_U) (.mul e₂ eU))
  have hGrightCast : S₁ ∪ (S₂ ∪ O_U) = O_U ∪ (S₁ ∪ S₂) := by
    rw [← Finset.union_assoc, Finset.union_comm (S₁ ∪ S₂) O_U]
  have hAssocGR : GenInvTNEq inc Prem
      (.mul (.mul e₀' eU) G)
      (.cast (by rw [hGrightCast]; simp only [Finset.union_assoc]) (.mul e₀' G_right)) := by
    have q1 := GenInvTNEq.mul_assoc (Prem := Prem) e₀' eU G
    have q2 := GenInvTNEq.mul_comm (Prem := Prem) eU G
    have q3 := GenInvTNEq.genInv_mul_right (Prem := Prem) hRC hS₁C hRS₂ h12 hR_OU hS1_OU e₁ body e₂ eU
    have q23 : GenInvTNEq inc Prem (.mul eU G) (.cast hGrightCast G_right) :=
      q2.trans ((GenInvTNEq.cast_congr _ q3).trans (.cast_cast _ _ _))
    have q4 := GenInvTNEq.mul_congr (Prem := Prem) (.refl e₀') q23
    have q5 := GenInvTNEq.mul_cast_right (Prem := Prem) hGrightCast e₀' G_right
    exact q1.trans ((GenInvTNEq.cast_congr _ (q4.trans q5)).trans (.cast_cast _ _ _))
  have hW_eq : W₀ ∪ W_top = W_join ∪ W_top' := by
    dsimp only [W₀, W_top, W_join, W_top']
    rw [Finset.sdiff_union_self_eq_union]
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; constructor
    · rintro ((h1 | h2) | h3 | h4)
      · exact h1.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
      · by_cases h : v ∈ S₂'
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨Or.inr h2, h⟩
      · exact Or.inr (Or.inl h3)
      · by_cases h : v ∈ S₂'
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨Or.inl h4, h⟩
    · rintro (⟨h1 | h2, _⟩ | (h3 | h4))
      · exact Or.inr (Or.inr h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inl (Or.inl (Or.inr h4))
  have hDisjTop'Join : Disjoint W_top' W_join := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_sdiff.mp hv2 with ⟨hvU, hvNotS2'⟩
    rcases Finset.mem_union.mp hv1 with hS1 | hS2'
    · exact Finset.disjoint_left.mp hS1S2U hS1 hvU
    · exact hvNotS2' hS2'
  have hWjoin_R : Disjoint W_join R := (Finset.disjoint_of_subset_right Finset.sdiff_subset hRS2U).symm
  have hWjoin_S1 : Disjoint W_join S₁ := (Finset.disjoint_of_subset_right Finset.sdiff_subset hS1S2U).symm
  have hS2'_eq : (S₂ ∪ O_U) \ W_join = S₂' := Finset.sdiff_sdiff_eq_self hS2'_sub
  have hWjoin_split : ((R ∪ S₂) ∪ O_U) \ (R ∪ S₂') = W_join := by
    ext v; simp only [W_join, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨(hR | h2) | h1, hno⟩
      · exact absurd (Or.inl hR) hno
      · exact ⟨Or.inl h2, fun h => hno (Or.inr h)⟩
      · exact ⟨Or.inr h1, fun h => hno (Or.inr h)⟩
    · rintro ⟨h2 | h1, hno⟩
      · exact ⟨Or.inl (Or.inr h2), fun h => h.elim (Finset.disjoint_right.mp hRS₂ h2) hno⟩
      · exact ⟨Or.inr h1, fun h => h.elim (Finset.disjoint_right.mp hR_OU h1) hno⟩
  let e₂_mid : TNExpr inc (R ∪ ((S₂ ∪ O_U) \ W_join)) := TNExpr.cast (by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩; exact Or.inl h1; exact Or.inr ⟨h2, hW⟩
      · rintro (h1 | ⟨h2, hW⟩); exact ⟨Or.inl h1, Finset.disjoint_right.mp hWjoin_R h1⟩
        exact ⟨Or.inr h2, hW⟩)
    (.sumOut W_join (.cast (Finset.union_assoc R S₂ O_U) (.mul e₂ eU)))
  have hMergeE2 : GenInvTNEq inc Prem
      (.cast (by rw [hS2'_eq]) e₂_mid)
      (subExprMixed inc (A₂ ∪ U) (R ∪ S₂') hO₂' c₂') := by
    have hSp2 := subExprMixed_split (Prem := Prem) (inc := inc) (B₁ := A₂) (B₂ := U)
      (O₁ := R ∪ S₂) (O₂ := O_U) (O := R ∪ S₂')
      hDisjA2U hO₂ hOU hO₂' hSp2_1 hSp2_2 hSp2_O1 hSp2_O2 c₂'
    have hCongr : GenInvTNEq inc Prem
        (.mul e₂ eU)
        (.mul (subExprMixed inc A₂ (R ∪ S₂) hO₂ c₂') (subExprMixed inc U O_U hOU c₂')) :=
      .mul_congr (subExprMixed_congr A₂ (R ∪ S₂) hO₂ hcA2) (subExprMixed_congr U O_U hOU hcU)
    have q1 : GenInvTNEq inc Prem
        (.cast (by rw [hS2'_eq]) e₂_mid)
        (.cast (by rw [← hWjoin_split]; exact Finset.sdiff_sdiff_eq_self (by
            intro l hl; rcases Finset.mem_union.mp hl with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
            · rcases Finset.mem_union.mp (hS2'_sub h2) with hs | hu
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
              · exact Finset.mem_union_right _ hu))
          (.sumOut W_join (.mul (subExprMixed inc A₂ (R ∪ S₂) hO₂ c₂') (subExprMixed inc U O_U hOU c₂')))) := by
      dsimp only [e₂_mid]
      refine (GenInvTNEq.cast_cast _ _ _).trans ?_
      refine ((GenInvTNEq.cast_congr _ (.sumOut_cast (Finset.union_assoc R S₂ O_U) W_join (.mul e₂ eU))).trans
        (.cast_cast _ _ _)).trans ?_
      exact .cast_congr _ (.sumOut_congr W_join hCongr)
    exact q1.trans ((sumOut_cast_set hWjoin_split.symm _ _ _).trans hSp2.symm)
  have hTop1Cast : (((S₁ ∪ S₂') ∪ O_U) ∪ (S₁ ∪ S₂)) \ (W₀ ∪ W_top) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]; intro v hv
    dsimp only [W₀, W_top]; rw [Finset.sdiff_union_self_eq_union]; exact hv
  have hTop2Cast : ((S₁ ∪ S₂') ∪ (S₁ ∪ (S₂ ∪ O_U))) \ (W_join ∪ W_top') = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]; intro v hv
    rw [← hW_eq]; dsimp only [W₀, W_top]; rw [Finset.sdiff_union_self_eq_union]
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · rcases Finset.mem_union.mp h2 with h21 | h22
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h21)
      · rcases Finset.mem_union.mp h22 with hs | hu
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hs)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have hTop3Cast : (((S₁ ∪ S₂') ∪ (S₁ ∪ (S₂ ∪ O_U))) \ W_join) \ W_top' = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]; intro v hv
    have h2 := Finset.sdiff_eq_empty_iff_subset.mp hTop2Cast (Finset.mem_sdiff.mp hv).1
    exact (Finset.mem_union.mp h2).resolve_left (Finset.mem_sdiff.mp hv).2
  have hTop1 : GenInvTNEq inc Prem
      (part3Expr inc hRC body A₀ A₁ A₂ S₁ S₂ hS₁C hRS₂ h12 hO₀ hO₁ hO₂ c₀ c₁ c₂)
      (.cast hTop1Cast (.sumOut (W₀ ∪ W_top) (.mul (.mul e₀' eU) G))) := by
    unfold part3Expr
    exact (sumOut_cast_congr _ _ hPullW0).trans
      ((GenInvTNEq.cast_congr _ (.sumOut_sumOut W₀ W_top _)).trans (.cast_cast _ _ _))
  have hTop2 : GenInvTNEq inc Prem
      (.cast hTop1Cast (.sumOut (W₀ ∪ W_top) (.mul (.mul e₀' eU) G)))
      (.cast hTop2Cast (.sumOut (W_join ∪ W_top') (.mul e₀' G_right))) :=
    (sumOut_cast_congr _ _ hAssocGR).trans (sumOut_cast_set hW_eq _ hTop2Cast _)
  have hTop3 : GenInvTNEq inc Prem
      (.cast hTop2Cast (.sumOut (W_join ∪ W_top') (.mul e₀' G_right)))
      (.cast hTop3Cast (.sumOut W_top' (.sumOut W_join (.mul e₀' G_right)))) :=
    ((GenInvTNEq.cast_congr hTop3Cast (.sumOut_sumOut W_join W_top' (.mul e₀' G_right))).trans
      (.cast_cast _ _ _)).symm
  have hInnerPull : GenInvTNEq inc Prem
      (.sumOut W_join (.mul e₀' G_right))
      (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro (h1 | (h2 | h3))
            · exact ⟨Or.inl h1, Finset.disjoint_left.mp hDisjTop'Join (Finset.mem_union.mpr h1)⟩
            · exact ⟨Or.inr (Or.inl h2),
                Finset.disjoint_left.mp hDisjTop'Join (Finset.mem_union_left _ h2)⟩
            · exact ⟨Or.inr (Or.inr (Finset.mem_union.mp (hS2'_sub h3))),
                Finset.disjoint_left.mp hDisjTop'Join (Finset.mem_union_right _ h3)⟩
          · rintro ⟨h1 | h2 | h3, hW⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by
                by_contra hno
                exact hW (Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr h3, hno⟩))))
        (.mul e₀' (.genInvContr hRC hS₁C hRS₂' h12'
          e₁ body (subExprMixed inc (A₂ ∪ U) (R ∪ S₂') hO₂' c₂')))) := by
    have p1 := GenInvTNEq.sumOut_mul_pull_left (Prem := Prem) W_join hDisjTop'Join e₀' G_right
    have p2 := GenInvTNEq.genInv_sumOut_right (Prem := Prem) hRC hS₁C hRS2U hS1S2U W_join hWjoin_R hWjoin_S1
      e₁ body (.cast (Finset.union_assoc R S₂ O_U) (.mul e₂ eU))
    have p3 := genInvContr_cast_S2 (Prem := Prem) hS2'_eq hRC hS₁C
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hRS2U)
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hS1S2U)
      hRS₂' h12' rfl (by rw [hS2'_eq]) e₁ body e₂_mid
    have p4 : GenInvTNEq inc Prem
        (.sumOut W_join G_right)
        (.cast (by rw [← hS2'_eq]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
                   exact ⟨by rintro (h1 | ⟨h2, hW⟩); exact ⟨Or.inl h1, Finset.disjoint_right.mp hWjoin_S1 h1⟩; exact ⟨Or.inr h2, hW⟩,
                          by rintro ⟨h1 | h2, hW⟩; exact Or.inl h1; exact Or.inr ⟨h2, hW⟩⟩)
          (.genInvContr hRC hS₁C hRS₂' h12' e₁ body (subExprMixed inc (A₂ ∪ U) (R ∪ S₂') hO₂' c₂'))) :=
      (p2.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_rfl _).symm).trans
        ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
        (.cast_congr _ (.genInv_congr hRC hS₁C hRS₂' h12' (.refl _) (.refl _) hMergeE2))
    exact p1.trans ((GenInvTNEq.cast_congr _
      ((GenInvTNEq.mul_congr (.refl e₀') p4).trans (GenInvTNEq.mul_cast_right _ e₀' _))).trans
      (.cast_cast _ _ _))
  exact hTop1.trans (hTop2.trans (hTop3.trans (sumOut_cast_congr _ _ hInnerPull)))

end Part3Engine


/-! ==========================================================================
## Part 2 — Computable Fixed-Leg Checker & Soundness on `C₃ ∨ C₄` (`w6Inc`)
========================================================================== -/

section WedgePureChecker

/-! ### Bitmask-to-`Finset` Bridge Lemmas (All `by decide` on `Fin 64` / `Fin 128`) -/

private lemma testBit_eq_false_of_lt_pow {x n k : Nat} (hx : x < 2 ^ n) (hk : n ≤ k) :
    x.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))]
  rfl

private lemma testBit_63 (e : Fin 6) : (63 : Nat).testBit e.val = true := by
  revert e; decide

private lemma w6BiUnionMask_lt (a : Nat) : w6BiUnionMask a < 128 := by
  have hF : ∀ (xs : List (Fin 6)) (acc : Nat), acc < 128 →
      xs.foldl (fun ac v => if a.testBit v.val then ac ||| w6IncMask v.val else ac) acc < 128 := by
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons v vs ih =>
      intro acc h; simp only [List.foldl_cons]; apply ih
      split_ifs
      · exact Nat.or_lt_two_pow (n := 7) h (by fin_cases v <;> decide)
      · exact h
  exact hF _ 0 (by omega)

private lemma w6BdryMask_lt (a : Nat) : w6BdryMask a < 128 := by
  have hF : ∀ (xs : List (Fin 7)) (acc : Nat), acc < 128 →
      xs.foldl (fun ac e => if a.testBit (w6Ep1D e.val) != a.testBit (w6Ep2D e.val) then ac ||| (1 <<< e.val) else ac) acc < 128 := by
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons e es ih =>
      intro acc h; simp only [List.foldl_cons]; apply ih
      split_ifs
      · exact Nat.or_lt_two_pow (n := 7) h (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) e.2)
      · exact h
  exact hF _ 0 (by omega)

private lemma sdiff6_lt (a b : Nat) (ha : a < 64) : sdiff6 a b < 64 :=
  lt_of_le_of_lt Nat.and_le_left ha

private lemma sdiff7_lt (a b : Nat) (ha : a < 128) : sdiff7 a b < 128 :=
  lt_of_le_of_lt Nat.and_le_left ha

private lemma maskToFinset6_and (a b : Nat) :
    maskToFinset6 (a &&& b) = maskToFinset6 a ∩ maskToFinset6 b := by
  ext v; simp [maskToFinset6, Nat.testBit_and]

private lemma maskToFinset6_or (a b : Nat) :
    maskToFinset6 (a ||| b) = maskToFinset6 a ∪ maskToFinset6 b := by
  ext v; simp [maskToFinset6, Nat.testBit_or]

private lemma maskToFinset6_sdiff (a b : Nat) :
    maskToFinset6 (sdiff6 a b) = maskToFinset6 a \ maskToFinset6 b := by
  have h63 : ∀ v : Fin 6, (63 : Nat).testBit v.val = true := by decide
  ext v; simp [maskToFinset6, sdiff6, Nat.testBit_and, Nat.testBit_xor, h63 v]

private lemma maskToFinset6_63 : maskToFinset6 63 = Finset.univ := by decide

private lemma maskToFinset6_63_xor (a : Nat) :
    maskToFinset6 (63 ^^^ a) = Finset.univ \ maskToFinset6 a := by
  have h63 : ∀ v : Fin 6, (63 : Nat).testBit v.val = true := by decide
  ext v; simp [maskToFinset6, Nat.testBit_xor, h63 v]

private lemma maskToFinset6_sub {a b : Nat} (h : sub6 a b = true) :
    maskToFinset6 a ⊆ maskToFinset6 b := by
  have hEq : (a &&& b) = a := beq_iff_eq.mp h
  intro v hv
  simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  have hb := congrArg (fun n => n.testBit v.val) hEq
  rw [Nat.testBit_and, hv, Bool.true_and] at hb
  exact hb

private lemma maskToFinset6_disj {a b : Nat} (h : disj6 a b = true) :
    Disjoint (maskToFinset6 a) (maskToFinset6 b) := by
  have hEq : (a &&& b) = 0 := beq_iff_eq.mp h
  rw [Finset.disjoint_left]; intro v h1 h2
  simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hb := congrArg (fun n => n.testBit v.val) hEq
  rw [Nat.testBit_and, h1, h2, Nat.zero_testBit] at hb; cases hb

private lemma maskToFinset7_and (a b : Nat) :
    maskToFinset7 (a &&& b) = maskToFinset7 a ∩ maskToFinset7 b := by
  ext l; simp [maskToFinset7, Nat.testBit_and]

private lemma maskToFinset7_or (a b : Nat) :
    maskToFinset7 (a ||| b) = maskToFinset7 a ∪ maskToFinset7 b := by
  ext l; simp [maskToFinset7, Nat.testBit_or]

private lemma maskToFinset7_sdiff (a b : Nat) :
    maskToFinset7 (sdiff7 a b) = maskToFinset7 a \ maskToFinset7 b := by
  have h127 : ∀ l : Fin 7, (127 : Nat).testBit l.val = true := by decide
  ext l; simp [maskToFinset7, sdiff7, Nat.testBit_and, Nat.testBit_xor, h127 l]

private lemma maskToFinset7_0 : maskToFinset7 0 = ∅ := by decide

private lemma maskToFinset7_sub {a b : Nat} (h : sub7 a b = true) :
    maskToFinset7 a ⊆ maskToFinset7 b := by
  have hEq : (a &&& b) = a := beq_iff_eq.mp h
  intro l hl
  simp only [maskToFinset7, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  have hb := congrArg (fun n => n.testBit l.val) hEq
  rw [Nat.testBit_and, hl, Bool.true_and] at hb
  exact hb

private lemma maskToFinset7_disj {a b : Nat} (h : disj7 a b = true) :
    Disjoint (maskToFinset7 a) (maskToFinset7 b) := by
  have hEq : (a &&& b) = 0 := beq_iff_eq.mp h
  rw [Finset.disjoint_left]; intro l h1 h2
  simp only [maskToFinset7, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hb := congrArg (fun n => n.testBit l.val) hEq
  rw [Nat.testBit_and, h1, h2, Nat.zero_testBit] at hb; cases hb

private lemma maskToFinset7_w6BiUnionMask_fin :
    ∀ a : Fin 64, maskToFinset7 (w6BiUnionMask a.val) = (maskToFinset6 a.val).biUnion w6Inc := by
  decide

private lemma maskToFinset7_w6BiUnionMask {a : Nat} (ha : a < 64) :
    maskToFinset7 (w6BiUnionMask a) = (maskToFinset6 a).biUnion w6Inc :=
  maskToFinset7_w6BiUnionMask_fin ⟨a, ha⟩

private lemma maskToFinset7_w6BdryMask_fin :
    ∀ a : Fin 64, maskToFinset7 (w6BdryMask a.val) = boundaryLegs w6Inc (maskToFinset6 a.val) := by
  decide

private lemma maskToFinset7_w6BdryMask {a : Nat} (ha : a < 64) :
    maskToFinset7 (w6BdryMask a) = boundaryLegs w6Inc (maskToFinset6 a) :=
  maskToFinset7_w6BdryMask_fin ⟨a, ha⟩

private lemma w15HasMaskD_mem_exactPrem {menu mv : Nat} (h : w15HasMaskD menu mv = true) :
    (maskToFinset6 mv, boundaryLegs w6Inc (maskToFinset6 mv)) ∈ exactPremSet w6Inc (w15Prem6 menu) := by
  simp only [w15HasMaskD, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨j, _, hjBit, hjMask⟩
  refine Finset.mem_image.mpr ⟨maskToFinset6 mv, ?_, rfl⟩
  rw [← hjMask]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjBit⟩, rfl⟩

/-- Semantic invariant tying a `Part3State` to valid `part3Expr` hypotheses. -/
private structure Part3Valid (rMask cMask : Nat) (st : Part3State) : Prop where
  ha0 : st.a0 < 64
  ha1 : st.a1 < 64
  ha2 : st.a2 < 64
  hs1 : st.s1 < 128
  hs2 : st.s2 < 128
  hc0 : st.c0 < 64
  hc1 : st.c1 < 64
  hc2 : st.c2 < 64
  hS₁C : Disjoint (maskToFinset7 st.s1) (maskToFinset7 cMask)
  hRS₂ : Disjoint (maskToFinset7 rMask) (maskToFinset7 st.s2)
  h12 : Disjoint (maskToFinset7 st.s1) (maskToFinset7 st.s2)
  hO₀ : maskToFinset7 st.s1 ∪ maskToFinset7 st.s2 ⊆ (maskToFinset6 st.a0).biUnion w6Inc
  hO₁ : maskToFinset7 st.s1 ∪ maskToFinset7 cMask ⊆ (maskToFinset6 st.a1).biUnion w6Inc
  hO₂ : maskToFinset7 rMask ∪ maskToFinset7 st.s2 ⊆ (maskToFinset6 st.a2).biUnion w6Inc

private noncomputable def stateToPart3Expr {rMask cMask : Nat}
    (hRC : Disjoint (maskToFinset7 rMask) (maskToFinset7 cMask))
    (body : TNExpr w6Inc (maskToFinset7 rMask ∪ maskToFinset7 cMask))
    (st : Part3State) (hv : Part3Valid rMask cMask st) : TNExpr w6Inc ∅ :=
  part3Expr w6Inc hRC body
    (maskToFinset6 st.a0) (maskToFinset6 st.a1) (maskToFinset6 st.a2)
    (maskToFinset7 st.s1) (maskToFinset7 st.s2)
    hv.hS₁C hv.hRS₂ hv.h12 hv.hO₀ hv.hO₁ hv.hO₂
    (fun v => st.c0.testBit v.val)
    (fun v => st.c1.testBit v.val)
    (fun v => st.c2.testBit v.val)

private lemma w6CanFlipIn_sound {menu ak ok ck mv : Nat}
    (hak : ak < 64) (hck : ck < 64)
    (hOK : maskToFinset7 ok ⊆ (maskToFinset6 ak).biUnion w6Inc)
    (hCan : w6CanFlipIn menu ak ok ck mv = true) :
    (mv < 64) ∧ ((ck ^^^ mv) < 64) ∧
    GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
      (subExprMixed w6Inc (maskToFinset6 ak) (maskToFinset7 ok) hOK (fun v => ck.testBit v.val))
      (subExprMixed w6Inc (maskToFinset6 ak) (maskToFinset7 ok) hOK (fun v => (ck ^^^ mv).testBit v.val)) := by
  simp only [w6CanFlipIn, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, and_assoc] at hCan
  rcases hCan with ⟨hmv, hHas, hSub, hMono, hOBdry, hDisjOut, hDisjOk⟩
  have hSubF : maskToFinset6 mv ⊆ maskToFinset6 ak := maskToFinset6_sub hSub
  have hOB : boundaryLegs w6Inc (maskToFinset6 mv) ⊆ (maskToFinset6 mv).biUnion w6Inc := by
    rw [← maskToFinset7_w6BdryMask hmv, ← maskToFinset7_w6BiUnionMask hmv]
    exact maskToFinset7_sub hOBdry
  have hDisjOutF : Disjoint ((maskToFinset6 ak \ maskToFinset6 mv).biUnion w6Inc)
      ((maskToFinset6 mv).biUnion w6Inc \ boundaryLegs w6Inc (maskToFinset6 mv)) := by
    rw [← maskToFinset6_sdiff, ← maskToFinset7_w6BiUnionMask (sdiff6_lt ak mv hak),
      ← maskToFinset7_w6BiUnionMask hmv, ← maskToFinset7_w6BdryMask hmv, ← maskToFinset7_sdiff]
    exact maskToFinset7_disj hDisjOut
  have hDisjOkF : Disjoint (maskToFinset7 ok)
      ((maskToFinset6 mv).biUnion w6Inc \ boundaryLegs w6Inc (maskToFinset6 mv)) := by
    rw [← maskToFinset7_w6BiUnionMask hmv, ← maskToFinset7_w6BdryMask hmv, ← maskToFinset7_sdiff]
    exact maskToFinset7_disj hDisjOk
  have hOutEq : ∀ e ∈ maskToFinset6 ak \ maskToFinset6 mv,
      ck.testBit e.val = (ck ^^^ mv).testBit e.val := by
    intro e he
    have hnot : mv.testBit e.val = false := by
      have h2 := (Finset.mem_sdiff.mp he).2
      simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact Bool.eq_false_iff.mpr h2
    simp [Nat.testBit_xor, hnot]
  refine ⟨hmv, Nat.xor_lt_two_pow (n := 6) hck hmv, ?_⟩
  rcases hMono with hZero | hAll
  · refine subExprMixed_switch_step (b := false) hOK hSubF hOB (w15HasMaskD_mem_exactPrem hHas)
      hDisjOutF hDisjOkF ?_ ?_ hOutEq
    · intro e he
      have hmv1 : mv.testBit e.val = true := (Finset.mem_filter.mp he).2
      have hb := congrArg (fun n => n.testBit e.val) hZero
      rw [Nat.testBit_and, hmv1, Bool.and_true, Nat.zero_testBit] at hb
      exact hb
    · intro e he
      have hmv1 : mv.testBit e.val = true := (Finset.mem_filter.mp he).2
      have hb := congrArg (fun n => n.testBit e.val) hZero
      rw [Nat.testBit_and, hmv1, Bool.and_true, Nat.zero_testBit] at hb
      simp [Nat.testBit_xor, hb, hmv1]
  · refine subExprMixed_switch_step (b := true) hOK hSubF hOB (w15HasMaskD_mem_exactPrem hHas)
      hDisjOutF hDisjOkF ?_ ?_ hOutEq
    · intro e he
      have hmv1 : mv.testBit e.val = true := (Finset.mem_filter.mp he).2
      have hb := congrArg (fun n => n.testBit e.val) hAll
      rw [Nat.testBit_and, hmv1, Bool.and_true] at hb
      exact hb
    · intro e he
      have hmv1 : mv.testBit e.val = true := (Finset.mem_filter.mp he).2
      have hb := congrArg (fun n => n.testBit e.val) hAll
      rw [Nat.testBit_and, hmv1, Bool.and_true] at hb
      simp [Nat.testBit_xor, hb, hmv1]

private lemma w6CanMoveTo1_sound {menu rMask cMask : Nat}
    (hRC : Disjoint (maskToFinset7 rMask) (maskToFinset7 cMask))
    (body : TNExpr w6Inc (maskToFinset7 rMask ∪ maskToFinset7 cMask))
    (st : Part3State) (hv : Part3Valid rMask cMask st) (u : Nat)
    (hCan : w6CanMoveTo1 cMask st.a0 st.a1 st.s1 st.s2 u = true) :
    let st' : Part3State :=
      { st with
        a0 := sdiff6 st.a0 u
        a1 := st.a1 ||| u
        s1 := st.s1 ^^^ w6BdryMask u
        c1 := sdiff6 st.c1 u ||| (st.c0 &&& u) }
    ∃ hv' : Part3Valid rMask cMask st',
      GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
        (stateToPart3Expr hRC body st hv) (stateToPart3Expr hRC body st' hv') := by
  intro st'
  simp only [w6CanMoveTo1, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hCan
  rcases hCan with ⟨huLt, hSub, hDisj, hS1'C, h12', hO0', hO1', hOU,
    hSp0_1, hSp0_2, hSp0_O1, hSp0_O2, hOU_C, hOU_S2, hS1'_sub,
    hSp1_1, hSp1_2, hSp1_O1, hSp1_O2⟩
  have ha0'Lt : sdiff6 st.a0 u < 64 := sdiff6_lt st.a0 u hv.ha0
  have ha1'Lt : (st.a1 ||| u) < 64 := Nat.or_lt_two_pow (n := 6) hv.ha1 huLt
  have hs1'Lt : (st.s1 ^^^ w6BdryMask u) < 128 := Nat.xor_lt_two_pow (n := 7) hv.hs1 (w6BdryMask_lt u)
  have hc1'Lt : (sdiff6 st.c1 u ||| (st.c0 &&& u)) < 64 :=
    Nat.or_lt_two_pow (n := 6) (sdiff6_lt st.c1 u hv.hc1) (lt_of_le_of_lt Nat.and_le_right huLt)
  have hv' : Part3Valid rMask cMask st' :=
    { ha0 := ha0'Lt, ha1 := ha1'Lt, ha2 := hv.ha2
      hs1 := hs1'Lt, hs2 := hv.hs2
      hc0 := hv.hc0, hc1 := hc1'Lt, hc2 := hv.hc2
      hS₁C := maskToFinset7_disj hS1'C
      hRS₂ := hv.hRS₂
      h12 := maskToFinset7_disj h12'
      hO₀ := by rw [← maskToFinset7_or, ← maskToFinset7_w6BiUnionMask ha0'Lt]; exact maskToFinset7_sub hO0'
      hO₁ := by rw [← maskToFinset7_or, ← maskToFinset7_w6BiUnionMask ha1'Lt]; exact maskToFinset7_sub hO1'
      hO₂ := hv.hO₂ }
  refine ⟨hv', ?_⟩
  have hA0'Eq : maskToFinset6 (sdiff6 st.a0 u) = maskToFinset6 st.a0 \ maskToFinset6 u :=
    maskToFinset6_sdiff st.a0 u
  have hA1'Eq : maskToFinset6 (st.a1 ||| u) = maskToFinset6 u ∪ maskToFinset6 st.a1 := by
    rw [maskToFinset6_or, Finset.union_comm]
  have hMove := part3Expr_move_A0_to_A1 (Prem := exactPremSet w6Inc (w15Prem6 menu)) hRC body
    (maskToFinset6 st.a0) (maskToFinset6 st.a1) (maskToFinset6 st.a2) (maskToFinset6 u)
    (maskToFinset7 st.s1) (maskToFinset7 (st.s1 ^^^ w6BdryMask u)) (maskToFinset7 st.s2)
    (maskToFinset7 (w6BdryMask u))
    (maskToFinset6_sub hSub) (maskToFinset6_disj hDisj)
    hv.hS₁C hv.hRS₂ hv.h12 hv'.hS₁C hv'.h12 hv.hO₀ hv.hO₁ hv.hO₂
    (hA0'Eq ▸ hv'.hO₀) (hA1'Eq ▸ hv'.hO₁)
    (by rw [← maskToFinset7_w6BiUnionMask huLt]; exact maskToFinset7_sub hOU)
    (by rw [← hA0'Eq, ← maskToFinset7_w6BiUnionMask ha0'Lt, ← maskToFinset7_or, ← maskToFinset7_sdiff,
            ← maskToFinset7_w6BiUnionMask huLt]; exact maskToFinset7_disj hSp0_1)
    (by rw [← hA0'Eq, ← maskToFinset7_w6BiUnionMask ha0'Lt, ← maskToFinset7_w6BiUnionMask huLt,
            ← maskToFinset7_sdiff]; exact maskToFinset7_disj hSp0_2)
    (by rw [← hA0'Eq, ← maskToFinset7_w6BiUnionMask ha0'Lt, ← maskToFinset7_or, ← maskToFinset7_sdiff,
            ← maskToFinset7_or]; exact maskToFinset7_disj hSp0_O1)
    (by rw [← maskToFinset7_w6BiUnionMask huLt, ← maskToFinset7_sdiff, ← maskToFinset7_or]; exact maskToFinset7_disj hSp0_O2)
    (maskToFinset7_disj hOU_C) (maskToFinset7_disj hOU_S2)
    (by rw [← maskToFinset7_or]; exact maskToFinset7_sub hS1'_sub)
    (by rw [← maskToFinset7_w6BiUnionMask huLt, ← maskToFinset7_sdiff, ← maskToFinset7_w6BiUnionMask hv.ha1]; exact maskToFinset7_disj hSp1_1)
    (by rw [← maskToFinset7_w6BiUnionMask hv.ha1, ← maskToFinset7_or, ← maskToFinset7_sdiff,
            ← maskToFinset7_w6BiUnionMask huLt]; exact maskToFinset7_disj hSp1_2)
    (by rw [← maskToFinset7_w6BiUnionMask huLt, ← maskToFinset7_sdiff, ← maskToFinset7_or]; exact maskToFinset7_disj hSp1_O1)
    (by rw [← maskToFinset7_w6BiUnionMask hv.ha1, ← maskToFinset7_or, ← maskToFinset7_sdiff,
            ← maskToFinset7_or]; exact maskToFinset7_disj hSp1_O2)
    (c₀ := fun v => st.c0.testBit v.val)
    (c₁ := fun v => st.c1.testBit v.val)
    (c₁' := fun v => st'.c1.testBit v.val)
    (c₂ := fun v => st.c2.testBit v.val)
    (fun e he => by
      have hu1 : u.testBit e.val = true := (Finset.mem_filter.mp he).2
      have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
      simp [st', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hu1, h63])
    (fun e he => by
      have hu0 : u.testBit e.val = false := by
        have hNot : e ∉ maskToFinset6 u := Finset.disjoint_right.mp (maskToFinset6_disj hDisj) he
        simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at hNot
        exact Bool.eq_false_iff.mpr hNot
      have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
      simp [st', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hu0, h63])
  exact hMove.trans (part3Expr_eq_of_eq hRC body hA0'Eq.symm hA1'Eq.symm rfl rfl rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private lemma w6CanMoveTo2_sound {menu rMask cMask : Nat}
    (hRC : Disjoint (maskToFinset7 rMask) (maskToFinset7 cMask))
    (body : TNExpr w6Inc (maskToFinset7 rMask ∪ maskToFinset7 cMask))
    (st : Part3State) (hv : Part3Valid rMask cMask st) (u : Nat)
    (hCan : w6CanMoveTo2 rMask st.a0 st.a2 st.s1 st.s2 u = true) :
    let st' : Part3State :=
      { st with
        a0 := sdiff6 st.a0 u
        a2 := st.a2 ||| u
        s2 := st.s2 ^^^ w6BdryMask u
        c2 := sdiff6 st.c2 u ||| (st.c0 &&& u) }
    ∃ hv' : Part3Valid rMask cMask st',
      GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
        (stateToPart3Expr hRC body st hv) (stateToPart3Expr hRC body st' hv') := by
  intro st'
  simp only [w6CanMoveTo2, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hCan
  rcases hCan with ⟨huLt, hSub, hDisj, hRS2', h12', hO0', hO2', hOU,
    hSp0_1, hSp0_2, hSp0_O1, hSp0_O2, hR_OU, hS1_OU, hS2'_sub,
    hSp2_1, hSp2_2, hSp2_O1, hSp2_O2⟩
  have ha0'Lt : sdiff6 st.a0 u < 64 := sdiff6_lt st.a0 u hv.ha0
  have ha2'Lt : (st.a2 ||| u) < 64 := Nat.or_lt_two_pow (n := 6) hv.ha2 huLt
  have hs2'Lt : (st.s2 ^^^ w6BdryMask u) < 128 := Nat.xor_lt_two_pow (n := 7) hv.hs2 (w6BdryMask_lt u)
  have hc2'Lt : (sdiff6 st.c2 u ||| (st.c0 &&& u)) < 64 :=
    Nat.or_lt_two_pow (n := 6) (sdiff6_lt st.c2 u hv.hc2) (lt_of_le_of_lt Nat.and_le_right huLt)
  have hv' : Part3Valid rMask cMask st' :=
    { ha0 := ha0'Lt, ha1 := hv.ha1, ha2 := ha2'Lt
      hs1 := hv.hs1, hs2 := hs2'Lt
      hc0 := hv.hc0, hc1 := hv.hc1, hc2 := hc2'Lt
      hS₁C := hv.hS₁C
      hRS₂ := maskToFinset7_disj hRS2'
      h12 := maskToFinset7_disj h12'
      hO₀ := by rw [← maskToFinset7_or, ← maskToFinset7_w6BiUnionMask ha0'Lt]; exact maskToFinset7_sub hO0'
      hO₁ := hv.hO₁
      hO₂ := by rw [← maskToFinset7_or, ← maskToFinset7_w6BiUnionMask ha2'Lt]; exact maskToFinset7_sub hO2' }
  refine ⟨hv', ?_⟩
  have hA0'Eq : maskToFinset6 (sdiff6 st.a0 u) = maskToFinset6 st.a0 \ maskToFinset6 u :=
    maskToFinset6_sdiff st.a0 u
  have hA2'Eq : maskToFinset6 (st.a2 ||| u) = maskToFinset6 st.a2 ∪ maskToFinset6 u :=
    maskToFinset6_or st.a2 u
  have hMove := part3Expr_move_A0_to_A2 (Prem := exactPremSet w6Inc (w15Prem6 menu)) hRC body
    (maskToFinset6 st.a0) (maskToFinset6 st.a1) (maskToFinset6 st.a2) (maskToFinset6 u)
    (maskToFinset7 st.s1) (maskToFinset7 st.s2) (maskToFinset7 (st.s2 ^^^ w6BdryMask u))
    (maskToFinset7 (w6BdryMask u))
    (maskToFinset6_sub hSub) (maskToFinset6_disj hDisj)
    hv.hS₁C hv.hRS₂ hv.h12 hv'.hRS₂ hv'.h12 hv.hO₀ hv.hO₁ hv.hO₂
    (hA0'Eq ▸ hv'.hO₀) (hA2'Eq ▸ hv'.hO₂)
    (by rw [← maskToFinset7_w6BiUnionMask huLt]; exact maskToFinset7_sub hOU)
    (by rw [← hA0'Eq, ← maskToFinset7_w6BiUnionMask ha0'Lt, ← maskToFinset7_or, ← maskToFinset7_sdiff,
            ← maskToFinset7_w6BiUnionMask huLt]; exact maskToFinset7_disj hSp0_1)
    (by rw [← hA0'Eq, ← maskToFinset7_w6BiUnionMask ha0'Lt, ← maskToFinset7_w6BiUnionMask huLt,
            ← maskToFinset7_sdiff]; exact maskToFinset7_disj hSp0_2)
    (by rw [← hA0'Eq, ← maskToFinset7_w6BiUnionMask ha0'Lt, ← maskToFinset7_or, ← maskToFinset7_sdiff,
            ← maskToFinset7_or]; exact maskToFinset7_disj hSp0_O1)
    (by rw [← maskToFinset7_w6BiUnionMask huLt, ← maskToFinset7_sdiff, ← maskToFinset7_or]; exact maskToFinset7_disj hSp0_O2)
    (maskToFinset7_disj hR_OU) (maskToFinset7_disj hS1_OU)
    (by rw [← maskToFinset7_or]; exact maskToFinset7_sub hS2'_sub)
    (by rw [← maskToFinset7_w6BiUnionMask hv.ha2, ← maskToFinset7_or, ← maskToFinset7_sdiff,
            ← maskToFinset7_w6BiUnionMask huLt]; exact maskToFinset7_disj hSp2_1)
    (by rw [← maskToFinset7_w6BiUnionMask huLt, ← maskToFinset7_sdiff, ← maskToFinset7_w6BiUnionMask hv.ha2]; exact maskToFinset7_disj hSp2_2)
    (by rw [← maskToFinset7_w6BiUnionMask hv.ha2, ← maskToFinset7_or, ← maskToFinset7_sdiff,
            ← maskToFinset7_or]; exact maskToFinset7_disj hSp2_O1)
    (by rw [← maskToFinset7_w6BiUnionMask huLt, ← maskToFinset7_sdiff, ← maskToFinset7_or]; exact maskToFinset7_disj hSp2_O2)
    (c₀ := fun v => st.c0.testBit v.val)
    (c₁ := fun v => st.c1.testBit v.val)
    (c₂ := fun v => st.c2.testBit v.val)
    (c₂' := fun v => st'.c2.testBit v.val)
    (fun e he => by
      have hu1 : u.testBit e.val = true := (Finset.mem_filter.mp he).2
      have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
      simp [st', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hu1, h63])
    (fun e he => by
      have hu0 : u.testBit e.val = false := by
        have hNot : e ∉ maskToFinset6 u := Finset.disjoint_left.mp (maskToFinset6_disj hDisj) he
        simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at hNot
        exact Bool.eq_false_iff.mpr hNot
      have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
      simp [st', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hu0, h63])
  exact hMove.trans (part3Expr_eq_of_eq hRC body hA0'Eq.symm rfl hA2'Eq.symm rfl rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private lemma nat_sdiff6_or_self {a u : Nat} (ha : a < 64) (hu : u < 64) (hDisj : disj6 u a = true) :
    sdiff6 (a ||| u) u = a := by
  have h0 : (u &&& a) = 0 := beq_iff_eq.mp hDisj
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 6
  · have h63 : (63 : Nat).testBit k = true := testBit_63 ⟨k, hk⟩
    have hb := congrArg (fun n => n.testBit k) h0
    simp only [sdiff6, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, h63, Nat.zero_testBit] at hb ⊢
    cases huB : u.testBit k <;> cases haB : a.testBit k <;> simp [huB, haB] at hb ⊢
  · have ha0 : a.testBit k = false := testBit_eq_false_of_lt_pow (n := 6) ha (by omega)
    have hu0 : u.testBit k = false := testBit_eq_false_of_lt_pow (n := 6) hu (by omega)
    simp [sdiff6, Nat.testBit_and, Nat.testBit_or, ha0, hu0]

private lemma nat_sdiff6_or_sub {a u : Nat} (ha : a < 64) (hu : u < 64) (hSub : sub6 u a = true) :
    (sdiff6 a u ||| u) = a := by
  have hEq : (u &&& a) = u := beq_iff_eq.mp hSub
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 6
  · have h63 : (63 : Nat).testBit k = true := testBit_63 ⟨k, hk⟩
    have hb := congrArg (fun n => n.testBit k) hEq
    simp only [sdiff6, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, h63] at hb ⊢
    cases huB : u.testBit k <;> cases haB : a.testBit k <;> simp [huB, haB] at hb ⊢
  · have ha0 : a.testBit k = false := testBit_eq_false_of_lt_pow (n := 6) ha (by omega)
    have hu0 : u.testBit k = false := testBit_eq_false_of_lt_pow (n := 6) hu (by omega)
    simp [sdiff6, Nat.testBit_and, Nat.testBit_or, ha0, hu0]

private lemma w6StepPart3Op_sound {menu rMask cMask : Nat}
    (hRC : Disjoint (maskToFinset7 rMask) (maskToFinset7 cMask))
    (body : TNExpr w6Inc (maskToFinset7 rMask ∪ maskToFinset7 cMask))
    {st st' : Part3State} (hv : Part3Valid rMask cMask st) (op : Part3Op)
    (hStep : w6StepPart3Op menu rMask cMask st op = some st') :
    ∃ hv' : Part3Valid rMask cMask st',
      GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
        (stateToPart3Expr hRC body st hv) (stateToPart3Expr hRC body st' hv') := by
  cases op with
  | moveTo1 u =>
    unfold w6StepPart3Op at hStep
    by_cases hCan : w6CanMoveTo1 cMask st.a0 st.a1 st.s1 st.s2 u = true
    · simp only [hCan, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      exact w6CanMoveTo1_sound hRC body st hv u hCan
    · simp only [hCan, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | moveFrom1 u =>
    unfold w6StepPart3Op at hStep
    dsimp only at hStep
    by_cases hCond : (decide (u < 64) && sub6 u st.a1 && disj6 u st.a0 &&
        disj7 (st.s1 ^^^ w6BdryMask u) cMask && disj7 (st.s1 ^^^ w6BdryMask u) st.s2 &&
        sub7 ((st.s1 ^^^ w6BdryMask u) ||| st.s2) (w6BiUnionMask (st.a0 ||| u)) &&
        sub7 ((st.s1 ^^^ w6BdryMask u) ||| cMask) (w6BiUnionMask (sdiff6 st.a1 u)) &&
        w6CanMoveTo1 cMask (st.a0 ||| u) (sdiff6 st.a1 u) (st.s1 ^^^ w6BdryMask u) st.s2 u) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨huLt, hSub⟩, hDisj⟩, hS1'C⟩, h12'⟩, hO0'⟩, hO1'⟩, hCan⟩
      let a0' := st.a0 ||| u
      let a1' := sdiff6 st.a1 u
      let s1' := st.s1 ^^^ w6BdryMask u
      let c0' := sdiff6 st.c0 u ||| (st.c1 &&& u)
      have ha0'Lt : a0' < 64 := Nat.or_lt_two_pow (n := 6) hv.ha0 huLt
      have ha1'Lt : a1' < 64 := sdiff6_lt st.a1 u hv.ha1
      have hs1'Lt : s1' < 128 := Nat.xor_lt_two_pow (n := 7) hv.hs1 (w6BdryMask_lt u)
      have hc0'Lt : c0' < 64 :=
        Nat.or_lt_two_pow (n := 6) (sdiff6_lt st.c0 u hv.hc0) (lt_of_le_of_lt Nat.and_le_right huLt)
      let st' : Part3State := { st with a0 := a0', a1 := a1', s1 := s1', c0 := c0' }
      have hv' : Part3Valid rMask cMask st' :=
        { ha0 := ha0'Lt, ha1 := ha1'Lt, ha2 := hv.ha2
          hs1 := hs1'Lt, hs2 := hv.hs2
          hc0 := hc0'Lt, hc1 := hv.hc1, hc2 := hv.hc2
          hS₁C := maskToFinset7_disj hS1'C
          hRS₂ := hv.hRS₂
          h12 := maskToFinset7_disj h12'
          hO₀ := by rw [← maskToFinset7_or, ← maskToFinset7_w6BiUnionMask ha0'Lt]; exact maskToFinset7_sub hO0'
          hO₁ := by rw [← maskToFinset7_or, ← maskToFinset7_w6BiUnionMask ha1'Lt]; exact maskToFinset7_sub hO1'
          hO₂ := hv.hO₂ }
      refine ⟨hv', ?_⟩
      rcases w6CanMoveTo1_sound (menu := menu) hRC body st' hv' u hCan with ⟨hvBack, hBack⟩
      have hBackEq : sdiff6 a0' u = st.a0 := nat_sdiff6_or_self hv.ha0 huLt hDisj
      have hBackA1 : (a1' ||| u) = st.a1 := nat_sdiff6_or_sub hv.ha1 huLt hSub
      have hBackS1 : (s1' ^^^ w6BdryMask u) = st.s1 := by
        dsimp only [s1']; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hColEq : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
          (stateToPart3Expr hRC body st hv)
          (part3Expr w6Inc hRC body
            (maskToFinset6 st.a0) (maskToFinset6 st.a1) (maskToFinset6 st.a2)
            (maskToFinset7 st.s1) (maskToFinset7 st.s2)
            hv.hS₁C hv.hRS₂ hv.h12 hv.hO₀ hv.hO₁ hv.hO₂
            (fun v => c0'.testBit v.val)
            (fun v => (sdiff6 st.c1 u ||| (c0' &&& u)).testBit v.val)
            (fun v => st.c2.testBit v.val)) := by
        refine part3Expr_congr hRC _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ (.refl body)
        · intro e he
          have hu0 : u.testBit e.val = false := by
            have hNot : e ∉ maskToFinset6 u := Finset.disjoint_right.mp (maskToFinset6_disj hDisj) he
            simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at hNot
            exact Bool.eq_false_iff.mpr hNot
          have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
          simp [c0', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hu0, h63]
        · intro e _
          have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
          by_cases huB : u.testBit e.val = true
          · simp [c0', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, huB, h63]
          · have huF : u.testBit e.val = false := Bool.eq_false_iff.mpr huB
            simp [c0', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, huF, h63]
        · intro e _; rfl
      exact hColEq.trans ((part3Expr_eq_of_eq hRC body
        (congrArg maskToFinset6 hBackEq.symm)
        (congrArg maskToFinset6 hBackA1.symm) rfl
        (congrArg maskToFinset7 hBackS1.symm) rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans hBack.symm)
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | moveTo2 u =>
    unfold w6StepPart3Op at hStep
    by_cases hCan : w6CanMoveTo2 rMask st.a0 st.a2 st.s1 st.s2 u = true
    · simp only [hCan, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      exact w6CanMoveTo2_sound hRC body st hv u hCan
    · simp only [hCan, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | moveFrom2 u =>
    unfold w6StepPart3Op at hStep
    dsimp only at hStep
    by_cases hCond : (decide (u < 64) && sub6 u st.a2 && disj6 u st.a0 &&
        disj7 rMask (st.s2 ^^^ w6BdryMask u) && disj7 st.s1 (st.s2 ^^^ w6BdryMask u) &&
        sub7 (st.s1 ||| (st.s2 ^^^ w6BdryMask u)) (w6BiUnionMask (st.a0 ||| u)) &&
        sub7 (rMask ||| (st.s2 ^^^ w6BdryMask u)) (w6BiUnionMask (sdiff6 st.a2 u)) &&
        w6CanMoveTo2 rMask (st.a0 ||| u) (sdiff6 st.a2 u) st.s1 (st.s2 ^^^ w6BdryMask u) u) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨huLt, hSub⟩, hDisj⟩, hRS2'⟩, h12'⟩, hO0'⟩, hO2'⟩, hCan⟩
      let a0' := st.a0 ||| u
      let a2' := sdiff6 st.a2 u
      let s2' := st.s2 ^^^ w6BdryMask u
      let c0' := sdiff6 st.c0 u ||| (st.c2 &&& u)
      have ha0'Lt : a0' < 64 := Nat.or_lt_two_pow (n := 6) hv.ha0 huLt
      have ha2'Lt : a2' < 64 := sdiff6_lt st.a2 u hv.ha2
      have hs2'Lt : s2' < 128 := Nat.xor_lt_two_pow (n := 7) hv.hs2 (w6BdryMask_lt u)
      have hc0'Lt : c0' < 64 :=
        Nat.or_lt_two_pow (n := 6) (sdiff6_lt st.c0 u hv.hc0) (lt_of_le_of_lt Nat.and_le_right huLt)
      let st' : Part3State := { st with a0 := a0', a2 := a2', s2 := s2', c0 := c0' }
      have hv' : Part3Valid rMask cMask st' :=
        { ha0 := ha0'Lt, ha1 := hv.ha1, ha2 := ha2'Lt
          hs1 := hv.hs1, hs2 := hs2'Lt
          hc0 := hc0'Lt, hc1 := hv.hc1, hc2 := hv.hc2
          hS₁C := hv.hS₁C
          hRS₂ := maskToFinset7_disj hRS2'
          h12 := maskToFinset7_disj h12'
          hO₀ := by rw [← maskToFinset7_or, ← maskToFinset7_w6BiUnionMask ha0'Lt]; exact maskToFinset7_sub hO0'
          hO₁ := hv.hO₁
          hO₂ := by rw [← maskToFinset7_or, ← maskToFinset7_w6BiUnionMask ha2'Lt]; exact maskToFinset7_sub hO2' }
      refine ⟨hv', ?_⟩
      rcases w6CanMoveTo2_sound (menu := menu) hRC body st' hv' u hCan with ⟨hvBack, hBack⟩
      have hBackEq : sdiff6 a0' u = st.a0 := nat_sdiff6_or_self hv.ha0 huLt hDisj
      have hBackA2 : (a2' ||| u) = st.a2 := nat_sdiff6_or_sub hv.ha2 huLt hSub
      have hBackS2 : (s2' ^^^ w6BdryMask u) = st.s2 := by
        dsimp only [s2']; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hColEq : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
          (stateToPart3Expr hRC body st hv)
          (part3Expr w6Inc hRC body
            (maskToFinset6 st.a0) (maskToFinset6 st.a1) (maskToFinset6 st.a2)
            (maskToFinset7 st.s1) (maskToFinset7 st.s2)
            hv.hS₁C hv.hRS₂ hv.h12 hv.hO₀ hv.hO₁ hv.hO₂
            (fun v => c0'.testBit v.val)
            (fun v => st.c1.testBit v.val)
            (fun v => (sdiff6 st.c2 u ||| (c0' &&& u)).testBit v.val)) := by
        refine part3Expr_congr hRC _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ (.refl body)
        · intro e he
          have hu0 : u.testBit e.val = false := by
            have hNot : e ∉ maskToFinset6 u := Finset.disjoint_right.mp (maskToFinset6_disj hDisj) he
            simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at hNot
            exact Bool.eq_false_iff.mpr hNot
          have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
          simp [c0', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hu0, h63]
        · intro e _; rfl
        · intro e _
          have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
          by_cases huB : u.testBit e.val = true
          · simp [c0', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, huB, h63]
          · have huF : u.testBit e.val = false := Bool.eq_false_iff.mpr huB
            simp [c0', sdiff6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, huF, h63]
      exact hColEq.trans ((part3Expr_eq_of_eq hRC body
        (congrArg maskToFinset6 hBackEq.symm) rfl
        (congrArg maskToFinset6 hBackA2.symm) rfl
        (congrArg maskToFinset7 hBackS2.symm) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans hBack.symm)
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | flip0 mv =>
    unfold w6StepPart3Op at hStep
    by_cases hCan : w6CanFlipIn menu st.a0 (st.s1 ||| st.s2) st.c0 mv = true
    · simp only [hCan, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have hOK : maskToFinset7 (st.s1 ||| st.s2) ⊆ (maskToFinset6 st.a0).biUnion w6Inc := by
        rw [maskToFinset7_or]; exact hv.hO₀
      rcases w6CanFlipIn_sound hv.ha0 hv.hc0 hOK hCan with ⟨_, hc0'Lt, hSw⟩
      have hv' : Part3Valid rMask cMask { st with c0 := st.c0 ^^^ mv } :=
        { hv with hc0 := hc0'Lt }
      refine ⟨hv', .cast_congr _ (.sumOut_congr _ (.mul_congr ?_ (.refl _)))⟩
      exact (subExprMixed_congr _ _ _ (fun _ _ => rfl)).trans
        (by
          have hEq : maskToFinset7 (st.s1 ||| st.s2) = maskToFinset7 st.s1 ∪ maskToFinset7 st.s2 :=
            maskToFinset7_or st.s1 st.s2
          -- Transport `hSw` across `hEq`
          revert hSw; generalize maskToFinset7 (st.s1 ||| st.s2) = O at hEq hOK ⊢
          subst hEq; intro hSw; exact hSw)
    · simp only [hCan, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | flip1 mv =>
    unfold w6StepPart3Op at hStep
    by_cases hCan : w6CanFlipIn menu st.a1 (st.s1 ||| cMask) st.c1 mv = true
    · simp only [hCan, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have hOK : maskToFinset7 (st.s1 ||| cMask) ⊆ (maskToFinset6 st.a1).biUnion w6Inc := by
        rw [maskToFinset7_or]; exact hv.hO₁
      rcases w6CanFlipIn_sound hv.ha1 hv.hc1 hOK hCan with ⟨_, hc1'Lt, hSw⟩
      have hv' : Part3Valid rMask cMask { st with c1 := st.c1 ^^^ mv } :=
        { hv with hc1 := hc1'Lt }
      refine ⟨hv', .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.genInv_congr hRC hv.hS₁C hv.hRS₂ hv.h12 ?_ (.refl _) (.refl _))))⟩
      have hEq : maskToFinset7 (st.s1 ||| cMask) = maskToFinset7 st.s1 ∪ maskToFinset7 cMask :=
        maskToFinset7_or st.s1 cMask
      revert hSw; generalize maskToFinset7 (st.s1 ||| cMask) = O at hEq hOK ⊢
      subst hEq; intro hSw; exact hSw
    · simp only [hCan, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | flip2 mv =>
    unfold w6StepPart3Op at hStep
    by_cases hCan : w6CanFlipIn menu st.a2 (rMask ||| st.s2) st.c2 mv = true
    · simp only [hCan, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have hOK : maskToFinset7 (rMask ||| st.s2) ⊆ (maskToFinset6 st.a2).biUnion w6Inc := by
        rw [maskToFinset7_or]; exact hv.hO₂
      rcases w6CanFlipIn_sound hv.ha2 hv.hc2 hOK hCan with ⟨_, hc2'Lt, hSw⟩
      have hv' : Part3Valid rMask cMask { st with c2 := st.c2 ^^^ mv } :=
        { hv with hc2 := hc2'Lt }
      refine ⟨hv', .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.genInv_congr hRC hv.hS₁C hv.hRS₂ hv.h12 (.refl _) (.refl _) ?_)))⟩
      have hEq : maskToFinset7 (rMask ||| st.s2) = maskToFinset7 rMask ∪ maskToFinset7 st.s2 :=
        maskToFinset7_or rMask st.s2
      revert hSw; generalize maskToFinset7 (rMask ||| st.s2) = O at hEq hOK ⊢
      subst hEq; intro hSw; exact hSw
    · simp only [hCan, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep

private lemma w6RunPart3Ops_sound {menu rMask cMask : Nat}
    (hRC : Disjoint (maskToFinset7 rMask) (maskToFinset7 cMask))
    (body : TNExpr w6Inc (maskToFinset7 rMask ∪ maskToFinset7 cMask))
    (ops : List Part3Op) :
    ∀ {st stf : Part3State} (hv : Part3Valid rMask cMask st),
      w6RunPart3Ops menu rMask cMask st ops = some stf →
      ∃ hvf : Part3Valid rMask cMask stf,
        GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
          (stateToPart3Expr hRC body st hv) (stateToPart3Expr hRC body stf hvf) := by
  induction ops with
  | nil =>
    intro st stf hv h
    simp only [w6RunPart3Ops, Option.some.injEq] at h
    subst h
    exact ⟨hv, .refl _⟩
  | cons op rest ih =>
    intro st stf hv h
    unfold w6RunPart3Ops at h
    cases hs : w6StepPart3Op menu rMask cMask st op with
    | none => simp only [hs] at h; cases h
    | some st1 =>
      simp only [hs] at h
      rcases w6StepPart3Op_sound hRC body hv op hs with ⟨hv1, hEq1⟩
      rcases ih hv1 h with ⟨hvf, hEq2⟩
      exact ⟨hvf, hEq1.trans hEq2⟩

/-- Soundness of one top-level `WedgePureSeg` on `subExprMixed w6Inc Finset.univ ∅`. -/
private lemma w15StepPureSeg_sound {menu cur nxt : Nat} (seg : WedgePureSeg)
    (hStep : w15StepPureSeg menu cur seg = some nxt) :
    (cur < 64) ∧ (nxt < 64) ∧
    GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
      (subExprMixed w6Inc Finset.univ ∅ (Finset.empty_subset _) (fun v => cur.testBit v.val))
      (subExprMixed w6Inc Finset.univ ∅ (Finset.empty_subset _) (fun v => nxt.testBit v.val)) := by
  cases seg with
  | directFlip mv =>
    unfold w15StepPureSeg at hStep
    by_cases hCond : (decide (cur < 64) && w6CanFlipIn menu 63 0 cur mv) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      rcases hCond with ⟨hcur, hCan⟩
      have hOK : maskToFinset7 0 ⊆ (maskToFinset6 63).biUnion w6Inc := by
        rw [maskToFinset7_0]; exact Finset.empty_subset _
      rcases w6CanFlipIn_sound (by omega) hcur hOK hCan with ⟨_, hnxt, hSw⟩
      refine ⟨hcur, hnxt, ?_⟩
      have hA : maskToFinset6 63 = Finset.univ := maskToFinset6_63
      have hO : maskToFinset7 0 = ∅ := maskToFinset7_0
      revert hSw; generalize maskToFinset6 63 = A at hA hOK ⊢; generalize maskToFinset7 0 = O at hO hOK ⊢
      subst hA; subst hO; intro hSw; exact hSw
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | expand3Part blk side flipBody ops =>
    unfold w15StepPureSeg at hStep
    by_cases hBnd : (decide (cur < 64) && decide (blk < 64) && decide (side < 128)) = true
    · simp only [hBnd, ↓reduceIte] at hStep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
      rcases hBnd with ⟨⟨hcur, hblk⟩, hside⟩
      let cut := w6BdryMask blk
      let rMask := sdiff7 cut side
      let cMask := side
      let a0Init := 63 ^^^ blk
      let bBlk := w6BiUnionMask blk
      let bComp := w6BiUnionMask a0Init
      have hcutLt : cut < 128 := w6BdryMask_lt blk
      have hrLt : rMask < 128 := sdiff7_lt cut side hcutLt
      have ha0Lt : a0Init < 64 := Nat.xor_lt_two_pow (n := 6) (by omega) hblk
      by_cases hInit : (sub7 side cut && disj7 rMask cMask &&
          sub7 cut bBlk && sub7 cut bComp &&
          disj7 (sdiff7 bComp cut) bBlk && disj7 (sdiff7 bBlk cut) bComp) = true
      · have hInit' : (sub7 side (w6BdryMask blk) && disj7 (sdiff7 (w6BdryMask blk) side) side &&
            sub7 (w6BdryMask blk) (w6BiUnionMask blk) && sub7 (w6BdryMask blk) (w6BiUnionMask (63 ^^^ blk)) &&
            disj7 (sdiff7 (w6BiUnionMask (63 ^^^ blk)) (w6BdryMask blk)) (w6BiUnionMask blk) &&
            disj7 (sdiff7 (w6BiUnionMask blk) (w6BdryMask blk)) (w6BiUnionMask (63 ^^^ blk))) = true := hInit
        simp only [hInit', ↓reduceIte] at hStep
        simp only [Bool.and_eq_true] at hInit
        rcases hInit with ⟨⟨⟨⟨⟨hSideSub, hRCb⟩, hCutBlk⟩, hCutComp⟩, hDisj1⟩, hDisj2⟩
        have hRC : Disjoint (maskToFinset7 rMask) (maskToFinset7 cMask) := maskToFinset7_disj hRCb
        have hUnionRC : maskToFinset7 rMask ∪ maskToFinset7 cMask = maskToFinset7 cut := by
          dsimp only [rMask, cMask]
          rw [maskToFinset7_sdiff, Finset.sdiff_union_of_subset (maskToFinset7_sub hSideSub)]
        have hG_RC : maskToFinset7 rMask ∪ maskToFinset7 cMask ⊆ (maskToFinset6 blk).biUnion w6Inc := by
          rw [hUnionRC, ← maskToFinset7_w6BiUnionMask hblk]; exact maskToFinset7_sub hCutBlk
        have hComp_RC : maskToFinset7 rMask ∪ maskToFinset7 cMask ⊆ (Finset.univ \ maskToFinset6 blk).biUnion w6Inc := by
          rw [hUnionRC, ← maskToFinset6_63_xor blk, ← maskToFinset7_w6BiUnionMask ha0Lt]
          exact maskToFinset7_sub hCutComp
        have hDisj1F : Disjoint ((Finset.univ \ maskToFinset6 blk).biUnion w6Inc \ (maskToFinset7 rMask ∪ maskToFinset7 cMask))
            ((maskToFinset6 blk).biUnion w6Inc) := by
          rw [hUnionRC, ← maskToFinset6_63_xor blk, ← maskToFinset7_w6BiUnionMask ha0Lt,
            ← maskToFinset7_w6BiUnionMask hblk, ← maskToFinset7_sdiff]
          exact maskToFinset7_disj hDisj1
        have hDisj2F : Disjoint ((maskToFinset6 blk).biUnion w6Inc \ (maskToFinset7 rMask ∪ maskToFinset7 cMask))
            ((Finset.univ \ maskToFinset6 blk).biUnion w6Inc) := by
          rw [hUnionRC, ← maskToFinset6_63_xor blk, ← maskToFinset7_w6BiUnionMask ha0Lt,
            ← maskToFinset7_w6BiUnionMask hblk, ← maskToFinset7_sdiff]
          exact maskToFinset7_disj hDisj2
        let st0 : Part3State :=
          { a0 := a0Init, a1 := blk, a2 := blk, s1 := rMask, s2 := cMask, c0 := cur, c1 := cur, c2 := cur }
        have hv0 : Part3Valid rMask cMask st0 :=
          { ha0 := ha0Lt, ha1 := hblk, ha2 := hblk, hs1 := hrLt, hs2 := hside
            hc0 := hcur, hc1 := hcur, hc2 := hcur
            hS₁C := hRC, hRS₂ := hRC, h12 := hRC
            hO₀ := by rw [maskToFinset6_63_xor]; exact hComp_RC
            hO₁ := hG_RC, hO₂ := hG_RC }
        change (match w6RunPart3Ops menu rMask cMask st0 ops with
          | none => none
          | some stf =>
            if stf.a0 == a0Init && stf.a1 == blk && stf.a2 == blk &&
               stf.s1 == rMask && stf.s2 == cMask then
              if flipBody then
                if w15HasMaskD menu blk && (((cur &&& blk) == 0) || ((cur &&& blk) == blk)) then
                  let cBody := cur ^^^ blk
                  if (stf.c1 &&& blk) == (cBody &&& blk) && (stf.c2 &&& blk) == (cBody &&& blk) then
                    some ((stf.c0 &&& a0Init) ||| (cBody &&& blk))
                  else none
                else none
              else
                if (stf.c1 &&& blk) == (cur &&& blk) && (stf.c2 &&& blk) == (cur &&& blk) then
                  some ((stf.c0 &&& a0Init) ||| (cur &&& blk))
                else none
            else none) = some nxt at hStep
        cases hRun : w6RunPart3Ops menu rMask cMask st0 ops with
        | none => simp only [hRun] at hStep; cases hStep
        | some stf =>
          simp only [hRun] at hStep
          let body0 := subExprMixed w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC
            (fun v => cur.testBit v.val)
          rcases w6RunPart3Ops_sound hRC body0 ops hv0 hRun with ⟨hvf, hOpsEq⟩
          by_cases hRet : (stf.a0 == a0Init && stf.a1 == blk && stf.a2 == blk &&
              stf.s1 == rMask && stf.s2 == cMask) = true
          · simp only [hRet, ↓reduceIte] at hStep
            simp only [Bool.and_eq_true, beq_iff_eq] at hRet
            rcases hRet with ⟨⟨⟨⟨ha0Eq, ha1Eq⟩, ha2Eq⟩, hs1Eq⟩, hs2Eq⟩
            have hOpen : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                (subExprMixed w6Inc Finset.univ ∅ (Finset.empty_subset _) (fun v => cur.testBit v.val))
                (stateToPart3Expr hRC body0 st0 hv0) :=
              (part3Expr_open (maskToFinset6 blk) hRC hComp_RC hG_RC hDisj1F hDisj2F (fun v => cur.testBit v.val)).trans
                (part3Expr_eq_of_eq hRC body0 (maskToFinset6_63_xor blk).symm rfl rfl rfl rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
            cases flipBody with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hStep
              by_cases hCol : ((stf.c1 &&& blk) == (cur &&& blk) && (stf.c2 &&& blk) == (cur &&& blk)) = true
              · simp only [hCol, ↓reduceIte, Option.some.injEq] at hStep
                subst hStep
                simp only [Bool.and_eq_true, beq_iff_eq] at hCol
                rcases hCol with ⟨hc1Eq, hc2Eq⟩
                have hnxtLt : ((stf.c0 &&& a0Init) ||| (cur &&& blk)) < 64 :=
                  Nat.or_lt_two_pow (n := 6) (lt_of_le_of_lt Nat.and_le_right ha0Lt) (lt_of_le_of_lt Nat.and_le_right hblk)
                refine ⟨hcur, hnxtLt, ?_⟩
                let cNxt : Fin 6 → Bool := fun v => ((stf.c0 &&& a0Init) ||| (cur &&& blk)).testBit v.val
                have hClose := (part3Expr_open (Prem := exactPremSet w6Inc (w15Prem6 menu))
                  (maskToFinset6 blk) hRC hComp_RC hG_RC hDisj1F hDisj2F cNxt).symm
                have hBodyEq : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                    body0 (subExprMixed w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC cNxt) := by
                  refine subExprMixed_congr _ _ _ fun e he => ?_
                  have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                  have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                  simp [cNxt, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb1, h63]
                have hEndCongr : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                    (stateToPart3Expr hRC body0 stf hvf)
                    (part3Expr w6Inc hRC (subExprMixed w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC cNxt)
                      (Finset.univ \ maskToFinset6 blk) (maskToFinset6 blk) (maskToFinset6 blk)
                      (maskToFinset7 rMask) (maskToFinset7 cMask) hRC hRC hRC hComp_RC hG_RC hG_RC cNxt cNxt cNxt) := by
                  refine (part3Expr_eq_of_eq hRC body0
                    (by rw [ha0Eq, maskToFinset6_63_xor]) (congrArg maskToFinset6 ha1Eq)
                    (congrArg maskToFinset6 ha2Eq) (congrArg maskToFinset7 hs1Eq)
                    (congrArg maskToFinset7 hs2Eq) _ _ _ _ _ _ hRC hRC hRC hComp_RC hG_RC hG_RC _ _ _).trans ?_
                  refine part3Expr_congr hRC _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ hBodyEq
                  · intro e he
                    have hb0 : blk.testBit e.val = false := by
                      have hnot := (Finset.mem_sdiff.mp he).2
                      simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                      exact Bool.eq_false_iff.mpr hnot
                    have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                    simp [cNxt, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb0, h63]
                  · intro e he
                    have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                    have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                    have hbit := congrArg (fun n => n.testBit e.val) hc1Eq
                    simp only [Nat.testBit_and, hb1, Bool.and_true] at hbit
                    simp [cNxt, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb1, h63, hbit]
                  · intro e he
                    have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                    have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                    have hbit := congrArg (fun n => n.testBit e.val) hc2Eq
                    simp only [Nat.testBit_and, hb1, Bool.and_true] at hbit
                    simp [cNxt, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb1, h63, hbit]
                exact hOpen.trans (hOpsEq.trans (hEndCongr.trans hClose))
              · simp only [hCol, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
            | true =>
              simp only [↓reduceIte] at hStep
              by_cases hFlip : (w15HasMaskD menu blk && (((cur &&& blk) == 0) || ((cur &&& blk) == blk))) = true
              · simp only [hFlip, ↓reduceIte] at hStep
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hFlip
                rcases hFlip with ⟨hHasBlk, hMonoBlk⟩
                let cBody := cur ^^^ blk
                by_cases hCol : ((stf.c1 &&& blk) == ((cur ^^^ blk) &&& blk) && (stf.c2 &&& blk) == ((cur ^^^ blk) &&& blk)) = true
                · simp only [hCol, ↓reduceIte, Option.some.injEq] at hStep
                  subst hStep
                  simp only [Bool.and_eq_true, beq_iff_eq] at hCol
                  rcases hCol with ⟨hc1Eq, hc2Eq⟩
                  have hnxtLt : ((stf.c0 &&& a0Init) ||| (cBody &&& blk)) < 64 :=
                    Nat.or_lt_two_pow (n := 6) (lt_of_le_of_lt Nat.and_le_right ha0Lt) (lt_of_le_of_lt Nat.and_le_right hblk)
                  refine ⟨hcur, hnxtLt, ?_⟩
                  let cNxt : Fin 6 → Bool := fun v => ((stf.c0 &&& a0Init) ||| (cBody &&& blk)).testBit v.val
                  have hClose := (part3Expr_open (Prem := exactPremSet w6Inc (w15Prem6 menu))
                    (maskToFinset6 blk) hRC hComp_RC hG_RC hDisj1F hDisj2F cNxt).symm
                  have hBdryEq : maskToFinset7 rMask ∪ maskToFinset7 cMask = boundaryLegs w6Inc (maskToFinset6 blk) := by
                    rw [hUnionRC, maskToFinset7_w6BdryMask hblk]
                  have hPBlk : (maskToFinset6 blk, maskToFinset7 rMask ∪ maskToFinset7 cMask) ∈ exactPremSet w6Inc (w15Prem6 menu) := by
                    rw [hBdryEq]; exact w15HasMaskD_mem_exactPrem hHasBlk
                  have hBodyFlip : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                      body0 (subExprMixed w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC cNxt) := by
                    rcases hMonoBlk with hZero | hAll
                    · have h1 : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                          body0 (subExpr w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC false) :=
                        (subExprMixed_congr _ _ _ fun e he => by
                          have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                          have hbit := congrArg (fun n => n.testBit e.val) hZero
                          rw [Nat.testBit_and, hb1, Bool.and_true, Nat.zero_testBit] at hbit; exact hbit).trans
                        (subExprMixed_const _ _ _ false)
                      have h2 : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                          (subExpr w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC true)
                          (subExprMixed w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC cNxt) :=
                        (subExprMixed_const _ _ _ true).symm.trans (subExprMixed_congr _ _ _ fun e he => by
                          have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                          have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                          have hbit := congrArg (fun n => n.testBit e.val) hZero
                          rw [Nat.testBit_and, hb1, Bool.and_true, Nat.zero_testBit] at hbit
                          simp [cNxt, cBody, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb1, h63, hbit])
                      exact h1.trans ((GenInvTNEq.premiseSwap hPBlk hG_RC).trans h2)
                    · have h1 : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                          body0 (subExpr w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC true) :=
                        (subExprMixed_congr _ _ _ fun e he => by
                          have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                          have hbit := congrArg (fun n => n.testBit e.val) hAll
                          rw [Nat.testBit_and, hb1, Bool.and_true] at hbit; exact hbit).trans
                        (subExprMixed_const _ _ _ true)
                      have h2 : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                          (subExpr w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC false)
                          (subExprMixed w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC cNxt) :=
                        (subExprMixed_const _ _ _ false).symm.trans (subExprMixed_congr _ _ _ fun e he => by
                          have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                          have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                          have hbit := congrArg (fun n => n.testBit e.val) hAll
                          rw [Nat.testBit_and, hb1, Bool.and_true] at hbit
                          simp [cNxt, cBody, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb1, h63, hbit])
                      exact h1.trans ((GenInvTNEq.premiseSwap hPBlk hG_RC).symm.trans h2)
                  have hEndCongr : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
                      (stateToPart3Expr hRC body0 stf hvf)
                      (part3Expr w6Inc hRC (subExprMixed w6Inc (maskToFinset6 blk) (maskToFinset7 rMask ∪ maskToFinset7 cMask) hG_RC cNxt)
                        (Finset.univ \ maskToFinset6 blk) (maskToFinset6 blk) (maskToFinset6 blk)
                        (maskToFinset7 rMask) (maskToFinset7 cMask) hRC hRC hRC hComp_RC hG_RC hG_RC cNxt cNxt cNxt) := by
                    refine (part3Expr_eq_of_eq hRC body0
                      (by rw [ha0Eq, maskToFinset6_63_xor]) (congrArg maskToFinset6 ha1Eq)
                      (congrArg maskToFinset6 ha2Eq) (congrArg maskToFinset7 hs1Eq)
                      (congrArg maskToFinset7 hs2Eq) _ _ _ _ _ _ hRC hRC hRC hComp_RC hG_RC hG_RC _ _ _).trans ?_
                    refine part3Expr_congr hRC _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ hBodyFlip
                    · intro e he
                      have hb0 : blk.testBit e.val = false := by
                        have hnot := (Finset.mem_sdiff.mp he).2
                        simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                        exact Bool.eq_false_iff.mpr hnot
                      have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                      simp [cNxt, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb0, h63]
                    · intro e he
                      have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                      have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                      have hbit := congrArg (fun n => n.testBit e.val) hc1Eq
                      simp only [Nat.testBit_and, hb1, Bool.and_true] at hbit
                      simp [cNxt, cBody, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb1, h63, hbit]
                    · intro e he
                      have hb1 : blk.testBit e.val = true := (Finset.mem_filter.mp he).2
                      have h63 : (63 : Nat).testBit e.val = true := testBit_63 e
                      have hbit := congrArg (fun n => n.testBit e.val) hc2Eq
                      simp only [Nat.testBit_and, hb1, Bool.and_true] at hbit
                      simp [cNxt, cBody, a0Init, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hb1, h63, hbit]
                  exact hOpen.trans (hOpsEq.trans (hEndCongr.trans hClose))
                · simp only [hCol, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
              · simp only [hFlip, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
          · simp only [hRet, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      · have hInitF : (sub7 side (w6BdryMask blk) && disj7 (sdiff7 (w6BdryMask blk) side) side &&
            sub7 (w6BdryMask blk) (w6BiUnionMask blk) && sub7 (w6BdryMask blk) (w6BiUnionMask (63 ^^^ blk)) &&
            disj7 (sdiff7 (w6BiUnionMask (63 ^^^ blk)) (w6BdryMask blk)) (w6BiUnionMask blk) &&
            disj7 (sdiff7 (w6BiUnionMask blk) (w6BdryMask blk)) (w6BiUnionMask (63 ^^^ blk))) = false :=
          Bool.eq_false_iff.mpr hInit
        simp only [hInitF, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
    · simp only [hBnd, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep

private lemma w15CheckPureSegs_chain {menu : Nat} :
    ∀ (segs : List WedgePureSeg) (cur target : Nat),
      w15CheckPureSegs menu cur target segs = true →
      GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
        (subExprMixed w6Inc Finset.univ ∅ (Finset.empty_subset _) (fun v => cur.testBit v.val))
        (subExprMixed w6Inc Finset.univ ∅ (Finset.empty_subset _) (fun v => target.testBit v.val))
  | [], cur, target, h => by
    simp only [w15CheckPureSegs, beq_iff_eq] at h
    subst h; exact .refl _
  | seg :: rest, cur, target, h => by
    unfold w15CheckPureSegs at h
    cases hs : w15StepPureSeg menu cur seg with
    | none => simp only [hs] at h; cases h
    | some nxt =>
      simp only [hs] at h
      exact (w15StepPureSeg_sound seg hs).2.2.trans (w15CheckPureSegs_chain rest nxt target h)

/-- **Soundness of the Pure Fixed-Leg 3-Partition Compiler (`w15CheckPureSegs_genInvTNEq`):**
Every passing pure 3-partition certificate compiles literally into
`TCGeneralTNGenInv.GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu)) (fullExpr w6Inc false) (fullExpr w6Inc true)`. -/
theorem w15CheckPureSegs_genInvTNEq {menu : Nat} {segs : List WedgePureSeg}
    (hValid : w15CheckPureSegs menu 0 63 segs = true) :
    GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
      (fullExpr w6Inc false) (fullExpr w6Inc true) := by
  have hChain := w15CheckPureSegs_chain segs 0 63 hValid
  have h0 : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
      (fullExpr w6Inc false)
      (subExprMixed w6Inc Finset.univ ∅ (Finset.empty_subset _) (fun v => (0 : Nat).testBit v.val)) :=
    (subExprMixed_const Finset.univ ∅ (Finset.empty_subset _) false).symm.trans
      (subExprMixed_congr _ _ _ fun _ _ => by simp)
  have h1 : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
      (subExprMixed w6Inc Finset.univ ∅ (Finset.empty_subset _) (fun v => (63 : Nat).testBit v.val))
      (fullExpr w6Inc true) :=
    (subExprMixed_congr _ _ _ fun v _ => by revert v; decide).trans
      (subExprMixed_const Finset.univ ∅ (Finset.empty_subset _) true)
  exact h0.trans (hChain.trans h1)

/-- Direct-flip paths from Round 18 (`w15CheckFlipPath`) also compile literally into `GenInvTNEq`. -/
theorem w15CheckFlipPath_genInvTNEq {menu : Nat} {path : List Nat}
    (hValid : w15CheckFlipPath menu 0 63 path = true) :
    GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 menu))
      (fullExpr w6Inc false) (fullExpr w6Inc true) := by
  have hCanOfHas : ∀ mv : Nat, w15HasMask menu mv = true →
      mv < 64 ∧ sub6 mv 63 = true ∧
      let bmv := w6BiUnionMask mv
      let omv := w6BdryMask mv
      let intmv := sdiff7 bmv omv
      sub7 omv bmv = true ∧ disj7 (w6BiUnionMask (sdiff6 63 mv)) intmv = true ∧ disj7 0 intmv = true := by
    intro mv hHas
    simp only [w15HasMask, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hHas
    rcases hHas with ⟨j, _, _, hj⟩
    rw [← hj]
    have hAll : ∀ i : Fin 15,
        w15ScopeMask i.val < 64 ∧ sub6 (w15ScopeMask i.val) 63 = true ∧
        sub7 (w6BdryMask (w15ScopeMask i.val)) (w6BiUnionMask (w15ScopeMask i.val)) = true ∧
        disj7 (w6BiUnionMask (sdiff6 63 (w15ScopeMask i.val)))
          (sdiff7 (w6BiUnionMask (w15ScopeMask i.val)) (w6BdryMask (w15ScopeMask i.val))) = true ∧
        disj7 0 (sdiff7 (w6BiUnionMask (w15ScopeMask i.val)) (w6BdryMask (w15ScopeMask i.val))) = true := by
      decide
    exact hAll j
  have hToSegs : ∀ (p : List Nat) (cur : Nat), cur < 64 →
      w15CheckFlipPath menu cur 63 p = true →
      w15CheckPureSegs menu cur 63 (p.map WedgePureSeg.directFlip) = true := by
    intro p; induction p with
    | nil => intro cur _ h; simpa [w15CheckFlipPath, w15CheckPureSegs] using h
    | cons mv rest ih =>
      intro cur hcur h
      simp only [w15CheckFlipPath, Bool.and_eq_true] at h
      rcases h with ⟨⟨hHas, hMono⟩, hRest⟩
      rcases hCanOfHas mv hHas with ⟨hmvLt, hSub63, hBdrySub, hDisjOut, hDisj0⟩
      have hHasD : w15HasMaskD menu mv = true := hHas
      have hCan : w6CanFlipIn menu 63 0 cur mv = true := by
        simp [w6CanFlipIn, hmvLt, hHasD, hSub63, hMono, hBdrySub, hDisjOut, hDisj0]
      simp only [List.map_cons, w15CheckPureSegs, w15StepPureSeg, hcur, decide_true, hCan,
        Bool.and_self, ↓reduceIte]
      exact ih (cur ^^^ mv) (Nat.xor_lt_two_pow (n := 6) hcur hmvLt) hRest
  exact w15CheckPureSegs_genInvTNEq (hToSegs path 0 (by omega) hValid)

private lemma w15FlipCerts_valid_r19 :
    w15FlipCerts.all (fun c => w15CheckFlipPath c.1 0 63 c.2) = true := by decide

private def btreeSize19 : BTree Nat → Nat
  | .l _ => 1
  | .n _ tl tr => btreeSize19 tl + btreeSize19 tr

private def btreeOk19 : BTree Nat → Bool
  | .l _ => true
  | .n nL tl tr => (nL == btreeSize19 tl) && btreeOk19 tl && btreeOk19 tr

private lemma btree_get_none_of_ge19 : ∀ (t : BTree Nat) (sz : Nat),
    btreeOk19 t = true → btreeSize19 t = sz → ∀ i, sz ≤ i → t.get i = none := by
  intro t; induction t with
  | l a =>
    intro sz _ hsz i hi
    simp only [btreeSize19] at hsz
    have hne : (i == 0) = false := beq_false_of_ne (by omega)
    simp [BTree.get, hne]
  | n nL tl tr _ ihr =>
    intro sz hok hsz i hi
    simp only [btreeOk19, btreeSize19, Bool.and_eq_true, beq_iff_eq] at hok hsz
    rcases hok with ⟨⟨hnL, _⟩, hokr⟩
    unfold BTree.get
    have hNotLt : ¬ (i < nL) := by omega
    simp only [hNotLt, ↓reduceIte]
    exact ihr (btreeSize19 tr) hokr rfl (i - nL) (by omega)

/-- **All 83 Minimal Positive Orbit Representatives Compile Literally into Pure Fixed-Leg `GenInvTNEq`!** -/
theorem w15PosMaskTree_get_genInvTNEq {ri m : Nat}
    (hGet : w15PosMaskTree.get ri = some m) :
    GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m))
      (fullExpr w6Inc false) (fullExpr w6Inc true) := by
  have hTreeMem :
      (List.finRange 83).all (fun i =>
        match w15PosMaskTree.get i.val with
        | some mm =>
          (w15FlipCerts.any (fun c => c.1 == mm)) ||
          (w15PureInvCerts.any (fun c => c.1 == mm)) ||
          (w15PureChainCerts.any (fun c => c.1 == mm))
        | none => false) = true := by decide
  have hTreeLen : ∀ k : Nat, 83 ≤ k → w15PosMaskTree.get k = none :=
    btree_get_none_of_ge19 w15PosMaskTree 83 (by decide) (by decide)
  have hriLt : ri < 83 := by
    by_contra hge
    have hNone := hTreeLen ri (by omega)
    rw [hGet] at hNone; cases hNone
  have hHit := (List.all_eq_true.mp hTreeMem) ⟨ri, hriLt⟩ (List.mem_finRange _)
  simp only [hGet, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hHit
  rcases hHit with (⟨c, hcMem, rfl⟩ | ⟨c, hcMem, rfl⟩) | ⟨c, hcMem, rfl⟩
  · exact w15CheckFlipPath_genInvTNEq ((List.all_eq_true.mp w15FlipCerts_valid_r19) c hcMem)
  · exact w15CheckPureSegs_genInvTNEq ((List.all_eq_true.mp w15PureInvCerts_valid) c hcMem)
  · exact w15CheckPureSegs_genInvTNEq ((List.all_eq_true.mp w15PureChainCerts_valid) c hcMem)

end WedgePureChecker


/-! ==========================================================================
## Part 3 — Complete Pure Fixed-Leg `GenInvTNEq` Coverage of All `24,770`
##          Entailing Crossing `C₃ ∨ C₄` Menus & ADMG Realization Lift
========================================================================== -/

section WedgeCompleteCoverage

/-- Transport `GenInvTNEq` across `D₂ = ℤ₂ × ℤ₂` symmetry (`x ↔ y`, `u ↔ v`) on `w6Inc`. -/
theorem w15_applySym_genInvTNEq (s : Fin 4) {m : Nat}
    (h : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m))
      (fullExpr w6Inc false) (fullExpr w6Inc true)) :
    GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 (w15ApplySym s.val m)))
      (fullExpr w6Inc false) (fullExpr w6Inc true) := by
  refine genInvTNEq_of_iso (w6SymSite s.val) (w6SymLeg s.val) (fun e => (w6Sym_inc s e).symm) ?_ h
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
  rw [boundaryLegs_iso (w6SymSite s.val) (w6SymLeg s.val) (w6Sym_inc s) A]
  refine Finset.mem_image.mpr ⟨A.map (w6SymSite s.val).toEmbedding, ?_, rfl⟩
  rw [← w15Prem6_applySym s m]
  exact Finset.mem_image.mpr ⟨A, hA, rfl⟩

/-- Monotonicity of pure `GenInvTNEq` on `w6Inc` under bitmask inclusion `(m₁ &&& m₂) = m₁`. -/
theorem w15_mono_genInvTNEq {m₁ m₂ : Nat} (hSub : (m₁ &&& m₂) = m₁)
    (h : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m₁))
      (fullExpr w6Inc false) (fullExpr w6Inc true)) :
    GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m₂))
      (fullExpr w6Inc false) (fullExpr w6Inc true) :=
  GenInvTNEq.mono (Finset.image_subset_image (w15Prem6_mono hSub)) h

/-- Canonical isomorphism transport of pure `GenInvTNEq` from `w6Inc` to `figure8Inc 3 4`. -/
theorem w15_toFig8_genInvTNEq {m : Nat}
    (h : GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m))
      (fullExpr w6Inc false) (fullExpr w6Inc true)) :
    GenInvTNEq (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m))
      (fullExpr (figure8Inc 3 4) false) (fullExpr (figure8Inc 3 4) true) := by
  refine genInvTNEq_of_iso w6ToFig8Site w6ToFig8Leg (fun e => (w6ToFig8_inc e).symm) ?_ h
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
  rw [boundaryLegs_iso w6ToFig8Site w6ToFig8Leg w6ToFig8_inc A]
  exact Finset.mem_image.mpr ⟨A.map w6ToFig8Site.toEmbedding,
    Finset.mem_image.mpr ⟨A, hA, rfl⟩, rfl⟩

/-- Canonical isomorphism transport of pure `GenInvTNEq` back from `figure8Inc 3 4` to `w6Inc`. -/
theorem w15_ofFig8_genInvTNEq {m : Nat}
    (h : GenInvTNEq (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m))
      (fullExpr (figure8Inc 3 4) false) (fullExpr (figure8Inc 3 4) true)) :
    GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m))
      (fullExpr w6Inc false) (fullExpr w6Inc true) := by
  have hIncInv : ∀ e : Fig8Site 3 4,
      w6Inc (w6ToFig8Site.symm e) = (figure8Inc 3 4 e).map w6ToFig8Leg.symm.toEmbedding := by
    intro e
    have h1 := w6ToFig8_inc (w6ToFig8Site.symm e)
    rw [w6ToFig8Site.apply_symm_apply] at h1
    rw [← h1]; ext l; simp
  refine genInvTNEq_of_iso w6ToFig8Site.symm w6ToFig8Leg.symm hIncInv ?_ h
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨B, hB, rfl⟩
  rw [boundaryLegs_iso w6ToFig8Site.symm w6ToFig8Leg.symm (fun e => (hIncInv e).symm) B]
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  have hMap : (A.map w6ToFig8Site.toEmbedding).map w6ToFig8Site.symm.toEmbedding = A := by
    ext v; simp
  rw [hMap]
  exact Finset.mem_image.mpr ⟨A, hA, rfl⟩

/-- Predicate: crossing menu `m` compiles literally into pure fixed-leg `GenInvTNEq` on `w6Inc`. -/
def W15PureGenInv (m : Nat) : Prop :=
  GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m))
    (fullExpr w6Inc false) (fullExpr w6Inc true)

private lemma w15Cube_card_pow2_r19 (lo free : Nat)
    (hDisj : (lo &&& free) = 0) (hLo : lo < 32768) :
    (w15Cube lo free).card = 1 <<< popcount15 free := by
  let F : Finset (Fin 15) := Finset.univ.filter (fun j : Fin 15 => free.testBit j.val)
  have hPop : popcount15 free = F.card := by
    unfold popcount15 F
    have hF : ∀ (xs : List (Fin 15)) (acc : Nat),
        xs.foldl (fun a j => a + if free.testBit j.val then 1 else 0) acc =
        acc + (xs.filter (fun j => free.testBit j.val)).length := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons j js ih =>
        intro acc; simp only [List.foldl_cons, List.filter_cons]
        by_cases hj : free.testBit j.val = true
        · simp [hj, ih]; omega
        · simp [hj, ih]
    rw [hF, zero_add]
    have hCard : (Finset.univ.filter (fun j : Fin 15 => free.testBit j.val)).card =
        ((List.finRange 15).filter (fun j => free.testBit j.val)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 15).filter _)]
      congr 1; ext j; simp
    exact hCard.symm
  rw [hPop, Nat.shiftLeft_eq, one_mul, ← Finset.card_powerset]
  refine Finset.card_bij (fun (m : Fin 32768) _ => Finset.univ.filter (fun j : Fin 15 => m.val.testBit j.val && free.testBit j.val))
    ?_ ?_ ?_
  · intro m _
    rw [Finset.mem_powerset]
    intro j hj
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj ⊢
    exact hj.2
  · intro m₁ hm₁ m₂ hm₂ hEq
    apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 15
    · let j : Fin 15 := ⟨k, hk⟩
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
      by_cases hf : free.testBit j.val = true
      · have hMemIff := Finset.ext_iff.mp hEq j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hf, and_true] at hMemIff
        cases ha : m₁.val.testBit j.val <;> cases hb : m₂.val.testBit j.val <;> simp [ha, hb] at hMemIff ⊢
      · have hff : free.testBit j.val = false := Bool.eq_false_iff.mpr hf
        by_cases hl : lo.testBit j.val = true
        · have hb1 := congrArg (fun n => n.testBit j.val) h1.1
          have hb2 := congrArg (fun n => n.testBit j.val) h2.1
          rw [Nat.testBit_and, hl, Bool.and_true] at hb1 hb2
          exact hb1.trans hb2.symm
        · have hlf : lo.testBit j.val = false := Bool.eq_false_iff.mpr hl
          have hb1 := congrArg (fun n => n.testBit j.val) h1.2
          have hb2 := congrArg (fun n => n.testBit j.val) h2.2
          rw [Nat.testBit_and, Nat.testBit_or, hlf, hff, Bool.or_false, Bool.and_false] at hb1 hb2
          exact hb1.symm.trans hb2
    · have h1 : m₁.val.testBit k = false :=
        testBit_eq_false_of_lt_pow (n := 15) m₁.2 (by omega)
      have h2 : m₂.val.testBit k = false :=
        testBit_eq_false_of_lt_pow (n := 15) m₂.2 (by omega)
      rw [h1, h2]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    let sNat : Nat := (List.finRange 15).foldl
      (fun acc j => if j ∈ S then acc ||| (1 <<< j.val) else acc) 0
    let mNat : Nat := lo ||| sNat
    have hsLt : sNat < 32768 := by
      have hF : ∀ (xs : List (Fin 15)) (acc : Nat), acc < 32768 →
          xs.foldl (fun a j => if j ∈ S then a ||| (1 <<< j.val) else a) acc < 32768 := by
        intro xs; induction xs with
        | nil => intro acc h; exact h
        | cons j js ih =>
          intro acc h; simp only [List.foldl_cons]; apply ih
          split_ifs
          · exact Nat.or_lt_two_pow (n := 15) h (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) j.2)
          · exact h
      exact hF _ 0 (by omega)
    have hmLt : mNat < 32768 := Nat.or_lt_two_pow (n := 15) hLo hsLt
    have hsBit : ∀ j : Fin 15, sNat.testBit j.val = decide (j ∈ S) := by
      intro j
      have hFold : ∀ (xs : List (Fin 15)) (acc : Nat),
          (xs.foldl (fun a i => if i ∈ S then a ||| (1 <<< i.val) else a) acc).testBit j.val = true ↔
          acc.testBit j.val = true ∨ (j ∈ xs ∧ j ∈ S) := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons i is ih =>
          intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
            have hSh : (1 <<< i.val).testBit j.val = true ↔ j = i := by
              rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, Fin.ext_iff]
            rw [hSh]; constructor
            · rintro ((h1 | rfl) | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inl rfl, hi⟩; exact Or.inr ⟨Or.inr hk, h2⟩
            · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr rfl); exact Or.inr ⟨hk, h2⟩
          · simp only [hi, ↓reduceIte]; constructor
            · rintro (h1 | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inr hk, h2⟩
            · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl h1; exact absurd h2 hi; exact Or.inr ⟨hk, h2⟩
      have hIff := hFold (List.finRange 15) 0
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and] at hIff
      unfold sNat
      by_cases hj : j ∈ S
      · simp [hj, hIff.mpr hj]
      · simp [hj, Bool.eq_false_iff.mpr fun h => hj (hIff.mp h)]
    refine ⟨⟨mNat, hmLt⟩, ?_, ?_⟩
    · simp only [w15Cube, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      constructor
      · apply Nat.eq_of_testBit_eq; intro k
        simp only [mNat, Nat.testBit_and, Nat.testBit_or]
        cases lo.testBit k <;> simp
      · apply Nat.eq_of_testBit_eq; intro k
        simp only [mNat, Nat.testBit_and, Nat.testBit_or]
        by_cases hk : k < 15
        · let j : Fin 15 := ⟨k, hk⟩
          change ((lo.testBit j.val || sNat.testBit j.val) && (lo.testBit j.val || free.testBit j.val)) =
            (lo.testBit j.val || sNat.testBit j.val)
          rw [hsBit j]
          by_cases hjS : j ∈ S
          · have hf : free.testBit j.val = true := (Finset.mem_filter.mp (hS hjS)).2
            simp [hjS, hf]
          · simp [hjS]; cases lo.testBit j.val <;> simp
        · have h1 : lo.testBit k = false :=
            testBit_eq_false_of_lt_pow (n := 15) hLo (by omega)
          have h2 : sNat.testBit k = false :=
            testBit_eq_false_of_lt_pow (n := 15) hsLt (by omega)
          simp [h1, h2]
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, mNat,
        Nat.testBit_or, hsBit j]
      by_cases hjS : j ∈ S
      · have hf : free.testBit j.val = true := (Finset.mem_filter.mp (hS hjS)).2
        simp [hjS, hf]
      · simp only [hjS, decide_false, Bool.or_false, iff_false, not_and]
        intro hl hf
        have h0 := congrArg (fun n => n.testBit j.val) hDisj
        rw [Nat.testBit_and, hl, hf, Nat.zero_testBit] at h0; cases h0

private lemma w15Cube_split_r19 (lo free c : Nat) (hc : c < 15) (hFree : free.testBit c = true)
    (hDisj : (lo &&& free) = 0) :
    let b := 1 <<< c
    Disjoint (w15Cube lo (free ^^^ b)) (w15Cube (lo ||| b) (free ^^^ b)) ∧
    w15Cube lo (free ^^^ b) ∪ w15Cube (lo ||| b) (free ^^^ b) = w15Cube lo free := by
  intro b
  have hbBit : ∀ k, b.testBit k = decide (k = c) := by
    intro k; dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h : k = c <;> simp [h, Ne.symm]
  have hLoC : lo.testBit c = false := by
    have h0 := congrArg (fun n => n.testBit c) hDisj
    rw [Nat.testBit_and, hFree, Bool.and_true, Nat.zero_testBit] at h0
    exact h0
  constructor
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    have hc1 := congrArg (fun n => n.testBit c) h1.2
    have hc2 := congrArg (fun n => n.testBit c) h2.1
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hLoC, hFree, hbBit,
      decide_true, Bool.xor_self, Bool.or_false, Bool.and_false, Bool.false_or, Bool.and_true] at hc1 hc2
    rw [hc2] at hc1; cases hc1
  · ext m
    simp only [Finset.mem_union, w15Cube, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨h1, ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h2
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hbBit] at hk ⊢
        by_cases hkc : k = c
        · subst hkc; simp [hLoC, hFree]
        · simp [hkc] at hk ⊢; exact hk
      · constructor
        · apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit k) h1
          simp only [Nat.testBit_and, Nat.testBit_or, hbBit] at hk ⊢
          by_cases hkc : k = c
          · subst hkc; simp [hLoC]
          · simp [hkc] at hk ⊢; exact hk
        · apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit k) h2
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hbBit] at hk ⊢
          by_cases hkc : k = c
          · subst hkc; simp [hLoC, hFree] at hk ⊢
          · simp [hkc] at hk ⊢; exact hk
    · rintro ⟨h1, h2⟩
      by_cases hmc : m.val.testBit c = true
      · right
        constructor
        · apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit k) h1
          simp only [Nat.testBit_and, Nat.testBit_or, hbBit] at hk ⊢
          by_cases hkc : k = c
          · subst hkc; simp [hmc]
          · simp [hkc] at hk ⊢; exact hk
        · apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit k) h2
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hbBit] at hk ⊢
          by_cases hkc : k = c
          · subst hkc; simp [hmc]
          · simp [hkc] at hk ⊢; exact hk
      · have hmcf : m.val.testBit c = false := Bool.eq_false_iff.mpr hmc
        left
        refine ⟨h1, ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h2
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hbBit] at hk ⊢
        by_cases hkc : k = c
        · subst hkc; simp [hmcf, hLoC, hFree]
        · simp [hkc] at hk ⊢; exact hk

/-- Pure `GenInvTNEq` soundness of Round 18's cube-splitting stream verifier `w15CheckStream`:
extracts a `Finset` of `cP` menus in `w15Cube lo free` that ALL compile literally into `GenInvTNEq`. -/
private theorem w15CheckStream_pureGenInv_sound :
    ∀ (fuel lo free : Nat) (st rest : List Nat) (cP cS cW : Nat),
      (lo &&& free) = 0 → lo < 32768 → free < 32768 →
      w15CheckStream fuel lo free st = some (rest, cP, cS, cW) →
      ∃ S_G : Finset (Fin 32768),
        S_G ⊆ w15Cube lo free ∧ (∀ m ∈ S_G, W15PureGenInv m.val) ∧ S_G.card = cP := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro lo free st rest cP cS cW hDisj hLo hFree hCheck
    cases st with
    | nil => cases hCheck
    | cons c cs =>
      unfold w15CheckStream at hCheck
      by_cases hc15 : c < 15
      · simp only [hc15, ↓reduceIte] at hCheck
        by_cases hfb : free.testBit c = true
        · simp only [hfb, ↓reduceIte] at hCheck
          let b := 1 <<< c
          cases h1 : w15CheckStream fuel lo (free ^^^ (1 <<< c)) cs with
          | none => simp only [h1] at hCheck; cases hCheck
          | some r1 =>
            rcases r1 with ⟨cs1, p1, s1, w1⟩
            simp only [h1] at hCheck
            cases h2 : w15CheckStream fuel (lo ||| (1 <<< c)) (free ^^^ (1 <<< c)) cs1 with
            | none => simp only [h2] at hCheck; cases hCheck
            | some r2 =>
              rcases r2 with ⟨cs2, p2, s2, w2⟩
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at hCheck
              rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
              have hbLt : b < 32768 := by
                dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul]
                exact Nat.pow_lt_pow_right (by omega) hc15
              have hFree'Lt : (free ^^^ b) < 32768 := Nat.xor_lt_two_pow (n := 15) hFree hbLt
              have hLo'Lt : (lo ||| b) < 32768 := Nat.or_lt_two_pow (n := 15) hLo hbLt
              have hDisj1 : (lo &&& (free ^^^ b)) = 0 := by
                apply Nat.eq_of_testBit_eq; intro k
                have h0 := congrArg (fun n => n.testBit k) hDisj
                simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at h0 ⊢
                by_cases hkc : k = c
                · subst hkc
                  have hb1 : b.testBit k = true := by
                    dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
                  simp [hfb, hb1]
                · have hb0 : b.testBit k = false := by
                    dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [Ne.symm hkc]
                  rw [hb0, Bool.xor_false]; exact h0
              have hDisj2 : ((lo ||| b) &&& (free ^^^ b)) = 0 := by
                apply Nat.eq_of_testBit_eq; intro k
                have h0 := congrArg (fun n => n.testBit k) hDisj
                simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit] at h0 ⊢
                have hbB : b.testBit k = decide (k = c) := by
                  dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
                  by_cases h : k = c <;> simp [h, Ne.symm]
                rw [hbB]
                by_cases hkc : k = c
                · subst hkc; simp [hfb]
                · simp only [hkc, decide_false, Bool.or_false, Bool.xor_false]; exact h0
              rcases ih lo (free ^^^ b) cs cs1 p1 s1 w1 hDisj1 hLo hFree'Lt h1 with ⟨G1, hSub1, hP1, hC1⟩
              rcases ih (lo ||| b) (free ^^^ b) cs1 cs2 p2 s2 w2 hDisj2 hLo'Lt hFree'Lt h2 with ⟨G2, hSub2, hP2, hC2⟩
              rcases w15Cube_split_r19 lo free c hc15 hfb hDisj with ⟨hDisjC, hUnionC⟩
              refine ⟨G1 ∪ G2, ?_, ?_, ?_⟩
              · rw [← hUnionC]; exact Finset.union_subset_union hSub1 hSub2
              · intro m hm; rcases Finset.mem_union.mp hm with h | h; exact hP1 m h; exact hP2 m h
              · rw [Finset.card_union_of_disjoint (hDisjC.mono hSub1 hSub2), hC1, hC2]
        · simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hCheck; cases hCheck
      · simp only [hc15, ↓reduceIte] at hCheck
        by_cases hc512 : c < 512
        · simp only [hc512, ↓reduceIte] at hCheck
          cases hGet : w15PosMaskTree.get ((c - 16) / 4) with
          | none => simp only [hGet] at hCheck; cases hCheck
          | some rm =>
            simp only [hGet] at hCheck
            let si : Fin 4 := ⟨(c - 16) % 4, Nat.mod_lt _ (by omega)⟩
            let mm := w15ApplySym si.val rm
            change (if ((lo &&& mm) == mm) = true then some (cs, 1 <<< popcount15 free, 0, 0) else none) =
              some (rest, cP, cS, cW) at hCheck
            by_cases hSub : ((lo &&& mm) == mm) = true
            · simp only [hSub, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCheck
              rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
              have hSubEq : (lo &&& mm) = mm := beq_iff_eq.mp hSub
              refine ⟨w15Cube lo free, Finset.Subset.refl _, ?_, w15Cube_card_pow2_r19 lo free hDisj hLo⟩
              intro m hm
              have hM1 : (m.val &&& lo) = lo :=
                beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hm).2).1
              have hMM : (mm &&& m.val) = mm := by
                calc (mm &&& m.val) = ((lo &&& mm) &&& m.val) := by rw [hSubEq]
                  _ = (mm &&& (m.val &&& lo)) := by rw [Nat.and_comm lo mm, Nat.and_assoc, Nat.and_comm lo m.val]
                  _ = (mm &&& lo) := by rw [hM1]
                  _ = (lo &&& mm) := Nat.and_comm _ _
                  _ = mm := hSubEq
              exact w15_mono_genInvTNEq hMM (w15_applySym_genInvTNEq si (w15PosMaskTree_get_genInvTNEq hGet))
            · simp only [hSub] at hCheck; cases hCheck
        · simp only [hc512, ↓reduceIte] at hCheck
          by_cases hc1024 : c < 1024
          · simp only [hc1024, ↓reduceIte] at hCheck
            cases hGet : w15ScalarMaskTree.get ((c - 512) / 4) with
            | none => simp only [hGet] at hCheck; cases hCheck
            | some rm =>
              simp only [hGet] at hCheck
              split_ifs at hCheck
              simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
              rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨∅, Finset.empty_subset _, by simp, rfl⟩
          · simp only [hc1024, ↓reduceIte] at hCheck
            split_ifs at hCheck
            simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
            rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨∅, Finset.empty_subset _, by simp, rfl⟩

private lemma w15Chunk0_ok19 : w15CheckStream 1000 (0 <<< 12) 4095 w15CoverChunk0 = some ([], 1685, 2411, 0) := by decide
private lemma w15Chunk1_ok19 : w15CheckStream 1000 (1 <<< 12) 4095 w15CoverChunk1 = some ([], 2677, 1419, 0) := by decide
private lemma w15Chunk2_ok19 : w15CheckStream 1000 (2 <<< 12) 4095 w15CoverChunk2 = some ([], 2677, 1419, 0) := by decide
private lemma w15Chunk3_ok19 : w15CheckStream 1000 (3 <<< 12) 4095 w15CoverChunk3 = some ([], 2883, 1213, 0) := by decide
private lemma w15Chunk4_ok19 : w15CheckStream 1000 (4 <<< 12) 4095 w15CoverChunk4 = some ([], 3313, 775, 8) := by decide
private lemma w15Chunk5_ok19 : w15CheckStream 1000 (5 <<< 12) 4095 w15CoverChunk5 = some ([], 3780, 314, 2) := by decide
private lemma w15Chunk6_ok19 : w15CheckStream 1000 (6 <<< 12) 4095 w15CoverChunk6 = some ([], 3780, 314, 2) := by decide
private lemma w15Chunk7_ok19 : w15CheckStream 1000 (7 <<< 12) 4095 w15CoverChunk7 = some ([], 3975, 121, 0) := by decide

private lemma w15_pureGenInv_24770 :
    ∃ S_G : Finset (Fin 32768),
      (∀ m ∈ S_G, W15PureGenInv m.val) ∧ S_G.card = 24770 := by
  have hTopMem : ∀ (m : Fin 32768) (t : Fin 8),
      m ∈ w15Cube (t.val <<< 12) 4095 → m.val >>> 12 = t.val := by
    intro m t hm
    have h12 := (Finset.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h12
    rcases h12 with ⟨h1, h2⟩
    apply Nat.eq_of_testBit_eq; intro k
    have hk1 := congrArg (fun n => n.testBit (12 + k)) h1
    have hk2 := congrArg (fun n => n.testBit (12 + k)) h2
    have h4095 : (4095 : Nat).testBit (12 + k) = false :=
      testBit_eq_false_of_lt_pow (n := 12) (by decide) (by omega)
    have hSh : (t.val <<< 12).testBit (12 + k) = t.val.testBit k := by
      rw [Nat.testBit_shiftLeft]; simp [show 12 ≤ 12 + k by omega]
    simp only [Nat.testBit_and, Nat.testBit_or, h4095, hSh, Bool.or_false] at hk1 hk2
    rw [Nat.testBit_shiftRight]
    cases hmB : m.val.testBit (12 + k) <;> cases htB : t.val.testBit k <;> simp [hmB, htB] at hk1 hk2 ⊢
  have hChunk : ∀ t : Fin 8,
      ∃ (p : Nat) (SG : Finset (Fin 32768)),
        p = (match t with | 0 => 1685 | 1 => 2677 | 2 => 2677 | 3 => 2883 | 4 => 3313 | 5 => 3780 | 6 => 3780 | 7 => 3975) ∧
        SG ⊆ w15Cube (t.val <<< 12) 4095 ∧ (∀ m ∈ SG, W15PureGenInv m.val) ∧ SG.card = p := by
    intro t
    fin_cases t
    · rcases w15CheckStream_pureGenInv_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk0_ok19 with ⟨G, h⟩; exact ⟨_, G, rfl, h⟩
    · rcases w15CheckStream_pureGenInv_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk1_ok19 with ⟨G, h⟩; exact ⟨_, G, rfl, h⟩
    · rcases w15CheckStream_pureGenInv_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk2_ok19 with ⟨G, h⟩; exact ⟨_, G, rfl, h⟩
    · rcases w15CheckStream_pureGenInv_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk3_ok19 with ⟨G, h⟩; exact ⟨_, G, rfl, h⟩
    · rcases w15CheckStream_pureGenInv_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk4_ok19 with ⟨G, h⟩; exact ⟨_, G, rfl, h⟩
    · rcases w15CheckStream_pureGenInv_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk5_ok19 with ⟨G, h⟩; exact ⟨_, G, rfl, h⟩
    · rcases w15CheckStream_pureGenInv_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk6_ok19 with ⟨G, h⟩; exact ⟨_, G, rfl, h⟩
    · rcases w15CheckStream_pureGenInv_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk7_ok19 with ⟨G, h⟩; exact ⟨_, G, rfl, h⟩
  choose p SG hpEq hSub hPos hCard using hChunk
  have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8)) SG := by
    intro t₁ _ t₂ _ hne
    change Disjoint (SG t₁) (SG t₂)
    rw [Finset.disjoint_left]; intro m h1 h2
    exact hne (Fin.ext ((hTopMem m t₁ (hSub t₁ h1)).symm.trans (hTopMem m t₂ (hSub t₂ h2))))
  refine ⟨Finset.univ.biUnion SG, ?_, ?_⟩
  · intro m hm; rcases Finset.mem_biUnion.mp hm with ⟨t, _, ht⟩; exact hPos t m ht
  · rw [Finset.card_biUnion (fun a _ b _ h => hDisj (Finset.mem_univ a) (Finset.mem_univ b) h)]
    simp_rw [hCard, hpEq]; decide

/-- **HEADLINE THEOREM 1 (`wedge15_pureGenInv_census_counts`):**
100% pure fixed-leg `TCGeneralTNGenInv.GenInvTNEq` compilation of ALL `24,770 / 24,770` entailing
crossing `C₃ ∨ C₄` menus (exact match with Round 18's `32,768`-menu census partition
`24,770 + 7,986 + 12 = 32,768`), compiling literally into `GenInvTNEq` on BOTH `w6Inc` (the 7
original edge labels `Fin 7`) and `figure8Inc 3 4` with ZERO `ofEq`, ZERO fresh leg names, and
ZERO `native_decide`. -/
theorem wedge15_pureGenInv_census_counts :
    ∃ (S_PureGenInv S_Width1 S_Width2 : Finset (Fin 32768)),
      S_PureGenInv ∪ S_Width1 ∪ S_Width2 = Finset.univ ∧
      Disjoint S_PureGenInv S_Width1 ∧ Disjoint S_PureGenInv S_Width2 ∧ Disjoint S_Width1 S_Width2 ∧
      (∀ m ∈ S_PureGenInv,
        GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m.val))
          (fullExpr w6Inc false) (fullExpr w6Inc true) ∧
        GenInvTNEq (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val))
          (fullExpr (figure8Inc 3 4) false) (fullExpr (figure8Inc 3 4) true)) ∧
      (∀ m ∈ S_Width1, TwinLE ℚ (figure8Inc 3 4) (wedge15Prem m.val) 1 ∧
        TwinLE ℝ (figure8Inc 3 4) (wedge15Prem m.val) 1 ∧
        TwinLE ℂ (figure8Inc 3 4) (wedge15Prem m.val) 1) ∧
      (∀ m ∈ S_Width2,
        (∀ (K : Type) [Field K], ¬ TwinLE K (figure8Inc 3 4) (wedge15Prem m.val) 1) ∧
        TwinLE ℚ (figure8Inc 3 4) (wedge15Prem m.val) 2 ∧
        TwinLE ℝ (figure8Inc 3 4) (wedge15Prem m.val) 2 ∧
        TwinLE ℂ (figure8Inc 3 4) (wedge15Prem m.val) 2) ∧
      S_PureGenInv.card = 24770 ∧ S_Width1.card = 7986 ∧ S_Width2.card = 12 := by
  rcases wedge15_census_counts with ⟨S_Entail, S_W1, S_W2, hU, hEW1, hEW2, hW12, _, hW1, hW2, cE, cW1, cW2⟩
  rcases w15_pureGenInv_24770 with ⟨S_G, hSG, cG⟩
  have hSub : S_G ⊆ S_Entail := by
    intro m hm
    have hEntQ : HyperTNEntailsK ℚ (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) :=
      genInvTNEq_to_hyperTNEntailsK (w15_toFig8_genInvTNEq (hSG m hm)) ℚ
    have hmU : m ∈ S_Entail ∪ S_W1 ∪ S_W2 := hU.symm ▸ Finset.mem_univ m
    rcases Finset.mem_union.mp hmU with h12 | h2
    · rcases Finset.mem_union.mp h12 with hE | h1
      · exact hE
      · exact absurd hEntQ (hW1 m h1).1.not_hyperTNEntailsK
    · exact absurd hEntQ (hW2 m h2).2.1.not_hyperTNEntailsK
  have hEq : S_G = S_Entail := Finset.eq_of_subset_of_card_le hSub (by omega)
  subst hEq
  exact ⟨S_G, S_W1, S_W2, hU, hEW1, hEW2, hW12,
    fun m hm => ⟨hSG m hm, w15_toFig8_genInvTNEq (hSG m hm)⟩,
    hW1, hW2, cG, cW1, cW2⟩

/-- **HEADLINE THEOREM 2 (`wedge15_entails_iff_genInvTNEq_real`):**
100% pure fixed-leg syntactic completeness over `ℝ` across all `32,768` crossing `C₃ ∨ C₄` menus! -/
theorem wedge15_entails_iff_genInvTNEq_real (m : Fin 32768) :
    HyperTNEntailsK ℝ (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) ↔
      GenInvTNEq (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val))
        (fullExpr (figure8Inc 3 4) false) (fullExpr (figure8Inc 3 4) true) := by
  constructor
  · intro hEnt
    rcases wedge15_pureGenInv_census_counts with ⟨SP, SW1, SW2, hU, _, _, _, hP, hW1, hW2, _, _, _⟩
    have hm : m ∈ SP ∪ SW1 ∪ SW2 := hU.symm ▸ Finset.mem_univ m
    rcases Finset.mem_union.mp hm with h12 | h2
    · rcases Finset.mem_union.mp h12 with hInP | hIn1
      · exact (hP m hInP).2
      · exact absurd hEnt (hW1 m hIn1).2.1.not_hyperTNEntailsK
    · exact absurd hEnt (hW2 m h2).2.2.1.not_hyperTNEntailsK
  · intro hDer
    exact genInvTNEq_to_hyperTNEntailsK hDer ℝ

/-- **HEADLINE THEOREM 3 (`wedge15_entails_iff_genInvTNEq`):**
100% pure fixed-leg syntactic completeness for `TCGeneralTNGenInv.HyperTNEntails` across all
`32,768` crossing `C₃ ∨ C₄` menus! -/
theorem wedge15_entails_iff_genInvTNEq (m : Fin 32768) :
    HyperTNEntails (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) ↔
      GenInvTNEq (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val))
        (fullExpr (figure8Inc 3 4) false) (fullExpr (figure8Inc 3 4) true) := by
  rw [← hyperTNEntailsK_real_iff]
  exact wedge15_entails_iff_genInvTNEq_real m

/-- **HEADLINE THEOREM 4 (`wedge15_entails_iff_genInvTNEq_complex`):**
100% pure fixed-leg syntactic completeness over `ℂ` across all `32,768` crossing `C₃ ∨ C₄` menus! -/
theorem wedge15_entails_iff_genInvTNEq_complex (m : Fin 32768) :
    HyperTNEntailsK ℂ (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) ↔
      GenInvTNEq (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val))
        (fullExpr (figure8Inc 3 4) false) (fullExpr (figure8Inc 3 4) true) := by
  constructor
  · intro hEnt
    rcases wedge15_pureGenInv_census_counts with ⟨SP, SW1, SW2, hU, _, _, _, hP, hW1, hW2, _, _, _⟩
    have hm : m ∈ SP ∪ SW1 ∪ SW2 := hU.symm ▸ Finset.mem_univ m
    rcases Finset.mem_union.mp hm with h12 | h2
    · rcases Finset.mem_union.mp h12 with hInP | hIn1
      · exact (hP m hInP).2
      · exact absurd hEnt (hW1 m hIn1).2.2.not_hyperTNEntailsK
    · exact absurd hEnt (hW2 m h2).2.2.2.not_hyperTNEntailsK
  · intro hDer
    exact genInvTNEq_to_hyperTNEntailsK hDer ℂ

/-- **HEADLINE THEOREM 5 (`wedge15_w6_entails_iff_genInvTNEq`):**
Direct 100% pure fixed-leg syntactic completeness on the 7-edge encoding `w6Inc`! -/
theorem wedge15_w6_entails_iff_genInvTNEq (m : Fin 32768) :
    HyperTNEntails w6Inc (exactPremSet w6Inc (w15Prem6 m.val)) ↔
      GenInvTNEq w6Inc (exactPremSet w6Inc (w15Prem6 m.val))
        (fullExpr w6Inc false) (fullExpr w6Inc true) := by
  constructor
  · intro hEnt
    have hEntR : HyperTNEntailsK ℝ w6Inc (exactPremSet w6Inc (w15Prem6 m.val)) :=
      hyperTNEntailsK_real_iff.mpr hEnt
    have hFigR : HyperTNEntailsK ℝ (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) :=
      hyperTNEntailsK_iso w6ToFig8Site w6ToFig8Leg w6ToFig8_inc hEntR
    exact w15_ofFig8_genInvTNEq ((wedge15_entails_iff_genInvTNEq_real m).mp hFigR)
  · intro hDer
    exact hyperTNEntailsK_real_iff.mp (genInvTNEq_to_hyperTNEntailsK hDer ℝ)

/-- **HEADLINE THEOREM 6 (`wedge15_entails_allChar`):**
Every entailing crossing `C₃ ∨ C₄` menu entails over EVERY field `K` (arbitrary characteristic)
purely via `GenInvTNEq.soundK`. -/
theorem wedge15_entails_allChar (K : Type) [Field K] (m : Fin 32768)
    (hEnt : HyperTNEntails (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val))) :
    HyperTNEntailsK K (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) :=
  genInvTNEq_to_hyperTNEntailsK ((wedge15_entails_iff_genInvTNEq m).mp hEnt) K

set_option synthInstance.maxSize 1024 in
/-- **HEADLINE THEOREM 7 (`owned_eqOnly_of_wedge15_entails`):**
Owned-district ADMG realization lift (`EqGeneralTNGenInvIdentifies`) for ALL `24,770` entailing
crossing `C₃ ∨ C₄` menus via Module `#140`'s `owned_eqOnly_of_genInvTNEq`! -/
theorem owned_eqOnly_of_wedge15_entails (m : Fin 32768)
    (owner : Fig8Leg 3 4 → Fig8Site 3 4) (hOwn : ∀ l, l ∈ figure8Inc 3 4 (owner l))
    (hWF : IsWellFormedInternalPrem (figure8Inc 3 4)
      (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)))
    (hEnt : HyperTNEntails (figure8Inc 3 4)
      (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val))) :
    EqGeneralTNGenInvIdentifies (ownedIncidenceADMG (figure8Inc 3 4) owner)
      ((exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)).image (ownedInput owner))
      (ownedTarget (Fig8Site 3 4) (Fig8Leg 3 4)) ∅ :=
  owned_eqOnly_of_genInvTNEq (figure8Inc 3 4) owner hOwn
    (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) hWF
    ((wedge15_entails_iff_genInvTNEq m).mp hEnt)

end WedgeCompleteCoverage

end WedgePureGenInvCompiler
end R19
end Causality
