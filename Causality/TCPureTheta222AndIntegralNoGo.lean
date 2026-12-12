import Causality.TCAllCyclesPureSyntaxAndGuardRealization
import Causality.TCSeparateTheta222AndMixedWedge
import Causality.TCSharpDimJumpAndFieldSqrtNegOne
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Module #142: Pure Fixed-Leg `GenInvTNEq` Compilation for All 512,530 Separate-Hub `Θ(2,2,2)` Families, Ordered Joint-Cut `C_m ∨ C_n` Compilation & Singular `C₄ ∨ C₅` Witness, Multi-Long-Arm Prefix-Anchored Pure Compiler, and Integral Premise-Ideal / Affine `p`-Group Obstructions (`TCPureTheta222AndIntegralNoGo`)

Formalizes Round 16a (`16a.md`, `16a-prefix-syntax.md`, `16a-integral.md`, `16a-affine-fibers.md`,
`16a_theta_verify.py`, `16a_theta_arrays.py`, `16a_grid_verify.py`, `verify_face_charges.py`,
`verify_incidence.py`) with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
and ZERO `Mathlib.Analysis` imports:

## Part A — Rectangular Interpolation & Fixed-Leg Pure `GenInvTNEq` Compilation for All 512,530 Separate-Hub `Θ(2,2,2)` Families (`16a.md` §§1–3)
- General `m`-arm length-two theta rectangular interpolation compiler: `axisDecor_leftPull`,
  `axisDecor_rightPull`, `middleProjector_of_commonSource`, `tallEdge_oneSinkSwap`,
  **`theta_oneSource_genInvTNEq_of_tallPath`**, and transposed **`theta_oneSink_genInvTNEq_of_tallPath`**.
- Adjacent source masks (**`adjacentSource_conditionalAxisSwitch`**,
  `theta_adjacentSource_genInvTNEq_of_projTallPath`) and observed midpoint singleton lifting
  (**`observedAxis_lift_endpointSwap`**).
- Complete finite classification across ALL `2¹⁹ = 524,288` separate-hub `Θ(2,2,2)` families
  (including the two residual 12-family orbits `26,760` and `34,440`):
  **`theta3_residual_26760_genInvTNEq`**, **`theta3_residual_34440_genInvTNEq`**,
  **`theta3_separate_entails_iff_genInvTNEq`**, **`theta3_separate_entails_allChar`**,
  **`theta3_separate_pureCount_512530`**, **`eqOnly_of_guardSepTheta222`**, and
  **`owned_eqOnly_of_sepTheta222`**.

## Part B — Ordered Joint Cuts on `C_m ∨ C_n` & Singular Non-Switch `C₄ ∨ C₅` Witness (`16a.md` §§4–5)
- Disjoint pair-leg substitution (`StrictJointCuts`, `pairLegSubstitution_preserves_disjoint`,
  `arcPhysicalRegroup`, `PhysicalArcDerivable`, `physicalArcDerivable_of_switchPath`) lifting
  Module `#140`'s unit-winding cycle compiler to **`wedge_jointCuts_genInvTNEq`**.
- Concrete 5-premise singular `C₄ ∨ C₅` non-switch witness: **`c4c5_orderedCut_genInvTNEq`**,
  **`c4c5_orderedCut_not_switch_reachable`** (orbit of size `9`, omitting `255`), and
  **`c4c5_singular_witness_168`** (binary-wire singular witness with exact targets `168 = 168`).

## Part C — General Multi-Long-Arm Source-Anchored Prefix Pure `GenInvTNEq` Compiler (`16a-prefix-syntax.md`)
- Arbitrary arm count and arbitrary arm lengths `multiLongThetaInc len`, source-anchored family
  `PrefixAnchoredTheta len`, one-arm history equivalence `ArmHistRel`, terminal word graph
  `TerminalWordAdj`, rectangular arm compiler (`historyArm_openRect`,
  `sourceMinPrefix_swap_decorated`, `oneAxisPrefixSwap_decorated`, `properSuffix_pull_right`,
  `fullSuffixBatch_exactSinkSwap`), and headline **`prefixAnchored_genInvTNEq_of_wordPath`**.

## Part D — Integral Premise-Ideal / Prime-Division Obstruction & Affine `p`-Group Lifting (`16a-integral.md`, `16a-affine-fibers.md`)
- Exact characterization of integer multiples of `fullDelta` in the entrywise premise ideal:
  **`int_smul_fullDelta_mem_iff_switch`** (ruling out direct prime-division char-`p` separators on
  every finite hypergraph!).
- Unbounded radical-exponent obstruction **`fullDelta_pow_not_mem`**: for internally connected
  nonempty proper exact-boundary premises without a monochrome switch path, `fullDelta ^ r`
  never lies in `entryPremIdeal K dims inc Prem` whenever all wire sizes are `≥ r`.
- Constant-weight affine `p`-group fiber theorem **`affinePGroupFibers_commonPower`** and
  char-`p` → char-`0` lifting **`affinePGroup_charP_lifts_to_charZero`**.
- Concrete 6-vertex `ℝP²` face test (**`rp2_face_scalar_entails`**, **`rp2_face_not_switch`**,
  **`rp2_face_not_in_ideal_and_pow`**, **`rp2_face_charge_bijection`**) and Fano line width-3
  rational separating twin (**`fano_line_twin_width3`**, exact targets `3 ≠ 0`).
-/

set_option autoImplicit false

namespace Causality.TCPureTheta222AndIntegralNoGo

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCSyntacticCoreFieldSound
open Causality.TCSyntacticGraphSeparation
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCRealificationAndAffRel
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCPureSyntaxAndCharPCycles
open Causality.TCAllCyclesPureSyntaxAndGuardRealization
open Causality.TCSeparateTheta222AndMixedWedge
open Causality.TCSharpDimJumpAndFieldSqrtNegOne

/-! ==========================================================================
## Part 0 — Shared Generic `exprListProd` & Cast-Cleaning `GenInvTNEq` Helpers
========================================================================== -/

section SharedTNExprHelpers

variable {E L : Type} [DecidableEq E] [DecidableEq L]

/-- Cast-absorption lemma: two casts to the same target are equal if their inner expressions are. -/
private lemma cast_eq_cast_of_eq {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S₁ S₂ T : Finset L} (h₁ : S₁ = T) (h₂ : S₂ = T)
    {e₁ : TNExpr inc S₁} {e₂ : TNExpr inc S₂}
    (heq : GenInvTNEq inc Prem e₁ (.cast (h₂.trans h₁.symm) e₂)) :
    GenInvTNEq inc Prem (.cast h₁ e₁) (.cast h₂ e₂) :=
  (GenInvTNEq.cast_congr h₁ heq).trans (.cast_cast _ _ _)

/-- Generic product of indexed `TNExpr`s over a list `l : List α`. -/
private def exprListProd {α : Type} [DecidableEq α] {inc : E → Finset L}
    (legs : α → Finset L) (f : ∀ a : α, TNExpr inc (legs a)) :
    (l : List α) → TNExpr inc (l.toFinset.biUnion legs)
  | [] => .cast (by simp) .one
  | a :: l =>
      .cast (by ext v; simp [Finset.mem_biUnion]) (.mul (f a) (exprListProd legs f l))

private lemma exprListProd_congr {α : Type} [DecidableEq α] {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} {legs : α → Finset L}
    {f g : ∀ a : α, TNExpr inc (legs a)} :
    ∀ (l : List α), (∀ a ∈ l, GenInvTNEq inc Prem (f a) (g a)) →
      GenInvTNEq inc Prem (exprListProd legs f l) (exprListProd legs g l)
  | [], _ => .refl _
  | a :: l, h =>
      .cast_congr _ (.mul_congr (h a (List.mem_cons_self ..))
        (exprListProd_congr l (fun x hx => h x (List.mem_cons_of_mem a hx))))

private lemma exprListProd_perm {α : Type} [DecidableEq α] {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} {legs : α → Finset L}
    (f : ∀ a : α, TNExpr inc (legs a)) {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    GenInvTNEq inc Prem (exprListProd legs f l₁)
      (.cast (by congr 1; ext a; simp [hp.mem_iff]) (exprListProd legs f l₂)) := by
  induction hp with
  | nil => exact (GenInvTNEq.cast_rfl _).symm
  | @cons a l₁ l₂ hp ih =>
    have heq : l₁.toFinset.biUnion legs = l₂.toFinset.biUnion legs := by
      congr 1; ext x; simp [hp.mem_iff]
    dsimp only [exprListProd]
    have h1 : GenInvTNEq inc Prem
        (.mul (f a) (exprListProd legs f l₁))
        (.cast (by rw [heq]) (.mul (f a) (exprListProd legs f l₂))) :=
      (GenInvTNEq.mul_congr (.refl _) ih).trans (.mul_cast_right heq.symm (f a) _)
    exact ((GenInvTNEq.cast_congr _ h1).trans (.cast_cast _ _ _)).trans
      (GenInvTNEq.cast_cast _ _ _).symm
  | @swap b a l =>
    dsimp only [exprListProd]
    have h1 := GenInvTNEq.mul_cast_right (inc := inc) (Prem := Prem)
      (show legs b ∪ l.toFinset.biUnion legs = (b :: l).toFinset.biUnion legs by
        ext v; simp [Finset.mem_biUnion])
      (f a) (.mul (f b) (exprListProd legs f l))
    have h2 := GenInvTNEq.mul_swap_left (inc := inc) (Prem := Prem)
      (f a) (f b) (exprListProd legs f l)
    have h3 := GenInvTNEq.mul_cast_right (inc := inc) (Prem := Prem)
      (show legs a ∪ l.toFinset.biUnion legs = (a :: l).toFinset.biUnion legs by
        ext v; simp [Finset.mem_biUnion])
      (f b) (.mul (f a) (exprListProd legs f l))
    have h3' := GenInvTNEq.cast_move_right _ h3.symm
    have hinner := h1.trans ((GenInvTNEq.cast_congr _ (h2.trans (.cast_congr _ h3'))).trans
      ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))
    exact ((GenInvTNEq.cast_congr _ hinner).trans (.cast_cast _ _ _)).trans
      (GenInvTNEq.cast_cast _ _ _).symm
  | @trans _ _ _ _ _ ih₁ ih₂ =>
    exact ih₁.trans ((GenInvTNEq.cast_congr _ ih₂).trans (.cast_cast _ _ _))

private lemma exprListProd_append {α : Type} [DecidableEq α] {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} {legs : α → Finset L}
    (f : ∀ a : α, TNExpr inc (legs a)) (l₁ l₂ : List α) :
    GenInvTNEq inc Prem (exprListProd legs f (l₁ ++ l₂))
      (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
        (.mul (exprListProd legs f l₁) (exprListProd legs f l₂))) := by
  induction l₁ with
  | nil =>
    dsimp only [List.nil_append, exprListProd]
    have hEmp : (∅ : Finset L) = ([] : List α).toFinset.biUnion legs := by simp
    have h1 : GenInvTNEq inc Prem (.mul (.cast hEmp .one) (exprListProd legs f l₂))
        (.cast (show l₂.toFinset.biUnion legs = ([] : List α).toFinset.biUnion legs ∪ l₂.toFinset.biUnion legs by simp)
          (exprListProd legs f l₂)) := by
      refine (GenInvTNEq.mul_cast_left hEmp .one (exprListProd legs f l₂)).trans ?_
      refine (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_comm .one _).trans
        ((GenInvTNEq.cast_congr _ (.mul_one _)).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)
    exact (((GenInvTNEq.cast_congr _ h1).trans (.cast_cast _ _ _)).trans (.cast_rfl _)).symm
  | cons a es ih =>
    dsimp only [List.cons_append, exprListProd]
    have h1 := (GenInvTNEq.mul_congr (.refl (f a)) ih).trans (.mul_cast_right _ (f a) _)
    have h2 := GenInvTNEq.mul_assoc_symm (inc := inc) (Prem := Prem)
      (f a) (exprListProd legs f es) (exprListProd legs f l₂)
    have h3 := GenInvTNEq.mul_cast_left (inc := inc) (Prem := Prem)
      (show legs a ∪ es.toFinset.biUnion legs = (a :: es).toFinset.biUnion legs by
        ext v; simp [Finset.mem_biUnion])
      (.mul (f a) (exprListProd legs f es)) (exprListProd legs f l₂)
    exact ((GenInvTNEq.cast_congr _ (h1.trans (.cast_congr _ h2))).trans
      ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
      (((GenInvTNEq.cast_congr _ h3).trans (.cast_cast _ _ _)).symm)

private lemma exprListProd_eq_listProdExpr_map {α : Type} [DecidableEq α] {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} (site : α → E) (b : Bool) :
    ∀ (l : List α),
      GenInvTNEq inc Prem
        (exprListProd (fun a => inc (site a)) (fun a => .factor (site a) b) l)
        (.cast (by
          ext v; simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨e, ⟨a, ha, rfl⟩, hv⟩; exact ⟨a, ha, hv⟩
          · rintro ⟨a, ha, hv⟩; exact ⟨site a, ⟨a, ha, rfl⟩, hv⟩)
          (listProdExpr inc b (l.map site)))
  | [] => by
      dsimp only [exprListProd, List.map_nil, listProdExpr]
      exact (GenInvTNEq.cast_cast _ _ _).symm
  | a :: es => by
      dsimp only [exprListProd, List.map_cons, listProdExpr]
      have ih := exprListProd_eq_listProdExpr_map (inc := inc) (Prem := Prem) site b es
      have h1 := (GenInvTNEq.mul_congr (.refl (.factor (site a) b)) ih).trans (.mul_cast_right _ _ _)
      exact ((GenInvTNEq.cast_congr _ h1).trans (.cast_cast _ _ _)).trans
        (GenInvTNEq.cast_cast _ _ _).symm

/-- Pull a `sumOut W` outside an enclosing `sumOut W'` via `sumOut_sumOut` and `Finset.union_comm`. -/
private lemma sumOut_comm {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S : Finset L} (W₁ W₂ : Finset L) (e : TNExpr inc S) :
    GenInvTNEq inc Prem (.sumOut W₂ (.sumOut W₁ e))
      (.cast (by ext v; simp only [Finset.mem_sdiff]; tauto) (.sumOut W₁ (.sumOut W₂ e))) := by
  have h1 := GenInvTNEq.sumOut_sumOut (inc := inc) (Prem := Prem) W₁ W₂ e
  have h2 := GenInvTNEq.sumOut_sumOut (inc := inc) (Prem := Prem) W₂ W₁ e
  have h3 := sumOut_cast_set (inc := inc) (Prem := Prem) (Finset.union_comm W₁ W₂)
    (show S \ (W₁ ∪ W₂) = (S \ W₁) \ W₂ by ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto)
    (show S \ (W₂ ∪ W₁) = (S \ W₁) \ W₂ by ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto) e
  exact (h1.trans h3).trans
    ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ h2.symm)).trans (.cast_cast _ _ _))

/-- Pull a product factor `a` past `sumOut W b` in reverse (pushing `a` inside `sumOut W`). -/
private lemma mul_sumOut_push_left {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S₁ S₂ : Finset L} (W : Finset L) (hdisj : Disjoint S₁ W)
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.mul a (.sumOut W b))
      (.cast (by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hW⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hW⟩
        · rintro (h1 | ⟨h2, hW⟩)
          · exact ⟨Or.inl h1, Finset.disjoint_left.mp hdisj h1⟩
          · exact ⟨Or.inr h2, hW⟩)
        (.sumOut W (.mul a b))) :=
  GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_mul_pull_left W hdisj a b).symm

/-- Pull a product factor `b` past `sumOut W a` in reverse (pushing `b` inside `sumOut W`). -/
private lemma mul_sumOut_push_right {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S₁ S₂ : Finset L} (W : Finset L) (hdisj : Disjoint S₂ W)
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.mul (.sumOut W a) b)
      (.cast (by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hW⟩
          · exact Or.inl ⟨h1, hW⟩
          · exact Or.inr h2
        · rintro (⟨h1, hW⟩ | h2)
          · exact ⟨Or.inl h1, hW⟩
          · exact ⟨Or.inr h2, Finset.disjoint_left.mp hdisj h2⟩)
        (.sumOut W (.mul a b))) :=
  GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_mul_pull_right W hdisj a b).symm

/-- `mul` left-unit: `1 * a = a`. -/
private lemma one_mul_eq {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S : Finset L} (a : TNExpr inc S) :
    GenInvTNEq inc Prem (.mul .one a) (.cast (Finset.empty_union S).symm a) :=
  ((GenInvTNEq.mul_comm .one a).trans (.cast_congr _ (.mul_one a))).trans (.cast_cast _ _ _)

private lemma sumOut_empty_mul_cast_one {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S S' T W U : Finset L}
    (hS : S = S') (hT : (∅ : Finset L) = T) (hW : W = ∅)
    (hOut : (S' ∪ T) \ W = U) (hFin : S = U) (e : TNExpr inc S) :
    GenInvTNEq inc Prem
      (.cast hOut (.sumOut W (.mul (.cast hS e) (.cast hT .one))))
      (.cast hFin e) := by
  subst hS; subst hT; subst hW; subst hFin
  have h0 : GenInvTNEq inc Prem (.mul (.cast rfl e) (.cast rfl .one)) (.mul e .one) :=
    GenInvTNEq.mul_congr (.cast_rfl e) (.cast_rfl .one)
  have h1 : GenInvTNEq inc Prem (.mul (.cast rfl e) (.cast rfl .one)) (.cast (Finset.union_empty S).symm e) :=
    h0.trans (.mul_one e)
  have h2 : GenInvTNEq inc Prem (.sumOut ∅ (.mul (.cast rfl e) (.cast rfl .one)))
      (.cast (congrArg (· \ ∅) (Finset.union_empty S).symm) (.sumOut ∅ e)) :=
    (GenInvTNEq.sumOut_congr ∅ h1).trans (.sumOut_cast (Finset.union_empty S).symm ∅ e)
  have h3 : GenInvTNEq inc Prem (.cast hOut (.sumOut ∅ (.mul (.cast rfl e) (.cast rfl .one))))
      (.cast Finset.sdiff_empty (.sumOut ∅ e)) :=
    (GenInvTNEq.cast_congr hOut h2).trans (.cast_cast _ hOut (.sumOut ∅ e))
  exact h3.trans ((GenInvTNEq.cast_congr Finset.sdiff_empty (.sumOut_empty e)).trans
    (.cast_cast Finset.sdiff_empty.symm Finset.sdiff_empty e))

private lemma sumOut_empty_cast_one_mul {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S S' T W U : Finset L}
    (hT : (∅ : Finset L) = T) (hS : S = S') (hW : W = ∅)
    (hOut : (T ∪ S') \ W = U) (hFin : S = U) (e : TNExpr inc S) :
    GenInvTNEq inc Prem
      (.cast hOut (.sumOut W (.mul (.cast hT .one) (.cast hS e))))
      (.cast hFin e) := by
  subst hT; subst hS; subst hW; subst hFin
  have h0 : GenInvTNEq inc Prem (.mul (.cast rfl .one) (.cast rfl e)) (.mul .one e) :=
    GenInvTNEq.mul_congr (.cast_rfl .one) (.cast_rfl e)
  have h1 : GenInvTNEq inc Prem (.mul (.cast rfl .one) (.cast rfl e)) (.cast (Finset.empty_union S).symm e) :=
    h0.trans (one_mul_eq e)
  have h2 : GenInvTNEq inc Prem (.sumOut ∅ (.mul (.cast rfl .one) (.cast rfl e)))
      (.cast (congrArg (· \ ∅) (Finset.empty_union S).symm) (.sumOut ∅ e)) :=
    (GenInvTNEq.sumOut_congr ∅ h1).trans (.sumOut_cast (Finset.empty_union S).symm ∅ e)
  have h3 : GenInvTNEq inc Prem (.cast hOut (.sumOut ∅ (.mul (.cast rfl .one) (.cast rfl e))))
      (.cast Finset.sdiff_empty (.sumOut ∅ e)) :=
    (GenInvTNEq.cast_congr hOut h2).trans (.cast_cast _ hOut (.sumOut ∅ e))
  exact h3.trans ((GenInvTNEq.cast_congr Finset.sdiff_empty (.sumOut_empty e)).trans
    (.cast_cast Finset.sdiff_empty.symm Finset.sdiff_empty e))

private lemma sumOut_mul_cast_cast {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {A A' B B' W W' U : Finset L}
    (hA : A = A') (hB : B = B') (hW : W = W')
    (hOut : (A' ∪ B') \ W = U) (hFin : (A ∪ B) \ W' = U)
    (a : TNExpr inc A) (b : TNExpr inc B) :
    GenInvTNEq inc Prem
      (.cast hOut (.sumOut W (.mul (.cast hA a) (.cast hB b))))
      (.cast hFin (.sumOut W' (.mul a b))) := by
  subst hA; subst hB; subst hW; subst hFin
  exact GenInvTNEq.cast_congr rfl
    (GenInvTNEq.sumOut_congr W (GenInvTNEq.mul_congr (.cast_rfl a) (.cast_rfl b)))

private lemma sumOut_mul_replace_left {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {A B C W : Finset L} (hAB : A = B)
    {e₁ : TNExpr inc A} {e₂ : TNExpr inc B}
    (hEq : GenInvTNEq inc Prem e₂ (.cast hAB e₁)) (f : TNExpr inc C) :
    GenInvTNEq inc Prem
      (.sumOut W (.mul e₁ f))
      (.cast (by rw [hAB]) (.sumOut W (.mul e₂ f))) := by
  subst hAB
  exact (GenInvTNEq.sumOut_congr W (GenInvTNEq.mul_congr (hEq.trans (.cast_rfl e₁)).symm (.refl f))).trans
    (GenInvTNEq.cast_rfl _).symm

/-- Pullback of `HyperTNEntails` along a hypergraph isomorphism `(eE, eL)`. -/
private lemma hyperTNEntails_pullback_iso {E₁ L₁ E₂ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype L₁] [DecidableEq L₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype L₂] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    {Prem₁ : Finset (Finset E₁ × Finset L₁)} {Prem₂ : Finset (Finset E₂ × Finset L₂)}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e, inc₂ (eE e) = (inc₁ e).map eL.toEmbedding)
    (hPremEq : Prem₂ = Prem₁.image (fun p => (p.1.map eE.toEmbedding, p.2.map eL.toEmbedding)))
    (hEnt₂ : HyperTNEntails inc₂ Prem₂) :
    HyperTNEntails inc₁ Prem₁ := by
  intro Dom _ _ T₁ T₂ hPremT
  let Dom' : L₂ → Type := fun l' => Dom (eL.symm l')
  let liftT (T : ∀ e : E₁, HNTensor Dom (inc₁ e)) :
      ∀ e' : E₂, HNTensor Dom' (inc₂ e') := fun e' x =>
    T (eE.symm e') (fun l =>
      let l' := eL l.val
      have hl' : l' ∈ inc₂ e' := by
        have := hInc (eE.symm e'); rw [eE.apply_symm_apply] at this
        rw [this]; exact Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩
      cast (by simp [Dom', l']) (x ⟨l', hl'⟩))
  have hEval : ∀ (T : ∀ e : E₁, HNTensor Dom (inc₁ e))
      (A : Finset E₁) (O : Finset L₁)
      (x : LegAssign Dom' (O.map eL.toEmbedding)),
      evalSubTN inc₂ (liftT T) (A.map eE.toEmbedding) (O.map eL.toEmbedding) x =
      evalSubTN inc₁ T A O (fun l =>
        cast (by simp [Dom']) (x ⟨eL l.val, Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩)) := by
    intro T A O x
    have hBi : (A.map eE.toEmbedding).biUnion inc₂ = (A.biUnion inc₁).map eL.toEmbedding := by
      ext l'; simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hl'⟩
        rw [hInc e] at hl'; rcases Finset.mem_map.mp hl' with ⟨l, hl, rfl⟩
        exact ⟨l, ⟨e, he, hl⟩, rfl⟩
      · rintro ⟨l, ⟨e, he, hl⟩, rfl⟩
        exact ⟨eE e, ⟨e, he, rfl⟩, by rw [hInc e]; exact Finset.mem_map.mpr ⟨l, hl, rfl⟩⟩
    let W1 := A.biUnion inc₁ \ O
    let W2 := (A.map eE.toEmbedding).biUnion inc₂ \ O.map eL.toEmbedding
    have hW : W2 = W1.map eL.toEmbedding := by dsimp only [W1, W2]; rw [hBi, Finset.map_sdiff]
    let eW : LegAssign Dom W1 ≃ LegAssign Dom' W2 :=
      { toFun := fun w l' =>
          have hl : eL.symm l'.val ∈ W1 := by
            have hm : l'.val ∈ W1.map eL.toEmbedding := hW ▸ l'.2
            rcases Finset.mem_map.mp hm with ⟨l0, hl0, hEq⟩
            exact (eL.injective (hEq.trans (eL.apply_symm_apply l'.val).symm)) ▸ hl0
          w ⟨eL.symm l'.val, hl⟩
        invFun := fun w' l =>
          cast (by simp [Dom']) (w' ⟨eL l.val, hW.symm ▸ Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩)
        left_inv := fun w => funext fun l => by
          have hSub : ∀ (l₁ l₂ : L₁) (h : l₁ = l₂) (h1 : l₁ ∈ W1) (h2 : l₂ ∈ W1),
              cast (congrArg Dom h) (w ⟨l₁, h1⟩) = w ⟨l₂, h2⟩ := fun _ _ h _ _ => by subst h; rfl
          exact hSub (eL.symm (eL l.val)) l.val (eL.symm_apply_apply l.val) _ l.2
        right_inv := fun w' => funext fun ⟨l', hl'⟩ => by
          have hSub : ∀ (a b : L₂) (h : a = b) (ha : a ∈ W2) (hb : b ∈ W2),
              cast (by simp [Dom', h]) (w' ⟨a, ha⟩) = w' ⟨b, hb⟩ := fun _ _ h _ _ => by subst h; rfl
          exact hSub (eL (eL.symm l')) l' (eL.apply_symm_apply l') _ hl' }
    let eF : ↥A ≃ ↥(A.map eE.toEmbedding) :=
      { toFun := fun e => ⟨eE e.val, Finset.mem_map.mpr ⟨e.val, e.2, rfl⟩⟩
        invFun := fun e' => ⟨eE.symm e'.val, by
          rcases Finset.mem_map.mp e'.2 with ⟨a, ha, hEq⟩
          exact (eE.injective (hEq.trans (eE.apply_symm_apply e'.val).symm)) ▸ ha⟩
        left_inv := fun e => Subtype.ext (eE.symm_apply_apply e.val)
        right_inv := fun e' => Subtype.ext (eE.apply_symm_apply e'.val) }
    unfold evalSubTN
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w _
    rw [← Equiv.prod_comp eF]
    apply Finset.prod_congr rfl; intro ⟨e, _⟩ _
    dsimp only [eF, Equiv.coe_fn_mk, liftT]
    have hTeq : ∀ (e₁ e₂ : E₁) (he : e₁ = e₂)
        (f₁ : LegAssign Dom (inc₁ e₁)) (f₂ : LegAssign Dom (inc₁ e₂)),
        (∀ l (h1 : l ∈ inc₁ e₁) (h2 : l ∈ inc₁ e₂), f₁ ⟨l, h1⟩ = f₂ ⟨l, h2⟩) →
        T e₁ f₁ = T e₂ f₂ := fun _ _ he _ _ h => by subst he; exact congrArg (T _) (funext fun l => h l.val l.2 l.2)
    apply hTeq (eE.symm (eE e)) e (eE.symm_apply_apply e)
    intro l _ _
    by_cases hlO : l ∈ O
    · have hlO' : eL l ∈ O.map eL.toEmbedding := Finset.mem_map.mpr ⟨l, hlO, rfl⟩
      simp only [hlO, hlO', ↓reduceDIte]
    · have hlO' : eL l ∉ O.map eL.toEmbedding := fun h => by
        rcases Finset.mem_map.mp h with ⟨l0, hl0, hEq⟩; exact hlO (eL.injective hEq ▸ hl0)
      simp only [hlO, hlO', ↓reduceDIte, eW, Equiv.coe_fn_mk]
      have hSub : ∀ (l₁ l₂ : L₁) (h : l₁ = l₂) (ha : l₁ ∈ W1) (hb : l₂ ∈ W1),
          cast (congrArg Dom h) (w ⟨l₁, ha⟩) = w ⟨l₂, hb⟩ := fun _ _ h _ _ => by subst h; rfl
      exact hSub (eL.symm (eL l)) l (eL.symm_apply_apply l) _ _
  have hPrem' : ∀ q ∈ Prem₂, evalSubTN inc₂ (liftT T₁) q.1 q.2 = evalSubTN inc₂ (liftT T₂) q.1 q.2 := by
    intro q hq; rw [hPremEq] at hq
    rcases Finset.mem_image.mp hq with ⟨⟨A, O⟩, hAO, rfl⟩
    funext x; rw [hEval T₁ A O x, hEval T₂ A O x, hPremT (A, O) hAO]
  have hFull := congrFun (hEnt₂ Dom' (liftT T₁) (liftT T₂) hPrem') emptyLegAssign
  funext x₀
  have hx₀ : x₀ = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.val l.2)
  rw [hx₀]
  have hU : (Finset.univ : Finset E₁).map eE.toEmbedding = Finset.univ := by
    ext e'; simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact ⟨eE.symm e', eE.apply_symm_apply e'⟩
  have hE0 : (∅ : Finset L₁).map eL.toEmbedding = ∅ := by simp
  have hEqE : ∀ (U' : Finset E₂) (E' : Finset L₂) (hU' : U' = Finset.univ) (hE' : E' = ∅)
      (T : ∀ e' : E₂, HNTensor Dom' (inc₂ e')),
      evalSubTN inc₂ T U' E' (cast (congrArg (LegAssign Dom') hE'.symm) (emptyLegAssign (Dom := Dom'))) =
      evalFullTN inc₂ T ∅ emptyLegAssign := fun _ _ hU' hE' _ => by subst hU'; subst hE'; rfl
  have hF1 := hEval T₁ Finset.univ ∅ (cast (congrArg (LegAssign Dom') hE0.symm) (emptyLegAssign (Dom := Dom')))
  have hF2 := hEval T₂ Finset.univ ∅ (cast (congrArg (LegAssign Dom') hE0.symm) (emptyLegAssign (Dom := Dom')))
  have hFunEq : ∀ (T : ∀ e : E₁, HNTensor Dom (inc₁ e)) (f : LegAssign Dom ∅),
      evalSubTN inc₁ T Finset.univ ∅ f = evalFullTN inc₁ T ∅ emptyLegAssign := by
    intro T f
    have hf : f = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.val l.2)
    rw [hf]; rfl
  rw [hEqE _ _ hU hE0, hFunEq] at hF1 hF2
  exact hF1.symm.trans (hFull.trans hF2)

end SharedTNExprHelpers

/-! ==========================================================================
## Part A — Rectangular Interpolation & Fixed-Leg Pure `GenInvTNEq` Compilation
##          for All 512,530 Separate-Hub `Θ(2,2,2)` Families (`16a.md` §§1–3)
========================================================================== -/

section PartARectangularInterpolation

/-! ### A1. General `m`-Arm Length-Two Theta Rectangular Interpolation Compiler -/

/-- Specification of a single arm in an intermediate rectangular interpolation state:
either an ordinary monochrome arm factor `A_i^c` or a rectangular inverse sandwich `A_i^s J_i^j A_i^k`. -/
inductive ArmSpec : Type
  | plain (c : Bool)
  | decor (s j k : Bool)
  deriving DecidableEq

/-- The two physical legs `{(i, false), (i, true)}` of arm `i : Fin m` in `thetaMArmInc m`. -/
def armLegs {m : ℕ} (i : Fin m) : Finset (Fin m × Bool) :=
  {(i, false), (i, true)}

/-- Exact open boundary of `sourceScope U` on `thetaMArmInc m`. -/
def sourceBdry {m : ℕ} (U : Finset (Fin m)) : Finset (Fin m × Bool) :=
  Finset.univ.image (fun i : Fin m => (i, decide (i ∈ U)))

/-- Exact open boundary of `sinkScope M` on `thetaMArmInc m`. -/
def sinkBdry {m : ℕ} (M : Finset (Fin m)) : Finset (Fin m × Bool) :=
  Finset.univ.image (fun i : Fin m => (i, decide (i ∉ M)))

private lemma thetaMArmInc_mArmSite {m : ℕ} (i : Fin m) :
    thetaMArmInc m (mArmSite i) = armLegs i := by
  unfold thetaMArmInc mArmSite armLegs
  have h0 : i.val + 2 ≠ 0 := by omega
  have h1 : i.val + 2 ≠ 1 := by omega
  simp only [h0, h1, ↓reduceDIte]
  have hEq : (⟨i.val + 2 - 2, by omega⟩ : Fin m) = i := Fin.ext (by simp)
  rw [hEq]

private lemma mArmSite_injective {m : ℕ} : Function.Injective (mArmSite (m := m)) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [mArmSite] at hv
  exact Fin.ext (by omega)

private lemma mArmSite_ne_zero {m : ℕ} (i : Fin m) : mArmSite i ≠ (0 : Fin (m + 2)) := by
  intro h; have hv := congrArg Fin.val h; simp [mArmSite] at hv

private lemma mArmSite_ne_one {m : ℕ} (i : Fin m) : mArmSite i ≠ (1 : Fin (m + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [mArmSite, Fin.val_one' (m + 2), Nat.mod_eq_of_lt (show 1 < m + 2 by omega)] at hv
  omega

private lemma zero_ne_one_m {m : ℕ} : (0 : Fin (m + 2)) ≠ (1 : Fin (m + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_one' (m + 2), Nat.mod_eq_of_lt (show 1 < m + 2 by omega)] at hv
  omega

private lemma thetaMArmInc_zero_eq (m : ℕ) :
    thetaMArmInc m 0 = Finset.univ.image (fun i : Fin m => (i, false)) := by
  ext l; simp [mem_thetaMArmInc_zero]
  constructor
  · intro h; exact ⟨l.1, Prod.ext rfl h.symm⟩
  · rintro ⟨i, hi⟩; rw [← hi]

private lemma thetaMArmInc_one_eq (m : ℕ) :
    thetaMArmInc m 1 = Finset.univ.image (fun i : Fin m => (i, true)) := by
  ext l; simp [mem_thetaMArmInc_one]
  constructor
  · intro h; exact ⟨l.1, Prod.ext rfl h.symm⟩
  · rintro ⟨i, hi⟩; rw [← hi]

private lemma mem_thetaMArmInc_iff {m : ℕ} (e : Fin (m + 2)) (i : Fin m) (b : Bool) :
    (i, b) ∈ thetaMArmInc m e ↔
      (b = false ∧ e = 0) ∨ (b = true ∧ e = 1) ∨ e = mArmSite i := by
  by_cases h0 : e = 0
  · subst h0
    simp only [mem_thetaMArmInc_zero, and_true, zero_ne_one_m, and_false, or_false,
      (mArmSite_ne_zero i).symm]
  · by_cases h1 : e = 1
    · subst h1
      simp only [mem_thetaMArmInc_one, zero_ne_one_m.symm, and_false, false_or, and_true,
        (mArmSite_ne_one i).symm, or_false]
    · have he2 : 2 ≤ e.val := by
        have hv0 : e.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : e.val ≠ 1 := fun h => h1 (Fin.ext (by
          rw [h, Fin.val_one' (m + 2), Nat.mod_eq_of_lt (by omega)]))
        omega
      let j : Fin m := ⟨e.val - 2, by have := e.isLt; omega⟩
      have hej : e = mArmSite j := Fin.ext (by simp [mArmSite, j]; omega)
      rw [hej, thetaMArmInc_mArmSite]
      simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        mArmSite_ne_zero, mArmSite_ne_one, and_false, false_or, mArmSite_injective.eq_iff]
      cases b <;> simp [eq_comm]

private lemma boundaryLegs_sourceScope {m : ℕ} (U : Finset (Fin m)) :
    boundaryLegs (thetaMArmInc m) (sourceScope U) = sourceBdry U := by
  ext ⟨i, b⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, sourceBdry,
    Finset.mem_image, Prod.mk.injEq]
  cases b
  · constructor
    · rintro ⟨_, eOut, heOut, hIn⟩
      have heOut' : eOut = mArmSite i := by
        rw [mem_thetaMArmInc_iff] at hIn
        rcases hIn with ⟨_, rfl⟩ | ⟨hF, _⟩ | rfl
        · exact absurd (Finset.mem_insert_self 0 _) heOut
        · exact absurd hF (by decide)
        · rfl
      subst heOut'
      have hiNot : i ∉ U := fun hi => heOut (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
      exact ⟨i, rfl, by simp [hiNot]⟩
    · rintro ⟨j, rfl, hdec⟩
      have hiNot : j ∉ U := by simpa using hdec
      refine ⟨⟨0, Finset.mem_insert_self 0 _, (mem_thetaMArmInc_iff 0 j false).mpr (Or.inl ⟨rfl, rfl⟩)⟩,
        ⟨mArmSite j, ?_, (mem_thetaMArmInc_iff (mArmSite j) j false).mpr (Or.inr (Or.inr rfl))⟩⟩
      simp only [sourceScope, Finset.mem_insert, Finset.mem_image, mArmSite_ne_zero,
        mArmSite_injective.eq_iff, exists_eq_right, false_or]
      exact hiNot
  · constructor
    · rintro ⟨⟨eIn, heIn, hIn⟩, _⟩
      rw [mem_thetaMArmInc_iff] at hIn
      rcases hIn with ⟨hF, _⟩ | ⟨_, rfl⟩ | rfl
      · exact absurd hF (by decide)
      · exfalso
        simp only [sourceScope, Finset.mem_insert, Finset.mem_image, zero_ne_one_m.symm, false_or] at heIn
        rcases heIn with ⟨j, _, hj⟩
        exact mArmSite_ne_one j hj
      · simp only [sourceScope, Finset.mem_insert, Finset.mem_image, mArmSite_ne_zero,
          mArmSite_injective.eq_iff, exists_eq_right, false_or] at heIn
        exact ⟨i, rfl, by simp [heIn]⟩
    · rintro ⟨j, rfl, hdec⟩
      have hiIn : j ∈ U := by simpa using hdec
      refine ⟨⟨mArmSite j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiIn),
          (mem_thetaMArmInc_iff (mArmSite j) j true).mpr (Or.inr (Or.inr rfl))⟩,
        ⟨1, ?_, (mem_thetaMArmInc_iff 1 j true).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
      simp only [sourceScope, Finset.mem_insert, Finset.mem_image, zero_ne_one_m.symm, false_or,
        not_exists, not_and]
      intro k _ hk; exact mArmSite_ne_one k hk

private lemma boundaryLegs_sinkScope {m : ℕ} (M : Finset (Fin m)) :
    boundaryLegs (thetaMArmInc m) (sinkScope M) = sinkBdry M := by
  ext ⟨i, b⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, sinkBdry,
    Finset.mem_image, Prod.mk.injEq]
  cases b
  · constructor
    · rintro ⟨⟨eIn, heIn, hIn⟩, _⟩
      rw [mem_thetaMArmInc_iff] at hIn
      rcases hIn with ⟨_, rfl⟩ | ⟨hF, _⟩ | rfl
      · exfalso
        simp only [sinkScope, Finset.mem_insert, Finset.mem_image, zero_ne_one_m, false_or] at heIn
        rcases heIn with ⟨j, _, hj⟩
        exact mArmSite_ne_zero j hj
      · exact absurd hF (by decide)
      · simp only [sinkScope, Finset.mem_insert, Finset.mem_image, mArmSite_ne_one,
          mArmSite_injective.eq_iff, exists_eq_right, false_or] at heIn
        exact ⟨i, rfl, by simp [heIn]⟩
    · rintro ⟨j, rfl, hdec⟩
      have hiIn : j ∈ M := by simpa using hdec
      refine ⟨⟨mArmSite j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiIn),
          (mem_thetaMArmInc_iff (mArmSite j) j false).mpr (Or.inr (Or.inr rfl))⟩,
        ⟨0, ?_, (mem_thetaMArmInc_iff 0 j false).mpr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      simp only [sinkScope, Finset.mem_insert, Finset.mem_image, zero_ne_one_m, false_or,
        not_exists, not_and]
      intro k _ hk; exact mArmSite_ne_zero k hk
  · constructor
    · rintro ⟨_, eOut, heOut, hIn⟩
      have heOut' : eOut = mArmSite i := by
        rw [mem_thetaMArmInc_iff] at hIn
        rcases hIn with ⟨hF, _⟩ | ⟨_, rfl⟩ | rfl
        · exact absurd hF (by decide)
        · exact absurd (Finset.mem_insert_self 1 _) heOut
        · rfl
      subst heOut'
      have hiNot : i ∉ M := fun hi => heOut (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
      exact ⟨i, rfl, by simp [hiNot]⟩
    · rintro ⟨j, rfl, hdec⟩
      have hiNot : j ∉ M := by simpa using hdec
      refine ⟨⟨1, Finset.mem_insert_self 1 _, (mem_thetaMArmInc_iff 1 j true).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
        ⟨mArmSite j, ?_, (mem_thetaMArmInc_iff (mArmSite j) j true).mpr (Or.inr (Or.inr rfl))⟩⟩
      simp only [sinkScope, Finset.mem_insert, Finset.mem_image, mArmSite_ne_one,
        mArmSite_injective.eq_iff, exists_eq_right, false_or]
      exact hiNot

private lemma sourceScope_biUnion {m : ℕ} (U : Finset (Fin m)) :
    (sourceScope U).biUnion (thetaMArmInc m) =
      Finset.univ.image (fun i : Fin m => (i, false)) ∪ U.image (fun i : Fin m => (i, true)) := by
  ext ⟨i, b⟩
  simp only [sourceScope, Finset.biUnion_insert, thetaMArmInc_zero_eq, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  cases b
  · simp
  · constructor
    · rintro (⟨_, _, hF⟩ | ⟨_, ⟨j, hj, rfl⟩, hMem⟩)
      · cases hF
      · rw [thetaMArmInc_mArmSite] at hMem
        simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨_, hF⟩ | ⟨rfl, _⟩
        · cases hF
        · exact Or.inr ⟨i, hj, rfl, rfl⟩
    · rintro (⟨_, _, hF⟩ | ⟨j, hj, rfl, _⟩)
      · cases hF
      · exact Or.inr ⟨mArmSite j, ⟨j, hj, rfl⟩, by rw [thetaMArmInc_mArmSite]; simp [armLegs]⟩

private lemma sinkScope_biUnion {m : ℕ} (M : Finset (Fin m)) :
    (sinkScope M).biUnion (thetaMArmInc m) =
      Finset.univ.image (fun i : Fin m => (i, true)) ∪ M.image (fun i : Fin m => (i, false)) := by
  ext ⟨i, b⟩
  simp only [sinkScope, Finset.biUnion_insert, thetaMArmInc_one_eq, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  cases b
  · constructor
    · rintro (⟨_, _, hF⟩ | ⟨_, ⟨j, hj, rfl⟩, hMem⟩)
      · cases hF
      · rw [thetaMArmInc_mArmSite] at hMem
        simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, _⟩ | ⟨_, hF⟩
        · exact Or.inr ⟨i, hj, rfl, rfl⟩
        · cases hF
    · rintro (⟨_, _, hF⟩ | ⟨j, hj, rfl, _⟩)
      · cases hF
      · exact Or.inr ⟨mArmSite j, ⟨j, hj, rfl⟩, by rw [thetaMArmInc_mArmSite]; simp [armLegs]⟩
  · simp

private lemma sourceBdry_subset_biUnion {m : ℕ} (U : Finset (Fin m)) :
    sourceBdry U ⊆ (sourceScope U).biUnion (thetaMArmInc m) := by
  rw [← boundaryLegs_sourceScope]; exact boundaryLegs_subset_biUnion _ _

private lemma sinkBdry_subset_biUnion {m : ℕ} (M : Finset (Fin m)) :
    sinkBdry M ⊆ (sinkScope M).biUnion (thetaMArmInc m) := by
  rw [← boundaryLegs_sinkScope]; exact boundaryLegs_subset_biUnion _ _

private lemma sourceScope_sdiff_bdry {m : ℕ} (U : Finset (Fin m)) :
    (sourceScope U).biUnion (thetaMArmInc m) \ sourceBdry U = U.image (fun i => (i, false)) := by
  rw [sourceScope_biUnion]
  ext ⟨i, b⟩
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    sourceBdry, Prod.mk.injEq]
  cases b <;> by_cases hi : i ∈ U <;> simp [hi]

private lemma sinkScope_sdiff_bdry {m : ℕ} (M : Finset (Fin m)) :
    (sinkScope M).biUnion (thetaMArmInc m) \ sinkBdry M = M.image (fun i => (i, true)) := by
  rw [sinkScope_biUnion]
  ext ⟨i, b⟩
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    sinkBdry, Prod.mk.injEq]
  cases b <;> by_cases hi : i ∈ M <;> simp [hi]

/-- Plain arm factor expression `A_i^c` on `armLegs i`. -/
def armExpr (m : ℕ) (i : Fin m) (c : Bool) : TNExpr (thetaMArmInc m) (armLegs i) :=
  .cast (thetaMArmInc_mArmSite i) (.factor (mArmSite i) c)

/-- Decorated rectangular arm factor `A_i^s J_i^j A_i^k` on `armLegs i`, with row `{(i, false)}`
and column `{(i, true)}`. -/
def axisDecorExpr (m : ℕ) (i : Fin m) (s j k : Bool) : TNExpr (thetaMArmInc m) (armLegs i) :=
  let hRC : Disjoint ({(i, false)} : Finset (Fin m × Bool)) {(i, true)} := by
    simp
  have hPair : ({(i, false)} : Finset (Fin m × Bool)) ∪ {(i, true)} = armLegs i := by
    ext l; simp [armLegs]
  .cast hPair (.genInvContr hRC hRC hRC hRC
    (.cast hPair.symm (armExpr m i s))
    (.cast hPair.symm (armExpr m i j))
    (.cast hPair.symm (armExpr m i k)))

/-- Arm expression selected by an `ArmSpec`. -/
def armSpecExpr (m : ℕ) (i : Fin m) : ArmSpec → TNExpr (thetaMArmInc m) (armLegs i)
  | .plain c => armExpr m i c
  | .decor s j k => axisDecorExpr m i s j k

private lemma axisDecorExpr_self {m : ℕ} {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (i : Fin m) (c : Bool) :
    GenInvTNEq (thetaMArmInc m) Prem (axisDecorExpr m i c c c) (armExpr m i c) := by
  unfold axisDecorExpr
  exact (GenInvTNEq.cast_congr _ (.genInv_self _ _)).trans (.cast_inv _ _)

/-- Full scalar expression on `thetaMArmInc m` for source hub color `s`, sink hub color `w`,
and per-arm specification `spec : Fin m → ArmSpec`. -/
noncomputable def thetaStateExpr (m : ℕ) (s w : Bool) (spec : Fin m → ArmSpec) :
    TNExpr (thetaMArmInc m) ∅ :=
  .cast (by ext l; simp)
    (.sumOut (Finset.univ : Finset (Fin m × Bool))
      (.mul (.factor 0 s)
        (.mul (.factor 1 w)
          (exprListProd armLegs (fun i => armSpecExpr m i (spec i)) (List.finRange m)))))

private lemma thetaStateExpr_congr {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    {s w : Bool} {spec₁ spec₂ : Fin m → ArmSpec}
    (h : ∀ i : Fin m, GenInvTNEq (thetaMArmInc m) Prem
      (armSpecExpr m i (spec₁ i)) (armSpecExpr m i (spec₂ i))) :
    GenInvTNEq (thetaMArmInc m) Prem (thetaStateExpr m s w spec₁) (thetaStateExpr m s w spec₂) :=
  .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
    (exprListProd_congr _ (fun i _ => h i)))))

private lemma thetaStateExpr_plain_eq_fullExpr {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))} (b : Bool) :
    GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m b b (fun _ => .plain b)) (fullExpr (thetaMArmInc m) b) := by
  have hArmEq : GenInvTNEq (thetaMArmInc m) Prem
      (exprListProd armLegs (fun i => armSpecExpr m i (.plain b)) (List.finRange m))
      (.cast (by
        ext ⟨i, c⟩
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_finRange, true_and, List.mem_map]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, hMem⟩
          rw [thetaMArmInc_mArmSite] at hMem
          exact ⟨j, hMem⟩
        · rintro ⟨j, hMem⟩
          exact ⟨mArmSite j, ⟨j, rfl⟩, by rw [thetaMArmInc_mArmSite]; exact hMem⟩)
        (listProdExpr (thetaMArmInc m) b ((List.finRange m).map mArmSite))) := by
    have h1 : ∀ (l : List (Fin m)),
        GenInvTNEq (thetaMArmInc m) Prem
          (exprListProd armLegs (fun i => armExpr m i b) l)
          (.cast (by
            ext v; simp only [Finset.mem_biUnion, List.mem_toFinset]
            constructor <;> (rintro ⟨i, hi, hv⟩; refine ⟨i, hi, ?_⟩)
            · rwa [← thetaMArmInc_mArmSite i]
            · rwa [thetaMArmInc_mArmSite i])
            (exprListProd (fun i => thetaMArmInc m (mArmSite i)) (fun i => .factor (mArmSite i) b) l)) := by
      intro l; induction l with
      | nil => dsimp only [exprListProd]; exact (GenInvTNEq.cast_cast _ _ _).symm
      | cons a es ih =>
        dsimp only [exprListProd, armExpr]
        have s1 := (GenInvTNEq.mul_congr (.refl (.cast (thetaMArmInc_mArmSite a) (.factor (mArmSite a) b))) ih).trans
          (.mul_cast_right _ (.cast (thetaMArmInc_mArmSite a) (.factor (mArmSite a) b)) _)
        have s2 := GenInvTNEq.mul_cast_left (inc := thetaMArmInc m) (Prem := Prem)
          (thetaMArmInc_mArmSite a) (.factor (mArmSite a) b)
          (exprListProd (fun i => thetaMArmInc m (mArmSite i)) (fun i => .factor (mArmSite i) b) es)
        exact ((GenInvTNEq.cast_congr _ (s1.trans (.cast_congr _ s2))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    exact (h1 (List.finRange m)).trans
      ((GenInvTNEq.cast_congr _ (exprListProd_eq_listProdExpr_map mArmSite b (List.finRange m))).trans
        (.cast_cast _ _ _))
  have hListPerm : ((0 : Fin (m + 2)) :: (1 : Fin (m + 2)) :: (List.finRange m).map mArmSite).Perm
      (Finset.univ : Finset (Fin (m + 2))).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, (List.nodup_finRange m).map mArmSite_injective⟩
      · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        exact ⟨zero_ne_one_m, fun i _ h => mArmSite_ne_zero i h⟩
      · simp only [List.mem_map, not_exists, not_and]
        exact fun i _ h => mArmSite_ne_one i h
    · simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and, Finset.mem_toList,
        Finset.mem_univ, iff_true]
      by_cases h0 : e = 0
      · exact Or.inl h0
      · by_cases h1 : e = 1
        · exact Or.inr (Or.inl h1)
        · have hv0 : e.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hv1 : e.val ≠ 1 := fun h => h1 (Fin.ext (by
            rw [h, Fin.val_one' (m + 2), Nat.mod_eq_of_lt (by omega)]))
          exact Or.inr (Or.inr ⟨⟨e.val - 2, by have := e.isLt; omega⟩, Fin.ext (by simp [mArmSite]; omega)⟩)
  have hProd : GenInvTNEq (thetaMArmInc m) Prem
      (.mul (.factor 0 b)
        (.mul (.factor 1 b)
          (exprListProd armLegs (fun i => armSpecExpr m i (.plain b)) (List.finRange m))))
      (.cast (by
        ext ⟨i, c⟩
        simp only [Finset.mem_union, thetaMArmInc_zero_eq, thetaMArmInc_one_eq, Finset.mem_biUnion,
          List.mem_toFinset, List.mem_finRange, true_and, armLegs, Finset.mem_image, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        cases c
        · exact ⟨fun _ => Or.inl ⟨i, rfl, rfl⟩, fun _ => ⟨0, (mem_thetaMArmInc_iff 0 i false).mpr (Or.inl ⟨rfl, rfl⟩)⟩⟩
        · exact ⟨fun _ => Or.inr (Or.inl ⟨i, rfl, rfl⟩), fun _ => ⟨1, (mem_thetaMArmInc_iff 1 i true).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩)
        (finsetProdExpr (thetaMArmInc m) Finset.univ b)) := by
    have s1 := (GenInvTNEq.mul_congr (.refl (.factor 1 b)) hArmEq).trans (.mul_cast_right _ _ _)
    have s2 := (GenInvTNEq.mul_congr (.refl (.factor 0 b)) s1).trans (.mul_cast_right _ _ _)
    have s3 : GenInvTNEq (thetaMArmInc m) Prem
        (.mul (.factor 0 b) (.mul (.factor 1 b) (listProdExpr (thetaMArmInc m) b ((List.finRange m).map mArmSite))))
        (.cast (by ext v; simp [Finset.mem_biUnion])
          (listProdExpr (thetaMArmInc m) b (0 :: 1 :: (List.finRange m).map mArmSite))) := by
      dsimp only [listProdExpr]
      have a1 := GenInvTNEq.mul_cast_right (inc := thetaMArmInc m) (Prem := Prem)
        (show thetaMArmInc m 1 ∪ ((List.finRange m).map mArmSite).toFinset.biUnion (thetaMArmInc m) =
            (1 :: (List.finRange m).map mArmSite).toFinset.biUnion (thetaMArmInc m) by
          ext v; simp [Finset.mem_biUnion])
        (.factor 0 b)
        (.mul (.factor 1 b) (listProdExpr (thetaMArmInc m) b ((List.finRange m).map mArmSite)))
      exact (GenInvTNEq.cast_move_right _ a1.symm).trans (GenInvTNEq.cast_cast _ _ _).symm
    have s4 := GenInvTNEq.listProdExpr_perm (inc := thetaMArmInc m) (Prem := Prem) b hListPerm
    unfold finsetProdExpr
    exact (s2.trans ((GenInvTNEq.cast_congr _ s3).trans (.cast_cast _ _ _))).trans
      (((GenInvTNEq.cast_congr _ s4).trans (.cast_cast _ _ _)).trans
        (GenInvTNEq.cast_cast _ _ _).symm)
  unfold thetaStateExpr fullExpr subExpr
  have hUnivLegs : (Finset.univ : Finset (Fin (m + 2))).biUnion (thetaMArmInc m) \ ∅ =
      (Finset.univ : Finset (Fin m × Bool)) := by
    ext ⟨i, c⟩; simp only [Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases c
    · exact ⟨0, (mem_thetaMArmInc_iff 0 i false).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨1, (mem_thetaMArmInc_iff 1 i true).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  exact (((GenInvTNEq.cast_congr _ (.sumOut_congr _ hProd)).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _)))).trans
    (sumOut_cast_set hUnivLegs.symm _ _ _)

/-- Source-side arm specification on `U`: decorated on `ds` and plain `s` on `U \ ds`. -/
def leftArmSpec {m : ℕ} (ds : List (Fin m)) (s : Bool) (j k : Fin m → Bool) (i : Fin m) : ArmSpec :=
  if i ∈ ds then .decor s (j i) (k i) else .plain s

/-- Contracted source block on `U` with arms in `ds` decorated and arms in `U \ ds` plain `s`. -/
noncomputable def leftBlockExpr {m : ℕ} (U : Finset (Fin m)) (ds : List (Fin m))
    (s : Bool) (j k : Fin m → Bool) : TNExpr (thetaMArmInc m) (sourceBdry U) :=
  .cast (by
    ext ⟨i, b⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq, Finset.mem_biUnion,
      List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry]
    cases b <;> by_cases hi : i ∈ U <;> simp [hi])
    (.sumOut (U.image (fun i => (i, false)))
      (.mul (.factor 0 s)
        (exprListProd armLegs (fun i => armSpecExpr m i (leftArmSpec ds s j k i)) U.toList)))

/-- Nested left-side rectangular inverse transformations on decorated axes `ds ⊆ U`. -/
def leftDecorNest {m : ℕ} (U : Finset (Fin m)) (j k : Fin m → Bool) :
    (ds : List (Fin m)) → (∀ i ∈ ds, i ∈ U) →
    TNExpr (thetaMArmInc m) (sourceBdry U) → TNExpr (thetaMArmInc m) (sourceBdry U)
  | [], _, base => base
  | i :: rest, hMem, base =>
    let hiU : i ∈ U := hMem i (List.mem_cons_self ..)
    let inner := leftDecorNest U j k rest (fun x hx => hMem x (List.mem_cons_of_mem i hx)) base
    let S₁ : Finset (Fin m × Bool) := sourceBdry U \ {(i, true)}
    let R : Finset (Fin m × Bool) := {(i, false)}
    let C : Finset (Fin m × Bool) := {(i, true)}
    let S₂ : Finset (Fin m × Bool) := {(i, true)}
    have hRC : Disjoint R C := by simp [R, C]
    have hS₁C : Disjoint S₁ C := by simp [S₁, C]
    have hRS₂ : Disjoint R S₂ := by simp [R, S₂]
    have h12 : Disjoint S₁ S₂ := by simp [S₁, S₂]
    have hIn1 : sourceBdry U = S₁ ∪ C := by
      ext l; simp only [S₁, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hl : l = (i, true)
      · subst hl; simp [sourceBdry, hiU]
      · simp [hl]
    have hPair : armLegs i = R ∪ C := by ext l; simp [armLegs, R, C]
    have hOut : S₁ ∪ S₂ = sourceBdry U := hIn1.symm
    .cast hOut (.genInvContr hRC hS₁C hRS₂ h12
      (.cast hIn1 inner) (.cast hPair (armExpr m i (j i))) (.cast hPair (armExpr m i (k i))))

private lemma leftDecorNest_congr {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (j k : Fin m → Bool) :
    ∀ (ds : List (Fin m)) (hMem : ∀ i ∈ ds, i ∈ U)
      {e₁ e₂ : TNExpr (thetaMArmInc m) (sourceBdry U)},
      GenInvTNEq (thetaMArmInc m) Prem e₁ e₂ →
      GenInvTNEq (thetaMArmInc m) Prem (leftDecorNest U j k ds hMem e₁)
        (leftDecorNest U j k ds hMem e₂)
  | [], _, _, _, h => h
  | _i :: rest, _hMem, _, _, h =>
      .cast_congr _ (.genInv_congr _ _ _ _
        (.cast_congr _ (leftDecorNest_congr U j k rest _ h)) (.refl _) (.refl _))

/-- **`axisDecor_leftPull` (`16a.md` §1):**
Nested left-side rectangular transformations on `subExpr (sourceScope U) (sourceBdry U) s`
pull out via `genInv_mul_left` and `genInv_sumOut_left` to the separate-arm contracted source
block `leftBlockExpr U ds s j k`. -/
theorem axisDecor_leftPull {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (s : Bool) (j k : Fin m → Bool) :
    ∀ (ds : List (Fin m)) (_hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ U),
      GenInvTNEq (thetaMArmInc m) Prem
        (leftDecorNest U j k ds hMem
          (subExpr (thetaMArmInc m) (sourceScope U) (sourceBdry U) (sourceBdry_subset_biUnion U) s))
        (leftBlockExpr U ds s j k)
  | [], _, _ => by
      dsimp only [leftDecorNest]
      unfold subExpr leftBlockExpr
      have hPerm : (sourceScope U).toList.Perm (0 :: U.toList.map mArmSite) := by
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun e => ?_
        · rw [List.nodup_cons]
          exact ⟨by simp [mArmSite_ne_zero], (Finset.nodup_toList U).map mArmSite_injective⟩
        · simp only [Finset.mem_toList, sourceScope, Finset.mem_insert, Finset.mem_image,
            List.mem_cons, List.mem_map]
      have hArm : GenInvTNEq (thetaMArmInc m) Prem
          (exprListProd armLegs (fun i => armSpecExpr m i (leftArmSpec [] s j k i)) U.toList)
          (.cast (by
            ext v; simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, List.mem_map]
            constructor
            · rintro ⟨_, ⟨i, hi, rfl⟩, hv⟩; rw [thetaMArmInc_mArmSite] at hv; exact ⟨i, hi, hv⟩
            · rintro ⟨i, hi, hv⟩; exact ⟨mArmSite i, ⟨i, hi, rfl⟩, by rw [thetaMArmInc_mArmSite]; exact hv⟩)
            (listProdExpr (thetaMArmInc m) s (U.toList.map mArmSite))) := by
        have h1 : ∀ (l : List (Fin m)),
            GenInvTNEq (thetaMArmInc m) Prem
              (exprListProd armLegs (fun i => armExpr m i s) l)
              (.cast (by
                ext v; simp only [Finset.mem_biUnion, List.mem_toFinset]
                constructor <;> (rintro ⟨i, hi, hv⟩; refine ⟨i, hi, ?_⟩)
                · rwa [← thetaMArmInc_mArmSite i]
                · rwa [thetaMArmInc_mArmSite i])
                (exprListProd (fun i => thetaMArmInc m (mArmSite i)) (fun i => .factor (mArmSite i) s) l)) := by
          intro l; induction l with
          | nil => dsimp only [exprListProd]; exact (GenInvTNEq.cast_cast _ _ _).symm
          | cons a es ih =>
            dsimp only [exprListProd, armExpr]
            have s1 := (GenInvTNEq.mul_congr (.refl (.cast (thetaMArmInc_mArmSite a) (.factor (mArmSite a) s))) ih).trans
              (.mul_cast_right _ (.cast (thetaMArmInc_mArmSite a) (.factor (mArmSite a) s)) _)
            have s2 := GenInvTNEq.mul_cast_left (inc := thetaMArmInc m) (Prem := Prem)
              (thetaMArmInc_mArmSite a) (.factor (mArmSite a) s)
              (exprListProd (fun i => thetaMArmInc m (mArmSite i)) (fun i => .factor (mArmSite i) s) es)
            exact ((GenInvTNEq.cast_congr _ (s1.trans (.cast_congr _ s2))).trans
              ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
              (GenInvTNEq.cast_cast _ _ _).symm
        exact (exprListProd_congr U.toList (fun i _ => by simp [leftArmSpec, armSpecExpr]; exact .refl _)).trans
          ((h1 U.toList).trans ((GenInvTNEq.cast_congr _ (exprListProd_eq_listProdExpr_map mArmSite s U.toList)).trans
            (.cast_cast _ _ _)))
      have hFP : GenInvTNEq (thetaMArmInc m) Prem
          (finsetProdExpr (thetaMArmInc m) (sourceScope U) s)
          (.cast (by
            ext v; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList,
              sourceScope, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (hv0 | ⟨i, hi, hvi⟩)
              · exact ⟨0, Or.inl rfl, hv0⟩
              · exact ⟨mArmSite i, Or.inr ⟨i, hi, rfl⟩, by rw [thetaMArmInc_mArmSite]; exact hvi⟩
            · rintro ⟨e, rfl | ⟨i, hi, rfl⟩, hve⟩
              · exact Or.inl hve
              · rw [thetaMArmInc_mArmSite] at hve; exact Or.inr ⟨i, hi, hve⟩)
            (.mul (.factor 0 s)
              (exprListProd armLegs (fun i => armSpecExpr m i (leftArmSpec [] s j k i)) U.toList))) := by
        unfold finsetProdExpr
        have p1 := GenInvTNEq.listProdExpr_perm (inc := thetaMArmInc m) (Prem := Prem) s hPerm
        have p2 : GenInvTNEq (thetaMArmInc m) Prem
            (.mul (.factor 0 s) (exprListProd armLegs (fun i => armSpecExpr m i (leftArmSpec [] s j k i)) U.toList))
            (.cast (by
              ext v
              simp only [List.toFinset_cons, Finset.biUnion_insert, Finset.mem_union, Finset.mem_biUnion,
                List.mem_toFinset, List.mem_map]
              constructor
              · rintro (hv0 | ⟨e, ⟨i, hi, rfl⟩, hve⟩)
                · exact Or.inl hv0
                · rw [thetaMArmInc_mArmSite] at hve; exact Or.inr ⟨i, hi, hve⟩
              · rintro (hv0 | ⟨i, hi, hvi⟩)
                · exact Or.inl hv0
                · exact Or.inr ⟨mArmSite i, ⟨i, hi, rfl⟩, by rw [thetaMArmInc_mArmSite]; exact hvi⟩)
              (listProdExpr (thetaMArmInc m) s (0 :: U.toList.map mArmSite))) := by
          dsimp only [listProdExpr]
          exact ((GenInvTNEq.mul_congr (.refl _) hArm).trans (.mul_cast_right _ _ _)).trans
            (GenInvTNEq.cast_cast _ _ _).symm
        exact ((GenInvTNEq.cast_congr _ p1).trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ p2.symm)).trans (.cast_cast _ _ _))
      have hW := sourceScope_sdiff_bdry U
      exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hFP).trans (.sumOut_cast _ _ _))).trans
        (.cast_cast _ _ _)).trans (sumOut_cast_set hW _ _ _)
  | i :: rest, hnd, hMem => by
      rw [List.nodup_cons] at hnd
      have hiU : i ∈ U := hMem i (List.mem_cons_self ..)
      have hMemRest : ∀ x ∈ rest, x ∈ U := fun x hx => hMem x (List.mem_cons_of_mem i hx)
      have ih := axisDecor_leftPull (Prem := Prem) U s j k rest hnd.2 hMemRest
      -- Rewrite inner `leftDecorNest rest` to `leftBlockExpr U rest s j k`
      have hInner : GenInvTNEq (thetaMArmInc m) Prem
          (leftDecorNest U j k (i :: rest) hMem
            (subExpr (thetaMArmInc m) (sourceScope U) (sourceBdry U) (sourceBdry_subset_biUnion U) s))
          (.cast (by
            ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hl : l = (i, true)
            · subst hl; simp [sourceBdry, hiU]
            · simp [hl])
            (.genInvContr (R := {(i, false)}) (C := {(i, true)})
              (S₁ := sourceBdry U \ {(i, true)}) (S₂ := {(i, true)})
              (by simp) (by simp) (by simp) (by simp)
              (.cast (by
                ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
                by_cases hl : l = (i, true)
                · subst hl; simp [sourceBdry, hiU]
                · simp [hl]) (leftBlockExpr U rest s j k))
              (.cast (by ext l; simp [armLegs]) (armExpr m i (j i)))
              (.cast (by ext l; simp [armLegs]) (armExpr m i (k i))))) :=
        .cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ ih) (.refl _) (.refl _))
      -- Factor `leftBlockExpr` for any spec agreeing with `leftArmSpec rest` on `U.erase i` and arbitrary `e_i` at `i`:
      let U' : Finset (Fin m) := U.erase i
      let Wrest : Finset (Fin m × Bool) := U'.image (fun x => (x, false))
      let Wi : Finset (Fin m × Bool) := {(i, false)}
      have hWunion : Wrest ∪ Wi = U.image (fun x => (x, false)) := by
        ext ⟨x, b⟩; simp only [Wrest, Wi, U', Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_singleton, Prod.mk.injEq]
        cases b
        · constructor
          · rintro (⟨y, ⟨_, hyU⟩, rfl, _⟩ | ⟨hxEq, _⟩)
            · exact ⟨y, hyU, rfl, rfl⟩
            · exact ⟨x, hxEq ▸ hiU, rfl, rfl⟩
          · rintro ⟨y, hyU, rfl, _⟩
            by_cases hyi : y = i
            · subst hyi; exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨y, ⟨hyi, hyU⟩, rfl, rfl⟩
        · simp
      have hPermU : U.toList.Perm (U'.toList ++ [i]) := by
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList U) ?_).mpr fun x => ?_
        · rw [List.nodup_append]
          refine ⟨Finset.nodup_toList U', List.nodup_singleton i, fun a ha b hb hEq => ?_⟩
          rw [List.mem_singleton.mp hb] at hEq
          exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 hEq
        · simp only [Finset.mem_toList, List.mem_append, List.mem_singleton, U', Finset.mem_erase]
          by_cases hxi : x = i
          · subst hxi; simp [hiU]
          · simp [hxi]
      have hDisjArmWrest : Disjoint (armLegs i) Wrest := by
        rw [Finset.disjoint_left]
        intro l hl hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hl
        rcases hl with ⟨hEq, _⟩ | ⟨_, hF⟩
        · exact hxi hEq
        · exact absurd hF (by decide)
      let uExpr := TNExpr.sumOut Wrest
        (.mul (.factor (inc := thetaMArmInc m) 0 s)
          (exprListProd armLegs (fun x => armSpecExpr m x (leftArmSpec rest s j k x)) U'.toList))
      have hFactor : ∀ (sp : Fin m → ArmSpec),
          (∀ x ∈ U', sp x = leftArmSpec rest s j k x) →
          GenInvTNEq (thetaMArmInc m) Prem (S := sourceBdry U)
            (.cast (by
              ext ⟨x, b⟩
              simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq, Finset.mem_biUnion,
                List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry]
              cases b <;> by_cases hx : x ∈ U <;> simp [hx])
              (.sumOut (U.image (fun x => (x, false)))
                (.mul (.factor 0 s)
                  (exprListProd armLegs (fun x => armSpecExpr m x (sp x)) U.toList))))
            (.cast (by
              ext ⟨x, b⟩
              simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq, Finset.mem_biUnion,
                List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, Wrest, Wi, U', Finset.mem_erase]
              cases b <;> by_cases hx : x ∈ U <;> by_cases hxi : x = i <;> simp [hx, hxi, hiU])
              (.sumOut Wi (.mul uExpr (armSpecExpr m i (sp i))))) := by
        intro sp hsp
        have p1 := exprListProd_perm (inc := thetaMArmInc m) (Prem := Prem)
          (fun x => armSpecExpr m x (sp x)) hPermU
        have p2 := exprListProd_append (inc := thetaMArmInc m) (Prem := Prem)
          (fun x => armSpecExpr m x (sp x)) U'.toList [i]
        have pSing : GenInvTNEq (thetaMArmInc m) Prem
            (exprListProd armLegs (fun x => armSpecExpr m x (sp x)) [i])
            (.cast (by simp) (armSpecExpr m i (sp i))) := by
          dsimp only [exprListProd]
          exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans
            (.cast_congr _ (.mul_one _)))).trans
            ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))
        have pCong : GenInvTNEq (thetaMArmInc m) Prem
            (exprListProd armLegs (fun x => armSpecExpr m x (sp x)) U'.toList)
            (exprListProd armLegs (fun x => armSpecExpr m x (leftArmSpec rest s j k x)) U'.toList) :=
          exprListProd_congr U'.toList (fun x hx => by rw [hsp x (Finset.mem_toList.mp hx)]; exact .refl _)
        have pProd : GenInvTNEq (thetaMArmInc m) Prem
            (.mul (.factor 0 s) (exprListProd armLegs (fun x => armSpecExpr m x (sp x)) U.toList))
            (.cast (by
              ext v; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, U', Finset.mem_erase]
              constructor
              · rintro ((hv0 | ⟨x, ⟨_, hxU⟩, hvx⟩) | hvi)
                · exact Or.inl hv0
                · exact Or.inr ⟨x, hxU, hvx⟩
                · exact Or.inr ⟨i, hiU, hvi⟩
              · rintro (hv0 | ⟨x, hxU, hvx⟩)
                · exact Or.inl (Or.inl hv0)
                · by_cases hxi : x = i
                  · subst hxi; exact Or.inr hvx
                  · exact Or.inl (Or.inr ⟨x, ⟨hxi, hxU⟩, hvx⟩))
              (.mul (.mul (.factor 0 s)
                  (exprListProd armLegs (fun x => armSpecExpr m x (leftArmSpec rest s j k x)) U'.toList))
                (armSpecExpr m i (sp i)))) := by
          have q1 := (p1.trans ((GenInvTNEq.cast_congr _ p2).trans (.cast_cast _ _ _))).trans
            ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr pCong pSing).trans
              (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _))
          have q2 := (GenInvTNEq.mul_congr (.refl (.factor 0 s)) q1).trans (.mul_cast_right _ _ _)
          have q3 := GenInvTNEq.mul_assoc_symm (inc := thetaMArmInc m) (Prem := Prem)
            (.factor 0 s)
            (exprListProd armLegs (fun x => armSpecExpr m x (leftArmSpec rest s j k x)) U'.toList)
            (armSpecExpr m i (sp i))
          exact q2.trans ((GenInvTNEq.cast_congr _ q3).trans (.cast_cast _ _ _))
        have s3 := GenInvTNEq.sumOut_split (inc := thetaMArmInc m) (Prem := Prem) Wrest Wi
          (.mul (.mul (.factor 0 s)
              (exprListProd armLegs (fun x => armSpecExpr m x (leftArmSpec rest s j k x)) U'.toList))
            (armSpecExpr m i (sp i)))
        have s4 := GenInvTNEq.sumOut_mul_pull_right (inc := thetaMArmInc m) (Prem := Prem)
          Wrest hDisjArmWrest
          (.mul (.factor 0 s)
            (exprListProd armLegs (fun x => armSpecExpr m x (leftArmSpec rest s j k x)) U'.toList))
          (armSpecExpr m i (sp i))
        have s5 := (GenInvTNEq.sumOut_congr Wi s4).trans (.sumOut_cast _ Wi _)
        have hCastW :
            (((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) ∪ armLegs i) \ (Wrest ∪ Wi)) =
            sourceBdry U := by
          rw [hWunion]
          ext ⟨x, b⟩
          simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq, Finset.mem_biUnion,
            List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, U', Finset.mem_erase]
          cases b <;> by_cases hx : x ∈ U <;> by_cases hxi : x = i <;> simp [hx, hxi, hiU]
        exact (((GenInvTNEq.cast_congr _ (.sumOut_congr _ pProd)).trans
          ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          ((sumOut_cast_set hWunion.symm _ hCastW _).trans ((GenInvTNEq.cast_congr hCastW (s3.trans ((GenInvTNEq.cast_congr _ s5).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))))
      -- Apply `hFactor` to `leftArmSpec rest` (where `i ∉ rest`, so `sp i = .plain s`)
      have hF1 := hFactor (leftArmSpec rest s j k) (fun _ _ => rfl)
      have hiSpec1 : leftArmSpec rest s j k i = .plain s := by simp [leftArmSpec, hnd.1]
      -- Apply `hFactor` to `leftArmSpec (i :: rest)` (where `sp i = .decor s (j i) (k i)`)
      have hF2 := hFactor (leftArmSpec (i :: rest) s j k) (fun x hx => by
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        simp [leftArmSpec, hxi])
      have hiSpec2 : leftArmSpec (i :: rest) s j k i = .decor s (j i) (k i) := by
        simp [leftArmSpec]
      -- Now pull `uExpr` and `sumOut Wi` across `genInvContr` via `genInv_mul_left` and `genInv_sumOut_left`!
      have hUDisjC : Disjoint
          ((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) \ Wrest) {(i, true)} := by
        rw [Finset.disjoint_singleton_right]
        intro hmem
        have h1 := (Finset.mem_sdiff.mp hmem).1
        rcases Finset.mem_union.mp h1 with h0 | hU'
        · rw [thetaMArmInc_zero_eq] at h0
          rcases Finset.mem_image.mp h0 with ⟨_, _, hEq⟩
          have hSnd : false = true := congrArg Prod.snd hEq; cases hSnd
        · rcases Finset.mem_biUnion.mp hU' with ⟨x, hx, hxi⟩
          rw [List.mem_toFinset, Finset.mem_toList] at hx
          have hne : x ≠ i := (Finset.mem_erase.mp hx).1
          simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxi
          rcases hxi with ⟨_, hF⟩ | ⟨hEq, _⟩
          · exact absurd hF (by decide)
          · exact hne hEq.symm
      have hMulL := GenInvTNEq.genInv_mul_left (inc := thetaMArmInc m) (Prem := Prem)
        (R := {(i, false)}) (C := {(i, true)}) (S₁ := {(i, false)}) (S₂ := {(i, true)})
        (by simp) (by simp) (by simp) (by simp) hUDisjC hUDisjC
        uExpr
        (.cast (by ext l; simp [armLegs]) (armExpr m i s))
        (.cast (by ext l; simp [armLegs]) (armExpr m i (j i)))
        (.cast (by ext l; simp [armLegs]) (armExpr m i (k i)))
      have hSumL := GenInvTNEq.genInv_sumOut_left (inc := thetaMArmInc m) (Prem := Prem)
        (R := {(i, false)}) (C := {(i, true)})
        (S₁ := ((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) \ Wrest) ∪ {(i, false)})
        (S₂ := {(i, true)})
        (by simp) (Finset.disjoint_union_left.mpr ⟨hUDisjC, by simp⟩) (by simp)
        (Finset.disjoint_union_left.mpr ⟨hUDisjC, by simp⟩)
        Wi (by simp [Wi]) (by simp [Wi])
        (.cast (Finset.union_assoc _ _ _).symm
          (.mul uExpr (.cast (by ext l; simp [armLegs]) (armExpr m i s))))
        (.cast (by ext l; simp [armLegs]) (armExpr m i (j i)))
        (.cast (by ext l; simp [armLegs]) (armExpr m i (k i)))
      have hS1Eq : (((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) \ Wrest) ∪ {(i, false)}) \ Wi =
          sourceBdry U \ {(i, true)} := by
        ext ⟨x, b⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq, Finset.mem_biUnion,
          List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, Wrest, Wi, U', Finset.mem_erase]
        cases b <;> by_cases hx : x ∈ U <;> by_cases hxi : x = i <;> simp [hx, hxi, hiU]
      have hBridge : GenInvTNEq (thetaMArmInc m) Prem (S := sourceBdry U)
          (.cast (by
            ext ⟨x, b⟩
            simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq, Finset.mem_biUnion,
              List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, Wrest, Wi, U', Finset.mem_erase]
            cases b <;> by_cases hx : x ∈ U <;> by_cases hxi : x = i <;> simp [hx, hxi, hiU])
            (.sumOut Wi (.mul uExpr (axisDecorExpr m i s (j i) (k i)))))
          (.cast (by
            ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hl : l = (i, true)
            · subst hl; simp [sourceBdry, hiU]
            · simp [hl])
            (.genInvContr (R := {(i, false)}) (C := {(i, true)})
              (S₁ := sourceBdry U \ {(i, true)}) (S₂ := {(i, true)})
              (by simp) (by simp) (by simp) (by simp)
              (.cast (by
                ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
                by_cases hl : l = (i, true)
                · subst hl; simp [sourceBdry, hiU]
                · simp [hl]) (leftBlockExpr U rest s j k))
              (.cast (by ext l; simp [armLegs]) (armExpr m i (j i)))
              (.cast (by ext l; simp [armLegs]) (armExpr m i (k i))))) := by
        unfold axisDecorExpr
        have b1 := (GenInvTNEq.mul_cast_right (show ({(i, false)} : Finset (Fin m × Bool)) ∪ {(i, true)} = armLegs i by ext l; simp [armLegs])
          uExpr _).trans (.cast_congr _ hMulL) |>.trans (.cast_cast _ _ _)
        have b2 := ((GenInvTNEq.sumOut_congr Wi b1).trans (.sumOut_cast _ Wi _)).trans
          ((GenInvTNEq.cast_congr _ hSumL).trans (.cast_cast _ _ _))
        have hS1OldDisj : Disjoint (((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) \ Wrest ∪ {(i, false)}) \ Wi) {(i, true)} :=
          Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_union_left.mpr ⟨hUDisjC, by simp⟩)
        have hArmEq : armLegs i = ({(i, false)} : Finset (Fin m × Bool)) ∪ {(i, true)} := by ext l; simp [armLegs]
        let flankL : TNExpr (thetaMArmInc m)
            ((((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) \ Wrest ∪ {(i, false)}) \ Wi) ∪ {(i, true)}) :=
          .cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (show Disjoint {(i, true)} Wi by simp [Wi])])
            (.sumOut Wi (.cast (Finset.union_assoc ((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) \ Wrest) {(i, false)} {(i, true)}).symm
              (.mul uExpr (.cast hArmEq (armExpr m i s)))))
        have b3 := genInvContr_cast_S1 (inc := thetaMArmInc m) (Prem := Prem)
          (R := {(i, false)}) (C := {(i, true)}) (S₂ := {(i, true)}) (T := sourceBdry U) hS1Eq
          (by simp) hS1OldDisj (by simp) hS1OldDisj (by simp) (by simp)
          (by rw [hS1Eq]; ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
              by_cases hl : l = (i, true)
              · subst hl; simp [sourceBdry, hiU]
              · simp [hl])
          (by ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
              by_cases hl : l = (i, true)
              · subst hl; simp [sourceBdry, hiU]
              · simp [hl])
          flankL
          (.cast hArmEq (armExpr m i (j i)))
          (.cast hArmEq (armExpr m i (k i)))
        have hSumEq : ((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) \ Wrest ∪ armLegs i) \ Wi = sourceBdry U := by
          rw [hArmEq, ← Finset.union_assoc, Finset.union_sdiff_distrib,
            Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.mpr (by intro h; cases h)), hS1Eq]
          ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          by_cases hl : l = (i, true)
          · subst hl; simp [sourceBdry, hiU]
          · simp [hl]
        have bArg : GenInvTNEq (thetaMArmInc m) Prem
            (.cast (by rw [hS1Eq]) flankL)
            (.cast (by
              ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
              by_cases hl : l = (i, true)
              · subst hl; simp [sourceBdry, hiU]
              · simp [hl]) (leftBlockExpr U rest s j k)) := by
          dsimp only [flankL]
          have c1 : GenInvTNEq (thetaMArmInc m) Prem
              (.sumOut Wi (.cast (Finset.union_assoc ((thetaMArmInc m 0 ∪ U'.toList.toFinset.biUnion armLegs) \ Wrest) {(i, false)} {(i, true)}).symm
                (.mul uExpr (.cast hArmEq (armExpr m i s)))))
              (.cast (by rw [Finset.union_assoc, ← hArmEq])
                (.sumOut Wi (.mul uExpr (armExpr m i s)))) :=
            ((GenInvTNEq.sumOut_cast _ Wi _).trans
              (.cast_congr _ ((GenInvTNEq.sumOut_congr Wi (.mul_cast_right _ uExpr _)).trans
                (.sumOut_cast _ Wi _)))).trans (.cast_cast _ _ _)
          have c2 : GenInvTNEq (thetaMArmInc m) Prem
              (.cast hSumEq (.sumOut Wi (.mul uExpr (armExpr m i s))))
              (leftBlockExpr U rest s j k) := by
            unfold leftBlockExpr
            simpa only [hiSpec1, armSpecExpr] using hF1.symm
          exact ((GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ c1).trans (.cast_cast _ _ _))).trans
            ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ c2))
        exact ((GenInvTNEq.cast_congr _ b2).trans (.cast_cast _ _ _)).trans
          (b3.trans (.cast_congr _ (.genInv_congr _ _ _ _ bArg (.refl _) (.refl _))))
      have hFinal : GenInvTNEq (thetaMArmInc m) Prem
          (leftBlockExpr U (i :: rest) s j k)
          (.cast (by
            ext ⟨x, b⟩
            simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq, Finset.mem_biUnion,
              List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, Wrest, Wi, U', Finset.mem_erase]
            cases b <;> by_cases hx : x ∈ U <;> by_cases hxi : x = i <;> simp [hx, hxi, hiU])
            (.sumOut Wi (.mul uExpr (axisDecorExpr m i s (j i) (k i))))) := by
        unfold leftBlockExpr
        simpa only [hiSpec2, armSpecExpr] using hF2
      exact hInner.trans (hBridge.symm.trans hFinal.symm)

/-- Sink-side arm specification on `M`: decorated on `ds` with right leaf `w` and plain `w` on `M \ ds`. -/
def rightArmSpec {m : ℕ} (ds : List (Fin m)) (s j : Fin m → Bool) (w : Bool) (i : Fin m) : ArmSpec :=
  if i ∈ ds then .decor (s i) (j i) w else .plain w

/-- Contracted sink block on `M` with arms in `ds` decorated (right leaf `w`) and arms in `M \ ds` plain `w`. -/
noncomputable def rightBlockExpr {m : ℕ} (M : Finset (Fin m)) (ds : List (Fin m))
    (s j : Fin m → Bool) (w : Bool) : TNExpr (thetaMArmInc m) (sinkBdry M) :=
  .cast (by
    ext ⟨i, b⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq, Finset.mem_biUnion,
      List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry]
    cases b <;> by_cases hi : i ∈ M <;> simp [hi])
    (.sumOut (M.image (fun i => (i, true)))
      (.mul (.factor 1 w)
        (exprListProd armLegs (fun i => armSpecExpr m i (rightArmSpec ds s j w i)) M.toList)))

/-- Nested right-side rectangular inverse transformations on decorated axes `ds ⊆ M`. -/
def rightDecorNest {m : ℕ} (M : Finset (Fin m)) (s j : Fin m → Bool) :
    (ds : List (Fin m)) → (∀ i ∈ ds, i ∈ M) →
    TNExpr (thetaMArmInc m) (sinkBdry M) → TNExpr (thetaMArmInc m) (sinkBdry M)
  | [], _, base => base
  | i :: rest, hMem, base =>
    let hiM : i ∈ M := hMem i (List.mem_cons_self ..)
    let inner := rightDecorNest M s j rest (fun x hx => hMem x (List.mem_cons_of_mem i hx)) base
    let R : Finset (Fin m × Bool) := {(i, false)}
    let C : Finset (Fin m × Bool) := {(i, true)}
    let S₁ : Finset (Fin m × Bool) := {(i, false)}
    let S₂ : Finset (Fin m × Bool) := sinkBdry M \ {(i, false)}
    have hRC : Disjoint R C := by simp [R, C]
    have hS₁C : Disjoint S₁ C := by simp [S₁, C]
    have hRS₂ : Disjoint R S₂ := by simp [R, S₂]
    have h12 : Disjoint S₁ S₂ := by simp [S₁, S₂]
    have hIn2 : sinkBdry M = R ∪ S₂ := by
      ext l; simp only [R, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hl : l = (i, false)
      · subst hl; simp [sinkBdry, hiM]
      · simp [hl]
    have hPair : armLegs i = R ∪ C := by ext l; simp [armLegs, R, C]
    have hOut : S₁ ∪ S₂ = sinkBdry M := hIn2.symm
    .cast hOut (.genInvContr hRC hS₁C hRS₂ h12
      (.cast hPair (armExpr m i (s i))) (.cast hPair (armExpr m i (j i))) (.cast hIn2 inner))

private lemma rightDecorNest_congr {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (M : Finset (Fin m)) (s j : Fin m → Bool) :
    ∀ (ds : List (Fin m)) (hMem : ∀ i ∈ ds, i ∈ M)
      {e₁ e₂ : TNExpr (thetaMArmInc m) (sinkBdry M)},
      GenInvTNEq (thetaMArmInc m) Prem e₁ e₂ →
      GenInvTNEq (thetaMArmInc m) Prem (rightDecorNest M s j ds hMem e₁)
        (rightDecorNest M s j ds hMem e₂)
  | [], _, _, _, h => h
  | _i :: rest, _hMem, _, _, h =>
      .cast_congr _ (.genInv_congr _ _ _ _
        (.refl _) (.refl _) (.cast_congr _ (rightDecorNest_congr M s j rest _ h)))

/-- **`axisDecor_rightPull` (`16a.md` §1):**
Nested right-side rectangular transformations on `subExpr (sinkScope M) (sinkBdry M) w`
pull out via `genInv_mul_right` and `genInv_sumOut_right` to the separate-arm contracted sink
block `rightBlockExpr M ds s j w`. -/
theorem axisDecor_rightPull {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (M : Finset (Fin m)) (s j : Fin m → Bool) (w : Bool) :
    ∀ (ds : List (Fin m)) (_hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ M),
      GenInvTNEq (thetaMArmInc m) Prem
        (rightDecorNest M s j ds hMem
          (subExpr (thetaMArmInc m) (sinkScope M) (sinkBdry M) (sinkBdry_subset_biUnion M) w))
        (rightBlockExpr M ds s j w)
  | [], _, _ => by
      dsimp only [rightDecorNest]
      unfold subExpr rightBlockExpr
      have hPerm : (sinkScope M).toList.Perm (1 :: M.toList.map mArmSite) := by
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun e => ?_
        · rw [List.nodup_cons]
          exact ⟨by simp [mArmSite_ne_one], (Finset.nodup_toList M).map mArmSite_injective⟩
        · simp only [Finset.mem_toList, sinkScope, Finset.mem_insert, Finset.mem_image,
            List.mem_cons, List.mem_map]
      have hArm : GenInvTNEq (thetaMArmInc m) Prem
          (exprListProd armLegs (fun i => armSpecExpr m i (rightArmSpec [] s j w i)) M.toList)
          (.cast (by
            ext v; simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, List.mem_map]
            constructor
            · rintro ⟨_, ⟨i, hi, rfl⟩, hv⟩; rw [thetaMArmInc_mArmSite] at hv; exact ⟨i, hi, hv⟩
            · rintro ⟨i, hi, hv⟩; exact ⟨mArmSite i, ⟨i, hi, rfl⟩, by rw [thetaMArmInc_mArmSite]; exact hv⟩)
            (listProdExpr (thetaMArmInc m) w (M.toList.map mArmSite))) := by
        have h1 : ∀ (l : List (Fin m)),
            GenInvTNEq (thetaMArmInc m) Prem
              (exprListProd armLegs (fun i => armExpr m i w) l)
              (.cast (by
                ext v; simp only [Finset.mem_biUnion, List.mem_toFinset]
                constructor <;> (rintro ⟨i, hi, hv⟩; refine ⟨i, hi, ?_⟩)
                · rwa [← thetaMArmInc_mArmSite i]
                · rwa [thetaMArmInc_mArmSite i])
                (exprListProd (fun i => thetaMArmInc m (mArmSite i)) (fun i => .factor (mArmSite i) w) l)) := by
          intro l; induction l with
          | nil => dsimp only [exprListProd]; exact (GenInvTNEq.cast_cast _ _ _).symm
          | cons a es ih =>
            dsimp only [exprListProd, armExpr]
            have s1 := (GenInvTNEq.mul_congr (.refl (.cast (thetaMArmInc_mArmSite a) (.factor (mArmSite a) w))) ih).trans
              (.mul_cast_right _ (.cast (thetaMArmInc_mArmSite a) (.factor (mArmSite a) w)) _)
            have s2 := GenInvTNEq.mul_cast_left (inc := thetaMArmInc m) (Prem := Prem)
              (thetaMArmInc_mArmSite a) (.factor (mArmSite a) w)
              (exprListProd (fun i => thetaMArmInc m (mArmSite i)) (fun i => .factor (mArmSite i) w) es)
            exact ((GenInvTNEq.cast_congr _ (s1.trans (.cast_congr _ s2))).trans
              ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
              (GenInvTNEq.cast_cast _ _ _).symm
        exact (exprListProd_congr M.toList (fun i _ => by simp [rightArmSpec, armSpecExpr]; exact .refl _)).trans
          ((h1 M.toList).trans ((GenInvTNEq.cast_congr _ (exprListProd_eq_listProdExpr_map mArmSite w M.toList)).trans
            (.cast_cast _ _ _)))
      have hFP : GenInvTNEq (thetaMArmInc m) Prem
          (finsetProdExpr (thetaMArmInc m) (sinkScope M) w)
          (.cast (by
            ext v; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList,
              sinkScope, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (hv1 | ⟨i, hi, hvi⟩)
              · exact ⟨1, Or.inl rfl, hv1⟩
              · exact ⟨mArmSite i, Or.inr ⟨i, hi, rfl⟩, by rw [thetaMArmInc_mArmSite]; exact hvi⟩
            · rintro ⟨e, rfl | ⟨i, hi, rfl⟩, hve⟩
              · exact Or.inl hve
              · rw [thetaMArmInc_mArmSite] at hve; exact Or.inr ⟨i, hi, hve⟩)
            (.mul (.factor 1 w)
              (exprListProd armLegs (fun i => armSpecExpr m i (rightArmSpec [] s j w i)) M.toList))) := by
        unfold finsetProdExpr
        have p1 := GenInvTNEq.listProdExpr_perm (inc := thetaMArmInc m) (Prem := Prem) w hPerm
        have p2 : GenInvTNEq (thetaMArmInc m) Prem
            (.mul (.factor 1 w) (exprListProd armLegs (fun i => armSpecExpr m i (rightArmSpec [] s j w i)) M.toList))
            (.cast (by
              ext v
              simp only [List.toFinset_cons, Finset.biUnion_insert, Finset.mem_union, Finset.mem_biUnion,
                List.mem_toFinset, List.mem_map]
              constructor
              · rintro (hv1 | ⟨e, ⟨i, hi, rfl⟩, hve⟩)
                · exact Or.inl hv1
                · rw [thetaMArmInc_mArmSite] at hve; exact Or.inr ⟨i, hi, hve⟩
              · rintro (hv1 | ⟨i, hi, hvi⟩)
                · exact Or.inl hv1
                · exact Or.inr ⟨mArmSite i, ⟨i, hi, rfl⟩, by rw [thetaMArmInc_mArmSite]; exact hvi⟩)
              (listProdExpr (thetaMArmInc m) w (1 :: M.toList.map mArmSite))) := by
          dsimp only [listProdExpr]
          exact ((GenInvTNEq.mul_congr (.refl _) hArm).trans (.mul_cast_right _ _ _)).trans
            (GenInvTNEq.cast_cast _ _ _).symm
        exact ((GenInvTNEq.cast_congr _ p1).trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ p2.symm)).trans (.cast_cast _ _ _))
      have hW := sinkScope_sdiff_bdry M
      exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hFP).trans (.sumOut_cast _ _ _))).trans
        (.cast_cast _ _ _)).trans (sumOut_cast_set hW _ _ _)
  | i :: rest, hnd, hMem => by
      rw [List.nodup_cons] at hnd
      have hiM : i ∈ M := hMem i (List.mem_cons_self ..)
      have hMemRest : ∀ x ∈ rest, x ∈ M := fun x hx => hMem x (List.mem_cons_of_mem i hx)
      have ih := axisDecor_rightPull (Prem := Prem) M s j w rest hnd.2 hMemRest
      have hInner : GenInvTNEq (thetaMArmInc m) Prem
          (rightDecorNest M s j (i :: rest) hMem
            (subExpr (thetaMArmInc m) (sinkScope M) (sinkBdry M) (sinkBdry_subset_biUnion M) w))
          (.cast (by
            ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hl : l = (i, false)
            · subst hl; simp [sinkBdry, hiM]
            · simp [hl])
            (.genInvContr (R := {(i, false)}) (C := {(i, true)})
              (S₁ := {(i, false)}) (S₂ := sinkBdry M \ {(i, false)})
              (by simp) (by simp) (by simp) (by simp)
              (.cast (by ext l; simp [armLegs]) (armExpr m i (s i)))
              (.cast (by ext l; simp [armLegs]) (armExpr m i (j i)))
              (.cast (by
                ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
                by_cases hl : l = (i, false)
                · subst hl; simp [sinkBdry, hiM]
                · simp [hl]) (rightBlockExpr M rest s j w)))) :=
        .cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) (.cast_congr _ ih))
      let M' : Finset (Fin m) := M.erase i
      let Wrest : Finset (Fin m × Bool) := M'.image (fun x => (x, true))
      let Wi : Finset (Fin m × Bool) := {(i, true)}
      have hWunion : Wrest ∪ Wi = M.image (fun x => (x, true)) := by
        ext ⟨x, b⟩; simp only [Wrest, Wi, M', Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_singleton, Prod.mk.injEq]
        cases b
        · simp
        · constructor
          · rintro (⟨y, ⟨_, hyM⟩, rfl, _⟩ | ⟨hxEq, _⟩)
            · exact ⟨y, hyM, rfl, rfl⟩
            · exact ⟨x, hxEq ▸ hiM, rfl, rfl⟩
          · rintro ⟨y, hyM, rfl, _⟩
            by_cases hyi : y = i
            · subst hyi; exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨y, ⟨hyi, hyM⟩, rfl, rfl⟩
      have hPermM : M.toList.Perm (i :: M'.toList) := by
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList M) ?_).mpr fun x => ?_
        · rw [List.nodup_cons]
          exact ⟨by simp [M'], Finset.nodup_toList M'⟩
        · simp only [Finset.mem_toList, List.mem_cons, M', Finset.mem_erase]
          by_cases hxi : x = i
          · subst hxi; simp [hiM]
          · simp [hxi]
      have hDisjArmWrest : Disjoint (armLegs i) Wrest := by
        rw [Finset.disjoint_left]
        intro l hl hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hl
        rcases hl with ⟨_, hF⟩ | ⟨hEq, _⟩
        · exact absurd hF (by decide)
        · exact hxi hEq
      let vExpr := TNExpr.sumOut Wrest
        (.mul (.factor (inc := thetaMArmInc m) 1 w)
          (exprListProd armLegs (fun x => armSpecExpr m x (rightArmSpec rest s j w x)) M'.toList))
      have hFactor : ∀ (sp : Fin m → ArmSpec),
          (∀ x ∈ M', sp x = rightArmSpec rest s j w x) →
          GenInvTNEq (thetaMArmInc m) Prem (S := sinkBdry M)
            (.cast (by
              ext ⟨x, b⟩
              simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq, Finset.mem_biUnion,
                List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry]
              cases b <;> by_cases hx : x ∈ M <;> simp [hx])
              (.sumOut (M.image (fun x => (x, true)))
                (.mul (.factor 1 w)
                  (exprListProd armLegs (fun x => armSpecExpr m x (sp x)) M.toList))))
            (.cast (by
              ext ⟨x, b⟩
              simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq, Finset.mem_biUnion,
                List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry, Wrest, Wi, M', Finset.mem_erase]
              cases b <;> by_cases hx : x ∈ M <;> by_cases hxi : x = i <;> simp [hx, hxi, hiM])
              (.sumOut Wi (.mul (armSpecExpr m i (sp i)) vExpr))) := by
        intro sp hsp
        have p1 := exprListProd_perm (inc := thetaMArmInc m) (Prem := Prem)
          (fun x => armSpecExpr m x (sp x)) hPermM
        have pCong : GenInvTNEq (thetaMArmInc m) Prem
            (exprListProd armLegs (fun x => armSpecExpr m x (sp x)) M'.toList)
            (exprListProd armLegs (fun x => armSpecExpr m x (rightArmSpec rest s j w x)) M'.toList) :=
          exprListProd_congr M'.toList (fun x hx => by rw [hsp x (Finset.mem_toList.mp hx)]; exact .refl _)
        have pProd : GenInvTNEq (thetaMArmInc m) Prem
            (.mul (.factor 1 w) (exprListProd armLegs (fun x => armSpecExpr m x (sp x)) M.toList))
            (.cast (by
              ext v; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, M', Finset.mem_erase]
              constructor
              · rintro (hvi | (hv1 | ⟨x, ⟨_, hxM⟩, hvx⟩))
                · exact Or.inr ⟨i, hiM, hvi⟩
                · exact Or.inl hv1
                · exact Or.inr ⟨x, hxM, hvx⟩
              · rintro (hv1 | ⟨x, hxM, hvx⟩)
                · exact Or.inr (Or.inl hv1)
                · by_cases hxi : x = i
                  · subst hxi; exact Or.inl hvx
                  · exact Or.inr (Or.inr ⟨x, ⟨hxi, hxM⟩, hvx⟩))
              (.mul (armSpecExpr m i (sp i))
                (.mul (.factor 1 w)
                  (exprListProd armLegs (fun x => armSpecExpr m x (rightArmSpec rest s j w x)) M'.toList)))) := by
          dsimp only [exprListProd] at p1
          have q1 := p1.trans ((GenInvTNEq.cast_congr _ (.cast_congr _ (.mul_congr (.refl _) pCong))).trans
            (.cast_cast _ _ _))
          have q2 := (GenInvTNEq.mul_congr (.refl (.factor 1 w)) q1).trans (.mul_cast_right _ _ _)
          have q3 := GenInvTNEq.mul_swap_left (inc := thetaMArmInc m) (Prem := Prem)
            (.factor 1 w) (armSpecExpr m i (sp i))
            (exprListProd armLegs (fun x => armSpecExpr m x (rightArmSpec rest s j w x)) M'.toList)
          exact q2.trans ((GenInvTNEq.cast_congr _ q3).trans (.cast_cast _ _ _))
        have s3 := GenInvTNEq.sumOut_split (inc := thetaMArmInc m) (Prem := Prem) Wrest Wi
          (.mul (armSpecExpr m i (sp i))
            (.mul (.factor 1 w)
              (exprListProd armLegs (fun x => armSpecExpr m x (rightArmSpec rest s j w x)) M'.toList)))
        have s4 := GenInvTNEq.sumOut_mul_pull_left (inc := thetaMArmInc m) (Prem := Prem)
          Wrest hDisjArmWrest (armSpecExpr m i (sp i))
          (.mul (.factor 1 w)
            (exprListProd armLegs (fun x => armSpecExpr m x (rightArmSpec rest s j w x)) M'.toList))
        have s5 := (GenInvTNEq.sumOut_congr Wi s4).trans (.sumOut_cast _ Wi _)
        have hCastW :
            ((armLegs i ∪ (thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs)) \ (Wrest ∪ Wi)) =
            sinkBdry M := by
          rw [hWunion]
          ext ⟨x, b⟩
          simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq, Finset.mem_biUnion,
            List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry, M', Finset.mem_erase]
          cases b <;> by_cases hx : x ∈ M <;> by_cases hxi : x = i <;> simp [hx, hxi, hiM]
        exact (((GenInvTNEq.cast_congr _ (.sumOut_congr _ pProd)).trans
          ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          ((sumOut_cast_set hWunion.symm _ hCastW _).trans ((GenInvTNEq.cast_congr hCastW (s3.trans ((GenInvTNEq.cast_congr _ s5).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))))
      have hF1 := hFactor (rightArmSpec rest s j w) (fun _ _ => rfl)
      have hiSpec1 : rightArmSpec rest s j w i = .plain w := by simp [rightArmSpec, hnd.1]
      have hF2 := hFactor (rightArmSpec (i :: rest) s j w) (fun x hx => by
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        simp [rightArmSpec, hxi])
      have hiSpec2 : rightArmSpec (i :: rest) s j w i = .decor (s i) (j i) w := by
        simp [rightArmSpec]
      have hVDisjR : Disjoint {(i, false)}
          ((thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs) \ Wrest) := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        have h1 := (Finset.mem_sdiff.mp hmem).1
        rcases Finset.mem_union.mp h1 with h1' | hM'
        · rw [thetaMArmInc_one_eq] at h1'
          rcases Finset.mem_image.mp h1' with ⟨_, _, hEq⟩
          have hSnd : true = false := congrArg Prod.snd hEq; cases hSnd
        · rcases Finset.mem_biUnion.mp hM' with ⟨x, hx, hxi⟩
          rw [List.mem_toFinset, Finset.mem_toList] at hx
          have hne : x ≠ i := (Finset.mem_erase.mp hx).1
          simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxi
          rcases hxi with ⟨hEq, _⟩ | ⟨_, hF⟩
          · exact hne hEq.symm
          · exact absurd hF (by decide)
      have hMulR := GenInvTNEq.genInv_mul_right (inc := thetaMArmInc m) (Prem := Prem)
        (R := {(i, false)}) (C := {(i, true)}) (S₁ := {(i, false)}) (S₂ := {(i, true)})
        (by simp) (by simp) (by simp) (by simp) hVDisjR hVDisjR
        (.cast (by ext l; simp [armLegs]) (armExpr m i (s i)))
        (.cast (by ext l; simp [armLegs]) (armExpr m i (j i)))
        (.cast (by ext l; simp [armLegs]) (armExpr m i w))
        vExpr
      have hSumR := GenInvTNEq.genInv_sumOut_right (inc := thetaMArmInc m) (Prem := Prem)
        (R := {(i, false)}) (C := {(i, true)}) (S₁ := {(i, false)})
        (S₂ := {(i, true)} ∪ ((thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs) \ Wrest))
        (by simp) (by simp)
        (Finset.disjoint_union_right.mpr ⟨by simp, hVDisjR⟩)
        (Finset.disjoint_union_right.mpr ⟨by simp, hVDisjR⟩)
        Wi (by simp [Wi]) (by simp [Wi])
        (.cast (by ext l; simp [armLegs]) (armExpr m i (s i)))
        (.cast (by ext l; simp [armLegs]) (armExpr m i (j i)))
        (.cast (Finset.union_assoc _ _ _)
          (.mul (.cast (by ext l; simp [armLegs]) (armExpr m i w)) vExpr))
      have hS2Eq : ({(i, true)} ∪ ((thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs) \ Wrest)) \ Wi =
          sinkBdry M \ {(i, false)} := by
        ext ⟨x, b⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq, Finset.mem_biUnion,
          List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry, Wrest, Wi, M', Finset.mem_erase]
        cases b <;> by_cases hx : x ∈ M <;> by_cases hxi : x = i <;> simp [hx, hxi, hiM]
      have hBridge : GenInvTNEq (thetaMArmInc m) Prem (S := sinkBdry M)
          (.cast (by
            ext ⟨x, b⟩
            simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq, Finset.mem_biUnion,
              List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry, Wrest, Wi, M', Finset.mem_erase]
            cases b <;> by_cases hx : x ∈ M <;> by_cases hxi : x = i <;> simp [hx, hxi, hiM])
            (.sumOut Wi (.mul (axisDecorExpr m i (s i) (j i) w) vExpr)))
          (.cast (by
            ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hl : l = (i, false)
            · subst hl; simp [sinkBdry, hiM]
            · simp [hl])
            (.genInvContr (R := {(i, false)}) (C := {(i, true)})
              (S₁ := {(i, false)}) (S₂ := sinkBdry M \ {(i, false)})
              (by simp) (by simp) (by simp) (by simp)
              (.cast (by ext l; simp [armLegs]) (armExpr m i (s i)))
              (.cast (by ext l; simp [armLegs]) (armExpr m i (j i)))
              (.cast (by
                ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
                by_cases hl : l = (i, false)
                · subst hl; simp [sinkBdry, hiM]
                · simp [hl]) (rightBlockExpr M rest s j w)))) := by
        unfold axisDecorExpr
        have b1 := (GenInvTNEq.mul_cast_left (show ({(i, false)} : Finset (Fin m × Bool)) ∪ {(i, true)} = armLegs i by ext l; simp [armLegs])
          _ vExpr).trans (.cast_congr _ hMulR) |>.trans (.cast_cast _ _ _)
        have b2 := ((GenInvTNEq.sumOut_congr Wi b1).trans (.sumOut_cast _ Wi _)).trans
          ((GenInvTNEq.cast_congr _ hSumR).trans (.cast_cast _ _ _))
        have hS2OldDisj : Disjoint {(i, false)} (({(i, true)} ∪ (thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs) \ Wrest) \ Wi) :=
          Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨by simp, hVDisjR⟩)
        have hArmEq : armLegs i = ({(i, false)} : Finset (Fin m × Bool)) ∪ {(i, true)} := by ext l; simp [armLegs]
        let flankR : TNExpr (thetaMArmInc m)
            ({(i, false)} ∪ (({(i, true)} ∪ (thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs) \ Wrest) \ Wi)) :=
          .cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (show Disjoint {(i, false)} Wi by simp [Wi])])
            (.sumOut Wi (.cast (Finset.union_assoc {(i, false)} {(i, true)} ((thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs) \ Wrest))
              (.mul (.cast hArmEq (armExpr m i w)) vExpr)))
        have b3 := genInvContr_cast_S2 (inc := thetaMArmInc m) (Prem := Prem)
          (R := {(i, false)}) (C := {(i, true)}) (S₁ := {(i, false)}) (T := sinkBdry M) hS2Eq
          (by simp) (by simp) hS2OldDisj hS2OldDisj (by simp) (by simp)
          (by rw [hS2Eq]; ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
              by_cases hl : l = (i, false)
              · subst hl; simp [sinkBdry, hiM]
              · simp [hl])
          (by ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
              by_cases hl : l = (i, false)
              · subst hl; simp [sinkBdry, hiM]
              · simp [hl])
          (.cast hArmEq (armExpr m i (s i)))
          (.cast hArmEq (armExpr m i (j i)))
          flankR
        have hSumEq : (armLegs i ∪ (thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs) \ Wrest) \ Wi = sinkBdry M := by
          rw [hArmEq, Finset.union_assoc, Finset.union_sdiff_distrib,
            Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.mpr (by intro h; cases h)), hS2Eq]
          ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          by_cases hl : l = (i, false)
          · subst hl; simp [sinkBdry, hiM]
          · simp [hl]
        have bArg : GenInvTNEq (thetaMArmInc m) Prem
            (.cast (by rw [hS2Eq]) flankR)
            (.cast (by
              ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
              by_cases hl : l = (i, false)
              · subst hl; simp [sinkBdry, hiM]
              · simp [hl]) (rightBlockExpr M rest s j w)) := by
          dsimp only [flankR]
          have c1 : GenInvTNEq (thetaMArmInc m) Prem
              (.sumOut Wi (.cast (Finset.union_assoc {(i, false)} {(i, true)} ((thetaMArmInc m 1 ∪ M'.toList.toFinset.biUnion armLegs) \ Wrest))
                (.mul (.cast hArmEq (armExpr m i w)) vExpr)))
              (.cast (by rw [← Finset.union_assoc, ← hArmEq])
                (.sumOut Wi (.mul (armExpr m i w) vExpr))) :=
            ((GenInvTNEq.sumOut_cast _ Wi _).trans
              (.cast_congr _ ((GenInvTNEq.sumOut_congr Wi (.mul_cast_left _ _ vExpr)).trans
                (.sumOut_cast _ Wi _)))).trans (.cast_cast _ _ _)
          have c2 : GenInvTNEq (thetaMArmInc m) Prem
              (.cast hSumEq (.sumOut Wi (.mul (armExpr m i w) vExpr)))
              (rightBlockExpr M rest s j w) := by
            unfold rightBlockExpr
            simpa only [hiSpec1, armSpecExpr] using hF1.symm
          exact ((GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ c1).trans (.cast_cast _ _ _))).trans
            ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ c2))
        exact ((GenInvTNEq.cast_congr _ b2).trans (.cast_cast _ _ _)).trans
          (b3.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) bArg)))
      have hFinal : GenInvTNEq (thetaMArmInc m) Prem
          (rightBlockExpr M (i :: rest) s j w)
          (.cast (by
            ext ⟨x, b⟩
            simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq, Finset.mem_biUnion,
              List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry, Wrest, Wi, M', Finset.mem_erase]
            cases b <;> by_cases hx : x ∈ M <;> by_cases hxi : x = i <;> simp [hx, hxi, hiM])
            (.sumOut Wi (.mul (axisDecorExpr m i (s i) (j i) w) vExpr))) := by
        unfold rightBlockExpr
        simpa only [hiSpec2, armSpecExpr] using hF2
      exact hInner.trans (hBridge.symm.trans hFinal.symm)

/-- Helper: isolate `leftBlockExpr U ds s j k` inside `thetaStateExpr m s w spec`. -/
private lemma thetaStateExpr_factor_source {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (ds : List (Fin m)) (s w : Bool) (j k : Fin m → Bool)
    (spec : Fin m → ArmSpec)
    (hOnU : ∀ i ∈ U, spec i = leftArmSpec ds s j k i) :
    GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s w spec)
      (.cast (by
        ext ⟨i, b⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, sourceBdry, thetaMArmInc_one_eq, Finset.mem_biUnion,
          List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finset.notMem_empty, iff_false]
        cases b <;> by_cases hi : i ∈ U <;> simp [hi])
        (.sumOut (Finset.univ \ U.image (fun i => (i, false)))
          (.mul (leftBlockExpr U ds s j k)
            (.mul (.factor 1 w)
              (exprListProd armLegs (fun i => armSpecExpr m i (spec i)) (Finset.univ \ U).toList))))) := by
  let Uc := (Finset.univ : Finset (Fin m)) \ U
  have hPerm : (List.finRange m).Perm (U.toList ++ Uc.toList) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).mpr fun i => ?_
    · rw [List.nodup_append]
      refine ⟨Finset.nodup_toList U, Finset.nodup_toList Uc, fun a ha b hb hEq => ?_⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (hEq ▸ Finset.mem_toList.mp ha)
    · simp only [List.mem_finRange, List.mem_append, Finset.mem_toList, Uc, Finset.mem_sdiff,
        Finset.mem_univ, true_and, true_iff]
      tauto
  let Wu : Finset (Fin m × Bool) := U.image (fun i => (i, false))
  let Wrest : Finset (Fin m × Bool) := Finset.univ \ Wu
  have hWunion : Wu ∪ Wrest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hDisjOut : Disjoint (thetaMArmInc m 1 ∪ Uc.toList.toFinset.biUnion armLegs) Wu := by
    rw [Finset.disjoint_left]
    intro l hl hw
    rcases Finset.mem_image.mp hw with ⟨i, hiU, rfl⟩
    rcases Finset.mem_union.mp hl with h1 | hUc
    · rw [thetaMArmInc_one_eq] at h1
      rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩
      have hSnd : true = false := congrArg Prod.snd hEq; cases hSnd
    · rcases Finset.mem_biUnion.mp hUc with ⟨x, hx, hxi⟩
      rw [List.mem_toFinset, Finset.mem_toList] at hx
      have hxNot : x ∉ U := (Finset.mem_sdiff.mp hx).2
      simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxi
      rcases hxi with ⟨hEq, _⟩ | ⟨_, hF⟩
      · exact hxNot (hEq ▸ hiU)
      · exact absurd hF (by decide)
  -- Reorder product inside `thetaStateExpr` to `(.mul (.mul (.factor 0 s) prodU) (.mul (.factor 1 w) prodUc))`
  let prodU := exprListProd armLegs (fun i => armSpecExpr m i (leftArmSpec ds s j k i)) U.toList
  let prodUc := exprListProd armLegs (fun i => armSpecExpr m i (spec i)) Uc.toList
  have hReord : GenInvTNEq (thetaMArmInc m) Prem
      (.mul (.factor 0 s)
        (.mul (.factor 1 w)
          (exprListProd armLegs (fun i => armSpecExpr m i (spec i)) (List.finRange m))))
      (.cast (by
        ext ⟨i, c⟩
        simp only [Finset.mem_union, thetaMArmInc_zero_eq, thetaMArmInc_one_eq, Finset.mem_biUnion,
          List.mem_toFinset, List.mem_finRange, true_and, armLegs, Finset.mem_image, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        cases c <;> simp)
        (.mul (.mul (.factor 0 s) prodU) (.mul (.factor 1 w) prodUc))) := by
    have a1 := (exprListProd_perm (inc := thetaMArmInc m) (Prem := Prem)
        (fun i => armSpecExpr m i (spec i)) hPerm).trans
      ((GenInvTNEq.cast_congr _ (exprListProd_append _ U.toList Uc.toList)).trans (.cast_cast _ _ _))
    have a1' := a1.trans (.cast_congr _ (.mul_congr
      (exprListProd_congr U.toList (fun i hi => by rw [hOnU i (Finset.mem_toList.mp hi)]; exact .refl _))
      (.refl _)))
    have a2 := (GenInvTNEq.mul_congr (.refl (.factor 1 w)) a1').trans (.mul_cast_right _ _ _)
    have a3 := GenInvTNEq.mul_swap_left (inc := thetaMArmInc m) (Prem := Prem)
      (.factor 1 w) prodU prodUc
    have a4 := (GenInvTNEq.mul_congr (.refl (.factor 0 s))
        (a2.trans ((GenInvTNEq.cast_congr _ a3).trans (.cast_cast _ _ _)))).trans
      (.mul_cast_right _ _ _)
    have a5 := GenInvTNEq.mul_assoc_symm (inc := thetaMArmInc m) (Prem := Prem)
      (.factor 0 s) prodU (.mul (.factor 1 w) prodUc)
    exact a4.trans ((GenInvTNEq.cast_congr _ a5).trans (.cast_cast _ _ _))
  unfold thetaStateExpr leftBlockExpr
  have s3 := GenInvTNEq.sumOut_split (inc := thetaMArmInc m) (Prem := Prem) Wu Wrest
    (.mul (.mul (.factor 0 s) prodU) (.mul (.factor 1 w) prodUc))
  have s4 := GenInvTNEq.sumOut_mul_pull_right (inc := thetaMArmInc m) (Prem := Prem)
    Wu hDisjOut (.mul (.factor 0 s) prodU) (.mul (.factor 1 w) prodUc)
  have s5 := (GenInvTNEq.sumOut_congr Wrest s4).trans (.sumOut_cast _ Wrest _)
  have hLeftCast : (thetaMArmInc m 0 ∪ U.toList.toFinset.biUnion armLegs) \ Wu = sourceBdry U := by
    ext ⟨i, b⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq, Finset.mem_biUnion,
      List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, Wu]
    cases b <;> by_cases hi : i ∈ U <;> simp [hi]
  have s6 : GenInvTNEq (thetaMArmInc m) Prem
      (.sumOut Wrest (.mul (.sumOut Wu (.mul (.factor 0 s) prodU)) (.mul (.factor 1 w) prodUc)))
      (.cast (by rw [hLeftCast]) (.sumOut Wrest
        (.mul (.cast hLeftCast (.sumOut Wu (.mul (.factor 0 s) prodU))) (.mul (.factor 1 w) prodUc)))) := by
    have mL := GenInvTNEq.mul_cast_left (inc := thetaMArmInc m) (Prem := Prem) hLeftCast
      (.sumOut Wu (.mul (.factor 0 s) prodU)) (.mul (.factor 1 w) prodUc)
    exact ((GenInvTNEq.sumOut_congr Wrest (GenInvTNEq.cast_move_right _ mL.symm)).trans
      (.sumOut_cast _ Wrest _))
  have hEmptyCast : ((thetaMArmInc m 0 ∪ U.toList.toFinset.biUnion armLegs) ∪
      (thetaMArmInc m 1 ∪ Uc.toList.toFinset.biUnion armLegs)) \ (Wu ∪ Wrest) = ∅ := by
    rw [hWunion]; ext l; simp
  exact (((GenInvTNEq.cast_congr _ (.sumOut_congr _ hReord)).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
    ((sumOut_cast_set hWunion.symm _ hEmptyCast _).trans ((GenInvTNEq.cast_congr hEmptyCast
    (s3.trans ((GenInvTNEq.cast_congr _ (s5.trans ((GenInvTNEq.cast_congr _ s6).trans
      (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))))

/-- Helper: isolate `rightBlockExpr M ds s j w` inside `thetaStateExpr m s0 w spec`. -/
private lemma thetaStateExpr_factor_sink {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (M : Finset (Fin m)) (ds : List (Fin m)) (s0 w : Bool) (s j : Fin m → Bool)
    (spec : Fin m → ArmSpec)
    (hOnM : ∀ i ∈ M, spec i = rightArmSpec ds s j w i) :
    GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s0 w spec)
      (.cast (by
        ext ⟨i, b⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, sinkBdry, thetaMArmInc_zero_eq, Finset.mem_biUnion,
          List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finset.notMem_empty, iff_false]
        cases b <;> by_cases hi : i ∈ M <;> simp [hi])
        (.sumOut (Finset.univ \ M.image (fun i => (i, true)))
          (.mul (rightBlockExpr M ds s j w)
            (.mul (.factor 0 s0)
              (exprListProd armLegs (fun i => armSpecExpr m i (spec i)) (Finset.univ \ M).toList))))) := by
  let Mc := (Finset.univ : Finset (Fin m)) \ M
  have hPerm : (List.finRange m).Perm (M.toList ++ Mc.toList) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).mpr fun i => ?_
    · rw [List.nodup_append]
      refine ⟨Finset.nodup_toList M, Finset.nodup_toList Mc, fun a ha b hb hEq => ?_⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (hEq ▸ Finset.mem_toList.mp ha)
    · simp only [List.mem_finRange, List.mem_append, Finset.mem_toList, Mc, Finset.mem_sdiff,
        Finset.mem_univ, true_and, true_iff]
      tauto
  let Wm : Finset (Fin m × Bool) := M.image (fun i => (i, true))
  let Wrest : Finset (Fin m × Bool) := Finset.univ \ Wm
  have hWunion : Wm ∪ Wrest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hDisjOut : Disjoint (thetaMArmInc m 0 ∪ Mc.toList.toFinset.biUnion armLegs) Wm := by
    rw [Finset.disjoint_left]
    intro l hl hw
    rcases Finset.mem_image.mp hw with ⟨i, hiM, rfl⟩
    rcases Finset.mem_union.mp hl with h0 | hMc
    · rw [thetaMArmInc_zero_eq] at h0
      rcases Finset.mem_image.mp h0 with ⟨_, _, hEq⟩
      have hSnd : false = true := congrArg Prod.snd hEq; cases hSnd
    · rcases Finset.mem_biUnion.mp hMc with ⟨x, hx, hxi⟩
      rw [List.mem_toFinset, Finset.mem_toList] at hx
      have hxNot : x ∉ M := (Finset.mem_sdiff.mp hx).2
      simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxi
      rcases hxi with ⟨_, hF⟩ | ⟨hEq, _⟩
      · exact absurd hF (by decide)
      · exact hxNot (hEq ▸ hiM)
  let prodM := exprListProd armLegs (fun i => armSpecExpr m i (rightArmSpec ds s j w i)) M.toList
  let prodMc := exprListProd armLegs (fun i => armSpecExpr m i (spec i)) Mc.toList
  have hReord : GenInvTNEq (thetaMArmInc m) Prem
      (.mul (.factor 0 s0)
        (.mul (.factor 1 w)
          (exprListProd armLegs (fun i => armSpecExpr m i (spec i)) (List.finRange m))))
      (.cast (by
        ext ⟨i, c⟩
        simp only [Finset.mem_union, thetaMArmInc_zero_eq, thetaMArmInc_one_eq, Finset.mem_biUnion,
          List.mem_toFinset, List.mem_finRange, true_and, armLegs, Finset.mem_image, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        cases c <;> simp)
        (.mul (.mul (.factor 1 w) prodM) (.mul (.factor 0 s0) prodMc))) := by
    have a1 := (exprListProd_perm (inc := thetaMArmInc m) (Prem := Prem)
        (fun i => armSpecExpr m i (spec i)) hPerm).trans
      ((GenInvTNEq.cast_congr _ (exprListProd_append _ M.toList Mc.toList)).trans (.cast_cast _ _ _))
    have a1' := a1.trans (.cast_congr _ (.mul_congr
      (exprListProd_congr M.toList (fun i hi => by rw [hOnM i (Finset.mem_toList.mp hi)]; exact .refl _))
      (.refl _)))
    have a2 := (GenInvTNEq.mul_congr (.refl (.factor 1 w)) a1').trans (.mul_cast_right _ _ _)
    have a3 := GenInvTNEq.mul_assoc_symm (inc := thetaMArmInc m) (Prem := Prem)
      (.factor 1 w) prodM prodMc
    have a4 := (GenInvTNEq.mul_congr (.refl (.factor 0 s0))
        (a2.trans ((GenInvTNEq.cast_congr _ a3).trans (.cast_cast _ _ _)))).trans
      (.mul_cast_right _ _ _)
    have a5 := GenInvTNEq.mul_swap_left (inc := thetaMArmInc m) (Prem := Prem)
      (.factor 0 s0) (.mul (.factor 1 w) prodM) prodMc
    exact a4.trans ((GenInvTNEq.cast_congr _ a5).trans (.cast_cast _ _ _))
  unfold thetaStateExpr rightBlockExpr
  have s3 := GenInvTNEq.sumOut_split (inc := thetaMArmInc m) (Prem := Prem) Wm Wrest
    (.mul (.mul (.factor 1 w) prodM) (.mul (.factor 0 s0) prodMc))
  have s4 := GenInvTNEq.sumOut_mul_pull_right (inc := thetaMArmInc m) (Prem := Prem)
    Wm hDisjOut (.mul (.factor 1 w) prodM) (.mul (.factor 0 s0) prodMc)
  have s5 := (GenInvTNEq.sumOut_congr Wrest s4).trans (.sumOut_cast _ Wrest _)
  have hRightCast : (thetaMArmInc m 1 ∪ M.toList.toFinset.biUnion armLegs) \ Wm = sinkBdry M := by
    ext ⟨i, b⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq, Finset.mem_biUnion,
      List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry, Wm]
    cases b <;> by_cases hi : i ∈ M <;> simp [hi]
  have s6 : GenInvTNEq (thetaMArmInc m) Prem
      (.sumOut Wrest (.mul (.sumOut Wm (.mul (.factor 1 w) prodM)) (.mul (.factor 0 s0) prodMc)))
      (.cast (by rw [hRightCast]) (.sumOut Wrest
        (.mul (.cast hRightCast (.sumOut Wm (.mul (.factor 1 w) prodM))) (.mul (.factor 0 s0) prodMc)))) := by
    have mL := GenInvTNEq.mul_cast_left (inc := thetaMArmInc m) (Prem := Prem) hRightCast
      (.sumOut Wm (.mul (.factor 1 w) prodM)) (.mul (.factor 0 s0) prodMc)
    exact ((GenInvTNEq.sumOut_congr Wrest (GenInvTNEq.cast_move_right _ mL.symm)).trans
      (.sumOut_cast _ Wrest _))
  have hEmptyCast : ((thetaMArmInc m 1 ∪ M.toList.toFinset.biUnion armLegs) ∪
      (thetaMArmInc m 0 ∪ Mc.toList.toFinset.biUnion armLegs)) \ (Wm ∪ Wrest) = ∅ := by
    rw [hWunion]; ext l; simp
  exact (((GenInvTNEq.cast_congr _ (.sumOut_congr _ hReord)).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
    ((sumOut_cast_set hWunion.symm _ hEmptyCast _).trans ((GenInvTNEq.cast_congr hEmptyCast
    (s3.trans ((GenInvTNEq.cast_congr _ (s5.trans ((GenInvTNEq.cast_congr _ s6).trans
      (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))))

/-- **Source recoloring with arbitrary decorations (`sourceRecolor_decorated`):**
Given `(sourceScope U, sourceBdry U) ∈ Prem`, recolor the source hub and all source leaves on `U`
simultaneously from `s₁` to `s₂`, keeping all decorations and all off-`U` arms fixed! -/
theorem sourceRecolor_decorated {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (hPremU : (sourceScope U, sourceBdry U) ∈ Prem)
    (ds : List (Fin m)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ U)
    (s₁ s₂ w : Bool) (j k : Fin m → Bool) (spec₁ spec₂ : Fin m → ArmSpec)
    (hOn1 : ∀ i ∈ U, spec₁ i = leftArmSpec ds s₁ j k i)
    (hOn2 : ∀ i ∈ U, spec₂ i = leftArmSpec ds s₂ j k i)
    (hOff : ∀ i ∉ U, spec₁ i = spec₂ i) :
    GenInvTNEq (thetaMArmInc m) Prem (thetaStateExpr m s₁ w spec₁) (thetaStateExpr m s₂ w spec₂) := by
  have hSwapSub : GenInvTNEq (thetaMArmInc m) Prem
      (subExpr (thetaMArmInc m) (sourceScope U) (sourceBdry U) (sourceBdry_subset_biUnion U) s₁)
      (subExpr (thetaMArmInc m) (sourceScope U) (sourceBdry U) (sourceBdry_subset_biUnion U) s₂) := by
    cases s₁ <;> cases s₂
    · exact .refl _
    · exact .premiseSwap hPremU (sourceBdry_subset_biUnion U)
    · exact (GenInvTNEq.premiseSwap hPremU (sourceBdry_subset_biUnion U)).symm
    · exact .refl _
  have hBlock : GenInvTNEq (thetaMArmInc m) Prem (leftBlockExpr U ds s₁ j k) (leftBlockExpr U ds s₂ j k) :=
    (axisDecor_leftPull U s₁ j k ds hnd hMem).symm.trans
      ((leftDecorNest_congr U j k ds hMem hSwapSub).trans (axisDecor_leftPull U s₂ j k ds hnd hMem))
  have hOut : GenInvTNEq (thetaMArmInc m) Prem
      (exprListProd armLegs (fun i => armSpecExpr m i (spec₁ i)) (Finset.univ \ U).toList)
      (exprListProd armLegs (fun i => armSpecExpr m i (spec₂ i)) (Finset.univ \ U).toList) :=
    exprListProd_congr _ (fun i hi => by
      rw [hOff i (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2]; exact .refl _)
  exact (thetaStateExpr_factor_source U ds s₁ w j k spec₁ hOn1).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hBlock (.mul_congr (.refl _) hOut)))).trans
      (thetaStateExpr_factor_source U ds s₂ w j k spec₂ hOn2).symm)

/-- **Sink recoloring with arbitrary decorations (`sinkRecolor_decorated`):**
Given `(sinkScope M, sinkBdry M) ∈ Prem`, recolor the sink hub and all sink leaves on `M`
simultaneously from `w₁` to `w₂`, keeping all decorations and all off-`M` arms fixed! -/
theorem sinkRecolor_decorated {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (M : Finset (Fin m)) (hPremM : (sinkScope M, sinkBdry M) ∈ Prem)
    (ds : List (Fin m)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ M)
    (s0 w₁ w₂ : Bool) (s j : Fin m → Bool) (spec₁ spec₂ : Fin m → ArmSpec)
    (hOn1 : ∀ i ∈ M, spec₁ i = rightArmSpec ds s j w₁ i)
    (hOn2 : ∀ i ∈ M, spec₂ i = rightArmSpec ds s j w₂ i)
    (hOff : ∀ i ∉ M, spec₁ i = spec₂ i) :
    GenInvTNEq (thetaMArmInc m) Prem (thetaStateExpr m s0 w₁ spec₁) (thetaStateExpr m s0 w₂ spec₂) := by
  have hSwapSub : GenInvTNEq (thetaMArmInc m) Prem
      (subExpr (thetaMArmInc m) (sinkScope M) (sinkBdry M) (sinkBdry_subset_biUnion M) w₁)
      (subExpr (thetaMArmInc m) (sinkScope M) (sinkBdry M) (sinkBdry_subset_biUnion M) w₂) := by
    cases w₁ <;> cases w₂
    · exact .refl _
    · exact .premiseSwap hPremM (sinkBdry_subset_biUnion M)
    · exact (GenInvTNEq.premiseSwap hPremM (sinkBdry_subset_biUnion M)).symm
    · exact .refl _
  have hBlock : GenInvTNEq (thetaMArmInc m) Prem (rightBlockExpr M ds s j w₁) (rightBlockExpr M ds s j w₂) :=
    (axisDecor_rightPull M s j w₁ ds hnd hMem).symm.trans
      ((rightDecorNest_congr M s j ds hMem hSwapSub).trans (axisDecor_rightPull M s j w₂ ds hnd hMem))
  have hOut : GenInvTNEq (thetaMArmInc m) Prem
      (exprListProd armLegs (fun i => armSpecExpr m i (spec₁ i)) (Finset.univ \ M).toList)
      (exprListProd armLegs (fun i => armSpecExpr m i (spec₂ i)) (Finset.univ \ M).toList) :=
    exprListProd_congr _ (fun i hi => by
      rw [hOff i (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2]; exact .refl _)
  exact (thetaStateExpr_factor_sink M ds s0 w₁ s j spec₁ hOn1).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hBlock (.mul_congr (.refl _) hOut)))).trans
      (thetaStateExpr_factor_sink M ds s0 w₂ s j spec₂ hOn2).symm)

/-- **`middleProjector_of_commonSource` (`16a.md` §1):**
Given a common source mask `U`, insert (or remove by `.symm`) a middle projector `.decor s p p`
at any plain arm `i₀ ∈ U` while any subset `ds ⊆ U` (with `i₀ ∉ ds`) is simultaneously decorated! -/
theorem middleProjector_of_commonSource {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (hPremU : (sourceScope U, sourceBdry U) ∈ Prem)
    (i₀ : Fin m) (hi₀U : i₀ ∈ U)
    (ds : List (Fin m)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ U) (hi₀Not : i₀ ∉ ds)
    (s p w : Bool) (j k : Fin m → Bool) (spec : Fin m → ArmSpec)
    (hOnU : ∀ i ∈ U, spec i = leftArmSpec ds s j k i) :
    GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s w spec)
      (thetaStateExpr m s w (Function.update spec i₀ (.decor s p p))) := by
  let specMid1 : Fin m → ArmSpec := fun i => if i ∈ U then leftArmSpec ds p j k i else spec i
  let j' : Fin m → Bool := Function.update j i₀ p
  let k' : Fin m → Bool := Function.update k i₀ p
  let specMid2 : Fin m → ArmSpec := fun i => if i ∈ U then leftArmSpec (i₀ :: ds) p j' k' i else spec i
  -- Step 1: Recolor source `s → p` on `U` with decorations `ds`.
  have h1 : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s w spec) (thetaStateExpr m p w specMid1) :=
    sourceRecolor_decorated U hPremU ds hnd hMem s p w j k spec specMid1
      hOnU (fun i hi => by simp [specMid1, hi]) (fun i hi => by simp [specMid1, hi])
  -- Step 2: At arm `i₀`, insert `A_{i₀}^p = A_{i₀}^p J_{i₀}^p A_{i₀}^p` via `genInv_self`.
  have h2 : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m p w specMid1) (thetaStateExpr m p w specMid2) := by
    apply thetaStateExpr_congr
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [specMid1, specMid2, hi₀U, ↓reduceIte, leftArmSpec, hi₀Not, List.mem_cons_self,
        j', k', Function.update_self, armSpecExpr]
      exact (axisDecorExpr_self i p).symm
    · by_cases hiU : i ∈ U
      · simp only [specMid1, specMid2, hiU, ↓reduceIte, leftArmSpec, List.mem_cons, hi, false_or,
          j', k', Function.update_of_ne hi]
        exact .refl _
      · simp only [specMid1, specMid2, hiU, ↓reduceIte]; exact .refl _
  -- Step 3: Recolor source `p → s` on `U` with decorations `i₀ :: ds`.
  have hnd' : (i₀ :: ds).Nodup := List.nodup_cons.mpr ⟨hi₀Not, hnd⟩
  have hMem' : ∀ i ∈ i₀ :: ds, i ∈ U := fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact hi₀U
    · exact hMem i hi'
  have h3 : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m p w specMid2) (thetaStateExpr m s w (Function.update spec i₀ (.decor s p p))) :=
    sourceRecolor_decorated U hPremU (i₀ :: ds) hnd' hMem' p s w j' k' specMid2 _
      (fun i hi => by simp [specMid2, hi])
      (fun i hi => by
        by_cases hEq : i = i₀
        · subst hEq; simp [leftArmSpec, j', k']
        · rw [Function.update_of_ne hEq, hOnU i hi]
          simp [leftArmSpec, hEq, j', k'])
      (fun i hi => by
        have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀U)
        simp [specMid2, hi, Function.update_of_ne hne])
  exact h1.trans (h2.trans h3)

/-- Canonical `ArmSpec` assigned to a tall-grid position `p : TallGrid U` and source color `s`. -/
def tallArmSpec {m : ℕ} {U : Finset (Fin m)} (s : Bool) (p : TallGrid U) (i : Fin m) : ArmSpec :=
  if _h : i ∈ U then
    match (p i).val with
    | 0 => .decor s true false
    | 1 => .plain s
    | _ => .decor s false true
  else
    .plain (decide ((p i).val = 1))

/-- **`tallEdge_oneSinkSwap` (`16a.md` §1):**
Any forward tall-grid edge `(false, p) → (true, q)` at sink mask `M` compiles in pure fixed-leg
`GenInvTNEq` using middle-projector insertion on `{i ∈ M ∩ U | p i = 1}`, one exact `sinkScope M`
swap via `sinkRecolor_decorated`, and middle-projector removal on `{i ∈ M ∩ U | p i = 0}`! -/
theorem tallEdge_oneSinkSwap {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U M : Finset (Fin m))
    (hPremU : (sourceScope U, sourceBdry U) ∈ Prem)
    (hPremM : (sinkScope M, sinkBdry M) ∈ Prem)
    (s : Bool) (p q : TallGrid U)
    (hStep : ∀ i : Fin m, (q i).val = (p i).val + if i ∈ M then 1 else 0) :
    GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s false (tallArmSpec s p))
      (thetaStateExpr m s true (tallArmSpec s q)) := by
  -- Phase 1: Insert middle projectors `.decor s false false` on `insSet = (M ∩ U).filter (p i = 1)`.
  let insSet : Finset (Fin m) := (M ∩ U).filter (fun i => (p i).val = 1)
  let specPrep (S : Finset (Fin m)) (i : Fin m) : ArmSpec :=
    if i ∈ S then .decor s false false else tallArmSpec s p i
  have hIns : ∀ (l : List (Fin m)), l.Nodup → (∀ i ∈ l, i ∈ insSet) →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m s false (tallArmSpec s p))
        (thetaStateExpr m s false (specPrep l.toFinset)) := by
    intro l; induction l with
    | nil =>
      intro _ _
      apply thetaStateExpr_congr; intro i; simp [specPrep]; exact .refl _
    | cons a rest ih =>
      intro hnd hSub
      rw [List.nodup_cons] at hnd
      have haIns : a ∈ insSet := hSub a (List.mem_cons_self ..)
      have haMU : a ∈ M ∩ U := (Finset.mem_filter.mp haIns).1
      have haU : a ∈ U := (Finset.mem_inter.mp haMU).2
      have haP1 : (p a).val = 1 := (Finset.mem_filter.mp haIns).2
      have hPrev := ih hnd.2 (fun x hx => hSub x (List.mem_cons_of_mem a hx))
      -- Build the list `ds` of currently decorated axes in `U` (excluding `a`):
      let decSet : Finset (Fin m) := U.filter (fun i => i ∈ rest.toFinset ∨ (p i).val ≠ 1)
      let jF : Fin m → Bool := fun i =>
        if i ∈ rest.toFinset then false else if (p i).val = 0 then true else false
      let kF : Fin m → Bool := fun i =>
        if i ∈ rest.toFinset then false else if (p i).val = 0 then false else true
      have haNotDec : a ∉ decSet.toList := by
        rw [Finset.mem_toList]
        simp only [decSet, Finset.mem_filter, List.mem_toFinset, not_and, not_or, not_not]
        intro _; exact ⟨hnd.1, haP1⟩
      have hOnU : ∀ i ∈ U, specPrep rest.toFinset i = leftArmSpec decSet.toList s jF kF i := by
        intro i hiU
        by_cases hRest : i ∈ rest.toFinset
        · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨hiU, Or.inl hRest⟩)
          simp only [specPrep, leftArmSpec, hRest, hiDec, jF, kF, ↓reduceIte]
        · simp only [specPrep, hRest, ↓reduceIte, tallArmSpec, hiU, ↓reduceDIte]
          have hlt : (p i).val < 3 := by simpa [hiU] using (p i).isLt
          rcases (show (p i).val = 0 ∨ (p i).val = 1 ∨ (p i).val = 2 by omega) with h0 | h1 | h2
          · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr
              (Finset.mem_filter.mpr ⟨hiU, Or.inr (by omega)⟩)
            simp only [h0, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]
          · have hiNotDec : i ∉ decSet.toList := by
              rw [Finset.mem_toList]
              simp only [decSet, Finset.mem_filter, not_and, not_or, not_not]
              intro _; exact ⟨hRest, h1⟩
            simp only [h1, leftArmSpec, hiNotDec, ↓reduceIte]
          · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr
              (Finset.mem_filter.mpr ⟨hiU, Or.inr (by omega)⟩)
            simp only [h2, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]; rfl
      have hMid := middleProjector_of_commonSource U hPremU a haU decSet.toList (Finset.nodup_toList _)
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1) haNotDec
        s false false jF kF (specPrep rest.toFinset) hOnU
      have hUpd : GenInvTNEq (thetaMArmInc m) Prem
          (thetaStateExpr m s false (Function.update (specPrep rest.toFinset) a (.decor s false false)))
          (thetaStateExpr m s false (specPrep (a :: rest).toFinset)) := by
        apply thetaStateExpr_congr; intro i
        by_cases hEq : i = a
        · subst hEq; simp [specPrep]; exact .refl _
        · simp [specPrep, hEq]; exact .refl _
      exact hPrev.trans (hMid.trans hUpd)
  have hPhase1 : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s false (tallArmSpec s p))
      (thetaStateExpr m s false (specPrep insSet)) := by
    simpa [Finset.toList_toFinset] using hIns insSet.toList (Finset.nodup_toList _)
      (fun i hi => Finset.mem_toList.mp hi)
  -- Phase 2: Perform ONE exact sink swap on `M`!
  let remSet : Finset (Fin m) := (M ∩ U).filter (fun i => (p i).val = 0)
  let specPost (S : Finset (Fin m)) (i : Fin m) : ArmSpec :=
    if i ∈ S then .decor s true true else tallArmSpec s q i
  have hSwapM : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s false (specPrep insSet))
      (thetaStateExpr m s true (specPost remSet)) := by
    let dsM : List (Fin m) := (M ∩ U).toList
    let jM : Fin m → Bool := fun i => decide ((p i).val = 0)
    refine sinkRecolor_decorated M hPremM dsM (Finset.nodup_toList _)
      (fun i hi => (Finset.mem_inter.mp (Finset.mem_toList.mp hi)).1)
      s false true (fun _ => s) jM (specPrep insSet) (specPost remSet) ?_ ?_ ?_
    · intro i hiM
      by_cases hiU : i ∈ U
      · have hiMU : i ∈ M ∩ U := Finset.mem_inter.mpr ⟨hiM, hiU⟩
        have hds : i ∈ dsM := Finset.mem_toList.mpr hiMU
        have hqLt : (q i).val < 3 := by simpa [hiU] using (q i).isLt
        have hStepI := hStep i
        simp only [hiM, ↓reduceIte] at hStepI
        rcases (show (p i).val = 0 ∨ (p i).val = 1 by omega) with h0 | h1
        · have hiNotIns : i ∉ insSet := fun h => by have := (Finset.mem_filter.mp h).2; omega
          simp only [specPrep, hiNotIns, ↓reduceIte, tallArmSpec, hiU, ↓reduceDIte, h0, rightArmSpec, hds, jM, decide_true]
        · have hiIns : i ∈ insSet := Finset.mem_filter.mpr ⟨hiMU, h1⟩
          have hne0 : (p i).val ≠ 0 := by omega
          simp only [specPrep, hiIns, ↓reduceIte, rightArmSpec, hds, jM, hne0, decide_false]
      · have hiNotIns : i ∉ insSet := fun h => hiU (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
        have hdsNot : i ∉ dsM := fun h => hiU (Finset.mem_inter.mp (Finset.mem_toList.mp h)).2
        have hqLt : (q i).val < 2 := by simpa [hiU] using (q i).isLt
        have hStepI := hStep i; simp only [hiM, ↓reduceIte] at hStepI
        have hp0 : (p i).val = 0 := by omega
        simp [specPrep, hiNotIns, tallArmSpec, hiU, hp0, rightArmSpec, hdsNot]
    · intro i hiM
      by_cases hiU : i ∈ U
      · have hiMU : i ∈ M ∩ U := Finset.mem_inter.mpr ⟨hiM, hiU⟩
        have hds : i ∈ dsM := Finset.mem_toList.mpr hiMU
        have hqLt : (q i).val < 3 := by simpa [hiU] using (q i).isLt
        have hStepI := hStep i; simp only [hiM, ↓reduceIte] at hStepI
        rcases (show (p i).val = 0 ∨ (p i).val = 1 by omega) with h0 | h1
        · have hiRem : i ∈ remSet := Finset.mem_filter.mpr ⟨hiMU, h0⟩
          simp only [specPost, hiRem, ↓reduceIte, rightArmSpec, hds, jM, h0, decide_true]
        · have hiNotRem : i ∉ remSet := fun h => by have := (Finset.mem_filter.mp h).2; omega
          have hq2 : (q i).val = 2 := by omega
          have hne0 : (p i).val ≠ 0 := by omega
          simp only [specPost, hiNotRem, ↓reduceIte, tallArmSpec, hiU, ↓reduceDIte, hq2, rightArmSpec, hds, jM, hne0, decide_false]
      · have hiNotRem : i ∉ remSet := fun h => hiU (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
        have hdsNot : i ∉ dsM := fun h => hiU (Finset.mem_inter.mp (Finset.mem_toList.mp h)).2
        have hqLt : (q i).val < 2 := by simpa [hiU] using (q i).isLt
        have hStepI := hStep i; simp only [hiM, ↓reduceIte] at hStepI
        have hq1 : (q i).val = 1 := by omega
        simp [specPost, hiNotRem, tallArmSpec, hiU, hq1, rightArmSpec, hdsNot]
    · intro i hiNotM
      have hiNotIns : i ∉ insSet := fun h => hiNotM (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
      have hiNotRem : i ∉ remSet := fun h => hiNotM (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
      have hEqPQ : (q i).val = (p i).val := by simpa [hiNotM] using hStep i
      simp [specPrep, specPost, hiNotIns, hiNotRem, tallArmSpec, hEqPQ]
  -- Phase 3: Remove middle projectors `.decor s true true` on `remSet = (M ∩ U).filter (p i = 0)`.
  have hRem : ∀ (l : List (Fin m)), l.Nodup → (∀ i ∈ l, i ∈ remSet) →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m s true (tallArmSpec s q))
        (thetaStateExpr m s true (specPost l.toFinset)) := by
    intro l; induction l with
    | nil =>
      intro _ _
      apply thetaStateExpr_congr; intro i; simp [specPost]; exact .refl _
    | cons a rest ih =>
      intro hnd hSub
      rw [List.nodup_cons] at hnd
      have haRem : a ∈ remSet := hSub a (List.mem_cons_self ..)
      have haMU : a ∈ M ∩ U := (Finset.mem_filter.mp haRem).1
      have haM : a ∈ M := (Finset.mem_inter.mp haMU).1
      have haU : a ∈ U := (Finset.mem_inter.mp haMU).2
      have haP0 : (p a).val = 0 := (Finset.mem_filter.mp haRem).2
      have haQ1 : (q a).val = 1 := by have := hStep a; simp only [haM, ↓reduceIte] at this; omega
      have hPrev := ih hnd.2 (fun x hx => hSub x (List.mem_cons_of_mem a hx))
      let decSet : Finset (Fin m) := U.filter (fun i => i ∈ rest.toFinset ∨ (q i).val ≠ 1)
      let jF : Fin m → Bool := fun i =>
        if i ∈ rest.toFinset then true else if (q i).val = 0 then true else false
      let kF : Fin m → Bool := fun i =>
        if i ∈ rest.toFinset then true else if (q i).val = 0 then false else true
      have haNotDec : a ∉ decSet.toList := by
        rw [Finset.mem_toList]
        simp only [decSet, Finset.mem_filter, List.mem_toFinset, not_and, not_or, not_not]
        intro _; exact ⟨hnd.1, haQ1⟩
      have hOnU : ∀ i ∈ U, specPost rest.toFinset i = leftArmSpec decSet.toList s jF kF i := by
        intro i hiU
        by_cases hRest : i ∈ rest.toFinset
        · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨hiU, Or.inl hRest⟩)
          simp only [specPost, leftArmSpec, hRest, hiDec, jF, kF, ↓reduceIte]
        · simp only [specPost, hRest, ↓reduceIte, tallArmSpec, hiU, ↓reduceDIte]
          have hlt : (q i).val < 3 := by simpa [hiU] using (q i).isLt
          rcases (show (q i).val = 0 ∨ (q i).val = 1 ∨ (q i).val = 2 by omega) with h0 | h1 | h2
          · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr
              (Finset.mem_filter.mpr ⟨hiU, Or.inr (by omega)⟩)
            simp only [h0, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]
          · have hiNotDec : i ∉ decSet.toList := by
              rw [Finset.mem_toList]
              simp only [decSet, Finset.mem_filter, not_and, not_or, not_not]
              intro _; exact ⟨hRest, h1⟩
            simp only [h1, leftArmSpec, hiNotDec, ↓reduceIte]
          · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr
              (Finset.mem_filter.mpr ⟨hiU, Or.inr (by omega)⟩)
            simp only [h2, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]; rfl
      have hMid := middleProjector_of_commonSource U hPremU a haU decSet.toList (Finset.nodup_toList _)
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1) haNotDec
        s true true jF kF (specPost rest.toFinset) hOnU
      have hUpd : GenInvTNEq (thetaMArmInc m) Prem
          (thetaStateExpr m s true (Function.update (specPost rest.toFinset) a (.decor s true true)))
          (thetaStateExpr m s true (specPost (a :: rest).toFinset)) := by
        apply thetaStateExpr_congr; intro i
        by_cases hEq : i = a
        · subst hEq; simp [specPost]; exact .refl _
        · simp [specPost, hEq]; exact .refl _
      exact hPrev.trans (hMid.trans hUpd)
  have hPhase3 : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s true (specPost remSet))
      (thetaStateExpr m s true (tallArmSpec s q)) := by
    have hR := hRem remSet.toList (Finset.nodup_toList _) (fun i hi => Finset.mem_toList.mp hi)
    rw [Finset.toList_toFinset] at hR
    exact hR.symm
  exact hPhase1.trans (hSwapM.trans hPhase3)

/-- **HEADLINE THEOREM A1 (`theta_oneSource_genInvTNEq_of_tallPath`, `16a.md` §1):**
For ANY arm count `m`, ANY single source mask `U`, and ANY sink family `Sinks`,
every tall-grid path from `tallTarget U false` to `tallTarget U true` compiles into a pure
fixed-leg `GenInvTNEq` derivation on `thetaMArmInc m`! -/
theorem theta_oneSource_genInvTNEq_of_tallPath {m : ℕ}
    (U : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (hPath : Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (tallTarget U true)) :
    GenInvTNEq (thetaMArmInc m) (exactPremSet (thetaMArmInc m) (oneSourcePrem U Sinks))
      (fullExpr (thetaMArmInc m) false) (fullExpr (thetaMArmInc m) true) := by
  let Prem := exactPremSet (thetaMArmInc m) (oneSourcePrem U Sinks)
  have hPremU : (sourceScope U, sourceBdry U) ∈ Prem := by
    rw [← boundaryLegs_sourceScope U]
    exact Finset.mem_image.mpr ⟨sourceScope U, Finset.mem_insert_self _ _, rfl⟩
  have hPremM : ∀ M ∈ Sinks, (sinkScope M, sinkBdry M) ∈ Prem := fun M hM => by
    rw [← boundaryLegs_sinkScope M]
    exact Finset.mem_image.mpr ⟨sinkScope M,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hM), rfl⟩
  have hWalk : ∀ {a b : Bool × TallGrid U},
      Relation.ReflTransGen (tallSinkAdj U Sinks) a b →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false a.1 (tallArmSpec false a.2))
        (thetaStateExpr m false b.1 (tallArmSpec false b.2)) := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨hx0, hy1, M, hM, hStep⟩ | ⟨hx1, hy0, M, hM, hStep⟩
      · rcases x with ⟨wx, px⟩; rcases y with ⟨wy, py⟩
        dsimp only at hx0 hy1 hStep; subst hx0; subst hy1
        exact ih.trans (tallEdge_oneSinkSwap U M hPremU (hPremM M hM) false px py hStep)
      · rcases x with ⟨wx, px⟩; rcases y with ⟨wy, py⟩
        dsimp only at hx1 hy0 hStep; subst hx1; subst hy0
        exact ih.trans (tallEdge_oneSinkSwap U M hPremU (hPremM M hM) false py px hStep).symm
  have hStart : GenInvTNEq (thetaMArmInc m) Prem
      (fullExpr (thetaMArmInc m) false)
      (thetaStateExpr m false false (tallArmSpec false (tallTarget U false).2)) := by
    refine (thetaStateExpr_plain_eq_fullExpr false).symm.trans (thetaStateExpr_congr fun i => ?_)
    by_cases hiU : i ∈ U <;> simp [tallArmSpec, tallTarget, hiU] <;> exact .refl _
  have hMid := hWalk hPath
  -- At `tallTarget U true`, every `i ∈ U` has height `1` (`.plain false`) and every `i ∉ U` has `.plain true`.
  -- One bare `sourceScope U` recoloring flips `s : false → true` and brings us to `fullExpr true`!
  have hEndSrc : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m false true (tallArmSpec false (tallTarget U true).2))
      (thetaStateExpr m true true (fun _ => .plain true)) :=
    sourceRecolor_decorated U hPremU [] (List.nodup_nil) (fun _ h => absurd h (by simp))
      false true true (fun _ => false) (fun _ => false)
      (tallArmSpec false (tallTarget U true).2) (fun _ => .plain true)
      (fun i hiU => by simp [tallArmSpec, tallTarget, hiU, leftArmSpec])
      (fun i _ => by simp [leftArmSpec])
      (fun i hiNot => by simp [tallArmSpec, tallTarget, hiNot])
  exact hStart.trans (hMid.trans (hEndSrc.trans (thetaStateExpr_plain_eq_fullExpr true)))

/-- Complete equivalence for one-source families on `thetaMArmInc m`: over ANY field `K`,
`HyperTNEntailsK K ↔ GenInvTNEq ↔ TallGridPath`! -/
theorem theta_oneSource_entails_iff_genInvTNEq (K : Type) [Field K] {m : ℕ}
    (U : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))) :
    HyperTNEntailsK K (thetaMArmInc m) (exactPremSet (thetaMArmInc m) (oneSourcePrem U Sinks)) ↔
      GenInvTNEq (thetaMArmInc m) (exactPremSet (thetaMArmInc m) (oneSourcePrem U Sinks))
        (fullExpr (thetaMArmInc m) false) (fullExpr (thetaMArmInc m) true) :=
  ⟨fun h => theta_oneSource_genInvTNEq_of_tallPath U Sinks ((oneSource_tallGrid_entails_iff K U Sinks).mp h),
   fun h => genInvTNEq_to_hyperTNEntailsK h K⟩

/-- Hub-transpose isomorphism on `thetaMArmInc m` swapping source hub `0 ↔ 1` and `(i, false) ↔ (i, true)`. -/
def thetaMHubSwapSite (m : ℕ) : Fin (m + 2) ≃ Fin (m + 2) :=
  Equiv.swap (0 : Fin (m + 2)) (1 : Fin (m + 2))

def thetaMHubSwapLeg (m : ℕ) : (Fin m × Bool) ≃ (Fin m × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by rcases p with ⟨i, b⟩; cases b <;> rfl
  right_inv p := by rcases p with ⟨i, b⟩; cases b <;> rfl

private lemma thetaMHubSwap_inc (m : ℕ) (e : Fin (m + 2)) :
    thetaMArmInc m (thetaMHubSwapSite m e) =
      (thetaMArmInc m e).map (thetaMHubSwapLeg m).toEmbedding := by
  by_cases h0 : e = 0
  · subst h0
    have hsw : thetaMHubSwapSite m 0 = 1 := Equiv.swap_apply_left 0 1
    rw [hsw, thetaMArmInc_one_eq, thetaMArmInc_zero_eq]
    ext ⟨i, b⟩; simp [thetaMHubSwapLeg]
  · by_cases h1 : e = 1
    · subst h1
      have hsw : thetaMHubSwapSite m 1 = 0 := Equiv.swap_apply_right 0 1
      rw [hsw, thetaMArmInc_zero_eq, thetaMArmInc_one_eq]
      ext ⟨i, b⟩; simp [thetaMHubSwapLeg]
    · have hsw : thetaMHubSwapSite m e = e := Equiv.swap_apply_of_ne_of_ne h0 h1
      rw [hsw]
      have hv0 : e.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hv1 : e.val ≠ 1 := fun h => h1 (Fin.ext (by
        rw [h, Fin.val_one' (m + 2), Nat.mod_eq_of_lt (by omega)]))
      let i : Fin m := ⟨e.val - 2, by have := e.isLt; omega⟩
      have hei : e = mArmSite i := Fin.ext (by simp [mArmSite, i]; omega)
      rw [hei, thetaMArmInc_mArmSite]
      ext ⟨j, b⟩
      simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
        Equiv.toEmbedding_apply, thetaMHubSwapLeg, Equiv.coe_fn_mk, Prod.mk.injEq, Prod.exists]
      cases b <;> constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩)
        · exact ⟨i, true, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
        · cases h
      · rintro ⟨a, c, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, hc⟩
        · cases hc
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, h⟩ | ⟨rfl, _⟩)
        · cases h
        · exact ⟨i, false, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨a, c, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, hc⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · cases hc

/-- Single-sink exact-boundary premise family on `thetaMArmInc m`: dual of `oneSourcePrem`. -/
def oneSinkPrem {m : ℕ} (Sources : Finset (Finset (Fin m))) (V : Finset (Fin m)) :
    Finset (Finset (Fin (m + 2))) :=
  insert (sinkScope V) (Sources.image sourceScope)

/-- **HEADLINE THEOREM A1' (`theta_oneSink_genInvTNEq_of_tallPath`, `16a.md` §1 transpose):**
Dual tall-grid compiler for any single-sink family `(Sources, V)` on `thetaMArmInc m`. -/
theorem theta_oneSink_genInvTNEq_of_tallPath {m : ℕ}
    (Sources : Finset (Finset (Fin m))) (V : Finset (Fin m))
    (hPath : Relation.ReflTransGen (tallSinkAdj V Sources) (tallTarget V false) (tallTarget V true)) :
    GenInvTNEq (thetaMArmInc m) (exactPremSet (thetaMArmInc m) (oneSinkPrem Sources V))
      (fullExpr (thetaMArmInc m) false) (fullExpr (thetaMArmInc m) true) := by
  have h1 := theta_oneSource_genInvTNEq_of_tallPath V Sources hPath
  refine genInvTNEq_of_iso (thetaMHubSwapSite m) (thetaMHubSwapLeg m) (thetaMHubSwap_inc m) ?_ h1
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
  have hBdryMap : (boundaryLegs (thetaMArmInc m) A).map (thetaMHubSwapLeg m).toEmbedding =
      boundaryLegs (thetaMArmInc m) (A.map (thetaMHubSwapSite m).toEmbedding) := by
    ext l
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, boundaryLegs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l₀, ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩, rfl⟩
      refine ⟨⟨thetaMHubSwapSite m e₁, ⟨e₁, he₁, rfl⟩, ?_⟩,
              ⟨thetaMHubSwapSite m e₂, ?_, ?_⟩⟩
      · rw [thetaMHubSwap_inc]; exact Finset.mem_map.mpr ⟨l₀, hl₁, rfl⟩
      · rintro ⟨x, hx, hEq⟩
        exact he₂ ((thetaMHubSwapSite m).injective hEq ▸ hx)
      · rw [thetaMHubSwap_inc]; exact Finset.mem_map.mpr ⟨l₀, hl₂, rfl⟩
    · rintro ⟨⟨e₁, ⟨a₁, ha₁, rfl⟩, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      let a₂ := (thetaMHubSwapSite m).symm e₂
      have he₂' : e₂ = thetaMHubSwapSite m a₂ := ((thetaMHubSwapSite m).apply_symm_apply e₂).symm
      rw [he₂'] at he₂ hl₂
      rw [thetaMHubSwap_inc] at hl₁ hl₂
      rcases Finset.mem_map.mp hl₁ with ⟨l₀, hl₀₁, rfl⟩
      rcases Finset.mem_map.mp hl₂ with ⟨l₀', hl₀₂, hEqL⟩
      have hlEq : l₀' = l₀ := (thetaMHubSwapLeg m).injective hEqL
      subst hlEq
      refine ⟨l₀', ⟨⟨a₁, ha₁, hl₀₁⟩, ⟨a₂, fun h => he₂ ⟨a₂, h, rfl⟩, hl₀₂⟩⟩, rfl⟩
  rw [hBdryMap]
  refine Finset.mem_image.mpr ⟨A.map (thetaMHubSwapSite m).toEmbedding, ?_, rfl⟩
  have hMapArm : ∀ U : Finset (Fin m),
      (U.image mArmSite).map (thetaMHubSwapSite m).toEmbedding = U.image mArmSite := by
    intro U; ext e
    simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, Equiv.swap_apply_of_ne_of_ne (mArmSite_ne_zero i) (mArmSite_ne_one i)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨mArmSite i, ⟨i, hi, rfl⟩, Equiv.swap_apply_of_ne_of_ne (mArmSite_ne_zero i) (mArmSite_ne_one i)⟩
  simp only [oneSourcePrem, oneSinkPrem, Finset.mem_insert, Finset.mem_image] at hA ⊢
  rcases hA with rfl | ⟨U, hU, rfl⟩
  · left
    simp only [sourceScope, sinkScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]
    congr 1
  · right
    refine ⟨U, hU, ?_⟩
    simp only [sourceScope, sinkScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]
    congr 1

/-! ### A2. Adjacent Source Masks (`adjacentSource_conditionalAxisSwitch`) & Observed Midpoint Lifting -/

/-- **`adjacentSource_conditionalAxisSwitch` (`16a.md` §2):**
When BOTH `sourceScope U` and `sourceScope (insert d U)` (`d ∉ U`) belong to `Prem`,
arm `d` (held plain) can be recolored individually `c → !c` in the presence of arbitrary
tall-grid decorations on `U`, leaving `s`, `w`, and all other arms unchanged! -/
theorem adjacentSource_conditionalAxisSwitch {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (d : Fin m) (hdNotU : d ∉ U)
    (hPremU : (sourceScope U, sourceBdry U) ∈ Prem)
    (hPremUd : (sourceScope (insert d U), sourceBdry (insert d U)) ∈ Prem)
    (ds : List (Fin m)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ U)
    (s w c : Bool) (j k : Fin m → Bool) (spec : Fin m → ArmSpec)
    (hOnU : ∀ i ∈ U, spec i = leftArmSpec ds s j k i)
    (hOnD : spec d = .plain c) :
    GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s w spec)
      (thetaStateExpr m s w (Function.update spec d (.plain (!c)))) := by
  have hdNotDs : d ∉ ds := fun h => hdNotU (hMem d h)
  let spec1 : Fin m → ArmSpec := fun i => if i ∈ U then leftArmSpec ds c j k i else spec i
  let spec2 : Fin m → ArmSpec := fun i =>
    if i ∈ insert d U then leftArmSpec ds (!c) j k i else spec i
  -- Step 1: Recolor source `s → c` using bare `U`.
  have h1 : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m s w spec) (thetaStateExpr m c w spec1) :=
    sourceRecolor_decorated U hPremU ds hnd hMem s c w j k spec spec1
      hOnU (fun i hi => by simp [spec1, hi]) (fun i hi => by simp [spec1, hi])
  -- Step 2: Recolor source `c → !c` using `insert d U` with the SAME decorated list `ds` (so `d` flips `c → !c`!).
  have h2 : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m c w spec1) (thetaStateExpr m (!c) w spec2) :=
    sourceRecolor_decorated (insert d U) hPremUd ds hnd (fun i hi => Finset.mem_insert_of_mem (hMem i hi))
      c (!c) w j k spec1 spec2
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hiU
        · simp [spec1, hdNotU, hOnD, leftArmSpec, hdNotDs]
        · simp [spec1, hiU])
      (fun i hi => by simp only [spec2, hi, ↓reduceIte])
      (fun i hi => by
        have hiNotU : i ∉ U := fun h => hi (Finset.mem_insert_of_mem h)
        simp only [spec1, spec2, hi, hiNotU, ↓reduceIte])
  -- Step 3: Recolor source `!c → s` using bare `U`, restoring `s` while keeping `d` at `!c`!
  have h3 : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m (!c) w spec2)
      (thetaStateExpr m s w (Function.update spec d (.plain (!c)))) :=
    sourceRecolor_decorated U hPremU ds hnd hMem (!c) s w j k spec2 _
      (fun i hi => by simp only [spec2, Finset.mem_insert_of_mem hi, ↓reduceIte])
      (fun i hi => by
        have hne : i ≠ d := fun h => hdNotU (h ▸ hi)
        rw [Function.update_of_ne hne, hOnU i hi])
      (fun i hiNotU => by
        by_cases hid : i = d
        · subst hid
          simp [spec2, leftArmSpec, hdNotDs]
        · have hNotIns : i ∉ insert d U := by simp [hid, hiNotU]
          simp only [spec2, hNotIns, ↓reduceIte, Function.update_of_ne hid])
  exact h1.trans (h2.trans h3)

/-- Target vertex in `Bool × TallGrid U` ignoring a skipped coordinate set `S_skip` (disjoint from `U`):
coordinates in `S_skip` remain `0` in both worlds, while coordinates outside `S_skip` match `tallTarget U`. -/
def tallTargetOffSet {m : ℕ} (U S_skip : Finset (Fin m)) (world : Bool) : Bool × TallGrid U :=
  (world, fun i =>
    if i ∈ S_skip then ⟨0, by by_cases h : i ∈ U <;> simp [h]⟩
    else (tallTarget U world).2 i)

/-- General adjacent-source compilation on `thetaMArmInc m`:
if `sourceScope U` and `sourceScope (insert d U)` (`d ∉ U`) are in `Prem`, and the projected
tall-grid graph deleting `d` from every sink mask connects `tallTargetOffSet U {d} false`
to `tallTargetOffSet U {d} true`, then `fullExpr false = fullExpr true` is derivable in pure `GenInvTNEq`! -/
theorem theta_adjacentSource_genInvTNEq_of_projTallPath {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (d : Fin m) (hdNotU : d ∉ U)
    (hPremU : (sourceScope U, sourceBdry U) ∈ Prem)
    (hPremUd : (sourceScope (insert d U), sourceBdry (insert d U)) ∈ Prem)
    (Sinks : Finset (Finset (Fin m)))
    (hPremSinks : ∀ M ∈ Sinks, (sinkScope M, sinkBdry M) ∈ Prem)
    (hProjPath : Relation.ReflTransGen
      (tallSinkAdj U (Sinks.image (fun M => M.erase d)))
      (tallTargetOffSet U {d} false) (tallTargetOffSet U {d} true)) :
    GenInvTNEq (thetaMArmInc m) Prem
      (fullExpr (thetaMArmInc m) false) (fullExpr (thetaMArmInc m) true) := by
  -- Helper: set coordinate `d` in `tallArmSpec` to any desired plain color `c`!
  let setD (p : TallGrid U) (c : Bool) : Fin m → ArmSpec :=
    Function.update (tallArmSpec false p) d (.plain c)
  have hFlipD : ∀ (w : Bool) (p : TallGrid U) (c₁ c₂ : Bool),
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false w (setD p c₁))
        (thetaStateExpr m false w (setD p c₂)) := by
    intro w p c₁ c₂
    by_cases hEq : c₁ = c₂
    · subst hEq; exact .refl _
    · have hc2 : c₂ = !c₁ := by cases c₁ <;> cases c₂ <;> simp_all
      subst hc2
      let decSet : Finset (Fin m) := U.filter (fun i => (p i).val ≠ 1)
      let jF : Fin m → Bool := fun i => decide ((p i).val = 0)
      let kF : Fin m → Bool := fun i => decide ((p i).val ≠ 0)
      have hOnU : ∀ i ∈ U, setD p c₁ i = leftArmSpec decSet.toList false jF kF i := by
        intro i hiU
        have hne : i ≠ d := fun h => hdNotU (h ▸ hiU)
        rw [show setD p c₁ i = tallArmSpec false p i from Function.update_of_ne hne _ _]
        simp only [tallArmSpec, hiU, ↓reduceDIte]
        have hlt : (p i).val < 3 := by simpa [hiU] using (p i).isLt
        rcases (show (p i).val = 0 ∨ (p i).val = 1 ∨ (p i).val = 2 by omega) with h0 | h1 | h2
        · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiU, by omega⟩)
          simp only [h0, leftArmSpec, hiDec, jF, kF, ↓reduceIte]; rfl
        · have hiNot : i ∉ decSet.toList := by
            rw [Finset.mem_toList]
            simp only [decSet, Finset.mem_filter, not_and, not_not]
            intro _; exact h1
          simp only [h1, leftArmSpec, hiNot, ↓reduceIte]
        · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiU, by omega⟩)
          simp only [h2, leftArmSpec, hiDec, jF, kF, ↓reduceIte]; rfl
      have hSw := adjacentSource_conditionalAxisSwitch U d hdNotU hPremU hPremUd
        decSet.toList (Finset.nodup_toList _) (fun i hi => (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1)
        false w c₁ jF kF (setD p c₁) hOnU (by simp [setD])
      exact hSw.trans (thetaStateExpr_congr fun i => by
        by_cases hEq : i = d
        · subst hEq; simp [setD]; exact .refl _
        · simp [setD, Function.update_of_ne hEq]; exact .refl _)
  -- One forward step along a projected sink mask `M.erase d` (from `M ∈ Sinks`):
  have hFwd : ∀ (M : Finset (Fin m)) (hM : M ∈ Sinks) (p q : TallGrid U),
      (∀ i : Fin m, (q i).val = (p i).val + if i ∈ M.erase d then 1 else 0) →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false false (setD p false))
        (thetaStateExpr m false true (setD q false)) := by
    intro M hM p q hStep
    -- Build `p'` and `q'` that match `p, q` off `d` and have `p' d = 0`, `q' d = (if d ∈ M then 1 else 0)`!
    let p' : TallGrid U := fun i =>
      if h : i = d then ⟨0, by simp [h ▸ hdNotU]⟩ else p i
    let q' : TallGrid U := fun i =>
      if h : i = d then ⟨if d ∈ M then 1 else 0, by by_cases hdM : d ∈ M <;> simp [h ▸ hdNotU, hdM]⟩
      else q i
    have hStep' : ∀ i : Fin m, (q' i).val = (p' i).val + if i ∈ M then 1 else 0 := by
      intro i
      by_cases hid : i = d
      · subst hid; by_cases hdM : i ∈ M <;> simp [p', q', hdM]
      · have hMem : i ∈ M.erase d ↔ i ∈ M := by simp [hid]
        simpa [p', q', hid, hMem] using hStep i
    have hEqP : GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false false (setD p false))
        (thetaStateExpr m false false (tallArmSpec false p')) := by
      apply thetaStateExpr_congr; intro i
      by_cases hid : i = d
      · subst hid; simp [setD, tallArmSpec, hdNotU, p']; exact .refl _
      · simp [setD, tallArmSpec, p', hid]; exact .refl _
    have hEdge := tallEdge_oneSinkSwap U M hPremU (hPremSinks M hM) false p' q' hStep'
    have hEqQ : GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false true (tallArmSpec false q'))
        (thetaStateExpr m false true (setD q (decide (d ∈ M)))) := by
      apply thetaStateExpr_congr; intro i
      by_cases hid : i = d
      · subst hid; by_cases hdM : i ∈ M <;> simp [setD, tallArmSpec, hdNotU, q', hdM] <;> exact .refl _
      · simp [setD, tallArmSpec, q', hid]; exact .refl _
    exact hEqP.trans (hEdge.trans (hEqQ.trans (hFlipD true q (decide (d ∈ M)) false)))
  have hWalk : ∀ {a b : Bool × TallGrid U},
      Relation.ReflTransGen (tallSinkAdj U (Sinks.image (fun M => M.erase d))) a b →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false a.1 (setD a.2 false))
        (thetaStateExpr m false b.1 (setD b.2 false)) := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨hx0, hy1, M', hM', hStep⟩ | ⟨hx1, hy0, M', hM', hStep⟩
      · rcases Finset.mem_image.mp hM' with ⟨M, hM, rfl⟩
        rcases x with ⟨wx, px⟩; rcases y with ⟨wy, py⟩
        dsimp only at hx0 hy1 hStep; subst hx0; subst hy1
        exact ih.trans (hFwd M hM px py hStep)
      · rcases Finset.mem_image.mp hM' with ⟨M, hM, rfl⟩
        rcases x with ⟨wx, px⟩; rcases y with ⟨wy, py⟩
        dsimp only at hx1 hy0 hStep; subst hx1; subst hy0
        exact ih.trans (hFwd M hM py px hStep).symm
  have hStart : GenInvTNEq (thetaMArmInc m) Prem
      (fullExpr (thetaMArmInc m) false)
      (thetaStateExpr m false false (setD (tallTargetOffSet U {d} false).2 false)) := by
    refine (thetaStateExpr_plain_eq_fullExpr false).symm.trans (thetaStateExpr_congr fun i => ?_)
    by_cases hid : i = d
    · subst hid; simp [setD]; exact .refl _
    · rw [show setD _ false i = tallArmSpec false (tallTargetOffSet U {d} false).2 i from Function.update_of_ne hid _ _]
      by_cases hiU : i ∈ U <;> simp [tallArmSpec, tallTargetOffSet, tallTarget, hid, hiU] <;> exact .refl _
  have hMid := (hWalk hProjPath).trans (hFlipD true (tallTargetOffSet U {d} true).2 false true)
  have hEndSrc : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m false true (setD (tallTargetOffSet U {d} true).2 true))
      (thetaStateExpr m true true (fun _ => .plain true)) :=
    sourceRecolor_decorated U hPremU [] (List.nodup_nil) (fun _ h => absurd h (by simp))
      false true true (fun _ => false) (fun _ => false)
      (setD (tallTargetOffSet U {d} true).2 true) (fun _ => .plain true)
      (fun i hiU => by
        have hne : i ≠ d := fun h => hdNotU (h ▸ hiU)
        simp [setD, tallArmSpec, tallTargetOffSet, tallTarget, hne, hiU, leftArmSpec])
      (fun i _ => by simp [leftArmSpec])
      (fun i hiNot => by
        by_cases hid : i = d
        · subst hid; simp [setD]
        · simp [setD, tallArmSpec, tallTargetOffSet, tallTarget, hid, hiNot])
  exact hStart.trans (hMid.trans (hEndSrc.trans (thetaStateExpr_plain_eq_fullExpr true)))

/-- **`observedAxis_lift_endpointSwap` (`16a.md` §2):**
When arm `i` is an observed midpoint singleton `({mArmSite i}, armLegs i) ∈ Prem`,
its arm factor `armExpr m i c₁` swaps directly to `armExpr m i c₂` in pure `GenInvTNEq`! -/
theorem observedAxis_lift_endpointSwap {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (i : Fin m) (hObs : ({mArmSite i}, armLegs i) ∈ Prem) (c₁ c₂ : Bool) :
    GenInvTNEq (thetaMArmInc m) Prem (armExpr m i c₁) (armExpr m i c₂) := by
  have hO : armLegs i ⊆ ({mArmSite i} : Finset (Fin (m + 2))).biUnion (thetaMArmInc m) := by
    simp [thetaMArmInc_mArmSite]
  have hSubEq : ∀ b : Bool,
      GenInvTNEq (thetaMArmInc m) Prem
        (subExpr (thetaMArmInc m) {mArmSite i} (armLegs i) hO b)
        (armExpr m i b) := by
    intro b
    unfold subExpr finsetProdExpr armExpr
    have hW : ({mArmSite i} : Finset (Fin (m + 2))).biUnion (thetaMArmInc m) \ armLegs i = ∅ := by
      simp [thetaMArmInc_mArmSite]
    have hToList : ({mArmSite i} : Finset (Fin (m + 2))).toList = [mArmSite i] :=
      Finset.toList_singleton (mArmSite i)
    have hLP : GenInvTNEq (thetaMArmInc m) Prem
        (listProdExpr (thetaMArmInc m) b ({mArmSite i} : Finset (Fin (m + 2))).toList)
        (.cast (by simp [hToList]) (.factor (mArmSite i) b)) := by
      have hPerm : ({mArmSite i} : Finset (Fin (m + 2))).toList.Perm [mArmSite i] := by
        rw [hToList]
      have h1 := GenInvTNEq.listProdExpr_perm (inc := thetaMArmInc m) (Prem := Prem) b hPerm
      dsimp only [listProdExpr] at h1
      have h2 : GenInvTNEq (thetaMArmInc m) Prem
          (.cast (by ext v; simp :
              thetaMArmInc m (mArmSite i) ∪ ([] : List (Fin (m + 2))).toFinset.biUnion (thetaMArmInc m) =
                ([mArmSite i] : List (Fin (m + 2))).toFinset.biUnion (thetaMArmInc m))
            (.mul (.factor (mArmSite i) b)
              (.cast (by simp : (∅ : Finset (Fin m × Bool)) = ([] : List (Fin (m + 2))).toFinset.biUnion (thetaMArmInc m)) .one)))
          (.cast (by simp : thetaMArmInc m (mArmSite i) = ([mArmSite i] : List (Fin (m + 2))).toFinset.biUnion (thetaMArmInc m))
            (.factor (mArmSite i) b)) :=
        (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans
          (.cast_congr _ (.mul_one _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
      exact (h1.trans ((GenInvTNEq.cast_congr _ h2).trans (.cast_cast _ _ _)))
    have hFP : GenInvTNEq (thetaMArmInc m) Prem
        (.cast (by rw [Finset.toList_toFinset])
          (listProdExpr (thetaMArmInc m) b ({mArmSite i} : Finset (Fin (m + 2))).toList))
        (.cast (by simp) (.factor (mArmSite i) b)) :=
      (GenInvTNEq.cast_congr _ hLP).trans (.cast_cast _ _ _)
    have hSdiffEmp : thetaMArmInc m (mArmSite i) \ ∅ = armLegs i := by
      rw [Finset.sdiff_empty, thetaMArmInc_mArmSite]
    exact (((GenInvTNEq.cast_congr _ (.sumOut_congr _ hFP)).trans
      ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
      (sumOut_cast_set hW _ hSdiffEmp _)).trans
      ((GenInvTNEq.cast_congr hSdiffEmp (.sumOut_empty _)).trans (.cast_cast _ _ _))
  have hSw : GenInvTNEq (thetaMArmInc m) Prem
      (subExpr (thetaMArmInc m) {mArmSite i} (armLegs i) hO c₁)
      (subExpr (thetaMArmInc m) {mArmSite i} (armLegs i) hO c₂) := by
    cases c₁ <;> cases c₂
    · exact .refl _
    · exact .premiseSwap hObs hO
    · exact (GenInvTNEq.premiseSwap hObs hO).symm
    · exact .refl _
  exact (hSubEq c₁).symm.trans (hSw.trans (hSubEq c₂))

/-- Observed-midpoint lifting for a one-source tall-grid path on the unobserved arms `Finset.univ \ M_mid`! -/
theorem theta_observedMid_oneSource_genInvTNEq {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (M_mid : Finset (Fin m))
    (hObs : ∀ i ∈ M_mid, ({mArmSite i}, armLegs i) ∈ Prem)
    (U_orig : Finset (Fin m)) (hPremU : (sourceScope U_orig, sourceBdry U_orig) ∈ Prem)
    (Sinks_orig : Finset (Finset (Fin m)))
    (hPremSinks : ∀ V ∈ Sinks_orig, (sinkScope V, sinkBdry V) ∈ Prem)
    (hPath : Relation.ReflTransGen
      (tallSinkAdj (U_orig \ M_mid) (Sinks_orig.image (fun V => V \ M_mid)))
      (tallTargetOffSet (U_orig \ M_mid) M_mid false)
      (tallTargetOffSet (U_orig \ M_mid) M_mid true)) :
    GenInvTNEq (thetaMArmInc m) Prem
      (fullExpr (thetaMArmInc m) false) (fullExpr (thetaMArmInc m) true) := by
  let U := U_orig \ M_mid
  -- Helper: recolor any subset of observed arms arbitrarily inside `thetaStateExpr`!
  have hAlignObs : ∀ (s w : Bool) (spec₁ spec₂ : Fin m → ArmSpec),
      (∀ i ∉ M_mid, spec₁ i = spec₂ i) →
      (∀ i ∈ M_mid, ∃ c₁ c₂, spec₁ i = .plain c₁ ∧ spec₂ i = .plain c₂) →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m s w spec₁) (thetaStateExpr m s w spec₂) := by
    intro s w spec₁ spec₂ hOff hOn
    apply thetaStateExpr_congr; intro i
    by_cases hi : i ∈ M_mid
    · rcases hOn i hi with ⟨c₁, c₂, h1, h2⟩
      rw [h1, h2]; exact observedAxis_lift_endpointSwap i (hObs i hi) c₁ c₂
    · rw [hOff i hi]; exact .refl _
  -- Helper: source recoloring on `U = U_orig \ M_mid` (keeping observed arms plain `false` before and after)
  have hSrcU : ∀ (ds : List (Fin m)), ds.Nodup → (∀ i ∈ ds, i ∈ U) →
      ∀ (s₁ s₂ w : Bool) (j k : Fin m → Bool) (spec₁ spec₂ : Fin m → ArmSpec),
      (∀ i ∈ U, spec₁ i = leftArmSpec ds s₁ j k i) →
      (∀ i ∈ U, spec₂ i = leftArmSpec ds s₂ j k i) →
      (∀ i ∉ U, i ∉ M_mid → spec₁ i = spec₂ i) →
      (∀ i ∈ M_mid, spec₁ i = .plain false ∧ spec₂ i = .plain false) →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m s₁ w spec₁) (thetaStateExpr m s₂ w spec₂) := by
    intro ds hnd hMem s₁ s₂ w j k spec₁ spec₂ hOn1 hOn2 hOff hMid
    let sp1 : Fin m → ArmSpec := fun i => if i ∈ M_mid ∩ U_orig then .plain s₁ else spec₁ i
    let sp2 : Fin m → ArmSpec := fun i => if i ∈ M_mid ∩ U_orig then .plain s₂ else spec₂ i
    have hA1 : GenInvTNEq (thetaMArmInc m) Prem (thetaStateExpr m s₁ w spec₁) (thetaStateExpr m s₁ w sp1) :=
      hAlignObs s₁ w spec₁ sp1 (fun i hi => by simp [sp1, hi])
        (fun i hi => by
          by_cases hUo : i ∈ U_orig
          · exact ⟨false, s₁, (hMid i hi).1, by simp [sp1, hi, hUo]⟩
          · exact ⟨false, false, (hMid i hi).1, by simp [sp1, hUo, (hMid i hi).1]⟩)
    have hSw : GenInvTNEq (thetaMArmInc m) Prem (thetaStateExpr m s₁ w sp1) (thetaStateExpr m s₂ w sp2) :=
      sourceRecolor_decorated U_orig hPremU ds hnd (fun i hi => (Finset.mem_sdiff.mp (hMem i hi)).1)
        s₁ s₂ w j k sp1 sp2
        (fun i hiUo => by
          by_cases hiM : i ∈ M_mid
          · have hiNotDs : i ∉ ds := fun h => (Finset.mem_sdiff.mp (hMem i h)).2 hiM
            simp [sp1, hiM, hiUo, leftArmSpec, hiNotDs]
          · simp [sp1, hiM, hOn1 i (Finset.mem_sdiff.mpr ⟨hiUo, hiM⟩)])
        (fun i hiUo => by
          by_cases hiM : i ∈ M_mid
          · have hiNotDs : i ∉ ds := fun h => (Finset.mem_sdiff.mp (hMem i h)).2 hiM
            simp [sp2, hiM, hiUo, leftArmSpec, hiNotDs]
          · simp [sp2, hiM, hOn2 i (Finset.mem_sdiff.mpr ⟨hiUo, hiM⟩)])
        (fun i hiNotUo => by
          simp only [sp1, sp2, Finset.mem_inter, hiNotUo, and_false, ↓reduceIte]
          by_cases hiM : i ∈ M_mid
          · rw [(hMid i hiM).1, (hMid i hiM).2]
          · exact hOff i (fun h => hiNotUo (Finset.mem_sdiff.mp h).1) hiM)
    have hA2 : GenInvTNEq (thetaMArmInc m) Prem (thetaStateExpr m s₂ w sp2) (thetaStateExpr m s₂ w spec₂) :=
      hAlignObs s₂ w sp2 spec₂ (fun i hi => by simp [sp2, hi])
        (fun i hi => by
          by_cases hUo : i ∈ U_orig
          · exact ⟨s₂, false, by simp [sp2, hi, hUo], (hMid i hi).2⟩
          · exact ⟨false, false, by simp [sp2, hUo, (hMid i hi).2], (hMid i hi).2⟩)
    exact hA1.trans (hSw.trans hA2)
  -- Helper: middle projector insertion on `i₀ ∈ U` (keeping observed arms plain `false`)
  have hMidProj : ∀ (i₀ : Fin m) (_hi₀U : i₀ ∈ U) (ds : List (Fin m)), ds.Nodup →
      (∀ i ∈ ds, i ∈ U) → i₀ ∉ ds → ∀ (s p w : Bool) (j k : Fin m → Bool) (spec : Fin m → ArmSpec),
      (∀ i ∈ U, spec i = leftArmSpec ds s j k i) →
      (∀ i ∈ M_mid, spec i = .plain false) →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m s w spec)
        (thetaStateExpr m s w (Function.update spec i₀ (.decor s p p))) := by
    intro i₀ hi₀U ds hnd hMem hi₀Not s p w j k spec hOnU hMid
    let spec1 : Fin m → ArmSpec := fun i => if i ∈ U then leftArmSpec ds p j k i else spec i
    let j' : Fin m → Bool := Function.update j i₀ p
    let k' : Fin m → Bool := Function.update k i₀ p
    let spec2 : Fin m → ArmSpec := fun i => if i ∈ U then leftArmSpec (i₀ :: ds) p j' k' i else spec i
    have h1 := hSrcU ds hnd hMem s p w j k spec spec1 hOnU (fun i hi => by simp [spec1, hi])
      (fun i hi _ => by simp [spec1, hi])
      (fun i hi => ⟨hMid i hi, by
        have hNotU : i ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hi
        simp [spec1, hNotU, hMid i hi]⟩)
    have h2 : GenInvTNEq (thetaMArmInc m) Prem (thetaStateExpr m p w spec1) (thetaStateExpr m p w spec2) := by
      apply thetaStateExpr_congr; intro i
      by_cases hi : i = i₀
      · subst hi; simp only [spec1, spec2, hi₀U, ↓reduceIte, leftArmSpec, hi₀Not, List.mem_cons_self,
          j', k', Function.update_self, armSpecExpr]; exact (axisDecorExpr_self i p).symm
      · by_cases hiU : i ∈ U
        · simp only [spec1, spec2, hiU, ↓reduceIte, leftArmSpec, List.mem_cons, hi, false_or,
            j', k', Function.update_of_ne hi]; exact .refl _
        · simp only [spec1, spec2, hiU, ↓reduceIte]; exact .refl _
    have h3 := hSrcU (i₀ :: ds) (List.nodup_cons.mpr ⟨hi₀Not, hnd⟩)
      (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi'; exact hi₀U; exact hMem i hi')
      p s w j' k' spec2 (Function.update spec i₀ (.decor s p p))
      (fun i hi => by simp [spec2, hi])
      (fun i hi => by
        by_cases hEq : i = i₀
        · subst hEq; simp [leftArmSpec, j', k']
        · rw [Function.update_of_ne hEq, hOnU i hi]; simp [leftArmSpec, hEq, j', k'])
      (fun i hi _ => by
        have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀U)
        simp [spec2, hi, Function.update_of_ne hne])
      (fun i hi => by
        have hNotU : i ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hi
        have hne : i ≠ i₀ := fun h => hNotU (h ▸ hi₀U)
        exact ⟨by simp [spec2, hNotU, hMid i hi], by simp [Function.update_of_ne hne, hMid i hi]⟩)
    exact h1.trans (h2.trans h3)
  -- State specification for tall-grid vertex `(w, p)` with observed arms held at `.plain false`
  let obsSpec (p : TallGrid U) (i : Fin m) : ArmSpec :=
    if i ∈ M_mid then .plain false else tallArmSpec false p i
  -- One forward projected sink step along `V_orig \ M_mid` (`V_orig ∈ Sinks_orig`):
  have hFwd : ∀ (V_orig : Finset (Fin m)), V_orig ∈ Sinks_orig → ∀ (p q : TallGrid U),
      (∀ i : Fin m, (q i).val = (p i).val + if i ∈ V_orig \ M_mid then 1 else 0) →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false false (obsSpec p))
        (thetaStateExpr m false true (obsSpec q)) := by
    intro V_orig hVo p q hStep
    let M := V_orig \ M_mid
    let insSet : Finset (Fin m) := (M ∩ U).filter (fun i => (p i).val = 1)
    let specPrep (S : Finset (Fin m)) (i : Fin m) : ArmSpec :=
      if i ∈ S then .decor false false false else obsSpec p i
    have hIns : ∀ (l : List (Fin m)), l.Nodup → (∀ i ∈ l, i ∈ insSet) →
        GenInvTNEq (thetaMArmInc m) Prem
          (thetaStateExpr m false false (obsSpec p))
          (thetaStateExpr m false false (specPrep l.toFinset)) := by
      intro l; induction l with
      | nil => intro _ _; apply thetaStateExpr_congr; intro i; simp [specPrep]; exact .refl _
      | cons a rest ih =>
        intro hnd hSub
        rw [List.nodup_cons] at hnd
        have haIns : a ∈ insSet := hSub a (List.mem_cons_self ..)
        have haMU : a ∈ M ∩ U := (Finset.mem_filter.mp haIns).1
        have haU : a ∈ U := (Finset.mem_inter.mp haMU).2
        have haP1 : (p a).val = 1 := (Finset.mem_filter.mp haIns).2
        have hPrev := ih hnd.2 (fun x hx => hSub x (List.mem_cons_of_mem a hx))
        let decSet : Finset (Fin m) := U.filter (fun i => i ∈ rest.toFinset ∨ (p i).val ≠ 1)
        let jF : Fin m → Bool := fun i =>
          if i ∈ rest.toFinset then false else if (p i).val = 0 then true else false
        let kF : Fin m → Bool := fun i =>
          if i ∈ rest.toFinset then false else if (p i).val = 0 then false else true
        have haNotDec : a ∉ decSet.toList := by
          rw [Finset.mem_toList]
          simp only [decSet, Finset.mem_filter, List.mem_toFinset, not_and, not_or, not_not]
          intro _; exact ⟨hnd.1, haP1⟩
        have hMidStep := hMidProj a haU decSet.toList (Finset.nodup_toList _)
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1) haNotDec
          false false false jF kF (specPrep rest.toFinset)
          (fun i hiU => by
            have hiNotM : i ∉ M_mid := (Finset.mem_sdiff.mp hiU).2
            by_cases hRest : i ∈ rest.toFinset
            · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiU, Or.inl hRest⟩)
              simp only [specPrep, leftArmSpec, hRest, hiDec, jF, kF, ↓reduceIte]
            · simp only [specPrep, hRest, ↓reduceIte, obsSpec, hiNotM, tallArmSpec, hiU, ↓reduceDIte]
              have hlt : (p i).val < 3 := by simpa [hiU] using (p i).isLt
              rcases (show (p i).val = 0 ∨ (p i).val = 1 ∨ (p i).val = 2 by omega) with h0 | h1 | h2
              · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiU, Or.inr (by omega)⟩)
                simp only [h0, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]
              · have hiNotDec : i ∉ decSet.toList := by
                  rw [Finset.mem_toList]
                  simp only [decSet, Finset.mem_filter, not_and, not_or, not_not]
                  intro _; exact ⟨hRest, h1⟩
                simp only [h1, leftArmSpec, hiNotDec, ↓reduceIte]
              · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiU, Or.inr (by omega)⟩)
                simp only [h2, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]; rfl)
          (fun i hiM => by
            have hNotRest : i ∉ rest.toFinset := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp (hSub i (List.mem_cons_of_mem a (List.mem_toFinset.mp h)))).1).2).2 hiM
            simp [specPrep, hNotRest, obsSpec, hiM])
        exact hPrev.trans (hMidStep.trans (thetaStateExpr_congr fun i => by
          by_cases hEq : i = a
          · subst hEq; simp [specPrep]; exact .refl _
          · simp [specPrep, hEq]; exact .refl _))
    have hPhase1 : GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false false (obsSpec p))
        (thetaStateExpr m false false (specPrep insSet)) := by
      simpa [Finset.toList_toFinset] using hIns insSet.toList (Finset.nodup_toList _)
        (fun i hi => Finset.mem_toList.mp hi)
    -- Phase 2: One exact `sinkScope V_orig` swap (observed arms in `V_orig ∩ M_mid` start at `false` and flip to `true`, then realign to `false`)!
    let remSet : Finset (Fin m) := (M ∩ U).filter (fun i => (p i).val = 0)
    let specPost (S : Finset (Fin m)) (i : Fin m) : ArmSpec :=
      if i ∈ S then .decor false true true else obsSpec q i
    let specPostRaw (i : Fin m) : ArmSpec :=
      if i ∈ M_mid ∩ V_orig then .plain true else specPost remSet i
    have hSwapV : GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false false (specPrep insSet))
        (thetaStateExpr m false true specPostRaw) := by
      let dsV : List (Fin m) := (M ∩ U).toList
      let jV : Fin m → Bool := fun i => decide ((p i).val = 0)
      refine sinkRecolor_decorated V_orig (hPremSinks V_orig hVo) dsV (Finset.nodup_toList _)
        (fun i hi => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hi)).1).1)
        false false true (fun _ => false) jV (specPrep insSet) specPostRaw ?_ ?_ ?_
      · intro i hiVo
        by_cases hiM : i ∈ M_mid
        · have hiNotIns : i ∉ insSet := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1).2 hiM
          have hdsNot : i ∉ dsV := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp h)).1).2 hiM
          simp [specPrep, hiNotIns, obsSpec, hiM, rightArmSpec, hdsNot]
        · have hiMask : i ∈ M := Finset.mem_sdiff.mpr ⟨hiVo, hiM⟩
          by_cases hiU : i ∈ U
          · have hiMU : i ∈ M ∩ U := Finset.mem_inter.mpr ⟨hiMask, hiU⟩
            have hds : i ∈ dsV := Finset.mem_toList.mpr hiMU
            have hqLt : (q i).val < 3 := by simpa [hiU] using (q i).isLt
            have hStepI := hStep i; simp only [show i ∈ V_orig \ M_mid from hiMask, ↓reduceIte] at hStepI
            rcases (show (p i).val = 0 ∨ (p i).val = 1 by omega) with h0 | h1
            · have hiNotIns : i ∉ insSet := fun h => by have := (Finset.mem_filter.mp h).2; omega
              simp only [specPrep, hiNotIns, ↓reduceIte, obsSpec, hiM, tallArmSpec, hiU, ↓reduceDIte, h0, rightArmSpec, hds, jV, decide_true]
            · have hiIns : i ∈ insSet := Finset.mem_filter.mpr ⟨hiMU, h1⟩
              have hne0 : (p i).val ≠ 0 := by omega
              simp only [specPrep, hiIns, ↓reduceIte, rightArmSpec, hds, jV, hne0, decide_false]
          · have hiNotIns : i ∉ insSet := fun h => hiU (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
            have hdsNot : i ∉ dsV := fun h => hiU (Finset.mem_inter.mp (Finset.mem_toList.mp h)).2
            have hqLt : (q i).val < 2 := by simpa [hiU] using (q i).isLt
            have hStepI := hStep i; simp only [show i ∈ V_orig \ M_mid from hiMask, ↓reduceIte] at hStepI
            have hp0 : (p i).val = 0 := by omega
            simp [specPrep, hiNotIns, obsSpec, hiM, tallArmSpec, hiU, hp0, rightArmSpec, hdsNot]
      · intro i hiVo
        by_cases hiM : i ∈ M_mid
        · have hdsNot : i ∉ dsV := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp h)).1).2 hiM
          simp [specPostRaw, hiM, hiVo, rightArmSpec, hdsNot]
        · have hiMask : i ∈ M := Finset.mem_sdiff.mpr ⟨hiVo, hiM⟩
          simp only [specPostRaw, Finset.mem_inter, hiM, false_and, ↓reduceIte]
          by_cases hiU : i ∈ U
          · have hiMU : i ∈ M ∩ U := Finset.mem_inter.mpr ⟨hiMask, hiU⟩
            have hds : i ∈ dsV := Finset.mem_toList.mpr hiMU
            have hqLt : (q i).val < 3 := by simpa [hiU] using (q i).isLt
            have hStepI := hStep i; simp only [show i ∈ V_orig \ M_mid from hiMask, ↓reduceIte] at hStepI
            rcases (show (p i).val = 0 ∨ (p i).val = 1 by omega) with h0 | h1
            · have hiRem : i ∈ remSet := Finset.mem_filter.mpr ⟨hiMU, h0⟩
              simp only [specPost, hiRem, ↓reduceIte, rightArmSpec, hds, jV, h0, decide_true]
            · have hiNotRem : i ∉ remSet := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have hq2 : (q i).val = 2 := by omega
              have hne0 : (p i).val ≠ 0 := by omega
              simp only [specPost, hiNotRem, ↓reduceIte, obsSpec, hiM, tallArmSpec, hiU, ↓reduceDIte, hq2, rightArmSpec, hds, jV, hne0, decide_false]
          · have hiNotRem : i ∉ remSet := fun h => hiU (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
            have hdsNot : i ∉ dsV := fun h => hiU (Finset.mem_inter.mp (Finset.mem_toList.mp h)).2
            have hqLt : (q i).val < 2 := by simpa [hiU] using (q i).isLt
            have hStepI := hStep i; simp only [show i ∈ V_orig \ M_mid from hiMask, ↓reduceIte] at hStepI
            have hq1 : (q i).val = 1 := by omega
            simp [specPost, hiNotRem, obsSpec, hiM, tallArmSpec, hiU, hq1, rightArmSpec, hdsNot]
      · intro i hiNotVo
        have hiNotM : i ∉ M := fun h => hiNotVo (Finset.mem_sdiff.mp h).1
        have hiNotIns : i ∉ insSet := fun h => hiNotM (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
        have hiNotRem : i ∉ remSet := fun h => hiNotM (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
        have hEqPQ : (q i).val = (p i).val := by simpa [show i ∉ V_orig \ M_mid from hiNotM] using hStep i
        simp [specPrep, specPostRaw, specPost, hiNotVo, hiNotIns, hiNotRem, obsSpec, tallArmSpec, hEqPQ]
    have hRealign : GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false true specPostRaw)
        (thetaStateExpr m false true (specPost remSet)) :=
      hAlignObs false true specPostRaw (specPost remSet) (fun i hi => by simp [specPostRaw, hi])
        (fun i hi => by
          have hiNotRem : i ∉ remSet := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1).2 hi
          by_cases hiVo : i ∈ V_orig
          · exact ⟨true, false, by simp [specPostRaw, hi, hiVo], by simp [specPost, hiNotRem, obsSpec, hi]⟩
          · exact ⟨false, false, by simp [specPostRaw, hiVo, specPost, hiNotRem, obsSpec, hi],
                   by simp [specPost, hiNotRem, obsSpec, hi]⟩)
    -- Phase 3: Remove middle projectors on `remSet`.
    have hRem : ∀ (l : List (Fin m)), l.Nodup → (∀ i ∈ l, i ∈ remSet) →
        GenInvTNEq (thetaMArmInc m) Prem
          (thetaStateExpr m false true (obsSpec q))
          (thetaStateExpr m false true (specPost l.toFinset)) := by
      intro l; induction l with
      | nil => intro _ _; apply thetaStateExpr_congr; intro i; simp [specPost]; exact .refl _
      | cons a rest ih =>
        intro hnd hSub
        rw [List.nodup_cons] at hnd
        have haRem : a ∈ remSet := hSub a (List.mem_cons_self ..)
        have haMU : a ∈ M ∩ U := (Finset.mem_filter.mp haRem).1
        have haM : a ∈ M := (Finset.mem_inter.mp haMU).1
        have haU : a ∈ U := (Finset.mem_inter.mp haMU).2
        have haP0 : (p a).val = 0 := (Finset.mem_filter.mp haRem).2
        have haQ1 : (q a).val = 1 := by have := hStep a; simp only [show a ∈ V_orig \ M_mid from haM, ↓reduceIte] at this; omega
        have hPrev := ih hnd.2 (fun x hx => hSub x (List.mem_cons_of_mem a hx))
        let decSet : Finset (Fin m) := U.filter (fun i => i ∈ rest.toFinset ∨ (q i).val ≠ 1)
        let jF : Fin m → Bool := fun i =>
          if i ∈ rest.toFinset then true else if (q i).val = 0 then true else false
        let kF : Fin m → Bool := fun i =>
          if i ∈ rest.toFinset then true else if (q i).val = 0 then false else true
        have haNotDec : a ∉ decSet.toList := by
          rw [Finset.mem_toList]
          simp only [decSet, Finset.mem_filter, List.mem_toFinset, not_and, not_or, not_not]
          intro _; exact ⟨hnd.1, haQ1⟩
        have hMidStep := hMidProj a haU decSet.toList (Finset.nodup_toList _)
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1) haNotDec
          false true true jF kF (specPost rest.toFinset)
          (fun i hiU => by
            have hiNotM : i ∉ M_mid := (Finset.mem_sdiff.mp hiU).2
            by_cases hRest : i ∈ rest.toFinset
            · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiU, Or.inl hRest⟩)
              simp only [specPost, leftArmSpec, hRest, hiDec, jF, kF, ↓reduceIte]
            · simp only [specPost, hRest, ↓reduceIte, obsSpec, hiNotM, tallArmSpec, hiU, ↓reduceDIte]
              have hlt : (q i).val < 3 := by simpa [hiU] using (q i).isLt
              rcases (show (q i).val = 0 ∨ (q i).val = 1 ∨ (q i).val = 2 by omega) with h0 | h1 | h2
              · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiU, Or.inr (by omega)⟩)
                simp only [h0, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]
              · have hiNotDec : i ∉ decSet.toList := by
                  rw [Finset.mem_toList]
                  simp only [decSet, Finset.mem_filter, not_and, not_or, not_not]
                  intro _; exact ⟨hRest, h1⟩
                simp only [h1, leftArmSpec, hiNotDec, ↓reduceIte]
              · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiU, Or.inr (by omega)⟩)
                simp only [h2, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]; rfl)
          (fun i hiM => by
            have hNotRest : i ∉ rest.toFinset := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp (hSub i (List.mem_cons_of_mem a (List.mem_toFinset.mp h)))).1).2).2 hiM
            simp [specPost, hNotRest, obsSpec, hiM])
        exact hPrev.trans (hMidStep.trans (thetaStateExpr_congr fun i => by
          by_cases hEq : i = a
          · subst hEq; simp [specPost]; exact .refl _
          · simp [specPost, hEq]; exact .refl _))
    have hPhase3 : GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false true (specPost remSet))
        (thetaStateExpr m false true (obsSpec q)) := by
      have hR := hRem remSet.toList (Finset.nodup_toList _) (fun i hi => Finset.mem_toList.mp hi)
      rw [Finset.toList_toFinset] at hR
      exact hR.symm
    exact hPhase1.trans (hSwapV.trans (hRealign.trans hPhase3))
  have hWalk : ∀ {a b : Bool × TallGrid U},
      Relation.ReflTransGen (tallSinkAdj U (Sinks_orig.image (fun V => V \ M_mid))) a b →
      GenInvTNEq (thetaMArmInc m) Prem
        (thetaStateExpr m false a.1 (obsSpec a.2))
        (thetaStateExpr m false b.1 (obsSpec b.2)) := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨hx0, hy1, M', hM', hStep⟩ | ⟨hx1, hy0, M', hM', hStep⟩
      · rcases Finset.mem_image.mp hM' with ⟨V_orig, hVo, rfl⟩
        rcases x with ⟨wx, px⟩; rcases y with ⟨wy, py⟩
        dsimp only at hx0 hy1 hStep; subst hx0; subst hy1
        exact ih.trans (hFwd V_orig hVo px py hStep)
      · rcases Finset.mem_image.mp hM' with ⟨V_orig, hVo, rfl⟩
        rcases x with ⟨wx, px⟩; rcases y with ⟨wy, py⟩
        dsimp only at hx1 hy0 hStep; subst hx1; subst hy0
        exact ih.trans (hFwd V_orig hVo py px hStep).symm
  have hStart : GenInvTNEq (thetaMArmInc m) Prem
      (fullExpr (thetaMArmInc m) false)
      (thetaStateExpr m false false (obsSpec (tallTargetOffSet U M_mid false).2)) := by
    refine (thetaStateExpr_plain_eq_fullExpr false).symm.trans (thetaStateExpr_congr fun i => ?_)
    by_cases hiM : i ∈ M_mid
    · simp [obsSpec, hiM]; exact .refl _
    · by_cases hiU : i ∈ U <;> simp [obsSpec, hiM, tallArmSpec, tallTargetOffSet, tallTarget, hiU] <;> exact .refl _
  have hMid := hWalk hPath
  let endSpec : Fin m → ArmSpec := fun i => if i ∈ M_mid then .plain false else .plain true
  have hEndSrc : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m false true (obsSpec (tallTargetOffSet U M_mid true).2))
      (thetaStateExpr m true true endSpec) :=
    hSrcU [] List.nodup_nil (fun _ h => absurd h (by simp))
      false true true (fun _ => false) (fun _ => false)
      (obsSpec (tallTargetOffSet U M_mid true).2) endSpec
      (fun i hiU => by
        have hiNotM : i ∉ M_mid := (Finset.mem_sdiff.mp hiU).2
        simp [obsSpec, hiNotM, tallArmSpec, tallTargetOffSet, tallTarget, hiU, leftArmSpec])
      (fun i hiU => by
        have hiNotM : i ∉ M_mid := (Finset.mem_sdiff.mp hiU).2
        simp [endSpec, hiNotM, leftArmSpec])
      (fun i hiNotU hiNotM => by
        simp [obsSpec, endSpec, hiNotM, tallArmSpec, tallTargetOffSet, tallTarget, hiNotU])
      (fun i hiM => ⟨by simp [obsSpec, hiM], by simp [endSpec, hiM]⟩)
  have hEndObs : GenInvTNEq (thetaMArmInc m) Prem
      (thetaStateExpr m true true endSpec)
      (thetaStateExpr m true true (fun _ => .plain true)) :=
    hAlignObs true true endSpec (fun _ => .plain true)
      (fun i hi => by simp [endSpec, hi])
      (fun i hi => ⟨false, true, by simp [endSpec, hi], rfl⟩)
  exact hStart.trans (hMid.trans (hEndSrc.trans (hEndObs.trans (thetaStateExpr_plain_eq_fullExpr true))))

end PartARectangularInterpolation

/-! ### A3. Complete Finite Classification Across All `2¹⁹ = 524,288` Separate-Hub `Θ(2,2,2)` Families (`16a.md` §3) -/

section PartAClassificationTheta3

/-- Leg isomorphism `Fin 3 × Bool ≃ Fin 6` between `thetaMArmInc 3` and `theta222Inc`. -/
def thetaMArm3LegEquiv : (Fin 3 × Bool) ≃ Fin 6 where
  toFun p := if p.2 then armRightLeg p.1 else armLeftLeg p.1
  invFun l := if h : l.val < 3 then (⟨l.val, h⟩, false) else (⟨l.val - 3, by omega⟩, true)
  left_inv p := by rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  right_inv l := by fin_cases l <;> decide

private lemma theta222_inc_eq_mArm3 (e : Fin 5) :
    theta222Inc e = (thetaMArmInc 3 e).map thetaMArm3LegEquiv.toEmbedding := by
  fin_cases e <;> decide

private lemma theta222_boundary_map (A : Finset (Fin 5)) :
    (boundaryLegs (thetaMArmInc 3) A).map thetaMArm3LegEquiv.toEmbedding =
      boundaryLegs theta222Inc A := by
  ext l
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, boundaryLegs, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l₀, ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩, rfl⟩
    exact ⟨⟨e₁, he₁, by rw [theta222_inc_eq_mArm3]; exact Finset.mem_map.mpr ⟨l₀, hl₁, rfl⟩⟩,
           ⟨e₂, he₂, by rw [theta222_inc_eq_mArm3]; exact Finset.mem_map.mpr ⟨l₀, hl₂, rfl⟩⟩⟩
  · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
    rw [theta222_inc_eq_mArm3] at hl₁ hl₂
    rcases Finset.mem_map.mp hl₁ with ⟨l₀, hl₀₁, rfl⟩
    rcases Finset.mem_map.mp hl₂ with ⟨l₀', hl₀₂, hEq⟩
    have hlEq : l₀' = l₀ := thetaMArm3LegEquiv.injective hEq
    subst hlEq
    exact ⟨l₀', ⟨⟨e₁, he₁, hl₀₁⟩, ⟨e₂, he₂, hl₀₂⟩⟩, rfl⟩

private lemma genInvTNEq_mArm3_to_theta222 {P : Finset (Finset (Fin 5))}
    (h : GenInvTNEq (thetaMArmInc 3) (exactPremSet (thetaMArmInc 3) P)
      (fullExpr (thetaMArmInc 3) false) (fullExpr (thetaMArmInc 3) true)) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc P)
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  refine genInvTNEq_of_iso (Equiv.refl (Fin 5)) thetaMArm3LegEquiv theta222_inc_eq_mArm3 ?_ h
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
  simp only [Equiv.refl_toEmbedding, Finset.map_refl, theta222_boundary_map]
  exact Finset.mem_image.mpr ⟨A, hA, rfl⟩

private lemma srcScope_eq_sourceScope (U : Finset (Fin 3)) :
    srcScope U = sourceScope U := by
  ext e; simp [srcScope, sourceScope, armSite, mArmSite]

private lemma snkScope_eq_sinkScope (V : Finset (Fin 3)) :
    snkScope V = sinkScope V := by
  ext e; simp [snkScope, sinkScope, armSite, mArmSite]

private lemma armSite_eq_mArmSite (i : Fin 3) : armSite i = mArmSite i := rfl

/-- Arm-permutation isomorphism of `theta222Inc` induced by `σ : Equiv.Perm (Fin 3)`. -/
def theta222PermSite (σ : Equiv.Perm (Fin 3)) : Fin 5 ≃ Fin 5 where
  toFun e := if h : e.val < 2 then e else armSite (σ ⟨e.val - 2, by omega⟩)
  invFun e := if h : e.val < 2 then e else armSite (σ.symm ⟨e.val - 2, by omega⟩)
  left_inv e := by
    fin_cases e
    · simp
    · simp
    · simp [armSite]
    · simp [armSite]
    · simp [armSite]
  right_inv e := by
    fin_cases e
    · simp
    · simp
    · simp [armSite]
    · simp [armSite]
    · simp [armSite]

def theta222PermLeg (σ : Equiv.Perm (Fin 3)) : Fin 6 ≃ Fin 6 where
  toFun l := if h : l.val < 3 then armLeftLeg (σ ⟨l.val, h⟩) else armRightLeg (σ ⟨l.val - 3, by omega⟩)
  invFun l := if h : l.val < 3 then armLeftLeg (σ.symm ⟨l.val, h⟩) else armRightLeg (σ.symm ⟨l.val - 3, by omega⟩)
  left_inv l := by
    fin_cases l <;> simp [armLeftLeg, armRightLeg]
  right_inv l := by
    fin_cases l <;> simp [armLeftLeg, armRightLeg]

private lemma theta222Perm_inc (σ : Equiv.Perm (Fin 3)) (e : Fin 5) :
    theta222Inc (theta222PermSite σ e) = (theta222Inc e).map (theta222PermLeg σ).toEmbedding := by
  have hL : ∀ i : Fin 3, theta222PermLeg σ (armLeftLeg i) = armLeftLeg (σ i) := fun i => by
    fin_cases i <;> simp [theta222PermLeg, armLeftLeg]
  have hR : ∀ i : Fin 3, theta222PermLeg σ (armRightLeg i) = armRightLeg (σ i) := fun i => by
    fin_cases i <;> simp [theta222PermLeg, armRightLeg]
  have hIncArm : ∀ i : Fin 3, theta222Inc (armSite i) = {armLeftLeg i, armRightLeg i} := fun i => by
    fin_cases i <;> decide
  have hInL : ∀ i : Fin 3, armLeftLeg i ∈ theta222Inc 0 := fun i => by fin_cases i <;> decide
  have hInR : ∀ i : Fin 3, armRightLeg i ∈ theta222Inc 1 := fun i => by fin_cases i <;> decide
  fin_cases e
  · change theta222Inc 0 = ({armLeftLeg 0, armLeftLeg 1, armLeftLeg 2} : Finset (Fin 6)).map _
    ext l
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hl
      have hl3 : l.val < 3 := by fin_cases l <;> simp [theta222Inc] at hl ⊢
      refine ⟨armLeftLeg (σ.symm ⟨l.val, hl3⟩), ?_, ?_⟩
      · generalize hEqJ : σ.symm ⟨l.val, hl3⟩ = j
        fin_cases j <;> simp
      · rw [hL]; simp [armLeftLeg]
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> rw [hL] <;> exact hInL _
  · change theta222Inc 1 = ({armRightLeg 0, armRightLeg 1, armRightLeg 2} : Finset (Fin 6)).map _
    ext l
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hl
      have hl3 : 3 ≤ l.val := by fin_cases l <;> simp [theta222Inc] at hl ⊢
      refine ⟨armRightLeg (σ.symm ⟨l.val - 3, by omega⟩), ?_, ?_⟩
      · generalize hEqJ : σ.symm ⟨l.val - 3, by omega⟩ = j
        fin_cases j <;> simp
      · rw [hR]; ext; simp [armRightLeg]; omega
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> rw [hR] <;> exact hInR _
  · change theta222Inc (armSite (σ 0)) = ({armLeftLeg 0, armRightLeg 0} : Finset (Fin 6)).map _
    rw [hIncArm, Finset.map_insert, Finset.map_singleton]; simp [hL, hR]
  · change theta222Inc (armSite (σ 1)) = ({armLeftLeg 1, armRightLeg 1} : Finset (Fin 6)).map _
    rw [hIncArm, Finset.map_insert, Finset.map_singleton]; simp [hL, hR]
  · change theta222Inc (armSite (σ 2)) = ({armLeftLeg 2, armRightLeg 2} : Finset (Fin 6)).map _
    rw [hIncArm, Finset.map_insert, Finset.map_singleton]; simp [hL, hR]

private lemma theta222_sym_perm (σ : Equiv.Perm (Fin 3))
    {S T : Finset (Finset (Fin 3))} {M : Finset (Fin 3)}
    (h : GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true)) :
    GenInvTNEq theta222Inc
      (exactPremSet theta222Inc (sepHubPrem (S.image (·.image σ)) (T.image (·.image σ)) (M.image σ)))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  refine genInvTNEq_of_iso (theta222PermSite σ) (theta222PermLeg σ) (theta222Perm_inc σ) ?_ h
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
  have hBdryMap : (boundaryLegs theta222Inc A).map (theta222PermLeg σ).toEmbedding =
      boundaryLegs theta222Inc (A.map (theta222PermSite σ).toEmbedding) := by
    ext l
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, boundaryLegs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l₀, ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩, rfl⟩
      refine ⟨⟨theta222PermSite σ e₁, ⟨e₁, he₁, rfl⟩,
          by rw [theta222Perm_inc]; exact Finset.mem_map.mpr ⟨l₀, hl₁, rfl⟩⟩,
        ⟨theta222PermSite σ e₂, fun ⟨x, hx, hEq⟩ => he₂ ((theta222PermSite σ).injective hEq ▸ hx),
          by rw [theta222Perm_inc]; exact Finset.mem_map.mpr ⟨l₀, hl₂, rfl⟩⟩⟩
    · rintro ⟨⟨e₁, ⟨a₁, ha₁, rfl⟩, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      let a₂ := (theta222PermSite σ).symm e₂
      have he₂' : e₂ = theta222PermSite σ a₂ := ((theta222PermSite σ).apply_symm_apply e₂).symm
      rw [he₂'] at he₂ hl₂
      rw [theta222Perm_inc] at hl₁ hl₂
      rcases Finset.mem_map.mp hl₁ with ⟨l₀, hl₀₁, rfl⟩
      rcases Finset.mem_map.mp hl₂ with ⟨l₀', hl₀₂, hEq⟩
      have hlEq : l₀' = l₀ := (theta222PermLeg σ).injective hEq
      subst hlEq
      exact ⟨l₀', ⟨⟨a₁, ha₁, hl₀₁⟩, ⟨a₂, fun h => he₂ ⟨a₂, h, rfl⟩, hl₀₂⟩⟩, rfl⟩
  rw [hBdryMap]
  refine Finset.mem_image.mpr ⟨A.map (theta222PermSite σ).toEmbedding, ?_, rfl⟩
  have hMapArm : ∀ U : Finset (Fin 3),
      (U.image armSite).map (theta222PermSite σ).toEmbedding = (U.image σ).image armSite := by
    intro U; ext e
    simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨σ i, ⟨i, hi, rfl⟩, by fin_cases i <;> simp [theta222PermSite, armSite]⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨armSite i, ⟨i, hi, rfl⟩, by fin_cases i <;> simp [theta222PermSite, armSite]⟩
  simp only [sepHubPrem, Finset.mem_union, Finset.mem_image] at hA ⊢
  rcases hA with (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨i, hi, rfl⟩
  · left; left; refine ⟨U.image σ, ⟨U, hU, rfl⟩, ?_⟩
    simp only [srcScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]
    rfl
  · left; right; refine ⟨V.image σ, ⟨V, hV, rfl⟩, ?_⟩
    simp only [snkScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]
    rfl
  · right; refine ⟨σ i, ⟨i, hi, rfl⟩, ?_⟩
    simp only [Finset.map_singleton, Equiv.toEmbedding_apply]
    congr 1

/-- Hub-swap isomorphism of `theta222Inc` exchanging source hub `0 ↔ 1` and left/right wires. -/
def theta222HubSwapSite : Fin 5 ≃ Fin 5 := Equiv.swap (0 : Fin 5) (1 : Fin 5)

def theta222HubSwapLeg : Fin 6 ≃ Fin 6 where
  toFun l := if h : l.val < 3 then ⟨l.val + 3, by omega⟩ else ⟨l.val - 3, by omega⟩
  invFun l := if h : l.val < 3 then ⟨l.val + 3, by omega⟩ else ⟨l.val - 3, by omega⟩
  left_inv l := by fin_cases l <;> decide
  right_inv l := by fin_cases l <;> decide

private lemma theta222HubSwap_inc (e : Fin 5) :
    theta222Inc (theta222HubSwapSite e) = (theta222Inc e).map theta222HubSwapLeg.toEmbedding := by
  fin_cases e <;> decide

private lemma theta222_sym_hubSwap {S T : Finset (Finset (Fin 3))} {M : Finset (Fin 3)}
    (h : GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true)) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem T S M))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  refine genInvTNEq_of_iso theta222HubSwapSite theta222HubSwapLeg theta222HubSwap_inc ?_ h
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
  have hBdryMap : (boundaryLegs theta222Inc A).map theta222HubSwapLeg.toEmbedding =
      boundaryLegs theta222Inc (A.map theta222HubSwapSite.toEmbedding) := by
    ext l
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, boundaryLegs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l₀, ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩, rfl⟩
      refine ⟨⟨theta222HubSwapSite e₁, ⟨e₁, he₁, rfl⟩,
          by rw [theta222HubSwap_inc]; exact Finset.mem_map.mpr ⟨l₀, hl₁, rfl⟩⟩,
        ⟨theta222HubSwapSite e₂, fun ⟨x, hx, hEq⟩ => he₂ (theta222HubSwapSite.injective hEq ▸ hx),
          by rw [theta222HubSwap_inc]; exact Finset.mem_map.mpr ⟨l₀, hl₂, rfl⟩⟩⟩
    · rintro ⟨⟨e₁, ⟨a₁, ha₁, rfl⟩, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      let a₂ := theta222HubSwapSite.symm e₂
      have he₂' : e₂ = theta222HubSwapSite a₂ := (theta222HubSwapSite.apply_symm_apply e₂).symm
      rw [he₂'] at he₂ hl₂
      rw [theta222HubSwap_inc] at hl₁ hl₂
      rcases Finset.mem_map.mp hl₁ with ⟨l₀, hl₀₁, rfl⟩
      rcases Finset.mem_map.mp hl₂ with ⟨l₀', hl₀₂, hEq⟩
      have hlEq : l₀' = l₀ := theta222HubSwapLeg.injective hEq
      subst hlEq
      exact ⟨l₀', ⟨⟨a₁, ha₁, hl₀₁⟩, ⟨a₂, fun h => he₂ ⟨a₂, h, rfl⟩, hl₀₂⟩⟩, rfl⟩
  rw [hBdryMap]
  refine Finset.mem_image.mpr ⟨A.map theta222HubSwapSite.toEmbedding, ?_, rfl⟩
  have hMapArm : ∀ U : Finset (Fin 3),
      (U.image armSite).map theta222HubSwapSite.toEmbedding = U.image armSite := by
    intro U; ext e
    simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by fin_cases i <;> decide⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨armSite i, ⟨i, hi, rfl⟩, by fin_cases i <;> decide⟩
  simp only [sepHubPrem, Finset.mem_union, Finset.mem_image] at hA ⊢
  rcases hA with (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨i, hi, rfl⟩
  · left; right; refine ⟨U, hU, ?_⟩
    simp only [srcScope, snkScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]
    congr 1
  · left; left; refine ⟨V, hV, ?_⟩
    simp only [srcScope, snkScope, Finset.map_insert, Equiv.toEmbedding_apply, hMapArm]
    congr 1
  · right; refine ⟨i, hi, ?_⟩
    simp only [Finset.map_singleton, Equiv.toEmbedding_apply]
    congr 1

/-- Common 3-step projected tall-grid path `(0,(1,1,0)) →{0} (1,(2,1,0)) ←{0,1} (0,(1,0,0)) →{1} (1,(1,1,0))`
on `U = {0, 1}` ignoring arm `d = 2`! -/
private lemma projTallPath_ab_skip_c (Sinks : Finset (Finset (Fin 3)))
    (h0 : ({0} : Finset (Fin 3)) ∈ Sinks)
    (h1 : ({1} : Finset (Fin 3)) ∈ Sinks)
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ Sinks) :
    Relation.ReflTransGen (tallSinkAdj ({0, 1} : Finset (Fin 3)) Sinks)
      (tallTargetOffSet ({0, 1} : Finset (Fin 3)) {2} false)
      (tallTargetOffSet ({0, 1} : Finset (Fin 3)) {2} true) := by
  let U : Finset (Fin 3) := {0, 1}
  let v1 : Bool × TallGrid U := (true, fun i =>
    match i with
    | ⟨0, _⟩ => ⟨2, by simp [U]⟩
    | ⟨1, _⟩ => ⟨1, by simp [U]⟩
    | ⟨2, _⟩ => ⟨0, by simp [U]⟩)
  let v2 : Bool × TallGrid U := (false, fun i =>
    match i with
    | ⟨0, _⟩ => ⟨1, by simp [U]⟩
    | ⟨1, _⟩ => ⟨0, by simp [U]⟩
    | ⟨2, _⟩ => ⟨0, by simp [U]⟩)
  have e1 : tallSinkAdj U Sinks (tallTargetOffSet U {2} false) v1 :=
    Or.inl ⟨rfl, rfl, {0}, h0, fun i => by fin_cases i <;> decide⟩
  have e2 : tallSinkAdj U Sinks v1 v2 :=
    Or.inr ⟨rfl, rfl, {0, 1}, h01, fun i => by fin_cases i <;> decide⟩
  have e3 : tallSinkAdj U Sinks v2 (tallTargetOffSet U {2} true) :=
    Or.inl ⟨rfl, rfl, {1}, h1, fun i => by fin_cases i <;> decide⟩
  exact Relation.ReflTransGen.head e1 (Relation.ReflTransGen.head e2 (Relation.ReflTransGen.single e3))

/-- **Explicit Residual Orbit Representative `26,760` (`16a.md` §3):**
Source masks `{ab, abc}` (`s = 136`), sink masks `{ab, ac, bc}` (`t = 104`), `M = ∅`. -/
theorem theta3_residual_26760_genInvTNEq :
    GenInvTNEq theta222Inc
      (exactPremSet theta222Inc (sepHubPrem (nat8ToFamily 136) (nat8ToFamily 104) ∅))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  apply genInvTNEq_mArm3_to_theta222
  let U : Finset (Fin 3) := {0, 1}
  let Sinks : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  have hPremU : (sourceScope U, sourceBdry U) ∈
      exactPremSet (thetaMArmInc 3) (sepHubPrem (nat8ToFamily 136) (nat8ToFamily 104) ∅) := by
    rw [← boundaryLegs_sourceScope U]
    refine Finset.mem_image.mpr ⟨sourceScope U, ?_, rfl⟩
    rw [← srcScope_eq_sourceScope]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨U, by decide, rfl⟩))
  have hPremUd : (sourceScope (insert 2 U), sourceBdry (insert 2 U)) ∈
      exactPremSet (thetaMArmInc 3) (sepHubPrem (nat8ToFamily 136) (nat8ToFamily 104) ∅) := by
    rw [← boundaryLegs_sourceScope (insert 2 U)]
    refine Finset.mem_image.mpr ⟨sourceScope (insert 2 U), ?_, rfl⟩
    rw [← srcScope_eq_sourceScope]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨insert 2 U, by decide, rfl⟩))
  have hPremSinks : ∀ M ∈ Sinks, (sinkScope M, sinkBdry M) ∈
      exactPremSet (thetaMArmInc 3) (sepHubPrem (nat8ToFamily 136) (nat8ToFamily 104) ∅) := by
    intro M hM
    rw [← boundaryLegs_sinkScope M]
    refine Finset.mem_image.mpr ⟨sinkScope M, ?_, rfl⟩
    rw [← snkScope_eq_sinkScope]
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨M, ?_, rfl⟩))
    simp only [Sinks, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;> decide
  exact theta_adjacentSource_genInvTNEq_of_projTallPath U 2 (by decide) hPremU hPremUd Sinks hPremSinks
    (projTallPath_ab_skip_c (Sinks.image (·.erase 2))
      (Finset.mem_image.mpr ⟨{0, 2}, by simp [Sinks], by decide⟩)
      (Finset.mem_image.mpr ⟨{1, 2}, by simp [Sinks], by decide⟩)
      (Finset.mem_image.mpr ⟨{0, 1}, by simp [Sinks], by decide⟩))

/-- **Explicit Residual Orbit Representative `34,440` (`16a.md` §3):**
Source masks `{ab, abc}` (`s = 136`), sink masks `{a, b, abc}` (`t = 134`), `M = ∅`. -/
theorem theta3_residual_34440_genInvTNEq :
    GenInvTNEq theta222Inc
      (exactPremSet theta222Inc (sepHubPrem (nat8ToFamily 136) (nat8ToFamily 134) ∅))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  apply genInvTNEq_mArm3_to_theta222
  let U : Finset (Fin 3) := {0, 1}
  let Sinks : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 1, 2}}
  have hPremU : (sourceScope U, sourceBdry U) ∈
      exactPremSet (thetaMArmInc 3) (sepHubPrem (nat8ToFamily 136) (nat8ToFamily 134) ∅) := by
    rw [← boundaryLegs_sourceScope U]
    refine Finset.mem_image.mpr ⟨sourceScope U, ?_, rfl⟩
    rw [← srcScope_eq_sourceScope]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨U, by decide, rfl⟩))
  have hPremUd : (sourceScope (insert 2 U), sourceBdry (insert 2 U)) ∈
      exactPremSet (thetaMArmInc 3) (sepHubPrem (nat8ToFamily 136) (nat8ToFamily 134) ∅) := by
    rw [← boundaryLegs_sourceScope (insert 2 U)]
    refine Finset.mem_image.mpr ⟨sourceScope (insert 2 U), ?_, rfl⟩
    rw [← srcScope_eq_sourceScope]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨insert 2 U, by decide, rfl⟩))
  have hPremSinks : ∀ M ∈ Sinks, (sinkScope M, sinkBdry M) ∈
      exactPremSet (thetaMArmInc 3) (sepHubPrem (nat8ToFamily 136) (nat8ToFamily 134) ∅) := by
    intro M hM
    rw [← boundaryLegs_sinkScope M]
    refine Finset.mem_image.mpr ⟨sinkScope M, ?_, rfl⟩
    rw [← snkScope_eq_sinkScope]
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨M, ?_, rfl⟩))
    simp only [Sinks, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;> decide
  exact theta_adjacentSource_genInvTNEq_of_projTallPath U 2 (by decide) hPremU hPremUd Sinks hPremSinks
    (projTallPath_ab_skip_c (Sinks.image (·.erase 2))
      (Finset.mem_image.mpr ⟨{0}, by simp [Sinks], by decide⟩)
      (Finset.mem_image.mpr ⟨{1}, by simp [Sinks], by decide⟩)
      (Finset.mem_image.mpr ⟨{0, 1, 2}, by simp [Sinks], by decide⟩))

/-! #### Computable Switch-Path, Tall-Path, & Branch-and-Bound Verifiers (Zero `native_decide`) -/

private lemma shr_and_one_eq_testBit' (n k : Nat) :
    ((n >>> k) &&& 1 == 1) = n.testBit k := by
  have hlt : (n >>> k) &&& 1 < 2 := by
    have : ((n >>> k) &&& 1) ≤ 1 := Nat.and_le_right
    omega
  rw [Nat.testBit, Nat.and_comm 1]
  cases h : (n >>> k) &&& 1 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private lemma mem_nat3ToMask_testBit (m : Nat) (a : Fin 3) :
    a ∈ nat3ToMask m ↔ m.testBit a.val = true := by
  rw [mem_nat3ToMask_iff, shr_and_one_eq_testBit']

private lemma mem_nat8ToFamily_testBit (s : Nat) (U : Finset (Fin 3)) :
    U ∈ nat8ToFamily s ↔ s.testBit (maskToNat3 U) = true := by
  rw [mem_nat8ToFamily_iff, shr_and_one_eq_testBit']

private lemma shr_and_one_eq_ite_nat3 (m : Nat) (a : Fin 3) :
    ((m >>> a.val) &&& 1) = if a ∈ nat3ToMask m then 1 else 0 := by
  have hlt : (m >>> a.val) &&& 1 < 2 := by
    have : ((m >>> a.val) &&& 1) ≤ 1 := Nat.and_le_right
    omega
  simp only [mem_nat3ToMask_iff]
  cases h : (m >>> a.val) &&& 1 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; simp

private def checkSwitchStep3 (s t st : Nat) (step : Bool × Nat) : Option Nat :=
  let (side, mask) := step
  if mask < 8 && (if side then t else s).testBit mask then
    let blk := (if side then 2 else 1) ||| (mask <<< 2)
    if (st &&& blk) == 0 || (st &&& blk) == blk then some (st ^^^ blk)
    else none
  else none

private def checkSwitchPath3Aux (s t : Nat) : Nat → List (Bool × Nat) → Bool
  | st, [] => st == 31
  | st, step :: rest =>
    match checkSwitchStep3 s t st step with
    | some st' => checkSwitchPath3Aux s t st' rest
    | none => false

private def checkSwitchPath3 (s t : Nat) (path : List (Bool × Nat)) : Bool :=
  checkSwitchPath3Aux s t 0 path

private lemma genInvTNEq_of_checkSwitchPath3 (s t : Nat) (path : List (Bool × Nat))
    (h : checkSwitchPath3 s t path = true) :
    GenInvTNEq theta222Inc
      (exactPremSet theta222Inc (sepHubPrem (nat8ToFamily s) (nat8ToFamily t) ∅))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  let Prem := exactPremSet theta222Inc (sepHubPrem (nat8ToFamily s) (nat8ToFamily t) ∅)
  let colOf (st : Nat) : Fin 5 → Bool := fun e => st.testBit e.val
  have hStep : ∀ (st st' : Nat) (step : Bool × Nat),
      checkSwitchStep3 s t st step = some st' →
      GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc (colOf st))
        (fullExprMixed theta222Inc (colOf st')) := by
    intro st st' ⟨side, mask⟩ hchk
    unfold checkSwitchStep3 at hchk
    dsimp only at hchk
    have h1 : (mask < 8 && (if side then t else s).testBit mask) = true := by
      by_contra hc; simp [hc] at hchk
    simp only [h1, ↓reduceIte] at hchk
    have h2 : ((st &&& ((if side then 2 else 1) ||| (mask <<< 2))) == 0 ||
        (st &&& ((if side then 2 else 1) ||| (mask <<< 2))) == ((if side then 2 else 1) ||| (mask <<< 2))) = true := by
      by_contra hc; simp [hc] at hchk
    simp only [h2, ↓reduceIte] at hchk
    injection hchk with hst'
    subst hst'
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨hmaskLt, hBit⟩
    let U : Finset (Fin 3) := nat3ToMask mask
    let A : Finset (Fin 5) := if side then snkScope U else srcScope U
    have hAMem : A ∈ sepHubPrem (nat8ToFamily s) (nat8ToFamily t) ∅ := by
      have hU : U ∈ nat8ToFamily (if side then t else s) := by
        rw [mem_nat8ToFamily_testBit, maskToNat3_nat3ToMask hmaskLt]
        exact hBit
      cases side
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨U, hU, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨U, hU, rfl⟩))
    let blk : Nat := (if side then 2 else 1) ||| (mask <<< 2)
    have hBlkBit : ∀ e : Fin 5, blk.testBit e.val = decide (e ∈ A) := by
      intro e
      have hMaskTest : ∀ a : Fin 3, mask.testBit a.val = decide (a ∈ U) := fun a => by
        cases hb : mask.testBit a.val <;> simp [U, mem_nat3ToMask_testBit, hb]
      have h1tb : ∀ k ∈ [1, 2, 3, 4], (1 : Nat).testBit k = false := by decide
      have h2tb : (2 : Nat).testBit 1 = true ∧ ∀ k ∈ [2, 3, 4], (2 : Nat).testBit k = false := by decide
      have hArmNe0 : ∀ a : Fin 3, armSite a ≠ 0 := by decide
      have hArmNe1 : ∀ a : Fin 3, armSite a ≠ 1 := by decide
      fin_cases e
      · cases side <;> simp [blk, A, srcScope, snkScope, hArmNe0]
      · cases side <;> simp [blk, A, srcScope, snkScope, hArmNe1, h1tb 1 (by decide), h2tb.1]
      · change blk.testBit 2 = decide (armSite 0 ∈ A)
        cases side <;>
          simp [blk, A, armSite_mem_srcScope, armSite_mem_snkScope,
            h1tb 2 (by decide), h2tb.2 2 (by decide), ← hMaskTest 0]
      · change blk.testBit 3 = decide (armSite 1 ∈ A)
        cases side <;>
          simp [blk, A, armSite_mem_srcScope, armSite_mem_snkScope,
            h1tb 3 (by decide), h2tb.2 3 (by decide), ← hMaskTest 1]
      · change blk.testBit 4 = decide (armSite 2 ∈ A)
        cases side <;>
          simp [blk, A, armSite_mem_srcScope, armSite_mem_snkScope,
            h1tb 4 (by decide), h2tb.2 4 (by decide), ← hMaskTest 2]
    have hPMem : (A, boundaryLegs theta222Inc A) ∈ Prem :=
      Finset.mem_image.mpr ⟨A, hAMem, rfl⟩
    change ((st &&& blk == 0) || (st &&& blk == blk)) = true at h2
    change GenInvTNEq theta222Inc Prem
      (fullExprMixed theta222Inc (colOf st))
      (fullExprMixed theta222Inc (colOf (st ^^^ blk)))
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h2
    rcases h2 with hZero | hFull
    · refine genInvTNEq_switch_step hPMem (fun l => by simp [boundaryLegs]) (b := false) ?_ ?_ ?_
      · intro e he
        have hb := congrArg (fun n => n.testBit e.val) hZero
        rw [Nat.testBit_and, Nat.zero_testBit, hBlkBit e, decide_eq_true he, Bool.and_true] at hb
        exact hb
      · intro e he
        have hb := congrArg (fun n => n.testBit e.val) hZero
        rw [Nat.testBit_and, Nat.zero_testBit, hBlkBit e, decide_eq_true he, Bool.and_true] at hb
        dsimp only [colOf]
        rw [Nat.testBit_xor, hb, hBlkBit e, decide_eq_true he]; rfl
      · intro e he
        dsimp only [colOf]
        rw [Nat.testBit_xor, hBlkBit e, decide_eq_false he, Bool.xor_false]
    · refine genInvTNEq_switch_step hPMem (fun l => by simp [boundaryLegs]) (b := true) ?_ ?_ ?_
      · intro e he
        have hb := congrArg (fun n => n.testBit e.val) hFull
        rw [Nat.testBit_and, hBlkBit e, decide_eq_true he, Bool.and_true] at hb
        exact hb
      · intro e he
        have hb := congrArg (fun n => n.testBit e.val) hFull
        rw [Nat.testBit_and, hBlkBit e, decide_eq_true he, Bool.and_true] at hb
        dsimp only [colOf]
        rw [Nat.testBit_xor, hb, hBlkBit e, decide_eq_true he]; rfl
      · intro e he
        dsimp only [colOf]
        rw [Nat.testBit_xor, hBlkBit e, decide_eq_false he, Bool.xor_false]
  have hAux : ∀ (st : Nat) (p : List (Bool × Nat)),
      checkSwitchPath3Aux s t st p = true →
      GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc (colOf st))
        (fullExprMixed theta222Inc (colOf 31)) := by
    intro st p; revert st
    induction p with
    | nil =>
      intro st hchk
      have hEq : st = 31 := by simpa [checkSwitchPath3Aux] using hchk
      subst hEq; exact .refl _
    | cons step rest ih =>
      intro st hchk
      unfold checkSwitchPath3Aux at hchk
      cases hst : checkSwitchStep3 s t st step with
      | none => simp [hst] at hchk
      | some st' =>
        rw [hst] at hchk
        exact (hStep st st' step hst).trans (ih st' hchk)
  have h0 : colOf 0 = fun _ => false := funext fun e => by fin_cases e <;> decide
  have h31 : colOf 31 = fun _ => true := funext fun e => by fin_cases e <;> decide
  have hMid := hAux 0 path h
  rw [h0, h31] at hMid
  exact (fullExprMixed_const false).symm.trans (hMid.trans (fullExprMixed_const true))

private def checkTallStep3 (u t : Nat) (w : Bool) (h0 h1 h2 : Nat) (mask : Nat) :
    Option (Bool × Nat × Nat × Nat) :=
  if mask < 8 && t.testBit mask then
    let b0 := mask &&& 1
    let b1 := (mask >>> 1) &&& 1
    let b2 := (mask >>> 2) &&& 1
    let l0 := 1 + (u &&& 1)
    let l1 := 1 + ((u >>> 1) &&& 1)
    let l2 := 1 + ((u >>> 2) &&& 1)
    if !w then
      let n0 := h0 + b0; let n1 := h1 + b1; let n2 := h2 + b2
      if n0 ≤ l0 && n1 ≤ l1 && n2 ≤ l2 then some (true, n0, n1, n2) else none
    else
      if b0 ≤ h0 && b1 ≤ h1 && b2 ≤ h2 then
        some (false, h0 - b0, h1 - b1, h2 - b2)
      else none
  else none

private def checkTallPath3Aux (u t : Nat) : Bool → Nat → Nat → Nat → List Nat → Bool
  | w, h0, h1, h2, [] => w && h0 == 1 && h1 == 1 && h2 == 1
  | w, h0, h1, h2, mask :: rest =>
    match checkTallStep3 u t w h0 h1 h2 mask with
    | some (w', n0, n1, n2) => checkTallPath3Aux u t w' n0 n1 n2 rest
    | none => false

private def checkTallPath3 (u t : Nat) (path : List Nat) : Bool :=
  u < 8 && checkTallPath3Aux u t false (u &&& 1) ((u >>> 1) &&& 1) ((u >>> 2) &&& 1) path

private lemma tallPath_of_checkTallPath3 (u t : Nat) (path : List Nat)
    (h : checkTallPath3 u t path = true) :
    Relation.ReflTransGen (tallSinkAdj (nat3ToMask u) (nat8ToFamily t))
      (tallTarget (nat3ToMask u) false) (tallTarget (nat3ToMask u) true) := by
  unfold checkTallPath3 at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨huLt, hAux⟩
  let U := nat3ToMask u
  let Sinks := nat8ToFamily t
  have hBitU : ∀ a : Fin 3, ((u >>> a.val) &&& 1) = if a ∈ U then 1 else 0 :=
    shr_and_one_eq_ite_nat3 u
  have hAuxWalk : ∀ (p : List Nat) (w : Bool) (h0 h1 h2 : Nat)
      (hl0 : h0 < if (0 : Fin 3) ∈ U then 3 else 2)
      (hl1 : h1 < if (1 : Fin 3) ∈ U then 3 else 2)
      (hl2 : h2 < if (2 : Fin 3) ∈ U then 3 else 2),
      checkTallPath3Aux u t w h0 h1 h2 p = true →
      Relation.ReflTransGen (tallSinkAdj U Sinks)
        (w, fun i : Fin 3 => match i with
          | ⟨0, _⟩ => ⟨h0, hl0⟩ | ⟨1, _⟩ => ⟨h1, hl1⟩ | ⟨2, _⟩ => ⟨h2, hl2⟩)
        (tallTarget U true) := by
    intro p; induction p with
    | nil =>
      intro w h0 h1 h2 hl0 hl1 hl2 hchk
      simp only [checkTallPath3Aux, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      have hEq : (true, fun i : Fin 3 => match i with
            | ⟨0, _⟩ => (⟨1, hl0⟩ : Fin _) | ⟨1, _⟩ => ⟨1, hl1⟩ | ⟨2, _⟩ => ⟨1, hl2⟩) =
          tallTarget U true := by
        unfold tallTarget
        exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
      rw [hEq]
    | cons mask rest ih =>
      intro w h0 h1 h2 hl0 hl1 hl2 hchk
      unfold checkTallPath3Aux at hchk
      cases hst : checkTallStep3 u t w h0 h1 h2 mask with
      | none => simp [hst] at hchk
      | some res =>
        rcases res with ⟨w', n0, n1, n2⟩
        rw [hst] at hchk
        unfold checkTallStep3 at hst
        dsimp only at hst
        split_ifs at hst with hM hw hBounds hBounds2
        · injection hst with hEqRes
          have hw' : w' = true := by simpa using congrArg Prod.fst hEqRes |>.symm
          have hn0 : n0 = h0 + (mask &&& 1) := by simpa using congrArg (fun x => x.2.1) hEqRes |>.symm
          have hn1 : n1 = h1 + ((mask >>> 1) &&& 1) := by simpa using congrArg (fun x => x.2.2.1) hEqRes |>.symm
          have hn2 : n2 = h2 + ((mask >>> 2) &&& 1) := by simpa using congrArg (fun x => x.2.2.2) hEqRes |>.symm
          have hwF : w = false := by cases w <;> simp_all
          rw [Bool.and_eq_true, decide_eq_true_eq] at hM
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds
          have h0U := hBitU 0; have h1U := hBitU 1; have h2U := hBitU 2
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.shiftRight_zero] at h0U h1U h2U
          have hB0 : h0 + (mask &&& 1) ≤ 1 + (u &&& 1) := hBounds.1.1
          have hB1 : h1 + ((mask >>> 1) &&& 1) ≤ 1 + ((u >>> 1) &&& 1) := hBounds.1.2
          have hB2 : h2 + ((mask >>> 2) &&& 1) ≤ 1 + ((u >>> 2) &&& 1) := hBounds.2
          rw [h0U] at hB0; rw [h1U] at hB1; rw [h2U] at hB2
          have hnl0 : n0 < if (0 : Fin 3) ∈ U then 3 else 2 := by
            rw [hn0]; by_cases h : (0 : Fin 3) ∈ U <;> simp [h] at hB0 ⊢ <;> omega
          have hnl1 : n1 < if (1 : Fin 3) ∈ U then 3 else 2 := by
            rw [hn1]; by_cases h : (1 : Fin 3) ∈ U <;> simp [h] at hB1 ⊢ <;> omega
          have hnl2 : n2 < if (2 : Fin 3) ∈ U then 3 else 2 := by
            rw [hn2]; by_cases h : (2 : Fin 3) ∈ U <;> simp [h] at hB2 ⊢ <;> omega
          have hMaskSinks : nat3ToMask mask ∈ Sinks := by
            rw [mem_nat8ToFamily_testBit, maskToNat3_nat3ToMask hM.1]; exact hM.2
          have hBitM : ∀ a : Fin 3, ((mask >>> a.val) &&& 1) = if a ∈ nat3ToMask mask then 1 else 0 :=
            shr_and_one_eq_ite_nat3 mask
          have hEdge : tallSinkAdj U Sinks
              (w, fun i : Fin 3 => match i with | ⟨0, _⟩ => ⟨h0, hl0⟩ | ⟨1, _⟩ => ⟨h1, hl1⟩ | ⟨2, _⟩ => ⟨h2, hl2⟩)
              (w', fun i : Fin 3 => match i with | ⟨0, _⟩ => ⟨n0, hnl0⟩ | ⟨1, _⟩ => ⟨n1, hnl1⟩ | ⟨2, _⟩ => ⟨n2, hnl2⟩) := by
            refine Or.inl ⟨hwF, hw', nat3ToMask mask, hMaskSinks, fun i => ?_⟩
            fin_cases i
            · have := hBitM 0; simp only [Fin.val_zero, Nat.shiftRight_zero] at this; dsimp; omega
            · have := hBitM 1; simp only [Fin.val_one] at this; dsimp; omega
            · have := hBitM 2; simp only [Fin.val_two] at this; dsimp; omega
          exact Relation.ReflTransGen.head hEdge (ih w' n0 n1 n2 hnl0 hnl1 hnl2 hchk)
        · injection hst with hEqRes
          have hw' : w' = false := by simpa using congrArg Prod.fst hEqRes |>.symm
          have hn0 : n0 = h0 - (mask &&& 1) := by simpa using congrArg (fun x => x.2.1) hEqRes |>.symm
          have hn1 : n1 = h1 - ((mask >>> 1) &&& 1) := by simpa using congrArg (fun x => x.2.2.1) hEqRes |>.symm
          have hn2 : n2 = h2 - ((mask >>> 2) &&& 1) := by simpa using congrArg (fun x => x.2.2.2) hEqRes |>.symm
          have hwT : w = true := by cases w <;> simp_all
          rw [Bool.and_eq_true, decide_eq_true_eq] at hM
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds2
          have hnl0 : n0 < if (0 : Fin 3) ∈ U then 3 else 2 := by omega
          have hnl1 : n1 < if (1 : Fin 3) ∈ U then 3 else 2 := by omega
          have hnl2 : n2 < if (2 : Fin 3) ∈ U then 3 else 2 := by omega
          have hMaskSinks : nat3ToMask mask ∈ Sinks := by
            rw [mem_nat8ToFamily_testBit, maskToNat3_nat3ToMask hM.1]; exact hM.2
          have hBitM : ∀ a : Fin 3, ((mask >>> a.val) &&& 1) = if a ∈ nat3ToMask mask then 1 else 0 :=
            shr_and_one_eq_ite_nat3 mask
          have hEdge : tallSinkAdj U Sinks
              (w, fun i : Fin 3 => match i with | ⟨0, _⟩ => ⟨h0, hl0⟩ | ⟨1, _⟩ => ⟨h1, hl1⟩ | ⟨2, _⟩ => ⟨h2, hl2⟩)
              (w', fun i : Fin 3 => match i with | ⟨0, _⟩ => ⟨n0, hnl0⟩ | ⟨1, _⟩ => ⟨n1, hnl1⟩ | ⟨2, _⟩ => ⟨n2, hnl2⟩) := by
            refine Or.inr ⟨hwT, hw', nat3ToMask mask, hMaskSinks, fun i => ?_⟩
            fin_cases i
            · have := hBitM 0; simp only [Fin.val_zero, Nat.shiftRight_zero] at this; dsimp; omega
            · have := hBitM 1; simp only [Fin.val_one] at this; dsimp; omega
            · have := hBitM 2; simp only [Fin.val_two] at this; dsimp; omega
          exact Relation.ReflTransGen.head hEdge (ih w' n0 n1 n2 hnl0 hnl1 hnl2 hchk)
  have h0U := hBitU 0; have h1U := hBitU 1; have h2U := hBitU 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.shiftRight_zero] at h0U h1U h2U
  have hl0 : (u &&& 1) < if (0 : Fin 3) ∈ U then 3 else 2 := by by_cases h : (0 : Fin 3) ∈ U <;> simp [h] at h0U ⊢ <;> omega
  have hl1 : ((u >>> 1) &&& 1) < if (1 : Fin 3) ∈ U then 3 else 2 := by by_cases h : (1 : Fin 3) ∈ U <;> simp [h] at h1U ⊢ <;> omega
  have hl2 : ((u >>> 2) &&& 1) < if (2 : Fin 3) ∈ U then 3 else 2 := by by_cases h : (2 : Fin 3) ∈ U <;> simp [h] at h2U ⊢ <;> omega
  have hWalk := hAuxWalk path false (u &&& 1) ((u >>> 1) &&& 1) ((u >>> 2) &&& 1) hl0 hl1 hl2 hAux
  have hStartEq : (false, fun i : Fin 3 => match i with
      | ⟨0, _⟩ => (⟨u &&& 1, hl0⟩ : Fin _) | ⟨1, _⟩ => ⟨(u >>> 1) &&& 1, hl1⟩ | ⟨2, _⟩ => ⟨(u >>> 2) &&& 1, hl2⟩) =
      tallTarget U false := by
    unfold tallTarget; congr 1; funext i; fin_cases i
    · apply Fin.ext; dsimp; rw [h0U]
    · apply Fin.ext; dsimp; rw [h1U]
    · apply Fin.ext; dsimp; rw [h2U]
  rwa [hStartEq] at hWalk

private lemma genInvTNEq_of_checkTallPath3_src (s t u : Nat) (path : List Nat)
    (hu : s.testBit u = true) (h : checkTallPath3 u t path = true) :
    GenInvTNEq theta222Inc
      (exactPremSet theta222Inc (sepHubPrem (nat8ToFamily s) (nat8ToFamily t) ∅))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  have huLt : u < 8 := by
    unfold checkTallPath3 at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  have hTall := theta_oneSource_genInvTNEq_of_tallPath (nat3ToMask u) (nat8ToFamily t)
    (tallPath_of_checkTallPath3 u t path h)
  have hSub : exactPremSet (thetaMArmInc 3) (oneSourcePrem (nat3ToMask u) (nat8ToFamily t)) ⊆
      exactPremSet (thetaMArmInc 3) (sepHubPrem (nat8ToFamily s) (nat8ToFamily t) ∅) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
    refine Finset.mem_image.mpr ⟨A, ?_, rfl⟩
    simp only [oneSourcePrem, Finset.mem_insert, Finset.mem_image] at hA
    rcases hA with rfl | ⟨V, hV, rfl⟩
    · rw [← srcScope_eq_sourceScope]
      have huMem : nat3ToMask u ∈ nat8ToFamily s := by
        rw [mem_nat8ToFamily_testBit, maskToNat3_nat3ToMask huLt]; exact hu
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨nat3ToMask u, huMem, rfl⟩))
    · rw [← snkScope_eq_sinkScope]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨V, hV, rfl⟩))
  exact genInvTNEq_mArm3_to_theta222 (GenInvTNEq.mono hSub hTall)

/-- The 20 switch minimal positive orbit representatives for `M = ∅` (`16a.md` §3). -/
private def minPosSwReps3 : List (Nat × List (Bool × Nat)) :=
  [ (279, [(true,0),(false,1),(false,0),(false,2),(false,0),(false,4)]),
    (281, [(true,0),(false,3),(false,0),(false,4)]),
    (286, [(true,0),(false,3),(false,1),(false,4),(false,2),(false,3)]),
    (298, [(true,0),(false,3),(false,1),(false,5)]),
    (384, [(true,0),(false,7)]),
    (533, [(true,1),(false,2),(false,0),(false,4)]),
    (538, [(true,1),(false,4),(false,1),(false,3)]),
    (555, [(false,0),(true,1),(false,1),(false,3),(false,1),(false,5)]),
    (557, [(true,1),(false,2),(false,3),(false,2),(false,0),(false,5)]),
    (576, [(true,1),(false,6)]),
    (643, [(false,0),(true,1),(false,1),(false,7)]),
    (652, [(true,1),(false,2),(false,3),(false,7)]),
    (681, [(false,7),(false,3),(false,0),(true,1),(false,5),(false,7)]),
    (790, [(true,1),(true,0),(false,2),(false,1),(true,1),(false,4)]),
    (809, [(true,0),(false,3),(false,0),(true,1),(true,0),(false,5)]),
    (2083, [(false,0),(true,3),(false,1),(false,5)]),
    (2183, [(false,0),(true,3),(false,1),(false,0),(false,2),(false,7)]),
    (2185, [(false,0),(true,3),(false,3),(false,7)]),
    (2601, [(false,0),(true,3),(false,3),(false,5),(true,1),(true,3)]),
    (2694, [(true,1),(false,2),(true,3),(true,1),(false,1),(false,7)]) ]

/-- The 2 one-source tall minimal positive orbit representatives for `M = ∅`. -/
private def minPosTallSReps3 : List (Nat × Nat × List Nat) :=
  [ (3712, 7, [1, 3, 2]),
    (27264, 7, [1, 3, 1, 5, 6]) ]

/-- The 6 one-sink tall minimal positive orbit representatives for `M = ∅`. -/
private def minPosTallTReps3 : List (Nat × Nat × List Nat) :=
  [ (2092, 3, [2, 3, 5]),
    (2190, 3, [1, 3, 2, 3, 7]),
    (2214, 3, [2, 1, 5, 7, 5]),
    (2272, 3, [5, 7, 6]),
    (32920, 7, [3, 7, 4]),
    (33000, 7, [3, 7, 5, 7, 6]) ]

private def minPosResidReps3 : List Nat := [26760, 34440]

private def minPosReps3 : List Nat :=
  minPosSwReps3.map Prod.fst ++ minPosTallSReps3.map Prod.fst ++
  minPosTallTReps3.map Prod.fst ++ minPosResidReps3

private lemma minPosSw3_check :
    minPosSwReps3.all (fun p => checkSwitchPath3 (p.1 &&& 255) (p.1 >>> 8) p.2) = true := by
  decide

private lemma minPosTallS3_check :
    minPosTallSReps3.all (fun p => (p.1 &&& 255).testBit p.2.1 && checkTallPath3 p.2.1 (p.1 >>> 8) p.2.2) = true := by
  decide

private lemma minPosTallT3_check :
    minPosTallTReps3.all (fun p => (p.1 >>> 8).testBit p.2.1 && checkTallPath3 p.2.1 (p.1 &&& 255) p.2.2) = true := by
  decide

/-- Expand a 16-bit representative under the 12 `S_3 × ℤ/2` symmetries of `Θ(2,2,2)`. -/
private def expandRep3 (r : Nat) : List Nat :=
  let s := r &&& 255
  let t := r >>> 8
  (List.range 6).flatMap (fun pIdx =>
    let s' := actSubset3 pIdx 0 s
    let t' := actSubset3 pIdx 0 t
    [s' ||| (t' <<< 8), t' ||| (s' <<< 8)])

private def minPosAll3 : List Nat := minPosReps3.flatMap expandRep3

private lemma actSubset3_lt256 (pIdx s : Nat) : actSubset3 pIdx 0 s < 256 := by
  have hFold : ∀ (xs : List Nat) (acc : Nat), acc < 256 →
      xs.foldl (fun a v => a ||| (1 <<< actVertex3 pIdx 0 v)) acc < 256 := by
    intro xs; induction xs with
    | nil => intro acc ha; exact ha
    | cons x xs ih =>
      intro acc ha
      apply ih
      have hV : actVertex3 pIdx 0 x < 8 := actVertex3_lt (by omega)
      have hShift : (1 <<< actVertex3 pIdx 0 x) < 256 := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) hV
      exact Nat.or_lt_two_pow (n := 8) (by omega) (by omega)
  exact hFold _ 0 (by omega)

private lemma low8_or_shl8 {a b : Nat} (ha : a < 256) : (a ||| (b <<< 8)) &&& 255 = a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · have h255 : (255 : Nat).testBit i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hge : ¬ (8 ≤ i) := by omega
    simp [h255, hge]
  · have h255 : (255 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
      calc 255 < 2 ^ 8 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
    have haF : a.testBit i = false := Nat.testBit_lt_two_pow (by
      calc a < 2 ^ 8 := ha
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
    simp [h255, haF]

private lemma high8_or_shl8 {a b : Nat} (ha : a < 256) : (a ||| (b <<< 8)) >>> 8 = b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have haF : a.testBit (8 + i) = false := Nat.testBit_lt_two_pow (by
    calc a < 2 ^ 8 := ha
      _ ≤ 2 ^ (8 + i) := Nat.pow_le_pow_right (by omega) (by omega))
  simp [haF]

private lemma genInvTNEq_of_mem_minPosAll3 {m : Nat} (hm : m ∈ minPosAll3) :
    GenInvTNEq theta222Inc
      (exactPremSet theta222Inc (sepHubPrem (nat8ToFamily (m &&& 255)) (nat8ToFamily (m >>> 8)) ∅))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  rcases List.mem_flatMap.mp hm with ⟨r, hr, hmExp⟩
  -- First prove `GenInvTNEq` for the representative `r`!
  have hRep : GenInvTNEq theta222Inc
      (exactPremSet theta222Inc (sepHubPrem (nat8ToFamily (r &&& 255)) (nat8ToFamily (r >>> 8)) ∅))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
    simp only [minPosReps3, List.mem_append, List.mem_map] at hr
    rcases hr with ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | hrRes
    · have hchk := List.all_eq_true.mp minPosSw3_check p hp
      exact genInvTNEq_of_checkSwitchPath3 (p.1 &&& 255) (p.1 >>> 8) p.2 hchk
    · have hchk := List.all_eq_true.mp minPosTallS3_check p hp
      rw [Bool.and_eq_true] at hchk
      exact genInvTNEq_of_checkTallPath3_src (p.1 &&& 255) (p.1 >>> 8) p.2.1 p.2.2 hchk.1 hchk.2
    · have hchk := List.all_eq_true.mp minPosTallT3_check p hp
      rw [Bool.and_eq_true] at hchk
      exact theta222_sym_hubSwap
        (genInvTNEq_of_checkTallPath3_src (p.1 >>> 8) (p.1 &&& 255) p.2.1 p.2.2 hchk.1 hchk.2)
    · simp only [minPosResidReps3, List.mem_cons, List.not_mem_nil, or_false] at hrRes
      rcases hrRes with rfl | rfl
      · exact theta3_residual_26760_genInvTNEq
      · exact theta3_residual_34440_genInvTNEq
  -- Transport `hRep` along `(pIdx, hubSwap)`!
  unfold expandRep3 at hmExp
  rcases List.mem_flatMap.mp hmExp with ⟨pIdx, _, hmPair⟩
  have hPerm : GenInvTNEq theta222Inc
      (exactPremSet theta222Inc
        (sepHubPrem (nat8ToFamily (actSubset3 pIdx 0 (r &&& 255)))
          (nat8ToFamily (actSubset3 pIdx 0 (r >>> 8))) ∅))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
    have h1 := theta222_sym_perm (fin3PermOfIdx pIdx) hRep
    have hEqSym : ∀ F : Finset (Finset (Fin 3)),
        F.image (symMask3 (fin3PermOfIdx pIdx) (nat3ToMask 0)) = F.image (·.image (fin3PermOfIdx pIdx)) := by
      intro F; apply Finset.image_congr; intro U _
      have h0 : nat3ToMask 0 = ∅ := by decide
      simp [symMask3, h0]
    rw [nat8ToFamily_actSubset3 (by omega), nat8ToFamily_actSubset3 (by omega), hEqSym, hEqSym]
    simpa using h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmPair
  rcases hmPair with rfl | rfl
  · rw [low8_or_shl8 (actSubset3_lt256 pIdx _), high8_or_shl8 (actSubset3_lt256 pIdx _)]
    exact hPerm
  · rw [low8_or_shl8 (actSubset3_lt256 pIdx _), high8_or_shl8 (actSubset3_lt256 pIdx _)]
    exact theta222_sym_hubSwap hPerm

/-- The 32 maximal negative certificates `(mask, kind, w0, w1, w2, a, b)` for `M = ∅`:
`kind = 0` (`t = 0`), `kind = 1` (`s = 0`), `kind = 2` (`ZMod 2`), `kind = 3` (`ZMod 3`). -/
private def maxNegCerts3 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (255,   0, 0,0,0, 0,0), (3855,  2, 0,0,1, 0,0), (5761,  3, 1,1,1, 0,1), (6241,  3, 1,1,2, 0,2),
    (6278,  3, 1,1,2, 1,2), (9289,  3, 1,2,1, 0,2), (9362,  3, 1,2,1, 1,2), (10562, 3, 1,2,2, 1,0),
    (13107, 2, 0,1,0, 0,0), (15555, 2, 0,1,1, 0,1), (16937, 3, 1,2,2, 0,1), (17044, 3, 1,2,2, 2,1),
    (18724, 3, 1,2,1, 2,0), (21845, 2, 1,0,0, 0,0), (23205, 2, 1,0,1, 0,1), (24856, 3, 1,1,2, 2,0),
    (26265, 2, 1,1,0, 0,1), (26753, 3, 1,1,1, 0,2), (26985, 2, 1,1,1, 0,0), (33046, 3, 1,1,1, 1,0),
    (33128, 3, 1,1,1, 2,0), (34328, 3, 1,1,2, 2,1), (37412, 3, 1,2,1, 2,1), (37954, 3, 1,2,2, 1,2),
    (38550, 2, 1,1,1, 1,1), (39270, 2, 1,1,0, 1,0), (42330, 2, 1,0,1, 1,0), (43690, 2, 1,0,0, 1,1),
    (49980, 2, 0,1,1, 1,0), (52428, 2, 0,1,0, 1,1), (61680, 2, 0,0,1, 1,1), (65280, 1, 0,0,0, 0,0) ]

private def checkMaxNegCert3 (c : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (mask, kind, w0, w1, w2, a, b) := c
  let s := mask &&& 255
  let t := mask >>> 8
  if kind == 0 then t == 0
  else if kind == 1 then s == 0
  else if kind == 2 || kind == 3 then
    let p := kind
    let score (j : Nat) : Nat :=
      ((if j.testBit 0 then w0 else 0) + (if j.testBit 1 then w1 else 0) + (if j.testBit 2 then w2 else 0)) % p
    ((a + b) % p != (w0 + w1 + w2) % p) &&
    (List.range 8).all (fun j =>
      (!s.testBit j || score j == a % p) && (!t.testBit j || score j == b % p))
  else false

private lemma maxNegCerts3_valid : maxNegCerts3.all checkMaxNegCert3 = true := by decide

private lemma not_inIntSiteSpan_of_maxNegCert3 {S T : Finset (Finset (Fin 3))}
    {c : Nat × Nat × Nat × Nat × Nat × Nat × Nat} (hc : c ∈ maxNegCerts3)
    (hSub : ((familyToNat8 S ||| (familyToNat8 T <<< 8)) &&& c.1) =
            (familyToNat8 S ||| (familyToNat8 T <<< 8))) :
    ¬ InIntSiteSpan S T ∅ := by
  have hVal := List.all_eq_true.mp maxNegCerts3_valid c hc
  rcases c with ⟨mask, kind, w0, w1, w2, a, b⟩
  dsimp only at hSub hVal
  have hSsub : ∀ U ∈ S, (mask &&& 255).testBit (maskToNat3 U) = true := by
    intro U hU
    have hlt := maskToNat3_lt U
    have hbit := congrArg (fun n => n.testBit (maskToNat3 U)) hSub
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft] at hbit
    have hSbit : (familyToNat8 S).testBit (maskToNat3 U) = true := by
      have := familyToNat8_testBit S ⟨maskToNat3 U, hlt⟩
      simpa [nat3ToMask_maskToNat3, hU] using this
    have hge : ¬ (8 ≤ maskToNat3 U) := by omega
    simp only [hSbit, hge, decide_false, Bool.false_and, Bool.or_false, Bool.true_and] at hbit
    have h255 : (255 : Nat).testBit (maskToNat3 U) = true := by
      have : maskToNat3 U = 0 ∨ maskToNat3 U = 1 ∨ maskToNat3 U = 2 ∨ maskToNat3 U = 3 ∨
             maskToNat3 U = 4 ∨ maskToNat3 U = 5 ∨ maskToNat3 U = 6 ∨ maskToNat3 U = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    rw [Nat.testBit_and, hbit, h255]; rfl
  have hTsub : ∀ V ∈ T, (mask >>> 8).testBit (maskToNat3 V) = true := by
    intro V hV
    have hlt := maskToNat3_lt V
    have hbit := congrArg (fun n => n.testBit (8 + maskToNat3 V)) hSub
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft] at hbit
    have hTbit : (familyToNat8 T).testBit (maskToNat3 V) = true := by
      have := familyToNat8_testBit T ⟨maskToNat3 V, hlt⟩
      simpa [nat3ToMask_maskToNat3, hV] using this
    have hS0 : (familyToNat8 S).testBit (8 + maskToNat3 V) = false :=
      Nat.testBit_lt_two_pow (by
        calc familyToNat8 S < 2 ^ 8 := familyToNat8_lt S
          _ ≤ 2 ^ (8 + maskToNat3 V) := Nat.pow_le_pow_right (by omega) (by omega))
    simp only [hS0, Nat.le_add_right, decide_true, Nat.add_sub_cancel_left, Bool.true_and,
      hTbit, Bool.false_or] at hbit
    rw [Nat.testBit_shiftRight]; exact hbit
  unfold checkMaxNegCert3 at hVal
  dsimp only at hVal
  split_ifs at hVal with hk0 hk1 hk23
  · have ht0 : mask >>> 8 = 0 := by simpa using hVal
    have hTe : T = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨V, hV⟩
      have := hTsub V hV; rw [ht0, Nat.zero_testBit] at this; exact absurd this (by decide)
    exact sepHub_not_span_of_empty (R := ℤ) (Or.inr hTe)
  · have hs0 : mask &&& 255 = 0 := by simpa using hVal
    have hSe : S = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨U, hU⟩
      have := hSsub U hU; rw [hs0, Nat.zero_testBit] at this; exact absurd this (by decide)
    exact sepHub_not_span_of_empty (R := ℤ) (Or.inl hSe)
  · -- `kind = 2` or `kind = 3`: dot-product obstruction over `ZMod kind`!
    have hModObs : ∀ (p : ℕ) [NeZero p], p = kind →
        (∀ hSpan : ∃ coef : Finset (Fin 5) → ZMod p,
          (∑ A ∈ sepHubPrem S T ∅, coef A • siteInd (ZMod p) A) = allOnesSite (ZMod p), False) := by
      intro p _ hp hSpan
      subst hp
      rw [Bool.and_eq_true] at hVal
      rcases hVal with ⟨hNeMod, hAll8⟩
      let φ : Fin 5 → ZMod p := ![-(a : ZMod p), -(b : ZMod p), (w0 : ZMod p), (w1 : ZMod p), (w2 : ZMod p)]
      have hDotZero : ∀ A ∈ sepHubPrem S T ∅, (∑ e : Fin 5, siteInd (ZMod p) A e * φ e) = 0 := by
        intro A hA
        simp only [sepHubPrem, Finset.image_empty, Finset.union_empty, Finset.mem_union,
          Finset.mem_image] at hA
        have hArmSum : ∀ U : Finset (Fin 3),
            (∑ e : Fin 5, siteInd (ZMod p) (U.image armSite) e * φ e) =
              (((if (maskToNat3 U).testBit 0 then w0 else 0) +
                (if (maskToNat3 U).testBit 1 then w1 else 0) +
                (if (maskToNat3 U).testBit 2 then w2 else 0) : ℕ) : ZMod p) := by
          intro U
          have h0 : (maskToNat3 U).testBit 0 = decide ((0 : Fin 3) ∈ U) := by
            have := mem_nat3ToMask_testBit (maskToNat3 U) 0
            rw [nat3ToMask_maskToNat3] at this
            cases hb : (maskToNat3 U).testBit 0 <;> simp [this, hb]
          have h1 : (maskToNat3 U).testBit 1 = decide ((1 : Fin 3) ∈ U) := by
            have := mem_nat3ToMask_testBit (maskToNat3 U) 1
            rw [nat3ToMask_maskToNat3] at this
            cases hb : (maskToNat3 U).testBit 1 <;> simp [this, hb]
          have h2 : (maskToNat3 U).testBit 2 = decide ((2 : Fin 3) ∈ U) := by
            have := mem_nat3ToMask_testBit (maskToNat3 U) 2
            rw [nat3ToMask_maskToNat3] at this
            cases hb : (maskToNat3 U).testBit 2 <;> simp [this, hb]
          rw [Fin.sum_univ_five]
          have hn0 : (0 : Fin 5) ∉ U.image armSite := fun h => by
            rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; fin_cases x <;> exact absurd hx (by decide)
          have hn1 : (1 : Fin 5) ∉ U.image armSite := fun h => by
            rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; fin_cases x <;> exact absurd hx (by decide)
          have ha0 : (2 : Fin 5) ∈ U.image armSite ↔ (0 : Fin 3) ∈ U := by
            simp [armSite]; constructor
            · rintro ⟨x, hx, hEq⟩; fin_cases x <;> (try exact hx) <;> exact absurd hEq (by decide)
            · intro h; exact ⟨0, h, rfl⟩
          have ha1 : (3 : Fin 5) ∈ U.image armSite ↔ (1 : Fin 3) ∈ U := by
            simp [armSite]; constructor
            · rintro ⟨x, hx, hEq⟩; fin_cases x <;> (try exact hx) <;> exact absurd hEq (by decide)
            · intro h; exact ⟨1, h, rfl⟩
          have ha2 : (4 : Fin 5) ∈ U.image armSite ↔ (2 : Fin 3) ∈ U := by
            simp [armSite]; constructor
            · rintro ⟨x, hx, hEq⟩; fin_cases x <;> (try exact hx) <;> exact absurd hEq (by decide)
            · intro h; exact ⟨2, h, rfl⟩
          simp only [siteInd, hn0, hn1, ha0, ha1, ha2, h0, h1, h2, φ, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, zero_mul, zero_add]
          by_cases b0 : (0 : Fin 3) ∈ U <;> by_cases b1 : (1 : Fin 3) ∈ U <;> by_cases b2 : (2 : Fin 3) ∈ U <;>
            simp [b0, b1, b2]
        rcases hA with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
        · have hj := List.all_eq_true.mp hAll8 (maskToNat3 U) (List.mem_range.mpr (maskToNat3_lt U))
          rw [Bool.and_eq_true] at hj
          have hsj := hj.1
          rw [hSsub U hU] at hsj
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hsj
          have hSplit : (∑ e : Fin 5, siteInd (ZMod p) (srcScope U) e * φ e) =
              φ 0 + ∑ e : Fin 5, siteInd (ZMod p) (U.image armSite) e * φ e := by
            rw [Fin.sum_univ_five, Fin.sum_univ_five]
            have hn0 : (0 : Fin 5) ∉ U.image armSite := fun h => by
              rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; fin_cases x <;> exact absurd hx (by decide)
            have hn1 : (1 : Fin 5) ∉ U.image armSite := fun h => by
              rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; fin_cases x <;> exact absurd hx (by decide)
            simp [srcScope, siteInd, hn0, hn1]; ring
          rw [hSplit, hArmSum U]
          have hCastEq : (((if (maskToNat3 U).testBit 0 then w0 else 0) +
                (if (maskToNat3 U).testBit 1 then w1 else 0) +
                (if (maskToNat3 U).testBit 2 then w2 else 0) : ℕ) : ZMod p) = (a : ZMod p) := by
            rw [← ZMod.natCast_mod _ p, ← ZMod.natCast_mod a p, hsj]
          rw [hCastEq]; simp [φ]
        · have hj := List.all_eq_true.mp hAll8 (maskToNat3 V) (List.mem_range.mpr (maskToNat3_lt V))
          rw [Bool.and_eq_true] at hj
          have htj := hj.2
          rw [hTsub V hV] at htj
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at htj
          have hSplit : (∑ e : Fin 5, siteInd (ZMod p) (snkScope V) e * φ e) =
              φ 1 + ∑ e : Fin 5, siteInd (ZMod p) (V.image armSite) e * φ e := by
            rw [Fin.sum_univ_five, Fin.sum_univ_five]
            have hn0 : (0 : Fin 5) ∉ V.image armSite := fun h => by
              rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; fin_cases x <;> exact absurd hx (by decide)
            have hn1 : (1 : Fin 5) ∉ V.image armSite := fun h => by
              rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; fin_cases x <;> exact absurd hx (by decide)
            simp [snkScope, siteInd, hn0, hn1]; ring
          rw [hSplit, hArmSum V]
          have hCastEq : (((if (maskToNat3 V).testBit 0 then w0 else 0) +
                (if (maskToNat3 V).testBit 1 then w1 else 0) +
                (if (maskToNat3 V).testBit 2 then w2 else 0) : ℕ) : ZMod p) = (b : ZMod p) := by
            rw [← ZMod.natCast_mod _ p, ← ZMod.natCast_mod b p, htj]
          rw [hCastEq]; simp [φ]
      rcases hSpan with ⟨coef, hEq⟩
      have hLHS : (∑ e : Fin 5, allOnesSite (ZMod p) e * φ e) = 0 := by
        rw [← hEq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro A hA
        simp_rw [mul_assoc, ← Finset.mul_sum, hDotZero A hA, mul_zero]
      have hRHS : (∑ e : Fin 5, allOnesSite (ZMod p) e * φ e) ≠ 0 := by
        rw [Fin.sum_univ_five]
        simp only [allOnesSite, one_mul, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        intro h0
        have hEqZ : ((a + b : ℕ) : ZMod p) = ((w0 + w1 + w2 : ℕ) : ZMod p) := by
          push_cast; linear_combination -h0
        rw [← ZMod.natCast_mod (a + b) p, ← ZMod.natCast_mod (w0 + w1 + w2) p] at hEqZ
        have hModEq : (a + b) % p = (w0 + w1 + w2) % p := by
          have hv := congrArg ZMod.val hEqZ
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos p)),
               ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos p))] at hv
        simp [hModEq] at hNeMod
      exact hRHS hLHS
    intro hInt
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hk23
    rcases hk23 with rfl | rfl
    · exact hModObs 2 rfl hInt.toZMod2
    · exact hModObs 3 rfl hInt.toZMod3

/-- Recursive branch-and-bound interval checker on `[lo, hi] ⊆ [0, 65535]`. -/
private def findDiffBit (diff n0 : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    let b := 15 - k
    if diff.testBit b && !n0.testBit b then some b else findDiffBit diff n0 k

/-- Binary divide-and-conquer range checker (depth `k`, zero `maxRecDepth` spikes under `by decide`). -/
private def checkRangePow2 (P : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => P lo
  | k + 1, lo => checkRangePow2 P k lo && checkRangePow2 P k (lo + (1 <<< k))

private lemma checkRangePow2_sound (P : Nat → Bool) :
    ∀ (k lo : Nat), checkRangePow2 P k lo = true →
      ∀ x, lo ≤ x → x < lo + (1 <<< k) → P x = true := by
  intro k; induction k with
  | zero =>
    intro lo h x h1 h2
    have hx : x = lo := by simp [Nat.shiftLeft_eq] at h2; omega
    subst hx; exact h
  | succ k ih =>
    intro lo h x h1 h2
    unfold checkRangePow2 at h
    rw [Bool.and_eq_true] at h
    have hPow : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases hlt : x < lo + (1 <<< k)
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + (1 <<< k)) h.2 x (by omega) (by omega)

/-- The 216 deduplicated minimal positive masks for `M = ∅`, chunked into 16 short lists (depth ≤ 30). -/
private def minPosDedup3Chunks : List (List Nat) :=
  [ [279, 281, 286, 293, 298, 310, 323, 332, 342, 368, 384, 533, 538, 550],
    [555, 557, 569, 576, 643, 652, 681, 688, 790, 809, 1043, 1052, 1056, 1094],
    [1099, 1101, 1113, 1157, 1162, 1225, 1232, 1302, 1353, 1808, 2064, 2083, 2092, 2117],
    [2122, 2183, 2185, 2190, 2214, 2246, 2272, 2601, 2694, 2848, 3145, 3206, 3392, 3712],
    [4103, 4104, 4148, 4178, 4195, 4197, 4209, 4241, 4258, 4292, 4321, 4374, 4449, 4868],
    [5378, 5635, 5637, 5649, 5889, 6401, 6658, 7172, 7681, 8196, 8203, 8248, 8273, 8290],
    [8339, 8346, 8353, 8370, 8392, 8402, 8745, 8850, 8968, 9473, 9730, 10499, 10506, 10530],
    [10753, 11010, 11272, 11522, 12385, 12434, 12608, 12928, 13328, 13825, 14368, 14594, 16386, 16397],
    [16433, 16472, 16484, 16533, 16540, 16552, 16564, 16577, 16596, 17153, 17481, 17556, 17672, 17924],
    [18693, 18700, 18756, 18952, 19204, 19457, 19716, 20577, 20628, 20768, 21008, 21632, 22017, 22592],
    [22788, 24849, 24880, 24912, 25120, 25360, 25664, 25872, 26760, 26784, 26816, 27264, 27776, 28673],
    [28944, 30848, 32769, 32782, 32818, 32852, 32874, 32876, 32888, 32920, 32932, 32962, 33000, 33538],
    [34052, 34314, 34316, 34440, 34568, 34920, 34950, 35080, 35332, 35842, 36360, 37136, 37410, 37424],
    [37536, 37664, 37956, 37968, 38080, 38208, 39040, 39456, 40000, 41064, 41106, 41248, 41488, 42112],
    [42504, 43072, 43266, 45058, 45600, 46144, 49256, 49300, 49472, 49792, 50192, 50696, 51232, 51460],
    [53252, 53792, 54336, 57352, 57616, 59520] ]

private lemma minPosDedup3Chunks_sub :
    minPosDedup3Chunks.all (fun ch => ch.all (fun m =>
      minPosReps3.any (fun r => (expandRep3 r).any (fun y => y == m)))) = true := by decide

private lemma mem_minPosAll3_of_chunk {ch : List Nat} {m : Nat}
    (hch : ch ∈ minPosDedup3Chunks) (hm : m ∈ ch) : m ∈ minPosAll3 := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp minPosDedup3Chunks_sub ch hch) m hm
  rcases List.any_eq_true.mp h1 with ⟨r, hr, hy⟩
  rcases List.any_eq_true.mp hy with ⟨y, hyExp, hEq⟩
  rw [beq_iff_eq] at hEq; subst hEq
  exact List.mem_flatMap.mpr ⟨r, hr, hyExp⟩

private def checkInterval : Nat → Nat → Nat → List Nat → List (List Nat) → Bool
  | 0, lo, hi, negs, poss =>
    poss.any (fun ch => ch.any (fun m => (lo &&& m) == m)) ||
    (negs.filter (fun m => (lo &&& m) == lo)).any (fun m => (hi &&& m) == hi)
  | fuel' + 1, lo, hi, negs, poss =>
    if poss.any (fun ch => ch.any (fun m => (lo &&& m) == m)) then true
    else
      let negs' := negs.filter (fun m => (lo &&& m) == lo)
      if negs'.any (fun m => (hi &&& m) == hi) then true
      else match negs' with
      | [] => false
      | n0 :: _ =>
        let poss' := poss.map (fun ch => ch.filter (fun m => (m &&& hi) == m))
        match findDiffBit (hi ^^^ lo) n0 16 with
        | none => false
        | some b =>
          let bit := 1 <<< b
          checkInterval fuel' (lo ||| bit) hi negs' poss' &&
          checkInterval fuel' lo (hi ^^^ bit) negs' poss'

private lemma findDiffBit_spec (diff n0 : Nat) :
    ∀ k b, findDiffBit diff n0 k = some b →
      b < 16 ∧ diff.testBit b = true ∧ n0.testBit b = false := by
  intro k; induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro b h
    unfold findDiffBit at h
    dsimp only at h
    split_ifs at h with hc
    · injection h with hb; subst hb
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨by omega, hc.1, hc.2⟩
    · exact ih b h

private lemma land_eq_left_iff (a b : Nat) :
    (a &&& b) = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i ha
    have := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_and, ha, Bool.true_and] at this; exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

private lemma checkInterval_sound :
    ∀ (fuel lo hi : Nat) (negs : List Nat) (poss : List (List Nat)),
      checkInterval fuel lo hi negs poss = true →
      ∀ x : Nat, (lo &&& x) = lo → (x &&& hi) = x →
        (∃ ch ∈ poss, ∃ m ∈ ch, (m &&& x) = m) ∨ (∃ n ∈ negs, (x &&& n) = x) := by
  intro fuel; induction fuel with
  | zero =>
    intro lo hi negs poss h x hLo hHi
    unfold checkInterval at h
    rw [Bool.or_eq_true] at h
    rcases h with hP | hN
    · rw [List.any_eq_true] at hP
      rcases hP with ⟨ch, hch, hP'⟩
      rw [List.any_eq_true] at hP'
      rcases hP' with ⟨m, hm, hlm⟩
      rw [beq_iff_eq] at hlm
      rw [land_eq_left_iff] at hLo
      left; refine ⟨ch, hch, m, hm, (land_eq_left_iff m x).mpr fun i hi_m => hLo i ?_⟩
      have hb := congrArg (fun n => n.testBit i) hlm
      rw [Nat.testBit_and, hi_m, Bool.and_true] at hb
      exact hb
    · rw [List.any_eq_true] at hN
      rcases hN with ⟨n, hn, hhn⟩
      rw [List.mem_filter] at hn
      rw [beq_iff_eq, land_eq_left_iff] at hhn
      rw [land_eq_left_iff] at hHi
      right; exact ⟨n, hn.1, (land_eq_left_iff x n).mpr fun i hix => hhn i (hHi i hix)⟩
  | succ fuel ih =>
    intro lo hi negs poss h x hLo hHi
    unfold checkInterval at h
    dsimp only at h
    split_ifs at h with hP hN
    · rw [List.any_eq_true] at hP
      rcases hP with ⟨ch, hch, hP'⟩
      rw [List.any_eq_true] at hP'
      rcases hP' with ⟨m, hm, hlm⟩
      rw [beq_iff_eq] at hlm
      rw [land_eq_left_iff] at hLo
      left; refine ⟨ch, hch, m, hm, (land_eq_left_iff m x).mpr fun i hi_m => hLo i ?_⟩
      have hb := congrArg (fun n => n.testBit i) hlm
      rw [Nat.testBit_and, hi_m, Bool.and_true] at hb
      exact hb
    · rw [List.any_eq_true] at hN
      rcases hN with ⟨n, hn, hhn⟩
      rw [List.mem_filter] at hn
      rw [beq_iff_eq, land_eq_left_iff] at hhn
      rw [land_eq_left_iff] at hHi
      right; exact ⟨n, hn.1, (land_eq_left_iff x n).mpr fun i hix => hhn i (hHi i hix)⟩
    · cases hNegs : negs.filter (fun m => (lo &&& m) == lo) with
      | nil => simp [hNegs] at h
      | cons n0 nrest =>
        rw [hNegs] at h; dsimp only at h
        cases hFind : findDiffBit (hi ^^^ lo) n0 16 with
        | none => simp [hFind] at h
        | some b =>
          rw [hFind] at h; dsimp only at h
          rw [Bool.and_eq_true] at h
          rcases findDiffBit_spec (hi ^^^ lo) n0 16 b hFind with ⟨_, hDiffB, _⟩
          have hLoHi : ∀ i, lo.testBit i = true → hi.testBit i = true := fun i hli =>
            (land_eq_left_iff x hi).mp hHi i ((land_eq_left_iff lo x).mp hLo i hli)
          have hHiB : hi.testBit b = true := by
            rw [Nat.testBit_xor] at hDiffB
            cases hhb : hi.testBit b <;> cases hlb : lo.testBit b
            · simp [hhb, hlb] at hDiffB
            · exact absurd (hLoHi b hlb) (by simp [hhb])
            · rfl
            · simp [hhb, hlb] at hDiffB
          by_cases hxb : x.testBit b = true
          · have hLo' : ((lo ||| (1 <<< b)) &&& x) = (lo ||| (1 <<< b)) := by
              rw [land_eq_left_iff]; intro i hi_or
              rw [Nat.testBit_or, Nat.testBit_shiftLeft] at hi_or
              rcases Bool.or_eq_true _ _ |>.mp hi_or with hlo_i | hbit_i
              · exact (land_eq_left_iff lo x).mp hLo i hlo_i
              · have hib : i = b := by
                  rw [Bool.and_eq_true, decide_eq_true_eq] at hbit_i
                  have h1 := hbit_i.2
                  have hsub : i - b = 0 := by
                    by_contra hne
                    have : (1 : Nat).testBit (i - b) = false := Nat.testBit_lt_two_pow (by
                      calc 1 < 2 ^ 1 := by decide
                        _ ≤ 2 ^ (i - b) := Nat.pow_le_pow_right (by omega) (by omega))
                    rw [this] at h1; exact absurd h1 (by decide)
                  omega
                subst hib; exact hxb
            rcases ih (lo ||| (1 <<< b)) hi (n0 :: nrest)
                (poss.map (fun ch => ch.filter (fun m => (m &&& hi) == m))) h.1 x hLo' hHi with
              ⟨ch', hch', m, hm, hmx⟩ | ⟨n, hn, hxn⟩
            · rcases List.mem_map.mp hch' with ⟨ch, hch, rfl⟩
              exact Or.inl ⟨ch, hch, m, (List.mem_filter.mp hm).1, hmx⟩
            · rw [← hNegs, List.mem_filter] at hn; exact Or.inr ⟨n, hn.1, hxn⟩
          · have hxbF : x.testBit b = false := Bool.eq_false_iff.mpr hxb
            have hHi' : (x &&& (hi ^^^ (1 <<< b))) = x := by
              rw [land_eq_left_iff]; intro i hxi
              rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
              have hhi_i : hi.testBit i = true := (land_eq_left_iff x hi).mp hHi i hxi
              have hne : i ≠ b := fun hEq => by subst hEq; rw [hxbF] at hxi; exact absurd hxi (by decide)
              have hbitF : (decide (b ≤ i) && (1 : Nat).testBit (i - b)) = false := by
                by_cases hle : b ≤ i
                · have hpos : 1 ≤ i - b := by omega
                  have : (1 : Nat).testBit (i - b) = false := Nat.testBit_lt_two_pow (by
                    calc 1 < 2 ^ 1 := by decide
                      _ ≤ 2 ^ (i - b) := Nat.pow_le_pow_right (by omega) hpos)
                  simp [hle, this]
                · simp [hle]
              rw [hhi_i, hbitF]; rfl
            rcases ih lo (hi ^^^ (1 <<< b)) (n0 :: nrest)
                (poss.map (fun ch => ch.filter (fun m => (m &&& hi) == m))) h.2 x hLo hHi' with
              ⟨ch', hch', m, hm, hmx⟩ | ⟨n, hn, hxn⟩
            · rcases List.mem_map.mp hch' with ⟨ch, hch, rfl⟩
              exact Or.inl ⟨ch, hch, m, (List.mem_filter.mp hm).1, hmx⟩
            · rw [← hNegs, List.mem_filter] at hn; exact Or.inr ⟨n, hn.1, hxn⟩

private def maxNegMasks3 : List Nat := maxNegCerts3.map Prod.fst

private def splitBounds3 (idx : Nat) : Nat × Nat :=
  let bits : List Nat := [0, 1, 7, 8, 15]
  (List.range 5).foldl (fun (lo, hi) k =>
    let b := bits.getD k 0
    if idx.testBit k then (lo ||| (1 <<< b), hi)
    else (lo, hi ^^^ (1 <<< b))) (0, 65535)

private def checkChunk3 (idx : Nat) : Bool :=
  let (lo, hi) := splitBounds3 idx
  checkInterval 16 lo hi maxNegMasks3 minPosDedup3Chunks

set_option maxHeartbeats 2000000 in
private lemma checkChunk3_0_7 : checkRangePow2 checkChunk3 3 0 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma checkChunk3_8_15 : checkRangePow2 checkChunk3 3 8 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma checkChunk3_16_23 : checkRangePow2 checkChunk3 3 16 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma checkChunk3_24_31 : checkRangePow2 checkChunk3 3 24 = true := by decide

private lemma checkChunk3_all (idx : Nat) (h : idx < 32) : checkChunk3 idx = true := by
  by_cases h1 : idx < 8
  · exact checkRangePow2_sound checkChunk3 3 0 checkChunk3_0_7 idx (by omega) (by simp [Nat.shiftLeft_eq]; omega)
  · by_cases h2 : idx < 16
    · exact checkRangePow2_sound checkChunk3 3 8 checkChunk3_8_15 idx (by omega) (by simp [Nat.shiftLeft_eq]; omega)
    · by_cases h3 : idx < 24
      · exact checkRangePow2_sound checkChunk3 3 16 checkChunk3_16_23 idx (by omega) (by simp [Nat.shiftLeft_eq]; omega)
      · exact checkRangePow2_sound checkChunk3 3 24 checkChunk3_24_31 idx (by omega) (by simp [Nat.shiftLeft_eq]; omega)

/-- Every 16-bit no-midpoint separate-hub family `x < 65536` either contains one of the 216
minimal positive masks or lies inside one of the 32 maximal negative certificates! -/
private lemma theta3_noMid_cover (x : Nat) (hx : x < 65536) :
    (∃ m ∈ minPosAll3, (m &&& x) = m) ∨ (∃ c ∈ maxNegCerts3, (x &&& c.1) = x) := by
  let idx : Nat :=
    (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 2 else 0) +
    (if x.testBit 7 then 4 else 0) + (if x.testBit 8 then 8 else 0) +
    (if x.testBit 15 then 16 else 0)
  have hIdxLt : idx < 32 := by
    dsimp only [idx]
    split_ifs <;> omega
  have hChunk := checkChunk3_all idx hIdxLt
  unfold checkChunk3 at hChunk
  have hBounds : ((splitBounds3 idx).1 &&& x) = (splitBounds3 idx).1 ∧
      (x &&& (splitBounds3 idx).2) = x := by
    have hTestBit : ∀ i < 16,
        ((splitBounds3 idx).1.testBit i = true → x.testBit i = true) ∧
        (x.testBit i = true → (splitBounds3 idx).2.testBit i = true) := by
      have hSpec : ∀ (b0 b1 b7 b8 b15 : Bool),
          let j := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
            (if b7 then 4 else 0) + (if b8 then 8 else 0) + (if b15 then 16 else 0)
          (List.range 16).all (fun i =>
            (!(splitBounds3 j).1.testBit i ||
              (if i == 0 then b0 else if i == 1 then b1 else if i == 7 then b7
               else if i == 8 then b8 else if i == 15 then b15 else false)) &&
            (!(if i == 0 then b0 else if i == 1 then b1 else if i == 7 then b7
               else if i == 8 then b8 else if i == 15 then b15 else true) ||
              (splitBounds3 j).2.testBit i)) = true := by
        decide
      intro i hi
      have hAll : ((!(splitBounds3 idx).1.testBit i ||
            (if i == 0 then x.testBit 0 else if i == 1 then x.testBit 1 else if i == 7 then x.testBit 7
             else if i == 8 then x.testBit 8 else if i == 15 then x.testBit 15 else false)) &&
          (!(if i == 0 then x.testBit 0 else if i == 1 then x.testBit 1 else if i == 7 then x.testBit 7
             else if i == 8 then x.testBit 8 else if i == 15 then x.testBit 15 else true) ||
            (splitBounds3 idx).2.testBit i)) = true :=
        List.all_eq_true.mp (hSpec (x.testBit 0) (x.testBit 1) (x.testBit 7) (x.testBit 8) (x.testBit 15))
          i (List.mem_range.mpr hi)
      rw [Bool.and_eq_true] at hAll
      rcases hAll with ⟨hL, hR⟩
      constructor
      · intro h1
        rw [h1] at hL; simp only [Bool.not_true, Bool.false_or] at hL
        by_cases h0 : i = 0; · subst h0; exact hL
        by_cases h1' : i = 1; · subst h1'; exact hL
        by_cases h7 : i = 7; · subst h7; exact hL
        by_cases h8 : i = 8; · subst h8; exact hL
        by_cases h15 : i = 15; · subst h15; exact hL
        have hF : (if i == 0 then x.testBit 0 else if i == 1 then x.testBit 1 else if i == 7 then x.testBit 7
            else if i == 8 then x.testBit 8 else if i == 15 then x.testBit 15 else false) = false := by
          simp [h0, h1', h7, h8, h15]
        rw [hF] at hL; cases hL
      · intro hxi
        have hT : (if i == 0 then x.testBit 0 else if i == 1 then x.testBit 1 else if i == 7 then x.testBit 7
            else if i == 8 then x.testBit 8 else if i == 15 then x.testBit 15 else true) = true := by
          by_cases h0 : i = 0; · subst h0; exact hxi
          by_cases h1' : i = 1; · subst h1'; exact hxi
          by_cases h7 : i = 7; · subst h7; exact hxi
          by_cases h8 : i = 8; · subst h8; exact hxi
          by_cases h15 : i = 15; · subst h15; exact hxi
          simp [h0, h1', h7, h8, h15]
        rw [hT] at hR; simpa using hR
    have hLoLt : (splitBounds3 idx).1 < 65536 := by
      have : (List.range 32).all (fun j => decide ((splitBounds3 j).1 < 65536)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp this idx (List.mem_range.mpr hIdxLt))
    constructor
    · rw [land_eq_left_iff]; intro i hi
      by_cases hlt : i < 16
      · exact (hTestBit i hlt).1 hi
      · have hF : (splitBounds3 idx).1.testBit i = false := Nat.testBit_lt_two_pow (by
          calc (splitBounds3 idx).1 < 2 ^ 16 := hLoLt
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
        rw [hF] at hi; exact absurd hi (by decide)
    · rw [land_eq_left_iff]; intro i hi
      by_cases hlt : i < 16
      · exact (hTestBit i hlt).2 hi
      · have hF : x.testBit i = false := Nat.testBit_lt_two_pow (by
          calc x < 2 ^ 16 := hx
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
        rw [hF] at hi; exact absurd hi (by decide)
  rcases checkInterval_sound 16 (splitBounds3 idx).1 (splitBounds3 idx).2 maxNegMasks3 minPosDedup3Chunks
      hChunk x hBounds.1 hBounds.2 with ⟨ch, hch, m, hm, hmx⟩ | ⟨n, hn, hxn⟩
  · exact Or.inl ⟨m, mem_minPosAll3_of_chunk hch hm, hmx⟩
  · rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
    exact Or.inr ⟨c, hc, hxn⟩

/-- Complete pure compilation for ALL `M = ∅` separate-hub `Θ(2,2,2)` families! -/
private lemma theta3_noMid_inIntSiteSpan_to_genInvTNEq
    (S T : Finset (Finset (Fin 3))) (hInt : InIntSiteSpan S T ∅) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T ∅))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  let x : Nat := familyToNat8 S ||| (familyToNat8 T <<< 8)
  have hxLt : x < 65536 := by
    have hS := familyToNat8_lt S; have hT := familyToNat8_lt T
    have hSh : familyToNat8 T <<< 8 < 65536 := by rw [Nat.shiftLeft_eq]; omega
    exact Nat.or_lt_two_pow (n := 16) (by omega) (by omega)
  rcases theta3_noMid_cover x hxLt with ⟨m, hm, hmx⟩ | ⟨c, hc, hxc⟩
  · have hM := genInvTNEq_of_mem_minPosAll3 hm
    have hSub : exactPremSet theta222Inc (sepHubPrem (nat8ToFamily (m &&& 255)) (nat8ToFamily (m >>> 8)) ∅) ⊆
        exactPremSet theta222Inc (sepHubPrem S T ∅) := by
      have hSubS : nat8ToFamily (m &&& 255) ⊆ S := by
        intro U hU
        rw [mem_nat8ToFamily_testBit] at hU
        have hlt := maskToNat3_lt U
        have hmBit : m.testBit (maskToNat3 U) = true := by
          rw [Nat.testBit_and] at hU; exact (Bool.and_eq_true _ _ |>.mp hU).1
        have hxBit : x.testBit (maskToNat3 U) = true := (land_eq_left_iff m x).mp hmx _ hmBit
        rw [Nat.testBit_or, Nat.testBit_shiftLeft] at hxBit
        have hge : ¬ (8 ≤ maskToNat3 U) := by omega
        simp only [hge, decide_false, Bool.false_and, Bool.or_false] at hxBit
        have := familyToNat8_testBit S ⟨maskToNat3 U, hlt⟩
        rw [hxBit, nat3ToMask_maskToNat3] at this
        exact of_decide_eq_true this.symm
      have hSubT : nat8ToFamily (m >>> 8) ⊆ T := by
        intro V hV
        rw [mem_nat8ToFamily_testBit] at hV
        have hlt := maskToNat3_lt V
        have hmBit : m.testBit (8 + maskToNat3 V) = true := by
          rwa [Nat.testBit_shiftRight] at hV
        have hxBit : x.testBit (8 + maskToNat3 V) = true := (land_eq_left_iff m x).mp hmx _ hmBit
        rw [Nat.testBit_or, Nat.testBit_shiftLeft] at hxBit
        have hS0 : (familyToNat8 S).testBit (8 + maskToNat3 V) = false :=
          Nat.testBit_lt_two_pow (by
            calc familyToNat8 S < 2 ^ 8 := familyToNat8_lt S
              _ ≤ 2 ^ (8 + maskToNat3 V) := Nat.pow_le_pow_right (by omega) (by omega))
        simp only [hS0, Nat.le_add_right, decide_true, Nat.add_sub_cancel_left, Bool.true_and,
          Bool.false_or] at hxBit
        have := familyToNat8_testBit T ⟨maskToNat3 V, hlt⟩
        rw [hxBit, nat3ToMask_maskToNat3] at this
        exact of_decide_eq_true this.symm
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
      refine Finset.mem_image.mpr ⟨A, ?_, rfl⟩
      simp only [sepHubPrem, Finset.image_empty, Finset.union_empty, Finset.mem_union,
        Finset.mem_image] at hA ⊢
      rcases hA with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
      · exact Or.inl ⟨U, hSubS hU, rfl⟩
      · exact Or.inr ⟨V, hSubT hV, rfl⟩
    exact GenInvTNEq.mono hSub hM
  · exact absurd hInt (not_inIntSiteSpan_of_maxNegCert3 hc hxc)

/-! #### Observed-Midpoint Lifting (`M ≠ ∅`) for `Θ(2,2,2)` -/

/-- Lift a single monochromatic switch step on the unobserved sites (ignoring observed midpoints `M`)
directly into `GenInvTNEq` on `theta222Inc` by toggling the needed observed singletons! -/
private lemma theta222_observedMid_switch_step
    {S T : Finset (Finset (Fin 3))} {M : Finset (Fin 3)}
    {side : Bool} {U : Finset (Fin 3)}
    (hU : if side then U ∈ T else U ∈ S)
    {c₁ c₂ : Fin 5 → Bool} {b : Bool}
    (h1 : ∀ e ∈ (if side then snkScope (U \ M) else srcScope (U \ M)), c₁ e = b)
    (h2 : ∀ e ∈ (if side then snkScope (U \ M) else srcScope (U \ M)), c₂ e = !b)
    (hout : ∀ e ∉ (if side then snkScope (U \ M) else srcScope (U \ M)), e ∉ M.image armSite → c₁ e = c₂ e)
    (hMid : ∀ i ∈ M, c₁ (armSite i) = false ∧ c₂ (armSite i) = false) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
      (fullExprMixed theta222Inc c₁) (fullExprMixed theta222Inc c₂) := by
  let Prem := exactPremSet theta222Inc (sepHubPrem S T M)
  have hFlipObs : ∀ (col : Fin 5 → Bool) (i : Fin 3), i ∈ M →
      GenInvTNEq theta222Inc Prem
        (fullExprMixed theta222Inc col)
        (fullExprMixed theta222Inc (Function.update col (armSite i) (!col (armSite i)))) := by
    intro col i hiM
    have hP : ({armSite i}, boundaryLegs theta222Inc {armSite i}) ∈ Prem :=
      Finset.mem_image.mpr ⟨{armSite i},
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiM, rfl⟩), rfl⟩
    refine genInvTNEq_switch_step hP (fun l => by simp [boundaryLegs]) (b := col (armSite i))
      (fun e he => by rw [Finset.mem_singleton.mp he])
      (fun e he => by rw [Finset.mem_singleton.mp he, Function.update_self])
      (fun e he => by rw [Function.update_of_ne (fun h => he (Finset.mem_singleton.mpr h))])
  have hAlignList : ∀ (l : List (Fin 3)), (∀ i ∈ l, i ∈ M) →
      ∀ (col₁ col₂ : Fin 5 → Bool),
      (∀ e : Fin 5, (∀ i ∈ l, e ≠ armSite i) → col₁ e = col₂ e) →
      GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc col₁) (fullExprMixed theta222Inc col₂) := by
    intro l; induction l with
    | nil =>
      intro _ col₁ col₂ hEq
      have hFun : col₁ = col₂ := funext fun e => hEq e (fun _ h => absurd h (by simp))
      rw [hFun]; exact .refl _
    | cons a rest ih =>
      intro hSub col₁ col₂ hEq
      have haM : a ∈ M := hSub a (List.mem_cons_self ..)
      let colMid := Function.update col₁ (armSite a) (col₂ (armSite a))
      have hStep1 : GenInvTNEq theta222Inc Prem
          (fullExprMixed theta222Inc col₁) (fullExprMixed theta222Inc colMid) := by
        by_cases hsame : col₁ (armSite a) = col₂ (armSite a)
        · have : colMid = col₁ := funext fun e => by
            by_cases he : e = armSite a
            · subst he; simp [colMid, hsame]
            · simp [colMid, Function.update_of_ne he]
          rw [this]; exact .refl _
        · have hnot : col₂ (armSite a) = !col₁ (armSite a) := by
            cases hc1 : col₁ (armSite a) <;> cases hc2 : col₂ (armSite a) <;> simp_all
          rw [show colMid = Function.update col₁ (armSite a) (!col₁ (armSite a)) by simp [colMid, hnot]]
          exact hFlipObs col₁ a haM
      have hStep2 : GenInvTNEq theta222Inc Prem
          (fullExprMixed theta222Inc colMid) (fullExprMixed theta222Inc col₂) :=
        ih (fun x hx => hSub x (List.mem_cons_of_mem a hx)) colMid col₂ (fun e he => by
          by_cases hea : e = armSite a
          · subst hea; simp [colMid]
          · simp [colMid, Function.update_of_ne hea]
            exact hEq e (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi'; exact hea; exact he i hi'))
      exact hStep1.trans hStep2
  let A_orig : Finset (Fin 5) := if side then snkScope U else srcScope U
  let c1' : Fin 5 → Bool := fun e => if e ∈ (U ∩ M).image armSite then b else c₁ e
  let c2' : Fin 5 → Bool := fun e => if e ∈ (U ∩ M).image armSite then !b else c₂ e
  have hPre : GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc c₁) (fullExprMixed theta222Inc c1') :=
    hAlignList (U ∩ M).toList (fun i hi => (Finset.mem_inter.mp (Finset.mem_toList.mp hi)).2) c₁ c1'
      (fun e he => by
        have hNot : e ∉ (U ∩ M).image armSite := by
          rintro hmem; rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
          exact he i (Finset.mem_toList.mpr hi) rfl
        simp only [c1', hNot, ↓reduceIte])
  have hPost : GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc c2') (fullExprMixed theta222Inc c₂) :=
    hAlignList (U ∩ M).toList (fun i hi => (Finset.mem_inter.mp (Finset.mem_toList.mp hi)).2) c2' c₂
      (fun e he => by
        have hNot : e ∉ (U ∩ M).image armSite := by
          rintro hmem; rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
          exact he i (Finset.mem_toList.mpr hi) rfl
        simp only [c2', hNot, ↓reduceIte])
  have hPorig : (A_orig, boundaryLegs theta222Inc A_orig) ∈ Prem := by
    refine Finset.mem_image.mpr ⟨A_orig, ?_, rfl⟩
    cases side
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨U, hU, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨U, hU, rfl⟩))
  have hSw : GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc c1') (fullExprMixed theta222Inc c2') := by
    refine genInvTNEq_switch_step hPorig (fun l => by simp [boundaryLegs]) (b := b) ?_ ?_ ?_
    · intro e he
      by_cases heM : e ∈ (U ∩ M).image armSite
      · simp only [c1', heM, ↓reduceIte]
      · simp only [c1', heM, ↓reduceIte]
        apply h1 e
        cases side <;> simp only [A_orig, Bool.false_eq_true, ↓reduceIte, srcScope, snkScope,
          Finset.mem_insert, Finset.mem_image] at he ⊢
        · rcases he with rfl | ⟨i, hiU, rfl⟩
          · exact Or.inl rfl
          · right; refine ⟨i, Finset.mem_sdiff.mpr ⟨hiU, fun hiM => heM (Finset.mem_image.mpr ⟨i, Finset.mem_inter.mpr ⟨hiU, hiM⟩, rfl⟩)⟩, rfl⟩
        · rcases he with rfl | ⟨i, hiU, rfl⟩
          · exact Or.inl rfl
          · right; refine ⟨i, Finset.mem_sdiff.mpr ⟨hiU, fun hiM => heM (Finset.mem_image.mpr ⟨i, Finset.mem_inter.mpr ⟨hiU, hiM⟩, rfl⟩)⟩, rfl⟩
    · intro e he
      by_cases heM : e ∈ (U ∩ M).image armSite
      · simp only [c2', heM, ↓reduceIte]
      · simp only [c2', heM, ↓reduceIte]
        apply h2 e
        cases side <;> simp only [A_orig, Bool.false_eq_true, ↓reduceIte, srcScope, snkScope,
          Finset.mem_insert, Finset.mem_image] at he ⊢
        · rcases he with rfl | ⟨i, hiU, rfl⟩
          · exact Or.inl rfl
          · right; refine ⟨i, Finset.mem_sdiff.mpr ⟨hiU, fun hiM => heM (Finset.mem_image.mpr ⟨i, Finset.mem_inter.mpr ⟨hiU, hiM⟩, rfl⟩)⟩, rfl⟩
        · rcases he with rfl | ⟨i, hiU, rfl⟩
          · exact Or.inl rfl
          · right; refine ⟨i, Finset.mem_sdiff.mpr ⟨hiU, fun hiM => heM (Finset.mem_image.mpr ⟨i, Finset.mem_inter.mpr ⟨hiU, hiM⟩, rfl⟩)⟩, rfl⟩
    · intro e heNot
      have heNotUM : e ∉ (U ∩ M).image armSite := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
        apply heNot
        have hiU : i ∈ U := (Finset.mem_inter.mp hi).1
        cases side <;> simp only [A_orig, Bool.false_eq_true, ↓reduceIte, srcScope, snkScope,
          Finset.mem_insert, Finset.mem_image] <;> exact Or.inr ⟨i, hiU, rfl⟩
      simp only [c1', c2', heNotUM, ↓reduceIte]
      by_cases heM : e ∈ M.image armSite
      · rcases Finset.mem_image.mp heM with ⟨i, hiM, rfl⟩
        rw [(hMid i hiM).1, (hMid i hiM).2]
      · apply hout e _ heM
        intro hIn
        apply heNot
        cases side <;> simp only [A_orig, Bool.false_eq_true, ↓reduceIte, srcScope, snkScope,
          Finset.mem_insert, Finset.mem_image] at hIn ⊢
        · rcases hIn with rfl | ⟨i, hi, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, (Finset.mem_sdiff.mp hi).1, rfl⟩
        · rcases hIn with rfl | ⟨i, hi, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, (Finset.mem_sdiff.mp hi).1, rfl⟩
  exact hPre.trans (hSw.trans hPost)

/-- Helper: finalize observed-midpoint singletons from `false` to `true` on `theta222Inc`. -/
private lemma theta222_observedMid_finish
    {S T : Finset (Finset (Fin 3))} {M : Finset (Fin 3)} :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
      (fullExprMixed theta222Inc (fun e => decide (e ∉ M.image armSite)))
      (fullExpr theta222Inc true) := by
  let Prem := exactPremSet theta222Inc (sepHubPrem S T M)
  have hStep : ∀ (l : List (Fin 3)), (∀ i ∈ l, i ∈ M) →
      ∀ (col₁ col₂ : Fin 5 → Bool),
      (∀ e : Fin 5, (∀ i ∈ l, e ≠ armSite i) → col₁ e = col₂ e) →
      GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc col₁) (fullExprMixed theta222Inc col₂) := by
    intro l; induction l with
    | nil => intro _ c₁ c₂ h; rw [funext fun e => h e (fun _ hm => absurd hm (by simp))]; exact .refl _
    | cons a rest ih =>
      intro hSub c₁ c₂ hEq
      have haM : a ∈ M := hSub a (List.mem_cons_self ..)
      let cMid := Function.update c₁ (armSite a) (c₂ (armSite a))
      have h1 : GenInvTNEq theta222Inc Prem (fullExprMixed theta222Inc c₁) (fullExprMixed theta222Inc cMid) := by
        by_cases hs : c₁ (armSite a) = c₂ (armSite a)
        · have : cMid = c₁ := funext fun e => by
            by_cases he : e = armSite a
            · subst he; simp [cMid, hs]
            · simp [cMid, Function.update_of_ne he]
          rw [this]; exact .refl _
        · have hnot : c₂ (armSite a) = !c₁ (armSite a) := by
            cases hc1 : c₁ (armSite a) <;> cases hc2 : c₂ (armSite a) <;> simp_all
          have hP : ({armSite a}, boundaryLegs theta222Inc {armSite a}) ∈ Prem :=
            Finset.mem_image.mpr ⟨{armSite a}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haM, rfl⟩), rfl⟩
          exact genInvTNEq_switch_step hP (fun l => by simp [boundaryLegs]) (b := c₁ (armSite a))
            (fun e he => by rw [Finset.mem_singleton.mp he])
            (fun e he => by rw [Finset.mem_singleton.mp he]; simp [cMid, hnot])
            (fun e he => by simp [cMid, Function.update_of_ne (fun h => he (Finset.mem_singleton.mpr h))])
      have h2 := ih (fun x hx => hSub x (List.mem_cons_of_mem a hx)) cMid c₂ (fun e he => by
        by_cases hea : e = armSite a
        · subst hea; simp [cMid]
        · simp [cMid, Function.update_of_ne hea]
          exact hEq e (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi'; exact hea; exact he i hi'))
      exact h1.trans h2
  exact (hStep M.toList (fun i hi => Finset.mem_toList.mp hi) _ (fun _ => true) (fun e he => by
    have hNot : e ∉ M.image armSite := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
      exact he i (Finset.mem_toList.mpr hi) rfl
    simp [hNot])).trans (fullExprMixed_const true)

/-- Canonical case `M = {0, 1, 2}` (0 unobserved arms). -/
private lemma theta3_mid012_to_genInvTNEq (S T : Finset (Finset (Fin 3)))
    (hInt : InIntSiteSpan S T Finset.univ) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T Finset.univ))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => sepHub_not_span_of_empty (Or.inl h) hInt)
  have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => sepHub_not_span_of_empty (Or.inr h) hInt)
  rcases hSne with ⟨U, hU⟩; rcases hTne with ⟨V, hV⟩
  have hUM : U \ Finset.univ = ∅ := by simp
  have hVM : V \ Finset.univ = ∅ := by simp
  let c1 : Fin 5 → Bool := fun e => decide (e = 0)
  let c2 : Fin 5 → Bool := fun e => decide (e ∉ (Finset.univ : Finset (Fin 3)).image armSite)
  have s1 := theta222_observedMid_switch_step (S := S) (T := T) (M := Finset.univ) (side := false) (U := U) hU
    (c₁ := fun _ => false) (c₂ := c1) (b := false)
    (fun e _ => rfl)
    (fun e he => by rw [hUM] at he; fin_cases e <;> simp [srcScope, c1] at he ⊢)
    (fun e he _ => by rw [hUM] at he; fin_cases e <;> simp [srcScope, c1] at he ⊢)
    (fun i _ => ⟨rfl, by fin_cases i <;> decide⟩)
  have hImgU : (Finset.univ : Finset (Fin 3)).image armSite = {2, 3, 4} := by decide
  have s2 := theta222_observedMid_switch_step (S := S) (T := T) (M := Finset.univ) (side := true) (U := V) hV
    (c₁ := c1) (c₂ := c2) (b := false)
    (fun e he => by rw [hVM] at he; fin_cases e <;> simp [snkScope, c1] at he ⊢)
    (fun e he => by rw [hVM] at he; fin_cases e <;> simp [snkScope, c2, hImgU] at he ⊢)
    (fun e he hnotM => by rw [hVM] at he; rw [hImgU] at hnotM; fin_cases e <;> simp [snkScope, c1, c2, hImgU] at he hnotM ⊢)
    (fun i _ => ⟨by fin_cases i <;> decide, by fin_cases i <;> decide⟩)
  exact (fullExprMixed_const false).symm.trans (s1.trans (s2.trans theta222_observedMid_finish))

/-- Canonical case `M = {1, 2}` (1 unobserved arm `0`). -/
private lemma theta3_mid12_to_genInvTNEq (S T : Finset (Finset (Fin 3)))
    (hInt : InIntSiteSpan S T {1, 2}) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T {1, 2}))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => sepHub_not_span_of_empty (Or.inl h) hInt)
  have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => sepHub_not_span_of_empty (Or.inr h) hInt)
  let M : Finset (Fin 3) := {1, 2}
  let pS : Finset (Finset (Fin 3)) := S.image (· \ M)
  let pT : Finset (Finset (Fin 3)) := T.image (· \ M)
  -- Every mask in `pS, pT` is either `∅` or `{0}`!
  have hSub01 : ∀ U : Finset (Fin 3), U \ M = ∅ ∨ U \ M = {0} := by
    intro U; by_cases h0 : (0 : Fin 3) ∈ U
    · right; ext x; fin_cases x <;> simp [M, h0]
    · left; ext x; fin_cases x <;> simp [M, h0]
  -- Helper: flip any mask `X ∈ {∅, {0}}` on side `side` when `X ∈ pS` / `pT`
  have hSw : ∀ (side : Bool) (X : Finset (Fin 3)) (hX : if side then X ∈ pT else X ∈ pS)
      (c₁ c₂ : Fin 5 → Bool) (b : Bool),
      (∀ e ∈ (if side then snkScope X else srcScope X), c₁ e = b) →
      (∀ e ∈ (if side then snkScope X else srcScope X), c₂ e = !b) →
      (∀ e ∉ (if side then snkScope X else srcScope X), e ∉ M.image armSite → c₁ e = c₂ e) →
      (∀ i ∈ M, c₁ (armSite i) = false ∧ c₂ (armSite i) = false) →
      GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
        (fullExprMixed theta222Inc c₁) (fullExprMixed theta222Inc c₂) := by
    intro side X hX c₁ c₂ b h1 h2 hout hMid
    cases side
    · rcases Finset.mem_image.mp hX with ⟨U, hU, rfl⟩
      exact theta222_observedMid_switch_step (side := false) hU h1 h2 hout hMid
    · rcases Finset.mem_image.mp hX with ⟨V, hV, rfl⟩
      exact theta222_observedMid_switch_step (side := true) hV h1 h2 hout hMid
  have hMimg : M.image armSite = {3, 4} := by decide
  -- Check the 4 possibilities for `(∅ ∈ pS, {0} ∈ pS)` and `(∅ ∈ pT, {0} ∈ pT)`:
  by_cases hS0 : (∅ : Finset (Fin 3)) ∈ pS <;> by_cases hS1 : ({0} : Finset (Fin 3)) ∈ pS <;>
    by_cases hT0 : (∅ : Finset (Fin 3)) ∈ pT <;> by_cases hT1 : ({0} : Finset (Fin 3)) ∈ pT
  -- Whenever `∅ ∈ pS ∧ {0} ∈ pT` or `{0} ∈ pS ∧ ∅ ∈ pT`: 2-step switch!
  · -- `S0 ∧ T1`
    let c1 : Fin 5 → Bool := fun e => decide (e = 0)
    let c2 : Fin 5 → Bool := fun e => decide (e ∉ M.image armSite)
    exact (fullExprMixed_const false).symm.trans
      ((hSw false ∅ hS0 _ c1 false (fun _ _ => rfl)
        (fun e he => by fin_cases e <;> simp [srcScope, c1] at he ⊢)
        (fun e he _ => by fin_cases e <;> simp [srcScope, c1] at he ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1] at hi ⊢)).trans
      ((hSw true {0} hT1 c1 c2 false
        (fun e he => by fin_cases e <;> simp [snkScope, armSite, c1] at he ⊢)
        (fun e he => by fin_cases e <;> simp [snkScope, armSite, c2, hMimg] at he ⊢)
        (fun e he hnm => by rw [hMimg] at hnm; fin_cases e <;> simp [snkScope, armSite, c1, c2, hMimg] at he hnm ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1, c2] at hi ⊢)).trans
      theta222_observedMid_finish))
  · -- `S0 ∧ S1 ∧ T0` (2 steps `S1 ∧ T0`)
    let c1 : Fin 5 → Bool := fun e => decide (e = 1)
    let c2 : Fin 5 → Bool := fun e => decide (e ∉ M.image armSite)
    exact (fullExprMixed_const false).symm.trans
      ((hSw true ∅ hT0 _ c1 false (fun _ _ => rfl)
        (fun e he => by fin_cases e <;> simp [snkScope, c1] at he ⊢)
        (fun e he _ => by fin_cases e <;> simp [snkScope, c1] at he ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1] at hi ⊢)).trans
      ((hSw false {0} hS1 c1 c2 false
        (fun e he => by fin_cases e <;> simp [srcScope, armSite, c1] at he ⊢)
        (fun e he => by fin_cases e <;> simp [srcScope, armSite, c2, hMimg] at he ⊢)
        (fun e he hnm => by rw [hMimg] at hnm; fin_cases e <;> simp [srcScope, armSite, c1, c2, hMimg] at he hnm ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1, c2] at hi ⊢)).trans
      theta222_observedMid_finish))
  · -- `S0 ∧ S1 ∧ T1` (`S0 ∧ T1` 2-step)
    let c1 : Fin 5 → Bool := fun e => decide (e = 0)
    let c2 : Fin 5 → Bool := fun e => decide (e ∉ M.image armSite)
    exact (fullExprMixed_const false).symm.trans
      ((hSw false ∅ hS0 _ c1 false (fun _ _ => rfl)
        (fun e he => by fin_cases e <;> simp [srcScope, c1] at he ⊢)
        (fun e he _ => by fin_cases e <;> simp [srcScope, c1] at he ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1] at hi ⊢)).trans
      ((hSw true {0} hT1 c1 c2 false
        (fun e he => by fin_cases e <;> simp [snkScope, armSite, c1] at he ⊢)
        (fun e he => by fin_cases e <;> simp [snkScope, armSite, c2, hMimg] at he ⊢)
        (fun e he hnm => by rw [hMimg] at hnm; fin_cases e <;> simp [snkScope, armSite, c1, c2, hMimg] at he hnm ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1, c2] at hi ⊢)).trans
      theta222_observedMid_finish))
  · exfalso; rcases hTne with ⟨V, hV⟩
    rcases hSub01 V with h0 | h1
    · exact hT0 (Finset.mem_image.mpr ⟨V, hV, h0⟩)
    · exact hT1 (Finset.mem_image.mpr ⟨V, hV, h1⟩)
  · -- `S0 ∧ T1`
    let c1 : Fin 5 → Bool := fun e => decide (e = 0)
    let c2 : Fin 5 → Bool := fun e => decide (e ∉ M.image armSite)
    exact (fullExprMixed_const false).symm.trans
      ((hSw false ∅ hS0 _ c1 false (fun _ _ => rfl)
        (fun e he => by fin_cases e <;> simp [srcScope, c1] at he ⊢)
        (fun e he _ => by fin_cases e <;> simp [srcScope, c1] at he ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1] at hi ⊢)).trans
      ((hSw true {0} hT1 c1 c2 false
        (fun e he => by fin_cases e <;> simp [snkScope, armSite, c1] at he ⊢)
        (fun e he => by fin_cases e <;> simp [snkScope, armSite, c2, hMimg] at he ⊢)
        (fun e he hnm => by rw [hMimg] at hnm; fin_cases e <;> simp [snkScope, armSite, c1, c2, hMimg] at he hnm ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1, c2] at hi ⊢)).trans
      theta222_observedMid_finish))
  · -- ONLY `∅ ∈ pS` and `∅ ∈ pT` (neither contains arm 0): `ZMod 2` obstruction `φ = ![0, 0, 1, 0, 0]`!
    exfalso
    rcases hInt.toZMod2 with ⟨coef, hEq⟩
    let φ : Fin 5 → ZMod 2 := ![0, 0, 1, 0, 0]
    have hZero : ∀ A ∈ sepHubPrem S T M, (∑ e : Fin 5, siteInd (ZMod 2) A e * φ e) = 0 := by
      intro A hA
      rw [Fin.sum_univ_five]
      simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one,
        zero_add, add_zero, siteInd]
      have hNot2 : (2 : Fin 5) ∉ A := by
        simp only [sepHubPrem, Finset.mem_union, Finset.mem_image] at hA
        rcases hA with (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨i, hi, rfl⟩
        · intro h2; have h0U : (0 : Fin 3) ∈ U := (armSite_mem_srcScope U 0).mp h2
          rcases hSub01 U with hE | h1
          · have : (0 : Fin 3) ∈ U \ M := Finset.mem_sdiff.mpr ⟨h0U, by decide⟩
            rw [hE] at this; exact Finset.notMem_empty _ this
          · exact hS1 (Finset.mem_image.mpr ⟨U, hU, h1⟩)
        · intro h2; have h0V : (0 : Fin 3) ∈ V := (armSite_mem_snkScope V 0).mp h2
          rcases hSub01 V with hE | h1
          · have : (0 : Fin 3) ∈ V \ M := Finset.mem_sdiff.mpr ⟨h0V, by decide⟩
            rw [hE] at this; exact Finset.notMem_empty _ this
          · exact hT1 (Finset.mem_image.mpr ⟨V, hV, h1⟩)
        · fin_cases i <;> simp [M, armSite] at hi ⊢
      simp [hNot2]
    have hL : (∑ e : Fin 5, allOnesSite (ZMod 2) e * φ e) = 0 := by
      rw [← hEq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun A hA => by simp_rw [mul_assoc, ← Finset.mul_sum, hZero A hA, mul_zero]
    have hR : (∑ e : Fin 5, allOnesSite (ZMod 2) e * φ e) = 1 := by
      rw [Fin.sum_univ_five]; simp [allOnesSite, φ]
    rw [hR] at hL; exact one_ne_zero hL
  · -- `S0 ∧ T1`
    let c1 : Fin 5 → Bool := fun e => decide (e = 0)
    let c2 : Fin 5 → Bool := fun e => decide (e ∉ M.image armSite)
    exact (fullExprMixed_const false).symm.trans
      ((hSw false ∅ hS0 _ c1 false (fun _ _ => rfl)
        (fun e he => by fin_cases e <;> simp [srcScope, c1] at he ⊢)
        (fun e he _ => by fin_cases e <;> simp [srcScope, c1] at he ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1] at hi ⊢)).trans
      ((hSw true {0} hT1 c1 c2 false
        (fun e he => by fin_cases e <;> simp [snkScope, armSite, c1] at he ⊢)
        (fun e he => by fin_cases e <;> simp [snkScope, armSite, c2, hMimg] at he ⊢)
        (fun e he hnm => by rw [hMimg] at hnm; fin_cases e <;> simp [snkScope, armSite, c1, c2, hMimg] at he hnm ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1, c2] at hi ⊢)).trans
      theta222_observedMid_finish))
  · exfalso; rcases hTne with ⟨V, hV⟩
    rcases hSub01 V with h0 | h1
    · exact hT0 (Finset.mem_image.mpr ⟨V, hV, h0⟩)
    · exact hT1 (Finset.mem_image.mpr ⟨V, hV, h1⟩)
  · -- `S1 ∧ T0`
    let c1 : Fin 5 → Bool := fun e => decide (e = 1)
    let c2 : Fin 5 → Bool := fun e => decide (e ∉ M.image armSite)
    exact (fullExprMixed_const false).symm.trans
      ((hSw true ∅ hT0 _ c1 false (fun _ _ => rfl)
        (fun e he => by fin_cases e <;> simp [snkScope, c1] at he ⊢)
        (fun e he _ => by fin_cases e <;> simp [snkScope, c1] at he ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1] at hi ⊢)).trans
      ((hSw false {0} hS1 c1 c2 false
        (fun e he => by fin_cases e <;> simp [srcScope, armSite, c1] at he ⊢)
        (fun e he => by fin_cases e <;> simp [srcScope, armSite, c2, hMimg] at he ⊢)
        (fun e he hnm => by rw [hMimg] at hnm; fin_cases e <;> simp [srcScope, armSite, c1, c2, hMimg] at he hnm ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1, c2] at hi ⊢)).trans
      theta222_observedMid_finish))
  · -- `S1 ∧ T0`
    let c1 : Fin 5 → Bool := fun e => decide (e = 1)
    let c2 : Fin 5 → Bool := fun e => decide (e ∉ M.image armSite)
    exact (fullExprMixed_const false).symm.trans
      ((hSw true ∅ hT0 _ c1 false (fun _ _ => rfl)
        (fun e he => by fin_cases e <;> simp [snkScope, c1] at he ⊢)
        (fun e he _ => by fin_cases e <;> simp [snkScope, c1] at he ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1] at hi ⊢)).trans
      ((hSw false {0} hS1 c1 c2 false
        (fun e he => by fin_cases e <;> simp [srcScope, armSite, c1] at he ⊢)
        (fun e he => by fin_cases e <;> simp [srcScope, armSite, c2, hMimg] at he ⊢)
        (fun e he hnm => by rw [hMimg] at hnm; fin_cases e <;> simp [srcScope, armSite, c1, c2, hMimg] at he hnm ⊢)
        (fun i hi => by fin_cases i <;> simp [M, armSite, c1, c2] at hi ⊢)).trans
      theta222_observedMid_finish))
  · -- ONLY `{0} ∈ pS` and `{0} ∈ pT`: `ZMod 2` obstruction `φ = ![1, 1, 1, 0, 0]`!
    exfalso
    rcases hInt.toZMod2 with ⟨coef, hEq⟩
    let φ : Fin 5 → ZMod 2 := ![1, 1, 1, 0, 0]
    have hZero : ∀ A ∈ sepHubPrem S T M, (∑ e : Fin 5, siteInd (ZMod 2) A e * φ e) = 0 := by
      intro A hA
      rw [Fin.sum_univ_five]
      simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one,
        add_zero, siteInd]
      simp only [sepHubPrem, Finset.mem_union, Finset.mem_image] at hA
      rcases hA with (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨i, hi, rfl⟩
      · have h0U : (0 : Fin 3) ∈ U := by
          by_contra h0Not
          have hE : U \ M = ∅ := by ext x; fin_cases x <;> simp [M, h0Not]
          exact hS0 (Finset.mem_image.mpr ⟨U, hU, hE⟩)
        have h2In : (2 : Fin 5) ∈ srcScope U := (armSite_mem_srcScope U 0).mpr h0U
        have h0In : (0 : Fin 5) ∈ srcScope U := Finset.mem_insert_self 0 _
        have h1Not : (1 : Fin 5) ∉ srcScope U := one_notMem_srcScope U
        simp [h0In, h1Not, h2In]; decide
      · have h0V : (0 : Fin 3) ∈ V := by
          by_contra h0Not
          have hE : V \ M = ∅ := by ext x; fin_cases x <;> simp [M, h0Not]
          exact hT0 (Finset.mem_image.mpr ⟨V, hV, hE⟩)
        have h2In : (2 : Fin 5) ∈ snkScope V := (armSite_mem_snkScope V 0).mpr h0V
        have h1In : (1 : Fin 5) ∈ snkScope V := Finset.mem_insert_self 1 _
        have h0Not : (0 : Fin 5) ∉ snkScope V := zero_notMem_snkScope V
        simp [h0Not, h1In, h2In]; decide
      · fin_cases i <;> simp [M, armSite] at hi ⊢
    have hL : (∑ e : Fin 5, allOnesSite (ZMod 2) e * φ e) = 0 := by
      rw [← hEq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun A hA => by simp_rw [mul_assoc, ← Finset.mul_sum, hZero A hA, mul_zero]
    have hR : (∑ e : Fin 5, allOnesSite (ZMod 2) e * φ e) = 1 := by
      rw [Fin.sum_univ_five]; simp [allOnesSite, φ]; decide
    rw [hR] at hL; exact one_ne_zero hL
  · exfalso; rcases hTne with ⟨V, hV⟩
    rcases hSub01 V with h0 | h1
    · exact hT0 (Finset.mem_image.mpr ⟨V, hV, h0⟩)
    · exact hT1 (Finset.mem_image.mpr ⟨V, hV, h1⟩)
  all_goals
    exfalso; rcases hSne with ⟨U, hU⟩
    rcases hSub01 U with h0 | h1
    · exact hS0 (Finset.mem_image.mpr ⟨U, hU, h0⟩)
    · exact hS1 (Finset.mem_image.mpr ⟨U, hU, h1⟩)

/-- Computable 2-arm switch path checker for `M = {2}` (256 projected families). -/
private def checkSwitchStep2 (s t st : Nat) (step : Bool × Nat) : Option Nat :=
  let (side, mask) := step
  if mask < 4 && (if side then t else s).testBit mask then
    let blk := (if side then 2 else 1) ||| (mask <<< 2)
    if (st &&& blk) == 0 || (st &&& blk) == blk then some (st ^^^ blk)
    else none
  else none

private def checkSwitchPath2Aux (s t : Nat) : Nat → List (Bool × Nat) → Bool
  | st, [] => st == 15
  | st, step :: rest =>
    match checkSwitchStep2 s t st step with
    | some st' => checkSwitchPath2Aux s t st' rest
    | none => false

private def checkSwitchPath2 (s t : Nat) (path : List (Bool × Nat)) : Bool :=
  checkSwitchPath2Aux s t 0 path

/-- The 10 minimal switch generators for `m = 2` (`M = {2}`). -/
private def minPosSw2 : List (Nat × List (Bool × Nat)) :=
  [ (24,  [(true,0),(false,3)]),
    (36,  [(true,1),(false,2)]),
    (66,  [(false,1),(true,2)]),
    (129, [(false,0),(true,3)]),
    (23,  [(true,0),(false,1),(false,0),(false,2)]),
    (43,  [(false,0),(true,1),(false,1),(false,3)]),
    (77,  [(false,0),(true,2),(false,2),(false,3)]),
    (113, [(false,0),(true,1),(true,0),(true,2)]),
    (178, [(true,0),(false,1),(true,1),(true,3)]),
    (212, [(true,0),(false,2),(true,2),(true,3)]) ]

/-- The 8 maximal negative certificates for `m = 2` (`M = {2}`, all `t=0`, `s=0`, or `ZMod 2`). -/
private def maxNegCerts2 : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (15,  0, 0,0, 0,0), (51,  2, 0,1, 0,0), (85,  2, 1,0, 0,0), (105, 2, 1,1, 0,1),
    (150, 2, 1,1, 1,0), (170, 2, 1,0, 1,1), (204, 2, 0,1, 1,1), (240, 1, 0,0, 0,0) ]

private def checkMaxNegCert2 (c : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (mask, kind, w0, w1, a, b) := c
  let s := mask &&& 15
  let t := mask >>> 4
  if kind == 0 then t == 0
  else if kind == 1 then s == 0
  else if kind == 2 then
    let score (j : Nat) : Nat := ((if j.testBit 0 then w0 else 0) + (if j.testBit 1 then w1 else 0)) % 2
    ((a + b) % 2 != (w0 + w1) % 2) &&
    (List.range 4).all (fun j =>
      (!s.testBit j || score j == a % 2) && (!t.testBit j || score j == b % 2))
  else false

private lemma minPosSw2_valid :
    minPosSw2.all (fun p => checkSwitchPath2 (p.1 &&& 15) (p.1 >>> 4) p.2) = true := by decide

private lemma maxNegCerts2_valid : maxNegCerts2.all checkMaxNegCert2 = true := by decide

private lemma cover256_mid2 :
    checkRangePow2 (fun x =>
      minPosSw2.any (fun p => (p.1 &&& x) == p.1) ||
      ((142 &&& x) == 142) || ((232 &&& x) == 232) ||
      maxNegCerts2.any (fun c => (x &&& c.1) == x)) 8 0 = true := by decide

/-- Canonical case `M = {2}` (2 unobserved arms `{0, 1}`). -/
private lemma theta3_mid2_to_genInvTNEq (S T : Finset (Finset (Fin 3)))
    (hInt : InIntSiteSpan S T {2}) :
    GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T {2}))
      (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  let M : Finset (Fin 3) := {2}
  let pS : Finset (Finset (Fin 3)) := S.image (· \ M)
  let pT : Finset (Finset (Fin 3)) := T.image (· \ M)
  let sCode : Nat := familyToNat8 pS &&& 15
  let tCode : Nat := familyToNat8 pT &&& 15
  have hMaskLt4 : ∀ U : Finset (Fin 3), maskToNat3 (U \ M) < 4 := by
    intro U
    have hNot2 : (2 : Fin 3) ∉ U \ M := by simp [M]
    unfold maskToNat3
    simp only [hNot2, ↓reduceIte, add_zero]
    split_ifs <;> omega
  have hsBit : ∀ j < 4, sCode.testBit j = decide (nat3ToMask j ∈ pS) := by
    intro j hj
    have h15 : (15 : Nat).testBit j = true := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [Nat.testBit_and, h15, Bool.and_true]
    exact familyToNat8_testBit pS ⟨j, by omega⟩
  have htBit : ∀ j < 4, tCode.testBit j = decide (nat3ToMask j ∈ pT) := by
    intro j hj
    have h15 : (15 : Nat).testBit j = true := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [Nat.testBit_and, h15, Bool.and_true]
    exact familyToNat8_testBit pT ⟨j, by omega⟩
  let x : Nat := sCode ||| (tCode <<< 4)
  have hsLt16 : sCode < 16 := by
    have : (familyToNat8 pS &&& 15) ≤ 15 := Nat.and_le_right
    omega
  have htLt16 : tCode < 16 := by
    have : (familyToNat8 pT &&& 15) ≤ 15 := Nat.and_le_right
    omega
  have hxLt : x < 256 := by
    have hsh : tCode <<< 4 < 256 := by rw [Nat.shiftLeft_eq]; omega
    exact Nat.or_lt_two_pow (n := 8) (by omega) (by omega)
  have hxSbit : ∀ j < 4, x.testBit j = sCode.testBit j := by
    intro j hj; rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hge : ¬ (4 ≤ j) := by omega
    simp [hge]
  have hxTbit : ∀ j < 4, x.testBit (4 + j) = tCode.testBit j := by
    intro j hj; rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hs0 : sCode.testBit (4 + j) = false := Nat.testBit_lt_two_pow (by
      calc sCode < 2 ^ 4 := hsLt16
        _ ≤ 2 ^ (4 + j) := Nat.pow_le_pow_right (by omega) (by omega))
    simp [hs0]
  have hCov := checkRangePow2_sound _ 8 0 cover256_mid2 x (Nat.zero_le x) (by simp [Nat.shiftLeft_eq]; exact hxLt)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hCov
  -- Helper: compile any valid 2-arm switch path into `GenInvTNEq` using `theta222_observedMid_switch_step`!
  have hCompileSw2 : ∀ (s t : Nat) (path : List (Bool × Nat)),
      (∀ j < 4, s.testBit j = true → nat3ToMask j ∈ pS) →
      (∀ j < 4, t.testBit j = true → nat3ToMask j ∈ pT) →
      checkSwitchPath2 s t path = true →
      GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
        (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
    intro s t path hsSub htSub hchk
    let colOf (st : Nat) : Fin 5 → Bool := fun e => if e = 4 then false else st.testBit e.val
    have hStep : ∀ (st st' : Nat) (step : Bool × Nat),
        checkSwitchStep2 s t st step = some st' →
        GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
          (fullExprMixed theta222Inc (colOf st)) (fullExprMixed theta222Inc (colOf st')) := by
      intro st st' ⟨side, mask⟩ hst
      unfold checkSwitchStep2 at hst
      dsimp only at hst
      have h1 : (mask < 4 && (if side then t else s).testBit mask) = true := by
        by_contra hc; simp [hc] at hst
      simp only [h1, ↓reduceIte] at hst
      have h2 : ((st &&& ((if side then 2 else 1) ||| (mask <<< 2))) == 0 ||
          (st &&& ((if side then 2 else 1) ||| (mask <<< 2))) == ((if side then 2 else 1) ||| (mask <<< 2))) = true := by
        by_contra hc; simp [hc] at hst
      simp only [h2, ↓reduceIte] at hst
      injection hst with hEq; subst hEq
      rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ⟨hmaskLt, hBit⟩
      have hMemP : if side then nat3ToMask mask ∈ pT else nat3ToMask mask ∈ pS := by
        cases side
        · exact hsSub mask hmaskLt hBit
        · exact htSub mask hmaskLt hBit
      let blk : Nat := (if side then 2 else 1) ||| (mask <<< 2)
      have hBlkBit : ∀ e : Fin 5, e ≠ 4 →
          blk.testBit e.val = decide (e ∈ (if side then snkScope (nat3ToMask mask) else srcScope (nat3ToMask mask))) := by
        intro e he4
        have hMaskTest : ∀ a : Fin 3, mask.testBit a.val = decide (a ∈ nat3ToMask mask) := fun a => by
          cases hb : mask.testBit a.val <;> simp [mem_nat3ToMask_testBit, hb]
        have h1tb : ∀ k ∈ [1, 2, 3], (1 : Nat).testBit k = false := by decide
        have h2tb : (2 : Nat).testBit 1 = true ∧ ∀ k ∈ [2, 3], (2 : Nat).testBit k = false := by decide
        have hArmNe0 : ∀ a : Fin 3, armSite a ≠ 0 := by decide
        have hArmNe1 : ∀ a : Fin 3, armSite a ≠ 1 := by decide
        fin_cases e
        · cases side <;> simp [blk, srcScope, snkScope, hArmNe0]
        · cases side <;> simp [blk, srcScope, snkScope, hArmNe1, h1tb 1 (by decide), h2tb.1]
        · change blk.testBit 2 = decide (armSite 0 ∈ (if side then snkScope (nat3ToMask mask) else srcScope (nat3ToMask mask)))
          cases side <;>
            simp [blk, armSite_mem_srcScope, armSite_mem_snkScope,
              h1tb 2 (by decide), h2tb.2 2 (by decide), ← hMaskTest 0]
        · change blk.testBit 3 = decide (armSite 1 ∈ (if side then snkScope (nat3ToMask mask) else srcScope (nat3ToMask mask)))
          cases side <;>
            simp [blk, armSite_mem_srcScope, armSite_mem_snkScope,
              h1tb 3 (by decide), h2tb.2 3 (by decide), ← hMaskTest 1]
        · exact absurd rfl he4
      have hNot2 : (2 : Fin 3) ∉ nat3ToMask mask := by
        rw [mem_nat3ToMask_iff]
        have : mask >>> 2 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
        simp [this]
      have hOrig : ∃ U : Finset (Fin 3), (if side then U ∈ T else U ∈ S) ∧ U \ M = nat3ToMask mask := by
        cases side
        · rcases Finset.mem_image.mp hMemP with ⟨U, hU, hEq⟩; exact ⟨U, hU, hEq⟩
        · rcases Finset.mem_image.mp hMemP with ⟨V, hV, hEq⟩; exact ⟨V, hV, hEq⟩
      rcases hOrig with ⟨U, hUorig, hUMeq⟩
      change ((st &&& blk == 0) || (st &&& blk == blk)) = true at h2
      change GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
        (fullExprMixed theta222Inc (colOf st))
        (fullExprMixed theta222Inc (colOf (st ^^^ blk)))
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h2
      rcases h2 with hZero | hFull
      · refine theta222_observedMid_switch_step (side := side) (U := U) hUorig (b := false) ?_ ?_ ?_ ?_
        · intro e he
          rw [hUMeq] at he
          have he4 : e ≠ 4 := by
            intro h4; subst h4; cases side
            · exact hNot2 ((armSite_mem_srcScope _ 2).mp he)
            · exact hNot2 ((armSite_mem_snkScope _ 2).mp he)
          have hb := congrArg (fun n => n.testBit e.val) hZero
          rw [Nat.testBit_and, Nat.zero_testBit, hBlkBit e he4, decide_eq_true he, Bool.and_true] at hb
          simp [colOf, he4, hb]
        · intro e he
          rw [hUMeq] at he
          have he4 : e ≠ 4 := by
            intro h4; subst h4; cases side
            · exact hNot2 ((armSite_mem_srcScope _ 2).mp he)
            · exact hNot2 ((armSite_mem_snkScope _ 2).mp he)
          have hb := congrArg (fun n => n.testBit e.val) hZero
          rw [Nat.testBit_and, Nat.zero_testBit, hBlkBit e he4, decide_eq_true he, Bool.and_true] at hb
          simp only [colOf, he4, ↓reduceIte]
          rw [Nat.testBit_xor, hb, hBlkBit e he4, decide_eq_true he]; rfl
        · intro e he hnotM
          rw [hUMeq] at he
          have he4 : e ≠ 4 := fun h4 => hnotM (Finset.mem_image.mpr ⟨2, by simp [M], h4.symm⟩)
          simp only [colOf, he4, ↓reduceIte]
          rw [Nat.testBit_xor, hBlkBit e he4, decide_eq_false he, Bool.xor_false]
        · intro i hi; have : i = 2 := by simpa [M] using hi
          subst this; simp [colOf, armSite]
      · refine theta222_observedMid_switch_step (side := side) (U := U) hUorig (b := true) ?_ ?_ ?_ ?_
        · intro e he
          rw [hUMeq] at he
          have he4 : e ≠ 4 := by
            intro h4; subst h4; cases side
            · exact hNot2 ((armSite_mem_srcScope _ 2).mp he)
            · exact hNot2 ((armSite_mem_snkScope _ 2).mp he)
          have hb := congrArg (fun n => n.testBit e.val) hFull
          rw [Nat.testBit_and, hBlkBit e he4, decide_eq_true he, Bool.and_true] at hb
          simp [colOf, he4, hb]
        · intro e he
          rw [hUMeq] at he
          have he4 : e ≠ 4 := by
            intro h4; subst h4; cases side
            · exact hNot2 ((armSite_mem_srcScope _ 2).mp he)
            · exact hNot2 ((armSite_mem_snkScope _ 2).mp he)
          have hb := congrArg (fun n => n.testBit e.val) hFull
          rw [Nat.testBit_and, hBlkBit e he4, decide_eq_true he, Bool.and_true] at hb
          simp only [colOf, he4, ↓reduceIte]
          rw [Nat.testBit_xor, hb, hBlkBit e he4, decide_eq_true he]; rfl
        · intro e he hnotM
          rw [hUMeq] at he
          have he4 : e ≠ 4 := fun h4 => hnotM (Finset.mem_image.mpr ⟨2, by simp [M], h4.symm⟩)
          simp only [colOf, he4, ↓reduceIte]
          rw [Nat.testBit_xor, hBlkBit e he4, decide_eq_false he, Bool.xor_false]
        · intro i hi; have : i = 2 := by simpa [M] using hi
          subst this; simp [colOf, armSite]
    have hAux : ∀ (st : Nat) (p : List (Bool × Nat)),
        checkSwitchPath2Aux s t st p = true →
        GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
          (fullExprMixed theta222Inc (colOf st)) (fullExprMixed theta222Inc (colOf 15)) := by
      intro st p; revert st
      induction p with
      | nil =>
        intro st hc; have hEq : st = 15 := by simpa [checkSwitchPath2Aux] using hc
        subst hEq; exact .refl _
      | cons step rest ih =>
        intro st hc; unfold checkSwitchPath2Aux at hc
        cases hst : checkSwitchStep2 s t st step with
        | none => simp [hst] at hc
        | some st' => rw [hst] at hc; exact (hStep st st' step hst).trans (ih st' hc)
    have h0 : colOf 0 = fun _ => false := funext fun e => by fin_cases e <;> decide
    have h15 : colOf 15 = fun e => decide (e ∉ M.image armSite) := funext fun e => by
      fin_cases e <;> decide
    have hMid := hAux 0 path hchk
    rw [h0, h15] at hMid
    exact (fullExprMixed_const false).symm.trans (hMid.trans theta222_observedMid_finish)
  -- Dispatch the 4 disjuncts of `hCov`:
  rcases hCov with ((⟨p, hp, hpx⟩ | hTallT) | hTallS) | ⟨c, hc, hxc⟩
  · -- Switch generator `p ∈ minPosSw2`
    have hPchk := List.all_eq_true.mp minPosSw2_valid p hp
    refine hCompileSw2 (p.1 &&& 15) (p.1 >>> 4) p.2 ?_ ?_ hPchk
    · intro j hj hbit
      have hpBit : p.1.testBit j = true := by
        rw [Nat.testBit_and] at hbit; exact (Bool.and_eq_true _ _ |>.mp hbit).1
      have hxBit := (land_eq_left_iff p.1 x).mp hpx j hpBit
      rw [hxSbit j hj, hsBit j hj] at hxBit
      exact of_decide_eq_true hxBit
    · intro j hj hbit
      have hpBit : p.1.testBit (4 + j) = true := by rwa [Nat.testBit_shiftRight] at hbit
      have hxBit := (land_eq_left_iff p.1 x).mp hpx (4 + j) hpBit
      rw [hxTbit j hj, htBit j hj] at hxBit
      exact of_decide_eq_true hxBit
  · -- Tall one-sink (`142`: `pS ⊇ {{0}, {1}, {0, 1}}`, `pT ⊇ {{0, 1}}`) → hub swap + `theta_observedMid_oneSource_genInvTNEq`!
    apply theta222_sym_hubSwap
    apply genInvTNEq_mArm3_to_theta222
    have hMem0 : nat3ToMask 1 ∈ pS := by
      have := (land_eq_left_iff 142 x).mp hTallT 1 (by decide)
      rw [hxSbit 1 (by omega), hsBit 1 (by omega)] at this; exact of_decide_eq_true this
    have hMem1 : nat3ToMask 2 ∈ pS := by
      have := (land_eq_left_iff 142 x).mp hTallT 2 (by decide)
      rw [hxSbit 2 (by omega), hsBit 2 (by omega)] at this; exact of_decide_eq_true this
    have hMem01 : nat3ToMask 3 ∈ pS := by
      have := (land_eq_left_iff 142 x).mp hTallT 3 (by decide)
      rw [hxSbit 3 (by omega), hsBit 3 (by omega)] at this; exact of_decide_eq_true this
    have hMemT : nat3ToMask 3 ∈ pT := by
      have := (land_eq_left_iff 142 x).mp hTallT 7 (by decide)
      rw [show (7 : Nat) = 4 + 3 by decide, hxTbit 3 (by omega), htBit 3 (by omega)] at this
      exact of_decide_eq_true this
    rcases Finset.mem_image.mp hMemT with ⟨U_orig, hU_orig, hU_eq⟩
    have hU_ab : U_orig \ M = {0, 1} := hU_eq.trans (by decide)
    have hObs : ∀ i ∈ M, ({mArmSite i}, armLegs i) ∈ exactPremSet (thetaMArmInc 3) (sepHubPrem T S M) := by
      intro i hi
      have hB : boundaryLegs (thetaMArmInc 3) {mArmSite i} = armLegs i := by
        have : i = 2 := by simpa [M] using hi
        subst this; decide
      rw [← hB]
      exact Finset.mem_image.mpr ⟨{mArmSite i}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩), rfl⟩
    have hPremU : (sourceScope U_orig, sourceBdry U_orig) ∈ exactPremSet (thetaMArmInc 3) (sepHubPrem T S M) := by
      rw [← boundaryLegs_sourceScope U_orig, ← srcScope_eq_sourceScope]
      exact Finset.mem_image.mpr ⟨srcScope U_orig,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨U_orig, hU_orig, rfl⟩)), rfl⟩
    have hPremSinks : ∀ V ∈ S, (sinkScope V, sinkBdry V) ∈ exactPremSet (thetaMArmInc 3) (sepHubPrem T S M) := by
      intro V hV
      rw [← boundaryLegs_sinkScope V, ← snkScope_eq_sinkScope]
      exact Finset.mem_image.mpr ⟨snkScope V,
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨V, hV, rfl⟩)), rfl⟩
    refine theta_observedMid_oneSource_genInvTNEq M hObs U_orig hPremU S hPremSinks ?_
    rw [hU_ab]
    exact projTallPath_ab_skip_c (S.image (· \ M))
      (by convert hMem0 using 1; decide)
      (by convert hMem1 using 1; decide)
      (by convert hMem01 using 1; decide)
  · -- Tall one-source (`232`: `pS ⊇ {{0, 1}}`, `pT ⊇ {{0}, {1}, {0, 1}}`)!
    apply genInvTNEq_mArm3_to_theta222
    have hMemS : nat3ToMask 3 ∈ pS := by
      have := (land_eq_left_iff 232 x).mp hTallS 3 (by decide)
      rw [hxSbit 3 (by omega), hsBit 3 (by omega)] at this; exact of_decide_eq_true this
    have hMem0 : nat3ToMask 1 ∈ pT := by
      have := (land_eq_left_iff 232 x).mp hTallS 5 (by decide)
      rw [show (5 : Nat) = 4 + 1 by decide, hxTbit 1 (by omega), htBit 1 (by omega)] at this
      exact of_decide_eq_true this
    have hMem1 : nat3ToMask 2 ∈ pT := by
      have := (land_eq_left_iff 232 x).mp hTallS 6 (by decide)
      rw [show (6 : Nat) = 4 + 2 by decide, hxTbit 2 (by omega), htBit 2 (by omega)] at this
      exact of_decide_eq_true this
    have hMem01 : nat3ToMask 3 ∈ pT := by
      have := (land_eq_left_iff 232 x).mp hTallS 7 (by decide)
      rw [show (7 : Nat) = 4 + 3 by decide, hxTbit 3 (by omega), htBit 3 (by omega)] at this
      exact of_decide_eq_true this
    rcases Finset.mem_image.mp hMemS with ⟨U_orig, hU_orig, hU_eq⟩
    have hU_ab : U_orig \ M = {0, 1} := hU_eq.trans (by decide)
    have hObs : ∀ i ∈ M, ({mArmSite i}, armLegs i) ∈ exactPremSet (thetaMArmInc 3) (sepHubPrem S T M) := by
      intro i hi
      have hB : boundaryLegs (thetaMArmInc 3) {mArmSite i} = armLegs i := by
        have : i = 2 := by simpa [M] using hi
        subst this; decide
      rw [← hB]
      exact Finset.mem_image.mpr ⟨{mArmSite i}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩), rfl⟩
    have hPremU : (sourceScope U_orig, sourceBdry U_orig) ∈ exactPremSet (thetaMArmInc 3) (sepHubPrem S T M) := by
      rw [← boundaryLegs_sourceScope U_orig, ← srcScope_eq_sourceScope]
      exact Finset.mem_image.mpr ⟨srcScope U_orig,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨U_orig, hU_orig, rfl⟩)), rfl⟩
    have hPremSinks : ∀ V ∈ T, (sinkScope V, sinkBdry V) ∈ exactPremSet (thetaMArmInc 3) (sepHubPrem S T M) := by
      intro V hV
      rw [← boundaryLegs_sinkScope V, ← snkScope_eq_sinkScope]
      exact Finset.mem_image.mpr ⟨snkScope V,
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨V, hV, rfl⟩)), rfl⟩
    refine theta_observedMid_oneSource_genInvTNEq M hObs U_orig hPremU T hPremSinks ?_
    rw [hU_ab]
    exact projTallPath_ab_skip_c (T.image (· \ M))
      (by convert hMem0 using 1; decide)
      (by convert hMem1 using 1; decide)
      (by convert hMem01 using 1; decide)
  · -- Negative certificate `c ∈ maxNegCerts2` → contradicts `hInt`!
    exfalso
    have hVal := List.all_eq_true.mp maxNegCerts2_valid c hc
    rcases c with ⟨mask, kind, w0, w1, a, b⟩
    dsimp only at hxc hVal
    have hSsub : ∀ U ∈ S, (mask &&& 15).testBit (maskToNat3 (U \ M)) = true := by
      intro U hU
      have hlt := hMaskLt4 U
      have hUM : U \ M ∈ pS := Finset.mem_image.mpr ⟨U, hU, rfl⟩
      have hx1 : x.testBit (maskToNat3 (U \ M)) = true := by
        rw [hxSbit _ hlt, hsBit _ hlt, nat3ToMask_maskToNat3]; simp [hUM]
      have hm1 := (land_eq_left_iff x mask).mp hxc _ hx1
      have h15 : (15 : Nat).testBit (maskToNat3 (U \ M)) = true := by
        have : maskToNat3 (U \ M) = 0 ∨ maskToNat3 (U \ M) = 1 ∨ maskToNat3 (U \ M) = 2 ∨ maskToNat3 (U \ M) = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> decide
      rw [Nat.testBit_and, hm1, h15]; rfl
    have hTsub : ∀ V ∈ T, (mask >>> 4).testBit (maskToNat3 (V \ M)) = true := by
      intro V hV
      have hlt := hMaskLt4 V
      have hVM : V \ M ∈ pT := Finset.mem_image.mpr ⟨V, hV, rfl⟩
      have hx1 : x.testBit (4 + maskToNat3 (V \ M)) = true := by
        rw [hxTbit _ hlt, htBit _ hlt, nat3ToMask_maskToNat3]; simp [hVM]
      have hm1 := (land_eq_left_iff x mask).mp hxc _ hx1
      rwa [Nat.testBit_shiftRight]
    unfold checkMaxNegCert2 at hVal
    dsimp only at hVal
    split_ifs at hVal with hk0 hk1 hk2
    · have ht0 : mask >>> 4 = 0 := by simpa using hVal
      have hTe : T = ∅ := by
        by_contra hne; rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨V, hV⟩
        have := hTsub V hV; rw [ht0, Nat.zero_testBit] at this; exact absurd this (by decide)
      exact sepHub_not_span_of_empty (R := ℤ) (Or.inr hTe) hInt
    · have hs0 : mask &&& 15 = 0 := by simpa using hVal
      have hSe : S = ∅ := by
        by_contra hne; rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨U, hU⟩
        have := hSsub U hU; rw [hs0, Nat.zero_testBit] at this; exact absurd this (by decide)
      exact sepHub_not_span_of_empty (R := ℤ) (Or.inl hSe) hInt
    · rw [Bool.and_eq_true] at hVal
      rcases hVal with ⟨hNeMod, hAll4⟩
      rcases hInt.toZMod2 with ⟨coef, hEq⟩
      let φ : Fin 5 → ZMod 2 := ![-(a : ZMod 2), -(b : ZMod 2), (w0 : ZMod 2), (w1 : ZMod 2), 0]
      have hArmSum : ∀ U : Finset (Fin 3),
          (∑ e : Fin 5, siteInd (ZMod 2) (U.image armSite) e * φ e) =
            (((if (maskToNat3 (U \ M)).testBit 0 then w0 else 0) +
              (if (maskToNat3 (U \ M)).testBit 1 then w1 else 0) : ℕ) : ZMod 2) := by
        intro U
        have h0 : (maskToNat3 (U \ M)).testBit 0 = decide ((0 : Fin 3) ∈ U) := by
          have hm := mem_nat3ToMask_testBit (maskToNat3 (U \ M)) 0
          rw [nat3ToMask_maskToNat3] at hm
          have hmem : (0 : Fin 3) ∈ U \ M ↔ (0 : Fin 3) ∈ U := by simp [M]
          rw [hmem] at hm
          cases hb : (maskToNat3 (U \ M)).testBit 0 <;> simp [hm, hb]
        have h1 : (maskToNat3 (U \ M)).testBit 1 = decide ((1 : Fin 3) ∈ U) := by
          have hm := mem_nat3ToMask_testBit (maskToNat3 (U \ M)) 1
          rw [nat3ToMask_maskToNat3] at hm
          have hmem : (1 : Fin 3) ∈ U \ M ↔ (1 : Fin 3) ∈ U := by simp [M]
          rw [hmem] at hm
          cases hb : (maskToNat3 (U \ M)).testBit 1 <;> simp [hm, hb]
        rw [Fin.sum_univ_five]
        have hn0 : (0 : Fin 5) ∉ U.image armSite := fun h => by
          rcases Finset.mem_image.mp h with ⟨z, _, hz⟩; fin_cases z <;> exact absurd hz (by decide)
        have hn1 : (1 : Fin 5) ∉ U.image armSite := fun h => by
          rcases Finset.mem_image.mp h with ⟨z, _, hz⟩; fin_cases z <;> exact absurd hz (by decide)
        have ha0 : (2 : Fin 5) ∈ U.image armSite ↔ (0 : Fin 3) ∈ U := by
          simp [armSite]; constructor
          · rintro ⟨z, hz, hE⟩; fin_cases z <;> (try exact hz) <;> exact absurd hE (by decide)
          · intro h; exact ⟨0, h, rfl⟩
        have ha1 : (3 : Fin 5) ∈ U.image armSite ↔ (1 : Fin 3) ∈ U := by
          simp [armSite]; constructor
          · rintro ⟨z, hz, hE⟩; fin_cases z <;> (try exact hz) <;> exact absurd hE (by decide)
          · intro h; exact ⟨1, h, rfl⟩
        simp only [siteInd, hn0, hn1, ha0, ha1, h0, h1, φ, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero]
        by_cases b0 : (0 : Fin 3) ∈ U <;> by_cases b1 : (1 : Fin 3) ∈ U <;> simp [b0, b1]
      have hDotZero : ∀ A ∈ sepHubPrem S T M, (∑ e : Fin 5, siteInd (ZMod 2) A e * φ e) = 0 := by
        intro A hA
        simp only [sepHubPrem, Finset.mem_union, Finset.mem_image] at hA
        rcases hA with (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨i, hi, rfl⟩
        · have hj := List.all_eq_true.mp hAll4 (maskToNat3 (U \ M)) (List.mem_range.mpr (hMaskLt4 U))
          rw [Bool.and_eq_true] at hj
          have hsj := hj.1; rw [hSsub U hU] at hsj
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hsj
          have hSplit : (∑ e : Fin 5, siteInd (ZMod 2) (srcScope U) e * φ e) =
              φ 0 + ∑ e : Fin 5, siteInd (ZMod 2) (U.image armSite) e * φ e := by
            rw [Fin.sum_univ_five, Fin.sum_univ_five]
            have hn0 : (0 : Fin 5) ∉ U.image armSite := fun h => by
              rcases Finset.mem_image.mp h with ⟨z, _, hz⟩; fin_cases z <;> exact absurd hz (by decide)
            have hn1 : (1 : Fin 5) ∉ U.image armSite := fun h => by
              rcases Finset.mem_image.mp h with ⟨z, _, hz⟩; fin_cases z <;> exact absurd hz (by decide)
            simp [srcScope, siteInd, hn0, hn1]; ring
          rw [hSplit, hArmSum U]
          have hCastEq : (((if (maskToNat3 (U \ M)).testBit 0 then w0 else 0) +
                (if (maskToNat3 (U \ M)).testBit 1 then w1 else 0) : ℕ) : ZMod 2) = (a : ZMod 2) := by
            rw [← ZMod.natCast_mod _ 2, ← ZMod.natCast_mod a 2, hsj]
          rw [hCastEq]; simp [φ, CharTwo.add_self_eq_zero]
        · have hj := List.all_eq_true.mp hAll4 (maskToNat3 (V \ M)) (List.mem_range.mpr (hMaskLt4 V))
          rw [Bool.and_eq_true] at hj
          have htj := hj.2; rw [hTsub V hV] at htj
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at htj
          have hSplit : (∑ e : Fin 5, siteInd (ZMod 2) (snkScope V) e * φ e) =
              φ 1 + ∑ e : Fin 5, siteInd (ZMod 2) (V.image armSite) e * φ e := by
            rw [Fin.sum_univ_five, Fin.sum_univ_five]
            have hn0 : (0 : Fin 5) ∉ V.image armSite := fun h => by
              rcases Finset.mem_image.mp h with ⟨z, _, hz⟩; fin_cases z <;> exact absurd hz (by decide)
            have hn1 : (1 : Fin 5) ∉ V.image armSite := fun h => by
              rcases Finset.mem_image.mp h with ⟨z, _, hz⟩; fin_cases z <;> exact absurd hz (by decide)
            simp [snkScope, siteInd, hn0, hn1]; ring
          rw [hSplit, hArmSum V]
          have hCastEq : (((if (maskToNat3 (V \ M)).testBit 0 then w0 else 0) +
                (if (maskToNat3 (V \ M)).testBit 1 then w1 else 0) : ℕ) : ZMod 2) = (b : ZMod 2) := by
            rw [← ZMod.natCast_mod _ 2, ← ZMod.natCast_mod b 2, htj]
          rw [hCastEq]; simp [φ, CharTwo.add_self_eq_zero]
        · have : i = 2 := by simpa [M] using hi
          subst this; rw [Fin.sum_univ_five]; simp [siteInd, armSite, φ]
      have hL : (∑ e : Fin 5, allOnesSite (ZMod 2) e * φ e) = 0 := by
        rw [← hEq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun A hA => by simp_rw [mul_assoc, ← Finset.mul_sum, hDotZero A hA, mul_zero]
      have hR : (∑ e : Fin 5, allOnesSite (ZMod 2) e * φ e) ≠ 0 := by
        rw [Fin.sum_univ_five]
        simp only [allOnesSite, one_mul, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero]
        intro h0
        have hEqZ : ((a + b : ℕ) : ZMod 2) = ((w0 + w1 : ℕ) : ZMod 2) := by
          push_cast; linear_combination -h0
        rw [← ZMod.natCast_mod (a + b) 2, ← ZMod.natCast_mod (w0 + w1) 2] at hEqZ
        have hModEq : (a + b) % 2 = (w0 + w1) % 2 := by
          have hv := congrArg ZMod.val hEqZ
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
               ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hv
        simp [hModEq] at hNeMod
      exact hR hL

/-- Helper: invariance of `InIntSiteSpan` under arm permutation `σ : Equiv.Perm (Fin 3)`. -/
private lemma inIntSiteSpan_image_perm (σ : Equiv.Perm (Fin 3))
    {S T : Finset (Finset (Fin 3))} {M : Finset (Fin 3)}
    (hInt : InIntSiteSpan S T M) :
    InIntSiteSpan (S.image (·.image σ)) (T.image (·.image σ)) (M.image σ) := by
  have h1 := sepHub_span_sym_iff (R := ℤ) σ ∅ S T M
  have hEq : ∀ F : Finset (Finset (Fin 3)),
      F.image (symMask3 σ ∅) = F.image (·.image σ) := fun F =>
    Finset.image_congr fun U _ => by simp [symMask3]
  rw [hEq, hEq] at h1
  exact h1.mpr hInt

/-- **HEADLINE THEOREM A2 (`theta3_separate_entails_iff_genInvTNEq`, `16a.md` §3):**
For EVERY one of the `2¹⁹ = 524,288` separate-hub families `(S, T, M)` on `Θ(2,2,2)`,
unrestricted tensor-network entailment holds **if and only if** `fullExpr false = fullExpr true`
is derivable in the original fixed-leg pure `GenInvTNEq` calculus! -/
theorem theta3_separate_entails_iff_genInvTNEq
    (S T : Finset (Finset (Fin 3))) (M : Finset (Fin 3)) :
    HyperTNEntails theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M)) ↔
      GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
        (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
  constructor
  · intro hEnt
    have hInt : InIntSiteSpan S T M :=
      (theta222_separateHub_entailsK_iff_intLattice S T M).1.mp hEnt
    -- Case-split on the 8 possible midpoint masks `M : Finset (Fin 3)`, permuting to `∅`, `{2}`, `{1,2}`, or `univ`!
    have hPermReduce : ∀ (σ : Equiv.Perm (Fin 3)) (M₀ : Finset (Fin 3)),
        M.image σ = M₀ →
        (∀ S' T', InIntSiteSpan S' T' M₀ →
          GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S' T' M₀))
            (fullExpr theta222Inc false) (fullExpr theta222Inc true)) →
        GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))
          (fullExpr theta222Inc false) (fullExpr theta222Inc true) := by
      intro σ M₀ hM hCan
      have hInt' : InIntSiteSpan (S.image (·.image σ)) (T.image (·.image σ)) M₀ := by
        rw [← hM]; exact inIntSiteSpan_image_perm σ hInt
      have hDer' := hCan _ _ hInt'
      have hBack := theta222_sym_perm σ.symm hDer'
      have hImgInv : ∀ F : Finset (Finset (Fin 3)),
          (F.image (·.image σ)).image (·.image σ.symm) = F := fun F => by
        ext U; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
          have : (V.image σ).image σ.symm = V := by ext a; simp [Finset.mem_image]
          rwa [this]
        · intro hU
          exact ⟨U.image σ, ⟨U, hU, rfl⟩, by ext a; simp [Finset.mem_image]⟩
      have hMInv : M₀.image σ.symm = M := by
        rw [← hM]; ext a; simp [Finset.mem_image]
      rwa [hImgInv S, hImgInv T, hMInv] at hBack
    by_cases h0 : (0 : Fin 3) ∈ M <;> by_cases h1 : (1 : Fin 3) ∈ M <;> by_cases h2 : (2 : Fin 3) ∈ M
    · have hM : M = Finset.univ := by ext a; fin_cases a <;> simp [h0, h1, h2]
      rw [hM] at hInt ⊢; exact theta3_mid012_to_genInvTNEq S T hInt
    · exact hPermReduce (Equiv.swap 0 2) {1, 2}
        (by have hM : M = {0, 1} := by ext a; fin_cases a <;> simp [h0, h1, h2]
            rw [hM]; decide) theta3_mid12_to_genInvTNEq
    · exact hPermReduce (Equiv.swap 0 1) {1, 2}
        (by have hM : M = {0, 2} := by ext a; fin_cases a <;> simp [h0, h1, h2]
            rw [hM]; decide) theta3_mid12_to_genInvTNEq
    · exact hPermReduce (Equiv.swap 0 2) {2}
        (by have hM : M = {0} := by ext a; fin_cases a <;> simp [h0, h1, h2]
            rw [hM]; decide) theta3_mid2_to_genInvTNEq
    · have hM : M = {1, 2} := by ext a; fin_cases a <;> simp [h0, h1, h2]
      rw [hM] at hInt ⊢; exact theta3_mid12_to_genInvTNEq S T hInt
    · exact hPermReduce (Equiv.swap 1 2) {2}
        (by have hM : M = {1} := by ext a; fin_cases a <;> simp [h0, h1, h2]
            rw [hM]; decide) theta3_mid2_to_genInvTNEq
    · have hM : M = {2} := by ext a; fin_cases a <;> simp [h0, h1, h2]
      rw [hM] at hInt ⊢; exact theta3_mid2_to_genInvTNEq S T hInt
    · have hM : M = ∅ := by ext a; fin_cases a <;> simp [h0, h1, h2]
      rw [hM] at hInt ⊢; exact theta3_noMid_inIntSiteSpan_to_genInvTNEq S T hInt
  · intro hDer
    exact (hyperTNEntailsK_real_iff).mp (genInvTNEq_to_hyperTNEntailsK hDer ℝ)

/-- **HEADLINE THEOREM A3 (`theta3_separate_entails_allChar`, `16a.md` §3):**
Every separate-hub `Θ(2,2,2)` family entailing over `ℝ` entails over **EVERY** field `K`
(arbitrary characteristic `0` or prime `p`)! -/
theorem theta3_separate_entails_allChar (K : Type) [Field K]
    (S T : Finset (Finset (Fin 3))) (M : Finset (Fin 3))
    (hEnt : HyperTNEntails theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M)) :=
  genInvTNEq_to_hyperTNEntailsK ((theta3_separate_entails_iff_genInvTNEq S T M).mp hEnt) K

open Classical in
/-- **HEADLINE THEOREM A4 (`theta3_separate_pureCount_512530`, `16a.md` §3):**
Exactly **512,530** of the `2¹⁹ = 524,288` separate-hub `Θ(2,2,2)` families compile in the
original fixed-leg pure `GenInvTNEq` calculus! -/
theorem theta3_separate_pureCount_512530 :
    (Finset.univ.filter (fun p : Finset (Finset (Fin 3)) × Finset (Finset (Fin 3)) × Finset (Fin 3) =>
      GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem p.1 p.2.1 p.2.2))
        (fullExpr theta222Inc false) (fullExpr theta222Inc true))).card = 512530 := by
  have hEqFilt :
      Finset.univ.filter (fun p : Finset (Finset (Fin 3)) × Finset (Finset (Fin 3)) × Finset (Fin 3) =>
        GenInvTNEq theta222Inc (exactPremSet theta222Inc (sepHubPrem p.1 p.2.1 p.2.2))
          (fullExpr theta222Inc false) (fullExpr theta222Inc true)) =
      Finset.univ.filter (fun p : Finset (Finset (Fin 3)) × Finset (Finset (Fin 3)) × Finset (Fin 3) =>
        InIntSiteSpan p.1 p.2.1 p.2.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← theta3_separate_entails_iff_genInvTNEq p.1 p.2.1 p.2.2]
    exact (theta222_separateHub_entailsK_iff_intLattice p.1 p.2.1 p.2.2).1
  rw [hEqFilt]
  exact theta222_separateHub_exact_counts.1

open CausalModel GeneralizedQ PartialScope TCCompleteness TCAllDomainGoal2AComplete in
/-- **HEADLINE THEOREM A5 (`eqOnly_of_guardSepTheta222`, `16a.md` §3):**
Whenever a causal query `(G, 𝒟, X_T, Y_T)` is `PGIdentifiable` and its district-guard test is
isomorphic to ANY separate-hub `Θ(2,2,2)` family `(S, T, M)`, it compiles directly into the
pure `ofEq`-only graph calculus `EqGeneralTNGenInvIdentifies`! -/
theorem eqOnly_of_guardSepTheta222
    {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hPG : PGIdentifiable G 𝒟 X_T Y_T)
    (eE : Fin 5 ≃ DgE G X_T Y_T) (eL : Fin 6 ≃ DgL G X_T Y_T)
    (hInc : ∀ e, dgInc G X_T Y_T (eE e) = (theta222Inc e).map eL.toEmbedding)
    (S T : Finset (Finset (Fin 3))) (M : Finset (Fin 3))
    (hPremEq : districtGuardPrem G 𝒟 X_T Y_T =
      (exactPremSet theta222Inc (sepHubPrem S T M)).image
        (fun p => (p.1.map eE.toEmbedding, p.2.map eL.toEmbedding))) :
    EqGeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  by_cases hXempty : X_T = ∅
  · subst hXempty; exact .empty _
  · have hXne : X_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
    have hEntGuard : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
      by_contra hNot
      exact not_hyperTNEntails_districtGuard_implies_not_PG hD hXY hXne hNot hPG
    have hEntTheta : HyperTNEntails theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M)) :=
      hyperTNEntails_pullback_iso eE eL hInc hPremEq hEntGuard
    have hThetaEq := (theta3_separate_entails_iff_genInvTNEq S T M).mp hEntTheta
    have hGuardEq := genInvTNEq_of_iso (Prem₂ := districtGuardPrem G 𝒟 X_T Y_T) eE eL hInc
      (fun p hp => by rw [hPremEq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩) hThetaEq
    exact eqOnly_of_guardGenInvTNEq hD hXY hGuardEq

open CausalModel GeneralizedQ PartialScope TCCompleteness TCAllDomainGoal2AComplete in
/-- Direct owned-district ADMG realization corollary (`owned_eqOnly_of_sepTheta222`):
every entailing separate-hub `Θ(2,2,2)` family compiles into `EqGeneralTNGenInvIdentifies` on
its Module `#140` owned-incidence ADMG! -/
theorem owned_eqOnly_of_sepTheta222
    (owner : Fin 6 → Fin 5) (hOwn : ∀ l, l ∈ theta222Inc (owner l))
    (S T : Finset (Finset (Fin 3))) (M : Finset (Fin 3))
    (hWF : IsWellFormedInternalPrem theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M)))
    (hEnt : HyperTNEntails theta222Inc (exactPremSet theta222Inc (sepHubPrem S T M))) :
    EqGeneralTNGenInvIdentifies (ownedIncidenceADMG theta222Inc owner)
      ((exactPremSet theta222Inc (sepHubPrem S T M)).image (ownedInput owner))
      (ownedTarget (Fin 5) (Fin 6)) ∅ :=
  owned_eqOnly_of_genInvTNEq theta222Inc owner hOwn
    (exactPremSet theta222Inc (sepHubPrem S T M)) hWF
    ((theta3_separate_entails_iff_genInvTNEq S T M).mp hEnt)

end PartAClassificationTheta3

/-! ==========================================================================
## Part B — Ordered Joint Cuts on `C_m ∨ C_n` & Singular Non-Switch `C₄ ∨ C₅` Witness (`16a.md` §§4–5)
========================================================================== -/

section PartBOrderedJointCuts

/-- Strictly increasing ordered joint cuts `(p t, q t)` (`t : Fin k`, `k ≥ 3`) on the two lobes of
`figure8Inc m n`, synchronized so the hub `none` lies in a single wrapping block (`p 0 = 0 ↔ q 0 = 0`). -/
structure StrictJointCuts (m n k : ℕ) [NeZero m] [NeZero n] [NeZero k] where
  hk : 3 ≤ k
  p : Fin k → Fin m
  q : Fin k → Fin n
  hpMono : StrictMono p
  hqMono : StrictMono q
  hZeroSync : p 0 = 0 ↔ q 0 = 0

namespace StrictJointCuts

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-- Physical wire pair `{Sum.inl (p t), Sum.inr (q t)}` at joint cut `t : Fin k`. -/
def cutLegs (C : StrictJointCuts m n k) (t : Fin k) : Finset (Fig8Leg m n) :=
  {Sum.inl (C.p t), Sum.inr (C.q t)}

lemma cutLegs_disjoint (C : StrictJointCuts m n k) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    Disjoint (C.cutLegs t₁) (C.cutLegs t₂) := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  simp only [cutLegs, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq
  · exact hne (C.hpMono.injective (Sum.inl.inj hEq))
  · cases hEq
  · cases hEq
  · exact hne (C.hqMono.injective (Sum.inr.inj hEq))

/-- **`pairLegSubstitution_preserves_disjoint` (`16a.md` §4):**
Replacing each abstract cycle leg `t : Fin k` by its physical pair `C.cutLegs t` preserves
disjointness of arbitrary leg subsets. -/
theorem pairLegSubstitution_preserves_disjoint (C : StrictJointCuts m n k)
    {S₁ S₂ : Finset (Fin k)} (hDisj : Disjoint S₁ S₂) :
    Disjoint (S₁.biUnion C.cutLegs) (S₂.biUnion C.cutLegs) := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  rcases Finset.mem_biUnion.mp h1 with ⟨t₁, ht₁, hl₁⟩
  rcases Finset.mem_biUnion.mp h2 with ⟨t₂, ht₂, hl₂⟩
  have hne : t₁ ≠ t₂ := fun h => Finset.disjoint_left.mp hDisj ht₁ (h ▸ ht₂)
  exact Finset.disjoint_left.mp (C.cutLegs_disjoint hne) hl₁ hl₂

lemma biUnion_cutLegs_sdiff (C : StrictJointCuts m n k) (S₁ S₂ : Finset (Fin k)) :
    (S₁ \ S₂).biUnion C.cutLegs = S₁.biUnion C.cutLegs \ S₂.biUnion C.cutLegs := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, hlt⟩
    refine ⟨⟨t, ht1, hlt⟩, ?_⟩
    rintro ⟨t', ht'2, hlt'⟩
    have hne : t ≠ t' := fun h => ht2 (h ▸ ht'2)
    exact Finset.disjoint_left.mp (C.cutLegs_disjoint hne) hlt hlt'
  · rintro ⟨⟨t, ht1, hlt⟩, hNot⟩
    refine ⟨t, ⟨ht1, fun ht2 => hNot ⟨t, ht2, hlt⟩⟩, hlt⟩

private lemma k_pos (C : StrictJointCuts m n k) : 0 < k := by have := C.hk; omega

private lemma succ_val_eq (C : StrictJointCuts m n k) (t : Fin k) :
    (t + 1).val = if t.val + 1 < k then t.val + 1 else 0 := by
  have hk := C.hk
  have ht := t.isLt
  have h1 : (1 : Fin k).val = 1 := by rw [Fin.val_one' k, Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have : t.val + 1 = k := by omega
    rw [this, Nat.mod_self]

/-- Lobe-1 open arc between `C.p t` and `C.p (t + 1)`. -/
def lobe1Arc (C : StrictJointCuts m n k) (t : Fin k) : OpenArc m where
  start := C.p t
  len := if h : t.val + 1 < k then (C.p ⟨t.val + 1, h⟩).val - (C.p t).val
         else m - (C.p t).val + (C.p 0).val
  hlen_pos := by
    split_ifs with h
    · have hlt := C.hpMono (show t < ⟨t.val + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
      exact Nat.sub_pos_of_lt hlt
    · have := (C.p t).isLt; omega
  hlen_lt := by
    split_ifs with h
    · have := (C.p ⟨t.val + 1, h⟩).isLt; omega
    · have hk := C.hk
      have h0t : (0 : Fin k) < t := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
      have hlt := C.hpMono h0t
      have := (C.p t).isLt
      omega

/-- Lobe-2 open arc between `C.q t` and `C.q (t + 1)`. -/
def lobe2Arc (C : StrictJointCuts m n k) (t : Fin k) : OpenArc n where
  start := C.q t
  len := if h : t.val + 1 < k then (C.q ⟨t.val + 1, h⟩).val - (C.q t).val
         else n - (C.q t).val + (C.q 0).val
  hlen_pos := by
    split_ifs with h
    · have hlt := C.hqMono (show t < ⟨t.val + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
      exact Nat.sub_pos_of_lt hlt
    · have := (C.q t).isLt; omega
  hlen_lt := by
    split_ifs with h
    · have := (C.q ⟨t.val + 1, h⟩).isLt; omega
    · have hk := C.hk
      have h0t : (0 : Fin k) < t := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
      have hlt := C.hqMono h0t
      have := (C.q t).isLt
      omega

lemma lobe1Arc_end (C : StrictJointCuts m n k) (t : Fin k) :
    (C.lobe1Arc t).arcEnd = C.p (t + 1) := by
  apply Fin.ext
  have hval := C.succ_val_eq t
  simp only [OpenArc.arcEnd, Fin.val_add, finNat_val, lobe1Arc]
  split_ifs at hval ⊢ with h
  · have hlt : (C.p t).val < (C.p ⟨t.val + 1, h⟩).val :=
      C.hpMono (Fin.mk_lt_mk.mpr (by omega))
    have hltM := (C.p ⟨t.val + 1, h⟩).isLt
    have hsubLt : (C.p ⟨t.val + 1, h⟩).val - (C.p t).val < m := by omega
    rw [Nat.mod_eq_of_lt hsubLt, Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_eq_of_lt hltM]
    exact congrArg (fun x : Fin k => (C.p x).val) (Fin.ext hval.symm)
  · have hk := C.hk
    have hlt0 : (C.p 0).val < (C.p t).val :=
      C.hpMono (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
    have hltM := (C.p t).isLt
    have hlt0M := (C.p 0).isLt
    have hlenLt : m - (C.p t).val + (C.p 0).val < m := by omega
    rw [Nat.mod_eq_of_lt hlenLt]
    have hsum : (C.p t).val + (m - (C.p t).val + (C.p 0).val) = (C.p 0).val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt0M]
    exact congrArg (fun x : Fin k => (C.p x).val) (Fin.ext hval.symm)

lemma lobe2Arc_end (C : StrictJointCuts m n k) (t : Fin k) :
    (C.lobe2Arc t).arcEnd = C.q (t + 1) := by
  apply Fin.ext
  have hval := C.succ_val_eq t
  simp only [OpenArc.arcEnd, Fin.val_add, finNat_val, lobe2Arc]
  split_ifs at hval ⊢ with h
  · have hlt : (C.q t).val < (C.q ⟨t.val + 1, h⟩).val :=
      C.hqMono (Fin.mk_lt_mk.mpr (by omega))
    have hltN := (C.q ⟨t.val + 1, h⟩).isLt
    have hsubLt : (C.q ⟨t.val + 1, h⟩).val - (C.q t).val < n := by omega
    rw [Nat.mod_eq_of_lt hsubLt, Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_eq_of_lt hltN]
    exact congrArg (fun x : Fin k => (C.q x).val) (Fin.ext hval.symm)
  · have hk := C.hk
    have hlt0 : (C.q 0).val < (C.q t).val :=
      C.hqMono (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
    have hltN := (C.q t).isLt
    have hlt0N := (C.q 0).isLt
    have hlenLt : n - (C.q t).val + (C.q 0).val < n := by omega
    rw [Nat.mod_eq_of_lt hlenLt]
    have hsum : (C.q t).val + (n - (C.q t).val + (C.q 0).val) = (C.q 0).val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt0N]
    exact congrArg (fun x : Fin k => (C.q x).val) (Fin.ext hval.symm)

/-- Helper characterizing membership in a `lobe1Arc` by cyclic interval bounds. -/
private lemma mem_lobeArc_iff {M : ℕ} [NeZero M] (hk : 3 ≤ k) (f : Fin k → Fin M) (hf : StrictMono f)
    (t : Fin k) (x : Fin M) :
    let len := if h : t.val + 1 < k then (f ⟨t.val + 1, h⟩).val - (f t).val else M - (f t).val + (f 0).val
    x ∈ (Finset.range len).image (fun r => f t + finNat M r) ↔
      if h : t.val + 1 < k then (f t).val ≤ x.val ∧ x.val < (f ⟨t.val + 1, h⟩).val
      else (f t).val ≤ x.val ∨ x.val < (f 0).val := by
  dsimp only
  split_ifs with h
  · have hlt : (f t).val < (f ⟨t.val + 1, h⟩).val := hf (Fin.mk_lt_mk.mpr (by omega))
    have hltM := (f ⟨t.val + 1, h⟩).isLt
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      simp only [Fin.val_add, finNat_val, Nat.mod_eq_of_lt (by omega : r < M),
        Nat.mod_eq_of_lt (by omega : (f t).val + r < M)]
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨x.val - (f t).val, by omega, Fin.ext ?_⟩
      simp only [Fin.val_add, finNat_val, Nat.mod_eq_of_lt (by omega : x.val - (f t).val < M)]
      rw [Nat.add_sub_of_le h1, Nat.mod_eq_of_lt x.isLt]
  · have h0t : (0 : Fin k) < t := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
    have hlt0 : (f 0).val < (f t).val := hf h0t
    have hltM := (f t).isLt
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      simp only [Fin.val_add, finNat_val, Nat.mod_eq_of_lt (by omega : r < M)]
      by_cases hwrap : (f t).val + r < M
      · rw [Nat.mod_eq_of_lt hwrap]; omega
      · have hsub : ((f t).val + r) % M = (f t).val + r - M := by
          calc ((f t).val + r) % M = (((f t).val + r - M) + M) % M := by congr 1; omega
            _ = ((f t).val + r - M) % M := Nat.add_mod_right _ _
            _ = (f t).val + r - M := Nat.mod_eq_of_lt (by omega)
        rw [hsub]; omega
    · rintro (hge | hlt)
      · refine ⟨x.val - (f t).val, by omega, Fin.ext ?_⟩
        simp only [Fin.val_add, finNat_val, Nat.mod_eq_of_lt (by omega : x.val - (f t).val < M)]
        rw [Nat.add_sub_of_le hge, Nat.mod_eq_of_lt x.isLt]
      · refine ⟨M - (f t).val + x.val, by omega, Fin.ext ?_⟩
        simp only [Fin.val_add, finNat_val, Nat.mod_eq_of_lt (by omega : M - (f t).val + x.val < M)]
        have hsum : (f t).val + (M - (f t).val + x.val) = x.val + M := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private lemma mem_lobe1Arc_iff (C : StrictJointCuts m n k) (t : Fin k) (x : Fin m) :
    x ∈ (C.lobe1Arc t).arcFactors ↔
      if h : t.val + 1 < k then (C.p t).val ≤ x.val ∧ x.val < (C.p ⟨t.val + 1, h⟩).val
      else (C.p t).val ≤ x.val ∨ x.val < (C.p 0).val :=
  mem_lobeArc_iff C.hk C.p C.hpMono t x

private lemma mem_lobe2Arc_iff (C : StrictJointCuts m n k) (t : Fin k) (y : Fin n) :
    y ∈ (C.lobe2Arc t).arcFactors ↔
      if h : t.val + 1 < k then (C.q t).val ≤ y.val ∧ y.val < (C.q ⟨t.val + 1, h⟩).val
      else (C.q t).val ≤ y.val ∨ y.val < (C.q 0).val :=
  mem_lobeArc_iff C.hk C.q C.hqMono t y

private lemma zero_mem_lobe1Arc_iff_lobe2Arc (C : StrictJointCuts m n k) (t : Fin k) :
    (0 : Fin m) ∈ (C.lobe1Arc t).arcFactors ↔ (0 : Fin n) ∈ (C.lobe2Arc t).arcFactors := by
  rw [C.mem_lobe1Arc_iff, C.mem_lobe2Arc_iff]
  have hp0 : (C.p 0 = 0) ↔ (C.p 0).val = 0 := ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
  have hq0 : (C.q 0 = 0) ↔ (C.q 0).val = 0 := ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
  split_ifs with h
  · have hposP : ∀ s : Fin k, 0 < s.val → 0 < (C.p s).val := fun s hs => by
      have h0s : (0 : Fin k) < s := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (C.hpMono h0s)
    have hposQ : ∀ s : Fin k, 0 < s.val → 0 < (C.q s).val := fun s hs => by
      have h0s : (0 : Fin k) < s := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (C.hqMono h0s)
    by_cases ht0 : t.val = 0
    · have htEq : t = 0 := Fin.ext ht0; subst htEq
      have h1 : 0 < (C.p ⟨1, h⟩).val := hposP ⟨1, h⟩ Nat.zero_lt_one
      have h2 : 0 < (C.q ⟨1, h⟩).val := hposQ ⟨1, h⟩ Nat.zero_lt_one
      simp only [Fin.val_zero, Nat.le_zero, h1, h2, and_true, ← hp0, ← hq0]
      exact C.hZeroSync
    · have h1 : 0 < (C.p t).val := hposP t (by omega)
      have h2 : 0 < (C.q t).val := hposQ t (by omega)
      simp only [Fin.val_zero]; omega
  · have hk := C.hk
    have h0t : (0 : Fin k) < t := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
    have hposP : 0 < (C.p t).val := Nat.lt_of_le_of_lt (Nat.zero_le _) (C.hpMono h0t)
    have hposQ : 0 < (C.q t).val := Nat.lt_of_le_of_lt (Nat.zero_le _) (C.hqMono h0t)
    simp only [Fin.val_zero, show ¬ ((C.p t).val ≤ 0) by omega, show ¬ ((C.q t).val ≤ 0) by omega, false_or]
    have h1 : (0 < (C.p 0).val) ↔ C.p 0 ≠ 0 := by rw [ne_eq, hp0]; omega
    have h2 : (0 < (C.q 0).val) ↔ C.q 0 ≠ 0 := by rw [ne_eq, hq0]; omega
    rw [h1, h2]; exact not_congr C.hZeroSync

/-- Macro block `t : Fin k` on `Fig8Site m n`: union of lobe-1 segment `lobe1Arc t` and lobe-2 segment `lobe2Arc t`. -/
def block (C : StrictJointCuts m n k) (t : Fin k) : Finset (Fig8Site m n) :=
  (C.lobe1Arc t).arcFactors.image fig8Emb1 ∪ (C.lobe2Arc t).arcFactors.image fig8Emb2

private lemma lobeArc_partition {M : ℕ} [NeZero M] (hk : 3 ≤ k) (f : Fin k → Fin M) (hf : StrictMono f) :
    (∀ x : Fin M, ∃ t : Fin k,
      if h : t.val + 1 < k then (f t).val ≤ x.val ∧ x.val < (f ⟨t.val + 1, h⟩).val
      else (f t).val ≤ x.val ∨ x.val < (f 0).val) ∧
    (∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → ∀ x : Fin M,
      ¬ ((if h : t₁.val + 1 < k then (f t₁).val ≤ x.val ∧ x.val < (f ⟨t₁.val + 1, h⟩).val
          else (f t₁).val ≤ x.val ∨ x.val < (f 0).val) ∧
         (if h : t₂.val + 1 < k then (f t₂).val ≤ x.val ∧ x.val < (f ⟨t₂.val + 1, h⟩).val
          else (f t₂).val ≤ x.val ∨ x.val < (f 0).val))) := by
  constructor
  · intro x
    by_cases hlt0 : x.val < (f 0).val
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      simp [hnot, hlt0]
    · -- Largest `t : Fin k` with `(f t).val ≤ x.val`
      let S : Finset (Fin k) := Finset.univ.filter (fun t => (f t).val ≤ x.val)
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      let t := S.max' hSne
      have htS : t ∈ S := Finset.max'_mem S hSne
      have htle : (f t).val ≤ x.val := (Finset.mem_filter.mp htS).2
      refine ⟨t, ?_⟩
      split_ifs with h
      · refine ⟨htle, ?_⟩
        by_contra hge; push Not at hge
        have hmem : (⟨t.val + 1, h⟩ : Fin k) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hleMax := Finset.le_max' S ⟨t.val + 1, h⟩ hmem
        have : t.val + 1 ≤ t.val := hleMax
        omega
      · exact Or.inl htle
  · intro t₁ t₂ hne x ⟨h1, h2⟩
    have hOrder : ∀ a b : Fin k, a < b →
        ¬ ((if h : a.val + 1 < k then (f a).val ≤ x.val ∧ x.val < (f ⟨a.val + 1, h⟩).val
            else (f a).val ≤ x.val ∨ x.val < (f 0).val) ∧
           (if h : b.val + 1 < k then (f b).val ≤ x.val ∧ x.val < (f ⟨b.val + 1, h⟩).val
            else (f b).val ≤ x.val ∨ x.val < (f 0).val)) := by
      intro a b hab ⟨ha, hb⟩
      have haLt : a.val + 1 < k := by have := b.isLt; have : a.val < b.val := hab; omega
      simp only [haLt, ↓reduceDIte] at ha
      have hleB : (f ⟨a.val + 1, haLt⟩).val ≤ (f b).val := by
        have : (⟨a.val + 1, haLt⟩ : Fin k) ≤ b := Fin.mk_le_mk.mpr (by have : a.val < b.val := hab; omega)
        exact hf.monotone this
      have h0a : (f 0).val ≤ (f a).val := hf.monotone (Fin.zero_le a)
      split_ifs at hb with hbLt
      · omega
      · omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hOrder t₁ t₂ hlt ⟨h1, h2⟩
    · exact hOrder t₂ t₁ hgt ⟨h2, h1⟩

lemma block_disjoint (C : StrictJointCuts m n k) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    Disjoint (C.block t₁) (C.block t₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have hP1 := (lobeArc_partition C.hk C.p C.hpMono).2 t₁ t₂ hne
  have hP2 := (lobeArc_partition C.hk C.q C.hqMono).2 t₁ t₂ hne
  rcases e with _ | (⟨i, hi⟩ | ⟨j, hj⟩)
  · have h1 : (0 : Fin m) ∈ (C.lobe1Arc t₁).arcFactors := by
      rcases Finset.mem_union.mp he1 with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨a, ha, ha0⟩
        have : a = 0 := fig8Emb1_injective (m := m) (n := n) (by rw [ha0]; simp [fig8Emb1])
        exact this ▸ ha
      · rcases Finset.mem_image.mp hR with ⟨b, hb, hb0⟩
        have : b = 0 := fig8Emb2_injective (m := m) (n := n) (by rw [hb0]; simp [fig8Emb2])
        exact (C.zero_mem_lobe1Arc_iff_lobe2Arc t₁).mpr (this ▸ hb)
    have h2 : (0 : Fin m) ∈ (C.lobe1Arc t₂).arcFactors := by
      rcases Finset.mem_union.mp he2 with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨a, ha, ha0⟩
        have : a = 0 := fig8Emb1_injective (m := m) (n := n) (by rw [ha0]; simp [fig8Emb1])
        exact this ▸ ha
      · rcases Finset.mem_image.mp hR with ⟨b, hb, hb0⟩
        have : b = 0 := fig8Emb2_injective (m := m) (n := n) (by rw [hb0]; simp [fig8Emb2])
        exact (C.zero_mem_lobe1Arc_iff_lobe2Arc t₂).mpr (this ▸ hb)
    rw [C.mem_lobe1Arc_iff] at h1 h2
    exact hP1 0 ⟨h1, h2⟩
  · have h1 : i ∈ (C.lobe1Arc t₁).arcFactors := by
      rcases Finset.mem_union.mp he1 with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨a, ha, haEq⟩
        have : a = i := fig8Emb1_injective (m := m) (n := n) (by rw [haEq]; simp [fig8Emb1, hi])
        exact this ▸ ha
      · rcases Finset.mem_image.mp hR with ⟨b, _, hbEq⟩
        by_cases hb0 : b = 0 <;> simp [fig8Emb2, hb0] at hbEq
    have h2 : i ∈ (C.lobe1Arc t₂).arcFactors := by
      rcases Finset.mem_union.mp he2 with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨a, ha, haEq⟩
        have : a = i := fig8Emb1_injective (m := m) (n := n) (by rw [haEq]; simp [fig8Emb1, hi])
        exact this ▸ ha
      · rcases Finset.mem_image.mp hR with ⟨b, _, hbEq⟩
        by_cases hb0 : b = 0 <;> simp [fig8Emb2, hb0] at hbEq
    rw [C.mem_lobe1Arc_iff] at h1 h2
    exact hP1 i ⟨h1, h2⟩
  · have h1 : j ∈ (C.lobe2Arc t₁).arcFactors := by
      rcases Finset.mem_union.mp he1 with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨a, _, haEq⟩
        by_cases ha0 : a = 0 <;> simp [fig8Emb1, ha0] at haEq
      · rcases Finset.mem_image.mp hR with ⟨b, hb, hbEq⟩
        have : b = j := fig8Emb2_injective (m := m) (n := n) (by rw [hbEq]; simp [fig8Emb2, hj])
        exact this ▸ hb
    have h2 : j ∈ (C.lobe2Arc t₂).arcFactors := by
      rcases Finset.mem_union.mp he2 with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨a, _, haEq⟩
        by_cases ha0 : a = 0 <;> simp [fig8Emb1, ha0] at haEq
      · rcases Finset.mem_image.mp hR with ⟨b, hb, hbEq⟩
        have : b = j := fig8Emb2_injective (m := m) (n := n) (by rw [hbEq]; simp [fig8Emb2, hj])
        exact this ▸ hb
    rw [C.mem_lobe2Arc_iff] at h1 h2
    exact hP2 j ⟨h1, h2⟩

lemma biUnion_block_univ (C : StrictJointCuts m n k) :
    (Finset.univ : Finset (Fin k)).biUnion C.block = Finset.univ := by
  ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  rcases e with _ | (⟨i, hi⟩ | ⟨j, hj⟩)
  · rcases (lobeArc_partition C.hk C.p C.hpMono).1 0 with ⟨t, ht⟩
    refine ⟨t, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, (C.mem_lobe1Arc_iff t 0).mpr ht, by simp [fig8Emb1]⟩)⟩
  · rcases (lobeArc_partition C.hk C.p C.hpMono).1 i with ⟨t, ht⟩
    refine ⟨t, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, (C.mem_lobe1Arc_iff t i).mpr ht, by simp [fig8Emb1, hi]⟩)⟩
  · rcases (lobeArc_partition C.hk C.q C.hqMono).1 j with ⟨t, ht⟩
    refine ⟨t, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, (C.mem_lobe2Arc_iff t j).mpr ht, by simp [fig8Emb2, hj]⟩)⟩

lemma block_biUnion_legs (C : StrictJointCuts m n k) (t : Fin k) :
    (C.block t).biUnion (figure8Inc m n) =
      ((C.lobe1Arc t).arcFactors.biUnion (cycleInc m)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((C.lobe2Arc t).arcFactors.biUnion (cycleInc n)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext l
  simp only [block, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e, ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, hl⟩
    · by_cases hi0 : i = 0
      · subst hi0; simp only [fig8Emb1, ↓reduceDIte, figure8Inc, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hl
        rcases hl with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · exact Or.inl ⟨a, ⟨0, hi, ha⟩, rfl⟩
        · exact Or.inr ⟨b, ⟨0, (C.zero_mem_lobe1Arc_iff_lobe2Arc t).mp hi, hb⟩, rfl⟩
      · simp only [fig8Emb1, hi0, ↓reduceDIte, figure8Inc, Finset.mem_map, Function.Embedding.coeFn_mk] at hl
        rcases hl with ⟨a, ha, rfl⟩
        exact Or.inl ⟨a, ⟨i, hi, ha⟩, rfl⟩
    · by_cases hj0 : j = 0
      · subst hj0; simp only [fig8Emb2, ↓reduceDIte, figure8Inc, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hl
        rcases hl with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · exact Or.inl ⟨a, ⟨0, (C.zero_mem_lobe1Arc_iff_lobe2Arc t).mpr hj, ha⟩, rfl⟩
        · exact Or.inr ⟨b, ⟨0, hj, hb⟩, rfl⟩
      · simp only [fig8Emb2, hj0, ↓reduceDIte, figure8Inc, Finset.mem_map, Function.Embedding.coeFn_mk] at hl
        rcases hl with ⟨b, hb, rfl⟩
        exact Or.inr ⟨b, ⟨j, hj, hb⟩, rfl⟩
  · rintro (⟨a, ⟨i, hi, ha⟩, rfl⟩ | ⟨b, ⟨j, hj, hb⟩, rfl⟩)
    · refine ⟨fig8Emb1 i, Or.inl ⟨i, hi, rfl⟩, ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; simp only [fig8Emb1, ↓reduceDIte, figure8Inc, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]; exact Or.inl ⟨a, ha, rfl⟩
      · simp only [fig8Emb1, hi0, ↓reduceDIte, figure8Inc, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨a, ha, rfl⟩
    · refine ⟨fig8Emb2 j, Or.inr ⟨j, hj, rfl⟩, ?_⟩
      by_cases hj0 : j = 0
      · subst hj0; simp only [fig8Emb2, ↓reduceDIte, figure8Inc, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]; exact Or.inr ⟨b, hb, rfl⟩
      · simp only [fig8Emb2, hj0, ↓reduceDIte, figure8Inc, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨b, hb, rfl⟩

/-- Boundary legs of a single macro block `C.block t` equal `C.cutLegs t ∪ C.cutLegs (t + 1)`. -/
lemma block_bdry_subset (C : StrictJointCuts m n k) (t : Fin k) :
    (cycleInc k t).biUnion C.cutLegs ⊆ (C.block t).biUnion (figure8Inc m n) := by
  intro l hl
  rw [C.block_biUnion_legs]
  rcases Finset.mem_biUnion.mp hl with ⟨s, hs, hls⟩
  have hsEq : s = t ∨ s = t + 1 := by simpa [cycleInc] using hs
  have hStart1 : (C.lobe1Arc t).start ∈ (C.lobe1Arc t).arcFactors.biUnion (cycleInc m) :=
    Finset.mem_biUnion.mpr ⟨(C.lobe1Arc t).start,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.lobe1Arc t).hlen_pos, by simp⟩,
      by simp [cycleInc]⟩
  have hEnd1 : (C.lobe1Arc t).arcEnd ∈ (C.lobe1Arc t).arcFactors.biUnion (cycleInc m) :=
    Finset.mem_biUnion.mpr ⟨(C.lobe1Arc t).start + finNat m ((C.lobe1Arc t).len - 1),
      Finset.mem_image.mpr ⟨(C.lobe1Arc t).len - 1, Finset.mem_range.mpr (by have := (C.lobe1Arc t).hlen_pos; omega), rfl⟩,
      by simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton]
         right; rw [OpenArc.arcEnd, add_assoc, ← finNat_one, ← finNat_add,
           Nat.sub_add_cancel (C.lobe1Arc t).hlen_pos]⟩
  have hStart2 : (C.lobe2Arc t).start ∈ (C.lobe2Arc t).arcFactors.biUnion (cycleInc n) :=
    Finset.mem_biUnion.mpr ⟨(C.lobe2Arc t).start,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.lobe2Arc t).hlen_pos, by simp⟩,
      by simp [cycleInc]⟩
  have hEnd2 : (C.lobe2Arc t).arcEnd ∈ (C.lobe2Arc t).arcFactors.biUnion (cycleInc n) :=
    Finset.mem_biUnion.mpr ⟨(C.lobe2Arc t).start + finNat n ((C.lobe2Arc t).len - 1),
      Finset.mem_image.mpr ⟨(C.lobe2Arc t).len - 1, Finset.mem_range.mpr (by have := (C.lobe2Arc t).hlen_pos; omega), rfl⟩,
      by simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton]
         right; rw [OpenArc.arcEnd, add_assoc, ← finNat_one, ← finNat_add,
           Nat.sub_add_cancel (C.lobe2Arc t).hlen_pos]⟩
  rcases hsEq with hEq | hEq
  · rw [hEq] at hls; simp only [cutLegs, Finset.mem_insert, Finset.mem_singleton] at hls
    rcases hls with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨C.p t, hStart1, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨C.q t, hStart2, rfl⟩)
  · rw [hEq] at hls; simp only [cutLegs, Finset.mem_insert, Finset.mem_singleton] at hls
    rcases hls with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨C.p (t + 1), C.lobe1Arc_end t ▸ hEnd1, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨C.q (t + 1), C.lobe2Arc_end t ▸ hEnd2, rfl⟩)

/-- Internal legs of macro block `C.block t`. -/
def blockInt (C : StrictJointCuts m n k) (t : Fin k) : Finset (Fig8Leg m n) :=
  (C.block t).biUnion (figure8Inc m n) \ (cycleInc k t).biUnion C.cutLegs

/-- Internal legs of block `t` are disjoint from ALL cut legs `C.cutLegs s` and from all legs of any other block `t' ≠ t`! -/
lemma blockInt_disjoint_cutLegs (C : StrictJointCuts m n k) (t s : Fin k) :
    Disjoint (C.blockInt t) (C.cutLegs s) := by
  rw [Finset.disjoint_left]
  intro l hInt hCut
  rcases Finset.mem_sdiff.mp hInt with ⟨hInB, hNotBdry⟩
  by_cases hst : s = t ∨ s = t + 1
  · exact hNotBdry (Finset.mem_biUnion.mpr ⟨s, by rcases hst with rfl | rfl <;> simp [cycleInc], hCut⟩)
  · rw [C.block_biUnion_legs] at hInB
    simp only [cutLegs, Finset.mem_insert, Finset.mem_singleton] at hCut
    rcases hCut with rfl | rfl
    · rcases Finset.mem_union.mp hInB with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨a, ha, haEq⟩
        have haP : a = C.p s := Sum.inl.inj haEq
        subst haP
        rcases Finset.mem_biUnion.mp ha with ⟨i, hi, hai⟩
        have hEq : C.p s = i ∨ C.p s = i + 1 := by simpa [cycleInc] using hai
        -- Either `i = p s` (in block `s ≠ t`) or `i + 1 = p s`, so `i` is the last element of block `s - 1` (≠ `t` since `s ≠ t + 1`)!
        rcases hEq with hEq1 | hEq2
        · have hsMem : C.p s ∈ (C.lobe1Arc s).arcFactors :=
            Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.lobe1Arc s).hlen_pos, by simp [lobe1Arc]⟩
          have htMem : C.p s ∈ (C.lobe1Arc t).arcFactors := hEq1 ▸ hi
          rw [C.mem_lobe1Arc_iff] at hsMem htMem
          exact (lobeArc_partition C.hk C.p C.hpMono).2 s t (fun h => hst (Or.inl h)) (C.p s) ⟨hsMem, htMem⟩
        · let s' : Fin k := s - 1
          have hs'1 : s' + 1 = s := sub_add_cancel s 1
          have hne : s' ≠ t := fun h => hst (Or.inr (by rw [← h, hs'1]))
          have hiInS' : i ∈ (C.lobe1Arc s').arcFactors := by
            have hEnd := C.lobe1Arc_end s'
            rw [hs'1] at hEnd
            have hiEq : i = (C.lobe1Arc s').start + finNat m ((C.lobe1Arc s').len - 1) := by
              apply add_right_cancel (b := (1 : Fin m))
              rw [← hEq2, ← hEnd, OpenArc.arcEnd, add_assoc, ← finNat_one, ← finNat_add,
                Nat.sub_add_cancel (C.lobe1Arc s').hlen_pos]
            rw [hiEq]
            exact Finset.mem_image.mpr ⟨(C.lobe1Arc s').len - 1,
              Finset.mem_range.mpr (by have := (C.lobe1Arc s').hlen_pos; omega), rfl⟩
          rw [C.mem_lobe1Arc_iff] at hiInS' hi
          exact (lobeArc_partition C.hk C.p C.hpMono).2 s' t hne i ⟨hiInS', hi⟩
      · rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩; cases hEq
    · rcases Finset.mem_union.mp hInB with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨_, _, hEq⟩; cases hEq
      · rcases Finset.mem_map.mp h2 with ⟨b, hb, hbEq⟩
        have hbQ : b = C.q s := Sum.inr.inj hbEq
        subst hbQ
        rcases Finset.mem_biUnion.mp hb with ⟨j, hj, hbj⟩
        have hEq : C.q s = j ∨ C.q s = j + 1 := by simpa [cycleInc] using hbj
        rcases hEq with hEq1 | hEq2
        · have hsMem : C.q s ∈ (C.lobe2Arc s).arcFactors :=
            Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.lobe2Arc s).hlen_pos, by simp [lobe2Arc]⟩
          have htMem : C.q s ∈ (C.lobe2Arc t).arcFactors := hEq1 ▸ hj
          rw [C.mem_lobe2Arc_iff] at hsMem htMem
          exact (lobeArc_partition C.hk C.q C.hqMono).2 s t (fun h => hst (Or.inl h)) (C.q s) ⟨hsMem, htMem⟩
        · let s' : Fin k := s - 1
          have hs'1 : s' + 1 = s := sub_add_cancel s 1
          have hne : s' ≠ t := fun h => hst (Or.inr (by rw [← h, hs'1]))
          have hjInS' : j ∈ (C.lobe2Arc s').arcFactors := by
            have hEnd := C.lobe2Arc_end s'
            rw [hs'1] at hEnd
            have hjEq : j = (C.lobe2Arc s').start + finNat n ((C.lobe2Arc s').len - 1) := by
              apply add_right_cancel (b := (1 : Fin n))
              rw [← hEq2, ← hEnd, OpenArc.arcEnd, add_assoc, ← finNat_one, ← finNat_add,
                Nat.sub_add_cancel (C.lobe2Arc s').hlen_pos]
            rw [hjEq]
            exact Finset.mem_image.mpr ⟨(C.lobe2Arc s').len - 1,
              Finset.mem_range.mpr (by have := (C.lobe2Arc s').hlen_pos; omega), rfl⟩
          rw [C.mem_lobe2Arc_iff] at hjInS' hj
          exact (lobeArc_partition C.hk C.q C.hqMono).2 s' t hne j ⟨hjInS', hj⟩

lemma blockInt_disjoint_other_block (C : StrictJointCuts m n k) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    Disjoint (C.blockInt t₁) ((C.block t₂).biUnion (figure8Inc m n)) := by
  rw [Finset.disjoint_left]
  intro l hInt hIn2
  rcases Finset.mem_sdiff.mp hInt with ⟨hIn1, hNotBdry1⟩
  rw [C.block_biUnion_legs] at hIn1 hIn2
  rcases Finset.mem_union.mp hIn1 with h1L | h1R
  · rcases Finset.mem_map.mp h1L with ⟨a, ha1, rfl⟩
    rcases Finset.mem_union.mp hIn2 with h2L | h2R
    · rcases Finset.mem_map.mp h2L with ⟨a', ha2, hEq⟩
      have haEq : a' = a := Sum.inl.inj hEq; rw [haEq] at ha2
      rcases Finset.mem_biUnion.mp ha1 with ⟨i₁, hi₁, hinc1⟩
      rcases Finset.mem_biUnion.mp ha2 with ⟨i₂, hi₂, hinc2⟩
      have hneI : i₁ ≠ i₂ := fun h => by
        rw [C.mem_lobe1Arc_iff] at hi₁ hi₂
        exact (lobeArc_partition C.hk C.p C.hpMono).2 t₁ t₂ hne i₁ ⟨hi₁, h ▸ hi₂⟩
      have h1 : a = i₁ ∨ a = i₁ + 1 := by simpa [cycleInc] using hinc1
      have h2 : a = i₂ ∨ a = i₂ + 1 := by simpa [cycleInc] using hinc2
      -- One of `(i₁, i₂)` is `(a, a - 1)` and the other is `(a - 1, a)`, so `a` MUST be a cut leg `C.p t₁` or `C.p (t₁ + 1)`!
      have haCut : a = C.p t₁ ∨ a = C.p (t₁ + 1) := by
        rcases h1 with h1Eq | h1Eq
        · rw [h1Eq] at h2 ⊢
          -- `i₁ = a` and `i₂ + 1 = i₁`, so `i₁ - 1 ∉ lobe1Arc t₁`, forcing `i₁ = p t₁`!
          have hi2 : i₂ + 1 = i₁ := by rcases h2 with h | h; exact absurd h hneI; exact h.symm
          rcases Finset.mem_image.mp hi₁ with ⟨r, hr, hrEq⟩
          cases r with
          | zero => left; simpa [lobe1Arc] using hrEq.symm
          | succ r' =>
            exfalso
            have hr'In : (C.lobe1Arc t₁).start + finNat m r' ∈ (C.lobe1Arc t₁).arcFactors :=
              Finset.mem_image.mpr ⟨r', Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), rfl⟩
            have hEqPrev : (C.lobe1Arc t₁).start + finNat m r' = i₂ := by
              apply add_right_cancel (b := (1 : Fin m))
              rw [hi2, ← hrEq, add_assoc, ← finNat_one, ← finNat_add]
            rw [hEqPrev, C.mem_lobe1Arc_iff] at hr'In
            rw [C.mem_lobe1Arc_iff] at hi₂
            exact (lobeArc_partition C.hk C.p C.hpMono).2 t₁ t₂ hne i₂ ⟨hr'In, hi₂⟩
        · subst h1Eq
          -- `i₁ + 1 = a` and `i₂ = a`, forcing `i₁` to be the last element of `lobe1Arc t₁`, so `i₁ + 1 = p (t₁ + 1)`!
          have hi2 : i₁ + 1 = i₂ := by rcases h2 with h | h; exact h; exact absurd (add_right_cancel h) hneI
          rcases Finset.mem_image.mp hi₁ with ⟨r, hr, hrEq⟩
          by_cases hlast : r + 1 < (C.lobe1Arc t₁).len
          · exfalso
            have hr'In : (C.lobe1Arc t₁).start + finNat m (r + 1) ∈ (C.lobe1Arc t₁).arcFactors :=
              Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr hlast, rfl⟩
            have hEqNext : (C.lobe1Arc t₁).start + finNat m (r + 1) = i₂ := by
              rw [← hi2, ← hrEq, add_assoc, ← finNat_one, ← finNat_add]
            rw [hEqNext, C.mem_lobe1Arc_iff] at hr'In
            rw [C.mem_lobe1Arc_iff] at hi₂
            exact (lobeArc_partition C.hk C.p C.hpMono).2 t₁ t₂ hne i₂ ⟨hr'In, hi₂⟩
          · right
            have hrLast : r + 1 = (C.lobe1Arc t₁).len := by have := Finset.mem_range.mp hr; omega
            rw [← C.lobe1Arc_end t₁, OpenArc.arcEnd, ← hrLast, finNat_add, finNat_one, ← add_assoc, hrEq]
      rcases haCut with rfl | rfl
      · exact hNotBdry1 (Finset.mem_biUnion.mpr ⟨t₁, by simp [cycleInc], by simp [cutLegs]⟩)
      · exact hNotBdry1 (Finset.mem_biUnion.mpr ⟨t₁ + 1, by simp [cycleInc], by simp [cutLegs]⟩)
    · rcases Finset.mem_map.mp h2R with ⟨_, _, hEq⟩; cases hEq
  · rcases Finset.mem_map.mp h1R with ⟨b, hb1, rfl⟩
    rcases Finset.mem_union.mp hIn2 with h2L | h2R
    · rcases Finset.mem_map.mp h2L with ⟨_, _, hEq⟩; cases hEq
    · rcases Finset.mem_map.mp h2R with ⟨b', hb2, hEq⟩
      have hbEq : b' = b := Sum.inr.inj hEq; rw [hbEq] at hb2
      rcases Finset.mem_biUnion.mp hb1 with ⟨j₁, hj₁, hinc1⟩
      rcases Finset.mem_biUnion.mp hb2 with ⟨j₂, hj₂, hinc2⟩
      have hneJ : j₁ ≠ j₂ := fun h => by
        rw [C.mem_lobe2Arc_iff] at hj₁ hj₂
        exact (lobeArc_partition C.hk C.q C.hqMono).2 t₁ t₂ hne j₁ ⟨hj₁, h ▸ hj₂⟩
      have h1 : b = j₁ ∨ b = j₁ + 1 := by simpa [cycleInc] using hinc1
      have h2 : b = j₂ ∨ b = j₂ + 1 := by simpa [cycleInc] using hinc2
      have hbCut : b = C.q t₁ ∨ b = C.q (t₁ + 1) := by
        rcases h1 with h1Eq | h1Eq
        · rw [h1Eq] at h2 ⊢
          have hj2 : j₂ + 1 = j₁ := by rcases h2 with h | h; exact absurd h hneJ; exact h.symm
          rcases Finset.mem_image.mp hj₁ with ⟨r, hr, hrEq⟩
          cases r with
          | zero => left; simpa [lobe2Arc] using hrEq.symm
          | succ r' =>
            exfalso
            have hr'In : (C.lobe2Arc t₁).start + finNat n r' ∈ (C.lobe2Arc t₁).arcFactors :=
              Finset.mem_image.mpr ⟨r', Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), rfl⟩
            have hEqPrev : (C.lobe2Arc t₁).start + finNat n r' = j₂ := by
              apply add_right_cancel (b := (1 : Fin n))
              rw [hj2, ← hrEq, add_assoc, ← finNat_one, ← finNat_add]
            rw [hEqPrev, C.mem_lobe2Arc_iff] at hr'In
            rw [C.mem_lobe2Arc_iff] at hj₂
            exact (lobeArc_partition C.hk C.q C.hqMono).2 t₁ t₂ hne j₂ ⟨hr'In, hj₂⟩
        · subst h1Eq
          have hj2 : j₁ + 1 = j₂ := by rcases h2 with h | h; exact h; exact absurd (add_right_cancel h) hneJ
          rcases Finset.mem_image.mp hj₁ with ⟨r, hr, hrEq⟩
          by_cases hlast : r + 1 < (C.lobe2Arc t₁).len
          · exfalso
            have hr'In : (C.lobe2Arc t₁).start + finNat n (r + 1) ∈ (C.lobe2Arc t₁).arcFactors :=
              Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr hlast, rfl⟩
            have hEqNext : (C.lobe2Arc t₁).start + finNat n (r + 1) = j₂ := by
              rw [← hj2, ← hrEq, add_assoc, ← finNat_one, ← finNat_add]
            rw [hEqNext, C.mem_lobe2Arc_iff] at hr'In
            rw [C.mem_lobe2Arc_iff] at hj₂
            exact (lobeArc_partition C.hk C.q C.hqMono).2 t₁ t₂ hne j₂ ⟨hr'In, hj₂⟩
          · right
            have hrLast : r + 1 = (C.lobe2Arc t₁).len := by have := Finset.mem_range.mp hr; omega
            rw [← C.lobe2Arc_end t₁, OpenArc.arcEnd, ← hrLast, finNat_add, finNat_one, ← add_assoc, hrEq]
      rcases hbCut with rfl | rfl
      · exact hNotBdry1 (Finset.mem_biUnion.mpr ⟨t₁, by simp [cycleInc], by simp [cutLegs]⟩)
      · exact hNotBdry1 (Finset.mem_biUnion.mpr ⟨t₁ + 1, by simp [cycleInc], by simp [cutLegs]⟩)

/-- Functorial pair-leg substitution of an abstract `C_k` expression `e : TNExpr (cycleInc k) S`
into a physical `C_m ∨ C_n` expression `TNExpr (figure8Inc m n) (S.biUnion C.cutLegs)`. -/
noncomputable def substExpr (C : StrictJointCuts m n k) :
    ∀ {S : Finset (Fin k)}, TNExpr (cycleInc k) S → TNExpr (figure8Inc m n) (S.biUnion C.cutLegs)
  | _, .factor t b => subExpr (figure8Inc m n) (C.block t) ((cycleInc k t).biUnion C.cutLegs) (C.block_bdry_subset t) b
  | _, .one => .cast (by simp) .one
  | _, .cast h e => .cast (by rw [h]) (C.substExpr e)
  | _, .mul e₁ e₂ => .cast (Finset.union_biUnion ..).symm (.mul (C.substExpr e₁) (C.substExpr e₂))
  | _, .sumOut W e => .cast (C.biUnion_cutLegs_sdiff _ _).symm (.sumOut (W.biUnion C.cutLegs) (C.substExpr e))
  | _, .genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂ =>
      .cast (Finset.union_biUnion ..).symm
        (.genInvContr
          (C.pairLegSubstitution_preserves_disjoint hRC)
          (C.pairLegSubstitution_preserves_disjoint hS₁C)
          (C.pairLegSubstitution_preserves_disjoint hRS₂)
          (C.pairLegSubstitution_preserves_disjoint h12)
          (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
          (.cast (Finset.union_biUnion ..) (C.substExpr body))
          (.cast (Finset.union_biUnion ..) (C.substExpr e₂)))

/-- **`arcPhysicalRegroup` (`16a.md` §4):**
For ANY subset `A : Finset (Fin k)` and ANY open cut set `O ⊆ A.biUnion (cycleInc k)`,
substituting the macro blocks into `subExpr (cycleInc k) A O hO b` equals the physical
`subExpr (figure8Inc m n) (A.biUnion C.block) (O.biUnion C.cutLegs) _ b` by pure Fubini! -/
theorem arcPhysicalRegroup (C : StrictJointCuts m n k)
    {Prem : Finset (Finset (Fig8Site m n) × Finset (Fig8Leg m n))}
    (A : Finset (Fin k)) (O : Finset (Fin k)) (hO : O ⊆ A.biUnion (cycleInc k)) (b : Bool)
    (hOphys : O.biUnion C.cutLegs ⊆ (A.biUnion C.block).biUnion (figure8Inc m n)) :
    GenInvTNEq (figure8Inc m n) Prem
      (C.substExpr (subExpr (cycleInc k) A O hO b))
      (subExpr (figure8Inc m n) (A.biUnion C.block) (O.biUnion C.cutLegs) hOphys b) := by
  -- First, by induction on any nodup list `l : List (Fin k)`, regroup `substExpr (listProdExpr (cycleInc k) b l)`
  -- into `sumOut (l.toFinset.biUnion C.blockInt) (finsetProdExpr (figure8Inc m n) (l.toFinset.biUnion C.block) b)`!
  have hList : ∀ (l : List (Fin k)), l.Nodup →
      GenInvTNEq (figure8Inc m n) Prem
        (C.substExpr (listProdExpr (cycleInc k) b l))
        (.cast (by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset]
          constructor
          · rintro ⟨⟨e, ⟨t, ht, het⟩, hxe⟩, hNotInt⟩
            by_contra hNotCut
            apply hNotInt
            exact ⟨t, ht, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, het, hxe⟩,
              fun hInT => hNotCut (by
                rcases Finset.mem_biUnion.mp hInT with ⟨s, hs, hxs⟩
                exact ⟨s, ⟨t, ht, hs⟩, hxs⟩)⟩⟩
          · rintro ⟨s, ⟨t, ht, hs⟩, hxs⟩
            refine ⟨?_, ?_⟩
            · have hsub := C.block_bdry_subset t (Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩)
              rcases Finset.mem_biUnion.mp hsub with ⟨e, het, hxe⟩
              exact ⟨e, ⟨t, ht, het⟩, hxe⟩
            · rintro ⟨t', _, hInt'⟩
              exact Finset.disjoint_left.mp (C.blockInt_disjoint_cutLegs t' s) hInt' hxs)
          (.sumOut (l.toFinset.biUnion C.blockInt)
            (finsetProdExpr (figure8Inc m n) (l.toFinset.biUnion C.block) b))) := by
    intro l; induction l with
    | nil =>
      intro _
      dsimp only [listProdExpr, substExpr]
      have hFP : GenInvTNEq (figure8Inc m n) Prem
          (finsetProdExpr (figure8Inc m n) (∅ : Finset (Fig8Site m n)) b)
          (.cast (by simp) .one) := by
        unfold finsetProdExpr
        have hPerm : (∅ : Finset (Fig8Site m n)).toList.Perm [] := by rw [Finset.toList_empty]
        have h1 := GenInvTNEq.listProdExpr_perm (inc := figure8Inc m n) (Prem := Prem) b hPerm
        dsimp only [listProdExpr] at h1
        exact ((GenInvTNEq.cast_congr _ h1).trans (.cast_congr _ (.cast_cast _ _ _))).trans (.cast_cast _ _ _)
      have hS := ((GenInvTNEq.sumOut_congr (∅ : Finset (Fig8Leg m n)) hFP).trans
        (.sumOut_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ (.sumOut_empty _)).trans (.cast_cast _ _ _))
      have hEmp : ([].toFinset.biUnion C.block : Finset (Fig8Site m n)) = ∅ := by simp
      have hWemp : ([].toFinset.biUnion C.blockInt : Finset (Fig8Leg m n)) = ∅ := by simp
      have hSubS : ∀ (S₁ S₂ : Finset (Fig8Site m n)) (hS1 : S₁ = S₂)
          (W₁ W₂ : Finset (Fig8Leg m n)) (hW1 : W₁ = W₂)
          (hEq : S₁.biUnion (figure8Inc m n) \ W₁ = S₂.biUnion (figure8Inc m n) \ W₂),
          GenInvTNEq (figure8Inc m n) Prem
            (.sumOut W₁ (finsetProdExpr (figure8Inc m n) S₁ b))
            (.cast hEq.symm (.sumOut W₂ (finsetProdExpr (figure8Inc m n) S₂ b))) := by
        intro _ _ hS1 _ _ hW1 _; subst hS1; subst hW1; exact (GenInvTNEq.cast_rfl _).symm
      exact (GenInvTNEq.cast_cast _ _ _).trans
        ((((GenInvTNEq.cast_congr _ (hSubS _ ∅ hEmp _ ∅ hWemp (by rw [hEmp, hWemp]))).trans
          (.cast_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ hS).trans (.cast_cast _ _ _))).symm)
    | cons a es ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      dsimp only [listProdExpr, substExpr]
      -- `C.substExpr (.factor a b) = subExpr (C.block a) ((cycleInc k a).biUnion C.cutLegs) _ b`
      -- Multiply it with `sumOut (es.toFinset.biUnion C.blockInt) (finsetProdExpr (es.toFinset.biUnion C.block) b)`!
      let Ba := C.block a
      let Bes := es.toFinset.biUnion C.block
      let Wa := C.blockInt a
      let Wes := es.toFinset.biUnion C.blockInt
      have hDisjWaBes : Disjoint (Bes.biUnion (figure8Inc m n)) Wa := by
        rw [Finset.disjoint_right]
        intro l hlWa hlBes
        rcases Finset.mem_biUnion.mp hlBes with ⟨e, heBes, hle⟩
        rcases Finset.mem_biUnion.mp heBes with ⟨t, ht, het⟩
        have hne : a ≠ t := fun h => hnd.1 (h ▸ List.mem_toFinset.mp ht)
        exact Finset.disjoint_left.mp (C.blockInt_disjoint_other_block hne) hlWa
          (Finset.mem_biUnion.mpr ⟨e, het, hle⟩)
      have hDisjBaWes : Disjoint (Ba.biUnion (figure8Inc m n)) Wes := by
        rw [Finset.disjoint_left]
        intro l hlBa hlWes
        rcases Finset.mem_biUnion.mp hlWes with ⟨t, ht, hlt⟩
        have hne : t ≠ a := fun h => hnd.1 (h ▸ List.mem_toFinset.mp ht)
        exact Finset.disjoint_left.mp (C.blockInt_disjoint_other_block hne) hlt hlBa
      have hDisjBaBes : Disjoint Ba Bes := by
        rw [Finset.disjoint_left]
        intro e heBa heBes
        rcases Finset.mem_biUnion.mp heBes with ⟨t, ht, het⟩
        have hne : a ≠ t := fun h => hnd.1 (h ▸ List.mem_toFinset.mp ht)
        exact Finset.disjoint_left.mp (C.block_disjoint hne) heBa het
      have hFPmerge : GenInvTNEq (figure8Inc m n) Prem
          (.mul (finsetProdExpr (figure8Inc m n) Ba b) (finsetProdExpr (figure8Inc m n) Bes b))
          (.cast (by
            have hU : (a :: es).toFinset.biUnion C.block = Ba ∪ Bes := by
              simp [Ba, Bes, Finset.biUnion_insert]
            rw [hU, Finset.union_biUnion])
            (finsetProdExpr (figure8Inc m n) ((a :: es).toFinset.biUnion C.block) b)) := by
        have hPerm : (Ba.toList ++ Bes.toList).Perm ((a :: es).toFinset.biUnion C.block).toList := by
          refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
          · rw [List.nodup_append]
            refine ⟨Finset.nodup_toList Ba, Finset.nodup_toList Bes, fun x hx y hy hEq => ?_⟩
            exact Finset.disjoint_left.mp hDisjBaBes (Finset.mem_toList.mp hx) (hEq ▸ Finset.mem_toList.mp hy)
          · simp [Ba, Bes, List.mem_append, Finset.mem_toList, Finset.mem_biUnion]
        unfold finsetProdExpr
        have p2 : GenInvTNEq (figure8Inc m n) Prem
            (.mul (listProdExpr (figure8Inc m n) b Ba.toList) (listProdExpr (figure8Inc m n) b Bes.toList))
            (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
              (listProdExpr (figure8Inc m n) b (Ba.toList ++ Bes.toList))) := by
          have m1 := (GenInvTNEq.mul_congr
            (listProdExprMixed_const (inc := figure8Inc m n) (Prem := Prem) b Ba.toList).symm
            (listProdExprMixed_const (inc := figure8Inc m n) (Prem := Prem) b Bes.toList).symm)
          have m2 := GenInvTNEq.cast_move_right _
            (listProdExprMixed_append (inc := figure8Inc m n) (Prem := Prem) (fun _ => b) Ba.toList Bes.toList).symm
          exact m1.trans (m2.trans (.cast_congr _ (listProdExprMixed_const b _)))
        have p3 := GenInvTNEq.listProdExpr_perm (inc := figure8Inc m n) (Prem := Prem) b hPerm
        exact ((((GenInvTNEq.mul_cast_left _ (listProdExpr (figure8Inc m n) b Ba.toList) _).trans
          (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
      -- Push both `sumOut Wa` and `sumOut Wes` to the outside!
      unfold subExpr
      have step1 := GenInvTNEq.mul_congr
        (.refl (.cast (Finset.sdiff_sdiff_eq_self (C.block_bdry_subset a))
          (.sumOut Wa (finsetProdExpr (figure8Inc m n) Ba b)))) ih'
      have step12 := step1.trans
        (((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _))
      have step3 := mul_sumOut_push_right (inc := figure8Inc m n) (Prem := Prem) Wa
        (Finset.disjoint_of_subset_left Finset.sdiff_subset hDisjWaBes)
        (finsetProdExpr (figure8Inc m n) Ba b)
        (.sumOut Wes (finsetProdExpr (figure8Inc m n) Bes b))
      have step4 := mul_sumOut_push_left (inc := figure8Inc m n) (Prem := Prem) Wes hDisjBaWes
        (finsetProdExpr (figure8Inc m n) Ba b) (finsetProdExpr (figure8Inc m n) Bes b)
      have step5 := (GenInvTNEq.sumOut_congr Wa (step4.trans (.cast_congr _ (.sumOut_congr Wes hFPmerge)))).trans
        ((GenInvTNEq.sumOut_congr Wa (.cast_congr _ (.sumOut_cast _ Wes _))).trans
          ((GenInvTNEq.sumOut_congr Wa (.cast_cast _ _ _)).trans (.sumOut_cast _ Wa _)))
      have step6 := GenInvTNEq.sumOut_sumOut (inc := figure8Inc m n) (Prem := Prem) Wes Wa
        (finsetProdExpr (figure8Inc m n) ((a :: es).toFinset.biUnion C.block) b)
      have hWmerge : Wes ∪ Wa = (a :: es).toFinset.biUnion C.blockInt := by
        rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm]
      have hAll := step12.trans ((GenInvTNEq.cast_congr _
        (step3.trans ((GenInvTNEq.cast_congr _ (step5.trans ((GenInvTNEq.cast_congr _ step6).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
      exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ hAll).trans (.cast_cast _ _ _))).trans
        (.cast_cast _ _ _))).trans (sumOut_cast_set hWmerge _ _ _)
  -- Now finish `subExpr (cycleInc k) A O hO b`!
  unfold subExpr finsetProdExpr
  dsimp only [substExpr]
  have hFP := hList A.toList (Finset.nodup_toList A)
  have hBdryA : (A.biUnion C.block).biUnion (figure8Inc m n) \ A.biUnion C.blockInt =
      (A.biUnion (cycleInc k)).biUnion C.cutLegs := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨e, ⟨t, ht, het⟩, hxe⟩, hNotInt⟩
      by_contra hNotCut
      apply hNotInt
      exact ⟨t, ht, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, het, hxe⟩,
        fun hInT => hNotCut (by
          rcases Finset.mem_biUnion.mp hInT with ⟨s, hs, hxs⟩
          exact ⟨s, ⟨t, ht, hs⟩, hxs⟩)⟩⟩
    · rintro ⟨s, ⟨t, ht, hs⟩, hxs⟩
      refine ⟨?_, ?_⟩
      · have hsub := C.block_bdry_subset t (Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩)
        rcases Finset.mem_biUnion.mp hsub with ⟨e, het, hxe⟩
        exact ⟨e, ⟨t, ht, het⟩, hxe⟩
      · rintro ⟨t', _, hInt'⟩
        exact Finset.disjoint_left.mp (C.blockInt_disjoint_cutLegs t' s) hInt' hxs
  have hS1 : GenInvTNEq (figure8Inc m n) Prem
      (C.substExpr (.cast (by rw [Finset.toList_toFinset]) (listProdExpr (cycleInc k) b A.toList)))
      (.cast hBdryA
        (.sumOut (A.biUnion C.blockInt) (finsetProdExpr (figure8Inc m n) (A.biUnion C.block) b))) := by
    dsimp only [substExpr]
    have hToFin : A.toList.toFinset = A := Finset.toList_toFinset A
    have hEqS : ∀ (S₁ S₂ : Finset (Fin k)) (hS : S₁ = S₂),
        GenInvTNEq (figure8Inc m n) Prem
          (.sumOut (S₁.biUnion C.blockInt) (finsetProdExpr (figure8Inc m n) (S₁.biUnion C.block) b))
          (.cast (by rw [hS])
            (.sumOut (S₂.biUnion C.blockInt) (finsetProdExpr (figure8Inc m n) (S₂.biUnion C.block) b))) := by
      intro _ _ hS; subst hS; exact (GenInvTNEq.cast_rfl _).symm
    exact ((GenInvTNEq.cast_congr _ (hFP.trans ((GenInvTNEq.cast_congr _ (hEqS _ A hToFin)).trans
      (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
  have hS2 := (GenInvTNEq.sumOut_congr ((A.biUnion (cycleInc k) \ O).biUnion C.cutLegs) hS1).trans
    (.sumOut_cast _ _ _)
  have hS3 := GenInvTNEq.sumOut_sumOut (inc := figure8Inc m n) (Prem := Prem)
    (A.biUnion C.blockInt) ((A.biUnion (cycleInc k) \ O).biUnion C.cutLegs)
    (finsetProdExpr (figure8Inc m n) (A.biUnion C.block) b)
  have hWtotal : A.biUnion C.blockInt ∪ (A.biUnion (cycleInc k) \ O).biUnion C.cutLegs =
      (A.biUnion C.block).biUnion (figure8Inc m n) \ O.biUnion C.cutLegs := by
    ext l
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (⟨t, ht, hInt⟩ | ⟨s, ⟨⟨t, ht, hst⟩, hsNotO⟩, hls⟩)
      · rcases Finset.mem_sdiff.mp hInt with ⟨hlB, _⟩
        rcases Finset.mem_biUnion.mp hlB with ⟨e, het, hle⟩
        refine ⟨⟨e, ⟨t, ht, het⟩, hle⟩, ?_⟩
        rintro ⟨s, _, hls⟩
        exact Finset.disjoint_left.mp (C.blockInt_disjoint_cutLegs t s) hInt hls
      · have hsub := C.block_bdry_subset t (Finset.mem_biUnion.mpr ⟨s, hst, hls⟩)
        rcases Finset.mem_biUnion.mp hsub with ⟨e, het, hle⟩
        refine ⟨⟨e, ⟨t, ht, het⟩, hle⟩, ?_⟩
        rintro ⟨s', hs'O, hls'⟩
        have hne : s ≠ s' := fun h => hsNotO (h ▸ hs'O)
        exact Finset.disjoint_left.mp (C.cutLegs_disjoint hne) hls hls'
    · rintro ⟨⟨e, ⟨t, ht, hte⟩, hle⟩, hNotO⟩
      by_cases hCutT : l ∈ (cycleInc k t).biUnion C.cutLegs
      · right
        rcases Finset.mem_biUnion.mp hCutT with ⟨s, hst, hls⟩
        exact ⟨s, ⟨⟨t, ht, hst⟩, fun hsO => hNotO ⟨s, hsO, hls⟩⟩, hls⟩
      · left
        exact ⟨t, ht, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, hte, hle⟩, hCutT⟩⟩
  exact (((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ (hS2.trans
    ((GenInvTNEq.cast_congr _ hS3).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))).trans
    (.cast_cast _ _ _))).trans (sumOut_cast_set hWtotal _ (Finset.sdiff_sdiff_eq_self hOphys) _)

end StrictJointCuts

/-- Physical derivability of a projected open arc `a : OpenArc k` under strict joint cuts `C`. -/
def PhysicalArcDerivable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (Prem : Finset (Finset (Fig8Site m n) × Finset (Fig8Leg m n)))
    (C : StrictJointCuts m n k) (a : OpenArc k) : Prop :=
  ∃ hO : a.arcBoundary.biUnion C.cutLegs ⊆ (a.arcFactors.biUnion C.block).biUnion (figure8Inc m n),
    GenInvTNEq (figure8Inc m n) Prem
      (subExpr (figure8Inc m n) (a.arcFactors.biUnion C.block) (a.arcBoundary.biUnion C.cutLegs) hO false)
      (subExpr (figure8Inc m n) (a.arcFactors.biUnion C.block) (a.arcBoundary.biUnion C.cutLegs) hO true)

/-- **HEADLINE THEOREM B1 (`wedge_jointCuts_genInvTNEq`, `16a.md` §4):**
For ANY `m, n`, ANY `k ≥ 3` strictly increasing joint cuts `C : StrictJointCuts m n k` on `C_m ∨ C_n`,
and ANY projected open-arc family `arcs` with a unit-winding component whose physical arcs are
derivable from `Prem`, the full contraction `fullExpr false = fullExpr true` compiles into pure
fixed-leg `GenInvTNEq`! -/
theorem wedge_jointCuts_genInvTNEq {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (Prem : Finset (Finset (Fig8Site m n) × Finset (Fig8Leg m n)))
    (C : StrictJointCuts m n k) (arcs : Finset (OpenArc k))
    (hArc : ∀ a ∈ arcs, PhysicalArcDerivable Prem C a)
    (hW : HasUnitWindingComp arcs) :
    GenInvTNEq (figure8Inc m n) Prem
      (fullExpr (figure8Inc m n) false) (fullExpr (figure8Inc m n) true) := by
  have hCyc : GenInvTNEq (cycleInc k) (openArcPremSet arcs)
      (fullExpr (cycleInc k) false) (fullExpr (cycleInc k) true) :=
    cycle_openArc_genInvTNEq_of_unitWinding C.hk arcs hW
  have hSubst : ∀ {S : Finset (Fin k)} {e₁ e₂ : TNExpr (cycleInc k) S},
      GenInvTNEq (cycleInc k) (openArcPremSet arcs) e₁ e₂ →
      GenInvTNEq (figure8Inc m n) Prem (C.substExpr e₁) (C.substExpr e₂) := by
    intro S e₁ e₂ h
    induction h with
    | refl _ => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cast_congr _ _ ih => exact .cast_congr _ ih
    | cast_rfl _ => exact .cast_rfl _
    | cast_cast _ _ _ => exact .cast_cast _ _ _
    | mul_congr _ _ ih₁ ih₂ => exact .cast_congr _ (.mul_congr ih₁ ih₂)
    | sumOut_congr _ _ ih => exact .cast_congr _ (.sumOut_congr _ ih)
    | genInv_congr _ _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
        exact .cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ ih₁) (.cast_congr _ ih₂) (.cast_congr _ ih₃))
    | mul_comm _ _ =>
        dsimp only [StrictJointCuts.substExpr]
        exact ((GenInvTNEq.cast_congr _ (.mul_comm _ _)).trans (.cast_cast _ _ _)).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | mul_assoc a b c =>
        dsimp only [StrictJointCuts.substExpr]
        exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_left _ _ _).trans
          (.cast_congr _ (.mul_assoc (C.substExpr a) (C.substExpr b) (C.substExpr c))))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (((GenInvTNEq.cast_congr _ ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans
            (.cast_cast _ _ _))).trans (.cast_cast _ _ _)).symm)
    | mul_one _ =>
        dsimp only [StrictJointCuts.substExpr]
        exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans
          (.cast_congr _ (.mul_one _)))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
    | @sumOut_empty S₀ e =>
        dsimp only [StrictJointCuts.substExpr]
        exact (sumOut_cast_set (by simp : (∅ : Finset (Fin k)).biUnion C.cutLegs = ∅)
          (C.biUnion_cutLegs_sdiff S₀ ∅).symm
          (by rw [Finset.sdiff_empty, Finset.sdiff_empty])
          (C.substExpr e)).trans ((GenInvTNEq.cast_congr _ (.sumOut_empty _)).trans (.cast_cast _ _ _))
    | @sumOut_sumOut S₀ W₁ W₂ e =>
        dsimp only [StrictJointCuts.substExpr]
        exact ((((GenInvTNEq.cast_congr _ (.sumOut_cast (C.biUnion_cutLegs_sdiff S₀ W₁).symm _ _)).trans
          (.cast_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _))).trans
          (sumOut_cast_set (Finset.union_biUnion (s₁ := W₁) (s₂ := W₂) (t := C.cutLegs)).symm _ _ (C.substExpr e))).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | @sumOut_mul_pull_left S₁ S₂ W hdisj a b =>
        dsimp only [StrictJointCuts.substExpr]
        have h2 := GenInvTNEq.sumOut_mul_pull_left (inc := figure8Inc m n) (Prem := Prem)
          (W.biUnion C.cutLegs) (C.pairLegSubstitution_preserves_disjoint hdisj) (C.substExpr a) (C.substExpr b)
        have hOutEq : (S₁ ∪ S₂ \ W).biUnion C.cutLegs = ((S₁ ∪ S₂) \ W).biUnion C.cutLegs := by
          rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj]
        have h3 : GenInvTNEq (figure8Inc m n) Prem
            (.cast hOutEq (.cast (Finset.union_biUnion (s₁ := S₁) (s₂ := S₂ \ W) (t := C.cutLegs)).symm
              (.mul (C.substExpr a) (.cast (C.biUnion_cutLegs_sdiff S₂ W).symm (.sumOut (W.biUnion C.cutLegs) (C.substExpr b))))))
            (.cast (by rw [← hOutEq, Finset.union_biUnion, C.biUnion_cutLegs_sdiff])
              (.mul (C.substExpr a) (.sumOut (W.biUnion C.cutLegs) (C.substExpr b)))) :=
          ((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)
        exact (((GenInvTNEq.cast_congr _ (.sumOut_cast (Finset.union_biUnion (s₁ := S₁) (s₂ := S₂) (t := C.cutLegs)).symm _ _)).trans
          (.cast_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ h2).trans (.cast_cast _ _ _))).trans h3.symm
    | sumOut_cast _ _ _ =>
        dsimp only [StrictJointCuts.substExpr]
        exact ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _)).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | mul_cast_left _ _ _ =>
        dsimp only [StrictJointCuts.substExpr]
        exact ((GenInvTNEq.cast_congr _ (.mul_cast_left _ _ _)).trans (.cast_cast _ _ _)).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | mul_cast_right _ _ _ =>
        dsimp only [StrictJointCuts.substExpr]
        exact ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans (.cast_cast _ _ _)).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | @premiseSwap A O hP hO =>
        rcases Finset.mem_image.mp hP with ⟨a, ha, hEq⟩
        injection hEq with hA hOeq; subst hA; subst hOeq
        rcases hArc a ha with ⟨hOphys, hDer⟩
        exact (C.arcPhysicalRegroup a.arcFactors a.arcBoundary hO false hOphys).trans
          (hDer.trans (C.arcPhysicalRegroup a.arcFactors a.arcBoundary hO true hOphys).symm)
    | genInv_self hRC body =>
        dsimp only [StrictJointCuts.substExpr]
        have hS1 := GenInvTNEq.genInv_self (inc := figure8Inc m n) (Prem := Prem)
          (C.pairLegSubstitution_preserves_disjoint hRC) (.cast (Finset.union_biUnion ..) (C.substExpr body))
        exact (GenInvTNEq.cast_congr _ hS1).trans (.cast_inv _ _)
    | @genInv_mul_left U S₁ S₂ R C_ hRC hS₁C hRS₂ h12 hUC hUS₂ u e₁ body e₂ =>
        dsimp only [StrictJointCuts.substExpr]
        have hM1 := GenInvTNEq.mul_cast_right (inc := figure8Inc m n) (Prem := Prem)
          (Finset.union_biUnion (t := C.cutLegs)).symm (C.substExpr u)
          (.genInvContr
            (C.pairLegSubstitution_preserves_disjoint hRC)
            (C.pairLegSubstitution_preserves_disjoint hS₁C)
            (C.pairLegSubstitution_preserves_disjoint hRS₂)
            (C.pairLegSubstitution_preserves_disjoint h12)
            (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
            (.cast (Finset.union_biUnion ..) (C.substExpr body))
            (.cast (Finset.union_biUnion ..) (C.substExpr e₂)))
        have hML := GenInvTNEq.genInv_mul_left (inc := figure8Inc m n) (Prem := Prem)
          (C.pairLegSubstitution_preserves_disjoint hRC)
          (C.pairLegSubstitution_preserves_disjoint hS₁C)
          (C.pairLegSubstitution_preserves_disjoint hRS₂)
          (C.pairLegSubstitution_preserves_disjoint h12)
          (C.pairLegSubstitution_preserves_disjoint hUC)
          (C.pairLegSubstitution_preserves_disjoint hUS₂)
          (C.substExpr u) (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
          (.cast (Finset.union_biUnion ..) (C.substExpr body)) (.cast (Finset.union_biUnion ..) (C.substExpr e₂))
        have hC1 := genInvContr_cast_S1 (inc := figure8Inc m n) (Prem := Prem)
          (S₁ := U.biUnion C.cutLegs ∪ S₁.biUnion C.cutLegs)
          (S₁' := (U ∪ S₁).biUnion C.cutLegs)
          (S₂ := S₂.biUnion C.cutLegs)
          (R := R.biUnion C.cutLegs)
          (C := C_.biUnion C.cutLegs)
          (T := (U ∪ (S₁ ∪ S₂)).biUnion C.cutLegs)
          (Finset.union_biUnion (s₁ := U) (s₂ := S₁) (t := C.cutLegs)).symm
          (C.pairLegSubstitution_preserves_disjoint hRC)
          (Finset.disjoint_union_left.mpr ⟨C.pairLegSubstitution_preserves_disjoint hUC, C.pairLegSubstitution_preserves_disjoint hS₁C⟩)
          (C.pairLegSubstitution_preserves_disjoint hRS₂)
          (Finset.disjoint_union_left.mpr ⟨C.pairLegSubstitution_preserves_disjoint hUS₂, C.pairLegSubstitution_preserves_disjoint h12⟩)
          (C.pairLegSubstitution_preserves_disjoint (Finset.disjoint_union_left.mpr ⟨hUC, hS₁C⟩))
          (C.pairLegSubstitution_preserves_disjoint (Finset.disjoint_union_left.mpr ⟨hUS₂, h12⟩))
          (by rw [Finset.union_assoc, ← Finset.union_biUnion, ← Finset.union_biUnion])
          (by rw [← Finset.union_biUnion, Finset.union_assoc])
          (.cast (Finset.union_assoc _ _ _).symm (.mul (C.substExpr u) (.cast (Finset.union_biUnion ..) (C.substExpr e₁))))
          (.cast (Finset.union_biUnion ..) (C.substExpr body))
          (.cast (Finset.union_biUnion ..) (C.substExpr e₂))
        have hArg : GenInvTNEq (figure8Inc m n) Prem
            (S := (U ∪ S₁).biUnion C.cutLegs ∪ C_.biUnion C.cutLegs)
            (.cast (by rw [Finset.union_biUnion]) (.cast (Finset.union_assoc _ _ _).symm (.mul (C.substExpr u) (.cast (Finset.union_biUnion ..) (C.substExpr e₁)))))
            (.cast (Finset.union_biUnion ..) (.cast (by rw [Finset.union_assoc]) (.cast (Finset.union_biUnion ..).symm (.mul (C.substExpr u) (C.substExpr e₁))))) :=
          (((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)).trans
            (((GenInvTNEq.cast_cast _ _ _).trans (.cast_cast _ _ _)).symm)
        exact (((GenInvTNEq.cast_congr (Finset.union_biUnion ..).symm (hM1.trans (.cast_congr _ hML))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (hC1.trans (.cast_congr _ (.genInv_congr _ _ _ _ hArg (.refl _) (.refl _))))).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | @genInv_mul_right S₁ S₂ V R C_ hRC hS₁C hRS₂ h12 hRV hS₁V e₁ body e₂ v =>
        dsimp only [StrictJointCuts.substExpr]
        have hM1 := GenInvTNEq.mul_cast_left (inc := figure8Inc m n) (Prem := Prem)
          (Finset.union_biUnion (t := C.cutLegs)).symm
          (.genInvContr
            (C.pairLegSubstitution_preserves_disjoint hRC)
            (C.pairLegSubstitution_preserves_disjoint hS₁C)
            (C.pairLegSubstitution_preserves_disjoint hRS₂)
            (C.pairLegSubstitution_preserves_disjoint h12)
            (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
            (.cast (Finset.union_biUnion ..) (C.substExpr body))
            (.cast (Finset.union_biUnion ..) (C.substExpr e₂)))
          (C.substExpr v)
        have hMR := GenInvTNEq.genInv_mul_right (inc := figure8Inc m n) (Prem := Prem)
          (C.pairLegSubstitution_preserves_disjoint hRC)
          (C.pairLegSubstitution_preserves_disjoint hS₁C)
          (C.pairLegSubstitution_preserves_disjoint hRS₂)
          (C.pairLegSubstitution_preserves_disjoint h12)
          (C.pairLegSubstitution_preserves_disjoint hRV)
          (C.pairLegSubstitution_preserves_disjoint hS₁V)
          (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
          (.cast (Finset.union_biUnion ..) (C.substExpr body))
          (.cast (Finset.union_biUnion ..) (C.substExpr e₂)) (C.substExpr v)
        have hC2 := genInvContr_cast_S2 (inc := figure8Inc m n) (Prem := Prem)
          (S₁ := S₁.biUnion C.cutLegs)
          (S₂ := S₂.biUnion C.cutLegs ∪ V.biUnion C.cutLegs)
          (S₂' := (S₂ ∪ V).biUnion C.cutLegs)
          (R := R.biUnion C.cutLegs)
          (C := C_.biUnion C.cutLegs)
          (T := ((S₁ ∪ S₂) ∪ V).biUnion C.cutLegs)
          (Finset.union_biUnion (s₁ := S₂) (s₂ := V) (t := C.cutLegs)).symm
          (C.pairLegSubstitution_preserves_disjoint hRC)
          (C.pairLegSubstitution_preserves_disjoint hS₁C)
          (Finset.disjoint_union_right.mpr ⟨C.pairLegSubstitution_preserves_disjoint hRS₂, C.pairLegSubstitution_preserves_disjoint hRV⟩)
          (Finset.disjoint_union_right.mpr ⟨C.pairLegSubstitution_preserves_disjoint h12, C.pairLegSubstitution_preserves_disjoint hS₁V⟩)
          (C.pairLegSubstitution_preserves_disjoint (Finset.disjoint_union_right.mpr ⟨hRS₂, hRV⟩))
          (C.pairLegSubstitution_preserves_disjoint (Finset.disjoint_union_right.mpr ⟨h12, hS₁V⟩))
          (by rw [← Finset.union_assoc, ← Finset.union_biUnion, ← Finset.union_biUnion])
          (by rw [← Finset.union_biUnion, Finset.union_assoc])
          (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
          (.cast (Finset.union_biUnion ..) (C.substExpr body))
          (.cast (Finset.union_assoc _ _ _) (.mul (.cast (Finset.union_biUnion ..) (C.substExpr e₂)) (C.substExpr v)))
        have hArg : GenInvTNEq (figure8Inc m n) Prem
            (S := R.biUnion C.cutLegs ∪ (S₂ ∪ V).biUnion C.cutLegs)
            (.cast (by rw [Finset.union_biUnion]) (.cast (Finset.union_assoc _ _ _) (.mul (.cast (Finset.union_biUnion ..) (C.substExpr e₂)) (C.substExpr v))))
            (.cast (Finset.union_biUnion ..) (.cast (by rw [Finset.union_assoc]) (.cast (Finset.union_biUnion ..).symm (.mul (C.substExpr e₂) (C.substExpr v))))) :=
          (((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.mul_cast_left _ _ _))).trans (.cast_cast _ _ _)).trans
            (((GenInvTNEq.cast_cast _ _ _).trans (.cast_cast _ _ _)).symm)
        exact (((GenInvTNEq.cast_congr (Finset.union_biUnion ..).symm (hM1.trans (.cast_congr _ hMR))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
          (hC2.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) hArg)))).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | @genInv_sumOut_left S₁ S₂ R C_ hRC hS₁C hRS₂ h12 W hWC hWS₂ e₁ body e₂ =>
        dsimp only [StrictJointCuts.substExpr]
        have hSL := GenInvTNEq.genInv_sumOut_left (inc := figure8Inc m n) (Prem := Prem)
          (C.pairLegSubstitution_preserves_disjoint hRC)
          (C.pairLegSubstitution_preserves_disjoint hS₁C)
          (C.pairLegSubstitution_preserves_disjoint hRS₂)
          (C.pairLegSubstitution_preserves_disjoint h12)
          (W.biUnion C.cutLegs)
          (C.pairLegSubstitution_preserves_disjoint hWC)
          (C.pairLegSubstitution_preserves_disjoint hWS₂)
          (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
          (.cast (Finset.union_biUnion ..) (C.substExpr body))
          (.cast (Finset.union_biUnion ..) (C.substExpr e₂))
        have hC1 := genInvContr_cast_S1 (inc := figure8Inc m n) (Prem := Prem)
          (S₁ := S₁.biUnion C.cutLegs \ W.biUnion C.cutLegs)
          (S₁' := (S₁ \ W).biUnion C.cutLegs)
          (S₂ := S₂.biUnion C.cutLegs)
          (R := R.biUnion C.cutLegs)
          (C := C_.biUnion C.cutLegs)
          (T := ((S₁ ∪ S₂) \ W).biUnion C.cutLegs)
          (C.biUnion_cutLegs_sdiff S₁ W).symm
          (C.pairLegSubstitution_preserves_disjoint hRC)
          ((C.pairLegSubstitution_preserves_disjoint hS₁C).mono_left Finset.sdiff_subset)
          (C.pairLegSubstitution_preserves_disjoint hRS₂)
          ((C.pairLegSubstitution_preserves_disjoint h12).mono_left Finset.sdiff_subset)
          (C.pairLegSubstitution_preserves_disjoint (hS₁C.mono_left Finset.sdiff_subset))
          (C.pairLegSubstitution_preserves_disjoint (h12.mono_left Finset.sdiff_subset))
          (by rw [← C.biUnion_cutLegs_sdiff, ← Finset.union_biUnion, Finset.union_sdiff_distrib,
              Finset.sdiff_eq_self_of_disjoint hWS₂.symm])
          (by rw [← Finset.union_biUnion, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hWS₂.symm])
          (.cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (C.pairLegSubstitution_preserves_disjoint hWC).symm])
            (.sumOut (W.biUnion C.cutLegs) (.cast (Finset.union_biUnion ..) (C.substExpr e₁))))
          (.cast (Finset.union_biUnion ..) (C.substExpr body))
          (.cast (Finset.union_biUnion ..) (C.substExpr e₂))
        have hArg : GenInvTNEq (figure8Inc m n) Prem
            (S := (S₁ \ W).biUnion C.cutLegs ∪ C_.biUnion C.cutLegs)
            (.cast (by rw [C.biUnion_cutLegs_sdiff])
              (.cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (C.pairLegSubstitution_preserves_disjoint hWC).symm])
                (.sumOut (W.biUnion C.cutLegs) (.cast (Finset.union_biUnion ..) (C.substExpr e₁)))))
            (.cast (Finset.union_biUnion ..)
              (.cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hWC.symm])
                (.cast (C.biUnion_cutLegs_sdiff _ _).symm (.sumOut (W.biUnion C.cutLegs) (C.substExpr e₁))))) :=
          (((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans
            (((GenInvTNEq.cast_cast _ _ _).trans (.cast_cast _ _ _)).symm)
        exact ((((GenInvTNEq.cast_congr (C.biUnion_cutLegs_sdiff _ _).symm (.sumOut_cast (Finset.union_biUnion ..).symm _ _)).trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ hSL).trans (.cast_cast _ _ _))).trans
          (hC1.trans (.cast_congr _ (.genInv_congr _ _ _ _ hArg (.refl _) (.refl _))))).trans
          (GenInvTNEq.cast_cast _ _ _).symm
    | @genInv_sumOut_right S₁ S₂ R C_ hRC hS₁C hRS₂ h12 W hWR hWS₁ e₁ body e₂ =>
        dsimp only [StrictJointCuts.substExpr]
        have hSR := GenInvTNEq.genInv_sumOut_right (inc := figure8Inc m n) (Prem := Prem)
          (C.pairLegSubstitution_preserves_disjoint hRC)
          (C.pairLegSubstitution_preserves_disjoint hS₁C)
          (C.pairLegSubstitution_preserves_disjoint hRS₂)
          (C.pairLegSubstitution_preserves_disjoint h12)
          (W.biUnion C.cutLegs)
          (C.pairLegSubstitution_preserves_disjoint hWR)
          (C.pairLegSubstitution_preserves_disjoint hWS₁)
          (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
          (.cast (Finset.union_biUnion ..) (C.substExpr body))
          (.cast (Finset.union_biUnion ..) (C.substExpr e₂))
        have hC2 := genInvContr_cast_S2 (inc := figure8Inc m n) (Prem := Prem)
          (S₁ := S₁.biUnion C.cutLegs)
          (S₂ := S₂.biUnion C.cutLegs \ W.biUnion C.cutLegs)
          (S₂' := (S₂ \ W).biUnion C.cutLegs)
          (R := R.biUnion C.cutLegs)
          (C := C_.biUnion C.cutLegs)
          (T := ((S₁ ∪ S₂) \ W).biUnion C.cutLegs)
          (C.biUnion_cutLegs_sdiff S₂ W).symm
          (C.pairLegSubstitution_preserves_disjoint hRC)
          (C.pairLegSubstitution_preserves_disjoint hS₁C)
          ((C.pairLegSubstitution_preserves_disjoint hRS₂).mono_right Finset.sdiff_subset)
          ((C.pairLegSubstitution_preserves_disjoint h12).mono_right Finset.sdiff_subset)
          (C.pairLegSubstitution_preserves_disjoint (hRS₂.mono_right Finset.sdiff_subset))
          (C.pairLegSubstitution_preserves_disjoint (h12.mono_right Finset.sdiff_subset))
          (by rw [← C.biUnion_cutLegs_sdiff, ← Finset.union_biUnion, Finset.union_sdiff_distrib,
              Finset.sdiff_eq_self_of_disjoint hWS₁.symm])
          (by rw [← Finset.union_biUnion, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hWS₁.symm])
          (.cast (Finset.union_biUnion ..) (C.substExpr e₁))
          (.cast (Finset.union_biUnion ..) (C.substExpr body))
          (.cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (C.pairLegSubstitution_preserves_disjoint hWR).symm])
            (.sumOut (W.biUnion C.cutLegs) (.cast (Finset.union_biUnion ..) (C.substExpr e₂))))
        have hArg : GenInvTNEq (figure8Inc m n) Prem
            (S := R.biUnion C.cutLegs ∪ (S₂ \ W).biUnion C.cutLegs)
            (.cast (by rw [C.biUnion_cutLegs_sdiff])
              (.cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (C.pairLegSubstitution_preserves_disjoint hWR).symm])
                (.sumOut (W.biUnion C.cutLegs) (.cast (Finset.union_biUnion ..) (C.substExpr e₂)))))
            (.cast (Finset.union_biUnion ..)
              (.cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hWR.symm])
                (.cast (C.biUnion_cutLegs_sdiff _ _).symm (.sumOut (W.biUnion C.cutLegs) (C.substExpr e₂))))) :=
          (((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans
            (((GenInvTNEq.cast_cast _ _ _).trans (.cast_cast _ _ _)).symm)
        exact ((((GenInvTNEq.cast_congr (C.biUnion_cutLegs_sdiff _ _).symm (.sumOut_cast (Finset.union_biUnion ..).symm _ _)).trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ hSR).trans (.cast_cast _ _ _))).trans
          (hC2.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) hArg)))).trans
          (GenInvTNEq.cast_cast _ _ _).symm
  -- Connect `C.substExpr (fullExpr (cycleInc k) b)` to `fullExpr (figure8Inc m n) b` via `arcPhysicalRegroup`!
  have hFullEq : ∀ b : Bool,
      GenInvTNEq (figure8Inc m n) Prem
        (.cast (by simp) (C.substExpr (fullExpr (cycleInc k) b)))
        (fullExpr (figure8Inc m n) b) := by
    intro b
    have hReg := C.arcPhysicalRegroup (Prem := Prem) Finset.univ ∅ (Finset.empty_subset _) b (by simp)
    have hAux : ∀ (A₁ A₂ : Finset (Fig8Site m n)) (hA : A₁ = A₂)
        (O₁ O₂ : Finset (Fig8Leg m n)) (hO : O₁ = O₂)
        (h1 : O₁ ⊆ A₁.biUnion (figure8Inc m n)) (h2 : O₂ ⊆ A₂.biUnion (figure8Inc m n)),
        GenInvTNEq (figure8Inc m n) Prem
          (.cast hO (subExpr (figure8Inc m n) A₁ O₁ h1 b))
          (subExpr (figure8Inc m n) A₂ O₂ h2 b) := by
      intro _ _ hA _ _ hO _ _; subst hA; subst hO; exact .cast_rfl _
    exact (GenInvTNEq.cast_congr _ hReg).trans
      (hAux _ Finset.univ C.biUnion_block_univ _ ∅ (by simp) _ _)
  exact (hFullEq false).symm.trans ((GenInvTNEq.cast_congr _ (hSubst hCyc)).trans (hFullEq true))

/-! ### B2. Concrete 5-Premise Singular Non-Switch `C₄ ∨ C₅` Witness (`16a.md` §5 & `16a_grid_verify.py`) -/

/-- The 5 exact-boundary premise scopes `{hxa, hzcd, hxazcd, xyz, abcd}` on `figure8Inc 4 5`. -/
def c4c5PremScopes : Finset (Finset (Fig8Site 4 5)) :=
  { {none, fig8Emb1 1, fig8Emb2 1},
    {none, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4},
    {none, fig8Emb1 1, fig8Emb2 1, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4},
    {fig8Emb1 1, fig8Emb1 2, fig8Emb1 3},
    {fig8Emb2 1, fig8Emb2 2, fig8Emb2 3, fig8Emb2 4} }

def c4c5Prem : Finset (Finset (Fig8Site 4 5) × Finset (Fig8Leg 4 5)) :=
  exactPremSet (figure8Inc 4 5) c4c5PremScopes

/-- The 4 strictly increasing joint cuts `(0,0), (1,1), (2,2), (3,3)` on `C₄ ∨ C₅`. -/
def c4c5Cuts : StrictJointCuts 4 5 4 where
  hk := by decide
  p := fun i => i
  q := fun i => ⟨i.val, by have := i.isLt; omega⟩
  hpMono := fun _ _ h => h
  hqMono := fun _ _ h => h
  hZeroSync := by decide

/-- The 4 projected open arcs `AB = [0,2)`, `DA = [3,1)`, `DAB = [3,2)`, `BCD = [1,0)` on `C₄`. -/
def c4c5Arcs : Finset (OpenArc 4) :=
  { ⟨0, 2, by decide, by decide⟩,
    ⟨3, 2, by decide, by decide⟩,
    ⟨3, 3, by decide, by decide⟩,
    ⟨1, 3, by decide, by decide⟩ }

/-- **HEADLINE THEOREM B2 (`c4c5_orderedCut_genInvTNEq`, `16a.md` §5):**
The 5-premise `C₄ ∨ C₅` ordered-cut family compiles into pure fixed-leg `GenInvTNEq` via
`wedge_jointCuts_genInvTNEq`! -/
theorem c4c5_orderedCut_genInvTNEq :
    GenInvTNEq (figure8Inc 4 5) c4c5Prem
      (fullExpr (figure8Inc 4 5) false) (fullExpr (figure8Inc 4 5) true) := by
  refine wedge_jointCuts_genInvTNEq c4c5Prem c4c5Cuts c4c5Arcs ?_ ?_
  · -- Each of the 4 projected open arcs is physically derivable from `c4c5Prem`!
    intro a ha
    simp only [c4c5Arcs, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · -- Arc `[0, 2)` = `{h, x, a}` (single premise swap!)
      have hSub : ({0, 2} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs ⊆
          (({0, 1} : Finset (Fin 4)).biUnion c4c5Cuts.block).biUnion (figure8Inc 4 5) := by decide
      refine ⟨by convert hSub using 1 <;> decide, ?_⟩
      have hPrem : (({0, 1} : Finset (Fin 4)).biUnion c4c5Cuts.block,
          ({0, 2} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs) ∈ c4c5Prem := by
        refine Finset.mem_image.mpr ⟨{none, fig8Emb1 1, fig8Emb2 1}, by simp [c4c5PremScopes], ?_⟩
        exact Prod.ext (by decide) (by decide)
      have hEqA : (⟨0, 2, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block =
          ({0, 1} : Finset (Fin 4)).biUnion c4c5Cuts.block := by decide
      have hEqO : (⟨0, 2, by decide, by decide⟩ : OpenArc 4).arcBoundary.biUnion c4c5Cuts.cutLegs =
          ({0, 2} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs := by decide
      exact .premiseSwap (by rw [hEqA, hEqO]; exact hPrem) _
    · -- Arc `[3, 1)` = `{h, z, c, d}` (single premise swap!)
      have hSub : ({3, 1} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs ⊆
          (({3, 0} : Finset (Fin 4)).biUnion c4c5Cuts.block).biUnion (figure8Inc 4 5) := by decide
      refine ⟨by convert hSub using 1 <;> decide, ?_⟩
      have hPrem : (({3, 0} : Finset (Fin 4)).biUnion c4c5Cuts.block,
          ({3, 1} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs) ∈ c4c5Prem := by
        refine Finset.mem_image.mpr ⟨{none, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4}, by simp [c4c5PremScopes], ?_⟩
        exact Prod.ext (by decide) (by decide)
      have hEqA : (⟨3, 2, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block =
          ({3, 0} : Finset (Fin 4)).biUnion c4c5Cuts.block := by decide
      have hEqO : (⟨3, 2, by decide, by decide⟩ : OpenArc 4).arcBoundary.biUnion c4c5Cuts.cutLegs =
          ({3, 1} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs := by decide
      exact .premiseSwap (by rw [hEqA, hEqO]; exact hPrem) _
    · -- Arc `[3, 2)` = `{h, x, a, z, c, d}` (single premise swap!)
      have hSub : ({3, 2} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs ⊆
          (({3, 0, 1} : Finset (Fin 4)).biUnion c4c5Cuts.block).biUnion (figure8Inc 4 5) := by decide
      refine ⟨by convert hSub using 1 <;> decide, ?_⟩
      have hPrem : (({3, 0, 1} : Finset (Fin 4)).biUnion c4c5Cuts.block,
          ({3, 2} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs) ∈ c4c5Prem := by
        refine Finset.mem_image.mpr ⟨{none, fig8Emb1 1, fig8Emb2 1, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4},
          by simp [c4c5PremScopes], ?_⟩
        exact Prod.ext (by decide) (by decide)
      have hEqA : (⟨3, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block =
          ({3, 0, 1} : Finset (Fin 4)).biUnion c4c5Cuts.block := by decide
      have hEqO : (⟨3, 3, by decide, by decide⟩ : OpenArc 4).arcBoundary.biUnion c4c5Cuts.cutLegs =
          ({3, 2} : Finset (Fin 4)).biUnion c4c5Cuts.cutLegs := by decide
      exact .premiseSwap (by rw [hEqA, hEqO]; exact hPrem) _
    · -- Arc `[1, 0)` = `{x, y, z} ∪ {a, b, c, d}` (disjoint product of two chain premises `{x,y,z}` and `{a,b,c,d}`!)
      let A1 : Finset (Fig8Site 4 5) := {fig8Emb1 1, fig8Emb1 2, fig8Emb1 3}
      let A2 : Finset (Fig8Site 4 5) := {fig8Emb2 1, fig8Emb2 2, fig8Emb2 3, fig8Emb2 4}
      let O1 : Finset (Fig8Leg 4 5) := {Sum.inl 1, Sum.inl 0}
      let O2 : Finset (Fig8Leg 4 5) := {Sum.inr 1, Sum.inr 0}
      have hO1 : O1 ⊆ A1.biUnion (figure8Inc 4 5) := by decide
      have hO2 : O2 ⊆ A2.biUnion (figure8Inc 4 5) := by decide
      have hP1 : (A1, O1) ∈ c4c5Prem :=
        Finset.mem_image.mpr ⟨A1, by simp [c4c5PremScopes, A1], Prod.ext rfl (by decide)⟩
      have hP2 : (A2, O2) ∈ c4c5Prem :=
        Finset.mem_image.mpr ⟨A2, by simp [c4c5PremScopes, A2], Prod.ext rfl (by decide)⟩
      have hEqA : (⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block = A1 ∪ A2 := by decide
      have hEqO : (⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcBoundary.biUnion c4c5Cuts.cutLegs = O1 ∪ O2 := by decide
      have hOsub : (⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcBoundary.biUnion c4c5Cuts.cutLegs ⊆
          ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block).biUnion (figure8Inc 4 5) := by
        rw [hEqA, hEqO]; decide
      refine ⟨hOsub, ?_⟩
      -- Factor `subExpr (A1 ∪ A2) (O1 ∪ O2) b = cast (.mul (subExpr A1 O1 b) (subExpr A2 O2 b))`!
      have hFactor : ∀ b : Bool,
          GenInvTNEq (figure8Inc 4 5) c4c5Prem
            (subExpr (figure8Inc 4 5)
              ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block)
              ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcBoundary.biUnion c4c5Cuts.cutLegs) hOsub b)
            (.cast hEqO.symm (.mul (subExpr (figure8Inc 4 5) A1 O1 hO1 b) (subExpr (figure8Inc 4 5) A2 O2 hO2 b))) := by
        intro b
        let W1 := A1.biUnion (figure8Inc 4 5) \ O1
        let W2 := A2.biUnion (figure8Inc 4 5) \ O2
        have hDisj12 : Disjoint (A1.biUnion (figure8Inc 4 5)) W2 := by decide
        have hDisj21 : Disjoint (A2.biUnion (figure8Inc 4 5)) W1 := by decide
        have hFP : GenInvTNEq (figure8Inc 4 5) c4c5Prem
            (.mul (finsetProdExpr (figure8Inc 4 5) A1 b) (finsetProdExpr (figure8Inc 4 5) A2 b))
            (.cast (by rw [hEqA, Finset.union_biUnion])
              (finsetProdExpr (figure8Inc 4 5)
                ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block) b)) := by
          have hPerm : (A1.toList ++ A2.toList).Perm
              ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block).toList := by
            refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
            · rw [List.nodup_append]
              refine ⟨Finset.nodup_toList A1, Finset.nodup_toList A2, fun x hx y hy hEq => ?_⟩
              have hD : Disjoint A1 A2 := by decide
              exact Finset.disjoint_left.mp hD (Finset.mem_toList.mp hx) (hEq ▸ Finset.mem_toList.mp hy)
            · rw [hEqA]; simp [List.mem_append, Finset.mem_toList]
          unfold finsetProdExpr
          have p2 : GenInvTNEq (figure8Inc 4 5) c4c5Prem
              (.mul (listProdExpr (figure8Inc 4 5) b A1.toList) (listProdExpr (figure8Inc 4 5) b A2.toList))
              (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
                (listProdExpr (figure8Inc 4 5) b (A1.toList ++ A2.toList))) := by
            have m1 := GenInvTNEq.mul_congr
              (listProdExprMixed_const (inc := figure8Inc 4 5) (Prem := c4c5Prem) b A1.toList).symm
              (listProdExprMixed_const (inc := figure8Inc 4 5) (Prem := c4c5Prem) b A2.toList).symm
            have m2 := GenInvTNEq.cast_move_right _ (listProdExprMixed_append (inc := figure8Inc 4 5) (Prem := c4c5Prem) (fun _ => b) A1.toList A2.toList).symm
            exact m1.trans (m2.trans (.cast_congr _ (listProdExprMixed_const b _)))
          have p3 := GenInvTNEq.listProdExpr_perm (inc := figure8Inc 4 5) (Prem := c4c5Prem) b hPerm
          exact ((((GenInvTNEq.mul_cast_left _ (listProdExpr (figure8Inc 4 5) b A1.toList) _).trans
            (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)).trans
            ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
            (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
        unfold subExpr
        have s1 : GenInvTNEq (figure8Inc 4 5) c4c5Prem
            (.mul (.cast (Finset.sdiff_sdiff_eq_self hO1) (.sumOut W1 (finsetProdExpr (figure8Inc 4 5) A1 b)))
              (.cast (Finset.sdiff_sdiff_eq_self hO2) (.sumOut W2 (finsetProdExpr (figure8Inc 4 5) A2 b))))
            (.cast _ (.mul (.sumOut W1 (finsetProdExpr (figure8Inc 4 5) A1 b))
              (.sumOut W2 (finsetProdExpr (figure8Inc 4 5) A2 b)))) :=
          ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)
        have s2 := mul_sumOut_push_right (inc := figure8Inc 4 5) (Prem := c4c5Prem) W1
          (Finset.disjoint_of_subset_left Finset.sdiff_subset hDisj21)
          (finsetProdExpr (figure8Inc 4 5) A1 b) (.sumOut W2 (finsetProdExpr (figure8Inc 4 5) A2 b))
        have s3 := mul_sumOut_push_left (inc := figure8Inc 4 5) (Prem := c4c5Prem) W2 hDisj12
          (finsetProdExpr (figure8Inc 4 5) A1 b) (finsetProdExpr (figure8Inc 4 5) A2 b)
        have s4 := (GenInvTNEq.sumOut_congr W1 (s3.trans (.cast_congr _ (.sumOut_congr W2 hFP)))).trans
          ((GenInvTNEq.sumOut_congr W1 (.cast_congr _ (.sumOut_cast _ W2 _))).trans
            ((GenInvTNEq.sumOut_congr W1 (.cast_cast _ _ _)).trans (.sumOut_cast _ W1 _)))
        have s5 := GenInvTNEq.sumOut_sumOut (inc := figure8Inc 4 5) (Prem := c4c5Prem) W2 W1
          (finsetProdExpr (figure8Inc 4 5)
            ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block) b)
        have hW : W2 ∪ W1 =
            ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block).biUnion (figure8Inc 4 5) \
            ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcBoundary.biUnion c4c5Cuts.cutLegs) := by
          rw [hEqA, hEqO]; decide
        have hRev : GenInvTNEq (figure8Inc 4 5) c4c5Prem
            (.cast hEqO.symm (.mul (.cast (Finset.sdiff_sdiff_eq_self hO1) (.sumOut W1 (finsetProdExpr (figure8Inc 4 5) A1 b)))
              (.cast (Finset.sdiff_sdiff_eq_self hO2) (.sumOut W2 (finsetProdExpr (figure8Inc 4 5) A2 b)))))
            (.cast (Finset.sdiff_sdiff_eq_self hOsub)
              (.sumOut (((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block).biUnion (figure8Inc 4 5) \
                ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcBoundary.biUnion c4c5Cuts.cutLegs))
                (finsetProdExpr (figure8Inc 4 5) ((⟨1, 3, by decide, by decide⟩ : OpenArc 4).arcFactors.biUnion c4c5Cuts.block) b))) :=
          ((GenInvTNEq.cast_congr _ (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
            ((GenInvTNEq.cast_congr _ (s4.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans
              (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)).trans
            (sumOut_cast_set hW _ (Finset.sdiff_sdiff_eq_self hOsub) _)
        exact hRev.symm
      exact (hFactor false).trans ((GenInvTNEq.cast_congr _ (.mul_congr (.premiseSwap hP1 hO1) (.premiseSwap hP2 hO2))).trans
        (hFactor true).symm)
  · -- Unit-winding closed walk on `C₄`: `0 →(0,2) 2 ←(3,3) 3 →(3,2) 1 →(1,3) 0` (winding `0 - 1 + 1 + 1 = 1`)!
    refine ⟨0, ?_⟩
    have w1 : ArcWalk c4c5Arcs 0 2 0 :=
      ArcWalk.fwd ⟨0, 2, by decide, by decide⟩ (by simp [c4c5Arcs]) rfl (by decide) (ArcWalk.nil 2)
    have w2 : ArcWalk c4c5Arcs 2 3 (-1) :=
      ArcWalk.bwd ⟨3, 3, by decide, by decide⟩ (by simp [c4c5Arcs]) rfl (by decide) (ArcWalk.nil 3)
    have w3 : ArcWalk c4c5Arcs 3 1 1 :=
      ArcWalk.fwd ⟨3, 2, by decide, by decide⟩ (by simp [c4c5Arcs]) rfl (by decide) (ArcWalk.nil 1)
    have w4 : ArcWalk c4c5Arcs 1 0 1 :=
      ArcWalk.fwd ⟨1, 3, by decide, by decide⟩ (by simp [c4c5Arcs]) rfl (by decide) (ArcWalk.nil 0)
    have wAll := ((w1.trans w2).trans w3).trans w4
    convert wAll using 1; decide

/-- The 9 elementary-switch reachable colorings of `c4c5PremScopes` (encoded as 8-bit masks on `h,x,y,z,a,b,c,d`). -/
def c4c5SwitchMasks : List Nat := [19, 201, 219, 14, 240]

def c4c5SwitchOrbit : List Nat := [0, 14, 18, 19, 200, 201, 219, 240, 254]

/-- **HEADLINE THEOREM B3 (`c4c5_orderedCut_not_switch_reachable`, `16a.md` §5):**
The elementary-switch orbit of the all-zero coloring under the 5 `C₄ ∨ C₅` premises is closed
under all monochromatic premise switches, has exact cardinality **9**, and omits the all-one coloring (`255`)! -/
theorem c4c5_orderedCut_not_switch_reachable :
    c4c5SwitchOrbit.length = 9 ∧
    0 ∈ c4c5SwitchOrbit ∧
    255 ∉ c4c5SwitchOrbit ∧
    (∀ st ∈ c4c5SwitchOrbit, ∀ m ∈ c4c5SwitchMasks,
      (st &&& m == 0 || st &&& m == m) = true → (st ^^^ m) ∈ c4c5SwitchOrbit) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hClosed : c4c5SwitchOrbit.all (fun st =>
      c4c5SwitchMasks.all (fun m =>
        !(st &&& m == 0 || st &&& m == m) || (st ^^^ m) ∈ c4c5SwitchOrbit)) = true := by decide
  intro st hst m hm hmono
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hClosed st hst) m hm
  rw [hmono] at h1; simpa using h1

/-- Concrete binary-wire (`Fin 2`) singular witness on `figure8Inc 4 5` (`16a_grid_verify.py`):
`h = 7·δ₀`, `x₀ = diag(2,0)`, `x₁ = diag(2,3)`, `y = diag(3,0)`, `z = c = I`,
`a = ((1,1),(0,1))`, `b = ((1,0),(1,1))`, `d = diag(2,0)`. -/
def c4c5Witness (world : Bool) : ∀ e : Fig8Site 4 5, HNTensorK ℚ (fun _ : Fig8Leg 4 5 => Fin 2) (figure8Inc 4 5 e)
  | none => fun x =>
      if x ⟨Sum.inl 0, by decide⟩ = 0 ∧ x ⟨Sum.inl 1, by decide⟩ = 0 ∧
         x ⟨Sum.inr 0, by decide⟩ = 0 ∧ x ⟨Sum.inr 1, by decide⟩ = 0 then 7 else 0
  | some (Sum.inl ⟨1, _⟩) => fun x =>
      let u := x ⟨Sum.inl 1, by simp only [figure8Inc]; decide⟩
      let v := x ⟨Sum.inl 2, by simp only [figure8Inc]; decide⟩
      if u = 0 ∧ v = 0 then 2 else if u = 1 ∧ v = 1 then (if world then 3 else 0) else 0
  | some (Sum.inl ⟨2, _⟩) => fun x =>
      let u := x ⟨Sum.inl 2, by simp only [figure8Inc]; decide⟩
      let v := x ⟨Sum.inl 3, by simp only [figure8Inc]; decide⟩
      if u = 0 ∧ v = 0 then 3 else 0
  | some (Sum.inl ⟨3, _⟩) => fun x =>
      if x ⟨Sum.inl 3, by simp only [figure8Inc]; decide⟩ = x ⟨Sum.inl 0, by simp only [figure8Inc]; decide⟩ then 1 else 0
  | some (Sum.inl ⟨0, h⟩) => False.elim (h rfl)
  | some (Sum.inr ⟨1, _⟩) => fun x =>
      let u := x ⟨Sum.inr 1, by simp only [figure8Inc]; decide⟩
      let v := x ⟨Sum.inr 2, by simp only [figure8Inc]; decide⟩
      if u = 1 ∧ v = 0 then 0 else 1
  | some (Sum.inr ⟨2, _⟩) => fun x =>
      let u := x ⟨Sum.inr 2, by simp only [figure8Inc]; decide⟩
      let v := x ⟨Sum.inr 3, by simp only [figure8Inc]; decide⟩
      if u = 0 ∧ v = 1 then 0 else 1
  | some (Sum.inr ⟨3, _⟩) => fun x =>
      if x ⟨Sum.inr 3, by simp only [figure8Inc]; decide⟩ = x ⟨Sum.inr 4, by simp only [figure8Inc]; decide⟩ then 1 else 0
  | some (Sum.inr ⟨4, _⟩) => fun x =>
      let u := x ⟨Sum.inr 4, by simp only [figure8Inc]; decide⟩
      let v := x ⟨Sum.inr 0, by simp only [figure8Inc]; decide⟩
      if u = 0 ∧ v = 0 then 2 else 0
  | some (Sum.inr ⟨0, h⟩) => False.elim (h rfl)

/-- **HEADLINE THEOREM B4 (`c4c5_singular_witness_168`, `16a.md` §5 & `16a_grid_verify.py`):**
The explicit binary-wire singular witness `c4c5Witness false` vs `c4c5Witness true` differs at
site `x`, agrees identically on all 5 premises of `c4c5Prem`, and yields exact full scalar `168 = 168`! -/
theorem c4c5_singular_witness_168 :
    c4c5Witness false (fig8Emb1 1) ≠ c4c5Witness true (fig8Emb1 1) ∧
    (∀ p ∈ c4c5Prem, evalSubTNK (figure8Inc 4 5) (c4c5Witness false) p.1 p.2 =
      evalSubTNK (figure8Inc 4 5) (c4c5Witness true) p.1 p.2) ∧
    evalFullTNK (figure8Inc 4 5) (c4c5Witness false) ∅ emptyLegAssign = 168 ∧
    evalFullTNK (figure8Inc 4 5) (c4c5Witness true) ∅ emptyLegAssign = 168 := by
  have hDiff : c4c5Witness false (fig8Emb1 1) ≠ c4c5Witness true (fig8Emb1 1) := by
    intro h
    have hv := congrFun h (fun _ => 1)
    simp [c4c5Witness, fig8Emb1] at hv
  have hSiteEq : ∀ (e : Fig8Site 4 5), e ≠ fig8Emb1 1 → c4c5Witness false e = c4c5Witness true e := by
    intro e he
    rcases e with _ | (⟨i, hi⟩ | ⟨j, hj⟩)
    · rfl
    · fin_cases i
      · exact absurd rfl hi
      · exact absurd rfl he
      · rfl
      · rfl
    · fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
      · rfl
      · rfl
  have hPremEq : ∀ p ∈ c4c5Prem, evalSubTNK (figure8Inc 4 5) (c4c5Witness false) p.1 p.2 =
      evalSubTNK (figure8Inc 4 5) (c4c5Witness true) p.1 p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
    funext x; unfold evalSubTNK
    apply Finset.sum_congr rfl; intro w _
    simp only [c4c5PremScopes, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · -- `{h, x, a}`: wire `inl 1` is internal! If `w (inl 1) = 1`, `h` is `0`; if `0`, `x` agrees!
      have hl1 : (Sum.inl 1 : Fig8Leg 4 5) ∈ ({none, fig8Emb1 1, fig8Emb2 1} : Finset (Fig8Site 4 5)).biUnion (figure8Inc 4 5) \
          boundaryLegs (figure8Inc 4 5) {none, fig8Emb1 1, fig8Emb2 1} := by decide
      have hl1NotO : (Sum.inl 1 : Fig8Leg 4 5) ∉ boundaryLegs (figure8Inc 4 5) {none, fig8Emb1 1, fig8Emb2 1} :=
        (Finset.mem_sdiff.mp hl1).2
      cases hw1 : w ⟨Sum.inl 1, hl1⟩ using Fin.cases with
      | zero =>
        apply Finset.prod_congr rfl; intro ⟨e, _⟩ _
        by_cases hex : e = fig8Emb1 1
        · subst hex
          change c4c5Witness false (some (Sum.inl ⟨1, by decide⟩)) _ =
            c4c5Witness true (some (Sum.inl ⟨1, by decide⟩)) _
          simp [c4c5Witness, hl1NotO, hw1]
        · rw [hSiteEq e hex]
      | succ k =>
        have hk : k = 0 := Subsingleton.elim k 0; subst hk
        have hZero : ∀ b : Bool,
            c4c5Witness b none (fun l => if h : l.val ∈ boundaryLegs (figure8Inc 4 5) {none, fig8Emb1 1, fig8Emb2 1}
              then x ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨none, by simp, l.2⟩, h⟩⟩) = 0 := fun b => by
          simp [c4c5Witness, hl1NotO, hw1]
        have hMem0 : (⟨none, by simp⟩ : ↥({none, fig8Emb1 1, fig8Emb2 1} : Finset (Fig8Site 4 5))) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.prod_eq_zero hMem0 (hZero false), Finset.prod_eq_zero hMem0 (hZero true)]
    · -- `{h, z, c, d}`: does not contain `x`!
      apply Finset.prod_congr rfl; intro ⟨e, he⟩ _
      have hex : e ≠ fig8Emb1 1 := by intro h; subst h; simp [fig8Emb1, fig8Emb2] at he
      rw [hSiteEq e hex]
    · -- `{h, x, a, z, c, d}`: wire `inl 1` is internal!
      have hl1 : (Sum.inl 1 : Fig8Leg 4 5) ∈ ({none, fig8Emb1 1, fig8Emb2 1, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4} : Finset (Fig8Site 4 5)).biUnion (figure8Inc 4 5) \
          boundaryLegs (figure8Inc 4 5) {none, fig8Emb1 1, fig8Emb2 1, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4} := by decide
      have hl1NotO : (Sum.inl 1 : Fig8Leg 4 5) ∉ boundaryLegs (figure8Inc 4 5) {none, fig8Emb1 1, fig8Emb2 1, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4} :=
        (Finset.mem_sdiff.mp hl1).2
      cases hw1 : w ⟨Sum.inl 1, hl1⟩ using Fin.cases with
      | zero =>
        apply Finset.prod_congr rfl; intro ⟨e, _⟩ _
        by_cases hex : e = fig8Emb1 1
        · subst hex
          change c4c5Witness false (some (Sum.inl ⟨1, by decide⟩)) _ =
            c4c5Witness true (some (Sum.inl ⟨1, by decide⟩)) _
          simp [c4c5Witness, hl1NotO, hw1]
        · rw [hSiteEq e hex]
      | succ k =>
        have hk : k = 0 := Subsingleton.elim k 0; subst hk
        have hZero : ∀ b : Bool,
            c4c5Witness b none (fun l => if h : l.val ∈ boundaryLegs (figure8Inc 4 5) {none, fig8Emb1 1, fig8Emb2 1, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4}
              then x ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨none, by simp, l.2⟩, h⟩⟩) = 0 := fun b => by
          simp [c4c5Witness, hl1NotO, hw1]
        have hMem0 : (⟨none, by simp⟩ : ↥({none, fig8Emb1 1, fig8Emb2 1, fig8Emb1 3, fig8Emb2 3, fig8Emb2 4} : Finset (Fig8Site 4 5))) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.prod_eq_zero hMem0 (hZero false), Finset.prod_eq_zero hMem0 (hZero true)]
    · -- `{x, y, z}`: wire `inl 2` is internal! If `w (inl 2) = 1`, `y` is `0`; if `0`, `x` agrees!
      have hl2 : (Sum.inl 2 : Fig8Leg 4 5) ∈ ({fig8Emb1 1, fig8Emb1 2, fig8Emb1 3} : Finset (Fig8Site 4 5)).biUnion (figure8Inc 4 5) \
          boundaryLegs (figure8Inc 4 5) {fig8Emb1 1, fig8Emb1 2, fig8Emb1 3} := by decide
      have hl2NotO : (Sum.inl 2 : Fig8Leg 4 5) ∉ boundaryLegs (figure8Inc 4 5) {fig8Emb1 1, fig8Emb1 2, fig8Emb1 3} :=
        (Finset.mem_sdiff.mp hl2).2
      cases hw2 : w ⟨Sum.inl 2, hl2⟩ using Fin.cases with
      | zero =>
        apply Finset.prod_congr rfl; intro ⟨e, _⟩ _
        by_cases hex : e = fig8Emb1 1
        · subst hex
          change c4c5Witness false (some (Sum.inl ⟨1, by decide⟩)) _ =
            c4c5Witness true (some (Sum.inl ⟨1, by decide⟩)) _
          simp [c4c5Witness, hl2NotO, hw2]
        · rw [hSiteEq e hex]
      | succ k =>
        have hk : k = 0 := Subsingleton.elim k 0; subst hk
        have hZero : ∀ b : Bool,
            c4c5Witness b (fig8Emb1 2) (fun l => if h : l.val ∈ boundaryLegs (figure8Inc 4 5) {fig8Emb1 1, fig8Emb1 2, fig8Emb1 3}
              then x ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨fig8Emb1 2, by simp, l.2⟩, h⟩⟩) = 0 := fun b => by
          change c4c5Witness b (some (Sum.inl ⟨2, by decide⟩)) _ = 0
          simp [c4c5Witness, hl2NotO, hw2]
        have hMemY : (⟨fig8Emb1 2, by simp⟩ : ↥({fig8Emb1 1, fig8Emb1 2, fig8Emb1 3} : Finset (Fig8Site 4 5))) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.prod_eq_zero hMemY (hZero false), Finset.prod_eq_zero hMemY (hZero true)]
    · -- `{a, b, c, d}`: does not contain `x`!
      apply Finset.prod_congr rfl; intro ⟨e, he⟩ _
      have hex : e ≠ fig8Emb1 1 := by intro h; subst h; simp [fig8Emb1, fig8Emb2] at he
      rw [hSiteEq e hex]
  -- Evaluate the full contraction directly (only the 2 assignments with `inr 2 ∈ {0, 1}` and all other 8 legs `0` survive!)
  have hFullVal : ∀ b : Bool,
      evalFullTNK (figure8Inc 4 5) (c4c5Witness b) ∅ emptyLegAssign = 168 := by
    intro b
    unfold evalFullTNK evalSubTNK
    have hWuniv : (Finset.univ : Finset (Fig8Site 4 5)).biUnion (figure8Inc 4 5) \ ∅ = Finset.univ := by decide
    let eLeg : LegAssign (fun _ : Fig8Leg 4 5 => Fin 2) ((Finset.univ : Finset (Fig8Site 4 5)).biUnion (figure8Inc 4 5) \ ∅) ≃
        (Fig8Leg 4 5 → Fin 2) :=
      { toFun := fun w l => w ⟨l, hWuniv.symm ▸ Finset.mem_univ l⟩
        invFun := fun f l => f l.val
        left_inv := fun w => funext fun l => rfl
        right_inv := fun f => funext fun l => rfl }
    rw [← Equiv.sum_comp eLeg.symm]
    -- Every nonzero summand MUST satisfy `f l = 0` for every `l ≠ Sum.inr 2`!
    let f0 : Fig8Leg 4 5 → Fin 2 := fun _ => 0
    let f1 : Fig8Leg 4 5 → Fin 2 := fun l => if l = Sum.inr 2 then 1 else 0
    have hf01 : f0 ≠ f1 := fun h => by have := congrFun h (Sum.inr 2); simp [f0, f1] at this
    have hTerm : ∀ f : Fig8Leg 4 5 → Fin 2,
        (∏ e : ↥(Finset.univ : Finset (Fig8Site 4 5)),
          c4c5Witness b e.val (fun l =>
            if h : l.val ∈ (∅ : Finset (Fig8Leg 4 5)) then
              emptyLegAssign (Dom := fun _ : Fig8Leg 4 5 => Fin 2) ⟨l.val, h⟩
            else (eLeg.symm f) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, Finset.mem_univ _, l.2⟩, h⟩⟩)) =
        if f = f0 ∨ f = f1 then 84 else 0 := by
      intro f
      have hProd8 : ∀ (g : Fig8Site 4 5 → ℚ),
          (∏ e : ↥(Finset.univ : Finset (Fig8Site 4 5)), g e.val) =
            g none * g (fig8Emb1 1) * g (fig8Emb1 2) * g (fig8Emb1 3) *
            g (fig8Emb2 1) * g (fig8Emb2 2) * g (fig8Emb2 3) * g (fig8Emb2 4) := by
        intro g
        rw [Finset.prod_coe_sort]
        have hUniv8 : (Finset.univ : Finset (Fig8Site 4 5)) =
            {none, fig8Emb1 1, fig8Emb1 2, fig8Emb1 3, fig8Emb2 1, fig8Emb2 2, fig8Emb2 3, fig8Emb2 4} := by decide
        rw [hUniv8]
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_singleton]
        ring
      simp only [Finset.notMem_empty, ↓reduceDIte, eLeg, Equiv.coe_fn_symm_mk]
      rw [hProd8 (fun e => c4c5Witness b e fun l => f l.val)]
      simp only [c4c5Witness, fig8Emb1, fig8Emb2]
      by_cases h0 : f (Sum.inl 0) = 0 ∧ f (Sum.inl 1) = 0 ∧ f (Sum.inr 0) = 0 ∧ f (Sum.inr 1) = 0 ∧
                    f (Sum.inl 2) = 0 ∧ f (Sum.inl 3) = 0 ∧ f (Sum.inr 4) = 0 ∧ f (Sum.inr 3) = 0
      · rcases h0 with ⟨hi0, hi1, hr0, hr1, hi2, hi3, hr4, hr3⟩
        have hOr : f = f0 ∨ f = f1 := by
          cases h2 : f (Sum.inr 2) using Fin.cases with
          | zero =>
            left; funext l; rcases l with i | j
            · fin_cases i <;> simp [f0, hi0, hi1, hi2, hi3]
            · fin_cases j <;> simp [f0, hr0, hr1, h2, hr3, hr4]
          | succ k =>
            have hk : k = 0 := Subsingleton.elim k 0; subst hk
            right; funext l; rcases l with i | j
            · fin_cases i <;> simp [f1, hi0, hi1, hi2, hi3]
            · fin_cases j <;> simp [f1, hr0, hr1, h2, hr3, hr4]
        simp [hOr, hi0, hi1, hr0, hr1, hi2, hi3, hr4, hr3]
        norm_num
      · have hNotOr : ¬ (f = f0 ∨ f = f1) := by
          rintro (rfl | rfl) <;> exact h0 ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
        simp only [hNotOr, ↓reduceIte]
        by_cases hA : f (Sum.inl 0) = 0 ∧ f (Sum.inl 1) = 0 ∧ f (Sum.inr 0) = 0 ∧ f (Sum.inr 1) = 0
        · rcases hA with ⟨hi0, hi1, hr0, hr1⟩
          by_cases hB : f (Sum.inl 2) = 0 ∧ f (Sum.inl 3) = 0
          · rcases hB with ⟨hi2, hi3⟩
            by_cases hC : f (Sum.inr 4) = 0
            · have hD : f (Sum.inr 3) ≠ 0 := fun h3 => h0 ⟨hi0, hi1, hr0, hr1, hi2, hi3, hC, h3⟩
              simp [hC, hD]
            · simp [hC]
          · simp [hB]
        · simp [hA]
    simp_rw [hTerm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hFilt : Finset.univ.filter (fun f : Fig8Leg 4 5 → Fin 2 => f = f0 ∨ f = f1) = {f0, f1} := by
      ext f; simp
    rw [hFilt, Finset.sum_pair hf01]
    norm_num
  exact ⟨hDiff, hPremEq, hFullVal false, hFullVal true⟩

end PartBOrderedJointCuts

/-! ==========================================================================
## Part C — General Multi-Long-Arm Source-Anchored Prefix Pure `GenInvTNEq`
##          Compiler (`16a-prefix-syntax.md`)
========================================================================== -/

section PartCPrefixAnchoredCompiler

/-- Sites of a multi-long-arm theta hypergraph with `m` arms of lengths `len : Fin m → ℕ`. -/
inductive MultiLongSite {m : ℕ} (len : Fin m → ℕ) : Type
  | src
  | snk
  | arm (i : Fin m) (k : Fin (len i))
  deriving DecidableEq

private def multiLongSiteEquiv {m : ℕ} (len : Fin m → ℕ) :
    MultiLongSite len ≃ Unit ⊕ Unit ⊕ (Σ i : Fin m, Fin (len i)) where
  toFun
    | .src => Sum.inl ()
    | .snk => Sum.inr (Sum.inl ())
    | .arm i k => Sum.inr (Sum.inr ⟨i, k⟩)
  invFun
    | Sum.inl () => .src
    | Sum.inr (Sum.inl ()) => .snk
    | Sum.inr (Sum.inr ⟨i, k⟩) => .arm i k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (⟨⟩ | ⟨i, k⟩) <;> rfl

instance instFintypeMultiLongSite {m : ℕ} (len : Fin m → ℕ) : Fintype (MultiLongSite len) :=
  Fintype.ofEquiv _ (multiLongSiteEquiv len).symm

/-- Legs of a multi-long-arm theta hypergraph: `len i + 1` wires `0 .. len i` along each arm `i`. -/
abbrev MultiLongLeg {m : ℕ} (len : Fin m → ℕ) : Type := Σ i : Fin m, Fin (len i + 1)

/-- Initial (source-incident) wire `⟨i, 0⟩` of arm `i`. -/
def mlLeft {m : ℕ} (len : Fin m → ℕ) (i : Fin m) : MultiLongLeg len := ⟨i, 0⟩

/-- Terminal (sink-incident) wire `⟨i, Fin.last (len i)⟩` of arm `i`. -/
def mlRight {m : ℕ} (len : Fin m → ℕ) (i : Fin m) : MultiLongLeg len := ⟨i, Fin.last (len i)⟩

/-- Wire at position `t ≤ len i` along arm `i`. -/
def mlWire {m : ℕ} (len : Fin m → ℕ) (i : Fin m) (t : ℕ) (ht : t ≤ len i) : MultiLongLeg len :=
  ⟨i, ⟨t, Nat.lt_succ_of_le ht⟩⟩

/-- Incidence map of the multi-long-arm theta hypergraph with arm lengths `len : Fin m → ℕ`. -/
def multiLongThetaInc {m : ℕ} (len : Fin m → ℕ) : MultiLongSite len → Finset (MultiLongLeg len)
  | .src => Finset.univ.image (mlLeft len)
  | .snk => Finset.univ.image (mlRight len)
  | .arm i k => {⟨i, k.castSucc⟩, ⟨i, k.succ⟩}

/-- Interval site scope `{.arm i k | a ≤ k < b}` on arm `i`. -/
def mlIntervalScope {m : ℕ} (len : Fin m → ℕ) (i : Fin m) (a b : ℕ) : Finset (MultiLongSite len) :=
  (Finset.univ.filter (fun k : Fin (len i) => a ≤ k.val ∧ k.val < b)).image (.arm i)

/-- Source-hub prefix scope `{.src} ∪ ⋃ i, {.arm i k | k < cut i}`. -/
def mlSrcScope {m : ℕ} (len : Fin m → ℕ) (cut : ∀ i : Fin m, Fin (len i + 1)) :
    Finset (MultiLongSite len) :=
  insert .src (Finset.univ.biUnion fun i => mlIntervalScope len i 0 (cut i).val)

/-- Sink-hub suffix scope `{.snk} ∪ ⋃ i, {.arm i k | cut i ≤ k}`. -/
def mlSnkScope {m : ℕ} (len : Fin m → ℕ) (cut : ∀ i : Fin m, Fin (len i + 1)) :
    Finset (MultiLongSite len) :=
  insert .snk (Finset.univ.biUnion fun i => mlIntervalScope len i (cut i).val (len i))

/-- Boundary of `mlSrcScope len cut` (and `mlSnkScope len cut`): one cut wire per arm! -/
def mlCutBdry {m : ℕ} (len : Fin m → ℕ) (cut : ∀ i : Fin m, Fin (len i + 1)) :
    Finset (MultiLongLeg len) :=
  Finset.univ.image (fun i : Fin m => (⟨i, cut i⟩ : MultiLongLeg len))

/-- A source-anchored separate-hub premise family on `multiLongThetaInc len` (`16a-prefix-syntax.md`):
- minimum source cut `anchor : ∀ i, Fin (len i + 1)`,
- off-hub intervals `intervals i` (`a < b ≤ len i`),
- one-coordinate source extensions `extCuts i` (`anchor i ≤ t ≤ len i`),
- arbitrary sink cuts `sinkCuts`. -/
structure PrefixAnchoredTheta {m : ℕ} (len : Fin m → ℕ) where
  hlen : ∀ i : Fin m, 1 ≤ len i
  anchor : ∀ i : Fin m, Fin (len i + 1)
  intervals : Fin m → Finset (ℕ × ℕ)
  hIntValid : ∀ i p, p ∈ intervals i → p.1 < p.2 ∧ p.2 ≤ len i
  extCuts : ∀ i : Fin m, Finset (Fin (len i + 1))
  hExtGe : ∀ i t, t ∈ extCuts i → (anchor i).val ≤ t.val
  sinkCuts : Finset (∀ i : Fin m, Fin (len i + 1))

/-- Exact-boundary premise family induced by `P : PrefixAnchoredTheta len`. -/
def PrefixAnchoredTheta.toPrem {m : ℕ} {len : Fin m → ℕ} (P : PrefixAnchoredTheta len) :
    Finset (Finset (MultiLongSite len) × Finset (MultiLongLeg len)) :=
  exactPremSet (multiLongThetaInc len)
    (insert (mlSrcScope len P.anchor)
      ((Finset.univ.biUnion fun i => (P.intervals i).image (fun p => mlIntervalScope len i p.1 p.2)) ∪
       (Finset.univ.biUnion fun i => (P.extCuts i).image (fun t =>
          mlSrcScope len (fun j => if h : j = i then h ▸ t else P.anchor j))) ∪
       (P.sinkCuts.image (mlSnkScope len))))

/-- One-arm history representative `(b, w)` on arm `i`. -/
abbrev ArmHist {m : ℕ} (len : Fin m → ℕ) (i : Fin m) : Type := Bool × (Fin (len i) → Bool)

/-- Generating relations on one-arm histories for `P : PrefixAnchoredTheta len` (`16a-prefix-syntax.md`):
1. Off-hub monochrome interval flip `(a, b) ∈ P.intervals i`.
2. Prefix exchange `(false, 0^t u) ~ (true, 1^t u)` at any `t ∈ P.extCuts i`.
3. Empty-anchor identification when `(P.anchor i).val = 0`. -/
inductive ArmHistRel {m : ℕ} {len : Fin m → ℕ} (P : PrefixAnchoredTheta len) (i : Fin m) :
    ArmHist len i → ArmHist len i → Prop where
  | intervalFlip {b₀ c : Bool} {w₁ w₂ : Fin (len i) → Bool} {a b : ℕ}
      (hInt : (a, b) ∈ P.intervals i)
      (h1 : ∀ k : Fin (len i), a ≤ k.val → k.val < b → w₁ k = c)
      (h2 : ∀ k : Fin (len i), a ≤ k.val → k.val < b → w₂ k = !c)
      (hout : ∀ k : Fin (len i), (k.val < a ∨ b ≤ k.val) → w₁ k = w₂ k) :
      ArmHistRel P i (b₀, w₁) (b₀, w₂)
  | prefixSwap {t : Fin (len i + 1)} (ht : t ∈ P.extCuts i)
      {w₁ w₂ : Fin (len i) → Bool}
      (h1 : ∀ k : Fin (len i), k.val < t.val → w₁ k = false)
      (h2 : ∀ k : Fin (len i), k.val < t.val → w₂ k = true)
      (htail : ∀ k : Fin (len i), t.val ≤ k.val → w₁ k = w₂ k) :
      ArmHistRel P i (false, w₁) (true, w₂)
  | emptyAnchor (h0 : (P.anchor i).val = 0) (w : Fin (len i) → Bool) :
      ArmHistRel P i (false, w) (true, w)

/-- Terminal word graph adjacency for `P : PrefixAnchoredTheta len` (`16a-prefix-syntax.md`):
either replace one arm's history by an `EqvGen (ArmHistRel P i)`-equivalent representative,
or perform a forward/backward sink-cut swap at some `r ∈ P.sinkCuts`. -/
inductive TerminalWordAdj {m : ℕ} {len : Fin m → ℕ} (P : PrefixAnchoredTheta len) :
    (Bool × ∀ i : Fin m, ArmHist len i) → (Bool × ∀ i : Fin m, ArmHist len i) → Prop where
  | histEquiv (k : Bool) (h : ∀ i : Fin m, ArmHist len i) (i : Fin m) (hi' : ArmHist len i)
      (heqv : Relation.EqvGen (ArmHistRel P i) (h i) hi') :
      TerminalWordAdj P (k, h) (k, fun j => if hj : j = i then hj ▸ hi' else h j)
  | sinkFwd (r : ∀ i : Fin m, Fin (len i + 1)) (hr : r ∈ P.sinkCuts)
      (h₀ h₁ : ∀ i : Fin m, ArmHist len i)
      (hTag : ∀ i : Fin m, (h₀ i).1 = (h₁ i).1)
      (hPref : ∀ i (k : Fin (len i)), k.val < (r i).val → (h₀ i).2 k = (h₁ i).2 k)
      (hSuf0 : ∀ i (k : Fin (len i)), (r i).val ≤ k.val → (h₀ i).2 k = false)
      (hSuf1 : ∀ i (k : Fin (len i)), (r i).val ≤ k.val → (h₁ i).2 k = true) :
      TerminalWordAdj P (false, h₀) (true, h₁)
  | sinkBwd (r : ∀ i : Fin m, Fin (len i + 1)) (hr : r ∈ P.sinkCuts)
      (h₀ h₁ : ∀ i : Fin m, ArmHist len i)
      (hTag : ∀ i : Fin m, (h₀ i).1 = (h₁ i).1)
      (hPref : ∀ i (k : Fin (len i)), k.val < (r i).val → (h₀ i).2 k = (h₁ i).2 k)
      (hSuf0 : ∀ i (k : Fin (len i)), (r i).val ≤ k.val → (h₀ i).2 k = false)
      (hSuf1 : ∀ i (k : Fin (len i)), (r i).val ≤ k.val → (h₁ i).2 k = true) :
      TerminalWordAdj P (true, h₁) (false, h₀)

/-- Monochrome target vertex in the terminal word graph. -/
def monoWordVertex {m : ℕ} (len : Fin m → ℕ) (b : Bool) : Bool × ∀ i : Fin m, ArmHist len i :=
  (b, fun _ => (b, fun _ => b))

/-! #### C1. Arm Segment Algebra & Rectangular History Arm Expressions -/

private lemma mlInterval_biUnion {m : ℕ} (len : Fin m → ℕ) (i : Fin m) {a b : ℕ}
    (hab : a < b) (hb : b ≤ len i) :
    (mlIntervalScope len i a b).biUnion (multiLongThetaInc len) =
      (Finset.univ.filter (fun t : Fin (len i + 1) => a ≤ t.val ∧ t.val ≤ b)).image
        (fun t => (⟨i, t⟩ : MultiLongLeg len)) := by
  ext ⟨j, t⟩
  simp only [mlIntervalScope, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨k, ⟨hka, hkb⟩, rfl⟩, ht⟩
    simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with hEq | hEq
    · have hji : j = i := congrArg Sigma.fst hEq; subst hji
      have htEq : t = k.castSucc := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
      exact ⟨k.castSucc, ⟨hka, by simp; omega⟩, rfl⟩
    · have hji : j = i := congrArg Sigma.fst hEq; subst hji
      have htEq : t = k.succ := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
      exact ⟨k.succ, ⟨by simp; omega, by simp; omega⟩, rfl⟩
  · rintro ⟨t', ⟨hta, htb⟩, hEq⟩
    have hij : i = j := congrArg Sigma.fst hEq; subst hij
    have htEq : t' = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
    by_cases hlt : t'.val < b
    · refine ⟨.arm i ⟨t'.val, by omega⟩, ⟨⟨t'.val, by omega⟩, ⟨hta, hlt⟩, rfl⟩, ?_⟩
      simp [multiLongThetaInc]
    · have htEq : t'.val = b := by omega
      have hpos : 0 < t'.val := by omega
      refine ⟨.arm i ⟨t'.val - 1, by omega⟩, ⟨⟨t'.val - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩, ?_⟩
      simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton]
      right; congr 1; exact Fin.ext (by simp; omega)

private lemma mlInterval_boundary {m : ℕ} (len : Fin m → ℕ) (i : Fin m) {a b : ℕ}
    (hab : a < b) (hb : b ≤ len i) :
    boundaryLegs (multiLongThetaInc len) (mlIntervalScope len i a b) =
      {mlWire len i a (by omega), mlWire len i b hb} := by
  ext ⟨j, t⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, mlWire]
  constructor
  · rintro ⟨⟨eIn, heIn, hIn⟩, ⟨eOut, heOut, hOut⟩⟩
    rcases Finset.mem_image.mp heIn with ⟨k, hk, rfl⟩
    rcases (Finset.mem_filter.mp hk).2 with ⟨hka, hkb⟩
    simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hIn
    rcases hIn with hEq | hEq
    · have hji : j = i := congrArg Sigma.fst hEq; subst hji
      have htEq : t = k.castSucc := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
      -- Wire `⟨j, k.castSucc⟩` is touched by `eOut ∉ interval`: must be `k.val = a`!
      by_cases hEqA : k.val = a
      · left; congr 1; exact Fin.ext hEqA
      · exfalso
        cases eOut with
        | src =>
          simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft] at hOut
          rcases hOut with ⟨j', hj'⟩
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hj'; simp at hval; omega
        | snk =>
          simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlRight] at hOut
          rcases hOut with ⟨j', hj'⟩
          have hj'Eq : j' = j := congrArg Sigma.fst hj'; subst hj'Eq
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hj'
          have := k.isLt; simp at hval; omega
        | arm j' k' =>
          simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hOut
          rcases hOut with hE | hE
          · have hj'Eq : j = j' := congrArg Sigma.fst hE; subst hj'Eq
            have hkEq : k' = k := Fin.ext (by simpa using (congrArg (fun p : MultiLongLeg len => p.2.val) hE).symm)
            subst hkEq
            exact heOut (Finset.mem_image.mpr ⟨k', hk, rfl⟩)
          · have hj'Eq : j = j' := congrArg Sigma.fst hE; subst hj'Eq
            have hk'Val : k.val = k'.val + 1 := by simpa using congrArg (fun p : MultiLongLeg len => p.2.val) hE
            exact heOut (Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, rfl⟩)
    · have hji : j = i := congrArg Sigma.fst hEq; subst hji
      have htEq : t = k.succ := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
      by_cases hEqB : k.val + 1 = b
      · right; congr 1; exact Fin.ext hEqB
      · exfalso
        cases eOut with
        | src =>
          simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft] at hOut
          rcases hOut with ⟨j', hj'⟩
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hj'; simp at hval
        | snk =>
          simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlRight] at hOut
          rcases hOut with ⟨j', hj'⟩
          have hj'Eq : j' = j := congrArg Sigma.fst hj'; subst hj'Eq
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hj'; simp at hval; omega
        | arm j' k' =>
          simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hOut
          rcases hOut with hE | hE
          · have hj'Eq : j = j' := congrArg Sigma.fst hE; subst hj'Eq
            have hk'Val : k.val + 1 = k'.val := by simpa using congrArg (fun p : MultiLongLeg len => p.2.val) hE
            exact heOut (Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, rfl⟩)
          · have hj'Eq : j = j' := congrArg Sigma.fst hE; subst hj'Eq
            have hkEq : k' = k := Fin.ext (by
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp at hval; omega)
            subst hkEq
            exact heOut (Finset.mem_image.mpr ⟨k', hk, rfl⟩)
  · rintro (hEq | hEq)
    · have hji : j = i := congrArg Sigma.fst hEq; subst hji
      have htEq : t = ⟨a, by omega⟩ := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
      refine ⟨⟨.arm j ⟨a, by omega⟩,
          Finset.mem_image.mpr ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩, rfl⟩,
          by simp [multiLongThetaInc]⟩, ?_⟩
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨.src, ?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
        simp [mlIntervalScope]
      · refine ⟨.arm j ⟨a - 1, by omega⟩, ?_, ?_⟩
        · simp only [mlIntervalScope, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            not_exists, not_and]
          intro k hk hEqA; cases hEqA; dsimp at hk; omega
        · simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton]
          right; congr 1; exact Fin.ext (by simp; omega)
    · have hji : j = i := congrArg Sigma.fst hEq; subst hji
      have htEq : t = ⟨b, Nat.lt_succ_of_le hb⟩ := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
      refine ⟨⟨.arm j ⟨b - 1, by omega⟩,
          Finset.mem_image.mpr ⟨⟨b - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩,
          ?_⟩, ?_⟩
      · simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton]
        right; congr 1; exact Fin.ext (by simp; omega)
      · by_cases hbLen : b = len j
        · subst hbLen
          refine ⟨.snk, ?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
          simp [mlIntervalScope]
        · refine ⟨.arm j ⟨b, by omega⟩, ?_, by simp [multiLongThetaInc]⟩
          simp only [mlIntervalScope, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            not_exists, not_and]
          intro k hk hEqB; cases hEqB; dsimp at hk; omega

private lemma mlInterval_bdry_sub {m : ℕ} (len : Fin m → ℕ) (i : Fin m) {a b : ℕ}
    (hab : a < b) (hb : b ≤ len i) :
    ({mlWire len i a (by omega), mlWire len i b hb} : Finset (MultiLongLeg len)) ⊆
      (mlIntervalScope len i a b).biUnion (multiLongThetaInc len) := by
  rw [← mlInterval_boundary len i hab hb]; exact boundaryLegs_subset_biUnion _ _

private lemma mlSrcScope_biUnion {m : ℕ} (len : Fin m → ℕ) (cut : ∀ i : Fin m, Fin (len i + 1)) :
    (mlSrcScope len cut).biUnion (multiLongThetaInc len) =
      Finset.univ.biUnion fun i =>
        (Finset.univ.filter (fun t : Fin (len i + 1) => t.val ≤ (cut i).val)).image
          (fun t => (⟨i, t⟩ : MultiLongLeg len)) := by
  ext ⟨i, t⟩
  simp only [mlSrcScope, Finset.biUnion_insert, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (hSrc | ⟨e, ⟨j, he⟩, hle⟩)
    · simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft] at hSrc
      rcases hSrc with ⟨j, hj⟩
      have hji : j = i := congrArg Sigma.fst hj; subst hji
      have htEq : (0 : Fin (len j + 1)) = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hj); subst htEq
      exact ⟨j, 0, Nat.zero_le _, rfl⟩
    · rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      rcases (Finset.mem_filter.mp hk).2 with ⟨_, hkb⟩
      simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
      rcases hle with hE | hE
      · have hij : i = j := congrArg Sigma.fst hE; subst hij
        have htEq : t = k.castSucc := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
        exact ⟨i, k.castSucc, by simp; omega, rfl⟩
      · have hij : i = j := congrArg Sigma.fst hE; subst hij
        have htEq : t = k.succ := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
        exact ⟨i, k.succ, by simp; omega, rfl⟩
  · rintro ⟨j, t', hle, hEq⟩
    have hji : j = i := congrArg Sigma.fst hEq; subst hji
    have htEq : t' = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
    by_cases ht0 : t'.val = 0
    · left; refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      simp only [mlLeft]; congr 1; exact Fin.ext ht0.symm
    · right
      refine ⟨MultiLongSite.arm j ⟨t'.val - 1, by have := (cut j).isLt; omega⟩,
        ⟨j, Finset.mem_image.mpr ⟨⟨t'.val - 1, by have := (cut j).isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by dsimp; omega⟩, rfl⟩⟩, ?_⟩
      simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton]
      right; congr 1; exact Fin.ext (by simp; omega)

private lemma mlSnkScope_biUnion {m : ℕ} (len : Fin m → ℕ) (cut : ∀ i : Fin m, Fin (len i + 1)) :
    (mlSnkScope len cut).biUnion (multiLongThetaInc len) =
      Finset.univ.biUnion fun i =>
        (Finset.univ.filter (fun t : Fin (len i + 1) => (cut i).val ≤ t.val)).image
          (fun t => (⟨i, t⟩ : MultiLongLeg len)) := by
  ext ⟨i, t⟩
  simp only [mlSnkScope, Finset.biUnion_insert, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (hSnk | ⟨e, ⟨j, he⟩, hle⟩)
    · simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlRight] at hSnk
      rcases hSnk with ⟨j, hj⟩
      have hji : j = i := congrArg Sigma.fst hj; subst hji
      have htEq : Fin.last (len j) = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hj); subst htEq
      exact ⟨j, Fin.last (len j), by simp; exact Nat.le_of_lt_succ (cut j).isLt, rfl⟩
    · rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      rcases (Finset.mem_filter.mp hk).2 with ⟨hka, _⟩
      simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
      rcases hle with hE | hE
      · have hij : i = j := congrArg Sigma.fst hE; subst hij
        have htEq : t = k.castSucc := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
        exact ⟨i, k.castSucc, by simp; omega, rfl⟩
      · have hij : i = j := congrArg Sigma.fst hE; subst hij
        have htEq : t = k.succ := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
        exact ⟨i, k.succ, by simp; omega, rfl⟩
  · rintro ⟨j, t', hge, hEq⟩
    have hji : j = i := congrArg Sigma.fst hEq; subst hji
    have htEq : t' = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
    by_cases htEnd : t'.val = len j
    · left; refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      simp only [mlRight]; congr 1; exact Fin.ext htEnd.symm
    · right
      refine ⟨MultiLongSite.arm j ⟨t'.val, by have := t'.isLt; omega⟩,
        ⟨j, Finset.mem_image.mpr ⟨⟨t'.val, by have := t'.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, by have := t'.isLt; dsimp; omega⟩, rfl⟩⟩,
        by simp [multiLongThetaInc]⟩

private lemma mlSrcScope_boundary {m : ℕ} (len : Fin m → ℕ) (_hlen : ∀ i, 1 ≤ len i)
    (cut : ∀ i : Fin m, Fin (len i + 1)) :
    boundaryLegs (multiLongThetaInc len) (mlSrcScope len cut) = mlCutBdry len cut := by
  ext ⟨i, t⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, mlCutBdry, Finset.mem_image]
  constructor
  · rintro ⟨⟨eIn, heIn, hIn⟩, ⟨eOut, heOut, hOut⟩⟩
    have hle : t.val ≤ (cut i).val := by
      have hm : (⟨i, t⟩ : MultiLongLeg len) ∈ (mlSrcScope len cut).biUnion (multiLongThetaInc len) :=
        Finset.mem_biUnion.mpr ⟨eIn, heIn, hIn⟩
      rw [mlSrcScope_biUnion] at hm
      rcases Finset.mem_biUnion.mp hm with ⟨j, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨t', ht', hE⟩
      have hji : j = i := congrArg Sigma.fst hE; subst hji
      have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE
      dsimp only at hval
      have := (Finset.mem_filter.mp ht').2; omega
    have hge : (cut i).val ≤ t.val := by
      cases eOut with
      | src => exact absurd (Finset.mem_insert_self MultiLongSite.src _) heOut
      | snk =>
        simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlRight] at hOut
        rcases hOut with ⟨j, hj⟩
        have hji : j = i := congrArg Sigma.fst hj; subst hji
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hj
        simp at hval; have := (cut j).isLt; omega
      | arm j k =>
        simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hOut
        have hkGe : (cut j).val ≤ k.val := by
          by_contra hlt; push Not at hlt
          exact heOut (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hlt⟩, rfl⟩⟩))
        rcases hOut with hE | hE
        · have hij : i = j := congrArg Sigma.fst hE; subst hij
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp at hval; omega
        · have hij : i = j := congrArg Sigma.fst hE; subst hij
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp at hval; omega
    exact ⟨i, by congr 1; exact Fin.ext (le_antisymm hge hle)⟩
  · rintro ⟨j, hEq⟩
    have hji : j = i := congrArg Sigma.fst hEq; subst hji
    have htEq : cut j = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
    refine ⟨?_, ?_⟩
    · have hm : (⟨j, cut j⟩ : MultiLongLeg len) ∈ (mlSrcScope len cut).biUnion (multiLongThetaInc len) := by
        rw [mlSrcScope_biUnion]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨cut j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
      exact Finset.mem_biUnion.mp hm
    · by_cases hEnd : (cut j).val = len j
      · refine ⟨.snk, ?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [mlRight]; exact Fin.ext hEnd.symm⟩⟩
        simp [mlSrcScope, mlIntervalScope]
      · refine ⟨.arm j ⟨(cut j).val, by have := (cut j).isLt; omega⟩, ?_, by simp [multiLongThetaInc]⟩
        simp only [mlSrcScope, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
          mlIntervalScope, Finset.mem_image, Finset.mem_filter, not_or, not_exists, not_and]
        exact ⟨(by intro h; cases h), fun _ _ hk hEq => by cases hEq; dsimp at hk; omega⟩

private lemma mlSnkScope_boundary {m : ℕ} (len : Fin m → ℕ) (_hlen : ∀ i, 1 ≤ len i)
    (cut : ∀ i : Fin m, Fin (len i + 1)) :
    boundaryLegs (multiLongThetaInc len) (mlSnkScope len cut) = mlCutBdry len cut := by
  ext ⟨i, t⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, mlCutBdry, Finset.mem_image]
  constructor
  · rintro ⟨⟨eIn, heIn, hIn⟩, ⟨eOut, heOut, hOut⟩⟩
    have hge : (cut i).val ≤ t.val := by
      have hm : (⟨i, t⟩ : MultiLongLeg len) ∈ (mlSnkScope len cut).biUnion (multiLongThetaInc len) :=
        Finset.mem_biUnion.mpr ⟨eIn, heIn, hIn⟩
      rw [mlSnkScope_biUnion] at hm
      rcases Finset.mem_biUnion.mp hm with ⟨j, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨t', ht', hE⟩
      have hji : j = i := congrArg Sigma.fst hE; subst hji
      have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE
      dsimp only at hval
      have := (Finset.mem_filter.mp ht').2; omega
    have hle : t.val ≤ (cut i).val := by
      cases eOut with
      | snk => exact absurd (Finset.mem_insert_self MultiLongSite.snk _) heOut
      | src =>
        simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft] at hOut
        rcases hOut with ⟨j, hj⟩
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hj; simp at hval; omega
      | arm j k =>
        simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hOut
        have hkLt : k.val < (cut j).val := by
          by_contra hge'; push Not at hge'
          exact heOut (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge', k.isLt⟩, rfl⟩⟩))
        rcases hOut with hE | hE
        · have hij : i = j := congrArg Sigma.fst hE; subst hij
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp at hval; omega
        · have hij : i = j := congrArg Sigma.fst hE; subst hij
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp at hval; omega
    exact ⟨i, by congr 1; exact Fin.ext (le_antisymm hge hle)⟩
  · rintro ⟨j, hEq⟩
    have hji : j = i := congrArg Sigma.fst hEq; subst hji
    have htEq : cut j = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
    refine ⟨?_, ?_⟩
    · have hm : (⟨j, cut j⟩ : MultiLongLeg len) ∈ (mlSnkScope len cut).biUnion (multiLongThetaInc len) := by
        rw [mlSnkScope_biUnion]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨cut j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
      exact Finset.mem_biUnion.mp hm
    · by_cases h0 : (cut j).val = 0
      · refine ⟨.src, ?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [mlLeft]; exact Fin.ext h0.symm⟩⟩
        simp [mlSnkScope, mlIntervalScope]
      · refine ⟨.arm j ⟨(cut j).val - 1, by have := (cut j).isLt; omega⟩, ?_, ?_⟩
        · simp only [mlSnkScope, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
            mlIntervalScope, Finset.mem_image, Finset.mem_filter, not_or, not_exists, not_and]
          exact ⟨(by intro h; cases h), fun _ _ hk hEq => by cases hEq; dsimp at hk; omega⟩
        · simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton]
          right; congr 1; exact Fin.ext (by simp; omega)

private lemma mlSrcScope_bdry_sub {m : ℕ} (len : Fin m → ℕ) (hlen : ∀ i, 1 ≤ len i)
    (cut : ∀ i : Fin m, Fin (len i + 1)) :
    mlCutBdry len cut ⊆ (mlSrcScope len cut).biUnion (multiLongThetaInc len) := by
  rw [← mlSrcScope_boundary len hlen cut]; exact boundaryLegs_subset_biUnion _ _

private lemma mlSnkScope_bdry_sub {m : ℕ} (len : Fin m → ℕ) (hlen : ∀ i, 1 ≤ len i)
    (cut : ∀ i : Fin m, Fin (len i + 1)) :
    mlCutBdry len cut ⊆ (mlSnkScope len cut).biUnion (multiLongThetaInc len) := by
  rw [← mlSnkScope_boundary len hlen cut]; exact boundaryLegs_subset_biUnion _ _

/-- Mixed-color path segment expression `W_i(w)[a..b)` on `{mlWire i a, mlWire i b}`. -/
noncomputable def mlSegExpr {m : ℕ} (len : Fin m → ℕ) (i : Fin m) (w : Fin (len i) → Bool)
    (a b : ℕ) (hab : a < b) (hb : b ≤ len i) :
    TNExpr (multiLongThetaInc len) {mlWire len i a (by omega), mlWire len i b hb} :=
  let col : MultiLongSite len → Bool := fun e =>
    match e with | .arm j k => if h : j = i then w (h ▸ k) else false | _ => false
  .cast (Finset.sdiff_sdiff_eq_self (mlInterval_bdry_sub len i hab hb))
    (.sumOut ((mlIntervalScope len i a b).biUnion (multiLongThetaInc len) \
        {mlWire len i a (by omega), mlWire len i b hb})
      (finsetProdExprMixed (multiLongThetaInc len) (mlIntervalScope len i a b) col))

private lemma mlSegExpr_congr {m : ℕ} {len : Fin m → ℕ}
    {Prem : Finset (Finset (MultiLongSite len) × Finset (MultiLongLeg len))}
    (i : Fin m) {w₁ w₂ : Fin (len i) → Bool} {a b : ℕ} (hab : a < b) (hb : b ≤ len i)
    (hw : ∀ k : Fin (len i), a ≤ k.val → k.val < b → w₁ k = w₂ k) :
    GenInvTNEq (multiLongThetaInc len) Prem
      (mlSegExpr len i w₁ a b hab hb) (mlSegExpr len i w₂ a b hab hb) := by
  unfold mlSegExpr
  refine .cast_congr _ (.sumOut_congr _ (finsetProdExprMixed_congr fun e he => ?_))
  rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
  rcases (Finset.mem_filter.mp hk).2 with ⟨hka, hkb⟩
  simp only [↓reduceDIte]
  exact hw k hka hkb

private lemma mlSegExpr_const {m : ℕ} {len : Fin m → ℕ}
    {Prem : Finset (Finset (MultiLongSite len) × Finset (MultiLongLeg len))}
    (i : Fin m) (c : Bool) {a b : ℕ} (hab : a < b) (hb : b ≤ len i) :
    GenInvTNEq (multiLongThetaInc len) Prem
      (mlSegExpr len i (fun _ => c) a b hab hb)
      (subExpr (multiLongThetaInc len) (mlIntervalScope len i a b)
        {mlWire len i a (by omega), mlWire len i b hb} (mlInterval_bdry_sub len i hab hb) c) := by
  unfold mlSegExpr subExpr
  refine .cast_congr _ (.sumOut_congr _ ?_)
  exact (finsetProdExprMixed_congr fun e he => by
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩; simp).trans (finsetProdExprMixed_const _ c)

/-- Splitting a path segment `[a, b)` at an interior cut `a < c < b` via Fubini! -/
private lemma mlSegExpr_split {m : ℕ} {len : Fin m → ℕ}
    {Prem : Finset (Finset (MultiLongSite len) × Finset (MultiLongLeg len))}
    (i : Fin m) (w : Fin (len i) → Bool) {a c b : ℕ}
    (hac : a < c) (hcb : c < b) (hb : b ≤ len i) :
    GenInvTNEq (multiLongThetaInc len) Prem
      (mlSegExpr len i w a b (lt_trans hac hcb) hb)
      (.cast (by
        ext ⟨j, t⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlWire]
        constructor
        · rintro ⟨h1 | h2, hne⟩
          · rcases h1 with h | h; exact Or.inl h; exact absurd h hne
          · rcases h2 with h | h; exact absurd h hne; exact Or.inr h
        · rintro (h | h)
          · refine ⟨Or.inl (Or.inl h), fun hC => ?_⟩
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h.symm.trans hC); simp at hval; omega
          · refine ⟨Or.inr (Or.inr h), fun hC => ?_⟩
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h.symm.trans hC); simp at hval; omega)
        (.sumOut {mlWire len i c (by omega)}
          (.mul (mlSegExpr len i w a c hac (by omega)) (mlSegExpr len i w c b hcb hb)))) := by
  let col : MultiLongSite len → Bool := fun e =>
    match e with | .arm j k => if h : j = i then w (h ▸ k) else false | _ => false
  let A1 := mlIntervalScope len i a c
  let A2 := mlIntervalScope len i c b
  let A12 := mlIntervalScope len i a b
  let O1 : Finset (MultiLongLeg len) := {mlWire len i a (by omega), mlWire len i c (by omega)}
  let O2 : Finset (MultiLongLeg len) := {mlWire len i c (by omega), mlWire len i b hb}
  let O12 : Finset (MultiLongLeg len) := {mlWire len i a (by omega), mlWire len i b hb}
  let W1 := A1.biUnion (multiLongThetaInc len) \ O1
  let W2 := A2.biUnion (multiLongThetaInc len) \ O2
  have hUnion : A1 ∪ A2 = A12 := by
    ext e; simp only [A1, A2, A12, mlIntervalScope, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨k, ⟨h1, by omega⟩, rfl⟩
      · exact ⟨k, ⟨by omega, h2⟩, rfl⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      by_cases hkc : k.val < c
      · exact Or.inl ⟨k, ⟨h1, hkc⟩, rfl⟩
      · exact Or.inr ⟨k, ⟨by omega, h2⟩, rfl⟩
  have hDisjA : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k2, hk2, hEq⟩
    cases hEq
    have := (Finset.mem_filter.mp hk1).2.2; have := (Finset.mem_filter.mp hk2).2.1; omega
  have hDisj12 : Disjoint (A1.biUnion (multiLongThetaInc len)) W2 := by
    rw [Finset.disjoint_left]; intro l h1 h2
    rcases Finset.mem_sdiff.mp h2 with ⟨h2in, h2notO⟩
    rw [mlInterval_biUnion len i hac (by omega)] at h1
    rw [mlInterval_biUnion len i hcb hb] at h2in
    rcases Finset.mem_image.mp h1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp h2in with ⟨t2, ht2, hEq⟩
    have ht12 : t2 = t1 := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst ht12
    have h1b := (Finset.mem_filter.mp ht1).2.2
    have h2a := (Finset.mem_filter.mp ht2).2.1
    have htEq : t2 = ⟨c, by omega⟩ := Fin.ext (le_antisymm h1b h2a)
    exact h2notO (by rw [htEq]; simp [O2, mlWire])
  have hDisj21 : Disjoint (A2.biUnion (multiLongThetaInc len)) W1 := by
    rw [Finset.disjoint_left]; intro l h2 h1
    rcases Finset.mem_sdiff.mp h1 with ⟨h1in, h1notO⟩
    rw [mlInterval_biUnion len i hac (by omega)] at h1in
    rw [mlInterval_biUnion len i hcb hb] at h2
    rcases Finset.mem_image.mp h1in with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t2, ht2, hEq⟩
    have ht12 : t2 = t1 := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst ht12
    have h1b := (Finset.mem_filter.mp ht1).2.2
    have h2a := (Finset.mem_filter.mp ht2).2.1
    have htEq : t2 = ⟨c, by omega⟩ := Fin.ext (le_antisymm h1b h2a)
    exact h1notO (by rw [htEq]; simp [O1, mlWire])
  have hFP : GenInvTNEq (multiLongThetaInc len) Prem
      (.mul (finsetProdExprMixed (multiLongThetaInc len) A1 col)
        (finsetProdExprMixed (multiLongThetaInc len) A2 col))
      (.cast (by rw [← hUnion, Finset.union_biUnion])
        (finsetProdExprMixed (multiLongThetaInc len) A12 col)) := by
    have hPerm : (A1.toList ++ A2.toList).Perm A12.toList := by
      refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
      · rw [List.nodup_append]
        refine ⟨Finset.nodup_toList A1, Finset.nodup_toList A2, fun x hx y hy hEq => ?_⟩
        exact Finset.disjoint_left.mp hDisjA (Finset.mem_toList.mp hx) (hEq ▸ Finset.mem_toList.mp hy)
      · rw [← hUnion]; simp [List.mem_append, Finset.mem_toList]
    unfold finsetProdExprMixed
    have p2 := GenInvTNEq.cast_move_right _ (listProdExprMixed_append (inc := multiLongThetaInc len) (Prem := Prem) col A1.toList A2.toList).symm
    have p3 := listProdExprMixed_perm (inc := multiLongThetaInc len) (Prem := Prem) col hPerm
    exact ((((GenInvTNEq.mul_cast_left _ (listProdExprMixed (multiLongThetaInc len) col A1.toList) _).trans
      (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
      (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
  unfold mlSegExpr
  have s1 : GenInvTNEq (multiLongThetaInc len) Prem
      (.mul (.cast (Finset.sdiff_sdiff_eq_self (mlInterval_bdry_sub len i hac (by omega)))
          (.sumOut W1 (finsetProdExprMixed (multiLongThetaInc len) A1 col)))
        (.cast (Finset.sdiff_sdiff_eq_self (mlInterval_bdry_sub len i hcb hb))
          (.sumOut W2 (finsetProdExprMixed (multiLongThetaInc len) A2 col))))
      (.cast _ (.mul (.sumOut W1 (finsetProdExprMixed (multiLongThetaInc len) A1 col))
        (.sumOut W2 (finsetProdExprMixed (multiLongThetaInc len) A2 col)))) :=
    ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)
  have s2 := mul_sumOut_push_right (inc := multiLongThetaInc len) (Prem := Prem) W1
    (Finset.disjoint_of_subset_left Finset.sdiff_subset hDisj21)
    (finsetProdExprMixed (multiLongThetaInc len) A1 col) (.sumOut W2 (finsetProdExprMixed (multiLongThetaInc len) A2 col))
  have s3 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) W2 hDisj12
    (finsetProdExprMixed (multiLongThetaInc len) A1 col) (finsetProdExprMixed (multiLongThetaInc len) A2 col)
  have s4 := (GenInvTNEq.sumOut_congr W1 (s3.trans (.cast_congr _ (.sumOut_congr W2 hFP)))).trans
    ((GenInvTNEq.sumOut_congr W1 (.cast_congr _ (.sumOut_cast _ W2 _))).trans
      ((GenInvTNEq.sumOut_congr W1 (.cast_cast _ _ _)).trans (.sumOut_cast _ W1 _)))
  have s5 := GenInvTNEq.sumOut_sumOut (inc := multiLongThetaInc len) (Prem := Prem) W2 W1
    (finsetProdExprMixed (multiLongThetaInc len) A12 col)
  have hWall : (W2 ∪ W1) ∪ {mlWire len i c (by omega)} = A12.biUnion (multiLongThetaInc len) \ O12 := by
    ext ⟨j, t⟩
    simp only [W1, W2, A1, A2, A12, O1, O2, O12, Finset.mem_union, Finset.mem_sdiff,
      mlInterval_biUnion len i hac (by omega), mlInterval_biUnion len i hcb hb,
      mlInterval_biUnion len i (lt_trans hac hcb) hb, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, mlWire]
    constructor
    · rintro ((⟨⟨t', ⟨h1, h2⟩, hE⟩, hnot⟩ | ⟨⟨t', ⟨h1, h2⟩, hE⟩, hnot⟩) | hE)
      · have hij : i = j := congrArg Sigma.fst hE; subst hij
        have htEq : t' = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
        refine ⟨⟨t', ⟨by omega, h2⟩, rfl⟩, ?_⟩
        rintro (hA | hB)
        · have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hA; simp at hval; omega
        · exact hnot (Or.inr hB)
      · have hij : i = j := congrArg Sigma.fst hE; subst hij
        have htEq : t' = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
        refine ⟨⟨t', ⟨h1, by omega⟩, rfl⟩, ?_⟩
        rintro (hA | hB)
        · exact hnot (Or.inl hA)
        · have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hB; simp at hval; omega
      · have hji : j = i := congrArg Sigma.fst hE; subst hji
        have htEq : t = ⟨c, by omega⟩ := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
        refine ⟨⟨⟨c, by omega⟩, ⟨le_of_lt hac, le_of_lt hcb⟩, rfl⟩, ?_⟩
        rintro (hA | hB) <;> (have := congrArg (fun p : MultiLongLeg len => p.2.val) ‹_›; simp at this; omega)
    · rintro ⟨⟨t', ⟨h1, h2⟩, hE⟩, hnot⟩
      have hij : i = j := congrArg Sigma.fst hE; subst hij
      have htEq : t' = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
      by_cases htc : t'.val = c
      · right; congr 1; exact Fin.ext htc
      · by_cases hlt : t'.val < c
        · left; right; refine ⟨⟨t', ⟨h1, by omega⟩, rfl⟩, ?_⟩
          rintro (hA | hC); · exact hnot (Or.inl hA)
          · exact htc (by simpa using congrArg (fun p : MultiLongLeg len => p.2.val) hC)
        · left; left; refine ⟨⟨t', ⟨by omega, h2⟩, rfl⟩, ?_⟩
          rintro (hC | hB); · exact htc (by simpa using congrArg (fun p : MultiLongLeg len => p.2.val) hC)
          · exact hnot (Or.inr hB)
  have hMidCast : A12.biUnion (multiLongThetaInc len) \ ((W2 ∪ W1) ∪ {mlWire len i c (by omega)}) =
      ({mlWire len i a (by omega), mlWire len i c (by omega)} ∪
        {mlWire len i c (by omega), mlWire len i b hb}) \ {mlWire len i c (by omega)} := by
    rw [hWall, Finset.sdiff_sdiff_eq_self (mlInterval_bdry_sub len i (lt_trans hac hcb) hb)]
    ext ⟨j, t⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlWire]
    constructor
    · rintro (h | h)
      · refine ⟨Or.inl (Or.inl h), fun hC => ?_⟩
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h.symm.trans hC); simp at hval; omega
      · refine ⟨Or.inr (Or.inr h), fun hC => ?_⟩
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h.symm.trans hC); simp at hval; omega
    · rintro ⟨h1 | h2, hne⟩
      · rcases h1 with h | h; exact Or.inl h; exact absurd h hne
      · rcases h2 with h | h; exact absurd h hne; exact Or.inr h
  have hMid : GenInvTNEq (multiLongThetaInc len) Prem
      (.sumOut {mlWire len i c (by omega)}
        (.mul (.cast (Finset.sdiff_sdiff_eq_self (mlInterval_bdry_sub len i hac (by omega)))
            (.sumOut W1 (finsetProdExprMixed (multiLongThetaInc len) A1 col)))
          (.cast (Finset.sdiff_sdiff_eq_self (mlInterval_bdry_sub len i hcb hb))
            (.sumOut W2 (finsetProdExprMixed (multiLongThetaInc len) A2 col)))))
      (.cast hMidCast (.sumOut ((W2 ∪ W1) ∪ {mlWire len i c (by omega)})
        (finsetProdExprMixed (multiLongThetaInc len) A12 col))) := by
    exact (((GenInvTNEq.sumOut_congr _ (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
      ((GenInvTNEq.cast_congr _ (s4.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans
        (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.sumOut_cast _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _)))
  exact ((GenInvTNEq.cast_congr _ hMid).trans (.cast_cast _ _ _)).trans
    (sumOut_cast_set hWall _ (Finset.sdiff_sdiff_eq_self (mlInterval_bdry_sub len i (lt_trans hac hcb) hb)) _) |>.symm

/-- **`historyArm_openRect` (`16a-prefix-syntax.md`):**
Single-arm open rectangular expression on `{mlLeft len i, mlRight len i}` for source color `c`,
anchor cut `s_i`, and history representative `(b_i, w_i)`. -/
noncomputable def historyArm_openRect {m : ℕ} {len : Fin m → ℕ} (P : PrefixAnchoredTheta len)
    (i : Fin m) (c : Bool) (h : ArmHist len i) :
    TNExpr (multiLongThetaInc len) {mlLeft len i, mlRight len i} :=
  if hs : 0 < (P.anchor i).val then
    let R : Finset (MultiLongLeg len) := {mlLeft len i}
    let C : Finset (MultiLongLeg len) := {⟨i, P.anchor i⟩}
    let S₁ : Finset (MultiLongLeg len) := {mlLeft len i}
    let S₂ : Finset (MultiLongLeg len) := {mlRight len i}
    have hRC : Disjoint R C := by
      rw [Finset.disjoint_singleton]; intro hEq
      have := congrArg (fun p : MultiLongLeg len => p.2.val) hEq; simp [mlLeft] at this; omega
    have hRS₂ : Disjoint R S₂ := by
      rw [Finset.disjoint_singleton]; intro hEq
      have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hEq
      have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
    have hPairC : ({mlWire len i 0 (Nat.zero_le _), mlWire len i (P.anchor i).val (Nat.le_of_lt_succ (P.anchor i).isLt)} : Finset (MultiLongLeg len)) = R ∪ C := by
      ext l; simp [R, C, mlLeft, mlWire]
    have hPairR : ({mlWire len i 0 (Nat.zero_le _), mlWire len i (len i) le_rfl} : Finset (MultiLongLeg len)) = R ∪ S₂ := by
      ext l; simp [R, S₂, mlLeft, mlRight, mlWire, Fin.last]
    have hOut : S₁ ∪ S₂ = {mlLeft len i, mlRight len i} := by ext l; simp [S₁, S₂]
    .cast hOut (.genInvContr hRC hRC hRS₂ hRS₂
      (.cast hPairC (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
      (.cast hPairC (mlSegExpr len i (fun _ => h.1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
      (.cast hPairR (mlSegExpr len i h.2 0 (len i) (P.hlen i) le_rfl)))
  else
    .cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
      (mlSegExpr len i h.2 0 (len i) (P.hlen i) le_rfl)

/-- Full multi-long-arm scalar state with source color `c`, sink color `k`, and per-arm expressions `armE`. -/
noncomputable def mlStateExpr {m : ℕ} (len : Fin m → ℕ) (c k : Bool)
    (armE : ∀ i : Fin m, TNExpr (multiLongThetaInc len) {mlLeft len i, mlRight len i}) :
    TNExpr (multiLongThetaInc len) ∅ :=
  .cast (by ext l; simp)
    (.sumOut (Finset.univ : Finset (MultiLongLeg len))
      (.mul (.factor .src c)
        (.mul (.factor .snk k)
          (exprListProd (fun i => {mlLeft len i, mlRight len i}) armE (List.finRange m)))))

/-- **`properSuffix_pull_right` (`16a-prefix-syntax.md`):**
For an arm `i` with `0 < (P.anchor i).val` and an interior cut `0 < r < len i`, pulls the
suffix `mlSegExpr i w r (len i)` out of the right flank of `historyArm_openRect`, leaving a
shortened rectangular arm on `{mlLeft i, mlWire i r}` contracted with the suffix on `mlWire i r`! -/
theorem properSuffix_pull_right {m : ℕ} {len : Fin m → ℕ}
    {Prem : Finset (Finset (MultiLongSite len) × Finset (MultiLongLeg len))}
    (P : PrefixAnchoredTheta len) (i : Fin m) (hs : 0 < (P.anchor i).val)
    (c : Bool) (h : ArmHist len i) {r : ℕ} (hrPos : 0 < r) (hrLt : r < len i) :
    let R : Finset (MultiLongLeg len) := {mlLeft len i}
    let C : Finset (MultiLongLeg len) := {⟨i, P.anchor i⟩}
    let S₂' : Finset (MultiLongLeg len) := {mlWire len i r (le_of_lt hrLt)}
    have hRC : Disjoint R C := by
      rw [Finset.disjoint_singleton]; intro hEq
      have := congrArg (fun p : MultiLongLeg len => p.2.val) hEq; simp [mlLeft] at this; omega
    have hRS₂' : Disjoint R S₂' := by
      rw [Finset.disjoint_singleton]; intro hEq
      have := congrArg (fun p : MultiLongLeg len => p.2.val) hEq; simp [mlLeft, mlWire] at this; omega
    GenInvTNEq (multiLongThetaInc len) Prem
      (historyArm_openRect P i c h)
      (.cast (by
        ext ⟨j, t⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          R, S₂', mlLeft, mlRight, mlWire, Fin.last]
        constructor
        · rintro ⟨(hL | hR) | (hR' | hE), hne⟩
          · exact Or.inl hL
          · exact absurd hR hne
          · exact absurd hR' hne
          · exact Or.inr hE
        · rintro (hL | hE)
          · refine ⟨Or.inl (Or.inl hL), fun hC => ?_⟩
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (hL.symm.trans hC); simp at hval; omega
          · refine ⟨Or.inr (Or.inr hE), fun hC => ?_⟩
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (hE.symm.trans hC); simp at hval; omega)
        (.sumOut {mlWire len i r (le_of_lt hrLt)}
          (.mul
            (.genInvContr hRC hRC hRS₂' hRS₂'
              (.cast (by ext l; simp [R, C, mlLeft, mlWire])
                (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [R, C, mlLeft, mlWire])
                (mlSegExpr len i (fun _ => h.1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [R, S₂', mlLeft, mlWire])
                (mlSegExpr len i h.2 0 r hrPos (le_of_lt hrLt))))
            (mlSegExpr len i h.2 r (len i) hrLt le_rfl)))) := by
  intro R C S₂' hRC hRS₂'
  unfold historyArm_openRect
  simp only [hs, ↓reduceDIte]
  have hDisjR : Disjoint R {mlWire len i r (le_of_lt hrLt), mlWire len i (len i) le_rfl} := by
    rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> (intro hEq; have := congrArg (fun p : MultiLongLeg len => p.2.val) hEq; simp [mlLeft, mlWire] at this; omega)
  have hDisjW : Disjoint ({mlWire len i r (le_of_lt hrLt)} : Finset (MultiLongLeg len)) R := by
    rw [Finset.disjoint_singleton]; intro hEq
    have := congrArg (fun p : MultiLongLeg len => p.2.val) hEq; simp [mlLeft, mlWire] at this; omega
  have hMulR := GenInvTNEq.genInv_mul_right (inc := multiLongThetaInc len) (Prem := Prem)
    hRC hRC hRS₂' hRS₂' hDisjR hDisjR
    (.cast (by ext l; simp [R, C, mlLeft, mlWire])
      (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
    (.cast (by ext l; simp [R, C, mlLeft, mlWire])
      (mlSegExpr len i (fun _ => h.1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
    (.cast (by ext l; simp [R, S₂', mlLeft, mlWire])
      (mlSegExpr len i h.2 0 r hrPos (le_of_lt hrLt)))
    (mlSegExpr len i h.2 r (len i) hrLt le_rfl)
  have hSumR := GenInvTNEq.genInv_sumOut_right (inc := multiLongThetaInc len) (Prem := Prem)
    hRC hRC (Finset.disjoint_union_right.mpr ⟨hRS₂', hDisjR⟩) (Finset.disjoint_union_right.mpr ⟨hRS₂', hDisjR⟩)
    {mlWire len i r (le_of_lt hrLt)} hDisjW hDisjW
    (.cast (by ext l; simp [R, C, mlLeft, mlWire])
      (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
    (.cast (by ext l; simp [R, C, mlLeft, mlWire])
      (mlSegExpr len i (fun _ => h.1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
    (.cast (Finset.union_assoc _ _ _)
      (.mul (.cast (by ext l; simp [R, S₂', mlLeft, mlWire])
          (mlSegExpr len i h.2 0 r hrPos (le_of_lt hrLt)))
        (mlSegExpr len i h.2 r (len i) hrLt le_rfl)))
  have hS2Eq : (S₂' ∪ {mlWire len i r (le_of_lt hrLt), mlWire len i (len i) le_rfl}) \ {mlWire len i r (le_of_lt hrLt)} =
      {mlRight len i} := by
    ext ⟨j, t⟩
    simp only [S₂', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mlWire, mlRight, Fin.last]
    constructor
    · rintro ⟨h1 | (h2 | h3), hne⟩
      · exact absurd h1 hne
      · exact absurd h2 hne
      · exact h3
    · intro hE
      have hji : j = i := congrArg Sigma.fst hE; subst hji
      have htEq : t = ⟨len j, Nat.lt_succ_self _⟩ := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
      refine ⟨Or.inr (Or.inr rfl), fun hC => ?_⟩
      have := congrArg (fun p : MultiLongLeg len => p.2.val) hC; simp at this; omega
  have hRS₂ : Disjoint R {mlRight len i} := by
    rw [Finset.disjoint_singleton]; intro hEq
    have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hEq
    have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
  have hRS₂Old : Disjoint R ((S₂' ∪ {mlWire len i r (le_of_lt hrLt), mlWire len i (len i) le_rfl}) \ {mlWire len i r (le_of_lt hrLt)}) :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨hRS₂', hDisjR⟩)
  let flankExpr : TNExpr (multiLongThetaInc len)
      (R ∪ (S₂' ∪ {mlWire len i r (le_of_lt hrLt), mlWire len i (len i) le_rfl}) \ {mlWire len i r (le_of_lt hrLt)}) :=
    .cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hDisjW.symm])
      (.sumOut {mlWire len i r (le_of_lt hrLt)}
        (.cast (Finset.union_assoc R S₂' {mlWire len i r (le_of_lt hrLt), mlWire len i (len i) le_rfl})
          (.mul (.cast (by ext l; simp [R, S₂', mlLeft, mlWire])
              (mlSegExpr len i h.2 0 r hrPos (le_of_lt hrLt)))
            (mlSegExpr len i h.2 r (len i) hrLt le_rfl))))
  have hCastS2 := genInvContr_cast_S2 (inc := multiLongThetaInc len) (Prem := Prem) hS2Eq
    hRC hRC hRS₂Old hRS₂Old hRS₂ hRS₂
    (by rw [hS2Eq]; exact Finset.singleton_union _ _) (Finset.singleton_union _ _)
    (.cast (by ext l; simp [R, C, mlLeft, mlWire])
      (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
    (.cast (by ext l; simp [R, C, mlLeft, mlWire])
      (mlSegExpr len i (fun _ => h.1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
    flankExpr
  have hArg : GenInvTNEq (multiLongThetaInc len) Prem
      (.cast (by rw [hS2Eq]) flankExpr)
      (.cast (by ext l; simp [R, mlLeft, mlRight, mlWire, Fin.last])
        (mlSegExpr len i h.2 0 (len i) (P.hlen i) le_rfl)) := by
    have a1 : GenInvTNEq (multiLongThetaInc len) Prem
        (.sumOut {mlWire len i r (le_of_lt hrLt)}
          (.cast (Finset.union_assoc R S₂' {mlWire len i r (le_of_lt hrLt), mlWire len i (len i) le_rfl})
            (.mul (.cast (by ext l; simp [R, S₂', mlLeft, mlWire])
                (mlSegExpr len i h.2 0 r hrPos (le_of_lt hrLt)))
              (mlSegExpr len i h.2 r (len i) hrLt le_rfl))))
        (.cast (by
            ext l; simp only [R, S₂', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlLeft, mlWire]
            tauto)
          (.sumOut {mlWire len i r (le_of_lt hrLt)}
            (.mul (mlSegExpr len i h.2 0 r hrPos (le_of_lt hrLt))
              (mlSegExpr len i h.2 r (len i) hrLt le_rfl)))) :=
      ((GenInvTNEq.sumOut_cast _ _ _).trans
        (.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.mul_cast_left _ _ _)).trans (.sumOut_cast _ _ _)))).trans
        (.cast_cast _ _ _)
    have a2 := (mlSegExpr_split (Prem := Prem) i h.2 hrPos hrLt le_rfl).symm
    dsimp only [flankExpr]
    exact ((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ a1).trans (.cast_cast _ _ _))).trans
      ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ a2))
  exact ((((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hMulR).trans
      ((GenInvTNEq.sumOut_cast _ _ _).trans ((GenInvTNEq.cast_congr _ hSumR).trans (.cast_cast _ _ _))))).trans
    (.cast_cast _ _ _)).trans (hCastS2.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) hArg))))).symm

private def mlBdryOf {m : ℕ} (len : Fin m → ℕ) (cut : ∀ i : Fin m, Fin (len i + 1))
    (S : Finset (Fin m)) : Finset (MultiLongLeg len) :=
  Finset.univ.image (fun i : Fin m => if i ∈ S then mlRight len i else ⟨i, cut i⟩)

private noncomputable def mlLeftNest {m : ℕ} (len : Fin m → ℕ) (hlen : ∀ i, 1 ≤ len i)
    (cut : ∀ i : Fin m, Fin (len i + 1)) (bBody : Fin m → Bool)
    (wFull : ∀ i : Fin m, Fin (len i) → Bool) :
    ∀ (l : List (Fin m)), l.Nodup → (∀ i ∈ l, 0 < (cut i).val) →
      TNExpr (multiLongThetaInc len) (mlCutBdry len cut) →
      TNExpr (multiLongThetaInc len) (mlBdryOf len cut l.toFinset)
  | [], _, _, base => .cast (by ext x; simp [mlBdryOf, mlCutBdry]) base
  | i :: rest, hndL, hPosL, base =>
    have hiPos : 0 < (cut i).val := hPosL i (List.mem_cons_self ..)
    have hndR : rest.Nodup := (List.nodup_cons.mp hndL).2
    have hiNotR : i ∉ rest := (List.nodup_cons.mp hndL).1
    let inner := mlLeftNest len hlen cut bBody wFull rest hndR (fun x hx => hPosL x (List.mem_cons_of_mem i hx)) base
    let R : Finset (MultiLongLeg len) := {mlLeft len i}
    let C : Finset (MultiLongLeg len) := {⟨i, cut i⟩}
    let S₁ : Finset (MultiLongLeg len) := mlBdryOf len cut rest.toFinset \ C
    let S₂ : Finset (MultiLongLeg len) := {mlRight len i}
    have hRC : Disjoint R C := by
      rw [Finset.disjoint_singleton]; intro hE
      have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
    have hS₁C : Disjoint S₁ C := by simp [S₁, C]
    have hRS₂ : Disjoint R S₂ := by
      rw [Finset.disjoint_singleton]; intro hE
      have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := hlen i; simp [mlLeft, mlRight] at hval; omega
    have h12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_singleton_right]
      intro hm
      rcases Finset.mem_sdiff.mp hm with ⟨hmB, hmNotC⟩
      rcases Finset.mem_image.mp hmB with ⟨j, _, hjEq⟩
      by_cases hji : j = i
      · subst hji
        have hjNot : j ∉ rest.toFinset := by simpa using hiNotR
        simp only [hjNot, ↓reduceIte] at hjEq
        exact hmNotC (Finset.mem_singleton.mpr hjEq.symm)
      · split_ifs at hjEq <;> (have := congrArg Sigma.fst hjEq; exact hji this)
    have hIn1 : mlBdryOf len cut rest.toFinset = S₁ ∪ C := by
      ext l; simp only [S₁, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hl : l = ⟨i, cut i⟩
      · subst hl
        simp only [or_true, iff_true, mlBdryOf, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, by simp [hiNotR]⟩
      · simp [hl]
    have hOut : S₁ ∪ S₂ = mlBdryOf len cut (i :: rest).toFinset := by
      ext ⟨j, t⟩
      simp only [S₁, S₂, C, mlBdryOf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, List.toFinset_cons, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji
        have hjNot : j ∉ rest.toFinset := by simpa using hiNotR
        constructor
        · rintro (⟨⟨x, hxEq⟩, hne⟩ | hEq)
          · by_cases hxj : x = j
            · subst hxj; simp only [hjNot, ↓reduceIte] at hxEq; exact absurd hxEq.symm hne
            · exfalso; split_ifs at hxEq <;> exact hxj (congrArg Sigma.fst hxEq)
          · exact ⟨j, by simp [hEq]⟩
        · rintro ⟨x, hxEq⟩
          by_cases hxj : x = j
          · subst hxj; simp only [true_or, ↓reduceIte] at hxEq; exact Or.inr hxEq.symm
          · exfalso; split_ifs at hxEq <;> exact hxj (congrArg Sigma.fst hxEq)
      · constructor
        · rintro (⟨⟨x, hxEq⟩, _⟩ | hEq)
          · by_cases hxj : x = j
            · subst hxj; exact ⟨x, by simpa [hji, List.mem_toFinset] using hxEq⟩
            · exfalso; split_ifs at hxEq <;> exact hxj (congrArg Sigma.fst hxEq)
          · exfalso; exact hji (congrArg Sigma.fst hEq)
        · rintro ⟨x, hxEq⟩
          by_cases hxj : x = j
          · subst hxj; left
            refine ⟨⟨x, by simpa [hji] using hxEq⟩, fun hC => hji (congrArg Sigma.fst hC)⟩
          · exfalso; split_ifs at hxEq <;> exact hxj (congrArg Sigma.fst hxEq)
    .cast hOut (.genInvContr hRC hS₁C hRS₂ h12
      (.cast hIn1 inner)
      (.cast (by ext l; simp [R, C, mlLeft, mlWire])
        (mlSegExpr len i (fun _ => bBody i) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
      (.cast (by ext l; simp [R, S₂, mlLeft, mlRight, mlWire, Fin.last])
        (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl)))

set_option maxHeartbeats 800000 in
/-- General source-cut recoloring with arbitrary decorations on `ds ⊆ {i | 0 < (cut i).val}`
(`sourceMinPrefix_swap_decorated`, `16a-prefix-syntax.md`):
given `(mlSrcScope len cut, mlCutBdry len cut) ∈ Prem`, swaps the source hub `.src` and all
prefix blocks `[0, cut i)` from `c₁` to `c₂`, where every `i ∈ ds` is a rectangular sandwich
`P_i^c J_{P_i^{b_i}} W_i` on `{mlLeft i, mlRight i}` and every `i ∉ ds` has an arbitrary tail
`tail_i` outside `[0, cut i)`! -/
theorem sourceMinPrefix_swap_decorated {m : ℕ} {len : Fin m → ℕ}
    {Prem : Finset (Finset (MultiLongSite len) × Finset (MultiLongLeg len))}
    (hlen : ∀ i, 1 ≤ len i)
    (cut : ∀ i : Fin m, Fin (len i + 1))
    (hPremCut : (mlSrcScope len cut, mlCutBdry len cut) ∈ Prem)
    (ds : List (Fin m)) (hnd : ds.Nodup) (hPos : ∀ i ∈ ds, 0 < (cut i).val)
    (c₁ c₂ k : Bool)
    (bBody : Fin m → Bool) (wFull : ∀ i : Fin m, Fin (len i) → Bool)
    (arm₁ arm₂ : ∀ i : Fin m, TNExpr (multiLongThetaInc len) {mlLeft len i, mlRight len i})
    -- On `i ∈ ds`: `arm₁ i` / `arm₂ i` is the rectangular sandwich `P_i^{c} J_{P_i^{b_i}} W_i`
    (hOnDs : ∀ (i : Fin m) (hi : i ∈ ds),
      let hiPos := hPos i hi
      let hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, cut i⟩} := by
        rw [Finset.disjoint_singleton]; intro hE
        have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
      let hRS : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlRight len i} := by
        rw [Finset.disjoint_singleton]; intro hE
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := hlen i; simp [mlLeft, mlRight] at hval; omega
      GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i)
        (.cast (by ext l; simp) (.genInvContr hRC hRC hRS hRS
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c₁) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => bBody i) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
          (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl)))) ∧
      GenInvTNEq (multiLongThetaInc len) Prem (arm₂ i)
        (.cast (by ext l; simp) (.genInvContr hRC hRC hRS hRS
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c₂) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => bBody i) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
          (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl)))))
    -- On `i ∉ ds`: if `cut i = 0`, `arm₁ i = arm₂ i`; if `0 < cut i < len i`, `arm_b i` splits at `cut i` into monochrome prefix `c_b` + shared tail; if `cut i = len i`, `arm_b i` is monochrome `c_b`!
    (hOffDs : ∀ i ∉ ds,
      ((cut i).val = 0 ∧ GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i) (arm₂ i)) ∨
      (∃ (hiPos : 0 < (cut i).val) (hiLt : (cut i).val < len i)
         (tail : TNExpr (multiLongThetaInc len) {⟨i, cut i⟩, mlRight len i}),
         GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i)
           (.cast (by
             ext ⟨j, t⟩; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlLeft, mlRight, mlWire, Fin.last]
             constructor
             · rintro ⟨(h1 | h2) | (h3 | h4), hne⟩
               · exact Or.inl h1
               · exact absurd h2 hne
               · exact absurd h3 hne
               · exact Or.inr h4
             · rintro (h1 | h4)
               · refine ⟨Or.inl (Or.inl h1), fun hC => ?_⟩
                 have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h1.symm.trans hC); simp at hval; omega
               · refine ⟨Or.inr (Or.inr h4), fun hC => ?_⟩
                 have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h4.symm.trans hC); simp at hval; omega)
             (.sumOut {⟨i, cut i⟩} (.mul (mlSegExpr len i (fun _ => c₁) 0 (cut i).val hiPos (le_of_lt hiLt)) tail))) ∧
         GenInvTNEq (multiLongThetaInc len) Prem (arm₂ i)
           (.cast (by
             ext ⟨j, t⟩; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlLeft, mlRight, mlWire, Fin.last]
             constructor
             · rintro ⟨(h1 | h2) | (h3 | h4), hne⟩
               · exact Or.inl h1
               · exact absurd h2 hne
               · exact absurd h3 hne
               · exact Or.inr h4
             · rintro (h1 | h4)
               · refine ⟨Or.inl (Or.inl h1), fun hC => ?_⟩
                 have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h1.symm.trans hC); simp at hval; omega
               · refine ⟨Or.inr (Or.inr h4), fun hC => ?_⟩
                 have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h4.symm.trans hC); simp at hval; omega)
             (.sumOut {⟨i, cut i⟩} (.mul (mlSegExpr len i (fun _ => c₂) 0 (cut i).val hiPos (le_of_lt hiLt)) tail)))) ∨
      (∃ (_ : (cut i).val = len i),
         GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i)
           (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => c₁) 0 (len i) (hlen i) le_rfl)) ∧
         GenInvTNEq (multiLongThetaInc len) Prem (arm₂ i)
           (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => c₂) 0 (len i) (hlen i) le_rfl)))) :
    GenInvTNEq (multiLongThetaInc len) Prem
      (mlStateExpr len c₁ k arm₁) (mlStateExpr len c₂ k arm₂) := by
  classical
  -- Step 1: Use `mlBdryOf` and `mlLeftNest` (replacing `⟨i, cut i⟩` by `mlRight i` for `i ∈ ds`)!
  let bdryOf := mlBdryOf len cut
  let nest := mlLeftNest len hlen cut bBody wFull
  -- Step 2: Congruence of `nest`
  have hNestCongr : ∀ (l : List (Fin m)) (hndL : l.Nodup) (hPosL : ∀ i ∈ l, 0 < (cut i).val)
      {e₁ e₂ : TNExpr (multiLongThetaInc len) (mlCutBdry len cut)},
      GenInvTNEq (multiLongThetaInc len) Prem e₁ e₂ →
      GenInvTNEq (multiLongThetaInc len) Prem (nest l hndL hPosL e₁) (nest l hndL hPosL e₂) := by
    intro l; induction l with
    | nil => intro _ _ _ _ h; dsimp only [nest, mlLeftNest]; exact .cast_congr _ h
    | cons i rest ih =>
      intro hndL hPosL _ _ h
      dsimp only [nest, mlLeftNest]
      exact .cast_congr _ (.genInv_congr _ _ _ _
        (.cast_congr _ (ih _ _ h)) (.refl _) (.refl _))
  -- Step 3: For each `c ∈ {c₁, c₂}`, identify `mlStateExpr len c k arm_c` with contracting `nest ds (subExpr (mlSrcScope len cut) ... c)` against `.snk` and the off-`ds` tails!
  -- Define the open prefix factor on `i` for `i ∈ l` (decorated `P_i^c J_{P_i^{b_i}} W_i`) vs `i ∉ l` (plain prefix `P_i^c` when `cut i > 0`, or empty when `cut i = 0`):
  let prefLegs (l : List (Fin m)) (i : Fin m) : Finset (MultiLongLeg len) :=
    if i ∈ l then {mlLeft len i, mlRight len i}
    else if 0 < (cut i).val then {mlLeft len i, ⟨i, cut i⟩}
    else ∅
  let prefExpr (l : List (Fin m)) (c : Bool) (i : Fin m) : TNExpr (multiLongThetaInc len) (prefLegs l i) :=
    if hi : i ∈ l then
      if hP : 0 < (cut i).val then
        let hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, cut i⟩} := by
          rw [Finset.disjoint_singleton]; intro hE
          have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
        let hRS : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlRight len i} := by
          rw [Finset.disjoint_singleton]; intro hE
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := hlen i; simp [mlLeft, mlRight] at hval; omega
        .cast (by simp [prefLegs, hi]) (.genInvContr hRC hRC hRS hRS
          (.cast (by ext x; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (cut i).val hP (Nat.le_of_lt_succ (cut i).isLt)))
          (.cast (by ext x; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => bBody i) 0 (cut i).val hP (Nat.le_of_lt_succ (cut i).isLt)))
          (.cast (by ext x; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl)))
      else
        .cast (by simp [prefLegs, hi, mlLeft, mlRight, mlWire, Fin.last])
          (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl)
    else if hP : 0 < (cut i).val then
      .cast (by simp only [prefLegs, hi, hP, ↓reduceIte]; ext x; simp [mlLeft, mlWire])
        (mlSegExpr len i (fun _ => c) 0 (cut i).val hP (Nat.le_of_lt_succ (cut i).isLt))
    else
      .cast (by simp only [prefLegs, hi, hP, ↓reduceIte]) .one
  let Wleft : Finset (MultiLongLeg len) :=
    (Finset.univ.filter (fun i : Fin m => 0 < (cut i).val)).image (mlLeft len)
  -- Key pull-through lemma (exact analogue of `axisDecor_leftPull`):
  have hLeftPull : ∀ (l : List (Fin m)) (hndL : l.Nodup) (hPosL : ∀ i ∈ l, 0 < (cut i).val) (c : Bool),
      GenInvTNEq (multiLongThetaInc len) Prem
        (nest l hndL hPosL (subExpr (multiLongThetaInc len) (mlSrcScope len cut) (mlCutBdry len cut)
          (mlSrcScope_bdry_sub len hlen cut) c))
        (.cast (by
          ext ⟨j, t⟩
          simp only [Finset.mem_sdiff, Finset.mem_union, multiLongThetaInc, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset, List.mem_finRange,
            Wleft, Finset.mem_filter, mlBdryOf, mlLeft, mlRight, prefLegs]
          by_cases hjl : j ∈ l
          · have hjPos : 0 < (cut j).val := hPosL j hjl
            constructor
            · rintro ⟨(⟨x, hx⟩ | ⟨x, hx⟩), hnot⟩
              · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
                exact absurd ⟨x, hjPos, hx⟩ hnot
              · by_cases hxj : x = j
                · subst hxj
                  simp only [hjl, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hL | hR
                  · exact absurd hL (fun h => hnot ⟨x, hjPos, h.symm⟩)
                  · exact ⟨x, by simp [hjl, hR]⟩
                · exfalso
                  split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
                  all_goals rcases hx with hE | hE <;> exact hxj (congrArg Sigma.fst hE).symm
            · rintro ⟨x, hx⟩
              by_cases hxj : x = j
              · subst hxj; simp only [hjl, ↓reduceIte] at hx
                refine ⟨Or.inr ⟨x, by simp [hjl, hx]⟩, fun ⟨y, _, hy⟩ => ?_⟩
                have hEq : (⟨x, Fin.last (len x)⟩ : MultiLongLeg len) = ⟨y, 0⟩ := hx.trans hy.symm
                have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hEq
                have := hlen x; simp at hval; omega
              · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
          · by_cases hjPos : 0 < (cut j).val
            · constructor
              · rintro ⟨(⟨x, hx⟩ | ⟨x, hx⟩), hnot⟩
                · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
                  exact absurd ⟨x, hjPos, hx⟩ hnot
                · by_cases hxj : x = j
                  · subst hxj
                    simp only [hjl, hjPos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with hL | hC
                    · exact absurd hL (fun h => hnot ⟨x, hjPos, h.symm⟩)
                    · exact ⟨x, by simp [hjl, hC]⟩
                  · exfalso
                    split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
                    all_goals rcases hx with hE | hE <;> exact hxj (congrArg Sigma.fst hE).symm
              · rintro ⟨x, hx⟩
                by_cases hxj : x = j
                · subst hxj; simp only [hjl, ↓reduceIte] at hx
                  refine ⟨Or.inr ⟨x, by simp [hjl, hjPos, hx]⟩, fun ⟨y, _, hy⟩ => ?_⟩
                  have hEq : (⟨x, cut x⟩ : MultiLongLeg len) = ⟨y, 0⟩ := hx.trans hy.symm
                  have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hEq
                  dsimp only at hval; rw [Fin.val_zero] at hval; omega
                · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
            · have hj0 : cut j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
              constructor
              · rintro ⟨(⟨x, hx⟩ | ⟨x, hx⟩), _⟩
                · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
                  exact ⟨x, by simp [hjl, hj0, hx]⟩
                · exfalso
                  by_cases hxj : x = j
                  · subst hxj; simp [hjl, hjPos] at hx
                  · split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
                    all_goals rcases hx with hE | hE <;> exact hxj (congrArg Sigma.fst hE).symm
              · rintro ⟨x, hx⟩
                by_cases hxj : x = j
                · subst hxj; simp only [hjl, ↓reduceIte, hj0] at hx
                  refine ⟨Or.inl ⟨x, hx⟩, fun ⟨y, hyPos, hy⟩ => ?_⟩
                  have : y = x := congrArg Sigma.fst (hy.trans hx.symm)
                  subst this; exact hjPos hyPos
                · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx))
          (.sumOut Wleft
            (.mul (.factor .src c) (exprListProd (prefLegs l) (prefExpr l c) (List.finRange m))))) := by
    intro l; induction l with
    | nil =>
      intro _ _ c
      dsimp only [nest, mlLeftNest]
      -- Expand `subExpr (mlSrcScope len cut)` into `sumOut Wleft (.mul (.factor .src c) (exprListProd ...))`!
      have hListMerge : ∀ (ls : List (Fin m)), ls.Nodup →
          GenInvTNEq (multiLongThetaInc len) Prem
            (exprListProd (prefLegs []) (prefExpr [] c) ls)
            (.cast (by
              ext ⟨j, t⟩
              simp only [Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset, prefLegs,
                List.not_mem_nil, ↓reduceIte]
              constructor
              · rintro ⟨⟨e, ⟨x, hx, hex⟩, hle⟩, hnot⟩
                rcases Finset.mem_image.mp hex with ⟨k, hk, rfl⟩
                have hxPos : 0 < (cut x).val := by have := (Finset.mem_filter.mp hk).2.2; omega
                refine ⟨x, hx, ?_⟩
                simp only [hxPos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
                by_contra hNeither; push Not at hNeither
                apply hnot
                refine ⟨x, hx, ⟨MultiLongSite.arm x k, hex, hle⟩, fun hOr => ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hOr
                rcases hOr with h0 | hC
                · exact hNeither.1 h0
                · exact hNeither.2 hC
              · rintro ⟨x, hx, hIn⟩
                by_cases hxPos : 0 < (cut x).val
                · simp only [hxPos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hIn
                  have hSub := mlInterval_bdry_sub len x hxPos (Nat.le_of_lt_succ (cut x).isLt)
                  have hInB : (⟨j, t⟩ : MultiLongLeg len) ∈ (mlIntervalScope len x 0 (cut x).val).biUnion (multiLongThetaInc len) :=
                    hSub (by simp only [Finset.mem_insert, Finset.mem_singleton, mlLeft, mlWire] at hIn ⊢; exact hIn)
                  rcases Finset.mem_biUnion.mp hInB with ⟨e, he, hle⟩
                  refine ⟨⟨e, ⟨x, hx, he⟩, hle⟩, ?_⟩
                  rintro ⟨y, _, ⟨e', he', hle'⟩, hyNot⟩
                  rcases Finset.mem_image.mp he' with ⟨k', _, rfl⟩
                  have hjy : j = y := by
                    simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle'
                    rcases hle' with h | h <;> exact congrArg Sigma.fst h
                  have hjx : j = x := by
                    rcases hIn with h0 | hC; exact congrArg Sigma.fst h0; exact congrArg Sigma.fst hC
                  have hyx : y = x := hjy.symm.trans hjx
                  subst hyx
                  apply hyNot
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact hIn
                · simp [hxPos] at hIn)
              (.sumOut (ls.toFinset.biUnion fun x =>
                  (mlIntervalScope len x 0 (cut x).val).biUnion (multiLongThetaInc len) \
                    {mlLeft len x, ⟨x, cut x⟩})
                (finsetProdExpr (multiLongThetaInc len)
                  (ls.toFinset.biUnion fun x => mlIntervalScope len x 0 (cut x).val) c))) := by
        intro ls; induction ls with
        | nil =>
          intro _
          dsimp only [exprListProd]
          have hFP : GenInvTNEq (multiLongThetaInc len) Prem
              (finsetProdExpr (multiLongThetaInc len) (∅ : Finset (MultiLongSite len)) c)
              (.cast (by simp) .one) := by
            unfold finsetProdExpr
            have hPerm : (∅ : Finset (MultiLongSite len)).toList.Perm [] := by rw [Finset.toList_empty]
            have h1 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := Prem) c hPerm
            dsimp only [listProdExpr] at h1
            exact ((GenInvTNEq.cast_congr _ h1).trans (.cast_congr _ (.cast_cast _ _ _))).trans (.cast_cast _ _ _)
          have hS := ((GenInvTNEq.sumOut_congr (∅ : Finset (MultiLongLeg len)) hFP).trans
            (.sumOut_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ (.sumOut_empty _)).trans (.cast_cast _ _ _))
          have hAux : ∀ (S₁ S₂ : Finset (MultiLongSite len)) (hS1 : S₁ = S₂)
              (W₁ W₂ : Finset (MultiLongLeg len)) (hW1 : W₁ = W₂),
              GenInvTNEq (multiLongThetaInc len) Prem
                (.sumOut W₁ (finsetProdExpr (multiLongThetaInc len) S₁ c))
                (.cast (by rw [hS1, hW1]) (.sumOut W₂ (finsetProdExpr (multiLongThetaInc len) S₂ c))) := by
            intro _ _ hS1 _ _ hW1; subst hS1; subst hW1; exact (GenInvTNEq.cast_rfl _).symm
          exact (((GenInvTNEq.cast_congr _ (hAux _ ∅ (by simp) _ ∅ (by simp))).trans
            (.cast_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ hS).trans (.cast_cast _ _ _))).symm
        | cons a es ih =>
          intro hndEs
          rw [List.nodup_cons] at hndEs
          have ih' := ih hndEs.2
          let Aa := mlIntervalScope len a 0 (cut a).val
          let Aes := es.toFinset.biUnion fun x => mlIntervalScope len x 0 (cut x).val
          let Wa := Aa.biUnion (multiLongThetaInc len) \ {mlLeft len a, ⟨a, cut a⟩}
          let Wes := es.toFinset.biUnion fun x =>
            (mlIntervalScope len x 0 (cut x).val).biUnion (multiLongThetaInc len) \ {mlLeft len x, ⟨x, cut x⟩}
          have hDisjA : Disjoint Aa Aes := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_biUnion.mp h2 with ⟨x, hx, h2'⟩
            rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩
            cases hEq; exact hndEs.1 (List.mem_toFinset.mp hx)
          have hDisjL : Disjoint (Aa.biUnion (multiLongThetaInc len)) (Aes.biUnion (multiLongThetaInc len)) := by
            rw [Finset.disjoint_left]; intro ⟨j, t⟩ h1 h2
            rcases Finset.mem_biUnion.mp h1 with ⟨e1, he1, hl1⟩
            rcases Finset.mem_image.mp he1 with ⟨k1, _, rfl⟩
            have hj1 : j = a := by
              simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl1
              rcases hl1 with h | h <;> exact congrArg Sigma.fst h
            rcases Finset.mem_biUnion.mp h2 with ⟨e2, he2, hl2⟩
            rcases Finset.mem_biUnion.mp he2 with ⟨x, hx, he2'⟩
            rcases Finset.mem_image.mp he2' with ⟨k2, _, rfl⟩
            have hj2 : j = x := by
              simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl2
              rcases hl2 with h | h <;> exact congrArg Sigma.fst h
            exact hndEs.1 (hj1 ▸ hj2 ▸ List.mem_toFinset.mp hx)
          have hFPmerge : GenInvTNEq (multiLongThetaInc len) Prem
              (.mul (finsetProdExpr (multiLongThetaInc len) Aa c) (finsetProdExpr (multiLongThetaInc len) Aes c))
              (.cast (by
                have hU : (a :: es).toFinset.biUnion (fun x => mlIntervalScope len x 0 (cut x).val) = Aa ∪ Aes := by
                  simp [Aa, Aes, Finset.biUnion_insert]
                rw [hU, Finset.union_biUnion])
                (finsetProdExpr (multiLongThetaInc len)
                  ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x 0 (cut x).val) c)) := by
            have hPerm : (Aa.toList ++ Aes.toList).Perm
                ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x 0 (cut x).val).toList := by
              refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
              · rw [List.nodup_append]
                refine ⟨Finset.nodup_toList Aa, Finset.nodup_toList Aes, fun x hx y hy hEq => ?_⟩
                exact Finset.disjoint_left.mp hDisjA (Finset.mem_toList.mp hx) (hEq ▸ Finset.mem_toList.mp hy)
              · simp [Aa, Aes, List.mem_append, Finset.mem_toList, Finset.mem_biUnion]
            unfold finsetProdExpr
            have p2 : GenInvTNEq (multiLongThetaInc len) Prem
                (.mul (listProdExpr (multiLongThetaInc len) c Aa.toList) (listProdExpr (multiLongThetaInc len) c Aes.toList))
                (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
                  (listProdExpr (multiLongThetaInc len) c (Aa.toList ++ Aes.toList))) := by
              have m1 := GenInvTNEq.mul_congr
                (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := Prem) c Aa.toList).symm
                (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := Prem) c Aes.toList).symm
              have m2 := GenInvTNEq.cast_move_right _ (listProdExprMixed_append (inc := multiLongThetaInc len) (Prem := Prem) (fun _ => c) Aa.toList Aes.toList).symm
              exact m1.trans (m2.trans (.cast_congr _ (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := Prem) c _)))
            have p3 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := Prem) c hPerm
            exact ((((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)).trans
              ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
                (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
          -- Express `prefExpr [] c a` as `.cast _ (.sumOut Wa (finsetProdExpr Aa c))`!
          have hHead : GenInvTNEq (multiLongThetaInc len) Prem
              (prefExpr [] c a)
              (.cast (by
                by_cases haP : 0 < (cut a).val
                · have hsub := mlInterval_bdry_sub len a haP (Nat.le_of_lt_succ (cut a).isLt)
                  simp only [prefLegs, List.not_mem_nil, ↓reduceIte, haP, Wa, Aa]
                  simpa [mlLeft, mlWire] using Finset.sdiff_sdiff_eq_self hsub
                · have ha0 : (cut a).val = 0 := by omega
                  have hAaEmp : Aa = ∅ := by
                    ext e; simp only [Aa, mlIntervalScope, Finset.mem_image, Finset.mem_filter,
                      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
                    intro k hk _; omega
                  simp only [prefLegs, List.not_mem_nil, haP, ↓reduceIte, Wa, hAaEmp, Finset.biUnion_empty, Finset.empty_sdiff])
                (.sumOut Wa (finsetProdExpr (multiLongThetaInc len) Aa c))) := by
            by_cases haP : 0 < (cut a).val
            · dsimp only [prefExpr]
              simp only [List.not_mem_nil, ↓reduceDIte, haP]
              have hC := mlSegExpr_const (Prem := Prem) a c haP (Nat.le_of_lt_succ (cut a).isLt)
              unfold subExpr at hC
              exact ((GenInvTNEq.cast_congr _ hC).trans (.cast_cast _ _ _)).trans
                (sumOut_cast_set (by simp [Wa, Aa, mlLeft, mlWire]) _ _ _)
            · have ha0 : (cut a).val = 0 := by omega
              have hAaEmp : Aa = ∅ := by
                ext e; simp only [Aa, mlIntervalScope, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
                intro k hk _; omega
              dsimp only [prefExpr]
              simp only [List.not_mem_nil, ↓reduceDIte, haP]
              have hFP : GenInvTNEq (multiLongThetaInc len) Prem
                  (finsetProdExpr (multiLongThetaInc len) Aa c) (.cast (by simp [hAaEmp]) .one) := by
                have hSub : ∀ (S : Finset (MultiLongSite len)) (hS : S = ∅),
                    GenInvTNEq (multiLongThetaInc len) Prem (finsetProdExpr (multiLongThetaInc len) S c)
                      (.cast (by simp [hS]) .one) := by
                  intro S hS; subst hS; unfold finsetProdExpr
                  have hPerm : (∅ : Finset (MultiLongSite len)).toList.Perm [] := by rw [Finset.toList_empty]
                  have h1 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := Prem) c hPerm
                  dsimp only [listProdExpr] at h1
                  exact ((GenInvTNEq.cast_congr _ h1).trans (.cast_congr _ (.cast_cast _ _ _))).trans (.cast_cast _ _ _)
                exact hSub Aa hAaEmp
              have hCast0 : (∅ : Finset (MultiLongLeg len)) \ ∅ = Aa.biUnion (multiLongThetaInc len) \ Wa := by
                simp [Wa, hAaEmp]
              have hS := ((GenInvTNEq.sumOut_congr Wa hFP).trans (.sumOut_cast _ Wa _)).trans
                (sumOut_cast_set (by simp [Wa, hAaEmp]) _ hCast0 _) |>.trans
                ((GenInvTNEq.cast_congr hCast0 (.sumOut_empty _)).trans (.cast_cast _ _ _))
              exact ((GenInvTNEq.cast_congr _ hS).trans (.cast_cast _ _ _)).symm
          have hWesSub : Wes ⊆ Aes.biUnion (multiLongThetaInc len) := by
            intro l hl; rcases Finset.mem_biUnion.mp hl with ⟨x, hx, hxl⟩
            rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxl).1 with ⟨e, he, hle⟩
            exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨x, hx, he⟩, hle⟩
          have hDisjWaAes : Disjoint (Aes.biUnion (multiLongThetaInc len)) Wa :=
            Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjL.symm
          have hDisjAaWes : Disjoint (Aa.biUnion (multiLongThetaInc len)) Wes :=
            Finset.disjoint_of_subset_right hWesSub hDisjL
          dsimp only [exprListProd]
          have s1 := ((GenInvTNEq.mul_congr hHead ih').trans
            ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
          have s2 := mul_sumOut_push_right (inc := multiLongThetaInc len) (Prem := Prem) Wa
            (Finset.disjoint_of_subset_left Finset.sdiff_subset hDisjWaAes)
            (finsetProdExpr (multiLongThetaInc len) Aa c) (.sumOut Wes (finsetProdExpr (multiLongThetaInc len) Aes c))
          have s3 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) Wes hDisjAaWes
            (finsetProdExpr (multiLongThetaInc len) Aa c) (finsetProdExpr (multiLongThetaInc len) Aes c)
          have s4 := (GenInvTNEq.sumOut_congr Wa (s3.trans (.cast_congr _ (.sumOut_congr Wes hFPmerge)))).trans
            ((GenInvTNEq.sumOut_congr Wa (.cast_congr _ (.sumOut_cast _ Wes _))).trans
              ((GenInvTNEq.sumOut_congr Wa (.cast_cast _ _ _)).trans (.sumOut_cast _ Wa _)))
          have s5 := GenInvTNEq.sumOut_sumOut (inc := multiLongThetaInc len) (Prem := Prem) Wes Wa
            (finsetProdExpr (multiLongThetaInc len) ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x 0 (cut x).val) c)
          have hWmerge : Wes ∪ Wa = (a :: es).toFinset.biUnion fun x =>
              (mlIntervalScope len x 0 (cut x).val).biUnion (multiLongThetaInc len) \ {mlLeft len x, ⟨x, cut x⟩} := by
            rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm]
          exact ((GenInvTNEq.cast_congr _ (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
            ((GenInvTNEq.cast_congr _ (s4.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans
              (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)).trans
            (sumOut_cast_set hWmerge _ _ _)
      -- Now multiply `.factor .src c` with `hListMerge (List.finRange m)` and sum out `Wleft`!
      have hLM := hListMerge (List.finRange m) (List.nodup_finRange m)
      let Aall := Finset.univ.biUnion fun x : Fin m => mlIntervalScope len x 0 (cut x).val
      let Wint := Finset.univ.biUnion fun x : Fin m =>
        (mlIntervalScope len x 0 (cut x).val).biUnion (multiLongThetaInc len) \ {mlLeft len x, ⟨x, cut x⟩}
      have hDisjSrcWint : Disjoint (multiLongThetaInc len .src) Wint := by
        rw [Finset.disjoint_left]; intro l hSrc hW
        simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hSrc
        rcases hSrc with ⟨i, rfl⟩
        rcases Finset.mem_biUnion.mp hW with ⟨x, _, hx⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxIn, hxNot⟩
        rcases Finset.mem_biUnion.mp hxIn with ⟨e, he, hle⟩
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        have hix : i = x := by
          simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
          rcases hle with h | h <;> exact (congrArg Sigma.fst h)
        subst hix; exact hxNot (Finset.mem_insert_self _ _)
      have hSrcNotMem : (.src : MultiLongSite len) ∉ Aall := by
        simp [Aall, mlIntervalScope]
      have hFPsrc : GenInvTNEq (multiLongThetaInc len) Prem
          (.mul (.factor .src c) (finsetProdExpr (multiLongThetaInc len) Aall c))
          (.cast (by simp [mlSrcScope, Aall, Finset.biUnion_insert])
            (finsetProdExpr (multiLongThetaInc len) (mlSrcScope len cut) c)) := by
        have hPerm : (.src :: Aall.toList).Perm (mlSrcScope len cut).toList := by
          refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
          · rw [List.nodup_cons]; exact ⟨by simp [hSrcNotMem], Finset.nodup_toList Aall⟩
          · simp [mlSrcScope, Aall, Finset.mem_toList]
        unfold finsetProdExpr
        have p1 := GenInvTNEq.mul_cast_right (inc := multiLongThetaInc len) (Prem := Prem)
          (by rw [Finset.toList_toFinset]) (.factor .src c) (listProdExpr (multiLongThetaInc len) c Aall.toList)
        have p2 : GenInvTNEq (multiLongThetaInc len) Prem
            (.mul (.factor .src c) (listProdExpr (multiLongThetaInc len) c Aall.toList))
            (.cast (by ext v; simp [Finset.mem_biUnion]) (listProdExpr (multiLongThetaInc len) c (.src :: Aall.toList))) := by
          dsimp only [listProdExpr]; exact (GenInvTNEq.cast_inv _ _).symm
        have p3 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := Prem) c hPerm
        exact (p1.trans ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
          (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
      have hWtot : Wint ∪ Wleft = (mlSrcScope len cut).biUnion (multiLongThetaInc len) \ mlCutBdry len cut := by
        ext ⟨j, t⟩
        simp only [Wint, Wleft, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, mlSrcScope_biUnion, mlCutBdry, mlLeft]
        constructor
        · rintro (⟨x, hxIn, hxNot⟩ | ⟨x, hxPos, hEq⟩)
          · rcases hxIn with ⟨e, he, hle⟩
            rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
            have hkb := (Finset.mem_filter.mp hk).2.2
            have hjx : j = x := by
              simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
              rcases hle with h | h <;> exact congrArg Sigma.fst h
            subst hjx
            refine ⟨⟨j, t, ?_, rfl⟩, fun ⟨y, hy⟩ => ?_⟩
            · simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
              rcases hle with h | h <;> (have hval := congrArg (fun p : MultiLongLeg len => p.2.val) h; simp at hval; omega)
            · have hyj : y = j := congrArg Sigma.fst hy; subst hyj
              have htEq : cut y = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hy); subst htEq
              exact hxNot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
          · have hxj : x = j := congrArg Sigma.fst hEq; subst hxj
            have htEq : (0 : Fin (len x + 1)) = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
            refine ⟨⟨x, 0, Nat.zero_le _, rfl⟩, fun ⟨y, hy⟩ => ?_⟩
            have hyx : y = x := congrArg Sigma.fst hy; subst hyx
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hy
            dsimp only at hval; rw [Fin.val_zero] at hval; omega
        · rintro ⟨⟨x, t', hle, hE⟩, hnot⟩
          have hxj : x = j := congrArg Sigma.fst hE; subst hxj
          have htEq : t' = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
          have hlt : t'.val < (cut x).val := by
            have hne : t' ≠ cut x := fun h => hnot ⟨x, by rw [h]⟩
            have : t'.val ≠ (cut x).val := fun h => hne (Fin.ext h)
            omega
          by_cases ht0 : t'.val = 0
          · right; exact ⟨x, by omega, by congr 1; exact Fin.ext ht0.symm⟩
          · left
            refine ⟨x, ?_, ?_⟩
            · rw [← Finset.mem_biUnion, mlInterval_biUnion len x (by omega) (Nat.le_of_lt_succ (cut x).isLt)]
              exact Finset.mem_image.mpr ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, le_of_lt hlt⟩, rfl⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => ht0 (congrArg (fun p : MultiLongLeg len => p.2.val) h),
                     fun h => hnot ⟨x, h.symm⟩⟩
      have hFinRange : (List.finRange m).toFinset = Finset.univ := by ext x; simp
      have hAux : ∀ (U₁ U₂ : Finset (Fin m)) (hU : U₁ = U₂),
          GenInvTNEq (multiLongThetaInc len) Prem
            (.sumOut (U₁.biUnion fun x => (mlIntervalScope len x 0 (cut x).val).biUnion (multiLongThetaInc len) \ {mlLeft len x, ⟨x, cut x⟩})
              (finsetProdExpr (multiLongThetaInc len) (U₁.biUnion fun x => mlIntervalScope len x 0 (cut x).val) c))
            (.cast (by rw [hU])
              (.sumOut (U₂.biUnion fun x => (mlIntervalScope len x 0 (cut x).val).biUnion (multiLongThetaInc len) \ {mlLeft len x, ⟨x, cut x⟩})
                (finsetProdExpr (multiLongThetaInc len) (U₂.biUnion fun x => mlIntervalScope len x 0 (cut x).val) c))) := by
        intro _ _ hU; subst hU; exact (GenInvTNEq.cast_rfl _).symm
      have hLMeq := hLM.trans ((GenInvTNEq.cast_congr _ (hAux _ Finset.univ hFinRange)).trans (.cast_cast _ _ _))
      have s1 := (GenInvTNEq.mul_congr (.refl (.factor (MultiLongSite.src) c)) hLMeq).trans (.mul_cast_right _ _ _)
      have s2 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) Wint hDisjSrcWint
        (.factor (MultiLongSite.src) c) (finsetProdExpr (multiLongThetaInc len) Aall c)
      have s3 := (GenInvTNEq.sumOut_congr Wleft (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
        (.cast_congr _ ((GenInvTNEq.sumOut_congr Wint hFPsrc).trans (.sumOut_cast _ Wint _))))).trans
        ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))))).trans (.sumOut_cast _ Wleft _)
      have s4 := GenInvTNEq.sumOut_sumOut (inc := multiLongThetaInc len) (Prem := Prem) Wint Wleft
        (finsetProdExpr (multiLongThetaInc len) (mlSrcScope len cut) c)
      unfold subExpr
      exact (GenInvTNEq.cast_cast _ _ _).trans
        ((((GenInvTNEq.cast_congr _ (s3.trans ((GenInvTNEq.cast_congr _ s4).trans (.cast_cast _ _ _)))).trans
          (.cast_cast _ _ _)).trans (sumOut_cast_set hWtot _ _ _)).symm)
    | cons i rest ih =>
      intro hndL hPosL c
      rw [List.nodup_cons] at hndL
      have hiPos : 0 < (cut i).val := hPosL i (List.mem_cons_self ..)
      have hPosRest : ∀ x ∈ rest, 0 < (cut x).val := fun x hx => hPosL x (List.mem_cons_of_mem i hx)
      have ih' := ih hndL.2 hPosRest c
      -- Pull `i` out of `exprListProd` and apply `genInv_mul_left` + `genInv_sumOut_left` (EXACT same pattern as `axisDecor_leftPull`)!
      let restIdx : Finset (Fin m) := Finset.univ.erase i
      let Wrest : Finset (MultiLongLeg len) :=
        (restIdx.filter (fun x => 0 < (cut x).val)).image (mlLeft len)
      let Wi : Finset (MultiLongLeg len) := {mlLeft len i}
      have hWunion : Wrest ∪ Wi = Wleft := by
        ext l; simp only [Wrest, Wi, Wleft, restIdx, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, Finset.mem_singleton]
        constructor
        · rintro (⟨x, ⟨_, hxP⟩, rfl⟩ | rfl)
          · exact ⟨x, hxP, rfl⟩
          · exact ⟨i, hiPos, rfl⟩
        · rintro ⟨x, hxP, rfl⟩
          by_cases hxi : x = i
          · subst hxi; exact Or.inr rfl
          · exact Or.inl ⟨x, ⟨hxi, hxP⟩, rfl⟩
      have hPermIdx : (List.finRange m).Perm (restIdx.toList ++ [i]) := by
        refine (List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).mpr fun x => ?_
        · rw [List.nodup_append]
          refine ⟨Finset.nodup_toList _, List.nodup_singleton i, fun a ha b hb hEq => ?_⟩
          rw [List.mem_singleton.mp hb] at hEq
          exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 hEq
        · simp only [List.mem_finRange, List.mem_append, Finset.mem_toList, List.mem_singleton,
            restIdx, Finset.mem_erase, Finset.mem_univ, and_true, true_iff]
          tauto
      let uExpr := TNExpr.sumOut Wrest
        (.mul (.factor (inc := multiLongThetaInc len) .src c)
          (exprListProd (prefLegs rest) (prefExpr rest c) restIdx.toList))
      have hFactor : ∀ (l' : List (Fin m))
          (hLegEq : ∀ x ∈ restIdx, prefLegs l' x = prefLegs rest x)
          (_hValEq : ∀ x ∈ restIdx, ∀ hEq : prefLegs l' x = prefLegs rest x,
            GenInvTNEq (multiLongThetaInc len) Prem (.cast hEq (prefExpr l' c x)) (prefExpr rest c x))
          (hFstI : ∀ l ∈ prefLegs l' i, l.1 = i),
          GenInvTNEq (multiLongThetaInc len) Prem
            (.sumOut Wleft (.mul (.factor .src c) (exprListProd (prefLegs l') (prefExpr l' c) (List.finRange m))))
            (.cast (by
              ext l
              have hEqRest : restIdx.toList.toFinset.biUnion (prefLegs l') = restIdx.toList.toFinset.biUnion (prefLegs rest) := by
                apply Finset.biUnion_congr rfl; intro x hx
                exact hLegEq x (Finset.mem_toList.mp (List.mem_toFinset.mp hx))
              have hDisjI : Disjoint (prefLegs l' i) Wrest := by
                rw [Finset.disjoint_left]; intro z hz1 hz2
                rcases Finset.mem_image.mp hz2 with ⟨x, hx, rfl⟩
                have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
                exact hxi (hFstI _ hz1)
              have hAll : (List.finRange m).toFinset.biUnion (prefLegs l') =
                  restIdx.toList.toFinset.biUnion (prefLegs rest) ∪ prefLegs l' i := by
                rw [← hEqRest]; ext z
                simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_finRange, true_and,
                  Finset.mem_union, Finset.mem_toList, restIdx, Finset.mem_erase, Finset.mem_univ, and_true]
                constructor
                · rintro ⟨x, hx⟩
                  by_cases hxi : x = i
                  · subst hxi; exact Or.inr hx
                  · exact Or.inl ⟨x, hxi, hx⟩
                · rintro (⟨x, _, hx⟩ | hx)
                  · exact ⟨x, hx⟩
                  · exact ⟨i, hx⟩
              rw [hAll, ← hWunion]
              simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨(h1 | h2), hnotWi⟩
                · refine ⟨?_, fun h => by rcases h with hWr | hWi; exact h1.2 hWr; exact hnotWi hWi⟩
                  rcases h1.1 with ha | hb
                  · exact Or.inl ha
                  · exact Or.inr (Or.inl hb)
                · exact ⟨Or.inr (Or.inr h2), fun h => by
                    rcases h with hWr | hWi
                    · exact Finset.disjoint_left.mp hDisjI h2 hWr
                    · exact hnotWi hWi⟩
              · rintro ⟨hIn, hnotU⟩
                have hnotWr : l ∉ Wrest := fun h => hnotU (Or.inl h)
                have hnotWi : l ∉ Wi := fun h => hnotU (Or.inr h)
                refine ⟨?_, hnotWi⟩
                rcases hIn with h0 | (hR | hI)
                · exact Or.inl ⟨Or.inl h0, hnotWr⟩
                · exact Or.inl ⟨Or.inr hR, hnotWr⟩
                · exact Or.inr hI)
              (.sumOut Wi (.mul uExpr (prefExpr l' c i)))) := by
        intro l' hLegEq hValEq hFstI
        have hDisjI : Disjoint (prefLegs l' i) Wrest := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz2 with ⟨x, hx, rfl⟩
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 (hFstI _ hz1)
        have hRestCast : GenInvTNEq (multiLongThetaInc len) Prem
            (exprListProd (prefLegs l') (prefExpr l' c) restIdx.toList)
            (.cast (by
              apply Finset.biUnion_congr rfl; intro x hx
              exact (hLegEq x (Finset.mem_toList.mp (List.mem_toFinset.mp hx))).symm)
              (exprListProd (prefLegs rest) (prefExpr rest c) restIdx.toList)) := by
          have hAux : ∀ (ls : List (Fin m)) (hls : ∀ x ∈ ls, x ∈ restIdx),
              GenInvTNEq (multiLongThetaInc len) Prem
                (exprListProd (prefLegs l') (prefExpr l' c) ls)
                (.cast (by apply Finset.biUnion_congr rfl; intro x hx; exact (hLegEq x (hls x (List.mem_toFinset.mp hx))).symm)
                  (exprListProd (prefLegs rest) (prefExpr rest c) ls)) := by
            intro ls; induction ls with
            | nil => intro _; dsimp only [exprListProd]; exact (GenInvTNEq.cast_cast _ _ _).symm
            | cons x xs ihL =>
              intro hxs
              have hxR := hxs x (List.mem_cons_self ..)
              have h1 := hValEq x hxR (hLegEq x hxR)
              have h2 := ihL (fun y hy => hxs y (List.mem_cons_of_mem x hy))
              dsimp only [exprListProd]
              have m1 := (GenInvTNEq.mul_congr (GenInvTNEq.cast_move_right _ h1) h2).trans
                ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))) |>.trans (.cast_cast _ _ _)
              exact ((GenInvTNEq.cast_congr _ m1).trans (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
          exact hAux restIdx.toList (fun x hx => Finset.mem_toList.mp hx)
        have p1 := (exprListProd_perm (inc := multiLongThetaInc len) (Prem := Prem) (prefExpr l' c) hPermIdx).trans
          ((GenInvTNEq.cast_congr _ (exprListProd_append _ restIdx.toList [i])).trans (.cast_cast _ _ _))
        have pSing : GenInvTNEq (multiLongThetaInc len) Prem
            (exprListProd (prefLegs l') (prefExpr l' c) [i]) (.cast (by simp) (prefExpr l' c i)) := by
          dsimp only [exprListProd]
          exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans
            (.cast_congr _ (.mul_one _)))).trans ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))
        have p2 := p1.trans ((GenInvTNEq.cast_congr _ (((GenInvTNEq.mul_congr hRestCast pSing).trans
          ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _))).trans
          (.cast_cast _ _ _))
        have p3 := ((GenInvTNEq.mul_congr (.refl (.factor .src c)) p2).trans (.mul_cast_right _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (.mul_assoc_symm (.factor .src c) _ (prefExpr l' c i))).trans (.cast_cast _ _ _))
        have s1 := (GenInvTNEq.sumOut_congr Wleft p3).trans (.sumOut_cast _ Wleft _)
        have s3 := GenInvTNEq.sumOut_split (inc := multiLongThetaInc len) (Prem := Prem) Wrest Wi
          (.mul (.mul (.factor .src c) (exprListProd (prefLegs rest) (prefExpr rest c) restIdx.toList)) (prefExpr l' c i))
        have s4 := GenInvTNEq.sumOut_mul_pull_right (inc := multiLongThetaInc len) (Prem := Prem)
          Wrest hDisjI (.mul (.factor .src c) (exprListProd (prefLegs rest) (prefExpr rest c) restIdx.toList)) (prefExpr l' c i)
        have s5 := (GenInvTNEq.sumOut_congr Wi s4).trans (.sumOut_cast _ Wi _)
        have hCastW :
            (((multiLongThetaInc len .src ∪ restIdx.toList.toFinset.biUnion (prefLegs rest)) ∪ prefLegs l' i) \ (Wrest ∪ Wi)) =
            (multiLongThetaInc len .src ∪ (List.finRange m).toFinset.biUnion (prefLegs l')) \ Wleft := by
          rw [hWunion]; congr 1
          ext l; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList,
            List.mem_finRange, true_and, restIdx, Finset.mem_erase]
          constructor
          · rintro ((h0 | ⟨x, ⟨hxi, _⟩, hx⟩) | hi')
            · exact Or.inl h0
            · exact Or.inr ⟨x, by rw [hLegEq x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩)]; exact hx⟩
            · exact Or.inr ⟨i, hi'⟩
          · rintro (h0 | ⟨x, hx⟩)
            · exact Or.inl (Or.inl h0)
            · by_cases hxi : x = i
              · subst hxi; exact Or.inr hx
              · exact Or.inl (Or.inr ⟨x, ⟨hxi, Finset.mem_univ _⟩,
                  by rw [← hLegEq x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩)]; exact hx⟩)
        exact (s1.trans ((sumOut_cast_set hWunion.symm _ hCastW _).trans ((GenInvTNEq.cast_congr hCastW (s3.trans ((GenInvTNEq.cast_congr _ s5).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))))
      have hF1 := hFactor rest (fun _ _ => rfl) (fun _ _ _ => .cast_rfl _) (fun l hl => by
        simp only [prefLegs, hndL.1, hiPos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> rfl)
      have hF2 := hFactor (i :: rest)
        (fun x hx => by have hxi : x ≠ i := (Finset.mem_erase.mp hx).1; simp [prefLegs, hxi])
        (fun x hx hEq => by
          have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
          dsimp only [prefExpr]
          by_cases hxr : x ∈ rest
          · simp only [List.mem_cons, hxi, false_or, hxr, ↓reduceDIte]
            by_cases hxP : 0 < (cut x).val <;> simp only [hxP, ↓reduceDIte] <;> exact .cast_cast _ _ _
          · simp only [List.mem_cons, hxi, false_or, hxr, ↓reduceDIte]
            by_cases hxP : 0 < (cut x).val <;> simp only [hxP, ↓reduceDIte] <;> exact .cast_cast _ _ _)
        (fun l hl => by
          simp only [prefLegs, List.mem_cons_self, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl <;> rfl)
      -- Pull `uExpr` and `sumOut Wi` across `genInvContr` via `genInv_mul_left` and `genInv_sumOut_left`!
      have hUDisj : ∀ t : Fin (len i + 1), 0 < t.val →
          Disjoint ((multiLongThetaInc len .src ∪ restIdx.toList.toFinset.biUnion (prefLegs rest)) \ Wrest) {⟨i, t⟩} := by
        intro t ht
        rw [Finset.disjoint_singleton_right]
        intro hm
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hm).1 with hSrc | hR
        · simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft] at hSrc
          rcases hSrc with ⟨x, hx⟩
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx; simp at hval; omega
        · rcases Finset.mem_biUnion.mp hR with ⟨x, hx, hxl⟩
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hx))).1
          dsimp only [prefLegs] at hxl
          split_ifs at hxl <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hxl
          all_goals rcases hxl with hE | hE <;> exact hxi (congrArg Sigma.fst hE).symm
      have hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, cut i⟩} := by
        rw [Finset.disjoint_singleton]; intro hE
        have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
      have hRS₂ : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlRight len i} := by
        rw [Finset.disjoint_singleton]; intro hE
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := hlen i; simp [mlLeft, mlRight] at hval; omega
      have hUDisjC := hUDisj (cut i) hiPos
      have hUDisjS₂ := hUDisj (Fin.last (len i)) (by have := hlen i; simp; omega)
      have hMulL := GenInvTNEq.genInv_mul_left (inc := multiLongThetaInc len) (Prem := Prem)
        hRC hRC hRS₂ hRS₂ hUDisjC hUDisjS₂ uExpr
        (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
        (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => bBody i) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
        (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl))
      have hSumL := GenInvTNEq.genInv_sumOut_left (inc := multiLongThetaInc len) (Prem := Prem)
        hRC (Finset.disjoint_union_left.mpr ⟨hUDisjC, hRC⟩) hRS₂ (Finset.disjoint_union_left.mpr ⟨hUDisjS₂, hRS₂⟩)
        Wi hRC hRS₂
        (.cast (Finset.union_assoc _ _ _).symm (.mul uExpr
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))))
        (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => bBody i) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
        (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl))
      have hS1Eq : (((multiLongThetaInc len .src ∪ restIdx.toList.toFinset.biUnion (prefLegs rest)) \ Wrest) ∪ {mlLeft len i}) \ Wi =
          bdryOf rest.toFinset \ {⟨i, cut i⟩} := by
        ext ⟨j, t⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, multiLongThetaInc, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, restIdx,
          Finset.mem_erase, Wrest, Wi, Finset.mem_filter, Finset.mem_singleton, bdryOf, mlBdryOf,
          mlLeft, mlRight, prefLegs]
        by_cases hji : j = i
        · subst hji
          constructor
          · rintro ⟨(⟨(⟨x, hx⟩ | ⟨x, ⟨hxi, _⟩, hx⟩), _⟩ | hL), hnotL⟩
            · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
              exact absurd hx.symm hnotL
            · exfalso
              split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
              all_goals rcases hx with hE | hE <;> exact hxi (congrArg Sigma.fst hE).symm
            · exact absurd hL hnotL
          · rintro ⟨⟨x, hx⟩, hnotC⟩
            exfalso
            by_cases hxj : x = j
            · subst hxj
              simp only [hndL.1, ↓reduceIte] at hx; exact hnotC hx.symm
            · split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
        · constructor
          · rintro ⟨(⟨(⟨x, hx⟩ | ⟨x, ⟨hxi, _⟩, hx⟩), hnotWr⟩ | hL), _⟩
            · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
              have htEq : (0 : Fin (len x + 1)) = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hx); subst htEq
              have hx0 : cut x = 0 := Fin.ext (by
                by_contra hne; exact hnotWr ⟨x, ⟨⟨hji, trivial⟩, by rw [Fin.val_zero] at hne; omega⟩, rfl⟩)
              have hxNotR : x ∉ rest := fun hm => by have := hPosRest x hm; rw [hx0] at this; simp at this
              exact ⟨⟨x, by simp [hxNotR, hx0]⟩, fun hC => hji (congrArg Sigma.fst hC)⟩
            · by_cases hxj : x = j
              · subst hxj
                by_cases hxr : x ∈ rest
                · have hxPos := hPosRest x hxr
                  simp only [hxr, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hL | hR
                  · exact absurd hL (fun h => hnotWr ⟨x, ⟨⟨hji, trivial⟩, hxPos⟩, h.symm⟩)
                  · exact ⟨⟨x, by simp [hxr, hR]⟩, fun hC => hji (congrArg Sigma.fst hC)⟩
                · by_cases hxPos : 0 < (cut x).val
                  · simp only [hxr, hxPos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with hL | hC
                    · exact absurd hL (fun h => hnotWr ⟨x, ⟨⟨hji, trivial⟩, hxPos⟩, h.symm⟩)
                    · exact ⟨⟨x, by simp [hxr, hC]⟩, fun hC' => hji (congrArg Sigma.fst hC')⟩
                  · simp [hxr, hxPos] at hx
              · exfalso
                split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
                all_goals rcases hx with hE | hE <;> exact hxj (congrArg Sigma.fst hE).symm
            · exact absurd (congrArg Sigma.fst hL) hji
          · rintro ⟨⟨x, hx⟩, _⟩
            by_cases hxj : x = j
            · subst hxj
              refine ⟨Or.inl ⟨?_, ?_⟩, fun hL => hji (congrArg Sigma.fst hL)⟩
              · by_cases hxr : x ∈ rest
                · right; refine ⟨x, ⟨hji, trivial⟩, ?_⟩
                  simp only [hxr, ↓reduceIte] at hx ⊢
                  exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hx.symm)
                · by_cases hxPos : 0 < (cut x).val
                  · right; refine ⟨x, ⟨hji, trivial⟩, ?_⟩
                    simp only [hxr, hxPos, ↓reduceIte] at hx ⊢
                    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hx.symm)
                  · left; simp only [hxr, ↓reduceIte] at hx
                    have hx0 : cut x = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
                    rw [hx0] at hx; exact ⟨x, hx⟩
              · rintro ⟨y, ⟨_, hyPos⟩, hy⟩
                have hyx : y = x := by
                  by_cases hxr : x ∈ rest <;> simp only [hxr, ↓reduceIte] at hx <;>
                    exact congrArg Sigma.fst (hy.trans hx.symm)
                subst hyx
                by_cases hxr : y ∈ rest
                · simp only [hxr, ↓reduceIte] at hx
                  have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (hx.trans hy.symm)
                  have := hlen y; simp at hval; omega
                · simp only [hxr, ↓reduceIte] at hx
                  have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (hx.trans hy.symm)
                  dsimp only at hval; rw [Fin.val_zero] at hval; omega
            · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
      have hHead2 : GenInvTNEq (multiLongThetaInc len) Prem
          (prefExpr (i :: rest) c i)
          (.cast (by simp [prefLegs])
            (.genInvContr hRC hRC hRS₂ hRS₂
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => bBody i) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl)))) := by
        dsimp only [prefExpr]; simp only [List.mem_cons_self, hiPos, ↓reduceDIte]; exact .refl _
      have hHead1 : GenInvTNEq (multiLongThetaInc len) Prem
          (prefExpr rest c i)
          (.cast (by simp only [prefLegs, hndL.1, hiPos, ↓reduceIte]; ext l; simp [mlLeft, mlWire])
            (mlSegExpr len i (fun _ => c) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt))) := by
        dsimp only [prefExpr]; simp only [hndL.1, hiPos, ↓reduceDIte]; exact .refl _
      have hndCons : (i :: rest).Nodup := List.nodup_cons.mpr hndL
      have hBridge : GenInvTNEq (multiLongThetaInc len) Prem
          (.cast (by
            have hPEq : prefLegs (i :: rest) i = ({mlLeft len i} : Finset (MultiLongLeg len)) ∪ {mlRight len i} := by
              simp only [prefLegs, List.mem_cons_self, ↓reduceIte, Finset.singleton_union]
            have hDisjR : Disjoint ({mlRight len i} : Finset (MultiLongLeg len)) Wi := by
              rw [Finset.disjoint_singleton]; intro hE
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := hlen i; simp [mlLeft, mlRight] at hval; omega
            rw [hPEq, ← Finset.union_assoc, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hDisjR, hS1Eq]
            ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
              bdryOf, mlBdryOf, Finset.mem_image, Finset.mem_univ, true_and, List.toFinset_cons, Finset.mem_insert]
            by_cases hli : l.1 = i
            · rcases l with ⟨j, t⟩; dsimp only at hli; subst hli
              have hjNot : j ∉ rest.toFinset := by simpa using hndL.1
              constructor
              · rintro (⟨⟨x, hx⟩, hne⟩ | hR)
                · by_cases hxj : x = j
                  · subst hxj; simp only [hjNot, ↓reduceIte] at hx; exact absurd hx.symm hne
                  · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
                · exact ⟨j, by simp [hR]⟩
              · rintro ⟨x, hx⟩
                by_cases hxj : x = j
                · subst hxj; simp only [true_or, ↓reduceIte] at hx; exact Or.inr hx.symm
                · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
            · constructor
              · rintro (⟨⟨x, hx⟩, _⟩ | hR)
                · by_cases hxj : x = l.1
                  · subst hxj; exact ⟨l.1, by simpa [hli, List.mem_toFinset] using hx⟩
                  · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
                · exfalso; exact hli (congrArg Sigma.fst hR)
              · rintro ⟨x, hx⟩
                by_cases hxj : x = l.1
                · subst hxj; left; exact ⟨⟨l.1, by simpa [hli] using hx⟩, fun hC => hli (congrArg Sigma.fst hC)⟩
                · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx))
            (.sumOut Wi (.mul uExpr (prefExpr (i :: rest) c i))))
          (nest (i :: rest) hndCons hPosL
            (subExpr (multiLongThetaInc len) (mlSrcScope len cut) (mlCutBdry len cut)
              (mlSrcScope_bdry_sub len hlen cut) c)) := by
        have b1 := ((GenInvTNEq.mul_congr (.refl uExpr) hHead2).trans (.mul_cast_right _ uExpr _)).trans
          ((GenInvTNEq.cast_congr _ hMulL).trans (.cast_cast _ _ _))
        have b2 := ((GenInvTNEq.sumOut_congr Wi b1).trans (.sumOut_cast _ Wi _)).trans
          ((GenInvTNEq.cast_congr _ hSumL).trans (.cast_cast _ _ _))
        have hS1'DisjR : Disjoint (bdryOf rest.toFinset \ {⟨i, cut i⟩}) {mlRight len i} := by
          rw [Finset.disjoint_singleton_right]; intro hm
          rcases Finset.mem_sdiff.mp hm with ⟨hmB, hmNotC⟩
          rcases Finset.mem_image.mp hmB with ⟨j, _, hjEq⟩
          by_cases hji : j = i
          · subst hji; have hjNot : j ∉ rest.toFinset := by simpa using hndL.1
            simp only [hjNot, ↓reduceIte] at hjEq; exact hmNotC (Finset.mem_singleton.mpr hjEq.symm)
          · split_ifs at hjEq <;> exact hji (congrArg Sigma.fst hjEq)
        have hDisjC : Disjoint ({⟨i, cut i⟩} : Finset (MultiLongLeg len)) Wi := by
          rw [Finset.disjoint_singleton]; intro hE
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp only [mlLeft, Fin.val_zero] at hval; omega
        have hBdryConsEq : (bdryOf rest.toFinset \ {⟨i, cut i⟩}) ∪ {mlRight len i} = bdryOf (i :: rest).toFinset := by
          ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
            bdryOf, mlBdryOf, Finset.mem_image, Finset.mem_univ, true_and, List.toFinset_cons, Finset.mem_insert]
          by_cases hli : l.1 = i
          · rcases l with ⟨j, t⟩; dsimp only at hli; subst hli
            have hjNot : j ∉ rest.toFinset := by simpa using hndL.1
            constructor
            · rintro (⟨⟨x, hx⟩, hne⟩ | hR)
              · by_cases hxj : x = j
                · subst hxj; simp only [hjNot, ↓reduceIte] at hx; exact absurd hx.symm hne
                · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
              · exact ⟨j, by simp [hR]⟩
            · rintro ⟨x, hx⟩
              by_cases hxj : x = j
              · subst hxj; simp only [true_or, ↓reduceIte] at hx; exact Or.inr hx.symm
              · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
          · constructor
            · rintro (⟨⟨x, hx⟩, _⟩ | hR)
              · by_cases hxj : x = l.1
                · subst hxj; exact ⟨l.1, by simpa [hli, List.mem_toFinset] using hx⟩
                · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
              · exfalso; exact hli (congrArg Sigma.fst hR)
            · rintro ⟨x, hx⟩
              by_cases hxj : x = l.1
              · subst hxj; left; exact ⟨⟨l.1, by simpa [hli] using hx⟩, fun hC => hli (congrArg Sigma.fst hC)⟩
              · exfalso; split_ifs at hx <;> exact hxj (congrArg Sigma.fst hx)
        let flankL : TNExpr (multiLongThetaInc len)
            ((((multiLongThetaInc len MultiLongSite.src ∪ restIdx.toList.toFinset.biUnion (prefLegs rest)) \ Wrest ∪ {mlLeft len i}) \ Wi) ∪ {⟨i, cut i⟩}) :=
          .cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hDisjC])
            (.sumOut Wi (.cast (Finset.union_assoc ((multiLongThetaInc len MultiLongSite.src ∪ restIdx.toList.toFinset.biUnion (prefLegs rest)) \ Wrest) {mlLeft len i} {⟨i, cut i⟩}).symm
              (.mul uExpr (.cast (by ext l; simp [mlLeft, mlWire])
                (mlSegExpr len i (fun _ => c) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt))))))
        have b3 := genInvContr_cast_S1 (inc := multiLongThetaInc len) (Prem := Prem)
          (S₁ := ((multiLongThetaInc len MultiLongSite.src ∪ restIdx.toList.toFinset.biUnion (prefLegs rest)) \ Wrest ∪ {mlLeft len i}) \ Wi)
          (S₁' := bdryOf rest.toFinset \ {⟨i, cut i⟩})
          (S₂ := {mlRight len i})
          (R := {mlLeft len i})
          (C := {⟨i, cut i⟩})
          (T := bdryOf (i :: rest).toFinset)
          hS1Eq
          hRC (by rw [hS1Eq]; simp) hRS₂ (by rw [hS1Eq]; exact hS1'DisjR) (by simp) hS1'DisjR
          (by rw [hS1Eq]; exact hBdryConsEq)
          hBdryConsEq
          flankL
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => bBody i) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
          (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (wFull i) 0 (len i) (hlen i) le_rfl))
        have bArg : GenInvTNEq (multiLongThetaInc len) Prem
            (S := (bdryOf rest.toFinset \ {⟨i, cut i⟩}) ∪ {⟨i, cut i⟩})
            (.cast (by rw [hS1Eq]) flankL)
            (.cast (by
              ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
              by_cases hl : l = ⟨i, cut i⟩
              · subst hl; simp only [or_true, iff_true, bdryOf, mlBdryOf, Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨i, by simp [List.mem_toFinset, hndL.1]⟩
              · simp [hl, bdryOf])
              (nest rest hndL.2 hPosRest (subExpr (multiLongThetaInc len) (mlSrcScope len cut) (mlCutBdry len cut) (mlSrcScope_bdry_sub len hlen cut) c))) := by
          dsimp only [flankL]
          have hP : prefLegs rest i = ({mlLeft len i} : Finset (MultiLongLeg len)) ∪ {⟨i, cut i⟩} := by
            simp only [prefLegs, hndL.1, hiPos, ↓reduceIte, Finset.singleton_union]
          have c1 : GenInvTNEq (multiLongThetaInc len) Prem
              (.sumOut Wi (.cast (Finset.union_assoc ((multiLongThetaInc len MultiLongSite.src ∪ restIdx.toList.toFinset.biUnion (prefLegs rest)) \ Wrest) {mlLeft len i} {⟨i, cut i⟩}).symm
                (.mul uExpr (.cast (by ext l; simp [mlLeft, mlWire])
                  (mlSegExpr len i (fun _ => c) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt))))))
              (.cast (by rw [Finset.union_assoc, ← hP])
                (.sumOut Wi (.mul uExpr (prefExpr rest c i)))) := by
            have hInner : GenInvTNEq (multiLongThetaInc len) Prem
                (.cast (by ext l; simp [mlLeft, mlWire])
                  (mlSegExpr len i (fun _ => c) 0 (cut i).val hiPos (Nat.le_of_lt_succ (cut i).isLt)))
                (.cast hP (prefExpr rest c i)) :=
              (GenInvTNEq.cast_cast _ hP _).symm.trans (.cast_congr hP hHead1.symm)
            have m1 := (GenInvTNEq.mul_congr (.refl uExpr) hInner).trans (.mul_cast_right hP uExpr (prefExpr rest c i))
            exact ((GenInvTNEq.sumOut_cast _ Wi _).trans
              (.cast_congr _ ((GenInvTNEq.sumOut_congr Wi m1).trans (.sumOut_cast _ Wi _)))).trans
              (.cast_cast _ _ _)
          exact (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ c1).trans (.cast_cast _ _ _))).trans
            ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ hF1.symm))).trans
            ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ ih'.symm))
        dsimp only [nest, mlLeftNest]
        exact ((GenInvTNEq.cast_congr _ b2).trans (.cast_cast _ _ _)).trans
          (b3.trans (.cast_congr _ (.genInv_congr _ _ _ _ bArg (.refl _) (.refl _))))
      exact hBridge.symm.trans ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ hF2.symm))
  -- Step 4: Now factor `mlStateExpr len c k arm_c` into `sumOut (univ \ Wleft) (.mul (nest ds (subExpr cut c)) (sink + tails))`!
  -- Define the shared off-`ds` tail expression `tailExpr i` (legs `tailLegs i`):
  let tailLegs (i : Fin m) : Finset (MultiLongLeg len) :=
    if i ∈ ds then ∅
    else if (cut i).val = 0 then {mlLeft len i, mlRight len i}
    else if (cut i).val < len i then {⟨i, cut i⟩, mlRight len i}
    else ∅
  let tailExpr (i : Fin m) : TNExpr (multiLongThetaInc len) (tailLegs i) :=
    if hi : i ∈ ds then .cast (by simp only [tailLegs, hi, ↓reduceIte]) .one
    else if h0 : (cut i).val = 0 then .cast (by simp only [tailLegs, hi, h0, ↓reduceIte]) (arm₁ i)
    else if hlt : (cut i).val < len i then
      have hCastTail : (({mlWire len i 0 (Nat.zero_le _), mlWire len i (cut i).val (le_of_lt hlt)} : Finset (MultiLongLeg len)) ∪
          {⟨i, cut i⟩, mlRight len i}) \ {⟨i, cut i⟩} = {mlLeft len i, mlRight len i} := by
        ext ⟨j, t⟩; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlLeft, mlRight, mlWire, Fin.last]
        constructor
        · rintro ⟨(h1 | h2) | (h3 | h4), hne⟩
          · exact Or.inl h1
          · exact absurd h2 hne
          · exact absurd h3 hne
          · exact Or.inr h4
        · rintro (h1 | h4)
          · refine ⟨Or.inl (Or.inl h1), fun hC => ?_⟩
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h1.symm.trans hC); simp at hval; omega
          · refine ⟨Or.inr (Or.inr h4), fun hC => ?_⟩
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h4.symm.trans hC); simp at hval; omega
      have hEx : ∃ (tail : TNExpr (multiLongThetaInc len) {⟨i, cut i⟩, mlRight len i}),
          GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i)
            (.cast hCastTail (.sumOut {⟨i, cut i⟩} (.mul (mlSegExpr len i (fun _ => c₁) 0 (cut i).val (by omega) (le_of_lt hlt)) tail))) ∧
          GenInvTNEq (multiLongThetaInc len) Prem (arm₂ i)
            (.cast hCastTail (.sumOut {⟨i, cut i⟩} (.mul (mlSegExpr len i (fun _ => c₂) 0 (cut i).val (by omega) (le_of_lt hlt)) tail))) := by
        rcases hOffDs i hi with ⟨h0', _⟩ | ⟨_, _, tail, ht1, ht2⟩ | ⟨hF, _, _⟩
        · exact absurd h0' h0
        · exact ⟨tail, ht1, ht2⟩
        · omega
      .cast (by simp only [tailLegs, hi, h0, hlt, ↓reduceIte]) (Classical.choose hEx)
    else .cast (by simp only [tailLegs, hi, h0, hlt, ↓reduceIte]) .one
  -- Factor `arm_c i` = `sumOut Wcut_i (.mul (prefExpr ds c i) (tailExpr i))` for BOTH `c = c₁` (`arm₁`) and `c = c₂` (`arm₂`)!
  let Wcut (i : Fin m) : Finset (MultiLongLeg len) :=
    if i ∉ ds ∧ 0 < (cut i).val ∧ (cut i).val < len i then {⟨i, cut i⟩} else ∅
  have hArmDecomp : ∀ (isSecond : Bool) (i : Fin m),
      let c := if isSecond then c₂ else c₁
      let arm := if isSecond then arm₂ else arm₁
      GenInvTNEq (multiLongThetaInc len) Prem (arm i)
        (.cast (by
          by_cases hi : i ∈ ds
          · have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; exact False.elim (h.1 hi)
            simp only [prefLegs, tailLegs, hi, hW0, ↓reduceIte, Finset.union_empty, Finset.sdiff_empty]
          · by_cases h0 : (cut i).val = 0
            · have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; omega
              simp only [prefLegs, tailLegs, hi, h0, Nat.lt_irrefl, hW0, ↓reduceIte, Finset.empty_union, Finset.sdiff_empty]
            · by_cases hlt : (cut i).val < len i
              · have hPos : 0 < (cut i).val := by omega
                simp only [prefLegs, tailLegs, Wcut, hi, h0, hlt, hPos, ↓reduceIte, not_false_eq_true, and_self]
                ext ⟨j, t⟩
                simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlLeft, mlRight, Fin.last]
                constructor
                · rintro ⟨(h1 | h2) | (h3 | h4), hne⟩
                  · exact Or.inl h1
                  · exact absurd h2 hne
                  · exact absurd h3 hne
                  · exact Or.inr h4
                · rintro (h1 | h4)
                  · refine ⟨Or.inl (Or.inl h1), fun hC => ?_⟩
                    have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h1.symm.trans hC); simp at hval; omega
                  · refine ⟨Or.inr (Or.inr h4), fun hC => ?_⟩
                    have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h4.symm.trans hC); simp at hval; omega
              · have hPos : 0 < (cut i).val := by have := hlen i; omega
                have hFull : (cut i).val = len i := by have := (cut i).isLt; omega
                have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; exact False.elim (hlt h.2.2)
                have hCutR : (⟨i, cut i⟩ : MultiLongLeg len) = mlRight len i := by
                  simp only [mlRight]; congr 1; exact Fin.ext hFull
                simp only [prefLegs, tailLegs, hi, h0, hlt, hPos, hW0, hCutR, ↓reduceIte, Finset.union_empty, Finset.sdiff_empty])
          (.sumOut (Wcut i) (.mul (prefExpr ds c i) (tailExpr i)))) := by
    intro isSecond i
    by_cases hi : i ∈ ds
    · have hiPos := hPos i hi
      have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; exact False.elim (h.1 hi)
      dsimp only [prefExpr, tailExpr]
      simp only [hi, hiPos, ↓reduceDIte]
      have hOn := hOnDs i hi
      cases isSecond
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hOn.1.trans (sumOut_empty_mul_cast_one _ _ hW0 _ _ _).symm
      · simp only [↓reduceIte]
        exact hOn.2.trans (sumOut_empty_mul_cast_one _ _ hW0 _ _ _).symm
    · by_cases h0 : (cut i).val = 0
      · have hNotPos : ¬ (0 < (cut i).val) := by omega
        have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; omega
        dsimp only [prefExpr, tailExpr]
        simp only [hi, h0, ↓reduceDIte]
        have hEq12 : GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i) (arm₂ i) := by
          rcases hOffDs i hi with ⟨_, hEq⟩ | ⟨hP, _⟩ | ⟨hF, _⟩
          · exact hEq
          · omega
          · have := hlen i; omega
        have hS : GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i)
            (.cast (by simp only [prefLegs, tailLegs, hi, h0, Nat.lt_irrefl, hW0, ↓reduceIte, Finset.empty_union, Finset.sdiff_empty])
              (.sumOut (Wcut i) (.mul
                (.cast (show (∅ : Finset (MultiLongLeg len)) = prefLegs ds i by simp only [prefLegs, hi, hNotPos, ↓reduceIte]) .one)
                (.cast (show ({mlLeft len i, mlRight len i} : Finset (MultiLongLeg len)) = tailLegs i by simp only [tailLegs, hi, h0, ↓reduceIte]) (arm₁ i))))) :=
          ((GenInvTNEq.cast_rfl (arm₁ i)).symm).trans (sumOut_empty_cast_one_mul _ _ hW0 _ rfl (arm₁ i)).symm
        cases isSecond
        · exact hS
        · exact hEq12.symm.trans hS
      · by_cases hlt : (cut i).val < len i
        · have hPos : 0 < (cut i).val := by omega
          have hW1 : Wcut i = {⟨i, cut i⟩} := by
            dsimp only [Wcut]; simp only [hi, not_false_eq_true, hPos, hlt, and_self, ↓reduceIte]
          dsimp only [prefExpr, tailExpr]
          simp only [hi, h0, hlt, hPos, ↓reduceDIte]
          have hCastTail : (({mlWire len i 0 (Nat.zero_le _), mlWire len i (cut i).val (le_of_lt hlt)} : Finset (MultiLongLeg len)) ∪
              {⟨i, cut i⟩, mlRight len i}) \ {⟨i, cut i⟩} = {mlLeft len i, mlRight len i} := by
            ext ⟨j, t⟩; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlLeft, mlRight, mlWire, Fin.last]
            constructor
            · rintro ⟨(h1 | h2) | (h3 | h4), hne⟩
              · exact Or.inl h1
              · exact absurd h2 hne
              · exact absurd h3 hne
              · exact Or.inr h4
            · rintro (h1 | h4)
              · refine ⟨Or.inl (Or.inl h1), fun hC => ?_⟩
                have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h1.symm.trans hC); simp at hval; omega
              · refine ⟨Or.inr (Or.inr h4), fun hC => ?_⟩
                have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h4.symm.trans hC); simp at hval; omega
          have hEx : ∃ (tail : TNExpr (multiLongThetaInc len) {⟨i, cut i⟩, mlRight len i}),
              GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i)
                (.cast hCastTail (.sumOut {⟨i, cut i⟩} (.mul (mlSegExpr len i (fun _ => c₁) 0 (cut i).val hPos (le_of_lt hlt)) tail))) ∧
              GenInvTNEq (multiLongThetaInc len) Prem (arm₂ i)
                (.cast hCastTail (.sumOut {⟨i, cut i⟩} (.mul (mlSegExpr len i (fun _ => c₂) 0 (cut i).val hPos (le_of_lt hlt)) tail))) := by
            rcases hOffDs i hi with ⟨h0', _⟩ | ⟨_, _, tail, ht1, ht2⟩ | ⟨hF, _, _⟩
            · exact absurd h0' h0
            · exact ⟨tail, ht1, ht2⟩
            · omega
          have hSpec := Classical.choose_spec hEx
          cases isSecond
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hSpec.1.trans (sumOut_mul_cast_cast _ _ hW1 _ hCastTail _ _).symm
          · simp only [↓reduceIte]
            exact hSpec.2.trans (sumOut_mul_cast_cast _ _ hW1 _ hCastTail _ _).symm
        · have hPos : 0 < (cut i).val := by have := hlen i; omega
          have hFull : (cut i).val = len i := by have := (cut i).isLt; omega
          have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; exact False.elim (hlt h.2.2)
          dsimp only [prefExpr, tailExpr]
          simp only [hi, h0, hlt, hPos, ↓reduceDIte]
          have hBoth : GenInvTNEq (multiLongThetaInc len) Prem (arm₁ i)
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => c₁) 0 (len i) (hlen i) le_rfl)) ∧
              GenInvTNEq (multiLongThetaInc len) Prem (arm₂ i)
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => c₂) 0 (len i) (hlen i) le_rfl)) := by
            rcases hOffDs i hi with ⟨h0', _⟩ | ⟨_, hlt', _⟩ | ⟨_, hf1, hf2⟩
            · exact absurd h0' h0
            · exact absurd hlt' hlt
            · exact ⟨hf1, hf2⟩
          have hSegEq : ∀ c : Bool, GenInvTNEq (multiLongThetaInc len) Prem (S := {mlLeft len i, mlRight len i})
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => c) 0 (len i) (hlen i) le_rfl))
              (.cast (by
                have hCutR : (⟨i, cut i⟩ : MultiLongLeg len) = mlRight len i := by simp only [mlRight]; congr 1; exact Fin.ext hFull
                ext l; simp [mlLeft, mlRight, mlWire, Fin.last, hCutR])
                (mlSegExpr len i (fun _ => c) 0 (cut i).val hPos (Nat.le_of_lt_succ (cut i).isLt))) := by
            intro c
            have hAux : ∀ (b1 b2 : ℕ) (hb : b1 = b2) (h1 : 0 < b1) (h2 : 0 < b2) (hl1 : b1 ≤ len i) (hl2 : b2 ≤ len i)
                (hEq : ({mlWire len i 0 (Nat.zero_le _), mlWire len i b1 hl1} : Finset (MultiLongLeg len)) =
                  {mlWire len i 0 (Nat.zero_le _), mlWire len i b2 hl2}),
                GenInvTNEq (multiLongThetaInc len) Prem
                  (.cast hEq (mlSegExpr len i (fun _ => c) 0 b1 h1 hl1))
                  (mlSegExpr len i (fun _ => c) 0 b2 h2 hl2) := by
              intro _ _ hb _ _ _ _ _; subst hb; exact .cast_rfl _
            exact (GenInvTNEq.cast_cast (by ext l; simp [mlWire, hFull]) _ _).symm.trans
              (.cast_congr _ (hAux (len i) (cut i).val hFull.symm (hlen i) hPos le_rfl _
                (by ext l; simp [mlWire, hFull])))
          cases isSecond
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (hBoth.1.trans (hSegEq c₁)).trans (sumOut_empty_mul_cast_one _ _ hW0 _ _ _).symm
          · simp only [↓reduceIte]
            exact (hBoth.2.trans (hSegEq c₂)).trans (sumOut_empty_mul_cast_one _ _ hW0 _ _ _).symm
  -- Step 5: Pull all `Wcut i` into the outer `sumOut univ`, separate `prefExpr` product from `tailExpr` product, pull `Wleft` inside onto `.src * prefProd`, replace by `nest ds (subExpr cut c)`, apply ONE `premiseSwap`, and undo!
  have hProdSplit : ∀ (ls : List (Fin m)), ls.Nodup → ∀ (isSecond : Bool),
      let c := if isSecond then c₂ else c₁
      let arm := if isSecond then arm₂ else arm₁
      GenInvTNEq (multiLongThetaInc len) Prem
        (exprListProd (fun i => {mlLeft len i, mlRight len i}) arm ls)
        (.cast (by
          ext ⟨j, t⟩
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
          constructor
          · rintro ⟨(⟨x, hx, hIn⟩ | ⟨x, hx, hIn⟩), hnotW⟩
            · by_cases hxd : x ∈ ds
              · simp only [prefLegs, hxd, ↓reduceIte] at hIn; exact ⟨x, hx, hIn⟩
              · by_cases hx0 : (cut x).val = 0
                · have hxNP : ¬ (0 < (cut x).val) := by omega
                  simp only [prefLegs, hxd, hxNP, ↓reduceIte, Finset.notMem_empty] at hIn
                · have hxP : 0 < (cut x).val := by omega
                  simp only [prefLegs, hxd, hxP, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hIn
                  rcases hIn with hL | hC
                  · exact ⟨x, hx, by simp [hL]⟩
                  · by_cases hlt : (cut x).val < len x
                    · exact absurd hC (fun h => hnotW ⟨x, hx, by simp only [Wcut, hxd, not_false_eq_true, hxP, hlt, and_self, ↓reduceIte, Finset.mem_singleton]; exact h⟩)
                    · have hFull : (cut x).val = len x := by have := (cut x).isLt; omega
                      have hEqR : (⟨x, cut x⟩ : MultiLongLeg len) = mlRight len x := by simp only [mlRight]; congr 1; exact Fin.ext hFull
                      exact ⟨x, hx, by simp [hC, hEqR]⟩
            · by_cases hxd : x ∈ ds
              · simp only [tailLegs, hxd, ↓reduceIte, Finset.notMem_empty] at hIn
              · by_cases hx0 : (cut x).val = 0
                · simp only [tailLegs, hxd, hx0, ↓reduceIte] at hIn; exact ⟨x, hx, hIn⟩
                · by_cases hlt : (cut x).val < len x
                  · have hxP : 0 < (cut x).val := by omega
                    simp only [tailLegs, hxd, hx0, hlt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hIn
                    rcases hIn with hC | hR
                    · exact absurd hC (fun h => hnotW ⟨x, hx, by simp only [Wcut, hxd, not_false_eq_true, hxP, hlt, and_self, ↓reduceIte, Finset.mem_singleton]; exact h⟩)
                    · exact ⟨x, hx, by simp [hR]⟩
                  · simp only [tailLegs, hxd, hx0, hlt, ↓reduceIte, Finset.notMem_empty] at hIn
          · rintro ⟨x, hx, hLR⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hLR
            refine ⟨?_, ?_⟩
            · by_cases hxd : x ∈ ds
              · left; refine ⟨x, hx, ?_⟩; simp only [prefLegs, hxd, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact hLR
              · by_cases hx0 : (cut x).val = 0
                · right; refine ⟨x, hx, ?_⟩; simp only [tailLegs, hxd, hx0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact hLR
                · have hxP : 0 < (cut x).val := by omega
                  by_cases hlt : (cut x).val < len x
                  · rcases hLR with hL | hR
                    · left; exact ⟨x, hx, by simp only [prefLegs, hxd, hxP, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl hL⟩
                    · right; exact ⟨x, hx, by simp only [tailLegs, hxd, hx0, hlt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr hR⟩
                  · have hFull : (cut x).val = len x := by have := (cut x).isLt; omega
                    have hEqR : (⟨x, cut x⟩ : MultiLongLeg len) = mlRight len x := by simp only [mlRight]; congr 1; exact Fin.ext hFull
                    left; refine ⟨x, hx, ?_⟩; simp only [prefLegs, hxd, hxP, ↓reduceIte, hEqR, Finset.mem_insert, Finset.mem_singleton]; exact hLR
            · rintro ⟨y, _, hyW⟩
              by_cases hc : y ∉ ds ∧ 0 < (cut y).val ∧ (cut y).val < len y
              · rcases hc with ⟨hc1, hc2, hc3⟩
                simp only [Wcut, hc1, hc2, hc3, not_false_eq_true, and_self, ↓reduceIte, Finset.mem_singleton] at hyW
                rcases hLR with hL | hR
                · have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (hyW.symm.trans hL)
                  dsimp only [mlLeft] at hval; rw [Fin.val_zero] at hval; omega
                · have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (hyW.symm.trans hR)
                  have hyx : y = x := congrArg Sigma.fst (hyW.symm.trans hR)
                  subst hyx; simp [mlRight] at hval; omega
              · simp only [Wcut, hc, ↓reduceIte, Finset.notMem_empty] at hyW)
          (.sumOut (ls.toFinset.biUnion Wcut)
            (.mul (exprListProd (prefLegs ds) (prefExpr ds c) ls)
              (exprListProd tailLegs tailExpr ls)))) := by
    intro ls; induction ls with
    | nil =>
      intro _ isSecond
      dsimp only [exprListProd]
      exact (sumOut_empty_mul_cast_one _ _ (by simp) _ _ .one).symm
    | cons a es ih =>
      intro hndEs isSecond
      rw [List.nodup_cons] at hndEs
      have ih' := ih hndEs.2 isSecond
      have hHead := hArmDecomp isSecond a
      have hDisjWa : Disjoint (es.toFinset.biUnion (prefLegs ds) ∪ es.toFinset.biUnion tailLegs) (Wcut a) := by
        rw [Finset.disjoint_right]; intro l hlWa hlEs
        have hlFst : l.1 = a := by
          dsimp only [Wcut] at hlWa; split_ifs at hlWa with hc
          · rw [Finset.mem_singleton.mp hlWa]
          · exact False.elim (Finset.notMem_empty _ hlWa)
        rcases Finset.mem_union.mp hlEs with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨x, hx, hxl⟩
          have hxa : x ≠ a := fun h => hndEs.1 (h ▸ List.mem_toFinset.mp hx)
          dsimp only [prefLegs] at hxl
          split_ifs at hxl <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hxl
          all_goals rcases hxl with hE | hE <;> exact hxa ((congrArg Sigma.fst hE).symm.trans hlFst)
        · rcases Finset.mem_biUnion.mp h2 with ⟨x, hx, hxl⟩
          have hxa : x ≠ a := fun h => hndEs.1 (h ▸ List.mem_toFinset.mp hx)
          dsimp only [tailLegs] at hxl
          split_ifs at hxl <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hxl
          all_goals rcases hxl with hE | hE <;> exact hxa ((congrArg Sigma.fst hE).symm.trans hlFst)
      have hDisjWes : Disjoint (prefLegs ds a ∪ tailLegs a) (es.toFinset.biUnion Wcut) := by
        rw [Finset.disjoint_left]; intro l hlA hlWes
        rcases Finset.mem_biUnion.mp hlWes with ⟨x, hx, hxl⟩
        have hxa : x ≠ a := fun h => hndEs.1 (h ▸ List.mem_toFinset.mp hx)
        have hlFst : l.1 = x := by
          dsimp only [Wcut] at hxl; split_ifs at hxl with hc
          · rw [Finset.mem_singleton.mp hxl]
          · exact False.elim (Finset.notMem_empty _ hxl)
        rcases Finset.mem_union.mp hlA with h1 | h2
        · dsimp only [prefLegs] at h1
          split_ifs at h1 <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at h1
          all_goals rcases h1 with hE | hE <;> exact hxa (hlFst.symm.trans (congrArg Sigma.fst hE))
        · dsimp only [tailLegs] at h2
          split_ifs at h2 <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at h2
          all_goals rcases h2 with hE | hE <;> exact hxa (hlFst.symm.trans (congrArg Sigma.fst hE))
      -- Rearrange `(pA * tA) * (pEs * tEs) = (pA * pEs) * (tA * tEs)`!
      let c := if isSecond then c₂ else c₁
      have hShuffle : GenInvTNEq (multiLongThetaInc len) Prem
          (.mul (.mul (prefExpr ds c a) (tailExpr a))
            (.mul (exprListProd (prefLegs ds) (prefExpr ds c) es) (exprListProd tailLegs tailExpr es)))
          (.cast (by ac_rfl)
            (.mul (.mul (prefExpr ds c a) (exprListProd (prefLegs ds) (prefExpr ds c) es))
              (.mul (tailExpr a) (exprListProd tailLegs tailExpr es)))) := by
        have m1 := GenInvTNEq.mul_assoc (inc := multiLongThetaInc len) (Prem := Prem)
          (prefExpr ds c a) (tailExpr a)
          (.mul (exprListProd (prefLegs ds) (prefExpr ds c) es) (exprListProd tailLegs tailExpr es))
        have m2 := GenInvTNEq.mul_swap_left (inc := multiLongThetaInc len) (Prem := Prem)
          (tailExpr a) (exprListProd (prefLegs ds) (prefExpr ds c) es) (exprListProd tailLegs tailExpr es)
        have m3 := GenInvTNEq.mul_assoc_symm (inc := multiLongThetaInc len) (Prem := Prem)
          (prefExpr ds c a) (exprListProd (prefLegs ds) (prefExpr ds c) es)
          (.mul (tailExpr a) (exprListProd tailLegs tailExpr es))
        exact m1.trans ((GenInvTNEq.cast_congr _ (((GenInvTNEq.mul_congr (.refl _) m2).trans
          (.mul_cast_right _ _ _)).trans ((GenInvTNEq.cast_congr _ m3).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
      dsimp only [exprListProd]
      have s1 := ((GenInvTNEq.mul_congr hHead ih').trans
        ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
      have s2 := mul_sumOut_push_right (inc := multiLongThetaInc len) (Prem := Prem) (Wcut a)
        (Finset.disjoint_of_subset_left
          (s := (es.toFinset.biUnion (prefLegs ds) ∪ es.toFinset.biUnion tailLegs) \ es.toFinset.biUnion Wcut)
          Finset.sdiff_subset hDisjWa)
        (.mul (prefExpr ds c a) (tailExpr a))
        (.sumOut (es.toFinset.biUnion Wcut)
          (.mul (exprListProd (prefLegs ds) (prefExpr ds c) es) (exprListProd tailLegs tailExpr es)))
      have s3 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) (es.toFinset.biUnion Wcut)
        hDisjWes
        (.mul (prefExpr ds c a) (tailExpr a))
        (.mul (exprListProd (prefLegs ds) (prefExpr ds c) es) (exprListProd tailLegs tailExpr es))
      have hL1 : prefLegs ds a ∪ es.toFinset.biUnion (prefLegs ds) = (a :: es).toFinset.biUnion (prefLegs ds) := by
        rw [List.toFinset_cons, Finset.biUnion_insert]
      have hL2 : tailLegs a ∪ es.toFinset.biUnion tailLegs = (a :: es).toFinset.biUnion tailLegs := by
        rw [List.toFinset_cons, Finset.biUnion_insert]
      have hMulCast : GenInvTNEq (multiLongThetaInc len) Prem
          (.mul (.cast hL1 (.mul (prefExpr ds c a) (exprListProd (prefLegs ds) (prefExpr ds c) es)))
            (.cast hL2 (.mul (tailExpr a) (exprListProd tailLegs tailExpr es))))
          (.cast (by rw [hL1, hL2]) (.mul (.mul (prefExpr ds c a) (exprListProd (prefLegs ds) (prefExpr ds c) es))
            (.mul (tailExpr a) (exprListProd tailLegs tailExpr es)))) :=
        ((GenInvTNEq.mul_cast_left hL1 _ _).trans (.cast_congr _ (.mul_cast_right hL2 _ _))).trans (.cast_cast _ _ _)
      have s4 := (GenInvTNEq.sumOut_congr (Wcut a) (s3.trans (.cast_congr _ (.sumOut_congr _
        (hShuffle.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ hMulCast.symm)).trans (.cast_cast _ _ _))))))).trans
        ((GenInvTNEq.sumOut_congr (Wcut a) (.cast_congr _ (.sumOut_cast _ _ _))).trans
          ((GenInvTNEq.sumOut_congr (Wcut a) (.cast_cast _ _ _)).trans (.sumOut_cast _ (Wcut a) _)))
      have s5 := GenInvTNEq.sumOut_sumOut (inc := multiLongThetaInc len) (Prem := Prem)
        (es.toFinset.biUnion Wcut) (Wcut a)
        (.mul (.cast hL1 (.mul (prefExpr ds c a) (exprListProd (prefLegs ds) (prefExpr ds c) es)))
          (.cast hL2 (.mul (tailExpr a) (exprListProd tailLegs tailExpr es))))
      have hWmerge : es.toFinset.biUnion Wcut ∪ Wcut a = (a :: es).toFinset.biUnion Wcut := by
        rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm]
      exact ((GenInvTNEq.cast_congr _ (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
        ((GenInvTNEq.cast_congr _ (s4.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)).trans
        (sumOut_cast_set hWmerge _ _ _)
  -- Step 6: Factor `mlStateExpr` for `isSecond ∈ {false, true}` into `sumOut (univ \ Wleft) (mul (nest ds (subExpr cut c)) (snk * tailProd))`!
  let tailProd := exprListProd tailLegs tailExpr (List.finRange m)
  have hFactorState : ∀ isSecond : Bool,
      let c := if isSecond then c₂ else c₁
      let arm := if isSecond then arm₂ else arm₁
      GenInvTNEq (multiLongThetaInc len) Prem
        (mlStateExpr len c k arm)
        (.cast (by
          rw [Finset.eq_empty_iff_forall_notMem]; intro l hl
          rcases Finset.mem_sdiff.mp hl with ⟨hlIn, hlNot⟩
          have hlWl : l ∈ Wleft := by by_contra h; exact hlNot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          rcases Finset.mem_image.mp hlWl with ⟨i, hiF, rfl⟩
          have hiPos : 0 < (cut i).val := (Finset.mem_filter.mp hiF).2
          rcases Finset.mem_union.mp hlIn with hB | hT
          · rcases Finset.mem_image.mp hB with ⟨x, _, hx⟩
            split_ifs at hx
            · have hxi : x = i := congrArg Sigma.fst hx; subst hxi
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx; have := hlen x; simp [mlLeft, mlRight] at hval; omega
            · have hxi : x = i := congrArg Sigma.fst hx; subst hxi
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx; simp only [mlLeft, Fin.val_zero] at hval; omega
          · rcases Finset.mem_union.mp hT with hSnk | hT'
            · simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlRight] at hSnk
              rcases hSnk with ⟨x, hx⟩; have hxi : x = i := congrArg Sigma.fst hx; subst hxi
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx; have := hlen x; simp [mlLeft] at hval; omega
            · rcases Finset.mem_biUnion.mp hT' with ⟨x, _, hx⟩
              dsimp only [tailLegs] at hx
              by_cases hxd : x ∈ ds
              · simp [hxd] at hx
              · by_cases hx0 : (cut x).val = 0
                · simp only [hxd, hx0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hL | hR
                  · have hix : i = x := congrArg Sigma.fst hL; subst hix; omega
                  · have hix : i = x := congrArg Sigma.fst hR; subst hix
                    have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hR; have := hlen i; simp [mlLeft, mlRight] at hval; omega
                · by_cases hlt : (cut x).val < len x
                  · simp only [hxd, hx0, hlt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with hC | hR
                    · have hix : i = x := congrArg Sigma.fst hC; subst hix
                      have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hC; simp [mlLeft] at hval; omega
                    · have hix : i = x := congrArg Sigma.fst hR; subst hix
                      have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hR; have := hlen i; simp [mlLeft, mlRight] at hval; omega
                  · simp [hxd, hx0, hlt] at hx)
          (.sumOut (Finset.univ \ Wleft)
            (.mul (nest ds hnd hPos (subExpr (multiLongThetaInc len) (mlSrcScope len cut) (mlCutBdry len cut)
              (mlSrcScope_bdry_sub len hlen cut) c))
              (.mul (.factor .snk k) tailProd)))) := by
    intro isSecond
    let c := if isSecond then c₂ else c₁
    let arm := if isSecond then arm₂ else arm₁
    have hPS := hProdSplit (List.finRange m) (List.nodup_finRange m) isSecond
    let Wc := (List.finRange m).toFinset.biUnion Wcut
    have hDisjWcSrc : Disjoint (multiLongThetaInc len .src) Wc := by
      rw [Finset.disjoint_left]; intro l hS hW
      simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft] at hS
      rcases hS with ⟨i, rfl⟩
      rcases Finset.mem_biUnion.mp hW with ⟨x, _, hx⟩
      dsimp only [Wcut] at hx; split_ifs at hx with hc
      · have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (Finset.mem_singleton.mp hx)
        simp at hval; omega
      · exact Finset.notMem_empty _ hx
    have hDisjWcSnk : Disjoint (multiLongThetaInc len .snk) Wc := by
      rw [Finset.disjoint_left]; intro l hS hW
      simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlRight] at hS
      rcases hS with ⟨i, rfl⟩
      rcases Finset.mem_biUnion.mp hW with ⟨x, _, hx⟩
      dsimp only [Wcut] at hx; split_ifs at hx with hc
      · have hE := Finset.mem_singleton.mp hx
        have hix : i = x := congrArg Sigma.fst hE
        subst hix
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE
        simp at hval; omega
      · exact Finset.notMem_empty _ hx
    have hDisjWleftTail : Disjoint (multiLongThetaInc len .snk ∪ (List.finRange m).toFinset.biUnion tailLegs) Wleft := by
      rw [Finset.disjoint_right]; intro l hWl hOut
      rcases Finset.mem_image.mp hWl with ⟨i, hiF, rfl⟩
      have hiPos : 0 < (cut i).val := (Finset.mem_filter.mp hiF).2
      rcases Finset.mem_union.mp hOut with hSnk | hT
      · simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlRight] at hSnk
        rcases hSnk with ⟨x, hx⟩
        have hxi : x = i := congrArg Sigma.fst hx; subst hxi
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx
        have := hlen x; simp [mlLeft] at hval; omega
      · rcases Finset.mem_biUnion.mp hT with ⟨x, _, hx⟩
        dsimp only [tailLegs] at hx
        by_cases hxd : x ∈ ds
        · simp [hxd] at hx
        · by_cases hx0 : (cut x).val = 0
          · simp only [hxd, hx0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hL | hR
            · have hix : i = x := congrArg Sigma.fst hL; subst hix; omega
            · have hix : i = x := congrArg Sigma.fst hR; subst hix
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hR
              have := hlen i; simp [mlLeft, mlRight] at hval; omega
          · by_cases hlt : (cut x).val < len x
            · simp only [hxd, hx0, hlt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hC | hR
              · have hix : i = x := congrArg Sigma.fst hC; subst hix
                have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hC; simp [mlLeft] at hval; omega
              · have hix : i = x := congrArg Sigma.fst hR; subst hix
                have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hR
                have := hlen i; simp [mlLeft, mlRight] at hval; omega
            · simp [hxd, hx0, hlt] at hx
    unfold mlStateExpr
    have a1 := (GenInvTNEq.mul_congr (.refl (.factor (MultiLongSite.snk) k)) hPS).trans (.mul_cast_right _ _ _)
    have a2 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) Wc hDisjWcSnk (.factor (MultiLongSite.snk) k)
      (.mul (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)) tailProd)
    have a3 := (GenInvTNEq.mul_congr (.refl (.factor (MultiLongSite.src) c)) (a1.trans ((GenInvTNEq.cast_congr _ a2).trans (.cast_cast _ _ _)))).trans
      (.mul_cast_right _ _ _)
    have a4 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) Wc hDisjWcSrc (.factor (MultiLongSite.src) c)
      (.mul (.factor (MultiLongSite.snk) k) (.mul (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)) tailProd))
    have hWabsorb : Wc ∪ (Finset.univ : Finset (MultiLongLeg len)) = Wleft ∪ (Finset.univ \ Wleft) := by
      rw [Finset.union_eq_right.mpr (Finset.subset_univ _), Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have a6 : GenInvTNEq (multiLongThetaInc len) Prem (S := ∅)
        (.cast (by ext l; simp) (.sumOut (Finset.univ : Finset (MultiLongLeg len))
          (.mul (.factor .src c) (.mul (.factor .snk k) (exprListProd (fun i => {mlLeft len i, mlRight len i}) arm (List.finRange m))))))
        (.cast (by ext l; simp) (.sumOut (Wleft ∪ (Finset.univ \ Wleft))
          (.mul (.factor .src c) (.mul (.factor .snk k)
            (.mul (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)) tailProd))))) :=
      ((((GenInvTNEq.cast_congr _ (.sumOut_congr (Finset.univ : Finset (MultiLongLeg len))
        (a3.trans ((GenInvTNEq.cast_congr _ a4).trans (.cast_cast _ _ _))))).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_sumOut Wc Finset.univ _)).trans (.cast_cast _ _ _))).trans
        (sumOut_cast_set hWabsorb _ _ _))
    -- Reorder `src * (snk * (prefProd * tailProd))` to `(src * prefProd) * (snk * tailProd)`!
    have hReord : GenInvTNEq (multiLongThetaInc len) Prem
        (.mul (.factor .src c) (.mul (.factor .snk k) (.mul (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)) tailProd)))
        (.cast (by ac_rfl)
          (.mul (.mul (.factor .src c) (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)))
            (.mul (.factor .snk k) tailProd))) := by
      have r1 := GenInvTNEq.mul_swap_left (inc := multiLongThetaInc len) (Prem := Prem)
        (.factor .snk k) (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)) tailProd
      have r2 := (GenInvTNEq.mul_congr (.refl (.factor .src c)) r1).trans (.mul_cast_right _ _ _)
      have r3 := GenInvTNEq.mul_assoc_symm (inc := multiLongThetaInc len) (Prem := Prem)
        (.factor .src c) (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)) (.mul (.factor .snk k) tailProd)
      exact r2.trans ((GenInvTNEq.cast_congr _ r3).trans (.cast_cast _ _ _))
    have b1 := a6.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hReord).trans (.sumOut_cast _ _ _))).trans
      (.cast_cast _ _ _))
    have b2 := GenInvTNEq.sumOut_split (inc := multiLongThetaInc len) (Prem := Prem) Wleft (Finset.univ \ Wleft)
      (.mul (.mul (.factor .src c) (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)))
        (.mul (.factor .snk k) tailProd))
    have b3 := GenInvTNEq.sumOut_mul_pull_right (inc := multiLongThetaInc len) (Prem := Prem) Wleft hDisjWleftTail
      (.mul (.factor MultiLongSite.src c) (exprListProd (prefLegs ds) (prefExpr ds c) (List.finRange m)))
      (.mul (.factor MultiLongSite.snk k) tailProd)
    have b4 := (GenInvTNEq.sumOut_congr (Finset.univ \ Wleft) b3).trans (.sumOut_cast _ _ _)
    have b5 := sumOut_mul_replace_left (W := Finset.univ \ Wleft) _ (hLeftPull ds hnd hPos c)
      (.mul (.factor (MultiLongSite.snk) k) tailProd)
    exact b1.trans ((GenInvTNEq.cast_congr _ (b2.trans ((GenInvTNEq.cast_congr _
      (b4.trans ((GenInvTNEq.cast_congr _ b5).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans
      (.cast_cast _ _ _))
  -- Step 7: One `premiseSwap` on `mlSrcScope len cut` inside `nest ds`!
  have hSwapSub : GenInvTNEq (multiLongThetaInc len) Prem
      (subExpr (multiLongThetaInc len) (mlSrcScope len cut) (mlCutBdry len cut) (mlSrcScope_bdry_sub len hlen cut) c₁)
      (subExpr (multiLongThetaInc len) (mlSrcScope len cut) (mlCutBdry len cut) (mlSrcScope_bdry_sub len hlen cut) c₂) := by
    cases c₁ <;> cases c₂
    · exact .refl _
    · exact .premiseSwap hPremCut (mlSrcScope_bdry_sub len hlen cut)
    · exact (GenInvTNEq.premiseSwap hPremCut (mlSrcScope_bdry_sub len hlen cut)).symm
    · exact .refl _
  exact (hFactorState false).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (hNestCongr ds hnd hPos hSwapSub) (.refl _)))).trans
      (hFactorState true).symm)

/-- **`oneAxisPrefixSwap_decorated` (`16a-prefix-syntax.md`):**
Implements one single-arm history-relation generator `ArmHistRel P i h₁ h₂` inside `mlStateExpr`
while all other arms `j ≠ i` hold arbitrary history representatives! -/
theorem oneAxisPrefixSwap_decorated {m : ℕ} {len : Fin m → ℕ}
    (P : PrefixAnchoredTheta len) (k : Bool)
    (h : ∀ j : Fin m, ArmHist len j) (i : Fin m) (hi' : ArmHist len i)
    (hRel : ArmHistRel P i (h i) hi') :
    GenInvTNEq (multiLongThetaInc len) P.toPrem
      (mlStateExpr len false k (fun j => historyArm_openRect P j false (h j)))
      (mlStateExpr len false k (fun j => historyArm_openRect P j false (if hj : j = i then hj ▸ hi' else h j))) := by
  have hPremAnchor : (mlSrcScope len P.anchor, mlCutBdry len P.anchor) ∈ P.toPrem := by
    rw [← mlSrcScope_boundary len P.hlen P.anchor]
    exact Finset.mem_image.mpr ⟨mlSrcScope len P.anchor, Finset.mem_insert_self _ _, rfl⟩
  let dsAll : List (Fin m) := (Finset.univ.filter (fun j : Fin m => 0 < (P.anchor j).val)).toList
  have hRecolorSrc : ∀ (hSt : ∀ j : Fin m, ArmHist len j) (c₁ c₂ : Bool),
      GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlStateExpr len c₁ k (fun j => historyArm_openRect P j c₁ (hSt j)))
        (mlStateExpr len c₂ k (fun j => historyArm_openRect P j c₂ (hSt j))) := by
    intro hSt c₁ c₂
    refine sourceMinPrefix_swap_decorated P.hlen P.anchor hPremAnchor dsAll (Finset.nodup_toList _)
      (fun j hj => (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2) c₁ c₂ k
      (fun j => (hSt j).1) (fun j => (hSt j).2) _ _ ?_ ?_
    · intro j hj
      have hjP : 0 < (P.anchor j).val := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
      simp only [historyArm_openRect, hjP, ↓reduceDIte]
      exact ⟨.refl _, .refl _⟩
    · intro j hjNot
      have hj0 : (P.anchor j).val = 0 := by
        have : ¬ (0 < (P.anchor j).val) := fun hP =>
          hjNot (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩))
        omega
      left; refine ⟨hj0, ?_⟩
      simp only [historyArm_openRect, show ¬ (0 < (P.anchor j).val) by omega, ↓reduceDIte]; exact .refl _
  generalize hHi : h i = hi₀ at hRel
  cases hRel with
  | @intervalFlip b₀ c w₁ w₂ a b hInt h1 h2 hout =>
    -- Direct interval swap inside arm `i`'s right argument `mlSegExpr`!
    rcases P.hIntValid i (a, b) hInt with ⟨hab, hbLe⟩
    have hPremInt : (mlIntervalScope len i a b, {mlWire len i a (by omega), mlWire len i b hbLe}) ∈ P.toPrem := by
      rw [← mlInterval_boundary len i hab hbLe]
      exact Finset.mem_image.mpr ⟨mlIntervalScope len i a b,
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨(a, b), hInt, rfl⟩⟩))), rfl⟩
    have hIntSwap : GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlSegExpr len i w₁ a b hab hbLe) (mlSegExpr len i w₂ a b hab hbLe) := by
      have s1 := (mlSegExpr_congr (Prem := P.toPrem) i hab hbLe h1).trans (mlSegExpr_const i c hab hbLe)
      have s2 := (mlSegExpr_congr (Prem := P.toPrem) i hab hbLe h2).trans (mlSegExpr_const i (!c) hab hbLe)
      have hSw : GenInvTNEq (multiLongThetaInc len) P.toPrem
          (subExpr (multiLongThetaInc len) (mlIntervalScope len i a b) {mlWire len i a (by omega), mlWire len i b hbLe} (mlInterval_bdry_sub len i hab hbLe) c)
          (subExpr (multiLongThetaInc len) (mlIntervalScope len i a b) {mlWire len i a (by omega), mlWire len i b hbLe} (mlInterval_bdry_sub len i hab hbLe) (!c)) := by
        cases c
        · exact .premiseSwap hPremInt (mlInterval_bdry_sub len i hab hbLe)
        · exact (GenInvTNEq.premiseSwap hPremInt (mlInterval_bdry_sub len i hab hbLe)).symm
      exact s1.trans (hSw.trans s2.symm)
    have hFullSegSwap : GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlSegExpr len i w₁ 0 (len i) (P.hlen i) le_rfl)
        (mlSegExpr len i w₂ 0 (len i) (P.hlen i) le_rfl) := by
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hbL : b = len i
        · subst hbL; exact hIntSwap
        · have hblt : b < len i := by omega
          exact (mlSegExpr_split i w₁ hab hblt le_rfl).trans
            ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hIntSwap
              (mlSegExpr_congr i hblt le_rfl (fun k hk _ => hout k (Or.inr hk)))))).trans
              (mlSegExpr_split i w₂ hab hblt le_rfl).symm)
      · have hapos : 0 < a := by omega
        by_cases hbL : b = len i
        · subst hbL
          exact (mlSegExpr_split i w₁ hapos hab le_rfl).trans
            ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr
              (mlSegExpr_congr i hapos (le_of_lt hab) (fun k _ hk => hout k (Or.inl hk))) hIntSwap))).trans
              (mlSegExpr_split i w₂ hapos hab le_rfl).symm)
        · have hblt : b < len i := by omega
          have hMid := (mlSegExpr_split i w₁ hab hblt le_rfl).trans
            ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hIntSwap
              (mlSegExpr_congr i hblt le_rfl (fun k hk _ => hout k (Or.inr hk)))))).trans
              (mlSegExpr_split i w₂ hab hblt le_rfl).symm)
          exact (mlSegExpr_split i w₁ hapos (lt_trans hab hblt) le_rfl).trans
            ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr
              (mlSegExpr_congr i hapos (by omega) (fun k _ hk => hout k (Or.inl hk))) hMid))).trans
              (mlSegExpr_split i w₂ hapos (lt_trans hab hblt) le_rfl).symm)
    refine .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
      (exprListProd_congr _ fun j _ => ?_))))
    by_cases hji : j = i
    · subst hji
      rw [hHi]
      simp only [↓reduceDIte, historyArm_openRect]
      split_ifs with hs
      · exact .cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) (.cast_congr _ hFullSegSwap))
      · exact .cast_congr _ hFullSegSwap
    · simp only [hji, ↓reduceDIte]; exact .refl _
  | @emptyAnchor h0 w =>
    refine .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
      (exprListProd_congr _ fun j _ => ?_))))
    by_cases hji : j = i
    · subst hji
      rw [hHi]
      simp only [↓reduceDIte, historyArm_openRect, show ¬ (0 < (P.anchor j).val) by omega, ↓reduceDIte]
      exact .refl _
    · simp only [hji, ↓reduceDIte]; exact .refl _
  | @prefixSwap t ht w₁ w₂ h1 h2 htail =>
    -- Source extension cut `cut' := Function.update P.anchor i t`!
    let cut' : ∀ j : Fin m, Fin (len j + 1) := fun j => if hj : j = i then hj ▸ t else P.anchor j
    have hPremExt : (mlSrcScope len cut', mlCutBdry len cut') ∈ P.toPrem := by
      rw [← mlSrcScope_boundary len P.hlen cut']
      exact Finset.mem_image.mpr ⟨mlSrcScope len cut',
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩))), rfl⟩
    let dsOther : List (Fin m) :=
      ((Finset.univ.erase i).filter (fun j : Fin m => 0 < (P.anchor j).val)).toList
    -- Helper: collapse `historyArm_openRect P i c (c, w)` to plain `mlSegExpr i w 0 (len i)` when `w` starts with `c^{anchor i}`!
    have hCollapseI : ∀ (c : Bool) (w : Fin (len i) → Bool),
        (∀ idx : Fin (len i), idx.val < (P.anchor i).val → w idx = c) →
        GenInvTNEq (multiLongThetaInc len) P.toPrem
          (historyArm_openRect P i c (c, w))
          (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
            (mlSegExpr len i w 0 (len i) (P.hlen i) le_rfl)) := by
      intro c w hwPref
      by_cases hs : 0 < (P.anchor i).val
      · by_cases hsLt : (P.anchor i).val < len i
        · -- Pull tail `[(P.anchor i).val, len i)` out of right flank, collapse `P_i^c J_{P_i^c} P_i^c = P_i^c`, re-merge!
          have hPull := properSuffix_pull_right (Prem := P.toPrem) P i hs c (c, w) hs hsLt
          have hPrefEq : GenInvTNEq (multiLongThetaInc len) P.toPrem
              (mlSegExpr len i w 0 (P.anchor i).val hs (le_of_lt hsLt))
              (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (le_of_lt hsLt)) :=
            mlSegExpr_congr i hs (le_of_lt hsLt) (fun k _ hk => hwPref k hk)
          have hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
            rw [Finset.disjoint_singleton]; intro hE
            have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
          have hSelf : GenInvTNEq (multiLongThetaInc len) P.toPrem
              (.genInvContr (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩})
                (S₁ := {mlLeft len i}) (S₂ := {mlWire len i (P.anchor i).val (le_of_lt hsLt)})
                hRC hRC hRC hRC
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i w 0 (P.anchor i).val hs (le_of_lt hsLt))))
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i w 0 (P.anchor i).val hs (le_of_lt hsLt))) :=
            (GenInvTNEq.genInv_congr hRC hRC hRC hRC (.refl _) (.refl _) (.cast_congr _ hPrefEq)).trans
              ((GenInvTNEq.genInv_self hRC _).trans (.cast_congr _ hPrefEq.symm))
          exact (hPull.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
            ((GenInvTNEq.mul_congr hSelf (.refl _)).trans (.mul_cast_left _ _ _))).trans
            (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))).trans ((GenInvTNEq.cast_cast _ _ _).symm.trans
            (.cast_congr _ (mlSegExpr_split i w hs hsLt le_rfl).symm))
        · -- `(P.anchor i).val = len i`: direct `genInv_self`!
          have hsFull : (P.anchor i).val = len i := by have := (P.anchor i).isLt; omega
          unfold historyArm_openRect
          simp only [hs, ↓reduceDIte]
          have hSegEq : GenInvTNEq (multiLongThetaInc len) P.toPrem
              (S := {mlLeft len i} ∪ {⟨i, P.anchor i⟩})
              (.cast (by
                have hCR : (⟨i, P.anchor i⟩ : MultiLongLeg len) = mlRight len i := by
                  simp only [mlRight]; congr 1; exact Fin.ext hsFull
                ext l; simp [mlLeft, mlRight, mlWire, Fin.last, hCR])
                (mlSegExpr len i w 0 (len i) (P.hlen i) le_rfl))
              (.cast (by ext l; simp [mlLeft, mlWire])
                (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt))) := by
            have h1 := mlSegExpr_congr (Prem := P.toPrem) i (P.hlen i) le_rfl (fun k _ _ => hwPref k (by omega))
            have hAux : ∀ (b1 b2 : ℕ) (hb : b1 = b2) (h1 : 0 < b1) (h2 : 0 < b2) (hl1 : b1 ≤ len i) (hl2 : b2 ≤ len i)
                (hEq : ({mlWire len i 0 (Nat.zero_le _), mlWire len i b1 hl1} : Finset (MultiLongLeg len)) =
                  {mlWire len i 0 (Nat.zero_le _), mlWire len i b2 hl2}),
                GenInvTNEq (multiLongThetaInc len) P.toPrem
                  (.cast hEq (mlSegExpr len i (fun _ => c) 0 b1 h1 hl1))
                  (mlSegExpr len i (fun _ => c) 0 b2 h2 hl2) := by
              intro _ _ hb _ _ _ _ _; subst hb; exact .cast_rfl _
            exact (GenInvTNEq.cast_congr _ h1).trans ((GenInvTNEq.cast_cast _ _ _).symm.trans
              (.cast_congr _ (hAux (len i) (P.anchor i).val hsFull.symm (P.hlen i) hs le_rfl _
                (by ext l; simp [mlWire, hsFull]))))
          have hCeq : ({⟨i, P.anchor i⟩} : Finset (MultiLongLeg len)) = {mlRight len i} := by
            congr 1; simp only [mlRight]; congr 1; exact Fin.ext hsFull
          have hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
            rw [Finset.disjoint_singleton]; intro hE
            have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
          have hRS : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlRight len i} := by
            rw [Finset.disjoint_singleton]; intro hE
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
          have hSelf : GenInvTNEq (multiLongThetaInc len) P.toPrem (S := {mlLeft len i, mlRight len i})
              (.cast (by ext l; simp) (.genInvContr (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩})
                (S₁ := {mlLeft len i}) (S₂ := {mlRight len i}) hRC hRC hRS hRS
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i w 0 (len i) (P.hlen i) le_rfl))))
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i w 0 (len i) (P.hlen i) le_rfl)) := by
            have hSubS2 := genInvContr_cast_S2 (inc := multiLongThetaInc len) (Prem := P.toPrem)
              (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩}) (S₁ := {mlLeft len i}) (T := {mlLeft len i, mlRight len i})
              hCeq.symm hRC hRC hRS hRS hRC hRC (by ext l; simp) (by rw [hCeq]; ext l; simp)
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i w 0 (len i) (P.hlen i) le_rfl))
            have hArg : GenInvTNEq (multiLongThetaInc len) P.toPrem (S := {mlLeft len i} ∪ {⟨i, P.anchor i⟩})
                (.cast (show ({mlLeft len i} : Finset (MultiLongLeg len)) ∪ {mlRight len i} = {mlLeft len i} ∪ {⟨i, P.anchor i⟩} by rw [hCeq])
                  (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i w 0 (len i) (P.hlen i) le_rfl)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt))) :=
              (GenInvTNEq.cast_cast _ _ _).trans hSegEq
            have hFinish : GenInvTNEq (multiLongThetaInc len) P.toPrem
                (S := {mlLeft len i, mlRight len i})
                (.cast (show ({mlWire len i 0 (Nat.zero_le _), mlWire len i (P.anchor i).val (Nat.le_of_lt_succ (P.anchor i).isLt)} : Finset (MultiLongLeg len)) = {mlLeft len i, mlRight len i} by
                    rw [← Finset.singleton_union, ← hCeq]; ext l; simp [mlLeft, mlWire])
                  (mlSegExpr len i (fun _ => c) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (show ({mlWire len i 0 (Nat.zero_le _), mlWire len i (len i) le_rfl} : Finset (MultiLongLeg len)) = {mlLeft len i, mlRight len i} by
                    ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
                  (mlSegExpr len i w 0 (len i) (P.hlen i) le_rfl)) :=
              ((GenInvTNEq.cast_cast (by ext l; simp [mlLeft, mlWire])
                (show ({mlLeft len i} : Finset (MultiLongLeg len)) ∪ {⟨i, P.anchor i⟩} = {mlLeft len i, mlRight len i} by rw [hCeq]; ext l; simp) _).symm.trans
                (.cast_congr _ hSegEq.symm)).trans (.cast_cast _ _ _)
            exact (hSubS2.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr hRC hRC hRC hRC (.refl _) (.refl _) hArg)).trans
              ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_self hRC _)).trans (.cast_cast _ _ _)))).trans hFinish
          exact hSelf
      · unfold historyArm_openRect; simp only [hs, ↓reduceDIte]; exact .refl _
    -- Build the two intermediate arm families with arm `i` collapsed to plain `w₁` / `w₂`!
    let armMid1 : ∀ j : Fin m, TNExpr (multiLongThetaInc len) {mlLeft len j, mlRight len j} :=
      fun j => if hj : j = i then hj ▸ (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
        (mlSegExpr len i w₁ 0 (len i) (P.hlen i) le_rfl)) else historyArm_openRect P j false (h j)
    let armMid2 : ∀ j : Fin m, TNExpr (multiLongThetaInc len) {mlLeft len j, mlRight len j} :=
      fun j => if hj : j = i then hj ▸ (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
        (mlSegExpr len i w₂ 0 (len i) (P.hlen i) le_rfl)) else historyArm_openRect P j true (h j)
    have hStep1 : GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlStateExpr len false k (fun j => historyArm_openRect P j false (h j)))
        (mlStateExpr len false k armMid1) := by
      refine .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
        (exprListProd_congr _ fun j _ => ?_))))
      by_cases hji : j = i
      · subst hji; simp only [armMid1, ↓reduceDIte]
        rw [hHi]; exact hCollapseI false w₁ (fun idx hidx => h1 idx (lt_of_lt_of_le hidx (P.hExtGe j t ht)))
      · simp only [armMid1, hji, ↓reduceDIte]; exact .refl _
    -- Step 2: Apply `sourceMinPrefix_swap_decorated` on `cut'` with decorations on `dsOther`!
    have hStep2 : GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlStateExpr len false k armMid1) (mlStateExpr len true k armMid2) := by
      refine sourceMinPrefix_swap_decorated P.hlen cut' hPremExt dsOther (Finset.nodup_toList _)
        (fun j hj => by
          have h1' := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
          have hne : j ≠ i := (Finset.mem_erase.mp h1'.1).1
          simp [cut', hne, h1'.2])
        false true k (fun j => (h j).1) (fun j => (h j).2) armMid1 armMid2 ?_ ?_
      · intro j hj
        have h1' := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
        have hne : j ≠ i := (Finset.mem_erase.mp h1'.1).1
        simp only [armMid1, armMid2, hne, ↓reduceDIte, historyArm_openRect, h1'.2]
        have hCutJ : cut' j = P.anchor j := by simp [cut', hne]
        let hRCof (x : Fin (len j + 1)) (hx : 0 < x.val) : Disjoint ({mlLeft len j} : Finset (MultiLongLeg len)) {⟨j, x⟩} := by
          rw [Finset.disjoint_singleton]; intro hE
          have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
        let hRS : Disjoint ({mlLeft len j} : Finset (MultiLongLeg len)) {mlRight len j} := by
          rw [Finset.disjoint_singleton]; intro hE
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := P.hlen j; simp [mlLeft, mlRight] at hval; omega
        have hAux : ∀ (a b : Fin (len j + 1)) (hab : a = b) (ha : 0 < a.val) (hb : 0 < b.val) (c : Bool),
            GenInvTNEq (multiLongThetaInc len) P.toPrem (S := {mlLeft len j, mlRight len j})
              (.cast (by ext l; simp) (.genInvContr (R := {mlLeft len j}) (C := {⟨j, a⟩})
                (S₁ := {mlLeft len j}) (S₂ := {mlRight len j}) (hRCof a ha) (hRCof a ha) hRS hRS
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len j (fun _ => c) 0 a.val ha (Nat.le_of_lt_succ a.isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len j (fun _ => (h j).1) 0 a.val ha (Nat.le_of_lt_succ a.isLt)))
                (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len j (h j).2 0 (len j) (P.hlen j) le_rfl))))
              (.cast (by ext l; simp) (.genInvContr (R := {mlLeft len j}) (C := {⟨j, b⟩})
                (S₁ := {mlLeft len j}) (S₂ := {mlRight len j}) (hRCof b hb) (hRCof b hb) hRS hRS
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len j (fun _ => c) 0 b.val hb (Nat.le_of_lt_succ b.isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len j (fun _ => (h j).1) 0 b.val hb (Nat.le_of_lt_succ b.isLt)))
                (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len j (h j).2 0 (len j) (P.hlen j) le_rfl)))) := by
          intro _ _ hab _ _ _; subst hab; exact .refl _
        exact ⟨hAux (P.anchor j) (cut' j) hCutJ.symm _ _ false, hAux (P.anchor j) (cut' j) hCutJ.symm _ _ true⟩
      · intro j hjNot
        by_cases hji : j = i
        · subst hji
          have hCutSelf : cut' j = t := by
            dsimp only [cut']; exact dite_eq_left_of_eq_true (eq_true rfl)
          simp only [armMid1, armMid2, ↓reduceDIte]
          by_cases ht0 : (cut' j).val = 0
          · left; refine ⟨ht0, .cast_congr _ (mlSegExpr_congr j (P.hlen j) le_rfl (fun idx _ _ => htail idx (by rw [← hCutSelf]; omega)))⟩
          · by_cases htLt : (cut' j).val < len j
            · right; left
              have htPos : 0 < (cut' j).val := by omega
              have hCastTail : ({mlWire len j (cut' j).val (le_of_lt htLt), mlWire len j (len j) le_rfl} : Finset (MultiLongLeg len)) =
                  {⟨j, cut' j⟩, mlRight len j} := by ext l; simp [mlRight, mlWire, Fin.last]
              refine ⟨htPos, htLt,
                .cast hCastTail (mlSegExpr len j w₁ (cut' j).val (len j) htLt le_rfl), ?_, ?_⟩
              · have sp := mlSegExpr_split (Prem := P.toPrem) j w₁ htPos htLt le_rfl
                have hP1 := mlSegExpr_congr (Prem := P.toPrem) j htPos (le_of_lt htLt) (fun idx _ hk => h1 idx (by rw [← hCutSelf]; exact hk))
                exact ((GenInvTNEq.cast_congr _ sp).trans (.cast_cast _ _ _)).trans
                  ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ ((GenInvTNEq.mul_congr hP1 (.refl _)).trans
                    (GenInvTNEq.cast_move_right _ (GenInvTNEq.mul_cast_right hCastTail _ _).symm))).trans
                    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
              · have sp := mlSegExpr_split (Prem := P.toPrem) j w₂ htPos htLt le_rfl
                have hP2 := mlSegExpr_congr (Prem := P.toPrem) j htPos (le_of_lt htLt) (fun idx _ hk => h2 idx (by rw [← hCutSelf]; exact hk))
                have hT := mlSegExpr_congr (Prem := P.toPrem) j htLt le_rfl (fun idx hk _ => (htail idx (by rw [← hCutSelf]; exact hk)).symm)
                exact ((GenInvTNEq.cast_congr _ sp).trans (.cast_cast _ _ _)).trans
                  ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ ((GenInvTNEq.mul_congr hP2 hT).trans
                    (GenInvTNEq.cast_move_right _ (GenInvTNEq.mul_cast_right hCastTail _ _).symm))).trans
                    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
            · right; right
              have htFull : (cut' j).val = len j := by have := (cut' j).isLt; omega
              refine ⟨htFull,
                .cast_congr _ (mlSegExpr_congr j (P.hlen j) le_rfl (fun idx _ _ => h1 idx (by rw [← hCutSelf]; omega))),
                .cast_congr _ (mlSegExpr_congr j (P.hlen j) le_rfl (fun idx _ _ => h2 idx (by rw [← hCutSelf]; omega)))⟩
        · have hj0 : (P.anchor j).val = 0 := by
            have : ¬ (0 < (P.anchor j).val) := fun hP =>
              hjNot (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hP⟩))
            omega
          left; refine ⟨by simp [cut', hji, hj0], ?_⟩
          simp only [armMid1, armMid2, hji, ↓reduceDIte, historyArm_openRect, show ¬ (0 < (P.anchor j).val) by omega, ↓reduceDIte]
          exact .refl _
    -- Step 3: Re-insert arm `i`'s projector at world `true`, then recolor source `true → false`!
    have hStep3 : GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlStateExpr len true k armMid2)
        (mlStateExpr len true k (fun j => historyArm_openRect P j true (if hj : j = i then hj ▸ (true, w₂) else h j))) := by
      refine .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
        (exprListProd_congr _ fun j _ => ?_))))
      by_cases hji : j = i
      · subst hji; simp only [armMid2, ↓reduceDIte]
        exact (hCollapseI true w₂ (fun idx hidx => h2 idx (lt_of_lt_of_le hidx (P.hExtGe j t ht)))).symm
      · simp only [armMid2, hji, ↓reduceDIte]; exact .refl _
    have hStep4 := hRecolorSrc (fun j => if hj : j = i then hj ▸ (true, w₂) else h j) true false
    exact hStep1.trans (hStep2.trans (hStep3.trans hStep4))

private noncomputable def mlRightNest {m : ℕ} {len : Fin m → ℕ}
    (P : PrefixAnchoredTheta len) (r : ∀ i : Fin m, Fin (len i + 1)) (hTag : Fin m → Bool) :
    ∀ (l : List (Fin m)), l.Nodup → (∀ i ∈ l, (r i).val = 0 ∧ 0 < (P.anchor i).val) →
      TNExpr (multiLongThetaInc len) (mlCutBdry len r) →
      TNExpr (multiLongThetaInc len) (mlCutBdry len r)
  | [], _, _, base => base
  | i :: rest, hndL, hCondL, base =>
    have hiCond := hCondL i (List.mem_cons_self ..)
    have hiR0 : r i = 0 := Fin.ext hiCond.1
    have hiPos : 0 < (P.anchor i).val := hiCond.2
    let inner := mlRightNest P r hTag rest (List.nodup_cons.mp hndL).2
      (fun x hx => hCondL x (List.mem_cons_of_mem i hx)) base
    let R : Finset (MultiLongLeg len) := {mlLeft len i}
    let C : Finset (MultiLongLeg len) := {⟨i, P.anchor i⟩}
    let S₂ : Finset (MultiLongLeg len) := mlCutBdry len r \ R
    have hRC : Disjoint R C := by
      rw [Finset.disjoint_singleton]; intro hE
      have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
    have hRS₂ : Disjoint R S₂ := by simp [R, S₂]
    have hIn2 : mlCutBdry len r = R ∪ S₂ := by
      ext l; simp only [R, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hl : l = mlLeft len i
      · subst hl
        simp only [true_or, iff_true, mlCutBdry, mlLeft, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, by rw [hiR0]⟩
      · simp [hl]
    .cast hIn2.symm (.genInvContr hRC hRC hRS₂ hRS₂
      (.cast (by ext l; simp [R, C, mlLeft, mlWire])
        (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
      (.cast (by ext l; simp [R, C, mlLeft, mlWire])
        (mlSegExpr len i (fun _ => hTag i) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
      (.cast hIn2 inner))

set_option maxHeartbeats 800000 in
/-- **`fullSuffixBatch_exactSinkSwap` (`16a-prefix-syntax.md`):**
Compiles a single forward sink-cut edge at `r ∈ P.sinkCuts` using `properSuffix_pull_right`
on proper-prefix decorated arms and nested right-side inverse transformations on fully-included
decorated arms (`r i = 0 ∧ 0 < anchor i`)! -/
theorem fullSuffixBatch_exactSinkSwap {m : ℕ} {len : Fin m → ℕ}
    (P : PrefixAnchoredTheta len)
    (r : ∀ i : Fin m, Fin (len i + 1)) (hr : r ∈ P.sinkCuts)
    (h₀ h₁ : ∀ i : Fin m, ArmHist len i)
    (hTag : ∀ i : Fin m, (h₀ i).1 = (h₁ i).1)
    (hPref : ∀ i (idx : Fin (len i)), idx.val < (r i).val → (h₀ i).2 idx = (h₁ i).2 idx)
    (hSuf0 : ∀ i (idx : Fin (len i)), (r i).val ≤ idx.val → (h₀ i).2 idx = false)
    (hSuf1 : ∀ i (idx : Fin (len i)), (r i).val ≤ idx.val → (h₁ i).2 idx = true) :
    GenInvTNEq (multiLongThetaInc len) P.toPrem
      (mlStateExpr len false false (fun i => historyArm_openRect P i false (h₀ i)))
      (mlStateExpr len false true (fun i => historyArm_openRect P i false (h₁ i))) := by
  classical
  have hPremSink : (mlSnkScope len r, mlCutBdry len r) ∈ P.toPrem := by
    rw [← mlSnkScope_boundary len P.hlen r]
    exact Finset.mem_image.mpr ⟨mlSnkScope len r,
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)), rfl⟩
  -- Fully-included decorated arms `dsFull = {i | (r i).val = 0 ∧ 0 < (P.anchor i).val}`!
  let dsFull : List (Fin m) :=
    (Finset.univ.filter (fun i : Fin m => (r i).val = 0 ∧ 0 < (P.anchor i).val)).toList
  have hndFull : dsFull.Nodup := Finset.nodup_toList _
  -- Right-side nested inverse transformations on `dsFull` applied to `subExpr (mlSnkScope len r) (mlCutBdry len r) k`:
  -- Replaces `⟨i, r i⟩ = mlLeft i` by `mlLeft i` (preserves `mlCutBdry len r`!).
  let rightNest := mlRightNest P r (fun i => (h₀ i).1)
  have hRightNestCongr : ∀ (l : List (Fin m)) (hndL : l.Nodup) (hCondL : ∀ i ∈ l, (r i).val = 0 ∧ 0 < (P.anchor i).val)
      {e₁ e₂ : TNExpr (multiLongThetaInc len) (mlCutBdry len r)},
      GenInvTNEq (multiLongThetaInc len) P.toPrem e₁ e₂ →
      GenInvTNEq (multiLongThetaInc len) P.toPrem (rightNest l hndL hCondL e₁) (rightNest l hndL hCondL e₂) := by
    intro l; induction l with
    | nil => intro _ _ _ _ h; dsimp only [rightNest, mlRightNest]; exact h
    | cons i rest ih =>
      intro hndL hCondL _ _ h
      dsimp only [rightNest, mlRightNest]
      exact .cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) (.cast_congr _ (ih _ _ h)))
  -- Suffix factor on arm `i` for `i ∈ l` (full decorated arm with right leaf `k`) vs `i ∉ l` (plain monochrome suffix `[r i, len i)` when `r i < len i`, else `1`):
  let sufLegs (l : List (Fin m)) (i : Fin m) : Finset (MultiLongLeg len) :=
    if i ∈ l then {mlLeft len i, mlRight len i}
    else if (r i).val < len i then {⟨i, r i⟩, mlRight len i}
    else ∅
  let sufExpr (l : List (Fin m)) (k : Bool) (i : Fin m) : TNExpr (multiLongThetaInc len) (sufLegs l i) :=
    if hi : i ∈ l then
      if hP : 0 < (P.anchor i).val then
        let hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
          rw [Finset.disjoint_singleton]; intro hE
          have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
        let hRS : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlRight len i} := by
          rw [Finset.disjoint_singleton]; intro hE
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
        .cast (by simp [sufLegs, hi]) (.genInvContr hRC hRC hRS hRS
          (.cast (by ext x; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hP (Nat.le_of_lt_succ (P.anchor i).isLt)))
          (.cast (by ext x; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => (h₀ i).1) 0 (P.anchor i).val hP (Nat.le_of_lt_succ (P.anchor i).isLt)))
          (.cast (by ext x; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl)))
      else
        .cast (by simp [sufLegs, hi, mlLeft, mlRight, mlWire, Fin.last])
          (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl)
    else if hlt : (r i).val < len i then
      .cast (by simp only [sufLegs, hi, hlt, ↓reduceIte]; ext x; simp [mlRight, mlWire, Fin.last])
        (mlSegExpr len i (fun _ => k) (r i).val (len i) hlt le_rfl)
    else
      .cast (by simp only [sufLegs, hi, hlt, ↓reduceIte]) .one
  let Wright : Finset (MultiLongLeg len) :=
    (Finset.univ.filter (fun i : Fin m => (r i).val < len i)).image (mlRight len)
  -- Right pull-through lemma (exact mirror of `hLeftPull`!):
  have hRightPull : ∀ (l : List (Fin m)) (hndL : l.Nodup) (hCondL : ∀ i ∈ l, (r i).val = 0 ∧ 0 < (P.anchor i).val) (k : Bool),
      GenInvTNEq (multiLongThetaInc len) P.toPrem
        (rightNest l hndL hCondL (subExpr (multiLongThetaInc len) (mlSnkScope len r) (mlCutBdry len r)
          (mlSnkScope_bdry_sub len P.hlen r) k))
        (.cast (by
          ext ⟨j, t⟩
          simp only [Finset.mem_sdiff, Finset.mem_union, multiLongThetaInc, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset, List.mem_finRange,
            Wright, Finset.mem_filter, mlCutBdry, mlLeft, mlRight, sufLegs]
          by_cases hjl : j ∈ l
          · have hj0 : r j = 0 := Fin.ext (hCondL j hjl).1
            have hjLt : (r j).val < len j := by rw [(hCondL j hjl).1]; exact P.hlen j
            constructor
            · rintro ⟨(⟨x, hx⟩ | ⟨x, hx⟩), hnot⟩
              · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
                exact absurd ⟨x, hjLt, hx⟩ hnot
              · by_cases hxj : x = j
                · subst hxj; simp only [hjl, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hL | hR
                  · exact ⟨x, by rw [hj0]; exact hL.symm⟩
                  · exact absurd ⟨x, hjLt, hR.symm⟩ hnot
                · exfalso
                  split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
                  all_goals rcases hx with hE | hE <;> exact hxj (congrArg Sigma.fst hE).symm
            · rintro ⟨x, hx⟩
              have hxj : x = j := congrArg Sigma.fst hx; subst hxj
              have htEq : r x = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hx); subst htEq
              refine ⟨Or.inr ⟨x, by simp [hjl, hj0]⟩, fun ⟨y, _, hy⟩ => ?_⟩
              have hEq : (⟨y, Fin.last (len y)⟩ : MultiLongLeg len) = ⟨x, r x⟩ := hy
              have hyx : y = x := congrArg Sigma.fst hEq; subst hyx
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hEq
              simp [hj0] at hval; have := P.hlen y; omega
          · by_cases hjLt : (r j).val < len j
            · constructor
              · rintro ⟨(⟨x, hx⟩ | ⟨x, hx⟩), hnot⟩
                · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
                  exact absurd ⟨x, hjLt, hx⟩ hnot
                · by_cases hxj : x = j
                  · subst hxj; simp only [hjl, hjLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with hC | hR
                    · exact ⟨x, hC.symm⟩
                    · exact absurd ⟨x, hjLt, hR.symm⟩ hnot
                  · exfalso
                    split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
                    all_goals rcases hx with hE | hE <;> exact hxj (congrArg Sigma.fst hE).symm
              · rintro ⟨x, hx⟩
                have hxj : x = j := congrArg Sigma.fst hx; subst hxj
                have htEq : r x = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hx); subst htEq
                refine ⟨Or.inr ⟨x, by simp [hjl, hjLt]⟩, fun ⟨y, _, hy⟩ => ?_⟩
                have hyx : y = x := congrArg Sigma.fst hy; subst hyx
                have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hy
                simp at hval; omega
            · have hjEnd : r j = Fin.last (len j) := Fin.ext (by have := (r j).isLt; simp; omega)
              constructor
              · rintro ⟨(⟨x, hx⟩ | ⟨x, hx⟩), _⟩
                · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
                  exact ⟨x, by rw [hjEnd]; exact hx⟩
                · exfalso
                  by_cases hxj : x = j
                  · subst hxj; simp [hjl, hjLt] at hx
                  · split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
                    all_goals rcases hx with hE | hE <;> exact hxj (congrArg Sigma.fst hE).symm
              · rintro ⟨x, hx⟩
                have hxj : x = j := congrArg Sigma.fst hx; subst hxj
                have htEq : r x = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hx); subst htEq
                refine ⟨Or.inl ⟨x, by rw [hjEnd]⟩, fun ⟨y, hyLt, hy⟩ => ?_⟩
                have hyx : y = x := congrArg Sigma.fst hy; subst hyx; exact hjLt hyLt)
          (.sumOut Wright (.mul (.factor .snk k) (exprListProd (sufLegs l) (sufExpr l k) (List.finRange m))))) := by
    intro l; induction l with
    | nil =>
      intro _ _ k
      dsimp only [rightNest, mlRightNest]
      have hListMerge : ∀ (ls : List (Fin m)), ls.Nodup →
          GenInvTNEq (multiLongThetaInc len) P.toPrem
            (exprListProd (sufLegs []) (sufExpr [] k) ls)
            (.cast (by
              ext ⟨j, t⟩
              simp only [Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset, sufLegs,
                List.not_mem_nil, ↓reduceIte]
              constructor
              · rintro ⟨⟨e, ⟨x, hx, hex⟩, hle⟩, hnot⟩
                rcases Finset.mem_image.mp hex with ⟨idx, hidx, rfl⟩
                have hxLt : (r x).val < len x := by have := (Finset.mem_filter.mp hidx).2; omega
                refine ⟨x, hx, ?_⟩
                simp only [hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
                by_contra hNeither; push Not at hNeither
                apply hnot
                refine ⟨x, hx, ⟨MultiLongSite.arm x idx, hex, hle⟩, fun hOr => ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hOr
                rcases hOr with hC | hR
                · exact hNeither.1 hC
                · exact hNeither.2 hR
              · rintro ⟨x, hx, hIn⟩
                by_cases hxLt : (r x).val < len x
                · simp only [hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hIn
                  have hSub := mlInterval_bdry_sub len x hxLt le_rfl
                  have hInB : (⟨j, t⟩ : MultiLongLeg len) ∈ (mlIntervalScope len x (r x).val (len x)).biUnion (multiLongThetaInc len) :=
                    hSub (by simp only [Finset.mem_insert, Finset.mem_singleton, mlRight, mlWire, Fin.last] at hIn ⊢; exact hIn)
                  rcases Finset.mem_biUnion.mp hInB with ⟨e, he, hle⟩
                  refine ⟨⟨e, ⟨x, hx, he⟩, hle⟩, ?_⟩
                  rintro ⟨y, _, ⟨e', he', hle'⟩, hyNot⟩
                  rcases Finset.mem_image.mp he' with ⟨idx', _, rfl⟩
                  have hyx : y = x := by
                    simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle'
                    rcases hle' with h | h
                    · rcases hIn with hC | hR
                      · exact congrArg Sigma.fst (h.symm.trans hC)
                      · exact congrArg Sigma.fst (h.symm.trans hR)
                    · rcases hIn with hC | hR
                      · exact congrArg Sigma.fst (h.symm.trans hC)
                      · exact congrArg Sigma.fst (h.symm.trans hR)
                  subst hyx; apply hyNot; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hIn
                · simp [hxLt] at hIn)
              (.sumOut (ls.toFinset.biUnion fun x =>
                  (mlIntervalScope len x (r x).val (len x)).biUnion (multiLongThetaInc len) \
                    {⟨x, r x⟩, mlRight len x})
                (finsetProdExpr (multiLongThetaInc len)
                  (ls.toFinset.biUnion fun x => mlIntervalScope len x (r x).val (len x)) k))) := by
        intro ls; induction ls with
        | nil =>
          intro _
          dsimp only [exprListProd]
          have hFP : GenInvTNEq (multiLongThetaInc len) P.toPrem
              (finsetProdExpr (multiLongThetaInc len) (∅ : Finset (MultiLongSite len)) k)
              (.cast (by simp) .one) := by
            unfold finsetProdExpr
            have hPerm : (∅ : Finset (MultiLongSite len)).toList.Perm [] := by rw [Finset.toList_empty]
            have h1 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := P.toPrem) k hPerm
            dsimp only [listProdExpr] at h1
            exact ((GenInvTNEq.cast_congr _ h1).trans (.cast_congr _ (.cast_cast _ _ _))).trans (.cast_cast _ _ _)
          have hS := ((GenInvTNEq.sumOut_congr (∅ : Finset (MultiLongLeg len)) hFP).trans
            (.sumOut_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ (.sumOut_empty _)).trans (.cast_cast _ _ _))
          have hAux : ∀ (S₁ S₂ : Finset (MultiLongSite len)) (hS1 : S₁ = S₂)
              (W₁ W₂ : Finset (MultiLongLeg len)) (hW1 : W₁ = W₂),
              GenInvTNEq (multiLongThetaInc len) P.toPrem
                (.sumOut W₁ (finsetProdExpr (multiLongThetaInc len) S₁ k))
                (.cast (by rw [hS1, hW1]) (.sumOut W₂ (finsetProdExpr (multiLongThetaInc len) S₂ k))) := by
            intro _ _ hS1 _ _ hW1; subst hS1; subst hW1; exact (GenInvTNEq.cast_rfl _).symm
          exact (((GenInvTNEq.cast_congr _ (hAux _ ∅ (by simp) _ ∅ (by simp))).trans
            (.cast_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ hS).trans (.cast_cast _ _ _))).symm
        | cons a es ihL =>
          intro hndEs
          rw [List.nodup_cons] at hndEs
          have ih' := ihL hndEs.2
          let Aa := mlIntervalScope len a (r a).val (len a)
          let Aes := es.toFinset.biUnion fun x => mlIntervalScope len x (r x).val (len x)
          let Wa := Aa.biUnion (multiLongThetaInc len) \ {⟨a, r a⟩, mlRight len a}
          let Wes := es.toFinset.biUnion fun x =>
            (mlIntervalScope len x (r x).val (len x)).biUnion (multiLongThetaInc len) \ {⟨x, r x⟩, mlRight len x}
          have hDisjA : Disjoint Aa Aes := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_biUnion.mp h2 with ⟨x, hx, h2'⟩
            rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩
            cases hEq; exact hndEs.1 (List.mem_toFinset.mp hx)
          have hDisjL : Disjoint (Aa.biUnion (multiLongThetaInc len)) (Aes.biUnion (multiLongThetaInc len)) := by
            rw [Finset.disjoint_left]; intro ⟨j, t⟩ h1 h2
            rcases Finset.mem_biUnion.mp h1 with ⟨e1, he1, hl1⟩
            rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
            have hj1 : j = a := by
              simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl1
              rcases hl1 with h | h <;> exact congrArg Sigma.fst h
            rcases Finset.mem_biUnion.mp h2 with ⟨e2, he2, hl2⟩
            rcases Finset.mem_biUnion.mp he2 with ⟨x, hx, he2'⟩
            rcases Finset.mem_image.mp he2' with ⟨_, _, rfl⟩
            have hj2 : j = x := by
              simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl2
              rcases hl2 with h | h <;> exact congrArg Sigma.fst h
            exact hndEs.1 (hj1 ▸ hj2 ▸ List.mem_toFinset.mp hx)
          have hFPmerge : GenInvTNEq (multiLongThetaInc len) P.toPrem
              (.mul (finsetProdExpr (multiLongThetaInc len) Aa k) (finsetProdExpr (multiLongThetaInc len) Aes k))
              (.cast (by
                have hU : (a :: es).toFinset.biUnion (fun x => mlIntervalScope len x (r x).val (len x)) = Aa ∪ Aes := by
                  simp [Aa, Aes, Finset.biUnion_insert]
                rw [hU, Finset.union_biUnion])
                (finsetProdExpr (multiLongThetaInc len)
                  ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x (r x).val (len x)) k)) := by
            have hPerm : (Aa.toList ++ Aes.toList).Perm
                ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x (r x).val (len x)).toList := by
              refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
              · rw [List.nodup_append]
                refine ⟨Finset.nodup_toList Aa, Finset.nodup_toList Aes, fun x hx y hy hEq => ?_⟩
                exact Finset.disjoint_left.mp hDisjA (Finset.mem_toList.mp hx) (hEq ▸ Finset.mem_toList.mp hy)
              · simp [Aa, Aes, List.mem_append, Finset.mem_toList, Finset.mem_biUnion]
            unfold finsetProdExpr
            have p2 : GenInvTNEq (multiLongThetaInc len) P.toPrem
                (.mul (listProdExpr (multiLongThetaInc len) k Aa.toList) (listProdExpr (multiLongThetaInc len) k Aes.toList))
                (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
                  (listProdExpr (multiLongThetaInc len) k (Aa.toList ++ Aes.toList))) := by
              have m1 := GenInvTNEq.mul_congr
                (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := P.toPrem) k Aa.toList).symm
                (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := P.toPrem) k Aes.toList).symm
              have m2 := GenInvTNEq.cast_move_right _ (listProdExprMixed_append (inc := multiLongThetaInc len) (Prem := P.toPrem) (fun _ => k) Aa.toList Aes.toList).symm
              exact m1.trans (m2.trans (.cast_congr _ (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := P.toPrem) k _)))
            have p3 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := P.toPrem) k hPerm
            exact ((((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)).trans
              ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
                (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
          have hHead : GenInvTNEq (multiLongThetaInc len) P.toPrem
              (sufExpr [] k a)
              (.cast (by
                by_cases haLt : (r a).val < len a
                · have hsub := mlInterval_bdry_sub len a haLt le_rfl
                  simp only [sufLegs, List.not_mem_nil, ↓reduceIte, haLt, Wa, Aa]
                  simpa [mlRight, mlWire, Fin.last] using Finset.sdiff_sdiff_eq_self hsub
                · have hAaEmp : Aa = ∅ := by
                    ext e; simp only [Aa, mlIntervalScope, Finset.mem_image, Finset.mem_filter,
                      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
                    intro idx hidx _; omega
                  simp only [sufLegs, List.not_mem_nil, haLt, ↓reduceIte, Wa, hAaEmp, Finset.biUnion_empty, Finset.empty_sdiff])
                (.sumOut Wa (finsetProdExpr (multiLongThetaInc len) Aa k))) := by
            by_cases haLt : (r a).val < len a
            · dsimp only [sufExpr]; simp only [List.not_mem_nil, ↓reduceDIte, haLt]
              have hC := mlSegExpr_const (Prem := P.toPrem) a k haLt le_rfl
              unfold subExpr at hC
              exact ((GenInvTNEq.cast_congr _ hC).trans (.cast_cast _ _ _)).trans
                (sumOut_cast_set (by simp [Wa, Aa, mlRight, mlWire, Fin.last]) _ _ _)
            · have hAaEmp : Aa = ∅ := by
                ext e; simp only [Aa, mlIntervalScope, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
                intro idx hidx _; omega
              dsimp only [sufExpr]; simp only [List.not_mem_nil, ↓reduceDIte, haLt]
              have hFP : GenInvTNEq (multiLongThetaInc len) P.toPrem
                  (finsetProdExpr (multiLongThetaInc len) Aa k) (.cast (by simp [hAaEmp]) .one) := by
                have hSub : ∀ (S : Finset (MultiLongSite len)) (hS : S = ∅),
                    GenInvTNEq (multiLongThetaInc len) P.toPrem (finsetProdExpr (multiLongThetaInc len) S k)
                      (.cast (by simp [hS]) .one) := by
                  intro S hS; subst hS; unfold finsetProdExpr
                  have hPerm : (∅ : Finset (MultiLongSite len)).toList.Perm [] := by rw [Finset.toList_empty]
                  have h1 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := P.toPrem) k hPerm
                  dsimp only [listProdExpr] at h1
                  exact ((GenInvTNEq.cast_congr _ h1).trans (.cast_congr _ (.cast_cast _ _ _))).trans (.cast_cast _ _ _)
                exact hSub Aa hAaEmp
              have hCast0 : (∅ : Finset (MultiLongLeg len)) \ ∅ = Aa.biUnion (multiLongThetaInc len) \ Wa := by
                simp [Wa, hAaEmp]
              have hS := ((GenInvTNEq.sumOut_congr Wa hFP).trans (.sumOut_cast _ Wa _)).trans
                (sumOut_cast_set (by simp [Wa, hAaEmp]) _ hCast0 _) |>.trans
                ((GenInvTNEq.cast_congr hCast0 (.sumOut_empty _)).trans (.cast_cast _ _ _))
              exact ((GenInvTNEq.cast_congr _ hS).trans (.cast_cast _ _ _)).symm
          have hWesSub : Wes ⊆ Aes.biUnion (multiLongThetaInc len) := by
            intro l hl; rcases Finset.mem_biUnion.mp hl with ⟨x, hx, hxl⟩
            rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxl).1 with ⟨e, he, hle⟩
            exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨x, hx, he⟩, hle⟩
          have hDisjWaAes : Disjoint (Aes.biUnion (multiLongThetaInc len)) Wa :=
            Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjL.symm
          have hDisjAaWes : Disjoint (Aa.biUnion (multiLongThetaInc len)) Wes :=
            Finset.disjoint_of_subset_right hWesSub hDisjL
          dsimp only [exprListProd]
          have s1 := ((GenInvTNEq.mul_congr hHead ih').trans
            ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
          have s2 := mul_sumOut_push_right (inc := multiLongThetaInc len) (Prem := P.toPrem) Wa
            (Finset.disjoint_of_subset_left Finset.sdiff_subset hDisjWaAes)
            (finsetProdExpr (multiLongThetaInc len) Aa k) (.sumOut Wes (finsetProdExpr (multiLongThetaInc len) Aes k))
          have s3 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := P.toPrem) Wes hDisjAaWes
            (finsetProdExpr (multiLongThetaInc len) Aa k) (finsetProdExpr (multiLongThetaInc len) Aes k)
          have s4 := (GenInvTNEq.sumOut_congr Wa (s3.trans (.cast_congr _ (.sumOut_congr Wes hFPmerge)))).trans
            ((GenInvTNEq.sumOut_congr Wa (.cast_congr _ (.sumOut_cast _ Wes _))).trans
              ((GenInvTNEq.sumOut_congr Wa (.cast_cast _ _ _)).trans (.sumOut_cast _ Wa _)))
          have s5 := GenInvTNEq.sumOut_sumOut (inc := multiLongThetaInc len) (Prem := P.toPrem) Wes Wa
            (finsetProdExpr (multiLongThetaInc len) ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x (r x).val (len x)) k)
          have hWmerge : Wes ∪ Wa = (a :: es).toFinset.biUnion fun x =>
              (mlIntervalScope len x (r x).val (len x)).biUnion (multiLongThetaInc len) \ {⟨x, r x⟩, mlRight len x} := by
            rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm]
          exact ((GenInvTNEq.cast_congr _ (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
            ((GenInvTNEq.cast_congr _ (s4.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans
              (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)).trans
            (sumOut_cast_set hWmerge _ _ _)
      have hLM := hListMerge (List.finRange m) (List.nodup_finRange m)
      let Aall := Finset.univ.biUnion fun x : Fin m => mlIntervalScope len x (r x).val (len x)
      let Wint := Finset.univ.biUnion fun x : Fin m =>
        (mlIntervalScope len x (r x).val (len x)).biUnion (multiLongThetaInc len) \ {⟨x, r x⟩, mlRight len x}
      have hDisjSnkWint : Disjoint (multiLongThetaInc len .snk) Wint := by
        rw [Finset.disjoint_left]; intro l hSnk hW
        simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hSnk
        rcases hSnk with ⟨i, rfl⟩
        rcases Finset.mem_biUnion.mp hW with ⟨x, _, hx⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxIn, hxNot⟩
        rcases Finset.mem_biUnion.mp hxIn with ⟨e, he, hle⟩
        rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩
        have hix : i = x := by
          simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
          rcases hle with h | h <;> exact (congrArg Sigma.fst h)
        subst hix; exact hxNot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
      have hSnkNotMem : (.snk : MultiLongSite len) ∉ Aall := by simp [Aall, mlIntervalScope]
      have hFPsnk : GenInvTNEq (multiLongThetaInc len) P.toPrem
          (.mul (.factor .snk k) (finsetProdExpr (multiLongThetaInc len) Aall k))
          (.cast (by simp [mlSnkScope, Aall, Finset.biUnion_insert])
            (finsetProdExpr (multiLongThetaInc len) (mlSnkScope len r) k)) := by
        have hPerm : (.snk :: Aall.toList).Perm (mlSnkScope len r).toList := by
          refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
          · rw [List.nodup_cons]; exact ⟨by simp [hSnkNotMem], Finset.nodup_toList Aall⟩
          · simp [mlSnkScope, Aall, Finset.mem_toList]
        unfold finsetProdExpr
        have p1 := GenInvTNEq.mul_cast_right (inc := multiLongThetaInc len) (Prem := P.toPrem)
          (by rw [Finset.toList_toFinset]) (.factor .snk k) (listProdExpr (multiLongThetaInc len) k Aall.toList)
        have p2 : GenInvTNEq (multiLongThetaInc len) P.toPrem
            (.mul (.factor .snk k) (listProdExpr (multiLongThetaInc len) k Aall.toList))
            (.cast (by ext v; simp [Finset.mem_biUnion]) (listProdExpr (multiLongThetaInc len) k (.snk :: Aall.toList))) := by
          dsimp only [listProdExpr]; exact (GenInvTNEq.cast_inv _ _).symm
        have p3 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := P.toPrem) k hPerm
        exact (p1.trans ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
          (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
      have hWtot : Wint ∪ Wright = (mlSnkScope len r).biUnion (multiLongThetaInc len) \ mlCutBdry len r := by
        ext ⟨j, t⟩
        simp only [Wint, Wright, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, mlSnkScope_biUnion, mlCutBdry, mlRight]
        constructor
        · rintro (⟨x, hxIn, hxNot⟩ | ⟨x, hxLt, hEq⟩)
          · rcases hxIn with ⟨e, he, hle⟩
            rcases Finset.mem_image.mp he with ⟨idx, hidx, rfl⟩
            have hge := (Finset.mem_filter.mp hidx).2.1
            have hjx : j = x := by
              simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
              rcases hle with h | h <;> exact congrArg Sigma.fst h
            subst hjx
            refine ⟨⟨j, t, ?_, rfl⟩, fun ⟨y, hy⟩ => ?_⟩
            · simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
              rcases hle with h | h <;> (have hval := congrArg (fun p : MultiLongLeg len => p.2.val) h; simp at hval; omega)
            · have hyj : y = j := congrArg Sigma.fst hy; subst hyj
              have htEq : r y = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hy); subst htEq
              exact hxNot (Finset.mem_insert_self _ _)
          · have hxj : x = j := congrArg Sigma.fst hEq; subst hxj
            have htEq : Fin.last (len x) = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hEq); subst htEq
            refine ⟨⟨x, Fin.last (len x), by simp; exact le_of_lt hxLt, rfl⟩, fun ⟨y, hy⟩ => ?_⟩
            have hyx : y = x := congrArg Sigma.fst hy; subst hyx
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hy
            simp at hval; omega
        · rintro ⟨⟨x, t', hge, hE⟩, hnot⟩
          have hxj : x = j := congrArg Sigma.fst hE; subst hxj
          have htEq : t' = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hE); subst htEq
          have hgt : (r x).val < t'.val := by
            have hne : t' ≠ r x := fun h => hnot ⟨x, by rw [h]⟩
            have : t'.val ≠ (r x).val := fun h => hne (Fin.ext h)
            omega
          by_cases htEnd : t'.val = len x
          · right; exact ⟨x, by omega, by congr 1; exact Fin.ext htEnd.symm⟩
          · left; refine ⟨x, ?_, ?_⟩
            · rw [← Finset.mem_biUnion, mlInterval_biUnion len x (a := (r x).val) (b := len x) (by have := t'.isLt; omega) le_rfl]
              exact Finset.mem_image.mpr ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt, Nat.le_of_lt_succ t'.isLt⟩, rfl⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hnot ⟨x, h.symm⟩,
                     fun h => htEnd (by simpa using congrArg (fun p : MultiLongLeg len => p.2.val) h)⟩
      have hFinRange : (List.finRange m).toFinset = Finset.univ := by ext x; simp
      have hAux : ∀ (U₁ U₂ : Finset (Fin m)) (hU : U₁ = U₂),
          GenInvTNEq (multiLongThetaInc len) P.toPrem
            (.sumOut (U₁.biUnion fun x => (mlIntervalScope len x (r x).val (len x)).biUnion (multiLongThetaInc len) \ {⟨x, r x⟩, mlRight len x})
              (finsetProdExpr (multiLongThetaInc len) (U₁.biUnion fun x => mlIntervalScope len x (r x).val (len x)) k))
            (.cast (by rw [hU])
              (.sumOut (U₂.biUnion fun x => (mlIntervalScope len x (r x).val (len x)).biUnion (multiLongThetaInc len) \ {⟨x, r x⟩, mlRight len x})
                (finsetProdExpr (multiLongThetaInc len) (U₂.biUnion fun x => mlIntervalScope len x (r x).val (len x)) k))) := by
        intro _ _ hU; subst hU; exact (GenInvTNEq.cast_rfl _).symm
      have hLMeq := hLM.trans ((GenInvTNEq.cast_congr _ (hAux _ Finset.univ hFinRange)).trans (.cast_cast _ _ _))
      have s1 := (GenInvTNEq.mul_congr (.refl (.factor (MultiLongSite.snk) k)) hLMeq).trans (.mul_cast_right _ _ _)
      have s2 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := P.toPrem) Wint hDisjSnkWint
        (.factor (MultiLongSite.snk) k) (finsetProdExpr (multiLongThetaInc len) Aall k)
      have s3 := (GenInvTNEq.sumOut_congr Wright (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
        (.cast_congr _ ((GenInvTNEq.sumOut_congr Wint hFPsnk).trans (.sumOut_cast _ Wint _))))).trans
        ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))))).trans (.sumOut_cast _ Wright _)
      have s4 := GenInvTNEq.sumOut_sumOut (inc := multiLongThetaInc len) (Prem := P.toPrem) Wint Wright
        (finsetProdExpr (multiLongThetaInc len) (mlSnkScope len r) k)
      unfold subExpr
      exact ((((GenInvTNEq.cast_congr _ (s3.trans ((GenInvTNEq.cast_congr _ s4).trans (.cast_cast _ _ _)))).trans
        (.cast_cast _ _ _)).trans (sumOut_cast_set hWtot _ _ _)).symm)
    | cons i rest ih =>
      intro hndL hCondL k
      rw [List.nodup_cons] at hndL
      have hiCond := hCondL i (List.mem_cons_self ..)
      have hiR0 : r i = 0 := Fin.ext hiCond.1
      have hiPos : 0 < (P.anchor i).val := hiCond.2
      have hiLt : (r i).val < len i := by rw [hiCond.1]; exact P.hlen i
      have hCondRest : ∀ x ∈ rest, (r x).val = 0 ∧ 0 < (P.anchor x).val :=
        fun x hx => hCondL x (List.mem_cons_of_mem i hx)
      have ih' := ih hndL.2 hCondRest k
      let restIdx : Finset (Fin m) := Finset.univ.erase i
      let Wrest : Finset (MultiLongLeg len) :=
        (restIdx.filter (fun x => (r x).val < len x)).image (mlRight len)
      let Wi : Finset (MultiLongLeg len) := {mlRight len i}
      have hWunion : Wrest ∪ Wi = Wright := by
        ext l; simp only [Wrest, Wi, Wright, restIdx, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, Finset.mem_singleton]
        constructor
        · rintro (⟨x, ⟨_, hxLt⟩, rfl⟩ | rfl)
          · exact ⟨x, hxLt, rfl⟩
          · exact ⟨i, hiLt, rfl⟩
        · rintro ⟨x, hxLt, rfl⟩
          by_cases hxi : x = i
          · subst hxi; exact Or.inr rfl
          · exact Or.inl ⟨x, ⟨hxi, hxLt⟩, rfl⟩
      have hPermIdx : (List.finRange m).Perm (i :: restIdx.toList) := by
        refine (List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).mpr fun x => ?_
        · rw [List.nodup_cons]; exact ⟨by simp [restIdx], Finset.nodup_toList _⟩
        · simp only [List.mem_finRange, List.mem_cons, Finset.mem_toList, restIdx,
            Finset.mem_erase, Finset.mem_univ, and_true, true_iff]
          tauto
      let vExpr := TNExpr.sumOut Wrest
        (.mul (.factor (inc := multiLongThetaInc len) .snk k)
          (exprListProd (sufLegs rest) (sufExpr rest k) restIdx.toList))
      have hFactor : ∀ (l' : List (Fin m))
          (hLegEq : ∀ x ∈ restIdx, sufLegs l' x = sufLegs rest x)
          (_hValEq : ∀ x ∈ restIdx, ∀ hEq : sufLegs l' x = sufLegs rest x,
            GenInvTNEq (multiLongThetaInc len) P.toPrem (.cast hEq (sufExpr l' k x)) (sufExpr rest k x))
          (hFstI : ∀ l ∈ sufLegs l' i, l.1 = i),
          GenInvTNEq (multiLongThetaInc len) P.toPrem
            (.sumOut Wright (.mul (.factor .snk k) (exprListProd (sufLegs l') (sufExpr l' k) (List.finRange m))))
            (.cast (by
              ext l
              have hEqRest : restIdx.toList.toFinset.biUnion (sufLegs l') = restIdx.toList.toFinset.biUnion (sufLegs rest) := by
                apply Finset.biUnion_congr rfl; intro x hx
                exact hLegEq x (Finset.mem_toList.mp (List.mem_toFinset.mp hx))
              have hDisjI : Disjoint (sufLegs l' i) Wrest := by
                rw [Finset.disjoint_left]; intro z hz1 hz2
                rcases Finset.mem_image.mp hz2 with ⟨x, hx, rfl⟩
                exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 (hFstI _ hz1)
              have hAll : (List.finRange m).toFinset.biUnion (sufLegs l') =
                  sufLegs l' i ∪ restIdx.toList.toFinset.biUnion (sufLegs rest) := by
                rw [← hEqRest]; ext z
                simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_finRange, true_and,
                  Finset.mem_union, Finset.mem_toList, restIdx, Finset.mem_erase, Finset.mem_univ, and_true]
                constructor
                · rintro ⟨x, hx⟩
                  by_cases hxi : x = i
                  · subst hxi; exact Or.inl hx
                  · exact Or.inr ⟨x, hxi, hx⟩
                · rintro (hx | ⟨x, _, hx⟩)
                  · exact ⟨i, hx⟩
                  · exact ⟨x, hx⟩
              rw [hAll, ← hWunion]
              simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨(hI | hR), hnotWi⟩
                · exact ⟨Or.inr (Or.inl hI), fun h => by
                    rcases h with hWr | hWi
                    · exact Finset.disjoint_left.mp hDisjI hI hWr
                    · exact hnotWi hWi⟩
                · exact ⟨by rcases hR.1 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2),
                    fun h => by rcases h with hWr | hWi; exact hR.2 hWr; exact hnotWi hWi⟩
              · rintro ⟨hIn, hnotU⟩
                have hnotWr : l ∉ Wrest := fun h => hnotU (Or.inl h)
                have hnotWi : l ∉ Wi := fun h => hnotU (Or.inr h)
                refine ⟨?_, hnotWi⟩
                rcases hIn with h0 | (hI | hR)
                · exact Or.inr ⟨Or.inl h0, hnotWr⟩
                · exact Or.inl hI
                · exact Or.inr ⟨Or.inr hR, hnotWr⟩)
              (.sumOut Wi (.mul (sufExpr l' k i) vExpr))) := by
        intro l' hLegEq hValEq hFstI
        have hDisjI : Disjoint (sufLegs l' i) Wrest := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz2 with ⟨x, hx, rfl⟩
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 (hFstI _ hz1)
        have hRestCast : GenInvTNEq (multiLongThetaInc len) P.toPrem
            (exprListProd (sufLegs l') (sufExpr l' k) restIdx.toList)
            (.cast (by
              apply Finset.biUnion_congr rfl; intro x hx
              exact (hLegEq x (Finset.mem_toList.mp (List.mem_toFinset.mp hx))).symm)
              (exprListProd (sufLegs rest) (sufExpr rest k) restIdx.toList)) := by
          have hAux : ∀ (ls : List (Fin m)) (hls : ∀ x ∈ ls, x ∈ restIdx),
              GenInvTNEq (multiLongThetaInc len) P.toPrem
                (exprListProd (sufLegs l') (sufExpr l' k) ls)
                (.cast (by apply Finset.biUnion_congr rfl; intro x hx; exact (hLegEq x (hls x (List.mem_toFinset.mp hx))).symm)
                  (exprListProd (sufLegs rest) (sufExpr rest k) ls)) := by
            intro ls; induction ls with
            | nil => intro _; dsimp only [exprListProd]; exact (GenInvTNEq.cast_cast _ _ _).symm
            | cons x xs ihL =>
              intro hxs
              have hxR := hxs x (List.mem_cons_self ..)
              have h1 := hValEq x hxR (hLegEq x hxR)
              have h2 := ihL (fun y hy => hxs y (List.mem_cons_of_mem x hy))
              dsimp only [exprListProd]
              have m1 := (GenInvTNEq.mul_congr (GenInvTNEq.cast_move_right _ h1) h2).trans
                ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))) |>.trans (.cast_cast _ _ _)
              exact ((GenInvTNEq.cast_congr _ m1).trans (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
          exact hAux restIdx.toList (fun x hx => Finset.mem_toList.mp hx)
        have p1 := exprListProd_perm (inc := multiLongThetaInc len) (Prem := P.toPrem) (sufExpr l' k) hPermIdx
        dsimp only [exprListProd] at p1
        have p2 := p1.trans ((GenInvTNEq.cast_congr _ (.cast_congr _ ((GenInvTNEq.mul_congr (.refl _) hRestCast).trans
          (.mul_cast_right _ _ _)))).trans ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))
        have p3 := ((GenInvTNEq.mul_congr (.refl (.factor .snk k)) p2).trans (.mul_cast_right _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (.mul_swap_left (.factor .snk k) (sufExpr l' k i) _)).trans (.cast_cast _ _ _))
        have s1 := (GenInvTNEq.sumOut_congr Wright p3).trans (.sumOut_cast _ Wright _)
        have s3 := GenInvTNEq.sumOut_split (inc := multiLongThetaInc len) (Prem := P.toPrem) Wrest Wi
          (.mul (sufExpr l' k i) (.mul (.factor .snk k) (exprListProd (sufLegs rest) (sufExpr rest k) restIdx.toList)))
        have s4 := GenInvTNEq.sumOut_mul_pull_left (inc := multiLongThetaInc len) (Prem := P.toPrem)
          Wrest hDisjI (sufExpr l' k i) (.mul (.factor .snk k) (exprListProd (sufLegs rest) (sufExpr rest k) restIdx.toList))
        have s5 := (GenInvTNEq.sumOut_congr Wi s4).trans (.sumOut_cast _ Wi _)
        have hCastW :
            ((sufLegs l' i ∪ (multiLongThetaInc len .snk ∪ restIdx.toList.toFinset.biUnion (sufLegs rest))) \ (Wrest ∪ Wi)) =
            (multiLongThetaInc len .snk ∪ (List.finRange m).toFinset.biUnion (sufLegs l')) \ Wright := by
          rw [hWunion]; congr 1
          ext l; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList,
            List.mem_finRange, true_and, restIdx, Finset.mem_erase]
          constructor
          · rintro (hi' | h0 | ⟨x, ⟨hxi, _⟩, hx⟩)
            · exact Or.inr ⟨i, hi'⟩
            · exact Or.inl h0
            · exact Or.inr ⟨x, by rw [hLegEq x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩)]; exact hx⟩
          · rintro (h0 | ⟨x, hx⟩)
            · exact Or.inr (Or.inl h0)
            · by_cases hxi : x = i
              · subst hxi; exact Or.inl hx
              · exact Or.inr (Or.inr ⟨x, ⟨hxi, Finset.mem_univ _⟩,
                  by rw [← hLegEq x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩)]; exact hx⟩)
        exact (s1.trans ((sumOut_cast_set hWunion.symm _ hCastW _).trans ((GenInvTNEq.cast_congr hCastW (s3.trans ((GenInvTNEq.cast_congr _ s5).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))))
      have hF1 := hFactor rest (fun _ _ => rfl) (fun _ _ _ => .cast_rfl _) (fun l hl => by
        simp only [sufLegs, hndL.1, hiLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> rfl)
      have hF2 := hFactor (i :: rest)
        (fun x hx => by have hxi : x ≠ i := (Finset.mem_erase.mp hx).1; simp [sufLegs, hxi])
        (fun x hx hEq => by
          have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
          dsimp only [sufExpr]
          by_cases hxr : x ∈ rest
          · simp only [List.mem_cons, hxi, false_or, hxr, ↓reduceDIte]
            by_cases hxP : 0 < (P.anchor x).val <;> simp only [hxP, ↓reduceDIte] <;> exact .cast_cast _ _ _
          · simp only [List.mem_cons, hxi, false_or, hxr, ↓reduceDIte]
            by_cases hxLt : (r x).val < len x <;> simp only [hxLt, ↓reduceDIte] <;> exact .cast_cast _ _ _)
        (fun l hl => by
          simp only [sufLegs, List.mem_cons_self, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl <;> rfl)
      have hVDisjR : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len))
          ((multiLongThetaInc len .snk ∪ restIdx.toList.toFinset.biUnion (sufLegs rest)) \ Wrest) := by
        rw [Finset.disjoint_singleton_left]
        intro hm
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hm).1 with hSnk | hR
        · simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft, mlRight] at hSnk
          rcases hSnk with ⟨x, hx⟩; have hxi : x = i := congrArg Sigma.fst hx; subst hxi
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx
          have := P.hlen x; simp at hval; omega
        · rcases Finset.mem_biUnion.mp hR with ⟨x, hx, hxl⟩
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hx))).1
          dsimp only [sufLegs] at hxl
          split_ifs at hxl <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hxl
          all_goals rcases hxl with hE | hE <;> exact hxi (congrArg Sigma.fst hE).symm
      have hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
        rw [Finset.disjoint_singleton]; intro hE
        have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
      have hRS₂ : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlRight len i} := by
        rw [Finset.disjoint_singleton]; intro hE
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
      have hMulR := GenInvTNEq.genInv_mul_right (inc := multiLongThetaInc len) (Prem := P.toPrem)
        hRC hRC hRS₂ hRS₂ hVDisjR hVDisjR
        (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
        (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => (h₀ i).1) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
        (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl))
        vExpr
      have hSumR := GenInvTNEq.genInv_sumOut_right (inc := multiLongThetaInc len) (Prem := P.toPrem)
        hRC hRC (Finset.disjoint_union_right.mpr ⟨hRS₂, hVDisjR⟩) (Finset.disjoint_union_right.mpr ⟨hRS₂, hVDisjR⟩)
        Wi hRS₂.symm hRS₂.symm
        (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
        (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => (h₀ i).1) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
        (.cast (Finset.union_assoc _ _ _)
          (.mul (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl)) vExpr))
      have hS2Eq : ({mlRight len i} ∪ ((multiLongThetaInc len .snk ∪ restIdx.toList.toFinset.biUnion (sufLegs rest)) \ Wrest)) \ Wi =
          mlCutBdry len r \ {mlLeft len i} := by
        ext ⟨j, t⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, multiLongThetaInc, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, restIdx,
          Finset.mem_erase, Wrest, Wi, Finset.mem_filter, Finset.mem_singleton, mlCutBdry, mlLeft,
          mlRight, sufLegs]
        by_cases hji : j = i
        · subst hji
          constructor
          · rintro ⟨(hR | ⟨(⟨x, hx⟩ | ⟨x, ⟨hxi, _⟩, hx⟩), _⟩), hnotR⟩
            · exact absurd hR hnotR
            · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
              exact absurd hx.symm hnotR
            · exfalso
              split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
              all_goals rcases hx with hE | hE <;> exact hxi (congrArg Sigma.fst hE).symm
          · rintro ⟨⟨x, hx⟩, hnotL⟩
            have hxj : x = j := congrArg Sigma.fst hx; subst hxj
            have htEq : r x = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hx); subst htEq
            exact absurd (by rw [hiR0]) hnotL
        · constructor
          · rintro ⟨(hR | ⟨(⟨x, hx⟩ | ⟨x, ⟨hxi, _⟩, hx⟩), hnotWr⟩), _⟩
            · exact absurd (congrArg Sigma.fst hR) hji
            · have hxj : x = j := congrArg Sigma.fst hx; subst hxj
              have htEq : Fin.last (len x) = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hx); subst htEq
              have hxEnd : r x = Fin.last (len x) := Fin.ext (by
                by_contra hne; have := (r x).isLt; exact hnotWr ⟨x, ⟨⟨hji, trivial⟩, by simp at hne; omega⟩, rfl⟩)
              exact ⟨⟨x, by rw [hxEnd]⟩, fun hL => hji (congrArg Sigma.fst hL)⟩
            · by_cases hxj : x = j
              · subst hxj
                by_cases hxr : x ∈ rest
                · have hxR0 : r x = 0 := Fin.ext (hCondRest x hxr).1
                  have hxLt : (r x).val < len x := by rw [(hCondRest x hxr).1]; exact P.hlen x
                  simp only [hxr, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hL | hR'
                  · exact ⟨⟨x, by rw [hxR0]; exact hL.symm⟩, fun hL' => hji (congrArg Sigma.fst hL')⟩
                  · exact absurd ⟨x, ⟨⟨hji, trivial⟩, hxLt⟩, hR'.symm⟩ hnotWr
                · by_cases hxLt : (r x).val < len x
                  · simp only [hxr, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with hC | hR'
                    · exact ⟨⟨x, hC.symm⟩, fun hL' => hji (congrArg Sigma.fst hL')⟩
                    · exact absurd ⟨x, ⟨⟨hji, trivial⟩, hxLt⟩, hR'.symm⟩ hnotWr
                  · simp [hxr, hxLt] at hx
              · exfalso
                split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
                all_goals rcases hx with hE | hE <;> exact hxj (congrArg Sigma.fst hE).symm
          · rintro ⟨⟨x, hx⟩, _⟩
            have hxj : x = j := congrArg Sigma.fst hx; subst hxj
            have htEq : r x = t := Fin.ext (congrArg (fun p : MultiLongLeg len => p.2.val) hx); subst htEq
            refine ⟨Or.inr ⟨?_, ?_⟩, fun hR => hji (congrArg Sigma.fst hR)⟩
            · by_cases hxr : x ∈ rest
              · have hxR0 : r x = 0 := Fin.ext (hCondRest x hxr).1
                right; exact ⟨x, ⟨hji, trivial⟩, by simp [hxr, hxR0]⟩
              · by_cases hxLt : (r x).val < len x
                · right; exact ⟨x, ⟨hji, trivial⟩, by simp [hxr, hxLt]⟩
                · have hxEnd : r x = Fin.last (len x) := Fin.ext (by have := (r x).isLt; simp; omega)
                  left; exact ⟨x, by rw [hxEnd]⟩
            · rintro ⟨y, ⟨_, hyLt⟩, hy⟩
              have hyx : y = x := congrArg Sigma.fst hy; subst hyx
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hy
              simp at hval; omega
      have hHead2 : GenInvTNEq (multiLongThetaInc len) P.toPrem
          (sufExpr (i :: rest) k i)
          (.cast (by simp [sufLegs])
            (.genInvContr hRC hRC hRS₂ hRS₂
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => (h₀ i).1) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl)))) := by
        dsimp only [sufExpr]; simp only [List.mem_cons_self, hiPos, ↓reduceDIte]; exact .refl _
      have hHead1 : GenInvTNEq (multiLongThetaInc len) P.toPrem
          (sufExpr rest k i)
          (.cast (by simp only [sufLegs, hndL.1, hiLt, ↓reduceIte]; ext x; simp [hiR0, mlRight, mlWire, Fin.last])
            (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl)) := by
        dsimp only [sufExpr]; simp only [hndL.1, hiLt, ↓reduceDIte]
        have hAux : ∀ (a1 a2 : ℕ) (ha : a1 = a2) (h1 : a1 < len i) (h2 : a2 < len i)
            (hEq : ({mlWire len i a1 (le_of_lt h1), mlWire len i (len i) le_rfl} : Finset (MultiLongLeg len)) =
              {mlWire len i a2 (le_of_lt h2), mlWire len i (len i) le_rfl}),
            GenInvTNEq (multiLongThetaInc len) P.toPrem
              (.cast hEq (mlSegExpr len i (fun _ => k) a1 (len i) h1 le_rfl))
              (mlSegExpr len i (fun _ => k) a2 (len i) h2 le_rfl) := by
          intro _ _ ha _ _ _; subst ha; exact .cast_rfl _
        exact (GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ (hAux (r i).val 0 hiCond.1 hiLt (P.hlen i)
          (by ext l; simp [mlWire, hiCond.1])))
      have hndCons : (i :: rest).Nodup := List.nodup_cons.mpr hndL
      have hBridge : GenInvTNEq (multiLongThetaInc len) P.toPrem
          (.cast (by
            have hSEq : sufLegs (i :: rest) i = ({mlLeft len i} : Finset (MultiLongLeg len)) ∪ {mlRight len i} := by
              simp only [sufLegs, List.mem_cons_self, ↓reduceIte, Finset.singleton_union]
            have hDisjL : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) Wi := by
              rw [Finset.disjoint_singleton]; intro hE
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
            rw [hSEq, Finset.union_assoc, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hDisjL, hS2Eq]
            ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hl : l = mlLeft len i
            · subst hl
              simp only [true_or, true_iff, mlCutBdry, mlLeft, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨i, by rw [hiR0]⟩
            · simp [hl])
            (.sumOut Wi (.mul (sufExpr (i :: rest) k i) vExpr)))
          (rightNest (i :: rest) hndCons hCondL
            (subExpr (multiLongThetaInc len) (mlSnkScope len r) (mlCutBdry len r) (mlSnkScope_bdry_sub len P.hlen r) k)) := by
        have b1 := ((GenInvTNEq.mul_congr hHead2 (.refl vExpr)).trans (.mul_cast_left _ _ vExpr)).trans
          ((GenInvTNEq.cast_congr _ hMulR).trans (.cast_cast _ _ _))
        have b2 := ((GenInvTNEq.sumOut_congr Wi b1).trans (.sumOut_cast _ Wi _)).trans
          ((GenInvTNEq.cast_congr _ hSumR).trans (.cast_cast _ _ _))
        have hDisjL : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) Wi := by
          rw [Finset.disjoint_singleton]; intro hE
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
        have hBdryREq : {mlLeft len i} ∪ (mlCutBdry len r \ {mlLeft len i}) = mlCutBdry len r := by
          ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          by_cases hl : l = mlLeft len i
          · subst hl
            simp only [true_or, true_iff, mlCutBdry, mlLeft, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨i, by rw [hiR0]⟩
          · simp [hl]
        let flankR : TNExpr (multiLongThetaInc len)
            ({mlLeft len i} ∪ (({mlRight len i} ∪ ((multiLongThetaInc len MultiLongSite.snk ∪ restIdx.toList.toFinset.biUnion (sufLegs rest)) \ Wrest)) \ Wi)) :=
          .cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hDisjL])
            (.sumOut Wi (.cast (Finset.union_assoc {mlLeft len i} {mlRight len i} ((multiLongThetaInc len MultiLongSite.snk ∪ restIdx.toList.toFinset.biUnion (sufLegs rest)) \ Wrest))
              (.mul (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
                (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl)) vExpr)))
        have b3 := genInvContr_cast_S2 (inc := multiLongThetaInc len) (Prem := P.toPrem)
          (S₁ := {mlLeft len i})
          (S₂ := ({mlRight len i} ∪ ((multiLongThetaInc len MultiLongSite.snk ∪ restIdx.toList.toFinset.biUnion (sufLegs rest)) \ Wrest)) \ Wi)
          (S₂' := mlCutBdry len r \ {mlLeft len i})
          (R := {mlLeft len i})
          (C := {⟨i, P.anchor i⟩})
          (T := mlCutBdry len r)
          hS2Eq
          hRC hRC (by rw [hS2Eq]; simp) (by rw [hS2Eq]; simp) (by simp) (by simp)
          (by rw [hS2Eq]; exact hBdryREq)
          hBdryREq
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => (h₀ i).1) 0 (P.anchor i).val hiPos (Nat.le_of_lt_succ (P.anchor i).isLt)))
          flankR
        have bArg : GenInvTNEq (multiLongThetaInc len) P.toPrem
            (S := {mlLeft len i} ∪ (mlCutBdry len r \ {mlLeft len i}))
            (.cast (by rw [hS2Eq]) flankR)
            (.cast hBdryREq.symm
              (rightNest rest hndL.2 hCondRest (subExpr (multiLongThetaInc len) (mlSnkScope len r) (mlCutBdry len r) (mlSnkScope_bdry_sub len P.hlen r) k))) := by
          dsimp only [flankR]
          have hS : sufLegs rest i = ({mlLeft len i} : Finset (MultiLongLeg len)) ∪ {mlRight len i} := by
            simp only [sufLegs, hndL.1, hiLt, ↓reduceIte, Finset.singleton_union]; rw [hiR0]; rfl
          have c1 : GenInvTNEq (multiLongThetaInc len) P.toPrem
              (.sumOut Wi (.cast (Finset.union_assoc {mlLeft len i} {mlRight len i} ((multiLongThetaInc len MultiLongSite.snk ∪ restIdx.toList.toFinset.biUnion (sufLegs rest)) \ Wrest))
                (.mul (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
                  (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl)) vExpr)))
              (.cast (by rw [← Finset.union_assoc, ← hS])
                (.sumOut Wi (.mul (sufExpr rest k i) vExpr))) := by
            have hInner : GenInvTNEq (multiLongThetaInc len) P.toPrem
                (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
                  (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl))
                (.cast hS (sufExpr rest k i)) :=
              (GenInvTNEq.cast_cast _ hS _).symm.trans (.cast_congr hS hHead1.symm)
            have m1 := (GenInvTNEq.mul_congr hInner (.refl vExpr)).trans (.mul_cast_left hS (sufExpr rest k i) vExpr)
            exact ((GenInvTNEq.sumOut_cast _ Wi _).trans
              (.cast_congr _ ((GenInvTNEq.sumOut_congr Wi m1).trans (.sumOut_cast _ Wi _)))).trans
              (.cast_cast _ _ _)
          exact (((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ c1).trans (.cast_cast _ _ _))).trans
            ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ hF1.symm))).trans
            ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ ih'.symm))
        dsimp only [rightNest, mlRightNest]
        exact ((GenInvTNEq.cast_congr _ b2).trans (.cast_cast _ _ _)).trans
          (b3.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) bArg)))
      exact hBridge.symm.trans ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ hF2.symm))
  -- Now decompose each arm `historyArm_openRect P i false (h_k i)` into `sumOut Wcut_i (mul (prefOut i) (sufExpr dsFull k i))`
  -- where `prefOut i` is INDEPENDENT of `k` (identical in both worlds)!
  let prefOutLegs (i : Fin m) : Finset (MultiLongLeg len) :=
    if (r i).val = 0 then ∅
    else if (r i).val < len i then {mlLeft len i, ⟨i, r i⟩}
    else {mlLeft len i, mlRight len i}
  let prefOutExpr (i : Fin m) : TNExpr (multiLongThetaInc len) (prefOutLegs i) :=
    if h0 : (r i).val = 0 then .cast (by simp only [prefOutLegs, h0, ↓reduceIte]) .one
    else if hlt : (r i).val < len i then
      if hs : 0 < (P.anchor i).val then
        let hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
          rw [Finset.disjoint_singleton]; intro hE
          have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
        let hRS : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, r i⟩} := by
          rw [Finset.disjoint_singleton]; intro hE
          have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
        .cast (by simp only [prefOutLegs, h0, hlt, ↓reduceIte, Finset.singleton_union]) (.genInvContr hRC hRC hRS hRS
          (.cast (by ext x; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
          (.cast (by ext x; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => (h₀ i).1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
          (.cast (by ext x; simp [mlLeft, mlWire]) (mlSegExpr len i (h₀ i).2 0 (r i).val (by omega) (le_of_lt hlt))))
      else
        .cast (by simp only [prefOutLegs, h0, hlt, ↓reduceIte]; ext x; simp [mlLeft, mlWire])
          (mlSegExpr len i (h₀ i).2 0 (r i).val (by omega) (le_of_lt hlt))
    else
      .cast (by simp only [prefOutLegs, h0, hlt, ↓reduceIte]) (historyArm_openRect P i false (h₀ i))
  let Wcut (i : Fin m) : Finset (MultiLongLeg len) :=
    if 0 < (r i).val ∧ (r i).val < len i then {⟨i, r i⟩} else ∅
  have hArmDecomp : ∀ (k : Bool) (i : Fin m),
      let hSt := if k then h₁ else h₀
      GenInvTNEq (multiLongThetaInc len) P.toPrem
        (historyArm_openRect P i false (hSt i))
        (.cast (by
          by_cases h0 : (r i).val = 0
          · have hiLt : (r i).val < len i := by rw [h0]; exact P.hlen i
            have hr0 : r i = 0 := Fin.ext h0
            have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; omega
            by_cases hs : 0 < (P.anchor i).val
            · have hiDs : i ∈ dsFull := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hs⟩)
              simp only [prefOutLegs, sufLegs, h0, hiDs, hW0, ↓reduceIte, Finset.empty_union, Finset.sdiff_empty]
            · have hiNotDs : i ∉ dsFull := fun h => hs (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.2
              have hLenPos : 0 < len i := P.hlen i
              simp only [prefOutLegs, sufLegs, h0, hLenPos, hiNotDs, hW0, ↓reduceIte, Finset.empty_union, Finset.sdiff_empty]
              rw [hr0]; rfl
          · by_cases hlt : (r i).val < len i
            · have hPos : 0 < (r i).val := by omega
              have hiNotDs : i ∉ dsFull := fun h => h0 (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.1
              simp only [prefOutLegs, sufLegs, Wcut, h0, hlt, hPos, hiNotDs, ↓reduceIte, and_self]
              ext ⟨j, t⟩
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mlLeft, mlRight, Fin.last]
              constructor
              · rintro ⟨(h1 | h2) | (h3 | h4), hne⟩
                · exact Or.inl h1
                · exact absurd h2 hne
                · exact absurd h3 hne
                · exact Or.inr h4
              · rintro (h1 | h4)
                · refine ⟨Or.inl (Or.inl h1), fun hC => ?_⟩
                  have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h1.symm.trans hC); simp at hval; omega
                · refine ⟨Or.inr (Or.inr h4), fun hC => ?_⟩
                  have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (h4.symm.trans hC); simp at hval; omega
            · have hiNotDs : i ∉ dsFull := fun h => h0 (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.1
              have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; exact False.elim (hlt h.2)
              simp only [prefOutLegs, sufLegs, h0, hlt, hiNotDs, hW0, ↓reduceIte, Finset.union_empty, Finset.sdiff_empty])
          (.sumOut (Wcut i) (.mul (prefOutExpr i) (sufExpr dsFull k i)))) := by
    intro k i
    have hTagI : (h₀ i).1 = (h₁ i).1 := hTag i
    by_cases h0 : (r i).val = 0
    · have hiLt : (r i).val < len i := by rw [h0]; exact P.hlen i
      have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; omega
      have hwK : ∀ idx : Fin (len i), ((if k then h₁ else h₀) i).2 idx = k := fun idx => by
        cases k
        · exact hSuf0 i idx (by omega)
        · exact hSuf1 i idx (by omega)
      by_cases hs : 0 < (P.anchor i).val
      · have hiDs : i ∈ dsFull := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hs⟩)
        dsimp only [prefOutExpr, sufExpr, historyArm_openRect]
        simp only [h0, hiDs, hs, ↓reduceDIte]
        have hRCi : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
          rw [Finset.disjoint_singleton]; intro hE
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp only [mlLeft, Fin.val_zero] at hval; omega
        have hRSi : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlRight len i} := by
          rw [Finset.disjoint_singleton]; intro hE
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
        have hEqArm : GenInvTNEq (multiLongThetaInc len) P.toPrem (S := {mlLeft len i, mlRight len i})
            (.cast (by ext l; simp) (.genInvContr (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩})
              (S₁ := {mlLeft len i}) (S₂ := {mlRight len i}) hRCi hRCi hRSi hRSi
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => ((if k then h₁ else h₀) i).1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i ((if k then h₁ else h₀) i).2 0 (len i) (P.hlen i) le_rfl))))
            (.cast (by ext l; simp) (.genInvContr (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩})
              (S₁ := {mlLeft len i}) (S₂ := {mlRight len i}) hRCi hRCi hRSi hRSi
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => (h₀ i).1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => k) 0 (len i) (P.hlen i) le_rfl)))) := by
          have hB : ((if k then h₁ else h₀) i).1 = (h₀ i).1 := by cases k <;> simp [hTagI]
          rw [hB]
          exact .cast_congr _ (GenInvTNEq.genInv_congr hRCi hRCi hRSi hRSi (.refl _) (.refl _)
            (.cast_congr _ (mlSegExpr_congr i (P.hlen i) le_rfl (fun idx _ _ => hwK idx))))
        exact hEqArm.trans (sumOut_empty_cast_one_mul _ _ hW0 _ _ _).symm
      · have hiNotDs : i ∉ dsFull := fun h => hs (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.2
        have hLenPos : 0 < len i := P.hlen i
        dsimp only [prefOutExpr, sufExpr, historyArm_openRect]
        simp only [h0, hiNotDs, hs, hLenPos, ↓reduceDIte]
        have hSeg1 := mlSegExpr_congr (Prem := P.toPrem) i (P.hlen i) le_rfl (fun idx _ _ => hwK idx)
        have hAux : ∀ (a1 a2 : ℕ) (ha : a1 = a2) (h1 : a1 < len i) (h2 : a2 < len i)
            (hEq : ({mlWire len i a1 (le_of_lt h1), mlWire len i (len i) le_rfl} : Finset (MultiLongLeg len)) =
              {mlWire len i a2 (le_of_lt h2), mlWire len i (len i) le_rfl}),
            GenInvTNEq (multiLongThetaInc len) P.toPrem
              (.cast hEq (mlSegExpr len i (fun _ => k) a1 (len i) h1 le_rfl))
              (mlSegExpr len i (fun _ => k) a2 (len i) h2 le_rfl) := by
          intro _ _ ha _ _ _; subst ha; exact .cast_rfl _
        have hSegFinal : GenInvTNEq (multiLongThetaInc len) P.toPrem (S := {mlLeft len i, mlRight len i})
            (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
              (mlSegExpr len i ((if k then h₁ else h₀) i).2 0 (len i) (P.hlen i) le_rfl))
            (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last, h0])
              (mlSegExpr len i (fun _ => k) (r i).val (len i) hiLt le_rfl)) :=
          (GenInvTNEq.cast_congr _ hSeg1).trans
            ((GenInvTNEq.cast_cast (by ext l; simp [mlWire, h0])
              (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last, h0]) _).symm.trans
              (.cast_congr _ (hAux 0 (r i).val h0.symm (P.hlen i) hiLt (by ext l; simp [mlWire, h0]))))
        exact hSegFinal.trans (sumOut_empty_cast_one_mul _ _ hW0 _ _ _).symm
    · by_cases hlt : (r i).val < len i
      · have hPos : 0 < (r i).val := by omega
        have hiNotDs : i ∉ dsFull := fun h => h0 (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.1
        have hwPref : ∀ idx : Fin (len i), idx.val < (r i).val → ((if k then h₁ else h₀) i).2 idx = (h₀ i).2 idx := fun idx hidx => by
          cases k
          · rfl
          · exact (hPref i idx hidx).symm
        have hwSuf : ∀ idx : Fin (len i), (r i).val ≤ idx.val → ((if k then h₁ else h₀) i).2 idx = k := fun idx hidx => by
          cases k
          · exact hSuf0 i idx hidx
          · exact hSuf1 i idx hidx
        have hW1 : Wcut i = {mlWire len i (r i).val (le_of_lt hlt)} := by
          simp only [Wcut, hPos, hlt, and_self, ↓reduceIte]; rfl
        by_cases hs : 0 < (P.anchor i).val
        · -- Use `properSuffix_pull_right`!
          have hPull := properSuffix_pull_right (Prem := P.toPrem) P i hs false ((if k then h₁ else h₀) i) hPos hlt
          have hB : ((if k then h₁ else h₀) i).1 = (h₀ i).1 := by cases k <;> simp [hTagI]
          have hPeq := mlSegExpr_congr (Prem := P.toPrem) i hPos (le_of_lt hlt) (fun idx _ hidx => hwPref idx hidx)
          have hSeq := mlSegExpr_congr (Prem := P.toPrem) i hlt le_rfl (fun idx hidx _ => hwSuf idx hidx)
          dsimp only [prefOutExpr, sufExpr]
          simp only [h0, hlt, hs, hiNotDs, ↓reduceDIte]
          have hRCi : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
            rw [Finset.disjoint_singleton]; intro hE
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp only [mlLeft, Fin.val_zero] at hval; omega
          have hRSi : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlWire len i (r i).val (le_of_lt hlt)} := by
            rw [Finset.disjoint_singleton]; intro hE
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp only [mlLeft, mlWire, Fin.val_zero] at hval; omega
          have hCon : GenInvTNEq (multiLongThetaInc len) P.toPrem
              (.genInvContr (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩})
                (S₁ := {mlLeft len i}) (S₂ := {mlWire len i (r i).val (le_of_lt hlt)}) hRCi hRCi hRSi hRSi
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => ((if k then h₁ else h₀) i).1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i ((if k then h₁ else h₀) i).2 0 (r i).val hPos (le_of_lt hlt))))
              (.genInvContr (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩})
                (S₁ := {mlLeft len i}) (S₂ := {mlWire len i (r i).val (le_of_lt hlt)}) hRCi hRCi hRSi hRSi
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => false) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => (h₀ i).1) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
                (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (h₀ i).2 0 (r i).val hPos (le_of_lt hlt)))) := by
            rw [hB]; exact GenInvTNEq.genInv_congr hRCi hRCi hRSi hRSi (.refl _) (.refl _) (.cast_congr _ hPeq)
          exact (hPull.trans (.cast_congr _ (.sumOut_congr _ (.mul_congr hCon hSeq)))).trans
            (sumOut_mul_cast_cast _ _ hW1 _ _ _ _).symm
        · -- Undecorated arm `s_i = 0`: split directly via `mlSegExpr_split`!
          unfold historyArm_openRect
          simp only [hs, ↓reduceDIte]
          have hSp := mlSegExpr_split (Prem := P.toPrem) i ((if k then h₁ else h₀) i).2 hPos hlt le_rfl
          have hPeq := mlSegExpr_congr (Prem := P.toPrem) i hPos (le_of_lt hlt) (fun idx _ hidx => hwPref idx hidx)
          have hSeq := mlSegExpr_congr (Prem := P.toPrem) i hlt le_rfl (fun idx hidx _ => hwSuf idx hidx)
          dsimp only [prefOutExpr, sufExpr]
          simp only [h0, hlt, hs, hiNotDs, ↓reduceDIte]
          exact ((GenInvTNEq.cast_congr _ (hSp.trans (.cast_congr _ (.sumOut_congr _ (.mul_congr hPeq hSeq))))).trans
            (.cast_cast _ _ _)).trans (sumOut_mul_cast_cast _ _ hW1 _ _ _ _).symm
      · -- Empty suffix `(r i).val = len i`: entire arm is unchanged!
        have hiNotDs : i ∉ dsFull := fun h => h0 (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.1
        have hW0 : Wcut i = ∅ := by dsimp only [Wcut]; rw [ite_eq_right_iff]; intro h; exact False.elim (hlt h.2)
        have hFullR : (r i).val = len i := by have := (r i).isLt; omega
        have hEqHist : (if k then h₁ else h₀) i = h₀ i := by
          cases k
          · rfl
          · exact Prod.ext hTagI.symm (funext fun idx => (hPref i idx (by have := idx.isLt; omega)).symm)
        dsimp only [prefOutExpr, sufExpr]
        simp only [h0, hlt, hiNotDs, ↓reduceDIte]
        rw [hEqHist]
        exact ((GenInvTNEq.cast_rfl _).symm).trans
          (sumOut_empty_mul_cast_one _ _ hW0 _ rfl (historyArm_openRect P i false (h₀ i))).symm
  -- Split `exprListProd` into `sumOut Wc (prefOutProd * sufProd)` and isolate `rightNest dsFull (subExpr (mlSnkScope len r) k)`!
  have hProdSplit : ∀ (ls : List (Fin m)), ls.Nodup → ∀ (k : Bool),
      let hSt := if k then h₁ else h₀
      GenInvTNEq (multiLongThetaInc len) P.toPrem
        (exprListProd (fun i => {mlLeft len i, mlRight len i}) (fun i => historyArm_openRect P i false (hSt i)) ls)
        (.cast (by
          ext ⟨j, t⟩
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
          constructor
          · rintro ⟨(⟨x, hx, hIn⟩ | ⟨x, hx, hIn⟩), hnotW⟩
            · by_cases hx0 : (r x).val = 0
              · simp only [prefOutLegs, hx0, ↓reduceIte, Finset.notMem_empty] at hIn
              · by_cases hxLt : (r x).val < len x
                · have hxP : 0 < (r x).val := by omega
                  simp only [prefOutLegs, hx0, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hIn
                  rcases hIn with hL | hC
                  · exact ⟨x, hx, by simp [hL]⟩
                  · exact absurd hC (fun h => hnotW ⟨x, hx, by simp only [Wcut, hxP, hxLt, and_self, ↓reduceIte, Finset.mem_singleton]; exact h⟩)
                · simp only [prefOutLegs, hx0, hxLt, ↓reduceIte] at hIn; exact ⟨x, hx, hIn⟩
            · by_cases hxd : x ∈ dsFull
              · simp only [sufLegs, hxd, ↓reduceIte] at hIn; exact ⟨x, hx, hIn⟩
              · by_cases hxLt : (r x).val < len x
                · simp only [sufLegs, hxd, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hIn
                  rcases hIn with hC | hR
                  · by_cases hx0 : (r x).val = 0
                    · have hr0 : r x = 0 := Fin.ext hx0
                      exact ⟨x, hx, by simp [hC, hr0, mlLeft]⟩
                    · have hxP : 0 < (r x).val := by omega
                      exact absurd hC (fun h => hnotW ⟨x, hx, by simp only [Wcut, hxP, hxLt, and_self, ↓reduceIte, Finset.mem_singleton]; exact h⟩)
                  · exact ⟨x, hx, by simp [hR]⟩
                · simp only [sufLegs, hxd, hxLt, ↓reduceIte, Finset.notMem_empty] at hIn
          · rintro ⟨x, hx, hLR⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hLR
            refine ⟨?_, ?_⟩
            · by_cases hx0 : (r x).val = 0
              · have hxLt : (r x).val < len x := by rw [hx0]; exact P.hlen x
                have hr0 : r x = 0 := Fin.ext hx0
                by_cases hxd : x ∈ dsFull
                · right; refine ⟨x, hx, ?_⟩; simp only [sufLegs, hxd, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact hLR
                · right; refine ⟨x, hx, ?_⟩; simp only [sufLegs, hxd, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; rw [hr0]; exact hLR
              · by_cases hxLt : (r x).val < len x
                · have hxd : x ∉ dsFull := fun h => hx0 (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.1
                  rcases hLR with hL | hR
                  · left; exact ⟨x, hx, by simp only [prefOutLegs, hx0, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl hL⟩
                  · right; exact ⟨x, hx, by simp only [sufLegs, hxd, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr hR⟩
                · left; refine ⟨x, hx, ?_⟩; simp only [prefOutLegs, hx0, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; exact hLR
            · rintro ⟨y, _, hyW⟩
              by_cases hc : 0 < (r y).val ∧ (r y).val < len y
              · rcases hc with ⟨hc1, hc2⟩
                simp only [Wcut, hc1, hc2, and_self, ↓reduceIte, Finset.mem_singleton] at hyW
                rcases hLR with hL | hR
                · have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (hyW.symm.trans hL)
                  dsimp only [mlLeft] at hval; rw [Fin.val_zero] at hval; omega
                · have hyx : y = x := congrArg Sigma.fst (hyW.symm.trans hR); subst hyx
                  have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (hyW.symm.trans hR)
                  simp [mlRight] at hval; omega
              · simp only [Wcut, hc, ↓reduceIte, Finset.notMem_empty] at hyW)
          (.sumOut (ls.toFinset.biUnion Wcut)
            (.mul (exprListProd prefOutLegs prefOutExpr ls)
              (exprListProd (sufLegs dsFull) (sufExpr dsFull k) ls)))) := by
    intro ls; induction ls with
    | nil =>
      intro _ k; dsimp only [exprListProd]
      exact (sumOut_empty_mul_cast_one _ _ (by simp) _ _ .one).symm
    | cons a es ih =>
      intro hndEs k
      rw [List.nodup_cons] at hndEs
      have ih' := ih hndEs.2 k
      have hHead := hArmDecomp k a
      have hDisjWa : Disjoint (es.toFinset.biUnion prefOutLegs ∪ es.toFinset.biUnion (sufLegs dsFull)) (Wcut a) := by
        rw [Finset.disjoint_right]; intro l hlWa hlEs
        have hlFst : l.1 = a := by
          dsimp only [Wcut] at hlWa; split_ifs at hlWa with hc
          · rw [Finset.mem_singleton.mp hlWa]
          · exact False.elim (Finset.notMem_empty _ hlWa)
        rcases Finset.mem_union.mp hlEs with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨x, hx, hxl⟩
          have hxa : x ≠ a := fun h => hndEs.1 (h ▸ List.mem_toFinset.mp hx)
          dsimp only [prefOutLegs] at hxl
          split_ifs at hxl <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hxl
          all_goals rcases hxl with hE | hE <;> exact hxa ((congrArg Sigma.fst hE).symm.trans hlFst)
        · rcases Finset.mem_biUnion.mp h2 with ⟨x, hx, hxl⟩
          have hxa : x ≠ a := fun h => hndEs.1 (h ▸ List.mem_toFinset.mp hx)
          dsimp only [sufLegs] at hxl
          split_ifs at hxl <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hxl
          all_goals rcases hxl with hE | hE <;> exact hxa ((congrArg Sigma.fst hE).symm.trans hlFst)
      have hDisjWes : Disjoint (prefOutLegs a ∪ sufLegs dsFull a) (es.toFinset.biUnion Wcut) := by
        rw [Finset.disjoint_left]; intro l hlA hlWes
        rcases Finset.mem_biUnion.mp hlWes with ⟨x, hx, hxl⟩
        have hxa : x ≠ a := fun h => hndEs.1 (h ▸ List.mem_toFinset.mp hx)
        have hlFst : l.1 = x := by
          dsimp only [Wcut] at hxl; split_ifs at hxl with hc
          · rw [Finset.mem_singleton.mp hxl]
          · exact False.elim (Finset.notMem_empty _ hxl)
        rcases Finset.mem_union.mp hlA with h1 | h2
        · dsimp only [prefOutLegs] at h1
          split_ifs at h1 <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at h1
          all_goals rcases h1 with hE | hE <;> exact hxa (hlFst.symm.trans (congrArg Sigma.fst hE))
        · dsimp only [sufLegs] at h2
          split_ifs at h2 <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at h2
          all_goals rcases h2 with hE | hE <;> exact hxa (hlFst.symm.trans (congrArg Sigma.fst hE))
      have hShuffle : GenInvTNEq (multiLongThetaInc len) P.toPrem
          (.mul (.mul (prefOutExpr a) (sufExpr dsFull k a))
            (.mul (exprListProd prefOutLegs prefOutExpr es) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es)))
          (.cast (by ac_rfl)
            (.mul (.mul (prefOutExpr a) (exprListProd prefOutLegs prefOutExpr es))
              (.mul (sufExpr dsFull k a) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es)))) := by
        have m1 := GenInvTNEq.mul_assoc (inc := multiLongThetaInc len) (Prem := P.toPrem)
          (prefOutExpr a) (sufExpr dsFull k a)
          (.mul (exprListProd prefOutLegs prefOutExpr es) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es))
        have m2 := GenInvTNEq.mul_swap_left (inc := multiLongThetaInc len) (Prem := P.toPrem)
          (sufExpr dsFull k a) (exprListProd prefOutLegs prefOutExpr es) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es)
        have m3 := GenInvTNEq.mul_assoc_symm (inc := multiLongThetaInc len) (Prem := P.toPrem)
          (prefOutExpr a) (exprListProd prefOutLegs prefOutExpr es)
          (.mul (sufExpr dsFull k a) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es))
        exact m1.trans ((GenInvTNEq.cast_congr _ (((GenInvTNEq.mul_congr (.refl _) m2).trans
          (.mul_cast_right _ _ _)).trans ((GenInvTNEq.cast_congr _ m3).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
      dsimp only [exprListProd]
      have s1 := ((GenInvTNEq.mul_congr hHead ih').trans
        ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
      have s2 := mul_sumOut_push_right (inc := multiLongThetaInc len) (Prem := P.toPrem) (Wcut a)
        (Finset.disjoint_of_subset_left
          (s := (es.toFinset.biUnion prefOutLegs ∪ es.toFinset.biUnion (sufLegs dsFull)) \ es.toFinset.biUnion Wcut)
          Finset.sdiff_subset hDisjWa)
        (.mul (prefOutExpr a) (sufExpr dsFull k a))
        (.sumOut (es.toFinset.biUnion Wcut)
          (.mul (exprListProd prefOutLegs prefOutExpr es) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es)))
      have s3 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := P.toPrem) (es.toFinset.biUnion Wcut)
        hDisjWes
        (.mul (prefOutExpr a) (sufExpr dsFull k a))
        (.mul (exprListProd prefOutLegs prefOutExpr es) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es))
      have hL1 : prefOutLegs a ∪ es.toFinset.biUnion prefOutLegs = (a :: es).toFinset.biUnion prefOutLegs := by
        rw [List.toFinset_cons, Finset.biUnion_insert]
      have hL2 : sufLegs dsFull a ∪ es.toFinset.biUnion (sufLegs dsFull) = (a :: es).toFinset.biUnion (sufLegs dsFull) := by
        rw [List.toFinset_cons, Finset.biUnion_insert]
      have hMulCast : GenInvTNEq (multiLongThetaInc len) P.toPrem
          (.mul (.cast hL1 (.mul (prefOutExpr a) (exprListProd prefOutLegs prefOutExpr es)))
            (.cast hL2 (.mul (sufExpr dsFull k a) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es))))
          (.cast (by rw [hL1, hL2]) (.mul (.mul (prefOutExpr a) (exprListProd prefOutLegs prefOutExpr es))
            (.mul (sufExpr dsFull k a) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es)))) :=
        ((GenInvTNEq.mul_cast_left hL1 _ _).trans (.cast_congr _ (.mul_cast_right hL2 _ _))).trans (.cast_cast _ _ _)
      have s4 := (GenInvTNEq.sumOut_congr (Wcut a) (s3.trans (.cast_congr _ (.sumOut_congr _
        (hShuffle.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ hMulCast.symm)).trans (.cast_cast _ _ _))))))).trans
        ((GenInvTNEq.sumOut_congr (Wcut a) (.cast_congr _ (.sumOut_cast _ _ _))).trans
          ((GenInvTNEq.sumOut_congr (Wcut a) (.cast_cast _ _ _)).trans (.sumOut_cast _ (Wcut a) _)))
      have s5 := GenInvTNEq.sumOut_sumOut (inc := multiLongThetaInc len) (Prem := P.toPrem)
        (es.toFinset.biUnion Wcut) (Wcut a)
        (.mul (.cast hL1 (.mul (prefOutExpr a) (exprListProd prefOutLegs prefOutExpr es)))
          (.cast hL2 (.mul (sufExpr dsFull k a) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) es))))
      have hWmerge : es.toFinset.biUnion Wcut ∪ Wcut a = (a :: es).toFinset.biUnion Wcut := by
        rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm]
      exact ((GenInvTNEq.cast_congr _ (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
        ((GenInvTNEq.cast_congr _ (s4.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)).trans
        (sumOut_cast_set hWmerge _ _ _)
  let prefOutProd := exprListProd prefOutLegs prefOutExpr (List.finRange m)
  have hFactorState : ∀ k : Bool,
      let hSt := if k then h₁ else h₀
      GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlStateExpr len false k (fun i => historyArm_openRect P i false (hSt i)))
        (.cast (by
          rw [Finset.eq_empty_iff_forall_notMem]; intro l hl
          rcases Finset.mem_sdiff.mp hl with ⟨hlIn, hlNot⟩
          have hlWr : l ∈ Wright := by by_contra h; exact hlNot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          rcases Finset.mem_image.mp hlWr with ⟨i, hiF, rfl⟩
          have hiLt : (r i).val < len i := (Finset.mem_filter.mp hiF).2
          rcases Finset.mem_union.mp hlIn with hB | hP
          · rcases Finset.mem_image.mp hB with ⟨x, _, hx⟩
            have hxi : x = i := congrArg Sigma.fst hx; subst hxi
            have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx; simp [mlRight] at hval; omega
          · rcases Finset.mem_union.mp hP with hSrc | hP'
            · simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft, mlRight] at hSrc
              rcases hSrc with ⟨x, hx⟩; have hxi : x = i := congrArg Sigma.fst hx; subst hxi
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx; have := P.hlen x; simp at hval; omega
            · rcases Finset.mem_biUnion.mp hP' with ⟨x, _, hx⟩
              dsimp only [prefOutLegs] at hx
              by_cases hx0 : (r x).val = 0
              · simp [hx0] at hx
              · by_cases hxLt : (r x).val < len x
                · simp only [hx0, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hL | hC
                  · have hix : i = x := congrArg Sigma.fst hL; subst hix
                    have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hL; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
                  · have hix : i = x := congrArg Sigma.fst hC; subst hix
                    have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hC; simp [mlRight] at hval; omega
                · simp only [hx0, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hL | hR
                  · have hix : i = x := congrArg Sigma.fst hL; subst hix
                    have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hL; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
                  · have hix : i = x := congrArg Sigma.fst hR; subst hix; exact hxLt hiLt)
          (.sumOut (Finset.univ \ Wright)
            (.mul (rightNest dsFull hndFull (fun i hi => (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2)
                (subExpr (multiLongThetaInc len) (mlSnkScope len r) (mlCutBdry len r) (mlSnkScope_bdry_sub len P.hlen r) k))
              (.mul (.factor .src false) prefOutProd)))) := by
    intro k
    have hPS := hProdSplit (List.finRange m) (List.nodup_finRange m) k
    let Wc := (List.finRange m).toFinset.biUnion Wcut
    have hDisjWcSrc : Disjoint (multiLongThetaInc len .src) Wc := by
      rw [Finset.disjoint_left]; intro l hS hW
      simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft] at hS
      rcases hS with ⟨i, rfl⟩
      rcases Finset.mem_biUnion.mp hW with ⟨x, _, hx⟩
      dsimp only [Wcut] at hx; split_ifs at hx with hc
      · have hval := congrArg (fun p : MultiLongLeg len => p.2.val) (Finset.mem_singleton.mp hx)
        simp at hval; omega
      · exact Finset.notMem_empty _ hx
    have hDisjWcSnk : Disjoint (multiLongThetaInc len .snk) Wc := by
      rw [Finset.disjoint_left]; intro l hS hW
      simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlRight] at hS
      rcases hS with ⟨i, rfl⟩
      rcases Finset.mem_biUnion.mp hW with ⟨x, _, hx⟩
      dsimp only [Wcut] at hx; split_ifs at hx with hc
      · have hE := Finset.mem_singleton.mp hx
        have hix : i = x := congrArg Sigma.fst hE; subst hix
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp at hval; omega
      · exact Finset.notMem_empty _ hx
    have hDisjWrightPref : Disjoint (multiLongThetaInc len .src ∪ (List.finRange m).toFinset.biUnion prefOutLegs) Wright := by
      rw [Finset.disjoint_right]; intro l hWr hOut
      rcases Finset.mem_image.mp hWr with ⟨i, hiF, rfl⟩
      have hiLt : (r i).val < len i := (Finset.mem_filter.mp hiF).2
      rcases Finset.mem_union.mp hOut with hSrc | hP
      · simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and, mlLeft, mlRight] at hSrc
        rcases hSrc with ⟨x, hx⟩; have hxi : x = i := congrArg Sigma.fst hx; subst hxi
        have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hx; have := P.hlen x; simp at hval; omega
      · rcases Finset.mem_biUnion.mp hP with ⟨x, _, hx⟩
        dsimp only [prefOutLegs] at hx
        by_cases hx0 : (r x).val = 0
        · simp [hx0] at hx
        · by_cases hxLt : (r x).val < len x
          · simp only [hx0, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hL | hC
            · have hix : i = x := congrArg Sigma.fst hL; subst hix
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hL; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
            · have hix : i = x := congrArg Sigma.fst hC; subst hix
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hC; simp [mlRight] at hval; omega
          · simp only [hx0, hxLt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hL | hR
            · have hix : i = x := congrArg Sigma.fst hL; subst hix
              have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hL; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
            · have hix : i = x := congrArg Sigma.fst hR; subst hix; exact hxLt hiLt
    unfold mlStateExpr
    have a1 := (GenInvTNEq.mul_congr (.refl (.factor (MultiLongSite.snk) k)) hPS).trans (.mul_cast_right _ _ _)
    have a2 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := P.toPrem) Wc hDisjWcSnk (.factor (MultiLongSite.snk) k)
      (.mul prefOutProd (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m)))
    have a3 := (GenInvTNEq.mul_congr (.refl (.factor (MultiLongSite.src) false)) (a1.trans ((GenInvTNEq.cast_congr _ a2).trans (.cast_cast _ _ _)))).trans
      (.mul_cast_right _ _ _)
    have a4 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := P.toPrem) Wc hDisjWcSrc (.factor (MultiLongSite.src) false)
      (.mul (.factor (MultiLongSite.snk) k) (.mul prefOutProd (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m))))
    have hWabsorb : Wc ∪ (Finset.univ : Finset (MultiLongLeg len)) = Wright ∪ (Finset.univ \ Wright) := by
      rw [Finset.union_eq_right.mpr (Finset.subset_univ _), Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have a6 : GenInvTNEq (multiLongThetaInc len) P.toPrem (S := ∅)
        (.cast (by ext l; simp) (.sumOut (Finset.univ : Finset (MultiLongLeg len))
          (.mul (.factor .src false) (.mul (.factor .snk k)
            (exprListProd (fun i => {mlLeft len i, mlRight len i}) (fun i => historyArm_openRect P i false ((if k then h₁ else h₀) i)) (List.finRange m))))))
        (.cast (by ext l; simp) (.sumOut (Wright ∪ (Finset.univ \ Wright))
          (.mul (.factor .src false) (.mul (.factor .snk k)
            (.mul prefOutProd (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m))))))) :=
      ((((GenInvTNEq.cast_congr _ (.sumOut_congr (Finset.univ : Finset (MultiLongLeg len))
        (a3.trans ((GenInvTNEq.cast_congr _ a4).trans (.cast_cast _ _ _))))).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_sumOut Wc Finset.univ _)).trans (.cast_cast _ _ _))).trans
        (sumOut_cast_set hWabsorb _ _ _))
    have hReord : GenInvTNEq (multiLongThetaInc len) P.toPrem
        (.mul (.factor .src false) (.mul (.factor .snk k) (.mul prefOutProd (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m)))))
        (.cast (by ac_rfl)
          (.mul (.mul (.factor .snk k) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m)))
            (.mul (.factor .src false) prefOutProd))) := by
      have r1 := GenInvTNEq.mul_swap_left (inc := multiLongThetaInc len) (Prem := P.toPrem)
        (.factor .snk k) prefOutProd (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m))
      have r2 := (GenInvTNEq.mul_congr (.refl (.factor .src false)) r1).trans (.mul_cast_right _ _ _)
      have r3 := GenInvTNEq.mul_assoc_symm (inc := multiLongThetaInc len) (Prem := P.toPrem)
        (.factor .src false) prefOutProd (.mul (.factor .snk k) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m)))
      have r4 := GenInvTNEq.mul_comm (inc := multiLongThetaInc len) (Prem := P.toPrem)
        (.mul (.factor .src false) prefOutProd)
        (.mul (.factor .snk k) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m)))
      exact (r2.trans ((GenInvTNEq.cast_congr _ r3).trans (.cast_cast _ _ _))).trans
        ((GenInvTNEq.cast_congr _ r4).trans (.cast_cast _ _ _))
    have b1 := a6.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hReord).trans (.sumOut_cast _ _ _))).trans
      (.cast_cast _ _ _))
    have b2 := GenInvTNEq.sumOut_split (inc := multiLongThetaInc len) (Prem := P.toPrem) Wright (Finset.univ \ Wright)
      (.mul (.mul (.factor .snk k) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m)))
        (.mul (.factor .src false) prefOutProd))
    have b3 := GenInvTNEq.sumOut_mul_pull_right (inc := multiLongThetaInc len) (Prem := P.toPrem) Wright hDisjWrightPref
      (.mul (.factor MultiLongSite.snk k) (exprListProd (sufLegs dsFull) (sufExpr dsFull k) (List.finRange m)))
      (.mul (.factor MultiLongSite.src false) prefOutProd)
    have b4 := (GenInvTNEq.sumOut_congr (Finset.univ \ Wright) b3).trans (.sumOut_cast _ _ _)
    have b5 := sumOut_mul_replace_left (W := Finset.univ \ Wright) _
      (hRightPull dsFull hndFull (fun i hi => (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2) k)
      (.mul (.factor (MultiLongSite.src) false) prefOutProd)
    exact b1.trans ((GenInvTNEq.cast_congr _ (b2.trans ((GenInvTNEq.cast_congr _
      (b4.trans ((GenInvTNEq.cast_congr _ b5).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans
      (.cast_cast _ _ _))
  -- Apply ONE `premiseSwap` on `mlSnkScope len r`!
  have hSwapSink : GenInvTNEq (multiLongThetaInc len) P.toPrem
      (subExpr (multiLongThetaInc len) (mlSnkScope len r) (mlCutBdry len r) (mlSnkScope_bdry_sub len P.hlen r) false)
      (subExpr (multiLongThetaInc len) (mlSnkScope len r) (mlCutBdry len r) (mlSnkScope_bdry_sub len P.hlen r) true) :=
    .premiseSwap hPremSink (mlSnkScope_bdry_sub len P.hlen r)
  exact (hFactorState false).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (hRightNestCongr dsFull hndFull _ hSwapSink) (.refl _)))).trans
      (hFactorState true).symm)

/-- Helper: monochromatic `mlStateExpr len b b (fun i => mlSegExpr i b)` equals `fullExpr (multiLongThetaInc len) b`! -/
private lemma mlStateExpr_mono_eq_fullExpr {m : ℕ} {len : Fin m → ℕ}
    {Prem : Finset (Finset (MultiLongSite len) × Finset (MultiLongLeg len))}
    (hlen : ∀ i, 1 ≤ len i) (b : Bool) :
    GenInvTNEq (multiLongThetaInc len) Prem
      (mlStateExpr len b b (fun i => .cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
        (mlSegExpr len i (fun _ => b) 0 (len i) (hlen i) le_rfl)))
      (fullExpr (multiLongThetaInc len) b) := by
  -- Merge the `m` arm interval products into one `finsetProdExpr` over all arm sites!
  have hMerge : ∀ (ls : List (Fin m)), ls.Nodup →
      GenInvTNEq (multiLongThetaInc len) Prem
        (exprListProd (fun i => {mlLeft len i, mlRight len i})
          (fun i => .cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
            (mlSegExpr len i (fun _ => b) 0 (len i) (hlen i) le_rfl)) ls)
        (.cast (by
          ext ⟨j, t⟩
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨e, ⟨x, hx, hex⟩, hle⟩, hnot⟩
            rcases Finset.mem_image.mp hex with ⟨_, _, rfl⟩
            refine ⟨x, hx, ?_⟩
            by_contra hNeither; push Not at hNeither
            apply hnot
            refine ⟨x, hx, ⟨_, hex, hle⟩, fun hOr => ?_⟩
            rcases hOr with h0 | h1
            · exact hNeither.1 h0
            · exact hNeither.2 h1
          · rintro ⟨x, hx, hIn⟩
            have hSub := mlInterval_bdry_sub len x (hlen x) le_rfl
            have hInB := hSub (by simp only [Finset.mem_insert, Finset.mem_singleton, mlLeft, mlRight, mlWire, Fin.last] at hIn ⊢; exact hIn)
            rcases Finset.mem_biUnion.mp hInB with ⟨e, he, hle⟩
            refine ⟨⟨e, ⟨x, hx, he⟩, hle⟩, ?_⟩
            rintro ⟨y, _, ⟨e', he', hle'⟩, hyNot⟩
            rcases Finset.mem_image.mp he' with ⟨_, _, rfl⟩
            have hyx : y = x := by
              simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle'
              rcases hle' with h | h <;> rcases hIn with h0 | h1
              · exact congrArg Sigma.fst (h.symm.trans h0)
              · exact congrArg Sigma.fst (h.symm.trans h1)
              · exact congrArg Sigma.fst (h.symm.trans h0)
              · exact congrArg Sigma.fst (h.symm.trans h1)
            subst hyx; exact hyNot hIn)
          (.sumOut (ls.toFinset.biUnion fun x =>
              (mlIntervalScope len x 0 (len x)).biUnion (multiLongThetaInc len) \ {mlLeft len x, mlRight len x})
            (finsetProdExpr (multiLongThetaInc len)
              (ls.toFinset.biUnion fun x => mlIntervalScope len x 0 (len x)) b))) := by
    intro ls; induction ls with
    | nil =>
      intro _; dsimp only [exprListProd]
      have hFP : GenInvTNEq (multiLongThetaInc len) Prem
          (finsetProdExpr (multiLongThetaInc len) (∅ : Finset (MultiLongSite len)) b) (.cast (by simp) .one) := by
        unfold finsetProdExpr
        have hPerm : (∅ : Finset (MultiLongSite len)).toList.Perm [] := by rw [Finset.toList_empty]
        have h1 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := Prem) b hPerm
        dsimp only [listProdExpr] at h1
        exact ((GenInvTNEq.cast_congr _ h1).trans (.cast_congr _ (.cast_cast _ _ _))).trans (.cast_cast _ _ _)
      have hS := ((GenInvTNEq.sumOut_congr (∅ : Finset (MultiLongLeg len)) hFP).trans
        (.sumOut_cast _ _ _)).trans ((GenInvTNEq.cast_congr _ (.sumOut_empty _)).trans (.cast_cast _ _ _))
      have hAux : ∀ (S₁ S₂ : Finset (MultiLongSite len)) (hS1 : S₁ = S₂)
          (W₁ W₂ : Finset (MultiLongLeg len)) (hW1 : W₁ = W₂),
          GenInvTNEq (multiLongThetaInc len) Prem
            (.sumOut W₁ (finsetProdExpr (multiLongThetaInc len) S₁ b))
            (.cast (by rw [hS1, hW1]) (.sumOut W₂ (finsetProdExpr (multiLongThetaInc len) S₂ b))) := by
        intro _ _ hS1 _ _ hW1; subst hS1; subst hW1; exact (GenInvTNEq.cast_rfl _).symm
      exact (((GenInvTNEq.cast_congr _ (hAux _ ∅ (by simp) _ ∅ (by simp))).trans (.cast_cast _ _ _)).trans
        ((GenInvTNEq.cast_congr _ hS).trans (.cast_cast _ _ _))).symm
    | cons a es ih =>
      intro hndEs; rw [List.nodup_cons] at hndEs
      have ih' := ih hndEs.2
      let Aa := mlIntervalScope len a 0 (len a)
      let Aes := es.toFinset.biUnion fun x => mlIntervalScope len x 0 (len x)
      let Wa := Aa.biUnion (multiLongThetaInc len) \ {mlLeft len a, mlRight len a}
      let Wes := es.toFinset.biUnion fun x =>
        (mlIntervalScope len x 0 (len x)).biUnion (multiLongThetaInc len) \ {mlLeft len x, mlRight len x}
      have hDisjA : Disjoint Aa Aes := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨x, hx, h2'⟩
        rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩
        cases hEq; exact hndEs.1 (List.mem_toFinset.mp hx)
      have hDisjL : Disjoint (Aa.biUnion (multiLongThetaInc len)) (Aes.biUnion (multiLongThetaInc len)) := by
        rw [Finset.disjoint_left]; intro ⟨j, t⟩ h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨e1, he1, hl1⟩
        rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
        have hj1 : j = a := by
          simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl1
          rcases hl1 with h | h <;> exact congrArg Sigma.fst h
        rcases Finset.mem_biUnion.mp h2 with ⟨e2, he2, hl2⟩
        rcases Finset.mem_biUnion.mp he2 with ⟨x, hx, he2'⟩
        rcases Finset.mem_image.mp he2' with ⟨_, _, rfl⟩
        have hj2 : j = x := by
          simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl2
          rcases hl2 with h | h <;> exact congrArg Sigma.fst h
        exact hndEs.1 (hj1 ▸ hj2 ▸ List.mem_toFinset.mp hx)
      have hHead : GenInvTNEq (multiLongThetaInc len) Prem (S := {mlLeft len a, mlRight len a})
          (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
            (mlSegExpr len a (fun _ => b) 0 (len a) (hlen a) le_rfl))
          (.cast (by have hsub := mlInterval_bdry_sub len a (hlen a) le_rfl; simpa [Wa, Aa, mlLeft, mlRight, mlWire, Fin.last] using Finset.sdiff_sdiff_eq_self hsub)
            (.sumOut Wa (finsetProdExpr (multiLongThetaInc len) Aa b))) := by
        have hC := mlSegExpr_const (Prem := Prem) a b (hlen a) le_rfl
        unfold subExpr at hC
        exact ((GenInvTNEq.cast_congr _ hC).trans (.cast_cast _ _ _)).trans
          (sumOut_cast_set (by simp [Wa, Aa, mlLeft, mlRight, mlWire, Fin.last]) _ _ _)
      have hFPmerge : GenInvTNEq (multiLongThetaInc len) Prem
          (.mul (finsetProdExpr (multiLongThetaInc len) Aa b) (finsetProdExpr (multiLongThetaInc len) Aes b))
          (.cast (by
            have hU : (a :: es).toFinset.biUnion (fun x => mlIntervalScope len x 0 (len x)) = Aa ∪ Aes := by
              simp [Aa, Aes, Finset.biUnion_insert]
            rw [hU, Finset.union_biUnion])
            (finsetProdExpr (multiLongThetaInc len) ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x 0 (len x)) b)) := by
        have hPerm : (Aa.toList ++ Aes.toList).Perm
            ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x 0 (len x)).toList := by
          refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
          · rw [List.nodup_append]
            refine ⟨Finset.nodup_toList Aa, Finset.nodup_toList Aes, fun x hx y hy hEq => ?_⟩
            exact Finset.disjoint_left.mp hDisjA (Finset.mem_toList.mp hx) (hEq ▸ Finset.mem_toList.mp hy)
          · simp [Aa, Aes, List.mem_append, Finset.mem_toList, Finset.mem_biUnion]
        unfold finsetProdExpr
        have p2 : GenInvTNEq (multiLongThetaInc len) Prem
            (.mul (listProdExpr (multiLongThetaInc len) b Aa.toList) (listProdExpr (multiLongThetaInc len) b Aes.toList))
            (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
              (listProdExpr (multiLongThetaInc len) b (Aa.toList ++ Aes.toList))) := by
          have m1 := GenInvTNEq.mul_congr
            (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := Prem) b Aa.toList).symm
            (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := Prem) b Aes.toList).symm
          have m2 := GenInvTNEq.cast_move_right _ (listProdExprMixed_append (inc := multiLongThetaInc len) (Prem := Prem) (fun _ => b) Aa.toList Aes.toList).symm
          exact m1.trans (m2.trans (.cast_congr _ (listProdExprMixed_const (inc := multiLongThetaInc len) (Prem := Prem) b _)))
        have p3 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := Prem) b hPerm
        exact ((((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)))).trans
            (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
      have hWesSub : Wes ⊆ Aes.biUnion (multiLongThetaInc len) := by
        intro l hl; rcases Finset.mem_biUnion.mp hl with ⟨x, hx, hxl⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxl).1 with ⟨e, he, hle⟩
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨x, hx, he⟩, hle⟩
      dsimp only [exprListProd]
      have s1 := ((GenInvTNEq.mul_congr hHead ih').trans
        ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
      have s2 := mul_sumOut_push_right (inc := multiLongThetaInc len) (Prem := Prem) Wa
        (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjL.symm))
        (finsetProdExpr (multiLongThetaInc len) Aa b) (.sumOut Wes (finsetProdExpr (multiLongThetaInc len) Aes b))
      have s3 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) Wes
        (Finset.disjoint_of_subset_right hWesSub hDisjL)
        (finsetProdExpr (multiLongThetaInc len) Aa b) (finsetProdExpr (multiLongThetaInc len) Aes b)
      have s4 := (GenInvTNEq.sumOut_congr Wa (s3.trans (.cast_congr _ (.sumOut_congr Wes hFPmerge)))).trans
        ((GenInvTNEq.sumOut_congr Wa (.cast_congr _ (.sumOut_cast _ Wes _))).trans
          ((GenInvTNEq.sumOut_congr Wa (.cast_cast _ _ _)).trans (.sumOut_cast _ Wa _)))
      have s5 := GenInvTNEq.sumOut_sumOut (inc := multiLongThetaInc len) (Prem := Prem) Wes Wa
        (finsetProdExpr (multiLongThetaInc len) ((a :: es).toFinset.biUnion fun x => mlIntervalScope len x 0 (len x)) b)
      have hWmerge : Wes ∪ Wa = (a :: es).toFinset.biUnion fun x =>
          (mlIntervalScope len x 0 (len x)).biUnion (multiLongThetaInc len) \ {mlLeft len x, mlRight len x} := by
        rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm]
      exact ((GenInvTNEq.cast_congr _ (s1.trans ((GenInvTNEq.cast_congr _ (s2.trans
        ((GenInvTNEq.cast_congr _ (s4.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)).trans
        (sumOut_cast_set hWmerge _ _ _)
  have hM := hMerge (List.finRange m) (List.nodup_finRange m)
  let Aarms := (List.finRange m).toFinset.biUnion fun x => mlIntervalScope len x 0 (len x)
  let Warms := (List.finRange m).toFinset.biUnion fun x =>
    (mlIntervalScope len x 0 (len x)).biUnion (multiLongThetaInc len) \ {mlLeft len x, mlRight len x}
  have hDisjSrcW : Disjoint (multiLongThetaInc len .src) Warms := by
    rw [Finset.disjoint_left]; intro l hS hW
    simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨i, rfl⟩
    rcases Finset.mem_biUnion.mp hW with ⟨x, _, hx⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxIn, hxNot⟩
    rcases Finset.mem_biUnion.mp hxIn with ⟨e, he, hle⟩
    rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩
    have hix : i = x := by
      simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
      rcases hle with h | h <;> exact congrArg Sigma.fst h
    subst hix; exact hxNot (Finset.mem_insert_self _ _)
  have hDisjSnkW : Disjoint (multiLongThetaInc len .snk) Warms := by
    rw [Finset.disjoint_left]; intro l hS hW
    simp only [multiLongThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨i, rfl⟩
    rcases Finset.mem_biUnion.mp hW with ⟨x, _, hx⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxIn, hxNot⟩
    rcases Finset.mem_biUnion.mp hxIn with ⟨e, he, hle⟩
    rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩
    have hix : i = x := by
      simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
      rcases hle with h | h <;> exact congrArg Sigma.fst h
    subst hix; exact hxNot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
  have hFPfull : GenInvTNEq (multiLongThetaInc len) Prem
      (.mul (.factor .src b) (.mul (.factor .snk b) (finsetProdExpr (multiLongThetaInc len) Aarms b)))
      (.cast (by
        ext ⟨j, t⟩
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨e, he⟩
          cases e with
          | src => exact Or.inl he
          | snk => exact Or.inr (Or.inl he)
          | arm i k =>
            exact Or.inr (Or.inr ⟨MultiLongSite.arm i k,
              Finset.mem_biUnion.mpr ⟨i, by simp, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, k.isLt⟩, rfl⟩⟩, he⟩)
        · rintro (h | h | ⟨e, _, h⟩)
          · exact ⟨.src, h⟩
          · exact ⟨.snk, h⟩
          · exact ⟨e, h⟩)
        (finsetProdExpr (multiLongThetaInc len) Finset.univ b)) := by
    have hPerm : (.src :: .snk :: Aarms.toList).Perm (Finset.univ : Finset (MultiLongSite len)).toList := by
      refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
      · rw [List.nodup_cons, List.nodup_cons]
        exact ⟨by simp [Aarms, mlIntervalScope], by simp [Aarms, mlIntervalScope], Finset.nodup_toList _⟩
      · simp only [List.mem_cons, Finset.mem_toList, Finset.mem_univ, iff_true, Aarms,
          Finset.mem_biUnion, List.mem_toFinset, List.mem_finRange, true_and, mlIntervalScope,
          Finset.mem_image, Finset.mem_filter]
        cases e with
        | src => left; rfl
        | snk => right; left; rfl
        | arm i k => right; right; exact ⟨i, k, ⟨Nat.zero_le _, k.isLt⟩, rfl⟩
    unfold finsetProdExpr
    have p1 := GenInvTNEq.mul_cast_right (inc := multiLongThetaInc len) (Prem := Prem)
      (by rw [Finset.toList_toFinset]) (.factor .snk b) (listProdExpr (multiLongThetaInc len) b Aarms.toList)
    have p2 := (GenInvTNEq.mul_congr (.refl (.factor .src b)) p1).trans (.mul_cast_right _ _ _)
    have p3 : GenInvTNEq (multiLongThetaInc len) Prem
        (.mul (.factor .src b) (.mul (.factor .snk b) (listProdExpr (multiLongThetaInc len) b Aarms.toList)))
        (.cast (by ext v; simp [Finset.mem_biUnion])
          (listProdExpr (multiLongThetaInc len) b (.src :: .snk :: Aarms.toList))) := by
      dsimp only [listProdExpr]
      have a1 := GenInvTNEq.mul_cast_right (inc := multiLongThetaInc len) (Prem := Prem)
        (show multiLongThetaInc len MultiLongSite.snk ∪ Aarms.toList.toFinset.biUnion (multiLongThetaInc len) =
          (MultiLongSite.snk :: Aarms.toList).toFinset.biUnion (multiLongThetaInc len) by rw [List.toFinset_cons, Finset.biUnion_insert])
        (.factor MultiLongSite.src b) (.mul (.factor MultiLongSite.snk b) (listProdExpr (multiLongThetaInc len) b Aarms.toList))
      exact (GenInvTNEq.cast_move_right _ a1.symm).trans (GenInvTNEq.cast_cast _ _ _).symm
    have p4 := GenInvTNEq.listProdExpr_perm (inc := multiLongThetaInc len) (Prem := Prem) b hPerm
    exact (p2.trans ((GenInvTNEq.cast_congr _ (p3.trans ((GenInvTNEq.cast_congr _ p4).trans (.cast_cast _ _ _)))).trans
      (.cast_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _).symm
  unfold mlStateExpr fullExpr subExpr
  have a1 := (GenInvTNEq.mul_congr (.refl (.factor (MultiLongSite.snk) b)) hM).trans (.mul_cast_right _ _ _)
  have a2 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) Warms hDisjSnkW
    (.factor (MultiLongSite.snk) b) (finsetProdExpr (multiLongThetaInc len) Aarms b)
  have a3 := (GenInvTNEq.mul_congr (.refl (.factor (MultiLongSite.src) b)) (a1.trans ((GenInvTNEq.cast_congr _ a2).trans (.cast_cast _ _ _)))).trans
    (.mul_cast_right _ _ _)
  have a4 := mul_sumOut_push_left (inc := multiLongThetaInc len) (Prem := Prem) Warms hDisjSrcW
    (.factor (MultiLongSite.src) b) (.mul (.factor (MultiLongSite.snk) b) (finsetProdExpr (multiLongThetaInc len) Aarms b))
  have hWuniv : Warms ∪ (Finset.univ : Finset (MultiLongLeg len)) =
      (Finset.univ : Finset (MultiLongSite len)).biUnion (multiLongThetaInc len) \ ∅ := by
    rw [Finset.union_eq_right.mpr (Finset.subset_univ _), Finset.sdiff_empty]
    ext ⟨j, t⟩; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    by_cases ht0 : t.val = 0
    · exact ⟨.src, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [mlLeft]; exact Fin.ext ht0.symm⟩⟩
    · exact ⟨.arm j ⟨t.val - 1, by have := t.isLt; omega⟩, by
        simp only [multiLongThetaInc, Finset.mem_insert, Finset.mem_singleton]
        right; congr 1; exact Fin.ext (by simp; omega)⟩
  exact ((((GenInvTNEq.cast_congr _ (.sumOut_congr (Finset.univ : Finset (MultiLongLeg len))
    (a3.trans ((GenInvTNEq.cast_congr _ (a4.trans (.cast_congr _ ((GenInvTNEq.sumOut_congr Warms hFPfull).trans
      (.sumOut_cast _ Warms _))))).trans ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))))).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_sumOut Warms Finset.univ _)).trans (.cast_cast _ _ _))).trans
    (sumOut_cast_set hWuniv _ _ _))

/-- **HEADLINE THEOREM C1 (`prefixAnchored_genInvTNEq_of_wordPath`, `16a-prefix-syntax.md`):**
For ANY arm count `m`, ANY arm lengths `len : Fin m → ℕ` (`len i ≥ 1`), and ANY source-anchored
separate-hub family `P : PrefixAnchoredTheta len`, every walk in the terminal word graph from
`monoWordVertex len false` to `monoWordVertex len true` compiles into a pure fixed-leg
`GenInvTNEq` derivation on `multiLongThetaInc len`! -/
theorem prefixAnchored_genInvTNEq_of_wordPath {m : ℕ} {len : Fin m → ℕ}
    (P : PrefixAnchoredTheta len)
    (hPath : Relation.ReflTransGen (TerminalWordAdj P)
      (monoWordVertex len false) (monoWordVertex len true)) :
    GenInvTNEq (multiLongThetaInc len) P.toPrem
      (fullExpr (multiLongThetaInc len) false) (fullExpr (multiLongThetaInc len) true) := by
  -- Helper: collapse `historyArm_openRect P i b (b, fun _ => b)` to `mlSegExpr i (fun _ => b) 0 (len i)`!
  have hCollapseMono : ∀ (b : Bool) (i : Fin m),
      GenInvTNEq (multiLongThetaInc len) P.toPrem
        (historyArm_openRect P i b (b, fun _ => b))
        (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last])
          (mlSegExpr len i (fun _ => b) 0 (len i) (P.hlen i) le_rfl)) := by
    intro b i
    by_cases hs : 0 < (P.anchor i).val
    · by_cases hsLt : (P.anchor i).val < len i
      · have hPull := properSuffix_pull_right (Prem := P.toPrem) P i hs b (b, fun _ => b) hs hsLt
        have hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
          rw [Finset.disjoint_singleton]; intro hE
          have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
        have hSelf : GenInvTNEq (multiLongThetaInc len) P.toPrem
            (.genInvContr (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩})
              (S₁ := {mlLeft len i}) (S₂ := {mlWire len i (P.anchor i).val (le_of_lt hsLt)})
              hRC hRC hRC hRC
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => b) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => b) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
              (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => b) 0 (P.anchor i).val hs (le_of_lt hsLt))))
            (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => b) 0 (P.anchor i).val hs (le_of_lt hsLt))) :=
          GenInvTNEq.genInv_self hRC _
        exact (hPull.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
          ((GenInvTNEq.mul_congr hSelf (.refl _)).trans (.mul_cast_left _ _ _))).trans
          (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))).trans ((GenInvTNEq.cast_cast _ _ _).symm.trans
          (.cast_congr _ (mlSegExpr_split i (fun _ => b) hs hsLt le_rfl).symm))
      · have hsFull : (P.anchor i).val = len i := by have := (P.anchor i).isLt; omega
        unfold historyArm_openRect; simp only [hs, ↓reduceDIte]
        have hSegEq : GenInvTNEq (multiLongThetaInc len) P.toPrem
            (S := {mlLeft len i} ∪ {⟨i, P.anchor i⟩})
            (.cast (by
              have hCR : (⟨i, P.anchor i⟩ : MultiLongLeg len) = mlRight len i := by simp only [mlRight]; congr 1; exact Fin.ext hsFull
              ext l; simp [mlLeft, mlRight, mlWire, Fin.last, hCR])
              (mlSegExpr len i (fun _ => b) 0 (len i) (P.hlen i) le_rfl))
            (.cast (by ext l; simp [mlLeft, mlWire])
              (mlSegExpr len i (fun _ => b) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt))) := by
          have hAux : ∀ (b1 b2 : ℕ) (hb : b1 = b2) (h1 : 0 < b1) (h2 : 0 < b2) (hl1 : b1 ≤ len i) (hl2 : b2 ≤ len i)
              (hEq : ({mlWire len i 0 (Nat.zero_le _), mlWire len i b1 hl1} : Finset (MultiLongLeg len)) =
                {mlWire len i 0 (Nat.zero_le _), mlWire len i b2 hl2}),
              GenInvTNEq (multiLongThetaInc len) P.toPrem
                (.cast hEq (mlSegExpr len i (fun _ => b) 0 b1 h1 hl1))
                (mlSegExpr len i (fun _ => b) 0 b2 h2 hl2) := by
            intro _ _ hb _ _ _ _ _; subst hb; exact .cast_rfl _
          exact (GenInvTNEq.cast_cast _ _ _).symm.trans
            (.cast_congr _ (hAux (len i) (P.anchor i).val hsFull.symm (P.hlen i) hs le_rfl _
              (by ext l; simp [mlWire, hsFull])))
        have hCeq : ({⟨i, P.anchor i⟩} : Finset (MultiLongLeg len)) = {mlRight len i} := by
          congr 1; simp only [mlRight]; congr 1; exact Fin.ext hsFull
        have hRC : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {⟨i, P.anchor i⟩} := by
          rw [Finset.disjoint_singleton]; intro hE
          have := congrArg (fun p : MultiLongLeg len => p.2.val) hE; simp [mlLeft] at this; omega
        have hRS : Disjoint ({mlLeft len i} : Finset (MultiLongLeg len)) {mlRight len i} := by
          rw [Finset.disjoint_singleton]; intro hE
          have hval := congrArg (fun p : MultiLongLeg len => p.2.val) hE; have := P.hlen i; simp [mlLeft, mlRight] at hval; omega
        have hSubS2 := genInvContr_cast_S2 (inc := multiLongThetaInc len) (Prem := P.toPrem)
          (R := {mlLeft len i}) (C := {⟨i, P.anchor i⟩}) (S₁ := {mlLeft len i}) (T := {mlLeft len i, mlRight len i})
          hCeq.symm hRC hRC hRS hRS hRC hRC (by ext l; simp) (by rw [hCeq]; ext l; simp)
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => b) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
          (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => b) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt)))
          (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => b) 0 (len i) (P.hlen i) le_rfl))
        have hArg : GenInvTNEq (multiLongThetaInc len) P.toPrem (S := {mlLeft len i} ∪ {⟨i, P.anchor i⟩})
            (.cast (show ({mlLeft len i} : Finset (MultiLongLeg len)) ∪ {mlRight len i} = {mlLeft len i} ∪ {⟨i, P.anchor i⟩} by rw [hCeq])
              (.cast (by ext l; simp [mlLeft, mlRight, mlWire, Fin.last]) (mlSegExpr len i (fun _ => b) 0 (len i) (P.hlen i) le_rfl)))
            (.cast (by ext l; simp [mlLeft, mlWire]) (mlSegExpr len i (fun _ => b) 0 (P.anchor i).val hs (Nat.le_of_lt_succ (P.anchor i).isLt))) :=
          (GenInvTNEq.cast_cast _ _ _).trans hSegEq
        exact (hSubS2.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr hRC hRC hRC hRC (.refl _) (.refl _) hArg)).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_self hRC _)).trans (.cast_cast _ _ _)))).trans
          ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr (by rw [hCeq]; ext l; simp) hSegEq.symm) |>.trans (.cast_cast _ _ _))
    · unfold historyArm_openRect; simp only [hs, ↓reduceDIte]; exact .refl _
  -- Helper: recolor source from `false` to `true` at `monoWordVertex len true`!
  have hPremAnchor : (mlSrcScope len P.anchor, mlCutBdry len P.anchor) ∈ P.toPrem := by
    rw [← mlSrcScope_boundary len P.hlen P.anchor]
    exact Finset.mem_image.mpr ⟨mlSrcScope len P.anchor, Finset.mem_insert_self _ _, rfl⟩
  let dsAll : List (Fin m) := (Finset.univ.filter (fun j : Fin m => 0 < (P.anchor j).val)).toList
  have hEndSrc : GenInvTNEq (multiLongThetaInc len) P.toPrem
      (mlStateExpr len false true (fun i => historyArm_openRect P i false (true, fun _ => true)))
      (mlStateExpr len true true (fun i => historyArm_openRect P i true (true, fun _ => true))) := by
    refine sourceMinPrefix_swap_decorated P.hlen P.anchor hPremAnchor dsAll (Finset.nodup_toList _)
      (fun j hj => (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2) false true true
      (fun _ => true) (fun _ _ => true) _ _ ?_ ?_
    · intro j hj
      have hjP : 0 < (P.anchor j).val := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
      simp only [historyArm_openRect, hjP, ↓reduceDIte]; exact ⟨.refl _, .refl _⟩
    · intro j hjNot
      have hj0 : (P.anchor j).val = 0 := by
        have : ¬ (0 < (P.anchor j).val) := fun hP =>
          hjNot (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩))
        omega
      left; refine ⟨hj0, ?_⟩
      simp only [historyArm_openRect, show ¬ (0 < (P.anchor j).val) by omega, ↓reduceDIte]; exact .refl _
  -- Lift `EqvGen (ArmHistRel P i)` to `mlStateExpr`!
  have hEqvLift : ∀ (k : Bool) (h : ∀ j : Fin m, ArmHist len j) (i : Fin m)
      (a b : ArmHist len i), Relation.EqvGen (ArmHistRel P i) a b →
      GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlStateExpr len false k (fun j => historyArm_openRect P j false (if hj : j = i then hj ▸ a else h j)))
        (mlStateExpr len false k (fun j => historyArm_openRect P j false (if hj : j = i then hj ▸ b else h j))) := by
    intro k h i a b hEqv
    induction hEqv with
    | rel x y hxy =>
      let h' : ∀ j : Fin m, ArmHist len j := fun j => if hj : j = i then hj ▸ x else h j
      have h'i : h' i = x := by simp [h']
      have hStep := oneAxisPrefixSwap_decorated P k h' i y (h'i.symm ▸ hxy)
      have hEq1 : (fun j => historyArm_openRect P j false (if hj : j = i then hj ▸ y else h' j)) =
          (fun j => historyArm_openRect P j false (if hj : j = i then hj ▸ y else h j)) := by
        funext j; by_cases hj : j = i <;> simp [h', hj]
      rwa [hEq1] at hStep
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  -- Compile any `ReflTransGen (TerminalWordAdj P)` walk!
  have hWalk : ∀ {u v : Bool × ∀ i : Fin m, ArmHist len i},
      Relation.ReflTransGen (TerminalWordAdj P) u v →
      GenInvTNEq (multiLongThetaInc len) P.toPrem
        (mlStateExpr len false u.1 (fun i => historyArm_openRect P i false (u.2 i)))
        (mlStateExpr len false v.1 (fun i => historyArm_openRect P i false (v.2 i))) := by
    intro u v hW
    induction hW with
    | refl => exact .refl _
    | @tail x y _ hxy ih =>
      refine ih.trans ?_
      cases hxy with
      | histEquiv k h i hi' heqv =>
        have hEq0 : (fun j => historyArm_openRect P j false (if hj : j = i then hj ▸ h i else h j)) =
            (fun j => historyArm_openRect P j false (h j)) := by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have hLift := hEqvLift k h i (h i) hi' heqv
        rwa [hEq0] at hLift
      | sinkFwd r hr h₀ h₁ hTag hPref hSuf0 hSuf1 =>
        exact fullSuffixBatch_exactSinkSwap P r hr h₀ h₁ hTag hPref hSuf0 hSuf1
      | sinkBwd r hr h₀ h₁ hTag hPref hSuf0 hSuf1 =>
        exact (fullSuffixBatch_exactSinkSwap P r hr h₀ h₁ hTag hPref hSuf0 hSuf1).symm
  have hStart : GenInvTNEq (multiLongThetaInc len) P.toPrem
      (fullExpr (multiLongThetaInc len) false)
      (mlStateExpr len false false (fun i => historyArm_openRect P i false (false, fun _ => false))) :=
    (mlStateExpr_mono_eq_fullExpr P.hlen false).symm.trans
      (.cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
        (exprListProd_congr _ fun i _ => (hCollapseMono false i).symm)))))
  have hEnd : GenInvTNEq (multiLongThetaInc len) P.toPrem
      (mlStateExpr len true true (fun i => historyArm_openRect P i true (true, fun _ => true)))
      (fullExpr (multiLongThetaInc len) true) :=
    (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
      (exprListProd_congr _ fun i _ => hCollapseMono true i))))).trans
      (mlStateExpr_mono_eq_fullExpr P.hlen true)
  exact hStart.trans ((hWalk hPath).trans (hEndSrc.trans hEnd))

end PartCPrefixAnchoredCompiler


/-! ==========================================================================
## Part D — Integral Premise-Ideal / Prime-Division Obstruction, Affine `p`-Group Lifting,
##          and Concrete `ℝP²` & Fano Witnesses (`16a-integral.md`, `16a-affine-fibers.md`)
========================================================================== -/

section PartDIntegralIdealObstruction

/-! #### D1. Entrywise Premise Ideal & Monochrome Switch Criterion (`16a-integral.md`) -/

/-- Entrywise polynomial variables `(world, site, incidentLegAssignment)` for a finite hypergraph
`inc : E → Finset L` at wire dimensions `dims : L → ℕ`. -/
abbrev EntryVar {E L : Type} (inc : E → Finset L) (dims : L → ℕ) : Type :=
  Σ (p : Bool × E), (∀ l : inc p.2, Fin (dims l.val))

/-- Exact entrywise sub-contraction polynomial of scope `A` with boundary `O`, world `b`, and
boundary assignment `y : ∀ l : O, Fin (dims l.val)`, mirroring `evalSubTNK`. -/
noncomputable def subContrPoly (R : Type*) [CommRing R] {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ)
    (A : Finset E) (O : Finset L) (b : Bool) (y : ∀ l : O, Fin (dims l.val)) :
    MvPolynomial (EntryVar inc dims) R :=
  ∑ w : (∀ l : ((A.biUnion inc) \ O : Finset L), Fin (dims l.val)),
    ∏ e : A, MvPolynomial.X ⟨(b, e.val), fun l =>
      if h : l.val ∈ O then y ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩⟩

/-- Full contraction polynomial of world `b`, mirroring `evalFullTNK inc T ∅`. -/
noncomputable def fullPoly (R : Type*) [CommRing R] {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ) (b : Bool) :
    MvPolynomial (EntryVar inc dims) R :=
  subContrPoly R inc dims Finset.univ ∅ b (fun l => (Finset.notMem_empty l.val l.2).elim)

/-- Mixed-coloring full contraction polynomial for `col : E → Bool`. -/
noncomputable def mixedFullPoly (R : Type*) [CommRing R] {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ) (col : E → Bool) :
    MvPolynomial (EntryVar inc dims) R :=
  ∑ w : (∀ l : ((Finset.univ.biUnion inc) \ ∅ : Finset L), Fin (dims l.val)),
    ∏ e : (Finset.univ : Finset E), MvPolynomial.X ⟨(col e.val, e.val), fun l =>
      w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, by simp⟩⟩⟩

/-- Target polynomial difference `fullDelta = fullPoly false - fullPoly true`. -/
noncomputable def fullDelta (R : Type*) [CommRing R] {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ) : MvPolynomial (EntryVar inc dims) R :=
  fullPoly R inc dims false - fullPoly R inc dims true

/-- Entrywise premise generator set `{subContrPoly A O false y - subContrPoly A O true y}`. -/
def entryPremGenSet (R : Type*) [CommRing R] {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ)
    (Prem : Finset (Finset E × Finset L)) : Set (MvPolynomial (EntryVar inc dims) R) :=
  {p | ∃ ao ∈ Prem, ∃ y : (∀ l : ao.2, Fin (dims l.val)),
    p = subContrPoly R inc dims ao.1 ao.2 false y - subContrPoly R inc dims ao.1 ao.2 true y}

/-- Ordinary polynomial ideal generated by all entrywise premise differences over `R`. -/
noncomputable def entryPremIdeal (R : Type*) [CommRing R] {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ)
    (Prem : Finset (Finset E × Finset L)) : Ideal (MvPolynomial (EntryVar inc dims) R) :=
  Ideal.span (entryPremGenSet R inc dims Prem)

/-- Single monochrome premise switch step: flip all sites in a boundary-closed premise `ao ∈ Prem`
from monochrome color `b` to `!b`. -/
def MonoSwitchStep {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) (col₁ col₂ : E → Bool) : Prop :=
  ∃ ao ∈ Prem, ∃ b : Bool,
    boundaryLegs inc ao.1 ⊆ ao.2 ∧ ao.2 ⊆ ao.1.biUnion inc ∧
    (∀ e ∈ ao.1, col₁ e = b) ∧ (∀ e ∈ ao.1, col₂ e = !b) ∧
    (∀ e ∉ ao.1, col₁ e = col₂ e)

/-- Reachability from all-`false` to all-`true` by monochrome premise switches. -/
def MonoSwitchReach {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  Relation.ReflTransGen (MonoSwitchStep inc Prem) (fun _ => false) (fun _ => true)

/-- Connectedness of a site subset `S` via shared hypergraph legs. -/
def HyperConnected {E L : Type} (inc : E → Finset L) (S : Finset E) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S,
    Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ ∃ l, l ∈ inc u ∧ l ∈ inc v) e₁ e₂

/-! ##### Generic `keepSum` linear functional on `MvPolynomial` -/

private noncomputable def keepSum {σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep] (f : MvPolynomial σ R) : R :=
  f.support.sum fun m => if Keep m then f.coeff m else 0

private lemma keepSum_eq_sum_of_subset {σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep]
    {f : MvPolynomial σ R} {S : Finset (σ →₀ ℕ)} (hS : f.support ⊆ S) :
    keepSum Keep f = ∑ m ∈ S, if Keep m then f.coeff m else 0 := by
  unfold keepSum
  refine Finset.sum_subset hS fun m _ hmNot => ?_
  have h0 : f.coeff m = 0 := by
    by_contra hne; exact hmNot (MvPolynomial.mem_support_iff.mpr hne)
  simp [h0]

private lemma keepSum_zero {σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep] :
    keepSum Keep (0 : MvPolynomial σ R) = 0 := by
  rw [keepSum_eq_sum_of_subset Keep (S := ∅) (by simp)]; simp

private lemma keepSum_add {σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep] (f g : MvPolynomial σ R) :
    keepSum Keep (f + g) = keepSum Keep f + keepSum Keep g := by
  classical
  let S : Finset (σ →₀ ℕ) := (f + g).support ∪ f.support ∪ g.support
  rw [keepSum_eq_sum_of_subset Keep (S := S) (fun m hm => Finset.mem_union_left _ (Finset.mem_union_left _ hm)),
      keepSum_eq_sum_of_subset Keep (S := S) (fun m hm => Finset.mem_union_left _ (Finset.mem_union_right _ hm)),
      keepSum_eq_sum_of_subset Keep (S := S) (fun m hm => Finset.mem_union_right _ hm),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hK : Keep m <;> simp [hK]

private lemma keepSum_sub {σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep] (f g : MvPolynomial σ R) :
    keepSum Keep (f - g) = keepSum Keep f - keepSum Keep g := by
  classical
  let S : Finset (σ →₀ ℕ) := (f - g).support ∪ f.support ∪ g.support
  rw [keepSum_eq_sum_of_subset Keep (S := S) (fun m hm => Finset.mem_union_left _ (Finset.mem_union_left _ hm)),
      keepSum_eq_sum_of_subset Keep (S := S) (fun m hm => Finset.mem_union_left _ (Finset.mem_union_right _ hm)),
      keepSum_eq_sum_of_subset Keep (S := S) (fun m hm => Finset.mem_union_right _ hm),
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hK : Keep m <;> simp [hK]

private lemma keepSum_sum {ι σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    keepSum Keep (∑ i ∈ s, f i) = ∑ i ∈ s, keepSum Keep (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [keepSum_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, keepSum_add, ih]

private lemma keepSum_C_mul {σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep] (c : R) (f : MvPolynomial σ R) :
    keepSum Keep (MvPolynomial.C c * f) = c * keepSum Keep f := by
  classical
  let S : Finset (σ →₀ ℕ) := (MvPolynomial.C c * f).support ∪ f.support
  rw [keepSum_eq_sum_of_subset Keep (S := S) Finset.subset_union_left,
      keepSum_eq_sum_of_subset Keep (S := S) Finset.subset_union_right,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hK : Keep m <;> simp [hK, MvPolynomial.coeff_C_mul]

private lemma keepSum_monomial {σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep] (m : σ →₀ ℕ) (c : R) :
    keepSum Keep (MvPolynomial.monomial m c) = if Keep m then c else 0 := by
  classical
  let S : Finset (σ →₀ ℕ) := insert m (MvPolynomial.monomial m c).support
  rw [keepSum_eq_sum_of_subset Keep (S := S) (Finset.subset_insert _ _)]
  rw [Finset.sum_eq_single m]
  · simp [MvPolynomial.coeff_monomial]
  · intro m' _ hne
    have h0 : (MvPolynomial.monomial m c).coeff m' = 0 := by
      simp [MvPolynomial.coeff_monomial, hne.symm]
    simp [h0]
  · intro hm; exact absurd (Finset.mem_insert_self m _) hm

private lemma keepSum_mul_eq_zero_of_monomial {σ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep] {g : MvPolynomial σ R}
    (hMon : ∀ m : σ →₀ ℕ, keepSum Keep (MvPolynomial.monomial m 1 * g) = 0)
    (q : MvPolynomial σ R) : keepSum Keep (q * g) = 0 := by
  have hAll : ∀ p : MvPolynomial σ R, ∀ m : σ →₀ ℕ,
      keepSum Keep (MvPolynomial.monomial m 1 * (p * g)) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro m
      rw [show MvPolynomial.monomial m 1 * (MvPolynomial.C a * g) =
          MvPolynomial.C a * (MvPolynomial.monomial m 1 * g) by ring,
          keepSum_C_mul, hMon m, mul_zero]
    | add p₁ p₂ ih₁ ih₂ =>
      intro m
      rw [show MvPolynomial.monomial m 1 * ((p₁ + p₂) * g) =
          MvPolynomial.monomial m 1 * (p₁ * g) + MvPolynomial.monomial m 1 * (p₂ * g) by ring,
          keepSum_add, ih₁ m, ih₂ m, add_zero]
    | mul_X p₁ s ih =>
      intro m
      have hX : MvPolynomial.monomial m (1 : R) * MvPolynomial.X s =
          MvPolynomial.monomial (m + Finsupp.single s 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [show MvPolynomial.monomial m 1 * (p₁ * MvPolynomial.X s * g) =
          (MvPolynomial.monomial m 1 * MvPolynomial.X s) * (p₁ * g) by ring, hX]
      exact ih (m + Finsupp.single s 1)
  have hOne : MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : R) = 1 := by
    rw [← MvPolynomial.C_apply, map_one]
  simpa [hOne] using hAll q 0

private lemma keepSum_eq_zero_of_mem_span {σ τ R : Type*} [CommRing R]
    (Keep : (σ →₀ ℕ) → Prop) [DecidablePred Keep]
    (φ : MvPolynomial τ R →+* MvPolynomial σ R)
    (G : Set (MvPolynomial τ R))
    (hGen : ∀ g ∈ G, ∀ m : σ →₀ ℕ, keepSum Keep (MvPolynomial.monomial m 1 * φ g) = 0)
    {f : MvPolynomial τ R} (hf : f ∈ Ideal.span G) :
    keepSum Keep (φ f) = 0 := by
  have hInd : ∀ x ∈ Ideal.span G, ∀ q : MvPolynomial σ R, keepSum Keep (q * φ x) = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro g hg q
      exact keepSum_mul_eq_zero_of_monomial Keep (hGen g hg) q
    · intro q; simp [keepSum_zero]
    · intro a b _ _ iha ihb q
      rw [map_add, mul_add, keepSum_add, iha q, ihb q, add_zero]
    · intro r a _ iha q
      rw [smul_eq_mul, map_mul, ← mul_assoc]
      exact iha (q * φ r)
  simpa using hInd f hf 1

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → (α →₀ ℕ)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma prod_X_eq_monomial {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (v i) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (v i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [← MvPolynomial.C_apply, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

/-! ##### Reverse direction: `MonoSwitchReach → fullDelta ∈ entryPremIdeal` -/

private lemma mixedFullPoly_const (R : Type*) [CommRing R] {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ) (b : Bool) :
    mixedFullPoly R inc dims (fun _ => b) = fullPoly R inc dims b := by
  unfold mixedFullPoly fullPoly subContrPoly
  refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun e _ => ?_
  simp

private lemma mixedFullPoly_step_mem_ideal (R : Type*) [CommRing R]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ)
    (Prem : Finset (Finset E × Finset L)) {col₁ col₂ : E → Bool}
    (hStep : MonoSwitchStep inc Prem col₁ col₂) :
    mixedFullPoly R inc dims col₁ - mixedFullPoly R inc dims col₂ ∈ entryPremIdeal R inc dims Prem := by
  classical
  rcases hStep with ⟨⟨A, O⟩, hAO, b, hBdry, hSub, hC1, hC2, hOut⟩
  let AllW : Finset L := (Finset.univ : Finset E).biUnion inc \ ∅
  let IntW : Finset L := A.biUnion inc \ O
  let ExtW : Finset L := AllW \ IntW
  have hIntSub : IntW ⊆ AllW := by
    intro l hl
    rcases Finset.mem_sdiff.mp hl with ⟨hlIn, _⟩
    rcases Finset.mem_biUnion.mp hlIn with ⟨e, _, hle⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, by simp⟩
  have hOSubExt : O ⊆ ExtW := by
    intro l hl
    have hlIn : l ∈ A.biUnion inc := hSub hl
    rcases Finset.mem_biUnion.mp hlIn with ⟨e, _, hle⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, by simp⟩,
       fun hI => (Finset.mem_sdiff.mp hI).2 hl⟩
  have hOutSubExt : ∀ e : E, e ∉ A → inc e ⊆ ExtW := by
    intro e he l hle
    refine Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, by simp⟩,
       fun hI => ?_⟩
    rcases Finset.mem_sdiff.mp hI with ⟨hInA, hNotO⟩
    have hB : l ∈ boundaryLegs inc A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_, ⟨e, he, hle⟩⟩
      exact Finset.mem_biUnion.mp hInA
    exact hNotO (hBdry hB)
  -- Equivalence `AllW → Fin dims` ≃ `(ExtW → Fin dims) × (IntW → Fin dims)`!
  let splitEquiv : (∀ l : AllW, Fin (dims l.val)) ≃
      (∀ l : ExtW, Fin (dims l.val)) × (∀ l : IntW, Fin (dims l.val)) :=
    { toFun := fun w =>
        (fun l => w ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
         fun l => w ⟨l.val, hIntSub l.2⟩)
      invFun := fun p l =>
        if h : l.val ∈ IntW then p.2 ⟨l.val, h⟩
        else p.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      left_inv := fun w => by
        funext l; by_cases h : l.val ∈ IntW <;> simp [h]
      right_inv := fun p => by
        refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
        · have hnot : l.val ∉ IntW := (Finset.mem_sdiff.mp l.2).2
          simp [hnot]
        · simp [l.2] }
  have hFactor : ∀ (col : E → Bool) (c : Bool),
      (∀ e ∈ A, col e = c) → (∀ e ∉ A, col e = col₁ e) →
      mixedFullPoly R inc dims col =
        ∑ wE : (∀ l : ExtW, Fin (dims l.val)),
          (∏ e : (Finset.univ \ A : Finset E),
            MvPolynomial.X ⟨(col₁ e.val, e.val), fun l => wE ⟨l.val, hOutSubExt e.val (Finset.mem_sdiff.mp e.2).2 l.2⟩⟩) *
          subContrPoly R inc dims A O c (fun l => wE ⟨l.val, hOSubExt l.2⟩) := by
    intro col c hOnA hOffA
    unfold mixedFullPoly
    rw [Fintype.sum_equiv splitEquiv _ (fun p =>
      ∏ e : (Finset.univ : Finset E), (MvPolynomial.X ⟨(col e.val, e.val), fun l =>
        splitEquiv.symm p ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, by simp⟩⟩⟩ : MvPolynomial (EntryVar inc dims) R))
      (fun w => by simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun wE _ => ?_
    rw [subContrPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wI _ => ?_
    -- Split `∏ e : Finset.univ` into `Finset.univ \ A` and `A`!
    have hSplitProd : (∏ e : (Finset.univ : Finset E),
        (MvPolynomial.X ⟨(col e.val, e.val), fun l =>
          splitEquiv.symm (wE, wI) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, by simp⟩⟩⟩ : MvPolynomial (EntryVar inc dims) R)) =
        (∏ e ∈ (Finset.univ \ A : Finset E),
          MvPolynomial.X ⟨(col e, e), fun l =>
            splitEquiv.symm (wE, wI) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, by simp⟩⟩⟩) *
        (∏ e ∈ A,
          MvPolynomial.X ⟨(col e, e), fun l =>
            splitEquiv.symm (wE, wI) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, by simp⟩⟩⟩) := by
      rw [Finset.prod_coe_sort (s := (Finset.univ : Finset E))
        (f := fun e => (MvPolynomial.X ⟨(col e, e), fun l =>
          splitEquiv.symm (wE, wI) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, by simp⟩⟩⟩ : MvPolynomial (EntryVar inc dims) R))]
      have hU : (Finset.univ \ A) ∪ A = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ A)
      have hD : Disjoint (Finset.univ \ A) A := disjoint_sdiff_self_left
      exact (Finset.prod_congr hU.symm (fun _ _ => rfl)).trans (Finset.prod_union hD)
    rw [hSplitProd]
    congr 1
    · rw [← Finset.prod_coe_sort (Finset.univ \ A)]
      refine Finset.prod_congr rfl fun e _ => ?_
      have heNot : e.val ∉ A := (Finset.mem_sdiff.mp e.2).2
      congr 1
      refine Sigma.ext (by simp [hOffA e.val heNot]) (heq_of_eq (funext fun l => ?_))
      have hlNotInt : l.val ∉ IntW := (Finset.mem_sdiff.mp (hOutSubExt e.val heNot l.2)).2
      simp [splitEquiv, hlNotInt]
    · rw [← Finset.prod_coe_sort A]
      refine Finset.prod_congr rfl fun e _ => ?_
      congr 1
      refine Sigma.ext (by simp [hOnA e.val e.2]) (heq_of_eq (funext fun l => ?_))
      by_cases hlO : l.val ∈ O
      · have hlNotInt : l.val ∉ IntW := fun hI => (Finset.mem_sdiff.mp hI).2 hlO
        simp [splitEquiv, hlO, hlNotInt]
      · have hlInt : l.val ∈ IntW := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hlO⟩
        simp [splitEquiv, hlO, hlInt]
  rw [hFactor col₁ b hC1 (fun _ _ => rfl), hFactor col₂ (!b) hC2 (fun e he => (hOut e he).symm),
      ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun wE _ => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  cases b
  · exact Ideal.subset_span ⟨(A, O), hAO, fun l => wE ⟨l.val, hOSubExt l.2⟩, rfl⟩
  · have hNeg : subContrPoly R inc dims A O true (fun l => wE ⟨l.val, hOSubExt l.2⟩) -
        subContrPoly R inc dims A O false (fun l => wE ⟨l.val, hOSubExt l.2⟩) =
        -(subContrPoly R inc dims A O false (fun l => wE ⟨l.val, hOSubExt l.2⟩) -
          subContrPoly R inc dims A O true (fun l => wE ⟨l.val, hOSubExt l.2⟩)) := by ring
    simp only [Bool.not_true]
    rw [hNeg]
    exact (entryPremIdeal R inc dims Prem).neg_mem
      (Ideal.subset_span ⟨(A, O), hAO, fun l => wE ⟨l.val, hOSubExt l.2⟩, rfl⟩)

private lemma fullDelta_mem_ideal_of_monoSwitchReach (R : Type*) [CommRing R]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ)
    (Prem : Finset (Finset E × Finset L))
    (hReach : MonoSwitchReach inc Prem) :
    fullDelta R inc dims ∈ entryPremIdeal R inc dims Prem := by
  have hInd : ∀ {c₁ c₂ : E → Bool}, Relation.ReflTransGen (MonoSwitchStep inc Prem) c₁ c₂ →
      mixedFullPoly R inc dims c₁ - mixedFullPoly R inc dims c₂ ∈ entryPremIdeal R inc dims Prem := by
    intro c₁ c₂ hPath
    induction hPath with
    | refl => rw [sub_self]; exact (entryPremIdeal R inc dims Prem).zero_mem
    | @tail x y _ hxy ih =>
      have hSplit : mixedFullPoly R inc dims c₁ - mixedFullPoly R inc dims y =
          (mixedFullPoly R inc dims c₁ - mixedFullPoly R inc dims x) +
          (mixedFullPoly R inc dims x - mixedFullPoly R inc dims y) := by ring
      rw [hSplit]
      exact Ideal.add_mem _ ih (mixedFullPoly_step_mem_ideal R inc dims Prem hxy)
  unfold fullDelta
  rw [← mixedFullPoly_const R inc dims false, ← mixedFullPoly_const R inc dims true]
  exact hInd hReach

/-! ##### Headline Theorem D1a: Exact Integer Ideal Membership ↔ Monochrome Switch Reachability -/

/-- **HEADLINE THEOREM D1a (`int_smul_fullDelta_mem_iff_switch`, `16a-integral.md` Theorem 1):**
For ANY finite hypergraph `inc : E → Finset L`, ANY boundary-closed premise family `Prem`,
ANY positive wire dimensions `dims`, and ANY nonzero integer `c : ℤ`, `C c * fullDelta` belongs
to the ordinary integer premise ideal `entryPremIdeal ℤ inc dims Prem` if and only if monochrome
premise switches connect all-`false` to all-`true`! In particular, no direct prime-division
(`p • fullDelta ∈ I_ℤ`) certificate can ever produce a char-`p` vs char-`0` separation. -/
theorem int_smul_fullDelta_mem_iff_switch
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (dims : L → ℕ) (hPos : ∀ l : L, 0 < dims l)
    (Prem : Finset (Finset E × Finset L))
    (hPrem : ∀ ao ∈ Prem, boundaryLegs inc ao.1 ⊆ ao.2 ∧ ao.2 ⊆ ao.1.biUnion inc)
    {c : ℤ} (hc : c ≠ 0) :
    MvPolynomial.C c * fullDelta ℤ inc dims ∈ entryPremIdeal ℤ inc dims Prem ↔
      MonoSwitchReach inc Prem := by
  classical
  constructor
  · intro hMem
    -- Specialize all variables to a single wire assignment `z₀ l = ⟨0, hPos l⟩`!
    let z₀ : ∀ l : L, Fin (dims l) := fun l => ⟨0, hPos l⟩
    let specVar : EntryVar inc dims → MvPolynomial (Bool × E) ℤ := fun v =>
      if v.2 = (fun (l : inc v.1.2) => z₀ l.val) then MvPolynomial.X v.1 else 0
    let spec : MvPolynomial (EntryVar inc dims) ℤ →+* MvPolynomial (Bool × E) ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C specVar
    -- Evaluate `spec` on `subContrPoly ℤ inc dims A O b y`:
    have hSpecSub : ∀ (A : Finset E) (O : Finset L) (b : Bool) (y : ∀ l : O, Fin (dims l.val)),
        spec (subContrPoly ℤ inc dims A O b y) =
          if ∀ l : O, l.val ∈ A.biUnion inc → y l = z₀ l.val then
            ∏ e ∈ A, (MvPolynomial.X (b, e) : MvPolynomial (Bool × E) ℤ)
          else 0 := by
      intro A O b y
      unfold subContrPoly
      simp only [map_sum, map_prod]
      let w₀ : ∀ l : ((A.biUnion inc) \ O : Finset L), Fin (dims l.val) := fun l => z₀ l.val
      have hTerm : ∀ w : (∀ l : ((A.biUnion inc) \ O : Finset L), Fin (dims l.val)),
          (∏ e : A, spec (MvPolynomial.X ⟨(b, e.val), fun l =>
              if h : l.val ∈ O then y ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩⟩)) =
            if w = w₀ ∧ (∀ l : O, l.val ∈ A.biUnion inc → y l = z₀ l.val) then
              ∏ e ∈ A, (MvPolynomial.X (b, e) : MvPolynomial (Bool × E) ℤ)
            else 0 := by
        intro w
        by_cases hCond : w = w₀ ∧ (∀ l : O, l.val ∈ A.biUnion inc → y l = z₀ l.val)
        · rcases hCond with ⟨rfl, hy⟩
          rw [ite_eq_left_iff.mpr (fun hNot => absurd ⟨rfl, hy⟩ hNot)]
          rw [← Finset.prod_coe_sort A]
          refine Finset.prod_congr rfl fun e _ => ?_
          simp only [spec, MvPolynomial.eval₂Hom_X', specVar]
          rw [ite_eq_left_iff]; intro hNot
          exfalso; apply hNot
          funext l; by_cases hl : l.val ∈ O
          · simp [hl, hy ⟨l.val, hl⟩ (Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩)]
          · simp [hl, w₀]
        · simp only [hCond, ↓reduceIte]
          -- Some site `e ∈ A` has a leg disagreeing with `z₀`, so its factor is `0`!
          have hExistsZero : ∃ e : A, spec (MvPolynomial.X ⟨(b, e.val), fun l =>
              if h : l.val ∈ O then y ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩⟩) = 0 := by
            by_cases hw : w = w₀
            · have hNotY : ¬ (∀ l : O, l.val ∈ A.biUnion inc → y l = z₀ l.val) := fun hy => hCond ⟨hw, hy⟩
              push Not at hNotY
              rcases hNotY with ⟨l, hlIn, hne⟩
              rcases Finset.mem_biUnion.mp hlIn with ⟨e, heA, hle⟩
              refine ⟨⟨e, heA⟩, ?_⟩
              simp only [spec, MvPolynomial.eval₂Hom_X', specVar]
              rw [ite_eq_right_iff]; intro hFun
              have := congrFun hFun ⟨l.val, hle⟩
              simp [l.2] at this; exact absurd this hne
            · have hExL : ∃ l : ((A.biUnion inc) \ O : Finset L), w l ≠ z₀ l.val := by
                by_contra hAll; push Not at hAll; exact hw (funext hAll)
              rcases hExL with ⟨l, hne⟩
              rcases Finset.mem_sdiff.mp l.2 with ⟨hlIn, hlNotO⟩
              rcases Finset.mem_biUnion.mp hlIn with ⟨e, heA, hle⟩
              refine ⟨⟨e, heA⟩, ?_⟩
              simp only [spec, MvPolynomial.eval₂Hom_X', specVar]
              rw [ite_eq_right_iff]; intro hFun
              have := congrFun hFun ⟨l.val, hle⟩
              simp [hlNotO] at this; exact absurd this hne
          rcases hExistsZero with ⟨e₀, he₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ e₀) he₀
      simp only [hTerm]
      by_cases hy : ∀ l : O, l.val ∈ A.biUnion inc → y l = z₀ l.val
      · simp only [eq_true hy, and_true, ↓reduceIte]
        rw [Finset.sum_ite_eq' Finset.univ w₀]
        simp only [Finset.mem_univ, ↓reduceIte]
      · simp only [hy, and_false, ↓reduceIte, Finset.sum_const_zero]
    -- Define the monochrome-switch-component functional `keepSum Keep₁`!
    let Keep₁ : ((Bool × E) →₀ ℕ) → Prop := fun m =>
      (∀ e : E, m (false, e) + m (true, e) = 1) ∧
      Relation.ReflTransGen (MonoSwitchStep inc Prem) (fun _ => false)
        (fun e => decide (m (true, e) = 1))
    -- Show `keepSum Keep₁` vanishes on `monomial m 1 * spec g` for every generator `g`!
    have hGenZero : ∀ g ∈ entryPremGenSet ℤ inc dims Prem, ∀ m : (Bool × E) →₀ ℕ,
        keepSum Keep₁ (MvPolynomial.monomial m 1 * spec g) = 0 := by
      rintro g ⟨⟨A, O⟩, hAO, y, rfl⟩ m
      rw [map_sub, hSpecSub A O false y, hSpecSub A O true y]
      by_cases hy : ∀ l : O, l.val ∈ A.biUnion inc → y l = z₀ l.val
      · simp only [eq_true hy, ↓reduceIte]
        let m₀ : (Bool × E) →₀ ℕ := ∑ e ∈ A, Finsupp.single (false, e) 1
        let m₁ : (Bool × E) →₀ ℕ := ∑ e ∈ A, Finsupp.single (true, e) 1
        rw [prod_X_eq_monomial A (fun e => (false, e)), prod_X_eq_monomial A (fun e => (true, e)),
            mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
            keepSum_sub, keepSum_monomial, keepSum_monomial]
        have hmVal : ∀ (b : Bool) (b' : Bool) (e : E),
            (∑ x ∈ A, Finsupp.single (b, x) (1 : ℕ)) (b', e) = if b = b' ∧ e ∈ A then 1 else 0 := by
          intro b b' e
          rw [finsupp_sum_apply]
          by_cases hbb : b = b'
          · subst hbb
            by_cases he : e ∈ A
            · simp only [true_and, he, ↓reduceIte]
              rw [Finset.sum_eq_single e]
              · simp
              · intro x _ hne; simp [hne]
              · intro hNot; exact absurd he hNot
            · simp only [true_and, he, ↓reduceIte]
              exact Finset.sum_eq_zero fun x hx => by
                have hne : x ≠ e := fun h => he (h ▸ hx)
                simp [hne]
          · simp only [hbb, false_and, ↓reduceIte]
            exact Finset.sum_eq_zero fun x _ => by simp [hbb]
        have hIff : Keep₁ (m + m₀) ↔ Keep₁ (m + m₁) := by
          have hStepDir : ∀ (b : Bool),
              let ma := ∑ x ∈ A, Finsupp.single (b, x) (1 : ℕ)
              let mb := ∑ x ∈ A, Finsupp.single (!b, x) (1 : ℕ)
              Keep₁ (m + ma) → Keep₁ (m + mb) := by
            intro b ma mb ⟨hDeg, hReach⟩
            have hZeroOnA : ∀ e ∈ A, m (false, e) = 0 ∧ m (true, e) = 0 := by
              intro e he
              have hd := hDeg e
              simp only [Finsupp.add_apply, ma, hmVal, he, and_true] at hd
              cases b <;> simp at hd <;> omega
            have hDeg' : ∀ e : E, (m + mb) (false, e) + (m + mb) (true, e) = 1 := by
              intro e
              by_cases he : e ∈ A
              · rcases hZeroOnA e he with ⟨h0, h1⟩
                simp only [Finsupp.add_apply, mb, hmVal, he, and_true, h0, h1]
                cases b <;> simp
              · have hd := hDeg e
                simp only [Finsupp.add_apply, ma, mb, hmVal, he, and_false, ↓reduceIte] at hd ⊢
                exact hd
            refine ⟨hDeg', Relation.ReflTransGen.tail hReach ?_⟩
            refine ⟨(A, O), hAO, b, (hPrem _ hAO).1, (hPrem _ hAO).2, ?_, ?_, ?_⟩
            · intro e he
              rcases hZeroOnA e he with ⟨h0, h1⟩
              simp only [Finsupp.add_apply, ma, hmVal, he, and_true, h1]
              cases b <;> simp
            · intro e he
              rcases hZeroOnA e he with ⟨h0, h1⟩
              simp only [Finsupp.add_apply, mb, hmVal, he, and_true, h1]
              cases b <;> simp
            · intro e he
              simp only [Finsupp.add_apply, ma, mb, hmVal, he, and_false, ↓reduceIte]
          exact ⟨hStepDir false, hStepDir true⟩
        change (if Keep₁ (m + m₀) then (1 : ℤ) else 0) - (if Keep₁ (m + m₁) then 1 else 0) = 0
        by_cases hK : Keep₁ (m + m₀)
        · simp [hK, hIff.mp hK]
        · have hK' : ¬ Keep₁ (m + m₁) := fun h => hK (hIff.mpr h)
          simp [hK, hK']
      · simp only [hy, ↓reduceIte, sub_self, mul_zero, keepSum_zero]
    -- Apply `keepSum_eq_zero_of_mem_span` to `C c * fullDelta`!
    have hZero := keepSum_eq_zero_of_mem_span Keep₁ spec (entryPremGenSet ℤ inc dims Prem) hGenZero hMem
    -- Compute `keepSum Keep₁ (spec (C c * fullDelta))`!
    have hEval : keepSum Keep₁ (spec (MvPolynomial.C c * fullDelta ℤ inc dims)) =
        if MonoSwitchReach inc Prem then 0 else c := by
      rw [map_mul, MvPolynomial.eval₂Hom_C, fullDelta, map_sub,
          fullPoly, fullPoly, hSpecSub Finset.univ ∅ false _, hSpecSub Finset.univ ∅ true _]
      simp only [IsEmpty.forall_iff, ↓reduceIte]
      rw [keepSum_C_mul, prod_X_eq_monomial Finset.univ (fun e => (false, e)),
          prod_X_eq_monomial Finset.univ (fun e => (true, e)),
          keepSum_sub, keepSum_monomial, keepSum_monomial]
      have hFullVal : ∀ (b b' : Bool) (e : E),
          (∑ x : E, Finsupp.single (b, x) (1 : ℕ)) (b', e) = if b = b' then 1 else 0 := by
        intro b b' e
        rw [finsupp_sum_apply]
        by_cases hbb : b = b'
        · subst hbb; simp only [↓reduceIte]
          rw [Finset.sum_eq_single e]
          · simp
          · intro x _ hne; simp [hne]
          · intro hNot; exact absurd (Finset.mem_univ e) hNot
        · simp only [hbb, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ => by simp [hbb]
      have hK0 : Keep₁ (∑ x : E, Finsupp.single (false, x) 1) := by
        refine ⟨fun e => by simp [hFullVal], ?_⟩
        have hEq : (fun e : E => decide ((∑ x : E, Finsupp.single (false, x) (1 : ℕ)) (true, e) = 1)) =
            fun _ => false := by funext e; simp [hFullVal]
        rw [hEq]
      have hK1 : Keep₁ (∑ x : E, Finsupp.single (true, x) 1) ↔ MonoSwitchReach inc Prem := by
        have hEq : (fun e : E => decide ((∑ x : E, Finsupp.single (true, x) (1 : ℕ)) (true, e) = 1)) =
            fun _ => true := by funext e; simp [hFullVal]
        constructor
        · intro ⟨_, hR⟩; rwa [hEq] at hR
        · intro hR; refine ⟨fun e => by simp [hFullVal], ?_⟩; rwa [hEq]
      simp only [hK0, ↓reduceIte]
      by_cases hR : MonoSwitchReach inc Prem
      · simp [hR, hK1.mpr hR]
      · have hNot : ¬ Keep₁ (∑ x : E, Finsupp.single (true, x) 1) := fun h => hR (hK1.mp h)
        simp [hR, hNot]
    rw [hEval] at hZero
    by_contra hNot
    simp [hNot] at hZero
    exact hc hZero
  · intro hReach
    exact Ideal.mul_mem_left _ _ (fullDelta_mem_ideal_of_monoSwitchReach ℤ inc dims Prem hReach)

/-! ##### Headline Theorem D1b: Unbounded Radical-Exponent Obstruction `fullDelta ^ r ∉ I` -/

private lemma exists_boundary_of_connected {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} (hConn : HyperConnected inc Finset.univ)
    {A : Finset E} (hNE : A.Nonempty) (hProper : A ≠ Finset.univ) :
    (boundaryLegs inc A).Nonempty := by
  classical
  have hExOut : ∃ e₂ : E, e₂ ∉ A := by
    by_contra hAll; push Not at hAll
    exact hProper (Finset.eq_univ_iff_forall.mpr hAll)
  rcases hNE with ⟨e₁, he₁⟩
  rcases hExOut with ⟨e₂, he₂⟩
  have hWalk := hConn e₁ (Finset.mem_univ e₁) e₂ (Finset.mem_univ e₂)
  have hCross : ∀ {u v : E},
      Relation.ReflTransGen (fun x y => x ∈ (Finset.univ : Finset E) ∧ y ∈ (Finset.univ : Finset E) ∧
        ∃ l, l ∈ inc x ∧ l ∈ inc y) u v → u ∈ A → v ∉ A → (boundaryLegs inc A).Nonempty := by
    intro u v hW
    induction hW with
    | refl => intro hu hnu; exact absurd hu hnu
    | @tail x y _ hxy ih =>
      intro hu hny
      by_cases hxA : x ∈ A
      · rcases hxy with ⟨_, _, l, hlx, hly⟩
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨x, hxA, hlx⟩, ⟨y, hny, hly⟩⟩⟩
      · exact ih hu hxA
  exact hCross hWalk he₁ he₂

/-- **HEADLINE THEOREM D1b (`fullDelta_pow_not_mem`, `16a-integral.md` Theorem 2):**
Over ANY characteristic-0 field `K`, for ANY connected finite hypergraph `inc : E → Finset L`
(with nonempty sites and `(inc e).Nonempty`), ANY boundary-closed premise family `Prem` whose
premise scopes are connected, and ANY exponent `r ≥ 1`, if monochrome premise switches do NOT
connect all-`false` to all-`true`, then `(fullDelta K inc dims) ^ r` does NOT lie in
`entryPremIdeal K inc dims Prem` whenever every wire dimension satisfies `r ≤ dims l`! -/
theorem fullDelta_pow_not_mem (K : Type) [Field K] [CharZero K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    [Nonempty E] (inc : E → Finset L) (hIncNE : ∀ e : E, (inc e).Nonempty)
    (hConnFull : HyperConnected inc Finset.univ)
    (Prem : Finset (Finset E × Finset L))
    (hPrem : ∀ ao ∈ Prem, boundaryLegs inc ao.1 ⊆ ao.2 ∧ ao.2 ⊆ ao.1.biUnion inc)
    (hConnPrem : ∀ ao ∈ Prem, HyperConnected inc ao.1)
    (hNoSwitch : ¬ MonoSwitchReach inc Prem)
    (r : ℕ) (dims : L → ℕ) (hDims : ∀ l : L, r ≤ dims l) :
    (fullDelta K inc dims) ^ r ∉ entryPremIdeal K inc dims Prem := by
  classical
  intro hMem
  -- Specialize `(b, e, idx) ↦ X (t, b, e)` on constant-tag assignments `idx ≡ t` (`t : Fin r`), else `0`!
  let specVar : EntryVar inc dims → MvPolynomial (Fin r × Bool × E) K := fun v =>
    if h : ∃ t : Fin r, ∀ l : inc v.1.2, (v.2 l).val = t.val then
      MvPolynomial.X (h.choose, v.1.1, v.1.2)
    else 0
  let spec : MvPolynomial (EntryVar inc dims) K →+* MvPolynomial (Fin r × Bool × E) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C specVar
  -- Helper: unique tag extraction when `(inc e).Nonempty`!
  have hSpecVar_eq : ∀ (b : Bool) (e : E) (idx : ∀ l : inc e, Fin (dims l.val)) (t : Fin r),
      (∀ l : inc e, (idx l).val = t.val) →
      spec (MvPolynomial.X ⟨(b, e), idx⟩) = MvPolynomial.X (t, b, e) := by
    intro b e idx t ht
    simp only [spec, MvPolynomial.eval₂Hom_X', specVar]
    have hEx : ∃ t' : Fin r, ∀ l : inc e, (idx l).val = t'.val := ⟨t, ht⟩
    rw [dite_eq_left_of_eq_true (eq_true hEx)]
    congr 1
    rcases hIncNE e with ⟨l₀, hl₀⟩
    have hEqVal : hEx.choose.val = t.val := by
      have h1 := hEx.choose_spec ⟨l₀, hl₀⟩
      have h2 := ht ⟨l₀, hl₀⟩
      omega
    exact Prod.ext (Fin.ext hEqVal) rfl
  -- Helper: on any connected nonempty site set `S`, if every `e ∈ S` has a tag matching an assignment `f`,
  -- then all `e ∈ S` share a SINGLE tag `t : Fin r`!
  have hSameTag : ∀ (S : Finset E) (hConnS : HyperConnected inc S)
      (f : ∀ l : S.biUnion inc, Fin (dims l.val))
      (tag : ∀ e : S, Fin r)
      (htag : ∀ (e : S) (l : inc e.val), (f ⟨l.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩⟩).val = (tag e).val),
      ∀ e₁ e₂ : S, tag e₁ = tag e₂ := by
    intro S hConnS f tag htag e₁ e₂
    have hW := hConnS e₁.val e₁.2 e₂.val e₂.2
    have hInd : ∀ {u v : E} (hu : u ∈ S) (hv : v ∈ S),
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ ∃ l, l ∈ inc x ∧ l ∈ inc y) u v →
        tag ⟨u, hu⟩ = tag ⟨v, hv⟩ := by
      intro u v hu hv hP
      induction hP with
      | refl => rfl
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨hxS, hyS, l, hlx, hly⟩
        rw [ih hxS]
        have h1 := htag ⟨x, hxS⟩ ⟨l, hlx⟩
        have h2 := htag ⟨y, hyS⟩ ⟨l, hly⟩
        exact Fin.ext (by omega)
    exact hInd e₁.2 e₂.2 hW
  -- Compute `spec (fullPoly K inc dims b) = ∑ t : Fin r, ∏ e : E, X (t, b, e)`!
  have hSpecFull : ∀ b : Bool,
      spec (fullPoly K inc dims b) =
        ∑ t : Fin r, ∏ e : E, (MvPolynomial.X (t, b, e) : MvPolynomial (Fin r × Bool × E) K) := by
    intro b
    unfold fullPoly subContrPoly
    simp only [map_sum, map_prod]
    let wConst (t : Fin r) : ∀ l : ((Finset.univ.biUnion inc) \ ∅ : Finset L), Fin (dims l.val) :=
      fun l => ⟨t.val, lt_of_lt_of_le t.isLt (hDims l.val)⟩
    have hInj : Function.Injective wConst := by
      intro t₁ t₂ hEq
      have e₀ : E := Classical.arbitrary E
      rcases hIncNE e₀ with ⟨l₀, hl₀⟩
      have hlIn : l₀ ∈ (Finset.univ.biUnion inc) \ (∅ : Finset L) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_univ e₀, hl₀⟩, by simp⟩
      have hv := congrArg Fin.val (congrFun hEq ⟨l₀, hlIn⟩)
      dsimp only [wConst] at hv
      exact Fin.ext hv
    have hZeroOff : ∀ w : (∀ l : ((Finset.univ.biUnion inc) \ ∅ : Finset L), Fin (dims l.val)),
        w ∉ (Finset.univ.image wConst) →
        (∏ e : (Finset.univ : Finset E), spec (MvPolynomial.X ⟨(b, e.val), fun l =>
          if h : l.val ∈ (∅ : Finset L) then (Finset.notMem_empty _ h).elim
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩⟩)) = 0 := by
      intro w hwNot
      by_cases hAll : ∀ e : (Finset.univ : Finset E),
          ∃ t : Fin r, ∀ l : inc e.val,
            (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, by simp⟩⟩).val = t.val
      · exfalso
        let tag : ∀ e : (Finset.univ : Finset E), Fin r := fun e => (hAll e).choose
        let f : ∀ l : (Finset.univ : Finset E).biUnion inc, Fin (dims l.val) :=
          fun l => w ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, by simp⟩⟩
        have hSame := hSameTag Finset.univ hConnFull f tag (fun e l => (hAll e).choose_spec l)
        let e₀ : (Finset.univ : Finset E) := ⟨Classical.arbitrary E, Finset.mem_univ _⟩
        let t₀ : Fin r := tag e₀
        apply hwNot
        refine Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, ?_⟩
        funext l
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp l.2).1 with ⟨e, he, hle⟩
        have hVal := (hAll ⟨e, he⟩).choose_spec ⟨l.val, hle⟩
        have hTagEq : tag ⟨e, he⟩ = t₀ := hSame ⟨e, he⟩ e₀
        exact Fin.ext (by dsimp only [wConst]; rw [← hTagEq]; exact hVal.symm)
      · push Not at hAll
        rcases hAll with ⟨e₀, he₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
        simp only [spec, MvPolynomial.eval₂Hom_X', specVar]
        have hNotEx : ¬ ∃ t : Fin r, ∀ l : inc e₀.val,
            @Fin.val (dims l.val) (if h : l.val ∈ (∅ : Finset L) then (Finset.notMem_empty _ h).elim
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀.val, e₀.2, l.2⟩, h⟩⟩) = t.val := by
          rintro ⟨t, ht⟩
          rcases he₀ t with ⟨l, hl⟩
          exact hl (by simpa using ht l)
        exact dite_eq_right_of_eq_false (eq_false hNotEx)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image wConst))
      (fun w _ hwNot => hZeroOff w hwNot)]
    rw [Finset.sum_image hInj.injOn]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.prod_coe_sort (Finset.univ : Finset E)]
    refine Finset.prod_congr rfl fun e _ => ?_
    exact hSpecVar_eq b e.val _ t (fun l => by simp [wConst])
  -- Compute `spec` on every premise generator `(A, O) ∈ Prem`!
  have hSpecPrem : ∀ ao ∈ Prem, ∀ y : (∀ l : ao.2, Fin (dims l.val)),
      (spec (subContrPoly K inc dims ao.1 ao.2 false y - subContrPoly K inc dims ao.1 ao.2 true y) = 0) ∨
      (∃ t : Fin r,
        spec (subContrPoly K inc dims ao.1 ao.2 false y - subContrPoly K inc dims ao.1 ao.2 true y) =
          (∏ e ∈ ao.1, MvPolynomial.X (t, false, e)) - (∏ e ∈ ao.1, MvPolynomial.X (t, true, e))) := by
    rintro ⟨A, O⟩ hAO y
    by_cases hAEmp : A = ∅
    · subst hAEmp; left
      unfold subContrPoly; simp
    · have hANE : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAEmp
      have hAProper : A ≠ Finset.univ := by
        intro hUniv; apply hNoSwitch
        refine Relation.ReflTransGen.single ?_
        exact ⟨(A, O), hAO, false, (hPrem _ hAO).1, (hPrem _ hAO).2,
          fun _ _ => rfl, fun _ _ => rfl, fun e he => absurd (hUniv ▸ Finset.mem_univ e) he⟩
      rcases exists_boundary_of_connected hConnFull hANE hAProper with ⟨l₀, hl₀B⟩
      have hl₀O : l₀ ∈ O := (hPrem _ hAO).1 hl₀B
      have hl₀In : l₀ ∈ A.biUnion inc := (hPrem _ hAO).2 hl₀O
      by_cases hConstY : ∃ t : Fin r, ∀ l : O, (y l).val = t.val
      · right
        rcases hConstY with ⟨t₀, ht₀⟩
        refine ⟨t₀, ?_⟩
        rw [map_sub]
        have hEvalOne : ∀ b : Bool,
            spec (subContrPoly K inc dims A O b y) = ∏ e ∈ A, MvPolynomial.X (t₀, b, e) := by
          intro b
          unfold subContrPoly
          simp only [map_sum, map_prod]
          let w₀ : ∀ l : ((A.biUnion inc) \ O : Finset L), Fin (dims l.val) :=
            fun l => ⟨t₀.val, lt_of_lt_of_le t₀.isLt (hDims l.val)⟩
          rw [Finset.sum_eq_single w₀]
          · rw [← Finset.prod_coe_sort A]
            refine Finset.prod_congr rfl fun e _ => ?_
            exact hSpecVar_eq b e.val _ t₀ (fun l => by
              by_cases hl : l.val ∈ O
              · simp [hl, ht₀ ⟨l.val, hl⟩]
              · simp [hl, w₀])
          · intro w _ hne
            by_cases hAll : ∀ e : A, ∃ t : Fin r, ∀ l : inc e.val,
                @Fin.val (dims l.val) (if h : l.val ∈ O then y ⟨l.val, h⟩
                  else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) = t.val
            · exfalso
              let tag : ∀ e : A, Fin r := fun e => (hAll e).choose
              let f : ∀ l : A.biUnion inc, Fin (dims l.val) := fun l =>
                if h : l.val ∈ O then y ⟨l.val, h⟩
                else w ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
              have hSame := hSameTag A (hConnPrem (A, O) hAO) f tag (fun e l => (hAll e).choose_spec l)
              rcases Finset.mem_biUnion.mp hl₀In with ⟨e₀, he₀A, hl₀e₀⟩
              have hTag0 : tag ⟨e₀, he₀A⟩ = t₀ := by
                have h1 := (hAll ⟨e₀, he₀A⟩).choose_spec ⟨l₀, hl₀e₀⟩
                have h2 := ht₀ ⟨l₀, hl₀O⟩
                simp only [hl₀O, ↓reduceDIte] at h1
                change (y ⟨l₀, hl₀O⟩).val = (tag ⟨e₀, he₀A⟩).val at h1
                exact Fin.ext (by omega)
              apply hne; funext l
              rcases Finset.mem_sdiff.mp l.2 with ⟨hlIn, hlNotO⟩
              rcases Finset.mem_biUnion.mp hlIn with ⟨e, heA, hle⟩
              have h1 := (hAll ⟨e, heA⟩).choose_spec ⟨l.val, hle⟩
              simp only [hlNotO, ↓reduceDIte] at h1
              change (w l).val = (tag ⟨e, heA⟩).val at h1
              have hTagE : tag ⟨e, heA⟩ = t₀ := (hSame ⟨e, heA⟩ ⟨e₀, he₀A⟩).trans hTag0
              exact Fin.ext (by dsimp only [w₀]; rw [← hTagE]; exact h1)
            · push Not at hAll
              rcases hAll with ⟨e₀, he₀⟩
              refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
              simp only [spec, MvPolynomial.eval₂Hom_X', specVar]
              exact dite_eq_right_of_eq_false (eq_false (by
                rintro ⟨t, ht⟩; rcases he₀ t with ⟨l, hl⟩; exact hl (ht l)))
          · intro hNot; exact absurd (Finset.mem_univ w₀) hNot
        rw [hEvalOne false, hEvalOne true]
      · left
        rw [map_sub]
        have hZeroB : ∀ b : Bool, spec (subContrPoly K inc dims A O b y) = 0 := by
          intro b
          unfold subContrPoly
          simp only [map_sum, map_prod]
          refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hAll : ∀ e : A, ∃ t : Fin r, ∀ l : inc e.val,
              @Fin.val (dims l.val) (if h : l.val ∈ O then y ⟨l.val, h⟩
                else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) = t.val
          · exfalso
            let tag : ∀ e : A, Fin r := fun e => (hAll e).choose
            let f : ∀ l : A.biUnion inc, Fin (dims l.val) := fun l =>
              if h : l.val ∈ O then y ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
            have hSame := hSameTag A (hConnPrem (A, O) hAO) f tag (fun e l => (hAll e).choose_spec l)
            rcases hANE with ⟨e₁, he₁A⟩
            apply hConstY
            refine ⟨tag ⟨e₁, he₁A⟩, fun l => ?_⟩
            rcases Finset.mem_biUnion.mp ((hPrem _ hAO).2 l.2) with ⟨e, heA, hle⟩
            have h1 := (hAll ⟨e, heA⟩).choose_spec ⟨l.val, hle⟩
            simp only [l.2, ↓reduceDIte] at h1
            change (y l).val = (tag ⟨e, heA⟩).val at h1
            rw [h1, hSame ⟨e, heA⟩ ⟨e₁, he₁A⟩]
          · push Not at hAll
            rcases hAll with ⟨e₀, he₀⟩
            refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
            simp only [spec, MvPolynomial.eval₂Hom_X', specVar]
            exact dite_eq_right_of_eq_false (eq_false (by
              rintro ⟨t, ht⟩; rcases he₀ t with ⟨l, hl⟩; exact hl (ht l)))
        rw [hZeroB false, hZeroB true, sub_self]
  -- Define the tagged monochrome-switch-component functional `keepSum Keep₂`!
  let Keep₂ : ((Fin r × Bool × E) →₀ ℕ) → Prop := fun m =>
    (∀ (t : Fin r) (e : E), m (t, false, e) + m (t, true, e) = 1) ∧
    (∀ t : Fin r, Relation.ReflTransGen (MonoSwitchStep inc Prem) (fun _ => false)
      (fun e => decide (m (t, true, e) = 1)))
  -- Show `keepSum Keep₂` vanishes on `monomial m 1 * spec g` for every generator `g`!
  have hGenZero : ∀ g ∈ entryPremGenSet K inc dims Prem, ∀ m : (Fin r × Bool × E) →₀ ℕ,
      keepSum Keep₂ (MvPolynomial.monomial m 1 * spec g) = 0 := by
    rintro g ⟨⟨A, O⟩, hAO, y, rfl⟩ m
    rcases hSpecPrem (A, O) hAO y with h0 | ⟨t₀, hEq⟩
    · rw [h0, mul_zero, keepSum_zero]
    · rw [hEq]
      let m₀ : (Fin r × Bool × E) →₀ ℕ := ∑ e ∈ A, Finsupp.single (t₀, false, e) 1
      let m₁ : (Fin r × Bool × E) →₀ ℕ := ∑ e ∈ A, Finsupp.single (t₀, true, e) 1
      rw [prod_X_eq_monomial A (fun e => (t₀, false, e)), prod_X_eq_monomial A (fun e => (t₀, true, e)),
          mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
          keepSum_sub, keepSum_monomial, keepSum_monomial]
      have hmVal : ∀ (b : Bool) (t : Fin r) (b' : Bool) (e : E),
          (∑ x ∈ A, Finsupp.single (t₀, b, x) (1 : ℕ)) (t, b', e) =
            if t₀ = t ∧ b = b' ∧ e ∈ A then 1 else 0 := by
        intro b t b' e
        rw [finsupp_sum_apply]
        by_cases hEqTB : t₀ = t ∧ b = b'
        · rcases hEqTB with ⟨rfl, rfl⟩
          by_cases he : e ∈ A
          · simp only [true_and, he, ↓reduceIte]
            rw [Finset.sum_eq_single e]
            · simp
            · intro x _ hne; simp [hne]
            · intro hNot; exact absurd he hNot
          · simp only [true_and, he, ↓reduceIte]
            exact Finset.sum_eq_zero fun x hx => by
              have hne : x ≠ e := fun h => he (h ▸ hx)
              simp [hne]
        · have hFalse : ¬ (t₀ = t ∧ b = b' ∧ e ∈ A) := fun h => hEqTB ⟨h.1, h.2.1⟩
          simp only [hFalse, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ => by
            have hne : (t₀, b, x) ≠ (t, b', e) := fun h =>
              hEqTB ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
            simp [hne]
      have hIff : Keep₂ (m + m₀) ↔ Keep₂ (m + m₁) := by
        have hStepDir : ∀ (b : Bool),
            let ma := ∑ x ∈ A, Finsupp.single (t₀, b, x) (1 : ℕ)
            let mb := ∑ x ∈ A, Finsupp.single (t₀, !b, x) (1 : ℕ)
            Keep₂ (m + ma) → Keep₂ (m + mb) := by
          intro b ma mb ⟨hDeg, hReach⟩
          have hZeroOnA : ∀ e ∈ A, m (t₀, false, e) = 0 ∧ m (t₀, true, e) = 0 := by
            intro e he
            have hd := hDeg t₀ e
            simp only [Finsupp.add_apply, ma, hmVal, true_and, he, and_true] at hd
            cases b <;> simp at hd <;> omega
          refine ⟨fun t e => ?_, fun t => ?_⟩
          · by_cases ht : t₀ = t
            · subst ht
              by_cases he : e ∈ A
              · rcases hZeroOnA e he with ⟨h0, h1⟩
                simp only [Finsupp.add_apply, mb, hmVal, true_and, he, and_true, h0, h1]
                cases b <;> simp
              · have hd := hDeg t₀ e
                simp only [Finsupp.add_apply, ma, mb, hmVal, he, and_false, ↓reduceIte] at hd ⊢
                exact hd
            · have hd := hDeg t e
              simp only [Finsupp.add_apply, ma, mb, hmVal, ht, false_and, ↓reduceIte] at hd ⊢
              exact hd
          · by_cases ht : t₀ = t
            · subst ht
              refine Relation.ReflTransGen.tail (hReach t₀) ?_
              refine ⟨(A, O), hAO, b, (hPrem _ hAO).1, (hPrem _ hAO).2, ?_, ?_, ?_⟩
              · intro e he
                rcases hZeroOnA e he with ⟨h0, h1⟩
                simp only [Finsupp.add_apply, ma, hmVal, true_and, he, and_true, h1]
                cases b <;> simp
              · intro e he
                rcases hZeroOnA e he with ⟨h0, h1⟩
                simp only [Finsupp.add_apply, mb, hmVal, true_and, he, and_true, h1]
                cases b <;> simp
              · intro e he
                simp only [Finsupp.add_apply, ma, mb, hmVal, he, and_false, ↓reduceIte]
            · have hEqF : (fun e : E => decide ((m + mb) (t, true, e) = 1)) =
                  (fun e : E => decide ((m + ma) (t, true, e) = 1)) := by
                funext e; simp [Finsupp.add_apply, ma, mb, hmVal, ht]
              rw [hEqF]; exact hReach t
        exact ⟨hStepDir false, hStepDir true⟩
      change (if Keep₂ (m + m₀) then (1 : K) else 0) - (if Keep₂ (m + m₁) then 1 else 0) = 0
      by_cases hK : Keep₂ (m + m₀)
      · simp [hK, hIff.mp hK]
      · have hK' : ¬ Keep₂ (m + m₁) := fun h => hK (hIff.mpr h)
        simp [hK, hK']
  -- By `keepSum_eq_zero_of_mem_span`, `keepSum Keep₂ (spec (fullDelta ^ r)) = 0`!
  have hZero := keepSum_eq_zero_of_mem_span Keep₂ spec (entryPremGenSet K inc dims Prem) hGenZero hMem
  -- Now evaluate `keepSum Keep₂ (spec (fullDelta ^ r))` explicitly and prove it is positive in `CharZero K`!
  let mFull (t : Fin r) (b : Bool) : (Fin r × Bool × E) →₀ ℕ :=
    ∑ e : E, Finsupp.single (t, b, e) 1
  let sgn (b : Bool) : K := if b then (-1 : K) else 1
  have hSpecDelta : spec (fullDelta K inc dims) =
      ∑ p : Fin r × Bool, MvPolynomial.C (sgn p.2) * MvPolynomial.monomial (mFull p.1 p.2) 1 := by
    rw [fullDelta, map_sub, hSpecFull false, hSpecFull true, ← Finset.sum_sub_distrib,
        Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_bool, prod_X_eq_monomial Finset.univ (fun e => (t, false, e)),
        prod_X_eq_monomial Finset.univ (fun e => (t, true, e))]
    simp only [sgn, ↓reduceIte, Bool.false_eq_true, map_one, one_mul, map_neg, neg_mul]
    ring
  have hExpandPow : (spec (fullDelta K inc dims)) ^ r =
      ∑ g : Fin r → Fin r × Bool,
        MvPolynomial.C (∏ i : Fin r, sgn (g i).2) *
        MvPolynomial.monomial (∑ i : Fin r, mFull (g i).1 (g i).2) 1 := by
    rw [hSpecDelta]
    have hPowEq : (∑ p : Fin r × Bool, MvPolynomial.C (sgn p.2) * MvPolynomial.monomial (mFull p.1 p.2) 1) ^ r =
        ∑ g : Fin r → Fin r × Bool,
          ∏ i : Fin r, (MvPolynomial.C (sgn (g i).2) * MvPolynomial.monomial (mFull (g i).1 (g i).2) 1) := by
      calc (∑ p : Fin r × Bool, MvPolynomial.C (sgn p.2) * MvPolynomial.monomial (mFull p.1 p.2) 1) ^ r
          = ∏ _i : Fin r, ∑ p : Fin r × Bool, MvPolynomial.C (sgn p.2) * MvPolynomial.monomial (mFull p.1 p.2) 1 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ g ∈ Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (Fin r × Bool))),
              ∏ i : Fin r, (MvPolynomial.C (sgn (g i).2) * MvPolynomial.monomial (mFull (g i).1 (g i).2) 1) :=
            Finset.prod_univ_sum (t := fun _ : Fin r => (Finset.univ : Finset (Fin r × Bool)))
              (f := fun _ p => MvPolynomial.C (sgn p.2) * MvPolynomial.monomial (mFull p.1 p.2) 1)
        _ = ∑ g : Fin r → Fin r × Bool,
              ∏ i : Fin r, (MvPolynomial.C (sgn (g i).2) * MvPolynomial.monomial (mFull (g i).1 (g i).2) 1) :=
            Finset.sum_congr (by ext g; simp) (fun _ _ => rfl)
    have hProdMon : ∀ (s : Finset (Fin r)) (g : Fin r → Fin r × Bool),
        (∏ i ∈ s, (MvPolynomial.C (sgn (g i).2) * MvPolynomial.monomial (mFull (g i).1 (g i).2) 1 :
            MvPolynomial (Fin r × Bool × E) K)) =
          MvPolynomial.C (∏ i ∈ s, sgn (g i).2) *
          MvPolynomial.monomial (∑ i ∈ s, mFull (g i).1 (g i).2) 1 := by
      intro s g
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, map_one, one_mul]
        rw [← MvPolynomial.C_apply, map_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih]
        rw [show MvPolynomial.C (sgn (g a).2) * MvPolynomial.monomial (mFull (g a).1 (g a).2) 1 *
            (MvPolynomial.C (∏ i ∈ s, sgn (g i).2) * MvPolynomial.monomial (∑ i ∈ s, mFull (g i).1 (g i).2) 1) =
            (MvPolynomial.C (sgn (g a).2) * MvPolynomial.C (∏ i ∈ s, sgn (g i).2)) *
            (MvPolynomial.monomial (mFull (g a).1 (g a).2) 1 * MvPolynomial.monomial (∑ i ∈ s, mFull (g i).1 (g i).2) 1) by ring]
        rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hPowEq]
    refine Finset.sum_congr rfl fun g _ => hProdMon Finset.univ g
  rw [map_pow, hExpandPow, keepSum_sum] at hZero
  have hmFullVal : ∀ (t₁ t₂ : Fin r) (b₁ b₂ : Bool) (e : E),
      mFull t₁ b₁ (t₂, b₂, e) = if t₁ = t₂ ∧ b₁ = b₂ then 1 else 0 := by
    intro t₁ t₂ b₁ b₂ e
    dsimp only [mFull]
    rw [finsupp_sum_apply]
    by_cases hEq : t₁ = t₂ ∧ b₁ = b₂
    · rcases hEq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single e]
      · simp
      · intro x _ hne; simp [hne]
      · intro hNot; exact absurd (Finset.mem_univ e) hNot
    · simp only [hEq, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ => by
        have hne : (t₁, b₁, x) ≠ (t₂, b₂, e) := fun h =>
          hEq ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
        simp [hne]
  -- Characterize exactly which `g : Fin r → Fin r × Bool` satisfy `Keep₂ (∑ i, mFull (g i).1 (g i).2)`!
  have hKeepIff : ∀ g : Fin r → Fin r × Bool,
      Keep₂ (∑ i : Fin r, mFull (g i).1 (g i).2) ↔
        Function.Bijective (fun i => (g i).1) ∧ ∀ i : Fin r, (g i).2 = false := by
    intro g
    have hSumVal : ∀ (t : Fin r) (b : Bool) (e : E),
        (∑ i : Fin r, mFull (g i).1 (g i).2) (t, b, e) =
          (Finset.univ.filter (fun i : Fin r => (g i).1 = t ∧ (g i).2 = b)).card := by
      intro t b e
      rw [finsupp_sum_apply]
      simp only [hmFullVal, Finset.sum_boole, Nat.cast_id]
    have hSumDeg : ∀ (t : Fin r) (e : E),
        (∑ i : Fin r, mFull (g i).1 (g i).2) (t, false, e) +
        (∑ i : Fin r, mFull (g i).1 (g i).2) (t, true, e) =
          (Finset.univ.filter (fun i : Fin r => (g i).1 = t)).card := by
      intro t e
      rw [hSumVal t false e, hSumVal t true e, ← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases (g i).2 <;> simp
      · rw [Finset.disjoint_left]; intro i h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2.2
        have hb2 := (Finset.mem_filter.mp h2).2.2
        rw [hb1] at hb2; cases hb2
    constructor
    · rintro ⟨hDeg, hReach⟩
      have hFiber1 : ∀ t : Fin r, (Finset.univ.filter (fun i : Fin r => (g i).1 = t)).card = 1 := by
        intro t
        have e₀ : E := Classical.arbitrary E
        rw [← hSumDeg t e₀]; exact hDeg t e₀
      have hSurj : Function.Surjective (fun i => (g i).1) := by
        intro t
        have h1 := hFiber1 t
        have hNE : (Finset.univ.filter (fun i : Fin r => (g i).1 = t)).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases hNE with ⟨i, hi⟩
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      have hBij : Function.Bijective (fun i => (g i).1) :=
        (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hSurj, rfl⟩
      refine ⟨hBij, fun i => ?_⟩
      by_contra hNotF
      have hTrue : (g i).2 = true := by cases hgi : (g i).2 <;> simp_all
      -- At tag `t = (g i).1`, the unique preimage is `i` with `(g i).2 = true`, so coloring is all-`true`!
      have hAllTrue : (fun e : E => decide ((∑ j : Fin r, mFull (g j).1 (g j).2) ((g i).1, true, e) = 1)) =
          fun _ => true := by
        funext e
        rw [hSumVal (g i).1 true e]
        have hFilt : Finset.univ.filter (fun j : Fin r => (g j).1 = (g i).1 ∧ (g j).2 = true) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨hj1, _⟩; exact hBij.1 hj1
          · rintro rfl; exact ⟨rfl, hTrue⟩
        rw [hFilt]; simp
      have hR := hReach (g i).1
      rw [hAllTrue] at hR
      exact hNoSwitch hR
    · rintro ⟨hBij, hAllF⟩
      refine ⟨fun t e => ?_, fun t => ?_⟩
      · rw [hSumDeg t e]
        rcases hBij.2 t with ⟨i, hi⟩
        have hFilt : Finset.univ.filter (fun j : Fin r => (g j).1 = t) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj; exact hBij.1 (hj.trans hi.symm)
          · rintro rfl; exact hi
        rw [hFilt]; simp
      · have hAllFalse : (fun e : E => decide ((∑ j : Fin r, mFull (g j).1 (g j).2) (t, true, e) = 1)) =
            fun _ => false := by
          funext e
          rw [hSumVal t true e]
          have hFilt : Finset.univ.filter (fun j : Fin r => (g j).1 = t ∧ (g j).2 = true) = ∅ := by
            ext j; simp [hAllF j]
          rw [hFilt]; simp
        rw [hAllFalse]
  -- Every term in the sum is `1` if `g` is a bijection with all-`false`, else `0`!
  have hTermEval : ∀ g : Fin r → Fin r × Bool,
      keepSum Keep₂ (MvPolynomial.C (∏ i : Fin r, sgn (g i).2) *
        MvPolynomial.monomial (∑ i : Fin r, mFull (g i).1 (g i).2) 1) =
        if Function.Bijective (fun i => (g i).1) ∧ ∀ i : Fin r, (g i).2 = false then (1 : K) else 0 := by
    intro g
    rw [keepSum_C_mul, keepSum_monomial]
    by_cases hG : Function.Bijective (fun i => (g i).1) ∧ ∀ i : Fin r, (g i).2 = false
    · have hK : Keep₂ (∑ i : Fin r, mFull (g i).1 (g i).2) := (hKeepIff g).mpr hG
      rw [ite_eq_left_iff.mpr (fun h => absurd hK h), ite_eq_left_iff.mpr (fun h => absurd hG h), mul_one]
      exact Finset.prod_eq_one fun i _ => by rw [hG.2 i]; rfl
    · have hNotK : ¬ Keep₂ (∑ i : Fin r, mFull (g i).1 (g i).2) := fun h => hG ((hKeepIff g).mp h)
      simp only [hNotK, hG, ↓reduceIte, mul_zero]
  simp only [hTermEval, Finset.sum_boole] at hZero
  have hCardPos : 0 < (Finset.univ.filter (fun g : Fin r → Fin r × Bool =>
      Function.Bijective (fun i => (g i).1) ∧ ∀ i : Fin r, (g i).2 = false)).card := by
    refine Finset.card_pos.mpr ⟨fun i => (i, false), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.bijective_id, fun _ => rfl⟩
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hCardPos)) hZero

end PartDIntegralIdealObstruction


section PartDAffinePGroupLift

/-! #### D2. Constant-Weight Affine `p`-Group Fiber Theorem & Char-`p` → Char-`0` Lifting (`16a-affine-fibers.md`) -/

/-- A subset of an additive abelian group is affine if it is empty or a coset `a + H` of an
`AddSubgroup H`. -/
def IsAffineSubset {A : Type*} [AddCommGroup A] (S : Set A) : Prop :=
  S = ∅ ∨ ∃ (H : AddSubgroup A) (a : A), S = {x : A | x - a ∈ H}

/-- A constant-weight affine-support tensor world over a field `F` on hypergraph `inc : E → Finset L`
with finite additive-group wire domains `Dom : L → Type`. -/
structure AffineSupportWorld (F : Type) [Field F] {E L : Type}
    (inc : E → Finset L) (Dom : L → Type) [∀ l, AddCommGroup (Dom l)] where
  supp : ∀ e : E, Set (LegAssign Dom (inc e))
  hAff : ∀ e : E, IsAffineSubset (supp e)
  wt : E → Fˣ

/-- Induced hypergraph tensor `e ↦ (if x ∈ supp e then wt e else 0)` over `F`. -/
noncomputable def AffineSupportWorld.toTensor {F : Type} [Field F] {E L : Type}
    {inc : E → Finset L} {Dom : L → Type} [∀ l, AddCommGroup (Dom l)]
    (W : AffineSupportWorld F inc Dom) : ∀ e : E, HNTensorK F Dom (inc e) := by
  classical
  exact fun e x => if x ∈ W.supp e then (W.wt e : F) else 0

/-- Exact number of valid internal fills of scope `A` matching boundary assignment `y` on `O`. -/
noncomputable def AffineSupportWorld.fillCount {F : Type} [Field F] {E L : Type} [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, AddCommGroup (Dom l)] [∀ l, Fintype (Dom l)]
    (W : AffineSupportWorld F inc Dom) (A : Finset E) (O : Finset L) (y : LegAssign Dom O) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : LegAssign Dom ((A.biUnion inc) \ O) =>
    ∀ e : A, (fun l : inc e.val =>
      if h : l.val ∈ O then y ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ∈ W.supp e.val)).card

/-- Exact number of valid global fills of `W`. -/
noncomputable def AffineSupportWorld.fullFillCount {F : Type} [Field F] {E L : Type}
    [Fintype E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, AddCommGroup (Dom l)] [∀ l, Fintype (Dom l)]
    (W : AffineSupportWorld F inc Dom) : ℕ :=
  W.fillCount Finset.univ ∅ (fun l => (Finset.notMem_empty l.val l.2).elim)

private lemma affineWorld_evalSubTNK {F : Type} [Field F] {E L : Type} [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, AddCommGroup (Dom l)] [∀ l, Fintype (Dom l)]
    (W : AffineSupportWorld F inc Dom) (A : Finset E) (O : Finset L) (y : LegAssign Dom O) :
    evalSubTNK inc W.toTensor A O y =
      (W.fillCount A O y : F) * ∏ e : A, (W.wt e.val : F) := by
  classical
  unfold evalSubTNK AffineSupportWorld.toTensor AffineSupportWorld.fillCount
  have hTerm : ∀ w : LegAssign Dom ((A.biUnion inc) \ O),
      (∏ e : A, if (fun l : inc e.val =>
          if h : l.val ∈ O then y ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ∈ W.supp e.val
        then (W.wt e.val : F) else 0) =
      if (∀ e : A, (fun l : inc e.val =>
          if h : l.val ∈ O then y ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ∈ W.supp e.val)
      then ∏ e : A, (W.wt e.val : F) else 0 := by
    intro w
    by_cases hAll : ∀ e : A, (fun l : inc e.val =>
        if h : l.val ∈ O then y ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ∈ W.supp e.val
    · rw [ite_eq_left_iff.mpr fun h => absurd hAll h]
      exact Finset.prod_congr rfl fun e _ => ite_eq_left_iff.mpr fun h => absurd (hAll e) h
    · simp only [hAll, ↓reduceIte]
      push Not at hAll
      rcases hAll with ⟨e₀, he₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (ite_eq_right_iff.mpr fun h => absurd h he₀)
  simp only [hTerm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

private lemma affineWorld_evalFullTNK {F : Type} [Field F] {E L : Type}
    [Fintype E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, AddCommGroup (Dom l)] [∀ l, Fintype (Dom l)]
    (W : AffineSupportWorld F inc Dom) :
    evalFullTNK inc W.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) =
      (W.fullFillCount : F) * ∏ e : (Finset.univ : Finset E), (W.wt e.val : F) :=
  affineWorld_evalSubTNK W Finset.univ ∅ (fun l => (Finset.notMem_empty l.val l.2).elim)

/-! ##### Self-contained Lagrange & prime-power divisor helpers -/

private lemma addSubgroup_card_dvd_card {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (K : AddSubgroup A) [DecidablePred (· ∈ K)] :
    Fintype.card K ∣ Fintype.card A := by
  let coset (x : A) : Finset A := Finset.univ.filter (fun y : A => y - x ∈ K)
  let C : Finset (Finset A) := Finset.univ.image coset
  have hCardCoset : ∀ x : A, (coset x).card = Fintype.card K := by
    intro x
    have hBij : Finset.card (coset x) = Finset.card (Finset.univ : Finset K) := by
      refine Finset.card_bij (fun y hy => ⟨y - x, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun y₁ _ y₂ _ h => by
          have hSub : y₁ - x = y₂ - x := congrArg Subtype.val h
          exact sub_left_inj.mp hSub)
        (fun k _ => ⟨k.val + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [add_sub_cancel_right]; exact k.2⟩,
          Subtype.ext (by simp)⟩)
    exact hBij
  have hDisj : (C : Set (Finset A)).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    have h1 : y - x₁ ∈ K := (Finset.mem_filter.mp hy₁).2
    have h2 : y - x₂ ∈ K := (Finset.mem_filter.mp hy₂).2
    have hDiff : x₂ - x₁ ∈ K := by
      have : x₂ - x₁ = (y - x₁) - (y - x₂) := by abel
      rw [this]; exact K.sub_mem h1 h2
    ext z; simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      have : z - x₂ = (z - x₁) - (x₂ - x₁) := by abel
      rw [this]; exact K.sub_mem hz hDiff
    · intro hz
      have : z - x₁ = (z - x₂) + (x₂ - x₁) := by abel
      rw [this]; exact K.add_mem hz hDiff
  have hCover : C.biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
    exact ⟨coset x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [K.zero_mem]⟩⟩
  have hTot : Fintype.card A = C.card * Fintype.card K := by
    calc Fintype.card A = (Finset.univ : Finset A).card := rfl
      _ = (C.biUnion id).card := by rw [hCover]
      _ = ∑ S ∈ C, S.card := Finset.card_biUnion hDisj
      _ = ∑ _S ∈ C, Fintype.card K := Finset.sum_congr rfl fun S hS => by
            rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩; exact hCardCoset x
      _ = C.card * Fintype.card K := by simp
  exact ⟨C.card, by rw [hTot, mul_comm]⟩

private lemma dvd_prime_pow_eq {p : ℕ} (hp : p.Prime) :
    ∀ {n d : ℕ}, d ∣ p ^ n → ∃ k ≤ n, d = p ^ k
  | 0, d, hd => ⟨0, le_rfl, Nat.eq_one_of_dvd_one (by simpa using hd)⟩
  | n + 1, d, hd => by
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      have hd' : d' ∣ p ^ n := by
        rcases hd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpPos : 0 < p := hp.pos
        have hEq : p * (p ^ n) = p * (d' * q) := by
          calc p * p ^ n = p ^ (n + 1) := by ring
            _ = p * d' * q := hq
            _ = p * (d' * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left hpPos hEq
      rcases dvd_prime_pow_eq hp hd' with ⟨k, hk, rfl⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, by ring⟩
    · have hCop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
      have hCopPow : Nat.Coprime (p ^ (n + 1)) d := hCop.pow_left (n + 1)
      have hd1 : d ∣ 1 := by
        have hMul : d ∣ p ^ (n + 1) * 1 := by simpa using hd
        exact hCopPow.symm.dvd_of_dvd_mul_left hMul
      exact ⟨0, Nat.zero_le _, Nat.eq_one_of_dvd_one hd1⟩

/-- **HEADLINE THEOREM D2a (`affinePGroupFibers_commonPower`, `16a-affine-fibers.md` Lemma 1):**
When every wire domain `Dom l` is a finite abelian `p`-group (`Fintype.card (Dom l) = p ^ e_l`),
every scope contraction `(A, O)` of any constant-weight affine-support world `W` has a single
exponent `k : ℕ` such that every boundary fiber size `W.fillCount A O y` is either `0` or `p ^ k`! -/
theorem affinePGroupFibers_commonPower {F : Type} [Field F] {E L : Type} [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, AddCommGroup (Dom l)] [∀ l, Fintype (Dom l)]
    {p : ℕ} (hp : p.Prime) (hPG : ∀ l : L, ∃ e : ℕ, Fintype.card (Dom l) = p ^ e)
    (W : AffineSupportWorld F inc Dom) (A : Finset E) (O : Finset L) :
    ∃ k : ℕ, ∀ y : LegAssign Dom O, W.fillCount A O y = 0 ∨ W.fillCount A O y = p ^ k := by
  classical
  -- If any site `e ∈ A` has empty support, every `fillCount` is `0`!
  by_cases hAnyEmp : ∃ e : A, W.supp e.val = ∅
  · rcases hAnyEmp with ⟨e₀, he₀⟩
    refine ⟨0, fun y => Or.inl ?_⟩
    unfold AffineSupportWorld.fillCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hAll
    have := hAll e₀
    rw [he₀] at this; exact this
  · push Not at hAnyEmp
    -- Every `e ∈ A` has `W.supp e = {u | u - a_e ∈ H_e}`!
    have hCoset : ∀ e : A, ∃ (H : AddSubgroup (LegAssign Dom (inc e.val))) (a : LegAssign Dom (inc e.val)),
        W.supp e.val = {u | u - a ∈ H} := fun e =>
      (W.hAff e.val).resolve_left (Set.nonempty_iff_ne_empty.mp (hAnyEmp e))
    let He (e : A) : AddSubgroup (LegAssign Dom (inc e.val)) := (hCoset e).choose
    let ae (e : A) : LegAssign Dom (inc e.val) := (hCoset e).choose_spec.choose
    have hSuppEq : ∀ e : A, W.supp e.val = {u | u - ae e ∈ He e} :=
      fun e => (hCoset e).choose_spec.choose_spec
    -- Let `X := LegAssign Dom ((A.biUnion inc) \ O)` and `K_sub` be the intersection of comapped subgroups!
    let X := LegAssign Dom ((A.biUnion inc) \ O)
    let res0 (e : A) : X →+ LegAssign Dom (inc e.val) :=
      { toFun := fun w l =>
          if h : l.val ∈ O then 0
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩
        map_zero' := by
          funext l
          by_cases h : l.val ∈ O <;> simp only [h, ↓reduceDIte] <;> rfl
        map_add' := fun w₁ w₂ => by
          funext l
          change (if h : l.val ∈ O then (0 : Dom l.val) else (w₁ + w₂) ⟨l.val, _⟩) =
            (if h : l.val ∈ O then (0 : Dom l.val) else w₁ ⟨l.val, _⟩) +
            (if h : l.val ∈ O then (0 : Dom l.val) else w₂ ⟨l.val, _⟩)
          by_cases h : l.val ∈ O <;> simp only [h, ↓reduceDIte]
          · exact (add_zero (0 : Dom l.val)).symm
          · rfl }
    let K_sub : AddSubgroup X := ⨅ e : A, (He e).comap (res0 e)
    -- Compute `Fintype.card X = p ^ N`, then apply Lagrange + `dvd_prime_pow_eq` to `K_sub`!
    have hCardX : ∃ N : ℕ, Fintype.card X = p ^ N := by
      let expOf (l : L) : ℕ := (hPG l).choose
      have hExp : ∀ l : L, Fintype.card (Dom l) = p ^ expOf l := fun l => (hPG l).choose_spec
      refine ⟨∑ l : ((A.biUnion inc) \ O : Finset L), expOf l.val, ?_⟩
      change Fintype.card (∀ l : ((A.biUnion inc) \ O : Finset L), Dom l.val) = _
      rw [Fintype.card_pi]
      simp_rw [hExp]
      rw [Finset.prod_pow_eq_pow_sum]
    rcases hCardX with ⟨N, hCardXEq⟩
    have hDvd : Fintype.card K_sub ∣ p ^ N := by
      rw [← hCardXEq]; exact addSubgroup_card_dvd_card K_sub
    rcases dvd_prime_pow_eq hp hDvd with ⟨k, _, hCardK⟩
    refine ⟨k, fun y => ?_⟩
    let F_y : Finset X := Finset.univ.filter (fun w : X =>
      ∀ e : A, (fun l : inc e.val =>
        if h : l.val ∈ O then y ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ∈ W.supp e.val)
    change F_y.card = 0 ∨ F_y.card = p ^ k
    by_cases hNE : F_y.Nonempty
    · right
      rcases hNE with ⟨w₀, hw₀⟩
      have hw₀Mem : ∀ e : A, (fun l : inc e.val =>
          if h : l.val ∈ O then y ⟨l.val, h⟩
          else w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) - ae e ∈ He e := by
        intro e
        have h := (Finset.mem_filter.mp hw₀).2 e
        rw [hSuppEq e] at h; exact h
      have hDiffEq : ∀ (w : X) (e : A),
          (fun l : inc e.val =>
            if h : l.val ∈ O then y ⟨l.val, h⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) -
          (fun l : inc e.val =>
            if h : l.val ∈ O then y ⟨l.val, h⟩
            else w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
          res0 e (w - w₀) := by
        intro w e; funext l
        rw [Pi.sub_apply]
        dsimp only [res0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        by_cases h : l.val ∈ O <;> simp only [h, ↓reduceDIte]
        · exact sub_self _
        · rfl
      have hMemIff : ∀ w : X, w ∈ F_y ↔ w - w₀ ∈ K_sub := by
        intro w
        simp only [F_y, Finset.mem_filter, Finset.mem_univ, true_and, K_sub, AddSubgroup.mem_iInf,
          AddSubgroup.mem_comap]
        constructor
        · intro hW e
          have h1 := hW e; rw [hSuppEq e] at h1
          have hSub : res0 e (w - w₀) =
              ((fun l : inc e.val =>
                  if h : l.val ∈ O then y ⟨l.val, h⟩
                  else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) - ae e) -
              ((fun l : inc e.val =>
                  if h : l.val ∈ O then y ⟨l.val, h⟩
                  else w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) - ae e) := by
            rw [← hDiffEq w e]; abel
          rw [hSub]; exact (He e).sub_mem h1 (hw₀Mem e)
        · intro hK e
          rw [hSuppEq e]
          have hAdd : (fun l : inc e.val =>
              if h : l.val ∈ O then y ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) - ae e =
              res0 e (w - w₀) +
              ((fun l : inc e.val =>
                if h : l.val ∈ O then y ⟨l.val, h⟩
                else w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) - ae e) := by
            rw [← hDiffEq w e]; abel
          change _ - ae e ∈ He e
          rw [hAdd]; exact (He e).add_mem (hK e) (hw₀Mem e)
      rw [← hCardK]
      have hBij : F_y.card = (Finset.univ : Finset K_sub).card := by
        refine Finset.card_bij (fun w hw => ⟨w - w₀, (hMemIff w).mp hw⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun w₁ _ w₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
          (fun u _ => ⟨u.val + w₀, (hMemIff _).mpr (by rw [add_sub_cancel_right]; exact u.2), Subtype.ext (by simp)⟩)
      exact hBij
    · left; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNE)

/-! ##### Character extension helper on `AlgebraicClosure ℚ` (self-contained, mirroring `#137`) -/

private lemma addCharK_extend_one_local {K A : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup A] [Fintype A] [DecidableEq A]
    (H : AddSubgroup A) (χ : AddCharK K H) (a : A) :
    ∃ χ' : AddCharK K (H ⊔ AddSubgroup.zmultiples a : AddSubgroup A),
      ∀ h : H, χ' ⟨h.val, AddSubgroup.mem_sup_left h.2⟩ = χ h := by
  classical
  have hExD : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • a ∈ H := by
    refine ⟨Fintype.card A, Fintype.card_pos_iff.mpr ⟨0⟩, ?_⟩
    have h0 : (Fintype.card A) • a = 0 := (addOrderOf_dvd_card (x := a)).elim fun k hk => by
      rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    rw [natCast_zsmul, h0]; exact H.zero_mem
  let d := Nat.find hExD
  have hdPos : 0 < d := (Nat.find_spec hExD).1
  have hdMem : (d : ℤ) • a ∈ H := (Nat.find_spec hExD).2
  let c : K := χ ⟨(d : ℤ) • a, hdMem⟩
  have hcNe : c ≠ 0 := χ.ne_zero _
  let p : Polynomial K := Polynomial.X ^ d - Polynomial.C c
  have hpDeg : p.degree ≠ 0 := by
    have h1 : (Polynomial.X ^ d : Polynomial K).natDegree = d := Polynomial.natDegree_X_pow d
    have h2 : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
    have hNat : p.natDegree = d := by
      dsimp only [p]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact h1
      · rw [h1, h2]; exact hdPos
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  rcases IsAlgClosed.exists_root p hpDeg with ⟨ζ, hζRoot⟩
  have hζPow : ζ ^ d = c := by
    have hEv : Polynomial.eval ζ p = 0 := hζRoot
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hEv
    exact sub_eq_zero.mp hEv
  have hζNe : ζ ≠ 0 := fun h0 => hcNe (by rw [← hζPow, h0, zero_pow (by omega)])
  have hRep : ∀ x : (H ⊔ AddSubgroup.zmultiples a : AddSubgroup A),
      ∃ (h : H) (k : ℤ), x.val = h.val + k • a := by
    intro ⟨x, hx⟩
    rcases AddSubgroup.mem_sup.mp hx with ⟨h, hh, y, hy, hEq⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hy with ⟨k, rfl⟩
    exact ⟨⟨h, hh⟩, k, hEq.symm⟩
  have hWellDef : ∀ {h₁ h₂ : H} {k₁ k₂ : ℤ}, h₁.val + k₁ • a = h₂.val + k₂ • a →
      χ h₁ * ζ ^ k₁ = χ h₂ * ζ ^ k₂ := by
    intro h₁ h₂ k₁ k₂ hEq
    have hDiff : (k₁ - k₂) • a = h₂.val - h₁.val := by
      calc (k₁ - k₂) • a = (h₁.val + k₁ • a) - h₁.val - k₂ • a := by rw [sub_zsmul]; abel
        _ = (h₂.val + k₂ • a) - h₁.val - k₂ • a := by rw [hEq]
        _ = h₂.val - h₁.val := by abel
    have hDiffH : (k₁ - k₂) • a ∈ H := hDiff ▸ H.sub_mem h₂.2 h₁.2
    let r : ℤ := (k₁ - k₂) % (d : ℤ)
    let q : ℤ := (k₁ - k₂) / (d : ℤ)
    have hDivMod : k₁ - k₂ = (d : ℤ) * q + r := (Int.mul_ediv_add_emod (k₁ - k₂) (d : ℤ)).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrLt : r < (d : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hrMem : r • a ∈ H := by
      have hSub : r • a = (k₁ - k₂) • a - q • ((d : ℤ) • a) := by
        rw [hDivMod, add_zsmul, mul_comm (d : ℤ) q, mul_zsmul]; abel
      rw [hSub]; exact H.sub_mem hDiffH (H.zsmul_mem hdMem q)
    have hrZero : r = 0 := by
      by_contra hne
      have hrPos : 0 < r.toNat := by omega
      have hrLtN : r.toNat < d := by omega
      have hrNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      exact Nat.find_min hExD hrLtN ⟨hrPos, hrNat.symm ▸ hrMem⟩
    have hDq : k₁ - k₂ = q * (d : ℤ) := by rw [hDivMod, hrZero, add_zero, mul_comm]
    have hH21 : h₂ - h₁ = q • ⟨(d : ℤ) • a, hdMem⟩ := Subtype.ext (by
      change h₂.val - h₁.val = q • ((d : ℤ) • a)
      rw [← hDiff, hDq, mul_zsmul])
    have hχDiff : χ h₂ * (χ h₁)⁻¹ = c ^ q := by
      rw [← χ.map_sub, hH21, χ.map_zsmul]
    have hζDiff : ζ ^ (k₁ - k₂) = c ^ q := by
      rw [hDq, mul_comm, zpow_mul, zpow_natCast, hζPow]
    have hEq1 : χ h₂ * (χ h₁)⁻¹ = ζ ^ k₁ * (ζ ^ k₂)⁻¹ := by
      rw [hχDiff, ← hζDiff, zpow_sub₀ hζNe, div_eq_mul_inv]
    have h1Ne := χ.ne_zero h₁
    have h2Ne : ζ ^ k₂ ≠ 0 := zpow_ne_zero _ hζNe
    calc χ h₁ * ζ ^ k₁ = χ h₁ * (ζ ^ k₁ * (ζ ^ k₂)⁻¹) * ζ ^ k₂ := by field_simp [h2Ne]
      _ = χ h₁ * (χ h₂ * (χ h₁)⁻¹) * ζ ^ k₂ := by rw [← hEq1]
      _ = χ h₂ * ζ ^ k₂ := by field_simp [h1Ne]
  let χ' : AddCharK K (H ⊔ AddSubgroup.zmultiples a : AddSubgroup A) :=
    { toFun := fun x => χ (hRep x).choose * ζ ^ (hRep x).choose_spec.choose
      map_zero' := by
        have h0 : (hRep 0).choose.val + (hRep 0).choose_spec.choose • a = (0 : H).val + (0 : ℤ) • a := by
          simpa using (hRep 0).choose_spec.choose_spec.symm
        rw [hWellDef h0, χ.map_zero, zpow_zero, mul_one]
      map_add' := fun x y => by
        let hx := (hRep x).choose; let kx := (hRep x).choose_spec.choose
        let hy := (hRep y).choose; let ky := (hRep y).choose_spec.choose
        let hxy := (hRep (x + y)).choose; let kxy := (hRep (x + y)).choose_spec.choose
        have hEq : hxy.val + kxy • a = (hx + hy).val + (kx + ky) • a := by
          rw [← (hRep (x + y)).choose_spec.choose_spec]
          change x.val + y.val = (hx.val + hy.val) + (kx + ky) • a
          rw [(hRep x).choose_spec.choose_spec, (hRep y).choose_spec.choose_spec, add_zsmul]; abel
        change χ hxy * ζ ^ kxy = (χ hx * ζ ^ kx) * (χ hy * ζ ^ ky)
        rw [hWellDef hEq, χ.map_add, zpow_add₀ hζNe]; ring }
  refine ⟨χ', fun h => ?_⟩
  have hEq : (hRep ⟨h.val, AddSubgroup.mem_sup_left h.2⟩).choose.val +
      (hRep ⟨h.val, AddSubgroup.mem_sup_left h.2⟩).choose_spec.choose • a = h.val + (0 : ℤ) • a := by
    simpa using (hRep ⟨h.val, AddSubgroup.mem_sup_left h.2⟩).choose_spec.choose_spec.symm
  exact (hWellDef hEq).trans (by rw [zpow_zero, mul_one])

private lemma addCharK_extend_full_local {K A : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup A] [Fintype A] [DecidableEq A]
    (H : AddSubgroup A) (χ : AddCharK K H) :
    ∃ χ' : AddCharK K A, ∀ h : H, χ' h.val = χ h := by
  classical
  suffices hInd : ∀ (n : ℕ) (H' : AddSubgroup A),
      Fintype.card A - Fintype.card H' ≤ n →
      ∀ (χ₀ : AddCharK K H'), ∃ χ' : AddCharK K A, ∀ h : H', χ' h.val = χ₀ h by
    exact hInd (Fintype.card A - Fintype.card H) H le_rfl χ
  intro n
  induction n with
  | zero =>
    intro H' hn χ₀
    have hCard : Fintype.card H' = Fintype.card A :=
      le_antisymm (Fintype.card_subtype_le _) (by omega)
    have hAll : ∀ a : A, a ∈ H' := by
      intro a
      have hFin : (Finset.univ.filter (fun x : A => x ∈ H')) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Fintype.card_subtype] using hCard)
      have := Finset.mem_univ a; rw [← hFin, Finset.mem_filter] at this; exact this.2
    exact ⟨⟨fun a => χ₀ ⟨a, hAll a⟩, χ₀.map_zero, fun x y => χ₀.map_add ⟨x, hAll x⟩ ⟨y, hAll y⟩⟩,
           fun _ => rfl⟩
  | succ n ih =>
    intro H' hn χ₀
    by_cases hAll : ∀ a : A, a ∈ H'
    · exact ⟨⟨fun a => χ₀ ⟨a, hAll a⟩, χ₀.map_zero, fun x y => χ₀.map_add ⟨x, hAll x⟩ ⟨y, hAll y⟩⟩,
             fun _ => rfl⟩
    · push Not at hAll
      rcases hAll with ⟨a, haNot⟩
      rcases addCharK_extend_one_local H' χ₀ a with ⟨χ₁, hχ₁⟩
      let H₁ : AddSubgroup A := H' ⊔ AddSubgroup.zmultiples a
      have hLt : Fintype.card H' < Fintype.card H₁ := by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, AddSubgroup.mem_sup_left (Finset.mem_filter.mp hx).2⟩, ?_⟩
        intro hEq
        have ha1 : a ∈ Finset.univ.filter (fun x => x ∈ H₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a)⟩
        rw [← hEq, Finset.mem_filter] at ha1
        exact haNot ha1.2
      rcases ih H₁ (by omega) χ₁ with ⟨χ', hχ'⟩
      exact ⟨χ', fun h => (hχ' ⟨h.val, AddSubgroup.mem_sup_left h.2⟩).trans (hχ₁ h)⟩

private lemma exists_addCharK_ne_one_local {K A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup A] [Fintype A] [DecidableEq A] {a₀ : A} (ha₀ : a₀ ≠ 0) :
    ∃ χ : AddCharK K A, χ a₀ ≠ 1 := by
  classical
  let m := addOrderOf a₀
  have hmPos : 0 < m := IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_of_finite a₀)
  have hmGe2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have h0 := addOrderOf_nsmul_eq_zero (x := a₀)
    rw [show addOrderOf a₀ = 1 from hm1, one_nsmul] at h0
    exact ha₀ h0
  let f : Polynomial K := ∑ j ∈ Finset.range m, Polynomial.X ^ j
  have hfNatDeg : f.natDegree = m - 1 := by
    have hSplit : f = (∑ j ∈ Finset.range (m - 1), Polynomial.X ^ j) + Polynomial.X ^ (m - 1) := by
      dsimp only [f]; conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact Finset.sum_range_succ _ _
    rw [hSplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (m - 1)
    · rw [Polynomial.natDegree_X_pow]
      apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
      rw [Finset.fold_max_lt]
      exact ⟨by omega, fun j hj => by
        dsimp only [Function.comp_apply]
        rw [Polynomial.natDegree_X_pow]
        exact Finset.mem_range.mp hj⟩
  have hfDegNe : f.degree ≠ 0 := by
    intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  rcases IsAlgClosed.exists_root f hfDegNe with ⟨ζ, hζRoot⟩
  have hζEval : (∑ j ∈ Finset.range m, ζ ^ j) = 0 := by
    have hEv : (Polynomial.evalRingHom ζ) f = 0 := hζRoot
    dsimp only [f] at hEv
    rw [map_sum] at hEv
    simpa [Polynomial.coe_evalRingHom] using hEv
  have hζNe1 : ζ ≠ 1 := by
    intro h1; rw [h1] at hζEval
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hζEval
    exact Nat.cast_ne_zero.mpr (by omega : m ≠ 0) hζEval
  have hζPow : ζ ^ m = 1 := by
    have hTele : (ζ - 1) * (∑ j ∈ Finset.range m, ζ ^ j) = ζ ^ m - 1 := by
      induction m with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [hζEval, mul_zero] at hTele
    exact sub_eq_zero.mp hTele.symm
  have hζNe0 : ζ ≠ 0 := fun h0 => one_ne_zero (by rw [← hζPow, h0, zero_pow (by omega)])
  have hWellDef : ∀ k₁ k₂ : ℤ, k₁ • a₀ = k₂ • a₀ → ζ ^ k₁ = ζ ^ k₂ := by
    intro k₁ k₂ hEq
    have h0 : (k₁ - k₂) • a₀ = 0 := by rw [sub_zsmul, hEq, add_neg_cancel]
    have hdvd : (m : ℤ) ∣ (k₁ - k₂) := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0
    rcases hdvd with ⟨q, hq⟩
    have hSub1 : ζ ^ (k₁ - k₂) = 1 := by rw [hq, zpow_mul, zpow_natCast, hζPow, one_zpow]
    rw [zpow_sub₀ hζNe0, div_eq_one_iff_eq (zpow_ne_zero _ hζNe0)] at hSub1
    exact hSub1
  let χ₀ : AddCharK K (AddSubgroup.zmultiples a₀) :=
    { toFun := fun x => ζ ^ (AddSubgroup.mem_zmultiples_iff.mp x.2).choose
      map_zero' := by
        have h0 : (AddSubgroup.mem_zmultiples_iff.mp (0 : AddSubgroup.zmultiples a₀).2).choose • a₀ = (0 : ℤ) • a₀ := by
          simpa using (AddSubgroup.mem_zmultiples_iff.mp (0 : AddSubgroup.zmultiples a₀).2).choose_spec
        rw [hWellDef _ _ h0, zpow_zero]
      map_add' := fun x y => by
        let kx := (AddSubgroup.mem_zmultiples_iff.mp x.2).choose
        let ky := (AddSubgroup.mem_zmultiples_iff.mp y.2).choose
        let kxy := (AddSubgroup.mem_zmultiples_iff.mp (x + y).2).choose
        have hEq : kxy • a₀ = (kx + ky) • a₀ := by
          rw [add_zsmul, (AddSubgroup.mem_zmultiples_iff.mp x.2).choose_spec,
              (AddSubgroup.mem_zmultiples_iff.mp y.2).choose_spec]
          exact (AddSubgroup.mem_zmultiples_iff.mp (x + y).2).choose_spec
        change ζ ^ kxy = ζ ^ kx * ζ ^ ky
        rw [hWellDef _ _ hEq, zpow_add₀ hζNe0] }
  rcases addCharK_extend_full_local (AddSubgroup.zmultiples a₀) χ₀ with ⟨χ, hχ⟩
  refine ⟨χ, ?_⟩
  rw [hχ ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩]
  have h1 : (AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_zmultiples a₀)).choose • a₀ = (1 : ℤ) • a₀ := by
    simpa using (AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_zmultiples a₀)).choose_spec
  dsimp only [χ₀, DFunLike.coe]
  rw [hWellDef _ _ h1, zpow_one]
  exact hζNe1

/-! ##### Headline Theorem D2b: Constant-Weight Affine `p`-Group Char-`p` → Char-`0` Lifting -/

/-- Decomposition of `W.fullFillCount` across any boundary-closed premise `(A, O)`. -/
private lemma affineWorld_fullFillCount_sum_fibers {F : Type} [Field F]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, AddCommGroup (Dom l)] [∀ l, Fintype (Dom l)]
    (W : AffineSupportWorld F inc Dom) {A : Finset E} {O : Finset L}
    (hBdry : boundaryLegs inc A ⊆ O) (hSub : O ⊆ A.biUnion inc) :
    ∃ (Ext : Finset (LegAssign Dom (((Finset.univ : Finset E).biUnion inc \ ∅) \ (A.biUnion inc \ O))))
      (bdryOf : LegAssign Dom (((Finset.univ : Finset E).biUnion inc \ ∅) \ (A.biUnion inc \ O)) → LegAssign Dom O),
      W.fullFillCount = ∑ wE ∈ Ext, W.fillCount A O (bdryOf wE) := by
  classical
  let AllW : Finset L := (Finset.univ : Finset E).biUnion inc \ ∅
  let IntW : Finset L := A.biUnion inc \ O
  let ExtW : Finset L := AllW \ IntW
  have hIntSub : IntW ⊆ AllW := by
    intro l hl
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, _, hle⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, by simp⟩
  have hOSubExt : O ⊆ ExtW := by
    intro l hl
    rcases Finset.mem_biUnion.mp (hSub hl) with ⟨e, _, hle⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, by simp⟩,
       fun hI => (Finset.mem_sdiff.mp hI).2 hl⟩
  have hOutSubExt : ∀ e : E, e ∉ A → inc e ⊆ ExtW := by
    intro e he l hle
    refine Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, by simp⟩,
       fun hI => ?_⟩
    rcases Finset.mem_sdiff.mp hI with ⟨hInA, hNotO⟩
    exact hNotO (hBdry (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_biUnion.mp hInA, ⟨e, he, hle⟩⟩))
  let splitEquiv : LegAssign Dom AllW ≃ LegAssign Dom ExtW × LegAssign Dom IntW :=
    { toFun := fun w =>
        (fun l => w ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
         fun l => w ⟨l.val, hIntSub l.2⟩)
      invFun := fun p l =>
        if h : l.val ∈ IntW then p.2 ⟨l.val, h⟩
        else p.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      left_inv := fun w => by funext l; by_cases h : l.val ∈ IntW <;> simp [h]
      right_inv := fun p => by
        refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
        · have hnot : l.val ∉ IntW := (Finset.mem_sdiff.mp l.2).2; simp [hnot]
        · simp [l.2] }
  let Ext : Finset (LegAssign Dom ExtW) := Finset.univ.filter (fun wE =>
    ∀ (e : E) (he : e ∉ A), (fun l : inc e => wE ⟨l.val, hOutSubExt e he l.2⟩) ∈ W.supp e)
  let bdryOf : LegAssign Dom ExtW → LegAssign Dom O := fun wE l => wE ⟨l.val, hOSubExt l.2⟩
  refine ⟨Ext, bdryOf, ?_⟩
  unfold AffineSupportWorld.fullFillCount AffineSupportWorld.fillCount
  have hCard : (Finset.univ.filter (fun w : LegAssign Dom AllW =>
      ∀ e : (Finset.univ : Finset E), (fun l : inc e.val =>
        if h : l.val ∈ (∅ : Finset L) then (Finset.notMem_empty _ h).elim
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ∈ W.supp e.val)).card =
      ∑ wE ∈ Ext, (Finset.univ.filter (fun wI : LegAssign Dom IntW =>
        ∀ e : A, (fun l : inc e.val =>
          if h : l.val ∈ O then bdryOf wE ⟨l.val, h⟩
          else wI ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ∈ W.supp e.val)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun w _ => ⟨(splitEquiv w).1, (splitEquiv w).2⟩) ?_ ?_ ?_
    · intro w hw
      have hAll := (Finset.mem_filter.mp hw).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩⟩
      · simpa [splitEquiv] using hAll ⟨e, Finset.mem_univ e⟩
      · have hE := hAll ⟨e.val, Finset.mem_univ e.val⟩
        convert hE using 1
        funext l; by_cases h : l.val ∈ O <;> simp [bdryOf, splitEquiv, h]
    · intro w₁ _ w₂ _ hEq
      apply splitEquiv.injective
      exact Prod.ext (congrArg Sigma.fst hEq) (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)
    · rintro ⟨wE, wI⟩ hMem
      rcases Finset.mem_sigma.mp hMem with ⟨hwE, hwI⟩
      have hOff := (Finset.mem_filter.mp hwE).2
      have hOn := (Finset.mem_filter.mp hwI).2
      refine ⟨splitEquiv.symm (wE, wI), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩, ?_⟩
      · by_cases heA : e.val ∈ A
        · have hE := hOn ⟨e.val, heA⟩
          convert hE using 1
          funext l; by_cases hlO : l.val ∈ O
          · have hlNotInt : l.val ∉ IntW := fun hI => (Finset.mem_sdiff.mp hI).2 hlO
            simp [splitEquiv, bdryOf, hlO, hlNotInt]
          · have hlInt : l.val ∈ IntW := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, heA, l.2⟩, hlO⟩
            simp [splitEquiv, hlO, hlInt]
        · have hE := hOff e.val heA
          convert hE using 1
          funext l
          have hlNotInt : l.val ∉ IntW := (Finset.mem_sdiff.mp (hOutSubExt e.val heA l.2)).2
          simp [splitEquiv, hlNotInt]
      · simp
  exact hCard

/-- **HEADLINE THEOREM D2b (`affinePGroup_charP_lifts_to_charZero`, `16a-affine-fibers.md` Theorem 1):**
Every constant-weight affine `p`-group separating twin `(W₀, W₁)` over a finite field `F` of
characteristic `p` lifts to a separating twin over `AlgebraicClosure ℚ` (characteristic `0`)
with the EXACT same wire domains `Dom` and the EXACT same local supports `W₀.supp, W₁.supp`!
Hence no constant-weight affine `p`-group construction can witness a char-`p` vs char-`0` gap. -/
theorem affinePGroup_charP_lifts_to_charZero
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : p.Prime) [CharP F p]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L)
    (Dom : L → Type) [∀ l, AddCommGroup (Dom l)] [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (hPG : ∀ l : L, ∃ e : ℕ, Fintype.card (Dom l) = p ^ e)
    (Prem : Finset (Finset E × Finset L))
    (hPrem : ∀ ao ∈ Prem, boundaryLegs inc ao.1 ⊆ ao.2 ∧ ao.2 ⊆ ao.1.biUnion inc)
    (W₀ W₁ : AffineSupportWorld F inc Dom)
    (hAgree : ∀ ao ∈ Prem, evalSubTNK inc W₀.toTensor ao.1 ao.2 = evalSubTNK inc W₁.toTensor ao.1 ao.2)
    (hSep : evalFullTNK inc W₀.toTensor ∅ ≠ evalFullTNK inc W₁.toTensor ∅) :
    ¬ HyperTNEntailsK (AlgebraicClosure ℚ) inc Prem := by
  classical
  have hSepEmpty : evalFullTNK inc W₀.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) ≠
      evalFullTNK inc W₁.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) := by
    intro hEq; apply hSep; funext x
    have hx : x = fun l => (Finset.notMem_empty l.val l.2).elim := funext fun l => (Finset.notMem_empty l.val l.2).elim
    rw [hx]; exact hEq
  -- Step 1: Every premise `(A, O) ∈ Prem` has common fiber exponent `k₀ = k₁ = 0`, matching `fillCount`
  -- on every boundary `y`, and matching weight products `∏ e : A, W₀.wt e = ∏ e : A, W₁.wt e`!
  have hPremMatch : ∀ ao ∈ Prem,
      (∀ y : LegAssign Dom ao.2, W₀.fillCount ao.1 ao.2 y = W₁.fillCount ao.1 ao.2 y) ∧
      (∏ e : ao.1, W₀.wt e.val) = (∏ e : ao.1, W₁.wt e.val) := by
    rintro ⟨A, O⟩ hAO
    rcases affinePGroupFibers_commonPower hp hPG W₀ A O with ⟨k₀, hk₀⟩
    rcases affinePGroupFibers_commonPower hp hPG W₁ A O with ⟨k₁, hk₁⟩
    have hDvdOfPos : ∀ (W : AffineSupportWorld F inc Dom) (k : ℕ),
        (∀ y : LegAssign Dom O, W.fillCount A O y = 0 ∨ W.fillCount A O y = p ^ k) →
        0 < k → evalFullTNK inc W.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 := by
      intro W k hk hkPos
      rw [affineWorld_evalFullTNK]
      rcases affineWorld_fullFillCount_sum_fibers W (hPrem _ hAO).1 (hPrem _ hAO).2 with ⟨Ext, bdryOf, hSum⟩
      have hpDvd : p ∣ W.fullFillCount := by
        rw [hSum]
        refine Finset.dvd_sum fun wE _ => ?_
        rcases hk (bdryOf wE) with h0 | hpk
        · rw [h0]; exact dvd_zero p
        · rw [hpk]; exact dvd_pow_self p (by omega)
      rw [(CharP.cast_eq_zero_iff F p _).mpr hpDvd, zero_mul]
    have hZeroOfZero : ∀ (W : AffineSupportWorld F inc Dom),
        (∀ y : LegAssign Dom O, W.fillCount A O y = 0) →
        evalFullTNK inc W.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 := by
      intro W hAll0
      rw [affineWorld_evalFullTNK]
      rcases affineWorld_fullFillCount_sum_fibers W (hPrem _ hAO).1 (hPrem _ hAO).2 with ⟨Ext, bdryOf, hSum⟩
      have hF0 : W.fullFillCount = 0 := by
        rw [hSum]; exact Finset.sum_eq_zero fun wE _ => hAll0 (bdryOf wE)
      rw [hF0]; simp
    have hEvalEq : ∀ y : LegAssign Dom O,
        (W₀.fillCount A O y : F) * ∏ e : A, (W₀.wt e.val : F) =
        (W₁.fillCount A O y : F) * ∏ e : A, (W₁.wt e.val : F) := by
      intro y
      rw [← affineWorld_evalSubTNK W₀ A O y, ← affineWorld_evalSubTNK W₁ A O y]
      exact congrFun (hAgree (A, O) hAO) y
    have hWtNe : ∀ (W : AffineSupportWorld F inc Dom), (∏ e : A, (W.wt e.val : F)) ≠ 0 :=
      fun W => Finset.prod_ne_zero_iff.mpr fun e _ => (W.wt e.val).ne_zero
    -- Rule out `0 < k₀` and `0 < k₁`!
    have hk0Zero : k₀ = 0 := by
      by_contra hne
      have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hne
      have hW0Full0 : evalFullTNK inc W₀.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 := hDvdOfPos W₀ k₀ hk₀ hk0Pos
      by_cases hk1Pos : 0 < k₁
      · exact hSepEmpty (hW0Full0.trans (hDvdOfPos W₁ k₁ hk₁ hk1Pos).symm)
      · have hk1Z : k₁ = 0 := by omega
        have hW1All0 : ∀ y : LegAssign Dom O, W₁.fillCount A O y = 0 := by
          intro y
          have hEqY := hEvalEq y
          have hLHS0 : (W₀.fillCount A O y : F) = 0 := by
            rcases hk₀ y with h0 | hpk
            · rw [h0]; simp
            · rw [hpk]; exact (CharP.cast_eq_zero_iff F p _).mpr (dvd_pow_self p (by omega))
          rw [hLHS0, zero_mul] at hEqY
          have hC10 : (W₁.fillCount A O y : F) = 0 :=
            (mul_eq_zero.mp hEqY.symm).resolve_right (hWtNe W₁)
          rcases hk₁ y with h0 | h1
          · exact h0
          · rw [hk1Z, pow_zero] at h1
            rw [h1] at hC10; simp at hC10
        exact hSepEmpty (hW0Full0.trans (hZeroOfZero W₁ hW1All0).symm)
    have hk1Zero : k₁ = 0 := by
      by_contra hne
      have hk1Pos : 0 < k₁ := Nat.pos_of_ne_zero hne
      have hW1Full0 : evalFullTNK inc W₁.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 := hDvdOfPos W₁ k₁ hk₁ hk1Pos
      have hW0All0 : ∀ y : LegAssign Dom O, W₀.fillCount A O y = 0 := by
        intro y
        have hEqY := hEvalEq y
        have hRHS0 : (W₁.fillCount A O y : F) = 0 := by
          rcases hk₁ y with h0 | hpk
          · rw [h0]; simp
          · rw [hpk]; exact (CharP.cast_eq_zero_iff F p _).mpr (dvd_pow_self p (by omega))
        rw [hRHS0, zero_mul] at hEqY
        have hC00 : (W₀.fillCount A O y : F) = 0 :=
          (mul_eq_zero.mp hEqY).resolve_right (hWtNe W₀)
        rcases hk₀ y with h0 | h1
        · exact h0
        · rw [hk0Zero, pow_zero] at h1
          rw [h1] at hC00; simp at hC00
      exact hSepEmpty ((hZeroOfZero W₀ hW0All0).trans hW1Full0.symm)
    -- Now both `W₀.fillCount A O y` and `W₁.fillCount A O y` lie in `{0, 1}`!
    have hFillEq : ∀ y : LegAssign Dom O, W₀.fillCount A O y = W₁.fillCount A O y := by
      intro y
      have hEqY := hEvalEq y
      rcases hk₀ y with h0 | h0 <;> rcases hk₁ y with h1 | h1
      · rw [h0, h1]
      · rw [hk1Zero, pow_zero] at h1
        rw [h0, h1] at hEqY; simp at hEqY; exact absurd hEqY.symm (hWtNe W₁)
      · rw [hk0Zero, pow_zero] at h0
        rw [h0, h1] at hEqY; simp at hEqY; exact absurd hEqY (hWtNe W₀)
      · rw [hk0Zero, pow_zero] at h0; rw [hk1Zero, pow_zero] at h1; rw [h0, h1]
    -- At least one `y` has `fillCount = 1`, else both `fullFillCount = 0`!
    have hExOne : ∃ y : LegAssign Dom O, W₀.fillCount A O y = 1 := by
      by_contra hNone; push Not at hNone
      have hAll0₀ : ∀ y : LegAssign Dom O, W₀.fillCount A O y = 0 := fun y =>
        (hk₀ y).resolve_right (by rw [hk0Zero, pow_zero]; exact hNone y)
      have hAll0₁ : ∀ y : LegAssign Dom O, W₁.fillCount A O y = 0 := fun y => by
        rw [← hFillEq y]; exact hAll0₀ y
      exact hSepEmpty ((hZeroOfZero W₀ hAll0₀).trans (hZeroOfZero W₁ hAll0₁).symm)
    rcases hExOne with ⟨y₀, hy₀⟩
    have hValProd : ∀ {ι : Type} (s : Finset ι) (f : ι → Fˣ),
        ((∏ i ∈ s, f i : Fˣ) : F) = ∏ i ∈ s, (f i : F) := by
      intro ι s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]
    have hWtEq : (∏ e : A, W₀.wt e.val) = (∏ e : A, W₁.wt e.val) := by
      apply Units.ext
      rw [hValProd, hValProd]
      have hEqY := hEvalEq y₀
      rw [← hFillEq y₀, hy₀] at hEqY
      simpa using hEqY
    exact ⟨hFillEq, hWtEq⟩
  -- Step 2: Lift to `K := AlgebraicClosure ℚ`!
  let K := AlgebraicClosure ℚ
  intro hEnt
  by_cases hCountDiff : W₀.fullFillCount ≠ W₁.fullFillCount
  · -- Subcase 1: Global fill counts already differ in `ℕ` — lift with unit weights `1 : K`!
    let U₀ : AffineSupportWorld K inc Dom := ⟨W₀.supp, W₀.hAff, fun _ => 1⟩
    let U₁ : AffineSupportWorld K inc Dom := ⟨W₁.supp, W₁.hAff, fun _ => 1⟩
    have hAgreeK : ∀ ao ∈ Prem, evalSubTNK inc U₀.toTensor ao.1 ao.2 = evalSubTNK inc U₁.toTensor ao.1 ao.2 := by
      intro ao hao; funext y
      rw [affineWorld_evalSubTNK U₀ ao.1 ao.2 y, affineWorld_evalSubTNK U₁ ao.1 ao.2 y]
      have hFC : U₀.fillCount ao.1 ao.2 y = U₁.fillCount ao.1 ao.2 y := (hPremMatch ao hao).1 y
      simp [U₀, U₁, hFC]
    have hFullEq := congrFun (hEnt Dom U₀.toTensor U₁.toTensor hAgreeK) (fun l => (Finset.notMem_empty l.val l.2).elim)
    rw [affineWorld_evalFullTNK U₀, affineWorld_evalFullTNK U₁] at hFullEq
    simp only [U₀, U₁, Units.val_one, Finset.prod_const_one, mul_one] at hFullEq
    exact hCountDiff (Nat.cast_injective hFullEq)
  · -- Subcase 2: `W₀.fullFillCount = W₁.fullFillCount` (must be `> 0`) and global weight products differ in `Fˣ`!
    push Not at hCountDiff
    have hFullPos : W₀.fullFillCount ≠ 0 := by
      intro h0
      have hF0 : evalFullTNK inc W₀.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 := by
        rw [affineWorld_evalFullTNK, h0]; simp
      have hF1 : evalFullTNK inc W₁.toTensor ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 := by
        rw [affineWorld_evalFullTNK, ← hCountDiff, h0]; simp
      exact hSepEmpty (hF0.trans hF1.symm)
    let u₀ : Fˣ := ∏ e : (Finset.univ : Finset E), W₀.wt e.val
    let u₁ : Fˣ := ∏ e : (Finset.univ : Finset E), W₁.wt e.val
    have huNe : u₀ ≠ u₁ := by
      intro hEq; apply hSepEmpty
      rw [affineWorld_evalFullTNK, affineWorld_evalFullTNK, hCountDiff]
      have hValProd : ∀ {ι : Type} (s : Finset ι) (f : ι → Fˣ),
          ((∏ i ∈ s, f i : Fˣ) : F) = ∏ i ∈ s, (f i : F) := by
        intro ι s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]
      have hVal : (∏ e : (Finset.univ : Finset E), (W₀.wt e.val : F)) =
          (∏ e : (Finset.univ : Finset E), (W₁.wt e.val : F)) := by
        rw [← hValProd, ← hValProd]; exact congrArg Units.val hEq
      rw [hVal]
    -- Build `Fintype (Additive Fˣ)` explicitly via `Fˣ ≃ {x : F // x ≠ 0}`!
    let unitsEquiv : Fˣ ≃ {x : F // x ≠ 0} :=
      { toFun := fun u => ⟨u.val, u.ne_zero⟩
        invFun := fun x => Units.mk0 x.val x.2
        left_inv := fun u => Units.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    let : Fintype Fˣ := Fintype.ofEquiv {x : F // x ≠ 0} unitsEquiv.symm
    let : Fintype (Additive Fˣ) := Fintype.ofEquiv Fˣ Additive.ofMul
    let a₀ : Additive Fˣ := Additive.ofMul (u₀ * u₁⁻¹)
    have ha₀ : a₀ ≠ 0 := by
      intro h0
      have h1 : u₀ * u₁⁻¹ = 1 := Additive.ofMul.injective h0
      exact huNe (mul_inv_eq_one.mp h1)
    rcases exists_addCharK_ne_one_local (K := K) ha₀ with ⟨χ, hχNe⟩
    -- Lift weights by `w ↦ Units.mk0 (χ (Additive.ofMul w)) (χ.ne_zero _)`!
    let χUnit (u : Fˣ) : Kˣ := Units.mk0 (χ (Additive.ofMul u)) (χ.ne_zero _)
    have hχProd : ∀ {ι : Type} (s : Finset ι) (f : ι → Fˣ),
        (∏ i ∈ s, (χUnit (f i) : K)) = χ (Additive.ofMul (∏ i ∈ s, f i)) := by
      intro ι s f
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact (χ.map_zero).symm
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
        exact (χ.map_add (Additive.ofMul (f a)) (Additive.ofMul (∏ i ∈ s, f i))).symm
    let U₀ : AffineSupportWorld K inc Dom := ⟨W₀.supp, W₀.hAff, fun e => χUnit (W₀.wt e)⟩
    let U₁ : AffineSupportWorld K inc Dom := ⟨W₁.supp, W₁.hAff, fun e => χUnit (W₁.wt e)⟩
    have hAgreeK : ∀ ao ∈ Prem, evalSubTNK inc U₀.toTensor ao.1 ao.2 = evalSubTNK inc U₁.toTensor ao.1 ao.2 := by
      intro ao hao; funext y
      rw [affineWorld_evalSubTNK U₀ ao.1 ao.2 y, affineWorld_evalSubTNK U₁ ao.1 ao.2 y]
      have hFC : U₀.fillCount ao.1 ao.2 y = U₁.fillCount ao.1 ao.2 y := (hPremMatch ao hao).1 y
      have hWt := (hPremMatch ao hao).2
      dsimp only [U₀, U₁]
      rw [hFC, hχProd Finset.univ (fun e : ao.1 => W₀.wt e.val),
          hχProd Finset.univ (fun e : ao.1 => W₁.wt e.val), hWt]
    have hFullEq := congrFun (hEnt Dom U₀.toTensor U₁.toTensor hAgreeK) (fun l => (Finset.notMem_empty l.val l.2).elim)
    rw [affineWorld_evalFullTNK U₀, affineWorld_evalFullTNK U₁] at hFullEq
    have hFCFull : U₀.fullFillCount = W₀.fullFillCount := rfl
    have hFCFull1 : U₁.fullFillCount = W₁.fullFillCount := rfl
    rw [hFCFull, hFCFull1, ← hCountDiff] at hFullEq
    dsimp only [U₀, U₁] at hFullEq
    have hCountNeK : (W₀.fullFillCount : K) ≠ 0 := Nat.cast_ne_zero.mpr hFullPos
    have hProdEq : (∏ e : (Finset.univ : Finset E), (χUnit (W₀.wt e.val) : K)) =
        (∏ e : (Finset.univ : Finset E), (χUnit (W₁.wt e.val) : K)) :=
      mul_left_cancel₀ hCountNeK hFullEq
    rw [hχProd Finset.univ (fun e : (Finset.univ : Finset E) => W₀.wt e.val),
        hχProd Finset.univ (fun e : (Finset.univ : Finset E) => W₁.wt e.val)] at hProdEq
    apply hχNe
    change χ (Additive.ofMul u₀ - Additive.ofMul u₁) = 1
    rw [χ.map_sub, hProdEq]
    exact mul_inv_cancel₀ (χ.ne_zero _)

end PartDAffinePGroupLift


section PartDRP2AndFanoWitnesses

/-! #### D3. Concrete `ℝP²` Minimal Triangulation & Fano Line Width-3 Separating Twin (`16a-integral.md`, `16a-affine-fibers.md`, `verify_face_charges.py`) -/

/-- Edges `{i, j}` (`i < j`) of the 6-vertex minimal triangulation of `ℝP²` (complete graph `K₆`). -/
abbrev RP2Edge : Type := {p : Fin 6 × Fin 6 // p.1 < p.2}

/-- Incidence map of the 6-vertex `ℝP²` triangulation: vertex `v` touches its 5 incident edges. -/
def rp2Inc (v : Fin 6) : Finset RP2Edge :=
  Finset.univ.filter (fun e : RP2Edge => e.val.1 = v ∨ e.val.2 = v)

/-- The 10 triangular faces of the minimal 6-vertex `ℝP²` triangulation (`verify_face_charges.py`). -/
def rp2Faces : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 5}, {0, 4, 5},
   {1, 2, 5}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}}

/-- Exact-boundary premise family of the 10 `ℝP²` faces. -/
def rp2Prem : Finset (Finset (Fin 6) × Finset RP2Edge) :=
  exactPremSet rp2Inc rp2Faces

private lemma rp2_every_edge_covered (e : RP2Edge) : e ∈ (Finset.univ : Finset (Fin 6)).biUnion rp2Inc := by
  exact Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩

private lemma rp2_hyperConnected (S : Finset (Fin 6)) : HyperConnected rp2Inc S := by
  intro u hu v hv
  by_cases huv : u = v
  · subst huv; exact .refl
  · refine Relation.ReflTransGen.single ⟨hu, hv, ?_⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · refine ⟨⟨(u, v), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
    · refine ⟨⟨(v, u), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩

private lemma rp2_inc_nonempty (v : Fin 6) : (rp2Inc v).Nonempty := by
  fin_cases v
  · exact ⟨⟨(0, 1), by decide⟩, by decide⟩
  · exact ⟨⟨(0, 1), by decide⟩, by decide⟩
  · exact ⟨⟨(0, 2), by decide⟩, by decide⟩
  · exact ⟨⟨(0, 3), by decide⟩, by decide⟩
  · exact ⟨⟨(0, 4), by decide⟩, by decide⟩
  · exact ⟨⟨(0, 5), by decide⟩, by decide⟩

/-- **HEADLINE THEOREM D3a (`rp2_face_scalar_entails`, `16a-integral.md` / `16a-affine-fibers.md`):**
The 10-face `ℝP²` triangulation entails at scalar wire dimension `d = 1` over EVERY field `K`
via the integral face identity `1_{0,4,5} + 1_{1,2,5} + 1_{1,3,4} - 1_{1,4,5} = 1_{univ}`! -/
theorem rp2_face_scalar_entails (K : Type) [Field K] :
    ¬ TwinLE K rp2Inc rp2Faces 1 := by
  rintro ⟨Dom, hFin, hDec, hCard, T₁, T₂, hAgree, hSep⟩
  have hSepEmpty : evalFullTNK rp2Inc T₁ ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) ≠
      evalFullTNK rp2Inc T₂ ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) := by
    intro hEq; apply hSep; funext x
    have hx : x = fun l => (Finset.notMem_empty l.val l.2).elim := funext fun l => (Finset.notMem_empty l.val l.2).elim
    rw [hx]; exact hEq
  -- Every wire domain `Dom e` must be nonempty (else `LegAssign` on `univ.biUnion rp2Inc \ ∅` is empty and both targets are `0`)!
  have hNE : ∀ e : RP2Edge, Nonempty (Dom e) := by
    intro e
    by_contra hEmp
    have hIsEmp : IsEmpty (LegAssign Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅)) := by
      refine ⟨fun w => ?_⟩
      have heMem : e ∈ (Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅ :=
        Finset.mem_sdiff.mpr ⟨rp2_every_edge_covered e, by simp⟩
      exact hEmp ⟨w ⟨e, heMem⟩⟩
    have h0 : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
        evalFullTNK rp2Inc T ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 := by
      intro T; unfold evalFullTNK evalSubTNK
      exact Finset.sum_eq_zero fun w _ => (hIsEmp.false w).elim
    exact hSepEmpty ((h0 T₁).trans (h0 T₂).symm)
  -- Since `1 ≤ card (Dom e) ≤ 1`, every `Dom e` is a subsingleton with a canonical element `d₀ e`!
  let d₀ : ∀ e : RP2Edge, Dom e := fun e => Classical.choice (hNE e)
  have hSub : ∀ (e : RP2Edge) (x : Dom e), x = d₀ e := by
    intro e x
    have hCard1 : Fintype.card (Dom e) = 1 :=
      le_antisymm (hCard e) (Fintype.card_pos_iff.mpr (hNE e))
    have : Subsingleton (Dom e) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hCard1)
    exact Subsingleton.elim x (d₀ e)
  -- Define scalar values `a v, b v : K` at each vertex `v : Fin 6`!
  let a (v : Fin 6) : K := T₁ v (fun l => d₀ l.val)
  let b (v : Fin 6) : K := T₂ v (fun l => d₀ l.val)
  have hEvalSub : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (A : Finset (Fin 6)) (O : Finset RP2Edge)
      (x : LegAssign Dom O),
      evalSubTNK rp2Inc T A O x = ∏ v ∈ A, T v (fun l => d₀ l.val) := by
    intro T A O x
    unfold evalSubTNK
    let w₀ : LegAssign Dom (A.biUnion rp2Inc \ O) := fun l => d₀ l.val
    rw [Finset.sum_eq_single w₀]
    · rw [← Finset.prod_coe_sort A (fun v => T v (fun l => d₀ l.val))]
      refine Finset.prod_congr rfl fun v _ => ?_
      congr 1; funext l; exact hSub l.val _
    · intro w _ hne; exfalso; apply hne; funext l; exact hSub l.val (w l)
    · intro hNot; exact absurd (Finset.mem_univ w₀) hNot
  have hFaceEq : ∀ F ∈ rp2Faces, (∏ v ∈ F, a v) = ∏ v ∈ F, b v := by
    intro F hF
    have hEq := congrFun (hAgree F hF) (fun l => d₀ l.val)
    rw [hEvalSub T₁ F _ _, hEvalSub T₂ F _ _] at hEq
    exact hEq
  have hFace3 : ∀ {i j k : Fin 6}, i ∉ ({j, k} : Finset (Fin 6)) → j ≠ k →
      ({i, j, k} : Finset (Fin 6)) ∈ rp2Faces → a i * a j * a k = b i * b j * b k := by
    intro i j k hi hjk hMem
    have h := hFaceEq {i, j, k} hMem
    rw [Finset.prod_insert hi, Finset.prod_insert (Finset.notMem_singleton.mpr hjk), Finset.prod_singleton,
        Finset.prod_insert hi, Finset.prod_insert (Finset.notMem_singleton.mpr hjk), Finset.prod_singleton] at h
    rw [mul_assoc, mul_assoc]
    exact h
  have h045 : a 0 * a 4 * a 5 = b 0 * b 4 * b 5 := hFace3 (by decide) (by decide) (by decide)
  have h125 : a 1 * a 2 * a 5 = b 1 * b 2 * b 5 := hFace3 (by decide) (by decide) (by decide)
  have h134 : a 1 * a 3 * a 4 = b 1 * b 3 * b 4 := hFace3 (by decide) (by decide) (by decide)
  have h145 : a 1 * a 4 * a 5 = b 1 * b 4 * b 5 := hFace3 (by decide) (by decide) (by decide)
  have hProdA : (∏ v : Fin 6, a v) = a 0 * a 1 * a 2 * a 3 * a 4 * a 5 :=
    Fin.prod_univ_six a
  have hProdB : (∏ v : Fin 6, b v) = b 0 * b 1 * b 2 * b 3 * b 4 * b 5 :=
    Fin.prod_univ_six b
  have hFullEq : (∏ v : Fin 6, a v) = ∏ v : Fin 6, b v := by
    by_cases hPivot : a 1 * a 4 * a 5 = 0
    · have hPivotB : b 1 * b 4 * b 5 = 0 := h145.symm.trans hPivot
      rw [hProdA, hProdB]
      have hA0 : a 0 * a 1 * a 2 * a 3 * a 4 * a 5 = (a 0 * a 2 * a 3) * (a 1 * a 4 * a 5) := by ring
      have hB0 : b 0 * b 1 * b 2 * b 3 * b 4 * b 5 = (b 0 * b 2 * b 3) * (b 1 * b 4 * b 5) := by ring
      rw [hA0, hB0, hPivot, hPivotB, mul_zero, mul_zero]
    · have hMulEq : (∏ v : Fin 6, a v) * (a 1 * a 4 * a 5) = (∏ v : Fin 6, b v) * (a 1 * a 4 * a 5) := by
        calc (∏ v : Fin 6, a v) * (a 1 * a 4 * a 5)
            = (a 0 * a 4 * a 5) * (a 1 * a 2 * a 5) * (a 1 * a 3 * a 4) := by rw [hProdA]; ring
          _ = (b 0 * b 4 * b 5) * (b 1 * b 2 * b 5) * (b 1 * b 3 * b 4) := by rw [h045, h125, h134]
          _ = (∏ v : Fin 6, b v) * (b 1 * b 4 * b 5) := by rw [hProdB]; ring
          _ = (∏ v : Fin 6, b v) * (a 1 * a 4 * a 5) := by rw [h145]
      exact mul_right_cancel₀ hPivot hMulEq
  apply hSepEmpty
  unfold evalFullTNK
  rw [hEvalSub T₁ Finset.univ ∅ _, hEvalSub T₂ Finset.univ ∅ _]
  exact hFullEq

/-- Computable 6-bit mask of a `Fin 6 → Bool` coloring. -/
private def rp2ColorMask (col : Fin 6 → Bool) : ℕ :=
  (if col 0 then 1 else 0) + (if col 1 then 2 else 0) + (if col 2 then 4 else 0) +
  (if col 3 then 8 else 0) + (if col 4 then 16 else 0) + (if col 5 then 32 else 0)

private def rp2FaceMasks : List ℕ := [7, 11, 21, 41, 49, 38, 26, 50, 28, 44]

private def rp2SwitchInv (m : ℕ) : Bool :=
  (m == 0) || rp2FaceMasks.contains m

private lemma rp2SwitchInv_closed :
    (List.range 64).all (fun m =>
      if rp2SwitchInv m then
        rp2FaceMasks.all (fun fm =>
          if (m &&& fm == 0) || (m &&& fm == fm) then rp2SwitchInv (m ^^^ fm) else true)
      else true) = true := by
  decide

private lemma rp2ColorMask_testBit_aux (b0 b1 b2 b3 b4 b5 : Bool) (v : Fin 6) :
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
     (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)).testBit v.val =
      match v with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 := by
  revert b0 b1 b2 b3 b4 b5 v; decide

private lemma rp2ColorMask_testBit (col : Fin 6 → Bool) (v : Fin 6) :
    (rp2ColorMask col).testBit v.val = col v := by
  rw [rp2ColorMask, rp2ColorMask_testBit_aux]
  fin_cases v <;> rfl

private lemma rp2ColorMask_lt (col : Fin 6 → Bool) : rp2ColorMask col < 64 := by
  unfold rp2ColorMask
  cases col 0 <;> cases col 1 <;> cases col 2 <;> cases col 3 <;> cases col 4 <;> cases col 5 <;> decide

private lemma rp2Face_mask_mem (F : Finset (Fin 6)) (hF : F ∈ rp2Faces) :
    rp2ColorMask (fun v => decide (v ∈ F)) ∈ rp2FaceMasks := by
  simp only [rp2Faces, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **HEADLINE THEOREM D3b (`rp2_face_not_switch`, `16a-integral.md`):**
Monochrome premise switches on the 10-face `ℝP²` triangulation are trapped in the 11-state orbit
`{∅} ∪ rp2Faces` and NEVER reach all-`true` (`63`)! -/
theorem rp2_face_not_switch : ¬ MonoSwitchReach rp2Inc rp2Prem := by
  intro hReach
  have hPres : ∀ {c₁ c₂ : Fin 6 → Bool},
      Relation.ReflTransGen (MonoSwitchStep rp2Inc rp2Prem) c₁ c₂ →
      rp2SwitchInv (rp2ColorMask c₁) = true → rp2SwitchInv (rp2ColorMask c₂) = true := by
    intro c₁ c₂ hP
    induction hP with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro hx0
      have hxInv : rp2SwitchInv (rp2ColorMask x) = true := ih hx0
      rcases hxy with ⟨⟨A, O⟩, hAO, b, _, _, hX, hY, hOut⟩
      rcases Finset.mem_image.mp hAO with ⟨F, hF, hPair⟩
      have hAF : F = A := congrArg Prod.fst hPair
      subst hAF
      let m := rp2ColorMask x
      let fm := rp2ColorMask (fun v => decide (v ∈ F))
      have hfmMem : fm ∈ rp2FaceMasks := rp2Face_mask_mem F hF
      have hXorEq : rp2ColorMask y = m ^^^ fm := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 6
        · let v : Fin 6 := ⟨k, hk⟩
          rw [Nat.testBit_xor]
          change (rp2ColorMask y).testBit v.val = ((rp2ColorMask x).testBit v.val ^^ (rp2ColorMask (fun u => decide (u ∈ F))).testBit v.val)
          rw [rp2ColorMask_testBit, rp2ColorMask_testBit, rp2ColorMask_testBit]
          by_cases hv : v ∈ F
          · simp [hv, hX v hv, hY v hv]
          · simp [hv, hOut v hv]
        · have hyLt : rp2ColorMask y < 2 ^ k := lt_of_lt_of_le (rp2ColorMask_lt y) (by
            calc (64 : ℕ) = 2 ^ 6 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
          have hmLt : m < 2 ^ k := lt_of_lt_of_le (rp2ColorMask_lt x) (by
            calc (64 : ℕ) = 2 ^ 6 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
          have hfmLt : fm < 2 ^ k := lt_of_lt_of_le (rp2ColorMask_lt _) (by
            calc (64 : ℕ) = 2 ^ 6 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_xor, Nat.testBit_lt_two_pow hyLt, Nat.testBit_lt_two_pow hmLt,
              Nat.testBit_lt_two_pow hfmLt]; rfl
      have hAndCond : ((m &&& fm == 0) || (m &&& fm == fm)) = true := by
        cases b
        · simp only [Bool.or_eq_true, beq_iff_eq]; left
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < 6
          · let v : Fin 6 := ⟨k, hk⟩
            change ((rp2ColorMask x).testBit v.val && (rp2ColorMask (fun u => decide (u ∈ F))).testBit v.val) = false
            rw [rp2ColorMask_testBit, rp2ColorMask_testBit]
            by_cases hv : v ∈ F
            · simp [hv, hX v hv]
            · simp [hv]
          · have hmLt : m < 2 ^ k := lt_of_lt_of_le (rp2ColorMask_lt x) (by
              calc (64 : ℕ) = 2 ^ 6 := by decide
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow hmLt]; rfl
        · simp only [Bool.or_eq_true, beq_iff_eq]; right
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hk : k < 6
          · let v : Fin 6 := ⟨k, hk⟩
            change ((rp2ColorMask x).testBit v.val && (rp2ColorMask (fun u => decide (u ∈ F))).testBit v.val) =
              (rp2ColorMask (fun u => decide (u ∈ F))).testBit v.val
            rw [rp2ColorMask_testBit, rp2ColorMask_testBit]
            by_cases hv : v ∈ F
            · simp [hv, hX v hv]
            · simp [hv]
          · have hfmLt : fm < 2 ^ k := lt_of_lt_of_le (rp2ColorMask_lt _) (by
              calc (64 : ℕ) = 2 ^ 6 := by decide
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow hfmLt]; simp
      have hAll := List.all_eq_true.mp rp2SwitchInv_closed m (List.mem_range.mpr (rp2ColorMask_lt x))
      dsimp only [m] at hAll
      simp only [hxInv, ↓reduceIte] at hAll
      have hStepOk := List.all_eq_true.mp hAll fm hfmMem
      rw [hAndCond] at hStepOk
      simpa [hXorEq] using hStepOk
  have hEnd := hPres hReach (by decide)
  have hFalse : rp2SwitchInv (rp2ColorMask (fun _ => true)) = false := by decide
  rw [hFalse] at hEnd; cases hEnd

/-- **HEADLINE THEOREM D3c (`rp2_face_not_in_ideal_and_pow`, `16a-integral.md`):**
On the 10-face `ℝP²` triangulation:
1. For ALL positive wire dimensions `dims` and ALL nonzero integers `c : ℤ`,
   `C c * fullDelta ℤ rp2Inc dims ∉ entryPremIdeal ℤ rp2Inc dims rp2Prem`.
2. Over ANY characteristic-0 field `K` and ANY `r : ℕ`, whenever `∀ e, r ≤ dims e`,
   `(fullDelta K rp2Inc dims) ^ r ∉ entryPremIdeal K rp2Inc dims rp2Prem`. -/
theorem rp2_face_not_in_ideal_and_pow :
    (∀ (dims : RP2Edge → ℕ), (∀ e, 0 < dims e) → ∀ {c : ℤ}, c ≠ 0 →
      MvPolynomial.C c * fullDelta ℤ rp2Inc dims ∉ entryPremIdeal ℤ rp2Inc dims rp2Prem) ∧
    (∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (dims : RP2Edge → ℕ),
      (∀ e, r ≤ dims e) →
      (fullDelta K rp2Inc dims) ^ r ∉ entryPremIdeal K rp2Inc dims rp2Prem) := by
  have hPrem : ∀ ao ∈ rp2Prem, boundaryLegs rp2Inc ao.1 ⊆ ao.2 ∧ ao.2 ⊆ ao.1.biUnion rp2Inc := by
    intro ao hao
    rcases Finset.mem_image.mp hao with ⟨F, _, rfl⟩
    exact ⟨le_rfl, boundaryLegs_subset_biUnion _ _⟩
  refine ⟨fun dims hPos c hc => ?_, fun K _ _ r dims hDims => ?_⟩
  · rw [int_smul_fullDelta_mem_iff_switch rp2Inc dims hPos rp2Prem hPrem hc]
    exact rp2_face_not_switch
  · exact fullDelta_pow_not_mem K rp2Inc rp2_inc_nonempty (rp2_hyperConnected Finset.univ)
      rp2Prem hPrem (fun ao _ => rp2_hyperConnected ao.1) rp2_face_not_switch r dims hDims

/-- **HEADLINE THEOREM D3d (`rp2_face_charge_bijection`, `16a-affine-fibers.md` / `verify_face_charges.py`):**
The signed `ℝP²` face translation `t = +1_{0,4,5} + 1_{1,2,5} + 1_{1,3,4} - 1_{1,4,5}` has
constant vertex sum `1` at every vertex `v : Fin 6`, inducing an explicit bijection between
zero-charge and uniform-`δ`-charge face-charge assignments over ANY additive abelian group `A`! -/
theorem rp2_face_charge_bijection {A : Type*} [AddCommGroup A] (δ : A) :
    let t : Finset (Fin 6) → ℤ := fun F =>
      if F = {0, 4, 5} then 1
      else if F = {1, 2, 5} then 1
      else if F = {1, 3, 4} then 1
      else if F = {1, 4, 5} then -1
      else 0
    (∀ v : Fin 6, (∑ F ∈ rp2Faces.filter (fun F => v ∈ F), t F) = 1) ∧
    Nonempty ({q : Finset (Fin 6) → A // ∀ v : Fin 6, (∑ F ∈ rp2Faces.filter (fun F => v ∈ F), q F) = 0} ≃
              {q : Finset (Fin 6) → A // ∀ v : Fin 6, (∑ F ∈ rp2Faces.filter (fun F => v ∈ F), q F) = δ}) := by
  intro t
  have hOne : ∀ v : Fin 6, (∑ F ∈ rp2Faces.filter (fun F => v ∈ F), t F) = 1 := by
    intro v; dsimp only [t]; fin_cases v <;> decide
  have hSumZsmul : ∀ (s : Finset (Finset (Fin 6))), (∑ F ∈ s, t F • δ) = (∑ F ∈ s, t F) • δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_zsmul]
  refine ⟨hOne, ⟨{
    toFun := fun q => ⟨fun F => q.val F + t F • δ, fun v => by
      rw [Finset.sum_add_distrib, q.2 v, zero_add, hSumZsmul, hOne v, one_zsmul]⟩
    invFun := fun q => ⟨fun F => q.val F - t F • δ, fun v => by
      rw [Finset.sum_sub_distrib, q.2 v, hSumZsmul, hOne v, one_zsmul, sub_self]⟩
    left_inv := fun q => Subtype.ext (funext fun F => by simp)
    right_inv := fun q => Subtype.ext (funext fun F => by simp)
  }⟩⟩

/-! ##### Fano Plane Line-Test Width-3 Rational Separating Twin (`verify_face_charges.py`, `16a-affine-fibers.md` §3) -/

/-- The 7 lines of the Fano plane `PG(2, 2)` on points `Fin 7`. -/
def fanoLine : Fin 7 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {0, 5, 6}
  | 3 => {1, 3, 5}
  | 4 => {1, 4, 6}
  | 5 => {2, 3, 6}
  | 6 => {2, 4, 5}

/-- Fano point-line incidence hypergraph: each point `p : Fin 7` touches its 3 incident lines. -/
def fanoInc (p : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun l : Fin 7 => p ∈ fanoLine l)

/-- The 7 Fano line premise scopes. -/
def fanoPremScopes : Finset (Finset (Fin 7)) :=
  Finset.univ.image fanoLine

/-- Width-3 (`ZMod 3`) Fano point-sum indicator tensor world `b ∈ {false, true}` over any field `K`:
accepts incident triples summing to `0` (`b = false`) or `1` (`b = true`) in `ZMod 3`. -/
def fanoWorldTensor (K : Type) [Field K] (b : Bool) (p : Fin 7) :
    HNTensorK K (fun _ : Fin 7 => ZMod 3) (fanoInc p) :=
  fun x => if (∑ l : fanoInc p, x l) = (if b then (1 : ZMod 3) else 0) then 1 else 0

private lemma fano_line_sdiff_boundary (l₀ : Fin 7) :
    ((fanoLine l₀).biUnion fanoInc) \ boundaryLegs fanoInc (fanoLine l₀) = {l₀} := by
  fin_cases l₀ <;> decide

private lemma fano_line_inc_card (p : Fin 7) : (fanoInc p).card = 3 := by
  fin_cases p <;> decide

private lemma fano_line_card (l : Fin 7) : (fanoLine l).card = 3 := by
  fin_cases l <;> decide

private lemma fano_univ_biUnion : (Finset.univ : Finset (Fin 7)).biUnion fanoInc \ ∅ = Finset.univ := by
  decide

private lemma fano_line_meet_card (l₀ l : Fin 7) :
    ((fanoLine l₀).filter (fun p => l ∈ fanoInc p)).card = if l = l₀ then 3 else 1 := by
  fin_cases l₀ <;> fin_cases l <;> decide

/-- **HEADLINE THEOREM D3e (`fano_line_twin_width3`, `16a-affine-fibers.md` §3 / `verify_face_charges.py`):**
On the 7-point, 7-line Fano plane hypergraph `(fanoInc, fanoPremScopes)`, the width-3 `ZMod 3`
affine-sum tensor pair `(fanoWorldTensor K false, fanoWorldTensor K true)`:
1. agrees identically on all 7 Fano line premises over EVERY field `K`,
2. evaluates to exact global targets `(3 : K)` vs `0`,
3. yields a width-3 separating twin `TwinLE K fanoInc fanoPremScopes 3` (hence
   `¬ HyperTNEntailsK K fanoInc (exactPremSet fanoInc fanoPremScopes)`) over EVERY field `K`
   with `(3 : K) ≠ 0` (including `ℚ, ℝ, ℂ, 𝔽₂, 𝔽₅, ...`)! -/
theorem fano_line_twin_width3 (K : Type) [Field K] :
    (∀ A ∈ fanoPremScopes,
      evalSubTNK fanoInc (fanoWorldTensor K false) A (boundaryLegs fanoInc A) =
      evalSubTNK fanoInc (fanoWorldTensor K true) A (boundaryLegs fanoInc A)) ∧
    evalFullTNK fanoInc (fanoWorldTensor K false) ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = (3 : K) ∧
    evalFullTNK fanoInc (fanoWorldTensor K true) ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 ∧
    ((3 : K) ≠ 0 → TwinLE K fanoInc fanoPremScopes 3 ∧
      ¬ HyperTNEntailsK K fanoInc (exactPremSet fanoInc fanoPremScopes)) := by
  -- Part 1: Premise equality on every Fano line `A = fanoLine l₀` by shifting the unique internal leg `l₀` by `+1`!
  have hPremEq : ∀ A ∈ fanoPremScopes,
      evalSubTNK fanoInc (fanoWorldTensor K false) A (boundaryLegs fanoInc A) =
      evalSubTNK fanoInc (fanoWorldTensor K true) A (boundaryLegs fanoInc A) := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨l₀, _, rfl⟩
    have hSdiff := fano_line_sdiff_boundary l₀
    have hl₀NotBdry : l₀ ∉ boundaryLegs fanoInc (fanoLine l₀) := by
      intro hMem
      have hIn : l₀ ∈ ((fanoLine l₀).biUnion fanoInc) \ boundaryLegs fanoInc (fanoLine l₀) := by
        rw [hSdiff]; exact Finset.mem_singleton_self l₀
      exact (Finset.mem_sdiff.mp hIn).2 hMem
    funext x
    unfold evalSubTNK
    let shift : LegAssign (fun _ : Fin 7 => ZMod 3) ((fanoLine l₀).biUnion fanoInc \ boundaryLegs fanoInc (fanoLine l₀)) ≃
        LegAssign (fun _ : Fin 7 => ZMod 3) ((fanoLine l₀).biUnion fanoInc \ boundaryLegs fanoInc (fanoLine l₀)) :=
      { toFun := fun w l => w l + 1
        invFun := fun w l => w l - 1
        left_inv := fun w => funext fun l => by simp
        right_inv := fun w => funext fun l => by simp }
    refine Fintype.sum_equiv shift _ _ fun w => ?_
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold fanoWorldTensor
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hl₀InP : l₀ ∈ fanoInc p.val := Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, p.2⟩
    have hSumShift :
        (∑ l : fanoInc p.val,
          if h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀) then x ⟨l.val, h⟩
          else shift w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) =
        (∑ l : fanoInc p.val,
          if h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀) then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) + 1 := by
      have hDiff : ∀ l : fanoInc p.val,
          (if h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀) then x ⟨l.val, h⟩
            else shift w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) =
          (if h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀) then x ⟨l.val, h⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) +
          if l.val = l₀ then (1 : ZMod 3) else 0 := by
        intro l
        by_cases h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀)
        · have hne : l.val ≠ l₀ := fun hEq => hl₀NotBdry (by rwa [hEq] at h)
          simp [h, hne]
        · have hlEq : l.val = l₀ := by
            have hIn : l.val ∈ ((fanoLine l₀).biUnion fanoInc) \ boundaryLegs fanoInc (fanoLine l₀) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩
            rw [hSdiff] at hIn; exact Finset.mem_singleton.mp hIn
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
              ite_eq_left_iff.mpr (fun hne => absurd hlEq hne)]
          rfl
      simp_rw [hDiff, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (⟨l₀, hl₀InP⟩ : fanoInc p.val)]
      · simp
      · intro l _ hne
        have : l.val ≠ l₀ := fun h => hne (Subtype.ext h)
        simp [this]
      · intro hNot; exact absurd (Finset.mem_univ _) hNot
    rw [hSumShift]
    have hIff : (∑ l : fanoInc p.val,
          if h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀) then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) = 0 ↔
        (∑ l : fanoInc p.val,
          if h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀) then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) + 1 = 1 := by
      constructor
      · intro h0; rw [h0, zero_add]
      · intro h1; exact add_right_cancel (h1.trans (zero_add 1).symm)
    by_cases hC : (∑ l : fanoInc p.val,
        if h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀) then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hC h), ite_eq_left_iff.mpr (fun h => absurd (hIff.mp hC) h)]
    · have hNot : ¬ ((∑ l : fanoInc p.val,
        if h : l.val ∈ boundaryLegs fanoInc (fanoLine l₀) then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) + 1 = 1) :=
        fun h => hC (hIff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hC), ite_eq_right_iff.mpr (fun h => absurd h hNot)]
  -- Helper: simplify `evalFullTNK fanoInc (fanoWorldTensor K b) ∅` to counting `w : Fin 7 → ZMod 3`!
  have hFullCount : ∀ b : Bool,
      evalFullTNK fanoInc (fanoWorldTensor K b) ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) =
        ((Finset.univ.filter (fun w : Fin 7 → ZMod 3 =>
          ∀ p : Fin 7, (∑ l ∈ fanoInc p, w l) = if b then (1 : ZMod 3) else 0)).card : K) := by
    intro b
    unfold evalFullTNK evalSubTNK fanoWorldTensor
    let eW : LegAssign (fun _ : Fin 7 => ZMod 3) ((Finset.univ : Finset (Fin 7)).biUnion fanoInc \ ∅) ≃
        (Fin 7 → ZMod 3) :=
      { toFun := fun w l => w ⟨l, by rw [fano_univ_biUnion]; exact Finset.mem_univ l⟩
        invFun := fun w l => w l.val
        left_inv := fun w => funext fun l => rfl
        right_inv := fun w => funext fun l => rfl }
    rw [Fintype.sum_equiv eW _ (fun w : Fin 7 → ZMod 3 =>
      ∏ p : Fin 7, if (∑ l ∈ fanoInc p, w l) = (if b then (1 : ZMod 3) else 0) then (1 : K) else 0) fun w => ?_]
    · have hTerm : ∀ w : Fin 7 → ZMod 3,
          (∏ p : Fin 7, if (∑ l ∈ fanoInc p, w l) = (if b then (1 : ZMod 3) else 0) then (1 : K) else 0) =
          if (∀ p : Fin 7, (∑ l ∈ fanoInc p, w l) = if b then (1 : ZMod 3) else 0) then 1 else 0 := by
        intro w
        by_cases hAll : ∀ p : Fin 7, (∑ l ∈ fanoInc p, w l) = if b then (1 : ZMod 3) else 0
        · rw [ite_eq_left_iff.mpr fun h => absurd hAll h]
          exact Finset.prod_eq_one fun p _ => ite_eq_left_iff.mpr fun h => absurd (hAll p) h
        · simp only [hAll, ↓reduceIte]; push Not at hAll; rcases hAll with ⟨p₀, hp₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ p₀) (ite_eq_right_iff.mpr fun h => absurd h hp₀)
      simp only [hTerm, Finset.sum_boole]
    · rw [← Finset.prod_coe_sort (Finset.univ : Finset (Fin 7))
        (fun p => if (∑ l ∈ fanoInc p, eW w l) = (if b then (1 : ZMod 3) else 0) then (1 : K) else 0)]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hSumEq : (∑ l : fanoInc p.val,
          if h : l.val ∈ (∅ : Finset (Fin 7)) then (Finset.notMem_empty _ h).elim
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.val, p.2, l.2⟩, h⟩⟩) =
          ∑ l ∈ fanoInc p.val, eW w l := by
        rw [← Finset.sum_coe_sort (fanoInc p.val) (fun l => eW w l)]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Finset.notMem_empty, ↓reduceDIte, eW]
        rfl
      rw [hSumEq]
  -- Part 2: World `false` has exact target `3` (the 3 constant functions `w ≡ c` in `ZMod 3`)!
  have hFalseVal : evalFullTNK fanoInc (fanoWorldTensor K false) ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = (3 : K) := by
    rw [hFullCount false]
    have hEqSet : Finset.univ.filter (fun w : Fin 7 → ZMod 3 =>
        ∀ p : Fin 7, (∑ l ∈ fanoInc p, w l) = 0) =
        Finset.univ.image (fun c : ZMod 3 => fun _ : Fin 7 => c) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        refine ⟨∑ l : Fin 7, w l, funext fun l₀ => ?_⟩
        -- Sum the 3 equations over `p ∈ fanoLine l₀`: `0 = 3 * w l₀ + ∑_{l ≠ l₀} w l = (∑ l, w l) - w l₀`!
        have hSum0 : (∑ p ∈ fanoLine l₀, ∑ l ∈ fanoInc p, w l) = 0 :=
          Finset.sum_eq_zero fun p _ => hw p
        have hSwap : (∑ p ∈ fanoLine l₀, ∑ l ∈ fanoInc p, w l) =
            ∑ l : Fin 7, ((fanoLine l₀).filter (fun p => l ∈ fanoInc p)).card • w l := by
          calc (∑ p ∈ fanoLine l₀, ∑ l ∈ fanoInc p, w l)
              = ∑ p ∈ fanoLine l₀, ∑ l : Fin 7, if l ∈ fanoInc p then w l else 0 := by
                refine Finset.sum_congr rfl fun p _ => by
                  rw [← Finset.sum_filter]; congr 1; ext l; simp
            _ = ∑ l : Fin 7, ∑ p ∈ fanoLine l₀, if l ∈ fanoInc p then w l else 0 := Finset.sum_comm
            _ = ∑ l : Fin 7, ((fanoLine l₀).filter (fun p => l ∈ fanoInc p)).card • w l := by
                refine Finset.sum_congr rfl fun l _ => by
                  rw [← Finset.sum_filter, Finset.sum_const]
        rw [hSwap] at hSum0
        have hSimp : (∑ l : Fin 7, ((fanoLine l₀).filter (fun p => l ∈ fanoInc p)).card • w l) =
            (∑ l : Fin 7, w l) - w l₀ := by
          have hTerm : ∀ l : Fin 7,
              ((fanoLine l₀).filter (fun p => l ∈ fanoInc p)).card • w l =
                if l ≠ l₀ then w l else (0 : ZMod 3) := by
            intro l
            rw [fano_line_meet_card l₀ l]
            by_cases hEq : l = l₀
            · subst hEq; simp only [↓reduceIte, ne_eq, not_true_eq_false, nsmul_eq_mul]
              have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
              rw [h3, zero_mul]
            · simp [hEq]
          simp_rw [hTerm]
          have hSub := Finset.add_sum_erase (Finset.univ : Finset (Fin 7)) w (Finset.mem_univ l₀)
          have hErase : (∑ l : Fin 7, if l ≠ l₀ then w l else (0 : ZMod 3)) =
              ∑ l ∈ Finset.univ.erase l₀, w l := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext l; simp [Finset.mem_erase]) (fun _ _ => rfl)
          rw [hErase]
          exact eq_sub_of_add_eq' hSub
        rw [hSimp] at hSum0
        exact (sub_eq_zero.mp hSum0)
      · rintro ⟨c, rfl⟩ p
        rw [Finset.sum_const, fano_line_inc_card p, nsmul_eq_mul]
        have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [h3, zero_mul]
    simp only [Bool.false_eq_true, ↓reduceIte, hEqSet]
    have hInj : Function.Injective (fun c : ZMod 3 => fun _ : Fin 7 => c) :=
      fun _ _ h => congrFun h 0
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, ZMod.card 3]
    norm_num
  -- Part 3: World `true` has exact target `0` (summing all 7 equations gives `0 = 7 = 1` in `ZMod 3`)!
  have hTrueVal : evalFullTNK fanoInc (fanoWorldTensor K true) ∅ (fun l => (Finset.notMem_empty l.val l.2).elim) = 0 := by
    rw [hFullCount true]
    have hEmp : Finset.univ.filter (fun w : Fin 7 → ZMod 3 =>
        ∀ p : Fin 7, (∑ l ∈ fanoInc p, w l) = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hw
      have hSum7 : (∑ p : Fin 7, ∑ l ∈ fanoInc p, w l) = (7 : ZMod 3) := by
        calc (∑ p : Fin 7, ∑ l ∈ fanoInc p, w l)
            = ∑ _p : Fin 7, (1 : ZMod 3) := Finset.sum_congr rfl fun p _ => hw p
          _ = (7 : ZMod 3) := by simp
      have hSum0 : (∑ p : Fin 7, ∑ l ∈ fanoInc p, w l) = 0 := by
        calc (∑ p : Fin 7, ∑ l ∈ fanoInc p, w l)
            = ∑ p : Fin 7, ∑ l : Fin 7, if l ∈ fanoInc p then w l else 0 := by
              refine Finset.sum_congr rfl fun p _ => by
                rw [← Finset.sum_filter]; congr 1; ext l; simp
          _ = ∑ l : Fin 7, ∑ p : Fin 7, if l ∈ fanoInc p then w l else 0 := Finset.sum_comm
          _ = ∑ l : Fin 7, (fanoLine l).card • w l := by
              refine Finset.sum_congr rfl fun l _ => by
                rw [← Finset.sum_filter]
                have hF : Finset.univ.filter (fun p : Fin 7 => l ∈ fanoInc p) = fanoLine l := by
                  ext p; simp [fanoInc]
                rw [hF, Finset.sum_const]
          _ = 0 := Finset.sum_eq_zero fun l _ => by
              rw [fano_line_card l, nsmul_eq_mul]
              have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
              rw [h3, zero_mul]
      have h7ne0 : (7 : ZMod 3) ≠ 0 := by decide
      exact h7ne0 (hSum7.symm.trans hSum0)
    simp [hEmp]
  refine ⟨hPremEq, hFalseVal, hTrueVal, fun h3Ne => ?_⟩
  have hTwin : TwinLE K fanoInc fanoPremScopes 3 := by
    refine ⟨fun _ => ZMod 3, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => by rw [ZMod.card 3], fanoWorldTensor K false, fanoWorldTensor K true, hPremEq, ?_⟩
    intro hEq
    have hEq0 := congrFun hEq (fun l => (Finset.notMem_empty l.val l.2).elim)
    rw [hFalseVal, hTrueVal] at hEq0
    exact h3Ne hEq0
  exact ⟨hTwin, TwinLE.not_hyperTNEntailsK hTwin⟩

end PartDRP2AndFanoWitnesses

end Causality.TCPureTheta222AndIntegralNoGo
