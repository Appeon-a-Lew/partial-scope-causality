import Causality.TCPureTheta222AndIntegralNoGo
import Causality.TCFourArmCutoffAndTheta322Ranks

/-!
# Round 17a, Subfile 1A (Module #145): Universal Pure Fixed-Leg `GenInvTNEq` Compiler for Arbitrary-Arm One-Source Theta Networks (`Causality.R17.OneSourcePureCompiler`)

Formalizes `17a-pure-theta.md` for arbitrary arm count `m : ℕ`, one source mask
`I : Finset (Fin m)`, arbitrary observed midpoint singleton set `O : Finset (Fin m)`,
and arbitrary sink mask set `Sinks : Finset (Finset (Fin m))` on `thetaMArmInc m`:

1. **Source-cut local absorption & state-graph compiler:**
   - `oneSource_cutLegAbsorb`: on any `i ∈ I`, inserting `M_{i,s} M_{i,s}⁻` on the common
     source tensor `commonSourceExpr I false` preserves pure fixed-leg `GenInvTNEq`.
   - `oneSource_fire_genInvTNEq`: compiles every allowed firing edge `(s, st) → (!s, st')`
     along an observed sink mask `J ∈ Sinks` into pure fixed-leg `GenInvTNEq`.
   - `oneSource_pathReplay_genInvTNEq`: compiles any finite `CutPath` from `startState`
     to `endState` into pure fixed-leg `GenInvTNEq` between world-0 and world-1 full
     contractions.
2. **Disconnected-state width-`≤ 3` separating twin:**
   - `oneSource_disconnected_twin_le3`: when `endState` is unreachable from `startState`,
     constructs the explicit `0/1` basis realization (width `≤ 3`, targets `1 ≠ 0`), proving
     `TwinLE K (thetaMArmInc m) (oneSourceFixedPrem I Sinks O) 3` over EVERY field `K`
     (in particular `ℚ`, `ℝ`, `ℂ`), hence `¬ HyperTNEntailsK K`.
3. **Complete equivalence, universal pure compiler, 4-arm `16,543,368` corollary, & ADMG lift:**
   - `oneSource_entails_iff_reachable`, `oneSource_entails_to_genInvTNEq`,
     `oneSource_entailsK_iff_genInvTNEq`, `oneSource_fourArm_pure_all_16543368`,
     and `owned_eqOnly_of_oneSourceTheta`.
-/

set_option autoImplicit false

namespace Causality.R17.OneSourcePureCompiler

open scoped BigOperators
open Causality.TCGeneralTNGenInv
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCSyntacticCoreFieldSound
open Causality.TCSyntacticGraphSeparation
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCPureSyntaxAndCharPCycles
open Causality.TCAllCyclesPureSyntaxAndGuardRealization
open Causality.TCSharpDimJumpAndFieldSqrtNegOne
open Causality.TCPureTheta222AndIntegralNoGo
open Causality.TCFourArmCutoffAndTheta322Ranks

/-! ==========================================================================
## Section 1 — Premise Family, Boundary Helpers, & State-Graph Definitions
========================================================================== -/

/-- Observed midpoint singleton scope `{mArmSite i}` on `thetaMArmInc m`. -/
def midScope {m : ℕ} (i : Fin m) : Finset (Fin (m + 2)) :=
  {mArmSite i}

/-- Exact-boundary one-source premise family on `thetaMArmInc m` with source mask `I`,
observed midpoint singletons `O`, and sink masks `Sinks`.
Definitionally equal to `exactPremSet (thetaMArmInc m) (oneSourceFixedPrem I Sinks O)`. -/
def oneSourcePremM {m : ℕ} (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))) :
    Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool)) :=
  exactPremSet (thetaMArmInc m) (oneSourceFixedPrem I Sinks O)

private lemma zero_ne_one_m' {m : ℕ} : (0 : Fin (m + 2)) ≠ (1 : Fin (m + 2)) := by
  intro h; have hv := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_one' (m + 2), Nat.mod_eq_of_lt (show 1 < m + 2 by omega)] at hv
  omega

private lemma thetaMArmInc_hub_eq {m : ℕ} (side : Bool) :
    thetaMArmInc m (if side then 1 else 0) = Finset.univ.image (fun i : Fin m => (i, side)) := by
  ext ⟨i, b⟩
  cases side <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_thetaMArmInc_zero, mem_thetaMArmInc_one,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  · exact ⟨fun h => ⟨i, rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  · exact ⟨fun h => ⟨i, rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩

private lemma thetaMArmInc_zero_eq' (m : ℕ) :
    thetaMArmInc m 0 = Finset.univ.image (fun i : Fin m => (i, false)) := by
  simpa using thetaMArmInc_hub_eq (m := m) false

private lemma thetaMArmInc_one_eq' (m : ℕ) :
    thetaMArmInc m 1 = Finset.univ.image (fun i : Fin m => (i, true)) := by
  simpa using thetaMArmInc_hub_eq (m := m) true

private lemma thetaMArmInc_arm_eq' {m : ℕ} (i : Fin m) :
    thetaMArmInc m (mArmSite i) = armLegs i := by
  ext ⟨j, b⟩
  simp only [mem_thetaMArmInc_arm, armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b <;> simp

private lemma bdry_sourceScope {m : ℕ} (U : Finset (Fin m)) :
    boundaryLegs (thetaMArmInc m) (sourceScope U) = sourceBdry U := by
  ext ⟨i, b⟩; rw [mem_boundaryLegs_sourceScope]
  simp only [sourceBdry, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun h => ⟨i, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2.symm⟩

private lemma bdry_sinkScope {m : ℕ} (M : Finset (Fin m)) :
    boundaryLegs (thetaMArmInc m) (sinkScope M) = sinkBdry M := by
  ext ⟨i, b⟩; rw [mem_boundaryLegs_sinkScope]
  simp only [sinkBdry, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun h => ⟨i, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2.symm⟩

lemma sourceBdry_sub {m : ℕ} (U : Finset (Fin m)) :
    sourceBdry U ⊆ (sourceScope U).biUnion (thetaMArmInc m) := by
  rw [← bdry_sourceScope]; exact boundaryLegs_subset_biUnion _ _

lemma sinkBdry_sub {m : ℕ} (M : Finset (Fin m)) :
    sinkBdry M ⊆ (sinkScope M).biUnion (thetaMArmInc m) := by
  rw [← bdry_sinkScope]; exact boundaryLegs_subset_biUnion _ _

lemma sourceScope_mem_oneSourcePremM {m : ℕ} (I O : Finset (Fin m))
    (Sinks : Finset (Finset (Fin m))) :
    (sourceScope I, sourceBdry I) ∈ oneSourcePremM I O Sinks := by
  rw [← bdry_sourceScope]
  exact Finset.mem_image.mpr ⟨sourceScope I, by simp [oneSourceFixedPrem, sepHubPremM], rfl⟩

lemma sinkScope_mem_oneSourcePremM {m : ℕ} (I O : Finset (Fin m))
    (Sinks : Finset (Finset (Fin m))) {J : Finset (Fin m)} (hJ : J ∈ Sinks) :
    (sinkScope J, sinkBdry J) ∈ oneSourcePremM I O Sinks := by
  rw [← bdry_sinkScope]
  refine Finset.mem_image.mpr ⟨sinkScope J, ?_, rfl⟩
  simp only [oneSourceFixedPrem, sepHubPremM, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨J, hJ, rfl⟩)

lemma midScope_mem_oneSourcePremM {m : ℕ} (I O : Finset (Fin m))
    (Sinks : Finset (Finset (Fin m))) {i : Fin m} (hi : i ∈ O) :
    (midScope i, armLegs i) ∈ oneSourcePremM I O Sinks := by
  rw [show armLegs i = boundaryLegs (thetaMArmInc m) (midScope i) from (boundaryLegs_mArmSite i).symm]
  refine Finset.mem_image.mpr ⟨midScope i, ?_, rfl⟩
  simp only [oneSourceFixedPrem, sepHubPremM, midScope, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨i, hi, rfl⟩

/-- Number of labels on arm `i`: `1` on known arms `i ∈ O`, `3` (`b, x, a`) on included
unknown arms `i ∈ I \ O`, and `2` (`y₀, y₁`) on omitted unknown arms `i ∉ I ∪ O`. -/
def labelDim {m : ℕ} (I O : Finset (Fin m)) (i : Fin m) : ℕ :=
  if i ∈ O then 1 else if i ∈ I then 3 else 2

/-- Label alphabet for arm `i` in the finite one-source state graph. -/
abbrev ArmLabel {m : ℕ} (I O : Finset (Fin m)) (i : Fin m) : Type :=
  Fin (labelDim I O i)

/-- Vertex of the one-source state graph: sink world bit plus one label per arm. -/
abbrev CutState {m : ℕ} (I O : Finset (Fin m)) : Type :=
  Bool × (∀ i : Fin m, ArmLabel I O i)

/-- Starting vertex (world `0`, label `x` on `I \ O`, `y₀` on `¬(I ∪ O)`, unique on `O`). -/
def startState {m : ℕ} (I O : Finset (Fin m)) : CutState I O :=
  (false, fun i =>
    if hO : i ∈ O then ⟨0, by simp [labelDim, hO]⟩
    else if hI : i ∈ I then ⟨1, by simp [labelDim, hO, hI]⟩
    else ⟨0, by simp [labelDim, hO, hI]⟩)

/-- Ending vertex (world `1`, label `x` on `I \ O`, `y₁` on `¬(I ∪ O)`, unique on `O`). -/
def endState {m : ℕ} (I O : Finset (Fin m)) : CutState I O :=
  (true, fun i =>
    if hO : i ∈ O then ⟨0, by simp [labelDim, hO]⟩
    else ⟨1, by by_cases hI : i ∈ I <;> simp [labelDim, hO, hI]⟩)

/-- Undirected firing relation along a sink mask `J`: flips the sink world bit `0 ↔ 1`,
advances labels by `+1` on `J \ O` (`b → x`, `x → a`, `y₀ → y₁` in the `0 → 1` direction,
reversed in the `1 → 0` direction), and leaves all other arms fixed. -/
def CutFires {m : ℕ} (I O J : Finset (Fin m)) (v₁ v₂ : CutState I O) : Prop :=
  (v₁.1 = false ∧ v₂.1 = true ∧
    ∀ i : Fin m, (v₂.2 i).val = (v₁.2 i).val + if i ∈ J \ O then 1 else 0) ∨
  (v₁.1 = true ∧ v₂.1 = false ∧
    ∀ i : Fin m, (v₁.2 i).val = (v₂.2 i).val + if i ∈ J \ O then 1 else 0)

/-- One-step adjacency in the finite `CutState I O` graph induced by sink family `Sinks`. -/
def CutAdj {m : ℕ} (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (v₁ v₂ : CutState I O) : Prop :=
  ∃ J ∈ Sinks, CutFires I O J v₁ v₂

/-- Explicit finite typed walk in the `CutState I O` graph, recording each fired sink mask. -/
inductive CutPath {m : ℕ} (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))) :
    CutState I O → CutState I O → Type where
  | nil (v : CutState I O) : CutPath I O Sinks v v
  | cons {v₁ v₂ v₃ : CutState I O} (J : Finset (Fin m)) (hJ : J ∈ Sinks)
      (hFire : CutFires I O J v₁ v₂) (rest : CutPath I O Sinks v₂ v₃) :
      CutPath I O Sinks v₁ v₃

/-- Append a single firing edge to the end of a `CutPath`. -/
def CutPath.snoc {m : ℕ} {I O : Finset (Fin m)} {Sinks : Finset (Finset (Fin m))}
    {v₁ v₂ v₃ : CutState I O} (p : CutPath I O Sinks v₁ v₂)
    (J : Finset (Fin m)) (hJ : J ∈ Sinks) (hFire : CutFires I O J v₂ v₃) :
    CutPath I O Sinks v₁ v₃ :=
  match p with
  | .nil _ => .cons J hJ hFire (.nil v₃)
  | .cons J' hJ' hF' rest => .cons J' hJ' hF' (rest.snoc J hJ hFire)

/-- Reachability in the `CutState I O` graph. -/
def CutReachable {m : ℕ} (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (v₁ v₂ : CutState I O) : Prop :=
  Relation.ReflTransGen (CutAdj I O Sinks) v₁ v₂

lemma CutReachable.nonempty_cutPath {m : ℕ} {I O : Finset (Fin m)}
    {Sinks : Finset (Finset (Fin m))} {v₁ v₂ : CutState I O}
    (h : CutReachable I O Sinks v₁ v₂) :
    Nonempty (CutPath I O Sinks v₁ v₂) := by
  induction h with
  | refl => exact ⟨.nil _⟩
  | @tail _ _ _ hbc ih =>
    rcases ih with ⟨p⟩; rcases hbc with ⟨J, hJ, hFire⟩; exact ⟨p.snoc J hJ hFire⟩

lemma CutPath.toReachable {m : ℕ} {I O : Finset (Fin m)}
    {Sinks : Finset (Finset (Fin m))} {v₁ v₂ : CutState I O}
    (p : CutPath I O Sinks v₁ v₂) :
    CutReachable I O Sinks v₁ v₂ := by
  induction p with
  | nil _ => exact .refl
  | cons J hJ hFire _ ih => exact .head ⟨J, hJ, hFire⟩ ih

/-! ==========================================================================
## Section 2 — Syntactic `TNExpr` Compiler: `oneSource_cutLegAbsorb`,
##             `oneSource_fire_genInvTNEq`, & `oneSource_pathReplay_genInvTNEq`
========================================================================== -/

section PureCompiler

/-- Product of per-arm `ArmSpec` expressions over a list of arms `l : List (Fin m)`. -/
private def armProd {m : ℕ} (spec : Fin m → ArmSpec) :
    (l : List (Fin m)) → TNExpr (thetaMArmInc m) (l.toFinset.biUnion armLegs)
  | [] => .cast (by simp) .one
  | i :: l =>
      .cast (by ext v; simp [Finset.mem_biUnion])
        (.mul (armSpecExpr m i (spec i)) (armProd spec l))

private lemma armProd_congr {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    {spec₁ spec₂ : Fin m → ArmSpec} :
    ∀ (l : List (Fin m)),
      (∀ i ∈ l, GenInvTNEq (thetaMArmInc m) Prem
        (armSpecExpr m i (spec₁ i)) (armSpecExpr m i (spec₂ i))) →
      GenInvTNEq (thetaMArmInc m) Prem (armProd spec₁ l) (armProd spec₂ l)
  | [], _ => .refl _
  | a :: l, h =>
      .cast_congr _ (.mul_congr (h a (List.mem_cons_self ..))
        (armProd_congr l (fun x hx => h x (List.mem_cons_of_mem a hx))))

private lemma armProd_perm {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (spec : Fin m → ArmSpec) {l₁ l₂ : List (Fin m)} (hp : l₁.Perm l₂) :
    GenInvTNEq (thetaMArmInc m) Prem (armProd spec l₁)
      (.cast (by congr 1; ext a; simp [hp.mem_iff]) (armProd spec l₂)) := by
  induction hp with
  | nil => exact (GenInvTNEq.cast_rfl _).symm
  | @cons a l₁ l₂ hp ih =>
    have heq : l₁.toFinset.biUnion armLegs = l₂.toFinset.biUnion armLegs := by
      congr 1; ext x; simp [hp.mem_iff]
    dsimp only [armProd]
    exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr (.refl _) ih).trans
      (.mul_cast_right heq.symm (armSpecExpr m a (spec a)) _))).trans (.cast_cast _ _ _)).trans
      (GenInvTNEq.cast_cast _ _ _).symm
  | @swap b a l =>
    dsimp only [armProd]
    have h1 := GenInvTNEq.mul_cast_right (inc := thetaMArmInc m) (Prem := Prem)
      (show armLegs b ∪ l.toFinset.biUnion armLegs = (b :: l).toFinset.biUnion armLegs by
        ext v; simp [Finset.mem_biUnion])
      (armSpecExpr m a (spec a)) (.mul (armSpecExpr m b (spec b)) (armProd spec l))
    have h2 := GenInvTNEq.mul_swap_left (inc := thetaMArmInc m) (Prem := Prem)
      (armSpecExpr m a (spec a)) (armSpecExpr m b (spec b)) (armProd spec l)
    have h3 := GenInvTNEq.mul_cast_right (inc := thetaMArmInc m) (Prem := Prem)
      (show armLegs a ∪ l.toFinset.biUnion armLegs = (a :: l).toFinset.biUnion armLegs by
        ext v; simp [Finset.mem_biUnion])
      (armSpecExpr m b (spec b)) (.mul (armSpecExpr m a (spec a)) (armProd spec l))
    exact ((GenInvTNEq.cast_congr _ (h1.trans ((GenInvTNEq.cast_congr _
      (h2.trans (.cast_congr _ (GenInvTNEq.cast_move_right _ h3.symm)))).trans
      ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))))).trans
      (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm
  | @trans _ _ _ _ _ ih₁ ih₂ =>
    exact ih₁.trans ((GenInvTNEq.cast_congr _ ih₂).trans (.cast_cast _ _ _))

private lemma armProd_append {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (spec : Fin m → ArmSpec) (l₁ l₂ : List (Fin m)) :
    GenInvTNEq (thetaMArmInc m) Prem (armProd spec (l₁ ++ l₂))
      (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
        (.mul (armProd spec l₁) (armProd spec l₂))) := by
  induction l₁ with
  | nil =>
    dsimp only [List.nil_append, armProd]
    have hEmp : (∅ : Finset (Fin m × Bool)) = ([] : List (Fin m)).toFinset.biUnion armLegs := by simp
    have h1 : GenInvTNEq (thetaMArmInc m) Prem (.mul (.cast hEmp .one) (armProd spec l₂))
        (.cast (show l₂.toFinset.biUnion armLegs =
            ([] : List (Fin m)).toFinset.biUnion armLegs ∪ l₂.toFinset.biUnion armLegs by simp)
          (armProd spec l₂)) :=
      (GenInvTNEq.mul_cast_left hEmp .one (armProd spec l₂)).trans
        ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_comm .one _).trans
          ((GenInvTNEq.cast_congr _ (.mul_one _)).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
    exact (((GenInvTNEq.cast_congr _ h1).trans (.cast_cast _ _ _)).trans (.cast_rfl _)).symm
  | cons a es ih =>
    dsimp only [List.cons_append, armProd]
    have h1 := (GenInvTNEq.mul_congr (.refl (armSpecExpr m a (spec a))) ih).trans
      (.mul_cast_right _ (armSpecExpr m a (spec a)) _)
    have h3 := GenInvTNEq.mul_cast_left (inc := thetaMArmInc m) (Prem := Prem)
      (show armLegs a ∪ es.toFinset.biUnion armLegs = (a :: es).toFinset.biUnion armLegs by
        ext v; simp [Finset.mem_biUnion])
      (.mul (armSpecExpr m a (spec a)) (armProd spec es)) (armProd spec l₂)
    exact ((GenInvTNEq.cast_congr _ (h1.trans (.cast_congr _ (.mul_assoc_symm _ _ _)))).trans
      ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
      (((GenInvTNEq.cast_congr _ h3).trans (.cast_cast _ _ _)).symm)

private lemma armProd_plain_eq_listProd {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))} (b : Bool) :
    ∀ (l : List (Fin m)),
      GenInvTNEq (thetaMArmInc m) Prem (armProd (fun _ => .plain b) l)
        (.cast (by
          ext v; simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
          exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hv⟩ => ⟨i, hi, (thetaMArmInc_arm_eq' i) ▸ hv⟩,
                 fun ⟨i, hi, hv⟩ => ⟨mArmSite i, ⟨i, hi, rfl⟩, (thetaMArmInc_arm_eq' i).symm ▸ hv⟩⟩)
          (listProdExpr (thetaMArmInc m) b (l.map mArmSite)))
  | [] => by dsimp only [armProd, List.map_nil, listProdExpr]; exact (GenInvTNEq.cast_cast _ _ _).symm
  | a :: es => by
      dsimp only [armProd, List.map_cons, listProdExpr, armSpecExpr, armExpr]
      have h1 := (GenInvTNEq.mul_congr (.refl (.cast (thetaMArmInc_arm_eq' a) (.factor (mArmSite a) b)))
        (armProd_plain_eq_listProd (Prem := Prem) b es)).trans (.mul_cast_right _ _ _)
      have h2 := GenInvTNEq.mul_cast_left (inc := thetaMArmInc m) (Prem := Prem)
        (thetaMArmInc_arm_eq' a) (.factor (mArmSite a) b) (listProdExpr (thetaMArmInc m) b (es.map mArmSite))
      exact ((GenInvTNEq.cast_congr _ (h1.trans (.cast_congr _ h2))).trans
        ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans
        (GenInvTNEq.cast_cast _ _ _).symm

private lemma axisDecorExpr_self' {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))} (i : Fin m) (c : Bool) :
    GenInvTNEq (thetaMArmInc m) Prem (axisDecorExpr m i c c c) (armExpr m i c) := by
  unfold axisDecorExpr
  exact (GenInvTNEq.cast_congr _ (.genInv_self _ _)).trans (.cast_inv _ _)

/-- Full scalar contraction expression on `thetaMArmInc m` with source color `s`, sink color `w`,
and per-arm specification `spec`. -/
noncomputable def cutStateExpr (m : ℕ) (s w : Bool) (spec : Fin m → ArmSpec) :
    TNExpr (thetaMArmInc m) ∅ :=
  .cast (by ext l; simp)
    (.sumOut (Finset.univ : Finset (Fin m × Bool))
      (.mul (.factor 0 s) (.mul (.factor 1 w) (armProd spec (List.finRange m)))))

/-- Per-arm `ArmSpec` assigned to a label tuple `st : ∀ i, ArmLabel I O i`. -/
def cutArmSpec {m : ℕ} (I O : Finset (Fin m)) (st : ∀ i : Fin m, ArmLabel I O i) (i : Fin m) :
    ArmSpec :=
  if i ∈ O then .plain false
  else if i ∈ I then
    match (st i).val with
    | 0 => .decor false true false
    | 1 => .plain false
    | _ => .decor false false true
  else
    .plain (decide ((st i).val = 1))

/-- Full scalar `TNExpr` evaluating a vertex `v : CutState I O` over the common source `K₀`. -/
noncomputable def evalCutState {m : ℕ} (I O : Finset (Fin m)) (v : CutState I O) :
    TNExpr (thetaMArmInc m) ∅ :=
  cutStateExpr m false v.1 (cutArmSpec I O v.2)

private lemma cutStateExpr_congr {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    {s w : Bool} {spec₁ spec₂ : Fin m → ArmSpec}
    (h : ∀ i : Fin m, GenInvTNEq (thetaMArmInc m) Prem
      (armSpecExpr m i (spec₁ i)) (armSpecExpr m i (spec₂ i))) :
    GenInvTNEq (thetaMArmInc m) Prem (cutStateExpr m s w spec₁) (cutStateExpr m s w spec₂) :=
  .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
    (armProd_congr _ (fun i _ => h i)))))

private lemma cutStateExpr_plain_eq_fullExpr {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))} (b : Bool) :
    GenInvTNEq (thetaMArmInc m) Prem
      (cutStateExpr m b b (fun _ => .plain b)) (fullExpr (thetaMArmInc m) b) := by
  have hListPerm : ((0 : Fin (m + 2)) :: (1 : Fin (m + 2)) :: (List.finRange m).map mArmSite).Perm
      (Finset.univ : Finset (Fin (m + 2))).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun e => ?_
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, (List.nodup_finRange m).map mArmSite_injective⟩
      · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        exact ⟨zero_ne_one_m', fun i _ h => mArmSite_ne_zero i h⟩
      · simp only [List.mem_map, not_exists, not_and]; exact fun i _ h => mArmSite_ne_one i h
    · simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and, Finset.mem_toList,
        Finset.mem_univ, iff_true]
      rcases thetaMArm_site_cases e with rfl | rfl | ⟨i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
  have s2 := (GenInvTNEq.mul_congr (.refl (.factor 0 b))
      ((GenInvTNEq.mul_congr (.refl (.factor 1 b)) (armProd_plain_eq_listProd (Prem := Prem) b (List.finRange m))).trans
        (.mul_cast_right _ _ _))).trans (.mul_cast_right _ _ _)
  have s3 : GenInvTNEq (thetaMArmInc m) Prem
      (.mul (.factor 0 b) (.mul (.factor 1 b) (listProdExpr (thetaMArmInc m) b ((List.finRange m).map mArmSite))))
      (.cast (by ext v; simp [Finset.mem_biUnion])
        (listProdExpr (thetaMArmInc m) b (0 :: 1 :: (List.finRange m).map mArmSite))) := by
    dsimp only [listProdExpr]
    exact (GenInvTNEq.cast_move_right _ (GenInvTNEq.mul_cast_right
      (show thetaMArmInc m 1 ∪ ((List.finRange m).map mArmSite).toFinset.biUnion (thetaMArmInc m) =
          (1 :: (List.finRange m).map mArmSite).toFinset.biUnion (thetaMArmInc m) by
        ext v; simp [Finset.mem_biUnion])
      (.factor 0 b) (.mul (.factor 1 b) _)).symm).trans (GenInvTNEq.cast_cast _ _ _).symm
  have hProd : GenInvTNEq (thetaMArmInc m) Prem
      (.mul (.factor 0 b) (.mul (.factor 1 b) (armProd (fun _ => .plain b) (List.finRange m))))
      (.cast (by
        ext ⟨i, c⟩
        simp only [Finset.mem_union, thetaMArmInc_zero_eq', thetaMArmInc_one_eq',
          Finset.mem_biUnion, List.mem_toFinset, List.mem_finRange,
          true_and, armLegs, Finset.mem_image, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        cases c
        · exact ⟨fun _ => Or.inl ⟨i, rfl, rfl⟩, fun _ => ⟨0, (mem_thetaMArmInc_zero m _).mpr rfl⟩⟩
        · exact ⟨fun _ => Or.inr (Or.inl ⟨i, rfl, rfl⟩), fun _ => ⟨1, (mem_thetaMArmInc_one m _).mpr rfl⟩⟩)
        (finsetProdExpr (thetaMArmInc m) Finset.univ b)) := by
    unfold finsetProdExpr
    exact (s2.trans ((GenInvTNEq.cast_congr _ s3).trans (.cast_cast _ _ _))).trans
      (((GenInvTNEq.cast_congr _ (GenInvTNEq.listProdExpr_perm b hListPerm)).trans
        (.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _).symm)
  unfold cutStateExpr fullExpr subExpr
  have hUnivLegs : (Finset.univ : Finset (Fin (m + 2))).biUnion (thetaMArmInc m) \ ∅ = Finset.univ := by
    ext l; simp only [Finset.sdiff_empty, Finset.mem_univ, iff_true]; exact thetaMArmInc_active m l
  exact ((GenInvTNEq.cast_congr _ (.sumOut_congr _ hProd)).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
    (sumOut_cast_set hUnivLegs.symm _ _ _)

/-- The common source tensor `K_s = subExpr (sourceScope I) (sourceBdry I) s`. -/
noncomputable def commonSourceExpr {m : ℕ} (I : Finset (Fin m)) (s : Bool) :
    TNExpr (thetaMArmInc m) (sourceBdry I) :=
  subExpr (thetaMArmInc m) (sourceScope I) (sourceBdry I) (sourceBdry_sub I) s

/-- Single-leg generalized-inverse lift `M_{i,k} M_{i,j}⁻` applied on leg `(i, true)` of a
source-cut tensor `e : TNExpr (thetaMArmInc m) (sourceBdry I)` (`i ∈ I`). -/
def cutLegLift {m : ℕ} (I : Finset (Fin m)) (i : Fin m) (hi : i ∈ I) (j k : Bool)
    (e : TNExpr (thetaMArmInc m) (sourceBdry I)) :
    TNExpr (thetaMArmInc m) (sourceBdry I) :=
  leftDecorNest I (fun _ => j) (fun _ => k) [i]
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hi) e

/-! ### Unified Hub-Block Helpers (Shared Between Source and Sink) -/

private def hubSite {m : ℕ} (side : Bool) : Fin (m + 2) := if side then 1 else 0
private def hubScope {m : ℕ} (side : Bool) (S : Finset (Fin m)) : Finset (Fin (m + 2)) :=
  insert (hubSite side) (S.image mArmSite)
private def hubBdry {m : ℕ} (side : Bool) (S : Finset (Fin m)) : Finset (Fin m × Bool) :=
  if side then sinkBdry S else sourceBdry S

private lemma hubBlock_legs {m : ℕ} (side : Bool) (S : Finset (Fin m)) :
    (thetaMArmInc m (hubSite side) ∪ S.toList.toFinset.biUnion armLegs) \
      S.image (fun i => (i, side)) = hubBdry side S := by
  ext ⟨i, b⟩
  cases side <;>
    simp only [hubSite, hubBdry, Bool.false_eq_true, ↓reduceIte, thetaMArmInc_zero_eq',
      thetaMArmInc_one_eq', Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, sinkBdry] <;>
    cases b <;> by_cases hi : i ∈ S <;> simp [hi]

private lemma hubScope_sdiff_bdry {m : ℕ} (side : Bool) (S : Finset (Fin m)) :
    (hubScope side S).biUnion (thetaMArmInc m) \ hubBdry side S = S.image (fun i => (i, side)) := by
  ext ⟨i, b⟩
  cases side
  · have hB : (i, b) ∈ hubBdry false S ↔ b = decide (i ∈ S) := by
      simp only [hubBdry, Bool.false_eq_true, ↓reduceIte, sourceBdry, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2.symm, fun h => ⟨i, rfl, h.symm⟩⟩
    simp only [Finset.mem_sdiff, hB, Finset.mem_biUnion, hubScope, hubSite, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
    cases b <;> by_cases hi : i ∈ S
    · constructor
      · intro _; exact ⟨i, hi, rfl, rfl⟩
      · intro _; refine ⟨⟨0, Or.inl rfl, (mem_thetaMArmInc_zero m _).mpr rfl⟩, ?_⟩; simp [hi]
    · constructor
      · rintro ⟨_, hne⟩; exact absurd (by simp [hi]) hne
      · rintro ⟨j, hj, rfl, _⟩; exact absurd hj hi
    · constructor
      · rintro ⟨_, hne⟩; exact absurd (by simp [hi]) hne
      · rintro ⟨_, _, _, hF⟩; cases hF
    · constructor
      · rintro ⟨⟨e, rfl | ⟨j, hj, rfl⟩, hle⟩, _⟩
        · exact absurd ((mem_thetaMArmInc_zero m (i, true)).mp hle) (by simp)
        · have hji : i = j := (mem_thetaMArmInc_arm j (i, true)).mp hle
          exact absurd (hji ▸ hj) hi
      · rintro ⟨_, _, _, hF⟩; cases hF
  · have hB : (i, b) ∈ hubBdry true S ↔ b = decide (i ∉ S) := by
      simp only [hubBdry, ↓reduceIte, sinkBdry, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2.symm, fun h => ⟨i, rfl, h.symm⟩⟩
    simp only [Finset.mem_sdiff, hB, Finset.mem_biUnion, hubScope, hubSite, ↓reduceIte,
      Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
    cases b <;> by_cases hi : i ∈ S
    · constructor
      · rintro ⟨_, hne⟩; exact absurd (by simp [hi]) hne
      · rintro ⟨_, _, _, hF⟩; cases hF
    · constructor
      · rintro ⟨⟨e, rfl | ⟨j, hj, rfl⟩, hle⟩, _⟩
        · exact absurd ((mem_thetaMArmInc_one m (i, false)).mp hle) (by simp)
        · have hji : i = j := (mem_thetaMArmInc_arm j (i, false)).mp hle
          exact absurd (hji ▸ hj) hi
      · rintro ⟨_, _, _, hF⟩; cases hF
    · constructor
      · intro _; exact ⟨i, hi, rfl, rfl⟩
      · intro _; refine ⟨⟨1, Or.inl rfl, (mem_thetaMArmInc_one m _).mpr rfl⟩, ?_⟩; simp [hi]
    · constructor
      · rintro ⟨_, hne⟩; exact absurd (by simp [hi]) hne
      · rintro ⟨j, hj, rfl, _⟩; exact absurd hj hi

private noncomputable def hubBlock {m : ℕ} (side : Bool) (S : Finset (Fin m)) (c : Bool)
    (sp : Fin m → ArmSpec) : TNExpr (thetaMArmInc m) (hubBdry side S) :=
  .cast (hubBlock_legs side S)
    (.sumOut (S.image (fun i => (i, side))) (.mul (.factor (hubSite side) c) (armProd sp S.toList)))

/-- Unified base case (`ds = []`) for both source (`side = false`) and sink (`side = true`). -/
private lemma hubBlock_of_subExpr {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (side : Bool) (S : Finset (Fin m)) (hSub : hubBdry side S ⊆ (hubScope side S).biUnion (thetaMArmInc m))
    (c : Bool) (sp : Fin m → ArmSpec) (hPlain : ∀ i ∈ S, sp i = .plain c) :
    GenInvTNEq (thetaMArmInc m) Prem
      (subExpr (thetaMArmInc m) (hubScope side S) (hubBdry side S) hSub c)
      (hubBlock side S c sp) := by
  unfold subExpr hubBlock
  have hSiteNe : ∀ i : Fin m, mArmSite i ≠ hubSite side := by
    intro i; cases side
    · exact mArmSite_ne_zero i
    · exact mArmSite_ne_one i
  have hPerm : (hubScope side S).toList.Perm (hubSite side :: S.toList.map mArmSite) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun e => ?_
    · rw [List.nodup_cons]
      exact ⟨by simp [hSiteNe], (Finset.nodup_toList S).map mArmSite_injective⟩
    · simp only [Finset.mem_toList, hubScope, Finset.mem_insert, Finset.mem_image,
        List.mem_cons, List.mem_map]
  have hArm : GenInvTNEq (thetaMArmInc m) Prem (armProd sp S.toList)
      (.cast (by
        ext v; simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, List.mem_map]
        exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hv⟩ => ⟨i, hi, (thetaMArmInc_arm_eq' i) ▸ hv⟩,
               fun ⟨i, hi, hv⟩ => ⟨mArmSite i, ⟨i, hi, rfl⟩, (thetaMArmInc_arm_eq' i).symm ▸ hv⟩⟩)
        (listProdExpr (thetaMArmInc m) c (S.toList.map mArmSite))) :=
    (armProd_congr S.toList (fun i hi => by rw [hPlain i (Finset.mem_toList.mp hi)]; exact .refl _)).trans
      (armProd_plain_eq_listProd c S.toList)
  have hFP : GenInvTNEq (thetaMArmInc m) Prem
      (finsetProdExpr (thetaMArmInc m) (hubScope side S) c)
      (.cast (by
        ext v; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList,
          hubScope, Finset.mem_insert, Finset.mem_image]
        exact ⟨fun h => h.elim (fun h0 => ⟨hubSite side, Or.inl rfl, h0⟩)
                (fun ⟨i, hi, hv⟩ => ⟨mArmSite i, Or.inr ⟨i, hi, rfl⟩, (thetaMArmInc_arm_eq' i).symm ▸ hv⟩),
               fun ⟨_, h, hv⟩ => h.elim (fun h0 => Or.inl (h0 ▸ hv))
                (fun ⟨i, hi, h1⟩ => Or.inr ⟨i, hi, (thetaMArmInc_arm_eq' i) ▸ (h1 ▸ hv)⟩)⟩)
        (.mul (.factor (hubSite side) c) (armProd sp S.toList))) := by
    unfold finsetProdExpr
    have p2 : GenInvTNEq (thetaMArmInc m) Prem (.mul (.factor (hubSite side) c) (armProd sp S.toList))
        (.cast (by
          ext v; simp only [List.toFinset_cons, Finset.biUnion_insert, Finset.mem_union,
            Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
          exact ⟨fun h => h.elim Or.inl (fun ⟨_, ⟨i, hi, rfl⟩, hv⟩ => Or.inr ⟨i, hi, (thetaMArmInc_arm_eq' i) ▸ hv⟩),
                 fun h => h.elim Or.inl (fun ⟨i, hi, hv⟩ => Or.inr ⟨mArmSite i, ⟨i, hi, rfl⟩, (thetaMArmInc_arm_eq' i).symm ▸ hv⟩)⟩)
          (listProdExpr (thetaMArmInc m) c (hubSite side :: S.toList.map mArmSite))) := by
      dsimp only [listProdExpr]
      exact ((GenInvTNEq.mul_congr (.refl _) hArm).trans (.mul_cast_right _ _ _)).trans
        (GenInvTNEq.cast_cast _ _ _).symm
    exact ((GenInvTNEq.cast_congr _ (GenInvTNEq.listProdExpr_perm c hPerm)).trans (.cast_cast _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ p2.symm)).trans (.cast_cast _ _ _))
  exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hFP).trans (.sumOut_cast _ _ _))).trans
    (.cast_cast _ _ _)).trans (sumOut_cast_set (hubScope_sdiff_bdry side S) _ _ _)

private lemma hubFactor_legs {m : ℕ} (side : Bool) (S : Finset (Fin m)) (i : Fin m) (hiS : i ∈ S) :
    ((thetaMArmInc m (hubSite side) ∪ (S.erase i).toList.toFinset.biUnion armLegs) \
      (S.erase i).image (fun x => (x, side)) ∪ armLegs i) \ {(i, side)} = hubBdry side S := by
  ext ⟨x, b⟩
  cases side <;>
    simp only [hubSite, hubBdry, Bool.false_eq_true, ↓reduceIte, thetaMArmInc_zero_eq',
      thetaMArmInc_one_eq', Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, sinkBdry, Finset.mem_erase] <;>
    cases b <;> by_cases hx : x ∈ S <;> by_cases hxi : x = i <;> simp [hx, hxi, hiS]

/-- Unified single-arm extraction from `hubBlock side S c sp` (putting `armSpecExpr m i (sp i)`
on the right, matching `leftPull`; `rightPull` simply applies `mul_comm`!). -/
private lemma hubBlock_factor_arm {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (side : Bool) (S : Finset (Fin m)) (i : Fin m) (hiS : i ∈ S) (c : Bool)
    (sp sp0 : Fin m → ArmSpec) (hAgree : ∀ x ∈ S.erase i, sp x = sp0 x) :
    GenInvTNEq (thetaMArmInc m) Prem (hubBlock side S c sp)
      (.cast (hubFactor_legs side S i hiS)
        (.sumOut {(i, side)}
          (.mul (.sumOut ((S.erase i).image (fun x => (x, side)))
              (.mul (.factor (hubSite side) c) (armProd sp0 (S.erase i).toList)))
            (armSpecExpr m i (sp i))))) := by
  let S' := S.erase i
  let Wrest : Finset (Fin m × Bool) := S'.image (fun x => (x, side))
  let Wi : Finset (Fin m × Bool) := {(i, side)}
  have hWunion : Wrest ∪ Wi = S.image (fun x => (x, side)) := by
    ext ⟨x, b⟩
    simp only [Wrest, Wi, S', Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨y, ⟨_, hyS⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨y, hyS, rfl, rfl⟩
      · exact ⟨x, hiS, rfl, rfl⟩
    · rintro ⟨y, hyS, rfl, rfl⟩
      by_cases hyi : y = i
      · subst hyi; exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨y, ⟨hyi, hyS⟩, rfl, rfl⟩
  have hPermS : S.toList.Perm (S'.toList ++ [i]) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList S) ?_).mpr fun x => ?_
    · rw [List.nodup_append]
      refine ⟨Finset.nodup_toList S', List.nodup_singleton i, fun a ha b hb hEq => ?_⟩
      rw [List.mem_singleton.mp hb] at hEq
      exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 hEq
    · simp only [Finset.mem_toList, List.mem_append, List.mem_singleton, S', Finset.mem_erase]
      by_cases hxi : x = i
      · subst hxi; simp [hiS]
      · simp [hxi]
  have hDisjArm : Disjoint (armLegs i) Wrest := by
    rw [Finset.disjoint_left]; intro l hl hw
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
    simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hl
    rcases hl with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> exact hxi hEq
  have pSing : GenInvTNEq (thetaMArmInc m) Prem (armProd sp [i]) (.cast (by simp) (armSpecExpr m i (sp i))) := by
    dsimp only [armProd]
    exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right _ _ _).trans (.cast_congr _ (.mul_one _)))).trans
      ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
  have pCong : GenInvTNEq (thetaMArmInc m) Prem (armProd sp S'.toList) (armProd sp0 S'.toList) :=
    armProd_congr S'.toList (fun x hx => by rw [hAgree x (Finset.mem_toList.mp hx)]; exact .refl _)
  have q1 := ((armProd_perm sp hPermS).trans ((GenInvTNEq.cast_congr _ (armProd_append sp S'.toList [i])).trans
    (.cast_cast _ _ _))).trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr pCong pSing).trans
    (.mul_cast_right _ _ _))).trans (.cast_cast _ _ _))
  have pProd : GenInvTNEq (thetaMArmInc m) Prem
      (.mul (.factor (hubSite side) c) (armProd sp S.toList))
      (.cast (by
        ext v; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, S', Finset.mem_erase]
        constructor
        · rintro ((hv0 | ⟨x, ⟨_, hxS⟩, hvx⟩) | hvi)
          · exact Or.inl hv0
          · exact Or.inr ⟨x, hxS, hvx⟩
          · exact Or.inr ⟨i, hiS, hvi⟩
        · rintro (hv0 | ⟨x, hxS, hvx⟩)
          · exact Or.inl (Or.inl hv0)
          · by_cases hxi : x = i
            · subst hxi; exact Or.inr hvx
            · exact Or.inl (Or.inr ⟨x, ⟨hxi, hxS⟩, hvx⟩))
        (.mul (.mul (.factor (hubSite side) c) (armProd sp0 S'.toList)) (armSpecExpr m i (sp i)))) :=
    ((GenInvTNEq.mul_congr (.refl _) q1).trans (.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (.mul_assoc_symm _ _ _)).trans (.cast_cast _ _ _))
  have s3 := GenInvTNEq.sumOut_split (inc := thetaMArmInc m) (Prem := Prem) Wrest Wi
    (.mul (.mul (.factor (hubSite side) c) (armProd sp0 S'.toList)) (armSpecExpr m i (sp i)))
  have s5 := (GenInvTNEq.sumOut_congr Wi
    (GenInvTNEq.sumOut_mul_pull_right (inc := thetaMArmInc m) (Prem := Prem) Wrest hDisjArm
      (.mul (.factor (hubSite side) c) (armProd sp0 S'.toList)) (armSpecExpr m i (sp i)))).trans
    (.sumOut_cast _ Wi _)
  have hCastW : (((thetaMArmInc m (hubSite side) ∪ S'.toList.toFinset.biUnion armLegs) ∪ armLegs i) \
      (Wrest ∪ Wi)) = hubBdry side S := by
    rw [hWunion]; ext ⟨x, b⟩
    cases side <;>
      simp only [hubSite, hubBdry, Bool.false_eq_true, ↓reduceIte, thetaMArmInc_zero_eq',
        thetaMArmInc_one_eq', Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
        List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, sinkBdry, S', Finset.mem_erase] <;>
      cases b <;> by_cases hx : x ∈ S <;> by_cases hxi : x = i <;> simp [hx, hxi, hiS]
  unfold hubBlock
  exact ((GenInvTNEq.cast_congr _ (.sumOut_congr _ pProd)).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
    ((sumOut_cast_set hWunion.symm _ hCastW _).trans ((GenInvTNEq.cast_congr hCastW
      (s3.trans ((GenInvTNEq.cast_congr _ s5).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))

private lemma leftDecorNest_congr' {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (j k : Fin m → Bool) :
    ∀ (ds : List (Fin m)) (hMem : ∀ i ∈ ds, i ∈ U)
      {e₁ e₂ : TNExpr (thetaMArmInc m) (sourceBdry U)},
      GenInvTNEq (thetaMArmInc m) Prem e₁ e₂ →
      GenInvTNEq (thetaMArmInc m) Prem (leftDecorNest U j k ds hMem e₁)
        (leftDecorNest U j k ds hMem e₂)
  | [], _, _, _, h => h
  | _ :: rest, _, _, _, h =>
      .cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ (leftDecorNest_congr' U j k rest _ h)) (.refl _) (.refl _))

private lemma rightDecorNest_congr' {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (M : Finset (Fin m)) (s j : Fin m → Bool) :
    ∀ (ds : List (Fin m)) (hMem : ∀ i ∈ ds, i ∈ M)
      {e₁ e₂ : TNExpr (thetaMArmInc m) (sinkBdry M)},
      GenInvTNEq (thetaMArmInc m) Prem e₁ e₂ →
      GenInvTNEq (thetaMArmInc m) Prem (rightDecorNest M s j ds hMem e₁)
        (rightDecorNest M s j ds hMem e₂)
  | [], _, _, _, h => h
  | _ :: rest, _, _, _, h =>
      .cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) (.cast_congr _ (rightDecorNest_congr' M s j rest _ h)))

private lemma hubRest_disj_other {m : ℕ} (side : Bool) (S : Finset (Fin m)) (i : Fin m) :
    Disjoint ((thetaMArmInc m (hubSite side) ∪ (S.erase i).toList.toFinset.biUnion armLegs) \
      (S.erase i).image (fun x => (x, side))) {(i, !side)} := by
  rw [Finset.disjoint_singleton_right]; intro hmem
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hmem).1 with hHub | hRest
  · rw [hubSite, thetaMArmInc_hub_eq side] at hHub
    rcases Finset.mem_image.mp hHub with ⟨_, _, hEq⟩
    have := congrArg Prod.snd hEq; cases side <;> cases this
  · rcases Finset.mem_biUnion.mp hRest with ⟨x, hx, hxi⟩
    have hne : x ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hx))).1
    simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxi
    rcases hxi with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> exact hne hEq.symm

private lemma cutLeftPull {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (s : Bool) (j k : Fin m → Bool) :
    ∀ (ds : List (Fin m)), ds.Nodup → (hMem : ∀ i ∈ ds, i ∈ U) →
      GenInvTNEq (thetaMArmInc m) Prem
        (leftDecorNest U j k ds hMem (commonSourceExpr U s))
        (hubBlock false U s (leftArmSpec ds s j k))
  | [], _, _ => hubBlock_of_subExpr false U (sourceBdry_sub U) s (leftArmSpec [] s j k) (fun _ _ => by simp [leftArmSpec])
  | i :: rest, hnd, hMem => by
      rw [List.nodup_cons] at hnd
      have hiU : i ∈ U := hMem i (List.mem_cons_self ..)
      have ih := cutLeftPull (Prem := Prem) U s j k rest hnd.2 (fun x hx => hMem x (List.mem_cons_of_mem i hx))
      have hBdrySplit : sourceBdry U = (sourceBdry U \ {(i, true)}) ∪ {(i, true)} := by
        ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hl : l = (i, true)
        · subst hl; simp [sourceBdry, hiU]
        · simp [hl]
      have hArmEq : armLegs i = ({(i, false)} : Finset (Fin m × Bool)) ∪ {(i, true)} := by ext l; simp [armLegs]
      have hInner : GenInvTNEq (thetaMArmInc m) Prem
          (leftDecorNest U j k (i :: rest) hMem (commonSourceExpr U s))
          (.cast hBdrySplit.symm
            (.genInvContr (R := {(i, false)}) (C := {(i, true)})
              (S₁ := sourceBdry U \ {(i, true)}) (S₂ := {(i, true)})
              (by simp) (by simp) (by simp) (by simp)
              (.cast hBdrySplit (hubBlock false U s (leftArmSpec rest s j k)))
              (.cast hArmEq (armExpr m i (j i))) (.cast hArmEq (armExpr m i (k i))))) :=
        .cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ ih) (.refl _) (.refl _))
      let uExpr := TNExpr.sumOut ((U.erase i).image (fun x => (x, false)))
        (.mul (.factor (inc := thetaMArmInc m) 0 s) (armProd (leftArmSpec rest s j k) (U.erase i).toList))
      have hF1 := hubBlock_factor_arm (Prem := Prem) false U i hiU s (leftArmSpec rest s j k) (leftArmSpec rest s j k) (fun _ _ => rfl)
      have hF2 := hubBlock_factor_arm (Prem := Prem) false U i hiU s (leftArmSpec (i :: rest) s j k) (leftArmSpec rest s j k)
        (fun x hx => by simp [leftArmSpec, (Finset.mem_erase.mp hx).1])
      dsimp only [hubSite, hubBdry, Bool.false_eq_true, ↓reduceIte] at hF1 hF2
      have hiSpec1 : leftArmSpec rest s j k i = .plain s := by simp [leftArmSpec, hnd.1]
      have hiSpec2 : leftArmSpec (i :: rest) s j k i = .decor s (j i) (k i) := by simp [leftArmSpec]
      have hUDisjC := hubRest_disj_other false U i
      have hS1Eq : (((thetaMArmInc m 0 ∪ (U.erase i).toList.toFinset.biUnion armLegs) \
          (U.erase i).image (fun x => (x, false))) ∪ {(i, false)}) \ {(i, false)} =
          sourceBdry U \ {(i, true)} := by
        ext ⟨x, b⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_zero_eq',
          Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sourceBdry, Finset.mem_erase]
        cases b <;> by_cases hx : x ∈ U <;> by_cases hxi : x = i <;> simp [hx, hxi, hiU]
      have hBridge : GenInvTNEq (thetaMArmInc m) Prem (S := sourceBdry U)
          (.cast (hubFactor_legs false U i hiU) (.sumOut {(i, false)} (.mul uExpr (axisDecorExpr m i s (j i) (k i)))))
          (.cast hBdrySplit.symm
            (.genInvContr (R := {(i, false)}) (C := {(i, true)})
              (S₁ := sourceBdry U \ {(i, true)}) (S₂ := {(i, true)})
              (by simp) (by simp) (by simp) (by simp)
              (.cast hBdrySplit (hubBlock false U s (leftArmSpec rest s j k)))
              (.cast hArmEq (armExpr m i (j i))) (.cast hArmEq (armExpr m i (k i))))) := by
        unfold axisDecorExpr
        have hMulL := GenInvTNEq.genInv_mul_left (inc := thetaMArmInc m) (Prem := Prem)
          (R := {(i, false)}) (C := {(i, true)}) (S₁ := {(i, false)}) (S₂ := {(i, true)})
          (by simp) (by simp) (by simp) (by simp) hUDisjC hUDisjC
          uExpr (.cast hArmEq (armExpr m i s)) (.cast hArmEq (armExpr m i (j i))) (.cast hArmEq (armExpr m i (k i)))
        have hSumL := GenInvTNEq.genInv_sumOut_left (inc := thetaMArmInc m) (Prem := Prem)
          (R := {(i, false)}) (C := {(i, true)})
          (S₁ := ((thetaMArmInc m 0 ∪ (U.erase i).toList.toFinset.biUnion armLegs) \
            (U.erase i).image (fun x => (x, false))) ∪ {(i, false)}) (S₂ := {(i, true)})
          (by simp) (Finset.disjoint_union_left.mpr ⟨hUDisjC, by simp⟩) (by simp)
          (Finset.disjoint_union_left.mpr ⟨hUDisjC, by simp⟩)
          {(i, false)} (by simp) (by simp)
          (.cast (Finset.union_assoc _ _ _).symm (.mul uExpr (.cast hArmEq (armExpr m i s))))
          (.cast hArmEq (armExpr m i (j i))) (.cast hArmEq (armExpr m i (k i)))
        have b2 := ((GenInvTNEq.sumOut_congr {(i, false)} ((GenInvTNEq.mul_cast_right hArmEq.symm uExpr _).trans
          (.cast_congr _ hMulL) |>.trans (.cast_cast _ _ _))).trans (.sumOut_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ hSumL).trans (.cast_cast _ _ _))
        have hS1OldDisj : Disjoint ((((thetaMArmInc m 0 ∪ (U.erase i).toList.toFinset.biUnion armLegs) \
            (U.erase i).image (fun x => (x, false))) ∪ {(i, false)}) \ {(i, false)}) {(i, true)} :=
          Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_union_left.mpr ⟨hUDisjC, by simp⟩)
        let flankL : TNExpr (thetaMArmInc m)
            (((((thetaMArmInc m 0 ∪ (U.erase i).toList.toFinset.biUnion armLegs) \
              (U.erase i).image (fun x => (x, false))) ∪ {(i, false)}) \ {(i, false)}) ∪ {(i, true)}) :=
          .cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (show Disjoint {(i, true)} {(i, false)} by simp)])
            (.sumOut {(i, false)} (.cast (Finset.union_assoc _ _ _).symm (.mul uExpr (.cast hArmEq (armExpr m i s)))))
        have b3 := genInvContr_cast_S1 (inc := thetaMArmInc m) (Prem := Prem)
          (R := {(i, false)}) (C := {(i, true)}) (S₂ := {(i, true)}) (T := sourceBdry U) hS1Eq
          (by simp) hS1OldDisj (by simp) hS1OldDisj (by simp) (by simp)
          (by rw [hS1Eq]; exact hBdrySplit.symm) hBdrySplit.symm
          flankL (.cast hArmEq (armExpr m i (j i))) (.cast hArmEq (armExpr m i (k i)))
        have c1 : GenInvTNEq (thetaMArmInc m) Prem
            (.sumOut {(i, false)} (.cast (Finset.union_assoc _ _ _).symm (.mul uExpr (.cast hArmEq (armExpr m i s)))))
            (.cast (by rw [Finset.union_assoc, ← hArmEq]) (.sumOut {(i, false)} (.mul uExpr (armExpr m i s)))) :=
          ((GenInvTNEq.sumOut_cast _ _ _).trans (.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.mul_cast_right _ uExpr _)).trans
            (.sumOut_cast _ _ _)))).trans (.cast_cast _ _ _)
        have c2 : GenInvTNEq (thetaMArmInc m) Prem
            (.cast (hubFactor_legs false U i hiU) (.sumOut {(i, false)} (.mul uExpr (armExpr m i s))))
            (hubBlock false U s (leftArmSpec rest s j k)) := by
          rw [hiSpec1] at hF1; exact hF1.symm
        have bArg : GenInvTNEq (thetaMArmInc m) Prem (.cast (by rw [hS1Eq]) flankL)
            (.cast hBdrySplit (hubBlock false U s (leftArmSpec rest s j k))) :=
          ((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ c1).trans (.cast_cast _ _ _))).trans
            ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ c2))
        exact ((GenInvTNEq.cast_congr _ b2).trans (.cast_cast _ _ _)).trans
          (b3.trans (.cast_congr _ (.genInv_congr _ _ _ _ bArg (.refl _) (.refl _))))
      have hFinal : GenInvTNEq (thetaMArmInc m) Prem (hubBlock false U s (leftArmSpec (i :: rest) s j k))
          (.cast (hubFactor_legs false U i hiU) (.sumOut {(i, false)} (.mul uExpr (axisDecorExpr m i s (j i) (k i))))) := by
        rw [hiSpec2] at hF2; exact hF2
      exact hInner.trans (hBridge.symm.trans hFinal.symm)

private lemma cutRightPull {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (M : Finset (Fin m)) (s j : Fin m → Bool) (w : Bool) :
    ∀ (ds : List (Fin m)), ds.Nodup → (hMem : ∀ i ∈ ds, i ∈ M) →
      GenInvTNEq (thetaMArmInc m) Prem
        (rightDecorNest M s j ds hMem (subExpr (thetaMArmInc m) (sinkScope M) (sinkBdry M) (sinkBdry_sub M) w))
        (hubBlock true M w (rightArmSpec ds s j w))
  | [], _, _ => hubBlock_of_subExpr true M (sinkBdry_sub M) w (rightArmSpec [] s j w) (fun _ _ => by simp [rightArmSpec])
  | i :: rest, hnd, hMem => by
      rw [List.nodup_cons] at hnd
      have hiM : i ∈ M := hMem i (List.mem_cons_self ..)
      have ih := cutRightPull (Prem := Prem) M s j w rest hnd.2 (fun x hx => hMem x (List.mem_cons_of_mem i hx))
      have hBdrySplit : sinkBdry M = ({(i, false)} : Finset (Fin m × Bool)) ∪ (sinkBdry M \ {(i, false)}) := by
        ext l; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hl : l = (i, false)
        · subst hl; simp [sinkBdry, hiM]
        · simp [hl]
      have hArmEq : armLegs i = ({(i, false)} : Finset (Fin m × Bool)) ∪ {(i, true)} := by ext l; simp [armLegs]
      have hInner : GenInvTNEq (thetaMArmInc m) Prem
          (rightDecorNest M s j (i :: rest) hMem
            (subExpr (thetaMArmInc m) (sinkScope M) (sinkBdry M) (sinkBdry_sub M) w))
          (.cast hBdrySplit.symm
            (.genInvContr (R := {(i, false)}) (C := {(i, true)})
              (S₁ := {(i, false)}) (S₂ := sinkBdry M \ {(i, false)})
              (by simp) (by simp) (by simp) (by simp)
              (.cast hArmEq (armExpr m i (s i))) (.cast hArmEq (armExpr m i (j i)))
              (.cast hBdrySplit (hubBlock true M w (rightArmSpec rest s j w))))) :=
        .cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) (.cast_congr _ ih))
      let vExpr := TNExpr.sumOut ((M.erase i).image (fun x => (x, true)))
        (.mul (.factor (inc := thetaMArmInc m) 1 w) (armProd (rightArmSpec rest s j w) (M.erase i).toList))
      have hSumEq : (armLegs i ∪ (thetaMArmInc m 1 ∪ (M.erase i).toList.toFinset.biUnion armLegs) \
          (M.erase i).image (fun x => (x, true))) \ {(i, true)} = sinkBdry M := by
        rw [Finset.union_comm]; exact hubFactor_legs true M i hiM
      have hCommFactor : ∀ (sp : Fin m → ArmSpec), (∀ x ∈ M.erase i, sp x = rightArmSpec rest s j w x) →
          GenInvTNEq (thetaMArmInc m) Prem (hubBlock true M w sp)
            (.cast hSumEq (.sumOut {(i, true)} (.mul (armSpecExpr m i (sp i)) vExpr))) := fun sp hsp =>
        (hubBlock_factor_arm true M i hiM w sp (rightArmSpec rest s j w) hsp).trans
          ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.mul_comm _ _)).trans (.sumOut_cast _ _ _))).trans
            (.cast_cast _ _ _))
      have hF1 := hCommFactor (rightArmSpec rest s j w) (fun _ _ => rfl)
      have hF2 := hCommFactor (rightArmSpec (i :: rest) s j w) (fun x hx => by simp [rightArmSpec, (Finset.mem_erase.mp hx).1])
      dsimp only [hubSite, hubBdry, ↓reduceIte] at hF1 hF2
      have hiSpec1 : rightArmSpec rest s j w i = .plain w := by simp [rightArmSpec, hnd.1]
      have hiSpec2 : rightArmSpec (i :: rest) s j w i = .decor (s i) (j i) w := by simp [rightArmSpec]
      have hVDisjR : Disjoint {(i, false)}
          ((thetaMArmInc m 1 ∪ (M.erase i).toList.toFinset.biUnion armLegs) \
            (M.erase i).image (fun x => (x, true))) :=
        (hubRest_disj_other true M i).symm
      have hS2Eq : ({(i, true)} ∪ ((thetaMArmInc m 1 ∪ (M.erase i).toList.toFinset.biUnion armLegs) \
          (M.erase i).image (fun x => (x, true)))) \ {(i, true)} = sinkBdry M \ {(i, false)} := by
        ext ⟨x, b⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, thetaMArmInc_one_eq',
          Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sinkBdry, Finset.mem_erase]
        cases b <;> by_cases hx : x ∈ M <;> by_cases hxi : x = i <;> simp [hx, hxi, hiM]
      have hBridge : GenInvTNEq (thetaMArmInc m) Prem (S := sinkBdry M)
          (.cast hSumEq (.sumOut {(i, true)} (.mul (axisDecorExpr m i (s i) (j i) w) vExpr)))
          (.cast hBdrySplit.symm
            (.genInvContr (R := {(i, false)}) (C := {(i, true)})
              (S₁ := {(i, false)}) (S₂ := sinkBdry M \ {(i, false)})
              (by simp) (by simp) (by simp) (by simp)
              (.cast hArmEq (armExpr m i (s i))) (.cast hArmEq (armExpr m i (j i)))
              (.cast hBdrySplit (hubBlock true M w (rightArmSpec rest s j w))))) := by
        unfold axisDecorExpr
        have hMulR := GenInvTNEq.genInv_mul_right (inc := thetaMArmInc m) (Prem := Prem)
          (R := {(i, false)}) (C := {(i, true)}) (S₁ := {(i, false)}) (S₂ := {(i, true)})
          (by simp) (by simp) (by simp) (by simp) hVDisjR hVDisjR
          (.cast hArmEq (armExpr m i (s i))) (.cast hArmEq (armExpr m i (j i))) (.cast hArmEq (armExpr m i w)) vExpr
        have hSumR := GenInvTNEq.genInv_sumOut_right (inc := thetaMArmInc m) (Prem := Prem)
          (R := {(i, false)}) (C := {(i, true)}) (S₁ := {(i, false)})
          (S₂ := {(i, true)} ∪ ((thetaMArmInc m 1 ∪ (M.erase i).toList.toFinset.biUnion armLegs) \
            (M.erase i).image (fun x => (x, true))))
          (by simp) (by simp)
          (Finset.disjoint_union_right.mpr ⟨by simp, hVDisjR⟩)
          (Finset.disjoint_union_right.mpr ⟨by simp, hVDisjR⟩)
          {(i, true)} (by simp) (by simp)
          (.cast hArmEq (armExpr m i (s i))) (.cast hArmEq (armExpr m i (j i)))
          (.cast (Finset.union_assoc _ _ _) (.mul (.cast hArmEq (armExpr m i w)) vExpr))
        have b2 := ((GenInvTNEq.sumOut_congr {(i, true)} ((GenInvTNEq.mul_cast_left hArmEq.symm _ vExpr).trans
          (.cast_congr _ hMulR) |>.trans (.cast_cast _ _ _))).trans (.sumOut_cast _ _ _)).trans
          ((GenInvTNEq.cast_congr _ hSumR).trans (.cast_cast _ _ _))
        have hS2OldDisj : Disjoint {(i, false)} (({(i, true)} ∪ ((thetaMArmInc m 1 ∪
            (M.erase i).toList.toFinset.biUnion armLegs) \ (M.erase i).image (fun x => (x, true)))) \ {(i, true)}) :=
          Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨by simp, hVDisjR⟩)
        let flankR : TNExpr (thetaMArmInc m)
            ({(i, false)} ∪ (({(i, true)} ∪ ((thetaMArmInc m 1 ∪
              (M.erase i).toList.toFinset.biUnion armLegs) \ (M.erase i).image (fun x => (x, true)))) \ {(i, true)})) :=
          .cast (by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (show Disjoint {(i, false)} {(i, true)} by simp)])
            (.sumOut {(i, true)} (.cast (Finset.union_assoc _ _ _) (.mul (.cast hArmEq (armExpr m i w)) vExpr)))
        have b3 := genInvContr_cast_S2 (inc := thetaMArmInc m) (Prem := Prem)
          (R := {(i, false)}) (C := {(i, true)}) (S₁ := {(i, false)}) (T := sinkBdry M) hS2Eq
          (by simp) (by simp) hS2OldDisj hS2OldDisj (by simp) (by simp)
          (by rw [hS2Eq]; exact hBdrySplit.symm) hBdrySplit.symm
          (.cast hArmEq (armExpr m i (s i))) (.cast hArmEq (armExpr m i (j i))) flankR
        have c1 : GenInvTNEq (thetaMArmInc m) Prem
            (.sumOut {(i, true)} (.cast (Finset.union_assoc _ _ _) (.mul (.cast hArmEq (armExpr m i w)) vExpr)))
            (.cast (by rw [← Finset.union_assoc, ← hArmEq]) (.sumOut {(i, true)} (.mul (armExpr m i w) vExpr))) :=
          ((GenInvTNEq.sumOut_cast _ _ _).trans (.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.mul_cast_left _ _ vExpr)).trans
            (.sumOut_cast _ _ _)))).trans (.cast_cast _ _ _)
        have c2 : GenInvTNEq (thetaMArmInc m) Prem
            (.cast hSumEq (.sumOut {(i, true)} (.mul (armExpr m i w) vExpr)))
            (hubBlock true M w (rightArmSpec rest s j w)) := by
          rw [hiSpec1] at hF1; exact hF1.symm
        have bArg : GenInvTNEq (thetaMArmInc m) Prem (.cast (by rw [hS2Eq]) flankR)
            (.cast hBdrySplit (hubBlock true M w (rightArmSpec rest s j w))) :=
          ((GenInvTNEq.cast_cast _ _ _).trans ((GenInvTNEq.cast_congr _ c1).trans (.cast_cast _ _ _))).trans
            ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ c2))
        exact ((GenInvTNEq.cast_congr _ b2).trans (.cast_cast _ _ _)).trans
          (b3.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) bArg)))
      have hFinal : GenInvTNEq (thetaMArmInc m) Prem (hubBlock true M w (rightArmSpec (i :: rest) s j w))
          (.cast hSumEq (.sumOut {(i, true)} (.mul (axisDecorExpr m i (s i) (j i) w) vExpr))) := by
        rw [hiSpec2] at hF2; exact hF2
      exact hInner.trans (hBridge.symm.trans hFinal.symm)

/-- Unified isolation of `hubBlock side S cSub spSub` inside `cutStateExpr m s w spec`. -/
private lemma cutState_factor_hub {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (side : Bool) (S : Finset (Fin m)) (s w : Bool) (spec spSub : Fin m → ArmSpec)
    (hOnS : ∀ i ∈ S, spec i = spSub i) :
    GenInvTNEq (thetaMArmInc m) Prem (cutStateExpr m s w spec)
      (.cast (by
        ext ⟨i, b⟩
        cases side <;>
          simp only [hubSite, hubBdry, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
            thetaMArmInc_zero_eq', thetaMArmInc_one_eq', Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList, armLegs, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            sourceBdry, sinkBdry, Finset.notMem_empty, iff_false] <;>
          cases b <;> by_cases hi : i ∈ S <;> simp [hi])
        (.sumOut (Finset.univ \ S.image (fun i => (i, side)))
          (.mul (hubBlock side S (if side then w else s) spSub)
            (.mul (.factor (hubSite (!side)) (if side then s else w))
              (armProd spec (Finset.univ \ S).toList))))) := by
  let Sc := (Finset.univ : Finset (Fin m)) \ S
  have hPerm : (List.finRange m).Perm (S.toList ++ Sc.toList) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).mpr fun i => ?_
    · rw [List.nodup_append]
      exact ⟨Finset.nodup_toList S, Finset.nodup_toList Sc, fun a ha b hb hEq =>
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (hEq ▸ Finset.mem_toList.mp ha)⟩
    · simp only [List.mem_finRange, List.mem_append, Finset.mem_toList, Sc, Finset.mem_sdiff,
        Finset.mem_univ, true_and, true_iff]; tauto
  let Ws : Finset (Fin m × Bool) := S.image (fun i => (i, side))
  let Wrest : Finset (Fin m × Bool) := Finset.univ \ Ws
  have hWunion : Ws ∪ Wrest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hDisjOut : Disjoint (thetaMArmInc m (hubSite (!side)) ∪ Sc.toList.toFinset.biUnion armLegs) Ws := by
    rw [Finset.disjoint_left]; intro l hl hw
    rcases Finset.mem_image.mp hw with ⟨i, hiS, rfl⟩
    rcases Finset.mem_union.mp hl with hHub | hSc
    · rw [hubSite, thetaMArmInc_hub_eq (!side)] at hHub
      rcases Finset.mem_image.mp hHub with ⟨_, _, hEq⟩
      have := congrArg Prod.snd hEq; cases side <;> cases this
    · rcases Finset.mem_biUnion.mp hSc with ⟨x, hx, hxi⟩
      have hxNot : x ∉ S := (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hx))).2
      simp only [armLegs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxi
      rcases hxi with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> exact hxNot (hEq ▸ hiS)
  let prodS := armProd spSub S.toList
  let prodSc := armProd spec Sc.toList
  have a1 := ((armProd_perm (Prem := Prem) spec hPerm).trans
    ((GenInvTNEq.cast_congr _ (armProd_append spec S.toList Sc.toList)).trans (.cast_cast _ _ _))).trans
    (.cast_congr _ (.mul_congr (armProd_congr S.toList (fun i hi => by rw [hOnS i (Finset.mem_toList.mp hi)]; exact .refl _)) (.refl _)))
  have a2 := (GenInvTNEq.mul_congr (.refl (.factor 1 w)) a1).trans (.mul_cast_right _ _ _)
  have hReord : GenInvTNEq (thetaMArmInc m) Prem
      (.mul (.factor 0 s) (.mul (.factor 1 w) (armProd spec (List.finRange m))))
      (.cast (by
        ext ⟨i, c⟩
        cases side <;>
          simp only [hubSite, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
            Finset.mem_union, thetaMArmInc_zero_eq', thetaMArmInc_one_eq', Finset.mem_biUnion,
            List.mem_toFinset, List.mem_finRange, true_and, armLegs, Finset.mem_image, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
          cases c <;> simp)
        (.mul (.mul (.factor (hubSite side) (if side then w else s)) prodS)
          (.mul (.factor (hubSite (!side)) (if side then s else w)) prodSc))) := by
    cases side
    · dsimp only [hubSite, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      have a4 := (GenInvTNEq.mul_congr (.refl (.factor 0 s))
          (a2.trans ((GenInvTNEq.cast_congr _ (.mul_swap_left _ _ _)).trans (.cast_cast _ _ _)))).trans
        (.mul_cast_right _ _ _)
      exact a4.trans ((GenInvTNEq.cast_congr _ (.mul_assoc_symm _ _ _)).trans (.cast_cast _ _ _))
    · dsimp only [hubSite, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have a4 := (GenInvTNEq.mul_congr (.refl (.factor 0 s))
          (a2.trans ((GenInvTNEq.cast_congr _ (.mul_assoc_symm _ _ _)).trans (.cast_cast _ _ _)))).trans
        (.mul_cast_right _ _ _)
      exact a4.trans ((GenInvTNEq.cast_congr _ (.mul_swap_left _ _ _)).trans (.cast_cast _ _ _))
  unfold cutStateExpr hubBlock
  have s3 := GenInvTNEq.sumOut_split (inc := thetaMArmInc m) (Prem := Prem) Ws Wrest
    (.mul (.mul (.factor (hubSite side) (if side then w else s)) prodS)
      (.mul (.factor (hubSite (!side)) (if side then s else w)) prodSc))
  have s5 := (GenInvTNEq.sumOut_congr Wrest
    (GenInvTNEq.sumOut_mul_pull_right (inc := thetaMArmInc m) (Prem := Prem) Ws hDisjOut
      (.mul (.factor (hubSite side) (if side then w else s)) prodS)
      (.mul (.factor (hubSite (!side)) (if side then s else w)) prodSc))).trans
    (.sumOut_cast _ Wrest _)
  have s6 := (GenInvTNEq.sumOut_congr Wrest (GenInvTNEq.cast_move_right _
    (GenInvTNEq.mul_cast_left (inc := thetaMArmInc m) (Prem := Prem) (hubBlock_legs side S)
      (.sumOut Ws (.mul (.factor (hubSite side) (if side then w else s)) prodS))
      (.mul (.factor (hubSite (!side)) (if side then s else w)) prodSc)).symm)).trans (.sumOut_cast _ Wrest _)
  have hEmptyCast : ((thetaMArmInc m (hubSite side) ∪ S.toList.toFinset.biUnion armLegs) ∪
      (thetaMArmInc m (hubSite (!side)) ∪ Sc.toList.toFinset.biUnion armLegs)) \ (Ws ∪ Wrest) = ∅ := by
    rw [hWunion]; ext l; simp
  exact ((GenInvTNEq.cast_congr _ (.sumOut_congr _ hReord)).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).trans
    ((sumOut_cast_set hWunion.symm _ hEmptyCast _).trans ((GenInvTNEq.cast_congr hEmptyCast
    (s3.trans ((GenInvTNEq.cast_congr _ (s5.trans ((GenInvTNEq.cast_congr _ s6).trans
      (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)))

private lemma cutSourceRecolor {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (hPremU : (sourceScope U, sourceBdry U) ∈ Prem)
    (ds : List (Fin m)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ U)
    (s₁ s₂ w : Bool) (j k : Fin m → Bool) (spec₁ spec₂ : Fin m → ArmSpec)
    (hOn1 : ∀ i ∈ U, spec₁ i = leftArmSpec ds s₁ j k i)
    (hOn2 : ∀ i ∈ U, spec₂ i = leftArmSpec ds s₂ j k i)
    (hOff : ∀ i ∉ U, spec₁ i = spec₂ i) :
    GenInvTNEq (thetaMArmInc m) Prem (cutStateExpr m s₁ w spec₁) (cutStateExpr m s₂ w spec₂) := by
  have hSwapSub : GenInvTNEq (thetaMArmInc m) Prem (commonSourceExpr U s₁) (commonSourceExpr U s₂) := by
    cases s₁ <;> cases s₂
    · exact .refl _
    · exact .premiseSwap hPremU (sourceBdry_sub U)
    · exact (GenInvTNEq.premiseSwap hPremU (sourceBdry_sub U)).symm
    · exact .refl _
  have hBlock : GenInvTNEq (thetaMArmInc m) Prem
      (hubBlock false U s₁ (leftArmSpec ds s₁ j k)) (hubBlock false U s₂ (leftArmSpec ds s₂ j k)) :=
    (cutLeftPull U s₁ j k ds hnd hMem).symm.trans
      ((leftDecorNest_congr' U j k ds hMem hSwapSub).trans (cutLeftPull U s₂ j k ds hnd hMem))
  have hOut : GenInvTNEq (thetaMArmInc m) Prem
      (armProd spec₁ (Finset.univ \ U).toList) (armProd spec₂ (Finset.univ \ U).toList) :=
    armProd_congr (Finset.univ \ U).toList (fun i hi => by
      rw [hOff i (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2]; exact .refl _)
  exact (cutState_factor_hub false U s₁ w spec₁ (leftArmSpec ds s₁ j k) hOn1).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hBlock (.mul_congr (.refl _) hOut)))).trans
      (cutState_factor_hub false U s₂ w spec₂ (leftArmSpec ds s₂ j k) hOn2).symm)

private lemma cutSinkRecolor {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (M : Finset (Fin m)) (hPremM : (sinkScope M, sinkBdry M) ∈ Prem)
    (ds : List (Fin m)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ M)
    (s0 w₁ w₂ : Bool) (s j : Fin m → Bool) (spec₁ spec₂ : Fin m → ArmSpec)
    (hOn1 : ∀ i ∈ M, spec₁ i = rightArmSpec ds s j w₁ i)
    (hOn2 : ∀ i ∈ M, spec₂ i = rightArmSpec ds s j w₂ i)
    (hOff : ∀ i ∉ M, spec₁ i = spec₂ i) :
    GenInvTNEq (thetaMArmInc m) Prem (cutStateExpr m s0 w₁ spec₁) (cutStateExpr m s0 w₂ spec₂) := by
  have hSwapSub : GenInvTNEq (thetaMArmInc m) Prem
      (subExpr (thetaMArmInc m) (sinkScope M) (sinkBdry M) (sinkBdry_sub M) w₁)
      (subExpr (thetaMArmInc m) (sinkScope M) (sinkBdry M) (sinkBdry_sub M) w₂) := by
    cases w₁ <;> cases w₂
    · exact .refl _
    · exact .premiseSwap hPremM (sinkBdry_sub M)
    · exact (GenInvTNEq.premiseSwap hPremM (sinkBdry_sub M)).symm
    · exact .refl _
  have hBlock : GenInvTNEq (thetaMArmInc m) Prem
      (hubBlock true M w₁ (rightArmSpec ds s j w₁)) (hubBlock true M w₂ (rightArmSpec ds s j w₂)) :=
    (cutRightPull M s j w₁ ds hnd hMem).symm.trans
      ((rightDecorNest_congr' M s j ds hMem hSwapSub).trans (cutRightPull M s j w₂ ds hnd hMem))
  have hOut : GenInvTNEq (thetaMArmInc m) Prem
      (armProd spec₁ (Finset.univ \ M).toList) (armProd spec₂ (Finset.univ \ M).toList) :=
    armProd_congr (Finset.univ \ M).toList (fun i hi => by
      rw [hOff i (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2]; exact .refl _)
  exact (cutState_factor_hub true M s0 w₁ spec₁ (rightArmSpec ds s j w₁) hOn1).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr hBlock (.mul_congr (.refl _) hOut)))).trans
      (cutState_factor_hub true M s0 w₂ spec₂ (rightArmSpec ds s j w₂) hOn2).symm)

private lemma cutMidProj {m : ℕ}
    {Prem : Finset (Finset (Fin (m + 2)) × Finset (Fin m × Bool))}
    (U : Finset (Fin m)) (hPremU : (sourceScope U, sourceBdry U) ∈ Prem)
    (i₀ : Fin m) (hi₀U : i₀ ∈ U)
    (ds : List (Fin m)) (hnd : ds.Nodup) (hMem : ∀ i ∈ ds, i ∈ U) (hi₀Not : i₀ ∉ ds)
    (s p w : Bool) (j k : Fin m → Bool) (spec : Fin m → ArmSpec)
    (hOnU : ∀ i ∈ U, spec i = leftArmSpec ds s j k i) :
    GenInvTNEq (thetaMArmInc m) Prem
      (cutStateExpr m s w spec)
      (cutStateExpr m s w (Function.update spec i₀ (.decor s p p))) := by
  let spec1 : Fin m → ArmSpec := fun i => if i ∈ U then leftArmSpec ds p j k i else spec i
  let j' : Fin m → Bool := Function.update j i₀ p
  let k' : Fin m → Bool := Function.update k i₀ p
  let spec2 : Fin m → ArmSpec := fun i => if i ∈ U then leftArmSpec (i₀ :: ds) p j' k' i else spec i
  have h1 := cutSourceRecolor U hPremU ds hnd hMem s p w j k spec spec1
    hOnU (fun i hi => by simp [spec1, hi]) (fun i hi => by simp [spec1, hi])
  have h2 : GenInvTNEq (thetaMArmInc m) Prem (cutStateExpr m p w spec1) (cutStateExpr m p w spec2) := by
    apply cutStateExpr_congr; intro i
    by_cases hi : i = i₀
    · subst hi; simp only [spec1, spec2, hi₀U, ↓reduceIte, leftArmSpec, hi₀Not, List.mem_cons_self,
        j', k', Function.update_self, armSpecExpr]
      exact (axisDecorExpr_self' i p).symm
    · by_cases hiU : i ∈ U
      · simp only [spec1, spec2, hiU, ↓reduceIte, leftArmSpec, List.mem_cons, hi, false_or,
          j', k', Function.update_of_ne hi]; exact .refl _
      · simp only [spec1, spec2, hiU, ↓reduceIte]; exact .refl _
  have h3 := cutSourceRecolor U hPremU (i₀ :: ds) (List.nodup_cons.mpr ⟨hi₀Not, hnd⟩)
    (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi'; exact hi₀U; exact hMem i hi')
    p s w j' k' spec2 (Function.update spec i₀ (.decor s p p))
    (fun i hi => by simp [spec2, hi])
    (fun i hi => by
      by_cases hEq : i = i₀
      · subst hEq; simp [leftArmSpec, j', k']
      · rw [Function.update_of_ne hEq, hOnU i hi]; simp [leftArmSpec, hEq, j', k'])
    (fun i hi => by
      have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀U)
      simp [spec2, hi, Function.update_of_ne hne])
  exact h1.trans (h2.trans h3)

/-- **HEADLINE THEOREM 1A (`oneSource_cutLegAbsorb`):**
On any included arm `i ∈ I` and world `s : Bool`, inserting `M_{i,s} M_{i,s}⁻` (`cutLegLift`)
on the common source tensor `commonSourceExpr I false` preserves pure fixed-leg `GenInvTNEq`. -/
theorem oneSource_cutLegAbsorb {m : ℕ}
    (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (i : Fin m) (hi : i ∈ I) (s : Bool) :
    GenInvTNEq (thetaMArmInc m) (oneSourcePremM I O Sinks)
      (cutLegLift I i hi s s (commonSourceExpr I false))
      (commonSourceExpr I false) := by
  have hPremI := sourceScope_mem_oneSourcePremM I O Sinks
  have hSwap : GenInvTNEq (thetaMArmInc m) (oneSourcePremM I O Sinks)
      (commonSourceExpr I false) (commonSourceExpr I s) := by
    cases s
    · exact .refl _
    · exact .premiseSwap hPremI (sourceBdry_sub I)
  have h1 := leftDecorNest_congr' I (fun _ => s) (fun _ => s) [i]
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hi) hSwap
  have h2 := cutLeftPull (Prem := oneSourcePremM I O Sinks) I s (fun _ => s) (fun _ => s) [i]
    (List.nodup_singleton i) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hi)
  have h3 : GenInvTNEq (thetaMArmInc m) (oneSourcePremM I O Sinks)
      (hubBlock false I s (leftArmSpec [i] s (fun _ => s) (fun _ => s)))
      (hubBlock false I s (leftArmSpec [] s (fun _ => s) (fun _ => s))) := by
    unfold hubBlock
    refine .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (armProd_congr I.toList fun x _ => ?_)))
    by_cases hxi : x = i
    · subst hxi; simp only [leftArmSpec, List.mem_singleton_self, ↓reduceIte, armSpecExpr]
      simpa [leftArmSpec, armSpecExpr] using axisDecorExpr_self' x s
    · simp [leftArmSpec, hxi]; exact .refl _
  have h4 := (cutLeftPull (Prem := oneSourcePremM I O Sinks) I s (fun _ => s) (fun _ => s) []
    List.nodup_nil (fun _ h => absurd h (by simp))).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans hSwap.symm)))

/-- **HEADLINE THEOREM 1B (`oneSource_fire_genInvTNEq`):**
Every allowed firing edge `v₁ → v₂` along an observed sink mask `J ∈ Sinks` compiles directly
into pure fixed-leg `GenInvTNEq` between `evalCutState I O v₁` and `evalCutState I O v₂`. -/
theorem oneSource_fire_genInvTNEq {m : ℕ}
    (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (J : Finset (Fin m)) (hJ : J ∈ Sinks)
    {v₁ v₂ : CutState I O} (hFire : CutFires I O J v₁ v₂) :
    GenInvTNEq (thetaMArmInc m) (oneSourcePremM I O Sinks)
      (evalCutState I O v₁) (evalCutState I O v₂) := by
  let Prem := oneSourcePremM I O Sinks
  have hPremI : (sourceScope I, sourceBdry I) ∈ Prem := sourceScope_mem_oneSourcePremM I O Sinks
  have hPremJ : (sinkScope J, sinkBdry J) ∈ Prem := sinkScope_mem_oneSourcePremM I O Sinks hJ
  -- Shared projector-insertion helper for both Phase 1 (`bit = false`) and Phase 4 (`bit = true`)
  have hDecorSet : ∀ (w bit : Bool) (st : ∀ i : Fin m, ArmLabel I O i) (target : Finset (Fin m)),
      (∀ i ∈ target, i ∈ I \ O ∧ (st i).val = 1) →
      GenInvTNEq (thetaMArmInc m) Prem
        (cutStateExpr m false w (cutArmSpec I O st))
        (cutStateExpr m false w (fun i => if i ∈ target then .decor false bit bit else cutArmSpec I O st i)) := by
    intro w bit st target hTarg
    let specOf (S : Finset (Fin m)) (i : Fin m) : ArmSpec :=
      if i ∈ S then .decor false bit bit else cutArmSpec I O st i
    have hRec : ∀ (l : List (Fin m)), l.Nodup → (∀ i ∈ l, i ∈ target) →
        GenInvTNEq (thetaMArmInc m) Prem
          (cutStateExpr m false w (cutArmSpec I O st))
          (cutStateExpr m false w (specOf l.toFinset)) := by
      intro l; induction l with
      | nil => intro _ _; apply cutStateExpr_congr; intro i; simp [specOf]; exact .refl _
      | cons a rest ih =>
        intro hnd hSub
        rw [List.nodup_cons] at hnd
        have ⟨haIO, haSt1⟩ := hTarg a (hSub a (List.mem_cons_self ..))
        have haI : a ∈ I := (Finset.mem_sdiff.mp haIO).1
        have hPrev := ih hnd.2 (fun x hx => hSub x (List.mem_cons_of_mem a hx))
        let decSet : Finset (Fin m) := (I \ O).filter (fun i => i ∈ rest.toFinset ∨ (st i).val ≠ 1)
        let jF : Fin m → Bool := fun i =>
          if i ∈ rest.toFinset then bit else if (st i).val = 0 then true else false
        let kF : Fin m → Bool := fun i =>
          if i ∈ rest.toFinset then bit else if (st i).val = 0 then false else true
        have haNotDec : a ∉ decSet.toList := by
          rw [Finset.mem_toList]
          simp only [decSet, Finset.mem_filter, List.mem_toFinset, not_and, not_or, not_not]
          intro _; exact ⟨hnd.1, haSt1⟩
        have hMid := cutMidProj I hPremI a haI decSet.toList (Finset.nodup_toList _)
          (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1).1)
          haNotDec false bit w jF kF (specOf rest.toFinset)
          (fun i hiI => by
            by_cases hiO : i ∈ O
            · have hiNotRest : i ∉ rest.toFinset := fun h =>
                (Finset.mem_sdiff.mp (hTarg i (hSub i (List.mem_cons_of_mem a (List.mem_toFinset.mp h)))).1).2 hiO
              have hiNotDec : i ∉ decSet.toList := fun h =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp h)).1).2 hiO
              simp [specOf, hiNotRest, cutArmSpec, hiO, leftArmSpec, hiNotDec]
            · have hiIO : i ∈ I \ O := Finset.mem_sdiff.mpr ⟨hiI, hiO⟩
              by_cases hRest : i ∈ rest.toFinset
              · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiIO, Or.inl hRest⟩)
                simp only [specOf, leftArmSpec, hRest, hiDec, jF, kF, ↓reduceIte]
              · simp only [specOf, hRest, cutArmSpec, hiO, hiI, ↓reduceIte]
                have hlt : (st i).val < 3 := by simpa [labelDim, hiO, hiI] using (st i).isLt
                rcases (show (st i).val = 0 ∨ (st i).val = 1 ∨ (st i).val = 2 by omega) with h0 | h1 | h2
                · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiIO, Or.inr (by omega)⟩)
                  simp only [h0, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]
                · have hiNotDec : i ∉ decSet.toList := by
                    rw [Finset.mem_toList]
                    simp only [decSet, Finset.mem_filter, not_and, not_or, not_not]
                    intro _; exact ⟨hRest, h1⟩
                  simp only [h1, leftArmSpec, hiNotDec, ↓reduceIte]
                · have hiDec : i ∈ decSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiIO, Or.inr (by omega)⟩)
                  simp only [h2, leftArmSpec, hiDec, jF, kF, hRest, ↓reduceIte]; rfl)
        exact hPrev.trans (hMid.trans (cutStateExpr_congr fun i => by
          by_cases hEq : i = a
          · subst hEq; simp [specOf]; exact .refl _
          · simp [specOf, hEq]; exact .refl _))
    simpa [specOf, Finset.toList_toFinset] using
      hRec target.toList (Finset.nodup_toList _) (fun i hi => Finset.mem_toList.mp hi)
  have hFwd : ∀ (p q : ∀ i : Fin m, ArmLabel I O i),
      (∀ i : Fin m, (q i).val = (p i).val + if i ∈ J \ O then 1 else 0) →
      GenInvTNEq (thetaMArmInc m) Prem
        (evalCutState I O (false, p)) (evalCutState I O (true, q)) := by
    intro p q hStep
    let insSet : Finset (Fin m) := (J ∩ (I \ O)).filter (fun i => (p i).val = 1)
    let remSet : Finset (Fin m) := (J ∩ (I \ O)).filter (fun i => (p i).val = 0)
    let specPrep (i : Fin m) : ArmSpec := if i ∈ insSet then .decor false false false else cutArmSpec I O p i
    let specPost (i : Fin m) : ArmSpec := if i ∈ remSet then .decor false true true else cutArmSpec I O q i
    let specPostRaw (i : Fin m) : ArmSpec := if i ∈ O ∩ J then .plain true else specPost i
    have hPhase1 : GenInvTNEq (thetaMArmInc m) Prem
        (cutStateExpr m false false (cutArmSpec I O p)) (cutStateExpr m false false specPrep) :=
      hDecorSet false false p insSet (fun i hi =>
        ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).2, (Finset.mem_filter.mp hi).2⟩)
    have hSwapJ : GenInvTNEq (thetaMArmInc m) Prem
        (cutStateExpr m false false specPrep) (cutStateExpr m false true specPostRaw) := by
      let dsJ : List (Fin m) := (J ∩ (I \ O)).toList
      let jJ : Fin m → Bool := fun i => decide ((p i).val = 0)
      refine cutSinkRecolor J hPremJ dsJ (Finset.nodup_toList _)
        (fun i hi => (Finset.mem_inter.mp (Finset.mem_toList.mp hi)).1)
        false false true (fun _ => false) jJ specPrep specPostRaw ?_ ?_ ?_
      · intro i hiJ
        by_cases hiO : i ∈ O
        · have hiNotIns : i ∉ insSet := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2).2 hiO
          have hdsNot : i ∉ dsJ := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp h)).2).2 hiO
          simp [specPrep, hiNotIns, cutArmSpec, hiO, rightArmSpec, hdsNot]
        · have hiJO : i ∈ J \ O := Finset.mem_sdiff.mpr ⟨hiJ, hiO⟩
          by_cases hiI : i ∈ I
          · have hiJIO : i ∈ J ∩ (I \ O) := Finset.mem_inter.mpr ⟨hiJ, Finset.mem_sdiff.mpr ⟨hiI, hiO⟩⟩
            have hds : i ∈ dsJ := Finset.mem_toList.mpr hiJIO
            have hqLt : (q i).val < 3 := by simpa [labelDim, hiO, hiI] using (q i).isLt
            have hStepI := hStep i; simp only [hiJO, ↓reduceIte] at hStepI
            rcases (show (p i).val = 0 ∨ (p i).val = 1 by omega) with h0 | h1
            · have hiNotIns : i ∉ insSet := fun h => by have := (Finset.mem_filter.mp h).2; omega
              simp only [specPrep, hiNotIns, cutArmSpec, hiO, hiI, h0, rightArmSpec, hds, jJ, decide_true, ↓reduceIte]
            · have hiIns : i ∈ insSet := Finset.mem_filter.mpr ⟨hiJIO, h1⟩
              have hne0 : (p i).val ≠ 0 := by omega
              simp only [specPrep, hiIns, rightArmSpec, hds, jJ, hne0, decide_false, ↓reduceIte]
          · have hiNotIns : i ∉ insSet := fun h => hiI (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2).1
            have hdsNot : i ∉ dsJ := fun h => hiI (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp h)).2).1
            have hqLt : (q i).val < 2 := by simpa [labelDim, hiO, hiI] using (q i).isLt
            have hStepI := hStep i; simp only [hiJO, ↓reduceIte] at hStepI
            have hp0 : (p i).val = 0 := by omega
            simp [specPrep, hiNotIns, cutArmSpec, hiO, hiI, hp0, rightArmSpec, hdsNot]
      · intro i hiJ
        by_cases hiO : i ∈ O
        · have hdsNot : i ∉ dsJ := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp h)).2).2 hiO
          simp [specPostRaw, hiO, hiJ, rightArmSpec, hdsNot]
        · have hiJO : i ∈ J \ O := Finset.mem_sdiff.mpr ⟨hiJ, hiO⟩
          simp only [specPostRaw, Finset.mem_inter, hiO, false_and, ↓reduceIte]
          by_cases hiI : i ∈ I
          · have hiJIO : i ∈ J ∩ (I \ O) := Finset.mem_inter.mpr ⟨hiJ, Finset.mem_sdiff.mpr ⟨hiI, hiO⟩⟩
            have hds : i ∈ dsJ := Finset.mem_toList.mpr hiJIO
            have hqLt : (q i).val < 3 := by simpa [labelDim, hiO, hiI] using (q i).isLt
            have hStepI := hStep i; simp only [hiJO, ↓reduceIte] at hStepI
            rcases (show (p i).val = 0 ∨ (p i).val = 1 by omega) with h0 | h1
            · have hiRem : i ∈ remSet := Finset.mem_filter.mpr ⟨hiJIO, h0⟩
              simp only [specPost, hiRem, rightArmSpec, hds, jJ, h0, decide_true, ↓reduceIte]
            · have hiNotRem : i ∉ remSet := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have hq2 : (q i).val = 2 := by omega
              have hne0 : (p i).val ≠ 0 := by omega
              simp only [specPost, hiNotRem, cutArmSpec, hiO, hiI, hq2, rightArmSpec, hds, jJ, hne0, decide_false, ↓reduceIte]
          · have hiNotRem : i ∉ remSet := fun h => hiI (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2).1
            have hdsNot : i ∉ dsJ := fun h => hiI (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp h)).2).1
            have hqLt : (q i).val < 2 := by simpa [labelDim, hiO, hiI] using (q i).isLt
            have hStepI := hStep i; simp only [hiJO, ↓reduceIte] at hStepI
            have hq1 : (q i).val = 1 := by omega
            simp [specPost, hiNotRem, cutArmSpec, hiO, hiI, hq1, rightArmSpec, hdsNot]
      · intro i hiNotJ
        have hiNotJO : i ∉ J \ O := fun h => hiNotJ (Finset.mem_sdiff.mp h).1
        have hiNotIns : i ∉ insSet := fun h => hiNotJ (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
        have hiNotRem : i ∉ remSet := fun h => hiNotJ (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
        have hEqPQ : (q i).val = (p i).val := by simpa [hiNotJO] using hStep i
        simp [specPrep, specPostRaw, specPost, hiNotJ, hiNotIns, hiNotRem, cutArmSpec, hEqPQ]
    have hRealign : GenInvTNEq (thetaMArmInc m) Prem
        (cutStateExpr m false true specPostRaw) (cutStateExpr m false true specPost) := by
      apply cutStateExpr_congr; intro i
      by_cases hiOJ : i ∈ O ∩ J
      · have hiO : i ∈ O := (Finset.mem_inter.mp hiOJ).1
        have hiNotRem : i ∉ remSet := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2).2 hiO
        simp only [specPostRaw, hiOJ, specPost, hiNotRem, cutArmSpec, hiO, ↓reduceIte, armSpecExpr]
        exact observedAxis_lift_endpointSwap i (midScope_mem_oneSourcePremM I O Sinks hiO) true false
      · simp only [specPostRaw, hiOJ, ↓reduceIte]; exact .refl _
    have hPhase4 : GenInvTNEq (thetaMArmInc m) Prem
        (cutStateExpr m false true specPost) (cutStateExpr m false true (cutArmSpec I O q)) :=
      (hDecorSet true true q remSet (fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).1
        have haJ : i ∈ J := (Finset.mem_inter.mp h1).1
        have haIO : i ∈ I \ O := (Finset.mem_inter.mp h1).2
        have haP0 : (p i).val = 0 := (Finset.mem_filter.mp hi).2
        have haJO : i ∈ J \ O := Finset.mem_sdiff.mpr ⟨haJ, (Finset.mem_sdiff.mp haIO).2⟩
        have hSt := hStep i; simp only [haJO, ↓reduceIte] at hSt
        exact ⟨haIO, by omega⟩)).symm
    exact hPhase1.trans (hSwapJ.trans (hRealign.trans hPhase4))
  rcases v₁ with ⟨w₁, p₁⟩; rcases v₂ with ⟨w₂, p₂⟩
  rcases hFire with ⟨hw1, hw2, hStep⟩ | ⟨hw1, hw2, hStep⟩
  · dsimp only at hw1 hw2 hStep; subst hw1; subst hw2; exact hFwd p₁ p₂ hStep
  · dsimp only at hw1 hw2 hStep; subst hw1; subst hw2; exact (hFwd p₂ p₁ hStep).symm

/-- **HEADLINE THEOREM 1C (`oneSource_pathReplay_genInvTNEq`):**
Any finite typed walk `CutPath I O Sinks (startState I O) (endState I O)` compiles into a pure
fixed-leg `GenInvTNEq` derivation between `fullExpr (thetaMArmInc m) false` and
`fullExpr (thetaMArmInc m) true`. -/
theorem oneSource_pathReplay_genInvTNEq {m : ℕ}
    (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (path : CutPath I O Sinks (startState I O) (endState I O)) :
    GenInvTNEq (thetaMArmInc m) (oneSourcePremM I O Sinks)
      (fullExpr (thetaMArmInc m) false) (fullExpr (thetaMArmInc m) true) := by
  let Prem := oneSourcePremM I O Sinks
  have hStart : GenInvTNEq (thetaMArmInc m) Prem
      (fullExpr (thetaMArmInc m) false) (evalCutState I O (startState I O)) := by
    refine (cutStateExpr_plain_eq_fullExpr false).symm.trans (cutStateExpr_congr fun i => ?_)
    by_cases hiO : i ∈ O
    · simp [cutArmSpec, hiO]; exact .refl _
    · by_cases hiI : i ∈ I <;> simp [cutArmSpec, startState, hiO, hiI] <;> exact .refl _
  have hWalk : ∀ {v₁ v₂ : CutState I O}, CutPath I O Sinks v₁ v₂ →
      GenInvTNEq (thetaMArmInc m) Prem (evalCutState I O v₁) (evalCutState I O v₂) := by
    intro v₁ v₂ p
    induction p with
    | nil _ => exact .refl _
    | cons J hJ hFire _ ih => exact (oneSource_fire_genInvTNEq I O Sinks J hJ hFire).trans ih
  let endSpec : Fin m → ArmSpec := fun i => if i ∈ O \ I then .plain false else .plain true
  have hEndSrc : GenInvTNEq (thetaMArmInc m) Prem
      (evalCutState I O (endState I O)) (cutStateExpr m true true endSpec) :=
    cutSourceRecolor I (sourceScope_mem_oneSourcePremM I O Sinks) [] List.nodup_nil
      (fun _ h => absurd h (by simp)) false true true (fun _ => false) (fun _ => false)
      (cutArmSpec I O (endState I O).2) endSpec
      (fun i hiI => by by_cases hiO : i ∈ O <;> simp [cutArmSpec, endState, hiO, hiI, leftArmSpec])
      (fun i hiI => by simp [endSpec, leftArmSpec, hiI])
      (fun i hiNotI => by by_cases hiO : i ∈ O <;> simp [cutArmSpec, endState, endSpec, hiO, hiNotI])
  have hEndObs : GenInvTNEq (thetaMArmInc m) Prem
      (cutStateExpr m true true endSpec) (cutStateExpr m true true (fun _ => .plain true)) := by
    apply cutStateExpr_congr; intro i
    by_cases hi : i ∈ O \ I
    · have hiO : i ∈ O := (Finset.mem_sdiff.mp hi).1
      simp only [endSpec, hi, ↓reduceIte, armSpecExpr]
      exact observedAxis_lift_endpointSwap i (midScope_mem_oneSourcePremM I O Sinks hiO) false true
    · simp only [endSpec, hi, ↓reduceIte]; exact .refl _
  exact hStart.trans ((hWalk path).trans (hEndSrc.trans (hEndObs.trans (cutStateExpr_plain_eq_fullExpr true))))

end PureCompiler

/-! ==========================================================================
## Section 3 — Disconnected-State Width-`≤ 3` Separating Twin Over Every Field
========================================================================== -/

section DisconnectedTwin

private abbrev twinDim {m : ℕ} (I O : Finset (Fin m)) (l : Fin m × Bool) : ℕ :=
  if l.2 then labelDim I O l.1
  else if l.1 ∈ O then 1 else if l.1 ∈ I then 2 else 1

private abbrev TwinDom {m : ℕ} (I O : Finset (Fin m)) (l : Fin m × Bool) : Type :=
  Fin (twinDim I O l)

private lemma twinDim_le_three {m : ℕ} (I O : Finset (Fin m)) (l : Fin m × Bool) :
    twinDim I O l ≤ 3 := by
  rcases l with ⟨i, b⟩
  cases b <;> by_cases hO : i ∈ O <;> by_cases hI : i ∈ I <;> simp [twinDim, labelDim, hO, hI]

/-- **HEADLINE THEOREM 2 (`oneSource_disconnected_twin_le3`):**
Whenever `endState I O` is NOT reachable from `startState I O` in the `CutState I O` graph,
the explicit `0/1` basis realization (dimension `2 → 3` on `i ∈ I \ O`, `1 → 2` on `i ∉ I ∪ O`,
`1 → 1` identity on `i ∈ O`, component-indicator sinks) gives a width-`≤ 3` separating twin
(targets `1 ≠ 0`) over EVERY field `K` (in particular `ℚ`, `ℝ`, `ℂ`). -/
theorem oneSource_disconnected_twin_le3 (K : Type) [Field K] {m : ℕ}
    (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (hUnreach : ¬ CutReachable I O Sinks (startState I O) (endState I O)) :
    TwinLE K (thetaMArmInc m) (oneSourceFixedPrem I Sinks O) 3 := by
  classical
  let Dom : Fin m × Bool → Type := TwinDom I O
  let shift (world : Bool) (i : Fin m) : ℕ := if world ∧ i ∉ O then 1 else 0
  let srcF (world : Bool) (x : ∀ i : Fin m, Dom (i, false)) : K :=
    if ∀ i : Fin m, (x i).val = if !world ∧ i ∈ I \ O then 1 else 0 then 1 else 0
  let armF (world : Bool) (i : Fin m) (a : Dom (i, false)) (b : Dom (i, true)) : K :=
    if b.val = a.val + shift world i then 1 else 0
  let snkF (world : Bool) (y : ∀ i : Fin m, Dom (i, true)) : K :=
    if CutReachable I O Sinks (startState I O) (world, y) then 1 else 0
  let T (world : Bool) := mkThetaTN (srcF world) (snkF world) (armF world)
  have hOffZero : ∀ (b : LegAssign Dom (boundaryLegs (thetaMArmInc m) (sourceScope I))) (i : Fin m) (hi : i ∉ I),
      (b ⟨(i, false), (mem_boundaryLegs_sourceScope I (i, false)).mpr (by simp [hi])⟩).val = 0 := by
    intro b i hi
    have hlt := (b ⟨(i, false), (mem_boundaryLegs_sourceScope I (i, false)).mpr (by simp [hi])⟩).isLt
    by_cases hO : i ∈ O <;>
      simp only [Dom, twinDim, Bool.false_eq_true, ↓reduceIte, hO, hi] at hlt <;> omega
  have hObsZero : ∀ (i : Fin m), i ∈ O → ∀ (z : Dom (i, true)), z.val = 0 := by
    intro i hO z; have hlt := z.isLt
    simp only [twinDim, labelDim, hO, ↓reduceIte] at hlt; omega
  have hObsInZero : ∀ (i : Fin m), i ∈ O → ∀ (z : Dom (i, false)), z.val = 0 := by
    intro i hO z; have hlt := z.isLt
    simp only [twinDim, Bool.false_eq_true, ↓reduceIte, hO] at hlt; omega
  refine ⟨Dom, inferInstance, inferInstance, fun l => by
      dsimp only [Dom, TwinDom]; rw [Fintype.card_fin]; exact twinDim_le_three I O l, T false, T true, ?_, ?_⟩
  · intro A hA
    simp only [oneSourceFixedPrem, sepHubPremM, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton] at hA
    rcases hA with (⟨U, hUI, rfl⟩ | ⟨J, hJ, rfl⟩) | ⟨i, hiO, rfl⟩
    · -- Source premise `sourceScope I`: both worlds evaluate to the same indicator
      rw [hUI]
      funext b
      rw [evalSubTNK_thetaMArm_sourceScope, evalSubTNK_thetaMArm_sourceScope]
      have hSrcEval : ∀ world : Bool,
          (∑ w : (∀ i : ↥I, Dom (i.1, false)),
            thetaSrc (T world) (fun i => if h : i ∈ I then w ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope I (i, false)).mpr (by simp [h])⟩) *
            ∏ i : ↥I, thetaArm (T world) i.1 (w i)
              (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope I (i.1, true)).mpr (by simp [i.2])⟩)) =
          if ∀ i : ↥I, i.1 ∉ O →
            (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope I (i.1, true)).mpr (by simp [i.2])⟩).val = 1
          then 1 else 0 := by
        intro world
        let wStar : ∀ i : ↥I, Dom (i.1, false) := fun i =>
          if h : !world ∧ i.1 ∉ O then ⟨1, by dsimp only [Dom, TwinDom, twinDim]; simp [h.2, i.2]⟩
          else ⟨0, by dsimp only [Dom, TwinDom, twinDim]; by_cases hO : i.1 ∈ O <;> simp [hO, i.2]⟩
        rw [Finset.sum_eq_single wStar]
        · rw [thetaSrc_mkThetaTN]
          have hS : srcF world (fun i => if h : i ∈ I then wStar ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope I (i, false)).mpr (by simp [h])⟩) = 1 := by
            simp only [srcF, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
            intro i; by_cases hi : i ∈ I
            · cases world
              · by_cases hO : i ∈ O <;> simp [hi, hO, wStar]
              · simp [hi, wStar]
            · simp only [hi, ↓reduceDIte, Finset.mem_sdiff, false_and, and_false, ↓reduceIte]
              exact hOffZero b i hi
          rw [hS, one_mul]
          split_ifs with hall
          · apply Finset.prod_eq_one; intro i _
            rw [thetaArm_mkThetaTN]
            by_cases hO : i.1 ∈ O
            · have hb0 := hObsZero i.1 hO (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope I (i.1, true)).mpr (by simp [i.2])⟩)
              cases world <;> simp [armF, shift, wStar, hO, hb0]
            · have hb1 := hall i hO
              cases world <;> simp [armF, shift, wStar, hO, hb1]
          · have hEx : ∃ i : ↥I, i.1 ∉ O ∧
                (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope I (i.1, true)).mpr (by simp [i.2])⟩).val ≠ 1 := by
              by_contra hNo; exact hall fun i hiO => by by_contra hne; exact hNo ⟨i, hiO, hne⟩
            rcases hEx with ⟨i₀, hi₀O, hne1⟩
            apply Finset.prod_eq_zero (Finset.mem_univ i₀)
            rw [thetaArm_mkThetaTN]; cases world <;> simp [armF, shift, wStar, hi₀O, hne1]
        · intro w _ hne
          have hS0 : thetaSrc (T world) (fun i => if h : i ∈ I then w ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope I (i, false)).mpr (by simp [h])⟩) = 0 := by
            rw [thetaSrc_mkThetaTN]; simp only [srcF, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hall; apply hne; funext ⟨i, hi⟩; apply Fin.ext
            have h := hall i
            cases world
            · by_cases hO : i ∈ O <;> simpa [hi, hO, wStar] using h
            · simpa [hi, wStar] using h
          rw [hS0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hSrcEval false, hSrcEval true]
    · -- Sink premise `sinkScope J` (`J ∈ Sinks`): firing edge preserves component indicator
      funext b
      rw [evalSubTNK_thetaMArm_sinkScope, evalSubTNK_thetaMArm_sinkScope]
      let pOf (world : Bool) : ∀ i : Fin m, ArmLabel I O i := fun i =>
        if hJ' : i ∈ J then
          if hO : i ∈ O then ⟨0, by simp [labelDim, hO]⟩
          else ⟨(b ⟨(i, false), (mem_boundaryLegs_sinkScope J (i, false)).mpr (by simp [hJ'])⟩).val +
              shift world i, by
            have hlt' : (b ⟨(i, false), (mem_boundaryLegs_sinkScope J (i, false)).mpr (by simp [hJ'])⟩).val <
                if i ∈ I then 2 else 1 := by
              simpa only [Dom, twinDim, Bool.false_eq_true, hO, ↓reduceIte] using
                (b ⟨(i, false), (mem_boundaryLegs_sinkScope J (i, false)).mpr (by simp [hJ'])⟩).isLt
            have hSh : shift world i ≤ 1 := by dsimp only [shift]; split_ifs <;> omega
            have hLbl : labelDim I O i = if i ∈ I then 3 else 2 := by simp only [labelDim, hO, ↓reduceIte]
            rw [hLbl]; split_ifs at hlt' ⊢ <;> omega⟩
        else b ⟨(i, true), (mem_boundaryLegs_sinkScope J (i, true)).mpr (by simp [hJ'])⟩
      have hSnkEval : ∀ world : Bool,
          (∑ w : (∀ i : ↥J, Dom (i.1, true)),
            thetaSnk (T world) (fun i => if h : i ∈ J then w ⟨i, h⟩
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope J (i, true)).mpr (by simp [h])⟩) *
            ∏ i : ↥J, thetaArm (T world) i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope J (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
          snkF world (pOf world) := by
        intro world
        let wStar : ∀ i : ↥J, Dom (i.1, true) := fun i => pOf world i.1
        rw [Finset.sum_eq_single wStar]
        · have hEqP : (fun i : Fin m => if h : i ∈ J then wStar ⟨i, h⟩
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope J (i, true)).mpr (by simp [h])⟩) = pOf world := by
            funext i; by_cases hi : i ∈ J <;> simp [hi, wStar, pOf]
          rw [thetaSnk_mkThetaTN, hEqP]
          have hProd1 : (∏ i : ↥J, thetaArm (T world) i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope J (i.1, false)).mpr (by simp [i.2])⟩) (wStar i)) = 1 := by
            apply Finset.prod_eq_one; intro i _
            rw [thetaArm_mkThetaTN]
            by_cases hO : i.1 ∈ O
            · have hb0 := hObsInZero i.1 hO (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope J (i.1, false)).mpr (by simp [i.2])⟩)
              simp [armF, shift, wStar, pOf, hO, hb0]
            · simp [armF, wStar, pOf, hO]
          rw [hProd1, mul_one]
        · intro w _ hne
          have hEx : ∃ i : ↥J, w i ≠ wStar i := Classical.not_forall.mp (fun hall => hne (funext hall))
          rcases hEx with ⟨i₀, hi₀⟩
          have hZero : thetaArm (T world) i₀.1
              (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope J (i₀.1, false)).mpr (by simp [i₀.2])⟩) (w i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp only [armF, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hVal; apply hi₀; apply Fin.ext
            by_cases hO : i₀.1 ∈ O
            · rw [hObsZero i₀.1 hO (w i₀)]; simp [wStar, pOf, hO]
            · simp only [wStar, pOf, i₀.2, hO, ↓reduceDIte]; exact hVal
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hSnkEval false, hSnkEval true]
      have hStep : ∀ i : Fin m, (pOf true i).val = (pOf false i).val + if i ∈ J \ O then 1 else 0 := by
        intro i; by_cases hiJ : i ∈ J
        · by_cases hiO : i ∈ O <;> simp [pOf, shift, hiJ, hiO]
        · simp [pOf, hiJ]
      have hIff : CutReachable I O Sinks (startState I O) (false, pOf false) ↔
          CutReachable I O Sinks (startState I O) (true, pOf true) :=
        ⟨fun h => h.tail ⟨J, hJ, Or.inl ⟨rfl, rfl, hStep⟩⟩,
         fun h => h.tail ⟨J, hJ, Or.inr ⟨rfl, rfl, hStep⟩⟩⟩
      simp only [snkF, hIff]
    · -- Midpoint singleton premise `{mArmSite i}` (`i ∈ O`): both worlds are identical
      funext b
      rw [evalSubTNK_thetaMArm_armSingleton, evalSubTNK_thetaMArm_armSingleton,
          thetaArm_mkThetaTN, thetaArm_mkThetaTN]
      simp [armF, shift, hiO]
  · -- Full contraction separation: world 0 evaluates to `1`, world 1 evaluates to `0`
    intro hEq
    have hVal := congrFun hEq emptyLegAssign
    rw [evalFullTNK_thetaMArm, evalFullTNK_thetaMArm] at hVal
    have hFullEval : ∀ world : Bool,
        (∑ x : (∀ i : Fin m, Dom (i, false)), ∑ y : (∀ i : Fin m, Dom (i, true)),
          thetaSrc (T world) x * thetaSnk (T world) y * ∏ i : Fin m, thetaArm (T world) i (x i) (y i)) =
        snkF world (if world then (endState I O).2 else (startState I O).2) := by
      intro world
      let xStar : ∀ i : Fin m, Dom (i, false) := fun i =>
        if h : !world ∧ i ∈ I \ O then ⟨1, by
          have ⟨hI, hO⟩ := Finset.mem_sdiff.mp h.2; dsimp only [Dom, TwinDom, twinDim]; simp [hO, hI]⟩
        else ⟨0, by dsimp only [Dom, TwinDom, twinDim]; by_cases hO : i ∈ O <;> by_cases hI : i ∈ I <;> simp [hO, hI]⟩
      let yStar : ∀ i : Fin m, Dom (i, true) := if world then (endState I O).2 else (startState I O).2
      have hyVal : ∀ i : Fin m, (yStar i).val = (xStar i).val + shift world i := by
        intro i; cases world
        · by_cases hO : i ∈ O <;> by_cases hI : i ∈ I <;> simp [yStar, xStar, shift, startState, hO, hI]
        · by_cases hO : i ∈ O <;> simp [yStar, xStar, shift, endState, hO]
      rw [Finset.sum_eq_single xStar]
      · rw [Finset.sum_eq_single yStar]
        · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
          have hS : srcF world xStar = 1 := by
            simp only [srcF, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
            intro i; cases world
            · by_cases hO : i ∈ O <;> by_cases hI : i ∈ I <;> simp [xStar, hO, hI]
            · simp [xStar]
          have hA : (∏ i : Fin m, thetaArm (T world) i (xStar i) (yStar i)) = 1 := by
            apply Finset.prod_eq_one; intro i _
            rw [thetaArm_mkThetaTN]; simp [armF, hyVal i]
          rw [hS, one_mul, hA, mul_one]
        · intro y _ hne
          have hEx : ∃ i : Fin m, y i ≠ yStar i := Classical.not_forall.mp (fun hall => hne (funext hall))
          rcases hEx with ⟨i₀, hi₀⟩
          have hZero : thetaArm (T world) i₀ (xStar i₀) (y i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp only [armF, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hEqV; apply hi₀; apply Fin.ext; rw [hEqV, hyVal i₀]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hne
        apply Finset.sum_eq_zero; intro y _
        have hSrc0 : thetaSrc (T world) x = 0 := by
          rw [thetaSrc_mkThetaTN]; simp only [srcF, ite_eq_right_iff, one_ne_zero, imp_false]
          intro hall; apply hne; funext i; apply Fin.ext
          have h := hall i
          cases world
          · by_cases hO : i ∈ O <;> by_cases hI : i ∈ I <;> simpa [xStar, hO, hI] using h
          · simpa [xStar] using h
        rw [hSrc0, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hFullEval false, hFullEval true] at hVal
    have h0 : snkF false (startState I O).2 = 1 := by
      have hR : CutReachable I O Sinks (startState I O) (false, (startState I O).2) := .refl
      simp [snkF, hR]
    have h1 : snkF true (endState I O).2 = 0 := by
      have hNR : ¬ CutReachable I O Sinks (startState I O) (true, (endState I O).2) := hUnreach
      simp [snkF, hNR]
    simp only [Bool.false_eq_true, ↓reduceIte, h0, h1] at hVal
    exact one_ne_zero hVal

end DisconnectedTwin

/-! ==========================================================================
## Section 4 — Complete Equivalence, Universal Pure Compiler,
##             4-Arm `16,543,368` Corollary, & Owned-District ADMG Lift
========================================================================== -/

/-- **HEADLINE THEOREM 3A (`oneSource_entails_iff_reachable`):**
Over EVERY field `K` (including `ℚ`, `ℝ`, `ℂ`, and all positive-characteristic fields),
one-source theta entailment on `thetaMArmInc m` with observed midpoints `O` and sink masks
`Sinks` is equivalent to reachability from `startState I O` to `endState I O` in the finite
`CutState I O` graph. -/
theorem oneSource_entails_iff_reachable (K : Type) [Field K] {m : ℕ}
    (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))) :
    HyperTNEntailsK K (thetaMArmInc m) (oneSourcePremM I O Sinks) ↔
      CutReachable I O Sinks (startState I O) (endState I O) := by
  constructor
  · intro hEnt
    by_contra hUnreach
    exact (oneSource_disconnected_twin_le3 K I O Sinks hUnreach).not_hyperTNEntailsK hEnt
  · intro hReach
    rcases hReach.nonempty_cutPath with ⟨path⟩
    exact genInvTNEq_to_hyperTNEntailsK (oneSource_pathReplay_genInvTNEq I O Sinks path) K

/-- **HEADLINE THEOREM 3B (`oneSource_entails_to_genInvTNEq`):**
Universal pure fixed-leg compiler for arbitrary arm count `m : ℕ`, source mask `I`,
observed midpoints `O`, and sink masks `Sinks`: semantic entailment implies pure fixed-leg
`GenInvTNEq`. -/
theorem oneSource_entails_to_genInvTNEq {m : ℕ}
    (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (hEnt : HyperTNEntails (thetaMArmInc m) (oneSourcePremM I O Sinks)) :
    GenInvTNEq (thetaMArmInc m) (oneSourcePremM I O Sinks)
      (fullExpr (thetaMArmInc m) false) (fullExpr (thetaMArmInc m) true) := by
  have hReach : CutReachable I O Sinks (startState I O) (endState I O) :=
    (oneSource_entails_iff_reachable ℝ I O Sinks).mp (hyperTNEntailsK_real_iff.mpr hEnt)
  rcases hReach.nonempty_cutPath with ⟨path⟩
  exact oneSource_pathReplay_genInvTNEq I O Sinks path

/-- Field-independent equivalence: over ANY field `K`, one-source theta entailment is equivalent
to pure fixed-leg `GenInvTNEq`. -/
theorem oneSource_entailsK_iff_genInvTNEq (K : Type) [Field K] {m : ℕ}
    (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))) :
    HyperTNEntailsK K (thetaMArmInc m) (oneSourcePremM I O Sinks) ↔
      GenInvTNEq (thetaMArmInc m) (oneSourcePremM I O Sinks)
        (fullExpr (thetaMArmInc m) false) (fullExpr (thetaMArmInc m) true) := by
  constructor
  · intro hEnt
    have hReach := (oneSource_entails_iff_reachable K I O Sinks).mp hEnt
    rcases hReach.nonempty_cutPath with ⟨path⟩
    exact oneSource_pathReplay_genInvTNEq I O Sinks path
  · intro hEq
    exact genInvTNEq_to_hyperTNEntailsK hEq K

/-- **HEADLINE THEOREM 3C (`oneSource_fourArm_pure_all_16543368`):**
Direct connection to Module `#143` (`theta4_oneSource_labelledCounts`,
`theta4_oneSource_cutoff_two_real`, `theta4_oneSource_cutoff_two_complex`):
every entailing 4-arm one-source suite `(I, O, Sinks)` — all `16,543,368` labelled families out
of `2²⁴ = 16,777,216` — compiles into pure fixed-leg `GenInvTNEq` (and holds identically over
every field `K`), while every non-entailing suite fails at width `≤ 2` over both `ℝ` and `ℂ`. -/
theorem oneSource_fourArm_pure_all_16543368 :
    (∀ (I O : Finset (Fin 4)) (Sinks : Finset (Finset (Fin 4))),
      (HyperTNEntails (thetaMArmInc 4) (oneSourcePremM I O Sinks) ↔
        GenInvTNEq (thetaMArmInc 4) (oneSourcePremM I O Sinks)
          (fullExpr (thetaMArmInc 4) false) (fullExpr (thetaMArmInc 4) true)) ∧
      (∀ (K : Type) [Field K],
        HyperTNEntailsK K (thetaMArmInc 4) (oneSourcePremM I O Sinks) ↔
          CutReachable I O Sinks (startState I O) (endState I O)) ∧
      (¬ HyperTNEntailsK ℝ (thetaMArmInc 4) (oneSourcePremM I O Sinks) ↔
        TwinLE ℝ (thetaMArmInc 4) (oneSourceFixedPrem I Sinks O) 2) ∧
      (¬ HyperTNEntailsK ℂ (thetaMArmInc 4) (oneSourcePremM I O Sinks) ↔
        TwinLE ℂ (thetaMArmInc 4) (oneSourceFixedPrem I Sinks O) 2)) ∧
    (∃ (f0Ent f0R1 f0R21 f0R22 f1Ent f1R1 f2Ent f2R1 f3Ent f3R1 f4Ent f4R1 : ℕ),
      (f0Ent, f0R1, f0R21, f0R22) = (1000248, 48096, 176, 56) ∧
      (f1Ent, f1R1) = (4094400, 99904) ∧
      (f2Ent, f2R1) = (6222240, 69216) ∧
      (f3Ent, f3R1) = (4177920, 16384) ∧
      (f4Ent, f4R1) = (1048560, 16) ∧
      (f0Ent + f1Ent + f2Ent + f3Ent + f4Ent,
       f0R1 + f1R1 + f2R1 + f3R1 + f4R1,
       f0R21, f0R22) = (16543368, 233616, 176, 56) ∧
      16543368 + 233616 + 176 + 56 = 2 ^ 24) := by
  refine ⟨fun I O Sinks => ⟨?_, fun K _ => oneSource_entails_iff_reachable K I O Sinks,
    theta4_oneSource_cutoff_two_real I Sinks O,
    theta4_oneSource_cutoff_two_complex I Sinks O⟩, ?_⟩
  · exact ⟨oneSource_entails_to_genInvTNEq I O Sinks,
      fun h => hyperTNEntailsK_real_iff.mp (genInvTNEq_to_hyperTNEntailsK h ℝ)⟩
  · rcases theta4_oneSource_labelledCounts with ⟨h0, h1, h2, h3, h4, hTot, hSum⟩
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, hTot, hSum⟩

open CausalModel GeneralizedQ PartialScope TCCompleteness TCAllDomainGoal2AComplete in
/-- **HEADLINE THEOREM 3D (`owned_eqOnly_of_oneSourceTheta`):**
Owned-district ADMG realization lift via Module `#140`'s `owned_eqOnly_of_genInvTNEq`:
every entailing `m`-arm one-source theta family `(I, O, Sinks)` compiles into
`EqGeneralTNGenInvIdentifies` on its owned-incidence ADMG. -/
theorem owned_eqOnly_of_oneSourceTheta {m : ℕ}
    (owner : Fin m × Bool → Fin (m + 2))
    (hOwn : ∀ l, l ∈ thetaMArmInc m (owner l))
    (I O : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (hWF : IsWellFormedInternalPrem (thetaMArmInc m) (oneSourcePremM I O Sinks))
    (hEnt : HyperTNEntails (thetaMArmInc m) (oneSourcePremM I O Sinks)) :
    EqGeneralTNGenInvIdentifies (ownedIncidenceADMG (thetaMArmInc m) owner)
      ((oneSourcePremM I O Sinks).image (ownedInput owner))
      (ownedTarget (Fin (m + 2)) (Fin m × Bool)) ∅ :=
  owned_eqOnly_of_genInvTNEq (thetaMArmInc m) owner hOwn (oneSourcePremM I O Sinks) hWF
    (oneSource_entails_to_genInvTNEq I O Sinks hEnt)

end Causality.R17.OneSourcePureCompiler
