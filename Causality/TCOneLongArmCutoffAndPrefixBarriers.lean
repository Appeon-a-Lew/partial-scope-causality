import Causality.TCTheta222AndFigure8ClosedLobes
import Causality.TCPureSyntaxAndCharPCycles
import Causality.TCFieldEquivPointJoinAndSaturatedNoGo
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Module #141: One-Long-Arm Unrestricted Separate-Hub Cutoff, Singular vs. Invertible `Θ(3,2,2)` Separation, Prefix/Profinite Encoding Barriers, Two-Cap Unipotent No-Go, and Dumbbell Bridge Compression
(`TCOneLongArmCutoffAndPrefixBarriers`)

Formalizes Round 15c (`15c-singular-long-arm.md`, `15c-singular-witness.md`,
`15c-prefix-barrier.md`, `15c-masked-carrier.md`, `15c-dumbbell.md`) with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `Analysis` imports:

## Part 1 — One Arbitrarily Long Arm Separate-Hub `Θ(k, 2, ..., 2)` Cutoff (Singular & Rectangular)
- `oneLongThetaInc m r`, `OneLongSeparateTheta m r`, `ShortPencilShape r`, `OneLongRealization`.
- `longPrefix_wordTest_iff`: finite-control signed-count characterization allowing completely
  arbitrary singular and rectangular matrices along the long arm.
- `longPrefix_construct_ratTwin`: explicit finite prefix-quotient `{0, 1}` rational twin on
  `oneLongThetaInc m r` with explicit wire-dimension bound.
- `longPrefix_ratZeroOne_of_charZero_failure` & `longPrefix_charZero_entails_implies_allChar`:
  every failure (in char `0` or any positive char `p`) yields a rational `{0, 1}` witness; hence
  characteristic-0 entailment implies entailment in EVERY positive characteristic `p`.
- `oneLongSeparateTheta_effective_cutoff_of_linRep` & `oneLongSeparateTheta_unrestricted_cutoff`:
  effective linear-representation cutoff via `binaryFiberCount_diff_bound` and uniform char-0
  unrestricted cutoff on `oneLongThetaInc m r`.

## Part 2 — Singular vs. Invertible Separation on 6-Premise `Θ(3, 2, 2)`
- `theta322Inc`, `theta322SixPrem`.
- `theta322_sixPrem_invertible_entails`: over EVERY field `K`, all invertible arm realizations
  agreeing on the 6 premises agree on the full target.
- `theta322_sixPrem_entails_dim1`: over EVERY field `K`, `¬ TwinLE K theta322Inc theta322SixPrem 1`.
- `theta322_sixPrem_singular_twin_two`: explicit rational singular width-2 separating twin
  (`TwinLE ℚ theta322Inc theta322SixPrem 2`, 19 equal boundary entries, full targets `1 ≠ 2`).

## Part 3 — Prefix / Profinite Encoding Barriers
- `thetaPrefix_target_cancel`: exact double-coset cancellation normal form.
- `twoArm_prefix_fiberProduct`: plain two-arm prefix subgroup is a fiber product over a free group
  on non-basepoint connected components.
- `pairSurjective_lowerCentralSeries_le`, `pairSurjective_nilpotent_reduction`, and
  `threeArm_pairSurjective_abelian_reduction`: pair-surjectivity forces the `(r - 1)`-th lower
  central series into the subgroup, reducing to a nilpotent quotient of class `≤ r - 2` (and
  unconditionally to an abelian lattice test on 3 arms).
- `threeArm_mulTable_abelianization`: three-arm multiplication-table quotient is isomorphic to
  `Group.Abelianization Q` (with concrete `S₃` commutator corollary).

## Part 4 — Two-Cap Parity-Breaking Unipotent Block Injection No-Go
- `chainNilp`, `chainUnip`: `m × m` determinant-1 unipotent matrix (`m ≥ 3`) with
  `((1 + t N)^n) 0 0 = 1 + t^(m - 1) * n.choose (m - 1)`.
- `annihilator_choose_rootMult_ge` & `twoCap_unipotent_block_injection`: under
  `MaskedCarrierHypotheses`, appending opposite-sign `m × m` unipotent blocks preserves all
  premises and both original full targets while forcing root multiplicity `≥ m` at `1` and killing
  every projective torsion law `X^k - C lam`.
- `twoCap_fails_all_singleCap_parity`: explicit 4-site integrally span-saturated hypergraph and
  7-site genuine-base-gap hypergraph failing `EvenOffCapOddOnScope` for EVERY single cap `o` and
  EVERY `W`, yet satisfying `MaskedCarrierHypotheses`.

## Part 5 — Dumbbell Bridge Width-3 Compression & Two-Sided Open Unbounded Rank
- `dumbbellInc m n`, `EveryCrossInputClosesALobe`.
- `bridge_rank3_compression`, `bridge_completion_sharp_three`, and `dumbbell_bridge_width_three`:
  over EVERY field `K`, whenever every bridge-crossing premise closes a lobe, the bridge compresses
  to width `≤ 3` regardless of lobe dimensions, preserving all lobe wires, non-root tensors,
  premises, and both full target values.
- `dumbbell_twoSidedOpen_unbounded_rank`: explicit family on `dumbbellInc m n` (`m, n ≥ 2`) where
  reproducing the two-sided open crossing `{inl 0, inr 0}` entrywise forces bridge width `≥ d`
  for arbitrarily large `d`.
-/

set_option autoImplicit false

namespace Causality
namespace TCOneLongArmCutoffAndPrefixBarriers

open scoped BigOperators Matrix commutatorElement
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCRealificationAndAffRel
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTwoPortNoGoAndAbelianCompiler
open Causality.TCRationalTransportAndFieldAffRelNoGo
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCFieldEquivPointJoinAndSaturatedNoGo

/-! ==========================================================================
## Part 1 — One Arbitrarily Long Arm Separate-Hub `Θ(k, 2, ..., 2)` Cutoff
========================================================================== -/

section Part1OneLongSeparateTheta

/-! ### 1a. Hypergraph Topology `oneLongThetaInc m r` & Separate-Hub Premise Specification -/

/-- Sites of the generalized theta graph with one long path of `m` internal sites and `r` short
arms of length 2 (`1` internal site each). -/
inductive OneLongSite (m r : ℕ) : Type
  | src
  | snk
  | long (j : Fin m)
  | short (a : Fin r)
  deriving DecidableEq

/-- Legs (wires) of `oneLongThetaInc m r`: `m + 1` cuts along the long arm and input/output wires
for each of the `r` short arms. -/
inductive OneLongLeg (m r : ℕ) : Type
  | longWire (k : Fin (m + 1))
  | shortIn (a : Fin r)
  | shortOut (a : Fin r)
  deriving DecidableEq

private def oneLongSiteEquiv (m r : ℕ) :
    OneLongSite m r ≃ (Unit ⊕ Unit ⊕ Fin m ⊕ Fin r) where
  toFun
    | .src => Sum.inl ()
    | .snk => Sum.inr (Sum.inl ())
    | .long j => Sum.inr (Sum.inr (Sum.inl j))
    | .short a => Sum.inr (Sum.inr (Sum.inr a))
  invFun
    | Sum.inl () => .src
    | Sum.inr (Sum.inl ()) => .snk
    | Sum.inr (Sum.inr (Sum.inl j)) => .long j
    | Sum.inr (Sum.inr (Sum.inr a)) => .short a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | j | a <;> rfl

private def oneLongLegEquiv (m r : ℕ) :
    OneLongLeg m r ≃ (Fin (m + 1) ⊕ Fin r ⊕ Fin r) where
  toFun
    | .longWire k => Sum.inl k
    | .shortIn a => Sum.inr (Sum.inl a)
    | .shortOut a => Sum.inr (Sum.inr a)
  invFun
    | Sum.inl k => .longWire k
    | Sum.inr (Sum.inl a) => .shortIn a
    | Sum.inr (Sum.inr a) => .shortOut a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with k | a | a <;> rfl

instance instFintypeOneLongSite (m r : ℕ) : Fintype (OneLongSite m r) :=
  Fintype.ofEquiv _ (oneLongSiteEquiv m r).symm

instance instFintypeOneLongLeg (m r : ℕ) : Fintype (OneLongLeg m r) :=
  Fintype.ofEquiv _ (oneLongLegEquiv m r).symm

/-- Incidence map of the separate-hub theta graph with one path of `m` internal sites and `r`
length-2 short arms. -/
def oneLongThetaInc (m r : ℕ) : OneLongSite m r → Finset (OneLongLeg m r)
  | .src => insert (.longWire 0) (Finset.univ.image .shortIn)
  | .snk => insert (.longWire (Fin.last m)) (Finset.univ.image .shortOut)
  | .long j => {.longWire j.castSucc, .longWire j.succ}
  | .short a => {.shortIn a, .shortOut a}

/-- Every leg of `oneLongThetaInc m r` has degree `≤ 2` (in fact exactly `2`). -/
lemma oneLongThetaInc_deg_le_two (m r : ℕ) (l : OneLongLeg m r) :
    (Finset.univ.filter (fun e : OneLongSite m r => l ∈ oneLongThetaInc m r e)).card ≤ 2 := by
  cases l with
  | shortIn a =>
    have hSub : Finset.univ.filter (fun e : OneLongSite m r =>
        OneLongLeg.shortIn a ∈ oneLongThetaInc m r e) ⊆ {.src, .short a} := by
      intro e he
      have hmem := (Finset.mem_filter.mp he).2
      cases e with
      | src => simp
      | snk => simp [oneLongThetaInc] at hmem
      | long j => simp [oneLongThetaInc] at hmem
      | short a' =>
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
          OneLongLeg.shortIn.injEq, reduceCtorEq, or_false] at hmem
        subst hmem; simp
    exact le_trans (Finset.card_le_card hSub) (Finset.card_le_two)
  | shortOut a =>
    have hSub : Finset.univ.filter (fun e : OneLongSite m r =>
        OneLongLeg.shortOut a ∈ oneLongThetaInc m r e) ⊆ {.snk, .short a} := by
      intro e he
      have hmem := (Finset.mem_filter.mp he).2
      cases e with
      | src => simp [oneLongThetaInc] at hmem
      | snk => simp
      | long j => simp [oneLongThetaInc] at hmem
      | short a' =>
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
          OneLongLeg.shortOut.injEq, reduceCtorEq, false_or] at hmem
        subst hmem; simp
    exact le_trans (Finset.card_le_card hSub) (Finset.card_le_two)
  | longWire k =>
    by_cases hm : m = 0
    · subst hm
      have hSub : Finset.univ.filter (fun e : OneLongSite 0 r =>
          OneLongLeg.longWire k ∈ oneLongThetaInc 0 r e) ⊆ {.src, .snk} := by
        intro e he
        have hmem := (Finset.mem_filter.mp he).2
        cases e with
        | src => simp
        | snk => simp
        | long j => exact Fin.elim0 j
        | short a => simp [oneLongThetaInc] at hmem
      exact le_trans (Finset.card_le_card hSub) (Finset.card_le_two)
    · have hmPos : 0 < m := Nat.pos_of_ne_zero hm
      by_cases hk0 : k.val = 0
      · have hSub : Finset.univ.filter (fun e : OneLongSite m r =>
            OneLongLeg.longWire k ∈ oneLongThetaInc m r e) ⊆ {.src, .long ⟨0, hmPos⟩} := by
          intro e he
          have hmem := (Finset.mem_filter.mp he).2
          cases e with
          | src => simp
          | snk =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hmem
            have := congrArg Fin.val hmem
            simp only [Fin.val_last] at this; omega
          | long j =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
              OneLongLeg.longWire.injEq] at hmem
            rcases hmem with h1 | h2
            · have hv := congrArg Fin.val h1
              simp only [Fin.val_castSucc] at hv
              have hj : j = ⟨0, hmPos⟩ := Fin.ext (by dsimp only; omega)
              rw [hj]; simp
            · have hv := congrArg Fin.val h2
              simp only [Fin.val_succ] at hv; omega
          | short a => simp [oneLongThetaInc] at hmem
        exact le_trans (Finset.card_le_card hSub) (Finset.card_le_two)
      · by_cases hkm : k.val = m
        · have hm1 : m - 1 < m := by omega
          have hSub : Finset.univ.filter (fun e : OneLongSite m r =>
              OneLongLeg.longWire k ∈ oneLongThetaInc m r e) ⊆
              {.snk, .long ⟨m - 1, hm1⟩} := by
            intro e he
            have hmem := (Finset.mem_filter.mp he).2
            cases e with
            | src =>
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
                true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hmem
              have := congrArg Fin.val hmem
              simp only [Fin.val_zero] at this; omega
            | snk => simp
            | long j =>
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
                OneLongLeg.longWire.injEq] at hmem
              rcases hmem with h1 | h2
              · have hv := congrArg Fin.val h1
                simp only [Fin.val_castSucc] at hv; have := j.isLt; omega
              · have hv := congrArg Fin.val h2
                simp only [Fin.val_succ] at hv
                have hj : j = ⟨m - 1, hm1⟩ := Fin.ext (by dsimp only; omega)
                rw [hj]; simp
            | short a => simp [oneLongThetaInc] at hmem
          exact le_trans (Finset.card_le_card hSub) (Finset.card_le_two)
        · have hklt : k.val < m := by have := k.isLt; omega
          have hk1 : k.val - 1 < m := by omega
          have hSub : Finset.univ.filter (fun e : OneLongSite m r =>
              OneLongLeg.longWire k ∈ oneLongThetaInc m r e) ⊆
              {.long ⟨k.val - 1, hk1⟩, .long ⟨k.val, hklt⟩} := by
            intro e he
            have hmem := (Finset.mem_filter.mp he).2
            cases e with
            | src =>
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
                true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hmem
              have := congrArg Fin.val hmem
              simp only [Fin.val_zero] at this; omega
            | snk =>
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
                true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hmem
              have := congrArg Fin.val hmem
              simp only [Fin.val_last] at this; omega
            | long j =>
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
                OneLongLeg.longWire.injEq] at hmem
              rcases hmem with h1 | h2
              · have hv := congrArg Fin.val h1
                simp only [Fin.val_castSucc] at hv
                have hj : j = ⟨k.val, hklt⟩ := Fin.ext (by dsimp only; omega)
                rw [hj]; simp
              · have hv := congrArg Fin.val h2
                simp only [Fin.val_succ] at hv
                have hj : j = ⟨k.val - 1, hk1⟩ := Fin.ext (by dsimp only; omega)
                rw [hj]; simp
            | short a => simp [oneLongThetaInc] at hmem
          exact le_trans (Finset.card_le_card hSub) (Finset.card_le_two)

/-- A connected separate-hub premise family on `oneLongThetaInc m r`:
- `intervals`: observed contiguous non-hub intervals `[i, j)` along the long arm (`i < j`),
- `fixedShort`: observed short-arm singletons `{short a}`,
- `srcPrems`: source-hub premises `(j, U)` taking prefix `0 .. j-1` on the long arm and `U` on short arms,
- `snkPrems`: sink-hub premises `(j, U)` taking suffix `j .. m-1` on the long arm and `U` on short arms. -/
structure OneLongSeparateTheta (m r : ℕ) where
  intervals : Finset (Fin (m + 1) × Fin (m + 1))
  intervals_lt : ∀ p ∈ intervals, p.1.val < p.2.val
  fixedShort : Fin r → Bool
  srcPrems : Finset (Fin (m + 1) × Finset (Fin r))
  snkPrems : Finset (Fin (m + 1) × Finset (Fin r))

/-- Long-arm interval scope `{long k | i ≤ k < j}`. -/
def longIntervalScope {m r : ℕ} (i j : Fin (m + 1)) : Finset (OneLongSite m r) :=
  (Finset.univ.filter (fun k : Fin m => i.val ≤ k.val ∧ k.val < j.val)).image .long

/-- Source-hub prefix scope `{src} ∪ {long k | k < j} ∪ {short a | a ∈ U}`. -/
def srcPrefixScope {m r : ℕ} (j : Fin (m + 1)) (U : Finset (Fin r)) : Finset (OneLongSite m r) :=
  insert .src (((Finset.univ.filter (fun k : Fin m => k.val < j.val)).image .long) ∪
    (U.image .short))

/-- Sink-hub suffix scope `{snk} ∪ {long k | j ≤ k} ∪ {short a | a ∈ U}`. -/
def snkSuffixScope {m r : ℕ} (j : Fin (m + 1)) (U : Finset (Fin r)) : Finset (OneLongSite m r) :=
  insert .snk (((Finset.univ.filter (fun k : Fin m => j.val ≤ k.val)).image .long) ∪
    (U.image .short))

/-- Exact-boundary premise factor sets determined by `P : OneLongSeparateTheta m r`. -/
def OneLongSeparateTheta.toPremSet {m r : ℕ} (P : OneLongSeparateTheta m r) :
    Finset (Finset (OneLongSite m r)) :=
  (P.intervals.image (fun p => longIntervalScope p.1 p.2)) ∪
  ((Finset.univ.filter (fun a : Fin r => P.fixedShort a = true)).image (fun a => {.short a})) ∪
  (P.srcPrems.image (fun p => srcPrefixScope p.1 p.2)) ∪
  (P.snkPrems.image (fun p => snkSuffixScope p.1 p.2))

private lemma reflTransGen_symm_of_symm {α : Type} {R : α → α → Prop}
    (hSymm : ∀ {a b}, R a b → R b a) {a b : α} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head (hSymm hstep) ih

lemma longIntervalScope_isFactorConn {m r : ℕ} {i j : Fin (m + 1)} (hij : i.val < j.val) :
    IsFactorConn (oneLongThetaInc m r) (longIntervalScope (r := r) i j) := by
  have hiLt : i.val < m := by have := j.isLt; omega
  refine ⟨⟨.long ⟨i.val, hiLt⟩, Finset.mem_image.mpr
    ⟨⟨i.val, hiLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij⟩, rfl⟩⟩, ?_⟩
  intro u hu v hv
  rcases Finset.mem_image.mp hu with ⟨ku, hku, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨kv, hkv, rfl⟩
  have hkuB := (Finset.mem_filter.mp hku).2
  have hkvB := (Finset.mem_filter.mp hkv).2
  have hStep : ∀ (a b : Fin m), i.val ≤ a.val → b.val < j.val → a.val ≤ b.val →
      Relation.ReflTransGen
        (fun u v => u ∈ longIntervalScope (r := r) i j ∧ v ∈ longIntervalScope (r := r) i j ∧
          FactorAdj (oneLongThetaInc m r) u v)
        (.long a) (.long b) := by
    intro a b ha hb hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a b with
    | zero =>
      have habEq : a = b := Fin.ext (by omega)
      subst habEq; exact .refl
    | succ d ih =>
      have ha1Lt : a.val + 1 < m := by have := b.isLt; omega
      let a' : Fin m := ⟨a.val + 1, ha1Lt⟩
      have hAdj : (OneLongSite.long a : OneLongSite m r) ∈ longIntervalScope (r := r) i j ∧
          OneLongSite.long a' ∈ longIntervalScope (r := r) i j ∧
          FactorAdj (oneLongThetaInc m r) (.long a) (.long a') := by
        refine ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, by omega⟩, rfl⟩,
          Finset.mem_image.mpr ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a']; omega, by dsimp [a']; omega⟩, rfl⟩,
          ⟨.longWire a.succ, Finset.mem_inter.mpr ⟨by simp [oneLongThetaInc], ?_⟩⟩⟩
        have hEq : a'.castSucc = a.succ := Fin.ext (by simp [a'])
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
        exact Or.inl hEq.symm
      exact .head hAdj (ih a' b (by dsimp [a']; omega) hb (by dsimp [a']; omega) (by dsimp [a']; omega))
  by_cases hle : ku.val ≤ kv.val
  · exact hStep ku kv hkuB.1 hkvB.2 hle
  · exact reflTransGen_symm_of_symm
      (fun hstep => ⟨hstep.2.1, hstep.1, factorAdj_symm _ hstep.2.2⟩)
      (hStep kv ku hkvB.1 hkuB.2 (by omega))

lemma srcPrefixScope_isFactorConn {m r : ℕ} (j : Fin (m + 1)) (U : Finset (Fin r)) :
    IsFactorConn (oneLongThetaInc m r) (srcPrefixScope (r := r) j U) := by
  have hSrcMem : (OneLongSite.src : OneLongSite m r) ∈ srcPrefixScope j U := Finset.mem_insert_self _ _
  have hToSrc : ∀ u ∈ srcPrefixScope (r := r) j U,
      Relation.ReflTransGen
        (fun x y => x ∈ srcPrefixScope (r := r) j U ∧ y ∈ srcPrefixScope (r := r) j U ∧
          FactorAdj (oneLongThetaInc m r) x y) .src u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hrest
    · exact .refl
    · rcases Finset.mem_union.mp hrest with hL | hS
      · rcases Finset.mem_image.mp hL with ⟨k, hk, rfl⟩
        have hkj : k.val < j.val := (Finset.mem_filter.mp hk).2
        have hInd : ∀ n : ℕ, ∀ (hn : n < m), n < j.val →
            Relation.ReflTransGen
              (fun x y => x ∈ srcPrefixScope (r := r) j U ∧ y ∈ srcPrefixScope (r := r) j U ∧
                FactorAdj (oneLongThetaInc m r) x y)
              .src (.long ⟨n, hn⟩) := by
          intro n; induction n with
          | zero =>
            intro hn h0j
            refine .single ⟨hSrcMem, Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0j⟩, rfl⟩)),
              ⟨.longWire 0, Finset.mem_inter.mpr ⟨by simp [oneLongThetaInc], ?_⟩⟩⟩
            have h0 : (⟨0, hn⟩ : Fin m).castSucc = 0 := Fin.ext rfl
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
            exact Or.inl h0.symm
          | succ n ih =>
            intro hn hnj
            have hn' : n < m := by omega
            have hAdj : (OneLongSite.long ⟨n, hn'⟩ : OneLongSite m r) ∈ srcPrefixScope (r := r) j U ∧
                OneLongSite.long ⟨n + 1, hn⟩ ∈ srcPrefixScope (r := r) j U ∧
                FactorAdj (oneLongThetaInc m r) (.long ⟨n, hn'⟩) (.long ⟨n + 1, hn⟩) := by
              refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨n, hn'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)),
                Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨n + 1, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩, rfl⟩)),
                ⟨.longWire (⟨n, hn'⟩ : Fin m).succ, Finset.mem_inter.mpr ⟨by simp [oneLongThetaInc], ?_⟩⟩⟩
              have hEq : (⟨n + 1, hn⟩ : Fin m).castSucc = (⟨n, hn'⟩ : Fin m).succ := Fin.ext rfl
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
              exact Or.inl hEq.symm
            exact (ih hn' (by omega)).tail hAdj
        exact hInd k.val k.isLt hkj
      · rcases Finset.mem_image.mp hS with ⟨a, ha, rfl⟩
        exact .single ⟨hSrcMem, Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, ha, rfl⟩)),
          ⟨.shortIn a, Finset.mem_inter.mpr ⟨by simp [oneLongThetaInc], by simp [oneLongThetaInc]⟩⟩⟩
  refine ⟨⟨.src, hSrcMem⟩, fun u hu v hv => ?_⟩
  have h1 := hToSrc u hu
  have h2 := hToSrc v hv
  have h1rev := reflTransGen_symm_of_symm
    (fun hstep => ⟨hstep.2.1, hstep.1, factorAdj_symm _ hstep.2.2⟩) h1
  exact h1rev.trans h2

lemma snkSuffixScope_isFactorConn {m r : ℕ} (j : Fin (m + 1)) (U : Finset (Fin r)) :
    IsFactorConn (oneLongThetaInc m r) (snkSuffixScope (r := r) j U) := by
  have hSnkMem : (OneLongSite.snk : OneLongSite m r) ∈ snkSuffixScope j U := Finset.mem_insert_self _ _
  have hToSnk : ∀ u ∈ snkSuffixScope (r := r) j U,
      Relation.ReflTransGen
        (fun x y => x ∈ snkSuffixScope (r := r) j U ∧ y ∈ snkSuffixScope (r := r) j U ∧
          FactorAdj (oneLongThetaInc m r) x y) .snk u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hrest
    · exact .refl
    · rcases Finset.mem_union.mp hrest with hL | hS
      · rcases Finset.mem_image.mp hL with ⟨k, hk, rfl⟩
        have hjk : j.val ≤ k.val := (Finset.mem_filter.mp hk).2
        have hInd : ∀ d : ℕ, ∀ (k : Fin m), j.val ≤ k.val → k.val + 1 + d = m →
            Relation.ReflTransGen
              (fun x y => x ∈ snkSuffixScope (r := r) j U ∧ y ∈ snkSuffixScope (r := r) j U ∧
                FactorAdj (oneLongThetaInc m r) x y)
              .snk (.long k) := by
          intro d; induction d with
          | zero =>
            intro k hjk hEq
            refine .single ⟨hSnkMem, Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩)),
              ⟨.longWire (Fin.last m), Finset.mem_inter.mpr ⟨by simp [oneLongThetaInc], ?_⟩⟩⟩
            have hLast : k.succ = Fin.last m := Fin.ext (by simp; omega)
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
            exact Or.inr hLast.symm
          | succ d ih =>
            intro k hjk hEq
            have hk1Lt : k.val + 1 < m := by omega
            let k' : Fin m := ⟨k.val + 1, hk1Lt⟩
            have hAdj : (OneLongSite.long k' : OneLongSite m r) ∈ snkSuffixScope (r := r) j U ∧
                OneLongSite.long k ∈ snkSuffixScope (r := r) j U ∧
                FactorAdj (oneLongThetaInc m r) (.long k') (.long k) := by
              refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k']; omega⟩, rfl⟩)),
                Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩)),
                ⟨.longWire k.succ, Finset.mem_inter.mpr ⟨?_, by simp [oneLongThetaInc]⟩⟩⟩
              have hEq' : k'.castSucc = k.succ := Fin.ext (by simp [k'])
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
              exact Or.inl hEq'.symm
            exact (ih k' (by dsimp [k']; omega) (by dsimp [k']; omega)).tail hAdj
        exact hInd (m - (k.val + 1)) k hjk (by have := k.isLt; omega)
      · rcases Finset.mem_image.mp hS with ⟨a, ha, rfl⟩
        exact .single ⟨hSnkMem, Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, ha, rfl⟩)),
          ⟨.shortOut a, Finset.mem_inter.mpr ⟨by simp [oneLongThetaInc], by simp [oneLongThetaInc]⟩⟩⟩
  refine ⟨⟨.snk, hSnkMem⟩, fun u hu v hv => ?_⟩
  have h1 := hToSnk u hu
  have h2 := hToSnk v hv
  have h1rev := reflTransGen_symm_of_symm
    (fun hstep => ⟨hstep.2.1, hstep.1, factorAdj_symm _ hstep.2.2⟩) h1
  exact h1rev.trans h2

lemma oneLongSeparateTheta_toPremSet_conn {m r : ℕ} (P : OneLongSeparateTheta m r) :
    ∀ A ∈ P.toPremSet, IsFactorConn (oneLongThetaInc m r) A := by
  intro A hA
  unfold OneLongSeparateTheta.toPremSet at hA
  rcases Finset.mem_union.mp hA with h123 | h4
  · rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
        exact longIntervalScope_isFactorConn (P.intervals_lt p hp)
      · rcases Finset.mem_image.mp h2 with ⟨a, _, rfl⟩
        exact ⟨⟨.short a, Finset.mem_singleton_self _⟩, fun u hu v hv => by
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]⟩
    · rcases Finset.mem_image.mp h3 with ⟨p, _, rfl⟩
      exact srcPrefixScope_isFactorConn p.1 p.2
  · rcases Finset.mem_image.mp h4 with ⟨p, _, rfl⟩
    exact snkSuffixScope_isFactorConn p.1 p.2

/-! ### 1b. `r`-Arm Short-Pencil Shapes & Finite-Control Word-Test Engine -/

/-- Partial-shift + commuting-unit shape on the `r` short arms of `oneLongThetaInc m r`. -/
structure ShortPencilShape (r : ℕ) where
  InIdx : Fin r → Type
  OutIdx : Fin r → Type
  instFinIn : ∀ a, Fintype (InIdx a)
  instDecIn : ∀ a, DecidableEq (InIdx a)
  instFinOut : ∀ a, Fintype (OutIdx a)
  instDecOut : ∀ a, DecidableEq (OutIdx a)
  mapArm : Bool → ∀ a : Fin r, InIdx a → Option (OutIdx a)
  mapArm_inj : ∀ b a i₁ i₂ j, mapArm b a i₁ = some j → mapArm b a i₂ = some j → i₁ = i₂
  isUnit : Fin r → Bool
  isFixed : Fin r → Bool
  fixed_spec : ∀ a, isFixed a = true → isUnit a = false ∧ mapArm false a = mapArm true a

attribute [instance] ShortPencilShape.instFinIn ShortPencilShape.instDecIn
  ShortPencilShape.instFinOut ShortPencilShape.instDecOut

abbrev ShortSrcIdx {r : ℕ} (S : ShortPencilShape r) : Type := ∀ a : Fin r, S.InIdx a
abbrev ShortSnkIdx {r : ℕ} (S : ShortPencilShape r) : Type := ∀ a : Fin r, S.OutIdx a

/-- Unit-arm indicator vector on `U ⊆ Fin r`. -/
def shortUnitInd {r : ℕ} (S : ShortPencilShape r) (U : Finset (Fin r)) : Fin r → ℤ :=
  fun a => if a ∈ U ∧ S.isUnit a = true then 1 else 0

/-- Signed exponent shift when flipping hub color `b` to `!b` on short subset `U`. -/
def shortUnitDiff {r : ℕ} (S : ShortPencilShape r) (U : Finset (Fin r)) (b : Bool) : Fin r → ℤ :=
  if b then -shortUnitInd S U else shortUnitInd S U

/-- Target exponent vector on the `r` short arms in world `b`. -/
def shortTargetExp {r : ℕ} (S : ShortPencilShape r) (b : Bool) : Fin r → ℤ :=
  if b then shortUnitInd S Finset.univ else 0

/-- Source short-boundary matching predicate. -/
def ShortSrcMatches {r : ℕ} (S : ShortPencilShape r) (U : Finset (Fin r)) (b : Bool)
    (p : ShortSrcIdx S) (bdO : LegAssign S.OutIdx U) (bdI : LegAssign S.InIdx (Finset.univ \ U)) : Prop :=
  (∀ a : ↥U, S.mapArm b a.val (p a.val) = some (bdO a)) ∧
  (∀ a : ↥(Finset.univ \ U), p a.val = bdI a)

/-- Sink short-boundary matching predicate. -/
def ShortSnkMatches {r : ℕ} (S : ShortPencilShape r) (U : Finset (Fin r)) (b : Bool)
    (q : ShortSnkIdx S) (bdI : LegAssign S.InIdx U) (bdO : LegAssign S.OutIdx (Finset.univ \ U)) : Prop :=
  (∀ a : ↥U, S.mapArm b a.val (bdI a) = some (q a.val)) ∧
  (∀ a : ↥(Finset.univ \ U), q a.val = bdO a)

lemma ShortSrcMatches.unique {r : ℕ} {S : ShortPencilShape r} {U : Finset (Fin r)} {b : Bool}
    {bdO : LegAssign S.OutIdx U} {bdI : LegAssign S.InIdx (Finset.univ \ U)}
    {p₁ p₂ : ShortSrcIdx S}
    (h₁ : ShortSrcMatches S U b p₁ bdO bdI) (h₂ : ShortSrcMatches S U b p₂ bdO bdI) : p₁ = p₂ := by
  funext a
  by_cases ha : a ∈ U
  · exact S.mapArm_inj b a (p₁ a) (p₂ a) (bdO ⟨a, ha⟩) (h₁.1 ⟨a, ha⟩) (h₂.1 ⟨a, ha⟩)
  · have haD : a ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
    exact (h₁.2 ⟨a, haD⟩).trans (h₂.2 ⟨a, haD⟩).symm

lemma ShortSnkMatches.unique {r : ℕ} {S : ShortPencilShape r} {U : Finset (Fin r)} {b : Bool}
    {bdI : LegAssign S.InIdx U} {bdO : LegAssign S.OutIdx (Finset.univ \ U)}
    {q₁ q₂ : ShortSnkIdx S}
    (h₁ : ShortSnkMatches S U b q₁ bdI bdO) (h₂ : ShortSnkMatches S U b q₂ bdI bdO) : q₁ = q₂ := by
  funext a
  by_cases ha : a ∈ U
  · exact Option.some.inj ((h₁.1 ⟨a, ha⟩).symm.trans (h₂.1 ⟨a, ha⟩))
  · have haD : a ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
    exact (h₁.2 ⟨a, haD⟩).trans (h₂.2 ⟨a, haD⟩).symm

/-- Flip bits of `w : Fin m → Bool` on the interval `[i, j)`. -/
def flipInterval {m : ℕ} (i j : Fin (m + 1)) (w : Fin m → Bool) : Fin m → Bool :=
  fun k => if i.val ≤ k.val ∧ k.val < j.val then !(w k) else w k

lemma flipInterval_involutive {m : ℕ} (i j : Fin (m + 1)) (w : Fin m → Bool) :
    flipInterval i j (flipInterval i j w) = w := by
  funext k; unfold flipInterval; split_ifs <;> simp

/-- Flip the first `j` bits of `w : Fin m → Bool`. -/
def flipPrefix {m : ℕ} (j : Fin (m + 1)) (w : Fin m → Bool) : Fin m → Bool :=
  fun k => if k.val < j.val then !(w k) else w k

lemma flipPrefix_involutive {m : ℕ} (j : Fin (m + 1)) (w : Fin m → Bool) :
    flipPrefix j (flipPrefix j w) = w := by
  funext k; unfold flipPrefix; split_ifs <;> simp

/-- Flip the suffix `[j, m)` of `w : Fin m → Bool`. -/
def flipSuffix {m : ℕ} (j : Fin (m + 1)) (w : Fin m → Bool) : Fin m → Bool :=
  fun k => if j.val ≤ k.val then !(w k) else w k

lemma flipSuffix_involutive {m : ℕ} (j : Fin (m + 1)) (w : Fin m → Bool) :
    flipSuffix j (flipSuffix j w) = w := by
  funext k; unfold flipSuffix; split_ifs <;> simp

/-- Finite control register `(b, p, c, q, w)` for the one-long-arm finite-control graph. -/
abbrev WordCtrl (m : ℕ) {r : ℕ} (S : ShortPencilShape r) : Type :=
  Bool × ShortSrcIdx S × Bool × ShortSnkIdx S × (Fin m → Bool)

/-- Full finite-control state `(ctrl, z)` with unit exponent vector `z : Fin r → ℤ`. -/
abbrev WordState (m : ℕ) {r : ℕ} (S : ShortPencilShape r) : Type :=
  WordCtrl m S × (Fin r → ℤ)

/-- Labeled finite-control move `ProjMove P S ctrl₁ ctrl₂ Δz` (all moves are reversible!). -/
def ProjMove {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (ctrl₁ ctrl₂ : WordCtrl m S) (Δz : Fin r → ℤ) : Prop :=
  let (b₁, p₁, c₁, q₁, w₁) := ctrl₁
  let (b₂, p₂, c₂, q₂, w₂) := ctrl₂
  -- (1) Observed long-interval flip
  (b₁ = b₂ ∧ p₁ = p₂ ∧ c₁ = c₂ ∧ q₁ = q₂ ∧ Δz = 0 ∧
    ∃ iv ∈ P.intervals, (∃ s : Bool, ∀ k : Fin m, iv.1.val ≤ k.val → k.val < iv.2.val → w₁ k = s) ∧
      w₂ = flipInterval iv.1 iv.2 w₁) ∨
  -- (2) Source-hub prefix flip
  (c₁ = c₂ ∧ q₁ = q₂ ∧ b₂ = !b₁ ∧
    ∃ pr ∈ P.srcPrems,
      (∀ k : Fin m, k.val < pr.1.val → w₁ k = b₁) ∧
      w₂ = flipPrefix pr.1 w₁ ∧
      Δz = shortUnitDiff S pr.2 b₁ ∧
      ∃ (bdO : LegAssign S.OutIdx pr.2) (bdI : LegAssign S.InIdx (Finset.univ \ pr.2)),
        ShortSrcMatches S pr.2 b₁ p₁ bdO bdI ∧ ShortSrcMatches S pr.2 (!b₁) p₂ bdO bdI) ∨
  -- (3) Sink-hub suffix flip
  (b₁ = b₂ ∧ p₁ = p₂ ∧ c₂ = !c₁ ∧
    ∃ pr ∈ P.snkPrems,
      (∀ k : Fin m, pr.1.val ≤ k.val → w₁ k = c₁) ∧
      w₂ = flipSuffix pr.1 w₁ ∧
      Δz = shortUnitDiff S pr.2 c₁ ∧
      ∃ (bdI : LegAssign S.InIdx pr.2) (bdO : LegAssign S.OutIdx (Finset.univ \ pr.2)),
        ShortSnkMatches S pr.2 c₁ q₁ bdI bdO ∧ ShortSnkMatches S pr.2 (!c₁) q₂ bdI bdO)

lemma ProjMove.symm {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {ctrl₁ ctrl₂ : WordCtrl m S} {Δz : Fin r → ℤ}
    (hm : ProjMove P S ctrl₁ ctrl₂ Δz) : ProjMove P S ctrl₂ ctrl₁ (-Δz) := by
  rcases ctrl₁ with ⟨b₁, p₁, c₁, q₁, w₁⟩
  rcases ctrl₂ with ⟨b₂, p₂, c₂, q₂, w₂⟩
  rcases hm with hIv | hSrc | hSnk
  · rcases hIv with ⟨rfl, rfl, rfl, rfl, rfl, iv, hiv, ⟨s, hs⟩, rfl⟩
    refine Or.inl ⟨rfl, rfl, rfl, rfl, neg_zero.symm, iv, hiv, ⟨!s, fun k h1 h2 => ?_⟩,
      (flipInterval_involutive iv.1 iv.2 w₁).symm⟩
    simp [flipInterval, h1, h2, hs k h1 h2]
  · rcases hSrc with ⟨rfl, rfl, rfl, pr, hpr, hpref, rfl, rfl, bdO, bdI, hm₁, hm₂⟩
    refine Or.inr (Or.inl ⟨rfl, rfl, (Bool.not_not b₁).symm, pr, hpr, fun k hk => ?_,
      (flipPrefix_involutive pr.1 w₁).symm, ?_, bdO, bdI, hm₂, ?_⟩)
    · simp [flipPrefix, hk, hpref k hk]
    · cases b₁ <;> simp [shortUnitDiff]
    · simpa [Bool.not_not] using hm₁
  · rcases hSnk with ⟨rfl, rfl, rfl, pr, hpr, hsuff, rfl, rfl, bdI, bdO, hm₁, hm₂⟩
    refine Or.inr (Or.inr ⟨rfl, rfl, (Bool.not_not c₁).symm, pr, hpr, fun k hk => ?_,
      (flipSuffix_involutive pr.1 w₁).symm, ?_, bdI, bdO, hm₂, ?_⟩)
    · simp [flipSuffix, hk, hsuff k hk]
    · cases c₁ <;> simp [shortUnitDiff]
    · simpa [Bool.not_not] using hm₁

/-- Reversible state transition on `WordState m S = WordCtrl m S × (Fin r → ℤ)`. -/
def WordMove {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (st₁ st₂ : WordState m S) : Prop :=
  ProjMove P S st₁.1 st₂.1 (st₂.2 - st₁.2)

lemma WordMove.symm {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {st₁ st₂ : WordState m S} (hm : WordMove P S st₁ st₂) : WordMove P S st₂ st₁ := by
  have h : ProjMove P S st₂.1 st₁.1 (-(st₂.2 - st₁.2)) := ProjMove.symm hm
  have hEq : -(st₂.2 - st₁.2) = st₁.2 - st₂.2 := by abel
  change ProjMove P S st₂.1 st₁.1 (st₁.2 - st₂.2)
  rwa [hEq] at h

lemma wordMove_reachable_symm {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {st₁ st₂ : WordState m S} (h : Relation.ReflTransGen (WordMove P S) st₁ st₂) :
    Relation.ReflTransGen (WordMove P S) st₂ st₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

/-- Zero-mark predicate on the finite control register `WordCtrl m S` (independent of `z`!). -/
def WordZeroMark {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (ctrl : WordCtrl m S) : Prop :=
  let (b, p, c, q, w) := ctrl
  (∃ pr ∈ P.srcPrems, (∀ k : Fin m, k.val < pr.1.val → w k = b) ∧
    ∃ (bdO : LegAssign S.OutIdx pr.2) (bdI : LegAssign S.InIdx (Finset.univ \ pr.2)),
      ShortSrcMatches S pr.2 b p bdO bdI ∧ ¬ ∃ p' : ShortSrcIdx S, ShortSrcMatches S pr.2 (!b) p' bdO bdI) ∨
  (∃ pr ∈ P.snkPrems, (∀ k : Fin m, pr.1.val ≤ k.val → w k = c) ∧
    ∃ (bdI : LegAssign S.InIdx pr.2) (bdO : LegAssign S.OutIdx (Finset.univ \ pr.2)),
      ShortSnkMatches S pr.2 c q bdI bdO ∧ ¬ ∃ q' : ShortSnkIdx S, ShortSnkMatches S pr.2 (!c) q' bdI bdO)

/-- Labeled walk on `WordCtrl m S` accumulating `Δz : Fin r → ℤ`. -/
inductive ProjWalk {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) :
    WordCtrl m S → WordCtrl m S → (Fin r → ℤ) → Prop
  | nil (c : WordCtrl m S) : ProjWalk P S c c 0
  | cons {c₁ c₂ c₃ : WordCtrl m S} {d e : Fin r → ℤ} :
      ProjMove P S c₁ c₂ d → ProjWalk P S c₂ c₃ e → ProjWalk P S c₁ c₃ (d + e)

lemma ProjWalk.single {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {c₁ c₂ : WordCtrl m S} {d : Fin r → ℤ} (h : ProjMove P S c₁ c₂ d) :
    ProjWalk P S c₁ c₂ d := by
  simpa using ProjWalk.cons h (.nil c₂)

lemma ProjWalk.trans {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {c₁ c₂ c₃ : WordCtrl m S} {e₁ e₂ : Fin r → ℤ}
    (w₁ : ProjWalk P S c₁ c₂ e₁) (w₂ : ProjWalk P S c₂ c₃ e₂) :
    ProjWalk P S c₁ c₃ (e₁ + e₂) := by
  induction w₁ with
  | nil _ => simpa using w₂
  | cons h _ ih => rw [add_assoc]; exact .cons h (ih w₂)

lemma ProjWalk.symm {m r : ℕ} {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    {c₁ c₂ : WordCtrl m S} {e : Fin r → ℤ} (w : ProjWalk P S c₁ c₂ e) :
    ProjWalk P S c₂ c₁ (-e) := by
  induction w with
  | nil c => simpa using ProjWalk.nil c
  | @cons _ _ _ d e' h _ ih =>
    have h' := ih.trans (.single h.symm)
    have hEq : -e' + -d = -(d + e') := by abel
    exact hEq ▸ h'

lemma wordMove_reachable_iff_projWalk {m r : ℕ} {P : OneLongSeparateTheta m r}
    {S : ShortPencilShape r} (c₁ c₂ : WordCtrl m S) (z₁ z₂ : Fin r → ℤ) :
    Relation.ReflTransGen (WordMove P S) (c₁, z₁) (c₂, z₂) ↔
      ProjWalk P S c₁ c₂ (z₂ - z₁) := by
  constructor
  · intro h
    generalize hs₁ : (c₁, z₁) = st₁ at h
    generalize hs₂ : (c₂, z₂) = st₂ at h
    induction h generalizing c₂ z₂ with
    | refl =>
      subst hs₁
      rcases Prod.mk.inj hs₂ with ⟨rfl, rfl⟩
      simpa using ProjWalk.nil _
    | @tail mid st₂' _ hstep ih =>
      rcases mid with ⟨cm, zm⟩
      have hw := ih cm zm rfl
      subst hs₂
      have hstep' : ProjMove P S cm c₂ (z₂ - zm) := hstep
      have h1 : ProjWalk P S c₁ c₂ ((zm - z₁) + (z₂ - zm)) :=
        hw.trans (.single hstep')
      have hEq : (zm - z₁) + (z₂ - zm) = z₂ - z₁ := by abel
      exact hEq ▸ h1
  · intro w
    have hGen : ∀ {a b : WordCtrl m S} {e : Fin r → ℤ},
        ProjWalk P S a b e → ∀ z : Fin r → ℤ,
          Relation.ReflTransGen (WordMove P S) (a, z) (b, z + e) := by
      intro a b e hw
      induction hw with
      | nil c => intro z; simpa using Relation.ReflTransGen.refl
      | @cons a mid b d e' hstep _ ih =>
        intro z
        have h1 : WordMove P S (a, z) (mid, z + d) := by
          change ProjMove P S a mid ((z + d) - z)
          have hEq : (z + d) - z = d := by abel
          exact hEq.symm ▸ hstep
        have h2 := ih (z + d)
        have hEq : z + d + e' = z + (d + e') := by abel
        exact .head h1 (hEq ▸ h2)
    have hEq : z₁ + (z₂ - z₁) = z₂ := by abel
    simpa [hEq] using hGen w z₁

/-- A finite-control state is dead iff it can reach a zero-marked control (equivalently, its
projected component meets `WordZeroMark`). -/
def WordDead {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (ctrl : WordCtrl m S) : Prop :=
  ∃ ctrl₀, WordZeroMark P S ctrl₀ ∧ ∃ e, ProjWalk P S ctrl ctrl₀ e

/-- Full target term predicate on the `r` short arms. -/
def IsShortTargetTerm {r : ℕ} (S : ShortPencilShape r) (b : Bool)
    (p : ShortSrcIdx S) (q : ShortSnkIdx S) : Prop :=
  ∀ a : Fin r, S.mapArm b a (p a) = some (q a)

/-- Control register of a full target term `(b, p, q)`. -/
def wordTargetCtrl (m : ℕ) {r : ℕ} (S : ShortPencilShape r) (b : Bool)
    (p : ShortSrcIdx S) (q : ShortSnkIdx S) : WordCtrl m S :=
  (b, p, b, q, fun _ => b)

/-- Full state of a target term `(b, p, q)`. -/
def wordTargetState (m : ℕ) {r : ℕ} (S : ShortPencilShape r) (b : Bool)
    (p : ShortSrcIdx S) (q : ShortSnkIdx S) : WordState m S :=
  (wordTargetCtrl m S b p q, shortTargetExp S b)

/-- A full target term is live iff its short maps match and its component avoids all zero marks. -/
def IsLiveWordTerm {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (b : Bool) (p : ShortSrcIdx S) (q : ShortSnkIdx S) : Prop :=
  IsShortTargetTerm S b p q ∧ ¬ WordDead P S (wordTargetCtrl m S b p q)

open Classical in
/-- Signed count (`+1` for world `false`, `-1` for world `true`) of live full target terms in the
`WordMove`-component of `st`. -/
noncomputable def wordSignedCount {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (st : WordState m S) : ℤ :=
  ∑ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
    if IsLiveWordTerm P S t.1 t.2.1 t.2.2 ∧
        Relation.ReflTransGen (WordMove P S) st (wordTargetState m S t.1 t.2.1 t.2.2) then
      if t.1 then (-1 : ℤ) else 1
    else 0

/-! ### 1c. Unrestricted Singular & Rectangular Realizations and Necessity (`longPrefix_wordTest_iff` →) -/

private def longSegMatAux {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K) (w : Fin m → Bool)
    (i : Fin (m + 1)) : ∀ (d : ℕ) (j : Fin (m + 1)), i.val + d = j.val → Matrix (W j) (W i) K
  | 0, j, h =>
    have hij : i = j := Fin.ext (by omega)
    hij ▸ (1 : Matrix (W i) (W i) K)
  | d + 1, j, h =>
    let k : Fin m := ⟨i.val + d, by have := j.isLt; omega⟩
    have hkj : k.succ = j := Fin.ext (by dsimp [k]; omega)
    hkj ▸ (A (w k) k * longSegMatAux A w i d k.castSucc rfl)

private lemma longSegMatAux_eq_of_eq {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K) (w : Fin m → Bool)
    (i : Fin (m + 1)) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (j : Fin (m + 1))
    (h₁ : i.val + d₁ = j.val) (h₂ : i.val + d₂ = j.val) :
    longSegMatAux A w i d₁ j h₁ = longSegMatAux A w i d₂ j h₂ := by
  subst hd; rfl

/-- Ordered product of rectangular long-arm matrices from cut `i` to cut `j` (`i.val ≤ j.val`). -/
def longSegMat {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K) (w : Fin m → Bool)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val) : Matrix (W j) (W i) K :=
  longSegMatAux A w i (j.val - i.val) j (by omega)

private lemma fin_zero_le {m : ℕ} (j : Fin (m + 1)) : (0 : Fin (m + 1)).val ≤ j.val := by
  simp

lemma longSegMat_self {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K) (w : Fin m → Bool)
    (i : Fin (m + 1)) :
    longSegMat A w i i le_rfl = 1 := by
  unfold longSegMat
  rw [longSegMatAux_eq_of_eq A w i (Nat.sub_self i.val) i _ (Nat.add_zero i.val)]
  rfl

lemma longSegMat_succ {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K) (w : Fin m → Bool)
    (i : Fin (m + 1)) (k : Fin m) (hik : i.val ≤ k.castSucc.val) :
    longSegMat A w i k.succ (by simp only [Fin.val_castSucc] at hik; simp only [Fin.val_succ]; omega) =
      A (w k) k * longSegMat A w i k.castSucc hik := by
  unfold longSegMat
  have hd : k.succ.val - i.val = (k.castSucc.val - i.val) + 1 := by
    simp only [Fin.val_castSucc] at hik
    simp only [Fin.val_succ, Fin.val_castSucc]; omega
  rw [longSegMatAux_eq_of_eq A w i hd k.succ _ (by
    simp only [Fin.val_castSucc] at hik
    simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
  dsimp only [longSegMatAux]
  have hGen : ∀ (k' : Fin m) (hk' : i.val + (k.castSucc.val - i.val) = k'.castSucc.val)
      (hkj : k'.succ = k.succ),
      hkj ▸ (A (w k') k' * longSegMatAux A w i (k.castSucc.val - i.val) k'.castSucc hk') =
        A (w k) k * longSegMatAux A w i (k.castSucc.val - i.val) k.castSucc (by omega) := by
    intro k' hk' hkj
    have hkEq : k' = k := Fin.ext (by
      have := congrArg Fin.val hkj
      simp only [Fin.val_succ] at this; omega)
    subst hkEq
    rfl
  exact hGen ⟨i.val + (k.castSucc.val - i.val), by have := k.succ.isLt; simp only [Fin.val_succ, Fin.val_castSucc] at *; omega⟩
    rfl _

lemma longSegMat_mul {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K) (w : Fin m → Bool)
    (i j l : Fin (m + 1)) (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val) :
    longSegMat A w j l hjl * longSegMat A w i j hij =
      longSegMat A w i l (le_trans hij hjl) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjl
  induction d generalizing l with
  | zero =>
    have hjlEq : l = j := Fin.ext (by omega)
    subst hjlEq
    rw [longSegMat_self, Matrix.one_mul]
  | succ d ih =>
    have hlPos : 0 < l.val := by omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, l = k.succ :=
      ⟨⟨l.val - 1, by have := l.isLt; omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hjk : j.val ≤ k.castSucc.val := by
      simp only [Fin.val_succ] at hd; simp only [Fin.val_castSucc]; omega
    rw [longSegMat_succ A w j k hjk,
        longSegMat_succ A w i k (le_trans hij hjk),
        Matrix.mul_assoc,
        ih k.castSucc hjk (by simp only [Fin.val_succ] at hd; simp only [Fin.val_castSucc]; omega)]

lemma longSegMat_congr_word {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K) (w₁ w₂ : Fin m → Bool)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val)
    (hw : ∀ k : Fin m, i.val ≤ k.val → k.val < j.val → w₁ k = w₂ k) :
    longSegMat A w₁ i j hij = longSegMat A w₂ i j hij := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have hEq : j = i := Fin.ext (by omega)
    subst hEq; simp only [longSegMat_self]
  | succ d ih =>
    have hjPos : 0 < j.val := by omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
      ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hik : i.val ≤ k.castSucc.val := by
      simp only [Fin.val_succ] at hd; simp only [Fin.val_castSucc]; omega
    rw [longSegMat_succ A w₁ i k hik, longSegMat_succ A w₂ i k hik]
    have hLast : w₁ k = w₂ k := hw k (by simp only [Fin.val_castSucc] at hik; exact hik)
      (by simp only [Fin.val_succ]; omega)
    rw [hLast, ih k.castSucc hik (fun t h1 h2 => hw t h1 (by simp only [Fin.val_castSucc] at h2; simp only [Fin.val_succ]; omega))
      (by simp only [Fin.val_succ] at hd; simp only [Fin.val_castSucc]; omega)]

/-- Kronecker product of a rectangular matrix `A : Matrix α β K` with `B : Matrix V V K`. -/
def rectKron {K α β V : Type} [CommSemiring K]
    (A : Matrix α β K) (B : Matrix V V K) : Matrix (α × V) (β × V) K :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

lemma rectKron_mul {K α β γ V : Type} [CommSemiring K]
    [Fintype β] [Fintype V]
    (A₁ : Matrix α β K) (A₂ : Matrix β γ K) (B₁ B₂ : Matrix V V K) :
    rectKron A₁ B₁ * rectKron A₂ B₂ = rectKron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨a, u⟩ ⟨c, v⟩
  simp only [rectKron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro w _
  ring

/-- Commuting product `M^z = ∏_{a : Fin r} M_a^{z_a}` for an `r`-tuple of commuting invertibles. -/
def powMGen {K V : Type} [Field K] [Fintype V] [DecidableEq V] {r : ℕ}
    (M Minv : Fin r → Matrix V V K) : (Fin r → ℤ) → Matrix V V K :=
  fun z => (List.finRange r).foldr (fun a acc => matZPow (M a) (Minv a) (z a) * acc) 1

private lemma matZPow_comm {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    {A Ainv B Binv : Matrix V V K}
    (hA : A * Ainv = 1) (hAi : Ainv * A = 1) (hB : B * Binv = 1) (hBi : Binv * B = 1)
    (hAB : A * B = B * A) (x y : ℤ) :
    matZPow A Ainv x * matZPow B Binv y = matZPow B Binv y * matZPow A Ainv x := by
  have hAiB : Ainv * B = B * Ainv := by
    calc Ainv * B = Ainv * (B * (A * Ainv)) := by rw [hA, Matrix.mul_one]
      _ = Ainv * ((A * B) * Ainv) := by rw [← Matrix.mul_assoc B, ← hAB]
      _ = (Ainv * A) * (B * Ainv) := by simp only [Matrix.mul_assoc]
      _ = B * Ainv := by rw [hAi, Matrix.one_mul]
  have hABi : A * Binv = Binv * A := by
    calc A * Binv = Binv * (B * A) * Binv := by rw [← Matrix.mul_assoc Binv, hBi, Matrix.one_mul]
      _ = Binv * (A * B) * Binv := by rw [← hAB]
      _ = Binv * A := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.mul_one]
  have hAiBi : Ainv * Binv = Binv * Ainv := by
    calc Ainv * Binv = Binv * (B * Ainv) * Binv := by rw [← Matrix.mul_assoc Binv, hBi, Matrix.one_mul]
      _ = Binv * (Ainv * B) * Binv := by rw [← hAiB]
      _ = Binv * Ainv := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.mul_one]
  unfold matZPow
  split_ifs
  · exact Commute.pow_pow hAB _ _
  · exact Commute.pow_pow hABi _ _
  · exact Commute.pow_pow hAiB _ _
  · exact Commute.pow_pow hAiBi _ _

lemma powMGen_zero {K V : Type} [Field K] [Fintype V] [DecidableEq V] {r : ℕ}
    (M Minv : Fin r → Matrix V V K) : powMGen M Minv 0 = 1 := by
  unfold powMGen
  have hL : ∀ l : List (Fin r),
      l.foldr (fun a acc => matZPow (M a) (Minv a) 0 * acc) 1 = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.foldr]; rw [matZPow_zero, Matrix.one_mul, ih]
  exact hL (List.finRange r)

lemma powMGen_add {K V : Type} [Field K] [Fintype V] [DecidableEq V] {r : ℕ}
    (M Minv : Fin r → Matrix V V K)
    (hLR : ∀ a, M a * Minv a = 1) (hRL : ∀ a, Minv a * M a = 1)
    (hComm : ∀ a b, M a * M b = M b * M a) (z₁ z₂ : Fin r → ℤ) :
    powMGen M Minv (z₁ + z₂) = powMGen M Minv z₁ * powMGen M Minv z₂ := by
  have hFoldComm : ∀ (l : List (Fin r)) (a : Fin r) (x : ℤ) (z : Fin r → ℤ),
      matZPow (M a) (Minv a) x * l.foldr (fun b acc => matZPow (M b) (Minv b) (z b) * acc) 1 =
      l.foldr (fun b acc => matZPow (M b) (Minv b) (z b) * acc) 1 * matZPow (M a) (Minv a) x := by
    intro l a x z; induction l with
    | nil => simp [List.foldr]
    | cons b l ih =>
      simp only [List.foldr]
      calc matZPow (M a) (Minv a) x * (matZPow (M b) (Minv b) (z b) * _)
          = (matZPow (M a) (Minv a) x * matZPow (M b) (Minv b) (z b)) * _ := (Matrix.mul_assoc ..).symm
        _ = (matZPow (M b) (Minv b) (z b) * matZPow (M a) (Minv a) x) * _ := by
            rw [matZPow_comm (hLR a) (hRL a) (hLR b) (hRL b) (hComm a b)]
        _ = matZPow (M b) (Minv b) (z b) * (matZPow (M a) (Minv a) x * _) := Matrix.mul_assoc ..
        _ = matZPow (M b) (Minv b) (z b) * (_ * matZPow (M a) (Minv a) x) := by rw [ih]
        _ = _ := (Matrix.mul_assoc ..).symm
  have hL : ∀ l : List (Fin r),
      l.foldr (fun a acc => matZPow (M a) (Minv a) ((z₁ + z₂) a) * acc) 1 =
      l.foldr (fun a acc => matZPow (M a) (Minv a) (z₁ a) * acc) 1 *
      l.foldr (fun a acc => matZPow (M a) (Minv a) (z₂ a) * acc) 1 := by
    intro l; induction l with
    | nil => simp [List.foldr]
    | cons a l ih =>
      simp only [List.foldr]
      rw [Pi.add_apply, matZPow_add (hLR a) (hRL a), ih]
      set X := matZPow (M a) (Minv a) (z₁ a)
      set Y := matZPow (M a) (Minv a) (z₂ a)
      set P₁ := l.foldr (fun b acc => matZPow (M b) (Minv b) (z₁ b) * acc) 1
      set P₂ := l.foldr (fun b acc => matZPow (M b) (Minv b) (z₂ b) * acc) 1
      calc (X * Y) * (P₁ * P₂)
          = X * (Y * P₁) * P₂ := by simp only [Matrix.mul_assoc]
        _ = X * (P₁ * Y) * P₂ := by rw [hFoldComm l a (z₂ a) z₁]
        _ = (X * P₁) * (Y * P₂) := by simp only [Matrix.mul_assoc]
  exact hL (List.finRange r)

/-- Unrestricted realization of `P : OneLongSeparateTheta m r` on short-pencil shape `S` over an
ARBITRARY field `K` (arbitrary characteristic `0` or `p`, allowing arbitrary singular and
rectangular matrices `A b j` along the long arm!). -/
structure OneLongRealization (K : Type) [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) where
  W : Fin (m + 1) → Type
  instFinW : ∀ k, Fintype (W k)
  instDecW : ∀ k, DecidableEq (W k)
  V : Type
  instFinV : Fintype V
  instDecV : DecidableEq V
  M : Fin r → Matrix V V K
  Minv : Fin r → Matrix V V K
  mul_inv : ∀ a, M a * Minv a = 1
  inv_mul : ∀ a, Minv a * M a = 1
  comm : ∀ a b, M a * M b = M b * M a
  A : Bool → ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K
  X : Bool → ShortSrcIdx S → (W 0 × V → K)
  Y : Bool → ShortSnkIdx S → (W (Fin.last m) × V → K)
  iv_eq : ∀ iv (hiv : iv ∈ P.intervals),
    longSegMat A (fun _ => false) iv.1 iv.2 (le_of_lt (P.intervals_lt iv hiv)) =
    longSegMat A (fun _ => true) iv.1 iv.2 (le_of_lt (P.intervals_lt iv hiv))
  src_eq : ∀ pr ∈ P.srcPrems, ∀ (b : Bool) (p₁ p₂ : ShortSrcIdx S)
      (bdO : LegAssign S.OutIdx pr.2) (bdI : LegAssign S.InIdx (Finset.univ \ pr.2)),
      ShortSrcMatches S pr.2 b p₁ bdO bdI → ShortSrcMatches S pr.2 (!b) p₂ bdO bdI →
      rectKron (longSegMat A (fun _ => b) 0 pr.1 (fin_zero_le _)) 1 *ᵥ X b p₁ =
      rectKron (longSegMat A (fun _ => !b) 0 pr.1 (fin_zero_le _))
        (powMGen M Minv (shortUnitDiff S pr.2 b)) *ᵥ X (!b) p₂
  src_zero : ∀ pr ∈ P.srcPrems, ∀ (b : Bool) (p : ShortSrcIdx S)
      (bdO : LegAssign S.OutIdx pr.2) (bdI : LegAssign S.InIdx (Finset.univ \ pr.2)),
      ShortSrcMatches S pr.2 b p bdO bdI → (¬ ∃ p', ShortSrcMatches S pr.2 (!b) p' bdO bdI) →
      rectKron (longSegMat A (fun _ => b) 0 pr.1 (fin_zero_le _)) 1 *ᵥ X b p = 0
  snk_eq : ∀ pr ∈ P.snkPrems, ∀ (c : Bool) (q₁ q₂ : ShortSnkIdx S)
      (bdI : LegAssign S.InIdx pr.2) (bdO : LegAssign S.OutIdx (Finset.univ \ pr.2)),
      ShortSnkMatches S pr.2 c q₁ bdI bdO → ShortSnkMatches S pr.2 (!c) q₂ bdI bdO →
      Y c q₁ ᵥ* rectKron (longSegMat A (fun _ => c) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt)) 1 =
      Y (!c) q₂ ᵥ* rectKron (longSegMat A (fun _ => !c) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt))
        (powMGen M Minv (shortUnitDiff S pr.2 c))
  snk_zero : ∀ pr ∈ P.snkPrems, ∀ (c : Bool) (q : ShortSnkIdx S)
      (bdI : LegAssign S.InIdx pr.2) (bdO : LegAssign S.OutIdx (Finset.univ \ pr.2)),
      ShortSnkMatches S pr.2 c q bdI bdO → (¬ ∃ q', ShortSnkMatches S pr.2 (!c) q' bdI bdO) →
      Y c q ᵥ* rectKron (longSegMat A (fun _ => c) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt)) 1 = 0

attribute [instance] OneLongRealization.instFinW OneLongRealization.instDecW
  OneLongRealization.instFinV OneLongRealization.instDecV

/-- Scalar pairing `Y_{c,q} (A_w ⊗ M^z) X_{b,p}` at control state `st`. -/
def evalWordState {K : Type} [Field K] {m r : ℕ} {P : OneLongSeparateTheta m r}
    {S : ShortPencilShape r} (R : OneLongRealization K P S) (st : WordState m S) : K :=
  let ((b, p, c, q, w), z) := st
  dotProduct (R.Y c q)
    (rectKron (longSegMat R.A w 0 (Fin.last m) (fin_zero_le _)) (powMGen R.M R.Minv z) *ᵥ R.X b p)

open Classical in
/-- Full world-`b` scalar sum of `R`. -/
noncomputable def OneLongRealization.fullSum {K : Type} [Field K] {m r : ℕ} {P : OneLongSeparateTheta m r}
    {S : ShortPencilShape r} (R : OneLongRealization K P S) (b : Bool) : K :=
  ∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
    if IsShortTargetTerm S b p q then evalWordState R (wordTargetState m S b p q) else 0

private lemma dotProduct_vecMul_mulVec_rect {K α β γ : Type} [Field K]
    [Fintype α] [Fintype β] [Fintype γ]
    (y : α → K) (A : Matrix α β K) (B : Matrix β γ K) (x : γ → K) :
    dotProduct (y ᵥ* A) (B *ᵥ x) = dotProduct y ((A * B) *ᵥ x) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  trans (∑ b : β, ∑ a : α, ∑ c : γ, y a * A a b * (B b c * x c))
  · apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    trans (∑ c : γ, ∑ b : β, y a * A a b * (B b c * x c))
    · exact Finset.sum_comm
    · apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro b _; ring

/-- Every `WordMove` preserves `evalWordState R` in ANY field `K` and ANY singular/rectangular
realization `R`! -/
theorem evalWordState_eq_of_move {K : Type} [Field K] {m r : ℕ} {P : OneLongSeparateTheta m r}
    {S : ShortPencilShape r} (R : OneLongRealization K P S)
    {st₁ st₂ : WordState m S} (hm : WordMove P S st₁ st₂) :
    evalWordState R st₁ = evalWordState R st₂ := by
  rcases st₁ with ⟨⟨b₁, p₁, c₁, q₁, w₁⟩, z₁⟩
  rcases st₂ with ⟨⟨b₂, p₂, c₂, q₂, w₂⟩, z₂⟩
  rcases hm with hIv | hSrc | hSnk
  · rcases hIv with ⟨rfl, rfl, rfl, rfl, hdz, iv, hiv, ⟨s, hs⟩, rfl⟩
    dsimp only at hdz
    have hz : z₂ = z₁ := sub_eq_zero.mp hdz
    subst hz
    have hlt := P.intervals_lt iv hiv
    have hle1 : iv.1.val ≤ iv.2.val := le_of_lt hlt
    have hle2 : iv.2.val ≤ (Fin.last m).val := Nat.lt_succ_iff.mp iv.2.isLt
    have hSeg1 : longSegMat R.A w₁ 0 (Fin.last m) (fin_zero_le _) =
        longSegMat R.A w₁ iv.2 (Fin.last m) hle2 *
        longSegMat R.A w₁ iv.1 iv.2 hle1 *
        longSegMat R.A w₁ 0 iv.1 (fin_zero_le _) := by
      rw [Matrix.mul_assoc, longSegMat_mul, longSegMat_mul]
    have hSeg2 : longSegMat R.A (flipInterval iv.1 iv.2 w₁) 0 (Fin.last m) (fin_zero_le _) =
        longSegMat R.A (flipInterval iv.1 iv.2 w₁) iv.2 (Fin.last m) hle2 *
        longSegMat R.A (flipInterval iv.1 iv.2 w₁) iv.1 iv.2 hle1 *
        longSegMat R.A (flipInterval iv.1 iv.2 w₁) 0 iv.1 (fin_zero_le _) := by
      rw [Matrix.mul_assoc, longSegMat_mul, longSegMat_mul]
    have hL : longSegMat R.A w₁ 0 iv.1 (fin_zero_le _) =
        longSegMat R.A (flipInterval iv.1 iv.2 w₁) 0 iv.1 (fin_zero_le _) :=
      longSegMat_congr_word R.A _ _ _ _ _ (fun k _ hk => by simp [flipInterval, not_le.mpr hk])
    have hR : longSegMat R.A w₁ iv.2 (Fin.last m) hle2 =
        longSegMat R.A (flipInterval iv.1 iv.2 w₁) iv.2 (Fin.last m) hle2 :=
      longSegMat_congr_word R.A _ _ _ _ _ (fun k hk _ => by simp [flipInterval, not_lt.mpr hk])
    have hMid : longSegMat R.A w₁ iv.1 iv.2 hle1 =
        longSegMat R.A (flipInterval iv.1 iv.2 w₁) iv.1 iv.2 hle1 := by
      have h1 : longSegMat R.A w₁ iv.1 iv.2 hle1 =
          longSegMat R.A (fun _ => s) iv.1 iv.2 hle1 :=
        longSegMat_congr_word R.A _ _ _ _ _ hs
      have h2 : longSegMat R.A (flipInterval iv.1 iv.2 w₁) iv.1 iv.2 hle1 =
          longSegMat R.A (fun _ => !s) iv.1 iv.2 hle1 :=
        longSegMat_congr_word R.A _ _ _ _ _ (fun k h1' h2' => by simp [flipInterval, h1', h2', hs k h1' h2'])
      rw [h1, h2]
      cases s
      · exact R.iv_eq iv hiv
      · exact (R.iv_eq iv hiv).symm
    dsimp only [evalWordState]
    rw [hSeg1, hSeg2, hL, hR, hMid]
  · rcases hSrc with ⟨rfl, rfl, rfl, pr, hpr, hpref, rfl, hdz, bdO, bdI, hm₁, hm₂⟩
    dsimp only at hdz
    have hz : z₂ = z₁ + shortUnitDiff S pr.2 b₁ := by
      have := eq_add_of_sub_eq hdz; rw [add_comm] at this; exact this
    subst hz
    have hjm : pr.1.val ≤ (Fin.last m).val := Nat.lt_succ_iff.mp pr.1.isLt
    have hSplit1 : longSegMat R.A w₁ 0 (Fin.last m) (fin_zero_le _) =
        longSegMat R.A w₁ pr.1 (Fin.last m) hjm *
        longSegMat R.A (fun _ => b₁) 0 pr.1 (fin_zero_le _) := by
      rw [← longSegMat_congr_word R.A w₁ (fun _ => b₁) 0 pr.1 (fin_zero_le _) (fun k _ hk => hpref k hk),
          longSegMat_mul]
    have hSplit2 : longSegMat R.A (flipPrefix pr.1 w₁) 0 (Fin.last m) (fin_zero_le _) =
        longSegMat R.A w₁ pr.1 (Fin.last m) hjm *
        longSegMat R.A (fun _ => !b₁) 0 pr.1 (fin_zero_le _) := by
      have hSuf : longSegMat R.A (flipPrefix pr.1 w₁) pr.1 (Fin.last m) hjm =
          longSegMat R.A w₁ pr.1 (Fin.last m) hjm :=
        longSegMat_congr_word R.A _ _ _ _ _ (fun k hk _ => by simp [flipPrefix, not_lt.mpr hk])
      have hPre : longSegMat R.A (flipPrefix pr.1 w₁) 0 pr.1 (fin_zero_le _) =
          longSegMat R.A (fun _ => !b₁) 0 pr.1 (fin_zero_le _) :=
        longSegMat_congr_word R.A _ _ _ _ _ (fun k _ hk => by simp [flipPrefix, hk, hpref k hk])
      rw [← hSuf, ← hPre, longSegMat_mul]
    dsimp only [evalWordState]
    rw [hSplit1, hSplit2, powMGen_add R.M R.Minv R.mul_inv R.inv_mul R.comm]
    have hM1 : rectKron (longSegMat R.A w₁ pr.1 (Fin.last m) hjm *
        longSegMat R.A (fun _ => b₁) 0 pr.1 (fin_zero_le _)) (powMGen R.M R.Minv z₁) =
        rectKron (longSegMat R.A w₁ pr.1 (Fin.last m) hjm) (powMGen R.M R.Minv z₁) *
        rectKron (longSegMat R.A (fun _ => b₁) 0 pr.1 (fin_zero_le _)) 1 := by
      rw [rectKron_mul, Matrix.mul_one]
    have hM2 : rectKron (longSegMat R.A w₁ pr.1 (Fin.last m) hjm *
        longSegMat R.A (fun _ => !b₁) 0 pr.1 (fin_zero_le _))
        (powMGen R.M R.Minv z₁ * powMGen R.M R.Minv (shortUnitDiff S pr.2 b₁)) =
        rectKron (longSegMat R.A w₁ pr.1 (Fin.last m) hjm) (powMGen R.M R.Minv z₁) *
        rectKron (longSegMat R.A (fun _ => !b₁) 0 pr.1 (fin_zero_le _))
          (powMGen R.M R.Minv (shortUnitDiff S pr.2 b₁)) := by
      rw [rectKron_mul]
    rw [hM1, hM2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, R.src_eq pr hpr b₁ p₁ p₂ bdO bdI hm₁ hm₂]
  · rcases hSnk with ⟨rfl, rfl, rfl, pr, hpr, hsuff, rfl, hdz, bdI, bdO, hm₁, hm₂⟩
    dsimp only at hdz
    have hz : z₂ = z₁ + shortUnitDiff S pr.2 c₁ := by
      have := eq_add_of_sub_eq hdz; rw [add_comm] at this; exact this
    subst hz
    have hjm : pr.1.val ≤ (Fin.last m).val := Nat.lt_succ_iff.mp pr.1.isLt
    have hSplit1 : longSegMat R.A w₁ 0 (Fin.last m) (fin_zero_le _) =
        longSegMat R.A (fun _ => c₁) pr.1 (Fin.last m) hjm *
        longSegMat R.A w₁ 0 pr.1 (fin_zero_le _) := by
      rw [← longSegMat_congr_word R.A w₁ (fun _ => c₁) pr.1 (Fin.last m) hjm (fun k hk _ => hsuff k hk),
          longSegMat_mul]
    have hSplit2 : longSegMat R.A (flipSuffix pr.1 w₁) 0 (Fin.last m) (fin_zero_le _) =
        longSegMat R.A (fun _ => !c₁) pr.1 (Fin.last m) hjm *
        longSegMat R.A w₁ 0 pr.1 (fin_zero_le _) := by
      have hPre : longSegMat R.A (flipSuffix pr.1 w₁) 0 pr.1 (fin_zero_le _) =
          longSegMat R.A w₁ 0 pr.1 (fin_zero_le _) :=
        longSegMat_congr_word R.A _ _ _ _ _ (fun k _ hk => by simp [flipSuffix, not_le.mpr hk])
      have hSuf : longSegMat R.A (flipSuffix pr.1 w₁) pr.1 (Fin.last m) hjm =
          longSegMat R.A (fun _ => !c₁) pr.1 (Fin.last m) hjm :=
        longSegMat_congr_word R.A _ _ _ _ _ (fun k hk _ => by simp [flipSuffix, hk, hsuff k hk])
      rw [← hPre, ← hSuf, longSegMat_mul]
    dsimp only [evalWordState]
    rw [hSplit1, hSplit2, add_comm z₁, powMGen_add R.M R.Minv R.mul_inv R.inv_mul R.comm]
    have hM1 : rectKron (longSegMat R.A (fun _ => c₁) pr.1 (Fin.last m) hjm *
        longSegMat R.A w₁ 0 pr.1 (fin_zero_le _)) (powMGen R.M R.Minv z₁) =
        rectKron (longSegMat R.A (fun _ => c₁) pr.1 (Fin.last m) hjm) 1 *
        rectKron (longSegMat R.A w₁ 0 pr.1 (fin_zero_le _)) (powMGen R.M R.Minv z₁) := by
      rw [rectKron_mul, Matrix.one_mul]
    have hM2 : rectKron (longSegMat R.A (fun _ => !c₁) pr.1 (Fin.last m) hjm *
        longSegMat R.A w₁ 0 pr.1 (fin_zero_le _))
        (powMGen R.M R.Minv (shortUnitDiff S pr.2 c₁) * powMGen R.M R.Minv z₁) =
        rectKron (longSegMat R.A (fun _ => !c₁) pr.1 (Fin.last m) hjm)
          (powMGen R.M R.Minv (shortUnitDiff S pr.2 c₁)) *
        rectKron (longSegMat R.A w₁ 0 pr.1 (fin_zero_le _)) (powMGen R.M R.Minv z₁) := by
      rw [rectKron_mul]
    rw [hM1, hM2, ← dotProduct_vecMul_mulVec_rect, ← dotProduct_vecMul_mulVec_rect,
        R.snk_eq pr hpr c₁ q₁ q₂ bdI bdO hm₁ hm₂]

lemma evalWordState_eq_zero_of_mark {K : Type} [Field K] {m r : ℕ} {P : OneLongSeparateTheta m r}
    {S : ShortPencilShape r} (R : OneLongRealization K P S)
    {ctrl : WordCtrl m S} {z : Fin r → ℤ} (hM : WordZeroMark P S ctrl) :
    evalWordState R (ctrl, z) = 0 := by
  rcases ctrl with ⟨b, p, c, q, w⟩
  rcases hM with ⟨pr, hpr, hpref, bdO, bdI, hm, hno⟩ | ⟨pr, hpr, hsuff, bdI, bdO, hm, hno⟩
  · have hjm : pr.1.val ≤ (Fin.last m).val := Nat.lt_succ_iff.mp pr.1.isLt
    have hSplit : longSegMat R.A w 0 (Fin.last m) (fin_zero_le _) =
        longSegMat R.A w pr.1 (Fin.last m) hjm *
        longSegMat R.A (fun _ => b) 0 pr.1 (fin_zero_le _) := by
      rw [← longSegMat_congr_word R.A w (fun _ => b) 0 pr.1 (fin_zero_le _) (fun k _ hk => hpref k hk),
          longSegMat_mul]
    have hM1 : rectKron (longSegMat R.A w pr.1 (Fin.last m) hjm *
        longSegMat R.A (fun _ => b) 0 pr.1 (fin_zero_le _)) (powMGen R.M R.Minv z) =
        rectKron (longSegMat R.A w pr.1 (Fin.last m) hjm) (powMGen R.M R.Minv z) *
        rectKron (longSegMat R.A (fun _ => b) 0 pr.1 (fin_zero_le _)) 1 := by
      rw [rectKron_mul, Matrix.mul_one]
    dsimp only [evalWordState]
    rw [hSplit, hM1, ← Matrix.mulVec_mulVec, R.src_zero pr hpr b p bdO bdI hm hno,
        Matrix.mulVec_zero, dotProduct_zero]
  · have hjm : pr.1.val ≤ (Fin.last m).val := Nat.lt_succ_iff.mp pr.1.isLt
    have hSplit : longSegMat R.A w 0 (Fin.last m) (fin_zero_le _) =
        longSegMat R.A (fun _ => c) pr.1 (Fin.last m) hjm *
        longSegMat R.A w 0 pr.1 (fin_zero_le _) := by
      rw [← longSegMat_congr_word R.A w (fun _ => c) pr.1 (Fin.last m) hjm (fun k hk _ => hsuff k hk),
          longSegMat_mul]
    have hM1 : rectKron (longSegMat R.A (fun _ => c) pr.1 (Fin.last m) hjm *
        longSegMat R.A w 0 pr.1 (fin_zero_le _)) (powMGen R.M R.Minv z) =
        rectKron (longSegMat R.A (fun _ => c) pr.1 (Fin.last m) hjm) 1 *
        rectKron (longSegMat R.A w 0 pr.1 (fin_zero_le _)) (powMGen R.M R.Minv z) := by
      rw [rectKron_mul, Matrix.one_mul]
    dsimp only [evalWordState]
    rw [hSplit, hM1, ← dotProduct_vecMul_mulVec_rect, R.snk_zero pr hpr c q bdI bdO hm hno,
        zero_dotProduct]

open Classical in
/-- Over **ANY** field `K` (arbitrary characteristic `0` or `p`!), if every live full target term
has `wordSignedCount = 0`, then EVERY singular/rectangular realization `R` has equal world-0 and
world-1 full sums! -/
theorem oneLong_fullSum_eq_of_zeroSignedCount {K : Type} [Field K] {m r : ℕ}
    {P : OneLongSeparateTheta m r} {S : ShortPencilShape r}
    (hZero : ∀ b p q, IsLiveWordTerm P S b p q →
      wordSignedCount P S (wordTargetState m S b p q) = 0)
    (R : OneLongRealization K P S) :
    R.fullSum false = R.fullSum true := by
  have hWalkEq : ∀ {st₁ st₂}, Relation.ReflTransGen (WordMove P S) st₁ st₂ →
      evalWordState R st₁ = evalWordState R st₂ := by
    intro st₁ st₂ h; induction h with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (evalWordState_eq_of_move R hstep)
  have hDead0 : ∀ ctrl z, WordDead P S ctrl → evalWordState R (ctrl, z) = 0 := by
    rintro ctrl z ⟨ctrl₀, hM, e, hw⟩
    have hr := (wordMove_reachable_iff_projWalk ctrl ctrl₀ z (z + e)).mpr (by simpa using hw)
    exact (hWalkEq hr).trans (evalWordState_eq_zero_of_mark R hM)
  let Term := Bool × ShortSrcIdx S × ShortSnkIdx S
  let termVal (t : Term) : K := evalWordState R (wordTargetState m S t.1 t.2.1 t.2.2)
  let termSign (t : Term) : ℤ := if t.1 then -1 else 1
  let Live : Finset Term := Finset.univ.filter (fun t => IsLiveWordTerm P S t.1 t.2.1 t.2.2)
  have hDiffEq : R.fullSum false - R.fullSum true = ∑ t ∈ Live, (termSign t : K) * termVal t := by
    have hSumLive : (∑ t ∈ Live, (termSign t : K) * termVal t) =
        ∑ t : Term, if IsShortTargetTerm S t.1 t.2.1 t.2.2 then (termSign t : K) * termVal t else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro t _
      by_cases ht : IsShortTargetTerm S t.1 t.2.1 t.2.2
      · by_cases hL : IsLiveWordTerm P S t.1 t.2.1 t.2.2
        · simp only [ht, hL, ↓reduceIte]
        · have hd : WordDead P S (wordTargetCtrl m S t.1 t.2.1 t.2.2) := by
            unfold IsLiveWordTerm at hL; tauto
          simp only [ht, hL, ↓reduceIte, termVal, wordTargetState, hDead0 _ _ hd, mul_zero]
      · have hNotL : ¬ IsLiveWordTerm P S t.1 t.2.1 t.2.2 := fun h => ht h.1
        simp only [ht, hNotL, ↓reduceIte]
    rw [hSumLive, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp_rw [Fintype.sum_prod_type]
    simp only [termSign, termVal, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul]
    have hNeg : (∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
        if IsShortTargetTerm S true p q then -evalWordState R (wordTargetState m S true p q) else 0) =
        -R.fullSum true := by
      unfold OneLongRealization.fullSum
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro p _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> simp
    rw [hNeg, ← sub_eq_add_neg]; unfold OneLongRealization.fullSum; rfl
  apply sub_eq_zero.mp
  rw [hDiffEq]
  let classOf (t : Term) : Finset Term :=
    Live.filter (fun t' => Relation.ReflTransGen (WordMove P S)
      (wordTargetState m S t.1 t.2.1 t.2.2) (wordTargetState m S t'.1 t'.2.1 t'.2.2))
  let classes : Finset (Finset Term) := Live.image classOf
  have hCover : classes.biUnion id = Live := by
    ext t; simp only [classes, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, ht⟩; exact (Finset.mem_filter.mp ht).1
    · intro ht; exact ⟨classOf t, ⟨t, ht, rfl⟩, Finset.mem_filter.mpr ⟨ht, .refl⟩⟩
  have hDisj : Set.PairwiseDisjoint (classes : Set (Finset Term)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨t₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    apply hne
    have h12 := (Finset.mem_filter.mp ht1).2.trans (wordMove_reachable_symm (Finset.mem_filter.mp ht2).2)
    ext u; simp only [classOf, Finset.mem_filter]
    exact ⟨fun ⟨hu, h⟩ => ⟨hu, (wordMove_reachable_symm h12).trans h⟩,
           fun ⟨hu, h⟩ => ⟨hu, h12.trans h⟩⟩
  rw [← hCover, Finset.sum_biUnion hDisj]
  apply Finset.sum_eq_zero; intro C hC
  rcases Finset.mem_image.mp hC with ⟨t₀, ht₀L, rfl⟩
  have hConst : ∀ t ∈ classOf t₀, termVal t = termVal t₀ := fun t ht =>
    (hWalkEq (Finset.mem_filter.mp ht).2).symm
  calc (∑ t ∈ classOf t₀, (termSign t : K) * termVal t)
      = ∑ t ∈ classOf t₀, (termSign t : K) * termVal t₀ :=
        Finset.sum_congr rfl (fun t ht => by rw [hConst t ht])
    _ = ((∑ t ∈ classOf t₀, termSign t : ℤ) : K) * termVal t₀ := by
        rw [← Finset.sum_mul, Int.cast_sum]
    _ = (wordSignedCount P S (wordTargetState m S t₀.1 t₀.2.1 t₀.2.2) : K) * termVal t₀ := by
        congr 2; unfold wordSignedCount classOf
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro t _
        by_cases h1 : IsLiveWordTerm P S t.1 t.2.1 t.2.2 <;>
          by_cases h2 : Relation.ReflTransGen (WordMove P S)
            (wordTargetState m S t₀.1 t₀.2.1 t₀.2.2) (wordTargetState m S t.1 t.2.1 t.2.2) <;>
          simp [termSign, h1, h2]
    _ = 0 := by
        rw [hZero t₀.1 t₀.2.1 t₀.2.2 (Finset.mem_filter.mp ht₀L).2, Int.cast_zero, zero_mul]

/-! ### 1d. Prefix-Quotient `{0, 1}` Construction (`longPrefix_construct_ratTwin` & `longPrefix_wordTest_iff`) -/

/-- Unit-arm domain on short arm `a` for modulus `N > 0`: `ZMod N` if unit, `PUnit` otherwise. -/
private def longUnitDom {r : ℕ} (S : ShortPencilShape r) (N : ℕ) (a : Fin r) : Type :=
  if S.isUnit a = true then ZMod N else PUnit

private instance instFintypeLongUnitDom {r : ℕ} (S : ShortPencilShape r) (N : ℕ) [NeZero N] (a : Fin r) :
    Fintype (longUnitDom S N a) :=
  if h : S.isUnit a = true then
    Fintype.ofEquiv (ZMod N) (Equiv.cast (by simp [longUnitDom, h] : ZMod N = longUnitDom S N a))
  else
    Fintype.ofEquiv PUnit (Equiv.cast (by simp [longUnitDom, h] : PUnit = longUnitDom S N a))

private instance instDecEqLongUnitDom {r : ℕ} (S : ShortPencilShape r) (N : ℕ) [NeZero N] (a : Fin r) :
    DecidableEq (longUnitDom S N a) :=
  if h : S.isUnit a = true then
    (Equiv.cast (by simp [longUnitDom, h] : longUnitDom S N a = ZMod N)).decidableEq
  else
    (Equiv.cast (by simp [longUnitDom, h] : longUnitDom S N a = PUnit)).decidableEq

/-- Embed a tuple of unit-arm coordinates into `Fin r → ZMod N` (zero on non-unit arms). -/
private def longUnitToZMod {r : ℕ} (S : ShortPencilShape r) (N : ℕ)
    (u : ∀ a : Fin r, longUnitDom S N a) : Fin r → ZMod N :=
  fun a => if h : S.isUnit a = true then cast (by simp [longUnitDom, h]) (u a) else 0

/-- Project `v : Fin r → ZMod N` back into `∀ a, longUnitDom S N a`. -/
private def longUnitOfZMod {r : ℕ} (S : ShortPencilShape r) (N : ℕ)
    (v : Fin r → ZMod N) : ∀ a : Fin r, longUnitDom S N a :=
  fun a => if h : S.isUnit a = true then cast (by simp [longUnitDom, h]) (v a)
           else cast (by simp [longUnitDom, h]) PUnit.unit

private lemma longUnitOfTo {r : ℕ} (S : ShortPencilShape r) (N : ℕ)
    (u : ∀ a : Fin r, longUnitDom S N a) :
    longUnitOfZMod S N (longUnitToZMod S N u) = u := by
  funext a
  by_cases h : S.isUnit a = true
  · simp [longUnitOfZMod, longUnitToZMod, h]
  · simp only [longUnitOfZMod, h]
    have hEq : longUnitDom S N a = PUnit := by simp [longUnitDom, h]
    have : cast hEq (cast hEq.symm PUnit.unit) = cast hEq (u a) := Subsingleton.elim _ _
    simpa using congrArg (cast hEq.symm) this

private lemma longUnitToOf {r : ℕ} (S : ShortPencilShape r) (N : ℕ)
    (v : Fin r → ZMod N) (hv : ∀ a, S.isUnit a = false → v a = 0) :
    longUnitToZMod S N (longUnitOfZMod S N v) = v := by
  funext a
  by_cases h : S.isUnit a = true
  · simp [longUnitToZMod, longUnitOfZMod, h]
  · have hf : S.isUnit a = false := Bool.eq_false_iff.mpr h
    simp [longUnitToZMod, h, hv a hf]

/-- Cyclic unit shift `u ↦ u + 1` in world `true`, identity in world `false`. -/
private def longShiftUnit {r : ℕ} (S : ShortPencilShape r) (N : ℕ) (b : Bool) (a : Fin r)
    (x : longUnitDom S N a) : longUnitDom S N a :=
  if h : b = true ∧ S.isUnit a = true then
    cast (by simp [longUnitDom, h.2]) (cast (by simp [longUnitDom, h.2]) x + (1 : ZMod N))
  else x

private lemma longShiftUnit_toZMod {r : ℕ} (S : ShortPencilShape r) (N : ℕ) (b : Bool)
    (u : ∀ a : Fin r, longUnitDom S N a) (a : Fin r) :
    longUnitToZMod S N (fun k => longShiftUnit S N b k (u k)) a =
      longUnitToZMod S N u a + if b = true ∧ S.isUnit a = true then 1 else 0 := by
  by_cases hu : S.isUnit a = true
  · cases b <;> simp [longUnitToZMod, longShiftUnit, hu]
  · simp [longUnitToZMod, hu]

/-- Integer-to-`ZMod N` reduction restricted to unit arms (zero on non-unit arms). -/
private def shortRedN {r : ℕ} (S : ShortPencilShape r) (N : ℕ) : (Fin r → ℤ) →+ (Fin r → ZMod N) where
  toFun z a := if S.isUnit a = true then (z a : ZMod N) else 0
  map_zero' := by funext a; simp
  map_add' x y := by funext a; by_cases h : S.isUnit a = true <;> simp [h]

/-- Raw prefix term `(b, p, a, w_pref)` at cut `k : Fin (m + 1)`. -/
abbrev PrefixTerm (m : ℕ) {r : ℕ} (S : ShortPencilShape r) (N : ℕ) (k : Fin (m + 1)) : Type :=
  Bool × ShortSrcIdx S × (∀ a : Fin r, longUnitDom S N a) × (Fin k.val → Bool)

/-- Append one bit `s : Bool` to a prefix word of length `k`. -/
def appendPrefixWord {k : ℕ} (w : Fin k → Bool) (s : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then w ⟨i.val, h⟩ else s

/-- Append one bit `s : Bool` to a raw prefix term at cut `j.castSucc` to obtain a term at `j.succ`. -/
def appendPrefixTerm {m r : ℕ} {S : ShortPencilShape r} {N : ℕ} (j : Fin m)
    (t : PrefixTerm m S N j.castSucc) (s : Bool) : PrefixTerm m S N j.succ :=
  (t.1, t.2.1, t.2.2.1, appendPrefixWord t.2.2.2 s)

/-- Append a constant word of length `l - i` to a prefix term at cut `i`. -/
def extendPrefixTerm {m r : ℕ} {S : ShortPencilShape r} {N : ℕ}
    (i j : Fin (m + 1)) (_hij : i.val ≤ j.val)
    (t : PrefixTerm m S N i) (ext : Fin m → Bool) : PrefixTerm m S N j :=
  (t.1, t.2.1, t.2.2.1, fun idx =>
    if h : idx.val < i.val then t.2.2.2 ⟨idx.val, h⟩ else ext ⟨idx.val, by have := j.isLt; omega⟩)

/-- One-step prefix equivalence relation at cut `k` (observed long intervals `≤ k` and source
prefixes `≤ k`). -/
def PrefixRel {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (N : ℕ)
    (k : Fin (m + 1)) (t₁ t₂ : PrefixTerm m S N k) : Prop :=
  let (b₁, p₁, a₁, w₁) := t₁
  let (b₂, p₂, a₂, w₂) := t₂
  (b₁ = b₂ ∧ p₁ = p₂ ∧ a₁ = a₂ ∧
    ∃ iv ∈ P.intervals, iv.2.val ≤ k.val ∧
      (∃ s : Bool, ∀ idx : Fin k.val, iv.1.val ≤ idx.val → idx.val < iv.2.val → w₁ idx = s) ∧
      w₂ = fun idx => if iv.1.val ≤ idx.val ∧ idx.val < iv.2.val then !(w₁ idx) else w₁ idx) ∨
  (b₂ = !b₁ ∧
    ∃ pr ∈ P.srcPrems, pr.1.val ≤ k.val ∧
      (∀ idx : Fin k.val, idx.val < pr.1.val → w₁ idx = b₁) ∧
      w₂ = (fun idx => if idx.val < pr.1.val then !(w₁ idx) else w₁ idx) ∧
      longUnitToZMod S N a₂ = longUnitToZMod S N a₁ - shortRedN S N (shortUnitDiff S pr.2 b₁) ∧
      ∃ (bdO : LegAssign S.OutIdx pr.2) (bdI : LegAssign S.InIdx (Finset.univ \ pr.2)),
        ShortSrcMatches S pr.2 b₁ p₁ bdO bdI ∧ ShortSrcMatches S pr.2 (!b₁) p₂ bdO bdI)

/-- Source zero-mark predicate at cut `k`. -/
def PrefixMark {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (N : ℕ)
    (k : Fin (m + 1)) (t : PrefixTerm m S N k) : Prop :=
  let (b, p, _, w) := t
  ∃ pr ∈ P.srcPrems, pr.1.val ≤ k.val ∧
    (∀ idx : Fin k.val, idx.val < pr.1.val → w idx = b) ∧
    ∃ (bdO : LegAssign S.OutIdx pr.2) (bdI : LegAssign S.InIdx (Finset.univ \ pr.2)),
      ShortSrcMatches S pr.2 b p bdO bdI ∧ ¬ ∃ p', ShortSrcMatches S pr.2 (!b) p' bdO bdI

/-- A prefix term is dead at cut `k` if its `PrefixRel`-class meets `PrefixMark`. -/
def PrefixDead {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (N : ℕ)
    (k : Fin (m + 1)) (t : PrefixTerm m S N k) : Prop :=
  ∃ t₀, PrefixMark P S N k t₀ ∧ Relation.EqvGen (PrefixRel P S N k) t t₀

private lemma prefixRel_append {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) (j : Fin m) (s : Bool) {t₁ t₂ : PrefixTerm m S N j.castSucc}
    (h : PrefixRel P S N j.castSucc t₁ t₂) :
    PrefixRel P S N j.succ (appendPrefixTerm j t₁ s) (appendPrefixTerm j t₂ s) := by
  rcases t₁ with ⟨b₁, p₁, a₁, w₁⟩
  rcases t₂ with ⟨b₂, p₂, a₂, w₂⟩
  rcases h with ⟨rfl, rfl, rfl, iv, hiv, hle, ⟨c, hc⟩, rfl⟩ |
    ⟨rfl, pr, hpr, hle, hpref, rfl, ha, bdO, bdI, hm₁, hm₂⟩
  · refine Or.inl ⟨rfl, rfl, rfl, iv, hiv, Nat.le_succ_of_le hle, ⟨c, fun idx h1 h2 => ?_⟩, ?_⟩
    · have hlt : idx.val < j.val := lt_of_lt_of_le h2 hle
      simpa [appendPrefixWord, hlt] using hc ⟨idx.val, hlt⟩ h1 h2
    · funext idx
      by_cases hlt : idx.val < j.val
      · simp [appendPrefixWord, hlt]
      · simp only [Fin.val_castSucc] at hle
        have hnot : ¬ (iv.1.val ≤ idx.val ∧ idx.val < iv.2.val) := by omega
        simp [appendPrefixWord, hlt, hnot]
  · refine Or.inr ⟨rfl, pr, hpr, Nat.le_succ_of_le hle, fun idx hlt => ?_, ?_, ha, bdO, bdI, hm₁, hm₂⟩
    · have hjlt : idx.val < j.val := lt_of_lt_of_le hlt hle
      simpa [appendPrefixWord, hjlt] using hpref ⟨idx.val, hjlt⟩ hlt
    · funext idx
      by_cases hjlt : idx.val < j.val
      · simp [appendPrefixWord, hjlt]
      · simp only [Fin.val_castSucc] at hle
        have hnot : ¬ (idx.val < pr.1.val) := by omega
        simp [appendPrefixWord, hjlt, hnot]

private lemma prefixMark_append {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) (j : Fin m) (s : Bool) {t : PrefixTerm m S N j.castSucc}
    (h : PrefixMark P S N j.castSucc t) :
    PrefixMark P S N j.succ (appendPrefixTerm j t s) := by
  rcases t with ⟨b, p, a, w⟩
  rcases h with ⟨pr, hpr, hle, hpref, bdO, bdI, hm, hno⟩
  refine ⟨pr, hpr, Nat.le_succ_of_le hle, fun idx hlt => ?_, bdO, bdI, hm, hno⟩
  have hjlt : idx.val < j.val := lt_of_lt_of_le hlt hle
  simpa [appendPrefixWord, hjlt] using hpref ⟨idx.val, hjlt⟩ hlt

private lemma prefixDead_append {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) (j : Fin m) (s : Bool) {t : PrefixTerm m S N j.castSucc}
    (h : PrefixDead P S N j.castSucc t) :
    PrefixDead P S N j.succ (appendPrefixTerm j t s) := by
  rcases h with ⟨t₀, hM, hEqv⟩
  have hEqv' : Relation.EqvGen (PrefixRel P S N j.succ)
      (appendPrefixTerm j t s) (appendPrefixTerm j t₀ s) := by
    clear hM
    induction hEqv with
    | rel _ _ hr => exact .rel _ _ (prefixRel_append P S N j s hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact ⟨appendPrefixTerm j t₀ s, prefixMark_append P S N j s hM, hEqv'⟩

/-- Quotient space of prefix equivalence classes at cut `k`. -/
abbrev PrefixQuot (m : ℕ) {r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) (k : Fin (m + 1)) : Type :=
  Quot (PrefixRel P S N k)

open Classical in
private noncomputable instance instFintypePrefixQuot {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N] (k : Fin (m + 1)) :
    Fintype (PrefixQuot m P S N k) :=
  @Fintype.ofFinite _ (Finite.of_surjective (Quot.mk (PrefixRel P S N k)) Quot.exists_rep)

/-- Deterministic append step on quotient classes `PrefixQuot j.castSucc → PrefixQuot j.succ`. -/
def prefixQuotStep {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) (j : Fin m) (s : Bool) :
    PrefixQuot m P S N j.castSucc → PrefixQuot m P S N j.succ :=
  Quot.lift (fun t => Quot.mk _ (appendPrefixTerm j t s))
    (fun _ _ h => Quot.sound (prefixRel_append P S N j s h))

/-- Well-defined dead predicate on quotient classes `PrefixQuot k`. -/
def prefixQuotDead {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) (k : Fin (m + 1)) : PrefixQuot m P S N k → Prop :=
  Quot.lift (PrefixDead P S N k) (fun _ _ h => propext
    ⟨fun ⟨t₀, hM, he⟩ => ⟨t₀, hM, .trans _ _ _ (.symm _ _ (.rel _ _ h)) he⟩,
     fun ⟨t₀, hM, he⟩ => ⟨t₀, hM, .trans _ _ _ (.rel _ _ h) he⟩⟩)

/-- `extendPrefixTerm` on identical endpoints is the identity. -/
private lemma extendPrefixTerm_self {m r : ℕ} {S : ShortPencilShape r} {N : ℕ}
    (i : Fin (m + 1)) (t : PrefixTerm m S N i) (w : Fin m → Bool) :
    extendPrefixTerm i i le_rfl t w = t := by
  rcases t with ⟨b, p, a, wp⟩
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by
    simp [extendPrefixTerm])))

/-- Appending one bit `w k` to `extendPrefixTerm i k.castSucc` equals `extendPrefixTerm i k.succ`. -/
private lemma appendPrefixTerm_extendPrefixTerm {m r : ℕ} {S : ShortPencilShape r} {N : ℕ}
    (i : Fin (m + 1)) (k : Fin m) (hik : i.val ≤ k.castSucc.val)
    (t : PrefixTerm m S N i) (w : Fin m → Bool) :
    appendPrefixTerm k (extendPrefixTerm i k.castSucc hik t w) (w k) =
      extendPrefixTerm i k.succ (by simp only [Fin.val_castSucc] at hik; simp only [Fin.val_succ]; omega) t w := by
  rcases t with ⟨b, p, a, wp⟩
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_)))
  simp only [Fin.val_castSucc] at hik
  by_cases h1 : idx.val < k.val
  · simp only [appendPrefixTerm, appendPrefixWord, extendPrefixTerm, h1, ↓reduceDIte]
  · have h2 : ¬ idx.val < i.val := by omega
    have h3 : idx.val = k.val := by have := idx.isLt; simp only [Fin.val_succ] at this; omega
    simp only [appendPrefixTerm, appendPrefixWord, extendPrefixTerm, h1, h2, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp only; omega)

/-- Monotonicity of `PrefixDead` along forward word extensions. -/
private lemma prefixDead_extend {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) (i j : Fin (m + 1)) (hij : i.val ≤ j.val) (w : Fin m → Bool)
    (t : PrefixTerm m S N i) (hd : PrefixDead P S N i t) :
    PrefixDead P S N j (extendPrefixTerm i j hij t w) := by
  obtain ⟨d, hdEq⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have hEq : j = i := Fin.ext (by omega)
    subst hEq
    rwa [extendPrefixTerm_self]
  | succ d ih =>
    have hjPos : 0 < j.val := by omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
      ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hik : i.val ≤ k.castSucc.val := by
      simp only [Fin.val_succ] at hdEq; simp only [Fin.val_castSucc]; omega
    have hPrev := ih k.castSucc hik (by simp only [Fin.val_succ] at hdEq; simp only [Fin.val_castSucc]; omega)
    have hStep := prefixDead_append P S N k (w k) hPrev
    rwa [appendPrefixTerm_extendPrefixTerm i k hik t w] at hStep

open Classical in
/-- Transition matrix of the prefix-quotient automaton on cut `j`. -/
private noncomputable def prefixQuotMat (K : Type) [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (s : Bool) (j : Fin m) :
    Matrix (PrefixQuot m P S N j.succ) (PrefixQuot m P S N j.castSucc) K :=
  Matrix.of fun v u => if v = prefixQuotStep P S N j s u ∧ ¬ prefixQuotDead P S N j.succ v then 1 else 0

open Classical in
/-- Strict segment product (`i < j`) of `prefixQuotMat` evaluates deterministically to the extended
quotient class if live, else `0`. -/
private lemma longSegMat_prefixQuot_eval (K : Type) [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (w : Fin m → Bool) (i j : Fin (m + 1)) (hij : i.val < j.val)
    (v : PrefixQuot m P S N j) (t : PrefixTerm m S N i) :
    longSegMat (prefixQuotMat K P S N) w i j (le_of_lt hij) v (Quot.mk _ t) =
      if v = Quot.mk _ (extendPrefixTerm i j (le_of_lt hij) t w) ∧ ¬ prefixQuotDead P S N j v then 1 else 0 := by
  obtain ⟨d, hdEq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  induction d generalizing j with
  | zero =>
    have hjPos : 0 < j.val := by omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
      ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hiEq : i = k.castSucc := Fin.ext (by simp only [Fin.val_succ] at hdEq; simp only [Fin.val_castSucc]; omega)
    subst hiEq
    rw [longSegMat_succ _ w k.castSucc k le_rfl, longSegMat_self, Matrix.mul_one]
    simp only [prefixQuotMat, Matrix.of_apply, prefixQuotStep]
    have hApp : appendPrefixTerm k t (w k) = extendPrefixTerm k.castSucc k.succ (le_of_lt hij) t w := by
      have h := appendPrefixTerm_extendPrefixTerm k.castSucc k le_rfl t w
      rwa [extendPrefixTerm_self] at h
    change (if v = Quot.mk _ (appendPrefixTerm k t (w k)) ∧ ¬ prefixQuotDead P S N k.succ v then (1 : K) else 0) = _
    rw [hApp]
  | succ d ih =>
    have hjPos : 0 < j.val := by omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
      ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hikLt : i.val < k.castSucc.val := by
      simp only [Fin.val_succ] at hdEq; simp only [Fin.val_castSucc]; omega
    rw [longSegMat_succ _ w i k (le_of_lt hikLt), Matrix.mul_apply]
    let tMid := extendPrefixTerm i k.castSucc (le_of_lt hikLt) t w
    have hApp : appendPrefixTerm k tMid (w k) = extendPrefixTerm i k.succ (le_of_lt hij) t w :=
      appendPrefixTerm_extendPrefixTerm i k (le_of_lt hikLt) t w
    rw [Finset.sum_eq_single (Quot.mk _ tMid)]
    · rw [ih k.castSucc hikLt (Quot.mk _ tMid) (by simp only [Fin.val_succ] at hdEq; simp only [Fin.val_castSucc]; omega)]
      simp only [prefixQuotMat, Matrix.of_apply, prefixQuotStep, hApp]
      dsimp only [tMid]
      by_cases hDeadJ : prefixQuotDead P S N k.castSucc (Quot.mk _ (extendPrefixTerm i k.castSucc (le_of_lt hikLt) t w))
      · have hDeadSucc : prefixQuotDead P S N k.succ
            (Quot.mk _ (extendPrefixTerm i k.succ (le_of_lt hij) t w)) := by
          rw [← hApp]; exact prefixDead_append P S N k (w k) hDeadJ
        have hNotBoth : ¬ (v = Quot.mk _ (extendPrefixTerm i k.succ (le_of_lt hij) t w) ∧
            ¬ prefixQuotDead P S N k.succ v) := by
          rintro ⟨rfl, hnd⟩; exact hnd hDeadSucc
        simp [hDeadJ, hNotBoth]
      · simp [hDeadJ]
    · intro u _ hne
      rw [ih k.castSucc hikLt u (by simp only [Fin.val_succ] at hdEq; simp only [Fin.val_castSucc]; omega)]
      dsimp only [tMid] at hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every `PrefixRel m` step induces a `ProjMove` preserving `d - a` (modulo `N`) for any fixed
sink `(c, q)`! -/
private lemma prefixRel_last_to_projMove {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ)
    {t₁ t₂ : PrefixTerm m S N (Fin.last m)} (h : PrefixRel P S N (Fin.last m) t₁ t₂)
    (c : Bool) (q : ShortSnkIdx S) :
    ∃ Δz : Fin r → ℤ,
      ProjMove P S (t₁.1, t₁.2.1, c, q, t₁.2.2.2) (t₂.1, t₂.2.1, c, q, t₂.2.2.2) Δz ∧
      longUnitToZMod S N t₂.2.2.1 = longUnitToZMod S N t₁.2.2.1 - shortRedN S N Δz := by
  rcases t₁ with ⟨b₁, p₁, a₁, w₁⟩
  rcases t₂ with ⟨b₂, p₂, a₂, w₂⟩
  rcases h with ⟨rfl, rfl, rfl, iv, hiv, _, ⟨s, hs⟩, rfl⟩ |
    ⟨rfl, pr, hpr, _, hpref, rfl, ha, bdO, bdI, hm₁, hm₂⟩
  · exact ⟨0, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, iv, hiv, ⟨s, hs⟩, rfl⟩, by simp⟩
  · exact ⟨shortUnitDiff S pr.2 b₁,
      Or.inr (Or.inl ⟨rfl, rfl, rfl, pr, hpr, hpref, rfl, rfl, bdO, bdI, hm₁, hm₂⟩), ha⟩

private lemma prefixMark_last_to_zeroMark {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ)
    {t : PrefixTerm m S N (Fin.last m)} (h : PrefixMark P S N (Fin.last m) t)
    (c : Bool) (q : ShortSnkIdx S) :
    WordZeroMark P S (t.1, t.2.1, c, q, t.2.2.2) := by
  rcases t with ⟨b, p, a, w⟩
  rcases h with ⟨pr, hpr, _, hpref, bdO, bdI, hm, hno⟩
  exact Or.inl ⟨pr, hpr, hpref, bdO, bdI, hm, hno⟩

/-- Wire domains of the prefix-quotient `{0, 1}` rational twin. -/
private def prefixTwinDom {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) : OneLongLeg m r → Type
  | .longWire k => PrefixQuot m P S N k
  | .shortIn a => S.InIdx a × longUnitDom S N a
  | .shortOut a => S.OutIdx a × longUnitDom S N a

open Classical in
private noncomputable instance instFintypePrefixTwinDom {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N] : ∀ l : OneLongLeg m r, Fintype (prefixTwinDom P S N l)
  | .longWire k => instFintypePrefixQuot P S N k
  | .shortIn a => inferInstanceAs (Fintype (S.InIdx a × longUnitDom S N a))
  | .shortOut a => inferInstanceAs (Fintype (S.OutIdx a × longUnitDom S N a))

open Classical in
private noncomputable instance instDecEqPrefixTwinDom {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N] : ∀ l : OneLongLeg m r, DecidableEq (prefixTwinDom P S N l)
  | .longWire _ => inferInstance
  | .shortIn _ => inferInstance
  | .shortOut _ => inferInstance

/-- Wire-dimension upper bound of the prefix-quotient `{0, 1}` construction for shape `S` and
modulus `N`. -/
def longPrefixDimBound (m : ℕ) {r : ℕ} (S : ShortPencilShape r) (N : ℕ) : ℕ :=
  max (2 * (∏ a : Fin r, Fintype.card (S.InIdx a)) * N ^ r * 2 ^ m)
    (Finset.univ.sup (fun a : Fin r => max (Fintype.card (S.InIdx a) * N) (Fintype.card (S.OutIdx a) * N)))

private lemma prefixQuot_card_le {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N] (k : Fin (m + 1)) :
    Fintype.card (PrefixQuot m P S N k) ≤
      2 * (∏ a : Fin r, Fintype.card (S.InIdx a)) * N ^ r * 2 ^ m := by
  classical
  have hSurj : Function.Surjective (Quot.mk (PrefixRel P S N k)) := Quot.exists_rep
  have hLe1 : Fintype.card (PrefixQuot m P S N k) ≤ Fintype.card (PrefixTerm m S N k) :=
    Fintype.card_le_of_surjective _ hSurj
  have hUnitLe : ∀ a : Fin r, Fintype.card (longUnitDom S N a) ≤ N := by
    intro a
    by_cases h : S.isUnit a = true
    · have hEq : longUnitDom S N a = ZMod N := by simp [longUnitDom, h]
      have hC := Fintype.card_congr (Equiv.cast hEq)
      rw [hC, ZMod.card]
    · have hEq : longUnitDom S N a = PUnit := by simp [longUnitDom, h]
      have hC := Fintype.card_congr (Equiv.cast hEq)
      rw [hC, Fintype.card_punit]
      exact Nat.pos_of_ne_zero (NeZero.ne N)
  have hProdUnit : (∏ a : Fin r, Fintype.card (longUnitDom S N a)) ≤ N ^ r := by
    calc (∏ a : Fin r, Fintype.card (longUnitDom S N a))
        ≤ ∏ _a : Fin r, N := Finset.prod_le_prod (fun a _ => hUnitLe a)
      _ = N ^ r := by simp
  have hPow2 : 2 ^ k.val ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp k.isLt)
  have hTermCard : Fintype.card (PrefixTerm m S N k) =
      2 * (∏ a : Fin r, Fintype.card (S.InIdx a)) *
        (∏ a : Fin r, Fintype.card (longUnitDom S N a)) * 2 ^ k.val := by
    simp only [PrefixTerm, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  rw [hTermCard] at hLe1
  calc Fintype.card (PrefixQuot m P S N k)
      ≤ 2 * (∏ a : Fin r, Fintype.card (S.InIdx a)) *
          (∏ a : Fin r, Fintype.card (longUnitDom S N a)) * 2 ^ k.val := hLe1
    _ ≤ 2 * (∏ a : Fin r, Fintype.card (S.InIdx a)) * N ^ r * 2 ^ m := by
        apply Nat.mul_le_mul _ hPow2
        exact Nat.mul_le_mul_left _ hProdUnit

open Classical in
/-- Given a live target term `(bStar, pStar, qStar)` with `wordSignedCount ≠ 0`, construct an
explicit **0/1 `OneLongRealization K P S`** over ANY characteristic-0 field `K` (and in particular
`ℚ`) with wire-dimension modulus `N > 0` separating all inequivalent target terms! -/
private theorem longPrefix_construct_zeroOne_realization {K : Type} [Field K] [CharZero K]
    {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (bStar : Bool) (pStar : ShortSrcIdx S) (qStar : ShortSnkIdx S)
    (hLive : IsLiveWordTerm P S bStar pStar qStar)
    (hCount : wordSignedCount P S (wordTargetState m S bStar pStar qStar) ≠ 0) :
    ∃ (N : ℕ) (_ : NeZero N) (Cmod : WordCtrl m S × (Fin r → ZMod N) → Prop),
      (∀ c₁ c₂ d z, ProjMove P S c₁ c₂ d → (Cmod (c₁, z) ↔ Cmod (c₂, z + shortRedN S N d))) ∧
      (∀ c z, Cmod (c, z) → ¬ WordZeroMark P S c) ∧
      (∀ b p q, IsShortTargetTerm S b p q →
        (Cmod (wordTargetCtrl m S b p q, shortRedN S N (shortTargetExp S b)) ↔
          IsLiveWordTerm P S b p q ∧
          Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
            (wordTargetState m S b p q))) ∧
      (∃ R : OneLongRealization K P S, R.fullSum false ≠ R.fullSum true) := by
  let ctrlStar : WordCtrl m S := wordTargetCtrl m S bStar pStar qStar
  let zStar : Fin r → ℤ := shortTargetExp S bStar
  let inComp (ctrl : WordCtrl m S) : Prop := ∃ e, ProjWalk P S ctrlStar ctrl e
  let π (ctrl : WordCtrl m S) : Fin r → ℤ :=
    if h : inComp ctrl then h.choose else 0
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
  let offset (t : Bool × ShortSrcIdx S × ShortSnkIdx S) : Fin r → ℤ :=
    shortTargetExp S t.1 - zStar - π (wordTargetCtrl m S t.1 t.2.1 t.2.2)
  let Bad : Finset (Fin r → ℤ) :=
    (Finset.univ.filter (fun t : Bool × ShortSrcIdx S × ShortSnkIdx S =>
      IsShortTargetTerm S t.1 t.2.1 t.2.2 ∧
      inComp (wordTargetCtrl m S t.1 t.2.1 t.2.2) ∧
      offset t ∉ L)).image offset
  have hBad : ∀ d ∈ Bad, d ∉ L := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
    exact (Finset.mem_filter.mp ht).2.2.2
  rcases exists_modulus_separating_subgroup L Bad hBad with ⟨N, hNpos, hNsep⟩
  have hNZ : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let Lmod : AddSubgroup (Fin r → ZMod N) := L.map (shortRedN S N)
  have hProjMoveUnit : ∀ c₁ c₂ d, ProjMove P S c₁ c₂ d → ∀ a, S.isUnit a = false → d a = 0 := by
    intro c₁ c₂ d hm a ha
    rcases c₁ with ⟨b₁, p₁, cc₁, q₁, w₁⟩
    rcases c₂ with ⟨b₂, p₂, cc₂, q₂, w₂⟩
    rcases hm with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, pr, _, _, _, rfl, _⟩ | ⟨_, _, _, pr, _, _, _, rfl, _⟩
    · rfl
    · cases b₁ <;> simp [shortUnitDiff, shortUnitInd, ha]
    · cases cc₁ <;> simp [shortUnitDiff, shortUnitInd, ha]
  have hProjWalkUnit : ∀ {c₁ c₂ d}, ProjWalk P S c₁ c₂ d → ∀ a, S.isUnit a = false → d a = 0 := by
    intro c₁ c₂ d hw
    induction hw with
    | nil _ => intro _ _; rfl
    | cons hm _ ih =>
      intro a ha
      simp [Pi.add_apply, hProjMoveUnit _ _ _ hm a ha, ih a ha]
  have hModIff : ∀ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
      IsShortTargetTerm S t.1 t.2.1 t.2.2 →
      inComp (wordTargetCtrl m S t.1 t.2.1 t.2.2) →
      (shortRedN S N (offset t) ∈ Lmod ↔ offset t ∈ L) := by
    intro t ht hc
    constructor
    · intro hMem
      by_contra hNotL
      rcases hMem with ⟨ℓ, hℓL, hℓEq⟩
      apply hNsep (offset t) (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hc, hNotL⟩, rfl⟩)
        ℓ hℓL
      intro a
      by_cases hu : S.isUnit a = true
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
        have h1 := congrFun hℓEq a
        simp only [shortRedN, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hu, ↓reduceIte] at h1
        rw [Int.cast_sub, h1, sub_self]
      · have hf : S.isUnit a = false := Bool.eq_false_iff.mpr hu
        have hπ0 : π (wordTargetCtrl m S t.1 t.2.1 t.2.2) a = 0 := hProjWalkUnit (hπWalk _ hc) a hf
        have hℓ0 : ℓ a = 0 := hProjWalkUnit hℓL a hf
        have hz1 : shortTargetExp S t.1 a = 0 := by cases t.1 <;> simp [shortTargetExp, shortUnitInd, hf]
        have hz2 : zStar a = 0 := by dsimp [zStar]; cases bStar <;> simp [shortTargetExp, shortUnitInd, hf]
        have hDiff0 : offset t a - ℓ a = 0 := by
          dsimp [offset]; simp [hz1, hz2, hπ0, hℓ0]
        rw [hDiff0]; exact dvd_zero _
    · intro hL; exact ⟨offset t, hL, rfl⟩
  let Cmod (p : WordCtrl m S × (Fin r → ZMod N)) : Prop :=
    inComp p.1 ∧ p.2 - shortRedN S N zStar - shortRedN S N (π p.1) ∈ Lmod
  have hCmodInv : ∀ c₁ c₂ d z, ProjMove P S c₁ c₂ d →
      (Cmod (c₁, z) ↔ Cmod (c₂, z + shortRedN S N d)) := by
    intro c₁ c₂ d z hm
    have hCompIff : inComp c₁ ↔ inComp c₂ :=
      ⟨fun ⟨e, hw⟩ => ⟨e + d, hw.trans (.single hm)⟩,
       fun ⟨e, hw⟩ => ⟨e + -d, hw.trans (.single hm.symm)⟩⟩
    constructor
    · rintro ⟨hc1, hz1⟩
      have hc2 : inComp c₂ := hCompIff.mp hc1
      refine ⟨hc2, ?_⟩
      have hLoop : π c₁ + d - π c₂ ∈ L := by
        have hw := (hπWalk c₁ hc1).trans ((ProjWalk.single hm).trans (hπWalk c₂ hc2).symm)
        change ProjWalk P S ctrlStar ctrlStar (π c₁ + d - π c₂)
        have hEq : π c₁ + (d + -(π c₂)) = π c₁ + d - π c₂ := by abel
        exact hEq ▸ hw
      have hAdd : (z + shortRedN S N d) - shortRedN S N zStar - shortRedN S N (π c₂) =
          (z - shortRedN S N zStar - shortRedN S N (π c₁)) + shortRedN S N (π c₁ + d - π c₂) := by
        simp only [map_sub, map_add]; abel
      rw [hAdd]
      exact Lmod.add_mem hz1 ⟨_, hLoop, rfl⟩
    · rintro ⟨hc2, hz2⟩
      have hc1 : inComp c₁ := hCompIff.mpr hc2
      refine ⟨hc1, ?_⟩
      have hLoop : π c₂ - d - π c₁ ∈ L := by
        have hw := (hπWalk c₂ hc2).trans ((ProjWalk.single hm.symm).trans (hπWalk c₁ hc1).symm)
        change ProjWalk P S ctrlStar ctrlStar (π c₂ - d - π c₁)
        have hEq : π c₂ + (-d + -(π c₁)) = π c₂ - d - π c₁ := by abel
        exact hEq ▸ hw
      have hAdd : z - shortRedN S N zStar - shortRedN S N (π c₁) =
          ((z + shortRedN S N d) - shortRedN S N zStar - shortRedN S N (π c₂)) +
            shortRedN S N (π c₂ - d - π c₁) := by
        simp only [map_sub]; abel
      rw [hAdd]
      exact Lmod.add_mem hz2 ⟨_, hLoop, rfl⟩
  have hCmodNoMark : ∀ c z, Cmod (c, z) → ¬ WordZeroMark P S c := by
    intro c _ ⟨⟨e, hw⟩, _⟩ hM
    exact hLive.2 ⟨c, hM, e, hw⟩
  have hCmodTarget : ∀ b p q, IsShortTargetTerm S b p q →
      (Cmod (wordTargetCtrl m S b p q, shortRedN S N (shortTargetExp S b)) ↔
        IsLiveWordTerm P S b p q ∧
        Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
          (wordTargetState m S b p q)) := by
    intro b p q ht
    constructor
    · rintro ⟨hc, hMem⟩
      have hOffEq : shortRedN S N (shortTargetExp S b) - shortRedN S N zStar -
          shortRedN S N (π (wordTargetCtrl m S b p q)) = shortRedN S N (offset (b, p, q)) := by
        dsimp [offset]; simp only [map_sub]
      rw [hOffEq, hModIff (b, p, q) ht hc] at hMem
      have hR := (hReachIff _ _ hc).mpr hMem
      refine ⟨⟨ht, ?_⟩, hR⟩
      rintro ⟨c₀, hM, e, hw⟩
      rcases hc with ⟨e₁, hw₁⟩
      exact hLive.2 ⟨c₀, hM, e₁ + e, hw₁.trans hw⟩
    · rintro ⟨_, hR⟩
      have hw := (wordMove_reachable_iff_projWalk _ _ _ _).mp hR
      have hc : inComp (wordTargetCtrl m S b p q) := ⟨_, hw⟩
      have hL := (hReachIff _ _ hc).mp hR
      refine ⟨hc, ?_⟩
      have hOffEq : shortRedN S N (shortTargetExp S b) - shortRedN S N zStar -
          shortRedN S N (π (wordTargetCtrl m S b p q)) = shortRedN S N (offset (b, p, q)) := by
        dsimp [offset]; simp only [map_sub]
      rw [hOffEq, hModIff (b, p, q) ht hc]
      exact hL
  -- Now construct the explicit 0/1 `OneLongRealization K P S`!
  let UnitP := ∀ a : Fin r, longUnitDom S N a
  let matM (a : Fin r) : Matrix UnitP UnitP K :=
    Matrix.of fun u₂ u₁ => if u₂ = Function.update u₁ a (longShiftUnit S N true a (u₁ a)) then 1 else 0
  let unshift (a : Fin r) (x : longUnitDom S N a) : longUnitDom S N a :=
    if h : S.isUnit a = true then
      cast (by simp [longUnitDom, h]) (cast (by simp [longUnitDom, h]) x - (1 : ZMod N))
    else x
  let matMinv (a : Fin r) : Matrix UnitP UnitP K :=
    Matrix.of fun u₂ u₁ => if u₂ = Function.update u₁ a (unshift a (u₁ a)) then 1 else 0
  have hShiftUn : ∀ a x, longShiftUnit S N true a (unshift a x) = x := by
    intro a x
    by_cases h : S.isUnit a = true
    · simp [longShiftUnit, unshift, h]
    · simp [longShiftUnit, unshift, h]
  have hUnShift : ∀ a x, unshift a (longShiftUnit S N true a x) = x := by
    intro a x
    by_cases h : S.isUnit a = true
    · simp [longShiftUnit, unshift, h]
    · simp [longShiftUnit, unshift, h]
  have hMulInv : ∀ a, matM a * matMinv a = 1 := by
    intro a; ext u₂ u₁
    simp only [matM, matMinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Function.update u₁ a (unshift a (u₁ a)))]
    · simp [Function.update_idem, hShiftUn]
    · intro u _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hInvMul : ∀ a, matMinv a * matM a = 1 := by
    intro a; ext u₂ u₁
    simp only [matM, matMinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Function.update u₁ a (longShiftUnit S N true a (u₁ a)))]
    · simp [Function.update_idem, hUnShift]
    · intro u _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hComm : ∀ a b, matM a * matM b = matM b * matM a := by
    intro a b; ext u₂ u₁
    simp only [matM, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (Function.update u₁ b (longShiftUnit S N true b (u₁ b))),
        Finset.sum_eq_single (Function.update u₁ a (longShiftUnit S N true a (u₁ a)))]
    · by_cases hab : a = b
      · subst hab; simp [Function.update_idem]
      · simp only [Function.update_of_ne hab, Function.update_of_ne (Ne.symm hab),
          Function.update_comm hab]
    · intro u _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Action of `powMGen matM matMinv z`: shifts `longUnitToZMod u` by `shortRedN S N z`!
  have hMatZPow : ∀ (a : Fin r) (z : ℤ) (u₂ u₁ : UnitP),
      matZPow (matM a) (matMinv a) z u₂ u₁ =
        if longUnitToZMod S N u₂ = longUnitToZMod S N u₁ +
            Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then (z : ZMod N) else 0) then 1 else 0 := by
    have hPowM : ∀ (a : Fin r) (k : ℕ) (u₂ u₁ : UnitP),
        (matM a ^ k) u₂ u₁ =
          if longUnitToZMod S N u₂ = longUnitToZMod S N u₁ +
              Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then (k : ZMod N) else 0) then 1 else 0 := by
      intro a k; induction k with
      | zero =>
        intro u₂ u₁
        have hU0 : Function.update (0 : Fin r → ZMod N) a 0 = 0 := Function.update_eq_self a (0 : Fin r → ZMod N)
        simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, ite_self, hU0, add_zero]
        have hIff : u₂ = u₁ ↔ longUnitToZMod S N u₂ = longUnitToZMod S N u₁ :=
          ⟨congrArg _, fun h => by rw [← longUnitOfTo S N u₂, ← longUnitOfTo S N u₁, h]⟩
        simp [hIff]
      | succ k ih =>
        intro u₂ u₁
        rw [pow_succ, Matrix.mul_apply]
        simp only [matM, Matrix.of_apply]
        rw [Finset.sum_eq_single (Function.update u₁ a (longShiftUnit S N true a (u₁ a)))]
        · rw [ih]; simp only [↓reduceIte, mul_one]
          congr 1; apply propext
          have hUpd : longUnitToZMod S N (Function.update u₁ a (longShiftUnit S N true a (u₁ a))) =
              longUnitToZMod S N u₁ + Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then 1 else 0) := by
            funext b
            by_cases hba : b = a
            · subst hba
              by_cases hu : S.isUnit b = true <;> simp [longUnitToZMod, longShiftUnit, hu]
            · simp [longUnitToZMod, Function.update_of_ne hba]
          rw [hUpd, add_assoc]
          have hSumF : Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then 1 else 0) +
              Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then (k : ZMod N) else 0) =
              Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then ((k + 1 : ℕ) : ZMod N) else 0) := by
            funext b
            by_cases hba : b = a
            · subst hba; by_cases hu : S.isUnit b = true <;> simp [hu, add_comm]
            · simp [Function.update_of_ne hba]
          rw [hSumF]
        · intro u _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hPowMinv : ∀ (a : Fin r) (k : ℕ) (u₂ u₁ : UnitP),
        (matMinv a ^ k) u₂ u₁ =
          if longUnitToZMod S N u₂ = longUnitToZMod S N u₁ +
              Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then -(k : ZMod N) else 0) then 1 else 0 := by
      intro a k; induction k with
      | zero =>
        intro u₂ u₁
        have hU0 : Function.update (0 : Fin r → ZMod N) a 0 = 0 := Function.update_eq_self a (0 : Fin r → ZMod N)
        simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, neg_zero, ite_self, hU0, add_zero]
        have hIff : u₂ = u₁ ↔ longUnitToZMod S N u₂ = longUnitToZMod S N u₁ :=
          ⟨congrArg _, fun h => by rw [← longUnitOfTo S N u₂, ← longUnitOfTo S N u₁, h]⟩
        simp [hIff]
      | succ k ih =>
        intro u₂ u₁
        rw [pow_succ, Matrix.mul_apply]
        simp only [matMinv, Matrix.of_apply]
        rw [Finset.sum_eq_single (Function.update u₁ a (unshift a (u₁ a)))]
        · rw [ih]; simp only [↓reduceIte, mul_one]
          congr 1; apply propext
          have hUpd : longUnitToZMod S N (Function.update u₁ a (unshift a (u₁ a))) =
              longUnitToZMod S N u₁ + Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then -1 else 0) := by
            funext b
            by_cases hba : b = a
            · subst hba
              by_cases hu : S.isUnit b = true <;> simp [longUnitToZMod, unshift, hu, sub_eq_add_neg]
            · simp [longUnitToZMod, Function.update_of_ne hba]
          rw [hUpd, add_assoc]
          have hSumF : Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then -1 else 0) +
              Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then -(k : ZMod N) else 0) =
              Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then -((k + 1 : ℕ) : ZMod N) else 0) := by
            funext b
            by_cases hba : b = a
            · subst hba
              by_cases hu : S.isUnit b = true <;> simp [hu]
            · simp [Function.update_of_ne hba]
          rw [hSumF]
        · intro u _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    intro a z u₂ u₁
    unfold matZPow
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]
      rw [hPowM a z.toNat u₂ u₁]
      have hcast : (z.toNat : ZMod N) = (z : ZMod N) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
      simp [hcast]
    · simp only [hz, ↓reduceIte]
      rw [hPowMinv a (-z).toNat u₂ u₁]
      have hcast : -((-z).toNat : ZMod N) = (z : ZMod N) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg, neg_neg]
      simp [hcast]
  have hPowMGen : ∀ (z : Fin r → ℤ) (u₂ u₁ : UnitP),
      powMGen matM matMinv z u₂ u₁ =
        if longUnitToZMod S N u₂ = longUnitToZMod S N u₁ + shortRedN S N z then 1 else 0 := by
    have hFold : ∀ (l : List (Fin r)), l.Nodup → ∀ (z : Fin r → ℤ) (u₂ u₁ : UnitP),
        (l.foldr (fun a acc => matZPow (matM a) (matMinv a) (z a) * acc) (1 : Matrix UnitP UnitP K)) u₂ u₁ =
          if longUnitToZMod S N u₂ = longUnitToZMod S N u₁ +
              fun b => if b ∈ l ∧ S.isUnit b = true then (z b : ZMod N) else 0 then 1 else 0 := by
      intro l hnd; induction l with
      | nil =>
        intro z u₂ u₁
        simp only [List.foldr, Matrix.one_apply, List.not_mem_nil, false_and, ↓reduceIte]
        have hIff : u₂ = u₁ ↔ longUnitToZMod S N u₂ = longUnitToZMod S N u₁ + fun _ => 0 := by
          constructor
          · rintro rfl; funext b; simp
          · intro h; rw [← longUnitOfTo S N u₂, ← longUnitOfTo S N u₁]; congr 1
            funext b; simpa using congrFun h b
        simp [hIff]
      | cons a l ih =>
        rcases List.nodup_cons.mp hnd with ⟨haNot, hnd'⟩
        intro z u₂ u₁
        simp only [List.foldr, Matrix.mul_apply]
        let tailV : Fin r → ZMod N :=
          longUnitToZMod S N u₁ + fun b => if b ∈ l ∧ S.isUnit b = true then (z b : ZMod N) else 0
        have hTailZ : ∀ b, S.isUnit b = false → tailV b = 0 := fun b hb => by
          simp [tailV, longUnitToZMod, hb]
        rw [Finset.sum_eq_single (longUnitOfZMod S N tailV)]
        · rw [ih hnd' z (longUnitOfZMod S N tailV) u₁, longUnitToOf S N tailV hTailZ]
          have hIte : (if tailV = longUnitToZMod S N u₁ + fun b => if b ∈ l ∧ S.isUnit b = true then (z b : ZMod N) else 0 then (1 : K) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd rfl h
          rw [hIte, mul_one, hMatZPow a (z a), longUnitToOf S N tailV hTailZ]
          have hRhs : tailV + Function.update (0 : Fin r → ZMod N) a (if S.isUnit a = true then (z a : ZMod N) else 0) =
              longUnitToZMod S N u₁ + fun b => if b ∈ a :: l ∧ S.isUnit b = true then (z b : ZMod N) else 0 := by
            funext b; simp only [tailV, Pi.add_apply]
            by_cases hba : b = a
            · subst hba
              have hbl : b ∉ l := haNot
              by_cases hu : S.isUnit b = true <;> simp [hbl, hu]
            · simp [hba]
          rw [hRhs]
        · intro u _ hne
          rw [ih hnd' z u u₁]
          have hNeV : longUnitToZMod S N u ≠ tailV := fun h => hne (by
            rw [← longUnitOfTo S N u, h])
          dsimp only [tailV] at hNeV
          simp [hNeV]
        · intro h; exact absurd (Finset.mem_univ _) h
    intro z u₂ u₁
    rw [powMGen, hFold (List.finRange r) (List.nodup_finRange r) z u₂ u₁]
    have hRhs : (fun b => if b ∈ List.finRange r ∧ S.isUnit b = true then (z b : ZMod N) else 0) =
        shortRedN S N z := by
      funext b; simp [shortRedN, List.mem_finRange]
    rw [hRhs]
  -- Define long-arm matrices `matA`, source `vecX`, sink `vecY` (all 0/1 entries!).
  let matA := prefixQuotMat K P S N
  -- Well-definedness of `Cmod` on `PrefixQuot (Fin.last m)` and `Cmod → ¬ PrefixDead`.
  have hCmodRespectsPrefix : ∀ (c : Bool) (q : ShortSnkIdx S) (d : UnitP)
      (t₁ t₂ : PrefixTerm m S N (Fin.last m)),
      PrefixRel P S N (Fin.last m) t₁ t₂ →
      (Cmod ((t₁.1, t₁.2.1, c, q, t₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) ↔
       Cmod ((t₂.1, t₂.2.1, c, q, t₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1)) := by
    intro c q d t₁ t₂ hr
    rcases prefixRel_last_to_projMove P S N hr c q with ⟨Δz, hm, ha⟩
    have hSub : longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1 =
        (longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) + shortRedN S N Δz := by
      rw [ha]; abel
    rw [hSub]
    exact hCmodInv _ _ Δz _ hm
  have hCmodNotDead : ∀ (c : Bool) (q : ShortSnkIdx S) (d : UnitP)
      (t : PrefixTerm m S N (Fin.last m)),
      Cmod ((t.1, t.2.1, c, q, t.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t.2.2.1) →
      ¬ PrefixDead P S N (Fin.last m) t := by
    intro c q d t hCm ⟨t₀, hM, hEqv⟩
    have hIff : ∀ {u₁ u₂ : PrefixTerm m S N (Fin.last m)},
        Relation.EqvGen (PrefixRel P S N (Fin.last m)) u₁ u₂ →
        (Cmod ((u₁.1, u₁.2.1, c, q, u₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N u₁.2.2.1) ↔
         Cmod ((u₂.1, u₂.2.1, c, q, u₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N u₂.2.2.1)) := by
      intro u₁ u₂ he
      induction he with
      | rel _ _ hr => exact hCmodRespectsPrefix c q d _ _ hr
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact hCmodNoMark _ _ ((hIff hEqv).mp hCm) (prefixMark_last_to_zeroMark P S N hM c q)
  -- Source vector `vecX`, sink covector `vecY` (all 0/1 entries!).
  let emptyW : Fin (0 : Fin (m + 1)).val → Bool := fun i => Fin.elim0 i
  let vecX (b : Bool) (p : ShortSrcIdx S) : PrefixQuot m P S N 0 × UnitP → K :=
    fun ⟨u, a⟩ => if u = Quot.mk _ (b, p, a, emptyW) ∧ ¬ prefixQuotDead P S N 0 u then 1 else 0
  let sinkPred (c : Bool) (q : ShortSnkIdx S) (d : UnitP) : PrefixQuot m P S N (Fin.last m) → Prop :=
    Quot.lift (fun t => Cmod ((t.1, t.2.1, c, q, t.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t.2.2.1))
      (fun _ _ hr => propext (hCmodRespectsPrefix c q d _ _ hr))
  let vecY (c : Bool) (q : ShortSnkIdx S) : PrefixQuot m P S N (Fin.last m) × UnitP → K :=
    fun ⟨v, d⟩ => if sinkPred c q d v then 1 else 0
  -- Helper: evaluate `rectKron (longSegMat matA (fun _ => b) 0 j) (powMGen matM matMinv e) *ᵥ vecX b p`.
  have hSrcApply : ∀ (b : Bool) (p : ShortSrcIdx S) (j : Fin (m + 1)) (e : Fin r → ℤ)
      (v : PrefixQuot m P S N j) (a' : UnitP),
      (rectKron (longSegMat matA (fun _ => b) 0 j (fin_zero_le _))
        (powMGen matM matMinv e) *ᵥ vecX b p) (v, a') =
      if v = Quot.mk _ (b, p, longUnitOfZMod S N (longUnitToZMod S N a' - shortRedN S N e), fun _ => b) ∧
          ¬ prefixQuotDead P S N j v then 1 else 0 := by
    intro b p j e v a'
    let a₀ : UnitP := longUnitOfZMod S N (longUnitToZMod S N a' - shortRedN S N e)
    have ha₀Z : ∀ x, S.isUnit x = false → (longUnitToZMod S N a' - shortRedN S N e) x = 0 := fun x hx => by
      simp [longUnitToZMod, shortRedN, hx]
    have ha₀To : longUnitToZMod S N a₀ = longUnitToZMod S N a' - shortRedN S N e :=
      longUnitToOf S N _ ha₀Z
    change _ = if v = Quot.mk _ (b, p, a₀, fun _ => b) ∧ ¬ prefixQuotDead P S N j v then 1 else 0
    simp only [Matrix.mulVec, dotProduct, rectKron, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (Quot.mk _ (b, p, a₀, emptyW))]
    · rw [Finset.sum_eq_single a₀]
      · rw [hPowMGen e a' a₀, ha₀To]
        have hEqZ : longUnitToZMod S N a' = longUnitToZMod S N a' - shortRedN S N e + shortRedN S N e := by abel
        rw [← hEqZ]
        simp only [↓reduceIte, mul_one, vecX, true_and]
        by_cases hj0 : j.val = 0
        · have hjEq : j = 0 := Fin.ext hj0
          subst hjEq
          have hSeg1 : longSegMat matA (fun _ => b) 0 0 le_rfl = 1 := longSegMat_self _ _ 0
          have hW0 : (fun _ : Fin (0 : Fin (m + 1)).val => b) = emptyW := funext fun idx => Fin.elim0 idx
          rw [hW0]
          change (longSegMat matA (fun _ => b) 0 0 le_rfl v (Quot.mk _ (b, p, a₀, emptyW))) *
            (if ¬ prefixQuotDead P S N 0 (Quot.mk _ (b, p, a₀, emptyW)) then (1 : K) else 0) = _
          rw [hSeg1, Matrix.one_apply]
          by_cases hv : v = Quot.mk (PrefixRel P S N 0) (b, p, a₀, emptyW)
          · subst hv
            by_cases hd : prefixQuotDead P S N 0 (Quot.mk (PrefixRel P S N 0) (b, p, a₀, emptyW))
            · trans (0 : K)
              · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
                    ite_eq_right_iff.mpr (fun h => False.elim (h hd)), mul_zero]
              · exact (ite_eq_right_iff.mpr (fun h => False.elim (h.2 hd))).symm
            · trans (1 : K)
              · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
                    ite_eq_left_iff.mpr (fun h => False.elim (h hd)), mul_one]
              · exact (ite_eq_left_iff.mpr (fun h => False.elim (h ⟨rfl, hd⟩))).symm
          · trans (0 : K)
            · rw [ite_eq_right_iff.mpr (fun h => False.elim (hv h)), zero_mul]
            · exact (ite_eq_right_iff.mpr (fun h => False.elim (hv h.1))).symm
        · have hjPos : (0 : Fin (m + 1)).val < j.val := Nat.pos_of_ne_zero hj0
          have hSeg := longSegMat_prefixQuot_eval K P S N (fun _ => b) 0 j hjPos v (b, p, a₀, emptyW)
          have hExt : extendPrefixTerm 0 j (fin_zero_le _) (b, p, a₀, emptyW) (fun _ => b) =
              (b, p, a₀, fun _ => b) :=
            Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by
              simp only [extendPrefixTerm, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte])))
          change (longSegMat matA (fun _ => b) 0 j (fin_zero_le _) v (Quot.mk _ (b, p, a₀, emptyW))) *
            (if ¬ prefixQuotDead P S N 0 (Quot.mk _ (b, p, a₀, emptyW)) then (1 : K) else 0) = _
          rw [hSeg, hExt]
          by_cases hCond : v = Quot.mk _ (b, p, a₀, fun _ => b) ∧ ¬ prefixQuotDead P S N j v
          · have hNotD0 : ¬ prefixQuotDead P S N 0 (Quot.mk _ (b, p, a₀, emptyW)) := by
              intro hd0
              have hdj := prefixDead_extend P S N 0 j (fin_zero_le _) (fun _ => b) (b, p, a₀, emptyW) hd0
              rw [hExt] at hdj
              exact hCond.2 (hCond.1 ▸ hdj)
            trans (1 : K)
            · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hCond)),
                  ite_eq_left_iff.mpr (fun h => False.elim (h hNotD0)), mul_one]
            · exact (ite_eq_left_iff.mpr (fun h => False.elim (h hCond))).symm
          · trans (0 : K)
            · rw [ite_eq_right_iff.mpr (fun h => False.elim (hCond h)), zero_mul]
            · exact (ite_eq_right_iff.mpr (fun h => False.elim (hCond h))).symm
      · intro a _ hne
        rw [hPowMGen e a' a]
        have hNeZ : longUnitToZMod S N a' ≠ longUnitToZMod S N a + shortRedN S N e := fun h => by
          apply hne
          rw [← longUnitOfTo S N a]
          dsimp [a₀]; congr 1; rw [h]; abel
        simp [hNeZ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hne
      apply Finset.sum_eq_zero; intro a _
      by_cases ha : a = a₀
      · subst ha
        have hNot : ¬ (u = Quot.mk _ (b, p, a₀, emptyW) ∧ ¬ prefixQuotDead P S N 0 u) := fun h => hne h.1
        simp only [vecX, hNot, ↓reduceIte, mul_zero]
      · rw [hPowMGen e a' a]
        have hNeZ : longUnitToZMod S N a' ≠ longUnitToZMod S N a + shortRedN S N e := fun h => by
          apply ha
          rw [← longUnitOfTo S N a]
          dsimp [a₀]; congr 1; rw [h]; abel
        simp [hNeZ]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Helper: evaluate `vecY c q ᵥ* rectKron (longSegMat matA (fun _ => c) j (Fin.last m)) (powMGen matM matMinv e)`.
  have hSnkApply : ∀ (c : Bool) (q : ShortSnkIdx S) (j : Fin (m + 1)) (e : Fin r → ℤ)
      (t : PrefixTerm m S N j) (d' : UnitP),
      (vecY c q ᵥ* rectKron (longSegMat matA (fun _ => c) j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt))
        (powMGen matM matMinv e)) (Quot.mk _ t, d') =
      if Cmod ((t.1, t.2.1, c, q, (extendPrefixTerm j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) t (fun _ => c)).2.2.2),
          longUnitToZMod S N d' + shortRedN S N e - longUnitToZMod S N t.2.2.1) then 1 else 0 := by
    intro c q j e t d'
    let d₀ : UnitP := longUnitOfZMod S N (longUnitToZMod S N d' + shortRedN S N e)
    have hd₀Z : ∀ x, S.isUnit x = false → (longUnitToZMod S N d' + shortRedN S N e) x = 0 := fun x hx => by
      simp [longUnitToZMod, shortRedN, hx]
    have hd₀To : longUnitToZMod S N d₀ = longUnitToZMod S N d' + shortRedN S N e :=
      longUnitToOf S N _ hd₀Z
    let tExt := extendPrefixTerm j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) t (fun _ => c)
    simp only [Matrix.vecMul, dotProduct, rectKron, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (Quot.mk _ tExt)]
    · rw [Finset.sum_eq_single d₀]
      · rw [hPowMGen e d₀ d', hd₀To]
        simp only [↓reduceIte, mul_one]
        by_cases hjm : j.val = m
        · have hjEq : j = Fin.last m := Fin.ext hjm
          subst hjEq
          have hSeg1 : longSegMat matA (fun _ => c) (Fin.last m) (Fin.last m) le_rfl = 1 :=
            longSegMat_self _ _ (Fin.last m)
          have hExtEq : tExt = t := extendPrefixTerm_self (Fin.last m) t (fun _ => c)
          change vecY c q (Quot.mk _ tExt, d₀) *
            longSegMat matA (fun _ => c) (Fin.last m) (Fin.last m) le_rfl (Quot.mk _ tExt) (Quot.mk _ t) = _
          rw [hSeg1, hExtEq, Matrix.one_apply_eq, mul_one]
          simp only [vecY, sinkPred, hd₀To]
          have hW : tExt.2.2.2 = t.2.2.2 := by rw [hExtEq]
          rw [hW]
        · have hjlt : j.val < (Fin.last m).val := by have := j.isLt; simp only [Fin.val_last]; omega
          have hSeg := longSegMat_prefixQuot_eval K P S N (fun _ => c) j (Fin.last m) hjlt (Quot.mk _ tExt) t
          change vecY c q (Quot.mk _ tExt, d₀) *
            longSegMat matA (fun _ => c) j (Fin.last m) (le_of_lt hjlt) (Quot.mk _ tExt) (Quot.mk _ t) = _
          rw [hSeg]
          change vecY c q (Quot.mk _ tExt, d₀) *
            (if Quot.mk _ tExt = Quot.mk _ tExt ∧ ¬ prefixQuotDead P S N (Fin.last m) (Quot.mk _ tExt) then 1 else 0) =
            if Cmod ((t.1, t.2.1, c, q, tExt.2.2.2),
              longUnitToZMod S N d' + shortRedN S N e - longUnitToZMod S N t.2.2.1) then 1 else 0
          have ht1 : tExt.1 = t.1 := rfl
          have ht2 : tExt.2.1 = t.2.1 := rfl
          have ht3 : tExt.2.2.1 = t.2.2.1 := rfl
          simp only [vecY, sinkPred, hd₀To, true_and, ht1, ht2, ht3]
          by_cases hCm : Cmod ((t.1, t.2.1, c, q, tExt.2.2.2),
              longUnitToZMod S N d' + shortRedN S N e - longUnitToZMod S N t.2.2.1)
          · have hNotD : ¬ prefixQuotDead P S N (Fin.last m) (Quot.mk _ tExt) := by
              apply hCmodNotDead c q d₀ tExt
              simpa [ht1, ht2, ht3, hd₀To] using hCm
            simp only [hCm, hNotD, not_false_eq_true, ↓reduceIte, mul_one]
          · simp only [hCm, ↓reduceIte, zero_mul]
      · intro d _ hne
        rw [hPowMGen e d d']
        have hNeZ : longUnitToZMod S N d ≠ longUnitToZMod S N d' + shortRedN S N e := fun h => by
          apply hne; rw [← longUnitOfTo S N d, h]
        simp [hNeZ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hne
      apply Finset.sum_eq_zero; intro d _
      by_cases hjm : j.val = m
      · have hjEq : j = Fin.last m := Fin.ext hjm
        subst hjEq
        have hSeg1 : longSegMat matA (fun _ => c) (Fin.last m) (Fin.last m) le_rfl = 1 :=
          longSegMat_self _ _ (Fin.last m)
        have hExtEq : tExt = t := extendPrefixTerm_self (Fin.last m) t (fun _ => c)
        have hne' : v ≠ Quot.mk _ t := hExtEq ▸ hne
        change vecY c q (v, d) *
          (longSegMat matA (fun _ => c) (Fin.last m) (Fin.last m) le_rfl v (Quot.mk _ t) * _) = 0
        rw [hSeg1, Matrix.one_apply_ne hne', zero_mul, mul_zero]
      · have hjlt : j.val < (Fin.last m).val := by have := j.isLt; simp only [Fin.val_last]; omega
        have hSeg := longSegMat_prefixQuot_eval K P S N (fun _ => c) j (Fin.last m) hjlt v t
        change vecY c q (v, d) *
          (longSegMat matA (fun _ => c) j (Fin.last m) (le_of_lt hjlt) v (Quot.mk _ t) * _) = 0
        rw [hSeg]
        dsimp only [tExt] at hne
        simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Assemble the `OneLongRealization K P S`!
  let R : OneLongRealization K P S :=
    { W := PrefixQuot m P S N
      instFinW := fun _ => inferInstance
      instDecW := fun _ => inferInstance
      V := UnitP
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
        ext v u
        refine Quot.inductionOn u fun t => ?_
        have hlt := P.intervals_lt iv hiv
        rw [longSegMat_prefixQuot_eval K P S N _ iv.1 iv.2 hlt v t,
            longSegMat_prefixQuot_eval K P S N _ iv.1 iv.2 hlt v t]
        have hRel : PrefixRel P S N iv.2
            (extendPrefixTerm iv.1 iv.2 (le_of_lt hlt) t (fun _ => false))
            (extendPrefixTerm iv.1 iv.2 (le_of_lt hlt) t (fun _ => true)) := by
          refine Or.inl ⟨rfl, rfl, rfl, iv, hiv, le_rfl, ⟨false, fun idx h1 h2 => ?_⟩, ?_⟩
          · have hnot : ¬ idx.val < iv.1.val := by omega
            simp [hnot]
          · funext idx
            by_cases h1 : idx.val < iv.1.val
            · simp [h1]
            · have h2 : iv.1.val ≤ idx.val ∧ idx.val < iv.2.val := ⟨by omega, idx.isLt⟩
              simp [h1, h2]
        rw [Quot.sound hRel]
      src_eq := fun pr hpr b p₁ p₂ bdO bdI hm₁ hm₂ => by
        funext ⟨v, a'⟩
        have hL := hSrcApply b p₁ pr.1 0 v a'
        have hR := hSrcApply (!b) p₂ pr.1 (shortUnitDiff S pr.2 b) v a'
        rw [powMGen_zero] at hL
        rw [hL, hR]
        have ha1 : longUnitOfZMod S N (longUnitToZMod S N a' - shortRedN S N 0) = a' := by
          simp [longUnitOfTo]
        rw [ha1]
        let a₂ := longUnitOfZMod S N (longUnitToZMod S N a' - shortRedN S N (shortUnitDiff S pr.2 b))
        have ha₂Z : ∀ x, S.isUnit x = false →
            (longUnitToZMod S N a' - shortRedN S N (shortUnitDiff S pr.2 b)) x = 0 := fun x hx => by
          simp [longUnitToZMod, shortRedN, hx]
        have hRel : PrefixRel P S N pr.1 (b, p₁, a', fun _ => b) (!b, p₂, a₂, fun _ => !b) := by
          refine Or.inr ⟨rfl, pr, hpr, le_rfl, fun _ _ => rfl, ?_, ?_, bdO, bdI, hm₁, hm₂⟩
          · funext idx; simp [idx.isLt]
          · exact longUnitToOf S N _ ha₂Z
        rw [Quot.sound hRel]
      src_zero := fun pr hpr b p bdO bdI hm hno => by
        funext ⟨v, a'⟩
        have hL := hSrcApply b p pr.1 0 v a'
        rw [powMGen_zero] at hL
        rw [hL]
        have ha1 : longUnitOfZMod S N (longUnitToZMod S N a' - shortRedN S N 0) = a' := by
          simp [longUnitOfTo]
        rw [ha1]
        have hMark : PrefixMark P S N pr.1 (b, p, a', fun _ => b) :=
          ⟨pr, hpr, le_rfl, fun _ _ => rfl, bdO, bdI, hm, hno⟩
        have hDead : prefixQuotDead P S N pr.1 (Quot.mk _ (b, p, a', fun _ => b)) :=
          ⟨_, hMark, .refl _⟩
        by_cases hv : v = Quot.mk _ (b, p, a', fun _ => b)
        · subst hv; simp [hDead]
        · simp [hv]
      snk_eq := fun pr hpr c q₁ q₂ bdI bdO hm₁ hm₂ => by
        funext ⟨u, d'⟩
        refine Quot.inductionOn u fun t => ?_
        have hL := hSnkApply c q₁ pr.1 0 t d'
        have hR := hSnkApply (!c) q₂ pr.1 (shortUnitDiff S pr.2 c) t d'
        rw [powMGen_zero] at hL
        rw [hL, hR]
        simp only [map_zero, add_zero]
        have hMove : ProjMove P S
            (t.1, t.2.1, c, q₁, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => c)).2.2.2)
            (t.1, t.2.1, !c, q₂, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => !c)).2.2.2)
            (shortUnitDiff S pr.2 c) := by
          refine Or.inr (Or.inr ⟨rfl, rfl, rfl, pr, hpr, fun k hk => ?_, ?_, rfl, bdI, bdO, hm₁, hm₂⟩)
          · have hnot : ¬ k.val < pr.1.val := not_lt.mpr hk
            simp [extendPrefixTerm, hnot]
          · funext k
            by_cases hk : pr.1.val ≤ k.val
            · have hnot : ¬ k.val < pr.1.val := not_lt.mpr hk
              simp [extendPrefixTerm, flipSuffix, hk, hnot]
            · have hlt : k.val < pr.1.val := not_le.mp hk
              simp [extendPrefixTerm, flipSuffix, hk, hlt]
        have hEqZ : longUnitToZMod S N d' + shortRedN S N (shortUnitDiff S pr.2 c) - longUnitToZMod S N t.2.2.1 =
            (longUnitToZMod S N d' - longUnitToZMod S N t.2.2.1) + shortRedN S N (shortUnitDiff S pr.2 c) := by abel
        simp only [hEqZ, ← hCmodInv _ _ _ _ hMove]
      snk_zero := fun pr hpr c q bdI bdO hm hno => by
        funext ⟨u, d'⟩
        refine Quot.inductionOn u fun t => ?_
        have hL := hSnkApply c q pr.1 0 t d'
        rw [powMGen_zero] at hL
        rw [hL]
        simp only [map_zero, add_zero, Pi.zero_apply]
        have hMark : WordZeroMark P S
            (t.1, t.2.1, c, q, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => c)).2.2.2) := by
          refine Or.inr ⟨pr, hpr, fun k hk => ?_, bdI, bdO, hm, hno⟩
          have hnot : ¬ k.val < pr.1.val := not_lt.mpr hk
          simp [extendPrefixTerm, hnot]
        have hFalse : ¬ Cmod ((t.1, t.2.1, c, q,
            (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => c)).2.2.2),
            longUnitToZMod S N d' - longUnitToZMod S N t.2.2.1) :=
          fun hc => hCmodNoMark _ _ hc hMark
        simp [hFalse] }
  -- Compute `evalWordState R (wordTargetState m S b p q)` = `|UnitP|` if in `Cmod`, else `0`!
  have hTargetEval : ∀ (b : Bool) (p : ShortSrcIdx S) (q : ShortSnkIdx S),
      evalWordState R (wordTargetState m S b p q) =
        if Cmod (wordTargetCtrl m S b p q, shortRedN S N (shortTargetExp S b)) then
          (Fintype.card UnitP : K)
        else 0 := by
    intro b p q
    dsimp only [evalWordState, wordTargetState, wordTargetCtrl, R]
    simp only [dotProduct, Fintype.sum_prod_type]
    have hInner : ∀ d' : UnitP,
        (∑ v : PrefixQuot m P S N (Fin.last m),
          vecY b q (v, d') *
            (rectKron (longSegMat matA (fun _ => b) 0 (Fin.last m) (fin_zero_le _))
              (powMGen matM matMinv (shortTargetExp S b)) *ᵥ vecX b p) (v, d')) =
        if Cmod ((b, p, b, q, fun _ => b), shortRedN S N (shortTargetExp S b)) then 1 else 0 := by
      intro d'
      let a₀ := longUnitOfZMod S N (longUnitToZMod S N d' - shortRedN S N (shortTargetExp S b))
      have ha₀To : longUnitToZMod S N a₀ = longUnitToZMod S N d' - shortRedN S N (shortTargetExp S b) :=
        longUnitToOf S N _ (fun x hx => by simp [longUnitToZMod, shortRedN, hx])
      rw [Finset.sum_eq_single (Quot.mk _ (b, p, a₀, fun _ => b))]
      · have hA := hSrcApply b p (Fin.last m) (shortTargetExp S b) (Quot.mk _ (b, p, a₀, fun _ => b)) d'
        rw [hA]
        change vecY b q (Quot.mk _ (b, p, a₀, fun _ => b), d') *
          (if Quot.mk _ (b, p, a₀, fun _ => b) = Quot.mk _ (b, p, a₀, fun _ => b) ∧
              ¬ prefixQuotDead P S N (Fin.last m) (Quot.mk _ (b, p, a₀, fun _ => b)) then 1 else 0) = _
        simp only [vecY, sinkPred, ha₀To, true_and]
        have hSub : longUnitToZMod S N d' - (longUnitToZMod S N d' - shortRedN S N (shortTargetExp S b)) =
            shortRedN S N (shortTargetExp S b) := by abel
        rw [hSub]
        by_cases hCm : Cmod ((b, p, b, q, fun _ => b), shortRedN S N (shortTargetExp S b))
        · have hND : ¬ prefixQuotDead P S N (Fin.last m) (Quot.mk _ (b, p, a₀, fun _ => b)) := by
            apply hCmodNotDead b q d' (b, p, a₀, fun _ => b)
            simpa [ha₀To, hSub] using hCm
          trans (1 : K)
          · change (if Cmod ((b, p, b, q, fun _ : Fin m => b), shortRedN S N (shortTargetExp S b)) then (1 : K) else 0) * _ = 1
            rw [ite_eq_left_iff.mpr (fun h => False.elim (h hCm)),
                ite_eq_left_iff.mpr (fun h => False.elim (h hND)), mul_one]
          · exact (ite_eq_left_iff.mpr (fun h => False.elim (h hCm))).symm
        · trans (0 : K)
          · change (if Cmod ((b, p, b, q, fun _ : Fin m => b), shortRedN S N (shortTargetExp S b)) then (1 : K) else 0) * _ = 0
            rw [ite_eq_right_iff.mpr (fun h => False.elim (hCm h)), zero_mul]
          · exact (ite_eq_right_iff.mpr (fun h => False.elim (hCm h))).symm
      · intro v _ hne
        have hA := hSrcApply b p (Fin.last m) (shortTargetExp S b) v d'
        rw [hA]
        split_ifs with h
        · exact absurd h.1 hne
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_comm]
    simp_rw [hInner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs with h <;> simp [h]
  have hDiff : R.fullSum false - R.fullSum true =
      (wordSignedCount P S (wordTargetState m S bStar pStar qStar) : K) * (Fintype.card UnitP : K) := by
    unfold OneLongRealization.fullSum wordSignedCount
    rw [Int.cast_sum, Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp_rw [Fintype.sum_prod_type]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_ite, Int.cast_neg, Int.cast_one,
      Int.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
    have hWorld : ∀ b : Bool,
        (∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
          if IsShortTargetTerm S b p q then evalWordState R (wordTargetState m S b p q) else 0) =
        ∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
          if IsLiveWordTerm P S b p q ∧
              Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
                (wordTargetState m S b p q) then (Fintype.card UnitP : K) else 0 := by
      intro b
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      by_cases ht : IsShortTargetTerm S b p q
      · simp only [ht, ↓reduceIte, hTargetEval b p q, hCmodTarget b p q ht]
      · have hNotL : ¬ IsLiveWordTerm P S b p q := fun h => ht h.1
        simp only [ht, hNotL, false_and, ↓reduceIte]
    rw [hWorld false, hWorld true]
    have hNeg : (∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
        if IsLiveWordTerm P S true p q ∧
            Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
              (wordTargetState m S true p q) then -(Fintype.card UnitP : K) else 0) =
      -(∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
        if IsLiveWordTerm P S true p q ∧
            Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
              (wordTargetState m S true p q) then (Fintype.card UnitP : K) else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro p _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> simp
    rw [hNeg, ← sub_eq_add_neg]
  have hCardPos : 0 < Fintype.card UnitP := by
    have : Nonempty UnitP := ⟨fun a => longUnitOfZMod S N 0 a⟩
    exact Fintype.card_pos
  have hSep : R.fullSum false ≠ R.fullSum true := by
    intro hEq
    rw [hEq, sub_self] at hDiff
    have hNe : (wordSignedCount P S (wordTargetState m S bStar pStar qStar) : K) * (Fintype.card UnitP : K) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hCount) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hCardPos))
    exact hNe hDiff.symm
  exact ⟨N, hNZ, Cmod, hCmodInv, hCmodNoMark, hCmodTarget, R, hSep⟩

/-- **HEADLINE THEOREM 1A (`longPrefix_wordTest_iff`):**
Over **ANY** characteristic-zero field `K`, for any one-long-arm separate-hub problem `P` and any
short-pencil shape `S`, there exists a separating singular/rectangular realization
`R : OneLongRealization K P S` **IF AND ONLY IF** there exists a live target term `(b, p, q)`
with nonzero signed count `wordSignedCount P S (wordTargetState m S b p q) ≠ 0`! -/
theorem longPrefix_wordTest_iff {K : Type} [Field K] [CharZero K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) :
    (∃ R : OneLongRealization K P S, R.fullSum false ≠ R.fullSum true) ↔
      ∃ (b : Bool) (p : ShortSrcIdx S) (q : ShortSnkIdx S),
        IsLiveWordTerm P S b p q ∧ wordSignedCount P S (wordTargetState m S b p q) ≠ 0 := by
  constructor
  · rintro ⟨R, hSep⟩
    by_contra hZero
    push Not at hZero
    exact hSep (oneLong_fullSum_eq_of_zeroSignedCount hZero R)
  · rintro ⟨b, p, q, hLive, hCount⟩
    rcases longPrefix_construct_zeroOne_realization (K := K) P S b p q hLive hCount with
      ⟨_, _, _, _, _, _, R, hSep⟩
    exact ⟨R, hSep⟩

/-! ### 1e. Lifting the `{0, 1}` Prefix-Quotient Construction to the Actual Hypergraph `oneLongThetaInc m r` -/

/-- Exact boundary of `longIntervalScope i j` (`i < j`): `{longWire i, longWire j}`. -/
private lemma boundaryLegs_longIntervalScope {m r : ℕ} {i j : Fin (m + 1)} (hij : i.val < j.val) :
    boundaryLegs (oneLongThetaInc m r) (longIntervalScope (r := r) i j) =
      {.longWire i, .longWire j} := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  cases l with
  | shortIn a =>
    constructor
    · rintro ⟨⟨e, he, hle⟩, _⟩
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      simp [oneLongThetaInc] at hle
    · rintro (h | h) <;> cases h
  | shortOut a =>
    constructor
    · rintro ⟨⟨e, he, hle⟩, _⟩
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      simp [oneLongThetaInc] at hle
    · rintro (h | h) <;> cases h
  | longWire k =>
    constructor
    · rintro ⟨⟨e₁, he₁, hle₁⟩, ⟨e₂, he₂, hle₂⟩⟩
      rcases Finset.mem_image.mp he₁ with ⟨k₁, hk₁, rfl⟩
      have hk₁B := (Finset.mem_filter.mp hk₁).2
      simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
        OneLongLeg.longWire.injEq] at hle₁
      rcases hle₁ with h1 | h1
      · by_cases hki : k = i
        · exact Or.inl (congrArg OneLongLeg.longWire hki)
        · exfalso
          have hkgt : i.val < k.val := by
            have hv := congrArg Fin.val h1; simp only [Fin.val_castSucc] at hv
            have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
            omega
          have hklt : k.val < j.val := by
            have hv := congrArg Fin.val h1; simp only [Fin.val_castSucc] at hv; omega
          have hkm : k.val < m := by have := j.isLt; omega
          cases e₂ with
          | src =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
            have hv := congrArg Fin.val hle₂; simp only [Fin.val_zero] at hv; omega
          | snk =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
            have hv := congrArg Fin.val hle₂; simp only [Fin.val_last] at hv; omega
          | short a => simp [oneLongThetaInc] at hle₂
          | long k₂ =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
              OneLongLeg.longWire.injEq] at hle₂
            apply he₂
            refine Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rcases hle₂ with h2 | h2
            · have hv := congrArg Fin.val h2; simp only [Fin.val_castSucc] at hv; omega
            · have hv := congrArg Fin.val h2; simp only [Fin.val_succ] at hv; omega
      · by_cases hkj : k = j
        · exact Or.inr (congrArg OneLongLeg.longWire hkj)
        · exfalso
          have hkle : k.val < j.val := by
            have hv := congrArg Fin.val h1; simp only [Fin.val_succ] at hv
            have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            omega
          have hkgt : i.val < k.val := by
            have hv := congrArg Fin.val h1; simp only [Fin.val_succ] at hv; omega
          have hkm : k.val < m := by have := j.isLt; omega
          cases e₂ with
          | src =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
            have hv := congrArg Fin.val hle₂; simp only [Fin.val_zero] at hv; omega
          | snk =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
            have hv := congrArg Fin.val hle₂; simp only [Fin.val_last] at hv; omega
          | short a => simp [oneLongThetaInc] at hle₂
          | long k₂ =>
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
              OneLongLeg.longWire.injEq] at hle₂
            apply he₂
            refine Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rcases hle₂ with h2 | h2
            · have hv := congrArg Fin.val h2; simp only [Fin.val_castSucc] at hv; omega
            · have hv := congrArg Fin.val h2; simp only [Fin.val_succ] at hv; omega
    · rintro (h | h)
      · cases h
        have him : i.val < m := by have := j.isLt; omega
        refine ⟨⟨.long ⟨i.val, him⟩, Finset.mem_image.mpr
          ⟨⟨i.val, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij⟩, rfl⟩, ?_⟩, ?_⟩
        · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          exact Or.inl (Fin.ext rfl)
        · by_cases hi0 : i.val = 0
          · refine ⟨.src, ?_, ?_⟩
            · intro hm; rcases Finset.mem_image.mp hm with ⟨_, _, hc⟩; cases hc
            · simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext hi0)
          · have hi1 : i.val - 1 < m := by omega
            refine ⟨.long ⟨i.val - 1, hi1⟩, ?_, ?_⟩
            · intro hm; rcases Finset.mem_image.mp hm with ⟨k, hk, hEq⟩
              cases hEq; have := (Finset.mem_filter.mp hk).2; dsimp only at this; omega
            · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
              exact Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))
      · cases h
        have hjPos : 0 < j.val := by omega
        have hjm : j.val - 1 < m := by have := j.isLt; omega
        refine ⟨⟨.long ⟨j.val - 1, hjm⟩, Finset.mem_image.mpr
          ⟨⟨j.val - 1, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, rfl⟩, ?_⟩, ?_⟩
        · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          exact Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))
        · by_cases hjmEq : j.val = m
          · refine ⟨.snk, ?_, ?_⟩
            · intro hm; rcases Finset.mem_image.mp hm with ⟨_, _, hc⟩; cases hc
            · simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext (by simp only [Fin.val_last]; exact hjmEq))
          · have hjlt : j.val < m := by have := j.isLt; omega
            refine ⟨.long ⟨j.val, hjlt⟩, ?_, ?_⟩
            · intro hm; rcases Finset.mem_image.mp hm with ⟨k, hk, hEq⟩
              cases hEq; have := (Finset.mem_filter.mp hk).2; dsimp only at this; omega
            · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext rfl)

/-- Exact boundary of `srcPrefixScope j U`. -/
private lemma boundaryLegs_srcPrefixScope {m r : ℕ} (j : Fin (m + 1)) (U : Finset (Fin r)) :
    boundaryLegs (oneLongThetaInc m r) (srcPrefixScope (r := r) j U) =
      insert (.longWire j) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn) := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
  cases l with
  | shortIn a =>
    constructor
    · rintro ⟨_, ⟨e₂, he₂, hle₂⟩⟩
      refine Or.inr (Or.inr ⟨a, ?_, rfl⟩)
      intro haU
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
          ⟨.short a, ?_, by simp [oneLongThetaInc]⟩⟩
        intro hm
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
        · rcases Finset.mem_union.mp h2 with hL | hS
          · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
          · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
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
          ⟨.snk, ?_, by simp [oneLongThetaInc]⟩⟩
        intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS
          · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
          · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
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
          · rcases Finset.mem_union.mp h2 with hL | hS
            · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
            · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
        | short _ => simp [oneLongThetaInc] at hle₁
        | long k₁ =>
          have hk₁j : k₁.val < j.val := by
            rcases Finset.mem_insert.mp he₁ with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨a, ha, hc⟩
                cases hc; exact (Finset.mem_filter.mp ha).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
            OneLongLeg.longWire.injEq] at hle₁
          rcases hle₁ with h1 | h1
          · have hv := congrArg Fin.val h1; simp only [Fin.val_castSucc] at hv; omega
          · have hv := congrArg Fin.val h1; simp only [Fin.val_succ] at hv; omega
      have hkGe : j.val ≤ k.val := by
        cases e₂ with
        | src => exact absurd (Finset.mem_insert_self _ _) he₂
        | snk =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle₂
          have hv := congrArg Fin.val hle₂; simp only [Fin.val_last] at hv; have := j.isLt; omega
        | short _ => simp [oneLongThetaInc] at hle₂
        | long k₂ =>
          have hk₂ge : j.val ≤ k₂.val := by
            by_contra hlt
            apply he₂
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩))
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
            OneLongLeg.longWire.injEq] at hle₂
          rcases hle₂ with h2 | h2
          · have hv := congrArg Fin.val h2; simp only [Fin.val_castSucc] at hv; omega
          · have hv := congrArg Fin.val h2; simp only [Fin.val_succ] at hv; omega
      omega
    · rintro (h | ⟨_, _, h⟩ | ⟨_, _, h⟩)
      · cases h
        constructor
        · by_cases hj0 : j.val = 0
          · refine ⟨.src, Finset.mem_insert_self _ _, ?_⟩
            simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
            exact Or.inl (Fin.ext hj0)
          · have hjm : j.val - 1 < m := by have := j.isLt; omega
            refine ⟨.long ⟨j.val - 1, hjm⟩, Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨j.val - 1, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)), ?_⟩
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
            exact Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))
        · by_cases hjm : j.val = m
          · refine ⟨.snk, ?_, ?_⟩
            · intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · cases h1
              · rcases Finset.mem_union.mp h2 with hL | hS
                · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
                · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
            · simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext (by simp only [Fin.val_last]; exact hjm))
          · have hjlt : j.val < m := by have := j.isLt; omega
            refine ⟨.long ⟨j.val, hjlt⟩, ?_, ?_⟩
            · intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · cases h1
              · rcases Finset.mem_union.mp h2 with hL | hS
                · rcases Finset.mem_image.mp hL with ⟨a, ha, hc⟩
                  cases hc; have := (Finset.mem_filter.mp ha).2; dsimp only at this; omega
                · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
            · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext rfl)
      · cases h
      · cases h

/-- Exact boundary of `snkSuffixScope j U`. -/
private lemma boundaryLegs_snkSuffixScope {m r : ℕ} (j : Fin (m + 1)) (U : Finset (Fin r)) :
    boundaryLegs (oneLongThetaInc m r) (snkSuffixScope (r := r) j U) =
      insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut) := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
  cases l with
  | shortOut a =>
    constructor
    · rintro ⟨_, ⟨e₂, he₂, hle₂⟩⟩
      refine Or.inr (Or.inr ⟨a, ?_, rfl⟩)
      intro haU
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
          ⟨.short a, ?_, by simp [oneLongThetaInc]⟩⟩
        intro hm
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
        · rcases Finset.mem_union.mp h2 with hL | hS
          · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
          · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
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
          ⟨.src, ?_, by simp [oneLongThetaInc]⟩⟩
        intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with hL | hS
          · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
          · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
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
          have hv := congrArg Fin.val hle₁; simp only [Fin.val_last] at hv; have := j.isLt; omega
        | src =>
          rcases Finset.mem_insert.mp he₁ with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS
            · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
            · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
        | short _ => simp [oneLongThetaInc] at hle₁
        | long k₁ =>
          have hk₁ge : j.val ≤ k₁.val := by
            rcases Finset.mem_insert.mp he₁ with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨a, ha, hc⟩
                cases hc; exact (Finset.mem_filter.mp ha).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
            OneLongLeg.longWire.injEq] at hle₁
          rcases hle₁ with h1 | h1
          · have hv := congrArg Fin.val h1; simp only [Fin.val_castSucc] at hv; omega
          · have hv := congrArg Fin.val h1; simp only [Fin.val_succ] at hv; omega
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
            by_contra hge
            apply he₂
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩))
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
            OneLongLeg.longWire.injEq] at hle₂
          rcases hle₂ with h2 | h2
          · have hv := congrArg Fin.val h2; simp only [Fin.val_castSucc] at hv; omega
          · have hv := congrArg Fin.val h2; simp only [Fin.val_succ] at hv; omega
      omega
    · rintro (h | ⟨_, _, h⟩ | ⟨_, _, h⟩)
      · cases h
        constructor
        · by_cases hjm : j.val = m
          · refine ⟨.snk, Finset.mem_insert_self _ _, ?_⟩
            simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
            exact Or.inl (Fin.ext (by simp only [Fin.val_last]; exact hjm))
          · have hjlt : j.val < m := by have := j.isLt; omega
            refine ⟨.long ⟨j.val, hjlt⟩, Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)), ?_⟩
            simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
            exact Or.inl (Fin.ext rfl)
        · by_cases hj0 : j.val = 0
          · refine ⟨.src, ?_, ?_⟩
            · intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · cases h1
              · rcases Finset.mem_union.mp h2 with hL | hS
                · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
                · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
            · simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext hj0)
          · have hjm : j.val - 1 < m := by have := j.isLt; omega
            refine ⟨.long ⟨j.val - 1, hjm⟩, ?_, ?_⟩
            · intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · cases h1
              · rcases Finset.mem_union.mp h2 with hL | hS
                · rcases Finset.mem_image.mp hL with ⟨a, ha, hc⟩
                  cases hc; have := (Finset.mem_filter.mp ha).2; dsimp only at this; omega
                · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
            · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
              exact Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))
      · cases h
      · cases h

/-- Leg domain family for `buildOneLongTN` (defeq to `prefixTwinDom` when `W = PrefixQuot m P S N`). -/
@[reducible]
private def oneLongDom {m r : ℕ} (W : Fin (m + 1) → Type) (S : ShortPencilShape r) (N : ℕ) :
    OneLongLeg m r → Type
  | .longWire k => W k
  | .shortIn a => S.InIdx a × longUnitDom S N a
  | .shortOut a => S.OutIdx a × longUnitDom S N a

private instance instFintypeOneLongDom {m r : ℕ} (W : Fin (m + 1) → Type) [∀ k, Fintype (W k)]
    (S : ShortPencilShape r) (N : ℕ) [NeZero N] : ∀ l, Fintype (oneLongDom W S N l)
  | .longWire k => inferInstanceAs (Fintype (W k))
  | .shortIn a => inferInstanceAs (Fintype (S.InIdx a × longUnitDom S N a))
  | .shortOut a => inferInstanceAs (Fintype (S.OutIdx a × longUnitDom S N a))

open Classical in
/-- Construct a tensor network on `oneLongThetaInc m r` from arbitrary long-arm matrices `matA`,
source/sink hub tensors `mkX, mkY`, and short-pencil shift maps. -/
private noncomputable def buildOneLongTN {K : Type} [Field K] {m r : ℕ}
    (W : Fin (m + 1) → Type) (S : ShortPencilShape r) (N : ℕ)
    (matA : Bool → ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K)
    (mkX : Bool → ShortSrcIdx S → (W 0 × (∀ a : Fin r, longUnitDom S N a) → K))
    (mkY : Bool → ShortSnkIdx S → (W (Fin.last m) × (∀ a : Fin r, longUnitDom S N a) → K))
    (b : Bool) :
    ∀ e : OneLongSite m r, HNTensorK K (oneLongDom W S N) (oneLongThetaInc m r e)
  | .src => fun x =>
      let w0 : W 0 := x ⟨.longWire 0, by simp [oneLongThetaInc]⟩
      let p : ShortSrcIdx S := fun a => (x ⟨.shortIn a, by simp [oneLongThetaInc]⟩).1
      let u : ∀ a : Fin r, longUnitDom S N a := fun a => (x ⟨.shortIn a, by simp [oneLongThetaInc]⟩).2
      mkX b p (w0, u)
  | .snk => fun x =>
      let wm : W (Fin.last m) := x ⟨.longWire (Fin.last m), by simp [oneLongThetaInc]⟩
      let q : ShortSnkIdx S := fun a => (x ⟨.shortOut a, by simp [oneLongThetaInc]⟩).1
      let v : ∀ a : Fin r, longUnitDom S N a := fun a => (x ⟨.shortOut a, by simp [oneLongThetaInc]⟩).2
      mkY b q (wm, v)
  | .long j => fun x =>
      let wIn : W j.castSucc := x ⟨.longWire j.castSucc, by simp [oneLongThetaInc]⟩
      let wOut : W j.succ := x ⟨.longWire j.succ, by simp [oneLongThetaInc]⟩
      matA b j wOut wIn
  | .short a => fun x =>
      let pIn := x ⟨.shortIn a, by simp [oneLongThetaInc]⟩
      let qOut := x ⟨.shortOut a, by simp [oneLongThetaInc]⟩
      if S.mapArm b a pIn.1 = some qOut.1 ∧ longShiftUnit S N b a pIn.2 = qOut.2 then 1 else 0

/-- Helper: contracting the long-arm chain `longIntervalScope i j` (`i < j`) in `buildOneLongTN`
evaluates to the matrix product entry `longSegMat matA (fun _ => b) i j`! -/
private lemma buildOneLongTN_eval_longInterval {K : Type} [Field K] {m r : ℕ}
    (W : Fin (m + 1) → Type) [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (matA : Bool → ∀ j : Fin m, Matrix (W j.succ) (W j.castSucc) K)
    (mkX : Bool → ShortSrcIdx S → (W 0 × (∀ a : Fin r, longUnitDom S N a) → K))
    (mkY : Bool → ShortSnkIdx S → (W (Fin.last m) × (∀ a : Fin r, longUnitDom S N a) → K))
    (b : Bool) (i j : Fin (m + 1)) (hij : i.val < j.val)
    (x : LegAssign (oneLongDom W S N) {.longWire i, .longWire j}) :
    evalSubTNK (oneLongThetaInc m r) (buildOneLongTN W S N matA mkX mkY b)
        (longIntervalScope (r := r) i j) {.longWire i, .longWire j} x =
      longSegMat matA (fun _ => b) i j (le_of_lt hij)
        (x ⟨.longWire j, by simp⟩) (x ⟨.longWire i, by simp⟩) := by
  classical
  let Dom := oneLongDom W S N
  let T := buildOneLongTN W S N matA mkX mkY b
  -- Induct on `d = j.val - i.val` (`1 ≤ d`).
  suffices hGen : ∀ (d : ℕ) (i j : Fin (m + 1)) (hd : j.val = i.val + d + 1)
      (x : LegAssign Dom {.longWire i, .longWire j}),
      evalSubTNK (oneLongThetaInc m r) T (longIntervalScope (r := r) i j) {.longWire i, .longWire j} x =
        longSegMat matA (fun _ => b) i j (by omega)
          (x ⟨.longWire j, by simp⟩) (x ⟨.longWire i, by simp⟩) by
    exact hGen (j.val - i.val - 1) i j (by omega) x
  intro d; induction d with
  | zero =>
    intro i j hd x
    have him : i.val < m := by have := j.isLt; omega
    let k0 : Fin m := ⟨i.val, him⟩
    have hScope : longIntervalScope (r := r) i j = {.long k0} := by
      ext e; simp only [longIntervalScope, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; congr 1; exact Fin.ext (by dsimp [k0]; omega)
      · rintro rfl; exact ⟨k0, ⟨le_rfl, by dsimp [k0]; omega⟩, rfl⟩
    have hCast : k0.castSucc = i := Fin.ext rfl
    have hSucc : k0.succ = j := Fin.ext (by simp [k0]; omega)
    have hIntEmpty : ((longIntervalScope (r := r) i j).biUnion (oneLongThetaInc m r)) \
        ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) = ∅ := by
      rw [hScope, Finset.singleton_biUnion, oneLongThetaInc, hCast, hSucc, Finset.sdiff_self]
    unfold evalSubTNK
    rw [Finset.sum_eq_single (fun l => absurd (show l.val ∈ ∅ by rw [← hIntEmpty]; exact l.2) (Finset.notMem_empty _))]
    · have hCard1 : ∀ e : ↥(longIntervalScope (r := r) i j), e.val = .long k0 := fun e => by
        have he : e.val ∈ ({.long k0} : Finset (OneLongSite m r)) := by rw [← hScope]; exact e.2
        exact Finset.mem_singleton.mp he
      rw [Finset.prod_eq_single (⟨.long k0, by rw [hScope]; exact Finset.mem_singleton_self _⟩ : ↥(longIntervalScope i j))]
      · have hEval : T (.long k0) (fun l =>
            if h : l.val ∈ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) then x ⟨l.val, h⟩
            else absurd (show l.val ∈ ∅ by
              rw [← hIntEmpty]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.long k0, by rw [hScope]; exact Finset.mem_singleton_self _, l.2⟩, h⟩)
              (Finset.notMem_empty _)) =
            matA b k0 (cast (congrArg W hSucc.symm) (x ⟨.longWire j, by simp⟩))
              (cast (congrArg W hCast.symm) (x ⟨.longWire i, by simp⟩)) := by
          dsimp only [T, buildOneLongTN]
          have hm1 : OneLongLeg.longWire k0.castSucc ∈ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) := by
            rw [hCast]; simp
          have hm2 : OneLongLeg.longWire k0.succ ∈ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) := by
            rw [hSucc]; simp
          simp only [hm1, hm2, ↓reduceDIte]
          cases hSucc; cases hCast; rfl
        rw [hEval]
        have hBase : ∀ (i' j' : Fin (m + 1)) (hi' : k0.castSucc = i') (hj' : k0.succ = j')
            (hle : i'.val ≤ j'.val) (x' : LegAssign Dom {.longWire i', .longWire j'}),
            matA b k0 (cast (congrArg W hj'.symm) (x' ⟨.longWire j', by simp⟩))
              (cast (congrArg W hi'.symm) (x' ⟨.longWire i', by simp⟩)) =
              longSegMat matA (fun _ => b) i' j' hle (x' ⟨.longWire j', by simp⟩) (x' ⟨.longWire i', by simp⟩) := by
          rintro _ _ rfl rfl hle x'
          rw [longSegMat_succ matA (fun _ => b) k0.castSucc k0 le_rfl, longSegMat_self, Matrix.mul_one]
          rfl
        exact hBase i j hCast hSucc _ x
      · intro e _ hne; exact absurd (Subtype.ext (hCard1 e)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hne; exfalso; apply hne; funext l; exact absurd (show l.val ∈ ∅ by rw [← hIntEmpty]; exact l.2) (Finset.notMem_empty _)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ d ih =>
    intro i j hd x
    have hjm : j.val - 1 < m := by have := j.isLt; omega
    let kLast : Fin m := ⟨j.val - 1, hjm⟩
    let jPrev : Fin (m + 1) := kLast.castSucc
    have hjPrevVal : jPrev.val = i.val + d + 1 := by simp [jPrev, kLast]; omega
    have hjSucc : kLast.succ = j := Fin.ext (by simp [kLast]; omega)
    -- Split `longIntervalScope i j` = `insert (.long kLast) (longIntervalScope i jPrev)`.
    have hNotMem : OneLongSite.long kLast ∉ longIntervalScope (r := r) i jPrev := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨k, hk, hEq⟩
      cases hEq; have := (Finset.mem_filter.mp hk).2; simp [jPrev, kLast] at this
    have hScopeSplit : longIntervalScope (r := r) i j =
        insert (.long kLast) (longIntervalScope (r := r) i jPrev) := by
      ext e; simp only [longIntervalScope, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        by_cases hk : k = kLast
        · exact Or.inl (congrArg OneLongSite.long hk)
        · refine Or.inr ⟨k, ⟨h1, ?_⟩, rfl⟩
          have hne : k.val ≠ kLast.val := fun h => hk (Fin.ext h)
          have hkv : kLast.val = j.val - 1 := rfl
          omega
      · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩)
        · exact ⟨kLast, ⟨by dsimp [kLast]; omega, by dsimp [kLast]; omega⟩, rfl⟩
        · exact ⟨k, ⟨h1, by omega⟩, rfl⟩
    -- Identify internal legs: `IntFull = insert (.longWire jPrev) IntPrev`.
    let IntFull := (longIntervalScope (r := r) i j).biUnion (oneLongThetaInc m r) \ {.longWire i, .longWire j}
    let IntPrev := (longIntervalScope (r := r) i jPrev).biUnion (oneLongThetaInc m r) \ {.longWire i, .longWire jPrev}
    have hIntPrevSub : ∀ l, l ∈ IntPrev ↔ ∃ t : Fin (m + 1), i.val < t.val ∧ t.val < jPrev.val ∧ l = .longWire t := by
      intro l
      simp only [IntPrev, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨e, he, hle⟩, hnot⟩
        rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
        have hkB := (Finset.mem_filter.mp hk).2
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
        rcases hle with rfl | rfl
        · refine ⟨k.castSucc, ?_, by simp only [Fin.val_castSucc]; omega, rfl⟩
          by_contra hle'; apply hnot; left; congr 1; exact Fin.ext (by simp only [Fin.val_castSucc] at hle' ⊢; omega)
        · refine ⟨k.succ, by simp only [Fin.val_succ]; omega, ?_, rfl⟩
          by_contra hge'; apply hnot; right; congr 1; exact Fin.ext (by simp only [Fin.val_succ] at hge' ⊢; omega)
      · rintro ⟨t, ht1, ht2, rfl⟩
        have htm : t.val < m := by have := jPrev.isLt; omega
        refine ⟨⟨.long ⟨t.val, htm⟩,
          Finset.mem_image.mpr ⟨⟨t.val, htm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ht2⟩, rfl⟩, ?_⟩, ?_⟩
        · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          exact Or.inl (Fin.ext rfl)
        · rintro (h | h) <;> (cases h; omega)
    have hIntFullSub : ∀ l, l ∈ IntFull ↔ ∃ t : Fin (m + 1), i.val < t.val ∧ t.val < j.val ∧ l = .longWire t := by
      intro l
      simp only [IntFull, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨e, he, hle⟩, hnot⟩
        rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
        have hkB := (Finset.mem_filter.mp hk).2
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
        rcases hle with rfl | rfl
        · refine ⟨k.castSucc, ?_, by simp only [Fin.val_castSucc]; omega, rfl⟩
          by_contra hle'; apply hnot; left; congr 1; exact Fin.ext (by simp only [Fin.val_castSucc] at hle' ⊢; omega)
        · refine ⟨k.succ, by simp only [Fin.val_succ]; omega, ?_, rfl⟩
          by_contra hge'; apply hnot; right; congr 1; exact Fin.ext (by simp only [Fin.val_succ] at hge' ⊢; omega)
      · rintro ⟨t, ht1, ht2, rfl⟩
        have htm : t.val < m := by have := j.isLt; omega
        refine ⟨⟨.long ⟨t.val, htm⟩,
          Finset.mem_image.mpr ⟨⟨t.val, htm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ht2⟩, rfl⟩, ?_⟩, ?_⟩
        · simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          exact Or.inl (Fin.ext rfl)
        · rintro (h | h) <;> (cases h; omega)
    have hjPrevMem : OneLongLeg.longWire jPrev ∈ IntFull :=
      (hIntFullSub _).mpr ⟨jPrev, by omega, by omega, rfl⟩
    have hjPrevNotPrev : OneLongLeg.longWire jPrev ∉ IntPrev := fun hm => by
      rcases (hIntPrevSub _).mp hm with ⟨t, _, ht2, hEq⟩; cases hEq; omega
    have hIntSplit : IntFull = insert (.longWire jPrev) IntPrev := by
      ext l; rw [Finset.mem_insert, hIntFullSub, hIntPrevSub]
      constructor
      · rintro ⟨t, ht1, ht2, rfl⟩
        by_cases htj : t = jPrev
        · exact Or.inl (congrArg OneLongLeg.longWire htj)
        · refine Or.inr ⟨t, ht1, ?_, rfl⟩
          have hne : t.val ≠ jPrev.val := fun h => htj (Fin.ext h)
          omega
      · rintro (rfl | ⟨t, ht1, ht2, rfl⟩)
        · exact ⟨jPrev, by omega, by omega, rfl⟩
        · exact ⟨t, ht1, by omega, rfl⟩
    -- Factor `LegAssign Dom IntFull ≃ W jPrev × LegAssign Dom IntPrev`.
    let eInt : (W jPrev × LegAssign Dom IntPrev) ≃ LegAssign Dom IntFull :=
      { toFun := fun ⟨mid, wPrev⟩ l =>
          if h : l.val = .longWire jPrev then cast (h.symm ▸ (rfl : W jPrev = Dom (.longWire jPrev))) mid
          else wPrev ⟨l.val, by
            have hl : l.val ∈ insert (.longWire jPrev) IntPrev := by rw [← hIntSplit]; exact l.2
            exact (Finset.mem_insert.mp hl).resolve_left h⟩
        invFun := fun wFull =>
          (wFull ⟨.longWire jPrev, hjPrevMem⟩,
           fun l => wFull ⟨l.val, by rw [hIntSplit]; exact Finset.mem_insert_of_mem l.2⟩)
        left_inv := fun ⟨mid, wPrev⟩ => Prod.ext (by simp only [↓reduceDIte, cast_eq])
          (funext fun l => by
            have hne : l.val ≠ .longWire jPrev := fun h => hjPrevNotPrev (h ▸ l.2)
            simp [hne])
        right_inv := fun wFull => funext fun l => by
          by_cases h : l.val = .longWire jPrev
          · simp only [h, ↓reduceDIte]
            rcases l with ⟨lv, hlv⟩; dsimp only at h; subst h; rfl
          · simp only [h, ↓reduceDIte] }
    unfold evalSubTNK
    change (∑ w : LegAssign Dom IntFull, _) = _
    rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type]
    let xPrev (mid : W jPrev) : LegAssign Dom {.longWire i, .longWire jPrev} :=
      fun l' =>
        if h' : l'.val = .longWire i then
          cast (congrArg Dom h'.symm) (x ⟨.longWire i, by simp⟩)
        else
          have hm : l'.val = .longWire jPrev :=
            (Finset.mem_insert.mp l'.2).resolve_left h' |> Finset.mem_singleton.mp
          cast (hm.symm ▸ (rfl : W jPrev = Dom (.longWire jPrev))) mid
    have hSplitTerm : ∀ (mid : W jPrev) (wPrev : LegAssign Dom IntPrev),
        (∏ e : ↥(longIntervalScope (r := r) i j),
          T e.val (fun l =>
            if h : l.val ∈ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) then x ⟨l.val, h⟩
            else eInt (mid, wPrev) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        matA b kLast (cast (congrArg W hjSucc.symm) (x ⟨.longWire j, by simp⟩)) mid *
        (∏ e : ↥(longIntervalScope (r := r) i jPrev),
          T e.val (fun l =>
            if h : l.val ∈ ({.longWire i, .longWire jPrev} : Finset (OneLongLeg m r)) then
              xPrev mid ⟨l.val, h⟩
            else wPrev ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) := by
      intro mid wPrev
      let eProd : ↥(longIntervalScope (r := r) i j) ≃ Option ↥(longIntervalScope (r := r) i jPrev) :=
        { toFun := fun e =>
            if h : e.val = .long kLast then none
            else some ⟨e.val, by
              have he : e.val ∈ insert (.long kLast) (longIntervalScope (r := r) i jPrev) := by
                rw [← hScopeSplit]; exact e.2
              exact (Finset.mem_insert.mp he).resolve_left h⟩
          invFun := fun o => match o with
            | none => ⟨.long kLast, by rw [hScopeSplit]; exact Finset.mem_insert_self _ _⟩
            | some e => ⟨e.val, by rw [hScopeSplit]; exact Finset.mem_insert_of_mem e.2⟩
          left_inv := fun e => by
            by_cases h : e.val = .long kLast
            · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
            · simp only [h, ↓reduceDIte]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some e =>
              have hne : e.val ≠ .long kLast := fun h => hNotMem (h ▸ e.2)
              simp [hne] }
      rw [← Equiv.prod_comp eProd.symm, Fintype.prod_option]
      congr 1
      · -- `e = .long kLast`
        dsimp only [eProd, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk, T, buildOneLongTN]
        have hNot1 : OneLongLeg.longWire kLast.castSucc ∉ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
          rintro (h | h) <;> (have hv := congrArg Fin.val h; change jPrev.val = _ at hv; omega)
        have hIn2 : OneLongLeg.longWire kLast.succ ∈ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) := by
          rw [hjSucc]; simp
        simp only [hNot1, hIn2, ↓reduceDIte, eInt, Equiv.coe_fn_mk]
        have hEq1 : (OneLongLeg.longWire kLast.castSucc : OneLongLeg m r) = .longWire jPrev := rfl
        simp only [hEq1, ↓reduceDIte, cast_eq]
        congr 1
        have hArg : ∀ (j' : Fin (m + 1)) (hEq : j' = j) (hIn : OneLongLeg.longWire j' ∈ ({.longWire i, .longWire j} : Finset (OneLongLeg m r))),
            (x ⟨.longWire j', hIn⟩ : W j') = cast (congrArg W hEq.symm) (x ⟨.longWire j, by simp⟩) := by
          rintro j' rfl hIn; rfl
        exact hArg kLast.succ hjSucc hIn2
      · apply Finset.prod_congr rfl; intro e _
        dsimp only [eProd, Equiv.coe_fn_symm_mk]
        congr 1; funext l
        have hlNeJ : l.val ≠ .longWire j := by
          rcases Finset.mem_image.mp e.2 with ⟨k, hk, hke⟩
          have hkB := (Finset.mem_filter.mp hk).2
          have hl' : l.val ∈ oneLongThetaInc m r (.long k) := by
            rcases e with ⟨ev, hev⟩; dsimp only at hke; subst hke; exact l.2
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl'
          rcases hl' with h1 | h1 <;> (
            rw [h1]; intro hc; cases hc
            simp only [Fin.val_castSucc, Fin.val_succ] at hd; omega)
        by_cases hli : l.val = .longWire i
        · have hm1 : l.val ∈ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) := by rw [hli]; simp
          have hm2 : l.val ∈ ({.longWire i, .longWire jPrev} : Finset (OneLongLeg m r)) := by rw [hli]; simp
          simp only [hm1, hm2, ↓reduceDIte, xPrev]
          rcases l with ⟨lv, hlv⟩; dsimp only at hli; subst hli
          simp only [↓reduceDIte, cast_eq]
        · by_cases hljP : l.val = .longWire jPrev
          · have hm1 : l.val ∉ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) := by
              simp [hli, hlNeJ]
            have hm2 : l.val ∈ ({.longWire i, .longWire jPrev} : Finset (OneLongLeg m r)) := by rw [hljP]; simp
            simp only [hm1, hm2, ↓reduceDIte, eInt, Equiv.coe_fn_mk, xPrev]
            have hji : (OneLongLeg.longWire jPrev : OneLongLeg m r) ≠ .longWire i := by
              intro h; exact hli (hljP.trans h)
            simp only [hljP, hji, ↓reduceDIte]
          · have hm1 : l.val ∉ ({.longWire i, .longWire j} : Finset (OneLongLeg m r)) := by
              simp [hli, hlNeJ]
            have hm2 : l.val ∉ ({.longWire i, .longWire jPrev} : Finset (OneLongLeg m r)) := by
              simp [hli, hljP]
            simp only [hm1, hm2, ↓reduceDIte, eInt, Equiv.coe_fn_mk]
            simp only [hljP, ↓reduceDIte]
    simp_rw [hSplitTerm, ← Finset.mul_sum]
    have hIH : ∀ mid : W jPrev,
        (∑ wPrev : LegAssign Dom IntPrev,
          ∏ e : ↥(longIntervalScope (r := r) i jPrev),
            T e.val (fun l =>
              if h : l.val ∈ ({.longWire i, .longWire jPrev} : Finset (OneLongLeg m r)) then
                xPrev mid ⟨l.val, h⟩
              else wPrev ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        longSegMat matA (fun _ => b) i jPrev (by omega)
          mid (x ⟨.longWire i, by simp⟩) := by
      intro mid
      have hEval := ih i jPrev hjPrevVal (xPrev mid)
      have hNeIJp : (OneLongLeg.longWire jPrev : OneLongLeg m r) ≠ .longWire i := by
        intro hc
        have hv : jPrev.val = i.val := congrArg (fun u => match u with | .longWire t => t.val | _ => 0) hc
        omega
      unfold evalSubTNK at hEval
      simpa only [xPrev, hNeIJp, ↓reduceDIte, cast_eq] using hEval
    simp_rw [hIH]
    have hFinal : ∀ (j' : Fin (m + 1)) (hEq : kLast.succ = j') (hle : i.val ≤ j'.val) (xj : W j'),
        (∑ mid : W jPrev, matA b kLast (cast (hEq ▸ (rfl : Dom (.longWire kLast.succ) = W kLast.succ)) xj) mid *
          longSegMat matA (fun _ => b) i jPrev (by omega) mid (x ⟨.longWire i, by simp⟩)) =
        longSegMat matA (fun _ => b) i j' hle xj (x ⟨.longWire i, by simp⟩) := by
      rintro j' rfl hle xj
      rw [longSegMat_succ matA (fun _ => b) i kLast (by change i.val ≤ jPrev.val; omega), Matrix.mul_apply]
      rfl
    exact hFinal j hjSucc _ (x ⟨.longWire j, by simp⟩)

/-- Unshift helper on `longUnitDom` for `srcPrefixScope` evaluation. -/
private def longUnshiftB {r : ℕ} (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (b : Bool) (a : Fin r) (x : longUnitDom S N a) : longUnitDom S N a :=
  if h : b = true ∧ S.isUnit a = true then
    cast (by simp [longUnitDom, h.2]) (cast (by simp [longUnitDom, h.2]) x - (1 : ZMod N))
  else x

private lemma longShiftUnit_unshiftB {r : ℕ} (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (b : Bool) (a : Fin r) (x : longUnitDom S N a) :
    longShiftUnit S N b a (longUnshiftB S N b a x) = x := by
  by_cases h : b = true ∧ S.isUnit a = true <;> simp [longShiftUnit, longUnshiftB, h]

private lemma longUnshiftB_shiftUnit {r : ℕ} (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (b : Bool) (a : Fin r) (x : longUnitDom S N a) :
    longUnshiftB S N b a (longShiftUnit S N b a x) = x := by
  by_cases h : b = true ∧ S.isUnit a = true <;> simp [longShiftUnit, longUnshiftB, h]

open Classical in
/-- Source hub tensor for the prefix-quotient rational `{0, 1}` witness. -/
private noncomputable def longTwinMkX {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (b : Bool) (p : ShortSrcIdx S) :
    PrefixQuot m P S N 0 × (∀ a : Fin r, longUnitDom S N a) → ℚ :=
  fun ⟨u, a⟩ =>
    if u = Quot.mk (PrefixRel P S N 0) (b, p, a, fun i => Fin.elim0 i) ∧ ¬ prefixQuotDead P S N 0 u
    then 1 else 0

open Classical in
/-- Sink hub tensor for the prefix-quotient rational `{0, 1}` witness. -/
private noncomputable def longTwinMkY {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (Cmod : WordCtrl m S × (Fin r → ZMod N) → Prop)
    (hCmodRespects : ∀ (c : Bool) (q : ShortSnkIdx S) (d : ∀ a : Fin r, longUnitDom S N a)
      (t₁ t₂ : PrefixTerm m S N (Fin.last m)),
      PrefixRel P S N (Fin.last m) t₁ t₂ →
      (Cmod ((t₁.1, t₁.2.1, c, q, t₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) ↔
       Cmod ((t₂.1, t₂.2.1, c, q, t₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1)))
    (c : Bool) (q : ShortSnkIdx S) :
    PrefixQuot m P S N (Fin.last m) × (∀ a : Fin r, longUnitDom S N a) → ℚ :=
  fun ⟨v, d⟩ =>
    if Quot.lift (fun t => Cmod ((t.1, t.2.1, c, q, t.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t.2.2.1))
        (fun _ _ hr => propext (hCmodRespects c q d _ _ hr)) v
    then 1 else 0

open Classical in
/-- The rational `{0, 1}` tensor network `T b` on `oneLongThetaInc m r`. -/
private noncomputable def longTwinTN {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (Cmod : WordCtrl m S × (Fin r → ZMod N) → Prop)
    (hCmodRespects : ∀ (c : Bool) (q : ShortSnkIdx S) (d : ∀ a : Fin r, longUnitDom S N a)
      (t₁ t₂ : PrefixTerm m S N (Fin.last m)),
      PrefixRel P S N (Fin.last m) t₁ t₂ →
      (Cmod ((t₁.1, t₁.2.1, c, q, t₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) ↔
       Cmod ((t₂.1, t₂.2.1, c, q, t₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1)))
    (b : Bool) :
    ∀ e : OneLongSite m r, HNTensorK ℚ (oneLongDom (PrefixQuot m P S N) S N) (oneLongThetaInc m r e) :=
  buildOneLongTN (PrefixQuot m P S N) S N (prefixQuotMat ℚ P S N)
    (longTwinMkX P S N) (longTwinMkY P S N Cmod hCmodRespects) b

open Classical in
/-- Helper 1 for `longPrefix_construct_ratTwin`: evaluate `srcPrefixScope j U` in world `b`. -/
private lemma longPrefix_eval_srcPrefix {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (Cmod : WordCtrl m S × (Fin r → ZMod N) → Prop)
    (hCmodRespects : ∀ (c : Bool) (q : ShortSnkIdx S) (d : ∀ a : Fin r, longUnitDom S N a)
      (t₁ t₂ : PrefixTerm m S N (Fin.last m)),
      PrefixRel P S N (Fin.last m) t₁ t₂ →
      (Cmod ((t₁.1, t₁.2.1, c, q, t₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) ↔
       Cmod ((t₂.1, t₂.2.1, c, q, t₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1)))
    (b : Bool) (j : Fin (m + 1)) (U : Finset (Fin r))
    (x : LegAssign (oneLongDom (PrefixQuot m P S N) S N)
      (insert (.longWire j) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn))) :
    let v : PrefixQuot m P S N j := x ⟨.longWire j, by simp⟩
    let bdO : LegAssign S.OutIdx U := fun a => (x ⟨.shortOut a.val, by simp [a.2]⟩).1
    let bdI : LegAssign S.InIdx (Finset.univ \ U) := fun a => (x ⟨.shortIn a.val, by
      simp [Finset.mem_sdiff.mp a.2]⟩).1
    let uBd : ∀ a : Fin r, longUnitDom S N a := fun a =>
      if h : a ∈ U then (x ⟨.shortOut a, by simp [h]⟩).2
      else (x ⟨.shortIn a, by simp [h]⟩).2
    let aOfB : ∀ a : Fin r, longUnitDom S N a := fun a =>
      if a ∈ U then longUnshiftB S N b a (uBd a) else uBd a
    evalSubTNK (oneLongThetaInc m r) (longTwinTN P S N Cmod hCmodRespects b) (srcPrefixScope j U)
      (insert (.longWire j) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn)) x =
      ∑ p : ShortSrcIdx S,
        if ShortSrcMatches S U b p bdO bdI ∧
            v = Quot.mk _ (b, p, aOfB, fun _ => b) ∧
            ¬ prefixQuotDead P S N j v then 1 else 0 := by
  classical
  intro v bdO bdI uBd aOfB
  let Dom := oneLongDom (PrefixQuot m P S N) S N
  let T := longTwinTN P S N Cmod hCmodRespects
  let matA := prefixQuotMat ℚ P S N
  let mkX := longTwinMkX P S N
  let emptyW : Fin (0 : Fin (m + 1)).val → Bool := fun i => Fin.elim0 i
  let O : Finset (OneLongLeg m r) := insert (.longWire j) (U.image .shortOut ∪ (Finset.univ \ U).image .shortIn)
  let IntS := (srcPrefixScope (r := r) j U).biUnion (oneLongThetaInc m r) \ O
  have hIntMem : ∀ l, l ∈ IntS ↔ (∃ k : Fin (m + 1), k.val < j.val ∧ l = .longWire k) ∨
      (∃ a ∈ U, l = .shortIn a) := by
    intro l
    simp only [IntS, O, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    cases l with
    | shortOut a =>
      constructor
      · rintro ⟨⟨e, he, hle⟩, hnot⟩
        cases e with
        | src => simp [oneLongThetaInc] at hle
        | snk =>
          rcases Finset.mem_insert.mp he with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS
            · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
            · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
        | long _ => simp [oneLongThetaInc] at hle
        | short a' =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
            OneLongLeg.shortOut.injEq, reduceCtorEq, false_or] at hle
          subst hle
          have haU : a ∈ U := by
            rcases Finset.mem_insert.mp he with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
              · rcases Finset.mem_image.mp hS with ⟨c, hc, hEq⟩; cases hEq; exact hc
          exact absurd (Or.inr (Or.inl ⟨a, haU, rfl⟩)) hnot
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    | shortIn a =>
      constructor
      · rintro ⟨_, hnot⟩
        refine Or.inr ⟨a, ?_, rfl⟩
        by_contra haU
        exact hnot (Or.inr (Or.inr ⟨a, haU, rfl⟩))
      · rintro (⟨_, _, h⟩ | ⟨a', ha', h⟩)
        · cases h
        · cases h
          refine ⟨⟨.src, Finset.mem_insert_self _ _, by simp [oneLongThetaInc]⟩, ?_⟩
          rintro (h1 | ⟨_, _, h1⟩ | ⟨c, hc, h1⟩)
          · cases h1
          · cases h1
          · cases h1; exact hc ha'
    | longWire k =>
      constructor
      · rintro ⟨⟨e, he, hle⟩, hnot⟩
        refine Or.inl ⟨k, ?_, rfl⟩
        have hne : k ≠ j := fun h => hnot (Or.inl (congrArg OneLongLeg.longWire h))
        cases e with
        | src =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle
          have hv := congrArg Fin.val hle; simp only [Fin.val_zero] at hv
          have hneV : k.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        | snk =>
          rcases Finset.mem_insert.mp he with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS
            · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
            · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
        | short _ => simp [oneLongThetaInc] at hle
        | long k' =>
          have hk'j : k'.val < j.val := by
            rcases Finset.mem_insert.mp he with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨c, hc, hEq⟩
                cases hEq; exact (Finset.mem_filter.mp hc).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
            OneLongLeg.longWire.injEq] at hle
          have hneV : k.val ≠ j.val := fun h => hne (Fin.ext h)
          rcases hle with h1 | h1 <;> (have hv := congrArg Fin.val h1; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega)
      · rintro (⟨k', hk', hEq⟩ | ⟨_, _, hEq⟩)
        · cases hEq
          refine ⟨?_, ?_⟩
          · by_cases hk0 : k.val = 0
            · refine ⟨.src, Finset.mem_insert_self _ _, ?_⟩
              simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext hk0)
            · have hkm : k.val - 1 < m := by have := k.isLt; omega
              refine ⟨.long ⟨k.val - 1, hkm⟩, Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨k.val - 1, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)), ?_⟩
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
              exact Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))
          · rintro (h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩)
            · cases h1; omega
            · cases h1
            · cases h1
        · cases hEq
  let eIntS : ((∀ k : Fin j.val, PrefixQuot m P S N ⟨k.val, by have := j.isLt; omega⟩) ×
      (∀ a : ↥U, S.InIdx a.val × longUnitDom S N a.val)) ≃ LegAssign Dom IntS :=
    { toFun := fun ⟨wl, ws⟩ l =>
        match hlv : l.val with
        | .longWire k =>
          have hk : k.val < j.val := by
            rcases (hIntMem l.val).mp l.2 with ⟨k', hk', hEq⟩ | ⟨_, _, hEq⟩
            · rw [hlv] at hEq; cases hEq; exact hk'
            · rw [hlv] at hEq; cases hEq
          wl ⟨k.val, hk⟩
        | .shortIn a =>
          have ha : a ∈ U := by
            rcases (hIntMem l.val).mp l.2 with ⟨_, _, hEq⟩ | ⟨a', ha', hEq⟩
            · rw [hlv] at hEq; cases hEq
            · rw [hlv] at hEq; cases hEq; exact ha'
          ws ⟨a, ha⟩
        | .shortOut a =>
          absurd l.2 (by
            rw [hIntMem, hlv]
            rintro (⟨_, _, hc⟩ | ⟨_, _, hc⟩) <;> cases hc)
      invFun := fun w =>
        (fun k => w ⟨.longWire ⟨k.val, by have := j.isLt; omega⟩, (hIntMem _).mpr (Or.inl ⟨_, k.isLt, rfl⟩)⟩,
         fun a => w ⟨.shortIn a.val, (hIntMem _).mpr (Or.inr ⟨a.val, a.2, rfl⟩)⟩)
      left_inv := fun ⟨wl, ws⟩ => Prod.ext (funext fun k => rfl) (funext fun a => rfl)
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        cases lv with
        | longWire k => rfl
        | shortIn a => rfl
        | shortOut a =>
          exfalso; rcases (hIntMem _).mp hlv with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc }
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IntS, _) = _
  rw [← Equiv.sum_comp eIntS, Fintype.sum_prod_type, Finset.sum_comm]
  let eWS : ((∀ a : ↥U, S.InIdx a.val) × (∀ a : ↥U, longUnitDom S N a.val)) ≃
      (∀ a : ↥U, S.InIdx a.val × longUnitDom S N a.val) :=
    { toFun := fun ⟨pU, uU⟩ a => (pU a, uU a)
      invFun := fun ws => (fun a => (ws a).1, fun a => (ws a).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eWS, Fintype.sum_prod_type]
  let uUStar : ∀ a : ↥U, longUnitDom S N a.val := fun a => longUnshiftB S N b a.val (uBd a.val)
  let pEmb (pU : ∀ a : ↥U, S.InIdx a.val) : ShortSrcIdx S :=
    fun a => if h : a ∈ U then pU ⟨a, h⟩ else bdI ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩
  have hpEmbInj : Function.Injective pEmb := fun p₁ p₂ h => funext fun a => by
    have := congrFun h a.val; simp only [pEmb, a.2, ↓reduceDIte] at this; exact this
  let eSites : ↥(srcPrefixScope (r := r) j U) ≃ (Unit ⊕ Fin j.val ⊕ ↥U) :=
    { toFun := fun e =>
        match hev : e.val with
        | .src => Sum.inl ()
        | .long k =>
          have hk : k.val < j.val := by
            have hm := e.2; rw [hev] at hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨c, hc, hEq⟩
                cases hEq; exact (Finset.mem_filter.mp hc).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          Sum.inr (Sum.inl ⟨k.val, hk⟩)
        | .short a =>
          have ha : a ∈ U := by
            have hm := e.2; rw [hev] at hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
              · rcases Finset.mem_image.mp hS with ⟨c, hc, hEq⟩; cases hEq; exact hc
          Sum.inr (Sum.inr ⟨a, ha⟩)
        | .snk =>
          absurd e.2 (by
            rw [hev]; intro hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc)
      invFun := fun s => match s with
        | Sum.inl () => ⟨.src, Finset.mem_insert_self _ _⟩
        | Sum.inr (Sum.inl k) =>
          ⟨.long ⟨k.val, by have := j.isLt; omega⟩,
           Finset.mem_insert_of_mem (Finset.mem_union_left _
             (Finset.mem_image.mpr ⟨⟨k.val, by have := j.isLt; omega⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩))⟩
        | Sum.inr (Sum.inr a) =>
          ⟨.short a.val, Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a.val, a.2, rfl⟩))⟩
      left_inv := fun ⟨ev, hev⟩ => by
        cases ev with
        | src => rfl
        | long k => rfl
        | short a => rfl
        | snk =>
          exfalso; rcases Finset.mem_insert.mp hev with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS
            · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
            · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
      right_inv := fun s => by rcases s with ⟨⟩ | k | a <;> rfl }
  have hInnerTerm : ∀ (pU : ∀ a : ↥U, S.InIdx a.val),
      (∑ uU : (∀ a : ↥U, longUnitDom S N a.val),
        ∑ wl : (∀ k : Fin j.val, PrefixQuot m P S N ⟨k.val, by have := j.isLt; omega⟩),
          ∏ e : ↥(srcPrefixScope (r := r) j U),
            T b e.val (fun l =>
              if h : l.val ∈ O then x ⟨l.val, h⟩
              else eIntS (wl, eWS (pU, uU)) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      if ShortSrcMatches S U b (pEmb pU) bdO bdI ∧
          v = Quot.mk _ (b, pEmb pU, aOfB, fun _ => b) ∧
          ¬ prefixQuotDead P S N j v then 1 else 0 := by
    intro pU
    have hFactor : ∀ (uU : ∀ a : ↥U, longUnitDom S N a.val)
        (wl : ∀ k : Fin j.val, PrefixQuot m P S N ⟨k.val, by have := j.isLt; omega⟩),
        (∏ e : ↥(srcPrefixScope (r := r) j U),
          T b e.val (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eIntS (wl, eWS (pU, uU)) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        mkX b (pEmb pU) (if h0 : 0 < j.val then wl ⟨0, h0⟩
            else cast (by have hEq : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega); rw [hEq]) v,
            fun a => if ha : a ∈ U then uU ⟨a, ha⟩ else uBd a) *
        (∏ k : Fin j.val,
          matA b ⟨k.val, by have := j.isLt; omega⟩
            (if hk1 : k.val + 1 < j.val then wl ⟨k.val + 1, hk1⟩
             else cast (by have hEq : (⟨k.val, by have := j.isLt; omega⟩ : Fin m).succ = j := Fin.ext (by simp only [Fin.val_succ]; have := k.isLt; omega); rw [hEq]) v)
            (wl k)) *
        (∏ a : ↥U, if S.mapArm b a.val (pU a) = some (bdO a) ∧
            longShiftUnit S N b a.val (uU a) = uBd a.val then 1 else 0) := by
      intro uU wl
      rw [← Equiv.prod_comp eSites.symm, Fintype.prod_sum_type, Fintype.prod_sum_type,
          Fintype.prod_unique, ← mul_assoc]
      congr 1
      · congr 1
        · -- `src` factor
          dsimp only [eSites, Equiv.coe_fn_symm_mk, T, longTwinTN, buildOneLongTN]
          congr 1
          · funext a
            by_cases ha : a ∈ U
            · have hNotO : OneLongLeg.shortIn a ∉ O := by
                simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Finset.mem_sdiff, Finset.mem_univ, true_and]
                rintro (h1 | ⟨_, _, h1⟩ | ⟨c, hc, h1⟩)
                · cases h1
                · cases h1
                · cases h1; exact hc ha
              simp [hNotO, eIntS, eWS, pEmb, ha]
            · have hInO : OneLongLeg.shortIn a ∈ O := by simp [O, ha]
              simp [hInO, pEmb, bdI, ha]
          · apply Prod.ext
            · by_cases h0 : 0 < j.val
              · have hNotO : OneLongLeg.longWire 0 ∉ O := by
                  simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                    Finset.mem_sdiff, Finset.mem_univ, true_and]
                  rintro (h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩)
                  · cases h1; simp only [Fin.val_zero] at h0; omega
                  · cases h1
                  · cases h1
                simp only [h0, hNotO, ↓reduceDIte, eIntS, Equiv.coe_fn_mk]
                rfl
              · have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
                have hInO : OneLongLeg.longWire 0 ∈ O := by rw [← hj0]; simp [O]
                simp only [h0, hInO, ↓reduceDIte]
                subst hj0; rfl
            · funext a
              by_cases ha : a ∈ U
              · have hNotO : OneLongLeg.shortIn a ∉ O := by
                  simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                    Finset.mem_sdiff, Finset.mem_univ, true_and]
                  rintro (h1 | ⟨_, _, h1⟩ | ⟨c, hc, h1⟩)
                  · cases h1
                  · cases h1
                  · cases h1; exact hc ha
                simp [hNotO, eIntS, eWS, ha]
              · have hInO : OneLongLeg.shortIn a ∈ O := by simp [O, ha]
                simp [hInO, uBd, ha]
        · -- `long` factors
          apply Finset.prod_congr rfl; intro k _
          dsimp only [eSites, Equiv.coe_fn_symm_mk, T, longTwinTN, buildOneLongTN]
          have hNotIn : OneLongLeg.longWire (⟨k.val, by have := j.isLt; omega⟩ : Fin m).castSucc ∉ O := by
            simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
            rintro (h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩)
            · have hv := congrArg (fun u => match u with | .longWire t => t.val | _ => 0) h1
              simp only [Fin.val_castSucc] at hv; have := k.isLt; omega
            · cases h1
            · cases h1
          simp only [hNotIn, ↓reduceDIte, eIntS, Equiv.coe_fn_mk]
          congr 1
          by_cases hk1 : k.val + 1 < j.val
          · have hNotOut : OneLongLeg.longWire (⟨k.val, by have := j.isLt; omega⟩ : Fin m).succ ∉ O := by
              simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
              rintro (h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩)
              · have hv := congrArg (fun u => match u with | .longWire t => t.val | _ => 0) h1
                simp only [Fin.val_succ] at hv; omega
              · cases h1
              · cases h1
            simp only [hk1, hNotOut, ↓reduceDIte]
            rfl
          · have hjEq : (⟨k.val, by have := j.isLt; omega⟩ : Fin m).succ = j := Fin.ext (by simp only [Fin.val_succ]; have := k.isLt; omega)
            have hInOut : OneLongLeg.longWire (⟨k.val, by have := j.isLt; omega⟩ : Fin m).succ ∈ O := by
              rw [hjEq]; simp [O]
            simp only [hk1, hInOut, ↓reduceDIte]
            have hArg : ∀ (j' : Fin (m + 1)) (hEq : j' = j) (hIn : OneLongLeg.longWire j' ∈ O),
                (x ⟨.longWire j', hIn⟩ : PrefixQuot m P S N j') = cast (congrArg (PrefixQuot m P S N) hEq.symm) v := by
              rintro j' rfl hIn; rfl
            exact hArg _ hjEq hInOut
      · -- `short` factors
        apply Finset.prod_congr rfl; intro a _
        dsimp only [eSites, Equiv.coe_fn_symm_mk, T, longTwinTN, buildOneLongTN]
        have hNotIn : OneLongLeg.shortIn a.val ∉ O := by
          simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          rintro (h1 | ⟨_, _, h1⟩ | ⟨c, hc, h1⟩)
          · cases h1
          · cases h1
          · cases h1; exact hc a.2
        have hInOut : OneLongLeg.shortOut a.val ∈ O := by simp [O, a.2]
        simp [hNotIn, hInOut, eIntS, eWS, bdO, uBd, a.2]
    simp_rw [hFactor]
    rw [Finset.sum_eq_single uUStar]
    · have hUnitEq : (fun a => if ha : a ∈ U then uUStar ⟨a, ha⟩ else uBd a) = aOfB := by
        funext a; by_cases ha : a ∈ U <;> simp [uUStar, aOfB, ha]
      rw [hUnitEq]
      have hShortProd : (∏ a : ↥U, if S.mapArm b a.val (pU a) = some (bdO a) ∧
          longShiftUnit S N b a.val (uUStar a) = uBd a.val then (1 : ℚ) else 0) =
          if ShortSrcMatches S U b (pEmb pU) bdO bdI then 1 else 0 := by
        have hIff : (∀ a : ↥U, S.mapArm b a.val (pU a) = some (bdO a)) ↔
            ShortSrcMatches S U b (pEmb pU) bdO bdI := by
          unfold ShortSrcMatches
          constructor
          · intro h; exact ⟨fun a => by simpa [pEmb, a.2] using h a,
              fun a => by have hn : a.val ∉ U := (Finset.mem_sdiff.mp a.2).2; simp [pEmb, hn]⟩
          · intro h a; simpa [pEmb, a.2] using h.1 a
        by_cases hm : ShortSrcMatches S U b (pEmb pU) bdO bdI
        · simp only [hm, ↓reduceIte]; apply Finset.prod_eq_one; intro a _
          have ha1 := hIff.mpr hm a
          have ha2 : longShiftUnit S N b a.val (uUStar a) = uBd a.val := longShiftUnit_unshiftB S N b a.val (uBd a.val)
          simp [ha1, ha2]
        · simp only [hm, ↓reduceIte]
          have hEx : ∃ a : ↥U, S.mapArm b a.val (pU a) ≠ some (bdO a) := by
            by_contra hall; push Not at hall; exact hm (hIff.mp hall)
          rcases hEx with ⟨a₀, ha₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
      simp_rw [hShortProd]
      by_cases hm : ShortSrcMatches S U b (pEmb pU) bdO bdI
      · simp only [hm, true_and, ↓reduceIte, mul_one]
        let wlStar : ∀ k : Fin j.val, PrefixQuot m P S N ⟨k.val, by have := j.isLt; omega⟩ :=
          fun k => Quot.mk _ (b, pEmb pU, aOfB, fun _ => b)
        rw [Finset.sum_eq_single wlStar]
        · by_cases hj0 : j.val = 0
          · have hjEq : j = 0 := Fin.ext hj0
            subst hjEq
            have hProd1 : (∏ k : Fin (0 : Fin (m + 1)).val,
                matA b ⟨k.val, by have := (0 : Fin (m + 1)).isLt; omega⟩
                  (if hk1 : k.val + 1 < (0 : Fin (m + 1)).val then wlStar ⟨k.val + 1, hk1⟩
                   else cast (by have hEq : (⟨k.val, by have := (0 : Fin (m + 1)).isLt; omega⟩ : Fin m).succ = 0 := Fin.ext (by simp only [Fin.val_succ, Fin.val_zero]; have := k.isLt; omega); rw [hEq]) v)
                  (wlStar k)) = 1 :=
              Finset.prod_eq_one fun k _ => Fin.elim0 k
            rw [hProd1, mul_one]
            have hNotLt0 : ¬ (0 < (0 : Fin (m + 1)).val) := by simp
            simp only [hNotLt0, ↓reduceDIte, cast_eq, mkX, longTwinMkX]
            have hW0 : (fun i : Fin (0 : Fin (m + 1)).val => Fin.elim0 i) = (fun _ => b) :=
              funext fun idx => Fin.elim0 idx
            simp only [hW0]
          · have h0lt : 0 < j.val := Nat.pos_of_ne_zero hj0
            have hMkX0 : mkX b (pEmb pU) (wlStar ⟨0, h0lt⟩, aOfB) =
                if ¬ prefixQuotDead P S N 0 (Quot.mk (PrefixRel P S N 0) (b, pEmb pU, aOfB, fun _ => b)) then 1 else 0 := by
              have hW0 : (fun _ : Fin (0 : Fin (m + 1)).val => b) = emptyW := funext fun idx => Fin.elim0 idx
              change (if Quot.mk (PrefixRel P S N 0) (b, pEmb pU, aOfB, fun _ => b) =
                  Quot.mk (PrefixRel P S N 0) (b, pEmb pU, aOfB, emptyW) ∧
                  ¬ prefixQuotDead P S N 0 (Quot.mk (PrefixRel P S N 0) (b, pEmb pU, aOfB, fun _ => b)) then (1 : ℚ) else 0) = _
              rw [hW0]; simp only [true_and]
            simp only [h0lt, ↓reduceDIte]
            rw [hMkX0]
            by_cases hCond : v = Quot.mk _ (b, pEmb pU, aOfB, fun _ => b) ∧ ¬ prefixQuotDead P S N j v
            · have hNotD : ∀ (k : Fin (m + 1)), k.val ≤ j.val →
                  ¬ prefixQuotDead P S N k (Quot.mk _ (b, pEmb pU, aOfB, fun _ => b)) := by
                intro k hkj hdk
                have hdj := prefixDead_extend P S N k j hkj (fun _ => b) (b, pEmb pU, aOfB, fun _ => b) hdk
                have hExt : extendPrefixTerm k j hkj (b, pEmb pU, aOfB, fun _ => b) (fun _ => b) =
                    (b, pEmb pU, aOfB, fun _ => b) :=
                  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [extendPrefixTerm])))
                rw [hExt] at hdj
                exact hCond.2 (hCond.1 ▸ hdj)
              have hND0 := hNotD 0 (fin_zero_le _)
              have hNDj := hNotD j le_rfl
              simp only [hCond.1, hNDj, hND0, not_false_eq_true, true_and, ↓reduceIte, one_mul]
              apply Finset.prod_eq_one; intro k _
              by_cases hk1 : k.val + 1 < j.val
              · simp only [hk1, ↓reduceDIte, matA, prefixQuotMat, Matrix.of_apply, wlStar]
                let km : Fin m := ⟨k.val, by have := j.isLt; omega⟩
                have hApp : appendPrefixTerm km (b, pEmb pU, aOfB, fun _ => b) b =
                    (b, pEmb pU, aOfB, fun _ => b) :=
                  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [appendPrefixTerm, appendPrefixWord])))
                have hStep : prefixQuotStep P S N km b (Quot.mk (PrefixRel P S N km.castSucc) (b, pEmb pU, aOfB, fun _ => b)) =
                    Quot.mk (PrefixRel P S N km.succ) (b, pEmb pU, aOfB, fun _ => b) := congrArg (Quot.mk _) hApp
                have hND := hNotD km.succ (by simp only [Fin.val_succ, km]; omega)
                apply ite_eq_left_iff.mpr; intro h
                exact False.elim (h ⟨hStep.symm, hND⟩)
              · simp only [hk1, ↓reduceDIte, matA, prefixQuotMat, Matrix.of_apply, wlStar]
                let km : Fin m := ⟨k.val, by have := j.isLt; omega⟩
                have hjEq : km.succ = j := Fin.ext (by simp only [Fin.val_succ, km]; have := k.isLt; omega)
                have hApp : appendPrefixTerm km (b, pEmb pU, aOfB, fun _ => b) b =
                    (b, pEmb pU, aOfB, fun _ => b) :=
                  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [appendPrefixTerm, appendPrefixWord])))
                have hStep : prefixQuotStep P S N km b (Quot.mk (PrefixRel P S N km.castSucc) (b, pEmb pU, aOfB, fun _ => b)) =
                    Quot.mk (PrefixRel P S N km.succ) (b, pEmb pU, aOfB, fun _ => b) := congrArg (Quot.mk _) hApp
                have hTrue : cast (by rw [hjEq]) (Quot.mk (PrefixRel P S N j) (b, pEmb pU, aOfB, fun _ => b)) =
                      Quot.mk (PrefixRel P S N km.succ) (b, pEmb pU, aOfB, fun _ => b) ∧
                    ¬ prefixQuotDead P S N km.succ (cast (by rw [hjEq]) (Quot.mk (PrefixRel P S N j) (b, pEmb pU, aOfB, fun _ => b))) := by
                  have hGen : ∀ (j' : Fin (m + 1)) (hEq : km.succ = j') (v' : PrefixQuot m P S N j'),
                      (v' = Quot.mk (PrefixRel P S N j') (b, pEmb pU, aOfB, fun _ => b) ∧ ¬ prefixQuotDead P S N j' v') →
                      (cast (by rw [hEq]) v' = Quot.mk (PrefixRel P S N km.succ) (b, pEmb pU, aOfB, fun _ => b) ∧
                        ¬ prefixQuotDead P S N km.succ (cast (by rw [hEq]) v')) := by
                    rintro j' rfl v' h; exact h
                  exact hGen j hjEq (Quot.mk (PrefixRel P S N j) (b, pEmb pU, aOfB, fun _ => b)) ⟨rfl, hNDj⟩
                apply ite_eq_left_iff.mpr; intro h
                exact False.elim (h ⟨hTrue.1.trans hStep.symm, hTrue.2⟩)
            · simp only [hCond, ↓reduceIte]
              have hLast : ∃ k : Fin j.val, k.val + 1 = j.val := ⟨⟨j.val - 1, by omega⟩, by dsimp only; omega⟩
              rcases hLast with ⟨kL, hkL⟩
              have hNotLt : ¬ (kL.val + 1 < j.val) := by omega
              let kLm : Fin m := ⟨kL.val, by have := kL.isLt; have := j.isLt; omega⟩
              have hjEq : kLm.succ = j := Fin.ext (by simp only [Fin.val_succ, kLm]; omega)
              have hZeroAtLast : matA b kLm
                  (if hk1 : kL.val + 1 < j.val then wlStar ⟨kL.val + 1, hk1⟩
                   else cast (by rw [hjEq]) v) (wlStar kL) = 0 := by
                simp only [hNotLt, ↓reduceDIte, matA, prefixQuotMat, Matrix.of_apply, wlStar]
                have hApp : appendPrefixTerm kLm (b, pEmb pU, aOfB, fun _ => b) b =
                    (b, pEmb pU, aOfB, fun _ => b) :=
                  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [appendPrefixTerm, appendPrefixWord])))
                have hStep : prefixQuotStep P S N kLm b (Quot.mk (PrefixRel P S N kLm.castSucc) (b, pEmb pU, aOfB, fun _ => b)) =
                    Quot.mk (PrefixRel P S N kLm.succ) (b, pEmb pU, aOfB, fun _ => b) := congrArg (Quot.mk _) hApp
                have hFalse : ¬ (cast (by rw [hjEq]) v = Quot.mk (PrefixRel P S N kLm.succ) (b, pEmb pU, aOfB, fun _ => b) ∧
                    ¬ prefixQuotDead P S N kLm.succ (cast (by rw [hjEq]) v)) := by
                  have hGen : ∀ (j' : Fin (m + 1)) (hEq : kLm.succ = j') (v' : PrefixQuot m P S N j'),
                      ¬ (v' = Quot.mk (PrefixRel P S N j') (b, pEmb pU, aOfB, fun _ => b) ∧ ¬ prefixQuotDead P S N j' v') →
                      ¬ (cast (by rw [hEq]) v' = Quot.mk (PrefixRel P S N kLm.succ) (b, pEmb pU, aOfB, fun _ => b) ∧
                        ¬ prefixQuotDead P S N kLm.succ (cast (by rw [hEq]) v')) := by
                    rintro j' rfl v' h; exact h
                  exact hGen j hjEq v hCond
                apply ite_eq_right_iff.mpr; intro h
                exact False.elim (hFalse ⟨h.1.trans hStep, h.2⟩)
              rw [Finset.prod_eq_zero (Finset.mem_univ kL) hZeroAtLast, mul_zero]
        · intro wl _ hne
          have hEx : ∃ k : Fin j.val, wl k ≠ wlStar k := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          let kMin := Nat.find (show ∃ n : ℕ, ∃ hn : n < j.val, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
            rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩)
          rcases Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < j.val, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
            rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩) with ⟨hkMinLt, hkMinNe⟩
          by_cases hk0 : kMin = 0
          · have h0lt : 0 < j.val := by omega
            have hNe0 : (wl ⟨0, h0lt⟩ : PrefixQuot m P S N 0) ≠ Quot.mk (PrefixRel P S N 0) (b, pEmb pU, aOfB, emptyW) := by
              have hW0 : (fun _ : Fin (0 : Fin (m + 1)).val => b) = emptyW := funext fun idx => Fin.elim0 idx
              have hEq0 : (⟨kMin, hkMinLt⟩ : Fin j.val) = ⟨0, h0lt⟩ := Fin.ext hk0
              rw [hEq0] at hkMinNe
              change (wl ⟨0, h0lt⟩ : PrefixQuot m P S N 0) ≠ Quot.mk (PrefixRel P S N 0) (b, pEmb pU, aOfB, fun _ => b) at hkMinNe
              rwa [hW0] at hkMinNe
            have hMkXZero : mkX b (pEmb pU) (wl ⟨0, h0lt⟩, aOfB) = 0 := by
              change (if (wl ⟨0, h0lt⟩ : PrefixQuot m P S N 0) = Quot.mk (PrefixRel P S N 0) (b, pEmb pU, aOfB, emptyW) ∧ _ then 1 else 0) = 0
              simp only [hNe0, false_and, ↓reduceIte]
            simp only [h0lt, ↓reduceDIte, hMkXZero, zero_mul]
          · have hkPredLt : kMin - 1 < j.val := by omega
            have hPredEq : wl ⟨kMin - 1, hkPredLt⟩ = wlStar ⟨kMin - 1, hkPredLt⟩ := by
              by_contra hneP
              have hLe := Nat.find_min' (show ∃ n : ℕ, ∃ hn : n < j.val, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
                rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩) ⟨hkPredLt, hneP⟩
              omega
            have hFactor0 : matA b ⟨kMin - 1, by have := j.isLt; omega⟩
                (if hk1 : (kMin - 1) + 1 < j.val then wl ⟨(kMin - 1) + 1, hk1⟩
                 else cast (by have hEq : (⟨kMin - 1, by have := j.isLt; omega⟩ : Fin m).succ = j := Fin.ext (by simp only [Fin.val_succ]; omega); rw [hEq]) v)
                (wl ⟨kMin - 1, hkPredLt⟩) = 0 := by
              have hk1 : (kMin - 1) + 1 < j.val := by omega
              let kPm : Fin m := ⟨kMin - 1, by have := j.isLt; omega⟩
              simp only [hk1, ↓reduceDIte, hPredEq, matA, prefixQuotMat, Matrix.of_apply, wlStar]
              have hApp : appendPrefixTerm kPm (b, pEmb pU, aOfB, fun _ => b) b =
                  (b, pEmb pU, aOfB, fun _ => b) :=
                Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [appendPrefixTerm, appendPrefixWord])))
              have hStep : prefixQuotStep P S N kPm b (Quot.mk (PrefixRel P S N kPm.castSucc) (b, pEmb pU, aOfB, fun _ => b)) =
                  Quot.mk (PrefixRel P S N kPm.succ) (b, pEmb pU, aOfB, fun _ => b) := congrArg (Quot.mk _) hApp
              have hNe' : (wl ⟨(kMin - 1) + 1, hk1⟩ : PrefixQuot m P S N kPm.succ) ≠
                  Quot.mk (PrefixRel P S N kPm.succ) (b, pEmb pU, aOfB, fun _ => b) := by
                have hTrans : ∀ (k₁ k₂ : Fin j.val), k₁ = k₂ → wl k₁ ≠ wlStar k₁ → wl k₂ ≠ wlStar k₂ := by
                  rintro _ _ rfl h; exact h
                exact hTrans ⟨kMin, hkMinLt⟩ ⟨(kMin - 1) + 1, hk1⟩ (Fin.ext (by dsimp only; omega)) hkMinNe
              apply ite_eq_right_iff.mpr; intro h
              exact False.elim (hNe' (h.1.trans hStep))
            rw [Finset.prod_eq_zero (Finset.mem_univ (⟨kMin - 1, hkPredLt⟩ : Fin j.val)) hFactor0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hm]
    · intro uU _ hne
      have hEx : ∃ a : ↥U, uU a ≠ uUStar a := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hEx with ⟨a₀, ha₀⟩
      have hNeShift : longShiftUnit S N b a₀.val (uU a₀) ≠ uBd a₀.val := fun h => by
        apply ha₀; rw [← longUnshiftB_shiftUnit S N b a₀.val (uU a₀), h]
      apply Finset.sum_eq_zero; intro wl _
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [hNeShift]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  trans (∑ pU : (∀ a : ↥U, S.InIdx a.val),
      if ShortSrcMatches S U b (pEmb pU) bdO bdI ∧
          v = Quot.mk _ (b, pEmb pU, aOfB, fun _ => b) ∧
          ¬ prefixQuotDead P S N j v then (1 : ℚ) else 0)
  · exact Finset.sum_congr rfl fun pU _ => hInnerTerm pU
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pEmb))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hpEmbInj h)]
  · intro p _ hNot
    have hNotM : ¬ ShortSrcMatches S U b p bdO bdI := fun hm => by
      apply hNot
      refine Finset.mem_image.mpr ⟨fun a => p a.val, Finset.mem_univ _, ?_⟩
      funext a; by_cases ha : a ∈ U
      · simp [pEmb, ha]
      · simp only [pEmb, ha, ↓reduceDIte]
        exact (hm.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).symm
    simp [hNotM]
private lemma appendPrefixTerm_cast_eq_extend {m r : ℕ} {S : ShortPencilShape r} {N : ℕ}
    {j : Fin (m + 1)} (t : PrefixTerm m S N j) (c : Bool)
    (k0 : Fin m) (hJ : k0.castSucc = j) (hlt : j.val ≤ k0.succ.val) :
    appendPrefixTerm k0 (cast (congrArg (PrefixTerm m S N) hJ.symm) t) c =
      extendPrefixTerm j k0.succ hlt t (fun _ => c) := by
  subst hJ; rcases t with ⟨b, p, a, wp⟩
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_)))
  by_cases h1 : idx.val < k0.val <;> simp [appendPrefixTerm, appendPrefixWord, extendPrefixTerm, h1]

private lemma cast_prefixQuot_mk {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (N : ℕ) {j₁ j₂ : Fin (m + 1)} (hEq : j₁ = j₂) (u : PrefixTerm m S N j₁) :
    cast (congrArg (PrefixQuot m P S N) hEq) (Quot.mk (PrefixRel P S N j₁) u) =
      Quot.mk (PrefixRel P S N j₂) (cast (congrArg (PrefixTerm m S N) hEq) u) := by
  subst hEq; rfl

private lemma cast_extendPrefixTerm_quot {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) {j k₁ k₂ : Fin (m + 1)} (hEq : k₁ = k₂)
    (h1 : j.val ≤ k₁.val) (h2 : j.val ≤ k₂.val) (t : PrefixTerm m S N j) (c : Bool) :
    cast (congrArg (PrefixQuot m P S N) hEq)
      (Quot.mk (PrefixRel P S N k₁) (extendPrefixTerm j k₁ h1 t (fun _ => c))) =
      Quot.mk (PrefixRel P S N k₂) (extendPrefixTerm j k₂ h2 t (fun _ => c)) := by
  subst hEq; rfl

private lemma cast_longWire_legAssign {m r : ℕ} {W : Fin (m + 1) → Type} {S : ShortPencilShape r}
    {N : ℕ} {O : Finset (OneLongLeg m r)} (x : LegAssign (oneLongDom W S N) O)
    {j j' : Fin (m + 1)} (hEq : j' = j) (hIn : OneLongLeg.longWire j' ∈ O)
    (hIn0 : OneLongLeg.longWire j ∈ O) {val : W j} (hEqVal : x ⟨.longWire j, hIn0⟩ = val)
    (hC : W j = W j') :
    (x ⟨.longWire j', hIn⟩ : W j') = cast hC val := by
  subst hEq; rw [cast_eq]; exact hEqVal

private lemma cast_fin_dep_eq {m n : ℕ} {W : Fin (m + 1) → Type}
    {f : Fin n → Fin (m + 1)} (wl : ∀ k : Fin n, W (f k))
    {k₁ k₂ : Fin n} (hEq : k₁ = k₂) {t : Fin (m + 1)}
    (h1 : W (f k₁) = W t) (h2 : W (f k₂) = W t) :
    cast h1 (wl k₁) = cast h2 (wl k₂) := by
  subst hEq; rfl

private lemma extendPrefixTerm_eq_cast_last {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) {j : Fin (m + 1)} (hjm : j = Fin.last m)
    (t : PrefixTerm m S N j) (c : Bool)
    (hC : PrefixQuot m P S N j = PrefixQuot m P S N (Fin.last m)) :
    cast hC (Quot.mk (PrefixRel P S N j) t) =
      Quot.mk (PrefixRel P S N (Fin.last m)) (extendPrefixTerm j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) t (fun _ => c)) := by
  subst hjm
  rw [cast_eq, extendPrefixTerm_self]

set_option maxHeartbeats 400000 in
open Classical in
/-- Helper 2 for `longPrefix_construct_ratTwin`: evaluate `snkSuffixScope j U` in world `c`. -/
private lemma longPrefix_eval_snkSuffix {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (Cmod : WordCtrl m S × (Fin r → ZMod N) → Prop)
    (hCmodRespects : ∀ (c : Bool) (q : ShortSnkIdx S) (d : ∀ a : Fin r, longUnitDom S N a)
      (t₁ t₂ : PrefixTerm m S N (Fin.last m)),
      PrefixRel P S N (Fin.last m) t₁ t₂ →
      (Cmod ((t₁.1, t₁.2.1, c, q, t₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) ↔
       Cmod ((t₂.1, t₂.2.1, c, q, t₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1)))
    (hCmodNotDead : ∀ (c : Bool) (q : ShortSnkIdx S) (d : ∀ a : Fin r, longUnitDom S N a)
      (t : PrefixTerm m S N (Fin.last m)),
      Cmod ((t.1, t.2.1, c, q, t.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t.2.2.1) →
      ¬ PrefixDead P S N (Fin.last m) t)
    (c : Bool) (j : Fin (m + 1)) (U : Finset (Fin r))
    (x : LegAssign (oneLongDom (PrefixQuot m P S N) S N)
      (insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut)))
    (t : PrefixTerm m S N j)
    (hxt : x ⟨.longWire j, by simp⟩ = Quot.mk _ t) :
    let bdI : LegAssign S.InIdx U := fun a => (x ⟨.shortIn a.val, by simp [a.2]⟩).1
    let bdO : LegAssign S.OutIdx (Finset.univ \ U) := fun a => (x ⟨.shortOut a.val, by
      simp [Finset.mem_sdiff.mp a.2]⟩).1
    let dBd : ∀ a : Fin r, longUnitDom S N a := fun a =>
      if h : a ∈ U then (x ⟨.shortIn a, by simp [h]⟩).2
      else (x ⟨.shortOut a, by simp [h]⟩).2
    let dOfC : ∀ a : Fin r, longUnitDom S N a := fun a =>
      if a ∈ U then longShiftUnit S N c a (dBd a) else dBd a
    evalSubTNK (oneLongThetaInc m r) (longTwinTN P S N Cmod hCmodRespects c) (snkSuffixScope j U)
      (insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut)) x =
      ∑ q : ShortSnkIdx S,
        if ShortSnkMatches S U c q bdI bdO ∧
            Cmod ((t.1, t.2.1, c, q, (extendPrefixTerm j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) t (fun _ => c)).2.2.2),
              longUnitToZMod S N dOfC - longUnitToZMod S N t.2.2.1) then 1 else 0 := by
  classical
  intro bdI bdO dBd dOfC
  let Dom := oneLongDom (PrefixQuot m P S N) S N
  let T := longTwinTN P S N Cmod hCmodRespects
  let matA := prefixQuotMat ℚ P S N
  let mkY := longTwinMkY P S N Cmod hCmodRespects
  let O : Finset (OneLongLeg m r) := insert (.longWire j) (U.image .shortIn ∪ (Finset.univ \ U).image .shortOut)
  let IntS := (snkSuffixScope (r := r) j U).biUnion (oneLongThetaInc m r) \ O
  have hIntMem : ∀ l, l ∈ IntS ↔ (∃ k : Fin (m + 1), j.val < k.val ∧ l = .longWire k) ∨
      (∃ a ∈ U, l = .shortOut a) := by
    intro l
    simp only [IntS, O, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    cases l with
    | shortIn a =>
      constructor
      · rintro ⟨⟨e, he, hle⟩, hnot⟩
        cases e with
        | snk => simp [oneLongThetaInc] at hle
        | src =>
          rcases Finset.mem_insert.mp he with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS
            · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
            · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
        | long _ => simp [oneLongThetaInc] at hle
        | short a' =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
            OneLongLeg.shortIn.injEq, reduceCtorEq, or_false] at hle
          subst hle
          have haU : a ∈ U := by
            rcases Finset.mem_insert.mp he with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
              · rcases Finset.mem_image.mp hS with ⟨b, hb, hEq⟩; cases hEq; exact hb
          exact absurd (Or.inr (Or.inl ⟨a, haU, rfl⟩)) hnot
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    | shortOut a =>
      constructor
      · rintro ⟨_, hnot⟩
        refine Or.inr ⟨a, ?_, rfl⟩
        by_contra haU; exact hnot (Or.inr (Or.inr ⟨a, haU, rfl⟩))
      · rintro (⟨_, _, h⟩ | ⟨a', ha', h⟩)
        · cases h
        · cases h
          refine ⟨⟨.snk, Finset.mem_insert_self _ _, by simp [oneLongThetaInc]⟩, ?_⟩
          rintro (h1 | ⟨_, _, h1⟩ | ⟨b, hb, h1⟩)
          · cases h1
          · cases h1
          · cases h1; exact hb ha'
    | longWire k =>
      constructor
      · rintro ⟨⟨e, he, hle⟩, hnot⟩
        refine Or.inl ⟨k, ?_, rfl⟩
        have hne : k ≠ j := fun h => hnot (Or.inl (congrArg OneLongLeg.longWire h))
        cases e with
        | snk =>
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, reduceCtorEq, exists_false, or_false, OneLongLeg.longWire.injEq] at hle
          have hv := congrArg Fin.val hle; simp only [Fin.val_last] at hv
          have hneV : k.val ≠ j.val := fun h => hne (Fin.ext h)
          have := j.isLt; omega
        | src =>
          rcases Finset.mem_insert.mp he with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS
            · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
            · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
        | short _ => simp [oneLongThetaInc] at hle
        | long k' =>
          have hk'j : j.val ≤ k'.val := by
            rcases Finset.mem_insert.mp he with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨b, hb, hEq⟩
                cases hEq; exact (Finset.mem_filter.mp hb).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton,
            OneLongLeg.longWire.injEq] at hle
          have hneV : k.val ≠ j.val := fun h => hne (Fin.ext h)
          rcases hle with h1 | h1 <;> (have hv := congrArg Fin.val h1; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega)
      · rintro (⟨k', hk', hEq⟩ | ⟨_, _, hEq⟩)
        · cases hEq
          refine ⟨?_, ?_⟩
          · by_cases hkm : k.val = m
            · refine ⟨.snk, Finset.mem_insert_self _ _, ?_⟩
              simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext (by simp only [Fin.val_last]; exact hkm))
            · have hklt : k.val < m := by have := k.isLt; omega
              refine ⟨.long ⟨k.val, hklt⟩, Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨k.val, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)), ?_⟩
              simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
              exact Or.inl (Fin.ext rfl)
          · rintro (h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩)
            · cases h1; omega
            · cases h1
            · cases h1
        · cases hEq
  let sLen := m - j.val
  let eIntS : ((∀ k : Fin sLen, PrefixQuot m P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩) ×
      (∀ a : ↥U, S.OutIdx a.val × longUnitDom S N a.val)) ≃ LegAssign Dom IntS :=
    { toFun := fun ⟨wl, ws⟩ l =>
        match hlv : l.val with
        | .longWire k =>
          have hk : j.val < k.val := by
            rcases (hIntMem l.val).mp l.2 with ⟨k', hk', hEq⟩ | ⟨_, _, hEq⟩
            · rw [hlv] at hEq; cases hEq; exact hk'
            · rw [hlv] at hEq; cases hEq
          cast (by congr 1; exact Fin.ext (by dsimp only; omega)) (wl ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩)
        | .shortOut a =>
          have ha : a ∈ U := by
            rcases (hIntMem l.val).mp l.2 with ⟨_, _, hEq⟩ | ⟨a', ha', hEq⟩
            · rw [hlv] at hEq; cases hEq
            · rw [hlv] at hEq; cases hEq; exact ha'
          ws ⟨a, ha⟩
        | .shortIn a =>
          absurd l.2 (by rw [hIntMem, hlv]; rintro (⟨_, _, hc⟩ | ⟨_, _, hc⟩) <;> cases hc)
      invFun := fun w =>
        (fun k => w ⟨.longWire ⟨j.val + k.val + 1, by have := k.isLt; omega⟩,
          (hIntMem _).mpr (Or.inl ⟨_, by dsimp only; omega, rfl⟩)⟩,
         fun a => w ⟨.shortOut a.val, (hIntMem _).mpr (Or.inr ⟨a.val, a.2, rfl⟩)⟩)
      left_inv := fun ⟨wl, ws⟩ => Prod.ext (funext fun k => by
        have hk : j.val + k.val + 1 - (j.val + 1) = k.val := by omega
        have hF : (⟨j.val + k.val + 1 - (j.val + 1), by have := k.isLt; omega⟩ : Fin sLen) = k := Fin.ext hk
        dsimp only
        have hGen : ∀ (k' : Fin sLen) (hEq : k' = k)
            (hC : PrefixQuot m P S N ⟨j.val + k'.val + 1, by have := k'.isLt; omega⟩ =
              PrefixQuot m P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩),
            cast hC (wl k') = wl k := by
          rintro k' rfl _; rfl
        exact hGen _ hF _) (funext fun a => rfl)
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        cases lv with
        | longWire k =>
          have hk : j.val < k.val := by
            rcases (hIntMem _).mp hlv with ⟨k', hk', hEq⟩ | ⟨_, _, hEq⟩
            · cases hEq; exact hk'
            · cases hEq
          have hK : (⟨j.val + (k.val - (j.val + 1)) + 1, by have := k.isLt; omega⟩ : Fin (m + 1)) = k :=
            Fin.ext (by dsimp only; omega)
          dsimp only
          have hGen : ∀ (k' : Fin (m + 1)) (hEq : k' = k) (hk' : OneLongLeg.longWire k' ∈ IntS)
              (hC : PrefixQuot m P S N k' = PrefixQuot m P S N k),
              cast hC (w ⟨.longWire k', hk'⟩) = w ⟨.longWire k, hlv⟩ := by
            rintro k' rfl _ _; rfl
          exact hGen _ hK _ _
        | shortOut a => rfl
        | shortIn a =>
          exfalso; rcases (hIntMem _).mp hlv with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc }
  let eWS : ((∀ a : ↥U, S.OutIdx a.val) × (∀ a : ↥U, longUnitDom S N a.val)) ≃
      (∀ a : ↥U, S.OutIdx a.val × longUnitDom S N a.val) :=
    { toFun := fun ⟨qU, vU⟩ a => (qU a, vU a)
      invFun := fun ws => (fun a => (ws a).1, fun a => (ws a).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  let eSites : ↥(snkSuffixScope (r := r) j U) ≃ (Unit ⊕ Fin sLen ⊕ ↥U) :=
    { toFun := fun e =>
        match hev : e.val with
        | .snk => Sum.inl ()
        | .long k =>
          have hk : j.val ≤ k.val := by
            have hm := e.2; rw [hev] at hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨b, hb, hEq⟩
                cases hEq; exact (Finset.mem_filter.mp hb).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          Sum.inr (Sum.inl ⟨k.val - j.val, by have := k.isLt; omega⟩)
        | .short a =>
          have ha : a ∈ U := by
            have hm := e.2; rw [hev] at hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
              · rcases Finset.mem_image.mp hS with ⟨b, hb, hEq⟩; cases hEq; exact hb
          Sum.inr (Sum.inr ⟨a, ha⟩)
        | .src =>
          absurd e.2 (by
            rw [hev]; intro hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc)
      invFun := fun s => match s with
        | Sum.inl () => ⟨.snk, Finset.mem_insert_self _ _⟩
        | Sum.inr (Sum.inl k) =>
          ⟨.long ⟨j.val + k.val, by have := k.isLt; omega⟩,
           Finset.mem_insert_of_mem (Finset.mem_union_left _
             (Finset.mem_image.mpr ⟨⟨j.val + k.val, by have := k.isLt; omega⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩, rfl⟩))⟩
        | Sum.inr (Sum.inr a) =>
          ⟨.short a.val, Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a.val, a.2, rfl⟩))⟩
      left_inv := fun ⟨ev, hev⟩ => by
        cases ev with
        | snk => rfl
        | long k =>
          have hk : j.val ≤ k.val := by
            rcases Finset.mem_insert.mp hev with h1 | h2
            · cases h1
            · rcases Finset.mem_union.mp h2 with hL | hS
              · rcases Finset.mem_image.mp hL with ⟨b, hb, hEq⟩
                cases hEq; exact (Finset.mem_filter.mp hb).2
              · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
          exact Subtype.ext (congrArg OneLongSite.long (Fin.ext (by dsimp only; omega)))
        | short a => rfl
        | src =>
          exfalso; rcases Finset.mem_insert.mp hev with h1 | h2
          · cases h1
          · rcases Finset.mem_union.mp h2 with hL | hS
            · rcases Finset.mem_image.mp hL with ⟨_, _, hc⟩; cases hc
            · rcases Finset.mem_image.mp hS with ⟨_, _, hc⟩; cases hc
      right_inv := fun s => by
        rcases s with ⟨⟩ | k | a
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
        · rfl }
  have : ∀ k : Fin sLen, Fintype (PrefixQuot m P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩) :=
    fun k => instFintypePrefixQuot P S N _
  have : Fintype (∀ k : Fin sLen, PrefixQuot m P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩) :=
    Pi.instFintype
  have : Fintype (∀ a : ↥U, S.OutIdx a.val × longUnitDom S N a.val) :=
    @Pi.instFintype _ _ _ _ fun a => @instFintypeProd _ _ (S.instFinOut a.val) (instFintypeLongUnitDom S N a.val)
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IntS, _) = _
  rw [← Equiv.sum_comp eIntS, Fintype.sum_prod_type, Finset.sum_comm,
      ← Equiv.sum_comp eWS, Fintype.sum_prod_type]
  let vUStar : ∀ a : ↥U, longUnitDom S N a.val := fun a => longShiftUnit S N c a.val (dBd a.val)
  let qEmb (qU : ∀ a : ↥U, S.OutIdx a.val) : ShortSnkIdx S :=
    fun a => if h : a ∈ U then qU ⟨a, h⟩ else bdO ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩
  have hqEmbInj : Function.Injective qEmb := fun q₁ q₂ h => funext fun a => by
    have := congrFun h a.val; simp only [qEmb, a.2, ↓reduceDIte] at this; exact this
  let tExt := extendPrefixTerm j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) t (fun _ => c)
  have hInnerTerm : ∀ (qU : ∀ a : ↥U, S.OutIdx a.val),
      (∑ vU : (∀ a : ↥U, longUnitDom S N a.val),
        ∑ wl : (∀ k : Fin sLen, PrefixQuot m P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩),
          ∏ e : ↥(snkSuffixScope (r := r) j U),
            T c e.val (fun l =>
              if h : l.val ∈ O then x ⟨l.val, h⟩
              else eIntS (wl, eWS (qU, vU)) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      if ShortSnkMatches S U c (qEmb qU) bdI bdO ∧
          Cmod ((t.1, t.2.1, c, qEmb qU, tExt.2.2.2),
            longUnitToZMod S N dOfC - longUnitToZMod S N t.2.2.1) then 1 else 0 := by
    intro qU
    have hFactor : ∀ (vU : ∀ a : ↥U, longUnitDom S N a.val)
        (wl : ∀ k : Fin sLen, PrefixQuot m P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩),
        (∏ e : ↥(snkSuffixScope (r := r) j U),
          T c e.val (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eIntS (wl, eWS (qU, vU)) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        mkY c (qEmb qU)
          (if hs : 0 < sLen then
             cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_last]; dsimp only [sLen]; omega))) (wl ⟨sLen - 1, by omega⟩)
           else cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_last]; dsimp only [sLen] at hs; have := j.isLt; omega))) (Quot.mk _ t),
           fun a => if ha : a ∈ U then vU ⟨a, ha⟩ else dBd a) *
        (∏ k : Fin sLen,
          matA c ⟨j.val + k.val, by have := k.isLt; omega⟩
            (wl k)
            (if hk0 : k.val = 0 then
               cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_castSucc]; dsimp only; omega))) (Quot.mk _ t)
             else cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_castSucc]; dsimp only; omega))) (wl ⟨k.val - 1, by omega⟩))) *
        (∏ a : ↥U, if S.mapArm c a.val (bdI a) = some (qU a) ∧
            longShiftUnit S N c a.val (dBd a.val) = vU a then 1 else 0) := by
      intro vU wl
      rw [← Equiv.prod_comp eSites.symm, Fintype.prod_sum_type, Fintype.prod_sum_type,
          Fintype.prod_unique, ← mul_assoc]
      congr 1
      · congr 1
        · -- `snk` factor
          dsimp only [eSites, Equiv.coe_fn_symm_mk, T, longTwinTN, buildOneLongTN]
          congr 1
          · funext a
            by_cases ha : a ∈ U
            · have hNotO : OneLongLeg.shortOut a ∉ O := by
                simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Finset.mem_sdiff, Finset.mem_univ, true_and]
                rintro (h1 | ⟨_, _, h1⟩ | ⟨b, hb, h1⟩)
                · cases h1
                · cases h1
                · cases h1; exact hb ha
              simp [hNotO, eIntS, eWS, qEmb, ha]
            · have hInO : OneLongLeg.shortOut a ∈ O := by simp [O, ha]
              simp [hInO, qEmb, bdO, ha]
          · apply Prod.ext
            · by_cases hs : 0 < sLen
              · have hNotO : OneLongLeg.longWire (Fin.last m) ∉ O := by
                  simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
                  rintro (h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩)
                  · cases h1; dsimp only [sLen] at hs; rw [Fin.val_last] at hs; omega
                  · cases h1
                  · cases h1
                simp only [hs, hNotO, ↓reduceDIte, eIntS, Equiv.coe_fn_mk]
                have hF : (⟨(Fin.last m).val - (j.val + 1), by simp only [Fin.val_last]; dsimp only [sLen]; omega⟩ : Fin sLen) =
                    ⟨sLen - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_last]; dsimp only [sLen]; omega)
                exact cast_fin_dep_eq (W := PrefixQuot m P S N)
                  (f := fun k' : Fin sLen => ⟨j.val + k'.val + 1, by have := k'.isLt; omega⟩) wl hF _ _
              · have hjm : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; dsimp only [sLen] at hs; have := j.isLt; omega)
                have hInO : OneLongLeg.longWire (Fin.last m) ∈ O := by rw [← hjm]; simp [O]
                simp only [hs, hInO, ↓reduceDIte]
                subst hjm; exact hxt
            · funext a
              by_cases ha : a ∈ U
              · have hNotO : OneLongLeg.shortOut a ∉ O := by
                  simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                    Finset.mem_sdiff, Finset.mem_univ, true_and]
                  rintro (h1 | ⟨_, _, h1⟩ | ⟨b, hb, h1⟩)
                  · cases h1
                  · cases h1
                  · cases h1; exact hb ha
                simp [hNotO, eIntS, eWS, ha]
              · have hInO : OneLongLeg.shortOut a ∈ O := by simp [O, ha]
                simp [hInO, dBd, ha]
        · -- `long` factors
          apply Finset.prod_congr rfl; intro k _
          dsimp only [eSites, Equiv.coe_fn_symm_mk, T, longTwinTN, buildOneLongTN]
          have hNotOut : OneLongLeg.longWire (⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m).succ ∉ O := by
            simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
            rintro (h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩)
            · have hv := congrArg (fun u => match u with | .longWire t => t.val | _ => 0) h1
              simp only [Fin.val_succ] at hv; omega
            · cases h1
            · cases h1
          simp only [hNotOut, ↓reduceDIte, eIntS, Equiv.coe_fn_mk]
          have hOutEq : cast (congrArg (PrefixQuot m P S N) (Fin.ext (by simp only [Fin.val_succ]; omega)))
              (wl ⟨(⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m).succ.val - (j.val + 1), by have := k.isLt; simp only [Fin.val_succ]; omega⟩) =
              wl k := by
            have hF : (⟨(⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m).succ.val - (j.val + 1), by have := k.isLt; simp only [Fin.val_succ]; omega⟩ : Fin sLen) = k :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            have hGen : ∀ (k' : Fin sLen) (hEq : k' = k)
                (hC : PrefixQuot m P S N ⟨j.val + k'.val + 1, by have := k'.isLt; omega⟩ =
                  PrefixQuot m P S N (⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m).succ),
                cast hC (wl k') = wl k := by rintro k' rfl _; rfl
            exact hGen _ hF _
          rw [hOutEq]
          congr 1
          by_cases hk0 : k.val = 0
          · have hEqJ : (⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m).castSucc = j := Fin.ext (by simp only [Fin.val_castSucc]; omega)
            have hInO : OneLongLeg.longWire (⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m).castSucc ∈ O := by
              rw [hEqJ]; simp [O]
            simp only [hInO, ↓reduceDIte]
            simp only [hk0, ↓reduceDIte]
            exact cast_longWire_legAssign x hEqJ hInO _ hxt _
          · have hNotIn : OneLongLeg.longWire (⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m).castSucc ∉ O := by
              simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
              rintro (h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩)
              · have hv := congrArg (fun u => match u with | .longWire t => t.val | _ => 0) h1
                simp only [Fin.val_castSucc] at hv; omega
              · cases h1
              · cases h1
            simp only [hk0, hNotIn, ↓reduceDIte]
            have hF : (⟨(⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m).castSucc.val - (j.val + 1), by have := k.isLt; simp only [Fin.val_castSucc]; omega⟩ : Fin sLen) =
                ⟨k.val - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_castSucc]; omega)
            exact cast_fin_dep_eq (W := PrefixQuot m P S N)
              (f := fun k' : Fin sLen => ⟨j.val + k'.val + 1, by have := k'.isLt; omega⟩) wl hF _ _
      · -- `short` factors
        apply Finset.prod_congr rfl; intro a _
        dsimp only [eSites, Equiv.coe_fn_symm_mk, T, longTwinTN, buildOneLongTN]
        have hInO : OneLongLeg.shortIn a.val ∈ O := by simp [O, a.2]
        have hNotOut : OneLongLeg.shortOut a.val ∉ O := by
          simp only [O, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          rintro (h1 | ⟨_, _, h1⟩ | ⟨b, hb, h1⟩)
          · cases h1
          · cases h1
          · cases h1; exact hb a.2
        simp [hInO, hNotOut, eIntS, eWS, bdI, dBd, a.2]
    simp_rw [hFactor]
    rw [Finset.sum_eq_single vUStar]
    · have hUnitEq : (fun a => if ha : a ∈ U then vUStar ⟨a, ha⟩ else dBd a) = dOfC := by
        funext a; by_cases ha : a ∈ U <;> simp [vUStar, dOfC, ha]
      rw [hUnitEq]
      have hShortProd : (∏ a : ↥U, if S.mapArm c a.val (bdI a) = some (qU a) ∧
          longShiftUnit S N c a.val (dBd a.val) = vUStar a then (1 : ℚ) else 0) =
          if ShortSnkMatches S U c (qEmb qU) bdI bdO then 1 else 0 := by
        have hIff : (∀ a : ↥U, S.mapArm c a.val (bdI a) = some (qU a)) ↔
            ShortSnkMatches S U c (qEmb qU) bdI bdO := by
          unfold ShortSnkMatches
          constructor
          · intro h; exact ⟨fun a => by simpa [qEmb, a.2] using h a,
              fun a => by have hn : a.val ∉ U := (Finset.mem_sdiff.mp a.2).2; simp [qEmb, hn]⟩
          · intro h a; simpa [qEmb, a.2] using h.1 a
        by_cases hm : ShortSnkMatches S U c (qEmb qU) bdI bdO
        · simp only [hm, ↓reduceIte]; apply Finset.prod_eq_one; intro a _
          simp [hIff.mpr hm a, vUStar]
        · simp only [hm, ↓reduceIte]
          have hEx : ∃ a : ↥U, S.mapArm c a.val (bdI a) ≠ some (qU a) := by
            by_contra hall; push Not at hall; exact hm (hIff.mp hall)
          rcases hEx with ⟨a₀, ha₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
      simp_rw [hShortProd]
      by_cases hm : ShortSnkMatches S U c (qEmb qU) bdI bdO
      · simp only [hm, true_and, ↓reduceIte, mul_one]
        let wlStar : ∀ k : Fin sLen, PrefixQuot m P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩ :=
          fun k => Quot.mk _ (extendPrefixTerm j ⟨j.val + k.val + 1, by have := k.isLt; omega⟩ (by dsimp only; omega) t (fun _ => c))
        rw [Finset.sum_eq_single wlStar]
        · by_cases hs : 0 < sLen
          · simp only [hs, ↓reduceDIte]
            have hEndCast : cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_last]; dsimp only [sLen]; omega))) (wlStar ⟨sLen - 1, by omega⟩) =
                Quot.mk _ tExt :=
              cast_extendPrefixTerm_quot P S N (Fin.ext (by rw [Fin.val_last]; dsimp only [sLen]; omega)) _ _ t c
            rw [hEndCast]
            have ht1 : tExt.1 = t.1 := rfl
            have ht2 : tExt.2.1 = t.2.1 := rfl
            have ht3 : tExt.2.2.1 = t.2.2.1 := rfl
            simp only [mkY, longTwinMkY, ht1, ht2, ht3]
            by_cases hCm : Cmod ((t.1, t.2.1, c, qEmb qU, tExt.2.2.2),
                longUnitToZMod S N dOfC - longUnitToZMod S N t.2.2.1)
            · simp only [hCm, ↓reduceIte, one_mul]
              have hNDLast : ¬ PrefixDead P S N (Fin.last m) tExt := by
                apply hCmodNotDead c (qEmb qU) dOfC tExt
                simpa [ht1, ht2, ht3] using hCm
              apply Finset.prod_eq_one; intro k _
              have hNDk : ¬ prefixQuotDead P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩ (wlStar k) := by
                intro hdk
                have hEnd := prefixDead_extend P S N ⟨j.val + k.val + 1, by have := k.isLt; omega⟩ (Fin.last m)
                  (by have := k.isLt; simp only [Fin.val_last]; omega) (fun _ => c)
                  (extendPrefixTerm j ⟨j.val + k.val + 1, by have := k.isLt; omega⟩ (by dsimp only; omega) t (fun _ => c)) hdk
                have hEqT : extendPrefixTerm ⟨j.val + k.val + 1, by have := k.isLt; omega⟩ (Fin.last m) (by have := k.isLt; simp only [Fin.val_last]; omega)
                    (extendPrefixTerm j ⟨j.val + k.val + 1, by have := k.isLt; omega⟩ (by dsimp only; omega) t (fun _ => c)) (fun _ => c) = tExt := by
                  rcases t with ⟨b, p, a, wp⟩; dsimp only [tExt]
                  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_)))
                  by_cases h1 : idx.val < j.val + k.val + 1
                  · have hle : idx.val ≤ j.val + k.val := Nat.lt_succ_iff.mp h1
                    by_cases h2 : idx.val < j.val <;> simp [extendPrefixTerm, hle, h2]
                  · have hgt : ¬ idx.val ≤ j.val + k.val := by omega
                    have h2 : ¬ idx.val < j.val := by omega
                    simp [extendPrefixTerm, hgt, h2]
                exact hNDLast (hEqT ▸ hEnd)
              by_cases hk0 : k.val = 0
              · simp only [hk0, ↓reduceDIte, matA, prefixQuotMat, Matrix.of_apply, wlStar]
                let km : Fin m := ⟨j.val + k.val, by have := k.isLt; omega⟩
                have hJ : km.castSucc = j := Fin.ext (by simp only [Fin.val_castSucc, km]; omega)
                have hCastQ := cast_prefixQuot_mk P S N hJ.symm t
                have hApp := appendPrefixTerm_cast_eq_extend t c km hJ (by simp only [Fin.val_succ, km]; omega)
                have hStep : prefixQuotStep P S N km c (Quot.mk (PrefixRel P S N km.castSucc) (cast (congrArg (PrefixTerm m S N) hJ.symm) t)) =
                    Quot.mk (PrefixRel P S N km.succ) (extendPrefixTerm j km.succ (by simp only [Fin.val_succ, km]; omega) t (fun _ => c)) :=
                  congrArg (Quot.mk _) hApp
                apply ite_eq_left_iff.mpr; intro h
                exact False.elim (h ⟨by rw [hCastQ, hStep]; rfl, hNDk⟩)
              · simp only [hk0, ↓reduceDIte, matA, prefixQuotMat, Matrix.of_apply, wlStar]
                let km : Fin m := ⟨j.val + k.val, by have := k.isLt; omega⟩
                have hPrevEq : (⟨j.val + (k.val - 1) + 1, by have := k.isLt; omega⟩ : Fin (m + 1)) =
                    km.castSucc := Fin.ext (by simp only [Fin.val_castSucc, km]; omega)
                have hApp : appendPrefixTerm km
                    (extendPrefixTerm j km.castSucc (by simp only [Fin.val_castSucc, km]; omega) t (fun _ => c)) c =
                    extendPrefixTerm j km.succ (by simp only [Fin.val_succ, km]; omega) t (fun _ => c) := by
                  rcases t with ⟨b, p, a, wp⟩
                  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_)))
                  by_cases h1 : idx.val < j.val + k.val
                  · by_cases h2 : idx.val < j.val <;> simp [appendPrefixTerm, appendPrefixWord, extendPrefixTerm, km, h1, h2]
                  · have h2 : ¬ idx.val < j.val := by omega
                    simp [appendPrefixTerm, appendPrefixWord, extendPrefixTerm, km, h1, h2]
                have hCastQ := cast_extendPrefixTerm_quot P S N hPrevEq (by dsimp only; omega)
                  (by simp only [Fin.val_castSucc, km]; omega) t c
                have hStep : prefixQuotStep P S N km c (Quot.mk (PrefixRel P S N km.castSucc)
                    (extendPrefixTerm j km.castSucc (by simp only [Fin.val_castSucc, km]; omega) t (fun _ => c))) =
                    Quot.mk (PrefixRel P S N km.succ) (extendPrefixTerm j km.succ (by simp only [Fin.val_succ, km]; omega) t (fun _ => c)) :=
                  congrArg (Quot.mk _) hApp
                apply ite_eq_left_iff.mpr; intro h
                exact False.elim (h ⟨by rw [hCastQ, hStep]; rfl, hNDk⟩)
            · simp [hCm]
          · have hjm : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; dsimp only [sLen] at hs; have := j.isLt; omega)
            have hS0 : sLen = 0 := by dsimp only [sLen] at hs ⊢; omega
            have hProd1 : (∏ k : Fin sLen,
                matA c ⟨j.val + k.val, by have := k.isLt; omega⟩ (wlStar k)
                  (if hk0 : k.val = 0 then
                     cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_castSucc]; dsimp only; omega))) (Quot.mk _ t)
                   else cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_castSucc]; dsimp only; omega))) (wlStar ⟨k.val - 1, by omega⟩))) = 1 :=
              Finset.prod_eq_one fun k _ => absurd k.isLt (by omega)
            simp only [hs, ↓reduceDIte]
            rw [hProd1, mul_one, extendPrefixTerm_eq_cast_last P S N hjm t c _]
            have ht1 : tExt.1 = t.1 := rfl
            have ht2 : tExt.2.1 = t.2.1 := rfl
            have ht3 : tExt.2.2.1 = t.2.2.1 := rfl
            change mkY c (qEmb qU) (Quot.mk (PrefixRel P S N (Fin.last m)) tExt, dOfC) = _
            simp only [mkY, longTwinMkY, ht1, ht2, ht3]
        · intro wl _ hne
          have hEx : ∃ k : Fin sLen, wl k ≠ wlStar k := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          let kMin := Nat.find (show ∃ n : ℕ, ∃ hn : n < sLen, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
            rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩)
          rcases Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < sLen, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
            rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩) with ⟨hkMinLt, hkMinNe⟩
          have hFactor0 : matA c ⟨j.val + kMin, by omega⟩ (wl ⟨kMin, hkMinLt⟩)
              (if hk0 : kMin = 0 then cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_castSucc]; dsimp only; omega))) (Quot.mk _ t)
               else cast (congrArg (PrefixQuot m P S N) (Fin.ext (by rw [Fin.val_castSucc]; dsimp only; omega))) (wl ⟨kMin - 1, by omega⟩)) = 0 := by
            by_cases hk0 : kMin = 0
            · simp only [hk0, ↓reduceDIte, matA, prefixQuotMat, Matrix.of_apply]
              let km : Fin m := ⟨j.val + kMin, by omega⟩
              have hJ : km.castSucc = j := Fin.ext (by simp only [Fin.val_castSucc, km]; omega)
              have hCastQ := cast_prefixQuot_mk P S N hJ.symm t
              have hApp := appendPrefixTerm_cast_eq_extend t c km hJ (by simp only [Fin.val_succ, km]; omega)
              have hStep : prefixQuotStep P S N km c (Quot.mk (PrefixRel P S N km.castSucc) (cast (congrArg (PrefixTerm m S N) hJ.symm) t)) =
                  Quot.mk (PrefixRel P S N km.succ) (extendPrefixTerm j km.succ (by simp only [Fin.val_succ, km]; omega) t (fun _ => c)) :=
                congrArg (Quot.mk _) hApp
              dsimp only [wlStar] at hkMinNe
              apply ite_eq_right_iff.mpr; intro h
              exact False.elim (hkMinNe (h.1.trans (by rw [hCastQ, hStep]; rfl)))
            · have hkPredLt : kMin - 1 < sLen := by omega
              have hPredEq : wl ⟨kMin - 1, hkPredLt⟩ = wlStar ⟨kMin - 1, hkPredLt⟩ := by
                by_contra hneP
                have hLe := Nat.find_min' (show ∃ n : ℕ, ∃ hn : n < sLen, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
                  rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩) ⟨hkPredLt, hneP⟩
                omega
              simp only [hk0, ↓reduceDIte, hPredEq, matA, prefixQuotMat, Matrix.of_apply, wlStar]
              let km : Fin m := ⟨j.val + kMin, by omega⟩
              have hPrevEq : (⟨j.val + (kMin - 1) + 1, by omega⟩ : Fin (m + 1)) =
                  km.castSucc := Fin.ext (by simp only [Fin.val_castSucc, km]; omega)
              have hCastQ := cast_extendPrefixTerm_quot P S N hPrevEq (by dsimp only; omega)
                (by simp only [Fin.val_castSucc, km]; omega) t c
              have hApp : appendPrefixTerm km
                  (extendPrefixTerm j km.castSucc (by simp only [Fin.val_castSucc, km]; omega) t (fun _ => c)) c =
                  extendPrefixTerm j km.succ (by simp only [Fin.val_succ, km]; omega) t (fun _ => c) := by
                rcases t with ⟨b, p, a, wp⟩
                refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_)))
                by_cases h1 : idx.val < j.val + kMin
                · by_cases h2 : idx.val < j.val <;> simp [appendPrefixTerm, appendPrefixWord, extendPrefixTerm, km, h1, h2]
                · have h2 : ¬ idx.val < j.val := by omega
                  simp [appendPrefixTerm, appendPrefixWord, extendPrefixTerm, km, h1, h2]
              have hStep : prefixQuotStep P S N km c (Quot.mk (PrefixRel P S N km.castSucc)
                  (extendPrefixTerm j km.castSucc (by simp only [Fin.val_castSucc, km]; omega) t (fun _ => c))) =
                  Quot.mk (PrefixRel P S N km.succ) (extendPrefixTerm j km.succ (by simp only [Fin.val_succ, km]; omega) t (fun _ => c)) :=
                congrArg (Quot.mk _) hApp
              dsimp only [wlStar] at hkMinNe
              apply ite_eq_right_iff.mpr; intro h
              exact False.elim (hkMinNe (h.1.trans (by rw [hCastQ, hStep]; rfl)))
          rw [Finset.prod_eq_zero (Finset.mem_univ (⟨kMin, hkMinLt⟩ : Fin sLen)) hFactor0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hm]
    · intro vU _ hne
      have hEx : ∃ a : ↥U, vU a ≠ vUStar a := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hEx with ⟨a₀, ha₀⟩
      apply Finset.sum_eq_zero; intro wl _
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [vUStar] at ha₀; simp [Ne.symm ha₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  trans (∑ qU : (∀ a : ↥U, S.OutIdx a.val),
      if ShortSnkMatches S U c (qEmb qU) bdI bdO ∧
          Cmod ((t.1, t.2.1, c, qEmb qU, tExt.2.2.2),
            longUnitToZMod S N dOfC - longUnitToZMod S N t.2.2.1) then (1 : ℚ) else 0)
  · exact Finset.sum_congr rfl fun qU _ => hInnerTerm qU
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image qEmb))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hqEmbInj h)]
  · intro q _ hNot
    have hNotM : ¬ ShortSnkMatches S U c q bdI bdO := fun hm => by
      apply hNot
      refine Finset.mem_image.mpr ⟨fun a => q a.val, Finset.mem_univ _, ?_⟩
      funext a; by_cases ha : a ∈ U
      · simp [qEmb, ha]
      · simp only [qEmb, ha, ↓reduceDIte]
        exact (hm.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).symm
    simp [hNotM]
open Classical in
/-- Helper 3 for `longPrefix_construct_ratTwin`: evaluate full contraction `evalFullTNK ... ∅ emptyLegAssign`. -/
private lemma longPrefix_eval_full {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (N : ℕ) [NeZero N]
    (Cmod : WordCtrl m S × (Fin r → ZMod N) → Prop)
    (hCmodRespects : ∀ (c : Bool) (q : ShortSnkIdx S) (d : ∀ a : Fin r, longUnitDom S N a)
      (t₁ t₂ : PrefixTerm m S N (Fin.last m)),
      PrefixRel P S N (Fin.last m) t₁ t₂ →
      (Cmod ((t₁.1, t₁.2.1, c, q, t₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) ↔
       Cmod ((t₂.1, t₂.2.1, c, q, t₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1)))
    (hCmodNotDead : ∀ (c : Bool) (q : ShortSnkIdx S) (d : ∀ a : Fin r, longUnitDom S N a)
      (t : PrefixTerm m S N (Fin.last m)),
      Cmod ((t.1, t.2.1, c, q, t.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t.2.2.1) →
      ¬ PrefixDead P S N (Fin.last m) t)
    (b : Bool) :
    evalFullTNK (oneLongThetaInc m r) (longTwinTN P S N Cmod hCmodRespects b) ∅ emptyLegAssign =
      ∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
        if IsShortTargetTerm S b p q ∧
            Cmod (wordTargetCtrl m S b p q, shortRedN S N (shortTargetExp S b)) then
          (Fintype.card (∀ a : Fin r, longUnitDom S N a) : ℚ)
        else 0 := by
  classical
  let UnitP := ∀ a : Fin r, longUnitDom S N a
  let Dom := oneLongDom (PrefixQuot m P S N) S N
  let T := longTwinTN P S N Cmod hCmodRespects
  let matA := prefixQuotMat ℚ P S N
  let mkX := longTwinMkX P S N
  let mkY := longTwinMkY P S N Cmod hCmodRespects
  let emptyW : Fin (0 : Fin (m + 1)).val → Bool := fun i => Fin.elim0 i
  unfold evalFullTNK evalSubTNK
  have hAllLegs : ((Finset.univ : Finset (OneLongSite m r)).biUnion (oneLongThetaInc m r)) \ ∅ = Finset.univ := by
    ext l; simp only [Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases l with
    | shortIn a => exact ⟨.short a, by simp [oneLongThetaInc]⟩
    | shortOut a => exact ⟨.short a, by simp [oneLongThetaInc]⟩
    | longWire k =>
      by_cases hk0 : k.val = 0
      · refine ⟨.src, ?_⟩
        simp only [oneLongThetaInc, Finset.mem_insert, OneLongLeg.longWire.injEq]
        exact Or.inl (Fin.ext hk0)
      · have hkm : k.val - 1 < m := by have := k.isLt; omega
        refine ⟨.long ⟨k.val - 1, hkm⟩, ?_⟩
        simp only [oneLongThetaInc, Finset.mem_insert, Finset.mem_singleton, OneLongLeg.longWire.injEq]
        exact Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))
  let eAll : ((∀ k : Fin (m + 1), PrefixQuot m P S N k) ×
      (ShortSrcIdx S × UnitP) × (ShortSnkIdx S × UnitP)) ≃
      LegAssign Dom (((Finset.univ : Finset (OneLongSite m r)).biUnion (oneLongThetaInc m r)) \ ∅) :=
    { toFun := fun ⟨wl, ⟨p, u⟩, ⟨q, v⟩⟩ l =>
        match l.val with
        | .longWire k => wl k
        | .shortIn a => (p a, u a)
        | .shortOut a => (q a, v a)
      invFun := fun w =>
        (fun k => w ⟨.longWire k, by rw [hAllLegs]; exact Finset.mem_univ _⟩,
         (fun a => (w ⟨.shortIn a, by rw [hAllLegs]; exact Finset.mem_univ _⟩).1,
          fun a => (w ⟨.shortIn a, by rw [hAllLegs]; exact Finset.mem_univ _⟩).2),
         (fun a => (w ⟨.shortOut a, by rw [hAllLegs]; exact Finset.mem_univ _⟩).1,
          fun a => (w ⟨.shortOut a, by rw [hAllLegs]; exact Finset.mem_univ _⟩).2))
      left_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by cases lv <;> rfl }
  rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  let eSiteAll : ↥(Finset.univ : Finset (OneLongSite m r)) ≃ (Unit ⊕ Unit ⊕ Fin m ⊕ Fin r) :=
    { toFun := fun e => oneLongSiteEquiv m r e.val
      invFun := fun s => ⟨(oneLongSiteEquiv m r).symm s, Finset.mem_univ _⟩
      left_inv := fun e => Subtype.ext ((oneLongSiteEquiv m r).symm_apply_apply e.val)
      right_inv := fun s => (oneLongSiteEquiv m r).apply_symm_apply s }
  have hProdSplit : ∀ (wl : ∀ k : Fin (m + 1), PrefixQuot m P S N k)
      (p : ShortSrcIdx S) (u : UnitP) (q : ShortSnkIdx S) (v : UnitP),
      (∏ e : ↥(Finset.univ : Finset (OneLongSite m r)),
        T b e.val (fun l =>
          if h : l.val ∈ (∅ : Finset (OneLongLeg m r)) then emptyLegAssign ⟨l.val, h⟩
          else eAll (wl, (p, u), (q, v)) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
      (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
      (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0) := by
    intro wl p u q v
    rw [← Equiv.prod_comp eSiteAll.symm, Fintype.prod_sum_type, Fintype.prod_sum_type,
        Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique, ← mul_assoc, ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl rfl) rfl) ?_
    apply Finset.prod_congr rfl; intro a _
    change T b (.short a) (fun l =>
      if h : l.val ∈ (∅ : Finset (OneLongLeg m r)) then emptyLegAssign ⟨l.val, h⟩
      else eAll (wl, (p, u), (q, v)) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.short a, Finset.mem_univ _, l.2⟩, h⟩⟩) = _
    simp only [T, longTwinTN, buildOneLongTN, Finset.notMem_empty, ↓reduceDIte, eAll, Equiv.coe_fn_mk]
    by_cases hc : S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a <;> simp [hc]
  trans (∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k),
      ∑ p : ShortSrcIdx S, ∑ u : UnitP, ∑ q : ShortSnkIdx S, ∑ v : UnitP,
        mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
        (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
        (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0))
  · exact Finset.sum_congr rfl fun wl _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun v _ => hProdSplit wl p u q v
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  trans (∑ q : ShortSnkIdx S, ∑ u : UnitP, ∑ v : UnitP,
      ∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k),
        mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
        (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
        (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0))
  · calc (∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k), ∑ u : UnitP, ∑ q : ShortSnkIdx S, ∑ v : UnitP,
            mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
            (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
            (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0))
        = ∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k), ∑ q : ShortSnkIdx S, ∑ u : UnitP, ∑ v : UnitP,
            mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
            (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
            (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q : ShortSnkIdx S, ∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k), ∑ u : UnitP, ∑ v : UnitP,
            mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
            (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
            (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ q : ShortSnkIdx S, ∑ u : UnitP, ∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k), ∑ v : UnitP,
            mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
            (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
            (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q : ShortSnkIdx S, ∑ u : UnitP, ∑ v : UnitP, ∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k),
            mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
            (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
            (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  apply Finset.sum_congr rfl; intro q _
  have hInnerPQ : ∀ (u : UnitP),
      (∑ v : UnitP, ∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k),
        mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
        (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
        (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0)) =
      if IsShortTargetTerm S b p q ∧
          Cmod (wordTargetCtrl m S b p q, shortRedN S N (shortTargetExp S b)) then 1 else 0 := by
    intro u
    let vStar : UnitP := fun a => longShiftUnit S N b a (u a)
    rw [Finset.sum_eq_single vStar]
    · have hShortP : (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧
          longShiftUnit S N b a (u a) = vStar a then (1 : ℚ) else 0) =
          if IsShortTargetTerm S b p q then 1 else 0 := by
        by_cases ht : IsShortTargetTerm S b p q
        · simp only [ht, ↓reduceIte]; exact Finset.prod_eq_one fun a _ => by simp [ht a, vStar]
        · simp only [ht, ↓reduceIte]
          have hEx : ∃ a : Fin r, S.mapArm b a (p a) ≠ some (q a) := by
            by_contra hall; push Not at hall; exact ht hall
          rcases hEx with ⟨a₀, ha₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
      simp_rw [hShortP]
      by_cases ht : IsShortTargetTerm S b p q
      · simp only [ht, true_and, ↓reduceIte, mul_one]
        let wlStar : ∀ k : Fin (m + 1), PrefixQuot m P S N k :=
          fun k => Quot.mk _ (b, p, u, fun _ => b)
        rw [Finset.sum_eq_single wlStar]
        · have hvDiff : longUnitToZMod S N vStar - longUnitToZMod S N u = shortRedN S N (shortTargetExp S b) := by
            funext a
            simp only [Pi.sub_apply, vStar, longShiftUnit_toZMod]
            cases b <;> by_cases hu : S.isUnit a = true <;> simp [shortTargetExp, shortUnitInd, shortRedN, hu]
          have hW0 : (fun _ : Fin (0 : Fin (m + 1)).val => b) = (fun i => Fin.elim0 i) := funext fun idx => Fin.elim0 idx
          simp only [wlStar, mkX, longTwinMkX, mkY, longTwinMkY, hW0, hvDiff, wordTargetCtrl]
          by_cases hCm : Cmod ((b, p, b, q, fun _ => b), shortRedN S N (shortTargetExp S b))
          · have hND : ∀ k : Fin (m + 1), ¬ prefixQuotDead P S N k (Quot.mk _ (b, p, u, fun _ => b)) := by
              intro k hdk
              have hEnd := prefixDead_extend P S N k (Fin.last m) (Nat.lt_succ_iff.mp k.isLt) (fun _ => b) (b, p, u, fun _ => b) hdk
              have hExt : extendPrefixTerm k (Fin.last m) (Nat.lt_succ_iff.mp k.isLt) (b, p, u, fun _ => b) (fun _ => b) =
                  (b, p, u, fun _ => b) :=
                Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [extendPrefixTerm])))
              rw [hExt] at hEnd
              exact hCmodNotDead b q vStar (b, p, u, fun _ => b) (by simpa [hvDiff] using hCm) hEnd
            have hND0 := hND 0
            rw [hW0] at hND0
            rw [ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hND0⟩ h)]
            simp only [Fin.val_last, hCm, ↓reduceIte, one_mul]
            apply Finset.prod_eq_one; intro j _
            simp only [matA, prefixQuotMat, Matrix.of_apply]
            have hApp : appendPrefixTerm j (b, p, u, fun _ => b) b = (b, p, u, fun _ => b) :=
              Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [appendPrefixTerm, appendPrefixWord])))
            have hStep : prefixQuotStep P S N j b (Quot.mk (PrefixRel P S N j.castSucc) (b, p, u, fun _ => b)) =
                Quot.mk (PrefixRel P S N j.succ) (b, p, u, fun _ => b) := congrArg (Quot.mk _) hApp
            simp only [hStep, hND j.succ, not_false_eq_true, true_and, ↓reduceIte]
          · simp [hCm]
        · intro wl _ hne
          have hEx : ∃ k : Fin (m + 1), wl k ≠ wlStar k := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          let kMin := Nat.find (show ∃ n : ℕ, ∃ hn : n < m + 1, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
            rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩)
          rcases Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < m + 1, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
            rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩) with ⟨hkMinLt, hkMinNe⟩
          by_cases hk0 : kMin = 0
          · have hEq0 : (⟨kMin, hkMinLt⟩ : Fin (m + 1)) = 0 := Fin.ext hk0
            have hNe0 : wl 0 ≠ wlStar 0 := by
              have hT : ∀ k₁ k₂, k₁ = k₂ → wl k₁ ≠ wlStar k₁ → wl k₂ ≠ wlStar k₂ := by rintro _ _ rfl h; exact h
              exact hT _ _ hEq0 hkMinNe
            have hW0 : (fun _ : Fin (0 : Fin (m + 1)).val => b) = (fun i => Fin.elim0 i) := funext fun idx => Fin.elim0 idx
            dsimp only [wlStar] at hNe0
            rw [hW0] at hNe0
            have hMkX0 : mkX b p (wl 0, u) = 0 := by
              unfold mkX longTwinMkX
              exact ite_eq_right_iff.mpr fun h => False.elim (hNe0 h.1)
            rw [hMkX0, zero_mul, zero_mul]
          · have hkPredLt : kMin - 1 < m := by omega
            have hPredEq : wl ⟨kMin - 1, by omega⟩ = wlStar ⟨kMin - 1, by omega⟩ := by
              by_contra hneP
              have hLe := Nat.find_min' (show ∃ n : ℕ, ∃ hn : n < m + 1, wl ⟨n, hn⟩ ≠ wlStar ⟨n, hn⟩ from by
                rcases hEx with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩) ⟨by omega, hneP⟩
              omega
            let j0 : Fin m := ⟨kMin - 1, hkPredLt⟩
            have hZeroJ : matA b j0 (wl j0.succ) (wl j0.castSucc) = 0 := by
              have hC : j0.castSucc = ⟨kMin - 1, by omega⟩ := Fin.ext rfl
              have hS : j0.succ = ⟨kMin, hkMinLt⟩ := Fin.ext (by simp only [Fin.val_succ, j0]; omega)
              have hEqJ0 : wl j0.castSucc = wlStar j0.castSucc := by
                have hT : ∀ k₁ k₂, k₁ = k₂ → wl k₁ = wlStar k₁ → wl k₂ = wlStar k₂ := by rintro _ _ rfl h; exact h
                exact hT _ _ hC.symm hPredEq
              have hNeJ0 : wl j0.succ ≠ wlStar j0.succ := by
                have hT : ∀ k₁ k₂, k₁ = k₂ → wl k₁ ≠ wlStar k₁ → wl k₂ ≠ wlStar k₂ := by rintro _ _ rfl h; exact h
                exact hT _ _ hS.symm hkMinNe
              rw [hEqJ0]
              simp only [matA, prefixQuotMat, Matrix.of_apply, wlStar]
              have hApp : appendPrefixTerm j0 (b, p, u, fun _ => b) b = (b, p, u, fun _ => b) :=
                Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun idx => by simp [appendPrefixTerm, appendPrefixWord])))
              have hStep : prefixQuotStep P S N j0 b (Quot.mk (PrefixRel P S N j0.castSucc) (b, p, u, fun _ => b)) =
                  Quot.mk (PrefixRel P S N j0.succ) (b, p, u, fun _ => b) := congrArg (Quot.mk _) hApp
              dsimp only [wlStar] at hNeJ0
              simp only [hStep, hNeJ0, false_and, ↓reduceIte]
            rw [Finset.prod_eq_zero (Finset.mem_univ j0) hZeroJ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [ht]
    · intro v _ hne
      have hEx : ∃ a : Fin r, v a ≠ vStar a := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hEx with ⟨a₀, ha₀⟩
      apply Finset.sum_eq_zero; intro wl _
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [vStar] at ha₀; simp [Ne.symm ha₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc (∑ u : UnitP, ∑ v : UnitP, ∑ wl : (∀ k : Fin (m + 1), PrefixQuot m P S N k),
          mkX b p (wl 0, u) * mkY b q (wl (Fin.last m), v) *
          (∏ j : Fin m, matA b j (wl j.succ) (wl j.castSucc)) *
          (∏ a : Fin r, if S.mapArm b a (p a) = some (q a) ∧ longShiftUnit S N b a (u a) = v a then 1 else 0))
      = ∑ _u : UnitP, (if IsShortTargetTerm S b p q ∧
          Cmod (wordTargetCtrl m S b p q, shortRedN S N (shortTargetExp S b)) then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun u _ => hInnerPQ u
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        split_ifs
        · rw [mul_one, Fintype.card_pi, Nat.cast_prod]
        · rw [mul_zero]

/-- **HEADLINE THEOREM 1B (`longPrefix_construct_ratTwin`):**
Given ANY live target term `(bStar, pStar, qStar)` with nonzero signed count
`wordSignedCount P S (wordTargetState m S bStar pStar qStar) ≠ 0` (and compatible fixed short arms),
there exists an explicit **rational `{0, 1}` separating twin** on the actual hypergraph
`oneLongThetaInc m r` agreeing on EVERY exact-boundary premise in `P.toPremSet`, with wire
dimensions bounded by `longPrefixDimBound m S N`! -/
theorem longPrefix_construct_ratTwin {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    (bStar : Bool) (pStar : ShortSrcIdx S) (qStar : ShortSnkIdx S)
    (hLive : IsLiveWordTerm P S bStar pStar qStar)
    (hCount : wordSignedCount P S (wordTargetState m S bStar pStar qStar) ≠ 0) :
    ∃ (N : ℕ) (_ : NeZero N) (Dom : OneLongLeg m r → Type)
      (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
      (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK ℚ Dom (oneLongThetaInc m r e)),
      (∀ l, Fintype.card (Dom l) ≤ longPrefixDimBound m S N) ∧
      (∀ e x, T₀ e x = 0 ∨ T₀ e x = 1) ∧
      (∀ e x, T₁ e x = 0 ∨ T₁ e x = 1) ∧
      (∀ A ∈ P.toPremSet,
        evalSubTNK (oneLongThetaInc m r) T₀ A (boundaryLegs (oneLongThetaInc m r) A) =
          evalSubTNK (oneLongThetaInc m r) T₁ A (boundaryLegs (oneLongThetaInc m r) A)) ∧
      evalFullTNK (oneLongThetaInc m r) T₀ ∅ ≠ evalFullTNK (oneLongThetaInc m r) T₁ ∅ := by
  classical
  rcases longPrefix_construct_zeroOne_realization (K := ℚ) P S bStar pStar qStar hLive hCount with
    ⟨N, hNZ, Cmod, hCmodInv, hCmodNoMark, hCmodTarget, _, _⟩
  let UnitP := ∀ a : Fin r, longUnitDom S N a
  have hCmodRespects : ∀ (c : Bool) (q : ShortSnkIdx S) (d : UnitP)
      (t₁ t₂ : PrefixTerm m S N (Fin.last m)),
      PrefixRel P S N (Fin.last m) t₁ t₂ →
      (Cmod ((t₁.1, t₁.2.1, c, q, t₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) ↔
       Cmod ((t₂.1, t₂.2.1, c, q, t₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1)) := by
    intro c q d t₁ t₂ hr
    rcases prefixRel_last_to_projMove P S N hr c q with ⟨Δz, hm, ha⟩
    have hSub : longUnitToZMod S N d - longUnitToZMod S N t₂.2.2.1 =
        (longUnitToZMod S N d - longUnitToZMod S N t₁.2.2.1) + shortRedN S N Δz := by
      rw [ha]; abel
    rw [hSub]; exact hCmodInv _ _ Δz _ hm
  have hCmodNotDead : ∀ (c : Bool) (q : ShortSnkIdx S) (d : UnitP)
      (t : PrefixTerm m S N (Fin.last m)),
      Cmod ((t.1, t.2.1, c, q, t.2.2.2), longUnitToZMod S N d - longUnitToZMod S N t.2.2.1) →
      ¬ PrefixDead P S N (Fin.last m) t := by
    intro c q d t hCm ⟨t₀, hM, hEqv⟩
    have hIff : ∀ {u₁ u₂ : PrefixTerm m S N (Fin.last m)},
        Relation.EqvGen (PrefixRel P S N (Fin.last m)) u₁ u₂ →
        (Cmod ((u₁.1, u₁.2.1, c, q, u₁.2.2.2), longUnitToZMod S N d - longUnitToZMod S N u₁.2.2.1) ↔
         Cmod ((u₂.1, u₂.2.1, c, q, u₂.2.2.2), longUnitToZMod S N d - longUnitToZMod S N u₂.2.2.1)) := by
      intro u₁ u₂ he
      induction he with
      | rel _ _ hr => exact hCmodRespects c q d _ _ hr
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact hCmodNoMark _ _ ((hIff hEqv).mp hCm) (prefixMark_last_to_zeroMark P S N hM c q)
  let Dom : OneLongLeg m r → Type := oneLongDom (PrefixQuot m P S N) S N
  let T := longTwinTN P S N Cmod hCmodRespects
  refine ⟨N, hNZ, Dom, inferInstance, inferInstance, T false, T true, ?_, ?_, ?_, ?_, ?_⟩
  · -- Wire-dimension bound
    intro l
    cases l with
    | longWire k =>
      exact le_trans (prefixQuot_card_le P S N k) (le_max_left _ _)
    | shortIn a =>
      have hUnitLe : Fintype.card (longUnitDom S N a) ≤ N := by
        by_cases h : S.isUnit a = true
        · have hC := Fintype.card_congr (Equiv.cast (by simp [longUnitDom, h] : longUnitDom S N a = ZMod N))
          rw [hC, ZMod.card]
        · have hC := Fintype.card_congr (Equiv.cast (by simp [longUnitDom, h] : longUnitDom S N a = PUnit))
          rw [hC, Fintype.card_punit]; exact Nat.pos_of_ne_zero (NeZero.ne N)
      have h1 : Fintype.card (Dom (.shortIn a)) ≤ Fintype.card (S.InIdx a) * N := by
        change Fintype.card (S.InIdx a × longUnitDom S N a) ≤ _
        rw [Fintype.card_prod]; exact Nat.mul_le_mul_left _ hUnitLe
      exact le_trans h1 (le_trans (le_max_left _ _)
        (le_trans (Finset.le_sup (f := fun a : Fin r => max (Fintype.card (S.InIdx a) * N) (Fintype.card (S.OutIdx a) * N))
          (Finset.mem_univ a)) (le_max_right _ _)))
    | shortOut a =>
      have hUnitLe : Fintype.card (longUnitDom S N a) ≤ N := by
        by_cases h : S.isUnit a = true
        · have hC := Fintype.card_congr (Equiv.cast (by simp [longUnitDom, h] : longUnitDom S N a = ZMod N))
          rw [hC, ZMod.card]
        · have hC := Fintype.card_congr (Equiv.cast (by simp [longUnitDom, h] : longUnitDom S N a = PUnit))
          rw [hC, Fintype.card_punit]; exact Nat.pos_of_ne_zero (NeZero.ne N)
      have h1 : Fintype.card (Dom (.shortOut a)) ≤ Fintype.card (S.OutIdx a) * N := by
        change Fintype.card (S.OutIdx a × longUnitDom S N a) ≤ _
        rw [Fintype.card_prod]; exact Nat.mul_le_mul_left _ hUnitLe
      exact le_trans h1 (le_trans (le_max_right _ _)
        (le_trans (Finset.le_sup (f := fun a : Fin r => max (Fintype.card (S.InIdx a) * N) (Fintype.card (S.OutIdx a) * N))
          (Finset.mem_univ a)) (le_max_right _ _)))
  · -- All entries of `T false` are 0 or 1
    intro e x; cases e <;> dsimp only [T, longTwinTN, buildOneLongTN, longTwinMkX, longTwinMkY, prefixQuotMat, Matrix.of_apply] <;> split_ifs <;> simp
  · -- All entries of `T true` are 0 or 1
    intro e x; cases e <;> dsimp only [T, longTwinTN, buildOneLongTN, longTwinMkX, longTwinMkY, prefixQuotMat, Matrix.of_apply] <;> split_ifs <;> simp
  · -- Agreement on all premises in `P.toPremSet`
    intro A hA
    unfold OneLongSeparateTheta.toPremSet at hA
    rcases Finset.mem_union.mp hA with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · -- Long-interval premise
          rcases Finset.mem_image.mp h1 with ⟨iv, hiv, rfl⟩
          have hlt := P.intervals_lt iv hiv
          have hBd := boundaryLegs_longIntervalScope (r := r) hlt
          funext x
          rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd]
          dsimp only [T, longTwinTN]
          rw [buildOneLongTN_eval_longInterval (PrefixQuot m P S N) S N (prefixQuotMat ℚ P S N)
                (longTwinMkX P S N) (longTwinMkY P S N Cmod hCmodRespects) false iv.1 iv.2 hlt,
              buildOneLongTN_eval_longInterval (PrefixQuot m P S N) S N (prefixQuotMat ℚ P S N)
                (longTwinMkX P S N) (longTwinMkY P S N Cmod hCmodRespects) true iv.1 iv.2 hlt]
          generalize (castLeg hBd x ⟨.longWire iv.1, by simp⟩) = u
          refine Quot.inductionOn u fun t => ?_
          rw [longSegMat_prefixQuot_eval ℚ P S N _ iv.1 iv.2 hlt _ t,
              longSegMat_prefixQuot_eval ℚ P S N _ iv.1 iv.2 hlt _ t]
          have hRel : PrefixRel P S N iv.2
              (extendPrefixTerm iv.1 iv.2 (le_of_lt hlt) t (fun _ => false))
              (extendPrefixTerm iv.1 iv.2 (le_of_lt hlt) t (fun _ => true)) := by
            refine Or.inl ⟨rfl, rfl, rfl, iv, hiv, le_rfl, ⟨false, fun idx h1' h2' => ?_⟩, ?_⟩
            · have hnot : ¬ idx.val < iv.1.val := by omega
              simp [hnot]
            · funext idx
              by_cases h1' : idx.val < iv.1.val
              · simp [h1']
              · have h2' : iv.1.val ≤ idx.val ∧ idx.val < iv.2.val := ⟨by omega, idx.isLt⟩
                simp [h1', h2']
          rw [Quot.sound hRel]
        · -- Fixed short-arm singleton premise
          rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
          have hFix := S.fixed_spec a (hFixedShort a (Finset.mem_filter.mp ha).2)
          have hTShort : T false (.short a) = T true (.short a) := by
            funext y
            dsimp only [T, longTwinTN, buildOneLongTN]
            rw [hFix.2]
            have hSh : longShiftUnit S N false a (y ⟨.shortIn a, by simp [oneLongThetaInc]⟩).2 =
                longShiftUnit S N true a (y ⟨.shortIn a, by simp [oneLongThetaInc]⟩).2 := by
              simp [longShiftUnit, hFix.1]
            rw [hSh]
          funext x; unfold evalSubTNK
          apply Finset.sum_congr rfl; intro w _
          apply Finset.prod_congr rfl; intro e _
          rcases e with ⟨ev, hev⟩
          have he : ev = .short a := Finset.mem_singleton.mp hev
          subst he
          exact congrFun hTShort _
      · -- Source-prefix premise
        rcases Finset.mem_image.mp h3 with ⟨pr, hpr, rfl⟩
        have hBd := boundaryLegs_srcPrefixScope (r := r) pr.1 pr.2
        funext x
        rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd]
        let x' := castLeg hBd x
        rw [longPrefix_eval_srcPrefix P S N Cmod hCmodRespects false pr.1 pr.2 x',
            longPrefix_eval_srcPrefix P S N Cmod hCmodRespects true pr.1 pr.2 x']
        let v := x' ⟨.longWire pr.1, by simp⟩
        let bdO : LegAssign S.OutIdx pr.2 := fun a => (x' ⟨.shortOut a.val, by simp [a.2]⟩).1
        let bdI : LegAssign S.InIdx (Finset.univ \ pr.2) := fun a => (x' ⟨.shortIn a.val, by
          simp [Finset.mem_sdiff.mp a.2]⟩).1
        let uBd : UnitP := fun a =>
          if h : a ∈ pr.2 then (x' ⟨.shortOut a, by simp [h]⟩).2
          else (x' ⟨.shortIn a, by simp [h]⟩).2
        let a0 : UnitP := fun a => if a ∈ pr.2 then longUnshiftB S N false a (uBd a) else uBd a
        let a1 : UnitP := fun a => if a ∈ pr.2 then longUnshiftB S N true a (uBd a) else uBd a
        change (∑ p : ShortSrcIdx S,
            if ShortSrcMatches S pr.2 false p bdO bdI ∧
                v = Quot.mk _ (false, p, a0, fun _ => false) ∧ ¬ prefixQuotDead P S N pr.1 v then (1 : ℚ) else 0) =
          (∑ p : ShortSrcIdx S,
            if ShortSrcMatches S pr.2 true p bdO bdI ∧
                v = Quot.mk _ (true, p, a1, fun _ => true) ∧ ¬ prefixQuotDead P S N pr.1 v then (1 : ℚ) else 0)
        by_cases h0 : ∃ p₀ : ShortSrcIdx S, ShortSrcMatches S pr.2 false p₀ bdO bdI
        · rcases h0 with ⟨p₀, hp₀⟩
          by_cases h1 : ∃ p₁ : ShortSrcIdx S, ShortSrcMatches S pr.2 true p₁ bdO bdI
          · rcases h1 with ⟨p₁, hp₁⟩
            rw [Finset.sum_eq_single p₀ _ (fun h => absurd (Finset.mem_univ _) h),
                Finset.sum_eq_single p₁ _ (fun h => absurd (Finset.mem_univ _) h)]
            · simp only [hp₀, hp₁, true_and]
              have hRel : PrefixRel P S N pr.1 (false, p₀, a0, fun _ => false) (true, p₁, a1, fun _ => true) := by
                refine Or.inr ⟨rfl, pr, hpr, le_rfl, fun _ _ => rfl, ?_, ?_, bdO, bdI, hp₀, hp₁⟩
                · funext idx; simp [idx.isLt]
                · funext a
                  by_cases ha : a ∈ pr.2 <;> by_cases hu : S.isUnit a = true <;>
                    simp [a0, a1, longUnitToZMod, longUnshiftB, shortRedN, shortUnitDiff, shortUnitInd, ha, hu]
              simp only [Quot.sound hRel]
            · intro p _ hne; simp [show ¬ ShortSrcMatches S pr.2 true p bdO bdI from fun h => hne (h.unique hp₁)]
            · intro p _ hne; simp [show ¬ ShortSrcMatches S pr.2 false p bdO bdI from fun h => hne (h.unique hp₀)]
          · rw [Finset.sum_eq_single p₀ _ (fun h => absurd (Finset.mem_univ _) h)]
            · have hMark : PrefixMark P S N pr.1 (false, p₀, a0, fun _ => false) :=
                ⟨pr, hpr, le_rfl, fun _ _ => rfl, bdO, bdI, hp₀, h1⟩
              have hDead : prefixQuotDead P S N pr.1 (Quot.mk _ (false, p₀, a0, fun _ => false)) :=
                ⟨_, hMark, .refl _⟩
              have hL0 : (if ShortSrcMatches S pr.2 false p₀ bdO bdI ∧
                  v = Quot.mk _ (false, p₀, a0, fun _ => false) ∧ ¬ prefixQuotDead P S N pr.1 v then (1 : ℚ) else 0) = 0 := by
                by_cases hv : v = Quot.mk _ (false, p₀, a0, fun _ => false)
                · rw [hv]; simp [hDead]
                · simp [hv]
              rw [hL0]
              symm; apply Finset.sum_eq_zero; intro p _; simp [show ¬ ShortSrcMatches S pr.2 true p bdO bdI from fun h => h1 ⟨p, h⟩]
            · intro p _ hne; simp [show ¬ ShortSrcMatches S pr.2 false p bdO bdI from fun h => hne (h.unique hp₀)]
        · by_cases h1 : ∃ p₁ : ShortSrcIdx S, ShortSrcMatches S pr.2 true p₁ bdO bdI
          · rcases h1 with ⟨p₁, hp₁⟩
            symm
            rw [Finset.sum_eq_single p₁ _ (fun h => absurd (Finset.mem_univ _) h)]
            · have hMark : PrefixMark P S N pr.1 (true, p₁, a1, fun _ => true) :=
                ⟨pr, hpr, le_rfl, fun _ _ => rfl, bdO, bdI, hp₁, h0⟩
              have hDead : prefixQuotDead P S N pr.1 (Quot.mk _ (true, p₁, a1, fun _ => true)) :=
                ⟨_, hMark, .refl _⟩
              have hR0 : (if ShortSrcMatches S pr.2 true p₁ bdO bdI ∧
                  v = Quot.mk _ (true, p₁, a1, fun _ => true) ∧ ¬ prefixQuotDead P S N pr.1 v then (1 : ℚ) else 0) = 0 := by
                by_cases hv : v = Quot.mk _ (true, p₁, a1, fun _ => true)
                · rw [hv]; simp [hDead]
                · simp [hv]
              rw [hR0]
              symm; apply Finset.sum_eq_zero; intro p _; simp [show ¬ ShortSrcMatches S pr.2 false p bdO bdI from fun h => h0 ⟨p, h⟩]
            · intro p _ hne; simp [show ¬ ShortSrcMatches S pr.2 true p bdO bdI from fun h => hne (h.unique hp₁)]
          · rw [Finset.sum_eq_zero (fun p _ => by simp [show ¬ ShortSrcMatches S pr.2 false p bdO bdI from fun h => h0 ⟨p, h⟩]),
                Finset.sum_eq_zero (fun p _ => by simp [show ¬ ShortSrcMatches S pr.2 true p bdO bdI from fun h => h1 ⟨p, h⟩])]
    · -- Sink-suffix premise
      rcases Finset.mem_image.mp h4 with ⟨pr, hpr, rfl⟩
      have hBd := boundaryLegs_snkSuffixScope (r := r) pr.1 pr.2
      funext x
      rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd]
      let x' := castLeg hBd x
      rcases Quot.exists_rep (x' ⟨.longWire pr.1, by simp⟩) with ⟨t, ht⟩
      rw [longPrefix_eval_snkSuffix P S N Cmod hCmodRespects hCmodNotDead false pr.1 pr.2 x' t ht.symm,
          longPrefix_eval_snkSuffix P S N Cmod hCmodRespects hCmodNotDead true pr.1 pr.2 x' t ht.symm]
      let bdI : LegAssign S.InIdx pr.2 := fun a => (x' ⟨.shortIn a.val, by simp [a.2]⟩).1
      let bdO : LegAssign S.OutIdx (Finset.univ \ pr.2) := fun a => (x' ⟨.shortOut a.val, by
        simp [Finset.mem_sdiff.mp a.2]⟩).1
      let dBd : UnitP := fun a =>
        if h : a ∈ pr.2 then (x' ⟨.shortIn a, by simp [h]⟩).2
        else (x' ⟨.shortOut a, by simp [h]⟩).2
      let d0 : UnitP := fun a => if a ∈ pr.2 then longShiftUnit S N false a (dBd a) else dBd a
      let d1 : UnitP := fun a => if a ∈ pr.2 then longShiftUnit S N true a (dBd a) else dBd a
      change (∑ q : ShortSnkIdx S,
          if ShortSnkMatches S pr.2 false q bdI bdO ∧
              Cmod ((t.1, t.2.1, false, q, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => false)).2.2.2),
                longUnitToZMod S N d0 - longUnitToZMod S N t.2.2.1) then (1 : ℚ) else 0) =
        (∑ q : ShortSnkIdx S,
          if ShortSnkMatches S pr.2 true q bdI bdO ∧
              Cmod ((t.1, t.2.1, true, q, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => true)).2.2.2),
                longUnitToZMod S N d1 - longUnitToZMod S N t.2.2.1) then (1 : ℚ) else 0)
      by_cases h0 : ∃ q₀ : ShortSnkIdx S, ShortSnkMatches S pr.2 false q₀ bdI bdO
      · rcases h0 with ⟨q₀, hq₀⟩
        by_cases h1 : ∃ q₁ : ShortSnkIdx S, ShortSnkMatches S pr.2 true q₁ bdI bdO
        · rcases h1 with ⟨q₁, hq₁⟩
          rw [Finset.sum_eq_single q₀ _ (fun h => absurd (Finset.mem_univ _) h),
              Finset.sum_eq_single q₁ _ (fun h => absurd (Finset.mem_univ _) h)]
          · simp only [hq₀, hq₁, true_and]
            have hMove : ProjMove P S
                (t.1, t.2.1, false, q₀, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => false)).2.2.2)
                (t.1, t.2.1, true, q₁, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => true)).2.2.2)
                (shortUnitDiff S pr.2 false) := by
              refine Or.inr (Or.inr ⟨rfl, rfl, rfl, pr, hpr, fun k hk => ?_, ?_, rfl, bdI, bdO, hq₀, hq₁⟩)
              · have hnot : ¬ k.val < pr.1.val := not_lt.mpr hk
                simp [extendPrefixTerm, hnot]
              · funext k
                by_cases hk : pr.1.val ≤ k.val
                · have hnot : ¬ k.val < pr.1.val := not_lt.mpr hk
                  simp [extendPrefixTerm, flipSuffix, hk, hnot]
                · have hlt : k.val < pr.1.val := not_le.mp hk
                  simp [extendPrefixTerm, flipSuffix, hk, hlt]
            have hDiffD : longUnitToZMod S N d1 - longUnitToZMod S N t.2.2.1 =
                (longUnitToZMod S N d0 - longUnitToZMod S N t.2.2.1) + shortRedN S N (shortUnitDiff S pr.2 false) := by
              funext a; simp only [Pi.sub_apply, Pi.add_apply]
              by_cases ha : a ∈ pr.2 <;> by_cases hu : S.isUnit a = true
              · simp [d0, d1, longUnitToZMod, longShiftUnit, shortRedN, shortUnitDiff, shortUnitInd, ha, hu]; ring
              · simp [longUnitToZMod, shortRedN, hu]
              · simp [d0, d1, longUnitToZMod, longShiftUnit, shortRedN, shortUnitDiff, shortUnitInd, ha, hu]
              · simp [longUnitToZMod, shortRedN, hu]
            have hIff := hCmodInv _ _ _ (longUnitToZMod S N d0 - longUnitToZMod S N t.2.2.1) hMove
            rw [← hDiffD] at hIff
            simp only [hIff]
          · intro q _ hne; simp [show ¬ ShortSnkMatches S pr.2 true q bdI bdO from fun h => hne (h.unique hq₁)]
          · intro q _ hne; simp [show ¬ ShortSnkMatches S pr.2 false q bdI bdO from fun h => hne (h.unique hq₀)]
        · rw [Finset.sum_eq_single q₀ _ (fun h => absurd (Finset.mem_univ _) h)]
          · have hMark : WordZeroMark P S
                (t.1, t.2.1, false, q₀, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => false)).2.2.2) := by
              refine Or.inr ⟨pr, hpr, fun k hk => ?_, bdI, bdO, hq₀, h1⟩
              have hnot : ¬ k.val < pr.1.val := not_lt.mpr hk
              simp [extendPrefixTerm, hnot]
            have hFalse : ¬ Cmod ((t.1, t.2.1, false, q₀,
                (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => false)).2.2.2),
                longUnitToZMod S N d0 - longUnitToZMod S N t.2.2.1) := fun hc => hCmodNoMark _ _ hc hMark
            simp only [hFalse, and_false, ↓reduceIte]
            symm; apply Finset.sum_eq_zero; intro q _
            simp [show ¬ ShortSnkMatches S pr.2 true q bdI bdO from fun h => h1 ⟨q, h⟩]
          · intro q _ hne; simp [show ¬ ShortSnkMatches S pr.2 false q bdI bdO from fun h => hne (h.unique hq₀)]
      · by_cases h1 : ∃ q₁ : ShortSnkIdx S, ShortSnkMatches S pr.2 true q₁ bdI bdO
        · rcases h1 with ⟨q₁, hq₁⟩
          symm
          rw [Finset.sum_eq_single q₁ _ (fun h => absurd (Finset.mem_univ _) h)]
          · have hMark : WordZeroMark P S
                (t.1, t.2.1, true, q₁, (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => true)).2.2.2) := by
              refine Or.inr ⟨pr, hpr, fun k hk => ?_, bdI, bdO, hq₁, h0⟩
              have hnot : ¬ k.val < pr.1.val := not_lt.mpr hk
              simp [extendPrefixTerm, hnot]
            have hFalse : ¬ Cmod ((t.1, t.2.1, true, q₁,
                (extendPrefixTerm pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) t (fun _ => true)).2.2.2),
                longUnitToZMod S N d1 - longUnitToZMod S N t.2.2.1) := fun hc => hCmodNoMark _ _ hc hMark
            simp only [hFalse, and_false, ↓reduceIte]
            symm; apply Finset.sum_eq_zero; intro q _
            simp [show ¬ ShortSnkMatches S pr.2 false q bdI bdO from fun h => h0 ⟨q, h⟩]
          · intro q _ hne; simp [show ¬ ShortSnkMatches S pr.2 true q bdI bdO from fun h => hne (h.unique hq₁)]
        · rw [Finset.sum_eq_zero (fun q _ => by simp [show ¬ ShortSnkMatches S pr.2 false q bdI bdO from fun h => h0 ⟨q, h⟩]),
              Finset.sum_eq_zero (fun q _ => by simp [show ¬ ShortSnkMatches S pr.2 true q bdI bdO from fun h => h1 ⟨q, h⟩])]
  · -- Full target separation!
    intro hEq
    have hValEq := congrFun hEq emptyLegAssign
    have hDiff : evalFullTNK (oneLongThetaInc m r) (T false) ∅ emptyLegAssign -
        evalFullTNK (oneLongThetaInc m r) (T true) ∅ emptyLegAssign =
        (wordSignedCount P S (wordTargetState m S bStar pStar qStar) : ℚ) * (Fintype.card UnitP : ℚ) := by
      rw [longPrefix_eval_full P S N Cmod hCmodRespects hCmodNotDead false,
          longPrefix_eval_full P S N Cmod hCmodRespects hCmodNotDead true]
      unfold wordSignedCount
      rw [Int.cast_sum, Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      simp_rw [Fintype.sum_prod_type]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_ite, Int.cast_neg, Int.cast_one,
        Int.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
      have hW : ∀ b : Bool,
          (∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
            if IsShortTargetTerm S b p q ∧ Cmod (wordTargetCtrl m S b p q, shortRedN S N (shortTargetExp S b)) then
              (Fintype.card UnitP : ℚ)
            else 0) =
          ∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
            if IsLiveWordTerm P S b p q ∧
                Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
                  (wordTargetState m S b p q) then (Fintype.card UnitP : ℚ) else 0 := by
        intro b
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        by_cases ht : IsShortTargetTerm S b p q
        · simp only [ht, true_and, hCmodTarget b p q ht]
        · have hNL : ¬ IsLiveWordTerm P S b p q := fun h => ht h.1
          simp [ht, hNL]
      rw [hW false, hW true]
      have hNeg : (∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
          if IsLiveWordTerm P S true p q ∧
              Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
                (wordTargetState m S true p q) then -(Fintype.card UnitP : ℚ) else 0) =
        -(∑ p : ShortSrcIdx S, ∑ q : ShortSnkIdx S,
          if IsLiveWordTerm P S true p q ∧
              Relation.ReflTransGen (WordMove P S) (wordTargetState m S bStar pStar qStar)
                (wordTargetState m S true p q) then (Fintype.card UnitP : ℚ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro q _
        split_ifs <;> simp
      rw [hNeg, ← sub_eq_add_neg]
    rw [hValEq, sub_self] at hDiff
    have hCardPos : 0 < Fintype.card UnitP := by
      have : Nonempty UnitP := ⟨fun a => longUnitOfZMod S N 0 a⟩
      exact Fintype.card_pos
    have hNe : (wordSignedCount P S (wordTargetState m S bStar pStar qStar) : ℚ) * (Fintype.card UnitP : ℚ) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hCount) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hCardPos))
    exact hNe hDiff.symm

/-! ### 1f. Corollaries: Rational `{0, 1}` Witnesses, All-Characteristic Transfer, & Computable Cutoff -/

/-- **COROLLARY 1 (`longPrefix_ratZeroOne_of_charZero_failure`):**
Every separating `OneLongRealization K P S` over ANY field `K` (characteristic `0` OR ANY positive
characteristic `p`, allowing arbitrary singular & rectangular long-arm matrices!) yields an explicit
rational `{0, 1}` separating witness on `oneLongThetaInc m r`! -/
theorem longPrefix_ratZeroOne_of_charZero_failure {K : Type} [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    (R : OneLongRealization K P S) (hSep : R.fullSum false ≠ R.fullSum true) :
    ∃ (N : ℕ) (_ : NeZero N) (Dom : OneLongLeg m r → Type)
      (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
      (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK ℚ Dom (oneLongThetaInc m r e)),
      (∀ l, Fintype.card (Dom l) ≤ longPrefixDimBound m S N) ∧
      (∀ e x, T₀ e x = 0 ∨ T₀ e x = 1) ∧
      (∀ e x, T₁ e x = 0 ∨ T₁ e x = 1) ∧
      (∀ A ∈ P.toPremSet,
        evalSubTNK (oneLongThetaInc m r) T₀ A (boundaryLegs (oneLongThetaInc m r) A) =
          evalSubTNK (oneLongThetaInc m r) T₁ A (boundaryLegs (oneLongThetaInc m r) A)) ∧
      evalFullTNK (oneLongThetaInc m r) T₀ ∅ ≠ evalFullTNK (oneLongThetaInc m r) T₁ ∅ := by
  have hEx : ∃ (b : Bool) (p : ShortSrcIdx S) (q : ShortSnkIdx S),
      IsLiveWordTerm P S b p q ∧ wordSignedCount P S (wordTargetState m S b p q) ≠ 0 := by
    by_contra hZero; push Not at hZero
    exact hSep (oneLong_fullSum_eq_of_zeroSignedCount hZero R)
  rcases hEx with ⟨b, p, q, hLive, hCount⟩
  exact longPrefix_construct_ratTwin P S hFixedShort b p q hLive hCount

/-- **COROLLARY 2 (`longPrefix_charZero_entails_implies_allChar`):**
Characteristic-zero entailment on `oneLongThetaInc m r` (`HyperTNEntailsK K₀`) implies target
equality for EVERY singular/rectangular `OneLongRealization K P S` over EVERY field `K` of ANY
positive characteristic `p`! -/
theorem longPrefix_charZero_entails_implies_allChar
    {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    (hEnt : HyperTNEntailsK K₀ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet))
    (R : OneLongRealization K P S) :
    R.fullSum false = R.fullSum true := by
  by_contra hSep
  rcases longPrefix_ratZeroOne_of_charZero_failure P S hFixedShort R hSep with
    ⟨_, _, Dom, _, _, T₀, T₁, _, _, _, hPremQ, hFullNe⟩
  have hEntQ : HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) :=
    hyperTNEntailsK_of_ringHom (Rat.castHom K₀) hEnt
  exact hFullNe ((hyperTNEntailsK_exactPremSet_iff ℚ _ _).mp hEntQ Dom T₀ T₁ hPremQ)

/-- **Effective Signed-Count / Linear-Representation Cutoff (`oneLongSeparateTheta_effective_cutoff_of_linRep`):**
Given two synchronous binary linear representations of sizes `s₁, s₂` counting world-0 and world-1
live terms over words `w : List Alph` encoding short-pencil shapes `decode w`, if SOME word yields
a nonzero signed difference, then by `binaryFiberCount_diff_bound` (Module #135) a word of length
`≤ s₁ + s₂ - 1` ALREADY separates — producing an explicit bounded rational `{0, 1}` separating twin! -/
theorem oneLongSeparateTheta_effective_cutoff_of_linRep {Alph : Type} {m r s₁ s₂ : ℕ}
    (P : OneLongSeparateTheta m r)
    (decode : List Alph → ShortPencilShape r)
    (hFixed : ∀ w a, P.fixedShort a = true → (decode w).isFixed a = true)
    (init₁ : Fin s₁ → ℚ) (step₁ : Alph → Matrix (Fin s₁) (Fin s₁) ℚ) (final₁ : Fin s₁ → ℚ)
    (init₂ : Fin s₂ → ℚ) (step₂ : Alph → Matrix (Fin s₂) (Fin s₂) ℚ) (final₂ : Fin s₂ → ℚ)
    (hSound : ∀ w : List Alph,
      evalLinRep init₁ step₁ final₁ w ≠ evalLinRep init₂ step₂ final₂ w →
        ∃ (b : Bool) (p : ShortSrcIdx (decode w)) (q : ShortSnkIdx (decode w)),
          IsLiveWordTerm P (decode w) b p q ∧
          wordSignedCount P (decode w) (wordTargetState m (decode w) b p q) ≠ 0)
    (hSep : ∃ w : List Alph, evalLinRep init₁ step₁ final₁ w ≠ evalLinRep init₂ step₂ final₂ w) :
    ∃ w : List Alph, w.length ≤ s₁ + s₂ - 1 ∧
      ∃ (N : ℕ) (_ : NeZero N),
        TwinLE ℚ (oneLongThetaInc m r) P.toPremSet (longPrefixDimBound m (decode w) N) := by
  rcases binaryFiberCount_diff_bound init₁ step₁ final₁ init₂ step₂ final₂ hSep with ⟨w, hwLen, hwNe⟩
  rcases hSound w hwNe with ⟨b, p, q, hLive, hCount⟩
  rcases longPrefix_construct_ratTwin P (decode w) (hFixed w) b p q hLive hCount with
    ⟨N, hNZ, Dom, hFin, hDec, T₀, T₁, hDim, _, _, hPrem, hFull⟩
  exact ⟨w, hwLen, N, hNZ, Dom, hFin, hDec, hDim, T₀, T₁, hPrem, hFull⟩

open Classical in
/-- Uniform char-0 unrestricted cutoff for every separate-hub premise family on `oneLongThetaInc m r`
(maximized over the finite inventory of failing premise sets on `oneLongThetaInc m r`). -/
noncomputable def oneLongUnrestrictedCutoff (m r : ℕ) : ℕ :=
  Finset.univ.sup fun P : Finset (Finset (OneLongSite m r)) =>
    if h : ∃ d : ℕ, TwinLE ℚ (oneLongThetaInc m r) P d then Nat.find h else 0

/-- **HEADLINE THEOREM 1C (`oneLongSeparateTheta_unrestricted_cutoff`):**
For EVERY `m, r : ℕ`, EVERY characteristic-zero field `K`, and EVERY separate-hub premise family
`P : OneLongSeparateTheta m r` (allowing arbitrary singular and rectangular matrices on ALL wires!):
`¬ HyperTNEntailsK K (oneLongThetaInc m r) (exactPremSet _ P.toPremSet)` **IF AND ONLY IF**
there exists a separating `K`-twin of every wire dimension `≤ oneLongUnrestrictedCutoff m r`! -/
theorem oneLongSeparateTheta_unrestricted_cutoff {K : Type} [Field K] [CharZero K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) :
    ¬ HyperTNEntailsK K (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) ↔
      TwinLE K (oneLongThetaInc m r) P.toPremSet (oneLongUnrestrictedCutoff m r) := by
  classical
  constructor
  · intro hNotEntK
    have hEquiv : HyperTNEntailsK K (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) ↔
        HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) :=
      degreeTwo_charZero_entails_equiv
        (oneLongThetaInc_deg_le_two m r)
        (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
          exact oneLongSeparateTheta_toPremSet_conn P A hA)
        (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨A, _, rfl⟩; rfl)
    have hNotEntQ : ¬ HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) :=
      fun hQ => hNotEntK (hEquiv.mpr hQ)
    have hExTwinQ : ∃ d : ℕ, TwinLE ℚ (oneLongThetaInc m r) P.toPremSet d := by
      rw [hyperTNEntailsK_exactPremSet_iff] at hNotEntQ
      push Not at hNotEntQ
      rcases hNotEntQ with ⟨Dom, hFin, hDec, T₁, T₂, hPrem, hFull⟩
      exact ⟨Finset.univ.sup (fun l => @Fintype.card (Dom l) (hFin l)),
        Dom, hFin, hDec, fun l => Finset.le_sup (f := fun l => @Fintype.card (Dom l) (hFin l)) (Finset.mem_univ l),
        T₁, T₂, hPrem, hFull⟩
    rcases Nat.find_spec hExTwinQ with ⟨Dom, hFin, hDec, hDim, T₁, T₂, hPrem, hFull⟩
    have hLeCut : Nat.find hExTwinQ ≤ oneLongUnrestrictedCutoff m r := by
      unfold oneLongUnrestrictedCutoff
      have hSup := Finset.le_sup (f := fun Q : Finset (Finset (OneLongSite m r)) =>
        if h : ∃ d : ℕ, TwinLE ℚ (oneLongThetaInc m r) Q d then Nat.find h else 0)
        (Finset.mem_univ P.toPremSet)
      simpa [hExTwinQ] using hSup
    let φ : ℚ →+* K := Rat.castHom K
    refine ⟨Dom, hFin, hDec, fun l => le_trans (hDim l) hLeCut,
      fun e y => φ (T₁ e y), fun e y => φ (T₂ e y), ?_, ?_⟩
    · intro A hA
      funext x
      rw [← map_evalSubTNK φ, ← map_evalSubTNK φ, hPrem A hA]
    · intro hEq
      apply hFull
      funext x
      apply φ.injective
      unfold evalFullTNK
      rw [map_evalSubTNK φ, map_evalSubTNK φ]
      exact congrFun hEq x
  · exact TwinLE.not_hyperTNEntailsK

end Part1OneLongSeparateTheta


/-! ==========================================================================
## Part 2 — Singular vs. Invertible Separation on 6-Premise `Θ(3, 2, 2)`
========================================================================== -/

section Part2SingularTheta322

/-- Incidence map for `Θ(3, 2, 2)` with paths `H-M-N-K`, `H-B-K`, `H-C-K`:
sites `0 = H (src), 1 = M, 2 = N, 3 = K (snk), 4 = B, 5 = C`;
legs `0 = HM, 1 = MN, 2 = NK, 3 = HB, 4 = BK, 5 = HC, 6 = CK`. -/
def theta322Inc : Fin 6 → Finset (Fin 7)
  | 0 => {0, 3, 5}
  | 1 => {0, 1}
  | 2 => {1, 2}
  | 3 => {2, 4, 6}
  | 4 => {3, 4}
  | 5 => {5, 6}

/-- The 6 separate-hub premises `H, KNBC, KBC, KMNC, KNB, K` from `15c-singular-witness.md`. -/
def theta322SixPrem : Finset (Finset (Fin 6)) :=
  {{0}, {3, 2, 4, 5}, {3, 4, 5}, {3, 1, 2, 5}, {3, 2, 4}, {3}}

private lemma theta322_bd_H : boundaryLegs theta322Inc {0} = {0, 3, 5} := by decide
private lemma theta322_bd_K : boundaryLegs theta322Inc {3} = {2, 4, 6} := by decide
private lemma theta322_bd_KNBC : boundaryLegs theta322Inc {3, 2, 4, 5} = {1, 3, 5} := by decide
private lemma theta322_bd_KBC : boundaryLegs theta322Inc {3, 4, 5} = {2, 3, 5} := by decide
private lemma theta322_bd_KMNC : boundaryLegs theta322Inc {3, 1, 2, 5} = {0, 4, 5} := by decide
private lemma theta322_bd_KNB : boundaryLegs theta322Inc {3, 2, 4} = {1, 3, 6} := by decide

/-- Helper constructors for leg assignments on `theta322Inc` sites. -/
private def t322LegH {Dom : Fin 7 → Type} (a : Dom 0) (b : Dom 3) (c : Dom 5) :
    LegAssign Dom (theta322Inc 0) :=
  fun l => match l with
    | ⟨0, _⟩ => a
    | ⟨3, _⟩ => b
    | ⟨5, _⟩ => c

private def t322LegM {Dom : Fin 7 → Type} (a : Dom 0) (b : Dom 1) :
    LegAssign Dom (theta322Inc 1) :=
  fun l => match l with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b

private def t322LegN {Dom : Fin 7 → Type} (a : Dom 1) (b : Dom 2) :
    LegAssign Dom (theta322Inc 2) :=
  fun l => match l with
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => b

private def t322LegK {Dom : Fin 7 → Type} (a : Dom 2) (b : Dom 4) (c : Dom 6) :
    LegAssign Dom (theta322Inc 3) :=
  fun l => match l with
    | ⟨2, _⟩ => a
    | ⟨4, _⟩ => b
    | ⟨6, _⟩ => c

private def t322LegB {Dom : Fin 7 → Type} (a : Dom 3) (b : Dom 4) :
    LegAssign Dom (theta322Inc 4) :=
  fun l => match l with
    | ⟨3, _⟩ => a
    | ⟨4, _⟩ => b

private def t322LegC {Dom : Fin 7 → Type} (a : Dom 5) (b : Dom 6) :
    LegAssign Dom (theta322Inc 5) :=
  fun l => match l with
    | ⟨5, _⟩ => a
    | ⟨6, _⟩ => b

private lemma evalTheta322_H {K : Type} [Field K] {Dom : Fin 7 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (theta322Inc e))
    (x : LegAssign Dom {0, 3, 5}) :
    evalSubTNK theta322Inc T {0} {0, 3, 5} x =
      T 0 (t322LegH (x ⟨0, by decide⟩) (x ⟨3, by decide⟩) (x ⟨5, by decide⟩)) := by
  unfold evalSubTNK
  have hEmpty : (({0} : Finset (Fin 6)).biUnion theta322Inc) \ {0, 3, 5} = ∅ := by decide
  rw [Finset.sum_eq_single (fun l => absurd (show l.val ∈ ∅ by rw [← hEmpty]; exact l.2) (Finset.notMem_empty _))]
  · rw [Finset.prod_eq_single (⟨0, by decide⟩ : ↥({0} : Finset (Fin 6)))]
    · congr 1; funext ⟨l, hl⟩
      have hl' : l = 0 ∨ l = 3 ∨ l = 5 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases hl' with rfl | rfl | rfl <;> rfl
    · intro e _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp e.2)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hne; exfalso; apply hne; funext l; exact absurd (show l.val ∈ ∅ by rw [← hEmpty]; exact l.2) (Finset.notMem_empty _)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma evalTheta322_K {K : Type} [Field K] {Dom : Fin 7 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (theta322Inc e))
    (x : LegAssign Dom {2, 4, 6}) :
    evalSubTNK theta322Inc T {3} {2, 4, 6} x =
      T 3 (t322LegK (x ⟨2, by decide⟩) (x ⟨4, by decide⟩) (x ⟨6, by decide⟩)) := by
  unfold evalSubTNK
  have hEmpty : (({3} : Finset (Fin 6)).biUnion theta322Inc) \ {2, 4, 6} = ∅ := by decide
  rw [Finset.sum_eq_single (fun l => absurd (show l.val ∈ ∅ by rw [← hEmpty]; exact l.2) (Finset.notMem_empty _))]
  · rw [Finset.prod_eq_single (⟨3, by decide⟩ : ↥({3} : Finset (Fin 6)))]
    · congr 1; funext ⟨l, hl⟩
      have hl' : l = 2 ∨ l = 4 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases hl' with rfl | rfl | rfl <;> rfl
    · intro e _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp e.2)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hne; exfalso; apply hne; funext l; exact absurd (show l.val ∈ ∅ by rw [← hEmpty]; exact l.2) (Finset.notMem_empty _)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma evalTheta322_KNBC {K : Type} [Field K] {Dom : Fin 7 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (theta322Inc e))
    (x : LegAssign Dom {1, 3, 5}) :
    evalSubTNK theta322Inc T {3, 2, 4, 5} {1, 3, 5} x =
      ∑ nk : Dom 2, ∑ bk : Dom 4, ∑ ck : Dom 6,
        T 3 (t322LegK nk bk ck) *
        T 2 (t322LegN (x ⟨1, by decide⟩) nk) *
        T 4 (t322LegB (x ⟨3, by decide⟩) bk) *
        T 5 (t322LegC (x ⟨5, by decide⟩) ck) := by
  unfold evalSubTNK
  let IntS := (({3, 2, 4, 5} : Finset (Fin 6)).biUnion theta322Inc) \ {1, 3, 5}
  have hInt : IntS = {2, 4, 6} := by decide
  let eW : (Dom 2 × Dom 4 × Dom 6) ≃ LegAssign Dom IntS :=
    { toFun := fun ⟨nk, bk, ck⟩ ⟨l, hl⟩ =>
        match l with
        | 2 => nk | 4 => bk | 6 => ck
        | 0 => absurd (hInt ▸ hl) (by decide) | 1 => absurd (hInt ▸ hl) (by decide)
        | 3 => absurd (hInt ▸ hl) (by decide) | 5 => absurd (hInt ▸ hl) (by decide)
      invFun := fun w => (w ⟨2, hInt ▸ by decide⟩, w ⟨4, hInt ▸ by decide⟩, w ⟨6, hInt ▸ by decide⟩)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => funext fun ⟨l, hl⟩ => by
        have hl' : l = 2 ∨ l = 4 ∨ l = 6 := by rw [hInt] at hl; fin_cases l <;> simp at hl ⊢
        rcases hl' with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro nk _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro bk _
  apply Finset.sum_congr rfl; intro ck _
  let eE : Fin 4 ≃ ↥({3, 2, 4, 5} : Finset (Fin 6)) :=
    { toFun := fun i => match i with
        | 0 => ⟨3, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨4, by decide⟩ | 3 => ⟨5, by decide⟩
      invFun := fun ⟨v, hv⟩ => match v, hv with
        | 3, _ => 0 | 2, _ => 1 | 4, _ => 2 | 5, _ => 3
        | 0, hv => absurd hv (by decide) | 1, hv => absurd hv (by decide)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ => by
        have hv' : v = 3 ∨ v = 2 ∨ v = 4 ∨ v = 5 := by fin_cases v <;> simp at hv ⊢
        rcases hv' with rfl | rfl | rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eE, Fin.prod_univ_four]
  dsimp only [eE, Equiv.coe_fn_mk]
  congr 1
  · congr 1
    · congr 1
      · congr 1; funext ⟨l, hl⟩
        have : l = 2 ∨ l = 4 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
        rcases this with rfl | rfl | rfl <;> rfl
      · congr 1; funext ⟨l, hl⟩
        have : l = 1 ∨ l = 2 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
        rcases this with rfl | rfl <;> rfl
    · congr 1; funext ⟨l, hl⟩
      have : l = 3 ∨ l = 4 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases this with rfl | rfl <;> rfl
  · congr 1; funext ⟨l, hl⟩
    have : l = 5 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
    rcases this with rfl | rfl <;> rfl

private lemma evalTheta322_KBC {K : Type} [Field K] {Dom : Fin 7 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (theta322Inc e))
    (x : LegAssign Dom {2, 3, 5}) :
    evalSubTNK theta322Inc T {3, 4, 5} {2, 3, 5} x =
      ∑ bk : Dom 4, ∑ ck : Dom 6,
        T 3 (t322LegK (x ⟨2, by decide⟩) bk ck) *
        T 4 (t322LegB (x ⟨3, by decide⟩) bk) *
        T 5 (t322LegC (x ⟨5, by decide⟩) ck) := by
  unfold evalSubTNK
  let IntS := (({3, 4, 5} : Finset (Fin 6)).biUnion theta322Inc) \ {2, 3, 5}
  have hInt : IntS = {4, 6} := by decide
  let eW : (Dom 4 × Dom 6) ≃ LegAssign Dom IntS :=
    { toFun := fun ⟨bk, ck⟩ ⟨l, hl⟩ =>
        match l with
        | 4 => bk | 6 => ck
        | 0 => absurd (hInt ▸ hl) (by decide) | 1 => absurd (hInt ▸ hl) (by decide)
        | 2 => absurd (hInt ▸ hl) (by decide) | 3 => absurd (hInt ▸ hl) (by decide)
        | 5 => absurd (hInt ▸ hl) (by decide)
      invFun := fun w => (w ⟨4, hInt ▸ by decide⟩, w ⟨6, hInt ▸ by decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => funext fun ⟨l, hl⟩ => by
        have hl' : l = 4 ∨ l = 6 := by rw [hInt] at hl; fin_cases l <;> simp at hl ⊢
        rcases hl' with rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro bk _
  apply Finset.sum_congr rfl; intro ck _
  let eE : Fin 3 ≃ ↥({3, 4, 5} : Finset (Fin 6)) :=
    { toFun := fun i => match i with
        | 0 => ⟨3, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩
      invFun := fun ⟨v, hv⟩ => match v, hv with
        | 3, _ => 0 | 4, _ => 1 | 5, _ => 2
        | 0, hv => absurd hv (by decide) | 1, hv => absurd hv (by decide) | 2, hv => absurd hv (by decide)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ => by
        have hv' : v = 3 ∨ v = 4 ∨ v = 5 := by fin_cases v <;> simp at hv ⊢
        rcases hv' with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eE, Fin.prod_univ_three]
  dsimp only [eE, Equiv.coe_fn_mk]
  congr 1
  · congr 1
    · congr 1; funext ⟨l, hl⟩
      have : l = 2 ∨ l = 4 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases this with rfl | rfl | rfl <;> rfl
    · congr 1; funext ⟨l, hl⟩
      have : l = 3 ∨ l = 4 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases this with rfl | rfl <;> rfl
  · congr 1; funext ⟨l, hl⟩
    have : l = 5 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
    rcases this with rfl | rfl <;> rfl

private lemma evalTheta322_KMNC {K : Type} [Field K] {Dom : Fin 7 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (theta322Inc e))
    (x : LegAssign Dom {0, 4, 5}) :
    evalSubTNK theta322Inc T {3, 1, 2, 5} {0, 4, 5} x =
      ∑ mn : Dom 1, ∑ nk : Dom 2, ∑ ck : Dom 6,
        T 3 (t322LegK nk (x ⟨4, by decide⟩) ck) *
        T 1 (t322LegM (x ⟨0, by decide⟩) mn) *
        T 2 (t322LegN mn nk) *
        T 5 (t322LegC (x ⟨5, by decide⟩) ck) := by
  unfold evalSubTNK
  let IntS := (({3, 1, 2, 5} : Finset (Fin 6)).biUnion theta322Inc) \ {0, 4, 5}
  have hInt : IntS = {1, 2, 6} := by decide
  let eW : (Dom 1 × Dom 2 × Dom 6) ≃ LegAssign Dom IntS :=
    { toFun := fun ⟨mn, nk, ck⟩ ⟨l, hl⟩ =>
        match l with
        | 1 => mn | 2 => nk | 6 => ck
        | 0 => absurd (hInt ▸ hl) (by decide) | 3 => absurd (hInt ▸ hl) (by decide)
        | 4 => absurd (hInt ▸ hl) (by decide) | 5 => absurd (hInt ▸ hl) (by decide)
      invFun := fun w => (w ⟨1, hInt ▸ by decide⟩, w ⟨2, hInt ▸ by decide⟩, w ⟨6, hInt ▸ by decide⟩)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => funext fun ⟨l, hl⟩ => by
        have hl' : l = 1 ∨ l = 2 ∨ l = 6 := by rw [hInt] at hl; fin_cases l <;> simp at hl ⊢
        rcases hl' with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro mn _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro nk _
  apply Finset.sum_congr rfl; intro ck _
  let eE : Fin 4 ≃ ↥({3, 1, 2, 5} : Finset (Fin 6)) :=
    { toFun := fun i => match i with
        | 0 => ⟨3, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨5, by decide⟩
      invFun := fun ⟨v, hv⟩ => match v, hv with
        | 3, _ => 0 | 1, _ => 1 | 2, _ => 2 | 5, _ => 3
        | 0, hv => absurd hv (by decide) | 4, hv => absurd hv (by decide)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ => by
        have hv' : v = 3 ∨ v = 1 ∨ v = 2 ∨ v = 5 := by fin_cases v <;> simp at hv ⊢
        rcases hv' with rfl | rfl | rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eE, Fin.prod_univ_four]
  dsimp only [eE, Equiv.coe_fn_mk]
  congr 1
  · congr 1
    · congr 1
      · congr 1; funext ⟨l, hl⟩
        have : l = 2 ∨ l = 4 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
        rcases this with rfl | rfl | rfl <;> rfl
      · congr 1; funext ⟨l, hl⟩
        have : l = 0 ∨ l = 1 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
        rcases this with rfl | rfl <;> rfl
    · congr 1; funext ⟨l, hl⟩
      have : l = 1 ∨ l = 2 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases this with rfl | rfl <;> rfl
  · congr 1; funext ⟨l, hl⟩
    have : l = 5 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
    rcases this with rfl | rfl <;> rfl

private lemma evalTheta322_KNB {K : Type} [Field K] {Dom : Fin 7 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (theta322Inc e))
    (x : LegAssign Dom {1, 3, 6}) :
    evalSubTNK theta322Inc T {3, 2, 4} {1, 3, 6} x =
      ∑ nk : Dom 2, ∑ bk : Dom 4,
        T 3 (t322LegK nk bk (x ⟨6, by decide⟩)) *
        T 2 (t322LegN (x ⟨1, by decide⟩) nk) *
        T 4 (t322LegB (x ⟨3, by decide⟩) bk) := by
  unfold evalSubTNK
  let IntS := (({3, 2, 4} : Finset (Fin 6)).biUnion theta322Inc) \ {1, 3, 6}
  have hInt : IntS = {2, 4} := by decide
  let eW : (Dom 2 × Dom 4) ≃ LegAssign Dom IntS :=
    { toFun := fun ⟨nk, bk⟩ ⟨l, hl⟩ =>
        match l with
        | 2 => nk | 4 => bk
        | 0 => absurd (hInt ▸ hl) (by decide) | 1 => absurd (hInt ▸ hl) (by decide)
        | 3 => absurd (hInt ▸ hl) (by decide) | 5 => absurd (hInt ▸ hl) (by decide)
        | 6 => absurd (hInt ▸ hl) (by decide)
      invFun := fun w => (w ⟨2, hInt ▸ by decide⟩, w ⟨4, hInt ▸ by decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => funext fun ⟨l, hl⟩ => by
        have hl' : l = 2 ∨ l = 4 := by rw [hInt] at hl; fin_cases l <;> simp at hl ⊢
        rcases hl' with rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro nk _
  apply Finset.sum_congr rfl; intro bk _
  let eE : Fin 3 ≃ ↥({3, 2, 4} : Finset (Fin 6)) :=
    { toFun := fun i => match i with
        | 0 => ⟨3, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨4, by decide⟩
      invFun := fun ⟨v, hv⟩ => match v, hv with
        | 3, _ => 0 | 2, _ => 1 | 4, _ => 2
        | 0, hv => absurd hv (by decide) | 1, hv => absurd hv (by decide) | 5, hv => absurd hv (by decide)
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ => by
        have hv' : v = 3 ∨ v = 2 ∨ v = 4 := by fin_cases v <;> simp at hv ⊢
        rcases hv' with rfl | rfl | rfl <;> rfl }
  rw [← Equiv.prod_comp eE, Fin.prod_univ_three]
  dsimp only [eE, Equiv.coe_fn_mk]
  congr 1
  · congr 1
    · congr 1; funext ⟨l, hl⟩
      have : l = 2 ∨ l = 4 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases this with rfl | rfl | rfl <;> rfl
    · congr 1; funext ⟨l, hl⟩
      have : l = 1 ∨ l = 2 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases this with rfl | rfl <;> rfl
  · congr 1; funext ⟨l, hl⟩
    have : l = 3 ∨ l = 4 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
    rcases this with rfl | rfl <;> rfl

private lemma evalTheta322_full {K : Type} [Field K] {Dom : Fin 7 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensorK K Dom (theta322Inc e)) :
    evalFullTNK theta322Inc T ∅ emptyLegAssign =
      ∑ hm : Dom 0, ∑ mn : Dom 1, ∑ nk : Dom 2, ∑ hb : Dom 3, ∑ bk : Dom 4, ∑ hc : Dom 5, ∑ ck : Dom 6,
        T 0 (t322LegH hm hb hc) * T 1 (t322LegM hm mn) * T 2 (t322LegN mn nk) *
        T 3 (t322LegK nk bk ck) * T 4 (t322LegB hb bk) * T 5 (t322LegC hc ck) := by
  unfold evalFullTNK evalSubTNK
  let All := ((Finset.univ : Finset (Fin 6)).biUnion theta322Inc) \ ∅
  have hAll : All = Finset.univ := by decide
  let eW : (Dom 0 × Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5 × Dom 6) ≃ LegAssign Dom All :=
    { toFun := fun ⟨hm, mn, nk, hb, bk, hc, ck⟩ ⟨l, _⟩ =>
        match l with
        | 0 => hm | 1 => mn | 2 => nk | 3 => hb | 4 => bk | 5 => hc | 6 => ck
      invFun := fun w =>
        (w ⟨0, hAll ▸ Finset.mem_univ _⟩, w ⟨1, hAll ▸ Finset.mem_univ _⟩,
         w ⟨2, hAll ▸ Finset.mem_univ _⟩, w ⟨3, hAll ▸ Finset.mem_univ _⟩,
         w ⟨4, hAll ▸ Finset.mem_univ _⟩, w ⟨5, hAll ▸ Finset.mem_univ _⟩,
         w ⟨6, hAll ▸ Finset.mem_univ _⟩)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun w => funext fun ⟨l, _⟩ => by fin_cases l <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro hm _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro mn _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro nk _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro hb _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro bk _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro hc _
  apply Finset.sum_congr rfl; intro ck _
  let eE : Fin 6 ≃ ↥(Finset.univ : Finset (Fin 6)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := fun e => e.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.prod_comp eE, Fin.prod_univ_six]
  dsimp only [eE, Equiv.coe_fn_mk]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1; funext ⟨l, hl⟩
            have : l = 0 ∨ l = 3 ∨ l = 5 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
            rcases this with rfl | rfl | rfl <;> rfl
          · congr 1; funext ⟨l, hl⟩
            have : l = 0 ∨ l = 1 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
            rcases this with rfl | rfl <;> rfl
        · congr 1; funext ⟨l, hl⟩
          have : l = 1 ∨ l = 2 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
          rcases this with rfl | rfl <;> rfl
      · congr 1; funext ⟨l, hl⟩
        have : l = 2 ∨ l = 4 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
        rcases this with rfl | rfl | rfl <;> rfl
    · congr 1; funext ⟨l, hl⟩
      have : l = 3 ∨ l = 4 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
      rcases this with rfl | rfl <;> rfl
  · congr 1; funext ⟨l, hl⟩
    have : l = 5 ∨ l = 6 := by fin_cases l <;> simp [theta322Inc] at hl ⊢
    rcases this with rfl | rfl <;> rfl

/-- 3-axis Kronecker covector action `(y ᵥ* (A ⊗ B ⊗ C)) (a, b, c)`. -/
private def kron3VecMul {K V₁ V₂ V₃ : Type} [CommSemiring K]
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (y : V₁ → V₂ → V₃ → K) (A : Matrix V₁ V₁ K) (B : Matrix V₂ V₂ K) (C : Matrix V₃ V₃ K) :
    V₁ → V₂ → V₃ → K :=
  fun a b c => ∑ i : V₁, ∑ j : V₂, ∑ k : V₃, y i j k * A i a * B j b * C k c

private lemma kron3VecMul_one {K V₁ V₂ V₃ : Type} [CommSemiring K]
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (y : V₁ → V₂ → V₃ → K) :
    kron3VecMul y 1 1 1 = y := by
  funext a b c; unfold kron3VecMul
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hne; apply Finset.sum_eq_zero; intro k _; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hne; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro k _; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma kron3VecMul_mul {K V₁ V₂ V₃ : Type} [CommSemiring K]
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (y : V₁ → V₂ → V₃ → K)
    (A₁ A₂ : Matrix V₁ V₁ K) (B₁ B₂ : Matrix V₂ V₂ K) (C₁ C₂ : Matrix V₃ V₃ K) :
    kron3VecMul (kron3VecMul y A₁ B₁ C₁) A₂ B₂ C₂ =
      kron3VecMul y (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  funext a b c; unfold kron3VecMul
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  calc (∑ i₂ : V₁, ∑ j₂ : V₂, ∑ k₂ : V₃, ∑ i₁ : V₁, ∑ j₁ : V₂, ∑ k₁ : V₃,
          y i₁ j₁ k₁ * A₁ i₁ i₂ * B₁ j₁ j₂ * C₁ k₁ k₂ * A₂ i₂ a * B₂ j₂ b * C₂ k₂ c)
      = ∑ p : V₁ × V₂ × V₃, ∑ q : V₁ × V₂ × V₃,
          y q.1 q.2.1 q.2.2 * A₁ q.1 p.1 * B₁ q.2.1 p.2.1 * C₁ q.2.2 p.2.2 * A₂ p.1 a * B₂ p.2.1 b * C₂ p.2.2 c := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : V₁ × V₂ × V₃, ∑ p : V₁ × V₂ × V₃,
          y q.1 q.2.1 q.2.2 * A₁ q.1 p.1 * B₁ q.2.1 p.2.1 * C₁ q.2.2 p.2.2 * A₂ p.1 a * B₂ p.2.1 b * C₂ p.2.2 c :=
        Finset.sum_comm
    _ = ∑ i₁ : V₁, ∑ j₁ : V₂, ∑ k₁ : V₃, ∑ i₂ : V₁, ∑ j₂ : V₂, ∑ k₂ : V₃,
          y i₁ j₁ k₁ * (A₁ i₁ i₂ * A₂ i₂ a) * (B₁ j₁ j₂ * B₂ j₂ b) * (C₁ k₁ k₂ * C₂ k₂ c) := by
        simp only [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i₁ _
        apply Finset.sum_congr rfl; intro j₁ _
        apply Finset.sum_congr rfl; intro k₁ _
        apply Finset.sum_congr rfl; intro i₂ _
        apply Finset.sum_congr rfl; intro j₂ _
        apply Finset.sum_congr rfl; intro k₂ _; ring
    _ = ∑ i₁ : V₁, ∑ j₁ : V₂, ∑ k₁ : V₃, ∑ k₂ : V₃, ∑ j₂ : V₂, ∑ i₂ : V₁,
          y i₁ j₁ k₁ * (A₁ i₁ i₂ * A₂ i₂ a) * (B₁ j₁ j₂ * B₂ j₂ b) * (C₁ k₁ k₂ * C₂ k₂ c) := by
        apply Finset.sum_congr rfl; intro i₁ _
        apply Finset.sum_congr rfl; intro j₁ _
        apply Finset.sum_congr rfl; intro k₁ _
        trans (∑ i₂ : V₁, ∑ k₂ : V₃, ∑ j₂ : V₂,
            y i₁ j₁ k₁ * (A₁ i₁ i₂ * A₂ i₂ a) * (B₁ j₁ j₂ * B₂ j₂ b) * (C₁ k₁ k₂ * C₂ k₂ c))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private instance instFintypeTheta322ArmDom (V₁ V₂ V₃ : Type) [Fintype V₁] [Fintype V₂] [Fintype V₃] :
    ∀ l : Fin 7, Fintype (![V₁, V₁, V₁, V₂, V₂, V₃, V₃] l)
  | 0 => inferInstanceAs (Fintype V₁) | 1 => inferInstanceAs (Fintype V₁)
  | 2 => inferInstanceAs (Fintype V₁) | 3 => inferInstanceAs (Fintype V₂)
  | 4 => inferInstanceAs (Fintype V₂) | 5 => inferInstanceAs (Fintype V₃)
  | 6 => inferInstanceAs (Fintype V₃)

private lemma kron3VecMul_dot {K V₁ V₂ V₃ : Type} [CommSemiring K]
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (xF yF : V₁ → V₂ → V₃ → K)
    (M N : Matrix V₁ V₁ K) (B : Matrix V₂ V₂ K) (C : Matrix V₃ V₃ K) :
    (∑ hm : V₁, ∑ mn : V₁, ∑ nk : V₁, ∑ hb : V₂, ∑ bk : V₂, ∑ hc : V₃, ∑ ck : V₃,
      xF hm hb hc * M mn hm * N nk mn * yF nk bk ck * B bk hb * C ck hc) =
    ∑ hm : V₁, ∑ hb : V₂, ∑ hc : V₃,
      xF hm hb hc * kron3VecMul yF (N * M) B C hm hb hc := by
  apply Finset.sum_congr rfl; intro hm _
  simp_rw [kron3VecMul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  let ePerm : (V₁ × V₁ × V₂ × V₂ × V₃ × V₃) ≃ (V₂ × V₃ × V₁ × V₂ × V₃ × V₁) :=
    { toFun := fun ⟨mn, nk, hb, bk, hc, ck⟩ => (hb, hc, nk, bk, ck, mn)
      invFun := fun ⟨hb, hc, nk, bk, ck, mn⟩ => (mn, nk, hb, bk, hc, ck)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  calc (∑ mn : V₁, ∑ nk : V₁, ∑ hb : V₂, ∑ bk : V₂, ∑ hc : V₃, ∑ ck : V₃,
          xF hm hb hc * M mn hm * N nk mn * yF nk bk ck * B bk hb * C ck hc)
      = ∑ p : V₁ × V₁ × V₂ × V₂ × V₃ × V₃,
          xF hm p.2.2.1 p.2.2.2.2.1 * M p.1 hm * N p.2.1 p.1 *
          yF p.2.1 p.2.2.2.1 p.2.2.2.2.2 * B p.2.2.2.1 p.2.2.1 * C p.2.2.2.2.2 p.2.2.2.2.1 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : V₂ × V₃ × V₁ × V₂ × V₃ × V₁,
          xF hm q.1 q.2.1 * (yF q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 *
            (N q.2.2.1 q.2.2.2.2.2 * M q.2.2.2.2.2 hm) * B q.2.2.2.1 q.1 * C q.2.2.2.2.1 q.2.1) := by
        rw [← Equiv.sum_comp ePerm]
        apply Finset.sum_congr rfl; intro ⟨mn, nk, hb, bk, hc, ck⟩ _
        dsimp only [ePerm, Equiv.coe_fn_mk]; ring
    _ = ∑ hb : V₂, ∑ hc : V₃, ∑ nk : V₁, ∑ bk : V₂, ∑ ck : V₃, ∑ mn : V₁,
          xF hm hb hc * (yF nk bk ck * (N nk mn * M mn hm) * B bk hb * C ck hc) := by
        simp only [Fintype.sum_prod_type]

/-- **HEADLINE THEOREM 2A (`theta322_sixPrem_invertible_entails`):**
Over **EVERY** field `K` (characteristic independent!) and in **EVERY** finite arm dimensions
`V₁, V₂, V₃`: any two realizations `T₀, T₁` on `theta322Inc` with invertible arm matrices
`M, N ∈ GL(V₁)`, `B ∈ GL(V₂)`, `C ∈ GL(V₃)` agreeing on all 6 exact-boundary premises in
`theta322SixPrem` MUST agree on the full target contraction! -/
theorem theta322_sixPrem_invertible_entails {K : Type} [Field K]
    {V₁ V₂ V₃ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃]
    (T₀ T₁ : ∀ e : Fin 6, HNTensorK K ![V₁, V₁, V₁, V₂, V₂, V₃, V₃] (theta322Inc e))
    (M₀ M₁ N₀ N₁ : (Matrix V₁ V₁ K)ˣ) (B₀ B₁ : (Matrix V₂ V₂ K)ˣ) (C₀ C₁ : (Matrix V₃ V₃ K)ˣ)
    (hM₀ : ∀ a b : V₁, T₀ 1 (t322LegM a b) = M₀.1 b a)
    (hM₁ : ∀ a b : V₁, T₁ 1 (t322LegM a b) = M₁.1 b a)
    (hN₀ : ∀ a b : V₁, T₀ 2 (t322LegN a b) = N₀.1 b a)
    (hN₁ : ∀ a b : V₁, T₁ 2 (t322LegN a b) = N₁.1 b a)
    (hB₀ : ∀ a b : V₂, T₀ 4 (t322LegB a b) = B₀.1 b a)
    (hB₁ : ∀ a b : V₂, T₁ 4 (t322LegB a b) = B₁.1 b a)
    (hC₀ : ∀ a b : V₃, T₀ 5 (t322LegC a b) = C₀.1 b a)
    (hC₁ : ∀ a b : V₃, T₁ 5 (t322LegC a b) = C₁.1 b a)
    (hPrem : ∀ A ∈ theta322SixPrem,
      evalSubTNK theta322Inc T₀ A (boundaryLegs theta322Inc A) =
        evalSubTNK theta322Inc T₁ A (boundaryLegs theta322Inc A)) :
    evalFullTNK theta322Inc T₀ ∅ = evalFullTNK theta322Inc T₁ ∅ := by
  let x₀ : V₁ → V₂ → V₃ → K := fun a b c => T₀ 0 (t322LegH a b c)
  let x₁ : V₁ → V₂ → V₃ → K := fun a b c => T₁ 0 (t322LegH a b c)
  let y₀ : V₁ → V₂ → V₃ → K := fun a b c => T₀ 3 (t322LegK a b c)
  let y₁ : V₁ → V₂ → V₃ → K := fun a b c => T₁ 3 (t322LegK a b c)
  have hx : x₀ = x₁ := by
    funext a b c
    have hEq := hPrem {0} (by decide)
    let f : LegAssign ![V₁, V₁, V₁, V₂, V₂, V₃, V₃] {0, 3, 5} :=
      fun ⟨l, hl⟩ => match l with
        | 0 => a | 3 => b | 5 => c
        | 1 => absurd hl (by decide) | 2 => absurd hl (by decide)
        | 4 => absurd hl (by decide) | 6 => absurd hl (by decide)
    have h1 := congrFun hEq (castLeg theta322_bd_H.symm f)
    rw [evalSubTNK_congr_set _ _ rfl theta322_bd_H, evalSubTNK_congr_set _ _ rfl theta322_bd_H] at h1
    have hCast : castLeg theta322_bd_H (castLeg theta322_bd_H.symm f) = f := by
      funext ⟨l, hl⟩; rfl
    rw [hCast, evalTheta322_H, evalTheta322_H] at h1
    exact h1
  have hy : y₀ = y₁ := by
    funext a b c
    have hEq := hPrem {3} (by decide)
    let f : LegAssign ![V₁, V₁, V₁, V₂, V₂, V₃, V₃] {2, 4, 6} :=
      fun ⟨l, hl⟩ => match l with
        | 2 => a | 4 => b | 6 => c
        | 0 => absurd hl (by decide) | 1 => absurd hl (by decide)
        | 3 => absurd hl (by decide) | 5 => absurd hl (by decide)
    have h1 := congrFun hEq (castLeg theta322_bd_K.symm f)
    rw [evalSubTNK_congr_set _ _ rfl theta322_bd_K, evalSubTNK_congr_set _ _ rfl theta322_bd_K] at h1
    have hCast : castLeg theta322_bd_K (castLeg theta322_bd_K.symm f) = f := by
      funext ⟨l, hl⟩; rfl
    rw [hCast, evalTheta322_K, evalTheta322_K] at h1
    exact h1
  have hy' : ∀ (a : V₁) (b : V₂) (c : V₃), T₁ 3 (t322LegK a b c) = T₀ 3 (t322LegK a b c) :=
    fun a b c => (congrFun (congrFun (congrFun hy a) b) c).symm
  -- Extract the 4 sink Kronecker equations (`KNBC`, `KBC`, `KMNC`, `KNB`).
  have hKNBC : kron3VecMul y₀ N₀.1 B₀.1 C₀.1 = kron3VecMul y₀ N₁.1 B₁.1 C₁.1 := by
    funext a b c
    have hEq := hPrem {3, 2, 4, 5} (by decide)
    let f : LegAssign ![V₁, V₁, V₁, V₂, V₂, V₃, V₃] {1, 3, 5} :=
      fun ⟨l, hl⟩ => match l with
        | 1 => a | 3 => b | 5 => c
        | 0 => absurd hl (by decide) | 2 => absurd hl (by decide)
        | 4 => absurd hl (by decide) | 6 => absurd hl (by decide)
    have h1 := congrFun hEq (castLeg theta322_bd_KNBC.symm f)
    rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KNBC, evalSubTNK_congr_set _ _ rfl theta322_bd_KNBC] at h1
    have hCast : castLeg theta322_bd_KNBC (castLeg theta322_bd_KNBC.symm f) = f := funext fun _ => rfl
    rw [hCast, evalTheta322_KNBC, evalTheta322_KNBC] at h1
    change (∑ nk : V₁, ∑ bk : V₂, ∑ ck : V₃,
        T₀ 3 (t322LegK nk bk ck) * T₀ 2 (t322LegN a nk) * T₀ 4 (t322LegB b bk) * T₀ 5 (t322LegC c ck)) =
      (∑ nk : V₁, ∑ bk : V₂, ∑ ck : V₃,
        T₁ 3 (t322LegK nk bk ck) * T₁ 2 (t322LegN a nk) * T₁ 4 (t322LegB b bk) * T₁ 5 (t322LegC c ck)) at h1
    simpa only [kron3VecMul, y₀, hy', hN₀, hN₁, hB₀, hB₁, hC₀, hC₁] using h1
  have hKBC : kron3VecMul y₀ 1 B₀.1 C₀.1 = kron3VecMul y₀ 1 B₁.1 C₁.1 := by
    funext a b c
    have hEq := hPrem {3, 4, 5} (by decide)
    let f : LegAssign ![V₁, V₁, V₁, V₂, V₂, V₃, V₃] {2, 3, 5} :=
      fun ⟨l, hl⟩ => match l with
        | 2 => a | 3 => b | 5 => c
        | 0 => absurd hl (by decide) | 1 => absurd hl (by decide)
        | 4 => absurd hl (by decide) | 6 => absurd hl (by decide)
    have h1 := congrFun hEq (castLeg theta322_bd_KBC.symm f)
    rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KBC, evalSubTNK_congr_set _ _ rfl theta322_bd_KBC] at h1
    have hCast : castLeg theta322_bd_KBC (castLeg theta322_bd_KBC.symm f) = f := funext fun _ => rfl
    rw [hCast, evalTheta322_KBC, evalTheta322_KBC] at h1
    have hSum1 : ∀ (B : Matrix V₂ V₂ K) (C : Matrix V₃ V₃ K),
        kron3VecMul y₀ 1 B C a b c = ∑ j : V₂, ∑ k : V₃, y₀ a j k * B j b * C k c := fun B C => by
      unfold kron3VecMul
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro k _; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hSum1, hSum1]
    change (∑ bk : V₂, ∑ ck : V₃,
        T₀ 3 (t322LegK a bk ck) * T₀ 4 (t322LegB b bk) * T₀ 5 (t322LegC c ck)) =
      (∑ bk : V₂, ∑ ck : V₃,
        T₁ 3 (t322LegK a bk ck) * T₁ 4 (t322LegB b bk) * T₁ 5 (t322LegC c ck)) at h1
    simpa only [y₀, hy', hB₀, hB₁, hC₀, hC₁] using h1
  have hKMNC : kron3VecMul y₀ (N₀.1 * M₀.1) 1 C₀.1 = kron3VecMul y₀ (N₁.1 * M₁.1) 1 C₁.1 := by
    funext a b c
    have hEq := hPrem {3, 1, 2, 5} (by decide)
    let f : LegAssign ![V₁, V₁, V₁, V₂, V₂, V₃, V₃] {0, 4, 5} :=
      fun ⟨l, hl⟩ => match l with
        | 0 => a | 4 => b | 5 => c
        | 1 => absurd hl (by decide) | 2 => absurd hl (by decide)
        | 3 => absurd hl (by decide) | 6 => absurd hl (by decide)
    have h1 := congrFun hEq (castLeg theta322_bd_KMNC.symm f)
    rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KMNC, evalSubTNK_congr_set _ _ rfl theta322_bd_KMNC] at h1
    have hCast : castLeg theta322_bd_KMNC (castLeg theta322_bd_KMNC.symm f) = f := funext fun _ => rfl
    rw [hCast, evalTheta322_KMNC, evalTheta322_KMNC] at h1
    have hSum1 : ∀ (N M : Matrix V₁ V₁ K) (C : Matrix V₃ V₃ K),
        kron3VecMul y₀ (N * M) 1 C a b c =
          ∑ mn : V₁, ∑ nk : V₁, ∑ ck : V₃, y₀ nk b ck * M mn a * N nk mn * C ck c := fun N M C => by
      unfold kron3VecMul
      have hDropJ : ∀ nk : V₁,
          (∑ j : V₂, ∑ ck : V₃, y₀ nk j ck * (N * M) nk a * (1 : Matrix V₂ V₂ K) j b * C ck c) =
          ∑ ck : V₃, y₀ nk b ck * (N * M) nk a * C ck c := fun nk => by
        rw [Finset.sum_eq_single b]
        · apply Finset.sum_congr rfl; intro ck _; simp
        · intro j _ hne; apply Finset.sum_eq_zero; intro ck _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hDropJ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      calc (∑ nk : V₁, ∑ ck : V₃, ∑ mn : V₁, y₀ nk b ck * (N nk mn * M mn a) * C ck c)
          = ∑ nk : V₁, ∑ mn : V₁, ∑ ck : V₃, y₀ nk b ck * (N nk mn * M mn a) * C ck c :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ mn : V₁, ∑ nk : V₁, ∑ ck : V₃, y₀ nk b ck * (N nk mn * M mn a) * C ck c :=
            Finset.sum_comm
        _ = ∑ mn : V₁, ∑ nk : V₁, ∑ ck : V₃, y₀ nk b ck * M mn a * N nk mn * C ck c := by
            apply Finset.sum_congr rfl; intro mn _
            apply Finset.sum_congr rfl; intro nk _
            apply Finset.sum_congr rfl; intro ck _; ring
    rw [hSum1, hSum1]
    change (∑ mn : V₁, ∑ nk : V₁, ∑ ck : V₃,
        T₀ 3 (t322LegK nk b ck) * T₀ 1 (t322LegM a mn) * T₀ 2 (t322LegN mn nk) * T₀ 5 (t322LegC c ck)) =
      (∑ mn : V₁, ∑ nk : V₁, ∑ ck : V₃,
        T₁ 3 (t322LegK nk b ck) * T₁ 1 (t322LegM a mn) * T₁ 2 (t322LegN mn nk) * T₁ 5 (t322LegC c ck)) at h1
    simpa only [y₀, hy', hM₀, hM₁, hN₀, hN₁, hC₀, hC₁] using h1
  have hKNB : kron3VecMul y₀ N₀.1 B₀.1 1 = kron3VecMul y₀ N₁.1 B₁.1 1 := by
    funext a b c
    have hEq := hPrem {3, 2, 4} (by decide)
    let f : LegAssign ![V₁, V₁, V₁, V₂, V₂, V₃, V₃] {1, 3, 6} :=
      fun ⟨l, hl⟩ => match l with
        | 1 => a | 3 => b | 6 => c
        | 0 => absurd hl (by decide) | 2 => absurd hl (by decide)
        | 4 => absurd hl (by decide) | 5 => absurd hl (by decide)
    have h1 := congrFun hEq (castLeg theta322_bd_KNB.symm f)
    rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KNB, evalSubTNK_congr_set _ _ rfl theta322_bd_KNB] at h1
    have hCast : castLeg theta322_bd_KNB (castLeg theta322_bd_KNB.symm f) = f := funext fun _ => rfl
    rw [hCast, evalTheta322_KNB, evalTheta322_KNB] at h1
    have hSum1 : ∀ (N : Matrix V₁ V₁ K) (B : Matrix V₂ V₂ K),
        kron3VecMul y₀ N B 1 a b c = ∑ nk : V₁, ∑ bk : V₂, y₀ nk bk c * N nk a * B bk b := fun N B => by
      unfold kron3VecMul
      apply Finset.sum_congr rfl; intro nk _
      apply Finset.sum_congr rfl; intro bk _
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hSum1, hSum1]
    change (∑ nk : V₁, ∑ bk : V₂,
        T₀ 3 (t322LegK nk bk c) * T₀ 2 (t322LegN a nk) * T₀ 4 (t322LegB b bk)) =
      (∑ nk : V₁, ∑ bk : V₂,
        T₁ 3 (t322LegK nk bk c) * T₁ 2 (t322LegN a nk) * T₁ 4 (t322LegB b bk)) at h1
    simpa only [y₀, hy', hN₀, hN₁, hB₀, hB₁] using h1
  -- Four-step stabilizer algebra (no basis change or commutativity needed!).
  let n : (Matrix V₁ V₁ K)ˣ := N₁ * N₀⁻¹
  let h : (Matrix V₁ V₁ K)ˣ := (N₁ * M₁) * (N₀ * M₀)⁻¹
  let b : (Matrix V₂ V₂ K)ˣ := B₁ * B₀⁻¹
  let c : (Matrix V₃ V₃ K)ˣ := C₁ * C₀⁻¹
  have h1 : kron3VecMul y₀ n.1 b.1 c.1 = y₀ := by
    have := congrArg (fun z => kron3VecMul z (N₀⁻¹).1 (B₀⁻¹).1 (C₀⁻¹).1) hKNBC.symm
    rw [kron3VecMul_mul, kron3VecMul_mul, N₀.mul_inv, B₀.mul_inv, C₀.mul_inv, kron3VecMul_one] at this
    exact this
  have h2 : kron3VecMul y₀ 1 b.1 c.1 = y₀ := by
    have := congrArg (fun z => kron3VecMul z 1 (B₀⁻¹).1 (C₀⁻¹).1) hKBC.symm
    rw [kron3VecMul_mul, kron3VecMul_mul, Matrix.one_mul, B₀.mul_inv, C₀.mul_inv, kron3VecMul_one] at this
    exact this
  have h3 : kron3VecMul y₀ h.1 1 c.1 = y₀ := by
    have := congrArg (fun z => kron3VecMul z ((N₀ * M₀)⁻¹).1 1 (C₀⁻¹).1) hKMNC.symm
    rw [kron3VecMul_mul, kron3VecMul_mul, Matrix.one_mul, C₀.mul_inv] at this
    have hMul : (N₀.1 * M₀.1) * ((N₀ * M₀)⁻¹).1 = 1 := (N₀ * M₀).mul_inv
    rw [hMul, kron3VecMul_one] at this
    exact this
  have h4 : kron3VecMul y₀ n.1 b.1 1 = y₀ := by
    have := congrArg (fun z => kron3VecMul z (N₀⁻¹).1 (B₀⁻¹).1 1) hKNB.symm
    rw [kron3VecMul_mul, kron3VecMul_mul, Matrix.one_mul, N₀.mul_inv, B₀.mul_inv, kron3VecMul_one] at this
    exact this
  have h2inv : kron3VecMul y₀ 1 (b⁻¹).1 (c⁻¹).1 = y₀ := by
    have := congrArg (fun z => kron3VecMul z 1 (b⁻¹).1 (c⁻¹).1) h2.symm
    rw [kron3VecMul_mul, Matrix.one_mul, b.mul_inv, c.mul_inv, kron3VecMul_one] at this
    exact this
  have hNfix : kron3VecMul y₀ n.1 1 1 = y₀ := by
    calc kron3VecMul y₀ n.1 1 1
        = kron3VecMul (kron3VecMul y₀ n.1 b.1 c.1) 1 (b⁻¹).1 (c⁻¹).1 := by
          rw [kron3VecMul_mul, Matrix.mul_one, b.mul_inv, c.mul_inv]
      _ = kron3VecMul y₀ 1 (b⁻¹).1 (c⁻¹).1 := by rw [h1]
      _ = y₀ := h2inv
  have hNinvFix : kron3VecMul y₀ (n⁻¹).1 1 1 = y₀ := by
    have := congrArg (fun z => kron3VecMul z (n⁻¹).1 1 1) hNfix.symm
    rw [kron3VecMul_mul, n.mul_inv, Matrix.one_mul, Matrix.one_mul, kron3VecMul_one] at this
    exact this
  have hBfix : kron3VecMul y₀ 1 b.1 1 = y₀ := by
    calc kron3VecMul y₀ 1 b.1 1
        = kron3VecMul (kron3VecMul y₀ n.1 b.1 1) (n⁻¹).1 1 1 := by
          rw [kron3VecMul_mul, n.mul_inv, Matrix.mul_one, Matrix.one_mul]
      _ = kron3VecMul y₀ (n⁻¹).1 1 1 := by rw [h4]
      _ = y₀ := hNinvFix
  have hFullFix : kron3VecMul y₀ h.1 b.1 c.1 = y₀ := by
    calc kron3VecMul y₀ h.1 b.1 c.1
        = kron3VecMul (kron3VecMul y₀ h.1 1 c.1) 1 b.1 1 := by
          rw [kron3VecMul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      _ = kron3VecMul y₀ 1 b.1 1 := by rw [h3]
      _ = y₀ := hBfix
  have hFullCov : kron3VecMul y₀ (N₁.1 * M₁.1) B₁.1 C₁.1 = kron3VecMul y₀ (N₀.1 * M₀.1) B₀.1 C₀.1 := by
    have := congrArg (fun z => kron3VecMul z (N₀.1 * M₀.1) B₀.1 C₀.1) hFullFix
    rw [kron3VecMul_mul] at this
    have hH : h.1 * (N₀.1 * M₀.1) = N₁.1 * M₁.1 :=
      congrArg Units.val (inv_mul_cancel_right (N₁ * M₁) (N₀ * M₀))
    have hB : b.1 * B₀.1 = B₁.1 := congrArg Units.val (inv_mul_cancel_right B₁ B₀)
    have hC : c.1 * C₀.1 = C₁.1 := congrArg Units.val (inv_mul_cancel_right C₁ C₀)
    rw [hH, hB, hC] at this
    exact this
  funext u
  rw [legAssign_empty_eq u, evalTheta322_full, evalTheta322_full]
  change (∑ hm : V₁, ∑ mn : V₁, ∑ nk : V₁, ∑ hb : V₂, ∑ bk : V₂, ∑ hc : V₃, ∑ ck : V₃,
        T₀ 0 (t322LegH hm hb hc) * T₀ 1 (t322LegM hm mn) * T₀ 2 (t322LegN mn nk) *
        T₀ 3 (t322LegK nk bk ck) * T₀ 4 (t322LegB hb bk) * T₀ 5 (t322LegC hc ck)) =
      (∑ hm : V₁, ∑ mn : V₁, ∑ nk : V₁, ∑ hb : V₂, ∑ bk : V₂, ∑ hc : V₃, ∑ ck : V₃,
        T₁ 0 (t322LegH hm hb hc) * T₁ 1 (t322LegM hm mn) * T₁ 2 (t322LegN mn nk) *
        T₁ 3 (t322LegK nk bk ck) * T₁ 4 (t322LegB hb bk) * T₁ 5 (t322LegC hc ck))
  simp_rw [hM₀, hN₀, hB₀, hC₀, hM₁, hN₁, hB₁, hC₁]
  change (∑ hm : V₁, ∑ mn : V₁, ∑ nk : V₁, ∑ hb : V₂, ∑ bk : V₂, ∑ hc : V₃, ∑ ck : V₃,
        x₀ hm hb hc * M₀.1 mn hm * N₀.1 nk mn * y₀ nk bk ck * B₀.1 bk hb * C₀.1 ck hc) =
      (∑ hm : V₁, ∑ mn : V₁, ∑ nk : V₁, ∑ hb : V₂, ∑ bk : V₂, ∑ hc : V₃, ∑ ck : V₃,
        x₁ hm hb hc * M₁.1 mn hm * N₁.1 nk mn * y₁ nk bk ck * B₁.1 bk hb * C₁.1 ck hc)
  rw [kron3VecMul_dot x₀ y₀ M₀.1 N₀.1 B₀.1 C₀.1, kron3VecMul_dot x₁ y₁ M₁.1 N₁.1 B₁.1 C₁.1,
      ← hx, ← hy, hFullCov]

/-- Dimension-1 lower bound on `theta322SixPrem` over EVERY field `K`: no width-1 separating twin! -/
theorem theta322_sixPrem_entails_dim1 (K : Type) [Field K] :
    ¬ TwinLE K theta322Inc theta322SixPrem 1 := by
  rintro ⟨Dom, hFin, hDec, hDim, T₀, T₁, hPrem, hSep⟩
  apply hSep; funext u
  rw [legAssign_empty_eq u, evalTheta322_full, evalTheta322_full]
  by_cases hAll : ∀ l : Fin 7, Nonempty (Dom l)
  · have : ∀ l : Fin 7, Subsingleton (Dom l) := fun l =>
      Fintype.card_le_one_iff_subsingleton.mp (hDim l)
    let d (l : Fin 7) : Dom l := (hAll l).some
    have hSum1 : ∀ {α : Type} [Fintype α] [Subsingleton α] (a₀ : α) (f : α → K),
        (∑ x : α, f x) = f a₀ := fun a₀ f =>
      Finset.sum_eq_single a₀ (fun x _ hne => absurd (Subsingleton.elim x a₀) hne)
        (fun h => absurd (Finset.mem_univ a₀) h)
    have hCL : ∀ {s t : Finset (Fin 7)} (h : s = t) (x : LegAssign Dom s) (l : Fin 7) (hl : l ∈ t),
        castLeg h x ⟨l, hl⟩ = d l := fun _ _ l _ => Subsingleton.elim _ (d l)
    let h0 := T₀ 0 (t322LegH (d 0) (d 3) (d 5)); let h1 := T₁ 0 (t322LegH (d 0) (d 3) (d 5))
    let m0 := T₀ 1 (t322LegM (d 0) (d 1)); let m1 := T₁ 1 (t322LegM (d 0) (d 1))
    let n0 := T₀ 2 (t322LegN (d 1) (d 2)); let n1 := T₁ 2 (t322LegN (d 1) (d 2))
    let k0 := T₀ 3 (t322LegK (d 2) (d 4) (d 6)); let k1 := T₁ 3 (t322LegK (d 2) (d 4) (d 6))
    let b0 := T₀ 4 (t322LegB (d 3) (d 4)); let b1 := T₁ 4 (t322LegB (d 3) (d 4))
    let c0 := T₀ 5 (t322LegC (d 5) (d 6)); let c1 := T₁ 5 (t322LegC (d 5) (d 6))
    have hH : h0 = h1 := by
      have hEq := congrFun (hPrem {0} (by decide)) (fun l => d l.val)
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_H, evalSubTNK_congr_set _ _ rfl theta322_bd_H,
          evalTheta322_H, evalTheta322_H] at hEq
      simpa only [hCL] using hEq
    have hK : k0 = k1 := by
      have hEq := congrFun (hPrem {3} (by decide)) (fun l => d l.val)
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_K, evalSubTNK_congr_set _ _ rfl theta322_bd_K,
          evalTheta322_K, evalTheta322_K] at hEq
      simpa only [hCL] using hEq
    have hKNBC : k0 * n0 * b0 * c0 = k1 * n1 * b1 * c1 := by
      have hEq := congrFun (hPrem {3, 2, 4, 5} (by decide)) (fun l => d l.val)
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KNBC, evalSubTNK_congr_set _ _ rfl theta322_bd_KNBC,
          evalTheta322_KNBC, evalTheta322_KNBC] at hEq
      simpa only [hSum1 (d 2), hSum1 (d 4), hSum1 (d 6), hCL] using hEq
    have hKBC : k0 * b0 * c0 = k1 * b1 * c1 := by
      have hEq := congrFun (hPrem {3, 4, 5} (by decide)) (fun l => d l.val)
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KBC, evalSubTNK_congr_set _ _ rfl theta322_bd_KBC,
          evalTheta322_KBC, evalTheta322_KBC] at hEq
      simpa only [hSum1 (d 4), hSum1 (d 6), hCL] using hEq
    have hKMNC : k0 * m0 * n0 * c0 = k1 * m1 * n1 * c1 := by
      have hEq := congrFun (hPrem {3, 1, 2, 5} (by decide)) (fun l => d l.val)
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KMNC, evalSubTNK_congr_set _ _ rfl theta322_bd_KMNC,
          evalTheta322_KMNC, evalTheta322_KMNC] at hEq
      simpa only [hSum1 (d 1), hSum1 (d 2), hSum1 (d 6), hCL] using hEq
    have hKNB : k0 * n0 * b0 = k1 * n1 * b1 := by
      have hEq := congrFun (hPrem {3, 2, 4} (by decide)) (fun l => d l.val)
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KNB, evalSubTNK_congr_set _ _ rfl theta322_bd_KNB,
          evalTheta322_KNB, evalTheta322_KNB] at hEq
      simpa only [hSum1 (d 2), hSum1 (d 4), hCL] using hEq
    simp only [hSum1 (d 0), hSum1 (d 1), hSum1 (d 2), hSum1 (d 3), hSum1 (d 4), hSum1 (d 5), hSum1 (d 6)]
    change h0 * m0 * n0 * k0 * b0 * c0 = h1 * m1 * n1 * k1 * b1 * c1
    by_cases hk0 : k0 = 0
    · rw [hk0] at hK; rw [hk0, ← hK]; ring
    · by_cases hbc0 : k0 * b0 * c0 = 0
      · have hbc1 : k1 * b1 * c1 = 0 := hKBC.symm.trans hbc0
        have hL : h0 * m0 * n0 * k0 * b0 * c0 = (k0 * b0 * c0) * (h0 * m0 * n0) := by ring
        have hR : h1 * m1 * n1 * k1 * b1 * c1 = (k1 * b1 * c1) * (h1 * m1 * n1) := by ring
        rw [hL, hR, hbc0, hbc1, zero_mul, zero_mul]
      · have hn : n0 = n1 := by
          have h1' : (k0 * b0 * c0) * n0 = (k0 * b0 * c0) * n1 := by
            calc (k0 * b0 * c0) * n0 = k0 * n0 * b0 * c0 := by ring
              _ = k1 * n1 * b1 * c1 := hKNBC
              _ = (k1 * b1 * c1) * n1 := by ring
              _ = (k0 * b0 * c0) * n1 := by rw [← hKBC]
          exact mul_left_cancel₀ hbc0 h1'
        by_cases hn0 : n0 = 0
        · rw [hn0] at hn; rw [hn0, ← hn]; ring
        · have hkn0 : k0 * n0 ≠ 0 := mul_ne_zero hk0 hn0
          have hb : b0 = b1 := by
            have h1' : (k0 * n0) * b0 = (k0 * n0) * b1 := by
              calc (k0 * n0) * b0 = k0 * n0 * b0 := rfl
                _ = k1 * n1 * b1 := hKNB
                _ = (k0 * n0) * b1 := by rw [← hK, ← hn]
            exact mul_left_cancel₀ hkn0 h1'
          calc h0 * m0 * n0 * k0 * b0 * c0
              = (h0 * b0) * (k0 * m0 * n0 * c0) := by ring
            _ = (h1 * b1) * (k1 * m1 * n1 * c1) := by rw [hH, hb, hKMNC]
            _ = h1 * m1 * n1 * k1 * b1 * c1 := by ring
  · push Not at hAll
    rcases hAll with ⟨l, hl⟩
    fin_cases l <;> simp [Finset.univ_eq_empty_iff.mpr hl]

/-- Explicit singular width-2 rational domains for `theta322_sixPrem_singular_twin_two`. -/
private abbrev sing322Dom : Fin 7 → Type
  | 0 => Fin 1 | 1 => Fin 2 | 2 => Fin 2
  | 3 => Fin 1 | 4 => Fin 2 | 5 => Fin 1 | 6 => Fin 2

private instance instFintypeSing322Dom : ∀ l : Fin 7, Fintype (sing322Dom l)
  | 0 => inferInstanceAs (Fintype (Fin 1)) | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype (Fin 2)) | 3 => inferInstanceAs (Fintype (Fin 1))
  | 4 => inferInstanceAs (Fintype (Fin 2)) | 5 => inferInstanceAs (Fintype (Fin 1))
  | 6 => inferInstanceAs (Fintype (Fin 2))

private instance instDecEqSing322Dom : ∀ l : Fin 7, DecidableEq (sing322Dom l)
  | 0 => inferInstanceAs (DecidableEq (Fin 1)) | 1 => inferInstanceAs (DecidableEq (Fin 2))
  | 2 => inferInstanceAs (DecidableEq (Fin 2)) | 3 => inferInstanceAs (DecidableEq (Fin 1))
  | 4 => inferInstanceAs (DecidableEq (Fin 2)) | 5 => inferInstanceAs (DecidableEq (Fin 1))
  | 6 => inferInstanceAs (DecidableEq (Fin 2))

/-- Sink tensor `K` of the singular width-2 witness (`15c-singular-witness.md`). -/
private def sing322K (nk bk ck : Fin 2) : ℚ :=
  match nk, bk, ck with
  | 0, 0, 0 => 1 | 0, 1, 0 => 2 | 0, 0, 1 => 1 | 0, 1, 1 => 1
  | 1, 0, 0 => 2 | 1, 1, 0 => 2 | 1, 0, 1 => 1 | 1, 1, 1 => 2

/-- Rank-1 singular long-arm terminal matrix `N_w` in world `w = 0, 1`. -/
private def sing322N (w : Fin 2) (mn nk : Fin 2) : ℚ :=
  match w, nk, mn with
  | 0, 0, 0 => 1 | 0, 0, 1 => 2 | 0, 1, _ => 0
  | 1, 0, _ => 0 | 1, 1, 0 => (1 : ℚ) / 2 | 1, 1, 1 => 1

/-- Explicit singular width-2 rational realization on `theta322Inc` for world `w = 0, 1`. -/
private def sing322T (w : Fin 2) :
    ∀ e : Fin 6, HNTensorK ℚ sing322Dom (theta322Inc e)
  | 0 => fun _ => 1
  | 1 => fun x => if (x ⟨1, by decide⟩ : Fin 2) = w then 1 else 0
  | 2 => fun x => sing322N w (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
  | 3 => fun x => sing322K (x ⟨2, by decide⟩) (x ⟨4, by decide⟩) (x ⟨6, by decide⟩)
  | 4 => fun x => if (x ⟨4, by decide⟩ : Fin 2) = w then 1 else 0
  | 5 => fun x => if (x ⟨6, by decide⟩ : Fin 2) = w then 1 else 0

/-- **HEADLINE THEOREM 2B (`theta322_sixPrem_singular_twin_two`):**
The 6-premise family `theta322SixPrem` on `Θ(3, 2, 2)` admits an explicit rational singular
width-2 separating twin (`TwinLE ℚ theta322Inc theta322SixPrem 2`) agreeing on all 19 boundary
entries with full targets `1 ≠ 2`! Together with `theta322_sixPrem_invertible_entails`, this
separates invertible-sector entailment from unrestricted entailment on `Θ(3, 2, 2)`. -/
theorem theta322_sixPrem_singular_twin_two :
    TwinLE ℚ theta322Inc theta322SixPrem 2 ∧
    evalFullTNK theta322Inc (sing322T 0) ∅ emptyLegAssign = 1 ∧
    evalFullTNK theta322Inc (sing322T 1) ∅ emptyLegAssign = 2 := by
  have hDim : ∀ l : Fin 7, Fintype.card (sing322Dom l) ≤ 2 := by
    intro l; fin_cases l <;> decide
  have hPrem : ∀ A ∈ theta322SixPrem,
      evalSubTNK theta322Inc (sing322T 0) A (boundaryLegs theta322Inc A) =
        evalSubTNK theta322Inc (sing322T 1) A (boundaryLegs theta322Inc A) := by
    intro A hA
    simp only [theta322SixPrem, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · funext x
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_H, evalSubTNK_congr_set _ _ rfl theta322_bd_H,
          evalTheta322_H, evalTheta322_H]; rfl
    · funext x
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KNBC, evalSubTNK_congr_set _ _ rfl theta322_bd_KNBC,
          evalTheta322_KNBC, evalTheta322_KNBC]
      generalize (castLeg theta322_bd_KNBC x ⟨1, by decide⟩) = mn
      fin_cases mn <;>
        simp [sing322T, sing322N, sing322K, t322LegK, t322LegN, t322LegB, t322LegC, Fin.sum_univ_two]
    · funext x
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KBC, evalSubTNK_congr_set _ _ rfl theta322_bd_KBC,
          evalTheta322_KBC, evalTheta322_KBC]
      generalize (castLeg theta322_bd_KBC x ⟨2, by decide⟩) = nk
      fin_cases nk <;>
        simp [sing322T, sing322K, t322LegK, t322LegB, t322LegC, Fin.sum_univ_two]
    · funext x
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KMNC, evalSubTNK_congr_set _ _ rfl theta322_bd_KMNC,
          evalTheta322_KMNC, evalTheta322_KMNC]
      generalize (castLeg theta322_bd_KMNC x ⟨4, by decide⟩) = bk
      fin_cases bk <;>
        simp [sing322T, sing322N, sing322K, t322LegK, t322LegM, t322LegN, t322LegC, Fin.sum_univ_two]
    · funext x
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_KNB, evalSubTNK_congr_set _ _ rfl theta322_bd_KNB,
          evalTheta322_KNB, evalTheta322_KNB]
      generalize (castLeg theta322_bd_KNB x ⟨1, by decide⟩) = mn
      generalize (castLeg theta322_bd_KNB x ⟨6, by decide⟩) = ck
      fin_cases mn <;> fin_cases ck <;>
        simp [sing322T, sing322N, sing322K, t322LegK, t322LegN, t322LegB, Fin.sum_univ_two]
    · funext x
      rw [evalSubTNK_congr_set _ _ rfl theta322_bd_K, evalSubTNK_congr_set _ _ rfl theta322_bd_K,
          evalTheta322_K, evalTheta322_K]; rfl
  have hF0 : evalFullTNK theta322Inc (sing322T 0) ∅ emptyLegAssign = 1 := by
    rw [evalTheta322_full]
    simp [sing322T, sing322N, sing322K, t322LegM, t322LegN, t322LegK, t322LegB, t322LegC,
      Fin.sum_univ_two]
  have hF1 : evalFullTNK theta322Inc (sing322T 1) ∅ emptyLegAssign = 2 := by
    rw [evalTheta322_full]
    simp [sing322T, sing322N, sing322K, t322LegM, t322LegN, t322LegK, t322LegB, t322LegC,
      Fin.sum_univ_two]
  refine ⟨⟨sing322Dom, inferInstance, inferInstance, hDim, sing322T 0, sing322T 1, hPrem, ?_⟩, hF0, hF1⟩
  intro hEq
  have h12 := congrFun hEq emptyLegAssign
  rw [hF0, hF1] at h12
  norm_num at h12

end Part2SingularTheta322

/-! ==========================================================================
## Part 3 — Prefix / Profinite Encoding Barriers (`15c-prefix-barrier.md`)
========================================================================== -/

section Part3PrefixProfiniteBarriers

/-! ### 3a. Target Cancellation Normal Form (`thetaPrefix_target_cancel`) -/

/-- **Target Cancellation Normal Form (`thetaPrefix_target_cancel`):**
For any ambient group `G`, subgroups `H_D, H_S ≤ G`, and elements `v, d, s : G`, membership in the
normalized separate-hub double coset `(v H_D v⁻¹) (v d⁻¹ s) H_S` is equivalent to nonempty
intersection of the two left cosets `d H_D ∩ s H_S` (independent of the arbitrary target `v`)! -/
theorem thetaPrefix_target_cancel {G : Type*} [Group G]
    (H_D H_S : Subgroup G) (v d s : G) :
    (∃ g ∈ H_D, ∃ h ∈ H_S, v = (v * g * v⁻¹) * (v * d⁻¹ * s) * h) ↔
      ∃ g' ∈ H_D, ∃ h' ∈ H_S, d * g' = s * h' := by
  constructor
  · rintro ⟨g, hg, h, hh, hv⟩
    refine ⟨g⁻¹, H_D.inv_mem hg, h, hh, ?_⟩
    have h1 : v⁻¹ * v = v⁻¹ * ((v * g * v⁻¹) * (v * d⁻¹ * s) * h) := congrArg (v⁻¹ * ·) hv
    have h2 : (1 : G) = g * d⁻¹ * s * h := by simpa [mul_assoc] using h1
    have h3 := congrArg (fun x => d * g⁻¹ * x) h2
    simpa [mul_assoc] using h3
  · rintro ⟨g', hg', h', hh', hEq⟩
    refine ⟨g'⁻¹, H_D.inv_mem hg', h', hh', ?_⟩
    have h1 : d⁻¹ * (d * g') = d⁻¹ * (s * h') := congrArg (d⁻¹ * ·) hEq
    have h2 : g' = d⁻¹ * s * h' := by simpa [mul_assoc] using h1
    calc v = v * g'⁻¹ * g' := by group
      _ = v * g'⁻¹ * (d⁻¹ * s * h') := by rw [h2]
      _ = (v * g'⁻¹ * v⁻¹) * (v * d⁻¹ * s) * h' := by group

/-! ### 3b. Two-Arm Prefix Relation is a Fiber Product Over a Free Group (`twoArm_prefix_fiberProduct`) -/

/-- Embed `Option α` into `FreeGroup α` (`none ↦ 1`, `some a ↦ FreeGroup.of a`). -/
def optFree {α : Type*} : Option α → FreeGroup α
  | none => 1
  | some a => FreeGroup.of a

/-- Bipartite adjacency relation on `Option α ⊕ Option β` induced by `R : Set (Option α × Option β)`,
with basepoint edge joining `inl none` and `inr none`. -/
def BipAdj {α β : Type*} (R : Set (Option α × Option β)) :
    (Option α ⊕ Option β) → (Option α ⊕ Option β) → Prop
  | Sum.inl x, Sum.inr y => (x, y) ∈ R ∨ (x = none ∧ y = none)
  | Sum.inr y, Sum.inl x => (x, y) ∈ R ∨ (x = none ∧ y = none)
  | _, _ => False

/-- Connected component quotient of the pointed bipartite relation `R`. -/
abbrev BipComp {α β : Type*} (R : Set (Option α × Option β)) : Type _ :=
  Quot (BipAdj R)

/-- Basepoint component containing `inl none` (and `inr none`). -/
def bipBase {α β : Type*} (R : Set (Option α × Option β)) : BipComp R :=
  Quot.mk (BipAdj R) (Sum.inl none)

/-- Non-basepoint connected components (free basis of the Goursat quotient `C`). -/
abbrev BipNonBase {α β : Type*} (R : Set (Option α × Option β)) : Type _ :=
  { c : BipComp R // c ≠ bipBase R }

open Classical in
/-- Left component homomorphism `FreeGroup α →* FreeGroup (BipNonBase R)`. -/
noncomputable def bipMapLeft {α β : Type*} (R : Set (Option α × Option β)) :
    FreeGroup α →* FreeGroup (BipNonBase R) :=
  FreeGroup.lift fun a =>
    if h : Quot.mk (BipAdj R) (Sum.inl (some a)) = bipBase R then 1
    else FreeGroup.of ⟨Quot.mk (BipAdj R) (Sum.inl (some a)), h⟩

open Classical in
/-- Right component homomorphism `FreeGroup β →* FreeGroup (BipNonBase R)`. -/
noncomputable def bipMapRight {α β : Type*} (R : Set (Option α × Option β)) :
    FreeGroup β →* FreeGroup (BipNonBase R) :=
  FreeGroup.lift fun b =>
    if h : Quot.mk (BipAdj R) (Sum.inr (some b)) = bipBase R then 1
    else FreeGroup.of ⟨Quot.mk (BipAdj R) (Sum.inr (some b)), h⟩

/-- Subgroup of `FreeGroup α × FreeGroup β` generated by the pointed bipartite pairs `R`. -/
def bipEdgeSubgroup {α β : Type*} (R : Set (Option α × Option β)) :
    Subgroup (FreeGroup α × FreeGroup β) :=
  Subgroup.closure { p | ∃ e ∈ R, p = (optFree e.1, optFree e.2) }

/-- **HEADLINE THEOREM 3A (`twoArm_prefix_fiberProduct`):**
For any pointed bipartite prefix relation `R ⊆ Option α × Option β` whose left/right supports cover
`α` and `β`, the generated subgroup `bipEdgeSubgroup R ≤ FreeGroup α × FreeGroup β` is **EXACTLY**
the fiber product `{(x, y) | bipMapLeft R x = bipMapRight R y}` over the free group
`FreeGroup (BipNonBase R)` on the non-basepoint connected components! -/
theorem twoArm_prefix_fiberProduct {α β : Type*} (R : Set (Option α × Option β))
    (hCovL : ∀ a : α, ∃ y : Option β, (some a, y) ∈ R)
    (hCovR : ∀ b : β, ∃ x : Option α, (x, some b) ∈ R) :
    ∀ p : FreeGroup α × FreeGroup β,
      p ∈ bipEdgeSubgroup R ↔ bipMapLeft R p.1 = bipMapRight R p.2 := by
  classical
  let H := bipEdgeSubgroup R
  have hBaseEq : Quot.mk (BipAdj R) (Sum.inr (none : Option β)) = bipBase R :=
    (Quot.sound (show BipAdj R (Sum.inl none) (Sum.inr none) from Or.inr ⟨rfl, rfl⟩)).symm
  have hMapOptL : ∀ x : Option α,
      bipMapLeft R (optFree x) =
        if h : Quot.mk (BipAdj R) (Sum.inl x) = bipBase R then 1
        else FreeGroup.of ⟨Quot.mk (BipAdj R) (Sum.inl x), h⟩ := by
    intro x; cases x with
    | none => simp [optFree, bipBase]
    | some a => simp [optFree, bipMapLeft]
  have hMapOptR : ∀ y : Option β,
      bipMapRight R (optFree y) =
        if h : Quot.mk (BipAdj R) (Sum.inr y) = bipBase R then 1
        else FreeGroup.of ⟨Quot.mk (BipAdj R) (Sum.inr y), h⟩ := by
    intro y; cases y with
    | none => simp [optFree, hBaseEq]
    | some b => simp [optFree, bipMapRight]
  -- Forward inclusion: every generator lies in the fiber product.
  have hFwd : ∀ p ∈ H, bipMapLeft R p.1 = bipMapRight R p.2 := by
    intro p hp
    refine Subgroup.closure_induction (p := fun q _ => bipMapLeft R q.1 = bipMapRight R q.2)
      ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      rw [hMapOptL x, hMapOptR y]
      have hComp : Quot.mk (BipAdj R) (Sum.inl x) = Quot.mk (BipAdj R) (Sum.inr y) :=
        Quot.sound (Or.inl hxy)
      generalize Quot.mk (BipAdj R) (Sum.inl x) = c₁ at hComp ⊢
      subst hComp; rfl
    · simp
    · intro p₁ p₂ _ _ h1 h2; simp [h1, h2]
    · intro p₁ _ h1; simp [h1]
  -- Backward inclusion: build left/right normal kernels `KL, KR` and section `σ : C →* H`.
  have hProdInv : ∀ (a : FreeGroup α) (b : FreeGroup β), (a, b)⁻¹ = (a⁻¹, b⁻¹) := fun _ _ => rfl
  have hProdMul : ∀ (a₁ a₂ : FreeGroup α) (b₁ b₂ : FreeGroup β), (a₁, b₁) * (a₂, b₂) = (a₁ * a₂, b₁ * b₂) :=
    fun _ _ _ _ => rfl
  have hProjL : ∀ x : FreeGroup α, ∃ y : FreeGroup β, (x, y) ∈ H := by
    intro x
    let S : Subgroup (FreeGroup α) :=
      { carrier := { u | ∃ v, (u, v) ∈ H }
        one_mem' := ⟨1, H.one_mem⟩
        mul_mem' := fun ⟨v₁, h1⟩ ⟨v₂, h2⟩ => ⟨v₁ * v₂, H.mul_mem h1 h2⟩
        inv_mem' := fun ⟨v, h⟩ => ⟨v⁻¹, H.inv_mem h⟩ }
    have hTop : S = ⊤ := by
      rw [eq_top_iff]; intro u hu; clear hu
      induction u using FreeGroup.induction_on with
      | one => exact S.one_mem
      | of a =>
        rcases hCovL a with ⟨y, hy⟩
        exact ⟨optFree y, Subgroup.subset_closure ⟨(some a, y), hy, rfl⟩⟩
      | inv_of a _ =>
        rcases hCovL a with ⟨y, hy⟩
        exact S.inv_mem ⟨optFree y, Subgroup.subset_closure ⟨(some a, y), hy, rfl⟩⟩
      | mul _ _ h1 h2 => exact S.mul_mem h1 h2
    have hx : x ∈ S := hTop ▸ trivial
    exact hx
  have hProjR : ∀ y : FreeGroup β, ∃ x : FreeGroup α, (x, y) ∈ H := by
    intro y
    let S : Subgroup (FreeGroup β) :=
      { carrier := { v | ∃ u, (u, v) ∈ H }
        one_mem' := ⟨1, H.one_mem⟩
        mul_mem' := fun ⟨u₁, h1⟩ ⟨u₂, h2⟩ => ⟨u₁ * u₂, H.mul_mem h1 h2⟩
        inv_mem' := fun ⟨u, h⟩ => ⟨u⁻¹, H.inv_mem h⟩ }
    have hTop : S = ⊤ := by
      rw [eq_top_iff]; intro v hv; clear hv
      induction v using FreeGroup.induction_on with
      | one => exact S.one_mem
      | of b =>
        rcases hCovR b with ⟨x, hx⟩
        exact ⟨optFree x, Subgroup.subset_closure ⟨(x, some b), hx, rfl⟩⟩
      | inv_of b _ =>
        rcases hCovR b with ⟨x, hx⟩
        exact S.inv_mem ⟨optFree x, Subgroup.subset_closure ⟨(x, some b), hx, rfl⟩⟩
      | mul _ _ h1 h2 => exact S.mul_mem h1 h2
    have hy : y ∈ S := hTop ▸ trivial
    exact hy
  let KL : Subgroup (FreeGroup α) :=
    { carrier := { x | (x, (1 : FreeGroup β)) ∈ H }
      one_mem' := H.one_mem
      mul_mem' := fun h1 h2 => by simpa using H.mul_mem h1 h2
      inv_mem' := fun h => by simpa using H.inv_mem h }
  let KR : Subgroup (FreeGroup β) :=
    { carrier := { y | ((1 : FreeGroup α), y) ∈ H }
      one_mem' := H.one_mem
      mul_mem' := fun h1 h2 => by simpa using H.mul_mem h1 h2
      inv_mem' := fun h => by simpa using H.inv_mem h }
  have hKLNorm : KL.Normal :=
    { conj_mem := fun x hx g => by
        rcases hProjL g with ⟨y, hgy⟩
        have hConj : (g, y) * (x, 1) * (g, y)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem hgy hx) (H.inv_mem hgy)
        change (g * x * g⁻¹, (1 : FreeGroup β)) ∈ H
        simpa [hProdMul, hProdInv, mul_assoc] using hConj }
  have hKRNorm : KR.Normal :=
    { conj_mem := fun y hy g => by
        rcases hProjR g with ⟨x, hxg⟩
        have hConj : (x, g) * (1, y) * (x, g)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem hxg hy) (H.inv_mem hxg)
        change ((1 : FreeGroup α), g * y * g⁻¹) ∈ H
        simpa [hProdMul, hProdInv, mul_assoc] using hConj }
  -- Path connectivity in `BipAdj R` lands in `H`!
  let PathInH : (Option α ⊕ Option β) → (Option α ⊕ Option β) → Prop
    | Sum.inl x₁, Sum.inl x₂ => (optFree x₁ * (optFree x₂)⁻¹, (1 : FreeGroup β)) ∈ H
    | Sum.inl x, Sum.inr y => (optFree x, optFree y) ∈ H
    | Sum.inr y, Sum.inl x => (optFree x, optFree y) ∈ H
    | Sum.inr y₁, Sum.inr y₂ => ((1 : FreeGroup α), optFree y₁ * (optFree y₂)⁻¹) ∈ H
  have hPathEqv : ∀ u v : Option α ⊕ Option β,
      Relation.EqvGen (BipAdj R) u v → PathInH u v := by
    intro u v he
    induction he with
    | rel u v h =>
      cases u with
      | inl x =>
        cases v with
        | inl _ => exact False.elim h
        | inr y =>
          rcases h with hR | ⟨rfl, rfl⟩
          · exact Subgroup.subset_closure ⟨(x, y), hR, rfl⟩
          · exact H.one_mem
      | inr y =>
        cases v with
        | inl x =>
          rcases h with hR | ⟨rfl, rfl⟩
          · exact Subgroup.subset_closure ⟨(x, y), hR, rfl⟩
          · exact H.one_mem
        | inr _ => exact False.elim h
    | refl u =>
      cases u with
      | inl x =>
        change (optFree x * (optFree x)⁻¹, (1 : FreeGroup β)) ∈ H
        rw [mul_inv_cancel]; exact H.one_mem
      | inr y =>
        change ((1 : FreeGroup α), optFree y * (optFree y)⁻¹) ∈ H
        rw [mul_inv_cancel]; exact H.one_mem
    | symm u v _ ih =>
      cases u with
      | inl x =>
        cases v with
        | inl x' =>
          have h1 := H.inv_mem ih
          simpa [PathInH, hProdInv] using h1
        | inr y => exact ih
      | inr y =>
        cases v with
        | inl x => exact ih
        | inr y' =>
          have h1 := H.inv_mem ih
          simpa [PathInH, hProdInv] using h1
    | trans u m v _ _ ih1 ih2 =>
      cases u with
      | inl x₁ =>
        cases m with
        | inl x₂ =>
          cases v with
          | inl x₃ =>
            have h1 := H.mul_mem ih1 ih2
            simpa [PathInH, hProdMul, mul_assoc] using h1
          | inr y =>
            have h1 := H.mul_mem ih1 ih2
            simpa [PathInH, hProdMul, mul_assoc] using h1
        | inr y =>
          cases v with
          | inl x₃ =>
            have h1 := H.mul_mem ih1 (H.inv_mem ih2)
            simpa [PathInH, hProdMul, hProdInv] using h1
          | inr y₂ =>
            have hInv : ((1 : FreeGroup α), optFree y₂ * (optFree y)⁻¹) ∈ H := by
              simpa [hProdInv] using H.inv_mem ih2
            have hM := H.mul_mem hInv ih1
            simpa [PathInH, hProdMul, mul_assoc] using hM
      | inr y₁ =>
        cases m with
        | inl x =>
          cases v with
          | inl x₂ =>
            have hInv : (optFree x₂ * (optFree x)⁻¹, (1 : FreeGroup β)) ∈ H := by
              simpa [hProdInv] using H.inv_mem ih2
            have hM := H.mul_mem hInv ih1
            simpa [PathInH, hProdMul, mul_assoc] using hM
          | inr y₂ =>
            -- `ih1 : (x, y₁) ∈ H`, `ih2 : (x, y₂) ∈ H`, so `(x, y₁)⁻¹ * (x, y₂) = (1, y₁⁻¹ * y₂) ∈ H`,
            -- then conjugate by `y₁` using `hKRNorm`!
            have hProd : ((1 : FreeGroup α), (optFree y₁)⁻¹ * optFree y₂) ∈ H := by
              simpa [hProdMul, hProdInv] using H.mul_mem (H.inv_mem ih1) ih2
            have hConj := hKRNorm.conj_mem _ hProd (optFree y₁)
            have hInv := KR.inv_mem hConj
            simpa [PathInH, KR, mul_assoc] using hInv
        | inr y₂ =>
          cases v with
          | inl x =>
            have hM := H.mul_mem ih1 ih2
            simpa [PathInH, hProdMul, mul_assoc] using hM
          | inr y₃ =>
            have hM := H.mul_mem ih1 ih2
            simpa [PathInH, hProdMul, mul_assoc] using hM
  have hCompPath : ∀ u v : Option α ⊕ Option β,
      Quot.mk (BipAdj R) u = Quot.mk (BipAdj R) v → PathInH u v := fun u v h =>
    hPathEqv u v ((Quot.eq).mp h)
  -- Every component `c : BipComp R` meets both `inl` and `inr`.
  have hExL : ∀ c : BipComp R, ∃ x : Option α, Quot.mk (BipAdj R) (Sum.inl x) = c := by
    intro c; refine Quot.inductionOn c fun u => ?_
    cases u with
    | inl x => exact ⟨x, rfl⟩
    | inr y =>
      cases y with
      | none => exact ⟨none, hBaseEq.symm⟩
      | some b =>
        rcases hCovR b with ⟨x, hx⟩
        exact ⟨x, Quot.sound (Or.inl hx)⟩
  have hExR : ∀ c : BipComp R, ∃ y : Option β, Quot.mk (BipAdj R) (Sum.inr y) = c := by
    intro c; refine Quot.inductionOn c fun u => ?_
    cases u with
    | inr y => exact ⟨y, rfl⟩
    | inl x =>
      cases x with
      | none => exact ⟨none, hBaseEq⟩
      | some a =>
        rcases hCovL a with ⟨y, hy⟩
        exact ⟨y, (@Quot.sound _ (BipAdj R) (Sum.inl (some a)) (Sum.inr y) (Or.inl hy)).symm⟩
  let sL (c : BipComp R) : FreeGroup α := optFree (hExL c).choose
  let sR (c : BipComp R) : FreeGroup β := optFree (hExR c).choose
  have hsMem : ∀ c : BipComp R, (sL c, sR c) ∈ H := fun c =>
    hCompPath (Sum.inl (hExL c).choose) (Sum.inr (hExR c).choose)
      ((hExL c).choose_spec.trans (hExR c).choose_spec.symm)
  let σ : FreeGroup (BipNonBase R) →* FreeGroup α × FreeGroup β :=
    FreeGroup.lift fun c => (sL c.1, sR c.1)
  have hσMem : ∀ w : FreeGroup (BipNonBase R), σ w ∈ H := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact H.one_mem
    | of c => simpa [σ] using hsMem c.1
    | inv_of c _ => simpa [σ] using H.inv_mem (hsMem c.1)
    | mul _ _ h1 h2 => rw [map_mul]; exact H.mul_mem h1 h2
  -- Show `x * ((σ (bipMapLeft R x)).1)⁻¹ ∈ KL` and `y * ((σ (bipMapRight R y)).2)⁻¹ ∈ KR`.
  have hLiftL : ∀ x : FreeGroup α, (x * ((σ (bipMapLeft R x)).1)⁻¹, (1 : FreeGroup β)) ∈ H := by
    have hHomEq : QuotientGroup.mk' KL =
        (QuotientGroup.mk' KL).comp ((MonoidHom.fst _ _).comp (σ.comp (bipMapLeft R))) := by
      apply FreeGroup.ext_hom; intro a
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      dsimp only [MonoidHom.fst]
      rw [QuotientGroup.eq]
      change (FreeGroup.of a)⁻¹ * (σ (bipMapLeft R (FreeGroup.of a))).1 ∈ KL
      have hGoal : ∀ u : FreeGroup α, (FreeGroup.of a * u⁻¹, (1 : FreeGroup β)) ∈ H →
          (FreeGroup.of a)⁻¹ * u ∈ KL := fun u hu => by
        have hInv : (u * (FreeGroup.of a)⁻¹, (1 : FreeGroup β)) ∈ H := by
          simpa [hProdInv] using H.inv_mem hu
        have hC := hKLNorm.conj_mem _ hInv (FreeGroup.of a)⁻¹
        simpa [KL, mul_assoc] using hC
      apply hGoal
      unfold bipMapLeft; rw [FreeGroup.lift_apply_of]
      split_ifs with hb
      · rw [map_one]; simp only [Prod.fst_one, inv_one, mul_one]
        have hP := hCompPath (Sum.inl (some a)) (Sum.inl none) hb
        simpa [PathInH, optFree] using hP
      · simp only [σ, FreeGroup.lift_apply_of]
        have hP := hCompPath (Sum.inl (some a)) (Sum.inl (hExL (Quot.mk (BipAdj R) (Sum.inl (some a)))).choose)
          (hExL _).choose_spec.symm
        simpa [PathInH, optFree, sL] using hP
    intro x
    have hx := congrArg (fun f : FreeGroup α →* FreeGroup α ⧸ KL => f x) hHomEq
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hx
    dsimp only [MonoidHom.fst] at hx
    have hMem := QuotientGroup.eq.mp hx
    have hInv := KL.inv_mem hMem
    have hC := hKLNorm.conj_mem _ hInv x
    simpa [KL, mul_assoc] using hC
  have hLiftR : ∀ y : FreeGroup β, ((1 : FreeGroup α), y * ((σ (bipMapRight R y)).2)⁻¹) ∈ H := by
    have hHomEq : QuotientGroup.mk' KR =
        (QuotientGroup.mk' KR).comp ((MonoidHom.snd _ _).comp (σ.comp (bipMapRight R))) := by
      apply FreeGroup.ext_hom; intro b
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      dsimp only [MonoidHom.snd]
      rw [QuotientGroup.eq]
      change (FreeGroup.of b)⁻¹ * (σ (bipMapRight R (FreeGroup.of b))).2 ∈ KR
      have hGoal : ∀ v : FreeGroup β, ((1 : FreeGroup α), FreeGroup.of b * v⁻¹) ∈ H →
          (FreeGroup.of b)⁻¹ * v ∈ KR := fun v hv => by
        have hInv : ((1 : FreeGroup α), v * (FreeGroup.of b)⁻¹) ∈ H := by
          simpa [hProdInv] using H.inv_mem hv
        have hC := hKRNorm.conj_mem _ hInv (FreeGroup.of b)⁻¹
        simpa [KR, mul_assoc] using hC
      apply hGoal
      unfold bipMapRight; rw [FreeGroup.lift_apply_of]
      split_ifs with hb
      · rw [map_one]; simp only [Prod.snd_one, inv_one, mul_one]
        have hP := hCompPath (Sum.inr (some b)) (Sum.inr none) (hb.trans hBaseEq.symm)
        simpa [PathInH, optFree] using hP
      · simp only [σ, FreeGroup.lift_apply_of]
        have hP := hCompPath (Sum.inr (some b)) (Sum.inr (hExR (Quot.mk (BipAdj R) (Sum.inr (some b)))).choose)
          (hExR _).choose_spec.symm
        simpa [PathInH, optFree, sR] using hP
    intro y
    have hy := congrArg (fun f : FreeGroup β →* FreeGroup β ⧸ KR => f y) hHomEq
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hy
    dsimp only [MonoidHom.snd] at hy
    have hMem := QuotientGroup.eq.mp hy
    have hInv := KR.inv_mem hMem
    have hC := hKRNorm.conj_mem _ hInv y
    simpa [KR, mul_assoc] using hC
  intro ⟨x, y⟩
  constructor
  · exact hFwd (x, y)
  · intro hEq
    have h1 := hLiftL x
    have h2 := hLiftR y
    have h3 := hσMem (bipMapLeft R x)
    rw [← hEq] at h2
    have hProd := H.mul_mem (H.mul_mem h1 h2) h3
    simpa [Prod.mul_def, mul_assoc] using hProd

/-! ### 3c. Pair-Surjectivity & Nilpotent / Abelian Quotient Reduction (`pairSurjective_nilpotent_reduction`) -/

/-- Pair-surjectivity of a subgroup `H ≤ ∀ i : Fin r, G i`: every projection of `H` onto a pair of
distinct coordinates `(i, j)` is surjective onto `G i × G j`. -/
def PairSurjective {r : ℕ} {G : Fin r → Type*} [∀ i, Group (G i)]
    (H : Subgroup (∀ i : Fin r, G i)) : Prop :=
  ∀ i j : Fin r, i ≠ j → ∀ (x : G i) (y : G j), ∃ h ∈ H, h i = x ∧ h j = y

/-- Normal product of the `(r - 2)`-th lower central series terms across all `r` arms
(using Mathlib's 0-indexed `lowerCentralSeries`, where `0 ↦ ⊤`, `1 ↦ [G, G]`, `n ↦ γ_{n+1}`). -/
def armLowerCentralProd {r : ℕ} (G : Fin r → Type*) [∀ i, Group (G i)] (k : ℕ) :
    Subgroup (∀ i : Fin r, G i) :=
  Subgroup.pi Set.univ fun i => (⊤ : Subgroup (G i)).lowerCentralSeries k

instance instNormalArmLowerCentralProd {r : ℕ} (G : Fin r → Type*) [∀ i, Group (G i)] (k : ℕ) :
    (armLowerCentralProd G k).Normal :=
  { conj_mem := fun n hn g i hi => by
      have hNorm : ((⊤ : Subgroup (G i)).lowerCentralSeries k).Normal := inferInstance
      exact hNorm.conj_mem (n i) (hn i hi) (g i) }

/-- **Pair-Surjectivity Lower-Central-Series Inclusion (`pairSurjective_lowerCentralSeries_le`):**
For any `r ≥ 2` and any pair-surjective subgroup `H ≤ ∀ i : Fin r, G i`, the normal subgroup
`armLowerCentralProd G (r - 2) = ∏_i γ_{r - 1}(G_i)` is contained in `H`! -/
theorem pairSurjective_lowerCentralSeries_le {r : ℕ} (hr : 2 ≤ r)
    {G : Fin r → Type*} [∀ i, Group (G i)]
    {H : Subgroup (∀ i : Fin r, G i)} (hPS : PairSurjective H) :
    armLowerCentralProd G (r - 2) ≤ H := by
  classical
  -- Step 1: For any `i : Fin r` and nonempty `S ⊆ univ \ {i}`, any element of `γ_{|S|}(G i)` lifts to `H` vanishing on `S`.
  have hLiftSet : ∀ (n : ℕ) (i : Fin r) (S : Finset (Fin r)),
      i ∉ S → S.card = n + 1 →
      ∀ x ∈ (⊤ : Subgroup (G i)).lowerCentralSeries n,
        ∃ h ∈ H, h i = x ∧ ∀ j ∈ S, h j = 1 := by
    intro n; induction n with
    | zero =>
      intro i S hiS hCard x _
      rcases Finset.card_eq_one.mp hCard with ⟨j₀, rfl⟩
      have hij : i ≠ j₀ := fun h => hiS (h ▸ Finset.mem_singleton_self j₀)
      rcases hPS i j₀ hij x 1 with ⟨h, hhH, hhi, hhj⟩
      exact ⟨h, hhH, hhi, fun j hj => (Finset.mem_singleton.mp hj) ▸ hhj⟩
    | succ n ih =>
      intro i S hiS hCard x hx
      have hNE : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hNE with ⟨j₀, hj₀S⟩
      let S' := S.erase j₀
      have hiS' : i ∉ S' := fun h => hiS (Finset.mem_of_mem_erase h)
      have hCard' : S'.card = n + 1 := by rw [Finset.card_erase_of_mem hj₀S, hCard]; omega
      have hij₀ : i ≠ j₀ := fun h => hiS (h ▸ hj₀S)
      let L : Subgroup (G i) :=
        { carrier := { z | ∃ h ∈ H, h i = z ∧ ∀ j ∈ S, h j = 1 }
          one_mem' := ⟨1, H.one_mem, rfl, fun _ _ => rfl⟩
          mul_mem' := fun ⟨h₁, hH₁, hi₁, hS₁⟩ ⟨h₂, hH₂, hi₂, hS₂⟩ =>
            ⟨h₁ * h₂, H.mul_mem hH₁ hH₂, by simp [hi₁, hi₂],
              fun j hj => by simp [hS₁ j hj, hS₂ j hj]⟩
          inv_mem' := fun ⟨h, hH, hi, hS⟩ =>
            ⟨h⁻¹, H.inv_mem hH, by simp [hi], fun j hj => by simp [hS j hj]⟩ }
      have hSub : (⊤ : Subgroup (G i)).lowerCentralSeries (n + 1) ≤ L := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def, Subgroup.closure_le]
        rintro _ ⟨a, ha, b, _, rfl⟩
        rcases ih i S' hiS' hCard' a ha with ⟨h₁, hH₁, hi₁, hS'₁⟩
        rcases hPS i j₀ hij₀ b 1 with ⟨h₂, hH₂, hi₂, hj₂⟩
        refine ⟨⁅h₁, h₂⁆,
          H.mul_mem (H.mul_mem (H.mul_mem hH₁ hH₂) (H.inv_mem hH₁)) (H.inv_mem hH₂), ?_, ?_⟩
        · change h₁ i * h₂ i * (h₁ i)⁻¹ * (h₂ i)⁻¹ = a * b * a⁻¹ * b⁻¹
          rw [hi₁, hi₂]
        · intro j hj
          change h₁ j * h₂ j * (h₁ j)⁻¹ * (h₂ j)⁻¹ = 1
          by_cases hjj₀ : j = j₀
          · subst hjj₀; rw [hj₂]; group
          · rw [hS'₁ j (Finset.mem_erase.mpr ⟨hjj₀, hj⟩)]; group
      exact hSub hx
  -- Step 2: Taking `S = univ.erase i` (card `r - 1`), every single-coordinate element `mulSingle i x` lies in `H`!
  have hSingle : ∀ (i : Fin r) (x : G i),
      x ∈ (⊤ : Subgroup (G i)).lowerCentralSeries (r - 2) →
      Pi.mulSingle i x ∈ H := by
    intro i x hx
    let S := (Finset.univ : Finset (Fin r)).erase i
    have hCard : S.card = (r - 2) + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    rcases hLiftSet (r - 2) i S (Finset.notMem_erase i _) hCard x hx with ⟨h, hhH, hhi, hS⟩
    have hEq : h = Pi.mulSingle i x := by
      funext j
      by_cases hji : j = i
      · subst hji; rw [Pi.mulSingle_eq_same]; exact hhi
      · rw [Pi.mulSingle_eq_of_ne hji]
        exact hS j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    rwa [← hEq]
  -- Step 3: Any `g ∈ armLowerCentralProd G (r - 2)` is the ordered fold of `Pi.mulSingle i (g i) ∈ H`!
  intro g hg
  have hListProd : ∀ (l : List (Fin r)),
      (l.foldr (fun i acc => Pi.mulSingle (M := G) i (g i) * acc) 1) ∈ H := by
    intro l; induction l with
    | nil => exact H.one_mem
    | cons a l ih => exact H.mul_mem (hSingle a (g a) (hg a trivial)) ih
  have hEqG : g = (List.finRange r).foldr (fun i acc => Pi.mulSingle (M := G) i (g i) * acc) 1 := by
    funext j
    have hAt : ∀ (l : List (Fin r)), l.Nodup →
        (l.foldr (fun i acc => Pi.mulSingle (M := G) i (g i) * acc) 1) j =
          if j ∈ l then g j else 1 := by
      intro l hnd; induction l with
      | nil => simp [List.foldr]
      | cons a l ih =>
        rcases List.nodup_cons.mp hnd with ⟨haNot, hnd'⟩
        simp only [List.foldr, Pi.mul_apply, ih hnd', List.mem_cons]
        by_cases hja : j = a
        · subst hja; simp [haNot]
        · simp [hja]
    rw [hAt (List.finRange r) (List.nodup_finRange r)]
    simp only [List.mem_finRange, ↓reduceIte]
  rw [hEqG]
  exact hListProd (List.finRange r)

/-- The quotient `(∀ i : Fin r, G i) ⧸ armLowerCentralProd G k` has `k`-th lower central series `⊥`
(i.e. is nilpotent of class `≤ k`). -/
lemma armLowerCentralProd_quot_lowerCentralSeries_eq_bot {r : ℕ}
    (G : Fin r → Type*) [∀ i, Group (G i)] (k : ℕ) :
    (⊤ : Subgroup ((∀ i : Fin r, G i) ⧸ armLowerCentralProd G k)).lowerCentralSeries k = ⊥ := by
  let N := armLowerCentralProd G k
  let π := QuotientGroup.mk' N
  have hMap : ∀ n : ℕ,
      (⊤ : Subgroup ((∀ i : Fin r, G i) ⧸ N)).lowerCentralSeries n =
        ((⊤ : Subgroup (∀ i : Fin r, G i)).lowerCentralSeries n).map π := by
    intro n; induction n with
    | zero =>
      simp only [Subgroup.lowerCentralSeries_zero]
      exact (Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)).symm
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ, ih,
          ← Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N),
          Subgroup.map_commutator]
  have hTopLe : ∀ n : ℕ, (⊤ : Subgroup (∀ i : Fin r, G i)).lowerCentralSeries n ≤ armLowerCentralProd G n := by
    intro n; induction n with
    | zero => intro g _ i _; trivial
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨a, ha, b, _, rfl⟩ i _
      have hai : a i ∈ (⊤ : Subgroup (G i)).lowerCentralSeries n := ih ha i trivial
      change ⁅a i, b i⁆ ∈ (⊤ : Subgroup (G i)).lowerCentralSeries (n + 1)
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
      exact Subgroup.subset_closure ⟨a i, hai, b i, trivial, rfl⟩
  rw [hMap k, eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  have hxN : x ∈ N := hTopLe k hx
  exact (QuotientGroup.eq_one_iff x).mpr hxN

/-- Profinite double-coset separability predicate on a group `Q` (known to hold for ALL finitely
generated nilpotent groups, and proved unconditionally below for abelian quotients!). -/
def ProfinitelyDoubleCosetSeparable (Q : Type*) [Group Q] : Prop :=
  ∀ (G H : Subgroup Q), G.FG → H.FG → ∀ u v : Q,
    (∀ g ∈ G, ∀ h ∈ H, v ≠ g * u * h) →
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (φ : Q →* F),
      ∀ g ∈ G, ∀ h ∈ H, φ v ≠ φ g * φ u * φ h

/-- Coordinate-embedding homomorphism `G i →* (∀ j, G j)` via `Pi.mulSingle`. -/
private def piMulSingleHom {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]
    (i : ι) : G i →* (∀ j, G j) where
  toFun := Pi.mulSingle i
  map_one' := funext fun j => by by_cases h : j = i <;> simp [h]
  map_mul' x y := funext fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- Any finite group image `φ : (∀ i : Fin r, G i) →* F` refines to a finite arm-product quotient
`ψ i : G i →* F` (`15c-prefix-barrier.md` §1)! -/
lemma finiteQuotient_refines_armProduct {r : ℕ} {G : Fin r → Type*} [∀ i, Group (G i)]
    {F : Type} [Group F] (φ : (∀ i : Fin r, G i) →* F)
    (H_D H_S : Subgroup (∀ i : Fin r, G i)) (u v : ∀ i : Fin r, G i)
    (hSep : ∀ g ∈ H_D, ∀ h ∈ H_S, φ v ≠ φ g * φ u * φ h) :
    let ψ : ∀ i : Fin r, G i →* F := fun i => φ.comp (piMulSingleHom G i)
    let Ψ : (∀ i : Fin r, G i) →* (Fin r → F) :=
      MonoidHom.pi fun i => (ψ i).comp (Pi.evalMonoidHom G i)
    ∀ g ∈ H_D, ∀ h ∈ H_S, Ψ v ≠ Ψ g * Ψ u * Ψ h := by
  classical
  intro ψ Ψ g hg h hh hEq
  apply hSep g hg h hh
  have hFactor : ∀ x : ∀ i : Fin r, G i,
      φ x = (List.finRange r).foldr (fun i acc => Ψ x i * acc) 1 := by
    intro x
    have hProd : ∀ l : List (Fin r),
        φ (l.foldr (fun i acc => Pi.mulSingle (M := G) i (x i) * acc) 1) =
        l.foldr (fun i acc => Ψ x i * acc) 1 := by
      intro l; induction l with
      | nil => simp [List.foldr]
      | cons i l ih => simp only [List.foldr, map_mul, ih]; rfl
    rw [← hProd (List.finRange r)]
    congr 1
    funext j
    have hAt : ∀ l : List (Fin r), l.Nodup →
        (l.foldr (fun i acc => Pi.mulSingle (M := G) i (x i) * acc) 1) j =
          if j ∈ l then x j else 1 := by
      intro l hnd; induction l with
      | nil => simp [List.foldr]
      | cons i l ih =>
        rcases List.nodup_cons.mp hnd with ⟨hiNot, hnd'⟩
        simp only [List.foldr, Pi.mul_apply, ih hnd', List.mem_cons]
        by_cases hji : j = i
        · subst hji; simp [hiNot]
        · simp [hji]
    rw [hAt (List.finRange r) (List.nodup_finRange r)]
    simp [List.mem_finRange]
  rw [hFactor v, ← map_mul, ← map_mul, hFactor (g * u * h), map_mul, map_mul, hEq]

/-- **HEADLINE THEOREM 3B (`pairSurjective_nilpotent_reduction`):**
For `r ≥ 2` arms `G : Fin r → Type*`, if EITHER `H_S` or `H_D` is `PairSurjective`, then:
1. The normal subgroup `N := armLowerCentralProd G (r - 2)` is contained in that side, and the
   quotient `Q := (∀ i, G i) ⧸ N` is nilpotent of class `≤ r - 2`;
2. Coset intersection `d H_D ∩ s H_S ≠ ∅` in `∀ i, G i` is **equivalent** to coset intersection in
   the nilpotent quotient `Q`;
3. Whenever `Q` is `ProfinitelyDoubleCosetSeparable` (e.g. finitely generated nilpotent!),
   non-intersection of `d H_D` and `s H_S` is **equivalent** to separation in a finite arm-product
   quotient `ψ i : G i →* Q_i`! -/
theorem pairSurjective_nilpotent_reduction {r : ℕ} (hr : 2 ≤ r)
    {G : Fin r → Type*} [∀ i, Group (G i)]
    (H_D H_S : Subgroup (∀ i : Fin r, G i)) (d s : ∀ i : Fin r, G i)
    (hPS : PairSurjective H_S ∨ PairSurjective H_D) :
    let N := armLowerCentralProd G (r - 2)
    let π := QuotientGroup.mk' N
    (⊤ : Subgroup ((∀ i : Fin r, G i) ⧸ N)).lowerCentralSeries (r - 2) = ⊥ ∧
    ((∃ g ∈ H_D, ∃ h ∈ H_S, d * g = s * h) ↔
      ∃ g ∈ H_D, ∃ h ∈ H_S, π (d * g) = π (s * h)) ∧
    (H_D.FG → H_S.FG → ProfinitelyDoubleCosetSeparable ((∀ i : Fin r, G i) ⧸ N) →
      ((¬ ∃ g ∈ H_D, ∃ h ∈ H_S, d * g = s * h) ↔
        ∃ (Q : Fin r → Type) (_ : ∀ i, Group (Q i)) (_ : ∀ i, Finite (Q i))
          (ψ : ∀ i : Fin r, G i →* Q i),
          let Ψ : (∀ i : Fin r, G i) →* (∀ i, Q i) :=
            MonoidHom.pi fun i => (ψ i).comp (Pi.evalMonoidHom G i)
          ∀ g ∈ H_D, ∀ h ∈ H_S, Ψ (d * g) ≠ Ψ (s * h))) := by
  intro N π
  have hNle : N ≤ H_S ∨ N ≤ H_D :=
    hPS.imp (pairSurjective_lowerCentralSeries_le hr) (pairSurjective_lowerCentralSeries_le hr)
  have hMeetIff : (∃ g ∈ H_D, ∃ h ∈ H_S, d * g = s * h) ↔
      ∃ g ∈ H_D, ∃ h ∈ H_S, π (d * g) = π (s * h) := by
    constructor
    · rintro ⟨g, hg, h, hh, hEq⟩; exact ⟨g, hg, h, hh, congrArg π hEq⟩
    · rintro ⟨g, hg, h, hh, hEq⟩
      have hDiff : (s * h)⁻¹ * (d * g) ∈ N := QuotientGroup.eq.mp hEq.symm
      rcases hNle with hNS | hND
      · refine ⟨g, hg, h * ((s * h)⁻¹ * (d * g)), H_S.mul_mem hh (hNS hDiff), ?_⟩
        group
      · have hDiff' : (d * g)⁻¹ * (s * h) ∈ N := by simpa [mul_assoc] using N.inv_mem hDiff
        refine ⟨g * ((d * g)⁻¹ * (s * h)), H_D.mul_mem hg (hND hDiff'), h, hh, ?_⟩
        group
  refine ⟨armLowerCentralProd_quot_lowerCentralSeries_eq_bot G (r - 2), hMeetIff, ?_⟩
  intro hFG_D hFG_S hSepQ
  constructor
  · intro hNoMeet
    have hNoQ : ∀ q₁ ∈ H_D.map π, ∀ q₂ ∈ H_S.map π, π (d⁻¹ * s) ≠ q₁ * (1 : _ ⧸ N) * q₂ := by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ hEq
      apply hNoMeet
      rw [hMeetIff]
      refine ⟨g, hg, h⁻¹, H_S.inv_mem hh, ?_⟩
      simp only [map_mul, map_inv, mul_one] at hEq ⊢
      have h1 := congrArg (fun x => π d * x * (π h)⁻¹) hEq
      simpa [mul_assoc] using h1.symm
    have hMapFG_D : (H_D.map π).FG :=
      (Subgroup.fg_iff_submonoid_fg _).mpr (Submonoid.FG.map ((Subgroup.fg_iff_submonoid_fg _).mp hFG_D) π)
    have hMapFG_S : (H_S.map π).FG :=
      (Subgroup.fg_iff_submonoid_fg _).mpr (Submonoid.FG.map ((Subgroup.fg_iff_submonoid_fg _).mp hFG_S) π)
    rcases hSepQ (H_D.map π) (H_S.map π) hMapFG_D hMapFG_S 1 (π (d⁻¹ * s)) hNoQ with
      ⟨F, hGF, hFinF, φ, hφ⟩
    let φP : (∀ i : Fin r, G i) →* F := φ.comp π
    have hφP : ∀ g ∈ H_D, ∀ h ∈ H_S, φP (d⁻¹ * s) ≠ φP g * φP 1 * φP h :=
      fun g hg h hh => hφ (π g) ⟨g, hg, rfl⟩ (π h) ⟨h, hh, rfl⟩
    have hArm := finiteQuotient_refines_armProduct φP H_D H_S 1 (d⁻¹ * s) hφP
    refine ⟨fun _ => F, fun _ => hGF, fun _ => hFinF, fun i => φP.comp (piMulSingleHom G i), ?_⟩
    intro Ψ g hg h hh hEq
    apply hArm g hg h⁻¹ (H_S.inv_mem hh)
    simp only [map_mul, map_inv, map_one, mul_one] at hEq ⊢
    have h1 := congrArg (fun x => (Ψ d)⁻¹ * x * (Ψ h)⁻¹) hEq.symm
    simpa [mul_assoc] using h1
  · rintro ⟨Q, _, _, ψ, hSep⟩ ⟨g, hg, h, hh, hEq⟩
    exact hSep g hg h hh (congrArg _ hEq)

/-- **UNCONDITIONAL 3-Arm Pair-Surjective Abelian Reduction (`threeArm_pairSurjective_abelian_reduction`):**
For ANY characteristic-zero field `K` and ANY 3-arm `SeparateThetaProblem` (`P.numArms = 3`) whose
`HSubgroup s₀` or `GSubgroup t₀` is `PairSurjective`:
an invertible-arm separating twin over `K` exists **IF AND ONLY IF** `P.vElem` does NOT lie in the
double coset `P.GSubgroup t₀ * {P.uElem s₀ t₀} * P.HSubgroup s₀` (with ZERO external assumptions —
proved unconditionally via the abelian quotient `(∀ a, F_a) ⧸ [P, P] ≃ ℤ^n` and
`exists_modulus_separating_subgroup`)! -/
theorem threeArm_pairSurjective_abelian_reduction {K : Type} [Field K] [CharZero K]
    (P : SeparateThetaProblem) (h3 : P.numArms = 3)
    {s₀ t₀ : ∀ a : Fin P.numArms, Fin (P.armLen a + 1)}
    (hs₀ : s₀ ∈ P.srcPrems) (ht₀ : t₀ ∈ P.snkPrems)
    (hPS : PairSurjective (P.HSubgroup s₀) ∨ PairSurjective (P.GSubgroup t₀)) :
    InvertibleArmTwin K P ↔
      ∀ g ∈ P.GSubgroup t₀, ∀ h ∈ P.HSubgroup s₀, P.vElem ≠ g * P.uElem s₀ t₀ * h := by
  classical
  rw [separateTheta_inv_twin_iff_finiteDoubleCoset P hs₀ ht₀]
  constructor
  · rintro ⟨Q, _, _, ψ, hSep⟩ g hg h hh hEq
    apply hSep g hg h hh
    have h1 := congrArg (MonoidHom.pi fun a => (ψ a).comp (Pi.evalMonoidHom _ a)) hEq
    simpa [map_mul] using h1
  · intro hNotIn
    have hr : 2 ≤ P.numArms := by omega
    have hSub2 : P.numArms - 2 = 1 := by omega
    let N := armLowerCentralProd P.ArmFreeGroup (P.numArms - 2)
    have hNle : N ≤ P.HSubgroup s₀ ∨ N ≤ P.GSubgroup t₀ :=
      hPS.imp (pairSurjective_lowerCentralSeries_le hr) (pairSurjective_lowerCentralSeries_le hr)
    -- Abelianize `P.ArmProdGroup` into `Fin n → ℤ`!
    let ι := Σ a : Fin P.numArms, P.NonTrivClass a
    have : ∀ a : Fin P.numArms, Finite (P.CutClass a) := fun a =>
      Finite.of_surjective (Quot.mk (P.cutRel a)) Quot.exists_rep
    have : Fintype ι := Fintype.ofFinite ι
    let n : ℕ := Fintype.card ι
    let eIdx : ι ≃ Fin n := Fintype.equivFin ι
    let abArm (a : Fin P.numArms) : P.ArmFreeGroup a →* Multiplicative (Fin n → ℤ) :=
      FreeGroup.lift fun q => Multiplicative.ofAdd (Pi.single (eIdx ⟨a, q⟩) (1 : ℤ))
    let abProd : P.ArmProdGroup →* Multiplicative (Fin n → ℤ) :=
      { toFun := fun x => ∏ a : Fin P.numArms, abArm a (x a)
        map_one' := by simp
        map_mul' := fun x y => by simp [map_mul, Finset.prod_mul_distrib] }
    let abAdd (x : P.ArmProdGroup) : Fin n → ℤ := Multiplicative.toAdd (abProd x)
    have habMul : ∀ x y, abAdd (x * y) = abAdd x + abAdd y := fun x y => by
      dsimp only [abAdd]; rw [map_mul]; rfl
    have habInv : ∀ x, abAdd x⁻¹ = -abAdd x := fun x => by
      dsimp only [abAdd]; rw [map_inv]; rfl
    have habOne : abAdd 1 = 0 := by simp [abAdd]
    -- Show `abProd.ker ≤ N` (since `P.numArms - 2 = 1`, `N = ∏_a commutator (ArmFreeGroup a)`!).
    have hKerLeN : abProd.ker ≤ N := by
      intro x hx
      have hQuotComm : IsMulCommutative (P.ArmProdGroup ⧸ N) := by
        rw [← Subgroup.lowerCentralSeries_one_eq_bot_iff, ← hSub2]
        exact armLowerCentralProd_quot_lowerCentralSeries_eq_bot P.ArmFreeGroup (P.numArms - 2)
      let : CommGroup (P.ArmProdGroup ⧸ N) :=
        { (inferInstance : Group (P.ArmProdGroup ⧸ N)) with mul_comm := hQuotComm.is_comm.comm }
      let π := QuotientGroup.mk' N
      let invAb : Multiplicative (Fin n → ℤ) →* (P.ArmProdGroup ⧸ N) :=
        { toFun := fun v => ∏ k : Fin n,
            (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^ (Multiplicative.toAdd v k)
          map_one' := by simp
          map_mul' := fun v₁ v₂ => by
            have hComm : ∀ a b : P.ArmProdGroup ⧸ N, a * b = b * a := mul_comm'
            have hStep : ∀ s : Finset (Fin n),
                (∏ k ∈ s, (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^
                  (Multiplicative.toAdd (v₁ * v₂) k)) =
                (∏ k ∈ s, (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^
                  (Multiplicative.toAdd v₁ k)) *
                (∏ k ∈ s, (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^
                  (Multiplicative.toAdd v₂ k)) := by
              intro s; induction s using Finset.induction_on with
              | empty => simp
              | @insert k s hk ih =>
                rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.prod_insert hk, ih]
                have hZ : (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^
                    (Multiplicative.toAdd (v₁ * v₂) k) =
                    (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^ (Multiplicative.toAdd v₁ k) *
                    (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^ (Multiplicative.toAdd v₂ k) := by
                  rw [← zpow_add]; rfl
                rw [hZ]
                set A := (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^ (Multiplicative.toAdd v₁ k)
                set B := (π (Pi.mulSingle (eIdx.symm k).1 (FreeGroup.of (eIdx.symm k).2))) ^ (Multiplicative.toAdd v₂ k)
                set P₁ := ∏ j ∈ s, (π (Pi.mulSingle (eIdx.symm j).1 (FreeGroup.of (eIdx.symm j).2))) ^ (Multiplicative.toAdd v₁ j)
                set P₂ := ∏ j ∈ s, (π (Pi.mulSingle (eIdx.symm j).1 (FreeGroup.of (eIdx.symm j).2))) ^ (Multiplicative.toAdd v₂ j)
                calc (A * B) * (P₁ * P₂) = A * (B * P₁) * P₂ := by simp only [mul_assoc]
                  _ = A * (P₁ * B) * P₂ := by rw [hComm B P₁]
                  _ = (A * P₁) * (B * P₂) := by simp only [mul_assoc]
            exact hStep Finset.univ }
      have hCompEq : invAb.comp abProd = π := by
        -- Check on each arm `a` via `FreeGroup.ext_hom`!
        have hSingleArm : ∀ (a : Fin P.numArms) (w : P.ArmFreeGroup a),
            invAb (abProd (Pi.mulSingle a w)) = π (Pi.mulSingle a w) := by
          intro a
          have hHom : (invAb.comp (abProd.comp (piMulSingleHom P.ArmFreeGroup a))) =
              π.comp (piMulSingleHom P.ArmFreeGroup a) := by
            apply FreeGroup.ext_hom; intro q
            simp only [MonoidHom.comp_apply, piMulSingleHom, MonoidHom.coe_mk, OneHom.coe_mk]
            have habS : abProd (Pi.mulSingle a (FreeGroup.of q)) =
                Multiplicative.ofAdd (Pi.single (eIdx ⟨a, q⟩) (1 : ℤ)) := by
              dsimp only [abProd, MonoidHom.coe_mk, OneHom.coe_mk]
              rw [Finset.prod_eq_single a]
              · simp [abArm]
              · intro b _ hne; simp [Pi.mulSingle_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ a) h
            rw [habS]
            dsimp only [invAb, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [Finset.prod_eq_single (eIdx ⟨a, q⟩)]
            · simp only [toAdd_ofAdd, Pi.single_eq_same, zpow_one]
              have hGen : ∀ s : ι, s = ⟨a, q⟩ →
                  π (Pi.mulSingle s.1 (FreeGroup.of s.2)) = π (Pi.mulSingle a (FreeGroup.of q)) := by
                rintro _ rfl; rfl
              exact hGen _ (eIdx.symm_apply_apply ⟨a, q⟩)
            · intro k _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          intro w; exact congrArg (fun f : P.ArmFreeGroup a →* _ => f w) hHom
        apply MonoidHom.ext; intro y
        have hDecompL : ∀ l : List (Fin P.numArms),
            (invAb.comp abProd) (l.foldr (fun a acc => Pi.mulSingle (M := P.ArmFreeGroup) a (y a) * acc) 1) =
            π (l.foldr (fun a acc => Pi.mulSingle (M := P.ArmFreeGroup) a (y a) * acc) 1) := by
          intro l; induction l with
          | nil => simp [List.foldr]
          | cons a l ih =>
            simp only [List.foldr, map_mul, MonoidHom.comp_apply] at ih ⊢
            rw [hSingleArm a (y a), ih]
        have hEqList : y = (List.finRange P.numArms).foldr
            (fun a acc => Pi.mulSingle (M := P.ArmFreeGroup) a (y a) * acc) 1 := by
          funext a
          have hAt : ∀ l : List (Fin P.numArms), l.Nodup →
              (l.foldr (fun b acc => Pi.mulSingle (M := P.ArmFreeGroup) b (y b) * acc) 1) a =
                if a ∈ l then y a else 1 := by
            intro l hnd; induction l with
            | nil => simp [List.foldr]
            | cons b l ih =>
              rcases List.nodup_cons.mp hnd with ⟨hb, hnd'⟩
              simp only [List.foldr, Pi.mul_apply, ih hnd', List.mem_cons]
              by_cases hab : a = b
              · subst hab; simp [hb]
              · simp [hab]
          rw [hAt _ (List.nodup_finRange P.numArms)]; simp [List.mem_finRange]
        rw [hEqList]; exact hDecompL (List.finRange P.numArms)
      have h1 : π x = 1 := by
        rw [← hCompEq, MonoidHom.comp_apply, hx, map_one]
      exact (QuotientGroup.eq_one_iff x).mp h1
    -- Define the additive lattice `L = abAdd(GSubgroup t₀) + abAdd(HSubgroup s₀) ≤ Fin n → ℤ`.
    let L : AddSubgroup (Fin n → ℤ) :=
      { carrier := { z | ∃ g ∈ P.GSubgroup t₀, ∃ h ∈ P.HSubgroup s₀, z = abAdd g + abAdd h }
        zero_mem' := ⟨1, (P.GSubgroup t₀).one_mem, 1, (P.HSubgroup s₀).one_mem, by simp [habOne]⟩
        add_mem' := by
          rintro _ _ ⟨g₁, hg₁, h₁, hh₁, rfl⟩ ⟨g₂, hg₂, h₂, hh₂, rfl⟩
          exact ⟨g₁ * g₂, (P.GSubgroup t₀).mul_mem hg₁ hg₂, h₁ * h₂, (P.HSubgroup s₀).mul_mem hh₁ hh₂,
            by rw [habMul, habMul]; abel⟩
        neg_mem' := by
          rintro _ ⟨g, hg, h, hh, rfl⟩
          exact ⟨g⁻¹, (P.GSubgroup t₀).inv_mem hg, h⁻¹, (P.HSubgroup s₀).inv_mem hh,
            by rw [habInv, habInv]; abel⟩ }
    let d₀ : Fin n → ℤ := abAdd P.vElem - abAdd (P.uElem s₀ t₀)
    have hd₀NotL : d₀ ∉ L := by
      rintro ⟨g, hg, h, hh, hdEq⟩
      have hKer : (g * P.uElem s₀ t₀ * h)⁻¹ * P.vElem ∈ abProd.ker := by
        change abProd ((g * P.uElem s₀ t₀ * h)⁻¹ * P.vElem) = 1
        apply Multiplicative.toAdd.injective
        change abAdd ((g * P.uElem s₀ t₀ * h)⁻¹ * P.vElem) = 0
        rw [habMul, habInv, habMul, habMul]
        have h1 : abAdd g + abAdd h = abAdd P.vElem - abAdd (P.uElem s₀ t₀) := hdEq.symm
        calc -(abAdd g + abAdd (P.uElem s₀ t₀) + abAdd h) + abAdd P.vElem
            = (abAdd P.vElem - abAdd (P.uElem s₀ t₀)) - (abAdd g + abAdd h) := by abel
          _ = 0 := by rw [h1, sub_self]
      have hMemN : (g * P.uElem s₀ t₀ * h)⁻¹ * P.vElem ∈ N := hKerLeN hKer
      rcases hNle with hNH | hNG
      · apply hNotIn g hg (h * ((g * P.uElem s₀ t₀ * h)⁻¹ * P.vElem))
          ((P.HSubgroup s₀).mul_mem hh (hNH hMemN))
        group
      · have hConjN : P.vElem * (g * P.uElem s₀ t₀ * h)⁻¹ ∈ N := by
          have hNorm : N.Normal := inferInstance
          have := hNorm.conj_mem _ hMemN (g * P.uElem s₀ t₀ * h)
          simpa [mul_assoc] using this
        apply hNotIn ((P.vElem * (g * P.uElem s₀ t₀ * h)⁻¹) * g)
          ((P.GSubgroup t₀).mul_mem (hNG hConjN) hg) h hh
        group
    rcases exists_modulus_separating_subgroup L {d₀}
      (fun d hd => (Finset.mem_singleton.mp hd) ▸ hd₀NotL) with ⟨M, hMpos, hMsep⟩
    have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
    let redM : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin n → ZMod M) :=
      AddMonoidHom.toMultiplicative
        { toFun := fun v k => (v k : ZMod M)
          map_zero' := by funext k; simp
          map_add' := fun x y => by funext k; simp }
    let φF : P.ArmProdGroup →* Multiplicative (Fin n → ZMod M) := redM.comp abProd
    have hφSep : ∀ g ∈ P.GSubgroup t₀, ∀ h ∈ P.HSubgroup s₀,
        φF P.vElem ≠ φF g * φF (P.uElem s₀ t₀) * φF h := by
      intro g hg h hh hEq
      apply hMsep d₀ (Finset.mem_singleton_self d₀) (abAdd g + abAdd h) ⟨g, hg, h, hh, rfl⟩
      intro k
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
      have hAddEq := congrFun (congrArg Multiplicative.toAdd hEq) k
      have hEq1 : (d₀ k - (abAdd g + abAdd h) k : ℤ) =
          abAdd P.vElem k - (abAdd g k + abAdd (P.uElem s₀ t₀) k + abAdd h k) := by
        change abAdd P.vElem k - abAdd (P.uElem s₀ t₀) k - (abAdd g k + abAdd h k) = _; ring
      rw [hEq1, Int.cast_sub, Int.cast_add, Int.cast_add]
      exact sub_eq_zero.mpr (by simpa [φF, redM, abAdd] using hAddEq)
    have hArm := finiteQuotient_refines_armProduct φF (P.GSubgroup t₀) (P.HSubgroup s₀)
      (P.uElem s₀ t₀) P.vElem hφSep
    exact ⟨fun _ => Multiplicative (Fin n → ZMod M), fun _ => inferInstance, fun _ => inferInstance,
      fun a => φF.comp (piMulSingleHom P.ArmFreeGroup a), hArm⟩

/-! ### 3d. Three-Arm Multiplication-Table Encoding Retains Exactly `Q_ab` (`threeArm_mulTable_abelianization`) -/

/-- Non-identity elements of a group `Q` (free basis of each arm in the multiplication-table encoding). -/
abbrev NonOne (Q : Type*) [One Q] : Type _ := { a : Q // a ≠ 1 }

/-- Cut free group on an arm labeled by `Q` (with identity at cut `1`). -/
abbrev MulTableArm (Q : Type*) [One Q] : Type _ := FreeGroup (NonOne Q)

/-- Three-arm cut product `∏_{i : Fin 3} FreeGroup (NonOne Q)`. -/
abbrev MulTableProd (Q : Type*) [One Q] : Type _ := Fin 3 → MulTableArm Q

open Classical in
/-- Cut symbol `qOf a ∈ MulTableArm Q` (`1 ↦ 1`, `a ≠ 1 ↦ FreeGroup.of ⟨a, h⟩`). -/
noncomputable def mulTableSym {Q : Type*} [One Q] (a : Q) : MulTableArm Q :=
  if h : a = 1 then 1 else FreeGroup.of ⟨a, h⟩

open Classical in
/-- Multiplication-table subgroup `tableSubgroup Q ≤ MulTableProd Q` generated by all triples
`![mulTableSym a, mulTableSym b, mulTableSym (a * b)]` for `a, b : Q`. -/
def tableSubgroup (Q : Type*) [Group Q] : Subgroup (MulTableProd Q) :=
  Subgroup.closure { p | ∃ a b : Q, p = ![mulTableSym a, mulTableSym b, mulTableSym (a * b)] }

/-- `tableSubgroup Q` is `PairSurjective` on all 3 arm pairs. -/
lemma tableSubgroup_pairSurjective (Q : Type*) [Group Q] :
    PairSurjective (tableSubgroup Q) := by
  classical
  let H := tableSubgroup Q
  have hGen : ∀ a b : Q, (![mulTableSym a, mulTableSym b, mulTableSym (a * b)] : MulTableProd Q) ∈ H :=
    fun a b => Subgroup.subset_closure ⟨a, b, rfl⟩
  have hPairGen : ∀ (i j : Fin 3), i ≠ j →
      (∀ x : MulTableArm Q, ∃ h ∈ H, h i = x ∧ h j = 1) ∧
      (∀ y : MulTableArm Q, ∃ h ∈ H, h i = 1 ∧ h j = y) := by
    have hOneSide : ∀ (i j : Fin 3), i ≠ j → ∀ x : MulTableArm Q, ∃ h ∈ H, h i = x ∧ h j = 1 := by
      intro i j hij x
      let S : Subgroup (MulTableArm Q) :=
        { carrier := { u | ∃ h ∈ H, h i = u ∧ h j = 1 }
          one_mem' := ⟨1, H.one_mem, rfl, rfl⟩
          mul_mem' := fun ⟨h₁, hh₁, hi₁, hj₁⟩ ⟨h₂, hh₂, hi₂, hj₂⟩ =>
            ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, by simp [hi₁, hi₂], by simp [hj₁, hj₂]⟩
          inv_mem' := fun ⟨h, hh, hi, hj⟩ =>
            ⟨h⁻¹, H.inv_mem hh, by simp [hi], by simp [hj]⟩ }
      have hTop : S = ⊤ := by
        rw [eq_top_iff]; intro u hu; clear hu
        induction u using FreeGroup.induction_on with
        | one => exact S.one_mem
        | of a =>
          have ha : mulTableSym a.1 = FreeGroup.of a := by simp [mulTableSym, a.2]
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact ⟨![mulTableSym a.1, mulTableSym 1, mulTableSym (a.1 * 1)], hGen a.1 1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact ⟨![mulTableSym a.1, mulTableSym a.1⁻¹, mulTableSym (a.1 * a.1⁻¹)], hGen a.1 a.1⁻¹,
              by simp [ha], by simp [mulTableSym]⟩
          · exact ⟨![mulTableSym 1, mulTableSym a.1, mulTableSym (1 * a.1)], hGen 1 a.1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact absurd rfl hij
          · exact ⟨![mulTableSym a.1⁻¹, mulTableSym a.1, mulTableSym (a.1⁻¹ * a.1)], hGen a.1⁻¹ a.1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact ⟨![mulTableSym 1, mulTableSym a.1, mulTableSym (1 * a.1)], hGen 1 a.1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact ⟨![mulTableSym a.1, mulTableSym 1, mulTableSym (a.1 * 1)], hGen a.1 1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact absurd rfl hij
        | inv_of a _ =>
          have ha : mulTableSym a.1 = FreeGroup.of a := by simp [mulTableSym, a.2]
          apply S.inv_mem
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact ⟨![mulTableSym a.1, mulTableSym 1, mulTableSym (a.1 * 1)], hGen a.1 1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact ⟨![mulTableSym a.1, mulTableSym a.1⁻¹, mulTableSym (a.1 * a.1⁻¹)], hGen a.1 a.1⁻¹,
              by simp [ha], by simp [mulTableSym]⟩
          · exact ⟨![mulTableSym 1, mulTableSym a.1, mulTableSym (1 * a.1)], hGen 1 a.1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact absurd rfl hij
          · exact ⟨![mulTableSym a.1⁻¹, mulTableSym a.1, mulTableSym (a.1⁻¹ * a.1)], hGen a.1⁻¹ a.1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact ⟨![mulTableSym 1, mulTableSym a.1, mulTableSym (1 * a.1)], hGen 1 a.1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact ⟨![mulTableSym a.1, mulTableSym 1, mulTableSym (a.1 * 1)], hGen a.1 1,
              by simp [ha], by simp [mulTableSym]⟩
          · exact absurd rfl hij
        | mul _ _ h1 h2 => exact S.mul_mem h1 h2
      have hx : x ∈ S := hTop ▸ trivial
      exact hx
    intro i j hij
    exact ⟨hOneSide i j hij, fun y => by
      rcases hOneSide j i hij.symm y with ⟨h, hh, hj, hi⟩
      exact ⟨h, hh, hi, hj⟩⟩
  intro i j hij x y
  rcases (hPairGen i j hij).1 x with ⟨h₁, hh₁, hi₁, hj₁⟩
  rcases (hPairGen i j hij).2 y with ⟨h₂, hh₂, hi₂, hj₂⟩
  exact ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, by simp [hi₁, hi₂], by simp [hj₁, hj₂]⟩

/-- `commutator (MulTableProd Q) ≤ tableSubgroup Q`. -/
lemma commutator_le_tableSubgroup (Q : Type*) [Group Q] :
    commutator (MulTableProd Q) ≤ tableSubgroup Q := by
  have hArm := pairSurjective_lowerCentralSeries_le (r := 3) (by omega) (tableSubgroup_pairSurjective Q)
  intro x hx
  apply hArm
  have hStep : commutator (MulTableProd Q) ≤ armLowerCentralProd (fun _ : Fin 3 => MulTableArm Q) 1 := by
    rw [← Subgroup.top_lowerCentralSeries_one, Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, _, b, _, rfl⟩ i _
    change ⁅a i, b i⁆ ∈ (⊤ : Subgroup (MulTableArm Q)).lowerCentralSeries 1
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨a i, trivial, b i, trivial, rfl⟩
  exact hStep hx

/-- `tableSubgroup Q` is normal in `MulTableProd Q`. -/
instance tableSubgroup_normal (Q : Type*) [Group Q] : (tableSubgroup Q).Normal :=
  { conj_mem := fun h hh g => by
      have hc : g * h * g⁻¹ * h⁻¹ ∈ tableSubgroup Q :=
        commutator_le_tableSubgroup Q (Subgroup.subset_closure ⟨g, trivial, h, trivial, rfl⟩)
      have hm := (tableSubgroup Q).mul_mem hc hh
      simpa [mul_assoc] using hm }

/-- **HEADLINE THEOREM 3C (`threeArm_mulTable_abelianization`):**
For **EVERY** group `Q`:
1. `tableSubgroup Q` is `PairSurjective` on all 3 arm pairs, hence contains
   `commutator (MulTableProd Q)` and is NORMAL in `MulTableProd Q`;
2. The quotient `MulTableProd Q ⧸ tableSubgroup Q` is isomorphic to **`Group.Abelianization Q`**! -/
theorem threeArm_mulTable_abelianization (Q : Type*) [Group Q] :
    PairSurjective (tableSubgroup Q) ∧
    (tableSubgroup Q).Normal ∧
    Nonempty ((MulTableProd Q ⧸ tableSubgroup Q) ≃* Group.Abelianization Q) := by
  classical
  let H := tableSubgroup Q
  have hGen : ∀ a b : Q, (![mulTableSym a, mulTableSym b, mulTableSym (a * b)] : MulTableProd Q) ∈ H :=
    fun a b => Subgroup.subset_closure ⟨a, b, rfl⟩
  have hPS : PairSurjective H := tableSubgroup_pairSurjective Q
  have hCommLe : commutator (MulTableProd Q) ≤ H := commutator_le_tableSubgroup Q
  have hNorm : H.Normal := tableSubgroup_normal Q
  have hQuotComm : IsMulCommutative (MulTableProd Q ⧸ H) := by
    rw [← Subgroup.lowerCentralSeries_one_eq_bot_iff, Subgroup.top_lowerCentralSeries_one, eq_bot_iff]
    intro q hq
    have hMap : commutator (MulTableProd Q ⧸ H) = (commutator (MulTableProd Q)).map (QuotientGroup.mk' H) := by
      rw [← Subgroup.top_lowerCentralSeries_one, Subgroup.lowerCentralSeries_succ,
          Subgroup.lowerCentralSeries_zero,
          ← Subgroup.map_top_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H),
          ← Subgroup.map_commutator]
      rfl
    rw [hMap] at hq
    rcases hq with ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr (hCommLe hx)
  let : CommGroup (MulTableProd Q ⧸ H) :=
    { (inferInstance : Group (MulTableProd Q ⧸ H)) with mul_comm := hQuotComm.is_comm.comm }
  -- 3. Construct mutually inverse group homomorphisms between `MulTableProd Q ⧸ H` and `Group.Abelianization Q`!
  let Φ₀ : MulTableArm Q →* Group.Abelianization Q :=
    FreeGroup.lift fun a => (Group.Abelianization.of a.1)⁻¹
  let Φ₂ : MulTableArm Q →* Group.Abelianization Q :=
    FreeGroup.lift fun a => Group.Abelianization.of a.1
  have hΦ₀ : ∀ a : Q, Φ₀ (mulTableSym a) = (Group.Abelianization.of a)⁻¹ := fun a => by
    by_cases h : a = 1
    · subst h; simp [mulTableSym]
    · simp [mulTableSym, h, Φ₀]
  have hΦ₂ : ∀ a : Q, Φ₂ (mulTableSym a) = Group.Abelianization.of a := fun a => by
    by_cases h : a = 1
    · subst h; simp [mulTableSym]
    · simp [mulTableSym, h, Φ₂]
  let Φ : MulTableProd Q →* Group.Abelianization Q :=
    { toFun := fun x => Φ₀ (x 0) * Φ₀ (x 1) * Φ₂ (x 2)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Pi.mul_apply, map_mul]
        -- Commutative group arithmetic
        ac_rfl }
  have hHleKer : H ≤ Φ.ker := by
    dsimp only [H, tableSubgroup]
    rw [Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change Φ ![mulTableSym a, mulTableSym b, mulTableSym (a * b)] = 1
    simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hΦ₀, hΦ₂, map_mul]
    calc (Group.Abelianization.of a)⁻¹ * (Group.Abelianization.of b)⁻¹ *
          (Group.Abelianization.of a * Group.Abelianization.of b)
        = ((Group.Abelianization.of a)⁻¹ * Group.Abelianization.of a) *
          ((Group.Abelianization.of b)⁻¹ * Group.Abelianization.of b) := by ac_rfl
      _ = 1 := by simp
  let Φbar : (MulTableProd Q ⧸ H) →* Group.Abelianization Q :=
    QuotientGroup.lift H Φ hHleKer
  let π := QuotientGroup.mk' H
  have hSym0 : ∀ a : Q, π ![mulTableSym a, 1, 1] = (π ![1, 1, mulTableSym a])⁻¹ := fun a => by
    have hMem : (![mulTableSym a, 1, mulTableSym a] : MulTableProd Q) ∈ H := by
      simpa [mulTableSym] using hGen a 1
    have hEq1 : π ![mulTableSym a, 1, mulTableSym a] = 1 := (QuotientGroup.eq_one_iff _).mpr hMem
    have hSplit : (![mulTableSym a, 1, mulTableSym a] : MulTableProd Q) =
        ![mulTableSym a, 1, 1] * ![1, 1, mulTableSym a] := by
      funext i; fin_cases i <;> simp
    rw [hSplit, map_mul] at hEq1
    exact eq_inv_of_mul_eq_one_left hEq1
  have hSym1 : ∀ b : Q, π ![1, mulTableSym b, 1] = (π ![1, 1, mulTableSym b])⁻¹ := fun b => by
    have hMem : (![1, mulTableSym b, mulTableSym b] : MulTableProd Q) ∈ H := by
      simpa [mulTableSym] using hGen 1 b
    have hEq1 : π ![1, mulTableSym b, mulTableSym b] = 1 := (QuotientGroup.eq_one_iff _).mpr hMem
    have hSplit : (![1, mulTableSym b, mulTableSym b] : MulTableProd Q) =
        ![1, mulTableSym b, 1] * ![1, 1, mulTableSym b] := by
      funext i; fin_cases i <;> simp
    rw [hSplit, map_mul] at hEq1
    exact eq_inv_of_mul_eq_one_left hEq1
  let ψQ : Q →* (MulTableProd Q ⧸ H) :=
    { toFun := fun a => π ![1, 1, mulTableSym a]
      map_one' := by
        have h1 : (![1, 1, mulTableSym (1 : Q)] : MulTableProd Q) = 1 := by
          funext i; fin_cases i <;> simp [mulTableSym]
        rw [h1, map_one]
      map_mul' := fun a b => by
        have hMem := hGen a b
        have hEq1 : π ![mulTableSym a, mulTableSym b, mulTableSym (a * b)] = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hMem
        have hSplit : (![mulTableSym a, mulTableSym b, mulTableSym (a * b)] : MulTableProd Q) =
            ![mulTableSym a, 1, 1] * ![1, mulTableSym b, 1] * ![1, 1, mulTableSym (a * b)] := by
          funext i; fin_cases i <;> simp
        rw [hSplit, map_mul, map_mul, hSym0 a, hSym1 b] at hEq1
        have h2 := congrArg (fun z => π ![1, 1, mulTableSym b] * (π ![1, 1, mulTableSym a] * z)) hEq1
        have hComm : ∀ u v : MulTableProd Q ⧸ H, u * v = v * u := mul_comm'
        have hL : π ![1, 1, mulTableSym b] * (π ![1, 1, mulTableSym a] *
            ((π ![1, 1, mulTableSym a])⁻¹ * (π ![1, 1, mulTableSym b])⁻¹ * π ![1, 1, mulTableSym (a * b)])) =
            π ![1, 1, mulTableSym (a * b)] := by group
        rw [hL, mul_one, hComm] at h2
        exact h2 }
  let Ψ : Group.Abelianization Q →* (MulTableProd Q ⧸ H) := Group.Abelianization.lift ψQ
  have hRight : Function.LeftInverse Φbar Ψ := by
    intro q
    refine QuotientGroup.induction_on q fun a => ?_
    change Φbar (Ψ (Group.Abelianization.of a)) = Group.Abelianization.of a
    simp [Ψ, ψQ, Φbar, π, Φ, hΦ₂]
  have hLeft : Function.LeftInverse Ψ Φbar := by
    intro x
    refine QuotientGroup.induction_on x fun p => ?_
    change (Ψ.comp Φbar) (π p) = π p
    have hComp : (Ψ.comp Φbar).comp π = π := by
      have hOnArm : ∀ (i : Fin 3) (w : MulTableArm Q),
          (Ψ.comp Φbar) (π (Pi.mulSingle i w)) = π (Pi.mulSingle i w) := by
        intro i
        have hHom : ((Ψ.comp Φbar).comp π).comp (piMulSingleHom (fun _ : Fin 3 => MulTableArm Q) i) =
            π.comp (piMulSingleHom (fun _ : Fin 3 => MulTableArm Q) i) := by
          apply FreeGroup.ext_hom; intro a
          simp only [MonoidHom.comp_apply, piMulSingleHom, MonoidHom.coe_mk, OneHom.coe_mk]
          have ha : FreeGroup.of a = mulTableSym a.1 := by simp [mulTableSym, a.2]
          fin_cases i <;> dsimp only
          · change Ψ (Φbar (π (Pi.mulSingle 0 (FreeGroup.of a)))) = π (Pi.mulSingle 0 (FreeGroup.of a))
            have hVec : (Pi.mulSingle (M := fun _ : Fin 3 => MulTableArm Q) 0 (FreeGroup.of a)) =
                ![mulTableSym a.1, 1, 1] := by funext j; fin_cases j <;> simp [ha]
            rw [hVec]
            change Ψ (Φ ![mulTableSym a.1, 1, 1]) = π ![mulTableSym a.1, 1, 1]
            simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, mul_one, hΦ₀, map_inv,
              Ψ, Group.Abelianization.lift_apply_of, ψQ, hSym0]
          · change Ψ (Φbar (π (Pi.mulSingle 1 (FreeGroup.of a)))) = π (Pi.mulSingle 1 (FreeGroup.of a))
            have hVec : (Pi.mulSingle (M := fun _ : Fin 3 => MulTableArm Q) 1 (FreeGroup.of a)) =
                ![1, mulTableSym a.1, 1] := by funext j; fin_cases j <;> simp [ha]
            rw [hVec]
            change Ψ (Φ ![1, mulTableSym a.1, 1]) = π ![1, mulTableSym a.1, 1]
            simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, one_mul, mul_one, hΦ₀,
              map_inv, Ψ, Group.Abelianization.lift_apply_of, ψQ, hSym1]
          · change Ψ (Φbar (π (Pi.mulSingle 2 (FreeGroup.of a)))) = π (Pi.mulSingle 2 (FreeGroup.of a))
            have hVec : (Pi.mulSingle (M := fun _ : Fin 3 => MulTableArm Q) 2 (FreeGroup.of a)) =
                ![1, 1, mulTableSym a.1] := by funext j; fin_cases j <;> simp [ha]
            rw [hVec]
            change Ψ (Φ ![1, 1, mulTableSym a.1]) = π ![1, 1, mulTableSym a.1]
            simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, one_mul, hΦ₂,
              Ψ, Group.Abelianization.lift_apply_of, ψQ]
        intro w; exact congrArg (fun f : MulTableArm Q →* _ => f w) hHom
      apply MonoidHom.ext; intro y
      have hSplit : y = Pi.mulSingle (M := fun _ : Fin 3 => MulTableArm Q) 0 (y 0) *
          Pi.mulSingle (M := fun _ : Fin 3 => MulTableArm Q) 1 (y 1) *
          Pi.mulSingle (M := fun _ : Fin 3 => MulTableArm Q) 2 (y 2) := by
        funext i; fin_cases i <;> simp
      rw [hSplit, map_mul, map_mul, map_mul, map_mul]
      simp only [MonoidHom.comp_apply, hOnArm 0 (y 0), hOnArm 1 (y 1), hOnArm 2 (y 2)]
    exact congrArg (fun f : MulTableProd Q →* _ => f p) hComp
  exact ⟨hPS, hNorm, ⟨{
    toFun := Φbar
    invFun := Ψ
    left_inv := hLeft
    right_inv := hRight
    map_mul' := Φbar.map_mul }⟩⟩

/-- Concrete `S₃` obstruction corollary: the nontrivial 3-cycle commutator `w = ⁅swap 0 1, swap 1 2⁆`
satisfies `![1, 1, mulTableSym w] ∈ tableSubgroup (Equiv.Perm (Fin 3))` even though `w ≠ 1`! -/
theorem mulTable_S3_commutator_trivial :
    let w : Equiv.Perm (Fin 3) := ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆
    w ≠ 1 ∧ (![1, 1, mulTableSym w] : MulTableProd (Equiv.Perm (Fin 3))) ∈ tableSubgroup (Equiv.Perm (Fin 3)) := by
  classical
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let s₂ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  let w : Equiv.Perm (Fin 3) := ⁅s₁, s₂⁆
  refine ⟨?_, ?_⟩
  · intro h1
    have h0 := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h1
    simp [commutatorElement_def] at h0
    exact absurd h0 (by decide)
  · rcases threeArm_mulTable_abelianization (Equiv.Perm (Fin 3)) with ⟨_, _, ⟨e⟩⟩
    -- Any commutator in `Q` dies in `Group.Abelianization Q`, so its `mulTableSym` lies in `tableSubgroup Q`!
    let H := tableSubgroup (Equiv.Perm (Fin 3))
    let π := QuotientGroup.mk' H
    have hAb : Group.Abelianization.of w = 1 := by
      rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of]
      exact Subgroup.subset_closure ⟨s₁, trivial, s₂, trivial, rfl⟩
    -- Use the exact same `ψQ` factorization through `Abelianization`:
    have hQuotComm : IsMulCommutative (MulTableProd (Equiv.Perm (Fin 3)) ⧸ H) := by
      refine ⟨⟨fun a b => ?_⟩⟩
      apply e.injective; simp only [map_mul]; exact mul_comm (e a) (e b)
    let : CommGroup (MulTableProd (Equiv.Perm (Fin 3)) ⧸ H) :=
      { (inferInstance : Group (MulTableProd (Equiv.Perm (Fin 3)) ⧸ H)) with mul_comm := hQuotComm.is_comm.comm }
    have hGen : ∀ a b : Equiv.Perm (Fin 3),
        (![mulTableSym a, mulTableSym b, mulTableSym (a * b)] : MulTableProd (Equiv.Perm (Fin 3))) ∈ H :=
      fun a b => Subgroup.subset_closure ⟨a, b, rfl⟩
    have hSym0 : ∀ a : Equiv.Perm (Fin 3), π ![mulTableSym a, 1, 1] = (π ![1, 1, mulTableSym a])⁻¹ := fun a => by
      have hMem : (![mulTableSym a, 1, mulTableSym a] : MulTableProd (Equiv.Perm (Fin 3))) ∈ H := by
        simpa [mulTableSym] using hGen a 1
      have hEq1 : π ![mulTableSym a, 1, mulTableSym a] = 1 := (QuotientGroup.eq_one_iff _).mpr hMem
      have hSplit : (![mulTableSym a, 1, mulTableSym a] : MulTableProd (Equiv.Perm (Fin 3))) =
          ![mulTableSym a, 1, 1] * ![1, 1, mulTableSym a] := by funext i; fin_cases i <;> simp
      rw [hSplit, map_mul] at hEq1; exact eq_inv_of_mul_eq_one_left hEq1
    have hSym1 : ∀ b : Equiv.Perm (Fin 3), π ![1, mulTableSym b, 1] = (π ![1, 1, mulTableSym b])⁻¹ := fun b => by
      have hMem : (![1, mulTableSym b, mulTableSym b] : MulTableProd (Equiv.Perm (Fin 3))) ∈ H := by
        simpa [mulTableSym] using hGen 1 b
      have hEq1 : π ![1, mulTableSym b, mulTableSym b] = 1 := (QuotientGroup.eq_one_iff _).mpr hMem
      have hSplit : (![1, mulTableSym b, mulTableSym b] : MulTableProd (Equiv.Perm (Fin 3))) =
          ![1, mulTableSym b, 1] * ![1, 1, mulTableSym b] := by funext i; fin_cases i <;> simp
      rw [hSplit, map_mul] at hEq1; exact eq_inv_of_mul_eq_one_left hEq1
    let ψQ : Equiv.Perm (Fin 3) →* (MulTableProd (Equiv.Perm (Fin 3)) ⧸ H) :=
      { toFun := fun a => π ![1, 1, mulTableSym a]
        map_one' := by
          have h1 : (![1, 1, mulTableSym (1 : Equiv.Perm (Fin 3))] : MulTableProd (Equiv.Perm (Fin 3))) = 1 := by
            funext i; fin_cases i <;> simp [mulTableSym]
          rw [h1, map_one]
        map_mul' := fun a b => by
          have hEq1 : π ![mulTableSym a, mulTableSym b, mulTableSym (a * b)] = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (hGen a b)
          have hSplit : (![mulTableSym a, mulTableSym b, mulTableSym (a * b)] : MulTableProd (Equiv.Perm (Fin 3))) =
              ![mulTableSym a, 1, 1] * ![1, mulTableSym b, 1] * ![1, 1, mulTableSym (a * b)] := by
            funext i; fin_cases i <;> simp
          rw [hSplit, map_mul, map_mul, hSym0 a, hSym1 b] at hEq1
          have h2 := congrArg (fun z => π ![1, 1, mulTableSym b] * (π ![1, 1, mulTableSym a] * z)) hEq1
          have hComm : ∀ u v : MulTableProd (Equiv.Perm (Fin 3)) ⧸ H, u * v = v * u := mul_comm'
          have hL : π ![1, 1, mulTableSym b] * (π ![1, 1, mulTableSym a] *
              ((π ![1, 1, mulTableSym a])⁻¹ * (π ![1, 1, mulTableSym b])⁻¹ * π ![1, 1, mulTableSym (a * b)])) =
              π ![1, 1, mulTableSym (a * b)] := by group
          rw [hL, mul_one, hComm] at h2; exact h2 }
    have hEq1 : π ![1, 1, mulTableSym w] = 1 := by
      change ψQ w = 1
      rw [← Group.Abelianization.lift_apply_of ψQ w, hAb, map_one]
    exact (QuotientGroup.eq_one_iff _).mp hEq1

end Part3PrefixProfiniteBarriers

/-! ==========================================================================
## Part 4 — Two-Cap Parity-Breaking Unipotent Block Injection No-Go (`15c-masked-carrier.md`)
========================================================================== -/

section Part4TwoCapUnipotentNoGo

/-! ### 4a. Arbitrary-Size (`m ≥ 3`) Rational Unipotent Chain Matrices -/

/-- Standard lower-shift nilpotent matrix `J` of size `m × m`: `J i j = 1` iff `i = j + 1`. -/
def shiftJ (K : Type) [CommRing K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

/-- Basis-change matrix `P = 1 + E_{0, m-1}` (`w_0 = e_0, w_j = e_j, w_{m-1} = e_0 + e_{m-1}`). -/
def chainP (K : Type) [CommRing K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  1 + Matrix.of fun i j => if i.val = 0 ∧ j.val = m - 1 then 1 else 0

/-- Inverse basis-change matrix `P⁻¹ = 1 - E_{0, m-1}`. -/
def chainPinv (K : Type) [CommRing K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  1 - Matrix.of fun i j => if i.val = 0 ∧ j.val = m - 1 then 1 else 0

/-- Conjugated nilpotent chain matrix `N = P * J * P⁻¹` (at `m = 3`: `[[0,1,0],[1,0,-1],[0,1,0]]`). -/
def chainNilp (K : Type) [CommRing K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  chainP K m * shiftJ K m * chainPinv K m

/-- Unipotent block matrix `U(t) = 1 + t • N` (`det = 1`, `((1 + t N)^n) 0 0 = 1 + t^(m-1) * C(n, m-1)`). -/
def chainUnip {K : Type} [CommRing K] (m : ℕ) (t : K) : Matrix (Fin m) (Fin m) K :=
  1 + t • chainNilp K m

lemma shiftJ_pow {K : Type} [CommRing K] (m k : ℕ) (i j : Fin m) :
    (shiftJ K m ^ k) i j = if i.val = j.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    have hIff : i = j ↔ i.val = j.val := ⟨congrArg Fin.val, Fin.ext⟩
    simp [hIff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hlt : j.val + 1 < m
    · rw [Finset.sum_eq_single (⟨j.val + 1, hlt⟩ : Fin m)]
      · rw [ih]; simp [shiftJ, add_assoc, add_comm 1 k]
      · intro l _ hne
        have hneV : l.val ≠ j.val + 1 := fun h => hne (Fin.ext h)
        simp [shiftJ, hneV]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hNo : i.val ≠ j.val + (k + 1) := by have := i.isLt; omega
      simp only [hNo, ↓reduceIte]
      apply Finset.sum_eq_zero; intro l _
      have hneV : l.val ≠ j.val + 1 := by have := l.isLt; omega
      simp [shiftJ, hneV]

lemma chainP_mul_chainPinv {K : Type} [CommRing K] {m : ℕ} (hm : 2 ≤ m) :
    chainP K m * chainPinv K m = 1 := by
  let E : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => if i.val = 0 ∧ j.val = m - 1 then 1 else 0
  have hEsq : E * E = 0 := by
    ext i j; simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k _
    by_cases hk : k.val = 0
    · have hne : k.val ≠ m - 1 := by omega
      simp [hne]
    · simp [hk]
  calc chainP K m * chainPinv K m = (1 + E) * (1 - E) := rfl
    _ = 1 - E + E - E * E := by rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]; abel
    _ = 1 := by rw [hEsq]; abel

lemma chainPinv_mul_chainP {K : Type} [CommRing K] {m : ℕ} (hm : 2 ≤ m) :
    chainPinv K m * chainP K m = 1 := by
  let E : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => if i.val = 0 ∧ j.val = m - 1 then 1 else 0
  have hEsq : E * E = 0 := by
    ext i j; simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k _
    by_cases hk : k.val = 0
    · have hne : k.val ≠ m - 1 := by omega
      simp [hne]
    · simp [hk]
  calc chainPinv K m * chainP K m = (1 - E) * (1 + E) := rfl
    _ = 1 + E - E - E * E := by rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]; abel
    _ = 1 := by rw [hEsq]; abel

lemma chainNilp_pow {K : Type} [CommRing K] {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    chainNilp K m ^ k = chainP K m * shiftJ K m ^ k * chainPinv K m := by
  induction k with
  | zero => simp [pow_zero, chainP_mul_chainPinv hm]
  | succ k ih =>
    calc chainNilp K m ^ (k + 1)
        = chainNilp K m ^ k * chainNilp K m := pow_succ _ _
      _ = (chainP K m * shiftJ K m ^ k * chainPinv K m) * (chainP K m * shiftJ K m * chainPinv K m) := by
          rw [ih]; rfl
      _ = chainP K m * shiftJ K m ^ k * (chainPinv K m * chainP K m) * shiftJ K m * chainPinv K m := by
          simp only [Matrix.mul_assoc]
      _ = chainP K m * shiftJ K m ^ (k + 1) * chainPinv K m := by
          rw [chainPinv_mul_chainP hm, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]

lemma chainNilp_pow_entry00 {K : Type} [CommRing K] {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (chainNilp K m ^ k) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      if k = 0 ∨ k = m - 1 then 1 else 0 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let iLast : Fin m := ⟨m - 1, by omega⟩
  have hNe0L : i0 ≠ iLast := fun h => by have := congrArg Fin.val h; simp [i0, iLast] at this; omega
  rw [chainNilp_pow (by omega) k, Matrix.mul_apply]
  have hCol0 : ∀ j : Fin m, chainPinv K m j i0 = if j = i0 then 1 else 0 := fun j => by
    have h0ne : i0.val ≠ m - 1 := by simp [i0]; omega
    simp [chainPinv, Matrix.one_apply, h0ne]
  rw [Finset.sum_eq_single i0]
  · rw [hCol0 i0]; simp only [↓reduceIte, mul_one]; rw [Matrix.mul_apply]
    have hRow0 : ∀ l : Fin m, chainP K m i0 l = if l = i0 ∨ l = iLast then 1 else 0 := fun l => by
      by_cases h1 : l = i0
      · subst h1; have h0ne : (0 : ℕ) ≠ m - 1 := by omega
        simp [chainP, i0, h0ne]
      · by_cases h2 : l = iLast
        · subst h2; have h0ne : (0 : ℕ) ≠ m - 1 := by omega
          simp [chainP, Ne.symm hNe0L, i0, iLast, h0ne]
        · have hlne : l.val ≠ m - 1 := fun h => h2 (Fin.ext h)
          have h0ne : i0 ≠ l := fun h => h1 h.symm
          simp [chainP, h0ne, hlne, h1, h2]
    change (∑ l : Fin m, chainP K m i0 l * (shiftJ K m ^ k) l i0) = _
    simp_rw [hRow0]
    have hSum2 : (∑ l : Fin m, (if l = i0 ∨ l = iLast then (1 : K) else 0) * (shiftJ K m ^ k) l i0) =
        (shiftJ K m ^ k) i0 i0 + (shiftJ K m ^ k) iLast i0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, iLast} : Finset (Fin m)))]
      · rw [Finset.sum_pair hNe0L]; simp
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [hl.1, hl.2]
    rw [hSum2, shiftJ_pow, shiftJ_pow]
    simp only [i0, iLast, zero_add]
    by_cases hk0 : k = 0
    · subst hk0; have hne : m - 1 ≠ 0 := by omega
      simp [hne]
    · by_cases hkm : k = m - 1
      · subst hkm; have hne : (0 : ℕ) ≠ m - 1 := by omega
        simp [hne]
      · have hne1 : (0 : ℕ) ≠ k := Ne.symm hk0
        have hne2 : m - 1 ≠ k := Ne.symm hkm
        simp [hk0, hkm, hne1, hne2]
  · intro j _ hne; rw [hCol0 j]; simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact `(0, 0)` power formula: `((1 + t • N)^n) 0 0 = 1 + t^(m - 1) * n.choose (m - 1)`. -/
theorem chainUnip_pow_entry00 {K : Type} [CommRing K] {m : ℕ} (hm : 3 ≤ m) (t : K) (n : ℕ) :
    (chainUnip m t ^ n) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      1 + t ^ (m - 1) * (n.choose (m - 1) : K) := by
  have hBin : chainUnip m t ^ n =
      ∑ k ∈ Finset.range (n + 1), (t ^ k * (n.choose k : K)) • (chainNilp K m ^ k) := by
    have hComm : Commute (t • chainNilp K m) (1 : Matrix (Fin m) (Fin m) K) := Commute.one_right _
    calc chainUnip m t ^ n = (t • chainNilp K m + 1) ^ n := by unfold chainUnip; rw [add_comm]
      _ = ∑ k ∈ Finset.range (n + 1), (t • chainNilp K m) ^ k * 1 ^ (n - k) * (n.choose k : Matrix (Fin m) (Fin m) K) :=
          hComm.add_pow n
      _ = ∑ k ∈ Finset.range (n + 1), (t ^ k * (n.choose k : K)) • (chainNilp K m ^ k) := by
          apply Finset.sum_congr rfl; intro k _
          rw [one_pow, Matrix.mul_one, smul_pow]
          ext i j
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.natCast_apply, ↓reduceIte]
            ring
          · intro l _ hne
            simp [Matrix.natCast_apply, hne]
          · intro h; exact absurd (Finset.mem_univ j) h
  rw [hBin, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, chainNilp_pow_entry00 hm]
  by_cases hle : m - 1 ≤ n
  · have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
    have hMmem : m - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hNe : (0 : ℕ) ≠ m - 1 := by omega
    rw [← Finset.sum_subset (show ({0, m - 1} : Finset ℕ) ⊆ Finset.range (n + 1) by
        intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact h0mem
        · rw [Finset.mem_singleton.mp hk']; exact hMmem)]
    · rw [Finset.sum_pair hNe]; simp
    · intro k _ hkNot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkNot
      simp [hkNot.1, hkNot.2]
  · have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
    have hChoose0 : n.choose (m - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hChoose0, Nat.cast_zero, mul_zero, add_zero, Finset.sum_eq_single 0]
    · simp
    · intro k hk hne
      have hklt : k < n + 1 := Finset.mem_range.mp hk
      have hneM : k ≠ m - 1 := by omega
      simp [hne, hneM]
    · intro h; exact absurd h0mem h

/-- Every unipotent chain matrix `chainUnip m t` has determinant `1`. -/
theorem chainUnip_det {K : Type} [CommRing K] {m : ℕ} (hm : 2 ≤ m) (t : K) :
    (chainUnip m t).det = 1 := by
  have hConj : chainUnip m t = chainP K m * (1 + t • shiftJ K m) * chainPinv K m := by
    calc chainUnip m t = 1 + t • (chainP K m * shiftJ K m * chainPinv K m) := rfl
      _ = chainP K m * chainPinv K m + chainP K m * (t • shiftJ K m) * chainPinv K m := by
          rw [chainP_mul_chainPinv hm, Matrix.mul_smul, Matrix.smul_mul]
      _ = chainP K m * (1 + t • shiftJ K m) * chainPinv K m := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hLow : (1 + t • shiftJ K m).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
    have hneS : i.val ≠ j.val + 1 := by omega
    simp [Matrix.one_apply_ne hne, shiftJ, hneS]
  have hDetJ : (1 + t • shiftJ K m).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hLow]
    apply Finset.prod_eq_one; intro i _
    simp [shiftJ]
  have hDetP : (chainP K m).det * (chainPinv K m).det = 1 := by
    rw [← Matrix.det_mul, chainP_mul_chainPinv hm, Matrix.det_one]
  rw [hConj, Matrix.det_mul, Matrix.det_mul, hDetJ, mul_one, hDetP]

/-! ### 4b. Forward-Difference Multiplicity-at-1 Lower Bound (`annihilator_choose_rootMult_ge`) -/

private lemma shiftPolyApply_X_sub_one {K : Type} [Field K] (f : ℕ → K) (n : ℕ) :
    shiftPolyApply (Polynomial.X - 1) f n = f (n + 1) - f n := by
  have hAdd : ∀ (p q : Polynomial K), shiftPolyApply (p + q) f n =
      shiftPolyApply p f n + shiftPolyApply q f n := fun p q => by
    unfold shiftPolyApply
    let S := p.support ∪ q.support
    have h1 : (p + q).support ⊆ S := Polynomial.support_add
    have hL : ∑ i ∈ (p + q).support, (p + q).coeff i * f (n + i) = ∑ i ∈ S, (p + q).coeff i * f (n + i) :=
      Finset.sum_subset h1 fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, zero_mul]
    have hP : ∑ i ∈ p.support, p.coeff i * f (n + i) = ∑ i ∈ S, p.coeff i * f (n + i) :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, zero_mul]
    have hQ : ∑ i ∈ q.support, q.coeff i * f (n + i) = ∑ i ∈ S, q.coeff i * f (n + i) :=
      Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, zero_mul]
    rw [hL, hP, hQ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_add]; ring
  have hNeg : ∀ (p : Polynomial K), shiftPolyApply (-p) f n = -shiftPolyApply p f n := fun p => by
    unfold shiftPolyApply
    rw [Polynomial.support_neg, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_neg]; ring
  have hX : shiftPolyApply (Polynomial.X : Polynomial K) f n = f (n + 1) := by
    unfold shiftPolyApply; rw [Polynomial.support_X, Finset.sum_singleton]
    simp
  have h1 : shiftPolyApply (1 : Polynomial K) f n = f n := by
    unfold shiftPolyApply
    have hSup : (1 : Polynomial K).support = {0} := by
      ext k; simp only [Polynomial.mem_support_iff, Polynomial.coeff_one, Finset.mem_singleton]
      by_cases hk : k = 0 <;> simp [hk]
    rw [hSup, Finset.sum_singleton]; simp
  rw [sub_eq_add_neg, hAdd, hNeg, hX, h1, sub_eq_add_neg]

private lemma shiftPolyApply_X_sub_one_pow_choose {K : Type} [Field K] :
    ∀ (j d n : ℕ), j ≤ d →
      shiftPolyApply ((Polynomial.X - 1 : Polynomial K) ^ j) (fun k => (k.choose d : K)) n =
        (n.choose (d - j) : K) := by
  intro j; induction j with
  | zero =>
    intro d n _
    rw [pow_zero]; unfold shiftPolyApply
    have hSup : (1 : Polynomial K).support = {0} := by
      ext k; simp only [Polynomial.mem_support_iff, Polynomial.coeff_one, Finset.mem_singleton]
      by_cases hk : k = 0 <;> simp [hk]
    rw [hSup, Finset.sum_singleton]; simp
  | succ j ih =>
    intro d n hjd
    rw [pow_succ, shiftPolyApply_mul]
    have hStep : shiftPolyApply (Polynomial.X - 1 : Polynomial K) (fun k => (k.choose d : K)) =
        fun k => (k.choose (d - 1) : K) := by
      funext k
      rw [shiftPolyApply_X_sub_one]
      have hd : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd]
      rw [Nat.choose_succ_succ]
      push_cast; ring
    rw [hStep, ih (d - 1) n (by omega)]
    congr 2; omega

private lemma shiftPolyApply_const_one {K : Type} [Field K] (r : Polynomial K) (n : ℕ) :
    shiftPolyApply r (fun _ => (1 : K)) n = Polynomial.eval 1 r := by
  unfold shiftPolyApply
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- If `q ≠ 0` annihilates `n ↦ c * n.choose d` (`c ≠ 0`) over ANY field `K`, then `(X - 1)^(d + 1) ∣ q`,
i.e., `d + 1 ≤ q.rootMultiplicity 1`! -/
theorem annihilator_choose_rootMult_ge {K : Type} [Field K] {c : K} (hc : c ≠ 0) (d : ℕ)
    {q : Polynomial K} (hq : q ≠ 0)
    (hAnn : PolyAnn q (fun n => c * (n.choose d : K))) :
    d + 1 ≤ q.rootMultiplicity 1 := by
  by_contra hlt
  have hle : q.rootMultiplicity 1 ≤ d := by omega
  rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 1 with ⟨r, hqr, hNotDvd⟩
  have hr1 : Polynomial.eval 1 r ≠ 0 := by
    intro h0; exact hNotDvd (Polynomial.dvd_iff_isRoot.mpr (by simpa using h0))
  have hAnnBase : PolyAnn q (fun n => (n.choose d : K)) := fun n => by
    have h0 := hAnn n
    have hSmul : shiftPolyApply q (fun k => c * (k.choose d : K)) n =
        c * shiftPolyApply q (fun k => (k.choose d : K)) n := by
      unfold shiftPolyApply; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hSmul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  -- Multiply by `(X - 1)^(d - rootMultiplicity 1 q)`: the result is `r * (X - 1)^d`, giving `r(1) = 0`!
  have hZero : shiftPolyApply ((Polynomial.X - 1) ^ (d - q.rootMultiplicity 1) * q)
      (fun k => (k.choose d : K)) 0 = 0 := by
    rw [shiftPolyApply_mul]
    have hq0 : shiftPolyApply q (fun k => (k.choose d : K)) = fun _ => 0 := funext hAnnBase
    rw [hq0]; simp [shiftPolyApply]
  have hPolyEq : (Polynomial.X - 1) ^ (d - q.rootMultiplicity 1) * q =
      r * (Polynomial.X - 1) ^ d := by
    conv_lhs => arg 2; rw [hqr, Polynomial.C_1]
    generalize (Polynomial.X - 1 : Polynomial K) = X1
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_comm]
  rw [hPolyEq, shiftPolyApply_mul] at hZero
  have hD : shiftPolyApply ((Polynomial.X - 1 : Polynomial K) ^ d) (fun k => (k.choose d : K)) = fun _ => 1 := by
    funext n; rw [shiftPolyApply_X_sub_one_pow_choose d d n le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
  rw [hD, shiftPolyApply_const_one] at hZero
  exact hr1 hZero

/-- Appending `c * n.choose (m - 1)` (`c ≠ 0, m ≥ 3`) to ANY sequence `f` annihilated by `p ≠ 0`
with `p.rootMultiplicity 1 < m` forces EVERY nonzero annihilator `q` of `f + c * C(·, m - 1)` to
have `m ≤ q.rootMultiplicity 1`, ruling out EVERY projective torsion law `X^k - C lam` (`1 ≤ k`)! -/
theorem annihilator_append_choose_rootMult_ge {K : Type} [Field K] [CharZero K]
    {f : ℕ → K} {p : Polynomial K} (hp : p ≠ 0) (hAnnP : PolyAnn p f)
    {m : ℕ} (hm3 : 3 ≤ m) (hpm : p.rootMultiplicity 1 < m)
    {c : K} (hc : c ≠ 0) :
    let g : ℕ → K := fun n => f n + c * (n.choose (m - 1) : K)
    (∀ q : Polynomial K, q ≠ 0 → PolyAnn q g → m ≤ q.rootMultiplicity 1) ∧
    (∀ (k : ℕ) (lam : K), 1 ≤ k → ¬ PolyAnn (Polynomial.X ^ k - Polynomial.C lam) g) := by
  intro g
  have hMain : ∀ q : Polynomial K, q ≠ 0 → PolyAnn q g → m ≤ q.rootMultiplicity 1 := by
    intro q hq hAnnQ
    rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 1 with ⟨p₁, hpEq, hp1Nd⟩
    rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 1 with ⟨q₁, hqEq, hq1Nd⟩
    have hp1Ne : p₁ ≠ 0 := fun h0 => hp (by rw [hpEq, h0, mul_zero])
    have hq1Ne : q₁ ≠ 0 := fun h0 => hq (by rw [hqEq, h0, mul_zero])
    have hp1Eval : Polynomial.eval 1 p₁ ≠ 0 := fun h0 => hp1Nd (Polynomial.dvd_iff_isRoot.mpr h0)
    have hq1Eval : Polynomial.eval 1 q₁ ≠ 0 := fun h0 => hq1Nd (Polynomial.dvd_iff_isRoot.mpr h0)
    let M := max (p.rootMultiplicity 1) (q.rootMultiplicity 1)
    let r : Polynomial K := (Polynomial.X - Polynomial.C 1) ^ M * (p₁ * q₁)
    have hrNe : r ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero M (Polynomial.X_sub_C_ne_zero 1)
      · exact mul_ne_zero hp1Ne hq1Ne
    have hDivP : p ∣ r := by
      refine ⟨(Polynomial.X - Polynomial.C 1) ^ (M - p.rootMultiplicity 1) * q₁, ?_⟩
      dsimp only [r]
      conv_rhs => arg 1; rw [hpEq]
      generalize (Polynomial.X - Polynomial.C (1 : K)) = X1
      have hM : M = p.rootMultiplicity 1 + (M - p.rootMultiplicity 1) :=
        (Nat.add_sub_of_le (le_max_left _ _)).symm
      conv_lhs => rw [hM, pow_add]
      ring
    have hDivQ : q ∣ r := by
      refine ⟨(Polynomial.X - Polynomial.C 1) ^ (M - q.rootMultiplicity 1) * p₁, ?_⟩
      dsimp only [r]
      conv_rhs => arg 1; rw [hqEq]
      generalize (Polynomial.X - Polynomial.C (1 : K)) = X1
      have hM : M = q.rootMultiplicity 1 + (M - q.rootMultiplicity 1) :=
        (Nat.add_sub_of_le (le_max_right _ _)).symm
      conv_lhs => rw [hM, pow_add]
      ring
    have hAnnMul : ∀ {s t : Polynomial K} {u : ℕ → K}, s ∣ t → PolyAnn s u → PolyAnn t u := by
      rintro s t u ⟨w, rfl⟩ hs n
      rw [mul_comm, shiftPolyApply_mul]
      have hs0 : shiftPolyApply s u = fun _ => 0 := funext hs
      rw [hs0]; simp [shiftPolyApply]
    have hRf : PolyAnn r f := hAnnMul hDivP hAnnP
    have hRg : PolyAnn r g := hAnnMul hDivQ hAnnQ
    have hRh : PolyAnn r (fun n => c * (n.choose (m - 1) : K)) := fun n => by
      have hAdd : shiftPolyApply r g n =
          shiftPolyApply r f n + shiftPolyApply r (fun k => c * (k.choose (m - 1) : K)) n := by
        unfold shiftPolyApply g
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h1 := hRg n
      rw [hAdd, hRf n, zero_add] at h1
      exact h1
    have hMultGe : m ≤ r.rootMultiplicity 1 := by
      have := annihilator_choose_rootMult_ge hc (m - 1) hrNe hRh
      omega
    have hMultR : r.rootMultiplicity 1 = M := by
      dsimp only [r]
      rw [mul_comm, Polynomial.rootMultiplicity_mul_X_sub_C_pow (mul_ne_zero hp1Ne hq1Ne)]
      have h0 : (p₁ * q₁).rootMultiplicity 1 = 0 := by
        apply Polynomial.rootMultiplicity_eq_zero
        simp [Polynomial.IsRoot, hp1Eval, hq1Eval]
      rw [h0, zero_add]
    rw [hMultR] at hMultGe
    exact (max_le_iff.mp (le_refl M) |> fun _ => by omega : m ≤ q.rootMultiplicity 1)
  refine ⟨hMain, fun k lam hk hAnnTors => ?_⟩
  let q : Polynomial K := Polynomial.X ^ k - Polynomial.C lam
  have hqNe : q ≠ 0 := by
    intro h0
    have hcK := congrArg (fun u : Polynomial K => u.coeff k) h0
    simp only [q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C,
      show k ≠ 0 by omega, sub_zero, Polynomial.coeff_zero, one_ne_zero] at hcK
  have hMult : m ≤ q.rootMultiplicity 1 := hMain q hqNe hAnnTors
  have hDvd2 : (Polynomial.X - Polynomial.C (1 : K)) ^ 2 ∣ q :=
    (Polynomial.le_rootMultiplicity_iff hqNe).mp (by omega)
  rcases hDvd2 with ⟨w, hw⟩
  have hDeriv := congrArg Polynomial.derivative hw
  have hEval := congrArg (Polynomial.eval (1 : K)) hDeriv
  simp only [q, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    mul_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, one_pow,
    zero_pow (show 2 ≠ 0 by decide), zero_mul, add_zero] at hEval
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_zero, zero_mul] at hEval
  exact (Nat.cast_ne_zero.mpr (by omega : k ≠ 0)) hEval

/-! ### 4c. Masked-Carrier Two-Cap Unipotent Block Injection (`twoCap_unipotent_block_injection`) -/

/-- Support-masking hypotheses (`15c-masked-carrier.md` §1): carrier `F ∈ S` and nonempty exterior
cap set `C` (disjoint from `S`) all touch distinct ports `u ≠ v`, and every premise containing `F`
meets `C`. -/
structure MaskedCarrierHypotheses {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (F : E) (C : Finset E) (u v : L) : Prop where
  uv_ne : u ≠ v
  F_mem_S : F ∈ S
  F_has_uv : u ∈ inc F ∧ v ∈ inc F
  C_nonempty : C.Nonempty
  C_disj_S : Disjoint C S
  C_has_uv : ∀ o ∈ C, u ∈ inc o ∧ v ∈ inc o
  masked : ∀ p ∈ Prem, F ∈ p.1 → (p.1 ∩ C).Nonempty

/-- Wire domain for an `m × m` two-port masked block (`Fin m` on `{u, v}`, `PUnit` elsewhere). -/
def MaskedBlockDom {L : Type} [DecidableEq L] (u v : L) (m : ℕ) (l : L) : Type :=
  if l = u ∨ l = v then Fin m else PUnit

instance instFintypeMaskedBlockDom {L : Type} [DecidableEq L] (u v : L) (m : ℕ) (l : L) :
    Fintype (MaskedBlockDom u v m l) :=
  if h : l = u ∨ l = v then
    Fintype.ofEquiv (Fin m) (Equiv.cast (by simp [MaskedBlockDom, h] : Fin m = MaskedBlockDom u v m l))
  else
    Fintype.ofEquiv PUnit (Equiv.cast (by simp [MaskedBlockDom, h] : PUnit = MaskedBlockDom u v m l))

instance instDecEqMaskedBlockDom {L : Type} [DecidableEq L] (u v : L) (m : ℕ) (l : L) :
    DecidableEq (MaskedBlockDom u v m l) :=
  if h : l = u ∨ l = v then
    (Equiv.cast (by simp [MaskedBlockDom, h] : MaskedBlockDom u v m l = Fin m)).decidableEq
  else
    (Equiv.cast (by simp [MaskedBlockDom, h] : MaskedBlockDom u v m l = PUnit)).decidableEq

/-- Extract the `Fin m` coordinate on port `u` or `v`. -/
private def getPortIdx {L : Type} [DecidableEq L] {u v : L} {m : ℕ} {l : L}
    (hl : l = u ∨ l = v) (x : MaskedBlockDom u v m l) : Fin m :=
  cast (by simp [MaskedBlockDom, hl]) x

/-- Put a `Fin m` coordinate on port `u` or `v`. -/
private def mkPortIdx {L : Type} [DecidableEq L] {u v : L} {m : ℕ} {l : L}
    (hl : l = u ∨ l = v) (i : Fin m) : MaskedBlockDom u v m l :=
  cast (by simp [MaskedBlockDom, hl]) i

/-- Sitewise tensor family for a masked two-port block with carrier matrix `U`, distinguished cap
`o₀ ∈ C` scaled by `σ`, and all other caps `o ∈ C` carrying `E₀₀`. -/
def maskedBlockTensor {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (F o₀ : E) (C : Finset E) (u v : L) {m : ℕ} (hm : 0 < m)
    (U : Matrix (Fin m) (Fin m) K) (σ : K) :
    ∀ e : E, HNTensorK K (MaskedBlockDom u v m) (inc e) :=
  fun e x =>
    if e = F then
      if huv : u ∈ inc e ∧ v ∈ inc e then
        U (getPortIdx (Or.inl rfl) (x ⟨u, huv.1⟩)) (getPortIdx (Or.inr rfl) (x ⟨v, huv.2⟩))
      else 1
    else if e ∈ C then
      if huv : u ∈ inc e ∧ v ∈ inc e then
        let i := getPortIdx (Or.inl rfl) (x ⟨u, huv.1⟩)
        let j := getPortIdx (Or.inr rfl) (x ⟨v, huv.2⟩)
        (if e = o₀ then σ else 1) * (if i = ⟨0, hm⟩ ∧ j = ⟨0, hm⟩ then 1 else 0)
      else 1
    else 1

private lemma maskedBlock_agrees_and_targets {K E L : Type} [Field K] [Fintype E] [DecidableEq E]
    [DecidableEq L] {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S : Finset E} {F : E} {C : Finset E} {u v : L}
    (h : MaskedCarrierHypotheses inc Prem S F C u v) (o₀ : E) (ho₀ : o₀ ∈ C)
    {m : ℕ} (hm : 0 < m) (U : Matrix (Fin m) (Fin m) K) (hU00 : U ⟨0, hm⟩ ⟨0, hm⟩ = 1) (σ : K) :
    let T₁ := maskedBlockTensor inc F o₀ C u v hm U σ
    let T₂ := maskedBlockTensor inc F o₀ C u v hm (1 : Matrix (Fin m) (Fin m) K) σ
    (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) ∧
    evalFullTNK inc T₁ ∅ emptyLegAssign = σ ∧
    evalFullTNK inc T₂ ∅ emptyLegAssign = σ := by
  intro T₁ T₂
  have hFoC : ∀ o ∈ C, o ≠ F := fun o ho hEq =>
    Finset.disjoint_left.mp h.C_disj_S (hEq ▸ ho) h.F_mem_S
  have hPremEq : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2 := by
    intro p hp; funext x; unfold evalSubTNK
    apply Finset.sum_congr rfl; intro w _
    by_cases hFp : F ∈ p.1
    · rcases h.masked p hp hFp with ⟨o, ho⟩
      rcases Finset.mem_inter.mp ho with ⟨hop, hoC⟩
      have hoNeF : o ≠ F := hFoC o hoC
      have hoUV := h.C_has_uv o hoC
      -- Inspect the shared port values `(iu, iv)` of `(x, w)` at `u` and `v`!
      let valAt (l : L) (hl : l ∈ p.1.biUnion inc) : MaskedBlockDom u v m l :=
        if hO : l ∈ p.2 then x ⟨l, hO⟩ else w ⟨l, Finset.mem_sdiff.mpr ⟨hl, hO⟩⟩
      have huBi : u ∈ p.1.biUnion inc := Finset.mem_biUnion.mpr ⟨o, hop, hoUV.1⟩
      have hvBi : v ∈ p.1.biUnion inc := Finset.mem_biUnion.mpr ⟨o, hop, hoUV.2⟩
      let iu := getPortIdx (u := u) (v := v) (Or.inl rfl) (valAt u huBi)
      let iv := getPortIdx (u := u) (v := v) (Or.inr rfl) (valAt v hvBi)
      by_cases h00 : iu = ⟨0, hm⟩ ∧ iv = ⟨0, hm⟩
      · apply Finset.prod_congr rfl; intro e _
        rcases e with ⟨ev, hev⟩
        by_cases heF : ev = F
        · subst heF
          simp only [T₁, T₂, maskedBlockTensor, ↓reduceIte, ↓reduceDIte, h.F_has_uv, and_self]
          have h1 : getPortIdx (u := u) (v := v) (Or.inl rfl)
              (if hO : u ∈ p.2 then x ⟨u, hO⟩ else w ⟨u, Finset.mem_sdiff.mpr ⟨huBi, hO⟩⟩) = ⟨0, hm⟩ := h00.1
          have h2 : getPortIdx (u := u) (v := v) (Or.inr rfl)
              (if hO : v ∈ p.2 then x ⟨v, hO⟩ else w ⟨v, Finset.mem_sdiff.mpr ⟨hvBi, hO⟩⟩) = ⟨0, hm⟩ := h00.2
          rw [h1, h2, hU00, Matrix.one_apply_eq]
        · simp [T₁, T₂, maskedBlockTensor, heF]
      · -- Factor at `o` vanishes in BOTH worlds!
        have hZeroO : ∀ (M : Matrix (Fin m) (Fin m) K),
            maskedBlockTensor inc F o₀ C u v hm M σ o
              (fun l => if hO : l.val ∈ p.2 then x ⟨l.val, hO⟩ else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨o, hop, l.2⟩, hO⟩⟩) = 0 := fun M => by
          simp only [maskedBlockTensor, hoNeF, hoC, hoUV, and_self, ↓reduceIte, ↓reduceDIte]
          change (if o = o₀ then σ else 1) * (if iu = ⟨0, hm⟩ ∧ iv = ⟨0, hm⟩ then 1 else 0) = 0
          simp [h00]
        rw [Finset.prod_eq_zero (Finset.mem_univ (⟨o, hop⟩ : ↥p.1)) (hZeroO U),
            Finset.prod_eq_zero (Finset.mem_univ (⟨o, hop⟩ : ↥p.1)) (hZeroO 1)]
    · apply Finset.prod_congr rfl; intro e _
      have heNe : e.val ≠ F := fun hEq => hFp (hEq ▸ e.2)
      simp [T₁, T₂, maskedBlockTensor, heNe]
  have hFull : ∀ (M : Matrix (Fin m) (Fin m) K), M ⟨0, hm⟩ ⟨0, hm⟩ = 1 →
      evalFullTNK inc (maskedBlockTensor inc F o₀ C u v hm M σ) ∅ emptyLegAssign = σ := by
    intro M hM00
    unfold evalFullTNK evalSubTNK
    let All := (Finset.univ : Finset E).biUnion inc \ ∅
    have huAll : u ∈ All := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨F, Finset.mem_univ _, h.F_has_uv.1⟩, Finset.notMem_empty _⟩
    have hvAll : v ∈ All := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨F, Finset.mem_univ _, h.F_has_uv.2⟩, Finset.notMem_empty _⟩
    let w0 : LegAssign (MaskedBlockDom u v m) All := fun l =>
      if hlv : l.val = u ∨ l.val = v then mkPortIdx hlv ⟨0, hm⟩
      else cast (by simp [MaskedBlockDom, hlv]) PUnit.unit
    rw [Finset.sum_eq_single w0]
    · rw [Finset.prod_eq_single (⟨o₀, Finset.mem_univ o₀⟩ : ↥(Finset.univ : Finset E))]
      · have ho₀NeF : o₀ ≠ F := hFoC o₀ ho₀
        have ho₀UV := h.C_has_uv o₀ ho₀
        simp only [maskedBlockTensor, ho₀NeF, ho₀, ho₀UV, true_or, or_true,
          and_self, Finset.notMem_empty, ↓reduceIte, ↓reduceDIte, w0, getPortIdx, mkPortIdx,
          cast_cast, cast_eq, mul_one]
      · intro e _ hne
        have heNeO₀ : e.val ≠ o₀ := fun hEq => hne (Subtype.ext hEq)
        by_cases heF : e.val = F
        · subst heF
          simp only [maskedBlockTensor, h.F_has_uv, true_or, or_true, and_self,
            Finset.notMem_empty, ↓reduceIte, ↓reduceDIte, w0, getPortIdx, mkPortIdx,
            cast_cast, cast_eq, hM00]
        · by_cases heC : e.val ∈ C
          · have heUV := h.C_has_uv e.val heC
            simp only [maskedBlockTensor, heF, heC, heUV, heNeO₀, true_or,
              or_true, and_self, Finset.notMem_empty, ↓reduceIte, ↓reduceDIte, w0, getPortIdx,
              mkPortIdx, cast_cast, cast_eq, mul_one]
          · simp [maskedBlockTensor, heF, heC]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro w _ hne
      have hEx : ∃ l : ↥All, w l ≠ w0 l := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hEx with ⟨l, hl⟩
      have hlUV : l.val = u ∨ l.val = v := by
        by_contra hnot
        have hEq : MaskedBlockDom u v m l.val = PUnit := by simp [MaskedBlockDom, hnot]
        have hSub : Subsingleton (MaskedBlockDom u v m l.val) :=
          (Equiv.cast hEq).subsingleton
        exact hl (Subsingleton.elim _ _)
      have hNot00 : ¬ (getPortIdx (u := u) (v := v) (Or.inl rfl) (w ⟨u, huAll⟩) = ⟨0, hm⟩ ∧
          getPortIdx (u := u) (v := v) (Or.inr rfl) (w ⟨v, hvAll⟩) = ⟨0, hm⟩) := by
        rintro ⟨hu0, hv0⟩
        apply hl
        rcases hlUV with hlu | hlv
        · rcases l with ⟨lv, hlv'⟩; dsimp only at hlu; subst lv
          have h1 : w ⟨u, hlv'⟩ = mkPortIdx (Or.inl rfl) ⟨0, hm⟩ := by
            have := congrArg (mkPortIdx (u := u) (v := v) (Or.inl rfl)) hu0
            simpa [getPortIdx, mkPortIdx] using this
          simpa [w0] using h1
        · rcases l with ⟨lv, hlv'⟩; dsimp only at hlv; subst lv
          have h1 : w ⟨v, hlv'⟩ = mkPortIdx (Or.inr rfl) ⟨0, hm⟩ := by
            have := congrArg (mkPortIdx (u := u) (v := v) (Or.inr rfl)) hv0
            simpa [getPortIdx, mkPortIdx] using this
          simpa [w0] using h1
      have ho₀NeF : o₀ ≠ F := hFoC o₀ ho₀
      have ho₀UV := h.C_has_uv o₀ ho₀
      have hZero : maskedBlockTensor inc F o₀ C u v hm M σ o₀
          (fun l' => if hO : l'.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l'.val, hO⟩
            else w ⟨l'.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨o₀, Finset.mem_univ _, l'.2⟩, hO⟩⟩) = 0 := by
        simp only [maskedBlockTensor, ho₀NeF, ho₀, ho₀UV, Finset.notMem_empty, ↓reduceIte, ↓reduceDIte]
        simp [hNot00]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨o₀, Finset.mem_univ o₀⟩ : ↥(Finset.univ : Finset E))) hZero
    · intro h'; exact absurd (Finset.mem_univ _) h'
  exact ⟨hPremEq, hFull U hU00, hFull 1 (Matrix.one_apply_eq _)⟩

/-- **HEADLINE THEOREM 4A (`twoCap_unipotent_block_injection`):**
Over ANY characteristic-zero field `K`, under `MaskedCarrierHypotheses inc Prem S F C u v` (NO
single-cap parity condition needed!), connectedness, ANY base premise-agreeing pair `(Dom, T₁, T₂)`,
and ANY old readout series `f : ℕ → K` annihilated by a nonzero polynomial `p ≠ 0`:
for EVERY `m > max 2 (p.rootMultiplicity 1)`, appending two opposite-sign `m × m` determinant-1
unipotent blocks (`U = chainUnip m 1, chainUnip m 2` vs `V = 1`) via `blockSum`:
1. Preserves ALL premises in `Prem`;
2. Preserves BOTH original full target values identically (`+ 1 + (-1) = 0`);
3. Produces appended readout `g n = f n + (1 - 2^(m - 1)) * C(n, m - 1)` whose every nonzero
   annihilator `q` has root multiplicity `≥ m` at `1`, killing EVERY projective torsion law
   `X^k - C lam` (`1 ≤ k`)! -/
theorem twoCap_unipotent_block_injection
    {K E L : Type} [Field K] [CharZero K]
    [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S : Finset E} {F : E} {C : Finset E} {u v : L}
    (h : MaskedCarrierHypotheses inc Prem S F C u v)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hIncNE : ∀ e : E, (inc e).Nonempty)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1 ∧ p.2 ⊆ p.1.biUnion inc)
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPremBase : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (f : ℕ → K) (p : Polynomial K) (hpNe : p ≠ 0) (hAnnP : PolyAnn p f)
    (m : ℕ) (hm : max 2 (p.rootMultiplicity 1) < m) :
    ∃ (o₀ : E), o₀ ∈ C ∧
      let hmPos : 0 < m := by omega
      let blk₁ := blockSum (maskedBlockTensor inc F o₀ C u v hmPos (chainUnip m (1 : K)) 1)
                           (maskedBlockTensor inc F o₀ C u v hmPos (chainUnip m (2 : K)) (-1))
      let blk₂ := blockSum (maskedBlockTensor inc F o₀ C u v hmPos (1 : Matrix (Fin m) (Fin m) K) 1)
                           (maskedBlockTensor inc F o₀ C u v hmPos (1 : Matrix (Fin m) (Fin m) K) (-1))
      let T₁' := blockSum T₁ blk₁
      let T₂' := blockSum T₂ blk₂
      let g : ℕ → K := fun n =>
        f n + (chainUnip m (1 : K) ^ n) ⟨0, hmPos⟩ ⟨0, hmPos⟩ -
              (chainUnip m (2 : K) ^ n) ⟨0, hmPos⟩ ⟨0, hmPos⟩
      (∀ p' ∈ Prem, evalSubTNK inc T₁' p'.1 p'.2 = evalSubTNK inc T₂' p'.1 p'.2) ∧
      evalFullTNK inc T₁' ∅ emptyLegAssign = evalFullTNK inc T₁ ∅ emptyLegAssign ∧
      evalFullTNK inc T₂' ∅ emptyLegAssign = evalFullTNK inc T₂ ∅ emptyLegAssign ∧
      (chainUnip m (1 : K)).det = 1 ∧ (chainUnip m (2 : K)).det = 1 ∧
      (∀ q : Polynomial K, q ≠ 0 → PolyAnn q g → m ≤ q.rootMultiplicity 1) ∧
      (∀ (k : ℕ) (lam : K), 1 ≤ k → ¬ PolyAnn (Polynomial.X ^ k - Polynomial.C lam) g) := by
  rcases h.C_nonempty with ⟨o₀, ho₀⟩
  have hm3 : 3 ≤ m := by have := le_max_left 2 (p.rootMultiplicity 1); omega
  have hpm : p.rootMultiplicity 1 < m := lt_of_le_of_lt (le_max_right 2 _) hm
  have hmPos : 0 < m := by omega
  have hU1_00 : (chainUnip m (1 : K)) ⟨0, hmPos⟩ ⟨0, hmPos⟩ = 1 := by
    have h1 := chainUnip_pow_entry00 (K := K) hm3 (1 : K) 1
    rw [pow_one, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, add_zero] at h1
    exact h1
  have hU2_00 : (chainUnip m (2 : K)) ⟨0, hmPos⟩ ⟨0, hmPos⟩ = 1 := by
    have h1 := chainUnip_pow_entry00 (K := K) hm3 (2 : K) 1
    rw [pow_one, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, add_zero] at h1
    exact h1
  have hP1 := maskedBlock_agrees_and_targets h o₀ ho₀ hmPos (chainUnip m (1 : K)) hU1_00 1
  have hP2 := maskedBlock_agrees_and_targets h o₀ ho₀ hmPos (chainUnip m (2 : K)) hU2_00 (-1)
  let blk₁ := blockSum (maskedBlockTensor inc F o₀ C u v hmPos (chainUnip m (1 : K)) 1)
                       (maskedBlockTensor inc F o₀ C u v hmPos (chainUnip m (2 : K)) (-1))
  let blk₂ := blockSum (maskedBlockTensor inc F o₀ C u v hmPos (1 : Matrix (Fin m) (Fin m) K) 1)
                       (maskedBlockTensor inc F o₀ C u v hmPos (1 : Matrix (Fin m) (Fin m) K) (-1))
  have hBlkPrem : ∀ p' ∈ Prem, evalSubTNK inc blk₁ p'.1 p'.2 = evalSubTNK inc blk₂ p'.1 p'.2 :=
    fun p' hp' => blockSum_preserves_prem inc _ _ _ _ (hPremConn p' hp').1
      (fun e _ => hIncNE e) (hPremConn p' hp').2 (hP1.1 p' hp') (hP2.1 p' hp')
  have hBlkFull₁ : evalFullTNK inc blk₁ ∅ emptyLegAssign = 0 := by
    unfold evalFullTNK blk₁
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc _ ∅ emptyLegAssign + evalFullTNK inc _ ∅ emptyLegAssign = 0
    rw [hP1.2.1, hP2.2.1, add_neg_cancel]
  have hBlkFull₂ : evalFullTNK inc blk₂ ∅ emptyLegAssign = 0 := by
    unfold evalFullTNK blk₂
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc _ ∅ emptyLegAssign + evalFullTNK inc _ ∅ emptyLegAssign = 0
    rw [hP1.2.2, hP2.2.2, add_neg_cancel]
  have hcNe : (1 : K) - (2 : K) ^ (m - 1) ≠ 0 := by
    intro h0
    have hEq : ((2 ^ (m - 1) : ℕ) : K) = (1 : K) := by
      push_cast; exact (sub_eq_zero.mp h0).symm
    have hNat : 2 ^ (m - 1) = 1 := Nat.cast_injective (R := K) (by simpa using hEq)
    have hGe : 4 ≤ 2 ^ (m - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega
  have hGeq : (fun n : ℕ => f n + (chainUnip m (1 : K) ^ n) ⟨0, hmPos⟩ ⟨0, hmPos⟩ -
        (chainUnip m (2 : K) ^ n) ⟨0, hmPos⟩ ⟨0, hmPos⟩) =
      (fun n : ℕ => f n + ((1 : K) - (2 : K) ^ (m - 1)) * (n.choose (m - 1) : K)) := by
    funext n
    rw [chainUnip_pow_entry00 hm3 1 n, chainUnip_pow_entry00 hm3 2 n, one_pow]
    ring
  have hAnn := annihilator_append_choose_rootMult_ge hpNe hAnnP hm3 hpm hcNe
  refine ⟨o₀, ho₀, ?_, ?_, ?_, chainUnip_det (by omega) 1, chainUnip_det (by omega) 2, ?_, ?_⟩
  · intro p' hp'
    exact blockSum_preserves_prem inc _ _ _ _ (hPremConn p' hp').1
      (fun e _ => hIncNE e) (hPremConn p' hp').2 (hPremBase p' hp') (hBlkPrem p' hp')
  · unfold evalFullTNK
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc T₁ ∅ emptyLegAssign + evalFullTNK inc blk₁ ∅ emptyLegAssign = _
    rw [hBlkFull₁, add_zero]; rfl
  · unfold evalFullTNK
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc T₂ ∅ emptyLegAssign + evalFullTNK inc blk₂ ∅ emptyLegAssign = _
    rw [hBlkFull₂, add_zero]; rfl
  · intro q hq hAnnQ
    rw [hGeq] at hAnnQ
    exact hAnn.1 q hq hAnnQ
  · intro k lam hk hAnnTors
    rw [hGeq] at hAnnTors
    exact hAnn.2 k lam hk hAnnTors

/-! ### 4d. Explicit Two-Cap Hypergraphs Failing EVERY Single-Cap Parity Test (`twoCap_fails_all_singleCap_parity`) -/

/-- 4-site two-cap hypergraph (`0 = F, 1 = G, 2 = O₁, 3 = O₂`, ports `0 = u, 1 = v`). -/
def twoCap4Inc : Fin 4 → Finset (Fin 2) := fun _ => {0, 1}

/-- 5 premises `{G}, {O₁}, {O₂}, {F, O₁}, {F, O₂}` on `twoCap4Inc`. -/
def twoCap4Prem : Finset (Finset (Fin 4) × Finset (Fin 2)) :=
  {({1}, {0, 1}), ({2}, {0, 1}), ({3}, {0, 1}), ({0, 2}, {0, 1}), ({0, 3}, {0, 1})}

/-- 7-site two-cap hypergraph with genuine base gap (`0 = F, 1 = G, 2 = O₁, 3 = O₂, 4 = A, 5 = B, 6 = D`). -/
def twoCap7Inc : Fin 7 → Finset (Fin 2) := fun _ => {0, 1}

/-- 8 premises `{G}, {O₁}, {O₂}, {F, O₁}, {F, O₂}, {A, B}, {A, D}, {B, D}` on `twoCap7Inc`. -/
def twoCap7Prem : Finset (Finset (Fin 7) × Finset (Fin 2)) :=
  {({1}, {0, 1}), ({2}, {0, 1}), ({3}, {0, 1}), ({0, 2}, {0, 1}), ({0, 3}, {0, 1}),
   ({4, 5}, {0, 1}), ({4, 6}, {0, 1}), ({5, 6}, {0, 1})}

/-- Indicator vector on `Fin 4` over `ℤ`. -/
def twoCapInd4 (A : Finset (Fin 4)) : Fin 4 → ℤ := fun i => if i ∈ A then 1 else 0

/-- **HEADLINE THEOREM 4B (`twoCap_fails_all_singleCap_parity`):**
1. On the 4-site integrally span-saturated, port-disconnecting hypergraph `(twoCap4Inc, twoCap4Prem)`
   with scope `S = {0, 1}`, **NO** single-cap parity witness `EvenOffCapOddOnScope` (Module #138)
   exists for ANY `o : Fin 4` and ANY `W : Finset (Fin 4)` — yet `MaskedCarrierHypotheses` HOLDS
   with `F = 0, C = {2, 3}` (so `twoCap_unipotent_block_injection` applies!).
2. On the 7-site extension `(twoCap7Inc, twoCap7Prem)`, **NO** single-cap parity witness
   `EvenOffCapOddOnScope` exists for ANY `o : Fin 7` and ANY `W : Finset (Fin 7)`,
   `MaskedCarrierHypotheses` STILL holds with `F = 0, C = {2, 3}`, AND there is a genuine base
   rational separating twin with full targets `-1 ≠ +1` agreeing on all 8 premises! -/
theorem twoCap_fails_all_singleCap_parity :
    (∀ (o : Fin 4) (W : Finset (Fin 4)), ¬ EvenOffCapOddOnScope twoCap4Inc twoCap4Prem {0, 1} 0 1 o W) ∧
    MaskedCarrierHypotheses twoCap4Inc twoCap4Prem {0, 1} 0 {2, 3} 0 1 ∧
    (∀ e : Fin 4, twoCapInd4 {0, 1} e = twoCapInd4 {1} e + twoCapInd4 {0, 2} e - twoCapInd4 {2} e) ∧
    (({0, 1} : Finset (Fin 4)).biUnion twoCap4Inc) \ {0, 1} = ∅ ∧
    (∀ (o : Fin 7) (W : Finset (Fin 7)), ¬ EvenOffCapOddOnScope twoCap7Inc twoCap7Prem {0, 1} 0 1 o W) ∧
    MaskedCarrierHypotheses twoCap7Inc twoCap7Prem {0, 1} 0 {2, 3} 0 1 ∧
    (∃ (T₁ T₂ : ∀ e : Fin 7, HNTensorK ℚ (fun _ : Fin 2 => PUnit) (twoCap7Inc e)),
      (∀ p ∈ twoCap7Prem, evalSubTNK twoCap7Inc T₁ p.1 p.2 = evalSubTNK twoCap7Inc T₂ p.1 p.2) ∧
      evalFullTNK twoCap7Inc T₁ ∅ emptyLegAssign = -1 ∧
      evalFullTNK twoCap7Inc T₂ ∅ emptyLegAssign = 1) := by
  have hSingleElim : ∀ {α : Type} [DecidableEq α] {W : Finset α} {a : α},
      (W ∩ {a}).card % 2 = 0 → a ∉ W := by
    intro α _ W a hMod ha
    have hEq : W ∩ {a} = {a} := by ext x; simp [ha]
    rw [hEq, Finset.card_singleton] at hMod; omega
  have hPairElim : ∀ {α : Type} [DecidableEq α] {W : Finset α} {a b : α},
      b ∉ W → (W ∩ {a, b}).card % 2 = 0 → a ∉ W := by
    intro α _ W a b hb hMod ha
    have hEq : W ∩ {a, b} = {a} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxW, rfl | rfl⟩; exact rfl; exact absurd hxW hb
      · rintro rfl; exact ⟨ha, Or.inl rfl⟩
    rw [hEq, Finset.card_singleton] at hMod; omega
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · -- 1. No single-cap parity on `twoCap4Inc`
    intro o W hE
    have hoNotS : o ∉ ({0, 1} : Finset (Fin 4)) := hE.o_not_mem_S
    have h1NotW : (1 : Fin 4) ∉ W := hSingleElim (hE.even_off_cap ({1}, {0, 1}) (by decide)
      (fun h => hoNotS (by simp at h; subst h; decide)))
    have h0NotW : (0 : Fin 4) ∉ W := by
      fin_cases o
      · exact absurd (by decide) hoNotS
      · exact absurd (by decide) hoNotS
      · have h3NotW : (3 : Fin 4) ∉ W := hSingleElim (hE.even_off_cap ({3}, {0, 1}) (by decide) (by decide))
        exact hPairElim h3NotW (hE.even_off_cap ({0, 3}, {0, 1}) (by decide) (by decide))
      · have h2NotW : (2 : Fin 4) ∉ W := hSingleElim (hE.even_off_cap ({2}, {0, 1}) (by decide) (by decide))
        exact hPairElim h2NotW (hE.even_off_cap ({0, 2}, {0, 1}) (by decide) (by decide))
    have hEmpty : W ∩ {0, 1} = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hxW, rfl | rfl⟩; exact h0NotW hxW; exact h1NotW hxW
    have hOdd := hE.odd_on_S
    rw [hEmpty, Finset.card_empty] at hOdd; omega
  · -- 2. `MaskedCarrierHypotheses` on `twoCap4Inc`
    refine ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨2, by decide⟩, by decide,
      fun o _ => ⟨by simp [twoCap4Inc], by simp [twoCap4Inc]⟩, ?_⟩
    intro p hp h0p
    simp only [twoCap4Prem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact absurd h0p (by decide)
    · exact absurd h0p (by decide)
    · exact absurd h0p (by decide)
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
  · -- 3. Integral span saturation
    intro e; fin_cases e <;> decide
  · -- 4. No single-cap parity on `twoCap7Inc`
    intro o W hE
    have hoNotS : o ∉ ({0, 1} : Finset (Fin 7)) := hE.o_not_mem_S
    have h1NotW : (1 : Fin 7) ∉ W := hSingleElim (hE.even_off_cap ({1}, {0, 1}) (by decide)
      (fun h => hoNotS (by simp at h; subst h; decide)))
    have h0NotW : (0 : Fin 7) ∉ W := by
      by_cases ho2 : o = 2
      · subst ho2
        have h3NotW : (3 : Fin 7) ∉ W := hSingleElim (hE.even_off_cap ({3}, {0, 1}) (by decide) (by decide))
        exact hPairElim h3NotW (hE.even_off_cap ({0, 3}, {0, 1}) (by decide) (by decide))
      · have h2NotW : (2 : Fin 7) ∉ W := hSingleElim (hE.even_off_cap ({2}, {0, 1}) (by decide) (by simp [ho2]))
        exact hPairElim h2NotW (hE.even_off_cap ({0, 2}, {0, 1}) (by decide) (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hoNotS (by rw [h]; decide), ho2⟩))
    have hEmpty : W ∩ {0, 1} = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hxW, rfl | rfl⟩; exact h0NotW hxW; exact h1NotW hxW
    have hOdd := hE.odd_on_S
    rw [hEmpty, Finset.card_empty] at hOdd; omega
  · -- 5. `MaskedCarrierHypotheses` on `twoCap7Inc`
    refine ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨2, by decide⟩, by decide,
      fun o _ => ⟨by simp [twoCap7Inc], by simp [twoCap7Inc]⟩, ?_⟩
    intro p hp h0p
    simp only [twoCap7Prem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h0p (by decide)
    · exact absurd h0p (by decide)
    · exact absurd h0p (by decide)
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact absurd h0p (by decide)
    · exact absurd h0p (by decide)
    · exact absurd h0p (by decide)
  · -- 6. Genuine base twin with full targets `-1 ≠ +1` on `twoCap7Inc`
    let T₁ : ∀ e : Fin 7, HNTensorK ℚ (fun _ : Fin 2 => PUnit) (twoCap7Inc e) :=
      fun e _ => if e.val ≥ 4 then -1 else 1
    let T₂ : ∀ e : Fin 7, HNTensorK ℚ (fun _ : Fin 2 => PUnit) (twoCap7Inc e) :=
      fun _ _ => 1
    refine ⟨T₁, T₂, ?_, ?_, ?_⟩
    · intro p hp; funext x
      rw [evalSubTNK_dim1, evalSubTNK_dim1, Finset.prod_const_one]
      simp only [twoCap7Prem, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [T₁]
      · simp [T₁]
      · simp [T₁]
      · rw [Finset.prod_pair (by decide)]; norm_num [T₁]
      · rw [Finset.prod_pair (by decide)]; norm_num [T₁]
      · rw [Finset.prod_pair (by decide)]; norm_num [T₁]
      · rw [Finset.prod_pair (by decide)]; norm_num [T₁]
      · rw [Finset.prod_pair (by decide)]; norm_num [T₁]
    · unfold evalFullTNK
      rw [evalSubTNK_dim1, Fin.prod_univ_seven]; norm_num [T₁]
    · unfold evalFullTNK
      rw [evalSubTNK_dim1, Finset.prod_const_one]

end Part4TwoCapUnipotentNoGo

/-! ==========================================================================
## Part 5 — Dumbbell Bridge Width-3 Compression & Two-Sided Open Unbounded Rank
========================================================================== -/

section Part5DumbbellBridge

/-! ### 5a. Explicit Field-Generic Rank-3 Bridge Compression & Sharpness -/

/-- **Explicit Rank-3 Bridge Compression (`bridge_rank3_compression`):**
Over **EVERY** field `K` and ANY `K`-vector spaces `A, B`: given finitely many pairs
`(a s, b s) : A × B` and linear functionals `l₀, l₁ : A →ₗ[K] K`, `r₀, r₁ : B →ₗ[K] K` whose
two full pairings `l₀ u₀` and `l₁ u₁` differ (`l₀ u₀ ≠ l₁ u₁`), there exist **3** pairs
`(a' k, b' k)` (`k : Fin 3`) reproducing ALL FOUR slices `u₀ = Z r₀`, `u₁ = Z r₁`, `v₀ = l₀ Z`,
and `v₁ = l₁ Z` identically! -/
theorem bridge_rank3_compression {K A B ι : Type} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [Fintype ι]
    (a : ι → A) (b : ι → B)
    (l₀ l₁ : A →ₗ[K] K) (r₀ r₁ : B →ₗ[K] K)
    (hSep : l₀ (∑ s : ι, r₀ (b s) • a s) ≠ l₁ (∑ s : ι, r₁ (b s) • a s)) :
    ∃ (a' : Fin 3 → A) (b' : Fin 3 → B),
      (∑ k : Fin 3, r₀ (b' k) • a' k) = ∑ s : ι, r₀ (b s) • a s ∧
      (∑ k : Fin 3, r₁ (b' k) • a' k) = ∑ s : ι, r₁ (b s) • a s ∧
      (∑ k : Fin 3, l₀ (a' k) • b' k) = ∑ s : ι, l₀ (a s) • b s ∧
      (∑ k : Fin 3, l₁ (a' k) • b' k) = ∑ s : ι, l₁ (a s) • b s := by
  classical
  -- Helper assuming `l₀ u₀ ≠ 0`.
  have hCase0 : ∀ (L₀ L₁ : A →ₗ[K] K) (R₀ R₁ : B →ₗ[K] K),
      L₀ (∑ s : ι, R₀ (b s) • a s) ≠ 0 →
      ∃ (a' : Fin 3 → A) (b' : Fin 3 → B),
        (∑ k : Fin 3, R₀ (b' k) • a' k) = ∑ s : ι, R₀ (b s) • a s ∧
        (∑ k : Fin 3, R₁ (b' k) • a' k) = ∑ s : ι, R₁ (b s) • a s ∧
        (∑ k : Fin 3, L₀ (a' k) • b' k) = ∑ s : ι, L₀ (a s) • b s ∧
        (∑ k : Fin 3, L₁ (a' k) • b' k) = ∑ s : ι, L₁ (a s) • b s := by
    intro L₀ L₁ R₀ R₁ ht0
    let u₀ : A := ∑ s : ι, R₀ (b s) • a s
    let u₁ : A := ∑ s : ι, R₁ (b s) • a s
    let v₀ : B := ∑ s : ι, L₀ (a s) • b s
    let v₁ : B := ∑ s : ι, L₁ (a s) • b s
    let t₀ : K := L₀ u₀
    have hPair : ∀ (L : A →ₗ[K] K) (R : B →ₗ[K] K),
        L (∑ s : ι, R (b s) • a s) = R (∑ s : ι, L (a s) • b s) := fun L R => by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hR0v0 : R₀ v₀ = t₀ := (hPair L₀ R₀).symm
    have hL0u1 : L₀ u₁ = R₁ v₀ := hPair L₀ R₁
    have hL1u0 : L₁ u₀ = R₀ v₁ := hPair L₁ R₀
    have hL1u1 : L₁ u₁ = R₁ v₁ := hPair L₁ R₁
    let u₁' : A := u₁ - (t₀⁻¹ * R₁ v₀) • u₀
    let v₁' : B := v₁ - (t₀⁻¹ * L₁ u₀) • v₀
    have hL0u1' : L₀ u₁' = 0 := by
      dsimp only [u₁']
      rw [map_sub, map_smul, smul_eq_mul, hL0u1]
      change R₁ v₀ - (t₀⁻¹ * R₁ v₀) * t₀ = 0
      rw [mul_right_comm, inv_mul_cancel₀ ht0, one_mul, sub_self]
    have hR0v1' : R₀ v₁' = 0 := by
      dsimp only [v₁']
      rw [map_sub, map_smul, smul_eq_mul, hR0v0, ← hL1u0]
      rw [mul_right_comm, inv_mul_cancel₀ ht0, one_mul, sub_self]
    let δ : K := L₁ u₁'
    have hδEq : R₁ v₁' = δ := by
      dsimp only [δ, u₁', v₁']
      rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL1u1]
      ring
    by_cases hδ : δ ≠ 0
    · -- Rank 2 suffices when `δ ≠ 0`!
      refine ⟨![u₀, u₁', 0], ![t₀⁻¹ • v₀, δ⁻¹ • v₁', 0], ?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_smul, map_zero, smul_eq_mul,
          hR0v0, hR0v1', mul_zero, zero_smul, add_zero]
        rw [inv_mul_cancel₀ ht0, one_smul]
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_smul, map_zero, smul_eq_mul,
          hδEq, zero_smul, add_zero, inv_mul_cancel₀ hδ, one_smul, u₁']
        abel
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_zero, hL0u1', zero_mul, zero_smul, add_zero, smul_smul]
        change (t₀ * t₀⁻¹) • v₀ = v₀
        rw [mul_inv_cancel₀ ht0, one_smul]
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_zero, zero_smul, add_zero, smul_smul]
        change (L₁ u₀ * t₀⁻¹) • v₀ + (δ * δ⁻¹) • v₁' = v₁
        rw [mul_inv_cancel₀ hδ, one_smul, mul_comm (L₁ u₀)]
        dsimp only [v₁']; abel
    · push Not at hδ
      have hL1u1' : L₁ u₁' = 0 := hδ
      have hR1v1' : R₁ v₁' = 0 := hδEq.trans hδ
      -- Construct `β ∈ B` with `R₀ β = 0` and `R₁ β • u₁' = u₁'`!
      have hExBeta : ∃ β : B, R₀ β = 0 ∧ R₁ β • u₁' = u₁' := by
        by_cases hu : u₁' = 0
        · exact ⟨0, map_zero R₀, by rw [hu, smul_zero]⟩
        · have hDecomp : u₁' = ∑ s : ι, (R₁ (b s) - t₀⁻¹ * R₁ v₀ * R₀ (b s)) • a s := by
            dsimp only [u₁', u₁, u₀]
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro s _
            rw [sub_smul, smul_smul]
          have hExS : ∃ s : ι, R₁ (b s) - t₀⁻¹ * R₁ v₀ * R₀ (b s) ≠ 0 := by
            by_contra hall; push Not at hall
            apply hu; rw [hDecomp]
            exact Finset.sum_eq_zero fun s _ => by rw [hall s, zero_smul]
          rcases hExS with ⟨s₁, hs₁⟩
          let c : K := R₁ (b s₁) - t₀⁻¹ * R₁ v₀ * R₀ (b s₁)
          let β : B := c⁻¹ • (b s₁ - (t₀⁻¹ * R₀ (b s₁)) • v₀)
          refine ⟨β, ?_, ?_⟩
          · dsimp only [β]
            rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, hR0v0]
            have h0 : R₀ (b s₁) - t₀⁻¹ * R₀ (b s₁) * t₀ = 0 := by
              rw [mul_right_comm, inv_mul_cancel₀ ht0, one_mul, sub_self]
            rw [h0, mul_zero]
          · have hR1β : R₁ β = 1 := by
              dsimp only [β]
              rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
              have hEqC : R₁ (b s₁) - t₀⁻¹ * R₀ (b s₁) * R₁ v₀ = c := by dsimp only [c]; ring
              rw [hEqC, inv_mul_cancel₀ hs₁]
            rw [hR1β, one_smul]
      -- Construct `α ∈ A` with `L₀ α = 0` and `L₁ α • v₁' = v₁'`!
      have hExAlpha : ∃ α : A, L₀ α = 0 ∧ L₁ α • v₁' = v₁' := by
        by_cases hv : v₁' = 0
        · exact ⟨0, map_zero L₀, by rw [hv, smul_zero]⟩
        · have hDecomp : v₁' = ∑ s : ι, (L₁ (a s) - t₀⁻¹ * L₁ u₀ * L₀ (a s)) • b s := by
            dsimp only [v₁', v₁, v₀]
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro s _
            rw [sub_smul, smul_smul]
          have hExS : ∃ s : ι, L₁ (a s) - t₀⁻¹ * L₁ u₀ * L₀ (a s) ≠ 0 := by
            by_contra hall; push Not at hall
            apply hv; rw [hDecomp]
            exact Finset.sum_eq_zero fun s _ => by rw [hall s, zero_smul]
          rcases hExS with ⟨s₂, hs₂⟩
          let c : K := L₁ (a s₂) - t₀⁻¹ * L₁ u₀ * L₀ (a s₂)
          let α : A := c⁻¹ • (a s₂ - (t₀⁻¹ * L₀ (a s₂)) • u₀)
          refine ⟨α, ?_, ?_⟩
          · dsimp only [α]
            rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
            change c⁻¹ * (L₀ (a s₂) - t₀⁻¹ * L₀ (a s₂) * t₀) = 0
            have h0 : L₀ (a s₂) - t₀⁻¹ * L₀ (a s₂) * t₀ = 0 := by
              rw [mul_right_comm, inv_mul_cancel₀ ht0, one_mul, sub_self]
            rw [h0, mul_zero]
          · have hL1α : L₁ α = 1 := by
              dsimp only [α]
              rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
              have hEqC : L₁ (a s₂) - t₀⁻¹ * L₀ (a s₂) * L₁ u₀ = c := by dsimp only [c]; ring
              rw [hEqC, inv_mul_cancel₀ hs₂]
            rw [hL1α, one_smul]
      rcases hExBeta with ⟨β, hR0β, hR1β⟩
      rcases hExAlpha with ⟨α, hL0α, hL1α⟩
      refine ⟨![u₀, u₁', α], ![t₀⁻¹ • v₀, β, v₁'], ?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_smul, smul_eq_mul,
          hR0v0, hR0β, hR0v1', zero_smul, add_zero]
        rw [inv_mul_cancel₀ ht0, one_smul]
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_smul, smul_eq_mul,
          hR1β, hR1v1', zero_smul, add_zero, u₁']
        abel
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hL0u1', hL0α, zero_smul, add_zero, smul_smul]
        change (t₀ * t₀⁻¹) • v₀ = v₀
        rw [mul_inv_cancel₀ ht0, one_smul]
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hL1u1', hL1α, zero_smul, add_zero, smul_smul]
        rw [mul_comm (L₁ u₀)]
        dsimp only [v₁']; abel
  by_cases ht0 : l₀ (∑ s : ι, r₀ (b s) • a s) ≠ 0
  · exact hCase0 l₀ l₁ r₀ r₁ ht0
  · push Not at ht0
    have ht1 : l₁ (∑ s : ι, r₁ (b s) • a s) ≠ 0 := by rw [ht0] at hSep; exact hSep.symm
    rcases hCase0 l₁ l₀ r₁ r₀ ht1 with ⟨a', b', h1, h2, h3, h4⟩
    exact ⟨a', b', h2, h1, h4, h3⟩

/-- Sharpness of the fixed-data linear rank-3 completion bound (`15c-dumbbell.md`): ANY completion
`!![1, 0, 0; 0, 0, 1; 0, 1, x]` of the first two rows & columns has determinant `-1 ≠ 0`! -/
theorem bridge_completion_sharp_three (K : Type) [Field K] (x : K) :
    (!![(1 : K), 0, 0; 0, 0, 1; 0, 1, x]).det = -1 ∧
    (!![(1 : K), 0, 0; 0, 0, 1; 0, 1, x]).det ≠ 0 := by
  have hDet : (!![(1 : K), 0, 0; 0, 0, 1; 0, 1, x]).det = -1 := by
    rw [Matrix.det_fin_three]; simp
  exact ⟨hDet, by rw [hDet]; exact neg_ne_zero.mpr one_ne_zero⟩

/-! ### 5b. Dumbbell Hypergraph `dumbbellInc m n` & Bridge Width-3 Theorem (`dumbbell_bridge_width_three`) -/

/-- Sites of the dumbbell graph `C_m — C_n`: `Sum.inl i` (`i : Fin m`) on the left cycle (root
`Sum.inl 0`) and `Sum.inr j` (`j : Fin n`) on the right cycle (root `Sum.inr 0`). -/
abbrev DumbbellSite (m n : ℕ) : Type := Fin m ⊕ Fin n

/-- Legs of `C_m — C_n`: `none` is the bridge edge between `inl 0` and `inr 0`; `some (inl i)`
are left-cycle edges; `some (inr j)` are right-cycle edges. -/
abbrev DumbbellLeg (m n : ℕ) : Type := Option (Fin m ⊕ Fin n)

/-- Incidence map of the dumbbell graph `C_m — C_n`. -/
def dumbbellInc (m n : ℕ) [NeZero m] [NeZero n] : DumbbellSite m n → Finset (DumbbellLeg m n)
  | Sum.inl i => (if i = 0 then {none} else ∅) ∪ {some (Sum.inl i), some (Sum.inl (i + 1))}
  | Sum.inr j => (if j = 0 then {none} else ∅) ∪ {some (Sum.inr j), some (Sum.inr (j + 1))}

/-- Left lobe `C_m` site set. -/
def leftLobe (m n : ℕ) : Finset (DumbbellSite m n) := Finset.univ.image Sum.inl

/-- Right lobe `C_n` site set. -/
def rightLobe (m n : ℕ) : Finset (DumbbellSite m n) := Finset.univ.image Sum.inr

/-- Every premise meeting both lobes closes at least one full lobe (`15c-dumbbell.md`). -/
def EveryCrossInputClosesALobe (m n : ℕ) (P : Finset (Finset (DumbbellSite m n))) : Prop :=
  ∀ S ∈ P, (S ∩ leftLobe m n).Nonempty → (S ∩ rightLobe m n).Nonempty →
    leftLobe m n ⊆ S ∨ rightLobe m n ⊆ S

private lemma dumbbell_none_mem_iff {m n : ℕ} [NeZero m] [NeZero n] (e : DumbbellSite m n) :
    (none : DumbbellLeg m n) ∈ dumbbellInc m n e ↔ e = Sum.inl 0 ∨ e = Sum.inr 0 := by
  cases e with
  | inl i => by_cases hi : i = 0 <;> simp [dumbbellInc, hi]
  | inr j => by_cases hj : j = 0 <;> simp [dumbbellInc, hj]

private lemma dumbbell_left_right_leg_disjoint {m n : ℕ} [NeZero m] [NeZero n]
    (i : Fin m) (j : Fin n) (l : DumbbellLeg m n)
    (hl1 : l ∈ dumbbellInc m n (Sum.inl i)) (hl2 : l ∈ dumbbellInc m n (Sum.inr j)) :
    l = none ∧ i = 0 ∧ j = 0 := by
  cases l with
  | none =>
    have h1 := (dumbbell_none_mem_iff (Sum.inl i)).mp hl1
    have h2 := (dumbbell_none_mem_iff (Sum.inr j)).mp hl2
    simp only [Sum.inl.injEq, reduceCtorEq, or_false, Sum.inr.injEq, false_or] at h1 h2
    exact ⟨rfl, h1, h2⟩
  | some x =>
    cases x with
    | inl a =>
      by_cases hj : j = 0 <;> simp [dumbbellInc, hj] at hl2
    | inr b =>
      by_cases hi : i = 0 <;> simp [dumbbellInc, hi] at hl1

private lemma dumbbell_conn_crossing_has_roots {m n : ℕ} [NeZero m] [NeZero n]
    {S : Finset (DumbbellSite m n)} (hConn : IsFactorConn (dumbbellInc m n) S)
    (hL : (S ∩ leftLobe m n).Nonempty) (hR : (S ∩ rightLobe m n).Nonempty) :
    Sum.inl (0 : Fin m) ∈ S ∧ Sum.inr (0 : Fin n) ∈ S := by
  rcases hL with ⟨u, hu⟩
  rcases Finset.mem_inter.mp hu with ⟨huS, huL⟩
  rcases Finset.mem_image.mp huL with ⟨i₀, _, rfl⟩
  rcases hR with ⟨v, hv⟩
  rcases Finset.mem_inter.mp hv with ⟨hvS, hvR⟩
  rcases Finset.mem_image.mp hvR with ⟨j₀, _, rfl⟩
  have hPath := hConn.2 (Sum.inl i₀) huS (Sum.inr j₀) hvS
  have hStep : ∀ {a b : DumbbellSite m n},
      Relation.ReflTransGen
        (fun u v => u ∈ S ∧ v ∈ S ∧ FactorAdj (dumbbellInc m n) u v) a b →
      a.isLeft → b.isRight → Sum.inl (0 : Fin m) ∈ S ∧ Sum.inr (0 : Fin n) ∈ S := by
    intro a b hp
    induction hp with
    | refl => intro h1 h2; cases a <;> simp at h1 h2
    | @tail x y _ hxy ih =>
      intro ha hy
      cases hx : x with
      | inl ix =>
        cases hy' : y with
        | inl _ => simp [hy'] at hy
        | inr jy =>
          rcases hxy with ⟨hxS, hyS, ⟨l, hl⟩⟩
          rw [hx] at hxS; rw [hy'] at hyS; rw [hx, hy'] at hl
          rcases Finset.mem_inter.mp hl with ⟨hl1, hl2⟩
          rcases dumbbell_left_right_leg_disjoint ix jy l hl1 hl2 with ⟨_, rfl, rfl⟩
          exact ⟨hxS, hyS⟩
      | inr jx => exact ih ha (by simp [hx])
  exact hStep hPath rfl rfl

/-- Replace ONLY the bridge wire domain `Dom none` by `BNew`, keeping all lobe wire domains identical. -/
def replaceBridgeDom {m n : ℕ} (Dom : DumbbellLeg m n → Type) (BNew : Type) : DumbbellLeg m n → Type
  | none => BNew
  | some x => Dom (some x)

instance instFintypeReplaceBridgeDom {m n : ℕ} (Dom : DumbbellLeg m n → Type)
    [∀ l, Fintype (Dom l)] (BNew : Type) [Fintype BNew] :
    ∀ l : DumbbellLeg m n, Fintype (replaceBridgeDom Dom BNew l)
  | none => inferInstanceAs (Fintype BNew)
  | some x => inferInstanceAs (Fintype (Dom (some x)))

instance instDecEqReplaceBridgeDom {m n : ℕ} (Dom : DumbbellLeg m n → Type)
    [∀ l, DecidableEq (Dom l)] (BNew : Type) [DecidableEq BNew] :
    ∀ l : DumbbellLeg m n, DecidableEq (replaceBridgeDom Dom BNew l)
  | none => inferInstanceAs (DecidableEq BNew)
  | some x => inferInstanceAs (DecidableEq (Dom (some x)))

/-- Extract the `s`-th bridge slice of a root tensor `T (Sum.inl 0)` or `T (Sum.inr 0)`. -/
private def rootSlice {K : Type} {m n : ℕ} [NeZero m] [NeZero n] {Dom : DumbbellLeg m n → Type}
    (r : DumbbellSite m n) (_hrNone : none ∈ dumbbellInc m n r)
    (Tr : HNTensorK K Dom (dumbbellInc m n r)) (s : Dom none) :
    LegAssign Dom (dumbbellInc m n r \ {none}) → K :=
  fun y => Tr (fun l =>
    if h : l.val = none then cast (by rw [h]) s
    else y ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, by simpa using h⟩⟩)

/-- Clean typed root-tensor assembler (taking `hrNone : none ∈ dumbbellInc m n r`). -/
private def mkRootTensor' {K : Type} {m n : ℕ} [NeZero m] [NeZero n] {Dom : DumbbellLeg m n → Type}
    {BNew : Type} (r : DumbbellSite m n) (hrNone : none ∈ dumbbellInc m n r)
    (f : BNew → LegAssign Dom (dumbbellInc m n r \ {none}) → K) :
    HNTensorK K (replaceBridgeDom Dom BNew) (dumbbellInc m n r) :=
  fun x =>
    f (x ⟨none, hrNone⟩) (fun l =>
      match hlv : l.val with
      | none => absurd (Finset.mem_sdiff.mp l.2).2 (by simp [hlv])
      | some a => x ⟨some a, hlv ▸ (Finset.mem_sdiff.mp l.2).1⟩)

/-- Transport a non-root site tensor from `Dom` to `replaceBridgeDom Dom BNew` identically! -/
private def keepNonRootTensor {K : Type} {m n : ℕ} [NeZero m] [NeZero n] {Dom : DumbbellLeg m n → Type}
    {BNew : Type} (e : DumbbellSite m n) (heNone : none ∉ dumbbellInc m n e)
    (Te : HNTensorK K Dom (dumbbellInc m n e)) :
    HNTensorK K (replaceBridgeDom Dom BNew) (dumbbellInc m n e) :=
  fun x => Te (fun l =>
    match hlv : l.val with
    | none => absurd (hlv ▸ l.2) heNone
    | some a => x ⟨some a, hlv ▸ l.2⟩)

/-- Linear evaluation functional of a one-sided subset `S` containing root `r` (with `none ∉ O`,
all other site tensors in `S` fixed, parameterized by the root slice `L : LegAssign Dom (inc r \ {none}) → K`). -/
private def oneSidedRootLinear {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (r : DumbbellSite m n) (S : Finset (DumbbellSite m n)) (hrS : r ∈ S)
    (hNoOtherNone : ∀ e ∈ S, e ≠ r → none ∉ dumbbellInc m n e)
    (O : Finset (DumbbellLeg m n)) (_hNoneO : none ∉ O) (x : LegAssign Dom O) :
    (LegAssign Dom (dumbbellInc m n r \ {none}) → K) →ₗ[K] K where
  toFun L :=
    ∑ w : LegAssign Dom ((S.biUnion (dumbbellInc m n)) \ insert none O),
      L (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨r, hrS, (Finset.mem_sdiff.mp l.2).1⟩,
           fun hm => by
             rcases Finset.mem_insert.mp hm with h1 | h2
             · exact (Finset.mem_sdiff.mp l.2).2 (Finset.mem_singleton.mpr h1)
             · exact h h2⟩⟩) *
      ∏ e : ↥(S.erase r), T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨e.val, (Finset.mem_erase.mp e.2).2, l.2⟩,
           fun hm => by
             rcases Finset.mem_insert.mp hm with h1 | h2
             · exact hNoOtherNone e.val (Finset.mem_erase.mp e.2).2 (Finset.mem_erase.mp e.2).1 (h1 ▸ l.2)
             · exact h h2⟩⟩)
  map_add' L₁ L₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [add_mul]
  map_smul' c L := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Factor `evalSubTNK` of a one-sided subset `S` containing root `r` (with `none` on its boundary)
through `oneSidedRootLinear`! -/
private lemma evalSubTNK_oneSidedRoot {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)]
    {BNew : Type} [Fintype BNew]
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (r : DumbbellSite m n) (hrNone : none ∈ dumbbellInc m n r)
    (f : BNew → LegAssign Dom (dumbbellInc m n r \ {none}) → K)
    (Tnew : ∀ e : DumbbellSite m n, HNTensorK K (replaceBridgeDom Dom BNew) (dumbbellInc m n e))
    (hTnewR : Tnew r = mkRootTensor' r hrNone f)
    (S : Finset (DumbbellSite m n)) (hrS : r ∈ S)
    (hNoOtherNone : ∀ e ∈ S, e ≠ r → none ∉ dumbbellInc m n e)
    (hTnewOther : ∀ e (heS : e ∈ S) (her : e ≠ r),
      Tnew e = keepNonRootTensor e (hNoOtherNone e heS her) (Tbase e))
    (O : Finset (DumbbellLeg m n)) (hNoneO : none ∉ O)
    (s : BNew) (x : LegAssign Dom O) :
    let x' : LegAssign (replaceBridgeDom Dom BNew) (insert none O) := fun l =>
      match hlv : l.val with
      | none => s
      | some a => x ⟨some a, by
          have hm := l.2; rw [hlv] at hm
          exact (Finset.mem_insert.mp hm).resolve_left (by simp)⟩
    evalSubTNK (dumbbellInc m n) Tnew S (insert none O) x' =
      oneSidedRootLinear Tbase r S hrS hNoOtherNone O hNoneO x (f s) := by
  intro x'
  unfold evalSubTNK oneSidedRootLinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  let IntS := (S.biUnion (dumbbellInc m n)) \ insert none O
  let eW : LegAssign Dom IntS ≃ LegAssign (replaceBridgeDom Dom BNew) IntS :=
    { toFun := fun w l => match hlv : l.val with
        | none => absurd (Finset.mem_insert_self none O) (hlv ▸ (Finset.mem_sdiff.mp l.2).2)
        | some a => w ⟨some a, hlv ▸ l.2⟩
      invFun := fun w l => match hlv : l.val with
        | none => absurd (Finset.mem_insert_self none O) (hlv ▸ (Finset.mem_sdiff.mp l.2).2)
        | some a => w ⟨some a, hlv ▸ l.2⟩
      left_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        cases lv with
        | none => exact absurd (Finset.mem_insert_self none O) (Finset.mem_sdiff.mp hlv).2
        | some a => rfl
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        cases lv with
        | none => exact absurd (Finset.mem_insert_self none O) (Finset.mem_sdiff.mp hlv).2
        | some a => rfl }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro w _
  let eE : ↥S ≃ Option ↥(S.erase r) :=
    { toFun := fun e =>
        if h : e.val = r then none else some ⟨e.val, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
      invFun := fun o => match o with
        | none => ⟨r, hrS⟩
        | some e => ⟨e.val, (Finset.mem_erase.mp e.2).2⟩
      left_inv := fun e => by
        by_cases h : e.val = r
        · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
        · simp only [h, ↓reduceDIte]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some e => simp [(Finset.mem_erase.mp e.2).1] }
  rw [← Equiv.prod_comp eE.symm, Fintype.prod_option]
  congr 1
  · -- Root `r` factor
    dsimp only [eE, Equiv.coe_fn_symm_mk]
    rw [hTnewR]; unfold mkRootTensor'
    have hMemIn : (none : DumbbellLeg m n) ∈ insert none O := Finset.mem_insert_self none O
    simp only [hMemIn, ↓reduceDIte]
    congr 1
    funext ⟨lv, hlv⟩
    cases lv with
    | none => exact absurd (Finset.mem_singleton_self none) (Finset.mem_sdiff.mp hlv).2
    | some a =>
      by_cases haO : (some a : DumbbellLeg m n) ∈ O
      · have haIn : (some a : DumbbellLeg m n) ∈ insert none O := Finset.mem_insert_of_mem haO
        simp [haO, haIn, x']
      · have haNotIn : (some a : DumbbellLeg m n) ∉ insert none O := by
          simp [haO]
        simp [haO, haNotIn, eW]
  · -- Remaining factors `e ∈ S.erase r`
    apply Finset.prod_congr rfl; intro e _
    dsimp only [eE, Equiv.coe_fn_symm_mk]
    have heS : e.val ∈ S := (Finset.mem_erase.mp e.2).2
    have her : e.val ≠ r := (Finset.mem_erase.mp e.2).1
    rw [hTnewOther e.val heS her]; unfold keepNonRootTensor
    congr 1; funext ⟨lv, hlv⟩
    cases lv with
    | none => exact absurd hlv (hNoOtherNone e.val heS her)
    | some a =>
      by_cases haO : (some a : DumbbellLeg m n) ∈ O
      · have haIn : (some a : DumbbellLeg m n) ∈ insert none O := Finset.mem_insert_of_mem haO
        simp [haO, haIn, x']
      · have haNotIn : (some a : DumbbellLeg m n) ∉ insert none O := by simp [haO]
        simp [haO, haNotIn, eW]

/-- Factor `evalSubTNK` of a crossing subset `S = S_L ∪ S_R` (`Sum.inl 0 ∈ S_L ⊆ leftLobe`,
`Sum.inr 0 ∈ S_R ⊆ rightLobe`, `O = O_L ∪ O_R` omitting `none`) across the bridge wire `none`! -/
private lemma evalSubTNK_crossing_split {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)]
    {BNew : Type} [Fintype BNew]
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (fL : BNew → LegAssign Dom (dumbbellInc m n (Sum.inl 0) \ {none}) → K)
    (fR : BNew → LegAssign Dom (dumbbellInc m n (Sum.inr 0) \ {none}) → K)
    (Tnew : ∀ e : DumbbellSite m n, HNTensorK K (replaceBridgeDom Dom BNew) (dumbbellInc m n e))
    (hTL : Tnew (Sum.inl 0) = mkRootTensor' (Sum.inl 0) (by simp [dumbbellInc]) fL)
    (hTR : Tnew (Sum.inr 0) = mkRootTensor' (Sum.inr 0) (by simp [dumbbellInc]) fR)
    (hTOther : ∀ e : DumbbellSite m n, (he1 : e ≠ Sum.inl 0) → (he2 : e ≠ Sum.inr 0) →
      Tnew e = keepNonRootTensor e (by intro h; rcases (dumbbell_none_mem_iff e).mp h with h1 | h2; exact he1 h1; exact he2 h2) (Tbase e))
    (SL SR : Finset (DumbbellSite m n))
    (hSLsub : SL ⊆ leftLobe m n) (hSRsub : SR ⊆ rightLobe m n)
    (hL0 : Sum.inl (0 : Fin m) ∈ SL) (hR0 : Sum.inr (0 : Fin n) ∈ SR)
    (OL OR : Finset (DumbbellLeg m n))
    (hOLsub : ∀ l ∈ OL, ∃ i : Fin m, l = some (Sum.inl i))
    (hORsub : ∀ l ∈ OR, ∃ j : Fin n, l = some (Sum.inr j))
    (xL : LegAssign Dom OL) (xR : LegAssign Dom OR) :
    have hNoL : ∀ e ∈ SL, e ≠ Sum.inl 0 → none ∉ dumbbellInc m n e := fun e heS her h => by
      rcases (dumbbell_none_mem_iff e).mp h with rfl | rfl
      · exact her rfl
      · rcases Finset.mem_image.mp (hSLsub heS) with ⟨_, _, hc⟩; cases hc
    have hNoR : ∀ e ∈ SR, e ≠ Sum.inr 0 → none ∉ dumbbellInc m n e := fun e heS her h => by
      rcases (dumbbell_none_mem_iff e).mp h with rfl | rfl
      · rcases Finset.mem_image.mp (hSRsub heS) with ⟨_, _, hc⟩; cases hc
      · exact her rfl
    have hNoneOL : none ∉ OL := fun h => by rcases hOLsub none h with ⟨_, hc⟩; cases hc
    have hNoneOR : none ∉ OR := fun h => by rcases hORsub none h with ⟨_, hc⟩; cases hc
    let x : LegAssign (replaceBridgeDom Dom BNew) (OL ∪ OR) := fun l =>
      match hlv : l.val with
      | none => absurd (hlv ▸ l.2) (by
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact hNoneOL h1
          · exact hNoneOR h2)
      | some (Sum.inl i) => xL ⟨some (Sum.inl i), by
          have hm := l.2; rw [hlv] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact h1
          · rcases hORsub _ h2 with ⟨_, hc⟩; cases hc⟩
      | some (Sum.inr j) => xR ⟨some (Sum.inr j), by
          have hm := l.2; rw [hlv] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases hOLsub _ h1 with ⟨_, hc⟩; cases hc
          · exact h2⟩
    evalSubTNK (dumbbellInc m n) Tnew (SL ∪ SR) (OL ∪ OR) x =
      ∑ s : BNew,
        oneSidedRootLinear Tbase (Sum.inl 0) SL hL0 hNoL OL hNoneOL xL (fL s) *
        oneSidedRootLinear Tbase (Sum.inr 0) SR hR0 hNoR OR hNoneOR xR (fR s) := by
  intro hNoL hNoR hNoneOL hNoneOR x
  have hDisjS : Disjoint SL SR := Finset.disjoint_left.mpr fun e heL heR => by
    rcases Finset.mem_image.mp (hSLsub heL) with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp (hSRsub heR) with ⟨_, _, hc⟩; cases hc
  let IntL := (SL.biUnion (dumbbellInc m n)) \ insert none OL
  let IntR := (SR.biUnion (dumbbellInc m n)) \ insert none OR
  let IntAll := ((SL ∪ SR).biUnion (dumbbellInc m n)) \ (OL ∪ OR)
  have hIntLType : ∀ l ∈ IntL, ∃ i : Fin m, l = some (Sum.inl i) := fun l hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hlBi, hlNot⟩
    rcases Finset.mem_biUnion.mp hlBi with ⟨e, heS, hle⟩
    rcases Finset.mem_image.mp (hSLsub heS) with ⟨i, _, rfl⟩
    cases l with
    | none => exact absurd (Finset.mem_insert_self none OL) hlNot
    | some a =>
      cases a with
      | inl i' => exact ⟨i', rfl⟩
      | inr j' => by_cases hi : i = 0 <;> simp [dumbbellInc, hi] at hle
  have hIntRType : ∀ l ∈ IntR, ∃ j : Fin n, l = some (Sum.inr j) := fun l hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hlBi, hlNot⟩
    rcases Finset.mem_biUnion.mp hlBi with ⟨e, heS, hle⟩
    rcases Finset.mem_image.mp (hSRsub heS) with ⟨j, _, rfl⟩
    cases l with
    | none => exact absurd (Finset.mem_insert_self none OR) hlNot
    | some a =>
      cases a with
      | inr j' => exact ⟨j', rfl⟩
      | inl i' => by_cases hj : j = 0 <;> simp [dumbbellInc, hj] at hle
  have hIntAllSplit : IntAll = insert none (IntL ∪ IntR) := by
    ext l
    simp only [IntAll, IntL, IntR, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union,
      Finset.mem_insert]
    cases l with
    | none =>
      simp only [true_or, iff_true]
      exact ⟨⟨Sum.inl 0, Or.inl hL0, by simp [dumbbellInc]⟩, not_or.mpr ⟨hNoneOL, hNoneOR⟩⟩
    | some a =>
      cases a with
      | inl i =>
        have hNotOR : (some (Sum.inl i) : DumbbellLeg m n) ∉ OR := fun h => by
          rcases hORsub _ h with ⟨_, hc⟩; cases hc
        have hNotSR : ¬ ∃ e ∈ SR, (some (Sum.inl i) : DumbbellLeg m n) ∈ dumbbellInc m n e := by
          rintro ⟨e, heR, hle⟩
          rcases Finset.mem_image.mp (hSRsub heR) with ⟨j, _, rfl⟩
          by_cases hj : j = 0 <;> simp [dumbbellInc, hj] at hle
        constructor
        · rintro ⟨⟨e, heL | heR, hle⟩, hNotO⟩
          · exact Or.inr (Or.inl ⟨⟨e, heL, hle⟩, fun h => by
              rcases h with hc | hO
              · cases hc
              · exact hNotO (Or.inl hO)⟩)
          · exact absurd ⟨e, heR, hle⟩ hNotSR
        · rintro (hc | ⟨⟨e, heL, hle⟩, hNotOL⟩ | ⟨⟨e, heR, hle⟩, _⟩)
          · cases hc
          · exact ⟨⟨e, Or.inl heL, hle⟩, not_or.mpr ⟨fun hO => hNotOL (Or.inr hO), hNotOR⟩⟩
          · exact absurd ⟨e, heR, hle⟩ hNotSR
      | inr j =>
        have hNotOL : (some (Sum.inr j) : DumbbellLeg m n) ∉ OL := fun h => by
          rcases hOLsub _ h with ⟨_, hc⟩; cases hc
        have hNotSL : ¬ ∃ e ∈ SL, (some (Sum.inr j) : DumbbellLeg m n) ∈ dumbbellInc m n e := by
          rintro ⟨e, heL, hle⟩
          rcases Finset.mem_image.mp (hSLsub heL) with ⟨i, _, rfl⟩
          by_cases hi : i = 0 <;> simp [dumbbellInc, hi] at hle
        constructor
        · rintro ⟨⟨e, heL | heR, hle⟩, hNotO⟩
          · exact absurd ⟨e, heL, hle⟩ hNotSL
          · exact Or.inr (Or.inr ⟨⟨e, heR, hle⟩, fun h => by
              rcases h with hc | hO
              · cases hc
              · exact hNotO (Or.inr hO)⟩)
        · rintro (hc | ⟨⟨e, heL, hle⟩, _⟩ | ⟨⟨e, heR, hle⟩, hNotOR⟩)
          · cases hc
          · exact absurd ⟨e, heL, hle⟩ hNotSL
          · exact ⟨⟨e, Or.inr heR, hle⟩, not_or.mpr ⟨hNotOL, fun hO => hNotOR (Or.inr hO)⟩⟩
  let eW : (BNew × LegAssign Dom IntL × LegAssign Dom IntR) ≃
      LegAssign (replaceBridgeDom Dom BNew) IntAll :=
    { toFun := fun ⟨s, wL, wR⟩ l =>
        match hlv : l.val with
        | none => s
        | some (Sum.inl i) =>
          wL ⟨some (Sum.inl i), by
            have hm : some (Sum.inl i) ∈ insert none (IntL ∪ IntR) := by
              rw [← hIntAllSplit, ← hlv]; exact l.2
            rcases Finset.mem_insert.mp hm with hc | hu
            · cases hc
            · rcases Finset.mem_union.mp hu with h1 | h2
              · exact h1
              · rcases hIntRType _ h2 with ⟨_, hc⟩; cases hc⟩
        | some (Sum.inr j) =>
          wR ⟨some (Sum.inr j), by
            have hm : some (Sum.inr j) ∈ insert none (IntL ∪ IntR) := by
              rw [← hIntAllSplit, ← hlv]; exact l.2
            rcases Finset.mem_insert.mp hm with hc | hu
            · cases hc
            · rcases Finset.mem_union.mp hu with h1 | h2
              · rcases hIntLType _ h1 with ⟨_, hc⟩; cases hc
              · exact h2⟩
      invFun := fun w =>
        (w ⟨none, by rw [hIntAllSplit]; exact Finset.mem_insert_self _ _⟩,
         fun l => match hlv : l.val with
           | none => absurd (Finset.mem_insert_self none OL) (hlv ▸ (Finset.mem_sdiff.mp l.2).2)
           | some a => w ⟨some a, by rw [hIntAllSplit]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hlv ▸ l.2))⟩,
         fun l => match hlv : l.val with
           | none => absurd (Finset.mem_insert_self none OR) (hlv ▸ (Finset.mem_sdiff.mp l.2).2)
           | some a => w ⟨some a, by rw [hIntAllSplit]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hlv ▸ l.2))⟩)
      left_inv := fun ⟨s, wL, wR⟩ => Prod.ext rfl (Prod.ext
        (funext fun ⟨lv, hlv⟩ => by
          rcases hIntLType lv hlv with ⟨i, rfl⟩; rfl)
        (funext fun ⟨lv, hlv⟩ => by
          rcases hIntRType lv hlv with ⟨j, rfl⟩; rfl))
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        cases lv with
        | none => rfl
        | some a => cases a <;> rfl }
  let eE : ↥(SL ∪ SR) ≃ (Option ↥(SL.erase (Sum.inl 0)) ⊕ Option ↥(SR.erase (Sum.inr 0))) :=
    { toFun := fun e =>
        if hL : e.val ∈ SL then
          if h0 : e.val = Sum.inl 0 then Sum.inl none
          else Sum.inl (some ⟨e.val, Finset.mem_erase.mpr ⟨h0, hL⟩⟩)
        else
          have hR : e.val ∈ SR := (Finset.mem_union.mp e.2).resolve_left hL
          if h0 : e.val = Sum.inr 0 then Sum.inr none
          else Sum.inr (some ⟨e.val, Finset.mem_erase.mpr ⟨h0, hR⟩⟩)
      invFun := fun s => match s with
        | Sum.inl none => ⟨Sum.inl 0, Finset.mem_union_left _ hL0⟩
        | Sum.inl (some e) => ⟨e.val, Finset.mem_union_left _ (Finset.mem_erase.mp e.2).2⟩
        | Sum.inr none => ⟨Sum.inr 0, Finset.mem_union_right _ hR0⟩
        | Sum.inr (some e) => ⟨e.val, Finset.mem_union_right _ (Finset.mem_erase.mp e.2).2⟩
      left_inv := fun e => by
        by_cases hL : e.val ∈ SL
        · by_cases h0 : e.val = Sum.inl 0
          · simp only [hL, ↓reduceDIte]; simp only [h0, ↓reduceDIte]; exact Subtype.ext h0.symm
          · simp only [hL, ↓reduceDIte]; simp only [h0, ↓reduceDIte]
        · by_cases h0 : e.val = Sum.inr 0
          · simp only [hL, ↓reduceDIte]; simp only [h0, ↓reduceDIte]; exact Subtype.ext h0.symm
          · simp only [hL, ↓reduceDIte]; simp only [h0, ↓reduceDIte]
      right_inv := fun s => by
        cases s with
        | inl o => cases o with
          | none => simp [hL0]
          | some e => simp [(Finset.mem_erase.mp e.2).1, (Finset.mem_erase.mp e.2).2]
        | inr o => cases o with
          | none =>
            have hNotL : Sum.inr (0 : Fin n) ∉ SL := Finset.disjoint_right.mp hDisjS hR0
            simp [hNotL]
          | some e =>
            have hNotL : e.val ∉ SL := Finset.disjoint_right.mp hDisjS (Finset.mem_erase.mp e.2).2
            simp [hNotL, (Finset.mem_erase.mp e.2).1] }
  unfold evalSubTNK
  change (∑ w : LegAssign (replaceBridgeDom Dom BNew) IntAll, _) = _
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro s _
  rw [Fintype.sum_prod_type]
  unfold oneSidedRootLinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro wL _
  apply Finset.sum_congr rfl; intro wR _
  rw [← Equiv.prod_comp eE.symm, Fintype.prod_sum_type, Fintype.prod_option, Fintype.prod_option]
  congr 1
  · congr 1
    · -- `Sum.inl 0`
      dsimp only [eE, Equiv.coe_fn_symm_mk]
      rw [hTL]; unfold mkRootTensor'
      have hNoneNotO : (none : DumbbellLeg m n) ∉ OL ∪ OR := by simp [hNoneOL, hNoneOR]
      simp only [hNoneNotO, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      congr 1; funext ⟨lv, hlv⟩
      have hL1 : lv ∈ dumbbellInc m n (Sum.inl 0) := (Finset.mem_sdiff.mp hlv).1
      cases lv with
      | none => exact absurd (Finset.mem_singleton_self none) (Finset.mem_sdiff.mp hlv).2
      | some a =>
        cases a with
        | inl i =>
          have hNotOR : (some (Sum.inl i) : DumbbellLeg m n) ∉ OR := fun h => by
            rcases hORsub _ h with ⟨_, hc⟩; cases hc
          by_cases haOL : (some (Sum.inl i) : DumbbellLeg m n) ∈ OL
          · simp [haOL, x]
          · simp [haOL, hNotOR]
        | inr j => simp [dumbbellInc] at hL1
    · -- `e ∈ SL.erase (Sum.inl 0)`
      apply Finset.prod_congr rfl; intro e _
      dsimp only [eE, Equiv.coe_fn_symm_mk]
      have heS : e.val ∈ SL := (Finset.mem_erase.mp e.2).2
      have heNeL : e.val ≠ Sum.inl 0 := (Finset.mem_erase.mp e.2).1
      have heNeR : e.val ≠ Sum.inr 0 := fun h => by
        rcases Finset.mem_image.mp (hSLsub heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc
      rw [hTOther e.val heNeL heNeR]; unfold keepNonRootTensor
      congr 1; funext ⟨lv, hlv⟩
      cases lv with
      | none => exact absurd hlv (hNoL e.val heS heNeL)
      | some a =>
        cases a with
        | inl i =>
          have hNotOR : (some (Sum.inl i) : DumbbellLeg m n) ∉ OR := fun h => by
            rcases hORsub _ h with ⟨_, hc⟩; cases hc
          by_cases haOL : (some (Sum.inl i) : DumbbellLeg m n) ∈ OL
          · simp [haOL, x]
          · simp [haOL, hNotOR, eW]
        | inr j =>
          rcases Finset.mem_image.mp (hSLsub heS) with ⟨i, _, hi⟩
          rw [← hi] at hlv; by_cases h0 : i = 0 <;> simp [dumbbellInc, h0] at hlv
  · congr 1
    · -- `Sum.inr 0`
      dsimp only [eE, Equiv.coe_fn_symm_mk]
      rw [hTR]; unfold mkRootTensor'
      have hNoneNotO : (none : DumbbellLeg m n) ∉ OL ∪ OR := by simp [hNoneOL, hNoneOR]
      simp only [hNoneNotO, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      congr 1; funext ⟨lv, hlv⟩
      have hR1 : lv ∈ dumbbellInc m n (Sum.inr 0) := (Finset.mem_sdiff.mp hlv).1
      cases lv with
      | none => exact absurd (Finset.mem_singleton_self none) (Finset.mem_sdiff.mp hlv).2
      | some a =>
        cases a with
        | inr j =>
          have hNotOL : (some (Sum.inr j) : DumbbellLeg m n) ∉ OL := fun h => by
            rcases hOLsub _ h with ⟨_, hc⟩; cases hc
          by_cases haOR : (some (Sum.inr j) : DumbbellLeg m n) ∈ OR
          · simp [haOR, x]
          · simp [haOR, hNotOL]
        | inl i => simp [dumbbellInc] at hR1
    · -- `e ∈ SR.erase (Sum.inr 0)`
      apply Finset.prod_congr rfl; intro e _
      dsimp only [eE, Equiv.coe_fn_symm_mk]
      have heS : e.val ∈ SR := (Finset.mem_erase.mp e.2).2
      have heNeR : e.val ≠ Sum.inr 0 := (Finset.mem_erase.mp e.2).1
      have heNeL : e.val ≠ Sum.inl 0 := fun h => by
        rcases Finset.mem_image.mp (hSRsub heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc
      rw [hTOther e.val heNeL heNeR]; unfold keepNonRootTensor
      congr 1; funext ⟨lv, hlv⟩
      cases lv with
      | none => exact absurd hlv (hNoR e.val heS heNeR)
      | some a =>
        cases a with
        | inr j =>
          have hNotOL : (some (Sum.inr j) : DumbbellLeg m n) ∉ OL := fun h => by
            rcases hOLsub _ h with ⟨_, hc⟩; cases hc
          by_cases haOR : (some (Sum.inr j) : DumbbellLeg m n) ∈ OR
          · simp [haOR, x]
          · simp [haOR, hNotOL, eW]
        | inl i =>
          rcases Finset.mem_image.mp (hSRsub heS) with ⟨j, _, hj⟩
          rw [← hj] at hlv; by_cases h0 : j = 0 <;> simp [dumbbellInc, h0] at hlv

/-- Transport `evalSubTNK` across equal wire-domain families, site sets, and open-leg sets. -/
private lemma evalSubTNK_cast_domain {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L)
    {D₁ D₂ : L → Type} [inst1 : ∀ l, Fintype (D₁ l)] [inst2 : ∀ l, Fintype (D₂ l)]
    (hD : D₁ = D₂)
    (F : ∀ e, HNTensorK K D₂ (inc e))
    {S₁ S₂ : Finset E} (hS : S₁ = S₂)
    {O₁ O₂ : Finset L} (hO : O₁ = O₂)
    (x₂ : LegAssign D₂ O₁) (y₁ : LegAssign D₁ O₂)
    (hxy : ∀ l : ↥O₂, cast (congrFun hD l.val) (y₁ l) = x₂ ⟨l.val, hO ▸ l.2⟩) :
    evalSubTNK inc F S₁ O₁ x₂ =
      evalSubTNK inc (cast (by rw [hD]) F : ∀ e, HNTensorK K D₁ (inc e)) S₂ O₂ y₁ := by
  subst hD; subst hS; subst hO
  have hInst : inst1 = inst2 := Subsingleton.elim _ _
  subst hInst
  congr 1; funext l; exact (hxy l).symm

set_option maxHeartbeats 400000 in
/-- **HEADLINE THEOREM 5A (`dumbbell_bridge_width_three`):**
Over **EVERY** field `K` (characteristic independent!) and ANY cycle sizes `m, n ≥ 1`:
whenever every factor-connected premise in `P` that meets both lobes of the dumbbell `C_m — C_n`
closes at least one lobe (`EveryCrossInputClosesALobe m n P`), ANY separating twin `(Dom, T₀, T₁)`
has a replacement separating twin on `replaceBridgeDom Dom (Fin 3)` (bridge width **`= 3`**,
**ALL** lobe wire dimensions and non-root site tensors completely unchanged!) that preserves
EVERY premise agreement in `P` and BOTH original full target values identically! -/
theorem dumbbell_bridge_width_three {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    (P : Finset (Finset (DumbbellSite m n)))
    (hConn : ∀ S ∈ P, IsFactorConn (dumbbellInc m n) S)
    (hClose : EveryCrossInputClosesALobe m n P)
    (Dom : DumbbellLeg m n → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (hPrem : ∀ S ∈ P,
      evalSubTNK (dumbbellInc m n) T₀ S (boundaryLegs (dumbbellInc m n) S) =
        evalSubTNK (dumbbellInc m n) T₁ S (boundaryLegs (dumbbellInc m n) S))
    (hSep : evalFullTNK (dumbbellInc m n) T₀ ∅ ≠ evalFullTNK (dumbbellInc m n) T₁ ∅) :
    ∃ (T₀' T₁' : ∀ e : DumbbellSite m n, HNTensorK K (replaceBridgeDom Dom (Fin 3)) (dumbbellInc m n e)),
      (∀ S ∈ P,
        evalSubTNK (dumbbellInc m n) T₀' S (boundaryLegs (dumbbellInc m n) S) =
          evalSubTNK (dumbbellInc m n) T₁' S (boundaryLegs (dumbbellInc m n) S)) ∧
      evalFullTNK (dumbbellInc m n) T₀' ∅ emptyLegAssign = evalFullTNK (dumbbellInc m n) T₀ ∅ emptyLegAssign ∧
      evalFullTNK (dumbbellInc m n) T₁' ∅ emptyLegAssign = evalFullTNK (dumbbellInc m n) T₁ ∅ emptyLegAssign ∧
      evalFullTNK (dumbbellInc m n) T₀' ∅ ≠ evalFullTNK (dumbbellInc m n) T₁' ∅ := by
  classical
  let LeftSlice := LegAssign Dom (dumbbellInc m n (Sum.inl 0) \ {none}) → K
  let RightSlice := LegAssign Dom (dumbbellInc m n (Sum.inr 0) \ {none}) → K
  let LeftPair := LeftSlice × LeftSlice
  let RightPair := RightSlice × RightSlice
  have hNoneL : none ∈ dumbbellInc m n (Sum.inl (0 : Fin m)) := by simp [dumbbellInc]
  have hNoneR : none ∈ dumbbellInc m n (Sum.inr (0 : Fin n)) := by simp [dumbbellInc]
  have hNoneOfNe : ∀ (e : DumbbellSite m n), e ≠ Sum.inl 0 → e ≠ Sum.inr 0 → none ∉ dumbbellInc m n e :=
    fun e h1 h2 h => by rcases (dumbbell_none_mem_iff e).mp h with rfl | rfl; exact h1 rfl; exact h2 rfl
  have hNoOtherL : ∀ S : Finset (DumbbellSite m n), S ⊆ leftLobe m n →
      ∀ e ∈ S, e ≠ Sum.inl 0 → none ∉ dumbbellInc m n e := fun S hS e heS heNe h => by
    rcases (dumbbell_none_mem_iff e).mp h with rfl | rfl
    · exact heNe rfl
    · rcases Finset.mem_image.mp (hS heS) with ⟨_, _, hc⟩; cases hc
  have hNoOtherR : ∀ S : Finset (DumbbellSite m n), S ⊆ rightLobe m n →
      ∀ e ∈ S, e ≠ Sum.inr 0 → none ∉ dumbbellInc m n e := fun S hS e heS heNe h => by
    rcases (dumbbell_none_mem_iff e).mp h with rfl | rfl
    · rcases Finset.mem_image.mp (hS heS) with ⟨_, _, hc⟩; cases hc
    · exact heNe rfl
  -- Subspace `A ≤ LeftPair` of pairs satisfying all one-sided left premises containing `Sum.inl 0`.
  let A : Submodule K LeftPair :=
    { carrier := { p | ∀ (S : Finset (DumbbellSite m n)), S ∈ P → (hSL : S ⊆ leftLobe m n) →
        (h0 : Sum.inl (0 : Fin m) ∈ S) →
        ∀ x : LegAssign Dom (boundaryLegs (dumbbellInc m n) S \ {none}),
          oneSidedRootLinear T₀ (Sum.inl 0) S h0 (hNoOtherL S hSL)
            (boundaryLegs (dumbbellInc m n) S \ {none}) (by simp) x p.1 =
          oneSidedRootLinear T₁ (Sum.inl 0) S h0 (hNoOtherL S hSL)
            (boundaryLegs (dumbbellInc m n) S \ {none}) (by simp) x p.2 }
      zero_mem' := fun _ _ _ _ _ => by simp
      add_mem' := by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hp hq S hSP hSL h0 x
        exact (map_add _ a1 b1).trans ((congrArg₂ (· + ·) (hp S hSP hSL h0 x) (hq S hSP hSL h0 x)).trans (map_add _ a2 b2).symm)
      smul_mem' := by
        rintro c ⟨a1, a2⟩ hp S hSP hSL h0 x
        exact (map_smul _ c a1).trans ((congrArg (c • ·) (hp S hSP hSL h0 x)).trans (map_smul _ c a2).symm) }
  -- Subspace `B ≤ RightPair` of pairs satisfying all one-sided right premises containing `Sum.inr 0`.
  let B : Submodule K RightPair :=
    { carrier := { p | ∀ (S : Finset (DumbbellSite m n)), S ∈ P → (hSR : S ⊆ rightLobe m n) →
        (h0 : Sum.inr (0 : Fin n) ∈ S) →
        ∀ x : LegAssign Dom (boundaryLegs (dumbbellInc m n) S \ {none}),
          oneSidedRootLinear T₀ (Sum.inr 0) S h0 (hNoOtherR S hSR)
            (boundaryLegs (dumbbellInc m n) S \ {none}) (by simp) x p.1 =
          oneSidedRootLinear T₁ (Sum.inr 0) S h0 (hNoOtherR S hSR)
            (boundaryLegs (dumbbellInc m n) S \ {none}) (by simp) x p.2 }
      zero_mem' := fun _ _ _ _ _ => by simp
      add_mem' := by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hp hq S hSP hSR h0 x
        exact (map_add _ a1 b1).trans ((congrArg₂ (· + ·) (hp S hSP hSR h0 x) (hq S hSP hSR h0 x)).trans (map_add _ a2 b2).symm)
      smul_mem' := by
        rintro c ⟨a1, a2⟩ hp S hSP hSR h0 x
        exact (map_smul _ c a1).trans ((congrArg (c • ·) (hp S hSP hSR h0 x)).trans (map_smul _ c a2).symm) }
  -- Helper: identify `Dom` with `replaceBridgeDom Dom (Dom none)` so `evalSubTNK_oneSidedRoot` and `evalSubTNK_crossing_split` apply to `T₀, T₁`!
  let eDom : ∀ l : DumbbellLeg m n, replaceBridgeDom Dom (Dom none) l ≃ Dom l
    | none => Equiv.refl _
    | some _ => Equiv.refl _
  have hDomEq : replaceBridgeDom Dom (Dom none) = Dom := funext fun l => by cases l <;> rfl
  -- Slice maps of the original twin `T₀, T₁`.
  let sL₀ (s : Dom none) : LeftSlice := rootSlice (Sum.inl 0) hNoneL (T₀ (Sum.inl 0)) s
  let sL₁ (s : Dom none) : LeftSlice := rootSlice (Sum.inl 0) hNoneL (T₁ (Sum.inl 0)) s
  let sR₀ (s : Dom none) : RightSlice := rootSlice (Sum.inr 0) hNoneR (T₀ (Sum.inr 0)) s
  let sR₁ (s : Dom none) : RightSlice := rootSlice (Sum.inr 0) hNoneR (T₁ (Sum.inr 0)) s
  have hT_eq_mk : ∀ (T : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e)),
      (cast (by rw [hDomEq]) T : ∀ e, HNTensorK K (replaceBridgeDom Dom (Dom none)) (dumbbellInc m n e)) (Sum.inl 0) =
        mkRootTensor' (Sum.inl 0) hNoneL (rootSlice (Sum.inl 0) hNoneL (T (Sum.inl 0))) ∧
      (cast (by rw [hDomEq]) T : ∀ e, HNTensorK K (replaceBridgeDom Dom (Dom none)) (dumbbellInc m n e)) (Sum.inr 0) =
        mkRootTensor' (Sum.inr 0) hNoneR (rootSlice (Sum.inr 0) hNoneR (T (Sum.inr 0))) ∧
      (∀ e : DumbbellSite m n, (he : none ∉ dumbbellInc m n e) →
        (cast (by rw [hDomEq]) T : ∀ e, HNTensorK K (replaceBridgeDom Dom (Dom none)) (dumbbellInc m n e)) e =
          keepNonRootTensor e he (T e)) := by
    intro T
    have hCastEval : ∀ (e : DumbbellSite m n) (x : LegAssign (replaceBridgeDom Dom (Dom none)) (dumbbellInc m n e)),
        (cast (by rw [hDomEq]) T : ∀ e, HNTensorK K (replaceBridgeDom Dom (Dom none)) (dumbbellInc m n e)) e x =
        T e (fun l => eDom l.val (x l)) := by
      intro e x
      have h1 : ∀ (D₁ D₂ : DumbbellLeg m n → Type) (hD : D₁ = D₂)
          (F : ∀ e, HNTensorK K D₂ (dumbbellInc m n e)) (e : DumbbellSite m n)
          (x : LegAssign D₁ (dumbbellInc m n e)),
          (cast (by rw [hD]) F : ∀ e, HNTensorK K D₁ (dumbbellInc m n e)) e x =
          F e (fun l => cast (congrFun hD l.val) (x l)) := by
        intro D₁ D₂ hD; subst hD; intro F e x; rfl
      rw [h1 _ _ hDomEq T e x]
      congr 1; funext ⟨lv, hlv⟩; cases lv <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · funext x; rw [hCastEval]; unfold mkRootTensor' rootSlice
      congr 1; funext ⟨lv, hlv⟩; cases lv <;> rfl
    · funext x; rw [hCastEval]; unfold mkRootTensor' rootSlice
      congr 1; funext ⟨lv, hlv⟩; cases lv <;> rfl
    · intro e he; funext x; rw [hCastEval]; unfold keepNonRootTensor
      congr 1; funext ⟨lv, hlv⟩
      cases lv with
      | none => exact absurd hlv he
      | some a => rfl
  -- Show `(sL₀ s, sL₁ s) ∈ A` and `(sR₀ s, sR₁ s) ∈ B` for every `s : Dom none`!
  have haMem : ∀ s : Dom none, (sL₀ s, sL₁ s) ∈ A := by
    intro s S hSP hSL h0 x
    have hNoneBd : none ∈ boundaryLegs (dumbbellInc m n) S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Sum.inl 0, h0, hNoneL⟩, ⟨Sum.inr 0, ?_, hNoneR⟩⟩
      intro hm; rcases Finset.mem_image.mp (hSL hm) with ⟨_, _, hc⟩; cases hc
    have hBdEq : boundaryLegs (dumbbellInc m n) S = insert none (boundaryLegs (dumbbellInc m n) S \ {none}) :=
      (Finset.insert_erase hNoneBd).symm.trans (by rw [Finset.erase_eq])
    let O := boundaryLegs (dumbbellInc m n) S \ {none}
    let x' : LegAssign (replaceBridgeDom Dom (Dom none)) (insert none O) := fun l =>
      match hlv : l.val with
      | none => s
      | some a => x ⟨some a, by
          have hm := l.2; rw [hlv] at hm
          exact (Finset.mem_insert.mp hm).resolve_left (by simp)⟩
    have hL0 := evalSubTNK_oneSidedRoot T₀ (Sum.inl 0) hNoneL sL₀
      (cast (by rw [hDomEq]) T₀) (hT_eq_mk T₀).1 S h0 (hNoOtherL S hSL)
      (fun e heS her => (hT_eq_mk T₀).2.2 e (hNoOtherL S hSL e heS her)) O (by simp [O]) s x
    have hL1 := evalSubTNK_oneSidedRoot T₁ (Sum.inl 0) hNoneL sL₁
      (cast (by rw [hDomEq]) T₁) (hT_eq_mk T₁).1 S h0 (hNoOtherL S hSL)
      (fun e heS her => (hT_eq_mk T₁).2.2 e (hNoOtherL S hSL e heS her)) O (by simp [O]) s x
    rw [← hL0, ← hL1]
    let xDom : LegAssign Dom (boundaryLegs (dumbbellInc m n) S) :=
      fun l => cast (congrFun hDomEq l.val) (x' ⟨l.val, hBdEq ▸ l.2⟩)
    rw [← evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T₀ rfl hBdEq xDom x' (fun _ => rfl),
        ← evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T₁ rfl hBdEq xDom x' (fun _ => rfl)]
    exact congrFun (hPrem S hSP) xDom
  have hbMem : ∀ s : Dom none, (sR₀ s, sR₁ s) ∈ B := by
    intro s S hSP hSR h0 x
    have hNoneBd : none ∈ boundaryLegs (dumbbellInc m n) S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Sum.inr 0, h0, hNoneR⟩, ⟨Sum.inl 0, ?_, hNoneL⟩⟩
      intro hm; rcases Finset.mem_image.mp (hSR hm) with ⟨_, _, hc⟩; cases hc
    have hBdEq : boundaryLegs (dumbbellInc m n) S = insert none (boundaryLegs (dumbbellInc m n) S \ {none}) :=
      (Finset.insert_erase hNoneBd).symm.trans (by rw [Finset.erase_eq])
    let O := boundaryLegs (dumbbellInc m n) S \ {none}
    let x' : LegAssign (replaceBridgeDom Dom (Dom none)) (insert none O) := fun l =>
      match hlv : l.val with
      | none => s
      | some a => x ⟨some a, by
          have hm := l.2; rw [hlv] at hm
          exact (Finset.mem_insert.mp hm).resolve_left (by simp)⟩
    have hR0 := evalSubTNK_oneSidedRoot T₀ (Sum.inr 0) hNoneR sR₀
      (cast (by rw [hDomEq]) T₀) (hT_eq_mk T₀).2.1 S h0 (hNoOtherR S hSR)
      (fun e heS her => (hT_eq_mk T₀).2.2 e (hNoOtherR S hSR e heS her)) O (by simp [O]) s x
    have hR1 := evalSubTNK_oneSidedRoot T₁ (Sum.inr 0) hNoneR sR₁
      (cast (by rw [hDomEq]) T₁) (hT_eq_mk T₁).2.1 S h0 (hNoOtherR S hSR)
      (fun e heS her => (hT_eq_mk T₁).2.2 e (hNoOtherR S hSR e heS her)) O (by simp [O]) s x
    rw [← hR0, ← hR1]
    let xDom : LegAssign Dom (boundaryLegs (dumbbellInc m n) S) :=
      fun l => cast (congrFun hDomEq l.val) (x' ⟨l.val, hBdEq ▸ l.2⟩)
    rw [← evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T₀ rfl hBdEq xDom x' (fun _ => rfl),
        ← evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T₁ rfl hBdEq xDom x' (fun _ => rfl)]
    exact congrFun (hPrem S hSP) xDom
  -- Full-lobe contraction functionals `l₀, l₁ : A →ₗ[K] K` and `r₀, r₁ : B →ₗ[K] K`.
  have hL0Mem : Sum.inl (0 : Fin m) ∈ leftLobe m n := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hR0Mem : Sum.inr (0 : Fin n) ∈ rightLobe m n := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  let lf₀ : LeftSlice →ₗ[K] K :=
    oneSidedRootLinear T₀ (Sum.inl 0) (leftLobe m n) hL0Mem (hNoOtherL _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign
  let lf₁ : LeftSlice →ₗ[K] K :=
    oneSidedRootLinear T₁ (Sum.inl 0) (leftLobe m n) hL0Mem (hNoOtherL _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign
  let rf₀ : RightSlice →ₗ[K] K :=
    oneSidedRootLinear T₀ (Sum.inr 0) (rightLobe m n) hR0Mem (hNoOtherR _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign
  let rf₁ : RightSlice →ₗ[K] K :=
    oneSidedRootLinear T₁ (Sum.inr 0) (rightLobe m n) hR0Mem (hNoOtherR _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign
  let l₀ : A →ₗ[K] K := lf₀.comp ((LinearMap.fst K LeftSlice LeftSlice).comp A.subtype)
  let l₁ : A →ₗ[K] K := lf₁.comp ((LinearMap.snd K LeftSlice LeftSlice).comp A.subtype)
  let r₀ : B →ₗ[K] K := rf₀.comp ((LinearMap.fst K RightSlice RightSlice).comp B.subtype)
  let r₁ : B →ₗ[K] K := rf₁.comp ((LinearMap.snd K RightSlice RightSlice).comp B.subtype)
  let aVec : Dom none → A := fun s => ⟨(sL₀ s, sL₁ s), haMem s⟩
  let bVec : Dom none → B := fun s => ⟨(sR₀ s, sR₁ s), hbMem s⟩
  -- Express the original full targets via `(l₀, r₀)` and `(l₁, r₁)`!
  have hUnivLR : (Finset.univ : Finset (DumbbellSite m n)) = leftLobe m n ∪ rightLobe m n := by
    ext e; cases e with
    | inl i => simp [leftLobe]
    | inr j => simp [rightLobe]
  have hFullOrig :
      evalFullTNK (dumbbellInc m n) T₀ ∅ emptyLegAssign = l₀ (∑ s : Dom none, r₀ (bVec s) • aVec s) ∧
      evalFullTNK (dumbbellInc m n) T₁ ∅ emptyLegAssign = l₁ (∑ s : Dom none, r₁ (bVec s) • aVec s) := by
    have hOne : ∀ (T : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e)),
        evalFullTNK (dumbbellInc m n) T ∅ emptyLegAssign =
          ∑ s : Dom none,
            oneSidedRootLinear T (Sum.inl 0) (leftLobe m n) hL0Mem (hNoOtherL _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign
              (rootSlice (Sum.inl 0) hNoneL (T (Sum.inl 0)) s) *
            oneSidedRootLinear T (Sum.inr 0) (rightLobe m n) hR0Mem (hNoOtherR _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign
              (rootSlice (Sum.inr 0) hNoneR (T (Sum.inr 0)) s) := by
      intro T
      unfold evalFullTNK
      rw [evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T rfl rfl emptyLegAssign emptyLegAssign
        (fun l => absurd l.2 (Finset.notMem_empty _))]
      have hSplit := evalSubTNK_crossing_split T
        (rootSlice (Sum.inl 0) hNoneL (T (Sum.inl 0)))
        (rootSlice (Sum.inr 0) hNoneR (T (Sum.inr 0)))
        (cast (by rw [hDomEq]) T) (hT_eq_mk T).1 (hT_eq_mk T).2.1
        (fun e h1 h2 => (hT_eq_mk T).2.2 e (hNoneOfNe e h1 h2))
        (leftLobe m n) (rightLobe m n) Finset.Subset.rfl Finset.Subset.rfl hL0Mem hR0Mem
        ∅ ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
        emptyLegAssign emptyLegAssign
      rw [evalSubTNK_congr_set _ _ hUnivLR (Finset.union_empty ∅).symm]
      rw [← hSplit]; congr 1; funext l; exact absurd l.2 (by simp)
    constructor
    · rw [hOne T₀, map_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    · rw [hOne T₁, map_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hSepVal : l₀ (∑ s : Dom none, r₀ (bVec s) • aVec s) ≠ l₁ (∑ s : Dom none, r₁ (bVec s) • aVec s) := by
    rw [← hFullOrig.1, ← hFullOrig.2]
    intro hEq; apply hSep; funext u
    have hu : u = emptyLegAssign := funext fun l => absurd l.2 (Finset.notMem_empty _)
    rw [hu]; exact hEq
  -- Apply `bridge_rank3_compression`!
  rcases bridge_rank3_compression aVec bVec l₀ l₁ r₀ r₁ hSepVal with ⟨a', b', hu₀, hu₁, hv₀, hv₁⟩
  -- Build the replacement width-3 bridge tensors `T₀', T₁'`!
  let T₀' : ∀ e : DumbbellSite m n, HNTensorK K (replaceBridgeDom Dom (Fin 3)) (dumbbellInc m n e) :=
    fun e =>
      if hL : e = Sum.inl 0 then
        cast (by rw [hL]) (mkRootTensor' (Sum.inl 0) hNoneL (fun k => (a' k).1.1))
      else if hR : e = Sum.inr 0 then
        cast (by rw [hR]) (mkRootTensor' (Sum.inr 0) hNoneR (fun k => (b' k).1.1))
      else
        keepNonRootTensor e (hNoneOfNe e hL hR) (T₀ e)
  let T₁' : ∀ e : DumbbellSite m n, HNTensorK K (replaceBridgeDom Dom (Fin 3)) (dumbbellInc m n e) :=
    fun e =>
      if hL : e = Sum.inl 0 then
        cast (by rw [hL]) (mkRootTensor' (Sum.inl 0) hNoneL (fun k => (a' k).1.2))
      else if hR : e = Sum.inr 0 then
        cast (by rw [hR]) (mkRootTensor' (Sum.inr 0) hNoneR (fun k => (b' k).1.2))
      else
        keepNonRootTensor e (hNoneOfNe e hL hR) (T₁ e)
  have hT₀'L : T₀' (Sum.inl 0) = mkRootTensor' (Sum.inl 0) hNoneL (fun k => (a' k).1.1) := by simp [T₀']
  have hT₀'R : T₀' (Sum.inr 0) = mkRootTensor' (Sum.inr 0) hNoneR (fun k => (b' k).1.1) := by simp [T₀']
  have hT₁'L : T₁' (Sum.inl 0) = mkRootTensor' (Sum.inl 0) hNoneL (fun k => (a' k).1.2) := by simp [T₁']
  have hT₁'R : T₁' (Sum.inr 0) = mkRootTensor' (Sum.inr 0) hNoneR (fun k => (b' k).1.2) := by simp [T₁']
  have hT₀'Other : ∀ (e : DumbbellSite m n) (h1 : e ≠ Sum.inl 0) (h2 : e ≠ Sum.inr 0),
      T₀' e = keepNonRootTensor e (hNoneOfNe e h1 h2) (T₀ e) :=
    fun e h1 h2 => by simp [T₀', h1, h2]
  have hT₁'Other : ∀ (e : DumbbellSite m n) (h1 : e ≠ Sum.inl 0) (h2 : e ≠ Sum.inr 0),
      T₁' e = keepNonRootTensor e (hNoneOfNe e h1 h2) (T₁ e) :=
    fun e h1 h2 => by simp [T₁', h1, h2]
  -- Verify full target preservation!
  have hFullNew0 : evalFullTNK (dumbbellInc m n) T₀' ∅ emptyLegAssign = evalFullTNK (dumbbellInc m n) T₀ ∅ emptyLegAssign := by
    rw [hFullOrig.1]
    unfold evalFullTNK
    rw [evalSubTNK_congr_set _ _ hUnivLR (Finset.union_empty ∅).symm]
    have hSp := evalSubTNK_crossing_split T₀ (fun k => (a' k).1.1) (fun k => (b' k).1.1)
      T₀' hT₀'L hT₀'R hT₀'Other (leftLobe m n) (rightLobe m n) Finset.Subset.rfl Finset.Subset.rfl hL0Mem hR0Mem
      ∅ ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
      emptyLegAssign emptyLegAssign
    have hEvEq : evalSubTNK (dumbbellInc m n) T₀' (leftLobe m n ∪ rightLobe m n) (∅ ∪ ∅)
        (castLeg (Finset.union_empty ∅).symm emptyLegAssign) =
        ∑ k : Fin 3,
          oneSidedRootLinear T₀ (Sum.inl 0) (leftLobe m n) hL0Mem (hNoOtherL _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign (a' k).1.1 *
          oneSidedRootLinear T₀ (Sum.inr 0) (rightLobe m n) hR0Mem (hNoOtherR _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign (b' k).1.1 := by
      rw [← hSp]; congr 1; funext l; exact absurd l.2 (by simp)
    rw [hEvEq, ← hu₀, map_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hFullNew1 : evalFullTNK (dumbbellInc m n) T₁' ∅ emptyLegAssign = evalFullTNK (dumbbellInc m n) T₁ ∅ emptyLegAssign := by
    rw [hFullOrig.2]
    unfold evalFullTNK
    rw [evalSubTNK_congr_set _ _ hUnivLR (Finset.union_empty ∅).symm]
    have hSp := evalSubTNK_crossing_split T₁ (fun k => (a' k).1.2) (fun k => (b' k).1.2)
      T₁' hT₁'L hT₁'R hT₁'Other (leftLobe m n) (rightLobe m n) Finset.Subset.rfl Finset.Subset.rfl hL0Mem hR0Mem
      ∅ ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
      emptyLegAssign emptyLegAssign
    have hEvEq : evalSubTNK (dumbbellInc m n) T₁' (leftLobe m n ∪ rightLobe m n) (∅ ∪ ∅)
        (castLeg (Finset.union_empty ∅).symm emptyLegAssign) =
        ∑ k : Fin 3,
          oneSidedRootLinear T₁ (Sum.inl 0) (leftLobe m n) hL0Mem (hNoOtherL _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign (a' k).1.2 *
          oneSidedRootLinear T₁ (Sum.inr 0) (rightLobe m n) hR0Mem (hNoOtherR _ Finset.Subset.rfl) ∅ (Finset.notMem_empty _) emptyLegAssign (b' k).1.2 := by
      rw [← hSp]; congr 1; funext l; exact absurd l.2 (by simp)
    rw [hEvEq, ← hu₁, map_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  -- Verify ALL premises in `P` STILL agree!
  have hPremNew : ∀ S ∈ P,
      evalSubTNK (dumbbellInc m n) T₀' S (boundaryLegs (dumbbellInc m n) S) =
        evalSubTNK (dumbbellInc m n) T₁' S (boundaryLegs (dumbbellInc m n) S) := by
    intro S hSP
    by_cases hMeetL : (S ∩ leftLobe m n).Nonempty
    · by_cases hMeetR : (S ∩ rightLobe m n).Nonempty
      · -- Crossing premise: closes at least one lobe!
        rcases dumbbell_conn_crossing_has_roots (hConn S hSP) hMeetL hMeetR with ⟨hL0S, hR0S⟩
        let SL := S ∩ leftLobe m n
        let SR := S ∩ rightLobe m n
        have hSsplit : S = SL ∪ SR := by
          ext e; cases e with
          | inl i => simp [SL, SR, leftLobe, rightLobe]
          | inr j => simp [SL, SR, leftLobe, rightLobe]
        have hSLsub : SL ⊆ leftLobe m n := Finset.inter_subset_right
        have hSRsub : SR ⊆ rightLobe m n := Finset.inter_subset_right
        have hL0SL : Sum.inl (0 : Fin m) ∈ SL := Finset.mem_inter.mpr ⟨hL0S, hL0Mem⟩
        have hR0SR : Sum.inr (0 : Fin n) ∈ SR := Finset.mem_inter.mpr ⟨hR0S, hR0Mem⟩
        have hNoneNotBd : none ∉ boundaryLegs (dumbbellInc m n) S := by
          intro hbd
          rcases (Finset.mem_filter.mp hbd).2.2 with ⟨eOut, heOut, hle⟩
          rcases (dumbbell_none_mem_iff eOut).mp hle with rfl | rfl
          · exact heOut hL0S
          · exact heOut hR0S
        rcases hClose S hSP hMeetL hMeetR with hCloseL | hCloseR
        · -- Left lobe is closed: `SL = leftLobe m n`, boundary lies entirely in right-cycle legs!
          have hSLeq : SL = leftLobe m n := Finset.Subset.antisymm hSLsub
            (fun e he => Finset.mem_inter.mpr ⟨hCloseL he, he⟩)
          have hBdR : ∀ l ∈ boundaryLegs (dumbbellInc m n) S, ∃ j : Fin n, l = some (Sum.inr j) := by
            intro l hl
            cases l with
            | none => exact absurd hl hNoneNotBd
            | some a =>
              cases a with
              | inr j => exact ⟨j, rfl⟩
              | inl i =>
                exfalso
                rcases (Finset.mem_filter.mp hl).2.2 with ⟨eOut, heOut, hle⟩
                cases eOut with
                | inl i' => exact heOut (hCloseL (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩))
                | inr j' => by_cases hj : j' = 0 <;> simp [dumbbellInc, hj] at hle
          funext x
          let OR := boundaryLegs (dumbbellInc m n) S
          let xR : LegAssign Dom OR := fun l =>
            match hlv : l.val with
            | none => absurd (hlv ▸ l.2) hNoneNotBd
            | some a => x ⟨some a, hlv ▸ l.2⟩
          have hBdU : boundaryLegs (dumbbellInc m n) S = ∅ ∪ OR := (Finset.empty_union OR).symm
          have hEv0 := evalSubTNK_crossing_split T₀ (fun k => (a' k).1.1) (fun k => (b' k).1.1)
            T₀' hT₀'L hT₀'R hT₀'Other (leftLobe m n) SR Finset.Subset.rfl hSRsub hL0Mem hR0SR
            ∅ OR (fun _ h => absurd h (Finset.notMem_empty _)) hBdR emptyLegAssign xR
          have hEv1 := evalSubTNK_crossing_split T₁ (fun k => (a' k).1.2) (fun k => (b' k).1.2)
            T₁' hT₁'L hT₁'R hT₁'Other (leftLobe m n) SR Finset.Subset.rfl hSRsub hL0Mem hR0SR
            ∅ OR (fun _ h => absurd h (Finset.notMem_empty _)) hBdR emptyLegAssign xR
          have hEvOrig0 := evalSubTNK_crossing_split T₀ sL₀ sR₀
            (cast (by rw [hDomEq]) T₀) (hT_eq_mk T₀).1 (hT_eq_mk T₀).2.1
            (fun e h1 h2 => (hT_eq_mk T₀).2.2 e (hNoneOfNe e h1 h2))
            (leftLobe m n) SR Finset.Subset.rfl hSRsub hL0Mem hR0SR
            ∅ OR (fun _ h => absurd h (Finset.notMem_empty _)) hBdR emptyLegAssign xR
          have hEvOrig1 := evalSubTNK_crossing_split T₁ sL₁ sR₁
            (cast (by rw [hDomEq]) T₁) (hT_eq_mk T₁).1 (hT_eq_mk T₁).2.1
            (fun e h1 h2 => (hT_eq_mk T₁).2.2 e (hNoneOfNe e h1 h2))
            (leftLobe m n) SR Finset.Subset.rfl hSRsub hL0Mem hR0SR
            ∅ OR (fun _ h => absurd h (Finset.notMem_empty _)) hBdR emptyLegAssign xR
          have hNoneOR : none ∉ OR := hNoneNotBd
          let ψ₀ := oneSidedRootLinear T₀ (Sum.inr 0) SR hR0SR (hNoOtherR SR hSRsub) OR hNoneOR xR
          let ψ₁ := oneSidedRootLinear T₁ (Sum.inr 0) SR hR0SR (hNoOtherR SR hSRsub) OR hNoneOR xR
          have hNewEqOrig0 : evalSubTNK (dumbbellInc m n) T₀' S (boundaryLegs (dumbbellInc m n) S) x =
              evalSubTNK (dumbbellInc m n) T₀ S (boundaryLegs (dumbbellInc m n) S) xR := by
            have hS' : S = leftLobe m n ∪ SR := hSsplit.trans (by rw [hSLeq])
            rw [evalSubTNK_congr_set _ _ hS' hBdU]
            have hStep0 : evalSubTNK (dumbbellInc m n) T₀' (leftLobe m n ∪ SR) (∅ ∪ OR) (castLeg hBdU x) =
                ∑ k : Fin 3, lf₀ (a' k).1.1 * ψ₀ (b' k).1.1 := by
              rw [← hEv0]; congr 1; funext ⟨lv, hlv⟩
              rcases hBdR lv (by simpa using hlv) with ⟨j, rfl⟩; rfl
            rw [hStep0]
            have hSum0 : (∑ k : Fin 3, lf₀ (a' k).1.1 * ψ₀ (b' k).1.1) =
                ∑ s : Dom none, lf₀ (sL₀ s) * ψ₀ (sR₀ s) := by
              have hv0' : (∑ k : Fin 3, l₀ (a' k) • (b' k).1.1) = ∑ s : Dom none, l₀ (aVec s) • sR₀ s := by
                have h := congrArg (LinearMap.fst K RightSlice RightSlice ∘ₗ B.subtype) hv₀
                rw [map_sum, map_sum] at h
                simp_rw [map_smul] at h
                exact h
              calc (∑ k : Fin 3, lf₀ (a' k).1.1 * ψ₀ (b' k).1.1)
                  = ψ₀ (∑ k : Fin 3, l₀ (a' k) • (b' k).1.1) := by
                    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by simp [l₀, smul_eq_mul]
                _ = ψ₀ (∑ s : Dom none, l₀ (aVec s) • sR₀ s) := by rw [hv0']
                _ = ∑ s : Dom none, lf₀ (sL₀ s) * ψ₀ (sR₀ s) := by
                    rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by simp [l₀, aVec, smul_eq_mul]
            change (∑ k : Fin 3, lf₀ (a' k).1.1 * ψ₀ (b' k).1.1) = _
            rw [hSum0]
            have hBack : evalSubTNK (dumbbellInc m n) T₀ S (boundaryLegs (dumbbellInc m n) S) xR =
                ∑ s : Dom none, lf₀ (sL₀ s) * ψ₀ (sR₀ s) := by
              rw [← hEvOrig0]
              exact evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T₀ hS' hBdU xR _ (fun ⟨lv, hlv⟩ => by
                rcases hBdR lv (by simpa using hlv) with ⟨j, rfl⟩; rfl)
            rw [hBack]
          have hNewEqOrig1 : evalSubTNK (dumbbellInc m n) T₁' S (boundaryLegs (dumbbellInc m n) S) x =
              evalSubTNK (dumbbellInc m n) T₁ S (boundaryLegs (dumbbellInc m n) S) xR := by
            have hS' : S = leftLobe m n ∪ SR := hSsplit.trans (by rw [hSLeq])
            rw [evalSubTNK_congr_set _ _ hS' hBdU]
            have hStep1 : evalSubTNK (dumbbellInc m n) T₁' (leftLobe m n ∪ SR) (∅ ∪ OR) (castLeg hBdU x) =
                ∑ k : Fin 3, lf₁ (a' k).1.2 * ψ₁ (b' k).1.2 := by
              rw [← hEv1]; congr 1; funext ⟨lv, hlv⟩
              rcases hBdR lv (by simpa using hlv) with ⟨j, rfl⟩; rfl
            rw [hStep1]
            have hSum1 : (∑ k : Fin 3, lf₁ (a' k).1.2 * ψ₁ (b' k).1.2) =
                ∑ s : Dom none, lf₁ (sL₁ s) * ψ₁ (sR₁ s) := by
              have hv1' : (∑ k : Fin 3, l₁ (a' k) • (b' k).1.2) = ∑ s : Dom none, l₁ (aVec s) • sR₁ s := by
                have h := congrArg (LinearMap.snd K RightSlice RightSlice ∘ₗ B.subtype) hv₁
                rw [map_sum, map_sum] at h
                simp_rw [map_smul] at h
                exact h
              calc (∑ k : Fin 3, lf₁ (a' k).1.2 * ψ₁ (b' k).1.2)
                  = ψ₁ (∑ k : Fin 3, l₁ (a' k) • (b' k).1.2) := by
                    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by simp [l₁, smul_eq_mul]
                _ = ψ₁ (∑ s : Dom none, l₁ (aVec s) • sR₁ s) := by rw [hv1']
                _ = ∑ s : Dom none, lf₁ (sL₁ s) * ψ₁ (sR₁ s) := by
                    rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by simp [l₁, aVec, smul_eq_mul]
            change (∑ k : Fin 3, lf₁ (a' k).1.2 * ψ₁ (b' k).1.2) = _
            rw [hSum1]
            have hBack : evalSubTNK (dumbbellInc m n) T₁ S (boundaryLegs (dumbbellInc m n) S) xR =
                ∑ s : Dom none, lf₁ (sL₁ s) * ψ₁ (sR₁ s) := by
              rw [← hEvOrig1]
              exact evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T₁ hS' hBdU xR _ (fun ⟨lv, hlv⟩ => by
                rcases hBdR lv (by simpa using hlv) with ⟨j, rfl⟩; rfl)
            rw [hBack]
          rw [hNewEqOrig0, hNewEqOrig1, hPrem S hSP]
        · -- Right lobe is closed: `SR = rightLobe m n`, boundary lies entirely in left-cycle legs!
          have hSReq : SR = rightLobe m n := Finset.Subset.antisymm hSRsub
            (fun e he => Finset.mem_inter.mpr ⟨hCloseR he, he⟩)
          have hBdL : ∀ l ∈ boundaryLegs (dumbbellInc m n) S, ∃ i : Fin m, l = some (Sum.inl i) := by
            intro l hl
            cases l with
            | none => exact absurd hl hNoneNotBd
            | some a =>
              cases a with
              | inl i => exact ⟨i, rfl⟩
              | inr j =>
                exfalso
                rcases (Finset.mem_filter.mp hl).2.2 with ⟨eOut, heOut, hle⟩
                cases eOut with
                | inr j' => exact heOut (hCloseR (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩))
                | inl i' => by_cases hi : i' = 0 <;> simp [dumbbellInc, hi] at hle
          funext x
          let OL := boundaryLegs (dumbbellInc m n) S
          let xL : LegAssign Dom OL := fun l =>
            match hlv : l.val with
            | none => absurd (hlv ▸ l.2) hNoneNotBd
            | some a => x ⟨some a, hlv ▸ l.2⟩
          have hBdU : boundaryLegs (dumbbellInc m n) S = OL ∪ ∅ := (Finset.union_empty OL).symm
          have hEv0 := evalSubTNK_crossing_split T₀ (fun k => (a' k).1.1) (fun k => (b' k).1.1)
            T₀' hT₀'L hT₀'R hT₀'Other SL (rightLobe m n) hSLsub Finset.Subset.rfl hL0SL hR0Mem
            OL ∅ hBdL (fun _ h => absurd h (Finset.notMem_empty _)) xL emptyLegAssign
          have hEv1 := evalSubTNK_crossing_split T₁ (fun k => (a' k).1.2) (fun k => (b' k).1.2)
            T₁' hT₁'L hT₁'R hT₁'Other SL (rightLobe m n) hSLsub Finset.Subset.rfl hL0SL hR0Mem
            OL ∅ hBdL (fun _ h => absurd h (Finset.notMem_empty _)) xL emptyLegAssign
          have hEvOrig0 := evalSubTNK_crossing_split T₀ sL₀ sR₀
            (cast (by rw [hDomEq]) T₀) (hT_eq_mk T₀).1 (hT_eq_mk T₀).2.1
            (fun e h1 h2 => (hT_eq_mk T₀).2.2 e (hNoneOfNe e h1 h2))
            SL (rightLobe m n) hSLsub Finset.Subset.rfl hL0SL hR0Mem
            OL ∅ hBdL (fun _ h => absurd h (Finset.notMem_empty _)) xL emptyLegAssign
          have hEvOrig1 := evalSubTNK_crossing_split T₁ sL₁ sR₁
            (cast (by rw [hDomEq]) T₁) (hT_eq_mk T₁).1 (hT_eq_mk T₁).2.1
            (fun e h1 h2 => (hT_eq_mk T₁).2.2 e (hNoneOfNe e h1 h2))
            SL (rightLobe m n) hSLsub Finset.Subset.rfl hL0SL hR0Mem
            OL ∅ hBdL (fun _ h => absurd h (Finset.notMem_empty _)) xL emptyLegAssign
          have hNoneOL : none ∉ OL := hNoneNotBd
          let φ₀ := oneSidedRootLinear T₀ (Sum.inl 0) SL hL0SL (hNoOtherL SL hSLsub) OL hNoneOL xL
          let φ₁ := oneSidedRootLinear T₁ (Sum.inl 0) SL hL0SL (hNoOtherL SL hSLsub) OL hNoneOL xL
          have hNewEqOrig0 : evalSubTNK (dumbbellInc m n) T₀' S (boundaryLegs (dumbbellInc m n) S) x =
              evalSubTNK (dumbbellInc m n) T₀ S (boundaryLegs (dumbbellInc m n) S) xL := by
            have hS' : S = SL ∪ rightLobe m n := hSsplit.trans (by rw [hSReq])
            rw [evalSubTNK_congr_set _ _ hS' hBdU]
            have hStep0 : evalSubTNK (dumbbellInc m n) T₀' (SL ∪ rightLobe m n) (OL ∪ ∅) (castLeg hBdU x) =
                ∑ k : Fin 3, φ₀ (a' k).1.1 * rf₀ (b' k).1.1 := by
              rw [← hEv0]; congr 1; funext ⟨lv, hlv⟩
              rcases hBdL lv (by simpa using hlv) with ⟨i, rfl⟩; rfl
            rw [hStep0]
            have hSum0 : (∑ k : Fin 3, φ₀ (a' k).1.1 * rf₀ (b' k).1.1) =
                ∑ s : Dom none, φ₀ (sL₀ s) * rf₀ (sR₀ s) := by
              have hu0' : (∑ k : Fin 3, r₀ (b' k) • (a' k).1.1) = ∑ s : Dom none, r₀ (bVec s) • sL₀ s := by
                have h := congrArg (LinearMap.fst K LeftSlice LeftSlice ∘ₗ A.subtype) hu₀
                rw [map_sum, map_sum] at h
                simp_rw [map_smul] at h
                exact h
              calc (∑ k : Fin 3, φ₀ (a' k).1.1 * rf₀ (b' k).1.1)
                  = φ₀ (∑ k : Fin 3, r₀ (b' k) • (a' k).1.1) := by
                    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
                _ = φ₀ (∑ s : Dom none, r₀ (bVec s) • sL₀ s) := by rw [hu0']
                _ = ∑ s : Dom none, φ₀ (sL₀ s) * rf₀ (sR₀ s) := by
                    rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
            change (∑ k : Fin 3, φ₀ (a' k).1.1 * rf₀ (b' k).1.1) = _
            rw [hSum0]
            have hBack : evalSubTNK (dumbbellInc m n) T₀ S (boundaryLegs (dumbbellInc m n) S) xL =
                ∑ s : Dom none, φ₀ (sL₀ s) * rf₀ (sR₀ s) := by
              rw [← hEvOrig0]
              exact evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T₀ hS' hBdU xL _ (fun ⟨lv, hlv⟩ => by
                rcases hBdL lv (by simpa using hlv) with ⟨i, rfl⟩; rfl)
            rw [hBack]
          have hNewEqOrig1 : evalSubTNK (dumbbellInc m n) T₁' S (boundaryLegs (dumbbellInc m n) S) x =
              evalSubTNK (dumbbellInc m n) T₁ S (boundaryLegs (dumbbellInc m n) S) xL := by
            have hS' : S = SL ∪ rightLobe m n := hSsplit.trans (by rw [hSReq])
            rw [evalSubTNK_congr_set _ _ hS' hBdU]
            have hStep1 : evalSubTNK (dumbbellInc m n) T₁' (SL ∪ rightLobe m n) (OL ∪ ∅) (castLeg hBdU x) =
                ∑ k : Fin 3, φ₁ (a' k).1.2 * rf₁ (b' k).1.2 := by
              rw [← hEv1]; congr 1; funext ⟨lv, hlv⟩
              rcases hBdL lv (by simpa using hlv) with ⟨i, rfl⟩; rfl
            rw [hStep1]
            have hSum1 : (∑ k : Fin 3, φ₁ (a' k).1.2 * rf₁ (b' k).1.2) =
                ∑ s : Dom none, φ₁ (sL₁ s) * rf₁ (sR₁ s) := by
              have hu1' : (∑ k : Fin 3, r₁ (b' k) • (a' k).1.2) = ∑ s : Dom none, r₁ (bVec s) • sL₁ s := by
                have h := congrArg (LinearMap.snd K LeftSlice LeftSlice ∘ₗ A.subtype) hu₁
                rw [map_sum, map_sum] at h
                simp_rw [map_smul] at h
                exact h
              calc (∑ k : Fin 3, φ₁ (a' k).1.2 * rf₁ (b' k).1.2)
                  = φ₁ (∑ k : Fin 3, r₁ (b' k) • (a' k).1.2) := by
                    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
                _ = φ₁ (∑ s : Dom none, r₁ (bVec s) • sL₁ s) := by rw [hu1']
                _ = ∑ s : Dom none, φ₁ (sL₁ s) * rf₁ (sR₁ s) := by
                    rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
            change (∑ k : Fin 3, φ₁ (a' k).1.2 * rf₁ (b' k).1.2) = _
            rw [hSum1]
            have hBack : evalSubTNK (dumbbellInc m n) T₁ S (boundaryLegs (dumbbellInc m n) S) xL =
                ∑ s : Dom none, φ₁ (sL₁ s) * rf₁ (sR₁ s) := by
              rw [← hEvOrig1]
              exact evalSubTNK_cast_domain (dumbbellInc m n) hDomEq T₁ hS' hBdU xL _ (fun ⟨lv, hlv⟩ => by
                rcases hBdL lv (by simpa using hlv) with ⟨i, rfl⟩; rfl)
            rw [hBack]
          rw [hNewEqOrig0, hNewEqOrig1, hPrem S hSP]
      · -- One-sided left premise: `S ⊆ leftLobe m n`!
        have hSL : S ⊆ leftLobe m n := fun e heS => by
          cases e with
          | inl i => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          | inr j => exact absurd ⟨Sum.inr j, Finset.mem_inter.mpr ⟨heS, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩ hMeetR
        by_cases h0 : Sum.inl (0 : Fin m) ∈ S
        · have hNoneBd : none ∈ boundaryLegs (dumbbellInc m n) S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Sum.inl 0, h0, hNoneL⟩, ⟨Sum.inr 0, ?_, hNoneR⟩⟩
            intro hm; rcases Finset.mem_image.mp (hSL hm) with ⟨_, _, hc⟩; cases hc
          have hBdEq : boundaryLegs (dumbbellInc m n) S = insert none (boundaryLegs (dumbbellInc m n) S \ {none}) :=
            (Finset.insert_erase hNoneBd).symm.trans (by rw [Finset.erase_eq])
          let O := boundaryLegs (dumbbellInc m n) S \ {none}
          funext x
          rw [evalSubTNK_congr_set _ _ rfl hBdEq, evalSubTNK_congr_set _ _ rfl hBdEq]
          let k : Fin 3 := castLeg hBdEq x ⟨none, Finset.mem_insert_self none O⟩
          let xDom : LegAssign Dom O := fun l =>
            match hlv : l.val with
            | none => absurd (Finset.mem_singleton_self none) (hlv ▸ (Finset.mem_sdiff.mp l.2).2)
            | some a => castLeg hBdEq x ⟨some a, Finset.mem_insert_of_mem (hlv ▸ l.2)⟩
          have hXeq : castLeg hBdEq x = (fun l : ↥(insert none O) =>
              match hlv : l.val with
              | none => k
              | some a => xDom ⟨some a, by
                  have hm := l.2; rw [hlv] at hm
                  exact (Finset.mem_insert.mp hm).resolve_left (by simp)⟩) := by
            funext ⟨lv, hlv⟩; cases lv <;> rfl
          rw [hXeq,
              evalSubTNK_oneSidedRoot T₀ (Sum.inl 0) hNoneL (fun j => (a' j).1.1) T₀' hT₀'L S h0 (hNoOtherL S hSL)
                (fun e heS her => hT₀'Other e her (fun h => by rcases Finset.mem_image.mp (hSL heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc)) O (by simp [O]) k xDom,
              evalSubTNK_oneSidedRoot T₁ (Sum.inl 0) hNoneL (fun j => (a' j).1.2) T₁' hT₁'L S h0 (hNoOtherL S hSL)
                (fun e heS her => hT₁'Other e her (fun h => by rcases Finset.mem_image.mp (hSL heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc)) O (by simp [O]) k xDom]
          exact (a' k).2 S hSP hSL h0 xDom
        · -- Doesn't contain either root: unchanged!
          have hNoNone : ∀ e ∈ S, none ∉ dumbbellInc m n e := fun e heS =>
            hNoOtherL S hSL e heS (fun h => h0 (h ▸ heS))
          have hNoneNotBi : none ∉ S.biUnion (dumbbellInc m n) := by
            intro hm; rcases Finset.mem_biUnion.mp hm with ⟨e, heS, hle⟩
            exact hNoNone e heS hle
          have hNoneNotBd : none ∉ boundaryLegs (dumbbellInc m n) S :=
            fun h => hNoneNotBi (boundaryLegs_subset_biUnion _ S h)
          funext x
          let xDom : LegAssign Dom (boundaryLegs (dumbbellInc m n) S) := fun l =>
            match hlv : l.val with
            | none => absurd (hlv ▸ l.2) hNoneNotBd
            | some a => x ⟨some a, hlv ▸ l.2⟩
          have hKeep : ∀ (T : ∀ e, HNTensorK K Dom (dumbbellInc m n e))
              (T' : ∀ e, HNTensorK K (replaceBridgeDom Dom (Fin 3)) (dumbbellInc m n e)),
              (∀ e (heS : e ∈ S), T' e = keepNonRootTensor e (hNoNone e heS) (T e)) →
              evalSubTNK (dumbbellInc m n) T' S (boundaryLegs (dumbbellInc m n) S) x =
                evalSubTNK (dumbbellInc m n) T S (boundaryLegs (dumbbellInc m n) S) xDom := by
            intro T T' hT'
            unfold evalSubTNK
            let IntS := S.biUnion (dumbbellInc m n) \ boundaryLegs (dumbbellInc m n) S
            let eW : LegAssign Dom IntS ≃ LegAssign (replaceBridgeDom Dom (Fin 3)) IntS :=
              { toFun := fun w l => match hlv : l.val with
                  | none => absurd (hlv ▸ (Finset.mem_sdiff.mp l.2).1) hNoneNotBi
                  | some a => w ⟨some a, hlv ▸ l.2⟩
                invFun := fun w l => match hlv : l.val with
                  | none => absurd (hlv ▸ (Finset.mem_sdiff.mp l.2).1) hNoneNotBi
                  | some a => w ⟨some a, hlv ▸ l.2⟩
                left_inv := fun w => funext fun ⟨lv, hlv⟩ => by
                  cases lv with
                  | none => exact absurd (Finset.mem_sdiff.mp hlv).1 hNoneNotBi
                  | some a => rfl
                right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
                  cases lv with
                  | none => exact absurd (Finset.mem_sdiff.mp hlv).1 hNoneNotBi
                  | some a => rfl }
            rw [← Equiv.sum_comp eW]
            apply Finset.sum_congr rfl; intro w _
            apply Finset.prod_congr rfl; intro e _
            rw [hT' e.val e.2]; unfold keepNonRootTensor
            congr 1; funext ⟨lv, hlv⟩
            cases lv with
            | none => exact absurd hlv (hNoNone e.val e.2)
            | some a =>
              by_cases hO : (some a : DumbbellLeg m n) ∈ boundaryLegs (dumbbellInc m n) S
              · simp only [hO, ↓reduceDIte, xDom]; rfl
              · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_mk]
          rw [hKeep T₀ T₀' (fun e heS => hT₀'Other e (fun h => h0 (h ▸ heS)) (fun h => by rcases Finset.mem_image.mp (hSL heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc)),
              hKeep T₁ T₁' (fun e heS => hT₁'Other e (fun h => h0 (h ▸ heS)) (fun h => by rcases Finset.mem_image.mp (hSL heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc)),
              hPrem S hSP]
    · -- One-sided right premise: `S ⊆ rightLobe m n`!
      have hSR : S ⊆ rightLobe m n := fun e heS => by
        cases e with
        | inr j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        | inl i => exact absurd ⟨Sum.inl i, Finset.mem_inter.mpr ⟨heS, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩⟩ hMeetL
      by_cases h0 : Sum.inr (0 : Fin n) ∈ S
      · have hNoneBd : none ∈ boundaryLegs (dumbbellInc m n) S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Sum.inr 0, h0, hNoneR⟩, ⟨Sum.inl 0, ?_, hNoneL⟩⟩
          intro hm; rcases Finset.mem_image.mp (hSR hm) with ⟨_, _, hc⟩; cases hc
        have hBdEq : boundaryLegs (dumbbellInc m n) S = insert none (boundaryLegs (dumbbellInc m n) S \ {none}) :=
          (Finset.insert_erase hNoneBd).symm.trans (by rw [Finset.erase_eq])
        let O := boundaryLegs (dumbbellInc m n) S \ {none}
        funext x
        rw [evalSubTNK_congr_set _ _ rfl hBdEq, evalSubTNK_congr_set _ _ rfl hBdEq]
        let k : Fin 3 := castLeg hBdEq x ⟨none, Finset.mem_insert_self none O⟩
        let xDom : LegAssign Dom O := fun l =>
          match hlv : l.val with
          | none => absurd (Finset.mem_singleton_self none) (hlv ▸ (Finset.mem_sdiff.mp l.2).2)
          | some a => castLeg hBdEq x ⟨some a, Finset.mem_insert_of_mem (hlv ▸ l.2)⟩
        have hXeq : castLeg hBdEq x = (fun l : ↥(insert none O) =>
            match hlv : l.val with
            | none => k
            | some a => xDom ⟨some a, by
                have hm := l.2; rw [hlv] at hm
                exact (Finset.mem_insert.mp hm).resolve_left (by simp)⟩) := by
          funext ⟨lv, hlv⟩; cases lv <;> rfl
        rw [hXeq,
            evalSubTNK_oneSidedRoot T₀ (Sum.inr 0) hNoneR (fun j => (b' j).1.1) T₀' hT₀'R S h0 (hNoOtherR S hSR)
              (fun e heS her => hT₀'Other e (fun h => by rcases Finset.mem_image.mp (hSR heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc) her) O (by simp [O]) k xDom,
            evalSubTNK_oneSidedRoot T₁ (Sum.inr 0) hNoneR (fun j => (b' j).1.2) T₁' hT₁'R S h0 (hNoOtherR S hSR)
              (fun e heS her => hT₁'Other e (fun h => by rcases Finset.mem_image.mp (hSR heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc) her) O (by simp [O]) k xDom]
        exact (b' k).2 S hSP hSR h0 xDom
      · have hNoNone : ∀ e ∈ S, none ∉ dumbbellInc m n e := fun e heS =>
          hNoOtherR S hSR e heS (fun h => h0 (h ▸ heS))
        have hNoneNotBi : none ∉ S.biUnion (dumbbellInc m n) := by
          intro hm; rcases Finset.mem_biUnion.mp hm with ⟨e, heS, hle⟩
          exact hNoNone e heS hle
        have hNoneNotBd : none ∉ boundaryLegs (dumbbellInc m n) S :=
          fun h => hNoneNotBi (boundaryLegs_subset_biUnion _ S h)
        funext x
        let xDom : LegAssign Dom (boundaryLegs (dumbbellInc m n) S) := fun l =>
          match hlv : l.val with
          | none => absurd (hlv ▸ l.2) hNoneNotBd
          | some a => x ⟨some a, hlv ▸ l.2⟩
        have hKeep : ∀ (T : ∀ e, HNTensorK K Dom (dumbbellInc m n e))
            (T' : ∀ e, HNTensorK K (replaceBridgeDom Dom (Fin 3)) (dumbbellInc m n e)),
            (∀ e (heS : e ∈ S), T' e = keepNonRootTensor e (hNoNone e heS) (T e)) →
            evalSubTNK (dumbbellInc m n) T' S (boundaryLegs (dumbbellInc m n) S) x =
              evalSubTNK (dumbbellInc m n) T S (boundaryLegs (dumbbellInc m n) S) xDom := by
          intro T T' hT'
          unfold evalSubTNK
          let IntS := S.biUnion (dumbbellInc m n) \ boundaryLegs (dumbbellInc m n) S
          let eW : LegAssign Dom IntS ≃ LegAssign (replaceBridgeDom Dom (Fin 3)) IntS :=
            { toFun := fun w l => match hlv : l.val with
                | none => absurd (hlv ▸ (Finset.mem_sdiff.mp l.2).1) hNoneNotBi
                | some a => w ⟨some a, hlv ▸ l.2⟩
              invFun := fun w l => match hlv : l.val with
                | none => absurd (hlv ▸ (Finset.mem_sdiff.mp l.2).1) hNoneNotBi
                | some a => w ⟨some a, hlv ▸ l.2⟩
              left_inv := fun w => funext fun ⟨lv, hlv⟩ => by
                cases lv with
                | none => exact absurd (Finset.mem_sdiff.mp hlv).1 hNoneNotBi
                | some a => rfl
              right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
                cases lv with
                | none => exact absurd (Finset.mem_sdiff.mp hlv).1 hNoneNotBi
                | some a => rfl }
          rw [← Equiv.sum_comp eW]
          apply Finset.sum_congr rfl; intro w _
          apply Finset.prod_congr rfl; intro e _
          rw [hT' e.val e.2]; unfold keepNonRootTensor
          congr 1; funext ⟨lv, hlv⟩
          cases lv with
          | none => exact absurd hlv (hNoNone e.val e.2)
          | some a =>
              by_cases hO : (some a : DumbbellLeg m n) ∈ boundaryLegs (dumbbellInc m n) S
              · simp only [hO, ↓reduceDIte, xDom]; rfl
              · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_mk]
        rw [hKeep T₀ T₀' (fun e heS => hT₀'Other e (fun h => by rcases Finset.mem_image.mp (hSR heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc) (fun h => h0 (h ▸ heS))),
            hKeep T₁ T₁' (fun e heS => hT₁'Other e (fun h => by rcases Finset.mem_image.mp (hSR heS) with ⟨_, _, hc⟩; rw [h] at hc; cases hc) (fun h => h0 (h ▸ heS))),
            hPrem S hSP]
  refine ⟨T₀', T₁', hPremNew, hFullNew0, hFullNew1, ?_⟩
  intro hEq
  apply hSep; funext u
  have hu : u = emptyLegAssign := funext fun l => absurd l.2 (Finset.notMem_empty _)
  rw [hu, ← hFullNew0, ← hFullNew1]
  exact congrFun hEq emptyLegAssign

/-! ### 5c. Two-Sided Open Crossing Has Unbounded Rank (`dumbbell_twoSidedOpen_unbounded_rank`) -/

/-- **HEADLINE THEOREM 5B (`dumbbell_twoSidedOpen_unbounded_rank`):**
Over **EVERY** field `K`, for ANY cycle sizes `m, n ≥ 2` and ANY target rank `d : ℕ`:
there exists a tensor network `T` on `dumbbellInc m n` (with all wire domains `Fin d`) such that
for ANY replacement bridge domain `BNew` and ANY tensor network `T'` on `replaceBridgeDom (fun _ => Fin d) BNew`
that reproduces the two-sided open crossing tensor `{Sum.inl 0, Sum.inr 0}` entrywise, the bridge
width MUST satisfy **`d ≤ Fintype.card BNew`**! -/
theorem dumbbell_twoSidedOpen_unbounded_rank (K : Type) [Field K]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (d : ℕ) :
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    let Sroots : Finset (DumbbellSite m n) := {Sum.inl 0, Sum.inr 0}
    ∃ (T : ∀ e : DumbbellSite m n, HNTensorK K (fun _ => Fin d) (dumbbellInc m n e)),
      ∀ (BNew : Type) [Fintype BNew] [DecidableEq BNew]
        (T' : ∀ e : DumbbellSite m n,
          HNTensorK K (replaceBridgeDom (fun _ => Fin d) BNew) (dumbbellInc m n e)),
        (∀ x : LegAssign (fun _ => Fin d) (boundaryLegs (dumbbellInc m n) Sroots),
          evalSubTNK (dumbbellInc m n) T' Sroots (boundaryLegs (dumbbellInc m n) Sroots)
            (fun l => match hlv : l.val with
              | none => absurd (hlv ▸ l.2) (by
                  intro hbd; rcases (Finset.mem_filter.mp hbd).2.2 with ⟨eOut, heOut, hle⟩
                  rcases (dumbbell_none_mem_iff eOut).mp hle with rfl | rfl
                  · exact heOut (by simp)
                  · exact heOut (by simp))
              | some a => x ⟨some a, hlv ▸ l.2⟩) =
          evalSubTNK (dumbbellInc m n) T Sroots (boundaryLegs (dumbbellInc m n) Sroots) x) →
        d ≤ Fintype.card BNew := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  let Sroots : Finset (DumbbellSite m n) := {Sum.inl 0, Sum.inr 0}
  have h0ne1m : (0 : Fin m) ≠ 1 := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)] at this; omega
  have h0ne1n : (0 : Fin n) ≠ 1 := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)] at this; omega
  have hBdEq : boundaryLegs (dumbbellInc m n) Sroots =
      {some (Sum.inl 0), some (Sum.inl 1), some (Sum.inr 0), some (Sum.inr 1)} := by
    ext l
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    cases l with
    | none =>
      simp only [reduceCtorEq, or_self, iff_false]
      rintro ⟨_, ⟨eOut, heOut, hle⟩⟩
      rcases (dumbbell_none_mem_iff eOut).mp hle with rfl | rfl
      · exact heOut (by simp [Sroots])
      · exact heOut (by simp [Sroots])
    | some a =>
      cases a with
      | inl i =>
        constructor
        · rintro ⟨⟨e₁, he₁, hle₁⟩, _⟩
          rcases Finset.mem_insert.mp he₁ with rfl | h1
          · simp [dumbbellInc] at hle₁
            rcases hle₁ with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rw [Finset.mem_singleton.mp h1] at hle₁; simp [dumbbellInc] at hle₁
        · rintro (h | h | h | h)
          · cases h
            refine ⟨⟨Sum.inl 0, by simp [Sroots], by simp [dumbbellInc]⟩,
              ⟨Sum.inl (-1 : Fin m), ?_, ?_⟩⟩
            · simp only [Sroots, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
                reduceCtorEq, or_false]
              intro h1
              have h2 : (1 : Fin m) = 0 := by simpa using congrArg Neg.neg h1
              exact h0ne1m h2.symm
            · by_cases hm1 : (-1 : Fin m) = 0 <;> simp [dumbbellInc, hm1]
          · cases h
            refine ⟨⟨Sum.inl 0, by simp [Sroots], by simp [dumbbellInc]⟩,
              ⟨Sum.inl (1 : Fin m), ?_, ?_⟩⟩
            · simp [Sroots, h0ne1m.symm]
            · simp [dumbbellInc, h0ne1m.symm]
          · cases h
          · cases h
      | inr j =>
        constructor
        · rintro ⟨⟨e₁, he₁, hle₁⟩, _⟩
          rcases Finset.mem_insert.mp he₁ with rfl | h1
          · simp [dumbbellInc] at hle₁
          · rw [Finset.mem_singleton.mp h1] at hle₁; simp [dumbbellInc] at hle₁
            rcases hle₁ with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (h | h | h | h)
          · cases h
          · cases h
          · cases h
            refine ⟨⟨Sum.inr 0, by simp [Sroots], by simp [dumbbellInc]⟩,
              ⟨Sum.inr (-1 : Fin n), ?_, ?_⟩⟩
            · simp only [Sroots, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
                Sum.inr.injEq, false_or]
              intro h1
              have h2 : (1 : Fin n) = 0 := by simpa using congrArg Neg.neg h1
              exact h0ne1n h2.symm
            · by_cases hn1 : (-1 : Fin n) = 0 <;> simp [dumbbellInc, hn1]
          · cases h
            refine ⟨⟨Sum.inr 0, by simp [Sroots], by simp [dumbbellInc]⟩,
              ⟨Sum.inr (1 : Fin n), ?_, ?_⟩⟩
            · simp [Sroots, h0ne1n.symm]
            · simp [dumbbellInc, h0ne1n.symm]
  have hIntEq : (Sroots.biUnion (dumbbellInc m n)) \ boundaryLegs (dumbbellInc m n) Sroots = {none} := by
    rw [hBdEq]; ext l
    simp only [Sroots, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    cases l with
    | none => simp [dumbbellInc]
    | some a =>
      cases a with
      | inl i => simp [dumbbellInc]; tauto
      | inr j => simp [dumbbellInc]; tauto
  -- Define `T` with diagonal delta tensors on both roots!
  let T : ∀ e : DumbbellSite m n, HNTensorK K (fun _ => Fin d) (dumbbellInc m n e) := fun e =>
    if hL : e = Sum.inl 0 then
      cast (by rw [hL]) (fun x : LegAssign (fun _ => Fin d) (dumbbellInc m n (Sum.inl 0)) =>
        if x ⟨none, by simp [dumbbellInc]⟩ = x ⟨some (Sum.inl 0), by simp [dumbbellInc]⟩ ∧
           x ⟨some (Sum.inl 0), by simp [dumbbellInc]⟩ = x ⟨some (Sum.inl 1), by simp [dumbbellInc]⟩
        then (1 : K) else 0)
    else if hR : e = Sum.inr 0 then
      cast (by rw [hR]) (fun x : LegAssign (fun _ => Fin d) (dumbbellInc m n (Sum.inr 0)) =>
        if x ⟨none, by simp [dumbbellInc]⟩ = x ⟨some (Sum.inr 0), by simp [dumbbellInc]⟩ ∧
           x ⟨some (Sum.inr 0), by simp [dumbbellInc]⟩ = x ⟨some (Sum.inr 1), by simp [dumbbellInc]⟩
        then (1 : K) else 0)
    else fun _ => 1
  -- Evaluate `evalSubTNK` on `Sroots` for ANY bridge domain `B` and ANY tensor `F`!
  have hEvalSroots : ∀ (B : Type) [Fintype B]
      (F : ∀ e : DumbbellSite m n, HNTensorK K (replaceBridgeDom (fun _ => Fin d) B) (dumbbellInc m n e))
      (i j : Fin d),
      let xIJ : LegAssign (replaceBridgeDom (fun _ => Fin d) B) (boundaryLegs (dumbbellInc m n) Sroots) :=
        fun l => match hlv : l.val with
          | none => absurd (hBdEq ▸ (hlv ▸ l.2)) (by simp)
          | some (Sum.inl _) => i
          | some (Sum.inr _) => j
      evalSubTNK (dumbbellInc m n) F Sroots (boundaryLegs (dumbbellInc m n) Sroots) xIJ =
        ∑ s : B,
          F (Sum.inl 0) (fun l => match l.val with | none => s | some _ => i) *
          F (Sum.inr 0) (fun l => match l.val with | none => s | some _ => j) := by
    intro B _ F i j xIJ
    unfold evalSubTNK
    let eW : B ≃ LegAssign (replaceBridgeDom (fun _ => Fin d) B)
        ((Sroots.biUnion (dumbbellInc m n)) \ boundaryLegs (dumbbellInc m n) Sroots) :=
      { toFun := fun s l => match hlv : l.val with
          | none => s
          | some a => absurd (hIntEq ▸ (hlv ▸ l.2)) (by simp)
        invFun := fun w => w ⟨none, hIntEq ▸ Finset.mem_singleton_self none⟩
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
          cases lv with
          | none => rfl
          | some a => exact absurd (hIntEq ▸ hlv) (by simp) }
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro s _
    let eE : Fin 2 ≃ ↥Sroots :=
      { toFun := fun k => match k with
          | 0 => ⟨Sum.inl 0, by simp [Sroots]⟩
          | 1 => ⟨Sum.inr 0, by simp [Sroots]⟩
        invFun := fun e => if e.val = Sum.inl 0 then 0 else 1
        left_inv := fun k => by fin_cases k <;> simp
        right_inv := fun ⟨ev, hev⟩ => by
          rcases Finset.mem_insert.mp hev with rfl | h1
          · simp
          · have h2 := Finset.mem_singleton.mp h1; subst h2; simp }
    rw [← Equiv.prod_comp eE, Fin.prod_univ_two]
    dsimp only [eE, Equiv.coe_fn_mk]
    congr 1
    · congr 1; funext ⟨lv, hlv⟩
      cases lv with
      | none =>
        have hNotBd : (none : DumbbellLeg m n) ∉ boundaryLegs (dumbbellInc m n) Sroots := by rw [hBdEq]; simp
        simp only [hNotBd, ↓reduceDIte, eW]; rfl
      | some a =>
        cases a with
        | inl k =>
          have hInBd : (some (Sum.inl k) : DumbbellLeg m n) ∈ boundaryLegs (dumbbellInc m n) Sroots := by
            simp [dumbbellInc] at hlv; rw [hBdEq]; rcases hlv with rfl | rfl <;> simp
          simp only [hInBd, ↓reduceDIte, xIJ]; rfl
        | inr k => simp [dumbbellInc] at hlv
    · congr 1; funext ⟨lv, hlv⟩
      cases lv with
      | none =>
        have hNotBd : (none : DumbbellLeg m n) ∉ boundaryLegs (dumbbellInc m n) Sroots := by rw [hBdEq]; simp
        simp only [hNotBd, ↓reduceDIte, eW]; rfl
      | some a =>
        cases a with
        | inr k =>
          have hInBd : (some (Sum.inr k) : DumbbellLeg m n) ∈ boundaryLegs (dumbbellInc m n) Sroots := by
            simp [dumbbellInc] at hlv; rw [hBdEq]; rcases hlv with rfl | rfl <;> simp
          simp only [hInBd, ↓reduceDIte, xIJ]; rfl
        | inl k => simp [dumbbellInc] at hlv
  refine ⟨T, fun BNew _ _ T' hMatch => ?_⟩
  let A : Matrix (Fin d) BNew K := Matrix.of fun i s =>
    T' (Sum.inl 0) (fun l => match l.val with | none => s | some _ => i)
  let B : Matrix BNew (Fin d) K := Matrix.of fun s j =>
    T' (Sum.inr 0) (fun l => match l.val with | none => s | some _ => j)
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let xIJ : LegAssign (fun _ => Fin d) (boundaryLegs (dumbbellInc m n) Sroots) :=
      fun l => match l.val with
        | none => i
        | some (Sum.inl _) => i
        | some (Sum.inr _) => j
    have hM := hMatch xIJ
    have hL := hEvalSroots BNew T' i j
    let x' : LegAssign (replaceBridgeDom (fun _ => Fin d) BNew) (boundaryLegs (dumbbellInc m n) Sroots) :=
      fun l => match hlv : l.val with
        | none => absurd (hlv ▸ l.2) (by
            intro hbd; rcases (Finset.mem_filter.mp hbd).2.2 with ⟨eOut, heOut, hle⟩
            rcases (dumbbell_none_mem_iff eOut).mp hle with rfl | rfl
            · exact heOut (by simp [Sroots])
            · exact heOut (by simp [Sroots]))
        | some a => xIJ ⟨some a, hlv ▸ l.2⟩
    have hXEq : x' =
        (fun l : ↥(boundaryLegs (dumbbellInc m n) Sroots) =>
          match hlv : l.val with
          | none => absurd (hBdEq ▸ (hlv ▸ l.2)) (by simp)
          | some (Sum.inl _) => i
          | some (Sum.inr _) => j) := by
      funext ⟨lv, hlv⟩
      cases lv with
      | none => exact absurd (hBdEq ▸ hlv) (by simp)
      | some a => cases a <;> rfl
    change evalSubTNK (dumbbellInc m n) T' Sroots (boundaryLegs (dumbbellInc m n) Sroots) x' =
      evalSubTNK (dumbbellInc m n) T Sroots (boundaryLegs (dumbbellInc m n) Sroots) xIJ at hM
    rw [hXEq, hL] at hM
    -- Evaluate RHS on `T`!
    have hDomId : replaceBridgeDom (m := m) (n := n) (fun _ => Fin d) (Fin d) = fun _ => Fin d :=
      funext fun (l : DumbbellLeg m n) => by cases l <;> rfl
    have hR : evalSubTNK (dumbbellInc m n) T Sroots (boundaryLegs (dumbbellInc m n) Sroots) xIJ =
        if i = j then 1 else 0 := by
      rw [evalSubTNK_cast_domain (dumbbellInc m n) hDomId T rfl rfl xIJ
        (fun l => match hlv : l.val with
          | none => absurd (hBdEq ▸ (hlv ▸ l.2)) (by simp)
          | some (Sum.inl _) => i
          | some (Sum.inr _) => j)
        (fun ⟨lv, hlv⟩ => by
          cases lv with
          | none => exact absurd (hBdEq ▸ hlv) (by simp)
          | some a => cases a <;> rfl)]
      rw [hEvalSroots (Fin d) (cast (by rw [hDomId]) T) i j]
      have hCastT : ∀ (e : DumbbellSite m n) (y : LegAssign (replaceBridgeDom (fun _ => Fin d) (Fin d)) (dumbbellInc m n e)),
          (cast (by rw [hDomId]) T : ∀ e, HNTensorK K (replaceBridgeDom (fun _ => Fin d) (Fin d)) (dumbbellInc m n e)) e y =
          T e (fun l => cast (congrFun hDomId l.val) (y l)) := by
        have hGen : ∀ (D₁ D₂ : DumbbellLeg m n → Type) (hD : D₁ = D₂)
            (F : ∀ e, HNTensorK K D₂ (dumbbellInc m n e)) (e : DumbbellSite m n)
            (y : LegAssign D₁ (dumbbellInc m n e)),
            (cast (by rw [hD]) F : ∀ e, HNTensorK K D₁ (dumbbellInc m n e)) e y =
            F e (fun l => cast (congrFun hD l.val) (y l)) := by
          intro D₁ D₂ hD; subst hD; intro F e y; rfl
        exact hGen _ _ hDomId T
      have hTerm : ∀ s : Fin d,
          (cast (by rw [hDomId]) T : ∀ e, HNTensorK K (replaceBridgeDom (fun _ => Fin d) (Fin d)) (dumbbellInc m n e))
            (Sum.inl 0) (fun l => match l.val with | none => s | some _ => i) *
          (cast (by rw [hDomId]) T : ∀ e, HNTensorK K (replaceBridgeDom (fun _ => Fin d) (Fin d)) (dumbbellInc m n e))
            (Sum.inr 0) (fun l => match l.val with | none => s | some _ => j) =
          if s = i ∧ s = j then 1 else 0 := fun s => by
        rw [hCastT, hCastT]
        have hCastFin : ∀ (l : DumbbellLeg m n) (x : replaceBridgeDom (fun _ => Fin d) (Fin d) l),
            cast (congrFun hDomId l) x = match l with | none => x | some _ => x := by
          rintro (_ | _) x <;> rfl
        simp only [T, reduceCtorEq, ↓reduceDIte, hCastFin]
        by_cases hsi : s = i <;> by_cases hsj : s = j <;> simp [hsi, hsj]
      simp_rw [hTerm]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro s _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero; intro s _
        have hnot : ¬ (s = i ∧ s = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
        simp [hnot]
    rw [← hR]
    simpa [A, B] using hM
  -- Surjectivity of `v ↦ A *ᵥ v : (BNew → K) →ₗ[K] (Fin d → K)` gives `d ≤ Fintype.card BNew`!
  let fA : (BNew → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun v => A *ᵥ v
      map_add' := Matrix.mulVec_add A
      map_smul' := fun c v => Matrix.mulVec_smul A c v }
  have hSurj : Function.Surjective fA := by
    intro v
    refine ⟨B *ᵥ v, ?_⟩
    change A *ᵥ (B *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hRangeTop : LinearMap.range fA = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hLe := LinearMap.finrank_range_le fA
  rw [hRangeTop, finrank_top] at hLe
  have hCard1 : Module.finrank K (Fin d → K) = d := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one,
        Finset.card_univ, Fintype.card_fin]
  have hCard2 : Module.finrank K (BNew → K) = Fintype.card BNew := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one,
        Finset.card_univ]
  rw [hCard1, hCard2] at hLe
  exact hLe

end Part5DumbbellBridge

end TCOneLongArmCutoffAndPrefixBarriers
end Causality
