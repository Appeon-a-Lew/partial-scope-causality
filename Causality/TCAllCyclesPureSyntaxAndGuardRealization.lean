import Causality.TCPureSyntaxAndCharPCycles
import Causality.TCAllDomainGoal2AComplete
import Causality.TCTheta222AndFigure8ClosedLobes
import Causality.TCMultiPortNoGoAndTheta122
import Causality.TCGeneralTNGenInv

/-!
# Module #140: Complete Fixed-Leg Pure `GenInvTNEq` Compilation for All Unit-Winding Cycles & Closed-Lobe Figure-Eights, Unobserved-Hub `C₃ ∨ C₄` Grid Compilation, and Universal Causal District-Guard Realization (`TCAllCyclesPureSyntaxAndGuardRealization`)

Formalizes Round 15a (`15a.md`, `15a-guard-realization.md`) with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, and ZERO `Analysis` imports:

## Part 1 — Complete Fixed-Leg Pure `GenInvTNEq` Compilation for All Unit-Winding Cycles `C_n` (`15a.md` §§1–5)
- Cast-free 2-leg algebra (`pathJoin`, `pairTrace`, `genInvPair`) with associativity, cyclic trace
  shifting, and left/right block pull-through (`genInvPair_pull_left`, `genInvPair_pull_right`).
- Fixed-label parsing `longPath` of arbitrary-length paths on `C_n` with distinct physical endpoints,
  canonical reassociation (`longPath_split`), shift invariance (`longPath_shift_n`), and interior
  monochromatic premise swapping (`longPath_premiseSwap`).
- Single-inverse cyclic state `longInvState` (`H_d(q, p)`) and cut connectivity (`longInvState_connected`).
- Two-inverse double-sandwich state `twoInvState` (`D_{d,e}(x, y)`) and cut connectivity (`twoInvState_connected`).
- Both fixed-leg insertions `oldInv_eq_twoInv` and `newInv_eq_twoInv` yielding the arbitrary-length
  rectangular telescope `longInvState_telescope` (`H_{n-1} = H_d` for all `d ≥ n - 1`, `d % n ≠ 0`).
- Record-interval existence `periodicWalk_twoRecordIntervals` and full prefix-swap compilation
  **`cycle_openArc_genInvTNEq_of_unitWinding`** (arbitrary `n ≥ 3`, arbitrary backward excursion `D`!)
  and **`cycle_genInvTNEq_iff_entails`** (complete pure `GenInvTNEq` characterization on ALL `C_n`, `n ≥ 3`).

## Part 2 — All Closed-Lobe Figure-Eights `C_m ∨ C_n` (`m, n ≥ 3`) & `#132` Singular Grid Compilation (`15a.md` §§5, 7)
- **`closedLobe_genInvTNEq_iff_entails`**: Complete pure `GenInvTNEq` compilation for EVERY connected
  closed-lobe family on `C_m ∨ C_n` for ALL `m, n ≥ 3` (dropping the `m, n ∈ {3, 4}` restriction of `#136`).
- **`eqOnly_of_guardCycle`** and **`eqOnly_of_guardClosedLobe`**: Direct causal-graph lifts into
  `EqGeneralTNGenInvIdentifies` via `#136`'s `eqOnly_of_guardGenInvTNEq`.
- **`c3c4_unobservedHub_genInvTNEq`** and **`c3c4_unobservedHub_noCut_genInvTNEq`**: Explicit pure
  `GenInvTNEq` compilation of `#132`'s 5-input unobserved-hub `C₃ ∨ C₄` singular grid using one
  asymmetric rectangular inner inverse (`R = {2}`, `C = {0, 3, 5}`).

## Part 3 — Universal Causal District-Guard Realization of Internally-Connected Hypergraphs (`15a-guard-realization.md`)
- Explicit two-layer semi-Markovian ADMG `ownedIncidenceADMG inc owner`, inputs `ownedInput`, and
  observational target `ownedTarget` realizing ANY finite internally-connected boundary-closed
  hypergraph `(E, L, inc, Prem)` (`owned_districtGuardPrem_eq`).
- **`owned_PG_iff_hyperTNEntails`**: `PGIdentifiable ↔ HyperTNEntails` on the realized ADMG.
- **`owned_eqOnly_of_genInvTNEq`**, **`owned_not_eqOnly_of_not_hyperTNEntailsK`**, and
  **`charP_separator_implies_eqOnly_incomplete`**: Over ANY field `K` (arbitrary characteristic `0` or
  prime `p`), any hypergraph counterexample `¬ HyperTNEntailsK K inc Prem` yields a regular
  (`AllMargNonzero`) normalized `FieldCausalModel` counterpair over
  `FractionRing (Polynomial (FractionRing (Polynomial K)))`, immediately ruling out
  `EqGeneralTNGenInvIdentifies` via `#136`'s `sound_fieldSEM_allChar`.
-/

set_option autoImplicit false

namespace Causality.TCAllCyclesPureSyntaxAndGuardRealization

open scoped BigOperators
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCSyntacticGraphSeparation
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCRealificationAndAffRel
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCMultiPortNoGoAndTheta122
  hiding theta122Inc
open Causality.TCTheta222AndFigure8ClosedLobes
  hiding theta122Inc
open Causality.TCPureSyntaxAndCharPCycles

/-! ==========================================================================
## Part 1 — Complete Fixed-Leg Pure `GenInvTNEq` Compilation for All Unit-Winding Cycles `C_n`
========================================================================== -/

section AllCyclesPureSyntax

/-! ### 1a. Modular Arithmetic & Cast-Free 2-Leg Algebra (`pathJoin`, `pairTrace`, `genInvPair`) -/

private lemma cycFin_zero' {n : ℕ} [NeZero n] (off : Fin n) : cycFin off 0 = off := by
  simp [cycFin]

private lemma cycFin_add' {n : ℕ} [NeZero n] (off : Fin n) (a b : ℕ) :
    cycFin off (a + b) = cycFin off a + finNat n b := by
  simp [cycFin, finNat_add, add_assoc]

private lemma cycFin_succ' {n : ℕ} [NeZero n] (off : Fin n) (a : ℕ) :
    cycFin off (a + 1) = cycFin off a + 1 := by
  rw [cycFin_add', finNat_one]

private lemma cycFin_add_n' {n : ℕ} [NeZero n] (off : Fin n) (a : ℕ) :
    cycFin off (a + n) = cycFin off a := by
  rw [cycFin_add', finNat_self, add_zero]

private lemma cycFin_eq_iff {n : ℕ} [NeZero n] (off : Fin n) (a b : ℕ) :
    cycFin off a = cycFin off b ↔ a % n = b % n := by
  unfold cycFin
  constructor
  · intro h
    have h1 : finNat n a = finNat n b := add_left_cancel h
    have h2 := congrArg Fin.val h1
    simpa only [finNat_val] using h2
  · intro h
    congr 1; apply Fin.ext
    simpa only [finNat_val] using h

private lemma cycFin_ne_of_mod {n : ℕ} [NeZero n] (off : Fin n) {a b : ℕ}
    (h : a % n ≠ b % n) : cycFin off a ≠ cycFin off b :=
  fun heq => h ((cycFin_eq_iff off a b).mp heq)

private lemma cycInc_cycFin' {n : ℕ} [NeZero n] (off : Fin n) (a : ℕ) :
    cycleInc n (cycFin off a) = {cycFin off a, cycFin off (a + 1)} := by
  simp [cycleInc, cycFin_succ']

private lemma pair_union_sdiff {L : Type} [DecidableEq L] {a b c : L}
    (hab : a ≠ b) (hcb : c ≠ b) :
    (({a, b} : Finset L) ∪ {b, c}) \ {b} = {a, c} := by
  ext l
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inl rfl), hab⟩
    · exact ⟨Or.inr (Or.inr rfl), hcb⟩

private lemma pair_eq_union {L : Type} [DecidableEq L] (a b : L) :
    ({a, b} : Finset L) = ({a} : Finset L) ∪ {b} := by
  ext l; simp

/-- Binary contraction of two 2-leg path expressions across a shared joining leg `b`
distinct from both outer endpoints `a, c`. -/
def pathJoin {E L : Type} [DecidableEq L] {inc : E → Finset L} {a b c : L}
    (hab : a ≠ b) (hbc : b ≠ c)
    (e₁ : TNExpr inc {a, b}) (e₂ : TNExpr inc {b, c}) :
    TNExpr inc {a, c} :=
  .cast (pair_union_sdiff hab hbc.symm) (.sumOut {b} (.mul e₁ e₂))

private lemma pathJoin_congr {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {a b c : L} (hab : a ≠ b) (hbc : b ≠ c)
    {e₁ e₁' : TNExpr inc {a, b}} {e₂ e₂' : TNExpr inc {b, c}}
    (h₁ : GenInvTNEq inc Prem e₁ e₁') (h₂ : GenInvTNEq inc Prem e₂ e₂') :
    GenInvTNEq inc Prem (pathJoin hab hbc e₁ e₂) (pathJoin hab hbc e₁' e₂') :=
  .cast_congr _ (.sumOut_congr _ (.mul_congr h₁ h₂))

/-- Associativity of `pathJoin` when the four endpoints `a, b, c, d` are pairwise distinct. -/
private lemma pathJoin_assoc {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {a b c d : L}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e₁ : TNExpr inc {a, b}) (e₂ : TNExpr inc {b, c}) (e₃ : TNExpr inc {c, d}) :
    GenInvTNEq inc Prem
      (pathJoin hab hbd e₁ (pathJoin hbc hcd e₂ e₃))
      (pathJoin hac hcd (pathJoin hab hbc e₁ e₂) e₃) := by
  unfold pathJoin
  have hDisjC : Disjoint ({a, b} : Finset L) {c} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hac.symm, hbc.symm⟩
  have hDisjB : Disjoint ({c, d} : Finset L) {b} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc, hbd⟩
  have sL1 : GenInvTNEq inc Prem
      (.cast (pair_union_sdiff hab hbd.symm)
        (.sumOut {b} (.mul e₁ (.cast (pair_union_sdiff hbc hcd.symm) (.sumOut {c} (.mul e₂ e₃))))))
      (.cast (by rw [pair_union_sdiff hbc hcd.symm]; exact pair_union_sdiff hab hbd.symm)
        (.sumOut {b} (.mul e₁ (.sumOut {c} (.mul e₂ e₃))))) := by
    refine (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_cast_right _ _ _))).trans ?_
    exact (GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _)
  have sL2 : GenInvTNEq inc Prem
      (.sumOut {b} (.mul e₁ (.sumOut {c} (.mul e₂ e₃))))
      (.cast (by
        ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hnot⟩
          have hnc : l ≠ c := fun hl => hnot (Or.inl hl)
          have hnb : l ≠ b := fun hl => hnot (Or.inr hl)
          refine ⟨?_, hnb⟩
          rcases hmem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hnc⟩
        · rintro ⟨h1 | ⟨h2, hnc⟩, hnb⟩
          · refine ⟨Or.inl h1, ?_⟩
            rintro (rfl | rfl)
            · exact (Finset.disjoint_left.mp hDisjC (by simpa using h1)) (Finset.mem_singleton_self _)
            · exact hnb rfl
          · refine ⟨Or.inr h2, ?_⟩
            rintro (rfl | rfl); exact hnc rfl; exact hnb rfl)
        (.sumOut ({c} ∪ {b}) (.mul e₁ (.mul e₂ e₃)))) := by
    have hPull := (GenInvTNEq.sumOut_mul_pull_left (Prem := Prem) {c} hDisjC e₁ (.mul e₂ e₃)).symm
    exact ((GenInvTNEq.sumOut_congr {b} (GenInvTNEq.cast_move_right _ hPull)).trans
      ((GenInvTNEq.sumOut_cast _ {b} _).trans (.cast_congr _ (.sumOut_sumOut {c} {b} _)))).trans
      (.cast_cast _ _ _)
  have hSetL : (({a, b} : Finset L) ∪ ({b, c} ∪ {c, d})) \ ({c} ∪ {b}) = {a, d} := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl) | ((rfl | rfl) | (rfl | rfl)), hnot⟩
      · exact Or.inl rfl
      · exact absurd (Or.inr rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inl rfl) hnot
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨Or.inl (Or.inl rfl), ?_⟩; rintro (h | h); exact hac h; exact hab h
      · refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩; rintro (h | h); exact hcd h.symm; exact hbd h.symm
  have sL : GenInvTNEq inc Prem
      (.cast (pair_union_sdiff hab hbd.symm)
        (.sumOut {b} (.mul e₁ (.cast (pair_union_sdiff hbc hcd.symm) (.sumOut {c} (.mul e₂ e₃))))))
      (.cast hSetL (.sumOut ({c} ∪ {b}) (.mul e₁ (.mul e₂ e₃)))) :=
    sL1.trans ((GenInvTNEq.cast_congr _ sL2).trans (.cast_cast _ _ _))
  have sR1 : GenInvTNEq inc Prem
      (.cast (pair_union_sdiff hac hcd.symm)
        (.sumOut {c} (.mul (.cast (pair_union_sdiff hab hbc.symm) (.sumOut {b} (.mul e₁ e₂))) e₃)))
      (.cast (by rw [pair_union_sdiff hab hbc.symm]; exact pair_union_sdiff hac hcd.symm)
        (.sumOut {c} (.mul (.sumOut {b} (.mul e₁ e₂)) e₃))) := by
    refine (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_cast_left _ _ _))).trans ?_
    exact (GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _)
  have sR2 : GenInvTNEq inc Prem
      (.sumOut {c} (.mul (.sumOut {b} (.mul e₁ e₂)) e₃))
      (.cast (by
        ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hnot⟩
          have hnb : l ≠ b := fun hl => hnot (Or.inl hl)
          have hnc : l ≠ c := fun hl => hnot (Or.inr hl)
          refine ⟨?_, hnc⟩
          rcases hmem with h1 | h2
          · exact Or.inl ⟨h1, hnb⟩
          · exact Or.inr h2
        · rintro ⟨⟨h1, hnb⟩ | h2, hnc⟩
          · refine ⟨Or.inl h1, ?_⟩
            rintro (rfl | rfl); exact hnb rfl; exact hnc rfl
          · refine ⟨Or.inr h2, ?_⟩
            rintro (rfl | rfl)
            · exact (Finset.disjoint_left.mp hDisjB (by simpa using h2)) (Finset.mem_singleton_self _)
            · exact hnc rfl)
        (.sumOut ({b} ∪ {c}) (.mul (.mul e₁ e₂) e₃))) := by
    have hPull := (GenInvTNEq.sumOut_mul_pull_right (Prem := Prem) {b} hDisjB (.mul e₁ e₂) e₃).symm
    exact ((GenInvTNEq.sumOut_congr {c} (GenInvTNEq.cast_move_right _ hPull)).trans
      ((GenInvTNEq.sumOut_cast _ {c} _).trans (.cast_congr _ (.sumOut_sumOut {b} {c} _)))).trans
      (.cast_cast _ _ _)
  have hSetR : ((({a, b} : Finset L) ∪ {b, c}) ∪ {c, d}) \ ({b} ∪ {c}) = {a, d} := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨((rfl | rfl) | (rfl | rfl)) | (rfl | rfl), hnot⟩
      · exact Or.inl rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨Or.inl (Or.inl (Or.inl rfl)), ?_⟩; rintro (h | h); exact hab h; exact hac h
      · refine ⟨Or.inr (Or.inr rfl), ?_⟩; rintro (h | h); exact hbd h.symm; exact hcd h.symm
  have hSetM : (({a, b} : Finset L) ∪ ({b, c} ∪ {c, d})) \ ({b} ∪ {c}) = {a, d} := by
    rw [Finset.union_comm ({b} : Finset L) {c}]; exact hSetL
  have sR : GenInvTNEq inc Prem
      (.cast (pair_union_sdiff hac hcd.symm)
        (.sumOut {c} (.mul (.cast (pair_union_sdiff hab hbc.symm) (.sumOut {b} (.mul e₁ e₂))) e₃)))
      (.cast hSetR (.sumOut ({b} ∪ {c}) (.mul (.mul e₁ e₂) e₃))) :=
    sR1.trans ((GenInvTNEq.cast_congr _ sR2).trans (.cast_cast _ _ _))
  have sMid1 : GenInvTNEq inc Prem
      (.cast hSetR (.sumOut ({b} ∪ {c}) (.mul (.mul e₁ e₂) e₃)))
      (.cast hSetM (.sumOut ({b} ∪ {c}) (.mul e₁ (.mul e₂ e₃)))) :=
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_assoc e₁ e₂ e₃))).trans
      (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
  have sMid2 : GenInvTNEq inc Prem
      (.cast hSetM (.sumOut ({b} ∪ {c}) (.mul e₁ (.mul e₂ e₃))))
      (.cast hSetL (.sumOut ({c} ∪ {b}) (.mul e₁ (.mul e₂ e₃)))) :=
    sumOut_cast_set (Finset.union_comm ({b} : Finset L) {c}) hSetM hSetL _
  exact sL.trans (sMid2.symm.trans (sMid1.symm.trans sR.symm))

/-- Scalar trace contraction of two 2-leg expressions sharing endpoints `{a, b}`. -/
def pairTrace {E L : Type} [DecidableEq L] {inc : E → Finset L} {a b : L}
    (e₁ : TNExpr inc {a, b}) (e₂ : TNExpr inc {a, b}) : TNExpr inc ∅ :=
  .cast (by ext l; simp) (.sumOut ({a, b} : Finset L) (.mul e₁ e₂))

private lemma pairTrace_congr {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {a b : L}
    {e₁ e₁' e₂ e₂' : TNExpr inc {a, b}}
    (h₁ : GenInvTNEq inc Prem e₁ e₁') (h₂ : GenInvTNEq inc Prem e₂ e₂') :
    GenInvTNEq inc Prem (pairTrace e₁ e₂) (pairTrace e₁' e₂') :=
  .cast_congr _ (.sumOut_congr _ (.mul_congr h₁ h₂))

private lemma pairTrace_comm {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {a b : L}
    (e₁ e₂ : TNExpr inc {a, b}) :
    GenInvTNEq inc Prem (pairTrace e₁ e₂) (pairTrace e₂ e₁) := by
  unfold pairTrace
  exact ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_comm e₁ e₂))).trans
    (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)

private lemma pairTrace_swap_legs {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {a b : L}
    (e₁ e₂ : TNExpr inc {a, b}) :
    GenInvTNEq inc Prem
      (pairTrace (.cast (Finset.pair_comm a b) e₁) (.cast (Finset.pair_comm a b) e₂))
      (pairTrace e₁ e₂) := by
  unfold pairTrace
  have m1 := ((GenInvTNEq.mul_cast_left (Prem := Prem) (Finset.pair_comm a b) e₁
      (.cast (Finset.pair_comm a b) e₂)).trans
    (.cast_congr _ (.mul_cast_right (Finset.pair_comm a b) e₁ e₂))).trans (.cast_cast _ _ _)
  refine (((GenInvTNEq.cast_congr _ (.sumOut_congr _ m1)).trans
    (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
  exact sumOut_cast_set (Finset.pair_comm b a) _ _ _

/-- Cyclic trace shift: `Tr((e₁ ∘ e₂) * e₃) = Tr(e₁ * (e₂ ∘ e₃))` for `e₁ : {a, b}`,
`e₂ : {b, c}`, `e₃ : {c, a}` with `a, b, c` pairwise distinct! -/
private lemma pairTrace_shift {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {a b c : L} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (e₁ : TNExpr inc {a, b}) (e₂ : TNExpr inc {b, c}) (e₃ : TNExpr inc {c, a}) :
    GenInvTNEq inc Prem
      (pairTrace (pathJoin hab hbc e₁ e₂) (.cast (Finset.pair_comm c a) e₃))
      (pairTrace (.cast (Finset.pair_comm a b) e₁) (pathJoin hbc hac.symm e₂ e₃)) := by
  unfold pairTrace pathJoin
  have hDisjB : Disjoint ({c, a} : Finset L) {b} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc, hab.symm⟩
  have hDisjC : Disjoint ({a, b} : Finset L) {c} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hac.symm, hbc.symm⟩
  have hL : GenInvTNEq (S := ∅) inc Prem
      (.cast (by ext l; simp)
        (.sumOut ({a, c} : Finset L)
          (.mul (.cast (pair_union_sdiff hab hbc.symm) (.sumOut {b} (.mul e₁ e₂)))
                (.cast (Finset.pair_comm c a) e₃))))
      (.cast (by ext l; simp)
        (.sumOut ({b} ∪ {a, c}) (.mul (.mul e₁ e₂) e₃))) := by
    have s1 : GenInvTNEq (S := ∅) inc Prem
        (.cast (by ext l; simp)
          (.sumOut ({a, c} : Finset L)
            (.mul (.cast (pair_union_sdiff hab hbc.symm) (.sumOut {b} (.mul e₁ e₂)))
                  (.cast (Finset.pair_comm c a) e₃))))
        (.cast (by ext l; simp; rintro (rfl | rfl | ⟨rfl | rfl | rfl, hnb⟩) hna <;> first | rfl | exact absurd rfl hna | exact absurd rfl hnb)
          (.sumOut ({a, c} : Finset L) (.mul (.sumOut {b} (.mul e₁ e₂)) e₃))) := by
      have m := ((GenInvTNEq.mul_cast_left (Prem := Prem) (pair_union_sdiff hab hbc.symm)
          (.sumOut {b} (.mul e₁ e₂)) (.cast (Finset.pair_comm c a) e₃)).trans
        (.cast_congr _ (.mul_cast_right (Finset.pair_comm c a) (.sumOut {b} (.mul e₁ e₂)) e₃))).trans
        (.cast_cast _ _ _)
      exact ((GenInvTNEq.cast_congr _ (.sumOut_congr _ m)).trans
        (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
    have hPull := (GenInvTNEq.sumOut_mul_pull_right (Prem := Prem) {b} hDisjB (.mul e₁ e₂) e₃).symm
    exact s1.trans (((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (GenInvTNEq.cast_move_right _ hPull)).trans
      ((GenInvTNEq.sumOut_cast _ _ _).trans (.cast_congr _ (.sumOut_sumOut _ _ _))))).trans
      (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
  have hR : GenInvTNEq (S := ∅) inc Prem
      (.cast (by ext l; simp)
        (.sumOut ({b, a} : Finset L)
          (.mul (.cast (Finset.pair_comm a b) e₁)
                (.cast (pair_union_sdiff hbc hac) (.sumOut {c} (.mul e₂ e₃))))))
      (.cast (by ext l; simp; rintro (rfl | rfl | rfl) hnb hnc <;> first | rfl | exact absurd rfl hnb | exact absurd rfl hnc)
        (.sumOut ({c} ∪ {b, a}) (.mul e₁ (.mul e₂ e₃)))) := by
    have s1 : GenInvTNEq (S := ∅) inc Prem
        (.cast (by ext l; simp)
          (.sumOut ({b, a} : Finset L)
            (.mul (.cast (Finset.pair_comm a b) e₁)
                  (.cast (pair_union_sdiff hbc hac) (.sumOut {c} (.mul e₂ e₃))))))
        (.cast (by ext l; simp; rintro (rfl | rfl | ⟨rfl | rfl | rfl, hnc⟩) hnb <;> first | rfl | exact absurd rfl hnb | exact absurd rfl hnc)
          (.sumOut ({b, a} : Finset L) (.mul e₁ (.sumOut {c} (.mul e₂ e₃))))) := by
      have m := ((GenInvTNEq.mul_cast_left (Prem := Prem) (Finset.pair_comm a b)
          e₁ (.cast (pair_union_sdiff hbc hac) (.sumOut {c} (.mul e₂ e₃)))).trans
        (.cast_congr _ (.mul_cast_right (pair_union_sdiff hbc hac) e₁ (.sumOut {c} (.mul e₂ e₃))))).trans
        (.cast_cast _ _ _)
      exact ((GenInvTNEq.cast_congr _ (.sumOut_congr _ m)).trans
        (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
    have hPull := (GenInvTNEq.sumOut_mul_pull_left (Prem := Prem) {c} hDisjC e₁ (.mul e₂ e₃)).symm
    exact s1.trans (((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (GenInvTNEq.cast_move_right _ hPull)).trans
      ((GenInvTNEq.sumOut_cast _ _ _).trans (.cast_congr _ (.sumOut_sumOut _ _ _))))).trans
      (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
  have hSet : ({b} ∪ {a, c} : Finset L) = {c} ∪ {b, a} := by
    ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hMid : GenInvTNEq (S := ∅) inc Prem
      (.cast (by ext l; simp) (.sumOut ({b} ∪ {a, c}) (.mul (.mul e₁ e₂) e₃)))
      (.cast (by ext l; simp; rintro (rfl | rfl | rfl) hnb hnc <;> first | rfl | exact absurd rfl hnb | exact absurd rfl hnc) (.sumOut ({c} ∪ {b, a}) (.mul e₁ (.mul e₂ e₃)))) :=
    (((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_assoc e₁ e₂ e₃))).trans
      (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans
      (sumOut_cast_set hSet _ _ _)
  exact hL.trans (hMid.trans hR.symm)

/-- Cast-free 2-leg generalized-inverse sandwich `e₁ * J(body) * e₂ : TNExpr inc {s₁, s₂}`. -/
def genInvPair {E L : Type} [DecidableEq L] {inc : E → Finset L}
    {r c s₁ s₂ : L} (hrc : r ≠ c) (hs₁c : s₁ ≠ c) (hrs₂ : r ≠ s₂) (hs₁s₂ : s₁ ≠ s₂)
    (e₁ : TNExpr inc {s₁, c}) (body : TNExpr inc {r, c}) (e₂ : TNExpr inc {r, s₂}) :
    TNExpr inc {s₁, s₂} :=
  .cast (pair_eq_union s₁ s₂).symm
    (.genInvContr (R := {r}) (C := {c}) (S₁ := {s₁}) (S₂ := {s₂})
      (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
      (Finset.disjoint_singleton.mpr hrs₂) (Finset.disjoint_singleton.mpr hs₁s₂)
      (.cast (pair_eq_union s₁ c) e₁) (.cast (pair_eq_union r c) body) (.cast (pair_eq_union r s₂) e₂))

private lemma genInvPair_congr {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {r c s₁ s₂ : L} (hrc : r ≠ c) (hs₁c : s₁ ≠ c) (hrs₂ : r ≠ s₂) (hs₁s₂ : s₁ ≠ s₂)
    {e₁ e₁' : TNExpr inc {s₁, c}} {b b' : TNExpr inc {r, c}} {e₂ e₂' : TNExpr inc {r, s₂}}
    (h₁ : GenInvTNEq inc Prem e₁ e₁') (hb : GenInvTNEq inc Prem b b') (h₂ : GenInvTNEq inc Prem e₂ e₂') :
    GenInvTNEq inc Prem
      (genInvPair hrc hs₁c hrs₂ hs₁s₂ e₁ b e₂)
      (genInvPair hrc hs₁c hrs₂ hs₁s₂ e₁' b' e₂') :=
  .cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ h₁) (.cast_congr _ hb) (.cast_congr _ h₂))

private lemma genInvPair_self {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {r c : L} (hrc : r ≠ c) (body : TNExpr inc {r, c}) :
    GenInvTNEq inc Prem (genInvPair hrc hrc hrc hrc body body body) body := by
  unfold genInvPair
  exact ((GenInvTNEq.cast_congr _ (.genInv_self _ (.cast (pair_eq_union r c) body))).trans
    (.cast_cast _ _ _)).trans (.cast_rfl _)

/-- **Cast-free Right-Flank Pull-Through (`genInvPair_pull_right`):**
`genInvPair e₁ body (pathJoin e₂ blk) = pathJoin (genInvPair e₁ body e₂) blk`! -/
private lemma genInvPair_pull_right {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {r c s₁ s₂ t : L}
    (hrc : r ≠ c) (hs₁c : s₁ ≠ c) (hrs₂ : r ≠ s₂) (hs₁s₂ : s₁ ≠ s₂)
    (hrt : r ≠ t) (hs₁t : s₁ ≠ t) (hs₂t : s₂ ≠ t)
    (e₁ : TNExpr inc {s₁, c}) (body : TNExpr inc {r, c})
    (e₂ : TNExpr inc {r, s₂}) (blk : TNExpr inc {s₂, t}) :
    GenInvTNEq inc Prem
      (genInvPair hrc hs₁c hrt hs₁t e₁ body (pathJoin hrs₂ hs₂t e₂ blk))
      (pathJoin hs₁s₂ hs₂t (genInvPair hrc hs₁c hrs₂ hs₁s₂ e₁ body e₂) blk) := by
  unfold genInvPair pathJoin
  have hRV : Disjoint ({r} : Finset L) {s₂, t} := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hrs₂, hrt⟩
  have hS₁V : Disjoint ({s₁} : Finset L) {s₂, t} := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hs₁s₂, hs₁t⟩
  have hS2Eq : (({s₂} : Finset L) ∪ {s₂, t}) \ {s₂} = {t} := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact absurd rfl hne
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hs₂t.symm⟩
  -- Transform RHS into `genInvContr` via `genInv_mul_right` + `genInv_sumOut_right` + `genInvContr_cast_S2`!
  set e1' := TNExpr.cast (pair_eq_union s₁ c) e₁
  set b' := TNExpr.cast (pair_eq_union r c) body
  set e2' := TNExpr.cast (pair_eq_union r s₂) e₂
  have hMul := GenInvTNEq.genInv_mul_right (Prem := Prem)
    (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
    (Finset.disjoint_singleton.mpr hrs₂) (Finset.disjoint_singleton.mpr hs₁s₂)
    hRV hS₁V e1' b' e2' blk
  have hSum := GenInvTNEq.genInv_sumOut_right (Prem := Prem)
    (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hrs₂, hRV⟩)
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hs₁s₂, hS₁V⟩)
    {s₂} (Finset.disjoint_singleton.mpr hrs₂.symm) (Finset.disjoint_singleton.mpr hs₁s₂.symm)
    e1' b' (.cast (Finset.union_assoc {r} {s₂} {s₂, t}) (.mul e2' blk))
  have hFlankSet : (({r} : Finset L) ∪ ({s₂} ∪ {s₂, t})) \ {s₂} = {r} ∪ ({s₂} ∪ {s₂, t}) \ {s₂} := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact Or.inr ⟨Or.inr (Or.inr rfl), hne⟩
    · rintro (rfl | ⟨rfl | rfl | rfl, hne⟩)
      · exact ⟨Or.inl rfl, hrs₂⟩
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hne⟩
  set flankExpr := TNExpr.cast hFlankSet
    (.sumOut {s₂} (.cast (Finset.union_assoc {r} {s₂} {s₂, t}) (.mul e2' blk)))
  have hR1 : GenInvTNEq inc Prem
      (.cast (pair_union_sdiff hs₁s₂ hs₂t.symm)
        (.sumOut {s₂} (.mul (.cast (pair_eq_union s₁ s₂).symm
          (.genInvContr (R := {r}) (C := {c}) (S₁ := {s₁}) (S₂ := {s₂})
            (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
            (Finset.disjoint_singleton.mpr hrs₂) (Finset.disjoint_singleton.mpr hs₁s₂)
            e1' b' e2')) blk)))
      (.cast (by rw [hS2Eq]; exact (pair_eq_union s₁ t).symm)
        (.genInvContr (R := {r}) (C := {c}) (S₁ := {s₁}) (S₂ := ({s₂} ∪ {s₂, t}) \ {s₂})
          (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
          (Finset.disjoint_of_subset_right Finset.sdiff_subset
            (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hrs₂, hRV⟩))
          (Finset.disjoint_of_subset_right Finset.sdiff_subset
            (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hs₁s₂, hS₁V⟩))
          e1' b' flankExpr)) := by
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr {s₂} (.mul_cast_left _ _ _))).trans
      (.cast_congr _ (.sumOut_cast _ {s₂} _))).trans (.cast_cast _ _ _)).trans ?_
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr {s₂} hMul)).trans
      (.cast_congr _ (.sumOut_cast _ {s₂} _))).trans (.cast_cast _ _ _)).trans ?_
    exact (GenInvTNEq.cast_congr _ hSum).trans (.cast_cast _ _ _)
  have hR2 := genInvContr_cast_S2 (Prem := Prem) hS2Eq
    (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
    (Finset.disjoint_of_subset_right Finset.sdiff_subset
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hrs₂, hRV⟩))
    (Finset.disjoint_of_subset_right Finset.sdiff_subset
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hs₁s₂, hS₁V⟩))
    (Finset.disjoint_singleton.mpr hrt) (Finset.disjoint_singleton.mpr hs₁t)
    (by rw [hS2Eq]; exact (pair_eq_union s₁ t).symm) (pair_eq_union s₁ t).symm
    e1' b' flankExpr
  have hFlank : GenInvTNEq inc Prem
      (.cast (by rw [hS2Eq]) flankExpr)
      (.cast (pair_eq_union r t)
        (.cast (pair_union_sdiff hrs₂ hs₂t.symm) (.sumOut {s₂} (.mul e₂ blk)))) := by
    refine (((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.sumOut_cast _ _ _))).trans
      (.cast_cast _ _ _)).trans ?_
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr {s₂} (.mul_cast_left (pair_eq_union r s₂) e₂ blk))).trans
      (.cast_congr _ (.sumOut_cast _ {s₂} _))).trans (.cast_cast _ _ _)).trans ?_
    exact (GenInvTNEq.cast_cast _ _ _).symm
  exact (hR1.trans (hR2.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) hFlank)))).symm

/-- **Cast-free Left-Flank Pull-Through (`genInvPair_pull_left`):**
`genInvPair (pathJoin blk e₁) body e₂ = pathJoin blk (genInvPair e₁ body e₂)`! -/
private lemma genInvPair_pull_left {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {r c s₁ s₂ t : L}
    (hrc : r ≠ c) (hs₁c : s₁ ≠ c) (hrs₂ : r ≠ s₂) (hs₁s₂ : s₁ ≠ s₂)
    (htc : t ≠ c) (hts₂ : t ≠ s₂) (hts₁ : t ≠ s₁)
    (blk : TNExpr inc {t, s₁})
    (e₁ : TNExpr inc {s₁, c}) (body : TNExpr inc {r, c}) (e₂ : TNExpr inc {r, s₂}) :
    GenInvTNEq inc Prem
      (genInvPair hrc htc hrs₂ hts₂ (pathJoin hts₁ hs₁c blk e₁) body e₂)
      (pathJoin hts₁ hs₁s₂ blk (genInvPair hrc hs₁c hrs₂ hs₁s₂ e₁ body e₂)) := by
  unfold genInvPair pathJoin
  have hUC : Disjoint ({t, s₁} : Finset L) {c} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨htc.symm, hs₁c.symm⟩
  have hUS₂ : Disjoint ({t, s₁} : Finset L) {s₂} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hts₂.symm, hs₁s₂.symm⟩
  have hS1Eq : (({t, s₁} : Finset L) ∪ {s₁}) \ {s₁} = {t} := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl) | rfl, hne⟩
      · rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
    · rintro rfl; exact ⟨Or.inl (Or.inl rfl), hts₁⟩
  set e1' := TNExpr.cast (pair_eq_union s₁ c) e₁
  set b' := TNExpr.cast (pair_eq_union r c) body
  set e2' := TNExpr.cast (pair_eq_union r s₂) e₂
  have hMul := GenInvTNEq.genInv_mul_left (Prem := Prem)
    (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
    (Finset.disjoint_singleton.mpr hrs₂) (Finset.disjoint_singleton.mpr hs₁s₂)
    hUC hUS₂ blk e1' b' e2'
  have hSum := GenInvTNEq.genInv_sumOut_left (Prem := Prem)
    (Finset.disjoint_singleton.mpr hrc)
    (Finset.disjoint_union_left.mpr ⟨hUC, Finset.disjoint_singleton.mpr hs₁c⟩)
    (Finset.disjoint_singleton.mpr hrs₂)
    (Finset.disjoint_union_left.mpr ⟨hUS₂, Finset.disjoint_singleton.mpr hs₁s₂⟩)
    {s₁} (Finset.disjoint_singleton.mpr hs₁c) (Finset.disjoint_singleton.mpr hs₁s₂)
    (.cast (Finset.union_assoc {t, s₁} {s₁} {c}).symm (.mul blk e1')) b' e2'
  have hFlankSet : ((({t, s₁} : Finset L) ∪ {s₁}) ∪ {c}) \ {s₁} = ({t, s₁} ∪ {s₁}) \ {s₁} ∪ {c} := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨((rfl | rfl) | rfl) | rfl, hne⟩
      · exact Or.inl ⟨Or.inl (Or.inl rfl), hne⟩
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (⟨(rfl | rfl) | rfl, hne⟩ | rfl)
      · exact ⟨Or.inl (Or.inl (Or.inl rfl)), hne⟩
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact ⟨Or.inr rfl, hs₁c.symm⟩
  set flankExpr := TNExpr.cast hFlankSet
    (.sumOut {s₁} (.cast (Finset.union_assoc {t, s₁} {s₁} {c}).symm (.mul blk e1')))
  have hR1 : GenInvTNEq inc Prem
      (.cast (pair_union_sdiff hts₁ hs₁s₂.symm)
        (.sumOut {s₁} (.mul blk (.cast (pair_eq_union s₁ s₂).symm
          (.genInvContr (R := {r}) (C := {c}) (S₁ := {s₁}) (S₂ := {s₂})
            (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
            (Finset.disjoint_singleton.mpr hrs₂) (Finset.disjoint_singleton.mpr hs₁s₂)
            e1' b' e2')))))
      (.cast (by rw [hS1Eq]; exact (pair_eq_union t s₂).symm)
        (.genInvContr (R := {r}) (C := {c}) (S₁ := ({t, s₁} ∪ {s₁}) \ {s₁}) (S₂ := {s₂})
          (Finset.disjoint_singleton.mpr hrc)
          (Finset.disjoint_of_subset_left Finset.sdiff_subset
            (Finset.disjoint_union_left.mpr ⟨hUC, Finset.disjoint_singleton.mpr hs₁c⟩))
          (Finset.disjoint_singleton.mpr hrs₂)
          (Finset.disjoint_of_subset_left Finset.sdiff_subset
            (Finset.disjoint_union_left.mpr ⟨hUS₂, Finset.disjoint_singleton.mpr hs₁s₂⟩))
          flankExpr b' e2')) := by
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr {s₁} (.mul_cast_right _ _ _))).trans
      (.cast_congr _ (.sumOut_cast _ {s₁} _))).trans (.cast_cast _ _ _)).trans ?_
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr {s₁} hMul)).trans
      (.cast_congr _ (.sumOut_cast _ {s₁} _))).trans (.cast_cast _ _ _)).trans ?_
    exact (GenInvTNEq.cast_congr _ hSum).trans (.cast_cast _ _ _)
  have hR2 := genInvContr_cast_S1 (Prem := Prem) hS1Eq
    (Finset.disjoint_singleton.mpr hrc)
    (Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_union_left.mpr ⟨hUC, Finset.disjoint_singleton.mpr hs₁c⟩))
    (Finset.disjoint_singleton.mpr hrs₂)
    (Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_union_left.mpr ⟨hUS₂, Finset.disjoint_singleton.mpr hs₁s₂⟩))
    (Finset.disjoint_singleton.mpr htc) (Finset.disjoint_singleton.mpr hts₂)
    (by rw [hS1Eq]; exact (pair_eq_union t s₂).symm) (pair_eq_union t s₂).symm
    flankExpr b' e2'
  have hFlank : GenInvTNEq inc Prem
      (.cast (by rw [hS1Eq]) flankExpr)
      (.cast (pair_eq_union t c)
        (.cast (pair_union_sdiff hts₁ hs₁c.symm) (.sumOut {s₁} (.mul blk e₁)))) := by
    refine (((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.sumOut_cast _ _ _))).trans
      (.cast_cast _ _ _)).trans ?_
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr {s₁} (.mul_cast_right (pair_eq_union s₁ c) blk e₁))).trans
      (.cast_congr _ (.sumOut_cast _ {s₁} _))).trans (.cast_cast _ _ _)).trans ?_
    exact (GenInvTNEq.cast_cast _ _ _).symm
  exact (hR1.trans (hR2.trans (.cast_congr _ (.genInv_congr _ _ _ _ hFlank (.refl _) (.refl _))))).symm

/-! ### 1b. Arbitrary-Length Fixed-Label Path Parser (`longPath`), Rebracketing & Interior Swaps (`15a.md` §1) -/

/-- Canonical first interior split of an interval `[u, v]` (`u + 2 ≤ v`, `u % n ≠ v % n`, `3 ≤ n`):
either `u + 1` (if `(u + 1) % n ≠ v % n`) or `u + 2` (when `(u + 1) % n = v % n`, which forces `v ≥ u + 1 + n > u + 2`). -/
def canonSplit (n u v : ℕ) : ℕ :=
  if (u + 1) % n ≠ v % n then u + 1 else u + 2

private lemma canonSplit_props {n u v : ℕ} (hn : 3 ≤ n) (h2 : u + 2 ≤ v) (_hres : u % n ≠ v % n) :
    u < canonSplit n u v ∧ canonSplit n u v < v ∧
    canonSplit n u v % n ≠ u % n ∧ canonSplit n u v % n ≠ v % n := by
  unfold canonSplit
  by_cases h1 : (u + 1) % n ≠ v % n
  · rw [ite_eq_left h1]
    refine ⟨by omega, by omega, ?_, h1⟩
    intro heq
    have hdiv : n ∣ (u + 1) - u := (Nat.modEq_iff_dvd' (by omega)).mp heq.symm
    have := Nat.le_of_dvd (by omega : 0 < (u + 1) - u) hdiv; omega
  · push Not at h1
    rw [ite_eq_right (not_not.mpr h1)]
    have hv_ge : u + 1 + n ≤ v := by
      have hdvd : n ∣ v - (u + 1) := (Nat.modEq_iff_dvd' (by omega)).mp h1
      have := Nat.le_of_dvd (by omega : 0 < v - (u + 1)) hdvd; omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro heq
      have hdvd : n ∣ (u + 2) - u := (Nat.modEq_iff_dvd' (by omega)).mp heq.symm
      have := Nat.le_of_dvd (by omega : 0 < (u + 2) - u) hdvd; omega
    · intro heq
      have h12 : (u + 2) % n = (u + 1) % n := heq.trans h1.symm
      have hdvd : n ∣ (u + 2) - (u + 1) := (Nat.modEq_iff_dvd' (by omega)).mp h12.symm
      have := Nat.le_of_dvd (by omega : 0 < (u + 2) - (u + 1)) hdvd; omega

/-- Fixed-label expression for an arbitrary-length path `[u, v)` (`u < v`, `u % n ≠ v % n`)
on `C_n` (`3 ≤ n`), recursively split at `canonSplit n u v`. -/
def longPath {n : ℕ} [NeZero n] (hn : 3 ≤ n) (off : Fin n) (cs : ℕ → Bool)
    (u v : ℕ) (huv : u < v) (hres : u % n ≠ v % n) :
    TNExpr (cycleInc n) {cycFin off u, cycFin off v} :=
  if h1 : v = u + 1 then
    .cast (by subst h1; exact cycInc_cycFin' off u) (.factor (cycFin off u) (cs u))
  else
    let m := canonSplit n u v
    have hm := canonSplit_props hn (by omega) hres
    pathJoin (cycFin_ne_of_mod off hm.2.2.1.symm) (cycFin_ne_of_mod off hm.2.2.2)
      (longPath hn off cs u m hm.1 hm.2.2.1.symm)
      (longPath hn off cs m v hm.2.1 hm.2.2.2)
termination_by v - u
decreasing_by all_goals omega

private lemma longPath_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (off : Fin n) (cs : ℕ → Bool)
    (u : ℕ) (hres : u % n ≠ (u + 1) % n) :
    longPath hn off cs u (u + 1) (by omega) hres =
      .cast (cycInc_cycFin' off u) (.factor (cycFin off u) (cs u)) := by
  rw [longPath]; simp

private lemma longPath_ge_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) (off : Fin n) (cs : ℕ → Bool)
    {u v : ℕ} (h2 : u + 2 ≤ v) (hres : u % n ≠ v % n) :
    let m := canonSplit n u v
    let hm := canonSplit_props hn h2 hres
    longPath hn off cs u v (by omega) hres =
      pathJoin (cycFin_ne_of_mod off hm.2.2.1.symm) (cycFin_ne_of_mod off hm.2.2.2)
        (longPath hn off cs u m hm.1 hm.2.2.1.symm)
        (longPath hn off cs m v hm.2.1 hm.2.2.2) := by
  intro m hm
  rw [longPath]
  have hne : v ≠ u + 1 := by omega
  simp [hne, m]

private lemma longPath_congr_color {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 3 ≤ n) (off : Fin n) {cs₁ cs₂ : ℕ → Bool}
    (u v : ℕ) (huv : u < v) (hres : u % n ≠ v % n)
    (hEq : ∀ t, u ≤ t → t < v → cs₁ t = cs₂ t) :
    GenInvTNEq (cycleInc n) Prem
      (longPath hn off cs₁ u v huv hres)
      (longPath hn off cs₂ u v huv hres) := by
  by_cases h1 : v = u + 1
  · subst h1
    rw [longPath_one, longPath_one, hEq u le_rfl (by omega)]
    exact .refl _
  · have h2 : u + 2 ≤ v := by omega
    rw [longPath_ge_two hn off cs₁ h2 hres, longPath_ge_two hn off cs₂ h2 hres]
    have hm := canonSplit_props hn h2 hres
    exact pathJoin_congr _ _
      (longPath_congr_color hn off u (canonSplit n u v) hm.1 hm.2.2.1.symm
        (fun t ht1 ht2 => hEq t ht1 (by omega)))
      (longPath_congr_color hn off (canonSplit n u v) v hm.2.1 hm.2.2.2
        (fun t ht1 ht2 => hEq t (by omega) ht2))
termination_by v - u
decreasing_by all_goals omega

private lemma longPath_congr_bounds {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 3 ≤ n) (off : Fin n) (cs : ℕ → Bool)
    {u₁ v₁ u₂ v₂ : ℕ} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h1 : u₁ < v₁) (hr1 : u₁ % n ≠ v₁ % n) (h2 : u₂ < v₂) (hr2 : u₂ % n ≠ v₂ % n) :
    GenInvTNEq (cycleInc n) Prem
      (.cast (by rw [hu, hv]) (longPath hn off cs u₁ v₁ h1 hr1))
      (longPath hn off cs u₂ v₂ h2 hr2) := by
  subst hu; subst hv; exact .cast_rfl _

/-- Shift invariance of monochromatic `longPath` by one full lap `n`. -/
private lemma longPath_shift_n {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 3 ≤ n) (off : Fin n) (b : Bool) (u v : ℕ) (huv : u < v) (hres : u % n ≠ v % n) :
    GenInvTNEq (cycleInc n) Prem
      (.cast (by rw [cycFin_add_n', cycFin_add_n'])
        (longPath hn off (fun _ => b) (u + n) (v + n) (by omega)
          (by simpa [Nat.add_mod_right] using hres)))
      (longPath hn off (fun _ => b) u v huv hres) := by
  by_cases h1 : v = u + 1
  · subst h1
    have hDirect : ∀ (w : ℕ) (hw : w = (u + n) + 1) (hlt : u + n < w) (hr : (u + n) % n ≠ w % n),
        GenInvTNEq (cycleInc n) Prem
          (.cast (by rw [hw, show (u + n) + 1 = (u + 1) + n by omega, cycFin_add_n', cycFin_add_n'])
            (longPath hn off (fun _ => b) (u + n) w hlt hr))
          (longPath hn off (fun _ => b) u (u + 1) (by omega) hres) := by
      intro w hw hlt hr; subst hw
      rw [longPath_one, longPath_one]
      have hF : ∀ (e₁ e₂ : Fin n) (he : e₁ = e₂) {T : Finset (Fin n)}
          (hc₁ : cycleInc n e₁ = T) (hc₂ : cycleInc n e₂ = T),
          GenInvTNEq (cycleInc n) Prem (.cast hc₁ (.factor e₁ b)) (.cast hc₂ (.factor e₂ b)) := by
        intro e₁ e₂ he _ _ _; subst he; exact .refl _
      exact (GenInvTNEq.cast_cast _ _ _).trans (hF _ _ (cycFin_add_n' off u) _ _)
    exact hDirect (u + 1 + n) (by omega) (by omega) _
  · have h2 : u + 2 ≤ v := by omega
    have h2n : (u + n) + 2 ≤ v + n := by omega
    have hresn : (u + n) % n ≠ (v + n) % n := by simpa [Nat.add_mod_right] using hres
    rw [longPath_ge_two hn off (fun _ => b) h2n hresn, longPath_ge_two hn off (fun _ => b) h2 hres]
    have hSplitEq : canonSplit n (u + n) (v + n) = canonSplit n u v + n := by
      unfold canonSplit
      have hm1 : (u + n + 1) % n = (u + 1) % n := by
        rw [show u + n + 1 = (u + 1) + n by omega, Nat.add_mod_right]
      have hm2 : (v + n) % n = v % n := Nat.add_mod_right v n
      rw [hm1, hm2]; split_ifs <;> omega
    set m := canonSplit n u v
    have hm := canonSplit_props hn h2 hres
    have ihL := longPath_shift_n (Prem := Prem) hn off b u m hm.1 hm.2.2.1.symm
    have ihR := longPath_shift_n (Prem := Prem) hn off b m v hm.2.1 hm.2.2.2
    have hStep : ∀ (mn : ℕ) (hmn : mn = m + n)
        (hmn_props : u + n < mn ∧ mn < v + n ∧ mn % n ≠ (u + n) % n ∧ mn % n ≠ (v + n) % n),
        GenInvTNEq (cycleInc n) Prem
          (.cast (by rw [cycFin_add_n', cycFin_add_n'])
            (pathJoin (cycFin_ne_of_mod off hmn_props.2.2.1.symm) (cycFin_ne_of_mod off hmn_props.2.2.2)
              (longPath hn off (fun _ => b) (u + n) mn hmn_props.1 hmn_props.2.2.1.symm)
              (longPath hn off (fun _ => b) mn (v + n) hmn_props.2.1 hmn_props.2.2.2)))
          (pathJoin (cycFin_ne_of_mod off hm.2.2.1.symm) (cycFin_ne_of_mod off hm.2.2.2)
            (longPath hn off (fun _ => b) u m hm.1 hm.2.2.1.symm)
            (longPath hn off (fun _ => b) m v hm.2.1 hm.2.2.2)) := by
      intro mn hmn hmn_props; subst hmn
      unfold pathJoin
      have hMul : GenInvTNEq (cycleInc n) Prem
          (.mul (longPath hn off (fun _ => b) (u + n) (m + n) hmn_props.1 hmn_props.2.2.1.symm)
                (longPath hn off (fun _ => b) (m + n) (v + n) hmn_props.2.1 hmn_props.2.2.2))
          (.cast (by rw [cycFin_add_n', cycFin_add_n', cycFin_add_n'])
            (.mul (longPath hn off (fun _ => b) u m hm.1 hm.2.2.1.symm)
                  (longPath hn off (fun _ => b) m v hm.2.1 hm.2.2.2))) :=
        ((GenInvTNEq.mul_congr (GenInvTNEq.cast_move_right _ ihL) (GenInvTNEq.cast_move_right _ ihR)).trans
          ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _)))).trans
          (.cast_cast _ _ _)
      have hW : ({cycFin off (m + n)} : Finset (Fin n)) = {cycFin off m} := by rw [cycFin_add_n']
      refine ((GenInvTNEq.cast_cast _ _ _).trans
        ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hMul).trans (.sumOut_cast _ _ _))).trans
          (.cast_cast _ _ _))).trans ?_
      exact sumOut_cast_set hW _ _ _
    exact hStep (canonSplit n (u + n) (v + n)) hSplitEq (canonSplit_props hn h2n hresn)
termination_by v - u
decreasing_by all_goals omega

private lemma exists_avoid3_step {n : ℕ} (hn : 4 ≤ n) (k a b : ℕ) :
    ∃ d ∈ ({1, 2, 3} : Finset ℕ), (k + d) % n ≠ k % n ∧ (k + d) % n ≠ a % n ∧ (k + d) % n ≠ b % n := by
  have hModNe : ∀ x y : ℕ, 1 ≤ x → x ≤ 3 → 1 ≤ y → y ≤ 3 → x ≠ y → (k + x) % n ≠ (k + y) % n := by
    intro x y hx1 hx3 hy1 hy3 hne heq
    wlog hlt : x < y generalizing x y
    · exact this y x hy1 hy3 hx1 hx3 hne.symm heq.symm (by omega)
    have hdvd : n ∣ (k + y) - (k + x) := (Nat.modEq_iff_dvd' (by omega)).mp heq
    have := Nat.le_of_dvd (by omega : 0 < (k + y) - (k + x)) hdvd; omega
  have hNeK : ∀ x : ℕ, 1 ≤ x → x ≤ 3 → (k + x) % n ≠ k % n := by
    intro x hx1 hx3 heq
    have hdvd : n ∣ (k + x) - k := (Nat.modEq_iff_dvd' (by omega)).mp heq.symm
    have := Nat.le_of_dvd (by omega : 0 < (k + x) - k) hdvd; omega
  by_cases h1a : (k + 1) % n = a % n
  · by_cases h2b : (k + 2) % n = b % n
    · refine ⟨3, by simp, hNeK 3 (by omega) (by omega), ?_, ?_⟩
      · intro h; exact hModNe 3 1 (by omega) (by omega) (by omega) (by omega) (by omega) (h.trans h1a.symm)
      · intro h; exact hModNe 3 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h.trans h2b.symm)
    · refine ⟨2, by simp, hNeK 2 (by omega) (by omega), ?_, h2b⟩
      intro h; exact hModNe 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (h.trans h1a.symm)
  · by_cases h1b : (k + 1) % n = b % n
    · by_cases h2a : (k + 2) % n = a % n
      · refine ⟨3, by simp, hNeK 3 (by omega) (by omega), ?_, ?_⟩
        · intro h; exact hModNe 3 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h.trans h2a.symm)
        · intro h; exact hModNe 3 1 (by omega) (by omega) (by omega) (by omega) (by omega) (h.trans h1b.symm)
      · refine ⟨2, by simp, hNeK 2 (by omega) (by omega), h2a, ?_⟩
        intro h; exact hModNe 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (h.trans h1b.symm)
    · exact ⟨1, by simp, hNeK 1 (by omega) (by omega), h1a, h1b⟩

/-- **Arbitrary-Position Rebracketing (`longPath_split`, `15a.md` §1):**
For `4 ≤ n`, ANY interior cut `m` (`u < m < v`) whose residue differs from both endpoints `u, v`
gives a provably equal binary join `longPath u v = pathJoin (longPath u m) (longPath m v)`. -/
private lemma longPath_split {n : ℕ} [NeZero n] {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 4 ≤ n) (off : Fin n) (cs : ℕ → Bool)
    (u m v : ℕ) (hum : u < m) (hmv : m < v)
    (huv : u % n ≠ v % n) (hmu : m % n ≠ u % n) (hmv' : m % n ≠ v % n) :
    GenInvTNEq (cycleInc n) Prem
      (longPath (by omega) off cs u v (by omega) huv)
      (pathJoin (cycFin_ne_of_mod off hmu.symm) (cycFin_ne_of_mod off hmv')
        (longPath (by omega) off cs u m hum hmu.symm)
        (longPath (by omega) off cs m v hmv hmv')) := by
  have h2 : u + 2 ≤ v := by omega
  set k := canonSplit n u v
  have hk := canonSplit_props (by omega : 3 ≤ n) h2 huv
  have hkm_le : k ≤ m := by
    dsimp only [k, canonSplit]
    by_cases h1 : (u + 1) % n ≠ v % n
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      push Not at h1
      have hne1 : m ≠ u + 1 := fun hm1 => hmv' (hm1 ▸ h1)
      omega
  by_cases hmk : m = k
  · subst hmk; rw [longPath_ge_two (by omega) off cs h2 huv]; exact .refl _
  · have hkm : k < m := by omega
    by_cases hres_mk : m % n ≠ k % n
    · rw [longPath_ge_two (by omega) off cs h2 huv]
      have ihR := longPath_split (Prem := Prem) hn off cs k m v hkm hmv hk.2.2.2 hres_mk hmv'
      have ihL := longPath_split (Prem := Prem) hn off cs u k m hk.1 hkm hmu.symm hk.2.2.1 hres_mk.symm
      refine (pathJoin_congr _ _ (.refl _) ihR).trans ?_
      refine (pathJoin_assoc
        (cycFin_ne_of_mod off hk.2.2.1.symm) (cycFin_ne_of_mod off hmu.symm)
        (cycFin_ne_of_mod off hres_mk.symm) (cycFin_ne_of_mod off hk.2.2.2)
        (cycFin_ne_of_mod off hmv') _ _ _).trans ?_
      exact pathJoin_congr _ _ ihL.symm (.refl _)
    · push Not at hres_mk
      have hkn_le : k + n ≤ m := by
        have hdvd : n ∣ m - k := (Nat.modEq_iff_dvd' (by omega)).mp hres_mk.symm
        have := Nat.le_of_dvd (by omega : 0 < m - k) hdvd; omega
      rcases exists_avoid3_step hn k u v with ⟨δ, hδ, hjk, hju, hjv⟩
      have hδ3 : 1 ≤ δ ∧ δ ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ; omega
      set j := k + δ
      have hjm : j < m := by omega
      have hjm_res : j % n ≠ m % n := hres_mk.symm ▸ hjk
      have sSplitJ : GenInvTNEq (cycleInc n) Prem
          (longPath (by omega) off cs u v (by omega) huv)
          (pathJoin (cycFin_ne_of_mod off hju.symm) (cycFin_ne_of_mod off hjv)
            (longPath (by omega) off cs u j (by omega) hju.symm)
            (longPath (by omega) off cs j v (by omega) hjv)) := by
        rw [longPath_ge_two (by omega) off cs h2 huv]
        have ihRJ := longPath_split (Prem := Prem) hn off cs k j v (by omega) (by omega) hk.2.2.2 hjk hjv
        have ihLJ := longPath_split (Prem := Prem) hn off cs u k j hk.1 (by omega) hju.symm hk.2.2.1 hjk.symm
        refine (pathJoin_congr _ _ (.refl _) ihRJ).trans ?_
        refine (pathJoin_assoc
          (cycFin_ne_of_mod off hk.2.2.1.symm) (cycFin_ne_of_mod off hju.symm)
          (cycFin_ne_of_mod off hjk.symm) (cycFin_ne_of_mod off hk.2.2.2)
          (cycFin_ne_of_mod off hjv) _ _ _).trans ?_
        exact pathJoin_congr _ _ ihLJ.symm (.refl _)
      have ihR := longPath_split (Prem := Prem) hn off cs j m v hjm hmv hjv hjm_res.symm hmv'
      have ihL := longPath_split (Prem := Prem) hn off cs u j m (by omega) hjm hmu.symm hju hjm_res
      refine sSplitJ.trans ?_
      refine (pathJoin_congr _ _ (.refl _) ihR).trans ?_
      refine (pathJoin_assoc
        (cycFin_ne_of_mod off hju.symm) (cycFin_ne_of_mod off hmu.symm)
        (cycFin_ne_of_mod off hjm_res) (cycFin_ne_of_mod off hjv)
        (cycFin_ne_of_mod off hmv') _ _ _).trans ?_
      exact pathJoin_congr _ _ ihL.symm (.refl _)
termination_by v - u
decreasing_by all_goals omega

/-- Short monochromatic `longPath` (`1 ≤ len < n`) equals `subExpr` of the corresponding `OpenArc`. -/
private lemma longPath_short_eq_subExpr {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 3 ≤ n) (off : Fin n) (b : Bool) :
    ∀ (len a : ℕ) (h1 : 1 ≤ len) (h2 : len < n),
      let arc : OpenArc n := ⟨cycFin off a, len, h1, h2⟩
      have hSub : arc.arcBoundary ⊆ arc.arcFactors.biUnion (cycleInc n) := by
        rw [← boundaryLegs_openArc (by omega : 2 ≤ n) arc]; exact boundaryLegs_subset_biUnion _ _
      have hBd : arc.arcBoundary = {cycFin off a, cycFin off (a + len)} := by
        simp [arc, OpenArc.arcBoundary, OpenArc.arcEnd, cycFin_add']
      have hRes : a % n ≠ (a + len) % n := by
        intro heq
        have := Nat.le_of_dvd (by omega : 0 < (a + len) - a) ((Nat.modEq_iff_dvd' (by omega)).mp heq); omega
      GenInvTNEq (cycleInc n) Prem
        (longPath hn off (fun _ => b) a (a + len) (by omega) hRes)
        (.cast hBd (subExpr (cycleInc n) arc.arcFactors arc.arcBoundary hSub b))
  | 0, _, h1, _ => absurd h1 (by omega)
  | 1, a, h1, h2 => by
    intro arc hSub hBd hRes
    rw [longPath_one]
    have hFac : arc.arcFactors = {cycFin off a} := by ext e; simp [arc, OpenArc.arcFactors]
    have hW : arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary = ∅ := by
      rw [hFac, hBd, Finset.singleton_biUnion, cycInc_cycFin']; simp
    have hFP : GenInvTNEq (cycleInc n) Prem
        (finsetProdExpr (cycleInc n) arc.arcFactors b)
        (.cast (by rw [hFac, Finset.singleton_biUnion]) (.factor (cycFin off a) b)) := by
      have hP := GenInvTNEq.finsetProdExpr_eq_listProd (inc := cycleInc n) (Prem := Prem)
        arc.arcFactors b [cycFin off a] (by simp) (by ext e; simp [hFac])
      dsimp only [listProdExpr] at hP
      refine hP.trans ?_
      refine (GenInvTNEq.cast_congr _ (.cast_congr _
        (((GenInvTNEq.mul_cast_right _ _ _).trans (.cast_congr _ (.mul_one _))).trans (.cast_cast _ _ _)))).trans ?_
      exact ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
    unfold subExpr
    have hR : GenInvTNEq (cycleInc n) Prem
        (.cast hBd (.cast (Finset.sdiff_sdiff_eq_self hSub)
          (.sumOut (arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary)
            (finsetProdExpr (cycleInc n) arc.arcFactors b))))
        (.cast (cycInc_cycFin' off a) (.factor (cycFin off a) b)) := by
      refine ((GenInvTNEq.cast_cast _ _ _).trans
        (sumOut_cast_set hW ((Finset.sdiff_sdiff_eq_self hSub).trans hBd)
          (by rw [← hW]; exact (Finset.sdiff_sdiff_eq_self hSub).trans hBd) _)).trans ?_
      exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_empty _).trans (.cast_congr _ hFP))).trans
        ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))
    exact hR.symm
  | k + 2, a, h1, h2 => by
    intro arc hSub hBd hRes
    have hge2 : a + 2 ≤ a + (k + 2) := by omega
    rw [longPath_ge_two hn off (fun _ => b) hge2 hRes]
    have hSplit1 : canonSplit n a (a + (k + 2)) = a + 1 := by
      unfold canonSplit; rw [ite_eq_left]
      intro heq
      have := Nat.le_of_dvd (by omega : 0 < (a + (k + 2)) - (a + 1))
        ((Nat.modEq_iff_dvd' (by omega)).mp heq); omega
    have ih := longPath_short_eq_subExpr (Prem := Prem) hn off b (k + 1) (a + 1) (by omega) (by omega)
    let arcTail : OpenArc n := ⟨cycFin off (a + 1), k + 1, by omega, by omega⟩
    have hSubT : arcTail.arcBoundary ⊆ arcTail.arcFactors.biUnion (cycleInc n) := by
      rw [← boundaryLegs_openArc (by omega : 2 ≤ n) arcTail]; exact boundaryLegs_subset_biUnion _ _
    have hBdT : arcTail.arcBoundary = {cycFin off (a + 1), cycFin off (a + 1 + (k + 1))} := by
      simp [arcTail, OpenArc.arcBoundary, OpenArc.arcEnd, cycFin_add']
    have hFacEq : arc.arcFactors = insert (cycFin off a) arcTail.arcFactors := by
      ext e
      simp only [arc, arcTail, OpenArc.arcFactors, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨t, ht, rfl⟩
        cases t with
        | zero => left; simp [cycFin]
        | succ t' =>
          right; refine ⟨t', by omega, ?_⟩
          rw [cycFin_succ', add_assoc, ← finNat_one, ← finNat_add, show 1 + t' = t' + 1 by omega]
      · rintro (rfl | ⟨t', ht', rfl⟩)
        · exact ⟨0, by omega, by simp [cycFin]⟩
        · refine ⟨t' + 1, by omega, ?_⟩
          rw [cycFin_succ', add_assoc, ← finNat_one, ← finNat_add, show 1 + t' = t' + 1 by omega]
    have hNotMem : cycFin off a ∉ arcTail.arcFactors := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨t, ht, heq⟩
      have htlt : t < k + 1 := Finset.mem_range.mp ht
      have hmod := (cycFin_eq_iff off (a + 1 + t) a).mp (by rwa [cycFin_add'])
      have := Nat.le_of_dvd (by omega : 0 < (a + 1 + t) - a) ((Nat.modEq_iff_dvd' (by omega)).mp hmod.symm); omega
    have hDisj : Disjoint (cycleInc n (cycFin off a)) (arcTail.arcFactors.biUnion (cycleInc n) \ arcTail.arcBoundary) := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      have hl01 : l = cycFin off a ∨ l = cycFin off (a + 1) := by simpa [cycInc_cycFin'] using hl1
      obtain ⟨hlU, hlNotB⟩ := Finset.mem_sdiff.mp hl2
      rcases hl01 with rfl | rfl
      · rcases Finset.mem_biUnion.mp hlU with ⟨e, heT, hle⟩
        rcases Finset.mem_image.mp heT with ⟨t, ht, rfl⟩
        have htlt : t < k + 1 := Finset.mem_range.mp ht
        have heq : cycFin off a = cycFin off (a + 1 + t) ∨ cycFin off a = cycFin off (a + 1 + t + 1) := by
          have : cycFin off (a + 1) + finNat n t = cycFin off (a + 1 + t) := (cycFin_add' off (a + 1) t).symm
          rw [this, cycInc_cycFin'] at hle; simpa using hle
        rcases heq with h | h
        · have hmod := (cycFin_eq_iff off a (a + 1 + t)).mp h
          have := Nat.le_of_dvd (by omega : 0 < (a + 1 + t) - a) ((Nat.modEq_iff_dvd' (by omega)).mp hmod); omega
        · have hmod := (cycFin_eq_iff off a (a + 1 + t + 1)).mp h
          have := Nat.le_of_dvd (by omega : 0 < (a + 1 + t + 1) - a) ((Nat.modEq_iff_dvd' (by omega)).mp hmod); omega
      · exact hlNotB (by rw [hBdT]; simp)
    have hW_eq : (arcTail.arcFactors.biUnion (cycleInc n) \ arcTail.arcBoundary) ∪ {cycFin off (a + 1)} =
        arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary := by
      ext l
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_biUnion,
        hFacEq, Finset.mem_insert, hBd, hBdT]
      have hNotA : cycFin off (a + 1) ≠ cycFin off a := by
        intro h; have hmod := (cycFin_eq_iff off (a + 1) a).mp h
        have := Nat.le_of_dvd (by omega : 0 < (a + 1) - a) ((Nat.modEq_iff_dvd' (by omega)).mp hmod.symm); omega
      have hNotE : cycFin off (a + 1) ≠ cycFin off (a + (k + 2)) := by
        intro h; have hmod := (cycFin_eq_iff off (a + 1) (a + (k + 2))).mp h
        have := Nat.le_of_dvd (by omega : 0 < (a + (k + 2)) - (a + 1)) ((Nat.modEq_iff_dvd' (by omega)).mp hmod); omega
      have hEndEq : a + 1 + (k + 1) = a + (k + 2) := by omega
      rw [hEndEq]
      constructor
      · rintro (⟨⟨e, heT, hle⟩, hnot⟩ | rfl)
        · refine ⟨⟨e, Or.inr heT, hle⟩, ?_⟩
          simp only [not_or] at hnot ⊢
          refine ⟨?_, hnot.2⟩
          intro hla; subst hla
          exact Finset.disjoint_left.mp hDisj (by rw [cycInc_cycFin']; simp)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heT, hle⟩, by simp [hBdT, hEndEq, hnot]⟩)
        · refine ⟨⟨cycFin off a, Or.inl rfl, by rw [cycInc_cycFin']; simp⟩, ?_⟩
          simp [hNotA, hNotE]
      · rintro ⟨⟨e, rfl | heT, hle⟩, hnot⟩
        · simp only [not_or] at hnot
          have hl01 : l = cycFin off a ∨ l = cycFin off (a + 1) := by simpa [cycInc_cycFin'] using hle
          rcases hl01 with rfl | rfl
          · exact absurd rfl hnot.1
          · exact Or.inr rfl
        · by_cases hl1 : l = cycFin off (a + 1)
          · exact Or.inr hl1
          · left; simp only [not_or] at hnot ⊢
            exact ⟨⟨e, heT, hle⟩, hl1, hnot.2⟩
    have hFP_eq : GenInvTNEq (cycleInc n) Prem
        (.mul (.factor (cycFin off a) b) (finsetProdExpr (cycleInc n) arcTail.arcFactors b))
        (.cast (by rw [hFacEq, Finset.biUnion_insert]) (finsetProdExpr (cycleInc n) arc.arcFactors b)) := by
      have hL1 := GenInvTNEq.finsetProdExpr_eq_listProd (inc := cycleInc n) (Prem := Prem)
        arc.arcFactors b (cycFin off a :: arcTail.arcFactors.toList)
        (List.nodup_cons.mpr ⟨by simpa using hNotMem, Finset.nodup_toList _⟩)
        (by ext e; simp [hFacEq])
      dsimp only [listProdExpr] at hL1
      have hRev : GenInvTNEq (cycleInc n) Prem
          (.cast (by rw [hFacEq, Finset.biUnion_insert]) (finsetProdExpr (cycleInc n) arc.arcFactors b))
          (.mul (.factor (cycFin off a) b) (finsetProdExpr (cycleInc n) arcTail.arcFactors b)) := by
        refine ((GenInvTNEq.cast_congr (by rw [hFacEq, Finset.biUnion_insert]) hL1).trans
          ((GenInvTNEq.cast_cast _ _ _).trans (.cast_cast _ _ _))).trans ?_
        refine ((GenInvTNEq.cast_congr _ (.mul_congr (.refl _)
          (GenInvTNEq.cast_move_right (by rw [Finset.toList_toFinset])
            (.refl (finsetProdExpr (cycleInc n) arcTail.arcFactors b))))).trans
          ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans (.cast_cast _ _ _))).trans ?_
        exact .cast_rfl _
      exact hRev.symm
    have hLHS : ∀ (m : ℕ) (hm : m = a + 1)
        (hmp : a < m ∧ m < a + (k + 2) ∧ m % n ≠ a % n ∧ m % n ≠ (a + (k + 2)) % n),
        GenInvTNEq (cycleInc n) Prem
          (pathJoin (cycFin_ne_of_mod off hmp.2.2.1.symm) (cycFin_ne_of_mod off hmp.2.2.2)
            (longPath hn off (fun _ => b) a m hmp.1 hmp.2.2.1.symm)
            (longPath hn off (fun _ => b) m (a + (k + 2)) hmp.2.1 hmp.2.2.2))
          (.cast hBd (subExpr (cycleInc n) arc.arcFactors arc.arcBoundary hSub b)) := by
      intro m hm hmp; subst hm
      rw [longPath_one]
      have hTailEq : GenInvTNEq (cycleInc n) Prem
          (longPath hn off (fun _ => b) (a + 1) (a + (k + 2)) hmp.2.1 hmp.2.2.2)
          (.cast (by rw [show a + 1 + (k + 1) = a + (k + 2) by omega] at hBdT; exact hBdT)
            (subExpr (cycleInc n) arcTail.arcFactors arcTail.arcBoundary hSubT b)) := by
        have hB := longPath_congr_bounds (Prem := Prem) hn off (fun _ => b) rfl
          (show a + (k + 2) = a + 1 + (k + 1) by omega) hmp.2.1 hmp.2.2.2 (by omega)
          (by simpa [show a + 1 + (k + 1) = a + (k + 2) by omega] using hmp.2.2.2)
        exact ((GenInvTNEq.cast_move_right _ hB).trans (.cast_congr _ ih)).trans (.cast_cast _ _ _)
      unfold pathJoin subExpr at hTailEq ⊢
      have hTail' : GenInvTNEq (cycleInc n) Prem
          (longPath hn off (fun _ => b) (a + 1) (a + (k + 2)) hmp.2.1 hmp.2.2.2)
          (.cast ((Finset.sdiff_sdiff_eq_self hSubT).trans
            (hBdT.trans (by rw [show a + 1 + (k + 1) = a + (k + 2) by omega])))
            (.sumOut (arcTail.arcFactors.biUnion (cycleInc n) \ arcTail.arcBoundary)
              (finsetProdExpr (cycleInc n) arcTail.arcFactors b))) :=
        hTailEq.trans (.cast_cast _ _ _)
      have s1' : GenInvTNEq (cycleInc n) Prem
          (.cast (pair_union_sdiff (cycFin_ne_of_mod off hmp.2.2.1.symm) (cycFin_ne_of_mod off hmp.2.2.2).symm)
            (.sumOut {cycFin off (a + 1)}
              (.mul (.cast (cycInc_cycFin' off a) (.factor (cycFin off a) b))
                (longPath hn off (fun _ => b) (a + 1) (a + (k + 2)) hmp.2.1 hmp.2.2.2))))
          (.cast (by
            rw [Finset.sdiff_sdiff_eq_self hSubT, hBdT, show a + 1 + (k + 1) = a + (k + 2) by omega,
              cycInc_cycFin' off a]
            exact pair_union_sdiff (cycFin_ne_of_mod off hmp.2.2.1.symm) (cycFin_ne_of_mod off hmp.2.2.2).symm)
            (.sumOut {cycFin off (a + 1)}
              (.mul (.factor (cycFin off a) b)
                (.sumOut (arcTail.arcFactors.biUnion (cycleInc n) \ arcTail.arcBoundary)
                  (finsetProdExpr (cycleInc n) arcTail.arcFactors b))))) :=
        ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) hTail'))).trans
          (.cast_congr _ (.sumOut_congr _ ((GenInvTNEq.mul_cast_left _ _ _).trans
            (.cast_congr _ (.mul_cast_right _ _ _)))))).trans
          ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.cast_cast _ _ _)).trans
            (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))
      have hPull := (GenInvTNEq.sumOut_mul_pull_left (Prem := Prem)
        (arcTail.arcFactors.biUnion (cycleInc n) \ arcTail.arcBoundary) hDisj
        (.factor (cycFin off a) b) (finsetProdExpr (cycleInc n) arcTail.arcFactors b)).symm
      refine s1'.trans ?_
      refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr {cycFin off (a + 1)}
        (GenInvTNEq.cast_move_right _ hPull)).trans
        ((GenInvTNEq.sumOut_cast _ _ _).trans (.cast_congr _ (.sumOut_sumOut _ _ _))))).trans
        ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans ?_
      refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hFP_eq).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
      exact (sumOut_cast_set hW_eq _ ((Finset.sdiff_sdiff_eq_self hSub).trans hBd)
        (finsetProdExpr (cycleInc n) arc.arcFactors b)).trans (GenInvTNEq.cast_cast _ _ _).symm
    exact hLHS (canonSplit n a (a + (k + 2))) hSplit1 (canonSplit_props hn hge2 hRes)

/-- Exact-interval premise swap on a monochromatic short `longPath` (`1 ≤ b - a < n`). -/
private lemma longPath_premiseSwap_exact {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (arcs : Finset (OpenArc n)) (off : Fin n)
    {a b : ℕ} (hab : a < b) (hlen : b - a < n)
    (hArc : (⟨cycFin off a, b - a, by omega, hlen⟩ : OpenArc n) ∈ arcs)
    {cs₁ cs₂ : ℕ → Bool} {c : Bool}
    (h1 : ∀ t, a ≤ t → t < b → cs₁ t = c)
    (h2 : ∀ t, a ≤ t → t < b → cs₂ t = !c)
    (hres : a % n ≠ b % n) :
    GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (longPath hn off cs₁ a b hab hres)
      (longPath hn off cs₂ a b hab hres) := by
  let arc : OpenArc n := ⟨cycFin off a, b - a, by omega, hlen⟩
  have hPrem : (arc.arcFactors, arc.arcBoundary) ∈ openArcPremSet arcs :=
    Finset.mem_image.mpr ⟨arc, hArc, rfl⟩
  have hSub : arc.arcBoundary ⊆ arc.arcFactors.biUnion (cycleInc n) := by
    rw [← boundaryLegs_openArc (by omega : 2 ≤ n) arc]; exact boundaryLegs_subset_biUnion _ _
  have hSw : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (subExpr (cycleInc n) arc.arcFactors arc.arcBoundary hSub c)
      (subExpr (cycleInc n) arc.arcFactors arc.arcBoundary hSub (!c)) := by
    cases c
    · exact .premiseSwap hPrem hSub
    · exact (GenInvTNEq.premiseSwap hPrem hSub).symm
  have hEqB : a + (b - a) = b := by omega
  have hRes' : a % n ≠ (a + (b - a)) % n := by rwa [hEqB]
  have hL : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (longPath hn off cs₁ a b hab hres)
      (.cast (by rw [hEqB]) (longPath hn off (fun _ => c) a (a + (b - a)) (by omega) hRes')) :=
    (longPath_congr_color hn off a b hab hres h1).trans
      (longPath_congr_bounds hn off (fun _ => c) rfl hEqB _ _ _ _).symm
  have hR : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (longPath hn off cs₂ a b hab hres)
      (.cast (by rw [hEqB]) (longPath hn off (fun _ => !c) a (a + (b - a)) (by omega) hRes')) :=
    (longPath_congr_color hn off a b hab hres h2).trans
      (longPath_congr_bounds hn off (fun _ => !c) rfl hEqB _ _ _ _).symm
  have hS1 := longPath_short_eq_subExpr (Prem := openArcPremSet arcs) hn off c (b - a) a (by omega) hlen
  have hS2 := longPath_short_eq_subExpr (Prem := openArcPremSet arcs) hn off (!c) (b - a) a (by omega) hlen
  exact hL.trans ((GenInvTNEq.cast_congr _ (hS1.trans ((GenInvTNEq.cast_congr _ hSw).trans hS2.symm))).trans hR.symm)

private lemma longPath_premiseSwap_left {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) (arcs : Finset (OpenArc n)) (off : Fin n)
    {u b v : ℕ} (hub : u < b) (hbv : b ≤ v) (hlen : b - u < n)
    (hres : u % n ≠ v % n)
    (hArc : (⟨cycFin off u, b - u, by omega, hlen⟩ : OpenArc n) ∈ arcs)
    {cs₁ cs₂ : ℕ → Bool} {c : Bool}
    (hIn1 : ∀ t, u ≤ t → t < b → cs₁ t = c)
    (hIn2 : ∀ t, u ≤ t → t < b → cs₂ t = !c)
    (hOut : ∀ t, b ≤ t → t < v → cs₁ t = cs₂ t) :
    GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (longPath (by omega) off cs₁ u v (by omega) hres)
      (longPath (by omega) off cs₂ u v (by omega) hres) := by
  have hub_res : u % n ≠ b % n := by
    intro heq
    have := Nat.le_of_dvd (by omega : 0 < b - u) ((Nat.modEq_iff_dvd' (by omega)).mp heq); omega
  by_cases hEq : b = v
  · subst hEq; exact longPath_premiseSwap_exact (by omega) arcs off hub hlen hArc hIn1 hIn2 hres
  · have hbv_lt : b < v := by omega
    by_cases hbv_res : b % n ≠ v % n
    · have s1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u b v hub hbv_lt hres hub_res.symm hbv_res
      have s2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u b v hub hbv_lt hres hub_res.symm hbv_res
      have hSw := longPath_premiseSwap_exact (by omega) arcs off hub hlen hArc hIn1 hIn2 hub_res
      have hTail := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off b v hbv_lt hbv_res hOut
      exact s1.trans ((pathJoin_congr _ _ hSw hTail).trans s2.symm)
    · push Not at hbv_res
      have hbn : b + n ≤ v := by
        have := Nat.le_of_dvd (by omega : 0 < v - b) ((Nat.modEq_iff_dvd' (by omega)).mp hbv_res); omega
      rcases exists_avoid3_step hn b u v with ⟨δ, hδ, hdb, hdu, hdv⟩
      have hδ3 : 1 ≤ δ ∧ δ ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ; omega
      set m := b + δ
      have s1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u m v (by omega) (by omega) hres hdu hdv
      have s2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u m v (by omega) (by omega) hres hdu hdv
      have s1L := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u b m hub (by omega) hdu.symm hub_res.symm hdb.symm
      have s2L := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u b m hub (by omega) hdu.symm hub_res.symm hdb.symm
      have hSw := longPath_premiseSwap_exact (by omega) arcs off hub hlen hArc hIn1 hIn2 hub_res
      have hMid := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off b m (by omega) hdb.symm
        (fun t ht1 ht2 => hOut t ht1 (by omega))
      have hTail := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off m v (by omega) hdv
        (fun t ht1 ht2 => hOut t (by omega) ht2)
      exact s1.trans ((pathJoin_congr _ _ (s1L.trans ((pathJoin_congr _ _ hSw hMid).trans s2L.symm)) hTail).trans s2.symm)

private lemma longPath_premiseSwap_right {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) (arcs : Finset (OpenArc n)) (off : Fin n)
    {u a v : ℕ} (hua : u ≤ a) (hav : a < v) (hlen : v - a < n)
    (hres : u % n ≠ v % n)
    (hArc : (⟨cycFin off a, v - a, by omega, hlen⟩ : OpenArc n) ∈ arcs)
    {cs₁ cs₂ : ℕ → Bool} {c : Bool}
    (hIn1 : ∀ t, a ≤ t → t < v → cs₁ t = c)
    (hIn2 : ∀ t, a ≤ t → t < v → cs₂ t = !c)
    (hOut : ∀ t, u ≤ t → t < a → cs₁ t = cs₂ t) :
    GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (longPath (by omega) off cs₁ u v (by omega) hres)
      (longPath (by omega) off cs₂ u v (by omega) hres) := by
  have hav_res : a % n ≠ v % n := by
    intro heq
    have := Nat.le_of_dvd (by omega : 0 < v - a) ((Nat.modEq_iff_dvd' (by omega)).mp heq); omega
  by_cases hEq : u = a
  · subst hEq; exact longPath_premiseSwap_exact (by omega) arcs off hav hlen hArc hIn1 hIn2 hres
  · have hua_lt : u < a := by omega
    by_cases hua_res : a % n ≠ u % n
    · have s1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u a v hua_lt hav hres hua_res hav_res
      have s2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u a v hua_lt hav hres hua_res hav_res
      have hHead := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off u a hua_lt hua_res.symm hOut
      have hSw := longPath_premiseSwap_exact (by omega) arcs off hav hlen hArc hIn1 hIn2 hav_res
      exact s1.trans ((pathJoin_congr _ _ hHead hSw).trans s2.symm)
    · push Not at hua_res
      have hun : u + n ≤ a := by
        have := Nat.le_of_dvd (by omega : 0 < a - u) ((Nat.modEq_iff_dvd' (by omega)).mp hua_res.symm); omega
      rcases exists_avoid3_step hn u a v with ⟨δ, hδ, hdu, hda, hdv⟩
      have hδ3 : 1 ≤ δ ∧ δ ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ; omega
      set m := u + δ
      have s1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u m v (by omega) (by omega) hres hdu hdv
      have s2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u m v (by omega) (by omega) hres hdu hdv
      have s1R := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ m a v (by omega) hav hdv hda.symm hav_res
      have s2R := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ m a v (by omega) hav hdv hda.symm hav_res
      have hHead := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off u m (by omega) hdu.symm
        (fun t ht1 ht2 => hOut t ht1 (by omega))
      have hMid := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off m a (by omega) hda
        (fun t ht1 ht2 => hOut t (by omega) ht2)
      have hSw := longPath_premiseSwap_exact (by omega) arcs off hav hlen hArc hIn1 hIn2 hav_res
      exact s1.trans ((pathJoin_congr _ _ hHead (s1R.trans ((pathJoin_congr _ _ hMid hSw).trans s2R.symm))).trans s2.symm)

/-- **General Interior Monochromatic Premise Swap (`longPath_premiseSwap`, `15a.md` §1):**
Flips ANY monochromatic short premise arc `[a, b)` inside a long path `[u, v]` of length `v - u ≥ 3 * n`. -/
private lemma longPath_premiseSwap {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) (arcs : Finset (OpenArc n)) (off : Fin n)
    {u a b v : ℕ} (hua : u ≤ a) (hab : a < b) (hbv : b ≤ v)
    (hlen : b - a < n) (hlong : 3 * n ≤ v - u) (hres : u % n ≠ v % n)
    (hArc : (⟨cycFin off a, b - a, by omega, hlen⟩ : OpenArc n) ∈ arcs)
    {cs₁ cs₂ : ℕ → Bool} {c : Bool}
    (hIn1 : ∀ t, a ≤ t → t < b → cs₁ t = c)
    (hIn2 : ∀ t, a ≤ t → t < b → cs₂ t = !c)
    (hOut : ∀ t, u ≤ t → t < v → (t < a ∨ b ≤ t) → cs₁ t = cs₂ t) :
    GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (longPath (by omega) off cs₁ u v (by omega) hres)
      (longPath (by omega) off cs₂ u v (by omega) hres) := by
  by_cases hL : u = a
  · subst hL
    exact longPath_premiseSwap_left hn arcs off hab hbv hlen hres hArc hIn1 hIn2
      (fun t ht1 ht2 => hOut t (by omega) ht2 (Or.inr ht1))
  · by_cases hR : b = v
    · subst hR
      exact longPath_premiseSwap_right hn arcs off hua hab hlen hres hArc hIn1 hIn2
        (fun t ht1 ht2 => hOut t ht1 (by omega) (Or.inl ht2))
    · have hua_lt : u < a := by omega
      have hbv_lt : b < v := by omega
      by_cases ha_good : a % n ≠ u % n ∧ a % n ≠ v % n
      · have s1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u a v hua_lt (by omega) hres ha_good.1 ha_good.2
        have s2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u a v hua_lt (by omega) hres ha_good.1 ha_good.2
        have hHead := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off u a hua_lt ha_good.1.symm
          (fun t ht1 ht2 => hOut t ht1 (by omega) (Or.inl ht2))
        have hTail := longPath_premiseSwap_left hn arcs off hab hbv hlen ha_good.2 hArc hIn1 hIn2
          (fun t ht1 ht2 => hOut t (by omega) ht2 (Or.inr ht1))
        exact s1.trans ((pathJoin_congr _ _ hHead hTail).trans s2.symm)
      · by_cases hb_good : b % n ≠ u % n ∧ b % n ≠ v % n
        · have s1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u b v (by omega) hbv_lt hres hb_good.1 hb_good.2
          have s2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u b v (by omega) hbv_lt hres hb_good.1 hb_good.2
          have hHead := longPath_premiseSwap_right hn arcs off hua hab hlen hb_good.1.symm hArc hIn1 hIn2
            (fun t ht1 ht2 => hOut t ht1 (by omega) (Or.inl ht2))
          have hTail := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off b v hbv_lt hb_good.2
            (fun t ht1 ht2 => hOut t (by omega) ht2 (Or.inr ht1))
          exact s1.trans ((pathJoin_congr _ _ hHead hTail).trans s2.symm)
        · have hab_res : a % n ≠ b % n := by
            intro heq
            have := Nat.le_of_dvd (by omega : 0 < b - a) ((Nat.modEq_iff_dvd' (by omega)).mp heq); omega
          have hSplitLong : n ≤ v - b ∨ n ≤ a - u := by omega
          rcases hSplitLong with hRightLong | hLeftLong
          · rcases exists_avoid3_step hn b u v with ⟨δ, hδ, hdb, hdu, hdv⟩
            have hδ3 : 1 ≤ δ ∧ δ ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ; omega
            set m := b + δ
            have s1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u m v (by omega) (by omega) hres hdu hdv
            have s2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u m v (by omega) (by omega) hres hdu hdv
            have hTail := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off m v (by omega) hdv
              (fun t ht1 ht2 => hOut t (by omega) ht2 (Or.inr (by omega)))
            have hHead : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
                (longPath (by omega) off cs₁ u m (by omega) hdu.symm)
                (longPath (by omega) off cs₂ u m (by omega) hdu.symm) := by
              by_cases hbu : b % n ≠ u % n
              · have t1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u b m (by omega) (by omega) hdu.symm hbu hdb.symm
                have t2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u b m (by omega) (by omega) hdu.symm hbu hdb.symm
                have hSw := longPath_premiseSwap_right hn arcs off hua hab hlen hbu.symm hArc hIn1 hIn2
                  (fun t ht1 ht2 => hOut t ht1 (by omega) (Or.inl ht2))
                have hMid := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off b m (by omega) hdb.symm
                  (fun t ht1 ht2 => hOut t (by omega) (by omega) (Or.inr ht1))
                exact t1.trans ((pathJoin_congr _ _ hSw hMid).trans t2.symm)
              · push Not at hbu
                have hau : a % n ≠ u % n := fun h => hab_res (h.trans hbu.symm)
                have ham : a % n ≠ m % n := by
                  have hav : a % n = v % n := by by_contra hne; exact ha_good ⟨hau, hne⟩
                  rw [hav]; exact hdv.symm
                have t1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u a m hua_lt (by omega) hdu.symm hau ham
                have t2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u a m hua_lt (by omega) hdu.symm hau ham
                have hMid := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off u a hua_lt hau.symm
                  (fun t ht1 ht2 => hOut t ht1 (by omega) (Or.inl ht2))
                have hSw := longPath_premiseSwap_left hn arcs off hab (by omega) hlen ham hArc hIn1 hIn2
                  (fun t ht1 ht2 => hOut t (by omega) (by omega) (Or.inr ht1))
                exact t1.trans ((pathJoin_congr _ _ hMid hSw).trans t2.symm)
            exact s1.trans ((pathJoin_congr _ _ hHead hTail).trans s2.symm)
          · rcases exists_avoid3_step hn u a v with ⟨δ, hδ, hdu, hda, hdv⟩
            have hδ3 : 1 ≤ δ ∧ δ ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ; omega
            set m := u + δ
            have s1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ u m v (by omega) (by omega) hres hdu hdv
            have s2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ u m v (by omega) (by omega) hres hdu hdv
            have hHead := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off u m (by omega) hdu.symm
              (fun t ht1 ht2 => hOut t ht1 (by omega) (Or.inl (by omega)))
            have hTail : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
                (longPath (by omega) off cs₁ m v (by omega) hdv)
                (longPath (by omega) off cs₂ m v (by omega) hdv) := by
              by_cases hav : a % n ≠ v % n
              · have t1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ m a v (by omega) (by omega) hdv hda.symm hav
                have t2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ m a v (by omega) (by omega) hdv hda.symm hav
                have hMid := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off m a (by omega) hda
                  (fun t ht1 ht2 => hOut t (by omega) (by omega) (Or.inl ht2))
                have hSw := longPath_premiseSwap_left hn arcs off hab hbv hlen hav hArc hIn1 hIn2
                  (fun t ht1 ht2 => hOut t (by omega) ht2 (Or.inr ht1))
                exact t1.trans ((pathJoin_congr _ _ hMid hSw).trans t2.symm)
              · push Not at hav
                have hbv' : b % n ≠ v % n := fun h => hab_res (hav.trans h.symm)
                have hbm : b % n ≠ m % n := by
                  have hbu : b % n = u % n := by by_contra hne; exact hb_good ⟨hne, hbv'⟩
                  rw [hbu]; exact hdu.symm
                have t1 := longPath_split (Prem := openArcPremSet arcs) hn off cs₁ m b v (by omega) hbv_lt hdv hbm hbv'
                have t2 := longPath_split (Prem := openArcPremSet arcs) hn off cs₂ m b v (by omega) hbv_lt hdv hbm hbv'
                have hSw := longPath_premiseSwap_right hn arcs off (by omega) hab hlen hbm.symm hArc hIn1 hIn2
                  (fun t ht1 ht2 => hOut t (by omega) (by omega) (Or.inl ht2))
                have hMid := longPath_congr_color (Prem := openArcPremSet arcs) (by omega) off b v hbv_lt hbv'
                  (fun t ht1 ht2 => hOut t (by omega) ht2 (Or.inr ht1))
                exact t1.trans ((pathJoin_congr _ _ hSw hMid).trans t2.symm)
            exact s1.trans ((pathJoin_congr _ _ hHead hTail).trans s2.symm)

/-! ### 1c. Single-Inverse Cyclic State `H_d(q, p)` (`longInvState`) & Cut Connectivity (`15a.md` §2) -/

/-- Legal single-inverse cut `(q, p)` on `[0, n + d]` (`d % n ≠ 0`). -/
def IsLegalLongCut (n d q p : ℕ) : Prop :=
  0 < q ∧ q < p ∧ p < n + d ∧ q % n ≠ 0 ∧ p % n ≠ d % n ∧ q % n ≠ p % n

/-- Cast-free single-inverse sandwich `longInvCore : TNExpr (cycleInc n) {cycFin off p, cycFin off q}`. -/
def longInvCore {n : ℕ} [NeZero n] (hn : 3 ≤ n) (off : Fin n) (d : ℕ) (hd_mod : d % n ≠ 0)
    (cs bcs : ℕ → Bool) (q p : ℕ) (hCut : IsLegalLongCut n d q p) :
    TNExpr (cycleInc n) {cycFin off p, cycFin off q} :=
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd_mod (by simp [h]))
  have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
  have hpd : p % n ≠ (n + d) % n := by rw [Nat.add_mod_left]; exact hCut.2.2.2.2.1
  have h0q : 0 % n ≠ q % n := by simpa [Nat.zero_mod] using hCut.2.2.2.1.symm
  genInvPair
    (cycFin_ne_of_mod off h0d)
    (cycFin_ne_of_mod off hCut.2.2.2.2.1)
    (cycFin_ne_of_mod off h0q)
    (cycFin_ne_of_mod off hCut.2.2.2.2.2.symm)
    (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
      (longPath hn off cs p (n + d) hCut.2.2.1 hpd))
    (longPath hn off bcs 0 d hd_pos h0d)
    (longPath hn off cs 0 q hCut.1 h0q)

/-- Single-inverse closed cyclic expression `H_d(q, p)` (`15a.md` §2). -/
def longInvState {n : ℕ} [NeZero n] (hn : 3 ≤ n) (off : Fin n) (d : ℕ) (hd_mod : d % n ≠ 0)
    (cs bcs : ℕ → Bool) (q p : ℕ) (hCut : IsLegalLongCut n d q p) :
    TNExpr (cycleInc n) ∅ :=
  pairTrace
    (longPath hn off cs q p hCut.2.1 hCut.2.2.2.2.2)
    (.cast (Finset.pair_comm _ _) (longInvCore hn off d hd_mod cs bcs q p hCut))

/-- Move `q₁ → q₂` (`q₁ < q₂`, `q₁ % n ≠ q₂ % n`) in `H_d(q, p)` with `p` fixed. -/
private lemma longInvState_moveQ_right {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 4 ≤ n) (off : Fin n) (d : ℕ) (hd_mod : d % n ≠ 0) (cs bcs : ℕ → Bool)
    {q₁ q₂ p : ℕ} (hq12 : q₁ < q₂) (hres12 : q₁ % n ≠ q₂ % n)
    (h1 : IsLegalLongCut n d q₁ p) (h2 : IsLegalLongCut n d q₂ p) :
    GenInvTNEq (cycleInc n) Prem
      (longInvState (by omega) off d hd_mod cs bcs q₁ p h1)
      (longInvState (by omega) off d hd_mod cs bcs q₂ p h2) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd_mod (by simp [h]))
  have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
  have h0q₁ : 0 % n ≠ q₁ % n := by simpa [Nat.zero_mod] using h1.2.2.2.1.symm
  have h0q₂ : 0 % n ≠ q₂ % n := by simpa [Nat.zero_mod] using h2.2.2.2.1.symm
  unfold longInvState
  -- Apply `pairTrace_shift` with `a = p, b = q₁, c = q₂` in reverse!
  -- Specifically: `e₁ = core₁ : {p, q₁}`, `e₂ = [q₁, q₂] : {q₁, q₂}`, `e₃ = [q₂, p] : {q₂, p}`!
  -- `pairTrace_shift` gives: `Tr((core₁ ∘ [q₁, q₂]) * cast [q₂, p]) = Tr(cast core₁ * ([q₁, q₂] ∘ [q₂, p]))`!
  have hExt := longPath_split (Prem := Prem) hn off cs q₁ q₂ p hq12 h2.2.1
    h1.2.2.2.2.2 hres12.symm h2.2.2.2.2.2
  have hPull := (genInvPair_pull_right (Prem := Prem)
    (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off h1.2.2.2.2.1)
    (cycFin_ne_of_mod off h0q₁) (cycFin_ne_of_mod off h1.2.2.2.2.2.symm)
    (cycFin_ne_of_mod off h0q₂) (cycFin_ne_of_mod off h2.2.2.2.2.2.symm)
    (cycFin_ne_of_mod off hres12)
    (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
      (longPath (by omega) off cs p (n + d) h1.2.2.1 (by rw [Nat.add_mod_left]; exact h1.2.2.2.2.1)))
    (longPath (by omega) off bcs 0 d hd_pos h0d)
    (longPath (by omega) off cs 0 q₁ h1.1 h0q₁)
    (longPath (by omega) off cs q₁ q₂ hq12 hres12)).symm
  have hRecomb := (longPath_split (Prem := Prem) hn off cs 0 q₁ q₂ h1.1 hq12 h0q₂ h0q₁.symm hres12).symm
  have hCoreEq : GenInvTNEq (cycleInc n) Prem
      (pathJoin (cycFin_ne_of_mod off h1.2.2.2.2.2.symm) (cycFin_ne_of_mod off hres12)
        (longInvCore (by omega) off d hd_mod cs bcs q₁ p h1)
        (longPath (by omega) off cs q₁ q₂ hq12 hres12))
      (longInvCore (by omega) off d hd_mod cs bcs q₂ p h2) :=
    hPull.trans (genInvPair_congr _ _ _ _ (.refl _) (.refl _) hRecomb)
  refine (pairTrace_congr hExt (.refl _)).trans ?_
  refine (pairTrace_comm _ _).trans ?_
  refine (pairTrace_shift (Prem := Prem)
    (cycFin_ne_of_mod off h1.2.2.2.2.2.symm)
    (cycFin_ne_of_mod off hres12)
    (cycFin_ne_of_mod off h2.2.2.2.2.2.symm)
    (longInvCore (by omega) off d hd_mod cs bcs q₁ p h1)
    (longPath (by omega) off cs q₁ q₂ hq12 hres12)
    (longPath (by omega) off cs q₂ p h2.2.1 h2.2.2.2.2.2)).symm.trans ?_
  refine (pairTrace_congr hCoreEq (.refl _)).trans ?_
  refine (pairTrace_swap_legs _ _).symm.trans ?_
  exact (pairTrace_congr (.refl _) ((GenInvTNEq.cast_cast _ _ _).trans (.cast_rfl _))).trans (pairTrace_comm _ _)

/-- Move `q₁ → q₂` (either direction, `q₁ % n ≠ q₂ % n`) in `H_d(q, p)`. -/
private lemma longInvState_moveQ {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 4 ≤ n) (off : Fin n) (d : ℕ) (hd_mod : d % n ≠ 0) (cs bcs : ℕ → Bool)
    {q₁ q₂ p : ℕ} (hres12 : q₁ % n ≠ q₂ % n)
    (h1 : IsLegalLongCut n d q₁ p) (h2 : IsLegalLongCut n d q₂ p) :
    GenInvTNEq (cycleInc n) Prem
      (longInvState (by omega) off d hd_mod cs bcs q₁ p h1)
      (longInvState (by omega) off d hd_mod cs bcs q₂ p h2) := by
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact longInvState_moveQ_right hn off d hd_mod cs bcs hlt hres12 h1 h2
  · exact absurd rfl hres12
  · exact (longInvState_moveQ_right hn off d hd_mod cs bcs hgt hres12.symm h2 h1).symm

/-- Move `p₁ → p₂` (`p₁ < p₂`, `p₁ % n ≠ p₂ % n`) in `H_d(q, p)` with `q` fixed. -/
private lemma longInvState_moveP_right {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 4 ≤ n) (off : Fin n) (d : ℕ) (hd_mod : d % n ≠ 0) (cs bcs : ℕ → Bool)
    {q p₁ p₂ : ℕ} (hp12 : p₁ < p₂) (hres12 : p₁ % n ≠ p₂ % n)
    (h1 : IsLegalLongCut n d q p₁) (h2 : IsLegalLongCut n d q p₂) :
    GenInvTNEq (cycleInc n) Prem
      (longInvState (by omega) off d hd_mod cs bcs q p₁ h1)
      (longInvState (by omega) off d hd_mod cs bcs q p₂ h2) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd_mod (by simp [h]))
  have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
  have h0q : 0 % n ≠ q % n := by simpa [Nat.zero_mod] using h1.2.2.2.1.symm
  have hp₁d : p₁ % n ≠ (n + d) % n := by rw [Nat.add_mod_left]; exact h1.2.2.2.2.1
  have hp₂d : p₂ % n ≠ (n + d) % n := by rw [Nat.add_mod_left]; exact h2.2.2.2.2.1
  unfold longInvState
  -- Split left flank `[p₁, n + d]` at `p₂` and pull `[p₁, p₂]` OUT of `longInvCore`!
  have hSp := longPath_split (Prem := Prem) hn off cs p₁ p₂ (n + d) hp12 h2.2.2.1 hp₁d hres12.symm hp₂d
  have hFlank : GenInvTNEq (cycleInc n) Prem
      (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
        (longPath (by omega) off cs p₁ (n + d) h1.2.2.1 hp₁d))
      (pathJoin (cycFin_ne_of_mod off hres12) (cycFin_ne_of_mod off h2.2.2.2.2.1)
        (longPath (by omega) off cs p₁ p₂ hp12 hres12)
        (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
          (longPath (by omega) off cs p₂ (n + d) h2.2.2.1 hp₂d))) := by
    have hEq := (GenInvTNEq.cast_congr (by rw [show n + d = d + n by omega, cycFin_add_n']) hSp)
    unfold pathJoin at hEq ⊢
    exact (hEq.trans (.cast_cast _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_cast_right _ _ _))).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).symm
  have hCorePull : GenInvTNEq (cycleInc n) Prem
      (longInvCore (by omega) off d hd_mod cs bcs q p₁ h1)
      (pathJoin (cycFin_ne_of_mod off hres12) (cycFin_ne_of_mod off h2.2.2.2.2.2.symm)
        (longPath (by omega) off cs p₁ p₂ hp12 hres12)
        (longInvCore (by omega) off d hd_mod cs bcs q p₂ h2)) :=
    (genInvPair_congr _ _ _ _ hFlank (.refl _) (.refl _)).trans
      (genInvPair_pull_left (Prem := Prem)
        (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off h2.2.2.2.2.1)
        (cycFin_ne_of_mod off h0q) (cycFin_ne_of_mod off h2.2.2.2.2.2.symm)
        (cycFin_ne_of_mod off h1.2.2.2.2.1) (cycFin_ne_of_mod off h1.2.2.2.2.2.symm)
        (cycFin_ne_of_mod off hres12)
        (longPath (by omega) off cs p₁ p₂ hp12 hres12)
        (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
          (longPath (by omega) off cs p₂ (n + d) h2.2.2.1 hp₂d))
        (longPath (by omega) off bcs 0 d hd_pos h0d)
        (longPath (by omega) off cs 0 q h1.1 h0q))
  -- Now shift `[p₁, p₂]` across `pairTrace` onto `[q, p₁]` via `pairTrace_shift`!
  -- `a = q, b = p₁, c = p₂`: `e₁ = [q, p₁]`, `e₂ = [p₁, p₂]`, `e₃ = core₂`!
  have hRecomb := (longPath_split (Prem := Prem) hn off cs q p₁ p₂ h1.2.1 hp12 h2.2.2.2.2.2 h1.2.2.2.2.2.symm hres12).symm
  refine (pairTrace_congr (.refl _) (.cast_congr (Finset.pair_comm _ _) hCorePull)).trans ?_
  refine (pairTrace_swap_legs _ _).symm.trans ?_
  refine (pairTrace_congr (.refl _) ((GenInvTNEq.cast_cast _ _ _).trans (.cast_rfl _))).trans ?_
  refine (pairTrace_shift (Prem := Prem)
    (cycFin_ne_of_mod off h1.2.2.2.2.2)
    (cycFin_ne_of_mod off hres12)
    (cycFin_ne_of_mod off h2.2.2.2.2.2)
    (longPath (by omega) off cs q p₁ h1.2.1 h1.2.2.2.2.2)
    (longPath (by omega) off cs p₁ p₂ hp12 hres12)
    (longInvCore (by omega) off d hd_mod cs bcs q p₂ h2)).symm.trans ?_
  exact pairTrace_congr hRecomb (.refl _)

private lemma longInvState_moveP {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 4 ≤ n) (off : Fin n) (d : ℕ) (hd_mod : d % n ≠ 0) (cs bcs : ℕ → Bool)
    {q p₁ p₂ : ℕ} (hres12 : p₁ % n ≠ p₂ % n)
    (h1 : IsLegalLongCut n d q p₁) (h2 : IsLegalLongCut n d q p₂) :
    GenInvTNEq (cycleInc n) Prem
      (longInvState (by omega) off d hd_mod cs bcs q p₁ h1)
      (longInvState (by omega) off d hd_mod cs bcs q p₂ h2) := by
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact longInvState_moveP_right hn off d hd_mod cs bcs hlt hres12 h1 h2
  · exact absurd rfl hres12
  · exact (longInvState_moveP_right hn off d hd_mod cs bcs hgt hres12.symm h2 h1).symm

/-- For `5 ≤ n`, there exists `r ∈ {1, ..., n - 1}` avoiding at most 3 given residues mod `n`. -/
private lemma exists_nonzero_avoid3 {n : ℕ} (hn : 5 ≤ n) (a b c : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ r < n ∧ r % n ≠ a % n ∧ r % n ≠ b % n ∧ r % n ≠ c % n := by
  let S : Finset ℕ := (Finset.Icc 1 (n - 1)).filter (fun r => r ≠ a % n ∧ r ≠ b % n ∧ r ≠ c % n)
  have hCard : 0 < S.card := by
    have hSub : Finset.Icc 1 (n - 1) \ {a % n, b % n, c % n} ⊆ S := by
      intro r hr
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact Finset.mem_filter.mpr ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
    have h1 := Finset.card_le_card hSub
    have h2 := Finset.le_card_sdiff ({a % n, b % n, c % n} : Finset ℕ) (Finset.Icc 1 (n - 1))
    have h3 : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp
    have h4 : ({a % n, b % n, c % n} : Finset ℕ).card ≤ 3 := by
      calc ({a % n, b % n, c % n} : Finset ℕ).card
          ≤ ({b % n, c % n} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c % n} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    omega
  rcases Finset.card_pos.mp hCard with ⟨r, hr⟩
  obtain ⟨hrI, hra, hrb, hrc⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hrI
  have hrmod : r % n = r := Nat.mod_eq_of_lt (by omega)
  exact ⟨r, hr1, by omega, by rwa [hrmod], by rwa [hrmod], by rwa [hrmod]⟩

/-- **Single-Inverse Cut Connectivity (`longInvState_connected`, `15a.md` §2):**
For `5 ≤ n`, `n - 1 ≤ d`, `d % n ≠ 0`, ANY two legal cuts `(q₁, p₁)` and `(q₂, p₂)` represent
provably equal closed expressions `H_d(q₁, p₁) = H_d(q₂, p₂)`. -/
private lemma longInvState_connected {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (d : ℕ) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0)
    (cs bcs : ℕ → Bool)
    {q₁ p₁ q₂ p₂ : ℕ} (h1 : IsLegalLongCut n d q₁ p₁) (h2 : IsLegalLongCut n d q₂ p₂) :
    GenInvTNEq (cycleInc n) Prem
      (longInvState (by omega) off d hd_mod cs bcs q₁ p₁ h1)
      (longInvState (by omega) off d hd_mod cs bcs q₂ p₂ h2) := by
  -- Step 1: Move any legal cut `(q, p)` into the disjoint canonical windows `q' ∈ [1, n-1]`, `p' ∈ [d+1, d+n-1]`!
  have hToWindow : ∀ (q p : ℕ) (h : IsLegalLongCut n d q p),
      ∃ q' p', 1 ≤ q' ∧ q' < n ∧ d < p' ∧ p' < n + d ∧
        ∃ (h' : IsLegalLongCut n d q' p'),
          GenInvTNEq (cycleInc n) Prem
            (longInvState (by omega) off d hd_mod cs bcs q p h)
            (longInvState (by omega) off d hd_mod cs bcs q' p' h') := by
    intro q p h
    -- First move `q` into `[1, n-1]` if `q ≥ n`:
    have hQwin : ∃ q', 1 ≤ q' ∧ q' < n ∧ ∃ (hq : IsLegalLongCut n d q' p),
        GenInvTNEq (cycleInc n) Prem
          (longInvState (by omega) off d hd_mod cs bcs q p h)
          (longInvState (by omega) off d hd_mod cs bcs q' p hq) := by
      by_cases hqn : q < n
      · exact ⟨q, h.1, hqn, h, .refl _⟩
      · rcases exists_nonzero_avoid3 hn q p 0 with ⟨q', hq'1, hq'n, hq'q, hq'p, _⟩
        have hqp : q < p := h.2.1
        have hq'Cut : IsLegalLongCut n d q' p :=
          ⟨by omega, by omega, h.2.2.1, by rw [Nat.mod_eq_of_lt hq'n]; omega, h.2.2.2.2.1, hq'p⟩
        exact ⟨q', hq'1, hq'n, hq'Cut, longInvState_moveQ (by omega) off d hd_mod cs bcs hq'q.symm h hq'Cut⟩
    rcases hQwin with ⟨q', hq'1, hq'n, hq'Cut, sQ⟩
    -- Next move `p` into `[d+1, d+n-1]` if `p ≤ d`:
    by_cases hpd : d < p
    · exact ⟨q', p, hq'1, hq'n, hpd, hq'Cut.2.2.1, hq'Cut, sQ⟩
    · rcases exists_avoid3_step (by omega : 4 ≤ n) d q' p with ⟨δ, hδ, hδd, hδq', hδp⟩
      have hδ3 : 1 ≤ δ ∧ δ ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ; omega
      set p' := d + δ
      have hp'Cut : IsLegalLongCut n d q' p' :=
        ⟨hq'Cut.1, by omega, by omega, hq'Cut.2.2.2.1, hδd, hδq'.symm⟩
      exact ⟨q', p', hq'1, hq'n, by omega, by omega, hp'Cut,
        sQ.trans (longInvState_moveP (by omega) off d hd_mod cs bcs hδp.symm hq'Cut hp'Cut)⟩
  rcases hToWindow q₁ p₁ h1 with ⟨a₁, b₁, ha₁1, ha₁n, hb₁d, hb₁n, hw1, sW1⟩
  rcases hToWindow q₂ p₂ h2 with ⟨a₂, b₂, ha₂1, ha₂n, hb₂d, hb₂n, hw2, sW2⟩
  -- Step 2: Connect window cuts `(a₁, b₁)` and `(a₂, b₂)`!
  have hWinConn : GenInvTNEq (cycleInc n) Prem
      (longInvState (by omega) off d hd_mod cs bcs a₁ b₁ hw1)
      (longInvState (by omega) off d hd_mod cs bcs a₂ b₂ hw2) := by
    have hModDiffQ : ∀ x y : ℕ, 1 ≤ x → x < n → 1 ≤ y → y < n → x ≠ y → x % n ≠ y % n := by
      intro x y _ hxn _ hyn hne hmod
      rw [Nat.mod_eq_of_lt hxn, Nat.mod_eq_of_lt hyn] at hmod; exact hne hmod
    have hModDiffP : ∀ x y : ℕ, d < x → x < n + d → d < y → y < n + d → x ≠ y → x % n ≠ y % n := by
      intro x y hxd hxn hyd hyn hne hmod
      wlog hlt : x < y generalizing x y
      · exact this y x hyd hyn hxd hxn hne.symm hmod.symm (by omega)
      have := Nat.le_of_dvd (by omega : 0 < y - x) ((Nat.modEq_iff_dvd' (by omega)).mp hmod); omega
    by_cases hpeq : b₁ = b₂
    · subst hpeq
      by_cases hqeq : a₁ = a₂
      · subst hqeq; exact .refl _
      · exact longInvState_moveQ (by omega) off d hd_mod cs bcs (hModDiffQ a₁ a₂ ha₁1 ha₁n ha₂1 ha₂n hqeq) hw1 hw2
    · have hb12_mod : b₁ % n ≠ b₂ % n := hModDiffP b₁ b₂ hb₁d hb₁n hb₂d hb₂n hpeq
      -- Park `a₁` at `a_t ∈ [1, n-1]` with `a_t % n ∉ {b₁ % n, b₂ % n}`!
      have hPark : ∃ atmp, 1 ≤ atmp ∧ atmp < n ∧ atmp % n ≠ b₁ % n ∧ atmp % n ≠ b₂ % n ∧
          ∃ (hTmp : IsLegalLongCut n d atmp b₁),
            GenInvTNEq (cycleInc n) Prem
              (longInvState (by omega) off d hd_mod cs bcs a₁ b₁ hw1)
              (longInvState (by omega) off d hd_mod cs bcs atmp b₁ hTmp) := by
        by_cases hOk : a₁ % n ≠ b₂ % n
        · exact ⟨a₁, ha₁1, ha₁n, hw1.2.2.2.2.2, hOk, hw1, .refl _⟩
        · rcases exists_nonzero_avoid3 hn a₁ b₁ b₂ with ⟨atmp, hat1, hatn, hat_a1, hat_b1, hat_b2⟩
          have hTmp : IsLegalLongCut n d atmp b₁ :=
            ⟨by omega, by omega, hb₁n, by rw [Nat.mod_eq_of_lt hatn]; omega, hw1.2.2.2.2.1, hat_b1⟩
          exact ⟨atmp, hat1, hatn, hat_b1, hat_b2, hTmp,
            longInvState_moveQ (by omega) off d hd_mod cs bcs hat_a1.symm hw1 hTmp⟩
      rcases hPark with ⟨atmp, hat1, hatn, _, hat_b2, hTmp1, sPark⟩
      have hTmp2 : IsLegalLongCut n d atmp b₂ :=
        ⟨by omega, by omega, hb₂n, hTmp1.2.2.2.1, hw2.2.2.2.2.1, hat_b2⟩
      have sMoveP := longInvState_moveP (Prem := Prem) (by omega) off d hd_mod cs bcs hb12_mod hTmp1 hTmp2
      have sMoveQ : GenInvTNEq (cycleInc n) Prem
          (longInvState (by omega) off d hd_mod cs bcs atmp b₂ hTmp2)
          (longInvState (by omega) off d hd_mod cs bcs a₂ b₂ hw2) := by
        by_cases hqeq : atmp = a₂
        · subst hqeq; exact .refl _
        · exact longInvState_moveQ (by omega) off d hd_mod cs bcs (hModDiffQ atmp a₂ hat1 hatn ha₂1 ha₂n hqeq) hTmp2 hw2
      exact sPark.trans (sMoveP.trans sMoveQ)
  exact sW1.trans (hWinConn.trans sW2.symm)

/-- Base case (`d = n - 1`, `q = n - 1`, `p = n`): `H_{n-1}(n-1, n) = fullExpr (cycleInc n) b` (`15a.md` §2). -/
private lemma longInvState_init_eq_fullExpr {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 3 ≤ n) (off : Fin n) (b : Bool) :
    have hdm : (n - 1) % n ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hCut : IsLegalLongCut n (n - 1) (n - 1) n :=
      ⟨by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega,
       by rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega,
       by rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega⟩
    GenInvTNEq (cycleInc n) Prem
      (longInvState hn off (n - 1) hdm (fun _ => b) (fun _ => b) (n - 1) n hCut)
      (fullExpr (cycleInc n) b) := by
  intro hdm hCut
  have h0d : 0 % n ≠ (n - 1) % n := by rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have hShift : GenInvTNEq (cycleInc n) Prem
      (.cast (by
        rw [show cycFin off n = cycFin off 0 from by simpa using cycFin_add_n' off 0,
            show n + (n - 1) = (n - 1) + n by omega, cycFin_add_n'])
        (longPath hn off (fun _ => b) n (n + (n - 1)) (by omega)
          (by rw [Nat.add_mod_left, Nat.mod_self]; exact hdm.symm)))
      (longPath hn off (fun _ => b) 0 (n - 1) (by omega) h0d) := by
    have hS := longPath_shift_n (Prem := Prem) hn off b 0 (n - 1) (by omega) h0d
    have hB := longPath_congr_bounds (Prem := Prem) hn off (fun _ => b)
      (show n = 0 + n by omega) (show n + (n - 1) = (n - 1) + n by omega)
      (by omega) (by rw [Nat.add_mod_left, Nat.mod_self]; exact hdm.symm)
      (by omega) (by simpa [Nat.add_mod_right] using h0d)
    exact ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ hB)).trans (.cast_cast _ _ _)).trans hS
  -- Collapse `genInvPair` via `genInvPair_self`:
  have hCoreSelf : GenInvTNEq (cycleInc n) Prem
      (longInvCore hn off (n - 1) hdm (fun _ => b) (fun _ => b) (n - 1) n hCut)
      (.cast (by rw [show cycFin off n = cycFin off 0 from by simpa using cycFin_add_n' off 0])
        (longPath hn off (fun _ => b) 0 (n - 1) (by omega) h0d)) := by
    unfold longInvCore
    have hSub : ∀ (x : Fin n) (hx : x = cycFin off 0)
        (hxc : x ≠ cycFin off (n - 1))
        (eL : TNExpr (cycleInc n) {x, cycFin off (n - 1)})
        (hEqL : GenInvTNEq (cycleInc n) Prem (.cast (by rw [hx]) eL) (longPath hn off (fun _ => b) 0 (n - 1) (by omega) h0d)),
        GenInvTNEq (cycleInc n) Prem
          (genInvPair (cycFin_ne_of_mod off h0d) hxc (cycFin_ne_of_mod off h0d) hxc
            eL (longPath hn off (fun _ => b) 0 (n - 1) (by omega) h0d)
               (longPath hn off (fun _ => b) 0 (n - 1) (by omega) h0d))
          (.cast (by rw [hx]) (longPath hn off (fun _ => b) 0 (n - 1) (by omega) h0d)) := by
      intro x hx hxc eL hEqL; subst hx
      have hEqL' : GenInvTNEq (cycleInc n) Prem eL (longPath hn off (fun _ => b) 0 (n - 1) (by omega) h0d) :=
        (GenInvTNEq.cast_rfl eL).symm.trans hEqL
      exact ((genInvPair_congr _ _ _ _ hEqL' (.refl _) (.refl _)).trans (genInvPair_self _ _)).trans
        (GenInvTNEq.cast_rfl _).symm
    exact hSub (cycFin off n) (by simpa using cycFin_add_n' off 0)
      (cycFin_ne_of_mod off hCut.2.2.2.2.1) _
      ((GenInvTNEq.cast_cast _ _ _).trans hShift)
  -- Now trace `longPath (n - 1) n` (single factor `cycFin off (n - 1)`) against `longPath 0 (n - 1)` = `subExpr`!
  let arc : OpenArc n := ⟨cycFin off 0, n - 1, by omega, by omega⟩
  have hSubA : arc.arcBoundary ⊆ arc.arcFactors.biUnion (cycleInc n) := by
    rw [← boundaryLegs_openArc (by omega : 2 ≤ n) arc]; exact boundaryLegs_subset_biUnion _ _
  have hBdA : arc.arcBoundary = {cycFin off 0, cycFin off (n - 1)} := by
    simp only [arc, OpenArc.arcBoundary, OpenArc.arcEnd]
    rw [← cycFin_add', zero_add]
  have hPathSub : GenInvTNEq (cycleInc n) Prem
      (longPath hn off (fun _ => b) 0 (n - 1) (by omega) h0d)
      (.cast hBdA (subExpr (cycleInc n) arc.arcFactors arc.arcBoundary hSubA b)) := by
    have hS := longPath_short_eq_subExpr (Prem := Prem) hn off b (n - 1) 0 (by omega) (by omega)
    have hB := longPath_congr_bounds (Prem := Prem) hn off (fun _ => b) rfl (show n - 1 = 0 + (n - 1) by omega)
      (by omega) h0d (by omega) (by simpa using h0d)
    exact (GenInvTNEq.cast_move_right _ hB).trans ((GenInvTNEq.cast_congr _ hS).trans (.cast_cast _ _ _))
  have hExt1 : GenInvTNEq (cycleInc n) Prem
      (longPath hn off (fun _ => b) (n - 1) n (by omega) hCut.2.2.2.2.2)
      (.cast (by
        have hCn : cycFin off n = cycFin off ((n - 1) + 1) := congrArg (cycFin off) (by omega)
        rw [hCn]; exact cycInc_cycFin' off (n - 1))
        (.factor (cycFin off (n - 1)) b)) := by
    have hB := longPath_congr_bounds (Prem := Prem) hn off (fun _ => b) rfl (show n = (n - 1) + 1 by omega)
      (by omega) hCut.2.2.2.2.2 (by omega) (by simpa [show (n - 1) + 1 = n by omega] using hCut.2.2.2.2.2)
    have hO := longPath_one hn off (fun _ => b) (n - 1)
      (by simpa [show (n - 1) + 1 = n by omega] using hCut.2.2.2.2.2)
    exact (GenInvTNEq.cast_move_right _ hB).trans ((GenInvTNEq.cast_congr _ (by rw [hO]; exact .refl _)).trans
      (.cast_cast _ _ _))
  have hFacUniv : insert (cycFin off (n - 1)) arc.arcFactors = Finset.univ := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true, arc, OpenArc.arcFactors,
      Finset.mem_image, Finset.mem_range]
    set k : ℕ := (e - cycFin off 0).val
    have hklt : k < n := (e - cycFin off 0).2
    by_cases hk : k = n - 1
    · left
      have h1 : cycFin off (n - 1) = cycFin off 0 + finNat n (n - 1) := by
        rw [← cycFin_add', zero_add]
      rw [h1, show finNat n (n - 1) = e - cycFin off 0 from by
        apply Fin.ext; rw [finNat_val, Nat.mod_eq_of_lt (by omega), ← hk]]
      abel
    · right; refine ⟨k, by omega, ?_⟩
      rw [show finNat n k = e - cycFin off 0 from by apply Fin.ext; rw [finNat_val, Nat.mod_eq_of_lt hklt]]
      abel
  have hNotMem : cycFin off (n - 1) ∉ arc.arcFactors := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, heq⟩
    have htlt : t < n - 1 := Finset.mem_range.mp ht
    have hmod := (cycFin_eq_iff off (0 + t) (n - 1)).mp (by rwa [cycFin_add'])
    rw [zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hDisj : Disjoint (cycleInc n (cycFin off (n - 1))) (arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary) := by
    rw [Finset.disjoint_left]; intro l hl1 hl2
    have hEnd : cycFin off ((n - 1) + 1) = cycFin off 0 := by
      rw [show (n - 1) + 1 = 0 + n by omega, cycFin_add_n']
    have hl01 : l = cycFin off (n - 1) ∨ l = cycFin off 0 := by
      rw [cycInc_cycFin', hEnd] at hl1; simpa using hl1
    exact (Finset.mem_sdiff.mp hl2).2 (by rw [hBdA]; rcases hl01 with rfl | rfl <;> simp)
  have hWAll : (arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary) ∪ {cycFin off (n - 1), cycFin off n} =
      (Finset.univ : Finset (Fin n)).biUnion (cycleInc n) \ ∅ := by
    ext l
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, not_false_eq_true, and_true, Finset.mem_biUnion, Finset.mem_univ, true_and]
    have hCn : cycFin off n = cycFin off 0 := by simpa using cycFin_add_n' off 0
    rw [hBdA, hCn]
    constructor
    · rintro (⟨⟨e, _, hle⟩, _⟩ | rfl | rfl)
      · exact ⟨e, hle⟩
      · exact ⟨cycFin off (n - 1), by simp [cycleInc]⟩
      · exact ⟨cycFin off 0, by simp [cycleInc]⟩
    · rintro ⟨e, hle⟩
      by_cases hl : l = cycFin off (n - 1) ∨ l = cycFin off 0
      · exact Or.inr hl
      · left
        have heA : e ∈ arc.arcFactors := by
          have hu : e ∈ insert (cycFin off (n - 1)) arc.arcFactors := hFacUniv.symm ▸ Finset.mem_univ e
          rcases Finset.mem_insert.mp hu with rfl | hA
          · exfalso; apply hl
            rw [cycInc_cycFin', show (n - 1) + 1 = 0 + n by omega, cycFin_add_n'] at hle
            simpa using hle
          · exact hA
        refine ⟨⟨e, heA, hle⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hl (Or.inr h), fun h => hl (Or.inl h)⟩
  have hFP : GenInvTNEq (cycleInc n) Prem
      (.mul (.factor (cycFin off (n - 1)) b) (finsetProdExpr (cycleInc n) arc.arcFactors b))
      (.cast (by rw [← hFacUniv, Finset.biUnion_insert]) (finsetProdExpr (cycleInc n) Finset.univ b)) := by
    have hL1 := GenInvTNEq.finsetProdExpr_eq_listProd (inc := cycleInc n) (Prem := Prem)
      Finset.univ b (cycFin off (n - 1) :: arc.arcFactors.toList)
      (List.nodup_cons.mpr ⟨by simpa using hNotMem, Finset.nodup_toList _⟩)
      (by ext e; simp [← hFacUniv])
    dsimp only [listProdExpr] at hL1
    have hRev : GenInvTNEq (cycleInc n) Prem
        (.cast (by rw [← hFacUniv, Finset.biUnion_insert]) (finsetProdExpr (cycleInc n) Finset.univ b))
        (.mul (.factor (cycFin off (n - 1)) b) (finsetProdExpr (cycleInc n) arc.arcFactors b)) := by
      refine ((GenInvTNEq.cast_congr (by rw [← hFacUniv, Finset.biUnion_insert]) hL1).trans
        ((GenInvTNEq.cast_cast _ _ _).trans (.cast_cast _ _ _))).trans ?_
      refine ((GenInvTNEq.cast_congr _ (.mul_congr (.refl _)
        (GenInvTNEq.cast_move_right (by rw [Finset.toList_toFinset])
          (.refl (finsetProdExpr (cycleInc n) arc.arcFactors b))))).trans
        ((GenInvTNEq.cast_congr _ (.mul_cast_right _ _ _)).trans (.cast_cast _ _ _))).trans ?_
      exact .cast_rfl _
    exact hRev.symm
  -- Assemble the full trace:
  unfold longInvState pairTrace
  have h2 : GenInvTNEq (cycleInc n) Prem
      (.cast (by ext l; simp)
        (.sumOut ({cycFin off (n - 1), cycFin off n} : Finset (Fin n))
          (.mul (.cast (show cycleInc n (cycFin off (n - 1)) = {cycFin off (n - 1), cycFin off n} from by
                  have hCn : cycFin off n = cycFin off ((n - 1) + 1) := congrArg (cycFin off) (by omega)
                  rw [hCn]; exact cycInc_cycFin' off (n - 1))
                  (.factor (cycFin off (n - 1)) b))
                (.cast (show arc.arcFactors.biUnion (cycleInc n) \ (arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary) =
                    {cycFin off (n - 1), cycFin off n} from by
                  have hCn : cycFin off n = cycFin off 0 := by simpa using cycFin_add_n' off 0
                  rw [hCn, Finset.pair_comm, ← hBdA]; exact Finset.sdiff_sdiff_eq_self hSubA)
                  (.sumOut (arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary)
                    (finsetProdExpr (cycleInc n) arc.arcFactors b))))))
      (fullExpr (cycleInc n) b) := by
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr _
      ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))))).trans
      ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.cast_cast _ _ _)).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)))).trans ?_
    have hPull := (GenInvTNEq.sumOut_mul_pull_left (Prem := Prem)
      (arc.arcFactors.biUnion (cycleInc n) \ arc.arcBoundary) hDisj
      (.factor (cycFin off (n - 1)) b) (finsetProdExpr (cycleInc n) arc.arcFactors b)).symm
    refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (GenInvTNEq.cast_move_right _ hPull)).trans
      ((GenInvTNEq.sumOut_cast _ _ _).trans (.cast_congr _ (.sumOut_sumOut _ _ _))))).trans
      ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans ?_
    refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hFP).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
    exact sumOut_cast_set hWAll _ (Finset.sdiff_sdiff_eq_self (Finset.empty_subset _))
      (finsetProdExpr (cycleInc n) Finset.univ b)
  refine (GenInvTNEq.cast_congr _ (.sumOut_congr _
    (.mul_congr hExt1 ((GenInvTNEq.cast_congr _ (hCoreSelf.trans (.cast_congr _ hPathSub))).trans
      ((GenInvTNEq.cast_cast _ _ _).trans (.cast_cast _ _ _)))))).trans ?_
  unfold subExpr
  exact (GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.cast_cast _ _ _)))).trans h2

/-! ### 1d. Two-Inverse Double-Sandwich State `D_{d,e}(x, y)` (`twoInvState`) & Connectivity (`15a.md` §3) -/

/-- Next integer strictly greater than `d` not divisible by `n`. -/
def nextNonMult (n d : ℕ) : ℕ :=
  if (d + 1) % n = 0 then d + 2 else d + 1

private lemma nextNonMult_props {n d : ℕ} (hn : 5 ≤ n) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) :
    d < nextNonMult n d ∧ nextNonMult n d ≤ d + 2 ∧
    n + 1 ≤ nextNonMult n d ∧ nextNonMult n d + 2 < n + d ∧
    nextNonMult n d % n ≠ 0 ∧ nextNonMult n d % n ≠ d % n := by
  unfold nextNonMult
  by_cases h1 : (d + 1) % n = 0
  · rw [ite_eq_left h1]
    have h2mod : (d + 2) % n = 1 := by
      have : (d + 2) % n = ((d + 1) % n + 1 % n) % n := by rw [show d + 2 = (d + 1) + 1 by omega, Nat.add_mod]
      rw [this, h1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hd1 : d % n = n - 1 := by
      have : (d % n + 1) % n = 0 := by
        have h := Nat.add_mod d 1 n; rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at h; rwa [← h]
      have hlt := Nat.mod_lt d (by omega : 0 < n)
      by_cases h : d % n + 1 < n
      · rw [Nat.mod_eq_of_lt h] at this; omega
      · omega
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [ite_eq_right h1]
    have hd_ge_n : n ≤ d := by
      by_contra hlt
      have : d = n - 1 := by omega
      subst this
      have : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      exact h1 this
    have hne_d : (d + 1) % n ≠ d % n := by
      intro heq
      have := Nat.le_of_dvd (by omega : 0 < (d + 1) - d) ((Nat.modEq_iff_dvd' (by omega)).mp heq.symm); omega
    refine ⟨by omega, by omega, by omega, by omega, h1, hne_d⟩

/-- Legal double-sandwich cut `(x, y)` for `D_{d, e}(x, y)` (`e = nextNonMult n d`). -/
def IsLegalTwoCut (n d x y : ℕ) : Prop :=
  0 < x ∧ x < nextNonMult n d ∧
  0 < y ∧ y < n + d ∧
  x % n ≠ 0 ∧ x % n ≠ (nextNonMult n d) % n ∧
  y % n ≠ 0 ∧ y % n ≠ d % n ∧
  x % n ≠ y % n

/-- First sandwich `G₁ = Y₁ * J_d * X₀ : TNExpr (cycleInc n) {cycFin off y, cycFin off x}`. -/
def twoInvLeft {n : ℕ} [NeZero n] (hn : 3 ≤ n) (off : Fin n) (d : ℕ) (hd_mod : d % n ≠ 0)
    (b : Bool) (x y : ℕ) (hTwo : IsLegalTwoCut n d x y) :
    TNExpr (cycleInc n) {cycFin off y, cycFin off x} :=
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd_mod (by simp [h]))
  have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
  have hyd : y % n ≠ (n + d) % n := by rw [Nat.add_mod_left]; exact hTwo.2.2.2.2.2.2.2.1
  have h0x : 0 % n ≠ x % n := by simpa [Nat.zero_mod] using hTwo.2.2.2.2.1.symm
  genInvPair
    (cycFin_ne_of_mod off h0d)
    (cycFin_ne_of_mod off hTwo.2.2.2.2.2.2.2.1)
    (cycFin_ne_of_mod off h0x)
    (cycFin_ne_of_mod off hTwo.2.2.2.2.2.2.2.2.symm)
    (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
      (longPath hn off (fun _ => b) y (n + d) hTwo.2.2.2.1 hyd))
    (longPath hn off (fun _ => b) 0 d hd_pos h0d)
    (longPath hn off (fun _ => b) 0 x hTwo.1 h0x)

/-- Second sandwich `G₂ = X₁ * J_e * Y₀ : TNExpr (cycleInc n) {cycFin off x, cycFin off y}`. -/
def twoInvRight {n : ℕ} [NeZero n] (hn : 5 ≤ n) (off : Fin n) (d : ℕ)
    (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool) (x y : ℕ) (hTwo : IsLegalTwoCut n d x y) :
    TNExpr (cycleInc n) {cycFin off x, cycFin off y} :=
  have he := nextNonMult_props hn hd_ge hd_mod
  have h0e : 0 % n ≠ (nextNonMult n d) % n := by simpa [Nat.zero_mod] using he.2.2.2.2.1.symm
  have h0y : 0 % n ≠ y % n := by simpa [Nat.zero_mod] using hTwo.2.2.2.2.2.2.1.symm
  genInvPair
    (cycFin_ne_of_mod off h0e)
    (cycFin_ne_of_mod off hTwo.2.2.2.2.2.1)
    (cycFin_ne_of_mod off h0y)
    (cycFin_ne_of_mod off hTwo.2.2.2.2.2.2.2.2)
    (longPath (by omega) off (fun _ => b) x (nextNonMult n d) hTwo.2.1 hTwo.2.2.2.2.2.1)
    (longPath (by omega) off (fun _ => b) 0 (nextNonMult n d) (by omega) h0e)
    (longPath (by omega) off (fun _ => b) 0 y hTwo.2.2.1 h0y)

/-- Double-sandwich closed expression `D_{d, e}(x, y) = Tr(G₁ * G₂)` (`15a.md` §3). -/
def twoInvState {n : ℕ} [NeZero n] (hn : 5 ≤ n) (off : Fin n) (d : ℕ)
    (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool) (x y : ℕ) (hTwo : IsLegalTwoCut n d x y) :
    TNExpr (cycleInc n) ∅ :=
  pairTrace
    (twoInvLeft (by omega) off d hd_mod b x y hTwo)
    (.cast (Finset.pair_comm _ _) (twoInvRight hn off d hd_ge hd_mod b x y hTwo))

/-- Move `x₁ → x₂` (`x₁ < x₂`, `x₁ % n ≠ x₂ % n`) in `D_{d, e}(x, y)` with `y` fixed. -/
private lemma twoInvState_moveX_right {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (d : ℕ) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool)
    {x₁ x₂ y : ℕ} (hx12 : x₁ < x₂) (hres12 : x₁ % n ≠ x₂ % n)
    (h1 : IsLegalTwoCut n d x₁ y) (h2 : IsLegalTwoCut n d x₂ y) :
    GenInvTNEq (cycleInc n) Prem
      (twoInvState hn off d hd_ge hd_mod b x₁ y h1)
      (twoInvState hn off d hd_ge hd_mod b x₂ y h2) := by
  have he := nextNonMult_props hn hd_ge hd_mod
  have ⟨hx1_pos, hx1_lt, hy_pos, hy_lt, hx1_0, hx1_e, hy_0, hy_d, hx1_y⟩ := h1
  have ⟨_, hx2_lt, _, _, hx2_0, hx2_e, _, _, hx2_y⟩ := h2
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd_mod (by simp [h]))
  have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
  have h0e : 0 % n ≠ (nextNonMult n d) % n := by simpa [Nat.zero_mod] using he.2.2.2.2.1.symm
  have h0x₁ : 0 % n ≠ x₁ % n := by simpa [Nat.zero_mod] using hx1_0.symm
  have h0x₂ : 0 % n ≠ x₂ % n := by simpa [Nat.zero_mod] using hx2_0.symm
  have h0y : 0 % n ≠ y % n := by simpa [Nat.zero_mod] using hy_0.symm
  unfold twoInvState
  -- 1. Pull `[x₁, x₂]` OUT of `twoInvRight`'s left flank `[x₁, e]`!
  have hSpR := longPath_split (Prem := Prem) (by omega) off (fun _ => b) x₁ x₂ (nextNonMult n d)
    hx12 hx2_lt hx1_e hres12.symm hx2_e
  have hPullR : GenInvTNEq (cycleInc n) Prem
      (twoInvRight hn off d hd_ge hd_mod b x₁ y h1)
      (pathJoin (cycFin_ne_of_mod off hres12) (cycFin_ne_of_mod off hx2_y)
        (longPath (by omega) off (fun _ => b) x₁ x₂ hx12 hres12)
        (twoInvRight hn off d hd_ge hd_mod b x₂ y h2)) :=
    (genInvPair_congr _ _ _ _ hSpR (.refl _) (.refl _)).trans
      (genInvPair_pull_left (Prem := Prem)
        (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off hx2_e)
        (cycFin_ne_of_mod off h0y) (cycFin_ne_of_mod off hx2_y)
        (cycFin_ne_of_mod off hx1_e) (cycFin_ne_of_mod off hx1_y)
        (cycFin_ne_of_mod off hres12)
        (longPath (by omega) off (fun _ => b) x₁ x₂ hx12 hres12)
        (longPath (by omega) off (fun _ => b) x₂ (nextNonMult n d) hx2_lt hx2_e)
        (longPath (by omega) off (fun _ => b) 0 (nextNonMult n d) (by omega) h0e)
        (longPath (by omega) off (fun _ => b) 0 y hy_pos h0y))
  -- 2. Shift `[x₁, x₂]` across `pairTrace` onto `twoInvLeft` and push into `twoInvLeft`'s right flank!
  have hPushL := (genInvPair_pull_right (Prem := Prem)
    (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off hy_d)
    (cycFin_ne_of_mod off h0x₁) (cycFin_ne_of_mod off hx1_y.symm)
    (cycFin_ne_of_mod off h0x₂) (cycFin_ne_of_mod off hx2_y.symm)
    (cycFin_ne_of_mod off hres12)
    (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
      (longPath (by omega) off (fun _ => b) y (n + d) hy_lt (by rw [Nat.add_mod_left]; exact hy_d)))
    (longPath (by omega) off (fun _ => b) 0 d hd_pos h0d)
    (longPath (by omega) off (fun _ => b) 0 x₁ hx1_pos h0x₁)
    (longPath (by omega) off (fun _ => b) x₁ x₂ hx12 hres12)).symm
  have hRecombL := (longPath_split (Prem := Prem) (by omega) off (fun _ => b) 0 x₁ x₂ hx1_pos hx12 h0x₂ h0x₁.symm hres12).symm
  have hLeftNew : GenInvTNEq (cycleInc n) Prem
      (pathJoin (cycFin_ne_of_mod off hx1_y.symm) (cycFin_ne_of_mod off hres12)
        (twoInvLeft (by omega) off d hd_mod b x₁ y h1)
        (longPath (by omega) off (fun _ => b) x₁ x₂ hx12 hres12))
      (twoInvLeft (by omega) off d hd_mod b x₂ y h2) :=
    hPushL.trans (genInvPair_congr _ _ _ _ (.refl _) (.refl _) hRecombL)
  refine (pairTrace_congr (.refl _) (.cast_congr (Finset.pair_comm _ _) hPullR)).trans ?_
  refine (pairTrace_swap_legs _ _).symm.trans ?_
  refine (pairTrace_congr (.refl _) ((GenInvTNEq.cast_cast _ _ _).trans (.cast_rfl _))).trans ?_
  refine (pairTrace_shift (Prem := Prem)
    (cycFin_ne_of_mod off hx1_y.symm)
    (cycFin_ne_of_mod off hres12)
    (cycFin_ne_of_mod off hx2_y.symm)
    (twoInvLeft (by omega) off d hd_mod b x₁ y h1)
    (longPath (by omega) off (fun _ => b) x₁ x₂ hx12 hres12)
    (twoInvRight hn off d hd_ge hd_mod b x₂ y h2)).symm.trans ?_
  exact pairTrace_congr hLeftNew (.refl _)

private lemma twoInvState_moveX {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (d : ℕ) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool)
    {x₁ x₂ y : ℕ} (hres12 : x₁ % n ≠ x₂ % n)
    (h1 : IsLegalTwoCut n d x₁ y) (h2 : IsLegalTwoCut n d x₂ y) :
    GenInvTNEq (cycleInc n) Prem
      (twoInvState hn off d hd_ge hd_mod b x₁ y h1)
      (twoInvState hn off d hd_ge hd_mod b x₂ y h2) := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact twoInvState_moveX_right hn off d hd_ge hd_mod b hlt hres12 h1 h2
  · exact absurd rfl hres12
  · exact (twoInvState_moveX_right hn off d hd_ge hd_mod b hgt hres12.symm h2 h1).symm

/-- Move `y₁ → y₂` (`y₁ < y₂`, `y₁ % n ≠ y₂ % n`) in `D_{d, e}(x, y)` with `x` fixed. -/
private lemma twoInvState_moveY_right {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (d : ℕ) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool)
    {x y₁ y₂ : ℕ} (hy12 : y₁ < y₂) (hres12 : y₁ % n ≠ y₂ % n)
    (h1 : IsLegalTwoCut n d x y₁) (h2 : IsLegalTwoCut n d x y₂) :
    GenInvTNEq (cycleInc n) Prem
      (twoInvState hn off d hd_ge hd_mod b x y₁ h1)
      (twoInvState hn off d hd_ge hd_mod b x y₂ h2) := by
  have he := nextNonMult_props hn hd_ge hd_mod
  have ⟨hx_pos, hx_lt, hy1_pos, hy1_lt, hx_0, hx_e, hy1_0, hy1_d, hx_y1⟩ := h1
  have ⟨_, _, _, hy2_lt, _, _, hy2_0, hy2_d, hx_y2⟩ := h2
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd_mod (by simp [h]))
  have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
  have h0e : 0 % n ≠ (nextNonMult n d) % n := by simpa [Nat.zero_mod] using he.2.2.2.2.1.symm
  have h0x : 0 % n ≠ x % n := by simpa [Nat.zero_mod] using hx_0.symm
  have h0y₁ : 0 % n ≠ y₁ % n := by simpa [Nat.zero_mod] using hy1_0.symm
  have h0y₂ : 0 % n ≠ y₂ % n := by simpa [Nat.zero_mod] using hy2_0.symm
  have hy₁d : y₁ % n ≠ (n + d) % n := by rw [Nat.add_mod_left]; exact hy1_d
  have hy₂d : y₂ % n ≠ (n + d) % n := by rw [Nat.add_mod_left]; exact hy2_d
  unfold twoInvState
  -- 1. Pull `[y₁, y₂]` OUT of `twoInvLeft`'s left flank `[y₁, n + d]`!
  have hSpL := longPath_split (Prem := Prem) (by omega) off (fun _ => b) y₁ y₂ (n + d)
    hy12 hy2_lt hy₁d hres12.symm hy₂d
  have hFlankL : GenInvTNEq (cycleInc n) Prem
      (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
        (longPath (by omega) off (fun _ => b) y₁ (n + d) hy1_lt hy₁d))
      (pathJoin (cycFin_ne_of_mod off hres12) (cycFin_ne_of_mod off hy2_d)
        (longPath (by omega) off (fun _ => b) y₁ y₂ hy12 hres12)
        (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
          (longPath (by omega) off (fun _ => b) y₂ (n + d) hy2_lt hy₂d))) := by
    have hEq := GenInvTNEq.cast_congr (by rw [show n + d = d + n by omega, cycFin_add_n']) hSpL
    unfold pathJoin at hEq ⊢
    exact (hEq.trans (.cast_cast _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_cast_right _ _ _))).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_cast _ _ _)).trans (.cast_cast _ _ _))).symm
  have hPullL : GenInvTNEq (cycleInc n) Prem
      (twoInvLeft (by omega) off d hd_mod b x y₁ h1)
      (pathJoin (cycFin_ne_of_mod off hres12) (cycFin_ne_of_mod off hx_y2.symm)
        (longPath (by omega) off (fun _ => b) y₁ y₂ hy12 hres12)
        (twoInvLeft (by omega) off d hd_mod b x y₂ h2)) :=
    (genInvPair_congr _ _ _ _ hFlankL (.refl _) (.refl _)).trans
      (genInvPair_pull_left (Prem := Prem)
        (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off hy2_d)
        (cycFin_ne_of_mod off h0x) (cycFin_ne_of_mod off hx_y2.symm)
        (cycFin_ne_of_mod off hy1_d) (cycFin_ne_of_mod off hx_y1.symm)
        (cycFin_ne_of_mod off hres12)
        (longPath (by omega) off (fun _ => b) y₁ y₂ hy12 hres12)
        (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
          (longPath (by omega) off (fun _ => b) y₂ (n + d) hy2_lt hy₂d))
        (longPath (by omega) off (fun _ => b) 0 d hd_pos h0d)
        (longPath (by omega) off (fun _ => b) 0 x hx_pos h0x))
  -- 2. Commute trace, shift `[y₁, y₂]` onto `twoInvRight`, and push into `twoInvRight`'s right flank!
  have hPushR := (genInvPair_pull_right (Prem := Prem)
    (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off hx_e)
    (cycFin_ne_of_mod off h0y₁) (cycFin_ne_of_mod off hx_y1)
    (cycFin_ne_of_mod off h0y₂) (cycFin_ne_of_mod off hx_y2)
    (cycFin_ne_of_mod off hres12)
    (longPath (by omega) off (fun _ => b) x (nextNonMult n d) hx_lt hx_e)
    (longPath (by omega) off (fun _ => b) 0 (nextNonMult n d) (by omega) h0e)
    (longPath (by omega) off (fun _ => b) 0 y₁ hy1_pos h0y₁)
    (longPath (by omega) off (fun _ => b) y₁ y₂ hy12 hres12)).symm
  have hRecombR := (longPath_split (Prem := Prem) (by omega) off (fun _ => b) 0 y₁ y₂ hy1_pos hy12 h0y₂ h0y₁.symm hres12).symm
  have hRightNew : GenInvTNEq (cycleInc n) Prem
      (pathJoin (cycFin_ne_of_mod off hx_y1) (cycFin_ne_of_mod off hres12)
        (twoInvRight hn off d hd_ge hd_mod b x y₁ h1)
        (longPath (by omega) off (fun _ => b) y₁ y₂ hy12 hres12))
      (twoInvRight hn off d hd_ge hd_mod b x y₂ h2) :=
    hPushR.trans (genInvPair_congr _ _ _ _ (.refl _) (.refl _) hRecombR)
  refine (pairTrace_congr hPullL (.refl _)).trans ?_
  refine (pairTrace_comm _ _).trans ?_
  refine (pairTrace_shift (Prem := Prem)
    (cycFin_ne_of_mod off hx_y1)
    (cycFin_ne_of_mod off hres12)
    (cycFin_ne_of_mod off hx_y2)
    (twoInvRight hn off d hd_ge hd_mod b x y₁ h1)
    (longPath (by omega) off (fun _ => b) y₁ y₂ hy12 hres12)
    (twoInvLeft (by omega) off d hd_mod b x y₂ h2)).symm.trans ?_
  refine (pairTrace_congr hRightNew (.refl _)).trans ?_
  refine (pairTrace_swap_legs _ _).symm.trans ?_
  exact (pairTrace_congr (.refl _) ((GenInvTNEq.cast_cast _ _ _).trans (.cast_rfl _))).trans (pairTrace_comm _ _)

private lemma twoInvState_moveY {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (d : ℕ) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool)
    {x y₁ y₂ : ℕ} (hres12 : y₁ % n ≠ y₂ % n)
    (h1 : IsLegalTwoCut n d x y₁) (h2 : IsLegalTwoCut n d x y₂) :
    GenInvTNEq (cycleInc n) Prem
      (twoInvState hn off d hd_ge hd_mod b x y₁ h1)
      (twoInvState hn off d hd_ge hd_mod b x y₂ h2) := by
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · exact twoInvState_moveY_right hn off d hd_ge hd_mod b hlt hres12 h1 h2
  · exact absurd rfl hres12
  · exact (twoInvState_moveY_right hn off d hd_ge hd_mod b hgt hres12.symm h2 h1).symm

/-- **Double-Sandwich Cut Connectivity (`twoInvState_connected`, `15a.md` §3):**
For `5 ≤ n`, `n - 1 ≤ d`, `d % n ≠ 0`, ANY two legal double-sandwich cuts `(u, v)` and `(x, y)`
give provably equal expressions `D_{d, e}(u, v) = D_{d, e}(x, y)`. -/
private lemma twoInvState_connected {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (d : ℕ) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool)
    {u v x y : ℕ} (h1 : IsLegalTwoCut n d u v) (h2 : IsLegalTwoCut n d x y) :
    GenInvTNEq (cycleInc n) Prem
      (twoInvState hn off d hd_ge hd_mod b u v h1)
      (twoInvState hn off d hd_ge hd_mod b x y h2) := by
  have he := nextNonMult_props hn hd_ge hd_mod
  -- Step 1: Move second coordinate `v → y` (parking `u` if `u % n = y % n`, detouring `v` if `v % n = y % n`)!
  have hStepY : ∃ u', ∃ (hu'y : IsLegalTwoCut n d u' y),
      GenInvTNEq (cycleInc n) Prem
        (twoInvState hn off d hd_ge hd_mod b u v h1)
        (twoInvState hn off d hd_ge hd_mod b u' y hu'y) := by
    by_cases hvy : v = y
    · subst hvy; exact ⟨u, h1, .refl _⟩
    · -- Ensure `u' % n ≠ y % n`:
      have hParkU : ∃ u', u' % n ≠ y % n ∧ ∃ (h' : IsLegalTwoCut n d u' v),
          GenInvTNEq (cycleInc n) Prem
            (twoInvState hn off d hd_ge hd_mod b u v h1)
            (twoInvState hn off d hd_ge hd_mod b u' v h') := by
        by_cases huy : u % n ≠ y % n
        · exact ⟨u, huy, h1, .refl _⟩
        · push Not at huy
          rcases exists_nonzero_avoid3 hn (nextNonMult n d) u v with ⟨u', hu'1, hu'n, hu'e, hu'u, hu'v⟩
          have h' : IsLegalTwoCut n d u' v :=
            ⟨by omega, by omega, h1.2.2.1, h1.2.2.2.1,
             by rw [Nat.mod_eq_of_lt hu'n]; omega, hu'e, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, hu'v⟩
          exact ⟨u', by rwa [← huy], h',
            twoInvState_moveX hn off d hd_ge hd_mod b hu'u.symm h1 h'⟩
      rcases hParkU with ⟨u', hu'y_mod, hU', sPark⟩
      have hFinalY : IsLegalTwoCut n d u' y :=
        ⟨hU'.1, hU'.2.1, h2.2.2.1, h2.2.2.2.1,
         hU'.2.2.2.2.1, hU'.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, hu'y_mod⟩
      by_cases hvy_mod : v % n ≠ y % n
      · exact ⟨u', hFinalY, sPark.trans (twoInvState_moveY hn off d hd_ge hd_mod b hvy_mod hU' hFinalY)⟩
      · push Not at hvy_mod
        rcases exists_nonzero_avoid3 hn d v u' with ⟨v', hv'1, hv'n, hv'd, hv'v, hv'u'⟩
        have hV' : IsLegalTwoCut n d u' v' :=
          ⟨hU'.1, hU'.2.1, by omega, by omega,
           hU'.2.2.2.2.1, hU'.2.2.2.2.2.1, by rw [Nat.mod_eq_of_lt hv'n]; omega, hv'd, hv'u'.symm⟩
        exact ⟨u', hFinalY, sPark.trans
          ((twoInvState_moveY hn off d hd_ge hd_mod b hv'v.symm hU' hV').trans
            (twoInvState_moveY hn off d hd_ge hd_mod b (by rwa [← hvy_mod]) hV' hFinalY))⟩
  rcases hStepY with ⟨u', hU'Y, sY⟩
  -- Step 2: Move first coordinate `u' → x` (detouring `u'` if `u' % n = x % n`)!
  by_cases hux : u' = x
  · subst hux; exact sY
  · by_cases hux_mod : u' % n ≠ x % n
    · exact sY.trans (twoInvState_moveX hn off d hd_ge hd_mod b hux_mod hU'Y h2)
    · push Not at hux_mod
      rcases exists_nonzero_avoid3 hn (nextNonMult n d) u' y with ⟨u'', hu1, hun, hue, huu, huy⟩
      have hU'' : IsLegalTwoCut n d u'' y :=
        ⟨by omega, by omega, h2.2.2.1, h2.2.2.2.1,
         by rw [Nat.mod_eq_of_lt hun]; omega, hue, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, huy⟩
      exact sY.trans
        ((twoInvState_moveX hn off d hd_ge hd_mod b huu.symm hU'Y hU'').trans
          (twoInvState_moveX hn off d hd_ge hd_mod b (by rwa [← hux_mod]) hU'' h2))

/-! ### 1e. The Two Fixed-Leg Insertions Giving `H_d = H_e` & Arbitrary-Length Telescope (`15a.md` §4) -/

/-- **Insertion 1 (`oldInv_eq_twoInv`, `15a.md` §4):**
Starting from `H_d(e, e + 1)`, insert `P_e J_e P_e` in the right flank and route into `D_{d, e}(x₁, y₁)`. -/
private lemma oldInv_eq_twoInv {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (d : ℕ) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool) :
    let e := nextNonMult n d
    ∃ (hOld : IsLegalLongCut n d e (e + 1)) (x₁ y₁ : ℕ) (hTwo : IsLegalTwoCut n d x₁ y₁),
      GenInvTNEq (cycleInc n) Prem
        (longInvState (by omega) off d hd_mod (fun _ => b) (fun _ => b) e (e + 1) hOld)
        (twoInvState hn off d hd_ge hd_mod b x₁ y₁ hTwo) := by
  intro e
  have he := nextNonMult_props hn hd_ge hd_mod
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd_mod (by simp [h]))
  have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
  have h0e : 0 % n ≠ e % n := by simpa [Nat.zero_mod] using he.2.2.2.2.1.symm
  have he1_ne_d : (e + 1) % n ≠ d % n := by
    intro heq
    have := Nat.le_of_dvd (by omega : 0 < (e + 1) - d) ((Nat.modEq_iff_dvd' (by omega)).mp heq.symm); omega
  have he_ne_e1 : e % n ≠ (e + 1) % n := by
    intro heq
    have := Nat.le_of_dvd (by omega : 0 < (e + 1) - e) ((Nat.modEq_iff_dvd' (by omega)).mp heq); omega
  have hOld : IsLegalLongCut n d e (e + 1) :=
    ⟨by omega, by omega, by omega, he.2.2.2.2.1, he1_ne_d, he_ne_e1⟩
  -- Pick `y₁ ∈ [1, n-1]` avoiding `{d % n, e % n, (e + 1) % n}` and `x₁ ∈ [1, n-1]` avoiding `{e % n, (e + 1) % n, y₁ % n}`!
  rcases exists_nonzero_avoid3 hn d e (e + 1) with ⟨y₁, hy₁1, hy₁n, hy₁d, hy₁e, hy₁p⟩
  rcases exists_nonzero_avoid3 hn e (e + 1) y₁ with ⟨x₁, hx₁1, hx₁n, hx₁e, hx₁p, hx₁y₁⟩
  have h0x₁ : 0 % n ≠ x₁ % n := by rw [Nat.zero_mod, Nat.mod_eq_of_lt hx₁n]; omega
  have h0y₁ : 0 % n ≠ y₁ % n := by rw [Nat.zero_mod, Nat.mod_eq_of_lt hy₁n]; omega
  have hTwo : IsLegalTwoCut n d x₁ y₁ :=
    ⟨by omega, by omega, by omega, by omega,
     h0x₁.symm, hx₁e, h0y₁.symm, hy₁d, hx₁y₁⟩
  refine ⟨hOld, x₁, y₁, hTwo, ?_⟩
  set p := e + 1
  set cs : ℕ → Bool := fun _ => b
  set X₀ := longPath (by omega) off cs 0 x₁ (by omega) h0x₁
  set X₁ := longPath (by omega) off cs x₁ e (by omega) hx₁e
  set Y₀ := longPath (by omega) off cs 0 y₁ (by omega) h0y₁
  set B₁ := longPath (by omega) off cs y₁ e (by omega) hy₁e
  set P_d := longPath (by omega) off cs 0 d hd_pos h0d
  set P_e := longPath (by omega) off cs 0 e (by omega) h0e
  set G₂ := twoInvRight hn off d hd_ge hd_mod b x₁ y₁ hTwo
  set Suf : TNExpr (cycleInc n) {cycFin off p, cycFin off d} :=
    .cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
      (longPath (by omega) off cs p (n + d) (by omega) (by rw [Nat.add_mod_left]; exact he1_ne_d))
  -- Step 1: Expand `P_e = X₀ ∘ (G₂ ∘ B₁)` via `genInvPair_self.symm`, `genInvPair_pull_left`, `genInvPair_pull_right`!
  have hPe_expand : GenInvTNEq (cycleInc n) Prem P_e
      (pathJoin (cycFin_ne_of_mod off h0x₁) (cycFin_ne_of_mod off hx₁e) X₀
        (pathJoin (cycFin_ne_of_mod off hx₁y₁) (cycFin_ne_of_mod off hy₁e) G₂ B₁)) := by
    have hSpX := longPath_split (Prem := Prem) (by omega) off cs 0 x₁ e (by omega) (by omega) h0e h0x₁.symm hx₁e
    have hSpY := longPath_split (Prem := Prem) (by omega) off cs 0 y₁ e (by omega) (by omega) h0e h0y₁.symm hy₁e
    refine (genInvPair_self (Prem := Prem) (cycFin_ne_of_mod off h0e) P_e).symm.trans ?_
    refine (genInvPair_congr _ _ _ _ hSpX (.refl _) hSpY).trans ?_
    refine (genInvPair_pull_left (Prem := Prem)
      (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off hx₁e)
      (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off hx₁e)
      (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off h0e)
      (cycFin_ne_of_mod off h0x₁) X₀ X₁ P_e (pathJoin (cycFin_ne_of_mod off h0y₁) (cycFin_ne_of_mod off hy₁e) Y₀ B₁)).trans ?_
    exact pathJoin_congr _ _ (.refl X₀)
      (genInvPair_pull_right (Prem := Prem)
        (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off hx₁e)
        (cycFin_ne_of_mod off h0y₁) (cycFin_ne_of_mod off hx₁y₁)
        (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off hx₁e)
        (cycFin_ne_of_mod off hy₁e) X₁ P_e Y₀ B₁)
  -- Step 2: Reassociate `X₀ ∘ (G₂ ∘ B₁)` to `(X₀ ∘ G₂) ∘ B₁` and pull `B₁` then `G₂` OUT of the outer right flank!
  have hAssocPe := pathJoin_assoc (Prem := Prem)
    (cycFin_ne_of_mod off h0x₁) (cycFin_ne_of_mod off h0y₁)
    (cycFin_ne_of_mod off hx₁y₁) (cycFin_ne_of_mod off hx₁e)
    (cycFin_ne_of_mod off hy₁e) X₀ G₂ B₁
  set G_out := genInvPair (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off he1_ne_d)
    (cycFin_ne_of_mod off h0x₁) (cycFin_ne_of_mod off hx₁p.symm) Suf P_d X₀
  have hCoreOut : GenInvTNEq (cycleInc n) Prem
      (longInvCore (by omega) off d hd_mod cs cs e p hOld)
      (pathJoin (cycFin_ne_of_mod off hy₁p.symm) (cycFin_ne_of_mod off hy₁e)
        (pathJoin (cycFin_ne_of_mod off hx₁p.symm) (cycFin_ne_of_mod off hx₁y₁) G_out G₂) B₁) := by
    unfold longInvCore
    refine (genInvPair_congr _ _ _ _ (.refl Suf) (.refl P_d) (hPe_expand.trans hAssocPe)).trans ?_
    refine (genInvPair_pull_right (Prem := Prem)
      (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off he1_ne_d)
      (cycFin_ne_of_mod off h0y₁) (cycFin_ne_of_mod off hy₁p.symm)
      (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off he_ne_e1.symm)
      (cycFin_ne_of_mod off hy₁e) Suf P_d (pathJoin (cycFin_ne_of_mod off h0x₁) (cycFin_ne_of_mod off hx₁y₁) X₀ G₂) B₁).trans ?_
    exact pathJoin_congr _ _
      (genInvPair_pull_right (Prem := Prem)
        (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off he1_ne_d)
        (cycFin_ne_of_mod off h0x₁) (cycFin_ne_of_mod off hx₁p.symm)
        (cycFin_ne_of_mod off h0y₁) (cycFin_ne_of_mod off hy₁p.symm)
        (cycFin_ne_of_mod off hx₁y₁) Suf P_d X₀ G₂)
      (.refl B₁)
  -- Step 3: Shift `B₁` onto `[e, p]` to get `[y₁, p]`, then shift `[y₁, p]` onto `G_out` to get `G₁ = twoInvLeft`!
  have hY1p := (longPath_split (Prem := Prem) (by omega) off cs y₁ e p (by omega) (by omega) hy₁p hy₁e.symm he_ne_e1).symm
  have hPushLeft := (genInvPair_pull_left (Prem := Prem)
    (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off he1_ne_d)
    (cycFin_ne_of_mod off h0x₁) (cycFin_ne_of_mod off hx₁p.symm)
    (cycFin_ne_of_mod off hy₁d) (cycFin_ne_of_mod off hx₁y₁.symm)
    (cycFin_ne_of_mod off hy₁p)
    (longPath (by omega) off cs y₁ p (by omega) hy₁p) Suf P_d X₀).symm
  have hSpY1 := (longPath_split (Prem := Prem) (by omega) off cs y₁ p (n + d) (by omega) (by omega)
    (by rw [Nat.add_mod_left]; exact hy₁d) hy₁p.symm (by rw [Nat.add_mod_left]; exact he1_ne_d)).symm
  have hFlankY1 : GenInvTNEq (cycleInc n) Prem
      (pathJoin (cycFin_ne_of_mod off hy₁p) (cycFin_ne_of_mod off he1_ne_d)
        (longPath (by omega) off cs y₁ p (by omega) hy₁p) Suf)
      (.cast (by rw [show n + d = d + n by omega, cycFin_add_n'])
        (longPath (by omega) off cs y₁ (n + d) (by omega) (by rw [Nat.add_mod_left]; exact hy₁d))) := by
    have hEq := GenInvTNEq.cast_congr (by rw [show n + d = d + n by omega, cycFin_add_n']) hSpY1
    unfold pathJoin at hEq ⊢
    unfold Suf
    exact (((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_cast_right _ _ _))).trans
      (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans
      ((GenInvTNEq.cast_cast _ _ _).symm.trans hEq)
  have hG1 : GenInvTNEq (cycleInc n) Prem
      (pathJoin (cycFin_ne_of_mod off hy₁p) (cycFin_ne_of_mod off hx₁p.symm)
        (longPath (by omega) off cs y₁ p (by omega) hy₁p) G_out)
      (twoInvLeft (by omega) off d hd_mod b x₁ y₁ hTwo) :=
    hPushLeft.trans (genInvPair_congr _ _ _ _ hFlankY1 (.refl _) (.refl _))
  unfold longInvState twoInvState
  refine (pairTrace_congr (.refl _) (.cast_congr (Finset.pair_comm _ _) hCoreOut)).trans ?_
  refine (pairTrace_comm _ _).trans ?_
  refine (pairTrace_swap_legs _ _).symm.trans ?_
  refine (pairTrace_congr ((GenInvTNEq.cast_cast _ _ _).trans (.cast_rfl _)) (.refl _)).trans ?_
  refine (pairTrace_shift (Prem := Prem)
    (cycFin_ne_of_mod off hy₁p.symm)
    (cycFin_ne_of_mod off hy₁e)
    (cycFin_ne_of_mod off he_ne_e1.symm)
    (pathJoin (cycFin_ne_of_mod off hx₁p.symm) (cycFin_ne_of_mod off hx₁y₁) G_out G₂)
    B₁ (longPath (by omega) off cs e p (by omega) he_ne_e1)).trans ?_
  refine (pairTrace_congr (.refl _) hY1p).trans ?_
  refine (pairTrace_swap_legs _ _).symm.trans ?_
  refine (pairTrace_congr ((GenInvTNEq.cast_cast _ _ _).trans (.cast_rfl _)) (.refl _)).trans ?_
  refine (pairTrace_comm _ _).trans ?_
  refine (pairTrace_shift (Prem := Prem)
    (cycFin_ne_of_mod off hy₁p)
    (cycFin_ne_of_mod off hx₁p.symm)
    (cycFin_ne_of_mod off hx₁y₁.symm)
    (longPath (by omega) off cs y₁ p (by omega) hy₁p)
    G_out G₂).symm.trans ?_
  exact pairTrace_congr hG1 (.refl _)

/-- **Insertion 2 (`newInv_eq_twoInv`, `15a.md` §4):**
Starting from `H_e(e % n, n + d)`, insert `P_d J_d P_d` in the exterior `[n, n + d]` and route into `D_{d, e}(x₂, y₂)`. -/
private lemma newInv_eq_twoInv {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (d : ℕ) (hd_ge : n - 1 ≤ d) (hd_mod : d % n ≠ 0) (b : Bool) :
    let e := nextNonMult n d
    have he := nextNonMult_props hn hd_ge hd_mod
    ∃ (hNew : IsLegalLongCut n e (e % n) (n + d)) (x₂ y₂ : ℕ) (hTwo : IsLegalTwoCut n d x₂ y₂),
      GenInvTNEq (cycleInc n) Prem
        (longInvState (by omega) off e he.2.2.2.2.1 (fun _ => b) (fun _ => b) (e % n) (n + d) hNew)
        (twoInvState hn off d hd_ge hd_mod b x₂ y₂ hTwo) := by
  intro e he
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd_mod (by simp [h]))
  have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
  have h0e : 0 % n ≠ e % n := by simpa [Nat.zero_mod] using he.2.2.2.2.1.symm
  set q₂ := e % n
  have hq₂_pos : 0 < q₂ := Nat.pos_of_ne_zero he.2.2.2.2.1
  have hq₂_lt : q₂ < n := Nat.mod_lt e (by omega)
  have hq₂_mod : q₂ % n = e % n := Nat.mod_eq_of_lt hq₂_lt
  set N := n + d
  have hN_mod : N % n = d % n := Nat.add_mod_left n d
  have hNew : IsLegalLongCut n e q₂ N :=
    ⟨hq₂_pos, by omega, by omega, by rw [hq₂_mod]; exact he.2.2.2.2.1,
     by rw [hN_mod]; exact he.2.2.2.2.2.symm, by rw [hq₂_mod, hN_mod]; exact he.2.2.2.2.2⟩
  -- Pick two distinct nonzero residues `r_x, r_y ∈ [1, n - 1]` avoiding `{d % n, e % n}`!
  rcases exists_nonzero_avoid3 hn d e 0 with ⟨rx, hrx1, hrxn, hrxd, hrxe, _⟩
  rcases exists_nonzero_avoid3 hn d e rx with ⟨ry, hry1, hryn, hryd, hrye, hryx⟩
  have hrx_lt_d : rx < d := by
    by_cases hdn : n ≤ d
    · omega
    · have hd1 : d = n - 1 := by omega
      have hne : rx ≠ n - 1 := by
        intro h; apply hrxd; rw [Nat.mod_eq_of_lt hrxn, hd1, Nat.mod_eq_of_lt (by omega), h]
      omega
  have hry_lt_d : ry < d := by
    by_cases hdn : n ≤ d
    · omega
    · have hd1 : d = n - 1 := by omega
      have hne : ry ≠ n - 1 := by
        intro h; apply hryd; rw [Nat.mod_eq_of_lt hryn, hd1, Nat.mod_eq_of_lt (by omega), h]
      omega
  set x₂ := rx
  set y₂ := n + ry
  have hx₂_mod : x₂ % n = rx % n := rfl
  have hy₂_mod : y₂ % n = ry % n := Nat.add_mod_left n ry
  have h0x₂ : 0 % n ≠ x₂ % n := by rw [Nat.zero_mod, Nat.mod_eq_of_lt hrxn]; omega
  have h0y₂ : 0 % n ≠ y₂ % n := by rw [Nat.zero_mod, hy₂_mod, Nat.mod_eq_of_lt hryn]; omega
  have hx₂d : x₂ % n ≠ d % n := hrxd
  have hx₂e : x₂ % n ≠ e % n := hrxe
  have hy₂d : y₂ % n ≠ d % n := by rw [hy₂_mod]; exact hryd
  have hy₂e : y₂ % n ≠ e % n := by rw [hy₂_mod]; exact hrye
  have hx₂y₂ : x₂ % n ≠ y₂ % n := by rw [hy₂_mod]; exact hryx.symm
  have hTwo : IsLegalTwoCut n d x₂ y₂ :=
    ⟨by omega, by omega, by omega, by omega,
     h0x₂.symm, hx₂e, h0y₂.symm, hy₂d, hx₂y₂⟩
  refine ⟨hNew, x₂, y₂, hTwo, ?_⟩
  set cs : ℕ → Bool := fun _ => b
  set P_d := longPath (by omega) off cs 0 d hd_pos h0d
  set P_e := longPath (by omega) off cs 0 e (by omega) h0e
  set X₀ := longPath (by omega) off cs 0 x₂ (by omega) h0x₂
  set B_d := longPath (by omega) off cs x₂ d (by omega) hx₂d
  set A_n := longPath (by omega) off cs n y₂ (by omega) (by rw [Nat.mod_self]; exact h0y₂)
  set Y₁_raw := longPath (by omega) off cs y₂ N (by omega) (by rw [hN_mod]; exact hy₂d)
  set G₁ := twoInvLeft (by omega) off d hd_mod b x₂ y₂ hTwo
  -- Step 1: Split exterior `[q₂, N]` at `n`, expand `[n, N] = P_d = A_n ∘ (G₁ ∘ B_d)`!
  have hExtSp := longPath_split (Prem := Prem) (by omega) off cs q₂ n N hq₂_lt (by omega)
    hNew.2.2.2.2.2 (by rw [Nat.mod_self, hq₂_mod]; exact he.2.2.2.2.1.symm) (by rw [Nat.mod_self, hN_mod]; exact h0d)
  have hShiftPd : GenInvTNEq (cycleInc n) Prem
      (.cast (by
        rw [show cycFin off n = cycFin off 0 from by simpa using cycFin_add_n' off 0,
            show N = d + n by omega, cycFin_add_n'])
        (longPath (by omega) off cs n N (by omega) (by rw [Nat.mod_self, hN_mod]; exact h0d)))
      P_d := by
    have hB := longPath_congr_bounds (Prem := Prem) (by omega) off cs
      (show n = 0 + n by omega) (show N = d + n by omega)
      (by omega) (by rw [Nat.mod_self, hN_mod]; exact h0d)
      (by omega) (by simpa [Nat.add_mod_right] using h0d)
    exact ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ hB)).trans (.cast_cast _ _ _)).trans
      (longPath_shift_n (by omega) off b 0 d hd_pos h0d)
  -- Express `P_d = cast A_n ∘ (G₁ ∘ B_d)` via `genInvPair_self.symm`, `genInvPair_pull_left`, `genInvPair_pull_right`!
  have hPd_left_sp : GenInvTNEq (cycleInc n) Prem P_d
      (pathJoin (cycFin_ne_of_mod off h0y₂) (cycFin_ne_of_mod off hy₂d)
        (.cast (by rw [show cycFin off n = cycFin off 0 from by simpa using cycFin_add_n' off 0]) A_n)
        (.cast (by rw [show N = d + n by omega, cycFin_add_n']) Y₁_raw)) := by
    have hSp := longPath_split (Prem := Prem) (by omega) off cs n y₂ N (by omega) (by omega)
      (by rw [Nat.mod_self, hN_mod]; exact h0d) (by rw [Nat.mod_self]; exact h0y₂.symm)
      (by rw [hN_mod]; exact hy₂d)
    refine (hShiftPd.symm.trans (GenInvTNEq.cast_congr _ hSp)).trans ?_
    unfold pathJoin
    exact (GenInvTNEq.cast_cast _ _ _).trans
      (((GenInvTNEq.cast_congr _ (.sumOut_congr _
        ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))))).trans
        ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.cast_cast _ _ _)).trans
          (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))).symm)
  have hPd_right_sp := longPath_split (Prem := Prem) (by omega) off cs 0 x₂ d (by omega) hrx_lt_d h0d h0x₂.symm hx₂d
  have hPd_expand : GenInvTNEq (cycleInc n) Prem P_d
      (pathJoin (cycFin_ne_of_mod off h0y₂) (cycFin_ne_of_mod off hy₂d)
        (.cast (by rw [show cycFin off n = cycFin off 0 from by simpa using cycFin_add_n' off 0]) A_n)
        (pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d)) := by
    refine (genInvPair_self (Prem := Prem) (cycFin_ne_of_mod off h0d) P_d).symm.trans ?_
    refine (genInvPair_congr _ _ _ _ hPd_left_sp (.refl P_d) hPd_right_sp).trans ?_
    refine (genInvPair_pull_left (Prem := Prem)
      (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off hy₂d)
      (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off hy₂d)
      (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off h0d)
      (cycFin_ne_of_mod off h0y₂)
      (.cast (by rw [show cycFin off n = cycFin off 0 from by simpa using cycFin_add_n' off 0]) A_n)
      (.cast (by rw [show N = d + n by omega, cycFin_add_n']) Y₁_raw)
      P_d (pathJoin (cycFin_ne_of_mod off h0x₂) (cycFin_ne_of_mod off hx₂d) X₀ B_d)).trans ?_
    exact pathJoin_congr _ _ (.refl _)
      (genInvPair_pull_right (Prem := Prem)
        (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off hy₂d)
        (cycFin_ne_of_mod off h0x₂) (cycFin_ne_of_mod off hx₂y₂.symm)
        (cycFin_ne_of_mod off h0d) (cycFin_ne_of_mod off hy₂d)
        (cycFin_ne_of_mod off hx₂d)
        (.cast (by rw [show N = d + n by omega, cycFin_add_n']) Y₁_raw)
        P_d X₀ B_d)
  -- Lift back to `[n, N]` endpoints `{cycFin off n, cycFin off N}` and combine `[q₂, n] ∘ A_n = [q₂, y₂]`!
  have hExtExpanded : GenInvTNEq (cycleInc n) Prem
      (longPath (by omega) off cs q₂ N (by omega) hNew.2.2.2.2.2)
      (pathJoin (cycFin_ne_of_mod off (by rw [hq₂_mod]; exact hy₂e.symm))
        (cycFin_ne_of_mod off (by rw [hN_mod]; exact hy₂d))
        (longPath (by omega) off cs q₂ y₂ (by omega) (by rw [hq₂_mod]; exact hy₂e.symm))
        (.cast (by rw [show N = d + n by omega, cycFin_add_n'])
          (pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d))) := by
    have hN_eq : GenInvTNEq (cycleInc n) Prem
        (longPath (by omega) off cs n N (by omega) (by rw [Nat.mod_self, hN_mod]; exact h0d))
        (pathJoin (cycFin_ne_of_mod off (by rw [Nat.mod_self]; exact h0y₂))
          (cycFin_ne_of_mod off (by rw [hN_mod]; exact hy₂d))
          A_n
          (.cast (by rw [show N = d + n by omega, cycFin_add_n'])
            (pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d))) := by
      refine ((GenInvTNEq.cast_move_right _ hShiftPd).trans (.cast_congr _ hPd_expand)).trans ?_
      let inner := pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d
      change GenInvTNEq (cycleInc n) Prem
        (.cast _ (pathJoin (cycFin_ne_of_mod off h0y₂) (cycFin_ne_of_mod off hy₂d)
          (.cast (by rw [show cycFin off n = cycFin off 0 from by simpa using cycFin_add_n' off 0]) A_n) inner))
        (pathJoin (cycFin_ne_of_mod off (by rw [Nat.mod_self]; exact h0y₂))
          (cycFin_ne_of_mod off (by rw [hN_mod]; exact hy₂d))
          A_n (.cast (by rw [show N = d + n by omega, cycFin_add_n']) inner))
      unfold pathJoin
      refine (GenInvTNEq.cast_cast _ _ _).trans ?_
      refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.mul_cast_left _ A_n inner)).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
      exact ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.mul_cast_right _ A_n inner)).trans
        (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).symm
    have hq2_ne_n : cycFin off q₂ ≠ cycFin off n :=
      cycFin_ne_of_mod off (by rw [Nat.mod_self, hq₂_mod]; exact he.2.2.2.2.1)
    have hq2_ne_y2 : cycFin off q₂ ≠ cycFin off y₂ :=
      cycFin_ne_of_mod off (by rw [hq₂_mod]; exact hy₂e.symm)
    have hn_ne_y2 : cycFin off n ≠ cycFin off y₂ :=
      cycFin_ne_of_mod off (by rw [Nat.mod_self]; exact h0y₂)
    have hn_ne_N : cycFin off n ≠ cycFin off N :=
      cycFin_ne_of_mod off (by rw [Nat.mod_self, hN_mod]; exact h0d)
    have hy2_ne_N : cycFin off y₂ ≠ cycFin off N :=
      cycFin_ne_of_mod off (by rw [hN_mod]; exact hy₂d)
    have hQ2y2 := (longPath_split (Prem := Prem) (by omega) off cs q₂ n y₂ hq₂_lt (by omega)
      (by rw [hq₂_mod]; exact hy₂e.symm)
      (by rw [Nat.mod_self, hq₂_mod]; exact he.2.2.2.2.1.symm)
      (by rw [Nat.mod_self]; exact h0y₂)).symm
    refine hExtSp.trans ?_
    refine (pathJoin_congr _ _ (.refl _) hN_eq).trans ?_
    refine (pathJoin_assoc hq2_ne_n hq2_ne_y2 hn_ne_y2 hn_ne_N hy2_ne_N _ _ _).trans ?_
    exact pathJoin_congr _ _ hQ2y2 (.refl _)
  -- Step 2: Now in `H_e(q₂, N)`, shift `[q₂, y₂]` onto the right flank (`[0, q₂] ∘ [q₂, y₂] = [0, y₂] = Y₀`)
  -- and shift `B_d` onto the left flank (`B_d ∘ [d, e] = [x₂, e] = X₁`)!
  set Y_q₂ := longPath (by omega) off cs q₂ y₂ (by omega) (by rw [hq₂_mod]; exact hy₂e.symm)
  set coreE := longInvCore (by omega) off e he.2.2.2.2.1 cs cs q₂ N hNew
  -- Push `Y_q₂` into `coreE`'s right flank `[0, q₂]` -> `Y₀ = [0, y₂]`!
  set SufE : TNExpr (cycleInc n) {cycFin off d, cycFin off e} :=
    .cast (by rw [show n + e = e + n by omega, show N = d + n by omega, cycFin_add_n', cycFin_add_n'])
      (longPath (by omega) off cs N (n + e) (by omega) (by rw [hN_mod, Nat.add_mod_left]; exact he.2.2.2.2.2.symm))
  have hSufE_eq : GenInvTNEq (cycleInc n) Prem SufE
      (longPath (by omega) off cs d e he.1 he.2.2.2.2.2.symm) := by
    have hB := longPath_congr_bounds (Prem := Prem) (by omega) off cs
      (show N = d + n by omega) (show n + e = e + n by omega)
      (by omega) (by rw [hN_mod, Nat.add_mod_left]; exact he.2.2.2.2.2.symm)
      (by omega) (by simpa [Nat.add_mod_right] using he.2.2.2.2.2.symm)
    exact ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ hB)).trans (.cast_cast _ _ _)).trans
      (longPath_shift_n (by omega) off b d e he.1 he.2.2.2.2.2.symm)
  set G_mid := genInvPair (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off he.2.2.2.2.2.symm)
    (cycFin_ne_of_mod off h0y₂) (cycFin_ne_of_mod off hy₂d.symm)
    (longPath (by omega) off cs d e he.1 he.2.2.2.2.2.symm) P_e
    (longPath (by omega) off cs 0 y₂ (by omega) h0y₂)
  have hPushRight : GenInvTNEq (cycleInc n) Prem
      (pathJoin (cycFin_ne_of_mod off hNew.2.2.2.2.2.symm)
        (cycFin_ne_of_mod off (by rw [hq₂_mod]; exact hy₂e.symm)) coreE Y_q₂)
      (.cast (by rw [show N = d + n by omega, cycFin_add_n']) G_mid) := by
    have hY0 := (longPath_split (Prem := Prem) (by omega) off cs 0 q₂ y₂ hq₂_pos (by omega)
      h0y₂ (by rw [Nat.zero_mod, hq₂_mod]; exact he.2.2.2.2.1) (by rw [hq₂_mod]; exact hy₂e.symm)).symm
    -- Replace `cycFin off N` by `cycFin off d` on the left flank via `subst`-helper!
    have hSubstN : ∀ (w : Fin n) (hw : w = cycFin off d)
        (hwe : w ≠ cycFin off e) (hwy : w ≠ cycFin off y₂)
        (eL : TNExpr (cycleInc n) {w, cycFin off e})
        (hL : GenInvTNEq (cycleInc n) Prem (.cast (by rw [hw]) eL) (longPath (by omega) off cs d e he.1 he.2.2.2.2.2.symm)),
        GenInvTNEq (cycleInc n) Prem
          (genInvPair (cycFin_ne_of_mod off h0e) hwe (cycFin_ne_of_mod off h0y₂) hwy
            eL P_e (longPath (by omega) off cs 0 y₂ (by omega) h0y₂))
          (.cast (by rw [hw]) G_mid) := by
      intro w hw hwe hwy eL hL; subst hw
      have hL' : GenInvTNEq (cycleInc n) Prem eL (longPath (by omega) off cs d e he.1 he.2.2.2.2.2.symm) :=
        (GenInvTNEq.cast_rfl eL).symm.trans hL
      exact (genInvPair_congr _ _ _ _ hL' (.refl _) (.refl _)).trans (GenInvTNEq.cast_rfl _).symm
    refine (genInvPair_pull_right (Prem := Prem)
      (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off hNew.2.2.2.2.1)
      (cycFin_ne_of_mod off (by simpa [Nat.zero_mod] using hNew.2.2.2.1.symm))
      (cycFin_ne_of_mod off hNew.2.2.2.2.2.symm)
      (cycFin_ne_of_mod off h0y₂)
      (cycFin_ne_of_mod off (by rw [hN_mod]; exact hy₂d.symm))
      (cycFin_ne_of_mod off (by rw [hq₂_mod]; exact hy₂e.symm))
      (.cast (by rw [show n + e = e + n by omega, cycFin_add_n'])
        (longPath (by omega) off cs N (n + e) (by omega) (by rw [hN_mod, Nat.add_mod_left]; exact he.2.2.2.2.2.symm)))
      P_e (longPath (by omega) off cs 0 q₂ hq₂_pos (by simpa [Nat.zero_mod] using hNew.2.2.2.1.symm)) Y_q₂).symm.trans ?_
    refine (genInvPair_congr _ _ _ _ (.refl _) (.refl _) hY0).trans ?_
    exact hSubstN (cycFin off N) (by rw [show N = d + n by omega, cycFin_add_n'])
      (cycFin_ne_of_mod off hNew.2.2.2.2.1)
      (cycFin_ne_of_mod off (by rw [hN_mod]; exact hy₂d.symm)) _
      ((GenInvTNEq.cast_cast _ _ _).trans hSufE_eq)
  -- Now we have `Tr(G_mid * (G₁ ∘ B_d))`! Strip the `N → d` cast and shift `B_d` onto `G_mid`!
  have r3 : GenInvTNEq (cycleInc n) Prem
      (pairTrace (a := cycFin off N) (b := cycFin off y₂)
        (.cast (by rw [show N = d + n by omega, cycFin_add_n']) G_mid)
        (.cast (Finset.pair_comm (cycFin off y₂) (cycFin off N))
          (.cast (by rw [show N = d + n by omega, cycFin_add_n'])
            (pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d))))
      (pairTrace
        (pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d)
        (.cast (Finset.pair_comm _ _) G_mid)) := by
    have hSub : ∀ (w : Fin n) (hw : w = cycFin off d),
        GenInvTNEq (cycleInc n) Prem
          (pairTrace (a := w) (b := cycFin off y₂)
            (.cast (by rw [hw]) G_mid)
            (.cast (Finset.pair_comm (cycFin off y₂) w)
              (.cast (by rw [hw]) (pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d))))
          (pairTrace
            (pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d)
            (.cast (Finset.pair_comm _ _) G_mid)) := by
      intro w hw; subst hw
      refine (pairTrace_congr (GenInvTNEq.cast_rfl G_mid)
        (.cast_congr (Finset.pair_comm _ _) (GenInvTNEq.cast_rfl _))).trans ?_
      refine (pairTrace_swap_legs _ _).symm.trans ?_
      exact (pairTrace_congr (.refl _) ((GenInvTNEq.cast_cast _ _ _).trans (.cast_rfl _))).trans (pairTrace_comm _ _)
    exact hSub (cycFin off N) (by rw [show N = d + n by omega, cycFin_add_n'])
  -- Push `B_d` INTO `G_mid`'s left flank `[d, e]` -> `X₁ = [x₂, e]`!
  have hPushLeft := (genInvPair_pull_left (Prem := Prem)
    (cycFin_ne_of_mod off h0e) (cycFin_ne_of_mod off he.2.2.2.2.2.symm)
    (cycFin_ne_of_mod off h0y₂) (cycFin_ne_of_mod off hy₂d.symm)
    (cycFin_ne_of_mod off hx₂e) (cycFin_ne_of_mod off hx₂y₂)
    (cycFin_ne_of_mod off hx₂d)
    B_d (longPath (by omega) off cs d e he.1 he.2.2.2.2.2.symm)
    P_e (longPath (by omega) off cs 0 y₂ (by omega) h0y₂)).symm
  have hX1 := (longPath_split (Prem := Prem) (by omega) off cs x₂ d e hrx_lt_d he.1 hx₂e hx₂d.symm he.2.2.2.2.2.symm).symm
  have hG2 : GenInvTNEq (cycleInc n) Prem
      (pathJoin (cycFin_ne_of_mod off hx₂d) (cycFin_ne_of_mod off hy₂d.symm) B_d G_mid)
      (twoInvRight hn off d hd_ge hd_mod b x₂ y₂ hTwo) :=
    hPushLeft.trans (genInvPair_congr _ _ _ _ hX1 (.refl _) (.refl _))
  unfold longInvState twoInvState
  refine (pairTrace_congr hExtExpanded (.refl _)).trans ?_
  refine (pairTrace_comm _ _).trans ?_
  refine (pairTrace_shift (Prem := Prem)
    (cycFin_ne_of_mod off hNew.2.2.2.2.2.symm)
    (cycFin_ne_of_mod off (by rw [hq₂_mod]; exact hy₂e.symm))
    (cycFin_ne_of_mod off (by rw [hN_mod]; exact hy₂d.symm))
    coreE Y_q₂
    (.cast (by rw [show N = d + n by omega, cycFin_add_n'])
      (pathJoin (cycFin_ne_of_mod off hx₂y₂.symm) (cycFin_ne_of_mod off hx₂d) G₁ B_d))).symm.trans ?_
  refine (pairTrace_congr hPushRight (.refl _)).trans ?_
  refine r3.trans ?_
  refine (pairTrace_shift (Prem := Prem)
    (cycFin_ne_of_mod off hx₂y₂.symm)
    (cycFin_ne_of_mod off hx₂d)
    (cycFin_ne_of_mod off hy₂d)
    G₁ B_d G_mid).trans ?_
  refine (pairTrace_congr (.refl _) hG2).trans ?_
  refine (pairTrace_swap_legs _ _).symm.trans ?_
  exact pairTrace_congr ((GenInvTNEq.cast_cast _ _ _).trans (.cast_rfl _)) (.refl _)

/-- **Arbitrary-Length Rectangular Telescope (`longInvState_telescope`, `15a.md` §4):**
For EVERY `n ≥ 5`, EVERY `d ≥ n - 1` with `d % n ≠ 0`, and EVERY legal cut `(q, p)`,
`fullExpr (cycleInc n) b = longInvState ... d ... (fun _ => b) (fun _ => b) q p hCut`! -/
private lemma longInvState_telescope {n : ℕ} [NeZero n]
    {Prem : Finset (Finset (Fin n) × Finset (Fin n))}
    (hn : 5 ≤ n) (off : Fin n) (b : Bool) :
    ∀ (d : ℕ), n - 1 ≤ d → ∀ (hd_mod : d % n ≠ 0)
      (q p : ℕ) (hCut : IsLegalLongCut n d q p),
      GenInvTNEq (cycleInc n) Prem
        (fullExpr (cycleInc n) b)
        (longInvState (by omega) off d hd_mod (fun _ => b) (fun _ => b) q p hCut) := by
  -- Strong induction on `k = d - (n - 1)`!
  suffices hInd : ∀ (k : ℕ) (d : ℕ), d - (n - 1) ≤ k → n - 1 ≤ d → ∀ (hd_mod : d % n ≠ 0)
      (q p : ℕ) (hCut : IsLegalLongCut n d q p),
      GenInvTNEq (cycleInc n) Prem
        (fullExpr (cycleInc n) b)
        (longInvState (by omega) off d hd_mod (fun _ => b) (fun _ => b) q p hCut) by
    intro d hd_ge hd_mod q p hCut
    exact hInd (d - (n - 1)) d le_rfl hd_ge hd_mod q p hCut
  intro k; induction k with
  | zero =>
    intro d hk hd_ge hd_mod q p hCut
    have hd_eq : d = n - 1 := by omega
    subst hd_eq
    have hInit := longInvState_init_eq_fullExpr (Prem := Prem) (by omega : 3 ≤ n) off b
    exact hInit.symm.trans (longInvState_connected hn off (n - 1) le_rfl hd_mod (fun _ => b) (fun _ => b) _ hCut)
  | succ k ih =>
    intro d hk hd_ge hd_mod q p hCut
    by_cases hle : d - (n - 1) ≤ k
    · exact ih d hle hd_ge hd_mod q p hCut
    · -- `d - (n - 1) = k + 1 ≥ 1`, so `d ≥ n`. Find predecessor `d₀ < d` with `nextNonMult n d₀ = d`!
      have hd_ge_n : n ≤ d := by omega
      have hPrev : ∃ d₀, n - 1 ≤ d₀ ∧ d₀ % n ≠ 0 ∧ d₀ - (n - 1) ≤ k ∧ nextNonMult n d₀ = d := by
        by_cases hm1 : (d - 1) % n = 0
        · -- `d - 1` is a multiple of `n`, so `d₀ = d - 2` satisfies `(d₀ + 1) % n = 0` and `nextNonMult n d₀ = d`!
          have hd_ge_n1 : n + 1 ≤ d := by
            have hd1_pos : 0 < d - 1 := by omega
            have hdvd : n ∣ d - 1 := Nat.dvd_of_mod_eq_zero hm1
            have := Nat.le_of_dvd hd1_pos hdvd; omega
          have hd0_mod : (d - 2) % n ≠ 0 := by
            intro h0
            have h1 : n ∣ d - 1 := Nat.dvd_of_mod_eq_zero hm1
            have h2 : n ∣ d - 2 := Nat.dvd_of_mod_eq_zero h0
            have h3 : n ∣ (d - 1) - (d - 2) := Nat.dvd_sub h1 h2
            have h4 : n ∣ 1 := by simpa [show (d - 1) - (d - 2) = 1 by omega] using h3
            have := Nat.le_of_dvd (by omega) h4; omega
          refine ⟨d - 2, by omega, hd0_mod, by omega, ?_⟩
          unfold nextNonMult
          rw [show d - 2 + 1 = d - 1 by omega, ite_eq_left hm1]; omega
        · refine ⟨d - 1, by omega, hm1, by omega, ?_⟩
          unfold nextNonMult
          rw [show d - 1 + 1 = d by omega, ite_eq_right hd_mod]
      rcases hPrev with ⟨d₀, hd₀_ge, hd₀_mod, hd₀_k, hd₀_next⟩
      rcases oldInv_eq_twoInv (Prem := Prem) hn off d₀ hd₀_ge hd₀_mod b with ⟨hOld, x₁, y₁, hTwo1, sOld⟩
      rcases newInv_eq_twoInv (Prem := Prem) hn off d₀ hd₀_ge hd₀_mod b with ⟨hNew, x₂, y₂, hTwo2, sNew⟩
      have sTwo := twoInvState_connected (Prem := Prem) hn off d₀ hd₀_ge hd₀_mod b hTwo1 hTwo2
      have sPrev := ih d₀ hd₀_k hd₀_ge hd₀_mod (nextNonMult n d₀) (nextNonMult n d₀ + 1) hOld
      have sStep := sPrev.trans (sOld.trans (sTwo.trans sNew.symm))
      -- Transport `nextNonMult n d₀ = d` into `hCut` via `longInvState_connected`:
      have hStepD : ∀ (e : ℕ) (he : e = d) (he_mod : e % n ≠ 0) (hN : IsLegalLongCut n e (e % n) (n + d₀)),
          GenInvTNEq (cycleInc n) Prem (fullExpr (cycleInc n) b)
            (longInvState (by omega) off e he_mod (fun _ => b) (fun _ => b) (e % n) (n + d₀) hN) →
          GenInvTNEq (cycleInc n) Prem (fullExpr (cycleInc n) b)
            (longInvState (by omega) off d hd_mod (fun _ => b) (fun _ => b) q p hCut) := by
        intro e he he_mod hN hs; subst he
        exact hs.trans (longInvState_connected hn off e hd_ge hd_mod (fun _ => b) (fun _ => b) hN hCut)
      exact hStepD (nextNonMult n d₀) hd₀_next (nextNonMult_props hn hd₀_ge hd₀_mod).2.2.2.2.1 hNew sStep

/-! ### 1f. Periodic Walk Record Intervals & Complete Unit-Winding Cycle Compilation (`15a.md` §5) -/

private lemma finInt_add' (m : ℕ) [NeZero m] (a b : ℤ) :
    finInt m (a + b) = finInt m a + finInt m b := by
  have hPosNeg : ∀ x y : ℕ, finInt m ((x : ℤ) + -(y : ℤ)) = finNat m x + -finNat m y := by
    intro x y
    by_cases h : y ≤ x
    · rw [show (x : ℤ) + -(y : ℤ) = ((x - y : ℕ) : ℤ) by omega, finInt_natCast]
      exact eq_add_neg_iff_add_eq.mpr (by rw [← finNat_add, Nat.sub_add_cancel h])
    · rw [show (x : ℤ) + -(y : ℤ) = -((y - x : ℕ) : ℤ) by omega, finInt_neg_natCast]
      have h1 : finNat m x + finNat m (y - x) = finNat m y := by
        rw [← finNat_add, Nat.add_sub_cancel' (by omega)]
      have h2 := congrArg (fun z => z + (-finNat m (y - x)) + (-finNat m y)) h1
      simpa [add_assoc, add_comm, add_left_comm] using h2.symm
  rcases Int.eq_nat_or_neg a with ⟨x, rfl | rfl⟩ <;> rcases Int.eq_nat_or_neg b with ⟨y, rfl | rfl⟩
  · rw [← Nat.cast_add, finInt_natCast, finInt_natCast, finInt_natCast, finNat_add]
  · rw [finInt_natCast, finInt_neg_natCast]; exact hPosNeg x y
  · rw [finInt_neg_natCast, finInt_natCast, add_comm (-(x : ℤ)), add_comm (-finNat m x)]; exact hPosNeg y x
  · rw [← neg_add, ← Nat.cast_add, finInt_neg_natCast, finInt_neg_natCast, finInt_neg_natCast,
        finNat_add, neg_add]

/-- Convert any closed winding-1 `ArcWalk arcs u u 1` into a `PeriodicArcLift arcs 1`. -/
private lemma hasUnitWindingComp_to_periodicLift {n : ℕ} [NeZero n]
    (arcs : Finset (OpenArc n)) (hUnit : HasUnitWindingComp arcs) :
    ∃ _walk : PeriodicArcLift arcs 1, True := by
  rcases hUnit with ⟨u, hWalk⟩
  rcases TCTheta222AndFigure8ClosedLobes.ArcWalk.toFinArcWalk hWalk with ⟨k, W, h0, hlast, hwind⟩
  have hk_pos : 0 < k := by
    by_contra h0k
    have hk0 : k = 0 := by omega
    subst hk0
    simp [FinArcWalk.winding] at hwind
  have hClosed : W.verts 0 = W.verts (Fin.last k) := h0.trans hlast.symm
  have hSumSlen : (∑ i : Fin k, (W.steps i).slen) = (1 : ℤ) * (n : ℤ) := by
    have hTele : ∀ m : ℕ, (hm : m ≤ k) →
        ((W.verts 0).val : ℤ) + ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), (W.steps t).slen =
          ((W.verts ⟨m, by omega⟩).val : ℤ) +
            (n : ℤ) * ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), (W.steps t).wind := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hSp : ∀ f : Fin k → ℤ,
            (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m + 1), f t) =
              (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), f t) + f ⟨m, by omega⟩ := by
          intro f
          have hS : Finset.univ.filter (fun t : Fin k => t.val < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun t : Fin k => t.val < m)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          rw [hS, Finset.sum_insert (by simp), add_comm]
        rw [hSp, hSp]
        have hPrev := ih (by omega)
        have hBal := (W.steps ⟨m, by omega⟩).balance
        have hSrc := W.src_eq ⟨m, by omega⟩
        have hDst := W.dst_eq ⟨m, by omega⟩
        have hCs : (⟨m, by omega⟩ : Fin k).castSucc = ⟨m, by omega⟩ := rfl
        have hSc : (⟨m, by omega⟩ : Fin k).succ = ⟨m + 1, by omega⟩ := rfl
        rw [hSrc, hDst, hCs, hSc] at hBal
        linarith
    have hAll := hTele k le_rfl
    have hFilt : Finset.univ.filter (fun t : Fin k => t.val < k) = Finset.univ := by ext t; simp
    rw [hFilt] at hAll
    have hLastV : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hLastV, ← hClosed] at hAll
    have hW : (∑ t : Fin k, (W.steps t).wind) = 1 := hwind
    rw [hW] at hAll; linarith
  refine ⟨{
    len := k
    hlen := hk_pos
    base := W.verts 0
    steps := W.steps
    src_zero := W.src_eq ⟨0, hk_pos⟩
    chain := fun i hi => by rw [W.dst_eq ⟨i, by omega⟩, W.src_eq ⟨i + 1, hi⟩]; rfl
    dst_last := by
      rw [W.dst_eq ⟨k - 1, by omega⟩]
      have hL : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by dsimp; omega)
      rw [hL, ← hClosed]
    sum_slen := hSumSlen
  }, trivial⟩

/-- Self-contained helper properties of `PeriodicArcLift` (re-proved cleanly since `#136`'s were `private`). -/
private lemma lift_prefHeight_zero {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) : walk.prefHeight 0 = 0 := by
  simp [PeriodicArcLift.prefHeight]

private lemma lift_prefHeight_succ {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) {r : ℕ} (hr : r < walk.len) :
    walk.prefHeight (r + 1) = walk.prefHeight r + (walk.steps ⟨r, hr⟩).slen := by
  unfold PeriodicArcLift.prefHeight
  have hSet : Finset.univ.filter (fun i : Fin walk.len => i.val < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin walk.len => i.val < r)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hSet, Finset.sum_insert (by simp), add_comm]

private lemma lift_prefHeight_len {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) : walk.prefHeight walk.len = (w : ℤ) * (n : ℤ) := by
  unfold PeriodicArcLift.prefHeight
  have hAll : Finset.univ.filter (fun i : Fin walk.len => i.val < walk.len) = Finset.univ := by ext i; simp
  rw [hAll, walk.sum_slen]

private lemma lift_height_add_mul_len {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (k q : ℤ) :
    walk.liftHeight (k + q * walk.len) = walk.liftHeight k + q * ((w : ℤ) * (n : ℤ)) := by
  have hLpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
  unfold PeriodicArcLift.liftHeight
  rw [Int.add_ediv_of_dvd_right (dvd_mul_left _ _), Int.mul_ediv_cancel _ (ne_of_gt hLpos),
      Int.add_mul_emod_self_right]
  ring

private lemma lift_height_step {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (k : ℤ) :
    let r : ℕ := (k % (walk.len : ℤ)).toNat
    have hr : r < walk.len := by
      have hpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
      have h1 := Int.emod_nonneg k (ne_of_gt hpos)
      have h2 := Int.emod_lt_of_pos k hpos; omega
    walk.liftHeight (k + 1) = walk.liftHeight k + (walk.steps ⟨r, hr⟩).slen := by
  intro r hr
  have hLpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
  have hr_eq : (r : ℤ) = k % (walk.len : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hLpos))
  set q := k / (walk.len : ℤ)
  have hk_eq : k = q * walk.len + r := by have := Int.mul_ediv_add_emod k (walk.len : ℤ); linarith
  by_cases hlast : r + 1 = walk.len
  · have hk1 : k + 1 = (q + 1) * walk.len := by
      have h1 : (r : ℤ) + 1 = walk.len := by exact_mod_cast hlast
      linarith
    have hLH1 : walk.liftHeight (k + 1) = (q + 1) * ((w : ℤ) * (n : ℤ)) := by
      unfold PeriodicArcLift.liftHeight
      rw [hk1, Int.mul_ediv_cancel _ (ne_of_gt hLpos), Int.mul_emod_left, Int.toNat_zero,
          lift_prefHeight_zero, add_zero]
    have hLH0 : walk.liftHeight k = q * ((w : ℤ) * (n : ℤ)) + walk.prefHeight r := rfl
    have hP : walk.prefHeight r + (walk.steps ⟨r, hr⟩).slen = (w : ℤ) * (n : ℤ) := by
      rw [← lift_prefHeight_succ walk hr, hlast, lift_prefHeight_len]
    linarith
  · have hr1_lt : r + 1 < walk.len := by omega
    have hk1 : k + 1 = (r + 1 : ℕ) + q * walk.len := by push_cast; linarith
    have hk1_div : (k + 1) / (walk.len : ℤ) = q := by
      rw [hk1, Int.add_mul_ediv_right _ _ (ne_of_gt hLpos),
          Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr1_lt), zero_add]
    have hk1_mod : (k + 1) % (walk.len : ℤ) = ((r + 1 : ℕ) : ℤ) := by
      rw [hk1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr1_lt)]
    unfold PeriodicArcLift.liftHeight
    rw [hk1_div, hk1_mod, Int.toNat_natCast, lift_prefHeight_succ walk hr]
    ring

private lemma lift_src_eq_base_add {n w : ℕ} [NeZero n] {arcs : Finset (OpenArc n)}
    (walk : PeriodicArcLift arcs w) (k : ℤ) :
    let r : ℕ := (k % (walk.len : ℤ)).toNat
    have hr : r < walk.len := by
      have hpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
      have h1 := Int.emod_nonneg k (ne_of_gt hpos)
      have h2 := Int.emod_lt_of_pos k hpos; omega
    walk.base + finInt n (walk.liftHeight k) = (walk.steps ⟨r, hr⟩).src := by
  intro r hr
  have hStepFin : ∀ (s : ArcStep arcs), s.src + finInt n s.slen = s.dst := by
    intro s
    have hEq := congrArg (finInt n) s.balance
    rw [finInt_add', finInt_add', finInt_self_mul, add_zero, finInt_natCast, finInt_natCast,
        finNat_val_eq, finNat_val_eq] at hEq
    exact hEq
  have hPref : ∀ (t : ℕ) (ht : t < walk.len),
      walk.base + finInt n (walk.prefHeight t) = (walk.steps ⟨t, ht⟩).src := by
    intro t; induction t with
    | zero => intro _; rw [lift_prefHeight_zero, show finInt n 0 = 0 from by simpa using finInt_natCast n 0, add_zero, walk.src_zero]
    | succ t ih =>
      intro ht
      rw [lift_prefHeight_succ walk (by omega), finInt_add', ← add_assoc, ih (by omega),
          hStepFin, walk.chain t ht]
  unfold PeriodicArcLift.liftHeight
  have hMulN : finInt n ((k / (walk.len : ℤ)) * ((w : ℤ) * (n : ℤ))) = 0 := by
    rw [show (k / (walk.len : ℤ)) * ((w : ℤ) * (n : ℤ)) = (n : ℤ) * ((k / (walk.len : ℤ)) * (w : ℤ)) by ring,
        finInt_self_mul]
  rw [finInt_add', hMulN, zero_add]
  exact hPref r hr

/-- **Two Record Intervals (`periodicWalk_twoRecordIntervals`, `15a.md` §5):**
Every winding-1 periodic walk produces a shifted non-negative height sequence `h : ℕ → ℕ`
with `h 0 = 0`, an offset `off : Fin n`, a record time `tStar ≥ walk.len`, and a record height
`d = h tStar` with `6 * n ≤ d`, `d % n ≠ 0`, staying inside `[0, d]` up to `tStar` and inside
`[0, d + n]` up to `tStar + walk.len` (ending at `h (tStar + walk.len) = d + n`), where every
step `h t → h (t + 1)` flips a genuine premise arc in `arcs`! -/
private lemma periodicWalk_twoRecordIntervals {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (arcs : Finset (OpenArc n)) (walk : PeriodicArcLift arcs 1) :
    ∃ (off : Fin n) (h : ℕ → ℕ) (tStar : ℕ),
      h 0 = 0 ∧
      6 * n ≤ h tStar ∧
      h tStar % n ≠ 0 ∧
      (∀ s ≤ tStar, h s ≤ h tStar) ∧
      h (tStar + walk.len) = h tStar + n ∧
      (∀ s ≤ tStar + walk.len, h s ≤ h tStar + n) ∧
      (∀ t : ℕ,
        (∃ (hlt : h t < h (t + 1)) (hlen : h (t + 1) - h t < n),
          (⟨cycFin off (h t), h (t + 1) - h t, by omega, hlen⟩ : OpenArc n) ∈ arcs) ∨
        (∃ (hlt : h (t + 1) < h t) (hlen : h t - h (t + 1) < n),
          (⟨cycFin off (h (t + 1)), h t - h (t + 1), by omega, hlen⟩ : OpenArc n) ∈ arcs)) := by
  have hNE : (Finset.range walk.len).Nonempty := ⟨0, Finset.mem_range.mpr walk.hlen⟩
  rcases Finset.exists_min_image (Finset.range walk.len) (fun i => walk.liftHeight (i : ℤ)) hNE with
    ⟨iMin, _, hiMin_le⟩
  set baseH : ℤ := walk.liftHeight (iMin : ℤ)
  set off : Fin n := walk.base + finInt n baseH
  -- Every future height `k ≥ iMin` is `≥ baseH`!
  have hFutureMin : ∀ t : ℕ, baseH ≤ walk.liftHeight ((iMin + t : ℕ) : ℤ) := by
    intro t
    have hLpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
    set k : ℤ := ((iMin + t : ℕ) : ℤ)
    set q := k / (walk.len : ℤ)
    set r : ℕ := (k % (walk.len : ℤ)).toNat
    have hr_lt : r < walk.len := by
      have h1 := Int.emod_nonneg k (ne_of_gt hLpos)
      have h2 := Int.emod_lt_of_pos k hLpos; omega
    have hq_nn : 0 ≤ q := Int.ediv_nonneg (by omega) (le_of_lt hLpos)
    have hk_eq : k = (r : ℤ) + q * walk.len := by
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hLpos))
      have h2 := Int.mul_ediv_add_emod k (walk.len : ℤ); linarith
    rw [hk_eq, lift_height_add_mul_len]
    simp only [Nat.cast_one, one_mul]
    have hR : baseH ≤ walk.liftHeight (r : ℤ) := hiMin_le r (Finset.mem_range.mpr hr_lt)
    have hqn : 0 ≤ q * (n : ℤ) := mul_nonneg hq_nn (by omega)
    linarith
  let h : ℕ → ℕ := fun t => (walk.liftHeight ((iMin + t : ℕ) : ℤ) - baseH).toNat
  have hh_cast : ∀ t : ℕ, (h t : ℤ) = walk.liftHeight ((iMin + t : ℕ) : ℤ) - baseH := fun t =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (hFutureMin t))
  have hh0 : h 0 = 0 := by simp [h, baseH]
  have hh_per : ∀ t : ℕ, h (t + walk.len) = h t + n := by
    intro t
    have h1 : ((iMin + (t + walk.len) : ℕ) : ℤ) = ((iMin + t : ℕ) : ℤ) + (1 : ℤ) * walk.len := by push_cast; ring
    have h2 := lift_height_add_mul_len walk ((iMin + t : ℕ) : ℤ) 1
    rw [← h1] at h2
    have h3 := hh_cast (t + walk.len)
    have h4 := hh_cast t
    omega
  have hh_mul : ∀ q : ℕ, h (q * walk.len) = q * n := by
    intro q; induction q with
    | zero => simpa using hh0
    | succ q ih => rw [Nat.succ_mul, hh_per, ih, Nat.succ_mul]
  -- Each step of `h` changes by a premise arc of length in `[1, n - 1]`:
  have hh_step : ∀ t : ℕ,
      (∃ (hlt : h t < h (t + 1)) (hlen : h (t + 1) - h t < n),
        (⟨cycFin off (h t), h (t + 1) - h t, by omega, hlen⟩ : OpenArc n) ∈ arcs) ∨
      (∃ (hlt : h (t + 1) < h t) (hlen : h t - h (t + 1) < n),
        (⟨cycFin off (h (t + 1)), h t - h (t + 1), by omega, hlen⟩ : OpenArc n) ∈ arcs) := by
    intro t
    have hLpos : (0 : ℤ) < walk.len := Int.natCast_pos.mpr walk.hlen
    set k : ℤ := ((iMin + t : ℕ) : ℤ)
    set r : ℕ := (k % (walk.len : ℤ)).toNat
    have hr : r < walk.len := by
      have h1 := Int.emod_nonneg k (ne_of_gt hLpos)
      have h2 := Int.emod_lt_of_pos k hLpos; omega
    set st := walk.steps ⟨r, hr⟩
    have hSt := lift_height_step walk k
    have hSrc := lift_src_eq_base_add walk k
    have hNext : ((iMin + (t + 1) : ℕ) : ℤ) = k + 1 := by dsimp only [k]; push_cast; ring
    have hDiff : (h (t + 1) : ℤ) = (h t : ℤ) + st.slen := by
      have c1 := hh_cast (t + 1); have c2 := hh_cast t
      rw [hNext] at c1; linarith
    have hCycHt : cycFin off (h t) = st.src := by
      dsimp only [cycFin, off]
      rw [← finInt_natCast n (h t), hh_cast t, add_assoc, ← finInt_add', add_sub_cancel]
      exact hSrc
    have hArcLenPos := st.arc.hlen_pos
    have hArcLenLt := st.arc.hlen_lt
    cases hdir : st.dir
    · -- Backward step: `st.slen = -st.arc.len`, `st.src = st.arc.arcEnd`, `st.dst = st.arc.start`
      right
      have hslen : st.slen = -(st.arc.len : ℤ) := by simp [ArcStep.slen, hdir]
      have hsrc' : st.src = st.arc.arcEnd := by simp [ArcStep.src, hdir]
      have hlt : h (t + 1) < h t := by omega
      have hlen_eq : h t - h (t + 1) = st.arc.len := by omega
      refine ⟨hlt, by omega, ?_⟩
      have hStart : cycFin off (h (t + 1)) = st.arc.start := by
        have h1 : cycFin off (h (t + 1)) + finNat n st.arc.len = cycFin off (h t) := by
          rw [← cycFin_add', show h (t + 1) + st.arc.len = h t by omega]
        rw [hCycHt, hsrc'] at h1
        exact add_right_cancel (h1.trans rfl)
      have hArcEq : (⟨cycFin off (h (t + 1)), h t - h (t + 1), by omega, by omega⟩ : OpenArc n) = st.arc := by
        cases hA : st.arc with
        | mk u l hp hl =>
          rw [hA] at hStart hlen_eq
          simp only [OpenArc.mk.injEq]
          exact ⟨hStart, hlen_eq⟩
      rw [hArcEq]; exact st.mem
    · -- Forward step: `st.slen = st.arc.len`, `st.src = st.arc.start`
      left
      have hslen : st.slen = (st.arc.len : ℤ) := by simp [ArcStep.slen, hdir]
      have hsrc' : st.src = st.arc.start := by simp [ArcStep.src, hdir]
      have hlt : h t < h (t + 1) := by omega
      have hlen_eq : h (t + 1) - h t = st.arc.len := by omega
      refine ⟨hlt, by omega, ?_⟩
      have hStart : cycFin off (h t) = st.arc.start := hCycHt.trans hsrc'
      have hArcEq : (⟨cycFin off (h t), h (t + 1) - h t, by omega, by omega⟩ : OpenArc n) = st.arc := by
        cases hA : st.arc with
        | mk u l hp hl =>
          rw [hA] at hStart hlen_eq
          simp only [OpenArc.mk.injEq]
          exact ⟨hStart, hlen_eq⟩
      rw [hArcEq]; exact st.mem
  -- Find a past-record maximum `tStar ≥ walk.len` with `6 * n ≤ h tStar` and `h tStar % n ≠ 0`!
  classical
  let T₀ : ℕ := 6 * walk.len
  let M₀ : ℕ := (Finset.range (T₀ + 1)).sup h
  have hM₀_ge : 6 * n ≤ M₀ := by
    have hMem : T₀ ∈ Finset.range (T₀ + 1) := Finset.mem_range.mpr (by omega)
    have hLe := Finset.le_sup (f := h) hMem
    rw [hh_mul 6] at hLe; exact hLe
  have hUnb : ∀ B : ℕ, ∃ t : ℕ, B < h t := by
    intro B; refine ⟨(B + 1) * walk.len, ?_⟩
    rw [hh_mul (B + 1)]
    have : 1 ≤ n := by omega
    nlinarith
  set t₁ : ℕ := Nat.find (hUnb M₀)
  have ht₁_gt : M₀ < h t₁ := Nat.find_spec (hUnb M₀)
  have ht₁_min : ∀ s < t₁, h s ≤ M₀ := fun s hs => Nat.le_of_not_lt (Nat.find_min (hUnb M₀) hs)
  have ht₁_ge_T₀ : T₀ < t₁ := by
    by_contra hle; push Not at hle
    have hMem : t₁ ∈ Finset.range (T₀ + 1) := Finset.mem_range.mpr (by omega)
    have := Finset.le_sup (f := h) hMem; omega
  have hChooseStar : ∃ tStar : ℕ, walk.len ≤ tStar ∧ 6 * n ≤ h tStar ∧ h tStar % n ≠ 0 ∧
      ∀ s ≤ tStar, h s ≤ h tStar := by
    by_cases hmod1 : h t₁ % n ≠ 0
    · refine ⟨t₁, by have := walk.hlen; omega, by omega, hmod1, ?_⟩
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact le_rfl
      · have := ht₁_min s hlt; omega
    · push Not at hmod1
      set t₂ : ℕ := Nat.find (hUnb (h t₁))
      have ht₂_gt : h t₁ < h t₂ := Nat.find_spec (hUnb (h t₁))
      have ht₂_min : ∀ s < t₂, h s ≤ h t₁ := fun s hs => Nat.le_of_not_lt (Nat.find_min (hUnb (h t₁)) hs)
      have ht₂_pos : 0 < t₂ := by
        by_contra h0; have htz : t₂ = 0 := by omega
        rw [htz, hh0] at ht₂_gt; omega
      have ht₂_gt_t₁ : t₁ < t₂ := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with hEq | hlt
        · rw [hEq] at ht₂_gt; omega
        · have := ht₁_min t₂ hlt; omega
      have hPrevLe : h (t₂ - 1) ≤ h t₁ := ht₂_min (t₂ - 1) (by omega)
      have hStepDiff : h t₂ - h (t₂ - 1) < n := by
        rcases hh_step (t₂ - 1) with ⟨_, hlt, _⟩ | ⟨hgt, _, _⟩
        · simpa [show t₂ - 1 + 1 = t₂ by omega] using hlt
        · rw [show t₂ - 1 + 1 = t₂ by omega] at hgt; omega
      have hmod2 : h t₂ % n ≠ 0 := by
        intro hz
        have h1 : n ∣ h t₁ := Nat.dvd_of_mod_eq_zero hmod1
        have h2 : n ∣ h t₂ := Nat.dvd_of_mod_eq_zero hz
        have h3 : n ∣ h t₂ - h t₁ := Nat.dvd_sub h2 h1
        have := Nat.le_of_dvd (by omega : 0 < h t₂ - h t₁) h3; omega
      refine ⟨t₂, by have := walk.hlen; omega, by omega, hmod2, ?_⟩
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact le_rfl
      · have := ht₂_min s hlt; omega
  rcases hChooseStar with ⟨tStar, htStar_len, htStar_6n, htStar_mod, htStar_max⟩
  refine ⟨off, h, tStar, hh0, htStar_6n, htStar_mod, htStar_max, hh_per tStar, ?_, hh_step⟩
  intro s hs
  by_cases hs1 : s ≤ tStar
  · have := htStar_max s hs1; omega
  · have hge : walk.len ≤ s := by omega
    have hsp : s - walk.len ≤ tStar := by omega
    have h1 := htStar_max (s - walk.len) hsp
    have h2 := hh_per (s - walk.len)
    rw [show s - walk.len + walk.len = s by omega] at h2
    omega

/-- **HEADLINE THEOREM 1A (`cycle_openArc_genInvTNEq_of_unitWinding`, `15a.md`):**
For EVERY `n ≥ 3` and EVERY unit-winding open-arc premise family `arcs` on `C_n`
(with ARBITRARY backward excursion `D`, including `D ≥ n`!), the full contraction compiles
into pure fixed-leg `GenInvTNEq`! -/
theorem cycle_openArc_genInvTNEq_of_unitWinding {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (arcs : Finset (OpenArc n)) (hUnit : HasUnitWindingComp arcs) :
    GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (fullExpr (cycleInc n) false) (fullExpr (cycleInc n) true) := by
  -- Dispatch `n = 3, 4` to `#136`; handle ALL `n ≥ 5` via our arbitrary-excursion rectangular telescope!
  by_cases h34 : n = 3 ∨ n = 4
  · rcases shortCycle_exists_shortBacktrack h34 arcs hUnit with ⟨walk, hDrop⟩
    exact cycle_genInvTNEq_of_shortBacktrack hn arcs walk hDrop
  · have hn5 : 5 ≤ n := by omega
    rcases hasUnitWindingComp_to_periodicLift arcs hUnit with ⟨walk, _⟩
    rcases periodicWalk_twoRecordIntervals hn arcs walk with
      ⟨off, h, tStar, hh0, hd_6n, hd_mod, hMax1, hh2_end, hMax2, hStep⟩
    set d := h tStar
    set N := n + d
    have hd_ge : n - 1 ≤ d := by omega
    have hd_pos : 0 < d := by omega
    have h0d : 0 % n ≠ d % n := by simpa [Nat.zero_mod] using hd_mod.symm
    let prefCol : ℕ → ℕ → Bool := fun u k => decide (k < u)
    -- Step 1: Swap the inverse body `[0, d]` from `false` to `true` along `t = 0 .. tStar`!
    have hBodyWalk : ∀ t ≤ tStar,
        GenInvTNEq (cycleInc n) (openArcPremSet arcs)
          (longPath hn off (prefCol 0) 0 d hd_pos h0d)
          (longPath hn off (prefCol (h t)) 0 d hd_pos h0d) := by
      intro t; induction t with
      | zero => intro _; rw [hh0]; exact .refl _
      | succ t ih =>
        intro ht
        have hPrev := ih (by omega)
        have hLe1 := hMax1 t (by omega)
        have hLe2 := hMax1 (t + 1) ht
        have hStepEq : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
            (longPath hn off (prefCol (h t)) 0 d hd_pos h0d)
            (longPath hn off (prefCol (h (t + 1))) 0 d hd_pos h0d) := by
          rcases hStep t with ⟨hlt, hlen, hArc⟩ | ⟨hlt, hlen, hArc⟩
          · exact longPath_premiseSwap (by omega) arcs off (Nat.zero_le _) hlt hLe2 hlen (by omega) h0d hArc
              (c := false)
              (fun k hk1 hk2 => by simp [prefCol]; omega)
              (fun k hk1 hk2 => by simp [prefCol]; omega)
              (fun k _ _ hOut => by
                simp only [prefCol, decide_eq_decide]
                rcases hOut with h1 | h2 <;> constructor <;> intro _ <;> omega)
          · exact longPath_premiseSwap (by omega) arcs off (Nat.zero_le _) hlt hLe1 hlen (by omega) h0d hArc
              (c := true)
              (fun k hk1 hk2 => by simp [prefCol]; omega)
              (fun k hk1 hk2 => by simp [prefCol]; omega)
              (fun k _ _ hOut => by
                simp only [prefCol, decide_eq_decide]
                rcases hOut with h1 | h2 <;> constructor <;> intro _ <;> omega)
        exact hPrev.trans hStepEq
    have hBodySwap : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (longPath hn off (fun _ => false) 0 d hd_pos h0d)
        (longPath hn off (fun _ => true) 0 d hd_pos h0d) := by
      have s0 := longPath_congr_color (Prem := openArcPremSet arcs) hn off 0 d hd_pos h0d
        (cs₁ := fun _ => false) (cs₂ := prefCol 0) (fun k _ _ => by simp [prefCol])
      have s1 := hBodyWalk tStar le_rfl
      have s2 := longPath_congr_color (Prem := openArcPremSet arcs) hn off 0 d hd_pos h0d
        (cs₁ := prefCol d) (cs₂ := fun _ => true) (fun k _ hk => by simp [prefCol, hk])
      exact s0.trans (s1.trans s2)
    -- Canonical fixed cut `(q0, p0)` in the windows `[1, n-1]` and `[d+1, d+n-1]`!
    rcases exists_nonzero_avoid3 hn5 d 0 0 with ⟨q0, hq0_1, hq0_n, _, _, _⟩
    rcases exists_avoid3_step (by omega : 4 ≤ n) d q0 0 with ⟨δ0, hδ0, hδ0_d, hδ0_q, _⟩
    have hδ0_3 : 1 ≤ δ0 ∧ δ0 ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ0; omega
    set p0 := d + δ0
    have hCut0 : IsLegalLongCut n d q0 p0 :=
      ⟨by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt hq0_n]; omega, hδ0_d, hδ0_q.symm⟩
    -- Helper: flip ANY monochromatic premise subarc `[lo, hi)` (`0 ≤ lo < hi ≤ N`, `hi - lo < n`)
    -- inside `longInvState ... (fun _ => true) q0 p0 hCut0` by moving to an adapted cut `(q, p)`!
    have hFlipWord : ∀ {lo hi : ℕ} (hlo_hi : lo < hi) (hhi_N : hi ≤ N) (hlen : hi - lo < n)
        (hArc : (⟨cycFin off lo, hi - lo, by omega, hlen⟩ : OpenArc n) ∈ arcs)
        {cs₁ cs₂ : ℕ → Bool} {c : Bool}
        (hIn1 : ∀ k, lo ≤ k → k < hi → cs₁ k = c)
        (hIn2 : ∀ k, lo ≤ k → k < hi → cs₂ k = !c)
        (hOut : ∀ k, k < N → (k < lo ∨ hi ≤ k) → cs₁ k = cs₂ k),
        GenInvTNEq (cycleInc n) (openArcPremSet arcs)
          (longInvState hn off d hd_mod cs₁ (fun _ => true) q0 p0 hCut0)
          (longInvState hn off d hd_mod cs₂ (fun _ => true) q0 p0 hCut0) := by
      intro lo hi hlo_hi hhi_N hlen hArc cs₁ cs₂ c hIn1 hIn2 hOut
      by_cases hLeft : lo = 0
      · -- Arc touches left endpoint `0`: take `q = hi`, `p = d + δ` avoiding `q % n`!
        subst hLeft
        rcases exists_avoid3_step (by omega : 4 ≤ n) d hi 0 with ⟨δ, hδ, hδd, hδhi, _⟩
        have hδ3 : 1 ≤ δ ∧ δ ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ; omega
        set p := d + δ
        have hCut : IsLegalLongCut n d hi p :=
          ⟨hlo_hi, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, hδd, hδhi.symm⟩
        have s1 := longInvState_connected (Prem := openArcPremSet arcs) hn5 off d hd_ge hd_mod cs₁ (fun _ => true) hCut0 hCut
        have s2 : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
            (longInvState hn off d hd_mod cs₁ (fun _ => true) hi p hCut)
            (longInvState hn off d hd_mod cs₂ (fun _ => true) hi p hCut) := by
          unfold longInvState longInvCore
          exact pairTrace_congr
            (longPath_congr_color hn off hi p hCut.2.1 hCut.2.2.2.2.2
              (fun k hk1 hk2 => hOut k (by omega) (Or.inr hk1)))
            (.cast_congr _ (genInvPair_congr _ _ _ _
              (.cast_congr _ (longPath_congr_color hn off p N hCut.2.2.1 _
                (fun k hk1 hk2 => hOut k hk2 (Or.inr (by omega)))))
              (.refl _)
              (longPath_premiseSwap_exact hn arcs off hlo_hi hlen hArc hIn1 hIn2 _)))
        have s3 := longInvState_connected (Prem := openArcPremSet arcs) hn5 off d hd_ge hd_mod cs₂ (fun _ => true) hCut hCut0
        exact s1.trans (s2.trans s3)
      · by_cases hRight : hi = N
        · -- Arc touches right endpoint `N`: take `p = lo`, `q ∈ [1, n-1]` avoiding `p % n`!
          subst hRight
          rcases exists_nonzero_avoid3 hn5 lo 0 0 with ⟨q, hq1, hqn, hqlo, _, _⟩
          have hlo_d : d < lo := by omega
          have hlo_mod : lo % n ≠ d % n := by
            intro heq
            have := Nat.le_of_dvd (by omega : 0 < lo - d) ((Nat.modEq_iff_dvd' (by omega)).mp heq.symm); omega
          have hCut : IsLegalLongCut n d q lo :=
            ⟨by omega, by omega, hlo_hi, by rw [Nat.mod_eq_of_lt hqn]; omega, hlo_mod, hqlo⟩
          have s1 := longInvState_connected (Prem := openArcPremSet arcs) hn5 off d hd_ge hd_mod cs₁ (fun _ => true) hCut0 hCut
          have s2 : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
              (longInvState hn off d hd_mod cs₁ (fun _ => true) q lo hCut)
              (longInvState hn off d hd_mod cs₂ (fun _ => true) q lo hCut) := by
            unfold longInvState longInvCore
            exact pairTrace_congr
              (longPath_congr_color hn off q lo hCut.2.1 hCut.2.2.2.2.2
                (fun k hk1 hk2 => hOut k (by omega) (Or.inl hk2)))
              (.cast_congr _ (genInvPair_congr _ _ _ _
                (.cast_congr _ (longPath_premiseSwap_exact hn arcs off hlo_hi hlen hArc hIn1 hIn2 _))
                (.refl _)
                (longPath_congr_color hn off 0 q hCut.1 _
                  (fun k hk1 hk2 => hOut k (by omega) (Or.inl (by omega))))))
          have s3 := longInvState_connected (Prem := openArcPremSet arcs) hn5 off d hd_ge hd_mod cs₂ (fun _ => true) hCut hCut0
          exact s1.trans (s2.trans s3)
        · -- Strict interior arc `0 < lo < hi < N`: place `[lo, hi)` inside exterior `[q, p]` with `p - q ≥ 3 * n`!
          have hChooseExt : ∃ q p, IsLegalLongCut n d q p ∧ q ≤ lo ∧ hi ≤ p ∧ 3 * n ≤ p - q := by
            by_cases hlo_n : n ≤ lo
            · by_cases hhi_d : d < hi
              · -- `lo ≥ n` and `d < hi < N`: set `p = hi`, pick `q ∈ [1, n-1]` avoiding `hi % n`!
                rcases exists_nonzero_avoid3 hn5 hi 0 0 with ⟨q, hq1, hqn, hqhi, _, _⟩
                have hhi_mod : hi % n ≠ d % n := by
                  intro heq
                  have := Nat.le_of_dvd (by omega : 0 < hi - d) ((Nat.modEq_iff_dvd' (by omega)).mp heq.symm); omega
                exact ⟨q, hi, ⟨by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt hqn]; omega, hhi_mod, hqhi⟩,
                  by omega, le_rfl, by omega⟩
              · -- `lo ≥ n` and `hi ≤ d`: use `(q0, p0)` directly!
                exact ⟨q0, p0, hCut0, by omega, by omega, by omega⟩
            · -- `0 < lo < n`, so `hi < 2 * n ≤ d`: set `q = lo`, pick `p = d + δ` avoiding `lo % n`!
              rcases exists_avoid3_step (by omega : 4 ≤ n) d lo 0 with ⟨δ, hδ, hδd, hδlo, _⟩
              have hδ3 : 1 ≤ δ ∧ δ ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hδ; omega
              exact ⟨lo, d + δ,
                ⟨by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, hδd, hδlo.symm⟩,
                le_rfl, by omega, by omega⟩
          rcases hChooseExt with ⟨q, p, hCut, hqlo, hhip, hlong⟩
          have s1 := longInvState_connected (Prem := openArcPremSet arcs) hn5 off d hd_ge hd_mod cs₁ (fun _ => true) hCut0 hCut
          have s2 : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
              (longInvState hn off d hd_mod cs₁ (fun _ => true) q p hCut)
              (longInvState hn off d hd_mod cs₂ (fun _ => true) q p hCut) := by
            unfold longInvState longInvCore
            exact pairTrace_congr
              (longPath_premiseSwap (by omega) arcs off hqlo hlo_hi hhip hlen hlong hCut.2.2.2.2.2 hArc hIn1 hIn2
                (fun k _ hk2 ho => hOut k (by have := hCut.2.2.1; omega) ho))
              (.cast_congr _ (genInvPair_congr _ _ _ _
                (.cast_congr _ (longPath_congr_color hn off p N hCut.2.2.1 _
                  (fun k hk1 hk2 => hOut k hk2 (Or.inr (by omega)))))
                (.refl _)
                (longPath_congr_color hn off 0 q hCut.1 _
                  (fun k _ hk2 => hOut k (by omega) (Or.inl (by omega))))))
          have s3 := longInvState_connected (Prem := openArcPremSet arcs) hn5 off d hd_ge hd_mod cs₂ (fun _ => true) hCut hCut0
          exact s1.trans (s2.trans s3)
    -- Step 2: Walk the expanded word coloring from `prefCol 0` to `prefCol N` along `t = 0 .. tStar + walk.len`!
    have hWordWalk : ∀ t ≤ tStar + walk.len,
        GenInvTNEq (cycleInc n) (openArcPremSet arcs)
          (longInvState hn off d hd_mod (prefCol 0) (fun _ => true) q0 p0 hCut0)
          (longInvState hn off d hd_mod (prefCol (h t)) (fun _ => true) q0 p0 hCut0) := by
      intro t; induction t with
      | zero => intro _; rw [hh0]; exact .refl _
      | succ t ih =>
        intro ht
        have hPrev := ih (by omega)
        have hLe1 : h t ≤ N := by have := hMax2 t (by omega); omega
        have hLe2 : h (t + 1) ≤ N := by have := hMax2 (t + 1) ht; omega
        have hStepEq : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
            (longInvState hn off d hd_mod (prefCol (h t)) (fun _ => true) q0 p0 hCut0)
            (longInvState hn off d hd_mod (prefCol (h (t + 1))) (fun _ => true) q0 p0 hCut0) := by
          rcases hStep t with ⟨hlt, hlen, hArc⟩ | ⟨hlt, hlen, hArc⟩
          · exact hFlipWord hlt hLe2 hlen hArc (c := false)
              (fun k hk1 hk2 => by simp [prefCol]; omega)
              (fun k hk1 hk2 => by simp [prefCol]; omega)
              (fun k _ hOut => by
                simp only [prefCol, decide_eq_decide]
                rcases hOut with h1 | h2 <;> constructor <;> intro _ <;> omega)
          · exact hFlipWord hlt hLe1 hlen hArc (c := true)
              (fun k hk1 hk2 => by simp [prefCol]; omega)
              (fun k hk1 hk2 => by simp [prefCol]; omega)
              (fun k _ hOut => by
                simp only [prefCol, decide_eq_decide]
                rcases hOut with h1 | h2 <;> constructor <;> intro _ <;> omega)
        exact hPrev.trans hStepEq
    -- Step 3: Assemble full chain `full false → H_d(false, false) → H_d(false, true) → H_d(true, true) → full true`!
    have hTeleF := longInvState_telescope (Prem := openArcPremSet arcs) hn5 off false d hd_ge hd_mod q0 p0 hCut0
    have hTeleT := longInvState_telescope (Prem := openArcPremSet arcs) hn5 off true d hd_ge hd_mod q0 p0 hCut0
    have hSwapBodyInH : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (longInvState hn off d hd_mod (fun _ => false) (fun _ => false) q0 p0 hCut0)
        (longInvState hn off d hd_mod (prefCol 0) (fun _ => true) q0 p0 hCut0) := by
      unfold longInvState longInvCore
      exact pairTrace_congr
        (longPath_congr_color hn off q0 p0 hCut0.2.1 hCut0.2.2.2.2.2 (fun _ _ _ => by simp [prefCol]))
        (.cast_congr _ (genInvPair_congr _ _ _ _
          (.cast_congr _ (longPath_congr_color hn off p0 N hCut0.2.2.1 _ (fun _ _ _ => by simp [prefCol])))
          hBodySwap
          (longPath_congr_color hn off 0 q0 hCut0.1 _ (fun _ _ _ => by simp [prefCol]))))
    have hWFinal := hWordWalk (tStar + walk.len) le_rfl
    have hEndEq : h (tStar + walk.len) = N := by omega
    rw [hEndEq] at hWFinal
    have hColT : GenInvTNEq (cycleInc n) (openArcPremSet arcs)
        (longInvState hn off d hd_mod (prefCol N) (fun _ => true) q0 p0 hCut0)
        (longInvState hn off d hd_mod (fun _ => true) (fun _ => true) q0 p0 hCut0) := by
      unfold longInvState longInvCore
      exact pairTrace_congr
        (longPath_congr_color hn off q0 p0 hCut0.2.1 hCut0.2.2.2.2.2 (fun k _ hk => by simp [prefCol]; omega))
        (.cast_congr _ (genInvPair_congr _ _ _ _
          (.cast_congr _ (longPath_congr_color hn off p0 N hCut0.2.2.1 _ (fun k _ hk => by simp [prefCol]; omega)))
          (.refl _)
          (longPath_congr_color hn off 0 q0 hCut0.1 _ (fun k _ hk => by simp [prefCol]; omega))))
    exact hTeleF.trans (hSwapBodyInH.trans (hWFinal.trans (hColT.trans hTeleT.symm)))

/-- **HEADLINE THEOREM 1B (`cycle_genInvTNEq_iff_entails`, `15a.md`):**
Complete pure syntactic `GenInvTNEq` characterization on EVERY cycle `C_n` (`n ≥ 3`):
for EVERY connected exact-boundary premise family `Q` on `cycleInc n`,
pure `GenInvTNEq` derivability is **EXACTLY EQUIVALENT** to real all-dimension semantic entailment! -/
theorem cycle_genInvTNEq_iff_entails {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (Q : Finset (Finset (Fin n)))
    (hQConn : ∀ A ∈ Q, IsFactorConn (cycleInc n) A) :
    GenInvTNEq (cycleInc n) (exactPremSet (cycleInc n) Q)
      (fullExpr (cycleInc n) false) (fullExpr (cycleInc n) true) ↔
    HyperTNEntails (cycleInc n) (exactPremSet (cycleInc n) Q) := by
  constructor
  · exact fun h => GenInvTNProof.sound (.ofEq h)
  · intro hEnt
    by_cases hU : Finset.univ ∈ Q
    · have hP : (Finset.univ, (∅ : Finset (Fin n))) ∈ exactPremSet (cycleInc n) Q := by
        rw [← boundaryLegs_univ (cycleInc n)]
        exact Finset.mem_image.mpr ⟨Finset.univ, hU, rfl⟩
      exact .premiseSwap hP (Finset.empty_subset _)
    · have hEachArc : ∀ A ∈ Q, ∃ a : OpenArc n,
          A = a.arcFactors ∧ TCPartialDepolAndDoubleTriangle.boundaryLegs (cycleInc n) A = a.arcBoundary :=
        fun A hA => cycle_connected_proper_eq_openArc hn (hQConn A hA) (fun h => hU (h ▸ hA))
      let arcs : Finset (OpenArc n) := Q.attach.image (fun A => (hEachArc A.val A.2).choose)
      have hPremEq : exactPremSet (cycleInc n) Q = openArcPremSet arcs := by
        ext ⟨A, O⟩
        simp only [exactPremSet, openArcPremSet, arcs, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨B, hBQ, rfl, rfl⟩
          have ha := (hEachArc B hBQ).choose_spec
          exact ⟨(hEachArc B hBQ).choose, ⟨B, hBQ, rfl⟩, ha.1.symm, ha.2.symm⟩
        · rintro ⟨a, ⟨B, hBQ, rfl⟩, rfl, rfl⟩
          have ha := (hEachArc B hBQ).choose_spec
          exact ⟨B, hBQ, ha.1, ha.2⟩
      rw [hPremEq] at hEnt ⊢
      have hUnit : HasUnitWindingComp arcs := (cycle_openArc_hyperTNEntails_iff (by omega) arcs).mp hEnt
      exact cycle_openArc_genInvTNEq_of_unitWinding hn arcs hUnit

/-- Open-arc formulation of `cycle_genInvTNEq_iff_entails` (`15a.md` blueprint). -/
theorem cycle_openArc_genInvTNEq_iff_entails {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (arcs : Finset (OpenArc n)) :
    GenInvTNEq (cycleInc n) (openArcPremSet arcs)
      (fullExpr (cycleInc n) false) (fullExpr (cycleInc n) true) ↔
    HyperTNEntails (cycleInc n) (openArcPremSet arcs) := by
  constructor
  · exact fun h => GenInvTNProof.sound (.ofEq h)
  · intro hEnt
    exact cycle_openArc_genInvTNEq_of_unitWinding hn arcs
      ((cycle_openArc_hyperTNEntails_iff (by omega) arcs).mp hEnt)

end AllCyclesPureSyntax

/-! ==========================================================================
## Part 2 — All Closed-Lobe Figure-Eights `C_m ∨ C_n` (`m, n ≥ 3`) & `#132` Singular Grid Compilation
========================================================================== -/

section ClosedLobesAndGrid

/-! ### 2a. All Closed-Lobe Figure-Eights `C_m ∨ C_n` (`m, n ≥ 3`) & Graph-Level Guard Lifts -/

/-- **HEADLINE THEOREM 2A (`closedLobe_genInvTNEq_iff_entails`, `15a.md` §5):**
Complete pure syntactic `GenInvTNEq` completeness on ALL closed-lobe families on `C_m ∨ C_n`
for **ARBITRARY** `m ≥ 3` and `n ≥ 3` (completely removing the `m, n ∈ {3, 4}` restriction of `#136`):
pure `GenInvTNEq` derivability is **EXACTLY EQUIVALENT** to real all-dimension entailment! -/
theorem closedLobe_genInvTNEq_iff_entails {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    (P : Finset (Finset (Fig8Site m n)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc m n) A)
    (hClosed : EveryHubInputClosesLobe m n P) :
    GenInvTNEq (figure8Inc m n) (exactPremSet (figure8Inc m n) P)
      (fullExpr (figure8Inc m n) false) (fullExpr (figure8Inc m n) true) ↔
    HyperTNEntails (figure8Inc m n) (exactPremSet (figure8Inc m n) P) := by
  constructor
  · exact fun h => GenInvTNProof.sound (.ofEq h)
  · intro hEnt
    rw [← hyperTNEntailsK_real_iff] at hEnt
    have hOr := (figure8_closedHub_entails_iff (K := ℝ) (by norm_num) P hConn hClosed).mp hEnt
    have hQ1Conn : ∀ B ∈ fig8Proj1 m n P, IsFactorConn (cycleInc m) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      exact fig8Pull1_isFactorConn (hConn A hAP) hCond
    have hQ2Conn : ∀ B ∈ fig8Proj2 m n P, IsFactorConn (cycleInc n) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      exact fig8Pull2_isFactorConn (hConn A hAP) hCond
    refine closedLobe_genInvTNEq_of_projected P ?_
    rcases hOr with h1 | h2
    · left
      rw [hyperTNEntailsK_real_iff] at h1
      exact (cycle_genInvTNEq_iff_entails hm _ hQ1Conn).mpr h1
    · right
      rw [hyperTNEntailsK_real_iff] at h2
      exact (cycle_genInvTNEq_iff_entails hn _ hQ2Conn).mpr h2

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
    intro l h1 h2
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
  have hEqX : (fun l : (∅ : Finset L₁) =>
      cast (by simp [Dom']) ((cast (congrArg (LegAssign Dom') hE0.symm) (emptyLegAssign (Dom := Dom')) :
        LegAssign Dom' ((∅ : Finset L₁).map eL.toEmbedding))
        ⟨eL l.val, Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩)) = (emptyLegAssign (Dom := Dom)) :=
    funext fun l => False.elim (Finset.notMem_empty l.val l.2)
  rw [hEqE _ _ hU hE0, hEqX] at hF1 hF2
  exact hF1.symm.trans (hFull.trans hF2)

open TCAllDomainGoal2AComplete in
/-- **HEADLINE THEOREM 2B (`eqOnly_of_guardCycle`, `15a.md` §5):**
Whenever a causal query `(G, 𝒟, X_T, Y_T)` is `PGIdentifiable` and its district-guard test is
isomorphic to a connected exact-boundary single-cycle instance on `C_n` (ANY `n ≥ 3`),
it is derivable in the pure `ofEq`-only graph calculus `EqGeneralTNGenInvIdentifies`! -/
theorem eqOnly_of_guardCycle
    {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hPG : PGIdentifiable G 𝒟 X_T Y_T)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (eE : Fin n ≃ DgE G X_T Y_T) (eL : Fin n ≃ DgL G X_T Y_T)
    (hInc : ∀ e, dgInc G X_T Y_T (eE e) = (cycleInc n e).map eL.toEmbedding)
    (Q : Finset (Finset (Fin n)))
    (hPremEq : districtGuardPrem G 𝒟 X_T Y_T =
      (exactPremSet (cycleInc n) Q).image (fun p => (p.1.map eE.toEmbedding, p.2.map eL.toEmbedding)))
    (hQConn : ∀ A ∈ Q, IsFactorConn (cycleInc n) A) :
    EqGeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  by_cases hXempty : X_T = ∅
  · subst hXempty; exact .empty _
  · have hXne : X_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
    have hEntGuard : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
      by_contra hNot
      exact not_hyperTNEntails_districtGuard_implies_not_PG hD hXY hXne hNot hPG
    have hEntCyc : HyperTNEntails (cycleInc n) (exactPremSet (cycleInc n) Q) :=
      hyperTNEntails_pullback_iso eE eL hInc hPremEq hEntGuard
    have hCycEq := (cycle_genInvTNEq_iff_entails hn Q hQConn).mpr hEntCyc
    have hGuardEq := genInvTNEq_of_iso (Prem₂ := districtGuardPrem G 𝒟 X_T Y_T) eE eL hInc
      (fun p hp => by rw [hPremEq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩) hCycEq
    exact eqOnly_of_guardGenInvTNEq hD hXY hGuardEq

open TCAllDomainGoal2AComplete in
/-- **HEADLINE THEOREM 2C (`eqOnly_of_guardClosedLobe`, `15a.md` §5):**
Whenever a causal query `(G, 𝒟, X_T, Y_T)` is `PGIdentifiable` and its district-guard test is
isomorphic to a connected closed-lobe figure-eight `C_m ∨ C_n` (ANY `m, n ≥ 3`),
it is derivable in the pure `ofEq`-only graph calculus `EqGeneralTNGenInvIdentifies`! -/
theorem eqOnly_of_guardClosedLobe
    {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hPG : PGIdentifiable G 𝒟 X_T Y_T)
    {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (eE : Fig8Site m n ≃ DgE G X_T Y_T) (eL : Fig8Leg m n ≃ DgL G X_T Y_T)
    (hInc : ∀ e, dgInc G X_T Y_T (eE e) = (figure8Inc m n e).map eL.toEmbedding)
    (P : Finset (Finset (Fig8Site m n)))
    (hPremEq : districtGuardPrem G 𝒟 X_T Y_T =
      (exactPremSet (figure8Inc m n) P).image (fun p => (p.1.map eE.toEmbedding, p.2.map eL.toEmbedding)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc m n) A)
    (hClosed : EveryHubInputClosesLobe m n P) :
    EqGeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  by_cases hXempty : X_T = ∅
  · subst hXempty; exact .empty _
  · have hXne : X_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
    have hEntGuard : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
      by_contra hNot
      exact not_hyperTNEntails_districtGuard_implies_not_PG hD hXY hXne hNot hPG
    have hEntFig8 : HyperTNEntails (figure8Inc m n) (exactPremSet (figure8Inc m n) P) :=
      hyperTNEntails_pullback_iso eE eL hInc hPremEq hEntGuard
    have hFig8Eq := (closedLobe_genInvTNEq_iff_entails hm hn P hConn hClosed).mpr hEntFig8
    have hGuardEq := genInvTNEq_of_iso (Prem₂ := districtGuardPrem G 𝒟 X_T Y_T) eE eL hInc
      (fun p hp => by rw [hPremEq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩) hFig8Eq
    exact eqOnly_of_guardGenInvTNEq hD hXY hGuardEq

/-! ### 2b. Explicit Pure `GenInvTNEq` Compilation of `#132`'s Unobserved-Hub `C₃ ∨ C₄` Grid (`15a.md` §7) -/

/-- Mixed-color sub-network contraction expression for site subset `B` with open legs `O_B`. -/
private noncomputable def subExprMixed {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (B : Finset E) (O_B : Finset L) (hOB : O_B ⊆ B.biUnion inc)
    (c : E → Bool) : TNExpr inc O_B :=
  .cast (Finset.sdiff_sdiff_eq_self hOB)
    (.sumOut (B.biUnion inc \ O_B) (finsetProdExprMixed inc B c))

private lemma subExprMixed_const {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (B : Finset E) (O_B : Finset L) (hOB : O_B ⊆ B.biUnion inc) (b : Bool) :
    GenInvTNEq inc Prem (subExprMixed inc B O_B hOB (fun _ => b)) (subExpr inc B O_B hOB b) :=
  .cast_congr _ (.sumOut_congr _ (finsetProdExprMixed_const B b))

private lemma subExprMixed_congr {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (B : Finset E) (O_B : Finset L) (hOB : O_B ⊆ B.biUnion inc) {c₁ c₂ : E → Bool}
    (h : ∀ e ∈ B, c₁ e = c₂ e) :
    GenInvTNEq inc Prem (subExprMixed inc B O_B hOB c₁) (subExprMixed inc B O_B hOB c₂) :=
  .cast_congr _ (.sumOut_congr _ (finsetProdExprMixed_congr h))

/-- Monochromatic premise switch inside a mixed-color sub-network `subExprMixed inc B O_B`:
if `(A, O) ∈ Prem` has `A ⊆ B`, `O ⊆ A.biUnion inc`, and its internal legs `A.biUnion inc \ O`
are disjoint from `(B \ A).biUnion inc ∪ O_B`, then flipping `A` from `b` to `!b` is provable in `GenInvTNEq`! -/
private lemma subExprMixed_switch_step {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {B A : Finset E} {O_B O : Finset L}
    (hOB : O_B ⊆ B.biUnion inc) (hAB : A ⊆ B) (hO : O ⊆ A.biUnion inc)
    (hP : (A, O) ∈ Prem)
    (hDisjOut : Disjoint ((B \ A).biUnion inc) (A.biUnion inc \ O))
    (hDisjOB : Disjoint O_B (A.biUnion inc \ O))
    {c₁ c₂ : E → Bool} {b : Bool}
    (h1 : ∀ e ∈ A, c₁ e = b) (h2 : ∀ e ∈ A, c₂ e = !b) (hout : ∀ e ∈ B \ A, c₁ e = c₂ e) :
    GenInvTNEq inc Prem (subExprMixed inc B O_B hOB c₁) (subExprMixed inc B O_B hOB c₂) := by
  let W_A : Finset L := A.biUnion inc \ O
  let W_B : Finset L := B.biUnion inc \ O_B
  let W_rest : Finset L := W_B \ W_A
  have hWA_sub_WB : W_A ⊆ W_B := by
    intro l hl
    obtain ⟨hlA, hlNotO⟩ := Finset.mem_sdiff.mp hl
    refine Finset.mem_sdiff.mpr ⟨Finset.biUnion_subset_biUnion_of_subset_left inc hAB hlA, ?_⟩
    exact fun hlOB => Finset.disjoint_left.mp hDisjOB hlOB hl
  have hWB_union : W_A ∪ W_rest = W_B := Finset.union_sdiff_of_subset hWA_sub_WB
  have hB_union : (B \ A) ∪ A = B := Finset.sdiff_union_of_subset hAB
  -- Factor `finsetProdExprMixed inc B c` as `mul (finsetProdExprMixed inc (B \ A) c) (finsetProdExprMixed inc A c)`!
  have hSplitProd : ∀ c : E → Bool,
      GenInvTNEq inc Prem (finsetProdExprMixed inc B c)
        (.cast (by rw [← Finset.union_biUnion, hB_union])
          (.mul (finsetProdExprMixed inc (B \ A) c) (finsetProdExprMixed inc A c))) := by
    intro c
    have hPerm : B.toList.Perm ((B \ A).toList ++ A.toList) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList B) ?_).mpr ?_
      · rw [List.nodup_append]
        refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
        intro e₁ he1 e₂ he2 hEq; subst hEq
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp he1)).2 (Finset.mem_toList.mp he2)
      · intro e; simp only [Finset.mem_toList, List.mem_append]
        constructor
        · intro heB; by_cases heA : e ∈ A
          · exact Or.inr heA
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨heB, heA⟩)
        · rintro (he1 | he2)
          · exact (Finset.mem_sdiff.mp he1).1
          · exact hAB he2
    unfold finsetProdExprMixed
    refine ((GenInvTNEq.cast_congr _ (listProdExprMixed_perm (Prem := Prem) c hPerm)).trans
      (.cast_cast _ _ _)).trans ?_
    refine ((GenInvTNEq.cast_congr _ (listProdExprMixed_append (Prem := Prem) c (B \ A).toList A.toList)).trans
      (.cast_cast _ _ _)).trans ?_
    have s3 : GenInvTNEq inc Prem
        (.mul (listProdExprMixed inc c (B \ A).toList) (listProdExprMixed inc c A.toList))
        (.cast (by rw [Finset.toList_toFinset, Finset.toList_toFinset])
          (.mul (.cast (by rw [Finset.toList_toFinset]) (listProdExprMixed inc c (B \ A).toList))
                (.cast (by rw [Finset.toList_toFinset]) (listProdExprMixed inc c A.toList)))) :=
      GenInvTNEq.cast_move_right _
        (((GenInvTNEq.mul_cast_left (Prem := Prem) (by rw [Finset.toList_toFinset])
            (listProdExprMixed inc c (B \ A).toList)
            (.cast (by rw [Finset.toList_toFinset]) (listProdExprMixed inc c A.toList))).trans
          (.cast_congr _ (.mul_cast_right (by rw [Finset.toList_toFinset])
            (listProdExprMixed inc c (B \ A).toList) (listProdExprMixed inc c A.toList)))).trans
          (.cast_cast _ _ _)).symm
    exact (GenInvTNEq.cast_congr _ s3).trans (.cast_cast _ _ _)
  -- Rewrite `subExprMixed B O_B c` into `sumOut W_rest (mul (finsetProdExprMixed (B \ A) c) (subExpr A O m))`!
  have hFactorSub : ∀ (c : E → Bool) (m : Bool), (∀ e ∈ A, c e = m) →
      GenInvTNEq inc Prem (subExprMixed inc B O_B hOB c)
        (.cast (by
          have h1 : ((B \ A).biUnion inc ∪ O) \ W_rest = O_B := by
            ext l; simp only [Finset.mem_sdiff, Finset.mem_union, W_rest, W_B, W_A]
            constructor
            · rintro ⟨h1 | h2, hnot⟩
              · by_contra hlNotOB
                apply hnot; refine ⟨⟨Finset.biUnion_subset_biUnion_of_subset_left inc Finset.sdiff_subset h1, hlNotOB⟩, ?_⟩
                exact fun ⟨hlA, hlNotO⟩ => Finset.disjoint_left.mp hDisjOut h1 (Finset.mem_sdiff.mpr ⟨hlA, hlNotO⟩)
              · by_contra hlNotOB
                apply hnot; refine ⟨⟨Finset.biUnion_subset_biUnion_of_subset_left inc hAB (hO h2), hlNotOB⟩, ?_⟩
                exact fun ⟨_, hlNotO⟩ => hlNotO h2
            · intro hlOB
              refine ⟨?_, fun ⟨⟨_, hno⟩, _⟩ => hno hlOB⟩
              have hlB : l ∈ B.biUnion inc := hOB hlOB
              rw [← hB_union, Finset.union_biUnion] at hlB
              rcases Finset.mem_union.mp hlB with hl1 | hl2
              · exact Or.inl hl1
              · right; by_contra hlNotO
                exact Finset.disjoint_left.mp hDisjOB hlOB (Finset.mem_sdiff.mpr ⟨hl2, hlNotO⟩)
          exact h1)
          (.sumOut W_rest (.mul (finsetProdExprMixed inc (B \ A) c) (subExpr inc A O hO m)))) := by
    intro c m hcA
    unfold subExprMixed subExpr
    have hWB_out : ((B \ A).biUnion inc ∪ A.biUnion inc) \ W_B = O_B := by
      rw [← Finset.union_biUnion, hB_union]; exact Finset.sdiff_sdiff_eq_self hOB
    have hPull := GenInvTNEq.sumOut_mul_pull_left (Prem := Prem) W_A hDisjOut
      (finsetProdExprMixed inc (B \ A) c) (finsetProdExprMixed inc A c)
    have hAconst : GenInvTNEq inc Prem (finsetProdExprMixed inc A c) (finsetProdExpr inc A m) :=
      (finsetProdExprMixed_congr hcA).trans (finsetProdExprMixed_const A m)
    have h4 : GenInvTNEq inc Prem
        (.mul (finsetProdExprMixed inc (B \ A) c) (.sumOut W_A (finsetProdExprMixed inc A c)))
        (.cast (by rw [Finset.sdiff_sdiff_eq_self hO])
          (.mul (finsetProdExprMixed inc (B \ A) c)
            (.cast (Finset.sdiff_sdiff_eq_self hO) (.sumOut W_A (finsetProdExpr inc A m))))) := by
      have q1 := GenInvTNEq.mul_congr (Prem := Prem) (.refl (finsetProdExprMixed inc (B \ A) c))
        (.sumOut_congr W_A hAconst)
      have q2 := GenInvTNEq.mul_cast_right (Prem := Prem) (Finset.sdiff_sdiff_eq_self hO)
        (finsetProdExprMixed inc (B \ A) c) (.sumOut W_A (finsetProdExpr inc A m))
      exact q1.trans (GenInvTNEq.cast_move_right _ q2.symm)
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr W_B (hSplitProd c))).trans
      (.cast_congr _ (.sumOut_cast _ W_B _))).trans (.cast_cast _ _ _)).trans ?_
    refine ((sumOut_cast_set hWB_union.symm hWB_out (by rw [hWB_union]; exact hWB_out)
        (.mul (finsetProdExprMixed inc (B \ A) c) (finsetProdExprMixed inc A c))).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_sumOut W_A W_rest _).symm)).trans
        (.cast_cast _ _ _))).trans ?_
    refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr W_rest hPull).trans
      (.sumOut_cast _ W_rest _))).trans (.cast_cast _ _ _)).trans ?_
    exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr W_rest h4).trans
      (.sumOut_cast _ W_rest _))).trans (.cast_cast _ _ _)
  have hSw : GenInvTNEq inc Prem (subExpr inc A O hO b) (subExpr inc A O hO (!b)) := by
    cases b
    · exact .premiseSwap hP hO
    · exact (GenInvTNEq.premiseSwap hP hO).symm
  have hOutEq := finsetProdExprMixed_congr (inc := inc) (Prem := Prem) hout
  exact (hFactorSub c₁ b h1).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr W_rest (.mul_congr hOutEq hSw))).trans
      (hFactorSub c₂ (!b) h2).symm)

/-- Asymmetric bipartition `R = {2}`, `C = {0, 3, 5}` of `hc` (`{0, 5}`) for `#132`'s `C₃ ∨ C₄` grid (`15a.md` §7). -/
private abbrev c3c4R : Finset (Fin 7) := {2}
private abbrev c3c4C : Finset (Fin 7) := {0, 3, 5}

private noncomputable def c3c4HC (m : Bool) : TNExpr c3c4Inc (c3c4R ∪ c3c4C) :=
  .cast (by decide) (subExpr c3c4Inc {0, 5} {0, 2, 3, 5} (by decide) m)

private noncomputable def c3c4Y (m : Bool) : TNExpr c3c4Inc ({1, 2} : Finset (Fin 7)) :=
  .cast (by decide) (.factor (2 : Fin 6) m)

private noncomputable def c3c4U (m : Bool) : TNExpr c3c4Inc ({0, 1, 3, 5} : Finset (Fin 7)) :=
  subExpr c3c4Inc {1, 3, 4} {0, 1, 3, 5} (by decide) m

/-- Central 1-inverse state `Sum_{0,1,2,3,5} ((y * U) * genInvContr(hc_L, hc_B, hc_R))` (`15a.md` §7). -/
private noncomputable def c3c4InvState (mL mB mR my mU : Bool) : TNExpr c3c4Inc ∅ :=
  .cast (by decide)
    (.sumOut ({0, 1, 2, 3, 5} : Finset (Fin 7))
      (.mul (.mul (c3c4Y my) (c3c4U mU))
        (.genInvContr (R := c3c4R) (C := c3c4C) (S₁ := c3c4R) (S₂ := c3c4C)
          (by decide) (by decide) (by decide) (by decide)
          (c3c4HC mL) (c3c4HC mB) (c3c4HC mR))))

/-- Helper: merge two disjoint `subExpr` blocks into one `subExpr` via Fubini + `finsetProdExpr` permutation! -/
private lemma subExpr_mul_merge {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (A₁ A₂ : Finset E) (O₁ O₂ O : Finset L) (W : Finset L)
    (hO₁ : O₁ ⊆ A₁.biUnion inc) (hO₂ : O₂ ⊆ A₂.biUnion inc) (hO : O ⊆ (A₁ ∪ A₂).biUnion inc)
    (hDisjE : Disjoint A₁ A₂)
    (hDisj1 : Disjoint (A₁.biUnion inc \ O₁) (A₂.biUnion inc))
    (hDisj2 : Disjoint (A₁.biUnion inc) (A₂.biUnion inc \ O₂))
    (hW : ((A₁.biUnion inc \ O₁) ∪ (A₂.biUnion inc \ O₂)) ∪ W = (A₁ ∪ A₂).biUnion inc \ O)
    (hOut : (O₁ ∪ O₂) \ W = O) (m : Bool) :
    GenInvTNEq inc Prem
      (.cast hOut (.sumOut W (.mul (subExpr inc A₁ O₁ hO₁ m) (subExpr inc A₂ O₂ hO₂ m))))
      (subExpr inc (A₁ ∪ A₂) O hO m) := by
  unfold subExpr
  have hD1' : Disjoint (A₂.biUnion inc \ (A₂.biUnion inc \ O₂)) (A₁.biUnion inc \ O₁) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset hDisj1.symm
  have hD2' : Disjoint (A₁.biUnion inc) (A₂.biUnion inc \ O₂) := hDisj2
  have hPull1 := (GenInvTNEq.sumOut_mul_pull_right (Prem := Prem) (A₁.biUnion inc \ O₁) hD1'
    (finsetProdExpr inc A₁ m) (.sumOut (A₂.biUnion inc \ O₂) (finsetProdExpr inc A₂ m))).symm
  have hPull2 := (GenInvTNEq.sumOut_mul_pull_left (Prem := Prem) (A₂.biUnion inc \ O₂) hD2'
    (finsetProdExpr inc A₁ m) (finsetProdExpr inc A₂ m)).symm
  -- Merge `mul (finsetProdExpr A₁ m) (finsetProdExpr A₂ m) = finsetProdExpr (A₁ ∪ A₂) m`!
  have hMergeFP : GenInvTNEq inc Prem
      (.mul (finsetProdExpr inc A₁ m) (finsetProdExpr inc A₂ m))
      (.cast (by rw [Finset.union_biUnion]) (finsetProdExpr inc (A₁ ∪ A₂) m)) := by
    have hPerm : (A₁ ∪ A₂).toList.Perm (A₁.toList ++ A₂.toList) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr ?_
      · rw [List.nodup_append]
        refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
        intro e₁ he1 e₂ he2 hEq; subst hEq
        exact Finset.disjoint_left.mp hDisjE (Finset.mem_toList.mp he1) (Finset.mem_toList.mp he2)
      · intro e; simp
    have hM1 := (finsetProdExprMixed_const (inc := inc) (Prem := Prem) (A₁ ∪ A₂) m).symm
    have hM2 : GenInvTNEq inc Prem (finsetProdExprMixed inc (A₁ ∪ A₂) (fun _ => m))
        (.cast (by rw [Finset.union_biUnion])
          (.mul (finsetProdExprMixed inc A₁ (fun _ => m)) (finsetProdExprMixed inc A₂ (fun _ => m)))) := by
      unfold finsetProdExprMixed
      refine ((GenInvTNEq.cast_congr _ (listProdExprMixed_perm (Prem := Prem) (fun _ => m) hPerm)).trans
        (.cast_cast _ _ _)).trans ?_
      refine ((GenInvTNEq.cast_congr _ (listProdExprMixed_append (Prem := Prem) (fun _ => m) A₁.toList A₂.toList)).trans
        (.cast_cast _ _ _)).trans ?_
      have p3 : GenInvTNEq inc Prem
          (.mul (listProdExprMixed inc (fun _ => m) A₁.toList) (listProdExprMixed inc (fun _ => m) A₂.toList))
          (.cast (by rw [Finset.toList_toFinset, Finset.toList_toFinset])
            (.mul (.cast (by rw [Finset.toList_toFinset]) (listProdExprMixed inc (fun _ => m) A₁.toList))
                  (.cast (by rw [Finset.toList_toFinset]) (listProdExprMixed inc (fun _ => m) A₂.toList)))) :=
        GenInvTNEq.cast_move_right _
          (((GenInvTNEq.mul_cast_left (Prem := Prem) (by rw [Finset.toList_toFinset])
              (listProdExprMixed inc (fun _ => m) A₁.toList)
              (.cast (by rw [Finset.toList_toFinset]) (listProdExprMixed inc (fun _ => m) A₂.toList))).trans
            (.cast_congr _ (.mul_cast_right (by rw [Finset.toList_toFinset])
              (listProdExprMixed inc (fun _ => m) A₁.toList) (listProdExprMixed inc (fun _ => m) A₂.toList)))).trans
            (.cast_cast _ _ _)).symm
      exact (GenInvTNEq.cast_congr _ p3).trans (.cast_cast _ _ _)
    have hMRev : GenInvTNEq inc Prem (finsetProdExpr inc (A₁ ∪ A₂) m)
        (.cast (by rw [Finset.union_biUnion]) (.mul (finsetProdExpr inc A₁ m) (finsetProdExpr inc A₂ m))) :=
      hM1.trans (hM2.trans (.cast_congr _ (.mul_congr (finsetProdExprMixed_const A₁ m) (finsetProdExprMixed_const A₂ m))))
    exact GenInvTNEq.cast_move_right _ hMRev.symm
  have hW' : (A₂.biUnion inc \ O₂) ∪ ((A₁.biUnion inc \ O₁) ∪ W) = (A₁ ∪ A₂).biUnion inc \ O := by
    rw [← hW]; ext l; simp only [Finset.mem_union]
    exact ⟨fun h => by rcases h with h2 | h1 | h3; exact Or.inl (Or.inr h2); exact Or.inl (Or.inl h1); exact Or.inr h3,
           fun h => by rcases h with (h1 | h2) | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩
  refine (((GenInvTNEq.cast_congr hOut (.sumOut_congr W
    ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_cast_right _ _ _))))).trans
    ((GenInvTNEq.cast_congr hOut ((GenInvTNEq.sumOut_congr W (.cast_cast _ _ _)).trans
      (.sumOut_cast _ W _))).trans (.cast_cast _ _ _)))).trans ?_
  refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr W (GenInvTNEq.cast_move_right _ hPull1)).trans
    ((GenInvTNEq.sumOut_cast _ W _).trans (.cast_congr _ (.sumOut_sumOut _ W _))))).trans
    ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans ?_
  refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (GenInvTNEq.cast_move_right _ hPull2)).trans
    ((GenInvTNEq.sumOut_cast _ _ _).trans (.cast_congr _ (.sumOut_sumOut _ _ _))))).trans
    ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _))).trans ?_
  refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hMergeFP).trans
    (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
  exact sumOut_cast_set hW' _ (Finset.sdiff_sdiff_eq_self hO) _

/-- Step 1 & 5 of `15a.md` §7: collapse monochromatic `c3c4InvState m m m m m` to `fullExpr c3c4Inc m`. -/
private lemma c3c4InvState_collapse (m : Bool) :
    GenInvTNEq c3c4Inc c3c4Prem (c3c4InvState m m m m m) (fullExpr c3c4Inc m) := by
  unfold c3c4InvState
  have hSelf := GenInvTNEq.genInv_self (Prem := c3c4Prem)
    (by decide : Disjoint c3c4R c3c4C) (c3c4HC m)
  have hY : GenInvTNEq c3c4Inc c3c4Prem (c3c4Y m) (subExpr c3c4Inc {2} {1, 2} (by decide) m) := by
    unfold c3c4Y subExpr
    have hFP : GenInvTNEq c3c4Inc c3c4Prem (finsetProdExpr c3c4Inc {2} m)
        (.cast (by decide) (.factor (2 : Fin 6) m)) := by
      have hP := GenInvTNEq.finsetProdExpr_eq_listProd (inc := c3c4Inc) (Prem := c3c4Prem)
        ({2} : Finset (Fin 6)) m [2] (by simp) (by decide)
      dsimp only [listProdExpr] at hP
      refine hP.trans ?_
      refine (GenInvTNEq.cast_congr _ (.cast_congr _
        (((GenInvTNEq.mul_cast_right _ _ _).trans (.cast_congr _ (.mul_one _))).trans (.cast_cast _ _ _)))).trans ?_
      exact (GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)
    have hR : GenInvTNEq c3c4Inc c3c4Prem
        (.cast (Finset.sdiff_sdiff_eq_self (by decide : ({1, 2} : Finset (Fin 7)) ⊆ ({2} : Finset (Fin 6)).biUnion c3c4Inc))
          (.sumOut (({2} : Finset (Fin 6)).biUnion c3c4Inc \ {1, 2}) (finsetProdExpr c3c4Inc {2} m)))
        (.cast (by decide) (.factor (2 : Fin 6) m)) :=
      (sumOut_cast_set (by decide : ({2} : Finset (Fin 6)).biUnion c3c4Inc \ {1, 2} = ∅)
        (Finset.sdiff_sdiff_eq_self (by decide)) (by decide) (finsetProdExpr c3c4Inc {2} m)).trans
        ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_empty _).trans (.cast_congr _ hFP))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))
    exact hR.symm
  -- Merge `(subExpr {2} {1, 2}) * (subExpr {1, 3, 4} {0, 1, 3, 5})` via `subExpr_mul_merge` with `W = ∅`:
  have hYU : GenInvTNEq c3c4Inc c3c4Prem
      (.mul (subExpr c3c4Inc {2} {1, 2} (by decide) m) (c3c4U m))
      (.cast (by decide) (subExpr c3c4Inc ({2} ∪ {1, 3, 4}) {0, 1, 2, 3, 5} (by decide) m)) := by
    have hM := subExpr_mul_merge (inc := c3c4Inc) (Prem := c3c4Prem)
      {2} {1, 3, 4} {1, 2} {0, 1, 3, 5} {0, 1, 2, 3, 5} ∅
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
    let e0 := TNExpr.mul (subExpr c3c4Inc {2} {1, 2} (by decide) m) (c3c4U m)
    have a1 : GenInvTNEq c3c4Inc c3c4Prem e0
        (.cast (Finset.sdiff_empty (s := ({1, 2} : Finset (Fin 7)) ∪ {0, 1, 3, 5})) (.sumOut ∅ e0)) :=
      GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_empty e0).symm
    exact a1.trans ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ hM))
  -- Merge `(subExpr ({2} ∪ {1, 3, 4}) {0, 1, 2, 3, 5}) * (subExpr {0, 5} {0, 2, 3, 5})` with `W = {0, 1, 2, 3, 5}` -> `fullExpr`!
  have hAll := subExpr_mul_merge (inc := c3c4Inc) (Prem := c3c4Prem)
    ({2} ∪ {1, 3, 4}) {0, 5} {0, 1, 2, 3, 5} {0, 2, 3, 5} ∅ {0, 1, 2, 3, 5}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have hFullEq : GenInvTNEq c3c4Inc c3c4Prem
      (subExpr c3c4Inc (({2} ∪ {1, 3, 4}) ∪ {0, 5}) ∅ (by decide) m) (fullExpr c3c4Inc m) := by
    have hU : (({2} ∪ {1, 3, 4}) ∪ {0, 5} : Finset (Fin 6)) = Finset.univ := by decide
    have hSub : ∀ (A₁ A₂ : Finset (Fin 6)) (hA : A₁ = A₂)
        (h1 : ∅ ⊆ A₁.biUnion c3c4Inc) (h2 : ∅ ⊆ A₂.biUnion c3c4Inc),
        GenInvTNEq c3c4Inc c3c4Prem (subExpr c3c4Inc A₁ ∅ h1 m) (subExpr c3c4Inc A₂ ∅ h2 m) := by
      intro A₁ A₂ hA _ _; subst hA; exact .refl _
    exact hSub _ _ hU _ _
  refine (GenInvTNEq.cast_congr (by decide)
    (.sumOut_congr ({0, 1, 2, 3, 5} : Finset (Fin 7))
      (.mul_congr (.mul_congr hY (.refl (c3c4U m))) hSelf))).trans ?_
  unfold c3c4HC
  refine (GenInvTNEq.cast_congr _ (.sumOut_congr ({0, 1, 2, 3, 5} : Finset (Fin 7))
    (.mul_congr hYU (.refl _)))).trans ?_
  refine ((GenInvTNEq.cast_congr _ (.sumOut_congr _ ((GenInvTNEq.mul_cast_left _ _ _).trans
    (.cast_congr _ (.mul_cast_right _ _ _))))).trans
    ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ (.cast_cast _ _ _)).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _))).trans ?_
  exact hAll.trans hFullEq

/-- Step 2 of `15a.md` §7 (`hc_cut_push_y`): push `y` onto left flank, swap `hyc`, pull `y` back out! -/
private lemma hc_cut_push_y (mB mR mU : Bool) :
    GenInvTNEq c3c4Inc c3c4Prem
      (c3c4InvState false mB mR false mU)
      (c3c4InvState true mB mR true mU) := by
  -- Helper: push `y m` and `sumOut {2}` onto the left flank `hcBody m` -> `subExpr {0, 2, 5} {0, 1, 3, 5} m`!
  have hPush : ∀ m : Bool,
      GenInvTNEq c3c4Inc c3c4Prem (c3c4InvState m mB mR m mU)
        (.cast (by decide)
          (.sumOut ({0, 1, 3, 5} : Finset (Fin 7))
            (.mul (c3c4U mU)
              (.genInvContr (R := c3c4R) (C := c3c4C) (S₁ := ({1} : Finset (Fin 7))) (S₂ := c3c4C)
                (by decide) (by decide) (by decide) (by decide)
                (.cast (by decide) (subExpr c3c4Inc {0, 2, 5} {0, 1, 3, 5} (by decide) m))
                (c3c4HC mB) (c3c4HC mR))))) := by
    intro m
    unfold c3c4InvState
    set G := TNExpr.genInvContr (R := c3c4R) (C := c3c4C) (S₁ := c3c4R) (S₂ := c3c4C)
      (by decide) (by decide) (by decide) (by decide) (c3c4HC m) (c3c4HC mB) (c3c4HC mR)
    -- Reorder `(y * U) * G` to `U * (y * G)`:
    have hReord : GenInvTNEq c3c4Inc c3c4Prem (.mul (.mul (c3c4Y m) (c3c4U mU)) G)
        (.cast (by decide) (.mul (c3c4U mU) (.mul (c3c4Y m) G))) := by
      refine (GenInvTNEq.mul_congr (.mul_comm (c3c4Y m) (c3c4U mU)) (.refl G)).trans ?_
      exact ((GenInvTNEq.mul_cast_left _ _ _).trans (.cast_congr _ (.mul_assoc (c3c4U mU) (c3c4Y m) G))).trans
        (.cast_cast _ _ _)
    -- Split `sumOut {0,1,2,3,5}` into `sumOut {0,1,3,5} (sumOut {2} ...)` and pull `sumOut {2}` past `U` (`2 ∉ {0,1,3,5}`)!
    have hWsp : ({2} : Finset (Fin 7)) ∪ {0, 1, 3, 5} = {0, 1, 2, 3, 5} := by decide
    have hPullU := GenInvTNEq.sumOut_mul_pull_left (Prem := c3c4Prem) ({2} : Finset (Fin 7))
      (by decide : Disjoint ({0, 1, 3, 5} : Finset (Fin 7)) {2}) (c3c4U mU) (.mul (c3c4Y m) G)
    -- Push `y` then `sumOut {2}` onto left flank of `G`:
    have hGL := GenInvTNEq.genInv_mul_left (Prem := c3c4Prem)
      (by decide : Disjoint c3c4R c3c4C) (by decide : Disjoint c3c4R c3c4C)
      (by decide : Disjoint c3c4R c3c4C) (by decide : Disjoint c3c4R c3c4C)
      (by decide : Disjoint ({1, 2} : Finset (Fin 7)) c3c4C)
      (by decide : Disjoint ({1, 2} : Finset (Fin 7)) c3c4C)
      (c3c4Y m) (c3c4HC m) (c3c4HC mB) (c3c4HC mR)
    have hGS := GenInvTNEq.genInv_sumOut_left (Prem := c3c4Prem)
      (by decide : Disjoint c3c4R c3c4C)
      (Finset.disjoint_union_left.mpr ⟨by decide, by decide⟩)
      (by decide : Disjoint c3c4R c3c4C)
      (Finset.disjoint_union_left.mpr ⟨by decide, by decide⟩)
      ({2} : Finset (Fin 7)) (by decide) (by decide)
      (.cast (Finset.union_assoc ({1, 2} : Finset (Fin 7)) c3c4R c3c4C).symm (.mul (c3c4Y m) (c3c4HC m)))
      (c3c4HC mB) (c3c4HC mR)
    have hS1Eq : (({1, 2} : Finset (Fin 7)) ∪ c3c4R) \ {2} = {1} := by decide
    set flankL : TNExpr c3c4Inc ((({1, 2} : Finset (Fin 7)) ∪ c3c4R) \ {2} ∪ c3c4C) :=
      .cast (by decide)
        (.sumOut ({2} : Finset (Fin 7))
          (.cast (Finset.union_assoc ({1, 2} : Finset (Fin 7)) c3c4R c3c4C).symm (.mul (c3c4Y m) (c3c4HC m))))
    have hGCast := genInvContr_cast_S1 (Prem := c3c4Prem) hS1Eq
      (by decide : Disjoint c3c4R c3c4C)
      (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_union_left.mpr ⟨by decide, by decide⟩))
      (by decide : Disjoint c3c4R c3c4C)
      (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_union_left.mpr ⟨by decide, by decide⟩))
      (by decide) (by decide)
      (by decide : ((({1, 2} : Finset (Fin 7)) ∪ c3c4R) \ {2}) ∪ c3c4C = ({1, 2} ∪ (c3c4R ∪ c3c4C)) \ {2})
      (by decide : ({1} : Finset (Fin 7)) ∪ c3c4C = ({1, 2} ∪ (c3c4R ∪ c3c4C)) \ {2})
      flankL (c3c4HC mB) (c3c4HC mR)
    -- Merge left flank `sumOut {2} (y * hc)` into `subExpr {0, 2, 5} {0, 1, 3, 5} m`!
    have hYSub : GenInvTNEq c3c4Inc c3c4Prem (c3c4Y m) (subExpr c3c4Inc {2} {1, 2} (by decide) m) := by
      unfold c3c4Y subExpr
      have hFP : GenInvTNEq c3c4Inc c3c4Prem (finsetProdExpr c3c4Inc {2} m)
          (.cast (by decide) (.factor (2 : Fin 6) m)) := by
        have hP := GenInvTNEq.finsetProdExpr_eq_listProd (inc := c3c4Inc) (Prem := c3c4Prem)
          ({2} : Finset (Fin 6)) m [2] (by simp) (by decide)
        dsimp only [listProdExpr] at hP
        refine hP.trans ?_
        refine (GenInvTNEq.cast_congr _ (.cast_congr _
          (((GenInvTNEq.mul_cast_right _ _ _).trans (.cast_congr _ (.mul_one _))).trans (.cast_cast _ _ _)))).trans ?_
        exact (GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)
      exact ((sumOut_cast_set (by decide : ({2} : Finset (Fin 6)).biUnion c3c4Inc \ {1, 2} = ∅)
        (Finset.sdiff_sdiff_eq_self (by decide)) (by decide) (finsetProdExpr c3c4Inc {2} m)).trans
        ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_empty _).trans (.cast_congr _ hFP))).trans
          ((GenInvTNEq.cast_congr _ (.cast_cast _ _ _)).trans (.cast_cast _ _ _)))).symm
    have hMergeHYC := subExpr_mul_merge (inc := c3c4Inc) (Prem := c3c4Prem)
      {2} {0, 5} {1, 2} {0, 2, 3, 5} {0, 1, 3, 5} {2}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
    have hSet205 : ({2} ∪ {0, 5} : Finset (Fin 6)) = {0, 2, 5} := by decide
    have hHYC_sub : GenInvTNEq c3c4Inc c3c4Prem
        (subExpr c3c4Inc ({2} ∪ {0, 5}) {0, 1, 3, 5} (by decide) m)
        (subExpr c3c4Inc {0, 2, 5} {0, 1, 3, 5} (by decide) m) := by
      have hAux : ∀ (A₁ A₂ : Finset (Fin 6)) (hA : A₁ = A₂)
          (h1 : ({0, 1, 3, 5} : Finset (Fin 7)) ⊆ A₁.biUnion c3c4Inc)
          (h2 : ({0, 1, 3, 5} : Finset (Fin 7)) ⊆ A₂.biUnion c3c4Inc),
          GenInvTNEq c3c4Inc c3c4Prem (subExpr c3c4Inc A₁ {0, 1, 3, 5} h1 m) (subExpr c3c4Inc A₂ {0, 1, 3, 5} h2 m) := by
        intro A₁ A₂ hA _ _; subst hA; exact .refl _
      exact hAux _ _ hSet205 _ _
    have hFlankEq : GenInvTNEq c3c4Inc c3c4Prem
        (.cast (by rw [hS1Eq]) flankL)
        (.cast (by decide) (subExpr c3c4Inc {0, 2, 5} {0, 1, 3, 5} (by decide) m)) := by
      unfold flankL c3c4HC
      refine (((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
      refine (((GenInvTNEq.cast_congr _ (.sumOut_congr _
        ((GenInvTNEq.mul_congr hYSub (.refl _)).trans (.mul_cast_right _ _ _)))).trans
        (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
      exact ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ hMergeHYC)).trans (.cast_congr _ hHYC_sub)
    have hInnerG : GenInvTNEq c3c4Inc c3c4Prem (.sumOut ({2} : Finset (Fin 7)) (.mul (c3c4Y m) G))
        (.cast (by decide)
          (.genInvContr (R := c3c4R) (C := c3c4C) (S₁ := ({1} : Finset (Fin 7))) (S₂ := c3c4C)
            (by decide) (by decide) (by decide) (by decide)
            (.cast (by decide) (subExpr c3c4Inc {0, 2, 5} {0, 1, 3, 5} (by decide) m))
            (c3c4HC mB) (c3c4HC mR))) :=
      (((GenInvTNEq.sumOut_congr ({2} : Finset (Fin 7)) hGL).trans (.sumOut_cast _ _ _)).trans
        ((GenInvTNEq.cast_congr _ hGS).trans (.cast_cast _ _ _))).trans
        (hGCast.trans (.cast_congr _ (.genInv_congr _ _ _ _ hFlankEq (.refl _) (.refl _))))
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr _ hReord)).trans
      (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
    refine ((sumOut_cast_set hWsp.symm (by decide) (by decide) (.mul (c3c4U mU) (.mul (c3c4Y m) G))).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _
        (GenInvTNEq.sumOut_sumOut ({2} : Finset (Fin 7)) {0, 1, 3, 5} _).symm)).trans (.cast_cast _ _ _))).trans ?_
    refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hPullU).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
    exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
      ((GenInvTNEq.mul_congr (.refl (c3c4U mU)) hInnerG).trans (.mul_cast_right _ _ _))).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
  have hSwapHYC : GenInvTNEq c3c4Inc c3c4Prem
      (subExpr c3c4Inc {0, 2, 5} {0, 1, 3, 5} (by decide) false)
      (subExpr c3c4Inc {0, 2, 5} {0, 1, 3, 5} (by decide) true) :=
    .premiseSwap (by simp [c3c4Prem]) (by decide)
  exact (hPush false).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _)
      (.genInv_congr _ _ _ _ (.cast_congr _ hSwapHYC) (.refl _) (.refl _))))).trans
      (hPush true).symm)

/-- Step 3 of `15a.md` §7 (`hc_cut_push_xab` + `hc_right_three_swaps`):
push `U = x(ab)` onto right flank, perform the 3 swaps `hxab → hxa⁻¹ → hxac`, pull `U` back out! -/
private lemma hc_cut_push_xab_and_three_swaps (mL mB my : Bool) :
    GenInvTNEq c3c4Inc c3c4Prem
      (c3c4InvState mL mB false my false)
      (c3c4InvState mL mB true my true) := by
  -- Helper: push `U m` and `sumOut {0, 3, 5}` onto right flank `hcBody m` -> `subExpr {0, 1, 3, 4, 5} {1, 2} m`!
  have hPush : ∀ m : Bool,
      GenInvTNEq c3c4Inc c3c4Prem (c3c4InvState mL mB m my m)
        (.cast (by decide)
          (.sumOut ({1, 2} : Finset (Fin 7))
            (.mul (c3c4Y my)
              (.genInvContr (R := c3c4R) (C := c3c4C) (S₁ := c3c4R) (S₂ := ({1} : Finset (Fin 7)))
                (by decide) (by decide) (by decide) (by decide)
                (c3c4HC mL) (c3c4HC mB)
                (.cast (by decide) (subExpr c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) m)))))) := by
    intro m
    unfold c3c4InvState
    set G := TNExpr.genInvContr (R := c3c4R) (C := c3c4C) (S₁ := c3c4R) (S₂ := c3c4C)
      (by decide) (by decide) (by decide) (by decide) (c3c4HC mL) (c3c4HC mB) (c3c4HC m)
    -- Reorder `(y * U) * G` to `y * (G * U)`:
    have hReord : GenInvTNEq c3c4Inc c3c4Prem (.mul (.mul (c3c4Y my) (c3c4U m)) G)
        (.cast (by decide) (.mul (c3c4Y my) (.mul G (c3c4U m)))) :=
      ((GenInvTNEq.mul_assoc (c3c4Y my) (c3c4U m) G).trans
        (.cast_congr _ ((GenInvTNEq.mul_congr (.refl _) (.mul_comm (c3c4U m) G)).trans
          (.mul_cast_right _ _ _)))).trans (.cast_cast _ _ _)
    -- Split `sumOut {0,1,2,3,5}` into `sumOut {1,2} (sumOut {0,3,5} ...)` and pull `sumOut {0,3,5}` past `y`!
    have hWsp : ({0, 3, 5} : Finset (Fin 7)) ∪ {1, 2} = {0, 1, 2, 3, 5} := by decide
    have hPullY := GenInvTNEq.sumOut_mul_pull_left (Prem := c3c4Prem) ({0, 3, 5} : Finset (Fin 7))
      (by decide : Disjoint ({1, 2} : Finset (Fin 7)) {0, 3, 5}) (c3c4Y my) (.mul G (c3c4U m))
    -- Push `U` then `sumOut {0, 3, 5}` onto right flank of `G`:
    have hGR := GenInvTNEq.genInv_mul_right (Prem := c3c4Prem)
      (by decide : Disjoint c3c4R c3c4C) (by decide : Disjoint c3c4R c3c4C)
      (by decide : Disjoint c3c4R c3c4C) (by decide : Disjoint c3c4R c3c4C)
      (by decide : Disjoint c3c4R ({0, 1, 3, 5} : Finset (Fin 7)))
      (by decide : Disjoint c3c4R ({0, 1, 3, 5} : Finset (Fin 7)))
      (c3c4HC mL) (c3c4HC mB) (c3c4HC m) (c3c4U m)
    have hGS := GenInvTNEq.genInv_sumOut_right (Prem := c3c4Prem)
      (by decide : Disjoint c3c4R c3c4C) (by decide : Disjoint c3c4R c3c4C)
      (Finset.disjoint_union_right.mpr ⟨by decide, by decide⟩)
      (Finset.disjoint_union_right.mpr ⟨by decide, by decide⟩)
      ({0, 3, 5} : Finset (Fin 7)) (by decide) (by decide)
      (c3c4HC mL) (c3c4HC mB)
      (.cast (Finset.union_assoc c3c4R c3c4C ({0, 1, 3, 5} : Finset (Fin 7))) (.mul (c3c4HC m) (c3c4U m)))
    have hS2Eq : (c3c4C ∪ ({0, 1, 3, 5} : Finset (Fin 7))) \ {0, 3, 5} = {1} := by decide
    set flankR : TNExpr c3c4Inc (c3c4R ∪ (c3c4C ∪ ({0, 1, 3, 5} : Finset (Fin 7))) \ {0, 3, 5}) :=
      .cast (by decide)
        (.sumOut ({0, 3, 5} : Finset (Fin 7))
          (.cast (Finset.union_assoc c3c4R c3c4C ({0, 1, 3, 5} : Finset (Fin 7))) (.mul (c3c4HC m) (c3c4U m))))
    have hGCast := genInvContr_cast_S2 (Prem := c3c4Prem) hS2Eq
      (by decide : Disjoint c3c4R c3c4C) (by decide : Disjoint c3c4R c3c4C)
      (Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨by decide, by decide⟩))
      (Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨by decide, by decide⟩))
      (by decide) (by decide)
      (by decide : c3c4R ∪ (c3c4C ∪ ({0, 1, 3, 5} : Finset (Fin 7))) \ {0, 3, 5} = ((c3c4R ∪ c3c4C) ∪ {0, 1, 3, 5}) \ {0, 3, 5})
      (by decide : c3c4R ∪ ({1} : Finset (Fin 7)) = ((c3c4R ∪ c3c4C) ∪ {0, 1, 3, 5}) \ {0, 3, 5})
      (c3c4HC mL) (c3c4HC mB) flankR
    -- Merge right flank `sumOut {0, 3, 5} (hc * U)` into `subExpr {0, 1, 3, 4, 5} {1, 2} m`!
    have hMergeR := subExpr_mul_merge (inc := c3c4Inc) (Prem := c3c4Prem)
      {0, 5} {1, 3, 4} {0, 2, 3, 5} {0, 1, 3, 5} {1, 2} {0, 3, 5}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
    have hSet5 : ({0, 5} ∪ {1, 3, 4} : Finset (Fin 6)) = {0, 1, 3, 4, 5} := by decide
    have h5_sub : GenInvTNEq c3c4Inc c3c4Prem
        (subExpr c3c4Inc ({0, 5} ∪ {1, 3, 4}) {1, 2} (by decide) m)
        (subExpr c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) m) := by
      have hAux : ∀ (A₁ A₂ : Finset (Fin 6)) (hA : A₁ = A₂)
          (h1 : ({1, 2} : Finset (Fin 7)) ⊆ A₁.biUnion c3c4Inc)
          (h2 : ({1, 2} : Finset (Fin 7)) ⊆ A₂.biUnion c3c4Inc),
          GenInvTNEq c3c4Inc c3c4Prem (subExpr c3c4Inc A₁ {1, 2} h1 m) (subExpr c3c4Inc A₂ {1, 2} h2 m) := by
        intro A₁ A₂ hA _ _; subst hA; exact .refl _
      exact hAux _ _ hSet5 _ _
    have hFlankEq : GenInvTNEq c3c4Inc c3c4Prem
        (.cast (by rw [hS2Eq]) flankR)
        (.cast (by decide) (subExpr c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) m)) := by
      unfold flankR c3c4HC
      refine (((GenInvTNEq.cast_cast _ _ _).trans (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
      refine (((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_cast_left _ _ _))).trans
        (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
      exact ((GenInvTNEq.cast_cast _ _ _).symm.trans (.cast_congr _ hMergeR)).trans (.cast_congr _ h5_sub)
    have hInnerG : GenInvTNEq c3c4Inc c3c4Prem (.sumOut ({0, 3, 5} : Finset (Fin 7)) (.mul G (c3c4U m)))
        (.cast (by decide)
          (.genInvContr (R := c3c4R) (C := c3c4C) (S₁ := c3c4R) (S₂ := ({1} : Finset (Fin 7)))
            (by decide) (by decide) (by decide) (by decide)
            (c3c4HC mL) (c3c4HC mB)
            (.cast (by decide) (subExpr c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) m)))) :=
      (((GenInvTNEq.sumOut_congr ({0, 3, 5} : Finset (Fin 7)) hGR).trans (.sumOut_cast _ _ _)).trans
        ((GenInvTNEq.cast_congr _ hGS).trans (.cast_cast _ _ _))).trans
        (hGCast.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) hFlankEq)))
    refine (((GenInvTNEq.cast_congr _ (.sumOut_congr _ hReord)).trans
      (.cast_congr _ (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
    refine ((sumOut_cast_set hWsp.symm (by decide) (by decide) (.mul (c3c4Y my) (.mul G (c3c4U m)))).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _
        (GenInvTNEq.sumOut_sumOut ({0, 3, 5} : Finset (Fin 7)) {1, 2} _).symm)).trans (.cast_cast _ _ _))).trans ?_
    refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hPullY).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)).trans ?_
    exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
      ((GenInvTNEq.mul_congr (.refl (c3c4Y my)) hInnerG).trans (.mul_cast_right _ _ _))).trans
      (.sumOut_cast _ _ _))).trans (.cast_cast _ _ _)
  -- Three monochromatic premise swaps on the right flank `{0, 1, 3, 4, 5}`: `hxab`, `hxa` (rev), `hxac`!
  let col0 : Fin 6 → Bool := fun _ => false
  let col1 : Fin 6 → Bool := fun e => decide (e ∈ ({0, 1, 3, 4} : Finset (Fin 6)))
  let col2 : Fin 6 → Bool := fun e => decide (e = 4)
  let col3 : Fin 6 → Bool := fun _ => true
  have hSw1 : GenInvTNEq c3c4Inc c3c4Prem
      (subExprMixed c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) col0)
      (subExprMixed c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) col1) :=
    subExprMixed_switch_step (by decide) (by decide) (by decide)
      (A := {0, 1, 3, 4}) (O := {1, 2, 5, 6}) (b := false)
      (by simp [c3c4Prem]) (by decide) (by decide)
      (fun e he => by fin_cases e <;> simp [col0] at he ⊢)
      (fun e he => by fin_cases e <;> simp [col1] at he ⊢)
      (fun e he => by fin_cases e <;> simp [col0, col1] at he ⊢)
  have hSw2 : GenInvTNEq c3c4Inc c3c4Prem
      (subExprMixed c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) col1)
      (subExprMixed c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) col2) :=
    subExprMixed_switch_step (by decide) (by decide) (by decide)
      (A := {0, 1, 3}) (O := {1, 2, 4, 6}) (b := true)
      (by simp [c3c4Prem]) (by decide) (by decide)
      (fun e he => by fin_cases e <;> simp [col1] at he ⊢)
      (fun e he => by fin_cases e <;> simp [col2] at he ⊢)
      (fun e he => by fin_cases e <;> simp [col1, col2] at he ⊢)
  have hSw3 : GenInvTNEq c3c4Inc c3c4Prem
      (subExprMixed c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) col2)
      (subExprMixed c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) col3) :=
    subExprMixed_switch_step (by decide) (by decide) (by decide)
      (A := {0, 1, 3, 5}) (O := {1, 2, 4, 5}) (b := false)
      (by simp [c3c4Prem]) (by decide) (by decide)
      (fun e he => by fin_cases e <;> simp [col2] at he ⊢)
      (fun e he => by fin_cases e <;> simp [col3] at he ⊢)
      (fun e he => by fin_cases e <;> simp [col2, col3] at he ⊢)
  have hRightSwap : GenInvTNEq c3c4Inc c3c4Prem
      (subExpr c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) false)
      (subExpr c3c4Inc {0, 1, 3, 4, 5} {1, 2} (by decide) true) :=
    (subExprMixed_const {0, 1, 3, 4, 5} {1, 2} (by decide) false).symm.trans
      (hSw1.trans (hSw2.trans (hSw3.trans (subExprMixed_const {0, 1, 3, 4, 5} {1, 2} (by decide) true))))
  exact (hPush false).trans
    ((GenInvTNEq.cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _)
      (.genInv_congr _ _ _ _ (.refl _) (.refl _) (.cast_congr _ hRightSwap))))).trans
      (hPush true).symm)

/-- **HEADLINE THEOREM 2D (`c3c4_unobservedHub_genInvTNEq`, `15a.md` §7):**
Explicit pure `GenInvTNEq` compilation of Module `#132`'s 5-input unobserved-hub `C₃ ∨ C₄`
singular grid example (`c3c4Prem`), using one asymmetric rectangular inner inverse (`R = {2}`, `C = {0, 3, 5}`)! -/
theorem c3c4_unobservedHub_genInvTNEq :
    GenInvTNEq c3c4Inc c3c4Prem
      (fullExpr c3c4Inc false) (fullExpr c3c4Inc true) := by
  have hBodySwap : GenInvTNEq c3c4Inc c3c4Prem (c3c4HC false) (c3c4HC true) :=
    .cast_congr _ (.premiseSwap (by simp [c3c4Prem]) (by decide))
  have hSwapBody : GenInvTNEq c3c4Inc c3c4Prem
      (c3c4InvState true false true true true)
      (c3c4InvState true true true true true) := by
    unfold c3c4InvState
    exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _)
      (.genInv_congr _ _ _ _ (.refl _) hBodySwap (.refl _))))
  exact (c3c4InvState_collapse false).symm.trans
    ((hc_cut_push_y false false false).trans
      ((hc_cut_push_xab_and_three_swaps true false true).trans
        (hSwapBody.trans (c3c4InvState_collapse true))))

/-- Monotonicity corollary for the zero-feedback-cut augmented family `c3c4PremNoCut` (`15a.md` §7). -/
theorem c3c4_unobservedHub_noCut_genInvTNEq :
    GenInvTNEq c3c4Inc c3c4PremNoCut
      (fullExpr c3c4Inc false) (fullExpr c3c4Inc true) :=
  GenInvTNEq.mono (by intro p hp; exact Finset.mem_union_left _ hp) c3c4_unobservedHub_genInvTNEq

end ClosedLobesAndGrid

/-! ==========================================================================
## Part 3 — Universal Causal District-Guard Realization of Internally-Connected Hypergraphs
========================================================================== -/

section UniversalGuardRealization

open CausalModel GeneralizedQ PartialScope TCCompleteness
open TransferCalculus hiding paSet
open TCSyntacticGraphSeparation TCAllDomainGoal2AComplete
open TCRationalTransportAndFieldAffRelNoGo

/-! ### 3a. Two-Layer Owned-Incidence ADMG & District-Guard Equivalence (`15a-guard-realization.md`) -/

/-- Observed vertex type `E ⊕ L` of the two-layer owned-incidence ADMG:
`Sum.inl e` is the site-output vertex `v_e`, `Sum.inr l` is the leg vertex `h_l`. -/
abbrev OwnedV (E L : Type) : Type := E ⊕ L

/-- Directed edges of the owned-incidence ADMG: `h_l → v_e` for every incident non-owner site `e`,
and also `h_l → v_{owner l}` when `owner l` is the sole site incident to `l`. -/
def ownedDir {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (x y : OwnedV E L) : Prop :=
  match x, y with
  | Sum.inr l, Sum.inl e => l ∈ inc e ∧ (e ≠ owner l ∨ ∀ e' : E, l ∈ inc e' → e' = owner l)
  | _, _ => False

instance {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) : DecidableRel (ownedDir inc owner) := by
  intro x y; cases x <;> cases y <;> unfold ownedDir <;> infer_instance

/-- The explicit two-layer semi-Markovian ADMG `ownedIncidenceADMG inc owner` (`15a-guard-realization.md`). -/
def ownedIncidenceADMG {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) : SemiMarkovianGraph (OwnedV E L) L where
  dir := ownedDir inc owner
  decDir := inferInstance
  uChild₁ := Sum.inr
  uChild₂ := fun l => Sum.inl (owner l)
  uChild_ne := fun _ h => nomatch h
  acyclic := by
    intro v h
    have hSrcDst : ∀ a b : OwnedV E L, Relation.TransGen (ownedDir inc owner) a b →
        (∃ l, a = Sum.inr l) ∧ (∃ e, b = Sum.inl e) := by
      intro a b hp
      induction hp with
      | @single y hxy =>
        cases a <;> cases y <;> first | exact False.elim hxy | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | @tail y z _ hxy ih =>
        exact ⟨ih.1, by cases y <;> cases z <;> first | exact False.elim hxy | exact ⟨_, rfl⟩⟩
    rcases hSrcDst v v h with ⟨⟨l, hl⟩, ⟨e, he⟩⟩
    exact nomatch (hl.symm.trans he)

/-- District block `B_e = {v_e} ∪ {h_l : owner l = e}` of site `e`. -/
def ownedBlock {E L : Type} [Fintype L] [DecidableEq E] [DecidableEq L]
    (owner : L → E) (e : E) : Finset (OwnedV E L) :=
  insert (Sum.inl e) ((Finset.univ.filter (fun l : L => owner l = e)).image Sum.inr)

/-- Observational target set `X* = {v_e : e ∈ E}` (intervening nowhere, `Y* = ∅`). -/
def ownedTarget (E L : Type) [Fintype E] [DecidableEq E] [DecidableEq L] :
    Finset (OwnedV E L) :=
  (Finset.univ : Finset E).image Sum.inl

/-- Random vertex set `P_A = ⋃_{e ∈ A} B_e` for a premise site subset `A ⊆ E`. -/
def ownedP {E L : Type} [Fintype L] [DecidableEq E] [DecidableEq L]
    (owner : L → E) (A : Finset E) : Finset (OwnedV E L) :=
  A.biUnion (ownedBlock owner)

/-- Reported vertex set `J_{A, O} = {v_e : e ∈ A} ∪ {h_l : owner l ∈ A ∧ l ∈ O}`. -/
def ownedJ {E L : Type} [DecidableEq E] [DecidableEq L]
    (owner : L → E) (A : Finset E) (O : Finset L) : Finset (OwnedV E L) :=
  A.image Sum.inl ∪ (O.filter (fun l => owner l ∈ A)).image Sum.inr

/-- Causal input query `(J_{A, O}, V \ P_A)` encoding hypergraph premise `(A, O)`. -/
def ownedInput {E L : Type} [Fintype E] [Fintype L] [DecidableEq E] [DecidableEq L]
    (owner : L → E) (p : Finset E × Finset L) : Finset (OwnedV E L) × Finset (OwnedV E L) :=
  (ownedJ owner p.1 p.2, Finset.univ \ ownedP owner p.1)

/-- Internal adjacency on `A` via summed (non-open) legs `A.biUnion inc \ O`. -/
def internalAdj {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L) (e₁ e₂ : E) : Prop :=
  e₁ ∈ A ∧ e₂ ∈ A ∧ ∃ l ∈ A.biUnion inc \ O, l ∈ inc e₁ ∧ l ∈ inc e₂

/-- Internal connectedness of a hypergraph premise `(A, O)`: `A` is nonempty and connected
using only its summed legs `A.biUnion inc \ O`. -/
def IsInternalConn {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L) : Prop :=
  A.Nonempty ∧ ∀ e₁ ∈ A, ∀ e₂ ∈ A, Relation.ReflTransGen (internalAdj inc A O) e₁ e₂

/-- Well-formed internally-connected boundary-closed premise family (`15a-guard-realization.md`). -/
def IsWellFormedInternalPrem {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ p ∈ Prem, p.1.Nonempty ∧ p.2 ⊆ p.1.biUnion inc ∧
    IsBoundaryClosedAny inc p.1 p.2 ∧ IsInternalConn inc p.1 p.2

private lemma ownedDir_exists_child {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l)) (l : L) :
    ∃ e : E, ownedDir inc owner (Sum.inr l) (Sum.inl e) := by
  by_cases hOther : ∃ e : E, l ∈ inc e ∧ e ≠ owner l
  · rcases hOther with ⟨e, hle, hne⟩
    exact ⟨e, hle, Or.inl hne⟩
  · push Not at hOther
    exact ⟨owner l, hOwn l, Or.inr hOther⟩

private lemma mem_ownedBlock {E L : Type} [Fintype L] [DecidableEq E] [DecidableEq L]
    (owner : L → E) (e : E) (v : OwnedV E L) :
    v ∈ ownedBlock owner e ↔ v = Sum.inl e ∨ ∃ l : L, owner l = e ∧ v = Sum.inr l := by
  simp only [ownedBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨l, hle, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨l, hle, rfl⟩
  · rintro (rfl | ⟨l, hle, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨l, hle, rfl⟩

private lemma mem_ownedP {E L : Type} [Fintype L] [DecidableEq E] [DecidableEq L]
    (owner : L → E) (A : Finset E) (v : OwnedV E L) :
    v ∈ ownedP owner A ↔ match v with | Sum.inl e => e ∈ A | Sum.inr l => owner l ∈ A := by
  simp only [ownedP, Finset.mem_biUnion, mem_ownedBlock]
  cases v with
  | inl e =>
    constructor
    · rintro ⟨e', he'A, h | ⟨l, _, h⟩⟩
      · cases h; exact he'A
      · exact nomatch h
    · intro heA; exact ⟨e, heA, Or.inl rfl⟩
  | inr l =>
    constructor
    · rintro ⟨e', he'A, h | ⟨l', hl', h⟩⟩
      · exact nomatch h
      · cases h; dsimp only; rw [hl']; exact he'A
    · intro hlA; exact ⟨owner l, hlA, Or.inr ⟨l, rfl, rfl⟩⟩

private lemma ownedInput_disjoint {E L : Type} [Fintype E] [Fintype L] [DecidableEq E] [DecidableEq L]
    (owner : L → E) (p : Finset E × Finset L) :
    Disjoint (ownedInput owner p).1 (ownedInput owner p).2 := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  apply (Finset.mem_sdiff.mp hv2).2
  rw [mem_ownedP]
  simp only [ownedInput, ownedJ, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hv1
  rcases hv1 with ⟨e, heA, rfl⟩ | ⟨l, ⟨_, hlA⟩, rfl⟩
  · exact heA
  · exact hlA

/-- Every vertex is an ancestor of `ownedTarget E L` in `ownedIncidenceADMG inc owner`. -/
theorem ownedTarget_dgT_eq_univ {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l)) :
    dgT (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅ = Finset.univ := by
  ext v; simp only [Finset.mem_univ, iff_true]
  unfold dgT dgP_T
  rw [Finset.sdiff_empty, SemiMarkovianGraph.mem_ancIn_iff]
  cases v with
  | inl e =>
    exact ⟨Sum.inl e, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩, Finset.mem_univ _⟩,
      Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  | inr l =>
    rcases ownedDir_exists_child inc owner hOwn l with ⟨e, hdir⟩
    exact ⟨Sum.inl e, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩, Finset.mem_univ _⟩,
      Finset.mem_univ _, Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _,
        show (ownedIncidenceADMG inc owner).dir _ _ from hdir⟩⟩

private lemma ownedTarget_dgW_eq_univ {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l)) :
    dgW (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅ = Finset.univ := by
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  rw [← ownedTarget_dgT_eq_univ inc owner hOwn]
  exact dgT_sub_dgW _ _ _

private lemma ownedTarget_dgH_eq_inr {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l)) :
    dgH (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅ = (Finset.univ : Finset L).image Sum.inr := by
  unfold dgH; rw [ownedTarget_dgT_eq_univ inc owner hOwn]
  ext v; cases v <;> simp [ownedTarget]

/-- Bidirected c-component of `Sum.inl e` in `ownedIncidenceADMG` is exactly `ownedBlock owner e`. -/
theorem owned_ccompOf_inl {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (e : E) :
    (ownedIncidenceADMG inc owner).ccompOf Finset.univ (Sum.inl e) = ownedBlock owner e := by
  let G := ownedIncidenceADMG inc owner
  have hBi : ∀ x y : OwnedV E L, G.biAdjIn Finset.univ x y →
      (match x with | Sum.inl a => a | Sum.inr l => owner l) =
      (match y with | Sum.inl a => a | Sum.inr l => owner l) := by
    intro x y h
    dsimp only [G, SemiMarkovianGraph.biAdjIn, ownedIncidenceADMG] at h
    rcases h with ⟨_, _, l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · subst h1; subst h2; rfl
    · subst h1; subst h2; rfl
  have hPathInv : ∀ x y : OwnedV E L, Relation.ReflTransGen (G.biAdjIn Finset.univ) x y →
      (match x with | Sum.inl a => a | Sum.inr l => owner l) =
      (match y with | Sum.inl a => a | Sum.inr l => owner l) := by
    intro x y hp
    induction hp with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hBi _ _ hstep)
  ext v
  rw [G.mem_ccompOf_iff, mem_ownedBlock]
  constructor
  · rintro ⟨_, hpath⟩
    have hInv := hPathInv (Sum.inl e) v hpath
    cases v with
    | inl e' => left; exact congrArg Sum.inl hInv.symm
    | inr l => right; exact ⟨l, hInv.symm, rfl⟩
  · rintro (rfl | ⟨l, hle, rfl⟩)
    · exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    · refine ⟨Finset.mem_univ _, Relation.ReflTransGen.single ?_⟩
      dsimp only [G, SemiMarkovianGraph.biAdjIn, ownedIncidenceADMG]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, l, Or.inr ⟨rfl, congrArg Sum.inl hle⟩⟩

private lemma owned_ccompOf_inr {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (l : L) :
    (ownedIncidenceADMG inc owner).ccompOf Finset.univ (Sum.inr l) = ownedBlock owner (owner l) := by
  let G := ownedIncidenceADMG inc owner
  have hMem : Sum.inr l ∈ G.ccompOf Finset.univ (Sum.inl (owner l)) := by
    rw [owned_ccompOf_inl, mem_ownedBlock]; exact Or.inr ⟨l, rfl, rfl⟩
  exact (G.ccompOf_eq_of_mem hMem).trans (owned_ccompOf_inl inc owner (owner l))

/-- Canonical site equivalence `E ≃ DgE (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅`. -/
noncomputable def ownedEquivE {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l)) :
    E ≃ DgE (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅ :=
  { toFun := fun e => ⟨ownedBlock owner e, by
      rw [ownedTarget_dgT_eq_univ inc owner hOwn]
      exact Finset.mem_image.mpr ⟨Sum.inl e, Finset.mem_univ _, owned_ccompOf_inl inc owner e⟩⟩
    invFun := fun S =>
      have hS' : S.1 ∈ (ownedIncidenceADMG inc owner).ccomps Finset.univ :=
        (ownedTarget_dgT_eq_univ inc owner hOwn) ▸ S.2
      have hEx : ∃ e : E, S.1 = ownedBlock owner e := by
        rcases Finset.mem_image.mp hS' with ⟨v, _, hv⟩
        cases v with
        | inl e => exact ⟨e, hv.symm.trans (owned_ccompOf_inl inc owner e)⟩
        | inr l => exact ⟨owner l, hv.symm.trans (owned_ccompOf_inr inc owner l)⟩
      Classical.choose hEx
    left_inv := fun e => by
      dsimp only
      have hSpec := Classical.choose_spec (show ∃ e' : E, ownedBlock owner e = ownedBlock owner e' from ⟨e, rfl⟩)
      have hMem : Sum.inl e ∈ ownedBlock owner (Classical.choose (show ∃ e' : E, ownedBlock owner e = ownedBlock owner e' from ⟨e, rfl⟩)) := by
        rw [← hSpec, mem_ownedBlock]; exact Or.inl rfl
      rcases (mem_ownedBlock owner _ _).mp hMem with h | ⟨_, _, h⟩
      · exact (Sum.inl.inj h).symm
      · exact nomatch h
    right_inv := fun S => by
      apply Subtype.ext
      dsimp only
      have hEx : ∃ e : E, S.1 = ownedBlock owner e := by
        have hS' : S.1 ∈ (ownedIncidenceADMG inc owner).ccomps Finset.univ :=
          (ownedTarget_dgT_eq_univ inc owner hOwn) ▸ S.2
        rcases Finset.mem_image.mp hS' with ⟨v, _, hv⟩
        cases v with
        | inl e => exact ⟨e, hv.symm.trans (owned_ccompOf_inl inc owner e)⟩
        | inr l => exact ⟨owner l, hv.symm.trans (owned_ccompOf_inr inc owner l)⟩
      exact (Classical.choose_spec hEx).symm }

/-- Canonical leg equivalence `L ≃ DgL (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅`. -/
def ownedEquivL {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l)) :
    L ≃ DgL (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅ :=
  { toFun := fun l => ⟨Sum.inr l, by
      rw [ownedTarget_dgH_eq_inr inc owner hOwn]
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩⟩
    invFun := fun h =>
      match h.1, h.2 with
      | Sum.inr l, _ => l
      | Sum.inl _, hm => False.elim (by
          rw [ownedTarget_dgH_eq_inr inc owner hOwn] at hm
          rcases Finset.mem_image.mp hm with ⟨l, _, hl⟩; exact nomatch hl)
    left_inv := fun _ => rfl
    right_inv := fun ⟨v, hv⟩ => by
      cases v with
      | inr l => rfl
      | inl _ =>
        exfalso; rw [ownedTarget_dgH_eq_inr inc owner hOwn] at hv
        rcases Finset.mem_image.mp hv with ⟨l, _, hl⟩; exact nomatch hl }

/-- Exact incidence match: `dgInc` on `ownedIncidenceADMG` equals `inc` under `(ownedEquivE, ownedEquivL)`! -/
theorem owned_dgInc_eq_inc {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l)) (e : E) :
    dgInc (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅ (ownedEquivE inc owner hOwn e) =
      (inc e).map (ownedEquivL inc owner hOwn).toEmbedding := by
  ext ⟨v, hv⟩
  have hInvL : ∃ l : L, v = Sum.inr l := by
    rw [ownedTarget_dgH_eq_inr inc owner hOwn] at hv
    rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩; exact ⟨l, rfl⟩
  rcases hInvL with ⟨l, rfl⟩
  rw [dgInc, Finset.mem_filter, Finset.mem_union, TransferCalculus.paSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, dgF, ownedEquivE, ownedEquivL, Equiv.coe_fn_mk,
    Finset.mem_map, Equiv.toEmbedding_apply, Subtype.mk.injEq, Sum.inr.injEq, exists_eq_right]
  dsimp only [ownedIncidenceADMG]
  constructor
  · rintro (hB | ⟨v', hv'B, hdir⟩)
    · rcases (mem_ownedBlock owner e _).mp hB with h | ⟨l', hl', h⟩
      · exact nomatch h
      · cases h; exact hl' ▸ hOwn l
    · rcases (mem_ownedBlock owner e v').mp hv'B with rfl | ⟨l', _, rfl⟩
      · exact hdir.1
      · exact False.elim hdir
  · intro hle
    by_cases he : e = owner l
    · left; rw [mem_ownedBlock]; exact Or.inr ⟨l, he.symm, rfl⟩
    · right; exact ⟨Sum.inl e, (mem_ownedBlock owner e _).mpr (Or.inl rfl), hle, Or.inl he⟩

/-- **Exact Survival Characterization (`owned_survives_iff_full_input`, `15a-guard-realization.md`):**
For every internally-connected boundary-closed premise `(A, O)`, the UNIQUE surviving site subset
in `DgSurvives` for `ownedInput owner (A, O)` is the full site set `A.map ownedEquivE`! -/
theorem owned_survives_iff_full_input {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {A : Finset E} {O : Finset L}
    (_hO : O ⊆ A.biUnion inc) (hBC : IsBoundaryClosedAny inc A O) (hIC : IsInternalConn inc A O)
    (A_E : Finset (DgE (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅)) :
    DgSurvives (ownedIncidenceADMG inc owner) (ownedTarget E L) ∅ (ownedInput owner (A, O)) A_E ↔
      A_E = A.map (ownedEquivE inc owner hOwn).toEmbedding := by
  let G := ownedIncidenceADMG inc owner
  let eE := ownedEquivE inc owner hOwn
  have hT : dgT G (ownedTarget E L) ∅ = Finset.univ := ownedTarget_dgT_eq_univ inc owner hOwn
  have hW : dgW G (ownedTarget E L) ∅ = Finset.univ := ownedTarget_dgW_eq_univ inc owner hOwn
  have hH : dgH G (ownedTarget E L) ∅ = (Finset.univ : Finset L).image Sum.inr :=
    ownedTarget_dgH_eq_inr inc owner hOwn
  have hQ : dgW G (ownedTarget E L) ∅ \ (ownedInput owner (A, O)).2 = ownedP owner A := by
    rw [hW]; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
  have hJ0 : (ownedInput owner (A, O)).1 ∩ dgW G (ownedTarget E L) ∅ = ownedJ owner A O := by
    rw [hW, Finset.inter_univ]; rfl
  have hQJ : ownedP owner A \ ownedJ owner A O = (A.biUnion inc \ O).image Sum.inr := by
    ext v; cases v with
    | inl e =>
      simp only [Finset.mem_sdiff, mem_ownedP, ownedJ, Finset.mem_union, Finset.mem_image,
        Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      exact ⟨fun ⟨h1, h2⟩ => absurd h1 h2, fun h => False.elim h⟩
    | inr l =>
      simp only [Finset.mem_sdiff, mem_ownedP, ownedJ, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
        exists_eq_right, not_and]
      constructor
      · rintro ⟨hlA, hnotO⟩
        refine ⟨Finset.mem_biUnion.mpr ⟨owner l, hlA, hOwn l⟩, fun hlO => hnotO hlO hlA⟩
      · rintro ⟨hlBi, hlNotO⟩
        exact ⟨hBC l (Finset.mem_sdiff.mpr ⟨hlBi, hlNotO⟩) (owner l) (hOwn l), fun hlO _ => hlNotO hlO⟩
  have hBiEq : ∀ U : Finset E, (U.map eE.toEmbedding).biUnion dgF = ownedP owner U := by
    intro U; ext v
    simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply, dgF, ownedP]
    constructor
    · rintro ⟨_, ⟨e, heU, rfl⟩, hv⟩; exact ⟨e, heU, hv⟩
    · rintro ⟨e, heU, hv⟩; exact ⟨eE e, ⟨e, heU, rfl⟩, hv⟩
  constructor
  · intro hS
    let U : Finset E := Finset.univ.filter (fun e => eE e ∈ A_E)
    have hAE_eq : A_E = U.map eE.toEmbedding := by
      ext S; simp only [Finset.mem_map, Equiv.toEmbedding_apply, U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨eE.symm S, by simpa using h, eE.apply_symm_apply S⟩, fun ⟨e, he, hEq⟩ => hEq ▸ he⟩
    have hBiU : A_E.biUnion dgF = ownedP owner U := hAE_eq ▸ hBiEq U
    have hU_ne : U.Nonempty := by
      rcases hS.1 with ⟨S, hSmem⟩
      exact ⟨eE.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hSmem⟩⟩
    have hU_sub : U ⊆ A := by
      intro e heU
      have hv : Sum.inl e ∈ A_E.biUnion dgF := by rw [hBiU, mem_ownedP]; exact heU
      have hvQ : Sum.inl e ∈ ownedP owner A := hQ ▸ hS.2.1 hv
      exact (mem_ownedP owner A (Sum.inl e)).mp hvQ
    -- Show `U` is closed under `internalAdj inc A O` (both directions)!
    have hAdjIff : ∀ e₁ e₂ : E, internalAdj inc A O e₁ e₂ → (e₁ ∈ U ↔ e₂ ∈ U) := by
      intro e₁ e₂ ⟨_, _, l, hlW, hl1, hl2⟩
      have hlHQJ : Sum.inr l ∈ dgH G (ownedTarget E L) ∅ ∩ (ownedP owner A \ ownedJ owner A O) := by
        rw [hH, hQJ]
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩,
          Finset.mem_image.mpr ⟨l, hlW, rfl⟩⟩
      have hSite : ∀ e : E, l ∈ inc e → (owner l ∈ U ↔ e ∈ U) := by
        intro e hle
        by_cases he : e = owner l
        · rw [he]
        · have hEq := hS.2.2.1 (Sum.inr l) (by rwa [hQ, hJ0]) (Sum.inl e)
            (by rw [hT]; exact Finset.mem_univ _) (show G.dir _ _ from ⟨hle, Or.inl he⟩)
          rwa [hBiU, mem_ownedP, mem_ownedP] at hEq
      exact (hSite e₁ hl1).symm.trans (hSite e₂ hl2)
    have hU_eq_A : U = A := by
      apply Finset.Subset.antisymm hU_sub
      rcases hU_ne with ⟨u₀, hu₀⟩
      have hReachU : ∀ x, Relation.ReflTransGen (internalAdj inc A O) u₀ x → x ∈ U := by
        intro x hPath
        induction hPath with
        | refl => exact hu₀
        | tail _ hstep ih => exact (hAdjIff _ _ hstep).mp ih
      intro e heA
      exact hReachU e (hIC.2 u₀ (hU_sub hu₀) e heA)
    rw [hAE_eq, hU_eq_A]
  · rintro rfl
    unfold DgSurvives
    dsimp only
    rw [hT, hQ, hJ0, hBiEq A]
    refine ⟨Finset.Nonempty.map hIC.1, Finset.Subset.rfl, ?_, ?_⟩
    · intro w hw c _ hdir
      dsimp only [G, ownedIncidenceADMG] at hdir
      rw [hH, hQJ] at hw
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hw).2 with ⟨l, hlW, rfl⟩
      cases c with
      | inr _ => exact False.elim hdir
      | inl e =>
        rw [mem_ownedP, mem_ownedP]
        exact ⟨fun _ => hBC l hlW e hdir.1, fun _ => hBC l hlW (owner l) (hOwn l)⟩
    · intro w hw
      exfalso
      obtain ⟨hwQJ, hwNotH⟩ := Finset.mem_sdiff.mp hw
      rw [hQJ] at hwQJ
      rcases Finset.mem_image.mp hwQJ with ⟨l, _, rfl⟩
      exact hwNotH (by rw [hH]; exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)

/-- **Shrinking Fixed Point (`owned_shrink_fixed`, `15a-guard-realization.md`):**
For every well-formed input `(A, O)`, `stabilize` fixes `(J_A, P_A)` immediately! -/
theorem owned_shrink_fixed {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {A : Finset E} {O : Finset L}
    (hBC : IsBoundaryClosedAny inc A O) :
    let G := ownedIncidenceADMG inc owner
    let p := ownedInput owner (A, O)
    let P := ownedP owner A
    (stabilize G (P ∩ (p.1 ∩ dgW G (ownedTarget E L) ∅))
      (p.1 ∩ dgW G (ownedTarget E L) ∅)
      (G.ancIn (dgW G (ownedTarget E L) ∅ \ p.2) (p.1 ∩ dgW G (ownedTarget E L) ∅))).2 = P := by
  intro G p P
  let J := ownedJ owner A O
  have hW : dgW G (ownedTarget E L) ∅ = Finset.univ := ownedTarget_dgW_eq_univ inc owner hOwn
  have hQ : dgW G (ownedTarget E L) ∅ \ p.2 = P := by
    rw [hW]; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
  have hJ0 : p.1 ∩ dgW G (ownedTarget E L) ∅ = J := by rw [hW, Finset.inter_univ]; rfl
  have hJ_sub_P : J ⊆ P := by
    intro v hv; rw [mem_ownedP]
    simp only [J, ownedJ, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hv
    rcases hv with ⟨e, heA, rfl⟩ | ⟨l, ⟨_, hlA⟩, rfl⟩
    · exact heA
    · exact hlA
  have hC : P ∩ J = J := Finset.inter_eq_right.mpr hJ_sub_P
  -- Every vertex in `P` reaches `J` in ≤ 1 directed step inside `P`!
  have hReachJ : ∀ v ∈ P, ∃ c ∈ J, reachVia G (P \ J) v c := by
    intro v hvP
    by_cases hvJ : v ∈ J
    · exact ⟨v, hvJ, Relation.ReflTransGen.refl⟩
    · cases v with
      | inl e =>
        exfalso; apply hvJ
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, (mem_ownedP owner A _).mp hvP, rfl⟩)
      | inr l =>
        have hlA : owner l ∈ A := (mem_ownedP owner A _).mp hvP
        have hlNotO : l ∉ O := fun hlO =>
          hvJ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hlO, hlA⟩, rfl⟩))
        have hlW : l ∈ A.biUnion inc \ O :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨owner l, hlA, hOwn l⟩, hlNotO⟩
        rcases ownedDir_exists_child inc owner hOwn l with ⟨e, hdir⟩
        have heA : e ∈ A := hBC l hlW e hdir.1
        refine ⟨Sum.inl e, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, heA, rfl⟩),
          Relation.ReflTransGen.single ⟨Finset.mem_sdiff.mpr ⟨hvP, hvJ⟩, show G.dir _ _ from hdir⟩⟩
  have hAncP : G.ancIn P J = P := by
    apply Finset.Subset.antisymm (G.ancIn_subset P J)
    intro v hvP
    rcases hReachJ v hvP with ⟨c, hcJ, hvc⟩
    have hpath : Relation.ReflTransGen (G.dirIn P) v c := by
      refine Relation.ReflTransGen.head_induction_on hvc Relation.ReflTransGen.refl ?_
      intro x y ⟨hxPJ, hxy⟩ hyc ih
      have hxP : x ∈ P := (Finset.mem_sdiff.mp hxPJ).1
      have hyP : y ∈ P := by
        rcases Relation.ReflTransGen.cases_head hyc with rfl | ⟨_, ⟨hyPJ, _⟩, _⟩
        · exact hJ_sub_P hcJ
        · exact (Finset.mem_sdiff.mp hyPJ).1
      exact Relation.ReflTransGen.head ⟨hxP, hyP, hxy⟩ ih
    exact G.mem_ancIn_iff.mpr ⟨c, Finset.mem_inter.mpr ⟨hcJ, hJ_sub_P hcJ⟩, hvP, hpath⟩
  have hFixed : shrinkStep G J (J, P) = (J, P) := by
    unfold shrinkStep
    have hD : PGIDHorizon.latProjCCompOfSet G (P \ J) J J = J :=
      Finset.Subset.antisymm (PGIDHorizon.latProjCCompOfSet_subset G _ _ _)
        (PGIDHorizon.subset_latProjCCompOfSet G Finset.Subset.rfl)
    classical
    have hL : latProjBlock G (P \ J) J = P := by
      apply Finset.Subset.antisymm
      · intro v hv
        simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
        rcases hv with hvJ | ⟨hvPJ, _⟩
        · exact hJ_sub_P hvJ
        · exact (Finset.mem_sdiff.mp hvPJ).1
      · intro v hvP
        by_cases hvJ : v ∈ J
        · exact Finset.mem_union_left _ hvJ
        · rcases hReachJ v hvP with ⟨c, hcJ, hvc⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvP, hvJ⟩, c, hcJ, hvc⟩)
    have hJP : J ∩ P = J := Finset.inter_eq_left.mpr hJ_sub_P
    simp only [hD, hL, hAncP, hJP]
  rw [hQ, hJ0, hC, hAncP]
  unfold stabilize
  rw [Function.iterate_fixed hFixed]

/-- **Exact Extracted District-Guard Equality (`owned_districtGuardPrem_eq`, `15a-guard-realization.md`):**
Under `IsWellFormedInternalPrem inc Prem`, the extracted `districtGuardPrem` of
`ownedIncidenceADMG inc owner` is LITERALLY `Prem` reindexed by `(ownedEquivE, ownedEquivL)`! -/
theorem owned_districtGuardPrem_eq {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    (Prem : Finset (Finset E × Finset L)) (hWF : IsWellFormedInternalPrem inc Prem) :
    districtGuardPrem (ownedIncidenceADMG inc owner) (Prem.image (ownedInput owner)) (ownedTarget E L) ∅ =
      Prem.image (fun p => (p.1.map (ownedEquivE inc owner hOwn).toEmbedding,
                            p.2.map (ownedEquivL inc owner hOwn).toEmbedding)) := by
  let G := ownedIncidenceADMG inc owner
  let eE := ownedEquivE inc owner hOwn
  let eL := ownedEquivL inc owner hOwn
  have hW : dgW G (ownedTarget E L) ∅ = Finset.univ := ownedTarget_dgW_eq_univ inc owner hOwn
  have hBiEq : ∀ A : Finset E, (A.map eE.toEmbedding).biUnion dgF = ownedP owner A := by
    intro A; ext v
    simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply, dgF, ownedP]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hv⟩ => ⟨e, he, hv⟩, fun ⟨e, he, hv⟩ => ⟨eE e, ⟨e, he, rfl⟩, hv⟩⟩
  have hOpenEq : ∀ (A : Finset E) (O : Finset L), O ⊆ A.biUnion inc → IsBoundaryClosedAny inc A O →
      dgOpen G (ownedTarget E L) ∅ (A.map eE.toEmbedding)
        ((A.map eE.toEmbedding).biUnion dgF ∩ ((ownedInput owner (A, O)).1 ∩ dgW G (ownedTarget E L) ∅)) =
      O.map eL.toEmbedding := by
    intro A O hO hBC
    ext ⟨v, hv⟩
    have hInvL : ∃ l : L, v = Sum.inr l := by
      rw [ownedTarget_dgH_eq_inr inc owner hOwn] at hv
      rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩; exact ⟨l, rfl⟩
    rcases hInvL with ⟨l, rfl⟩
    have hBiL : (∃ e' ∈ A.map eE.toEmbedding, (⟨Sum.inr l, hv⟩ : DgL G (ownedTarget E L) ∅) ∈ dgInc G (ownedTarget E L) ∅ e') ↔
        l ∈ A.biUnion inc := by
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_biUnion]
      constructor
      · rintro ⟨_, ⟨e, heA, rfl⟩, hlInc⟩
        rw [owned_dgInc_eq_inc inc owner hOwn e] at hlInc
        rcases Finset.mem_map.mp hlInc with ⟨l', hl'e, hEq⟩
        have : l' = l := Sum.inr.inj (congrArg Subtype.val hEq)
        exact ⟨e, heA, this ▸ hl'e⟩
      · rintro ⟨e, heA, hle⟩
        refine ⟨eE e, ⟨e, heA, rfl⟩, ?_⟩
        rw [owned_dgInc_eq_inc inc owner hOwn e]
        exact Finset.mem_map.mpr ⟨l, hle, Subtype.ext rfl⟩
    rw [dgOpen, hBiEq A, hW, Finset.inter_univ, Finset.mem_filter, Finset.mem_biUnion, hBiL]
    simp only [Finset.mem_sdiff, Finset.mem_inter, ownedInput, ownedJ, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply,
      eL, ownedEquivL, Equiv.coe_fn_mk, Subtype.mk.injEq, Sum.inr.injEq, exists_eq_right]
    constructor
    · rintro ⟨hlBi, hNotDiff⟩
      by_contra hlNotO
      apply hNotDiff
      have hlA : owner l ∈ A := hBC l (Finset.mem_sdiff.mpr ⟨hlBi, hlNotO⟩) (owner l) (hOwn l)
      refine ⟨(mem_ownedP owner A _).mpr hlA, fun ⟨_, hJ⟩ => ?_⟩
      rcases hJ with ⟨_, _, h⟩ | ⟨hlO, _⟩
      · exact nomatch h
      · exact hlNotO hlO
    · intro hlO
      refine ⟨hO hlO, fun ⟨hlP, hNotJ⟩ => hNotJ ⟨hlP, Or.inr ⟨hlO, (mem_ownedP owner A _).mp hlP⟩⟩⟩
  classical
  ext ⟨A_E, O_L⟩
  unfold districtGuardPrem
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨⟨p, A_E'⟩, hFilt, hEq⟩
    obtain ⟨hProd, hS, _⟩ := Finset.mem_filter.mp hFilt
    have hpImg := (Finset.mem_product.mp hProd).1
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    rcases Finset.mem_image.mp hpImg with ⟨⟨A, O⟩, hAO, rfl⟩
    obtain ⟨_, hO, hBC, hIC⟩ := hWF (A, O) hAO
    have hAE_eq := (owned_survives_iff_full_input inc owner hOwn hO hBC hIC A_E').mp hS
    subst hAE_eq
    exact ⟨(A, O), hAO, Prod.ext rfl (hOpenEq A O hO hBC).symm⟩
  · rintro ⟨⟨A, O⟩, hAO, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    obtain ⟨_, hO, hBC, hIC⟩ := hWF (A, O) hAO
    refine ⟨(ownedInput owner (A, O), A.map eE.toEmbedding),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(A, O), hAO, rfl⟩, Finset.mem_univ _⟩, ?_, ?_⟩,
      Prod.ext rfl (hOpenEq A O hO hBC)⟩
    · exact (owned_survives_iff_full_input inc owner hOwn hO hBC hIC _).mpr rfl
    · rw [hBiEq A]
      exact owned_shrink_fixed inc owner hOwn hBC

/-- **HEADLINE THEOREM 3A (`owned_PG_iff_hyperTNEntails`, `15a-guard-realization.md`):**
All-domain `PGIdentifiable` on the two-layer owned-incidence ADMG is **EXACTLY EQUIVALENT**
to real all-dimension hypergraph entailment `HyperTNEntails inc Prem`! -/
theorem owned_PG_iff_hyperTNEntails
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] [Nonempty E]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    (Prem : Finset (Finset E × Finset L)) (hWF : IsWellFormedInternalPrem inc Prem) :
    PGIdentifiable (ownedIncidenceADMG inc owner) (Prem.image (ownedInput owner)) (ownedTarget E L) ∅ ↔
      HyperTNEntails inc Prem := by
  let G := ownedIncidenceADMG inc owner
  let 𝒟 := Prem.image (ownedInput owner)
  let eE := ownedEquivE inc owner hOwn
  let eL := ownedEquivL inc owner hOwn
  have hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩; exact ownedInput_disjoint owner q
  have hXY : Disjoint (ownedTarget E L) ∅ := Finset.disjoint_empty_right _
  have hXne : (ownedTarget E L).Nonempty :=
    ⟨Sum.inl (Classical.arbitrary E), Finset.mem_image.mpr ⟨Classical.arbitrary E, Finset.mem_univ _, rfl⟩⟩
  have hInc := owned_dgInc_eq_inc inc owner hOwn
  have hPremEq := owned_districtGuardPrem_eq inc owner hOwn Prem hWF
  constructor
  · intro hPG
    have hEntGuard : HyperTNEntails (dgInc G (ownedTarget E L) ∅) (districtGuardPrem G 𝒟 (ownedTarget E L) ∅) := by
      by_contra hNot
      exact not_hyperTNEntails_districtGuard_implies_not_PG hD hXY hXne hNot hPG
    exact hyperTNEntails_pullback_iso eE eL hInc hPremEq hEntGuard
  · intro hEnt
    -- Pushforward `HyperTNEntails inc Prem` along `(eE.symm, eL.symm)`!
    have hIncSymm : ∀ e', inc (eE.symm e') = (dgInc G (ownedTarget E L) ∅ e').map eL.symm.toEmbedding := by
      intro e'
      have h1 := hInc (eE.symm e'); rw [eE.apply_symm_apply] at h1
      rw [h1]; ext l; simp [eL]
    have hPremSymm : Prem = (districtGuardPrem G 𝒟 (ownedTarget E L) ∅).image
        (fun q => (q.1.map eE.symm.toEmbedding, q.2.map eL.symm.toEmbedding)) := by
      rw [hPremEq]; ext ⟨A, O⟩
      simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
      constructor
      · intro hAO
        refine ⟨A.map eE.toEmbedding, O.map eL.toEmbedding, ⟨A, O, hAO, rfl, rfl⟩, ?_, ?_⟩
        · ext e; simp
        · ext l; simp
      · rintro ⟨_, _, ⟨A', O', hA'O', rfl, rfl⟩, hA, hO⟩
        have hA' : A' = A := by rw [← hA]; ext e; simp [eE]
        have hO' : O' = O := by rw [← hO]; ext l; simp [eL]
        rwa [← hA', ← hO']
    have hEntGuard : HyperTNEntails (dgInc G (ownedTarget E L) ∅) (districtGuardPrem G 𝒟 (ownedTarget E L) ∅) :=
      hyperTNEntails_pullback_iso eE.symm eL.symm hIncSymm hPremSymm hEnt
    exact GeneralTNGenInvIdentifies.sound
      (districtGuard_entails_implies_generalTNGenInv hD hXY hEntGuard)

/-- **Pure `GenInvTNEq` ⇒ `EqGeneralTNGenInvIdentifies` on the realized ADMG (`owned_eqOnly_of_genInvTNEq`):** -/
theorem owned_eqOnly_of_genInvTNEq
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    (Prem : Finset (Finset E × Finset L)) (hWF : IsWellFormedInternalPrem inc Prem)
    (hEq : GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true)) :
    EqGeneralTNGenInvIdentifies (ownedIncidenceADMG inc owner) (Prem.image (ownedInput owner)) (ownedTarget E L) ∅ := by
  let G := ownedIncidenceADMG inc owner
  let 𝒟 := Prem.image (ownedInput owner)
  have hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩; exact ownedInput_disjoint owner q
  have hGuardEq := genInvTNEq_of_iso (Prem₂ := districtGuardPrem G 𝒟 (ownedTarget E L) ∅)
    (ownedEquivE inc owner hOwn) (ownedEquivL inc owner hOwn)
    (owned_dgInc_eq_inc inc owner hOwn)
    (fun p hp => by rw [owned_districtGuardPrem_eq inc owner hOwn Prem hWF]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    hEq
  exact eqOnly_of_guardGenInvTNEq hD (Finset.disjoint_empty_right _) hGuardEq

/-! ### 3b. Arbitrary-Characteristic Regular Field-SEM Lift & Incompleteness Transfer (`15a-guard-realization.md`) -/

section FieldSEMLift

/-- Base rational function field `R = K(s)` over any field `K` (same characteristic as `K`). -/
private abbrev BaseF (K : Type) [Field K] : Type := FractionRing (Polynomial K)

/-- Outer rational function field `k = K(s)(t)` for the formal `t`-perturbation SEM. -/
private abbrev PertF (K : Type) [Field K] : Type := FractionRing (Polynomial (BaseF K))

private noncomputable def toBaseF (K : Type) [Field K] : Polynomial K →+* BaseF K :=
  algebraMap (Polynomial K) (BaseF K)

private noncomputable def embedK (K : Type) [Field K] : K →+* BaseF K :=
  (toBaseF K).comp Polynomial.C

private noncomputable def toPertF (K : Type) [Field K] : Polynomial (BaseF K) →+* PertF K :=
  algebraMap (Polynomial (BaseF K)) (PertF K)

private lemma toBaseF_injective (K : Type) [Field K] : Function.Injective (toBaseF K) :=
  IsFractionRing.injective (Polynomial K) (BaseF K)

private lemma embedK_injective (K : Type) [Field K] : Function.Injective (embedK K) :=
  (toBaseF_injective K).comp Polynomial.C_injective

private lemma toPertF_injective (K : Type) [Field K] : Function.Injective (toPertF K) :=
  IsFractionRing.injective (Polynomial (BaseF K)) (PertF K)

/-- Characteristic-free 3-state baseline `![1 - 2s, s, s]` in `K(s)` (sums to `1`, all entries nonzero in ANY characteristic!). -/
private noncomputable def base3R (K : Type) [Field K] : Fin 3 → BaseF K
  | 0 => 1 - 2 * toBaseF K Polynomial.X
  | 1 => toBaseF K Polynomial.X
  | 2 => toBaseF K Polynomial.X

/-- Characteristic-free 3-state test vector `φ = ![-1, 1, 0]` (`∑ φ = 0`, `∑ φ ψ = 1`). -/
private noncomputable def phi3R (K : Type) [Field K] : Fin 3 → BaseF K
  | 0 => -1
  | 1 => 1
  | 2 => 0

/-- Characteristic-free 3-state dual vector `ψ = ![0, 1, -1]` (`∑ base3 ψ = 0`, `∑ φ ψ = 1`). -/
private noncomputable def psi3R (K : Type) [Field K] : Fin 3 → BaseF K
  | 0 => 0
  | 1 => 1
  | 2 => -1

private lemma base3R_ne_zero (K : Type) [Field K] (x : Fin 3) : base3R K x ≠ 0 := by
  fin_cases x
  · dsimp only [base3R]
    have hEq : (1 : BaseF K) - 2 * toBaseF K Polynomial.X =
        toBaseF K (1 - Polynomial.C (2 : K) * Polynomial.X) := by
      simp [map_sub, map_mul, map_one, map_ofNat]
    rw [hEq]
    intro h0
    have hp : (1 : Polynomial K) - Polynomial.C (2 : K) * Polynomial.X = 0 :=
      toBaseF_injective K (h0.trans (map_zero _).symm)
    have hc := congrArg (fun p => p.coeff 0) hp
    simp at hc
  · dsimp only [base3R]
    intro h0
    exact Polynomial.X_ne_zero (toBaseF_injective K (h0.trans (map_zero _).symm))
  · dsimp only [base3R]
    intro h0
    exact Polynomial.X_ne_zero (toBaseF_injective K (h0.trans (map_zero _).symm))

private lemma base3R_sum (K : Type) [Field K] : ∑ x : Fin 3, base3R K x = 1 := by
  rw [Fin.sum_univ_three]; dsimp only [base3R]; ring

private lemma phi3R_sum (K : Type) [Field K] : ∑ x : Fin 3, phi3R K x = 0 := by
  rw [Fin.sum_univ_three]; dsimp only [phi3R]; ring

private lemma base3R_mul_psi3R_sum (K : Type) [Field K] :
    ∑ x : Fin 3, base3R K x * psi3R K x = 0 := by
  rw [Fin.sum_univ_three]; dsimp only [base3R, psi3R]; ring

private lemma phi3R_mul_psi3R_sum (K : Type) [Field K] :
    ∑ x : Fin 3, phi3R K x * psi3R K x = 1 := by
  rw [Fin.sum_univ_three]; dsimp only [phi3R, psi3R]; ring

/-- Characteristic-free all-nonzero normalized distribution on any nonempty finite type `α` in `K(s)`. -/
private noncomputable def baseDomR (K : Type) [Field K] {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] (x : α) : BaseF K :=
  if x = Classical.arbitrary α then
    1 - ((Fintype.card α - 1 : ℕ) : BaseF K) * toBaseF K Polynomial.X
  else
    toBaseF K Polynomial.X

private lemma baseDomR_ne_zero (K : Type) [Field K] {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] (x : α) : baseDomR K x ≠ 0 := by
  unfold baseDomR
  split_ifs
  · have hEq : (1 : BaseF K) - ((Fintype.card α - 1 : ℕ) : BaseF K) * toBaseF K Polynomial.X =
        toBaseF K (1 - Polynomial.C ((Fintype.card α - 1 : ℕ) : K) * Polynomial.X) := by
      simp [map_sub, map_mul, map_one, map_natCast]
    rw [hEq]
    intro h0
    have hp := toBaseF_injective K (h0.trans (map_zero _).symm)
    have hc := congrArg (fun p => p.coeff 0) hp
    simp at hc
  · intro h0
    exact Polynomial.X_ne_zero (toBaseF_injective K (h0.trans (map_zero _).symm))

private lemma baseDomR_sum (K : Type) [Field K] {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] : ∑ x : α, baseDomR K x = 1 := by
  set a₀ : α := Classical.arbitrary α
  rw [← Finset.add_sum_erase Finset.univ (baseDomR K) (Finset.mem_univ a₀)]
  have hRest : (∑ x ∈ Finset.univ.erase a₀, baseDomR K x) =
      ((Fintype.card α - 1 : ℕ) : BaseF K) * toBaseF K Polynomial.X := by
    have hEq : ∀ x ∈ Finset.univ.erase a₀, baseDomR K x = toBaseF K Polynomial.X := fun x hx => by
      unfold baseDomR; exact ite_eq_right (Finset.mem_erase.mp hx).1
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
        Finset.card_univ, nsmul_eq_mul]
  have hA0 : baseDomR K a₀ = 1 - ((Fintype.card α - 1 : ℕ) : BaseF K) * toBaseF K Polynomial.X := by
    unfold baseDomR; exact ite_eq_left rfl
  rw [hA0, hRest]; ring

/-- Observed domains for the universal field-SEM lift on `ownedIncidenceADMG inc owner`. -/
private def ownedObsDom {E L : Type} (Dom : L → Type)
    [Fintype E] [DecidableEq E] [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)] :
    ObsDomain (OwnedV E L) where
  Dom := fun v => match v with | Sum.inl _ => Fin 3 | Sum.inr l => Dom l × (E → Fin 3)
  fin := fun v => by cases v <;> infer_instance
  dec := fun v => by cases v <;> infer_instance
  nonempty := fun v => by cases v <;> infer_instance

/-- Baseline CPT `base_v(obs v) ∈ K(s)` (completely independent of parents and latents). -/
private noncomputable def ownedBaseR {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (v : OwnedV E L) (obs : ObsAssign (ownedObsDom (E := E) Dom)) : BaseF K :=
  match v with
  | Sum.inl e => base3R K (obs (Sum.inl e))
  | Sum.inr l => baseDomR K (obs (Sum.inr l)).1 * ∏ e : E, base3R K ((obs (Sum.inr l)).2 e)

private lemma ownedBaseR_ne_zero {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (v : OwnedV E L) (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    ownedBaseR (K := K) v obs ≠ 0 := by
  cases v with
  | inl e => exact base3R_ne_zero K _
  | inr l =>
    exact mul_ne_zero (baseDomR_ne_zero K _) (Finset.prod_ne_zero_iff.mpr fun e _ => base3R_ne_zero K _)

private lemma ownedBaseR_sum_one {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (v : OwnedV E L) (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    ∑ val : (ownedObsDom (E := E) Dom).Dom v,
      ownedBaseR (K := K) v (Function.update obs v val) = 1 := by
  cases v with
  | inl e =>
    simp only [ownedBaseR, Function.update_self]; exact base3R_sum K
  | inr l =>
    simp only [ownedBaseR, Function.update_self]
    change ∑ val : Dom l × (E → Fin 3), baseDomR K val.1 * ∏ e : E, base3R K (val.2 e) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hProd : (∑ f : E → Fin 3, ∏ e : E, base3R K (f e)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : E) (x : Fin 3) => base3R K x)]
      exact Finset.prod_eq_one (fun _ _ => base3R_sum K)
    simp_rw [hProd, mul_one]; exact baseDomR_sum K

/-- Perturbation CPT `pert_v(obs, lat) ∈ K(s)` encoding any `K`-valued tensor family `T`. -/
private noncomputable def ownedPertR {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (v : OwnedV E L) (obs : ObsAssign (ownedObsDom (E := E) Dom))
    (lat : ∀ l : L, Dom l × Fin 3) : BaseF K :=
  match v with
  | Sum.inl e =>
      phi3R K (obs (Sum.inl e)) *
      (∏ l ∈ Finset.univ.filter (fun l : L => owner l = e),
        (base3R K (lat l).2)⁻¹ * phi3R K (lat l).2) *
      (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
        psi3R K ((obs (Sum.inr l)).2 e)) *
      embedK K (T e (fun l => if owner l.1 = e then (lat l.1).1 else (obs (Sum.inr l.1)).1))
  | Sum.inr l =>
      (if (obs (Sum.inr l)).1 = (lat l).1 then (baseDomR K (lat l).1)⁻¹ else 0) *
      psi3R K (lat l).2 *
      (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
        phi3R K ((obs (Sum.inr l)).2 e)) *
      (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
        base3R K ((obs (Sum.inr l)).2 e))

private lemma ownedPertR_sum_zero {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (v : OwnedV E L) (obs : ObsAssign (ownedObsDom (E := E) Dom))
    (lat : ∀ l : L, Dom l × Fin 3) :
    ∑ val : (ownedObsDom (E := E) Dom).Dom v,
      ownedPertR inc owner T v (Function.update obs v val) lat = 0 := by
  cases v with
  | inl e =>
    have hUpd : ∀ val : (ownedObsDom (E := E) Dom).Dom (Sum.inl e),
        ownedPertR inc owner T (Sum.inl e) (Function.update obs (Sum.inl e) val) lat =
        phi3R K val *
        ((∏ l ∈ Finset.univ.filter (fun l : L => owner l = e),
            (base3R K (lat l).2)⁻¹ * phi3R K (lat l).2) *
         (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((obs (Sum.inr l)).2 e)) *
         embedK K (T e (fun l => if owner l.1 = e then (lat l.1).1 else (obs (Sum.inr l.1)).1))) := by
      intro val
      dsimp only [ownedPertR]
      have hSelf : Function.update obs (Sum.inl e) val (Sum.inl e) = val := Function.update_self _ _ _
      have hNe : ∀ l : L, Function.update obs (Sum.inl e) val (Sum.inr l) = obs (Sum.inr l) := fun l =>
        Function.update_of_ne (show (Sum.inr l : OwnedV E L) ≠ Sum.inl e from fun h => nomatch h) _ _
      have hPhi : phi3R K (Function.update obs (Sum.inl e) val (Sum.inl e)) = phi3R K val :=
        congrArg (phi3R K) hSelf
      have hP2 : (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((Function.update obs (Sum.inl e) val (Sum.inr l)).2 e)) =
          ∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((obs (Sum.inr l)).2 e) :=
        Finset.prod_congr rfl fun l _ =>
          congrArg (fun p : Dom l × (E → Fin 3) => psi3R K (p.2 e)) (hNe l)
      have hT : (fun l : inc e => if owner l.1 = e then (lat l.1).1 else (Function.update obs (Sum.inl e) val (Sum.inr l.1)).1) =
          (fun l : inc e => if owner l.1 = e then (lat l.1).1 else (obs (Sum.inr l.1)).1) := by
        funext l; by_cases he : owner l.1 = e
        · rw [ite_eq_left he, ite_eq_left he]
        · rw [ite_eq_right he, ite_eq_right he]
          exact congrArg (fun p : Dom l.1 × (E → Fin 3) => p.1) (hNe l.1)
      rw [hPhi, hP2, hT]; ring
    rw [Finset.sum_congr rfl (fun val _ => hUpd val)]
    change (∑ val : Fin 3, phi3R K val * _) = 0
    rw [← Finset.sum_mul, phi3R_sum, zero_mul]
  | inr l =>
    simp only [ownedPertR, Function.update_self]
    change ∑ val : Dom l × (E → Fin 3),
      (if val.1 = (lat l).1 then (baseDomR K (lat l).1)⁻¹ else 0) * psi3R K (lat l).2 *
      (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)), phi3R K (val.2 e)) *
      (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)), base3R K (val.2 e)) = 0
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have hPull : ∀ f : E → Fin 3,
        (if x = (lat l).1 then (baseDomR K (lat l).1)⁻¹ else 0) * psi3R K (lat l).2 *
        (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)), phi3R K (f e)) *
        (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)), base3R K (f e)) =
        ((if x = (lat l).1 then (baseDomR K (lat l).1)⁻¹ else 0) * psi3R K (lat l).2) *
        ∏ e : E, if ownedDir inc owner (Sum.inr l) (Sum.inl e) then phi3R K (f e) else base3R K (f e) := by
      intro f
      rw [mul_assoc _ (∏ _ ∈ _, _), Finset.prod_ite]
    simp_rw [hPull, ← Finset.mul_sum]
    have hZero : (∑ f : E → Fin 3,
        ∏ e : E, if ownedDir inc owner (Sum.inr l) (Sum.inl e) then phi3R K (f e) else base3R K (f e)) = 0 := by
      rw [← Fintype.prod_sum (fun (e : E) (b : Fin 3) =>
        if ownedDir inc owner (Sum.inr l) (Sum.inl e) then phi3R K b else base3R K b)]
      rcases ownedDir_exists_child inc owner hOwn l with ⟨e₀, he₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp_rw [ite_eq_left he₀]; exact phi3R_sum K
    rw [hZero, mul_zero]

/-- Normalized `FieldCausalModel (PertF K) (ownedIncidenceADMG inc owner) (ownedObsDom Dom)`
with entries `base + t * pert` lifted into `PertF K = K(s)(t)`. -/
private noncomputable def ownedFieldModel {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    FieldCausalModel (PertF K) (ownedIncidenceADMG inc owner) (ownedObsDom (E := E) Dom) where
  DomU := fun l => Dom l × Fin 3
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun _ x => toPertF K (Polynomial.C (baseDomR K x.1 * base3R K x.2))
  pU_sum_one := fun l => by
    rw [← map_sum, ← map_sum]
    have hS : (∑ x : Dom l × Fin 3, baseDomR K x.1 * base3R K x.2) = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, base3R_sum, mul_one]
      exact baseDomR_sum K
    rw [hS, map_one, map_one]
  pV := fun v obs lat =>
    toPertF K (Polynomial.C (ownedBaseR (K := K) v obs) +
      Polynomial.C (ownedPertR inc owner T v obs lat) * Polynomial.X)
  pV_local := fun v obs₁ obs₂ lat₁ lat₂ hv hpa hupa => by
    congr 1
    dsimp only [ownedIncidenceADMG] at hpa hupa
    cases v with
    | inl e =>
      have hBase : ownedBaseR (K := K) (Sum.inl e) obs₁ = ownedBaseR (K := K) (Sum.inl e) obs₂ := by
        dsimp only [ownedBaseR]; rw [hv]
      have hPert : ownedPertR inc owner T (Sum.inl e) obs₁ lat₁ =
          ownedPertR inc owner T (Sum.inl e) obs₂ lat₂ := by
        dsimp only [ownedPertR]
        rw [hv]
        have hP1 : (∏ l ∈ Finset.univ.filter (fun l : L => owner l = e),
              (base3R K (lat₁ l).2)⁻¹ * phi3R K (lat₁ l).2) =
            ∏ l ∈ Finset.univ.filter (fun l : L => owner l = e),
              (base3R K (lat₂ l).2)⁻¹ * phi3R K (lat₂ l).2 := by
          refine Finset.prod_congr rfl fun l hl => ?_
          have hOwnL : owner l = e := (Finset.mem_filter.mp hl).2
          have hlat : lat₁ l = lat₂ l := hupa l (Or.inr (congrArg Sum.inl hOwnL))
          rw [hlat]
        have hP2 : (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
              psi3R K ((obs₁ (Sum.inr l)).2 e)) =
            ∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
              psi3R K ((obs₂ (Sum.inr l)).2 e) := by
          refine Finset.prod_congr rfl fun l hl => ?_
          rw [hpa (Sum.inr l) (Finset.mem_filter.mp hl).2]
        have hT : (fun l : inc e => if owner l.1 = e then (lat₁ l.1).1 else (obs₁ (Sum.inr l.1)).1) =
            (fun l : inc e => if owner l.1 = e then (lat₂ l.1).1 else (obs₂ (Sum.inr l.1)).1) := by
          funext l
          by_cases he : owner l.1 = e
          · rw [ite_eq_left he, ite_eq_left he]
            exact congrArg Prod.fst (hupa l.1 (Or.inr (congrArg Sum.inl he)))
          · rw [ite_eq_right he, ite_eq_right he]
            exact congrArg Prod.fst (hpa (Sum.inr l.1) ⟨l.2, Or.inl (Ne.symm he)⟩)
        rw [hP1, hP2, hT]
      rw [hBase, hPert]
    | inr l =>
      have hBase : ownedBaseR (K := K) (Sum.inr l) obs₁ = ownedBaseR (K := K) (Sum.inr l) obs₂ := by
        dsimp only [ownedBaseR]; rw [hv]
      have hPert : ownedPertR inc owner T (Sum.inr l) obs₁ lat₁ =
          ownedPertR inc owner T (Sum.inr l) obs₂ lat₂ := by
        dsimp only [ownedPertR]
        have hlat : lat₁ l = lat₂ l := hupa l (Or.inl rfl)
        rw [hv, hlat]
      rw [hBase, hPert]
  pV_sum_one := fun v obs lat => by
    rw [← map_sum, Finset.sum_add_distrib, ← map_sum, ← Finset.sum_mul, ← map_sum,
        ownedBaseR_sum_one, ownedPertR_sum_zero inc owner hOwn, map_zero, zero_mul, add_zero,
        map_one, map_one]

/-- Polynomial preimage of `fieldQ (ownedFieldModel ...) S obs` inside `Polynomial (BaseF K)`. -/
private noncomputable def ownedPolyQ {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (S : Finset (OwnedV E L)) (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    Polynomial (BaseF K) :=
  ∑ lat : (∀ l : L, Dom l × Fin 3),
    (∏ v ∈ S, (Polynomial.C (ownedBaseR (K := K) v obs) +
      Polynomial.C (ownedPertR inc owner T v obs lat) * Polynomial.X)) *
    (∏ l : L, Polynomial.C (baseDomR K (lat l).1 * base3R K (lat l).2))

/-- Polynomial preimage of `fieldQXY (ownedFieldModel ...) X Y obs` inside `Polynomial (BaseF K)`. -/
private noncomputable def ownedPolyQXY {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (X Y : Finset (OwnedV E L)) (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    Polynomial (BaseF K) :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign (ownedObsDom (E := E) Dom) => AgreeOn (X ∪ Y) obs' obs),
    ownedPolyQ inc owner T (Finset.univ \ Y) obs'

private lemma ownedFieldModel_fieldQXY_eq {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (X Y : Finset (OwnedV E L)) (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    fieldQXY (ownedFieldModel inc owner hOwn T) X Y obs =
      toPertF K (ownedPolyQXY inc owner T X Y obs) := by
  unfold fieldQXY fieldQ ownedPolyQXY ownedPolyQ ownedFieldModel
  simp only [map_sum, map_mul, map_prod]

/-- **Unconditional Regularity (`ownedFieldModel_allMargNonzero`):**
At `t = 0`, every partial interventional marginal evaluates to the product of baseline CPTs on `X`,
which is nonzero in `K(s)`! Hence `AllMargNonzero (PertF K)` holds in **EVERY** characteristic! -/
private lemma ownedFieldModel_allMargNonzero {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    AllMargNonzero (PertF K) (ownedFieldModel inc owner hOwn T) := by
  intro X P hXP obs
  unfold fieldQuery
  rw [ownedFieldModel_fieldQXY_eq]
  intro hZero
  have hPoly0 : ownedPolyQXY inc owner T X (Finset.univ \ P) obs = 0 :=
    toPertF_injective K (hZero.trans (map_zero _).symm)
  have hEval0 : (ownedPolyQXY inc owner T X (Finset.univ \ P) obs).eval 0 = 0 := by
    rw [hPoly0, Polynomial.eval_zero]
  -- Evaluate `ownedPolyQXY` at `t = 0`!
  have hQ0 : ∀ (S : Finset (OwnedV E L)) (o : ObsAssign (ownedObsDom (E := E) Dom)),
      (ownedPolyQ inc owner T S o).eval 0 = ∏ v ∈ S, ownedBaseR (K := K) v o := by
    intro S o
    unfold ownedPolyQ
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    have hTerm : ∀ lat : (∀ l : L, Dom l × Fin 3),
        Polynomial.eval 0
          ((∏ v ∈ S, (Polynomial.C (ownedBaseR (K := K) v o) +
            Polynomial.C (ownedPertR inc owner T v o lat) * Polynomial.X)) *
           (∏ l : L, Polynomial.C (baseDomR K (lat l).1 * base3R K (lat l).2))) =
        (∏ v ∈ S, ownedBaseR (K := K) v o) * ∏ l : L, (baseDomR K (lat l).1 * base3R K (lat l).2) := by
      intro lat
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero]
    simp_rw [hTerm, ← Finset.mul_sum]
    have hLat1 : (∑ lat : (∀ l : L, Dom l × Fin 3), ∏ l : L, (baseDomR K (lat l).1 * base3R K (lat l).2)) = 1 := by
      rw [← Fintype.prod_sum (fun (l : L) (x : Dom l × Fin 3) => baseDomR K x.1 * base3R K x.2)]
      refine Finset.prod_eq_one fun l _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, base3R_sum, mul_one]
      exact baseDomR_sum K
    rw [hLat1, mul_one]
  -- Sum `∏ v ∈ P, ownedBaseR v o` over `o` agreeing with `obs` outside `P \ X`!
  have hEvalCalc : (ownedPolyQXY inc owner T X (Finset.univ \ P) obs).eval 0 =
      ∏ v ∈ X, ownedBaseR (K := K) v obs := by
    unfold ownedPolyQXY
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    have hSdiff : (Finset.univ : Finset (OwnedV E L)) \ (Finset.univ \ P) = P :=
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ P)
    simp_rw [hSdiff, hQ0]
    let Z : Finset (OwnedV E L) := P \ X
    have hCompl : X ∪ (Finset.univ \ P) = Finset.univ \ Z := by
      ext v; simp only [Z, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hvP : v ∈ P <;> by_cases hvX : v ∈ X <;> simp [hvP, hvX]
    let patch : (∀ v : Z, (ownedObsDom (E := E) Dom).Dom v.1) → ObsAssign (ownedObsDom (E := E) Dom) :=
      fun w v => if hv : v ∈ Z then w ⟨v, hv⟩ else obs v
    have hFilt : Finset.univ.filter (fun o : ObsAssign (ownedObsDom (E := E) Dom) => AgreeOn (X ∪ (Finset.univ \ P)) o obs) =
        Finset.univ.image patch := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hCompl, AgreeOn]
      constructor
      · intro hAg
        refine ⟨fun v => o v.1, funext fun v => ?_⟩
        by_cases hv : v ∈ Z
        · simp [patch, hv]
        · simp only [patch, hv, ↓reduceDIte]
          exact (hAg v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).symm
      · rintro ⟨w, rfl⟩ v hv
        have hvNot : v ∉ Z := (Finset.mem_sdiff.mp hv).2
        simp [patch, hvNot]
    have hInj : Function.Injective patch := by
      intro w₁ w₂ hEq; funext ⟨v, hv⟩
      have h := congrFun hEq v; simpa [patch, hv] using h
    rw [hFilt, Finset.sum_image (fun _ _ _ _ h => hInj h)]
    have hSplitP : ∀ w : (∀ v : Z, (ownedObsDom (E := E) Dom).Dom v.1),
        (∏ v ∈ P, ownedBaseR (K := K) v (patch w)) =
        (∏ v ∈ X, ownedBaseR (K := K) v obs) *
        ∏ v : Z, ownedBaseR (K := K) v.1 (Function.update obs v.1 (w v)) := by
      intro w
      have hU : X ∪ Z = P := Finset.union_sdiff_of_subset hXP
      rw [← hU, Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.prod_congr rfl fun v hvX => ?_
        have hvNotZ : v ∉ Z := fun h => (Finset.mem_sdiff.mp h).2 hvX
        cases v with
        | inl e => simp [ownedBaseR, patch, hvNotZ]
        | inr l => simp [ownedBaseR, patch, hvNotZ]
      · rw [← Finset.prod_attach Z]
        refine Finset.prod_congr rfl fun ⟨v, hvZ⟩ _ => ?_
        cases v with
        | inl e => simp [ownedBaseR, patch, hvZ]
        | inr l => simp [ownedBaseR, patch, hvZ]
    simp_rw [hSplitP, ← Finset.mul_sum]
    have hZ1 : (∑ w : (∀ v : Z, (ownedObsDom (E := E) Dom).Dom v.1),
        ∏ v : Z, ownedBaseR (K := K) v.1 (Function.update obs v.1 (w v))) = 1 := by
      rw [← Fintype.prod_sum (fun (v : Z) (val : (ownedObsDom (E := E) Dom).Dom v.1) =>
        ownedBaseR (K := K) v.1 (Function.update obs v.1 val))]
      exact Finset.prod_eq_one (fun v _ => ownedBaseR_sum_one v.1 obs)
    rw [hZ1, mul_one]
  rw [hEvalCalc] at hEval0
  exact (Finset.prod_ne_zero_iff.mpr fun v _ => ownedBaseR_ne_zero v obs) hEval0

/-- Coefficient of subset `S ⊆ P` in the `t`-expansion of `ownedPolyQXY inc owner T J (univ \ P) obs`. -/
private noncomputable def ownedSubCoeff {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (P J S : Finset (OwnedV E L)) (obs : ObsAssign (ownedObsDom (E := E) Dom)) : BaseF K :=
  ∑ obs' ∈ Finset.univ.filter (fun o : ObsAssign (ownedObsDom (E := E) Dom) => AgreeOn (J ∪ (Finset.univ \ P)) o obs),
    ∑ lat : (∀ l : L, Dom l × Fin 3),
      (∏ v ∈ P \ S, ownedBaseR (K := K) v obs') *
      (∏ v ∈ S, ownedPertR inc owner T v obs' lat) *
      (∏ l : L, (baseDomR K (lat l).1 * base3R K (lat l).2))

/-- Polynomial expansion `ownedPolyQXY J (univ \ P) = ∑_{S ⊆ P} C(ownedSubCoeff S) * X ^ |S|`. -/
private lemma ownedPolyQXY_expand {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (P J : Finset (OwnedV E L)) (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    ownedPolyQXY inc owner T J (Finset.univ \ P) obs =
      ∑ S ∈ P.powerset, Polynomial.C (ownedSubCoeff inc owner T P J S obs) * Polynomial.X ^ S.card := by
  unfold ownedPolyQXY ownedPolyQ ownedSubCoeff
  have hSdiff : (Finset.univ : Finset (OwnedV E L)) \ (Finset.univ \ P) = P :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ P)
  simp_rw [hSdiff]
  have hProdAdd : ∀ (o : ObsAssign (ownedObsDom (E := E) Dom)) (lat : ∀ l : L, Dom l × Fin 3),
      (∏ v ∈ P, (Polynomial.C (ownedBaseR (K := K) v o) +
        Polynomial.C (ownedPertR inc owner T v o lat) * Polynomial.X)) *
      (∏ l : L, Polynomial.C (baseDomR K (lat l).1 * base3R K (lat l).2)) =
      ∑ S ∈ P.powerset,
        Polynomial.C ((∏ v ∈ P \ S, ownedBaseR (K := K) v o) *
          (∏ v ∈ S, ownedPertR inc owner T v o lat) *
          (∏ l : L, (baseDomR K (lat l).1 * base3R K (lat l).2))) * Polynomial.X ^ S.card := by
    intro o lat
    have hComm : (∏ v ∈ P, (Polynomial.C (ownedBaseR (K := K) v o) +
        Polynomial.C (ownedPertR inc owner T v o lat) * Polynomial.X)) =
        ∏ v ∈ P, (Polynomial.C (ownedPertR inc owner T v o lat) * Polynomial.X +
          Polynomial.C (ownedBaseR (K := K) v o)) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    rw [hComm, Finset.prod_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod, ← map_prod,
        map_mul, map_mul]
    ring
  simp_rw [hProdAdd]
  -- Swap sums: `∑ obs', ∑ lat, ∑ S` → `∑ S, ∑ obs', ∑ lat`!
  trans (∑ o ∈ Finset.univ.filter (fun o : ObsAssign (ownedObsDom (E := E) Dom) => AgreeOn (J ∪ (Finset.univ \ P)) o obs),
    ∑ S ∈ P.powerset,
      Polynomial.C (∑ lat : (∀ l : L, Dom l × Fin 3),
        (∏ v ∈ P \ S, ownedBaseR (K := K) v o) *
        (∏ v ∈ S, ownedPertR inc owner T v o lat) *
        (∏ l : L, (baseDomR K (lat l).1 * base3R K (lat l).2))) * Polynomial.X ^ S.card)
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_mul, ← map_sum]

/-- **Latent-Sum Evaluation for a Fixed Subset `S ⊆ P_A`:**
Summing over `lat : ∀ l, Dom l × Fin 3` vanishes UNLESS `∀ l, Sum.inl (owner l) ∈ S ↔ Sum.inr l ∈ S`,
and when that holds it collapses `lat l` to `(obs' (Sum.inr l)).1`! -/
private lemma ownedLatSum_eval {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {S : Finset (OwnedV E L)} (_hSP : S ⊆ ownedP owner A)
    (obs' : ObsAssign (ownedObsDom (E := E) Dom)) :
    (∑ lat : (∀ l : L, Dom l × Fin 3),
      (∏ v ∈ ownedP owner A \ S, ownedBaseR (K := K) v obs') *
      (∏ v ∈ S, ownedPertR inc owner T v obs' lat) *
      (∏ l : L, (baseDomR K (lat l).1 * base3R K (lat l).2))) =
    if ∀ l : L, (Sum.inl (owner l) ∈ S ↔ Sum.inr l ∈ S) then
      (∏ v ∈ ownedP owner A \ S, ownedBaseR (K := K) v obs') *
      (∏ l ∈ Finset.univ.filter (fun l : L => Sum.inr l ∈ S),
        (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          phi3R K ((obs' (Sum.inr l)).2 e)) *
        (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          base3R K ((obs' (Sum.inr l)).2 e))) *
      (∏ e ∈ Finset.univ.filter (fun e : E => Sum.inl e ∈ S),
        phi3R K (obs' (Sum.inl e)) *
        (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          psi3R K ((obs' (Sum.inr l)).2 e)) *
        embedK K (T e (fun l => (obs' (Sum.inr l.1)).1)))
    else 0 := by
  let S_E : Finset E := Finset.univ.filter (fun e : E => Sum.inl e ∈ S)
  let S_L : Finset L := Finset.univ.filter (fun l : L => Sum.inr l ∈ S)
  have hS_split : S = S_E.image Sum.inl ∪ S_L.image Sum.inr := by
    ext v; cases v with
    | inl e => simp [S_E, S_L]
    | inr l => simp [S_E, S_L]
  have hS_disj : Disjoint (S_E.image Sum.inl) (S_L.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact nomatch h
  -- Rewrite the `S`-product as product over `S_E` times product over `S_L`, and split `lat` into `(x, c)`!
  let eLat : ((∀ l : L, Dom l) × (∀ l : L, Fin 3)) ≃ (∀ l : L, Dom l × Fin 3) :=
    { toFun := fun xc l => (xc.1 l, xc.2 l)
      invFun := fun lat => (fun l => (lat l).1, fun l => (lat l).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eLat, Fintype.sum_prod_type]
  -- Factor `c : ∀ l : L, Fin 3` out of the inner sum!
  have hExpand : ∀ (x : ∀ l : L, Dom l) (c : ∀ l : L, Fin 3),
      (∏ v ∈ ownedP owner A \ S, ownedBaseR (K := K) v obs') *
      (∏ v ∈ S, ownedPertR inc owner T v obs' (eLat (x, c))) *
      (∏ l : L, (baseDomR K (eLat (x, c) l).1 * base3R K (eLat (x, c) l).2)) =
      ((∏ v ∈ ownedP owner A \ S, ownedBaseR (K := K) v obs') *
       (∏ l ∈ S_L,
         (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
           phi3R K ((obs' (Sum.inr l)).2 e)) *
         (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
           base3R K ((obs' (Sum.inr l)).2 e))) *
       (∏ e ∈ S_E,
         phi3R K (obs' (Sum.inl e)) *
         (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
           psi3R K ((obs' (Sum.inr l)).2 e)) *
         embedK K (T e (fun l => if owner l.1 = e then x l.1 else (obs' (Sum.inr l.1)).1))) *
       (∏ l : L, baseDomR K (x l) *
         (if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then (baseDomR K (x l))⁻¹ else 0) else 1))) *
      (∏ l : L, base3R K (c l) *
        (if owner l ∈ S_E then (base3R K (c l))⁻¹ * phi3R K (c l) else 1) *
        (if l ∈ S_L then psi3R K (c l) else 1)) := by
    intro x c
    rw [hS_split, Finset.prod_union hS_disj,
        Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
    have hOwnerProd : (∏ e ∈ S_E, ∏ l ∈ Finset.univ.filter (fun l : L => owner l = e),
          (base3R K (c l))⁻¹ * phi3R K (c l)) =
        ∏ l : L, if owner l ∈ S_E then (base3R K (c l))⁻¹ * phi3R K (c l) else 1 := by
      rw [← Finset.prod_biUnion]
      · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext l; simp [Finset.mem_biUnion]
      · intro e₁ _ e₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro l h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hSL_x : (∏ l ∈ S_L, if (obs' (Sum.inr l)).1 = x l then (baseDomR K (x l))⁻¹ else 0) =
        ∏ l : L, if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then (baseDomR K (x l))⁻¹ else 0) else 1 := by
      symm
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr (by ext l; simp) (fun _ _ => rfl)
    have hSL_c : (∏ l ∈ S_L, psi3R K (c l)) = ∏ l : L, if l ∈ S_L then psi3R K (c l) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr (by ext l; simp) (fun _ _ => rfl)
    simp only [ownedPertR, eLat, Equiv.coe_fn_mk]
    simp only [Finset.prod_mul_distrib]
    simp only [Finset.prod_mul_distrib] at hOwnerProd
    rw [hOwnerProd, hSL_x, hSL_c]
    ring
  simp_rw [hExpand, ← Finset.mul_sum]
  -- Evaluate the `c`-sum!
  have hCSum : (∑ c : (∀ l : L, Fin 3),
      ∏ l : L, base3R K (c l) *
        (if owner l ∈ S_E then (base3R K (c l))⁻¹ * phi3R K (c l) else 1) *
        (if l ∈ S_L then psi3R K (c l) else 1)) =
      if ∀ l : L, (Sum.inl (owner l) ∈ S ↔ Sum.inr l ∈ S) then 1 else 0 := by
    rw [← Fintype.prod_sum (fun (l : L) (cl : Fin 3) =>
      base3R K cl * (if owner l ∈ S_E then (base3R K cl)⁻¹ * phi3R K cl else 1) *
        (if l ∈ S_L then psi3R K cl else 1))]
    have hSingle : ∀ l : L,
        (∑ cl : Fin 3, base3R K cl *
          (if owner l ∈ S_E then (base3R K cl)⁻¹ * phi3R K cl else 1) *
          (if l ∈ S_L then psi3R K cl else 1)) =
        if (Sum.inl (owner l) ∈ S ↔ Sum.inr l ∈ S) then 1 else 0 := by
      intro l
      have h1 : owner l ∈ S_E ↔ Sum.inl (owner l) ∈ S := by simp [S_E]
      have h2 : l ∈ S_L ↔ Sum.inr l ∈ S := by simp [S_L]
      by_cases hE : owner l ∈ S_E <;> by_cases hL : l ∈ S_L
      · simp only [hE, hL, ↓reduceIte, h1.mp hE, h2.mp hL]
        have hCancel : ∀ cl : Fin 3, base3R K cl * ((base3R K cl)⁻¹ * phi3R K cl) * psi3R K cl =
            phi3R K cl * psi3R K cl := fun cl => by
          rw [← mul_assoc, mul_inv_cancel₀ (base3R_ne_zero K cl), one_mul]
        simp_rw [hCancel]; exact phi3R_mul_psi3R_sum K
      · simp only [hE, hL, ↓reduceIte, mul_one, h1.mp hE, show ¬ Sum.inr l ∈ S from fun h => hL (h2.mpr h),
          iff_false, not_true_eq_false]
        have hCancel : ∀ cl : Fin 3, base3R K cl * ((base3R K cl)⁻¹ * phi3R K cl) = phi3R K cl := fun cl => by
          rw [← mul_assoc, mul_inv_cancel₀ (base3R_ne_zero K cl), one_mul]
        simp_rw [hCancel]; exact phi3R_sum K
      · simp only [hE, hL, ↓reduceIte, mul_one, show ¬ Sum.inl (owner l) ∈ S from fun h => hE (h1.mpr h),
          h2.mp hL, false_iff, not_true_eq_false]
        exact base3R_mul_psi3R_sum K
      · simp only [hE, hL, ↓reduceIte, mul_one, show ¬ Sum.inl (owner l) ∈ S from fun h => hE (h1.mpr h),
          show ¬ Sum.inr l ∈ S from fun h => hL (h2.mpr h)]
        exact base3R_sum K
    simp_rw [hSingle]
    by_cases hAll : ∀ l : L, (Sum.inl (owner l) ∈ S ↔ Sum.inr l ∈ S)
    · rw [ite_eq_left hAll]
      exact Finset.prod_eq_one (fun l _ => ite_eq_left (hAll l))
    · rw [ite_eq_right hAll]
      rcases Classical.not_forall.mp hAll with ⟨l₀, hl₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right hl₀)
  simp_rw [hCSum]
  by_cases hAll : ∀ l : L, (Sum.inl (owner l) ∈ S ↔ Sum.inr l ∈ S)
  · rw [ite_eq_left hAll, ite_eq_left hAll, Finset.sum_congr rfl (fun x _ => mul_one _)]
    -- Now evaluate the `x`-sum: for `l ∈ S_L`, `x l` is forced to `(obs' (Sum.inr l)).1`!
    have hXTerm : ∀ x : (∀ l : L, Dom l),
        (∏ e ∈ S_E,
          phi3R K (obs' (Sum.inl e)) *
          (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((obs' (Sum.inr l)).2 e)) *
          embedK K (T e (fun l => if owner l.1 = e then x l.1 else (obs' (Sum.inr l.1)).1))) *
        (∏ l : L, baseDomR K (x l) *
          (if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then (baseDomR K (x l))⁻¹ else 0) else 1)) =
        (∏ e ∈ S_E,
          phi3R K (obs' (Sum.inl e)) *
          (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((obs' (Sum.inr l)).2 e)) *
          embedK K (T e (fun l => (obs' (Sum.inr l.1)).1))) *
        (∏ l : L, if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then 1 else 0) else baseDomR K (x l)) := by
      intro x
      have hWt : ∀ l : L,
          baseDomR K (x l) * (if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then (baseDomR K (x l))⁻¹ else 0) else 1) =
          if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then 1 else 0) else baseDomR K (x l) := by
        intro l
        by_cases hl : l ∈ S_L
        · rw [ite_eq_left hl, ite_eq_left hl]
          by_cases hx : (obs' (Sum.inr l)).1 = x l
          · rw [ite_eq_left hx, ite_eq_left hx, mul_inv_cancel₀ (baseDomR_ne_zero K _)]
          · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
        · rw [ite_eq_right hl, ite_eq_right hl, mul_one]
      simp_rw [hWt]
      by_cases hMatch : ∀ l ∈ S_L, (obs' (Sum.inr l)).1 = x l
      · congr 1
        refine Finset.prod_congr rfl fun e heSE => ?_
        congr 1; apply congrArg (embedK K); apply congrArg (T e); funext ⟨l, hl⟩
        by_cases he : owner l = e
        · rw [ite_eq_left he]
          have hlSL : l ∈ S_L := Finset.mem_filter.mpr ⟨Finset.mem_univ l,
            (hAll l).mp (he.symm ▸ (Finset.mem_filter.mp heSE).2)⟩
          exact (hMatch l hlSL).symm
        · rw [ite_eq_right he]
      · push Not at hMatch
        rcases hMatch with ⟨l₀, hl₀SL, hne⟩
        have hZero : (∏ l : L, if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then 1 else 0) else baseDomR K (x l)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ l₀) (by rw [ite_eq_left hl₀SL, ite_eq_right hne])
        rw [hZero, mul_zero, mul_zero]
    have hPull : ∀ x : (∀ l : L, Dom l),
        (∏ v ∈ ownedP owner A \ S, ownedBaseR (K := K) v obs') *
        (∏ l ∈ S_L,
          (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            phi3R K ((obs' (Sum.inr l)).2 e)) *
          (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            base3R K ((obs' (Sum.inr l)).2 e))) *
        (∏ e ∈ S_E,
          phi3R K (obs' (Sum.inl e)) *
          (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((obs' (Sum.inr l)).2 e)) *
          embedK K (T e (fun l => if owner l.1 = e then x l.1 else (obs' (Sum.inr l.1)).1))) *
        (∏ l : L, baseDomR K (x l) *
          (if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then (baseDomR K (x l))⁻¹ else 0) else 1)) =
        ((∏ v ∈ ownedP owner A \ S, ownedBaseR (K := K) v obs') *
         (∏ l ∈ S_L,
           (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
             phi3R K ((obs' (Sum.inr l)).2 e)) *
           (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
             base3R K ((obs' (Sum.inr l)).2 e))) *
         (∏ e ∈ S_E,
           phi3R K (obs' (Sum.inl e)) *
           (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
             psi3R K ((obs' (Sum.inr l)).2 e)) *
           embedK K (T e (fun l => (obs' (Sum.inr l.1)).1)))) *
        (∏ l : L, if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then 1 else 0) else baseDomR K (x l)) := by
      intro x; rw [mul_assoc (_ * _), hXTerm x, ← mul_assoc]
    rw [Finset.sum_congr rfl (fun x _ => hPull x), ← Finset.mul_sum]
    have hSum1 : (∑ x : (∀ l : L, Dom l),
        ∏ l : L, if l ∈ S_L then (if (obs' (Sum.inr l)).1 = x l then 1 else 0) else baseDomR K (x l)) = 1 := by
      rw [← Fintype.prod_sum (fun (l : L) (xl : Dom l) =>
        if l ∈ S_L then (if (obs' (Sum.inr l)).1 = xl then 1 else 0) else baseDomR K xl)]
      refine Finset.prod_eq_one fun l _ => ?_
      by_cases hl : l ∈ S_L
      · simp only [hl, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
      · simp only [hl, ↓reduceIte]; exact baseDomR_sum K
    rw [hSum1, mul_one]
  · rw [ite_eq_right hAll, ite_eq_right hAll]
    exact Finset.sum_eq_zero (fun x _ => mul_zero _)

/-- **Full-Subset Evaluation (`ownedSubCoeff_full_eq`):**
For ANY boundary-closed `(A, O)` (covering BOTH every premise `(A, O) ∈ Prem` AND the target `(Finset.univ, ∅)`!),
the top-subset `S = ownedP owner A` coefficient equals a `T`-independent observation prefactor times
`embedK K (evalSubTNK inc T A O (fun l => (obs (Sum.inr l.1)).1))`! -/
private lemma ownedSubCoeff_full_eq {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {O : Finset L}
    (hBC : IsBoundaryClosedAny inc A O)
    (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    ownedSubCoeff inc owner T (ownedP owner A) (ownedJ owner A O) (ownedP owner A) obs =
      ((∏ l ∈ Finset.univ.filter (fun l : L => owner l ∈ A ∧ l ∉ A.biUnion inc \ O),
          (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            phi3R K ((obs (Sum.inr l)).2 e)) *
          (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            base3R K ((obs (Sum.inr l)).2 e))) *
       (∏ e ∈ A,
          phi3R K (obs (Sum.inl e)) *
          ∏ l ∈ Finset.univ.filter (fun l : L => l ∉ A.biUnion inc \ O ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((obs (Sum.inr l)).2 e))) *
      embedK K (evalSubTNK inc T A O (fun l => (obs (Sum.inr l.1)).1)) := by
  let P := ownedP owner A
  let J := ownedJ owner A O
  let W : Finset L := A.biUnion inc \ O
  have hPJ : P \ J = W.image Sum.inr := by
    ext v; cases v with
    | inl e =>
      simp only [P, J, Finset.mem_sdiff, mem_ownedP, ownedJ, Finset.mem_union, Finset.mem_image,
        Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      exact ⟨fun ⟨h1, h2⟩ => absurd h1 h2, fun h => False.elim h⟩
    | inr l =>
      simp only [P, J, W, Finset.mem_sdiff, mem_ownedP, ownedJ, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
        exists_eq_right, not_and]
      constructor
      · rintro ⟨hlA, hnotO⟩
        exact ⟨Finset.mem_biUnion.mpr ⟨owner l, hlA, hOwn l⟩, fun hlO => hnotO hlO hlA⟩
      · rintro ⟨hlBi, hlNotO⟩
        exact ⟨hBC l (Finset.mem_sdiff.mpr ⟨hlBi, hlNotO⟩) (owner l) (hOwn l), fun hlO _ => hlNotO hlO⟩
  have hCompl : J ∪ (Finset.univ \ P) = Finset.univ \ (W.image Sum.inr) := by
    rw [← hPJ]
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hvP : v ∈ P <;> by_cases hvJ : v ∈ J <;> simp [hvP, hvJ]
  have hOwnP : ∀ l : L, (Sum.inl (owner l) ∈ P ↔ Sum.inr l ∈ P) := fun l => by
    simp only [P, mem_ownedP]
  have hFiltE : Finset.univ.filter (fun e : E => Sum.inl e ∈ P) = A := by
    ext e; simp [P, mem_ownedP]
  have hFiltL : Finset.univ.filter (fun l : L => Sum.inr l ∈ P) = Finset.univ.filter (fun l : L => owner l ∈ A) := by
    ext l; simp [P, mem_ownedP]
  have hW_sub_own : W ⊆ Finset.univ.filter (fun l : L => owner l ∈ A) := fun l hlW =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, hBC l hlW (owner l) (hOwn l)⟩
  unfold ownedSubCoeff
  have hInner : ∀ obs' : ObsAssign (ownedObsDom (E := E) Dom),
      (∑ lat : (∀ l : L, Dom l × Fin 3),
        (∏ v ∈ P \ P, ownedBaseR (K := K) v obs') *
        (∏ v ∈ P, ownedPertR inc owner T v obs' lat) *
        (∏ l : L, (baseDomR K (lat l).1 * base3R K (lat l).2))) =
      (∏ l ∈ Finset.univ.filter (fun l : L => owner l ∈ A),
        (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          phi3R K ((obs' (Sum.inr l)).2 e)) *
        (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          base3R K ((obs' (Sum.inr l)).2 e))) *
      (∏ e ∈ A,
        phi3R K (obs' (Sum.inl e)) *
        (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          psi3R K ((obs' (Sum.inr l)).2 e)) *
        embedK K (T e (fun l => (obs' (Sum.inr l.1)).1))) := fun obs' => by
    rw [ownedLatSum_eval inc owner T Finset.Subset.rfl, ite_eq_left hOwnP,
        Finset.sdiff_self, Finset.prod_empty, one_mul, hFiltE, hFiltL]
  rw [Finset.sum_congr rfl (fun obs' _ => hInner obs')]
  let patch : LegAssign Dom W × (∀ l : W, E → Fin 3) → ObsAssign (ownedObsDom (E := E) Dom) :=
    fun wb v =>
      match v with
      | Sum.inl e => obs (Sum.inl e)
      | Sum.inr l => if hl : l ∈ W then (wb.1 ⟨l, hl⟩, wb.2 ⟨l, hl⟩) else obs (Sum.inr l)
  have hFilt : Finset.univ.filter (fun o : ObsAssign (ownedObsDom (E := E) Dom) =>
        AgreeOn (J ∪ (Finset.univ \ P)) o obs) = Finset.univ.image patch := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hCompl, AgreeOn]
    constructor
    · intro hAg
      refine ⟨(fun l => (o (Sum.inr l.1)).1, fun l => (o (Sum.inr l.1)).2), funext fun v => ?_⟩
      cases v with
      | inl e =>
        have hNot : (Sum.inl e : OwnedV E L) ∉ W.image Sum.inr := by simp
        exact (hAg (Sum.inl e) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩)).symm
      | inr l =>
        by_cases hl : l ∈ W
        · simp only [patch, hl, ↓reduceDIte]; rfl
        · simp only [patch, hl, ↓reduceDIte]
          have hNot : (Sum.inr l : OwnedV E L) ∉ W.image Sum.inr := by simpa
          exact (hAg (Sum.inr l) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩)).symm
    · rintro ⟨wb, rfl⟩ v hv
      have hvNot : v ∉ W.image Sum.inr := (Finset.mem_sdiff.mp hv).2
      cases v with
      | inl e => rfl
      | inr l =>
        have hl : l ∉ W := fun h => hvNot (Finset.mem_image.mpr ⟨l, h, rfl⟩)
        simp [patch, hl]
  have hInj : Function.Injective patch := by
    intro wb₁ wb₂ hEq; apply Prod.ext
    · funext ⟨l, hl⟩
      have h := congrFun hEq (Sum.inr l); simp only [patch, hl, ↓reduceDIte] at h
      exact congrArg Prod.fst h
    · funext ⟨l, hl⟩ e
      have h := congrFun hEq (Sum.inr l); simp only [patch, hl, ↓reduceDIte] at h
      exact congrFun (congrArg Prod.snd h) e
  rw [hFilt, Finset.sum_image (fun _ _ _ _ h => hInj h), Fintype.sum_prod_type]
  -- For each `w : LegAssign Dom W` and `b : ∀ l : W, E → Fin 3`, separate `l ∈ W` from `l ∉ W`!
  let prefObs : BaseF K :=
    (∏ l ∈ Finset.univ.filter (fun l : L => owner l ∈ A ∧ l ∉ W),
      (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
        phi3R K ((obs (Sum.inr l)).2 e)) *
      (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
        base3R K ((obs (Sum.inr l)).2 e))) *
    (∏ e ∈ A,
      phi3R K (obs (Sum.inl e)) *
      ∏ l ∈ Finset.univ.filter (fun l : L => l ∉ W ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
        psi3R K ((obs (Sum.inr l)).2 e))
  have hSplitWB : ∀ (w : LegAssign Dom W) (b : ∀ l : W, E → Fin 3),
      (∏ l ∈ Finset.univ.filter (fun l : L => owner l ∈ A),
        (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          phi3R K ((patch (w, b) (Sum.inr l)).2 e)) *
        (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          base3R K ((patch (w, b) (Sum.inr l)).2 e))) *
      (∏ e ∈ A,
        phi3R K (patch (w, b) (Sum.inl e)) *
        (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          psi3R K ((patch (w, b) (Sum.inr l)).2 e)) *
        embedK K (T e (fun l => (patch (w, b) (Sum.inr l.1)).1))) =
      (prefObs *
       embedK K (∏ e : A, T e.1 (fun l =>
         if hl : l.1 ∈ O then (obs (Sum.inr l.1)).1
         else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hl⟩⟩))) *
      (∏ l : W, ∏ e : E,
        if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then
          phi3R K (b l e) * psi3R K (b l e)
        else base3R K (b l e)) := by
    intro w b
    -- Split the `owner l ∈ A` product into `W` and `{owner l ∈ A ∧ l ∉ W}`:
    have hPartL : Finset.univ.filter (fun l : L => owner l ∈ A) =
        W ∪ Finset.univ.filter (fun l : L => owner l ∈ A ∧ l ∉ W) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hlA; by_cases hlW : l ∈ W
        · exact Or.inl hlW
        · exact Or.inr ⟨hlA, hlW⟩
      · rintro (hlW | ⟨hlA, _⟩)
        · exact (Finset.mem_filter.mp (hW_sub_own hlW)).2
        · exact hlA
    have hDisjL : Disjoint W (Finset.univ.filter (fun l : L => owner l ∈ A ∧ l ∉ W)) := by
      rw [Finset.disjoint_left]; intro l hlW h2; exact (Finset.mem_filter.mp h2).2.2 hlW
    rw [hPartL, Finset.prod_union hDisjL]
    have hL_out : (∏ l ∈ Finset.univ.filter (fun l : L => owner l ∈ A ∧ l ∉ W),
          (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            phi3R K ((patch (w, b) (Sum.inr l)).2 e)) *
          (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            base3R K ((patch (w, b) (Sum.inr l)).2 e))) =
        ∏ l ∈ Finset.univ.filter (fun l : L => owner l ∈ A ∧ l ∉ W),
          (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            phi3R K ((obs (Sum.inr l)).2 e)) *
          (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            base3R K ((obs (Sum.inr l)).2 e)) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have hNotW : l ∉ W := (Finset.mem_filter.mp hl).2.2
      simp only [patch, hNotW, ↓reduceDIte]
    have hL_in : (∏ l ∈ W,
          (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            phi3R K ((patch (w, b) (Sum.inr l)).2 e)) *
          (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            base3R K ((patch (w, b) (Sum.inr l)).2 e))) =
        ∏ l : W, ∏ e : E,
          if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then phi3R K (b l e) else base3R K (b l e) := by
      rw [← Finset.prod_attach W]
      refine Finset.prod_congr rfl fun ⟨l, hlW⟩ _ => ?_
      simp only [patch, hlW, ↓reduceDIte, Finset.prod_ite]
    -- Split the `psi3R` product over `e ∈ A` into `l ∈ W` and `l ∉ W`:
    have hPsiSplit : ∀ e ∈ A,
        (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          psi3R K ((patch (w, b) (Sum.inr l)).2 e)) =
        (∏ l ∈ Finset.univ.filter (fun l : L => l ∉ W ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
          psi3R K ((obs (Sum.inr l)).2 e)) *
        (∏ l : W, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then psi3R K (b l e) else 1) := by
      intro e _
      have hP : Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)) =
          Finset.univ.filter (fun l : L => l ∉ W ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)) ∪
          Finset.univ.filter (fun l : L => l ∈ W ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hlW : l ∈ W <;> simp [hlW]
      have hD : Disjoint (Finset.univ.filter (fun l : L => l ∉ W ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)))
          (Finset.univ.filter (fun l : L => l ∈ W ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e))) := by
        rw [Finset.disjoint_left]; intro l h1 h2
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      rw [hP, Finset.prod_union hD]
      congr 1
      · refine Finset.prod_congr rfl fun l hl => ?_
        have hNotW : l ∉ W := (Finset.mem_filter.mp hl).2.1
        simp only [patch, hNotW, ↓reduceDIte]
      · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_bij (fun l hl => ⟨l, (Finset.mem_filter.mp hl).2.1⟩)
          (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨l, hlW⟩ hl => ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlW, (Finset.mem_filter.mp hl).2⟩, rfl⟩)
          (fun l hl => by simp only [patch, (Finset.mem_filter.mp hl).2.1, ↓reduceDIte])
    -- Swap `∏ e ∈ A, ∏ l : W` into `∏ l : W, ∏ e : E` (using `hBC`: every `e` with `ownedDir (inr l) (inl e)` for `l ∈ W` lies in `A`!):
    have hPsiW : (∏ e ∈ A, ∏ l : W, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then psi3R K (b l e) else 1) =
        ∏ l : W, ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then psi3R K (b l e) else 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun ⟨l, hlW⟩ _ => ?_
      refine Finset.prod_subset (Finset.subset_univ A) fun e _ heNotA => ?_
      have hNotDir : ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e) := fun hdir =>
        heNotA (hBC l hlW e hdir.1)
      rw [ite_eq_right hNotDir]
    -- Match `T e` evaluation on `patch (w, b)` with `evalSubTNK`!
    have hTMatch : (∏ e ∈ A, embedK K (T e (fun l => (patch (w, b) (Sum.inr l.1)).1))) =
        embedK K (∏ e : A, T e.1 (fun l =>
          if hl : l.1 ∈ O then (obs (Sum.inr l.1)).1
          else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hl⟩⟩)) := by
      rw [map_prod, ← Finset.prod_attach A]
      refine Finset.prod_congr rfl fun ⟨e, heA⟩ _ => ?_
      congr 1; apply congrArg (T e); funext ⟨l, hle⟩
      by_cases hlO : l ∈ O
      · have hNotW : l ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hlO
        simp only [patch, hNotW, hlO, ↓reduceDIte]
      · have hlW : l ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heA, hle⟩, hlO⟩
        simp only [patch, hlW, hlO, ↓reduceDIte]
    have hCombB : (∏ l : W, ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then phi3R K (b l e) else base3R K (b l e)) *
        (∏ l : W, ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then psi3R K (b l e) else 1) =
        ∏ l : W, ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then phi3R K (b l e) * psi3R K (b l e) else base3R K (b l e) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases hd : ownedDir inc owner (Sum.inr l.1) (Sum.inl e) <;> simp [hd]
    have hAProd : (∏ e ∈ A,
          phi3R K (patch (w, b) (Sum.inl e)) *
          (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((patch (w, b) (Sum.inr l)).2 e)) *
          embedK K (T e (fun l => (patch (w, b) (Sum.inr l.1)).1))) =
        (∏ e ∈ A, phi3R K (obs (Sum.inl e)) *
          ∏ l ∈ Finset.univ.filter (fun l : L => l ∉ W ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((obs (Sum.inr l)).2 e)) *
        (∏ l : W, ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then psi3R K (b l e) else 1) *
        embedK K (∏ e : A, T e.1 (fun l =>
          if hl : l.1 ∈ O then (obs (Sum.inr l.1)).1
          else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hl⟩⟩)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hTMatch]
      have h1 : (∏ e ∈ A, phi3R K (patch (w, b) (Sum.inl e))) = ∏ e ∈ A, phi3R K (obs (Sum.inl e)) :=
        Finset.prod_congr rfl (fun _ _ => rfl)
      have h2 : (∏ e ∈ A, ∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((patch (w, b) (Sum.inr l)).2 e)) =
          (∏ e ∈ A, ∏ l ∈ Finset.univ.filter (fun l : L => l ∉ W ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((obs (Sum.inr l)).2 e)) *
          (∏ l : W, ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then psi3R K (b l e) else 1) := by
        rw [Finset.prod_congr rfl hPsiSplit, Finset.prod_mul_distrib, hPsiW]
      rw [h1, h2, Finset.prod_mul_distrib]; ring
    rw [hL_out, hL_in, hAProd]
    calc _ = prefObs *
          embedK K (∏ e : A, T e.1 (fun l =>
            if hl : l.1 ∈ O then (obs (Sum.inr l.1)).1
            else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hl⟩⟩)) *
          ((∏ l : W, ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then phi3R K (b l e) else base3R K (b l e)) *
           (∏ l : W, ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then psi3R K (b l e) else 1)) := by
          dsimp only [prefObs]; ring
      _ = _ := by rw [hCombB]
  simp_rw [hSplitWB, ← Finset.mul_sum]
  have hBSum1 : (∑ b : (∀ l : W, E → Fin 3),
      ∏ l : W, ∏ e : E,
        if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then phi3R K (b l e) * psi3R K (b l e) else base3R K (b l e)) = 1 := by
    rw [← Fintype.prod_sum (fun (l : W) (f : E → Fin 3) =>
      ∏ e : E, if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then phi3R K (f e) * psi3R K (f e) else base3R K (f e))]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← Fintype.prod_sum (fun (e : E) (x : Fin 3) =>
      if ownedDir inc owner (Sum.inr l.1) (Sum.inl e) then phi3R K x * psi3R K x else base3R K x)]
    refine Finset.prod_eq_one fun e _ => ?_
    by_cases hd : ownedDir inc owner (Sum.inr l.1) (Sum.inl e)
    · simp only [hd, ↓reduceIte]; exact phi3R_mul_psi3R_sum K
    · simp only [hd, ↓reduceIte]; exact base3R_sum K
  simp_rw [hBSum1, mul_one, ← Finset.mul_sum, ← map_sum]
  rfl

/-- **Proper-Subset Vanishing (`ownedSubCoeff_proper_zero`):**
Under `IsBoundaryClosedAny inc A O` and `IsInternalConn inc A O`, EVERY nonempty proper subset
`S ⊊ ownedP owner A` has `ownedSubCoeff = 0`! -/
private lemma ownedSubCoeff_proper_zero {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {O : Finset L}
    (hBC : IsBoundaryClosedAny inc A O) (hIC : IsInternalConn inc A O)
    {S : Finset (OwnedV E L)} (hSP : S ⊆ ownedP owner A) (hSne : S.Nonempty) (hSneP : S ≠ ownedP owner A)
    (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    ownedSubCoeff inc owner T (ownedP owner A) (ownedJ owner A O) S obs = 0 := by
  let P := ownedP owner A
  let J := ownedJ owner A O
  let W : Finset L := A.biUnion inc \ O
  have hPJ : P \ J = W.image Sum.inr := by
    ext v; cases v with
    | inl e =>
      simp only [P, J, Finset.mem_sdiff, mem_ownedP, ownedJ, Finset.mem_union, Finset.mem_image,
        Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      exact ⟨fun ⟨h1, h2⟩ => absurd h1 h2, fun h => False.elim h⟩
    | inr l =>
      simp only [P, J, W, Finset.mem_sdiff, mem_ownedP, ownedJ, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
        exists_eq_right, not_and]
      constructor
      · rintro ⟨hlA, hnotO⟩
        exact ⟨Finset.mem_biUnion.mpr ⟨owner l, hlA, hOwn l⟩, fun hlO => hnotO hlO hlA⟩
      · rintro ⟨hlBi, hlNotO⟩
        exact ⟨hBC l (Finset.mem_sdiff.mpr ⟨hlBi, hlNotO⟩) (owner l) (hOwn l), fun hlO _ => hlNotO hlO⟩
  have hCompl : J ∪ (Finset.univ \ P) = Finset.univ \ (W.image Sum.inr) := by
    rw [← hPJ]
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hvP : v ∈ P <;> by_cases hvJ : v ∈ J <;> simp [hvP, hvJ]
  unfold ownedSubCoeff
  rw [Finset.sum_congr rfl (fun obs' _ => ownedLatSum_eval inc owner T hSP obs')]
  by_cases hOwnS : ∀ l : L, (Sum.inl (owner l) ∈ S ↔ Sum.inr l ∈ S)
  · rw [Finset.sum_congr rfl (fun obs' _ => ite_eq_left hOwnS)]
    -- Because `S ⊆ P`, `S.Nonempty`, `S ≠ P`, and `hOwnS`, `S_E` is a nonempty proper subset of `A`!
    -- By `IsInternalConn`, there exists `l₀ ∈ W` and `e₀ ∈ A` with `ownedDir (inr l₀) (inl e₀)` and `¬ (inr l₀ ∈ S ↔ inl e₀ ∈ S)`!
    have hBadEdge : ∃ l₀ ∈ W, ∃ e₀ : E, ownedDir inc owner (Sum.inr l₀) (Sum.inl e₀) ∧
        ¬ (Sum.inr l₀ ∈ S ↔ Sum.inl e₀ ∈ S) := by
      by_contra hAllGood; push Not at hAllGood
      have hAdjIff : ∀ e₁ e₂ : E, internalAdj inc A O e₁ e₂ → (Sum.inl e₁ ∈ S ↔ Sum.inl e₂ ∈ S) := by
        intro e₁ e₂ ⟨_, _, l, hlW, hl1, hl2⟩
        have hSite : ∀ e : E, l ∈ inc e → (Sum.inl (owner l) ∈ S ↔ Sum.inl e ∈ S) := by
          intro e hle
          by_cases he : e = owner l
          · rw [he]
          · exact (hOwnS l).trans (hAllGood l hlW e ⟨hle, Or.inl he⟩)
        exact (hSite e₁ hl1).symm.trans (hSite e₂ hl2)
      -- Pick `e₁ ∈ A` with `Sum.inl e₁ ∈ S` (from `S.Nonempty` and `hOwnS`):
      have hExIn : ∃ e₁ ∈ A, Sum.inl e₁ ∈ S := by
        rcases hSne with ⟨v, hvS⟩
        cases v with
        | inl e => exact ⟨e, (mem_ownedP owner A _).mp (hSP hvS), hvS⟩
        | inr l => exact ⟨owner l, (mem_ownedP owner A _).mp (hSP hvS), (hOwnS l).mpr hvS⟩
      rcases hExIn with ⟨e₁, he₁A, he₁S⟩
      have hReachIn : ∀ x, Relation.ReflTransGen (internalAdj inc A O) e₁ x → Sum.inl x ∈ S := by
        intro x hPath
        induction hPath with
        | refl => exact he₁S
        | tail _ hstep ih => exact (hAdjIff _ _ hstep).mp ih
      have hAllIn : ∀ e ∈ A, Sum.inl e ∈ S := fun e heA => hReachIn e (hIC.2 e₁ he₁A e heA)
      apply hSneP
      apply Finset.Subset.antisymm hSP
      intro v hvP; cases v with
      | inl e => exact hAllIn e ((mem_ownedP owner A _).mp hvP)
      | inr l => exact (hOwnS l).mp (hAllIn (owner l) ((mem_ownedP owner A _).mp hvP))
    rcases hBadEdge with ⟨l₀, hl₀W, e₀, hDir0, hDiff0⟩
    have hl₀A : owner l₀ ∈ A := hBC l₀ hl₀W (owner l₀) (hOwn l₀)
    -- Partition the `obs'` sum into 3-element fibers varying ONLY `(obs' (Sum.inr l₀)).2 e₀ : Fin 3`!
    let mkVal (o : ObsAssign (ownedObsDom (E := E) Dom)) (x : Fin 3) :
        (ownedObsDom (E := E) Dom).Dom (Sum.inr l₀) :=
      ((o (Sum.inr l₀)).1, Function.update (o (Sum.inr l₀)).2 e₀ x)
    let setBit (o : ObsAssign (ownedObsDom (E := E) Dom)) (x : Fin 3) :
        ObsAssign (ownedObsDom (E := E) Dom) :=
      Function.update o (Sum.inr l₀) (mkVal o x)
    have hSetBit_ne : ∀ (o : ObsAssign (ownedObsDom (E := E) Dom)) (x : Fin 3) (v : OwnedV E L),
        v ≠ Sum.inr l₀ → setBit o x v = o v := fun o x v hv =>
      Function.update_of_ne hv _ _
    have hSetBit_self : ∀ (o : ObsAssign (ownedObsDom (E := E) Dom)) (x : Fin 3),
        setBit o x (Sum.inr l₀) = mkVal o x := fun o x =>
      Function.update_self _ _ _
    let F := Finset.univ.filter (fun o : ObsAssign (ownedObsDom (E := E) Dom) =>
      AgreeOn (J ∪ (Finset.univ \ P)) o obs)
    let F0 := F.filter (fun o => (o (Sum.inr l₀)).2 e₀ = 0)
    have hF_eq : F = (F0 ×ˢ (Finset.univ : Finset (Fin 3))).image (fun ox => setBit ox.1 ox.2) := by
      ext o; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists, F0, Finset.mem_filter]
      constructor
      · intro hoF
        refine ⟨setBit o 0, (o (Sum.inr l₀)).2 e₀, ⟨?_, ?_⟩, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hCompl, AgreeOn] at hoF ⊢
          intro v hv
          have hne : v ≠ Sum.inr l₀ := fun h => (Finset.mem_sdiff.mp hv).2 (h.symm ▸ Finset.mem_image.mpr ⟨l₀, hl₀W, rfl⟩)
          rw [hSetBit_ne o 0 v hne]
          exact hoF v hv
        · have h2 := congrArg (fun p : Dom l₀ × (E → Fin 3) => p.2) (hSetBit_self o 0)
          exact (congrFun h2 e₀).trans (Function.update_self e₀ 0 _)
        · funext v; by_cases hv : v = Sum.inr l₀
          · subst hv
            rw [hSetBit_self]
            have h1 : (setBit o 0 (Sum.inr l₀)).1 = (o (Sum.inr l₀)).1 := by
              have h := congrArg (fun p : Dom l₀ × (E → Fin 3) => p.1) (hSetBit_self o 0)
              exact h
            have h2 : (setBit o 0 (Sum.inr l₀)).2 = Function.update (o (Sum.inr l₀)).2 e₀ 0 :=
              congrArg (fun p : Dom l₀ × (E → Fin 3) => p.2) (hSetBit_self o 0)
            change ((setBit o 0 (Sum.inr l₀)).1,
                Function.update (setBit o 0 (Sum.inr l₀)).2 e₀ ((o (Sum.inr l₀)).2 e₀)) =
              ((o (Sum.inr l₀)).1, (o (Sum.inr l₀)).2)
            exact congrArg₂ Prod.mk h1 (by rw [h2]; funext e'; by_cases he' : e' = e₀ <;> simp [he'])
          · rw [hSetBit_ne _ _ v hv, hSetBit_ne _ _ v hv]
      · rintro ⟨o₀, x, ⟨ho₀F, _⟩, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hCompl, AgreeOn] at ho₀F ⊢
        intro v hv
        have hne : v ≠ Sum.inr l₀ := fun h => (Finset.mem_sdiff.mp hv).2 (h.symm ▸ Finset.mem_image.mpr ⟨l₀, hl₀W, rfl⟩)
        rw [hSetBit_ne o₀ x v hne]
        exact ho₀F v hv
    have hInjSB : ∀ a ∈ F0 ×ˢ (Finset.univ : Finset (Fin 3)), ∀ b ∈ F0 ×ˢ (Finset.univ : Finset (Fin 3)),
        setBit a.1 a.2 = setBit b.1 b.2 → a = b := by
      rintro ⟨o₁, x₁⟩ ha ⟨o₂, x₂⟩ hb hEq
      have h10 : (o₁ (Sum.inr l₀)).2 e₀ = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
      have h20 : (o₂ (Sum.inr l₀)).2 e₀ = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
      have hx : x₁ = x₂ := by
        have h := congrFun hEq (Sum.inr l₀)
        rw [hSetBit_self, hSetBit_self] at h
        have h2 := congrFun (congrArg (fun p : Dom l₀ × (E → Fin 3) => p.2) h) e₀
        simpa [mkVal] using h2
      subst hx
      refine Prod.ext ?_ rfl
      funext v; by_cases hv : v = Sum.inr l₀
      · subst hv
        have h := congrFun hEq (Sum.inr l₀)
        rw [hSetBit_self, hSetBit_self] at h
        have hFstEq : (o₁ (Sum.inr l₀)).1 = (o₂ (Sum.inr l₀)).1 := by
          have h' := congrArg (fun p : Dom l₀ × (E → Fin 3) => p.1) h
          exact h'
        have hSndEq : Function.update (o₁ (Sum.inr l₀)).2 e₀ x₁ =
            Function.update (o₂ (Sum.inr l₀)).2 e₀ x₁ :=
          congrArg (fun p : Dom l₀ × (E → Fin 3) => p.2) h
        change ((o₁ (Sum.inr l₀)).1, (o₁ (Sum.inr l₀)).2) = ((o₂ (Sum.inr l₀)).1, (o₂ (Sum.inr l₀)).2)
        apply Prod.ext hFstEq
        funext e'; by_cases he' : e' = e₀
        · subst he'; rw [h10, h20]
        · have h2 := congrFun hSndEq e'
          simpa [Function.update_of_ne he'] using h2
      · have h := congrFun hEq v
        rw [hSetBit_ne _ _ v hv, hSetBit_ne _ _ v hv] at h
        exact h
    have hF_def : Finset.univ.filter (fun o : ObsAssign (ownedObsDom (E := E) Dom) =>
        AgreeOn (ownedJ owner A O ∪ (Finset.univ \ ownedP owner A)) o obs) = F := rfl
    rw [hF_def, hF_eq, Finset.sum_image hInjSB, Finset.sum_product]
    -- Show each inner sum over `x : Fin 3` vanishes by `phi3R_sum` or `base3R_mul_psi3R_sum`!
    refine Finset.sum_eq_zero fun o₀ _ => ?_
    let S_E : Finset E := Finset.univ.filter (fun e : E => Sum.inl e ∈ S)
    let S_L : Finset L := Finset.univ.filter (fun l : L => Sum.inr l ∈ S)
    have hBit : ∀ (v : OwnedV E L) (x : Fin 3), v ≠ Sum.inr l₀ → setBit o₀ x v = o₀ v := fun v x hne =>
      hSetBit_ne o₀ x v hne
    have hSnd0 : ∀ (x : Fin 3) (e : E), (setBit o₀ x (Sum.inr l₀)).2 e =
        Function.update (o₀ (Sum.inr l₀)).2 e₀ x e := fun x e =>
      congrFun (congrArg (fun p : Dom l₀ × (E → Fin 3) => p.2) (hSetBit_self o₀ x)) e
    have hFst : ∀ (l : L) (x : Fin 3), (setBit o₀ x (Sum.inr l)).1 = (o₀ (Sum.inr l)).1 := by
      intro l x; by_cases hl : l = l₀
      · subst hl
        have h' := congrArg (fun p : Dom l × (E → Fin 3) => p.1) (hSetBit_self o₀ x)
        exact h'
      · exact congrArg (fun p : Dom l × (E → Fin 3) => p.1) (hBit (Sum.inr l) x (fun h => hl (Sum.inr.inj h)))
    -- Isolate the SINGLE factor depending on `x` at `(l₀, e₀)`!
    have hFiber : ∀ x : Fin 3,
        (∏ v ∈ P \ S, ownedBaseR (K := K) v (setBit o₀ x)) *
        (∏ l ∈ S_L,
          (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            phi3R K ((setBit o₀ x (Sum.inr l)).2 e)) *
          (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            base3R K ((setBit o₀ x (Sum.inr l)).2 e))) *
        (∏ e ∈ S_E,
          phi3R K (setBit o₀ x (Sum.inl e)) *
          (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((setBit o₀ x (Sum.inr l)).2 e)) *
          embedK K (T e (fun l => (setBit o₀ x (Sum.inr l.1)).1))) =
        (if Sum.inr l₀ ∈ S then phi3R K x else base3R K x * psi3R K x) *
        ((∏ v ∈ (P \ S).erase (Sum.inr l₀), ownedBaseR (K := K) v o₀) *
         (if Sum.inr l₀ ∈ S then 1 else baseDomR K (o₀ (Sum.inr l₀)).1 *
           ∏ e ∈ Finset.univ.erase e₀, base3R K ((o₀ (Sum.inr l₀)).2 e)) *
         (∏ l ∈ S_L.erase l₀,
           (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
             phi3R K ((o₀ (Sum.inr l)).2 e)) *
           (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
             base3R K ((o₀ (Sum.inr l)).2 e))) *
         (if Sum.inr l₀ ∈ S then
           (∏ e ∈ (Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l₀) (Sum.inl e))).erase e₀,
             phi3R K ((o₀ (Sum.inr l₀)).2 e)) *
           (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l₀) (Sum.inl e)),
             base3R K ((o₀ (Sum.inr l₀)).2 e))
          else 1) *
         (∏ e ∈ S_E.erase e₀,
           phi3R K (o₀ (Sum.inl e)) *
           (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
             psi3R K ((o₀ (Sum.inr l)).2 e)) *
           embedK K (T e (fun l => (o₀ (Sum.inr l.1)).1))) *
         (if Sum.inl e₀ ∈ S then
           phi3R K (o₀ (Sum.inl e₀)) *
           (∏ l ∈ (Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e₀))).erase l₀,
             psi3R K ((o₀ (Sum.inr l)).2 e₀)) *
           embedK K (T e₀ (fun l => (o₀ (Sum.inr l.1)).1))
          else 1)) := by
      intro x
      have hBaseRest : ∀ v ∈ (P \ S).erase (Sum.inr l₀), ownedBaseR (K := K) v (setBit o₀ x) = ownedBaseR (K := K) v o₀ :=
        fun v hv => by
          have hne : v ≠ Sum.inr l₀ := (Finset.mem_erase.mp hv).1
          cases v with
          | inl e => exact congrArg (base3R K) (hBit _ x hne)
          | inr l =>
            exact congrArg (fun p : Dom l × (E → Fin 3) => baseDomR K p.1 * ∏ e : E, base3R K (p.2 e))
              (hBit _ x hne)
      have hSLRest : ∀ l ∈ S_L.erase l₀,
          (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            phi3R K ((setBit o₀ x (Sum.inr l)).2 e)) *
          (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            base3R K ((setBit o₀ x (Sum.inr l)).2 e)) =
          (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            phi3R K ((o₀ (Sum.inr l)).2 e)) *
          (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            base3R K ((o₀ (Sum.inr l)).2 e)) := fun l hl => by
        have hne : (Sum.inr l : OwnedV E L) ≠ Sum.inr l₀ := fun h => (Finset.mem_erase.mp hl).1 (Sum.inr.inj h)
        have hSnd : (setBit o₀ x (Sum.inr l)).2 = (o₀ (Sum.inr l)).2 :=
          congrArg (fun p : Dom l × (E → Fin 3) => p.2) (hBit _ x hne)
        rw [hSnd]
      have hSERest : ∀ e ∈ S_E.erase e₀,
          phi3R K (setBit o₀ x (Sum.inl e)) *
          (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((setBit o₀ x (Sum.inr l)).2 e)) *
          embedK K (T e (fun l => (setBit o₀ x (Sum.inr l.1)).1)) =
          phi3R K (o₀ (Sum.inl e)) *
          (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
            psi3R K ((o₀ (Sum.inr l)).2 e)) *
          embedK K (T e (fun l => (o₀ (Sum.inr l.1)).1)) := fun e he => by
        have hneE : e ≠ e₀ := (Finset.mem_erase.mp he).1
        have h1 : phi3R K (setBit o₀ x (Sum.inl e)) = phi3R K (o₀ (Sum.inl e)) :=
          congrArg (phi3R K) (hBit _ x (fun h => nomatch h))
        have h2 : ∀ l : L, (setBit o₀ x (Sum.inr l)).2 e = (o₀ (Sum.inr l)).2 e := fun l => by
          by_cases hl : l = l₀
          · subst hl; rw [hSnd0]; exact Function.update_of_ne hneE _ _
          · exact congrFun (congrArg (fun p : Dom l × (E → Fin 3) => p.2)
              (hBit (Sum.inr l) x (fun h => hl (Sum.inr.inj h)))) e
        have h3 : (fun l : inc e => (setBit o₀ x (Sum.inr l.1)).1) = (fun l : inc e => (o₀ (Sum.inr l.1)).1) :=
          funext fun l => hFst l.1 x
        rw [h1, h3, Finset.prod_congr rfl (fun l _ => congrArg (psi3R K) (h2 l))]
      by_cases hlS : Sum.inr l₀ ∈ S
      · have heNotS : Sum.inl e₀ ∉ S := fun h => hDiff0 ⟨fun _ => h, fun _ => hlS⟩
        have hPS_not : (Sum.inr l₀ : OwnedV E L) ∉ P \ S := fun h => (Finset.mem_sdiff.mp h).2 hlS
        have hSE_not : e₀ ∉ S_E := fun h => heNotS (Finset.mem_filter.mp h).2
        have hSL_mem : l₀ ∈ S_L := Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hlS⟩
        have hErasePS : (P \ S).erase (Sum.inr l₀) = P \ S := Finset.erase_eq_of_notMem hPS_not
        have hEraseSE : S_E.erase e₀ = S_E := Finset.erase_eq_of_notMem hSE_not
        have hBaseEq : (∏ v ∈ P \ S, ownedBaseR (K := K) v (setBit o₀ x)) =
            ∏ v ∈ (P \ S).erase (Sum.inr l₀), ownedBaseR (K := K) v o₀ :=
          (Finset.prod_congr hErasePS.symm (fun _ _ => rfl)).trans (Finset.prod_congr rfl hBaseRest)
        have hSEEq : (∏ e ∈ S_E,
              phi3R K (setBit o₀ x (Sum.inl e)) *
              (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                psi3R K ((setBit o₀ x (Sum.inr l)).2 e)) *
              embedK K (T e (fun l => (setBit o₀ x (Sum.inr l.1)).1))) =
            ∏ e ∈ S_E.erase e₀,
              phi3R K (o₀ (Sum.inl e)) *
              (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                psi3R K ((o₀ (Sum.inr l)).2 e)) *
              embedK K (T e (fun l => (o₀ (Sum.inr l.1)).1)) :=
          (Finset.prod_congr hEraseSE.symm (fun _ _ => rfl)).trans (Finset.prod_congr rfl hSERest)
        rw [ite_eq_left hlS, ite_eq_left hlS, ite_eq_left hlS, ite_eq_right heNotS]
        rw [hBaseEq, hSEEq]
        rw [← Finset.mul_prod_erase S_L _ hSL_mem, Finset.prod_congr rfl hSLRest]
        have he₀Mem : e₀ ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l₀) (Sum.inl e)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hDir0⟩
        rw [← Finset.mul_prod_erase _ _ he₀Mem]
        have hAt0 : (setBit o₀ x (Sum.inr l₀)).2 e₀ = x := by rw [hSnd0]; exact Function.update_self _ _ _
        have hProdAtNe : (∏ e ∈ (Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l₀) (Sum.inl e))).erase e₀,
              phi3R K ((setBit o₀ x (Sum.inr l₀)).2 e)) =
            ∏ e ∈ (Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l₀) (Sum.inl e))).erase e₀,
              phi3R K ((o₀ (Sum.inr l₀)).2 e) :=
          Finset.prod_congr rfl fun e he => congrArg (phi3R K) (by
            rw [hSnd0]; exact Function.update_of_ne (Finset.mem_erase.mp he).1 _ _)
        have hProdNotDirNe : (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l₀) (Sum.inl e)),
              base3R K ((setBit o₀ x (Sum.inr l₀)).2 e)) =
            ∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l₀) (Sum.inl e)),
              base3R K ((o₀ (Sum.inr l₀)).2 e) :=
          Finset.prod_congr rfl fun e he => congrArg (base3R K) (by
            have hne : e ≠ e₀ := fun h => (Finset.mem_filter.mp he).2 (h.symm ▸ hDir0)
            rw [hSnd0]; exact Function.update_of_ne hne _ _)
        rw [hAt0, hProdAtNe, hProdNotDirNe]
        ring
      · have heS : Sum.inl e₀ ∈ S := by
          by_contra hNot; exact hDiff0 ⟨fun h => absurd h hlS, fun h => absurd h hNot⟩
        have hPS_mem : (Sum.inr l₀ : OwnedV E L) ∈ P \ S :=
          Finset.mem_sdiff.mpr ⟨(mem_ownedP owner A _).mpr hl₀A, hlS⟩
        have hSL_not : l₀ ∉ S_L := fun h => hlS (Finset.mem_filter.mp h).2
        have hSE_mem : e₀ ∈ S_E := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, heS⟩
        have hEraseSL : S_L.erase l₀ = S_L := Finset.erase_eq_of_notMem hSL_not
        have hSLEq : (∏ l ∈ S_L,
              (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                phi3R K ((setBit o₀ x (Sum.inr l)).2 e)) *
              (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                base3R K ((setBit o₀ x (Sum.inr l)).2 e))) =
            ∏ l ∈ S_L.erase l₀,
              (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                phi3R K ((o₀ (Sum.inr l)).2 e)) *
              (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                base3R K ((o₀ (Sum.inr l)).2 e)) :=
          (Finset.prod_congr hEraseSL.symm (fun _ _ => rfl)).trans (Finset.prod_congr rfl hSLRest)
        rw [ite_eq_right hlS, ite_eq_right hlS, ite_eq_right hlS, ite_eq_left heS]
        rw [← Finset.mul_prod_erase (P \ S) _ hPS_mem, Finset.prod_congr rfl hBaseRest]
        rw [hSLEq]
        rw [← Finset.mul_prod_erase S_E _ hSE_mem, Finset.prod_congr rfl hSERest]
        -- Extract `base3R K x` from `ownedBaseR (Sum.inr l₀)` and `psi3R K x` from `e₀`'s psi-product!
        have hBase0 : ownedBaseR (K := K) (Sum.inr l₀) (setBit o₀ x) =
            base3R K x * (baseDomR K (o₀ (Sum.inr l₀)).1 * ∏ e ∈ Finset.univ.erase e₀, base3R K ((o₀ (Sum.inr l₀)).2 e)) := by
          dsimp only [ownedBaseR]
          rw [hFst l₀ x, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
          have hAt0 : (setBit o₀ x (Sum.inr l₀)).2 e₀ = x := by rw [hSnd0]; exact Function.update_self _ _ _
          have hAtNe : ∀ e ∈ Finset.univ.erase e₀, (setBit o₀ x (Sum.inr l₀)).2 e = (o₀ (Sum.inr l₀)).2 e := fun e he => by
            rw [hSnd0]; exact Function.update_of_ne (Finset.mem_erase.mp he).1 _ _
          rw [hAt0, Finset.prod_congr rfl (fun e he => by rw [hAtNe e he])]; ring
        have hPsi0 : phi3R K (setBit o₀ x (Sum.inl e₀)) *
            (∏ l ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e₀)),
              psi3R K ((setBit o₀ x (Sum.inr l)).2 e₀)) *
            embedK K (T e₀ (fun l => (setBit o₀ x (Sum.inr l.1)).1)) =
            psi3R K x * (phi3R K (o₀ (Sum.inl e₀)) *
              (∏ l ∈ (Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e₀))).erase l₀,
                psi3R K ((o₀ (Sum.inr l)).2 e₀)) *
              embedK K (T e₀ (fun l => (o₀ (Sum.inr l.1)).1))) := by
          have hl₀Mem : l₀ ∈ Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e₀)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hDir0⟩
          have hPhi0 : phi3R K (setBit o₀ x (Sum.inl e₀)) = phi3R K (o₀ (Sum.inl e₀)) :=
            congrArg (phi3R K) (hBit (Sum.inl e₀) x (fun h => nomatch h))
          have hTFst : (fun l : inc e₀ => (setBit o₀ x (Sum.inr l.1)).1) =
              (fun l : inc e₀ => (o₀ (Sum.inr l.1)).1) := funext fun l => hFst l.1 x
          rw [hPhi0, hTFst, ← Finset.mul_prod_erase _ _ hl₀Mem]
          have hAt0 : (setBit o₀ x (Sum.inr l₀)).2 e₀ = x := by rw [hSnd0]; exact Function.update_self _ _ _
          have hAtNe : ∀ l ∈ (Finset.univ.filter (fun l : L => ownedDir inc owner (Sum.inr l) (Sum.inl e₀))).erase l₀,
              (setBit o₀ x (Sum.inr l)).2 e₀ = (o₀ (Sum.inr l)).2 e₀ := fun l hl =>
            congrFun (congrArg (fun p : Dom l × (E → Fin 3) => p.2)
              (hBit (Sum.inr l) x (fun h => (Finset.mem_erase.mp hl).1 (Sum.inr.inj h)))) e₀
          rw [hAt0, Finset.prod_congr rfl (fun l hl => by rw [hAtNe l hl])]; ring
        rw [hBase0, hPsi0]; ring
    rw [Finset.sum_congr rfl (fun x _ => hFiber x), ← Finset.sum_mul]
    have hZero : (∑ x : Fin 3, if Sum.inr l₀ ∈ S then phi3R K x else base3R K x * psi3R K x) = 0 := by
      by_cases hlS : Sum.inr l₀ ∈ S
      · rw [Finset.sum_congr rfl (fun x _ => ite_eq_left hlS)]; exact phi3R_sum K
      · rw [Finset.sum_congr rfl (fun x _ => ite_eq_right hlS)]; exact base3R_mul_psi3R_sum K
    rw [hZero, zero_mul]
  · exact Finset.sum_eq_zero (fun obs' _ => ite_eq_right hOwnS)

/-- **Input-Premise Agreement (`ownedSubCoeff_input_eq`):**
For every well-formed internally-connected boundary-closed premise `(A, O)` where `T₁` and `T₂` agree
on `evalSubTNK inc _ A O`, `ownedSubCoeff` agrees for EVERY subset `S ⊆ ownedP owner A`! -/
private lemma ownedSubCoeff_input_eq {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {O : Finset L}
    (hBC : IsBoundaryClosedAny inc A O) (hIC : IsInternalConn inc A O)
    (hAgr : evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O)
    {S : Finset (OwnedV E L)} (hSP : S ⊆ ownedP owner A)
    (obs : ObsAssign (ownedObsDom (E := E) Dom)) :
    ownedSubCoeff inc owner T₁ (ownedP owner A) (ownedJ owner A O) S obs =
      ownedSubCoeff inc owner T₂ (ownedP owner A) (ownedJ owner A O) S obs := by
  by_cases hEmpty : S = ∅
  · subst hEmpty; unfold ownedSubCoeff; simp
  · by_cases hFull : S = ownedP owner A
    · subst hFull
      rw [ownedSubCoeff_full_eq inc owner hOwn T₁ hBC obs,
          ownedSubCoeff_full_eq inc owner hOwn T₂ hBC obs, hAgr]
    · rw [ownedSubCoeff_proper_zero inc owner hOwn T₁ hBC hIC hSP (Finset.nonempty_iff_ne_empty.mpr hEmpty) hFull obs,
          ownedSubCoeff_proper_zero inc owner hOwn T₂ hBC hIC hSP (Finset.nonempty_iff_ne_empty.mpr hEmpty) hFull obs]

/-- **HEADLINE THEOREM 3B (`owned_not_eqOnly_of_not_hyperTNEntailsK`, `15a-guard-realization.md`):**
For ANY field `K` (arbitrary characteristic `0` or prime `p`!) and ANY internally-connected
boundary-closed hypergraph `(E, L, inc, Prem)` (with every leg owned by an incident site),
if `¬ HyperTNEntailsK K inc Prem`, then the realized semi-Markovian ADMG query
`(ownedIncidenceADMG inc owner, Prem.image (ownedInput owner), ownedTarget E L, ∅)` is
**NOT** derivable in the pure `ofEq`-only graph calculus `EqGeneralTNGenInvIdentifies`! -/
theorem owned_not_eqOnly_of_not_hyperTNEntailsK
    {K E L : Type} [Field K] [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] [Nonempty E]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    (Prem : Finset (Finset E × Finset L)) (hWF : IsWellFormedInternalPrem inc Prem)
    (hNotK : ¬ HyperTNEntailsK K inc Prem) :
    ¬ EqGeneralTNGenInvIdentifies (ownedIncidenceADMG inc owner)
        (Prem.image (ownedInput owner)) (ownedTarget E L) ∅ := by
  unfold HyperTNEntailsK at hNotK
  push Not at hNotK
  rcases hNotK with ⟨Dom, hFin, hDec, T₁, T₂, hPremAgr, hFullNe⟩
  let : ∀ l, Fintype (Dom l) := hFin
  let : ∀ l, DecidableEq (Dom l) := hDec
  -- Every leg `l : L` MUST have `Nonempty (Dom l)`, since `l ∈ inc (owner l)` and `evalFullTNK T₁ ≠ evalFullTNK T₂`!
  have : ∀ l : L, Nonempty (Dom l) := by
    intro l; by_contra hEmp; rw [not_nonempty_iff] at hEmp
    have : IsEmpty (LegAssign Dom ((Finset.univ : Finset E).biUnion inc \ ∅)) := by
      refine ⟨fun w => hEmp.false (w ⟨l, Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨owner l, Finset.mem_univ _, hOwn l⟩, Finset.notMem_empty l⟩⟩)⟩
    apply hFullNe; funext x
    simp only [evalFullTNK, evalSubTNK]
    rw [Fintype.sum_empty, Fintype.sum_empty]
  let M₁ := ownedFieldModel (K := K) inc owner hOwn T₁
  let M₂ := ownedFieldModel (K := K) inc owner hOwn T₂
  have hReg₁ : AllMargNonzero (PertF K) M₁ := ownedFieldModel_allMargNonzero inc owner hOwn T₁
  have hReg₂ : AllMargNonzero (PertF K) M₂ := ownedFieldModel_allMargNonzero inc owner hOwn T₂
  -- 1. `M₁` and `M₂` agree on every causal input `p ∈ Prem.image (ownedInput owner)`!
  have hInputAgr : ∀ p ∈ Prem.image (ownedInput owner),
      ∀ obs : ObsAssign (ownedObsDom (E := E) Dom), fieldQXY M₁ p.1 p.2 obs = fieldQXY M₂ p.1 p.2 obs := by
    intro p hp obs
    rcases Finset.mem_image.mp hp with ⟨⟨A, O⟩, hAO, rfl⟩
    obtain ⟨_, _, hBC, hIC⟩ := hWF (A, O) hAO
    dsimp only [ownedInput]
    rw [ownedFieldModel_fieldQXY_eq, ownedFieldModel_fieldQXY_eq,
        ownedPolyQXY_expand, ownedPolyQXY_expand]
    apply congrArg (toPertF K)
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [ownedSubCoeff_input_eq inc owner hOwn T₁ T₂ hBC hIC (hPremAgr (A, O) hAO) (Finset.mem_powerset.mp hS) obs]
  -- 2. `M₁` and `M₂` separate on the observational target `(ownedTarget E L, ∅)` at `obs₀`!
  let obs₀ : ObsAssign (ownedObsDom (E := E) Dom) := fun v =>
    match v with
    | Sum.inl _ => (1 : Fin 3)
    | Sum.inr l => (Classical.arbitrary (Dom l), fun _ => 0)
  have hTargetSep : fieldQXY M₁ (ownedTarget E L) ∅ obs₀ ≠ fieldQXY M₂ (ownedTarget E L) ∅ obs₀ := by
    rw [ownedFieldModel_fieldQXY_eq, ownedFieldModel_fieldQXY_eq]
    intro hEq
    have hPolyEq : ownedPolyQXY inc owner T₁ (ownedTarget E L) ∅ obs₀ =
        ownedPolyQXY inc owner T₂ (ownedTarget E L) ∅ obs₀ := toPertF_injective K hEq
    have hEmptyCompl : (∅ : Finset (OwnedV E L)) = Finset.univ \ (Finset.univ : Finset (OwnedV E L)) := by simp
    have hPUniv : ownedP owner (Finset.univ : Finset E) = Finset.univ := by
      ext v; cases v <;> simp [mem_ownedP]
    have hJUniv : ownedJ owner (Finset.univ : Finset E) ∅ = ownedTarget E L := by
      ext v; cases v <;> simp [ownedJ, ownedTarget]
    have hBCUniv : IsBoundaryClosedAny inc (Finset.univ : Finset E) ∅ := fun _ _ _ _ => Finset.mem_univ _
    have hTopCoeff : ∀ (T : ∀ e : E, HNTensorK K Dom (inc e)),
        (ownedPolyQXY inc owner T (ownedTarget E L) ∅ obs₀).coeff (Fintype.card (OwnedV E L)) =
        embedK K (evalFullTNK inc T ∅ emptyLegAssign) := by
      intro T
      rw [hEmptyCompl, ownedPolyQXY_expand]
      have hCoeffSum : ∀ (s : Finset (Finset (OwnedV E L))) (f : Finset (OwnedV E L) → Polynomial (BaseF K)),
          (∑ S ∈ s, f S).coeff (Fintype.card (OwnedV E L)) = ∑ S ∈ s, (f S).coeff (Fintype.card (OwnedV E L)) := by
        intro s f; classical induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hCoeffSum, Finset.sum_eq_single (Finset.univ : Finset (OwnedV E L))]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Finset.card_univ, ite_eq_left rfl, mul_one]
        rw [← hPUniv, ← hJUniv, ownedSubCoeff_full_eq inc owner hOwn T hBCUniv obs₀]
        have hWUniv : (Finset.univ : Finset E).biUnion inc \ ∅ = Finset.univ := by
          ext l; simp only [Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          exact ⟨owner l, hOwn l⟩
        have hPref1 : (∏ l ∈ Finset.univ.filter (fun l : L => owner l ∈ (Finset.univ : Finset E) ∧ l ∉ (Finset.univ : Finset E).biUnion inc \ ∅),
              (∏ e ∈ Finset.univ.filter (fun e : E => ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                phi3R K ((obs₀ (Sum.inr l)).2 e)) *
              (∏ e ∈ Finset.univ.filter (fun e : E => ¬ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                base3R K ((obs₀ (Sum.inr l)).2 e))) = 1 := by
          rw [hWUniv]
          have hEmptyL : Finset.univ.filter (fun l : L => owner l ∈ (Finset.univ : Finset E) ∧ l ∉ (Finset.univ : Finset L)) = ∅ := by
            ext l; simp
          rw [hEmptyL, Finset.prod_empty]
        have hPref2 : (∏ e ∈ (Finset.univ : Finset E),
              phi3R K (obs₀ (Sum.inl e)) *
              ∏ l ∈ Finset.univ.filter (fun l : L => l ∉ (Finset.univ : Finset E).biUnion inc \ ∅ ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)),
                psi3R K ((obs₀ (Sum.inr l)).2 e)) = 1 := by
          rw [hWUniv]
          refine Finset.prod_eq_one fun e _ => ?_
          have hEmptyF : Finset.univ.filter (fun l : L => l ∉ (Finset.univ : Finset L) ∧ ownedDir inc owner (Sum.inr l) (Sum.inl e)) = ∅ := by
            ext l; simp
          rw [hEmptyF, Finset.prod_empty, mul_one]; rfl
        rw [hPref1, hPref2, one_mul, one_mul]
        apply congrArg (embedK K); unfold evalFullTNK; apply congrArg (evalSubTNK inc T Finset.univ ∅)
        funext l; exact False.elim (Finset.notMem_empty l.1 l.2)
      · intro S _ hSne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hCardNe : S.card ≠ Fintype.card (OwnedV E L) := fun hCard =>
          hSne (Finset.eq_univ_of_card S hCard)
        rw [ite_eq_right hCardNe.symm, mul_zero]
      · intro hNot; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) hNot
    have hEqVal : evalFullTNK inc T₁ ∅ emptyLegAssign = evalFullTNK inc T₂ ∅ emptyLegAssign := by
      have hc := congrArg (fun p => p.coeff (Fintype.card (OwnedV E L))) hPolyEq
      rw [hTopCoeff T₁, hTopCoeff T₂] at hc
      exact embedK_injective K hc
    apply hFullNe; funext x
    have hx : x = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
    rw [hx]; exact hEqVal
  -- 3. Rule out `EqGeneralTNGenInvIdentifies` via `#136`'s `sound_fieldSEM_allChar`!
  intro hDer
  have hSound := EqGeneralTNGenInvDerivable.sound_fieldSEM_allChar hDer M₁ M₂ hReg₁ hReg₂ hInputAgr obs₀
  unfold fieldQuery at hSound
  have hCompl0 : (Finset.univ : Finset (OwnedV E L)) \ (Finset.univ \ ∅) = ∅ := by simp
  rw [hCompl0] at hSound
  exact hTargetSep hSound

/-- **HEADLINE THEOREM 3C (`charP_separator_implies_eqOnly_incomplete`, `15a-guard-realization.md`):**
Universal reduction from characteristic-`p` (or arbitrary-field `K`) hypergraph separation to
causal-graph incompleteness of `EqGeneralTNGenInvIdentifies`:
ANY finite internally-connected boundary-closed hypergraph `(E, L, inc, Prem)` (with every leg
incident to `owner l`) that satisfies real entailment (`HyperTNEntails inc Prem`) yet fails over
some field `K` (`¬ HyperTNEntailsK K inc Prem`) IMMEDIATELY yields an explicit finite semi-Markovian
ADMG query with **`PGIdentifiable ∧ ¬ EqGeneralTNGenInvIdentifies`**! -/
theorem charP_separator_implies_eqOnly_incomplete
    {K E L : Type} [Field K] [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] [Nonempty E]
    (inc : E → Finset L) (owner : L → E) (hOwn : ∀ l, l ∈ inc (owner l))
    (Prem : Finset (Finset E × Finset L)) (hWF : IsWellFormedInternalPrem inc Prem)
    (hReal : HyperTNEntails inc Prem)
    (hNotK : ¬ HyperTNEntailsK K inc Prem) :
    PGIdentifiable (ownedIncidenceADMG inc owner) (Prem.image (ownedInput owner)) (ownedTarget E L) ∅ ∧
    ¬ EqGeneralTNGenInvIdentifies (ownedIncidenceADMG inc owner)
        (Prem.image (ownedInput owner)) (ownedTarget E L) ∅ :=
  ⟨(owned_PG_iff_hyperTNEntails inc owner hOwn Prem hWF).mpr hReal,
   owned_not_eqOnly_of_not_hyperTNEntailsK inc owner hOwn Prem hWF hNotK⟩

end FieldSEMLift

end UniversalGuardRealization

end Causality.TCAllCyclesPureSyntaxAndGuardRealization

