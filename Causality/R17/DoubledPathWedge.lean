import Causality.TCPureTheta222AndIntegralNoGo

/-!
# Round 17a, Subfile 1B (Module #145): Doubled-Path Anchored Wedge Pure `GenInvTNEq` Compiler (`Causality.R17.DoubledPathWedge`)

Formalizes `17a-pure-wedge.md` and `17a-pure-wedge.py` on arbitrary figure-eight graphs
`figure8Inc m n` (`m, n ≥ 3`, exterior path lengths `m - 1, n - 1 ≥ 2`) with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis` imports:

1. **Doubled-Path Anchored Wedge Framework (`HubHole`, `DoubledWedgeState`, `DoubledWedgeStep`):**
   - Each exterior path `P_i` (`i ∈ {1, 2}`) is doubled via one fixed world-0 inner inverse `J_i`
     (`P_i J_i P_i = P_i`) into a prefix copy and a suffix copy, keeping `body = P_{i,0}` fixed.
   - `doubledMonoClose`: both monochromatic endpoints compile to `fullExpr (figure8Inc m n) b`.
   - `doubled_anchorStep_genInvTNEq` & `doubled_jointHoleStep_genInvTNEq`: every valid full-copy
     anchor flip and every valid joint-hole flip compiles into pure fixed-leg `GenInvTNEq`.
   - `doubledPath_replay_to_genInvTNEq`: any valid trace from all-`false` to all-`true` compiles
     to a pure fixed-leg `GenInvTNEq` proof between world-0 and world-1 full contractions.
2. **Explicit Interleaved `C₄ ∨ C₄` Witness & Single-Copy Physical-Flip Disconnection:**
   - The 5-premise interleaved `C₄ ∨ C₄` instance (both exterior paths plus joint holes
     `D = ([1,2), [2,3))`, `E = ([1,3), [0,3))`, `F = ([0,2), [2,3))`).
   - `interleavedC4C4_genInvTNEq`: compiles `[L_p, R_s, F, D, L_s, R_p, E]` into `GenInvTNEq`.
   - `interleavedC4C4_not_singleCopy_reachable`: kernel-verified (`by decide`) proof that ordinary
     single-copy monochrome switches (`MonoSwitchReach`) trap all-`false` in an 11-state orbit.
3. **Arbitrary-Subdivision Lifting:**
   - `interleavedC4C4_subdiv_genInvTNEq`: lifts the 7-step trace to `C_{l₀+l₁+l₂+1} ∨ C_{r₀+r₁+r₂+1}`
     for arbitrary positive block lengths `l₀, l₁, l₂, r₀, r₁, r₂ ≥ 1`.
-/

set_option autoImplicit false

namespace Causality.R17.DoubledPathWedge

open Causality.TCGeneralTNGenInv
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCPureSyntaxAndCharPCycles
open Causality.TCAllCyclesPureSyntaxAndGuardRealization
open Causality.TCPureTheta222AndIntegralNoGo

/-! ==========================================================================
## Section 1 — Cast-Free 2-Leg & Contraction Combinators for `GenInvTNEq`
========================================================================== -/

section Combinators

variable {E L : Type} [DecidableEq E] [DecidableEq L]
variable {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}

private lemma pair_union_sdiff {a b c : L} (hab : a ≠ b) (hcb : c ≠ b) :
    (({a, b} : Finset L) ∪ {b, c}) \ {b} = {a, c} := by
  ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inl rfl), hab⟩
    · exact ⟨Or.inr (Or.inr rfl), hcb⟩

private lemma pair_eq_union (a b : L) : ({a, b} : Finset L) = ({a} : Finset L) ∪ {b} := by
  ext l; simp

private lemma sdiff_union_eq {A B W : Finset L} (hBW : Disjoint B W) :
    (A \ W) ∪ B = (A ∪ B) \ W := by
  ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨by rintro (⟨h1, hW⟩ | h2); exact ⟨Or.inl h1, hW⟩; exact ⟨Or.inr h2, Finset.disjoint_left.mp hBW h2⟩,
         by rintro ⟨h1 | h2, hW⟩; exact Or.inl ⟨h1, hW⟩; exact Or.inr h2⟩

private lemma union_sdiff_eq {A B W : Finset L} (hAW : Disjoint A W) :
    A ∪ (B \ W) = (A ∪ B) \ W := by
  ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨by rintro (h1 | ⟨h2, hW⟩); exact ⟨Or.inl h1, Finset.disjoint_left.mp hAW h1⟩; exact ⟨Or.inr h2, hW⟩,
         by rintro ⟨h1 | h2, hW⟩; exact Or.inl h1; exact Or.inr ⟨h2, hW⟩⟩

private lemma mul_cast_both {S₁ S₁' S₂ S₂' : Finset L} (h₁ : S₁ = S₁') (h₂ : S₂ = S₂')
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.mul (.cast h₁ a) (.cast h₂ b))
      (.cast (by rw [h₁, h₂]) (.mul a b)) :=
  ((GenInvTNEq.mul_cast_left h₁ a (.cast h₂ b)).trans
    (.cast_congr _ (.mul_cast_right h₂ a b))).trans (.cast_cast _ _ _)

private lemma sumOut_cast_congr {S S' W T : Finset L} (hS : S = S') (hT : S' \ W = T)
    {a : TNExpr inc S'} {b : TNExpr inc S} (heq : GenInvTNEq inc Prem a (.cast hS b)) :
    GenInvTNEq inc Prem (.cast hT (.sumOut W a)) (.cast (by rw [hS, hT]) (.sumOut W b)) :=
  ((GenInvTNEq.cast_congr hT (.sumOut_congr W heq)).trans
    (.cast_congr hT (.sumOut_cast hS W b))).trans (.cast_cast _ _ _)

private lemma mul_sumOut_left {S₁ S₂ : Finset L} (W : Finset L) (hdisj : Disjoint S₁ W)
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.mul a (.sumOut W b))
      (.cast (union_sdiff_eq hdisj).symm (.sumOut W (.mul a b))) :=
  GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_mul_pull_left W hdisj a b).symm

private lemma mul_sumOut_right {S₁ S₂ : Finset L} (W : Finset L) (hdisj : Disjoint S₂ W)
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.mul (.sumOut W a) b)
      (.cast (sdiff_union_eq hdisj).symm (.sumOut W (.mul a b))) :=
  GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_mul_pull_right W hdisj a b).symm

private lemma sumOut_mul_sumOut {S₁ S₂ W₁ W₂ T : Finset L}
    (h12 : Disjoint (S₁ \ W₁) W₂) (h21 : Disjoint S₂ W₁)
    (hT : (S₁ \ W₁) ∪ (S₂ \ W₂) = T) (hEq : (S₁ ∪ S₂) \ (W₁ ∪ W₂) = T)
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.cast hT (.mul (.sumOut W₁ a) (.sumOut W₂ b)))
      (.cast hEq (.sumOut (W₁ ∪ W₂) (.mul a b))) :=
  ((GenInvTNEq.cast_congr hT (mul_sumOut_left W₂ h12 (.sumOut W₁ a) b)).trans (.cast_cast _ _ _)).trans
    ((sumOut_cast_congr _ _ (mul_sumOut_right W₁ h21 a b)).trans
      ((GenInvTNEq.cast_congr _ (.sumOut_sumOut W₁ W₂ (.mul a b))).trans (.cast_cast _ _ _)))

private lemma mul_one_left {S : Finset L} (a : TNExpr inc S) :
    GenInvTNEq inc Prem (.mul .one a) (.cast (Finset.empty_union S).symm a) :=
  ((GenInvTNEq.mul_comm .one a).trans (.cast_congr _ (.mul_one a))).trans (.cast_cast _ _ _)

private lemma mul_interleave {A B C D E' : Finset L}
    (a : TNExpr inc A) (b : TNExpr inc B) (c : TNExpr inc C) (d : TNExpr inc D) (e : TNExpr inc E') :
    GenInvTNEq inc Prem (.mul a (.mul (.mul b c) (.mul d e)))
      (.cast (by ext v; simp only [Finset.mem_union]; tauto)
        (.mul (.mul a (.mul b d)) (.mul c e))) := by
  have h1 : GenInvTNEq inc Prem (.mul (.mul b c) (.mul d e))
      (.cast (by ext v; simp only [Finset.mem_union]; tauto) (.mul (.mul b d) (.mul c e))) :=
    (GenInvTNEq.mul_assoc b c (.mul d e)).trans
      ((GenInvTNEq.cast_congr _ (((GenInvTNEq.mul_congr (.refl b) (.mul_swap_left c d e)).trans
        (.mul_cast_right _ b _)).trans ((GenInvTNEq.cast_congr _ (.mul_assoc_symm b d (.mul c e))).trans
          (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
  exact ((GenInvTNEq.mul_congr (.refl a) h1).trans (.mul_cast_right _ a _)).trans
    ((GenInvTNEq.cast_congr _ (.mul_assoc_symm a (.mul b d) (.mul c e))).trans (.cast_cast _ _ _))

private lemma listProdExpr_append (b : Bool) (l₁ l₂ : List E) :
    GenInvTNEq inc Prem (listProdExpr inc b (l₁ ++ l₂))
      (.cast (by rw [List.toFinset_append, Finset.union_biUnion])
        (.mul (listProdExpr inc b l₁) (listProdExpr inc b l₂))) :=
  (listProdExprMixed_const b (l₁ ++ l₂)).symm.trans
    ((listProdExprMixed_append (fun _ => b) l₁ l₂).trans
      (.cast_congr _ (.mul_congr (listProdExprMixed_const b l₁) (listProdExprMixed_const b l₂))))

private lemma eq_sumOut_empty {S : Finset L} (e : TNExpr inc S) :
    GenInvTNEq inc Prem e (.cast (Finset.sdiff_empty (s := S)) (.sumOut ∅ e)) :=
  GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_empty e).symm

private lemma listProdExpr_eq_cast (b : Bool) {l₁ l₂ : List E} (h : l₁ = l₂) :
    GenInvTNEq inc Prem (.cast (by rw [h]) (listProdExpr inc b l₁)) (listProdExpr inc b l₂) := by
  subst h; exact .cast_rfl _

private lemma listProdExpr_singleton (b : Bool) (e : E) :
    GenInvTNEq inc Prem (listProdExpr inc b [e]) (.cast (by simp) (.factor e b)) := by
  dsimp only [listProdExpr]
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right
    (by simp : (∅ : Finset L) = ([] : List E).toFinset.biUnion inc) (.factor e b) .one).trans
    ((GenInvTNEq.cast_congr _ (.mul_one (.factor e b))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)

private lemma factor_eq_listProd_singleton (b : Bool) (e : E) :
    GenInvTNEq inc Prem (.factor e b) (.cast (by simp) (listProdExpr inc b [e])) :=
  GenInvTNEq.cast_move_right _ (listProdExpr_singleton b e).symm

private lemma pathJoin_congr {a b c : L} (hab : a ≠ b) (hbc : b ≠ c)
    {e₁ e₁' : TNExpr inc {a, b}} {e₂ e₂' : TNExpr inc {b, c}}
    (h₁ : GenInvTNEq inc Prem e₁ e₁') (h₂ : GenInvTNEq inc Prem e₂ e₂') :
    GenInvTNEq inc Prem (pathJoin hab hbc e₁ e₂) (pathJoin hab hbc e₁' e₂') :=
  .cast_congr _ (.sumOut_congr _ (.mul_congr h₁ h₂))

private lemma pathJoin_assoc {a b c d : L}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e₁ : TNExpr inc {a, b}) (e₂ : TNExpr inc {b, c}) (e₃ : TNExpr inc {c, d}) :
    GenInvTNEq inc Prem
      (pathJoin hab hbd e₁ (pathJoin hbc hcd e₂ e₃))
      (pathJoin hac hcd (pathJoin hab hbc e₁ e₂) e₃) := by
  unfold pathJoin
  have hDisjC : Disjoint ({a, b} : Finset L) {c} :=
    Finset.disjoint_singleton_right.mpr (by simp [hac.symm, hbc.symm])
  have hDisjB : Disjoint ({c, d} : Finset L) {b} :=
    Finset.disjoint_singleton_right.mpr (by simp [hbc, hbd])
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
      · exact ⟨Or.inl (Or.inl rfl), by rintro (h | h); exact hac h; exact hab h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rintro (h | h); exact hcd h.symm; exact hbd h.symm⟩
  have hSetM : (({a, b} : Finset L) ∪ ({b, c} ∪ {c, d})) \ ({b} ∪ {c}) = {a, d} := by
    rw [Finset.union_comm ({b} : Finset L) {c}]; exact hSetL
  have hSetR : ((({a, b} : Finset L) ∪ {b, c}) ∪ {c, d}) \ ({b} ∪ {c}) = {a, d} := by
    rw [Finset.union_assoc]; exact hSetM
  have sL : GenInvTNEq inc Prem
      (.cast (pair_union_sdiff hab hbd.symm)
        (.sumOut {b} (.mul e₁ (.cast (pair_union_sdiff hbc hcd.symm) (.sumOut {c} (.mul e₂ e₃))))))
      (.cast hSetL (.sumOut ({c} ∪ {b}) (.mul e₁ (.mul e₂ e₃)))) :=
    (sumOut_cast_congr _ _ (.mul_cast_right _ e₁ _)).trans
      ((sumOut_cast_congr _ _ (mul_sumOut_left {c} hDisjC e₁ (.mul e₂ e₃))).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_sumOut {c} {b} _)).trans (.cast_cast _ _ _)))
  have sR : GenInvTNEq inc Prem
      (.cast (pair_union_sdiff hac hcd.symm)
        (.sumOut {c} (.mul (.cast (pair_union_sdiff hab hbc.symm) (.sumOut {b} (.mul e₁ e₂))) e₃)))
      (.cast hSetR (.sumOut ({b} ∪ {c}) (.mul (.mul e₁ e₂) e₃))) :=
    (sumOut_cast_congr _ _ (.mul_cast_left _ _ e₃)).trans
      ((sumOut_cast_congr _ _ (mul_sumOut_right {b} hDisjB (.mul e₁ e₂) e₃)).trans
        ((GenInvTNEq.cast_congr _ (.sumOut_sumOut {b} {c} _)).trans (.cast_cast _ _ _)))
  have sMid := (sumOut_cast_congr (Prem := Prem) _ hSetR (.mul_assoc e₁ e₂ e₃)).trans
    (sumOut_cast_set (Prem := Prem) (Finset.union_comm ({b} : Finset L) {c}) hSetM hSetL _)
  exact sL.trans (sMid.symm.trans sR.symm)

private lemma genInvPair_congr {r c s₁ s₂ : L}
    (hrc : r ≠ c) (hs₁c : s₁ ≠ c) (hrs₂ : r ≠ s₂) (hs₁s₂ : s₁ ≠ s₂)
    {e₁ e₁' : TNExpr inc {s₁, c}} {b b' : TNExpr inc {r, c}} {e₂ e₂' : TNExpr inc {r, s₂}}
    (h₁ : GenInvTNEq inc Prem e₁ e₁') (hb : GenInvTNEq inc Prem b b') (h₂ : GenInvTNEq inc Prem e₂ e₂') :
    GenInvTNEq inc Prem
      (genInvPair hrc hs₁c hrs₂ hs₁s₂ e₁ b e₂) (genInvPair hrc hs₁c hrs₂ hs₁s₂ e₁' b' e₂') :=
  .cast_congr _ (.genInv_congr _ _ _ _ (.cast_congr _ h₁) (.cast_congr _ hb) (.cast_congr _ h₂))

private lemma genInvPair_self {r c : L} (hrc : r ≠ c) (body : TNExpr inc {r, c}) :
    GenInvTNEq inc Prem (genInvPair hrc hrc hrc hrc body body body) body := by
  unfold genInvPair
  exact ((GenInvTNEq.cast_congr _ (.genInv_self _ (.cast (pair_eq_union r c) body))).trans
    (.cast_cast _ _ _)).trans (.cast_rfl _)

private lemma genInvPair_pull_right {r c s₁ s₂ t : L}
    (hrc : r ≠ c) (hs₁c : s₁ ≠ c) (hrs₂ : r ≠ s₂) (hs₁s₂ : s₁ ≠ s₂)
    (hrt : r ≠ t) (hs₁t : s₁ ≠ t) (hs₂t : s₂ ≠ t)
    (e₁ : TNExpr inc {s₁, c}) (body : TNExpr inc {r, c})
    (e₂ : TNExpr inc {r, s₂}) (blk : TNExpr inc {s₂, t}) :
    GenInvTNEq inc Prem
      (genInvPair hrc hs₁c hrt hs₁t e₁ body (pathJoin hrs₂ hs₂t e₂ blk))
      (pathJoin hs₁s₂ hs₂t (genInvPair hrc hs₁c hrs₂ hs₁s₂ e₁ body e₂) blk) := by
  unfold genInvPair pathJoin
  have hRV : Disjoint ({r} : Finset L) {s₂, t} :=
    Finset.disjoint_singleton_left.mpr (by simp [hrs₂, hrt])
  have hS₁V : Disjoint ({s₁} : Finset L) {s₂, t} :=
    Finset.disjoint_singleton_left.mpr (by simp [hs₁s₂, hs₁t])
  have hS2Eq : (({s₂} : Finset L) ∪ {s₂, t}) \ {s₂} = {t} := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hne⟩; exact absurd rfl hne; exact absurd rfl hne; rfl,
           by rintro rfl; exact ⟨Or.inr (Or.inr rfl), hs₂t.symm⟩⟩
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
  set flankExpr := TNExpr.cast (union_sdiff_eq (Finset.disjoint_singleton.mpr hrs₂)).symm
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
          e1' b' flankExpr)) :=
    ((sumOut_cast_congr _ _ (.mul_cast_left (pair_eq_union s₁ s₂).symm _ blk)).trans
      (sumOut_cast_congr _ _ hMul)).trans ((GenInvTNEq.cast_congr _ hSum).trans (.cast_cast _ _ _))
  have hR2 := genInvContr_cast_S2 (Prem := Prem) hS2Eq
    (Finset.disjoint_singleton.mpr hrc) (Finset.disjoint_singleton.mpr hs₁c)
    (Finset.disjoint_of_subset_right Finset.sdiff_subset
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hrs₂, hRV⟩))
    (Finset.disjoint_of_subset_right Finset.sdiff_subset
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hs₁s₂, hS₁V⟩))
    (Finset.disjoint_singleton.mpr hrt) (Finset.disjoint_singleton.mpr hs₁t)
    (by rw [hS2Eq]; exact (pair_eq_union s₁ t).symm) (pair_eq_union s₁ t).symm e1' b' flankExpr
  have hFlank : GenInvTNEq inc Prem
      (.cast (by rw [hS2Eq]) flankExpr)
      (.cast (pair_eq_union r t) (.cast (pair_union_sdiff hrs₂ hs₂t.symm) (.sumOut {s₂} (.mul e₂ blk)))) :=
    (((GenInvTNEq.cast_cast _ _ _).trans (sumOut_cast_congr _ _ (.refl _))).trans
      (sumOut_cast_congr _ _ (.mul_cast_left (pair_eq_union r s₂) e₂ blk))).trans
      (GenInvTNEq.cast_cast _ _ _).symm
  exact (hR1.trans (hR2.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) hFlank)))).symm

private lemma genInvPair_pull_left {r c s₁ s₂ t : L}
    (hrc : r ≠ c) (hs₁c : s₁ ≠ c) (hrs₂ : r ≠ s₂) (hs₁s₂ : s₁ ≠ s₂)
    (htc : t ≠ c) (hts₂ : t ≠ s₂) (hts₁ : t ≠ s₁)
    (blk : TNExpr inc {t, s₁})
    (e₁ : TNExpr inc {s₁, c}) (body : TNExpr inc {r, c}) (e₂ : TNExpr inc {r, s₂}) :
    GenInvTNEq inc Prem
      (genInvPair hrc htc hrs₂ hts₂ (pathJoin hts₁ hs₁c blk e₁) body e₂)
      (pathJoin hts₁ hs₁s₂ blk (genInvPair hrc hs₁c hrs₂ hs₁s₂ e₁ body e₂)) := by
  unfold genInvPair pathJoin
  have hUC : Disjoint ({t, s₁} : Finset L) {c} :=
    Finset.disjoint_singleton_right.mpr (by simp [htc.symm, hs₁c.symm])
  have hUS₂ : Disjoint ({t, s₁} : Finset L) {s₂} :=
    Finset.disjoint_singleton_right.mpr (by simp [hts₂.symm, hs₁s₂.symm])
  have hS1Eq : (({t, s₁} : Finset L) ∪ {s₁}) \ {s₁} = {t} := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨(rfl | rfl) | rfl, hne⟩; rfl; exact absurd rfl hne; exact absurd rfl hne,
           by rintro rfl; exact ⟨Or.inl (Or.inl rfl), hts₁⟩⟩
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
  set flankExpr := TNExpr.cast (sdiff_union_eq (Finset.disjoint_singleton.mpr hs₁c.symm)).symm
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
          flankExpr b' e2')) :=
    ((sumOut_cast_congr _ _ (.mul_cast_right (pair_eq_union s₁ s₂).symm blk _)).trans
      (sumOut_cast_congr _ _ hMul)).trans ((GenInvTNEq.cast_congr _ hSum).trans (.cast_cast _ _ _))
  have hR2 := genInvContr_cast_S1 (Prem := Prem) hS1Eq
    (Finset.disjoint_singleton.mpr hrc)
    (Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_union_left.mpr ⟨hUC, Finset.disjoint_singleton.mpr hs₁c⟩))
    (Finset.disjoint_singleton.mpr hrs₂)
    (Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_union_left.mpr ⟨hUS₂, Finset.disjoint_singleton.mpr hs₁s₂⟩))
    (Finset.disjoint_singleton.mpr htc) (Finset.disjoint_singleton.mpr hts₂)
    (by rw [hS1Eq]; exact (pair_eq_union t s₂).symm) (pair_eq_union t s₂).symm flankExpr b' e2'
  have hFlank : GenInvTNEq inc Prem
      (.cast (by rw [hS1Eq]) flankExpr)
      (.cast (pair_eq_union t c) (.cast (pair_union_sdiff hts₁ hs₁c.symm) (.sumOut {s₁} (.mul blk e₁)))) :=
    (((GenInvTNEq.cast_cast _ _ _).trans (sumOut_cast_congr _ _ (.refl _))).trans
      (sumOut_cast_congr _ _ (.mul_cast_right (pair_eq_union s₁ c) blk e₁))).trans
      (GenInvTNEq.cast_cast _ _ _).symm
  exact (hR1.trans (hR2.trans (.cast_congr _ (.genInv_congr _ _ _ _ hFlank (.refl _) (.refl _))))).symm

end Combinators

/-! ==========================================================================
## Section 2 — Generic Single-Lobe Path & Doubled-Lobe Engine (`LobePath`)
========================================================================== -/

/-- Abstract exterior path of length `N ≥ 2` embedded in a hypergraph `inc : E → Finset L`
with distinct boundary legs `leg 0, …, leg N` and sites `site 0, …, site (N - 1)`. -/
structure LobePath {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (N : ℕ) where
  hN : 2 ≤ N
  leg : ℕ → L
  site : ℕ → E
  leg_inj : ∀ {i j}, i ≤ N → j ≤ N → leg i = leg j → i = j
  site_inj : ∀ {i j}, i < N → j < N → site i = site j → i = j
  site_inc : ∀ {j}, j < N → inc (site j) = {leg j, leg (j + 1)}

namespace LobePath

variable {E L : Type} [DecidableEq E] [DecidableEq L]
variable {inc : E → Finset L} {N : ℕ} (P : LobePath inc N)

private lemma leg_ne {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hne : i ≠ j) : P.leg i ≠ P.leg j :=
  fun h => hne (P.leg_inj hi hj h)

/-- Ordered list of sites `i, i + 1, …, i + len - 1` along `P`. -/
def siteList (i len : ℕ) : List E := (List.range len).map (fun t => P.site (i + t))

/-- Sites outside hole `[a, b)` on `P`: prefix `[0, a)` followed by suffix `[b, N)`. -/
def holeSites (a b : ℕ) : List E := P.siteList 0 a ++ P.siteList b (N - b)

/-- Optional monochrome segment legs (`{P.leg i, P.leg j}` if `i < j`, `∅` if `i = j`). -/
def optSegLegs (i j : ℕ) : Finset L := if i < j then {P.leg i, P.leg j} else ∅

/-- Internal legs wrapped around `holeCtx` when factoring `P.doubled` at hole `[a, b)`. -/
def holeWrapW (a b : ℕ) : Finset L :=
  (if 0 < a then {P.leg a} else ∅) ∪ (if b < N then {P.leg b} else ∅)

private lemma mem_siteList_iff {i len : ℕ} (e : E) :
    e ∈ P.siteList i len ↔ ∃ t < len, P.site (i + t) = e := by
  simp only [siteList, List.mem_map, List.mem_range]

private lemma siteList_nodup {i len : ℕ} (hlen : i + len ≤ N) : (P.siteList i len).Nodup := by
  refine (List.nodup_range (n := len)).map_on fun x hx y hy hEq => ?_
  rw [List.mem_range] at hx hy; have := P.site_inj (by omega) (by omega) hEq; omega

private lemma holeSites_nodup {a b : ℕ} (hab : a < b) (hb : b ≤ N) : (P.holeSites a b).Nodup := by
  rw [holeSites, List.nodup_append]
  refine ⟨P.siteList_nodup (by omega), P.siteList_nodup (by omega), fun e₁ h₁ e₂ h₂ hEq => ?_⟩
  rcases (P.mem_siteList_iff _).mp h₁ with ⟨t₁, ht₁, rfl⟩
  rcases (P.mem_siteList_iff _).mp h₂ with ⟨t₂, ht₂, rfl⟩
  have := P.site_inj (by omega) (by omega) hEq; omega

private lemma siteList_legs {i len : ℕ} (hpos : 0 < len) (hlen : i + len ≤ N) :
    (P.siteList i len).toFinset.biUnion inc = (Finset.range (len + 1)).image (fun t => P.leg (i + t)) := by
  ext l
  simp only [Finset.mem_biUnion, List.mem_toFinset, mem_siteList_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hl⟩
    rw [P.site_inc (by omega), Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact ⟨t, by omega, rfl⟩
    · exact ⟨t + 1, by omega, by rw [Nat.add_assoc]⟩
  · rintro ⟨t, ht, rfl⟩
    by_cases hlast : t < len
    · refine ⟨P.site (i + t), ⟨t, hlast, rfl⟩, ?_⟩
      rw [P.site_inc (by omega)]; exact Finset.mem_insert_self _ _
    · have htEq : t = len := by omega
      subst t
      refine ⟨P.site (i + (len - 1)), ⟨len - 1, by omega, rfl⟩, ?_⟩
      rw [P.site_inc (by omega), Finset.mem_insert, Finset.mem_singleton]
      right; congr 1; omega

private lemma optSegLegs_sub {i j : ℕ} (_hij : i ≤ j) (hj : j ≤ N) :
    P.optSegLegs i j ⊆ (P.siteList i (j - i)).toFinset.biUnion inc := by
  unfold optSegLegs; by_cases h : i < j
  · simp only [h, ↓reduceIte]; rw [P.siteList_legs (by omega) (by omega)]
    intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [Finset.mem_image, Finset.mem_range]
    rcases hl with rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨j - i, by omega, by congr 1; omega⟩
  · simp only [h, ↓reduceIte]; exact Finset.empty_subset _

private lemma holeWrap_disj_endpoints {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    Disjoint ({P.leg 0, P.leg N} : Finset L) (P.holeWrapW a b) := by
  rw [Finset.disjoint_left]; intro l hl hW
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  simp only [holeWrapW, Finset.mem_union] at hW
  rcases hl with rfl | rfl <;> rcases hW with h1 | h2
  · by_cases ha : 0 < a <;> simp only [ha, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty] at h1
    exact P.leg_ne (Nat.zero_le N) (by omega) (by omega) h1
  · by_cases hbn : b < N <;> simp only [hbn, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty] at h2
    exact P.leg_ne (Nat.zero_le N) hb (by omega) h2
  · by_cases ha : 0 < a <;> simp only [ha, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty] at h1
    exact P.leg_ne le_rfl (by omega) (by omega) h1
  · by_cases hbn : b < N <;> simp only [hbn, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty] at h2
    exact P.leg_ne le_rfl hb (by omega) h2

private lemma holeInt_disj_endpoints {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    Disjoint ({P.leg 0, P.leg N} : Finset L)
      ((P.holeSites a b).toFinset.biUnion inc \ (P.optSegLegs 0 a ∪ P.optSegLegs b N)) := by
  rw [Finset.disjoint_left]; intro l hl hI
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rw [Finset.mem_sdiff, holeSites, List.toFinset_append, Finset.union_biUnion, Finset.mem_union] at hI
  rcases hI with ⟨hp | hs, hno⟩
  · by_cases ha : 0 < a
    · rw [P.siteList_legs ha (by omega), Finset.mem_image] at hp
      rcases hp with ⟨t, ht, rfl⟩; rw [Finset.mem_range] at ht
      rcases hl with h0 | hN
      · exact hno (Finset.mem_union_left _ (by rw [h0]; simp [optSegLegs, ha]))
      · have := P.leg_inj (by omega) le_rfl hN; omega
    · have : a = 0 := by omega
      simp [this, siteList] at hp
  · by_cases hbn : b < N
    · rw [P.siteList_legs (by omega) (by omega), Finset.mem_image] at hs
      rcases hs with ⟨t, ht, rfl⟩; rw [Finset.mem_range] at ht
      rcases hl with h0 | hN
      · have := P.leg_inj (by omega) (Nat.zero_le N) h0; omega
      · exact hno (Finset.mem_union_right _ (by rw [hN]; simp [optSegLegs, hbn]))
    · have : N - b = 0 := by omega
      simp [this, siteList] at hs

private lemma endpoints_union_optSegLegs {a b : ℕ} (_hab : a < b) (_hb : b ≤ N) :
    ({P.leg 0, P.leg N} : Finset L) ∪ (P.optSegLegs 0 a ∪ P.optSegLegs b N) =
      P.holeWrapW a b ∪ {P.leg 0, P.leg N} := by
  ext l; simp only [optSegLegs, holeWrapW, Finset.mem_union]
  by_cases ha : 0 < a <;> by_cases hbn : b < N <;>
    simp only [ha, hbn, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] <;> tauto

/-- Right-recursive path segment expression on `[i, i + k + 1)` with coloring `w`. -/
def segAux (w : Fin N → Bool) (i : ℕ) :
    (k : ℕ) → (hik : i + k + 1 ≤ N) → TNExpr inc {P.leg i, P.leg (i + k + 1)}
  | 0, hik => .cast (P.site_inc (by omega)) (.factor (P.site i) (w ⟨i, by omega⟩))
  | k + 1, hik =>
      pathJoin (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) (by omega) (by omega))
        (segAux w i k (by omega))
        (.cast (P.site_inc (by omega)) (.factor (P.site (i + k + 1)) (w ⟨i + k + 1, by omega⟩)))

/-- Path segment expression on `[i, j)` (`0 ≤ i < j ≤ N`) with coloring `w`. -/
def seg (w : Fin N → Bool) (i j : ℕ) (hij : i < j) (hj : j ≤ N) : TNExpr inc {P.leg i, P.leg j} :=
  .cast (by rw [show i + (j - i - 1) + 1 = j by omega]) (P.segAux w i (j - i - 1) (by omega))

/-- Whole exterior path expression on `[0, N)` with coloring `w`. -/
def full (w : Fin N → Bool) : TNExpr inc {P.leg 0, P.leg N} :=
  P.seg w 0 N (by have := P.hN; omega) le_rfl

/-- Doubled-lobe expression `P_pref * J(P_0) * P_suff` with one fixed world-0 inner inverse. -/
def doubled (wp ws : Fin N → Bool) : TNExpr inc {P.leg 0, P.leg N} :=
  genInvPair
    (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega))
    (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega))
    (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega))
    (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega))
    (P.full wp) (P.full (fun _ => false)) (P.full ws)

/-- Hole-complement expression on `{P.leg a, P.leg b}` (`0 ≤ a < b ≤ N`): depends only on
`wp[a, N)` and `ws[0, b)`. -/
def holeCtx (wp ws : Fin N → Bool) (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    TNExpr inc {P.leg a, P.leg b} :=
  genInvPair
    (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega))
    (P.leg_ne (by omega) le_rfl (by omega))
    (P.leg_ne (Nat.zero_le N) hb (by omega))
    (P.leg_ne (by omega) hb (by omega))
    (P.seg wp a N (by omega) le_rfl) (P.full (fun _ => false)) (P.seg ws 0 b (by omega) hb)

/-- Optional monochrome segment expression on `[i, j)` (`i ≤ j ≤ N`): `.one` when empty. -/
def optSeg (b : Bool) (i j : ℕ) (_hij : i ≤ j) (hj : j ≤ N) : TNExpr inc (P.optSegLegs i j) :=
  if h : i < j then .cast (by simp only [optSegLegs, h, ↓reduceIte]) (P.seg (fun _ => b) i j h hj)
  else .cast (by simp only [optSegLegs, h, ↓reduceIte]) .one

/-- Product of the optional monochrome prefix `[0, a)` and suffix `[b, N)` on `P`. -/
def holeCore (b : Bool) (a bIdx : ℕ) (hab : a < bIdx) (hb : bIdx ≤ N) :
    TNExpr inc (P.optSegLegs 0 a ∪ P.optSegLegs bIdx N) :=
  .mul (P.optSeg b 0 a (Nat.zero_le a) (by omega)) (P.optSeg b bIdx N hb le_rfl)

private lemma optSeg_eq_seg {Prem : Finset (Finset E × Finset L)} (b : Bool)
    {i j : ℕ} (h : i < j) (hj : j ≤ N) :
    GenInvTNEq inc Prem (P.optSeg b i j (le_of_lt h) hj)
      (.cast (by simp only [optSegLegs, h, ↓reduceIte]) (P.seg (fun _ => b) i j h hj)) := by
  unfold optSeg; simp only [h, ↓reduceDIte]; exact .refl _

private lemma optSeg_eq_one {Prem : Finset (Finset E × Finset L)} (b : Bool)
    {i j : ℕ} (h : ¬ i < j) (hij : i ≤ j) (hj : j ≤ N) :
    GenInvTNEq inc Prem (P.optSeg b i j hij hj)
      (.cast (by simp only [optSegLegs, h, ↓reduceIte]) .one) := by
  unfold optSeg; simp only [h, ↓reduceDIte]; exact .refl _

private lemma segAux_cast_len {Prem : Finset (Finset E × Finset L)} (w : Fin N → Bool)
    {i k₁ k₂ : ℕ} (h : k₁ = k₂) (h1 : i + k₁ + 1 ≤ N) (h2 : i + k₂ + 1 ≤ N) :
    GenInvTNEq inc Prem (.cast (by rw [h]) (P.segAux w i k₁ h1)) (P.segAux w i k₂ h2) := by
  subst h; exact .cast_rfl _

private lemma segAux_cast_idx {Prem : Finset (Finset E × Finset L)} (w : Fin N → Bool)
    {i₁ i₂ k : ℕ} (h : i₁ = i₂) (h1 : i₁ + k + 1 ≤ N) (h2 : i₂ + k + 1 ≤ N) :
    GenInvTNEq inc Prem (.cast (by rw [h]) (P.segAux w i₁ k h1)) (P.segAux w i₂ k h2) := by
  subst h; exact .cast_rfl _

private lemma factor_site_cast {Prem : Finset (Finset E × Finset L)} (w : Fin N → Bool)
    {j₁ j₂ : ℕ} (h : j₁ = j₂) (h1 : j₁ < N) (h2 : j₂ < N) :
    GenInvTNEq inc Prem
      (.cast (by rw [h]) (.cast (P.site_inc h1) (.factor (P.site j₁) (w ⟨j₁, h1⟩))))
      (.cast (P.site_inc h2) (.factor (P.site j₂) (w ⟨j₂, h2⟩))) := by
  subst h; exact .cast_rfl _

private lemma sumOut_siteList_cast {Prem : Finset (Finset E × Finset L)} (b : Bool)
    {i len₁ len₂ : ℕ} {O₁ O₂ : Finset L} (hl : len₁ = len₂) (hO : O₁ = O₂)
    (h1 : O₁ ⊆ (P.siteList i len₁).toFinset.biUnion inc)
    (h2 : O₂ ⊆ (P.siteList i len₂).toFinset.biUnion inc) :
    GenInvTNEq inc Prem
      (.cast (by rw [Finset.sdiff_sdiff_eq_self h1, hO])
        (.sumOut ((P.siteList i len₁).toFinset.biUnion inc \ O₁) (listProdExpr inc b (P.siteList i len₁))))
      (.cast (Finset.sdiff_sdiff_eq_self h2)
        (.sumOut ((P.siteList i len₂).toFinset.biUnion inc \ O₂) (listProdExpr inc b (P.siteList i len₂)))) := by
  subst hl; subst hO; exact .refl _

private lemma segAux_congr {Prem : Finset (Finset E × Finset L)}
    {w₁ w₂ : Fin N → Bool} (i : ℕ) :
    ∀ (k : ℕ) (hik : i + k + 1 ≤ N),
      (∀ t : Fin N, i ≤ t.val → t.val < i + k + 1 → w₁ t = w₂ t) →
      GenInvTNEq inc Prem (P.segAux w₁ i k hik) (P.segAux w₂ i k hik)
  | 0, hik, hw => by
      dsimp only [segAux]
      rw [hw ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact .refl _
  | k + 1, hik, hw => by
      dsimp only [segAux]
      rw [hw ⟨i + k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact pathJoin_congr _ _ (segAux_congr i k (by omega) fun t h1 h2 => hw t h1 (by omega)) (.refl _)

private lemma seg_congr {Prem : Finset (Finset E × Finset L)}
    {w₁ w₂ : Fin N → Bool} {i j : ℕ} (hij : i < j) (hj : j ≤ N)
    (hw : ∀ t : Fin N, i ≤ t.val → t.val < j → w₁ t = w₂ t) :
    GenInvTNEq inc Prem (P.seg w₁ i j hij hj) (P.seg w₂ i j hij hj) :=
  .cast_congr _ (P.segAux_congr i (j - i - 1) (by omega) fun t h1 h2 => hw t h1 (by omega))

private lemma holeCtx_congr {Prem : Finset (Finset E × Finset L)}
    {wp₁ wp₂ ws₁ ws₂ : Fin N → Bool} {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (hwp : ∀ t : Fin N, a ≤ t.val → wp₁ t = wp₂ t) (hws : ∀ t : Fin N, t.val < b → ws₁ t = ws₂ t) :
    GenInvTNEq inc Prem (P.holeCtx wp₁ ws₁ a b hab hb) (P.holeCtx wp₂ ws₂ a b hab hb) :=
  genInvPair_congr _ _ _ _ (P.seg_congr (by omega) le_rfl fun t h1 _ => hwp t h1)
    (.refl _) (P.seg_congr (by omega) hb fun t _ h2 => hws t h2)

private lemma segAux_split {Prem : Finset (Finset E × Finset L)} (w : Fin N → Bool) (i k₁ : ℕ) :
    ∀ (k₂ : ℕ) (h : i + (k₁ + k₂ + 1) + 1 ≤ N),
      GenInvTNEq inc Prem (P.segAux w i (k₁ + k₂ + 1) h)
        (pathJoin (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) (by omega) (by omega))
          (P.segAux w i k₁ (by omega))
          (.cast (by rw [show (i + k₁ + 1) + k₂ + 1 = i + (k₁ + k₂ + 1) + 1 by omega]) (P.segAux w (i + k₁ + 1) k₂ (by omega))))
  | 0, h => by dsimp only [segAux]; exact pathJoin_congr _ _ (.refl _) (GenInvTNEq.cast_rfl _).symm
  | k₂ + 1, h => by
      have ih := segAux_split (Prem := Prem) w i k₁ k₂ (by omega)
      have hA := (pathJoin_assoc (Prem := Prem)
        (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) (by omega) (by omega))
        (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) (by omega) (by omega))
        (P.leg_ne (by omega) (by omega) (by omega))
        (P.segAux w i k₁ (by omega))
        (.cast (by rw [show (i + k₁ + 1) + k₂ + 1 = i + (k₁ + k₂ + 1) + 1 by omega]) (P.segAux w (i + k₁ + 1) k₂ (by omega)))
        (.cast (P.site_inc (by omega)) (.factor (P.site (i + (k₁ + k₂ + 1) + 1)) (w ⟨i + (k₁ + k₂ + 1) + 1, by omega⟩)))).symm
      have hR : GenInvTNEq inc Prem
          (pathJoin (a := P.leg (i + k₁ + 1)) (b := P.leg (i + (k₁ + k₂ + 1) + 1)) (c := P.leg (i + (k₁ + (k₂ + 1) + 1) + 1))
            (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) (by omega) (by omega))
            (.cast (by rw [show (i + k₁ + 1) + k₂ + 1 = i + (k₁ + k₂ + 1) + 1 by omega]) (P.segAux w (i + k₁ + 1) k₂ (by omega)))
            (.cast (P.site_inc (by omega)) (.factor (P.site (i + (k₁ + k₂ + 1) + 1)) (w ⟨i + (k₁ + k₂ + 1) + 1, by omega⟩))))
          (.cast (by rw [show (i + k₁ + 1) + (k₂ + 1) + 1 = i + (k₁ + (k₂ + 1) + 1) + 1 by omega]) (P.segAux w (i + k₁ + 1) (k₂ + 1) (by omega))) := by
        have hF := (P.factor_site_cast (Prem := Prem) w (show (i + k₁ + 1) + k₂ + 1 = i + (k₁ + k₂ + 1) + 1 by omega)
          (by omega) (by omega)).symm
        dsimp only [segAux, pathJoin]
        refine (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr (.refl _) hF).trans (mul_cast_both _ _ _ _))).trans ?_
        exact (sumOut_cast_set (by rw [show (i + k₁ + 1) + k₂ + 1 = i + (k₁ + k₂ + 1) + 1 by omega]) _ _ _).trans (GenInvTNEq.cast_cast _ _ _).symm
      exact (pathJoin_congr _ _ ih (.refl _)).trans (hA.trans (pathJoin_congr _ _ (.refl _) hR))

private lemma seg_split {Prem : Finset (Finset E × Finset L)} (w : Fin N → Bool)
    {i k j : ℕ} (hik : i < k) (hkj : k < j) (hj : j ≤ N) :
    GenInvTNEq inc Prem (P.seg w i j (by omega) hj)
      (pathJoin (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) hj (by omega))
        (P.seg w i k hik (by omega)) (P.seg w k j hkj hj)) := by
  unfold seg
  have h1 := (GenInvTNEq.cast_cast _ _ _).symm.trans
    (.cast_congr (by rw [show i + ((k - i - 1) + (j - k - 1) + 1) + 1 = j by omega])
      (P.segAux_cast_len (Prem := Prem) w
        (show j - i - 1 = (k - i - 1) + (j - k - 1) + 1 by omega) (by omega) (by omega)))
  have h2 := GenInvTNEq.cast_congr (by rw [show i + ((k - i - 1) + (j - k - 1) + 1) + 1 = j by omega])
    (P.segAux_split (Prem := Prem) w i (k - i - 1) (j - k - 1) (by omega))
  have hIdx := P.segAux_cast_idx (Prem := Prem) w (show i + (k - i - 1) + 1 = k by omega)
    (k := j - k - 1) (by omega) (by omega)
  have h3 : GenInvTNEq inc Prem
      (.cast (by rw [show i + ((k - i - 1) + (j - k - 1) + 1) + 1 = j by omega])
        (pathJoin (a := P.leg i) (b := P.leg (i + (k - i - 1) + 1)) (c := P.leg (i + ((k - i - 1) + (j - k - 1) + 1) + 1))
          (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) (by omega) (by omega))
          (P.segAux w i (k - i - 1) (by omega))
          (.cast (by rw [show (i + (k - i - 1) + 1) + (j - k - 1) + 1 = i + ((k - i - 1) + (j - k - 1) + 1) + 1 by omega])
            (P.segAux w (i + (k - i - 1) + 1) (j - k - 1) (by omega)))))
      (pathJoin (a := P.leg i) (b := P.leg k) (c := P.leg j)
        (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) hj (by omega))
        (.cast (by rw [show i + (k - i - 1) + 1 = k by omega]) (P.segAux w i (k - i - 1) (by omega)))
        (.cast (by rw [show k + (j - k - 1) + 1 = j by omega]) (P.segAux w k (j - k - 1) (by omega)))) := by
    dsimp only [pathJoin]
    have hL : GenInvTNEq inc Prem
        (.cast (by rw [show i + ((k - i - 1) + (j - k - 1) + 1) + 1 = j by omega])
          (.cast (pair_union_sdiff (a := P.leg i) (b := P.leg (i + (k - i - 1) + 1))
              (c := P.leg (i + ((k - i - 1) + (j - k - 1) + 1) + 1))
              (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne (by omega) (by omega) (by omega)))
            (.sumOut {P.leg (i + (k - i - 1) + 1)}
              (.mul (P.segAux w i (k - i - 1) (by omega))
                (.cast (by rw [show (i + (k - i - 1) + 1) + (j - k - 1) + 1 = i + ((k - i - 1) + (j - k - 1) + 1) + 1 by omega])
                  (P.segAux w (i + (k - i - 1) + 1) (j - k - 1) (by omega)))))))
        (.cast (by
          rw [show i + (k - i - 1) + 1 = k by omega, show k + (j - k - 1) + 1 = j by omega]
          exact pair_union_sdiff (a := P.leg i) (b := P.leg k) (c := P.leg j)
            (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne hj (by omega) (by omega)))
          (.sumOut {P.leg k}
            (.mul (P.segAux w i (k - i - 1) (by omega)) (P.segAux w (i + (k - i - 1) + 1) (j - k - 1) (by omega))))) :=
      ((GenInvTNEq.cast_cast _ _ _).trans (sumOut_cast_congr _ _ (.mul_cast_right _ _ _))).trans
        (sumOut_cast_set (show ({P.leg (i + (k - i - 1) + 1)} : Finset L) = {P.leg k} by
          rw [show i + (k - i - 1) + 1 = k by omega]) _ _ _)
    have hR : GenInvTNEq inc Prem
        (.cast (pair_union_sdiff (a := P.leg i) (b := P.leg k) (c := P.leg j)
            (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne hj (by omega) (by omega)))
          (.sumOut {P.leg k}
            (.mul (.cast (by rw [show i + (k - i - 1) + 1 = k by omega]) (P.segAux w i (k - i - 1) (by omega)))
                  (.cast (by rw [show k + (j - k - 1) + 1 = j by omega]) (P.segAux w k (j - k - 1) (by omega))))))
        (.cast (by
          rw [show i + (k - i - 1) + 1 = k by omega, show k + (j - k - 1) + 1 = j by omega]
          exact pair_union_sdiff (a := P.leg i) (b := P.leg k) (c := P.leg j)
            (P.leg_ne (by omega) (by omega) (by omega)) (P.leg_ne hj (by omega) (by omega)))
          (.sumOut {P.leg k}
            (.mul (P.segAux w i (k - i - 1) (by omega)) (P.segAux w (i + (k - i - 1) + 1) (j - k - 1) (by omega))))) :=
      (sumOut_cast_congr _ _ (mul_cast_both _ _ _ _)).trans
        (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr (.refl _) hIdx.symm).trans (.mul_cast_right _ _ _)))
    exact hL.trans hR.symm
  exact h1.trans (h2.trans h3)

private lemma segAux_const_eq_listProd {Prem : Finset (Finset E × Finset L)} (b : Bool) (i : ℕ) :
    ∀ (k : ℕ) (hik : i + k + 1 ≤ N),
      GenInvTNEq inc Prem (P.segAux (fun _ => b) i k hik)
        (.cast (Finset.sdiff_sdiff_eq_self (by
          rw [P.siteList_legs (Nat.succ_pos k) hik]; intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          simp only [Finset.mem_image, Finset.mem_range]
          rcases hl with rfl | rfl; exact ⟨0, by omega, by simp⟩; exact ⟨k + 1, by omega, rfl⟩))
          (.sumOut ((P.siteList i (k + 1)).toFinset.biUnion inc \ {P.leg i, P.leg (i + k + 1)})
            (listProdExpr inc b (P.siteList i (k + 1)))))
  | 0, hik => by
      dsimp only [segAux]
      have hZero : (P.siteList i 1).toFinset.biUnion inc \ {P.leg i, P.leg (i + 0 + 1)} = ∅ := by
        rw [P.siteList_legs (by omega) (by omega : i + 1 ≤ N)]; ext l
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and, not_not]
        rintro ⟨t, ht, rfl⟩; rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr rfl
      have h1 := (GenInvTNEq.cast_congr (P.site_inc (by omega))
        (factor_eq_listProd_singleton (Prem := Prem) b (P.site i))).trans (.cast_cast _ _ _)
      exact h1.trans (((GenInvTNEq.cast_congr _ (eq_sumOut_empty _)).trans (.cast_cast _ _ _)).trans
        (sumOut_cast_set hZero.symm _ _ _))
  | k + 1, hik => by
      have ih := segAux_const_eq_listProd (Prem := Prem) b i k (by omega)
      dsimp only [segAux, pathJoin]
      set Wk := (P.siteList i (k + 1)).toFinset.biUnion inc \ {P.leg i, P.leg (i + k + 1)}
      set Wk' := (P.siteList i (k + 2)).toFinset.biUnion inc \ {P.leg i, P.leg (i + (k + 1) + 1)}
      have hDisj : Disjoint (inc (P.site (i + k + 1))) Wk := by
        rw [Finset.disjoint_left]; intro l hl hW
        rw [P.site_inc (by omega), Finset.mem_insert, Finset.mem_singleton] at hl
        rw [Finset.mem_sdiff, P.siteList_legs (Nat.succ_pos k) (by omega), Finset.mem_image] at hW
        rcases hW with ⟨⟨t, ht, rfl⟩, hnot⟩; rw [Finset.mem_range] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rcases hl with hEq | hEq
        · exact hnot.2 hEq
        · have := P.leg_inj (by omega) (by omega) hEq; omega
      have hWunion : Wk ∪ {P.leg (i + k + 1)} = Wk' := by
        ext l
        simp only [Wk, Wk', Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
          P.siteList_legs (i := i) (len := k + 1) (Nat.succ_pos k) (by omega),
          P.siteList_legs (i := i) (len := k + 2) (Nat.succ_pos (k + 1)) (by omega),
          Finset.mem_image, Finset.mem_range, Finset.mem_insert, not_or]
        constructor
        · rintro (⟨⟨t, ht, rfl⟩, hni, _⟩ | rfl)
          · exact ⟨⟨t, by omega, rfl⟩, hni, fun hEq => by have := P.leg_inj (by omega) (by omega) hEq; omega⟩
          · exact ⟨⟨k + 1, by omega, rfl⟩, P.leg_ne (by omega) (by omega) (by omega), P.leg_ne (by omega) (by omega) (by omega)⟩
        · rintro ⟨⟨t, ht, rfl⟩, hni, hnk2⟩
          by_cases htk : t = k + 1
          · right; subst htk; rfl
          · have htnk2 : t ≠ k + 2 := fun h => hnk2 (by subst h; rfl)
            left; exact ⟨⟨t, by omega, rfl⟩, hni, fun hEq => htk (by have := P.leg_inj (by omega) (by omega) hEq; omega)⟩
      have hAppend : P.siteList i (k + 2) = P.siteList i (k + 1) ++ [P.site (i + k + 1)] := by
        simp only [siteList, List.range_succ, List.map_append, List.map_cons, List.map_nil, Nat.add_assoc]
      have hStep3 : GenInvTNEq inc Prem
          (.mul (listProdExpr inc b (P.siteList i (k + 1))) (.factor (P.site (i + k + 1)) b))
          (.cast (by rw [hAppend, List.toFinset_append, Finset.union_biUnion]; simp)
            (listProdExpr inc b (P.siteList i (k + 2)))) := by
        have hm := (GenInvTNEq.mul_congr (.refl (listProdExpr inc b (P.siteList i (k + 1))))
          (factor_eq_listProd_singleton (Prem := Prem) b (P.site (i + k + 1)))).trans (.mul_cast_right _ _ _)
        have ha := (listProdExpr_eq_cast (inc := inc) (Prem := Prem) b hAppend.symm).symm.trans
          ((GenInvTNEq.cast_congr _ (listProdExpr_append (inc := inc) (Prem := Prem) b (P.siteList i (k + 1)) [P.site (i + k + 1)])).trans
            (.cast_cast _ _ _))
        exact hm.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ ha.symm)).trans (.cast_cast _ _ _))
      exact (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr ih (.refl _)).trans (mul_cast_both _ _ _ _))).trans
        ((sumOut_cast_congr _ _ (mul_sumOut_right Wk hDisj _ _)).trans
          (((GenInvTNEq.cast_congr _ (.sumOut_sumOut Wk {P.leg (i + k + 1)} _)).trans (.cast_cast _ _ _)).trans
            ((sumOut_cast_congr _ _ hStep3).trans (sumOut_cast_set hWunion _ _ _))))

private lemma seg_const_eq_listProd {Prem : Finset (Finset E × Finset L)} (b : Bool)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    GenInvTNEq inc Prem (P.seg (fun _ => b) i j hij hj)
      (.cast (Finset.sdiff_sdiff_eq_self (by simpa [optSegLegs, hij] using P.optSegLegs_sub (le_of_lt hij) hj))
        (.sumOut ((P.siteList i (j - i)).toFinset.biUnion inc \ {P.leg i, P.leg j})
          (listProdExpr inc b (P.siteList i (j - i))))) := by
  have hSub2 : ({P.leg i, P.leg j} : Finset L) ⊆ (P.siteList i (j - i)).toFinset.biUnion inc := by
    simpa [optSegLegs, hij] using P.optSegLegs_sub (le_of_lt hij) hj
  have hSub1 : ({P.leg i, P.leg (i + (j - i - 1) + 1)} : Finset L) ⊆
      (P.siteList i (j - i - 1 + 1)).toFinset.biUnion inc := by
    rw [show i + (j - i - 1) + 1 = j by omega, show j - i - 1 + 1 = j - i by omega]; exact hSub2
  exact ((GenInvTNEq.cast_congr _ (P.segAux_const_eq_listProd b i (j - i - 1) (by omega))).trans
    (.cast_cast _ _ _)).trans
    (P.sumOut_siteList_cast b (show j - i - 1 + 1 = j - i by omega)
      (by rw [show i + (j - i - 1) + 1 = j by omega]) hSub1 hSub2)

private lemma optSeg_eq_listProd {Prem : Finset (Finset E × Finset L)} (b : Bool)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    GenInvTNEq inc Prem (P.optSeg b i j hij hj)
      (.cast (Finset.sdiff_sdiff_eq_self (P.optSegLegs_sub hij hj))
        (.sumOut ((P.siteList i (j - i)).toFinset.biUnion inc \ P.optSegLegs i j)
          (listProdExpr inc b (P.siteList i (j - i))))) := by
  unfold optSeg; by_cases h : i < j
  · simp only [h, ↓reduceDIte]
    have hEqL : {P.leg i, P.leg j} = P.optSegLegs i j := by simp only [optSegLegs, h, ↓reduceIte]
    exact ((GenInvTNEq.cast_congr hEqL (P.seg_const_eq_listProd b h hj)).trans
      (.cast_cast _ _ _)).trans (sumOut_cast_set (by rw [hEqL]) _ _ _)
  · simp only [h, ↓reduceDIte]
    have hNil : P.siteList i (j - i) = [] := by simp [show j - i = 0 by omega, siteList]
    have hW0 : (∅ : Finset L) = (P.siteList i (j - i)).toFinset.biUnion inc \ P.optSegLegs i j := by
      simp [hNil]
    have h1 : GenInvTNEq inc Prem (.cast (show (∅ : Finset L) = P.optSegLegs i j by simp only [optSegLegs, h, ↓reduceIte]) .one)
        (.cast (show (P.siteList i (j - i)).toFinset.biUnion inc = P.optSegLegs i j by simp [hNil, optSegLegs, h])
          (listProdExpr inc b (P.siteList i (j - i)))) :=
      (GenInvTNEq.cast_cast (by simp : (∅ : Finset L) = ([] : List E).toFinset.biUnion inc) _ .one).symm.trans
        ((GenInvTNEq.cast_cast (by rw [hNil]) _ (listProdExpr inc b [])).symm.trans
          (.cast_congr _ (listProdExpr_eq_cast (inc := inc) (Prem := Prem) b hNil.symm)))
    exact h1.trans (((GenInvTNEq.cast_congr _ (eq_sumOut_empty _)).trans (.cast_cast _ _ _)).trans
      (sumOut_cast_set hW0 _ _ _))

private lemma holeCore_eq_listProd {Prem : Finset (Finset E × Finset L)} (b : Bool)
    {a bIdx : ℕ} (hab : a < bIdx) (hb : bIdx ≤ N) :
    GenInvTNEq inc Prem (P.holeCore b a bIdx hab hb)
      (.cast (Finset.sdiff_sdiff_eq_self (by
        rw [holeSites, List.toFinset_append, Finset.union_biUnion]
        exact Finset.union_subset_union (P.optSegLegs_sub (Nat.zero_le a) (by omega)) (P.optSegLegs_sub hb le_rfl)))
        (.sumOut ((P.holeSites a bIdx).toFinset.biUnion inc \ (P.optSegLegs 0 a ∪ P.optSegLegs bIdx N))
          (listProdExpr inc b (P.holeSites a bIdx)))) := by
  unfold holeCore
  set L1 := (P.siteList 0 a).toFinset.biUnion inc
  set L2 := (P.siteList bIdx (N - bIdx)).toFinset.biUnion inc
  set O1 := P.optSegLegs 0 a; set O2 := P.optSegLegs bIdx N
  have hDisjL : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro l hl1 hl2
    by_cases ha : 0 < a
    · by_cases hbn : bIdx < N
      · rw [show L1 = _ from P.siteList_legs ha (by omega), Finset.mem_image] at hl1
        rw [show L2 = _ from P.siteList_legs (by omega) (by omega), Finset.mem_image] at hl2
        rcases hl1 with ⟨t1, ht1, rfl⟩; rcases hl2 with ⟨t2, ht2, hEq⟩
        rw [Finset.mem_range] at ht1 ht2; have := P.leg_inj (by omega) (by omega) hEq; omega
      · have : N - bIdx = 0 := by omega
        simp [L2, this, siteList] at hl2
    · have : a = 0 := by omega
      simp [L1, this, siteList] at hl1
  have hW : (L1 \ O1) ∪ (L2 \ O2) = (L1 ∪ L2) \ (O1 ∪ O2) := by
    ext l; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, hno1⟩ | ⟨h2, hno2⟩)
      · exact ⟨Or.inl h1, by rintro (ho1 | ho2); exact hno1 ho1; exact Finset.disjoint_left.mp hDisjL h1 (P.optSegLegs_sub hb le_rfl ho2)⟩
      · exact ⟨Or.inr h2, by rintro (ho1 | ho2); exact Finset.disjoint_left.mp hDisjL (P.optSegLegs_sub (Nat.zero_le a) (by omega) ho1) h2; exact hno2 ho2⟩
    · rintro ⟨h1 | h2, hno⟩
      · exact Or.inl ⟨h1, fun ho1 => hno (Or.inl ho1)⟩
      · exact Or.inr ⟨h2, fun ho2 => hno (Or.inr ho2)⟩
  have hSub1 : O1 ⊆ L1 := by simpa only [Nat.sub_zero] using P.optSegLegs_sub (Nat.zero_le a) (by omega)
  have hSub2 : O2 ⊆ L2 := P.optSegLegs_sub hb le_rfl
  have h1 := (GenInvTNEq.mul_congr (P.optSeg_eq_listProd (Prem := Prem) b (Nat.zero_le a) (by omega))
    (P.optSeg_eq_listProd (Prem := Prem) b hb le_rfl)).trans (mul_cast_both _ _ _ _)
  have h2 := sumOut_mul_sumOut (Prem := Prem)
    (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjL))
    (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjL.symm)
    (by rw [Finset.sdiff_sdiff_eq_self hSub1, Finset.sdiff_sdiff_eq_self hSub2])
    (by rw [hW]; exact Finset.sdiff_sdiff_eq_self (Finset.union_subset_union hSub1 hSub2))
    (listProdExpr inc b (P.siteList 0 a)) (listProdExpr inc b (P.siteList bIdx (N - bIdx)))
  have h3 : GenInvTNEq inc Prem
      (.mul (listProdExpr inc b (P.siteList 0 a)) (listProdExpr inc b (P.siteList bIdx (N - bIdx))))
      (.cast (by rw [holeSites, List.toFinset_append, Finset.union_biUnion])
        (listProdExpr inc b (P.holeSites a bIdx))) :=
    GenInvTNEq.cast_move_right _ (listProdExpr_append (Prem := Prem) b (P.siteList 0 a) (P.siteList bIdx (N - bIdx))).symm
  exact h1.trans (h2.trans ((sumOut_cast_congr _ _ h3).trans
    (sumOut_cast_set (by rw [hW, holeSites, List.toFinset_append, Finset.union_biUnion]) _ _ _)))

private lemma holeWrap_legs {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    ((P.optSegLegs 0 a ∪ P.optSegLegs b N) ∪ {P.leg a, P.leg b}) \ P.holeWrapW a b =
      {P.leg 0, P.leg N} := by
  ext l; simp only [optSegLegs, holeWrapW, Finset.mem_sdiff, Finset.mem_union]
  by_cases ha : 0 < a <;> by_cases hbn : b < N <;>
    simp only [ha, hbn, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      or_false, false_or]
  · constructor
    · rintro ⟨((rfl | rfl) | (rfl | rfl)) | (rfl | rfl), hnot⟩
      · exact Or.inl rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact Or.inr rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl (Or.inl rfl)), by rintro (h | h); exact P.leg_ne (Nat.zero_le N) (by omega) (by omega) h; exact P.leg_ne (Nat.zero_le N) hb (by omega) h⟩
      · exact ⟨Or.inl (Or.inr (Or.inr rfl)), by rintro (h | h); exact P.leg_ne le_rfl (by omega) (by omega) h; exact P.leg_ne le_rfl hb (by omega) h⟩
  · have hbN : b = N := by omega
    subst b; constructor
    · rintro ⟨(rfl | rfl) | (rfl | rfl), hnot⟩; exact Or.inl rfl; exact absurd rfl hnot; exact absurd rfl hnot; exact Or.inr rfl
    · rintro (rfl | rfl); exact ⟨Or.inl (Or.inl rfl), P.leg_ne (Nat.zero_le N) (by omega) (by omega)⟩; exact ⟨Or.inr (Or.inr rfl), P.leg_ne le_rfl (by omega) (by omega)⟩
  · have ha0 : a = 0 := by omega
    subst a; constructor
    · rintro ⟨(rfl | rfl) | (rfl | rfl), hnot⟩; exact absurd rfl hnot; exact Or.inr rfl; exact Or.inl rfl; exact absurd rfl hnot
    · rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), P.leg_ne (Nat.zero_le N) hb (by omega)⟩; exact ⟨Or.inl (Or.inr rfl), P.leg_ne le_rfl hb (by omega)⟩
  · have ha0 : a = 0 := by omega
    have hbN : b = N := by omega
    subst a; subst b; simp

private lemma doubled_pull_right {Prem : Finset (Finset E × Finset L)}
    {wp ws : Fin N → Bool} {col : Bool} {b : ℕ} (hb0 : 0 < b) (hb : b ≤ N)
    (hws : ∀ t : Fin N, b ≤ t.val → ws t = col) :
    GenInvTNEq inc Prem (P.doubled wp ws)
      (.cast (by
        by_cases hbn : b < N
        · simp only [optSegLegs, hbn, ↓reduceIte]
          exact pair_union_sdiff (P.leg_ne (Nat.zero_le N) hb (by omega)) (P.leg_ne le_rfl hb (by omega))
        · have hbN : b = N := by omega
          subst b; simp [optSegLegs])
        (.sumOut (if b < N then {P.leg b} else ∅)
          (.mul (P.holeCtx wp ws 0 b hb0 hb) (P.optSeg col b N hb le_rfl)))) := by
  by_cases hbn : b < N
  · have hPull := ((genInvPair_congr _ _ _ _ (.refl _) (.refl _) (P.seg_split (Prem := Prem) ws hb0 hbn le_rfl)).trans
      (genInvPair_pull_right (Prem := Prem)
        (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega)) (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega))
        (P.leg_ne (Nat.zero_le N) hb (by omega)) (P.leg_ne (Nat.zero_le N) hb (by omega))
        (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega)) (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega))
        (P.leg_ne hb le_rfl (by omega))
        (P.full wp) (P.full (fun _ => false)) (P.seg ws 0 b hb0 hb) (P.seg ws b N hbn le_rfl))).trans
      (pathJoin_congr _ _ (.refl _) (P.seg_congr hbn le_rfl fun t h1 _ => hws t h1))
    dsimp only [pathJoin] at hPull
    have hW : (if b < N then ({P.leg b} : Finset L) else ∅) = {P.leg b} := by simp [hbn]
    have hR : GenInvTNEq inc Prem
        (.cast (by simp only [optSegLegs, hbn, ↓reduceIte]; exact pair_union_sdiff (P.leg_ne (Nat.zero_le N) hb (by omega)) (P.leg_ne le_rfl hb (by omega)))
          (.sumOut (if b < N then {P.leg b} else ∅)
            (.mul (P.holeCtx wp ws 0 b hb0 hb) (P.optSeg col b N hb le_rfl))))
        (.cast (pair_union_sdiff (P.leg_ne (Nat.zero_le N) hb (by omega)) (P.leg_ne le_rfl hb (by omega)))
          (.sumOut {P.leg b} (.mul (P.holeCtx wp ws 0 b hb0 hb) (P.seg (fun _ => col) b N hbn le_rfl)))) :=
      (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr (.refl _) (P.optSeg_eq_seg col hbn le_rfl)).trans
        (.mul_cast_right _ _ _))).trans (sumOut_cast_set hW _ _ _)
    exact hPull.trans hR.symm
  · have hbN : b = N := by omega
    subst b
    have hW : (if N < N then ({P.leg N} : Finset L) else ∅) = ∅ := by simp
    have hR : GenInvTNEq inc Prem
        (.cast (by simp [optSegLegs])
          (.sumOut (if N < N then {P.leg N} else ∅)
            (.mul (P.holeCtx wp ws 0 N hb0 le_rfl) (P.optSeg col N N le_rfl le_rfl))))
        (P.doubled wp ws) :=
      ((sumOut_cast_congr _ _ (((GenInvTNEq.mul_congr (.refl _) (P.optSeg_eq_one col (lt_irrefl N) le_rfl le_rfl)).trans
        (.mul_cast_right _ _ .one)).trans ((GenInvTNEq.cast_congr _ (.mul_one (P.doubled wp ws))).trans (.cast_cast _ _ _)))).trans
        (sumOut_cast_set hW _ Finset.sdiff_empty (P.doubled wp ws))).trans
        (((GenInvTNEq.cast_congr Finset.sdiff_empty (.sumOut_empty (P.doubled wp ws))).trans (.cast_cast _ _ _)).trans (.cast_rfl _))
    exact hR.symm

private lemma holeCtx0_pull_left {Prem : Finset (Finset E × Finset L)}
    {wp ws : Fin N → Bool} {col : Bool} {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (hwp : ∀ t : Fin N, t.val < a → wp t = col) :
    GenInvTNEq inc Prem (P.holeCtx wp ws 0 b (by omega) hb)
      (.cast (by
        by_cases ha : 0 < a
        · simp only [optSegLegs, ha, ↓reduceIte]
          exact pair_union_sdiff (P.leg_ne (Nat.zero_le N) (by omega) (by omega)) (P.leg_ne hb (by omega) (by omega))
        · have ha0 : a = 0 := by omega
          subst a; simp [optSegLegs])
        (.sumOut (if 0 < a then {P.leg a} else ∅)
          (.mul (P.optSeg col 0 a (Nat.zero_le a) (by omega)) (P.holeCtx wp ws a b hab hb)))) := by
  by_cases ha : 0 < a
  · have hPull := ((genInvPair_congr _ _ _ _ (P.seg_split (Prem := Prem) wp ha (by omega) le_rfl) (.refl _) (.refl _)).trans
      (genInvPair_pull_left (Prem := Prem)
        (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega)) (P.leg_ne (by omega) le_rfl (by omega))
        (P.leg_ne (Nat.zero_le N) hb (by omega)) (P.leg_ne (by omega) hb (by omega))
        (P.leg_ne (Nat.zero_le N) le_rfl (by have := P.hN; omega)) (P.leg_ne (Nat.zero_le N) hb (by omega))
        (P.leg_ne (Nat.zero_le N) (by omega) (by omega))
        (P.seg wp 0 a ha (by omega)) (P.seg wp a N (by omega) le_rfl) (P.full (fun _ => false)) (P.seg ws 0 b (by omega) hb))).trans
      (pathJoin_congr _ _ (P.seg_congr ha (by omega) fun t _ h2 => hwp t h2) (.refl _))
    dsimp only [pathJoin] at hPull
    have hW : (if 0 < a then ({P.leg a} : Finset L) else ∅) = {P.leg a} := by simp [ha]
    have hR : GenInvTNEq inc Prem
        (.cast (by simp only [optSegLegs, ha, ↓reduceIte]; exact pair_union_sdiff (P.leg_ne (Nat.zero_le N) (by omega) (by omega)) (P.leg_ne hb (by omega) (by omega)))
          (.sumOut (if 0 < a then {P.leg a} else ∅)
            (.mul (P.optSeg col 0 a (Nat.zero_le a) (by omega)) (P.holeCtx wp ws a b hab hb))))
        (.cast (pair_union_sdiff (P.leg_ne (Nat.zero_le N) (by omega) (by omega)) (P.leg_ne hb (by omega) (by omega)))
          (.sumOut {P.leg a} (.mul (P.seg (fun _ => col) 0 a ha (by omega)) (P.holeCtx wp ws a b hab hb)))) :=
      (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr (P.optSeg_eq_seg col ha (by omega)) (.refl _)).trans
        (.mul_cast_left _ _ _))).trans (sumOut_cast_set hW _ _ _)
    exact hPull.trans hR.symm
  · have ha0 : a = 0 := by omega
    subst a
    have hW : (if 0 < 0 then ({P.leg 0} : Finset L) else ∅) = ∅ := by simp
    have hR : GenInvTNEq inc Prem
        (.cast (by simp [optSegLegs])
          (.sumOut (if 0 < 0 then {P.leg 0} else ∅)
            (.mul (P.optSeg col 0 0 le_rfl (Nat.zero_le N)) (P.holeCtx wp ws 0 b hab hb))))
        (P.holeCtx wp ws 0 b hab hb) :=
      ((sumOut_cast_congr _ _ (((GenInvTNEq.mul_congr (P.optSeg_eq_one col (lt_irrefl 0) le_rfl (Nat.zero_le N)) (.refl _)).trans
        (.mul_cast_left _ .one _)).trans ((GenInvTNEq.cast_congr _ (mul_one_left (P.holeCtx wp ws 0 b hab hb))).trans (.cast_cast _ _ _)))).trans
        (sumOut_cast_set hW _ Finset.sdiff_empty (P.holeCtx wp ws 0 b hab hb))).trans
        (((GenInvTNEq.cast_congr Finset.sdiff_empty (.sumOut_empty (P.holeCtx wp ws 0 b hab hb))).trans (.cast_cast _ _ _)).trans (.cast_rfl _))
    exact hR.symm

/-- **Unified Hole-Factorization of a Doubled Lobe (`doubled_eq_holeWrap`):**
Whenever `wp` is constantly `col` on `[0, a)` and `ws` is constantly `col` on `[b, N)`,
`P.doubled wp ws` factors uniformly as `sumOut (holeWrapW a b) (holeCore col a b * holeCtx wp ws a b)`. -/
private lemma doubled_eq_holeWrap {Prem : Finset (Finset E × Finset L)}
    {wp ws : Fin N → Bool} {col : Bool} {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (hwp : ∀ t : Fin N, t.val < a → wp t = col) (hws : ∀ t : Fin N, b ≤ t.val → ws t = col) :
    GenInvTNEq inc Prem (P.doubled wp ws)
      (.cast (P.holeWrap_legs hab hb)
        (.sumOut (P.holeWrapW a b)
          (.mul (P.holeCore col a b hab hb) (P.holeCtx wp ws a b hab hb)))) := by
  have h1 := P.doubled_pull_right (Prem := Prem) (wp := wp) (by omega) hb hws
  have h2 := P.holeCtx0_pull_left (Prem := Prem) (ws := ws) hab hb hwp
  have hDisj : Disjoint (P.optSegLegs b N) (if 0 < a then {P.leg a} else ∅) := by
    by_cases ha : 0 < a <;> by_cases hbn : b < N <;> simp [optSegLegs, ha, hbn]
    exact ⟨P.leg_ne (by omega) hb (by omega), P.leg_ne (by omega) le_rfl (by omega)⟩
  have hComm : GenInvTNEq inc Prem
      (.mul (.mul (P.optSeg col 0 a (Nat.zero_le a) (by omega)) (P.holeCtx wp ws a b hab hb))
            (P.optSeg col b N hb le_rfl))
      (.cast (by ext v; simp only [Finset.mem_union]; tauto)
        (.mul (P.holeCore col a b hab hb) (P.holeCtx wp ws a b hab hb))) :=
    (GenInvTNEq.mul_assoc _ _ _).trans ((GenInvTNEq.cast_congr _
      (((GenInvTNEq.mul_congr (.refl _) (.mul_comm _ _)).trans (.mul_cast_right _ _ _)).trans
        ((GenInvTNEq.cast_congr _ (.mul_assoc_symm _ _ _)).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _))
  exact h1.trans ((sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr h2 (.refl _)).trans (.mul_cast_left _ _ _))).trans
    ((sumOut_cast_congr _ _ (mul_sumOut_right _ hDisj _ _)).trans
      (((GenInvTNEq.cast_congr _ (.sumOut_sumOut _ _ _)).trans (.cast_cast _ _ _)).trans
        (sumOut_cast_congr _ _ hComm))))

private lemma full_premiseSwap {Prem : Finset (Finset E × Finset L)}
    (hP : ((P.siteList 0 N).toFinset, {P.leg 0, P.leg N}) ∈ Prem) :
    GenInvTNEq inc Prem (P.full (fun _ => false)) (P.full (fun _ => true)) :=
  (P.seg_const_eq_listProd false (by have := P.hN; omega) le_rfl).trans
    ((GenInvTNEq.cast_congr _ (GenInvTNEq.premiseSwap_list (P.siteList 0 N) {P.leg 0, P.leg N}
      (P.siteList_nodup (by omega)) hP
      (by simpa [optSegLegs, show 0 < N by have := P.hN; omega] using P.optSegLegs_sub (Nat.zero_le N) le_rfl))).trans
      (P.seg_const_eq_listProd true (by have := P.hN; omega) le_rfl).symm)

private lemma full_flip {Prem : Finset (Finset E × Finset L)}
    (hP : ((P.siteList 0 N).toFinset, {P.leg 0, P.leg N}) ∈ Prem) (b : Bool) :
    GenInvTNEq inc Prem (P.full (fun _ => b)) (P.full (fun _ => !b)) := by
  cases b; exact P.full_premiseSwap hP; exact (P.full_premiseSwap hP).symm

private lemma doubled_mono_collapse {Prem : Finset (Finset E × Finset L)}
    (hP : ((P.siteList 0 N).toFinset, {P.leg 0, P.leg N}) ∈ Prem) (b : Bool) :
    GenInvTNEq inc Prem (P.doubled (fun _ => b) (fun _ => b)) (P.full (fun _ => b)) := by
  cases b
  · exact genInvPair_self _ (P.full (fun _ => false))
  · exact ((genInvPair_congr _ _ _ _ (P.full_premiseSwap hP).symm (.refl _) (P.full_premiseSwap hP).symm).trans
      (genInvPair_self _ (P.full (fun _ => false)))).trans (P.full_premiseSwap hP)

end LobePath

/-! ==========================================================================
## Section 3 — Figure-Eight `C_m ∨ C_n` Doubled-Path Anchored Wedge Framework
========================================================================== -/

/-- Boundary leg `t` (`0 ≤ t ≤ L - 1`) along the exterior path of `C_L`:
`pathLeg L 0 = 1`, `pathLeg L (L - 1) = 0`. -/
def pathLeg (L : ℕ) [NeZero L] (t : ℕ) : Fin L :=
  ⟨(t + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩

private lemma pathLeg_inj {L : ℕ} [NeZero L] {i j : ℕ} (hi : i ≤ L - 1) (hj : j ≤ L - 1)
    (h : pathLeg L i = pathLeg L j) : i = j := by
  have hL : 0 < L := NeZero.pos L
  have hv := congrArg Fin.val h; dsimp only [pathLeg] at hv
  by_cases hiL : i = L - 1 <;> by_cases hjL : j = L - 1
  · omega
  · have : (i + 1) % L = 0 := by rw [hiL, show L - 1 + 1 = L by omega, Nat.mod_self]
    rw [this, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have : (j + 1) % L = 0 := by rw [hjL, show L - 1 + 1 = L by omega, Nat.mod_self]
    rw [this, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Exterior site `j` (`0 ≤ j < m - 1`) on lobe 1 of `C_m ∨ C_n`. -/
def extSite₁ (m n : ℕ) [NeZero m] [NeZero n] (j : ℕ) : Fig8Site m n :=
  if h : j + 1 < m then some (Sum.inl ⟨⟨j + 1, h⟩, fun h0 => by have := congrArg Fin.val h0; simp at this⟩)
  else none

/-- Exterior site `j` (`0 ≤ j < n - 1`) on lobe 2 of `C_m ∨ C_n`. -/
def extSite₂ (m n : ℕ) [NeZero m] [NeZero n] (j : ℕ) : Fig8Site m n :=
  if h : j + 1 < n then some (Sum.inr ⟨⟨j + 1, h⟩, fun h0 => by have := congrArg Fin.val h0; simp at this⟩)
  else none

/-- Lobe-1 exterior path of length `m - 1 ≥ 2` inside `figure8Inc m n`. -/
def lobePath₁ {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) :
    LobePath (figure8Inc m n) (m - 1) where
  hN := by omega
  leg t := Sum.inl (pathLeg m t)
  site j := extSite₁ m n j
  leg_inj hi hj h := pathLeg_inj hi hj (Sum.inl.inj h)
  site_inj {i j} hi hj h := by
    unfold extSite₁ at h
    have hi' : i + 1 < m := by omega
    have hj' : j + 1 < m := by omega
    simp only [hi', hj', ↓reduceDIte] at h
    have := congrArg Fin.val (Subtype.mk.inj (Sum.inl.inj (Option.some.inj h))); dsimp at this; omega
  site_inc {j} hj := by
    have hj' : j + 1 < m := by omega
    unfold extSite₁; simp only [hj', ↓reduceDIte, figure8Inc, cycleInc]
    have h1 : (⟨j + 1, hj'⟩ : Fin m) = pathLeg m j := Fin.ext (by simp [pathLeg, Nat.mod_eq_of_lt hj'])
    have h2 : (⟨j + 1, hj'⟩ : Fin m) + 1 = pathLeg m (j + 1) :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < m by omega), pathLeg])
    ext l; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inl (congrArg Sum.inl h1); exact Or.inr (congrArg Sum.inl h2),
           by rintro (rfl | rfl); exact ⟨_, Or.inl rfl, congrArg Sum.inl h1⟩; exact ⟨_, Or.inr rfl, congrArg Sum.inl h2⟩⟩

/-- Lobe-2 exterior path of length `n - 1 ≥ 2` inside `figure8Inc m n`. -/
def lobePath₂ {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n) :
    LobePath (figure8Inc m n) (n - 1) where
  hN := by omega
  leg t := Sum.inr (pathLeg n t)
  site j := extSite₂ m n j
  leg_inj hi hj h := pathLeg_inj hi hj (Sum.inr.inj h)
  site_inj {i j} hi hj h := by
    unfold extSite₂ at h
    have hi' : i + 1 < n := by omega
    have hj' : j + 1 < n := by omega
    simp only [hi', hj', ↓reduceDIte] at h
    have := congrArg Fin.val (Subtype.mk.inj (Sum.inr.inj (Option.some.inj h))); dsimp at this; omega
  site_inc {j} hj := by
    have hj' : j + 1 < n := by omega
    unfold extSite₂; simp only [hj', ↓reduceDIte, figure8Inc, cycleInc]
    have h1 : (⟨j + 1, hj'⟩ : Fin n) = pathLeg n j := Fin.ext (by simp [pathLeg, Nat.mod_eq_of_lt hj'])
    have h2 : (⟨j + 1, hj'⟩ : Fin n) + 1 = pathLeg n (j + 1) :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega), pathLeg])
    ext l; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inl (congrArg Sum.inr h1); exact Or.inr (congrArg Sum.inr h2),
           by rintro (rfl | rfl); exact ⟨_, Or.inl rfl, congrArg Sum.inr h1⟩; exact ⟨_, Or.inr rfl, congrArg Sum.inr h2⟩⟩

private lemma figure8Inc_none_eq {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n) :
    figure8Inc m n none =
      ({Sum.inl (pathLeg m 0), Sum.inl (pathLeg m (m - 1))} : Finset (Fig8Leg m n)) ∪
      {Sum.inr (pathLeg n 0), Sum.inr (pathLeg n (n - 1))} := by
  have hm0 : pathLeg m 0 = 1 := Fin.ext (by simp [pathLeg, Nat.mod_eq_of_lt (show 1 < m by omega)])
  have hmL : pathLeg m (m - 1) = 0 := Fin.ext (by simp [pathLeg, show m - 1 + 1 = m by omega])
  have hn0 : pathLeg n 0 = 1 := Fin.ext (by simp [pathLeg, Nat.mod_eq_of_lt (show 1 < n by omega)])
  have hnL : pathLeg n (n - 1) = 0 := Fin.ext (by simp [pathLeg, show n - 1 + 1 = n by omega])
  rw [hm0, hmL, hn0, hnL]; unfold figure8Inc cycleInc; ext l
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Function.Embedding.coeFn_mk, zero_add]
  exact ⟨by rintro (⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl | rfl, rfl⟩) <;> tauto,
         by rintro ((rfl | rfl) | (rfl | rfl)); exact Or.inl ⟨1, Or.inr rfl, rfl⟩; exact Or.inl ⟨0, Or.inl rfl, rfl⟩;
            exact Or.inr ⟨1, Or.inr rfl, rfl⟩; exact Or.inr ⟨0, Or.inl rfl, rfl⟩⟩

/-- Specification of a joint hub-cut hole `([a₁, b₁), [a₂, b₂))` on `C_m ∨ C_n`. -/
structure HubHole (m n : ℕ) where
  a₁ : ℕ
  b₁ : ℕ
  a₂ : ℕ
  b₂ : ℕ
  ha₁b₁ : a₁ < b₁
  hb₁ : b₁ ≤ m - 1
  ha₂b₂ : a₂ < b₂
  hb₂ : b₂ ≤ n - 1
deriving DecidableEq

/-- Whole exterior scope of lobe 1 on `C_m ∨ C_n`. -/
def extScope₁ (m n : ℕ) [NeZero m] [NeZero n] : Finset (Fig8Site m n) :=
  ((List.range (m - 1)).map (extSite₁ m n)).toFinset

/-- Whole exterior scope of lobe 2 on `C_m ∨ C_n`. -/
def extScope₂ (m n : ℕ) [NeZero m] [NeZero n] : Finset (Fig8Site m n) :=
  ((List.range (n - 1)).map (extSite₂ m n)).toFinset

/-- Open boundary legs of the lobe-1 exterior path. -/
def extBdry₁ (m n : ℕ) [NeZero m] [NeZero n] : Finset (Fig8Leg m n) :=
  {Sum.inl (pathLeg m 0), Sum.inl (pathLeg m (m - 1))}

/-- Open boundary legs of the lobe-2 exterior path. -/
def extBdry₂ (m n : ℕ) [NeZero m] [NeZero n] : Finset (Fig8Leg m n) :=
  {Sum.inr (pathLeg n 0), Sum.inr (pathLeg n (n - 1))}

/-- Site list of a joint hub-cut premise `h : HubHole m n`. -/
def HubHole.siteList {m n : ℕ} [NeZero m] [NeZero n] (h : HubHole m n) : List (Fig8Site m n) :=
  none ::
    (((List.range h.a₁).map (extSite₁ m n) ++
      (List.range (m - 1 - h.b₁)).map (fun t => extSite₁ m n (h.b₁ + t))) ++
     ((List.range h.a₂).map (extSite₂ m n) ++
      (List.range (n - 1 - h.b₂)).map (fun t => extSite₂ m n (h.b₂ + t))))

/-- Site scope of a joint hub-cut premise `h : HubHole m n`. -/
def HubHole.scope {m n : ℕ} [NeZero m] [NeZero n] (h : HubHole m n) : Finset (Fig8Site m n) :=
  h.siteList.toFinset

/-- Four-leg open boundary `{ℓ₁(a₁), ℓ₁(b₁), ℓ₂(a₂), ℓ₂(b₂)}` of a joint hub-cut premise `h`. -/
def HubHole.bdry {m n : ℕ} [NeZero m] [NeZero n] (h : HubHole m n) : Finset (Fig8Leg m n) :=
  {Sum.inl (pathLeg m h.a₁), Sum.inl (pathLeg m h.b₁)} ∪
  {Sum.inr (pathLeg n h.a₂), Sum.inr (pathLeg n h.b₂)}

/-- Premise family on `figure8Inc m n`: both whole exterior paths plus all joint cuts `h ∈ holes`. -/
def wedgeHolePrem (m n : ℕ) [NeZero m] [NeZero n] (holes : Finset (HubHole m n)) :
    Finset (Finset (Fig8Site m n) × Finset (Fig8Leg m n)) :=
  insert (extScope₁ m n, extBdry₁ m n)
    (insert (extScope₂ m n, extBdry₂ m n) (holes.image fun h => (h.scope, h.bdry)))

/-- State of the doubled-path anchored wedge: hub bit plus independent prefix/suffix copy bits. -/
structure DoubledWedgeState (m n : ℕ) where
  hub : Bool
  lp : Fin (m - 1) → Bool
  ls : Fin (m - 1) → Bool
  rp : Fin (n - 1) → Bool
  rs : Fin (n - 1) → Bool

/-- Monochromatic doubled-wedge state with every occurrence colored `b`. -/
def DoubledWedgeState.const {m n : ℕ} (b : Bool) : DoubledWedgeState m n :=
  ⟨b, fun _ => b, fun _ => b, fun _ => b, fun _ => b⟩

/-- Elementary rewrite steps of the doubled-path anchored wedge calculus. -/
inductive DoubledWedgeStep (m n : ℕ) where
  | anchorLP | anchorLS | anchorRP | anchorRS | jointHole (h : HubHole m n)

/-- Precondition for a `DoubledWedgeStep` to fire at state `s`. -/
def DoubledWedgeStep.CanFire {m n : ℕ} (holes : Finset (HubHole m n)) :
    DoubledWedgeStep m n → DoubledWedgeState m n → Prop
  | .anchorLP, s => ∃ b : Bool, ∀ j, s.lp j = b
  | .anchorLS, s => ∃ b : Bool, ∀ j, s.ls j = b
  | .anchorRP, s => ∃ b : Bool, ∀ j, s.rp j = b
  | .anchorRS, s => ∃ b : Bool, ∀ j, s.rs j = b
  | .jointHole h, s =>
      h ∈ holes ∧
      (∀ j : Fin (m - 1), j.val < h.a₁ → s.lp j = s.hub) ∧
      (∀ j : Fin (m - 1), h.b₁ ≤ j.val → s.ls j = s.hub) ∧
      (∀ j : Fin (n - 1), j.val < h.a₂ → s.rp j = s.hub) ∧
      (∀ j : Fin (n - 1), h.b₂ ≤ j.val → s.rs j = s.hub)

/-- Deterministic state update produced by firing a `DoubledWedgeStep`. -/
def DoubledWedgeStep.apply {m n : ℕ} :
    DoubledWedgeStep m n → DoubledWedgeState m n → DoubledWedgeState m n
  | .anchorLP, s => { s with lp := fun j => !s.lp j }
  | .anchorLS, s => { s with ls := fun j => !s.ls j }
  | .anchorRP, s => { s with rp := fun j => !s.rp j }
  | .anchorRS, s => { s with rs := fun j => !s.rs j }
  | .jointHole h, s =>
      { hub := !s.hub
        lp := fun j => if j.val < h.a₁ then !s.hub else s.lp j
        ls := fun j => if h.b₁ ≤ j.val then !s.hub else s.ls j
        rp := fun j => if j.val < h.a₂ then !s.hub else s.rp j
        rs := fun j => if h.b₂ ≤ j.val then !s.hub else s.rs j }

/-- Validity of a single step `s₁ ↦ s₂`. -/
def DoubledWedgeStep.Valid {m n : ℕ} (holes : Finset (HubHole m n))
    (step : DoubledWedgeStep m n) (s₁ s₂ : DoubledWedgeState m n) : Prop :=
  step.CanFire holes s₁ ∧ s₂ = step.apply s₁

/-- Validity of a finite step trace taking `s₁` to `s₂`. -/
def DoubledWedgeTrace.Valid {m n : ℕ} (holes : Finset (HubHole m n)) :
    List (DoubledWedgeStep m n) → DoubledWedgeState m n → DoubledWedgeState m n → Prop
  | [], s₁, s₂ => s₁ = s₂
  | step :: rest, s₁, s₂ => step.CanFire holes s₁ ∧ DoubledWedgeTrace.Valid holes rest (step.apply s₁) s₂

/-- Closed scalar `TNExpr` for a doubled-path anchored wedge state `s`. -/
def doubledStateExpr {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (s : DoubledWedgeState m n) : TNExpr (figure8Inc m n) ∅ :=
  .cast (by rw [figure8Inc_none_eq hm hn]; ext l; simp [lobePath₁, lobePath₂])
    (.sumOut (figure8Inc m n none)
      (.mul (.factor none s.hub)
        (.mul ((lobePath₁ (n := n) hm).doubled s.lp s.ls)
              ((lobePath₂ (m := m) hn).doubled s.rp s.rs))))

private lemma extSite₁_ne_none {m n : ℕ} [NeZero m] [NeZero n] {j : ℕ} (hj : j < m - 1) :
    extSite₁ m n j ≠ none := by
  unfold extSite₁; simp only [show j + 1 < m by omega, ↓reduceDIte]; intro h; cases h

private lemma extSite₂_ne_none {m n : ℕ} [NeZero m] [NeZero n] {j : ℕ} (hj : j < n - 1) :
    extSite₂ m n j ≠ none := by
  unfold extSite₂; simp only [show j + 1 < n by omega, ↓reduceDIte]; intro h; cases h

private lemma extSite₁_ne_extSite₂ {m n : ℕ} [NeZero m] [NeZero n] {i j : ℕ}
    (hi : i < m - 1) (hj : j < n - 1) : extSite₁ m n i ≠ extSite₂ m n j := by
  unfold extSite₁ extSite₂
  simp only [show i + 1 < m by omega, show j + 1 < n by omega, ↓reduceDIte]; intro h; cases h

private lemma lobe1_disj_lobe2 {m n : ℕ} [NeZero m] [NeZero n] {S₁ S₂ : Finset (Fig8Leg m n)}
    (h1 : ∀ l ∈ S₁, ∃ x, l = Sum.inl x) (h2 : ∀ l ∈ S₂, ∃ y, l = Sum.inr y) : Disjoint S₁ S₂ := by
  rw [Finset.disjoint_left]; intro l hl1 hl2
  rcases h1 l hl1 with ⟨_, hx⟩; rcases h2 l hl2 with ⟨_, hy⟩; rw [hx] at hy; cases hy

private lemma lobe1_siteList_inl {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    {i len : ℕ} (hlen : i + len ≤ m - 1) :
    ∀ l ∈ ((lobePath₁ (n := n) hm).siteList i len).toFinset.biUnion (figure8Inc m n), ∃ x, l = Sum.inl x := by
  intro l hl; rcases Finset.mem_biUnion.mp hl with ⟨_, he, hl⟩
  rcases ((lobePath₁ (n := n) hm).mem_siteList_iff _).mp (List.mem_toFinset.mp he) with ⟨t, ht, rfl⟩
  rw [(lobePath₁ (n := n) hm).site_inc (by omega), Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩

private lemma lobe2_siteList_inr {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {i len : ℕ} (hlen : i + len ≤ n - 1) :
    ∀ l ∈ ((lobePath₂ (m := m) hn).siteList i len).toFinset.biUnion (figure8Inc m n), ∃ y, l = Sum.inr y := by
  intro l hl; rcases Finset.mem_biUnion.mp hl with ⟨_, he, hl⟩
  rcases ((lobePath₂ (m := m) hn).mem_siteList_iff _).mp (List.mem_toFinset.mp he) with ⟨t, ht, rfl⟩
  rw [(lobePath₂ (m := m) hn).site_inc (by omega), Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩

private lemma disj_sdiff_union_eq {L : Type} [DecidableEq L] {S₁ S₂ W₁ W₂ : Finset L}
    (h12 : Disjoint S₁ W₂) (h21 : Disjoint S₂ W₁) :
    (S₁ ∪ S₂) \ (W₁ ∪ W₂) = (S₁ \ W₁) ∪ (S₂ \ W₂) := by
  ext l; simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1 | h2, hnot⟩
    · exact Or.inl ⟨h1, fun hw1 => hnot (Or.inl hw1)⟩
    · exact Or.inr ⟨h2, fun hw2 => hnot (Or.inr hw2)⟩
  · rintro (⟨h1, hnw1⟩ | ⟨h2, hnw2⟩)
    · exact ⟨Or.inl h1, by rintro (hw1 | hw2); exact hnw1 hw1; exact Finset.disjoint_left.mp h12 h1 hw2⟩
    · exact ⟨Or.inr h2, by rintro (hw1 | hw2); exact Finset.disjoint_left.mp h21 h2 hw1; exact hnw2 hw2⟩

private lemma prem_ext₁ {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (holes : Finset (HubHole m n)) :
    (((lobePath₁ (n := n) hm).siteList 0 (m - 1)).toFinset,
      {(lobePath₁ (n := n) hm).leg 0, (lobePath₁ (n := n) hm).leg (m - 1)}) ∈ wedgeHolePrem m n holes := by
  have hS : ((lobePath₁ (n := n) hm).siteList 0 (m - 1)).toFinset = extScope₁ m n := by
    simp [lobePath₁, LobePath.siteList, extScope₁]
  rw [hS]; exact Finset.mem_insert_self _ _

private lemma prem_ext₂ {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n) (holes : Finset (HubHole m n)) :
    (((lobePath₂ (m := m) hn).siteList 0 (n - 1)).toFinset,
      {(lobePath₂ (m := m) hn).leg 0, (lobePath₂ (m := m) hn).leg (n - 1)}) ∈ wedgeHolePrem m n holes := by
  have hS : ((lobePath₂ (m := m) hn).siteList 0 (n - 1)).toFinset = extScope₂ m n := by
    simp [lobePath₂, LobePath.siteList, extScope₂]
  rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- **Headline Theorem 1a (`doubledMonoClose`):**
Both monochromatic endpoints (`b = false` and `b = true`) of the doubled-path closed contraction
compile directly to `fullExpr (figure8Inc m n) b` in pure fixed-leg `GenInvTNEq`. -/
theorem doubledMonoClose {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (holes : Finset (HubHole m n)) (b : Bool) :
    GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
      (doubledStateExpr hm hn (.const b)) (fullExpr (figure8Inc m n) b) := by
  let L₁ := lobePath₁ (n := n) hm; let L₂ := lobePath₂ (m := m) hn
  have hCol₁ := (L₁.doubled_mono_collapse (prem_ext₁ hm holes) b).trans
    (L₁.seg_const_eq_listProd b (i := 0) (j := m - 1) (by omega) le_rfl)
  have hCol₂ := (L₂.doubled_mono_collapse (prem_ext₂ hn holes) b).trans
    (L₂.seg_const_eq_listProd b (i := 0) (j := n - 1) (by omega) le_rfl)
  set S₁ := (L₁.siteList 0 (m - 1)).toFinset.biUnion (figure8Inc m n)
  set S₂ := (L₂.siteList 0 (n - 1)).toFinset.biUnion (figure8Inc m n)
  set W₁ := S₁ \ {L₁.leg 0, L₁.leg (m - 1)}; set W₂ := S₂ \ {L₂.leg 0, L₂.leg (n - 1)}
  have hSub1 : ({L₁.leg 0, L₁.leg (m - 1)} : Finset _) ⊆ S₁ := by
    simpa [LobePath.optSegLegs, show 0 < m - 1 by omega] using L₁.optSegLegs_sub (Nat.zero_le (m - 1)) le_rfl
  have hSub2 : ({L₂.leg 0, L₂.leg (n - 1)} : Finset _) ⊆ S₂ := by
    simpa [LobePath.optSegLegs, show 0 < n - 1 by omega] using L₂.optSegLegs_sub (Nat.zero_le (n - 1)) le_rfl
  have hDisjS : Disjoint S₁ S₂ :=
    lobe1_disj_lobe2 (lobe1_siteList_inl hm (by omega)) (lobe2_siteList_inr hn (by omega))
  have hDisjHub : Disjoint (figure8Inc m n none) (W₁ ∪ W₂) := by
    rw [figure8Inc_none_eq hm hn, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨Finset.disjoint_sdiff, lobe1_disj_lobe2 (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩)
      (fun l hl => lobe2_siteList_inr hn (by omega) l (Finset.sdiff_subset hl))⟩,
      ⟨(lobe1_disj_lobe2 (fun l hl => lobe1_siteList_inl hm (by omega) l (Finset.sdiff_subset hl))
        (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩)).symm, Finset.disjoint_sdiff⟩⟩
  set allList : List (Fig8Site m n) := none :: (L₁.siteList 0 (m - 1) ++ L₂.siteList 0 (n - 1))
  have hAllNodup : allList.Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun hm' => ?_, L₁.siteList_nodup (by omega), L₂.siteList_nodup (by omega), fun e₁ h₁ e₂ h₂ hEq => ?_⟩
    · rcases List.mem_append.mp hm' with h1 | h2
      · rcases (L₁.mem_siteList_iff _).mp h1 with ⟨t, ht, hEq⟩; exact extSite₁_ne_none (by omega) hEq
      · rcases (L₂.mem_siteList_iff _).mp h2 with ⟨t, ht, hEq⟩; exact extSite₂_ne_none (by omega) hEq
    · rcases (L₁.mem_siteList_iff _).mp h₁ with ⟨t₁, ht₁, rfl⟩
      rcases (L₂.mem_siteList_iff _).mp h₂ with ⟨t₂, ht₂, rfl⟩; exact extSite₁_ne_extSite₂ (by omega) (by omega) hEq
  have hAllSet : allList.toFinset = Finset.univ := by
    ext e; simp only [Finset.mem_univ, iff_true, allList, List.toFinset_cons, Finset.mem_insert,
      List.toFinset_append, Finset.mem_union, List.mem_toFinset]
    cases e with
    | none => exact Or.inl rfl
    | some s =>
      right; cases s with
      | inl i =>
        left; rw [L₁.mem_siteList_iff]; have hi0 : 0 < i.val.val := Nat.pos_of_ne_zero fun h0 => i.2 (Fin.ext h0)
        refine ⟨i.val.val - 1, by omega, ?_⟩
        dsimp only [L₁, lobePath₁, extSite₁]; simp only [show 0 + (i.val.val - 1) + 1 < m by omega, ↓reduceDIte]
        congr 2; apply Subtype.ext; apply Fin.ext; dsimp; omega
      | inr j =>
        right; rw [L₂.mem_siteList_iff]; have hj0 : 0 < j.val.val := Nat.pos_of_ne_zero fun h0 => j.2 (Fin.ext h0)
        refine ⟨j.val.val - 1, by omega, ?_⟩
        dsimp only [L₂, lobePath₂, extSite₂]; simp only [show 0 + (j.val.val - 1) + 1 < n by omega, ↓reduceDIte]
        congr 2; apply Subtype.ext; apply Fin.ext; dsimp; omega
  have hMergeLobes := ((GenInvTNEq.mul_congr hCol₁ hCol₂).trans (mul_cast_both _ _ _ _)).trans
    ((sumOut_mul_sumOut (Prem := wedgeHolePrem m n holes)
      (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjS))
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjS.symm)
      (by rw [Finset.sdiff_sdiff_eq_self hSub1, Finset.sdiff_sdiff_eq_self hSub2])
      (by rw [disj_sdiff_union_eq (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjS)
              (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjS.symm),
            Finset.sdiff_sdiff_eq_self hSub1, Finset.sdiff_sdiff_eq_self hSub2])
      _ _).trans
      (sumOut_cast_congr _ _ (GenInvTNEq.cast_move_right _
        (listProdExpr_append (Prem := wedgeHolePrem m n holes) b (L₁.siteList 0 (m - 1)) (L₂.siteList 0 (n - 1))).symm)))
  have hWAll : (W₁ ∪ W₂) ∪ figure8Inc m n none =
      (Finset.univ : Finset (Fig8Site m n)).biUnion (figure8Inc m n) \ ∅ := by
    rw [Finset.sdiff_empty, ← hAllSet]
    ext l; simp only [W₁, W₂, S₁, S₂, allList, List.toFinset_cons, Finset.biUnion_insert,
      List.toFinset_append, Finset.union_biUnion, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((⟨h1, _⟩ | ⟨h2, _⟩) | h0)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl h0
    · rintro (h0 | h1 | h2)
      · exact Or.inr h0
      · by_cases he : l ∈ ({L₁.leg 0, L₁.leg (m - 1)} : Finset _)
        · exact Or.inr (by rw [figure8Inc_none_eq hm hn]; exact Finset.mem_union_left _ he)
        · exact Or.inl (Or.inl ⟨h1, he⟩)
      · by_cases he : l ∈ ({L₂.leg 0, L₂.leg (n - 1)} : Finset _)
        · exact Or.inr (by rw [figure8Inc_none_eq hm hn]; exact Finset.mem_union_right _ he)
        · exact Or.inl (Or.inr ⟨h2, he⟩)
  have hStep3 : GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
      (.mul (.factor none b) (listProdExpr (figure8Inc m n) b (L₁.siteList 0 (m - 1) ++ L₂.siteList 0 (n - 1))))
      (.cast (by rw [← hAllSet]; ext v; simp [allList, Finset.mem_biUnion])
        (finsetProdExpr (figure8Inc m n) Finset.univ b)) := by
    have hFin := GenInvTNEq.finsetProdExpr_eq_listProd (inc := figure8Inc m n)
      (Prem := wedgeHolePrem m n holes) Finset.univ b allList hAllNodup hAllSet
    have hCons : GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
        (.mul (.factor none b) (listProdExpr (figure8Inc m n) b (L₁.siteList 0 (m - 1) ++ L₂.siteList 0 (n - 1))))
        (.cast (by ext v; simp [allList, Finset.mem_biUnion]) (listProdExpr (figure8Inc m n) b allList)) := by
      dsimp only [allList, listProdExpr]; exact (GenInvTNEq.cast_inv _ _).symm
    exact hCons.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ hFin.symm)).trans (.cast_cast _ _ _))
  unfold doubledStateExpr DoubledWedgeState.const fullExpr subExpr
  exact (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr (.refl _) hMergeLobes).trans (.mul_cast_right _ _ _))).trans
    ((sumOut_cast_congr _ _ (mul_sumOut_left (W₁ ∪ W₂) hDisjHub (.factor none b) _)).trans
      (((GenInvTNEq.cast_congr _ (.sumOut_sumOut (W₁ ∪ W₂) (figure8Inc m n none) _)).trans (.cast_cast _ _ _)).trans
        ((sumOut_cast_congr _ _ hStep3).trans (sumOut_cast_set hWAll _ _ _))))

/-- **Headline Theorem 1b (`doubled_anchorStep_genInvTNEq`):**
Every valid full-copy anchor flip (`anchorLP`, `anchorLS`, `anchorRP`, `anchorRS`) compiles directly
into pure fixed-leg `GenInvTNEq`. -/
theorem doubled_anchorStep_genInvTNEq {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (holes : Finset (HubHole m n)) {step : DoubledWedgeStep m n}
    (hAnchor : step = .anchorLP ∨ step = .anchorLS ∨ step = .anchorRP ∨ step = .anchorRS)
    {s : DoubledWedgeState m n} (hFire : step.CanFire holes s) :
    GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
      (doubledStateExpr hm hn s) (doubledStateExpr hm hn (step.apply s)) := by
  let L₁ := lobePath₁ (n := n) hm; let L₂ := lobePath₂ (m := m) hn
  rcases hAnchor with rfl | rfl | rfl | rfl <;> rcases hFire with ⟨b, hb⟩ <;>
    dsimp only [doubledStateExpr, DoubledWedgeStep.apply, LobePath.doubled]
  · exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr
      (genInvPair_congr _ _ _ _ ((L₁.seg_congr (by omega) le_rfl fun t _ _ => hb t).trans
        ((L₁.full_flip (prem_ext₁ hm holes) b).trans (L₁.seg_congr (by omega) le_rfl fun t _ _ => by rw [hb t])))
        (.refl _) (.refl _)) (.refl _))))
  · exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr
      (genInvPair_congr _ _ _ _ (.refl _) (.refl _) ((L₁.seg_congr (by omega) le_rfl fun t _ _ => hb t).trans
        ((L₁.full_flip (prem_ext₁ hm holes) b).trans (L₁.seg_congr (by omega) le_rfl fun t _ _ => by rw [hb t]))))
      (.refl _))))
  · exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
      (genInvPair_congr _ _ _ _ ((L₂.seg_congr (by omega) le_rfl fun t _ _ => hb t).trans
        ((L₂.full_flip (prem_ext₂ hn holes) b).trans (L₂.seg_congr (by omega) le_rfl fun t _ _ => by rw [hb t])))
        (.refl _) (.refl _)))))
  · exact .cast_congr _ (.sumOut_congr _ (.mul_congr (.refl _) (.mul_congr (.refl _)
      (genInvPair_congr _ _ _ _ (.refl _) (.refl _) ((L₂.seg_congr (by omega) le_rfl fun t _ _ => hb t).trans
        ((L₂.full_flip (prem_ext₂ hn holes) b).trans (L₂.seg_congr (by omega) le_rfl fun t _ _ => by rw [hb t])))))))

private lemma hubHole_bdry_sub {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (h : HubHole m n) : h.bdry ⊆ h.scope.biUnion (figure8Inc m n) := by
  let L₁ := lobePath₁ (n := n) hm; let L₂ := lobePath₂ (m := m) hn
  have hSiteEq : h.siteList = none :: (L₁.holeSites h.a₁ h.b₁ ++ L₂.holeSites h.a₂ h.b₂) := by
    simp [HubHole.siteList, LobePath.holeSites, LobePath.siteList, L₁, L₂, lobePath₁, lobePath₂]
  intro l hl
  rw [HubHole.scope, hSiteEq, List.toFinset_cons, Finset.biUnion_insert, List.toFinset_append,
    Finset.union_biUnion, LobePath.holeSites, List.toFinset_append, Finset.union_biUnion,
    LobePath.holeSites, List.toFinset_append, Finset.union_biUnion]
  simp only [HubHole.bdry, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
  simp only [Finset.mem_union]
  rcases hl with (rfl | rfl) | (rfl | rfl)
  · by_cases ha : 0 < h.a₁
    · have hSub : L₁.optSegLegs 0 h.a₁ ⊆ (L₁.siteList 0 h.a₁).toFinset.biUnion (figure8Inc m n) := by
        simpa only [Nat.sub_zero] using L₁.optSegLegs_sub (Nat.zero_le h.a₁) (by have := h.ha₁b₁; have := h.hb₁; omega)
      exact Or.inr (Or.inl (Or.inl (hSub (by simp [LobePath.optSegLegs, ha, L₁, lobePath₁]))))
    · exact Or.inl (by rw [show h.a₁ = 0 by omega, figure8Inc_none_eq hm hn]; simp)
  · by_cases hb : h.b₁ < m - 1
    · exact Or.inr (Or.inl (Or.inr (L₁.optSegLegs_sub h.hb₁ le_rfl (by simp [LobePath.optSegLegs, hb, L₁, lobePath₁]))))
    · exact Or.inl (by rw [show h.b₁ = m - 1 by have := h.hb₁; omega, figure8Inc_none_eq hm hn]; simp)
  · by_cases ha : 0 < h.a₂
    · have hSub : L₂.optSegLegs 0 h.a₂ ⊆ (L₂.siteList 0 h.a₂).toFinset.biUnion (figure8Inc m n) := by
        simpa only [Nat.sub_zero] using L₂.optSegLegs_sub (Nat.zero_le h.a₂) (by have := h.ha₂b₂; have := h.hb₂; omega)
      exact Or.inr (Or.inr (Or.inl (hSub (by simp [LobePath.optSegLegs, ha, L₂, lobePath₂]))))
    · exact Or.inl (by rw [show h.a₂ = 0 by omega, figure8Inc_none_eq hm hn]; simp)
  · by_cases hb : h.b₂ < n - 1
    · exact Or.inr (Or.inr (Or.inr (L₂.optSegLegs_sub h.hb₂ le_rfl (by simp [LobePath.optSegLegs, hb, L₂, lobePath₂]))))
    · exact Or.inl (by rw [show h.b₂ = n - 1 by have := h.hb₂; omega, figure8Inc_none_eq hm hn]; simp)

private lemma doubled_eq_holeFactored {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (holes : Finset (HubHole m n)) (h : HubHole m n) (s : DoubledWedgeState m n)
    (hlp : ∀ j : Fin (m - 1), j.val < h.a₁ → s.lp j = s.hub)
    (hls : ∀ j : Fin (m - 1), h.b₁ ≤ j.val → s.ls j = s.hub)
    (hrp : ∀ j : Fin (n - 1), j.val < h.a₂ → s.rp j = s.hub)
    (hrs : ∀ j : Fin (n - 1), h.b₂ ≤ j.val → s.rs j = s.hub) :
    GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes) (doubledStateExpr hm hn s)
      (.cast (by ext l; simp [HubHole.bdry, lobePath₁, lobePath₂])
        (.sumOut h.bdry
          (.mul (subExpr (figure8Inc m n) h.scope h.bdry (hubHole_bdry_sub hm hn h) s.hub)
            (.mul ((lobePath₁ (n := n) hm).holeCtx s.lp s.ls h.a₁ h.b₁ h.ha₁b₁ h.hb₁)
                  ((lobePath₂ (m := m) hn).holeCtx s.rp s.rs h.a₂ h.b₂ h.ha₂b₂ h.hb₂))))) := by
  let L₁ := lobePath₁ (n := n) hm; let L₂ := lobePath₂ (m := m) hn; let col := s.hub
  set W₁ := L₁.holeWrapW h.a₁ h.b₁; set W₂ := L₂.holeWrapW h.a₂ h.b₂
  set Whub := figure8Inc m n none; set Wtot := (W₁ ∪ W₂) ∪ Whub; set Wint := Wtot \ h.bdry
  set O₁ := L₁.optSegLegs 0 h.a₁ ∪ L₁.optSegLegs h.b₁ (m - 1)
  set O₂ := L₂.optSegLegs 0 h.a₂ ∪ L₂.optSegLegs h.b₂ (n - 1)
  set B₁ := (L₁.holeSites h.a₁ h.b₁).toFinset.biUnion (figure8Inc m n)
  set B₂ := (L₂.holeSites h.a₂ h.b₂).toFinset.biUnion (figure8Inc m n)
  have hO₁_sub : O₁ ⊆ B₁ := by
    dsimp only [B₁, LobePath.holeSites]; rw [List.toFinset_append, Finset.union_biUnion]
    have hP1 : L₁.optSegLegs 0 h.a₁ ⊆ (L₁.siteList 0 h.a₁).toFinset.biUnion (figure8Inc m n) := by
      simpa only [Nat.sub_zero] using L₁.optSegLegs_sub (Nat.zero_le h.a₁) (by have := h.ha₁b₁; have := h.hb₁; omega)
    exact Finset.union_subset_union hP1 (L₁.optSegLegs_sub h.hb₁ le_rfl)
  have hO₂_sub : O₂ ⊆ B₂ := by
    dsimp only [B₂, LobePath.holeSites]; rw [List.toFinset_append, Finset.union_biUnion]
    have hP2 : L₂.optSegLegs 0 h.a₂ ⊆ (L₂.siteList 0 h.a₂).toFinset.biUnion (figure8Inc m n) := by
      simpa only [Nat.sub_zero] using L₂.optSegLegs_sub (Nat.zero_le h.a₂) (by have := h.ha₂b₂; have := h.hb₂; omega)
    exact Finset.union_subset_union hP2 (L₂.optSegLegs_sub h.hb₂ le_rfl)
  have hB₁_inl : ∀ l ∈ B₁, ∃ x, l = Sum.inl x := by
    intro l hl; dsimp only [B₁, LobePath.holeSites] at hl
    rw [List.toFinset_append, Finset.union_biUnion, Finset.mem_union] at hl
    rcases hl with hl | hl
    · exact lobe1_siteList_inl hm (by have := h.ha₁b₁; have := h.hb₁; omega) l hl
    · exact lobe1_siteList_inl hm (by have := h.hb₁; omega) l hl
  have hB₂_inr : ∀ l ∈ B₂, ∃ y, l = Sum.inr y := by
    intro l hl; dsimp only [B₂, LobePath.holeSites] at hl
    rw [List.toFinset_append, Finset.union_biUnion, Finset.mem_union] at hl
    rcases hl with hl | hl
    · exact lobe2_siteList_inr hn (by have := h.ha₂b₂; have := h.hb₂; omega) l hl
    · exact lobe2_siteList_inr hn (by have := h.hb₂; omega) l hl
  have hW₁_inl : ∀ l ∈ W₁, ∃ x, l = Sum.inl x := by
    intro l hl; simp only [W₁, LobePath.holeWrapW, Finset.mem_union] at hl
    rcases hl with hl | hl <;> split_ifs at hl <;> simp at hl <;> exact ⟨_, hl⟩
  have hW₂_inr : ∀ l ∈ W₂, ∃ y, l = Sum.inr y := by
    intro l hl; simp only [W₂, LobePath.holeWrapW, Finset.mem_union] at hl
    rcases hl with hl | hl <;> split_ifs at hl <;> simp at hl <;> exact ⟨_, hl⟩
  have hS₁_inl : ∀ l ∈ O₁ ∪ {L₁.leg h.a₁, L₁.leg h.b₁}, ∃ x, l = Sum.inl x := by
    intro l hl; rcases Finset.mem_union.mp hl with hl | hl
    · exact hB₁_inl l (hO₁_sub hl)
    · simp at hl; rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩
  have hS₂_inr : ∀ l ∈ O₂ ∪ {L₂.leg h.a₂, L₂.leg h.b₂}, ∃ y, l = Sum.inr y := by
    intro l hl; rcases Finset.mem_union.mp hl with hl | hl
    · exact hB₂_inr l (hO₂_sub hl)
    · simp at hl; rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩
  have hDisjHubW : Disjoint Whub (W₁ ∪ W₂) := by
    rw [show Whub = _ from figure8Inc_none_eq hm hn, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨L₁.holeWrap_disj_endpoints h.ha₁b₁ h.hb₁,
      lobe1_disj_lobe2 (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩) hW₂_inr⟩,
      ⟨(lobe1_disj_lobe2 hW₁_inl (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩)).symm,
      L₂.holeWrap_disj_endpoints h.ha₂b₂ h.hb₂⟩⟩
  have hDisjHubI : Disjoint Whub ((B₁ \ O₁) ∪ (B₂ \ O₂)) := by
    rw [show Whub = _ from figure8Inc_none_eq hm hn, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨L₁.holeInt_disj_endpoints h.ha₁b₁ h.hb₁,
      lobe1_disj_lobe2 (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩)
        (fun l hl => hB₂_inr l (Finset.sdiff_subset hl))⟩,
      ⟨(lobe1_disj_lobe2 (fun l hl => hB₁_inl l (Finset.sdiff_subset hl))
        (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> exact ⟨_, rfl⟩)).symm,
      L₂.holeInt_disj_endpoints h.ha₂b₂ h.hb₂⟩⟩
  have hBdrySub : h.bdry ⊆ Wtot := by
    intro l hl; simp only [HubHole.bdry, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [Wtot, W₁, W₂, Whub, LobePath.holeWrapW, figure8Inc_none_eq hm hn, Finset.mem_union]
    rcases hl with (rfl | rfl) | (rfl | rfl)
    · by_cases ha : 0 < h.a₁
      · exact Or.inl (Or.inl (Or.inl (by simp [ha, L₁, lobePath₁])))
      · exact Or.inr (Or.inl (by simp [show h.a₁ = 0 by omega]))
    · by_cases hb : h.b₁ < m - 1
      · exact Or.inl (Or.inl (Or.inr (by simp [hb, L₁, lobePath₁])))
      · exact Or.inr (Or.inl (by simp [show h.b₁ = m - 1 by have := h.hb₁; omega]))
    · by_cases ha : 0 < h.a₂
      · exact Or.inl (Or.inr (Or.inl (by simp [ha, L₂, lobePath₂])))
      · exact Or.inr (Or.inr (by simp [show h.a₂ = 0 by omega]))
    · by_cases hb : h.b₂ < n - 1
      · exact Or.inl (Or.inr (Or.inr (by simp [hb, L₂, lobePath₂])))
      · exact Or.inr (Or.inr (by simp [show h.b₂ = n - 1 by have := h.hb₂; omega]))
  have hCoreUnionEq : Whub ∪ (O₁ ∪ O₂) = Wtot := by
    have hE1 := L₁.endpoints_union_optSegLegs h.ha₁b₁ h.hb₁
    have hE2 := L₂.endpoints_union_optSegLegs h.ha₂b₂ h.hb₂
    have hWh : Whub = ({L₁.leg 0, L₁.leg (m - 1)} : Finset _) ∪ {L₂.leg 0, L₂.leg (n - 1)} :=
      figure8Inc_none_eq hm hn
    calc Whub ∪ (O₁ ∪ O₂)
        = (({L₁.leg 0, L₁.leg (m - 1)} : Finset _) ∪ O₁) ∪ (({L₂.leg 0, L₂.leg (n - 1)} : Finset _) ∪ O₂) := by
          rw [hWh]; ext l; simp only [Finset.mem_union]; tauto
      _ = (W₁ ∪ {L₁.leg 0, L₁.leg (m - 1)}) ∪ (W₂ ∪ {L₂.leg 0, L₂.leg (n - 1)}) := by rw [hE1, hE2]
      _ = Wtot := by rw [show Wtot = (W₁ ∪ W₂) ∪ Whub from rfl, hWh]; ext l; simp only [Finset.mem_union]; tauto
  have hCoreLegs : (Whub ∪ (O₁ ∪ O₂)) \ Wint = h.bdry := by
    rw [hCoreUnionEq]; exact Finset.sdiff_sdiff_eq_self hBdrySub
  -- Step 1: Factor `doubledStateExpr` into `sumOut h.bdry (core * (ctx₁ * ctx₂))`
  have hStep1 : GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes) (doubledStateExpr hm hn s)
      (.cast (by ext l; simp [HubHole.bdry, L₁, L₂, lobePath₁, lobePath₂])
        (.sumOut h.bdry
          (.mul (.cast hCoreLegs (.sumOut Wint (.mul (.factor none col)
              (.mul (L₁.holeCore col h.a₁ h.b₁ h.ha₁b₁ h.hb₁) (L₂.holeCore col h.a₂ h.b₂ h.ha₂b₂ h.hb₂)))))
            (.mul (L₁.holeCtx s.lp s.ls h.a₁ h.b₁ h.ha₁b₁ h.hb₁)
                  (L₂.holeCtx s.rp s.rs h.a₂ h.b₂ h.ha₂b₂ h.hb₂))))) := by
    unfold doubledStateExpr
    have hLobes := ((GenInvTNEq.mul_congr
      (L₁.doubled_eq_holeWrap h.ha₁b₁ h.hb₁ hlp hls) (L₂.doubled_eq_holeWrap h.ha₂b₂ h.hb₂ hrp hrs)).trans
      (mul_cast_both _ _ _ _)).trans
      (sumOut_mul_sumOut (Prem := wedgeHolePrem m n holes)
        (lobe1_disj_lobe2 (fun l hl => hS₁_inl l (Finset.sdiff_subset hl)) hW₂_inr)
        (lobe1_disj_lobe2 hW₁_inl hS₂_inr).symm
        (by rw [L₁.holeWrap_legs h.ha₁b₁ h.hb₁, L₂.holeWrap_legs h.ha₂b₂ h.hb₂])
        (by rw [disj_sdiff_union_eq (lobe1_disj_lobe2 hS₁_inl hW₂_inr) (lobe1_disj_lobe2 hW₁_inl hS₂_inr).symm,
              L₁.holeWrap_legs h.ha₁b₁ h.hb₁, L₂.holeWrap_legs h.ha₂b₂ h.hb₂]) _ _)
    have hDisjCtx : Disjoint ({L₁.leg h.a₁, L₁.leg h.b₁} ∪ {L₂.leg h.a₂, L₂.leg h.b₂}) Wint :=
      Finset.disjoint_sdiff
    refine (sumOut_cast_congr _ _ ((GenInvTNEq.mul_congr (.refl _) hLobes).trans (.mul_cast_right _ _ _))).trans ?_
    refine (sumOut_cast_congr _ _ (mul_sumOut_left (inc := figure8Inc m n) (W₁ ∪ W₂) hDisjHubW (.factor none col) _)).trans ?_
    refine ((GenInvTNEq.cast_congr _ (.sumOut_sumOut (W₁ ∪ W₂) Whub _)).trans (.cast_cast _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ (mul_interleave (.factor none col) _ _ _ _)).trans ?_
    have hEmp2 : ((Whub ∪ (O₁ ∪ O₂)) ∪ ({L₁.leg h.a₁, L₁.leg h.b₁} ∪ {L₂.leg h.a₂, L₂.leg h.b₂})) \ (Wint ∪ h.bdry) = ∅ := by
      rw [Finset.sdiff_union_of_subset hBdrySub, hCoreUnionEq]
      exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.union_subset le_rfl hBdrySub)
    refine (sumOut_cast_set (Finset.sdiff_union_of_subset hBdrySub).symm _ hEmp2 _).trans ?_
    refine ((GenInvTNEq.cast_congr _ (.sumOut_split Wint h.bdry _)).trans (.cast_cast _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ (GenInvTNEq.sumOut_mul_pull_right Wint hDisjCtx _ _)).trans ?_
    exact (sumOut_cast_congr _ _ (GenInvTNEq.mul_cast_left hCoreLegs _ _)).symm
  -- Step 2: Expand inner core to `subExpr (figure8Inc m n) h.scope h.bdry _ col`
  have hSiteEq : h.siteList = none :: (L₁.holeSites h.a₁ h.b₁ ++ L₂.holeSites h.a₂ h.b₂) := by
    simp [HubHole.siteList, LobePath.holeSites, LobePath.siteList, L₁, L₂, lobePath₁, lobePath₂]
  have hNodup : h.siteList.Nodup := by
    rw [hSiteEq, List.nodup_cons, List.nodup_append]
    refine ⟨fun hm' => ?_, L₁.holeSites_nodup h.ha₁b₁ h.hb₁, L₂.holeSites_nodup h.ha₂b₂ h.hb₂, fun e₁ h₁ e₂ h₂ hEq => ?_⟩
    · rcases List.mem_append.mp hm' with h1 | h2
      · rcases List.mem_append.mp h1 with hp | hs
        · rcases (L₁.mem_siteList_iff _).mp hp with ⟨_, _, hEq⟩; exact extSite₁_ne_none (by have := h.ha₁b₁; have := h.hb₁; omega) hEq
        · rcases (L₁.mem_siteList_iff _).mp hs with ⟨_, _, hEq⟩; exact extSite₁_ne_none (by have := h.hb₁; omega) hEq
      · rcases List.mem_append.mp h2 with hp | hs
        · rcases (L₂.mem_siteList_iff _).mp hp with ⟨_, _, hEq⟩; exact extSite₂_ne_none (by have := h.ha₂b₂; have := h.hb₂; omega) hEq
        · rcases (L₂.mem_siteList_iff _).mp hs with ⟨_, _, hEq⟩; exact extSite₂_ne_none (by have := h.hb₂; omega) hEq
    · have he1 : ∃ i < m - 1, extSite₁ m n i = e₁ := by
        rcases List.mem_append.mp h₁ with hp | hs
        · rcases (L₁.mem_siteList_iff _).mp hp with ⟨t, _, rfl⟩; exact ⟨0 + t, by have := h.ha₁b₁; have := h.hb₁; omega, rfl⟩
        · rcases (L₁.mem_siteList_iff _).mp hs with ⟨t, _, rfl⟩; exact ⟨h.b₁ + t, by have := h.hb₁; omega, rfl⟩
      have he2 : ∃ j < n - 1, extSite₂ m n j = e₂ := by
        rcases List.mem_append.mp h₂ with hp | hs
        · rcases (L₂.mem_siteList_iff _).mp hp with ⟨t, _, rfl⟩; exact ⟨0 + t, by have := h.ha₂b₂; have := h.hb₂; omega, rfl⟩
        · rcases (L₂.mem_siteList_iff _).mp hs with ⟨t, _, rfl⟩; exact ⟨h.b₂ + t, by have := h.hb₂; omega, rfl⟩
      rcases he1 with ⟨i, hi, rfl⟩; rcases he2 with ⟨j, hj, rfl⟩; exact extSite₁_ne_extSite₂ hi hj hEq
  have hDisjB : Disjoint B₁ B₂ := lobe1_disj_lobe2 hB₁_inl hB₂_inr
  have hWFinal : ((B₁ \ O₁) ∪ (B₂ \ O₂)) ∪ Wint = h.scope.biUnion (figure8Inc m n) \ h.bdry := by
    rw [HubHole.scope, hSiteEq, List.toFinset_cons, Finset.biUnion_insert, List.toFinset_append, Finset.union_biUnion]
    have hBdryDisjI : Disjoint h.bdry ((B₁ \ O₁) ∪ (B₂ \ O₂)) := by
      rw [Finset.disjoint_left]; intro x hx hI
      have hx' : x ∈ Whub ∪ (O₁ ∪ O₂) := by rw [hCoreUnionEq]; exact hBdrySub hx
      rcases Finset.mem_union.mp hx' with hwh | ho
      · exact Finset.disjoint_left.mp hDisjHubI hwh hI
      · rcases Finset.mem_union.mp ho with ho1 | ho2
        · rcases Finset.mem_union.mp hI with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2 ho1
          · exact Finset.disjoint_left.mp hDisjB (hO₁_sub ho1) (Finset.mem_sdiff.mp h2).1
        · rcases Finset.mem_union.mp hI with h1 | h2
          · exact Finset.disjoint_left.mp hDisjB (Finset.mem_sdiff.mp h1).1 (hO₂_sub ho2)
          · exact (Finset.mem_sdiff.mp h2).2 ho2
    ext l; simp only [Wint, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((⟨h1, hno1⟩ | ⟨h2, hno2⟩) | ⟨hwt, hnb⟩)
      · exact ⟨Or.inr (Or.inl h1), fun hb => Finset.disjoint_left.mp hBdryDisjI hb (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, hno1⟩))⟩
      · exact ⟨Or.inr (Or.inr h2), fun hb => Finset.disjoint_left.mp hBdryDisjI hb (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, hno2⟩))⟩
      · rw [← hCoreUnionEq, Finset.mem_union, Finset.mem_union] at hwt
        refine ⟨?_, hnb⟩
        rcases hwt with hwh | ho1 | ho2
        · exact Or.inl hwh
        · exact Or.inr (Or.inl (hO₁_sub ho1))
        · exact Or.inr (Or.inr (hO₂_sub ho2))
    · rintro ⟨hwh | h1 | h2, hnb⟩
      · exact Or.inr ⟨Finset.mem_union_right _ hwh, hnb⟩
      · by_cases ho1 : l ∈ O₁
        · exact Or.inr ⟨hCoreUnionEq ▸ Finset.mem_union_right _ (Finset.mem_union_left _ ho1), hnb⟩
        · exact Or.inl (Or.inl ⟨h1, ho1⟩)
      · by_cases ho2 : l ∈ O₂
        · exact Or.inr ⟨hCoreUnionEq ▸ Finset.mem_union_right _ (Finset.mem_union_right _ ho2), hnb⟩
        · exact Or.inl (Or.inr ⟨h2, ho2⟩)
  have mCores := ((GenInvTNEq.mul_congr (L₁.holeCore_eq_listProd col h.ha₁b₁ h.hb₁)
    (L₂.holeCore_eq_listProd col h.ha₂b₂ h.hb₂)).trans (mul_cast_both _ _ _ _)).trans
    ((sumOut_mul_sumOut (Prem := wedgeHolePrem m n holes)
      (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjB))
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjB.symm)
      (by rw [Finset.sdiff_sdiff_eq_self hO₁_sub, Finset.sdiff_sdiff_eq_self hO₂_sub])
      (by rw [disj_sdiff_union_eq (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjB)
              (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjB.symm),
            Finset.sdiff_sdiff_eq_self hO₁_sub, Finset.sdiff_sdiff_eq_self hO₂_sub]) _ _).trans
      (sumOut_cast_congr _ _ (GenInvTNEq.cast_move_right _
        (listProdExpr_append (Prem := wedgeHolePrem m n holes) col (L₁.holeSites h.a₁ h.b₁) (L₂.holeSites h.a₂ h.b₂)).symm)))
  have hProdList : GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
      (.mul (.factor none col) (listProdExpr (figure8Inc m n) col (L₁.holeSites h.a₁ h.b₁ ++ L₂.holeSites h.a₂ h.b₂)))
      (.cast (by rw [HubHole.scope, hSiteEq, List.toFinset_cons, Finset.biUnion_insert])
        (finsetProdExpr (figure8Inc m n) h.scope col)) := by
    have hFin := GenInvTNEq.finsetProdExpr_eq_listProd (inc := figure8Inc m n)
      (Prem := wedgeHolePrem m n holes) h.scope col h.siteList hNodup rfl
    have hCons : GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
        (.mul (.factor none col) (listProdExpr (figure8Inc m n) col (L₁.holeSites h.a₁ h.b₁ ++ L₂.holeSites h.a₂ h.b₂)))
        (.cast (by rw [hSiteEq, List.toFinset_cons, Finset.biUnion_insert])
          (listProdExpr (figure8Inc m n) col h.siteList)) :=
      ((GenInvTNEq.cast_inv _ _).symm : GenInvTNEq _ _ _ (.cast _ (listProdExpr (figure8Inc m n) col
        (none :: (L₁.holeSites h.a₁ h.b₁ ++ L₂.holeSites h.a₂ h.b₂))))).trans
        ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ (listProdExpr_eq_cast col hSiteEq.symm))).trans
          (.cast_cast _ _ _))
    exact hCons.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ hFin.symm)).trans (.cast_cast _ _ _))
  have hCoreEq : GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
      (.cast hCoreLegs (.sumOut Wint (.mul (.factor none col)
        (.mul (L₁.holeCore col h.a₁ h.b₁ h.ha₁b₁ h.hb₁) (L₂.holeCore col h.a₂ h.b₂ h.ha₂b₂ h.hb₂)))))
      (subExpr (figure8Inc m n) h.scope h.bdry (hubHole_bdry_sub hm hn h) col) := by
    dsimp only [subExpr]
    refine (sumOut_cast_congr _ hCoreLegs ((GenInvTNEq.mul_congr (.refl _) mCores).trans (.mul_cast_right _ _ _))).trans ?_
    refine (sumOut_cast_congr _ _ (mul_sumOut_left (inc := figure8Inc m n) ((B₁ \ O₁) ∪ (B₂ \ O₂)) hDisjHubI (.factor none col) _)).trans ?_
    refine ((GenInvTNEq.cast_congr _ (.sumOut_sumOut ((B₁ \ O₁) ∪ (B₂ \ O₂)) Wint _)).trans (.cast_cast _ _ _)).trans ?_
    refine (sumOut_cast_congr _ _ hProdList).trans ?_
    exact sumOut_cast_set hWFinal _ _ _
  exact hStep1.trans (.cast_congr _ (.sumOut_congr h.bdry (.mul_congr hCoreEq (.refl _))))

/-- **Headline Theorem 1c (`doubled_jointHoleStep_genInvTNEq`):**
Every valid joint-hole flip `jointHole h` (`h ∈ holes`, monochromatic hub + prefix `< a_i` +
suffix `≥ b_i`) compiles directly into pure fixed-leg `GenInvTNEq`. -/
theorem doubled_jointHoleStep_genInvTNEq {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (holes : Finset (HubHole m n)) {h : HubHole m n} {s : DoubledWedgeState m n}
    (hFire : (DoubledWedgeStep.jointHole h).CanFire holes s) :
    GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
      (doubledStateExpr hm hn s)
      (doubledStateExpr hm hn ((DoubledWedgeStep.jointHole h).apply s)) := by
  rcases hFire with ⟨hMem, hlp, hls, hrp, hrs⟩
  set s' := (DoubledWedgeStep.jointHole h).apply s
  have hF1 := doubled_eq_holeFactored hm hn holes h s hlp hls hrp hrs
  have hF2 := doubled_eq_holeFactored hm hn holes h s'
    (fun j hj => by simp [s', DoubledWedgeStep.apply, hj])
    (fun j hj => by simp [s', DoubledWedgeStep.apply, hj])
    (fun j hj => by simp [s', DoubledWedgeStep.apply, hj])
    (fun j hj => by simp [s', DoubledWedgeStep.apply, hj])
  have hPrem : (h.scope, h.bdry) ∈ wedgeHolePrem m n holes :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨h, hMem, rfl⟩))
  have hSwap : GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
      (subExpr (figure8Inc m n) h.scope h.bdry (hubHole_bdry_sub hm hn h) s.hub)
      (subExpr (figure8Inc m n) h.scope h.bdry (hubHole_bdry_sub hm hn h) s'.hub) := by
    dsimp only [s', DoubledWedgeStep.apply]; cases s.hub
    · exact GenInvTNEq.premiseSwap hPrem (hubHole_bdry_sub hm hn h)
    · exact (GenInvTNEq.premiseSwap hPrem (hubHole_bdry_sub hm hn h)).symm
  have hCtx1 := (lobePath₁ (n := n) hm).holeCtx_congr (Prem := wedgeHolePrem m n holes)
    (wp₁ := s.lp) (wp₂ := s'.lp) (ws₁ := s.ls) (ws₂ := s'.ls) h.ha₁b₁ h.hb₁
    (fun t ht => by dsimp only [s', DoubledWedgeStep.apply]; simp only [show ¬ (t.val < h.a₁) by omega, ↓reduceIte])
    (fun t ht => by dsimp only [s', DoubledWedgeStep.apply]; simp only [show ¬ (h.b₁ ≤ t.val) by omega, ↓reduceIte])
  have hCtx2 := (lobePath₂ (m := m) hn).holeCtx_congr (Prem := wedgeHolePrem m n holes)
    (wp₁ := s.rp) (wp₂ := s'.rp) (ws₁ := s.rs) (ws₂ := s'.rs) h.ha₂b₂ h.hb₂
    (fun t ht => by dsimp only [s', DoubledWedgeStep.apply]; simp only [show ¬ (t.val < h.a₂) by omega, ↓reduceIte])
    (fun t ht => by dsimp only [s', DoubledWedgeStep.apply]; simp only [show ¬ (h.b₂ ≤ t.val) by omega, ↓reduceIte])
  exact hF1.trans ((GenInvTNEq.cast_congr _ (.sumOut_congr h.bdry (.mul_congr hSwap (.mul_congr hCtx1 hCtx2)))).trans hF2.symm)

/-- Replay any valid trace between arbitrary doubled-wedge states in pure fixed-leg `GenInvTNEq`. -/
theorem doubledPath_replay_states {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (holes : Finset (HubHole m n)) :
    ∀ (trace : List (DoubledWedgeStep m n)) {s₁ s₂ : DoubledWedgeState m n},
      DoubledWedgeTrace.Valid holes trace s₁ s₂ →
      GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
        (doubledStateExpr hm hn s₁) (doubledStateExpr hm hn s₂)
  | [], _, _, h => by rw [h]; exact .refl _
  | step :: rest, s₁, s₂, ⟨hFire, hRest⟩ => by
      have hStep : GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
          (doubledStateExpr hm hn s₁) (doubledStateExpr hm hn (step.apply s₁)) := by
        cases step with
        | anchorLP => exact doubled_anchorStep_genInvTNEq hm hn holes (Or.inl rfl) hFire
        | anchorLS => exact doubled_anchorStep_genInvTNEq hm hn holes (Or.inr (Or.inl rfl)) hFire
        | anchorRP => exact doubled_anchorStep_genInvTNEq hm hn holes (Or.inr (Or.inr (Or.inl rfl))) hFire
        | anchorRS => exact doubled_anchorStep_genInvTNEq hm hn holes (Or.inr (Or.inr (Or.inr rfl))) hFire
        | jointHole h => exact doubled_jointHoleStep_genInvTNEq hm hn holes hFire
      exact hStep.trans (doubledPath_replay_states hm hn holes rest hRest)

/-- **Headline Theorem 1d (`doubledPath_replay_to_genInvTNEq`):**
Replaying any valid doubled-path step trace from all-`false` to all-`true` produces a pure
fixed-leg `GenInvTNEq` proof between world-0 and world-1 full contractions on `figure8Inc m n`. -/
theorem doubledPath_replay_to_genInvTNEq {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (holes : Finset (HubHole m n)) (trace : List (DoubledWedgeStep m n))
    (hValid : DoubledWedgeTrace.Valid holes trace (.const false) (.const true)) :
    GenInvTNEq (figure8Inc m n) (wedgeHolePrem m n holes)
      (fullExpr (figure8Inc m n) false) (fullExpr (figure8Inc m n) true) :=
  (doubledMonoClose hm hn holes false).symm.trans
    ((doubledPath_replay_states hm hn holes trace hValid).trans
      (doubledMonoClose hm hn holes true))

/-! ==========================================================================
## Section 4 — Interleaved `C₄ ∨ C₄` Witness, Single-Copy Disconnection, & Subdivision Lift
========================================================================== -/

/-- Joint hole `D = ([1, 2), [2, 3))` on `C₄ ∨ C₄`. -/
def c4c4HoleD : HubHole 4 4 := ⟨1, 2, 2, 3, by decide, by decide, by decide, by decide⟩

/-- Joint hole `E = ([1, 3), [0, 3))` on `C₄ ∨ C₄`. -/
def c4c4HoleE : HubHole 4 4 := ⟨1, 3, 0, 3, by decide, by decide, by decide, by decide⟩

/-- Joint hole `F = ([0, 2), [2, 3))` on `C₄ ∨ C₄`. -/
def c4c4HoleF : HubHole 4 4 := ⟨0, 2, 2, 3, by decide, by decide, by decide, by decide⟩

/-- The three interleaved joint holes `{D, E, F}` on `C₄ ∨ C₄`. -/
def interleavedC4C4Holes : Finset (HubHole 4 4) := {c4c4HoleD, c4c4HoleE, c4c4HoleF}

/-- The 5-premise interleaved `C₄ ∨ C₄` family: both exterior paths plus `{D, E, F}`. -/
def interleavedC4C4Prem : Finset (Finset (Fig8Site 4 4) × Finset (Fig8Leg 4 4)) :=
  wedgeHolePrem 4 4 interleavedC4C4Holes

/-- Explicit 7-step doubled-path certificate `[L_p, R_s, F, D, L_s, R_p, E]` on `C₄ ∨ C₄`. -/
def interleavedC4C4Trace : List (DoubledWedgeStep 4 4) :=
  [.anchorLP, .anchorRS, .jointHole c4c4HoleF, .jointHole c4c4HoleD,
   .anchorLS, .anchorRP, .jointHole c4c4HoleE]

private lemma doubledWedgeState_ext {m n : ℕ} {s₁ s₂ : DoubledWedgeState m n}
    (hh : s₁.hub = s₂.hub) (hlp : ∀ j, s₁.lp j = s₂.lp j) (hls : ∀ j, s₁.ls j = s₂.ls j)
    (hrp : ∀ j, s₁.rp j = s₂.rp j) (hrs : ∀ j, s₁.rs j = s₂.rs j) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only at hh hlp hls hrp hrs; subst hh
  congr 1 <;> funext j
  · exact hlp j
  · exact hls j
  · exact hrp j
  · exact hrs j

/-- Verification that the 7-step trace `[L_p, R_s, F, D, L_s, R_p, E]` is valid on `C₄ ∨ C₄`. -/
theorem interleavedC4C4Trace_valid :
    DoubledWedgeTrace.Valid interleavedC4C4Holes interleavedC4C4Trace (.const false) (.const true) := by
  refine ⟨⟨false, fun _ => rfl⟩, ⟨false, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> fin_cases j <;> decide
  · refine ⟨by decide, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> fin_cases j <;> decide
  · refine ⟨false, fun j => ?_⟩; fin_cases j <;> decide
  · refine ⟨false, fun j => ?_⟩; fin_cases j <;> decide
  · refine ⟨by decide, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> fin_cases j <;> decide
  · apply doubledWedgeState_ext (by decide) <;> (intro j; fin_cases j <;> decide)

/-- **Headline Theorem 2a (`interleavedC4C4_genInvTNEq`):**
The explicit 5-premise interleaved `C₄ ∨ C₄` wedge compiles via the 7-step doubled-path trace
`[L_p, R_s, F, D, L_s, R_p, E]` into pure fixed-leg `GenInvTNEq`. -/
theorem interleavedC4C4_genInvTNEq :
    GenInvTNEq (figure8Inc 4 4) interleavedC4C4Prem
      (fullExpr (figure8Inc 4 4) false) (fullExpr (figure8Inc 4 4) true) :=
  doubledPath_replay_to_genInvTNEq (by decide) (by decide) interleavedC4C4Holes
    interleavedC4C4Trace interleavedC4C4Trace_valid

/-! ### Single-Copy Physical-Site Flip Disconnection on `C₄ ∨ C₄` -/

private def c4c4L0 : Fig8Site 4 4 := some (Sum.inl ⟨1, by decide⟩)
private def c4c4L1 : Fig8Site 4 4 := some (Sum.inl ⟨2, by decide⟩)
private def c4c4L2 : Fig8Site 4 4 := some (Sum.inl ⟨3, by decide⟩)
private def c4c4R0 : Fig8Site 4 4 := some (Sum.inr ⟨1, by decide⟩)
private def c4c4R1 : Fig8Site 4 4 := some (Sum.inr ⟨2, by decide⟩)
private def c4c4R2 : Fig8Site 4 4 := some (Sum.inr ⟨3, by decide⟩)

private def mask7 (h l0 l1 l2 r0 r1 r2 : Bool) : ℕ :=
  (if h then 1 else 0) + (if l0 then 2 else 0) + (if l1 then 4 else 0) +
  (if l2 then 8 else 0) + (if r0 then 16 else 0) + (if r1 then 32 else 0) + (if r2 then 64 else 0)

private def c4c4ColorMask (c : Fig8Site 4 4 → Bool) : ℕ :=
  mask7 (c none) (c c4c4L0) (c c4c4L1) (c c4c4L2) (c c4c4R0) (c c4c4R1) (c c4c4R2)

/-- The exact 11-state closed single-copy monochrome switch orbit of all-`false` on `C₄ ∨ C₄`. -/
def c4c4SingleCopyOrbit : List ℕ := [0, 2, 3, 14, 56, 57, 59, 112, 114, 115, 126]

private lemma orbit_closed_ext1 : ∀ h l0 l1 l2 r0 r1 r2 b : Bool,
    mask7 h l0 l1 l2 r0 r1 r2 ∈ c4c4SingleCopyOrbit → l0 = b → l1 = b → l2 = b →
    mask7 h (!b) (!b) (!b) r0 r1 r2 ∈ c4c4SingleCopyOrbit := by decide

private lemma orbit_closed_ext2 : ∀ h l0 l1 l2 r0 r1 r2 b : Bool,
    mask7 h l0 l1 l2 r0 r1 r2 ∈ c4c4SingleCopyOrbit → r0 = b → r1 = b → r2 = b →
    mask7 h l0 l1 l2 (!b) (!b) (!b) ∈ c4c4SingleCopyOrbit := by decide

private lemma orbit_closed_D : ∀ h l0 l1 l2 r0 r1 r2 b : Bool,
    mask7 h l0 l1 l2 r0 r1 r2 ∈ c4c4SingleCopyOrbit → h = b → l0 = b → l2 = b → r0 = b → r1 = b →
    mask7 (!b) (!b) l1 (!b) (!b) (!b) r2 ∈ c4c4SingleCopyOrbit := by decide

private lemma orbit_closed_E : ∀ h l0 l1 l2 r0 r1 r2 b : Bool,
    mask7 h l0 l1 l2 r0 r1 r2 ∈ c4c4SingleCopyOrbit → h = b → l0 = b →
    mask7 (!b) (!b) l1 l2 r0 r1 r2 ∈ c4c4SingleCopyOrbit := by decide

private lemma orbit_closed_F : ∀ h l0 l1 l2 r0 r1 r2 b : Bool,
    mask7 h l0 l1 l2 r0 r1 r2 ∈ c4c4SingleCopyOrbit → h = b → l2 = b → r0 = b → r1 = b →
    mask7 (!b) l0 l1 (!b) (!b) (!b) r2 ∈ c4c4SingleCopyOrbit := by decide

/-- **Headline Theorem 2b (`interleavedC4C4_not_singleCopy_reachable`):**
Ordinary single-copy monochrome physical-site flips (`MonoSwitchReach`) on the 5-premise
interleaved `C₄ ∨ C₄` wedge trap all-`false` inside an 11-state closed orbit and NEVER reach
all-`true` (`127`). -/
theorem interleavedC4C4_not_singleCopy_reachable :
    ¬ MonoSwitchReach (figure8Inc 4 4) interleavedC4C4Prem := by
  intro hReach
  have hPres : ∀ {c₁ c₂ : Fig8Site 4 4 → Bool},
      Relation.ReflTransGen (MonoSwitchStep (figure8Inc 4 4) interleavedC4C4Prem) c₁ c₂ →
      c4c4ColorMask c₁ ∈ c4c4SingleCopyOrbit → c4c4ColorMask c₂ ∈ c4c4SingleCopyOrbit := by
    intro c₁ c₂ hP; induction hP with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro hx0; have hx := ih hx0
      rcases hxy with ⟨⟨A, O⟩, hAO, b, _, _, hX, hY, hOut⟩
      simp only [interleavedC4C4Prem, wedgeHolePrem, interleavedC4C4Holes,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq] at hAO
      rcases hAO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl | rfl | rfl, rfl, rfl⟩ <;>
        (dsimp only at hX hY hOut; unfold c4c4ColorMask at hx ⊢)
      · rw [← hOut none (by decide), hY c4c4L0 (by decide), hY c4c4L1 (by decide), hY c4c4L2 (by decide),
            ← hOut c4c4R0 (by decide), ← hOut c4c4R1 (by decide), ← hOut c4c4R2 (by decide)]
        exact orbit_closed_ext1 _ _ _ _ _ _ _ b hx (hX c4c4L0 (by decide)) (hX c4c4L1 (by decide)) (hX c4c4L2 (by decide))
      · rw [← hOut none (by decide), ← hOut c4c4L0 (by decide), ← hOut c4c4L1 (by decide), ← hOut c4c4L2 (by decide),
            hY c4c4R0 (by decide), hY c4c4R1 (by decide), hY c4c4R2 (by decide)]
        exact orbit_closed_ext2 _ _ _ _ _ _ _ b hx (hX c4c4R0 (by decide)) (hX c4c4R1 (by decide)) (hX c4c4R2 (by decide))
      · rw [hY none (by decide), hY c4c4L0 (by decide), ← hOut c4c4L1 (by decide), hY c4c4L2 (by decide),
            hY c4c4R0 (by decide), hY c4c4R1 (by decide), ← hOut c4c4R2 (by decide)]
        exact orbit_closed_D _ _ _ _ _ _ _ b hx (hX none (by decide)) (hX c4c4L0 (by decide)) (hX c4c4L2 (by decide))
          (hX c4c4R0 (by decide)) (hX c4c4R1 (by decide))
      · rw [hY none (by decide), hY c4c4L0 (by decide), ← hOut c4c4L1 (by decide), ← hOut c4c4L2 (by decide),
            ← hOut c4c4R0 (by decide), ← hOut c4c4R1 (by decide), ← hOut c4c4R2 (by decide)]
        exact orbit_closed_E _ _ _ _ _ _ _ b hx (hX none (by decide)) (hX c4c4L0 (by decide))
      · rw [hY none (by decide), ← hOut c4c4L0 (by decide), ← hOut c4c4L1 (by decide), hY c4c4L2 (by decide),
            hY c4c4R0 (by decide), hY c4c4R1 (by decide), ← hOut c4c4R2 (by decide)]
        exact orbit_closed_F _ _ _ _ _ _ _ b hx (hX none (by decide)) (hX c4c4L2 (by decide))
          (hX c4c4R0 (by decide)) (hX c4c4R1 (by decide))
  exact absurd (hPres hReach (by decide)) (by decide)

/-! ### Arbitrary-Subdivision Lifting (`C_{l₀+l₁+l₂+1} ∨ C_{r₀+r₁+r₂+1}`) -/

/-- Block-boundary map on 3 blocks `(b₀, b₁, b₂)` (`0 ↦ 0`, `1 ↦ b₀`, `2 ↦ b₀+b₁`, `3 ↦ b₀+b₁+b₂`). -/
def subdivBound (b₀ b₁ b₂ : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => b₀
  | 2 => b₀ + b₁
  | _ => b₀ + b₁ + b₂

/-- Block-index projection sending a subdivided site `j : Fin (b₀ + b₁ + b₂)` to its parent block `Fin 3`. -/
def subdivBlock (b₀ b₁ b₂ : ℕ) (j : Fin (b₀ + b₁ + b₂)) : Fin 3 :=
  if j.val < b₀ then 0 else if j.val < b₀ + b₁ then 1 else 2

private lemma subdivBound_lt_iff {b₀ b₁ b₂ : ℕ} (j : Fin (b₀ + b₁ + b₂)) {k : ℕ} (hk : k ≤ 3) :
    j.val < subdivBound b₀ b₁ b₂ k ↔ (subdivBlock b₀ b₁ b₂ j).val < k := by
  have hj := j.isLt; unfold subdivBlock
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [subdivBound]
  · simp
  · by_cases h0 : j.val < b₀ <;> simp [h0]
    by_cases h1 : j.val < b₀ + b₁ <;> simp [h1]
  · by_cases h0 : j.val < b₀
    · simp [h0]; omega
    · by_cases h1 : j.val < b₀ + b₁ <;> simp [h0, h1]
  · by_cases h0 : j.val < b₀ <;> simp [h0, hj]

private lemma subdivBound_le_iff {b₀ b₁ b₂ : ℕ} (j : Fin (b₀ + b₁ + b₂)) {k : ℕ} (hk : k ≤ 3) :
    subdivBound b₀ b₁ b₂ k ≤ j.val ↔ k ≤ (subdivBlock b₀ b₁ b₂ j).val := by
  have h := subdivBound_lt_iff j hk; omega

/-- Lift a `C₄ ∨ C₄` joint hole to `C_{l₀+l₁+l₂+1} ∨ C_{r₀+r₁+r₂+1}`. -/
def subdivHole (l₀ l₁ l₂ r₀ r₁ r₂ : ℕ)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h : HubHole 4 4) : HubHole (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1) where
  a₁ := subdivBound l₀ l₁ l₂ h.a₁
  b₁ := subdivBound l₀ l₁ l₂ h.b₁
  a₂ := subdivBound r₀ r₁ r₂ h.a₂
  b₂ := subdivBound r₀ r₁ r₂ h.b₂
  ha₁b₁ := by
    have h1 := h.ha₁b₁; have h2 := h.hb₁
    rcases (show h.a₁ = 0 ∨ h.a₁ = 1 ∨ h.a₁ = 2 by omega) with ha | ha | ha <;>
      rcases (show h.b₁ = 1 ∨ h.b₁ = 2 ∨ h.b₁ = 3 by omega) with hb | hb | hb <;>
      simp [ha, hb, subdivBound] at h1 ⊢ <;> omega
  hb₁ := by
    have h2 := h.hb₁
    rcases (show h.b₁ = 0 ∨ h.b₁ = 1 ∨ h.b₁ = 2 ∨ h.b₁ = 3 by omega) with hb | hb | hb | hb <;>
      (simp only [hb, subdivBound]; omega)
  ha₂b₂ := by
    have h1 := h.ha₂b₂; have h2 := h.hb₂
    rcases (show h.a₂ = 0 ∨ h.a₂ = 1 ∨ h.a₂ = 2 by omega) with ha | ha | ha <;>
      rcases (show h.b₂ = 1 ∨ h.b₂ = 2 ∨ h.b₂ = 3 by omega) with hb | hb | hb <;>
      simp [ha, hb, subdivBound] at h1 ⊢ <;> omega
  hb₂ := by
    have h2 := h.hb₂
    rcases (show h.b₂ = 0 ∨ h.b₂ = 1 ∨ h.b₂ = 2 ∨ h.b₂ = 3 by omega) with hb | hb | hb | hb <;>
      (simp only [hb, subdivBound]; omega)

/-- The subdivided 3-hole interleaved family on `C_{l₀+l₁+l₂+1} ∨ C_{r₀+r₁+r₂+1}`. -/
def subdivC4C4Holes (l₀ l₁ l₂ r₀ r₁ r₂ : ℕ)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    Finset (HubHole (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1)) :=
  interleavedC4C4Holes.image (subdivHole l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂)

/-- The subdivided 5-premise interleaved family on `C_{l₀+l₁+l₂+1} ∨ C_{r₀+r₁+r₂+1}`. -/
def subdivC4C4Prem (l₀ l₁ l₂ r₀ r₁ r₂ : ℕ)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    Finset (Finset (Fig8Site (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1)) ×
            Finset (Fig8Leg (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1))) :=
  wedgeHolePrem (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1)
    (subdivC4C4Holes l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂)

private def liftState (l₀ l₁ l₂ r₀ r₁ r₂ : ℕ) (s : DoubledWedgeState 4 4) :
    DoubledWedgeState (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1) :=
  ⟨s.hub, fun j => s.lp (subdivBlock l₀ l₁ l₂ j), fun j => s.ls (subdivBlock l₀ l₁ l₂ j),
   fun j => s.rp (subdivBlock r₀ r₁ r₂ j), fun j => s.rs (subdivBlock r₀ r₁ r₂ j)⟩

private def liftStep (l₀ l₁ l₂ r₀ r₁ r₂ : ℕ)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    DoubledWedgeStep 4 4 → DoubledWedgeStep (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1)
  | .anchorLP => .anchorLP
  | .anchorLS => .anchorLS
  | .anchorRP => .anchorRP
  | .anchorRS => .anchorRS
  | .jointHole h => .jointHole (subdivHole l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂ h)

private lemma liftTrace_valid (l₀ l₁ l₂ r₀ r₁ r₂ : ℕ)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    ∀ (tr : List (DoubledWedgeStep 4 4)) {s₁ s₂ : DoubledWedgeState 4 4},
      DoubledWedgeTrace.Valid interleavedC4C4Holes tr s₁ s₂ →
      DoubledWedgeTrace.Valid (subdivC4C4Holes l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂)
        (tr.map (liftStep l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂))
        (liftState l₀ l₁ l₂ r₀ r₁ r₂ s₁) (liftState l₀ l₁ l₂ r₀ r₁ r₂ s₂)
  | [], _, _, h => by rw [h]; rfl
  | step :: rest, s₁, s₂, ⟨hFire, hRest⟩ => by
      have hCan : (liftStep l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂ step).CanFire
          (subdivC4C4Holes l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂)
          (liftState l₀ l₁ l₂ r₀ r₁ r₂ s₁) := by
        cases step with
        | anchorLP | anchorLS | anchorRP | anchorRS => rcases hFire with ⟨b, hb⟩; exact ⟨b, fun _ => hb _⟩
        | jointHole h =>
          rcases hFire with ⟨hm, hlp, hls, hrp, hrs⟩
          refine ⟨Finset.mem_image.mpr ⟨h, hm, rfl⟩, ?_, ?_, ?_, ?_⟩
          · intro j hj; exact hlp _ ((subdivBound_lt_iff j (by have := h.ha₁b₁; have := h.hb₁; omega)).mp hj)
          · intro j hj; exact hls _ ((subdivBound_le_iff j h.hb₁).mp hj)
          · intro j hj; exact hrp _ ((subdivBound_lt_iff j (by have := h.ha₂b₂; have := h.hb₂; omega)).mp hj)
          · intro j hj; exact hrs _ ((subdivBound_le_iff j h.hb₂).mp hj)
      have hApp : (liftStep l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂ step).apply
          (liftState l₀ l₁ l₂ r₀ r₁ r₂ s₁) = liftState l₀ l₁ l₂ r₀ r₁ r₂ (step.apply s₁) := by
        cases step with
        | anchorLP | anchorLS | anchorRP | anchorRS => rfl
        | jointHole h =>
          apply doubledWedgeState_ext
          · rfl
          · intro j; dsimp only [liftStep, liftState, DoubledWedgeStep.apply, subdivHole]
            have hiff := subdivBound_lt_iff (b₀ := l₀) (b₁ := l₁) (b₂ := l₂) (k := h.a₁) j
              (by have := h.ha₁b₁; have := h.hb₁; omega)
            by_cases hlt : j.val < subdivBound l₀ l₁ l₂ h.a₁
            · simp only [hlt, hiff.mp hlt, ↓reduceIte]
            · simp only [hlt, mt hiff.mpr hlt, ↓reduceIte]
          · intro j; dsimp only [liftStep, liftState, DoubledWedgeStep.apply, subdivHole]
            simp only [subdivBound_le_iff j h.hb₁]
          · intro j; dsimp only [liftStep, liftState, DoubledWedgeStep.apply, subdivHole]
            have hiff := subdivBound_lt_iff (b₀ := r₀) (b₁ := r₁) (b₂ := r₂) (k := h.a₂) j
              (by have := h.ha₂b₂; have := h.hb₂; omega)
            by_cases hlt : j.val < subdivBound r₀ r₁ r₂ h.a₂
            · simp only [hlt, hiff.mp hlt, ↓reduceIte]
            · simp only [hlt, mt hiff.mpr hlt, ↓reduceIte]
          · intro j; dsimp only [liftStep, liftState, DoubledWedgeStep.apply, subdivHole]
            simp only [subdivBound_le_iff j h.hb₂]
      exact ⟨hCan, hApp ▸ liftTrace_valid l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂ rest hRest⟩

/-- **Headline Theorem 3 (`interleavedC4C4_subdiv_genInvTNEq`):**
For ANY positive block lengths `l₀, l₁, l₂, r₀, r₁, r₂ ≥ 1` subdividing the 6 exterior sites of
`C₄ ∨ C₄` into nonempty path products, the exact same 7-step doubled-path trace compiles into pure
fixed-leg `GenInvTNEq` on `C_{l₀+l₁+l₂+1} ∨ C_{r₀+r₁+r₂+1}`! -/
theorem interleavedC4C4_subdiv_genInvTNEq (l₀ l₁ l₂ r₀ r₁ r₂ : ℕ)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    GenInvTNEq (figure8Inc (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1))
      (subdivC4C4Prem l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂)
      (fullExpr (figure8Inc (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1)) false)
      (fullExpr (figure8Inc (l₀ + l₁ + l₂ + 1) (r₀ + r₁ + r₂ + 1)) true) :=
  doubledPath_replay_to_genInvTNEq (by omega) (by omega)
    (subdivC4C4Holes l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂)
    (interleavedC4C4Trace.map (liftStep l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂))
    (liftTrace_valid l₀ l₁ l₂ r₀ r₁ r₂ hl₀ hl₁ hl₂ hr₀ hr₁ hr₂
      interleavedC4C4Trace interleavedC4C4Trace_valid)

end Causality.R17.DoubledPathWedge
