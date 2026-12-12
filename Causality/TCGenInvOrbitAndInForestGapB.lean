import Causality.TCDoubleTriangleCutoffAndWalshObstruction

namespace Causality.TCGenInvOrbitAndInForestGapB

section GenInvOrbitAndInForestGapB

open scoped BigOperators Matrix
open CausalModel GeneralizedQ PartialScope TCCompleteness
  TCGeneralTNGenInv TCSyntacticCoreFieldSound TCRealificationAndAffRel
  TCUniversalWalshLift TCWalshMultiChar TCCycleDichotomyAndNestedMarkov
  TCGluingAndDepolarizingLift TCPartialDepolAndDoubleTriangle
  TCGoal2AClosureAndSingletonSep TCDoubleTriangleCutoffAndWalshObstruction
open TransferCalculus hiding paSet

/-! ==========================================================================
## Part 2a — Target C: Pure Syntactic `GenInvTNEq` Proof of Double-Triangle
##           Orbits 2 & 1 + `AffRel` No-Twin Patching + Field-Generic Inner-Inverse Proof
========================================================================== -/

section DoubleTriangleGenInvOrbit

/-! ### 2a.1. Integer Sitewise Patching Identity on `Fin 5` -/

/-- **Double-Triangle Orbit 2 Integer Sitewise Identity (`dt_orbit2_affRel_patch_weights`):**
On `Fin 5`, the all-ones target indicator `χ₃₁` satisfies the exact integer linear relation
`χ₃₁ = χ₃ + χ₆ - χ₁₃ - χ₂₃ + 2·χ₂₉` over the Orbit 2 premise supports! -/
theorem dt_orbit2_affRel_patch_weights :
    ∀ e : Fin 5,
      (1 : ℤ) =
        (if e ∈ ({0, 1} : Finset (Fin 5)) then 1 else 0) +
        (if e ∈ ({1, 2} : Finset (Fin 5)) then 1 else 0) -
        (if e ∈ ({0, 2, 3} : Finset (Fin 5)) then 1 else 0) -
        (if e ∈ ({0, 1, 2, 4} : Finset (Fin 5)) then 1 else 0) +
        2 * (if e ∈ ({0, 2, 3, 4} : Finset (Fin 5)) then 1 else 0) := by
  intro e
  fin_cases e <;> decide

/-! ### 2a.2. Pure Syntactic `GenInvTNEq` Derivations of Double-Triangle Orbits 2 & 1 -/

private def dtFac1 (b : Bool) : TNExpr dtInc (({0} : Finset (Fin 6)) ∪ {2}) :=
  .cast (by decide) (.factor 1 b)

/-- Generalized-inverse split of edge factor `x` (`1`, legs `{0, 2}`) across `R = {0}, C = {2}`:
`x_l * G_{x₁} * x_r` where `x_l` connects to hub `h` (leg `0`) and `x_r` connects to `y` (leg `2`). -/
private def dtXOp (l r : Bool) : TNExpr dtInc (dtInc 1) :=
  .cast (by decide)
    (.genInvContr (R := {0}) (C := {2}) (S₁ := {0}) (S₂ := {2})
      (by decide) (by decide) (by decide) (by decide)
      (dtFac1 l) (dtFac1 true) (dtFac1 r))

private def dtProd (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) : TNExpr dtInc Finset.univ :=
  .cast (by decide) (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))

private def dtState (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) : TNExpr dtInc ∅ :=
  .cast (by decide) (.sumOut Finset.univ (dtProd e0 e1 e2 e3 e4))

private lemma dt_sumOut_eq_of_set_eq {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    {S W₁ W₂ : Finset (Fin 6)} (hW : W₁ = W₂) {a b : TNExpr dtInc S}
    (h : GenInvTNEq dtInc Prem (.sumOut W₁ a) (.sumOut W₁ b)) :
    GenInvTNEq dtInc Prem (.sumOut W₂ a) (.sumOut W₂ b) := by
  subst hW; exact h

private lemma dt_sumOut_cast_set {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    {S W₁ W₂ T : Finset (Fin 6)} (hW : W₁ = W₂)
    (h₁ : S \ W₁ = T) (h₂ : S \ W₂ = T) (e : TNExpr dtInc S) :
    GenInvTNEq dtInc Prem (.cast h₁ (.sumOut W₁ e)) (.cast h₂ (.sumOut W₂ e)) := by
  subst hW; exact GenInvTNEq.refl _

private lemma dt_genInvContr_cast_S1 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    {S₁ S₁' S₂ R C T : Finset (Fin 6)} (hS : S₁ = S₁')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hS₁'C : Disjoint S₁' C) (h12' : Disjoint S₁' S₂)
    (hT : S₁ ∪ S₂ = T) (hT' : S₁' ∪ S₂ = T)
    (e₁ : TNExpr dtInc (S₁ ∪ C)) (body : TNExpr dtInc (R ∪ C)) (e₂ : TNExpr dtInc (R ∪ S₂)) :
    GenInvTNEq dtInc Prem
      (.cast hT (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast hT' (.genInvContr hRC hS₁'C hRS₂ h12' (.cast (by rw [hS]) e₁) body e₂)) := by
  subst hS
  exact GenInvTNEq.cast_congr hT
    (GenInvTNEq.genInv_congr hRC hS₁C hRS₂ h12 (GenInvTNEq.cast_rfl e₁).symm
      (GenInvTNEq.refl _) (GenInvTNEq.refl _))

private lemma dt_genInvContr_cast_S2 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    {S₁ S₂ S₂' R C T : Finset (Fin 6)} (hS : S₂ = S₂')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hRS₂' : Disjoint R S₂') (h12' : Disjoint S₁ S₂')
    (hT : S₁ ∪ S₂ = T) (hT' : S₁ ∪ S₂' = T)
    (e₁ : TNExpr dtInc (S₁ ∪ C)) (body : TNExpr dtInc (R ∪ C)) (e₂ : TNExpr dtInc (R ∪ S₂)) :
    GenInvTNEq dtInc Prem
      (.cast hT (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast hT' (.genInvContr hRC hS₁C hRS₂' h12' e₁ body (.cast (by rw [hS]) e₂))) := by
  subst hS
  exact GenInvTNEq.cast_congr hT
    (GenInvTNEq.genInv_congr hRC hS₁C hRS₂ h12 (GenInvTNEq.refl _)
      (GenInvTNEq.refl _) (GenInvTNEq.cast_rfl e₂).symm)

private lemma dtXOp_self (Prem : Finset (Finset (Fin 5) × Finset (Fin 6))) :
    GenInvTNEq dtInc Prem (dtXOp true true) (.factor 1 true) := by
  unfold dtXOp dtFac1
  have h := GenInvTNEq.genInv_self (inc := dtInc) (Prem := Prem)
    (R := {0}) (C := {2}) (by decide) (.cast (by decide) (.factor 1 true))
  exact (GenInvTNEq.cast_congr _ h).trans (GenInvTNEq.cast_inv _ _)

private lemma dtState_congr {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    {e0 e0' : TNExpr dtInc (dtInc 0)} {e1 e1' : TNExpr dtInc (dtInc 1)}
    {e2 e2' : TNExpr dtInc (dtInc 2)} {e3 e3' : TNExpr dtInc (dtInc 3)}
    {e4 e4' : TNExpr dtInc (dtInc 4)}
    (h0 : GenInvTNEq dtInc Prem e0 e0') (h1 : GenInvTNEq dtInc Prem e1 e1')
    (h2 : GenInvTNEq dtInc Prem e2 e2') (h3 : GenInvTNEq dtInc Prem e3 e3')
    (h4 : GenInvTNEq dtInc Prem e4 e4') :
    GenInvTNEq dtInc Prem (dtState e0 e1 e2 e3 e4) (dtState e0' e1' e2' e3' e4') :=
  GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.cast_congr _
    (GenInvTNEq.mul_congr h0 (GenInvTNEq.mul_congr h1
      (GenInvTNEq.mul_congr h2 (GenInvTNEq.mul_congr h3 h4))))))

private lemma dt_listProd2_eq {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (a b : Fin 5) (m : Bool) :
    GenInvTNEq dtInc Prem (listProdExpr dtInc m [a, b])
      (.cast (by ext v; simp) (.mul (.factor a m) (.factor b m))) := by
  dsimp only [listProdExpr]
  have h0 : (∅ : Finset (Fin 6)) = ([] : List (Fin 5)).toFinset.biUnion dtInc := by simp
  have h1 : GenInvTNEq dtInc Prem (.mul (.factor b m) (.cast h0 .one))
      (.cast (by rw [← h0, Finset.union_empty]) (.factor b m)) :=
    (GenInvTNEq.mul_cast_right h0 (.factor b m) .one).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_one (.factor b m))).trans
        (GenInvTNEq.cast_cast _ _ _))
  have hb : dtInc b ∪ ([] : List (Fin 5)).toFinset.biUnion dtInc =
      ([b] : List (Fin 5)).toFinset.biUnion dtInc := by ext v; simp
  have hb' : dtInc b = ([b] : List (Fin 5)).toFinset.biUnion dtInc := by ext v; simp
  have h2 : GenInvTNEq dtInc Prem (.cast hb (.mul (.factor b m) (.cast h0 .one)))
      (.cast hb' (.factor b m)) :=
    (GenInvTNEq.cast_congr hb h1).trans (GenInvTNEq.cast_cast _ _ _)
  have h3 : GenInvTNEq dtInc Prem
      (.mul (.factor a m) (.cast hb (.mul (.factor b m) (.cast h0 .one))))
      (.cast (by rw [hb']) (.mul (.factor a m) (.factor b m))) :=
    (GenInvTNEq.mul_congr (GenInvTNEq.refl _) h2).trans (GenInvTNEq.mul_cast_right hb' _ _)
  exact (GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _)

private lemma dt_listProd_cons_strip {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (a : Fin 5) (l : List (Fin 5)) (m : Bool)
    {S : Finset (Fin 6)} (e : TNExpr dtInc S) (hS : S = l.toFinset.biUnion dtInc)
    (hl : GenInvTNEq dtInc Prem (listProdExpr dtInc m l) (.cast hS e)) :
    GenInvTNEq dtInc Prem (listProdExpr dtInc m (a :: l))
      (.cast (by rw [hS]; ext v; simp [Finset.mem_biUnion]) (.mul (.factor a m) e)) := by
  dsimp only [listProdExpr]
  have h1 : GenInvTNEq dtInc Prem (.mul (.factor a m) (listProdExpr dtInc m l))
      (.cast (by rw [hS]) (.mul (.factor a m) e)) :=
    (GenInvTNEq.mul_congr (GenInvTNEq.refl _) hl).trans (GenInvTNEq.mul_cast_right hS _ _)
  exact (GenInvTNEq.cast_congr _ h1).trans (GenInvTNEq.cast_cast _ _ _)

private lemma fullExpr_eq_dtState (Prem : Finset (Finset (Fin 5) × Finset (Fin 6))) (m : Bool) :
    GenInvTNEq dtInc Prem (fullExpr dtInc m)
      (dtState (.factor 0 m) (.factor 1 m) (.factor 2 m) (.factor 3 m) (.factor 4 m)) := by
  have h34 : GenInvTNEq dtInc Prem (listProdExpr dtInc m [3, 4])
      (.cast (by decide) (.mul (.factor 3 m) (.factor 4 m))) := dt_listProd2_eq 3 4 m
  have h234 := dt_listProd_cons_strip 2 [3, 4] m _ (by decide) h34
  have h1234 := dt_listProd_cons_strip 1 [2, 3, 4] m _ (by decide) h234
  have h01234 := dt_listProd_cons_strip 0 [1, 2, 3, 4] m _ (by decide) h1234
  have hlist : ([0, 1, 2, 3, 4] : List (Fin 5)).toFinset = Finset.univ := by decide
  have hfp := GenInvTNEq.finsetProdExpr_eq_listProd (inc := dtInc) (Prem := Prem)
    Finset.univ m [0, 1, 2, 3, 4] (by decide) hlist
  have hfp2 : GenInvTNEq dtInc Prem (finsetProdExpr dtInc Finset.univ m)
      (.cast (by decide) (dtProd (.factor 0 m) (.factor 1 m) (.factor 2 m) (.factor 3 m) (.factor 4 m))) := by
    unfold dtProd
    have hprod : dtInc 0 ∪ (dtInc 1 ∪ (dtInc 2 ∪ (dtInc 3 ∪ dtInc 4))) =
        (Finset.univ : Finset (Fin 6)) := by decide
    have h12 : (Finset.univ : Finset (Fin 6)) = (Finset.univ : Finset (Fin 5)).biUnion dtInc := by decide
    exact (hfp.trans ((GenInvTNEq.cast_congr _ h01234).trans (GenInvTNEq.cast_cast _ _ _))).trans
      (GenInvTNEq.cast_cast hprod h12 _).symm
  have hW : ((Finset.univ : Finset (Fin 5)).biUnion dtInc) \ ∅ = Finset.univ := by decide
  unfold fullExpr subExpr dtState
  have hs1 : GenInvTNEq dtInc Prem
      (.sumOut (((Finset.univ : Finset (Fin 5)).biUnion dtInc) \ ∅) (finsetProdExpr dtInc Finset.univ m))
      (.sumOut (((Finset.univ : Finset (Fin 5)).biUnion dtInc) \ ∅)
        (.cast (by decide) (dtProd (.factor 0 m) (.factor 1 m) (.factor 2 m) (.factor 3 m) (.factor 4 m)))) :=
    GenInvTNEq.sumOut_congr _ hfp2
  have hs2 := hs1.trans (GenInvTNEq.sumOut_cast _ _ _)
  have hs3 : GenInvTNEq dtInc Prem
      (.cast (Finset.sdiff_sdiff_eq_self (Finset.empty_subset _))
        (.sumOut (((Finset.univ : Finset (Fin 5)).biUnion dtInc) \ ∅) (finsetProdExpr dtInc Finset.univ m)))
      (.cast (by decide)
        (.sumOut (((Finset.univ : Finset (Fin 5)).biUnion dtInc) \ ∅)
          (dtProd (.factor 0 m) (.factor 1 m) (.factor 2 m) (.factor 3 m) (.factor 4 m)))) :=
    (GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _)
  exact hs3.trans (dt_sumOut_cast_set hW (by decide) (by decide) _)

private lemma dt_sumOut_univ_local_left {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    {S₁ S₂ : Finset (Fin 6)} (hU : S₁ ∪ S₂ = Finset.univ)
    (W : Finset (Fin 6)) (hdisj : Disjoint S₂ W)
    {a₁ a₂ : TNExpr dtInc S₁} (b : TNExpr dtInc S₂)
    (h : GenInvTNEq dtInc Prem (.sumOut W a₁) (.sumOut W a₂)) :
    GenInvTNEq dtInc Prem
      (.cast (by rw [hU, Finset.sdiff_self]) (.sumOut Finset.univ (.mul a₁ b)))
      (.cast (by rw [hU, Finset.sdiff_self]) (.sumOut Finset.univ (.mul a₂ b))) := by
  have hWsplit : (Finset.univ : Finset (Fin 6)) = W ∪ (Finset.univ \ W) := by
    ext v; simp
  have hstep : ∀ a : TNExpr dtInc S₁,
      GenInvTNEq dtInc Prem (.sumOut (W ∪ (Finset.univ \ W)) (.mul a b))
        (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
          constructor
          · rintro ⟨⟨_, hW⟩ | h2, hnot⟩
            · exact absurd hW hnot
            · exact absurd (Finset.disjoint_left.mp hdisj h2) hnot
          · rintro ⟨_, h1, h2⟩; exact absurd h1 h2)
          (.sumOut (Finset.univ \ W) (.mul (.sumOut W a) b))) := fun a => by
    have h1 := GenInvTNEq.sumOut_split (inc := dtInc) (Prem := Prem) W (Finset.univ \ W) (.mul a b)
    have h2 := GenInvTNEq.sumOut_mul_pull_right (inc := dtInc) (Prem := Prem) W hdisj a b
    have h3 := (GenInvTNEq.sumOut_congr (Finset.univ \ W) h2).trans (GenInvTNEq.sumOut_cast _ _ _)
    exact h1.trans ((GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _))
  have hrew : GenInvTNEq dtInc Prem
      (.sumOut (W ∪ (Finset.univ \ W)) (.mul a₁ b))
      (.sumOut (W ∪ (Finset.univ \ W)) (.mul a₂ b)) :=
    (hstep a₁).trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
      (GenInvTNEq.mul_congr h (GenInvTNEq.refl b)))).trans (hstep a₂).symm)
  exact GenInvTNEq.cast_congr _ (dt_sumOut_eq_of_set_eq hWsplit.symm hrew)

/-! #### Raw Premise Swap Lemmas for Masks 3, 6, 13, 23, 24, 27, 29 -/

private lemma dt_swap_M3 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 1} ∈ Prem) (m : Bool) :
    GenInvTNEq dtInc Prem
      (.sumOut {0} (.mul (.factor 0 m) (.factor 1 m)))
      (.sumOut {0} (.mul (.factor 0 (!m)) (.factor 1 (!m)))) := by
  have hfor : ∀ b : Bool, GenInvTNEq dtInc Prem (listProdExpr dtInc b [0, 1])
      (.cast (by decide) (.mul (.factor 0 b) (.factor 1 b))) := fun b => dt_listProd2_eq 0 1 b
  have hP' : (([0, 1] : List (Fin 5)).toFinset, boundaryLegs dtInc {0, 1}) ∈ Prem := by
    simpa [dtPrem] using hP
  have hbase := GenInvTNEq.premiseSwap_list (inc := dtInc) (Prem := Prem)
    [0, 1] (boundaryLegs dtInc {0, 1}) (by decide) hP' (by decide)
  have hW : (([0, 1] : List (Fin 5)).toFinset.biUnion dtInc) \ boundaryLegs dtInc {0, 1} = {0} := by decide
  have hcore : GenInvTNEq dtInc Prem
      (.sumOut {0} (.mul (.factor 0 false) (.factor 1 false)))
      (.sumOut {0} (.mul (.factor 0 true) (.factor 1 true))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact dt_sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma dt_swap_M6 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {1, 2} ∈ Prem) (m : Bool) :
    GenInvTNEq dtInc Prem
      (.sumOut {2} (.mul (.factor 1 m) (.factor 2 m)))
      (.sumOut {2} (.mul (.factor 1 (!m)) (.factor 2 (!m)))) := by
  have hfor : ∀ b : Bool, GenInvTNEq dtInc Prem (listProdExpr dtInc b [1, 2])
      (.cast (by decide) (.mul (.factor 1 b) (.factor 2 b))) := fun b => dt_listProd2_eq 1 2 b
  have hP' : (([1, 2] : List (Fin 5)).toFinset, boundaryLegs dtInc {1, 2}) ∈ Prem := by
    simpa [dtPrem] using hP
  have hbase := GenInvTNEq.premiseSwap_list (inc := dtInc) (Prem := Prem)
    [1, 2] (boundaryLegs dtInc {1, 2}) (by decide) hP' (by decide)
  have hW : (([1, 2] : List (Fin 5)).toFinset.biUnion dtInc) \ boundaryLegs dtInc {1, 2} = {2} := by decide
  have hcore : GenInvTNEq dtInc Prem
      (.sumOut {2} (.mul (.factor 1 false) (.factor 2 false)))
      (.sumOut {2} (.mul (.factor 1 true) (.factor 2 true))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact dt_sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma dt_swap_M13 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 2, 3} ∈ Prem) (m : Bool) :
    GenInvTNEq dtInc Prem
      (.sumOut {1, 3} (.mul (.factor 0 m) (.mul (.factor 2 m) (.factor 3 m))))
      (.sumOut {1, 3} (.mul (.factor 0 (!m)) (.mul (.factor 2 (!m)) (.factor 3 (!m))))) := by
  have hfor : ∀ b : Bool, GenInvTNEq dtInc Prem (listProdExpr dtInc b [0, 2, 3])
      (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 2 b) (.factor 3 b)))) := fun b =>
    dt_listProd_cons_strip 0 [2, 3] b _ (by decide) (dt_listProd2_eq 2 3 b)
  have hP' : (([0, 2, 3] : List (Fin 5)).toFinset, boundaryLegs dtInc {0, 2, 3}) ∈ Prem := by
    simpa [dtPrem] using hP
  have hbase := GenInvTNEq.premiseSwap_list (inc := dtInc) (Prem := Prem)
    [0, 2, 3] (boundaryLegs dtInc {0, 2, 3}) (by decide) hP' (by decide)
  have hW : (([0, 2, 3] : List (Fin 5)).toFinset.biUnion dtInc) \ boundaryLegs dtInc {0, 2, 3} = {1, 3} := by decide
  have hcore : GenInvTNEq dtInc Prem
      (.sumOut {1, 3} (.mul (.factor 0 false) (.mul (.factor 2 false) (.factor 3 false))))
      (.sumOut {1, 3} (.mul (.factor 0 true) (.mul (.factor 2 true) (.factor 3 true)))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact dt_sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma dt_swap_M23 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 1, 2, 4} ∈ Prem) (m : Bool) :
    GenInvTNEq dtInc Prem
      (.sumOut {0, 1, 2, 4} (.mul (.factor 0 m) (.mul (.factor 1 m) (.mul (.factor 2 m) (.factor 4 m)))))
      (.sumOut {0, 1, 2, 4} (.mul (.factor 0 (!m)) (.mul (.factor 1 (!m)) (.mul (.factor 2 (!m)) (.factor 4 (!m)))))) := by
  have hfor : ∀ b : Bool, GenInvTNEq dtInc Prem (listProdExpr dtInc b [0, 1, 2, 4])
      (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 2 b) (.factor 4 b))))) := fun b =>
    dt_listProd_cons_strip 0 [1, 2, 4] b _ (by decide)
      (dt_listProd_cons_strip 1 [2, 4] b _ (by decide) (dt_listProd2_eq 2 4 b))
  have hP' : (([0, 1, 2, 4] : List (Fin 5)).toFinset, boundaryLegs dtInc {0, 1, 2, 4}) ∈ Prem := by
    simpa [dtPrem] using hP
  have hbase := GenInvTNEq.premiseSwap_list (inc := dtInc) (Prem := Prem)
    [0, 1, 2, 4] (boundaryLegs dtInc {0, 1, 2, 4}) (by decide) hP' (by decide)
  have hW : (([0, 1, 2, 4] : List (Fin 5)).toFinset.biUnion dtInc) \ boundaryLegs dtInc {0, 1, 2, 4} =
      {0, 1, 2, 4} := by decide
  have hcore : GenInvTNEq dtInc Prem
      (.sumOut {0, 1, 2, 4} (.mul (.factor 0 false) (.mul (.factor 1 false) (.mul (.factor 2 false) (.factor 4 false)))))
      (.sumOut {0, 1, 2, 4} (.mul (.factor 0 true) (.mul (.factor 1 true) (.mul (.factor 2 true) (.factor 4 true))))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact dt_sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma dt_swap_M24 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {3, 4} ∈ Prem) (m : Bool) :
    GenInvTNEq dtInc Prem
      (.sumOut {5} (.mul (.factor 3 m) (.factor 4 m)))
      (.sumOut {5} (.mul (.factor 3 (!m)) (.factor 4 (!m)))) := by
  have hfor : ∀ b : Bool, GenInvTNEq dtInc Prem (listProdExpr dtInc b [3, 4])
      (.cast (by decide) (.mul (.factor 3 b) (.factor 4 b))) := fun b => dt_listProd2_eq 3 4 b
  have hP' : (([3, 4] : List (Fin 5)).toFinset, boundaryLegs dtInc {3, 4}) ∈ Prem := by
    simpa [dtPrem] using hP
  have hbase := GenInvTNEq.premiseSwap_list (inc := dtInc) (Prem := Prem)
    [3, 4] (boundaryLegs dtInc {3, 4}) (by decide) hP' (by decide)
  have hW : (([3, 4] : List (Fin 5)).toFinset.biUnion dtInc) \ boundaryLegs dtInc {3, 4} = {5} := by decide
  have hcore : GenInvTNEq dtInc Prem
      (.sumOut {5} (.mul (.factor 3 false) (.factor 4 false)))
      (.sumOut {5} (.mul (.factor 3 true) (.factor 4 true))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact dt_sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma dt_swap_M27 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 1, 3, 4} ∈ Prem) (m : Bool) :
    GenInvTNEq dtInc Prem
      (.sumOut {0, 3, 4, 5} (.mul (.factor 0 m) (.mul (.factor 1 m) (.mul (.factor 3 m) (.factor 4 m)))))
      (.sumOut {0, 3, 4, 5} (.mul (.factor 0 (!m)) (.mul (.factor 1 (!m)) (.mul (.factor 3 (!m)) (.factor 4 (!m)))))) := by
  have hfor : ∀ b : Bool, GenInvTNEq dtInc Prem (listProdExpr dtInc b [0, 1, 3, 4])
      (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b))))) := fun b =>
    dt_listProd_cons_strip 0 [1, 3, 4] b _ (by decide)
      (dt_listProd_cons_strip 1 [3, 4] b _ (by decide) (dt_listProd2_eq 3 4 b))
  have hP' : (([0, 1, 3, 4] : List (Fin 5)).toFinset, boundaryLegs dtInc {0, 1, 3, 4}) ∈ Prem := by
    simpa [dtPrem] using hP
  have hbase := GenInvTNEq.premiseSwap_list (inc := dtInc) (Prem := Prem)
    [0, 1, 3, 4] (boundaryLegs dtInc {0, 1, 3, 4}) (by decide) hP' (by decide)
  have hW : (([0, 1, 3, 4] : List (Fin 5)).toFinset.biUnion dtInc) \ boundaryLegs dtInc {0, 1, 3, 4} =
      {0, 3, 4, 5} := by decide
  have hcore : GenInvTNEq dtInc Prem
      (.sumOut {0, 3, 4, 5} (.mul (.factor 0 false) (.mul (.factor 1 false) (.mul (.factor 3 false) (.factor 4 false)))))
      (.sumOut {0, 3, 4, 5} (.mul (.factor 0 true) (.mul (.factor 1 true) (.mul (.factor 3 true) (.factor 4 true))))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact dt_sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma dt_swap_M29 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 2, 3, 4} ∈ Prem) (m : Bool) :
    GenInvTNEq dtInc Prem
      (.sumOut {1, 3, 4, 5} (.mul (.factor 0 m) (.mul (.factor 2 m) (.mul (.factor 3 m) (.factor 4 m)))))
      (.sumOut {1, 3, 4, 5} (.mul (.factor 0 (!m)) (.mul (.factor 2 (!m)) (.mul (.factor 3 (!m)) (.factor 4 (!m)))))) := by
  have hfor : ∀ b : Bool, GenInvTNEq dtInc Prem (listProdExpr dtInc b [0, 2, 3, 4])
      (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 2 b) (.mul (.factor 3 b) (.factor 4 b))))) := fun b =>
    dt_listProd_cons_strip 0 [2, 3, 4] b _ (by decide)
      (dt_listProd_cons_strip 2 [3, 4] b _ (by decide) (dt_listProd2_eq 3 4 b))
  have hP' : (([0, 2, 3, 4] : List (Fin 5)).toFinset, boundaryLegs dtInc {0, 2, 3, 4}) ∈ Prem := by
    simpa [dtPrem] using hP
  have hbase := GenInvTNEq.premiseSwap_list (inc := dtInc) (Prem := Prem)
    [0, 2, 3, 4] (boundaryLegs dtInc {0, 2, 3, 4}) (by decide) hP' (by decide)
  have hW : (([0, 2, 3, 4] : List (Fin 5)).toFinset.biUnion dtInc) \ boundaryLegs dtInc {0, 2, 3, 4} =
      {1, 3, 4, 5} := by decide
  have hcore : GenInvTNEq dtInc Prem
      (.sumOut {1, 3, 4, 5} (.mul (.factor 0 false) (.mul (.factor 2 false) (.mul (.factor 3 false) (.factor 4 false)))))
      (.sumOut {1, 3, 4, 5} (.mul (.factor 0 true) (.mul (.factor 2 true) (.mul (.factor 3 true) (.factor 4 true))))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact dt_sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

/-! #### Structural Regrouping & Local Step Rules on `dtState` -/

private lemma dt_group_01 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem (dtState e0 e1 e2 e3 e4)
      (.cast (by decide) (.sumOut Finset.univ (.mul (.mul e0 e1) (.mul e2 (.mul e3 e4))))) := by
  have h := GenInvTNEq.mul_assoc_symm (inc := dtInc) (Prem := Prem) e0 e1 (.mul e2 (.mul e3 e4))
  unfold dtState dtProd
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ h).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

private lemma dt_group_12 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem (dtState e0 e1 e2 e3 e4)
      (.cast (by decide) (.sumOut Finset.univ (.mul (.mul e1 e2) (.mul e0 (.mul e3 e4))))) := by
  have h1 := GenInvTNEq.mul_assoc_symm (inc := dtInc) (Prem := Prem) e1 e2 (.mul e3 e4)
  have h2 := GenInvTNEq.mul_swap_left (inc := dtInc) (Prem := Prem) e0 (.mul e1 e2) (.mul e3 e4)
  have hall : GenInvTNEq dtInc Prem (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))
      (.cast (by decide) (.mul (.mul e1 e2) (.mul e0 (.mul e3 e4)))) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) h1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ h2).trans (GenInvTNEq.cast_cast _ _ _))
  unfold dtState dtProd
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

private lemma dt_group_023 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem (dtState e0 e1 e2 e3 e4)
      (.cast (by decide) (.sumOut Finset.univ (.mul (.mul e0 (.mul e2 e3)) (.mul e1 e4)))) := by
  have h1 := GenInvTNEq.mul_assoc_symm (inc := dtInc) (Prem := Prem) e2 e3 e4
  have h2 := GenInvTNEq.mul_swap_left (inc := dtInc) (Prem := Prem) e1 (.mul e2 e3) e4
  have h3 := GenInvTNEq.mul_assoc_symm (inc := dtInc) (Prem := Prem) e0 (.mul e2 e3) (.mul e1 e4)
  have p1 : GenInvTNEq dtInc Prem (.mul e1 (.mul e2 (.mul e3 e4)))
      (.cast (by decide) (.mul (.mul e2 e3) (.mul e1 e4))) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e1) h1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ h2).trans (GenInvTNEq.cast_cast _ _ _))
  have hall : GenInvTNEq dtInc Prem (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))
      (.cast (by decide) (.mul (.mul e0 (.mul e2 e3)) (.mul e1 e4))) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) p1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _))
  unfold dtState dtProd
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

private lemma dt_group_0124 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem (dtState e0 e1 e2 e3 e4)
      (.cast (by decide) (.sumOut Finset.univ (.mul (.mul e0 (.mul e1 (.mul e2 e4))) e3))) := by
  have h1 := GenInvTNEq.mul_comm (inc := dtInc) (Prem := Prem) e3 e4
  have h2 := GenInvTNEq.mul_assoc_symm (inc := dtInc) (Prem := Prem) e2 e4 e3
  have p1 : GenInvTNEq dtInc Prem (.mul e2 (.mul e3 e4))
      (.cast (by decide) (.mul (.mul e2 e4) e3)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e2) h1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ h2).trans (GenInvTNEq.cast_cast _ _ _))
  have p2 : GenInvTNEq dtInc Prem (.mul e1 (.mul e2 (.mul e3 e4)))
      (.cast (by decide) (.mul (.mul e1 (.mul e2 e4)) e3)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e1) p1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm e1 (.mul e2 e4) e3)).trans
        (GenInvTNEq.cast_cast _ _ _))
  have hall : GenInvTNEq dtInc Prem (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))
      (.cast (by decide) (.mul (.mul e0 (.mul e1 (.mul e2 e4))) e3)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) p2).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm e0 (.mul e1 (.mul e2 e4)) e3)).trans
        (GenInvTNEq.cast_cast _ _ _))
  unfold dtState dtProd
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

private lemma dt_group_34 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem (dtState e0 e1 e2 e3 e4)
      (.cast (by decide) (.sumOut Finset.univ (.mul (.mul e3 e4) (.mul e0 (.mul e1 e2))))) := by
  have p1 : GenInvTNEq dtInc Prem (.mul e1 (.mul e2 (.mul e3 e4)))
      (.cast (by decide) (.mul (.mul e1 e2) (.mul e3 e4))) :=
    GenInvTNEq.mul_assoc_symm e1 e2 (.mul e3 e4)
  have p2 : GenInvTNEq dtInc Prem (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))
      (.cast (by decide) (.mul (.mul e0 (.mul e1 e2)) (.mul e3 e4))) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) p1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm e0 (.mul e1 e2) (.mul e3 e4))).trans
        (GenInvTNEq.cast_cast _ _ _))
  have hall : GenInvTNEq dtInc Prem (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))
      (.cast (by decide) (.mul (.mul e3 e4) (.mul e0 (.mul e1 e2)))) :=
    p2.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_comm _ _)).trans (GenInvTNEq.cast_cast _ _ _))
  unfold dtState dtProd
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

private lemma dt_group_0134 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem (dtState e0 e1 e2 e3 e4)
      (.cast (by decide) (.sumOut Finset.univ (.mul (.mul (.mul e0 (.mul e3 e4)) e1) e2))) := by
  have h1 := GenInvTNEq.mul_comm (inc := dtInc) (Prem := Prem) e2 (.mul e3 e4)
  have h2 := GenInvTNEq.mul_swap_left (inc := dtInc) (Prem := Prem) e1 (.mul e3 e4) e2
  have h3 := GenInvTNEq.mul_assoc_symm (inc := dtInc) (Prem := Prem) (.mul e3 e4) e1 e2
  have p1 : GenInvTNEq dtInc Prem (.mul e1 (.mul e2 (.mul e3 e4)))
      (.cast (by decide) (.mul (.mul (.mul e3 e4) e1) e2)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e1) h1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (h2.trans ((GenInvTNEq.cast_congr _ h3).trans
        (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
  have p2 : GenInvTNEq dtInc Prem (.mul e0 (.mul (.mul (.mul e3 e4) e1) e2))
      (.cast (by decide) (.mul (.mul e0 (.mul (.mul e3 e4) e1)) e2)) :=
    GenInvTNEq.mul_assoc_symm e0 (.mul (.mul e3 e4) e1) e2
  have p3 : GenInvTNEq dtInc Prem (.mul e0 (.mul (.mul e3 e4) e1))
      (.cast (by decide) (.mul (.mul e0 (.mul e3 e4)) e1)) :=
    GenInvTNEq.mul_assoc_symm e0 (.mul e3 e4) e1
  have p4 : GenInvTNEq dtInc Prem (.mul (.mul e0 (.mul (.mul e3 e4) e1)) e2)
      (.cast (by decide) (.mul (.mul (.mul e0 (.mul e3 e4)) e1) e2)) :=
    (GenInvTNEq.mul_congr p3 (GenInvTNEq.refl e2)).trans (GenInvTNEq.mul_cast_left _ _ _)
  have hall : GenInvTNEq dtInc Prem (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))
      (.cast (by decide) (.mul (.mul (.mul e0 (.mul e3 e4)) e1) e2)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) p1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (p2.trans ((GenInvTNEq.cast_congr _ p4).trans
        (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
  unfold dtState dtProd
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

private lemma dt_group_0234 {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1))
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3))
    (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem (dtState e0 e1 e2 e3 e4)
      (.cast (by decide) (.sumOut Finset.univ (.mul (.mul e0 (.mul e2 (.mul e3 e4))) e1))) := by
  have h1 := GenInvTNEq.mul_comm (inc := dtInc) (Prem := Prem) e1 (.mul e2 (.mul e3 e4))
  have h2 := GenInvTNEq.mul_assoc_symm (inc := dtInc) (Prem := Prem) e0 (.mul e2 (.mul e3 e4)) e1
  have hall : GenInvTNEq dtInc Prem (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))
      (.cast (by decide) (.mul (.mul e0 (.mul e2 (.mul e3 e4))) e1)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) h1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ h2).trans (GenInvTNEq.cast_cast _ _ _))
  unfold dtState dtProd
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

/-- Step Rule M23 (plain): flip `(h, x, y, v)` on `dtState`. -/
private lemma dt_step_M23_plain {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 1, 2, 4} ∈ Prem) (m : Bool) (e3 : TNExpr dtInc (dtInc 3)) :
    GenInvTNEq dtInc Prem
      (dtState (.factor 0 m) (.factor 1 m) (.factor 2 m) e3 (.factor 4 m))
      (dtState (.factor 0 (!m)) (.factor 1 (!m)) (.factor 2 (!m)) e3 (.factor 4 (!m))) :=
  (dt_group_0124 _ _ _ e3 _).trans
    ((dt_sumOut_univ_local_left (by decide) {0, 1, 2, 4} (by decide) _ (dt_swap_M23 hP m)).trans
      (dt_group_0124 _ _ _ e3 _).symm)

/-- Step Rule M13 (outside `e1`): flip `(h, y, u)` for ANY `e1` (including `dtXOp l r`!). -/
private lemma dt_step_M13_ext {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 2, 3} ∈ Prem) (m : Bool)
    (e1 : TNExpr dtInc (dtInc 1)) (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem
      (dtState (.factor 0 m) e1 (.factor 2 m) (.factor 3 m) e4)
      (dtState (.factor 0 (!m)) e1 (.factor 2 (!m)) (.factor 3 (!m)) e4) :=
  (dt_group_023 _ e1 _ _ e4).trans
    ((dt_sumOut_univ_local_left (by decide) {1, 3} (by decide) _ (dt_swap_M13 hP m)).trans
      (dt_group_023 _ e1 _ _ e4).symm)

/-- Step Rule M29 (outside `e1`): flip `(h, y, u, v)` for ANY `e1` (including `dtXOp l r`!). -/
private lemma dt_step_M29_ext {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 2, 3, 4} ∈ Prem) (m : Bool) (e1 : TNExpr dtInc (dtInc 1)) :
    GenInvTNEq dtInc Prem
      (dtState (.factor 0 m) e1 (.factor 2 m) (.factor 3 m) (.factor 4 m))
      (dtState (.factor 0 (!m)) e1 (.factor 2 (!m)) (.factor 3 (!m)) (.factor 4 (!m))) :=
  (dt_group_0234 _ e1 _ _ _).trans
    ((dt_sumOut_univ_local_left (by decide) {1, 3, 4, 5} (by decide) _ (dt_swap_M29 hP m)).trans
      (dt_group_0234 _ e1 _ _ _).symm)

/-- Step Rule M24 (outside `e0, e1, e2`): flip `(u, v)` for ANY `e0, e1, e2`. -/
private lemma dt_step_M24_ext {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {3, 4} ∈ Prem) (m : Bool)
    (e0 : TNExpr dtInc (dtInc 0)) (e1 : TNExpr dtInc (dtInc 1)) (e2 : TNExpr dtInc (dtInc 2)) :
    GenInvTNEq dtInc Prem
      (dtState e0 e1 e2 (.factor 3 m) (.factor 4 m))
      (dtState e0 e1 e2 (.factor 3 (!m)) (.factor 4 (!m))) :=
  (dt_group_34 e0 e1 e2 _ _).trans
    ((dt_sumOut_univ_local_left (by decide) {5} (by decide) _ (dt_swap_M24 hP m)).trans
      (dt_group_34 e0 e1 e2 _ _).symm)

/-- Step Rule M3 (left of `G_{x₁}`): pull `h` and `sumOut {0}` into the LEFT side of `dtXOp`! -/
private lemma dt_step_M3_left {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 1} ∈ Prem) (m r : Bool)
    (e2 : TNExpr dtInc (dtInc 2)) (e3 : TNExpr dtInc (dtInc 3)) (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem
      (dtState (.factor 0 m) (dtXOp m r) e2 e3 e4)
      (dtState (.factor 0 (!m)) (dtXOp (!m) r) e2 e3 e4) := by
  have hlocal : GenInvTNEq dtInc Prem
      (.sumOut {0} (.mul (.factor 0 m) (dtXOp m r)))
      (.sumOut {0} (.mul (.factor 0 (!m)) (dtXOp (!m) r))) := by
    have hpull : ∀ b : Bool,
        GenInvTNEq dtInc Prem
          (.sumOut {0} (.mul (.factor 0 b) (dtXOp b r)))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {2}) (S₁ := ({1, 3, 4} : Finset (Fin 6))) (S₂ := {2})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.sumOut {0} (.mul (.factor 0 b) (.factor 1 b))))
              (dtFac1 true) (dtFac1 r))) := fun b => by
      have hm1 : GenInvTNEq dtInc Prem (.mul (.factor 0 b) (dtXOp b r))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {2}) (S₁ := {0, 1, 3, 4}) (S₂ := {2})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.mul (.factor 0 b) (.factor 1 b)))
              (dtFac1 true) (dtFac1 r))) := by
        unfold dtXOp
        have hg := GenInvTNEq.genInv_mul_left (inc := dtInc) (Prem := Prem)
          (U := dtInc 0) (S₁ := {0}) (S₂ := {2}) (R := {0}) (C := {2})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.factor 0 b) (dtFac1 b) (dtFac1 true) (dtFac1 r)
        have hstep := (GenInvTNEq.mul_cast_right (by decide : ({0} : Finset (Fin 6)) ∪ {2} = dtInc 1) _ _).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have htr := dt_genInvContr_cast_S1 (Prem := Prem) (S₁ := dtInc 0 ∪ {0}) (S₁' := {0, 1, 3, 4}) (S₂ := {2})
          (R := {0}) (C := {2}) (T := dtInc 0 ∪ dtInc 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (Finset.union_assoc (dtInc 0) {0} {2}).symm (.mul (.factor 0 b) (dtFac1 b)))
          (dtFac1 true) (dtFac1 r)
        have hstrip : GenInvTNEq dtInc Prem (S := ({0, 1, 3, 4} : Finset (Fin 6)) ∪ {2})
            (.cast (by decide) (.cast (Finset.union_assoc (dtInc 0) {0} {2}).symm (.mul (.factor 0 b) (dtFac1 b))))
            (.cast (by decide) (.mul (.factor 0 b) (.factor 1 b))) := by
          unfold dtFac1
          exact (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_right _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans htr).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hstrip (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      have hs1 := (GenInvTNEq.sumOut_congr {0} hm1).trans (GenInvTNEq.sumOut_cast _ _ _)
      have hs2 := GenInvTNEq.genInv_sumOut_left (inc := dtInc) (Prem := Prem)
        (S₁ := {0, 1, 3, 4}) (S₂ := {2}) (R := {0}) (C := {2})
        (by decide) (by decide) (by decide) (by decide) {0} (by decide) (by decide)
        (.cast (by decide : dtInc 0 ∪ dtInc 1 = ({0, 1, 3, 4} : Finset (Fin 6)) ∪ {2})
          (.mul (.factor 0 b) (.factor 1 b)))
        (dtFac1 true) (dtFac1 r)
      have hstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
      have htr := dt_genInvContr_cast_S1 (Prem := Prem) (S₁ := ({0, 1, 3, 4} : Finset (Fin 6)) \ {0})
        (S₁' := {1, 3, 4}) (S₂ := {2}) (R := {0}) (C := {2}) (T := (dtInc 0 ∪ dtInc 1) \ {0})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (.cast (by decide : (({0, 1, 3, 4} : Finset (Fin 6)) ∪ {2}) \ {0} =
            (({0, 1, 3, 4} : Finset (Fin 6)) \ {0}) ∪ {2})
          (.sumOut {0} (.cast (by decide : dtInc 0 ∪ dtInc 1 = ({0, 1, 3, 4} : Finset (Fin 6)) ∪ {2})
            (.mul (.factor 0 b) (.factor 1 b)))))
        (dtFac1 true) (dtFac1 r)
      have hcastIn : GenInvTNEq dtInc Prem (S := ({1, 3, 4} : Finset (Fin 6)) ∪ {2})
          (.cast (by decide) (.cast (by decide : (({0, 1, 3, 4} : Finset (Fin 6)) ∪ {2}) \ {0} =
              (({0, 1, 3, 4} : Finset (Fin 6)) \ {0}) ∪ {2})
            (.sumOut {0} (.cast (by decide : dtInc 0 ∪ dtInc 1 = ({0, 1, 3, 4} : Finset (Fin 6)) ∪ {2})
              (.mul (.factor 0 b) (.factor 1 b))))))
          (.cast (by decide) (.sumOut {0} (.mul (.factor 0 b) (.factor 1 b)))) :=
        (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
      exact (hstep.trans htr).trans
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hcastIn (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
    exact (hpull m).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        (GenInvTNEq.cast_congr _ (dt_swap_M3 hP m)) (GenInvTNEq.refl _) (GenInvTNEq.refl _))).trans
        (hpull (!m)).symm)
  exact (dt_group_01 _ _ e2 e3 e4).trans
    ((dt_sumOut_univ_local_left (by decide) {0} (by decide) _ hlocal).trans
      (dt_group_01 _ _ e2 e3 e4).symm)

/-- Step Rule M6 (right of `G_{x₁}`): pull `y` and `sumOut {2}` into the RIGHT side of `dtXOp`! -/
private lemma dt_step_M6_right {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {1, 2} ∈ Prem) (l m : Bool)
    (e0 : TNExpr dtInc (dtInc 0)) (e3 : TNExpr dtInc (dtInc 3)) (e4 : TNExpr dtInc (dtInc 4)) :
    GenInvTNEq dtInc Prem
      (dtState e0 (dtXOp l m) (.factor 2 m) e3 e4)
      (dtState e0 (dtXOp l (!m)) (.factor 2 (!m)) e3 e4) := by
  have hlocal : GenInvTNEq dtInc Prem
      (.sumOut {2} (.mul (dtXOp l m) (.factor 2 m)))
      (.sumOut {2} (.mul (dtXOp l (!m)) (.factor 2 (!m)))) := by
    have hpull : ∀ b : Bool,
        GenInvTNEq dtInc Prem
          (.sumOut {2} (.mul (dtXOp l b) (.factor 2 b)))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {2}) (S₁ := {0}) (S₂ := {1})
              (by decide) (by decide) (by decide) (by decide)
              (dtFac1 l) (dtFac1 true)
              (.cast (by decide) (.sumOut {2} (.mul (.factor 1 b) (.factor 2 b)))))) := fun b => by
      have hm1 : GenInvTNEq dtInc Prem (.mul (dtXOp l b) (.factor 2 b))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {2}) (S₁ := {0}) (S₂ := {1, 2})
              (by decide) (by decide) (by decide) (by decide)
              (dtFac1 l) (dtFac1 true)
              (.cast (by decide) (.mul (.factor 1 b) (.factor 2 b))))) := by
        unfold dtXOp
        have hg := GenInvTNEq.genInv_mul_right (inc := dtInc) (Prem := Prem)
          (S₁ := {0}) (S₂ := {2}) (V := dtInc 2) (R := {0}) (C := {2})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (dtFac1 l) (dtFac1 true) (dtFac1 b) (.factor 2 b)
        have hstep := (GenInvTNEq.mul_cast_left (by decide : ({0} : Finset (Fin 6)) ∪ {2} = dtInc 1) _ _).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have htr := dt_genInvContr_cast_S2 (Prem := Prem) (S₁ := {0}) (S₂ := {2} ∪ dtInc 2) (S₂' := {1, 2})
          (R := {0}) (C := {2}) (T := dtInc 1 ∪ dtInc 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (dtFac1 l) (dtFac1 true)
          (.cast (Finset.union_assoc {0} {2} (dtInc 2)) (.mul (dtFac1 b) (.factor 2 b)))
        have hstrip : GenInvTNEq dtInc Prem (S := ({0} : Finset (Fin 6)) ∪ {1, 2})
            (.cast (by decide) (.cast (Finset.union_assoc {0} {2} (dtInc 2)) (.mul (dtFac1 b) (.factor 2 b))))
            (.cast (by decide) (.mul (.factor 1 b) (.factor 2 b))) := by
          unfold dtFac1
          exact (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_left _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans htr).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) hstrip))
      have hs1 := (GenInvTNEq.sumOut_congr {2} hm1).trans (GenInvTNEq.sumOut_cast _ _ _)
      have hs2 := GenInvTNEq.genInv_sumOut_right (inc := dtInc) (Prem := Prem)
        (S₁ := {0}) (S₂ := {1, 2}) (R := {0}) (C := {2})
        (by decide) (by decide) (by decide) (by decide) {2} (by decide) (by decide)
        (dtFac1 l) (dtFac1 true)
        (.cast (by decide : dtInc 1 ∪ dtInc 2 = ({0} : Finset (Fin 6)) ∪ {1, 2})
          (.mul (.factor 1 b) (.factor 2 b)))
      have hstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
      have htr := dt_genInvContr_cast_S2 (Prem := Prem) (S₁ := {0}) (S₂ := ({1, 2} : Finset (Fin 6)) \ {2})
        (S₂' := {1}) (R := {0}) (C := {2}) (T := (dtInc 1 ∪ dtInc 2) \ {2})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (dtFac1 l) (dtFac1 true)
        (.cast (by decide : (({0} : Finset (Fin 6)) ∪ {1, 2}) \ {2} =
            ({0} : Finset (Fin 6)) ∪ ({1, 2} \ {2}))
          (.sumOut {2} (.cast (by decide : dtInc 1 ∪ dtInc 2 = ({0} : Finset (Fin 6)) ∪ {1, 2})
            (.mul (.factor 1 b) (.factor 2 b)))))
      have hcastIn : GenInvTNEq dtInc Prem (S := ({0} : Finset (Fin 6)) ∪ {1})
          (.cast (by decide) (.cast (by decide : (({0} : Finset (Fin 6)) ∪ {1, 2}) \ {2} =
              ({0} : Finset (Fin 6)) ∪ ({1, 2} \ {2}))
            (.sumOut {2} (.cast (by decide : dtInc 1 ∪ dtInc 2 = ({0} : Finset (Fin 6)) ∪ {1, 2})
              (.mul (.factor 1 b) (.factor 2 b))))))
          (.cast (by decide) (.sumOut {2} (.mul (.factor 1 b) (.factor 2 b)))) :=
        (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
      exact (hstep.trans htr).trans
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) hcastIn))
    exact (hpull m).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _)
        (GenInvTNEq.cast_congr _ (dt_swap_M6 hP m)))).trans (hpull (!m)).symm)
  exact (dt_group_12 e0 _ _ e3 e4).trans
    ((dt_sumOut_univ_local_left (by decide) {2} (by decide) _ hlocal).trans
      (dt_group_12 e0 _ _ e3 e4).symm)

/-- Step Rule M27 (left of `G_{x₁}`): pull `h * u * v` and `sumOut {0, 3, 4, 5}` into the LEFT side of `dtXOp`! -/
private lemma dt_step_M27_left {Prem : Finset (Finset (Fin 5) × Finset (Fin 6))}
    (hP : dtPrem {0, 1, 3, 4} ∈ Prem) (m r : Bool) (e2 : TNExpr dtInc (dtInc 2)) :
    GenInvTNEq dtInc Prem
      (dtState (.factor 0 m) (dtXOp m r) e2 (.factor 3 m) (.factor 4 m))
      (dtState (.factor 0 (!m)) (dtXOp (!m) r) e2 (.factor 3 (!m)) (.factor 4 (!m))) := by
  have hlocal : GenInvTNEq dtInc Prem
      (.sumOut {0, 3, 4, 5} (.mul (.mul (.factor 0 m) (.mul (.factor 3 m) (.factor 4 m))) (dtXOp m r)))
      (.sumOut {0, 3, 4, 5} (.mul (.mul (.factor 0 (!m)) (.mul (.factor 3 (!m)) (.factor 4 (!m)))) (dtXOp (!m) r))) := by
    have hpull : ∀ b : Bool,
        GenInvTNEq dtInc Prem
          (.sumOut {0, 3, 4, 5} (.mul (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 4 b))) (dtXOp b r)))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {2}) (S₁ := {1}) (S₂ := {2})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide)
                (.sumOut {0, 3, 4, 5} (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b))))))
              (dtFac1 true) (dtFac1 r))) := fun b => by
      have hm1 : GenInvTNEq dtInc Prem
          (.mul (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 4 b))) (dtXOp b r))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {2}) (S₁ := {0, 1, 3, 4, 5}) (S₂ := {2})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b)))))
              (dtFac1 true) (dtFac1 r))) := by
        unfold dtXOp
        have hg := GenInvTNEq.genInv_mul_left (inc := dtInc) (Prem := Prem)
          (U := dtInc 0 ∪ (dtInc 3 ∪ dtInc 4)) (S₁ := {0}) (S₂ := {2}) (R := {0}) (C := {2})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 4 b))) (dtFac1 b) (dtFac1 true) (dtFac1 r)
        have hstep := (GenInvTNEq.mul_cast_right (by decide : ({0} : Finset (Fin 6)) ∪ {2} = dtInc 1) _ _).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have htr := dt_genInvContr_cast_S1 (Prem := Prem) (S₁ := (dtInc 0 ∪ (dtInc 3 ∪ dtInc 4)) ∪ {0})
          (S₁' := {0, 1, 3, 4, 5}) (S₂ := {2}) (R := {0}) (C := {2})
          (T := (dtInc 0 ∪ (dtInc 3 ∪ dtInc 4)) ∪ dtInc 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (Finset.union_assoc (dtInc 0 ∪ (dtInc 3 ∪ dtInc 4)) {0} {2}).symm
            (.mul (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 4 b))) (dtFac1 b)))
          (dtFac1 true) (dtFac1 r)
        have hreord : GenInvTNEq dtInc Prem (S := ({0, 1, 3, 4, 5} : Finset (Fin 6)) ∪ {2})
            (.cast (by decide)
              (.cast (Finset.union_assoc (dtInc 0 ∪ (dtInc 3 ∪ dtInc 4)) {0} {2}).symm
                (.mul (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 4 b))) (dtFac1 b))))
            (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b))))) := by
          unfold dtFac1
          have r1 : GenInvTNEq dtInc Prem
              (.mul (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 4 b)))
                (.cast (by decide : dtInc 1 = ({0} : Finset (Fin 6)) ∪ {2}) (.factor 1 b)))
              (.cast (by decide) (.mul (.factor 0 b) (.mul (.mul (.factor 3 b) (.factor 4 b)) (.factor 1 b)))) :=
            (GenInvTNEq.mul_cast_right _ _ _).trans
              ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
          have r2 : GenInvTNEq dtInc Prem
              (.mul (.factor 0 b) (.mul (.mul (.factor 3 b) (.factor 4 b)) (.factor 1 b)))
              (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b))))) :=
            (GenInvTNEq.mul_congr (GenInvTNEq.refl _) (GenInvTNEq.mul_comm _ _)).trans
              (GenInvTNEq.mul_cast_right _ _ _)
          exact (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (r1.trans ((GenInvTNEq.cast_congr _ r2).trans
              (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans htr).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hreord (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      have hs1 := (GenInvTNEq.sumOut_congr {0, 3, 4, 5} hm1).trans (GenInvTNEq.sumOut_cast _ _ _)
      have hs2 := GenInvTNEq.genInv_sumOut_left (inc := dtInc) (Prem := Prem)
        (S₁ := {0, 1, 3, 4, 5}) (S₂ := {2}) (R := {0}) (C := {2})
        (by decide) (by decide) (by decide) (by decide) {0, 3, 4, 5} (by decide) (by decide)
        (.cast (by decide : dtInc 0 ∪ (dtInc 1 ∪ (dtInc 3 ∪ dtInc 4)) = ({0, 1, 3, 4, 5} : Finset (Fin 6)) ∪ {2})
          (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b)))))
        (dtFac1 true) (dtFac1 r)
      have hstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
      have htr := dt_genInvContr_cast_S1 (Prem := Prem) (S₁ := ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0, 3, 4, 5})
        (S₁' := {1}) (S₂ := {2}) (R := {0}) (C := {2})
        (T := ((dtInc 0 ∪ (dtInc 3 ∪ dtInc 4)) ∪ dtInc 1) \ {0, 3, 4, 5})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (.cast (by decide : (({0, 1, 3, 4, 5} : Finset (Fin 6)) ∪ {2}) \ {0, 3, 4, 5} =
            (({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0, 3, 4, 5}) ∪ {2})
          (.sumOut {0, 3, 4, 5}
            (.cast (by decide : dtInc 0 ∪ (dtInc 1 ∪ (dtInc 3 ∪ dtInc 4)) = ({0, 1, 3, 4, 5} : Finset (Fin 6)) ∪ {2})
              (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b)))))))
        (dtFac1 true) (dtFac1 r)
      have hcastIn : GenInvTNEq dtInc Prem (S := ({1} : Finset (Fin 6)) ∪ {2})
          (.cast (by decide) (.cast (by decide : (({0, 1, 3, 4, 5} : Finset (Fin 6)) ∪ {2}) \ {0, 3, 4, 5} =
              (({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0, 3, 4, 5}) ∪ {2})
            (.sumOut {0, 3, 4, 5}
              (.cast (by decide : dtInc 0 ∪ (dtInc 1 ∪ (dtInc 3 ∪ dtInc 4)) = ({0, 1, 3, 4, 5} : Finset (Fin 6)) ∪ {2})
                (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b))))))))
          (.cast (by decide) (.sumOut {0, 3, 4, 5}
            (.mul (.factor 0 b) (.mul (.factor 1 b) (.mul (.factor 3 b) (.factor 4 b)))))) :=
        (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
      exact (hstep.trans htr).trans
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hcastIn (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
    exact (hpull m).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        (GenInvTNEq.cast_congr _ (dt_swap_M27 hP m)) (GenInvTNEq.refl _) (GenInvTNEq.refl _))).trans
        (hpull (!m)).symm)
  exact (dt_group_0134 _ _ e2 _ _).trans
    ((dt_sumOut_univ_local_left (by decide) {0, 3, 4, 5} (by decide) _ hlocal).trans
      (dt_group_0134 _ _ e2 _ _).symm)

/-- **HEADLINE THEOREM 2a.1 — Pure Syntactic `GenInvTNEq` Proof of Double-Triangle Orbit 2
(`dt_orbit2_genInvTNEq`):**
Derives `fullExpr dtInc false ≈ fullExpr dtInc true` in 8 explicit syntactic steps inside the
pure 3-axiom equational calculus `GenInvTNEq` using ONLY **ONE** generalized inverse (`dtXOp`
on wire `x = 1`, `R = {0}, C = {2}`) — ZERO `ofSignedAlg`, ZERO `HyperTNEntails`, ZERO subtraction! -/
theorem dt_orbit2_genInvTNEq :
    GenInvTNEq dtInc dtOrbit2 (fullExpr dtInc false) (fullExpr dtInc true) := by
  have hM3  : dtPrem {0, 1} ∈ dtOrbit2 := by simp [dtOrbit2]
  have hM6  : dtPrem {1, 2} ∈ dtOrbit2 := by simp [dtOrbit2]
  have hM13 : dtPrem {0, 2, 3} ∈ dtOrbit2 := by simp [dtOrbit2]
  have hM23 : dtPrem {0, 1, 2, 4} ∈ dtOrbit2 := by simp [dtOrbit2]
  have hM27 : dtPrem {0, 1, 3, 4} ∈ dtOrbit2 := by simp [dtOrbit2]
  have hM29 : dtPrem {0, 2, 3, 4} ∈ dtOrbit2 := by simp [dtOrbit2]
  -- Step 0: `(0, 0, 0, 0, 0)`
  have s0 := fullExpr_eq_dtState dtOrbit2 false
  -- Step 1: M23 → `(1, 1, 1, 0, 1)`
  have s1 := dt_step_M23_plain hM23 false (.factor 3 false)
  -- Step 2: expand `x₁ = x₁ G_{x₁} x₁` → `(1, (1, 1), 1, 0, 1)`
  have s2 := dtState_congr (GenInvTNEq.refl (.factor 0 true)) (dtXOp_self dtOrbit2).symm
    (GenInvTNEq.refl (.factor 2 true)) (GenInvTNEq.refl (.factor 3 false)) (GenInvTNEq.refl (.factor 4 true))
  -- Step 3: M3 on left of `G_{x₁}` → `(0, (0, 1), 1, 0, 1)`
  have s3 := dt_step_M3_left hM3 true true (.factor 2 true) (.factor 3 false) (.factor 4 true)
  -- Step 4: M6 on right of `G_{x₁}` → `(0, (0, 0), 0, 0, 1)`
  have s4 := dt_step_M6_right hM6 false true (.factor 0 false) (.factor 3 false) (.factor 4 true)
  -- Step 5: M13 outside `dtXOp` → `(1, (0, 0), 1, 1, 1)`
  have s5 := dt_step_M13_ext hM13 false (dtXOp false false) (.factor 4 true)
  -- Step 6: M29 outside `dtXOp` → `(0, (0, 0), 0, 0, 0)`
  have s6 := dt_step_M29_ext hM29 true (dtXOp false false)
  -- Step 7: M27 on left of `G_{x₁}` → `(1, (1, 0), 0, 1, 1)`
  have s7 := dt_step_M27_left hM27 false false (.factor 2 false)
  -- Step 8: M6 on right of `G_{x₁}` → `(1, (1, 1), 1, 1, 1)`
  have s8 := dt_step_M6_right hM6 true false (.factor 0 true) (.factor 3 true) (.factor 4 true)
  -- Step 9: collapse `x₁ G_{x₁} x₁ = x₁` → `(1, 1, 1, 1, 1)` = `fullExpr true`
  have s9 := dtState_congr (GenInvTNEq.refl (.factor 0 true)) (dtXOp_self dtOrbit2)
    (GenInvTNEq.refl (.factor 2 true)) (GenInvTNEq.refl (.factor 3 true)) (GenInvTNEq.refl (.factor 4 true))
  have sEnd := (fullExpr_eq_dtState dtOrbit2 true).symm
  exact s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans sEnd)))))))))

/-- **HEADLINE THEOREM 2a.2 — Pure Syntactic `GenInvTNEq` Proof of Double-Triangle Orbit 1
(`dt_orbit1_genInvTNEq`):**
Derives `fullExpr dtInc false ≈ fullExpr dtInc true` inside pure syntactic `GenInvTNEq` on
`dtOrbit1 = {3, 6, 13, 23, 24, 29}` (replacing Step 7's M27 by M3 + M24) — ZERO `ofSignedAlg`,
ZERO `HyperTNEntails`, ZERO subtraction! -/
theorem dt_orbit1_genInvTNEq :
    GenInvTNEq dtInc dtOrbit1 (fullExpr dtInc false) (fullExpr dtInc true) := by
  have hM3  : dtPrem {0, 1} ∈ dtOrbit1 := by simp [dtOrbit1]
  have hM6  : dtPrem {1, 2} ∈ dtOrbit1 := by simp [dtOrbit1]
  have hM13 : dtPrem {0, 2, 3} ∈ dtOrbit1 := by simp [dtOrbit1]
  have hM23 : dtPrem {0, 1, 2, 4} ∈ dtOrbit1 := by simp [dtOrbit1]
  have hM24 : dtPrem {3, 4} ∈ dtOrbit1 := by simp [dtOrbit1]
  have hM29 : dtPrem {0, 2, 3, 4} ∈ dtOrbit1 := by simp [dtOrbit1]
  have s0 := fullExpr_eq_dtState dtOrbit1 false
  have s1 := dt_step_M23_plain hM23 false (.factor 3 false)
  have s2 := dtState_congr (GenInvTNEq.refl (.factor 0 true)) (dtXOp_self dtOrbit1).symm
    (GenInvTNEq.refl (.factor 2 true)) (GenInvTNEq.refl (.factor 3 false)) (GenInvTNEq.refl (.factor 4 true))
  have s3 := dt_step_M3_left hM3 true true (.factor 2 true) (.factor 3 false) (.factor 4 true)
  have s4 := dt_step_M6_right hM6 false true (.factor 0 false) (.factor 3 false) (.factor 4 true)
  have s5 := dt_step_M13_ext hM13 false (dtXOp false false) (.factor 4 true)
  have s6 := dt_step_M29_ext hM29 true (dtXOp false false)
  -- Step 7a: M3 on left of `G_{x₁}` → `(1, (1, 0), 0, 0, 0)`
  have s7a := dt_step_M3_left hM3 false false (.factor 2 false) (.factor 3 false) (.factor 4 false)
  -- Step 7b: M24 outside `dtXOp` → `(1, (1, 0), 0, 1, 1)`
  have s7b := dt_step_M24_ext hM24 false (.factor 0 true) (dtXOp true false) (.factor 2 false)
  have s8 := dt_step_M6_right hM6 true false (.factor 0 true) (.factor 3 true) (.factor 4 true)
  have s9 := dtState_congr (GenInvTNEq.refl (.factor 0 true)) (dtXOp_self dtOrbit1)
    (GenInvTNEq.refl (.factor 2 true)) (GenInvTNEq.refl (.factor 3 true)) (GenInvTNEq.refl (.factor 4 true))
  have sEnd := (fullExpr_eq_dtState dtOrbit1 true).symm
  exact s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7a.trans (s7b.trans (s8.trans (s9.trans sEnd))))))))))

/-! ### 2a.3. No `AffRel` Twin on Double-Triangle Orbits 2 & 1 -/

/-- **No `AffRel` Twin on Double-Triangle Orbit 2 (`dt_orbit2_no_affRel_twin`):**
Over ANY family of additive abelian groups `G : Fin 6 → Type`, NO Mal'cev-closed (`IsMalcev`)
affine-relation twin `(R₁, R₂)` can match `dtOrbit2` while separating `evalSubAffRel dtInc · univ ∅`! -/
theorem dt_orbit2_no_affRel_twin {G : Fin 6 → Type} [∀ l, AddCommGroup (G l)]
    (R₁ R₂ : ∀ e : Fin 5, AffRelTensor G (dtInc e))
    (hM₁ : ∀ e, IsMalcev (R₁ e)) (hM₂ : ∀ e, IsMalcev (R₂ e))
    (hPrem : ∀ p ∈ dtOrbit2, evalSubAffRel dtInc R₁ p.1 p.2 = evalSubAffRel dtInc R₂ p.1 p.2) :
    evalSubAffRel dtInc R₁ Finset.univ ∅ = evalSubAffRel dtInc R₂ Finset.univ ∅ := by
  have hEq := GenInvTNEq.sound_affRel hM₁ hM₂ hPrem dt_orbit2_genInvTNEq
  unfold fullExpr at hEq
  rw [evalAffRel_subExpr dtInc R₁ R₂ Finset.univ ∅ (Finset.empty_subset _) false,
      evalAffRel_subExpr dtInc R₁ R₂ Finset.univ ∅ (Finset.empty_subset _) true] at hEq
  exact hEq

/-- **No `AffRel` Twin on Double-Triangle Orbit 1 (`dt_orbit1_no_affRel_twin`):** -/
theorem dt_orbit1_no_affRel_twin {G : Fin 6 → Type} [∀ l, AddCommGroup (G l)]
    (R₁ R₂ : ∀ e : Fin 5, AffRelTensor G (dtInc e))
    (hM₁ : ∀ e, IsMalcev (R₁ e)) (hM₂ : ∀ e, IsMalcev (R₂ e))
    (hPrem : ∀ p ∈ dtOrbit1, evalSubAffRel dtInc R₁ p.1 p.2 = evalSubAffRel dtInc R₂ p.1 p.2) :
    evalSubAffRel dtInc R₁ Finset.univ ∅ = evalSubAffRel dtInc R₂ Finset.univ ∅ := by
  have hEq := GenInvTNEq.sound_affRel hM₁ hM₂ hPrem dt_orbit1_genInvTNEq
  unfold fullExpr at hEq
  rw [evalAffRel_subExpr dtInc R₁ R₂ Finset.univ ∅ (Finset.empty_subset _) false,
      evalAffRel_subExpr dtInc R₁ R₂ Finset.univ ∅ (Finset.empty_subset _) true] at hEq
  exact hEq

/-! ### 2a.4. Explicit Field-Generic Open-Sandwich + 1-Inner-Inverse Matrix Theorem -/

private lemma m127_prod_univ5 {K : Type} [CommMonoid K]
    (f : ↥(Finset.univ : Finset (Fin 5)) → K) :
    (∏ e : ↥(Finset.univ : Finset (Fin 5)), f e) =
      f ⟨0, Finset.mem_univ _⟩ * f ⟨1, Finset.mem_univ _⟩ * f ⟨2, Finset.mem_univ _⟩ *
      f ⟨3, Finset.mem_univ _⟩ * f ⟨4, Finset.mem_univ _⟩ := by
  have h : (∏ e : ↥(Finset.univ : Finset (Fin 5)), f e) = ∏ e : Fin 5, f ⟨e, Finset.mem_univ _⟩ :=
    Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) _ _ (fun _ => rfl)
  rw [h, Fin.prod_univ_five]

private lemma m127_prod_sub2 {α K : Type} [DecidableEq α] [CommMonoid K]
    {a b : α} (hab : a ≠ b) (f : ↥({a, b} : Finset α) → K) :
    (∏ e : ↥({a, b} : Finset α), f e) = f ⟨a, by simp⟩ * f ⟨b, by simp⟩ := by
  let e : Bool ≃ ↥({a, b} : Finset α) :=
    { toFun := fun x => if x then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun x => decide (x.1 = a)
      left_inv := fun x => by cases x <;> simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hab.symm] }
  rw [← Equiv.prod_comp e, Fintype.prod_bool]; rfl

private lemma m127_prod_sub3 {α K : Type} [DecidableEq α] [CommMonoid K]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ↥({a, b, c} : Finset α) → K) :
    (∏ e : ↥({a, b, c} : Finset α), f e) =
      f ⟨a, by simp⟩ * f ⟨b, by simp⟩ * f ⟨c, by simp⟩ := by
  let e : Fin 3 ≃ ↥({a, b, c} : Finset α) :=
    { toFun := fun i => match i with | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩ | 2 => ⟨c, by simp⟩
      invFun := fun x => if x.1 = a then 0 else if x.1 = b then 1 else 2
      left_inv := fun i => by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm] }
  rw [← Equiv.prod_comp e, Fin.prod_univ_three]; rfl

private lemma m127_prod_sub4 {α K : Type} [DecidableEq α] [CommMonoid K]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (f : ↥({a, b, c, d} : Finset α) → K) :
    (∏ e : ↥({a, b, c, d} : Finset α), f e) =
      f ⟨a, by simp⟩ * f ⟨b, by simp⟩ * f ⟨c, by simp⟩ * f ⟨d, by simp⟩ := by
  let e : Fin 4 ≃ ↥({a, b, c, d} : Finset α) :=
    { toFun := fun i => match i with
        | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩ | 2 => ⟨c, by simp⟩ | 3 => ⟨d, by simp⟩
      invFun := fun x => if x.1 = a then 0 else if x.1 = b then 1 else if x.1 = c then 2 else 3
      left_inv := fun i => by
        fin_cases i <;> simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] }
  rw [← Equiv.prod_comp e, Fin.prod_univ_four]; rfl

private lemma m127_dtHubContr_mul_right {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)] {α : Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (S : Matrix (Dom 3) (Dom 4) K) (M : Matrix (Dom 0) α K) :
    dtHubContr T S * M = ∑ d : Dom 3, ∑ f : Dom 4, S d f • (dtHubSlice T d f * M) := by
  unfold dtHubContr
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro d _
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro f _
  rw [Matrix.smul_mul]

private lemma m127_mul_dtHubContr_left {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)] {α : Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (S : Matrix (Dom 3) (Dom 4) K) (M : Matrix α (Dom 1) K) :
    M * dtHubContr T S = ∑ d : Dom 3, ∑ f : Dom 4, S d f • (M * dtHubSlice T d f) := by
  unfold dtHubContr
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [Matrix.mul_smul]

private lemma m127_trace_dtHubContr_mul {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (S : Matrix (Dom 3) (Dom 4) K) (M : Matrix (Dom 0) (Dom 1) K) :
    (dtHubContr T S * M).trace =
      ∑ d : Dom 3, ∑ f : Dom 4, S d f * (dtHubSlice T d f * M).trace := by
  rw [m127_dtHubContr_mul_right, Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [Matrix.trace_smul, smul_eq_mul]

private def m127_dtOpen3 {Dom : Fin 6 → Type} (b : Dom 1) (c : Dom 2) (d : Dom 3) (f : Dom 4) :
    LegAssign Dom (boundaryLegs dtInc {0, 1}) := fun l =>
  match l with
  | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => f
  | ⟨0, h⟩ | ⟨5, h⟩ => absurd h (by decide)

private def m127_dtOpen6 {Dom : Fin 6 → Type} (a : Dom 0) (b : Dom 1) :
    LegAssign Dom (boundaryLegs dtInc {1, 2}) := fun l =>
  match l with
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b
  | ⟨2, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)

private def m127_dtOpen13 {Dom : Fin 6 → Type} (a : Dom 0) (c : Dom 2) (f : Dom 4) (g : Dom 5) :
    LegAssign Dom (boundaryLegs dtInc {0, 2, 3}) := fun l =>
  match l with
  | ⟨0, _⟩ => a | ⟨2, _⟩ => c | ⟨4, _⟩ => f | ⟨5, _⟩ => g
  | ⟨1, h⟩ | ⟨3, h⟩ => absurd h (by decide)

private def m127_dtOpen23 {Dom : Fin 6 → Type} (d : Dom 3) (g : Dom 5) :
    LegAssign Dom (boundaryLegs dtInc {0, 1, 2, 4}) := fun l =>
  match l with
  | ⟨3, _⟩ => d | ⟨5, _⟩ => g
  | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide)

private def m127_dtOpen27 {Dom : Fin 6 → Type} (b : Dom 1) (c : Dom 2) :
    LegAssign Dom (boundaryLegs dtInc {0, 1, 3, 4}) := fun l =>
  match l with
  | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)

private def m127_dtOpen29 {Dom : Fin 6 → Type} (a : Dom 0) (c : Dom 2) :
    LegAssign Dom (boundaryLegs dtInc {0, 2, 3, 4}) := fun l =>
  match l with
  | ⟨0, _⟩ => a | ⟨2, _⟩ => c
  | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)

private lemma m127_dt_full_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) :
    evalFullTNK dtInc T ∅ emptyLegAssign =
      (dtHubContr T (dtMatU T * dtMatV T) * (dtMatX T * dtMatY T)).trace := by
  let W : Finset (Fin 6) := (Finset.univ : Finset (Fin 5)).biUnion dtInc \ ∅
  let eW : (Dom 0 × Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5) ≃ LegAssign Dom W :=
    { toFun := fun ⟨a, b, c, d, f, g⟩ l =>
        match l with
        | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
        | ⟨3, _⟩ => d | ⟨4, _⟩ => f | ⟨5, _⟩ => g
      invFun := fun w =>
        (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩,
         w ⟨3, by decide⟩, w ⟨4, by decide⟩, w ⟨5, by decide⟩)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp_rw [Fintype.sum_prod_type]
  have hLHS :
      (∑ a : Dom 0, ∑ b : Dom 1, ∑ c : Dom 2, ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        ∏ e : ↥(Finset.univ : Finset (Fin 5)),
          T e.val (fun l =>
            if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
            else eW (a, b, c, d, f, g)
              ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∑ a : Dom 0, ∑ b : Dom 1, ∑ c : Dom 2, ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        dtHubSlice T d f b a * dtMatX T a c * dtMatY T c b * dtMatU T d g * dtMatV T g f := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro g _
    rw [m127_prod_univ5]
    have h0 :
        T 0 (fun l =>
          if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, b, c, d, f, g)
            ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtHubSlice T d f b a := by
      apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have h1 :
        T 1 (fun l =>
          if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, b, c, d, f, g)
            ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtMatX T a c := by
      apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have h2 :
        T 2 (fun l =>
          if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, b, c, d, f, g)
            ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtMatY T c b := by
      apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have h3 :
        T 3 (fun l =>
          if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, b, c, d, f, g)
            ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtMatU T d g := by
      apply congrArg (T 3); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have h4 :
        T 4 (fun l =>
          if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, b, c, d, f, g)
            ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtMatV T g f := by
      apply congrArg (T 4); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    dsimp only
    rw [h0, h1, h2, h3, h4]
  rw [hLHS]
  symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dtHubContr, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro g _
  ring

private lemma m127_dt_sub3_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (b : Dom 1) (c : Dom 2) (d : Dom 3) (f : Dom 4) :
    evalSubTNK dtInc T {0, 1} (boundaryLegs dtInc {0, 1}) (m127_dtOpen3 b c d f) =
      (dtHubSlice T d f * dtMatX T) b c := by
  let W := ({0, 1} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1}
  let eW : Dom 0 ≃ LegAssign Dom W :=
    { toFun := fun a l => match l with
        | ⟨0, _⟩ => a | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => w ⟨0, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]; simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro a _
  rw [m127_prod_sub2 (by decide : (0 : Fin 5) ≠ 1)]
  congr 1
  · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
  · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)

private lemma m127_dt_sub6_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (a : Dom 0) (b : Dom 1) :
    evalSubTNK dtInc T {1, 2} (boundaryLegs dtInc {1, 2}) (m127_dtOpen6 a b) =
      (dtMatX T * dtMatY T) a b := by
  let W := ({1, 2} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {1, 2}
  let eW : Dom 2 ≃ LegAssign Dom W :=
    { toFun := fun c l => match l with
        | ⟨2, _⟩ => c | ⟨0, h⟩ | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => w ⟨2, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]; simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro c _
  rw [m127_prod_sub2 (by decide : (1 : Fin 5) ≠ 2)]
  congr 1
  · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
  · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)

private lemma m127_dt_sub13_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (a : Dom 0) (c : Dom 2) (f : Dom 4) (g : Dom 5) :
    evalSubTNK dtInc T {0, 2, 3} (boundaryLegs dtInc {0, 2, 3}) (m127_dtOpen13 a c f g) =
      ∑ d : Dom 3, dtMatU T d g * (dtMatY T * dtHubSlice T d f) c a := by
  let W := ({0, 2, 3} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 2, 3}
  let eW : (Dom 3 × Dom 1) ≃ LegAssign Dom W :=
    { toFun := fun ⟨d, b⟩ l => match l with
        | ⟨1, _⟩ => b | ⟨3, _⟩ => d | ⟨0, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨3, by decide⟩, w ⟨1, by decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro d _
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [m127_prod_sub3 (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 3)]
  have hLHS :
      T 0 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 2, 3} then m127_dtOpen13 a c f g ⟨l.val, h⟩
        else eW (d, b) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) *
      T 2 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 2, 3} then m127_dtOpen13 a c f g ⟨l.val, h⟩
        else eW (d, b) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, by simp, l.2⟩, h⟩⟩) *
      T 3 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 2, 3} then m127_dtOpen13 a c f g ⟨l.val, h⟩
        else eW (d, b) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, by simp, l.2⟩, h⟩⟩) =
      dtHubSlice T d f b a * dtMatY T c b * dtMatU T d g := by
    congr 1
    · congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
      · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    · apply congrArg (T 3); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
  dsimp only
  rw [hLHS]; ring

private lemma m127_dt_sub23_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (d : Dom 3) (g : Dom 5) :
    evalSubTNK dtInc T {0, 1, 2, 4} (boundaryLegs dtInc {0, 1, 2, 4}) (m127_dtOpen23 d g) =
      ∑ f : Dom 4, dtMatV T g f * (dtHubSlice T d f * (dtMatX T * dtMatY T)).trace := by
  let W := ({0, 1, 2, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1, 2, 4}
  let eW : (Dom 4 × Dom 1 × Dom 0 × Dom 2) ≃ LegAssign Dom W :=
    { toFun := fun ⟨f, b, a, c⟩ l => match l with
        | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨4, _⟩ => f
        | ⟨3, h⟩ | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨4, by decide⟩, w ⟨1, by decide⟩, w ⟨0, by decide⟩, w ⟨2, by decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]; simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro f _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro c _
  rw [m127_prod_sub4 (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2)
        (by decide : (0 : Fin 5) ≠ 4) (by decide : (1 : Fin 5) ≠ 2)
        (by decide : (1 : Fin 5) ≠ 4) (by decide : (2 : Fin 5) ≠ 4)]
  have hLHS :
      T 0 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then m127_dtOpen23 d g ⟨l.val, h⟩
        else eW (f, b, a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) *
      T 1 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then m127_dtOpen23 d g ⟨l.val, h⟩
        else eW (f, b, a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp, l.2⟩, h⟩⟩) *
      T 2 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then m127_dtOpen23 d g ⟨l.val, h⟩
        else eW (f, b, a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, by simp, l.2⟩, h⟩⟩) *
      T 4 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then m127_dtOpen23 d g ⟨l.val, h⟩
        else eW (f, b, a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, by simp, l.2⟩, h⟩⟩) =
      dtHubSlice T d f b a * dtMatX T a c * dtMatY T c b * dtMatV T g f := by
    congr 1
    · congr 1
      · congr 1
        · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
        · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
      · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    · apply congrArg (T 4); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
  dsimp only
  rw [hLHS]; ring

private lemma m127_dt_sub27_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (b : Dom 1) (c : Dom 2) :
    evalSubTNK dtInc T {0, 1, 3, 4} (boundaryLegs dtInc {0, 1, 3, 4}) (m127_dtOpen27 b c) =
      (dtHubContr T (dtMatU T * dtMatV T) * dtMatX T) b c := by
  let W := ({0, 1, 3, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1, 3, 4}
  let eW : (Dom 0 × Dom 3 × Dom 4 × Dom 5) ≃ LegAssign Dom W :=
    { toFun := fun ⟨a, d, f, g⟩ l => match l with
        | ⟨0, _⟩ => a | ⟨3, _⟩ => d | ⟨4, _⟩ => f | ⟨5, _⟩ => g
        | ⟨1, h⟩ | ⟨2, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨0, by decide⟩, w ⟨3, by decide⟩, w ⟨4, by decide⟩, w ⟨5, by decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]; simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, dtHubContr, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro f _
  rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro g _
  rw [m127_prod_sub4 (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 3)
        (by decide : (0 : Fin 5) ≠ 4) (by decide : (1 : Fin 5) ≠ 3)
        (by decide : (1 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4)]
  have hLHS :
      T 0 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then m127_dtOpen27 b c ⟨l.val, h⟩
        else eW (a, d, f, g) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) *
      T 1 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then m127_dtOpen27 b c ⟨l.val, h⟩
        else eW (a, d, f, g) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp, l.2⟩, h⟩⟩) *
      T 3 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then m127_dtOpen27 b c ⟨l.val, h⟩
        else eW (a, d, f, g) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, by simp, l.2⟩, h⟩⟩) *
      T 4 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then m127_dtOpen27 b c ⟨l.val, h⟩
        else eW (a, d, f, g) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, by simp, l.2⟩, h⟩⟩) =
      dtHubSlice T d f b a * dtMatX T a c * dtMatU T d g * dtMatV T g f := by
    congr 1
    · congr 1
      · congr 1
        · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
        · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
      · apply congrArg (T 3); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    · apply congrArg (T 4); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
  dsimp only
  rw [hLHS]; ring

private lemma m127_dt_sub29_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (a : Dom 0) (c : Dom 2) :
    evalSubTNK dtInc T {0, 2, 3, 4} (boundaryLegs dtInc {0, 2, 3, 4}) (m127_dtOpen29 a c) =
      (dtMatY T * dtHubContr T (dtMatU T * dtMatV T)) c a := by
  let W := ({0, 2, 3, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 2, 3, 4}
  let eW : (Dom 1 × Dom 3 × Dom 4 × Dom 5) ≃ LegAssign Dom W :=
    { toFun := fun ⟨b, d, f, g⟩ l => match l with
        | ⟨1, _⟩ => b | ⟨3, _⟩ => d | ⟨4, _⟩ => f | ⟨5, _⟩ => g
        | ⟨0, h⟩ | ⟨2, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨1, by decide⟩, w ⟨3, by decide⟩, w ⟨4, by decide⟩, w ⟨5, by decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]; simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, dtHubContr, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro f _
  rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _
  rw [m127_prod_sub4 (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3)
        (by decide : (0 : Fin 5) ≠ 4) (by decide : (2 : Fin 5) ≠ 3)
        (by decide : (2 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4)]
  have hLHS :
      T 0 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then m127_dtOpen29 a c ⟨l.val, h⟩
        else eW (b, d, f, g) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) *
      T 2 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then m127_dtOpen29 a c ⟨l.val, h⟩
        else eW (b, d, f, g) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, by simp, l.2⟩, h⟩⟩) *
      T 3 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then m127_dtOpen29 a c ⟨l.val, h⟩
        else eW (b, d, f, g) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, by simp, l.2⟩, h⟩⟩) *
      T 4 (fun l => if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then m127_dtOpen29 a c ⟨l.val, h⟩
        else eW (b, d, f, g) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, by simp, l.2⟩, h⟩⟩) =
      dtHubSlice T d f b a * dtMatY T c b * dtMatU T d g * dtMatV T g f := by
    congr 1
    · congr 1
      · congr 1
        · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
        · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
      · apply congrArg (T 3); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    · apply congrArg (T 4); funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
  dsimp only
  rw [hLHS]; ring

private lemma m127_dt_orbit2_mats {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)] (T₁ T₂ : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (hPrem : ∀ p ∈ dtOrbit2, evalSubTNK dtInc T₁ p.1 p.2 = evalSubTNK dtInc T₂ p.1 p.2) :
    dtMatX T₁ * dtMatY T₁ = dtMatX T₂ * dtMatY T₂ ∧
    (∀ d f, dtHubSlice T₁ d f * dtMatX T₁ = dtHubSlice T₂ d f * dtMatX T₂) ∧
    dtMatY T₁ * dtHubContr T₁ (dtMatU T₁ * dtMatV T₂) =
      dtMatY T₂ * dtHubContr T₂ (dtMatU T₂ * dtMatV T₂) ∧
    dtHubContr T₁ (dtMatU T₁ * dtMatV T₁) * dtMatX T₁ =
      dtHubContr T₂ (dtMatU T₂ * dtMatV T₂) * dtMatX T₂ ∧
    dtMatY T₁ * dtHubContr T₁ (dtMatU T₁ * dtMatV T₁) =
      dtMatY T₂ * dtHubContr T₂ (dtMatU T₂ * dtMatV T₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b; rw [← m127_dt_sub6_eq T₁ a b, ← m127_dt_sub6_eq T₂ a b]
    exact congrFun (hPrem (dtPrem {1, 2}) (by simp [dtOrbit2])) (m127_dtOpen6 a b)
  · intro d f; ext b c; rw [← m127_dt_sub3_eq T₁ b c d f, ← m127_dt_sub3_eq T₂ b c d f]
    exact congrFun (hPrem (dtPrem {0, 1}) (by simp [dtOrbit2])) (m127_dtOpen3 b c d f)
  · ext c a
    have hContr : ∀ T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e),
        (∑ f : Dom 4, ∑ g : Dom 5, dtMatV T₂ g f *
          evalSubTNK dtInc T {0, 2, 3} (boundaryLegs dtInc {0, 2, 3}) (m127_dtOpen13 a c f g)) =
        (dtMatY T * dtHubContr T (dtMatU T * dtMatV T₂)) c a := by
      intro T
      simp_rw [m127_dt_sub13_eq, Finset.mul_sum]
      rw [m127_mul_dtHubContr_left]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      have hSw : (∑ f : Dom 4, ∑ g : Dom 5, ∑ d : Dom 3,
            dtMatV T₂ g f * (dtMatU T d g * ∑ b : Dom 1, dtMatY T c b * dtHubSlice T d f b a)) =
          ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
            dtMatV T₂ g f * (dtMatU T d g * ∑ b : Dom 1, dtMatY T c b * dtHubSlice T d f b a) := by
        trans (∑ f : Dom 4, ∑ d : Dom 3, ∑ g : Dom 5,
          dtMatV T₂ g f * (dtMatU T d g * ∑ b : Dom 1, dtMatY T c b * dtHubSlice T d f b a))
        · apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [hSw]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro f _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro g _; ring
    rw [← hContr T₁, ← hContr T₂]
    apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro g _
    have h13 := congrFun (hPrem (dtPrem {0, 2, 3}) (by simp [dtOrbit2])) (m127_dtOpen13 a c f g)
    dsimp only [dtPrem] at h13
    rw [h13]
  · ext b c; rw [← m127_dt_sub27_eq T₁ b c, ← m127_dt_sub27_eq T₂ b c]
    exact congrFun (hPrem (dtPrem {0, 1, 3, 4}) (by simp [dtOrbit2])) (m127_dtOpen27 b c)
  · ext c a; rw [← m127_dt_sub29_eq T₁ a c, ← m127_dt_sub29_eq T₂ a c]
    exact congrFun (hPrem (dtPrem {0, 2, 3, 4}) (by simp [dtOrbit2])) (m127_dtOpen29 a c)

/-- **Open-Sandwich Identity on Double-Triangle Orbit 2 (`dt_orbit2_open_sandwich`):**
Over ANY field `K` and ANY finite leg domains `Dom : Fin 6 → Type`, any pair `(T₁, T₂)`
matching `dtOrbit2` satisfies the pure multiplicative open-sandwich identity `P * B₁ * P = P * A₁ * P`
(ZERO subtraction, ZERO trace, ZERO rank assumptions!), where `P = X₀ Y₀ = X₁ Y₁`,
`A₁ = H₁[U₁ V₁]`, `B₁ = H₁[U₀ V₁]`. -/
theorem dt_orbit2_open_sandwich {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    (T₁ T₂ : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (hPrem : ∀ p ∈ dtOrbit2, evalSubTNK dtInc T₁ p.1 p.2 = evalSubTNK dtInc T₂ p.1 p.2) :
    let P := dtMatX T₁ * dtMatY T₁
    let A₁ := dtHubContr T₂ (dtMatU T₂ * dtMatV T₂)
    let B₁ := dtHubContr T₂ (dtMatU T₁ * dtMatV T₂)
    P * B₁ * P = P * A₁ * P := by
  intro P A₁ B₁
  rcases m127_dt_orbit2_mats T₁ T₂ hPrem with ⟨hP, h3, h13, h27, h29⟩
  set A₀ := dtHubContr T₁ (dtMatU T₁ * dtMatV T₁)
  set B₀ := dtHubContr T₁ (dtMatU T₁ * dtMatV T₂)
  have h3W : B₁ * dtMatX T₂ = B₀ * dtMatX T₁ := by
    dsimp only [B₁, B₀]
    rw [m127_dtHubContr_mul_right, m127_dtHubContr_mul_right]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro f _
    rw [h3 d f]
  calc P * B₁ * P
      = (dtMatX T₁ * dtMatY T₁) * B₁ * (dtMatX T₂ * dtMatY T₂) := by dsimp only [P]; rw [hP]
    _ = dtMatX T₁ * dtMatY T₁ * (B₁ * dtMatX T₂) * dtMatY T₂ := by simp only [Matrix.mul_assoc]
    _ = dtMatX T₁ * dtMatY T₁ * (B₀ * dtMatX T₁) * dtMatY T₂ := by rw [h3W]
    _ = dtMatX T₁ * (dtMatY T₁ * B₀) * dtMatX T₁ * dtMatY T₂ := by simp only [Matrix.mul_assoc]
    _ = dtMatX T₁ * (dtMatY T₂ * A₁) * dtMatX T₁ * dtMatY T₂ := by rw [h13]
    _ = dtMatX T₁ * (dtMatY T₁ * A₀) * dtMatX T₁ * dtMatY T₂ := by rw [← h29]
    _ = dtMatX T₁ * dtMatY T₁ * (A₀ * dtMatX T₁) * dtMatY T₂ := by simp only [Matrix.mul_assoc]
    _ = dtMatX T₁ * dtMatY T₁ * (A₁ * dtMatX T₂) * dtMatY T₂ := by rw [h27]
    _ = (dtMatX T₁ * dtMatY T₁) * A₁ * (dtMatX T₂ * dtMatY T₂) := by simp only [Matrix.mul_assoc]
    _ = P * A₁ * P := by dsimp only [P]; rw [← hP]

/-- **1-Inner-Inverse Sandwich Closure (`dt_close_sandwich_of_innerInv`):**
Over ANY field `K` and ANY finite index types `m, n`, closing an open sandwich `P * B * P = P * A * P`
with a single inner inverse `J` of `P` (`P * J * P = P`) yields `(B * P).trace = (A * P).trace`
with ZERO subtraction and ZERO nilpotency! -/
theorem dt_close_sandwich_of_innerInv {K : Type*} [Field K]
    {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n K) (A B J : Matrix n m K)
    (hJ : P * J * P = P) (hSand : P * B * P = P * A * P) :
    (B * P).trace = (A * P).trace := by
  calc (B * P).trace
      = (B * (P * J * P)).trace := by rw [hJ]
    _ = ((B * P * J) * P).trace := by simp only [Matrix.mul_assoc]
    _ = (P * (B * P * J)).trace := Matrix.trace_mul_comm _ _
    _ = ((P * B * P) * J).trace := by simp only [Matrix.mul_assoc]
    _ = ((P * A * P) * J).trace := by rw [hSand]
    _ = (P * (A * P * J)).trace := by simp only [Matrix.mul_assoc]
    _ = ((A * P * J) * P).trace := Matrix.trace_mul_comm _ _
    _ = (A * (P * J * P)).trace := by simp only [Matrix.mul_assoc]
    _ = (A * P).trace := by rw [hJ]

/-- **Double-Triangle Orbit 2 Field-Generic Entailment via Open Sandwich + 1 Inner Inverse
(`dt_orbit2_entails_via_innerInv`):**
Proves `HyperTNEntailsK K dtInc dtOrbit2` over EVERY field `K` directly from the 5-line open-sandwich
identity (`dt_orbit2_open_sandwich`) closed by ONE inner inverse `J` of `P = X₀ Y₀ = X₁ Y₁`
(`dt_close_sandwich_of_innerInv`) — ZERO subtraction, ZERO nilpotency! -/
theorem dt_orbit2_entails_via_innerInv (K : Type) [Field K] :
    HyperTNEntailsK K dtInc dtOrbit2 := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, m127_dt_full_eq T₁, m127_dt_full_eq T₂]
  set P := dtMatX T₁ * dtMatY T₁
  set A₀ := dtHubContr T₁ (dtMatU T₁ * dtMatV T₁)
  set A₁ := dtHubContr T₂ (dtMatU T₂ * dtMatV T₂)
  set B₁ := dtHubContr T₂ (dtMatU T₁ * dtMatV T₂)
  have hP : P = dtMatX T₂ * dtMatY T₂ := (m127_dt_orbit2_mats T₁ T₂ hPrem).1
  -- M23 contracted with `dtMatU T₁` gives `(A₀ * P).trace = (B₁ * P).trace`:
  have hM23 : (A₀ * P).trace = (B₁ * P).trace := by
    have hContr : ∀ T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e),
        (∑ d : Dom 3, ∑ g : Dom 5, dtMatU T₁ d g *
          evalSubTNK dtInc T {0, 1, 2, 4} (boundaryLegs dtInc {0, 1, 2, 4}) (m127_dtOpen23 d g)) =
        (dtHubContr T (dtMatU T₁ * dtMatV T) * (dtMatX T * dtMatY T)).trace := by
      intro T
      rw [m127_trace_dtHubContr_mul]
      simp_rw [m127_dt_sub23_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f _
      simp only [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro g _; ring
    have hEq : (A₀ * P).trace = (B₁ * (dtMatX T₂ * dtMatY T₂)).trace := by
      calc (A₀ * P).trace
          = ∑ d : Dom 3, ∑ g : Dom 5, dtMatU T₁ d g *
              evalSubTNK dtInc T₁ {0, 1, 2, 4} (boundaryLegs dtInc {0, 1, 2, 4}) (m127_dtOpen23 d g) :=
            (hContr T₁).symm
        _ = ∑ d : Dom 3, ∑ g : Dom 5, dtMatU T₁ d g *
              evalSubTNK dtInc T₂ {0, 1, 2, 4} (boundaryLegs dtInc {0, 1, 2, 4}) (m127_dtOpen23 d g) := by
            apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro g _
            have h23 := congrFun (hPrem (dtPrem {0, 1, 2, 4}) (by simp [dtOrbit2])) (m127_dtOpen23 d g)
            dsimp only [dtPrem] at h23; rw [h23]
        _ = (B₁ * (dtMatX T₂ * dtMatY T₂)).trace := hContr T₂
    rwa [← hP] at hEq
  -- Open sandwich + 1 inner inverse `J` of `P` gives `(B₁ * P).trace = (A₁ * P).trace`:
  have hSand : P * B₁ * P = P * A₁ * P := dt_orbit2_open_sandwich T₁ T₂ hPrem
  obtain ⟨J, hJ⟩ := exists_generalized_inverse_field P
  have hClose : (B₁ * P).trace = (A₁ * P).trace :=
    dt_close_sandwich_of_innerInv P A₁ B₁ J hJ hSand
  rw [← hP]; exact hM23.trans hClose

/-- **Double-Triangle Orbit 2 Field-Generic Entailment from Pure Syntactic `GenInvTNEq`:** -/
theorem dt_orbit2_entails_of_genInvTNEq (K : Type) [Field K] :
    HyperTNEntailsK K dtInc dtOrbit2 :=
  genInvTNEq_to_hyperTNEntailsK dt_orbit2_genInvTNEq K

/-- **Double-Triangle Orbit 1 Field-Generic Entailment from Pure Syntactic `GenInvTNEq`:** -/
theorem dt_orbit1_entails_via_innerInv (K : Type) [Field K] :
    HyperTNEntailsK K dtInc dtOrbit1 :=
  genInvTNEq_to_hyperTNEntailsK dt_orbit1_genInvTNEq K

end DoubleTriangleGenInvOrbit

/-! ==========================================================================
## Part 2b — Gap B Branch A: Multi-Input Non-Ancestral Completeness
##           1. General Out-Degree-≤ 1 Markovian DAGs (Directed In-Forests)
##           2. Multi-Root Common-Sink Star (`starDAG n`) Binary-Cube Dichotomy
##           3. Concrete 4-Node Non-Ancestral Witness with Fixed Child (`star4FixedGraph`)
========================================================================== -/

section DirectedInForestGapB

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A finite Markovian DAG `G : SemiMarkovianGraph V Empty` is a **directed in-forest**
(every vertex has out-degree at most `1`). -/
def IsInForest (G : SemiMarkovianGraph V Empty) : Prop :=
  ∀ v : V, (Finset.univ.filter (G.dir v)).card ≤ 1

lemma inForest_dir_unique {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {u v₁ v₂ : V} (h₁ : G.dir u v₁) (h₂ : G.dir u v₂) : v₁ = v₂ := by
  have hmem₁ : v₁ ∈ Finset.univ.filter (G.dir u) := Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, h₁⟩
  have hmem₂ : v₂ ∈ Finset.univ.filter (G.dir u) := Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, h₂⟩
  exact Finset.card_le_one.mp (hF u) v₁ hmem₁ v₂ hmem₂

/-- Along a `reachVia G W` path in a directed in-forest, if the target lies outside `W`
(`Disjoint W X`), the endpoint in `X` is uniquely determined by the start vertex! -/
lemma inForest_reachVia_unique {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {W X : Finset V} (hDisj : Disjoint W X) {w x₁ x₂ : V}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (h₁ : reachVia G W w x₁) (h₂ : reachVia G W w x₂) : x₁ = x₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨_, ⟨hwW, _⟩, _⟩
    · rfl
    · exact absurd hx₁ (Finset.disjoint_left.mp hDisj hwW)
  | @head a b hab _ ih =>
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨b', hab', hb'x₂⟩
    · exact absurd hx₂ (Finset.disjoint_left.mp hDisj hab.1)
    · have hbb' : b = b' := inForest_dir_unique hF hab.2 hab'.2
      subst hbb'
      exact ih hb'x₂

/-- In any directed in-forest (`U = Empty`), `latProjBi G W a b` is ALWAYS false for `a, b ∈ X`
when `Disjoint W X`! -/
lemma inForest_not_latProjBi {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {W X : Finset V} (hDisj : Disjoint W X) {a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    ¬ latProjBi G W a b := by
  rintro ⟨hne, ⟨w, _, hwa, hwb⟩ | ⟨u, _⟩⟩
  · exact hne (inForest_reachVia_unique hF hDisj ha hb hwa hwb)
  · exact u.elim

/-- In any directed in-forest, every singleton `{v}` (`v ∈ X`) is its own latent-projected
c-component `latProjCCompOfSet G W X {v} = {v}` whenever `Disjoint W X`! -/
lemma inForest_latProjCComp_singleton {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {W X : Finset V} (hDisj : Disjoint W X) {v : V} (hv : v ∈ X) :
    PGIDHorizon.latProjCCompOfSet G W X {v} = {v} := by
  apply Finset.Subset.antisymm
  · intro y hy
    rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy with ⟨x, hx, hpath⟩
    have hxv : x = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
    subst hxv
    rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨b, hvb, _⟩
    · exact Finset.mem_singleton_self _
    · exact absurd hvb.2.2 (inForest_not_latProjBi hF hDisj hvb.1 hvb.2.1)
  · exact PGIDHorizon.subset_latProjCCompOfSet G (Finset.singleton_subset_iff.mpr hv)

/-- Rooted target hidden-ancestor block `targetBlock G X_T Y_T x` of `x ∈ X_T` inside
`A_T := G.ancIn (univ \ Y_T) X_T`. -/
noncomputable def targetBlock (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) (x : V) : Finset V :=
  latProjBlock G (G.ancIn (Finset.univ \ Y_T) X_T \ X_T) {x}

/-- Rooted premise hidden-ancestor block `premBlock G p v` of `v ∈ p.1` inside premise `p = (X, Y)`. -/
noncomputable def premBlock (G : SemiMarkovianGraph V Empty) (p : Finset V × Finset V) (v : V) : Finset V :=
  latProjBlock G (G.ancIn (Finset.univ \ p.2) p.1 \ p.1) {v}

/-- Retained rooted-subtree moves inside a target block `T`: all `J ⊆ T` whose underlying vertex
set `J.image Subtype.val` equals `premBlock G p v` for some `p ∈ 𝒟` and `v ∈ p.1 ∩ T`. -/
noncomputable def retainedMoves (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) : Finset (Finset {u : V // u ∈ T}) :=
  Finset.univ.filter (fun J => ∃ p ∈ 𝒟, ∃ v ∈ p.1, v ∈ T ∧ J.image Subtype.val = premBlock G p v)

lemma mem_retainedMoves_iff {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {J : Finset {u : V // u ∈ T}} :
    J ∈ retainedMoves G 𝒟 T ↔
      ∃ p ∈ 𝒟, ∃ v ∈ p.1, v ∈ T ∧ J.image Subtype.val = premBlock G p v := by
  simp [retainedMoves]

/-- Finite coloring reachability on a single rooted target block `T`: `allFalse` reaches `allTrue`
via `FlipStep` over `retainedMoves G 𝒟 T`. -/
def TreeFlipAccepts (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) : Prop :=
  Relation.ReflTransGen (FlipStep (· ∈ retainedMoves G 𝒟 T)) (fun _ => false) (fun _ => true)

/-- Exact graphical acceptance predicate for arbitrary multi-input non-ancestral queries on any
directed in-forest `G`: every reported target vertex `x ∈ X_T` satisfies `TreeFlipAccepts` on its
rooted hidden-ancestor block `targetBlock G X_T Y_T x`. -/
def InForestAccepts (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V) : Prop :=
  ∀ x ∈ X_T, TreeFlipAccepts G 𝒟 (targetBlock G X_T Y_T x)

/-! ### 2b.1. Structural Properties of Rooted Hidden-Ancestor Blocks in Directed In-Forests -/

/-- A `Finset V` `B` is a rooted in-subtree of `G` rooted at `v` iff `v ∈ B` and every
`u ∈ B.erase v` reaches `v` via `B.erase v` (equivalently `u`'s unique child lies in `B`). -/
def IsRootedSubtree (G : SemiMarkovianGraph V Empty) (v : V) (B : Finset V) : Prop :=
  v ∈ B ∧ ∀ u ∈ B.erase v, reachVia G (B.erase v) u v

lemma reachVia_imp_transGen {G : SemiMarkovianGraph V Empty} {W : Finset V} {u v : V}
    (hne : u ≠ v) (h : reachVia G W u v) : Relation.TransGen G.dir u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a b hab hbv ih =>
    by_cases hbv' : b = v
    · subst hbv'; exact Relation.TransGen.single hab.2
    · exact Relation.TransGen.head hab.2 (ih hbv')

omit [Fintype V] [DecidableEq V] in
private lemma transGen_trans_reflTransGen {r : V → V → Prop} {a b c : V}
    (h₁ : Relation.TransGen r a b) (h₂ : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact Relation.TransGen.tail ih hstep

lemma isRootedSubtree_child_mem {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {v : V} {B : Finset V} (hB : IsRootedSubtree G v B) {u c : V}
    (hu : u ∈ B.erase v) (huc : G.dir u c) : c ∈ B := by
  have hreach := hB.2 u hu
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c', huc', hc'v⟩
  · exact absurd rfl (Finset.mem_erase.mp hu).1
  · have hcc' : c = c' := inForest_dir_unique hF huc huc'.2
    subst hcc'
    rcases Relation.ReflTransGen.cases_head hc'v with rfl | ⟨_, hc'mem, _⟩
    · exact hB.1
    · exact (Finset.mem_erase.mp hc'mem.1).2

lemma isRootedSubtree_mem_ancIn {G : SemiMarkovianGraph V Empty}
    {v : V} {B : Finset V} (hB : IsRootedSubtree G v B) {u : V} (hu : u ∈ B) :
    u ∈ G.ancIn B {v} := by
  by_cases huv : u = v
  · subst huv
    exact G.mem_ancIn_iff.mpr ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hB.1⟩,
      hB.1, Relation.ReflTransGen.refl⟩
  · have hreach := hB.2 u (Finset.mem_erase.mpr ⟨huv, hu⟩)
    have hconv : ∀ a, reachVia G (B.erase v) a v → Relation.ReflTransGen (G.dirIn B) a v := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
      intro p q hpq hqv ih
      have hpB : p ∈ B := (Finset.mem_erase.mp hpq.1).2
      have hqB : q ∈ B := by
        rcases Relation.ReflTransGen.cases_head hqv with rfl | ⟨_, hqm, _⟩
        · exact hB.1
        · exact (Finset.mem_erase.mp hqm.1).2
      exact Relation.ReflTransGen.head ⟨hpB, hqB, hpq.2⟩ ih
    exact G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hB.1⟩, hu, hconv u hreach⟩

lemma latProjBlock_singleton_isRootedSubtree {G : SemiMarkovianGraph V Empty}
    {W : Finset V} {v : V} (hvNotW : v ∉ W) :
    IsRootedSubtree G v (latProjBlock G W {v}) := by
  refine ⟨PGIDHorizon.subset_latProjBlock G W {v} (Finset.mem_singleton_self v), ?_⟩
  intro u hu
  rcases Finset.mem_erase.mp hu with ⟨huv, huBlk⟩
  simp only [latProjBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at huBlk
  rcases huBlk with huv' | ⟨huW, c, hcv, huv_reach⟩
  · exact absurd huv' huv
  · rw [hcv] at huv_reach
    have hstep : ∀ a, reachVia G W a v → reachVia G ((latProjBlock G W {v}).erase v) a v := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
      intro p q hpq hqv ih
      have hpne : p ≠ v := fun h => hvNotW (h ▸ hpq.1)
      have hpBlk : p ∈ latProjBlock G W {v} := by
        simp only [latProjBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
        exact Or.inr ⟨hpq.1, v, rfl, Relation.ReflTransGen.head hpq hqv⟩
      exact Relation.ReflTransGen.head ⟨Finset.mem_erase.mpr ⟨hpne, hpBlk⟩, hpq.2⟩ ih
    exact hstep u huv_reach

lemma targetBlock_isRootedSubtree {G : SemiMarkovianGraph V Empty}
    (X_T Y_T : Finset V) {x : V} (hx : x ∈ X_T) :
    IsRootedSubtree G x (targetBlock G X_T Y_T x) :=
  latProjBlock_singleton_isRootedSubtree (fun h => (Finset.mem_sdiff.mp h).2 hx)

lemma premBlock_isRootedSubtree {G : SemiMarkovianGraph V Empty}
    (p : Finset V × Finset V) {v : V} (hv : v ∈ p.1) :
    IsRootedSubtree G v (premBlock G p v) :=
  latProjBlock_singleton_isRootedSubtree (fun h => (Finset.mem_sdiff.mp h).2 hv)

/-- For any `X, Y` with `Disjoint X Y`, the canonical scope `G.ancIn (univ \ Y) X` is the
disjoint union of the rooted blocks `latProjBlock G W {x}` (`x ∈ X`). -/
lemma inForest_ancIn_biUnion_blocks {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {X Y : Finset V} (hDisj : Disjoint X Y) :
    let A := G.ancIn (Finset.univ \ Y) X
    let W := A \ X
    X.biUnion (fun x => latProjBlock G W {x}) = A ∧
    (∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → Disjoint (latProjBlock G W {x₁}) (latProjBlock G W {x₂})) := by
  intro A W
  have hXP : X ⊆ Finset.univ \ Y := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩
  constructor
  · have hEq : X.biUnion (fun x => latProjBlock G W {x}) = latProjBlock G W X := by
      ext v
      simp only [Finset.mem_biUnion, latProjBlock, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxX, hvx_eq | ⟨hvW, c, hcx, hvx⟩⟩
        · exact Or.inl (hvx_eq ▸ hxX)
        · rw [hcx] at hvx
          exact Or.inr ⟨hvW, x, hxX, hvx⟩
      · rintro (hvX | ⟨hvW, x, hxX, hvx⟩)
        · exact ⟨v, hvX, Or.inl rfl⟩
        · exact ⟨x, hxX, Or.inr ⟨hvW, x, rfl, hvx⟩⟩
    rw [hEq]
    exact PGIDHorizon.latProjBlock_eq_ancIn G hXP
  · intro x₁ hx₁ x₂ hx₂ hne
    apply PGIDHorizon.latProjBlock_disjoint G (Finset.disjoint_singleton.mpr hne)
      (Finset.disjoint_singleton_left.mpr (fun h => (Finset.mem_sdiff.mp h).2 hx₁))
      (Finset.disjoint_singleton_left.mpr (fun h => (Finset.mem_sdiff.mp h).2 hx₂))
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact inForest_not_latProjBi hF Finset.sdiff_disjoint hx₁ hx₂

/-- For any rooted subtree `B ⊆ T` rooted at `v ∈ B` inside a rooted tree `T` rooted at `x₀`,
the open index set `openIdx G {x₀} T B` is EXACTLY `{v}`! -/
lemma inForest_openIdx_rooted {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {x₀ v : V} {T B : Finset V}
    (hT : IsRootedSubtree G x₀ T) (hB : IsRootedSubtree G v B) (hBT : B ⊆ T) :
    openIdx G {x₀} T B = {v} := by
  ext u
  simp only [openIdx, TransferCalculus.paSet, Finset.mem_inter, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨huB, hux | ⟨c, ⟨hcT, hcNotB⟩, huc⟩⟩
    · rw [hux] at huB ⊢
      by_contra hne
      have h1 : Relation.TransGen G.dir x₀ v := reachVia_imp_transGen hne (hB.2 x₀ (Finset.mem_erase.mpr ⟨hne, huB⟩))
      have h2 : Relation.ReflTransGen G.dir v x₀ := by
        by_cases hvx : v = x₀
        · rw [hvx]
        · exact (reachVia_imp_transGen hvx (hT.2 v (Finset.mem_erase.mpr ⟨hvx, hBT hB.1⟩))).to_reflTransGen
      exact G.acyclic x₀ (transGen_trans_reflTransGen h1 h2)
    · by_contra huv
      exact hcNotB (isRootedSubtree_child_mem hF hB (Finset.mem_erase.mpr ⟨huv, huB⟩) huc)
  · intro huv
    rw [huv]
    refine ⟨hB.1, ?_⟩
    by_cases hvx : v = x₀
    · exact Or.inl hvx
    · right
      have hreach := hT.2 v (Finset.mem_erase.mpr ⟨hvx, hBT hB.1⟩)
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c, hvc, hcx⟩
      · exact absurd rfl hvx
      · have hcT : c ∈ T := by
          rcases Relation.ReflTransGen.cases_head hcx with rfl | ⟨_, hcm, _⟩
          · exact hT.1
          · exact (Finset.mem_erase.mp hcm.1).2
        have hcNotB : c ∉ B := by
          intro hcB
          by_cases hcv : c = v
          · exact G.acyclic v (Relation.TransGen.single (hcv ▸ hvc.2))
          · have hcv_tr := reachVia_imp_transGen hcv (hB.2 c (Finset.mem_erase.mpr ⟨hcv, hcB⟩))
            exact G.acyclic v (Relation.TransGen.head hvc.2 hcv_tr)
        exact ⟨c, ⟨hcT, hcNotB⟩, hvc.2⟩

/-! ### 2b.2. Sufficiency (`TCIdentifies`, `GeneralTNGenInvIdentifies`, `CrossScopeIdentifiable`) -/

/-- Every premise `p ∈ 𝒟` extracts `TCDerivable G 𝒟 {v} (premBlock G p v)` for every `v ∈ p.1`
via a single `r2` step! -/
lemma inForest_premBlock_TCDerivable {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {p : Finset V × Finset V} {v : V}
    (hp : p ∈ 𝒟) (hDisj : Disjoint p.1 p.2) (hv : v ∈ p.1) :
    TCDerivable G 𝒟 {v} (premBlock G p v) := by
  have hXP : p.1 ⊆ Finset.univ \ p.2 := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩
  set A := G.ancIn (Finset.univ \ p.2) p.1
  have h0 : TCDerivable G 𝒟 p.1 (Finset.univ \ p.2) := TCDerivable.input hp hDisj
  have h1 : TCDerivable G 𝒟 p.1 A := TCDerivable.canon_down hXP h0
  have hXA : p.1 ⊆ A := G.subset_ancIn hXP
  have hAncA : G.ancIn A p.1 = A := PGIDHorizon.ancIn_ancIn G (Finset.univ \ p.2) p.1
  have h2 := TCDerivable.r2 (C := {v}) hXA hAncA h1
  have hcc : PGIDHorizon.latProjCCompOfSet G (A \ p.1) p.1 {v} = {v} :=
    inForest_latProjCComp_singleton hF Finset.sdiff_disjoint hv
  rw [hcc] at h2
  exact h2

/-- Sufficiency of `TreeFlipAccepts` on a single target block `T = targetBlock G X_T Y_T x₀`:
derives `TCDerivable G 𝒟 {x₀} T` via `hg` on the singleton-vertex partition of `T`! -/
lemma inForest_block_TCDerivable_of_accepts {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V} {x₀ : V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hx₀ : x₀ ∈ X_T)
    (hAcc : TreeFlipAccepts G 𝒟 (targetBlock G X_T Y_T x₀)) :
    TCDerivable G 𝒟 {x₀} (targetBlock G X_T Y_T x₀) := by
  set T := targetBlock G X_T Y_T x₀
  let S : {u : V // u ∈ T} → Finset V := fun u => {u.1}
  have hBP : BlockPartition G S :=
    { disj := fun a b hab => Finset.disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
      noLat := fun _ _ _ u => u.elim }
  have hU : Finset.univ.biUnion S = T := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_singleton]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  have hJbi : ∀ J : Finset {u : V // u ∈ T}, J.biUnion S = J.image Subtype.val := by
    intro J; ext v; simp [S]
  rw [← hU]
  refine TCDerivable.hg {x₀} (retainedMoves G 𝒟 T) hBP ?_ hAcc
  intro J hJ
  rcases mem_retainedMoves_iff.mp hJ with ⟨p, hp, v, hvp, _, hJeq⟩
  rw [hU, hJbi J, hJeq]
  have hBsub : premBlock G p v ⊆ T := by
    rw [← hJeq]; intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩; exact u.2
  rw [inForest_openIdx_rooted hF (targetBlock_isRootedSubtree X_T Y_T hx₀)
        (premBlock_isRootedSubtree p hvp) hBsub]
  exact inForest_premBlock_TCDerivable hF hp (hDisjD p hp) hvp

/-- **In-Forest Sufficiency (`TCIdentifies`):**
`InForestAccepts G 𝒟 X_T Y_T` implies `TCIdentifies G 𝒟 X_T Y_T`! -/
theorem inForest_TCIdentifies_of_accepts {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hAcc : InForestAccepts G 𝒟 X_T Y_T) :
    TCIdentifies G 𝒟 X_T Y_T := by
  unfold TCIdentifies
  have hXT_PT : X_T ⊆ Finset.univ \ Y_T := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisjT hx⟩
  apply TCDerivable.canon_up hXT_PT
  set A := G.ancIn (Finset.univ \ Y_T) X_T
  rcases inForest_ancIn_biUnion_blocks hF hDisjT with ⟨hU_X, hDisj_X⟩
  let S : {x : V // x ∈ X_T} → Finset V := fun x => targetBlock G X_T Y_T x.1
  have hBP : BlockPartition G S :=
    { disj := fun a b hab => hDisj_X a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
      noLat := fun _ _ _ u => u.elim }
  have hU : Finset.univ.biUnion S = A := by
    dsimp only [A]; rw [← hU_X]; ext v; simp [S, targetBlock]
  rw [← hU]
  let 𝒥 : Finset (Finset {x : V // x ∈ X_T}) := Finset.univ.image (fun x => ({x} : Finset {x : V // x ∈ X_T}))
  -- Flip every singleton block `{x}` one by one from all-false to all-true!
  have hReach : ∀ F : Finset {x : V // x ∈ X_T},
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun x => decide (x ∈ F)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp; exact Relation.ReflTransGen.refl
    | @insert a s ha ih =>
      refine Relation.ReflTransGen.tail ih ⟨{a}, false, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_, ?_⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; simp [ha]
      · funext x
        by_cases hxa : x = a
        · subst hxa; simp [flipOn, ha]
        · simp [flipOn, hxa]
  have hAll : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) := by
    have h := hReach Finset.univ
    convert h using 1; funext x; simp
  refine TCDerivable.hg X_T 𝒥 hBP ?_ hAll
  intro J hJ
  rcases Finset.mem_image.mp hJ with ⟨x, _, rfl⟩
  rw [hU, Finset.singleton_biUnion]
  have hOpen : openIdx G X_T A (targetBlock G X_T Y_T x.1) = {x.1} := by
    ext u
    simp only [openIdx, TransferCalculus.paSet, Finset.mem_inter, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨huB, huX | ⟨c, ⟨hcA, hcNotB⟩, huc⟩⟩
      · by_contra hne
        have huW : u ∈ A \ X_T := by
          simp only [targetBlock, latProjBlock, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton] at huB
          exact huB.resolve_left hne |>.1
        exact (Finset.mem_sdiff.mp huW).2 huX
      · by_contra hne
        exact hcNotB (isRootedSubtree_child_mem hF (targetBlock_isRootedSubtree X_T Y_T x.2)
          (Finset.mem_erase.mpr ⟨hne, huB⟩) huc)
    · rintro rfl
      exact ⟨(targetBlock_isRootedSubtree X_T Y_T x.2).1, Or.inl x.2⟩
  rw [hOpen]
  exact inForest_block_TCDerivable_of_accepts hF hDisjD x.2 (hAcc x.1 x.2)

/-- **In-Forest Sufficiency (`GeneralTNGenInvIdentifies`):** -/
theorem inForest_GeneralTNGenInv_of_accepts {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hAcc : InForestAccepts G 𝒟 X_T Y_T) :
    GeneralTNGenInvIdentifies G 𝒟 X_T Y_T :=
  tcDerivable_to_generalTNGenInv (inForest_TCIdentifies_of_accepts hF hDisjD hDisjT hAcc)

/-! ### 2b.3. `CrossScopeIdentifiable` Sufficiency on Directed In-Forests -/

private lemma dag_cs_q_factor {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (S : Finset V) (o : ObsAssign D) :
    M.q S o = ∏ v ∈ S, M.q {v} o := by
  have hSing : ∀ {P : Finset V} {v : V}, v ∈ P → G.ccompOf P v = {v} := by
    intro P v hv; ext w
    rw [G.mem_ccompOf_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨_, h1, _⟩
      · rfl
      · rcases h1.2.2 with ⟨u, _⟩; exact u.elim
    · rintro rfl; exact ⟨hv, Relation.ReflTransGen.refl⟩
  rw [M.districtFactor S o]
  have hcc : G.ccomps S = S.image (fun v => ({v} : Finset V)) := by
    ext K; simp only [SemiMarkovianGraph.ccomps, Finset.mem_image]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h ▸ (hSing hv).symm⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h ▸ hSing hv⟩⟩
  rw [hcc, Finset.prod_image (fun a _ _ _ h => Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a))]

/-- Factorize `sumOverSet (A \ X) (M.q A)` across pairwise-disjoint rooted blocks `B_x` (`x ∈ X`)
for any parent-local `CrossScopeDistrictModel` on a directed in-forest! -/
private lemma inForest_cs_factorize {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {D : ObsDomain V} (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    {X Y : Finset V} (hDisj : Disjoint X Y) (obs : ObsAssign D) :
    csQuery M X Y obs =
      ∏ x ∈ X, sumOverSet (latProjBlock G (G.ancIn (Finset.univ \ Y) X \ X) {x} \ {x})
        (M.q (latProjBlock G (G.ancIn (Finset.univ \ Y) X \ X) {x})) obs := by
  set A := G.ancIn (Finset.univ \ Y) X
  set W := A \ X
  let B (x : V) : Finset V := latProjBlock G W {x}
  rcases inForest_ancIn_biUnion_blocks hF hDisj with ⟨hU_X, hDisj_X⟩
  rw [csQuery_eq_anc M hDisj obs]
  -- Every block `B x` satisfies `B x ∩ X = {x}` for `x ∈ X`, and no edge leaves `B x \ {x}` outside `B x`!
  have hBx_inter : ∀ x ∈ X, B x \ X = B x \ {x} := by
    intro x hx; ext v
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hvB, hvNotX⟩; exact ⟨hvB, fun h => hvNotX (h ▸ hx)⟩
    · rintro ⟨hvB, hne⟩
      refine ⟨hvB, fun hvX => ?_⟩
      simp only [B, latProjBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hvB
      exact (Finset.mem_sdiff.mp (hvB.resolve_left hne).1).2 hvX
  have hNoOut : ∀ x ∈ X, ∀ u ∈ B x \ {x}, ∀ c : V, G.dir u c → c ∈ B x := by
    intro x hx u hu c huc
    have hRt : IsRootedSubtree G x (B x) :=
      latProjBlock_singleton_isRootedSubtree (fun h => (Finset.mem_sdiff.mp h).2 hx)
    exact isRootedSubtree_child_mem hF hRt
      (Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu).2, (Finset.mem_sdiff.mp hu).1⟩) huc
  -- Prove by induction on `S ⊆ X` that `sumOverSet (S.biUnion (fun x => B x \ {x})) (M.q (S.biUnion B))`
  -- factors as `∏ x ∈ S, sumOverSet (B x \ {x}) (M.q (B x))`!
  have hInd : ∀ S : Finset V, S ⊆ X → ∀ o : ObsAssign D,
      sumOverSet (S.biUnion (fun x => B x \ {x})) (M.q (S.biUnion B)) o =
        ∏ x ∈ S, sumOverSet (B x \ {x}) (M.q (B x)) o := by
    intro S hSX
    induction S using Finset.induction_on with
    | empty =>
      intro o
      simp only [Finset.biUnion_empty, sumOverSet_empty, Finset.prod_empty]
      rw [dag_cs_q_factor M ∅ o, Finset.prod_empty]
    | @insert x s hxs ih =>
      intro o
      have hxX : x ∈ X := hSX (Finset.mem_insert_self x s)
      have hsX : s ⊆ X := (Finset.subset_insert x s).trans hSX
      have hDisjB : Disjoint (B x) (s.biUnion B) := by
        rw [Finset.disjoint_biUnion_right]
        intro y hy; exact hDisj_X x hxX y (hsX hy) (fun h => hxs (h ▸ hy))
      have hDisjZ : Disjoint (B x \ {x}) (s.biUnion (fun y => B y \ {y})) := by
        rw [Finset.disjoint_biUnion_right]
        intro y hy
        exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
          (hDisj_X x hxX y (hsX hy) (fun h => hxs (h ▸ hy)))
      rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.prod_insert hxs,
          sumOverSet_union_disjoint hDisjZ]
      have hMulQ : ∀ o' : ObsAssign D, M.q (B x ∪ s.biUnion B) o' = M.q (B x) o' * M.q (s.biUnion B) o' := by
        intro o'; rw [dag_cs_q_factor M (B x ∪ s.biUnion B), Finset.prod_union hDisjB,
          ← dag_cs_q_factor M (B x), ← dag_cs_q_factor M (s.biUnion B)]
      have hInner : ∀ o' : ObsAssign D,
          sumOverSet (s.biUnion (fun y => B y \ {y})) (M.q (B x ∪ s.biUnion B)) o' =
            M.q (B x) o' * sumOverSet (s.biUnion (fun y => B y \ {y})) (M.q (s.biUnion B)) o' := by
        intro o'
        rw [sumOverSet_congr (fun o'' _ => hMulQ o'')]
        apply sumOverSet_mul_const_left
        intro o'' ho''
        apply hLoc (B x) o'' o'
        intro v hv
        apply ho'' v
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvZ => ?_⟩
        rcases Finset.mem_biUnion.mp hvZ with ⟨y, hys, hvy⟩
        have hne : x ≠ y := fun h => hxs (h ▸ hys)
        rcases Finset.mem_union.mp hv with hvBx | hvPa
        · exact Finset.disjoint_left.mp (hDisj_X x hxX y (hsX hys) hne) hvBx (Finset.mem_sdiff.mp hvy).1
        · rcases (Finset.mem_filter.mp hvPa).2 with ⟨w, hwBx, hdir⟩
          have hwBy : w ∈ B y := hNoOut y (hsX hys) v hvy w hdir
          exact Finset.disjoint_left.mp (hDisj_X x hxX y (hsX hys) hne) hwBx hwBy
      rw [sumOverSet_congr (fun o' _ => hInner o'), sumOverSet_congr (fun o' _ => by rw [ih hsX o'])]
      apply sumOverSet_mul_const_right
      intro o' ho'
      apply Finset.prod_congr rfl; intro y hys
      have hne : x ≠ y := fun h => hxs (h ▸ hys)
      -- `sumOverSet (B y \ {y}) (M.q (B y))` does not depend on `B x \ {x}`!
      have hIndepY : ∀ o₁ o₂ : ObsAssign D,
          AgreeOn (Finset.univ \ (B x \ {x})) o₁ o₂ →
          sumOverSet (B y \ {y}) (M.q (B y)) o₁ = sumOverSet (B y \ {y}) (M.q (B y)) o₂ := by
        intro o₁ o₂ hag
        have hDepY : ∀ a b : ObsAssign D, AgreeOn (B y ∪ paSet G (B y)) a b → M.q (B y) a = M.q (B y) b :=
          hLoc (B y)
        rw [sumOverSet_eq_sumOver, sumOverSet_eq_sumOver]
        apply TCCompleteness.sumOver_congr_dep hDepY
        intro v hv
        have hvT : v ∈ B y ∪ paSet G (B y) := (Finset.mem_sdiff.mp hv).1
        apply hag v
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvBx => ?_⟩
        rcases Finset.mem_union.mp hvT with hvBy | hvPa
        · exact Finset.disjoint_left.mp (hDisj_X x hxX y (hsX hys) hne) (Finset.mem_sdiff.mp hvBx).1 hvBy
        · rcases (Finset.mem_filter.mp hvPa).2 with ⟨w, hwBy, hdir⟩
          have hwBx : w ∈ B x := hNoOut x hxX v hvBx w hdir
          exact Finset.disjoint_left.mp (hDisj_X x hxX y (hsX hys) hne) hwBx hwBy
      exact hIndepY o' o ho'
  have hZeq : A \ X = X.biUnion (fun x => B x \ {x}) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hwA, hwNotX⟩
      have hwU : w ∈ X.biUnion B := by dsimp only [B]; rw [hU_X]; exact hwA
      rcases Finset.mem_biUnion.mp hwU with ⟨x, hxX, hwB⟩
      exact ⟨x, hxX, hwB, fun h => hwNotX (Finset.mem_singleton.mp h ▸ hxX)⟩
    · rintro ⟨x, hxX, hwB, hne⟩
      have hwA : w ∈ A := by
        dsimp only [A]; rw [← hU_X]; exact Finset.mem_biUnion.mpr ⟨x, hxX, hwB⟩
      have hwNotX : w ∉ X :=
        (Finset.mem_sdiff.mp (hBx_inter x hxX ▸ Finset.mem_sdiff.mpr ⟨hwB, hne⟩)).2
      exact ⟨hwA, hwNotX⟩
  have h1 : sumOverSet (A \ X) (M.q A) obs =
      sumOverSet (X.biUnion (fun x => B x \ {x})) (M.q A) obs :=
    congrArg (fun S => sumOverSet S (M.q A) obs) hZeq
  have h2 : sumOverSet (X.biUnion (fun x => B x \ {x})) (M.q A) obs =
      sumOverSet (X.biUnion (fun x => B x \ {x})) (M.q (X.biUnion B)) obs :=
    congrArg (fun S => sumOverSet (X.biUnion (fun x => B x \ {x})) (M.q S) obs) hU_X.symm
  exact (h1.trans h2).trans (hInd X Finset.Subset.rfl obs)

/-- **In-Forest Sufficiency (`CrossScopeIdentifiable`):**
`InForestAccepts G 𝒟 X_T Y_T` implies `CrossScopeIdentifiable G 𝒟 X_T Y_T` on EVERY finite domain! -/
theorem inForest_CrossScope_of_accepts {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hAcc : InForestAccepts G 𝒟 X_T Y_T) :
    CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  intro D M₁ M₂ hLoc₁ hLoc₂ hAgree obs
  -- Step 1: Extract every premise block `sumOverSet (premBlock G p v \ {v}) (M.q (premBlock G p v))`!
  have hPremBlockEq : ∀ p ∈ 𝒟, ∀ v ∈ p.1, ∀ o : ObsAssign D,
      sumOverSet (premBlock G p v \ {v}) (M₁.q (premBlock G p v)) o =
      sumOverSet (premBlock G p v \ {v}) (M₂.q (premBlock G p v)) o := by
    intro ⟨X, Y⟩ hp v hvX o
    have hXY : Disjoint X Y := hDisjD (X, Y) hp
    set P := Finset.univ \ Y
    have hvP : v ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hXY hvX⟩
    set Av := G.ancIn P {v}
    set X₁ := X ∩ Av
    set X₀ := X₁.erase v
    have hvAv : v ∈ Av :=
      G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvP⟩, hvP, Relation.ReflTransGen.refl⟩
    have hvX₁ : v ∈ X₁ := Finset.mem_inter.mpr ⟨hvX, hvAv⟩
    have hX₁_sub : X₁ ⊆ X := Finset.inter_subset_left
    have hX₀_sub : X₀ ⊆ X₁ := Finset.erase_subset v X₁
    have hEqX₁ : ∀ o' : ObsAssign D, csQuery M₁ X₁ Y o' = csQuery M₂ X₁ Y o' := fun o' => by
      rw [← csQuery_marginalize M₁ hXY hX₁_sub o', ← csQuery_marginalize M₂ hXY hX₁_sub o']
      exact sumOverSet_congr (fun o'' _ => hAgree (X, Y) hp o'')
    have hEqX₀ : ∀ o' : ObsAssign D, csQuery M₁ X₀ Y o' = csQuery M₂ X₀ Y o' := fun o' => by
      rw [← csQuery_marginalize M₁ (Disjoint.mono_left hX₁_sub hXY) hX₀_sub o',
          ← csQuery_marginalize M₂ (Disjoint.mono_left hX₁_sub hXY) hX₀_sub o']
      exact sumOverSet_congr (fun o'' _ => hEqX₁ o'')
    -- Show `premBlock G (X, Y) v = latProjBlock G (G.ancIn P X₁ \ X₁) {v}`, AND for every `u ∈ X₀`,
    -- `latProjBlock G (G.ancIn P X₁ \ X₁) {u} = latProjBlock G (G.ancIn P X₀ \ X₀) {u}`!
    have hAncX₁ : G.ancIn P X₁ = Av := by
      apply Finset.Subset.antisymm
      · intro w hw
        rcases G.mem_ancIn_iff.mp hw with ⟨x, hx, hwP, hwx⟩
        rcases G.mem_ancIn_iff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2 with ⟨z, hz, _, hxz⟩
        exact G.mem_ancIn_iff.mpr ⟨z, hz, hwP, hwx.trans hxz⟩
      · intro w hw
        rcases G.mem_ancIn_iff.mp hw with ⟨z, hz, hwP, hwz⟩
        have hzv : z = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1
        rw [hzv] at hwz
        exact G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨hvX₁, hvP⟩, hwP, hwz⟩
    have hBlkV : latProjBlock G (G.ancIn P X₁ \ X₁) {v} = premBlock G (X, Y) v := by
      unfold premBlock; dsimp only
      have hSubW : G.ancIn P X₁ \ X₁ ⊆ G.ancIn P X \ X := by
        intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwA1, hwNotX1⟩
        have hwAv : w ∈ Av := hAncX₁ ▸ hwA1
        have hwAX : w ∈ G.ancIn P X := by
          rcases G.mem_ancIn_iff.mp hwAv with ⟨z, hz, hwP, hwz⟩
          rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1] at hwz
          exact G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨hvX, hvP⟩, hwP, hwz⟩
        exact Finset.mem_sdiff.mpr ⟨hwAX, fun hwX => hwNotX1 (Finset.mem_inter.mpr ⟨hwX, hwAv⟩)⟩
      apply PGIDHorizon.latProjBlock_eq_of_subset G hSubW
      intro w hw ⟨c, hc, hwc⟩
      rw [Finset.mem_singleton.mp hc] at hwc
      have hwAv : w ∈ Av := by
        have hconv : ∀ a, reachVia G (G.ancIn P X \ X) a v → Relation.ReflTransGen (G.dirIn P) a v := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
          intro p q hpq hqv ih
          have hpP : p ∈ P := G.ancIn_subset P X (Finset.mem_sdiff.mp hpq.1).1
          have hqP : q ∈ P := by
            rcases Relation.ReflTransGen.cases_head hqv with rfl | ⟨_, hqm, _⟩
            · exact hvP
            · exact G.ancIn_subset P X (Finset.mem_sdiff.mp hqm.1).1
          exact Relation.ReflTransGen.head ⟨hpP, hqP, hpq.2⟩ ih
        exact G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvP⟩,
          G.ancIn_subset P X (Finset.mem_sdiff.mp hw).1, hconv w hwc⟩
      exact Finset.mem_sdiff.mpr ⟨hAncX₁.symm ▸ hwAv, fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp h).1⟩
    have hBlkU : ∀ u ∈ X₀,
        latProjBlock G (G.ancIn P X₁ \ X₁) {u} = latProjBlock G (G.ancIn P X₀ \ X₀) {u} := by
      intro u hu
      have hSubW : G.ancIn P X₀ \ X₀ ⊆ G.ancIn P X₁ \ X₁ := by
        intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwA0, hwNotX0⟩
        have hwA1 : w ∈ G.ancIn P X₁ := by
          rcases G.mem_ancIn_iff.mp hwA0 with ⟨z, hz, hwP, hwz⟩
          exact G.mem_ancIn_iff.mpr ⟨z, Finset.mem_inter.mpr ⟨hX₀_sub (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩, hwP, hwz⟩
        refine Finset.mem_sdiff.mpr ⟨hwA1, fun hwX1 => ?_⟩
        by_cases hwv : w = v
        · rw [hwv] at hwA0
          rcases G.mem_ancIn_iff.mp hwA0 with ⟨z, hz, _, hwz⟩
          have hzX0 : z ∈ X₀ := (Finset.mem_inter.mp hz).1
          have hzv : z ≠ v := (Finset.mem_erase.mp hzX0).1
          have hzAv : z ∈ Av := (Finset.mem_inter.mp (Finset.mem_erase.mp hzX0).2).2
          rcases G.mem_ancIn_iff.mp hzAv with ⟨z', hz', _, hzz'⟩
          rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hz').1] at hzz'
          have hp1 : Relation.TransGen G.dir v z := by
            have h' : Relation.ReflTransGen G.dir v z := Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hwz
            rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨c, hvc, hcz⟩
            · exact absurd rfl hzv
            · exact Relation.TransGen.head' hvc hcz
          have hp2 : Relation.ReflTransGen G.dir z v := Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hzz'
          exact G.acyclic v (transGen_trans_reflTransGen hp1 hp2)
        · exact hwNotX0 (Finset.mem_erase.mpr ⟨hwv, hwX1⟩)
      symm
      apply PGIDHorizon.latProjBlock_eq_of_subset G hSubW
      intro w hw ⟨c, hc, hwc⟩
      rw [Finset.mem_singleton.mp hc] at hwc
      have huP : u ∈ P := hXY |> fun hd => Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hd (hX₁_sub (hX₀_sub hu))⟩
      have hwA0 : w ∈ G.ancIn P X₀ := by
        have hconv : ∀ a, reachVia G (G.ancIn P X₁ \ X₁) a u → Relation.ReflTransGen (G.dirIn P) a u := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
          intro p q hpq hqu ih
          have hpP : p ∈ P := G.ancIn_subset P X₁ (Finset.mem_sdiff.mp hpq.1).1
          have hqP : q ∈ P := by
            rcases Relation.ReflTransGen.cases_head hqu with rfl | ⟨_, hqm, _⟩
            · exact huP
            · exact G.ancIn_subset P X₁ (Finset.mem_sdiff.mp hqm.1).1
          exact Relation.ReflTransGen.head ⟨hpP, hqP, hpq.2⟩ ih
        exact G.mem_ancIn_iff.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, huP⟩, G.ancIn_subset P X₁ (Finset.mem_sdiff.mp hw).1, hconv w hwc⟩
      exact Finset.mem_sdiff.mpr ⟨hwA0, fun h => (Finset.mem_sdiff.mp hw).2 (hX₀_sub h)⟩
    have hSplit : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M),
        csQuery M X₁ Y o =
          sumOverSet (premBlock G (X, Y) v \ {v}) (M.q (premBlock G (X, Y) v)) o * csQuery M X₀ Y o := by
      intro M hLoc
      rw [inForest_cs_factorize hF M hLoc (Disjoint.mono_left hX₁_sub hXY) o,
          inForest_cs_factorize hF M hLoc (Disjoint.mono_left (hX₀_sub.trans hX₁_sub) hXY) o]
      rw [← Finset.mul_prod_erase X₁ _ hvX₁]
      dsimp only [P] at hBlkV hBlkU
      rw [hBlkV]
      congr 1
      apply Finset.prod_congr rfl; intro u hu
      have hu0 : u ∈ X₀ := hu
      rw [hBlkU u hu0]
    have hMul : sumOverSet (premBlock G (X, Y) v \ {v}) (M₁.q (premBlock G (X, Y) v)) o * csQuery M₁ X₀ Y o =
        sumOverSet (premBlock G (X, Y) v \ {v}) (M₂.q (premBlock G (X, Y) v)) o * csQuery M₁ X₀ Y o := by
      rw [← hSplit M₁ hLoc₁, hEqX₀ o, ← hSplit M₂ hLoc₂, hEqX₁ o]
    exact mul_right_cancel₀ (ne_of_gt (csQuery_pos M₁ X₀ Y o)) hMul
  -- Step 2: Run the `FlipStep` hybrid-swap invariance directly on `CrossScopeDistrictModel` for each `x₀ ∈ X_T`!
  have hBlockEq : ∀ x₀ ∈ X_T, ∀ o : ObsAssign D,
      sumOverSet (targetBlock G X_T Y_T x₀ \ {x₀}) (M₁.q (targetBlock G X_T Y_T x₀)) o =
      sumOverSet (targetBlock G X_T Y_T x₀ \ {x₀}) (M₂.q (targetBlock G X_T Y_T x₀)) o := by
    intro x₀ hx₀ o
    set T := targetBlock G X_T Y_T x₀
    let hyb (σ : {u : V // u ∈ T} → Bool) (o' : ObsAssign D) : ℝ :=
      sumOverSet (T \ {x₀}) (fun o'' => ∏ u : {u : V // u ∈ T}, if σ u then M₂.q {u.1} o'' else M₁.q {u.1} o'') o'
    have hStep : ∀ {σ τ : {u : V // u ∈ T} → Bool},
        FlipStep (· ∈ retainedMoves G 𝒟 T) σ τ → hyb σ o = hyb τ o := by
      rintro σ τ ⟨J, b, hJ, hσ, rfl⟩
      rcases mem_retainedMoves_iff.mp hJ with ⟨p, hp, v, hvp, _, hJeq⟩
      set B := premBlock G p v
      have hBT : B ⊆ T := by
        rw [← hJeq]; intro w hw; rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩; exact u.2
      have hOpen : openIdx G {x₀} T B = {v} :=
        inForest_openIdx_rooted hF (targetBlock_isRootedSubtree X_T Y_T hx₀)
          (premBlock_isRootedSubtree p hvp) hBT
      have hZsub : B \ {v} ⊆ T \ {x₀} := by
        intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwB, hwv⟩
        refine Finset.mem_sdiff.mpr ⟨hBT hwB, fun hwx => ?_⟩
        rw [Finset.mem_singleton.mp hwx] at hwB
        have hOpenMem : x₀ ∈ openIdx G {x₀} T B :=
          Finset.mem_inter.mpr ⟨hwB, Finset.mem_union_left _ (Finset.mem_singleton_self x₀)⟩
        rw [hOpen] at hOpenMem
        exact hwv (Finset.mem_singleton.mp hwx ▸ hOpenMem)
      let Mb (c : Bool) : CrossScopeDistrictModel G D := if c then M₂ else M₁
      let Gc (o' : ObsAssign D) : ℝ :=
        ∏ u ∈ Jᶜ, if σ u then M₂.q {u.1} o' else M₁.q {u.1} o'
      have hProdSplit : ∀ (τ' : {u : V // u ∈ T} → Bool),
          (∀ u ∈ Jᶜ, τ' u = σ u) → ∀ c : Bool, (∀ u ∈ J, τ' u = c) →
          ∀ o' : ObsAssign D,
            (∏ u : {u : V // u ∈ T}, if τ' u then M₂.q {u.1} o' else M₁.q {u.1} o') =
            (Mb c).q B o' * Gc o' := by
        intro τ' hτc c hτJ o'
        rw [← Finset.prod_mul_prod_compl J]
        congr 1
        · rw [dag_cs_q_factor (Mb c) B o', ← hJeq,
              Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
          apply Finset.prod_congr rfl; intro u hu
          rw [hτJ u hu]; cases c <;> rfl
        · apply Finset.prod_congr rfl; intro u hu; rw [hτc u hu]
      have h1 := hProdSplit σ (fun _ _ => rfl) b hσ
      have h2 := hProdSplit (flipOn σ J) (fun u hu => by simp [flipOn, Finset.mem_compl.mp hu])
        (!b) (fun u hu => by simp [flipOn, hu, hσ u hu])
      dsimp only [hyb]
      rw [sumOverSet_eq_sumOver, sumOverSet_eq_sumOver]
      simp_rw [h1, h2]
      apply TransferCalculus.sumOver_block_swap hZsub
      · intro o₁ o₂ hagr
        apply Finset.prod_congr rfl; intro u hu
        have huNotB : u.1 ∉ B := by
          intro hmem; rw [← hJeq] at hmem
          rcases Finset.mem_image.mp hmem with ⟨u', hu'J, heq⟩
          exact Finset.mem_compl.mp hu (Subtype.ext heq ▸ hu'J)
        have hDep : ∀ (M : CrossScopeDistrictModel G D) (hL : IsParentLocal M),
            M.q {u.1} o₁ = M.q {u.1} o₂ := fun M hL => by
          apply hL {u.1} o₁ o₂
          intro w hw
          apply hagr w
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwZ => ?_⟩
          rcases Finset.mem_union.mp hw with hwu | hwPa
          · exact huNotB (Finset.mem_singleton.mp hwu ▸ (Finset.mem_sdiff.mp hwZ).1)
          · rcases (Finset.mem_filter.mp hwPa).2 with ⟨z, hz, hdir⟩
            rw [Finset.mem_singleton.mp hz] at hdir
            exact huNotB (isRootedSubtree_child_mem hF (premBlock_isRootedSubtree p hvp)
              (Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hwZ).2,
                (Finset.mem_sdiff.mp hwZ).1⟩) hdir)
        rw [hDep M₁ hLoc₁, hDep M₂ hLoc₂]
      · intro o'
        rw [← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
        cases b
        · exact hPremBlockEq p hp v hvp o'
        · exact (hPremBlockEq p hp v hvp o').symm
    have hReachEq : hyb (fun _ => false) o = hyb (fun _ => true) o := by
      have hInd : ∀ {τ : {u : V // u ∈ T} → Bool},
          Relation.ReflTransGen (FlipStep (· ∈ retainedMoves G 𝒟 T)) (fun _ => false) τ →
          hyb (fun _ => false) o = hyb τ o := by
        intro τ hr
        induction hr with
        | refl => rfl
        | tail _ hst ih => exact ih.trans (hStep hst)
      exact hInd (hAcc x₀ hx₀)
    have hConst : ∀ (c : Bool),
        hyb (fun _ => c) o = sumOverSet (T \ {x₀}) ((if c then M₂ else M₁).q T) o := by
      intro c
      dsimp only [hyb]
      apply sumOverSet_congr; intro o' _
      rw [dag_cs_q_factor (if c then M₂ else M₁) T o']
      have hImg : (Finset.univ : Finset {u : V // u ∈ T}).image Subtype.val = T := by
        ext v; simp
      conv_rhs => rw [← hImg, Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
      apply Finset.prod_congr rfl; intro u _
      cases c <;> rfl
    rw [hConst false, hConst true] at hReachEq
    exact hReachEq
  rw [inForest_cs_factorize hF M₁ hLoc₁ hDisjT obs,
      inForest_cs_factorize hF M₂ hLoc₂ hDisjT obs]
  exact Finset.prod_congr rfl (fun x hx => hBlockEq x hx obs)

/-! ### 2b.4. Necessity on General Directed In-Forests (Quotient-Term + Walsh-Sign Positive Rational SEM Twin!) -/

/-- Uniform product domain `α × Bool` at every vertex `v : V` (zero dependent-type casts!). -/
abbrev uniformProdDom (V α : Type) [Fintype α] [DecidableEq α] [Nonempty α] : ObsDomain V where
  Dom _ := α × Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

/-- Leaf existence in any nonempty finite subset `S` of a finite acyclic graph `G`:
there is `u ∈ S` with no directed parent inside `S`. -/
private lemma exists_leaf_in_finset {G : SemiMarkovianGraph V Empty}
    {S : Finset V} (hNe : S.Nonempty) :
    ∃ u ∈ S, ∀ w ∈ S, ¬ G.dir w u := by
  -- Strong induction on the number of strict ancestors of `u` inside `S`.
  have hAncFin : ∀ u ∈ S,
      ∃ a ∈ S, (∀ w ∈ S, ¬ G.dir w a) := by
    intro u₀ hu₀
    suffices h : ∀ k : ℕ, ∀ u ∈ S, (S.filter (fun w => Relation.TransGen G.dir w u)).card ≤ k →
        ∃ a ∈ S, ∀ w ∈ S, ¬ G.dir w a from
      h S.card u₀ hu₀ (Finset.card_le_card (Finset.filter_subset _ S))
    intro k
    induction k with
    | zero =>
      intro u hu hcard
      refine ⟨u, hu, fun w hw hwu => ?_⟩
      have hmem : w ∈ S.filter (fun z => Relation.TransGen G.dir z u) :=
        Finset.mem_filter.mpr ⟨hw, Relation.TransGen.single hwu⟩
      have hpos : 0 < (S.filter (fun z => Relation.TransGen G.dir z u)).card :=
        Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    | succ k ih =>
      intro u hu hcard
      by_cases hleaf : ∀ w ∈ S, ¬ G.dir w u
      · exact ⟨u, hu, hleaf⟩
      · push Not at hleaf
        rcases hleaf with ⟨w, hwS, hwu⟩
        have hSub : S.filter (fun z => Relation.TransGen G.dir z w) ⊂
            S.filter (fun z => Relation.TransGen G.dir z u) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun hEq => ?_⟩
          · rcases Finset.mem_filter.mp hz with ⟨hzS, hzw⟩
            exact Finset.mem_filter.mpr ⟨hzS, Relation.TransGen.tail hzw hwu⟩
          · have hwIn : w ∈ S.filter (fun z => Relation.TransGen G.dir z u) :=
              Finset.mem_filter.mpr ⟨hwS, Relation.TransGen.single hwu⟩
            rw [← hEq] at hwIn
            exact G.acyclic w (Finset.mem_filter.mp hwIn).2
        have hlt := Finset.card_lt_card hSub
        exact ih w hwS (by omega)
  rcases hNe with ⟨u₀, hu₀⟩
  exact hAncFin u₀ hu₀

private abbrev InForestQDom (T : Finset V) : Type :=
  Finset ({u : V // u ∈ T} → Bool)

private noncomputable def inForestSubT (G : SemiMarkovianGraph V Empty) (T : Finset V) (v : V) : Finset V :=
  G.ancIn T {v}

private noncomputable def inForestPaT (G : SemiMarkovianGraph V Empty) (T : Finset V) (v : V) : Finset V :=
  (paSet G {v}).filter (fun u => u ∈ T)

private noncomputable def inForestExtPa (G : SemiMarkovianGraph V Empty) (T : Finset V) (v : V) : Finset V :=
  (paSet G {v}).filter (fun u => u ∉ T)

private noncomputable def inForestExtSub (G : SemiMarkovianGraph V Empty) (T B : Finset V) : Finset V :=
  (paSet G B).filter (fun e => e ∉ T)

private noncomputable def inForestFringeT (G : SemiMarkovianGraph V Empty) (T B : Finset V) : Finset V :=
  (paSet G B).filter (fun u => u ∈ T \ B)

private noncomputable def inForestMovesIn (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) (v : V) :
    Finset (Finset {u : V // u ∈ T}) :=
  (retainedMoves G 𝒟 T).filter (fun J => J.image Subtype.val ⊆ inForestSubT G T v)

private noncomputable def inForestClassOf (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) (v : V)
    (σ : {u : V // u ∈ T} → Bool) : InForestQDom T :=
  Finset.univ.filter (fun τ => Relation.ReflTransGen (FlipStep (· ∈ inForestMovesIn G 𝒟 T v)) σ τ)

private def inForestValidState (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) (v : V) (q : InForestQDom T) : Prop :=
  ∃ σ : {u : V // u ∈ T} → Bool,
    (∀ w : {u : V // u ∈ T}, w.1 ∉ inForestSubT G T v → σ w = false) ∧
    q = inForestClassOf G 𝒟 T v σ

private noncomputable def inForestGlueSub (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) (v : V) (B : Finset V) (s : Bool)
    (o : ObsAssign (uniformProdDom V (InForestQDom T))) : InForestQDom T :=
  inForestClassOf G 𝒟 T v (fun w =>
    if w.1 ∈ B then s
    else if h : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u then
      let u := Classical.choose h
      if hv : inForestValidState G 𝒟 T u (o u).1 then Classical.choose hv w else false
    else false)

private noncomputable def inForestIndSub (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) (x₀ : V) (s : Bool) (v : V) (B : Finset V)
    (o : ObsAssign (uniformProdDom V (InForestQDom T))) : ℝ :=
  if ∀ u ∈ inForestFringeT G T B, inForestValidState G 𝒟 T u (o u).1 then
    if v = x₀ then
      if inForestGlueSub G 𝒟 T x₀ B s o = inForestClassOf G 𝒟 T x₀ (fun _ => false) then 1 else 0
    else
      if (o v).1 = inForestGlueSub G 𝒟 T v B s o then 1 else 0
  else 0

private noncomputable def inForestPV (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) (x₀ : V) (s : Bool) (v : V)
    (o : ObsAssign (uniformProdDom V (InForestQDom T))) (_ : ∀ _ : Empty, PUnit) : ℝ :=
  if v ∈ T then
    (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ)) +
      ((1 : ℝ) / (4 * (Fintype.card (InForestQDom T) : ℝ))) * wchi (o v).2 *
        (∏ e ∈ inForestExtPa G T v, wchi (o e).2) * (∏ u ∈ inForestPaT G T v, wchi (o u).2) *
        inForestIndSub G 𝒟 T x₀ s v {v} o
  else
    (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))

omit [Fintype V] in
private lemma inForest_flipStep_symm {T : Finset V} (ok : Finset {u : V // u ∈ T} → Prop)
    {σ τ : {u : V // u ∈ T} → Bool} (h : FlipStep ok σ τ) : FlipStep ok τ σ := by
  rcases h with ⟨J, b, hJ, hσ, rfl⟩
  refine ⟨J, !b, hJ, fun i hi => by simp [flipOn, hi, hσ i hi], ?_⟩
  funext i; by_cases hi : i ∈ J <;> simp [flipOn, hi]

omit [Fintype V] in
private lemma inForest_reach_symm {T : Finset V} (ok : Finset {u : V // u ∈ T} → Prop)
    {σ τ : {u : V // u ∈ T} → Bool}
    (h : Relation.ReflTransGen (FlipStep ok) σ τ) :
    Relation.ReflTransGen (FlipStep ok) τ σ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (inForest_flipStep_symm ok hst) ih

private lemma inForest_classOf_eq_iff {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} (v : V)
    (σ τ : {u : V // u ∈ T} → Bool) :
    inForestClassOf G 𝒟 T v σ = inForestClassOf G 𝒟 T v τ ↔
      Relation.ReflTransGen (FlipStep (· ∈ inForestMovesIn G 𝒟 T v)) σ τ := by
  constructor
  · intro hEq
    have hτ : τ ∈ inForestClassOf G 𝒟 T v τ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ τ, Relation.ReflTransGen.refl⟩
    rw [← hEq] at hτ
    exact (Finset.mem_filter.mp hτ).2
  · intro hr; ext ρ
    simp only [inForestClassOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (inForest_reach_symm _ hr).trans h, fun h => hr.trans h⟩

private lemma inForest_liftPath {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {u v : V}
    (hSub : inForestSubT G T u ⊆ inForestSubT G T v)
    {σ₁ σ₂ : {z : V // z ∈ T} → Bool} (bg : {z : V // z ∈ T} → Bool)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ inForestMovesIn G 𝒟 T u)) σ₁ σ₂) :
    Relation.ReflTransGen (FlipStep (· ∈ inForestMovesIn G 𝒟 T v))
      (fun w => if w.1 ∈ inForestSubT G T u then σ₁ w else bg w)
      (fun w => if w.1 ∈ inForestSubT G T u then σ₂ w else bg w) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    rcases hst with ⟨J, b, hJ, hmono, rfl⟩
    have hJsub : J.image Subtype.val ⊆ inForestSubT G T u := (Finset.mem_filter.mp hJ).2
    have hJv : J ∈ inForestMovesIn G 𝒟 T v :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hJ).1, hJsub.trans hSub⟩
    refine Relation.ReflTransGen.tail ih ⟨J, b, hJv, ?_, ?_⟩
    · intro w hw
      have hwU : w.1 ∈ inForestSubT G T u := hJsub (Finset.mem_image_of_mem Subtype.val hw)
      simp [hwU, hmono w hw]
    · funext w
      by_cases hwJ : w ∈ J
      · have hwU : w.1 ∈ inForestSubT G T u := hJsub (Finset.mem_image_of_mem Subtype.val hwJ)
        simp [flipOn, hwJ, hwU]
      · by_cases hwU : w.1 ∈ inForestSubT G T u <;> simp [flipOn, hwJ, hwU]

private lemma inForest_subT_mono {G : SemiMarkovianGraph V Empty} {T : Finset V} {a b : V}
    (ha : a ∈ inForestSubT G T b) : inForestSubT G T a ⊆ inForestSubT G T b := by
  intro w hw
  rcases G.mem_ancIn_iff.mp hw with ⟨a', ha', hwT, hwa'⟩
  rw [Finset.mem_singleton.mp (Finset.mem_inter.mp ha').1] at hwa'
  rcases G.mem_ancIn_iff.mp ha with ⟨b', hb', _, hab'⟩
  exact G.mem_ancIn_iff.mpr ⟨b', hb', hwT, hwa'.trans hab'⟩

private lemma inForest_fringe_disj {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {T : Finset V} {v : V} {B : Finset V} (hB : IsRootedSubtree G v B) (hBT : B ⊆ T) :
    (∀ u ∈ inForestFringeT G T B, Disjoint (inForestSubT G T u) B) ∧
    (∀ u₁ ∈ inForestFringeT G T B, ∀ u₂ ∈ inForestFringeT G T B, u₁ ≠ u₂ →
      Disjoint (inForestSubT G T u₁) (inForestSubT G T u₂)) ∧
    (∀ u ∈ inForestFringeT G T B, inForestSubT G T u ⊆ inForestSubT G T v) ∧
    (∀ w ∈ inForestSubT G T v, w ∈ B ∨ ∃ u ∈ inForestFringeT G T B, w ∈ inForestSubT G T u) := by
  have hLeaveB : ∀ {b z : V}, b ∈ B → z ∉ B → Relation.ReflTransGen (G.dirIn T) b z →
      Relation.TransGen G.dir v z := by
    intro b z hb hz hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hb hz
    | @head p q hpq hqz ih =>
      by_cases hpv : p = v
      · subst hpv
        exact Relation.TransGen.head' hpq.2.2 (Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hqz)
      · have hqB : q ∈ B := isRootedSubtree_child_mem hF hB (Finset.mem_erase.mpr ⟨hpv, hb⟩) hpq.2.2
        exact ih hqB
  have hFr_child : ∀ u ∈ inForestFringeT G T B, ∃ b ∈ B, G.dir u b := fun u hu =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
  have h1 : ∀ u ∈ inForestFringeT G T B, Disjoint (inForestSubT G T u) B := by
    intro u hu
    rw [Finset.disjoint_left]; intro w hwU hwB
    have huNotB : u ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).2
    rcases G.mem_ancIn_iff.mp hwU with ⟨u', hu', _, hwu⟩
    rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hu').1] at hwu
    have hv_to_u : Relation.TransGen G.dir v u := hLeaveB hwB huNotB hwu
    rcases hFr_child u hu with ⟨b, hbB, hub⟩
    have hb_to_v : Relation.ReflTransGen G.dir b v := by
      by_cases hbv : b = v
      · rw [hbv]
      · exact (reachVia_imp_transGen hbv (hB.2 b (Finset.mem_erase.mpr ⟨hbv, hbB⟩))).to_reflTransGen
    exact G.acyclic v (transGen_trans_reflTransGen (Relation.TransGen.tail hv_to_u hub) hb_to_v)
  have h2 : ∀ u₁ ∈ inForestFringeT G T B, ∀ u₂ ∈ inForestFringeT G T B, u₁ ≠ u₂ →
      Disjoint (inForestSubT G T u₁) (inForestSubT G T u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    have hLin : ∀ {a x y : V}, Relation.ReflTransGen (G.dirIn T) a x →
        Relation.ReflTransGen (G.dirIn T) a y →
        Relation.ReflTransGen (G.dirIn T) x y ∨ Relation.ReflTransGen (G.dirIn T) y x := by
      intro a x y hx hy
      induction hx using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl hy
      | @head p q hpq _ ih =>
        rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨q', hpq', hq'y⟩
        · exact Or.inr (Relation.ReflTransGen.head hpq ‹_›)
        · have hqq' : q = q' := inForest_dir_unique hF hpq.2.2 hpq'.2.2
          subst hqq'; exact ih hq'y
    rcases G.mem_ancIn_iff.mp hw₁ with ⟨x₁, hx₁, _, hwx₁⟩
    rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hx₁).1] at hwx₁
    rcases G.mem_ancIn_iff.mp hw₂ with ⟨x₂, hx₂, _, hwx₂⟩
    rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hx₂).1] at hwx₂
    have hBad : ∀ {a b : V}, a ∈ inForestFringeT G T B → b ∈ inForestFringeT G T B → a ≠ b →
        Relation.ReflTransGen (G.dirIn T) a b → False := by
      intro a b ha hb hab hp
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨c, hac, hcb⟩
      · exact hab rfl
      · rcases hFr_child a ha with ⟨b₀, hb₀B, hab₀⟩
        have hcb₀ : c = b₀ := inForest_dir_unique hF hac.2.2 hab₀
        subst hcb₀
        have hv_b : Relation.TransGen G.dir v b :=
          hLeaveB hb₀B (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).2).2 hcb
        rcases hFr_child b hb with ⟨b₁, hb₁B, hbb₁⟩
        have hb₁_v : Relation.ReflTransGen G.dir b₁ v := by
          by_cases h1v : b₁ = v
          · rw [h1v]
          · exact (reachVia_imp_transGen h1v (hB.2 b₁ (Finset.mem_erase.mpr ⟨h1v, hb₁B⟩))).to_reflTransGen
        exact G.acyclic v (transGen_trans_reflTransGen (Relation.TransGen.tail hv_b hbb₁) hb₁_v)
    rcases hLin hwx₁ hwx₂ with h12 | h21
    · exact hBad hu₁ hu₂ hne h12
    · exact hBad hu₂ hu₁ hne.symm h21
  have h3 : ∀ u ∈ inForestFringeT G T B, inForestSubT G T u ⊆ inForestSubT G T v := by
    intro u hu
    apply inForest_subT_mono
    rcases hFr_child u hu with ⟨b, hbB, hub⟩
    have huT : u ∈ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).1
    have hbSub : b ∈ inForestSubT G T v := by
      have h := isRootedSubtree_mem_ancIn hB hbB
      rcases G.mem_ancIn_iff.mp h with ⟨v', hv', _, hbv⟩
      rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hv').1] at hbv
      exact G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hBT hB.1⟩,
        hBT hbB, Relation.ReflTransGen.mono (fun _ _ e => ⟨hBT e.1, hBT e.2.1, e.2.2⟩) _ _ hbv⟩
    exact G.ancIn_closed huT hbSub hub
  have h4 : ∀ w ∈ inForestSubT G T v, w ∈ B ∨ ∃ u ∈ inForestFringeT G T B, w ∈ inForestSubT G T u := by
    intro w hw
    by_cases hwB : w ∈ B
    · exact Or.inl hwB
    · right
      rcases G.mem_ancIn_iff.mp hw with ⟨v', hv', _, hwv⟩
      rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hv').1] at hwv
      have hex : ∀ a, Relation.ReflTransGen (G.dirIn T) a v → a ∉ B →
          ∃ u ∈ inForestFringeT G T B, a ∈ inForestSubT G T u := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp (fun h => absurd hB.1 h) ?_
        intro p q hpq _ ih hpNotB
        by_cases hqB : q ∈ B
        · refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, q, hqB, hpq.2.2⟩,
            Finset.mem_sdiff.mpr ⟨hpq.1, hpNotB⟩⟩, ?_⟩
          exact G.mem_ancIn_iff.mpr ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self p, hpq.1⟩,
            hpq.1, Relation.ReflTransGen.refl⟩
        · rcases ih hqB with ⟨u, huFr, hqU⟩
          exact ⟨u, huFr, G.ancIn_closed hpq.1 hqU hpq.2.2⟩
      exact hex w hwv hwB
  exact ⟨h1, h2, h3, h4⟩

private lemma inForest_choose_valid_congr {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {u : V} {w : {z : V // z ∈ T}}
    {q₁ q₂ : InForestQDom T} (h : q₁ = q₂) :
    (if hv : inForestValidState G 𝒟 T u q₁ then Classical.choose hv w else false) =
    (if hv : inForestValidState G 𝒟 T u q₂ then Classical.choose hv w else false) := by
  subst h; rfl

private lemma inForest_choose_valid_u_congr {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {u₁ u₂ : V} {w : {z : V // z ∈ T}}
    {o : ObsAssign (uniformProdDom V (InForestQDom T))} (hu : u₁ = u₂) :
    (if hv : inForestValidState G 𝒟 T u₁ (o u₁).1 then Classical.choose hv w else false) =
    (if hv : inForestValidState G 𝒟 T u₂ (o u₂).1 then Classical.choose hv w else false) := by
  subst hu; rfl

private lemma inForest_choose_valid_eq {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {u₁ u₂ : V} {w : {z : V // z ∈ T}}
    {o : ObsAssign (uniformProdDom V (InForestQDom T))}
    (hu : u₁ = u₂) (hv₂ : inForestValidState G 𝒟 T u₂ (o u₂).1) :
    (if hv : inForestValidState G 𝒟 T u₁ (o u₁).1 then Classical.choose hv w else false) =
    Classical.choose hv₂ w := by
  subst hu; rw [dite_eq_left hv₂]

private lemma inForest_glueSub_congr {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {v : V} {B : Finset V} {s : Bool}
    {o₁ o₂ : ObsAssign (uniformProdDom V (InForestQDom T))}
    (hEq : ∀ u ∈ inForestFringeT G T B, (o₁ u).1 = (o₂ u).1) :
    inForestGlueSub G 𝒟 T v B s o₁ = inForestGlueSub G 𝒟 T v B s o₂ := by
  dsimp only [inForestGlueSub]
  apply congrArg (inForestClassOf G 𝒟 T v)
  funext w
  by_cases hwB : w.1 ∈ B
  · rw [ite_eq_left hwB, ite_eq_left hwB]
  · rw [ite_eq_right hwB, ite_eq_right hwB]
    by_cases hex : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u
    · rw [dite_eq_left hex, dite_eq_left hex]
      exact inForest_choose_valid_congr (hEq _ (Classical.choose_spec hex).1)
    · rw [dite_eq_right hex, dite_eq_right hex]

private lemma inForest_indSub_congr {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {x₀ : V} {s : Bool} {v : V} {B : Finset V}
    {o₁ o₂ : ObsAssign (uniformProdDom V (InForestQDom T))}
    (hv : (o₁ v).1 = (o₂ v).1)
    (hFr : ∀ u ∈ inForestFringeT G T B, (o₁ u).1 = (o₂ u).1) :
    inForestIndSub G 𝒟 T x₀ s v B o₁ = inForestIndSub G 𝒟 T x₀ s v B o₂ := by
  have hValIff : (∀ u ∈ inForestFringeT G T B, inForestValidState G 𝒟 T u (o₁ u).1) ↔
      (∀ u ∈ inForestFringeT G T B, inForestValidState G 𝒟 T u (o₂ u).1) :=
    forall₂_congr (fun u hu => by rw [hFr u hu])
  dsimp only [inForestIndSub]
  by_cases hV : ∀ u ∈ inForestFringeT G T B, inForestValidState G 𝒟 T u (o₁ u).1
  · rw [ite_eq_left hV, ite_eq_left (hValIff.mp hV)]
    by_cases hvx : v = x₀
    · rw [ite_eq_left hvx, ite_eq_left hvx, inForest_glueSub_congr hFr]
    · rw [ite_eq_right hvx, ite_eq_right hvx, hv, inForest_glueSub_congr hFr]
  · rw [ite_eq_right hV, ite_eq_right (fun h => hV (hValIff.mpr h))]

private lemma inForest_fringeT_singleton {G : SemiMarkovianGraph V Empty} {T : Finset V}
    (v : V) : inForestFringeT G T {v} = inForestPaT G T v := by
  ext u
  simp only [inForestFringeT, inForestPaT, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨hpa, huT, _⟩; exact ⟨hpa, huT⟩
  · rintro ⟨hpa, huT⟩
    refine ⟨hpa, huT, fun huv => ?_⟩
    rcases (Finset.mem_filter.mp hpa).2 with ⟨z, hz, hdir⟩
    rw [Finset.mem_singleton.mp hz] at hdir
    exact G.acyclic v (Relation.TransGen.single (huv ▸ hdir))

private lemma inForest_glueSub_spec {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {v : V} {B : Finset V}
    (hB : IsRootedSubtree G v B) (hBT : B ⊆ T) (s : Bool)
    (o : ObsAssign (uniformProdDom V (InForestQDom T)))
    (hAllV : ∀ u ∈ inForestFringeT G T B, inForestValidState G 𝒟 T u (o u).1)
    (rep : V → ({u : V // u ∈ T} → Bool))
    (hRep : ∀ u ∈ inForestFringeT G T B,
      (∀ w, w.1 ∉ inForestSubT G T u → rep u w = false) ∧
      (o u).1 = inForestClassOf G 𝒟 T u (rep u)) :
    inForestGlueSub G 𝒟 T v B s o = inForestClassOf G 𝒟 T v (fun w =>
      if w.1 ∈ B then s
      else if h : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u then
        rep (Classical.choose h) w
      else false) := by
  rcases inForest_fringe_disj hF hB hBT with ⟨hDisjB, hDisjFF, hSubV, _⟩
  let mkCol (S : Finset V) : {u : V // u ∈ T} → Bool := fun w =>
    if w.1 ∈ B then s
    else if h : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u then
      let u := Classical.choose h
      if u ∈ S then rep u w
      else if hv : inForestValidState G 𝒟 T u (o u).1 then Classical.choose hv w else false
    else false
  have hStepS : ∀ S : Finset V, S ⊆ inForestFringeT G T B →
      inForestClassOf G 𝒟 T v (mkCol ∅) = inForestClassOf G 𝒟 T v (mkCol S) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert u S' huS' ih =>
      rw [ih ((Finset.subset_insert u S').trans hS)]
      have huFr : u ∈ inForestFringeT G T B := hS (Finset.mem_insert_self u S')
      have huV : inForestValidState G 𝒟 T u (o u).1 := hAllV u huFr
      have hEqClass : inForestClassOf G 𝒟 T u (Classical.choose huV) = inForestClassOf G 𝒟 T u (rep u) :=
        (Classical.choose_spec huV).2.symm.trans (hRep u huFr).2
      have hPathU := (inForest_classOf_eq_iff u _ _).mp hEqClass
      have hLifted := inForest_liftPath (hSubV u huFr) (mkCol S') hPathU
      have hL : (fun w => if w.1 ∈ inForestSubT G T u then Classical.choose huV w else mkCol S' w) =
          mkCol S' := by
        funext w
        by_cases hwU : w.1 ∈ inForestSubT G T u
        · have hwNotB : w.1 ∉ B := Finset.disjoint_left.mp (hDisjB u huFr) hwU
          have hex : ∃ u' ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u' := ⟨u, huFr, hwU⟩
          have hch : Classical.choose hex = u := by
            by_contra hne
            have hspec := Classical.choose_spec hex
            exact Finset.disjoint_left.mp (hDisjFF _ hspec.1 u huFr hne) hspec.2 hwU
          dsimp only [mkCol]
          rw [ite_eq_left hwU, ite_eq_right hwNotB, dite_eq_left hex,
              ite_eq_right (hch.symm ▸ huS')]
          exact (inForest_choose_valid_eq hch huV).symm
        · rw [ite_eq_right hwU]
      have hR : (fun w => if w.1 ∈ inForestSubT G T u then rep u w else mkCol S' w) =
          mkCol (insert u S') := by
        funext w
        by_cases hwU : w.1 ∈ inForestSubT G T u
        · have hwNotB : w.1 ∉ B := Finset.disjoint_left.mp (hDisjB u huFr) hwU
          have hex : ∃ u' ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u' := ⟨u, huFr, hwU⟩
          have hch : Classical.choose hex = u := by
            by_contra hne
            have hspec := Classical.choose_spec hex
            exact Finset.disjoint_left.mp (hDisjFF _ hspec.1 u huFr hne) hspec.2 hwU
          dsimp only [mkCol]
          rw [ite_eq_left hwU, ite_eq_right hwNotB, dite_eq_left hex,
              ite_eq_left (hch.symm ▸ Finset.mem_insert_self u S'), hch]
        · dsimp only [mkCol]
          rw [ite_eq_right hwU]
          by_cases hwB : w.1 ∈ B
          · rw [ite_eq_left hwB, ite_eq_left hwB]
          · rw [ite_eq_right hwB, ite_eq_right hwB]
            by_cases hex : ∃ u' ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u'
            · rw [dite_eq_left hex, dite_eq_left hex]
              have hch_ne : Classical.choose hex ≠ u := fun h => hwU (h ▸ (Classical.choose_spec hex).2)
              simp only [Finset.mem_insert, hch_ne, false_or]
            · rw [dite_eq_right hex, dite_eq_right hex]
      rw [hL, hR] at hLifted
      exact (inForest_classOf_eq_iff v _ _).mpr hLifted
  have h0 : inForestGlueSub G 𝒟 T v B s o = inForestClassOf G 𝒟 T v (mkCol ∅) := by
    dsimp only [inForestGlueSub, mkCol]
    apply congrArg (inForestClassOf G 𝒟 T v); funext w
    by_cases hwB : w.1 ∈ B
    · rw [ite_eq_left hwB, ite_eq_left hwB]
    · rw [ite_eq_right hwB, ite_eq_right hwB]
      by_cases hex : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u
      · rw [dite_eq_left hex, dite_eq_left hex, ite_eq_right (Finset.notMem_empty _)]
      · rw [dite_eq_right hex, dite_eq_right hex]
  have hEnd : inForestClassOf G 𝒟 T v (mkCol (inForestFringeT G T B)) =
      inForestClassOf G 𝒟 T v (fun w =>
        if w.1 ∈ B then s
        else if h : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u then
          rep (Classical.choose h) w
        else false) := by
    apply congrArg (inForestClassOf G 𝒟 T v); funext w; dsimp only [mkCol]
    by_cases hwB : w.1 ∈ B
    · rw [ite_eq_left hwB, ite_eq_left hwB]
    · rw [ite_eq_right hwB, ite_eq_right hwB]
      by_cases hex : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u
      · rw [dite_eq_left hex, dite_eq_left hex, ite_eq_left (Classical.choose_spec hex).1]
      · rw [dite_eq_right hex, dite_eq_right hex]
  exact h0.trans ((hStepS (inForestFringeT G T B) Finset.Subset.rfl).trans hEnd)

private lemma inForest_pv_pos {G : SemiMarkovianGraph V Empty}
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) (x₀ : V) (s : Bool)
    (v : V) (o : ObsAssign (uniformProdDom V (InForestQDom T))) (l : ∀ _ : Empty, PUnit) :
    0 < inForestPV G 𝒟 T x₀ s v o l := by
  have hQcard_pos : (0 : ℝ) < (Fintype.card (InForestQDom T) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hind_bd : 0 ≤ inForestIndSub G 𝒟 T x₀ s v {v} o ∧ inForestIndSub G 𝒟 T x₀ s v {v} o ≤ 1 := by
    dsimp only [inForestIndSub]; split_ifs <;> norm_num
  have hwchi_prod_abs : ∀ S : Finset V, |∏ w ∈ S, wchi (o w).2| = 1 := fun S => by
    rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun w _ => abs_wchi (o w).2)
  dsimp only [inForestPV]
  split_ifs with hvT
  · have habs : |((1 : ℝ) / (4 * (Fintype.card (InForestQDom T) : ℝ))) * wchi (o v).2 *
        (∏ e ∈ inForestExtPa G T v, wchi (o e).2) * (∏ u ∈ inForestPaT G T v, wchi (o u).2) *
        inForestIndSub G 𝒟 T x₀ s v {v} o| ≤
        (1 : ℝ) / (4 * (Fintype.card (InForestQDom T) : ℝ)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
          abs_wchi, hwchi_prod_abs, hwchi_prod_abs, mul_one, mul_one, mul_one,
          abs_of_nonneg hind_bd.1]
      exact mul_le_of_le_one_right (by positivity) hind_bd.2
    have hlt : (1 : ℝ) / (4 * (Fintype.card (InForestQDom T) : ℝ)) <
        (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith [(abs_le.mp habs).1]
  · positivity

private noncomputable def inForestModel (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (T : Finset V) (x₀ : V) (s : Bool) :
    CausalModel G (uniformProdDom V (InForestQDom T)) where
  DomU := fun _ => PUnit
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun _ _ => 1
  pU_nonneg := fun u => u.elim
  pU_sum_one := fun u => u.elim
  pV := inForestPV G 𝒟 T x₀ s
  pV_nonneg := fun v o l => le_of_lt (inForest_pv_pos 𝒟 T x₀ s v o l)
  pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
    dsimp only [inForestPV]
    split_ifs with hvT
    · have heEq : (∏ e ∈ inForestExtPa G T v, wchi (o₁ e).2) =
          ∏ e ∈ inForestExtPa G T v, wchi (o₂ e).2 :=
        Finset.prod_congr rfl (fun e he => by
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 with ⟨z, hz, hd⟩
          rw [Finset.mem_singleton.mp hz] at hd; rw [hdir e hd])
      have huEq : (∏ u ∈ inForestPaT G T v, wchi (o₁ u).2) =
          ∏ u ∈ inForestPaT G T v, wchi (o₂ u).2 :=
        Finset.prod_congr rfl (fun u hu => by
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 with ⟨z, hz, hd⟩
          rw [Finset.mem_singleton.mp hz] at hd; rw [hdir u hd])
      have hIndEq : inForestIndSub G 𝒟 T x₀ s v {v} o₁ = inForestIndSub G 𝒟 T x₀ s v {v} o₂ :=
        inForest_indSub_congr (congrArg Prod.fst hv) (fun u hu => by
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 with ⟨z, hz, hd⟩
          rw [Finset.mem_singleton.mp hz] at hd; exact congrArg Prod.fst (hdir u hd))
      rw [hv, heEq, huEq, hIndEq]
    · rfl
  pV_sum_one := fun v o _ => by
    have hQcard_ne : (Fintype.card (InForestQDom T) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
    have hunif : ∑ _val : InForestQDom T × Bool, ((1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hQcard_ne]
    have hv_not_pa : v ∉ paSet G {v} := fun hv => by
      rcases (Finset.mem_filter.mp hv).2 with ⟨z, hz, hdir⟩
      rw [Finset.mem_singleton.mp hz] at hdir
      exact G.acyclic v (Relation.TransGen.single hdir)
    dsimp only [inForestPV]
    split_ifs with hvT
    · rw [Finset.sum_add_distrib, hunif]
      suffices h0 : ∑ val : InForestQDom T × Bool,
          ((1 : ℝ) / (4 * (Fintype.card (InForestQDom T) : ℝ))) * wchi (Function.update o v val v).2 *
            (∏ e ∈ inForestExtPa G T v, wchi (Function.update o v val e).2) *
            (∏ u ∈ inForestPaT G T v, wchi (Function.update o v val u).2) *
            inForestIndSub G 𝒟 T x₀ s v {v} (Function.update o v val) = 0 by linarith
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro q _
      have hIndepB : ∀ b : Bool,
          ((1 : ℝ) / (4 * (Fintype.card (InForestQDom T) : ℝ))) * wchi (Function.update o v (q, b) v).2 *
            (∏ e ∈ inForestExtPa G T v, wchi (Function.update o v (q, b) e).2) *
            (∏ u ∈ inForestPaT G T v, wchi (Function.update o v (q, b) u).2) *
            inForestIndSub G 𝒟 T x₀ s v {v} (Function.update o v (q, b)) =
          wchi b * (((1 : ℝ) / (4 * (Fintype.card (InForestQDom T) : ℝ))) *
            (∏ e ∈ inForestExtPa G T v, wchi (o e).2) * (∏ u ∈ inForestPaT G T v, wchi (o u).2) *
            inForestIndSub G 𝒟 T x₀ s v {v} (Function.update o v (q, false))) := by
        intro b
        rw [Function.update_self]
        have heEq : (∏ e ∈ inForestExtPa G T v, wchi (Function.update o v (q, b) e).2) =
            ∏ e ∈ inForestExtPa G T v, wchi (o e).2 := Finset.prod_congr rfl (fun e he => by
          have hne : e ≠ v := fun h => hv_not_pa (h ▸ (Finset.mem_filter.mp he).1)
          rw [Function.update_of_ne hne])
        have huEq : (∏ u ∈ inForestPaT G T v, wchi (Function.update o v (q, b) u).2) =
            ∏ u ∈ inForestPaT G T v, wchi (o u).2 := Finset.prod_congr rfl (fun u hu => by
          have hne : u ≠ v := fun h => hv_not_pa (h ▸ (Finset.mem_filter.mp hu).1)
          rw [Function.update_of_ne hne])
        have hiEq : inForestIndSub G 𝒟 T x₀ s v {v} (Function.update o v (q, b)) =
            inForestIndSub G 𝒟 T x₀ s v {v} (Function.update o v (q, false)) :=
          inForest_indSub_congr (by rw [Function.update_self, Function.update_self]) (fun u hu => by
            have hne : u ≠ v := fun h => hv_not_pa (h ▸ (Finset.mem_filter.mp hu).1)
            rw [Function.update_of_ne hne, Function.update_of_ne hne])
        rw [heEq, huEq, hiEq]; ring
      simp_rw [hIndepB, ← Finset.sum_mul, sum_wchi_bool, zero_mul]
    · exact hunif

private lemma inForest_subtree_eval {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {T : Finset V} {x₀ : V}
    (hT_root : IsRootedSubtree G x₀ T) :
    ∀ (k : ℕ) (v : V) (B : Finset V), B.card ≤ k →
      IsRootedSubtree G v B → B ⊆ T →
      ∀ (s : Bool) (o : ObsAssign (uniformProdDom V (InForestQDom T))),
      sumOverSet (B \ {v}) ((inForestModel G 𝒟 T x₀ s).Q B) o =
        (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ)) +
          ((1 : ℝ) / (2 * (2 * (Fintype.card (InForestQDom T) : ℝ)) ^ B.card)) *
            wchi (o v).2 * (∏ e ∈ inForestExtSub G T B, wchi (o e).2) *
            (∏ u ∈ inForestFringeT G T B, wchi (o u).2) * inForestIndSub G 𝒟 T x₀ s v B o := by
  have hQcard_ne : (Fintype.card (InForestQDom T) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hv_not_pa : ∀ v : V, v ∉ paSet G {v} := fun v hv => by
    rcases (Finset.mem_filter.mp hv).2 with ⟨z, hz, hdir⟩
    rw [Finset.mem_singleton.mp hz] at hdir
    exact G.acyclic v (Relation.TransGen.single hdir)
  intro k
  induction k with
  | zero =>
    intro v B hcard hB
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨v, hB.1⟩
    omega
  | succ k ih =>
    intro v B hcard hB hBT s o
    by_cases hSing : B = {v}
    · subst hSing
      rw [Finset.sdiff_self, sumOverSet_empty, CausalModel.Q_markovian, Finset.prod_singleton]
      have hvT : v ∈ T := hBT (Finset.mem_singleton_self v)
      have hFr : inForestFringeT G T {v} = inForestPaT G T v := inForest_fringeT_singleton v
      have hExt : inForestExtSub G T {v} = inForestExtPa G T v := rfl
      dsimp only [inForestModel, inForestPV]
      rw [ite_eq_left hvT, hFr, hExt, Finset.card_singleton, pow_one]
      ring
    · have hNe : (B.erase v).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hSing; ext w; simp only [Finset.mem_singleton]
        constructor
        · intro hw; by_contra hne
          have hm : w ∈ B.erase v := Finset.mem_erase.mpr ⟨hne, hw⟩
          rw [hempty] at hm; exact Finset.notMem_empty w hm
        · rintro rfl; exact hB.1
      rcases exists_leaf_in_finset hNe with ⟨u₀, hu₀Er, hu₀Leaf⟩
      have hu₀ne : u₀ ≠ v := (Finset.mem_erase.mp hu₀Er).1
      have hu₀B : u₀ ∈ B := (Finset.mem_erase.mp hu₀Er).2
      have hu₀T : u₀ ∈ T := hBT hu₀B
      have hu₀NoPaB : ∀ w ∈ B, ¬ G.dir w u₀ := by
        intro w hwB hwu
        by_cases hwv : w = v
        · have htr := reachVia_imp_transGen hu₀ne (hB.2 u₀ hu₀Er)
          exact G.acyclic v (Relation.TransGen.head (hwv ▸ hwu) htr)
        · exact hu₀Leaf w (Finset.mem_erase.mpr ⟨hwv, hwB⟩) hwu
      set B' : Finset V := B.erase u₀
      have hc₀_ex : ∃ c₀ ∈ B', G.dir u₀ c₀ := by
        have hreach := hB.2 u₀ hu₀Er
        rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c₀, hu₀c, hc₀v⟩
        · exact absurd rfl hu₀ne
        · have hc₀B : c₀ ∈ B := by
            rcases Relation.ReflTransGen.cases_head hc₀v with rfl | ⟨_, hm, _⟩
            · exact hB.1
            · exact (Finset.mem_erase.mp hm.1).2
          have hc₀ne : c₀ ≠ u₀ := fun h => G.acyclic u₀ (Relation.TransGen.single (h ▸ hu₀c.2))
          exact ⟨c₀, Finset.mem_erase.mpr ⟨hc₀ne, hc₀B⟩, hu₀c.2⟩
      rcases hc₀_ex with ⟨c₀, hc₀B', hu₀c₀⟩
      have hB'_root : IsRootedSubtree G v B' := by
        refine ⟨Finset.mem_erase.mpr ⟨hu₀ne.symm, hB.1⟩, ?_⟩
        intro w hw
        have hwne : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwB' : w ∈ B' := (Finset.mem_erase.mp hw).2
        have hwB : w ∈ B := (Finset.mem_erase.mp hwB').2
        have hreach := hB.2 w (Finset.mem_erase.mpr ⟨hwne, hwB⟩)
        have havoid : ∀ a, reachVia G (B.erase v) a v → a ≠ u₀ → reachVia G (B'.erase v) a v := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp (fun _ => Relation.ReflTransGen.refl) ?_
          intro p q hpq _ ih hpne
          have hqne : q ≠ u₀ := fun h => hu₀NoPaB p (Finset.mem_erase.mp hpq.1).2 (h ▸ hpq.2)
          exact Relation.ReflTransGen.head
            ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hpq.1).1,
              Finset.mem_erase.mpr ⟨hpne, (Finset.mem_erase.mp hpq.1).2⟩⟩, hpq.2⟩
            (ih hqne)
        exact havoid w hreach (Finset.mem_erase.mp hwB').1
      have hB'_sub : B' ⊆ T := (Finset.erase_subset u₀ B).trans hBT
      have hB'_card : B'.card ≤ k := by
        dsimp only [B']; rw [Finset.card_erase_of_mem hu₀B]; omega
      have hSdiffSplit : B \ {v} = insert u₀ (B' \ {v}) := by
        ext w; simp only [B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        by_cases hwu : w = u₀
        · subst hwu; simp [hu₀B, hu₀ne]
        · simp [hwu]
      have hu₀NotSdiff : u₀ ∉ B' \ {v} := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hu₀FrB' : u₀ ∈ inForestFringeT G T B' :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, c₀, hc₀B', hu₀c₀⟩,
          Finset.mem_sdiff.mpr ⟨hu₀T, Finset.notMem_erase u₀ B⟩⟩
      have hExtDisj : Disjoint (inForestExtSub G T B') (inForestExtPa G T u₀) := by
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2 with ⟨b1, hb1B', heb1⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2 with ⟨b2, hb2, heb2⟩
        rw [Finset.mem_singleton.mp hb2] at heb2
        exact (Finset.mem_erase.mp hb1B').1 (inForest_dir_unique hF heb1 heb2)
      have hExtEq : inForestExtSub G T B = inForestExtSub G T B' ∪ inForestExtPa G T u₀ := by
        ext e; simp only [inForestExtSub, inForestExtPa, paSet, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨b, hbB, heb⟩, heNotT⟩
          by_cases hbu : b = u₀
          · exact Or.inr ⟨⟨u₀, rfl, hbu ▸ heb⟩, heNotT⟩
          · exact Or.inl ⟨⟨b, Finset.mem_erase.mpr ⟨hbu, hbB⟩, heb⟩, heNotT⟩
        · rintro (⟨⟨b, hbB', heb⟩, heNotT⟩ | ⟨⟨b, hbu, heu⟩, heNotT⟩)
          · exact ⟨⟨b, (Finset.mem_erase.mp hbB').2, heb⟩, heNotT⟩
          · exact ⟨⟨u₀, hu₀B, hbu ▸ heu⟩, heNotT⟩
      have hFrDisj : Disjoint ((inForestFringeT G T B').erase u₀) (inForestPaT G T u₀) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hwB' := (Finset.mem_erase.mp hw1).2
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hwB').1).2 with ⟨b1, hb1B', hwb1⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2 with ⟨b2, hb2, hwb2⟩
        rw [Finset.mem_singleton.mp hb2] at hwb2
        exact (Finset.mem_erase.mp hb1B').1 (inForest_dir_unique hF hwb1 hwb2)
      have hFrEq : inForestFringeT G T B = (inForestFringeT G T B').erase u₀ ∪ inForestPaT G T u₀ := by
        ext w; simp only [inForestFringeT, inForestPaT, paSet, Finset.mem_union, Finset.mem_erase,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨b, hbB, hwb⟩, hwT, hwNotB⟩
          by_cases hbu : b = u₀
          · exact Or.inr ⟨⟨u₀, rfl, hbu ▸ hwb⟩, hwT⟩
          · refine Or.inl ⟨fun h => hwNotB (h ▸ hu₀B), ⟨b, Finset.mem_erase.mpr ⟨hbu, hbB⟩, hwb⟩, hwT,
              fun h => hwNotB (Finset.mem_erase.mp h).2⟩
        · rintro (⟨hwne, ⟨b, hbB', hwb⟩, hwT, hwNotB'⟩ | ⟨⟨b, hbu, hwu⟩, hwT⟩)
          · exact ⟨⟨b, (Finset.mem_erase.mp hbB').2, hwb⟩, hwT,
              fun hwB => hwNotB' (Finset.mem_erase.mpr ⟨hwne, hwB⟩)⟩
          · exact ⟨⟨u₀, hu₀B, hbu ▸ hwu⟩, hwT, fun hwB => hu₀NoPaB w hwB (hbu ▸ hwu)⟩
      rw [hSdiffSplit, sumOverSet_insert hu₀NotSdiff]
      have hInner : ∀ x₀' : (uniformProdDom V (InForestQDom T)).Dom u₀,
          sumOverSet (B' \ {v}) ((inForestModel G 𝒟 T x₀ s).Q B) (Function.update o u₀ x₀') =
            (inForestModel G 𝒟 T x₀ s).pV u₀ (Function.update o u₀ x₀') (fun u => u.elim) *
            sumOverSet (B' \ {v}) ((inForestModel G 𝒟 T x₀ s).Q B') (Function.update o u₀ x₀') := by
        intro x₀'
        have hSplitQ : ∀ o' : ObsAssign (uniformProdDom V (InForestQDom T)),
            (inForestModel G 𝒟 T x₀ s).Q B o' =
              (inForestModel G 𝒟 T x₀ s).pV u₀ o' (fun u => u.elim) *
              (inForestModel G 𝒟 T x₀ s).Q B' o' := fun o' => by
          rw [CausalModel.Q_markovian _ B, CausalModel.Q_markovian _ B']
          conv_lhs => rw [← Finset.insert_erase hu₀B, Finset.prod_insert (Finset.notMem_erase u₀ B)]
        rw [sumOverSet_congr (fun o' _ => hSplitQ o')]
        apply sumOverSet_mul_const_left
        intro o' ho'
        apply (inForestModel G 𝒟 T x₀ s).pV_local u₀ o' (Function.update o u₀ x₀') _ _
        · exact ho' u₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₀, hu₀NotSdiff⟩)
        · intro w hwu
          exact ho' w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hw =>
            hu₀NoPaB w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2 hwu⟩)
        · intro u; exact u.elim
      simp_rw [hInner, ih v B' hB'_card hB'_root hB'_sub s]
      have hu₀_not_x₀ : u₀ ≠ x₀ := by
        intro heq
        have hvT : v ∈ T := hBT hB.1
        have h1 : Relation.TransGen G.dir x₀ v := heq ▸ reachVia_imp_transGen hu₀ne (hB.2 u₀ hu₀Er)
        have h2 : Relation.ReflTransGen G.dir v x₀ := by
          by_cases hvx : v = x₀
          · rw [hvx]
          · exact (reachVia_imp_transGen hvx (hT_root.2 v (Finset.mem_erase.mpr ⟨hvx, hvT⟩))).to_reflTransGen
        exact G.acyclic x₀ (transGen_trans_reflTransGen h1 h2)
      have hGlueStep : (∀ u ∈ inForestFringeT G T B, inForestValidState G 𝒟 T u (o u).1) →
          ∀ b₀ : Bool,
            let q₀ := inForestGlueSub G 𝒟 T u₀ {u₀} s o
            inForestValidState G 𝒟 T u₀ q₀ ∧
            (∀ u ∈ inForestFringeT G T B', inForestValidState G 𝒟 T u (Function.update o u₀ (q₀, b₀) u).1) ∧
            inForestGlueSub G 𝒟 T v B' s (Function.update o u₀ (q₀, b₀)) = inForestGlueSub G 𝒟 T v B s o := by
        intro hAllB b₀ q₀
        let σ₀ : {u : V // u ∈ T} → Bool := fun w =>
          if w.1 ∈ ({u₀} : Finset V) then s
          else if h : ∃ u ∈ inForestFringeT G T {u₀}, w.1 ∈ inForestSubT G T u then
            let u := Classical.choose h
            if hv : inForestValidState G 𝒟 T u (o u).1 then Classical.choose hv w else false
          else false
        have hσ₀_supp : ∀ w : {u : V // u ∈ T}, w.1 ∉ inForestSubT G T u₀ → σ₀ w = false := by
          intro w hwNot
          have hu₀In : u₀ ∈ inForestSubT G T u₀ := G.mem_ancIn_iff.mpr
            ⟨u₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u₀, hu₀T⟩, hu₀T, Relation.ReflTransGen.refl⟩
          have hne : w.1 ≠ u₀ := fun h => hwNot (by rw [h]; exact hu₀In)
          have hno : ¬ ∃ u ∈ inForestFringeT G T {u₀}, w.1 ∈ inForestSubT G T u := by
            rintro ⟨u, huFr, hwU⟩
            have hsub := (inForest_fringe_disj hF (v := u₀) (B := {u₀})
              ⟨Finset.mem_singleton_self u₀, fun z hz => by simp at hz⟩
              (Finset.singleton_subset_iff.mpr hu₀T)).2.2.1 u huFr
            exact hwNot (hsub hwU)
          simp [σ₀, hne, hno]
        have hq₀_valid : inForestValidState G 𝒟 T u₀ q₀ := ⟨σ₀, hσ₀_supp, rfl⟩
        have hAllB' : ∀ u ∈ inForestFringeT G T B',
            inForestValidState G 𝒟 T u (Function.update o u₀ (q₀, b₀) u).1 := by
          intro u hu
          by_cases huu : u = u₀
          · subst huu; rw [Function.update_self]; exact hq₀_valid
          · rw [Function.update_of_ne huu]
            exact hAllB u (by rw [hFrEq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huu, hu⟩))
        refine ⟨hq₀_valid, hAllB', ?_⟩
        let repB' (u : V) : {z : V // z ∈ T} → Bool :=
          if hu : u = u₀ then σ₀
          else if h : inForestValidState G 𝒟 T u (o u).1 then Classical.choose h else fun _ => false
        have hRepB' : ∀ u ∈ inForestFringeT G T B',
            (∀ w, w.1 ∉ inForestSubT G T u → repB' u w = false) ∧
            (Function.update o u₀ (q₀, b₀) u).1 = inForestClassOf G 𝒟 T u (repB' u) := by
          intro u hu
          by_cases huu : u = u₀
          · subst huu
            rw [Function.update_self]; dsimp only [repB']; rw [dite_eq_left rfl]
            exact ⟨hσ₀_supp, rfl⟩
          · have hvU : inForestValidState G 𝒟 T u (o u).1 :=
              hAllB u (by rw [hFrEq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huu, hu⟩))
            rw [Function.update_of_ne huu]; dsimp only [repB']; rw [dite_eq_right huu, dite_eq_left hvU]
            exact Classical.choose_spec hvU
        rw [inForest_glueSub_spec hF hB'_root hB'_sub s (Function.update o u₀ (q₀, b₀)) hAllB' repB' hRepB']
        dsimp only [inForestGlueSub]
        apply congrArg (inForestClassOf G 𝒟 T v); funext w
        rcases inForest_fringe_disj hF hB'_root hB'_sub with ⟨_, hDisjFF', _, _⟩
        rcases inForest_fringe_disj hF (v := u₀) (B := {u₀})
          ⟨Finset.mem_singleton_self u₀, fun z hz => by simp at hz⟩
          (Finset.singleton_subset_iff.mpr hu₀T) with ⟨_, _, hSubU, _⟩
        by_cases hwB' : w.1 ∈ B'
        · have hwB : w.1 ∈ B := (Finset.mem_erase.mp hwB').2
          rw [ite_eq_left hwB', ite_eq_left hwB]
        · by_cases hwu₀ : w.1 = u₀
          · have hwB : w.1 ∈ B := hwu₀ ▸ hu₀B
            have hwSubU : w.1 ∈ inForestSubT G T u₀ := by
              rw [hwu₀]
              exact G.mem_ancIn_iff.mpr
                ⟨u₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u₀, hu₀T⟩, hu₀T, Relation.ReflTransGen.refl⟩
            have hex : ∃ u ∈ inForestFringeT G T B', w.1 ∈ inForestSubT G T u := ⟨u₀, hu₀FrB', hwSubU⟩
            have hch : Classical.choose hex = u₀ := by
              by_contra hne
              have hsp := Classical.choose_spec hex
              exact Finset.disjoint_left.mp (hDisjFF' _ hsp.1 u₀ hu₀FrB' hne) hsp.2 hwSubU
            rw [ite_eq_right hwB', ite_eq_left hwB, dite_eq_left hex, hch]
            dsimp only [repB']; rw [dite_eq_left rfl]
            dsimp only [σ₀]; rw [ite_eq_left (Finset.mem_singleton.mpr hwu₀)]
          · have hwNotB : w.1 ∉ B := fun h => hwB' (Finset.mem_erase.mpr ⟨hwu₀, h⟩)
            rw [ite_eq_right hwB', ite_eq_right hwNotB]
            by_cases hwSubU : w.1 ∈ inForestSubT G T u₀
            · have hexB' : ∃ u ∈ inForestFringeT G T B', w.1 ∈ inForestSubT G T u := ⟨u₀, hu₀FrB', hwSubU⟩
              have hchB' : Classical.choose hexB' = u₀ := by
                by_contra hne
                have hsp := Classical.choose_spec hexB'
                exact Finset.disjoint_left.mp (hDisjFF' _ hsp.1 u₀ hu₀FrB' hne) hsp.2 hwSubU
              have h4U := (inForest_fringe_disj hF (v := u₀) (B := {u₀})
                ⟨Finset.mem_singleton_self u₀, fun z hz => by simp at hz⟩
                (Finset.singleton_subset_iff.mpr hu₀T)).2.2.2 w.1 hwSubU
              have hexU : ∃ u ∈ inForestFringeT G T {u₀}, w.1 ∈ inForestSubT G T u :=
                h4U.resolve_left (by simp [hwu₀])
              have hchU_mem : Classical.choose hexU ∈ inForestFringeT G T B := by
                rw [hFrEq]
                exact Finset.mem_union_right _ (inForest_fringeT_singleton u₀ ▸ (Classical.choose_spec hexU).1)
              have hexB : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u :=
                ⟨Classical.choose hexU, hchU_mem, (Classical.choose_spec hexU).2⟩
              have hchB : Classical.choose hexB = Classical.choose hexU := by
                by_contra hne
                have hsp := Classical.choose_spec hexB
                exact Finset.disjoint_left.mp ((inForest_fringe_disj hF hB hBT).2.1 _ hsp.1 _ hchU_mem hne)
                  hsp.2 (Classical.choose_spec hexU).2
              rw [dite_eq_left hexB', hchB']
              dsimp only [repB']; rw [dite_eq_left rfl]
              dsimp only [σ₀]
              have hwNotSing : w.1 ∉ ({u₀} : Finset V) := by rwa [Finset.mem_singleton]
              rw [ite_eq_right hwNotSing, dite_eq_left hexU, dite_eq_left hexB]
              exact inForest_choose_valid_u_congr hchB.symm
            · by_cases hexB' : ∃ u ∈ inForestFringeT G T B', w.1 ∈ inForestSubT G T u
              · have hch_ne : Classical.choose hexB' ≠ u₀ := fun h => hwSubU (h ▸ (Classical.choose_spec hexB').2)
                have hch_memB : Classical.choose hexB' ∈ inForestFringeT G T B := by
                  rw [hFrEq]
                  exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hch_ne, (Classical.choose_spec hexB').1⟩)
                have hexB : ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u :=
                  ⟨Classical.choose hexB', hch_memB, (Classical.choose_spec hexB').2⟩
                have hchB : Classical.choose hexB = Classical.choose hexB' := by
                  by_contra hne
                  have hsp := Classical.choose_spec hexB
                  exact Finset.disjoint_left.mp ((inForest_fringe_disj hF hB hBT).2.1 _ hsp.1 _ hch_memB hne)
                    hsp.2 (Classical.choose_spec hexB').2
                rw [dite_eq_left hexB', dite_eq_left hexB]
                dsimp only [repB']; rw [dite_eq_right hch_ne]
                have hApp : (if h : inForestValidState G 𝒟 T (Classical.choose hexB') (o (Classical.choose hexB')).1
                      then Classical.choose h else fun _ => false) w =
                    (if h : inForestValidState G 𝒟 T (Classical.choose hexB') (o (Classical.choose hexB')).1
                      then Classical.choose h w else false) := by split_ifs <;> rfl
                rw [hApp]
                exact inForest_choose_valid_u_congr hchB.symm
              · have hnoB : ¬ ∃ u ∈ inForestFringeT G T B, w.1 ∈ inForestSubT G T u := by
                  rintro ⟨u, huB, hwU⟩
                  rw [hFrEq, Finset.mem_union] at huB
                  rcases huB with hu1 | hu2
                  · exact hexB' ⟨u, (Finset.mem_erase.mp hu1).2, hwU⟩
                  · exact hwSubU (hSubU u (inForest_fringeT_singleton u₀ ▸ hu2) hwU)
                rw [dite_eq_right hexB', dite_eq_right hnoB]
      let base : ℝ := (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))
      let cU : ℝ := (1 : ℝ) / (4 * (Fintype.card (InForestQDom T) : ℝ))
      let cB' : ℝ := (1 : ℝ) / (2 * (2 * (Fintype.card (InForestQDom T) : ℝ)) ^ B'.card)
      let K_U : ℝ := cU * (∏ e ∈ inForestExtPa G T u₀, wchi (o e).2) * (∏ u ∈ inForestPaT G T u₀, wchi (o u).2)
      let K_B' : ℝ := cB' * wchi (o v).2 * (∏ e ∈ inForestExtSub G T B', wchi (o e).2) *
          (∏ u ∈ (inForestFringeT G T B').erase u₀, wchi (o u).2)
      have hTermEq : ∀ (q₀ : InForestQDom T) (b₀ : Bool),
          (inForestModel G 𝒟 T x₀ s).pV u₀ (Function.update o u₀ (q₀, b₀)) (fun u => u.elim) *
            (base + cB' * wchi (Function.update o u₀ (q₀, b₀) v).2 *
              (∏ e ∈ inForestExtSub G T B', wchi (Function.update o u₀ (q₀, b₀) e).2) *
              (∏ u ∈ inForestFringeT G T B', wchi (Function.update o u₀ (q₀, b₀) u).2) *
              inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ (q₀, b₀))) =
          (base + K_U * inForestIndSub G 𝒟 T x₀ s u₀ {u₀} (Function.update o u₀ (q₀, false)) * wchi b₀) *
            (base + K_B' * inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ (q₀, false)) * wchi b₀) := by
        intro q₀ b₀
        have h1 : (inForestModel G 𝒟 T x₀ s).pV u₀ (Function.update o u₀ (q₀, b₀)) (fun u => u.elim) =
            base + K_U * inForestIndSub G 𝒟 T x₀ s u₀ {u₀} (Function.update o u₀ (q₀, false)) * wchi b₀ := by
          dsimp only [inForestModel, inForestPV, base, K_U, cU]
          rw [ite_eq_left hu₀T, Function.update_self]
          have heEq : (∏ e ∈ inForestExtPa G T u₀, wchi (Function.update o u₀ (q₀, b₀) e).2) =
              ∏ e ∈ inForestExtPa G T u₀, wchi (o e).2 := Finset.prod_congr rfl (fun e he => by
            have hne : e ≠ u₀ := fun h => hv_not_pa u₀ (h ▸ (Finset.mem_filter.mp he).1)
            rw [Function.update_of_ne hne])
          have huEq : (∏ u ∈ inForestPaT G T u₀, wchi (Function.update o u₀ (q₀, b₀) u).2) =
              ∏ u ∈ inForestPaT G T u₀, wchi (o u).2 := Finset.prod_congr rfl (fun u hu => by
            have hne : u ≠ u₀ := fun h => hv_not_pa u₀ (h ▸ (Finset.mem_filter.mp hu).1)
            rw [Function.update_of_ne hne])
          have hiEq : inForestIndSub G 𝒟 T x₀ s u₀ {u₀} (Function.update o u₀ (q₀, b₀)) =
              inForestIndSub G 𝒟 T x₀ s u₀ {u₀} (Function.update o u₀ (q₀, false)) :=
            inForest_indSub_congr (by rw [Function.update_self, Function.update_self]) (fun u hu => by
              have hne : u ≠ u₀ := fun h => hv_not_pa u₀ (h ▸ (Finset.mem_filter.mp hu).1)
              rw [Function.update_of_ne hne, Function.update_of_ne hne])
          rw [heEq, huEq, hiEq]; ring
        have h2 : cB' * wchi (Function.update o u₀ (q₀, b₀) v).2 *
              (∏ e ∈ inForestExtSub G T B', wchi (Function.update o u₀ (q₀, b₀) e).2) *
              (∏ u ∈ inForestFringeT G T B', wchi (Function.update o u₀ (q₀, b₀) u).2) *
              inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ (q₀, b₀)) =
            K_B' * inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ (q₀, false)) * wchi b₀ := by
          rw [Function.update_of_ne hu₀ne.symm]
          have heEq : (∏ e ∈ inForestExtSub G T B', wchi (Function.update o u₀ (q₀, b₀) e).2) =
              ∏ e ∈ inForestExtSub G T B', wchi (o e).2 := Finset.prod_congr rfl (fun e he => by
            have hne : e ≠ u₀ := fun h => (Finset.mem_filter.mp he).2 (h ▸ hu₀T)
            rw [Function.update_of_ne hne])
          have hfrSplit : (∏ u ∈ inForestFringeT G T B', wchi (Function.update o u₀ (q₀, b₀) u).2) =
              wchi b₀ * ∏ u ∈ (inForestFringeT G T B').erase u₀, wchi (o u).2 := by
            conv_lhs => rw [← Finset.insert_erase hu₀FrB', Finset.prod_insert (Finset.notMem_erase u₀ _),
              Function.update_self]
            congr 1; apply Finset.prod_congr rfl; intro u hu
            rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
          have hFst : ∀ u : V, (Function.update o u₀ (q₀, b₀) u).1 = (Function.update o u₀ (q₀, false) u).1 := by
            intro u; by_cases hu : u = u₀
            · subst hu; simp
            · rw [Function.update_of_ne hu, Function.update_of_ne hu]
          have hiB' : inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ (q₀, b₀)) =
              inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ (q₀, false)) :=
            inForest_indSub_congr (hFst v) (fun u _ => hFst u)
          rw [heEq, hfrSplit, hiB']; dsimp only [K_B']; ring
        rw [h1, h2]
      change ∑ x₀' : InForestQDom T × Bool,
          (inForestModel G 𝒟 T x₀ s).pV u₀ (Function.update o u₀ x₀') (fun u => u.elim) *
            (base + cB' * wchi (Function.update o u₀ x₀' v).2 *
              (∏ e ∈ inForestExtSub G T B', wchi (Function.update o u₀ x₀' e).2) *
              (∏ u ∈ inForestFringeT G T B', wchi (Function.update o u₀ x₀' u).2) *
              inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ x₀')) = _
      rw [Fintype.sum_prod_type]
      simp_rw [hTermEq]
      have hSumBool : ∀ a1 b1 a2 b2 : ℝ,
          (∑ b₀ : Bool, (a1 + b1 * wchi b₀) * (a2 + b2 * wchi b₀)) = 2 * a1 * a2 + 2 * b1 * b2 := by
        intro a1 b1 a2 b2
        rw [Fintype.sum_bool, show wchi false = 1 from rfl, show wchi true = -1 from rfl]; ring
      simp_rw [hSumBool, Finset.sum_add_distrib]
      have hBaseSum : (∑ _q₀ : InForestQDom T, 2 * base * base) = base := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [base]; field_simp [hQcard_ne]
      rw [hBaseSum]
      congr 1
      have hCoeff : 2 * K_U * K_B' =
          ((1 : ℝ) / (2 * (2 * (Fintype.card (InForestQDom T) : ℝ)) ^ B.card)) *
            wchi (o v).2 * (∏ e ∈ inForestExtSub G T B, wchi (o e).2) *
            (∏ u ∈ inForestFringeT G T B, wchi (o u).2) := by
        dsimp only [K_U, K_B', cU, cB']
        rw [hExtEq, Finset.prod_union hExtDisj, hFrEq, Finset.prod_union hFrDisj]
        have hBcard : B.card = B'.card + 1 := (Finset.card_erase_add_one hu₀B).symm
        rw [hBcard, pow_succ]
        field_simp [hQcard_ne]; ring
      have hSigFactor : (∑ q₀ : InForestQDom T,
            2 * (K_U * inForestIndSub G 𝒟 T x₀ s u₀ {u₀} (Function.update o u₀ (q₀, false))) *
              (K_B' * inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ (q₀, false)))) =
          (2 * K_U * K_B') * ∑ q₀ : InForestQDom T,
            inForestIndSub G 𝒟 T x₀ s u₀ {u₀} (Function.update o u₀ (q₀, false)) *
              inForestIndSub G 𝒟 T x₀ s v B' (Function.update o u₀ (q₀, false)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q₀ _; ring
      rw [hSigFactor, hCoeff]
      congr 1
      have hIndU_eq : ∀ q₀ : InForestQDom T,
          inForestIndSub G 𝒟 T x₀ s u₀ {u₀} (Function.update o u₀ (q₀, false)) =
            if ∀ w ∈ inForestPaT G T u₀, inForestValidState G 𝒟 T w (o w).1 then
              if q₀ = inForestGlueSub G 𝒟 T u₀ {u₀} s o then 1 else 0
            else 0 := by
        intro q₀
        have hFrO : ∀ w ∈ inForestFringeT G T {u₀}, (Function.update o u₀ (q₀, false) w).1 = (o w).1 :=
          fun w hw => by
            have hne : w ≠ u₀ := fun h => hv_not_pa u₀ (h ▸ (Finset.mem_filter.mp hw).1)
            rw [Function.update_of_ne hne]
        have hGlueO : inForestGlueSub G 𝒟 T u₀ {u₀} s (Function.update o u₀ (q₀, false)) =
            inForestGlueSub G 𝒟 T u₀ {u₀} s o := inForest_glueSub_congr hFrO
        dsimp only [inForestIndSub]
        rw [inForest_fringeT_singleton u₀]
        have hPaO : ∀ w ∈ inForestPaT G T u₀, (Function.update o u₀ (q₀, false) w).1 = (o w).1 :=
          fun w hw => by
            have hne : w ≠ u₀ := fun h => hv_not_pa u₀ (h ▸ (Finset.mem_filter.mp hw).1)
            rw [Function.update_of_ne hne]
        have hIff : (∀ w ∈ inForestPaT G T u₀, inForestValidState G 𝒟 T w (Function.update o u₀ (q₀, false) w).1) ↔
            (∀ w ∈ inForestPaT G T u₀, inForestValidState G 𝒟 T w (o w).1) :=
          forall₂_congr (fun w hw => by rw [hPaO w hw])
        by_cases hV : ∀ w ∈ inForestPaT G T u₀, inForestValidState G 𝒟 T w (o w).1
        · rw [ite_eq_left (hIff.mpr hV), ite_eq_left hV, ite_eq_right hu₀_not_x₀,
              Function.update_self, hGlueO]
        · rw [ite_eq_right (fun h => hV (hIff.mp h)), ite_eq_right hV]
      simp_rw [hIndU_eq]
      by_cases hAllB : ∀ u ∈ inForestFringeT G T B, inForestValidState G 𝒟 T u (o u).1
      · have hPaU : ∀ w ∈ inForestPaT G T u₀, inForestValidState G 𝒟 T w (o w).1 := fun w hw =>
          hAllB w (by rw [hFrEq]; exact Finset.mem_union_right _ hw)
        simp_rw [ite_eq_left hPaU]
        rw [Finset.sum_eq_single (inForestGlueSub G 𝒟 T u₀ {u₀} s o)]
        · simp only [↓reduceIte, one_mul]
          rcases hGlueStep hAllB false with ⟨_, hAllB', hGlueEq⟩
          dsimp only [inForestIndSub]
          rw [ite_eq_left hAllB', ite_eq_left hAllB]
          by_cases hvx : v = x₀
          · rw [ite_eq_left hvx, ite_eq_left hvx, ← hvx, hGlueEq]
          · rw [ite_eq_right hvx, ite_eq_right hvx, hGlueEq, Function.update_of_ne hu₀ne.symm]
        · intro q₀ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · dsimp only [inForestIndSub]; rw [ite_eq_right hAllB]
        apply Finset.sum_eq_zero; intro q₀ _
        by_cases hPaU : ∀ w ∈ inForestPaT G T u₀, inForestValidState G 𝒟 T w (o w).1
        · rw [ite_eq_left hPaU]
          by_cases hq : q₀ = inForestGlueSub G 𝒟 T u₀ {u₀} s o
          · rw [ite_eq_left hq, one_mul]
            have hNotAllB' : ¬ ∀ u ∈ inForestFringeT G T B',
                inForestValidState G 𝒟 T u (Function.update o u₀ (q₀, false) u).1 := by
              intro hAllB'; apply hAllB; intro u hu
              rw [hFrEq, Finset.mem_union] at hu
              rcases hu with hu1 | hu2
              · have h := hAllB' u (Finset.mem_erase.mp hu1).2
                rwa [Function.update_of_ne (Finset.mem_erase.mp hu1).1] at h
              · exact hPaU u hu2
            rw [ite_eq_right hNotAllB']
          · rw [ite_eq_right hq, zero_mul]
        · rw [ite_eq_right hPaU, zero_mul]

/-- **Necessity on General Directed In-Forests (`inForest_not_PGIdentifiable_of_rejects`):**
If `¬ InForestAccepts G 𝒟 X_T Y_T` on a directed in-forest `G`, then on the finite product domain
`InForestQDom T × Bool` (where `InForestQDom T := Finset ({u : V // u ∈ T} → Bool)` tracks the
quotient-term `FlipStep`-equivalence classes on subtrees of the rejecting target block
`T = targetBlock G X_T Y_T x₀`), an explicit strictly positive rational Markovian SEM twin
`(M₀, M₁)` agrees identically on EVERY premise `p ∈ 𝒟` while strictly separating `(X_T, Y_T)`! -/
theorem inForest_not_PGIdentifiable_of_rejects {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hRej : ¬ InForestAccepts G 𝒟 X_T Y_T) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  classical
  have hx₀_ex : ∃ x₀ ∈ X_T, ¬ TreeFlipAccepts G 𝒟 (targetBlock G X_T Y_T x₀) := by
    by_contra h; apply hRej; intro x hx; by_contra hno; exact h ⟨x, hx, hno⟩
  rcases hx₀_ex with ⟨x₀, hx₀T, hx₀Rej⟩
  set T : Finset V := targetBlock G X_T Y_T x₀
  have hT_root : IsRootedSubtree G x₀ T := targetBlock_isRootedSubtree X_T Y_T hx₀T
  let D : ObsDomain V := uniformProdDom V (InForestQDom T)
  let M (s : Bool) : CausalModel G D := inForestModel G 𝒟 T x₀ s
  have hQcard_ne : (Fintype.card (InForestQDom T) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hPos : ∀ s : Bool, (M s).IsPositive := fun s =>
    isPositive_of_pos (fun u => u.elim) (inForest_pv_pos 𝒟 T x₀ s)
  have hQ_sdiff_all_one : ∀ (s : Bool) (S : Finset V) (o : ObsAssign D),
      sumOverSet S ((M s).Q S) o = 1 := by
    intro s S o
    have hIsAnc : G.IsAncestralIn ∅ S := ⟨Finset.empty_subset S, fun _ _ _ h _ => absurd h (Finset.notMem_empty _)⟩
    rw [sumOverSet_eq_sumOver]
    have hm := (M s).Q_marginal_ancestral hIsAnc o
    rw [Finset.sdiff_empty, (M s).Q_empty] at hm
    exact hm
  have hBlockOutsideT : ∀ (s : Bool) {v : V} {B : Finset V},
      v ∈ B → v ∉ T → ∀ (o : ObsAssign D),
      sumOverSet (B \ {v}) ((M s).Q B) o = (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ)) := by
    intro s v B hvB hvNotT o
    have hSplitQ : ∀ o' : ObsAssign D,
        (M s).Q B o' = ((1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))) * (M s).Q (B.erase v) o' := fun o' => by
      rw [CausalModel.Q_markovian (M s) B, CausalModel.Q_markovian (M s) (B.erase v)]
      conv_lhs => rw [← Finset.insert_erase hvB, Finset.prod_insert (Finset.notMem_erase v B)]
      dsimp only [M, inForestModel, inForestPV]; rw [ite_eq_right hvNotT]
    have hErEq : B \ {v} = B.erase v := by ext w; simp [Finset.mem_erase, and_comm]
    rw [sumOverSet_congr (fun o' _ => hSplitQ o'), sumOverSet_mul_const_left (fun _ _ => rfl),
        hErEq, hQ_sdiff_all_one s (B.erase v) o, mul_one]
  -- Check agreement on EVERY premise `p ∈ 𝒟`!
  have hPremAgree : ∀ p ∈ 𝒟, ∀ o : ObsAssign D, (M false).QXY p.1 p.2 o = (M true).QXY p.1 p.2 o := by
    intro p hp o
    have hXY : Disjoint p.1 p.2 := hDisjD p hp
    rw [← csQuery_causalModelToCrossScope (M false) (hPos false),
        ← csQuery_causalModelToCrossScope (M true) (hPos true),
        inForest_cs_factorize hF (causalModelToCrossScope (M false) (hPos false))
          (causalModelToCrossScope_isParentLocal (M false) (hPos false)) hXY o,
        inForest_cs_factorize hF (causalModelToCrossScope (M true) (hPos true))
          (causalModelToCrossScope_isParentLocal (M true) (hPos true)) hXY o]
    apply Finset.prod_congr rfl; intro v hv
    change sumOverSet (premBlock G p v \ {v}) ((M false).Q (premBlock G p v)) o =
           sumOverSet (premBlock G p v \ {v}) ((M true).Q (premBlock G p v)) o
    set B := premBlock G p v
    have hB_root : IsRootedSubtree G v B := premBlock_isRootedSubtree p hv
    by_cases hvT : v ∈ T
    · by_cases hBT : B ⊆ T
      · -- Case 3: `v ∈ T` and `B ⊆ T`, so `B` is a RETAINED MOVE in `inForestMovesIn G 𝒟 T v`!
        rw [inForest_subtree_eval hF hT_root B.card v B le_rfl hB_root hBT false o,
            inForest_subtree_eval hF hT_root B.card v B le_rfl hB_root hBT true o]
        suffices hInd : inForestIndSub G 𝒟 T x₀ false v B o = inForestIndSub G 𝒟 T x₀ true v B o by
          rw [hInd]
        dsimp only [inForestIndSub]
        by_cases hAllV : ∀ u ∈ inForestFringeT G T B, inForestValidState G 𝒟 T u (o u).1
        · rw [ite_eq_left hAllV, ite_eq_left hAllV]
          have hGlueFlip : inForestGlueSub G 𝒟 T v B false o = inForestGlueSub G 𝒟 T v B true o := by
            dsimp only [inForestGlueSub]
            rw [inForest_classOf_eq_iff]
            let J : Finset {u : V // u ∈ T} := Finset.univ.filter (fun u => u.1 ∈ B)
            have hJimg : J.image Subtype.val = B := by
              ext w; simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
              exact ⟨fun ⟨u, _, huB, h⟩ => h ▸ huB, fun hw => ⟨w, hBT hw, hw, rfl⟩⟩
            have hJmem : J ∈ retainedMoves G 𝒟 T := mem_retainedMoves_iff.mpr ⟨p, hp, v, hv, hvT, hJimg⟩
            have hBsubV : B ⊆ inForestSubT G T v := fun w hw => by
              have h := isRootedSubtree_mem_ancIn hB_root hw
              rcases G.mem_ancIn_iff.mp h with ⟨v', hv', _, hwv⟩
              rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hv').1] at hwv
              exact G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvT⟩,
                hBT hw, Relation.ReflTransGen.mono (fun _ _ e => ⟨hBT e.1, hBT e.2.1, e.2.2⟩) _ _ hwv⟩
            have hJmv : J ∈ inForestMovesIn G 𝒟 T v := Finset.mem_filter.mpr ⟨hJmem, hJimg.symm ▸ hBsubV⟩
            apply Relation.ReflTransGen.single
            refine ⟨J, false, hJmv, ?_, ?_⟩
            · intro w hw; have hwB : w.1 ∈ B := (Finset.mem_filter.mp hw).2; simp [hwB]
            · funext w; by_cases hwB : w.1 ∈ B
              · have hwJ : w ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwB⟩
                simp [flipOn, hwJ, hwB]
              · have hwJ : w ∉ J := fun h => hwB (Finset.mem_filter.mp h).2
                simp [flipOn, hwJ, hwB]
          by_cases hvx : v = x₀
          · rw [ite_eq_left hvx, ite_eq_left hvx, ← hvx, hGlueFlip]
          · rw [ite_eq_right hvx, ite_eq_right hvx, hGlueFlip]
        · rw [ite_eq_right hAllV, ite_eq_right hAllV]
      · -- Case 2: `v ∈ T` and `B ⊈ T`! Split `B = B_in ∪ B_out`; `B_out` kills the signal term!
        set Bin : Finset V := B ∩ T
        set Bout : Finset V := B \ T
        have hBin_sub : Bin ⊆ T := Finset.inter_subset_right
        have hBin_root : IsRootedSubtree G v Bin := by
          refine ⟨Finset.mem_inter.mpr ⟨hB_root.1, hvT⟩, ?_⟩
          intro u hu
          have hune : u ≠ v := (Finset.mem_erase.mp hu).1
          have huB : u ∈ B := (Finset.mem_inter.mp (Finset.mem_erase.mp hu).2).1
          have huT : u ∈ T := (Finset.mem_inter.mp (Finset.mem_erase.mp hu).2).2
          have hreach := hB_root.2 u (Finset.mem_erase.mpr ⟨hune, huB⟩)
          have hstay : ∀ a, reachVia G (B.erase v) a v → a ∈ T → reachVia G (Bin.erase v) a v := by
            intro a hp
            refine Relation.ReflTransGen.head_induction_on hp (fun _ => Relation.ReflTransGen.refl) ?_
            intro p q hpq hqv ih hpT
            have hpne : p ≠ v := (Finset.mem_erase.mp hpq.1).1
            have hpNotX0 : p ≠ x₀ := by
              intro hpx
              have h1 : Relation.TransGen G.dir x₀ v :=
                hpx ▸ reachVia_imp_transGen hpne (Relation.ReflTransGen.head hpq hqv)
              have h2 : Relation.ReflTransGen G.dir v x₀ := by
                by_cases hvx : v = x₀
                · rw [hvx]
                · exact (reachVia_imp_transGen hvx (hT_root.2 v (Finset.mem_erase.mpr ⟨hvx, hvT⟩))).to_reflTransGen
              exact G.acyclic x₀ (transGen_trans_reflTransGen h1 h2)
            have hqT : q ∈ T := isRootedSubtree_child_mem hF hT_root (Finset.mem_erase.mpr ⟨hpNotX0, hpT⟩) hpq.2
            exact Relation.ReflTransGen.head
              ⟨Finset.mem_erase.mpr ⟨hpne, Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hpq.1).2, hpT⟩⟩, hpq.2⟩
              (ih hqT)
          exact hstay u hreach huT
        have he₀_ex : ∃ e₀ ∈ Bout, e₀ ∈ inForestExtSub G T Bin := by
          rcases Finset.not_subset.mp hBT with ⟨w₀, hw₀B, hw₀NotT⟩
          have hw₀ne : w₀ ≠ v := fun h => hw₀NotT (h ▸ hvT)
          have hreach := hB_root.2 w₀ (Finset.mem_erase.mpr ⟨hw₀ne, hw₀B⟩)
          have hex : ∀ a, reachVia G (B.erase v) a v → a ∉ T → ∃ e₀ ∈ Bout, e₀ ∈ inForestExtSub G T Bin := by
            intro a hp
            refine Relation.ReflTransGen.head_induction_on hp (fun h => absurd hvT h) ?_
            intro p q hpq hqv ih hpNotT
            have hqB : q ∈ B := by
              rcases Relation.ReflTransGen.cases_head hqv with rfl | ⟨_, hm, _⟩
              · exact hB_root.1
              · exact (Finset.mem_erase.mp hm.1).2
            by_cases hqT : q ∈ T
            · exact ⟨p, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hpq.1).2, hpNotT⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, q,
                  Finset.mem_inter.mpr ⟨hqB, hqT⟩, hpq.2⟩, hpNotT⟩⟩
            · exact ih hqT
          exact hex w₀ hreach hw₀NotT
        rcases he₀_ex with ⟨e₀, he₀Bout, he₀Ext⟩
        have hKill : ∀ s : Bool,
            sumOverSet (B \ {v}) ((M s).Q B) o = (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ)) := by
          intro s
          have hZeq : B \ {v} = Bout ∪ (Bin \ {v}) := by
            ext w; simp only [Bout, Bin, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
            constructor
            · rintro ⟨hwB, hwv⟩
              by_cases hwT : w ∈ T
              · exact Or.inr ⟨⟨hwB, hwT⟩, hwv⟩
              · exact Or.inl ⟨hwB, hwT⟩
            · rintro (⟨hwB, hwNotT⟩ | ⟨⟨hwB, _⟩, hwv⟩)
              · exact ⟨hwB, fun h => hwNotT (h ▸ hvT)⟩
              · exact ⟨hwB, hwv⟩
          have hZdisj : Disjoint Bout (Bin \ {v}) := Finset.disjoint_left.mpr fun w hw1 hw2 =>
            (Finset.mem_sdiff.mp hw1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw2).1).2
          have hBQ : ∀ o' : ObsAssign D,
              (M s).Q B o' = ((1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))) ^ Bout.card * (M s).Q Bin o' :=
            fun o' => by
              have hBU : B = Bout ∪ Bin := by
                ext w; simp only [Bout, Bin, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
                by_cases hwT : w ∈ T <;> simp [hwT]
              have hBdisj : Disjoint Bout Bin := Finset.disjoint_left.mpr fun w hw1 hw2 =>
                (Finset.mem_sdiff.mp hw1).2 (Finset.mem_inter.mp hw2).2
              rw [CausalModel.Q_markovian (M s) B, CausalModel.Q_markovian (M s) Bin,
                  hBU, Finset.prod_union hBdisj]
              congr 1
              have hOut : ∀ w ∈ Bout, (M s).pV w o' (fun u => u.elim) =
                  (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ)) :=
                fun w hw => by dsimp only [M, inForestModel, inForestPV]; rw [ite_eq_right (Finset.mem_sdiff.mp hw).2]
              rw [Finset.prod_congr rfl hOut, Finset.prod_const]
          rw [hZeq, sumOverSet_union_disjoint hZdisj]
          have hIn : ∀ o' : ObsAssign D,
              sumOverSet (Bin \ {v}) ((M s).Q B) o' =
                ((1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))) ^ Bout.card *
                sumOverSet (Bin \ {v}) ((M s).Q Bin) o' := by
            intro o'
            rw [sumOverSet_congr (fun o'' _ => hBQ o''), sumOverSet_mul_const_left (fun _ _ => rfl)]
          rw [sumOverSet_congr (fun o' _ => hIn o'), sumOverSet_mul_const_left (fun _ _ => rfl),
              sumOverSet_congr (fun o' _ => inForest_subtree_eval hF hT_root Bin.card v Bin le_rfl hBin_root hBin_sub s o')]
          have hSumAdd : ∀ f g : ObsAssign D → ℝ,
              sumOverSet Bout (fun o' => f o' + g o') o = sumOverSet Bout f o + sumOverSet Bout g o := by
            intro f g; unfold sumOverSet; exact Finset.sum_add_distrib
          rw [hSumAdd]
          have hBase : sumOverSet Bout (fun _ => (1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))) o =
              ((2 * (Fintype.card (InForestQDom T) : ℝ)) ^ Bout.card) *
              ((1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))) := by
            rw [sumOverSet_const]
            congr 1
            have hC : ∀ w ∈ Bout, Fintype.card (D.Dom w) = Fintype.card (InForestQDom T) * 2 := fun _ _ => by
              simp [D, uniformProdDom]
            rw [Finset.prod_congr rfl hC, Finset.prod_const, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
            ring
          have hSigZero : sumOverSet Bout (fun o' : ObsAssign (uniformProdDom V (InForestQDom T)) =>
              ((1 : ℝ) / (2 * (2 * (Fintype.card (InForestQDom T) : ℝ)) ^ Bin.card)) *
                wchi (o' v).2 * (∏ e ∈ inForestExtSub G T Bin, wchi (o' e).2) *
                (∏ u ∈ inForestFringeT G T Bin, wchi (o' u).2) * inForestIndSub G 𝒟 T x₀ s v Bin o') o = 0 := by
            have hSplitE : Bout = Bout.erase e₀ ∪ {e₀} := by
              ext w; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
              by_cases h : w = e₀
              · subst h; simp [he₀Bout]
              · simp [h]
            rw [hSplitE, sumOverSet_union_disjoint (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase e₀ Bout))]
            have hZeroInner : ∀ o' : ObsAssign (uniformProdDom V (InForestQDom T)),
                sumOverSet {e₀} (fun o'' : ObsAssign (uniformProdDom V (InForestQDom T)) =>
                  ((1 : ℝ) / (2 * (2 * (Fintype.card (InForestQDom T) : ℝ)) ^ Bin.card)) *
                    wchi (o'' v).2 * (∏ e ∈ inForestExtSub G T Bin, wchi (o'' e).2) *
                    (∏ u ∈ inForestFringeT G T Bin, wchi (o'' u).2) * inForestIndSub G 𝒟 T x₀ s v Bin o'') o' = 0 := by
              intro o'
              rw [show ({e₀} : Finset V) = insert e₀ ∅ from rfl, sumOverSet_insert (by simp)]
              simp_rw [sumOverSet_empty]
              change ∑ x : InForestQDom T × Bool, _ = 0
              rw [Fintype.sum_prod_type]
              apply Finset.sum_eq_zero; intro q _
              have he₀NotT : e₀ ∉ T := (Finset.mem_sdiff.mp he₀Bout).2
              have he₀nev : e₀ ≠ v := fun h => he₀NotT (h ▸ hvT)
              have hrew : ∀ b : Bool,
                  ((1 : ℝ) / (2 * (2 * (Fintype.card (InForestQDom T) : ℝ)) ^ Bin.card)) *
                    wchi (Function.update o' e₀ (q, b) v).2 *
                    (∏ e ∈ inForestExtSub G T Bin, wchi (Function.update o' e₀ (q, b) e).2) *
                    (∏ u ∈ inForestFringeT G T Bin, wchi (Function.update o' e₀ (q, b) u).2) *
                    inForestIndSub G 𝒟 T x₀ s v Bin (Function.update o' e₀ (q, b)) =
                  wchi b * (((1 : ℝ) / (2 * (2 * (Fintype.card (InForestQDom T) : ℝ)) ^ Bin.card)) *
                    wchi (o' v).2 * (∏ e ∈ (inForestExtSub G T Bin).erase e₀, wchi (o' e).2) *
                    (∏ u ∈ inForestFringeT G T Bin, wchi (o' u).2) * inForestIndSub G 𝒟 T x₀ s v Bin o') := by
                intro b
                rw [Function.update_of_ne he₀nev.symm]
                have hExtSp : (∏ e ∈ inForestExtSub G T Bin, wchi (Function.update o' e₀ (q, b) e).2) =
                    wchi b * ∏ e ∈ (inForestExtSub G T Bin).erase e₀, wchi (o' e).2 := by
                  conv_lhs => rw [← Finset.insert_erase he₀Ext, Finset.prod_insert (Finset.notMem_erase e₀ _),
                    Function.update_self]
                  congr 1; apply Finset.prod_congr rfl; intro e he
                  rw [Function.update_of_ne (Finset.mem_erase.mp he).1]
                have hFrEq : (∏ u ∈ inForestFringeT G T Bin, wchi (Function.update o' e₀ (q, b) u).2) =
                    ∏ u ∈ inForestFringeT G T Bin, wchi (o' u).2 := Finset.prod_congr rfl (fun u hu => by
                  have hne : u ≠ e₀ := fun h => he₀NotT (h ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).1)
                  rw [Function.update_of_ne hne])
                have hIndEq : inForestIndSub G 𝒟 T x₀ s v Bin (Function.update o' e₀ (q, b)) =
                    inForestIndSub G 𝒟 T x₀ s v Bin o' :=
                  inForest_indSub_congr (by rw [Function.update_of_ne he₀nev.symm]) (fun u hu => by
                    have hne : u ≠ e₀ := fun h => he₀NotT (h ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).1)
                    rw [Function.update_of_ne hne])
                rw [hExtSp, hFrEq, hIndEq]; ring
              simp_rw [hrew, ← Finset.sum_mul, sum_wchi_bool, zero_mul]
            rw [sumOverSet_congr (fun o' _ => hZeroInner o')]
            unfold sumOverSet; simp
          rw [hBase, hSigZero, add_zero, ← mul_assoc, ← mul_pow]
          have hOne : ((1 : ℝ) / (2 * (Fintype.card (InForestQDom T) : ℝ))) *
              (2 * (Fintype.card (InForestQDom T) : ℝ)) = 1 := by
            field_simp [hQcard_ne]
          rw [hOne, one_pow, one_mul]
        rw [hKill false, hKill true]
    · -- Case 1: `v ∉ T`! `M s` assigns pure uniform `1 / (2 * |QDom|)` to `v` and sums out `B \ {v}` to `1`!
      rw [hBlockOutsideT false hB_root.1 hvT o, hBlockOutsideT true hB_root.1 hvT o]
  -- Evaluate target separation at `obs₀ := fun _ => (∅, false)`!
  intro hid
  let obs₀ : ObsAssign D := fun _ => (∅, false)
  have hTargEq := hid D (M false) (M true) (hPos false) (hPos true) hPremAgree obs₀
  rw [← csQuery_causalModelToCrossScope (M false) (hPos false),
      ← csQuery_causalModelToCrossScope (M true) (hPos true),
      inForest_cs_factorize hF (causalModelToCrossScope (M false) (hPos false))
        (causalModelToCrossScope_isParentLocal (M false) (hPos false)) hDisjT obs₀,
      inForest_cs_factorize hF (causalModelToCrossScope (M true) (hPos true))
        (causalModelToCrossScope_isParentLocal (M true) (hPos true)) hDisjT obs₀] at hTargEq
  change (∏ x ∈ X_T, sumOverSet (targetBlock G X_T Y_T x \ {x}) ((M false).Q (targetBlock G X_T Y_T x)) obs₀) =
         (∏ x ∈ X_T, sumOverSet (targetBlock G X_T Y_T x \ {x}) ((M true).Q (targetBlock G X_T Y_T x)) obs₀) at hTargEq
  rw [← Finset.mul_prod_erase X_T _ hx₀T, ← Finset.mul_prod_erase X_T _ hx₀T] at hTargEq
  rcases inForest_ancIn_biUnion_blocks hF hDisjT with ⟨_, hDisjX⟩
  have hRestEq : (∏ x ∈ X_T.erase x₀,
        sumOverSet (targetBlock G X_T Y_T x \ {x}) ((M false).Q (targetBlock G X_T Y_T x)) obs₀) =
      ∏ x ∈ X_T.erase x₀,
        sumOverSet (targetBlock G X_T Y_T x \ {x}) ((M true).Q (targetBlock G X_T Y_T x)) obs₀ := by
    apply Finset.prod_congr rfl; intro x hx
    have hxne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have hxT : x ∈ X_T := (Finset.mem_erase.mp hx).2
    have hxNotT : x ∉ T := Finset.disjoint_left.mp (hDisjX x hxT x₀ hx₀T hxne)
      (targetBlock_isRootedSubtree X_T Y_T hxT).1
    have hBx := targetBlock_isRootedSubtree (G := G) X_T Y_T hxT
    rw [hBlockOutsideT false hBx.1 hxNotT obs₀, hBlockOutsideT true hBx.1 hxNotT obs₀]
  have hRestPos : 0 < ∏ x ∈ X_T.erase x₀,
      sumOverSet (targetBlock G X_T Y_T x \ {x}) ((M false).Q (targetBlock G X_T Y_T x)) obs₀ :=
    Finset.prod_pos (fun x _ => sumOverSet_pos (fun o' => (M false).Q_pos_of_isPositive (hPos false) _ o') obs₀)
  rw [← hRestEq] at hTargEq
  have hX0Eq : sumOverSet (T \ {x₀}) ((M false).Q T) obs₀ = sumOverSet (T \ {x₀}) ((M true).Q T) obs₀ :=
    mul_right_cancel₀ (ne_of_gt hRestPos) hTargEq
  rw [inForest_subtree_eval hF hT_root T.card x₀ T le_rfl hT_root Finset.Subset.rfl false obs₀,
      inForest_subtree_eval hF hT_root T.card x₀ T le_rfl hT_root Finset.Subset.rfl true obs₀] at hX0Eq
  have hFrEmpty : inForestFringeT G T T = ∅ := by
    ext u; simp only [inForestFringeT, Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    rintro ⟨_, huT, huNotT⟩; exact huNotT huT
  have hMovesAll : inForestMovesIn G 𝒟 T x₀ = retainedMoves G 𝒟 T := by
    ext J; simp only [inForestMovesIn, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ w hw
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    exact isRootedSubtree_mem_ancIn hT_root u.2
  have hIndFalse : inForestIndSub G 𝒟 T x₀ false x₀ T obs₀ = 1 := by
    dsimp only [inForestIndSub]; rw [hFrEmpty]
    have hV : ∀ u ∈ (∅ : Finset V), inForestValidState G 𝒟 T u (obs₀ u).1 :=
      fun _ h => absurd h (Finset.notMem_empty _)
    rw [ite_eq_left hV, ite_eq_left rfl]
    have hEqC : inForestGlueSub G 𝒟 T x₀ T false obs₀ = inForestClassOf G 𝒟 T x₀ (fun _ => false) := by
      dsimp only [inForestGlueSub]; apply congrArg (inForestClassOf G 𝒟 T x₀); funext w; simp [w.2]
    rw [ite_eq_left hEqC]
  have hIndTrue : inForestIndSub G 𝒟 T x₀ true x₀ T obs₀ = 0 := by
    dsimp only [inForestIndSub]; rw [hFrEmpty]
    have hV : ∀ u ∈ (∅ : Finset V), inForestValidState G 𝒟 T u (obs₀ u).1 :=
      fun _ h => absurd h (Finset.notMem_empty _)
    rw [ite_eq_left hV, ite_eq_left rfl]
    have hNeC : inForestGlueSub G 𝒟 T x₀ T true obs₀ ≠ inForestClassOf G 𝒟 T x₀ (fun _ => false) := by
      intro hEq
      have hG : inForestGlueSub G 𝒟 T x₀ T true obs₀ = inForestClassOf G 𝒟 T x₀ (fun _ => true) := by
        dsimp only [inForestGlueSub]; apply congrArg (inForestClassOf G 𝒟 T x₀); funext w; simp [w.2]
      rw [hG] at hEq
      have hr : Relation.ReflTransGen (FlipStep (· ∈ inForestMovesIn G 𝒟 T x₀))
          (fun _ => false) (fun _ => true) :=
        (inForest_classOf_eq_iff x₀ (fun _ => false) (fun _ => true)).mp hEq.symm
      rw [hMovesAll] at hr
      exact hx₀Rej hr
    rw [ite_eq_right hNeC]
  have hw1 : wchi (obs₀ x₀).2 = 1 := rfl
  have he1 : (∏ e ∈ inForestExtSub G T T, wchi (obs₀ e).2) = 1 := Finset.prod_eq_one (fun _ _ => rfl)
  rw [hFrEmpty, Finset.prod_empty, hw1, he1, hIndFalse, hIndTrue] at hX0Eq
  have hGapPos : (0 : ℝ) < (1 : ℝ) / (2 * (2 * (Fintype.card (InForestQDom T) : ℝ)) ^ T.card) := by positivity
  linarith

/-- **HEADLINE THEOREM 2b.1 — Full All-Domain Multi-Input Non-Ancestral Completeness for ALL
Directed In-Forests (`inForest_multiInput_allDomain_equiv`):**
For EVERY finite Markovian DAG `G : SemiMarkovianGraph V Empty` with out-degree `≤ 1` (`IsInForest G`,
unbounded depth and unbounded in-degree, ZERO `CarrierClean`!), EVERY disjoint premise family `𝒟`,
and EVERY disjoint target `(X_T, Y_T)`:
`TCIdentifies ↔ GeneralTNGenInvIdentifies ↔ CrossScopeIdentifiable ↔ PGIdentifiable ↔ InForestAccepts`! -/
theorem inForest_multiInput_allDomain_equiv {G : SemiMarkovianGraph V Empty} (hF : IsInForest G)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T) :
    (TCIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (PGIdentifiable G 𝒟 X_T Y_T ↔ InForestAccepts G 𝒟 X_T Y_T) := by
  have hPG_acc : PGIdentifiable G 𝒟 X_T Y_T ↔ InForestAccepts G 𝒟 X_T Y_T :=
    ⟨fun h => by
      by_contra hno
      exact inForest_not_PGIdentifiable_of_rejects hF hDisjD hDisjT hno h,
     fun h => (inForest_TCIdentifies_of_accepts hF hDisjD hDisjT h).sound⟩
  refine ⟨⟨TCIdentifies.sound,
      fun h => inForest_TCIdentifies_of_accepts hF hDisjD hDisjT (hPG_acc.mp h)⟩,
    ⟨GeneralTNGenInvIdentifies.sound,
      fun h => inForest_GeneralTNGenInv_of_accepts hF hDisjD hDisjT (hPG_acc.mp h)⟩,
    ⟨CrossScopeIdentifiable.imp_PGIdentifiable,
      fun h => inForest_CrossScope_of_accepts hF hDisjD hDisjT (hPG_acc.mp h)⟩,
    hPG_acc⟩

end DirectedInForestGapB

/-! ==========================================================================
## Part 2b.2 — Multi-Root Common-Sink Star (`starDAG n`) Binary-Cube Dichotomy
##             (Fixed Binary Domain `binObsDom (Fin (n + 1))` + All-Domain 4-Way Equiv!)
========================================================================== -/

section StarDAGBinaryCube

/-- Multi-root common-sink star DAG on `Fin (n + 1)`: `n` independent roots `Fin.castSucc i`
all pointing into the common sink `Fin.last n`, with `U = Empty`. -/
def starDAG (n : ℕ) : SemiMarkovianGraph (Fin (n + 1)) Empty where
  dir u v := v = Fin.last n ∧ u ≠ Fin.last n
  decDir _ _ := inferInstance
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have htr : ∀ a b : Fin (n + 1),
        Relation.TransGen (fun u w : Fin (n + 1) => w = Fin.last n ∧ u ≠ Fin.last n) a b →
        b = Fin.last n ∧ a ≠ Fin.last n := by
      intro a b hab
      induction hab with
      | single h1 => exact h1
      | tail _ h2 ih => exact absurd ih.1 h2.2
    have hv := htr v v h
    exact hv.2 hv.1

/-- `starDAG n` is a directed in-forest (`out-degree ≤ 1`). -/
theorem starDAG_isInForest (n : ℕ) : IsInForest (starDAG n) := by
  intro v
  by_cases hv : v = Fin.last n
  · have hemp : Finset.univ.filter ((starDAG n).dir v) = ∅ := by
      ext w; simp [starDAG, hv]
    rw [hemp]; simp
  · have hsing : Finset.univ.filter ((starDAG n).dir v) = {Fin.last n} := by
      ext w; simp [starDAG, hv]
    rw [hsing]; simp

/-- Hidden target roots of `(X_T, Y_T)` on `starDAG n`: `H_T := (univ \ (X_T ∪ Y_T)).erase (Fin.last n)`. -/
def starHidden (n : ℕ) (X_T Y_T : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  (Finset.univ \ (X_T ∪ Y_T)).erase (Fin.last n)

/-- One step in the binary cube `Bool × (H_T → Bool)` on `starDAG n`:
- **Root flip**: for any hidden root `r ∈ H_T` reported random in some premise (`∃ p ∈ 𝒟, r ∈ p.1`),
  flip `a r ↦ !(a r)` leaving `s` unchanged;
- **Sink-premise flip**: for any premise `p ∈ 𝒟` with `Fin.last n ∈ p.1` and hidden-root set
  `M := Finset.univ \ (p.1 ∪ p.2) ⊆ H_T`, whenever `a` is constant `s` on `M`, flip
  `(s, a) ↦ (!s, fun r => if r.1 ∈ M then !a r else a r)`. -/
def StarCubeStep (n : ℕ) (𝒟 : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))
    (X_T Y_T : Finset (Fin (n + 1)))
    (st₁ st₂ : Bool × ({r : Fin (n + 1) // r ∈ starHidden n X_T Y_T} → Bool)) : Prop :=
  (∃ r : {r : Fin (n + 1) // r ∈ starHidden n X_T Y_T},
    (∃ p ∈ 𝒟, r.1 ∈ p.1) ∧
    st₂ = (st₁.1, Function.update st₁.2 r (!(st₁.2 r)))) ∨
  (∃ p ∈ 𝒟, Fin.last n ∈ p.1 ∧
    Finset.univ \ (p.1 ∪ p.2) ⊆ starHidden n X_T Y_T ∧
    (∀ r : {r : Fin (n + 1) // r ∈ starHidden n X_T Y_T},
      r.1 ∈ Finset.univ \ (p.1 ∪ p.2) → st₁.2 r = st₁.1) ∧
    st₂ = (!st₁.1, fun r => if r.1 ∈ Finset.univ \ (p.1 ∪ p.2) then !(st₁.2 r) else st₁.2 r))

/-- Exact finite binary-cube reachability test `StarCubeAccepts n 𝒟 X_T Y_T` on `starDAG n`:
1. Every reported target root `r ∈ X_T` (`r ≠ Fin.last n`) is reported random in some premise `p ∈ 𝒟`;
2. If the sink `Fin.last n ∈ X_T`, then `(false, 0)` reaches `(true, 1)` in `Bool × (H_T → Bool)`
   via `StarCubeStep`. -/
def StarCubeAccepts (n : ℕ) (𝒟 : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))
    (X_T Y_T : Finset (Fin (n + 1))) : Prop :=
  (∀ r ∈ X_T, r ≠ Fin.last n → ∃ p ∈ 𝒟, r ∈ p.1) ∧
  (Fin.last n ∈ X_T →
    Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (false, fun _ => false) (true, fun _ => true))

private lemma starDAG_ancIn_of_mem_last {n : ℕ} {X Y : Finset (Fin (n + 1))}
    (hDisj : Disjoint X Y) (hz : Fin.last n ∈ X) :
    (starDAG n).ancIn (Finset.univ \ Y) X = Finset.univ \ Y := by
  apply Finset.Subset.antisymm (SemiMarkovianGraph.ancIn_subset _ _ _)
  intro v hv
  have hzP : Fin.last n ∈ Finset.univ \ Y :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hDisj hz⟩
  by_cases hvz : v = Fin.last n
  · rw [hvz]
    exact (starDAG n).mem_ancIn_iff.mpr
      ⟨Fin.last n, Finset.mem_inter.mpr ⟨hz, hzP⟩, hzP, Relation.ReflTransGen.refl⟩
  · exact (starDAG n).mem_ancIn_iff.mpr
      ⟨Fin.last n, Finset.mem_inter.mpr ⟨hz, hzP⟩, hv,
        Relation.ReflTransGen.single ⟨hv, hzP, rfl, hvz⟩⟩

private lemma starDAG_premBlock_root {n : ℕ} (p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)))
    {r : Fin (n + 1)} (hr : r ≠ Fin.last n) :
    premBlock (starDAG n) p r = {r} := by
  unfold premBlock latProjBlock
  ext w; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨_, _, rfl, hwr⟩)
    · rfl
    · rcases Relation.ReflTransGen.cases_tail hwr with rfl | ⟨_, _, ⟨_, hdir⟩⟩
      · rfl
      · exact absurd hdir.1 hr
  · exact Or.inl

private lemma starDAG_targetBlock_root {n : ℕ} (X_T Y_T : Finset (Fin (n + 1)))
    {r : Fin (n + 1)} (hr : r ≠ Fin.last n) :
    targetBlock (starDAG n) X_T Y_T r = {r} :=
  starDAG_premBlock_root (X_T, Y_T) hr

private lemma starDAG_premBlock_sink {n : ℕ} {p : Finset (Fin (n + 1)) × Finset (Fin (n + 1))}
    (hDisj : Disjoint p.1 p.2) (hz : Fin.last n ∈ p.1) :
    premBlock (starDAG n) p (Fin.last n) = insert (Fin.last n) (Finset.univ \ (p.1 ∪ p.2)) := by
  unfold premBlock
  rw [starDAG_ancIn_of_mem_last hDisj hz]
  have hW : (Finset.univ \ p.2) \ p.1 = Finset.univ \ (p.1 ∪ p.2) := by
    ext w; simp; tauto
  rw [hW]
  ext w
  simp only [latProjBlock, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨hwW, _⟩)
    · exact Or.inl rfl
    · exact Or.inr hwW
  · rintro (rfl | hwW)
    · exact Or.inl rfl
    · right
      have hwne : w ≠ Fin.last n := fun h =>
        (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_left _ (h ▸ hz))
      exact ⟨hwW, Fin.last n, rfl, Relation.ReflTransGen.single ⟨hwW, rfl, hwne⟩⟩

/-- Exact equivalence between `InForestAccepts (starDAG n)` and `StarCubeAccepts n`! -/
theorem star_inForestAccepts_iff_cubeAccepts {n : ℕ}
    {𝒟 : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))}
    {X_T Y_T : Finset (Fin (n + 1))}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T) :
    InForestAccepts (starDAG n) 𝒟 X_T Y_T ↔ StarCubeAccepts n 𝒟 X_T Y_T := by
  classical
  have hTargetRoot : ∀ r : Fin (n + 1), r ≠ Fin.last n →
      targetBlock (starDAG n) X_T Y_T r = {r} := fun r hr =>
    starDAG_targetBlock_root X_T Y_T hr
  have hTargetSink : Fin.last n ∈ X_T →
      targetBlock (starDAG n) X_T Y_T (Fin.last n) = insert (Fin.last n) (starHidden n X_T Y_T) := by
    intro hz
    have h := starDAG_premBlock_sink (p := (X_T, Y_T)) hDisjT hz
    change targetBlock (starDAG n) X_T Y_T (Fin.last n) = _
    unfold targetBlock starHidden
    have hzNot : Fin.last n ∉ Finset.univ \ (X_T ∪ Y_T) := fun hm =>
      (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ hz)
    rw [Finset.erase_eq_of_notMem hzNot]
    exact h
  have hRootIff : ∀ r : Fin (n + 1), r ≠ Fin.last n →
      (TreeFlipAccepts (starDAG n) 𝒟 (targetBlock (starDAG n) X_T Y_T r) ↔ ∃ p ∈ 𝒟, r ∈ p.1) := by
    intro r hrne
    rw [hTargetRoot r hrne]
    constructor
    · intro hAcc
      have hne : (fun _ : {u : Fin (n + 1) // u ∈ ({r} : Finset (Fin (n + 1)))} => false) ≠
                 (fun _ => true) := fun h =>
        Bool.false_ne_true (congrFun h ⟨r, Finset.mem_singleton_self r⟩)
      rcases Relation.ReflTransGen.cases_head hAcc with heq | ⟨_, ⟨J, _, hJ, _, _⟩, _⟩
      · exact absurd heq hne
      · rcases mem_retainedMoves_iff.mp hJ with ⟨p, hp, v, hvp, hvR, _⟩
        rw [Finset.mem_singleton.mp hvR] at hvp
        exact ⟨p, hp, hvp⟩
    · rintro ⟨p, hp, hrp⟩
      apply Relation.ReflTransGen.single
      let J : Finset {u : Fin (n + 1) // u ∈ ({r} : Finset (Fin (n + 1)))} := Finset.univ
      have hJimg : J.image Subtype.val = premBlock (starDAG n) p r := by
        rw [starDAG_premBlock_root p hrne]; ext w; simp [J]
      refine ⟨J, false, mem_retainedMoves_iff.mpr ⟨p, hp, r, hrp, Finset.mem_singleton_self r, hJimg⟩,
        fun _ _ => rfl, by funext u; dsimp only [flipOn, J]; simp only [Finset.mem_univ, ↓reduceIte, Bool.not_false]⟩
  -- Build bijection between `Bool × (H_T → Bool)` and `(T_z → Bool)` when `Fin.last n ∈ X_T`!
  have hSinkIff : Fin.last n ∈ X_T →
      (TreeFlipAccepts (starDAG n) 𝒟 (targetBlock (starDAG n) X_T Y_T (Fin.last n)) ↔
        Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (false, fun _ => false) (true, fun _ => true)) := by
    intro hz
    set Tz := targetBlock (starDAG n) X_T Y_T (Fin.last n)
    have hTz : Tz = insert (Fin.last n) (starHidden n X_T Y_T) := hTargetSink hz
    have hzMem : Fin.last n ∈ Tz := hTz ▸ Finset.mem_insert_self _ _
    let toState (σ : {u : Fin (n + 1) // u ∈ Tz} → Bool) :
        Bool × ({r : Fin (n + 1) // r ∈ starHidden n X_T Y_T} → Bool) :=
      (σ ⟨Fin.last n, hzMem⟩, fun r => σ ⟨r.1, hTz ▸ Finset.mem_insert_of_mem r.2⟩)
    let ofState (st : Bool × ({r : Fin (n + 1) // r ∈ starHidden n X_T Y_T} → Bool)) :
        {u : Fin (n + 1) // u ∈ Tz} → Bool := fun u =>
      if h : u.1 = Fin.last n then st.1
      else st.2 ⟨u.1, (Finset.mem_insert.mp (hTz ▸ u.2)).resolve_left h⟩
    constructor
    · intro hAcc
      have hMap : ∀ {σ τ},
          Relation.ReflTransGen (FlipStep (· ∈ retainedMoves (starDAG n) 𝒟 Tz)) σ τ →
          Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (toState σ) (toState τ) := by
        intro σ τ hr; induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih =>
          refine Relation.ReflTransGen.tail ih ?_
          rcases hst with ⟨J, b, hJ, hmono, rfl⟩
          rcases mem_retainedMoves_iff.mp hJ with ⟨p, hp, v, hvp, hvTz, hJimg⟩
          by_cases hvz : v = Fin.last n
          · subst hvz
            right
            have hPB := starDAG_premBlock_sink (hDisjD p hp) hvp
            have hMsub : Finset.univ \ (p.1 ∪ p.2) ⊆ starHidden n X_T Y_T := by
              intro w hw
              have hwTz : w ∈ Tz := by
                have hwPB : w ∈ premBlock (starDAG n) p (Fin.last n) := hPB ▸ Finset.mem_insert_of_mem hw
                rw [← hJimg] at hwPB
                rcases Finset.mem_image.mp hwPB with ⟨u, _, rfl⟩; exact u.2
              have hwne : w ≠ Fin.last n := fun h =>
                (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ (h ▸ hvp))
              exact (Finset.mem_insert.mp (hTz ▸ hwTz)).resolve_left hwne
            have hzJ : ⟨Fin.last n, hzMem⟩ ∈ J := by
              have hmem : Fin.last n ∈ J.image Subtype.val := by rw [hJimg, hPB]; exact Finset.mem_insert_self _ _
              rcases Finset.mem_image.mp hmem with ⟨u, huJ, heq⟩
              convert huJ using 1; exact Subtype.ext heq.symm
            have hbEq := hmono ⟨Fin.last n, hzMem⟩ hzJ
            refine ⟨p, hp, hvp, hMsub, ?_, ?_⟩
            · intro r hrM
              have hrJ : ⟨r.1, hTz ▸ Finset.mem_insert_of_mem r.2⟩ ∈ J := by
                have hmem : r.1 ∈ J.image Subtype.val := by rw [hJimg, hPB]; exact Finset.mem_insert_of_mem hrM
                rcases Finset.mem_image.mp hmem with ⟨u, huJ, heq⟩
                convert huJ using 1; exact Subtype.ext heq.symm
              exact (hmono _ hrJ).trans hbEq.symm
            · apply Prod.ext
              · simp [toState, flipOn, hzJ]
              · funext r; dsimp only [toState, flipOn]
                have hrJiff : (⟨r.1, hTz ▸ Finset.mem_insert_of_mem r.2⟩ : {u // u ∈ Tz}) ∈ J ↔
                    r.1 ∈ Finset.univ \ (p.1 ∪ p.2) := by
                  have hne : r.1 ≠ Fin.last n := (Finset.mem_erase.mp r.2).1
                  constructor
                  · intro hIn
                    have hm : r.1 ∈ premBlock (starDAG n) p (Fin.last n) := hJimg ▸ Finset.mem_image_of_mem Subtype.val hIn
                    rw [hPB, Finset.mem_insert] at hm
                    exact hm.resolve_left hne
                  · intro hrM
                    have hm : r.1 ∈ J.image Subtype.val := by rw [hJimg, hPB]; exact Finset.mem_insert_of_mem hrM
                    rcases Finset.mem_image.mp hm with ⟨u, huJ, heq⟩
                    convert huJ using 1; exact Subtype.ext heq.symm
                by_cases hrM : r.1 ∈ Finset.univ \ (p.1 ∪ p.2)
                · simp [hrM, hrJiff.mpr hrM]
                · simp [hrM, mt hrJiff.mp hrM]
          · left
            have hvH : v ∈ starHidden n X_T Y_T := (Finset.mem_insert.mp (hTz ▸ hvTz)).resolve_left hvz
            have hPB := starDAG_premBlock_root p hvz
            have hJeq : J = {⟨v, hvTz⟩} := by
              ext u; simp only [Finset.mem_singleton]
              constructor
              · intro huJ
                have hm : u.1 ∈ ({v} : Finset (Fin (n + 1))) := hPB ▸ hJimg ▸ Finset.mem_image_of_mem Subtype.val huJ
                exact Subtype.ext (Finset.mem_singleton.mp hm)
              · rintro rfl
                have hm : v ∈ J.image Subtype.val := by rw [hJimg, hPB]; exact Finset.mem_singleton_self v
                rcases Finset.mem_image.mp hm with ⟨u, huJ, heq⟩
                convert huJ using 1; exact Subtype.ext heq.symm
            refine ⟨⟨v, hvH⟩, ⟨p, hp, hvp⟩, ?_⟩
            apply Prod.ext
            · have hzNotJ : ⟨Fin.last n, hzMem⟩ ∉ J := by
                rw [hJeq, Finset.mem_singleton]; intro h; exact hvz (congrArg Subtype.val h).symm
              simp [toState, flipOn, hzNotJ]
            · funext r
              by_cases hrv : r = ⟨v, hvH⟩
              · subst hrv; simp [toState, flipOn, hJeq]
              · have hne : r.1 ≠ v := fun h => hrv (Subtype.ext h)
                have hrNotJ : (⟨r.1, hTz ▸ Finset.mem_insert_of_mem r.2⟩ : {u // u ∈ Tz}) ∉ J := by
                  rw [hJeq, Finset.mem_singleton]; intro h; exact hne (congrArg Subtype.val h)
                simp [toState, flipOn, hrNotJ, hrv]
      exact hMap hAcc
    · intro hAcc
      have hMap : ∀ {st₁ st₂},
          Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) st₁ st₂ →
          Relation.ReflTransGen (FlipStep (· ∈ retainedMoves (starDAG n) 𝒟 Tz)) (ofState st₁) (ofState st₂) := by
        intro st₁ st₂ hr; induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | @tail mid _ _ hst ih =>
          refine Relation.ReflTransGen.tail ih ?_
          rcases hst with ⟨r, ⟨p, hp, hrp⟩, rfl⟩ | ⟨p, hp, hzp, hMsub, hmono, rfl⟩
          · let J : Finset {u : Fin (n + 1) // u ∈ Tz} := {⟨r.1, hTz ▸ Finset.mem_insert_of_mem r.2⟩}
            have hrne : r.1 ≠ Fin.last n := (Finset.mem_erase.mp r.2).1
            have hJimg : J.image Subtype.val = premBlock (starDAG n) p r.1 := by
              rw [starDAG_premBlock_root p hrne]; simp [J]
            refine ⟨J, mid.2 r, mem_retainedMoves_iff.mpr ⟨p, hp, r.1, hrp,
              hTz ▸ Finset.mem_insert_of_mem r.2, hJimg⟩, ?_, ?_⟩
            · intro u hu; rw [Finset.mem_singleton.mp hu]; simp [ofState, hrne]
            · funext u
              by_cases hu : u.1 = Fin.last n
              · have huNotJ : u ∉ J := by
                  simp only [J, Finset.mem_singleton]; intro h; exact hrne (hu ▸ congrArg Subtype.val h).symm
                simp [ofState, flipOn, hu, huNotJ]
              · by_cases hur : u.1 = r.1
                · have huJ : u ∈ J := by simp only [J, Finset.mem_singleton]; exact Subtype.ext hur
                  have hsubEq : (⟨u.1, (Finset.mem_insert.mp (hTz ▸ u.2)).resolve_left hu⟩ :
                      {r : Fin (n + 1) // r ∈ starHidden n X_T Y_T}) = r := Subtype.ext hur
                  simp [ofState, flipOn, hu, huJ, hsubEq]
                · have huNotJ : u ∉ J := by
                    simp only [J, Finset.mem_singleton]; intro h; exact hur (congrArg Subtype.val h)
                  have hneSub : (⟨u.1, (Finset.mem_insert.mp (hTz ▸ u.2)).resolve_left hu⟩ : {r // r ∈ starHidden n X_T Y_T}) ≠ r :=
                    fun h => hur (congrArg Subtype.val h)
                  simp [ofState, flipOn, hu, huNotJ, hneSub]
          · let M := Finset.univ \ (p.1 ∪ p.2)
            let J : Finset {u : Fin (n + 1) // u ∈ Tz} :=
              Finset.univ.filter (fun u => u.1 = Fin.last n ∨ u.1 ∈ M)
            have hJimg : J.image Subtype.val = premBlock (starDAG n) p (Fin.last n) := by
              rw [starDAG_premBlock_sink (hDisjD p hp) hzp]
              ext w; simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Subtype.exists, Finset.mem_insert]
              constructor
              · rintro ⟨u, _, hu, rfl⟩; exact hu
              · rintro (rfl | hwM)
                · exact ⟨Fin.last n, hzMem, Or.inl rfl, rfl⟩
                · exact ⟨w, hTz ▸ Finset.mem_insert_of_mem (hMsub hwM), Or.inr hwM, rfl⟩
            refine ⟨J, mid.1, mem_retainedMoves_iff.mpr ⟨p, hp, Fin.last n, hzp, hzMem, hJimg⟩, ?_, ?_⟩
            · intro u hu
              rcases (Finset.mem_filter.mp hu).2 with huz | huM
              · simp [ofState, huz]
              · by_cases huz : u.1 = Fin.last n
                · simp [ofState, huz]
                · simp only [ofState, huz, ↓reduceDIte]
                  exact hmono ⟨u.1, (Finset.mem_insert.mp (hTz ▸ u.2)).resolve_left huz⟩ huM
            · funext u
              by_cases huz : u.1 = Fin.last n
              · have huJ : u ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl huz⟩
                simp [ofState, flipOn, huz, huJ]
              · by_cases huM : u.1 ∈ M
                · have huJ : u ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr huM⟩
                  dsimp only [ofState, flipOn]
                  rw [ite_eq_left huJ, dite_eq_right huz, dite_eq_right huz, ite_eq_left huM]
                · have huNotJ : u ∉ J := by simp [J, huz, huM]
                  dsimp only [ofState, flipOn]
                  rw [ite_eq_right huNotJ, dite_eq_right huz, dite_eq_right huz, ite_eq_right huM]
      have h := hMap hAcc
      have h0 : ofState (false, fun _ => false) = fun _ => false := by
        funext u; dsimp only [ofState]; split_ifs <;> rfl
      have h1 : ofState (true, fun _ => true) = fun _ => true := by
        funext u; dsimp only [ofState]; split_ifs <;> rfl
      rwa [h0, h1] at h
  constructor
  · intro hIn
    refine ⟨fun r hrX hrne => (hRootIff r hrne).mp (hIn r hrX),
      fun hz => (hSinkIff hz).mp (hIn (Fin.last n) hz)⟩
  · rintro ⟨hRoots, hSink⟩ x hxX
    by_cases hxz : x = Fin.last n
    · subst hxz; exact (hSinkIff hxX).mpr (hSink hxX)
    · exact (hRootIff x hxz).mpr (hRoots x hxX hxz)

/-- **Star Sufficiency (`star_GeneralTNGenInv_of_accepts`):** -/
theorem star_GeneralTNGenInv_of_accepts {n : ℕ}
    {𝒟 : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))}
    {X_T Y_T : Finset (Fin (n + 1))}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hAcc : StarCubeAccepts n 𝒟 X_T Y_T) :
    GeneralTNGenInvIdentifies (starDAG n) 𝒟 X_T Y_T :=
  inForest_GeneralTNGenInv_of_accepts (starDAG_isInForest n) hDisjD hDisjT
    ((star_inForestAccepts_iff_cubeAccepts hDisjD hDisjT).mpr hAcc)

/-- **Fixed-Binary-Domain Necessity on `starDAG n` (`star_not_PGIdentifiableOn_binary_of_rejects`):**
Whenever `¬ StarCubeAccepts n 𝒟 X_T Y_T`, an explicit strictly positive binary rational SEM twin
on `binObsDom (Fin (n + 1))` (using `1/3` vs `2/3` on unknown hidden roots and the dual-basis
multilinear component indicator functional `F_s` with `φ = (2, -1)` / `(-1, 2)` at sink `Fin.last n`)
agrees on every premise in `𝒟` while strictly separating `(X_T, Y_T)`! -/
theorem star_not_PGIdentifiableOn_binary_of_rejects {n : ℕ}
    {𝒟 : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))}
    {X_T Y_T : Finset (Fin (n + 1))}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hRej : ¬ StarCubeAccepts n 𝒟 X_T Y_T) :
    ¬ PGIdentifiableOn (starDAG n) (binObsDom (Fin (n + 1))) 𝒟 X_T Y_T := by
  classical
  let D : ObsDomain (Fin (n + 1)) := binObsDom (Fin (n + 1))
  let z : Fin (n + 1) := Fin.last n
  by_cases hRoots : ∀ r ∈ X_T, r ≠ z → ∃ p ∈ 𝒟, r ∈ p.1
  · -- Case B: All reported target roots are covered, so `z ∈ X_T` and cube reachability fails!
    have hzX : z ∈ X_T := by
      by_contra hnz; exact hRej ⟨hRoots, fun h => absurd h hnz⟩
    have hNoPath : ¬ Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T)
        (false, fun _ => false) (true, fun _ => true) := fun h => hRej ⟨hRoots, fun _ => h⟩
    set H : Finset (Fin (n + 1)) := starHidden n X_T Y_T
    set Hunk : Finset (Fin (n + 1)) := H.filter (fun r => ∀ p ∈ 𝒟, r ∉ p.1)
    set Ext : Finset (Fin (n + 1)) := (X_T ∪ Y_T).erase z
    -- Dual basis to `p_false = (2/3, 1/3)` and `p_true = (1/3, 2/3)`:
    -- `φ false = (2, -1)`, `φ true = (-1, 2)`!
    let pRoot (s : Bool) (x : Bool) : ℝ := if x = s then (2 : ℝ) / 3 else (1 : ℝ) / 3
    let phi (a : Bool) (x : Bool) : ℝ := if x = a then (2 : ℝ) else (-1 : ℝ)
    have hDual : ∀ s a : Bool, ∑ x : Bool, pRoot s x * phi a x = if a = s then 1 else 0 := by
      intro s a; cases s <;> cases a <;> rw [Fintype.sum_bool] <;> simp [pRoot, phi] <;> norm_num
    have hPRootPos : ∀ s x, 0 < pRoot s x := fun s x => by dsimp only [pRoot]; split_ifs <;> norm_num
    have hPRootSum : ∀ s, ∑ x : Bool, pRoot s x = 1 := fun s => by
      cases s <;> rw [Fintype.sum_bool] <;> simp [pRoot] <;> norm_num
    -- Component indicator `ind (s : Bool) (a : Hunk → Bool) : ℝ` (1 iff `(s, ext_a)` is reachable from `(false, 0)`):
    let liftA (a : {r : Fin (n + 1) // r ∈ Hunk} → Bool) :
        {r : Fin (n + 1) // r ∈ H} → Bool := fun r =>
      if h : r.1 ∈ Hunk then a ⟨r.1, h⟩ else false
    let inComp (s : Bool) (a : {r : Fin (n + 1) // r ∈ Hunk} → Bool) : Prop :=
      Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (false, fun _ => false) (s, liftA a)
    -- Any two `H`-states agreeing on `Hunk` are mutually reachable via root-flip steps on `H \ Hunk`!
    have hKnownFlip : ∀ (s : Bool) (b₁ b₂ : {r : Fin (n + 1) // r ∈ H} → Bool),
        (∀ r : {r : Fin (n + 1) // r ∈ H}, r.1 ∈ Hunk → b₁ r = b₂ r) →
        Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (s, b₁) (s, b₂) := by
      intro s b₁ b₂ hag
      let diff : Finset {r : Fin (n + 1) // r ∈ H} := Finset.univ.filter (fun r => b₁ r ≠ b₂ r)
      have hStep : ∀ S : Finset {r : Fin (n + 1) // r ∈ H}, S ⊆ diff →
          Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (s, b₁)
            (s, fun r => if r ∈ S then b₂ r else b₁ r) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp; exact Relation.ReflTransGen.refl
        | @insert r S' hrS' ih =>
          have hrD : r ∈ diff := hS (Finset.mem_insert_self r S')
          have hrNe : b₁ r ≠ b₂ r := (Finset.mem_filter.mp hrD).2
          have hrNotUnk : r.1 ∉ Hunk := fun h => hrNe (hag r h)
          have hrPrem : ∃ p ∈ 𝒟, r.1 ∈ p.1 := by
            by_contra hno; push Not at hno
            exact hrNotUnk (Finset.mem_filter.mpr ⟨r.2, hno⟩)
          refine Relation.ReflTransGen.tail (ih ((Finset.subset_insert r S').trans hS)) ?_
          left
          refine ⟨r, hrPrem, ?_⟩
          refine Prod.ext rfl ?_
          funext x
          by_cases hxr : x = r
          · rw [hxr]; simp only [Finset.mem_insert_self, ↓reduceIte, Function.update_self, hrS']
            cases hb1 : b₁ r <;> cases hb2 : b₂ r <;> first | rfl | exact absurd (hb1.trans hb2.symm) hrNe
          · simp [hxr]
      have h := hStep diff Finset.Subset.rfl
      convert h using 2; funext r
      by_cases hEq : b₁ r = b₂ r
      · simp [diff, hEq]
      · simp [diff, hEq]
    have hCubeSymm : ∀ {st₁ st₂}, StarCubeStep n 𝒟 X_T Y_T st₁ st₂ → StarCubeStep n 𝒟 X_T Y_T st₂ st₁ := by
      rintro ⟨s, a⟩ st₂ (⟨r, hrp, rfl⟩ | ⟨p, hp, hzp, hMsub, hmono, rfl⟩)
      · left; refine ⟨r, hrp, Prod.ext rfl ?_⟩
        funext x; by_cases hxr : x = r
        · subst hxr; simp
        · simp [Function.update_of_ne hxr]
      · right; refine ⟨p, hp, hzp, hMsub, ?_, ?_⟩
        · intro r hrM; dsimp only at hmono; simp [hrM, hmono r hrM]
        · refine Prod.ext (by simp) ?_
          funext r; by_cases hrM : r.1 ∈ Finset.univ \ (p.1 ∪ p.2) <;> simp [hrM]
    -- Multilinear functional `F s o := ∑ a : Hunk → Bool, ind(s, a) * ∏ r : Hunk, phi (a r) (o r.1)`!
    let ind (s : Bool) (a : {r : Fin (n + 1) // r ∈ Hunk} → Bool) : ℝ :=
      if inComp s a then 1 else 0
    let F (s : Bool) (o : ObsAssign D) : ℝ :=
      ∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
        ind s a * ∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o r.1)
    have hF_abs : ∀ s o, |F s o| ≤ (4 : ℝ) ^ Hunk.card := by
      intro s o
      have hphi_le : ∀ a x, |phi a x| ≤ 2 := fun a x => by dsimp only [phi]; split_ifs <;> norm_num
      have hprod_le : ∀ (a : {r : Fin (n + 1) // r ∈ Hunk} → Bool),
          |∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o r.1)| ≤ (2 : ℝ) ^ Hunk.card := by
        intro a; rw [Finset.abs_prod]
        calc (∏ r : {r : Fin (n + 1) // r ∈ Hunk}, |phi (a r) (o r.1)|)
            ≤ ∏ _r : {r : Fin (n + 1) // r ∈ Hunk}, (2 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun r _ => hphi_le (a r) (o r.1))
          _ = (2 : ℝ) ^ Hunk.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      calc |F s o|
          ≤ ∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
              |ind s a * ∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o r.1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool), (2 : ℝ) ^ Hunk.card := by
            apply Finset.sum_le_sum; intro a _
            rw [abs_mul]
            have hi : |ind s a| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
            calc |ind s a| * |∏ r, phi (a r) (o r.1)|
                ≤ 1 * (2 : ℝ) ^ Hunk.card := mul_le_mul hi (hprod_le a) (abs_nonneg _) zero_le_one
              _ = (2 : ℝ) ^ Hunk.card := one_mul _
        _ = (4 : ℝ) ^ Hunk.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
            norm_num
    let ε : ℝ := (1 : ℝ) / (4 * (4 : ℝ) ^ Hunk.card)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    let pV_star (s : Bool) (v : Fin (n + 1)) (o : ObsAssign D) (_ : ∀ _ : Empty, PUnit) : ℝ :=
      if v = z then
        (1 : ℝ) / 2 + ε * wchi (o z) * (∏ e ∈ Ext, wchi (o e)) * F s o
      else if v ∈ Hunk then
        pRoot s (o v)
      else
        (1 : ℝ) / 2
    have hpV_pos : ∀ s v o l, 0 < pV_star s v o l := by
      intro s v o l; dsimp only [pV_star]
      split_ifs with hvz hvH
      · have habs : |ε * wchi (o z) * (∏ e ∈ Ext, wchi (o e)) * F s o| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε_pos, abs_wchi, mul_one,
              Finset.abs_prod, Finset.prod_eq_one (fun e _ => abs_wchi (o e)), mul_one]
          have hmul := mul_le_mul_of_nonneg_left (hF_abs s o) (le_of_lt hε_pos)
          have hsimp : ε * (4 : ℝ) ^ Hunk.card = 1 / 4 := by
            dsimp only [ε]; field_simp
          linarith
        linarith [(abs_le.mp habs).1]
      · exact hPRootPos s (o v)
      · norm_num
    have hzNotHunk : z ∉ Hunk := fun hm => (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
    let M (s : Bool) : CausalModel (starDAG n) D :=
      { DomU := fun _ => PUnit
        finU := fun _ => inferInstance
        decU := fun _ => inferInstance
        nonemptyU := fun _ => inferInstance
        pU := fun _ _ => 1
        pU_nonneg := fun u => u.elim
        pU_sum_one := fun u => u.elim
        pV := pV_star s
        pV_nonneg := fun v o l => le_of_lt (hpV_pos s v o l)
        pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
          dsimp only [pV_star]
          by_cases hvz : v = z
          · rw [ite_eq_left hvz, ite_eq_left hvz, ← hvz, hv]
            have hExtEq : (∏ e ∈ Ext, wchi (o₁ e)) = ∏ e ∈ Ext, wchi (o₂ e) :=
              Finset.prod_congr rfl (fun e he => by
                rw [hdir e ⟨hvz, (Finset.mem_erase.mp he).1⟩])
            have hFEq : F s o₁ = F s o₂ := by
              dsimp only [F]; apply Finset.sum_congr rfl; intro a _; congr 1
              apply Finset.prod_congr rfl; intro r _
              have hrne : r.1 ≠ z := fun h => hzNotHunk (h ▸ r.2)
              rw [hdir r.1 ⟨hvz, hrne⟩]
            rw [hExtEq, hFEq]
          · rw [ite_eq_right hvz, ite_eq_right hvz]
            by_cases hvH : v ∈ Hunk
            · rw [ite_eq_left hvH, ite_eq_left hvH, hv]
            · rw [ite_eq_right hvH, ite_eq_right hvH]
        pV_sum_one := fun v o _ => by
          dsimp only [pV_star]
          by_cases hvz : v = z
          · simp_rw [ite_eq_left hvz]
            change ∑ x : Bool, ((1 : ℝ) / 2 + ε * wchi (Function.update o v x z) *
                (∏ e ∈ Ext, wchi (Function.update o v x e)) * F s (Function.update o v x)) = 1
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
            have hrew : ∀ x : Bool,
                ε * wchi (Function.update o v x z) * (∏ e ∈ Ext, wchi (Function.update o v x e)) *
                  F s (Function.update o v x) =
                wchi x * (ε * (∏ e ∈ Ext, wchi (o e)) * F s o) := fun x => by
              rw [← hvz, Function.update_self]
              have hE : (∏ e ∈ Ext, wchi (Function.update o v x e)) = ∏ e ∈ Ext, wchi (o e) :=
                Finset.prod_congr rfl (fun e he => by
                  rw [Function.update_of_ne (fun h => (Finset.mem_erase.mp he).1 (h.trans hvz))])
              have hF' : F s (Function.update o v x) = F s o := by
                dsimp only [F]; apply Finset.sum_congr rfl; intro a _; congr 1
                apply Finset.prod_congr rfl; intro r _
                rw [Function.update_of_ne (fun h => hzNotHunk ((h.trans hvz) ▸ r.2))]
              rw [hE, hF']; ring
            simp_rw [hrew, ← Finset.sum_mul, sum_wchi_bool, zero_mul]; norm_num
          · simp_rw [ite_eq_right hvz]
            by_cases hvH : v ∈ Hunk
            · simp_rw [ite_eq_left hvH, Function.update_self]; exact hPRootSum s
            · simp_rw [ite_eq_right hvH]; change ∑ _ : Bool, ((1 : ℝ) / 2) = 1
              rw [Fintype.sum_bool]; norm_num }
    have hPos : ∀ s, (M s).IsPositive := fun s => isPositive_of_pos (fun u => u.elim) (hpV_pos s)
    -- Expectation of `F s` over any subset `Msub ⊆ Hunk` under `M s`:
    have hExpF : ∀ (s : Bool) (Msub : Finset (Fin (n + 1))), Msub ⊆ Hunk → ∀ o : ObsAssign D,
        sumOverSet Msub (fun o' => (∏ r ∈ Msub, pRoot s (o' r)) * F s o') o =
          ∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
            ind s a *
              (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Msub → a r = s then 1 else 0) *
              (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Msub),
                phi (a r) (o r.1)) := by
      intro s Msub hMsub o
      -- Distribute `sumOverSet Msub` past `∑ a`!
      have hDist : sumOverSet Msub (fun o' => (∏ r ∈ Msub, pRoot s (o' r)) * F s o') o =
          ∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
            ind s a * sumOverSet Msub (fun o' =>
              (∏ r ∈ Msub, pRoot s (o' r)) * ∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o' r.1)) o := by
        unfold sumOverSet
        simp_rw [F, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro o' _; ring
      rw [hDist]
      apply Finset.sum_congr rfl; intro a _
      rw [mul_assoc]; congr 1
      -- Prove the inner product expectation by induction on `Msub`!
      have hProdExp : ∀ (S : Finset (Fin (n + 1))), S ⊆ Hunk → ∀ o' : ObsAssign D,
          sumOverSet S (fun o'' =>
            (∏ r ∈ S, pRoot s (o'' r)) * ∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o'' r.1)) o' =
          (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ S → a r = s then 1 else 0) *
            ∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ S),
              phi (a r) (o' r.1) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty =>
          intro o'; rw [sumOverSet_empty, Finset.prod_empty, one_mul]
          simp
        | @insert r₀ S' hr₀S' ih =>
          intro o'
          have hr₀H : r₀ ∈ Hunk := hS (Finset.mem_insert_self r₀ S')
          have hS'H : S' ⊆ Hunk := (Finset.subset_insert r₀ S').trans hS
          rw [sumOverSet_insert hr₀S']
          have hSplitP : ∀ x : Bool, ∀ o'' : ObsAssign D,
              AgreeOn (Finset.univ \ S') o'' (Function.update o' r₀ x) →
              (∏ r ∈ insert r₀ S', pRoot s (o'' r)) *
                (∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o'' r.1)) =
              pRoot s x * ((∏ r ∈ S', pRoot s (o'' r)) *
                (∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o'' r.1))) := by
            intro x o'' ho''
            rw [Finset.prod_insert hr₀S', mul_assoc]
            have hr₀Eq : o'' r₀ = x := by
              have h := ho'' r₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r₀, hr₀S'⟩)
              rwa [Function.update_self] at h
            rw [hr₀Eq]
          have hPull : ∀ x : Bool,
              sumOverSet S' (fun o'' =>
                (∏ r ∈ insert r₀ S', pRoot s (o'' r)) *
                  (∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o'' r.1))) (Function.update o' r₀ x) =
              pRoot s x * sumOverSet S' (fun o'' =>
                (∏ r ∈ S', pRoot s (o'' r)) *
                  (∏ r : {r : Fin (n + 1) // r ∈ Hunk}, phi (a r) (o'' r.1))) (Function.update o' r₀ x) := by
            intro x
            rw [sumOverSet_congr (fun o'' ho'' => hSplitP x o'' ho''), sumOverSet_mul_const_left (fun _ _ => rfl)]
          simp_rw [hPull, ih hS'H]
          let r₀s : {r : Fin (n + 1) // r ∈ Hunk} := ⟨r₀, hr₀H⟩
          have hr₀InF : r₀s ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ S') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀S'⟩
          have hErF : (Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ S')).erase r₀s =
              Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ insert r₀ S') := by
            ext r; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, not_or]
            exact ⟨fun ⟨hne, hns⟩ => ⟨fun h => hne (Subtype.ext h), hns⟩,
                   fun ⟨hne, hns⟩ => ⟨fun h => hne (congrArg Subtype.val h), hns⟩⟩
          have hProdF : ∀ x : Bool,
              (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ S'),
                phi (a r) (Function.update o' r₀ x r.1)) =
              phi (a r₀s) x *
                ∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ insert r₀ S'),
                  phi (a r) (o' r.1) := fun x => by
            rw [← Finset.mul_prod_erase _ _ hr₀InF, hErF]
            have h1 : Function.update o' r₀ x r₀s.1 = x := Function.update_self r₀ x o'
            rw [h1]; congr 1
            apply Finset.prod_congr rfl; intro r hr
            have hne : r.1 ≠ r₀ := fun h => (Finset.mem_filter.mp hr).2 (Finset.mem_insert_self r₀ S' |> fun hm => h ▸ hm)
            rw [Function.update_of_ne hne]
          simp_rw [hProdF]
          have hFactor : ∀ (c1 c2 : ℝ),
              (∑ x : Bool, pRoot s x * (c1 * (phi (a r₀s) x * c2))) =
              (∑ x : Bool, pRoot s x * phi (a r₀s) x) * c1 * c2 := by
            intro c1 c2; rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _; ring
          change ∑ x : Bool, pRoot s x * ((if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ S' → a r = s then 1 else 0) *
              (phi (a r₀s) x * ∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ insert r₀ S'),
                phi (a r) (o' r.1))) = _
          rw [hFactor, hDual s (a r₀s)]
          have hAllIff : (∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ insert r₀ S' → a r = s) ↔
              (a r₀s = s ∧ ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ S' → a r = s) := by
            constructor
            · intro h; exact ⟨h r₀s (Finset.mem_insert_self r₀ S'), fun r hr => h r (Finset.mem_insert_of_mem hr)⟩
            · rintro ⟨h0, hS'⟩ r hr
              rcases Finset.mem_insert.mp hr with heq | hr'
              · rw [show r = r₀s from Subtype.ext heq]; exact h0
              · exact hS' r hr'
          by_cases h0 : a r₀s = s <;> by_cases h1 : ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ S' → a r = s
          · rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left (hAllIff.mpr ⟨h0, h1⟩)]; ring
          · rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right (fun h => h1 (hAllIff.mp h).2)]; ring
          · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (fun h => h0 (hAllIff.mp h).1)]; ring
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (fun h => h0 (hAllIff.mp h).1)]; ring
      exact hProdExp Msub hMsub o
    -- Evaluate `sumOverSet M ((M s).Q (insert z M)) o` for any root subset `M` (`z ∉ M`):
    have hSinkBlockEval : ∀ (s : Bool) (Mset : Finset (Fin (n + 1))), z ∉ Mset → ∀ o : ObsAssign D,
        sumOverSet Mset ((M s).Q (insert z Mset)) o =
          if Mset ⊆ H then
            (1 : ℝ) / 2 + ε * wchi (o z) * (∏ e ∈ Ext, wchi (o e)) *
              ∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                ind s a *
                  (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o r.1))
          else (1 : ℝ) / 2 := by
      intro s Mset hzNotM o
      -- Split `Mset = (Mset \ Hunk) ∪ (Mset ∩ Hunk)`!
      have hSplitQ : ∀ o' : ObsAssign D,
          (M s).Q (insert z Mset) o' =
            ((1 : ℝ) / 2) ^ (Mset \ Hunk).card *
              ((∏ r ∈ Mset ∩ Hunk, pRoot s (o' r)) *
                ((1 : ℝ) / 2 + ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e)) * F s o')) := fun o' => by
        rw [CausalModel.Q_markovian, Finset.prod_insert hzNotM]
        have hMsplit : Mset = (Mset \ Hunk) ∪ (Mset ∩ Hunk) := by
          ext r; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          by_cases h : r ∈ Hunk <;> simp [h]
        have hMdisj : Disjoint (Mset \ Hunk) (Mset ∩ Hunk) := Finset.disjoint_left.mpr fun r h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
        conv_lhs => rw [hMsplit, Finset.prod_union hMdisj]
        have hZ : (M s).pV z o' (fun u => u.elim) = (1 : ℝ) / 2 + ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e)) * F s o' := by
          dsimp only [M, pV_star]; rw [ite_eq_left rfl]
        have hUnk : (∏ r ∈ Mset ∩ Hunk, (M s).pV r o' (fun u => u.elim)) = ∏ r ∈ Mset ∩ Hunk, pRoot s (o' r) :=
          Finset.prod_congr rfl (fun r hr => by
            have hrne : r ≠ z := fun h => hzNotM (h ▸ (Finset.mem_inter.mp hr).1)
            dsimp only [M, pV_star]; rw [ite_eq_right hrne, ite_eq_left (Finset.mem_inter.mp hr).2])
        have hKn : (∏ r ∈ Mset \ Hunk, (M s).pV r o' (fun u => u.elim)) = ((1 : ℝ) / 2) ^ (Mset \ Hunk).card := by
          have hEach : ∀ r ∈ Mset \ Hunk, (M s).pV r o' (fun u => u.elim) = (1 : ℝ) / 2 := fun r hr => by
            have hrne : r ≠ z := fun h => hzNotM (h ▸ (Finset.mem_sdiff.mp hr).1)
            dsimp only [M, pV_star]; rw [ite_eq_right hrne, ite_eq_right (Finset.mem_sdiff.mp hr).2]
          rw [Finset.prod_congr rfl hEach, Finset.prod_const]
        rw [hZ, hUnk, hKn]; ring
      have hSumUnkOne : ∀ o' : ObsAssign D,
          sumOverSet (Mset ∩ Hunk) (fun o'' => ∏ r ∈ Mset ∩ Hunk, pRoot s (o'' r)) o' = 1 := by
        intro o'
        have hInd : ∀ S : Finset (Fin (n + 1)), ∀ o'' : ObsAssign D,
            sumOverSet S (fun o3 => ∏ r ∈ S, pRoot s (o3 r)) o'' = 1 := by
          intro S; induction S using Finset.induction_on with
          | empty => intro o''; rw [sumOverSet_empty, Finset.prod_empty]
          | @insert r S' hr ih =>
            intro o''; rw [sumOverSet_insert hr]
            have hPull : ∀ x : Bool,
                sumOverSet S' (fun o3 => ∏ w ∈ insert r S', pRoot s (o3 w)) (Function.update o'' r x) =
                pRoot s x * sumOverSet S' (fun o3 => ∏ w ∈ S', pRoot s (o3 w)) (Function.update o'' r x) := by
              intro x
              have hrew : ∀ o3 : ObsAssign D, AgreeOn (Finset.univ \ S') o3 (Function.update o'' r x) →
                  (∏ w ∈ insert r S', pRoot s (o3 w)) = pRoot s x * ∏ w ∈ S', pRoot s (o3 w) := fun o3 ho3 => by
                rw [Finset.prod_insert hr]
                have hrEq := ho3 r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩)
                rw [Function.update_self] at hrEq; rw [hrEq]
              rw [sumOverSet_congr hrew, sumOverSet_mul_const_left (fun _ _ => rfl)]
            simp_rw [hPull, ih, mul_one]; exact hPRootSum s
        exact hInd (Mset ∩ Hunk) o'
      have hMsplit : Mset = (Mset \ Hunk) ∪ (Mset ∩ Hunk) := by
        ext r; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        by_cases h : r ∈ Hunk <;> simp [h]
      have hMdisj : Disjoint (Mset \ Hunk) (Mset ∩ Hunk) := Finset.disjoint_left.mpr fun r h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hUnion : sumOverSet Mset (fun o' => (∏ r ∈ Mset ∩ Hunk, pRoot s (o' r)) *
          ((1 : ℝ) / 2 + ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e)) * F s o')) o =
        sumOverSet (Mset \ Hunk) (sumOverSet (Mset ∩ Hunk) (fun o' => (∏ r ∈ Mset ∩ Hunk, pRoot s (o' r)) *
          ((1 : ℝ) / 2 + ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e)) * F s o'))) o :=
        (congrArg (fun S => sumOverSet S (fun o' => (∏ r ∈ Mset ∩ Hunk, pRoot s (o' r)) *
          ((1 : ℝ) / 2 + ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e)) * F s o')) o) hMsplit).trans
          (sumOverSet_union_disjoint hMdisj _ o)
      rw [sumOverSet_congr (fun o' _ => hSplitQ o'), sumOverSet_mul_const_left (fun _ _ => rfl), hUnion]
      have hInSum : ∀ o' : ObsAssign D,
          sumOverSet (Mset ∩ Hunk) (fun o'' =>
            (∏ r ∈ Mset ∩ Hunk, pRoot s (o'' r)) *
              ((1 : ℝ) / 2 + ε * wchi (o'' z) * (∏ e ∈ Ext, wchi (o'' e)) * F s o'')) o' =
          (1 : ℝ) / 2 + ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e)) *
            sumOverSet (Mset ∩ Hunk) (fun o'' => (∏ r ∈ Mset ∩ Hunk, pRoot s (o'' r)) * F s o'') o' := by
        intro o'
        have hDisjExt : Disjoint (Mset ∩ Hunk) Ext := Finset.disjoint_left.mpr fun r h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).1).2).2
            (Finset.mem_erase.mp h2).2
        have hrew : ∀ o'' : ObsAssign D, AgreeOn (Finset.univ \ (Mset ∩ Hunk)) o'' o' →
            (∏ r ∈ Mset ∩ Hunk, pRoot s (o'' r)) *
              ((1 : ℝ) / 2 + ε * wchi (o'' z) * (∏ e ∈ Ext, wchi (o'' e)) * F s o'') =
            ((1 : ℝ) / 2) * (∏ r ∈ Mset ∩ Hunk, pRoot s (o'' r)) +
              (ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e))) *
                ((∏ r ∈ Mset ∩ Hunk, pRoot s (o'' r)) * F s o'') := by
          intro o'' ho''
          have hzEq : o'' z = o' z := ho'' z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => hzNotM (Finset.mem_inter.mp h).1⟩)
          have hExtEq : (∏ e ∈ Ext, wchi (o'' e)) = ∏ e ∈ Ext, wchi (o' e) :=
            Finset.prod_congr rfl (fun e he => by
              rw [ho'' e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, Finset.disjoint_right.mp hDisjExt he⟩)])
          rw [hzEq, hExtEq]; ring
        rw [sumOverSet_congr hrew]
        have hAdd : ∀ f g : ObsAssign D → ℝ,
            sumOverSet (Mset ∩ Hunk) (fun o'' => f o'' + g o'') o' =
              sumOverSet (Mset ∩ Hunk) f o' + sumOverSet (Mset ∩ Hunk) g o' := fun f g => by
          unfold sumOverSet; exact Finset.sum_add_distrib
        rw [hAdd, sumOverSet_mul_const_left (fun _ _ => rfl), sumOverSet_mul_const_left (fun _ _ => rfl),
            hSumUnkOne o', mul_one]
      rw [sumOverSet_congr (fun o' _ => hInSum o')]
      simp_rw [hExpF s (Mset ∩ Hunk) Finset.inter_subset_right]
      by_cases hMH : Mset ⊆ H
      · rw [ite_eq_left hMH]
        -- Every `r ∈ Mset \ Hunk` is outside `Ext`, `z`, AND `Hunk`, so the inner expression is constant over `Mset \ Hunk`!
        have hConst : ∀ o' : ObsAssign D, AgreeOn (Finset.univ \ (Mset \ Hunk)) o' o →
            (1 : ℝ) / 2 + ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e)) *
              (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                ind s a *
                  (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o' r.1))) =
            (1 : ℝ) / 2 + ε * wchi (o z) * (∏ e ∈ Ext, wchi (o e)) *
              (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                ind s a *
                  (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o r.1))) := by
          intro o' ho'
          have hzEq : o' z = o z := ho' z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => hzNotM (Finset.mem_sdiff.mp h).1⟩)
          have hExtEq : (∏ e ∈ Ext, wchi (o' e)) = ∏ e ∈ Ext, wchi (o e) :=
            Finset.prod_congr rfl (fun e he => by
              rw [ho' e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun h =>
                (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hMH (Finset.mem_sdiff.mp h).1)).2).2 (Finset.mem_erase.mp he).2⟩)])
          have hSumEq : (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                ind s a *
                  (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o' r.1))) =
              ∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                ind s a *
                  (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o r.1)) := by
            apply Finset.sum_congr rfl; intro a _; congr 1
            apply Finset.prod_congr rfl; intro r _
            rw [ho' r.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r.1, fun h => (Finset.mem_sdiff.mp h).2 r.2⟩)]
          rw [hzEq, hExtEq, hSumEq]
        rw [sumOverSet_congr hConst, sumOverSet_const]
        have hCard : ((∏ _v ∈ Mset \ Hunk, Fintype.card (D.Dom _v) : ℕ) : ℝ) = (2 : ℝ) ^ (Mset \ Hunk).card := by
          simp [D, binObsDom]
        rw [hCard, ← mul_assoc, ← mul_pow]
        norm_num
      · rw [ite_eq_right hMH]
        -- Some `e₀ ∈ Mset \ H` lies in `Ext ∩ (Mset \ Hunk)`! Summing `wchi (o' e₀)` kills the signal term!
        rcases Finset.not_subset.mp hMH with ⟨e₀, he₀M, he₀NotH⟩
        have he₀ne : e₀ ≠ z := fun h => hzNotM (h ▸ he₀M)
        have he₀Ext : e₀ ∈ Ext := Finset.mem_erase.mpr ⟨he₀ne, by
          by_contra hnot; exact he₀NotH (Finset.mem_erase.mpr ⟨he₀ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e₀, hnot⟩⟩)⟩
        have he₀In : e₀ ∈ Mset \ Hunk := Finset.mem_sdiff.mpr ⟨he₀M, fun h => he₀NotH (Finset.mem_filter.mp h).1⟩
        have hAdd : ∀ f g : ObsAssign D → ℝ,
            sumOverSet (Mset \ Hunk) (fun o' => f o' + g o') o =
              sumOverSet (Mset \ Hunk) f o + sumOverSet (Mset \ Hunk) g o := fun f g => by
          unfold sumOverSet; exact Finset.sum_add_distrib
        rw [hAdd, sumOverSet_const]
        have hSigZero : sumOverSet (Mset \ Hunk) (fun o' =>
            ε * wchi (o' z) * (∏ e ∈ Ext, wchi (o' e)) *
              (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                ind s a *
                  (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o' r.1)))) o = 0 := by
          have hSplitE : Mset \ Hunk = (Mset \ Hunk).erase e₀ ∪ {e₀} := by
            ext w; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
            by_cases h : w = e₀
            · subst h; simp [he₀In]
            · simp [h]
          rw [hSplitE, sumOverSet_union_disjoint (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase e₀ _))]
          have hZeroI : ∀ o' : ObsAssign D,
              sumOverSet {e₀} (fun o'' =>
                ε * wchi (o'' z) * (∏ e ∈ Ext, wchi (o'' e)) *
                  (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                    ind s a *
                      (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                      (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                        phi (a r) (o'' r.1)))) o' = 0 := by
            intro o'
            rw [show ({e₀} : Finset (Fin (n + 1))) = insert e₀ ∅ from rfl, sumOverSet_insert (by simp)]
            simp_rw [sumOverSet_empty]
            change ∑ x : Bool, _ = 0
            have hrew : ∀ x : Bool,
                ε * wchi (Function.update o' e₀ x z) * (∏ e ∈ Ext, wchi (Function.update o' e₀ x e)) *
                  (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                    ind s a *
                      (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                      (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                        phi (a r) (Function.update o' e₀ x r.1))) =
                wchi x * (ε * wchi (o' z) * (∏ e ∈ Ext.erase e₀, wchi (o' e)) *
                  (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                    ind s a *
                      (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = s then 1 else 0) *
                      (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                        phi (a r) (o' r.1)))) := fun x => by
              rw [Function.update_of_ne he₀ne.symm]
              have hE : (∏ e ∈ Ext, wchi (Function.update o' e₀ x e)) =
                  wchi x * ∏ e ∈ Ext.erase e₀, wchi (o' e) := by
                conv_lhs => rw [← Finset.insert_erase he₀Ext, Finset.prod_insert (Finset.notMem_erase e₀ _),
                  Function.update_self]
                congr 1; apply Finset.prod_congr rfl; intro e he
                rw [Function.update_of_ne (Finset.mem_erase.mp he).1]
              have hS : ∀ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (Function.update o' e₀ x r.1)) =
                  ∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o' r.1) := fun a => Finset.prod_congr rfl (fun r _ => by
                have hne : r.1 ≠ e₀ := fun h => he₀NotH (h ▸ (Finset.mem_filter.mp r.2).1)
                rw [Function.update_of_ne hne])
              rw [hE]; simp_rw [hS]; ring
            simp_rw [hrew, ← Finset.sum_mul, sum_wchi_bool, zero_mul]
          rw [sumOverSet_congr (fun o' _ => hZeroI o')]
          unfold sumOverSet; simp
        rw [hSigZero, add_zero]
        have hCard : ((∏ _v ∈ Mset \ Hunk, Fintype.card (D.Dom _v) : ℕ) : ℝ) = (2 : ℝ) ^ (Mset \ Hunk).card := by
          simp [D, binObsDom]
        rw [hCard, ← mul_assoc, ← mul_pow]; norm_num
    -- Verify agreement on EVERY premise `p ∈ 𝒟`:
    intro hid
    have hAgree : ∀ p ∈ 𝒟, ∀ o : ObsAssign D, (M false).QXY p.1 p.2 o = (M true).QXY p.1 p.2 o := by
      intro p hp o
      have hXY : Disjoint p.1 p.2 := hDisjD p hp
      rw [← csQuery_causalModelToCrossScope (M false) (hPos false),
          ← csQuery_causalModelToCrossScope (M true) (hPos true),
          inForest_cs_factorize (starDAG_isInForest n) (causalModelToCrossScope (M false) (hPos false))
            (causalModelToCrossScope_isParentLocal (M false) (hPos false)) hXY o,
          inForest_cs_factorize (starDAG_isInForest n) (causalModelToCrossScope (M true) (hPos true))
            (causalModelToCrossScope_isParentLocal (M true) (hPos true)) hXY o]
      apply Finset.prod_congr rfl; intro v hv
      change sumOverSet (premBlock (starDAG n) p v \ {v}) ((M false).Q (premBlock (starDAG n) p v)) o =
             sumOverSet (premBlock (starDAG n) p v \ {v}) ((M true).Q (premBlock (starDAG n) p v)) o
      by_cases hvz : v = z
      · have hzP : z ∈ p.1 := hvz ▸ hv
        rw [hvz]
        set Mset := Finset.univ \ (p.1 ∪ p.2)
        have hzNotM : z ∉ Mset := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hzP)
        have hPB : premBlock (starDAG n) p z = insert z Mset := starDAG_premBlock_sink hXY hzP
        have hEr : insert z Mset \ {z} = Mset := by
          ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hne⟩ => h.resolve_left hne, fun hw => ⟨Or.inr hw, fun h => hzNotM (h ▸ hw)⟩⟩
        rw [hPB, hEr, hSinkBlockEval false Mset hzNotM o, hSinkBlockEval true Mset hzNotM o]
        by_cases hMH : Mset ⊆ H
        · rw [ite_eq_left hMH, ite_eq_left hMH]
          suffices hSumEq :
              (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                ind false a *
                  (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = false then 1 else 0) *
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o r.1))) =
              ∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
                ind true a *
                  (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = true then 1 else 0) *
                  (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                    phi (a r) (o r.1)) by
            rw [hSumEq]
          -- Bijection flipping `a` on `Mset ∩ Hunk` matches `false` and `true` term-by-term!
          let flp (a : {r : Fin (n + 1) // r ∈ Hunk} → Bool) :
              {r : Fin (n + 1) // r ∈ Hunk} → Bool :=
            fun r => if r.1 ∈ Mset ∩ Hunk then !(a r) else a r
          let eFlp : ({r : Fin (n + 1) // r ∈ Hunk} → Bool) ≃ ({r : Fin (n + 1) // r ∈ Hunk} → Bool) :=
            { toFun := flp, invFun := flp
              left_inv := fun a => by funext r; dsimp only [flp]; split_ifs <;> simp
              right_inv := fun a => by funext r; dsimp only [flp]; split_ifs <;> simp }
          rw [← Equiv.sum_comp eFlp]
          apply Finset.sum_congr rfl; intro a _
          dsimp only [eFlp, Equiv.coe_fn_mk]
          have hProdEq : (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                phi (flp a r) (o r.1)) =
              ∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ Mset ∩ Hunk),
                phi (a r) (o r.1) :=
            Finset.prod_congr rfl (fun r hr => by
              dsimp only [flp]; rw [ite_eq_right (Finset.mem_filter.mp hr).2])
          rw [hProdEq]
          by_cases hConst : ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → a r = true
          · have hConstFlp : ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → flp a r = false := by
              intro r hr; dsimp only [flp]; rw [ite_eq_left hr, hConst r hr]; rfl
            rw [ite_eq_left hConstFlp, ite_eq_left hConst]
            -- Prove `inComp false (flp a) ↔ inComp true a` via `hKnownFlip` + sink move `p`!
            have hIff : inComp false (flp a) ↔ inComp true a := by
              -- Step: `(false, liftA (flp a))` reaches `(false, b0)` where `b0 = false` on `Mset`,
              -- then sink move `p` flips `(false, b0)` to `(true, b1)`, which reaches `(true, liftA a)`!
              let b0 : {r : Fin (n + 1) // r ∈ H} → Bool :=
                fun r => if r.1 ∈ Mset then false else liftA (flp a) r
              let b1 : {r : Fin (n + 1) // r ∈ H} → Bool :=
                fun r => if r.1 ∈ Mset then !(b0 r) else b0 r
              have hStep1 : Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (false, liftA (flp a)) (false, b0) :=
                hKnownFlip false _ _ (fun r hrU => by
                  dsimp only [b0, liftA]; by_cases hrM : r.1 ∈ Mset
                  · simp [hrM, hrU, hConstFlp ⟨r.1, hrU⟩ (Finset.mem_inter.mpr ⟨hrM, hrU⟩)]
                  · simp [hrM])
              have hMove : StarCubeStep n 𝒟 X_T Y_T (false, b0) (true, b1) :=
                Or.inr ⟨p, hp, hzP, hMH, fun r hrM => by dsimp only [b0]; rw [ite_eq_left (hrM : r.1 ∈ Mset)], rfl⟩
              have hStep2 : Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (true, b1) (true, liftA a) :=
                hKnownFlip true _ _ (fun r hrU => by
                  dsimp only [b1, b0, liftA]; by_cases hrM : r.1 ∈ Mset
                  · simp [hrM, hrU, hConst ⟨r.1, hrU⟩ (Finset.mem_inter.mpr ⟨hrM, hrU⟩)]
                  · simp [hrM, hrU, flp])
              have hFwd : Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (false, liftA (flp a)) (true, liftA a) :=
                hStep1.trans ((Relation.ReflTransGen.single hMove).trans hStep2)
              have hRev : Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) (true, liftA a) (false, liftA (flp a)) := by
                have hSym : ∀ {u w}, Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) u w →
                    Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T) w u := by
                  intro u w h; induction h with
                  | refl => exact Relation.ReflTransGen.refl
                  | tail _ hs ih => exact Relation.ReflTransGen.head (hCubeSymm hs) ih
                exact hSym hFwd
              exact ⟨fun h => h.trans hFwd, fun h => h.trans hRev⟩
            dsimp only [ind]
            by_cases hc : inComp true a
            · rw [ite_eq_left (hIff.mpr hc), ite_eq_left hc]
            · rw [ite_eq_right (fun h => hc (hIff.mp h)), ite_eq_right hc]
          · have hNotFlp : ¬ ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ Mset ∩ Hunk → flp a r = false := by
              intro hAll; apply hConst; intro r hr
              have h1 := hAll r hr
              dsimp only [flp] at h1
              rw [ite_eq_left hr] at h1
              cases ha : a r
              · rw [ha] at h1; exact absurd h1 (by decide)
              · rfl
            rw [ite_eq_right hNotFlp, ite_eq_right hConst]; ring
        · rw [ite_eq_right hMH, ite_eq_right hMH]
      · -- Root `v ∈ p.1` (`v ≠ z`): `v ∉ Hunk` (since `v ∈ p.1`!), so `pV_star = 1/2` in both models!
        have hvNotUnk : v ∉ Hunk := fun hm => (Finset.mem_filter.mp hm).2 p hp hv
        rw [starDAG_premBlock_root p hvz, Finset.sdiff_self, sumOverSet_empty, sumOverSet_empty,
            CausalModel.Q_markovian, CausalModel.Q_markovian, Finset.prod_singleton, Finset.prod_singleton]
        dsimp only [M, pV_star]
        rw [ite_eq_right hvz, ite_eq_right hvNotUnk, ite_eq_right hvz, ite_eq_right hvNotUnk]
    -- Target separation at `obs₀ := fun _ => false`:
    let obs₀ : ObsAssign D := fun _ => false
    have hTargEq := hid (M false) (M true) (hPos false) (hPos true) hAgree obs₀
    rw [← csQuery_causalModelToCrossScope (M false) (hPos false),
        ← csQuery_causalModelToCrossScope (M true) (hPos true),
        inForest_cs_factorize (starDAG_isInForest n) (causalModelToCrossScope (M false) (hPos false))
          (causalModelToCrossScope_isParentLocal (M false) (hPos false)) hDisjT obs₀,
        inForest_cs_factorize (starDAG_isInForest n) (causalModelToCrossScope (M true) (hPos true))
          (causalModelToCrossScope_isParentLocal (M true) (hPos true)) hDisjT obs₀] at hTargEq
    change (∏ r ∈ X_T, sumOverSet (targetBlock (starDAG n) X_T Y_T r \ {r})
              ((M false).Q (targetBlock (starDAG n) X_T Y_T r)) obs₀) =
           (∏ r ∈ X_T, sumOverSet (targetBlock (starDAG n) X_T Y_T r \ {r})
              ((M true).Q (targetBlock (starDAG n) X_T Y_T r)) obs₀) at hTargEq
    rw [← Finset.mul_prod_erase X_T _ hzX, ← Finset.mul_prod_erase X_T _ hzX] at hTargEq
    have hRestEq : (∏ r ∈ X_T.erase z,
          sumOverSet (targetBlock (starDAG n) X_T Y_T r \ {r})
            ((M false).Q (targetBlock (starDAG n) X_T Y_T r)) obs₀) =
        ∏ r ∈ X_T.erase z,
          sumOverSet (targetBlock (starDAG n) X_T Y_T r \ {r})
            ((M true).Q (targetBlock (starDAG n) X_T Y_T r)) obs₀ := by
      apply Finset.prod_congr rfl; intro r hr
      have hrne : r ≠ z := (Finset.mem_erase.mp hr).1
      have hrNotUnk : r ∉ Hunk := fun hm =>
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).2).2
          (Finset.mem_union_left _ (Finset.mem_erase.mp hr).2)
      rw [starDAG_targetBlock_root X_T Y_T hrne, Finset.sdiff_self, sumOverSet_empty, sumOverSet_empty,
          CausalModel.Q_markovian, CausalModel.Q_markovian, Finset.prod_singleton, Finset.prod_singleton]
      dsimp only [M, pV_star]
      rw [ite_eq_right hrne, ite_eq_right hrNotUnk, ite_eq_right hrne, ite_eq_right hrNotUnk]
    have hRestPos : 0 < ∏ r ∈ X_T.erase z,
        sumOverSet (targetBlock (starDAG n) X_T Y_T r \ {r})
          ((M false).Q (targetBlock (starDAG n) X_T Y_T r)) obs₀ :=
      Finset.prod_pos (fun r _ => sumOverSet_pos (fun o' => (M false).Q_pos_of_isPositive (hPos false) _ o') obs₀)
    rw [← hRestEq] at hTargEq
    have hZeq : sumOverSet (targetBlock (starDAG n) X_T Y_T z \ {z})
          ((M false).Q (targetBlock (starDAG n) X_T Y_T z)) obs₀ =
        sumOverSet (targetBlock (starDAG n) X_T Y_T z \ {z})
          ((M true).Q (targetBlock (starDAG n) X_T Y_T z)) obs₀ :=
      mul_right_cancel₀ (ne_of_gt hRestPos) hTargEq
    have hzNotH : z ∉ H := Finset.notMem_erase z _
    have hTz : targetBlock (starDAG n) X_T Y_T z = insert z H := by
      unfold targetBlock; have h := starDAG_premBlock_sink (p := (X_T, Y_T)) hDisjT hzX
      unfold premBlock at h; rw [h]; dsimp only [H, starHidden]
      have hzNot : z ∉ Finset.univ \ (X_T ∪ Y_T) := fun hm =>
        (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ hzX)
      rw [Finset.erase_eq_of_notMem hzNot]
    have hErH : insert z H \ {z} = H := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hne⟩ => h.resolve_left hne, fun hw => ⟨Or.inr hw, fun h => hzNotH (h ▸ hw)⟩⟩
    rw [hTz, hErH, hSinkBlockEval false H hzNotH obs₀, hSinkBlockEval true H hzNotH obs₀,
        ite_eq_left Finset.Subset.rfl, ite_eq_left Finset.Subset.rfl] at hZeq
    have hInter : H ∩ Hunk = Hunk := Finset.inter_eq_right.mpr (Finset.filter_subset _ H)
    have hEmptyF : Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ H ∩ Hunk) = ∅ := by
      rw [hInter]; ext r; simp
    have hSumFalse : (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
          ind false a *
            (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ H ∩ Hunk → a r = false then 1 else 0) *
            (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ H ∩ Hunk),
              phi (a r) (obs₀ r.1))) = 1 := by
      rw [hEmptyF]; simp_rw [Finset.prod_empty, mul_one]
      rw [Finset.sum_eq_single (fun _ => false)]
      · have h0 : inComp false (fun _ => false) := by
          dsimp only [inComp, liftA]
          have : (fun r : {r : Fin (n + 1) // r ∈ H} => if h : r.1 ∈ Hunk then false else false) = fun _ => false := by
            funext r; split_ifs <;> rfl
          rw [this]
        simp [ind, h0]
      · intro a _ hne
        have hnot : ¬ ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ H ∩ Hunk → a r = false := by
          intro hall; apply hne; funext r; exact hall r (hInter.symm ▸ r.2)
        rw [ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hSumTrue : (∑ a : ({r : Fin (n + 1) // r ∈ Hunk} → Bool),
          ind true a *
            (if ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ H ∩ Hunk → a r = true then 1 else 0) *
            (∏ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // r ∈ Hunk} => r.1 ∉ H ∩ Hunk),
              phi (a r) (obs₀ r.1))) = 0 := by
      rw [hEmptyF]; simp_rw [Finset.prod_empty, mul_one]
      rw [Finset.sum_eq_single (fun _ => true)]
      · have h0 : ¬ inComp true (fun _ => true) := by
          intro hReach
          have hToAll : Relation.ReflTransGen (StarCubeStep n 𝒟 X_T Y_T)
              (true, liftA (fun _ => true)) (true, fun _ => true) :=
            hKnownFlip true _ _ (fun r hrU => by simp [liftA, hrU])
          exact hNoPath (hReach.trans hToAll)
        simp [ind, h0]
      · intro a _ hne
        have hnot : ¬ ∀ r : {r : Fin (n + 1) // r ∈ Hunk}, r.1 ∈ H ∩ Hunk → a r = true := by
          intro hall; apply hne; funext r; exact hall r (hInter.symm ▸ r.2)
        rw [ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hSumFalse, hSumTrue] at hZeq
    have hw1 : wchi (obs₀ z) = 1 := rfl
    have he1 : (∏ e ∈ Ext, wchi (obs₀ e)) = 1 := Finset.prod_eq_one (fun _ _ => rfl)
    rw [hw1, he1] at hZeq
    linarith
  · -- Case A: Some reported target root `r₀ ∈ X_T` (`r₀ ≠ z`) is never reported in any `p ∈ 𝒟`!
    push Not at hRoots
    rcases hRoots with ⟨r₀, hr₀X, hr₀ne, hr₀No⟩
    let pV_r (s : Bool) (v : Fin (n + 1)) (o : ObsAssign D) (_ : ∀ _ : Empty, PUnit) : ℝ :=
      if v = r₀ then (if o r₀ = s then (2 : ℝ) / 3 else (1 : ℝ) / 3) else (1 : ℝ) / 2
    have hpV_pos : ∀ s v o l, 0 < pV_r s v o l := fun s v o _ => by
      dsimp only [pV_r]; split_ifs <;> norm_num
    let M (s : Bool) : CausalModel (starDAG n) D :=
      { DomU := fun _ => PUnit
        finU := fun _ => inferInstance
        decU := fun _ => inferInstance
        nonemptyU := fun _ => inferInstance
        pU := fun _ _ => 1
        pU_nonneg := fun u => u.elim
        pU_sum_one := fun u => u.elim
        pV := pV_r s
        pV_nonneg := fun v o l => le_of_lt (hpV_pos s v o l)
        pV_local := fun v o₁ o₂ _ _ hv _ _ => by
          dsimp only [pV_r]; by_cases h : v = r₀
          · rw [ite_eq_left h, ite_eq_left h, ← h, hv]
          · rw [ite_eq_right h, ite_eq_right h]
        pV_sum_one := fun v o _ => by
          dsimp only [pV_r]; by_cases h : v = r₀
          · simp_rw [ite_eq_left h, ← h, Function.update_self]
            cases s <;> rw [Fintype.sum_bool] <;> simp <;> norm_num
          · simp_rw [ite_eq_right h]; change ∑ _ : Bool, ((1 : ℝ) / 2) = 1
            rw [Fintype.sum_bool]; norm_num }
    have hPos : ∀ s, (M s).IsPositive := fun s => isPositive_of_pos (fun u => u.elim) (hpV_pos s)
    -- For ANY query `(X, Y)` with `r₀ ∉ X`, `QXY` is identically `(1/2)^X.card` (since `pV z = 1/2` is independent of `r₀`)!
    have hIndepR0 : ∀ (s : Bool) {X Y : Finset (Fin (n + 1))}, Disjoint X Y → r₀ ∉ X →
        ∀ o : ObsAssign D, (M s).QXY X Y o = ((1 : ℝ) / 2) ^ X.card := by
      intro s X Y hXY hr₀NotX o
      rw [← csQuery_causalModelToCrossScope (M s) (hPos s),
          inForest_cs_factorize (starDAG_isInForest n) (causalModelToCrossScope (M s) (hPos s))
            (causalModelToCrossScope_isParentLocal (M s) (hPos s)) hXY o]
      have hEach : ∀ v ∈ X,
          sumOverSet (latProjBlock (starDAG n) ((starDAG n).ancIn (Finset.univ \ Y) X \ X) {v} \ {v})
            ((M s).Q (latProjBlock (starDAG n) ((starDAG n).ancIn (Finset.univ \ Y) X \ X) {v})) o = (1 : ℝ) / 2 := by
        intro v hv
        have hvne : v ≠ r₀ := fun h => hr₀NotX (h ▸ hv)
        set B := latProjBlock (starDAG n) ((starDAG n).ancIn (Finset.univ \ Y) X \ X) {v}
        have hvB : v ∈ B := PGIDHorizon.subset_latProjBlock _ _ _ (Finset.mem_singleton_self v)
        have hSplit : ∀ o' : ObsAssign D, (M s).Q B o' = ((1 : ℝ) / 2) * (M s).Q (B.erase v) o' := fun o' => by
          rw [CausalModel.Q_markovian, CausalModel.Q_markovian]
          conv_lhs => rw [← Finset.insert_erase hvB, Finset.prod_insert (Finset.notMem_erase v B)]
          dsimp only [M, pV_r]; rw [ite_eq_right hvne]
        have hEr : B \ {v} = B.erase v := by ext w; simp [Finset.mem_erase, and_comm]
        rw [sumOverSet_congr (fun o' _ => hSplit o'), sumOverSet_mul_const_left (fun _ _ => rfl), hEr]
        have hanc0 : (starDAG n).IsAncestralIn ∅ (B.erase v) :=
          ⟨Finset.empty_subset _, fun _ _ _ h _ => absurd h (Finset.notMem_empty _)⟩
        rw [sumOverSet_eq_sumOver]
        have hm := (M s).Q_marginal_ancestral hanc0 o
        rw [Finset.sdiff_empty, (M s).Q_empty] at hm
        rw [hm, mul_one]
      dsimp only [causalModelToCrossScope]
      rw [Finset.prod_congr rfl hEach, Finset.prod_const]
    intro hid
    let obs₀ : ObsAssign D := fun _ => false
    have hAgree : ∀ p ∈ 𝒟, ∀ o : ObsAssign D, (M false).QXY p.1 p.2 o = (M true).QXY p.1 p.2 o := by
      intro p hp o
      rw [hIndepR0 false (hDisjD p hp) (hr₀No p hp) o, hIndepR0 true (hDisjD p hp) (hr₀No p hp) o]
    have hTargEq := hid (M false) (M true) (hPos false) (hPos true) hAgree obs₀
    rw [← csQuery_causalModelToCrossScope (M false) (hPos false),
        ← csQuery_causalModelToCrossScope (M true) (hPos true),
        inForest_cs_factorize (starDAG_isInForest n) (causalModelToCrossScope (M false) (hPos false))
          (causalModelToCrossScope_isParentLocal (M false) (hPos false)) hDisjT obs₀,
        inForest_cs_factorize (starDAG_isInForest n) (causalModelToCrossScope (M true) (hPos true))
          (causalModelToCrossScope_isParentLocal (M true) (hPos true)) hDisjT obs₀] at hTargEq
    change (∏ v ∈ X_T, sumOverSet (targetBlock (starDAG n) X_T Y_T v \ {v})
              ((M false).Q (targetBlock (starDAG n) X_T Y_T v)) obs₀) =
           (∏ v ∈ X_T, sumOverSet (targetBlock (starDAG n) X_T Y_T v \ {v})
              ((M true).Q (targetBlock (starDAG n) X_T Y_T v)) obs₀) at hTargEq
    rw [← Finset.mul_prod_erase X_T _ hr₀X, ← Finset.mul_prod_erase X_T _ hr₀X] at hTargEq
    have hRest : ∀ s : Bool, ∀ v ∈ X_T.erase r₀,
        sumOverSet (targetBlock (starDAG n) X_T Y_T v \ {v})
          ((M s).Q (targetBlock (starDAG n) X_T Y_T v)) obs₀ = (1 : ℝ) / 2 := by
      intro s v hv
      have hvne : v ≠ r₀ := (Finset.mem_erase.mp hv).1
      set B := targetBlock (starDAG n) X_T Y_T v
      have hvB : v ∈ B := PGIDHorizon.subset_latProjBlock _ _ _ (Finset.mem_singleton_self v)
      have hSplit : ∀ o' : ObsAssign D, (M s).Q B o' = ((1 : ℝ) / 2) * (M s).Q (B.erase v) o' := fun o' => by
        rw [CausalModel.Q_markovian, CausalModel.Q_markovian]
        conv_lhs => rw [← Finset.insert_erase hvB, Finset.prod_insert (Finset.notMem_erase v B)]
        dsimp only [M, pV_r]; rw [ite_eq_right hvne]
      have hEr : B \ {v} = B.erase v := by ext w; simp [Finset.mem_erase, and_comm]
      rw [sumOverSet_congr (fun o' _ => hSplit o'), sumOverSet_mul_const_left (fun _ _ => rfl), hEr]
      have hanc0 : (starDAG n).IsAncestralIn ∅ (B.erase v) :=
        ⟨Finset.empty_subset _, fun _ _ _ h _ => absurd h (Finset.notMem_empty _)⟩
      rw [sumOverSet_eq_sumOver]
      have hm := (M s).Q_marginal_ancestral hanc0 obs₀
      rw [Finset.sdiff_empty, (M s).Q_empty] at hm
      rw [hm, mul_one]
    have hR0 : ∀ s : Bool,
        sumOverSet (targetBlock (starDAG n) X_T Y_T r₀ \ {r₀})
          ((M s).Q (targetBlock (starDAG n) X_T Y_T r₀)) obs₀ =
        if s = false then (2 : ℝ) / 3 else (1 : ℝ) / 3 := by
      intro s
      rw [starDAG_targetBlock_root X_T Y_T hr₀ne, Finset.sdiff_self, sumOverSet_empty,
          CausalModel.Q_markovian, Finset.prod_singleton]
      dsimp only [M, pV_r, obs₀]; rw [ite_eq_left rfl]; cases s <;> simp
    rw [Finset.prod_congr rfl (hRest false), Finset.prod_congr rfl (hRest true),
        hR0 false, hR0 true] at hTargEq
    have hPowPos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (X_T.erase r₀).card := by positivity
    rw [Finset.prod_const] at hTargEq
    have hCancel := mul_right_cancel₀ (ne_of_gt hPowPos) hTargEq
    norm_num at hCancel

/-- **Fixed-Binary-Domain Equivalence on `starDAG n` (`star_PGIdentifiableOn_binary_iff`):** -/
theorem star_PGIdentifiableOn_binary_iff {n : ℕ}
    {𝒟 : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))}
    {X_T Y_T : Finset (Fin (n + 1))}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T) :
    PGIdentifiableOn (starDAG n) (binObsDom (Fin (n + 1))) 𝒟 X_T Y_T ↔
      StarCubeAccepts n 𝒟 X_T Y_T :=
  ⟨fun h => by
    by_contra hno
    exact star_not_PGIdentifiableOn_binary_of_rejects hDisjD hDisjT hno h,
   fun h => (star_GeneralTNGenInv_of_accepts hDisjD hDisjT h).sound (binObsDom (Fin (n + 1)))⟩

/-- **HEADLINE THEOREM 2b.2 — 4-Way All-Domain Binary-Cube Equivalence on `starDAG n`
(`star_multiInput_allDomain_equiv`):**
For every `n : ℕ`, every disjoint premise family `𝒟`, and every disjoint target `(X_T, Y_T)`:
`(GeneralTNGenInvIdentifies ↔ PGIdentifiable) ∧ (CrossScopeIdentifiable ↔ PGIdentifiable) ∧ (PGIdentifiable ↔ StarCubeAccepts)`! -/
theorem star_multiInput_allDomain_equiv {n : ℕ}
    {𝒟 : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))}
    {X_T Y_T : Finset (Fin (n + 1))}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T) :
    (GeneralTNGenInvIdentifies (starDAG n) 𝒟 X_T Y_T ↔ PGIdentifiable (starDAG n) 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable (starDAG n) 𝒟 X_T Y_T ↔ PGIdentifiable (starDAG n) 𝒟 X_T Y_T) ∧
    (PGIdentifiable (starDAG n) 𝒟 X_T Y_T ↔ StarCubeAccepts n 𝒟 X_T Y_T) := by
  have hMain := inForest_multiInput_allDomain_equiv (starDAG_isInForest n) hDisjD hDisjT
  have hIff := star_inForestAccepts_iff_cubeAccepts hDisjD hDisjT
  exact ⟨hMain.2.1, hMain.2.2.1, hMain.2.2.2.trans hIff⟩

end StarDAGBinaryCube

/-! ==========================================================================
## Part 2b.3 — Concrete 4-Node Non-Ancestral Witness with Fixed Child (`star4FixedGraph`)
========================================================================== -/

section Star4FixedWitness

/-- 4-node Markovian DAG `star4FixedGraph` on `Fin 4` (`0 = A`, `1 = B`, `2 = Z`, `3 = W`):
`A → Z`, `B → Z`, `A → W` (fixing `W` makes `A` have a fixed child, so `CarrierClean` FAILS!). -/
def star4FixedGraph : SemiMarkovianGraph (Fin 4) Empty where
  dir u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3)
  decDir _ _ := inferInstance
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen (fun u w : Fin 4 => (u = 0 ∧ w = 2) ∨ (u = 1 ∧ w = 2) ∨ (u = 0 ∧ w = 3)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Premises `{P(Z | do(A, W)), P(Z | do(B, W))}` on `star4FixedGraph`. -/
def star4FixedPrem : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({2}, {0, 3}), ({2}, {1, 3})}

/-- Augmented premises `{P(Z | do(A, B, W)), P(Z | do(A, W)), P(Z | do(B, W))}` on `star4FixedGraph`. -/
def star4FixedPremJoint : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  insert ({2}, {0, 1, 3}) star4FixedPrem

private def b2r (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def star4PV (q : ℝ) (v : Fin 4) (o : ObsAssign (binObsDom (Fin 4)))
    (_ : ∀ _ : Empty, PUnit.{1}) : ℝ :=
  match v with
  | 0 => if o 0 then q else 1 - q
  | 1 => if o 1 then q else 1 - q
  | 2 => if o 2 then (1 : ℝ) / 2 + (b2r (o 0) + b2r (o 1) - q) / 8
         else (1 : ℝ) / 2 - (b2r (o 0) + b2r (o 1) - q) / 8
  | 3 => (1 : ℝ) / 2

private lemma star4PV_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : Fin 4)
    (o : ObsAssign (binObsDom (Fin 4))) (l : ∀ _ : Empty, PUnit.{1}) :
    0 < star4PV q v o l := by
  fin_cases v
  · dsimp only [star4PV]; split_ifs <;> linarith
  · dsimp only [star4PV]; split_ifs <;> linarith
  · dsimp only [star4PV, b2r]
    cases (o 0 : Bool) <;> cases (o 1 : Bool) <;> cases (o 2 : Bool) <;> simp <;> linarith
  · dsimp only [star4PV]; norm_num

private noncomputable def star4Model (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    CausalModel star4FixedGraph (binObsDom (Fin 4)) where
  DomU _ := PUnit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV := star4PV q
  pV_nonneg v o l := le_of_lt (star4PV_pos hq0 hq1 v o l)
  pV_local v o₁ o₂ _ _ hv hdir _ := by
    fin_cases v
    · dsimp only [star4PV]; change o₁ 0 = o₂ 0 at hv; rw [hv]
    · dsimp only [star4PV]; change o₁ 1 = o₂ 1 at hv; rw [hv]
    · dsimp only [star4PV]; change o₁ 2 = o₂ 2 at hv
      have h0 : o₁ 0 = o₂ 0 := hdir 0 (Or.inl ⟨rfl, rfl⟩)
      have h1 : o₁ 1 = o₂ 1 := hdir 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [hv, h0, h1]
    · rfl
  pV_sum_one v o _ := by
    fin_cases v
    · change ∑ x : Bool, star4PV q 0 (Function.update o 0 x) (fun u => u.elim) = 1
      rw [Fintype.sum_bool]; simp [star4PV]
    · change ∑ x : Bool, star4PV q 1 (Function.update o 1 x) (fun u => u.elim) = 1
      rw [Fintype.sum_bool]; simp [star4PV]
    · change ∑ x : Bool, star4PV q 2 (Function.update o 2 x) (fun u => u.elim) = 1
      rw [Fintype.sum_bool]; dsimp only [star4PV]
      rw [Function.update_self, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · change ∑ x : Bool, star4PV q 3 (Function.update o 3 x) (fun u => u.elim) = 1
      rw [Fintype.sum_bool]; dsimp only [star4PV]; norm_num

private lemma star4Model_QXY_prem1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (o : ObsAssign (binObsDom (Fin 4))) :
    (star4Model q hq0 hq1).QXY {2} {0, 3} o =
      if o 2 then (1 : ℝ) / 2 + b2r (o 0) / 8 else (1 : ℝ) / 2 - b2r (o 0) / 8 := by
  have hanc : star4FixedGraph.ancIn (Finset.univ \ ({0, 3} : Finset (Fin 4))) {2} = {1, 2} := by decide
  rw [(star4Model q hq0 hq1).QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {0, 3}) o, hanc]
  have hsd : ({1, 2} : Finset (Fin 4)) \ {2} = insert 1 ∅ := by decide
  rw [hsd, CausalModel.sumOver_insert (Finset.notMem_empty (1 : Fin 4)), CausalModel.sumOver_empty]
  simp_rw [CausalModel.Q_markovian, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
  change ∑ b : Bool, star4PV q 1 (Function.update o 1 b) (fun u => u.elim) *
    star4PV q 2 (Function.update o 1 b) (fun u => u.elim) = _
  rw [Fintype.sum_bool]; dsimp only [star4PV]
  rw [Function.update_self, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
  cases (o 2 : Bool) <;> simp [b2r] <;> ring

private lemma star4Model_QXY_prem2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (o : ObsAssign (binObsDom (Fin 4))) :
    (star4Model q hq0 hq1).QXY {2} {1, 3} o =
      if o 2 then (1 : ℝ) / 2 + b2r (o 1) / 8 else (1 : ℝ) / 2 - b2r (o 1) / 8 := by
  have hanc : star4FixedGraph.ancIn (Finset.univ \ ({1, 3} : Finset (Fin 4))) {2} = {0, 2} := by decide
  rw [(star4Model q hq0 hq1).QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {1, 3}) o, hanc]
  have hsd : ({0, 2} : Finset (Fin 4)) \ {2} = insert 0 ∅ := by decide
  rw [hsd, CausalModel.sumOver_insert (Finset.notMem_empty (0 : Fin 4)), CausalModel.sumOver_empty]
  simp_rw [CausalModel.Q_markovian, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
  change ∑ a : Bool, star4PV q 0 (Function.update o 0 a) (fun u => u.elim) *
    star4PV q 2 (Function.update o 0 a) (fun u => u.elim) = _
  rw [Fintype.sum_bool]; dsimp only [star4PV]
  rw [Function.update_self, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
  cases (o 2 : Bool) <;> simp [b2r] <;> ring

private lemma star4Model_QXY_target {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (star4Model q hq0 hq1).QXY {2} {3} (fun _ => true) = (1 : ℝ) / 2 + q / 8 := by
  have hanc : star4FixedGraph.ancIn (Finset.univ \ ({3} : Finset (Fin 4))) {2} = {0, 1, 2} := by decide
  rw [(star4Model q hq0 hq1).QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {3}) _, hanc]
  have hsd : ({0, 1, 2} : Finset (Fin 4)) \ {2} = insert 0 (insert 1 ∅) := by decide
  rw [hsd, CausalModel.sumOver_insert (by decide : (0 : Fin 4) ∉ insert (1 : Fin 4) (∅ : Finset (Fin 4))),
      CausalModel.sumOver_insert (Finset.notMem_empty (1 : Fin 4)), CausalModel.sumOver_empty]
  have hprod : ∀ o : ObsAssign (binObsDom (Fin 4)),
      (star4Model q hq0 hq1).Q {0, 1, 2} o =
        star4PV q 0 o (fun u => u.elim) * (star4PV q 1 o (fun u => u.elim) * star4PV q 2 o (fun u => u.elim)) := fun o => by
    rw [CausalModel.Q_markovian,
        Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]; rfl
  simp_rw [hprod]
  change ∑ b : Bool, ∑ a : Bool,
    star4PV q 0 (Function.update (Function.update (fun _ => true) 1 b) 0 a) (fun u => u.elim) *
      (star4PV q 1 (Function.update (Function.update (fun _ => true) 1 b) 0 a) (fun u => u.elim) *
       star4PV q 2 (Function.update (Function.update (fun _ => true) 1 b) 0 a) (fun u => u.elim)) = _
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [star4PV, b2r, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- **4-Node Non-Ancestral Non-Identifiability Witness (`star4Fixed_not_PGIdentifiable`):**
On `star4FixedGraph` (`A, B → Z, A → W`, fixing `W`), the strictly positive binary SEM twin
`q = 1/3` vs `2/3` (`P_q(Z=1 | a, b) = 1/2 + (a + b - q) / 8`) matches `{P(Z | do(A, W)), P(Z | do(B, W))}`
identically (`1/2 + x / 8`) while giving `13/24 ≠ 7/12` on `P(Z | do(W))`! -/
theorem star4Fixed_not_PGIdentifiable :
    ¬ PGIdentifiable star4FixedGraph star4FixedPrem {2} {3} := by
  intro hid
  let M₁ := star4Model ((1 : ℝ) / 3) (by norm_num) (by norm_num)
  let M₂ := star4Model ((2 : ℝ) / 3) (by norm_num) (by norm_num)
  have hpos₁ : M₁.IsPositive :=
    isPositive_of_pos (fun u => u.elim) (star4PV_pos (by norm_num) (by norm_num))
  have hpos₂ : M₂.IsPositive :=
    isPositive_of_pos (fun u => u.elim) (star4PV_pos (by norm_num) (by norm_num))
  have hAgree : ∀ p ∈ star4FixedPrem, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro p hp obs
    simp only [star4FixedPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [star4Model_QXY_prem1, star4Model_QXY_prem1]
    · rw [star4Model_QXY_prem2, star4Model_QXY_prem2]
  have hEq := hid (binObsDom (Fin 4)) M₁ M₂ hpos₁ hpos₂ hAgree (fun _ => true)
  rw [star4Model_QXY_target, star4Model_QXY_target] at hEq
  norm_num at hEq

/-- **Constructive 3-Step Cube Walk With Joint Premise (`star4Fixed_with_joint_GeneralTNGenInvIdentifies`):**
Adding `P(Z | do(A, B, W))` to `star4FixedPrem` yields `GeneralTNGenInvIdentifies` for `P(Z | do(W))`
(even though `W` is a fixed child of `A`, breaking `CarrierClean`!) via the explicit 3-step cube walk
`(0, 00) → (1, 01) → (0, 01) → (1, 11)` inside `GeneralTNGenInvDerivable.hg`! -/
theorem star4Fixed_with_joint_GeneralTNGenInvIdentifies :
    GeneralTNGenInvIdentifies star4FixedGraph star4FixedPremJoint {2} {3} := by
  unfold GeneralTNGenInvIdentifies
  let S : Fin 3 → Finset (Fin 4) := fun i => {i.castSucc}
  have hBP : BlockPartition star4FixedGraph S :=
    { disj := fun i j hij => Finset.disjoint_singleton.mpr (fun h => hij (Fin.castSucc_injective 3 h))
      noLat := fun _ _ _ u => u.elim }
  have hU : Finset.univ.biUnion S = Finset.univ \ ({3} : Finset (Fin 4)) := by decide
  rw [← hU]
  let 𝒥 : Finset (Finset (Fin 3)) := {{1, 2}, {2}, {0, 2}}
  -- Constructive 3-step walk: `(0,0,0) --{1,2}--> (0,1,1) --{2}--> (0,1,0) --{0,2}--> (1,1,1)`!
  let σ₀ : Fin 3 → Bool := fun _ => false
  let σ₁ : Fin 3 → Bool := flipOn σ₀ {1, 2}
  let σ₂ : Fin 3 → Bool := flipOn σ₁ {2}
  let σ₃ : Fin 3 → Bool := fun _ => true
  have hs1 : FlipStep (· ∈ 𝒥) σ₀ σ₁ :=
    ⟨{1, 2}, false, by decide, fun _ _ => rfl, rfl⟩
  have hs2 : FlipStep (· ∈ 𝒥) σ₁ σ₂ :=
    ⟨{2}, true, by decide, fun i hi => by rw [Finset.mem_singleton.mp hi]; decide, rfl⟩
  have hs3 : FlipStep (· ∈ 𝒥) σ₂ σ₃ :=
    ⟨{0, 2}, false, by decide,
      fun i hi => by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> decide,
      by funext i; fin_cases i <;> decide⟩
  have hWalk : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) σ₀ σ₃ :=
    (Relation.ReflTransGen.single hs1).trans
      ((Relation.ReflTransGen.single hs2).trans (Relation.ReflTransGen.single hs3))
  refine GeneralTNGenInvDerivable.hg {2} 𝒥 hBP ?_ hWalk
  intro J hJ
  simp only [𝒥, Finset.mem_insert, Finset.mem_singleton] at hJ
  rcases hJ with rfl | rfl | rfl
  · have h1 : openIdx star4FixedGraph {2} (Finset.univ.biUnion S) (({1, 2} : Finset (Fin 3)).biUnion S) = {2} := by decide
    have h2 : (({1, 2} : Finset (Fin 3)).biUnion S) = Finset.univ \ ({0, 3} : Finset (Fin 4)) := by decide
    rw [h1, h2]
    exact GeneralTNGenInvDerivable.input (p := ({2}, {0, 3})) (by simp [star4FixedPremJoint, star4FixedPrem]) (by decide)
  · have h1 : openIdx star4FixedGraph {2} (Finset.univ.biUnion S) (({2} : Finset (Fin 3)).biUnion S) = {2} := by decide
    have h2 : (({2} : Finset (Fin 3)).biUnion S) = Finset.univ \ ({0, 1, 3} : Finset (Fin 4)) := by decide
    rw [h1, h2]
    exact GeneralTNGenInvDerivable.input (p := ({2}, {0, 1, 3})) (by simp [star4FixedPremJoint]) (by decide)
  · have h1 : openIdx star4FixedGraph {2} (Finset.univ.biUnion S) (({0, 2} : Finset (Fin 3)).biUnion S) = {2} := by decide
    have h2 : (({0, 2} : Finset (Fin 3)).biUnion S) = Finset.univ \ ({1, 3} : Finset (Fin 4)) := by decide
    rw [h1, h2]
    exact GeneralTNGenInvDerivable.input (p := ({2}, {1, 3})) (by simp [star4FixedPremJoint, star4FixedPrem]) (by decide)

end Star4FixedWitness

end GenInvOrbitAndInForestGapB

end Causality.TCGenInvOrbitAndInForestGapB
