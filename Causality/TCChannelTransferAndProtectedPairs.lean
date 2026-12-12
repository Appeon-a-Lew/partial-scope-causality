import Causality.TCDoubleTriangleCutoffAndWalshObstruction

namespace Causality.TCChannelTransferAndProtectedPairs

section ChannelTransferAndProtectedPairs

open scoped BigOperators
open Causality
open Causality.CausalModel
open Causality.GeneralizedQ
open Causality.PartialScope
open Causality.TCWalshMultiChar
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCGluingAndDepolarizingLift
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCGoal2AClosureAndSingletonSep
open Causality.TCDoubleTriangleCutoffAndWalshObstruction

/-! ### 1. Algebraic Core Lemmas -/

/-- **Categorical Three-Moment Identity (`categorical_three_moment`):**
Exact 3-state uniform latent-average identity powering the Gate 1 channel-`A` transport. -/
theorem categorical_three_moment (R c g k a b : ℝ) :
    ((R - g * (1 + k)) * (c - a - b) + (R + g) * (c + 2 * a - b) +
      (R + g * k) * (c - a + 2 * b)) / 3 = R * c + g * (a + k * b) := by
  ring

/-- **Gate 1 Residual Linear Solver (`gate1_residual_solve`):**
Solves the coupled two-scope residual system `(r c + g a = d, rb c + g (a + h b) = o)`
whenever `g ≠ 0` and `h ≠ 0`. -/
theorem gate1_residual_solve (r rb c d o g h : ℝ) (hg : g ≠ 0) (hh : h ≠ 0) :
    let a := (d - r * c) / g
    let b := ((o - rb * c) / g - a) / h
    r * c + g * a = d ∧ rb * c + g * (a + h * b) = o := by
  intro a b
  constructor
  · dsimp only [a]
    rw [mul_div_cancel₀ _ hg]
    ring
  · dsimp only [a, b]
    rw [mul_div_cancel₀ _ hh, add_sub_cancel, mul_div_cancel₀ _ hg]
    ring

/-- **Channel-Smoothing Gap Identity (`channel_gap`):**
Linear channel interpolation `(1 - t) k + t x` preserves separation with exact gap `t (y - x)`. -/
theorem channel_gap (k t x y : ℝ) :
    ((1 - t) * k + t * y) - ((1 - t) * k + t * x) = t * (y - x) := by
  ring

/-! ### 2. Gate 1 Non-Character-Exposing 3-State Channel-A Transport on `walshObsGraph` -/

private noncomputable def mkObs4 {D : ObsDomain (Fin 4)}
    (b : D.Dom 0) (y : D.Dom 1) (a : D.Dom 2) : ObsAssign D :=
  fun v => match v with
    | ⟨0, _⟩ => b
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => a
    | ⟨3, _⟩ => Classical.arbitrary (D.Dom 3)

private def mkLat2Dep {DomU : Fin 2 → Type} (u₀ : DomU 0) (u₁ : DomU 1) :
    ∀ u : Fin 2, DomU u :=
  fun u => match u with
    | ⟨0, _⟩ => u₀
    | ⟨1, _⟩ => u₁

private lemma sum_fin2_dep {DomU : Fin 2 → Type} [∀ u, Fintype (DomU u)]
    (f : (∀ u : Fin 2, DomU u) → ℝ) :
    ∑ l : (∀ u : Fin 2, DomU u), f l =
      ∑ u₀ : DomU 0, ∑ u₁ : DomU 1, f (mkLat2Dep u₀ u₁) := by
  let e : (∀ u : Fin 2, DomU u) ≃ DomU 0 × DomU 1 :=
    { toFun := fun l => (l 0, l 1)
      invFun := fun p => mkLat2Dep p.1 p.2
      left_inv := fun l => by
        funext u
        fin_cases u <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rfl

private lemma walshObs_q_empty {D : ObsDomain (Fin 4)}
    (M : CrossScopeDistrictModel walshObsGraph D) (o : ObsAssign D) :
    M.q ∅ o = 1 := by
  have hd := M.districtFactor ∅ o
  have hc : walshObsGraph.ccomps ∅ = ∅ := by ext K; simp [SemiMarkovianGraph.ccomps]
  rw [hc, Finset.prod_empty] at hd
  exact hd

private lemma walshObs_q_02_factor {D : ObsDomain (Fin 4)}
    (M : CrossScopeDistrictModel walshObsGraph D) (o : ObsAssign D) :
    M.q {0, 2} o = M.q {0} o * M.q {2} o := by
  have hU : ({0, 2} : Finset (Fin 4)) = {0} ∪ {2} := by decide
  rw [hU]
  apply crossScope_q_union_of_noCrossLatent M (by decide)
  intro u ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩
  simp only [Finset.mem_singleton] at hx hy
  subst hx; subst hy
  fin_cases u <;> simp [walshObsGraph, SemiMarkovianGraph.uHasChild] at hux huy

private lemma mem_paSet_iff {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {S : Finset V} {w : V} :
    w ∈ paSet G S ↔ ∃ v ∈ S, G.dir w v := by
  simp [paSet]

private lemma walshObs_local_0 {D : ObsDomain (Fin 4)}
    {M : CrossScopeDistrictModel walshObsGraph D} (hLoc : IsParentLocal M)
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) :
    M.q {0} o₁ = M.q {0} o₂ := by
  apply hLoc {0} o₁ o₂
  intro v hv
  rcases Finset.mem_union.mp hv with hv0 | hvPa
  · have hv' : v = 0 := Finset.mem_singleton.mp hv0
    subst hv'; exact h0
  · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
    have hw' : w = 0 := Finset.mem_singleton.mp hw
    subst hw'
    simp [walshObsGraph] at hdir

private lemma walshObs_local_1 {D : ObsDomain (Fin 4)}
    {M : CrossScopeDistrictModel walshObsGraph D} (hLoc : IsParentLocal M)
    {o₁ o₂ : ObsAssign D} (h1 : o₁ 1 = o₂ 1) :
    M.q {1} o₁ = M.q {1} o₂ := by
  apply hLoc {1} o₁ o₂
  intro v hv
  rcases Finset.mem_union.mp hv with hv1 | hvPa
  · have hv' : v = 1 := Finset.mem_singleton.mp hv1
    subst hv'; exact h1
  · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
    have hw' : w = 1 := Finset.mem_singleton.mp hw
    subst hw'
    simp [walshObsGraph] at hdir

private lemma walshObs_local_01 {D : ObsDomain (Fin 4)}
    {M : CrossScopeDistrictModel walshObsGraph D} (hLoc : IsParentLocal M)
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) (h1 : o₁ 1 = o₂ 1) :
    M.q {0, 1} o₁ = M.q {0, 1} o₂ := by
  apply hLoc {0, 1} o₁ o₂
  intro v hv
  rcases Finset.mem_union.mp hv with hv01 | hvPa
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv01
    rcases hv01 with rfl | rfl
    · exact h0
    · exact h1
  · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [walshObsGraph] at hdir

private lemma walshObs_local_sub012 {D : ObsDomain (Fin 4)}
    {M : CrossScopeDistrictModel walshObsGraph D} (hLoc : IsParentLocal M)
    {S : Finset (Fin 4)} (hS : S ⊆ {0, 1, 2})
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) (h1 : o₁ 1 = o₂ 1) (h2 : o₁ 2 = o₂ 2) :
    M.q S o₁ = M.q S o₂ := by
  apply hLoc S o₁ o₂
  intro v hv
  have hv012 : v ∈ ({0, 1, 2} : Finset (Fin 4)) := by
    rcases Finset.mem_union.mp hv with hvS | hvPa
    · exact hS hvS
    · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
      have hw012 := hS hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw012
      rcases hw012 with rfl | rfl | rfl
      · simp [walshObsGraph] at hdir
      · simp [walshObsGraph] at hdir
      · rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hcontra⟩
        · decide
        · decide
        · exact absurd hcontra (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv012
  rcases hv012 with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private lemma sumOverSet_singleton_eq {V : Type} [Fintype V] [DecidableEq V] {D : ObsDomain V}
    (w : V) (f : ObsAssign D → ℝ) (o : ObsAssign D) :
    sumOverSet {w} f o = ∑ x : D.Dom w, f (Function.update o w x) := by
  have h1 : ({w} : Finset V) = insert w ∅ := rfl
  rw [h1, sumOverSet_insert (Finset.notMem_empty w)]
  simp_rw [sumOverSet_empty]

/-- **Gate 1 Non-Character-Exposing 3-State Channel-A Transport (`gate1_realize_channelA`):**
On `walshObsGraph` (`0=B, 1=Y, 2=A, 3=L`, `0→2, 1→2, 2→3`, `0↔1, 1↔2`), for ANY finite
domain `D` with `2 ≤ |D.Dom 0|` and `2 ≤ |D.Dom 1|` and ANY parent-local
`M : CrossScopeDistrictModel walshObsGraph D`, there exists `δ > 0` such that for every
`t ∈ (0, δ)`, there exists a strictly positive `CausalModel walshObsGraph D` `N` on the
**ORIGINAL** observed alphabet `D` (zero exposed sign bits!) with `N.DomU 0 = D.Dom 0` and
`N.DomU 1 = Fin 3` realizing the exact channel-`A` smoothed kernel times `|D_L|^{-1[3 ∈ S]}`
simultaneously on **ALL** 16 scopes `S : Finset (Fin 4)`. -/
theorem gate1_realize_channelA (D : ObsDomain (Fin 4))
    (h0 : 2 ≤ Fintype.card (D.Dom 0)) (h1 : 2 ≤ Fintype.card (D.Dom 1))
    (M : CrossScopeDistrictModel walshObsGraph D) (hLoc : IsParentLocal M) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ N : CausalModel walshObsGraph D,
        N.IsPositive ∧
        N.DomU 0 = D.Dom 0 ∧
        N.DomU 1 = Fin 3 ∧
        ∀ (S : Finset (Fin 4)) (o : ObsAssign D),
          N.Q S o =
            (if (2 : Fin 4) ∈ S then
              (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M.q (S.erase 2 \ {3}) o +
                t * M.q (S \ {3}) o
            else M.q (S \ {3}) o) *
            (if (3 : Fin 4) ∈ S then 1 / (Fintype.card (D.Dom 3) : ℝ) else 1) := by
  let b₀ : D.Dom 0 := Classical.arbitrary (D.Dom 0)
  let y₀ : D.Dom 1 := Classical.arbitrary (D.Dom 1)
  let a₀ : D.Dom 2 := Classical.arbitrary (D.Dom 2)
  -- Core marginals extracted from `M`
  let p : D.Dom 0 → ℝ := fun b => M.q {0} (mkObs4 b y₀ a₀)
  let r : D.Dom 1 → ℝ := fun y => M.q {1} (mkObs4 b₀ y a₀)
  let J : D.Dom 0 → D.Dom 1 → ℝ := fun b y => M.q {0, 1} (mkObs4 b y a₀)
  let q2 : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun b y a => M.q {2} (mkObs4 b y a)
  let q12 : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun b y a => M.q {1, 2} (mkObs4 b y a)
  let q012 : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun b y a => M.q {0, 1, 2} (mkObs4 b y a)
  -- Positivity and marginal identities for `p, r, J, q2, q12, q012`
  have hp_pos : ∀ b, 0 < p b := fun b => M.pos {0} _
  have hp_ne : ∀ b, p b ≠ 0 := fun b => ne_of_gt (hp_pos b)
  have hr_pos : ∀ y, 0 < r y := fun y => M.pos {1} _
  have hJ_pos : ∀ b y, 0 < J b y := fun b y => M.pos {0, 1} _
  have hq2_pos : ∀ b y a, 0 < q2 b y a := fun b y a => M.pos {2} _
  have hp_eq : ∀ o : ObsAssign D, M.q {0} o = p (o 0) :=
    fun o => walshObs_local_0 hLoc rfl
  have hr_eq : ∀ o : ObsAssign D, M.q {1} o = r (o 1) :=
    fun o => walshObs_local_1 hLoc rfl
  have hJ_eq : ∀ o : ObsAssign D, M.q {0, 1} o = J (o 0) (o 1) :=
    fun o => walshObs_local_01 hLoc rfl rfl
  have hq2_eq : ∀ o : ObsAssign D, M.q {2} o = q2 (o 0) (o 1) (o 2) :=
    fun o => walshObs_local_sub012 hLoc (by decide) rfl rfl rfl
  have hq12_eq : ∀ o : ObsAssign D, M.q {1, 2} o = q12 (o 0) (o 1) (o 2) :=
    fun o => walshObs_local_sub012 hLoc (by decide) rfl rfl rfl
  have hq012_eq : ∀ o : ObsAssign D, M.q {0, 1, 2} o = q012 (o 0) (o 1) (o 2) :=
    fun o => walshObs_local_sub012 hLoc (by decide) rfl rfl rfl
  have hp_sum : ∑ b : D.Dom 0, p b = 1 := by
    have hm := M.ancMarginal (Finset.empty_subset {0}) (by decide) (mkObs4 b₀ y₀ a₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, walshObs_q_empty] at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro b _
    rw [hp_eq, Function.update_self]
  have hr_sum : ∑ y : D.Dom 1, r y = 1 := by
    have hm := M.ancMarginal (Finset.empty_subset {1}) (by decide) (mkObs4 b₀ y₀ a₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, walshObs_q_empty] at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro y _
    rw [hr_eq, Function.update_self]
  have hJ_sumY : ∀ b, ∑ y : D.Dom 1, J b y = p b := by
    intro b
    have hm := M.ancMarginal (by decide : ({0} : Finset (Fin 4)) ⊆ {0, 1}) (by decide)
      (mkObs4 b y₀ a₀)
    have hsd : ({0, 1} : Finset (Fin 4)) \ {0} = {1} := by decide
    rw [hsd, sumOverSet_singleton_eq, hp_eq] at hm
    change _ = p b at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro y _
    rw [hJ_eq, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), Function.update_self]
    rfl
  have hJ_sumB : ∀ y, ∑ b : D.Dom 0, J b y = r y := by
    intro y
    have hm := M.ancMarginal (by decide : ({1} : Finset (Fin 4)) ⊆ {0, 1}) (by decide)
      (mkObs4 b₀ y a₀)
    have hsd : ({0, 1} : Finset (Fin 4)) \ {1} = {0} := by decide
    rw [hsd, sumOverSet_singleton_eq, hr_eq] at hm
    change _ = r y at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro b _
    rw [hJ_eq, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
    rfl
  have hq2_sumA : ∀ b y, ∑ a : D.Dom 2, q2 b y a = 1 := by
    intro b y
    have hm := M.ancMarginal (Finset.empty_subset {2}) (by decide) (mkObs4 b y a₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, walshObs_q_empty] at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro a _
    rw [hq2_eq, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self]
    rfl
  have hq12_sumA : ∀ b y, ∑ a : D.Dom 2, q12 b y a = r y := by
    intro b y
    have hm := M.ancMarginal (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 2}) (by decide)
      (mkObs4 b y a₀)
    have hsd : ({1, 2} : Finset (Fin 4)) \ {1} = {2} := by decide
    rw [hsd, sumOverSet_singleton_eq, hr_eq] at hm
    change _ = r y at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro a _
    rw [hq12_eq, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self]
    rfl
  have hq012_sumA : ∀ b y, ∑ a : D.Dom 2, q012 b y a = J b y := by
    intro b y
    have hm := M.ancMarginal (by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2}) (by decide)
      (mkObs4 b y a₀)
    have hsd : ({0, 1, 2} : Finset (Fin 4)) \ {0, 1} = {2} := by decide
    rw [hsd, sumOverSet_singleton_eq, hJ_eq] at hm
    change _ = J b y at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro a _
    rw [hq012_eq, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self]
    rfl
  -- Step 1: Noisy-copy parameter `e ∈ (0, 1)` for `B ↔ Y` (`u₀ : D.Dom 0`)
  let Einv : ℝ := 2 + ∑ u₀ : D.Dom 0, ∑ y : D.Dom 1, (p u₀ * r y) / J u₀ y
  have hEinv_ge2 : 2 ≤ Einv := by
    dsimp only [Einv]
    have hnn : 0 ≤ ∑ u₀ : D.Dom 0, ∑ y : D.Dom 1, (p u₀ * r y) / J u₀ y :=
      Finset.sum_nonneg (fun u₀ _ => Finset.sum_nonneg (fun y _ =>
        div_nonneg (mul_nonneg (le_of_lt (hp_pos u₀)) (le_of_lt (hr_pos y)))
          (le_of_lt (hJ_pos u₀ y))))
    linarith
  have hEinv_pos : 0 < Einv := by linarith
  let e : ℝ := 1 / Einv
  have he_pos : 0 < e := one_div_pos.mpr hEinv_pos
  have he_lt1 : e < 1 := by
    dsimp only [e]
    rw [div_lt_one hEinv_pos]
    linarith
  have h1me_pos : 0 < 1 - e := by linarith
  have h1me_ne : 1 - e ≠ 0 := ne_of_gt h1me_pos
  have he_bound : ∀ u₀ y, e * r y < J u₀ y / p u₀ := by
    intro u₀ y
    have hle1 : (p u₀ * r y) / J u₀ y ≤ ∑ y' : D.Dom 1, (p u₀ * r y') / J u₀ y' :=
      Finset.single_le_sum (fun y' _ =>
        div_nonneg (mul_nonneg (le_of_lt (hp_pos u₀)) (le_of_lt (hr_pos y')))
          (le_of_lt (hJ_pos u₀ y'))) (Finset.mem_univ y)
    have hle2 : (∑ y' : D.Dom 1, (p u₀ * r y') / J u₀ y') ≤
        ∑ u₀' : D.Dom 0, ∑ y' : D.Dom 1, (p u₀' * r y') / J u₀' y' :=
      Finset.single_le_sum (fun u₀' _ => Finset.sum_nonneg (fun y' _ =>
        div_nonneg (mul_nonneg (le_of_lt (hp_pos u₀')) (le_of_lt (hr_pos y')))
          (le_of_lt (hJ_pos u₀' y')))) (Finset.mem_univ u₀)
    have hltE : (p u₀ * r y) / J u₀ y < Einv := by dsimp only [Einv]; linarith
    have hmul : p u₀ * r y < Einv * J u₀ y := (div_lt_iff₀ (hJ_pos u₀ y)).mp hltE
    rw [lt_div_iff₀ (hp_pos u₀)]
    dsimp only [e]
    rw [show (1 / Einv) * r y * p u₀ = (p u₀ * r y) / Einv by ring, div_lt_iff₀ hEinv_pos,
        mul_comm (J u₀ y) Einv]
    exact hmul
  -- Noisy-copy kernels `pB` and `R`
  let pB : D.Dom 0 → D.Dom 0 → ℝ := fun b u₀ => (1 - e) * (if b = u₀ then 1 else 0) + e * p b
  let R : D.Dom 1 → D.Dom 0 → ℝ := fun y u₀ => (J u₀ y / p u₀ - e * r y) / (1 - e)
  have hpB_pos : ∀ b u₀, 0 < pB b u₀ := fun b u₀ => by
    dsimp only [pB]
    have h1 : 0 ≤ (1 - e) * (if b = u₀ then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h2 : 0 < e * p b := mul_pos he_pos (hp_pos b)
    linarith
  have hpB_sum : ∀ u₀, ∑ b : D.Dom 0, pB b u₀ = 1 := fun u₀ => by
    dsimp only [pB]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
    have hind : ∑ b : D.Dom 0, (if b = u₀ then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single u₀]
      · rw [ite_eq_left rfl]
      · intro b _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    rw [hind]; ring
  have hR_pos : ∀ y u₀, 0 < R y u₀ := fun y u₀ =>
    div_pos (sub_pos.mpr (he_bound u₀ y)) h1me_pos
  have hR_sumY : ∀ u₀, ∑ y : D.Dom 1, R y u₀ = 1 := fun u₀ => by
    dsimp only [R]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, hJ_sumY u₀,
        div_self (hp_ne u₀), ← Finset.mul_sum, hr_sum, mul_one, div_self h1me_ne]
  have hR_marg : ∀ y, ∑ u₀ : D.Dom 0, p u₀ * R y u₀ = r y := fun y => by
    dsimp only [R]
    have hrew : ∀ u₀, p u₀ * ((J u₀ y / p u₀ - e * r y) / (1 - e)) =
        (J u₀ y - e * r y * p u₀) / (1 - e) := fun u₀ => by
      have h1 : p u₀ * (J u₀ y / p u₀) = J u₀ y := mul_div_cancel₀ _ (hp_ne u₀)
      calc p u₀ * ((J u₀ y / p u₀ - e * r y) / (1 - e))
          = (p u₀ * (J u₀ y / p u₀) - e * r y * p u₀) / (1 - e) := by ring
        _ = (J u₀ y - e * r y * p u₀) / (1 - e) := by rw [h1]
    simp_rw [hrew, ← Finset.sum_div, Finset.sum_sub_distrib, hJ_sumB y,
      ← Finset.mul_sum, hp_sum, mul_one]
    rw [show r y - e * r y = r y * (1 - e) by ring, mul_div_cancel_right₀ _ h1me_ne]
  have hpB_marg : ∀ b, ∑ u₀ : D.Dom 0, p u₀ * pB b u₀ = p b := fun b => by
    dsimp only [pB]
    have hrew : ∀ u₀, p u₀ * ((1 - e) * (if b = u₀ then (1 : ℝ) else 0) + e * p b) =
        (1 - e) * (if u₀ = b then p u₀ else 0) + e * p b * p u₀ := fun u₀ => by
      by_cases hbu : b = u₀
      · subst hbu; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · have hub : u₀ ≠ b := Ne.symm hbu
        rw [ite_eq_right hbu, ite_eq_right hub]; ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
    have hsing : ∑ u₀ : D.Dom 0, (if u₀ = b then p u₀ else 0) = p b := by
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl]
      · intro u₀ _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsing]; ring
  have hBR_joint : ∀ b y, ∑ u₀ : D.Dom 0, p u₀ * pB b u₀ * R y u₀ = J b y := fun b y => by
    dsimp only [pB]
    have hrew : ∀ u₀, p u₀ * ((1 - e) * (if b = u₀ then (1 : ℝ) else 0) + e * p b) * R y u₀ =
        (1 - e) * (if u₀ = b then p u₀ * R y u₀ else 0) + e * p b * (p u₀ * R y u₀) := fun u₀ => by
      by_cases hbu : b = u₀
      · subst hbu; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · have hub : u₀ ≠ b := Ne.symm hbu
        rw [ite_eq_right hbu, ite_eq_right hub]; ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hR_marg y]
    have hsing : ∑ u₀ : D.Dom 0, (if u₀ = b then p u₀ * R y u₀ else 0) = p b * R y b := by
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl]
      · intro u₀ _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsing]
    dsimp only [R]
    have h1 : (1 - e) * (p b * ((J b y / p b - e * r y) / (1 - e))) =
        p b * (J b y / p b) - e * p b * r y := by
      rw [show (1 - e) * (p b * ((J b y / p b - e * r y) / (1 - e))) =
          p b * ((1 - e) * ((J b y / p b - e * r y) / (1 - e))) by ring,
        mul_div_cancel₀ _ h1me_ne]
      ring
    rw [h1, mul_div_cancel₀ _ (hp_ne b)]
    ring
  -- Step 2: Zero-mean nowhere-zero modulation `k : D.Dom 0 → ℝ` (`∑ p u₀ k u₀ = 0`)
  let k : D.Dom 0 → ℝ := fun b => if b = b₀ then (1 - p b₀) / p b₀ else -1
  have hk_ne : ∀ b, k b ≠ 0 := by
    intro b
    dsimp only [k]
    by_cases hbb : b = b₀
    · rw [ite_eq_left hbb]
      have her_pos : 0 < (Finset.univ.erase b₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ]; omega
      obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp her_pos
      have hsum_er : ∑ b' ∈ Finset.univ.erase b₀, p b' = 1 - p b₀ := by
        have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ b₀)
        linarith
      have hpos_er : 0 < 1 - p b₀ := by
        rw [← hsum_er]
        have hle : p b₁ ≤ ∑ b' ∈ Finset.univ.erase b₀, p b' :=
          Finset.single_le_sum (fun b' _ => le_of_lt (hp_pos b')) hb₁
        linarith [hp_pos b₁]
      exact ne_of_gt (div_pos hpos_er (hp_pos b₀))
    · rw [ite_eq_right hbb]; norm_num
  have hk_mean : ∑ u₀ : D.Dom 0, p u₀ * k u₀ = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun u₀ => p u₀ * k u₀) (Finset.mem_univ b₀)]
    have h0term : p b₀ * k b₀ = 1 - p b₀ := by
      dsimp only [k]; rw [ite_eq_left rfl, mul_div_cancel₀ _ (hp_ne b₀)]
    have hrest : ∑ u₀ ∈ Finset.univ.erase b₀, p u₀ * k u₀ = -(1 - p b₀) := by
      have heq : ∀ u₀ ∈ Finset.univ.erase b₀, p u₀ * k u₀ = -p u₀ := fun u₀ hu₀ => by
        dsimp only [k]; rw [ite_eq_right (Finset.mem_erase.mp hu₀).1]; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_neg_distrib]
      have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ b₀)
      linarith
    rw [h0term, hrest]; ring
  have hpBk_marg : ∀ b, ∑ u₀ : D.Dom 0, p u₀ * pB b u₀ * k u₀ = (1 - e) * p b * k b := by
    intro b
    dsimp only [pB]
    have hrew : ∀ u₀, p u₀ * ((1 - e) * (if b = u₀ then (1 : ℝ) else 0) + e * p b) * k u₀ =
        (1 - e) * (if u₀ = b then p u₀ * k u₀ else 0) + e * p b * (p u₀ * k u₀) := fun u₀ => by
      by_cases hbu : b = u₀
      · subst hbu; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · have hub : u₀ ≠ b := Ne.symm hbu
        rw [ite_eq_right hbu, ite_eq_right hub]; ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hk_mean, mul_zero, add_zero]
    have hsing : ∑ u₀ : D.Dom 0, (if u₀ = b then p u₀ * k u₀ else 0) = p b * k b := by
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl]
      · intro u₀ _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsing]; ring
  -- Step 3: Zero-sum nowhere-zero perturbation `g : D.Dom 1 → ℝ` small enough for `pY > 0`
  let g₀ : D.Dom 1 → ℝ := fun y =>
    if y = y₀ then ((Fintype.card (D.Dom 1) : ℝ) - 1) else -1
  have hg₀_ne : ∀ y, g₀ y ≠ 0 := by
    intro y; dsimp only [g₀]
    by_cases hy : y = y₀
    · rw [ite_eq_left hy]
      have h2r : (2 : ℝ) ≤ (Fintype.card (D.Dom 1) : ℝ) := by exact_mod_cast h1
      linarith
    · rw [ite_eq_right hy]; norm_num
  have hg₀_sum : ∑ y : D.Dom 1, g₀ y = 0 := by
    rw [← Finset.add_sum_erase Finset.univ g₀ (Finset.mem_univ y₀)]
    have h0term : g₀ y₀ = (Fintype.card (D.Dom 1) : ℝ) - 1 := by
      dsimp only [g₀]; rw [ite_eq_left rfl]
    have hrest : ∑ y ∈ Finset.univ.erase y₀, g₀ y = -((Fintype.card (D.Dom 1) : ℝ) - 1) := by
      have heq : ∀ y ∈ Finset.univ.erase y₀, g₀ y = -1 := fun y hy => by
        dsimp only [g₀]; rw [ite_eq_right (Finset.mem_erase.mp hy).1]
      rw [Finset.sum_congr rfl heq, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, nsmul_eq_mul]
      have h1le : 1 ≤ Fintype.card (D.Dom 1) := by omega
      rw [Nat.cast_sub h1le, Nat.cast_one]; ring
    rw [h0term, hrest]; ring
  let Rinv : ℝ := 1 + ∑ u₀ : D.Dom 0, ∑ y : D.Dom 1, (R y u₀)⁻¹
  have hRinv_pos : 0 < Rinv := by
    dsimp only [Rinv]
    have hnn : 0 ≤ ∑ u₀ : D.Dom 0, ∑ y : D.Dom 1, (R y u₀)⁻¹ :=
      Finset.sum_nonneg (fun u₀ _ => Finset.sum_nonneg (fun y _ =>
        le_of_lt (inv_pos.mpr (hR_pos y u₀))))
    linarith
  let Mgk : ℝ := 1 + ∑ u₀ : D.Dom 0, ∑ y : D.Dom 1, |g₀ y| * (1 + |k u₀|)
  have hMgk_pos : 0 < Mgk := by
    dsimp only [Mgk]
    have hnn : 0 ≤ ∑ u₀ : D.Dom 0, ∑ y : D.Dom 1, |g₀ y| * (1 + |k u₀|) :=
      Finset.sum_nonneg (fun u₀ _ => Finset.sum_nonneg (fun y _ =>
        mul_nonneg (abs_nonneg _) (by linarith [abs_nonneg (k u₀)])))
    linarith
  let epsG : ℝ := 1 / (2 * Rinv * Mgk)
  have hepsG_pos : 0 < epsG := one_div_pos.mpr (by positivity)
  let g : D.Dom 1 → ℝ := fun y => epsG * g₀ y
  have hg_ne : ∀ y, g y ≠ 0 := fun y => mul_ne_zero (ne_of_gt hepsG_pos) (hg₀_ne y)
  have hg_sum : ∑ y : D.Dom 1, g y = 0 := by
    dsimp only [g]; rw [← Finset.mul_sum, hg₀_sum, mul_zero]
  have hg_small : ∀ u₀ y, |g y| * (1 + |k u₀|) < R y u₀ := by
    intro u₀ y
    have hle1 : |g₀ y| * (1 + |k u₀|) ≤ ∑ y' : D.Dom 1, |g₀ y'| * (1 + |k u₀|) :=
      Finset.single_le_sum (f := fun y' => |g₀ y'| * (1 + |k u₀|)) (fun y' _ =>
        mul_nonneg (abs_nonneg _) (by linarith [abs_nonneg (k u₀)])) (Finset.mem_univ y)
    have hle2 : (∑ y' : D.Dom 1, |g₀ y'| * (1 + |k u₀|)) ≤
        ∑ u₀' : D.Dom 0, ∑ y' : D.Dom 1, |g₀ y'| * (1 + |k u₀'|) :=
      Finset.single_le_sum (f := fun u₀' => ∑ y' : D.Dom 1, |g₀ y'| * (1 + |k u₀'|))
        (fun u₀' _ => Finset.sum_nonneg (fun y' _ =>
          mul_nonneg (abs_nonneg _) (by linarith [abs_nonneg (k u₀')]))) (Finset.mem_univ u₀)
    have hltM : |g₀ y| * (1 + |k u₀|) < Mgk := by dsimp only [Mgk]; linarith
    have hRle1 : (R y u₀)⁻¹ ≤ ∑ y' : D.Dom 1, (R y' u₀)⁻¹ :=
      Finset.single_le_sum (fun y' _ => le_of_lt (inv_pos.mpr (hR_pos y' u₀))) (Finset.mem_univ y)
    have hRle2 : (∑ y' : D.Dom 1, (R y' u₀)⁻¹) ≤
        ∑ u₀' : D.Dom 0, ∑ y' : D.Dom 1, (R y' u₀')⁻¹ :=
      Finset.single_le_sum (fun u₀' _ => Finset.sum_nonneg (fun y' _ =>
        le_of_lt (inv_pos.mpr (hR_pos y' u₀')))) (Finset.mem_univ u₀)
    have hRlt : (R y u₀)⁻¹ < Rinv := by dsimp only [Rinv]; linarith
    have h1_lt : 1 < Rinv * R y u₀ := by
      have hmul := mul_lt_mul_of_pos_right hRlt (hR_pos y u₀)
      rwa [inv_mul_cancel₀ (ne_of_gt (hR_pos y u₀))] at hmul
    have habs_g : |g y| = epsG * |g₀ y| := by
      dsimp only [g]; rw [abs_mul, abs_of_pos hepsG_pos]
    rw [habs_g, mul_assoc]
    have h1 : epsG * (|g₀ y| * (1 + |k u₀|)) < epsG * Mgk :=
      mul_lt_mul_of_pos_left hltM hepsG_pos
    have h2 : epsG * Mgk = 1 / (2 * Rinv) := by
      dsimp only [epsG]
      rw [div_mul_eq_mul_div, mul_div_mul_right 1 (2 * Rinv) (ne_of_gt hMgk_pos)]
    have h3 : 1 / (2 * Rinv) < R y u₀ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Rinv)]
      have hrew : R y u₀ * (2 * Rinv) = 2 * (Rinv * R y u₀) := by ring
      linarith
    linarith
  -- Step 4: `t`-independent residual slopes `aSlope, bSlope` for `A = 2`
  let aSlope : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ :=
    fun b y a => (q12 b y a - r y * q2 b y a) / g y
  let bSlope : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ :=
    fun b y a =>
      ((q012 b y a / p b - (J b y / p b) * q2 b y a) / g y - aSlope b y a) / ((1 - e) * k b)
  have haSlope_sum : ∀ b y, ∑ a : D.Dom 2, aSlope b y a = 0 := fun b y => by
    dsimp only [aSlope]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hq12_sumA b y, ← Finset.mul_sum,
        hq2_sumA b y, mul_one, sub_self, zero_div]
  have hbSlope_sum : ∀ b y, ∑ a : D.Dom 2, bSlope b y a = 0 := fun b y => by
    dsimp only [bSlope]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, haSlope_sum b y, sub_zero,
        ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, hq012_sumA b y,
        ← Finset.mul_sum, hq2_sumA b y, mul_one, sub_self, zero_div, zero_div]
  let K : ℝ := 1 + ∑ b : D.Dom 0, ∑ y : D.Dom 1, ∑ a : D.Dom 2, (|aSlope b y a| + |bSlope b y a|)
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hnn : 0 ≤ ∑ b : D.Dom 0, ∑ y : D.Dom 1, ∑ a : D.Dom 2, (|aSlope b y a| + |bSlope b y a|) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _))))
    linarith
  have hK_bound : ∀ b y a, |aSlope b y a| + |bSlope b y a| ≤ K := by
    intro b y a
    have h1 : |aSlope b y a| + |bSlope b y a| ≤
        ∑ a' : D.Dom 2, (|aSlope b y a'| + |bSlope b y a'|) :=
      Finset.single_le_sum (f := fun a' => |aSlope b y a'| + |bSlope b y a'|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)
    have h2 : (∑ a' : D.Dom 2, (|aSlope b y a'| + |bSlope b y a'|)) ≤
        ∑ y' : D.Dom 1, ∑ a' : D.Dom 2, (|aSlope b y' a'| + |bSlope b y' a'|) :=
      Finset.single_le_sum (f := fun y' => ∑ a' : D.Dom 2, (|aSlope b y' a'| + |bSlope b y' a'|))
        (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          add_nonneg (abs_nonneg _) (abs_nonneg _))) (Finset.mem_univ y)
    have h3 : (∑ y' : D.Dom 1, ∑ a' : D.Dom 2, (|aSlope b y' a'| + |bSlope b y' a'|)) ≤
        ∑ b' : D.Dom 0, ∑ y' : D.Dom 1, ∑ a' : D.Dom 2, (|aSlope b' y' a'| + |bSlope b' y' a'|) :=
      Finset.single_le_sum
        (f := fun b' => ∑ y' : D.Dom 1, ∑ a' : D.Dom 2, (|aSlope b' y' a'| + |bSlope b' y' a'|))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          add_nonneg (abs_nonneg _) (abs_nonneg _)))) (Finset.mem_univ b)
    dsimp only [K]; linarith
  have hcard2_pos : (0 : ℝ) < (Fintype.card (D.Dom 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard3_pos : (0 : ℝ) < (Fintype.card (D.Dom 3) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := min ((1 : ℝ) / 2) (1 / (6 * (Fintype.card (D.Dom 2) : ℝ) * K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  intro t ht_pos ht_lt
  have ht_half : t < 1 / 2 := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht_K : t < 1 / (6 * (Fintype.card (D.Dom 2) : ℝ) * K) :=
    lt_of_lt_of_le ht_lt (min_le_right _ _)
  -- Define vertex kernels for `N`
  let pY : D.Dom 1 → D.Dom 0 → Fin 3 → ℝ := fun y u₀ u₁ =>
    match u₁ with
    | ⟨0, _⟩ => R y u₀ - g y * (1 + k u₀)
    | ⟨1, _⟩ => R y u₀ + g y
    | ⟨2, _⟩ => R y u₀ + g y * k u₀
  let cA : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun b y a =>
    (1 - t) / (Fintype.card (D.Dom 2) : ℝ) + t * q2 b y a
  let pA : D.Dom 0 → D.Dom 1 → D.Dom 2 → Fin 3 → ℝ := fun b y a u₁ =>
    match u₁ with
    | ⟨0, _⟩ => cA b y a - t * aSlope b y a - t * bSlope b y a
    | ⟨1, _⟩ => cA b y a + 2 * (t * aSlope b y a) - t * bSlope b y a
    | ⟨2, _⟩ => cA b y a - t * aSlope b y a + 2 * (t * bSlope b y a)
  have hpY_pos : ∀ y u₀ u₁, 0 < pY y u₀ u₁ := by
    intro y u₀ u₁
    have hsm := hg_small u₀ y
    have hgk_abs : |g y * (1 + k u₀)| ≤ |g y| * (1 + |k u₀|) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using abs_add_le (1 : ℝ) (k u₀)) (abs_nonneg _)
    have hg_abs : |g y| ≤ |g y| * (1 + |k u₀|) := by
      have : 0 ≤ |g y| * |k u₀| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [mul_add, mul_one]; linarith
    have hgk2_abs : |g y * k u₀| ≤ |g y| * (1 + |k u₀|) := by
      rw [abs_mul, mul_add, mul_one]
      linarith [abs_nonneg (g y)]
    fin_cases u₁
    · show 0 < R y u₀ - g y * (1 + k u₀)
      linarith [(abs_le.mp hgk_abs).2]
    · show 0 < R y u₀ + g y
      linarith [(abs_le.mp hg_abs).1]
    · show 0 < R y u₀ + g y * k u₀
      linarith [(abs_le.mp hgk2_abs).1]
  have hpY_sum : ∀ u₀ u₁, ∑ y : D.Dom 1, pY y u₀ u₁ = 1 := by
    intro u₀ u₁
    fin_cases u₁
    · change ∑ y : D.Dom 1, (R y u₀ - g y * (1 + k u₀)) = 1
      rw [Finset.sum_sub_distrib, hR_sumY u₀, ← Finset.sum_mul, hg_sum, zero_mul, sub_zero]
    · change ∑ y : D.Dom 1, (R y u₀ + g y) = 1
      rw [Finset.sum_add_distrib, hR_sumY u₀, hg_sum, add_zero]
    · change ∑ y : D.Dom 1, (R y u₀ + g y * k u₀) = 1
      rw [Finset.sum_add_distrib, hR_sumY u₀, ← Finset.sum_mul, hg_sum, zero_mul, add_zero]
  have hpA_pos : ∀ b y a u₁, 0 < pA b y a u₁ := by
    intro b y a u₁
    have hbase : 1 / (2 * (Fintype.card (D.Dom 2) : ℝ)) < cA b y a := by
      dsimp only [cA]
      have h1 : 1 / (2 * (Fintype.card (D.Dom 2) : ℝ)) < (1 - t) / (Fintype.card (D.Dom 2) : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hcard2_pos]
        have h2t : (1 : ℝ) < (1 - t) * 2 := by linarith
        have hm := mul_lt_mul_of_pos_right h2t hcard2_pos
        calc 1 * (Fintype.card (D.Dom 2) : ℝ)
            < (1 - t) * 2 * (Fintype.card (D.Dom 2) : ℝ) := hm
          _ = (1 - t) * (2 * (Fintype.card (D.Dom 2) : ℝ)) := by ring
      have h2 : 0 < t * q2 b y a := mul_pos ht_pos (hq2_pos b y a)
      linarith
    have h3tK : 3 * (t * K) < 1 / (2 * (Fintype.card (D.Dom 2) : ℝ)) := by
      have hm := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (Fintype.card (D.Dom 2) : ℝ) * K)).mp ht_K
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Fintype.card (D.Dom 2) : ℝ))]
      calc 3 * (t * K) * (2 * (Fintype.card (D.Dom 2) : ℝ))
          = t * (6 * (Fintype.card (D.Dom 2) : ℝ) * K) := by ring
        _ < 1 := hm
    have hKb := hK_bound b y a
    have ha_le : |aSlope b y a| ≤ K := by linarith [abs_nonneg (bSlope b y a)]
    have hb_le : |bSlope b y a| ≤ K := by linarith [abs_nonneg (aSlope b y a)]
    have ha_b := abs_le.mp ha_le
    have hb_b := abs_le.mp hb_le
    have htK_pos : 0 < t * K := mul_pos ht_pos hK_pos
    fin_cases u₁
    · show 0 < cA b y a - t * aSlope b y a - t * bSlope b y a
      have h1 : t * aSlope b y a ≤ t * K := mul_le_mul_of_nonneg_left ha_b.2 (le_of_lt ht_pos)
      have h2 : t * bSlope b y a ≤ t * K := mul_le_mul_of_nonneg_left hb_b.2 (le_of_lt ht_pos)
      linarith
    · show 0 < cA b y a + 2 * (t * aSlope b y a) - t * bSlope b y a
      have h1 : -(t * K) ≤ t * aSlope b y a := by
        have := mul_le_mul_of_nonneg_left ha_b.1 (le_of_lt ht_pos); linarith
      have h2 : t * bSlope b y a ≤ t * K := mul_le_mul_of_nonneg_left hb_b.2 (le_of_lt ht_pos)
      linarith
    · show 0 < cA b y a - t * aSlope b y a + 2 * (t * bSlope b y a)
      have h1 : t * aSlope b y a ≤ t * K := mul_le_mul_of_nonneg_left ha_b.2 (le_of_lt ht_pos)
      have h2 : -(t * K) ≤ t * bSlope b y a := by
        have := mul_le_mul_of_nonneg_left hb_b.1 (le_of_lt ht_pos); linarith
      linarith
  have hcA_sum : ∀ b y, ∑ a : D.Dom 2, cA b y a = 1 := fun b y => by
    dsimp only [cA]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hq2_sumA b y, mul_one, mul_div_cancel₀ _ (ne_of_gt hcard2_pos)]
    ring
  have hpA_sum : ∀ b y u₁, ∑ a : D.Dom 2, pA b y a u₁ = 1 := by
    intro b y u₁
    have hta : ∑ a : D.Dom 2, t * aSlope b y a = 0 := by
      rw [← Finset.mul_sum, haSlope_sum b y, mul_zero]
    have htb : ∑ a : D.Dom 2, t * bSlope b y a = 0 := by
      rw [← Finset.mul_sum, hbSlope_sum b y, mul_zero]
    fin_cases u₁
    · change ∑ a : D.Dom 2, (cA b y a - t * aSlope b y a - t * bSlope b y a) = 1
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcA_sum b y, hta, htb]; ring
    · change ∑ a : D.Dom 2, (cA b y a + 2 * (t * aSlope b y a) - t * bSlope b y a) = 1
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hcA_sum b y,
          ← Finset.mul_sum, hta, htb]; ring
    · change ∑ a : D.Dom 2, (cA b y a - t * aSlope b y a + 2 * (t * bSlope b y a)) = 1
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcA_sum b y,
          hta, ← Finset.mul_sum, htb]; ring
  -- Construct `N : CausalModel walshObsGraph D`
  let N : CausalModel walshObsGraph D :=
    { DomU := fun u => match u with | ⟨0, _⟩ => D.Dom 0 | ⟨1, _⟩ => Fin 3
      finU := fun u => match u with | ⟨0, _⟩ => D.fin 0 | ⟨1, _⟩ => inferInstance
      decU := fun u => match u with | ⟨0, _⟩ => D.dec 0 | ⟨1, _⟩ => inferInstance
      nonemptyU := fun u => match u with | ⟨0, _⟩ => D.nonempty 0 | ⟨1, _⟩ => ⟨0⟩
      pU := fun u => match u with
        | ⟨0, _⟩ => fun u₀ => p u₀
        | ⟨1, _⟩ => fun _ => (1 : ℝ) / 3
      pU_nonneg := fun u => match u with
        | ⟨0, _⟩ => fun x => le_of_lt (hp_pos x)
        | ⟨1, _⟩ => fun _ => by norm_num
      pU_sum_one := fun u => match u with
        | ⟨0, _⟩ => hp_sum
        | ⟨1, _⟩ => by
            show ∑ _ : Fin 3, ((1 : ℝ) / 3) = 1
            rw [Fin.sum_univ_three]; norm_num
      pV := fun v o l => match v with
        | ⟨0, _⟩ => pB (o 0) (l 0)
        | ⟨1, _⟩ => pY (o 1) (l 0) (l 1)
        | ⟨2, _⟩ => pA (o 0) (o 1) (o 2) (l 1)
        | ⟨3, _⟩ => 1 / (Fintype.card (D.Dom 3) : ℝ)
      pV_nonneg := fun v o l => match v with
        | ⟨0, _⟩ => le_of_lt (hpB_pos _ _)
        | ⟨1, _⟩ => le_of_lt (hpY_pos _ _ _)
        | ⟨2, _⟩ => le_of_lt (hpA_pos _ _ _ _)
        | ⟨3, _⟩ => le_of_lt (one_div_pos.mpr hcard3_pos)
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => match v with
        | ⟨0, _⟩ => by
            have hv0 : o₁ 0 = o₂ 0 := hv
            have hl0 : l₁ 0 = l₂ 0 := hlat 0 (Or.inl rfl)
            show pB (o₁ 0) (l₁ 0) = pB (o₂ 0) (l₂ 0)
            rw [hv0, hl0]
        | ⟨1, _⟩ => by
            have hv1 : o₁ 1 = o₂ 1 := hv
            have hl0 : l₁ 0 = l₂ 0 := hlat 0 (Or.inr rfl)
            have hl1 : l₁ 1 = l₂ 1 := hlat 1 (Or.inl rfl)
            show pY (o₁ 1) (l₁ 0) (l₁ 1) = pY (o₂ 1) (l₂ 0) (l₂ 1)
            rw [hv1, hl0, hl1]
        | ⟨2, _⟩ => by
            have hv2 : o₁ 2 = o₂ 2 := hv
            have ho0 : o₁ 0 = o₂ 0 := hdir 0 (Or.inl ⟨rfl, rfl⟩)
            have ho1 : o₁ 1 = o₂ 1 := hdir 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
            have hl1 : l₁ 1 = l₂ 1 := hlat 1 (Or.inr rfl)
            show pA (o₁ 0) (o₁ 1) (o₁ 2) (l₁ 1) = pA (o₂ 0) (o₂ 1) (o₂ 2) (l₂ 1)
            rw [ho0, ho1, hv2, hl1]
        | ⟨3, _⟩ => rfl
      pV_sum_one := fun v o l => match v with
        | ⟨0, _⟩ => by
            show ∑ val : D.Dom 0, pB (Function.update o 0 val 0) (l 0) = 1
            simp_rw [Function.update_self]; exact hpB_sum (l 0)
        | ⟨1, _⟩ => by
            show ∑ val : D.Dom 1, pY (Function.update o 1 val 1) (l 0) (l 1) = 1
            simp_rw [Function.update_self]; exact hpY_sum (l 0) (l 1)
        | ⟨2, _⟩ => by
            show ∑ val : D.Dom 2,
                pA (Function.update o 2 val 0) (Function.update o 2 val 1)
                  (Function.update o 2 val 2) (l 1) = 1
            simp_rw [Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
            exact hpA_sum (o 0) (o 1) (l 1)
        | ⟨3, _⟩ => by
            show ∑ _ : D.Dom 3, (1 / (Fintype.card (D.Dom 3) : ℝ)) = 1
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_div_cancel₀ _ (ne_of_gt hcard3_pos)] }
  -- Positivity of `N`
  have hN_pos : N.IsPositive :=
    isPositive_of_pos
      (fun u => match u with
        | ⟨0, _⟩ => fun x => hp_pos x
        | ⟨1, _⟩ => fun _ => by show (0 : ℝ) < 1 / 3; norm_num)
      (fun v o l => match v with
        | ⟨0, _⟩ => hpB_pos _ _
        | ⟨1, _⟩ => hpY_pos _ _ _
        | ⟨2, _⟩ => hpA_pos _ _ _ _
        | ⟨3, _⟩ => one_div_pos.mpr hcard3_pos)
  -- Helper: evaluate `N.Q S o` as a double sum over `u₀ : D.Dom 0` and `u₁ : Fin 3`
  have hQ_expand : ∀ (S : Finset (Fin 4)) (o : ObsAssign D),
      N.Q S o = ∑ u₀ : D.Dom 0, ∑ u₁ : Fin 3,
        (∏ v ∈ S, N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) * (p u₀ * ((1 : ℝ) / 3)) := by
    intro S o
    unfold CausalModel.Q
    rw [@sum_fin2_dep N.DomU N.finU]
    apply Finset.sum_congr rfl; intro u₀ _
    apply Finset.sum_congr rfl; intro u₁ _
    rw [Fin.prod_univ_two]
    rfl
  -- Factor out `3 = L` from `N.Q S o`
  have hQ_split3 : ∀ (S : Finset (Fin 4)) (o : ObsAssign D),
      N.Q S o = N.Q (S \ {3}) o *
        (if (3 : Fin 4) ∈ S then 1 / (Fintype.card (D.Dom 3) : ℝ) else 1) := by
    intro S o
    by_cases h3 : (3 : Fin 4) ∈ S
    · rw [ite_eq_left h3, hQ_expand S o, hQ_expand (S \ {3}) o, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u₀ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u₁ _
      have hS_eq : S = insert 3 (S \ {3}) := by
        ext v; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hv : v = 3
        · subst hv; simp [h3]
        · simp [hv]
      have hnot3 : (3 : Fin 4) ∉ S \ {3} := by simp
      conv_lhs => rw [hS_eq, Finset.prod_insert hnot3]
      show (1 / (Fintype.card (D.Dom 3) : ℝ)) *
          (∏ v ∈ S \ {3}, N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) *
          (p u₀ * (1 / 3)) = _
      ring
    · rw [ite_eq_right h3, mul_one]
      have hS_eq : S \ {3} = S := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · intro hv; exact ⟨hv, fun h => h3 (h ▸ hv)⟩
      rw [hS_eq]
  -- Evaluate all 8 core subsets `S₀ ⊆ {0, 1, 2}`
  have hQ_0 : ∀ o : ObsAssign D, N.Q {0} o = M.q {0} o := by
    intro o
    rw [hQ_expand {0} o, hp_eq o]
    have hstep : ∀ u₀, ∑ u₁ : Fin 3,
        (∏ v ∈ ({0} : Finset (Fin 4)), N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) *
          (p u₀ * (1 / 3)) =
        p u₀ * pB (o 0) u₀ := fun u₀ => by
      rw [Fin.sum_univ_three]
      simp only [Finset.prod_singleton]
      show pB (o 0) u₀ * (p u₀ * (1 / 3)) + pB (o 0) u₀ * (p u₀ * (1 / 3)) +
          pB (o 0) u₀ * (p u₀ * (1 / 3)) = p u₀ * pB (o 0) u₀
      ring
    simp_rw [hstep]
    exact hpB_marg (o 0)
  have hQ_1 : ∀ o : ObsAssign D, N.Q {1} o = M.q {1} o := by
    intro o
    rw [hQ_expand {1} o, hr_eq o]
    have hstep : ∀ u₀, ∑ u₁ : Fin 3,
        (∏ v ∈ ({1} : Finset (Fin 4)), N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) *
          (p u₀ * (1 / 3)) =
        p u₀ * R (o 1) u₀ := fun u₀ => by
      rw [Fin.sum_univ_three]
      simp only [Finset.prod_singleton]
      show (R (o 1) u₀ - g (o 1) * (1 + k u₀)) * (p u₀ * (1 / 3)) +
          (R (o 1) u₀ + g (o 1)) * (p u₀ * (1 / 3)) +
          (R (o 1) u₀ + g (o 1) * k u₀) * (p u₀ * (1 / 3)) = p u₀ * R (o 1) u₀
      ring
    simp_rw [hstep]
    exact hR_marg (o 1)
  have hQ_01 : ∀ o : ObsAssign D, N.Q {0, 1} o = M.q {0, 1} o := by
    intro o
    rw [hQ_expand {0, 1} o, hJ_eq o]
    have hstep : ∀ u₀, ∑ u₁ : Fin 3,
        (∏ v ∈ ({0, 1} : Finset (Fin 4)), N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) *
          (p u₀ * (1 / 3)) =
        p u₀ * pB (o 0) u₀ * R (o 1) u₀ := fun u₀ => by
      rw [Fin.sum_univ_three]
      simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
        Finset.prod_singleton]
      show pB (o 0) u₀ * (R (o 1) u₀ - g (o 1) * (1 + k u₀)) * (p u₀ * (1 / 3)) +
          pB (o 0) u₀ * (R (o 1) u₀ + g (o 1)) * (p u₀ * (1 / 3)) +
          pB (o 0) u₀ * (R (o 1) u₀ + g (o 1) * k u₀) * (p u₀ * (1 / 3)) =
          p u₀ * pB (o 0) u₀ * R (o 1) u₀
      ring
    simp_rw [hstep]
    exact hBR_joint (o 0) (o 1)
  have hQ_2 : ∀ o : ObsAssign D,
      N.Q {2} o = (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M.q ∅ o + t * M.q {2} o := by
    intro o
    rw [hQ_expand {2} o, walshObs_q_empty M o, mul_one, hq2_eq o]
    have hstep : ∀ u₀, ∑ u₁ : Fin 3,
        (∏ v ∈ ({2} : Finset (Fin 4)), N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) *
          (p u₀ * (1 / 3)) =
        p u₀ * cA (o 0) (o 1) (o 2) := fun u₀ => by
      rw [Fin.sum_univ_three]
      simp only [Finset.prod_singleton]
      show (cA (o 0) (o 1) (o 2) - t * aSlope (o 0) (o 1) (o 2) - t * bSlope (o 0) (o 1) (o 2)) *
            (p u₀ * (1 / 3)) +
          (cA (o 0) (o 1) (o 2) + 2 * (t * aSlope (o 0) (o 1) (o 2)) - t * bSlope (o 0) (o 1) (o 2)) *
            (p u₀ * (1 / 3)) +
          (cA (o 0) (o 1) (o 2) - t * aSlope (o 0) (o 1) (o 2) + 2 * (t * bSlope (o 0) (o 1) (o 2))) *
            (p u₀ * (1 / 3)) = p u₀ * cA (o 0) (o 1) (o 2)
      ring
    simp_rw [hstep, ← Finset.sum_mul, hp_sum, one_mul]
    rfl
  have hQ_02 : ∀ o : ObsAssign D,
      N.Q {0, 2} o = (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M.q {0} o + t * M.q {0, 2} o := by
    intro o
    rw [hQ_expand {0, 2} o, walshObs_q_02_factor M o, hp_eq o, hq2_eq o]
    have hstep : ∀ u₀, ∑ u₁ : Fin 3,
        (∏ v ∈ ({0, 2} : Finset (Fin 4)), N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) *
          (p u₀ * (1 / 3)) =
        (p u₀ * pB (o 0) u₀) * cA (o 0) (o 1) (o 2) := fun u₀ => by
      rw [Fin.sum_univ_three]
      simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        Finset.prod_singleton]
      show pB (o 0) u₀ *
            (cA (o 0) (o 1) (o 2) - t * aSlope (o 0) (o 1) (o 2) - t * bSlope (o 0) (o 1) (o 2)) *
            (p u₀ * (1 / 3)) +
          pB (o 0) u₀ *
            (cA (o 0) (o 1) (o 2) + 2 * (t * aSlope (o 0) (o 1) (o 2)) - t * bSlope (o 0) (o 1) (o 2)) *
            (p u₀ * (1 / 3)) +
          pB (o 0) u₀ *
            (cA (o 0) (o 1) (o 2) - t * aSlope (o 0) (o 1) (o 2) + 2 * (t * bSlope (o 0) (o 1) (o 2))) *
            (p u₀ * (1 / 3)) = (p u₀ * pB (o 0) u₀) * cA (o 0) (o 1) (o 2)
      ring
    simp_rw [hstep, ← Finset.sum_mul, hpB_marg (o 0)]
    dsimp only [cA]; ring
  have hQ_12 : ∀ o : ObsAssign D,
      N.Q {1, 2} o = (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M.q {1} o + t * M.q {1, 2} o := by
    intro o
    rw [hQ_expand {1, 2} o, hr_eq o, hq12_eq o, Finset.sum_comm]
    have hprod : ∀ u₁ u₀,
        (∏ v ∈ ({1, 2} : Finset (Fin 4)), N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) *
          (p u₀ * (1 / 3)) =
        (p u₀ * pY (o 1) u₀ u₁) * (pA (o 0) (o 1) (o 2) u₁ / 3) := fun u₁ u₀ => by
      rw [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.prod_singleton]
      show pY (o 1) u₀ u₁ * pA (o 0) (o 1) (o 2) u₁ * (p u₀ * (1 / 3)) = _
      ring
    simp_rw [hprod, ← Finset.sum_mul]
    rw [Fin.sum_univ_three]
    have hs0 : ∑ u₀ : D.Dom 0, p u₀ * pY (o 1) u₀ 0 = r (o 1) - g (o 1) * (1 + 0) := by
      have hrew : ∀ u₀, p u₀ * pY (o 1) u₀ 0 =
          p u₀ * R (o 1) u₀ - g (o 1) * p u₀ - g (o 1) * (p u₀ * k u₀) := fun u₀ => by
        show p u₀ * (R (o 1) u₀ - g (o 1) * (1 + k u₀)) = _; ring
      simp_rw [hrew]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hR_marg (o 1),
          ← Finset.mul_sum, hp_sum, ← Finset.mul_sum, hk_mean]
      ring
    have hs1 : ∑ u₀ : D.Dom 0, p u₀ * pY (o 1) u₀ 1 = r (o 1) + g (o 1) := by
      have hrew : ∀ u₀, p u₀ * pY (o 1) u₀ 1 = p u₀ * R (o 1) u₀ + g (o 1) * p u₀ := fun u₀ => by
        show p u₀ * (R (o 1) u₀ + g (o 1)) = _; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, hR_marg (o 1), ← Finset.mul_sum, hp_sum]; ring
    have hs2 : ∑ u₀ : D.Dom 0, p u₀ * pY (o 1) u₀ 2 = r (o 1) + g (o 1) * 0 := by
      have hrew : ∀ u₀, p u₀ * pY (o 1) u₀ 2 = p u₀ * R (o 1) u₀ + g (o 1) * (p u₀ * k u₀) :=
        fun u₀ => by show p u₀ * (R (o 1) u₀ + g (o 1) * k u₀) = _; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, hR_marg (o 1), ← Finset.mul_sum, hk_mean]
    rw [hs0, hs1, hs2]
    have hmom := categorical_three_moment (r (o 1)) (cA (o 0) (o 1) (o 2)) (g (o 1)) 0
      (t * aSlope (o 0) (o 1) (o 2)) (t * bSlope (o 0) (o 1) (o 2))
    have hcomb :
        (r (o 1) - g (o 1) * (1 + 0)) * (pA (o 0) (o 1) (o 2) 0 / 3) +
        (r (o 1) + g (o 1)) * (pA (o 0) (o 1) (o 2) 1 / 3) +
        (r (o 1) + g (o 1) * 0) * (pA (o 0) (o 1) (o 2) 2 / 3) =
        r (o 1) * cA (o 0) (o 1) (o 2) + g (o 1) * (t * aSlope (o 0) (o 1) (o 2)) := by
      have h1 :
          (r (o 1) - g (o 1) * (1 + 0)) * (pA (o 0) (o 1) (o 2) 0 / 3) +
          (r (o 1) + g (o 1)) * (pA (o 0) (o 1) (o 2) 1 / 3) +
          (r (o 1) + g (o 1) * 0) * (pA (o 0) (o 1) (o 2) 2 / 3) =
          ((r (o 1) - g (o 1) * (1 + 0)) *
            (cA (o 0) (o 1) (o 2) - t * aSlope (o 0) (o 1) (o 2) - t * bSlope (o 0) (o 1) (o 2)) +
          (r (o 1) + g (o 1)) *
            (cA (o 0) (o 1) (o 2) + 2 * (t * aSlope (o 0) (o 1) (o 2)) - t * bSlope (o 0) (o 1) (o 2)) +
          (r (o 1) + g (o 1) * 0) *
            (cA (o 0) (o 1) (o 2) - t * aSlope (o 0) (o 1) (o 2) + 2 * (t * bSlope (o 0) (o 1) (o 2)))) / 3 := by
        show _ = _; ring
      rw [h1, hmom]; ring
    rw [hcomb]
    have hsolve := (gate1_residual_solve (r (o 1)) (J (o 0) (o 1) / p (o 0))
      (cA (o 0) (o 1) (o 2))
      ((1 - t) / (Fintype.card (D.Dom 2) : ℝ) * r (o 1) + t * q12 (o 0) (o 1) (o 2))
      (((1 - t) / (Fintype.card (D.Dom 2) : ℝ) * J (o 0) (o 1) + t * q012 (o 0) (o 1) (o 2)) / p (o 0))
      (g (o 1)) ((1 - e) * k (o 0)) (hg_ne (o 1)) (mul_ne_zero h1me_ne (hk_ne (o 0)))).1
    have ha_eq :
        (((1 - t) / (Fintype.card (D.Dom 2) : ℝ) * r (o 1) + t * q12 (o 0) (o 1) (o 2)) -
          r (o 1) * cA (o 0) (o 1) (o 2)) / g (o 1) = t * aSlope (o 0) (o 1) (o 2) := by
      dsimp only [cA, aSlope]; ring
    rw [← ha_eq]; exact hsolve
  have hQ_012 : ∀ o : ObsAssign D,
      N.Q {0, 1, 2} o =
        (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M.q {0, 1} o + t * M.q {0, 1, 2} o := by
    intro o
    rw [hQ_expand {0, 1, 2} o, hJ_eq o, hq012_eq o, Finset.sum_comm]
    have hprod : ∀ u₁ u₀,
        (∏ v ∈ ({0, 1, 2} : Finset (Fin 4)), N.pV v o (mkLat2Dep (DomU := N.DomU) u₀ u₁)) *
          (p u₀ * (1 / 3)) =
        (p u₀ * pB (o 0) u₀ * pY (o 1) u₀ u₁) * (pA (o 0) (o 1) (o 2) u₁ / 3) := fun u₁ u₀ => by
      rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.prod_singleton]
      show pB (o 0) u₀ * (pY (o 1) u₀ u₁ * pA (o 0) (o 1) (o 2) u₁) * (p u₀ * (1 / 3)) = _
      ring
    simp_rw [hprod, ← Finset.sum_mul]
    rw [Fin.sum_univ_three]
    have hs0 : ∑ u₀ : D.Dom 0, p u₀ * pB (o 0) u₀ * pY (o 1) u₀ 0 =
        J (o 0) (o 1) - (p (o 0) * g (o 1)) * (1 + (1 - e) * k (o 0)) := by
      have hrew : ∀ u₀, p u₀ * pB (o 0) u₀ * pY (o 1) u₀ 0 =
          p u₀ * pB (o 0) u₀ * R (o 1) u₀ - g (o 1) * (p u₀ * pB (o 0) u₀) -
            g (o 1) * (p u₀ * pB (o 0) u₀ * k u₀) := fun u₀ => by
        show p u₀ * pB (o 0) u₀ * (R (o 1) u₀ - g (o 1) * (1 + k u₀)) = _; ring
      simp_rw [hrew]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hBR_joint (o 0) (o 1),
          ← Finset.mul_sum, hpB_marg (o 0), ← Finset.mul_sum, hpBk_marg (o 0)]
      ring
    have hs1 : ∑ u₀ : D.Dom 0, p u₀ * pB (o 0) u₀ * pY (o 1) u₀ 1 =
        J (o 0) (o 1) + p (o 0) * g (o 1) := by
      have hrew : ∀ u₀, p u₀ * pB (o 0) u₀ * pY (o 1) u₀ 1 =
          p u₀ * pB (o 0) u₀ * R (o 1) u₀ + g (o 1) * (p u₀ * pB (o 0) u₀) := fun u₀ => by
        show p u₀ * pB (o 0) u₀ * (R (o 1) u₀ + g (o 1)) = _; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, hBR_joint (o 0) (o 1), ← Finset.mul_sum, hpB_marg (o 0)]; ring
    have hs2 : ∑ u₀ : D.Dom 0, p u₀ * pB (o 0) u₀ * pY (o 1) u₀ 2 =
        J (o 0) (o 1) + (p (o 0) * g (o 1)) * ((1 - e) * k (o 0)) := by
      have hrew : ∀ u₀, p u₀ * pB (o 0) u₀ * pY (o 1) u₀ 2 =
          p u₀ * pB (o 0) u₀ * R (o 1) u₀ + g (o 1) * (p u₀ * pB (o 0) u₀ * k u₀) := fun u₀ => by
        show p u₀ * pB (o 0) u₀ * (R (o 1) u₀ + g (o 1) * k u₀) = _; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, hBR_joint (o 0) (o 1), ← Finset.mul_sum, hpBk_marg (o 0)]; ring
    rw [hs0, hs1, hs2]
    have hmom := categorical_three_moment (J (o 0) (o 1)) (cA (o 0) (o 1) (o 2))
      (p (o 0) * g (o 1)) ((1 - e) * k (o 0))
      (t * aSlope (o 0) (o 1) (o 2)) (t * bSlope (o 0) (o 1) (o 2))
    have hcomb :
        (J (o 0) (o 1) - (p (o 0) * g (o 1)) * (1 + (1 - e) * k (o 0))) *
            (pA (o 0) (o 1) (o 2) 0 / 3) +
        (J (o 0) (o 1) + p (o 0) * g (o 1)) * (pA (o 0) (o 1) (o 2) 1 / 3) +
        (J (o 0) (o 1) + (p (o 0) * g (o 1)) * ((1 - e) * k (o 0))) *
            (pA (o 0) (o 1) (o 2) 2 / 3) =
        J (o 0) (o 1) * cA (o 0) (o 1) (o 2) +
          (p (o 0) * g (o 1)) *
            (t * aSlope (o 0) (o 1) (o 2) + ((1 - e) * k (o 0)) * (t * bSlope (o 0) (o 1) (o 2))) := by
      have h1 :
          (J (o 0) (o 1) - (p (o 0) * g (o 1)) * (1 + (1 - e) * k (o 0))) *
              (pA (o 0) (o 1) (o 2) 0 / 3) +
          (J (o 0) (o 1) + p (o 0) * g (o 1)) * (pA (o 0) (o 1) (o 2) 1 / 3) +
          (J (o 0) (o 1) + (p (o 0) * g (o 1)) * ((1 - e) * k (o 0))) *
              (pA (o 0) (o 1) (o 2) 2 / 3) =
          ((J (o 0) (o 1) - (p (o 0) * g (o 1)) * (1 + (1 - e) * k (o 0))) *
            (cA (o 0) (o 1) (o 2) - t * aSlope (o 0) (o 1) (o 2) - t * bSlope (o 0) (o 1) (o 2)) +
          (J (o 0) (o 1) + p (o 0) * g (o 1)) *
            (cA (o 0) (o 1) (o 2) + 2 * (t * aSlope (o 0) (o 1) (o 2)) - t * bSlope (o 0) (o 1) (o 2)) +
          (J (o 0) (o 1) + (p (o 0) * g (o 1)) * ((1 - e) * k (o 0))) *
            (cA (o 0) (o 1) (o 2) - t * aSlope (o 0) (o 1) (o 2) + 2 * (t * bSlope (o 0) (o 1) (o 2)))) / 3 := by
        show _ = _; ring
      rw [h1, hmom]
    rw [hcomb]
    have hsolve := (gate1_residual_solve (r (o 1)) (J (o 0) (o 1) / p (o 0))
      (cA (o 0) (o 1) (o 2))
      ((1 - t) / (Fintype.card (D.Dom 2) : ℝ) * r (o 1) + t * q12 (o 0) (o 1) (o 2))
      (((1 - t) / (Fintype.card (D.Dom 2) : ℝ) * J (o 0) (o 1) + t * q012 (o 0) (o 1) (o 2)) / p (o 0))
      (g (o 1)) ((1 - e) * k (o 0)) (hg_ne (o 1)) (mul_ne_zero h1me_ne (hk_ne (o 0)))).2
    have ha_eq :
        (((1 - t) / (Fintype.card (D.Dom 2) : ℝ) * r (o 1) + t * q12 (o 0) (o 1) (o 2)) -
          r (o 1) * cA (o 0) (o 1) (o 2)) / g (o 1) = t * aSlope (o 0) (o 1) (o 2) := by
      dsimp only [cA, aSlope]; ring
    have hb_eq :
        ((((((1 - t) / (Fintype.card (D.Dom 2) : ℝ) * J (o 0) (o 1) + t * q012 (o 0) (o 1) (o 2)) /
            p (o 0)) - (J (o 0) (o 1) / p (o 0)) * cA (o 0) (o 1) (o 2)) / g (o 1)) -
          t * aSlope (o 0) (o 1) (o 2)) / ((1 - e) * k (o 0)) = t * bSlope (o 0) (o 1) (o 2) := by
      dsimp only [cA, bSlope]; ring
    rw [ha_eq, hb_eq] at hsolve
    have hmul := congrArg (fun z => p (o 0) * z) hsolve
    rw [mul_div_cancel₀ _ (hp_ne (o 0))] at hmul
    rw [← hmul]
    have hJmul : p (o 0) * (J (o 0) (o 1) / p (o 0)) = J (o 0) (o 1) :=
      mul_div_cancel₀ _ (hp_ne (o 0))
    calc J (o 0) (o 1) * cA (o 0) (o 1) (o 2) +
          p (o 0) * g (o 1) *
            (t * aSlope (o 0) (o 1) (o 2) + (1 - e) * k (o 0) * (t * bSlope (o 0) (o 1) (o 2)))
        = (p (o 0) * (J (o 0) (o 1) / p (o 0))) * cA (o 0) (o 1) (o 2) +
          p (o 0) * g (o 1) *
            (t * aSlope (o 0) (o 1) (o 2) + (1 - e) * k (o 0) * (t * bSlope (o 0) (o 1) (o 2))) := by
          rw [hJmul]
      _ = p (o 0) * (J (o 0) (o 1) / p (o 0) * cA (o 0) (o 1) (o 2) +
          g (o 1) * (t * aSlope (o 0) (o 1) (o 2) +
            (1 - e) * k (o 0) * (t * bSlope (o 0) (o 1) (o 2)))) := by ring
  -- Assemble all 16 scopes
  refine ⟨N, hN_pos, rfl, rfl, ?_⟩
  intro S o
  rw [hQ_split3 S o]
  congr 1
  set S₀ := S \ {3} with hS₀_def
  have h2_iff : ((2 : Fin 4) ∈ S) ↔ ((2 : Fin 4) ∈ S₀) := by
    simp [hS₀_def]
  have her_eq : S.erase 2 \ {3} = S₀.erase 2 := by
    ext v; simp [hS₀_def]; tauto
  rw [her_eq]
  have hm3 : (3 : Fin 4) ∉ S₀ := by simp [hS₀_def]
  by_cases hm0 : (0 : Fin 4) ∈ S₀ <;>
  by_cases hm1 : (1 : Fin 4) ∈ S₀ <;>
  by_cases hm2 : (2 : Fin 4) ∈ S₀
  · have hEq : S₀ = {0, 1, 2} := by
      ext v; fin_cases v <;> simp [hm0, hm1, hm2, hm3]
    have h2S : (2 : Fin 4) ∈ S := h2_iff.mpr hm2
    rw [ite_eq_left h2S, hEq, show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} from by decide]
    exact hQ_012 o
  · have hEq : S₀ = {0, 1} := by
      ext v; fin_cases v <;> simp [hm0, hm1, hm2, hm3]
    have h2S : (2 : Fin 4) ∉ S := fun h => hm2 (h2_iff.mp h)
    rw [ite_eq_right h2S, hEq]; exact hQ_01 o
  · have hEq : S₀ = {0, 2} := by
      ext v; fin_cases v <;> simp [hm0, hm1, hm2, hm3]
    have h2S : (2 : Fin 4) ∈ S := h2_iff.mpr hm2
    rw [ite_eq_left h2S, hEq, show ({0, 2} : Finset (Fin 4)).erase 2 = {0} from by decide]
    exact hQ_02 o
  · have hEq : S₀ = {0} := by
      ext v; fin_cases v <;> simp [hm0, hm1, hm2, hm3]
    have h2S : (2 : Fin 4) ∉ S := fun h => hm2 (h2_iff.mp h)
    rw [ite_eq_right h2S, hEq]; exact hQ_0 o
  · have hEq : S₀ = {1, 2} := by
      ext v; fin_cases v <;> simp [hm0, hm1, hm2, hm3]
    have h2S : (2 : Fin 4) ∈ S := h2_iff.mpr hm2
    rw [ite_eq_left h2S, hEq, show ({1, 2} : Finset (Fin 4)).erase 2 = {1} from by decide]
    exact hQ_12 o
  · have hEq : S₀ = {1} := by
      ext v; fin_cases v <;> simp [hm0, hm1, hm2, hm3]
    have h2S : (2 : Fin 4) ∉ S := fun h => hm2 (h2_iff.mp h)
    rw [ite_eq_right h2S, hEq]; exact hQ_1 o
  · have hEq : S₀ = {2} := by
      ext v; fin_cases v <;> simp [hm0, hm1, hm2, hm3]
    have h2S : (2 : Fin 4) ∈ S := h2_iff.mpr hm2
    rw [ite_eq_left h2S, hEq, show ({2} : Finset (Fin 4)).erase 2 = ∅ from by decide]
    exact hQ_2 o
  · have hEq : S₀ = ∅ := by
      ext v; fin_cases v <;> simp [hm0, hm1, hm2, hm3]
    have h2S : (2 : Fin 4) ∉ S := fun h => hm2 (h2_iff.mp h)
    rw [ite_eq_right h2S, hEq, N.Q_empty o, walshObs_q_empty M o]

/-- **Gate 1 Cross-Scope Twin Transport Corollary (`gate1_crossScope_twin_to_SEM`):**
On `walshObsGraph` with premises `walshObsPrem = {({0,1,2}, ∅), ({2}, {0})}` and target
`({2}, {1})`, ANY parent-local `CrossScopeDistrictModel` twin `(M₁, M₂)` on any domain `D`
with `2 ≤ |D.Dom 0|` and `2 ≤ |D.Dom 1|` agreeing on `walshObsPrem` and separating `({2}, {1})`
lifts to a strictly positive `CausalModel walshObsGraph D` twin `(N₁, N₂)` on the **SAME**
domain `D` agreeing on `walshObsPrem` AND on `Pobs` while separating `({2}, {1})`. -/
theorem gate1_crossScope_twin_to_SEM (D : ObsDomain (Fin 4))
    (h0 : 2 ≤ Fintype.card (D.Dom 0)) (h1 : 2 ≤ Fintype.card (D.Dom 1))
    (M₁ M₂ : CrossScopeDistrictModel walshObsGraph D)
    (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (hPrem : ∀ p ∈ walshObsPrem, ∀ o, csQuery M₁ p.1 p.2 o = csQuery M₂ p.1 p.2 o)
    (o₀ : ObsAssign D)
    (hSep : csQuery M₁ {2} {1} o₀ ≠ csQuery M₂ {2} {1} o₀) :
    ∃ N₁ N₂ : CausalModel walshObsGraph D,
      N₁.IsPositive ∧ N₂.IsPositive ∧
      (∀ o, N₁.Pobs o = N₂.Pobs o) ∧
      (∀ p ∈ walshObsPrem, ∀ o, N₁.QXY p.1 p.2 o = N₂.QXY p.1 p.2 o) ∧
      N₁.QXY {2} {1} o₀ ≠ N₂.QXY {2} {1} o₀ := by
  obtain ⟨δ₁, hδ₁, hreal₁⟩ := gate1_realize_channelA D h0 h1 M₁ hLoc₁
  obtain ⟨δ₂, hδ₂, hreal₂⟩ := gate1_realize_channelA D h0 h1 M₂ hLoc₂
  let t : ℝ := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := by
    dsimp only [t]; linarith [lt_min hδ₁ hδ₂]
  have ht1 : t < δ₁ := by
    dsimp only [t]; linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂]
  have ht2 : t < δ₂ := by
    dsimp only [t]; linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]
  obtain ⟨N₁, hpos₁, _, _, hQ₁⟩ := hreal₁ t ht_pos ht1
  obtain ⟨N₂, hpos₂, _, _, hQ₂⟩ := hreal₂ t ht_pos ht2
  -- Extract `M₁.q {0,1,2} = M₂.q {0,1,2}` and `M₁.q {0,1} = M₂.q {0,1}` from Premise 1
  have hanc012 : walshObsGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 4))) {0, 1, 2} = {0, 1, 2} := by
    decide
  have hq012_eq : ∀ o, M₁.q {0, 1, 2} o = M₂.q {0, 1, 2} o := by
    intro o
    have hp1 := hPrem ({0, 1, 2}, ∅) (by simp [walshObsPrem]) o
    rw [csQuery_eq_anc M₁ (by decide) o, csQuery_eq_anc M₂ (by decide) o,
        hanc012, Finset.sdiff_self, sumOverSet_empty, sumOverSet_empty] at hp1
    exact hp1
  have hq01_eq : ∀ o, M₁.q {0, 1} o = M₂.q {0, 1} o := by
    intro o
    rw [← M₁.ancMarginal (by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2}) (by decide) o,
        ← M₂.ancMarginal (by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2}) (by decide) o]
    exact sumOverSet_congr (fun o' _ => hq012_eq o')
  have hQ012_eq : ∀ o, N₁.Q {0, 1, 2} o = N₂.Q {0, 1, 2} o := by
    intro o
    rw [hQ₁ {0, 1, 2} o, hQ₂ {0, 1, 2} o]
    have h2m : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
    have h3m : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
    have he1 : ({0, 1, 2} : Finset (Fin 4)).erase 2 \ {3} = {0, 1} := by decide
    have he2 : ({0, 1, 2} : Finset (Fin 4)) \ {3} = {0, 1, 2} := by decide
    rw [ite_eq_left h2m, ite_eq_left h2m, ite_eq_right h3m, he1, he2, hq01_eq o, hq012_eq o]
  -- Pobs equality
  have hPobs_eq : ∀ o, N₁.Pobs o = N₂.Pobs o := by
    intro o
    unfold CausalModel.Pobs
    rw [hQ₁ Finset.univ o, hQ₂ Finset.univ o]
    have he1 : (Finset.univ : Finset (Fin 4)).erase 2 \ {3} = {0, 1} := by decide
    have he2 : (Finset.univ : Finset (Fin 4)) \ {3} = {0, 1, 2} := by decide
    rw [ite_eq_left (Finset.mem_univ (2 : Fin 4)), ite_eq_left (Finset.mem_univ (2 : Fin 4)),
        ite_eq_left (Finset.mem_univ (3 : Fin 4)), he1, he2, hq01_eq o, hq012_eq o]
  -- Helper: evaluate `N.QXY {2} {0}` and `N.QXY {2} {1}`
  have hQXY_2_0 : ∀ (N : CausalModel walshObsGraph D) (M : CrossScopeDistrictModel walshObsGraph D),
      (∀ o, N.Q {1, 2} o = (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M.q {1} o + t * M.q {1, 2} o) →
      ∀ o, N.QXY {2} {0} o = (1 - t) / (Fintype.card (D.Dom 2) : ℝ) + t * csQuery M {2} {0} o := by
    intro N M hN12 o
    have hanc12 : walshObsGraph.ancIn (Finset.univ \ ({0} : Finset (Fin 4))) {2} = {1, 2} := by decide
    have hsd : ({1, 2} : Finset (Fin 4)) \ {2} = {1} := by decide
    rw [N.QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {0}) o,
        csQuery_eq_anc M (by decide) o, hanc12, hsd, ← sumOverSet_eq_sumOver]
    rw [sumOverSet_singleton_eq, sumOverSet_singleton_eq]
    simp_rw [hN12]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum1 : ∑ x : D.Dom 1, M.q {1} (Function.update o 1 x) = 1 := by
      have hm := M.ancMarginal (Finset.empty_subset {1}) (by decide) o
      rw [Finset.sdiff_empty, sumOverSet_singleton_eq, walshObs_q_empty] at hm
      exact hm
    rw [hsum1, mul_one]
  have hQXY_2_1 : ∀ (N : CausalModel walshObsGraph D) (M : CrossScopeDistrictModel walshObsGraph D),
      (∀ o, N.Q {0, 2} o = (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M.q {0} o + t * M.q {0, 2} o) →
      ∀ o, N.QXY {2} {1} o = (1 - t) / (Fintype.card (D.Dom 2) : ℝ) + t * csQuery M {2} {1} o := by
    intro N M hN02 o
    have hanc02 : walshObsGraph.ancIn (Finset.univ \ ({1} : Finset (Fin 4))) {2} = {0, 2} := by decide
    have hsd : ({0, 2} : Finset (Fin 4)) \ {2} = {0} := by decide
    rw [N.QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {1}) o,
        csQuery_eq_anc M (by decide) o, hanc02, hsd, ← sumOverSet_eq_sumOver]
    rw [sumOverSet_singleton_eq, sumOverSet_singleton_eq]
    simp_rw [hN02]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum0 : ∑ x : D.Dom 0, M.q {0} (Function.update o 0 x) = 1 := by
      have hm := M.ancMarginal (Finset.empty_subset {0}) (by decide) o
      rw [Finset.sdiff_empty, sumOverSet_singleton_eq, walshObs_q_empty] at hm
      exact hm
    rw [hsum0, mul_one]
  have hN1_12 : ∀ o, N₁.Q {1, 2} o =
      (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M₁.q {1} o + t * M₁.q {1, 2} o := by
    intro o; rw [hQ₁ {1, 2} o]
    rw [ite_eq_left (by decide : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4))),
        ite_eq_right (by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        show ({1, 2} : Finset (Fin 4)).erase 2 \ {3} = {1} from by decide,
        show ({1, 2} : Finset (Fin 4)) \ {3} = {1, 2} from by decide, mul_one]
  have hN2_12 : ∀ o, N₂.Q {1, 2} o =
      (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M₂.q {1} o + t * M₂.q {1, 2} o := by
    intro o; rw [hQ₂ {1, 2} o]
    rw [ite_eq_left (by decide : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4))),
        ite_eq_right (by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        show ({1, 2} : Finset (Fin 4)).erase 2 \ {3} = {1} from by decide,
        show ({1, 2} : Finset (Fin 4)) \ {3} = {1, 2} from by decide, mul_one]
  have hN1_02 : ∀ o, N₁.Q {0, 2} o =
      (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M₁.q {0} o + t * M₁.q {0, 2} o := by
    intro o; rw [hQ₁ {0, 2} o]
    rw [ite_eq_left (by decide : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))),
        ite_eq_right (by decide : (3 : Fin 4) ∉ ({0, 2} : Finset (Fin 4))),
        show ({0, 2} : Finset (Fin 4)).erase 2 \ {3} = {0} from by decide,
        show ({0, 2} : Finset (Fin 4)) \ {3} = {0, 2} from by decide, mul_one]
  have hN2_02 : ∀ o, N₂.Q {0, 2} o =
      (1 - t) / (Fintype.card (D.Dom 2) : ℝ) * M₂.q {0} o + t * M₂.q {0, 2} o := by
    intro o; rw [hQ₂ {0, 2} o]
    rw [ite_eq_left (by decide : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))),
        ite_eq_right (by decide : (3 : Fin 4) ∉ ({0, 2} : Finset (Fin 4))),
        show ({0, 2} : Finset (Fin 4)).erase 2 \ {3} = {0} from by decide,
        show ({0, 2} : Finset (Fin 4)) \ {3} = {0, 2} from by decide, mul_one]
  refine ⟨N₁, N₂, hpos₁, hpos₂, hPobs_eq, ?_, ?_⟩
  · intro p hp o
    simp only [walshObsPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have hIsAnc : walshObsGraph.IsAncestralIn ({0, 1, 2} : Finset (Fin 4)) (Finset.univ \ ∅) :=
        hanc012 ▸ walshObsGraph.ancIn_isAncestralIn (Finset.univ \ (∅ : Finset (Fin 4))) {0, 1, 2}
      rw [GeneralizedQ.QXY_eq_Q_of_ancestral N₁ (by decide) hIsAnc o,
          GeneralizedQ.QXY_eq_Q_of_ancestral N₂ (by decide) hIsAnc o]
      exact hQ012_eq o
    · rw [hQXY_2_0 N₁ M₁ hN1_12 o, hQXY_2_0 N₂ M₂ hN2_12 o,
          hPrem ({2}, {0}) (by simp [walshObsPrem]) o]
  · rw [hQXY_2_1 N₁ M₁ hN1_02 o₀, hQXY_2_1 N₂ M₂ hN2_02 o₀]
    intro heq
    have hdiff : ((1 - t) / (Fintype.card (D.Dom 2) : ℝ) + t * csQuery M₂ {2} {1} o₀) -
        ((1 - t) / (Fintype.card (D.Dom 2) : ℝ) + t * csQuery M₁ {2} {1} o₀) = 0 := by
      linarith
    have hgap := channel_gap (1 / (Fintype.card (D.Dom 2) : ℝ)) t
      (csQuery M₁ {2} {1} o₀) (csQuery M₂ {2} {1} o₀)
    have hmul0 : t * (csQuery M₂ {2} {1} o₀ - csQuery M₁ {2} {1} o₀) = 0 := by
      rw [← hgap]
      calc ((1 - t) * (1 / (Fintype.card (D.Dom 2) : ℝ)) + t * csQuery M₂ {2} {1} o₀) -
            ((1 - t) * (1 / (Fintype.card (D.Dom 2) : ℝ)) + t * csQuery M₁ {2} {1} o₀)
          = ((1 - t) / (Fintype.card (D.Dom 2) : ℝ) + t * csQuery M₂ {2} {1} o₀) -
            ((1 - t) / (Fintype.card (D.Dom 2) : ℝ) + t * csQuery M₁ {2} {1} o₀) := by ring
        _ = 0 := hdiff
    rcases mul_eq_zero.mp hmul0 with ht0 | hsub0
    · linarith
    · exact hSep (by linarith)

/-! ### 2b. Gate 1 3-State Sharpness (`gate1_three_state_sharp`) -/

/-- Observed domain on `Fin 4` with binary `B, Y, L` and ternary `A` (`Fin 3`). -/
def ternaryADom : ObsDomain (Fin 4) where
  Dom v := match v with
    | ⟨0, _⟩ => Bool
    | ⟨1, _⟩ => Bool
    | ⟨2, _⟩ => Fin 3
    | ⟨3, _⟩ => Bool
  fin v := match v with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
    | ⟨3, _⟩ => inferInstance
  dec v := match v with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
    | ⟨3, _⟩ => inferInstance
  nonempty v := match v with
    | ⟨0, _⟩ => ⟨false⟩
    | ⟨1, _⟩ => ⟨false⟩
    | ⟨2, _⟩ => ⟨0⟩
    | ⟨3, _⟩ => ⟨false⟩

private noncomputable def sharpR1 (a : Fin 3) : ℝ :=
  if a = 0 then 1 / 24 else if a = 1 then -(1 / 24) else 0

private noncomputable def sharpR2 (a : Fin 3) : ℝ :=
  if a = 0 then 0 else if a = 1 then 1 / 24 else -(1 / 24)

private lemma sharpR1_0 : sharpR1 0 = 1 / 24 := by unfold sharpR1; rw [ite_eq_left rfl]
private lemma sharpR1_1 : sharpR1 1 = -(1 / 24) := by
  unfold sharpR1; rw [ite_eq_right (by decide), ite_eq_left rfl]
private lemma sharpR1_2 : sharpR1 2 = 0 := by
  unfold sharpR1; rw [ite_eq_right (by decide), ite_eq_right (by decide)]

private lemma sharpR2_0 : sharpR2 0 = 0 := by unfold sharpR2; rw [ite_eq_left rfl]
private lemma sharpR2_1 : sharpR2 1 = 1 / 24 := by
  unfold sharpR2; rw [ite_eq_right (by decide), ite_eq_left rfl]
private lemma sharpR2_2 : sharpR2 2 = -(1 / 24) := by
  unfold sharpR2; rw [ite_eq_right (by decide), ite_eq_right (by decide)]

private noncomputable def gate1SharpQ3 (S : Finset (Fin 4)) (o : ObsAssign ternaryADom) : ℝ :=
  if S = ∅ then 1
  else if S = {0} then 1 / 2
  else if S = {1} then 1 / 2
  else if S = {2} then 1 / 3
  else if S = {0, 1} then 1 / 4
  else if S = {0, 2} then 1 / 6
  else if S = {1, 2} then 1 / 6 + wchi (o 1) * sharpR1 (o 2)
  else 1 / 12 + (1 / 2) * wchi (o 1) * sharpR1 (o 2) + wchi (o 0) * wchi (o 1) * sharpR2 (o 2)

private lemma gate1SharpQ3_empty (o : ObsAssign ternaryADom) : gate1SharpQ3 ∅ o = 1 := by
  unfold gate1SharpQ3; rw [ite_eq_left rfl]

private lemma gate1SharpQ3_0 (o : ObsAssign ternaryADom) : gate1SharpQ3 {0} o = 1 / 2 := by
  unfold gate1SharpQ3; rw [ite_eq_right (by decide), ite_eq_left rfl]

private lemma gate1SharpQ3_1 (o : ObsAssign ternaryADom) : gate1SharpQ3 {1} o = 1 / 2 := by
  unfold gate1SharpQ3; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

private lemma gate1SharpQ3_2 (o : ObsAssign ternaryADom) : gate1SharpQ3 {2} o = 1 / 3 := by
  unfold gate1SharpQ3
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

private lemma gate1SharpQ3_01 (o : ObsAssign ternaryADom) : gate1SharpQ3 {0, 1} o = 1 / 4 := by
  unfold gate1SharpQ3
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl]

private lemma gate1SharpQ3_02 (o : ObsAssign ternaryADom) : gate1SharpQ3 {0, 2} o = 1 / 6 := by
  unfold gate1SharpQ3
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

private lemma gate1SharpQ3_12 (o : ObsAssign ternaryADom) :
    gate1SharpQ3 {1, 2} o = 1 / 6 + wchi (o 1) * sharpR1 (o 2) := by
  unfold gate1SharpQ3
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

private lemma gate1SharpQ3_012 (o : ObsAssign ternaryADom) :
    gate1SharpQ3 {0, 1, 2} o =
      1 / 12 + (1 / 2) * wchi (o 1) * sharpR1 (o 2) + wchi (o 0) * wchi (o 1) * sharpR2 (o 2) := by
  unfold gate1SharpQ3
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]

private noncomputable def gate1SharpQ (P : Finset (Fin 4)) (o : ObsAssign ternaryADom) : ℝ :=
  (if (3 : Fin 4) ∈ P then (1 : ℝ) / 2 else 1) * gate1SharpQ3 (P \ {3}) o

private lemma sharpR1_abs_le (a : Fin 3) : |sharpR1 a| ≤ 1 / 24 := by
  fin_cases a
  · change |sharpR1 0| ≤ 1 / 24; rw [sharpR1_0]; norm_num
  · change |sharpR1 1| ≤ 1 / 24; rw [sharpR1_1]; norm_num
  · change |sharpR1 2| ≤ 1 / 24; rw [sharpR1_2]; norm_num

private lemma sharpR2_abs_le (a : Fin 3) : |sharpR2 a| ≤ 1 / 24 := by
  fin_cases a
  · change |sharpR2 0| ≤ 1 / 24; rw [sharpR2_0]; norm_num
  · change |sharpR2 1| ≤ 1 / 24; rw [sharpR2_1]; norm_num
  · change |sharpR2 2| ≤ 1 / 24; rw [sharpR2_2]; norm_num

private lemma gate1SharpQ3_pos (S : Finset (Fin 4)) (o : ObsAssign ternaryADom) :
    0 < gate1SharpQ3 S o := by
  unfold gate1SharpQ3
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · let b1 : Bool := o 1
    let a2 : Fin 3 := o 2
    have h1 : |wchi b1 * sharpR1 a2| ≤ 1 / 24 := by
      rw [abs_mul, abs_wchi, one_mul]; exact sharpR1_abs_le a2
    show 0 < 1 / 6 + wchi b1 * sharpR1 a2
    linarith [(abs_le.mp h1).1]
  · let b0 : Bool := o 0
    let b1 : Bool := o 1
    let a2 : Fin 3 := o 2
    have h1 : |(1 / 2 : ℝ) * wchi b1 * sharpR1 a2| ≤ 1 / 48 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_wchi, mul_one]
      linarith [sharpR1_abs_le a2]
    have h2 : |wchi b0 * wchi b1 * sharpR2 a2| ≤ 1 / 24 := by
      rw [abs_mul, abs_mul, abs_wchi, abs_wchi, one_mul, one_mul]
      exact sharpR2_abs_le a2
    show 0 < 1 / 12 + (1 / 2 : ℝ) * wchi b1 * sharpR1 a2 + wchi b0 * wchi b1 * sharpR2 a2
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]

private lemma gate1SharpQ3_sumA (S : Finset (Fin 4)) (hS : S ⊆ {0, 1, 2}) (h2 : (2 : Fin 4) ∈ S)
    (o : ObsAssign ternaryADom) :
    ∑ a : ternaryADom.Dom 2, gate1SharpQ3 S (Function.update o 2 a) =
      gate1SharpQ3 (S.erase 2) o := by
  have hnot3 : (3 : Fin 4) ∉ S := fun h => by
    have := hS h; revert this; decide
  by_cases hm0 : (0 : Fin 4) ∈ S <;> by_cases hm1 : (1 : Fin 4) ∈ S
  · have hEq : S = {0, 1, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, h2, hnot3]
    subst hEq
    rw [show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} from by decide, gate1SharpQ3_01]
    let b0 : Bool := o 0
    let b1 : Bool := o 1
    have hterm : ∀ a : Fin 3,
        gate1SharpQ3 {0, 1, 2} (Function.update o 2 (a : ternaryADom.Dom 2)) =
          1 / 12 + (1 / 2) * wchi b1 * sharpR1 a + wchi b0 * wchi b1 * sharpR2 a := fun a => by
      have h0 : (Function.update o 2 (a : ternaryADom.Dom 2) 0 : Bool) = b0 :=
        Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) (a : ternaryADom.Dom 2) o
      have h1 : (Function.update o 2 (a : ternaryADom.Dom 2) 1 : Bool) = b1 :=
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) (a : ternaryADom.Dom 2) o
      have h2' : (Function.update o 2 (a : ternaryADom.Dom 2) 2 : Fin 3) = a :=
        Function.update_self (2 : Fin 4) (a : ternaryADom.Dom 2) o
      rw [gate1SharpQ3_012]
      exact congrArg₂ (fun x y => 1 / 12 + x + y)
        (congrArg₂ (· * ·) (congrArg (fun z => (1 / 2 : ℝ) * wchi z) h1) (congrArg sharpR1 h2'))
        (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg wchi h0) (congrArg wchi h1))
          (congrArg sharpR2 h2'))
    calc ∑ a : ternaryADom.Dom 2, gate1SharpQ3 {0, 1, 2} (Function.update o 2 a)
        = ∑ a : Fin 3, (1 / 12 + (1 / 2) * wchi b1 * sharpR1 a + wchi b0 * wchi b1 * sharpR2 a) :=
          Finset.sum_congr rfl (fun a _ => hterm a)
      _ = 1 / 4 := by
          rw [Fin.sum_univ_three, sharpR1_0, sharpR1_1, sharpR1_2, sharpR2_0, sharpR2_1, sharpR2_2]
          ring
  · have hEq : S = {0, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, h2, hnot3]
    subst hEq
    rw [show ({0, 2} : Finset (Fin 4)).erase 2 = {0} from by decide, gate1SharpQ3_0]
    calc ∑ a : ternaryADom.Dom 2, gate1SharpQ3 {0, 2} (Function.update o 2 a)
        = ∑ _a : Fin 3, ((1 : ℝ) / 6) :=
          Finset.sum_congr rfl (fun a _ => gate1SharpQ3_02 (Function.update o 2 (a : ternaryADom.Dom 2)))
      _ = 1 / 2 := by rw [Fin.sum_univ_three]; norm_num
  · have hEq : S = {1, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, h2, hnot3]
    subst hEq
    rw [show ({1, 2} : Finset (Fin 4)).erase 2 = {1} from by decide, gate1SharpQ3_1]
    let b1 : Bool := o 1
    have hterm : ∀ a : Fin 3,
        gate1SharpQ3 {1, 2} (Function.update o 2 (a : ternaryADom.Dom 2)) =
          1 / 6 + wchi b1 * sharpR1 a := fun a => by
      have h1 : (Function.update o 2 (a : ternaryADom.Dom 2) 1 : Bool) = b1 :=
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) (a : ternaryADom.Dom 2) o
      have h2' : (Function.update o 2 (a : ternaryADom.Dom 2) 2 : Fin 3) = a :=
        Function.update_self (2 : Fin 4) (a : ternaryADom.Dom 2) o
      rw [gate1SharpQ3_12]
      exact congrArg (fun x => (1 / 6 : ℝ) + x)
        (congrArg₂ (· * ·) (congrArg wchi h1) (congrArg sharpR1 h2'))
    calc ∑ a : ternaryADom.Dom 2, gate1SharpQ3 {1, 2} (Function.update o 2 a)
        = ∑ a : Fin 3, (1 / 6 + wchi b1 * sharpR1 a) :=
          Finset.sum_congr rfl (fun a _ => hterm a)
      _ = 1 / 2 := by
          rw [Fin.sum_univ_three, sharpR1_0, sharpR1_1, sharpR1_2]; ring
  · have hEq : S = {2} := by ext v; fin_cases v <;> simp [hm0, hm1, h2, hnot3]
    subst hEq
    rw [show ({2} : Finset (Fin 4)).erase 2 = ∅ from by decide, gate1SharpQ3_empty]
    calc ∑ a : ternaryADom.Dom 2, gate1SharpQ3 {2} (Function.update o 2 a)
        = ∑ _a : Fin 3, ((1 : ℝ) / 3) :=
          Finset.sum_congr rfl (fun a _ => gate1SharpQ3_2 (Function.update o 2 (a : ternaryADom.Dom 2)))
      _ = 1 := by rw [Fin.sum_univ_three]; norm_num

private lemma gate1SharpQ3_sub01 (S : Finset (Fin 4)) (hS : S ⊆ {0, 1})
    (o : ObsAssign ternaryADom) :
    gate1SharpQ3 S o = ((1 : ℝ) / 2) ^ S.card := by
  have h2 : (2 : Fin 4) ∉ S := fun h => by have := hS h; revert this; decide
  have h3 : (3 : Fin 4) ∉ S := fun h => by have := hS h; revert this; decide
  by_cases hm0 : (0 : Fin 4) ∈ S <;> by_cases hm1 : (1 : Fin 4) ∈ S
  · have hEq : S = {0, 1} := by ext v; fin_cases v <;> simp [hm0, hm1, h2, h3]
    subst hEq
    rw [gate1SharpQ3_01, show ({0, 1} : Finset (Fin 4)).card = 2 from by decide]; norm_num
  · have hEq : S = {0} := by ext v; fin_cases v <;> simp [hm0, hm1, h2, h3]
    subst hEq
    rw [gate1SharpQ3_0, Finset.card_singleton]; norm_num
  · have hEq : S = {1} := by ext v; fin_cases v <;> simp [hm0, hm1, h2, h3]
    subst hEq
    rw [gate1SharpQ3_1, Finset.card_singleton]; norm_num
  · have hEq : S = ∅ := by ext v; fin_cases v <;> simp [hm0, hm1, h2, h3]
    subst hEq
    rw [gate1SharpQ3_empty, Finset.card_empty]; norm_num

/-- Explicit strictly positive parent-local `CrossScopeDistrictModel` on `walshObsGraph` with
ternary `A` witnessing the 3-state sharpness bound (`gate1_three_state_sharp`). -/
noncomputable def gate1SharpModel : CrossScopeDistrictModel walshObsGraph ternaryADom where
  q := gate1SharpQ
  pos P o := by
    unfold gate1SharpQ
    apply mul_pos
    · split_ifs <;> norm_num
    · exact gate1SharpQ3_pos (P \ {3}) o
  districtFactor P o := by
    have h3split : ∀ (S : Finset (Fin 4)), (3 : Fin 4) ∉ S →
        walshObsGraph.ccomps (insert 3 S) = insert {3} (walshObsGraph.ccomps S) ∧
        ({3} : Finset (Fin 4)) ∉ walshObsGraph.ccomps S := by
      intro S h3S
      by_cases hm0 : (0 : Fin 4) ∈ S <;> by_cases hm1 : (1 : Fin 4) ∈ S <;>
        by_cases hm2 : (2 : Fin 4) ∈ S
      · have hEq : S = {0, 1, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq; exact ⟨by decide, by decide⟩
      · have hEq : S = {0, 1} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq; exact ⟨by decide, by decide⟩
      · have hEq : S = {0, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq; exact ⟨by decide, by decide⟩
      · have hEq : S = {0} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq; exact ⟨by decide, by decide⟩
      · have hEq : S = {1, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq; exact ⟨by decide, by decide⟩
      · have hEq : S = {1} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq; exact ⟨by decide, by decide⟩
      · have hEq : S = {2} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq; exact ⟨by decide, by decide⟩
      · have hEq : S = ∅ := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq; exact ⟨by decide, by decide⟩
    have hcore : ∀ (S : Finset (Fin 4)), (3 : Fin 4) ∉ S →
        gate1SharpQ S o = ∏ K ∈ walshObsGraph.ccomps S, gate1SharpQ K o := by
      intro S h3S
      by_cases hm0 : (0 : Fin 4) ∈ S <;> by_cases hm1 : (1 : Fin 4) ∈ S <;>
        by_cases hm2 : (2 : Fin 4) ∈ S
      · have hEq : S = {0, 1, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq
        rw [show walshObsGraph.ccomps {0, 1, 2} = {{0, 1, 2}} from by decide, Finset.prod_singleton]
      · have hEq : S = {0, 1} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq
        rw [show walshObsGraph.ccomps {0, 1} = {{0, 1}} from by decide, Finset.prod_singleton]
      · have hEq : S = {0, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq
        rw [show walshObsGraph.ccomps {0, 2} = {{0}, {2}} from by decide,
            Finset.prod_insert (by decide), Finset.prod_singleton]
        unfold gate1SharpQ
        rw [ite_eq_right (by decide : (3 : Fin 4) ∉ ({0, 2} : Finset (Fin 4))),
            ite_eq_right (by decide : (3 : Fin 4) ∉ ({0} : Finset (Fin 4))),
            ite_eq_right (by decide : (3 : Fin 4) ∉ ({2} : Finset (Fin 4))),
            show ({0, 2} : Finset (Fin 4)) \ {3} = {0, 2} from by decide,
            show ({0} : Finset (Fin 4)) \ {3} = {0} from by decide,
            show ({2} : Finset (Fin 4)) \ {3} = {2} from by decide,
            gate1SharpQ3_02, gate1SharpQ3_0, gate1SharpQ3_2]
        norm_num
      · have hEq : S = {0} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq
        rw [show walshObsGraph.ccomps {0} = {{0}} from by decide, Finset.prod_singleton]
      · have hEq : S = {1, 2} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq
        rw [show walshObsGraph.ccomps {1, 2} = {{1, 2}} from by decide, Finset.prod_singleton]
      · have hEq : S = {1} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq
        rw [show walshObsGraph.ccomps {1} = {{1}} from by decide, Finset.prod_singleton]
      · have hEq : S = {2} := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq
        rw [show walshObsGraph.ccomps {2} = {{2}} from by decide, Finset.prod_singleton]
      · have hEq : S = ∅ := by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3S]
        subst hEq
        rw [show walshObsGraph.ccomps ∅ = ∅ from by decide, Finset.prod_empty]
        unfold gate1SharpQ
        rw [ite_eq_right (by decide : (3 : Fin 4) ∉ (∅ : Finset (Fin 4))),
            show (∅ : Finset (Fin 4)) \ {3} = ∅ from by decide, gate1SharpQ3_empty]
        norm_num
    by_cases h3P : (3 : Fin 4) ∈ P
    · have hPeq : P = insert 3 (P \ {3}) := by
        ext v; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hv : v = 3
        · subst hv; simp [h3P]
        · simp [hv]
      have h3not : (3 : Fin 4) ∉ P \ {3} := by simp
      have hsp := h3split (P \ {3}) h3not
      conv_rhs => rw [hPeq, hsp.1, Finset.prod_insert hsp.2]
      rw [← hcore (P \ {3}) h3not]
      unfold gate1SharpQ
      rw [ite_eq_left h3P, ite_eq_left (Finset.mem_singleton_self (3 : Fin 4)),
          ite_eq_right h3not, show ({3} : Finset (Fin 4)) \ {3} = ∅ from by decide,
          show (P \ {3}) \ {3} = P \ {3} from by ext v; simp, gate1SharpQ3_empty]
      ring
    · exact hcore P h3P
  ancMarginal {P A} hAP hAnc o := by
    have hsum3 : ∀ (S : Finset (Fin 4)) (o' : ObsAssign ternaryADom),
        (3 : Fin 4) ∈ S →
        ∑ x : ternaryADom.Dom 3, gate1SharpQ S (Function.update o' 3 x) =
          gate1SharpQ (S \ {3}) o' := by
      intro S o' h3S
      have hconst : ∀ x : ternaryADom.Dom 3,
          gate1SharpQ S (Function.update o' 3 x) = ((1 : ℝ) / 2) * gate1SharpQ3 (S \ {3}) o' := by
        intro x
        unfold gate1SharpQ
        rw [ite_eq_left h3S]
        congr 1
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard3 : (Fintype.card (ternaryADom.Dom 3) : ℝ) = 2 := by
        change (Fintype.card Bool : ℝ) = 2; simp
      rw [hcard3]
      unfold gate1SharpQ
      rw [ite_eq_right (by simp : (3 : Fin 4) ∉ S \ {3}),
          show (S \ {3}) \ {3} = S \ {3} from by ext v; simp]
      ring
    by_cases h3A : (3 : Fin 4) ∈ A
    · have h3P : (3 : Fin 4) ∈ P := hAP h3A
      have hnot3 : (3 : Fin 4) ∉ P \ A := fun h => (Finset.mem_sdiff.mp h).2 h3A
      have h2_of : (2 : Fin 4) ∈ P → (2 : Fin 4) ∈ A := fun h2P => by
        rw [← hAnc]
        exact walshObsGraph.ancIn_closed h2P (walshObsGraph.subset_ancIn hAP h3A)
          (Or.inr (Or.inr ⟨rfl, rfl⟩))
      have h2not : (2 : Fin 4) ∉ P \ A := fun h =>
        (Finset.mem_sdiff.mp h).2 (h2_of (Finset.mem_sdiff.mp h).1)
      by_cases h2P : (2 : Fin 4) ∈ P
      · have h2A : (2 : Fin 4) ∈ A := h2_of h2P
        have h0_of : (0 : Fin 4) ∈ P → (0 : Fin 4) ∈ A := fun h0P => by
          rw [← hAnc]
          exact walshObsGraph.ancIn_closed h0P (walshObsGraph.subset_ancIn hAP h2A)
            (Or.inl ⟨rfl, rfl⟩)
        have h1_of : (1 : Fin 4) ∈ P → (1 : Fin 4) ∈ A := fun h1P => by
          rw [← hAnc]
          exact walshObsGraph.ancIn_closed h1P (walshObsGraph.subset_ancIn hAP h2A)
            (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hPA_eq : P = A := by
          apply Finset.Subset.antisymm _ hAP
          intro v hv; fin_cases v
          · exact h0_of hv
          · exact h1_of hv
          · exact h2_of hv
          · exact h3A
        subst hPA_eq; rw [Finset.sdiff_self, sumOverSet_empty]
      · have hP01 : P \ {3} ⊆ {0, 1} := by
          intro v hv; fin_cases v
          · decide
          · decide
          · exact absurd (Finset.mem_sdiff.mp hv).1 h2P
          · exact absurd (Finset.mem_sdiff.mp hv).2 (by simp)
        have hA01 : A \ {3} ⊆ {0, 1} :=
          Finset.Subset.trans (Finset.sdiff_subset_sdiff hAP Finset.Subset.rfl) hP01
        have hconst : ∀ o', gate1SharpQ P o' = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ (P \ {3}).card :=
          fun o' => by
            unfold gate1SharpQ; rw [ite_eq_left h3P, gate1SharpQ3_sub01 _ hP01 o']
        rw [sumOverSet_congr (fun o' _ => hconst o'), sumOverSet_const]
        unfold gate1SharpQ
        rw [ite_eq_left h3A, gate1SharpQ3_sub01 _ hA01 o]
        have hPA_sub : P \ A ⊆ {0, 1} := by
          intro v hv; fin_cases v
          · decide
          · decide
          · exact absurd hv h2not
          · exact absurd hv hnot3
        have hprod2 : ((∏ v ∈ P \ A, Fintype.card (ternaryADom.Dom v) : ℕ) : ℝ) =
            (2 : ℝ) ^ (P \ A).card := by
          have hcard2 : ∀ v ∈ P \ A, Fintype.card (ternaryADom.Dom v) = 2 := fun v hv => by
            have := hPA_sub hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Fintype.card_bool
            · exact Fintype.card_bool
          rw [Finset.prod_congr rfl hcard2, Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat]
        rw [hprod2]
        have hcardEq : (P \ {3}).card = (P \ A).card + (A \ {3}).card := by
          have hu : P \ {3} = (P \ A) ∪ (A \ {3}) := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union]
            constructor
            · rintro ⟨hvP, hv3⟩
              by_cases hvA : v ∈ A
              · exact Or.inr ⟨hvA, hv3⟩
              · exact Or.inl ⟨hvP, hvA⟩
            · rintro (⟨hvP, hvA⟩ | ⟨hvA, hv3⟩)
              · exact ⟨hvP, fun h => hvA (h ▸ h3A)⟩
              · exact ⟨hAP hvA, hv3⟩
          have hd : Disjoint (P \ A) (A \ {3}) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          rw [hu, Finset.card_union_of_disjoint hd]
        rw [hcardEq, pow_add]
        have hcancel : (2 : ℝ) ^ (P \ A).card * ((1 : ℝ) / 2) ^ (P \ A).card = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ (P \ A).card * ((1 / 2) * ((1 / 2) ^ (P \ A).card * (1 / 2) ^ (A \ {3}).card))
            = ((2 : ℝ) ^ (P \ A).card * (1 / 2) ^ (P \ A).card) *
                ((1 / 2) * (1 / 2) ^ (A \ {3}).card) := by ring
          _ = (1 / 2) * (1 / 2) ^ (A \ {3}).card := by rw [hcancel, one_mul]
    · have hreduce3 : sumOverSet (P \ A) (gate1SharpQ P) o =
          sumOverSet ((P \ {3}) \ A) (gate1SharpQ (P \ {3})) o := by
        by_cases h3P : (3 : Fin 4) ∈ P
        · have hsplit : P \ A = ((P \ {3}) \ A) ∪ {3} := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
            by_cases hv : v = 3
            · subst hv; simp [h3P, h3A]
            · simp [hv]
          have hdisj : Disjoint ((P \ {3}) \ A) {3} := by simp
          rw [hsplit, sumOverSet_union_disjoint hdisj]
          apply sumOverSet_congr; intro o' _
          rw [sumOverSet_singleton_eq]
          exact hsum3 P o' h3P
        · have hP3 : P \ {3} = P := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun hv => ⟨hv, fun h => h3P (h ▸ hv)⟩⟩
          rw [hP3]
      rw [hreduce3]
      set P' := P \ {3}
      have h3P' : (3 : Fin 4) ∉ P' := by simp [P']
      have hAP' : A ⊆ P' := fun v hv =>
        Finset.mem_sdiff.mpr ⟨hAP hv, fun h => h3A (Finset.mem_singleton.mp h ▸ hv)⟩
      have hP'012 : P' ⊆ {0, 1, 2} := by
        intro v hv; fin_cases v
        · decide
        · decide
        · decide
        · exact absurd hv h3P'
      by_cases h2A : (2 : Fin 4) ∈ A
      · have hEq : P' = A := by
          apply Finset.Subset.antisymm _ hAP'
          intro v hv
          have hvP : v ∈ P := (Finset.mem_sdiff.mp hv).1
          fin_cases v
          · rw [← hAnc]
            exact walshObsGraph.ancIn_closed hvP (walshObsGraph.subset_ancIn hAP h2A)
              (Or.inl ⟨rfl, rfl⟩)
          · rw [← hAnc]
            exact walshObsGraph.ancIn_closed hvP (walshObsGraph.subset_ancIn hAP h2A)
              (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact h2A
          · exact absurd hv h3P'
        rw [hEq, Finset.sdiff_self, sumOverSet_empty]
      · have hreduce2 : sumOverSet (P' \ A) (gate1SharpQ P') o =
            sumOverSet ((P'.erase 2) \ A) (gate1SharpQ (P'.erase 2)) o := by
          by_cases h2P' : (2 : Fin 4) ∈ P'
          · have hsplit : P' \ A = ((P'.erase 2) \ A) ∪ {2} := by
              ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
              by_cases hv : v = 2
              · subst hv; simp [h2P', h2A]
              · simp [hv]
            have hdisj : Disjoint ((P'.erase 2) \ A) {2} := by simp
            rw [hsplit, sumOverSet_union_disjoint hdisj]
            apply sumOverSet_congr; intro o' _
            rw [sumOverSet_singleton_eq]
            have hqP' : ∀ x, gate1SharpQ P' (Function.update o' 2 x) =
                gate1SharpQ3 P' (Function.update o' 2 x) := fun x => by
              unfold gate1SharpQ
              rw [ite_eq_right h3P', one_mul,
                  show P' \ {3} = P' from by
                    ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
                    exact ⟨fun h => h.1, fun hv => ⟨hv, fun h => h3P' (h ▸ hv)⟩⟩]
            simp_rw [hqP']
            rw [gate1SharpQ3_sumA P' hP'012 h2P' o']
            unfold gate1SharpQ
            have h3er : (3 : Fin 4) ∉ P'.erase 2 := fun h => h3P' (Finset.mem_of_mem_erase h)
            rw [ite_eq_right h3er, one_mul,
                show P'.erase 2 \ {3} = P'.erase 2 from by
                  ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
                  exact ⟨fun h => h.1, fun hv => ⟨hv, fun h => h3er (h ▸ hv)⟩⟩]
          · rw [Finset.erase_eq_of_notMem h2P']
        rw [hreduce2]
        set P'' := P'.erase 2
        have hP''01 : P'' ⊆ {0, 1} := by
          intro v hv; fin_cases v
          · decide
          · decide
          · exact absurd hv (Finset.notMem_erase 2 P')
          · exact absurd (Finset.mem_of_mem_erase hv) h3P'
        have hAP'' : A ⊆ P'' := fun v hv =>
          Finset.mem_erase.mpr ⟨fun h => h2A (h ▸ hv), hAP' hv⟩
        have hA01 : A ⊆ {0, 1} := Finset.Subset.trans hAP'' hP''01
        have h3P'' : (3 : Fin 4) ∉ P'' := fun h => h3P' (Finset.mem_of_mem_erase h)
        have hconst : ∀ o', gate1SharpQ P'' o' = ((1 : ℝ) / 2) ^ P''.card := fun o' => by
          unfold gate1SharpQ
          rw [ite_eq_right h3P'', one_mul,
              show P'' \ {3} = P'' from by
                ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
                exact ⟨fun h => h.1, fun hv => ⟨hv, fun h => h3P'' (h ▸ hv)⟩⟩,
              gate1SharpQ3_sub01 P'' hP''01 o']
        rw [sumOverSet_congr (fun o' _ => hconst o'), sumOverSet_const]
        unfold gate1SharpQ
        rw [ite_eq_right h3A, one_mul,
            show A \ {3} = A from by
              ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
              exact ⟨fun h => h.1, fun hv => ⟨hv, fun h => h3A (h ▸ hv)⟩⟩,
            gate1SharpQ3_sub01 A hA01 o]
        have hPA_sub : P'' \ A ⊆ {0, 1} := Finset.Subset.trans Finset.sdiff_subset hP''01
        have hprod2 : ((∏ v ∈ P'' \ A, Fintype.card (ternaryADom.Dom v) : ℕ) : ℝ) =
            (2 : ℝ) ^ (P'' \ A).card := by
          have hcard2 : ∀ v ∈ P'' \ A, Fintype.card (ternaryADom.Dom v) = 2 := fun v hv => by
            have := hPA_sub hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Fintype.card_bool
            · exact Fintype.card_bool
          rw [Finset.prod_congr rfl hcard2, Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat]
        rw [hprod2]
        have hcardEq : P''.card = (P'' \ A).card + A.card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hAP'']
        rw [hcardEq, pow_add, ← mul_assoc]
        have hcancel : (2 : ℝ) ^ (P'' \ A).card * ((1 : ℝ) / 2) ^ (P'' \ A).card = 1 := by
          rw [← mul_pow]; norm_num
        rw [hcancel, one_mul]

lemma gate1SharpModel_isParentLocal : IsParentLocal gate1SharpModel := by
  intro P o₁ o₂ h
  show gate1SharpQ P o₁ = gate1SharpQ P o₂
  unfold gate1SharpQ
  congr 1
  set S := P \ {3}
  have hSP : S ⊆ P := Finset.sdiff_subset
  unfold gate1SharpQ3
  by_cases h0 : S = ∅
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : S = {0}
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : S = {1}
  · rw [ite_eq_left h2, ite_eq_left h2]
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : S = {2}
  · rw [ite_eq_left h3, ite_eq_left h3]
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : S = {0, 1}
  · rw [ite_eq_left h4, ite_eq_left h4]
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : S = {0, 2}
  · rw [ite_eq_left h5, ite_eq_left h5]
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : S = {1, 2}
  · rw [ite_eq_left h6, ite_eq_left h6]
    have ho1 : o₁ 1 = o₂ 1 := h 1 (Finset.mem_union_left _ (hSP (h6 ▸ by decide)))
    have ho2 : o₁ 2 = o₂ 2 := h 2 (Finset.mem_union_left _ (hSP (h6 ▸ by decide)))
    rw [ho1, ho2]
  · rw [ite_eq_right h6, ite_eq_right h6]
    have hS012 : S = {0, 1, 2} := by
      have h3not : (3 : Fin 4) ∉ S := by simp [S]
      by_cases hm0 : (0 : Fin 4) ∈ S <;> by_cases hm1 : (1 : Fin 4) ∈ S <;>
        by_cases hm2 : (2 : Fin 4) ∈ S
      · ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3not]
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3not]) h4
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3not]) h5
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3not]) h1
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3not]) h6
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3not]) h2
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3not]) h3
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1, hm2, h3not]) h0
    have ho0 : o₁ 0 = o₂ 0 := h 0 (Finset.mem_union_left _ (hSP (hS012 ▸ by decide)))
    have ho1 : o₁ 1 = o₂ 1 := h 1 (Finset.mem_union_left _ (hSP (hS012 ▸ by decide)))
    have ho2 : o₁ 2 = o₂ 2 := h 2 (Finset.mem_union_left _ (hSP (hS012 ▸ by decide)))
    rw [ho0, ho1, ho2]

/-- In ANY `CausalModel walshObsGraph D` whose latent `DomU 1` has at most 2 states, the two
residual vectors `Δ₁(a) = Q{1,2} - Q{1} Q{2}` and `Δ₂(a) = Q{0,1,2} - Q{0,1} Q{2}` (at fixed
`b, y`) are proportional, hence every `2 × 2` determinant `Δ₁(a₁) Δ₂(a₂) - Δ₁(a₂) Δ₂(a₁)` vanishes. -/
private lemma walshObs_le2_residual_det_zero {D : ObsDomain (Fin 4)}
    (N : CausalModel walshObsGraph D) (hle : Fintype.card (N.DomU 1) ≤ 2)
    (b : D.Dom 0) (y : D.Dom 1) (a₁ a₂ : D.Dom 2) :
    let Δ₁ (a : D.Dom 2) :=
      N.Q {1, 2} (mkObs4 b y a) - N.Q {1} (mkObs4 b y a) * N.Q {2} (mkObs4 b y a)
    let Δ₂ (a : D.Dom 2) :=
      N.Q {0, 1, 2} (mkObs4 b y a) - N.Q {0, 1} (mkObs4 b y a) * N.Q {2} (mkObs4 b y a)
    Δ₁ a₁ * Δ₂ a₂ - Δ₁ a₂ * Δ₂ a₁ = 0 := by
  intro Δ₁ Δ₂
  let _ := N.finU; let _ := N.decU; let _ := N.nonemptyU
  let a₀ : D.Dom 2 := Classical.arbitrary (D.Dom 2)
  let u₀_def : N.DomU 0 := Classical.arbitrary (N.DomU 0)
  have hsumL : ∀ f : (∀ u : Fin 2, N.DomU u) → ℝ,
      ∑ l, f l = ∑ u₁ : N.DomU 1, ∑ u₀ : N.DomU 0, f (mkLat2Dep u₀ u₁) := fun f => by
    rw [sum_fin2_dep, Finset.sum_comm]
  let w (v : N.DomU 1) : ℝ := N.pU 1 v
  let K (v : N.DomU 1) (a : D.Dom 2) : ℝ := N.pV 2 (mkObs4 b y a) (mkLat2Dep u₀_def v)
  let α₁ (v : N.DomU 1) : ℝ :=
    ∑ u₀ : N.DomU 0, N.pU 0 u₀ * N.pV 1 (mkObs4 b y a₀) (mkLat2Dep u₀ v)
  let α₂ (v : N.DomU 1) : ℝ :=
    ∑ u₀ : N.DomU 0,
      N.pU 0 u₀ * (N.pV 0 (mkObs4 b y a₀) (mkLat2Dep u₀ v) * N.pV 1 (mkObs4 b y a₀) (mkLat2Dep u₀ v))
  have hp0_eq : ∀ a u₀ v,
      N.pV 0 (mkObs4 b y a) (mkLat2Dep u₀ v) = N.pV 0 (mkObs4 b y a₀) (mkLat2Dep u₀ v) :=
    fun a u₀ v => N.pV_local 0 _ _ _ _ rfl (fun _ h => by simp [walshObsGraph] at h) (fun _ _ => rfl)
  have hp1_eq : ∀ a u₀ v,
      N.pV 1 (mkObs4 b y a) (mkLat2Dep u₀ v) = N.pV 1 (mkObs4 b y a₀) (mkLat2Dep u₀ v) :=
    fun a u₀ v => N.pV_local 1 _ _ _ _ rfl (fun _ h => by simp [walshObsGraph] at h) (fun _ _ => rfl)
  have hp2_eq : ∀ a u₀ v, N.pV 2 (mkObs4 b y a) (mkLat2Dep u₀ v) = K v a :=
    fun a u₀ v => N.pV_local 2 _ _ _ _ rfl (fun _ _ => rfl) (fun u hu => by
      fin_cases u
      · simp [walshObsGraph, SemiMarkovianGraph.uHasChild] at hu
      · rfl)
  have hQ2 : ∀ a, N.Q {2} (mkObs4 b y a) = ∑ v : N.DomU 1, w v * K v a := fun a => by
    unfold CausalModel.Q
    rw [hsumL]
    apply Finset.sum_congr rfl; intro v _
    have hrew : ∀ u₀, (∏ x ∈ ({2} : Finset (Fin 4)), N.pV x (mkObs4 b y a) (mkLat2Dep u₀ v)) *
        (∏ u : Fin 2, N.pU u (mkLat2Dep u₀ v u)) = N.pU 0 u₀ * (w v * K v a) := fun u₀ => by
      rw [Finset.prod_singleton, Fin.prod_univ_two, hp2_eq a u₀ v]; dsimp only [w, mkLat2Dep]; ring
    simp_rw [hrew, ← Finset.sum_mul, N.pU_sum_one 0, one_mul]
  have hQ1 : ∀ a, N.Q {1} (mkObs4 b y a) = ∑ v : N.DomU 1, w v * α₁ v := fun a => by
    unfold CausalModel.Q
    rw [hsumL]
    apply Finset.sum_congr rfl; intro v _
    have hrew : ∀ u₀, (∏ x ∈ ({1} : Finset (Fin 4)), N.pV x (mkObs4 b y a) (mkLat2Dep u₀ v)) *
        (∏ u : Fin 2, N.pU u (mkLat2Dep u₀ v u)) =
        w v * (N.pU 0 u₀ * N.pV 1 (mkObs4 b y a₀) (mkLat2Dep u₀ v)) := fun u₀ => by
      rw [Finset.prod_singleton, Fin.prod_univ_two, hp1_eq a u₀ v]; dsimp only [w, mkLat2Dep]; ring
    simp_rw [hrew, ← Finset.mul_sum]; rfl
  have hQ01 : ∀ a, N.Q {0, 1} (mkObs4 b y a) = ∑ v : N.DomU 1, w v * α₂ v := fun a => by
    unfold CausalModel.Q
    rw [hsumL]
    apply Finset.sum_congr rfl; intro v _
    have hrew : ∀ u₀, (∏ x ∈ ({0, 1} : Finset (Fin 4)), N.pV x (mkObs4 b y a) (mkLat2Dep u₀ v)) *
        (∏ u : Fin 2, N.pU u (mkLat2Dep u₀ v u)) =
        w v * (N.pU 0 u₀ * (N.pV 0 (mkObs4 b y a₀) (mkLat2Dep u₀ v) *
          N.pV 1 (mkObs4 b y a₀) (mkLat2Dep u₀ v))) := fun u₀ => by
      rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
          Finset.prod_singleton, Fin.prod_univ_two, hp0_eq a u₀ v, hp1_eq a u₀ v]
      dsimp only [w, mkLat2Dep]; ring
    simp_rw [hrew, ← Finset.mul_sum]; rfl
  have hQ12 : ∀ a, N.Q {1, 2} (mkObs4 b y a) = ∑ v : N.DomU 1, w v * α₁ v * K v a := fun a => by
    unfold CausalModel.Q
    rw [hsumL]
    apply Finset.sum_congr rfl; intro v _
    have hrew : ∀ u₀, (∏ x ∈ ({1, 2} : Finset (Fin 4)), N.pV x (mkObs4 b y a) (mkLat2Dep u₀ v)) *
        (∏ u : Fin 2, N.pU u (mkLat2Dep u₀ v u)) =
        (N.pU 0 u₀ * N.pV 1 (mkObs4 b y a₀) (mkLat2Dep u₀ v)) * (w v * K v a) := fun u₀ => by
      rw [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.prod_singleton, Fin.prod_univ_two, hp1_eq a u₀ v, hp2_eq a u₀ v]
      dsimp only [w, mkLat2Dep]; ring
    simp_rw [hrew, ← Finset.sum_mul]
    dsimp only [α₁]; ring
  have hQ012 : ∀ a, N.Q {0, 1, 2} (mkObs4 b y a) = ∑ v : N.DomU 1, w v * α₂ v * K v a := fun a => by
    unfold CausalModel.Q
    rw [hsumL]
    apply Finset.sum_congr rfl; intro v _
    have hrew : ∀ u₀, (∏ x ∈ ({0, 1, 2} : Finset (Fin 4)), N.pV x (mkObs4 b y a) (mkLat2Dep u₀ v)) *
        (∏ u : Fin 2, N.pU u (mkLat2Dep u₀ v u)) =
        (N.pU 0 u₀ * (N.pV 0 (mkObs4 b y a₀) (mkLat2Dep u₀ v) *
          N.pV 1 (mkObs4 b y a₀) (mkLat2Dep u₀ v))) *
          (w v * K v a) := fun u₀ => by
      rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.prod_singleton, Fin.prod_univ_two, hp0_eq a u₀ v, hp1_eq a u₀ v, hp2_eq a u₀ v]
      dsimp only [w, mkLat2Dep]; ring
    simp_rw [hrew, ← Finset.sum_mul]
    dsimp only [α₂]; ring
  let u (v : N.DomU 1) (a : D.Dom 2) : ℝ := K v a - N.Q {2} (mkObs4 b y a)
  have hu_sum : ∀ a, ∑ v : N.DomU 1, w v * u v a = 0 := fun a => by
    dsimp only [u]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← hQ2 a, ← Finset.sum_mul,
        show ∑ v : N.DomU 1, w v = 1 from N.pU_sum_one 1, one_mul, sub_self]
  have hΔ₁ : ∀ a, Δ₁ a = ∑ v : N.DomU 1, α₁ v * (w v * u v a) := fun a => by
    dsimp only [Δ₁, u]
    rw [hQ12 a, hQ1 a, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  have hΔ₂ : ∀ a, Δ₂ a = ∑ v : N.DomU 1, α₂ v * (w v * u v a) := fun a => by
    dsimp only [Δ₂, u]
    rw [hQ012 a, hQ01 a, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  have hpos_card : 0 < Fintype.card (N.DomU 1) := Fintype.card_pos
  have hcases : Fintype.card (N.DomU 1) = 1 ∨ Fintype.card (N.DomU 1) = 2 := by omega
  rcases hcases with hc1 | hc2
  · let e1 : N.DomU 1 ≃ Fin 1 := Fintype.equivFinOfCardEq hc1
    have hzero : ∀ a, Δ₁ a = 0 := fun a => by
      have hs := hu_sum a
      rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_one] at hs
      rw [hΔ₁ a, ← Equiv.sum_comp e1.symm, Fin.sum_univ_one, hs, mul_zero]
    rw [hzero a₁, hzero a₂]; ring
  · let e2 : N.DomU 1 ≃ Fin 2 := Fintype.equivFinOfCardEq hc2
    let v0 := e2.symm 0
    let v1 := e2.symm 1
    have hrel : ∀ a, w v1 * u v1 a = -(w v0 * u v0 a) := fun a => by
      have hs := hu_sum a
      rw [← Equiv.sum_comp e2.symm, Fin.sum_univ_two] at hs
      linarith
    have hΔ₁' : ∀ a, Δ₁ a = (α₁ v0 - α₁ v1) * (w v0 * u v0 a) := fun a => by
      rw [hΔ₁ a, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two]
      show α₁ v0 * (w v0 * u v0 a) + α₁ v1 * (w v1 * u v1 a) = _
      rw [hrel a]; ring
    have hΔ₂' : ∀ a, Δ₂ a = (α₂ v0 - α₂ v1) * (w v0 * u v0 a) := fun a => by
      rw [hΔ₂ a, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two]
      show α₂ v0 * (w v0 * u v0 a) + α₂ v1 * (w v1 * u v1 a) = _
      rw [hrel a]; ring
    rw [hΔ₁' a₁, hΔ₁' a₂, hΔ₂' a₁, hΔ₂' a₂]; ring

/-- **Gate 1 3-State Sharpness (`gate1_three_state_sharp`):**
For ternary `A` (`ternaryADom`) and ANY `t > 0`, NO `CausalModel walshObsGraph ternaryADom`
with `Fintype.card (N.DomU 1) ≤ 2` can realize the channel-`A` smoothed `gate1SharpModel`
even on just the three scopes `{2}, {1, 2}, {0, 1, 2}`! -/
theorem gate1_three_state_sharp (t : ℝ) (ht : 0 < t) :
    ¬ ∃ N : CausalModel walshObsGraph ternaryADom,
      Fintype.card (N.DomU 1) ≤ 2 ∧
      (∀ o, N.Q {2} o = (1 - t) / 3 * gate1SharpModel.q ∅ o + t * gate1SharpModel.q {2} o) ∧
      (∀ o, N.Q {1, 2} o = (1 - t) / 3 * gate1SharpModel.q {1} o + t * gate1SharpModel.q {1, 2} o) ∧
      (∀ o, N.Q {0, 1, 2} o = (1 - t) / 3 * gate1SharpModel.q {0, 1} o + t * gate1SharpModel.q {0, 1, 2} o) := by
  rintro ⟨N, hle, hQ2, hQ12, hQ012⟩
  have hsum12 : ∀ o, ∑ a : Fin 3, N.Q {1, 2} (Function.update o 2 a) = N.Q {1} o := by
    intro o
    unfold CausalModel.Q
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro lat _
    have hrew : ∀ a : Fin 3,
        (∏ v ∈ ({1, 2} : Finset (Fin 4)), N.pV v (Function.update o 2 a) lat) *
          (∏ u : Fin 2, N.pU u (lat u)) =
        N.pV 2 (Function.update o 2 a) lat *
          ((∏ v ∈ ({1} : Finset (Fin 4)), N.pV v o lat) * (∏ u : Fin 2, N.pU u (lat u))) := by
      intro a
      rw [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.prod_singleton, Finset.prod_singleton]
      have h1eq : N.pV 1 (Function.update o 2 a) lat = N.pV 1 o lat :=
        N.pV_local 1 _ _ _ _ (Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) a o)
          (fun _ h => by simp [walshObsGraph] at h) (fun _ _ => rfl)
      rw [h1eq]; ring
    simp_rw [hrew, ← Finset.sum_mul]
    have hsum2 : ∑ a : Fin 3, N.pV 2 (Function.update o 2 a) lat = 1 := N.pV_sum_one 2 o lat
    rw [hsum2, one_mul]
  have hsum012 : ∀ o, ∑ a : Fin 3, N.Q {0, 1, 2} (Function.update o 2 a) = N.Q {0, 1} o := by
    intro o
    unfold CausalModel.Q
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro lat _
    have hrew : ∀ a : Fin 3,
        (∏ v ∈ ({0, 1, 2} : Finset (Fin 4)), N.pV v (Function.update o 2 a) lat) *
          (∏ u : Fin 2, N.pU u (lat u)) =
        N.pV 2 (Function.update o 2 a) lat *
          ((∏ v ∈ ({0, 1} : Finset (Fin 4)), N.pV v o lat) * (∏ u : Fin 2, N.pU u (lat u))) := by
      intro a
      rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
          Finset.prod_singleton, Finset.prod_singleton]
      have h0eq : N.pV 0 (Function.update o 2 a) lat = N.pV 0 o lat :=
        N.pV_local 0 _ _ _ _ (Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) a o)
          (fun _ h => by simp [walshObsGraph] at h) (fun _ _ => rfl)
      have h1eq : N.pV 1 (Function.update o 2 a) lat = N.pV 1 o lat :=
        N.pV_local 1 _ _ _ _ (Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) a o)
          (fun _ h => by simp [walshObsGraph] at h) (fun _ _ => rfl)
      rw [h0eq, h1eq]; ring
    simp_rw [hrew, ← Finset.sum_mul]
    have hsum2 : ∑ a : Fin 3, N.pV 2 (Function.update o 2 a) lat = 1 := N.pV_sum_one 2 o lat
    rw [hsum2, one_mul]
  have hval2 : ∀ a : Fin 3, N.Q {2} (mkObs4 (D := ternaryADom) false false a) = 1 / 3 := by
    intro a; rw [hQ2]
    show (1 - t) / 3 * gate1SharpQ ∅ _ + t * gate1SharpQ {2} _ = 1 / 3
    unfold gate1SharpQ
    rw [ite_eq_right (by decide : (3 : Fin 4) ∉ (∅ : Finset (Fin 4))),
        ite_eq_right (by decide : (3 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        show (∅ : Finset (Fin 4)) \ {3} = ∅ from by decide,
        show ({2} : Finset (Fin 4)) \ {3} = {2} from by decide,
        gate1SharpQ3_empty, gate1SharpQ3_2]
    ring
  have hval12 : ∀ a : Fin 3, N.Q {1, 2} (mkObs4 (D := ternaryADom) false false a) =
      1 / 6 + t * sharpR1 a := by
    intro a; rw [hQ12]
    show (1 - t) / 3 * gate1SharpQ {1} _ + t * gate1SharpQ {1, 2} _ = _
    unfold gate1SharpQ
    rw [ite_eq_right (by decide : (3 : Fin 4) ∉ ({1} : Finset (Fin 4))),
        ite_eq_right (by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        show ({1} : Finset (Fin 4)) \ {3} = {1} from by decide,
        show ({1, 2} : Finset (Fin 4)) \ {3} = {1, 2} from by decide,
        gate1SharpQ3_1, gate1SharpQ3_12]
    have h1 : mkObs4 (D := ternaryADom) false false a 1 = false := rfl
    have h2 : mkObs4 (D := ternaryADom) false false a 2 = a := rfl
    rw [h1, h2, show wchi false = 1 from rfl]; ring
  have hval012 : ∀ a : Fin 3, N.Q {0, 1, 2} (mkObs4 (D := ternaryADom) false false a) =
      1 / 12 + t * ((1 / 2) * sharpR1 a + sharpR2 a) := by
    intro a; rw [hQ012]
    show (1 - t) / 3 * gate1SharpQ {0, 1} _ + t * gate1SharpQ {0, 1, 2} _ = _
    unfold gate1SharpQ
    rw [ite_eq_right (by decide : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))),
        ite_eq_right (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))),
        show ({0, 1} : Finset (Fin 4)) \ {3} = {0, 1} from by decide,
        show ({0, 1, 2} : Finset (Fin 4)) \ {3} = {0, 1, 2} from by decide,
        gate1SharpQ3_01, gate1SharpQ3_012]
    have h0 : mkObs4 (D := ternaryADom) false false a 0 = false := rfl
    have h1 : mkObs4 (D := ternaryADom) false false a 1 = false := rfl
    have h2 : mkObs4 (D := ternaryADom) false false a 2 = a := rfl
    rw [h0, h1, h2, show wchi false = 1 from rfl]; ring
  have hupd_mk : ∀ a a' : Fin 3,
      Function.update (mkObs4 (D := ternaryADom) false false a) 2 a' =
        mkObs4 (D := ternaryADom) false false a' := fun a a' => by
    funext v; fin_cases v
    · exact Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) _ _
    · exact Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) _ _
    · exact Function.update_self 2 _ _
    · exact Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2) _ _
  have hval1 : ∀ a : Fin 3, N.Q {1} (mkObs4 (D := ternaryADom) false false a) = 1 / 2 := by
    intro a
    rw [← hsum12, Fin.sum_univ_three, hupd_mk, hupd_mk, hupd_mk,
        hval12, hval12, hval12, sharpR1_0, sharpR1_1, sharpR1_2]
    ring
  have hval01 : ∀ a : Fin 3, N.Q {0, 1} (mkObs4 (D := ternaryADom) false false a) = 1 / 4 := by
    intro a
    rw [← hsum012, Fin.sum_univ_three, hupd_mk, hupd_mk, hupd_mk,
        hval012, hval012, hval012, sharpR1_0, sharpR1_1, sharpR1_2,
        sharpR2_0, sharpR2_1, sharpR2_2]
    ring
  have hdet := walshObs_le2_residual_det_zero N hle false false (0 : Fin 3) (1 : Fin 3)
  dsimp only at hdet
  rw [hval2 0, hval2 1, hval1 0, hval1 1, hval01 0, hval01 1,
      hval12 0, hval12 1, hval012 0, hval012 1,
      sharpR1_0, sharpR1_1, sharpR2_0, sharpR2_1] at hdet
  have hsq576 : t ^ 2 / 576 = 0 := by
    calc t ^ 2 / 576
        = (1 / 6 + t * (1 / 24) - 1 / 2 * (1 / 3)) *
            (1 / 12 + t * (1 / 2 * -(1 / 24) + 1 / 24) - 1 / 4 * (1 / 3)) -
          (1 / 6 + t * -(1 / 24) - 1 / 2 * (1 / 3)) *
            (1 / 12 + t * (1 / 2 * (1 / 24) + 0) - 1 / 4 * (1 / 3)) := by ring
      _ = 0 := hdet
  have hsq : t ^ 2 = 0 := by linarith
  have ht0 : t = 0 := sq_eq_zero_iff.mp hsq
  linarith

/-! ### 3. Gate 2 Projected Bow Non-Character-Exposing 2-State Channel-A Transport -/

/-- The 2-node bow graph (`0 = Y`, `1 = A`, directed `0 → 1`, bidirected `0 ↔ 1`). -/
def bowGraph : SemiMarkovianGraph (Fin 2) Unit where
  dir x y := x = 0 ∧ y = 1
  decDir x y := inferInstance
  uChild₁ _ := 0
  uChild₂ _ := 1
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 2,
        Relation.TransGen (fun x y : Fin 2 => x = 0 ∧ y = 1) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩; decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩; omega
    exact lt_irrefl v.val (hlt v v h)

private def mkObs2 {D : ObsDomain (Fin 2)} (y : D.Dom 0) (a : D.Dom 1) : ObsAssign D :=
  fun v => match v with
    | ⟨0, _⟩ => y
    | ⟨1, _⟩ => a

private lemma bow_q_empty {D : ObsDomain (Fin 2)}
    (M : CrossScopeDistrictModel bowGraph D) (o : ObsAssign D) :
    M.q ∅ o = 1 := by
  have hd := M.districtFactor ∅ o
  have hc : bowGraph.ccomps ∅ = ∅ := by ext K; simp [SemiMarkovianGraph.ccomps]
  rw [hc, Finset.prod_empty] at hd
  exact hd

private lemma bow_local_0 {D : ObsDomain (Fin 2)}
    {M : CrossScopeDistrictModel bowGraph D} (hLoc : IsParentLocal M)
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) :
    M.q {0} o₁ = M.q {0} o₂ := by
  apply hLoc {0} o₁ o₂
  intro v hv
  rcases Finset.mem_union.mp hv with hv0 | hvPa
  · have hv' : v = 0 := Finset.mem_singleton.mp hv0; subst hv'; exact h0
  · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
    have hw' : w = 0 := Finset.mem_singleton.mp hw; subst hw'
    simp [bowGraph] at hdir

private lemma bow_local_all {D : ObsDomain (Fin 2)}
    {M : CrossScopeDistrictModel bowGraph D} (hLoc : IsParentLocal M)
    (S : Finset (Fin 2)) {o₁ o₂ : ObsAssign D}
    (h0 : o₁ 0 = o₂ 0) (h1 : o₁ 1 = o₂ 1) :
    M.q S o₁ = M.q S o₂ := by
  apply hLoc S o₁ o₂
  intro v _; fin_cases v
  · exact h0
  · exact h1

/-- **Gate 2 Projected Bow Non-Character-Exposing 2-State Channel-A Transport (`bow_realize_channelA`):**
For ANY finite domain `D : ObsDomain (Fin 2)` with `2 ≤ |D.Dom 0|` and ANY parent-local
`M : CrossScopeDistrictModel bowGraph D`, there exists `δ > 0` such that for every `t ∈ (0, δ)`,
there exists a strictly positive `CausalModel bowGraph D` `N` on the **ORIGINAL** observed domain
`D` with binary latent `N.DomU () = Bool` realizing the exact channel-`A` smoothed kernel on all
scopes `S : Finset (Fin 2)`. -/
theorem bow_realize_channelA (D : ObsDomain (Fin 2))
    (h0 : 2 ≤ Fintype.card (D.Dom 0))
    (M : CrossScopeDistrictModel bowGraph D) (hLoc : IsParentLocal M) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ N : CausalModel bowGraph D,
        N.IsPositive ∧
        N.DomU () = Bool ∧
        ∀ (S : Finset (Fin 2)) (o : ObsAssign D),
          N.Q S o =
            if (1 : Fin 2) ∈ S then
              (1 - t) / (Fintype.card (D.Dom 1) : ℝ) * M.q (S.erase 1) o + t * M.q S o
            else M.q S o := by
  let y₀ : D.Dom 0 := Classical.arbitrary (D.Dom 0)
  let a₀ : D.Dom 1 := Classical.arbitrary (D.Dom 1)
  let r : D.Dom 0 → ℝ := fun y => M.q {0} (mkObs2 y a₀)
  let q1 : D.Dom 0 → D.Dom 1 → ℝ := fun y a => M.q {1} (mkObs2 y a)
  let q01 : D.Dom 0 → D.Dom 1 → ℝ := fun y a => M.q {0, 1} (mkObs2 y a)
  have hr_pos : ∀ y, 0 < r y := fun y => M.pos {0} _
  have hq1_pos : ∀ y a, 0 < q1 y a := fun y a => M.pos {1} _
  have hr_eq : ∀ o : ObsAssign D, M.q {0} o = r (o 0) :=
    fun o => bow_local_0 hLoc rfl
  have hq1_eq : ∀ o : ObsAssign D, M.q {1} o = q1 (o 0) (o 1) :=
    fun o => bow_local_all hLoc {1} rfl rfl
  have hq01_eq : ∀ o : ObsAssign D, M.q {0, 1} o = q01 (o 0) (o 1) :=
    fun o => bow_local_all hLoc {0, 1} rfl rfl
  have hr_sum : ∑ y : D.Dom 0, r y = 1 := by
    have hm := M.ancMarginal (Finset.empty_subset {0}) (by decide) (mkObs2 y₀ a₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, bow_q_empty] at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro y _
    rw [hr_eq, Function.update_self]
  have hq1_sumA : ∀ y, ∑ a : D.Dom 1, q1 y a = 1 := fun y => by
    have hm := M.ancMarginal (Finset.empty_subset {1}) (by decide) (mkObs2 y a₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, bow_q_empty] at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro a _
    rw [hq1_eq, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]; rfl
  have hq01_sumA : ∀ y, ∑ a : D.Dom 1, q01 y a = r y := fun y => by
    have hm := M.ancMarginal (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (by decide)
      (mkObs2 y a₀)
    have hsd : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
    rw [hsd, sumOverSet_singleton_eq, hr_eq] at hm
    change _ = r y at hm
    rw [← hm]
    apply Finset.sum_congr rfl; intro a _
    rw [hq01_eq, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]; rfl
  -- Zero-sum nowhere-zero perturbation `g : D.Dom 0 → ℝ` with `|g y| < r y`
  let g₀ : D.Dom 0 → ℝ := fun y =>
    if y = y₀ then ((Fintype.card (D.Dom 0) : ℝ) - 1) else -1
  have hg₀_ne : ∀ y, g₀ y ≠ 0 := by
    intro y; dsimp only [g₀]
    by_cases hy : y = y₀
    · rw [ite_eq_left hy]
      have h2r : (2 : ℝ) ≤ (Fintype.card (D.Dom 0) : ℝ) := by exact_mod_cast h0
      linarith
    · rw [ite_eq_right hy]; norm_num
  have hg₀_sum : ∑ y : D.Dom 0, g₀ y = 0 := by
    rw [← Finset.add_sum_erase Finset.univ g₀ (Finset.mem_univ y₀)]
    have h0term : g₀ y₀ = (Fintype.card (D.Dom 0) : ℝ) - 1 := by
      dsimp only [g₀]; rw [ite_eq_left rfl]
    have hrest : ∑ y ∈ Finset.univ.erase y₀, g₀ y = -((Fintype.card (D.Dom 0) : ℝ) - 1) := by
      have heq : ∀ y ∈ Finset.univ.erase y₀, g₀ y = -1 := fun y hy => by
        dsimp only [g₀]; rw [ite_eq_right (Finset.mem_erase.mp hy).1]
      rw [Finset.sum_congr rfl heq, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, nsmul_eq_mul]
      have h1le : 1 ≤ Fintype.card (D.Dom 0) := by omega
      rw [Nat.cast_sub h1le, Nat.cast_one]; ring
    rw [h0term, hrest]; ring
  let Rinv : ℝ := 1 + ∑ y : D.Dom 0, (r y)⁻¹
  have hRinv_pos : 0 < Rinv := by
    dsimp only [Rinv]
    have hnn : 0 ≤ ∑ y : D.Dom 0, (r y)⁻¹ :=
      Finset.sum_nonneg (fun y _ => le_of_lt (inv_pos.mpr (hr_pos y)))
    linarith
  let Mg : ℝ := 1 + ∑ y : D.Dom 0, |g₀ y|
  have hMg_pos : 0 < Mg := by
    dsimp only [Mg]
    have hnn : 0 ≤ ∑ y : D.Dom 0, |g₀ y| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let epsG : ℝ := 1 / (2 * Rinv * Mg)
  have hepsG_pos : 0 < epsG := one_div_pos.mpr (by positivity)
  let g : D.Dom 0 → ℝ := fun y => epsG * g₀ y
  have hg_ne : ∀ y, g y ≠ 0 := fun y => mul_ne_zero (ne_of_gt hepsG_pos) (hg₀_ne y)
  have hg_sum : ∑ y : D.Dom 0, g y = 0 := by
    dsimp only [g]; rw [← Finset.mul_sum, hg₀_sum, mul_zero]
  have hg_small : ∀ y, |g y| < r y := by
    intro y
    have hle1 : |g₀ y| ≤ ∑ y' : D.Dom 0, |g₀ y'| :=
      Finset.single_le_sum (f := fun y' => |g₀ y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    have hltM : |g₀ y| < Mg := by dsimp only [Mg]; linarith
    have hRle : (r y)⁻¹ ≤ ∑ y' : D.Dom 0, (r y')⁻¹ :=
      Finset.single_le_sum (fun y' _ => le_of_lt (inv_pos.mpr (hr_pos y'))) (Finset.mem_univ y)
    have hRlt : (r y)⁻¹ < Rinv := by dsimp only [Rinv]; linarith
    have h1_lt : 1 < Rinv * r y := by
      have hm := mul_lt_mul_of_pos_right hRlt (hr_pos y)
      rwa [inv_mul_cancel₀ (ne_of_gt (hr_pos y))] at hm
    have habs : |g y| = epsG * |g₀ y| := by dsimp only [g]; rw [abs_mul, abs_of_pos hepsG_pos]
    rw [habs]
    have h1 : epsG * |g₀ y| < epsG * Mg := mul_lt_mul_of_pos_left hltM hepsG_pos
    have h2 : epsG * Mg = 1 / (2 * Rinv) := by
      dsimp only [epsG]
      rw [div_mul_eq_mul_div, mul_div_mul_right 1 (2 * Rinv) (ne_of_gt hMg_pos)]
    have h3 : 1 / (2 * Rinv) < r y := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Rinv)]
      have hrew : r y * (2 * Rinv) = 2 * (Rinv * r y) := by ring
      linarith
    linarith
  -- Slope `α₀(y, a)` for `A = 1`
  let α₀ : D.Dom 0 → D.Dom 1 → ℝ := fun y a => (q01 y a - r y * q1 y a) / g y
  have hα₀_sum : ∀ y, ∑ a : D.Dom 1, α₀ y a = 0 := fun y => by
    dsimp only [α₀]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hq01_sumA y, ← Finset.mul_sum,
        hq1_sumA y, mul_one, sub_self, zero_div]
  let K : ℝ := 1 + ∑ y : D.Dom 0, ∑ a : D.Dom 1, |α₀ y a|
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hnn : 0 ≤ ∑ y : D.Dom 0, ∑ a : D.Dom 1, |α₀ y a| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    linarith
  have hK_bound : ∀ y a, |α₀ y a| ≤ K := fun y a => by
    have h1 : |α₀ y a| ≤ ∑ a' : D.Dom 1, |α₀ y a'| :=
      Finset.single_le_sum (f := fun a' => |α₀ y a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 : (∑ a' : D.Dom 1, |α₀ y a'|) ≤ ∑ y' : D.Dom 0, ∑ a' : D.Dom 1, |α₀ y' a'| :=
      Finset.single_le_sum (f := fun y' => ∑ a' : D.Dom 1, |α₀ y' a'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ y)
    dsimp only [K]; linarith
  have hcard1_pos : (0 : ℝ) < (Fintype.card (D.Dom 1) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := min ((1 : ℝ) / 2) (1 / (2 * (Fintype.card (D.Dom 1) : ℝ) * K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  intro t ht_pos ht_lt
  have ht_half : t < 1 / 2 := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht_K : t < 1 / (2 * (Fintype.card (D.Dom 1) : ℝ) * K) :=
    lt_of_lt_of_le ht_lt (min_le_right _ _)
  let pY : D.Dom 0 → Bool → ℝ := fun y u => r y + wchi u * g y
  let cA : D.Dom 0 → D.Dom 1 → ℝ := fun y a =>
    (1 - t) / (Fintype.card (D.Dom 1) : ℝ) + t * q1 y a
  let pA : D.Dom 0 → D.Dom 1 → Bool → ℝ := fun y a u => cA y a + wchi u * (t * α₀ y a)
  have hpY_pos : ∀ y u, 0 < pY y u := fun y u => by
    dsimp only [pY]
    have habs : |wchi u * g y| < r y := by rw [abs_mul, abs_wchi, one_mul]; exact hg_small y
    linarith [(abs_lt.mp habs).1]
  have hpY_sum : ∀ u, ∑ y : D.Dom 0, pY y u = 1 := fun u => by
    dsimp only [pY]
    rw [Finset.sum_add_distrib, hr_sum, ← Finset.mul_sum, hg_sum, mul_zero, add_zero]
  have hpA_pos : ∀ y a u, 0 < pA y a u := fun y a u => by
    dsimp only [pA, cA]
    have h1 : 1 / (2 * (Fintype.card (D.Dom 1) : ℝ)) < (1 - t) / (Fintype.card (D.Dom 1) : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hcard1_pos]
      have h2t : (1 : ℝ) < (1 - t) * 2 := by linarith
      have hm := mul_lt_mul_of_pos_right h2t hcard1_pos
      calc 1 * (Fintype.card (D.Dom 1) : ℝ)
          < (1 - t) * 2 * (Fintype.card (D.Dom 1) : ℝ) := hm
        _ = (1 - t) * (2 * (Fintype.card (D.Dom 1) : ℝ)) := by ring
    have h2 : 0 < t * q1 y a := mul_pos ht_pos (hq1_pos y a)
    have hKt : t * K < 1 / (2 * (Fintype.card (D.Dom 1) : ℝ)) := by
      have hm := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Fintype.card (D.Dom 1) : ℝ) * K)).mp ht_K
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Fintype.card (D.Dom 1) : ℝ))]
      calc (t * K) * (2 * (Fintype.card (D.Dom 1) : ℝ))
          = t * (2 * (Fintype.card (D.Dom 1) : ℝ) * K) := by ring
        _ < 1 := hm
    have habs : |wchi u * (t * α₀ y a)| ≤ t * K := by
      rw [abs_mul, abs_wchi, one_mul, abs_mul, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left (hK_bound y a) (le_of_lt ht_pos)
    linarith [(abs_le.mp habs).1]
  have hpA_sum : ∀ y u, ∑ a : D.Dom 1, pA y a u = 1 := fun y u => by
    dsimp only [pA, cA]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard1_pos), ← Finset.mul_sum, hq1_sumA y,
        mul_one, ← Finset.mul_sum, ← Finset.mul_sum, hα₀_sum y, mul_zero, mul_zero]
    ring
  let N : CausalModel bowGraph D :=
    { DomU := fun _ => Bool
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => ⟨false⟩
      pU := fun _ _ => (1 : ℝ) / 2
      pU_nonneg := fun _ _ => by norm_num
      pU_sum_one := fun _ => by rw [Fintype.sum_bool]; norm_num
      pV := fun v o l => match v with
        | ⟨0, _⟩ => pY (o 0) (l ())
        | ⟨1, _⟩ => pA (o 0) (o 1) (l ())
      pV_nonneg := fun v o l => match v with
        | ⟨0, _⟩ => le_of_lt (hpY_pos _ _)
        | ⟨1, _⟩ => le_of_lt (hpA_pos _ _ _)
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => match v with
        | ⟨0, _⟩ => by
            have hv0 : o₁ 0 = o₂ 0 := hv
            have hl : l₁ () = l₂ () := hlat () (Or.inl rfl)
            show pY (o₁ 0) (l₁ ()) = pY (o₂ 0) (l₂ ())
            rw [hv0, hl]
        | ⟨1, _⟩ => by
            have hv1 : o₁ 1 = o₂ 1 := hv
            have ho0 : o₁ 0 = o₂ 0 := hdir 0 ⟨rfl, rfl⟩
            have hl : l₁ () = l₂ () := hlat () (Or.inr rfl)
            show pA (o₁ 0) (o₁ 1) (l₁ ()) = pA (o₂ 0) (o₂ 1) (l₂ ())
            rw [ho0, hv1, hl]
      pV_sum_one := fun v o l => match v with
        | ⟨0, _⟩ => by
            show ∑ val : D.Dom 0, pY (Function.update o 0 val 0) (l ()) = 1
            simp_rw [Function.update_self]; exact hpY_sum (l ())
        | ⟨1, _⟩ => by
            show ∑ val : D.Dom 1,
                pA (Function.update o 1 val 0) (Function.update o 1 val 1) (l ()) = 1
            simp_rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            exact hpA_sum (o 0) (l ()) }
  have hN_pos : N.IsPositive :=
    isPositive_of_pos (fun _ _ => by show (0 : ℝ) < 1 / 2; norm_num) (fun v o l => match v with
      | ⟨0, _⟩ => hpY_pos _ _
      | ⟨1, _⟩ => hpA_pos _ _ _)
  have hQ_unit : ∀ (S : Finset (Fin 2)) (o : ObsAssign D),
      N.Q S o = ((∏ v ∈ S, N.pV v o (fun _ => false)) + (∏ v ∈ S, N.pV v o (fun _ => true))) / 2 := by
    intro S o
    unfold CausalModel.Q
    let eU : (Unit → Bool) ≃ Bool := Equiv.funUnique Unit Bool
    change ∑ l : Unit → Bool, (∏ v ∈ S, N.pV v o l) * (∏ u : Unit, N.pU u (l u)) = _
    rw [← Equiv.sum_comp eU.symm, Fintype.sum_bool]
    have hprodU : ∀ l : Unit → Bool, (∏ u : Unit, N.pU u (l u)) = (1 : ℝ) / 2 := fun _ => by
      rw [show (Finset.univ : Finset Unit) = {()} from by ext u; cases u; simp,
          Finset.prod_singleton]
    simp_rw [hprodU]
    have hf : eU.symm false = fun _ => false := rfl
    have ht' : eU.symm true = fun _ => true := rfl
    rw [hf, ht']; ring
  refine ⟨N, hN_pos, rfl, ?_⟩
  intro S o
  by_cases hm0 : (0 : Fin 2) ∈ S <;> by_cases hm1 : (1 : Fin 2) ∈ S
  · have hEq : S = {0, 1} := by ext v; fin_cases v <;> simp [hm0, hm1]
    subst hEq
    rw [ite_eq_left (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))),
        show ({0, 1} : Finset (Fin 2)).erase 1 = {0} from by decide,
        hQ_unit {0, 1} o, hr_eq o, hq01_eq o]
    simp only [Finset.prod_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      Finset.prod_singleton]
    show (pY (o 0) false * pA (o 0) (o 1) false + pY (o 0) true * pA (o 0) (o 1) true) / 2 = _
    dsimp only [pY, pA, cA, α₀]
    rw [show wchi false = 1 from rfl, show wchi true = -1 from rfl]
    have hmul : g (o 0) * ((q01 (o 0) (o 1) - r (o 0) * q1 (o 0) (o 1)) / g (o 0)) =
        q01 (o 0) (o 1) - r (o 0) * q1 (o 0) (o 1) := mul_div_cancel₀ _ (hg_ne (o 0))
    calc ((r (o 0) + 1 * g (o 0)) *
            ((1 - t) / (Fintype.card (D.Dom 1) : ℝ) + t * q1 (o 0) (o 1) +
              1 * (t * ((q01 (o 0) (o 1) - r (o 0) * q1 (o 0) (o 1)) / g (o 0)))) +
          (r (o 0) + -1 * g (o 0)) *
            ((1 - t) / (Fintype.card (D.Dom 1) : ℝ) + t * q1 (o 0) (o 1) +
              -1 * (t * ((q01 (o 0) (o 1) - r (o 0) * q1 (o 0) (o 1)) / g (o 0))))) / 2
        = r (o 0) * ((1 - t) / (Fintype.card (D.Dom 1) : ℝ) + t * q1 (o 0) (o 1)) +
            t * (g (o 0) * ((q01 (o 0) (o 1) - r (o 0) * q1 (o 0) (o 1)) / g (o 0))) := by ring
      _ = r (o 0) * ((1 - t) / (Fintype.card (D.Dom 1) : ℝ) + t * q1 (o 0) (o 1)) +
            t * (q01 (o 0) (o 1) - r (o 0) * q1 (o 0) (o 1)) := by rw [hmul]
      _ = (1 - t) / (Fintype.card (D.Dom 1) : ℝ) * r (o 0) + t * q01 (o 0) (o 1) := by ring
  · have hEq : S = {0} := by ext v; fin_cases v <;> simp [hm0, hm1]
    subst hEq
    rw [ite_eq_right (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
        hQ_unit {0} o, hr_eq o, Finset.prod_singleton, Finset.prod_singleton]
    show (pY (o 0) false + pY (o 0) true) / 2 = r (o 0)
    dsimp only [pY]
    rw [show wchi false = 1 from rfl, show wchi true = -1 from rfl]; ring
  · have hEq : S = {1} := by ext v; fin_cases v <;> simp [hm0, hm1]
    subst hEq
    rw [ite_eq_left (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))),
        show ({1} : Finset (Fin 2)).erase 1 = ∅ from by decide,
        hQ_unit {1} o, bow_q_empty M o, mul_one, hq1_eq o,
        Finset.prod_singleton, Finset.prod_singleton]
    show (pA (o 0) (o 1) false + pA (o 0) (o 1) true) / 2 = _
    dsimp only [pA, cA]
    rw [show wchi false = 1 from rfl, show wchi true = -1 from rfl]; ring
  · have hEq : S = ∅ := by ext v; fin_cases v <;> simp [hm0, hm1]
    subst hEq
    rw [ite_eq_right (by decide : (1 : Fin 2) ∉ (∅ : Finset (Fin 2))),
        N.Q_empty o, bow_q_empty M o]

/-- **Gate 2 Bow Cross-Scope Twin Transport Corollary (`bow_crossScope_twin_to_SEM`):**
Any separating parent-local `CrossScopeDistrictModel` twin on `bowGraph` matching `P(Y, A)` and
separating `P(A | do(Y))` transports to a strictly positive binary-latent SEM twin on the SAME
domain `D`. -/
theorem bow_crossScope_twin_to_SEM (D : ObsDomain (Fin 2))
    (h0 : 2 ≤ Fintype.card (D.Dom 0))
    (M₁ M₂ : CrossScopeDistrictModel bowGraph D)
    (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (hObs : ∀ o, csQuery M₁ {0, 1} ∅ o = csQuery M₂ {0, 1} ∅ o)
    (o₀ : ObsAssign D)
    (hSep : csQuery M₁ {1} {0} o₀ ≠ csQuery M₂ {1} {0} o₀) :
    ∃ N₁ N₂ : CausalModel bowGraph D,
      N₁.IsPositive ∧ N₂.IsPositive ∧
      N₁.DomU () = Bool ∧ N₂.DomU () = Bool ∧
      (∀ o, N₁.QXY {0, 1} ∅ o = N₂.QXY {0, 1} ∅ o) ∧
      N₁.QXY {1} {0} o₀ ≠ N₂.QXY {1} {0} o₀ := by
  obtain ⟨δ₁, hδ₁, hreal₁⟩ := bow_realize_channelA D h0 M₁ hLoc₁
  obtain ⟨δ₂, hδ₂, hreal₂⟩ := bow_realize_channelA D h0 M₂ hLoc₂
  let t : ℝ := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := by dsimp only [t]; linarith [lt_min hδ₁ hδ₂]
  have ht1 : t < δ₁ := by dsimp only [t]; linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂]
  have ht2 : t < δ₂ := by dsimp only [t]; linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]
  obtain ⟨N₁, hpos₁, hdom₁, hQ₁⟩ := hreal₁ t ht_pos ht1
  obtain ⟨N₂, hpos₂, hdom₂, hQ₂⟩ := hreal₂ t ht_pos ht2
  have hq01_eq : ∀ o, M₁.q {0, 1} o = M₂.q {0, 1} o := by
    intro o
    have h := hObs o
    rw [csQuery_eq_anc M₁ (by decide) o, csQuery_eq_anc M₂ (by decide) o,
        show bowGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 2))) {0, 1} = {0, 1} from by decide,
        Finset.sdiff_self, sumOverSet_empty, sumOverSet_empty] at h
    exact h
  have hq0_eq : ∀ o, M₁.q {0} o = M₂.q {0} o := by
    intro o
    rw [← M₁.ancMarginal (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (by decide) o,
        ← M₂.ancMarginal (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (by decide) o]
    exact sumOverSet_congr (fun o' _ => hq01_eq o')
  have hcs1 : ∀ (M : CrossScopeDistrictModel bowGraph D) (o : ObsAssign D),
      csQuery M {1} {0} o = M.q {1} o := by
    intro M o
    rw [csQuery_eq_anc M (by decide) o,
        show bowGraph.ancIn (Finset.univ \ ({0} : Finset (Fin 2))) {1} = {1} from by decide,
        Finset.sdiff_self, sumOverSet_empty]
  have hN_obs : ∀ (N : CausalModel bowGraph D) (o : ObsAssign D),
      N.QXY {0, 1} ∅ o = N.Q {0, 1} o := by
    intro N o
    have hcompl : (∅ : Finset (Fin 2)) = Finset.univ \ {0, 1} := by decide
    rw [hcompl, N.QXY_eq_Q_of_compl]
  have hN_do : ∀ (N : CausalModel bowGraph D) (o : ObsAssign D),
      N.QXY {1} {0} o = N.Q {1} o := by
    intro N o
    have hcompl : ({0} : Finset (Fin 2)) = Finset.univ \ {1} := by decide
    rw [hcompl, N.QXY_eq_Q_of_compl]
  refine ⟨N₁, N₂, hpos₁, hpos₂, hdom₁, hdom₂, ?_, ?_⟩
  · intro o
    rw [hN_obs N₁ o, hN_obs N₂ o, hQ₁ {0, 1} o, hQ₂ {0, 1} o,
        ite_eq_left (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))),
        ite_eq_left (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))),
        show ({0, 1} : Finset (Fin 2)).erase 1 = {0} from by decide,
        hq0_eq o, hq01_eq o]
  · rw [hN_do N₁ o₀, hN_do N₂ o₀, hQ₁ {1} o₀, hQ₂ {1} o₀,
        ite_eq_left (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))),
        ite_eq_left (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))),
        show ({1} : Finset (Fin 2)).erase 1 = ∅ from by decide,
        bow_q_empty M₁ o₀, bow_q_empty M₂ o₀, mul_one]
    rw [hcs1 M₁ o₀, hcs1 M₂ o₀] at hSep
    intro heq
    have hgap := channel_gap (1 / (Fintype.card (D.Dom 1) : ℝ)) t (M₁.q {1} o₀) (M₂.q {1} o₀)
    have hmul0 : t * (M₂.q {1} o₀ - M₁.q {1} o₀) = 0 := by
      rw [← hgap]
      calc ((1 - t) * (1 / (Fintype.card (D.Dom 1) : ℝ)) + t * M₂.q {1} o₀) -
            ((1 - t) * (1 / (Fintype.card (D.Dom 1) : ℝ)) + t * M₁.q {1} o₀)
          = ((1 - t) / (Fintype.card (D.Dom 1) : ℝ) + t * M₂.q {1} o₀) -
            ((1 - t) / (Fintype.card (D.Dom 1) : ℝ) + t * M₁.q {1} o₀) := by ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with ht0 | hsub0
    · linarith
    · exact hSep (by linarith)

/-! ### 4. Universal SEM Consistency Inequality & Leaf-Premise Obstruction -/

/-- **Universal SEM Consistency Inequality (`sem_do_ge_obs`):**
For **EVERY** finite semi-Markovian ADMG `G`, **EVERY** observed domain `D`, **EVERY**
`CausalModel G D` `M`, **EVERY** pair of vertices `b, a : V`, and **EVERY** observation `o`:
  `P(B = b, A = a) ≤ P(A = a | do(B = b))` (i.e., `M.QXY {b, a} ∅ o ≤ M.QXY {a} {b} o`). -/
theorem sem_do_ge_obs {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (b a : V) (o : ObsAssign D) :
    M.QXY {b, a} ∅ o ≤ M.QXY {a} {b} o := by
  unfold CausalModel.QXY
  have hset : ({b, a} : Finset V) ∪ ∅ = {a} ∪ {b} := by
    ext v; simp [or_comm]
  rw [hset, Finset.sdiff_empty]
  apply Finset.sum_le_sum
  intro o' _
  unfold CausalModel.Q
  apply Finset.sum_le_sum
  intro lat _
  have hpv_le1 : M.pV b o' lat ≤ 1 := by
    have hsum := M.pV_sum_one b o' lat
    have hle := Finset.single_le_sum
      (f := fun val : D.Dom b => M.pV b (Function.update o' b val) lat)
      (fun val _ => M.pV_nonneg b (Function.update o' b val) lat)
      (Finset.mem_univ (o' b))
    rw [Function.update_eq_self, hsum] at hle
    exact hle
  have her : Finset.univ \ ({b} : Finset V) = Finset.univ.erase b := by
    ext v; simp [Finset.mem_sdiff, Finset.mem_erase]
  rw [her, ← Finset.mul_prod_erase Finset.univ (fun v => M.pV v o' lat) (Finset.mem_univ b),
      mul_assoc]
  have hrest_nn : 0 ≤ (∏ v ∈ Finset.univ.erase b, M.pV v o' lat) * (∏ u : U, M.pU u (lat u)) :=
    mul_nonneg (Finset.prod_nonneg (fun v _ => M.pV_nonneg v o' lat))
      (Finset.prod_nonneg (fun u _ => M.pU_nonneg u (lat u)))
  calc M.pV b o' lat * ((∏ v ∈ Finset.univ.erase b, M.pV v o' lat) * (∏ u : U, M.pU u (lat u)))
      ≤ 1 * ((∏ v ∈ Finset.univ.erase b, M.pV v o' lat) * (∏ u : U, M.pU u (lat u))) :=
        mul_le_mul_of_nonneg_right hpv_le1 hrest_nn
    _ = (∏ v ∈ Finset.univ.erase b, M.pV v o' lat) * (∏ u : U, M.pU u (lat u)) := one_mul _

/-! #### Concrete Binary Bow Consistency Obstruction (`bow_consistency_obstruction`) -/

private noncomputable def bowObsR (y : Bool) : ℝ := if y then 3 / 5 else 2 / 5

private noncomputable def bowObsJ (y a : Bool) : ℝ :=
  match y, a with
  | false, false => 1 / 5
  | false, true => 1 / 5
  | true, false => 1 / 5
  | true, true => 2 / 5

private noncomputable def bowObsC (y a : Bool) : ℝ :=
  match y, a with
  | false, false => 3 / 4
  | false, true => 1 / 4
  | true, false => 7 / 8
  | true, true => 1 / 8

private noncomputable def bowObsQ (S : Finset (Fin 2)) (o : ObsAssign (binObsDom (Fin 2))) : ℝ :=
  if S = ∅ then 1
  else if S = {0} then bowObsR (o 0)
  else if S = {1} then bowObsC (o 0) (o 1)
  else bowObsJ (o 0) (o 1)

private lemma bowObsQ_empty (o : ObsAssign (binObsDom (Fin 2))) : bowObsQ ∅ o = 1 := by
  unfold bowObsQ; rw [ite_eq_left rfl]

private lemma bowObsQ_0 (o : ObsAssign (binObsDom (Fin 2))) : bowObsQ {0} o = bowObsR (o 0) := by
  unfold bowObsQ; rw [ite_eq_right (by decide), ite_eq_left rfl]

private lemma bowObsQ_1 (o : ObsAssign (binObsDom (Fin 2))) :
    bowObsQ {1} o = bowObsC (o 0) (o 1) := by
  unfold bowObsQ; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

private lemma bowObsQ_01 (o : ObsAssign (binObsDom (Fin 2))) :
    bowObsQ {0, 1} o = bowObsJ (o 0) (o 1) := by
  unfold bowObsQ
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- Concrete binary `CrossScopeDistrictModel` on `bowGraph` (`r=(2/5,3/5), j₁=(1/5,2/5),
c₁=(1/4,1/8)`) violating `sem_do_ge_obs` (`2/5 > 1/8`). -/
noncomputable def bowObsModel : CrossScopeDistrictModel bowGraph (binObsDom (Fin 2)) where
  q := bowObsQ
  pos S o := by
    unfold bowObsQ
    generalize hy : (o 0 : Bool) = y
    generalize ha : (o 1 : Bool) = a
    split_ifs
    · norm_num
    · cases y <;> norm_num [bowObsR]
    · cases y <;> cases a <;> norm_num [bowObsC]
    · cases y <;> cases a <;> norm_num [bowObsJ]
  districtFactor P o := by
    by_cases hm0 : (0 : Fin 2) ∈ P <;> by_cases hm1 : (1 : Fin 2) ∈ P
    · have hEq : P = {0, 1} := by ext v; fin_cases v <;> simp [hm0, hm1]
      subst hEq
      rw [show bowGraph.ccomps {0, 1} = {{0, 1}} from by decide, Finset.prod_singleton]
    · have hEq : P = {0} := by ext v; fin_cases v <;> simp [hm0, hm1]
      subst hEq
      rw [show bowGraph.ccomps {0} = {{0}} from by decide, Finset.prod_singleton]
    · have hEq : P = {1} := by ext v; fin_cases v <;> simp [hm0, hm1]
      subst hEq
      rw [show bowGraph.ccomps {1} = {{1}} from by decide, Finset.prod_singleton]
    · have hEq : P = ∅ := by ext v; fin_cases v <;> simp [hm0, hm1]
      subst hEq
      rw [show bowGraph.ccomps ∅ = ∅ from by decide, Finset.prod_empty, bowObsQ_empty]
  ancMarginal {P A} hAP hAnc o := by
    by_cases hp0 : (0 : Fin 2) ∈ P <;> by_cases hp1 : (1 : Fin 2) ∈ P <;>
    by_cases ha0 : (0 : Fin 2) ∈ A <;> by_cases ha1 : (1 : Fin 2) ∈ A
    · have hP : P = {0, 1} := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = {0, 1} := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA; rw [Finset.sdiff_self, sumOverSet_empty]
    · have hP : P = {0, 1} := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = {0} := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA
      rw [show ({0, 1} : Finset (Fin 2)) \ {0} = {1} from by decide, sumOverSet_singleton_eq]
      change ∑ a : Bool, bowObsQ {0, 1} (Function.update o 1 a) = bowObsQ {0} o
      rw [Fintype.sum_bool, bowObsQ_01, bowObsQ_01, bowObsQ_0]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      generalize hy : (o 0 : Bool) = y
      cases y <;> norm_num [bowObsJ, bowObsR]
    · have hP : P = {0, 1} := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = {1} := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA
      have hcontra : bowGraph.ancIn ({0, 1} : Finset (Fin 2)) {1} = {0, 1} := by decide
      rw [hcontra] at hAnc
      exact absurd hAnc (by decide)
    · have hP : P = {0, 1} := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = ∅ := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA
      rw [Finset.sdiff_empty,
          show ({0, 1} : Finset (Fin 2)) = {0} ∪ {1} from by decide,
          sumOverSet_union_disjoint (by decide), sumOverSet_singleton_eq]
      simp_rw [sumOverSet_singleton_eq]
      change ∑ y : Bool, ∑ a : Bool,
          bowObsQ {0, 1} (Function.update (Function.update o 0 y) 1 a) = bowObsQ ∅ o
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
          bowObsQ_01, bowObsQ_01, bowObsQ_01, bowObsQ_01, bowObsQ_empty]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      norm_num [bowObsJ]
    · exact absurd (hAP ha1) hp1
    · have hP : P = {0} := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = {0} := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA; rw [Finset.sdiff_self, sumOverSet_empty]
    · exact absurd (hAP ha1) hp1
    · have hP : P = {0} := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = ∅ := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA
      rw [Finset.sdiff_empty, sumOverSet_singleton_eq]
      change ∑ y : Bool, bowObsQ {0} (Function.update o 0 y) = bowObsQ ∅ o
      rw [Fintype.sum_bool, bowObsQ_0, bowObsQ_0, bowObsQ_empty]
      simp only [Function.update_self]
      norm_num [bowObsR]
    · exact absurd (hAP ha0) hp0
    · exact absurd (hAP ha0) hp0
    · have hP : P = {1} := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = {1} := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA; rw [Finset.sdiff_self, sumOverSet_empty]
    · have hP : P = {1} := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = ∅ := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA
      rw [Finset.sdiff_empty, sumOverSet_singleton_eq]
      change ∑ a : Bool, bowObsQ {1} (Function.update o 1 a) = bowObsQ ∅ o
      rw [Fintype.sum_bool, bowObsQ_1, bowObsQ_1, bowObsQ_empty]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      generalize hy : (o 0 : Bool) = y
      cases y <;> norm_num [bowObsC]
    · exact absurd (hAP ha0) hp0
    · exact absurd (hAP ha0) hp0
    · exact absurd (hAP ha1) hp1
    · have hP : P = ∅ := by ext v; fin_cases v <;> simp [hp0, hp1]
      have hA : A = ∅ := by ext v; fin_cases v <;> simp [ha0, ha1]
      subst hP; subst hA; rw [Finset.sdiff_self, sumOverSet_empty]

lemma bowObsModel_isParentLocal : IsParentLocal bowObsModel := by
  intro P o₁ o₂ h
  show bowObsQ P o₁ = bowObsQ P o₂
  unfold bowObsQ
  by_cases h0 : P = ∅
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : P = {0}
  · rw [ite_eq_left h1, ite_eq_left h1]
    have ho0 : o₁ 0 = o₂ 0 := h 0 (Finset.mem_union_left _ (h1 ▸ by decide))
    rw [ho0]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : P = {1}
  · rw [ite_eq_left h2, ite_eq_left h2]
    have ho1 : o₁ 1 = o₂ 1 := h 1 (Finset.mem_union_left _ (h2 ▸ by decide))
    have ho0 : o₁ 0 = o₂ 0 := h 0 (Finset.mem_union_right _
      (mem_paSet_iff.mpr ⟨1, h2 ▸ by decide, ⟨rfl, rfl⟩⟩))
    rw [ho0, ho1]
  · rw [ite_eq_right h2, ite_eq_right h2]
    have hP01 : P = {0, 1} := by
      by_cases hm0 : (0 : Fin 2) ∈ P <;> by_cases hm1 : (1 : Fin 2) ∈ P
      · ext v; fin_cases v <;> simp [hm0, hm1]
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1]) h1
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1]) h2
      · exact absurd (by ext v; fin_cases v <;> simp [hm0, hm1]) h0
    have ho0 : o₁ 0 = o₂ 0 := h 0 (Finset.mem_union_left _ (hP01 ▸ by decide))
    have ho1 : o₁ 1 = o₂ 1 := h 1 (Finset.mem_union_left _ (hP01 ▸ by decide))
    rw [ho0, ho1]

/-- **Bow Consistency Obstruction (`bow_consistency_obstruction`):**
`bowObsModel` is a valid strictly positive parent-local `CrossScopeDistrictModel` on `bowGraph`
with `P(Y=1, A=1) = 2/5 > 1/8 = P(A=1 | do(Y=1))`, so by `sem_do_ge_obs` NO `CausalModel` on
`bowGraph` can realize its exact numerical kernels! -/
theorem bow_consistency_obstruction :
    IsParentLocal bowObsModel ∧
    ¬ ∃ N : CausalModel bowGraph (binObsDom (Fin 2)),
      ∀ (S : Finset (Fin 2)) (o : ObsAssign (binObsDom (Fin 2))),
        N.Q S o = bowObsModel.q S o := by
  refine ⟨bowObsModel_isParentLocal, ?_⟩
  rintro ⟨N, hEq⟩
  let o₁ : ObsAssign (binObsDom (Fin 2)) := fun _ => true
  have hle := sem_do_ge_obs N 0 1 o₁
  have hobs : N.QXY {0, 1} ∅ o₁ = 2 / 5 := by
    have hcompl : (∅ : Finset (Fin 2)) = Finset.univ \ {0, 1} := by decide
    rw [hcompl, N.QXY_eq_Q_of_compl, hEq {0, 1} o₁]
    show bowObsQ {0, 1} o₁ = 2 / 5
    rw [bowObsQ_01]; rfl
  have hdo : N.QXY {1} {0} o₁ = 1 / 8 := by
    have hcompl : ({0} : Finset (Fin 2)) = Finset.univ \ {1} := by decide
    rw [hcompl, N.QXY_eq_Q_of_compl, hEq {1} o₁]
    show bowObsQ {1} o₁ = 1 / 8
    rw [bowObsQ_1]; rfl
  rw [hobs, hdo] at hle
  norm_num at hle

/-! #### Leaf-Premise Channel-A Obstruction (`bow_leaf_channel_breaks`) -/

/-- 3-node bow + leaf graph (`0 = Y`, `1 = A`, `2 = L`, `0 → 1 → 2`, `0 ↔ 1`). -/
def bowLeafGraph : SemiMarkovianGraph (Fin 3) Unit where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstance
  uChild₁ _ := 0
  uChild₂ _ := 1
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

private noncomputable def bowLeafPA (a : Bool) : ℝ := if a then 3 / 5 else 2 / 5

private noncomputable def bowLeafPL (idx : Bool) (a l : Bool) : ℝ :=
  if idx then
    if l then (1 : ℝ) / 2 + ((if a then (1 : ℝ) else 0) - 3 / 5) / 4
    else (1 : ℝ) / 2 - ((if a then (1 : ℝ) else 0) - 3 / 5) / 4
  else (1 : ℝ) / 2

/-- Channel-`A` smoothed marginal `P_idx^{(t)}(L = l)` on `bowLeafGraph`. -/
noncomputable def bowLeafSmoothedL (idx : Bool) (t : ℝ) (l : Bool) : ℝ :=
  ∑ a : Bool, ((1 - t) / 2 + t * bowLeafPA a) * bowLeafPL idx a l

/-- **Leaf-Premise Channel-A Obstruction (`bow_leaf_channel_breaks`):**
On `Y ↔ A, Y → A, A → L` (`bowLeafGraph`) with `p = P(A=1) = 3/5`, `P₀(L=1 | a) = 1/2`, and
`P₁(L=1 | a) = 1/2 + (a - 3/5)/4`:
1. Both kernels are strictly positive and normalized, and match identically on `P(L = 1)` at `t = 1`
   (`= 1/2`),
2. Under channel-`A` smoothing at ANY `t : ℝ`, the residual is identically
   `P₁^{(t)}(L=1) - P₀^{(t)}(L=1) = (1 - t) * (1/2 - 3/5) / 4`,
3. Consequently, for EVERY `0 < t < 1`, channel-`A` smoothing breaks `P(L = 1)` agreement! -/
theorem bow_leaf_channel_breaks :
    (∀ idx a l, 0 < bowLeafPL idx a l) ∧
    (∀ idx a, ∑ l : Bool, bowLeafPL idx a l = 1) ∧
    bowLeafSmoothedL true 1 true = bowLeafSmoothedL false 1 true ∧
    (∀ t : ℝ,
      bowLeafSmoothedL true t true - bowLeafSmoothedL false t true =
        (1 - t) * ((1 : ℝ) / 2 - 3 / 5) / 4) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      bowLeafSmoothedL true t true ≠ bowLeafSmoothedL false t true) := by
  have hdiff : ∀ t : ℝ,
      bowLeafSmoothedL true t true - bowLeafSmoothedL false t true =
        (1 - t) * ((1 : ℝ) / 2 - 3 / 5) / 4 := fun t => by
    unfold bowLeafSmoothedL bowLeafPA bowLeafPL
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  refine ⟨?_, ?_, ?_, hdiff, ?_⟩
  · intro idx a l
    cases idx <;> cases a <;> cases l <;> norm_num [bowLeafPL]
  · intro idx a
    rw [Fintype.sum_bool]
    cases idx <;> cases a <;> norm_num [bowLeafPL]
  · have h1 := hdiff 1
    linarith
  · intro t _ ht1 heq
    have hd := hdiff t
    rw [heq, sub_self] at hd
    linarith

/-! ### 5. Protected-Pair Characterization (`nested_parent_pair_realizes` & `exclusive_parent_chsh_obstruction`) -/

private lemma prod_marginal_single {S_B D_B : Type} [Fintype S_B] [DecidableEq S_B]
    [Fintype D_B] (p : S_B → D_B → ℝ) (hp_sum : ∀ s, ∑ b : D_B, p s b = 1)
    (s₀ : S_B) (f : D_B → ℝ) :
    ∑ u : S_B → D_B, (∏ s : S_B, p s (u s)) * f (u s₀) = ∑ b : D_B, p s₀ b * f b := by
  have hrew : ∀ u : S_B → D_B,
      (∏ s : S_B, p s (u s)) * f (u s₀) =
        ∏ s : S_B, (if s = s₀ then p s (u s) * f (u s) else p s (u s)) := fun u => by
    rw [← Finset.mul_prod_erase Finset.univ (fun s => p s (u s)) (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun s => if s = s₀ then p s (u s) * f (u s) else p s (u s)) (Finset.mem_univ s₀),
        ite_eq_left rfl]
    have hrest : ∏ s ∈ Finset.univ.erase s₀,
        (if s = s₀ then p s (u s) * f (u s) else p s (u s)) =
        ∏ s ∈ Finset.univ.erase s₀, p s (u s) :=
      Finset.prod_congr rfl (fun s hs => ite_eq_right (Finset.mem_erase.mp hs).1)
    rw [hrest]; ring
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun s b => if s = s₀ then p s b * f b else p s b),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  have h0 : ∑ b : D_B, (if s₀ = s₀ then p s₀ b * f b else p s₀ b) = ∑ b : D_B, p s₀ b * f b :=
    Finset.sum_congr rfl (fun _ _ => ite_eq_left rfl)
  have h1 : ∏ s ∈ Finset.univ.erase s₀, ∑ b : D_B, (if s = s₀ then p s b * f b else p s b) = 1 := by
    apply Finset.prod_eq_one; intro s hs
    have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
    have hsum : ∑ b : D_B, (if s = s₀ then p s b * f b else p s b) = ∑ b : D_B, p s b :=
      Finset.sum_congr rfl (fun _ _ => ite_eq_right hne)
    rw [hsum, hp_sum s]
  rw [h0, h1, mul_one]

/-- **Protected-Pair Exact Realization Theorem (`nested_parent_pair_realizes`):**
For ANY finite parent domains `S_B, S_D` and finite target domains `D_B, D_Y`, ANY strictly
positive normalized family `(p_s, r_{s,d}, J_{s,d})` with nested parents (`B` depends on `S_B`,
`Y` depends on `S_B × S_D`) and consistent marginals `∑_y J_{s,d}(b,y) = p_s(b)` and
`∑_b J_{s,d}(b,y) = r_{s,d}(y)` is realized **EXACTLY** (zero channel smoothing!) by a strictly
positive finite-latent noisy-copy mechanism over `U = S_B → D_B`. -/
theorem nested_parent_pair_realizes {S_B S_D D_B D_Y : Type}
    [Fintype S_B] [DecidableEq S_B] [Fintype S_D] [DecidableEq S_D]
    [Fintype D_B] [DecidableEq D_B] [Fintype D_Y] [DecidableEq D_Y]
    (p : S_B → D_B → ℝ) (r : S_B → S_D → D_Y → ℝ) (J : S_B → S_D → D_B → D_Y → ℝ)
    (hp_pos : ∀ s b, 0 < p s b) (hp_sum : ∀ s, ∑ b : D_B, p s b = 1)
    (hr_pos : ∀ s d y, 0 < r s d y) (hr_sum : ∀ s d, ∑ y : D_Y, r s d y = 1)
    (hJ_pos : ∀ s d b y, 0 < J s d b y)
    (hJ_margB : ∀ s d b, ∑ y : D_Y, J s d b y = p s b)
    (hJ_margY : ∀ s d y, ∑ b : D_B, J s d b y = r s d y) :
    ∃ (pU : (S_B → D_B) → ℝ)
      (kB : S_B → D_B → (S_B → D_B) → ℝ)
      (kY : S_B → S_D → D_Y → (S_B → D_B) → ℝ),
      (∀ u, 0 < pU u) ∧
      (∑ u : S_B → D_B, pU u = 1) ∧
      (∀ s b u, 0 < kB s b u) ∧
      (∀ s u, ∑ b : D_B, kB s b u = 1) ∧
      (∀ s d y u, 0 < kY s d y u) ∧
      (∀ s d u, ∑ y : D_Y, kY s d y u = 1) ∧
      (∀ s b, ∑ u : S_B → D_B, pU u * kB s b u = p s b) ∧
      (∀ s d y, ∑ u : S_B → D_B, pU u * kY s d y u = r s d y) ∧
      (∀ s d b y, ∑ u : S_B → D_B, pU u * kB s b u * kY s d y u = J s d b y) := by
  let Einv : ℝ := 2 + ∑ s : S_B, ∑ d : S_D, ∑ b : D_B, ∑ y : D_Y, (p s b * r s d y) / J s d b y
  have hEinv_ge2 : 2 ≤ Einv := by
    dsimp only [Einv]
    have hnn : 0 ≤ ∑ s : S_B, ∑ d : S_D, ∑ b : D_B, ∑ y : D_Y, (p s b * r s d y) / J s d b y :=
      Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun d _ =>
        Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun y _ =>
          div_nonneg (mul_nonneg (le_of_lt (hp_pos s b)) (le_of_lt (hr_pos s d y)))
            (le_of_lt (hJ_pos s d b y))))))
    linarith
  have hEinv_pos : 0 < Einv := by linarith
  let e : ℝ := 1 / Einv
  have he_pos : 0 < e := one_div_pos.mpr hEinv_pos
  have he_lt1 : e < 1 := by dsimp only [e]; rw [div_lt_one hEinv_pos]; linarith
  have h1me_pos : 0 < 1 - e := by linarith
  have h1me_ne : 1 - e ≠ 0 := ne_of_gt h1me_pos
  have he_bound : ∀ s d b y, e * r s d y < J s d b y / p s b := by
    intro s d b y
    have hnn : ∀ s' d' b' y', 0 ≤ (p s' b' * r s' d' y') / J s' d' b' y' := fun s' d' b' y' =>
      div_nonneg (mul_nonneg (le_of_lt (hp_pos s' b')) (le_of_lt (hr_pos s' d' y')))
        (le_of_lt (hJ_pos s' d' b' y'))
    have h1 : (p s b * r s d y) / J s d b y ≤ ∑ y' : D_Y, (p s b * r s d y') / J s d b y' :=
      Finset.single_le_sum (fun y' _ => hnn s d b y') (Finset.mem_univ y)
    have h2 : (∑ y' : D_Y, (p s b * r s d y') / J s d b y') ≤
        ∑ b' : D_B, ∑ y' : D_Y, (p s b' * r s d y') / J s d b' y' :=
      Finset.single_le_sum (fun b' _ => Finset.sum_nonneg (fun y' _ => hnn s d b' y'))
        (Finset.mem_univ b)
    have h3 : (∑ b' : D_B, ∑ y' : D_Y, (p s b' * r s d y') / J s d b' y') ≤
        ∑ d' : S_D, ∑ b' : D_B, ∑ y' : D_Y, (p s b' * r s d' y') / J s d' b' y' :=
      Finset.single_le_sum (fun d' _ => Finset.sum_nonneg (fun b' _ =>
        Finset.sum_nonneg (fun y' _ => hnn s d' b' y'))) (Finset.mem_univ d)
    have h4 : (∑ d' : S_D, ∑ b' : D_B, ∑ y' : D_Y, (p s b' * r s d' y') / J s d' b' y') ≤
        ∑ s' : S_B, ∑ d' : S_D, ∑ b' : D_B, ∑ y' : D_Y, (p s' b' * r s' d' y') / J s' d' b' y' :=
      Finset.single_le_sum (fun s' _ => Finset.sum_nonneg (fun d' _ =>
        Finset.sum_nonneg (fun b' _ => Finset.sum_nonneg (fun y' _ => hnn s' d' b' y'))))
        (Finset.mem_univ s)
    have hltE : (p s b * r s d y) / J s d b y < Einv := by dsimp only [Einv]; linarith
    have hmul := (div_lt_iff₀ (hJ_pos s d b y)).mp hltE
    rw [lt_div_iff₀ (hp_pos s b)]
    dsimp only [e]
    rw [show (1 / Einv) * r s d y * p s b = (p s b * r s d y) / Einv by ring,
        div_lt_iff₀ hEinv_pos, mul_comm (J s d b y) Einv]
    exact hmul
  let pU : (S_B → D_B) → ℝ := fun u => ∏ s : S_B, p s (u s)
  let kB : S_B → D_B → (S_B → D_B) → ℝ :=
    fun s b u => (1 - e) * (if b = u s then 1 else 0) + e * p s b
  let kY : S_B → S_D → D_Y → (S_B → D_B) → ℝ :=
    fun s d y u => (J s d (u s) y / p s (u s) - e * r s d y) / (1 - e)
  refine ⟨pU, kB, kY, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; exact Finset.prod_pos (fun s _ => hp_pos s (u s))
  · dsimp only [pU]
    rw [← Fintype.prod_sum p]
    exact Finset.prod_eq_one (fun s _ => hp_sum s)
  · intro s b u; dsimp only [kB]
    have h1 : 0 ≤ (1 - e) * (if b = u s then (1 : ℝ) else 0) := by split_ifs <;> linarith
    have h2 : 0 < e * p s b := mul_pos he_pos (hp_pos s b)
    linarith
  · intro s u; dsimp only [kB]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum s]
    have hind : ∑ b : D_B, (if b = u s then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (u s)]
      · rw [ite_eq_left rfl]
      · intro b _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ (u s)) h
    rw [hind]; ring
  · intro s d y u; exact div_pos (sub_pos.mpr (he_bound s d (u s) y)) h1me_pos
  · intro s d u; dsimp only [kY]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, hJ_margB s d (u s),
        div_self (ne_of_gt (hp_pos s (u s))), ← Finset.mul_sum, hr_sum s d, mul_one,
        div_self h1me_ne]
  · intro s b
    have hm := prod_marginal_single p hp_sum s
      (fun b' => (1 - e) * (if b = b' then (1 : ℝ) else 0) + e * p s b)
    dsimp only [pU, kB]
    rw [hm]
    have hrew : ∀ b' : D_B,
        p s b' * ((1 - e) * (if b = b' then (1 : ℝ) else 0) + e * p s b) =
        (1 - e) * (if b' = b then p s b' else 0) + e * p s b * p s b' := fun b' => by
      by_cases hbb : b = b'
      · subst hbb; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right hbb, ite_eq_right (Ne.symm hbb)]; ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum s]
    have hsing : ∑ b' : D_B, (if b' = b then p s b' else 0) = p s b := by
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl]
      · intro b' _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsing]; ring
  · intro s d y
    have hm := prod_marginal_single p hp_sum s (fun b' => (J s d b' y / p s b' - e * r s d y) / (1 - e))
    dsimp only [pU, kY]
    rw [hm]
    have hrew : ∀ b' : D_B,
        p s b' * ((J s d b' y / p s b' - e * r s d y) / (1 - e)) =
        (J s d b' y - e * r s d y * p s b') / (1 - e) := fun b' => by
      have h1 : p s b' * (J s d b' y / p s b') = J s d b' y :=
        mul_div_cancel₀ _ (ne_of_gt (hp_pos s b'))
      calc p s b' * ((J s d b' y / p s b' - e * r s d y) / (1 - e))
          = (p s b' * (J s d b' y / p s b') - e * r s d y * p s b') / (1 - e) := by ring
        _ = (J s d b' y - e * r s d y * p s b') / (1 - e) := by rw [h1]
    simp_rw [hrew, ← Finset.sum_div, Finset.sum_sub_distrib, hJ_margY s d y,
      ← Finset.mul_sum, hp_sum s, mul_one]
    rw [show r s d y - e * r s d y = r s d y * (1 - e) by ring, mul_div_cancel_right₀ _ h1me_ne]
  · intro s d b y
    have hassoc : ∀ u : S_B → D_B,
        pU u * kB s b u * kY s d y u = pU u * (kB s b u * kY s d y u) := fun u => mul_assoc _ _ _
    simp_rw [hassoc]
    have hm := prod_marginal_single p hp_sum s
      (fun b' => ((1 - e) * (if b = b' then (1 : ℝ) else 0) + e * p s b) *
        ((J s d b' y / p s b' - e * r s d y) / (1 - e)))
    dsimp only [pU, kB, kY]
    rw [hm]
    have hRmarg : ∑ b' : D_B, p s b' * ((J s d b' y / p s b' - e * r s d y) / (1 - e)) = r s d y := by
      have hrew : ∀ b' : D_B,
          p s b' * ((J s d b' y / p s b' - e * r s d y) / (1 - e)) =
          (J s d b' y - e * r s d y * p s b') / (1 - e) := fun b' => by
        have h1 : p s b' * (J s d b' y / p s b') = J s d b' y :=
          mul_div_cancel₀ _ (ne_of_gt (hp_pos s b'))
        calc p s b' * ((J s d b' y / p s b' - e * r s d y) / (1 - e))
            = (p s b' * (J s d b' y / p s b') - e * r s d y * p s b') / (1 - e) := by ring
          _ = (J s d b' y - e * r s d y * p s b') / (1 - e) := by rw [h1]
      simp_rw [hrew, ← Finset.sum_div, Finset.sum_sub_distrib, hJ_margY s d y,
        ← Finset.mul_sum, hp_sum s, mul_one]
      rw [show r s d y - e * r s d y = r s d y * (1 - e) by ring, mul_div_cancel_right₀ _ h1me_ne]
    have hrew : ∀ b' : D_B,
        p s b' * (((1 - e) * (if b = b' then (1 : ℝ) else 0) + e * p s b) *
          ((J s d b' y / p s b' - e * r s d y) / (1 - e))) =
        (if b' = b then p s b' * (J s d b' y / p s b' - e * r s d y) else 0) +
        e * p s b * (p s b' * ((J s d b' y / p s b' - e * r s d y) / (1 - e))) := fun b' => by
      by_cases hbb : b = b'
      · subst hbb; rw [ite_eq_left rfl, ite_eq_left rfl]
        have h1 : (1 - e) * ((J s d b y / p s b - e * r s d y) / (1 - e)) =
            J s d b y / p s b - e * r s d y := mul_div_cancel₀ _ h1me_ne
        calc p s b * (((1 - e) * 1 + e * p s b) * ((J s d b y / p s b - e * r s d y) / (1 - e)))
            = p s b * ((1 - e) * ((J s d b y / p s b - e * r s d y) / (1 - e))) +
              e * p s b * (p s b * ((J s d b y / p s b - e * r s d y) / (1 - e))) := by ring
          _ = p s b * (J s d b y / p s b - e * r s d y) +
              e * p s b * (p s b * ((J s d b y / p s b - e * r s d y) / (1 - e))) := by rw [h1]
      · rw [ite_eq_right hbb, ite_eq_right (Ne.symm hbb)]; ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hRmarg]
    have hsing : ∑ b' : D_B, (if b' = b then p s b' * (J s d b' y / p s b' - e * r s d y) else 0) =
        p s b * (J s d b y / p s b - e * r s d y) := by
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl]
      · intro b' _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsing]
    have h1 : p s b * (J s d b y / p s b) = J s d b y :=
      mul_div_cancel₀ _ (ne_of_gt (hp_pos s b))
    calc p s b * (J s d b y / p s b - e * r s d y) + e * p s b * r s d y
        = p s b * (J s d b y / p s b) - e * p s b * r s d y + e * p s b * r s d y := by ring
      _ = J s d b y := by rw [h1]; ring

/-- 4-node nested-parent bidirected-pair graph (`0 = S_B`, `1 = S_D`, `2 = B`, `3 = Y`,
`0 → 2`, `0 → 3`, `1 → 3`, `2 ↔ 3`). -/
def nestedPairGraph : SemiMarkovianGraph (Fin 4) Unit where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3)
  decDir x y := inferInstance
  uChild₁ _ := 2
  uChild₂ _ := 3
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen
          (fun x y : Fin 4 => (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Packaging `nested_parent_pair_realizes` as a strictly positive `CausalModel nestedPairGraph D`
realizing `Q {2} = p`, `Q {3} = r`, and `Q {2, 3} = J` identically! -/
theorem nested_parent_pair_causalModel (D : ObsDomain (Fin 4))
    (p : D.Dom 0 → D.Dom 2 → ℝ) (r : D.Dom 0 → D.Dom 1 → D.Dom 3 → ℝ)
    (J : D.Dom 0 → D.Dom 1 → D.Dom 2 → D.Dom 3 → ℝ)
    (hp_pos : ∀ s b, 0 < p s b) (hp_sum : ∀ s, ∑ b : D.Dom 2, p s b = 1)
    (hr_pos : ∀ s d y, 0 < r s d y) (hr_sum : ∀ s d, ∑ y : D.Dom 3, r s d y = 1)
    (hJ_pos : ∀ s d b y, 0 < J s d b y)
    (hJ_margB : ∀ s d b, ∑ y : D.Dom 3, J s d b y = p s b)
    (hJ_margY : ∀ s d y, ∑ b : D.Dom 2, J s d b y = r s d y) :
    ∃ M : CausalModel nestedPairGraph D,
      M.IsPositive ∧
      (∀ o, M.Q {2} o = p (o 0) (o 2)) ∧
      (∀ o, M.Q {3} o = r (o 0) (o 1) (o 3)) ∧
      (∀ o, M.Q {2, 3} o = J (o 0) (o 1) (o 2) (o 3)) := by
  obtain ⟨pU, kB, kY, hpU_pos, hpU_sum, hkB_pos, hkB_sum, hkY_pos, hkY_sum,
    hrealB, hrealY, hrealJ⟩ :=
    nested_parent_pair_realizes p r J hp_pos hp_sum hr_pos hr_sum hJ_pos hJ_margB hJ_margY
  have hc0 : (0 : ℝ) < (Fintype.card (D.Dom 0) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc1 : (0 : ℝ) < (Fintype.card (D.Dom 1) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let M : CausalModel nestedPairGraph D :=
    { DomU := fun _ => D.Dom 0 → D.Dom 2
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => ⟨fun _ => Classical.arbitrary (D.Dom 2)⟩
      pU := fun _ u => pU u
      pU_nonneg := fun _ u => le_of_lt (hpU_pos u)
      pU_sum_one := fun _ => hpU_sum
      pV := fun v o l => match v with
        | ⟨0, _⟩ => 1 / (Fintype.card (D.Dom 0) : ℝ)
        | ⟨1, _⟩ => 1 / (Fintype.card (D.Dom 1) : ℝ)
        | ⟨2, _⟩ => kB (o 0) (o 2) (l ())
        | ⟨3, _⟩ => kY (o 0) (o 1) (o 3) (l ())
      pV_nonneg := fun v o l => match v with
        | ⟨0, _⟩ => le_of_lt (one_div_pos.mpr hc0)
        | ⟨1, _⟩ => le_of_lt (one_div_pos.mpr hc1)
        | ⟨2, _⟩ => le_of_lt (hkB_pos _ _ _)
        | ⟨3, _⟩ => le_of_lt (hkY_pos _ _ _ _)
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => match v with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => by
            have hv2 : o₁ 2 = o₂ 2 := hv
            have ho0 : o₁ 0 = o₂ 0 := hdir 0 (Or.inl ⟨rfl, rfl⟩)
            have hl : l₁ () = l₂ () := hlat () (Or.inl rfl)
            show kB (o₁ 0) (o₁ 2) (l₁ ()) = kB (o₂ 0) (o₂ 2) (l₂ ())
            rw [ho0, hv2, hl]
        | ⟨3, _⟩ => by
            have hv3 : o₁ 3 = o₂ 3 := hv
            have ho0 : o₁ 0 = o₂ 0 := hdir 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
            have ho1 : o₁ 1 = o₂ 1 := hdir 1 (Or.inr (Or.inr ⟨rfl, rfl⟩))
            have hl : l₁ () = l₂ () := hlat () (Or.inr rfl)
            show kY (o₁ 0) (o₁ 1) (o₁ 3) (l₁ ()) = kY (o₂ 0) (o₂ 1) (o₂ 3) (l₂ ())
            rw [ho0, ho1, hv3, hl]
      pV_sum_one := fun v o l => match v with
        | ⟨0, _⟩ => by
            show ∑ _ : D.Dom 0, (1 / (Fintype.card (D.Dom 0) : ℝ)) = 1
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hc0)]
        | ⟨1, _⟩ => by
            show ∑ _ : D.Dom 1, (1 / (Fintype.card (D.Dom 1) : ℝ)) = 1
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hc1)]
        | ⟨2, _⟩ => by
            show ∑ val : D.Dom 2, kB (Function.update o 2 val 0) (Function.update o 2 val 2) (l ()) = 1
            simp_rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)]
            exact hkB_sum (o 0) (l ())
        | ⟨3, _⟩ => by
            show ∑ val : D.Dom 3,
                kY (Function.update o 3 val 0) (Function.update o 3 val 1)
                  (Function.update o 3 val 3) (l ()) = 1
            simp_rw [Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3)]
            exact hkY_sum (o 0) (o 1) (l ()) }
  have hM_pos : M.IsPositive :=
    isPositive_of_pos (fun _ u => hpU_pos u) (fun v o l => match v with
      | ⟨0, _⟩ => one_div_pos.mpr hc0
      | ⟨1, _⟩ => one_div_pos.mpr hc1
      | ⟨2, _⟩ => hkB_pos _ _ _
      | ⟨3, _⟩ => hkY_pos _ _ _ _)
  let eU : (Unit → D.Dom 0 → D.Dom 2) ≃ (D.Dom 0 → D.Dom 2) :=
    Equiv.funUnique Unit (D.Dom 0 → D.Dom 2)
  have hQ_eq : ∀ (S : Finset (Fin 4)) (o : ObsAssign D),
      M.Q S o = ∑ u : D.Dom 0 → D.Dom 2, pU u * (∏ v ∈ S, M.pV v o (fun _ => u)) := by
    intro S o
    unfold CausalModel.Q
    change ∑ l : Unit → D.Dom 0 → D.Dom 2,
        (∏ v ∈ S, M.pV v o l) * (∏ u : Unit, M.pU u (l u)) = _
    rw [← Equiv.sum_comp eU.symm]
    apply Finset.sum_congr rfl; intro u _
    rw [show (Finset.univ : Finset Unit) = {()} from by ext x; cases x; simp,
        Finset.prod_singleton]
    show (∏ v ∈ S, M.pV v o (fun _ => u)) * pU u = pU u * (∏ v ∈ S, M.pV v o (fun _ => u))
    ring
  refine ⟨M, hM_pos, ?_, ?_, ?_⟩
  · intro o; rw [hQ_eq {2} o]; simp only [Finset.prod_singleton]; exact hrealB (o 0) (o 2)
  · intro o; rw [hQ_eq {3} o]; simp only [Finset.prod_singleton]; exact hrealY (o 0) (o 1) (o 3)
  · intro o; rw [hQ_eq {2, 3} o]
    simp only [Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    have hrew : ∀ u : D.Dom 0 → D.Dom 2,
        pU u * (kB (o 0) (o 2) u * kY (o 0) (o 1) (o 3) u) =
        pU u * kB (o 0) (o 2) u * kY (o 0) (o 1) (o 3) u := fun _ => by ring
    change ∑ u : D.Dom 0 → D.Dom 2, pU u * (kB (o 0) (o 2) u * kY (o 0) (o 1) (o 3) u) = _
    simp_rw [hrew]; exact hrealJ (o 0) (o 1) (o 2) (o 3)

/-! #### Exclusive-Parent CHSH Obstruction (`exclusive_parent_chsh_obstruction`) -/

/-- 4-node Bell/CHSH graph `X → A ↔ B ← Z` (`0 = X`, `1 = Z`, `2 = A`, `3 = B`,
`0 → 2`, `1 → 3`, `2 ↔ 3`). -/
def chshGraph : SemiMarkovianGraph (Fin 4) Unit where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)
  decDir x y := inferInstance
  uChild₁ _ := 2
  uChild₂ _ := 3
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen (fun x y : Fin 4 => (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

private def mkObsCHSH (x z a b : Bool) : ObsAssign (binObsDom (Fin 4)) :=
  fun v => match v with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => z
    | ⟨2, _⟩ => a
    | ⟨3, _⟩ => b

/-- Correlator `E(x, z) = ∑_{a, b} (-1)^{a+b} q_{23}(x, z, a, b)` on `chshGraph`. -/
def chshCorr (q23 : ObsAssign (binObsDom (Fin 4)) → ℝ) (x z : Bool) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, wchi a * wchi b * q23 (mkObsCHSH x z a b)

/-- CHSH combination `E(0,0) + E(0,1) + E(1,0) - E(1,1)`. -/
def chshVal (q23 : ObsAssign (binObsDom (Fin 4)) → ℝ) : ℝ :=
  chshCorr q23 false false + chshCorr q23 false true +
    chshCorr q23 true false - chshCorr q23 true true

private lemma abs_chsh_four_le_two {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ 2 := by
  have h1 : a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ = a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) := by ring
  rw [h1]
  have htri : |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤ |a₀| * |b₀ + b₁| + |a₁| * |b₀ - b₁| := by
    calc |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)|
        ≤ |a₀ * (b₀ + b₁)| + |a₁ * (b₀ - b₁)| := abs_add_le _ _
      _ = |a₀| * |b₀ + b₁| + |a₁| * |b₀ - b₁| := by rw [abs_mul, abs_mul]
  have hmul1 : |a₀| * |b₀ + b₁| ≤ |b₀ + b₁| := by
    calc |a₀| * |b₀ + b₁| ≤ 1 * |b₀ + b₁| := mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _)
      _ = |b₀ + b₁| := one_mul _
  have hmul2 : |a₁| * |b₀ - b₁| ≤ |b₀ - b₁| := by
    calc |a₁| * |b₀ - b₁| ≤ 1 * |b₀ - b₁| := mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)
      _ = |b₀ - b₁| := one_mul _
  have hb0' := abs_le.mp hb₀
  have hb1' := abs_le.mp hb₁
  have hsum : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    by_cases hs1 : 0 ≤ b₀ + b₁ <;> by_cases hs2 : 0 ≤ b₀ - b₁
    · rw [abs_of_nonneg hs1, abs_of_nonneg hs2]; linarith
    · rw [abs_of_nonneg hs1, abs_of_neg (lt_of_not_ge hs2)]; linarith
    · rw [abs_of_neg (lt_of_not_ge hs1), abs_of_nonneg hs2]; linarith
    · rw [abs_of_neg (lt_of_not_ge hs1), abs_of_neg (lt_of_not_ge hs2)]; linarith
  linarith

/-- Every `CausalModel` on `chshGraph` satisfies the CHSH bound `|chshVal (M.Q {2, 3})| ≤ 2`. -/
theorem chsh_sem_bound (M : CausalModel chshGraph (binObsDom (Fin 4))) :
    |chshVal (M.Q {2, 3})| ≤ 2 := by
  let _ := M.finU; let _ := M.decU; let _ := M.nonemptyU
  let eU : (Unit → M.DomU ()) ≃ M.DomU () := Equiv.funUnique Unit (M.DomU ())
  let eA (x : Bool) (u : M.DomU ()) : ℝ :=
    ∑ a : Bool, wchi a * M.pV 2 (mkObsCHSH x false a false) (fun _ => u)
  let eB (z : Bool) (u : M.DomU ()) : ℝ :=
    ∑ b : Bool, wchi b * M.pV 3 (mkObsCHSH false z false b) (fun _ => u)
  have heA_le : ∀ x u, |eA x u| ≤ 1 := fun x u => by
    dsimp only [eA]
    rw [Fintype.sum_bool, show wchi false = 1 from rfl, show wchi true = -1 from rfl]
    have hnn0 : 0 ≤ M.pV 2 (mkObsCHSH x false false false) (fun _ => u) := M.pV_nonneg _ _ _
    have hnn1 : 0 ≤ M.pV 2 (mkObsCHSH x false true false) (fun _ => u) := M.pV_nonneg _ _ _
    have hsum : M.pV 2 (mkObsCHSH x false false false) (fun _ => u) +
        M.pV 2 (mkObsCHSH x false true false) (fun _ => u) = 1 := by
      have hs := M.pV_sum_one 2 (mkObsCHSH x false false false) (fun _ => u)
      change ∑ a : Bool, M.pV 2 (Function.update (mkObsCHSH x false false false) 2 a) (fun _ => u) = 1 at hs
      rw [Fintype.sum_bool] at hs
      have hu0 : Function.update (mkObsCHSH x false false false) 2 false =
          mkObsCHSH x false false false := by
        funext v; fin_cases v
        · exact Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) _ _
        · exact Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) _ _
        · exact Function.update_self 2 _ _
        · exact Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2) _ _
      have hu1 : Function.update (mkObsCHSH x false false false) 2 true =
          mkObsCHSH x false true false := by
        funext v; fin_cases v
        · exact Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) _ _
        · exact Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) _ _
        · exact Function.update_self 2 _ _
        · exact Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2) _ _
      rw [hu0, hu1] at hs; linarith
    rw [abs_le]; constructor <;> linarith
  have heB_le : ∀ z u, |eB z u| ≤ 1 := fun z u => by
    dsimp only [eB]
    rw [Fintype.sum_bool, show wchi false = 1 from rfl, show wchi true = -1 from rfl]
    have hnn0 : 0 ≤ M.pV 3 (mkObsCHSH false z false false) (fun _ => u) := M.pV_nonneg _ _ _
    have hnn1 : 0 ≤ M.pV 3 (mkObsCHSH false z false true) (fun _ => u) := M.pV_nonneg _ _ _
    have hsum : M.pV 3 (mkObsCHSH false z false false) (fun _ => u) +
        M.pV 3 (mkObsCHSH false z false true) (fun _ => u) = 1 := by
      have hs := M.pV_sum_one 3 (mkObsCHSH false z false false) (fun _ => u)
      change ∑ b : Bool, M.pV 3 (Function.update (mkObsCHSH false z false false) 3 b) (fun _ => u) = 1 at hs
      rw [Fintype.sum_bool] at hs
      have hu0 : Function.update (mkObsCHSH false z false false) 3 false =
          mkObsCHSH false z false false := by
        funext v; fin_cases v
        · exact Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3) _ _
        · exact Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3) _ _
        · exact Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) _ _
        · exact Function.update_self 3 _ _
      have hu1 : Function.update (mkObsCHSH false z false false) 3 true =
          mkObsCHSH false z false true := by
        funext v; fin_cases v
        · exact Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3) _ _
        · exact Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3) _ _
        · exact Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) _ _
        · exact Function.update_self 3 _ _
      rw [hu0, hu1] at hs; linarith
    rw [abs_le]; constructor <;> linarith
  have hcorr : ∀ x z : Bool,
      chshCorr (M.Q {2, 3}) x z = ∑ u : M.DomU (), M.pU () u * (eA x u * eB z u) := by
    intro x z
    unfold chshCorr
    have hQ : ∀ a b : Bool,
        M.Q {2, 3} (mkObsCHSH x z a b) =
          ∑ u : M.DomU (),
            M.pU () u *
              (M.pV 2 (mkObsCHSH x false a false) (fun _ => u) *
               M.pV 3 (mkObsCHSH false z false b) (fun _ => u)) := fun a b => by
      unfold CausalModel.Q
      change ∑ l : Unit → M.DomU (),
          (∏ v ∈ ({2, 3} : Finset (Fin 4)), M.pV v (mkObsCHSH x z a b) l) *
            (∏ u : Unit, M.pU u (l u)) = _
      rw [← Equiv.sum_comp eU.symm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.prod_singleton,
          show (Finset.univ : Finset Unit) = {()} from by ext w; cases w; simp,
          Finset.prod_singleton]
      have hp2 : M.pV 2 (mkObsCHSH x z a b) (fun _ => u) =
          M.pV 2 (mkObsCHSH x false a false) (fun _ => u) :=
        M.pV_local 2 _ _ _ _ rfl
          (fun w hw => by
            rcases hw with ⟨rfl, _⟩ | ⟨_, hc⟩
            · rfl
            · exact absurd hc (by decide))
          (fun _ _ => rfl)
      have hp3 : M.pV 3 (mkObsCHSH x z a b) (fun _ => u) =
          M.pV 3 (mkObsCHSH false z false b) (fun _ => u) :=
        M.pV_local 3 _ _ _ _ rfl
          (fun w hw => by
            rcases hw with ⟨_, hc⟩ | ⟨rfl, _⟩
            · exact absurd hc (by decide)
            · rfl)
          (fun _ _ => rfl)
      show M.pV 2 (mkObsCHSH x z a b) (fun _ => u) * M.pV 3 (mkObsCHSH x z a b) (fun _ => u) *
          M.pU () u = _
      rw [hp2, hp3]; ring
    simp_rw [hQ, Finset.mul_sum]
    have hswap : ∀ a : Bool,
        ∑ b : Bool, ∑ u : M.DomU (),
          wchi a * wchi b * (M.pU () u *
            (M.pV 2 (mkObsCHSH x false a false) (fun _ => u) *
             M.pV 3 (mkObsCHSH false z false b) (fun _ => u))) =
        ∑ u : M.DomU (), ∑ b : Bool,
          wchi a * wchi b * (M.pU () u *
            (M.pV 2 (mkObsCHSH x false a false) (fun _ => u) *
             M.pV 3 (mkObsCHSH false z false b) (fun _ => u))) := fun _ => Finset.sum_comm
    calc ∑ a : Bool, ∑ b : Bool, ∑ u : M.DomU (),
          wchi a * wchi b * (M.pU () u *
            (M.pV 2 (mkObsCHSH x false a false) (fun _ => u) *
             M.pV 3 (mkObsCHSH false z false b) (fun _ => u)))
        = ∑ a : Bool, ∑ u : M.DomU (), ∑ b : Bool,
            wchi a * wchi b * (M.pU () u *
              (M.pV 2 (mkObsCHSH x false a false) (fun _ => u) *
               M.pV 3 (mkObsCHSH false z false b) (fun _ => u))) :=
          Finset.sum_congr rfl (fun a _ => hswap a)
      _ = ∑ u : M.DomU (), ∑ a : Bool, ∑ b : Bool,
            wchi a * wchi b * (M.pU () u *
              (M.pV 2 (mkObsCHSH x false a false) (fun _ => u) *
               M.pV 3 (mkObsCHSH false z false b) (fun _ => u))) := Finset.sum_comm
      _ = ∑ u : M.DomU (), M.pU () u * (eA x u * eB z u) := by
          apply Finset.sum_congr rfl; intro u _
          dsimp only [eA, eB]
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _; ring
  unfold chshVal
  rw [hcorr false false, hcorr false true, hcorr true false, hcorr true true,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hrew : ∀ u : M.DomU (),
      M.pU () u * (eA false u * eB false u) + M.pU () u * (eA false u * eB true u) +
        M.pU () u * (eA true u * eB false u) - M.pU () u * (eA true u * eB true u) =
      M.pU () u * (eA false u * eB false u + eA false u * eB true u +
        eA true u * eB false u - eA true u * eB true u) := fun _ => by ring
  simp_rw [hrew]
  calc |∑ u : M.DomU (), M.pU () u *
          (eA false u * eB false u + eA false u * eB true u +
            eA true u * eB false u - eA true u * eB true u)|
      ≤ ∑ u : M.DomU (), |M.pU () u *
          (eA false u * eB false u + eA false u * eB true u +
            eA true u * eB false u - eA true u * eB true u)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : M.DomU (), M.pU () u * 2 := by
        apply Finset.sum_le_sum; intro u _
        rw [abs_mul, abs_of_nonneg (M.pU_nonneg () u)]
        exact mul_le_mul_of_nonneg_left
          (abs_chsh_four_le_two (heA_le false u) (heA_le true u) (heB_le false u) (heB_le true u))
          (M.pU_nonneg () u)
    _ = 2 := by rw [← Finset.sum_mul, M.pU_sum_one (), one_mul]

private noncomputable def chshPair (x z a b : Bool) : ℝ :=
  (1 + (3 / 4 : ℝ) * wchi a * wchi b * (if x && z then -1 else 1)) / 4

private noncomputable def chshBoxQ23 (P : Finset (Fin 4)) (o : ObsAssign (binObsDom (Fin 4))) : ℝ :=
  if (2 : Fin 4) ∈ P ∧ (3 : Fin 4) ∈ P then chshPair (o 0) (o 1) (o 2) (o 3)
  else if (2 : Fin 4) ∈ P then 1 / 2
  else if (3 : Fin 4) ∈ P then 1 / 2
  else 1

private noncomputable def chshBoxQ (P : Finset (Fin 4)) (o : ObsAssign (binObsDom (Fin 4))) : ℝ :=
  (if (0 : Fin 4) ∈ P then (1 : ℝ) / 2 else 1) *
  (if (1 : Fin 4) ∈ P then (1 : ℝ) / 2 else 1) *
  chshBoxQ23 P o

private lemma chshPair_pos (x z a b : Bool) : 0 < chshPair x z a b := by
  cases x <;> cases z <;> cases a <;> cases b <;> norm_num [chshPair, wchi]

private lemma chshPair_sumA (x z b : Bool) : ∑ a : Bool, chshPair x z a b = 1 / 2 := by
  rw [Fintype.sum_bool]
  cases x <;> cases z <;> cases b <;> norm_num [chshPair, wchi]

private lemma chshPair_sumB (x z a : Bool) : ∑ b : Bool, chshPair x z a b = 1 / 2 := by
  rw [Fintype.sum_bool]
  cases x <;> cases z <;> cases a <;> norm_num [chshPair, wchi]

private lemma chshBoxQ_empty (o : ObsAssign (binObsDom (Fin 4))) : chshBoxQ ∅ o = 1 := by
  unfold chshBoxQ chshBoxQ23
  rw [ite_eq_right (by decide : (0 : Fin 4) ∉ (∅ : Finset (Fin 4))),
      ite_eq_right (by decide : (1 : Fin 4) ∉ (∅ : Finset (Fin 4))),
      ite_eq_right (by decide : ¬ ((2 : Fin 4) ∈ (∅ : Finset (Fin 4)) ∧ (3 : Fin 4) ∈ (∅ : Finset (Fin 4)))),
      ite_eq_right (by decide : (2 : Fin 4) ∉ (∅ : Finset (Fin 4))),
      ite_eq_right (by decide : (3 : Fin 4) ∉ (∅ : Finset (Fin 4)))]
  norm_num

private lemma chshBoxQ_0 (o : ObsAssign (binObsDom (Fin 4))) : chshBoxQ {0} o = 1 / 2 := by
  unfold chshBoxQ chshBoxQ23
  rw [ite_eq_left (by decide : (0 : Fin 4) ∈ ({0} : Finset (Fin 4))),
      ite_eq_right (by decide : (1 : Fin 4) ∉ ({0} : Finset (Fin 4))),
      ite_eq_right (by decide : ¬ ((2 : Fin 4) ∈ ({0} : Finset (Fin 4)) ∧ (3 : Fin 4) ∈ ({0} : Finset (Fin 4)))),
      ite_eq_right (by decide : (2 : Fin 4) ∉ ({0} : Finset (Fin 4))),
      ite_eq_right (by decide : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)))]
  norm_num

private lemma chshBoxQ_1 (o : ObsAssign (binObsDom (Fin 4))) : chshBoxQ {1} o = 1 / 2 := by
  unfold chshBoxQ chshBoxQ23
  rw [ite_eq_right (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
      ite_eq_left (by decide : (1 : Fin 4) ∈ ({1} : Finset (Fin 4))),
      ite_eq_right (by decide : ¬ ((2 : Fin 4) ∈ ({1} : Finset (Fin 4)) ∧ (3 : Fin 4) ∈ ({1} : Finset (Fin 4)))),
      ite_eq_right (by decide : (2 : Fin 4) ∉ ({1} : Finset (Fin 4))),
      ite_eq_right (by decide : (3 : Fin 4) ∉ ({1} : Finset (Fin 4)))]
  norm_num

private lemma chshBoxQ_2 (o : ObsAssign (binObsDom (Fin 4))) : chshBoxQ {2} o = 1 / 2 := by
  unfold chshBoxQ chshBoxQ23
  rw [ite_eq_right (by decide : (0 : Fin 4) ∉ ({2} : Finset (Fin 4))),
      ite_eq_right (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
      ite_eq_right (by decide : ¬ ((2 : Fin 4) ∈ ({2} : Finset (Fin 4)) ∧ (3 : Fin 4) ∈ ({2} : Finset (Fin 4)))),
      ite_eq_left (by decide : (2 : Fin 4) ∈ ({2} : Finset (Fin 4)))]
  norm_num

private lemma chshBoxQ_3 (o : ObsAssign (binObsDom (Fin 4))) : chshBoxQ {3} o = 1 / 2 := by
  unfold chshBoxQ chshBoxQ23
  rw [ite_eq_right (by decide : (0 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      ite_eq_right (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      ite_eq_right (by decide : ¬ ((2 : Fin 4) ∈ ({3} : Finset (Fin 4)) ∧ (3 : Fin 4) ∈ ({3} : Finset (Fin 4)))),
      ite_eq_right (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      ite_eq_left (by decide : (3 : Fin 4) ∈ ({3} : Finset (Fin 4)))]
  norm_num

private lemma chshBoxQ_23 (o : ObsAssign (binObsDom (Fin 4))) :
    chshBoxQ {2, 3} o = chshPair (o 0) (o 1) (o 2) (o 3) := by
  unfold chshBoxQ chshBoxQ23
  rw [ite_eq_right (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      ite_eq_right (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      ite_eq_left (by decide : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) ∧ (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))]
  ring

/-- Explicit valid strictly positive parent-local `CrossScopeDistrictModel` on `chshGraph`
with uniform singletons `1/2` and pair mass `(1 + (3/4) * (-1)^{a+b+x*z}) / 4`, achieving
CHSH value `3 > 2`. -/
noncomputable def chshBoxModel : CrossScopeDistrictModel chshGraph (binObsDom (Fin 4)) where
  q := chshBoxQ
  pos P o := by
    unfold chshBoxQ chshBoxQ23
    apply mul_pos (mul_pos (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    split_ifs
    · exact chshPair_pos _ _ _ _
    · norm_num
    · norm_num
    · norm_num
  districtFactor P o := by
    by_cases h0 : (0 : Fin 4) ∈ P <;> by_cases h1 : (1 : Fin 4) ∈ P <;>
    by_cases h2 : (2 : Fin 4) ∈ P <;> by_cases h3 : (3 : Fin 4) ∈ P
    · have hP : P = {0, 1, 2, 3} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs => unfold chshBoxQ chshBoxQ23; rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left ⟨h2, h3⟩]
      rw [hP, show chshGraph.ccomps {0, 1, 2, 3} = {{0}, {1}, {2, 3}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
          chshBoxQ_0, chshBoxQ_1, chshBoxQ_23]
      ring
    · have hP : P = {0, 1, 2} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs =>
        unfold chshBoxQ chshBoxQ23
        rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right (fun h => h3 h.2), ite_eq_left h2]
      rw [hP, show chshGraph.ccomps {0, 1, 2} = {{0}, {1}, {2}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
          chshBoxQ_0, chshBoxQ_1, chshBoxQ_2]
      norm_num
    · have hP : P = {0, 1, 3} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs =>
        unfold chshBoxQ chshBoxQ23
        rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right (fun h => h2 h.1),
            ite_eq_right h2, ite_eq_left h3]
      rw [hP, show chshGraph.ccomps {0, 1, 3} = {{0}, {1}, {3}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
          chshBoxQ_0, chshBoxQ_1, chshBoxQ_3]
      norm_num
    · have hP : P = {0, 1} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs =>
        unfold chshBoxQ chshBoxQ23
        rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right (fun h => h2 h.1),
            ite_eq_right h2, ite_eq_right h3]
      rw [hP, show chshGraph.ccomps {0, 1} = {{0}, {1}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_singleton, chshBoxQ_0, chshBoxQ_1]
      norm_num
    · have hP : P = {0, 2, 3} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs => unfold chshBoxQ chshBoxQ23; rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left ⟨h2, h3⟩]
      rw [hP, show chshGraph.ccomps {0, 2, 3} = {{0}, {2, 3}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_singleton, chshBoxQ_0, chshBoxQ_23]
      ring
    · have hP : P = {0, 2} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs =>
        unfold chshBoxQ chshBoxQ23
        rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right (fun h => h3 h.2), ite_eq_left h2]
      rw [hP, show chshGraph.ccomps {0, 2} = {{0}, {2}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_singleton, chshBoxQ_0, chshBoxQ_2]
      norm_num
    · have hP : P = {0, 3} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs =>
        unfold chshBoxQ chshBoxQ23
        rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right (fun h => h2 h.1),
            ite_eq_right h2, ite_eq_left h3]
      rw [hP, show chshGraph.ccomps {0, 3} = {{0}, {3}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_singleton, chshBoxQ_0, chshBoxQ_3]
      norm_num
    · have hP : P = {0} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      subst hP
      rw [show chshGraph.ccomps {0} = {{0}} from by decide, Finset.prod_singleton]
    · have hP : P = {1, 2, 3} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs => unfold chshBoxQ chshBoxQ23; rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left ⟨h2, h3⟩]
      rw [hP, show chshGraph.ccomps {1, 2, 3} = {{1}, {2, 3}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_singleton, chshBoxQ_1, chshBoxQ_23]
      ring
    · have hP : P = {1, 2} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs =>
        unfold chshBoxQ chshBoxQ23
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (fun h => h3 h.2), ite_eq_left h2]
      rw [hP, show chshGraph.ccomps {1, 2} = {{1}, {2}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_singleton, chshBoxQ_1, chshBoxQ_2]
      norm_num
    · have hP : P = {1, 3} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      conv_lhs =>
        unfold chshBoxQ chshBoxQ23
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (fun h => h2 h.1),
            ite_eq_right h2, ite_eq_left h3]
      rw [hP, show chshGraph.ccomps {1, 3} = {{1}, {3}} from by decide,
          Finset.prod_insert (by decide), Finset.prod_singleton, chshBoxQ_1, chshBoxQ_3]
      norm_num
    · have hP : P = {1} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      subst hP
      rw [show chshGraph.ccomps {1} = {{1}} from by decide, Finset.prod_singleton]
    · have hP : P = {2, 3} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      subst hP
      rw [show chshGraph.ccomps {2, 3} = {{2, 3}} from by decide, Finset.prod_singleton]
    · have hP : P = {2} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      subst hP
      rw [show chshGraph.ccomps {2} = {{2}} from by decide, Finset.prod_singleton]
    · have hP : P = {3} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      subst hP
      rw [show chshGraph.ccomps {3} = {{3}} from by decide, Finset.prod_singleton]
    · have hP : P = ∅ := by ext v; fin_cases v <;> simp [h0, h1, h2, h3]
      subst hP
      rw [show chshGraph.ccomps ∅ = ∅ from by decide, Finset.prod_empty, chshBoxQ_empty]
  ancMarginal {P A} hAP hAnc o := by
    have hsum2 : ∀ (S : Finset (Fin 4)) (o' : ObsAssign (binObsDom (Fin 4))),
        (2 : Fin 4) ∈ S →
        ∑ a : Bool, chshBoxQ S (Function.update o' 2 a) = chshBoxQ (S.erase 2) o' := by
      intro S o' h2S
      unfold chshBoxQ
      rw [← Finset.mul_sum]
      have h0er : ((0 : Fin 4) ∈ S.erase 2) ↔ ((0 : Fin 4) ∈ S) := by simp
      have h1er : ((1 : Fin 4) ∈ S.erase 2) ↔ ((1 : Fin 4) ∈ S) := by simp
      simp only [h0er, h1er]
      congr 1
      unfold chshBoxQ23
      have h2er : (2 : Fin 4) ∉ S.erase 2 := Finset.notMem_erase 2 S
      have h23er : ¬ ((2 : Fin 4) ∈ S.erase 2 ∧ (3 : Fin 4) ∈ S.erase 2) := fun h => h2er h.1
      by_cases h3S : (3 : Fin 4) ∈ S
      · have h3er : (3 : Fin 4) ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3S⟩
        rw [ite_eq_right h23er, ite_eq_right h2er, ite_eq_left h3er]
        have hrew : ∀ a : Bool,
            (if (2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S then
                chshPair (Function.update o' 2 a 0) (Function.update o' 2 a 1)
                  (Function.update o' 2 a 2) (Function.update o' 2 a 3)
              else if (2 : Fin 4) ∈ S then 1 / 2
              else if (3 : Fin 4) ∈ S then 1 / 2 else 1) =
            chshPair (o' 0) (o' 1) a (o' 3) := fun a => by
          rw [ite_eq_left ⟨h2S, h3S⟩, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
              Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
        simp_rw [hrew]
        exact chshPair_sumA (o' 0) (o' 1) (o' 3)
      · have h3er : (3 : Fin 4) ∉ S.erase 2 := fun h => h3S (Finset.mem_of_mem_erase h)
        rw [ite_eq_right h23er, ite_eq_right h2er, ite_eq_right h3er]
        have h23S : ¬ ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := fun h => h3S h.2
        have hrew : ∀ a : Bool,
            (if (2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S then
                chshPair (Function.update o' 2 a 0) (Function.update o' 2 a 1)
                  (Function.update o' 2 a 2) (Function.update o' 2 a 3)
              else if (2 : Fin 4) ∈ S then (1 : ℝ) / 2
              else if (3 : Fin 4) ∈ S then 1 / 2 else 1) = (1 : ℝ) / 2 := fun _ => by
          rw [ite_eq_right h23S, ite_eq_left h2S]
        simp_rw [hrew]
        rw [Fintype.sum_bool]; norm_num
    have hsum3 : ∀ (S : Finset (Fin 4)) (o' : ObsAssign (binObsDom (Fin 4))),
        (3 : Fin 4) ∈ S →
        ∑ b : Bool, chshBoxQ S (Function.update o' 3 b) = chshBoxQ (S.erase 3) o' := by
      intro S o' h3S
      unfold chshBoxQ
      rw [← Finset.mul_sum]
      have h0er : ((0 : Fin 4) ∈ S.erase 3) ↔ ((0 : Fin 4) ∈ S) := by simp
      have h1er : ((1 : Fin 4) ∈ S.erase 3) ↔ ((1 : Fin 4) ∈ S) := by simp
      simp only [h0er, h1er]
      congr 1
      unfold chshBoxQ23
      have h3er : (3 : Fin 4) ∉ S.erase 3 := Finset.notMem_erase 3 S
      have h23er : ¬ ((2 : Fin 4) ∈ S.erase 3 ∧ (3 : Fin 4) ∈ S.erase 3) := fun h => h3er h.2
      by_cases h2S : (2 : Fin 4) ∈ S
      · have h2er : (2 : Fin 4) ∈ S.erase 3 := Finset.mem_erase.mpr ⟨by decide, h2S⟩
        rw [ite_eq_right h23er, ite_eq_left h2er]
        have hrew : ∀ b : Bool,
            (if (2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S then
                chshPair (Function.update o' 3 b 0) (Function.update o' 3 b 1)
                  (Function.update o' 3 b 2) (Function.update o' 3 b 3)
              else if (2 : Fin 4) ∈ S then 1 / 2
              else if (3 : Fin 4) ∈ S then 1 / 2 else 1) =
            chshPair (o' 0) (o' 1) (o' 2) b := fun b => by
          rw [ite_eq_left ⟨h2S, h3S⟩, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
              Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
        simp_rw [hrew]
        exact chshPair_sumB (o' 0) (o' 1) (o' 2)
      · have h2er : (2 : Fin 4) ∉ S.erase 3 := fun h => h2S (Finset.mem_of_mem_erase h)
        rw [ite_eq_right h23er, ite_eq_right h2er, ite_eq_right h3er]
        have h23S : ¬ ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := fun h => h2S h.1
        have hrew : ∀ b : Bool,
            (if (2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S then
                chshPair (Function.update o' 3 b 0) (Function.update o' 3 b 1)
                  (Function.update o' 3 b 2) (Function.update o' 3 b 3)
              else if (2 : Fin 4) ∈ S then (1 : ℝ) / 2
              else if (3 : Fin 4) ∈ S then 1 / 2 else 1) = (1 : ℝ) / 2 := fun _ => by
          rw [ite_eq_right h23S, ite_eq_right h2S, ite_eq_left h3S]
        simp_rw [hrew]
        rw [Fintype.sum_bool]; norm_num
    have hsum0 : ∀ (S : Finset (Fin 4)) (o' : ObsAssign (binObsDom (Fin 4))),
        (0 : Fin 4) ∈ S → (2 : Fin 4) ∉ S →
        ∑ x : Bool, chshBoxQ S (Function.update o' 0 x) = chshBoxQ (S.erase 0) o' := by
      intro S o' h0S h2S
      have hconst : ∀ x : Bool, chshBoxQ S (Function.update o' 0 x) = ((1 : ℝ) / 2) * chshBoxQ (S.erase 0) o' := by
        intro x
        unfold chshBoxQ chshBoxQ23
        have h0er : (0 : Fin 4) ∉ S.erase 0 := Finset.notMem_erase 0 S
        have h1er : ((1 : Fin 4) ∈ S.erase 0) ↔ ((1 : Fin 4) ∈ S) := by simp
        have h2er : (2 : Fin 4) ∉ S.erase 0 := fun h => h2S (Finset.mem_of_mem_erase h)
        have h3er : ((3 : Fin 4) ∈ S.erase 0) ↔ ((3 : Fin 4) ∈ S) := by simp
        have h23S : ¬ ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := fun h => h2S h.1
        have h23er : ¬ ((2 : Fin 4) ∈ S.erase 0 ∧ (3 : Fin 4) ∈ S.erase 0) := fun h => h2er h.1
        rw [ite_eq_left h0S, ite_eq_right h0er,
            ite_eq_right h23S, ite_eq_right h2S,
            ite_eq_right h23er, ite_eq_right h2er]
        simp only [h1er, h3er]
        ring
      simp_rw [hconst, Fintype.sum_bool]; ring
    have hsum1 : ∀ (S : Finset (Fin 4)) (o' : ObsAssign (binObsDom (Fin 4))),
        (1 : Fin 4) ∈ S → (3 : Fin 4) ∉ S →
        ∑ z : Bool, chshBoxQ S (Function.update o' 1 z) = chshBoxQ (S.erase 1) o' := by
      intro S o' h1S h3S
      have hconst : ∀ z : Bool, chshBoxQ S (Function.update o' 1 z) = ((1 : ℝ) / 2) * chshBoxQ (S.erase 1) o' := by
        intro z
        unfold chshBoxQ chshBoxQ23
        have h0er : ((0 : Fin 4) ∈ S.erase 1) ↔ ((0 : Fin 4) ∈ S) := by simp
        have h1er : (1 : Fin 4) ∉ S.erase 1 := Finset.notMem_erase 1 S
        have h2er : ((2 : Fin 4) ∈ S.erase 1) ↔ ((2 : Fin 4) ∈ S) := by simp
        have h3er : (3 : Fin 4) ∉ S.erase 1 := fun h => h3S (Finset.mem_of_mem_erase h)
        have h23S : ¬ ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := fun h => h3S h.2
        have h23er : ¬ ((2 : Fin 4) ∈ S.erase 1 ∧ (3 : Fin 4) ∈ S.erase 1) := fun h => h3er h.2
        rw [ite_eq_left h1S, ite_eq_right h1er,
            ite_eq_right h23S, ite_eq_right h3S,
            ite_eq_right h23er, ite_eq_right h3er]
        simp only [h0er, h2er]
        ring
      simp_rw [hconst, Fintype.sum_bool]; ring
    have hpeel2 : ∀ (M S : Finset (Fin 4)) (o' : ObsAssign (binObsDom (Fin 4))),
        ((2 : Fin 4) ∈ M → (2 : Fin 4) ∈ S) →
        sumOverSet M (chshBoxQ S) o' =
          sumOverSet (M.erase 2) (chshBoxQ (if (2 : Fin 4) ∈ M then S.erase 2 else S)) o' := by
      intro M S o' hMS
      by_cases h2M : (2 : Fin 4) ∈ M
      · rw [ite_eq_left h2M]
        have hsp : M = M.erase 2 ∪ {2} := by
          ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          by_cases hv : v = 2
          · subst hv; simp [h2M]
          · simp [hv]
        have hd : Disjoint (M.erase 2) {2} := by simp
        conv_lhs => rw [hsp, sumOverSet_union_disjoint hd]
        apply sumOverSet_congr; intro o'' _
        rw [sumOverSet_singleton_eq]
        exact hsum2 S o'' (hMS h2M)
      · rw [ite_eq_right h2M, Finset.erase_eq_of_notMem h2M]
    have hpeel3 : ∀ (M S : Finset (Fin 4)) (o' : ObsAssign (binObsDom (Fin 4))),
        ((3 : Fin 4) ∈ M → (3 : Fin 4) ∈ S) →
        sumOverSet M (chshBoxQ S) o' =
          sumOverSet (M.erase 3) (chshBoxQ (if (3 : Fin 4) ∈ M then S.erase 3 else S)) o' := by
      intro M S o' hMS
      by_cases h3M : (3 : Fin 4) ∈ M
      · rw [ite_eq_left h3M]
        have hsp : M = M.erase 3 ∪ {3} := by
          ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          by_cases hv : v = 3
          · subst hv; simp [h3M]
          · simp [hv]
        have hd : Disjoint (M.erase 3) {3} := by simp
        conv_lhs => rw [hsp, sumOverSet_union_disjoint hd]
        apply sumOverSet_congr; intro o'' _
        rw [sumOverSet_singleton_eq]
        exact hsum3 S o'' (hMS h3M)
      · rw [ite_eq_right h3M, Finset.erase_eq_of_notMem h3M]
    have hpeel0 : ∀ (M S : Finset (Fin 4)) (o' : ObsAssign (binObsDom (Fin 4))),
        ((0 : Fin 4) ∈ M → (0 : Fin 4) ∈ S ∧ (2 : Fin 4) ∉ S) →
        sumOverSet M (chshBoxQ S) o' =
          sumOverSet (M.erase 0) (chshBoxQ (if (0 : Fin 4) ∈ M then S.erase 0 else S)) o' := by
      intro M S o' hMS
      by_cases h0M : (0 : Fin 4) ∈ M
      · rw [ite_eq_left h0M]
        have hsp : M = M.erase 0 ∪ {0} := by
          ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          by_cases hv : v = 0
          · subst hv; simp [h0M]
          · simp [hv]
        have hd : Disjoint (M.erase 0) {0} := by simp
        conv_lhs => rw [hsp, sumOverSet_union_disjoint hd]
        apply sumOverSet_congr; intro o'' _
        rw [sumOverSet_singleton_eq]
        exact hsum0 S o'' (hMS h0M).1 (hMS h0M).2
      · rw [ite_eq_right h0M, Finset.erase_eq_of_notMem h0M]
    have hpeel1 : ∀ (M S : Finset (Fin 4)) (o' : ObsAssign (binObsDom (Fin 4))),
        ((1 : Fin 4) ∈ M → (1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∉ S) →
        sumOverSet M (chshBoxQ S) o' =
          sumOverSet (M.erase 1) (chshBoxQ (if (1 : Fin 4) ∈ M then S.erase 1 else S)) o' := by
      intro M S o' hMS
      by_cases h1M : (1 : Fin 4) ∈ M
      · rw [ite_eq_left h1M]
        have hsp : M = M.erase 1 ∪ {1} := by
          ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          by_cases hv : v = 1
          · subst hv; simp [h1M]
          · simp [hv]
        have hd : Disjoint (M.erase 1) {1} := by simp
        conv_lhs => rw [hsp, sumOverSet_union_disjoint hd]
        apply sumOverSet_congr; intro o'' _
        rw [sumOverSet_singleton_eq]
        exact hsum1 S o'' (hMS h1M).1 (hMS h1M).2
      · rw [ite_eq_right h1M, Finset.erase_eq_of_notMem h1M]
    -- Apply peels in order `2 → 3 → 0 → 1`!
    set M0 := P \ A
    set S1 := if (2 : Fin 4) ∈ M0 then P.erase 2 else P
    set M1 := M0.erase 2
    set S2 := if (3 : Fin 4) ∈ M1 then S1.erase 3 else S1
    set M2 := M1.erase 3
    set S3 := if (0 : Fin 4) ∈ M2 then S2.erase 0 else S2
    set M3 := M2.erase 0
    set S4 := if (1 : Fin 4) ∈ M3 then S3.erase 1 else S3
    set M4 := M3.erase 1
    have hp2_ok : (2 : Fin 4) ∈ M0 → (2 : Fin 4) ∈ P := fun h => (Finset.mem_sdiff.mp h).1
    have hp3_ok : (3 : Fin 4) ∈ M1 → (3 : Fin 4) ∈ S1 := fun h => by
      have h3P : (3 : Fin 4) ∈ P := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1
      dsimp only [S1]; split_ifs
      · exact Finset.mem_erase.mpr ⟨by decide, h3P⟩
      · exact h3P
    have hp0_ok : (0 : Fin 4) ∈ M2 → (0 : Fin 4) ∈ S2 ∧ (2 : Fin 4) ∉ S2 := fun h => by
      have h0M0 : (0 : Fin 4) ∈ M0 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
      have h0P : (0 : Fin 4) ∈ P := (Finset.mem_sdiff.mp h0M0).1
      have h0nA : (0 : Fin 4) ∉ A := (Finset.mem_sdiff.mp h0M0).2
      have h2nA : (2 : Fin 4) ∉ A := fun h2A => h0nA (by
        rw [← hAnc]
        exact chshGraph.ancIn_closed h0P (chshGraph.subset_ancIn hAP h2A) (Or.inl ⟨rfl, rfl⟩))
      constructor
      · dsimp only [S2, S1]; split_ifs <;> simp [h0P]
      · dsimp only [S2, S1]
        by_cases h2P : (2 : Fin 4) ∈ P
        · have h2M0 : (2 : Fin 4) ∈ M0 := Finset.mem_sdiff.mpr ⟨h2P, h2nA⟩
          rw [ite_eq_left h2M0]
          split_ifs <;> simp
        · have h2nM0 : (2 : Fin 4) ∉ M0 := fun h' => h2P (Finset.mem_sdiff.mp h').1
          rw [ite_eq_right h2nM0]
          split_ifs <;> simp [h2P]
    have hp1_ok : (1 : Fin 4) ∈ M3 → (1 : Fin 4) ∈ S3 ∧ (3 : Fin 4) ∉ S3 := fun h => by
      have h1M0 : (1 : Fin 4) ∈ M0 :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have h1P : (1 : Fin 4) ∈ P := (Finset.mem_sdiff.mp h1M0).1
      have h1nA : (1 : Fin 4) ∉ A := (Finset.mem_sdiff.mp h1M0).2
      have h3nA : (3 : Fin 4) ∉ A := fun h3A => h1nA (by
        rw [← hAnc]
        exact chshGraph.ancIn_closed h1P (chshGraph.subset_ancIn hAP h3A) (Or.inr ⟨rfl, rfl⟩))
      constructor
      · dsimp only [S3, S2, S1]; split_ifs <;> simp [h1P]
      · dsimp only [S3, S2, S1]
        by_cases h3P : (3 : Fin 4) ∈ P
        · have h3M1 : (3 : Fin 4) ∈ M1 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr ⟨h3P, h3nA⟩⟩
          rw [ite_eq_left h3M1]
          split_ifs <;> simp
        · have h3nM1 : (3 : Fin 4) ∉ M1 :=
            fun h' => h3P (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h')).1
          rw [ite_eq_right h3nM1]
          split_ifs <;> simp [h3P]
    rw [hpeel2 M0 P o hp2_ok, hpeel3 M1 S1 o hp3_ok,
        hpeel0 M2 S2 o hp0_ok, hpeel1 M3 S3 o hp1_ok]
    have hM4 : M4 = ∅ := by
      ext v; fin_cases v <;> simp [M4, M3, M2, M1]
    have hS1_mem : ∀ v, v ∈ S1 ↔ v ∈ P ∧ (v = 2 → v ∈ A) := fun v => by
      dsimp only [S1]
      by_cases h2M : (2 : Fin 4) ∈ M0
      · rw [ite_eq_left h2M, Finset.mem_erase]
        have h2nA : (2 : Fin 4) ∉ A := (Finset.mem_sdiff.mp h2M).2
        exact ⟨fun ⟨hne, hvP⟩ => ⟨hvP, fun h => absurd h hne⟩,
               fun ⟨hvP, himp⟩ => ⟨fun h => h2nA (h ▸ himp h), hvP⟩⟩
      · rw [ite_eq_right h2M]
        refine ⟨fun hvP => ⟨hvP, fun h => ?_⟩, fun h => h.1⟩
        subst h
        by_contra h2nA
        exact h2M (Finset.mem_sdiff.mpr ⟨hvP, h2nA⟩)
    have hS2_mem : ∀ v, v ∈ S2 ↔ v ∈ S1 ∧ (v = 3 → v ∈ A) := fun v => by
      dsimp only [S2]
      by_cases h3M : (3 : Fin 4) ∈ M1
      · rw [ite_eq_left h3M, Finset.mem_erase]
        have h3nA : (3 : Fin 4) ∉ A := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h3M)).2
        exact ⟨fun ⟨hne, hv⟩ => ⟨hv, fun h => absurd h hne⟩,
               fun ⟨hv, himp⟩ => ⟨fun h => h3nA (h ▸ himp h), hv⟩⟩
      · rw [ite_eq_right h3M]
        refine ⟨fun hv => ⟨hv, fun h => ?_⟩, fun h => h.1⟩
        subst h
        have h3P : (3 : Fin 4) ∈ P := ((hS1_mem 3).mp hv).1
        by_contra h3nA
        exact h3M (Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr ⟨h3P, h3nA⟩⟩)
    have hS3_mem : ∀ v, v ∈ S3 ↔ v ∈ S2 ∧ (v = 0 → v ∈ A) := fun v => by
      dsimp only [S3]
      by_cases h0M : (0 : Fin 4) ∈ M2
      · rw [ite_eq_left h0M, Finset.mem_erase]
        have h0nA : (0 : Fin 4) ∉ A :=
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h0M))).2
        exact ⟨fun ⟨hne, hv⟩ => ⟨hv, fun h => absurd h hne⟩,
               fun ⟨hv, himp⟩ => ⟨fun h => h0nA (h ▸ himp h), hv⟩⟩
      · rw [ite_eq_right h0M]
        refine ⟨fun hv => ⟨hv, fun h => ?_⟩, fun h => h.1⟩
        subst h
        have h0P : (0 : Fin 4) ∈ P := ((hS1_mem 0).mp ((hS2_mem 0).mp hv).1).1
        by_contra h0nA
        exact h0M (Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr ⟨h0P, h0nA⟩⟩⟩)
    have hS4_mem : ∀ v, v ∈ S4 ↔ v ∈ S3 ∧ (v = 1 → v ∈ A) := fun v => by
      dsimp only [S4]
      by_cases h1M : (1 : Fin 4) ∈ M3
      · rw [ite_eq_left h1M, Finset.mem_erase]
        have h1nA : (1 : Fin 4) ∉ A :=
          (Finset.mem_sdiff.mp
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1M)))).2
        exact ⟨fun ⟨hne, hv⟩ => ⟨hv, fun h => absurd h hne⟩,
               fun ⟨hv, himp⟩ => ⟨fun h => h1nA (h ▸ himp h), hv⟩⟩
      · rw [ite_eq_right h1M]
        refine ⟨fun hv => ⟨hv, fun h => ?_⟩, fun h => h.1⟩
        subst h
        have h1P : (1 : Fin 4) ∈ P :=
          ((hS1_mem 1).mp ((hS2_mem 1).mp ((hS3_mem 1).mp hv).1).1).1
        by_contra h1nA
        exact h1M (Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr ⟨h1P, h1nA⟩⟩⟩⟩)
    have hS4 : S4 = A := by
      ext v
      rw [hS4_mem, hS3_mem, hS2_mem, hS1_mem]
      constructor
      · intro h
        fin_cases v
        · exact h.1.2 rfl
        · exact h.2 rfl
        · exact h.1.1.1.2 rfl
        · exact h.1.1.2 rfl
      · intro hvA
        exact ⟨⟨⟨⟨hAP hvA, fun _ => hvA⟩, fun _ => hvA⟩, fun _ => hvA⟩, fun _ => hvA⟩
    change sumOverSet M4 (chshBoxQ S4) o = chshBoxQ A o
    rw [hM4, hS4, sumOverSet_empty]

lemma chshBoxModel_isParentLocal : IsParentLocal chshBoxModel := by
  intro P o₁ o₂ h
  show chshBoxQ P o₁ = chshBoxQ P o₂
  unfold chshBoxQ chshBoxQ23
  by_cases h23 : (2 : Fin 4) ∈ P ∧ (3 : Fin 4) ∈ P
  · rw [ite_eq_left h23, ite_eq_left h23]
    have ho2 : o₁ 2 = o₂ 2 := h 2 (Finset.mem_union_left _ h23.1)
    have ho3 : o₁ 3 = o₂ 3 := h 3 (Finset.mem_union_left _ h23.2)
    have ho0 : o₁ 0 = o₂ 0 := h 0 (Finset.mem_union_right _
      (mem_paSet_iff.mpr ⟨2, h23.1, Or.inl ⟨rfl, rfl⟩⟩))
    have ho1 : o₁ 1 = o₂ 1 := h 1 (Finset.mem_union_right _
      (mem_paSet_iff.mpr ⟨3, h23.2, Or.inr ⟨rfl, rfl⟩⟩))
    rw [ho0, ho1, ho2, ho3]
  · rw [ite_eq_right h23, ite_eq_right h23]

lemma chshBoxModel_val : chshVal (chshBoxModel.q {2, 3}) = 3 := by
  have hq : ∀ x z a b : Bool,
      chshBoxModel.q {2, 3} (mkObsCHSH x z a b) = chshPair x z a b := fun x z a b => by
    show chshBoxQ {2, 3} (mkObsCHSH x z a b) = chshPair x z a b
    rw [chshBoxQ_23]; rfl
  have hcorr : ∀ x z : Bool,
      chshCorr (chshBoxModel.q {2, 3}) x z = (3 / 4 : ℝ) * (if x && z then -1 else 1) := fun x z => by
    unfold chshCorr
    simp_rw [hq]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases x <;> cases z <;> norm_num [chshPair, wchi]
  unfold chshVal
  rw [hcorr false false, hcorr false true, hcorr true false, hcorr true true]
  norm_num

/-- **Exclusive-Parent CHSH Obstruction (`exclusive_parent_chsh_obstruction`):**
On binary `X → A ↔ B ← Z` (`chshGraph`):
1. EVERY `CausalModel` satisfies `|chshVal (M.Q {2, 3})| ≤ 2`,
2. `chshBoxModel` is a valid strictly positive parent-local `CrossScopeDistrictModel` with
   uniform singletons `1/2` and `chshVal (chshBoxModel.q {2, 3}) = 3 > 2`,
3. Consequently, NO `CausalModel` on `chshGraph` realizes `chshBoxModel`'s numerical kernels! -/
theorem exclusive_parent_chsh_obstruction :
    (∀ M : CausalModel chshGraph (binObsDom (Fin 4)), |chshVal (M.Q {2, 3})| ≤ 2) ∧
    IsParentLocal chshBoxModel ∧
    chshVal (chshBoxModel.q {2, 3}) = 3 ∧
    ¬ ∃ M : CausalModel chshGraph (binObsDom (Fin 4)),
      ∀ o : ObsAssign (binObsDom (Fin 4)), M.Q {2, 3} o = chshBoxModel.q {2, 3} o := by
  refine ⟨chsh_sem_bound, chshBoxModel_isParentLocal, chshBoxModel_val, ?_⟩
  rintro ⟨M, hEq⟩
  have hfun : M.Q {2, 3} = chshBoxModel.q {2, 3} := funext hEq
  have hle := chsh_sem_bound M
  rw [hfun, chshBoxModel_val] at hle
  norm_num at hle

end ChannelTransferAndProtectedPairs

end Causality.TCChannelTransferAndProtectedPairs
