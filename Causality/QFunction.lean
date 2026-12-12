import Causality.SEM
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fundamental Properties of Q-Functions (Tian & Pearl 2003; Huang & Valtorta 2008)

This file proves the core algebraic theorems for `Q[S]`:
1. **Q-Marginalization (Theorem 1 of Huang & Valtorta 2008 / Lemma 1 of Kivva et al. 2022)**:
   If `W ⊆ C` is ancestral in `G[C]`, then `∑_{C \ W} Q[C] = Q[W]`.
2. **Positivity inheritance**: If `M.IsPositive` (`P(V) > 0`), then `Q[S](obs) > 0` for every `S ⊆ V`
   and every `obs` (Remark 1 of Kivva et al. 2022).
3. **C-Component Factorization (Theorem 2(i) of Huang & Valtorta 2008)**:
   If `S = S₁ ∪ S₂` is disjoint with no bidirected edge crossing between `S₁` and `S₂`, then
   `Q[S] = Q[S₁] * Q[S₂]`, and hence `Q[S] = ∏_{C ∈ ccomps(S)} Q[C]`.
4. **Tian's Inverse Formula (Theorem 2(ii) / Proposition 2 of Kivva et al. 2022)**:
   Under positivity, each c-component factor `Q[C]` is uniquely determined by `Q[S]` via the
   telescoping topological product formula!
-/

open scoped BigOperators

namespace Causality

namespace CausalModel

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-! ### 1. Q-Marginalization (Theorem 1 of Huang & Valtorta 2008) -/

/-- Summing out a single sink vertex `w ∈ C` (with no children in `C`) from `Q[C]` yields `Q[C.erase w]`. -/
lemma sum_Q_sink (M : CausalModel G D) {C : Finset V} {w : V}
    (hwC : w ∈ C) (hsink : ∀ c ∈ C, ¬ G.dir w c) (obs : ObsAssign D) :
    ∑ val : D.Dom w, M.Q C (Function.update obs w val) = M.Q (C.erase w) obs := by
  unfold Q
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro lat _
  have hterm : ∀ val : D.Dom w,
      (∏ v ∈ C, M.pV v (Function.update obs w val) lat) * (∏ u : U, M.pU u (lat u)) =
      M.pV w (Function.update obs w val) lat *
        ((∏ v ∈ C.erase w, M.pV v obs lat) * (∏ u : U, M.pU u (lat u))) := by
    intro val
    rw [← Finset.mul_prod_erase C (fun v => M.pV v (Function.update obs w val) lat) hwC]
    have hprod : ∏ v ∈ C.erase w, M.pV v (Function.update obs w val) lat =
        ∏ v ∈ C.erase w, M.pV v obs lat := by
      apply Finset.prod_congr rfl
      intro v hv
      have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
      have hvC : v ∈ C := (Finset.mem_erase.mp hv).2
      apply M.pV_local v _ _ lat lat
      · exact Function.update_of_ne hvw val obs
      · intro p hp
        have hpw : p ≠ w := fun h => hsink v hvC (h ▸ hp)
        exact Function.update_of_ne hpw val obs
      · intro _ _; rfl
    rw [hprod, mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul, M.pV_sum_one w obs lat, one_mul]

/-- Auxiliary: summing a function over all assignments agreeing with `obs` outside a finite set `Z`. -/
noncomputable def sumOver (Z : Finset V) (f : ObsAssign D → ℝ) (obs : ObsAssign D) : ℝ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ Z) obs' obs),
    f obs'

lemma sumOver_empty (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOver (∅ : Finset V) f obs = f obs := by
  unfold sumOver
  have hfilt : Finset.univ.filter (fun obs' : ObsAssign D =>
      AgreeOn (Finset.univ \ ∅) obs' obs) = {obs} := by
    ext obs'
    simp only [Finset.sdiff_empty, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, AgreeOn]
    constructor
    · intro h; funext v; exact h v trivial
    · rintro rfl v _; rfl
  rw [hfilt, Finset.sum_singleton]

lemma sumOver_insert {Z : Finset V} {w : V} (hw : w ∉ Z)
    (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOver (insert w Z) f obs =
      sumOver Z (fun o => ∑ val : D.Dom w, f (Function.update o w val)) obs := by
  unfold sumOver
  -- Bijection between {obs' | AgreeOn (univ \ insert w Z) obs' obs}
  -- and {o | AgreeOn (univ \ Z) o obs} × D.Dom w via (o, val) ↦ Function.update o w val
  let S₁ := Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ insert w Z) obs' obs)
  let S₂ := Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ Z) o obs)
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Function.update p.1 w p.2) ?_ ?_ ?_ ?_
  · intro ⟨o, val⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, and_true, S₂, S₁, Finset.mem_filter,
      true_and, AgreeOn, Finset.mem_sdiff, Finset.mem_insert, not_or] at hp ⊢
    intro v ⟨hvw, hvZ⟩
    rw [Function.update_of_ne hvw]
    exact hp v hvZ
  · intro ⟨o₁, val₁⟩ hp₁ ⟨o₂, val₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_univ, and_true, S₂, Finset.mem_filter,
      true_and, AgreeOn, Finset.mem_sdiff] at hp₁ hp₂
    have hval : val₁ = val₂ := by
      have := congr_fun heq w
      simp at this
      exact this
    have ho : o₁ = o₂ := by
      funext v
      by_cases hvw : v = w
      · subst hvw
        rw [hp₁ v hw, hp₂ v hw]
      · have := congr_fun heq v
        simp [Function.update_of_ne hvw] at this
        exact this
    exact Prod.ext ho hval
  · intro obs' hobs'
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff,
      Finset.mem_insert, not_or] at hobs'
    refine ⟨(Function.update obs' w (obs w), obs' w), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, and_true, S₂, Finset.mem_filter,
        true_and, AgreeOn, Finset.mem_sdiff]
      intro v hvZ
      by_cases hvw : v = w
      · subst hvw; simp
      · rw [Function.update_of_ne hvw]
        exact hobs' v ⟨hvw, hvZ⟩
    · funext v
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [Function.update_of_ne hvw]
  · intro _ _; rfl

lemma sumOver_congr {Z : Finset V} {f g : ObsAssign D → ℝ} {obs : ObsAssign D}
    (h : ∀ o, AgreeOn (Finset.univ \ Z) o obs → f o = g o) :
    sumOver Z f obs = sumOver Z g obs := by
  unfold sumOver
  apply Finset.sum_congr rfl
  intro o ho
  exact h o (Finset.mem_filter.mp ho).2

lemma QXY_eq_sumOver (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs = sumOver (Finset.univ \ (X ∪ Y)) (M.Q (Finset.univ \ Y)) obs := by
  unfold QXY sumOver
  congr 1
  ext obs'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hset : Finset.univ \ (Finset.univ \ (X ∪ Y)) = X ∪ Y := by
    ext v; simp
  rw [hset]

/-- **Theorem 1 (Huang & Valtorta 2008) / Lemma 1 (Kivva et al. 2022)**:
    If `W ⊆ C` is ancestral in `G[C]`, then summing `Q[C]` over `C \ W` equals `Q[W]`. -/
theorem Q_marginal_ancestral (M : CausalModel G D) {W C : Finset V}
    (hAnc : G.IsAncestralIn W C) (obs : ObsAssign D) :
    sumOver (C \ W) (M.Q C) obs = M.Q W obs := by
  induction hn : (C \ W).card generalizing C obs with
  | zero =>
    have hCW : C \ W = ∅ := Finset.card_eq_zero.mp hn
    have hEq : C = W := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hCW) hAnc.1
    subst hEq
    rw [Finset.sdiff_self, sumOver_empty]
  | succ n ih =>
    have hne : (C \ W).Nonempty := Finset.card_pos.mp (by omega)
    rcases G.exists_sink_of_nonempty hne with ⟨w, hwCW, hwsink_diff⟩
    have hwC : w ∈ C := (Finset.mem_sdiff.mp hwCW).1
    have hwW : w ∉ W := (Finset.mem_sdiff.mp hwCW).2
    -- Since W is ancestral in G[C], w ∉ W cannot have any child in W either; hence w is a sink in C!
    have hwsink_C : ∀ c ∈ C, ¬ G.dir w c := by
      intro c hc hwc
      by_cases hcW : c ∈ W
      · exact hwW (hAnc.2 w hwC c hcW hwc)
      · exact hwsink_diff c (Finset.mem_sdiff.mpr ⟨hc, hcW⟩) hwc
    have hsplit : C \ W = insert w ((C.erase w) \ W) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxC, hxW⟩
        by_cases hxw : x = w
        · exact Or.inl hxw
        · exact Or.inr ⟨⟨hxw, hxC⟩, hxW⟩
      · rintro (rfl | ⟨⟨_, hxC⟩, hxW⟩)
        · exact ⟨hwC, hwW⟩
        · exact ⟨hxC, hxW⟩
    have hw_not_mem : w ∉ (C.erase w) \ W := by simp
    rw [hsplit, sumOver_insert hw_not_mem]
    have hstep : ∀ o, sumOver ((C.erase w) \ W) (fun o => ∑ val, M.Q C (Function.update o w val)) o =
        sumOver ((C.erase w) \ W) (M.Q (C.erase w)) o := by
      intro o
      apply sumOver_congr
      intro o' _
      exact M.sum_Q_sink hwC hwsink_C o'
    rw [hstep]
    have hAnc' : G.IsAncestralIn W (C.erase w) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hwW (h ▸ hx), hAnc.1 hx⟩
      · intro x hx y hy hdir
        exact hAnc.2 x (Finset.mem_of_mem_erase hx) y hy hdir
    have hcard' : ((C.erase w) \ W).card = n := by
      have := congr_arg Finset.card hsplit
      rw [Finset.card_insert_of_notMem hw_not_mem] at this
      omega
    exact ih hAnc' obs hcard'

/-- **Ancestral Pruning for `Q(X, Y)`**:
    If `X` and `Y` are disjoint, then `Q(X, Y) = ∑_{D \ X} Q[D]` where `D = Anc_{G[V \ Y]}(X)`. -/
theorem QXY_eq_sumOver_anc (M : CausalModel G D) {X Y : Finset V} (hXY : Disjoint X Y)
    (obs : ObsAssign D) :
    M.QXY X Y obs = sumOver (G.ancIn (Finset.univ \ Y) X \ X)
      (M.Q (G.ancIn (Finset.univ \ Y) X)) obs := by
  let A := Finset.univ \ Y
  let W := G.ancIn A X
  have hXA : X ⊆ A := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩
  have hXW : X ⊆ W := G.subset_ancIn hXA
  have hWA : W ⊆ A := G.ancIn_subset A X
  have hAnc : G.IsAncestralIn W A := G.ancIn_isAncestralIn A X
  -- Split `univ \ (X ∪ Y) = (W \ X) ∪ (A \ W)` disjointly!
  have hZ : Finset.univ \ (X ∪ Y) = (W \ X) ∪ (A \ W) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, A]
    constructor
    · intro hv
      push_neg at hv
      by_cases hvW : v ∈ W
      · exact Or.inl ⟨hvW, hv.1⟩
      · exact Or.inr ⟨hv.2, hvW⟩
    · rintro (⟨hvW, hvX⟩ | ⟨hvY, hvnotW⟩)
      · have hvA : v ∈ A := hWA hvW
        exact fun h => h.elim hvX (Finset.mem_sdiff.mp hvA).2
      · intro h
        rcases h with hvX | hvY'
        · exact hvnotW (hXW hvX)
        · exact hvY hvY'
  have hdisj : Disjoint (W \ X) (A \ W) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_sdiff.mp hv1).1
  rw [M.QXY_eq_sumOver, hZ]
  -- Nested `sumOver (Z₁ ∪ Z₂) f obs = sumOver Z₁ (fun o => sumOver Z₂ f o) obs`
  have hsumOver_union : ∀ (Z₁ Z₂ : Finset V), Disjoint Z₁ Z₂ →
      ∀ (f : ObsAssign D → ℝ) (o : ObsAssign D),
        sumOver (Z₁ ∪ Z₂) f o = sumOver Z₁ (fun o' => sumOver Z₂ f o') o := by
    intro Z₁ Z₂ hd f o
    induction Z₁ using Finset.induction_on generalizing f o with
    | empty =>
      rw [Finset.empty_union, sumOver_empty]
    | @insert a s has ih =>
      have haZ₂ : a ∉ Z₂ := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
      have ha_union : a ∉ s ∪ Z₂ := by
        simp [has, haZ₂]
      have hd' : Disjoint s Z₂ := Disjoint.mono_left (Finset.subset_insert a s) hd
      rw [Finset.insert_union, sumOver_insert ha_union, sumOver_insert has]
      rw [ih hd' (fun o' => ∑ val : D.Dom a, f (Function.update o' a val)) o]
      apply sumOver_congr
      intro o' _
      -- Commute `sumOver Z₂` and `∑ val : D.Dom a`
      unfold sumOver
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro val _
      -- Bijection between agreeing on `univ \ Z₂` with `update o' a val` and updating inside!
      refine Finset.sum_bij (fun o'' _ => Function.update o'' a val) ?_ ?_ ?_ ?_
      · intro o'' ho''
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho'' ⊢
        intro v hv
        by_cases hva : v = a
        · subst hva; simp
        · rw [Function.update_of_ne hva, Function.update_of_ne hva]
          exact ho'' v hv
      · intro o₁ ho₁ o₂ ho₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho₁ ho₂
        funext v
        by_cases hva : v = a
        · rw [hva, ho₁ a haZ₂, ho₂ a haZ₂]
        · have := congr_fun heq v
          simpa [Function.update_of_ne hva] using this
      · intro o'' ho''
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho''
        refine ⟨Function.update o'' a (o' a), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff]
          intro v hv
          by_cases hva : v = a
          · subst hva; simp
          · rw [Function.update_of_ne hva]
            have := ho'' v hv
            rwa [Function.update_of_ne hva] at this
        · funext v
          by_cases hva : v = a
          · rw [hva]
            have h1 := ho'' a haZ₂
            simp at h1
            simp [h1]
          · simp [Function.update_of_ne hva]
      · intro _ _; rfl
  rw [hsumOver_union (W \ X) (A \ W) hdisj]
  apply sumOver_congr
  intro o _
  exact M.Q_marginal_ancestral hAnc o

/-! ### 2. Positivity Inheritance (Remark 1 of Kivva et al. 2022) -/

/-- If `M` is strictly positive (`P(V) > 0`), then `Q[S](obs) > 0` for every `S ⊆ V` and every `obs`. -/
lemma Q_pos_of_isPositive (M : CausalModel G D) (hpos : M.IsPositive)
    (S : Finset V) (obs : ObsAssign D) :
    0 < M.Q S obs := by
  have hobs_pos : 0 < M.Q Finset.univ obs := hpos obs
  unfold Q at hobs_pos ⊢
  -- Since ∑ lat, (∏ v ∈ univ, pV) * (∏ u, pU) > 0, there exists some lat with strictly positive term!
  have hex : ∃ lat : (∀ u : U, M.DomU u),
      0 < (∏ v ∈ Finset.univ, M.pV v obs lat) * (∏ u : U, M.pU u (lat u)) := by
    by_contra hall
    push_neg at hall
    have hle : ∑ lat : (∀ u : U, M.DomU u),
        (∏ v ∈ Finset.univ, M.pV v obs lat) * (∏ u : U, M.pU u (lat u)) ≤ 0 :=
      Finset.sum_nonpos (fun lat _ => hall lat)
    linarith
  rcases hex with ⟨lat₀, hlat₀⟩
  have hprodU_pos : 0 < ∏ u : U, M.pU u (lat₀ u) := by
    by_contra hle
    push_neg at hle
    have h0 : ∏ u : U, M.pU u (lat₀ u) = 0 :=
      le_antisymm hle (Finset.prod_nonneg (fun u _ => M.pU_nonneg u (lat₀ u)))
    rw [h0, mul_zero] at hlat₀
    exact lt_irrefl 0 hlat₀
  have hprodV_pos : 0 < ∏ v ∈ Finset.univ, M.pV v obs lat₀ := by
    by_contra hle
    push_neg at hle
    have h0 : ∏ v ∈ Finset.univ, M.pV v obs lat₀ = 0 :=
      le_antisymm hle (Finset.prod_nonneg (fun v _ => M.pV_nonneg v obs lat₀))
    rw [h0, zero_mul] at hlat₀
    exact lt_irrefl 0 hlat₀
  have hpV_pos : ∀ v : V, 0 < M.pV v obs lat₀ := by
    intro v
    by_contra hle
    push_neg at hle
    have h0 : M.pV v obs lat₀ = 0 := le_antisymm hle (M.pV_nonneg v obs lat₀)
    have hprod0 : ∏ w ∈ Finset.univ, M.pV w obs lat₀ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) h0
    linarith
  have hterm_pos : 0 < (∏ v ∈ S, M.pV v obs lat₀) * (∏ u : U, M.pU u (lat₀ u)) :=
    mul_pos (Finset.prod_pos (fun v _ => hpV_pos v)) hprodU_pos
  have hle_sum : (∏ v ∈ S, M.pV v obs lat₀) * (∏ u : U, M.pU u (lat₀ u)) ≤
      ∑ lat : (∀ u : U, M.DomU u),
        (∏ v ∈ S, M.pV v obs lat) * (∏ u : U, M.pU u (lat u)) :=
    Finset.single_le_sum (fun lat _ => mul_nonneg
      (Finset.prod_nonneg (fun v _ => M.pV_nonneg v obs lat))
      (Finset.prod_nonneg (fun u _ => M.pU_nonneg u (lat u)))) (Finset.mem_univ lat₀)
  linarith

lemma QXY_pos_of_isPositive (M : CausalModel G D) (hpos : M.IsPositive)
    (X Y : Finset V) (obs : ObsAssign D) :
    0 < M.QXY X Y obs := by
  unfold QXY
  have hmem : obs ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs) := by
    simp [AgreeOn]
  have hle : M.Q (Finset.univ \ Y) obs ≤
      ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
        M.Q (Finset.univ \ Y) obs' :=
    Finset.single_le_sum (fun obs' _ => M.Q_nonneg _ obs') hmem
  exact lt_of_lt_of_le (M.Q_pos_of_isPositive hpos _ obs) hle

/-! ### 3. C-Component Factorization (Theorem 2(i) of Huang & Valtorta 2008) -/

/-- If `S₁` and `S₂` are disjoint and share no unobserved confounder, then
    `Q[S₁ ∪ S₂] = Q[S₁] * Q[S₂]`. -/
theorem Q_union_of_no_cross_confounder (M : CausalModel G D) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂)
    (hno : ∀ u : U, ¬ ((∃ a ∈ S₁, G.uHasChild u a) ∧ (∃ b ∈ S₂, G.uHasChild u b)))
    (obs : ObsAssign D) :
    M.Q (S₁ ∪ S₂) obs = M.Q S₁ obs * M.Q S₂ obs := by
  -- Partition U into U₁ (confounders touching S₁) and U₂ = univ \ U₁
  let U₁ : Finset U := Finset.univ.filter (fun u => ∃ a ∈ S₁, G.uHasChild u a)
  let U₂ : Finset U := Finset.univ \ U₁
  have hU_disj : Disjoint U₁ U₂ := disjoint_sdiff_self_right
  have hU_union : U₁ ∪ U₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U₁)
  -- Equivalence (∀ u : U, DomU u) ≃ (∀ u : U₁, DomU u.1) × (∀ u : U₂, DomU u.1)
  let e : (∀ u : U, M.DomU u) ≃ (∀ u : ↥U₁, M.DomU u.1) × (∀ u : ↥U₂, M.DomU u.1) :=
    { toFun := fun lat => (fun u => lat u.1, fun u => lat u.1)
      invFun := fun p u =>
        if hu : u ∈ U₁ then p.1 ⟨u, hu⟩
        else p.2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
      left_inv := by
        intro lat; funext u; by_cases hu : u ∈ U₁ <;> simp [hu]
      right_inv := by
        intro ⟨p₁, p₂⟩
        ext u
        · simp [u.2]
        · have hu : u.1 ∉ U₁ := (Finset.mem_sdiff.mp u.2).2
          simp [hu] }
  -- Extend a partial assignment on U₁ to all of U using arbitrary default values on U₂
  let defLat : ∀ u : U, M.DomU u := fun u => Classical.arbitrary (M.DomU u)
  let ext₁ : (∀ u : ↥U₁, M.DomU u.1) → (∀ u : U, M.DomU u) :=
    fun p₁ => e.symm (p₁, fun u => defLat u.1)
  let ext₂ : (∀ u : ↥U₂, M.DomU u.1) → (∀ u : U, M.DomU u) :=
    fun p₂ => e.symm (fun u => defLat u.1, p₂)
  -- Factor `Q (S₁ ∪ S₂)` using `e`
  have hprod_S : ∀ p : (∀ u : ↥U₁, M.DomU u.1) × (∀ u : ↥U₂, M.DomU u.1),
      (∏ v ∈ S₁ ∪ S₂, M.pV v obs (e.symm p)) * (∏ u : U, M.pU u (e.symm p u)) =
      ((∏ v ∈ S₁, M.pV v obs (ext₁ p.1)) * (∏ u ∈ U₁.attach, M.pU u.1 (p.1 u))) *
      ((∏ v ∈ S₂, M.pV v obs (ext₂ p.2)) * (∏ u ∈ U₂.attach, M.pU u.1 (p.2 u))) := by
    intro ⟨p₁, p₂⟩
    rw [Finset.prod_union hdisj]
    have hV₁ : ∏ v ∈ S₁, M.pV v obs (e.symm (p₁, p₂)) = ∏ v ∈ S₁, M.pV v obs (ext₁ p₁) := by
      apply Finset.prod_congr rfl
      intro v hv
      apply M.pV_local v obs obs _ _ rfl (fun _ _ => rfl)
      intro u huv
      have hu : u ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hv, huv⟩
      simp [e, ext₁, hu]
    have hV₂ : ∏ v ∈ S₂, M.pV v obs (e.symm (p₁, p₂)) = ∏ v ∈ S₂, M.pV v obs (ext₂ p₂) := by
      apply Finset.prod_congr rfl
      intro v hv
      apply M.pV_local v obs obs _ _ rfl (fun _ _ => rfl)
      intro u huv
      have hu : u ∉ U₁ := by
        intro hu1
        have h1 := (Finset.mem_filter.mp hu1).2
        exact hno u ⟨h1, ⟨v, hv, huv⟩⟩
      simp [e, ext₂, hu]
    have hU : ∏ u : U, M.pU u (e.symm (p₁, p₂) u) =
        (∏ u ∈ U₁.attach, M.pU u.1 (p₁ u)) * (∏ u ∈ U₂.attach, M.pU u.1 (p₂ u)) := by
      rw [← hU_union, Finset.prod_union hU_disj]
      congr 1
      · rw [← Finset.prod_attach U₁ (fun u => M.pU u (e.symm (p₁, p₂) u))]
        apply Finset.prod_congr rfl
        intro u _
        simp [e, u.2]
      · rw [← Finset.prod_attach U₂ (fun u => M.pU u (e.symm (p₁, p₂) u))]
        apply Finset.prod_congr rfl
        intro u _
        have hu : u.1 ∉ U₁ := (Finset.mem_sdiff.mp u.2).2
        simp [e, hu]
    rw [hV₁, hV₂, hU]
    ring
  have hQ₁ : M.Q S₁ obs =
      ∑ p₁ : (∀ u : ↥U₁, M.DomU u.1),
        (∏ v ∈ S₁, M.pV v obs (ext₁ p₁)) * (∏ u ∈ U₁.attach, M.pU u.1 (p₁ u)) := by
    unfold Q
    rw [Fintype.sum_equiv e _ (fun p => (∏ v ∈ S₁, M.pV v obs (e.symm p)) *
        (∏ u : U, M.pU u (e.symm p u))) (fun lat => by simp)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p₁ _
    have hterm : ∀ p₂ : (∀ u : ↥U₂, M.DomU u.1),
        (∏ v ∈ S₁, M.pV v obs (e.symm (p₁, p₂))) * (∏ u : U, M.pU u (e.symm (p₁, p₂) u)) =
        ((∏ v ∈ S₁, M.pV v obs (ext₁ p₁)) * (∏ u ∈ U₁.attach, M.pU u.1 (p₁ u))) *
        (∏ u ∈ U₂.attach, M.pU u.1 (p₂ u)) := by
      intro p₂
      have hV₁ : ∏ v ∈ S₁, M.pV v obs (e.symm (p₁, p₂)) = ∏ v ∈ S₁, M.pV v obs (ext₁ p₁) := by
        apply Finset.prod_congr rfl
        intro v hv
        apply M.pV_local v obs obs _ _ rfl (fun _ _ => rfl)
        intro u huv
        have hu : u ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hv, huv⟩
        simp [e, ext₁, hu]
      have hU : ∏ u : U, M.pU u (e.symm (p₁, p₂) u) =
          (∏ u ∈ U₁.attach, M.pU u.1 (p₁ u)) * (∏ u ∈ U₂.attach, M.pU u.1 (p₂ u)) := by
        rw [← hU_union, Finset.prod_union hU_disj]
        congr 1
        · rw [← Finset.prod_attach U₁]; apply Finset.prod_congr rfl; intro u _; simp [e, u.2]
        · rw [← Finset.prod_attach U₂]; apply Finset.prod_congr rfl; intro u _
          have hu : u.1 ∉ U₁ := (Finset.mem_sdiff.mp u.2).2; simp [e, hu]
      rw [hV₁, hU, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsumU₂ : ∑ p₂ : (∀ u : ↥U₂, M.DomU u.1), ∏ u : ↥U₂, M.pU u.1 (p₂ u) = 1 := by
      rw [← Fintype.prod_sum (fun (u : ↥U₂) x => M.pU u.1 x)]
      simp [M.pU_sum_one]
    rw [show (∑ p₂ : (∀ u : ↥U₂, M.DomU u.1), ∏ u ∈ U₂.attach, M.pU u.1 (p₂ u)) = 1 from hsumU₂]
    ring
  have hQ₂ : M.Q S₂ obs =
      ∑ p₂ : (∀ u : ↥U₂, M.DomU u.1),
        (∏ v ∈ S₂, M.pV v obs (ext₂ p₂)) * (∏ u ∈ U₂.attach, M.pU u.1 (p₂ u)) := by
    unfold Q
    rw [Fintype.sum_equiv e _ (fun p => (∏ v ∈ S₂, M.pV v obs (e.symm p)) *
        (∏ u : U, M.pU u (e.symm p u))) (fun lat => by simp)]
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro p₂ _
    have hterm : ∀ p₁ : (∀ u : ↥U₁, M.DomU u.1),
        (∏ v ∈ S₂, M.pV v obs (e.symm (p₁, p₂))) * (∏ u : U, M.pU u (e.symm (p₁, p₂) u)) =
        (∏ u ∈ U₁.attach, M.pU u.1 (p₁ u)) *
        ((∏ v ∈ S₂, M.pV v obs (ext₂ p₂)) * (∏ u ∈ U₂.attach, M.pU u.1 (p₂ u))) := by
      intro p₁
      have hV₂ : ∏ v ∈ S₂, M.pV v obs (e.symm (p₁, p₂)) = ∏ v ∈ S₂, M.pV v obs (ext₂ p₂) := by
        apply Finset.prod_congr rfl
        intro v hv
        apply M.pV_local v obs obs _ _ rfl (fun _ _ => rfl)
        intro u huv
        have hu : u ∉ U₁ := fun hu1 => hno u ⟨(Finset.mem_filter.mp hu1).2, ⟨v, hv, huv⟩⟩
        simp [e, ext₂, hu]
      have hU : ∏ u : U, M.pU u (e.symm (p₁, p₂) u) =
          (∏ u ∈ U₁.attach, M.pU u.1 (p₁ u)) * (∏ u ∈ U₂.attach, M.pU u.1 (p₂ u)) := by
        rw [← hU_union, Finset.prod_union hU_disj]
        congr 1
        · rw [← Finset.prod_attach U₁]; apply Finset.prod_congr rfl; intro u _; simp [e, u.2]
        · rw [← Finset.prod_attach U₂]; apply Finset.prod_congr rfl; intro u _
          have hu : u.1 ∉ U₁ := (Finset.mem_sdiff.mp u.2).2; simp [e, hu]
      rw [hV₂, hU]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    have hsumU₁ : ∑ p₁ : (∀ u : ↥U₁, M.DomU u.1), ∏ u : ↥U₁, M.pU u.1 (p₁ u) = 1 := by
      rw [← Fintype.prod_sum (fun (u : ↥U₁) x => M.pU u.1 x)]
      simp [M.pU_sum_one]
    rw [show (∑ p₁ : (∀ u : ↥U₁, M.DomU u.1), ∏ u ∈ U₁.attach, M.pU u.1 (p₁ u)) = 1 from hsumU₁]
    ring
  rw [hQ₁, hQ₂, Finset.sum_mul_sum]
  unfold Q
  rw [Fintype.sum_equiv e _ (fun p => (∏ v ∈ S₁ ∪ S₂, M.pV v obs (e.symm p)) *
      (∏ u : U, M.pU u (e.symm p u))) (fun lat => by simp)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p₁ _
  apply Finset.sum_congr rfl
  intro p₂ _
  exact hprod_S (p₁, p₂)

/-- **Theorem 2(i) (Tian & Pearl 2003; Huang & Valtorta 2008)**:
    `Q[S]` factorizes as the product of `Q[C]` over the c-components `C ∈ ccomps(S)`. -/
theorem Q_factorize_ccomps (M : CausalModel G D) (S : Finset V) (obs : ObsAssign D) :
    M.Q S obs = ∏ C ∈ G.ccomps S, M.Q C obs := by
  have hgen : ∀ (ℱ : Finset (Finset V)), ℱ ⊆ G.ccomps S →
      M.Q (ℱ.biUnion id) obs = ∏ C ∈ ℱ, M.Q C obs := by
    intro ℱ hℱ
    induction ℱ using Finset.induction_on with
    | empty =>
      simp [M.Q_empty]
    | @insert C ℱ' hC ih =>
      have hC_in : C ∈ G.ccomps S := hℱ (Finset.mem_insert_self C ℱ')
      have hℱ'_sub : ℱ' ⊆ G.ccomps S := Finset.Subset.trans (Finset.subset_insert C ℱ') hℱ
      rw [Finset.biUnion_insert, id_eq, Finset.prod_insert hC, ← ih hℱ'_sub]
      apply M.Q_union_of_no_cross_confounder
      · rw [Finset.disjoint_right]
        intro x hx hxC
        simp only [Finset.mem_biUnion, id_eq] at hx
        rcases hx with ⟨C', hC'ℱ, hxC'⟩
        have hne : C ≠ C' := fun h => hC (h ▸ hC'ℱ)
        exact Finset.disjoint_left.mp (G.ccomps_pairwiseDisjoint S hC_in (hℱ'_sub hC'ℱ) hne) hxC hxC'
      · intro u ⟨⟨a, haC, hua⟩, ⟨b, hbU, hub⟩⟩
        simp only [Finset.mem_biUnion, id_eq] at hbU
        rcases hbU with ⟨C', hC'ℱ, hbC'⟩
        have hne : C ≠ C' := fun h => hC (h ▸ hC'ℱ)
        have hbS : b ∈ S := G.ccomps_subset (hℱ'_sub hC'ℱ) hbC'
        have hbnotC : b ∉ C := fun hbC =>
          Finset.disjoint_left.mp (G.ccomps_pairwiseDisjoint S hC_in (hℱ'_sub hC'ℱ) hne) hbC hbC'
        have hab : a ≠ b := fun h => hbnotC (h ▸ haC)
        have hconn : (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a) := by
          rcases hua with h1 | h1 <;> rcases hub with h2 | h2
          · exact absurd (h1.symm.trans h2) hab
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact absurd (h1.symm.trans h2) hab
        exact G.ccomp_no_cross_confounder hC_in haC (Finset.mem_sdiff.mpr ⟨hbS, hbnotC⟩) hconn
  conv_lhs => rw [← G.ccomps_biUnion S]
  exact hgen (G.ccomps S) Finset.Subset.rfl

/-! ### 4. Tian's Inverse Formula (Theorem 2(ii) / Proposition 2) -/

/-- Prefix of a list `L` as a `Finset`. -/
def listPrefix (L : List V) (k : ℕ) : Finset V :=
  (L.take k).toFinset

lemma listPrefix_zero (L : List V) : listPrefix L 0 = ∅ := by
  simp [listPrefix]

lemma listPrefix_length (L : List V) : listPrefix L L.length = L.toFinset := by
  simp [listPrefix]

lemma listPrefix_succ {L : List V} {k : ℕ} (hk : k < L.length) :
    listPrefix L (k + 1) = insert L[k] (listPrefix L k) := by
  ext x
  simp only [listPrefix, List.take_succ_eq_append_getElem hk, List.mem_toFinset,
    List.mem_append, List.mem_singleton, Finset.mem_insert, or_comm]

lemma listPrefix_isAncestralIn {S : Finset V} {L : List V}
    (hmem : ∀ v, v ∈ L ↔ v ∈ S)
    (hord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), G.dir L[i] L[j] → i < j)
    (k : ℕ) :
    G.IsAncestralIn (listPrefix L k) S := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (hmem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · intro x hxS y hy hdir
    rw [listPrefix, List.mem_toFinset] at hy ⊢
    rcases List.mem_iff_getElem.mp ((hmem x).mpr hxS) with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hy with ⟨j, hj, hy_eq⟩
    have hj_lt : j < L.length := by
      simp only [List.length_take] at hj; omega
    have hLjy : L[j] = y := by
      have : (L.take k)[j] = L[j] := List.getElem_take
      rw [← this, hy_eq]
    rw [← hLjy] at hdir
    have hij : i < j := hord i j hi hj_lt hdir
    have hi_take : i < (L.take k).length := lt_trans hij hj
    rw [List.mem_iff_getElem]
    exact ⟨i, hi_take, List.getElem_take⟩

/-- **Tian's Inverse Formula (Theorem 2(ii) of Huang & Valtorta 2008)**:
    Under positivity `M.IsPositive`, for any topological ordering `L` of `S` and any c-component
    `C ∈ ccomps(S)`, `Q[C]` equals the telescoping product
    `∏_{k : L[k] ∈ C} Q[L_{≤ k+1}] / Q[L_{≤ k}]`, where each `Q[L_{≤ k}] = ∑_{S \ L_{≤ k}} Q[S]`
    is determined solely by `Q[S]`. -/
theorem Q_ccomp_telescoping (M : CausalModel G D) (hpos : M.IsPositive)
    {S C : Finset V} (hC : C ∈ G.ccomps S)
    {L : List V} (_hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ S)
    (hord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), G.dir L[i] L[j] → i < j)
    (obs : ObsAssign D) :
    M.Q C obs =
      ∏ k ∈ (Finset.range L.length).filter (fun k => ∃ hk : k < L.length, L[k] ∈ C),
        M.Q (listPrefix L (k + 1)) obs / M.Q (listPrefix L k) obs := by
  -- For any k ≤ L.length, Q[listPrefix L k] = Q[C ∩ listPrefix L k] * Q[(S \ C) ∩ listPrefix L k]
  have hsplit_Q : ∀ k, M.Q (listPrefix L k) obs =
      M.Q (C ∩ listPrefix L k) obs * M.Q ((S \ C) ∩ listPrefix L k) obs := by
    intro k
    have hsub : listPrefix L k ⊆ S := (listPrefix_isAncestralIn (G := G) hmem hord k).1
    have hunion : (C ∩ listPrefix L k) ∪ ((S \ C) ∩ listPrefix L k) = listPrefix L k := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
      · intro hv
        by_cases hvC : v ∈ C
        · exact Or.inl ⟨hvC, hv⟩
        · exact Or.inr ⟨⟨hsub hv, hvC⟩, hv⟩
    conv_lhs => rw [← hunion]
    apply M.Q_union_of_no_cross_confounder
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).2 (Finset.mem_inter.mp hv1).1
    · intro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
      have haC : a ∈ C := (Finset.mem_inter.mp ha).1
      have hbSC : b ∈ S \ C := (Finset.mem_inter.mp hb).1
      have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hbSC).2 (h ▸ haC)
      have hconn : (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a) := by
        rcases hua with h1 | h1 <;> rcases hub with h2 | h2
        · exact absurd (h1.symm.trans h2) hab
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (h1.symm.trans h2) hab
      exact G.ccomp_no_cross_confounder hC haC hbSC hconn
  -- Prove by induction on m ≤ L.length that the partial product over k < m equals Q[C ∩ listPrefix L m]
  have hprefix_prod : ∀ m ≤ L.length,
      M.Q (C ∩ listPrefix L m) obs =
        ∏ k ∈ (Finset.range m).filter (fun k => ∃ hk : k < L.length, L[k] ∈ C),
          M.Q (listPrefix L (k + 1)) obs / M.Q (listPrefix L k) obs := by
    intro m hm
    induction m with
    | zero =>
      simp [listPrefix_zero, M.Q_empty]
    | succ m ih =>
      have hm_lt : m < L.length := Nat.lt_of_succ_le hm
      have ih' := ih (Nat.le_of_succ_le hm)
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hLmC : L[m] ∈ C
      · have hcond : ∃ hk : m < L.length, L[m] ∈ C := ⟨hm_lt, hLmC⟩
        rw [if_pos hcond, Finset.prod_insert (by simp)]
        rw [← ih']
        -- On step m, L[m] ∈ C, so (S \ C) ∩ listPrefix L (m+1) = (S \ C) ∩ listPrefix L m!
        have hother_eq : (S \ C) ∩ listPrefix L (m + 1) = (S \ C) ∩ listPrefix L m := by
          rw [listPrefix_succ hm_lt]
          ext v
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hvS, hvC⟩, rfl | hv⟩
            · exact absurd hLmC hvC
            · exact ⟨⟨hvS, hvC⟩, hv⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, Or.inr h2⟩
        rw [hsplit_Q (m + 1), hsplit_Q m, hother_eq]
        have hpos1 : M.Q (C ∩ listPrefix L m) obs ≠ 0 :=
          ne_of_gt (M.Q_pos_of_isPositive hpos _ obs)
        have hpos2 : M.Q ((S \ C) ∩ listPrefix L m) obs ≠ 0 :=
          ne_of_gt (M.Q_pos_of_isPositive hpos _ obs)
        field_simp [hpos1, hpos2]
      · have hcond : ¬ ∃ hk : m < L.length, L[m] ∈ C := by
          rintro ⟨_, h⟩; exact hLmC h
        rw [if_neg hcond, ← ih']
        congr 1
        rw [listPrefix_succ hm_lt]
        ext v
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hvC, rfl | hv⟩
          · exact absurd hvC hLmC
          · exact ⟨hvC, hv⟩
        · rintro ⟨hvC, hv⟩
          exact ⟨hvC, Or.inr hv⟩
  have hfinal := hprefix_prod L.length le_rfl
  have hCL : C ∩ listPrefix L L.length = C := by
    rw [listPrefix_length]
    ext v
    simp only [Finset.mem_inter, List.mem_toFinset, hmem]
    exact ⟨fun h => h.1, fun hv => ⟨hv, G.ccomps_subset hC hv⟩⟩
  rwa [hCL] at hfinal

/-- **Corollary (C-component Extraction under Positivity)**:
    If two positive models agree on `Q[S]`, then they agree on `Q[C]` for every c-component `C ∈ ccomps(S)`. -/
theorem Q_ccomp_eq_of_Q_eq {M₁ M₂ : CausalModel G D}
    (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    {S C : Finset V} (hC : C ∈ G.ccomps S)
    (heq : ∀ obs, M₁.Q S obs = M₂.Q S obs) :
    ∀ obs, M₁.Q C obs = M₂.Q C obs := by
  rcases G.exists_topo_list S with ⟨L, hnodup, hmem, hord⟩
  intro obs
  rw [M₁.Q_ccomp_telescoping hpos₁ hC hnodup hmem hord obs,
      M₂.Q_ccomp_telescoping hpos₂ hC hnodup hmem hord obs]
  apply Finset.prod_congr rfl
  intro k _
  have hpref : ∀ m, M₁.Q (listPrefix L m) obs = M₂.Q (listPrefix L m) obs := by
    intro m
    have hAnc := listPrefix_isAncestralIn (G := G) hmem hord m
    rw [← M₁.Q_marginal_ancestral hAnc obs, ← M₂.Q_marginal_ancestral hAnc obs]
    exact sumOver_congr (fun o _ => heq o)
  rw [hpref (k + 1), hpref k]

/-- **Ancestral-Subset Extraction**:
    If two models agree on `Q[C]`, then they agree on `Q[W]` for every ancestral subset `W` of `G[C]`. -/
theorem Q_ancestral_eq_of_Q_eq {M₁ M₂ : CausalModel G D}
    {W C : Finset V} (hAnc : G.IsAncestralIn W C)
    (heq : ∀ obs, M₁.Q C obs = M₂.Q C obs) :
    ∀ obs, M₁.Q W obs = M₂.Q W obs := by
  intro obs
  rw [← M₁.Q_marginal_ancestral hAnc obs, ← M₂.Q_marginal_ancestral hAnc obs]
  exact sumOver_congr (fun o _ => heq o)

end CausalModel

end Causality
