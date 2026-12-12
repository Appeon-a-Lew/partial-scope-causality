import Causality.HuangValtorta
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Generalized Q-Function `Q(X, Y) = P_Y(X)` with `X ∪ Y ⊆ V`: Identifiability & Completeness

This file formally investigates replacing the standard c-factor `Q[S] = P_{V \ S}(S)` with the
generalized partial-scope interventional distribution `Q(X, Y) = P_Y(X)` where `X ∪ Y ⊆ V` is
**not necessarily** the whole observed set `V` (so `W = V \ (X ∪ Y)` is marginalized out).

We establish SIX major machine-checked results:

1. **Exact Algebraic Laws of `Q(X, Y)`**:
   - `QXY_marginal`: arbitrary-subset marginalization `sumOver Z (QXY X Y) = QXY (X \ Z) Y` for ANY `Z ⊆ X`
     (strictly more permissive than `Q[S]`, which only permits marginalizing non-ancestors!).
   - `QXY_eq_Q_of_ancestral`: exact collapse `Q(X, Y) = Q[X]` whenever `X` is ancestral in `G[V \ Y]`.
   - `QXY_add_nonanc_intervention`: irrelevant intervention invariance `Q(X, Y) = Q(X, insert v Y)`
     for any `v ∉ Anc_{G[V \ Y]}(X)`.

2. **Breakdown and Recovery of C-Component Factorization**:
   - `not_QXY_factorize_in_GX`: explicit 3-node positive counterexample (`W → X₁, W → X₂`) showing that
     naive c-component factorization over `G[X]` FAILS for `Q(X, Y)`.
   - `QXY_factorize_projected`: **Generalized Projected C-Component Factorization Theorem** — when
     `D = Anc_{G[V \ Y]}(X)` partitions as `P₁ ⊔ P₂` with no bidirected edge crossing AND no directed
     edge leaving `(D \ X) ∩ P₁` into `P₂` or `(D \ X) ∩ P₂` into `P₁`, then
     `Q(X, Y) = Q(X ∩ P₁, V \ P₁) * Q(X ∩ P₂, V \ P₂)`.

3. **Failure of Ancestral Reduction (Prop 1 of Huang-Valtorta / Prop 3 of Kivva) for Partial-Scope Inputs**:
   - `ancestral_reduction_fails_2node`: on `W → Y` with `𝒟 = {({Y}, ∅)}`, `Q({Y}, ∅)` IS p-g-identifiable
     while `Q[Anc_G({Y})] = Q[{W, Y}]` is NOT.
   - `ancestral_reduction_fails_3node_all_observed`: on `A → B → C` with
     `𝒟 = {({A}, ∅), ({B}, ∅), ({C}, {B})}` (every variable observed in some experiment!),
     `P(C)` IS p-g-identifiable (`∑_B P(B) P_B(C)`) while `Q[Anc_G({C})] = Q[{A, B, C}]` is NOT!

4. **Domain-Size Phase Transition & Failure of Single-Source Decomposability (Theorem 1 of Kivva)**:
   On the 3-node semi-Markovian graph `G_phase` (`W → T → S`, `W ↔ S`) with partial-scope inputs
   `𝒟_phase = {({T, S}, ∅), ({W, T}, ∅), ({S}, {W})}` and single c-component target `Q[{S}] = P_T(S)`:
   - `phase_single_source_fails_each`: NONE of the 3 inputs individually identifies `Q[{S}]` (even on binary domains!).
   - `phase_binary_identifiable`: on **binary** domains (`Bool` for all variables), `Q[{S}]` **IS**
     identifiable from `𝒟_phase` over ALL positive models `𝕄⁺(G_phase)` (via the algebraic case-split:
     either `W ⊥ T` so `P_T(S) = P(S | T)` from `P(T, S)`, or the `2 × 2` matrix `P(T | W)` is invertible
     so `P_T(S)` is recovered from `P(W, T)` and `P_W(S)`!).
   - `phase_unrestricted_unidentifiable`: on **unrestricted** finite domains (`|W| = 2, |T| = 3, |S| = 2`),
     `Q[{S}]` is **NOT** identifiable from `𝒟_phase` over `𝕄⁺(G_phase)` (explicit positive `M₁, M₂`)!
   This proves a genuine **domain-size phase transition** that NEVER occurs in classical ID or standard gID!

5. **Partial-Scope Lifting of Kivva Completeness & Soundness Criterion**:
   - `not_QPGIdentifiable_of_full_not_QGIdentifiable`: whenever `Q[S]` is NOT g-identifiable from the
     full-scope relaxations `{Q[V \ Y_i] | (X_i, Y_i) ∈ 𝒟}`, `Q[S]` is ALSO NOT p-g-identifiable from `𝒟`.
   - `PGIdentifiable_of_ancestral_inputs`: whenever every `(X_i, Y_i) ∈ 𝒟` satisfies `IsAncestralIn X_i (V \ Y_i)`,
     each `Q(X_i, Y_i)` collapses to `Q[X_i]`, so `GID G (𝒟.image Prod.fst) Y X = true` is a sound
     (and, on queries reduced to ancestral targets, complete) criterion for `PGIdentifiable G 𝒟 X Y`.
-/

open scoped BigOperators

namespace Causality
namespace GeneralizedQ

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Exact Algebraic Laws of `Q(X, Y)` -/

/-- **Arbitrary-Subset Marginalization for `Q(X, Y)`**:
    Unlike `Q[S]` (which only allows marginalizing non-ancestors), `Q(X, Y)` allows summing out ANY
    subset `Z ⊆ X` (disjoint from `Y`), yielding `Q(X \ Z, Y)`. -/
theorem QXY_marginal {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {X Y Z : Finset V} (hZX : Z ⊆ X) (hXY : Disjoint X Y)
    (obs : ObsAssign D) :
    CausalModel.sumOver Z (M.QXY X Y) obs = M.QXY (X \ Z) Y obs := by
  induction Z using Finset.induction_on generalizing X obs with
  | empty =>
    rw [CausalModel.sumOver_empty, Finset.sdiff_empty]
  | @insert a s ha ih =>
    have haX : a ∈ X := hZX (Finset.mem_insert_self a s)
    have haY : a ∉ Y := Finset.disjoint_left.mp hXY haX
    have hsX : s ⊆ X.erase a := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hx), hZX (Finset.mem_insert_of_mem hx)⟩
    have hXY' : Disjoint (X.erase a) Y := Disjoint.mono_left (Finset.erase_subset a X) hXY
    rw [CausalModel.sumOver_insert ha]
    have hstep : ∀ o, (∑ val : D.Dom a, M.QXY X Y (Function.update o a val)) =
        M.QXY (X.erase a) Y o := fun o => M.sum_QXY_single haX haY o
    simp_rw [hstep]
    rw [ih hsX hXY' obs]
    congr 1
    ext v; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto

/-- **Exact Collapse to Standard `Q[X]`**:
    Whenever `X` is ancestral in `G[V \ Y]` (and disjoint from `Y`), `Q(X, Y)` equals `Q[X]` identically! -/
theorem QXY_eq_Q_of_ancestral {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {X Y : Finset V} (hXY : Disjoint X Y)
    (hAnc : G.IsAncestralIn X (Finset.univ \ Y)) (obs : ObsAssign D) :
    M.QXY X Y obs = M.Q X obs := by
  rw [M.QXY_eq_sumOver_anc hXY obs, G.ancIn_eq_self_of_isAncestralIn hAnc,
    Finset.sdiff_self, CausalModel.sumOver_empty]

/-- **Irrelevant Intervention Invariance**:
    If `v ∉ Anc_{G[V \ Y]}(X)` (and `v ∉ X`), then intervening on `v` does not change `Q(X, Y)`:
    `Q(X, Y) = Q(X, insert v Y)`. -/
theorem QXY_add_nonanc_intervention {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {X Y : Finset V} {v : V}
    (hXY : Disjoint X Y) (hv_not_anc : v ∉ G.ancIn (Finset.univ \ Y) X)
    (obs : ObsAssign D) :
    M.QXY X Y obs = M.QXY X (insert v Y) obs := by
  have hvX : v ∉ X := by
    intro hvX
    have hXsub : X ⊆ Finset.univ \ Y := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩
    exact hv_not_anc (G.subset_ancIn hXsub hvX)
  have hXY' : Disjoint X (insert v Y) := by
    rw [Finset.disjoint_insert_right]; exact ⟨hvX, hXY⟩
  rw [M.QXY_eq_sumOver_anc hXY obs, M.QXY_eq_sumOver_anc hXY' obs]
  have hanc_eq : G.ancIn (Finset.univ \ insert v Y) X = G.ancIn (Finset.univ \ Y) X := by
    ext x
    rw [G.mem_ancIn_iff, G.mem_ancIn_iff]
    constructor
    · rintro ⟨y, hy, hxS, hp⟩
      have hsub : Finset.univ \ insert v Y ⊆ Finset.univ \ Y :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert v Y)
      exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hsub (Finset.mem_inter.mp hy).2⟩,
        hsub hxS, Relation.ReflTransGen.mono (fun _ _ h => G.dirIn_mono hsub h) x y hp⟩
    · rintro ⟨y, hy, hxS, hp⟩
      have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y)) a b →
          b ∈ G.ancIn (Finset.univ \ Y) X →
          a ∈ Finset.univ \ insert v Y ∧ b ∈ Finset.univ \ insert v Y ∧
          Relation.ReflTransGen (G.dirIn (Finset.univ \ insert v Y)) a b := by
        intro a b hpath hb_anc
        refine Relation.ReflTransGen.head_induction_on hpath ?_ ?_
        · have hne : b ≠ v := fun h => hv_not_anc (h ▸ hb_anc)
          have hb_in : b ∈ Finset.univ \ insert v Y := by
            have hbY := (Finset.mem_sdiff.mp (G.ancIn_subset _ _ hb_anc)).2
            simp [hne, hbY]
          exact ⟨hb_in, hb_in, Relation.ReflTransGen.refl⟩
        · intro p q hpq hqb ih
          have hq_anc : q ∈ G.ancIn (Finset.univ \ Y) X := by
            rcases G.mem_ancIn_iff.mp hb_anc with ⟨y', hy', _, hby'⟩
            exact G.mem_ancIn_iff.mpr ⟨y', hy', hpq.2.1, hqb.trans hby'⟩
          have hp_anc : p ∈ G.ancIn (Finset.univ \ Y) X := G.ancIn_closed hpq.1 hq_anc hpq.2.2
          have hp_ne : p ≠ v := fun h => hv_not_anc (h ▸ hp_anc)
          have hp_in : p ∈ Finset.univ \ insert v Y := by
            simp [hp_ne, (Finset.mem_sdiff.mp hpq.1).2]
          rcases ih with ⟨hq_in, hb_in, hq_path⟩
          exact ⟨hp_in, hb_in, Relation.ReflTransGen.head ⟨hp_in, hq_in, hpq.2.2⟩ hq_path⟩
      have hy_anc : y ∈ G.ancIn (Finset.univ \ Y) X := G.inter_subset_ancIn _ _ hy
      rcases hlift x y hp hy_anc with ⟨hx_in, hy_in, hpath'⟩
      exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hy_in⟩, hx_in, hpath'⟩
  rw [hanc_eq]

/-! ### Part 2: Breakdown of Naive `G[X]` Factorization & Generalized Projected Factorization -/

/-- 3-node Markovian fork `W → X₁`, `W → X₂` (`0 = W, 1 = X₁, 2 = X₂`, no bidirected edges). -/
def forkGraph : SemiMarkovianGraph (Fin 3) Empty where
  dir x y := x = 0 ∧ (y = 1 ∨ y = 2)
  decDir x y := inferInstanceAs (Decidable (x = 0 ∧ (y = 1 ∨ y = 2)))
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => x = 0 ∧ (y = 1 ∨ y = 2)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl | rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl | rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

abbrev binDom3 : ObsDomain (Fin 3) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨false⟩

/-- **Failure of Naive C-Component Factorization for `Q(X, Y)`**:
    In the Markovian fork `W → X₁, W → X₂`, `{X₁}` and `{X₂}` are separate c-components of `G[{X₁, X₂}]`,
    yet `Q({X₁, X₂}, ∅) ≠ Q({X₁}, ∅) * Q({X₂}, ∅)` in a strictly positive model! -/
theorem not_QXY_factorize_in_GX :
    forkGraph.ccomps ({1, 2} : Finset (Fin 3)) = {{1}, {2}} ∧
    ∃ (M : CausalModel forkGraph binDom3) (obs : ObsAssign binDom3),
      M.IsPositive ∧
      M.QXY ({1, 2} : Finset (Fin 3)) ∅ obs ≠
        M.QXY ({1} : Finset (Fin 3)) ∅ obs * M.QXY ({2} : Finset (Fin 3)) ∅ obs := by
  refine ⟨by decide, ?_⟩
  let M : CausalModel forkGraph binDom3 :=
    { DomU := fun _ => Unit
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => ⟨()⟩
      pU := fun _ _ => 1
      pU_nonneg := fun _ _ => by norm_num
      pU_sum_one := fun _ => by simp
      pV := fun v obs _ =>
        match v with
        | ⟨0, _⟩ => 1 / 2
        | ⟨1, _⟩ => if obs 1 = obs 0 then (3 : ℝ) / 4 else 1 / 4
        | ⟨2, _⟩ => if obs 2 = obs 0 then (3 : ℝ) / 4 else 1 / 4
      pV_nonneg := fun v obs _ => by fin_cases v <;> dsimp only <;> (try split_ifs) <;> norm_num
      pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
        fin_cases v
        · rfl
        · have hv' : o₁ 1 = o₂ 1 := hv
          have h0 := hdir 0 (by simp [forkGraph]); dsimp only; rw [hv', h0]
        · have hv' : o₁ 2 = o₂ 2 := hv
          have h0 := hdir 0 (by simp [forkGraph]); dsimp only; rw [hv', h0]
      pV_sum_one := fun v obs _ => by
        fin_cases v
        · simp only [Fintype.sum_bool]; norm_num
        · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
          simp only [Fintype.sum_bool, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
          cases obs 0 <;> norm_num
        · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
          simp only [Fintype.sum_bool, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]
          cases obs 0 <;> norm_num }
  let obs₀ : ObsAssign binDom3 := fun _ => false
  refine ⟨M, obs₀, ?_, ?_⟩
  · intro obs
    unfold CausalModel.Pobs CausalModel.Q
    apply Finset.sum_pos
    · intro lat _
      apply mul_pos
      · apply Finset.prod_pos; intro v _
        fin_cases v <;> dsimp only [M] <;> (try split_ifs) <;> norm_num
      · exact Finset.prod_pos (fun _ _ => by norm_num)
    · exact Finset.univ_nonempty
  · -- Compute M.QXY {1, 2} ∅ obs₀ = 5/16, while M.QXY {1} ∅ obs₀ = 1/2 and M.QXY {2} ∅ obs₀ = 1/2!
    have hQ : ∀ o : ObsAssign binDom3,
        M.Q Finset.univ o = M.pV 0 o (fun _ => ()) * M.pV 1 o (fun _ => ()) * M.pV 2 o (fun _ => ()) := by
      intro o
      unfold CausalModel.Q
      rw [Finset.sum_eq_single (fun _ => ())
        (fun f _ hf => absurd (funext fun u => u.elim) hf)
        (fun h => absurd (Finset.mem_univ _) h), Fin.prod_univ_three]
      simp [M]
    have h12 : M.QXY ({1, 2} : Finset (Fin 3)) ∅ obs₀ = 5 / 16 := by
      rw [M.QXY_eq_sumOver]
      have hset : Finset.univ \ (({1, 2} : Finset (Fin 3)) ∪ ∅) = insert 0 ∅ := by decide
      rw [Finset.sdiff_empty, hset, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
      simp only [Fintype.sum_bool, hQ, M, obs₀, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      norm_num
    have h1 : M.QXY ({1} : Finset (Fin 3)) ∅ obs₀ = 1 / 2 := by
      have h2 := M.sum_QXY_single (X := ∅) (Y := ({1, 2} : Finset (Fin 3))) (y₁ := 2)
        (by decide) (by simp) obs₀
      have her : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
      rw [her] at h2
      rw [← h2, Fintype.sum_bool]
      have hcalc : ∀ b : Bool, M.QXY ({1, 2} : Finset (Fin 3)) ∅ (Function.update obs₀ 2 b) =
          if b = false then 5 / 16 else 3 / 16 := by
        intro b
        rw [M.QXY_eq_sumOver]
        have hset : Finset.univ \ (({1, 2} : Finset (Fin 3)) ∪ ∅) = insert 0 ∅ := by decide
        rw [Finset.sdiff_empty, hset, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
        simp only [Fintype.sum_bool, hQ, M, obs₀, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        cases b <;> norm_num
      rw [hcalc false, hcalc true]; norm_num
    have h2 : M.QXY ({2} : Finset (Fin 3)) ∅ obs₀ = 1 / 2 := by
      have h2' := M.sum_QXY_single (X := ∅) (Y := ({1, 2} : Finset (Fin 3))) (y₁ := 1)
        (by decide) (by simp) obs₀
      have her : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
      rw [her] at h2'
      rw [← h2', Fintype.sum_bool]
      have hcalc : ∀ b : Bool, M.QXY ({1, 2} : Finset (Fin 3)) ∅ (Function.update obs₀ 1 b) =
          if b = false then 5 / 16 else 3 / 16 := by
        intro b
        rw [M.QXY_eq_sumOver]
        have hset : Finset.univ \ (({1, 2} : Finset (Fin 3)) ∪ ∅) = insert 0 ∅ := by decide
        rw [Finset.sdiff_empty, hset, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
        simp only [Fintype.sum_bool, hQ, M, obs₀, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        cases b <;> norm_num
      rw [hcalc false, hcalc true]; norm_num
    rw [h12, h1, h2]; norm_num

/-- **Generalized Projected C-Component Factorization Theorem for `Q(X, Y)`**:
    Let `D = Anc_{G[V \ Y]}(X)` and `W = D \ X` (the marginalized ancestral variables).
    If `D = P₁ ∪ P₂` is a disjoint partition such that:
    1. No unobserved confounder connects `P₁` and `P₂`, AND
    2. No marginalized node in `W ∩ P₁` has a directed child in `P₂`, and no marginalized node
       in `W ∩ P₂` has a directed child in `P₁`,
    then `Q(X, Y)` factorizes cleanly into projected partial-scope factors:
      `Q(X, Y) = Q(X ∩ P₁, V \ P₁) * Q(X ∩ P₂, V \ P₂)`. -/
theorem QXY_factorize_projected {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) {X Y P₁ P₂ : Finset V}
    (hXY : Disjoint X Y)
    (hP_disj : Disjoint P₁ P₂)
    (hP_union : P₁ ∪ P₂ = G.ancIn (Finset.univ \ Y) X)
    (hno_bi : ∀ u : U, ¬ ((∃ a ∈ P₁, G.uHasChild u a) ∧ (∃ b ∈ P₂, G.uHasChild u b)))
    (hno_dir12 : ∀ w ∈ P₁ \ X, ∀ v ∈ P₂, ¬ G.dir w v)
    (hno_dir21 : ∀ w ∈ P₂ \ X, ∀ v ∈ P₁, ¬ G.dir w v)
    (obs : ObsAssign Dom) :
    M.QXY X Y obs = M.QXY (X ∩ P₁) (Finset.univ \ P₁) obs * M.QXY (X ∩ P₂) (Finset.univ \ P₂) obs := by
  let D := G.ancIn (Finset.univ \ Y) X
  let W₁ := P₁ \ X
  let W₂ := P₂ \ X
  have hW_disj : Disjoint W₁ W₂ := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hP_disj
  have hW_union : W₁ ∪ W₂ = D \ X := by
    dsimp only [D]; rw [← hP_union]; ext v; simp [W₁, W₂, Finset.mem_union, Finset.mem_sdiff]; tauto
  -- First, relate QXY (X ∩ P_i) (univ \ P_i) to sumOver W_i (M.Q P_i)!
  have hQXY_Pi : ∀ (P : Finset V),
      M.QXY (X ∩ P) (Finset.univ \ P) obs = CausalModel.sumOver (P \ X) (M.Q P) obs := by
    intro P
    rw [M.QXY_eq_sumOver]
    have h1 : Finset.univ \ (Finset.univ \ P) = P := by ext v; simp
    have h2 : Finset.univ \ ((X ∩ P) ∪ (Finset.univ \ P)) = P \ X := by
      ext v; simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    rw [h1, h2]
  rw [hQXY_Pi P₁, hQXY_Pi P₂, M.QXY_eq_sumOver_anc hXY obs, ← hW_union, ← hP_union]
  -- Factor M.Q (P₁ ∪ P₂) o = M.Q P₁ o * M.Q P₂ o for every o!
  have hQ_split : ∀ o, M.Q (P₁ ∪ P₂) o = M.Q P₁ o * M.Q P₂ o :=
    fun o => M.Q_union_of_no_cross_confounder hP_disj hno_bi o
  -- Notice M.Q P₁ o does NOT depend on coordinates in W₂ (because W₂ ∩ P₁ = ∅ and no w ∈ W₂ has dir to P₁!)
  have hQ1_indep : ∀ {o₁ o₂ : ObsAssign Dom}, AgreeOn (Finset.univ \ W₂) o₁ o₂ → M.Q P₁ o₁ = M.Q P₁ o₂ := by
    intro o₁ o₂ hag
    apply M.Q_depends_on_set_and_pa P₁
    · intro v hv
      apply hag v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, W₂]
      intro hvW2
      exact Finset.disjoint_left.mp hP_disj hv hvW2.1
    · intro v hv w hw
      apply hag w
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hwW2
      exact hno_dir21 w hwW2 v hv hw
  have hQ2_indep : ∀ {o₁ o₂ : ObsAssign Dom}, AgreeOn (Finset.univ \ W₁) o₁ o₂ → M.Q P₂ o₁ = M.Q P₂ o₂ := by
    intro o₁ o₂ hag
    apply M.Q_depends_on_set_and_pa P₂
    · intro v hv
      apply hag v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, W₁]
      intro hvW1
      exact Finset.disjoint_right.mp hP_disj hv hvW1.1
    · intro v hv w hw
      apply hag w
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hwW1
      exact hno_dir12 w hwW1 v hv hw
  -- General sumOver product-factorization lemma for disjoint W₁, W₂!
  have hprod_sum :
      CausalModel.sumOver (W₁ ∪ W₂) (fun o => M.Q P₁ o * M.Q P₂ o) obs =
      CausalModel.sumOver W₁ (M.Q P₁) obs * CausalModel.sumOver W₂ (M.Q P₂) obs := by
    unfold CausalModel.sumOver
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    -- Bijection (o₁, o₂) ↦ fun v => if v ∈ W₁ then o₁ v else if v ∈ W₂ then o₂ v else obs v
    let combine (o₁ o₂ : ObsAssign Dom) : ObsAssign Dom := fun v =>
      if v ∈ W₁ then o₁ v else if v ∈ W₂ then o₂ v else obs v
    refine Finset.sum_bij (fun p _ => combine p.1 p.2) ?_ ?_ ?_ ?_
    · intro ⟨o₁, o₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        AgreeOn, Finset.mem_sdiff, Finset.mem_union, not_or] at hp ⊢
      intro v ⟨h1, h2⟩
      simp [combine, h1, h2]
    · intro ⟨o₁, o₂⟩ hp₁ ⟨o₁', o₂'⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        AgreeOn, Finset.mem_sdiff] at hp₁ hp₂
      have ho₁ : o₁ = o₁' := by
        funext v
        by_cases hv : v ∈ W₁
        · have := congr_fun heq v; simpa [combine, hv] using this
        · rw [hp₁.1 v hv, hp₂.1 v hv]
      have ho₂ : o₂ = o₂' := by
        funext v
        by_cases hv : v ∈ W₂
        · have hnot1 : v ∉ W₁ := Finset.disjoint_right.mp hW_disj hv
          have := congr_fun heq v; simpa [combine, hnot1, hv] using this
        · rw [hp₁.2 v hv, hp₂.2 v hv]
      exact Prod.ext ho₁ ho₂
    · intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff,
        Finset.mem_union, not_or] at ho
      let o₁ : ObsAssign Dom := fun v => if v ∈ W₁ then o v else obs v
      let o₂ : ObsAssign Dom := fun v => if v ∈ W₂ then o v else obs v
      refine ⟨(o₁, o₂), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          AgreeOn, Finset.mem_sdiff]
        exact ⟨fun v hv => by simp [o₁, hv], fun v hv => by simp [o₂, hv]⟩
      · funext v
        by_cases h1 : v ∈ W₁
        · simp [combine, o₁, h1]
        · by_cases h2 : v ∈ W₂
          · simp [combine, o₂, h1, h2]
          · simp [combine, h1, h2, ho v ⟨h1, h2⟩]
    · intro ⟨o₁, o₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        AgreeOn, Finset.mem_sdiff] at hp
      have h1 : M.Q P₁ o₁ = M.Q P₁ (combine o₁ o₂) := by
        apply hQ1_indep
        intro v hv
        have hv2 : v ∉ W₂ := (Finset.mem_sdiff.mp hv).2
        by_cases hv1 : v ∈ W₁
        · simp [combine, hv1]
        · simp [combine, hv1, hv2, hp.1 v hv1]
      have h2 : M.Q P₂ o₂ = M.Q P₂ (combine o₁ o₂) := by
        apply hQ2_indep
        intro v hv
        have hv1 : v ∉ W₁ := (Finset.mem_sdiff.mp hv).2
        by_cases hv2 : v ∈ W₂
        · simp [combine, hv1, hv2]
        · simp [combine, hv1, hv2, hp.2 v hv2]
      rw [h1, h2]
  rw [CausalModel.sumOver_congr (fun o _ => hQ_split o)]
  exact hprod_sum

/-! ### Part 3: Failure of Ancestral Reduction (Prop 1 of HV / Prop 3 of Kivva) for Partial-Scope Inputs -/

/-- 2-node Markovian DAG `W → Y` (`0 = W, 1 = Y`, no bidirected edges). -/
def chain2Graph : SemiMarkovianGraph (Fin 2) Empty where
  dir x y := x = 0 ∧ y = 1
  decDir x y := inferInstanceAs (Decidable (x = 0 ∧ y = 1))
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 2, Relation.TransGen (fun x y : Fin 2 => x = 0 ∧ y = 1) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩; decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩; omega
    exact lt_irrefl v.val (hlt v v h)

abbrev binDom2 : ObsDomain (Fin 2) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨false⟩

/-- **Theorem (Failure of Ancestral Reduction — 2-node DAG `W → Y`)**:
    Given partial-scope input `𝒟 = {Q({Y}, ∅) = P(Y)}`:
    1. `Q({Y}, ∅) = P(Y)` IS p-g-identifiable from `(𝒟, chain2Graph)`,
    2. `Anc_{chain2Graph}({Y}) = {W, Y}`,
    3. YET `Q[{W, Y}] = Q({W, Y}, ∅)` is NOT p-g-identifiable from `(𝒟, chain2Graph)`! -/
theorem ancestral_reduction_fails_2node :
    chain2Graph.ancIn (Finset.univ \ ∅) ({1} : Finset (Fin 2)) = {0, 1} ∧
    PGIdentifiable chain2Graph {({1}, ∅)} ({1} : Finset (Fin 2)) ∅ ∧
    ¬ PGIdentifiable chain2Graph {({1}, ∅)} ({0, 1} : Finset (Fin 2)) ∅ := by
  refine ⟨by decide, ?_, ?_⟩
  · -- Trivially identifiable because ({1}, ∅) ∈ 𝒟!
    intro D M₁ M₂ _ _ heq obs
    exact heq ({1}, ∅) (Finset.mem_singleton_self _) obs
  · -- Construct two positive binary models with identical P(Y) = 1/2 but different P(W = 0) = 1/3 vs 2/3!
    intro hid
    let mkM (p0 : ℝ) (hp : 0 < p0 ∧ p0 < 1) : CausalModel chain2Graph binDom2 :=
      { DomU := fun _ => Unit, finU := fun _ => inferInstance, decU := fun _ => inferInstance, nonemptyU := fun _ => ⟨()⟩
        pU := fun _ _ => 1, pU_nonneg := fun _ _ => by norm_num, pU_sum_one := fun _ => by simp
        pV := fun v obs _ =>
          match v with
          | ⟨0, _⟩ => if obs 0 = false then p0 else 1 - p0
          | ⟨1, _⟩ => 1 / 2
        pV_nonneg := fun v obs _ => by fin_cases v <;> dsimp only <;> (try split_ifs) <;> linarith
        pV_local := fun v o₁ o₂ _ _ hv _ _ => by
          fin_cases v
          · have hv' : o₁ 0 = o₂ 0 := hv; dsimp only; rw [hv']
          · rfl
        pV_sum_one := fun v obs _ => by
          fin_cases v
          · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
            simp only [Fintype.sum_bool, Function.update_self]; norm_num
          · simp only [Fintype.sum_bool]; norm_num }
    let M₁ := mkM (1 / 3) (by norm_num)
    let M₂ := mkM (2 / 3) (by norm_num)
    have hpos : ∀ p0 hp, (mkM p0 hp).IsPositive := by
      intro p0 hp obs
      unfold CausalModel.Pobs CausalModel.Q
      apply Finset.sum_pos
      · intro lat _
        apply mul_pos
        · apply Finset.prod_pos; intro v _
          fin_cases v <;> dsimp only [mkM] <;> (try split_ifs) <;> linarith
        · exact Finset.prod_pos (fun _ _ => by norm_num)
      · exact Finset.univ_nonempty
    have hQ : ∀ p0 hp (o : ObsAssign binDom2),
        (mkM p0 hp).Q Finset.univ o = (if o 0 = false then p0 else 1 - p0) * (1 / 2) := by
      intro p0 hp o
      unfold CausalModel.Q
      rw [Finset.sum_eq_single (fun _ => ())
        (fun f _ hf => absurd (funext fun u => u.elim) hf)
        (fun h => absurd (Finset.mem_univ _) h), Fin.prod_univ_two]
      simp [mkM]
    have hagree : ∀ p ∈ ({({1}, ∅)} : Finset (Finset (Fin 2) × Finset (Fin 2))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      rw [Finset.mem_singleton.mp hp]
      have hval : ∀ q hq, (mkM q hq).QXY ({1} : Finset (Fin 2)) ∅ obs = 1 / 2 := by
        intro q hq
        rw [(mkM q hq).QXY_eq_sumOver]
        have hset : Finset.univ \ (({1} : Finset (Fin 2)) ∪ ∅) = insert 0 ∅ := by decide
        rw [Finset.sdiff_empty, hset, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
        simp only [Fintype.sum_bool, hQ, Function.update_self, Bool.true_eq_false, ↓reduceIte]
        ring
      rw [hval (1 / 3) (by norm_num), hval (2 / 3) (by norm_num)]
    let obs₀ : ObsAssign binDom2 := fun _ => false
    have hdiff := hid binDom2 M₁ M₂ (hpos (1 / 3) (by norm_num)) (hpos (2 / 3) (by norm_num)) hagree obs₀
    have hfull : ∀ q hq, (mkM q hq).QXY ({0, 1} : Finset (Fin 2)) ∅ obs₀ = q * (1 / 2) := by
      intro q hq
      have h01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
      have he : (∅ : Finset (Fin 2)) = Finset.univ \ Finset.univ := by decide
      rw [h01, he, (mkM q hq).QXY_eq_Q_of_compl, hQ q hq]
      simp [obs₀]
    rw [hfull (1 / 3) (by norm_num), hfull (2 / 3) (by norm_num)] at hdiff
    norm_num at hdiff

/-- 3-node Markovian chain `A → B → C` (`0 = A, 1 = B, 2 = C`). -/
def chain3Graph : SemiMarkovianGraph (Fin 3) Empty where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- **Theorem (Failure of Ancestral Reduction even when EVERY variable is observed in some input)**:
    On `A → B → C` with `𝒟 = {({A}, ∅), ({B}, ∅), ({C}, {B})}`:
    1. `P(C) = ∑_B P(B) * P_B(C)` IS p-g-identifiable from `𝒟` (by combining two partial-scope inputs!),
    2. `Anc_{chain3Graph}({C}) = {A, B, C}`,
    3. YET `Q[{A, B, C}] = P(A, B, C)` is NOT p-g-identifiable from `𝒟`! -/
theorem ancestral_reduction_fails_3node_all_observed :
    chain3Graph.ancIn (Finset.univ \ ∅) ({2} : Finset (Fin 3)) = {0, 1, 2} ∧
    PGIdentifiable chain3Graph {({0}, ∅), ({1}, ∅), ({2}, {1})} ({2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiable chain3Graph {({0}, ∅), ({1}, ∅), ({2}, {1})} ({0, 1, 2} : Finset (Fin 3)) ∅ := by
  refine ⟨by decide, ?_, ?_⟩
  · -- Proof that P(C) = ∑_b P(B = b) * P_{B = b}(C) in every model!
    intro D M₁ M₂ _ _ heq obs
    have hformula : ∀ (M : CausalModel chain3Graph D),
        M.QXY ({2} : Finset (Fin 3)) ∅ obs =
        ∑ b : D.Dom 1, M.QXY ({1} : Finset (Fin 3)) ∅ (Function.update obs 1 b) *
                        M.QXY ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) (Function.update obs 1 b) := by
      intro M
      -- First write QXY {2} ∅ = ∑_b QXY {1, 2} ∅ (update obs 1 b)
      have hsum1 := M.sum_QXY_single (X := ∅) (Y := ({1, 2} : Finset (Fin 3))) (y₁ := 1)
        (by decide) (by simp) obs
      have her : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
      rw [her] at hsum1
      rw [← hsum1]
      apply Finset.sum_congr rfl
      intro b _
      -- Use QXY_factorize_projected with P₁ = {0, 1}, P₂ = {2} on X = {1, 2}, Y = ∅!
      have hfac := QXY_factorize_projected M (X := ({1, 2} : Finset (Fin 3))) (Y := ∅)
        (P₁ := ({0, 1} : Finset (Fin 3))) (P₂ := ({2} : Finset (Fin 3)))
        (by decide) (by decide) (by decide)
        (fun u => u.elim)
        (fun w hw v hv => by
          have hw0 : w = 0 := by fin_cases w <;> simp_all
          have hv2 : v = 2 := by fin_cases v <;> simp_all
          subst hw0; subst hv2; simp [chain3Graph])
        (fun w hw => by fin_cases w <;> simp_all)
        (Function.update obs 1 b)
      rw [hfac]
      congr 1
      · -- QXY ({1, 2} ∩ {0, 1}) (univ \ {0, 1}) = QXY {1} {2} = QXY {1} ∅ (irrelevant intervention 2!)
        have h1 : ({1, 2} : Finset (Fin 3)) ∩ {0, 1} = {1} := by decide
        have h2 : Finset.univ \ ({0, 1} : Finset (Fin 3)) = {2} := by decide
        rw [h1, h2]
        exact (QXY_add_nonanc_intervention M (X := {1}) (Y := ∅) (v := 2) (by decide) (by decide) _).symm
      · -- QXY ({1, 2} ∩ {2}) (univ \ {2}) = QXY {2} {0, 1} = QXY {2} {1} (irrelevant intervention 0!)
        have h1 : ({1, 2} : Finset (Fin 3)) ∩ {2} = {2} := by decide
        have h2 : Finset.univ \ ({2} : Finset (Fin 3)) = insert 0 {1} := by decide
        rw [h1, h2]
        exact (QXY_add_nonanc_intervention M (X := {2}) (Y := {1}) (v := 0) (by decide) (by decide) _).symm
    rw [hformula M₁, hformula M₂]
    apply Finset.sum_congr rfl
    intro b _
    rw [heq ({1}, ∅) (by simp) _, heq ({2}, {1}) (by simp) _]
  · -- Unidentifiability of P(A, B, C): two models with P(A)=1/2, P(B)=1/2, P(C|B)=1/2,
    -- differing in correlation between A and B (independent vs correlated)!
    intro hid
    let mkM (corr : ℝ) (hc : 0 < corr ∧ corr < 1) : CausalModel chain3Graph binDom3 :=
      { DomU := fun _ => Unit, finU := fun _ => inferInstance, decU := fun _ => inferInstance, nonemptyU := fun _ => ⟨()⟩
        pU := fun _ _ => 1, pU_nonneg := fun _ _ => by norm_num, pU_sum_one := fun _ => by simp
        pV := fun v obs _ =>
          match v with
          | ⟨0, _⟩ => 1 / 2
          | ⟨1, _⟩ => if obs 1 = obs 0 then corr else 1 - corr
          | ⟨2, _⟩ => 1 / 2
        pV_nonneg := fun v obs _ => by fin_cases v <;> dsimp only <;> (try split_ifs) <;> linarith
        pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
          fin_cases v
          · rfl
          · have hv' : o₁ 1 = o₂ 1 := hv
            have h0 := hdir 0 (by simp [chain3Graph]); dsimp only; rw [hv', h0]
          · rfl
        pV_sum_one := fun v obs _ => by
          fin_cases v
          · simp only [Fintype.sum_bool]; norm_num
          · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
            simp only [Fintype.sum_bool, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
            cases obs 0 <;> norm_num
          · simp only [Fintype.sum_bool]; norm_num }
    let M₁ := mkM (1 / 2) (by norm_num)
    let M₂ := mkM (3 / 4) (by norm_num)
    have hpos : ∀ q hq, (mkM q hq).IsPositive := by
      intro q hq obs
      unfold CausalModel.Pobs CausalModel.Q
      apply Finset.sum_pos
      · intro lat _
        apply mul_pos
        · apply Finset.prod_pos; intro v _
          fin_cases v <;> dsimp only [mkM] <;> (try split_ifs) <;> linarith
        · exact Finset.prod_pos (fun _ _ => by norm_num)
      · exact Finset.univ_nonempty
    have hQ : ∀ q hq (S : Finset (Fin 3)) (o : ObsAssign binDom3),
        (mkM q hq).Q S o = ∏ v ∈ S, (mkM q hq).pV v o (fun _ => ()) := by
      intro q hq S o
      unfold CausalModel.Q
      rw [Finset.sum_eq_single (fun _ => ())
        (fun f _ hf => absurd (funext fun u => u.elim) hf)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [mkM]
    have hagree : ∀ p ∈ ({({0}, ∅), ({1}, ∅), ({2}, {1})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · -- P(A) = 1/2 in both
        have hA : ∀ q hq, (mkM q hq).QXY ({0} : Finset (Fin 3)) ∅ obs = 1 / 2 := by
          intro q hq
          rw [QXY_eq_Q_of_ancestral (mkM q hq) (by decide) (by
            refine ⟨by decide, fun x _ y hy hdir => ?_⟩
            have hy0 : y = 0 := Finset.mem_singleton.mp hy
            subst hy0; fin_cases x <;> simp [chain3Graph] at hdir)]
          rw [hQ q hq]; simp [mkM]
        rw [hA (1 / 2) (by norm_num), hA (3 / 4) (by norm_num)]
      · -- P(B) = 1/2 in both
        have hB : ∀ q hq, (mkM q hq).QXY ({1} : Finset (Fin 3)) ∅ obs = 1 / 2 := by
          intro q hq
          rw [(mkM q hq).QXY_eq_sumOver_anc (by decide) obs]
          have hanc : chain3Graph.ancIn (Finset.univ \ ∅) ({1} : Finset (Fin 3)) = {0, 1} := by decide
          rw [hanc]
          have hsd : ({0, 1} : Finset (Fin 3)) \ {1} = insert 0 ∅ := by decide
          rw [hsd, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
          simp only [Fintype.sum_bool, hQ q hq, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
            mkM, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
          cases obs 1 <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;> ring
        rw [hB (1 / 2) (by norm_num), hB (3 / 4) (by norm_num)]
      · -- P_B(C) = 1/2 in both
        have hC : ∀ q hq, (mkM q hq).QXY ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) obs = 1 / 2 := by
          intro q hq
          rw [QXY_eq_Q_of_ancestral (mkM q hq) (by decide) (by
            refine ⟨by decide, fun x hx y hy hdir => ?_⟩
            have hy2 : y = 2 := Finset.mem_singleton.mp hy
            subst hy2; fin_cases x <;> simp [chain3Graph] at hdir hx)]
          rw [hQ q hq]; simp [mkM]
        rw [hC (1 / 2) (by norm_num), hC (3 / 4) (by norm_num)]
    let obs₀ : ObsAssign binDom3 := fun _ => false
    have hdiff := hid binDom3 M₁ M₂ (hpos (1 / 2) (by norm_num)) (hpos (3 / 4) (by norm_num)) hagree obs₀
    have hfull : ∀ q hq, (mkM q hq).QXY ({0, 1, 2} : Finset (Fin 3)) ∅ obs₀ = (1 / 2) * q * (1 / 2) := by
      intro q hq
      have h012 : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
      have he : (∅ : Finset (Fin 3)) = Finset.univ \ Finset.univ := by decide
      rw [h012, he, (mkM q hq).QXY_eq_Q_of_compl, hQ q hq, Fin.prod_univ_three]
      simp [mkM, obs₀]
    rw [hfull (1 / 2) (by norm_num), hfull (3 / 4) (by norm_num)] at hdiff
    norm_num at hdiff

/-! ### Part 4: Domain-Size Phase Transition & Failure of Single-Source Theorem 1 on Fixed Domains -/

/-- The 3-node phase-transition graph `G_phase`:
    `0 = W`, `1 = T`, `2 = S`; directed edges `W → T → S`; bidirected edge `W ↔ S` (`U = Unit`). -/
def phaseGraph : SemiMarkovianGraph (Fin 3) Unit where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
  uChild₁ _ := 0
  uChild₂ _ := 2
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- The 3 partial-scope inputs: `P(T, S)`, `P(W, T)`, and `P_W(S)`. -/
def phaseInputs : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  {({1, 2}, ∅), ({0, 1}, ∅), ({2}, {0})}

/-- Key structural equations in `phaseGraph` for ANY positive model `M` on ANY domain `D`:
    1. `P_W(S = s | do(W = w)) = ∑_t P(T = t | W = w) * Q[{S}](s | T = t)`
    2. `P(W = w, T = t) = P(W = w) * P(T = t | W = w)`
    3. `P(T = t, S = s) = ∑_w P(T = t | W = w) * Q[{W, S}](w, s | T = t)`
    In particular, if `P(T = t | W = w)` is constant in `w`, then `P(T = t, S = s) = P(T = t) * Q[{S}](s | T = t)`! -/
lemma phase_equations {D : ObsDomain (Fin 3)} (M : CausalModel phaseGraph D) (obs : ObsAssign D) :
    (M.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) obs =
      ∑ t : D.Dom 1, M.Q ({1} : Finset (Fin 3)) (Function.update obs 1 t) *
                      M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t)) ∧
    (M.QXY ({0, 1} : Finset (Fin 3)) ∅ obs =
      M.Q ({0} : Finset (Fin 3)) obs * M.Q ({1} : Finset (Fin 3)) obs) ∧
    (M.QXY ({1, 2} : Finset (Fin 3)) ∅ obs =
      ∑ w : D.Dom 0, M.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) *
                      M.Q ({0, 2} : Finset (Fin 3)) (Function.update obs 0 w)) ∧
    (∑ w : D.Dom 0, M.Q ({0, 2} : Finset (Fin 3)) (Function.update obs 0 w) =
      M.Q ({2} : Finset (Fin 3)) obs) := by
  have hQ01 : ∀ o, M.Q ({0, 1} : Finset (Fin 3)) o = M.Q ({0} : Finset (Fin 3)) o * M.Q ({1} : Finset (Fin 3)) o := by
    intro o
    have hu : ({0} : Finset (Fin 3)) ∪ {1} = {0, 1} := by decide
    rw [← hu]
    exact M.Q_union_of_no_cross_confounder (by decide)
      (fun _ ⟨_, b, hb, hub⟩ => by
        have hb1 : b = 1 := Finset.mem_singleton.mp hb
        subst hb1; simp [phaseGraph, SemiMarkovianGraph.uHasChild] at hub) o
  have hQ12 : ∀ o, M.Q ({1, 2} : Finset (Fin 3)) o = M.Q ({1} : Finset (Fin 3)) o * M.Q ({2} : Finset (Fin 3)) o := by
    intro o
    have hu : ({1} : Finset (Fin 3)) ∪ {2} = {1, 2} := by decide
    rw [← hu]
    exact M.Q_union_of_no_cross_confounder (by decide)
      (fun _ ⟨⟨a, ha, hua⟩, _⟩ => by
        have ha1 : a = 1 := Finset.mem_singleton.mp ha
        subst ha1; simp [phaseGraph, SemiMarkovianGraph.uHasChild] at hua) o
  have hQ012 : ∀ o, M.Q Finset.univ o = M.Q ({1} : Finset (Fin 3)) o * M.Q ({0, 2} : Finset (Fin 3)) o := by
    intro o
    have hu : ({1} : Finset (Fin 3)) ∪ {0, 2} = Finset.univ := by decide
    rw [← hu]
    exact M.Q_union_of_no_cross_confounder (by decide)
      (fun _ ⟨⟨a, ha, hua⟩, _⟩ => by
        have ha1 : a = 1 := Finset.mem_singleton.mp ha
        subst ha1; simp [phaseGraph, SemiMarkovianGraph.uHasChild] at hua) o
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- QXY {2} {0} = ∑_t Q[{1}] * Q[{2}]
    rw [M.QXY_eq_sumOver_anc (by decide) obs]
    have hanc : phaseGraph.ancIn (Finset.univ \ {0}) ({2} : Finset (Fin 3)) = {1, 2} := by decide
    rw [hanc]
    have hsd : ({1, 2} : Finset (Fin 3)) \ {2} = insert 1 ∅ := by decide
    rw [hsd, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro t _; exact hQ12 _
  · -- QXY {0, 1} ∅ = Q[{0}] * Q[{1}]
    rw [QXY_eq_Q_of_ancestral M (by decide) (by
      refine ⟨by decide, fun x _ y hy hdir => ?_⟩
      fin_cases x <;> fin_cases y <;> simp [phaseGraph] at hy hdir ⊢)]
    exact hQ01 obs
  · -- QXY {1, 2} ∅ = ∑_w Q[{1}] * Q[{0, 2}]
    rw [M.QXY_eq_sumOver]
    have hset : Finset.univ \ (({1, 2} : Finset (Fin 3)) ∪ ∅) = insert 0 ∅ := by decide
    rw [Finset.sdiff_empty, hset, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro w _; exact hQ012 _
  · -- ∑_w Q[{0, 2}] = Q[{2}] (because 0 is a sink in G[{0, 2}]!)
    have hsink := M.sum_Q_sink (C := ({0, 2} : Finset (Fin 3))) (w := 0) (by decide)
      (fun c hc => by fin_cases c <;> simp [phaseGraph] at hc ⊢) obs
    have her : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
    rwa [her] at hsink

/-- **Theorem (Binary-Domain Multi-Source Identifiability of a Single C-Component)**:
    On binary domains (`binDom3`), the single c-component `Q[{S}] = Q({2}, {0, 1})` IS identifiable
    from `phaseInputs = {P(T, S), P(W, T), P_W(S)}` over ALL positive models `𝕄⁺(phaseGraph)`!
    Proof uses a non-graphical algebraic case-split:
    - Case 1 (`P(T=0 | W=0) = P(T=0 | W=1)`): `T ⊥ U`, so `Q[{S}](s | t) = P(T=t, S=s) / P(T=t)`!
    - Case 2 (`P(T=0 | W=0) ≠ P(T=0 | W=1)`): the `2 × 2` matrix `P(T | W)` is invertible, uniquely
      recovering `Q[{S}]` from `P(W, T)` and `P_W(S)`! -/
theorem phase_binary_identifiable :
    PGIdentifiableOn phaseGraph binDom3 phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  intro M₁ M₂ hpos₁ hpos₂ heq obs
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
  -- First, from P(W, T), both M₁ and M₂ have the exact same P(W) = Q[{0}] and P(T | W) = Q[{1}]!
  have hQ0_eq : ∀ o, M₁.Q ({0} : Finset (Fin 3)) o = M₂.Q ({0} : Finset (Fin 3)) o := by
    intro o
    have hsum : ∀ (M : CausalModel phaseGraph binDom3),
        M.Q ({0} : Finset (Fin 3)) o =
        ∑ t : Bool, M.QXY ({0, 1} : Finset (Fin 3)) ∅ (Function.update o 1 t) := by
      intro M
      have hs := M.sum_QXY_single (X := ∅) (Y := ({0, 1} : Finset (Fin 3))) (y₁ := 1) (by decide) (by simp) o
      have her : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
      rw [her] at hs
      rw [hs, QXY_eq_Q_of_ancestral M (by decide) (by
        refine ⟨by decide, fun x _ y hy hdir => ?_⟩
        fin_cases x <;> fin_cases y <;> simp [phaseGraph] at hy hdir ⊢)]
    rw [hsum M₁, hsum M₂]
    apply Finset.sum_congr rfl; intro t _
    exact heq ({0, 1}, ∅) (by simp [phaseInputs]) _
  have hQ1_eq : ∀ o, M₁.Q ({1} : Finset (Fin 3)) o = M₂.Q ({1} : Finset (Fin 3)) o := by
    intro o
    have h1 := (phase_equations M₁ o).2.1
    have h2 := (phase_equations M₂ o).2.1
    have he := heq ({0, 1}, ∅) (by simp [phaseInputs]) o
    rw [h1, h2, hQ0_eq o] at he
    have hpos0 : M₂.Q ({0} : Finset (Fin 3)) o ≠ 0 := ne_of_gt (M₂.Q_pos_of_isPositive hpos₂ _ o)
    exact mul_left_cancel₀ hpos0 he
  -- Notice Q[{1}] only depends on (obs 0, obs 1), and Q[{2}] only depends on (obs 1, obs 2)!
  have hQ1_dep : ∀ (M : CausalModel phaseGraph binDom3) (o₁ o₂ : ObsAssign binDom3),
      o₁ 0 = o₂ 0 → o₁ 1 = o₂ 1 → M.Q ({1} : Finset (Fin 3)) o₁ = M.Q ({1} : Finset (Fin 3)) o₂ := by
    intro M o₁ o₂ h0 h1
    apply M.Q_depends_on_set_and_pa {1}
    · intro v hv; rw [Finset.mem_singleton.mp hv]; exact h1
    · intro v hv w hw
      rw [Finset.mem_singleton.mp hv] at hw
      have hw0 : w = 0 := by fin_cases w <;> simp [phaseGraph] at hw ⊢
      rw [hw0]; exact h0
  have hQ2_dep : ∀ (M : CausalModel phaseGraph binDom3) (o₁ o₂ : ObsAssign binDom3),
      o₁ 1 = o₂ 1 → o₁ 2 = o₂ 2 → M.Q ({2} : Finset (Fin 3)) o₁ = M.Q ({2} : Finset (Fin 3)) o₂ := by
    intro M o₁ o₂ h1 h2
    apply M.Q_depends_on_set_and_pa {2}
    · intro v hv; rw [Finset.mem_singleton.mp hv]; exact h2
    · intro v hv w hw
      rw [Finset.mem_singleton.mp hv] at hw
      have hw1 : w = 1 := by fin_cases w <;> simp [phaseGraph] at hw ⊢
      rw [hw1]; exact h1
  -- Define p_w := Q[{1}](T = false | W = w) (same for M₁ and M₂!)
  let o_wf (w : Bool) : ObsAssign binDom3 := Function.update (Function.update obs 0 w) 1 false
  let p0 : ℝ := M₁.Q ({1} : Finset (Fin 3)) (o_wf false)
  let p1 : ℝ := M₁.Q ({1} : Finset (Fin 3)) (o_wf true)
  -- Check Q[{1}](T = true | W = w) = 1 - p_w
  have hQ1_sum : ∀ (M : CausalModel phaseGraph binDom3) (o : ObsAssign binDom3),
      M.Q ({1} : Finset (Fin 3)) (Function.update o 1 false) +
      M.Q ({1} : Finset (Fin 3)) (Function.update o 1 true) = 1 := by
    intro M o
    have hs := M.sum_Q_sink (C := ({1} : Finset (Fin 3))) (w := 1) (by decide)
      (fun c hc => by have hc1 := Finset.mem_singleton.mp hc; subst hc1; simp [phaseGraph]) o
    rw [Finset.erase_singleton, M.Q_empty, Fintype.sum_bool] at hs
    linarith
  -- Case split on p0 = p1!
  by_cases hp : p0 = p1
  · -- Case 1: W ⊥ T! Then Q[{1}](update obs 0 w) is constant in w for both M₁ and M₂!
    have hconst : ∀ (w : Bool),
        M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) =
        M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 false) := by
      intro w
      cases w with
      | false => rfl
      | true =>
        cases ht : obs 1 with
        | false =>
          have h1 : M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 true) =
              M₁.Q ({1} : Finset (Fin 3)) (o_wf true) :=
            hQ1_dep M₁ _ _ (by simp [o_wf]) (by simp [o_wf, ht])
          have h2 : M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 false) =
              M₁.Q ({1} : Finset (Fin 3)) (o_wf false) :=
            hQ1_dep M₁ _ _ (by simp [o_wf]) (by simp [o_wf, ht])
          rw [h1, h2]; exact hp.symm
        | true =>
          have h1 : M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 true) =
              1 - M₁.Q ({1} : Finset (Fin 3)) (o_wf true) := by
            have hs := hQ1_sum M₁ (Function.update obs 0 true)
            have heq_t : Function.update (Function.update obs 0 true) 1 true = Function.update obs 0 true := by
              funext v; by_cases hv : v = 1
              · subst hv; simp [ht]
              · simp [Function.update_of_ne hv]
            rw [heq_t] at hs
            linarith
          have h2 : M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 false) =
              1 - M₁.Q ({1} : Finset (Fin 3)) (o_wf false) := by
            have hs := hQ1_sum M₁ (Function.update obs 0 false)
            have heq_t : Function.update (Function.update obs 0 false) 1 true = Function.update obs 0 false := by
              funext v; by_cases hv : v = 1
              · subst hv; simp [ht]
              · simp [Function.update_of_ne hv]
            rw [heq_t] at hs
            linarith
          rw [h1, h2]; dsimp only [p0, p1] at hp; rw [hp]
    -- Now P(T, S) = Q[{1}](W=false, T) * ∑_w Q[{W, S}] = Q[{1}](W=false, T) * Q[{S}]!
    have hTS_eq := heq ({1, 2}, ∅) (by simp [phaseInputs]) obs
    rw [(phase_equations M₁ obs).2.2.1, (phase_equations M₂ obs).2.2.1] at hTS_eq
    have hfactor : ∀ (M : CausalModel phaseGraph binDom3),
        (∀ o, M.Q ({1} : Finset (Fin 3)) o = M₁.Q ({1} : Finset (Fin 3)) o) →
        ∑ w : Bool, M.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) *
                    M.Q ({0, 2} : Finset (Fin 3)) (Function.update obs 0 w) =
        M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 false) * M.Q ({2} : Finset (Fin 3)) obs := by
      intro M hM1
      have h1 : ∀ w : Bool, M.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) =
          M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 false) := by
        intro w; rw [hM1, hconst w]
      simp_rw [h1, ← Finset.mul_sum, (phase_equations M obs).2.2.2]
    rw [hfactor M₁ (fun _ => rfl), hfactor M₂ (fun o => (hQ1_eq o).symm)] at hTS_eq
    have hpos1 : M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 false) ≠ 0 :=
      ne_of_gt (M₁.Q_pos_of_isPositive hpos₁ _ _)
    exact mul_left_cancel₀ hpos1 hTS_eq
  · -- Case 2: p0 ≠ p1! The 2×2 matrix [[p0, 1-p0], [p1, 1-p1]] has determinant p0 - p1 ≠ 0!
    let a1 := M₁.Q ({2} : Finset (Fin 3)) (Function.update obs 1 false)
    let b1 := M₁.Q ({2} : Finset (Fin 3)) (Function.update obs 1 true)
    let a2 := M₂.Q ({2} : Finset (Fin 3)) (Function.update obs 1 false)
    let b2 := M₂.Q ({2} : Finset (Fin 3)) (Function.update obs 1 true)
    have hsys : ∀ (w : Bool),
        M₁.Q ({1} : Finset (Fin 3)) (o_wf w) * a1 + (1 - M₁.Q ({1} : Finset (Fin 3)) (o_wf w)) * b1 =
        M₁.Q ({1} : Finset (Fin 3)) (o_wf w) * a2 + (1 - M₁.Q ({1} : Finset (Fin 3)) (o_wf w)) * b2 := by
      intro w
      have he := heq ({2}, {0}) (by simp [phaseInputs]) (Function.update obs 0 w)
      rw [(phase_equations M₁ _).1, (phase_equations M₂ _).1, Fintype.sum_bool, Fintype.sum_bool] at he
      -- Simplify Q[{1}] and Q[{2}] at Function.update (Function.update obs 0 w) 1 b
      have hq1_f : ∀ (M : CausalModel phaseGraph binDom3),
          M.Q ({1} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 false) =
          M.Q ({1} : Finset (Fin 3)) (o_wf w) := fun _ => rfl
      have hq1_t : ∀ (M : CausalModel phaseGraph binDom3),
          M.Q ({1} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 true) =
          1 - M.Q ({1} : Finset (Fin 3)) (o_wf w) := by
        intro M; linarith [hQ1_sum M (Function.update obs 0 w)]
      have hq2_f : ∀ (M : CausalModel phaseGraph binDom3),
          M.Q ({2} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 false) =
          M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 false) := fun M =>
        hQ2_dep M _ _ (by simp) (by simp [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)])
      have hq2_t : ∀ (M : CausalModel phaseGraph binDom3),
          M.Q ({2} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 true) =
          M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 true) := fun M =>
        hQ2_dep M _ _ (by simp) (by simp [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)])
      rw [hq1_f M₁, hq1_t M₁, hq1_f M₂, hq1_t M₂, hq2_f M₁, hq2_t M₁, hq2_f M₂, hq2_t M₂,
        ← hQ1_eq (o_wf w)] at he
      linarith
    have h0 : p0 * a1 + (1 - p0) * b1 = p0 * a2 + (1 - p0) * b2 := hsys false
    have h1 : p1 * a1 + (1 - p1) * b1 = p1 * a2 + (1 - p1) * b2 := hsys true
    have hdet : (p0 - p1) * (a1 - a2) = 0 ∧ (p0 - p1) * (b1 - b2) = 0 := by
      constructor
      · calc (p0 - p1) * (a1 - a2)
            = (1 - p1) * ((p0 * a1 + (1 - p0) * b1) - (p0 * a2 + (1 - p0) * b2)) -
              (1 - p0) * ((p1 * a1 + (1 - p1) * b1) - (p1 * a2 + (1 - p1) * b2)) := by ring
          _ = 0 := by rw [h0, h1]; ring
      · calc (p0 - p1) * (b1 - b2)
            = p0 * ((p1 * a1 + (1 - p1) * b1) - (p1 * a2 + (1 - p1) * b2)) -
              p1 * ((p0 * a1 + (1 - p0) * b1) - (p0 * a2 + (1 - p0) * b2)) := by ring
          _ = 0 := by rw [h0, h1]; ring
    have hne : p0 - p1 ≠ 0 := sub_ne_zero.mpr hp
    have ha : a1 = a2 := sub_eq_zero.mp ((mul_eq_zero.mp hdet.1).resolve_left hne)
    have hb : b1 = b2 := sub_eq_zero.mp ((mul_eq_zero.mp hdet.2).resolve_left hne)
    cases ht : obs 1 with
    | false =>
      have hupd : Function.update obs 1 false = obs := by
        funext v; by_cases hv : v = 1
        · subst hv; simp [ht]
        · simp [Function.update_of_ne hv]
      dsimp only [a1, a2] at ha; rwa [hupd] at ha
    | true =>
      have hupd : Function.update obs 1 true = obs := by
        funext v; by_cases hv : v = 1
        · subst hv; simp [ht]
        · simp [Function.update_of_ne hv]
      dsimp only [b1, b2] at hb; rwa [hupd] at hb

/-- **Theorem (No Single Input Identifies `Q[{S}]`, Even on Binary Domains!)**:
    None of the three individual partial-scope inputs `P(T, S)`, `P(W, T)`, or `P_W(S)`
    identifies `Q[{S}] = Q({2}, {0, 1})` on `binDom3`!
    Together with `phase_binary_identifiable`, this proves that **single-source decomposability
    (Theorem 1 of Kivva et al. 2022) FAILS on fixed finite domains** when inputs are partial-scope! -/
theorem phase_single_source_fails_each :
    ¬ PGIdentifiableOn phaseGraph binDom3 {({1, 2}, ∅)} ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ∧
    ¬ PGIdentifiableOn phaseGraph binDom3 {({0, 1}, ∅)} ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ∧
    ¬ PGIdentifiableOn phaseGraph binDom3 {({2}, {0})} ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  have hsumU : ∀ f : (Unit → Bool) → ℝ,
      ∑ lat : (Unit → Bool), f lat = f (fun _ => false) + f (fun _ => true) := by
    intro f
    let e : (Unit → Bool) ≃ Bool := ⟨fun g => g (), fun x _ => x, fun g => by funext ⟨⟩; rfl, fun _ => rfl⟩
    rw [Fintype.sum_equiv e f (fun x => f (e.symm x)) (fun g => congr_arg f (e.symm_apply_apply g).symm),
      Fintype.sum_bool, add_comm]
    rfl
  let obs₀ : ObsAssign binDom3 := fun _ => false
  refine ⟨?_, ?_, ?_⟩
  · -- 1) From P(T, S) alone: W = U (noisy), T = W (noisy), so P(T, S) is confounded (bow graph)!
    intro hid
    let mkM (sign : ℝ) (hs : sign = 0 ∨ sign = 1) : CausalModel phaseGraph binDom3 :=
      { DomU := fun _ => Bool, finU := fun _ => inferInstance, decU := fun _ => inferInstance, nonemptyU := fun _ => ⟨false⟩
        pU := fun _ _ => 1 / 2, pU_nonneg := fun _ _ => by norm_num, pU_sum_one := fun _ => by simp
        pV := fun v obs lat =>
          match v with
          | ⟨0, _⟩ => if obs 0 = lat () then (3 : ℝ) / 4 else 1 / 4
          | ⟨1, _⟩ => if obs 1 = obs 0 then (3 : ℝ) / 4 else 1 / 4
          | ⟨2, _⟩ =>
            let δ : ℝ := if obs 1 = false then (if lat () = false then -3 / 32 else 5 / 32) else 0
            let q := (1 : ℝ) / 2 + sign * δ
            if obs 2 = false then q else 1 - q
        pV_nonneg := fun v obs lat => by
          fin_cases v
          · dsimp only; split_ifs <;> norm_num
          · dsimp only; split_ifs <;> norm_num
          · rcases hs with rfl | rfl <;> cases obs 1 <;> cases obs 2 <;> cases lat () <;> norm_num
        pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
          fin_cases v
          · have hv' : o₁ 0 = o₂ 0 := hv
            have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild]); dsimp only; rw [hv', hu]
          · have hv' : o₁ 1 = o₂ 1 := hv
            have h0 := hdir 0 (by simp [phaseGraph]); dsimp only; rw [hv', h0]
          · have hv' : o₁ 2 = o₂ 2 := hv
            have h1 := hdir 1 (by simp [phaseGraph])
            have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild]); dsimp only; rw [hv', h1, hu]
        pV_sum_one := fun v obs lat => by
          fin_cases v
          · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl]
            simp only [Fintype.sum_bool, Function.update_self]; cases lat () <;> norm_num
          · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
            simp only [Fintype.sum_bool, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]; cases obs 0 <;> norm_num
          · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
            simp only [Fintype.sum_bool, Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; norm_num }
    let M₁ := mkM 0 (Or.inl rfl)
    let M₂ := mkM 1 (Or.inr rfl)
    have hpos : ∀ s hs, (mkM s hs).IsPositive := by
      intro s hs obs; unfold CausalModel.Pobs CausalModel.Q
      apply Finset.sum_pos
      · intro lat _; apply mul_pos
        · apply Finset.prod_pos; intro v _
          fin_cases v
          · dsimp only [mkM]; split_ifs <;> norm_num
          · dsimp only [mkM]; split_ifs <;> norm_num
          · dsimp only [mkM]; rcases hs with rfl | rfl <;> cases obs 1 <;> cases obs 2 <;> cases lat () <;> norm_num
        · apply Finset.prod_pos; intro _; norm_num
      · exact Finset.univ_nonempty
    have hagree : ∀ p ∈ ({({1, 2}, ∅)} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs; rw [Finset.mem_singleton.mp hp]
      rw [(phase_equations M₁ obs).2.2.1, (phase_equations M₂ obs).2.2.1]
      dsimp only [M₁, M₂, CausalModel.Q, mkM]
      simp only [Fintype.sum_bool, hsumU,
        Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
        Fintype.prod_unique, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      cases obs 1 <;> cases obs 2 <;> norm_num
    have hdiff := hid M₁ M₂ (hpos 0 (Or.inl rfl)) (hpos 1 (Or.inr rfl)) hagree obs₀
    rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at hdiff
    dsimp only [M₁, M₂, CausalModel.Q, mkM, obs₀] at hdiff
    simp only [hsumU, Finset.prod_singleton, Fintype.prod_unique] at hdiff
    norm_num at hdiff
  · -- 2) From P(W, T) alone: S is completely unobserved!
    intro hid
    let mkM (qS : ℝ) (hq : 0 < qS ∧ qS < 1) : CausalModel phaseGraph binDom3 :=
      { DomU := fun _ => Bool, finU := fun _ => inferInstance, decU := fun _ => inferInstance, nonemptyU := fun _ => ⟨false⟩
        pU := fun _ _ => 1 / 2, pU_nonneg := fun _ _ => by norm_num, pU_sum_one := fun _ => by simp
        pV := fun v obs _ =>
          match v with
          | ⟨0, _⟩ => 1 / 2
          | ⟨1, _⟩ => 1 / 2
          | ⟨2, _⟩ => if obs 2 = false then qS else 1 - qS
        pV_nonneg := fun v obs _ => by fin_cases v <;> dsimp only <;> (try split_ifs) <;> linarith
        pV_local := fun v o₁ o₂ _ _ hv _ _ => by
          fin_cases v
          · rfl
          · rfl
          · have hv' : o₁ 2 = o₂ 2 := hv; dsimp only; rw [hv']
        pV_sum_one := fun v obs _ => by
          fin_cases v
          · simp only [Fintype.sum_bool]; norm_num
          · simp only [Fintype.sum_bool]; norm_num
          · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
            simp only [Fintype.sum_bool, Function.update_self]; norm_num }
    let M₁ := mkM (1 / 3) (by norm_num)
    let M₂ := mkM (2 / 3) (by norm_num)
    have hpos : ∀ q hq, (mkM q hq).IsPositive := by
      intro q hq obs; unfold CausalModel.Pobs CausalModel.Q
      apply Finset.sum_pos
      · intro lat _; apply mul_pos
        · apply Finset.prod_pos; intro v _
          fin_cases v <;> dsimp only [mkM] <;> (try split_ifs) <;> linarith
        · apply Finset.prod_pos; intro _; norm_num
      · exact Finset.univ_nonempty
    have hagree : ∀ p ∈ ({({0, 1}, ∅)} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs; rw [Finset.mem_singleton.mp hp]
      rw [(phase_equations M₁ obs).2.1, (phase_equations M₂ obs).2.1]
      dsimp only [M₁, M₂, CausalModel.Q, mkM]
      simp only [hsumU, Finset.prod_singleton, Fintype.prod_unique]
    have hdiff := hid M₁ M₂ (hpos (1 / 3) (by norm_num)) (hpos (2 / 3) (by norm_num)) hagree obs₀
    rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at hdiff
    dsimp only [M₁, M₂, CausalModel.Q, mkM, obs₀] at hdiff
    simp only [hsumU, Finset.prod_singleton, Fintype.prod_unique] at hdiff
    norm_num at hdiff
  · -- 3) From P_W(S) alone: set W ⊥ T (uniform T = 1/2), flip P(S=0 | T=0) vs P(S=0 | T=1)!
    intro hid
    let mkM (flip : Bool) : CausalModel phaseGraph binDom3 :=
      { DomU := fun _ => Bool, finU := fun _ => inferInstance, decU := fun _ => inferInstance, nonemptyU := fun _ => ⟨false⟩
        pU := fun _ _ => 1 / 2, pU_nonneg := fun _ _ => by norm_num, pU_sum_one := fun _ => by simp
        pV := fun v obs _ =>
          match v with
          | ⟨0, _⟩ => 1 / 2
          | ⟨1, _⟩ => 1 / 2
          | ⟨2, _⟩ =>
            let q : ℝ := if xor (obs 1) flip = false then 1 / 3 else 2 / 3
            if obs 2 = false then q else 1 - q
        pV_nonneg := fun v obs _ => by
          fin_cases v <;> dsimp only
          · norm_num
          · norm_num
          · cases obs 1 <;> cases obs 2 <;> cases flip <;> norm_num
        pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
          fin_cases v
          · rfl
          · rfl
          · have hv' : o₁ 2 = o₂ 2 := hv
            have h1 := hdir 1 (by simp [phaseGraph]); dsimp only; rw [hv', h1]
        pV_sum_one := fun v obs _ => by
          fin_cases v
          · simp only [Fintype.sum_bool]; norm_num
          · simp only [Fintype.sum_bool]; norm_num
          · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
            simp only [Fintype.sum_bool, Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; norm_num }
    let M₁ := mkM false
    let M₂ := mkM true
    have hpos : ∀ f, (mkM f).IsPositive := by
      intro f obs; unfold CausalModel.Pobs CausalModel.Q
      apply Finset.sum_pos
      · intro lat _; apply mul_pos
        · apply Finset.prod_pos; intro v _
          fin_cases v <;> dsimp only [mkM]
          · norm_num
          · norm_num
          · cases obs 1 <;> cases obs 2 <;> cases f <;> norm_num
        · apply Finset.prod_pos; intro _; norm_num
      · exact Finset.univ_nonempty
    have hagree : ∀ p ∈ ({({2}, {0})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs; rw [Finset.mem_singleton.mp hp]
      rw [(phase_equations M₁ obs).1, (phase_equations M₂ obs).1]
      dsimp only [M₁, M₂, CausalModel.Q, mkM]
      simp only [Fintype.sum_bool, hsumU, Finset.prod_singleton,
        Fintype.prod_unique, Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      cases obs 2 <;> norm_num
    have hdiff := hid M₁ M₂ (hpos false) (hpos true) hagree obs₀
    rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at hdiff
    dsimp only [M₁, M₂, CausalModel.Q, mkM, obs₀] at hdiff
    simp only [hsumU, Finset.prod_singleton, Fintype.prod_unique] at hdiff
    norm_num at hdiff

abbrev phaseDom3 : ObsDomain (Fin 3) where
  Dom v := match v with | ⟨0, _⟩ => Fin 2 | ⟨1, _⟩ => Fin 3 | ⟨2, _⟩ => Fin 2
  fin v := match v with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance | ⟨2, _⟩ => inferInstance
  dec v := match v with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance | ⟨2, _⟩ => inferInstance
  nonempty v := match v with | ⟨0, _⟩ => ⟨0⟩ | ⟨1, _⟩ => ⟨0⟩ | ⟨2, _⟩ => ⟨0⟩

/-- **Theorem (Unrestricted-Domain Non-Identifiability — Domain-Size Phase Transition!)**:
    On the EXACT same graph `phaseGraph` with the EXACT same partial-scope inputs `phaseInputs`,
    allowing `|Dom W| = 2, |Dom T| = 3, |Dom S| = 2` makes `Q[{S}]` **UNIDENTIFIABLE** over `𝕄⁺(phaseGraph)`! -/
theorem phase_unrestricted_unidentifiable :
    ¬ PGIdentifiable phaseGraph phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  intro hid
  let pW (w u : Fin 2) : ℝ := if w = u then 3 / 4 else 1 / 4
  let pT (t : Fin 3) (w : Fin 2) : ℝ :=
    match w, t with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2
    | ⟨0, _⟩, ⟨1, _⟩ => 3 / 8
    | ⟨0, _⟩, ⟨2, _⟩ => 1 / 8
    | ⟨1, _⟩, ⟨0, _⟩ => 1 / 4
    | ⟨1, _⟩, ⟨1, _⟩ => 1 / 4
    | ⟨1, _⟩, ⟨2, _⟩ => 1 / 2
  let Δ (t : Fin 3) (u : Fin 2) : ℝ :=
    match t, u with
    | ⟨0, _⟩, ⟨0, _⟩ => -25 / 1000
    | ⟨0, _⟩, ⟨1, _⟩ => 35 / 1000
    | ⟨1, _⟩, ⟨0, _⟩ => 63 / 1000
    | ⟨1, _⟩, ⟨1, _⟩ => -77 / 1000
    | ⟨2, _⟩, ⟨0, _⟩ => 13 / 3000
    | ⟨2, _⟩, ⟨1, _⟩ => -7 / 3000
  have hpT_pos : ∀ t w, 0 < pT t w := by
    intro t w; fin_cases t <;> fin_cases w <;> norm_num [pT]
  have hΔ_bound : ∀ t u, -1 / 4 < Δ t u ∧ Δ t u < 1 / 4 := by
    intro t u; fin_cases t <;> fin_cases u <;> norm_num [Δ]
  let mkM (sign : ℝ) (hs : sign = 0 ∨ sign = 1) : CausalModel phaseGraph phaseDom3 :=
    { DomU := fun _ => Fin 2
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => ⟨0⟩
      pU := fun _ _ => 1 / 2
      pU_nonneg := fun _ _ => by norm_num
      pU_sum_one := fun _ => by simp [Fin.sum_univ_two]
      pV := fun v obs lat =>
        match v with
        | ⟨0, _⟩ => pW (obs 0) (lat ())
        | ⟨1, _⟩ => pT (obs 1) (obs 0)
        | ⟨2, _⟩ =>
          let q := (1 : ℝ) / 2 + sign * Δ (obs 1) (lat ())
          if obs 2 = 0 then q else 1 - q
      pV_nonneg := fun v obs lat => by
        fin_cases v
        · dsimp only [pW]; split_ifs <;> norm_num
        · exact le_of_lt (hpT_pos (obs 1) (obs 0))
        · have hb := hΔ_bound (obs 1) (lat ())
          dsimp only; rcases hs with rfl | rfl <;> split_ifs <;> linarith
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
        fin_cases v
        · have hv' : o₁ 0 = o₂ 0 := hv
          have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
          dsimp only; rw [hv', hu]
        · have hv' : o₁ 1 = o₂ 1 := hv
          have h0 := hdir 0 (by simp [phaseGraph])
          dsimp only; rw [hv', h0]
        · have hv' : o₁ 2 = o₂ 2 := hv
          have h1 := hdir 1 (by simp [phaseGraph])
          have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
          dsimp only; rw [hv', h1, hu]
      pV_sum_one := fun v obs lat => by
        fin_cases v
        · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl]
          simp only [Fin.sum_univ_two, Function.update_self, pW]
          generalize lat () = u; fin_cases u <;> norm_num
        · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
          simp only [Fin.sum_univ_three, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
          generalize obs 0 = w; fin_cases w <;> norm_num [pT]
        · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
          simp only [Fin.sum_univ_two, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
          norm_num }
  let M₁ := mkM 0 (Or.inl rfl)
  let M₂ := mkM 1 (Or.inr rfl)
  have hpos : ∀ s hs, (mkM s hs).IsPositive := by
    intro s hs obs
    unfold CausalModel.Pobs CausalModel.Q
    apply Finset.sum_pos
    · intro lat _
      apply mul_pos
      · apply Finset.prod_pos; intro v _
        fin_cases v
        · dsimp only [mkM, pW]; split_ifs <;> norm_num
        · exact hpT_pos (obs 1) (obs 0)
        · have hb := hΔ_bound (obs 1) (lat ())
          dsimp only [mkM]; rcases hs with rfl | rfl <;> split_ifs <;> linarith
      · apply Finset.prod_pos; intro _; norm_num
    · exact Finset.univ_nonempty
  -- Helper: evaluate sum over `Unit → Fin 2`
  have hsumU : ∀ f : (Unit → Fin 2) → ℝ,
      ∑ lat : (Unit → Fin 2), f lat = f (fun _ => 0) + f (fun _ => 1) := by
    intro f
    let e : (Unit → Fin 2) ≃ Fin 2 := ⟨fun g => g (), fun x _ => x, fun g => by funext ⟨⟩; rfl, fun _ => rfl⟩
    rw [Fintype.sum_equiv e f (fun x => f (e.symm x)) (fun g => congr_arg f (e.symm_apply_apply g).symm),
      Fin.sum_univ_two]
    rfl
  -- Verify M₁ and M₂ agree on ALL 3 inputs in phaseInputs!
  have hagree : ∀ p ∈ phaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro p hp obs
    simp only [phaseInputs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · -- Input 1: P(T, S)
      rw [(phase_equations M₁ obs).2.2.1, (phase_equations M₂ obs).2.2.1]
      dsimp only [M₁, M₂, CausalModel.Q, mkM]
      simp only [Fin.sum_univ_two, hsumU,
        Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
        Fintype.prod_unique, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      generalize obs 1 = t; generalize obs 2 = s
      fin_cases t <;> fin_cases s <;> norm_num [pW, pT, Δ]
    · -- Input 2: P(W, T)
      rw [(phase_equations M₁ obs).2.1, (phase_equations M₂ obs).2.1]
      dsimp only [M₁, M₂, CausalModel.Q, mkM]
      simp only [hsumU, Finset.prod_singleton, Fintype.prod_unique]
    · -- Input 3: P_W(S)
      rw [(phase_equations M₁ obs).1, (phase_equations M₂ obs).1]
      dsimp only [M₁, M₂, CausalModel.Q, mkM]
      simp only [Fin.sum_univ_three, hsumU, Finset.prod_singleton,
        Fintype.prod_unique, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      generalize obs 0 = w; generalize obs 2 = s
      fin_cases w <;> fin_cases s <;> norm_num [pT, Δ]
  -- Yet M₁ and M₂ disagree on Q[{S}] at obs₀ = (0, 0, 0): 1/2 vs 1/2 + 5/1000!
  let obs₀ : ObsAssign phaseDom3 := fun v => match v with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
  have hdiff := hid phaseDom3 M₁ M₂ (hpos 0 (Or.inl rfl)) (hpos 1 (Or.inr rfl)) hagree obs₀
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at hdiff
  dsimp only [M₁, M₂, CausalModel.Q, mkM, obs₀] at hdiff
  simp only [hsumU, Finset.prod_singleton, Fintype.prod_unique, Δ] at hdiff
  norm_num at hdiff

/-! ### Part 5: Lifting Kivva Completeness & Soundness of Ancestral Partial-Scope gID -/

/-- **Partial-Scope Lifting of Kivva Completeness**:
    If `Q[S]` is NOT g-identifiable from the full-scope relaxations `{Q[V \ Y_i] | (X_i, Y_i) ∈ 𝒟}`
    (which by Kivva's Theorem 1 is equivalent to: for every `(X_i, Y_i) ∈ 𝒟`, `ID_Single_In G (V \ Y_i) S = false`),
    then `Q[S]` is ALSO NOT p-g-identifiable from the partial-scope inputs `𝒟`! -/
theorem not_QPGIdentifiable_of_full_not_QGIdentifiable {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {S : Finset V}
    (hnot : ¬ QGIdentifiable G (𝒟.image (fun p => Finset.univ \ p.2)) S) :
    ¬ PGIdentifiable G 𝒟 S (Finset.univ \ S) := by
  intro hpg
  apply hnot
  intro D M₁ M₂ hpos₁ hpos₂ heq_full obs
  rw [← M₁.QXY_eq_Q_of_compl S obs, ← M₂.QXY_eq_Q_of_compl S obs]
  apply hpg D M₁ M₂ hpos₁ hpos₂ _ obs
  intro p hp o
  rw [M₁.QXY_eq_sumOver, M₂.QXY_eq_sumOver]
  exact CausalModel.sumOver_congr (fun o' _ =>
    heq_full (Finset.univ \ p.2) (Finset.mem_image.mpr ⟨p, hp, rfl⟩) o')

/-- **Soundness of Partial-Scope gID for Ancestral Inputs**:
    Whenever every available partial-scope input `(X_i, Y_i) ∈ 𝒟` is disjoint with `X_i` ancestral in
    `G[V \ Y_i]`, each `Q(X_i, Y_i)` collapses to `Q[X_i]`, so `GID G (𝒟.image Prod.fst) Y X = true`
    implies `PGIdentifiable G 𝒟 X Y` (and in fact is **BOTH sound and complete**)! -/
theorem PGIdentifiable_iff_GID_of_ancestral_inputs {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hXY : Disjoint Y X)
    (hanc : ∀ p ∈ 𝒟, Disjoint p.1 p.2 ∧ G.IsAncestralIn p.1 (Finset.univ \ p.2)) :
    PGIdentifiable G 𝒟 X Y ↔ GID G (𝒟.image Prod.fst) Y X = true := by
  rw [GID_sound_and_complete hXY]
  constructor <;> intro h D M₁ M₂ hpos₁ hpos₂ heq obs
  · apply h D M₁ M₂ hpos₁ hpos₂ _ obs
    intro p hp o
    rcases hanc p hp with ⟨hd, ha⟩
    rw [QXY_eq_Q_of_ancestral M₁ hd ha o, QXY_eq_Q_of_ancestral M₂ hd ha o]
    exact heq p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩) o
  · apply h D M₁ M₂ hpos₁ hpos₂ _ obs
    intro A hA o
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    rcases hanc p hp with ⟨hd, ha⟩
    rw [← QXY_eq_Q_of_ancestral M₁ hd ha o, ← QXY_eq_Q_of_ancestral M₂ hd ha o]
    exact heq p hp o

end GeneralizedQ
end Causality
