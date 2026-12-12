import Causality.TCCyclic5Separation

/-!
# Strict 7-Level Separation (`TCLevel6 ⊊ TCLevel7`) on `G7_Cycle6` (`n = 7`, 6 Premises)

This file lifts the Level-7 wrap-around Nilpotent-Quotient Spectral Trace theorem
(`TCCyclic5Separation.nilpotent_quotient_trace_id`) to arbitrary semi-Markovian ADMGs and
formally proves the **7th strict separation** in the all-models partial-scope identifiability
hierarchy:
```
TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6 ⊊ TCLevel7.
```

## Main Results
1. **6-Factor Wrap-Around Nilpotent-Quotient Trace (`cyclic6_wrap_nilpotent_trace_eq`):**
   Identifies `(M₀ * M₁ * M₂ * M₃ * M₄ * M₅).trace` with ZERO positivity and ZERO rank assumptions
   from the 6 cyclic arcs `M₀ M₁`, `M₀ M₁ M₂ M₃ M₄`, `M₁ M₂ M₃`, `M₂ M₃ M₄ M₅ M₀`, `M₄ M₅ M₀ M₁ M₂`,
   `M₅ M₀ M₁ M₂` via winding numbers `2` and `3`:
   `X₁ = (A B) A = (M₀ M₁ M₂ M₃ M₄)(M₅ M₀ M₁ M₂)` and
   `X₂ = (A B)² A = (M₀ M₁)(M₂ M₃ M₄ M₅ M₀)(M₁ M₂ M₃)(M₄ M₅ M₀ M₁ M₂)`.
2. **General Semi-Markovian ADMG Rule (`admgCyclic6Nilp_PGIdentifiable`):**
   Lifts `cyclic6_wrap_nilpotent_trace_eq` to ANY finite semi-Markovian ADMG `G` with 6 pairwise
   disjoint, pairwise `NoCrossLatent` factor blocks `F : Fin 6 → Finset V` (allowing arbitrary
   internal confounding inside each `F r`!).
3. **Explicit 7-Node Benchmarks `G7_Cycle6` & `G7_Cycle6_conf` (`0 ↔ 6`) with 6 Premises `S_Cycle6`:**
   - `g7_cycle6_target_PGIdentifiable`: `PGIdentifiable G7_Cycle6 S_Cycle6 {6} ∅`.
   - `g7_cycle6_conf_target_PGIdentifiable`: `PGIdentifiable G7_Cycle6_conf S_Cycle6 {6} ∅`.
4. **Level-7 Calculus `TCLevel7Derivable` & Strict 7-Level Separation:**
   - `TCLevel7Derivable` (`TCLevel6` + `cyclic6Nilp`), `TCLevel7Derivable.sound`,
     `TCLevel6Derivable.toTCLevel7`, `g7_cycle6_target_TCLevel7Identifies`.
   - Exact 17-atom `B7` inductive invariant `Inv7C6` preserved by ALL 11 constructors of
     `TCLevel6Derivable` (`TCLevel6Derivable_preserves_Inv7C6`), including `hg` (uncovered vertex,
     3 GF(2) parity masks, and exact 14-state reachable set `isR14`), `multiSplitFactorSwapProj`
     (universal vertex-`1`/`2` pinning), and `cyclic5` (5 two-vertex hitting sets + exhaustive
     7-candidate verification on `({6}, univ)`).
   - `g7_cycle6_target_not_TCLevel6Identifies`, `tcLevel6_incomplete_general`, and
     **`tcLevel7_strictly_stronger_than_tcLevel6`**!
-/

namespace Causality
namespace TCLevel7Cycle6

open scoped BigOperators Classical Matrix
open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
  TCFactorSwapProj TCMultiSplitSwap TCCyclicLRProj TCCyclic5Separation

/-! ### Part 1: 6-Factor Wrap-Around Nilpotent-Quotient Trace & General ADMG Rule -/

section ADMGCyclic6Nilp

/-- **6-Factor Wrap-Around Nilpotent-Quotient Trace Theorem (`cyclic6_wrap_nilpotent_trace_eq`):**
For ANY finite index types `n₀ .. n₅` and ANY real matrices `M₀ .. M₅`, `M₀' .. M₅'` (ZERO
positivity, ZERO rank, ZERO invertibility assumptions!), the 6 cyclic arcs:
- `M₀ * M₁` (arc `(0, 2)`),
- `M₀ * M₁ * M₂ * M₃ * M₄` (arc `(0, 5)`),
- `M₁ * M₂ * M₃` (arc `(1, 3)`),
- `M₂ * M₃ * M₄ * M₅ * M₀` (arc `(2, 5)`),
- `M₄ * M₅ * M₀ * M₁ * M₂` (arc `(4, 5)`),
- `M₅ * M₀ * M₁ * M₂` (arc `(5, 4)`),
uniquely identify `(M₀ * M₁ * M₂ * M₃ * M₄ * M₅).trace` via `nilpotent_quotient_trace_id`
with `k = 1`, `A = M₀ * M₁ * M₂`, `B = M₃ * M₄ * M₅`! -/
theorem cyclic6_wrap_nilpotent_trace_eq
    {n₀ n₁ n₂ n₃ n₄ n₅ : Type}
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    [Fintype n₄] [DecidableEq n₄] [Fintype n₅] [DecidableEq n₅]
    (M₀ M₀' : Matrix n₀ n₁ ℝ) (M₁ M₁' : Matrix n₁ n₂ ℝ)
    (M₂ M₂' : Matrix n₂ n₃ ℝ) (M₃ M₃' : Matrix n₃ n₄ ℝ)
    (M₄ M₄' : Matrix n₄ n₅ ℝ) (M₅ M₅' : Matrix n₅ n₀ ℝ)
    (h02 : M₀ * M₁ = M₀' * M₁')
    (h05 : M₀ * M₁ * M₂ * M₃ * M₄ = M₀' * M₁' * M₂' * M₃' * M₄')
    (h13 : M₁ * M₂ * M₃ = M₁' * M₂' * M₃')
    (h25 : M₂ * M₃ * M₄ * M₅ * M₀ = M₂' * M₃' * M₄' * M₅' * M₀')
    (h45 : M₄ * M₅ * M₀ * M₁ * M₂ = M₄' * M₅' * M₀' * M₁' * M₂')
    (h54 : M₅ * M₀ * M₁ * M₂ = M₅' * M₀' * M₁' * M₂') :
    (M₀ * M₁ * M₂ * M₃ * M₄ * M₅).trace = (M₀' * M₁' * M₂' * M₃' * M₄' * M₅').trace := by
  let A : Matrix n₀ n₃ ℝ := M₀ * M₁ * M₂
  let A' : Matrix n₀ n₃ ℝ := M₀' * M₁' * M₂'
  let B : Matrix n₃ n₀ ℝ := M₃ * M₄ * M₅
  let B' : Matrix n₃ n₀ ℝ := M₃' * M₄' * M₅'
  have hk1 : (A * B) ^ 1 * A = (A' * B') ^ 1 * A' := by
    calc (A * B) ^ 1 * A
        = (M₀ * M₁ * M₂ * M₃ * M₄) * (M₅ * M₀ * M₁ * M₂) := by
          simp only [A, B, pow_one, Matrix.mul_assoc]
      _ = (M₀' * M₁' * M₂' * M₃' * M₄') * (M₅' * M₀' * M₁' * M₂') := by rw [h05, h54]
      _ = (A' * B') ^ 1 * A' := by simp only [A', B', pow_one, Matrix.mul_assoc]
  have hk2 : (A * B) ^ 2 * A = (A' * B') ^ 2 * A' := by
    calc (A * B) ^ 2 * A
        = (M₀ * M₁) * (M₂ * M₃ * M₄ * M₅ * M₀) * (M₁ * M₂ * M₃) * (M₄ * M₅ * M₀ * M₁ * M₂) := by
          simp only [A, B, pow_two, Matrix.mul_assoc]
      _ = (M₀' * M₁') * (M₂' * M₃' * M₄' * M₅' * M₀') * (M₁' * M₂' * M₃') *
            (M₄' * M₅' * M₀' * M₁' * M₂') := by
          rw [h02, h25, h13, h45]
      _ = (A' * B') ^ 2 * A' := by simp only [A', B', pow_two, Matrix.mul_assoc]
  have htr := nilpotent_quotient_trace_id A A' B B' 1 hk1 hk2
  simpa only [A, A', B, B', Matrix.mul_assoc] using htr

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def splitSub6 {D : ObsDomain V} (A : Finset V) :
    ObsAssign D ≃ ((∀ v : A, D.Dom v.val) × (∀ v : (Finset.univ \ A : Finset V), D.Dom v.val)) where
  toFun o := (fun v => o v.val, fun v => o v.val)
  invFun p w :=
    if hw : w ∈ A then p.1 ⟨w, hw⟩
    else p.2 ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
  left_inv o := by funext w; by_cases hw : w ∈ A <;> simp [hw]
  right_inv := fun ⟨_, _⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := (Finset.mem_sdiff.mp v.2).2; simp [hv]

private def patch6 {D : ObsDomain V} (A : Finset V) (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) : ObsAssign D :=
  fun w => if hw : w ∈ A then x ⟨w, hw⟩ else o w

omit [Fintype V] in
private lemma patch6_notMem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∉ A) :
    patch6 A x o w = o w := by simp [patch6, hw]

omit [Fintype V] in
private lemma patch6_mem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∈ A) :
    patch6 A x o w = x ⟨w, hw⟩ := by simp [patch6, hw]

private def splitDisj6 {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), D.Dom v.val) ≃
      ((∀ v : A, D.Dom v.val) × (∀ v : B, D.Dom v.val)) where
  toFun f := (fun v => f ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => f ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v :=
    if hv : v.val ∈ A then p.1 ⟨v.val, hv⟩
    else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left hv⟩
  left_inv f := by funext ⟨w, hw⟩; by_cases hA : w ∈ A <;> simp [hA]
  right_inv := fun ⟨_, _⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := Finset.disjoint_right.mp hAB v.2; simp [hv]

omit [Fintype V] in
private lemma patch6_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patch6 (A ∪ B) ((splitDisj6 hAB).symm (xA, xB)) o = patch6 A xA (patch6 B xB o) := by
  funext w
  by_cases hwA : w ∈ A
  · have hwU : w ∈ A ∪ B := Finset.mem_union_left B hwA
    simp [patch6, splitDisj6, hwA, hwU]
  · by_cases hwB : w ∈ B
    · have hwU : w ∈ A ∪ B := Finset.mem_union_right A hwB
      simp [patch6, splitDisj6, hwA, hwB, hwU]
    · have hwU : w ∉ A ∪ B := by simp [hwA, hwB]
      simp [patch6, hwA, hwB, hwU]

private def equivSub6 (D : ObsDomain V) {A B : Finset V} (hAB : A = B) :
    (∀ v : A, D.Dom v.val) ≃ (∀ v : B, D.Dom v.val) where
  toFun f v := f ⟨v.val, hAB.symm ▸ v.2⟩
  invFun g v := g ⟨v.val, hAB ▸ v.2⟩
  left_inv _ := funext fun ⟨_, _⟩ => rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl

omit [Fintype V] in
private lemma patch6_equivSub {D : ObsDomain V} {A B : Finset V} (hAB : A = B)
    (x : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patch6 A ((equivSub6 D hAB).symm x) o = patch6 B x o := by
  subst hAB; funext w; by_cases hw : w ∈ A <;> simp [patch6, equivSub6, hw]

private lemma QXY_sum_patch6 {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : ∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val,
        M.Q (Finset.univ \ Y) (patch6 (Finset.univ \ (X ∪ Y)) x obs) := by
  set Uset := X ∪ Y
  set Comp := Finset.univ \ Uset
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (splitSub6 Comp).symm, Fintype.sum_prod_type_right]
  have hcomp_iff : ∀ w, w ∉ Comp ↔ w ∈ Uset := fun w => by simp [Comp]
  let oOut0 : ∀ v : (Finset.univ \ Comp : Finset V), D.Dom v.val := fun v => obs v.val
  rw [Finset.sum_eq_single oOut0]
  · apply Finset.sum_congr rfl; intro x _
    have heq : (splitSub6 Comp).symm (x, oOut0) = patch6 Comp x obs := by
      funext w; by_cases hw : w ∈ Comp <;> simp [splitSub6, patch6, oOut0, hw]
    have hag : AgreeOn Uset (patch6 Comp x obs) obs := by
      intro w hw; exact patch6_notMem x obs ((hcomp_iff w).mpr hw)
    rw [heq, ite_eq_left_iff.mpr (fun h => absurd hag h)]
  · intro oOut _ hne
    apply Finset.sum_eq_zero; intro x _
    have hnot : ¬ AgreeOn Uset ((splitSub6 Comp).symm (x, oOut)) obs := by
      intro hag; apply hne; funext ⟨w, hw⟩
      have hwNotC : w ∉ Comp := (Finset.mem_sdiff.mp hw).2
      have hwU : w ∈ Uset := (hcomp_iff w).mp hwNotC
      have := hag w hwU
      simpa [splitSub6, oOut0, hwNotC] using this
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro h; exact absurd (Finset.mem_univ oOut0) h

private lemma Q_local_dep6 {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {F : Finset V} {o₁ o₂ : ObsAssign D}
    (h : ∀ w ∈ F ∪ paSet G F, o₁ w = o₂ w) :
    M.Q F o₁ = M.Q F o₂ := by
  unfold CausalModel.Q
  apply Finset.sum_congr rfl; intro l _
  congr 1
  apply Finset.prod_congr rfl; intro v hv
  refine M.pV_local v o₁ o₂ l l (h v (Finset.mem_union_left _ hv)) (fun w hw => ?_) (fun _ _ => rfl)
  exact h w (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hw⟩))

private lemma noCrossLatent_union_left6 {G : SemiMarkovianGraph V U} {A B C : Finset V}
    (h1 : NoCrossLatent G A C) (h2 : NoCrossLatent G B C) :
    NoCrossLatent G (A ∪ B) C := by
  rintro u ⟨⟨a, ha, hua⟩, hc⟩
  rcases Finset.mem_union.mp ha with haA | haB
  · exact h1 u ⟨⟨a, haA, hua⟩, hc⟩
  · exact h2 u ⟨⟨a, haB, hua⟩, hc⟩

private lemma sdiff_compl_eq6 {B J : Finset V} (hJB : J ⊆ B) :
    Finset.univ \ ((B \ J) ∪ (Finset.univ \ B)) = J := by
  ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hwJ : w ∈ J
  · simp [hwJ, hJB hwJ]
  · by_cases hwB : w ∈ B <;> simp [hwJ, hwB]

/-- **HEADLINE THEOREM 1 — General Semi-Markovian ADMG 6-Block Wrap-Around Nilpotent-Quotient
Trace Rule (`admgCyclic6Nilp_PGIdentifiable`):**
For ANY finite semi-Markovian ADMG `G`, ANY target `(X_T, P_T)` (`X_T ⊆ P_T`), ANY 6 pairwise
disjoint, pairwise `NoCrossLatent` factor blocks `F : Fin 6 → Finset V` (`⋃_r F r = P_T`,
arbitrary internal bidirected edges inside each `F r`!), and ANY 6 pairwise disjoint summed-variable
blocks `I : Fin 6 → Finset V` (`⋃_r I r = P_T \ X_T`) satisfying
`(F r ∪ pa(F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1)` and `I (r + 1) ⊆ F r ∪ F (r + 1)`:
if the 6 cyclic arc contractions `M₀ M₁`, `M₀ M₁ M₂ M₃ M₄`, `M₁ M₂ M₃`, `M₂ M₃ M₄ M₅ M₀`,
`M₄ M₅ M₀ M₁ M₂`, `M₅ M₀ M₁ M₂` are `PGIdentifiable` from `𝒟`, then `Q(X_T, univ \ P_T)` is
`PGIdentifiable` from `𝒟`! -/
theorem admgCyclic6Nilp_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T P_T : Finset V} (F I : Fin 6 → Finset V)
    (_hXT : X_T ⊆ P_T)
    (hFp : F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4 ∪ F 5 = P_T)
    (hFdisj : ∀ r s : Fin 6, r ≠ s → Disjoint (F r) (F s))
    (hFlat : ∀ r s : Fin 6, r ≠ s → NoCrossLatent G (F r) (F s))
    (hIp : I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 ∪ I 5 = P_T \ X_T)
    (hIdisj : ∀ r s : Fin 6, r ≠ s → Disjoint (I r) (I s))
    (hIsub : ∀ r : Fin 6, I (r + 1) ⊆ F r ∪ F (r + 1))
    (hDep : ∀ r : Fin 6, (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (h02 : PGIdentifiable G 𝒟 ((F 0 ∪ F 1) \ I 1) (Finset.univ \ (F 0 ∪ F 1)))
    (h05 : PGIdentifiable G 𝒟 ((F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4) \ (I 1 ∪ I 2 ∪ I 3 ∪ I 4))
      (Finset.univ \ (F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4)))
    (h13 : PGIdentifiable G 𝒟 ((F 1 ∪ F 2 ∪ F 3) \ (I 2 ∪ I 3))
      (Finset.univ \ (F 1 ∪ F 2 ∪ F 3)))
    (h25 : PGIdentifiable G 𝒟 ((F 2 ∪ F 3 ∪ F 4 ∪ F 5 ∪ F 0) \ (I 3 ∪ I 4 ∪ I 5 ∪ I 0))
      (Finset.univ \ (F 2 ∪ F 3 ∪ F 4 ∪ F 5 ∪ F 0)))
    (h45 : PGIdentifiable G 𝒟 ((F 4 ∪ F 5 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 5 ∪ I 0 ∪ I 1 ∪ I 2))
      (Finset.univ \ (F 4 ∪ F 5 ∪ F 0 ∪ F 1 ∪ F 2)))
    (h54 : PGIdentifiable G 𝒟 ((F 5 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2))
      (Finset.univ \ (F 5 ∪ F 0 ∪ F 1 ∪ F 2))) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  intro D M₁ M₂ hpos₁ hpos₂ heq obs
  let T : Fin 6 → Type := fun r => ∀ v : I r, D.Dom v.val
  let mat : CausalModel G D → ∀ (r s : Fin 6), Matrix (T r) (T s) ℝ := fun M r s x y =>
    M.Q (F r) (patch6 (I r) x (patch6 (I s) y obs))
  have hI_sub_W : ∀ r : Fin 6, I r ⊆ P_T \ X_T := fun r w hw => by
    rw [← hIp]; fin_cases r <;> simp only [Finset.mem_union] <;> tauto
  have hmat_eq : ∀ (M : CausalModel G D) (r s : Fin 6) (hrs : s = r + 1)
      (x : T r) (y : T s) (o' : ObsAssign D),
      (∀ w (hw : w ∈ I r), o' w = x ⟨w, hw⟩) →
      (∀ w (hw : w ∈ I s), o' w = y ⟨w, hw⟩) →
      (∀ w ∉ P_T \ X_T, o' w = obs w) →
      M.Q (F r) o' = mat M r s x y := by
    intro M r s hrs x y o' hx hy hout
    refine Q_local_dep6 M (fun w hw => ?_)
    have hr_ne : r ≠ s := by subst hrs; fin_cases r <;> decide
    by_cases hwW : w ∈ P_T \ X_T
    · have hmem : w ∈ I r ∪ I s := hrs ▸ hDep r (Finset.mem_inter.mpr ⟨hw, hwW⟩)
      rcases Finset.mem_union.mp hmem with hwr | hws
      · rw [hx w hwr, patch6_mem x _ hwr]
      · have hnotr : w ∉ I r := Finset.disjoint_right.mp (hIdisj r s hr_ne) hws
        rw [hy w hws, patch6_notMem x _ hnotr, patch6_mem y _ hws]
    · have hnotr : w ∉ I r := fun h => hwW (hI_sub_W r h)
      have hnots : w ∉ I s := fun h => hwW (hI_sub_W s h)
      rw [hout w hwW, patch6_notMem x _ hnotr, patch6_notMem y _ hnots]
  -- 2-factor product `M₀ * M₁`
  have hprod2 : ∀ (M : CausalModel G D) (x0 : T 0) (x2 : T 2),
      (mat M 0 1 * mat M 1 2) x0 x2 =
      M.QXY ((F 0 ∪ F 1) \ I 1) (Finset.univ \ (F 0 ∪ F 1))
        (patch6 (I 0) x0 (patch6 (I 2) x2 obs)) := by
    intro M x0 x2
    set o0 := patch6 (I 0) x0 (patch6 (I 2) x2 obs)
    rw [QXY_sum_patch6, compl_compl']
    have hcomp : Finset.univ \ (((F 0 ∪ F 1) \ I 1) ∪ (Finset.univ \ (F 0 ∪ F 1))) = I 1 :=
      sdiff_compl_eq6 (hIsub 0)
    rw [← Equiv.sum_comp (equivSub6 D hcomp).symm, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro x1 _
    rw [patch6_equivSub hcomp,
      M.Q_union_of_no_cross_confounder (hFdisj 0 1 (by decide)) (hFlat 0 1 (by decide))]
    have hout : ∀ w ∉ P_T \ X_T, patch6 (I 1) x1 o0 w = obs w := fun w hw => by
      rw [patch6_notMem x1 _ (fun h => hw (hI_sub_W 1 h))]
      simp only [o0]
      rw [patch6_notMem x0 _ (fun h => hw (hI_sub_W 0 h)),
          patch6_notMem x2 _ (fun h => hw (hI_sub_W 2 h))]
    congr 1
    · refine (hmat_eq M 0 1 rfl x0 x1 _ ?_ (fun w hw => patch6_mem x1 _ hw) hout).symm
      intro w hw
      rw [patch6_notMem x1 _ (Finset.disjoint_left.mp (hIdisj 0 1 (by decide)) hw)]
      simp only [o0]; rw [patch6_mem x0 _ hw]
    · refine (hmat_eq M 1 2 rfl x1 x2 _ (fun w hw => patch6_mem x1 _ hw) ?_ hout).symm
      intro w hw
      rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 2 (by decide)) hw)]
      simp only [o0]
      rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 2 (by decide)) hw),
          patch6_mem x2 _ hw]
  -- 3-factor product `M₁ * M₂ * M₃`
  have hprod3 : ∀ (M : CausalModel G D) (x1 : T 1) (x4 : T 4),
      (mat M 1 2 * mat M 2 3 * mat M 3 4) x1 x4 =
      M.QXY ((F 1 ∪ F 2 ∪ F 3) \ (I 2 ∪ I 3)) (Finset.univ \ (F 1 ∪ F 2 ∪ F 3))
        (patch6 (I 1) x1 (patch6 (I 4) x4 obs)) := by
    intro M x1 x4
    set o0 := patch6 (I 1) x1 (patch6 (I 4) x4 obs)
    rw [QXY_sum_patch6, compl_compl']
    have hsub : I 2 ∪ I 3 ⊆ F 1 ∪ F 2 ∪ F 3 := by
      refine Finset.union_subset ((hIsub 1).trans Finset.subset_union_left) ?_
      intro w hw
      rcases Finset.mem_union.mp (hIsub 2 hw) with h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · exact Finset.mem_union_right _ h3
    have hcomp : Finset.univ \ (((F 1 ∪ F 2 ∪ F 3) \ (I 2 ∪ I 3)) ∪ (Finset.univ \ (F 1 ∪ F 2 ∪ F 3))) =
        I 2 ∪ I 3 := sdiff_compl_eq6 hsub
    rw [← Equiv.sum_comp (equivSub6 D hcomp).symm,
      ← Equiv.sum_comp (splitDisj6 (hIdisj 2 3 (by decide))).symm, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _
    rw [patch6_equivSub hcomp, patch6_union (hIdisj 2 3 (by decide))]
    have hd12_3 : Disjoint (F 1 ∪ F 2) (F 3) :=
      Finset.disjoint_union_left.mpr ⟨hFdisj 1 3 (by decide), hFdisj 2 3 (by decide)⟩
    have hl12_3 : NoCrossLatent G (F 1 ∪ F 2) (F 3) :=
      noCrossLatent_union_left6 (hFlat 1 3 (by decide)) (hFlat 2 3 (by decide))
    rw [M.Q_union_of_no_cross_confounder hd12_3 hl12_3,
      M.Q_union_of_no_cross_confounder (hFdisj 1 2 (by decide)) (hFlat 1 2 (by decide))]
    have hout : ∀ w ∉ P_T \ X_T, patch6 (I 2) x2 (patch6 (I 3) x3 o0) w = obs w := fun w hw => by
      rw [patch6_notMem x2 _ (fun h => hw (hI_sub_W 2 h)),
          patch6_notMem x3 _ (fun h => hw (hI_sub_W 3 h))]
      simp only [o0]
      rw [patch6_notMem x1 _ (fun h => hw (hI_sub_W 1 h)),
          patch6_notMem x4 _ (fun h => hw (hI_sub_W 4 h))]
    congr 1
    · congr 1
      · refine (hmat_eq M 1 2 rfl x1 x2 _ ?_ (fun w hw => patch6_mem x2 _ hw) hout).symm
        intro w hw
        rw [patch6_notMem x2 _ (Finset.disjoint_left.mp (hIdisj 1 2 (by decide)) hw),
            patch6_notMem x3 _ (Finset.disjoint_left.mp (hIdisj 1 3 (by decide)) hw)]
        simp only [o0]; rw [patch6_mem x1 _ hw]
      · refine (hmat_eq M 2 3 rfl x2 x3 _ (fun w hw => patch6_mem x2 _ hw) ?_ hout).symm
        intro w hw
        rw [patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 3 (by decide)) hw),
            patch6_mem x3 _ hw]
    · refine (hmat_eq M 3 4 rfl x3 x4 _ ?_ ?_ hout).symm
      · intro w hw
        rw [patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 3 (by decide)) hw),
            patch6_mem x3 _ hw]
      · intro w hw
        rw [patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 4 (by decide)) hw),
            patch6_notMem x3 _ (Finset.disjoint_right.mp (hIdisj 3 4 (by decide)) hw)]
        simp only [o0]
        rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 4 (by decide)) hw),
            patch6_mem x4 _ hw]
  -- 4-factor product `M₅ * M₀ * M₁ * M₂`
  have hprod4 : ∀ (M : CausalModel G D) (x5 : T 5) (x3 : T 3),
      (mat M 5 0 * mat M 0 1 * mat M 1 2 * mat M 2 3) x5 x3 =
      M.QXY ((F 5 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2)) (Finset.univ \ (F 5 ∪ F 0 ∪ F 1 ∪ F 2))
        (patch6 (I 5) x5 (patch6 (I 3) x3 obs)) := by
    intro M x5 x3
    set F4 := F 5 ∪ F 0 ∪ F 1 ∪ F 2
    set I3 := I 0 ∪ I 1 ∪ I 2
    set o0 := patch6 (I 5) x5 (patch6 (I 3) x3 obs)
    rw [QXY_sum_patch6, compl_compl']
    have hsub : I3 ⊆ F4 := by
      intro w hw; simp only [I3, F4, Finset.mem_union] at hw ⊢
      rcases hw with (h0 | h1) | h2
      · rcases Finset.mem_union.mp (hIsub 5 h0) with h | h <;> tauto
      · rcases Finset.mem_union.mp (hIsub 0 h1) with h | h <;> tauto
      · rcases Finset.mem_union.mp (hIsub 1 h2) with h | h <;> tauto
    have hcomp : Finset.univ \ ((F4 \ I3) ∪ (Finset.univ \ F4)) = I3 := sdiff_compl_eq6 hsub
    have hd01 : Disjoint (I 0) (I 1) := hIdisj 0 1 (by decide)
    have hd01_2 : Disjoint (I 0 ∪ I 1) (I 2) :=
      Finset.disjoint_union_left.mpr ⟨hIdisj 0 2 (by decide), hIdisj 1 2 (by decide)⟩
    rw [← Equiv.sum_comp (equivSub6 D hcomp).symm,
      ← Equiv.sum_comp (splitDisj6 hd01_2).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (splitDisj6 hd01).symm, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x1
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x0 _
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    rw [patch6_equivSub hcomp, patch6_union hd01_2, patch6_union hd01]
    have hd50 : Disjoint (F 5) (F 0) := hFdisj 5 0 (by decide)
    have hd50_1 : Disjoint (F 5 ∪ F 0) (F 1) :=
      Finset.disjoint_union_left.mpr ⟨hFdisj 5 1 (by decide), hFdisj 0 1 (by decide)⟩
    have hd501_2 : Disjoint (F 5 ∪ F 0 ∪ F 1) (F 2) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hFdisj 5 2 (by decide), hFdisj 0 2 (by decide)⟩,
         hFdisj 1 2 (by decide)⟩
    have hl50_1 : NoCrossLatent G (F 5 ∪ F 0) (F 1) :=
      noCrossLatent_union_left6 (hFlat 5 1 (by decide)) (hFlat 0 1 (by decide))
    have hl501_2 : NoCrossLatent G (F 5 ∪ F 0 ∪ F 1) (F 2) :=
      noCrossLatent_union_left6
        (noCrossLatent_union_left6 (hFlat 5 2 (by decide)) (hFlat 0 2 (by decide)))
        (hFlat 1 2 (by decide))
    show mat M 5 0 x5 x0 * mat M 0 1 x0 x1 * mat M 1 2 x1 x2 * mat M 2 3 x2 x3 =
      M.Q (F 5 ∪ F 0 ∪ F 1 ∪ F 2) (patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2 o0)))
    rw [M.Q_union_of_no_cross_confounder hd501_2 hl501_2,
      M.Q_union_of_no_cross_confounder hd50_1 hl50_1,
      M.Q_union_of_no_cross_confounder hd50 (hFlat 5 0 (by decide))]
    have hout : ∀ w ∉ P_T \ X_T,
        patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2 o0)) w = obs w := fun w hw => by
      rw [patch6_notMem x0 _ (fun h => hw (hI_sub_W 0 h)),
          patch6_notMem x1 _ (fun h => hw (hI_sub_W 1 h)),
          patch6_notMem x2 _ (fun h => hw (hI_sub_W 2 h))]
      simp only [o0]
      rw [patch6_notMem x5 _ (fun h => hw (hI_sub_W 5 h)),
          patch6_notMem x3 _ (fun h => hw (hI_sub_W 3 h))]
    congr 1
    · congr 1
      · congr 1
        · refine (hmat_eq M 5 0 rfl x5 x0 _ ?_ (fun w hw => patch6_mem x0 _ hw) hout).symm
          intro w hw
          rw [patch6_notMem x0 _ (Finset.disjoint_left.mp (hIdisj 5 0 (by decide)) hw),
              patch6_notMem x1 _ (Finset.disjoint_left.mp (hIdisj 5 1 (by decide)) hw),
              patch6_notMem x2 _ (Finset.disjoint_left.mp (hIdisj 5 2 (by decide)) hw)]
          simp only [o0]; rw [patch6_mem x5 _ hw]
        · refine (hmat_eq M 0 1 rfl x0 x1 _ (fun w hw => patch6_mem x0 _ hw) ?_ hout).symm
          intro w hw
          rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 1 (by decide)) hw),
              patch6_mem x1 _ hw]
      · refine (hmat_eq M 1 2 rfl x1 x2 _ ?_ ?_ hout).symm
        · intro w hw
          rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 1 (by decide)) hw),
              patch6_mem x1 _ hw]
        · intro w hw
          rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 2 (by decide)) hw),
              patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 2 (by decide)) hw),
              patch6_mem x2 _ hw]
    · refine (hmat_eq M 2 3 rfl x2 x3 _ ?_ ?_ hout).symm
      · intro w hw
        rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 2 (by decide)) hw),
            patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 2 (by decide)) hw),
            patch6_mem x2 _ hw]
      · intro w hw
        rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 3 (by decide)) hw),
            patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 3 (by decide)) hw),
            patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 3 (by decide)) hw)]
        simp only [o0]
        rw [patch6_notMem x5 _ (Finset.disjoint_right.mp (hIdisj 5 3 (by decide)) hw),
            patch6_mem x3 _ hw]
  -- Generic 5-factor contiguous cyclic product `M_{r0} * M_{r1} * M_{r2} * M_{r3} * M_{r4}`
  have hprod5 : ∀ (M : CausalModel G D) (r0 r1 r2 r3 r4 r5 : Fin 6)
      (hr1 : r1 = r0 + 1) (hr2 : r2 = r1 + 1) (hr3 : r3 = r2 + 1)
      (hr4 : r4 = r3 + 1) (hr5 : r5 = r4 + 1)
      (xa : T r0) (xb : T r5),
      (mat M r0 r1 * mat M r1 r2 * mat M r2 r3 * mat M r3 r4 * mat M r4 r5) xa xb =
      M.QXY ((F r0 ∪ F r1 ∪ F r2 ∪ F r3 ∪ F r4) \ (I r1 ∪ I r2 ∪ I r3 ∪ I r4))
        (Finset.univ \ (F r0 ∪ F r1 ∪ F r2 ∪ F r3 ∪ F r4))
        (patch6 (I r0) xa (patch6 (I r5) xb obs)) := by
    intro M r0 r1 r2 r3 r4 r5 hr1 hr2 hr3 hr4 hr5 xa xb
    set F5 := F r0 ∪ F r1 ∪ F r2 ∪ F r3 ∪ F r4
    set I4 := I r1 ∪ I r2 ∪ I r3 ∪ I r4
    set o0 := patch6 (I r0) xa (patch6 (I r5) xb obs)
    have hne : ∀ a b : Fin 6,
        (a = r0 ∨ a = r1 ∨ a = r2 ∨ a = r3 ∨ a = r4 ∨ a = r5) → True := fun _ _ _ => trivial
    have h01 : r0 ≠ r1 := by subst hr1; fin_cases r0 <;> decide
    have h02' : r0 ≠ r2 := by subst hr2; subst hr1; fin_cases r0 <;> decide
    have h03 : r0 ≠ r3 := by subst hr3; subst hr2; subst hr1; fin_cases r0 <;> decide
    have h04 : r0 ≠ r4 := by subst hr4; subst hr3; subst hr2; subst hr1; fin_cases r0 <;> decide
    have h05' : r0 ≠ r5 := by subst hr5; subst hr4; subst hr3; subst hr2; subst hr1; fin_cases r0 <;> decide
    have h12 : r1 ≠ r2 := by subst hr2; fin_cases r1 <;> decide
    have h13' : r1 ≠ r3 := by subst hr3; subst hr2; fin_cases r1 <;> decide
    have h14 : r1 ≠ r4 := by subst hr4; subst hr3; subst hr2; fin_cases r1 <;> decide
    have h15 : r1 ≠ r5 := by subst hr5; subst hr4; subst hr3; subst hr2; fin_cases r1 <;> decide
    have h23 : r2 ≠ r3 := by subst hr3; fin_cases r2 <;> decide
    have h24 : r2 ≠ r4 := by subst hr4; subst hr3; fin_cases r2 <;> decide
    have h25' : r2 ≠ r5 := by subst hr5; subst hr4; subst hr3; fin_cases r2 <;> decide
    have h34 : r3 ≠ r4 := by subst hr4; fin_cases r3 <;> decide
    have h35 : r3 ≠ r5 := by subst hr5; subst hr4; fin_cases r3 <;> decide
    have h45' : r4 ≠ r5 := by subst hr5; fin_cases r4 <;> decide
    rw [QXY_sum_patch6, compl_compl']
    have hsub : I4 ⊆ F5 := by
      intro w hw; simp only [I4, F5, Finset.mem_union] at hw ⊢
      rcases hw with ((hw1 | hw2) | hw3) | hw4
      · have := hr1 ▸ hIsub r0; rcases Finset.mem_union.mp (this hw1) with h | h <;> tauto
      · have := hr2 ▸ hIsub r1; rcases Finset.mem_union.mp (this hw2) with h | h <;> tauto
      · have := hr3 ▸ hIsub r2; rcases Finset.mem_union.mp (this hw3) with h | h <;> tauto
      · have := hr4 ▸ hIsub r3; rcases Finset.mem_union.mp (this hw4) with h | h <;> tauto
    have hcomp : Finset.univ \ ((F5 \ I4) ∪ (Finset.univ \ F5)) = I4 := sdiff_compl_eq6 hsub
    have hd12 : Disjoint (I r1) (I r2) := hIdisj r1 r2 h12
    have hd12_3 : Disjoint (I r1 ∪ I r2) (I r3) :=
      Finset.disjoint_union_left.mpr ⟨hIdisj r1 r3 h13', hIdisj r2 r3 h23⟩
    have hd123_4 : Disjoint (I r1 ∪ I r2 ∪ I r3) (I r4) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hIdisj r1 r4 h14, hIdisj r2 r4 h24⟩, hIdisj r3 r4 h34⟩
    rw [← Equiv.sum_comp (equivSub6 D hcomp).symm,
      ← Equiv.sum_comp (splitDisj6 hd123_4).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (splitDisj6 hd12_3).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (splitDisj6 hd12).symm, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    -- Reorder nested sums from `(x4, x3, x2, x1)` to `(x1, x2, x3, x4)`
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x3
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x3; arg 2; ext x2
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x2
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _
    apply Finset.sum_congr rfl; intro x4 _
    rw [patch6_equivSub hcomp, patch6_union hd123_4, patch6_union hd12_3, patch6_union hd12]
    have hdF01 : Disjoint (F r0) (F r1) := hFdisj r0 r1 h01
    have hdF01_2 : Disjoint (F r0 ∪ F r1) (F r2) :=
      Finset.disjoint_union_left.mpr ⟨hFdisj r0 r2 h02', hFdisj r1 r2 h12⟩
    have hdF012_3 : Disjoint (F r0 ∪ F r1 ∪ F r2) (F r3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hFdisj r0 r3 h03, hFdisj r1 r3 h13'⟩, hFdisj r2 r3 h23⟩
    have hdF0123_4 : Disjoint (F r0 ∪ F r1 ∪ F r2 ∪ F r3) (F r4) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hFdisj r0 r4 h04, hFdisj r1 r4 h14⟩, hFdisj r2 r4 h24⟩,
         hFdisj r3 r4 h34⟩
    have hlF01_2 : NoCrossLatent G (F r0 ∪ F r1) (F r2) :=
      noCrossLatent_union_left6 (hFlat r0 r2 h02') (hFlat r1 r2 h12)
    have hlF012_3 : NoCrossLatent G (F r0 ∪ F r1 ∪ F r2) (F r3) :=
      noCrossLatent_union_left6
        (noCrossLatent_union_left6 (hFlat r0 r3 h03) (hFlat r1 r3 h13'))
        (hFlat r2 r3 h23)
    have hlF0123_4 : NoCrossLatent G (F r0 ∪ F r1 ∪ F r2 ∪ F r3) (F r4) :=
      noCrossLatent_union_left6
        (noCrossLatent_union_left6
          (noCrossLatent_union_left6 (hFlat r0 r4 h04) (hFlat r1 r4 h14))
          (hFlat r2 r4 h24))
        (hFlat r3 r4 h34)
    show mat M r0 r1 xa x1 * mat M r1 r2 x1 x2 * mat M r2 r3 x2 x3 * mat M r3 r4 x3 x4 *
        mat M r4 r5 x4 xb =
      M.Q (F r0 ∪ F r1 ∪ F r2 ∪ F r3 ∪ F r4)
        (patch6 (I r1) x1 (patch6 (I r2) x2 (patch6 (I r3) x3 (patch6 (I r4) x4 o0))))
    rw [M.Q_union_of_no_cross_confounder hdF0123_4 hlF0123_4,
      M.Q_union_of_no_cross_confounder hdF012_3 hlF012_3,
      M.Q_union_of_no_cross_confounder hdF01_2 hlF01_2,
      M.Q_union_of_no_cross_confounder hdF01 (hFlat r0 r1 h01)]
    have hout : ∀ w ∉ P_T \ X_T,
        patch6 (I r1) x1 (patch6 (I r2) x2 (patch6 (I r3) x3 (patch6 (I r4) x4 o0))) w = obs w :=
      fun w hw => by
        rw [patch6_notMem x1 _ (fun h => hw (hI_sub_W r1 h)),
            patch6_notMem x2 _ (fun h => hw (hI_sub_W r2 h)),
            patch6_notMem x3 _ (fun h => hw (hI_sub_W r3 h)),
            patch6_notMem x4 _ (fun h => hw (hI_sub_W r4 h))]
        simp only [o0]
        rw [patch6_notMem xa _ (fun h => hw (hI_sub_W r0 h)),
            patch6_notMem xb _ (fun h => hw (hI_sub_W r5 h))]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine (hmat_eq M r0 r1 hr1 xa x1 _ ?_ (fun w hw => patch6_mem x1 _ hw) hout).symm
            intro w hw
            rw [patch6_notMem x1 _ (Finset.disjoint_left.mp (hIdisj r0 r1 h01) hw),
                patch6_notMem x2 _ (Finset.disjoint_left.mp (hIdisj r0 r2 h02') hw),
                patch6_notMem x3 _ (Finset.disjoint_left.mp (hIdisj r0 r3 h03) hw),
                patch6_notMem x4 _ (Finset.disjoint_left.mp (hIdisj r0 r4 h04) hw)]
            simp only [o0]; rw [patch6_mem xa _ hw]
          · refine (hmat_eq M r1 r2 hr2 x1 x2 _ (fun w hw => patch6_mem x1 _ hw) ?_ hout).symm
            intro w hw
            rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj r1 r2 h12) hw),
                patch6_mem x2 _ hw]
        · refine (hmat_eq M r2 r3 hr3 x2 x3 _ ?_ ?_ hout).symm
          · intro w hw
            rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj r1 r2 h12) hw),
                patch6_mem x2 _ hw]
          · intro w hw
            rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj r1 r3 h13') hw),
                patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj r2 r3 h23) hw),
                patch6_mem x3 _ hw]
      · refine (hmat_eq M r3 r4 hr4 x3 x4 _ ?_ ?_ hout).symm
        · intro w hw
          rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj r1 r3 h13') hw),
              patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj r2 r3 h23) hw),
              patch6_mem x3 _ hw]
        · intro w hw
          rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj r1 r4 h14) hw),
              patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj r2 r4 h24) hw),
              patch6_notMem x3 _ (Finset.disjoint_right.mp (hIdisj r3 r4 h34) hw),
              patch6_mem x4 _ hw]
    · refine (hmat_eq M r4 r5 hr5 x4 xb _ ?_ ?_ hout).symm
      · intro w hw
        rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj r1 r4 h14) hw),
            patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj r2 r4 h24) hw),
            patch6_notMem x3 _ (Finset.disjoint_right.mp (hIdisj r3 r4 h34) hw),
            patch6_mem x4 _ hw]
      · intro w hw
        rw [patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj r1 r5 h15) hw),
            patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj r2 r5 h25') hw),
            patch6_notMem x3 _ (Finset.disjoint_right.mp (hIdisj r3 r5 h35) hw),
            patch6_notMem x4 _ (Finset.disjoint_right.mp (hIdisj r4 r5 h45') hw)]
        simp only [o0]
        rw [patch6_notMem xa _ (Finset.disjoint_right.mp (hIdisj r0 r5 h05') hw),
            patch6_mem xb _ hw]
  -- Full 6-cycle trace `Tr(M₀ * M₁ * M₂ * M₃ * M₄ * M₅) = M.QXY X_T (univ \ P_T) obs`
  have htrace : ∀ (M : CausalModel G D),
      (mat M 0 1 * mat M 1 2 * mat M 2 3 * mat M 3 4 * mat M 4 5 * mat M 5 0).trace =
      M.QXY X_T (Finset.univ \ P_T) obs := by
    intro M
    rw [QXY_sum_patch6, compl_compl']
    have hcomp : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 ∪ I 5 := by
      rw [hIp]; ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hwX : w ∈ X_T
      · simp [hwX]
      · by_cases hwP : w ∈ P_T <;> simp [hwX, hwP]
    have hd01 : Disjoint (I 0) (I 1) := hIdisj 0 1 (by decide)
    have hd01_2 : Disjoint (I 0 ∪ I 1) (I 2) :=
      Finset.disjoint_union_left.mpr ⟨hIdisj 0 2 (by decide), hIdisj 1 2 (by decide)⟩
    have hd012_3 : Disjoint (I 0 ∪ I 1 ∪ I 2) (I 3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hIdisj 0 3 (by decide), hIdisj 1 3 (by decide)⟩,
         hIdisj 2 3 (by decide)⟩
    have hd0123_4 : Disjoint (I 0 ∪ I 1 ∪ I 2 ∪ I 3) (I 4) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hIdisj 0 4 (by decide), hIdisj 1 4 (by decide)⟩,
           hIdisj 2 4 (by decide)⟩, hIdisj 3 4 (by decide)⟩
    have hd01234_5 : Disjoint (I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4) (I 5) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hIdisj 0 5 (by decide), hIdisj 1 5 (by decide)⟩,
             hIdisj 2 5 (by decide)⟩, hIdisj 3 5 (by decide)⟩, hIdisj 4 5 (by decide)⟩
    rw [← Equiv.sum_comp (equivSub6 D hcomp).symm,
      ← Equiv.sum_comp (splitDisj6 hd01234_5).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (splitDisj6 hd0123_4).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (splitDisj6 hd012_3).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (splitDisj6 hd01_2).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (splitDisj6 hd01).symm, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    -- Reorder inner sums `(x5, x4, x3, x2, x1)` under outer `x0` to `(x0, x1, x2, x3, x4, x5)`
    conv_lhs =>
      arg 2; ext x0
      rw [Finset.sum_comm]
      arg 2; ext x4; rw [Finset.sum_comm]
      arg 2; ext x3; rw [Finset.sum_comm]
      arg 2; ext x2; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x0; rw [Finset.sum_comm]
      arg 2; ext x3; rw [Finset.sum_comm]
      arg 2; ext x2; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x0; rw [Finset.sum_comm]
      arg 2; ext x2; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x0; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x0 _
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _
    apply Finset.sum_congr rfl; intro x4 _
    apply Finset.sum_congr rfl; intro x5 _
    rw [patch6_equivSub hcomp, patch6_union hd01234_5, patch6_union hd0123_4,
      patch6_union hd012_3, patch6_union hd01_2, patch6_union hd01, ← hFp]
    have hdF01 : Disjoint (F 0) (F 1) := hFdisj 0 1 (by decide)
    have hdF01_2 : Disjoint (F 0 ∪ F 1) (F 2) :=
      Finset.disjoint_union_left.mpr ⟨hFdisj 0 2 (by decide), hFdisj 1 2 (by decide)⟩
    have hdF012_3 : Disjoint (F 0 ∪ F 1 ∪ F 2) (F 3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hFdisj 0 3 (by decide), hFdisj 1 3 (by decide)⟩,
         hFdisj 2 3 (by decide)⟩
    have hdF0123_4 : Disjoint (F 0 ∪ F 1 ∪ F 2 ∪ F 3) (F 4) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hFdisj 0 4 (by decide), hFdisj 1 4 (by decide)⟩,
           hFdisj 2 4 (by decide)⟩, hFdisj 3 4 (by decide)⟩
    have hdF01234_5 : Disjoint (F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4) (F 5) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hFdisj 0 5 (by decide), hFdisj 1 5 (by decide)⟩,
             hFdisj 2 5 (by decide)⟩, hFdisj 3 5 (by decide)⟩, hFdisj 4 5 (by decide)⟩
    have hlF01_2 : NoCrossLatent G (F 0 ∪ F 1) (F 2) :=
      noCrossLatent_union_left6 (hFlat 0 2 (by decide)) (hFlat 1 2 (by decide))
    have hlF012_3 : NoCrossLatent G (F 0 ∪ F 1 ∪ F 2) (F 3) :=
      noCrossLatent_union_left6
        (noCrossLatent_union_left6 (hFlat 0 3 (by decide)) (hFlat 1 3 (by decide)))
        (hFlat 2 3 (by decide))
    have hlF0123_4 : NoCrossLatent G (F 0 ∪ F 1 ∪ F 2 ∪ F 3) (F 4) :=
      noCrossLatent_union_left6
        (noCrossLatent_union_left6
          (noCrossLatent_union_left6 (hFlat 0 4 (by decide)) (hFlat 1 4 (by decide)))
          (hFlat 2 4 (by decide)))
        (hFlat 3 4 (by decide))
    have hlF01234_5 : NoCrossLatent G (F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4) (F 5) :=
      noCrossLatent_union_left6
        (noCrossLatent_union_left6
          (noCrossLatent_union_left6
            (noCrossLatent_union_left6 (hFlat 0 5 (by decide)) (hFlat 1 5 (by decide)))
            (hFlat 2 5 (by decide)))
          (hFlat 3 5 (by decide)))
        (hFlat 4 5 (by decide))
    rw [M.Q_union_of_no_cross_confounder hdF01234_5 hlF01234_5,
      M.Q_union_of_no_cross_confounder hdF0123_4 hlF0123_4,
      M.Q_union_of_no_cross_confounder hdF012_3 hlF012_3,
      M.Q_union_of_no_cross_confounder hdF01_2 hlF01_2,
      M.Q_union_of_no_cross_confounder hdF01 (hFlat 0 1 (by decide))]
    have hout : ∀ w ∉ P_T \ X_T,
        patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2
          (patch6 (I 3) x3 (patch6 (I 4) x4 (patch6 (I 5) x5 obs))))) w = obs w := fun w hw => by
      rw [patch6_notMem x0 _ (fun h => hw (hI_sub_W 0 h)),
          patch6_notMem x1 _ (fun h => hw (hI_sub_W 1 h)),
          patch6_notMem x2 _ (fun h => hw (hI_sub_W 2 h)),
          patch6_notMem x3 _ (fun h => hw (hI_sub_W 3 h)),
          patch6_notMem x4 _ (fun h => hw (hI_sub_W 4 h)),
          patch6_notMem x5 _ (fun h => hw (hI_sub_W 5 h))]
    have hm0 : ∀ w (hw : w ∈ I 0),
        patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2
          (patch6 (I 3) x3 (patch6 (I 4) x4 (patch6 (I 5) x5 obs))))) w = x0 ⟨w, hw⟩ :=
      fun w hw => patch6_mem x0 _ hw
    have hm1 : ∀ w (hw : w ∈ I 1),
        patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2
          (patch6 (I 3) x3 (patch6 (I 4) x4 (patch6 (I 5) x5 obs))))) w = x1 ⟨w, hw⟩ :=
      fun w hw => by
        rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 1 (by decide)) hw),
            patch6_mem x1 _ hw]
    have hm2 : ∀ w (hw : w ∈ I 2),
        patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2
          (patch6 (I 3) x3 (patch6 (I 4) x4 (patch6 (I 5) x5 obs))))) w = x2 ⟨w, hw⟩ :=
      fun w hw => by
        rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 2 (by decide)) hw),
            patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 2 (by decide)) hw),
            patch6_mem x2 _ hw]
    have hm3 : ∀ w (hw : w ∈ I 3),
        patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2
          (patch6 (I 3) x3 (patch6 (I 4) x4 (patch6 (I 5) x5 obs))))) w = x3 ⟨w, hw⟩ :=
      fun w hw => by
        rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 3 (by decide)) hw),
            patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 3 (by decide)) hw),
            patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 3 (by decide)) hw),
            patch6_mem x3 _ hw]
    have hm4 : ∀ w (hw : w ∈ I 4),
        patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2
          (patch6 (I 3) x3 (patch6 (I 4) x4 (patch6 (I 5) x5 obs))))) w = x4 ⟨w, hw⟩ :=
      fun w hw => by
        rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 4 (by decide)) hw),
            patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 4 (by decide)) hw),
            patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 4 (by decide)) hw),
            patch6_notMem x3 _ (Finset.disjoint_right.mp (hIdisj 3 4 (by decide)) hw),
            patch6_mem x4 _ hw]
    have hm5 : ∀ w (hw : w ∈ I 5),
        patch6 (I 0) x0 (patch6 (I 1) x1 (patch6 (I 2) x2
          (patch6 (I 3) x3 (patch6 (I 4) x4 (patch6 (I 5) x5 obs))))) w = x5 ⟨w, hw⟩ :=
      fun w hw => by
        rw [patch6_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 5 (by decide)) hw),
            patch6_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 5 (by decide)) hw),
            patch6_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 5 (by decide)) hw),
            patch6_notMem x3 _ (Finset.disjoint_right.mp (hIdisj 3 5 (by decide)) hw),
            patch6_notMem x4 _ (Finset.disjoint_right.mp (hIdisj 4 5 (by decide)) hw),
            patch6_mem x5 _ hw]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · exact (hmat_eq M 0 1 rfl x0 x1 _ hm0 hm1 hout).symm
            · exact (hmat_eq M 1 2 rfl x1 x2 _ hm1 hm2 hout).symm
          · exact (hmat_eq M 2 3 rfl x2 x3 _ hm2 hm3 hout).symm
        · exact (hmat_eq M 3 4 rfl x3 x4 _ hm3 hm4 hout).symm
      · exact (hmat_eq M 4 5 rfl x4 x5 _ hm4 hm5 hout).symm
    · exact (hmat_eq M 5 0 rfl x5 x0 _ hm5 hm0 hout).symm
  -- Apply `cyclic6_wrap_nilpotent_trace_eq`!
  rw [← htrace M₁, ← htrace M₂]
  refine cyclic6_wrap_nilpotent_trace_eq
    (mat M₁ 0 1) (mat M₂ 0 1) (mat M₁ 1 2) (mat M₂ 1 2)
    (mat M₁ 2 3) (mat M₂ 2 3) (mat M₁ 3 4) (mat M₂ 3 4)
    (mat M₁ 4 5) (mat M₂ 4 5) (mat M₁ 5 0) (mat M₂ 5 0)
    ?_ ?_ ?_ ?_ ?_ ?_
  · ext x0 x2; rw [hprod2 M₁, hprod2 M₂]; exact h02 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x0 x5; rw [hprod5 M₁ 0 1 2 3 4 5 rfl rfl rfl rfl rfl,
      hprod5 M₂ 0 1 2 3 4 5 rfl rfl rfl rfl rfl]; exact h05 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x1 x4; rw [hprod3 M₁, hprod3 M₂]; exact h13 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x2 x1; rw [hprod5 M₁ 2 3 4 5 0 1 rfl rfl rfl rfl rfl,
      hprod5 M₂ 2 3 4 5 0 1 rfl rfl rfl rfl rfl]; exact h25 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x4 x3; rw [hprod5 M₁ 4 5 0 1 2 3 rfl rfl rfl rfl rfl,
      hprod5 M₂ 4 5 0 1 2 3 rfl rfl rfl rfl rfl]; exact h45 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x5 x3; rw [hprod4 M₁, hprod4 M₂]; exact h54 D M₁ M₂ hpos₁ hpos₂ heq _

end ADMGCyclic6Nilp

/-! ### Part 2: Concrete 7-Node Benchmarks `G7_Cycle6` & `G7_Cycle6_conf` (`0 ↔ 6`) -/

section Benchmarks7

/-- Directed edges of the 7-node 6-cycle witness `G7_Cycle6`:
`0→1, 1→2, 2→3, 3→4, 4→5, 5→6, 0→6`. -/
def g7Cycle6Dir (u v : Fin 7) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) ||
  (u == 3 && v == 4) || (u == 4 && v == 5) || (u == 5 && v == 6) || (u == 0 && v == 6)

private lemma g7Cycle6_acyclic :
    ∀ v : Fin 7, ¬ Relation.TransGen (fun a b => g7Cycle6Dir a b = true) v v := by
  intro v h
  have hedge : ∀ a b : Fin 7, g7Cycle6Dir a b = true → a.val < b.val := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hlt : ∀ a b : Fin 7, Relation.TransGen (fun x y => g7Cycle6Dir x y = true) a b →
      a.val < b.val := by
    intro a b hp; induction hp with
    | single hab => exact hedge _ _ hab
    | tail _ hab ih => exact lt_trans ih (hedge _ _ hab)
  exact lt_irrefl _ (hlt v v h)

/-- 7-node Markovian DAG `G7_Cycle6`: `0→1→2→3→4→5→6` and `0→6`. -/
def G7_Cycle6 : SemiMarkovianGraph (Fin 7) Empty where
  dir u v := g7Cycle6Dir u v = true
  decDir u v := inferInstanceAs (Decidable (g7Cycle6Dir u v = true))
  acyclic := g7Cycle6_acyclic
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- 7-node Confounded ADMG `G7_Cycle6_conf`: `G7_Cycle6` plus bidirected edge `0 ↔ 6`. -/
def G7_Cycle6_conf : SemiMarkovianGraph (Fin 7) Unit where
  dir u v := g7Cycle6Dir u v = true
  decDir u v := inferInstanceAs (Decidable (g7Cycle6Dir u v = true))
  acyclic := g7Cycle6_acyclic
  uChild₁ _ := 0
  uChild₂ _ := 6
  uChild_ne _ := by decide

/-- The 6 partial-scope premises `S_Cycle6` on `Fin 7`:
- `P1 = ({2}, {0,3,4,5,6})` (`M₀ M₁`, arc `(0, 2)`)
- `P2 = ({5}, {0,6})` (`M₀ M₁ M₂ M₃ M₄`, arc `(0, 5)`)
- `P3 = ({4}, {0,1,5,6})` (`M₁ M₂ M₃`, arc `(1, 3)`)
- `P4 = ({1,6}, {2})` (`M₂ M₃ M₄ M₅ M₀`, arc `(2, 5)`)
- `P5 = ({3,6}, {4})` (`M₄ M₅ M₀ M₁ M₂`, arc `(4, 5)`)
- `P6 = ({3,6}, {4,5})` (`M₅ M₀ M₁ M₂`, arc `(5, 4)`). -/
def S_Cycle6 : Finset (Finset (Fin 7) × Finset (Fin 7)) :=
  { ({2}, {0, 3, 4, 5, 6}),
    ({5}, {0, 6}),
    ({4}, {0, 1, 5, 6}),
    ({1, 6}, {2}),
    ({3, 6}, {4}),
    ({3, 6}, {4, 5}) }

/-- **HEADLINE THEOREM 2 (`g7_cycle6_target_PGIdentifiable`):**
On the 7-node Markovian DAG `G7_Cycle6`, `S_Cycle6` uniquely identifies `P(6) = Q({6}, ∅)`
over ALL finite domains! -/
theorem g7_cycle6_target_PGIdentifiable :
    PGIdentifiable G7_Cycle6 S_Cycle6 {6} ∅ := by
  have hP : (∅ : Finset (Fin 7)) = Finset.univ \ Finset.univ := by decide
  rw [hP]
  let F : Fin 6 → Finset (Fin 7) := ![{1}, {2}, {3}, {4}, {5}, {0, 6}]
  let I : Fin 6 → Finset (Fin 7) := ![{0}, {1}, {2}, {3}, {4}, {5}]
  have hmem : ∀ p ∈ S_Cycle6, PGIdentifiable G7_Cycle6 S_Cycle6 p.1 p.2 :=
    fun p hp _ _ _ _ _ heq obs => heq p hp obs
  refine admgCyclic6Nilp_PGIdentifiable (G := G7_Cycle6) (𝒟 := S_Cycle6)
    (X_T := {6}) (P_T := Finset.univ) F I
    (by decide) (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun _ _ _ u => u.elim)
    (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun r => by fin_cases r <;> decide)
    (fun r => by fin_cases r <;> decide)
    ?_ ?_ ?_ ?_ ?_ ?_
  · convert hmem ({2}, {0, 3, 4, 5, 6}) (by decide) using 1 <;> decide
  · convert hmem ({5}, {0, 6}) (by decide) using 1 <;> decide
  · convert hmem ({4}, {0, 1, 5, 6}) (by decide) using 1 <;> decide
  · convert hmem ({1, 6}, {2}) (by decide) using 1 <;> decide
  · convert hmem ({3, 6}, {4}) (by decide) using 1 <;> decide
  · convert hmem ({3, 6}, {4, 5}) (by decide) using 1 <;> decide

/-- **HEADLINE THEOREM 3 (`g7_cycle6_conf_target_PGIdentifiable`):**
The exact same 6 premises `S_Cycle6` ALSO uniquely identify `P(6) = Q({6}, ∅)` on the
confounded 7-node ADMG `G7_Cycle6_conf` (with bidirected edge `0 ↔ 6`)! -/
theorem g7_cycle6_conf_target_PGIdentifiable :
    PGIdentifiable G7_Cycle6_conf S_Cycle6 {6} ∅ := by
  have hP : (∅ : Finset (Fin 7)) = Finset.univ \ Finset.univ := by decide
  rw [hP]
  let F : Fin 6 → Finset (Fin 7) := ![{1}, {2}, {3}, {4}, {5}, {0, 6}]
  let I : Fin 6 → Finset (Fin 7) := ![{0}, {1}, {2}, {3}, {4}, {5}]
  have hmem : ∀ p ∈ S_Cycle6, PGIdentifiable G7_Cycle6_conf S_Cycle6 p.1 p.2 :=
    fun p hp _ _ _ _ _ heq obs => heq p hp obs
  refine admgCyclic6Nilp_PGIdentifiable (G := G7_Cycle6_conf) (𝒟 := S_Cycle6)
    (X_T := {6}) (P_T := Finset.univ) F I
    (by decide) (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun r s hne u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ => by
      have ha' : a = 0 ∨ a = 6 := by
        rcases hua with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hb' : b = 0 ∨ b = 6 := by
        rcases hub with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hr5 : r = 5 := by
        by_contra h; fin_cases r <;> (try exact absurd rfl h) <;>
          rcases ha' with rfl | rfl <;> simp [F] at ha
      have hs5 : s = 5 := by
        by_contra h; fin_cases s <;> (try exact absurd rfl h) <;>
          rcases hb' with rfl | rfl <;> simp [F] at hb
      exact hne (hr5.trans hs5.symm))
    (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun r => by fin_cases r <;> decide)
    (fun r => by fin_cases r <;> decide)
    ?_ ?_ ?_ ?_ ?_ ?_
  · convert hmem ({2}, {0, 3, 4, 5, 6}) (by decide) using 1 <;> decide
  · convert hmem ({5}, {0, 6}) (by decide) using 1 <;> decide
  · convert hmem ({4}, {0, 1, 5, 6}) (by decide) using 1 <;> decide
  · convert hmem ({1, 6}, {2}) (by decide) using 1 <;> decide
  · convert hmem ({3, 6}, {4}) (by decide) using 1 <;> decide
  · convert hmem ({3, 6}, {4, 5}) (by decide) using 1 <;> decide

end Benchmarks7

/-! ### Part 3: Pure Computable `Bool`-7-Tuple Algebra `B7` (Zero `Classical`, Zero `native_decide`) -/

section B7Core

/-- Compact 7-bit Boolean vector representing a subset of `Fin 7` for instant kernel reduction. -/
structure B7 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  deriving DecidableEq, Repr

def memB7 (v : Fin 7) (x : B7) : Bool :=
  match v with
  | ⟨0, _⟩ => x.b0
  | ⟨1, _⟩ => x.b1
  | ⟨2, _⟩ => x.b2
  | ⟨3, _⟩ => x.b3
  | ⟨4, _⟩ => x.b4
  | ⟨5, _⟩ => x.b5
  | ⟨6, _⟩ => x.b6

def emptyB7 : B7 := ⟨false, false, false, false, false, false, false⟩
def univB7 : B7 := ⟨true, true, true, true, true, true, true⟩
def x6B7 : B7 := ⟨false, false, false, false, false, false, true⟩

def interB7 (a b : B7) : B7 :=
  ⟨a.b0 && b.b0, a.b1 && b.b1, a.b2 && b.b2, a.b3 && b.b3,
   a.b4 && b.b4, a.b5 && b.b5, a.b6 && b.b6⟩

def unionB7 (a b : B7) : B7 :=
  ⟨a.b0 || b.b0, a.b1 || b.b1, a.b2 || b.b2, a.b3 || b.b3,
   a.b4 || b.b4, a.b5 || b.b5, a.b6 || b.b6⟩

def sdiffB7 (a b : B7) : B7 :=
  ⟨a.b0 && !b.b0, a.b1 && !b.b1, a.b2 && !b.b2, a.b3 && !b.b3,
   a.b4 && !b.b4, a.b5 && !b.b5, a.b6 && !b.b6⟩

def subB7 (a b : B7) : Bool :=
  (!a.b0 || b.b0) && (!a.b1 || b.b1) && (!a.b2 || b.b2) && (!a.b3 || b.b3) &&
  (!a.b4 || b.b4) && (!a.b5 || b.b5) && (!a.b6 || b.b6)

def disjB7 (a b : B7) : Bool :=
  !(a.b0 && b.b0) && !(a.b1 && b.b1) && !(a.b2 && b.b2) && !(a.b3 && b.b3) &&
  !(a.b4 && b.b4) && !(a.b5 && b.b5) && !(a.b6 && b.b6)

def parityB7 (a : B7) : Bool :=
  xor (xor (xor (xor (xor (xor a.b0 a.b1) a.b2) a.b3) a.b4) a.b5) a.b6

/-- Parents in `G7_Cycle6` (`0→1→2→3→4→5→6, 0→6`). -/
def paB7 (s : B7) : B7 :=
  ⟨s.b1 || s.b6, s.b2, s.b3, s.b4, s.b5, s.b6, false⟩

/-- Ancestors of `X` inside `P` in `G7_Cycle6` (`0→1→2→3→4→5→6, 0→6`), in 7 Boolean ops. -/
def ancB7 (P X : B7) : B7 :=
  let a6 := P.b6 && X.b6
  let a5 := P.b5 && (X.b5 || a6)
  let a4 := P.b4 && (X.b4 || a5)
  let a3 := P.b3 && (X.b3 || a4)
  let a2 := P.b2 && (X.b2 || a3)
  let a1 := P.b1 && (X.b1 || a2)
  let a0 := P.b0 && (X.b0 || a1 || a6)
  ⟨a0, a1, a2, a3, a4, a5, a6⟩

/-- `openIdx G7_Cycle6 X P U` on `B7`. -/
def openIdxB7 (X P U : B7) : B7 :=
  interB7 U (unionB7 X (paB7 (sdiffB7 P U)))

/-- Exact 17 canonical atoms `(X, ancIn P X)` derivable in `TCLevel6` on `G7_Cycle6` with `S_Cycle6`. -/
def allowedC6B7 (X A : B7) : Bool :=
  (X == ⟨false, false, false, false, false, false, false⟩ && A == ⟨false, false, false, false, false, false, false⟩) ||
  (X == ⟨false, true,  false, false, false, false, false⟩ && A == ⟨true,  true,  false, false, false, false, false⟩) ||
  (X == ⟨false, false, true,  false, false, false, false⟩ && A == ⟨false, true,  true,  false, false, false, false⟩) ||
  (X == ⟨false, false, false, false, false, false, true ⟩ && A == ⟨true,  false, false, false, false, false, true ⟩) ||
  (X == ⟨false, false, false, false, true,  false, false⟩ && A == ⟨false, false, true,  true,  true,  false, false⟩) ||
  (X == ⟨false, false, false, false, false, false, true ⟩ && A == ⟨true,  false, false, false, false, true,  true ⟩) ||
  (X == ⟨false, false, false, true,  false, false, false⟩ && A == ⟨true,  true,  true,  true,  false, false, false⟩) ||
  (X == ⟨false, false, false, false, true,  false, false⟩ && A == ⟨true,  true,  true,  true,  true,  false, false⟩) ||
  (X == ⟨false, true,  false, false, true,  false, false⟩ && A == ⟨true,  true,  true,  true,  true,  false, false⟩) ||
  (X == ⟨false, false, false, false, false, true,  false⟩ && A == ⟨false, true,  true,  true,  true,  true,  false⟩) ||
  (X == ⟨false, false, false, true,  false, false, true ⟩ && A == ⟨true,  true,  true,  true,  false, false, true ⟩) ||
  (X == ⟨false, false, false, false, true,  false, true ⟩ && A == ⟨true,  false, true,  true,  true,  false, true ⟩) ||
  (X == ⟨false, false, false, false, false, false, true ⟩ && A == ⟨true,  false, false, true,  true,  true,  true ⟩) ||
  (X == ⟨false, false, false, true,  false, false, true ⟩ && A == ⟨true,  true,  true,  true,  false, true,  true ⟩) ||
  (X == ⟨false, true,  false, false, false, false, true ⟩ && A == ⟨true,  true,  false, true,  true,  true,  true ⟩) ||
  (X == ⟨false, false, false, false, false, false, true ⟩ && A == ⟨true,  false, true,  true,  true,  true,  true ⟩) ||
  (X == ⟨false, false, false, false, true,  false, true ⟩ && A == ⟨true,  false, true,  true,  true,  true,  true ⟩)

def inv7B7 (X P : B7) : Bool :=
  allowedC6B7 (interB7 X P) (ancB7 P (interB7 X P))

def forallB1' (f : Bool → Bool) : Bool := f false && f true
def forallB2' (f : Bool → Bool → Bool) : Bool := forallB1' fun a => forallB1' fun b => f a b
def forallB3' (f : Bool → Bool → Bool → Bool) : Bool := forallB1' fun a => forallB2' fun b c => f a b c
def forallB4' (f : Bool → Bool → Bool → Bool → Bool) : Bool :=
  forallB1' fun a => forallB3' fun b c d => f a b c d
def forallB5' (f : Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  forallB1' fun a => forallB4' fun b c d e => f a b c d e

/-- Fast list-free universal quantifier over all 128 elements of `B7`. -/
def forallB7 (f : B7 → Bool) : Bool :=
  forallB2' fun b0 b1 => forallB5' fun b2 b3 b4 b5 b6 => f ⟨b0, b1, b2, b3, b4, b5, b6⟩

private lemma forallB1'_spec {f : Bool → Bool} (h : forallB1' f = true) (a : Bool) : f a = true := by
  cases a <;> simp_all [forallB1']

private lemma forallB2'_spec {f : Bool → Bool → Bool} (h : forallB2' f = true) (a b : Bool) :
    f a b = true := by
  cases a <;> cases b <;> simp_all [forallB2', forallB1']

private lemma forallB3'_spec {f : Bool → Bool → Bool → Bool} (h : forallB3' f = true) (a b c : Bool) :
    f a b c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [forallB3', forallB2', forallB1']

private lemma forallB4'_spec {f : Bool → Bool → Bool → Bool → Bool} (h : forallB4' f = true)
    (a b c d : Bool) : f a b c d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [forallB4', forallB3', forallB2', forallB1']

private lemma forallB5'_spec {f : Bool → Bool → Bool → Bool → Bool → Bool} (h : forallB5' f = true)
    (a b c d e : Bool) : f a b c d e = true := by
  exact forallB4'_spec (forallB1'_spec h a) b c d e

lemma forallB7_spec {f : B7 → Bool} (h : forallB7 f = true) (x : B7) : f x = true := by
  cases x with
  | mk b0 b1 b2 b3 b4 b5 b6 =>
    exact forallB5'_spec (forallB2'_spec h b0 b1) b2 b3 b4 b5 b6

/-- Fast cube quantifier over all 235 valid `(X, P)` pairs (`X ⊆ P` and `inv7B7 X P = true`). -/
def forallValid235 (f : B7 → B7 → Bool) : Bool :=
  -- Branch 0 (128): X = ∅, P arbitrary
  (forallB7 fun P => f emptyB7 P) &&
  -- Branch 1 (32): X = {1}, A = {0,1}
  (forallB5' fun b2 b3 b4 b5 b6 => f ⟨false, true, false, false, false, false, false⟩ ⟨true, true, b2, b3, b4, b5, b6⟩) &&
  -- Branch 2 (16): X = {2}, A = {1,2}
  (forallB4' fun b3 b4 b5 b6 => f ⟨false, false, true, false, false, false, false⟩ ⟨false, true, true, b3, b4, b5, b6⟩) &&
  -- Branch 3 (16): X = {6}, A = {0,6}
  (forallB4' fun b1 b2 b3 b4 => f ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, b4, false, true⟩) &&
  -- Branch 4 (8): X = {4}, A = {2,3,4}
  (forallB3' fun b0 b5 b6 => f ⟨false, false, false, false, true, false, false⟩ ⟨b0, false, true, true, true, b5, b6⟩) &&
  -- Branch 5 (8): X = {6}, A = {0,5,6}
  (forallB3' fun b1 b2 b3 => f ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, false, true, true⟩) &&
  -- Branch 6 (8): X = {3}, A = {0,1,2,3}
  (forallB3' fun b4 b5 b6 => f ⟨false, false, false, true, false, false, false⟩ ⟨true, true, true, true, b4, b5, b6⟩) &&
  -- Branch 7 (4): X = {4}, A = {0,1,2,3,4}
  (forallB2' fun b5 b6 => f ⟨false, false, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
  -- Branch 8 (4): X = {1,4}, A = {0,1,2,3,4}
  (forallB2' fun b5 b6 => f ⟨false, true, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
  -- Branch 9 (2): X = {5}, A = {1,2,3,4,5}
  (forallB1' fun b6 => f ⟨false, false, false, false, false, true, false⟩ ⟨false, true, true, true, true, true, b6⟩) &&
  -- Branch 10 (2): X = {3,6}, A = {0,1,2,3,6}
  (forallB1' fun b4 => f ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, b4, false, true⟩) &&
  -- Branch 11 (1): X = {4,6}, A = {0,2,3,4,6}
  f ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, false, true⟩ &&
  -- Branch 12 (2): X = {6}, A = {0,3,4,5,6}
  (forallB1' fun b1 => f ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, false, true, true, true, true⟩) &&
  -- Branch 13 (1): X = {3,6}, A = {0,1,2,3,5,6}
  f ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, false, true, true⟩ &&
  -- Branch 14 (1): X = {1,6}, A = {0,1,3,4,5,6}
  f ⟨false, true, false, false, false, false, true⟩ ⟨true, true, false, true, true, true, true⟩ &&
  -- Branch 15 (1): X = {6}, A = {0,2,3,4,5,6}
  f ⟨false, false, false, false, false, false, true⟩ ⟨true, false, true, true, true, true, true⟩ &&
  -- Branch 16 (1): X = {4,6}, A = {0,2,3,4,5,6}
  f ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, true, true⟩

private lemma bool_and_eq_left_of_imp7 {a b : Bool} (h : (!a || b) = true) : (a && b) = a := by
  cases a <;> cases b <;> simp_all

private lemma interB7_comm (A B : B7) : interB7 A B = interB7 B A := by
  cases A; cases B; simp [interB7, Bool.and_comm]

private lemma interB7_eq_left_of_sub {A B : B7} (h : subB7 A B = true) : interB7 A B = A := by
  cases A; cases B
  simp only [subB7, Bool.and_eq_true] at h
  simp only [interB7, B7.mk.injEq]
  exact ⟨bool_and_eq_left_of_imp7 h.1.1.1.1.1.1, bool_and_eq_left_of_imp7 h.1.1.1.1.1.2,
         bool_and_eq_left_of_imp7 h.1.1.1.1.2, bool_and_eq_left_of_imp7 h.1.1.1.2,
         bool_and_eq_left_of_imp7 h.1.1.2, bool_and_eq_left_of_imp7 h.1.2,
         bool_and_eq_left_of_imp7 h.2⟩

lemma inv7B7_empty (P : B7) : inv7B7 emptyB7 P = true := by
  cases P; simp [inv7B7, emptyB7, interB7, ancB7, allowedC6B7]

lemma forallValid235_spec {f : B7 → B7 → Bool} (h : forallValid235 f = true)
    {X P : B7} (hsub : subB7 X P = true) (hinv : inv7B7 X P = true) : f X P = true := by
  have hXP : interB7 X P = X := interB7_eq_left_of_sub hsub
  dsimp only [forallValid235] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩
  simp only [inv7B7, hXP, allowedC6B7, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hinv
  rcases hinv with ((((((((((((((((⟨rfl, hA⟩ | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) |
    ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) |
    ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩)
  · exact forallB7_spec h0 P
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p1 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> simp_all [ancB7]
      subst hp0; subst hp1; exact forallB5'_spec h1 p2 p3 p4 p5 p6
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = false := by cases p0 <;> cases p1 <;> cases p2 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; exact forallB4'_spec h2 p3 p4 p5 p6
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp5 : p5 = false := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp5; subst hp6; exact forallB4'_spec h3 p1 p2 p3 p4
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp1 : p1 = false := by cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> simp_all [ancB7]
      subst hp1; subst hp2; subst hp3; subst hp4; exact forallB3'_spec h4 p0 p5 p6
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp4 : p4 = false := by cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp5 : p5 = true := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp4; subst hp5; subst hp6; exact forallB3'_spec h5 p1 p2 p3
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> cases p3 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; exact forallB3'_spec h6 p4 p5 p6
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; exact forallB2'_spec h7 p5 p6
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p1 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; exact forallB2'_spec h8 p5 p6
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = false := by cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> simp_all [ancB7]
      have hp5 : p5 = true := by cases p5 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; exact forallB1'_spec h9 p6
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> cases p3 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> simp_all [ancB7]
      have hp5 : p5 = false := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp5; subst hp6; exact forallB1'_spec h10 p4
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp1 : p1 = false := by cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> simp_all [ancB7]
      have hp5 : p5 = false := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; subst hp6; exact h11
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp2 : p2 = false := by cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp5 : p5 = true := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp2; subst hp3; subst hp4; subst hp5; subst hp6; exact forallB1'_spec h12 p1
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> cases p3 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> simp_all [ancB7]
      have hp4 : p4 = false := by cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp5 : p5 = true := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; subst hp6; exact h13
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp1 : p1 = true := by cases p1 <;> simp_all [ancB7]
      have hp2 : p2 = false := by cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp5 : p5 = true := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; subst hp6; exact h14
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp1 : p1 = false := by cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp5 : p5 = true := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; subst hp6; exact h15
  · cases P with | mk p0 p1 p2 p3 p4 p5 p6 =>
      have hp0 : p0 = true := by cases p0 <;> cases p6 <;> simp_all [ancB7]
      have hp1 : p1 = false := by cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp5 : p5 = true := by cases p5 <;> cases p6 <;> simp_all [ancB7]
      have hp6 : p6 = true := by cases p6 <;> simp_all [ancB7]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; subst hp6; exact h16

private lemma forallB7_of_quad {f : B7 → Bool}
    (hFF : forallB5' (fun b2 b3 b4 b5 b6 => f ⟨false, false, b2, b3, b4, b5, b6⟩) = true)
    (hFT : forallB5' (fun b2 b3 b4 b5 b6 => f ⟨false, true, b2, b3, b4, b5, b6⟩) = true)
    (hTF : forallB5' (fun b2 b3 b4 b5 b6 => f ⟨true, false, b2, b3, b4, b5, b6⟩) = true)
    (hTT : forallB5' (fun b2 b3 b4 b5 b6 => f ⟨true, true, b2, b3, b4, b5, b6⟩) = true) :
    forallB7 f = true := by
  simp only [forallB7, forallB2', forallB1', Bool.and_eq_true]
  exact ⟨⟨hFF, hFT⟩, ⟨hTF, hTT⟩⟩

private lemma forallValid235_of_parts {f : B7 → B7 → Bool}
    (h0FF : forallB5' (fun b2 b3 b4 b5 b6 => f emptyB7 ⟨false, false, b2, b3, b4, b5, b6⟩) = true)
    (h0FT : forallB5' (fun b2 b3 b4 b5 b6 => f emptyB7 ⟨false, true, b2, b3, b4, b5, b6⟩) = true)
    (h0TF : forallB5' (fun b2 b3 b4 b5 b6 => f emptyB7 ⟨true, false, b2, b3, b4, b5, b6⟩) = true)
    (h0TT : forallB5' (fun b2 b3 b4 b5 b6 => f emptyB7 ⟨true, true, b2, b3, b4, b5, b6⟩) = true)
    (h1 : forallB5' (fun b2 b3 b4 b5 b6 => f ⟨false, true, false, false, false, false, false⟩ ⟨true, true, b2, b3, b4, b5, b6⟩) = true)
    (h23 :
      ((forallB4' fun b3 b4 b5 b6 => f ⟨false, false, true, false, false, false, false⟩ ⟨false, true, true, b3, b4, b5, b6⟩) &&
       (forallB4' fun b1 b2 b3 b4 => f ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, b4, false, true⟩)) = true)
    (h46 :
      ((forallB3' fun b0 b5 b6 => f ⟨false, false, false, false, true, false, false⟩ ⟨b0, false, true, true, true, b5, b6⟩) &&
       (forallB3' fun b1 b2 b3 => f ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, false, true, true⟩) &&
       (forallB3' fun b4 b5 b6 => f ⟨false, false, false, true, false, false, false⟩ ⟨true, true, true, true, b4, b5, b6⟩)) = true)
    (h716 :
      ((forallB2' fun b5 b6 => f ⟨false, false, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
       (forallB2' fun b5 b6 => f ⟨false, true, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
       (forallB1' fun b6 => f ⟨false, false, false, false, false, true, false⟩ ⟨false, true, true, true, true, true, b6⟩) &&
       (forallB1' fun b4 => f ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, b4, false, true⟩) &&
       f ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, false, true⟩ &&
       (forallB1' fun b1 => f ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, false, true, true, true, true⟩) &&
       f ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, false, true, true⟩ &&
       f ⟨false, true, false, false, false, false, true⟩ ⟨true, true, false, true, true, true, true⟩ &&
       f ⟨false, false, false, false, false, false, true⟩ ⟨true, false, true, true, true, true, true⟩ &&
       f ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, true, true⟩) = true) :
    forallValid235 f = true := by
  have h0 : (forallB7 fun P => f emptyB7 P) = true := forallB7_of_quad h0FF h0FT h0TF h0TT
  simp only [Bool.and_eq_true] at h23 h46 h716
  simp only [forallValid235, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h23.1⟩, h23.2⟩, h46.1.1⟩, h46.1.2⟩, h46.2⟩,
    h716.1.1.1.1.1.1.1.1.1⟩, h716.1.1.1.1.1.1.1.1.2⟩, h716.1.1.1.1.1.1.1.2⟩,
    h716.1.1.1.1.1.1.2⟩, h716.1.1.1.1.1.2⟩, h716.1.1.1.1.2⟩, h716.1.1.1.2⟩,
    h716.1.1.2⟩, h716.1.2⟩, h716.2⟩

/-! #### Fast Pure-`B7` Kernel Lemmas for `r1`, `r4`, `hg`, `multiSplitFactorSwapProj`, and `cyclic5` -/

private def r1CheckB7 (X P : B7) : Bool :=
  forallB7 fun X' => !subB7 X' X || inv7B7 X' P

private lemma r1_br0FF : forallB5' (fun b2 b3 b4 b5 b6 => r1CheckB7 emptyB7 ⟨false, false, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r1_br0FT : forallB5' (fun b2 b3 b4 b5 b6 => r1CheckB7 emptyB7 ⟨false, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r1_br0TF : forallB5' (fun b2 b3 b4 b5 b6 => r1CheckB7 emptyB7 ⟨true, false, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r1_br0TT : forallB5' (fun b2 b3 b4 b5 b6 => r1CheckB7 emptyB7 ⟨true, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r1_br1 : forallB5' (fun b2 b3 b4 b5 b6 => r1CheckB7 ⟨false, true, false, false, false, false, false⟩ ⟨true, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r1_br23 :
    ((forallB4' fun b3 b4 b5 b6 => r1CheckB7 ⟨false, false, true, false, false, false, false⟩ ⟨false, true, true, b3, b4, b5, b6⟩) &&
     (forallB4' fun b1 b2 b3 b4 => r1CheckB7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, b4, false, true⟩)) = true := by decide
private lemma r1_br46 :
    ((forallB3' fun b0 b5 b6 => r1CheckB7 ⟨false, false, false, false, true, false, false⟩ ⟨b0, false, true, true, true, b5, b6⟩) &&
     (forallB3' fun b1 b2 b3 => r1CheckB7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, false, true, true⟩) &&
     (forallB3' fun b4 b5 b6 => r1CheckB7 ⟨false, false, false, true, false, false, false⟩ ⟨true, true, true, true, b4, b5, b6⟩)) = true := by decide
private lemma r1_br716 :
    ((forallB2' fun b5 b6 => r1CheckB7 ⟨false, false, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
     (forallB2' fun b5 b6 => r1CheckB7 ⟨false, true, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
     (forallB1' fun b6 => r1CheckB7 ⟨false, false, false, false, false, true, false⟩ ⟨false, true, true, true, true, true, b6⟩) &&
     (forallB1' fun b4 => r1CheckB7 ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, b4, false, true⟩) &&
     r1CheckB7 ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, false, true⟩ &&
     (forallB1' fun b1 => r1CheckB7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, false, true, true, true, true⟩) &&
     r1CheckB7 ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, false, true, true⟩ &&
     r1CheckB7 ⟨false, true, false, false, false, false, true⟩ ⟨true, true, false, true, true, true, true⟩ &&
     r1CheckB7 ⟨false, false, false, false, false, false, true⟩ ⟨true, false, true, true, true, true, true⟩ &&
     r1CheckB7 ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, true, true⟩) = true := by decide

lemma inv7B7_mono_left {X X' P : B7} (hXP : subB7 X P = true) (hX'X : subB7 X' X = true)
    (hinv : inv7B7 X P = true) : inv7B7 X' P = true := by
  have hall : forallValid235 r1CheckB7 = true :=
    forallValid235_of_parts r1_br0FF r1_br0FT r1_br0TF r1_br0TT r1_br1 r1_br23 r1_br46 r1_br716
  have h1 := forallB7_spec (forallValid235_spec hall hXP hinv) X'
  simp [hX'X] at h1
  exact h1

private def r4EdgeCondB7 (XU AU T : B7) : Bool :=
  let A1 := sdiffB7 AU T
  subB7 (interB7 A1 (paB7 T)) XU && subB7 (interB7 T (paB7 A1)) XU

private def r4CheckB7 (XU AU : B7) : Bool :=
  forallB7 fun T => !subB7 T AU || !r4EdgeCondB7 XU AU T || inv7B7 (interB7 XU T) T

private lemma r4_br0FF : forallB5' (fun b2 b3 b4 b5 b6 => r4CheckB7 emptyB7 ⟨false, false, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r4_br0FT : forallB5' (fun b2 b3 b4 b5 b6 => r4CheckB7 emptyB7 ⟨false, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r4_br0TF : forallB5' (fun b2 b3 b4 b5 b6 => r4CheckB7 emptyB7 ⟨true, false, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r4_br0TT : forallB5' (fun b2 b3 b4 b5 b6 => r4CheckB7 emptyB7 ⟨true, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r4_br1 : forallB5' (fun b2 b3 b4 b5 b6 => r4CheckB7 ⟨false, true, false, false, false, false, false⟩ ⟨true, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma r4_br23 :
    ((forallB4' fun b3 b4 b5 b6 => r4CheckB7 ⟨false, false, true, false, false, false, false⟩ ⟨false, true, true, b3, b4, b5, b6⟩) &&
     (forallB4' fun b1 b2 b3 b4 => r4CheckB7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, b4, false, true⟩)) = true := by decide
private lemma r4_br46 :
    ((forallB3' fun b0 b5 b6 => r4CheckB7 ⟨false, false, false, false, true, false, false⟩ ⟨b0, false, true, true, true, b5, b6⟩) &&
     (forallB3' fun b1 b2 b3 => r4CheckB7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, false, true, true⟩) &&
     (forallB3' fun b4 b5 b6 => r4CheckB7 ⟨false, false, false, true, false, false, false⟩ ⟨true, true, true, true, b4, b5, b6⟩)) = true := by decide
private lemma r4_br716 :
    ((forallB2' fun b5 b6 => r4CheckB7 ⟨false, false, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
     (forallB2' fun b5 b6 => r4CheckB7 ⟨false, true, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
     (forallB1' fun b6 => r4CheckB7 ⟨false, false, false, false, false, true, false⟩ ⟨false, true, true, true, true, true, b6⟩) &&
     (forallB1' fun b4 => r4CheckB7 ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, b4, false, true⟩) &&
     r4CheckB7 ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, false, true⟩ &&
     (forallB1' fun b1 => r4CheckB7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, false, true, true, true, true⟩) &&
     r4CheckB7 ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, false, true, true⟩ &&
     r4CheckB7 ⟨false, true, false, false, false, false, true⟩ ⟨true, true, false, true, true, true, true⟩ &&
     r4CheckB7 ⟨false, false, false, false, false, false, true⟩ ⟨true, false, true, true, true, true, true⟩ &&
     r4CheckB7 ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, true, true⟩) = true := by decide

lemma inv7B7_r4_core {XU AU T : B7} (hXUAU : subB7 XU AU = true) (hinv : inv7B7 XU AU = true)
    (hT : subB7 T AU = true) (hedge : r4EdgeCondB7 XU AU T = true) :
    inv7B7 (interB7 XU T) T = true := by
  have hall : forallValid235 r4CheckB7 = true :=
    forallValid235_of_parts r4_br0FF r4_br0FT r4_br0TF r4_br0TT r4_br1 r4_br23 r4_br46 r4_br716
  have h1 := forallB7_spec (forallValid235_spec hall hXUAU hinv) T
  simp [hT, hedge] at h1
  exact h1

/-- 3 minimal GF(2) parity masks killing ALL 27 parity-obstructed non-`Inv7C6` `(X, P)` pairs:
`{0,1,2}`, `{1,2,4}`, `{0,1,2,3,5}`. -/
def W7mask1 : B7 := ⟨true,  true,  true,  false, false, false, false⟩
def W7mask2 : B7 := ⟨false, true,  true,  false, true,  false, false⟩
def W7mask3 : B7 := ⟨true,  true,  true,  true,  false, true,  false⟩

def uncovCheckB7 (X P : B7) (v : Fin 7) : Bool :=
  memB7 v P &&
  forallB7 fun U => !subB7 U P || !inv7B7 (openIdxB7 X P U) U || !memB7 v U

def parityMaskCheckB7 (X P W : B7) : Bool :=
  subB7 W P && parityB7 W &&
  forallB7 fun U => !subB7 U P || !inv7B7 (openIdxB7 X P U) U || !parityB7 (interB7 U W)

def hgObstrB7 (X P : B7) : Bool :=
  (uncovCheckB7 X P 0 || uncovCheckB7 X P 1 || uncovCheckB7 X P 2 || uncovCheckB7 X P 3 ||
   uncovCheckB7 X P 4 || uncovCheckB7 X P 5 || uncovCheckB7 X P 6) ||
  (parityMaskCheckB7 X P W7mask1 || parityMaskCheckB7 X P W7mask2 ||
   parityMaskCheckB7 X P W7mask3) ||
  (X == x6B7 && P == univB7)

private def hgCheckOneP7 (P : B7) : Bool :=
  forallB7 fun X => !subB7 X P || inv7B7 X P || hgObstrB7 X P

private lemma hg7_FFF : forallB4' (fun b2 b3 b4 b5 => hgCheckOneP7 ⟨false, false, b2, b3, b4, b5, false⟩) = true := by decide
private lemma hg7_FFT : forallB4' (fun b2 b3 b4 b5 => hgCheckOneP7 ⟨false, false, b2, b3, b4, b5, true⟩) = true := by decide
private lemma hg7_FTF : forallB4' (fun b2 b3 b4 b5 => hgCheckOneP7 ⟨false, true, b2, b3, b4, b5, false⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma hg7_FTTF : forallB3' (fun b3 b4 b5 => hgCheckOneP7 ⟨false, true, false, b3, b4, b5, true⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma hg7_FTTT : forallB3' (fun b3 b4 b5 => hgCheckOneP7 ⟨false, true, true, b3, b4, b5, true⟩) = true := by decide
private lemma hg7_TFF : forallB4' (fun b2 b3 b4 b5 => hgCheckOneP7 ⟨true, false, b2, b3, b4, b5, false⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma hg7_TFTF : forallB3' (fun b3 b4 b5 => hgCheckOneP7 ⟨true, false, false, b3, b4, b5, true⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma hg7_TFTT : forallB3' (fun b3 b4 b5 => hgCheckOneP7 ⟨true, false, true, b3, b4, b5, true⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma hg7_TTFF : forallB3' (fun b3 b4 b5 => hgCheckOneP7 ⟨true, true, false, b3, b4, b5, false⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma hg7_TTFT : forallB3' (fun b3 b4 b5 => hgCheckOneP7 ⟨true, true, true, b3, b4, b5, false⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma hg7_TTTF : forallB3' (fun b3 b4 b5 => hgCheckOneP7 ⟨true, true, false, b3, b4, b5, true⟩) = true := by decide
set_option maxHeartbeats 1200000 in
private lemma hg7_TTTT_F (b4 b5 : Bool) : hgCheckOneP7 ⟨true, true, true, false, b4, b5, true⟩ = true := by
  cases b4 <;> cases b5 <;> decide
set_option maxHeartbeats 1200000 in
private lemma hg7_TTTT_T (b4 b5 : Bool) : hgCheckOneP7 ⟨true, true, true, true, b4, b5, true⟩ = true := by
  cases b4 <;> cases b5 <;> decide
private lemma hg7_TTTT (b3 b4 b5 : Bool) : hgCheckOneP7 ⟨true, true, true, b3, b4, b5, true⟩ = true := by
  cases b3
  · exact hg7_TTTT_F b4 b5
  · exact hg7_TTTT_T b4 b5

lemma hgObstrB7_of_not_inv7 {X P : B7} (hXP : subB7 X P = true) (hnot : inv7B7 X P = false) :
    hgObstrB7 X P = true := by
  have hP : hgCheckOneP7 P = true := by
    cases P with
    | mk p0 p1 p2 p3 p4 p5 p6 =>
      cases p0 <;> cases p1 <;> cases p6
      · exact forallB4'_spec hg7_FFF p2 p3 p4 p5
      · exact forallB4'_spec hg7_FFT p2 p3 p4 p5
      · exact forallB4'_spec hg7_FTF p2 p3 p4 p5
      · cases p2
        · exact forallB3'_spec hg7_FTTF p3 p4 p5
        · exact forallB3'_spec hg7_FTTT p3 p4 p5
      · exact forallB4'_spec hg7_TFF p2 p3 p4 p5
      · cases p2
        · exact forallB3'_spec hg7_TFTF p3 p4 p5
        · exact forallB3'_spec hg7_TFTT p3 p4 p5
      · cases p2
        · exact forallB3'_spec hg7_TTFF p3 p4 p5
        · exact forallB3'_spec hg7_TTFT p3 p4 p5
      · cases p2
        · exact forallB3'_spec hg7_TTTF p3 p4 p5
        · exact hg7_TTTT p3 p4 p5
  have hX := forallB7_spec hP X
  simp [hXP, hnot] at hX
  exact hX

/-- Exact 14-state reachable set for `X = {6}, P = univ` under vertex-level `FlipStep`. -/
def isR14 (s : B7) : Bool :=
  s == ⟨false, false, false, false, false, false, false⟩ ||
  s == ⟨false, true,  true,  false, false, false, false⟩ ||
  s == ⟨false, false, true,  true,  true,  false, false⟩ ||
  s == ⟨false, false, false, false, false, true,  false⟩ ||
  s == ⟨false, true,  false, false, false, true,  false⟩ ||
  s == ⟨false, true,  true,  false, false, true,  false⟩ ||
  s == ⟨false, false, false, true,  true,  true,  false⟩ ||
  s == ⟨false, false, true,  true,  true,  true,  false⟩ ||
  s == ⟨false, true,  true,  true,  true,  true,  false⟩ ||
  s == ⟨true,  false, false, true,  false, false, true ⟩ ||
  s == ⟨true,  true,  true,  true,  false, false, true ⟩ ||
  s == ⟨true,  false, false, true,  false, true,  true ⟩ ||
  s == ⟨true,  true,  true,  true,  false, true,  true ⟩ ||
  s == ⟨true,  true,  false, true,  true,  true,  true ⟩

private lemma isR14_closed_all :
    (forallB7 fun s => !isR14 s ||
      forallB7 fun U => !inv7B7 (openIdxB7 x6B7 univB7 U) U ||
        ((!subB7 U s || isR14 (sdiffB7 s U)) &&
         (!disjB7 U s || isR14 (unionB7 s U)))) = true := by decide

lemma isR14_closed {s U : B7} (hs : isR14 s = true)
    (hU : inv7B7 (openIdxB7 x6B7 univB7 U) U = true) :
    (subB7 U s = true → isR14 (sdiffB7 s U) = true) ∧
    (disjB7 U s = true → isR14 (unionB7 s U) = true) := by
  have h1 := forallB7_spec (by
    have h0 := forallB7_spec isR14_closed_all s
    simp [hs] at h0; exact h0) U
  simp only [hU, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  constructor
  · intro hsub; have := h1.1; simp [hsub] at this; exact this
  · intro hdisj; have := h1.2; simp [hdisj] at this; exact this

/-- **Universal Vertex-`1`/`2` Pinning Check for `multiSplitFactorSwapProj` (`msPinB7_core`):**
For ANY two `Inv7C6`-valid pairs `(XK, PK)` and `(XS, PS)` satisfying the `multiSplitFactorSwapProj`
dependency and coupling conditions, if the fixed vertex `v_pin := if (PK ∪ PS).b0 then 1 else 2`
does NOT belong to `PK ∩ PS`, then `maxXT` ALREADY satisfies `inv7B7 maxXT (PK ∪ PS)`! -/
def msPinPairCheck7 (XK PK XS PS : B7) : Bool :=
  let SF := interB7 PK PS
  let PW := sdiffB7 PS PK
  let IA := sdiffB7 PK XK
  let PT := unionB7 PK PS
  if (if PT.b0 then SF.b1 else SF.b2) then true
  else if !disjB7 (unionB7 PW (paB7 PW)) IA then true
  else if !subB7 (interB7 SF IA) XS then true
  else if !disjB7 (paB7 (sdiffB7 PK SF)) (sdiffB7 PW XS) then true
  else
    let maxXT := unionB7 (unionB7 (sdiffB7 XK SF) (sdiffB7 (interB7 XS SF) IA)) (interB7 XS PW)
    inv7B7 maxXT PT

private def msCheckOuter7 (XK PK : B7) : Bool :=
  forallValid235 (fun XS PS => msPinPairCheck7 XK PK XS PS)

private lemma ms7_br0FF : forallB5' (fun b2 b3 b4 b5 b6 => msCheckOuter7 emptyB7 ⟨false, false, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma ms7_br0FT : forallB5' (fun b2 b3 b4 b5 b6 => msCheckOuter7 emptyB7 ⟨false, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma ms7_br0TF : forallB5' (fun b2 b3 b4 b5 b6 => msCheckOuter7 emptyB7 ⟨true, false, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma ms7_br0TT : forallB5' (fun b2 b3 b4 b5 b6 => msCheckOuter7 emptyB7 ⟨true, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma ms7_br1 : forallB5' (fun b2 b3 b4 b5 b6 => msCheckOuter7 ⟨false, true, false, false, false, false, false⟩ ⟨true, true, b2, b3, b4, b5, b6⟩) = true := by decide
private lemma ms7_br23 :
    ((forallB4' fun b3 b4 b5 b6 => msCheckOuter7 ⟨false, false, true, false, false, false, false⟩ ⟨false, true, true, b3, b4, b5, b6⟩) &&
     (forallB4' fun b1 b2 b3 b4 => msCheckOuter7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, b4, false, true⟩)) = true := by decide
private lemma ms7_br46 :
    ((forallB3' fun b0 b5 b6 => msCheckOuter7 ⟨false, false, false, false, true, false, false⟩ ⟨b0, false, true, true, true, b5, b6⟩) &&
     (forallB3' fun b1 b2 b3 => msCheckOuter7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, false, true, true⟩) &&
     (forallB3' fun b4 b5 b6 => msCheckOuter7 ⟨false, false, false, true, false, false, false⟩ ⟨true, true, true, true, b4, b5, b6⟩)) = true := by decide
private lemma ms7_br716 :
    ((forallB2' fun b5 b6 => msCheckOuter7 ⟨false, false, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
     (forallB2' fun b5 b6 => msCheckOuter7 ⟨false, true, false, false, true, false, false⟩ ⟨true, true, true, true, true, b5, b6⟩) &&
     (forallB1' fun b6 => msCheckOuter7 ⟨false, false, false, false, false, true, false⟩ ⟨false, true, true, true, true, true, b6⟩) &&
     (forallB1' fun b4 => msCheckOuter7 ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, b4, false, true⟩) &&
     msCheckOuter7 ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, false, true⟩ &&
     (forallB1' fun b1 => msCheckOuter7 ⟨false, false, false, false, false, false, true⟩ ⟨true, b1, false, true, true, true, true⟩) &&
     msCheckOuter7 ⟨false, false, false, true, false, false, true⟩ ⟨true, true, true, true, false, true, true⟩ &&
     msCheckOuter7 ⟨false, true, false, false, false, false, true⟩ ⟨true, true, false, true, true, true, true⟩ &&
     msCheckOuter7 ⟨false, false, false, false, false, false, true⟩ ⟨true, false, true, true, true, true, true⟩ &&
     msCheckOuter7 ⟨false, false, false, false, true, false, true⟩ ⟨true, false, true, true, true, true, true⟩) = true := by decide

lemma msPinB7_core {XK PK XS PS : B7}
    (hXK : subB7 XK PK = true) (hK : inv7B7 XK PK = true)
    (hXS : subB7 XS PS = true) (hS : inv7B7 XS PS = true)
    (hpin : (if (unionB7 PK PS).b0 then (interB7 PK PS).b1 else (interB7 PK PS).b2) = false)
    (hPW_IA : disjB7 (unionB7 (sdiffB7 PS PK) (paB7 (sdiffB7 PS PK))) (sdiffB7 PK XK) = true)
    (hSF_IA : subB7 (interB7 (interB7 PK PS) (sdiffB7 PK XK)) XS = true)
    (hCoup : disjB7 (paB7 (sdiffB7 PK (interB7 PK PS))) (sdiffB7 (sdiffB7 PS PK) XS) = true) :
    inv7B7 (unionB7 (unionB7 (sdiffB7 XK (interB7 PK PS))
      (sdiffB7 (interB7 XS (interB7 PK PS)) (sdiffB7 PK XK)))
      (interB7 XS (sdiffB7 PS PK))) (unionB7 PK PS) = true := by
  have hall : forallValid235 msCheckOuter7 = true :=
    forallValid235_of_parts ms7_br0FF ms7_br0FT ms7_br0TF ms7_br0TT ms7_br1 ms7_br23 ms7_br46 ms7_br716
  have hpair := forallValid235_spec (forallValid235_spec hall hXK hK) hXS hS
  simp only [msPinPairCheck7, hpin, Bool.false_eq_true, ↓reduceIte, hPW_IA, Bool.not_true,
    hSF_IA, hCoup] at hpair
  exact hpair

/-- **2-Vertex Hitting-Set Obstruction for `cyclic5` on `B7` (`c5ObstrB7_of_not_inv7`):**
For EVERY non-`Inv7C6` `(X, P)` with `X ⊆ P`, EITHER:
1. One of 5 two-vertex hitting pairs `(u, v) ∈ {(3,5), (0,2), (1,4), (4,6), (0,5)}` intersects
   EVERY valid removed block `F ⊆ P` (`inv7B7 (openIdxB7 X P (P \ F)) (P \ F) = true`) — which
   by Pigeonhole forbids 3 pairwise-disjoint blocks `F 1, F 3, F 4`! — OR
2. `(X, P) = ({6}, univ)`! -/
def c5HitPairB7 (X P : B7) (u v : Fin 7) : Bool :=
  forallB7 fun F => !subB7 F P || !inv7B7 (openIdxB7 X P (sdiffB7 P F)) (sdiffB7 P F) ||
    memB7 u F || memB7 v F

def c5ObstrB7 (X P : B7) : Bool :=
  c5HitPairB7 X P 3 5 || c5HitPairB7 X P 0 2 || c5HitPairB7 X P 1 4 ||
  c5HitPairB7 X P 4 6 || c5HitPairB7 X P 0 5 || (X == x6B7 && P == univB7)

private def c5CheckOneP7 (P : B7) : Bool :=
  forallB7 fun X => !subB7 X P || inv7B7 X P || c5ObstrB7 X P

private lemma c5_FFF : forallB4' (fun b2 b3 b4 b5 => c5CheckOneP7 ⟨false, false, b2, b3, b4, b5, false⟩) = true := by decide
private lemma c5_FFT : forallB4' (fun b2 b3 b4 b5 => c5CheckOneP7 ⟨false, false, b2, b3, b4, b5, true⟩) = true := by decide
private lemma c5_FTF : forallB4' (fun b2 b3 b4 b5 => c5CheckOneP7 ⟨false, true, b2, b3, b4, b5, false⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma c5_FTTF : forallB3' (fun b3 b4 b5 => c5CheckOneP7 ⟨false, true, false, b3, b4, b5, true⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma c5_FTTT : forallB3' (fun b3 b4 b5 => c5CheckOneP7 ⟨false, true, true, b3, b4, b5, true⟩) = true := by decide
private lemma c5_TFF : forallB4' (fun b2 b3 b4 b5 => c5CheckOneP7 ⟨true, false, b2, b3, b4, b5, false⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma c5_TFTF : forallB3' (fun b3 b4 b5 => c5CheckOneP7 ⟨true, false, false, b3, b4, b5, true⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma c5_TFTT : forallB3' (fun b3 b4 b5 => c5CheckOneP7 ⟨true, false, true, b3, b4, b5, true⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma c5_TTFF : forallB3' (fun b3 b4 b5 => c5CheckOneP7 ⟨true, true, false, b3, b4, b5, false⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma c5_TTFT : forallB3' (fun b3 b4 b5 => c5CheckOneP7 ⟨true, true, true, b3, b4, b5, false⟩) = true := by decide
set_option maxHeartbeats 800000 in
private lemma c5_TTTF : forallB3' (fun b3 b4 b5 => c5CheckOneP7 ⟨true, true, false, b3, b4, b5, true⟩) = true := by decide
set_option maxHeartbeats 1200000 in
private lemma c5_TTTT_F (b4 b5 : Bool) : c5CheckOneP7 ⟨true, true, true, false, b4, b5, true⟩ = true := by
  cases b4 <;> cases b5 <;> decide
set_option maxHeartbeats 1200000 in
private lemma c5_TTTT_T (b4 b5 : Bool) : c5CheckOneP7 ⟨true, true, true, true, b4, b5, true⟩ = true := by
  cases b4 <;> cases b5 <;> decide
private lemma c5_TTTT (b3 b4 b5 : Bool) : c5CheckOneP7 ⟨true, true, true, b3, b4, b5, true⟩ = true := by
  cases b3
  · exact c5_TTTT_F b4 b5
  · exact c5_TTTT_T b4 b5

lemma c5ObstrB7_of_not_inv7 {X P : B7} (hXP : subB7 X P = true) (hnot : inv7B7 X P = false) :
    c5ObstrB7 X P = true := by
  have hP : c5CheckOneP7 P = true := by
    cases P with
    | mk p0 p1 p2 p3 p4 p5 p6 =>
      cases p0 <;> cases p1 <;> cases p6
      · exact forallB4'_spec c5_FFF p2 p3 p4 p5
      · exact forallB4'_spec c5_FFT p2 p3 p4 p5
      · exact forallB4'_spec c5_FTF p2 p3 p4 p5
      · cases p2
        · exact forallB3'_spec c5_FTTF p3 p4 p5
        · exact forallB3'_spec c5_FTTT p3 p4 p5
      · exact forallB4'_spec c5_TFF p2 p3 p4 p5
      · cases p2
        · exact forallB3'_spec c5_TFTF p3 p4 p5
        · exact forallB3'_spec c5_TFTT p3 p4 p5
      · cases p2
        · exact forallB3'_spec c5_TTFF p3 p4 p5
        · exact forallB3'_spec c5_TTFT p3 p4 p5
      · cases p2
        · exact forallB3'_spec c5_TTTF p3 p4 p5
        · exact c5_TTTT p3 p4 p5
  have hX := forallB7_spec hP X
  simp [hXP, hnot] at hX
  exact hX

/-- The 7 valid removed blocks `F ⊆ univ` for `(X, P) = ({6}, univ)`:
`{2}`, `{4}`, `{4,5}`, `{0,6}`, `{0,1,5,6}`, `{0,3,4,5,6}`, `univ`. -/
def c5C1 : B7 := ⟨false, false, true,  false, false, false, false⟩
def c5C2 : B7 := ⟨false, false, false, false, true,  false, false⟩
def c5C3 : B7 := ⟨false, false, false, false, true,  true,  false⟩
def c5C4 : B7 := ⟨true,  false, false, false, false, false, true ⟩
def c5C5 : B7 := ⟨true,  true,  false, false, false, true,  true ⟩
def c5C6 : B7 := ⟨true,  false, false, true,  true,  true,  true ⟩
def c5C7 : B7 := univB7

def isC5Cand (F : B7) : Bool :=
  F == c5C1 || F == c5C2 || F == c5C3 || F == c5C4 || F == c5C5 || F == c5C6 || F == c5C7

private lemma c5Cand_exhaust_all :
    (forallB7 fun F => !inv7B7 (openIdxB7 x6B7 univB7 (sdiffB7 univB7 F)) (sdiffB7 univB7 F) ||
      isC5Cand F) = true := by decide

lemma isC5Cand_of_valid {F : B7}
    (h : inv7B7 (openIdxB7 x6B7 univB7 (sdiffB7 univB7 F)) (sdiffB7 univB7 F) = true) :
    isC5Cand F = true := by
  have h1 := forallB7_spec c5Cand_exhaust_all F
  simp [h] at h1
  exact h1

/-- Exhaustive check on the 7 candidates: NO disjoint triple `(F1, F3, F4)` and disjoint `F0`
can make BOTH `F0 ∪ F1` and `F3 ∪ F4 ∪ F0` valid on `({6}, univ)`! -/
private def c5CheckTriple (F1 F3 F4 : B7) : Bool :=
  if !disjB7 F1 F3 || !disjB7 F1 F4 || !disjB7 F3 F4 then true
  else
    forallB7 fun F0 =>
      if !disjB7 F0 F1 || !disjB7 F0 F3 || !disjB7 F0 F4 then true
      else
        !(inv7B7 (openIdxB7 x6B7 univB7 (unionB7 F0 F1)) (unionB7 F0 F1) &&
          inv7B7 (openIdxB7 x6B7 univB7 (unionB7 (unionB7 F3 F4) F0)) (unionB7 (unionB7 F3 F4) F0))

private def c5All7 (f : B7 → Bool) : Bool :=
  f c5C1 && f c5C2 && f c5C3 && f c5C4 && f c5C5 && f c5C6 && f c5C7

private lemma c5All7_spec {f : B7 → Bool} (h : c5All7 f = true) {F : B7} (hF : isC5Cand F = true) :
    f F = true := by
  simp only [c5All7, Bool.and_eq_true] at h
  simp only [isC5Cand, Bool.or_eq_true, beq_iff_eq] at hF
  rcases hF with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact h.1.1.1.1.1.1
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private lemma c5Univ_no_escape_all :
    c5All7 (fun F1 => c5All7 (fun F3 => c5All7 (fun F4 => c5CheckTriple F1 F3 F4))) = true := by
  decide

lemma c5Univ_no_escape {F0 F1 F3 F4 : B7}
    (h1 : isC5Cand F1 = true) (h3 : isC5Cand F3 = true) (h4 : isC5Cand F4 = true)
    (hd13 : disjB7 F1 F3 = true) (hd14 : disjB7 F1 F4 = true) (hd34 : disjB7 F3 F4 = true)
    (hd01 : disjB7 F0 F1 = true) (hd03 : disjB7 F0 F3 = true) (hd04 : disjB7 F0 F4 = true)
    (h01 : inv7B7 (openIdxB7 x6B7 univB7 (unionB7 F0 F1)) (unionB7 F0 F1) = true)
    (h340 : inv7B7 (openIdxB7 x6B7 univB7 (unionB7 (unionB7 F3 F4) F0))
      (unionB7 (unionB7 F3 F4) F0) = true) : False := by
  have ht := c5All7_spec (c5All7_spec (c5All7_spec c5Univ_no_escape_all h1) h3) h4
  simp only [c5CheckTriple, hd13, hd14, hd34, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at ht
  have h0 := forallB7_spec ht F0
  simp only [hd01, hd03, hd04, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    h01, h340, Bool.and_self] at h0

end B7Core

/-! ### Part 4: Bridge Between `Finset (Fin 7)` on `G7_Cycle6` and `B7`, and `TCLevel6` Preservation -/

section G7Bridge

def toB7 (S : Finset (Fin 7)) : B7 :=
  ⟨decide ((0 : Fin 7) ∈ S), decide ((1 : Fin 7) ∈ S), decide ((2 : Fin 7) ∈ S),
   decide ((3 : Fin 7) ∈ S), decide ((4 : Fin 7) ∈ S), decide ((5 : Fin 7) ∈ S),
   decide ((6 : Fin 7) ∈ S)⟩

/-- Exact 17-atom inductive invariant `Inv7C6` for `TCLevel6Derivable G7_Cycle6 S_Cycle6`. -/
def Inv7C6 (X P : Finset (Fin 7)) : Prop :=
  inv7B7 (toB7 X) (toB7 P) = true

private lemma memB7_toB7 (v : Fin 7) (S : Finset (Fin 7)) :
    memB7 v (toB7 S) = true ↔ v ∈ S := by
  fin_cases v <;> simp [memB7, toB7]

private lemma toB7_ext {A B : Finset (Fin 7)} (h : toB7 A = toB7 B) : A = B := by
  ext v; rw [← memB7_toB7, ← memB7_toB7, h]

private lemma toB7_empty : toB7 (∅ : Finset (Fin 7)) = emptyB7 := by
  simp [toB7, emptyB7]

private lemma toB7_univ : toB7 (Finset.univ : Finset (Fin 7)) = univB7 := by
  simp [toB7, univB7]

private lemma toB7_inter (A B : Finset (Fin 7)) : toB7 (A ∩ B) = interB7 (toB7 A) (toB7 B) := by
  simp [toB7, interB7]

private lemma toB7_union (A B : Finset (Fin 7)) : toB7 (A ∪ B) = unionB7 (toB7 A) (toB7 B) := by
  simp [toB7, unionB7]

private lemma toB7_sdiff (A B : Finset (Fin 7)) : toB7 (A \ B) = sdiffB7 (toB7 A) (toB7 B) := by
  simp [toB7, sdiffB7]

private lemma subB7_toB7_iff (A B : Finset (Fin 7)) : subB7 (toB7 A) (toB7 B) = true ↔ A ⊆ B := by
  constructor
  · intro h v hv
    rw [← memB7_toB7] at hv ⊢
    fin_cases v <;> simp_all [subB7, memB7, toB7]
  · intro h
    have hbit : ∀ v : Fin 7, v ∉ A ∨ v ∈ B := fun v => by
      by_cases hm : v ∈ A
      · exact Or.inr (h hm)
      · exact Or.inl hm
    simp only [subB7, toB7, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hbit 0, hbit 1⟩, hbit 2⟩, hbit 3⟩, hbit 4⟩, hbit 5⟩, hbit 6⟩

private lemma disjB7_toB7_iff (A B : Finset (Fin 7)) :
    disjB7 (toB7 A) (toB7 B) = true ↔ Disjoint A B := by
  rw [Finset.disjoint_left]
  constructor
  · intro h v hvA hvB
    rw [← memB7_toB7] at hvA hvB
    fin_cases v <;> simp_all [disjB7, memB7, toB7]
  · intro h
    have hbit : ∀ v : Fin 7, v ∉ A ∨ v ∉ B := fun v => by
      by_cases hm : v ∈ A
      · exact Or.inr (h hm)
      · exact Or.inl hm
    simp only [disjB7, toB7, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨⟨⟨hbit 0, hbit 1⟩, hbit 2⟩, hbit 3⟩, hbit 4⟩, hbit 5⟩, hbit 6⟩

private lemma decide_eq_bool_of_iff7 {p : Prop} [Decidable p] {b : Bool} (h : p ↔ b = true) :
    decide p = b := by
  cases b <;> simp [h]

private lemma toB7_paSet (S : Finset (Fin 7)) : toB7 (paSet G7_Cycle6 S) = paB7 (toB7 S) := by
  have hmem : ∀ u : Fin 7, u ∈ paSet G7_Cycle6 S ↔ memB7 u (paB7 (toB7 S)) = true := by
    intro u
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases u <;> simp only [memB7, paB7, toB7, Bool.or_eq_true, decide_eq_true_eq]
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G7_Cycle6, g7Cycle6Dir]
      · rintro (h | h)
        · exact ⟨1, h, by decide⟩
        · exact ⟨6, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G7_Cycle6, g7Cycle6Dir]
      · intro h; exact ⟨2, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G7_Cycle6, g7Cycle6Dir]
      · intro h; exact ⟨3, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G7_Cycle6, g7Cycle6Dir]
      · intro h; exact ⟨4, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G7_Cycle6, g7Cycle6Dir]
      · intro h; exact ⟨5, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G7_Cycle6, g7Cycle6Dir]
      · intro h; exact ⟨6, h, by decide⟩
    · simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
      intro v _ hd; fin_cases v <;> simp_all [G7_Cycle6, g7Cycle6Dir]
  cases h : paB7 (toB7 S) with
  | mk b0 b1 b2 b3 b4 b5 b6 =>
    simp only [toB7, B7.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact decide_eq_bool_of_iff7 (by have := hmem 0; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff7 (by have := hmem 1; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff7 (by have := hmem 2; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff7 (by have := hmem 3; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff7 (by have := hmem 4; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff7 (by have := hmem 5; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff7 (by have := hmem 6; rw [h] at this; exact this)

private lemma toB7_openIdx (X P U : Finset (Fin 7)) :
    toB7 (openIdx G7_Cycle6 X P U) = openIdxB7 (toB7 X) (toB7 P) (toB7 U) := by
  have heq : openIdx G7_Cycle6 X P U = U ∩ (X ∪ paSet G7_Cycle6 (P \ U)) := by
    ext v; simp [openIdx, paSet]
  rw [heq, toB7_inter, toB7_union, toB7_paSet, toB7_sdiff]; rfl

private lemma g7_dir_6_false {b : Fin 7} (h : G7_Cycle6.dir 6 b) : False := by
  fin_cases b <;> simp_all [G7_Cycle6, g7Cycle6Dir]

private lemma g7_dir_5_eq6 {b : Fin 7} (h : G7_Cycle6.dir 5 b) : b = 6 := by
  fin_cases b <;> simp_all [G7_Cycle6, g7Cycle6Dir]

private lemma g7_dir_4_eq5 {b : Fin 7} (h : G7_Cycle6.dir 4 b) : b = 5 := by
  fin_cases b <;> simp_all [G7_Cycle6, g7Cycle6Dir]

private lemma g7_dir_3_eq4 {b : Fin 7} (h : G7_Cycle6.dir 3 b) : b = 4 := by
  fin_cases b <;> simp_all [G7_Cycle6, g7Cycle6Dir]

private lemma g7_dir_2_eq3 {b : Fin 7} (h : G7_Cycle6.dir 2 b) : b = 3 := by
  fin_cases b <;> simp_all [G7_Cycle6, g7Cycle6Dir]

private lemma g7_dir_1_eq2 {b : Fin 7} (h : G7_Cycle6.dir 1 b) : b = 2 := by
  fin_cases b <;> simp_all [G7_Cycle6, g7Cycle6Dir]

private lemma g7_dir_0_eq16 {b : Fin 7} (h : G7_Cycle6.dir 0 b) : b = 1 ∨ b = 6 := by
  fin_cases b <;> simp_all [G7_Cycle6, g7Cycle6Dir]

private lemma toB7_ancIn (P X : Finset (Fin 7)) :
    toB7 (G7_Cycle6.ancIn P X) = ancB7 (toB7 P) (toB7 X) := by
  have h6 : (6 : Fin 7) ∈ G7_Cycle6.ancIn P X ↔ (6 : Fin 7) ∈ P ∧ (6 : Fin 7) ∈ X := by
    rw [G7_Cycle6.mem_ancIn_iff]
    constructor
    · rintro ⟨y, hy, h6P, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨b, hab, _⟩
      · exact ⟨h6P, (Finset.mem_inter.mp hy).1⟩
      · exact False.elim (g7_dir_6_false hab.2.2)
    · rintro ⟨h6P, h6X⟩
      exact ⟨6, Finset.mem_inter.mpr ⟨h6X, h6P⟩, h6P, Relation.ReflTransGen.refl⟩
  have hstep : ∀ (u w : Fin 7), G7_Cycle6.dir u w → (∀ b, G7_Cycle6.dir u b → b = w) →
      (u ∈ G7_Cycle6.ancIn P X ↔ u ∈ P ∧ (u ∈ X ∨ w ∈ G7_Cycle6.ancIn P X)) := by
    intro u w huw huniq
    constructor
    · intro hu
      rw [G7_Cycle6.mem_ancIn_iff] at hu
      rcases hu with ⟨y, hy, huP, hp⟩
      refine ⟨huP, ?_⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨b, hab, hrest⟩
      · exact Or.inl (Finset.mem_inter.mp hy).1
      · have hbw : b = w := huniq b hab.2.2
        subst hbw
        exact Or.inr (G7_Cycle6.mem_ancIn_iff.mpr ⟨y, hy, hab.2.1, hrest⟩)
    · rintro ⟨huP, huX | hw⟩
      · exact G7_Cycle6.mem_ancIn_iff.mpr ⟨u, Finset.mem_inter.mpr ⟨huX, huP⟩, huP, Relation.ReflTransGen.refl⟩
      · exact G7_Cycle6.ancIn_closed huP hw huw
  have h5 := hstep 5 6 (by decide) (fun _ h => g7_dir_5_eq6 h)
  have h4 := hstep 4 5 (by decide) (fun _ h => g7_dir_4_eq5 h)
  have h3 := hstep 3 4 (by decide) (fun _ h => g7_dir_3_eq4 h)
  have h2 := hstep 2 3 (by decide) (fun _ h => g7_dir_2_eq3 h)
  have h1 := hstep 1 2 (by decide) (fun _ h => g7_dir_1_eq2 h)
  have h0 : (0 : Fin 7) ∈ G7_Cycle6.ancIn P X ↔
      (0 : Fin 7) ∈ P ∧ ((0 : Fin 7) ∈ X ∨ (1 : Fin 7) ∈ G7_Cycle6.ancIn P X ∨
        (6 : Fin 7) ∈ G7_Cycle6.ancIn P X) := by
    constructor
    · intro hu
      rw [G7_Cycle6.mem_ancIn_iff] at hu
      rcases hu with ⟨y, hy, h0P, hp⟩
      refine ⟨h0P, ?_⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨b, hab, hrest⟩
      · exact Or.inl (Finset.mem_inter.mp hy).1
      · rcases g7_dir_0_eq16 hab.2.2 with rfl | rfl
        · exact Or.inr (Or.inl (G7_Cycle6.mem_ancIn_iff.mpr ⟨y, hy, hab.2.1, hrest⟩))
        · exact Or.inr (Or.inr (G7_Cycle6.mem_ancIn_iff.mpr ⟨y, hy, hab.2.1, hrest⟩))
    · rintro ⟨h0P, h0X | h1a | h6a⟩
      · exact G7_Cycle6.mem_ancIn_iff.mpr ⟨0, Finset.mem_inter.mpr ⟨h0X, h0P⟩, h0P, Relation.ReflTransGen.refl⟩
      · exact G7_Cycle6.ancIn_closed h0P h1a (by decide)
      · exact G7_Cycle6.ancIn_closed h0P h6a (by decide)
  have d6 : decide ((6 : Fin 7) ∈ G7_Cycle6.ancIn P X) = ((toB7 P).b6 && (toB7 X).b6) := by
    simp [h6, toB7]
  have d5 : decide ((5 : Fin 7) ∈ G7_Cycle6.ancIn P X) =
      ((toB7 P).b5 && ((toB7 X).b5 || ((toB7 P).b6 && (toB7 X).b6))) := by
    rw [← d6]; simp [h5, toB7]
  have d4 : decide ((4 : Fin 7) ∈ G7_Cycle6.ancIn P X) =
      ((toB7 P).b4 && ((toB7 X).b4 || ((toB7 P).b5 && ((toB7 X).b5 || ((toB7 P).b6 && (toB7 X).b6))))) := by
    rw [← d5]; simp [h4, toB7]
  have d3 : decide ((3 : Fin 7) ∈ G7_Cycle6.ancIn P X) =
      ((toB7 P).b3 && ((toB7 X).b3 || ((toB7 P).b4 && ((toB7 X).b4 ||
        ((toB7 P).b5 && ((toB7 X).b5 || ((toB7 P).b6 && (toB7 X).b6))))))) := by
    rw [← d4]; simp [h3, toB7]
  have d2 : decide ((2 : Fin 7) ∈ G7_Cycle6.ancIn P X) =
      ((toB7 P).b2 && ((toB7 X).b2 || ((toB7 P).b3 && ((toB7 X).b3 ||
        ((toB7 P).b4 && ((toB7 X).b4 || ((toB7 P).b5 && ((toB7 X).b5 || ((toB7 P).b6 && (toB7 X).b6))))))))) := by
    rw [← d3]; simp [h2, toB7]
  have d1 : decide ((1 : Fin 7) ∈ G7_Cycle6.ancIn P X) =
      ((toB7 P).b1 && ((toB7 X).b1 || ((toB7 P).b2 && ((toB7 X).b2 ||
        ((toB7 P).b3 && ((toB7 X).b3 || ((toB7 P).b4 && ((toB7 X).b4 ||
          ((toB7 P).b5 && ((toB7 X).b5 || ((toB7 P).b6 && (toB7 X).b6))))))))))) := by
    rw [← d2]; simp [h1, toB7]
  have d0 : decide ((0 : Fin 7) ∈ G7_Cycle6.ancIn P X) =
      ((toB7 P).b0 && ((toB7 X).b0 || decide ((1 : Fin 7) ∈ G7_Cycle6.ancIn P X) ||
        decide ((6 : Fin 7) ∈ G7_Cycle6.ancIn P X))) := by
    simp [h0, toB7, Bool.or_assoc]
  rw [d1, d6] at d0
  change B7.mk (decide ((0 : Fin 7) ∈ G7_Cycle6.ancIn P X))
    (decide ((1 : Fin 7) ∈ G7_Cycle6.ancIn P X))
    (decide ((2 : Fin 7) ∈ G7_Cycle6.ancIn P X))
    (decide ((3 : Fin 7) ∈ G7_Cycle6.ancIn P X))
    (decide ((4 : Fin 7) ∈ G7_Cycle6.ancIn P X))
    (decide ((5 : Fin 7) ∈ G7_Cycle6.ancIn P X))
    (decide ((6 : Fin 7) ∈ G7_Cycle6.ancIn P X)) = ancB7 (toB7 P) (toB7 X)
  dsimp only [ancB7]
  rw [d0, d1, d2, d3, d4, d5, d6]

private lemma xor4_swap7 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma xor7_pair (x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 : Bool) :
    xor (xor (xor (xor (xor (xor (xor x0 y0) (xor x1 y1)) (xor x2 y2)) (xor x3 y3)) (xor x4 y4))
      (xor x5 y5)) (xor x6 y6) =
    xor (xor (xor (xor (xor (xor (xor x0 x1) x2) x3) x4) x5) x6)
        (xor (xor (xor (xor (xor (xor y0 y1) y2) y3) y4) y5) y6) := by
  rw [xor4_swap7 x0 y0 x1 y1, xor4_swap7 _ _ x2 y2, xor4_swap7 _ _ x3 y3,
      xor4_swap7 _ _ x4 y4, xor4_swap7 _ _ x5 y5, xor4_swap7 _ _ x6 y6]

private lemma parityB7_flip_of_even {s U W : B7} (hU_even : parityB7 (interB7 U W) = false) :
    (subB7 U s = true → parityB7 (interB7 (sdiffB7 s U) W) = parityB7 (interB7 s W)) ∧
    (disjB7 U s = true → parityB7 (interB7 (unionB7 s U) W) = parityB7 (interB7 s W)) := by
  cases s with | mk s0 s1 s2 s3 s4 s5 s6 =>
  cases U with | mk u0 u1 u2 u3 u4 u5 u6 =>
  cases W with | mk w0 w1 w2 w3 w4 w5 w6 =>
  simp only [parityB7, interB7, sdiffB7, unionB7, subB7, disjB7] at hU_even ⊢
  constructor
  · intro hsub
    have hbit : ∀ a b c : Bool, (!b || a) = true →
        xor ((a && !b) && c) (b && c) = (a && c) := by
      intro a b c hab; cases a <;> cases b <;> cases c <;> simp_all
    simp only [Bool.and_eq_true] at hsub
    have e0 := hbit s0 u0 w0 hsub.1.1.1.1.1.1
    have e1 := hbit s1 u1 w1 hsub.1.1.1.1.1.2
    have e2 := hbit s2 u2 w2 hsub.1.1.1.1.2
    have e3 := hbit s3 u3 w3 hsub.1.1.1.2
    have e4 := hbit s4 u4 w4 hsub.1.1.2
    have e5 := hbit s5 u5 w5 hsub.1.2
    have e6 := hbit s6 u6 w6 hsub.2
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, xor7_pair, hU_even, Bool.xor_false]
  · intro hdisj
    have hbit : ∀ a b c : Bool, !(a && b) = true →
        ((a || b) && c) = xor (a && c) (b && c) := by
      intro a b c hab; cases a <;> cases b <;> cases c <;> simp_all
    simp only [Bool.and_eq_true] at hdisj
    have e0 := hbit s0 u0 w0 (by rw [Bool.and_comm]; exact hdisj.1.1.1.1.1.1)
    have e1 := hbit s1 u1 w1 (by rw [Bool.and_comm]; exact hdisj.1.1.1.1.1.2)
    have e2 := hbit s2 u2 w2 (by rw [Bool.and_comm]; exact hdisj.1.1.1.1.2)
    have e3 := hbit s3 u3 w3 (by rw [Bool.and_comm]; exact hdisj.1.1.1.2)
    have e4 := hbit s4 u4 w4 (by rw [Bool.and_comm]; exact hdisj.1.1.2)
    have e5 := hbit s5 u5 w5 (by rw [Bool.and_comm]; exact hdisj.1.2)
    have e6 := hbit s6 u6 w6 (by rw [Bool.and_comm]; exact hdisj.2)
    rw [e0, e1, e2, e3, e4, e5, e6, xor7_pair, hU_even, Bool.xor_false]

/-- Vertex-level flip step on `B7` for `hg` projection. -/
def VFlipStep7 (P_ok : B7 → Prop) (s₁ s₂ : B7) : Prop :=
  ∃ U : B7, P_ok U ∧
    ((subB7 U s₁ = true ∧ s₂ = sdiffB7 s₁ U) ∨
     (disjB7 U s₁ = true ∧ s₂ = unionB7 s₁ U))

private lemma vflip7_no_path_of_uncovered {P : B7} {P_ok : B7 → Prop}
    (v : Fin 7) (hvP : memB7 v P = true) (hno : ∀ U, P_ok U → memB7 v U = false) :
    ¬ Relation.ReflTransGen (VFlipStep7 P_ok) emptyB7 P := by
  intro hp
  have hinv : ∀ s, Relation.ReflTransGen (VFlipStep7 P_ok) emptyB7 s → memB7 v s = false := by
    intro s hs; induction hs with
    | refl => fin_cases v <;> rfl
    | @tail s₁ s₂ _ hstep ih =>
      rcases hstep with ⟨U, hU, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · have hUv := hno U hU
        fin_cases v <;> simp_all [memB7, sdiffB7]
      · have hUv := hno U hU
        fin_cases v <;> simp_all [memB7, unionB7]
  have hres := hinv P hp
  rw [hvP] at hres
  exact Bool.false_ne_true hres.symm

private lemma vflip7_no_path_of_parity {P W : B7} {P_ok : B7 → Prop}
    (hWP : subB7 W P = true) (hWodd : parityB7 W = true)
    (hUeven : ∀ U, P_ok U → parityB7 (interB7 U W) = false) :
    ¬ Relation.ReflTransGen (VFlipStep7 P_ok) emptyB7 P := by
  intro hp
  have hinv : ∀ s, Relation.ReflTransGen (VFlipStep7 P_ok) emptyB7 s →
      parityB7 (interB7 s W) = false := by
    intro s hs; induction hs with
    | refl => cases W; simp [parityB7, interB7, emptyB7]
    | @tail s₁ s₂ _ hstep ih =>
      rcases hstep with ⟨U, hU, ⟨hsub, rfl⟩ | ⟨hdisj, rfl⟩⟩
      · rw [(parityB7_flip_of_even (hUeven U hU)).1 hsub, ih]
      · rw [(parityB7_flip_of_even (hUeven U hU)).2 hdisj, ih]
  have hres := hinv P hp
  have hPW : interB7 P W = W := by
    rw [interB7_comm]; exact interB7_eq_left_of_sub hWP
  rw [hPW, hWodd] at hres
  exact Bool.false_ne_true hres.symm

private lemma vflip7_no_path_6_univ {P_ok : B7 → Prop}
    (hsub : ∀ U, P_ok U → inv7B7 (openIdxB7 x6B7 univB7 U) U = true) :
    ¬ Relation.ReflTransGen (VFlipStep7 P_ok) emptyB7 univB7 := by
  intro hp
  have hinv : ∀ s, Relation.ReflTransGen (VFlipStep7 P_ok) emptyB7 s → isR14 s = true := by
    intro s hs; induction hs with
    | refl => decide
    | @tail s₁ s₂ _ hstep ih =>
      rcases hstep with ⟨U, hU, ⟨hsubU, rfl⟩ | ⟨hdisjU, rfl⟩⟩
      · exact (isR14_closed ih (hsub U hU)).1 hsubU
      · exact (isR14_closed ih (hsub U hU)).2 hdisjU
  have hres := hinv univB7 hp
  simp [isR14, univB7] at hres

/-- Project any block-level `FlipStep` path onto vertex-level `VFlipStep7` on `B7`! -/
private lemma hg_preserves_Inv7C6
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset (Fin 7)} (X : Finset (Fin 7))
    (𝒥 : Finset (Finset ι)) (hP : BlockPartition G7_Cycle6 S)
    (ih : ∀ J ∈ 𝒥, Inv7C6 (openIdx G7_Cycle6 X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    Inv7C6 X (Finset.univ.biUnion S) := by
  set P := Finset.univ.biUnion S
  set XP := X ∩ P
  have hopen_eq : ∀ U : Finset (Fin 7), U ⊆ P →
      openIdx G7_Cycle6 XP P U = openIdx G7_Cycle6 X P U := by
    intro U hUP; ext v; simp only [openIdx, paSet, XP, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hvU, ⟨hvX, _⟩ | h⟩
      · exact ⟨hvU, Or.inl hvX⟩
      · exact ⟨hvU, Or.inr h⟩
    · rintro ⟨hvU, hvX | h⟩
      · exact ⟨hvU, Or.inl ⟨hvX, hUP hvU⟩⟩
      · exact ⟨hvU, Or.inr h⟩
  by_contra hnot
  have hnotB : inv7B7 (toB7 XP) (toB7 P) = false := by
    have h1 : inv7B7 (toB7 X) (toB7 P) = false := Bool.eq_false_iff.mpr hnot
    have h2 : inv7B7 (toB7 XP) (toB7 P) = inv7B7 (toB7 X) (toB7 P) := by
      simp only [inv7B7, XP, toB7_inter]
      have hidem : interB7 (interB7 (toB7 X) (toB7 P)) (toB7 P) = interB7 (toB7 X) (toB7 P) := by
        cases toB7 X; cases toB7 P; simp [interB7]
      rw [hidem]
    rw [h2, h1]
  let projS : (ι → Bool) → Finset (Fin 7) :=
    fun w => (Finset.univ.filter (fun i => w i = true)).biUnion S
  let P_ok : B7 → Prop := fun U =>
    subB7 U (toB7 P) = true ∧ inv7B7 (openIdxB7 (toB7 XP) (toB7 P) U) U = true
  have hproj_step : ∀ w₁ w₂ : ι → Bool, FlipStep (· ∈ 𝒥) w₁ w₂ →
      VFlipStep7 P_ok (toB7 (projS w₁)) (toB7 (projS w₂)) := by
    intro w₁ w₂ ⟨J, bval, hJ, hconst, hw₂⟩
    let U := J.biUnion S
    have hUP : U ⊆ P := Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
    have hUok : P_ok (toB7 U) := by
      refine ⟨(subB7_toB7_iff U P).mpr hUP, ?_⟩
      rw [← toB7_openIdx, hopen_eq U hUP]
      exact ih J hJ
    refine ⟨toB7 U, hUok, ?_⟩
    cases bval
    · right
      have hdisj : Disjoint U (projS w₁) := by
        rw [Finset.disjoint_left]; intro v hvU hv1
        rcases Finset.mem_biUnion.mp hvU with ⟨i, hiJ, hvi⟩
        rcases Finset.mem_biUnion.mp hv1 with ⟨j, hj1, hvj⟩
        have hji : j ≠ i := by
          intro heq; subst heq
          have hjT : w₁ j = true := (Finset.mem_filter.mp hj1).2
          rw [hconst j hiJ] at hjT; exact Bool.false_ne_true hjT
        exact Finset.disjoint_left.mp (hP.disj j i hji) hvj hvi
      have hUeq : projS w₂ = projS w₁ ∪ U := by
        ext v; simp only [projS, U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi2, hvi⟩
          rw [hw₂] at hi2
          by_cases hiJ : i ∈ J
          · exact Or.inr ⟨i, hiJ, hvi⟩
          · simp [flipOn, hiJ] at hi2; exact Or.inl ⟨i, hi2, hvi⟩
        · rintro (⟨i, hi1, hvi⟩ | ⟨i, hiJ, hvi⟩)
          · refine ⟨i, ?_, hvi⟩
            have hiNotJ : i ∉ J := fun h => by rw [hconst i h] at hi1; exact Bool.false_ne_true hi1
            rw [hw₂]; simp [flipOn, hiNotJ, hi1]
          · refine ⟨i, ?_, hvi⟩
            rw [hw₂]; simp [flipOn, hiJ, hconst i hiJ]
      exact ⟨(disjB7_toB7_iff U (projS w₁)).mpr hdisj, by rw [hUeq, toB7_union]⟩
    · left
      have hsub : U ⊆ projS w₁ := by
        intro v hvU
        rcases Finset.mem_biUnion.mp hvU with ⟨i, hiJ, hvi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst i hiJ⟩, hvi⟩
      have hUeq : projS w₂ = projS w₁ \ U := by
        ext v; simp only [projS, U, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi2, hvi⟩
          rw [hw₂] at hi2
          have hiNotJ : i ∉ J := by
            intro hiJ; simp [flipOn, hiJ, hconst i hiJ] at hi2
          simp [flipOn, hiNotJ] at hi2
          refine ⟨⟨i, hi2, hvi⟩, ?_⟩
          rintro ⟨j, hjJ, hvj⟩
          have hji : j ≠ i := fun h => hiNotJ (h ▸ hjJ)
          exact Finset.disjoint_left.mp (hP.disj j i hji) hvj hvi
        · rintro ⟨⟨i, hi1, hvi⟩, hvNotU⟩
          have hiNotJ : i ∉ J := fun hiJ => hvNotU ⟨i, hiJ, hvi⟩
          exact ⟨i, by rw [hw₂]; simp [flipOn, hiNotJ, hi1], hvi⟩
      exact ⟨(subB7_toB7_iff U (projS w₁)).mpr hsub, by rw [hUeq, toB7_sdiff]⟩
  have hpathB : Relation.ReflTransGen (VFlipStep7 P_ok) emptyB7 (toB7 P) := by
    have h0 : toB7 (projS (fun _ => false)) = emptyB7 := by
      have : projS (fun _ => false) = ∅ := by ext v; simp [projS]
      rw [this, toB7_empty]
    have h1 : toB7 (projS (fun _ => true)) = toB7 P := by
      have : projS (fun _ => true) = P := by ext v; simp [projS, P]
      rw [this]
    have hgen : ∀ w : ι → Bool, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) w →
        Relation.ReflTransGen (VFlipStep7 P_ok) emptyB7 (toB7 (projS w)) := by
      intro w hw; induction hw with
      | refl => rw [h0]
      | tail _ hstep ih' => exact Relation.ReflTransGen.tail ih' (hproj_step _ _ hstep)
    rw [← h1]
    exact hgen (fun _ => true) hr
  have hob := hgObstrB7_of_not_inv7 ((subB7_toB7_iff XP P).mpr Finset.inter_subset_right) hnotB
  simp only [hgObstrB7, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hob
  have hkill_uncov : ∀ v : Fin 7, uncovCheckB7 (toB7 XP) (toB7 P) v = true → False := by
    intro v hv
    simp only [uncovCheckB7, Bool.and_eq_true] at hv
    refine vflip7_no_path_of_uncovered v hv.1 (fun U hU => ?_) hpathB
    have hcheck := forallB7_spec hv.2 U
    simp [hU.1, hU.2] at hcheck
    exact hcheck
  have hkill_mask : ∀ W : B7, parityMaskCheckB7 (toB7 XP) (toB7 P) W = true → False := by
    intro W hW
    simp only [parityMaskCheckB7, Bool.and_eq_true] at hW
    refine vflip7_no_path_of_parity hW.1.1 hW.1.2 (fun U hU => ?_) hpathB
    have hcheck := forallB7_spec hW.2 U
    simp [hU.1, hU.2] at hcheck
    exact hcheck
  rcases hob with (((((((h | h) | h) | h) | h) | h) | h) | ((h | h) | h)) | ⟨hX6, hPU⟩
  · exact hkill_uncov 0 h
  · exact hkill_uncov 1 h
  · exact hkill_uncov 2 h
  · exact hkill_uncov 3 h
  · exact hkill_uncov 4 h
  · exact hkill_uncov 5 h
  · exact hkill_uncov 6 h
  · exact hkill_mask W7mask1 h
  · exact hkill_mask W7mask2 h
  · exact hkill_mask W7mask3 h
  · rw [hPU] at hpathB
    exact vflip7_no_path_6_univ (fun U hU => by rw [← hX6, ← hPU]; exact hU.2) hpathB

private lemma multiSplit_to_fullSwapStep7 {K V : Type} [DecidableEq K] [DecidableEq V]
    {D : K → Finset V} {J : Finset K} {ℱ : Finset (Finset K)} {st₁ st₂ : (K → Bool) × Bool}
    (h : MultiSplitSwapStep D J ℱ st₁ st₂) : FullSwapStep ℱ st₁ st₂ := by
  rcases h with ⟨S, hS, _, hmatch, hw, hs⟩
  exact ⟨S, hS, hmatch, hw, hs⟩

private lemma rtg_mono_c6 {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b → s a b) {x y : α} (hp : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen s x y := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (h _ _ hstep)

private lemma exists_mem_of_fullPath_c6 {K : Type} [DecidableEq K]
    {ℱ : Finset (Finset K)} {s0 : K → Bool}
    (hpath : Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) (s0, true)) :
    ∃ S, S ∈ ℱ := by
  cases hpath with
  | tail _ hst => rcases hst with ⟨S, hS, _⟩; exact ⟨S, hS⟩

private lemma no_universal_idx_full_c6 {K : Type} [DecidableEq K]
    {ℱ : Finset (Finset K)} {s0 : K → Bool}
    (hpath : Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) (s0, true))
    (i₀ : K) : ∃ S ∈ ℱ, i₀ ∉ S := by
  by_contra hall
  push Not at hall
  have hinv : ∀ st, Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) st →
      xor (st.1 i₀) st.2 = s0 i₀ := by
    intro st hp; induction hp with
    | refl => simp
    | @tail b c _ hst ih =>
      rcases hst with ⟨S, hS, hmatch, hw2, hs2⟩
      have hm := hmatch i₀ (hall S hS)
      rw [hs2, hw2]; simp only [hall S hS, ↓reduceIte]
      cases hb : b.2 <;> simp_all
  have := hinv (s0, true) hpath
  cases h : s0 i₀ <;> simp_all

/-- **`r2` helper on `G7_Cycle6`:** every `latProjCCompOfSet` of an `Inv7C6` canonical atom
`(X, P)` yields an `Inv7C6` pair `(X', latProjBlock (P \ X) X')`! -/
private lemma r2_preserves_Inv7C6 {X P : Finset (Fin 7)} (C : Finset (Fin 7))
    (hXP : X ⊆ P) (hanc : G7_Cycle6.ancIn P X = P) (hinv : Inv7C6 X P) :
    Inv7C6 (PGIDHorizon.latProjCCompOfSet G7_Cycle6 (P \ X) X C)
      (latProjBlock G7_Cycle6 (P \ X) (PGIDHorizon.latProjCCompOfSet G7_Cycle6 (P \ X) X C)) := by
  set X' := PGIDHorizon.latProjCCompOfSet G7_Cycle6 (P \ X) X C
  have hX'sub : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset G7_Cycle6 (P \ X) X C
  by_cases hE : X' = ∅
  · rw [hE]
    simpa only [Inv7C6, toB7_empty] using inv7B7_empty (toB7 (latProjBlock G7_Cycle6 (P \ X) ∅))
  · have hself : X' = X → Inv7C6 X' (latProjBlock G7_Cycle6 (P \ X) X') := fun hEq => by
      rw [hEq]
      have hblk : latProjBlock G7_Cycle6 (P \ X) X = P := by
        have := PGIDHorizon.latProjBlock_eq_ancIn G7_Cycle6 hXP
        rwa [hanc] at this
      rw [hblk]; exact hinv
    have hsing : ∀ a : Fin 7, X = {a} → X' = X := fun a ha => by
      rw [ha] at hX'sub ⊢; exact (Finset.subset_singleton_iff.mp hX'sub).resolve_left hE
    have hstep_fix : PGIDHorizon.latProjCCompStep G7_Cycle6 (P \ X) X X' = X' :=
      PGIDHorizon.latProjCCompStep_ccompOfSet G7_Cycle6 (P \ X) X C
    have hpair_full : ∀ (a b : Fin 7), X = {a, b} →
        PGIDHorizon.latProjBiB G7_Cycle6 (P \ X) a b = true →
        PGIDHorizon.latProjBiB G7_Cycle6 (P \ X) b a = true → X' = X := by
      intro a b hXeq hab hba
      apply Finset.Subset.antisymm hX'sub
      obtain ⟨v, hvX'⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hvX : v ∈ ({a, b} : Finset (Fin 7)) := hXeq ▸ hX'sub hvX'
      have ha_to_b : a ∈ X' → b ∈ X' := fun ha => by
        rw [← hstep_fix]; simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), a, ha, hab⟩
      have hb_to_a : b ∈ X' → a ∈ X' := fun hb => by
        rw [← hstep_fix]; simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hXeq ▸ Finset.mem_insert_self a {b}, b, hb, hba⟩
      rw [hXeq]
      rcases Finset.mem_insert.mp hvX with rfl | hvb
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwb
        · exact hvX'
        · rw [Finset.mem_singleton.mp hwb]; exact ha_to_b hvX'
      · rw [Finset.mem_singleton.mp hvb] at hvX'
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwb
        · exact hb_to_a hvX'
        · rw [Finset.mem_singleton.mp hwb]; exact hvX'
    have hpair_cases : ∀ (a b : Fin 7), X = {a, b} → X' = {a} ∨ X' = {b} ∨ X' = {a, b} := by
      intro a b hXeq
      have hsub2 : X' ⊆ {a, b} := hXeq ▸ hX'sub
      by_cases ha : a ∈ X'
      · by_cases hb : b ∈ X'
        · right; right; apply Finset.Subset.antisymm hsub2
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwb
          · exact ha
          · rw [Finset.mem_singleton.mp hwb]; exact hb
        · left; apply Finset.Subset.antisymm
          · intro w hw; rcases Finset.mem_insert.mp (hsub2 hw) with rfl | hwb
            · exact Finset.mem_singleton_self _
            · exact absurd (Finset.mem_singleton.mp hwb ▸ hw) hb
          · exact Finset.singleton_subset_iff.mpr ha
      · right; left
        obtain ⟨v, hvX'⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have hvb : v = b := by
          rcases Finset.mem_insert.mp (hsub2 hvX') with rfl | hwb
          · exact absurd hvX' ha
          · exact Finset.mem_singleton.mp hwb
        apply Finset.Subset.antisymm
        · intro w hw; rcases Finset.mem_insert.mp (hsub2 hw) with rfl | hwb
          · exact absurd hw ha
          · exact hwb
        · exact Finset.singleton_subset_iff.mpr (hvb ▸ hvX')
    have hXinter : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinv' : allowedC6B7 (toB7 X) (toB7 P) = true := by
      have h0 : inv7B7 (toB7 X) (toB7 P) = true := hinv
      simp only [inv7B7, ← toB7_inter, hXinter, ← toB7_ancIn, hanc] at h0
      exact h0
    simp only [allowedC6B7, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hinv'
    rcases hinv' with ((((((((((((((((⟨hX, _⟩ | ⟨hX, _⟩) | ⟨hX, _⟩) | ⟨hX, _⟩) |
      ⟨hX, _⟩) | ⟨hX, _⟩) | ⟨hX, _⟩) | ⟨hX, _⟩) | ⟨hX, hP⟩) | ⟨hX, _⟩) |
      ⟨hX, hP⟩) | ⟨hX, hP⟩) | ⟨hX, _⟩) | ⟨hX, hP⟩) | ⟨hX, hP⟩) | ⟨hX, _⟩) | ⟨hX, hP⟩)
    · have hXe : X = ∅ := toB7_ext (by rw [hX, toB7_empty]; rfl)
      exact absurd (Finset.subset_empty.mp (hXe ▸ hX'sub)) hE
    · exact hself (hsing 1 (toB7_ext (by rw [hX]; decide)))
    · exact hself (hsing 2 (toB7_ext (by rw [hX]; decide)))
    · exact hself (hsing 6 (toB7_ext (by rw [hX]; decide)))
    · exact hself (hsing 4 (toB7_ext (by rw [hX]; decide)))
    · exact hself (hsing 6 (toB7_ext (by rw [hX]; decide)))
    · exact hself (hsing 3 (toB7_ext (by rw [hX]; decide)))
    · exact hself (hsing 4 (toB7_ext (by rw [hX]; decide)))
    · -- `X = {1, 4}, P = {0, 1, 2, 3, 4}`
      have hXeq : X = {1, 4} := toB7_ext (by rw [hX]; decide)
      have hPeq : P = {0, 1, 2, 3, 4} := toB7_ext (by rw [hP]; decide)
      rcases hpair_cases 1 4 hXeq with h1 | h4 | h14
      · rw [h1, hXeq, hPeq, ← PGIDHorizon.latProjBlockB_eq]; unfold Inv7C6; decide
      · rw [h4, hXeq, hPeq, ← PGIDHorizon.latProjBlockB_eq]; unfold Inv7C6; decide
      · exact hself (h14.trans hXeq.symm)
    · exact hself (hsing 5 (toB7_ext (by rw [hX]; decide)))
    · -- `X = {3, 6}, P = {0, 1, 2, 3, 6}`
      have hXeq : X = {3, 6} := toB7_ext (by rw [hX]; decide)
      have hPeq : P = {0, 1, 2, 3, 6} := toB7_ext (by rw [hP]; decide)
      exact hself (hpair_full 3 6 hXeq (by rw [hXeq, hPeq]; decide) (by rw [hXeq, hPeq]; decide))
    · -- `X = {4, 6}, P = {0, 2, 3, 4, 6}`
      have hXeq : X = {4, 6} := toB7_ext (by rw [hX]; decide)
      have hPeq : P = {0, 2, 3, 4, 6} := toB7_ext (by rw [hP]; decide)
      rcases hpair_cases 4 6 hXeq with h4 | h6 | h46
      · rw [h4, hXeq, hPeq, ← PGIDHorizon.latProjBlockB_eq]; unfold Inv7C6; decide
      · rw [h6, hXeq, hPeq, ← PGIDHorizon.latProjBlockB_eq]; unfold Inv7C6; decide
      · exact hself (h46.trans hXeq.symm)
    · exact hself (hsing 6 (toB7_ext (by rw [hX]; decide)))
    · -- `X = {3, 6}, P = {0, 1, 2, 3, 5, 6}`
      have hXeq : X = {3, 6} := toB7_ext (by rw [hX]; decide)
      have hPeq : P = {0, 1, 2, 3, 5, 6} := toB7_ext (by rw [hP]; decide)
      exact hself (hpair_full 3 6 hXeq (by rw [hXeq, hPeq]; decide) (by rw [hXeq, hPeq]; decide))
    · -- `X = {1, 6}, P = {0, 1, 3, 4, 5, 6}`
      have hXeq : X = {1, 6} := toB7_ext (by rw [hX]; decide)
      have hPeq : P = {0, 1, 3, 4, 5, 6} := toB7_ext (by rw [hP]; decide)
      exact hself (hpair_full 1 6 hXeq (by rw [hXeq, hPeq]; decide) (by rw [hXeq, hPeq]; decide))
    · exact hself (hsing 6 (toB7_ext (by rw [hX]; decide)))
    · -- `X = {4, 6}, P = {0, 2, 3, 4, 5, 6}`
      have hXeq : X = {4, 6} := toB7_ext (by rw [hX]; decide)
      have hPeq : P = {0, 2, 3, 4, 5, 6} := toB7_ext (by rw [hP]; decide)
      rcases hpair_cases 4 6 hXeq with h4 | h6 | h46
      · rw [h4, hXeq, hPeq, ← PGIDHorizon.latProjBlockB_eq]; unfold Inv7C6; decide
      · rw [h6, hXeq, hPeq, ← PGIDHorizon.latProjBlockB_eq]; unfold Inv7C6; decide
      · exact hself (h46.trans hXeq.symm)

/-- **`cyclic5` preservation lemma on `G7_Cycle6` (`cyclic5_preserves_Inv7C6`):**
Every `cyclic5` application whose 5 premises satisfy `Inv7C6` has a target `(X_T, P_T)`
satisfying `Inv7C6`! -/
private lemma cyclic5_preserves_Inv7C6
    {X_T P_T : Finset (Fin 7)} (F I : Fin 5 → Finset (Fin 7))
    (hXT : X_T ⊆ P_T)
    (hFp : F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4 = P_T)
    (hFdisj : ∀ r s : Fin 5, r ≠ s → Disjoint (F r) (F s))
    (hIp : I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 = P_T \ X_T)
    (hIdisj : ∀ r s : Fin 5, r ≠ s → Disjoint (I r) (I s))
    (hDep : ∀ r : Fin 5, (F r ∪ paSet G7_Cycle6 (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (ih01 : Inv7C6 ((F 0 ∪ F 1) \ I 1) (F 0 ∪ F 1))
    (ih340 : Inv7C6 ((F 3 ∪ F 4 ∪ F 0) \ (I 4 ∪ I 0)) (F 3 ∪ F 4 ∪ F 0))
    (ih0123 : Inv7C6 ((F 0 ∪ F 1 ∪ F 2 ∪ F 3) \ (I 1 ∪ I 2 ∪ I 3)) (F 0 ∪ F 1 ∪ F 2 ∪ F 3))
    (ih2340 : Inv7C6 ((F 2 ∪ F 3 ∪ F 4 ∪ F 0) \ (I 3 ∪ I 4 ∪ I 0)) (F 2 ∪ F 3 ∪ F 4 ∪ F 0))
    (ih4012 : Inv7C6 ((F 4 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2)) (F 4 ∪ F 0 ∪ F 1 ∪ F 2)) :
    Inv7C6 X_T P_T := by
  -- Helper: for any subset `U ⊆ P_T` and internal indices `I_int ⊆ P_T \ X_T` disjoint from
  -- `(F s ∪ pa(F s)) ∩ (P_T \ X_T)` for every `s` with `F s ⊆ P_T \ U`, we have
  -- `openIdx G7_Cycle6 X_T P_T U ⊆ U \ I_int`!
  have hI_sub_W : ∀ r : Fin 5, I r ⊆ P_T \ X_T := fun r w hw => by
    rw [← hIp]; fin_cases r <;> simp only [Finset.mem_union] <;> tauto
  have hF_sub_P : ∀ r : Fin 5, F r ⊆ P_T := fun r w hw => by
    rw [← hFp]; fin_cases r <;> simp only [Finset.mem_union] <;> tauto
  -- Show `P_T \ F r` equals the complementary 4-block union for `r = 4, 1, 3`:
  have hU4_eq : F 0 ∪ F 1 ∪ F 2 ∪ F 3 = P_T \ F 4 := by
    rw [← hFp]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro h
      refine ⟨Or.inl h, fun h4 => ?_⟩
      rcases h with ((h0 | h1) | h2) | h3
      · exact Finset.disjoint_left.mp (hFdisj 0 4 (by decide)) h0 h4
      · exact Finset.disjoint_left.mp (hFdisj 1 4 (by decide)) h1 h4
      · exact Finset.disjoint_left.mp (hFdisj 2 4 (by decide)) h2 h4
      · exact Finset.disjoint_left.mp (hFdisj 3 4 (by decide)) h3 h4
    · rintro ⟨h | h4, hnot4⟩
      · exact h
      · exact absurd h4 hnot4
  have hU1_eq : F 2 ∪ F 3 ∪ F 4 ∪ F 0 = P_T \ F 1 := by
    rw [← hFp]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro h
      have hmemP : v ∈ F 0 ∨ v ∈ F 1 ∨ v ∈ F 2 ∨ v ∈ F 3 ∨ v ∈ F 4 := by tauto
      refine ⟨by tauto, fun h1 => ?_⟩
      rcases h with ((h2 | h3) | h4) | h0
      · exact Finset.disjoint_left.mp (hFdisj 2 1 (by decide)) h2 h1
      · exact Finset.disjoint_left.mp (hFdisj 3 1 (by decide)) h3 h1
      · exact Finset.disjoint_left.mp (hFdisj 4 1 (by decide)) h4 h1
      · exact Finset.disjoint_left.mp (hFdisj 0 1 (by decide)) h0 h1
    · rintro ⟨((((h0 | h1) | h2) | h3) | h4), hnot1⟩
      · exact Or.inr h0
      · exact absurd h1 hnot1
      · exact Or.inl (Or.inl (Or.inl h2))
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inr h4)
  have hU3_eq : F 4 ∪ F 0 ∪ F 1 ∪ F 2 = P_T \ F 3 := by
    rw [← hFp]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro h
      refine ⟨by tauto, fun h3 => ?_⟩
      rcases h with ((h4 | h0) | h1) | h2
      · exact Finset.disjoint_left.mp (hFdisj 4 3 (by decide)) h4 h3
      · exact Finset.disjoint_left.mp (hFdisj 0 3 (by decide)) h0 h3
      · exact Finset.disjoint_left.mp (hFdisj 1 3 (by decide)) h1 h3
      · exact Finset.disjoint_left.mp (hFdisj 2 3 (by decide)) h2 h3
    · rintro ⟨((((h0 | h1) | h2) | h3) | h4), hnot3⟩
      · exact Or.inl (Or.inl (Or.inr h0))
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
      · exact absurd h3 hnot3
      · exact Or.inl (Or.inl (Or.inl h4))
  -- Helper: monotonicity of `Inv7C6` for any `openIdx ⊆ U \ I_int`!
  have hopen_inv : ∀ (U I_int : Finset (Fin 7)),
      (∀ v ∈ I_int, v ∈ P_T \ X_T) →
      (∀ v ∈ I_int, v ∉ paSet G7_Cycle6 (P_T \ U)) →
      Inv7C6 (U \ I_int) U →
      Inv7C6 (openIdx G7_Cycle6 X_T P_T U) U := by
    intro U I_int hIW hIpa hInv
    have hsub : openIdx G7_Cycle6 X_T P_T U ⊆ U \ I_int := by
      intro v hv
      simp only [openIdx, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hv ⊢
      refine ⟨hv.1, fun hvI => ?_⟩
      rcases hv.2 with hvX | hvpa
      · exact (Finset.mem_sdiff.mp (hIW v hvI)).2 hvX
      · exact hIpa v hvI hvpa
    exact inv7B7_mono_left ((subB7_toB7_iff (U \ I_int) U).mpr Finset.sdiff_subset)
      ((subB7_toB7_iff _ _).mpr hsub) hInv
  have hpa_step : ∀ (v : Fin 7) (A : Finset (Fin 7)) (r : Fin 5),
      v ∈ paSet G7_Cycle6 A → (∀ w ∈ A, w ∈ F r) → v ∈ P_T \ X_T → v ∈ I r ∪ I (r + 1) := by
    intro v A r hvpa hAF hvW
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvpa
    rcases hvpa with ⟨w, hwA, hdir⟩
    have hvpaF : v ∈ paSet G7_Cycle6 (F r) := by
      simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hAF w hwA, hdir⟩
    exact hDep r (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hvpaF, hvW⟩)
  -- Derive all 5 `openIdx`-form `Inv7C6` facts!
  have hok_4 : Inv7C6 (openIdx G7_Cycle6 X_T P_T (P_T \ F 4)) (P_T \ F 4) := by
    refine hopen_inv (P_T \ F 4) (I 1 ∪ I 2 ∪ I 3) ?_ ?_ (hU4_eq ▸ ih0123)
    · intro v hv; simp only [Finset.mem_union] at hv
      rcases hv with (h | h) | h
      · exact hI_sub_W 1 h
      · exact hI_sub_W 2 h
      · exact hI_sub_W 3 h
    · intro v hv hvpa
      have hvW : v ∈ P_T \ X_T := by
        simp only [Finset.mem_union] at hv
        rcases hv with (h | h) | h
        · exact hI_sub_W 1 h
        · exact hI_sub_W 2 h
        · exact hI_sub_W 3 h
      have h40 := hpa_step v (P_T \ (P_T \ F 4)) 4 hvpa
        (fun w hw => by simp only [Finset.mem_sdiff, not_and, not_not] at hw; exact hw.2 hw.1) hvW
      simp only [Finset.mem_union] at hv h40
      rcases hv with (h1 | h2) | h3
      · rcases h40 with h4 | h0
        · exact Finset.disjoint_left.mp (hIdisj 1 4 (by decide)) h1 h4
        · exact Finset.disjoint_left.mp (hIdisj 1 0 (by decide)) h1 h0
      · rcases h40 with h4 | h0
        · exact Finset.disjoint_left.mp (hIdisj 2 4 (by decide)) h2 h4
        · exact Finset.disjoint_left.mp (hIdisj 2 0 (by decide)) h2 h0
      · rcases h40 with h4 | h0
        · exact Finset.disjoint_left.mp (hIdisj 3 4 (by decide)) h3 h4
        · exact Finset.disjoint_left.mp (hIdisj 3 0 (by decide)) h3 h0
  have hok_1 : Inv7C6 (openIdx G7_Cycle6 X_T P_T (P_T \ F 1)) (P_T \ F 1) := by
    refine hopen_inv (P_T \ F 1) (I 3 ∪ I 4 ∪ I 0) ?_ ?_ (hU1_eq ▸ ih2340)
    · intro v hv; simp only [Finset.mem_union] at hv
      rcases hv with (h | h) | h
      · exact hI_sub_W 3 h
      · exact hI_sub_W 4 h
      · exact hI_sub_W 0 h
    · intro v hv hvpa
      have hvW : v ∈ P_T \ X_T := by
        simp only [Finset.mem_union] at hv
        rcases hv with (h | h) | h
        · exact hI_sub_W 3 h
        · exact hI_sub_W 4 h
        · exact hI_sub_W 0 h
      have h12 := hpa_step v (P_T \ (P_T \ F 1)) 1 hvpa
        (fun w hw => by simp only [Finset.mem_sdiff, not_and, not_not] at hw; exact hw.2 hw.1) hvW
      simp only [Finset.mem_union] at hv h12
      rcases hv with (h3 | h4) | h0
      · rcases h12 with h1 | h2
        · exact Finset.disjoint_left.mp (hIdisj 3 1 (by decide)) h3 h1
        · exact Finset.disjoint_left.mp (hIdisj 3 2 (by decide)) h3 h2
      · rcases h12 with h1 | h2
        · exact Finset.disjoint_left.mp (hIdisj 4 1 (by decide)) h4 h1
        · exact Finset.disjoint_left.mp (hIdisj 4 2 (by decide)) h4 h2
      · rcases h12 with h1 | h2
        · exact Finset.disjoint_left.mp (hIdisj 0 1 (by decide)) h0 h1
        · exact Finset.disjoint_left.mp (hIdisj 0 2 (by decide)) h0 h2
  have hok_3 : Inv7C6 (openIdx G7_Cycle6 X_T P_T (P_T \ F 3)) (P_T \ F 3) := by
    refine hopen_inv (P_T \ F 3) (I 0 ∪ I 1 ∪ I 2) ?_ ?_ (hU3_eq ▸ ih4012)
    · intro v hv; simp only [Finset.mem_union] at hv
      rcases hv with (h | h) | h
      · exact hI_sub_W 0 h
      · exact hI_sub_W 1 h
      · exact hI_sub_W 2 h
    · intro v hv hvpa
      have hvW : v ∈ P_T \ X_T := by
        simp only [Finset.mem_union] at hv
        rcases hv with (h | h) | h
        · exact hI_sub_W 0 h
        · exact hI_sub_W 1 h
        · exact hI_sub_W 2 h
      have h34 := hpa_step v (P_T \ (P_T \ F 3)) 3 hvpa
        (fun w hw => by simp only [Finset.mem_sdiff, not_and, not_not] at hw; exact hw.2 hw.1) hvW
      simp only [Finset.mem_union] at hv h34
      rcases hv with (h0 | h1) | h2
      · rcases h34 with h3 | h4
        · exact Finset.disjoint_left.mp (hIdisj 0 3 (by decide)) h0 h3
        · exact Finset.disjoint_left.mp (hIdisj 0 4 (by decide)) h0 h4
      · rcases h34 with h3 | h4
        · exact Finset.disjoint_left.mp (hIdisj 1 3 (by decide)) h1 h3
        · exact Finset.disjoint_left.mp (hIdisj 1 4 (by decide)) h1 h4
      · rcases h34 with h3 | h4
        · exact Finset.disjoint_left.mp (hIdisj 2 3 (by decide)) h2 h3
        · exact Finset.disjoint_left.mp (hIdisj 2 4 (by decide)) h2 h4
  have hok_01 : Inv7C6 (openIdx G7_Cycle6 X_T P_T (F 0 ∪ F 1)) (F 0 ∪ F 1) := by
    refine hopen_inv (F 0 ∪ F 1) (I 1) (fun v hv => hI_sub_W 1 hv) ?_ ih01
    intro v hv1 hvpa
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvpa
    rcases hvpa with ⟨w, hw, hdir⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwP, hwNot01⟩
    rw [← hFp] at hwP
    simp only [Finset.mem_union] at hwP hwNot01
    have hvW : v ∈ P_T \ X_T := hI_sub_W 1 hv1
    have hmem_pa : ∀ r : Fin 5, w ∈ F r → v ∈ I r ∪ I (r + 1) := fun r hwr =>
      hDep r (Finset.mem_inter.mpr ⟨Finset.mem_union_right _
        (by simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hwr, hdir⟩), hvW⟩)
    rcases hwP with (((hw0 | hw1) | hw2) | hw3) | hw4
    · exact hwNot01 (Or.inl hw0)
    · exact hwNot01 (Or.inr hw1)
    · rcases Finset.mem_union.mp (hmem_pa 2 hw2) with h2 | h3
      · exact Finset.disjoint_left.mp (hIdisj 1 2 (by decide)) hv1 h2
      · exact Finset.disjoint_left.mp (hIdisj 1 3 (by decide)) hv1 h3
    · rcases Finset.mem_union.mp (hmem_pa 3 hw3) with h3 | h4
      · exact Finset.disjoint_left.mp (hIdisj 1 3 (by decide)) hv1 h3
      · exact Finset.disjoint_left.mp (hIdisj 1 4 (by decide)) hv1 h4
    · rcases Finset.mem_union.mp (hmem_pa 4 hw4) with h4 | h0
      · exact Finset.disjoint_left.mp (hIdisj 1 4 (by decide)) hv1 h4
      · exact Finset.disjoint_left.mp (hIdisj 1 0 (by decide)) hv1 h0
  have hok_340 : Inv7C6 (openIdx G7_Cycle6 X_T P_T (F 3 ∪ F 4 ∪ F 0)) (F 3 ∪ F 4 ∪ F 0) := by
    refine hopen_inv (F 3 ∪ F 4 ∪ F 0) (I 4 ∪ I 0) ?_ ?_ ih340
    · intro v hv; rcases Finset.mem_union.mp hv with h4 | h0
      · exact hI_sub_W 4 h4
      · exact hI_sub_W 0 h0
    · intro v hv hvpa
      simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvpa
      rcases hvpa with ⟨w, hw, hdir⟩
      rcases Finset.mem_sdiff.mp hw with ⟨hwP, hwNot⟩
      rw [← hFp] at hwP
      simp only [Finset.mem_union] at hwP hwNot
      have hvW : v ∈ P_T \ X_T := by
        rcases Finset.mem_union.mp hv with h4 | h0
        · exact hI_sub_W 4 h4
        · exact hI_sub_W 0 h0
      have hmem_pa : ∀ r : Fin 5, w ∈ F r → v ∈ I r ∪ I (r + 1) := fun r hwr =>
        hDep r (Finset.mem_inter.mpr ⟨Finset.mem_union_right _
          (by simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hwr, hdir⟩), hvW⟩)
      rcases hwP with (((hw0 | hw1) | hw2) | hw3) | hw4
      · exact hwNot (Or.inr hw0)
      · rcases Finset.mem_union.mp (hmem_pa 1 hw1) with h1 | h2
        · rcases Finset.mem_union.mp hv with h4 | h0
          · exact Finset.disjoint_left.mp (hIdisj 4 1 (by decide)) h4 h1
          · exact Finset.disjoint_left.mp (hIdisj 0 1 (by decide)) h0 h1
        · rcases Finset.mem_union.mp hv with h4 | h0
          · exact Finset.disjoint_left.mp (hIdisj 4 2 (by decide)) h4 h2
          · exact Finset.disjoint_left.mp (hIdisj 0 2 (by decide)) h0 h2
      · rcases Finset.mem_union.mp (hmem_pa 2 hw2) with h2 | h3
        · rcases Finset.mem_union.mp hv with h4 | h0
          · exact Finset.disjoint_left.mp (hIdisj 4 2 (by decide)) h4 h2
          · exact Finset.disjoint_left.mp (hIdisj 0 2 (by decide)) h0 h2
        · rcases Finset.mem_union.mp hv with h4 | h0
          · exact Finset.disjoint_left.mp (hIdisj 4 3 (by decide)) h4 h3
          · exact Finset.disjoint_left.mp (hIdisj 0 3 (by decide)) h0 h3
      · exact hwNot (Or.inl (Or.inl hw3))
      · exact hwNot (Or.inl (Or.inr hw4))
  -- Now contradict `¬ Inv7C6 X_T P_T` using `c5ObstrB7_of_not_inv7`!
  by_contra hnot
  have hnotB : inv7B7 (toB7 X_T) (toB7 P_T) = false := Bool.eq_false_iff.mpr hnot
  have hob := c5ObstrB7_of_not_inv7 ((subB7_toB7_iff X_T P_T).mpr hXT) hnotB
  simp only [c5ObstrB7, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hob
  have hkill_hit : ∀ u v : Fin 7, c5HitPairB7 (toB7 X_T) (toB7 P_T) u v = true → False := by
    intro u v huv
    have hhit : ∀ r : Fin 5, Inv7C6 (openIdx G7_Cycle6 X_T P_T (P_T \ F r)) (P_T \ F r) →
        u ∈ F r ∨ v ∈ F r := by
      intro r hr
      have hc := forallB7_spec huv (toB7 (F r))
      have hsubF : subB7 (toB7 (F r)) (toB7 P_T) = true := (subB7_toB7_iff _ _).mpr (hF_sub_P r)
      have hinvF : inv7B7 (openIdxB7 (toB7 X_T) (toB7 P_T) (sdiffB7 (toB7 P_T) (toB7 (F r))))
          (sdiffB7 (toB7 P_T) (toB7 (F r))) = true := by
        rw [← toB7_sdiff, ← toB7_openIdx]; exact hr
      simp only [hsubF, hinvF, Bool.not_true, Bool.false_or, Bool.or_eq_true, memB7_toB7] at hc
      exact hc
    -- Pigeonhole on 3 pairwise-disjoint sets `F 1, F 3, F 4` vs 2 vertices `{u, v}`!
    rcases hhit 1 hok_1 with hu1 | hv1 <;>
    rcases hhit 3 hok_3 with hu3 | hv3 <;>
    rcases hhit 4 hok_4 with hu4 | hv4
    · exact Finset.disjoint_left.mp (hFdisj 1 3 (by decide)) hu1 hu3
    · exact Finset.disjoint_left.mp (hFdisj 1 3 (by decide)) hu1 hu3
    · exact Finset.disjoint_left.mp (hFdisj 1 4 (by decide)) hu1 hu4
    · exact Finset.disjoint_left.mp (hFdisj 3 4 (by decide)) hv3 hv4
    · exact Finset.disjoint_left.mp (hFdisj 3 4 (by decide)) hu3 hu4
    · exact Finset.disjoint_left.mp (hFdisj 1 4 (by decide)) hv1 hv4
    · exact Finset.disjoint_left.mp (hFdisj 1 3 (by decide)) hv1 hv3
    · exact Finset.disjoint_left.mp (hFdisj 1 3 (by decide)) hv1 hv3
  rcases hob with ((((h | h) | h) | h) | h) | ⟨hX6, hPU⟩
  · exact hkill_hit 3 5 h
  · exact hkill_hit 0 2 h
  · exact hkill_hit 1 4 h
  · exact hkill_hit 4 6 h
  · exact hkill_hit 0 5 h
  · -- Only remaining case: `(X_T, P_T) = ({6}, univ)`!
    have hcand : ∀ r : Fin 5, Inv7C6 (openIdx G7_Cycle6 X_T P_T (P_T \ F r)) (P_T \ F r) →
        isC5Cand (toB7 (F r)) = true := fun r hr =>
      isC5Cand_of_valid (by
        rw [← hX6, ← hPU, ← toB7_sdiff, ← toB7_openIdx]; exact hr)
    exact c5Univ_no_escape (hcand 1 hok_1) (hcand 3 hok_3) (hcand 4 hok_4)
      ((disjB7_toB7_iff _ _).mpr (hFdisj 1 3 (by decide)))
      ((disjB7_toB7_iff _ _).mpr (hFdisj 1 4 (by decide)))
      ((disjB7_toB7_iff _ _).mpr (hFdisj 3 4 (by decide)))
      ((disjB7_toB7_iff _ _).mpr (hFdisj 0 1 (by decide)))
      ((disjB7_toB7_iff _ _).mpr (hFdisj 0 3 (by decide)))
      ((disjB7_toB7_iff _ _).mpr (hFdisj 0 4 (by decide)))
      (by rw [← hX6, ← hPU, ← toB7_union, ← toB7_openIdx]; exact hok_01)
      (by rw [← hX6, ← hPU, ← toB7_union, ← toB7_union, ← toB7_openIdx]; exact hok_340)

/-- **HEADLINE THEOREM 4 — `TCLevel6Derivable` Preserves `Inv7C6` (`TCLevel6Derivable_preserves_Inv7C6`):**
ALL 11 constructors of `TCLevel6Derivable` (`input`, `empty`, `canon_down`, `canon_up`, `r1`, `r2`,
`r4`, `r3`, `hg`, `multiSplitFactorSwapProj`, and `cyclic5`!) preserve the 17-atom inductive
invariant `Inv7C6` on `G7_Cycle6` with `S_Cycle6`! -/
theorem TCLevel6Derivable_preserves_Inv7C6 {X P : Finset (Fin 7)}
    (h : TCLevel6Derivable G7_Cycle6 S_Cycle6 X P) : Inv7C6 X P := by
  induction h with
  | @input p hp _ =>
    simp only [S_Cycle6, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold Inv7C6; decide
  | empty P =>
    simpa only [Inv7C6, toB7_empty] using inv7B7_empty (toB7 P)
  | @canon_down X P hXP _ ih =>
    have hXsubA : X ⊆ G7_Cycle6.ancIn P X := G7_Cycle6.subset_ancIn hXP
    have h1 : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have h2 : X ∩ G7_Cycle6.ancIn P X = X := Finset.inter_eq_left.mpr hXsubA
    simp only [Inv7C6, inv7B7, ← toB7_inter, ← toB7_ancIn, h1, h2] at ih ⊢
    rw [PGIDHorizon.ancIn_ancIn]; exact ih
  | @canon_up X P hXP _ ih =>
    have hXsubA : X ⊆ G7_Cycle6.ancIn P X := G7_Cycle6.subset_ancIn hXP
    have h1 : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have h2 : X ∩ G7_Cycle6.ancIn P X = X := Finset.inter_eq_left.mpr hXsubA
    simp only [Inv7C6, inv7B7, ← toB7_inter, ← toB7_ancIn, h1, h2] at ih ⊢
    rw [PGIDHorizon.ancIn_ancIn] at ih; exact ih
  | @r1 X P X' hXP hX'X _ ih =>
    exact inv7B7_mono_left ((subB7_toB7_iff X P).mpr hXP) ((subB7_toB7_iff X' X).mpr hX'X) ih
  | @r2 X P C hXP hanc _ ih =>
    exact r2_preserves_Inv7C6 C hXP hanc ih
  | @r4 X S₁ S₂ hdisj _ h12 h21 _ _ ihT _ =>
    set P := S₁ ∪ S₂
    set XU := X ∩ P
    set AU := G7_Cycle6.ancIn P XU
    set T := S₂ ∩ AU
    have hopen_eq : openIdx G7_Cycle6 X P S₂ = XU ∩ T := by
      ext v; simp only [openIdx, paSet, XU, T, P, Finset.mem_union, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvS2, hvX | ⟨_, ⟨w, ⟨hw1 | hw2, hwNot2⟩, hdir⟩⟩⟩
        · have hvXU : v ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right _ hvS2⟩
          exact ⟨⟨hvX, Or.inr hvS2⟩, hvS2, G7_Cycle6.inter_subset_ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂))
            (Finset.mem_inter.mpr ⟨hvXU, Finset.mem_union_right _ hvS2⟩)⟩
        · have hvX : v ∈ X := h12 w hw1 v hvS2 hdir
          have hvXU : v ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right _ hvS2⟩
          exact ⟨⟨hvX, Or.inr hvS2⟩, hvS2, G7_Cycle6.inter_subset_ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂))
            (Finset.mem_inter.mpr ⟨hvXU, Finset.mem_union_right _ hvS2⟩)⟩
        · exact absurd hw2 hwNot2
      · rintro ⟨⟨hvX, _⟩, hvS2, _⟩
        exact ⟨hvS2, Or.inl hvX⟩
    have hanc_eq : G7_Cycle6.ancIn S₂ (XU ∩ T) = G7_Cycle6.ancIn T (XU ∩ T) := by
      apply Finset.Subset.antisymm
      · intro v hv
        rcases G7_Cycle6.mem_ancIn_iff.mp hv with ⟨y, hy, hvS2, hpath⟩
        have hlift : ∀ a, Relation.ReflTransGen (G7_Cycle6.dirIn S₂) a y →
            a ∈ T ∧ Relation.ReflTransGen (G7_Cycle6.dirIn T) a y := by
          intro a hp
          induction hp using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2, Relation.ReflTransGen.refl⟩
          | @head p q hpq _ ihp =>
            have hpP : p ∈ P := Finset.mem_union_right _ hpq.1
            have hpAU : p ∈ AU := G7_Cycle6.ancIn_closed hpP (Finset.mem_inter.mp ihp.1).2 hpq.2.2
            have hpT : p ∈ T := Finset.mem_inter.mpr ⟨hpq.1, hpAU⟩
            exact ⟨hpT, Relation.ReflTransGen.head ⟨hpT, ihp.1, hpq.2.2⟩ ihp.2⟩
        rcases hlift v hpath with ⟨hvT, hpathT⟩
        exact G7_Cycle6.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2⟩, hvT, hpathT⟩
      · intro v hv
        rcases G7_Cycle6.mem_ancIn_iff.mp hv with ⟨y, hy, hvT, hpath⟩
        exact G7_Cycle6.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1⟩,
          (Finset.mem_inter.mp hvT).1,
          rtg_mono_c6 (fun a b hab => ⟨(Finset.mem_inter.mp hab.1).1, (Finset.mem_inter.mp hab.2.1).1, hab.2.2⟩) hpath⟩
    have hXUsubAU : XU ⊆ AU := G7_Cycle6.subset_ancIn Finset.inter_subset_right
    have hAUsubP : AU ⊆ P := G7_Cycle6.ancIn_subset P XU
    have hinvAU : Inv7C6 XU AU := by
      have h1 : XU ∩ AU = XU := Finset.inter_eq_left.mpr hXUsubAU
      simp only [Inv7C6, inv7B7, ← toB7_inter, ← toB7_ancIn, h1]
      rw [PGIDHorizon.ancIn_ancIn]
      simpa only [Inv7C6, inv7B7, ← toB7_inter, ← toB7_ancIn] using ihT
    have hedge : r4EdgeCondB7 (toB7 XU) (toB7 AU) (toB7 T) = true := by
      dsimp only [r4EdgeCondB7]
      rw [Bool.and_eq_true, ← toB7_sdiff, ← toB7_paSet, ← toB7_inter, subB7_toB7_iff,
        ← toB7_paSet, ← toB7_inter, subB7_toB7_iff]
      constructor
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huA1, hupa⟩
        rcases Finset.mem_sdiff.mp huA1 with ⟨huAU, huNotT⟩
        have huNotS2 : u ∉ S₂ := fun h => huNotT (Finset.mem_inter.mpr ⟨h, huAU⟩)
        have huS1 : u ∈ S₁ := (Finset.mem_union.mp (hAUsubP huAU)).resolve_right huNotS2
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hupa
        rcases hupa with ⟨v, hvT, hdir⟩
        exact Finset.mem_inter.mpr ⟨h21 v (Finset.mem_inter.mp hvT).1 u huS1 hdir, Finset.mem_union_left _ huS1⟩
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huT, hupa⟩
        have huS2 : u ∈ S₂ := (Finset.mem_inter.mp huT).1
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hupa
        rcases hupa with ⟨v, hvA1, hdir⟩
        rcases Finset.mem_sdiff.mp hvA1 with ⟨hvAU, hvNotT⟩
        have hvNotS2 : v ∉ S₂ := fun h => hvNotT (Finset.mem_inter.mpr ⟨h, hvAU⟩)
        have hvS1 : v ∈ S₁ := (Finset.mem_union.mp (hAUsubP hvAU)).resolve_right hvNotS2
        exact Finset.mem_inter.mpr ⟨h12 v hvS1 u huS2 hdir, Finset.mem_union_right _ huS2⟩
    have hcore := inv7B7_r4_core ((subB7_toB7_iff XU AU).mpr hXUsubAU) hinvAU
      ((subB7_toB7_iff T AU).mpr Finset.inter_subset_right) hedge
    have hXUT_sub_S2 : XU ∩ T ⊆ S₂ := Finset.inter_subset_right.trans Finset.inter_subset_left
    have hXUT_sub_T : XU ∩ T ⊆ T := Finset.inter_subset_right
    simp only [Inv7C6, inv7B7, hopen_eq, ← toB7_inter, ← toB7_ancIn,
      Finset.inter_eq_left.mpr hXUT_sub_S2, hanc_eq]
    simpa only [inv7B7, ← toB7_inter, ← toB7_ancIn, Finset.inter_eq_left.mpr hXUT_sub_T] using hcore
  | @r3 A Mid L X hAM hAL hML _ _ _ _ _ _ ih1 ih2 ih3 =>
    let S3 : Fin 3 → Finset (Fin 7) := ![A, Mid, L]
    have hBP : BlockPartition G7_Cycle6 S3 := by
      refine ⟨fun i j hij => ?_, fun _ _ _ u => u.elim⟩
      fin_cases i <;> fin_cases j <;>
        simp only [S3] at * <;>
        (first | exact absurd rfl hij | exact hAM | exact hAL | exact hML |
          exact hAM.symm | exact hAL.symm | exact hML.symm)
    have hU : Finset.univ.biUnion S3 = A ∪ Mid ∪ L := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      · rintro ((hA | hM) | hL)
        · exact ⟨0, hA⟩
        · exact ⟨1, hM⟩
        · exact ⟨2, hL⟩
    let 𝒥3 : Finset (Finset (Fin 3)) := { {0, 1}, {1, 2}, {1} }
    have hih : ∀ J ∈ 𝒥3, Inv7C6 (openIdx G7_Cycle6 X (Finset.univ.biUnion S3) (J.biUnion S3)) (J.biUnion S3) := by
      intro J hJ
      rw [hU]
      simp only [𝒥3, Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl | rfl
      · have hJ01 : ({0, 1} : Finset (Fin 3)).biUnion S3 = A ∪ Mid := by ext v; simp [S3]
        rw [hJ01]; exact ih1
      · have hJ12 : ({1, 2} : Finset (Fin 3)).biUnion S3 = Mid ∪ L := by ext v; simp [S3]
        rw [hJ12]; exact ih2
      · have hJ1 : ({1} : Finset (Fin 3)).biUnion S3 = Mid := by ext v; simp [S3]
        rw [hJ1]; exact ih3
    have hpath3 : Relation.ReflTransGen (FlipStep (· ∈ 𝒥3)) (fun _ : Fin 3 => false) (fun _ => true) := by
      let w1 : Fin 3 → Bool := ![true, true, false]
      let w2 : Fin 3 → Bool := ![true, false, false]
      have s1 : FlipStep (· ∈ 𝒥3) (fun _ => false) w1 :=
        ⟨{0, 1}, false, by decide, fun i _ => rfl, by funext i; fin_cases i <;> decide⟩
      have s2 : FlipStep (· ∈ 𝒥3) w1 w2 :=
        ⟨{1}, true, by decide, fun i hi => by
          have : i = 1 := Finset.mem_singleton.mp hi; subst this; rfl, by
          funext i; fin_cases i <;> decide⟩
      have s3 : FlipStep (· ∈ 𝒥3) w2 (fun _ => true) :=
        ⟨{1, 2}, false, by decide, fun i hi => by fin_cases i <;> simp_all [w2], by
          funext i; fin_cases i <;> decide⟩
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2) s3
    have hres := hg_preserves_Inv7C6 X 𝒥3 hBP hih hpath3
    rwa [hU] at hres
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_preserves_Inv7C6 X 𝒥 hP ih hr
  | @multiSplitFactorSwapProj K _ _ X_T P_T F_A F_W I_A I_W F I D_anc J ℱ
      hX_sub hF_part hFA_F hFA_FW hF_F hF_FW _ _ _ _
      hI_part hIA_I hIA_IW hI_I hI_IW hIA_sub_PK hI_sub_PS hIW_sub_FW
      hD_sub hdep_FA hdep_Fi hdep_FW _ _ hpath ihK ihX =>
    by_contra hnot
    have hpath_full : Relation.ReflTransGen (FullSwapStep ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) :=
      rtg_mono_c6 (fun _ _ h => multiSplit_to_fullSwapStep7 h) hpath
    set PK := F_A ∪ Finset.univ.biUnion F
    set W := P_T \ X_T
    set Iall := Finset.univ.biUnion I
    have hPK_disj_FW : Disjoint PK F_W := by
      refine Finset.disjoint_union_left.mpr ⟨hFA_FW, Finset.disjoint_left.mpr fun v hvF hvW => ?_⟩
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
    have hIA_sub_W : I_A ⊆ W := by rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hIall_sub_W : Iall ⊆ W := by rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hIW_sub_W : I_W ⊆ W := by rw [← hI_part]; exact Finset.subset_union_right
    have hIA_disj_Iall : Disjoint I_A Iall := Finset.disjoint_right.mpr fun v hv hvA => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
    let v_pin : Fin 7 := if (0 : Fin 7) ∈ P_T then 1 else 2
    have hv_in_SF : ∀ S ∈ ℱ, v_pin ∈ S.biUnion F := by
      intro S hS
      by_contra hvNotSF
      set SF := S.biUnion F
      set SI := S.biUnion I
      set PS := SF ∪ F_W
      set XK := PK \ I_A
      set XS := PS \ (SI ∪ I_W)
      have hSF_sub_PK : SF ⊆ PK :=
        (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S)).trans Finset.subset_union_right
      have hSF_eq_inter : PK ∩ PS = SF := by
        ext v; simp only [PS, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hvPK, hvSF | hvFW⟩
          · exact hvSF
          · exact absurd hvFW (Finset.disjoint_left.mp hPK_disj_FW hvPK)
        · intro hvSF; exact ⟨hSF_sub_PK hvSF, Or.inl hvSF⟩
      have hFW_eq_sdiff : PS \ PK = F_W := by
        ext v; simp only [PS, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hvSF | hvFW, hvNotPK⟩
          · exact absurd (hSF_sub_PK hvSF) hvNotPK
          · exact hvFW
        · intro hvFW; exact ⟨Or.inr hvFW, fun h => Finset.disjoint_left.mp hPK_disj_FW h hvFW⟩
      have hIA_eq_sdiff : PK \ XK = I_A := by
        ext v; simp only [XK, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvPK, hnot⟩
          by_contra hvNotIA; exact hnot ⟨hvPK, hvNotIA⟩
        · intro hvIA; exact ⟨hIA_sub_PK hvIA, fun h => h.2 hvIA⟩
      have hP_eq : PK ∪ PS = P_T := by
        rw [← hF_part]; ext v; simp only [PS, Finset.mem_union]
        exact ⟨fun h => by rcases h with h1 | (h2 | h3); exact Or.inl h1; exact Or.inl (hSF_sub_PK h2); exact Or.inr h3,
               fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)⟩
      have hPW_IA : Disjoint (F_W ∪ paSet G7_Cycle6 F_W) I_A := by
        rw [Finset.disjoint_left]; intro v hvFW hvIA
        have hvW : v ∈ W := hIA_sub_W hvIA
        have hmem := hdep_FW (Finset.mem_inter.mpr ⟨hvFW, hvW⟩)
        rcases Finset.mem_union.mp hmem with hvIall | hvIW
        · exact Finset.disjoint_left.mp hIA_disj_Iall hvIA hvIall
        · exact Finset.disjoint_left.mp hIA_IW hvIA hvIW
      have hSF_IA : SF ∩ I_A ⊆ XS := by
        intro v hv; rcases Finset.mem_inter.mp hv with ⟨hvSF, hvIA⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvSF, fun h => ?_⟩
        rcases Finset.mem_union.mp h with hvSI | hvIW
        · exact Finset.disjoint_left.mp hIA_disj_Iall hvIA
            (Finset.biUnion_subset_biUnion_of_subset_left I (Finset.subset_univ S) hvSI)
        · exact Finset.disjoint_left.mp hIA_IW hvIA hvIW
      have hCoup : Disjoint (paSet G7_Cycle6 (PK \ SF)) (F_W \ XS) := by
        rw [Finset.disjoint_left]; intro u hupa huFWXS
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hupa
        rcases hupa with ⟨v, hvPKSF, hdir⟩
        rcases Finset.mem_sdiff.mp hvPKSF with ⟨hvPK, hvNotSF⟩
        rcases Finset.mem_sdiff.mp huFWXS with ⟨huFW, huNotXS⟩
        have huSIIW : u ∈ SI ∪ I_W := by
          by_contra hnot'; exact huNotXS (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ huFW, hnot'⟩)
        have huW : u ∈ W := by
          rcases Finset.mem_union.mp huSIIW with huSI | huIW
          · exact hIall_sub_W (Finset.biUnion_subset_biUnion_of_subset_left I (Finset.subset_univ S) huSI)
          · exact hIW_sub_W huIW
        have hmem_pa : ∀ (A : Finset (Fin 7)), v ∈ A → u ∈ paSet G7_Cycle6 A := fun A hvA => by
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hvA, hdir⟩
        have huNotIW : u ∉ I_W := by
          intro huIW
          rcases Finset.mem_union.mp hvPK with hvFA | hvFall
          · have huIA : u ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa F_A hvFA), huW⟩)
            exact Finset.disjoint_left.mp hIA_IW huIA huIW
          · rcases Finset.mem_biUnion.mp hvFall with ⟨i, _, hvi⟩
            have hmem := hdep_Fi i (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa (F i) hvi), huW⟩)
            rcases Finset.mem_union.mp hmem with huD | huIi
            · exact Finset.disjoint_left.mp hIA_IW (hD_sub i huD) huIW
            · exact Finset.disjoint_left.mp (hI_IW i) huIi huIW
        have huSI : u ∈ SI := (Finset.mem_union.mp huSIIW).resolve_right huNotIW
        rcases Finset.mem_biUnion.mp huSI with ⟨k₀, hk₀S, huk₀⟩
        have huNotIA : u ∉ I_A := fun h => Finset.disjoint_left.mp (hIA_I k₀) h huk₀
        have hvNotFA : v ∉ F_A := fun hvFA => huNotIA (hdep_FA (Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (hmem_pa F_A hvFA), huW⟩))
        have hvFall : v ∈ Finset.univ.biUnion F := (Finset.mem_union.mp hvPK).resolve_left hvNotFA
        rcases Finset.mem_biUnion.mp hvFall with ⟨k₁, _, hvk₁⟩
        have hmem := hdep_Fi k₁ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa (F k₁) hvk₁), huW⟩)
        have huk₁ : u ∈ I k₁ := (Finset.mem_union.mp hmem).resolve_left (fun huD => huNotIA (hD_sub k₁ huD))
        have hk_eq : k₁ = k₀ := by
          by_contra hne; exact Finset.disjoint_left.mp (hI_I k₁ k₀ hne) huk₁ huk₀
        exact hvNotSF (Finset.mem_biUnion.mpr ⟨k₁, hk_eq ▸ hk₀S, hvk₁⟩)
      have hpinB : (if (unionB7 (toB7 PK) (toB7 PS)).b0 then (interB7 (toB7 PK) (toB7 PS)).b1
          else (interB7 (toB7 PK) (toB7 PS)).b2) = false := by
        rw [← toB7_union, hP_eq, ← toB7_inter, hSF_eq_inter]
        by_cases h0 : (0 : Fin 7) ∈ P_T
        · simp [v_pin, h0] at hvNotSF; simp [toB7, h0, hvNotSF]
        · simp [v_pin, h0] at hvNotSF; simp [toB7, h0, hvNotSF]
      have hcore := msPinB7_core
        ((subB7_toB7_iff XK PK).mpr Finset.sdiff_subset) ihK
        ((subB7_toB7_iff XS PS).mpr Finset.sdiff_subset) (ihX S hS)
        hpinB
        (by simp only [← toB7_sdiff, hFW_eq_sdiff, hIA_eq_sdiff, ← toB7_paSet, ← toB7_union,
              disjB7_toB7_iff]; exact hPW_IA)
        (by simp only [← toB7_inter, hSF_eq_inter, ← toB7_sdiff, hIA_eq_sdiff, subB7_toB7_iff]
            exact hSF_IA)
        (by simp only [← toB7_inter, hSF_eq_inter, ← toB7_sdiff, hFW_eq_sdiff, ← toB7_paSet,
              disjB7_toB7_iff]; exact hCoup)
      set maxXT := (XK \ SF) ∪ ((XS ∩ SF) \ I_A) ∪ (XS ∩ F_W)
      have hXT_sub_max : X_T ⊆ maxXT := by
        intro v hvX
        have hvP : v ∈ P_T := hX_sub hvX
        have hvNotW : v ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hvX
        have hvNotIA : v ∉ I_A := fun h => hvNotW (hIA_sub_W h)
        have hvNotSI : v ∉ SI := fun h =>
          hvNotW (hIall_sub_W (Finset.biUnion_subset_biUnion_of_subset_left I (Finset.subset_univ S) h))
        have hvNotIW : v ∉ I_W := fun h => hvNotW (hIW_sub_W h)
        rw [← hF_part, Finset.mem_union] at hvP
        rcases hvP with hvPK | hvFW
        · by_cases hvSF : v ∈ SF
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvSF,
                by simp [hvNotSI, hvNotIW]⟩, hvSF⟩, hvNotIA⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvPK, hvNotIA⟩, hvSF⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ hvFW, by simp [hvNotSI, hvNotIW]⟩, hvFW⟩
      have hmax_sub_P : maxXT ⊆ P_T := by
        rw [← hF_part]
        refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
        · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans Finset.subset_union_left
        · exact (Finset.sdiff_subset.trans Finset.inter_subset_right).trans (hSF_sub_PK.trans Finset.subset_union_left)
        · exact Finset.inter_subset_right.trans Finset.subset_union_right
      have hmax_inv : Inv7C6 maxXT P_T := by
        have hcore' : inv7B7 (toB7 maxXT) (toB7 P_T) = true := by
          simp only [← toB7_inter, hSF_eq_inter, ← toB7_sdiff, hIA_eq_sdiff, hFW_eq_sdiff,
            ← toB7_union, hP_eq] at hcore
          exact hcore
        exact hcore'
      exact hnot (inv7B7_mono_left ((subB7_toB7_iff maxXT P_T).mpr hmax_sub_P)
        ((subB7_toB7_iff X_T maxXT).mpr hXT_sub_max) hmax_inv)
    obtain ⟨S₀, hS₀⟩ := exists_mem_of_fullPath_c6 hpath_full
    have hvS₀ := hv_in_SF S₀ hS₀
    rcases Finset.mem_biUnion.mp hvS₀ with ⟨i₀, _, hvFi₀⟩
    obtain ⟨S₁, hS₁, hi₀NotS₁⟩ := no_universal_idx_full_c6 hpath_full i₀
    rcases Finset.mem_biUnion.mp (hv_in_SF S₁ hS₁) with ⟨j, hjS₁, hvFj⟩
    have hne : j ≠ i₀ := fun h => hi₀NotS₁ (h ▸ hjS₁)
    exact Finset.disjoint_left.mp (hF_F j i₀ hne) hvFj hvFi₀
  | @cyclic5 X_T P_T F I hXT hFp hFdisj _ hIp hIdisj _ hDep _ _ _ _ _ ih01 ih340 ih0123 ih2340 ih4012 =>
    exact cyclic5_preserves_Inv7C6 F I hXT hFp hFdisj hIp hIdisj hDep ih01 ih340 ih0123 ih2340 ih4012

/-- **`G7_Cycle6` target `{6}` is NOT derivable in `TCLevel6Derivable`!** -/
theorem g7_cycle6_target_not_TCLevel6Derivable :
    ¬ TCLevel6Derivable G7_Cycle6 S_Cycle6 {6} Finset.univ := by
  intro h
  have hinv := TCLevel6Derivable_preserves_Inv7C6 h
  unfold Inv7C6 at hinv
  have hfalse : inv7B7 (toB7 ({6} : Finset (Fin 7))) (toB7 (Finset.univ : Finset (Fin 7))) = false := by
    decide
  rw [hfalse] at hinv
  exact Bool.false_ne_true hinv

/-- **HEADLINE THEOREM 5 (`g7_cycle6_target_not_TCLevel6Identifies`):**
`G7_Cycle6` target `({6}, ∅)` is NOT identifiable in `TCLevel6Identifies`! -/
theorem g7_cycle6_target_not_TCLevel6Identifies :
    ¬ TCLevel6Identifies G7_Cycle6 S_Cycle6 {6} ∅ := by
  intro h
  unfold TCLevel6Identifies at h
  have hU : (Finset.univ \ (∅ : Finset (Fin 7))) = Finset.univ := by decide
  rw [hU] at h
  exact g7_cycle6_target_not_TCLevel6Derivable h

/-- **HEADLINE THEOREM 6 — General Incompleteness of Level-6 `TCLevel6`
(`tcLevel6_incomplete_general`):**
Even at `n = 7` on a Markovian DAG (`G7_Cycle6`, 6 premises), `TCLevel6` is strictly incomplete
for all-models `PGIdentifiable`! -/
theorem tcLevel6_incomplete_general :
    ∃ (G : SemiMarkovianGraph (Fin 7) Empty)
      (𝒟 : Finset (Finset (Fin 7) × Finset (Fin 7)))
      (X Y : Finset (Fin 7)),
      PGIdentifiable G 𝒟 X Y ∧ ¬ TCLevel6Identifies G 𝒟 X Y :=
  ⟨G7_Cycle6, S_Cycle6, {6}, ∅, g7_cycle6_target_PGIdentifiable,
    g7_cycle6_target_not_TCLevel6Identifies⟩

end G7Bridge

/-! ### Part 5: Level-7 Calculus `TCLevel7Derivable` & Strict 7-Level Separation `TCLevel6 ⊊ TCLevel7` -/

section Level7Calculus

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Level-7 All-Models Calculus `TCLevel7 := TCLevel6 + ADMG 6-Block Wrap-Around Nilpotent-Quotient Trace`:**
Extends `TCLevel6` with the Level-7 spectral trace rule `cyclic6Nilp` (`admgCyclic6Nilp_PGIdentifiable`),
valid on ALL finite semi-Markovian ADMGs with zero positivity and zero rank assumptions. -/
inductive TCLevel7Derivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TCLevel7Derivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TCLevel7Derivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TCLevel7Derivable G 𝒟 X P →
      TCLevel7Derivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TCLevel7Derivable G 𝒟 X (G.ancIn P X) →
      TCLevel7Derivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TCLevel7Derivable G 𝒟 X P →
      TCLevel7Derivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TCLevel7Derivable G 𝒟 X P →
      TCLevel7Derivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TCLevel7Derivable G 𝒟 X (S₁ ∪ S₂) →
      TCLevel7Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TCLevel7Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TCLevel7Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TCLevel7Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TCLevel7Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TCLevel7Derivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TCLevel7Derivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TCLevel7Derivable G 𝒟 X (Finset.univ.biUnion S)
  | multiSplitFactorSwapProj {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_A F_W I_A I_W : Finset V} {F I D_anc : K → Finset V}
      (J : Finset K) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T →
      F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T →
      (∀ i, Disjoint F_A (F i)) → Disjoint F_A F_W →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, Disjoint (F i) F_W) →
      (∀ i, NoCrossLatent G F_A (F i)) → NoCrossLatent G F_A F_W →
      (∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) → (∀ i, NoCrossLatent G (F i) F_W) →
      I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T →
      (∀ i, Disjoint I_A (I i)) → Disjoint I_A I_W →
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) → (∀ i, Disjoint (I i) I_W) →
      I_A ⊆ F_A ∪ Finset.univ.biUnion F →
      (∀ i, I i ⊆ F i ∪ F_W) → I_W ⊆ F_W →
      (∀ i, D_anc i ⊆ I_A) →
      (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A →
      (∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i) →
      (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W →
      TCLevel7Derivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TCLevel7Derivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) →
      TCLevel7Derivable G 𝒟 X_T P_T
  | cyclic5 {X_T P_T : Finset V} (F I : Fin 5 → Finset V) :
      X_T ⊆ P_T →
      F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4 = P_T →
      (∀ r s : Fin 5, r ≠ s → Disjoint (F r) (F s)) →
      (∀ r s : Fin 5, r ≠ s → NoCrossLatent G (F r) (F s)) →
      I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 = P_T \ X_T →
      (∀ r s : Fin 5, r ≠ s → Disjoint (I r) (I s)) →
      (∀ r : Fin 5, I (r + 1) ⊆ F r ∪ F (r + 1)) →
      (∀ r : Fin 5, (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1)) →
      TCLevel7Derivable G 𝒟 ((F 0 ∪ F 1) \ I 1) (F 0 ∪ F 1) →
      TCLevel7Derivable G 𝒟 ((F 3 ∪ F 4 ∪ F 0) \ (I 4 ∪ I 0)) (F 3 ∪ F 4 ∪ F 0) →
      TCLevel7Derivable G 𝒟 ((F 0 ∪ F 1 ∪ F 2 ∪ F 3) \ (I 1 ∪ I 2 ∪ I 3)) (F 0 ∪ F 1 ∪ F 2 ∪ F 3) →
      TCLevel7Derivable G 𝒟 ((F 2 ∪ F 3 ∪ F 4 ∪ F 0) \ (I 3 ∪ I 4 ∪ I 0)) (F 2 ∪ F 3 ∪ F 4 ∪ F 0) →
      TCLevel7Derivable G 𝒟 ((F 4 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2)) (F 4 ∪ F 0 ∪ F 1 ∪ F 2) →
      TCLevel7Derivable G 𝒟 X_T P_T
  | cyclic6Nilp {X_T P_T : Finset V} (F I : Fin 6 → Finset V) :
      X_T ⊆ P_T →
      F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4 ∪ F 5 = P_T →
      (∀ r s : Fin 6, r ≠ s → Disjoint (F r) (F s)) →
      (∀ r s : Fin 6, r ≠ s → NoCrossLatent G (F r) (F s)) →
      I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 ∪ I 5 = P_T \ X_T →
      (∀ r s : Fin 6, r ≠ s → Disjoint (I r) (I s)) →
      (∀ r : Fin 6, I (r + 1) ⊆ F r ∪ F (r + 1)) →
      (∀ r : Fin 6, (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1)) →
      TCLevel7Derivable G 𝒟 ((F 0 ∪ F 1) \ I 1) (F 0 ∪ F 1) →
      TCLevel7Derivable G 𝒟 ((F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4) \ (I 1 ∪ I 2 ∪ I 3 ∪ I 4))
        (F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4) →
      TCLevel7Derivable G 𝒟 ((F 1 ∪ F 2 ∪ F 3) \ (I 2 ∪ I 3)) (F 1 ∪ F 2 ∪ F 3) →
      TCLevel7Derivable G 𝒟 ((F 2 ∪ F 3 ∪ F 4 ∪ F 5 ∪ F 0) \ (I 3 ∪ I 4 ∪ I 5 ∪ I 0))
        (F 2 ∪ F 3 ∪ F 4 ∪ F 5 ∪ F 0) →
      TCLevel7Derivable G 𝒟 ((F 4 ∪ F 5 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 5 ∪ I 0 ∪ I 1 ∪ I 2))
        (F 4 ∪ F 5 ∪ F 0 ∪ F 1 ∪ F 2) →
      TCLevel7Derivable G 𝒟 ((F 5 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2))
        (F 5 ∪ F 0 ∪ F 1 ∪ F 2) →
      TCLevel7Derivable G 𝒟 X_T P_T

/-- `TCLevel7` identifies target `(X, Y)`. -/
def TCLevel7Identifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TCLevel7Derivable G 𝒟 X (Finset.univ \ Y)

/-- **HEADLINE THEOREM 7 — Full Soundness of `TCLevel7` on ALL Semi-Markovian ADMGs
(`TCLevel7Derivable.sound`):** -/
theorem TCLevel7Derivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCLevel7Derivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp _ =>
    intro Dom M₁ M₂ _ _ heq obs; rw [compl_compl']; exact heq p hp obs
  | empty P =>
    intro Dom M₁ M₂ _ _ _ obs; rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @r2 X P C hXP hanc _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
      (ih Dom M₁ M₂ h₁ h₂ heq) obs
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    have eT := ihT Dom M₁ M₂ h₁ h₂ heq obs
    have e1 := ih1 Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
    have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
    have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
    show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
    rw [← e1'] at eT; exact mul_left_cancel₀ (ne_of_gt hpos) eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact r3_PGIdentifiable 𝒟 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_PGIdentifiable hP 𝒟 X 𝒥 ih hr
  | multiSplitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact admgMultiSplitFactorSwapProj_PGIdentifiable J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX hpath
  | cyclic5 F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep _ _ _ _ _ ih01 ih340 ih0123 ih2340 ih4012 =>
    exact admgCyclic5_PGIdentifiable F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
      ih01 ih340 ih0123 ih2340 ih4012
  | cyclic6Nilp F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep _ _ _ _ _ _
      ih02 ih05 ih13 ih25 ih45 ih54 =>
    exact admgCyclic6Nilp_PGIdentifiable F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
      ih02 ih05 ih13 ih25 ih45 ih54

theorem TCLevel7Identifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TCLevel7Identifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TCLevel7Derivable.sound h; rwa [compl_compl'] at this

/-- Every `TCLevel6`-derivable atom is `TCLevel7`-derivable. -/
theorem TCLevel6Derivable.toTCLevel7 {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCLevel6Derivable G 𝒟 X P) :
    TCLevel7Derivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TCLevel7Derivable.input hp hd
  | empty P => exact TCLevel7Derivable.empty P
  | canon_down hXP _ ih => exact TCLevel7Derivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCLevel7Derivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCLevel7Derivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCLevel7Derivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TCLevel7Derivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCLevel7Derivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCLevel7Derivable.hg X 𝒥 hP ih hr
  | multiSplitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact TCLevel7Derivable.multiSplitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX hpath
  | cyclic5 F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep _ _ _ _ _ ih01 ih340 ih0123 ih2340 ih4012 =>
    exact TCLevel7Derivable.cyclic5 F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
      ih01 ih340 ih0123 ih2340 ih4012

theorem TCLevel6Identifies.toTCLevel7 {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} (h : TCLevel6Identifies G 𝒟 X Y) :
    TCLevel7Identifies G 𝒟 X Y :=
  TCLevel6Derivable.toTCLevel7 h

/-- `G7_Cycle6` target `({6}, ∅)` IS derivable in `TCLevel7Identifies`! -/
theorem g7_cycle6_target_TCLevel7Identifies :
    TCLevel7Identifies G7_Cycle6 S_Cycle6 {6} ∅ := by
  unfold TCLevel7Identifies
  have hP : (Finset.univ \ (∅ : Finset (Fin 7))) = Finset.univ := by decide
  rw [hP]
  let F : Fin 6 → Finset (Fin 7) := ![{1}, {2}, {3}, {4}, {5}, {0, 6}]
  let I : Fin 6 → Finset (Fin 7) := ![{0}, {1}, {2}, {3}, {4}, {5}]
  refine TCLevel7Derivable.cyclic6Nilp F I
    (by decide) (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun _ _ _ u => u.elim)
    (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun r => by fin_cases r <;> decide)
    (fun r => by fin_cases r <;> decide)
    ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : (F 0 ∪ F 1) \ I 1 = {2} := by decide
    have h2 : F 0 ∪ F 1 = Finset.univ \ ({0, 3, 4, 5, 6} : Finset (Fin 7)) := by decide
    rw [h1, h2]; exact TCLevel7Derivable.input (p := ({2}, {0, 3, 4, 5, 6})) (by decide) (by decide)
  · have h1 : (F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4) \ (I 1 ∪ I 2 ∪ I 3 ∪ I 4) = {5} := by decide
    have h2 : F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4 = Finset.univ \ ({0, 6} : Finset (Fin 7)) := by decide
    rw [h1, h2]; exact TCLevel7Derivable.input (p := ({5}, {0, 6})) (by decide) (by decide)
  · have h1 : (F 1 ∪ F 2 ∪ F 3) \ (I 2 ∪ I 3) = {4} := by decide
    have h2 : F 1 ∪ F 2 ∪ F 3 = Finset.univ \ ({0, 1, 5, 6} : Finset (Fin 7)) := by decide
    rw [h1, h2]; exact TCLevel7Derivable.input (p := ({4}, {0, 1, 5, 6})) (by decide) (by decide)
  · have h1 : (F 2 ∪ F 3 ∪ F 4 ∪ F 5 ∪ F 0) \ (I 3 ∪ I 4 ∪ I 5 ∪ I 0) = {1, 6} := by decide
    have h2 : F 2 ∪ F 3 ∪ F 4 ∪ F 5 ∪ F 0 = Finset.univ \ ({2} : Finset (Fin 7)) := by decide
    rw [h1, h2]; exact TCLevel7Derivable.input (p := ({1, 6}, {2})) (by decide) (by decide)
  · have h1 : (F 4 ∪ F 5 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 5 ∪ I 0 ∪ I 1 ∪ I 2) = {3, 6} := by decide
    have h2 : F 4 ∪ F 5 ∪ F 0 ∪ F 1 ∪ F 2 = Finset.univ \ ({4} : Finset (Fin 7)) := by decide
    rw [h1, h2]; exact TCLevel7Derivable.input (p := ({3, 6}, {4})) (by decide) (by decide)
  · have h1 : (F 5 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2) = {3, 6} := by decide
    have h2 : F 5 ∪ F 0 ∪ F 1 ∪ F 2 = Finset.univ \ ({4, 5} : Finset (Fin 7)) := by decide
    rw [h1, h2]; exact TCLevel7Derivable.input (p := ({3, 6}, {4, 5})) (by decide) (by decide)

/-- **HEADLINE THEOREM 8 — Strict 7-Level Separation `TCLevel6 ⊊ TCLevel7`
(`tcLevel7_strictly_stronger_than_tcLevel6`):**
Completes the **FORMALLY AUDITED 7-LEVEL STRICT HIERARCHY** over all finite domains:
`TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6 ⊊ TCLevel7`! -/
theorem tcLevel7_strictly_stronger_than_tcLevel6 :
    (∀ {V' U' : Type} [Fintype V'] [DecidableEq V'] [Fintype U'] [DecidableEq U']
       (G : SemiMarkovianGraph V' U') (𝒟 : Finset (Finset V' × Finset V')) (X Y : Finset V'),
       TCLevel6Identifies G 𝒟 X Y → TCLevel7Identifies G 𝒟 X Y) ∧
    (∃ (G : SemiMarkovianGraph (Fin 7) Empty)
       (𝒟 : Finset (Finset (Fin 7) × Finset (Fin 7)))
       (X Y : Finset (Fin 7)),
       TCLevel7Identifies G 𝒟 X Y ∧ ¬ TCLevel6Identifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => TCLevel6Identifies.toTCLevel7 h,
   ⟨G7_Cycle6, S_Cycle6, {6}, ∅, g7_cycle6_target_TCLevel7Identifies,
     g7_cycle6_target_not_TCLevel6Identifies⟩⟩

end Level7Calculus

end TCLevel7Cycle6
end Causality
