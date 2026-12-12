import Causality.TCFactorSwapProj
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# Level-6 Two-Sided Generalized-Inverse Projector Rule (`CyclicLRProj` & `G6_Cycle5`)

Formalizes the **Level-6 Two-Sided Generalized-Inverse Projector Trace Rule (`CyclicLRProj`)**
discovered beyond BOTH `TCUnified` and `TCMultiSplit`, with ZERO positivity, ZERO rank, and
ZERO invertibility assumptions:

## Headline Theorems
1. **`exists_generalized_inverse` (Universal Reflexive/Inner Generalized Inverse over `ℝ`):**
   Every finite real matrix `A : Matrix m n ℝ` admits `G : Matrix n m ℝ` with `A * G * A = A`
   (proved directly via `Submodule.exists_isCompl` on `ker` and `range`, no SVD needed).
2. **`cyclic_lr_proj_trace_eq` (Pure 10-Line Two-Sided Projector Trace Theorem):**
   For ANY finite index types `n₀, n₂, n₃, n₄` and ANY real matrices
   `W : Matrix n₀ n₂ ℝ`, `X, X' : Matrix n₂ n₃ ℝ`, `Y, Y' : Matrix n₃ n₄ ℝ`, `Z, Z' : Matrix n₄ n₀ ℝ`:
   if `W * X * Y = W * X' * Y'`, `Z * W * X = Z' * W * X'`, and `X * Y * Z * W = X' * Y * Z * W`,
   then **`(W * X * Y * Z).trace = (W * X' * Y' * Z').trace`**!
3. **`cyclic5_trace_eq` (5-Factor Cyclic Matrix Trace Theorem):**
   If `M₀ M₁ = M₀' M₁'`, `M₃ M₄ M₀ = M₃' M₄' M₀'`, `M₀ M₁ M₂ M₃ = M₀' M₁' M₂' M₃'`,
   `M₂ M₃ M₄ M₀ = M₂' M₃' M₄' M₀'`, and `M₄ M₀ M₁ M₂ = M₄' M₀' M₁' M₂'`, then
   **`(M₀ * M₁ * M₂ * M₃ * M₄).trace = (M₀' * M₁' * M₂' * M₃' * M₄').trace`**!
4. **`admgCyclic5_PGIdentifiable` (General Semi-Markovian ADMG 5-Block CyclicLRProj Rule):**
   For ANY finite semi-Markovian ADMG `G`, ANY target `(X_T, P_T)`, ANY 5 pairwise disjoint,
   pairwise `NoCrossLatent` factor blocks `F : Fin 5 → Finset V` (`⋃_r F r = P_T`, arbitrary
   internal bidirected edges inside each `F r`!), and ANY 5 pairwise disjoint summed-variable
   blocks `I : Fin 5 → Finset V` (`⋃_r I r = P_T \ X_T`) forming a cyclic dependency chain
   `(F r ∪ pa(F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1)` and `I (r + 1) ⊆ F r ∪ F (r + 1)`, the
   5 cyclic arc premises uniquely identify `Q(X_T, univ \ P_T)` over ALL finite domains!
5. **Concrete 6-Node Benchmarks (`G6_Cycle5` & Confounded `G6_Cycle5_conf`):**
   - `g6_cycle5_target_PGIdentifiable`: On the 6-node Markovian DAG `G6_Cycle5`
     (`0→1, 1→2, 2→3, 3→4, 4→5, 0→5`), the 5-premise family
     `S5_Cycle5 = {({2},{0,3,4,5}), ({1,5},{2,3}), ({4},{0,5}), ({1,5},{2}), ({3,5},{4})}`
     identifies `P(5) = Q({5}, ∅)` over all finite domains.
   - `g6_cycle5_conf_target_PGIdentifiable`: Identical 5 premises ALSO identify `P(5)` on the
     confounded 6-node ADMG `G6_Cycle5_conf` adding `0 ↔ 5`!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCCyclicLRProj

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness

/-! ### Part 1: Pure Matrix Algebra (`exists_generalized_inverse`, `cyclic_lr_proj_trace_eq`, `cyclic5_trace_eq`) -/

section MatrixAlgebra

/-- Every finite real matrix `A : Matrix m n ℝ` admits a generalized inverse `G : Matrix n m ℝ`
satisfying `A * G * A = A` (proved via linear complements of `ker` and `range`, ZERO SVD needed). -/
theorem exists_generalized_inverse
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ∃ G : Matrix n m ℝ, A * G * A = A := by
  let f : (n → ℝ) →ₗ[ℝ] (m → ℝ) := Matrix.toLin' A
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨R', hR'⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let fK : K' →ₗ[ℝ] LinearMap.range f := f.rangeRestrict.comp K'.subtype
  have hinj : Function.Injective fK := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hfx : f x.val = 0 := by
      have h1 : fK x = 0 := LinearMap.mem_ker.mp hx
      exact congrArg Subtype.val h1
    have hmem : x.val ∈ LinearMap.ker f ⊓ K' := ⟨LinearMap.mem_ker.mpr hfx, x.property⟩
    rw [hK'.inf_eq_bot] at hmem
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp hmem)
  have hsurj : Function.Surjective fK := by
    rintro ⟨y, v, rfl⟩
    have hv : v ∈ LinearMap.ker f ⊔ K' := by rw [hK'.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨v₂, hv₂⟩, Subtype.ext ?_⟩
    change f v₂ = f (v₁ + v₂)
    rw [map_add, LinearMap.mem_ker.mp hv₁, zero_add]
  let e : K' ≃ₗ[ℝ] LinearMap.range f := LinearEquiv.ofBijective fK ⟨hinj, hsurj⟩
  let proj : (m → ℝ) →ₗ[ℝ] LinearMap.range f := Submodule.projectionOnto (LinearMap.range f) R' hR'
  let g : (m → ℝ) →ₗ[ℝ] (n → ℝ) := K'.subtype.comp (e.symm.toLinearMap.comp proj)
  let G : Matrix n m ℝ := Matrix.toLin'.symm g
  refine ⟨G, ?_⟩
  apply Matrix.toLin'.injective
  have hGlin : Matrix.toLin' G = g := Matrix.toLin'.apply_symm_apply g
  have hcomp : Matrix.toLin' (A * G * A) = f.comp (g.comp f) := by
    simp only [f, Matrix.toLin'_mul, hGlin, LinearMap.comp_assoc]
  rw [hcomp]
  apply LinearMap.ext
  intro v
  change f (g (f v)) = f v
  have hp : proj (f v) = ⟨f v, ⟨v, rfl⟩⟩ :=
    Submodule.projectionOnto_apply_left hR' ⟨f v, ⟨v, rfl⟩⟩
  have h1 : g (f v) = K'.subtype (e.symm ⟨f v, ⟨v, rfl⟩⟩) := by
    simp only [g, LinearMap.comp_apply, hp]
    rfl
  rw [h1]
  have h2 : f (K'.subtype (e.symm ⟨f v, ⟨v, rfl⟩⟩)) = (e (e.symm ⟨f v, ⟨v, rfl⟩⟩)).val := rfl
  rw [h2, e.apply_symm_apply]

/-- **Level-6 Two-Sided Generalized-Inverse Projector Trace Theorem (`cyclic_lr_proj_trace_eq`):**
Over ANY finite index types and ANY real matrices (ZERO positivity, ZERO rank assumptions!),
if `W * X * Y = W * X' * Y'`, `Z * W * X = Z' * W * X'`, and `X * Y * Z * W = X' * Y * Z * W`,
then `(W * X * Y * Z).trace = (W * X' * Y' * Z').trace`! -/
theorem cyclic_lr_proj_trace_eq
    {n₀ n₂ n₃ n₄ : Type}
    [Fintype n₀] [DecidableEq n₀] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] [Fintype n₄] [DecidableEq n₄]
    (W : Matrix n₀ n₂ ℝ) (X X' : Matrix n₂ n₃ ℝ)
    (Y Y' : Matrix n₃ n₄ ℝ) (Z Z' : Matrix n₄ n₀ ℝ)
    (h1 : W * X * Y = W * X' * Y')
    (h2 : Z * W * X = Z' * W * X')
    (h3 : X * Y * Z * W = X' * Y * Z * W) :
    (W * X * Y * Z).trace = (W * X' * Y' * Z').trace := by
  obtain ⟨G, hG⟩ := exists_generalized_inverse (W * X')
  have hL : (W * X' * G) * (W * X * Y) = W * X * Y := by
    calc (W * X' * G) * (W * X * Y)
        = (W * X' * G) * (W * X' * Y') := by rw [h1]
      _ = ((W * X') * G * (W * X')) * Y' := by simp only [Matrix.mul_assoc]
      _ = (W * X') * Y' := by rw [hG]
      _ = W * X * Y := h1.symm
  have hR : (Z * W * X) * (G * W * X') = Z * W * X := by
    calc (Z * W * X) * (G * W * X')
        = (Z' * W * X') * (G * W * X') := by rw [h2]
      _ = Z' * ((W * X') * G * (W * X')) := by simp only [Matrix.mul_assoc]
      _ = Z' * (W * X') := by rw [hG]
      _ = Z * W * X := by rw [← Matrix.mul_assoc, ← h2]
  symm
  calc (W * X' * Y' * Z').trace
      = ((W * X * Y) * Z').trace := by rw [← h1]
    _ = (((W * X' * G) * (W * X * Y)) * Z').trace := by rw [hL]
    _ = ((W * X') * (G * W * X * Y * Z')).trace := by simp only [Matrix.mul_assoc]
    _ = ((G * W * X * Y * Z') * (W * X')).trace := Matrix.trace_mul_comm _ _
    _ = (G * W * X * Y * (Z' * W * X')).trace := by simp only [Matrix.mul_assoc]
    _ = (G * W * X * Y * (Z * W * X)).trace := by rw [← h2]
    _ = (G * W * (X * Y * Z * W) * X).trace := by simp only [Matrix.mul_assoc]
    _ = (G * W * (X' * Y * Z * W) * X).trace := by rw [h3]
    _ = ((G * W * X') * (Y * (Z * W * X))).trace := by simp only [Matrix.mul_assoc]
    _ = ((Y * (Z * W * X)) * (G * W * X')).trace := Matrix.trace_mul_comm _ _
    _ = (Y * ((Z * W * X) * (G * W * X'))).trace := by simp only [Matrix.mul_assoc]
    _ = (Y * (Z * W * X)).trace := by rw [hR]
    _ = ((Y * Z) * (W * X)).trace := by simp only [Matrix.mul_assoc]
    _ = ((W * X) * (Y * Z)).trace := Matrix.trace_mul_comm _ _
    _ = (W * X * Y * Z).trace := by simp only [Matrix.mul_assoc]

/-- **5-Factor Cyclic Matrix Trace Theorem (`cyclic5_trace_eq`):**
Five contiguous matrix products on a 5-cycle determine the full 5-factor trace with ZERO
positivity and ZERO rank assumptions! -/
theorem cyclic5_trace_eq
    {n₀ n₁ n₂ n₃ n₄ : Type}
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    [Fintype n₄] [DecidableEq n₄]
    (M₀ M₀' : Matrix n₀ n₁ ℝ) (M₁ M₁' : Matrix n₁ n₂ ℝ)
    (M₂ M₂' : Matrix n₂ n₃ ℝ) (M₃ M₃' : Matrix n₃ n₄ ℝ)
    (M₄ M₄' : Matrix n₄ n₀ ℝ)
    (h01 : M₀ * M₁ = M₀' * M₁')
    (h340 : M₃ * M₄ * M₀ = M₃' * M₄' * M₀')
    (h0123 : M₀ * M₁ * M₂ * M₃ = M₀' * M₁' * M₂' * M₃')
    (h2340 : M₂ * M₃ * M₄ * M₀ = M₂' * M₃' * M₄' * M₀')
    (h4012 : M₄ * M₀ * M₁ * M₂ = M₄' * M₀' * M₁' * M₂') :
    (M₀ * M₁ * M₂ * M₃ * M₄).trace = (M₀' * M₁' * M₂' * M₃' * M₄').trace := by
  let W : Matrix n₀ n₂ ℝ := M₀ * M₁
  have h1 : W * M₂ * M₃ = W * M₂' * M₃' := by
    calc W * M₂ * M₃ = M₀ * M₁ * M₂ * M₃ := rfl
      _ = M₀' * M₁' * M₂' * M₃' := h0123
      _ = W * M₂' * M₃' := by rw [← h01]
  have h2 : M₄ * W * M₂ = M₄' * W * M₂' := by
    show M₄ * (M₀ * M₁) * M₂ = M₄' * (M₀ * M₁) * M₂'
    rw [h01]
    calc M₄ * (M₀' * M₁') * M₂ = M₄ * (M₀ * M₁) * M₂ := by rw [← h01]
      _ = M₄ * M₀ * M₁ * M₂ := by simp only [Matrix.mul_assoc]
      _ = M₄' * M₀' * M₁' * M₂' := h4012
      _ = M₄' * (M₀' * M₁') * M₂' := by simp only [Matrix.mul_assoc]
  have h3 : M₂ * M₃ * M₄ * W = M₂' * M₃ * M₄ * W := by
    show M₂ * M₃ * M₄ * (M₀ * M₁) = M₂' * M₃ * M₄ * (M₀ * M₁)
    calc M₂ * M₃ * M₄ * (M₀ * M₁)
        = (M₂ * M₃ * M₄ * M₀) * M₁ := by simp only [Matrix.mul_assoc]
      _ = (M₂' * M₃' * M₄' * M₀') * M₁ := by rw [h2340]
      _ = M₂' * (M₃' * M₄' * M₀') * M₁ := by simp only [Matrix.mul_assoc]
      _ = M₂' * (M₃ * M₄ * M₀) * M₁ := by rw [← h340]
      _ = M₂' * M₃ * M₄ * (M₀ * M₁) := by simp only [Matrix.mul_assoc]
  have htr := cyclic_lr_proj_trace_eq W M₂ M₂' M₃ M₃' M₄ M₄' h1 h2 h3
  simpa only [W, h01, Matrix.mul_assoc] using htr

end MatrixAlgebra

/-! ### Part 2: General Semi-Markovian ADMG 5-Block CyclicLRProj Rule (`admgCyclic5_PGIdentifiable`) -/

section ADMGCyclic5

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def splitSubC {D : ObsDomain V} (A : Finset V) :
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

private def patchC {D : ObsDomain V} (A : Finset V) (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) : ObsAssign D :=
  fun w => if hw : w ∈ A then x ⟨w, hw⟩ else o w

omit [Fintype V] in
private lemma patchC_notMem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∉ A) :
    patchC A x o w = o w := by simp [patchC, hw]

omit [Fintype V] in
private lemma patchC_mem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∈ A) :
    patchC A x o w = x ⟨w, hw⟩ := by simp [patchC, hw]

private def splitDisjC {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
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
private lemma patchC_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchC (A ∪ B) ((splitDisjC hAB).symm (xA, xB)) o = patchC A xA (patchC B xB o) := by
  funext w
  by_cases hwA : w ∈ A
  · have hwU : w ∈ A ∪ B := Finset.mem_union_left B hwA
    simp [patchC, splitDisjC, hwA, hwU]
  · by_cases hwB : w ∈ B
    · have hwU : w ∈ A ∪ B := Finset.mem_union_right A hwB
      simp [patchC, splitDisjC, hwA, hwB, hwU]
    · have hwU : w ∉ A ∪ B := by simp [hwA, hwB]
      simp [patchC, hwA, hwB, hwU]

private def equivSubC (D : ObsDomain V) {A B : Finset V} (hAB : A = B) :
    (∀ v : A, D.Dom v.val) ≃ (∀ v : B, D.Dom v.val) where
  toFun f v := f ⟨v.val, hAB.symm ▸ v.2⟩
  invFun g v := g ⟨v.val, hAB ▸ v.2⟩
  left_inv _ := funext fun ⟨_, _⟩ => rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl

omit [Fintype V] in
private lemma patchC_equivSub {D : ObsDomain V} {A B : Finset V} (hAB : A = B)
    (x : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchC A ((equivSubC D hAB).symm x) o = patchC B x o := by
  subst hAB; funext w; by_cases hw : w ∈ A <;> simp [patchC, equivSubC, hw]

private lemma QXY_sum_patchC {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : ∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val,
        M.Q (Finset.univ \ Y) (patchC (Finset.univ \ (X ∪ Y)) x obs) := by
  set Uset := X ∪ Y
  set Comp := Finset.univ \ Uset
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (splitSubC Comp).symm, Fintype.sum_prod_type_right]
  have hcomp_iff : ∀ w, w ∉ Comp ↔ w ∈ Uset := fun w => by simp [Comp]
  let oOut0 : ∀ v : (Finset.univ \ Comp : Finset V), D.Dom v.val := fun v => obs v.val
  rw [Finset.sum_eq_single oOut0]
  · apply Finset.sum_congr rfl; intro x _
    have heq : (splitSubC Comp).symm (x, oOut0) = patchC Comp x obs := by
      funext w; by_cases hw : w ∈ Comp <;> simp [splitSubC, patchC, oOut0, hw]
    have hag : AgreeOn Uset (patchC Comp x obs) obs := by
      intro w hw; exact patchC_notMem x obs ((hcomp_iff w).mpr hw)
    rw [heq, ite_eq_left_iff.mpr (fun h => absurd hag h)]
  · intro oOut _ hne
    apply Finset.sum_eq_zero; intro x _
    have hnot : ¬ AgreeOn Uset ((splitSubC Comp).symm (x, oOut)) obs := by
      intro hag; apply hne; funext ⟨w, hw⟩
      have hwNotC : w ∉ Comp := (Finset.mem_sdiff.mp hw).2
      have hwU : w ∈ Uset := (hcomp_iff w).mp hwNotC
      have := hag w hwU
      simpa [splitSubC, oOut0, hwNotC] using this
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro h; exact absurd (Finset.mem_univ oOut0) h

private lemma Q_local_dep {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {F : Finset V} {o₁ o₂ : ObsAssign D}
    (h : ∀ w ∈ F ∪ paSet G F, o₁ w = o₂ w) :
    M.Q F o₁ = M.Q F o₂ := by
  unfold CausalModel.Q
  apply Finset.sum_congr rfl; intro l _
  congr 1
  apply Finset.prod_congr rfl; intro v hv
  refine M.pV_local v o₁ o₂ l l (h v (Finset.mem_union_left _ hv)) (fun w hw => ?_) (fun _ _ => rfl)
  exact h w (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hw⟩))

private lemma Q_union_of_noCrossLatent {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {A B : Finset V} (hAB : Disjoint A B) (hlat : NoCrossLatent G A B)
    (o : ObsAssign D) :
    M.Q (A ∪ B) o = M.Q A o * M.Q B o :=
  M.Q_union_of_no_cross_confounder hAB hlat o

private lemma noCrossLatent_union_leftC {G : SemiMarkovianGraph V U} {A B C : Finset V}
    (h1 : NoCrossLatent G A C) (h2 : NoCrossLatent G B C) :
    NoCrossLatent G (A ∪ B) C := by
  rintro u ⟨⟨a, ha, hua⟩, hc⟩
  rcases Finset.mem_union.mp ha with haA | haB
  · exact h1 u ⟨⟨a, haA, hua⟩, hc⟩
  · exact h2 u ⟨⟨a, haB, hua⟩, hc⟩

private lemma noCrossLatent_union_rightC {G : SemiMarkovianGraph V U} {A B C : Finset V}
    (h1 : NoCrossLatent G A B) (h2 : NoCrossLatent G A C) :
    NoCrossLatent G A (B ∪ C) := by
  rintro u ⟨ha, ⟨b, hb, hub⟩⟩
  rcases Finset.mem_union.mp hb with hbB | hbC
  · exact h1 u ⟨ha, ⟨b, hbB, hub⟩⟩
  · exact h2 u ⟨ha, ⟨b, hbC, hub⟩⟩

private lemma sdiff_compl_eq {B J : Finset V} (hJB : J ⊆ B) :
    Finset.univ \ ((B \ J) ∪ (Finset.univ \ B)) = J := by
  ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hwJ : w ∈ J
  · simp [hwJ, hJB hwJ]
  · by_cases hwB : w ∈ B <;> simp [hwJ, hwB]

/-- **HEADLINE THEOREM 4 — General Semi-Markovian ADMG 5-Block CyclicLRProj Rule
(`admgCyclic5_PGIdentifiable`):**
For ANY finite semi-Markovian ADMG `G`, ANY target `(X_T, P_T)` (`X_T ⊆ P_T`), ANY 5 pairwise
disjoint, pairwise `NoCrossLatent` factor blocks `F : Fin 5 → Finset V` (`⋃_r F r = P_T`,
arbitrary internal bidirected edges inside each `F r`!), and ANY 5 pairwise disjoint summed-variable
blocks `I : Fin 5 → Finset V` (`⋃_r I r = P_T \ X_T`) satisfying the cyclic dependency structure
`(F r ∪ pa(F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1)` and `I (r + 1) ⊆ F r ∪ F (r + 1)`:
if the 5 cyclic arc contractions `M₀ M₁`, `M₃ M₄ M₀`, `M₀ M₁ M₂ M₃`, `M₂ M₃ M₄ M₀`, `M₄ M₀ M₁ M₂`
are `PGIdentifiable` from `𝒟`, then `Q(X_T, univ \ P_T)` is `PGIdentifiable` from `𝒟`! -/
theorem admgCyclic5_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T P_T : Finset V} (F I : Fin 5 → Finset V)
    (hXT : X_T ⊆ P_T)
    (hFp : F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4 = P_T)
    (hFdisj : ∀ r s : Fin 5, r ≠ s → Disjoint (F r) (F s))
    (hFlat : ∀ r s : Fin 5, r ≠ s → NoCrossLatent G (F r) (F s))
    (hIp : I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 = P_T \ X_T)
    (hIdisj : ∀ r s : Fin 5, r ≠ s → Disjoint (I r) (I s))
    (hIsub : ∀ r : Fin 5, I (r + 1) ⊆ F r ∪ F (r + 1))
    (hDep : ∀ r : Fin 5, (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (h01 : PGIdentifiable G 𝒟 ((F 0 ∪ F 1) \ I 1) (Finset.univ \ (F 0 ∪ F 1)))
    (h340 : PGIdentifiable G 𝒟 ((F 3 ∪ F 4 ∪ F 0) \ (I 4 ∪ I 0)) (Finset.univ \ (F 3 ∪ F 4 ∪ F 0)))
    (h0123 : PGIdentifiable G 𝒟 ((F 0 ∪ F 1 ∪ F 2 ∪ F 3) \ (I 1 ∪ I 2 ∪ I 3))
      (Finset.univ \ (F 0 ∪ F 1 ∪ F 2 ∪ F 3)))
    (h2340 : PGIdentifiable G 𝒟 ((F 2 ∪ F 3 ∪ F 4 ∪ F 0) \ (I 3 ∪ I 4 ∪ I 0))
      (Finset.univ \ (F 2 ∪ F 3 ∪ F 4 ∪ F 0)))
    (h4012 : PGIdentifiable G 𝒟 ((F 4 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2))
      (Finset.univ \ (F 4 ∪ F 0 ∪ F 1 ∪ F 2))) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  intro D M₁ M₂ hpos₁ hpos₂ heq obs
  let T : Fin 5 → Type := fun r => ∀ v : I r, D.Dom v.val
  -- Define the cyclic matrices `mat M r s : Matrix (T r) (T s) ℝ` (used with `s = r + 1`),
  -- avoiding dependent `T (r + 1)` vs `T 1` type-reduction friction!
  let mat : CausalModel G D → ∀ (r s : Fin 5), Matrix (T r) (T s) ℝ := fun M r s x y =>
    M.Q (F r) (patchC (I r) x (patchC (I s) y obs))
  -- Key locality lemma: `M.Q (F r)` evaluated at any patch over `S ⊆ P_T \ X_T` that agrees with
  -- `x` on `I r` and `y` on `I s` (`s = r + 1`) equals `mat M r s x y`!
  have hmat_eq : ∀ (M : CausalModel G D) (r s : Fin 5) (hrs : s = r + 1)
      (x : T r) (y : T s) (o' : ObsAssign D),
      (∀ w (hw : w ∈ I r), o' w = x ⟨w, hw⟩) →
      (∀ w (hw : w ∈ I s), o' w = y ⟨w, hw⟩) →
      (∀ w ∉ P_T \ X_T, o' w = obs w) →
      M.Q (F r) o' = mat M r s x y := by
    intro M r s hrs x y o' hx hy hout
    refine Q_local_dep M (fun w hw => ?_)
    have hr_ne : r ≠ s := by subst hrs; fin_cases r <;> decide
    by_cases hwW : w ∈ P_T \ X_T
    · have hmem : w ∈ I r ∪ I s := hrs ▸ hDep r (Finset.mem_inter.mpr ⟨hw, hwW⟩)
      rcases Finset.mem_union.mp hmem with hwr | hws
      · rw [hx w hwr, patchC_mem x _ hwr]
      · have hnotr : w ∉ I r := Finset.disjoint_right.mp (hIdisj r s hr_ne) hws
        rw [hy w hws, patchC_notMem x _ hnotr, patchC_mem y _ hws]
    · have hnotr : w ∉ I r := fun h => hwW (hIp ▸ (by
        fin_cases r <;> simp only [Finset.mem_union] <;> tauto))
      have hnots : w ∉ I s := fun h => hwW (hIp ▸ (by
        fin_cases s <;> simp only [Finset.mem_union] <;> tauto))
      rw [hout w hwW, patchC_notMem x _ hnotr, patchC_notMem y _ hnots]
  have hI_sub_W : ∀ r : Fin 5, I r ⊆ P_T \ X_T := fun r w hw => by
    rw [← hIp]; fin_cases r <;> simp only [Finset.mem_union] <;> tauto
  -- Helper: evaluate a 2-factor product `mat M 0 1 * mat M 1 2`
  have hprod2 : ∀ (M : CausalModel G D) (x0 : T 0) (x2 : T 2),
      (mat M 0 1 * mat M 1 2) x0 x2 =
      M.QXY ((F 0 ∪ F 1) \ I 1) (Finset.univ \ (F 0 ∪ F 1))
        (patchC (I 0) x0 (patchC (I 2) x2 obs)) := by
    intro M x0 x2
    set o0 := patchC (I 0) x0 (patchC (I 2) x2 obs)
    rw [QXY_sum_patchC, compl_compl']
    have hcomp : Finset.univ \ (((F 0 ∪ F 1) \ I 1) ∪ (Finset.univ \ (F 0 ∪ F 1))) = I 1 :=
      sdiff_compl_eq (hIsub 0)
    rw [← Equiv.sum_comp (equivSubC D hcomp).symm, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro x1 _
    rw [patchC_equivSub hcomp, Q_union_of_noCrossLatent M (hFdisj 0 1 (by decide)) (hFlat 0 1 (by decide))]
    congr 1
    · refine (hmat_eq M 0 1 rfl x0 x1 _ ?_ ?_ ?_).symm
      · intro w hw
        have h1 : w ∉ I 1 := Finset.disjoint_left.mp (hIdisj 0 1 (by decide)) hw
        rw [patchC_notMem x1 _ h1]; simp only [o0]; rw [patchC_mem x0 _ hw]
      · intro w hw; exact patchC_mem x1 _ hw
      · intro w hw
        have h0 : w ∉ I 0 := fun h => hw (hI_sub_W 0 h)
        have h1 : w ∉ I 1 := fun h => hw (hI_sub_W 1 h)
        have h2 : w ∉ I 2 := fun h => hw (hI_sub_W 2 h)
        rw [patchC_notMem x1 _ h1]; simp only [o0]; rw [patchC_notMem x0 _ h0, patchC_notMem x2 _ h2]
    · refine (hmat_eq M 1 2 rfl x1 x2 _ ?_ ?_ ?_).symm
      · intro w hw; exact patchC_mem x1 _ hw
      · intro w hw
        have h1 : w ∉ I 1 := Finset.disjoint_right.mp (hIdisj 1 2 (by decide)) hw
        have h0 : w ∉ I 0 := Finset.disjoint_right.mp (hIdisj 0 2 (by decide)) hw
        rw [patchC_notMem x1 _ h1]; simp only [o0]; rw [patchC_notMem x0 _ h0, patchC_mem x2 _ hw]
      · intro w hw
        have h0 : w ∉ I 0 := fun h => hw (hI_sub_W 0 h)
        have h1 : w ∉ I 1 := fun h => hw (hI_sub_W 1 h)
        have h2 : w ∉ I 2 := fun h => hw (hI_sub_W 2 h)
        rw [patchC_notMem x1 _ h1]; simp only [o0]; rw [patchC_notMem x0 _ h0, patchC_notMem x2 _ h2]
  -- Helper: evaluate 3-factor product `mat M 3 4 * mat M 4 0 * mat M 0 1`
  have hprod3 : ∀ (M : CausalModel G D) (x3 : T 3) (x1 : T 1),
      (mat M 3 4 * mat M 4 0 * mat M 0 1) x3 x1 =
      M.QXY ((F 3 ∪ F 4 ∪ F 0) \ (I 4 ∪ I 0)) (Finset.univ \ (F 3 ∪ F 4 ∪ F 0))
        (patchC (I 3) x3 (patchC (I 1) x1 obs)) := by
    intro M x3 x1
    set o0 := patchC (I 3) x3 (patchC (I 1) x1 obs)
    rw [QXY_sum_patchC, compl_compl']
    have hsub : I 4 ∪ I 0 ⊆ F 3 ∪ F 4 ∪ F 0 := by
      refine Finset.union_subset ?_ ?_
      · exact (hIsub 3).trans Finset.subset_union_left
      · have h0 := hIsub 4
        show I 0 ⊆ F 3 ∪ F 4 ∪ F 0
        intro w hw
        rcases Finset.mem_union.mp (h0 hw) with h4 | h0'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h4)
        · exact Finset.mem_union_right _ h0'
    have hcomp : Finset.univ \ (((F 3 ∪ F 4 ∪ F 0) \ (I 4 ∪ I 0)) ∪ (Finset.univ \ (F 3 ∪ F 4 ∪ F 0))) =
        I 4 ∪ I 0 := sdiff_compl_eq hsub
    rw [← Equiv.sum_comp (equivSubC D hcomp).symm,
      ← Equiv.sum_comp (splitDisjC (hIdisj 4 0 (by decide))).symm, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x4 _
    apply Finset.sum_congr rfl; intro x0 _
    rw [patchC_equivSub hcomp, patchC_union (hIdisj 4 0 (by decide))]
    have hd34 : Disjoint (F 3) (F 4) := hFdisj 3 4 (by decide)
    have hd34_0 : Disjoint (F 3 ∪ F 4) (F 0) :=
      Finset.disjoint_union_left.mpr ⟨hFdisj 3 0 (by decide), hFdisj 4 0 (by decide)⟩
    have hl34_0 : NoCrossLatent G (F 3 ∪ F 4) (F 0) :=
      noCrossLatent_union_leftC (hFlat 3 0 (by decide)) (hFlat 4 0 (by decide))
    rw [Q_union_of_noCrossLatent M hd34_0 hl34_0,
      Q_union_of_noCrossLatent M hd34 (hFlat 3 4 (by decide))]
    congr 1
    · congr 1
      · refine (hmat_eq M 3 4 rfl x3 x4 _ ?_ ?_ ?_).symm
        · intro w hw
          have h4 : w ∉ I 4 := Finset.disjoint_left.mp (hIdisj 3 4 (by decide)) hw
          have h0 : w ∉ I 0 := Finset.disjoint_left.mp (hIdisj 3 0 (by decide)) hw
          rw [patchC_notMem x4 _ h4, patchC_notMem x0 _ h0]; simp only [o0]; rw [patchC_mem x3 _ hw]
        · intro w hw; exact patchC_mem x4 _ hw
        · intro w hw
          rw [patchC_notMem x4 _ (fun h => hw (hI_sub_W 4 h)),
            patchC_notMem x0 _ (fun h => hw (hI_sub_W 0 h))]
          simp only [o0]
          rw [patchC_notMem x3 _ (fun h => hw (hI_sub_W 3 h)),
            patchC_notMem x1 _ (fun h => hw (hI_sub_W 1 h))]
      · refine (hmat_eq M 4 0 rfl x4 x0 _ ?_ ?_ ?_).symm
        · intro w hw; exact patchC_mem x4 _ hw
        · intro w hw
          have h4 : w ∉ I 4 := Finset.disjoint_right.mp (hIdisj 4 0 (by decide)) hw
          rw [patchC_notMem x4 _ h4, patchC_mem x0 _ hw]
        · intro w hw
          rw [patchC_notMem x4 _ (fun h => hw (hI_sub_W 4 h)),
            patchC_notMem x0 _ (fun h => hw (hI_sub_W 0 h))]
          simp only [o0]
          rw [patchC_notMem x3 _ (fun h => hw (hI_sub_W 3 h)),
            patchC_notMem x1 _ (fun h => hw (hI_sub_W 1 h))]
    · refine (hmat_eq M 0 1 rfl x0 x1 _ ?_ ?_ ?_).symm
      · intro w hw
        have h4 : w ∉ I 4 := Finset.disjoint_right.mp (hIdisj 4 0 (by decide)) hw
        rw [patchC_notMem x4 _ h4, patchC_mem x0 _ hw]
      · intro w hw
        have h4 : w ∉ I 4 := Finset.disjoint_left.mp (hIdisj 1 4 (by decide)) hw
        have h0 : w ∉ I 0 := Finset.disjoint_left.mp (hIdisj 1 0 (by decide)) hw
        have h3 : w ∉ I 3 := Finset.disjoint_left.mp (hIdisj 1 3 (by decide)) hw
        rw [patchC_notMem x4 _ h4, patchC_notMem x0 _ h0]
        simp only [o0]
        rw [patchC_notMem x3 _ h3, patchC_mem x1 _ hw]
      · intro w hw
        rw [patchC_notMem x4 _ (fun h => hw (hI_sub_W 4 h)),
          patchC_notMem x0 _ (fun h => hw (hI_sub_W 0 h))]
        simp only [o0]
        rw [patchC_notMem x3 _ (fun h => hw (hI_sub_W 3 h)),
          patchC_notMem x1 _ (fun h => hw (hI_sub_W 1 h))]
  -- Generic helper: evaluate ANY 4-factor contiguous cyclic product `M_{r0} * M_{r1} * M_{r2} * M_{r3}`!
  have hprod4 : ∀ (M : CausalModel G D) (r0 r1 r2 r3 r4 : Fin 5)
      (hr1 : r1 = r0 + 1) (hr2 : r2 = r1 + 1) (hr3 : r3 = r2 + 1) (hr4 : r4 = r3 + 1)
      (xa : T r0) (xb : T r4),
      (mat M r0 r1 * mat M r1 r2 * mat M r2 r3 * mat M r3 r4) xa xb =
      M.QXY ((F r0 ∪ F r1 ∪ F r2 ∪ F r3) \ (I r1 ∪ I r2 ∪ I r3))
        (Finset.univ \ (F r0 ∪ F r1 ∪ F r2 ∪ F r3))
        (patchC (I r0) xa (patchC (I r4) xb obs)) := by
    intro M r0 r1 r2 r3 r4 hr1 hr2 hr3 hr4 xa xb
    set F4 := F r0 ∪ F r1 ∪ F r2 ∪ F r3
    set I3 := I r1 ∪ I r2 ∪ I r3
    set o0 := patchC (I r0) xa (patchC (I r4) xb obs)
    have h01' : r0 ≠ r1 := by subst hr1; fin_cases r0 <;> decide
    have h02' : r0 ≠ r2 := by subst hr2 hr1; fin_cases r0 <;> decide
    have h03' : r0 ≠ r3 := by subst hr3 hr2 hr1; fin_cases r0 <;> decide
    have h04' : r0 ≠ r4 := by subst hr4 hr3 hr2 hr1; fin_cases r0 <;> decide
    have h12' : r1 ≠ r2 := by subst hr2; fin_cases r1 <;> decide
    have h13' : r1 ≠ r3 := by subst hr3 hr2; fin_cases r1 <;> decide
    have h14' : r1 ≠ r4 := by subst hr4 hr3 hr2; fin_cases r1 <;> decide
    have h23' : r2 ≠ r3 := by subst hr3; fin_cases r2 <;> decide
    have h24' : r2 ≠ r4 := by subst hr4 hr3; fin_cases r2 <;> decide
    have h34' : r3 ≠ r4 := by subst hr4; fin_cases r3 <;> decide
    have hsub : I3 ⊆ F4 := by
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · exact (hr1 ▸ hIsub r0).trans (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact (hr2 ▸ hIsub r1).trans (by
          intro w hw; rcases Finset.mem_union.mp hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact (hr3 ▸ hIsub r2).trans (by
          intro w hw; rcases Finset.mem_union.mp hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h)
    have hcomp : Finset.univ \ ((F4 \ I3) ∪ (Finset.univ \ F4)) = I3 := sdiff_compl_eq hsub
    have hd12 : Disjoint (I r1) (I r2) := hIdisj r1 r2 h12'
    have hd12_3 : Disjoint (I r1 ∪ I r2) (I r3) :=
      Finset.disjoint_union_left.mpr ⟨hIdisj r1 r3 h13', hIdisj r2 r3 h23'⟩
    rw [QXY_sum_patchC, compl_compl', ← Equiv.sum_comp (equivSubC D hcomp).symm,
      ← Equiv.sum_comp (splitDisjC hd12_3).symm, Fintype.sum_prod_type]
    have hrew_in : ∀ y3 : T r3,
        (∑ y12 : ∀ v : (I r1 ∪ I r2 : Finset V), D.Dom v.val,
          M.Q F4 (patchC (Finset.univ \ ((F4 \ I3) ∪ (Finset.univ \ F4)))
            ((equivSubC D hcomp).symm ((splitDisjC hd12_3).symm (y12, y3))) o0)) =
        ∑ y1 : T r1, ∑ y2 : T r2,
          mat M r0 r1 xa y1 * mat M r1 r2 y1 y2 * mat M r2 r3 y2 y3 * mat M r3 r4 y3 xb := by
      intro y3
      rw [← Equiv.sum_comp (splitDisjC hd12).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro y1 _
      apply Finset.sum_congr rfl; intro y2 _
      rw [patchC_equivSub hcomp, patchC_union hd12_3, patchC_union hd12]
      have hF01 : Disjoint (F r0) (F r1) := hFdisj r0 r1 h01'
      have hF01_2 : Disjoint (F r0 ∪ F r1) (F r2) :=
        Finset.disjoint_union_left.mpr ⟨hFdisj r0 r2 h02', hFdisj r1 r2 h12'⟩
      have hF012_3 : Disjoint (F r0 ∪ F r1 ∪ F r2) (F r3) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hFdisj r0 r3 h03', hFdisj r1 r3 h13'⟩, hFdisj r2 r3 h23'⟩
      have hL01 : NoCrossLatent G (F r0) (F r1) := hFlat r0 r1 h01'
      have hL01_2 : NoCrossLatent G (F r0 ∪ F r1) (F r2) :=
        noCrossLatent_union_leftC (hFlat r0 r2 h02') (hFlat r1 r2 h12')
      have hL012_3 : NoCrossLatent G (F r0 ∪ F r1 ∪ F r2) (F r3) :=
        noCrossLatent_union_leftC
          (noCrossLatent_union_leftC (hFlat r0 r3 h03') (hFlat r1 r3 h13'))
          (hFlat r2 r3 h23')
      rw [Q_union_of_noCrossLatent M hF012_3 hL012_3,
        Q_union_of_noCrossLatent M hF01_2 hL01_2,
        Q_union_of_noCrossLatent M hF01 hL01]
      set o' := patchC (I r1) y1 (patchC (I r2) y2 (patchC (I r3) y3 o0))
      have hout : ∀ w ∉ P_T \ X_T, o' w = obs w := fun w hw => by
        simp only [o', o0]
        rw [patchC_notMem y1 _ (fun h => hw (hI_sub_W _ h)),
          patchC_notMem y2 _ (fun h => hw (hI_sub_W _ h)),
          patchC_notMem y3 _ (fun h => hw (hI_sub_W _ h)),
          patchC_notMem xa _ (fun h => hw (hI_sub_W _ h)),
          patchC_notMem xb _ (fun h => hw (hI_sub_W _ h))]
      have ha_eq : ∀ w (hw : w ∈ I r0), o' w = xa ⟨w, hw⟩ := fun w hw => by
        simp only [o', o0]
        rw [patchC_notMem y1 _ (Finset.disjoint_left.mp (hIdisj r0 r1 h01') hw),
          patchC_notMem y2 _ (Finset.disjoint_left.mp (hIdisj r0 r2 h02') hw),
          patchC_notMem y3 _ (Finset.disjoint_left.mp (hIdisj r0 r3 h03') hw),
          patchC_mem xa _ hw]
      have h1_eq : ∀ w (hw : w ∈ I r1), o' w = y1 ⟨w, hw⟩ := fun w hw => patchC_mem y1 _ hw
      have h2_eq : ∀ w (hw : w ∈ I r2), o' w = y2 ⟨w, hw⟩ := fun w hw => by
        simp only [o']
        rw [patchC_notMem y1 _ (Finset.disjoint_right.mp (hIdisj r1 r2 h12') hw),
          patchC_mem y2 _ hw]
      have h3_eq : ∀ w (hw : w ∈ I r3), o' w = y3 ⟨w, hw⟩ := fun w hw => by
        simp only [o']
        rw [patchC_notMem y1 _ (Finset.disjoint_right.mp (hIdisj r1 r3 h13') hw),
          patchC_notMem y2 _ (Finset.disjoint_right.mp (hIdisj r2 r3 h23') hw),
          patchC_mem y3 _ hw]
      have h4_eq : ∀ w (hw : w ∈ I r4), o' w = xb ⟨w, hw⟩ := fun w hw => by
        simp only [o', o0]
        rw [patchC_notMem y1 _ (Finset.disjoint_right.mp (hIdisj r1 r4 h14') hw),
          patchC_notMem y2 _ (Finset.disjoint_right.mp (hIdisj r2 r4 h24') hw),
          patchC_notMem y3 _ (Finset.disjoint_right.mp (hIdisj r3 r4 h34') hw),
          patchC_notMem xa _ (Finset.disjoint_right.mp (hIdisj r0 r4 h04') hw),
          patchC_mem xb _ hw]
      rw [hmat_eq M r0 r1 hr1 xa y1 o' ha_eq h1_eq hout,
        hmat_eq M r1 r2 hr2 y1 y2 o' h1_eq h2_eq hout,
        hmat_eq M r2 r3 hr3 y2 y3 o' h2_eq h3_eq hout,
        hmat_eq M r3 r4 hr4 y3 xb o' h3_eq h4_eq hout]
    rw [Finset.sum_comm]
    simp_rw [hrew_in]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro y3 _
    rw [Finset.sum_comm]
  -- Evaluate target `QXY X_T (univ \ P_T) obs = (mat M 0 1 * mat M 1 2 * mat M 2 3 * mat M 3 4 * mat M 4 0).trace`!
  have htrace : ∀ (M : CausalModel G D),
      M.QXY X_T (Finset.univ \ P_T) obs =
      (mat M 0 1 * mat M 1 2 * mat M 2 3 * mat M 3 4 * mat M 4 0).trace := by
    intro M
    rw [QXY_sum_patchC, compl_compl']
    have hcomp : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 := by
      rw [hIp]; ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hwP : w ∈ P_T <;> by_cases hwX : w ∈ X_T <;> simp [hwP, hwX]
    have hd01 : Disjoint (I 0) (I 1) := hIdisj 0 1 (by decide)
    have hd01_2 : Disjoint (I 0 ∪ I 1) (I 2) :=
      Finset.disjoint_union_left.mpr ⟨hIdisj 0 2 (by decide), hIdisj 1 2 (by decide)⟩
    have hd012_3 : Disjoint (I 0 ∪ I 1 ∪ I 2) (I 3) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hIdisj 0 3 (by decide), hIdisj 1 3 (by decide)⟩, hIdisj 2 3 (by decide)⟩
    have hd0123_4 : Disjoint (I 0 ∪ I 1 ∪ I 2 ∪ I 3) (I 4) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hIdisj 0 4 (by decide), hIdisj 1 4 (by decide)⟩,
          hIdisj 2 4 (by decide)⟩, hIdisj 3 4 (by decide)⟩
    rw [← Equiv.sum_comp (equivSubC D hcomp).symm,
      ← Equiv.sum_comp (splitDisjC hd0123_4).symm, Fintype.sum_prod_type]
    have hstep : ∀ x0123 : (∀ v : (I 0 ∪ I 1 ∪ I 2 ∪ I 3 : Finset V), D.Dom v.val), ∀ x4 : T 4,
        M.Q P_T (patchC (Finset.univ \ (X_T ∪ (Finset.univ \ P_T)))
          ((equivSubC D hcomp).symm ((splitDisjC hd0123_4).symm (x0123, x4))) obs) =
        M.Q P_T (patchC (I 0 ∪ I 1 ∪ I 2 ∪ I 3) x0123 (patchC (I 4) x4 obs)) := fun x0123 x4 => by
      rw [patchC_equivSub hcomp, patchC_union hd0123_4]
    simp_rw [hstep]
    rw [← Equiv.sum_comp (splitDisjC hd012_3).symm, Fintype.sum_prod_type]
    simp_rw [patchC_union hd012_3]
    rw [← Equiv.sum_comp (splitDisjC hd01_2).symm, Fintype.sum_prod_type]
    simp_rw [patchC_union hd01_2]
    rw [← Equiv.sum_comp (splitDisjC hd01).symm, Fintype.sum_prod_type]
    simp_rw [patchC_union hd01]
    have hbody : ∀ (x0 : T 0) (x1 : T 1) (x2 : T 2) (x3 : T 3) (x4 : T 4),
        M.Q P_T (patchC (I 0) x0 (patchC (I 1) x1 (patchC (I 2) x2 (patchC (I 3) x3 (patchC (I 4) x4 obs))))) =
        mat M 0 1 x0 x1 * mat M 1 2 x1 x2 * mat M 2 3 x2 x3 * mat M 3 4 x3 x4 * mat M 4 0 x4 x0 := by
      intro x0 x1 x2 x3 x4
      rw [← hFp]
      have hF01 : Disjoint (F 0) (F 1) := hFdisj 0 1 (by decide)
      have hF01_2 : Disjoint (F 0 ∪ F 1) (F 2) :=
        Finset.disjoint_union_left.mpr ⟨hFdisj 0 2 (by decide), hFdisj 1 2 (by decide)⟩
      have hF012_3 : Disjoint (F 0 ∪ F 1 ∪ F 2) (F 3) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hFdisj 0 3 (by decide), hFdisj 1 3 (by decide)⟩, hFdisj 2 3 (by decide)⟩
      have hF0123_4 : Disjoint (F 0 ∪ F 1 ∪ F 2 ∪ F 3) (F 4) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hFdisj 0 4 (by decide), hFdisj 1 4 (by decide)⟩,
            hFdisj 2 4 (by decide)⟩, hFdisj 3 4 (by decide)⟩
      have hL01 : NoCrossLatent G (F 0) (F 1) := hFlat 0 1 (by decide)
      have hL01_2 : NoCrossLatent G (F 0 ∪ F 1) (F 2) :=
        noCrossLatent_union_leftC (hFlat 0 2 (by decide)) (hFlat 1 2 (by decide))
      have hL012_3 : NoCrossLatent G (F 0 ∪ F 1 ∪ F 2) (F 3) :=
        noCrossLatent_union_leftC
          (noCrossLatent_union_leftC (hFlat 0 3 (by decide)) (hFlat 1 3 (by decide)))
          (hFlat 2 3 (by decide))
      have hL0123_4 : NoCrossLatent G (F 0 ∪ F 1 ∪ F 2 ∪ F 3) (F 4) :=
        noCrossLatent_union_leftC
          (noCrossLatent_union_leftC
            (noCrossLatent_union_leftC (hFlat 0 4 (by decide)) (hFlat 1 4 (by decide)))
            (hFlat 2 4 (by decide)))
          (hFlat 3 4 (by decide))
      rw [Q_union_of_noCrossLatent M hF0123_4 hL0123_4,
        Q_union_of_noCrossLatent M hF012_3 hL012_3,
        Q_union_of_noCrossLatent M hF01_2 hL01_2,
        Q_union_of_noCrossLatent M hF01 hL01]
      set o' := patchC (I 0) x0 (patchC (I 1) x1 (patchC (I 2) x2 (patchC (I 3) x3 (patchC (I 4) x4 obs))))
      have hout : ∀ w ∉ P_T \ X_T, o' w = obs w := fun w hw => by
        simp only [o']
        rw [patchC_notMem x0 _ (fun h => hw (hI_sub_W 0 h)),
          patchC_notMem x1 _ (fun h => hw (hI_sub_W 1 h)),
          patchC_notMem x2 _ (fun h => hw (hI_sub_W 2 h)),
          patchC_notMem x3 _ (fun h => hw (hI_sub_W 3 h)),
          patchC_notMem x4 _ (fun h => hw (hI_sub_W 4 h))]
      have h0 : ∀ w (hw : w ∈ I 0), o' w = x0 ⟨w, hw⟩ := fun w hw => patchC_mem x0 _ hw
      have h1 : ∀ w (hw : w ∈ I 1), o' w = x1 ⟨w, hw⟩ := fun w hw => by
        simp only [o']; rw [patchC_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 1 (by decide)) hw),
          patchC_mem x1 _ hw]
      have h2 : ∀ w (hw : w ∈ I 2), o' w = x2 ⟨w, hw⟩ := fun w hw => by
        simp only [o']; rw [patchC_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 2 (by decide)) hw),
          patchC_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 2 (by decide)) hw),
          patchC_mem x2 _ hw]
      have h3 : ∀ w (hw : w ∈ I 3), o' w = x3 ⟨w, hw⟩ := fun w hw => by
        simp only [o']; rw [patchC_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 3 (by decide)) hw),
          patchC_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 3 (by decide)) hw),
          patchC_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 3 (by decide)) hw),
          patchC_mem x3 _ hw]
      have h4 : ∀ w (hw : w ∈ I 4), o' w = x4 ⟨w, hw⟩ := fun w hw => by
        simp only [o']; rw [patchC_notMem x0 _ (Finset.disjoint_right.mp (hIdisj 0 4 (by decide)) hw),
          patchC_notMem x1 _ (Finset.disjoint_right.mp (hIdisj 1 4 (by decide)) hw),
          patchC_notMem x2 _ (Finset.disjoint_right.mp (hIdisj 2 4 (by decide)) hw),
          patchC_notMem x3 _ (Finset.disjoint_right.mp (hIdisj 3 4 (by decide)) hw),
          patchC_mem x4 _ hw]
      rw [hmat_eq M 0 1 rfl x0 x1 o' h0 h1 hout,
        hmat_eq M 1 2 rfl x1 x2 o' h1 h2 hout,
        hmat_eq M 2 3 rfl x2 x3 o' h2 h3 hout,
        hmat_eq M 3 4 rfl x3 x4 o' h3 h4 hout,
        hmat_eq M 4 0 rfl x4 x0 o' h4 h0 hout]
    simp_rw [hbody]
    simp only [Matrix.trace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diag_apply, Matrix.mul_apply,
      Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x0 _
    -- Reorder the 4 inner sums `(x1, x2, x3, x4)` to match `((((M₀*M₁)*M₂)*M₃)*M₄) x0 x0`!
    calc ∑ x1 : T 1, ∑ x2 : T 2, ∑ x3 : T 3, ∑ x4 : T 4,
          mat M 0 1 x0 x1 * mat M 1 2 x1 x2 * mat M 2 3 x2 x3 * mat M 3 4 x3 x4 * mat M 4 0 x4 x0
        = ∑ x4 : T 4, ∑ x1 : T 1, ∑ x2 : T 2, ∑ x3 : T 3,
          mat M 0 1 x0 x1 * mat M 1 2 x1 x2 * mat M 2 3 x2 x3 * mat M 3 4 x3 x4 * mat M 4 0 x4 x0 := by
          conv_lhs => arg 2; ext x1; arg 2; ext x2; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext x1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ x4 : T 4, ∑ x3 : T 3, ∑ x2 : T 2, ∑ x1 : T 1,
          mat M 0 1 x0 x1 * mat M 1 2 x1 x2 * mat M 2 3 x2 x3 * mat M 3 4 x3 x4 * mat M 4 0 x4 x0 := by
          apply Finset.sum_congr rfl; intro x4 _
          conv_lhs => arg 2; ext x1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x3 _
          rw [Finset.sum_comm]
  -- Apply `cyclic5_trace_eq`!
  rw [htrace M₁, htrace M₂]
  refine cyclic5_trace_eq (mat M₁ 0 1) (mat M₂ 0 1) (mat M₁ 1 2) (mat M₂ 1 2)
    (mat M₁ 2 3) (mat M₂ 2 3) (mat M₁ 3 4) (mat M₂ 3 4) (mat M₁ 4 0) (mat M₂ 4 0) ?_ ?_ ?_ ?_ ?_
  · ext x0 x2; rw [hprod2 M₁, hprod2 M₂]; exact h01 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x3 x1; rw [hprod3 M₁, hprod3 M₂]; exact h340 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x0 x4; rw [hprod4 M₁ 0 1 2 3 4 rfl rfl rfl rfl, hprod4 M₂ 0 1 2 3 4 rfl rfl rfl rfl]
    exact h0123 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x2 x1; rw [hprod4 M₁ 2 3 4 0 1 rfl rfl rfl rfl, hprod4 M₂ 2 3 4 0 1 rfl rfl rfl rfl]
    exact h2340 D M₁ M₂ hpos₁ hpos₂ heq _
  · ext x4 x3; rw [hprod4 M₁ 4 0 1 2 3 rfl rfl rfl rfl, hprod4 M₂ 4 0 1 2 3 rfl rfl rfl rfl]
    exact h4012 D M₁ M₂ hpos₁ hpos₂ heq _

end ADMGCyclic5

/-! ### Part 3: Concrete 6-Node Benchmarks `G6_Cycle5` & Confounded `G6_Cycle5_conf` -/

section Benchmarks

/-- Directed edges of the 6-node 5-cycle witness `G6_Cycle5`: `0→1, 1→2, 2→3, 3→4, 4→5, 0→5`. -/
def g6Cycle5Dir (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) ||
  (u == 3 && v == 4) || (u == 4 && v == 5) || (u == 0 && v == 5)

private lemma g6Cycle5_acyclic :
    ∀ v : Fin 6, ¬ Relation.TransGen (fun a b => g6Cycle5Dir a b = true) v v := by
  intro v h
  have hedge : ∀ a b : Fin 6, g6Cycle5Dir a b = true → a.val < b.val := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hlt : ∀ a b : Fin 6, Relation.TransGen (fun x y => g6Cycle5Dir x y = true) a b → a.val < b.val := by
    intro a b hp; induction hp with
    | single hab => exact hedge _ _ hab
    | tail _ hab ih => exact lt_trans ih (hedge _ _ hab)
  exact lt_irrefl _ (hlt v v h)

/-- 6-node Markovian DAG `G6_Cycle5`: `0→1→2→3→4→5` and `0→5`. -/
def G6_Cycle5 : SemiMarkovianGraph (Fin 6) Empty where
  dir u v := g6Cycle5Dir u v = true
  decDir u v := inferInstanceAs (Decidable (g6Cycle5Dir u v = true))
  acyclic := g6Cycle5_acyclic
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- 6-node Confounded ADMG `G6_Cycle5_conf`: `G6_Cycle5` plus bidirected edge `0 ↔ 5`. -/
def G6_Cycle5_conf : SemiMarkovianGraph (Fin 6) Unit where
  dir u v := g6Cycle5Dir u v = true
  decDir u v := inferInstanceAs (Decidable (g6Cycle5Dir u v = true))
  acyclic := g6Cycle5_acyclic
  uChild₁ _ := 0
  uChild₂ _ := 5
  uChild_ne _ := by decide

/-- The 5 partial-scope premises `S5_Cycle5` on `Fin 6`:
- `P1 = ({2}, {0,3,4,5})` (`M₀ M₁`)
- `P2 = ({1,5}, {2,3})` (`M₃ M₄ M₀`)
- `P3 = ({4}, {0,5})` (`M₀ M₁ M₂ M₃`)
- `P4 = ({1,5}, {2})` (`M₂ M₃ M₄ M₀`)
- `P5 = ({3,5}, {4})` (`M₄ M₀ M₁ M₂`). -/
def S5_Cycle5 : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  { ({2}, {0, 3, 4, 5}),
    ({1, 5}, {2, 3}),
    ({4}, {0, 5}),
    ({1, 5}, {2}),
    ({3, 5}, {4}) }

/-- **HEADLINE THEOREM 5 (`g6_cycle5_target_PGIdentifiable`):**
On the 6-node Markovian DAG `G6_Cycle5`, `S5_Cycle5` uniquely identifies `P(5) = Q({5}, ∅)`
over ALL finite domains! -/
theorem g6_cycle5_target_PGIdentifiable :
    PGIdentifiable G6_Cycle5 S5_Cycle5 {5} ∅ := by
  have hP : (∅ : Finset (Fin 6)) = Finset.univ \ Finset.univ := by decide
  rw [hP]
  let F : Fin 5 → Finset (Fin 6) := ![{1}, {2}, {3}, {4}, {0, 5}]
  let I : Fin 5 → Finset (Fin 6) := ![{0}, {1}, {2}, {3}, {4}]
  have hmem : ∀ p ∈ S5_Cycle5, PGIdentifiable G6_Cycle5 S5_Cycle5 p.1 p.2 :=
    fun p hp _ _ _ _ _ heq obs => heq p hp obs
  refine admgCyclic5_PGIdentifiable (G := G6_Cycle5) (𝒟 := S5_Cycle5)
    (X_T := {5}) (P_T := Finset.univ) F I
    (by decide) (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun _ _ _ u => u.elim)
    (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun r => by fin_cases r <;> decide)
    (fun r => by fin_cases r <;> decide)
    ?_ ?_ ?_ ?_ ?_
  · convert hmem ({2}, {0, 3, 4, 5}) (by decide) using 1 <;> decide
  · convert hmem ({1, 5}, {2, 3}) (by decide) using 1 <;> decide
  · convert hmem ({4}, {0, 5}) (by decide) using 1 <;> decide
  · convert hmem ({1, 5}, {2}) (by decide) using 1 <;> decide
  · convert hmem ({3, 5}, {4}) (by decide) using 1 <;> decide

/-- **HEADLINE THEOREM 6 (`g6_cycle5_conf_target_PGIdentifiable`):**
The exact same 5 premises `S5_Cycle5` ALSO uniquely identify `P(5) = Q({5}, ∅)` on the
confounded 6-node ADMG `G6_Cycle5_conf` (with bidirected edge `0 ↔ 5`)! -/
theorem g6_cycle5_conf_target_PGIdentifiable :
    PGIdentifiable G6_Cycle5_conf S5_Cycle5 {5} ∅ := by
  have hP : (∅ : Finset (Fin 6)) = Finset.univ \ Finset.univ := by decide
  rw [hP]
  let F : Fin 5 → Finset (Fin 6) := ![{1}, {2}, {3}, {4}, {0, 5}]
  let I : Fin 5 → Finset (Fin 6) := ![{0}, {1}, {2}, {3}, {4}]
  have hmem : ∀ p ∈ S5_Cycle5, PGIdentifiable G6_Cycle5_conf S5_Cycle5 p.1 p.2 :=
    fun p hp _ _ _ _ _ heq obs => heq p hp obs
  refine admgCyclic5_PGIdentifiable (G := G6_Cycle5_conf) (𝒟 := S5_Cycle5)
    (X_T := {5}) (P_T := Finset.univ) F I
    (by decide) (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun r s hne u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ => by
      have ha' : a = 0 ∨ a = 5 := by
        rcases hua with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hb' : b = 0 ∨ b = 5 := by
        rcases hub with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hr4 : r = 4 := by
        by_contra h; fin_cases r <;> (try exact absurd rfl h) <;>
          rcases ha' with rfl | rfl <;> simp [F] at ha
      have hs4 : s = 4 := by
        by_contra h; fin_cases s <;> (try exact absurd rfl h) <;>
          rcases hb' with rfl | rfl <;> simp [F] at hb
      exact hne (hr4.trans hs4.symm))
    (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun r => by fin_cases r <;> decide)
    (fun r => by fin_cases r <;> decide)
    ?_ ?_ ?_ ?_ ?_
  · convert hmem ({2}, {0, 3, 4, 5}) (by decide) using 1 <;> decide
  · convert hmem ({1, 5}, {2, 3}) (by decide) using 1 <;> decide
  · convert hmem ({4}, {0, 5}) (by decide) using 1 <;> decide
  · convert hmem ({1, 5}, {2}) (by decide) using 1 <;> decide
  · convert hmem ({3, 5}, {4}) (by decide) using 1 <;> decide

end Benchmarks

end TCCyclicLRProj
end Causality
