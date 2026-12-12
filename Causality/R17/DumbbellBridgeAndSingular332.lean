import Causality.TCTwoLongArmDecidableAndNonabelian
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Round 17c (Subfile 4B, Module `#147`): Intrinsic Bridge Pullback Elimination on Two-Sided-Open Dumbbells & Simultaneous Unanchored Singular `Θ(3,3,2)` Rank-Bottleneck Compression
(`DumbbellBridgeAndSingular332`)

Formalizes `17c-dumbbell-bridge.md` and §5 ("Simultaneous singular arms without an axis anchor")
of `17c-three-arm-encodings.md` over any field `K` (`[Field K]`):

## Part 1 — Intrinsic Pullback Characterization & Exact Bridge Elimination (`17c-dumbbell-bridge.md`)
- `mem_range_diagTensor_iff`: exact intrinsic characterization of `LinearMap.range (diagTensorLin a₀ a₁ b₀ b₁)`
  as `(H₀ ∈ L'₀ ⊗ R'₀) ∧ (H₁ ∈ L'₁ ⊗ R'₁) ∧ (a₀ ⊗ b₀) H₀ = (a₁ ⊗ b₁) H₁` where
  `I = range a₀ ⊓ range a₁`, `J = range b₀ ⊓ range b₁`, `L'_s = a_s⁻¹(I)`, `R'_s = b_s⁻¹(J)`.
- `dumbbell_connected_scope_classify`: 4-way classification of every connected scope on
  `dumbbellInc m n` into hub-free, left-only (exposing `none`), right-only (exposing `none`),
  or crossing (summing `none`).
- `bridge_separates_iff_not_rowSpan` & `bridge_width_le_min_pullback_dim`: exact linear
  row-span criterion and pullback-dimension width cutoff `1 ≤ t ≤ max 1 (min (finrank K X) (finrank K Y))`.

## Part 2 — Simultaneous Unanchored Singular `Θ(3,3,2)` Rank-Bottleneck Compression
(`17c-three-arm-encodings.md` §5)
- `exists_primal_dual_retraction`, `compress_deg2_preserves_sep`, and
  `singular332_rankBottleneck_compress`: on `Θ(3,3,2)` with arbitrary exact-boundary premises
  (no hub observation and no axis anchor required), any separating twin whose chosen interior
  bottleneck site on each arm has both world matrices of rank `≤ r` (`r ≥ 1`) compresses to a
  separating twin with long-arm edges `≤ 4 * r` and short-arm edges `≤ 2 * r`.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace Causality
namespace R17
namespace DumbbellBridgeAndSingular332

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCOneLongArmCutoffAndPrefixBarriers
open Causality.TCTwoLongArmDecidableAndNonabelian

/-! ==========================================================================
## Part 1A — Pullback Spaces, Diagonal Tensor Map & Intrinsic Characterization
========================================================================== -/

section PullbackIntrinsic

variable {K : Type} [Field K]

lemma vec_eq_sum_single {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → K) :
    v = ∑ i : ι, v i • Pi.single i (1 : K) := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma linearMap_apply_eq_sum_single {ι : Type} {V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] (f : (ι → K) →ₗ[K] V) (v : ι → K) :
    f v = ∑ i : ι, v i • f (Pi.single i 1) := by
  conv_lhs => rw [vec_eq_sum_single v]
  simp [map_sum, map_smul]

lemma mulVec_single_one {α β : Type} [Fintype β] [DecidableEq β]
    (M : Matrix α β K) (j : β) :
    M.mulVec (Pi.single j (1 : K)) = fun i => M i j := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [hbj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Pullback submodule `{(u₀, u₁) : U × U | f₀ u₀ = f₁ u₁}`. -/
def pullbackSub {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (f₀ f₁ : U →ₗ[K] V) : Submodule K (U × U) where
  carrier := { p | f₀ p.1 = f₁ p.2 }
  add_mem' {p q} hp hq := by show f₀ (p.1 + q.1) = f₁ (p.2 + q.2); rw [map_add, map_add, hp, hq]
  zero_mem' := by show f₀ 0 = f₁ 0; simp
  smul_mem' c {p} hp := by show f₀ (c • p.1) = f₁ (c • p.2); rw [map_smul, map_smul, hp]

/-- Rank-1 outer product matrix `(u ⊗ v) i j = u i * v j`. -/
def outerVec {ιL ιR : Type} (u : ιL → K) (v : ιR → K) : Matrix ιL ιR K := fun i j => u i * v j

lemma outerVec_zero_left {ιL ιR : Type} (v : ιR → K) : outerVec (K := K) (0 : ιL → K) v = 0 := by
  ext i j; simp [outerVec]

lemma outerVec_zero_right {ιL ιR : Type} (u : ιL → K) : outerVec (K := K) u (0 : ιR → K) = 0 := by
  ext i j; simp [outerVec]

lemma outerVec_smul_left {ιL ιR : Type} (c : K) (u : ιL → K) (v : ιR → K) :
    outerVec (c • u) v = c • outerVec u v := by ext i j; simp [outerVec, mul_assoc]

lemma outerVec_smul_right {ιL ιR : Type} (c : K) (u : ιL → K) (v : ιR → K) :
    outerVec u (c • v) = c • outerVec u v := by ext i j; simp [outerVec]; ring

lemma outerVec_sum_left {ιL ιR α : Type} (s : Finset α) (u : α → ιL → K) (v : ιR → K) :
    outerVec (∑ a ∈ s, u a) v = ∑ a ∈ s, outerVec (u a) v := by
  ext i j; simp [outerVec, Finset.sum_apply, Finset.sum_mul]

lemma outerVec_sum_right {ιL ιR α : Type} (s : Finset α) (u : ιL → K) (v : α → ιR → K) :
    outerVec u (∑ a ∈ s, v a) = ∑ a ∈ s, outerVec u (v a) := by
  ext i j; simp [outerVec, Finset.sum_apply, Finset.mul_sum]

/-- Subspace tensor product `U ⊗ V` inside `Matrix ιL ιR K`. -/
def matTensorSub {ιL ιR : Type} (U : Submodule K (ιL → K)) (V : Submodule K (ιR → K)) :
    Submodule K (Matrix ιL ιR K) :=
  Submodule.span K { M | ∃ u ∈ U, ∃ v ∈ V, M = outerVec u v }

lemma outerVec_mem_matTensorSub {ιL ιR : Type} {U : Submodule K (ιL → K)}
    {V : Submodule K (ιR → K)} {u : ιL → K} {v : ιR → K} (hu : u ∈ U) (hv : v ∈ V) :
    outerVec u v ∈ matTensorSub U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- Any linear map mapping every simple tensor in `U ⊗ V` into a submodule `R` maps all of
`matTensorSub U V` into `R`. -/
lemma linearMap_mem_of_matTensorSub {ιL ιR : Type} {W : Type*} [AddCommGroup W] [Module K W]
    {U : Submodule K (ιL → K)} {V : Submodule K (ιR → K)} {R : Submodule K W}
    (φ : Matrix ιL ιR K →ₗ[K] W)
    (hSimple : ∀ u ∈ U, ∀ v ∈ V, φ (outerVec u v) ∈ R)
    {H : Matrix ιL ιR K} (hH : H ∈ matTensorSub U V) : φ H ∈ R := by
  refine Submodule.span_induction (p := fun M _ => φ M ∈ R) ?_ ?_ ?_ ?_ hH
  · rintro _ ⟨u, hu, v, hv, rfl⟩; exact hSimple u hu v hv
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Tensor product of two linear maps `f ⊗ g : Matrix ιL ιR K →ₗ[K] Matrix ιA ιB K`. -/
def tensorMap {ιL ιR ιA ιB : Type} [Fintype ιL] [DecidableEq ιL] [Fintype ιR] [DecidableEq ιR]
    (f : (ιL → K) →ₗ[K] (ιA → K)) (g : (ιR → K) →ₗ[K] (ιB → K)) :
    Matrix ιL ιR K →ₗ[K] Matrix ιA ιB K where
  toFun H α β := ∑ i : ιL, ∑ j : ιR, f (Pi.single i 1) α * H i j * g (Pi.single j 1) β
  map_add' H₁ H₂ := by
    ext α β
    change (∑ i : ιL, ∑ j : ιR, f (Pi.single i 1) α * (H₁ i j + H₂ i j) * g (Pi.single j 1) β) =
      (∑ i : ιL, ∑ j : ιR, f (Pi.single i 1) α * H₁ i j * g (Pi.single j 1) β) +
      (∑ i : ιL, ∑ j : ιR, f (Pi.single i 1) α * H₂ i j * g (Pi.single j 1) β)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' c H := by
    ext α β
    change (∑ i : ιL, ∑ j : ιR, f (Pi.single i 1) α * (c * H i j) * g (Pi.single j 1) β) =
      c * (∑ i : ιL, ∑ j : ιR, f (Pi.single i 1) α * H i j * g (Pi.single j 1) β)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

lemma tensorMap_outerVec {ιL ιR ιA ιB : Type} [Fintype ιL] [DecidableEq ιL]
    [Fintype ιR] [DecidableEq ιR]
    (f : (ιL → K) →ₗ[K] (ιA → K)) (g : (ιR → K) →ₗ[K] (ιB → K))
    (u : ιL → K) (v : ιR → K) :
    tensorMap f g (outerVec u v) = outerVec (f u) (g v) := by
  ext α β
  change (∑ i : ιL, ∑ j : ιR, f (Pi.single i 1) α * (u i * v j) * g (Pi.single j 1) β) =
    f u α * g v β
  have hfu : f u α = ∑ i : ιL, u i * f (Pi.single i 1) α := by
    conv_lhs => rw [linearMap_apply_eq_sum_single f u]; simp [Finset.sum_apply, smul_eq_mul]
  have hgv : g v β = ∑ j : ιR, v j * g (Pi.single j 1) β := by
    conv_lhs => rw [linearMap_apply_eq_sum_single g v]; simp [Finset.sum_apply, smul_eq_mul]
  rw [hfu, hgv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Diagonal pullback tensor map `D : (X ⊗ Y) →ₗ[K] (L ⊗ R)²` in canonical finite bases of `X, Y`. -/
noncomputable def diagTensorLin {ιL ιR ιA ιB : Type} [Fintype ιL] [Fintype ιR]
    (a₀ a₁ : (ιL → K) →ₗ[K] (ιA → K)) (b₀ b₁ : (ιR → K) →ₗ[K] (ιB → K)) :
    Matrix (Fin (Module.finrank K (pullbackSub a₀ a₁)))
           (Fin (Module.finrank K (pullbackSub b₀ b₁))) K →ₗ[K]
      (Matrix ιL ιR K × Matrix ιL ιR K) where
  toFun W :=
    let bX := Module.finBasis K (pullbackSub a₀ a₁)
    let bY := Module.finBasis K (pullbackSub b₀ b₁)
    (∑ p, ∑ q, W p q • outerVec (bX p).1.1 (bY q).1.1,
     ∑ p, ∑ q, W p q • outerVec (bX p).1.2 (bY q).1.2)
  map_add' W₁ W₂ := by
    apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;>
      simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c W := by
    apply Prod.ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;>
      simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma pair_outerVec_mem_range_diagTensorLin {ιL ιR ιA ιB : Type} [Fintype ιL] [Fintype ιR]
    (a₀ a₁ : (ιL → K) →ₗ[K] (ιA → K)) (b₀ b₁ : (ιR → K) →ₗ[K] (ιB → K))
    (x : pullbackSub a₀ a₁) (y : pullbackSub b₀ b₁) :
    (outerVec x.1.1 y.1.1, outerVec x.1.2 y.1.2) ∈
      LinearMap.range (diagTensorLin a₀ a₁ b₀ b₁) := by
  let bX := Module.finBasis K (pullbackSub a₀ a₁)
  let bY := Module.finBasis K (pullbackSub b₀ b₁)
  refine ⟨outerVec (bX.repr x) (bY.repr y), ?_⟩
  have hSum : ∀ (f : (ιL → K) × (ιL → K) → ιL → K) (g : (ιR → K) × (ιR → K) → ιR → K)
      (hx : f x.1 = ∑ p, bX.repr x p • f (bX p).1)
      (hy : g y.1 = ∑ q, bY.repr y q • g (bY q).1),
      (∑ p, ∑ q, (bX.repr x p * bY.repr y q) • outerVec (f (bX p).1) (g (bY q).1)) =
        outerVec (f x.1) (g y.1) := fun f g hx hy => by
    rw [hx, hy, outerVec_sum_left]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [outerVec_sum_right]
    exact Finset.sum_congr rfl fun q _ => by rw [outerVec_smul_left, outerVec_smul_right, smul_smul]
  apply Prod.ext
  · exact hSum Prod.fst Prod.fst
      (by
        have h := (congrArg (fun z : pullbackSub a₀ a₁ => z.1.1) (bX.sum_repr x)).symm
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Prod.fst_sum, Prod.smul_fst] at h
        exact h)
      (by
        have h := (congrArg (fun z : pullbackSub b₀ b₁ => z.1.1) (bY.sum_repr y)).symm
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Prod.fst_sum, Prod.smul_fst] at h
        exact h)
  · exact hSum Prod.snd Prod.snd
      (by
        have h := (congrArg (fun z : pullbackSub a₀ a₁ => z.1.2) (bX.sum_repr x)).symm
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Prod.snd_sum, Prod.smul_snd] at h
        exact h)
      (by
        have h := (congrArg (fun z : pullbackSub b₀ b₁ => z.1.2) (bY.sum_repr y)).symm
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Prod.snd_sum, Prod.smul_snd] at h
        exact h)

lemma exists_section_on_subspace {U V : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f : U →ₗ[K] V) {S : Submodule K V} (hS : S ≤ LinearMap.range f) :
    ∃ s : V →ₗ[K] U, ∀ y ∈ S, f (s y) = y := by
  let bS := Module.finBasis K S
  let lift : Fin (Module.finrank K S) → U := fun k =>
    Classical.choose (LinearMap.mem_range.mp (hS (bS k).2))
  have hLift : ∀ k, f (lift k) = (bS k).1 := fun k =>
    Classical.choose_spec (LinearMap.mem_range.mp (hS (bS k).2))
  rcases Submodule.exists_isCompl S with ⟨C, hCompl⟩
  let π : V →ₗ[K] S := Submodule.projectionOnto S C hCompl
  let secS : S →ₗ[K] U :=
    { toFun := fun z => ∑ k, bS.repr z k • lift k
      map_add' := fun z₁ z₂ => by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
          Finset.smul_sum] }
  refine ⟨secS.comp π, fun y hy => ?_⟩
  simp only [LinearMap.comp_apply, π, Submodule.projectionOnto_apply_left hCompl ⟨y, hy⟩]
  dsimp only [secS, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  have hEq : (∑ k, f (bS.repr ⟨y, hy⟩ k • lift k)) = (∑ k, bS.repr ⟨y, hy⟩ k • bS k : S).1 := by
    simp only [map_smul, hLift, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  rw [hEq, bS.sum_repr ⟨y, hy⟩]

/-- **HEADLINE THEOREM 1A (`mem_range_diagTensor_iff`, `17c-dumbbell-bridge.md`):**
Exact intrinsic characterization of `LinearMap.range (diagTensorLin a₀ a₁ b₀ b₁)`:
`(H₀, H₁) ∈ range D` iff `H₀ ∈ L'₀ ⊗ R'₀`, `H₁ ∈ L'₁ ⊗ R'₁`, and `(a₀ ⊗ b₀) H₀ = (a₁ ⊗ b₁) H₁`. -/
theorem mem_range_diagTensor_iff {ιL ιR ιA ιB : Type}
    [Fintype ιL] [DecidableEq ιL] [Fintype ιR] [DecidableEq ιR]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (a₀ a₁ : (ιL → K) →ₗ[K] (ιA → K)) (b₀ b₁ : (ιR → K) →ₗ[K] (ιB → K))
    (H : Matrix ιL ιR K × Matrix ιL ιR K) :
    let I := LinearMap.range a₀ ⊓ LinearMap.range a₁
    let J := LinearMap.range b₀ ⊓ LinearMap.range b₁
    let L'₀ := Submodule.comap a₀ I
    let L'₁ := Submodule.comap a₁ I
    let R'₀ := Submodule.comap b₀ J
    let R'₁ := Submodule.comap b₁ J
    H ∈ LinearMap.range (diagTensorLin a₀ a₁ b₀ b₁) ↔
      H.1 ∈ matTensorSub L'₀ R'₀ ∧
      H.2 ∈ matTensorSub L'₁ R'₁ ∧
      tensorMap a₀ b₀ H.1 = tensorMap a₁ b₁ H.2 := by
  intro I J L'₀ L'₁ R'₀ R'₁
  constructor
  · rintro ⟨W, rfl⟩
    let bX := Module.finBasis K (pullbackSub a₀ a₁)
    let bY := Module.finBasis K (pullbackSub b₀ b₁)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [diagTensorLin, LinearMap.coe_mk, AddHom.coe_mk]
      exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
        Submodule.smul_mem _ _ (outerVec_mem_matTensorSub (U := L'₀) (V := R'₀)
          ⟨⟨(bX p).1.1, rfl⟩, ⟨(bX p).1.2, (bX p).2.symm⟩⟩
          ⟨⟨(bY q).1.1, rfl⟩, ⟨(bY q).1.2, (bY q).2.symm⟩⟩)
    · dsimp only [diagTensorLin, LinearMap.coe_mk, AddHom.coe_mk]
      exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
        Submodule.smul_mem _ _ (outerVec_mem_matTensorSub (U := L'₁) (V := R'₁)
          ⟨⟨(bX p).1.1, (bX p).2⟩, ⟨(bX p).1.2, rfl⟩⟩
          ⟨⟨(bY q).1.1, (bY q).2⟩, ⟨(bY q).1.2, rfl⟩⟩)
    · dsimp only [diagTensorLin, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_sum, map_smul, tensorMap_outerVec]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [(bX p).2, (bY q).2]
  · rintro ⟨hH₀, hH₁, hShared⟩
    rcases exists_section_on_subspace a₀ (inf_le_left : I ≤ LinearMap.range a₀) with ⟨sL₀, hsL₀⟩
    rcases exists_section_on_subspace a₁ (inf_le_right : I ≤ LinearMap.range a₁) with ⟨sL₁, hsL₁⟩
    rcases exists_section_on_subspace b₀ (inf_le_left : J ≤ LinearMap.range b₀) with ⟨sR₀, hsR₀⟩
    rcases exists_section_on_subspace b₁ (inf_le_right : J ≤ LinearMap.range b₁) with ⟨sR₁, hsR₁⟩
    let D := diagTensorLin a₀ a₁ b₀ b₁
    let M : Matrix ιA ιB K := tensorMap a₀ b₀ H.1
    have hM : M ∈ matTensorSub I J :=
      linearMap_mem_of_matTensorSub (tensorMap a₀ b₀)
        (fun u hu v hv => by rw [tensorMap_outerVec]; exact outerVec_mem_matTensorSub hu hv) hH₀
    have hBlockShared : (tensorMap sL₀ sR₀ M, tensorMap sL₁ sR₁ M) ∈ LinearMap.range D :=
      linearMap_mem_of_matTensorSub
        ((tensorMap sL₀ sR₀).prod (tensorMap sL₁ sR₁))
        (fun y hy z hz => by
          change (tensorMap sL₀ sR₀ (outerVec y z), tensorMap sL₁ sR₁ (outerVec y z)) ∈ LinearMap.range D
          rw [tensorMap_outerVec, tensorMap_outerVec]
          exact pair_outerVec_mem_range_diagTensorLin a₀ a₁ b₀ b₁
            ⟨(sL₀ y, sL₁ y), by show a₀ (sL₀ y) = a₁ (sL₁ y); rw [hsL₀ y hy, hsL₁ y hy]⟩
            ⟨(sR₀ z, sR₁ z), by show b₀ (sR₀ z) = b₁ (sR₁ z); rw [hsR₀ z hz, hsR₁ z hz]⟩) hM
    let rem0 : Matrix ιL ιR K →ₗ[K] (Matrix ιL ιR K × Matrix ιL ιR K) :=
      (LinearMap.id - (tensorMap sL₀ sR₀).comp (tensorMap a₀ b₀)).prod 0
    have hBlock0 : rem0 H.1 ∈ LinearMap.range D :=
      linearMap_mem_of_matTensorSub rem0 (fun u hu v hv => by
        change (outerVec u v - tensorMap sL₀ sR₀ (tensorMap a₀ b₀ (outerVec u v)),
          (0 : Matrix ιL ιR K)) ∈ LinearMap.range D
        rw [tensorMap_outerVec, tensorMap_outerVec]
        let uS := sL₀ (a₀ u); let uK := u - uS; let vS := sR₀ (b₀ v); let vK := v - vS
        have huK : a₀ uK = 0 := by show a₀ (u - sL₀ (a₀ u)) = 0; rw [map_sub, hsL₀ _ hu, sub_self]
        have hvK : b₀ vK = 0 := by show b₀ (v - sR₀ (b₀ v)) = 0; rw [map_sub, hsR₀ _ hv, sub_self]
        have hEq : outerVec u v - outerVec uS vS = outerVec uK v + outerVec uS vK := by
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, outerVec, uK, vK, Pi.sub_apply]; ring
        rw [hEq]
        have h1 : (outerVec uK v, (0 : Matrix ιL ιR K)) ∈ LinearMap.range D := by
          simpa [outerVec_zero_left] using pair_outerVec_mem_range_diagTensorLin a₀ a₁ b₀ b₁
            ⟨(uK, 0), by show a₀ uK = a₁ 0; simp [huK]⟩
            ⟨(v, sR₁ (b₀ v)), by show b₀ v = b₁ (sR₁ (b₀ v)); rw [hsR₁ _ hv]⟩
        have h2 : (outerVec uS vK, (0 : Matrix ιL ιR K)) ∈ LinearMap.range D := by
          simpa [outerVec_zero_right] using pair_outerVec_mem_range_diagTensorLin a₀ a₁ b₀ b₁
            ⟨(uS, sL₁ (a₀ u)), by show a₀ uS = a₁ (sL₁ (a₀ u)); rw [hsL₀ _ hu, hsL₁ _ hu]⟩
            ⟨(vK, 0), by show b₀ vK = b₁ 0; simp [hvK]⟩
        simpa using Submodule.add_mem (LinearMap.range D) h1 h2) hH₀
    let rem1 : Matrix ιL ιR K →ₗ[K] (Matrix ιL ιR K × Matrix ιL ιR K) :=
      (0 : Matrix ιL ιR K →ₗ[K] Matrix ιL ιR K).prod
        (LinearMap.id - (tensorMap sL₁ sR₁).comp (tensorMap a₁ b₁))
    have hBlock1 : rem1 H.2 ∈ LinearMap.range D :=
      linearMap_mem_of_matTensorSub rem1 (fun u hu v hv => by
        change ((0 : Matrix ιL ιR K),
          outerVec u v - tensorMap sL₁ sR₁ (tensorMap a₁ b₁ (outerVec u v))) ∈ LinearMap.range D
        rw [tensorMap_outerVec, tensorMap_outerVec]
        let uS := sL₁ (a₁ u); let uK := u - uS; let vS := sR₁ (b₁ v); let vK := v - vS
        have huK : a₁ uK = 0 := by show a₁ (u - sL₁ (a₁ u)) = 0; rw [map_sub, hsL₁ _ hu, sub_self]
        have hvK : b₁ vK = 0 := by show b₁ (v - sR₁ (b₁ v)) = 0; rw [map_sub, hsR₁ _ hv, sub_self]
        have hEq : outerVec u v - outerVec uS vS = outerVec uK v + outerVec uS vK := by
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, outerVec, uK, vK, Pi.sub_apply]; ring
        rw [hEq]
        have h1 : ((0 : Matrix ιL ιR K), outerVec uK v) ∈ LinearMap.range D := by
          simpa [outerVec_zero_left] using pair_outerVec_mem_range_diagTensorLin a₀ a₁ b₀ b₁
            ⟨(0, uK), by show a₀ 0 = a₁ uK; simp [huK]⟩
            ⟨(sR₀ (b₁ v), v), by show b₀ (sR₀ (b₁ v)) = b₁ v; rw [hsR₀ _ hv]⟩
        have h2 : ((0 : Matrix ιL ιR K), outerVec uS vK) ∈ LinearMap.range D := by
          simpa [outerVec_zero_right] using pair_outerVec_mem_range_diagTensorLin a₀ a₁ b₀ b₁
            ⟨(sL₀ (a₁ u), uS), by show a₀ (sL₀ (a₁ u)) = a₁ uS; rw [hsL₀ _ hu, hsL₁ _ hu]⟩
            ⟨(0, vK), by show b₀ 0 = b₁ vK; simp [hvK]⟩
        simpa using Submodule.add_mem (LinearMap.range D) h1 h2) hH₁
    have hSum : (tensorMap sL₀ sR₀ M, tensorMap sL₁ sR₁ M) + rem0 H.1 + rem1 H.2 = H := by
      apply Prod.ext <;> simp [rem0, rem1, M, hShared]
    rw [← hSum]
    exact Submodule.add_mem _ (Submodule.add_mem _ hBlockShared hBlock0) hBlock1

/-- Rank decomposition of `diagTensorLin W` into `min (finrank K X) (finrank K Y)` paired slices. -/
lemma diagTensorLin_rankDecomp_min {ιL ιR ιA ιB : Type} [Fintype ιL] [Fintype ιR]
    (a₀ a₁ : (ιL → K) →ₗ[K] (ιA → K)) (b₀ b₁ : (ιR → K) →ₗ[K] (ιB → K))
    (W : Matrix (Fin (Module.finrank K (pullbackSub a₀ a₁)))
                (Fin (Module.finrank K (pullbackSub b₀ b₁))) K) :
    let t := min (Module.finrank K (pullbackSub a₀ a₁))
                 (Module.finrank K (pullbackSub b₀ b₁))
    ∃ (x : Fin t → pullbackSub a₀ a₁) (y : Fin t → pullbackSub b₀ b₁),
      diagTensorLin a₀ a₁ b₀ b₁ W =
        (∑ k : Fin t, outerVec (x k).1.1 (y k).1.1,
         ∑ k : Fin t, outerVec (x k).1.2 (y k).1.2) := by
  intro t
  let bX := Module.finBasis K (pullbackSub a₀ a₁)
  let bY := Module.finBasis K (pullbackSub b₀ b₁)
  by_cases hle : Module.finrank K (pullbackSub a₀ a₁) ≤ Module.finrank K (pullbackSub b₀ b₁)
  · have ht : t = Module.finrank K (pullbackSub a₀ a₁) := Nat.min_eq_left hle
    refine ⟨fun k => bX (Fin.cast ht k), fun k => ∑ q, W (Fin.cast ht k) q • bY q, ?_⟩
    apply Prod.ext <;>
    · change (∑ p, ∑ q, W p q • outerVec _ _) = ∑ k : Fin t, outerVec _ _
      rw [← Equiv.sum_comp (finCongr ht)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, outerVec_sum_right]
      exact Finset.sum_congr rfl fun q _ => (outerVec_smul_right _ _ _).symm
  · have ht : t = Module.finrank K (pullbackSub b₀ b₁) := Nat.min_eq_right (Nat.le_of_not_le hle)
    refine ⟨fun k => ∑ p, W p (Fin.cast ht k) • bX p, fun k => bY (Fin.cast ht k), ?_⟩
    apply Prod.ext <;>
    · change (∑ p, ∑ q, W p q • outerVec _ _) = ∑ k : Fin t, outerVec _ _
      rw [Finset.sum_comm, ← Equiv.sum_comp (finCongr ht)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, outerVec_sum_left]
      exact Finset.sum_congr rfl fun p _ => (outerVec_smul_left _ _ _).symm

/-- Canonical linear equivalence `((ι → K) →ₗ[K] K) ≃ₗ[K] (ι → K)`. -/
def dualVecEquiv {ι : Type} [Fintype ι] [DecidableEq ι] : ((ι → K) →ₗ[K] K) ≃ₗ[K] (ι → K) where
  toFun f i := f (Pi.single i 1)
  invFun v :=
    { toFun := fun w => ∑ i : ι, v i * w i
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  left_inv f := LinearMap.ext fun w => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [linearMap_apply_eq_sum_single f w]
    exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
  right_inv v := funext fun i => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensional row-span / annihilator equivalence over any field `K`. -/
lemma not_mem_rowSpan_iff_exists_sep {ι J : Type} [Fintype ι] [DecidableEq ι]
    (C_rows : J → ((ι → K) →ₗ[K] K)) (z : (ι → K) →ₗ[K] K) :
    z ∉ Submodule.span K (Set.range C_rows) ↔
      ∃ w : ι → K, (∀ j : J, C_rows j w = 0) ∧ z w ≠ 0 := by
  constructor
  · intro hzNot
    let e := dualVecEquiv (K := K) (ι := ι)
    let S : Submodule K (ι → K) := Submodule.span K (Set.range fun j => e (C_rows j))
    have hzS : e z ∉ S := fun hzIn => hzNot (by
      have hBack : e.symm (e z) = z := e.symm_apply_apply z
      rw [← hBack]
      refine Submodule.span_induction
        (p := fun v _ => e.symm v ∈ Submodule.span K (Set.range C_rows)) ?_ ?_ ?_ ?_ hzIn
      · rintro _ ⟨j, rfl⟩; rw [e.symm_apply_apply]; exact Submodule.subset_span ⟨j, rfl⟩
      · simp
      · intro v₁ v₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      · intro c v _ hv; rw [map_smul]; exact Submodule.smul_mem _ c hv)
    rcases Submodule.exists_isCompl S with ⟨C, hCompl⟩
    let pC : (ι → K) →ₗ[K] C := Submodule.projectionOnto C S hCompl.symm
    have hpz : (pC (e z)).1 ≠ 0 := fun h0 => by
      have hzDecomp : e z ∈ S ⊔ C := by rw [hCompl.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hzDecomp with ⟨s, hs, c, hc, hsc⟩
      have hc0 : c = 0 := by
        have h1 : pC (e z) = ⟨c, hc⟩ := by
          rw [← hsc, map_add, Submodule.projectionOnto_apply_right hCompl.symm ⟨s, hs⟩,
            Submodule.projectionOnto_apply_left hCompl.symm ⟨c, hc⟩, zero_add]
        exact (congrArg Subtype.val h1).symm.trans h0
      rw [hc0, add_zero] at hsc; exact hzS (hsc ▸ hs)
    have hNe : ∃ i₀ : ι, (pC (e z)).1 i₀ ≠ 0 := by
      by_contra hAll; apply hpz; funext i; by_contra hi; exact hAll ⟨i, hi⟩
    rcases hNe with ⟨i₀, hi₀⟩
    let φ : (ι → K) →ₗ[K] K :=
      { toFun := fun v => (pC v).1 i₀
        map_add' := fun v₁ v₂ => by simp [map_add]
        map_smul' := fun c v => by simp [map_smul] }
    let w : ι → K := fun i => φ (Pi.single i 1)
    have hPhi : ∀ f : (ι → K) →ₗ[K] K, f w = φ (e f) := fun f => by
      conv_lhs => rw [← e.symm_apply_apply f]
      conv_rhs => rw [linearMap_apply_eq_sum_single φ (e f)]
      simp [e, dualVecEquiv, w, smul_eq_mul]
    refine ⟨w, fun j => ?_, by rw [hPhi z]; exact hi₀⟩
    rw [hPhi (C_rows j)]
    have h0 : pC (e (C_rows j)) = 0 :=
      Submodule.projectionOnto_apply_right hCompl.symm ⟨_, Submodule.subset_span ⟨j, rfl⟩⟩
    simp [φ, h0]
  · rintro ⟨w, hKill, hNz⟩ hzIn
    exact hNz (Submodule.span_induction (p := fun f _ => f w = 0)
      (by rintro _ ⟨j, rfl⟩; exact hKill j) (by simp)
      (fun _ _ _ _ hf hg => by simp [hf, hg]) (fun _ _ _ hf => by simp [hf]) hzIn)

/-- Matrix-domain specialization of `not_mem_rowSpan_iff_exists_sep`. -/
lemma not_mem_rowSpan_matrix_iff {α β J : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (C_rows : J → (Matrix α β K →ₗ[K] K)) (z : Matrix α β K →ₗ[K] K) :
    z ∉ Submodule.span K (Set.range C_rows) ↔
      ∃ W : Matrix α β K, (∀ j : J, C_rows j W = 0) ∧ z W ≠ 0 := by
  let e : Matrix α β K ≃ₗ[K] (α × β → K) :=
    { toFun := fun M p => M p.1 p.2, invFun := fun v a b => v (a, b),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hSpan :
      z ∈ Submodule.span K (Set.range C_rows) ↔
      z.comp e.symm.toLinearMap ∈
        Submodule.span K (Set.range fun j => (C_rows j).comp e.symm.toLinearMap) := by
    constructor
    · intro hz
      refine Submodule.span_induction
        (p := fun f _ => f.comp e.symm.toLinearMap ∈
          Submodule.span K (Set.range fun j => (C_rows j).comp e.symm.toLinearMap)) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
      · simp
      · intro f g _ _ hf hg; simpa [LinearMap.add_comp] using Submodule.add_mem _ hf hg
      · intro c f _ hf; simpa [LinearMap.smul_comp] using Submodule.smul_mem _ c hf
    · intro hz
      have hBack : (z.comp e.symm.toLinearMap).comp e.toLinearMap = z := by ext M; simp
      rw [← hBack]
      refine Submodule.span_induction
        (p := fun g _ => g.comp e.toLinearMap ∈ Submodule.span K (Set.range C_rows)) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        have hj : ((C_rows j).comp e.symm.toLinearMap).comp e.toLinearMap = C_rows j := by ext M; simp
        rw [hj]; exact Submodule.subset_span ⟨j, rfl⟩
      · simp
      · intro f g _ _ hf hg; simpa [LinearMap.add_comp] using Submodule.add_mem _ hf hg
      · intro c f _ hf; simpa [LinearMap.smul_comp] using Submodule.smul_mem _ c hf
  rw [hSpan, not_mem_rowSpan_iff_exists_sep]
  exact ⟨fun ⟨v, hk, hn⟩ => ⟨e.symm v, hk, hn⟩,
    fun ⟨W, hk, hn⟩ => ⟨e W, fun j => by simpa using hk j, by simpa using hn⟩⟩

end PullbackIntrinsic

/-! ==========================================================================
## Part 1B — Dumbbell Connected-Scope Classification & Exact Bridge Elimination
========================================================================== -/

section DumbbellBridgeElimination

variable {K : Type} [Field K]

/-- Four-way classification of a connected scope on `dumbbellInc m n`. -/
inductive DumbbellScopeClass (m n : ℕ) [NeZero m] [NeZero n]
    (S : Finset (DumbbellSite m n)) : Prop
  | hubFree
      (hL : Sum.inl (0 : Fin m) ∉ S) (hR : Sum.inr (0 : Fin n) ∉ S)
      (hNone : (none : DumbbellLeg m n) ∉ boundaryLegs (dumbbellInc m n) S)
  | leftOnly
      (hL : Sum.inl (0 : Fin m) ∈ S) (hR : Sum.inr (0 : Fin n) ∉ S)
      (hSub : S ⊆ leftLobe m n)
      (hNone : (none : DumbbellLeg m n) ∈ boundaryLegs (dumbbellInc m n) S)
  | rightOnly
      (hL : Sum.inl (0 : Fin m) ∉ S) (hR : Sum.inr (0 : Fin n) ∈ S)
      (hSub : S ⊆ rightLobe m n)
      (hNone : (none : DumbbellLeg m n) ∈ boundaryLegs (dumbbellInc m n) S)
  | crossing
      (hL : Sum.inl (0 : Fin m) ∈ S) (hR : Sum.inr (0 : Fin n) ∈ S)
      (hNone : (none : DumbbellLeg m n) ∉ boundaryLegs (dumbbellInc m n) S)

private lemma dumbbell_none_mem_inc_iff {m n : ℕ} [NeZero m] [NeZero n]
    (e : DumbbellSite m n) :
    (none : DumbbellLeg m n) ∈ dumbbellInc m n e ↔ e = Sum.inl 0 ∨ e = Sum.inr 0 := by
  cases e with
  | inl i => by_cases hi : i = 0 <;> simp [dumbbellInc, hi]
  | inr j => by_cases hj : j = 0 <;> simp [dumbbellInc, hj]

private lemma dumbbell_conn_crossing_roots {m n : ℕ} [NeZero m] [NeZero n]
    {S : Finset (DumbbellSite m n)} (hConn : IsFactorConn (dumbbellInc m n) S)
    {i₀ : Fin m} {j₀ : Fin n} (hi₀ : Sum.inl i₀ ∈ S) (hj₀ : Sum.inr j₀ ∈ S) :
    Sum.inl (0 : Fin m) ∈ S ∧ Sum.inr (0 : Fin n) ∈ S := by
  have hStep : ∀ {a b : DumbbellSite m n},
      Relation.ReflTransGen
        (fun x y => x ∈ S ∧ y ∈ S ∧ FactorAdj (dumbbellInc m n) x y) a b →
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
          cases l with
          | none =>
            have h1 := (dumbbell_none_mem_inc_iff (Sum.inl ix)).mp hl1
            have h2 := (dumbbell_none_mem_inc_iff (Sum.inr jy)).mp hl2
            simp only [Sum.inl.injEq, reduceCtorEq, or_false, Sum.inr.injEq, false_or] at h1 h2
            subst h1; subst h2; exact ⟨hxS, hyS⟩
          | some a' =>
            cases a' with
            | inl _ => by_cases h0 : jy = 0 <;> simp [dumbbellInc, h0] at hl2
            | inr _ => by_cases h0 : ix = 0 <;> simp [dumbbellInc, h0] at hl1
      | inr _ => exact ih ha (by simp [hx])
  exact hStep (hConn.2 (Sum.inl i₀) hi₀ (Sum.inr j₀) hj₀) rfl rfl

/-- **Connected Scope Classification on `dumbbellInc m n`.** -/
theorem dumbbell_connected_scope_classify {m n : ℕ} [NeZero m] [NeZero n]
    {S : Finset (DumbbellSite m n)} (hConn : IsFactorConn (dumbbellInc m n) S) :
    DumbbellScopeClass m n S := by
  by_cases hL : Sum.inl (0 : Fin m) ∈ S
  · by_cases hR : Sum.inr (0 : Fin n) ∈ S
    · refine .crossing hL hR ?_
      simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      rintro _ ⟨e, heNot, hNone⟩
      rcases (dumbbell_none_mem_inc_iff e).mp hNone with rfl | rfl
      · exact heNot hL
      · exact heNot hR
    · refine .leftOnly hL hR (fun e he => by
        cases e with
        | inl i => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        | inr j => exact absurd (dumbbell_conn_crossing_roots hConn hL he).2 hR) ?_
      simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨Sum.inl 0, hL, by simp [dumbbellInc]⟩, ⟨Sum.inr 0, hR, by simp [dumbbellInc]⟩⟩
  · by_cases hR : Sum.inr (0 : Fin n) ∈ S
    · refine .rightOnly hL hR (fun e he => by
        cases e with
        | inr j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        | inl i => exact absurd (dumbbell_conn_crossing_roots hConn he hR).1 hL) ?_
      simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨Sum.inr 0, hR, by simp [dumbbellInc]⟩, ⟨Sum.inl 0, hL, by simp [dumbbellInc]⟩⟩
    · refine .hubFree hL hR ?_
      simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      rintro ⟨e, heS, hNone⟩ _
      rcases (dumbbell_none_mem_inc_iff e).mp hNone with rfl | rfl
      · exact hL heS
      · exact hR heS

abbrev LeftRootDom {m n : ℕ} [NeZero m] [NeZero n] (Dom : DumbbellLeg m n → Type) : Type :=
  LegAssign Dom (dumbbellInc m n (Sum.inl 0) \ {none})

abbrev RightRootDom {m n : ℕ} [NeZero m] [NeZero n] (Dom : DumbbellLeg m n → Type) : Type :=
  LegAssign Dom (dumbbellInc m n (Sum.inr 0) \ {none})

def mkBridgeRootTensor {m n : ℕ} [NeZero m] [NeZero n] {Dom : DumbbellLeg m n → Type}
    {BNew : Type} (r : DumbbellSite m n) (hrNone : none ∈ dumbbellInc m n r)
    (f : BNew → LegAssign Dom (dumbbellInc m n r \ {none}) → K) :
    HNTensorK K (replaceBridgeDom Dom BNew) (dumbbellInc m n r) :=
  fun x => f (x ⟨none, hrNone⟩) fun l =>
    match hlv : l.val with
    | none => absurd (Finset.mem_sdiff.mp l.2).2 (by simp [hlv])
    | some a => x ⟨some a, hlv ▸ (Finset.mem_sdiff.mp l.2).1⟩

def keepDumbbellNonRoot {m n : ℕ} [NeZero m] [NeZero n] {Dom : DumbbellLeg m n → Type}
    {BNew : Type} (e : DumbbellSite m n) (heNone : none ∉ dumbbellInc m n e)
    (Te : HNTensorK K Dom (dumbbellInc m n e)) :
    HNTensorK K (replaceBridgeDom Dom BNew) (dumbbellInc m n e) :=
  fun x => Te fun l =>
    match hlv : l.val with
    | none => absurd (hlv ▸ l.2) heNone
    | some a => x ⟨some a, hlv ▸ l.2⟩

/-- Full dumbbell tensor network on `replaceBridgeDom Dom BNew` with fixed non-hub tensors
from `Tbase` and bridge endpoint slices `l` (left) and `r` (right). -/
def mkDumbbellWithBridge {m n : ℕ} [NeZero m] [NeZero n] {Dom : DumbbellLeg m n → Type}
    {BNew : Type}
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K) :
    ∀ e : DumbbellSite m n, HNTensorK K (replaceBridgeDom Dom BNew) (dumbbellInc m n e) := fun e =>
  if hL : e = Sum.inl 0 then hL ▸ mkBridgeRootTensor (Sum.inl 0) (by simp [dumbbellInc]) l
  else if hR : e = Sum.inr 0 then hR ▸ mkBridgeRootTensor (Sum.inr 0) (by simp [dumbbellInc]) r
  else keepDumbbellNonRoot e (fun h => by
    rcases (dumbbell_none_mem_inc_iff e).mp h with h1 | h2
    · exact hL h1
    · exact hR h2) (Tbase e)

noncomputable def oneSidedRootLin {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)]
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (r : DumbbellSite m n) (S : Finset (DumbbellSite m n)) (hrS : r ∈ S)
    (hNoOther : ∀ e ∈ S, e ≠ r → none ∉ dumbbellInc m n e)
    (O : Finset (DumbbellLeg m n)) (x : LegAssign Dom O) :
    (LegAssign Dom (dumbbellInc m n r \ {none}) → K) →ₗ[K] K where
  toFun u :=
    ∑ w : LegAssign Dom ((S.biUnion (dumbbellInc m n)) \ insert none O),
      u (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨r, hrS, (Finset.mem_sdiff.mp l.2).1⟩, fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact (Finset.mem_sdiff.mp l.2).2 (Finset.mem_singleton.mpr h1)
            · exact h h2⟩⟩) *
      ∏ e : ↥(S.erase r), Tbase e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨e.val, (Finset.mem_erase.mp e.2).2, l.2⟩, fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hNoOther e.val (Finset.mem_erase.mp e.2).2
                (Finset.mem_erase.mp e.2).1 (h1 ▸ l.2)
            · exact h h2⟩⟩)
  map_add' u₁ u₂ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp [add_mul]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def nonBridgeLegEquiv {m n : ℕ} {Dom : DumbbellLeg m n → Type} {BNew : Type}
    {O : Finset (DumbbellLeg m n)} (hNoneO : none ∉ O) :
    LegAssign (replaceBridgeDom Dom BNew) O ≃ LegAssign Dom O where
  toFun x l := match hlv : l.val with | none => absurd (hlv ▸ l.2) hNoneO | some a => x ⟨some a, hlv ▸ l.2⟩
  invFun x l := match hlv : l.val with | none => absurd (hlv ▸ l.2) hNoneO | some a => x ⟨some a, hlv ▸ l.2⟩
  left_inv x := funext fun ⟨lv, hlv⟩ => by cases lv with | none => exact absurd hlv hNoneO | some _ => rfl
  right_inv x := funext fun ⟨lv, hlv⟩ => by cases lv with | none => exact absurd hlv hNoneO | some _ => rfl

lemma evalSubTNK_hubFree_bridgeIndep {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)]
    {BNew : Type} [Fintype BNew]
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K)
    (S : Finset (DumbbellSite m n))
    (hL : Sum.inl (0 : Fin m) ∉ S) (hR : Sum.inr (0 : Fin n) ∉ S)
    (O : Finset (DumbbellLeg m n)) (hNoneO : none ∉ O)
    (x : LegAssign (replaceBridgeDom Dom BNew) O) :
    evalSubTNK (dumbbellInc m n) (mkDumbbellWithBridge Tbase l r) S O x =
      evalSubTNK (dumbbellInc m n) Tbase S O (nonBridgeLegEquiv hNoneO x) := by
  have hNoneInt : none ∉ (S.biUnion (dumbbellInc m n)) \ O := fun h => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1 with ⟨e, heS, hne⟩
    rcases (dumbbell_none_mem_inc_iff e).mp hne with rfl | rfl
    · exact hL heS
    · exact hR heS
  unfold evalSubTNK
  rw [← Equiv.sum_comp (nonBridgeLegEquiv hNoneInt).symm]
  refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun e _ => ?_
  have heL : e.1 ≠ Sum.inl 0 := fun h => hL (h ▸ e.2)
  have heR : e.1 ≠ Sum.inr 0 := fun h => hR (h ▸ e.2)
  have heNone : none ∉ dumbbellInc m n e.1 := fun h => by
    rcases (dumbbell_none_mem_inc_iff e.1).mp h with h1 | h2; exact heL h1; exact heR h2
  simp only [mkDumbbellWithBridge, heL, heR, ↓reduceDIte, keepDumbbellNonRoot]
  congr 1; funext ⟨lv, hlv⟩
  cases lv with
  | none => exact absurd hlv heNone
  | some a =>
    by_cases haO : (some a : DumbbellLeg m n) ∈ O
    · simp [haO, nonBridgeLegEquiv]; rfl
    · simp [haO, nonBridgeLegEquiv]

lemma evalSubTNK_oneSidedRoot_eq {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] {BNew : Type} [Fintype BNew]
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (r : DumbbellSite m n) (hrNone : none ∈ dumbbellInc m n r)
    (f : BNew → LegAssign Dom (dumbbellInc m n r \ {none}) → K)
    (Tnew : ∀ e : DumbbellSite m n, HNTensorK K (replaceBridgeDom Dom BNew) (dumbbellInc m n e))
    (hTr : Tnew r = mkBridgeRootTensor r hrNone f)
    (S : Finset (DumbbellSite m n)) (hrS : r ∈ S)
    (hNoOther : ∀ e ∈ S, e ≠ r → none ∉ dumbbellInc m n e)
    (hTOther : ∀ e (heS : e ∈ S) (her : e ≠ r),
      Tnew e = keepDumbbellNonRoot e (hNoOther e heS her) (Tbase e))
    (O : Finset (DumbbellLeg m n)) (_hNoneO : none ∉ O)
    (s : BNew) (x : LegAssign Dom O) :
    let x' : LegAssign (replaceBridgeDom Dom BNew) (insert none O) := fun leg =>
      match hlv : leg.val with
      | none => s
      | some a => x ⟨some a, (Finset.mem_insert.mp (hlv ▸ leg.2)).resolve_left (by simp)⟩
    evalSubTNK (dumbbellInc m n) Tnew S (insert none O) x' =
      oneSidedRootLin Tbase r S hrS hNoOther O x (f s) := by
  intro x'
  have hNoneInt : none ∉ (S.biUnion (dumbbellInc m n)) \ insert none O := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self none O)
  unfold evalSubTNK oneSidedRootLin; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Equiv.sum_comp (nonBridgeLegEquiv hNoneInt).symm]
  refine Finset.sum_congr rfl fun w _ => ?_
  let eE : ↥S ≃ Option ↥(S.erase r) :=
    { toFun := fun e => if h : e.val = r then none else some ⟨e.val, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
      invFun := fun o => match o with | none => ⟨r, hrS⟩ | some e => ⟨e.val, (Finset.mem_erase.mp e.2).2⟩
      left_inv := fun e => by by_cases h : e.val = r; exact (by simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm); simp only [h, ↓reduceDIte]
      right_inv := fun o => by cases o with | none => simp | some e => simp [(Finset.mem_erase.mp e.2).1] }
  rw [← Equiv.prod_comp eE.symm, Fintype.prod_option]
  congr 1
  · dsimp only [eE, Equiv.coe_fn_symm_mk]
    rw [hTr]; unfold mkBridgeRootTensor
    have hMemIn : (none : DumbbellLeg m n) ∈ insert none O := Finset.mem_insert_self none O
    simp only [hMemIn, ↓reduceDIte]; congr 1; funext ⟨lv, hlv⟩
    cases lv with
    | none => exact absurd (Finset.mem_singleton_self none) (Finset.mem_sdiff.mp hlv).2
    | some a =>
      by_cases haO : (some a : DumbbellLeg m n) ∈ O
      · simp [haO, Finset.mem_insert_of_mem haO, x']
      · simp [haO, (by simp [haO] : (some a : DumbbellLeg m n) ∉ insert none O), nonBridgeLegEquiv]
  · refine Finset.prod_congr rfl fun e _ => ?_
    dsimp only [eE, Equiv.coe_fn_symm_mk]
    have heS := (Finset.mem_erase.mp e.2).2; have her := (Finset.mem_erase.mp e.2).1
    rw [hTOther e.val heS her]; unfold keepDumbbellNonRoot
    congr 1; funext ⟨lv, hlv⟩
    cases lv with
    | none => exact absurd hlv (hNoOther e.val heS her)
    | some a =>
      by_cases haO : (some a : DumbbellLeg m n) ∈ O
      · simp [haO, Finset.mem_insert_of_mem haO, x']
      · simp [haO, (by simp [haO] : (some a : DumbbellLeg m n) ∉ insert none O), nonBridgeLegEquiv]

def collapseLin {ιL ιR : Type} [Fintype ιL] [DecidableEq ιL] [Fintype ιR] [DecidableEq ιR]
    (fL : (ιL → K) →ₗ[K] K) (fR : (ιR → K) →ₗ[K] K) : Matrix ιL ιR K →ₗ[K] K where
  toFun H := ∑ i : ιL, ∑ j : ιR, fL (Pi.single i 1) * fR (Pi.single j 1) * H i j
  map_add' H₁ H₂ := by
    simp only [Matrix.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c H := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma collapseLin_sum_outerVec {ιL ιR B : Type} [Fintype ιL] [DecidableEq ιL]
    [Fintype ιR] [DecidableEq ιR] [Fintype B]
    (fL : (ιL → K) →ₗ[K] K) (fR : (ιR → K) →ₗ[K] K)
    (l : B → ιL → K) (r : B → ιR → K) :
    collapseLin fL fR (∑ t : B, outerVec (l t) (r t)) = ∑ t : B, fL (l t) * fR (r t) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (∑ i : ιL, ∑ j : ιR, fL (Pi.single i 1) * fR (Pi.single j 1) * (l t i * r t j)) =
    fL (l t) * fR (r t)
  have h1 : fL (l t) = ∑ i : ιL, l t i * fL (Pi.single i 1) := by
    conv_lhs => rw [linearMap_apply_eq_sum_single fL (l t)]; simp [smul_eq_mul]
  have h2 : fR (r t) = ∑ j : ιR, r t j * fR (Pi.single j 1) := by
    conv_lhs => rw [linearMap_apply_eq_sum_single fR (r t)]; simp [smul_eq_mul]
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

lemma evalSubTNK_crossing_collapse {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {BNew : Type} [Fintype BNew]
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K)
    (S : Finset (DumbbellSite m n))
    (hL0 : Sum.inl (0 : Fin m) ∈ S) (hR0 : Sum.inr (0 : Fin n) ∈ S)
    (O : Finset (DumbbellLeg m n)) (hNoneO : none ∉ O) (x : LegAssign Dom O) :
    let SL := S ∩ leftLobe m n; let SR := S ∩ rightLobe m n
    let OL := O.filter (fun leg => match leg with | some (Sum.inl _) => true | _ => false)
    let OR := O.filter (fun leg => match leg with | some (Sum.inr _) => true | _ => false)
    have hL0' : Sum.inl (0 : Fin m) ∈ SL :=
      Finset.mem_inter.mpr ⟨hL0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    have hR0' : Sum.inr (0 : Fin n) ∈ SR :=
      Finset.mem_inter.mpr ⟨hR0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    have hNoL : ∀ e ∈ SL, e ≠ Sum.inl 0 → none ∉ dumbbellInc m n e := fun e heS her h => by
      rcases (dumbbell_none_mem_inc_iff e).mp h with rfl | rfl
      · exact her rfl
      · rcases Finset.mem_image.mp (Finset.mem_inter.mp heS).2 with ⟨_, _, hc⟩; cases hc
    have hNoR : ∀ e ∈ SR, e ≠ Sum.inr 0 → none ∉ dumbbellInc m n e := fun e heS her h => by
      rcases (dumbbell_none_mem_inc_iff e).mp h with rfl | rfl
      · rcases Finset.mem_image.mp (Finset.mem_inter.mp heS).2 with ⟨_, _, hc⟩; cases hc
      · exact her rfl
    let xL : LegAssign Dom OL := fun leg => x ⟨leg.1, (Finset.mem_filter.mp leg.2).1⟩
    let xR : LegAssign Dom OR := fun leg => x ⟨leg.1, (Finset.mem_filter.mp leg.2).1⟩
    evalSubTNK (dumbbellInc m n) (mkDumbbellWithBridge Tbase l r) S O
      ((nonBridgeLegEquiv hNoneO).symm x) =
    collapseLin
      (oneSidedRootLin Tbase (Sum.inl 0) SL hL0' hNoL OL xL)
      (oneSidedRootLin Tbase (Sum.inr 0) SR hR0' hNoR OR xR)
      (∑ t : BNew, outerVec (l t) (r t)) := by
  intro SL SR OL OR hL0' hR0' hNoL hNoR xL xR
  rw [collapseLin_sum_outerVec]
  let Tnew := mkDumbbellWithBridge Tbase l r
  have hSUnion : S = SL ∪ SR := by
    ext e; simp only [SL, SR, Finset.mem_union, Finset.mem_inter, leftLobe, rightLobe,
      Finset.mem_image, Finset.mem_univ, true_and]; cases e <;> simp
  have hDisjS : Disjoint SL SR := Finset.disjoint_left.mpr fun e heL heR => by
    rcases Finset.mem_image.mp (Finset.mem_inter.mp heL).2 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp heR).2 with ⟨_, _, hc⟩; cases hc
  let IntL := (SL.biUnion (dumbbellInc m n)) \ insert none OL
  let IntR := (SR.biUnion (dumbbellInc m n)) \ insert none OR
  let IntAll := (S.biUnion (dumbbellInc m n)) \ O
  have hNoneOL : none ∉ OL := fun h => by simp [OL] at h
  have hNoneOR : none ∉ OR := fun h => by simp [OR] at h
  have hIntL_inl : ∀ leg ∈ IntL, ∃ i : Fin m, leg = some (Sum.inl i) := fun leg hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hBi, hNot⟩
    rcases Finset.mem_biUnion.mp hBi with ⟨e, heSL, hle⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp heSL).2 with ⟨i, _, rfl⟩
    cases leg with
    | none => exact absurd (Finset.mem_insert_self none OL) hNot
    | some a => cases a with | inl i' => exact ⟨i', rfl⟩ | inr _ => by_cases hi : i = 0 <;> simp [dumbbellInc, hi] at hle
  have hIntR_inr : ∀ leg ∈ IntR, ∃ j : Fin n, leg = some (Sum.inr j) := fun leg hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hBi, hNot⟩
    rcases Finset.mem_biUnion.mp hBi with ⟨e, heSR, hle⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp heSR).2 with ⟨j, _, rfl⟩
    cases leg with
    | none => exact absurd (Finset.mem_insert_self none OR) hNot
    | some a => cases a with | inr j' => exact ⟨j', rfl⟩ | inl _ => by_cases hj : j = 0 <;> simp [dumbbellInc, hj] at hle
  have hIntSubL : IntL ⊆ IntAll := fun leg hl => by
    rcases hIntL_inl leg hl with ⟨i, rfl⟩
    rcases Finset.mem_sdiff.mp hl with ⟨hBi, hNot⟩
    rcases Finset.mem_biUnion.mp hBi with ⟨e, heSL, hle⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, (Finset.mem_inter.mp heSL).1, hle⟩,
      fun hO => hNot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hO, rfl⟩))⟩
  have hIntSubR : IntR ⊆ IntAll := fun leg hl => by
    rcases hIntR_inr leg hl with ⟨j, rfl⟩
    rcases Finset.mem_sdiff.mp hl with ⟨hBi, hNot⟩
    rcases Finset.mem_biUnion.mp hBi with ⟨e, heSR, hle⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, (Finset.mem_inter.mp heSR).1, hle⟩,
      fun hO => hNot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hO, rfl⟩))⟩
  have hNoneIntAll : (none : DumbbellLeg m n) ∈ IntAll :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨Sum.inl 0, hL0, by simp [dumbbellInc]⟩, hNoneO⟩
  let eInt : (BNew × LegAssign Dom IntL × LegAssign Dom IntR) ≃
      LegAssign (replaceBridgeDom Dom BNew) IntAll :=
    { toFun := fun ⟨t, wL, wR⟩ leg =>
        match hlv : leg.1 with
        | none => t
        | some (Sum.inl i) => wL ⟨some (Sum.inl i), by
            rcases Finset.mem_sdiff.mp (hlv ▸ leg.2) with ⟨hBi, hNotO⟩
            rcases Finset.mem_biUnion.mp hBi with ⟨e, heS, hle⟩
            have heSL : e ∈ SL := by
              cases e with
              | inl a => exact Finset.mem_inter.mpr ⟨heS, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
              | inr b => by_cases hb : b = 0 <;> simp [dumbbellInc, hb] at hle
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heSL, hle⟩, fun h => by
              rcases Finset.mem_insert.mp h with hc | hOL; cases hc; exact hNotO (Finset.mem_filter.mp hOL).1⟩⟩
        | some (Sum.inr j) => wR ⟨some (Sum.inr j), by
            rcases Finset.mem_sdiff.mp (hlv ▸ leg.2) with ⟨hBi, hNotO⟩
            rcases Finset.mem_biUnion.mp hBi with ⟨e, heS, hle⟩
            have heSR : e ∈ SR := by
              cases e with
              | inr b => exact Finset.mem_inter.mpr ⟨heS, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
              | inl a => by_cases ha : a = 0 <;> simp [dumbbellInc, ha] at hle
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heSR, hle⟩, fun h => by
              rcases Finset.mem_insert.mp h with hc | hOR; cases hc; exact hNotO (Finset.mem_filter.mp hOR).1⟩⟩
      invFun := fun w =>
        (w ⟨none, hNoneIntAll⟩,
         fun leg => match hlv : leg.1 with
           | none => absurd (Finset.mem_insert_self none OL) (hlv ▸ (Finset.mem_sdiff.mp leg.2).2)
           | some a => w ⟨some a, hlv ▸ hIntSubL leg.2⟩,
         fun leg => match hlv : leg.1 with
           | none => absurd (Finset.mem_insert_self none OR) (hlv ▸ (Finset.mem_sdiff.mp leg.2).2)
           | some a => w ⟨some a, hlv ▸ hIntSubR leg.2⟩)
      left_inv := fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext
        (funext fun ⟨lv, hlv⟩ => by rcases hIntL_inl lv hlv with ⟨_, rfl⟩; rfl)
        (funext fun ⟨lv, hlv⟩ => by rcases hIntR_inr lv hlv with ⟨_, rfl⟩; rfl))
      right_inv := fun _ => funext fun ⟨lv, _⟩ => by cases lv with | none => rfl | some a => cases a <;> rfl }
  let eSite : (↥SL ⊕ ↥SR) ≃ ↥S :=
    { toFun := fun s => match s with
        | Sum.inl e => ⟨e.1, (Finset.mem_inter.mp e.2).1⟩
        | Sum.inr e => ⟨e.1, (Finset.mem_inter.mp e.2).1⟩
      invFun := fun e => if h : e.1 ∈ SL then Sum.inl ⟨e.1, h⟩
        else Sum.inr ⟨e.1, (Finset.mem_union.mp (hSUnion ▸ e.2)).resolve_left h⟩
      left_inv := fun s => by
        cases s with
        | inl e => simp [e.2]
        | inr e => simp [Finset.disjoint_right.mp hDisjS e.2]
      right_inv := fun e => by by_cases h : e.1 ∈ SL <;> simp [h] }
  unfold evalSubTNK
  change (∑ w : LegAssign (replaceBridgeDom Dom BNew) IntAll, _) = _
  rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  have hL_eval := evalSubTNK_oneSidedRoot_eq Tbase (Sum.inl 0) (by simp [dumbbellInc]) l Tnew
    (by simp [Tnew, mkDumbbellWithBridge]) SL hL0' hNoL
    (fun e heSL heNe => by
      have heNeR : e ≠ Sum.inr 0 := fun h => by
        rcases Finset.mem_image.mp (Finset.mem_inter.mp heSL).2 with ⟨_, _, hc⟩; rw [h] at hc; cases hc
      simp [Tnew, mkDumbbellWithBridge, heNe, heNeR]) OL hNoneOL t xL
  have hR_eval := evalSubTNK_oneSidedRoot_eq Tbase (Sum.inr 0) (by simp [dumbbellInc]) r Tnew
    (by simp [Tnew, mkDumbbellWithBridge]) SR hR0' hNoR
    (fun e heSR heNe => by
      have heNeL : e ≠ Sum.inl 0 := fun h => by
        rcases Finset.mem_image.mp (Finset.mem_inter.mp heSR).2 with ⟨_, _, hc⟩; rw [h] at hc; cases hc
      simp [Tnew, mkDumbbellWithBridge, heNe, heNeL]) OR hNoneOR t xR
  rw [← hL_eval, ← hR_eval]; dsimp only [evalSubTNK]
  have hNoneIntL : none ∉ IntL := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self none OL)
  have hNoneIntR : none ∉ IntR := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self none OR)
  rw [← Equiv.sum_comp (nonBridgeLegEquiv hNoneIntL).symm,
      ← Equiv.sum_comp (nonBridgeLegEquiv hNoneIntR).symm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun wL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun wR _ => ?_
  rw [← Equiv.prod_comp eSite, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => congrArg (Tnew e.1) (funext fun ⟨lv, hlv⟩ => ?_)
    cases lv with
    | none => simp [hNoneO, Finset.mem_insert_self none OL, eInt]; rfl
    | some a => cases a with
      | inl i =>
        by_cases haO : (some (Sum.inl i) : DumbbellLeg m n) ∈ O
        · have hInOL : (some (Sum.inl i) : DumbbellLeg m n) ∈ insert none OL :=
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haO, rfl⟩)
          simp only [haO, hInOL, ↓reduceDIte, nonBridgeLegEquiv, xL]; rfl
        · have hNotOL : (some (Sum.inl i) : DumbbellLeg m n) ∉ insert none OL := by simp [OL, haO]
          simp [haO, hNotOL, eInt, nonBridgeLegEquiv]; rfl
      | inr _ =>
        dsimp only [eSite, Equiv.coe_fn_mk] at hlv
        rcases Finset.mem_image.mp (Finset.mem_inter.mp e.2).2 with ⟨i, _, hi⟩
        rw [← hi] at hlv; by_cases h0 : i = 0 <;> simp [dumbbellInc, h0] at hlv
  · refine Finset.prod_congr rfl fun e _ => congrArg (Tnew e.1) (funext fun ⟨lv, hlv⟩ => ?_)
    cases lv with
    | none => simp [hNoneO, Finset.mem_insert_self none OR, eInt]; rfl
    | some a => cases a with
      | inr j =>
        by_cases haO : (some (Sum.inr j) : DumbbellLeg m n) ∈ O
        · have hInOR : (some (Sum.inr j) : DumbbellLeg m n) ∈ insert none OR :=
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haO, rfl⟩)
          simp only [haO, hInOR, ↓reduceDIte, nonBridgeLegEquiv, xR]; rfl
        · have hNotOR : (some (Sum.inr j) : DumbbellLeg m n) ∉ insert none OR := by simp [OR, haO]
          simp [haO, hNotOR, eInt, nonBridgeLegEquiv]; rfl
      | inl _ =>
        dsimp only [eSite, Equiv.coe_fn_mk] at hlv
        rcases Finset.mem_image.mp (Finset.mem_inter.mp e.2).2 with ⟨j, _, hj⟩
        rw [← hj] at hlv; by_cases h0 : j = 0 <;> simp [dumbbellInc, h0] at hlv

def leftOnlyPrems {m n : ℕ} [NeZero m] [NeZero n] (P : Finset (Finset (DumbbellSite m n))) :=
  P.filter fun S => Sum.inl (0 : Fin m) ∈ S ∧ Sum.inr (0 : Fin n) ∉ S

def rightOnlyPrems {m n : ℕ} [NeZero m] [NeZero n] (P : Finset (Finset (DumbbellSite m n))) :=
  P.filter fun S => Sum.inl (0 : Fin m) ∉ S ∧ Sum.inr (0 : Fin n) ∈ S

def crossingPrems {m n : ℕ} [NeZero m] [NeZero n] (P : Finset (Finset (DumbbellSite m n))) :=
  P.filter fun S => Sum.inl (0 : Fin m) ∈ S ∧ Sum.inr (0 : Fin n) ∈ S

def hubFreePrems {m n : ℕ} [NeZero m] [NeZero n] (P : Finset (Finset (DumbbellSite m n))) :=
  P.filter fun S => Sum.inl (0 : Fin m) ∉ S ∧ Sum.inr (0 : Fin n) ∉ S

abbrev LeftObsIdx {m n : ℕ} [NeZero m] [NeZero n]
    (P : Finset (Finset (DumbbellSite m n))) (Dom : DumbbellLeg m n → Type) : Type :=
  Σ S : ↥(leftOnlyPrems P), LegAssign Dom (boundaryLegs (dumbbellInc m n) S.1 \ {none})

abbrev RightObsIdx {m n : ℕ} [NeZero m] [NeZero n]
    (P : Finset (Finset (DumbbellSite m n))) (Dom : DumbbellLeg m n → Type) : Type :=
  Σ S : ↥(rightOnlyPrems P), LegAssign Dom (boundaryLegs (dumbbellInc m n) S.1 \ {none})

abbrev CrossObsIdx {m n : ℕ} [NeZero m] [NeZero n]
    (P : Finset (Finset (DumbbellSite m n))) (Dom : DumbbellLeg m n → Type) : Type :=
  Σ S : ↥(crossingPrems P), LegAssign Dom (boundaryLegs (dumbbellInc m n) S.1)

noncomputable def leftObsStack {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e)) :
    (LeftRootDom Dom → K) →ₗ[K] (LeftObsIdx P Dom → K) where
  toFun u idx :=
    have hF := Finset.mem_filter.mp idx.1.2
    oneSidedRootLin Tbase (Sum.inl 0) idx.1.1 hF.2.1
      (fun e heS heNe h => by rcases (dumbbell_none_mem_inc_iff e).mp h with rfl | rfl; exact heNe rfl; exact hF.2.2 heS)
      (boundaryLegs (dumbbellInc m n) idx.1.1 \ {none}) idx.2 u
  map_add' u₁ u₂ := funext fun _ => map_add _ u₁ u₂
  map_smul' c u := funext fun _ => map_smul _ c u

noncomputable def rightObsStack {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e)) :
    (RightRootDom Dom → K) →ₗ[K] (RightObsIdx P Dom → K) where
  toFun v idx :=
    have hF := Finset.mem_filter.mp idx.1.2
    oneSidedRootLin Tbase (Sum.inr 0) idx.1.1 hF.2.2
      (fun e heS heNe h => by rcases (dumbbell_none_mem_inc_iff e).mp h with rfl | rfl; exact hF.2.1 heS; exact heNe rfl)
      (boundaryLegs (dumbbellInc m n) idx.1.1 \ {none}) idx.2 v
  map_add' v₁ v₂ := funext fun _ => map_add _ v₁ v₂
  map_smul' c v := funext fun _ => map_smul _ c v

noncomputable def crossScopeFunc {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (S : Finset (DumbbellSite m n))
    (hL0 : Sum.inl (0 : Fin m) ∈ S) (hR0 : Sum.inr (0 : Fin n) ∈ S)
    (O : Finset (DumbbellLeg m n)) (x : LegAssign Dom O) :
    Matrix (LeftRootDom Dom) (RightRootDom Dom) K →ₗ[K] K :=
  let SL := S ∩ leftLobe m n; let SR := S ∩ rightLobe m n
  let OL := O.filter (fun leg => match leg with | some (Sum.inl _) => true | _ => false)
  let OR := O.filter (fun leg => match leg with | some (Sum.inr _) => true | _ => false)
  collapseLin
    (oneSidedRootLin Tbase (Sum.inl 0) SL
      (Finset.mem_inter.mpr ⟨hL0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩)
      (fun e heS her h => by
        rcases (dumbbell_none_mem_inc_iff e).mp h with rfl | rfl
        · exact her rfl
        · rcases Finset.mem_image.mp (Finset.mem_inter.mp heS).2 with ⟨_, _, hc⟩; cases hc)
      OL (fun leg => x ⟨leg.1, (Finset.mem_filter.mp leg.2).1⟩))
    (oneSidedRootLin Tbase (Sum.inr 0) SR
      (Finset.mem_inter.mpr ⟨hR0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩)
      (fun e heS her h => by
        rcases (dumbbell_none_mem_inc_iff e).mp h with rfl | rfl
        · rcases Finset.mem_image.mp (Finset.mem_inter.mp heS).2 with ⟨_, _, hc⟩; cases hc
        · exact her rfl)
      OR (fun leg => x ⟨leg.1, (Finset.mem_filter.mp leg.2).1⟩))

/-- Pair-difference functional `(f₀, -f₁) ∘ D`. -/
noncomputable def pairDiffCompD {ιL ιR ιA ιB : Type} [Fintype ιL] [Fintype ιR]
    (a₀ a₁ : (ιL → K) →ₗ[K] (ιA → K)) (b₀ b₁ : (ιR → K) →ₗ[K] (ιB → K))
    (f₀ f₁ : Matrix ιL ιR K →ₗ[K] K) :
    Matrix (Fin (Module.finrank K (pullbackSub a₀ a₁)))
           (Fin (Module.finrank K (pullbackSub b₀ b₁))) K →ₗ[K] K where
  toFun W := f₀ (diagTensorLin a₀ a₁ b₀ b₁ W).1 - f₁ (diagTensorLin a₀ a₁ b₀ b₁ W).2
  map_add' W₁ W₂ := by simp only [map_add, Prod.fst_add, Prod.snd_add]; ring
  map_smul' c W := by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- Stacked crossing constraint row `(c_{0,j}, -c_{1,j}) ∘ D`. -/
noncomputable def bridgeCrossRow {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (T₀ T₁ : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (j : CrossObsIdx P Dom) :
    Matrix (Fin (Module.finrank K (pullbackSub (leftObsStack P T₀) (leftObsStack P T₁))))
           (Fin (Module.finrank K (pullbackSub (rightObsStack P T₀) (rightObsStack P T₁)))) K →ₗ[K] K :=
  have hF := Finset.mem_filter.mp j.1.2
  pairDiffCompD (leftObsStack P T₀) (leftObsStack P T₁) (rightObsStack P T₀) (rightObsStack P T₁)
    (crossScopeFunc T₀ j.1.1 hF.2.1 hF.2.2 (boundaryLegs (dumbbellInc m n) j.1.1) j.2)
    (crossScopeFunc T₁ j.1.1 hF.2.1 hF.2.2 (boundaryLegs (dumbbellInc m n) j.1.1) j.2)

/-- Full target gap functional `(z₀, -z₁) ∘ D`. -/
noncomputable def bridgeTargetRow {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (T₀ T₁ : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e)) :
    Matrix (Fin (Module.finrank K (pullbackSub (leftObsStack P T₀) (leftObsStack P T₁))))
           (Fin (Module.finrank K (pullbackSub (rightObsStack P T₀) (rightObsStack P T₁)))) K →ₗ[K] K :=
  pairDiffCompD (leftObsStack P T₀) (leftObsStack P T₁) (rightObsStack P T₀) (rightObsStack P T₁)
    (crossScopeFunc T₀ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) ∅ emptyLegAssign)
    (crossScopeFunc T₁ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) ∅ emptyLegAssign)

/-- Bridge separation predicate on `dumbbellInc m n` at fixed non-hub tensors `(T₀, T₁)`. -/
def BridgeSeparates {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (T₀ T₁ : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (BNew : Type) [Fintype BNew]
    (l₀ l₁ : BNew → LeftRootDom Dom → K) (r₀ r₁ : BNew → RightRootDom Dom → K) : Prop :=
  (∀ S ∈ P,
    evalSubTNK (dumbbellInc m n) (mkDumbbellWithBridge T₀ l₀ r₀) S (boundaryLegs (dumbbellInc m n) S) =
    evalSubTNK (dumbbellInc m n) (mkDumbbellWithBridge T₁ l₁ r₁) S (boundaryLegs (dumbbellInc m n) S)) ∧
  evalFullTNK (dumbbellInc m n) (mkDumbbellWithBridge T₀ l₀ r₀) ∅ ≠
    evalFullTNK (dumbbellInc m n) (mkDumbbellWithBridge T₁ l₁ r₁) ∅

private lemma evalSubTNK_cast_open_eq {E L : Type} [DecidableEq L] {inc : E → Finset L}
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) (S : Finset E) {O₁ O₂ : Finset L} (hO : O₁ = O₂)
    (x : LegAssign Dom O₁) :
    evalSubTNK inc T S O₁ x = evalSubTNK inc T S O₂ (fun leg => x ⟨leg.1, hO ▸ leg.2⟩) := by
  subst hO; rfl

private lemma evalSubTNK_leftOnly_eq_stack {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] {BNew : Type} [Fintype BNew]
    (P : Finset (Finset (DumbbellSite m n)))
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K)
    (S : ↥(leftOnlyPrems P)) (hNoneB : none ∈ boundaryLegs (dumbbellInc m n) S.1)
    (x' : LegAssign (replaceBridgeDom Dom BNew) (boundaryLegs (dumbbellInc m n) S.1)) :
    let O := boundaryLegs (dumbbellInc m n) S.1 \ {none}
    let x : LegAssign Dom O := fun leg => match hlv : leg.1 with
      | none => absurd (Finset.mem_singleton_self none) (hlv ▸ (Finset.mem_sdiff.mp leg.2).2)
      | some a => x' ⟨some a, hlv ▸ (Finset.mem_sdiff.mp leg.2).1⟩
    evalSubTNK (dumbbellInc m n) (mkDumbbellWithBridge Tbase l r) S.1
      (boundaryLegs (dumbbellInc m n) S.1) x' =
    leftObsStack P Tbase (l (x' ⟨none, hNoneB⟩)) ⟨S, x⟩ := by
  intro O x
  have hF := Finset.mem_filter.mp S.2
  have hNo : ∀ e ∈ S.1, e ≠ Sum.inl 0 → none ∉ dumbbellInc m n e := fun e heS heNe h => by
    rcases (dumbbell_none_mem_inc_iff e).mp h with rfl | rfl; exact heNe rfl; exact hF.2.2 heS
  have hEval := evalSubTNK_oneSidedRoot_eq Tbase (Sum.inl 0) (by simp [dumbbellInc]) l
    (mkDumbbellWithBridge Tbase l r) (by simp [mkDumbbellWithBridge]) S.1 hF.2.1 hNo
    (fun e heS heNe => by
      have hneR : e ≠ Sum.inr 0 := fun h => hF.2.2 (h ▸ heS)
      simp [mkDumbbellWithBridge, heNe, hneR])
    O (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self none)) (x' ⟨none, hNoneB⟩) x
  change _ = oneSidedRootLin Tbase (Sum.inl 0) S.1 hF.2.1 hNo O x (l (x' ⟨none, hNoneB⟩))
  rw [← hEval, evalSubTNK_cast_open_eq _ S.1 (Finset.insert_sdiff_self_of_mem hNoneB).symm x']
  congr 1; funext ⟨lv, _⟩; cases lv <;> rfl

private lemma evalSubTNK_rightOnly_eq_stack {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] {BNew : Type} [Fintype BNew]
    (P : Finset (Finset (DumbbellSite m n)))
    (Tbase : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (l : BNew → LeftRootDom Dom → K) (r : BNew → RightRootDom Dom → K)
    (S : ↥(rightOnlyPrems P)) (hNoneB : none ∈ boundaryLegs (dumbbellInc m n) S.1)
    (x' : LegAssign (replaceBridgeDom Dom BNew) (boundaryLegs (dumbbellInc m n) S.1)) :
    let O := boundaryLegs (dumbbellInc m n) S.1 \ {none}
    let x : LegAssign Dom O := fun leg => match hlv : leg.1 with
      | none => absurd (Finset.mem_singleton_self none) (hlv ▸ (Finset.mem_sdiff.mp leg.2).2)
      | some a => x' ⟨some a, hlv ▸ (Finset.mem_sdiff.mp leg.2).1⟩
    evalSubTNK (dumbbellInc m n) (mkDumbbellWithBridge Tbase l r) S.1
      (boundaryLegs (dumbbellInc m n) S.1) x' =
    rightObsStack P Tbase (r (x' ⟨none, hNoneB⟩)) ⟨S, x⟩ := by
  intro O x
  have hF := Finset.mem_filter.mp S.2
  have hNo : ∀ e ∈ S.1, e ≠ Sum.inr 0 → none ∉ dumbbellInc m n e := fun e heS heNe h => by
    rcases (dumbbell_none_mem_inc_iff e).mp h with rfl | rfl; exact hF.2.1 heS; exact heNe rfl
  have hEval := evalSubTNK_oneSidedRoot_eq Tbase (Sum.inr 0) (by simp [dumbbellInc]) r
    (mkDumbbellWithBridge Tbase l r) (by simp [mkDumbbellWithBridge]) S.1 hF.2.2 hNo
    (fun e heS heNe => by
      have hneL : e ≠ Sum.inl 0 := fun h => hF.2.1 (h ▸ heS)
      simp [mkDumbbellWithBridge, heNe, hneL])
    O (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self none)) (x' ⟨none, hNoneB⟩) x
  change _ = oneSidedRootLin Tbase (Sum.inr 0) S.1 hF.2.2 hNo O x (r (x' ⟨none, hNoneB⟩))
  rw [← hEval, evalSubTNK_cast_open_eq _ S.1 (Finset.insert_sdiff_self_of_mem hNoneB).symm x']
  congr 1; funext ⟨lv, _⟩; cases lv <;> rfl

/-- Any separating bridge of arbitrary finite type `BNew` yields a separating matrix `W` in `X ⊗ Y`. -/
private lemma bridge_matrix_of_separates {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (hConn : ∀ S ∈ P, IsFactorConn (dumbbellInc m n) S)
    (T₀ T₁ : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    {BNew : Type} [Fintype BNew]
    {l₀ l₁ : BNew → LeftRootDom Dom → K} {r₀ r₁ : BNew → RightRootDom Dom → K}
    (hSep : BridgeSeparates P T₀ T₁ BNew l₀ l₁ r₀ r₁) :
    ∃ W, (∀ j : CrossObsIdx P Dom, bridgeCrossRow P T₀ T₁ j W = 0) ∧
         bridgeTargetRow P T₀ T₁ W ≠ 0 := by
  let a₀ := leftObsStack P T₀; let a₁ := leftObsStack P T₁
  let b₀ := rightObsStack P T₀; let b₁ := rightObsStack P T₁
  let D := diagTensorLin a₀ a₁ b₀ b₁
  have hLeftPull : ∀ k : BNew, a₀ (l₀ k) = a₁ (l₁ k) := fun k => funext fun ⟨S, x⟩ => by
    have hSP := (Finset.mem_filter.mp S.2).1
    rcases dumbbell_connected_scope_classify (hConn S.1 hSP) with
      ⟨hL, _, _⟩ | ⟨_, _, _, hNoneB⟩ | ⟨hL, _, _, _⟩ | ⟨_, hR, _⟩
    · exact absurd (Finset.mem_filter.mp S.2).2.1 hL
    · let x' : LegAssign (replaceBridgeDom Dom BNew) (boundaryLegs (dumbbellInc m n) S.1) :=
        fun leg => match hlv : leg.1 with
        | none => k
        | some a => x ⟨some a, Finset.mem_sdiff.mpr ⟨hlv ▸ leg.2, by simp⟩⟩
      have hEq := congrFun (hSep.1 S.1 hSP) x'
      rw [evalSubTNK_leftOnly_eq_stack P T₀ l₀ r₀ S hNoneB x',
          evalSubTNK_leftOnly_eq_stack P T₁ l₁ r₁ S hNoneB x'] at hEq
      have hx' : (fun leg : ↥(boundaryLegs (dumbbellInc m n) S.1 \ {none}) =>
          match hlv : leg.1 with
          | none => absurd (Finset.mem_singleton_self none) (hlv ▸ (Finset.mem_sdiff.mp leg.2).2)
          | some a => x' ⟨some a, hlv ▸ (Finset.mem_sdiff.mp leg.2).1⟩) = x :=
        funext fun ⟨lv, hlv⟩ => by
          cases lv with
          | none => exact absurd (Finset.mem_singleton_self none) (Finset.mem_sdiff.mp hlv).2
          | some _ => rfl
      change leftObsStack P T₀ (l₀ k) ⟨S, x⟩ = leftObsStack P T₁ (l₁ k) ⟨S, x⟩
      rw [← hx']; exact hEq
    · exact absurd (Finset.mem_filter.mp S.2).2.1 hL
    · exact absurd hR (Finset.mem_filter.mp S.2).2.2
  have hRightPull : ∀ k : BNew, b₀ (r₀ k) = b₁ (r₁ k) := fun k => funext fun ⟨S, x⟩ => by
    have hSP := (Finset.mem_filter.mp S.2).1
    rcases dumbbell_connected_scope_classify (hConn S.1 hSP) with
      ⟨_, hR, _⟩ | ⟨_, hR, _, _⟩ | ⟨_, _, _, hNoneB⟩ | ⟨hL, _, _⟩
    · exact absurd (Finset.mem_filter.mp S.2).2.2 hR
    · exact absurd (Finset.mem_filter.mp S.2).2.2 hR
    · let x' : LegAssign (replaceBridgeDom Dom BNew) (boundaryLegs (dumbbellInc m n) S.1) :=
        fun leg => match hlv : leg.1 with
        | none => k
        | some a => x ⟨some a, Finset.mem_sdiff.mpr ⟨hlv ▸ leg.2, by simp⟩⟩
      have hEq := congrFun (hSep.1 S.1 hSP) x'
      rw [evalSubTNK_rightOnly_eq_stack P T₀ l₀ r₀ S hNoneB x',
          evalSubTNK_rightOnly_eq_stack P T₁ l₁ r₁ S hNoneB x'] at hEq
      have hx' : (fun leg : ↥(boundaryLegs (dumbbellInc m n) S.1 \ {none}) =>
          match hlv : leg.1 with
          | none => absurd (Finset.mem_singleton_self none) (hlv ▸ (Finset.mem_sdiff.mp leg.2).2)
          | some a => x' ⟨some a, hlv ▸ (Finset.mem_sdiff.mp leg.2).1⟩) = x :=
        funext fun ⟨lv, hlv⟩ => by
          cases lv with
          | none => exact absurd (Finset.mem_singleton_self none) (Finset.mem_sdiff.mp hlv).2
          | some _ => rfl
      change rightObsStack P T₀ (r₀ k) ⟨S, x⟩ = rightObsStack P T₁ (r₁ k) ⟨S, x⟩
      rw [← hx']; exact hEq
    · exact absurd hL (Finset.mem_filter.mp S.2).2.1
  have hHMem : (∑ k : BNew, outerVec (l₀ k) (r₀ k), ∑ k : BNew, outerVec (l₁ k) (r₁ k)) ∈
      LinearMap.range D := by
    have hSum := Submodule.sum_mem (LinearMap.range D) (t := (Finset.univ : Finset BNew)) fun k _ =>
      pair_outerVec_mem_range_diagTensorLin a₀ a₁ b₀ b₁
        ⟨(l₀ k, l₁ k), hLeftPull k⟩ ⟨(r₀ k, r₁ k), hRightPull k⟩
    have hPairEq : (∑ k : BNew, (outerVec (l₀ k) (r₀ k), outerVec (l₁ k) (r₁ k))) =
        (∑ k : BNew, outerVec (l₀ k) (r₀ k), ∑ k : BNew, outerVec (l₁ k) (r₁ k)) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    rwa [hPairEq] at hSum
  rcases hHMem with ⟨W, hDW⟩
  refine ⟨W, fun j => ?_, ?_⟩
  · change crossScopeFunc T₀ j.1.1 _ _ _ j.2 (D W).1 - crossScopeFunc T₁ j.1.1 _ _ _ j.2 (D W).2 = 0
    rw [hDW]
    have hF := Finset.mem_filter.mp j.1.2
    have hNoneO : none ∉ boundaryLegs (dumbbellInc m n) j.1.1 := by
      rcases dumbbell_connected_scope_classify (hConn j.1.1 hF.1) with
        ⟨hL, _, _⟩ | ⟨_, hR, _, _⟩ | ⟨hL, _, _, _⟩ | ⟨_, _, hNone⟩
      · exact absurd hF.2.1 hL
      · exact absurd hF.2.2 hR
      · exact absurd hF.2.1 hL
      · exact hNone
    have hEq := congrFun (hSep.1 j.1.1 hF.1) ((nonBridgeLegEquiv hNoneO).symm j.2)
    rw [evalSubTNK_crossing_collapse T₀ l₀ r₀ j.1.1 hF.2.1 hF.2.2 _ hNoneO j.2,
        evalSubTNK_crossing_collapse T₁ l₁ r₁ j.1.1 hF.2.1 hF.2.2 _ hNoneO j.2] at hEq
    exact sub_eq_zero.mpr hEq
  · change crossScopeFunc T₀ Finset.univ _ _ ∅ emptyLegAssign (D W).1 -
           crossScopeFunc T₁ Finset.univ _ _ ∅ emptyLegAssign (D W).2 ≠ 0
    rw [hDW]
    intro hZero; apply hSep.2; funext y
    have hNoneE : (none : DumbbellLeg m n) ∉ (∅ : Finset (DumbbellLeg m n)) := by simp
    have hy : y = (nonBridgeLegEquiv hNoneE).symm emptyLegAssign :=
      funext fun leg => False.elim (Finset.notMem_empty leg.1 leg.2)
    rw [hy]; unfold evalFullTNK
    rw [evalSubTNK_crossing_collapse T₀ l₀ r₀ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) ∅ hNoneE emptyLegAssign,
        evalSubTNK_crossing_collapse T₁ l₁ r₁ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) ∅ hNoneE emptyLegAssign]
    exact sub_eq_zero.mp hZero

/-- Realize any separating matrix `W` in `X ⊗ Y` as an explicit bridge of width `min (finrank X) (finrank Y)`. -/
private lemma bridge_realize_of_sep_matrix {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (hConn : ∀ S ∈ P, IsFactorConn (dumbbellInc m n) S)
    (T₀ T₁ : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (hFree : ∀ S ∈ hubFreePrems P,
      evalSubTNK (dumbbellInc m n) T₀ S (boundaryLegs (dumbbellInc m n) S) =
      evalSubTNK (dumbbellInc m n) T₁ S (boundaryLegs (dumbbellInc m n) S))
    {W : Matrix (Fin (Module.finrank K (pullbackSub (leftObsStack P T₀) (leftObsStack P T₁))))
                (Fin (Module.finrank K (pullbackSub (rightObsStack P T₀) (rightObsStack P T₁)))) K}
    (hKill : ∀ j : CrossObsIdx P Dom, bridgeCrossRow P T₀ T₁ j W = 0)
    (hNz : bridgeTargetRow P T₀ T₁ W ≠ 0) :
    let t := min (Module.finrank K (pullbackSub (leftObsStack P T₀) (leftObsStack P T₁)))
                 (Module.finrank K (pullbackSub (rightObsStack P T₀) (rightObsStack P T₁)))
    1 ≤ t ∧ ∃ (l₀ l₁ : Fin t → LeftRootDom Dom → K) (r₀ r₁ : Fin t → RightRootDom Dom → K),
      BridgeSeparates P T₀ T₁ (Fin t) l₀ l₁ r₀ r₁ := by
  let a₀ := leftObsStack P T₀; let a₁ := leftObsStack P T₁
  let b₀ := rightObsStack P T₀; let b₁ := rightObsStack P T₁
  let dX := Module.finrank K (pullbackSub a₀ a₁)
  let dY := Module.finrank K (pullbackSub b₀ b₁)
  let t := min dX dY
  have htPos : 1 ≤ t := by
    by_contra ht0
    have hZeroMin : t = 0 := by omega
    have hW0 : W = 0 := by
      ext p q
      rcases min_cases dX dY with ⟨hMin, _⟩ | ⟨hMin, _⟩
      · exact Fin.elim0 (Fin.cast (hMin.symm.trans hZeroMin) p)
      · exact Fin.elim0 (Fin.cast (hMin.symm.trans hZeroMin) q)
    apply hNz; rw [hW0]; simp
  rcases diagTensorLin_rankDecomp_min a₀ a₁ b₀ b₁ W with ⟨x, y, hDecomp⟩
  let l₀ : Fin t → LeftRootDom Dom → K := fun k => (x k).1.1
  let l₁ : Fin t → LeftRootDom Dom → K := fun k => (x k).1.2
  let r₀ : Fin t → RightRootDom Dom → K := fun k => (y k).1.1
  let r₁ : Fin t → RightRootDom Dom → K := fun k => (y k).1.2
  refine ⟨htPos, l₀, l₁, r₀, r₁, ?_, ?_⟩
  · intro S hSP
    rcases dumbbell_connected_scope_classify (hConn S hSP) with
      ⟨hL, hR, hNoneB⟩ | ⟨hL, hR, _, hNoneB⟩ | ⟨hL, hR, _, hNoneB⟩ | ⟨hL, hR, hNoneB⟩
    · funext x'
      rw [evalSubTNK_hubFree_bridgeIndep T₀ l₀ r₀ S hL hR _ hNoneB x',
          evalSubTNK_hubFree_bridgeIndep T₁ l₁ r₁ S hL hR _ hNoneB x']
      exact congrFun (hFree S (Finset.mem_filter.mpr ⟨hSP, hL, hR⟩)) _
    · funext x'
      let S' : ↥(leftOnlyPrems P) := ⟨S, Finset.mem_filter.mpr ⟨hSP, hL, hR⟩⟩
      rw [evalSubTNK_leftOnly_eq_stack P T₀ l₀ r₀ S' hNoneB x',
          evalSubTNK_leftOnly_eq_stack P T₁ l₁ r₁ S' hNoneB x']
      exact congrFun (x (x' ⟨none, hNoneB⟩)).2 _
    · funext x'
      let S' : ↥(rightOnlyPrems P) := ⟨S, Finset.mem_filter.mpr ⟨hSP, hL, hR⟩⟩
      rw [evalSubTNK_rightOnly_eq_stack P T₀ l₀ r₀ S' hNoneB x',
          evalSubTNK_rightOnly_eq_stack P T₁ l₁ r₁ S' hNoneB x']
      exact congrFun (y (x' ⟨none, hNoneB⟩)).2 _
    · funext x'
      let xDom := nonBridgeLegEquiv hNoneB x'
      have hx' : x' = (nonBridgeLegEquiv hNoneB).symm xDom := by simp [xDom]
      rw [hx', evalSubTNK_crossing_collapse T₀ l₀ r₀ S hL hR _ hNoneB xDom,
          evalSubTNK_crossing_collapse T₁ l₁ r₁ S hL hR _ hNoneB xDom]
      let S' : ↥(crossingPrems P) := ⟨S, Finset.mem_filter.mpr ⟨hSP, hL, hR⟩⟩
      have hK : crossScopeFunc T₀ S hL hR (boundaryLegs (dumbbellInc m n) S) xDom
            (diagTensorLin a₀ a₁ b₀ b₁ W).1 -
          crossScopeFunc T₁ S hL hR (boundaryLegs (dumbbellInc m n) S) xDom
            (diagTensorLin a₀ a₁ b₀ b₁ W).2 = 0 := hKill ⟨S', xDom⟩
      rw [hDecomp] at hK; exact sub_eq_zero.mp hK
  · intro hFullEq
    have hNoneE : (none : DumbbellLeg m n) ∉ (∅ : Finset (DumbbellLeg m n)) := by simp
    have hAt := congrFun hFullEq ((nonBridgeLegEquiv hNoneE).symm emptyLegAssign)
    unfold evalFullTNK at hAt
    rw [evalSubTNK_crossing_collapse T₀ l₀ r₀ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) ∅ hNoneE emptyLegAssign,
        evalSubTNK_crossing_collapse T₁ l₁ r₁ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) ∅ hNoneE emptyLegAssign] at hAt
    apply hNz
    change crossScopeFunc T₀ Finset.univ _ _ ∅ emptyLegAssign (diagTensorLin a₀ a₁ b₀ b₁ W).1 -
           crossScopeFunc T₁ Finset.univ _ _ ∅ emptyLegAssign (diagTensorLin a₀ a₁ b₀ b₁ W).2 = 0
    rw [hDecomp]; exact sub_eq_zero.mpr hAt

/-- **HEADLINE THEOREM 1B (`bridge_separates_iff_not_rowSpan`, `17c-dumbbell-bridge.md`):**
At fixed non-hub tensors `(T₀, T₁)` matching all hub-free premises of a connected family `P`
on `dumbbellInc m n`, a separating bridge of width `t ≥ 1` exists **if and only if**
`bridgeTargetRow P T₀ T₁ ∉ Submodule.span K (Set.range (bridgeCrossRow P T₀ T₁))`. -/
theorem bridge_separates_iff_not_rowSpan {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (hConn : ∀ S ∈ P, IsFactorConn (dumbbellInc m n) S)
    (T₀ T₁ : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (hFree : ∀ S ∈ hubFreePrems P,
      evalSubTNK (dumbbellInc m n) T₀ S (boundaryLegs (dumbbellInc m n) S) =
      evalSubTNK (dumbbellInc m n) T₁ S (boundaryLegs (dumbbellInc m n) S)) :
    (∃ (t : ℕ) (_ : 1 ≤ t) (l₀ l₁ : Fin t → LeftRootDom Dom → K)
        (r₀ r₁ : Fin t → RightRootDom Dom → K),
      BridgeSeparates P T₀ T₁ (Fin t) l₀ l₁ r₀ r₁) ↔
    bridgeTargetRow P T₀ T₁ ∉ Submodule.span K (Set.range (bridgeCrossRow P T₀ T₁)) := by
  rw [not_mem_rowSpan_matrix_iff]
  constructor
  · rintro ⟨_, _, _, _, _, _, hSep⟩; exact bridge_matrix_of_separates P hConn T₀ T₁ hSep
  · rintro ⟨W, hKill, hNz⟩
    rcases bridge_realize_of_sep_matrix P hConn T₀ T₁ hFree hKill hNz with ⟨ht, l₀, l₁, r₀, r₁, hSep⟩
    exact ⟨_, ht, l₀, l₁, r₀, r₁, hSep⟩

/-- **HEADLINE THEOREM 1C (`bridge_width_le_min_pullback_dim`, `17c-dumbbell-bridge.md`):**
Whenever a separating bridge exists of ANY finite bridge type `BNew`, one exists with width `t`
satisfying `1 ≤ t ≤ max 1 (min (finrank K X) (finrank K Y))`. -/
theorem bridge_width_le_min_pullback_dim {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : DumbbellLeg m n → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (P : Finset (Finset (DumbbellSite m n)))
    (hConn : ∀ S ∈ P, IsFactorConn (dumbbellInc m n) S)
    (T₀ T₁ : ∀ e : DumbbellSite m n, HNTensorK K Dom (dumbbellInc m n e))
    (hFree : ∀ S ∈ hubFreePrems P,
      evalSubTNK (dumbbellInc m n) T₀ S (boundaryLegs (dumbbellInc m n) S) =
      evalSubTNK (dumbbellInc m n) T₁ S (boundaryLegs (dumbbellInc m n) S))
    {BNew : Type} [Fintype BNew]
    {l₀ l₁ : BNew → LeftRootDom Dom → K} {r₀ r₁ : BNew → RightRootDom Dom → K}
    (hSep : BridgeSeparates P T₀ T₁ BNew l₀ l₁ r₀ r₁) :
    ∃ (t : ℕ), 1 ≤ t ∧
      t ≤ max 1 (min (Module.finrank K (pullbackSub (leftObsStack P T₀) (leftObsStack P T₁)))
                     (Module.finrank K (pullbackSub (rightObsStack P T₀) (rightObsStack P T₁)))) ∧
      ∃ (l'₀ l'₁ : Fin t → LeftRootDom Dom → K) (r'₀ r'₁ : Fin t → RightRootDom Dom → K),
        BridgeSeparates P T₀ T₁ (Fin t) l'₀ l'₁ r'₀ r'₁ := by
  rcases bridge_matrix_of_separates P hConn T₀ T₁ hSep with ⟨W, hKill, hNz⟩
  rcases bridge_realize_of_sep_matrix P hConn T₀ T₁ hFree hKill hNz with ⟨ht, l'₀, l'₁, r'₀, r'₁, hSep'⟩
  exact ⟨_, ht, le_max_right 1 _, l'₀, l'₁, r'₀, r'₁, hSep'⟩

end DumbbellBridgeElimination

/-! ==========================================================================
## Part 2 — Universal Degree-2 Primal-Dual Compression & `Θ(3,3,2)` Cutoff
========================================================================== -/

section Singular332Compression

variable {K : Type} [Field K]

/-- Primal inclusion `P` and dual retraction `Q` for any subspace `W ≤ (α → K)` of dimension
`≤ B` (`1 ≤ B`), padding zero supports to dimension `1` so `1 ≤ d ≤ B`. -/
lemma exists_primal_dual_retraction {α : Type} [Fintype α] [DecidableEq α]
    (W : Submodule K (α → K)) {B : ℕ} (hW : Module.finrank K W ≤ B) (hB : 1 ≤ B) :
    ∃ (d : ℕ), 1 ≤ d ∧ d ≤ B ∧
      ∃ (P : Matrix α (Fin d) K) (Q : Matrix (Fin d) α K),
        ∀ v ∈ W, P.mulVec (Q.mulVec v) = v := by
  by_cases h0 : Module.finrank K W = 0
  · refine ⟨1, le_refl 1, hB, 0, 0, fun v hv => ?_⟩
    let bW := Module.finBasis K W
    have hv0 : (⟨v, hv⟩ : W) = 0 := (bW.sum_repr ⟨v, hv⟩).symm.trans
      (Finset.sum_eq_zero fun k _ => Fin.elim0 (Fin.cast h0 k))
    have hvEq : v = 0 := congrArg Subtype.val hv0
    simp [hvEq]
  · let d := Module.finrank K W
    let bW : Module.Basis (Fin d) K W := Module.finBasis K W
    rcases Submodule.exists_isCompl W with ⟨W', hCompl⟩
    let π : (α → K) →ₗ[K] W := Submodule.projectionOnto W W' hCompl
    let πCoord : (α → K) →ₗ[K] (Fin d → K) :=
      { toFun := fun v k => bW.repr (π v) k
        map_add' := fun _ _ => funext fun _ => by simp [map_add]
        map_smul' := fun _ _ => funext fun _ => by simp [map_smul] }
    let P : Matrix α (Fin d) K := fun a k => (bW k).1 a
    let Q : Matrix (Fin d) α K := fun k a => πCoord (Pi.single a 1) k
    refine ⟨d, Nat.pos_of_ne_zero h0, hW, P, Q, fun v hv => ?_⟩
    have hQv : Q.mulVec v = πCoord v := funext fun k => by
      simp only [Matrix.mulVec, dotProduct, Q]
      have hLin := congrFun (linearMap_apply_eq_sum_single πCoord v) k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hLin
      rw [hLin]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hQv]; funext a
    simp only [Matrix.mulVec, dotProduct, P, πCoord, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.projectionOnto_apply_left hCompl ⟨v, hv⟩]
    have hsr := congrFun (congrArg Subtype.val (bW.sum_repr ⟨v, hv⟩)) a
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hsr
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hsr

def replaceLegDom {L : Type} [DecidableEq L] (Dom : L → Type) (l₀ : L) (D' : Type) (l : L) : Type :=
  if l = l₀ then D' else Dom l

instance instFintypeReplaceLegDom {L : Type} [DecidableEq L] (Dom : L → Type)
    [∀ l, Fintype (Dom l)] (l₀ : L) (D' : Type) [Fintype D'] :
    ∀ l : L, Fintype (replaceLegDom Dom l₀ D' l) := fun l => by
  unfold replaceLegDom; split_ifs <;> infer_instance

instance instDecEqReplaceLegDom {L : Type} [DecidableEq L] (Dom : L → Type)
    [∀ l, DecidableEq (Dom l)] (l₀ : L) (D' : Type) [DecidableEq D'] :
    ∀ l : L, DecidableEq (replaceLegDom Dom l₀ D' l) := fun l => by
  unfold replaceLegDom; split_ifs <;> infer_instance

def replaceLegAt {L : Type} [DecidableEq L] {Dom : L → Type} {l₀ : L} {D' : Type} :
    replaceLegDom Dom l₀ D' l₀ ≃ D' := Equiv.cast (by simp [replaceLegDom])

def replaceLegNe {L : Type} [DecidableEq L] {Dom : L → Type} {l₀ : L} {D' : Type}
    {l : L} (h : l ≠ l₀) : replaceLegDom Dom l₀ D' l ≃ Dom l :=
  Equiv.cast (by simp [replaceLegDom, h])

def updateLeg {L : Type} [DecidableEq L] {Dom : L → Type} {S : Finset L}
    (y : LegAssign Dom S) (l₀ : L) (v : Dom l₀) : LegAssign Dom S :=
  fun leg => if h : leg.1 = l₀ then h ▸ v else y leg

def setOldLeg {L : Type} [DecidableEq L] {Dom : L → Type} {l₀ : L} {D' : Type} {S : Finset L}
    (x' : LegAssign (replaceLegDom Dom l₀ D') S) (v : Dom l₀) : LegAssign Dom S :=
  fun leg => if h : leg.1 = l₀ then h ▸ v else replaceLegNe h (x' leg)

def legAssignNeEquiv {L : Type} [DecidableEq L] {Dom : L → Type} {l₀ : L} {D' : Type}
    {S : Finset L} (hNot : l₀ ∉ S) : LegAssign (replaceLegDom Dom l₀ D') S ≃ LegAssign Dom S where
  toFun x' leg := replaceLegNe (fun (h : leg.1 = l₀) => hNot (h ▸ leg.2)) (x' leg)
  invFun x leg := (replaceLegNe (fun (h : leg.1 = l₀) => hNot (h ▸ leg.2))).symm (x leg)
  left_inv x' := funext fun leg => (replaceLegNe _).symm_apply_apply (x' leg)
  right_inv x := funext fun leg => (replaceLegNe _).apply_symm_apply (x leg)

/-- One-edge primal-dual compressed tensor network on a degree-2 edge `l₀` between `e₁ ≠ e₂`. -/
def compressTensor {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)] {l₀ : L} {D' : Type}
    (e₁ e₂ : E) (hInc : ∀ e : E, l₀ ∈ inc e ↔ e = e₁ ∨ e = e₂)
    (P : Matrix (Dom l₀) D' K) (Q : Matrix D' (Dom l₀) K)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    ∀ e : E, HNTensorK K (replaceLegDom Dom l₀ D') (inc e) := fun e x' =>
  if h1 : e = e₁ then
    ∑ v : Dom l₀, Q (replaceLegAt (x' ⟨l₀, (hInc e).mpr (Or.inl h1)⟩)) v * T e (setOldLeg x' v)
  else if h2 : e = e₂ then
    ∑ v : Dom l₀, P v (replaceLegAt (x' ⟨l₀, (hInc e).mpr (Or.inr h2)⟩)) * T e (setOldLeg x' v)
  else
    T e (fun leg => replaceLegNe (fun hl => by
      rcases (hInc e).mp (hl ▸ leg.2) with rfl | rfl; exact h1 rfl; exact h2 rfl) (x' leg))

private lemma evalSubTNK_compress_neither {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)] {l₀ : L} {D' : Type} [Fintype D']
    (e₁ e₂ : E) (hInc : ∀ e : E, l₀ ∈ inc e ↔ e = e₁ ∨ e = e₂)
    (P : Matrix (Dom l₀) D' K) (Q : Matrix D' (Dom l₀) K)
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (h1 : e₁ ∉ A) (h2 : e₂ ∉ A) (O : Finset L) (hNotO : l₀ ∉ O)
    (x' : LegAssign (replaceLegDom Dom l₀ D') O) :
    evalSubTNK inc (compressTensor e₁ e₂ hInc P Q T) A O x' =
      evalSubTNK inc T A O (legAssignNeEquiv hNotO x') := by
  have hNotInt : l₀ ∉ (A.biUnion inc) \ O := fun h => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1 with ⟨e, heA, hle⟩
    rcases (hInc e).mp hle with rfl | rfl; exact h1 heA; exact h2 heA
  unfold evalSubTNK
  rw [← Equiv.sum_comp (legAssignNeEquiv hNotInt).symm]
  refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun e _ => ?_
  have he1 : e.1 ≠ e₁ := fun h => h1 (h ▸ e.2)
  have he2 : e.1 ≠ e₂ := fun h => h2 (h ▸ e.2)
  simp only [compressTensor, he1, he2, ↓reduceDIte]
  congr 1; funext leg; by_cases hO : leg.1 ∈ O <;> simp [hO, legAssignNeEquiv]

/-- Unified single-endpoint contraction lemma (handles both `e₁ ∈ A, e₂ ∉ A` and `e₁ ∉ A, e₂ ∈ A`). -/
private lemma evalSubTNK_compress_single {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)] {l₀ : L} {D' : Type} [Fintype D']
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (T' : ∀ e : E, HNTensorK K (replaceLegDom Dom l₀ D') (inc e))
    (A : Finset E) (e₀ : E) (he₀ : e₀ ∈ A) (hl₀e₀ : l₀ ∈ inc e₀)
    (hNoOther : ∀ e ∈ A, e ≠ e₀ → l₀ ∉ inc e)
    (M : Matrix D' (Dom l₀) K)
    (hTe₀ : ∀ y', T' e₀ y' = ∑ v : Dom l₀, M (replaceLegAt (y' ⟨l₀, hl₀e₀⟩)) v * T e₀ (setOldLeg y' v))
    (hTOther : ∀ e (heA : e ∈ A) (hne : e ≠ e₀) y',
      T' e y' = T e (fun leg => replaceLegNe (fun (hl : leg.1 = l₀) => hNoOther e heA hne (hl ▸ leg.2)) (y' leg)))
    (O : Finset L) (hl₀O : l₀ ∈ O) (x' : LegAssign (replaceLegDom Dom l₀ D') O) :
    evalSubTNK inc T' A O x' =
      ∑ v : Dom l₀, M (replaceLegAt (x' ⟨l₀, hl₀O⟩)) v * evalSubTNK inc T A O (setOldLeg x' v) := by
  have hNotInt : l₀ ∉ (A.biUnion inc) \ O := fun h => (Finset.mem_sdiff.mp h).2 hl₀O
  let eA : ↥A ≃ Option ↥(A.erase e₀) :=
    { toFun := fun e => if h : e.1 = e₀ then none else some ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
      invFun := fun o => match o with | none => ⟨e₀, he₀⟩ | some e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
      left_inv := fun e => by by_cases h : e.1 = e₀; exact (by simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm); simp only [h, ↓reduceDIte]
      right_inv := fun o => by cases o with | none => simp | some e => simp [(Finset.mem_erase.mp e.2).1] }
  unfold evalSubTNK
  rw [← Equiv.sum_comp (legAssignNeEquiv hNotInt).symm]
  trans (∑ w : LegAssign Dom ((A.biUnion inc) \ O),
    ∑ v : Dom l₀, M (replaceLegAt (x' ⟨l₀, hl₀O⟩)) v *
      ∏ e : ↥A, T e.1 (fun leg =>
        if h : leg.1 ∈ O then setOldLeg x' v ⟨leg.1, h⟩
        else w ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩))
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.prod_comp eA.symm, Fintype.prod_option]
    dsimp only [eA, Equiv.coe_fn_symm_mk]
    rw [hTe₀]; simp only [hl₀O, ↓reduceDIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_assoc]; congr 1
    rw [← Equiv.prod_comp eA.symm, Fintype.prod_option]
    dsimp only [eA, Equiv.coe_fn_symm_mk]; congr 1
    · congr 1; funext leg
      by_cases hO : leg.1 ∈ O
      · by_cases hl : leg.1 = l₀
        · subst hl; simp [hO, setOldLeg]
        · simp [hO, hl, setOldLeg]
      · have hl : leg.1 ≠ l₀ := fun h => hO (h ▸ hl₀O)
        simp [hO, hl, setOldLeg, legAssignNeEquiv]
    · refine Finset.prod_congr rfl fun e _ => ?_
      have hne := (Finset.mem_erase.mp e.2).1; have heA := (Finset.mem_erase.mp e.2).2
      rw [hTOther e.1 heA hne]; congr 1; funext leg
      have hl : leg.1 ≠ l₀ := fun h => hNoOther e.1 heA hne (h ▸ leg.2)
      by_cases hO : leg.1 ∈ O
      · simp [hO, hl, setOldLeg]
      · simp [hO, legAssignNeEquiv]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

private lemma evalSubTNK_compress_both {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)] {l₀ : L} {D' : Type} [Fintype D']
    (e₁ e₂ : E) (hNe : e₁ ≠ e₂) (hInc : ∀ e : E, l₀ ∈ inc e ↔ e = e₁ ∨ e = e₂)
    (P : Matrix (Dom l₀) D' K) (Q : Matrix D' (Dom l₀) K)
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (hRetract : ∀ y : LegAssign Dom (inc e₁),
      P.mulVec (Q.mulVec (fun v => T e₁ (updateLeg y l₀ v))) =
        fun v => T e₁ (updateLeg y l₀ v))
    (A : Finset E) (h1 : e₁ ∈ A) (h2 : e₂ ∈ A) (O : Finset L) (hNotO : l₀ ∉ O)
    (x' : LegAssign (replaceLegDom Dom l₀ D') O) :
    evalSubTNK inc (compressTensor e₁ e₂ hInc P Q T) A O x' =
      evalSubTNK inc T A O (legAssignNeEquiv hNotO x') := by
  let IntA := (A.biUnion inc) \ O
  have hl₀Int : l₀ ∈ IntA :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₁, h1, (hInc e₁).mpr (Or.inl rfl)⟩, hNotO⟩
  let IntR := IntA.erase l₀
  let eIntNew : (D' × LegAssign Dom IntR) ≃ LegAssign (replaceLegDom Dom l₀ D') IntA :=
    { toFun := fun ⟨k, w⟩ leg =>
        if h : leg.1 = l₀ then h ▸ replaceLegAt.symm k
        else (replaceLegNe h).symm (w ⟨leg.1, Finset.mem_erase.mpr ⟨h, leg.2⟩⟩)
      invFun := fun w' => (replaceLegAt (w' ⟨l₀, hl₀Int⟩),
        fun leg => replaceLegNe (Finset.mem_erase.mp leg.2).1 (w' ⟨leg.1, (Finset.mem_erase.mp leg.2).2⟩))
      left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun leg => by simp [(Finset.mem_erase.mp leg.2).1])
      right_inv := fun _ => funext fun ⟨lv, _⟩ => by by_cases h : lv = l₀; subst h; simp; simp [h] }
  let eIntOld : (Dom l₀ × LegAssign Dom IntR) ≃ LegAssign Dom IntA :=
    { toFun := fun ⟨v, w⟩ leg => if h : leg.1 = l₀ then h ▸ v else w ⟨leg.1, Finset.mem_erase.mpr ⟨h, leg.2⟩⟩
      invFun := fun w => (w ⟨l₀, hl₀Int⟩, fun leg => w ⟨leg.1, (Finset.mem_erase.mp leg.2).2⟩)
      left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun leg => by simp [(Finset.mem_erase.mp leg.2).1])
      right_inv := fun _ => funext fun ⟨lv, _⟩ => by by_cases h : lv = l₀; subst h; simp; simp [h] }
  let A' := (A.erase e₁).erase e₂
  have h2' : e₂ ∈ A.erase e₁ := Finset.mem_erase.mpr ⟨hNe.symm, h2⟩
  let eA1 : ↥A ≃ Option ↥(A.erase e₁) :=
    { toFun := fun e => if h : e.1 = e₁ then none else some ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
      invFun := fun o => match o with | none => ⟨e₁, h1⟩ | some e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
      left_inv := fun e => by by_cases h : e.1 = e₁; exact (by simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm); simp only [h, ↓reduceDIte]
      right_inv := fun o => by cases o with | none => simp | some e => simp [(Finset.mem_erase.mp e.2).1] }
  let eA2 : ↥(A.erase e₁) ≃ Option ↥A' :=
    { toFun := fun e => if h : e.1 = e₂ then none else some ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
      invFun := fun o => match o with | none => ⟨e₂, h2'⟩ | some e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
      left_inv := fun e => by by_cases h : e.1 = e₂; exact (by simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm); simp only [h, ↓reduceDIte]
      right_inv := fun o => by cases o with | none => simp | some e => simp [(Finset.mem_erase.mp e.2).1] }
  unfold evalSubTNK
  change (∑ w' : LegAssign (replaceLegDom Dom l₀ D') IntA, _) = ∑ w : LegAssign Dom IntA, _
  rw [← Equiv.sum_comp eIntNew, ← Equiv.sum_comp eIntOld,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun wR _ => ?_
  let base1 : Dom l₀ → LegAssign Dom (inc e₁) := fun v leg =>
    if h : leg.1 ∈ O then legAssignNeEquiv hNotO x' ⟨leg.1, h⟩
    else eIntOld (v, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₁, h1, leg.2⟩, h⟩⟩
  let base2 : Dom l₀ → LegAssign Dom (inc e₂) := fun v leg =>
    if h : leg.1 ∈ O then legAssignNeEquiv hNotO x' ⟨leg.1, h⟩
    else eIntOld (v, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₂, h2, leg.2⟩, h⟩⟩
  let restProd : K := ∏ e : ↥A', T e.1 fun leg =>
    if h : leg.1 ∈ O then legAssignNeEquiv hNotO x' ⟨leg.1, h⟩
    else wR ⟨leg.1, Finset.mem_erase.mpr ⟨fun hl => by
      rcases (hInc e.1).mp (hl ▸ leg.2) with h1' | h2'
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1 h1'
      · exact (Finset.mem_erase.mp e.2).1 h2',
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2, leg.2⟩, h⟩⟩⟩
  have hLHS : ∀ k : D',
      (∏ e : ↥A, compressTensor e₁ e₂ hInc P Q T e.1 (fun leg =>
        if h : leg.1 ∈ O then x' ⟨leg.1, h⟩
        else eIntNew (k, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)) =
      (∑ v₁ : Dom l₀, Q k v₁ * T e₁ (base1 v₁)) * ((∑ v₂ : Dom l₀, P v₂ k * T e₂ (base2 v₂)) * restProd) := fun k => by
    rw [← Equiv.prod_comp eA1.symm, Fintype.prod_option, ← Equiv.prod_comp eA2.symm, Fintype.prod_option]
    dsimp only [eA1, eA2, Equiv.coe_fn_symm_mk]
    congr 1
    · simp only [compressTensor, ↓reduceDIte, hNotO, eIntNew, Equiv.coe_fn_mk]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      congr 1
      · congr 1; simp
      · congr 1; funext ⟨lv, _⟩
        by_cases hO : lv ∈ O
        · have hl : lv ≠ l₀ := fun h => hNotO (h ▸ hO)
          simp [hO, hl, setOldLeg, legAssignNeEquiv, base1]
        · by_cases hl : lv = l₀
          · subst hl; simp [hO, setOldLeg, base1, eIntOld]
          · simp [hO, hl, setOldLeg, base1, eIntOld]
    · congr 1
      · simp only [compressTensor, hNe.symm, ↓reduceDIte, hNotO, eIntNew, Equiv.coe_fn_mk]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        congr 1
        · congr 1; simp
        · congr 1; funext ⟨lv, _⟩
          by_cases hO : lv ∈ O
          · have hl : lv ≠ l₀ := fun h => hNotO (h ▸ hO)
            simp [hO, hl, setOldLeg, legAssignNeEquiv, base2]
          · by_cases hl : lv = l₀
            · subst hl; simp [hO, setOldLeg, base2, eIntOld]
            · simp [hO, hl, setOldLeg, base2, eIntOld]
      · refine Finset.prod_congr rfl fun e _ => ?_
        have he2 := (Finset.mem_erase.mp e.2).1
        have he1 := (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1
        simp only [compressTensor, he1, he2, ↓reduceDIte]; congr 1; funext leg
        have hl : leg.1 ≠ l₀ := fun h => by
          rcases (hInc e.1).mp (h ▸ leg.2) with h1' | h2'
          · exact he1 h1'
          · exact he2 h2'
        by_cases hO : leg.1 ∈ O <;> simp [hO, hl, legAssignNeEquiv, eIntNew]
  have hRHS : ∀ v : Dom l₀,
      (∏ e : ↥A, T e.1 (fun leg =>
        if h : leg.1 ∈ O then legAssignNeEquiv hNotO x' ⟨leg.1, h⟩
        else eIntOld (v, wR) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)) =
      T e₁ (base1 v) * (T e₂ (base2 v) * restProd) := fun v => by
    rw [← Equiv.prod_comp eA1.symm, Fintype.prod_option, ← Equiv.prod_comp eA2.symm, Fintype.prod_option]
    dsimp only [eA1, eA2, Equiv.coe_fn_symm_mk]; congr 1; congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    congr 1; funext leg
    have he2 := (Finset.mem_erase.mp e.2).1
    have he1 := (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1
    have hl : leg.1 ≠ l₀ := fun h => by
      rcases (hInc e.1).mp (h ▸ leg.2) with h1' | h2'
      · exact he1 h1'
      · exact he2 h2'
    by_cases hO : leg.1 ∈ O <;> simp [hO, hl, eIntOld]
  simp_rw [hLHS, hRHS]
  have hBaseUpd : ∀ v₀ v : Dom l₀, base1 v = updateLeg (base1 v₀) l₀ v := fun v₀ v => funext fun ⟨lv, _⟩ => by
    by_cases hO : lv ∈ O
    · have hl : lv ≠ l₀ := fun h => hNotO (h ▸ hO)
      simp [base1, updateLeg, hO, hl]
    · by_cases hl : lv = l₀
      · subst hl; simp [base1, updateLeg, hO, eIntOld]
      · simp [base1, updateLeg, hO, hl, eIntOld]
  calc
    ∑ k : D', (∑ v₁ : Dom l₀, Q k v₁ * T e₁ (base1 v₁)) * ((∑ v₂ : Dom l₀, P v₂ k * T e₂ (base2 v₂)) * restProd)
        = ∑ k : D', ∑ v₂ : Dom l₀, (P v₂ k * (∑ v₁ : Dom l₀, Q k v₁ * T e₁ (base1 v₁))) * (T e₂ (base2 v₂) * restProd) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hInner : (∑ v₂ : Dom l₀, P v₂ k * T e₂ (base2 v₂)) * restProd =
              ∑ v₂ : Dom l₀, P v₂ k * (T e₂ (base2 v₂) * restProd) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hInner, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ v₂ : Dom l₀, (∑ k : D', P v₂ k * (∑ v₁ : Dom l₀, Q k v₁ * T e₁ (base1 v₁))) * (T e₂ (base2 v₂) * restProd) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ v₂ : Dom l₀, T e₁ (base1 v₂) * (T e₂ (base2 v₂) * restProd) := by
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          have hR := congrFun (hRetract (base1 v₂)) v₂
          simp only [Matrix.mulVec, dotProduct] at hR
          have hUpd : ∀ v : Dom l₀, T e₁ (updateLeg (base1 v₂) l₀ v) = T e₁ (base1 v) :=
            fun v => congrArg (T e₁) (hBaseUpd v₂ v).symm
          simp only [hUpd] at hR
          rw [hR]

/-- **Universal Degree-2 Primal-Dual Compression Lemma:**
Compressing a degree-2 edge `l₀` (between `e₁ ≠ e₂`) via `(P, Q)` retracting all world-0 and
world-1 slices of `e₁` preserves EVERY exact-boundary premise equality and `evalFullTNK`. -/
theorem compress_deg2_preserves_sep {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)] {l₀ : L} {D' : Type} [Fintype D']
    (e₁ e₂ : E) (hNe : e₁ ≠ e₂) (hInc : ∀ e : E, l₀ ∈ inc e ↔ e = e₁ ∨ e = e₂)
    (P : Matrix (Dom l₀) D' K) (Q : Matrix D' (Dom l₀) K)
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (hRet0 : ∀ y : LegAssign Dom (inc e₁),
      P.mulVec (Q.mulVec (fun v => T₀ e₁ (updateLeg y l₀ v))) = fun v => T₀ e₁ (updateLeg y l₀ v))
    (hRet1 : ∀ y : LegAssign Dom (inc e₁),
      P.mulVec (Q.mulVec (fun v => T₁ e₁ (updateLeg y l₀ v))) = fun v => T₁ e₁ (updateLeg y l₀ v))
    (Prem : Finset (Finset E))
    (hPrem : ∀ A ∈ Prem, evalSubTNK inc T₀ A (boundaryLegs inc A) = evalSubTNK inc T₁ A (boundaryLegs inc A))
    (hGap : evalFullTNK inc T₀ ∅ ≠ evalFullTNK inc T₁ ∅) :
    (∀ A ∈ Prem,
      evalSubTNK inc (compressTensor e₁ e₂ hInc P Q T₀) A (boundaryLegs inc A) =
      evalSubTNK inc (compressTensor e₁ e₂ hInc P Q T₁) A (boundaryLegs inc A)) ∧
    evalFullTNK inc (compressTensor e₁ e₂ hInc P Q T₀) ∅ ≠
      evalFullTNK inc (compressTensor e₁ e₂ hInc P Q T₁) ∅ := by
  constructor
  · intro A hA
    by_cases h1 : e₁ ∈ A
    · by_cases h2 : e₂ ∈ A
      · have hNotO : l₀ ∉ boundaryLegs inc A := by
          simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          rintro _ ⟨e, heNot, hle⟩; rcases (hInc e).mp hle with rfl | rfl; exact heNot h1; exact heNot h2
        funext x'
        rw [evalSubTNK_compress_both e₁ e₂ hNe hInc P Q T₀ hRet0 A h1 h2 _ hNotO x',
            evalSubTNK_compress_both e₁ e₂ hNe hInc P Q T₁ hRet1 A h1 h2 _ hNotO x']
        exact congrFun (hPrem A hA) _
      · have hl₀O : l₀ ∈ boundaryLegs inc A := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨e₁, h1, (hInc e₁).mpr (Or.inl rfl)⟩, ⟨e₂, h2, (hInc e₂).mpr (Or.inr rfl)⟩⟩
        have hNo : ∀ e ∈ A, e ≠ e₁ → l₀ ∉ inc e := fun e heA hne h => by
          rcases (hInc e).mp h with rfl | rfl; exact hne rfl; exact h2 heA
        funext x'
        rw [evalSubTNK_compress_single T₀ _ A e₁ h1 ((hInc e₁).mpr (Or.inl rfl)) hNo Q
              (fun y' => by simp [compressTensor])
              (fun e heA hne y' => by
                have hne2 : e ≠ e₂ := fun h => h2 (h ▸ heA)
                simp [compressTensor, hne, hne2]) _ hl₀O x',
            evalSubTNK_compress_single T₁ _ A e₁ h1 ((hInc e₁).mpr (Or.inl rfl)) hNo Q
              (fun y' => by simp [compressTensor])
              (fun e heA hne y' => by
                have hne2 : e ≠ e₂ := fun h => h2 (h ▸ heA)
                simp [compressTensor, hne, hne2]) _ hl₀O x']
        exact Finset.sum_congr rfl fun _ _ => by rw [hPrem A hA]
    · by_cases h2 : e₂ ∈ A
      · have hl₀O : l₀ ∈ boundaryLegs inc A := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨e₂, h2, (hInc e₂).mpr (Or.inr rfl)⟩, ⟨e₁, h1, (hInc e₁).mpr (Or.inl rfl)⟩⟩
        have hNo : ∀ e ∈ A, e ≠ e₂ → l₀ ∉ inc e := fun e heA hne h => by
          rcases (hInc e).mp h with rfl | rfl; exact h1 heA; exact hne rfl
        funext x'
        rw [evalSubTNK_compress_single T₀ _ A e₂ h2 ((hInc e₂).mpr (Or.inr rfl)) hNo P.transpose
              (fun y' => by simp [compressTensor, hNe.symm, Matrix.transpose_apply])
              (fun e heA hne y' => by
                have hne1 : e ≠ e₁ := fun h => h1 (h ▸ heA)
                simp [compressTensor, hne, hne1]) _ hl₀O x',
            evalSubTNK_compress_single T₁ _ A e₂ h2 ((hInc e₂).mpr (Or.inr rfl)) hNo P.transpose
              (fun y' => by simp [compressTensor, hNe.symm, Matrix.transpose_apply])
              (fun e heA hne y' => by
                have hne1 : e ≠ e₁ := fun h => h1 (h ▸ heA)
                simp [compressTensor, hne, hne1]) _ hl₀O x']
        exact Finset.sum_congr rfl fun _ _ => by rw [hPrem A hA]
      · have hNotO : l₀ ∉ boundaryLegs inc A := by
          simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          rintro ⟨e, heA, hle⟩ _; rcases (hInc e).mp hle with rfl | rfl; exact h1 heA; exact h2 heA
        funext x'
        rw [evalSubTNK_compress_neither e₁ e₂ hInc P Q T₀ A h1 h2 _ hNotO x',
            evalSubTNK_compress_neither e₁ e₂ hInc P Q T₁ A h1 h2 _ hNotO x']
        exact congrFun (hPrem A hA) _
  · intro hFullEq; apply hGap; funext x
    have hNotE : l₀ ∉ (∅ : Finset L) := by simp
    have hAt := congrFun hFullEq ((legAssignNeEquiv hNotE).symm x)
    unfold evalFullTNK at hAt ⊢
    rw [evalSubTNK_compress_both e₁ e₂ hNe hInc P Q T₀ hRet0 Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) ∅ hNotE _,
        evalSubTNK_compress_both e₁ e₂ hNe hInc P Q T₁ hRet1 Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) ∅ hNotE _] at hAt
    simpa using hAt

def reindexTensorDom {E L : Type} {inc : E → Finset L} {Dom₁ Dom₂ : L → Type}
    (φ : ∀ l : L, Dom₁ l ≃ Dom₂ l) (T : ∀ e : E, HNTensorK K Dom₁ (inc e)) :
    ∀ e : E, HNTensorK K Dom₂ (inc e) := fun e x => T e (fun leg => (φ leg.1).symm (x leg))

lemma evalSubTNK_reindexTensorDom {E L : Type} [DecidableEq L]
    {inc : E → Finset L} {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (φ : ∀ l : L, Dom₁ l ≃ Dom₂ l) (T : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom₂ O) :
    evalSubTNK inc (reindexTensorDom φ T) A O x =
      evalSubTNK inc T A O (fun leg => (φ leg.1).symm (x leg)) := by
  let eW : LegAssign Dom₁ ((A.biUnion inc) \ O) ≃ LegAssign Dom₂ ((A.biUnion inc) \ O) :=
    { toFun := fun w leg => φ leg.1 (w leg), invFun := fun w leg => (φ leg.1).symm (w leg),
      left_inv := fun _ => funext fun _ => Equiv.symm_apply_apply _ _,
      right_inv := fun _ => funext fun _ => Equiv.apply_symm_apply _ _ }
  unfold evalSubTNK reindexTensorDom
  rw [← Equiv.sum_comp eW]
  refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun e _ => ?_
  congr 1; funext leg; by_cases hO : leg.1 ∈ O <;> simp [hO, eW]

/-- Unified single-site matrix rank monotonicity when contracting one leg `l₀` with matrix `M`. -/
private lemma multiSiteMat_contractLeg_rank_le {rArm : ℕ} {armLen : Fin rArm → ℕ}
    {Dom : MultiArmLeg rArm armLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {l₀ : MultiArmLeg rArm armLen} {D' : Type} [Fintype D'] [DecidableEq D']
    (M : Matrix D' (Dom l₀) K)
    (T : ∀ e, HNTensorK K Dom (multiArmThetaInc rArm armLen e))
    (T' : ∀ e, HNTensorK K (replaceLegDom Dom l₀ D') (multiArmThetaInc rArm armLen e))
    (a : Fin rArm) (k : Fin (armLen a))
    (hl₀ : l₀ ∈ multiArmThetaInc rArm armLen (.site a k))
    (hT' : ∀ y', T' (.site a k) y' =
      ∑ v : Dom l₀, M (replaceLegAt (y' ⟨l₀, hl₀⟩)) v * T (.site a k) (setOldLeg y' v)) :
    (multiSiteMat T' a k).rank ≤ (multiSiteMat T a k).rank := by
  let lIn : MultiArmLeg rArm armLen := ⟨a, k.castSucc⟩
  let lOut : MultiArmLeg rArm armLen := ⟨a, k.succ⟩
  have hInOut : lIn ≠ lOut := fun h => by
    have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at hv
  rcases Finset.mem_insert.mp hl₀ with hlIn | hlOut'
  · have hOutNe : lOut ≠ l₀ := hlIn ▸ hInOut.symm
    let eDom : Dom lIn ≃ Dom l₀ := Equiv.cast (congrArg Dom hlIn.symm)
    let eNew : replaceLegDom Dom l₀ D' lIn ≃ D' :=
      (Equiv.cast (congrArg (replaceLegDom Dom l₀ D') hlIn.symm)).trans replaceLegAt
    have hEq : multiSiteMat T' a k =
        ((multiSiteMat T a k) * (M.submatrix id eDom).transpose).submatrix (replaceLegNe hOutNe) eNew := by
      ext xOut xIn
      simp only [multiSiteMat, hT', Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.transpose_apply, id_eq]
      rw [← Equiv.sum_comp eDom]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_comm]
      have hArg :
          setOldLeg (l₀ := l₀) (D' := D')
            (fun leg : ↥(multiArmThetaInc rArm armLen (.site a k)) =>
              if h : leg.1 = lOut then cast (by rw [h]) xOut
              else cast (by
                have hM := leg.2; simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hM
                rw [hM.resolve_right h]) xIn) (eDom v) =
          fun leg : ↥(multiArmThetaInc rArm armLen (.site a k)) =>
            if h : leg.1 = lOut then cast (by rw [h]) (replaceLegNe hOutNe xOut)
            else cast (by
              have hM := leg.2; simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hM
              rw [hM.resolve_right h]) v := funext fun ⟨lv, hlv⟩ => by
        by_cases hOut : lv = lOut
        · subst hOut; simp [setOldLeg, hOutNe]
        · have hIsIn : lv = lIn := by
            simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
            exact hlv.resolve_right hOut
          subst hIsIn; have hEqL : lIn = l₀ := hlIn.symm
          dsimp only; simp only [setOldLeg, hEqL, ↓reduceDIte, eDom]; subst hEqL; simp [hOut]
      rw [hArg]; congr 2
      have hNeCS : k.castSucc ≠ k.succ := fun h => by have := congrArg Fin.val h; simp at this
      dsimp only [eNew, Equiv.trans_apply]; subst hlIn; simp [hNeCS]; rfl
    rw [hEq, Matrix.rank_submatrix]; exact Matrix.rank_mul_le_left _ _
  · have hlOut : l₀ = lOut := Finset.mem_singleton.mp hlOut'
    have hInNe : lIn ≠ l₀ := hlOut ▸ hInOut
    let eDom : Dom lOut ≃ Dom l₀ := Equiv.cast (congrArg Dom hlOut.symm)
    let eNew : replaceLegDom Dom l₀ D' lOut ≃ D' :=
      (Equiv.cast (congrArg (replaceLegDom Dom l₀ D') hlOut.symm)).trans replaceLegAt
    have hEq : multiSiteMat T' a k =
        ((M.submatrix id eDom) * (multiSiteMat T a k)).submatrix eNew (replaceLegNe hInNe) := by
      ext xOut xIn
      simp only [multiSiteMat, hT', Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
      rw [← Equiv.sum_comp eDom]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hArg :
          setOldLeg (l₀ := l₀) (D' := D')
            (fun leg : ↥(multiArmThetaInc rArm armLen (.site a k)) =>
              if h : leg.1 = lOut then cast (by rw [h]) xOut
              else cast (by
                have hM := leg.2; simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hM
                rw [hM.resolve_right h]) xIn) (eDom v) =
          fun leg : ↥(multiArmThetaInc rArm armLen (.site a k)) =>
            if h : leg.1 = lOut then cast (by rw [h]) v
            else cast (by
              have hM := leg.2; simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hM
              rw [hM.resolve_right h]) (replaceLegNe hInNe xIn) := funext fun ⟨lv, hlv⟩ => by
        by_cases hOut : lv = lOut
        · subst hOut; have hEqL : lOut = l₀ := hlOut.symm
          dsimp only; simp only [setOldLeg, hEqL, ↓reduceDIte, eDom]; subst hEqL; rfl
        · have hIsIn : lv = lIn := by
            simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
            exact hlv.resolve_right hOut
          subst hIsIn; simp [setOldLeg, hOut, hInNe]
      rw [hArg]; congr 2
      dsimp only [eNew, Equiv.trans_apply]; subst hlOut; simp [lOut]
    rw [hEq, Matrix.rank_submatrix]; exact Matrix.rank_mul_le_right _ _

lemma multiSiteMat_compressTensor_rank_le {rArm : ℕ} {armLen : Fin rArm → ℕ}
    {Dom : MultiArmLeg rArm armLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {l₀ : MultiArmLeg rArm armLen} {D' : Type} [Fintype D'] [DecidableEq D']
    (e₁ e₂ : MultiArmSite rArm armLen) (hNe : e₁ ≠ e₂)
    (hInc : ∀ e, l₀ ∈ multiArmThetaInc rArm armLen e ↔ e = e₁ ∨ e = e₂)
    (P : Matrix (Dom l₀) D' K) (Q : Matrix D' (Dom l₀) K)
    (T : ∀ e, HNTensorK K Dom (multiArmThetaInc rArm armLen e))
    (a : Fin rArm) (k : Fin (armLen a)) :
    (multiSiteMat (compressTensor e₁ e₂ hInc P Q T) a k).rank ≤ (multiSiteMat T a k).rank := by
  by_cases he1 : MultiArmSite.site (armLen := armLen) a k = e₁
  · exact multiSiteMat_contractLeg_rank_le Q T _ a k ((hInc _).mpr (Or.inl he1))
      fun y' => by simp [compressTensor, he1]
  · by_cases he2 : MultiArmSite.site (armLen := armLen) a k = e₂
    · exact multiSiteMat_contractLeg_rank_le P.transpose T _ a k ((hInc _).mpr (Or.inr he2))
        fun y' => by simp [compressTensor, he2, hNe.symm, Matrix.transpose_apply]
    · have hInNe : (⟨a, k.castSucc⟩ : MultiArmLeg rArm armLen) ≠ l₀ := fun h => by
        rcases (hInc (.site a k)).mp (h ▸ Finset.mem_insert_self _ _) with h' | h'
        · exact he1 h'
        · exact he2 h'
      have hOutNe : (⟨a, k.succ⟩ : MultiArmLeg rArm armLen) ≠ l₀ := fun h => by
        rcases (hInc (.site a k)).mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h' | h'
        · exact he1 h'
        · exact he2 h'
      have hEq : multiSiteMat (compressTensor e₁ e₂ hInc P Q T) a k =
          (multiSiteMat T a k).submatrix (replaceLegNe hOutNe) (replaceLegNe hInNe) := by
        ext xOut xIn
        simp only [multiSiteMat, compressTensor, he1, he2, ↓reduceDIte, Matrix.submatrix_apply]
        congr 1; funext ⟨lv, hlv⟩
        by_cases hOut : lv = ⟨a, k.succ⟩
        · subst hOut; simp
        · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
          have hIn := hlv.resolve_right hOut; subst hIn; simp [hOut]
      rw [hEq, Matrix.rank_submatrix]

/-- Compress one incident edge of `.site a k` (`isOut = true` for `k.succ`, `false` for `k.castSucc`)
to dimension `1 ≤ d ≤ 2 * B` when both world matrices at `.site a k` have rank `≤ B` (`1 ≤ B`). -/
private lemma compress_multiArm_siteEdge {rArm : ℕ} {armLen : Fin rArm → ℕ}
    {Dom : MultiArmLeg rArm armLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc rArm armLen e))
    (Prem : Finset (Finset (MultiArmSite rArm armLen)))
    (hPrem : ∀ A ∈ Prem,
      evalSubTNK (multiArmThetaInc rArm armLen) T₀ A (boundaryLegs (multiArmThetaInc rArm armLen) A) =
      evalSubTNK (multiArmThetaInc rArm armLen) T₁ A (boundaryLegs (multiArmThetaInc rArm armLen) A))
    (hGap : evalFullTNK (multiArmThetaInc rArm armLen) T₀ ∅ ≠
      evalFullTNK (multiArmThetaInc rArm armLen) T₁ ∅)
    (a : Fin rArm) (k : Fin (armLen a)) (isOut : Bool)
    {B : ℕ} (hB : 1 ≤ B)
    (hR0 : (multiSiteMat T₀ a k).rank ≤ B) (hR1 : (multiSiteMat T₁ a k).rank ≤ B)
    (e₂ : MultiArmSite rArm armLen) (hNe : MultiArmSite.site a k ≠ e₂)
    (hInc : ∀ e, (if isOut then (⟨a, k.succ⟩ : MultiArmLeg rArm armLen) else ⟨a, k.castSucc⟩) ∈
      multiArmThetaInc rArm armLen e ↔ e = MultiArmSite.site a k ∨ e = e₂) :
    let l₀ : MultiArmLeg rArm armLen := if isOut then ⟨a, k.succ⟩ else ⟨a, k.castSucc⟩
    ∃ (d : ℕ), 1 ≤ d ∧ d ≤ 2 * B ∧
      ∃ (T'₀ T'₁ : ∀ e, HNTensorK K (replaceLegDom Dom l₀ (Fin d))
          (multiArmThetaInc rArm armLen e)),
        (∀ A ∈ Prem,
          evalSubTNK (multiArmThetaInc rArm armLen) T'₀ A (boundaryLegs (multiArmThetaInc rArm armLen) A) =
          evalSubTNK (multiArmThetaInc rArm armLen) T'₁ A (boundaryLegs (multiArmThetaInc rArm armLen) A)) ∧
        evalFullTNK (multiArmThetaInc rArm armLen) T'₀ ∅ ≠
          evalFullTNK (multiArmThetaInc rArm armLen) T'₁ ∅ ∧
        (∀ a' k', (multiSiteMat T'₀ a' k').rank ≤ (multiSiteMat T₀ a' k').rank) ∧
        (∀ a' k', (multiSiteMat T'₁ a' k').rank ≤ (multiSiteMat T₁ a' k').rank) := by
  cases isOut with
  | true =>
    dsimp only; let l₀ : MultiArmLeg rArm armLen := ⟨a, k.succ⟩
    let W₀ : Submodule K (Dom l₀ → K) := LinearMap.range (multiSiteMat T₀ a k).mulVecLin
    let W₁ : Submodule K (Dom l₀ → K) := LinearMap.range (multiSiteMat T₁ a k).mulVecLin
    have hFinW : Module.finrank K ↥(W₀ ⊔ W₁) ≤ 2 * B := by
      have := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
      have h0 : Module.finrank K W₀ ≤ B := hR0; have h1 : Module.finrank K W₁ ≤ B := hR1; omega
    rcases exists_primal_dual_retraction (W₀ ⊔ W₁) hFinW (by omega : 1 ≤ 2 * B) with
      ⟨d, hd1, hdB, P, Q, hPQ⟩
    have hSlice : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc rArm armLen e)) y,
        (fun v => T (.site a k) (updateLeg y l₀ v)) ∈ LinearMap.range (multiSiteMat T a k).mulVecLin := fun T y => by
      refine ⟨Pi.single (y ⟨⟨a, k.castSucc⟩, by simp [multiArmThetaInc]⟩) 1, ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_single_one]; funext v; simp only [multiSiteMat]; congr 1; funext ⟨lv, hlv⟩
      by_cases hOut : lv = l₀
      · subst hOut; simp [updateLeg, l₀]
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hIn := hlv.resolve_right hOut; subst hIn
        have hNeK : (⟨a, k.castSucc⟩ : MultiArmLeg rArm armLen) ≠ l₀ := fun h => by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this
        simp [updateLeg, hNeK, l₀]
    have hPres := compress_deg2_preserves_sep (.site a k) e₂ hNe hInc P Q T₀ T₁
      (fun y => hPQ _ (Submodule.mem_sup_left (hSlice T₀ y)))
      (fun y => hPQ _ (Submodule.mem_sup_right (hSlice T₁ y))) Prem hPrem hGap
    exact ⟨d, hd1, hdB, compressTensor (.site a k) e₂ hInc P Q T₀, compressTensor (.site a k) e₂ hInc P Q T₁,
      hPres.1, hPres.2, fun a' k' => multiSiteMat_compressTensor_rank_le (.site a k) e₂ hNe hInc P Q T₀ a' k',
      fun a' k' => multiSiteMat_compressTensor_rank_le (.site a k) e₂ hNe hInc P Q T₁ a' k'⟩
  | false =>
    dsimp only; let l₀ : MultiArmLeg rArm armLen := ⟨a, k.castSucc⟩
    let W₀ : Submodule K (Dom l₀ → K) := LinearMap.range (multiSiteMat T₀ a k).transpose.mulVecLin
    let W₁ : Submodule K (Dom l₀ → K) := LinearMap.range (multiSiteMat T₁ a k).transpose.mulVecLin
    have hFinW : Module.finrank K ↥(W₀ ⊔ W₁) ≤ 2 * B := by
      have := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
      have h0 : Module.finrank K W₀ ≤ B := by
        show (multiSiteMat T₀ a k).transpose.rank ≤ B; rw [Matrix.rank_transpose]; exact hR0
      have h1 : Module.finrank K W₁ ≤ B := by
        show (multiSiteMat T₁ a k).transpose.rank ≤ B; rw [Matrix.rank_transpose]; exact hR1
      omega
    rcases exists_primal_dual_retraction (W₀ ⊔ W₁) hFinW (by omega : 1 ≤ 2 * B) with
      ⟨d, hd1, hdB, P, Q, hPQ⟩
    have hSlice : ∀ (T : ∀ e, HNTensorK K Dom (multiArmThetaInc rArm armLen e)) y,
        (fun v => T (.site a k) (updateLeg y l₀ v)) ∈
          LinearMap.range (multiSiteMat T a k).transpose.mulVecLin := fun T y => by
      refine ⟨Pi.single (y ⟨⟨a, k.succ⟩, by simp [multiArmThetaInc]⟩) 1, ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_single_one]; funext v
      simp only [Matrix.transpose_apply, multiSiteMat]; congr 1; funext ⟨lv, hlv⟩
      by_cases hOut : lv = ⟨a, k.succ⟩
      · subst hOut
        have hNeL : (⟨a, k.succ⟩ : MultiArmLeg rArm armLen) ≠ l₀ := fun h => by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this
        simp [updateLeg, hNeL]
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hIn : lv = l₀ := hlv.resolve_right hOut; subst hIn; simp [updateLeg, hOut]
    have hPres := compress_deg2_preserves_sep (.site a k) e₂ hNe hInc P Q T₀ T₁
      (fun y => hPQ _ (Submodule.mem_sup_left (hSlice T₀ y)))
      (fun y => hPQ _ (Submodule.mem_sup_right (hSlice T₁ y))) Prem hPrem hGap
    exact ⟨d, hd1, hdB, compressTensor (.site a k) e₂ hInc P Q T₀, compressTensor (.site a k) e₂ hInc P Q T₁,
      hPres.1, hPres.2, fun a' k' => multiSiteMat_compressTensor_rank_le (.site a k) e₂ hNe hInc P Q T₀ a' k',
      fun a' k' => multiSiteMat_compressTensor_rank_le (.site a k) e₂ hNe hInc P Q T₁ a' k'⟩

/-- Arm lengths `(2, 2, 1)` of `Θ(3,3,2)` (`3` edges on arms `0, 1` and `2` edges on arm `2`). -/
def theta332ArmLen : Fin 3 → ℕ := ![2, 2, 1]

private lemma theta332_inc_deg2 (a : Fin 3) (j : Fin (theta332ArmLen a + 1)) :
    (j.val = 0 → ∀ e : MultiArmSite 3 theta332ArmLen,
      (⟨a, j⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
        e = .site a ⟨0, by fin_cases a <;> decide⟩ ∨ e = .src) ∧
    (j.val = theta332ArmLen a → ∀ e : MultiArmSite 3 theta332ArmLen,
      (⟨a, j⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
        e = .site a ⟨theta332ArmLen a - 1, by fin_cases a <;> decide⟩ ∨ e = .snk) ∧
    ((hLen : theta332ArmLen a = 2) → j.val = 1 → ∀ e : MultiArmSite 3 theta332ArmLen,
      (⟨a, j⟩ : MultiArmLeg 3 theta332ArmLen) ∈ multiArmThetaInc 3 theta332ArmLen e ↔
        e = .site a ⟨0, by omega⟩ ∨ e = .site a ⟨1, by omega⟩) := by
  have hPos : 0 < theta332ArmLen a := by fin_cases a <;> decide
  refine ⟨fun hj e => ?_, fun hj e => ?_, fun hLen hj e => ?_⟩
  · cases e with
    | src =>
      simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and, or_true, iff_true]
      exact ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using hj.symm)))⟩
    | snk =>
      simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, or_false, iff_false, not_exists]
      intro a' hEq; have ha : a' = a := (Sigma.mk.inj hEq).1; subst ha
      have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hEq).2); simp [hj] at hV; omega
    | site a' k =>
      simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton, MultiArmSite.site.injEq, reduceCtorEq, or_false]
      constructor
      · rintro (h1 | h2)
        · have ha : a = a' := (Sigma.mk.inj h1).1; subst ha
          have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h1).2); simp [hj] at hV
          exact ⟨rfl, heq_of_eq (Fin.ext hV.symm)⟩
        · have ha : a = a' := (Sigma.mk.inj h2).1; subst ha
          have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h2).2); simp [hj] at hV
      · rintro ⟨rfl, hk⟩; have hk' := eq_of_heq hk; subst hk'
        exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hj]))))
  · cases e with
    | src =>
      simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, or_false, iff_false, not_exists]
      intro a' hEq; have ha : a' = a := (Sigma.mk.inj hEq).1; subst ha
      have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hEq).2); simp [hj] at hV; omega
    | snk =>
      simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and, or_true, iff_true]
      exact ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hj])))⟩
    | site a' k =>
      simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton, MultiArmSite.site.injEq, reduceCtorEq, or_false]
      constructor
      · rintro (h1 | h2)
        · have ha : a = a' := (Sigma.mk.inj h1).1; subst ha
          have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h1).2); simp [hj] at hV; omega
        · have ha : a = a' := (Sigma.mk.inj h2).1; subst ha
          have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h2).2); simp [hj] at hV
          exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp; omega))⟩
      · rintro ⟨rfl, hk⟩; have hk' := eq_of_heq hk; subst hk'
        exact Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hj]; omega))))
  · cases e with
    | src =>
      simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, or_self, iff_false, not_exists]
      intro a' hEq; have ha : a' = a := (Sigma.mk.inj hEq).1; subst ha
      have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hEq).2); simp [hj] at hV
    | snk =>
      simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, or_self, iff_false, not_exists]
      intro a' hEq; have ha : a' = a := (Sigma.mk.inj hEq).1; subst ha
      have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hEq).2); simp [hj, hLen] at hV
    | site a' k =>
      simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton, MultiArmSite.site.injEq]
      constructor
      · rintro (h1 | h2)
        · have ha : a = a' := (Sigma.mk.inj h1).1; subst ha
          have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h1).2); simp [hj] at hV
          exact Or.inr ⟨rfl, heq_of_eq (Fin.ext hV.symm)⟩
        · have ha : a = a' := (Sigma.mk.inj h2).1; subst ha
          have hV := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h2).2); simp [hj] at hV
          exact Or.inl ⟨rfl, heq_of_eq (Fin.ext (by dsimp; omega))⟩
      · rintro (⟨rfl, hk⟩ | ⟨rfl, hk⟩)
        · have hk' := eq_of_heq hk; subst hk'
          exact Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hj]))))
        · have hk' := eq_of_heq hk; subst hk'
          exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hj]))))

private lemma compress_theta332_longArm
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (hPrem : ∀ A ∈ Prem,
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A))
    (hGap : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₀ ∅ ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₁ ∅)
    (a : Fin 3) (hLen : theta332ArmLen a = 2)
    (k : Fin (theta332ArmLen a)) {r : ℕ} (hr : 1 ≤ r)
    (hR0 : (multiSiteMat T₀ a k).rank ≤ r) (hR1 : (multiSiteMat T₁ a k).rank ≤ r) :
    ∃ (Dom' : MultiArmLeg 3 theta332ArmLen → Type)
      (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
      (T'₀ T'₁ : ∀ e, HNTensorK K Dom' (multiArmThetaInc 3 theta332ArmLen e)),
      (∀ A ∈ Prem,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T'₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T'₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T'₀ ∅ ≠
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T'₁ ∅ ∧
      (∀ a' k', (multiSiteMat T'₀ a' k').rank ≤ (multiSiteMat T₀ a' k').rank) ∧
      (∀ a' k', (multiSiteMat T'₁ a' k').rank ≤ (multiSiteMat T₁ a' k').rank) ∧
      (∀ j : Fin (theta332ArmLen a + 1),
        1 ≤ Fintype.card (Dom' ⟨a, j⟩) ∧ Fintype.card (Dom' ⟨a, j⟩) ≤ 4 * r) ∧
      (∀ (a' : Fin 3) (j : Fin (theta332ArmLen a' + 1)), a' ≠ a →
        Fintype.card (Dom' ⟨a', j⟩) = Fintype.card (Dom ⟨a', j⟩)) := by
  let k0 : Fin (theta332ArmLen a) := ⟨0, by omega⟩
  let k1 : Fin (theta332ArmLen a) := ⟨1, by omega⟩
  have hInc0 := (theta332_inc_deg2 a k0.castSucc).1 rfl
  have hInc1_0 := (theta332_inc_deg2 a k0.succ).2.2 hLen rfl
  have hInc1_1 : ∀ e, (⟨a, k1.castSucc⟩ : MultiArmLeg 3 theta332ArmLen) ∈
      multiArmThetaInc 3 theta332ArmLen e ↔ e = .site a k1 ∨ e = .site a k0 := fun e =>
    ((theta332_inc_deg2 a k1.castSucc).2.2 hLen rfl e).trans or_comm
  have hInc2 : ∀ e, (⟨a, k1.succ⟩ : MultiArmLeg 3 theta332ArmLen) ∈
      multiArmThetaInc 3 theta332ArmLen e ↔ e = .site a k1 ∨ e = .snk := fun e => by
    have h := (theta332_inc_deg2 a k1.succ).2.1 (by dsimp [k1]; omega) e
    have hEq : (⟨theta332ArmLen a - 1, by fin_cases a <;> decide⟩ : Fin (theta332ArmLen a)) = k1 :=
      Fin.ext (by dsimp [k1]; omega)
    simpa [hEq] using h
  have hNe01 : MultiArmSite.site (r := 3) (armLen := theta332ArmLen) a k0 ≠ .site a k1 := fun h => by
    injection h with _ hk; have := congrArg Fin.val hk; simp [k0, k1] at this
  have hEqMid : (⟨a, k1.castSucc⟩ : MultiArmLeg 3 theta332ArmLen) = ⟨a, k0.succ⟩ :=
    Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [k0, k1])))
  have hkCases : k = k0 ∨ k = k1 := by
    have := k.isLt; by_cases h0 : k.val = 0
    · exact Or.inl (Fin.ext (by dsimp [k0]; exact h0))
    · exact Or.inr (Fin.ext (by dsimp [k1]; omega))
  rcases hkCases with hkEq | hkEq
  · rw [hkEq] at hR0 hR1
    rcases compress_multiArm_siteEdge T₀ T₁ Prem hPrem hGap a k0 false hr hR0 hR1 .src (by intro h; cases h) hInc0 with
      ⟨d0, hd0_1, hd0_le, Ta0, Ta1, hPremA, hGapA, hRkA0, hRkA1⟩
    rcases compress_multiArm_siteEdge Ta0 Ta1 Prem hPremA hGapA a k0 true hr
        ((hRkA0 a k0).trans hR0) ((hRkA1 a k0).trans hR1) (.site a k1) hNe01 hInc1_0 with
      ⟨d1, hd1_1, hd1_le, Tb0, Tb1, hPremB, hGapB, hRkB0, hRkB1⟩
    have hCard1 : Fintype.card (replaceLegDom (replaceLegDom Dom ⟨a, k0.castSucc⟩ (Fin d0))
        ⟨a, k0.succ⟩ (Fin d1) ⟨a, k1.castSucc⟩) = d1 := by
      rw [hEqMid]; exact (Fintype.card_congr replaceLegAt).trans (Fintype.card_fin d1)
    rcases compress_multiArm_siteEdge Tb0 Tb1 Prem hPremB hGapB a k1 true (by omega : 1 ≤ 2 * r)
        ((Matrix.rank_le_card_width _).trans (hCard1.le.trans hd1_le))
        ((Matrix.rank_le_card_width _).trans (hCard1.le.trans hd1_le)) .snk (by intro h; cases h) hInc2 with
      ⟨d2, hd2_1, hd2_le, Tc0, Tc1, hPremC, hGapC, hRkC0, hRkC1⟩
    let DomC := replaceLegDom (replaceLegDom (replaceLegDom Dom ⟨a, k0.castSucc⟩ (Fin d0))
      ⟨a, k0.succ⟩ (Fin d1)) ⟨a, k1.succ⟩ (Fin d2)
    refine ⟨DomC, inferInstance, inferInstance, Tc0, Tc1, hPremC, hGapC,
      fun a' k' => (hRkC0 a' k').trans ((hRkB0 a' k').trans (hRkA0 a' k')),
      fun a' k' => (hRkC1 a' k').trans ((hRkB1 a' k').trans (hRkA1 a' k')), ?_, ?_⟩
    · intro j
      have hjCases : j = k0.castSucc ∨ j = k0.succ ∨ j = k1.succ := by
        have := j.isLt; by_cases h0 : j.val = 0; exact Or.inl (Fin.ext (by simp [k0, h0]))
        by_cases h1 : j.val = 1; exact Or.inr (Or.inl (Fin.ext (by simp [k0, h1])))
        exact Or.inr (Or.inr (Fin.ext (by dsimp [k1]; omega)))
      rcases hjCases with rfl | rfl | rfl
      · have hNe2 : (⟨a, k0.castSucc⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k1.succ⟩ := fun h => by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k0, k1] at this
        have hNe1 : (⟨a, k0.castSucc⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k0.succ⟩ := fun h => by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k0] at this
        rw [Fintype.card_congr (replaceLegNe hNe2), Fintype.card_congr (replaceLegNe hNe1),
            Fintype.card_congr replaceLegAt, Fintype.card_fin]; exact ⟨hd0_1, by omega⟩
      · have hNe2 : (⟨a, k0.succ⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k1.succ⟩ := fun h => by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k0, k1] at this
        rw [Fintype.card_congr (replaceLegNe hNe2), Fintype.card_congr replaceLegAt, Fintype.card_fin]
        exact ⟨hd1_1, by omega⟩
      · rw [Fintype.card_congr replaceLegAt, Fintype.card_fin]; exact ⟨hd2_1, by omega⟩
    · intro a' j ha'
      rw [Fintype.card_congr (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1)),
          Fintype.card_congr (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1)),
          Fintype.card_congr (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1))]
  · rw [hkEq] at hR0 hR1
    rcases compress_multiArm_siteEdge T₀ T₁ Prem hPrem hGap a k1 true hr hR0 hR1 .snk (by intro h; cases h) hInc2 with
      ⟨d2, hd2_1, hd2_le, Ta0, Ta1, hPremA, hGapA, hRkA0, hRkA1⟩
    rcases compress_multiArm_siteEdge Ta0 Ta1 Prem hPremA hGapA a k1 false hr
        ((hRkA0 a k1).trans hR0) ((hRkA1 a k1).trans hR1) (.site a k0) hNe01.symm hInc1_1 with
      ⟨d1, hd1_1, hd1_le, Tb0, Tb1, hPremB, hGapB, hRkB0, hRkB1⟩
    have hCard1 : Fintype.card (replaceLegDom (replaceLegDom Dom ⟨a, k1.succ⟩ (Fin d2))
        ⟨a, k1.castSucc⟩ (Fin d1) ⟨a, k0.succ⟩) = d1 := by
      rw [← hEqMid]; exact (Fintype.card_congr replaceLegAt).trans (Fintype.card_fin d1)
    rcases compress_multiArm_siteEdge Tb0 Tb1 Prem hPremB hGapB a k0 false (by omega : 1 ≤ 2 * r)
        ((Matrix.rank_le_card_height _).trans (hCard1.le.trans hd1_le))
        ((Matrix.rank_le_card_height _).trans (hCard1.le.trans hd1_le)) .src (by intro h; cases h) hInc0 with
      ⟨d0, hd0_1, hd0_le, Tc0, Tc1, hPremC, hGapC, hRkC0, hRkC1⟩
    let DomC := replaceLegDom (replaceLegDom (replaceLegDom Dom ⟨a, k1.succ⟩ (Fin d2))
      ⟨a, k1.castSucc⟩ (Fin d1)) ⟨a, k0.castSucc⟩ (Fin d0)
    refine ⟨DomC, inferInstance, inferInstance, Tc0, Tc1, hPremC, hGapC,
      fun a' k' => (hRkC0 a' k').trans ((hRkB0 a' k').trans (hRkA0 a' k')),
      fun a' k' => (hRkC1 a' k').trans ((hRkB1 a' k').trans (hRkA1 a' k')), ?_, ?_⟩
    · intro j
      have hjCases : j = k0.castSucc ∨ j = k1.castSucc ∨ j = k1.succ := by
        have := j.isLt; by_cases h0 : j.val = 0; exact Or.inl (Fin.ext (by simp [k0, h0]))
        by_cases h1 : j.val = 1; exact Or.inr (Or.inl (Fin.ext (by simp [k1, h1])))
        exact Or.inr (Or.inr (Fin.ext (by dsimp [k1]; omega)))
      rcases hjCases with rfl | rfl | rfl
      · rw [Fintype.card_congr replaceLegAt, Fintype.card_fin]; exact ⟨hd0_1, by omega⟩
      · have hNe0 : (⟨a, k1.castSucc⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k0.castSucc⟩ := fun h => by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k0, k1] at this
        rw [Fintype.card_congr (replaceLegNe hNe0), Fintype.card_congr replaceLegAt, Fintype.card_fin]
        exact ⟨hd1_1, by omega⟩
      · have hNe0 : (⟨a, k1.succ⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k0.castSucc⟩ := fun h => by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k0, k1] at this
        have hNe1 : (⟨a, k1.succ⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨a, k1.castSucc⟩ := fun h => by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k1] at this
        rw [Fintype.card_congr (replaceLegNe hNe0), Fintype.card_congr (replaceLegNe hNe1),
            Fintype.card_congr replaceLegAt, Fintype.card_fin]; exact ⟨hd2_1, by omega⟩
    · intro a' j ha'
      rw [Fintype.card_congr (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1)),
          Fintype.card_congr (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1)),
          Fintype.card_congr (replaceLegNe (fun h => ha' (Sigma.mk.inj h).1))]

/-- **HEADLINE THEOREM 2 (`singular332_rankBottleneck_compress`, `17c-three-arm-encodings.md` §5):**
On `Θ(3,3,2)` (`multiArmThetaInc 3 theta332ArmLen`) with ANY exact-boundary premise family `Prem`
(NO hub observation and NO axis anchor required!), any separating twin `(T₀, T₁)` over any field `K`
having on each arm `a : Fin 3` an interior site `k a` whose world-0 and world-1 matrices both have
rank `≤ r` (`1 ≤ r`) compresses to a separating twin `(T'₀, T'₁)` on `Fin (d l)` edge domains with
long-arm edge dimensions `≤ 4 * r`, short-arm edge dimensions `≤ 2 * r`, positive dimensions `1 ≤ d l`,
and all bottleneck rank bounds `≤ r` preserved! -/
theorem singular332_rankBottleneck_compress
    {Dom : MultiArmLeg 3 theta332ArmLen → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (Prem : Finset (Finset (MultiArmSite 3 theta332ArmLen)))
    (T₀ T₁ : ∀ e, HNTensorK K Dom (multiArmThetaInc 3 theta332ArmLen e))
    (hPrem : ∀ A ∈ Prem,
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
      evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A))
    (hGap : evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₀ ∅ ≠
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T₁ ∅)
    {r : ℕ} (hr : 1 ≤ r) (k : ∀ a : Fin 3, Fin (theta332ArmLen a))
    (hRank0 : ∀ a : Fin 3, (multiSiteMat T₀ a (k a)).rank ≤ r)
    (hRank1 : ∀ a : Fin 3, (multiSiteMat T₁ a (k a)).rank ≤ r) :
    ∃ (d : MultiArmLeg 3 theta332ArmLen → ℕ)
      (T'₀ T'₁ : ∀ e, HNTensorK K (fun l => Fin (d l)) (multiArmThetaInc 3 theta332ArmLen e)),
      (∀ A ∈ Prem,
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T'₀ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A) =
        evalSubTNK (multiArmThetaInc 3 theta332ArmLen) T'₁ A (boundaryLegs (multiArmThetaInc 3 theta332ArmLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T'₀ ∅ ≠
        evalFullTNK (multiArmThetaInc 3 theta332ArmLen) T'₁ ∅ ∧
      (∀ l, 1 ≤ d l) ∧
      (∀ j : Fin (theta332ArmLen 0 + 1), d ⟨0, j⟩ ≤ 4 * r) ∧
      (∀ j : Fin (theta332ArmLen 1 + 1), d ⟨1, j⟩ ≤ 4 * r) ∧
      (∀ j : Fin (theta332ArmLen 2 + 1), d ⟨2, j⟩ ≤ 2 * r) ∧
      (∀ a : Fin 3, (multiSiteMat T'₀ a (k a)).rank ≤ r) ∧
      (∀ a : Fin 3, (multiSiteMat T'₁ a (k a)).rank ≤ r) := by
  have hLen2 : theta332ArmLen 2 = 1 := rfl
  let k20 : Fin (theta332ArmLen 2) := ⟨0, by decide⟩
  have hk2 : k 2 = k20 := Fin.ext (by have := (k 2).isLt; dsimp [k20]; omega)
  have hR0_2 : (multiSiteMat T₀ 2 k20).rank ≤ r := by rw [← hk2]; exact hRank0 2
  have hR1_2 : (multiSiteMat T₁ 2 k20).rank ≤ r := by rw [← hk2]; exact hRank1 2
  rcases compress_multiArm_siteEdge T₀ T₁ Prem hPrem hGap 2 k20 false hr
      hR0_2 hR1_2 .src (by intro h; cases h)
      ((theta332_inc_deg2 2 k20.castSucc).1 rfl) with
    ⟨ds0, hds0_1, hds0_le, Ts0, Ts1, hPremS, hGapS, hRkS0, hRkS1⟩
  rcases compress_multiArm_siteEdge Ts0 Ts1 Prem hPremS hGapS 2 k20 true hr
      ((hRkS0 2 k20).trans hR0_2) ((hRkS1 2 k20).trans hR1_2)
      .snk (by intro h; cases h) ((theta332_inc_deg2 2 k20.succ).2.1 rfl) with
    ⟨ds1, hds1_1, hds1_le, Tu0, Tu1, hPremU, hGapU, hRkU0, hRkU1⟩
  have hShortCard : ∀ j : Fin (theta332ArmLen 2 + 1),
      1 ≤ Fintype.card (replaceLegDom (replaceLegDom Dom ⟨2, k20.castSucc⟩ (Fin ds0))
            ⟨2, k20.succ⟩ (Fin ds1) ⟨2, j⟩) ∧
      Fintype.card (replaceLegDom (replaceLegDom Dom ⟨2, k20.castSucc⟩ (Fin ds0))
            ⟨2, k20.succ⟩ (Fin ds1) ⟨2, j⟩) ≤ 2 * r := fun j => by
    have hjCases : j = k20.castSucc ∨ j = k20.succ := by
      have hjLt : j.val < theta332ArmLen 2 + 1 := j.isLt
      by_cases h0 : j.val = 0
      · exact Or.inl (Fin.ext (by simp [k20, h0]))
      · exact Or.inr (Fin.ext (by dsimp [k20]; omega))
    rcases hjCases with rfl | rfl
    · have hNe : (⟨2, k20.castSucc⟩ : MultiArmLeg 3 theta332ArmLen) ≠ ⟨2, k20.succ⟩ := fun h => by
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp [k20] at this
      rw [Fintype.card_congr (replaceLegNe hNe), Fintype.card_congr replaceLegAt, Fintype.card_fin]
      exact ⟨hds0_1, hds0_le⟩
    · rw [Fintype.card_congr replaceLegAt, Fintype.card_fin]; exact ⟨hds1_1, hds1_le⟩
  rcases compress_theta332_longArm Tu0 Tu1 Prem hPremU hGapU 0 rfl (k 0) hr
      ((hRkU0 0 (k 0)).trans ((hRkS0 0 (k 0)).trans (hRank0 0)))
      ((hRkU1 0 (k 0)).trans ((hRkS1 0 (k 0)).trans (hRank1 0))) with
    ⟨Dom1, _, _, Tv0, Tv1, hPremV, hGapV, hRkV0, hRkV1, hCard0V, hOtherV⟩
  rcases compress_theta332_longArm Tv0 Tv1 Prem hPremV hGapV 1 rfl (k 1) hr
      ((hRkV0 1 (k 1)).trans ((hRkU0 1 (k 1)).trans ((hRkS0 1 (k 1)).trans (hRank0 1))))
      ((hRkV1 1 (k 1)).trans ((hRkU1 1 (k 1)).trans ((hRkS1 1 (k 1)).trans (hRank1 1)))) with
    ⟨Dom2, _, _, Tw0, Tw1, hPremW, hGapW, hRkW0, hRkW1, hCard1W, hOtherW⟩
  let d : MultiArmLeg 3 theta332ArmLen → ℕ := fun l => Fintype.card (Dom2 l)
  let φ : ∀ l : MultiArmLeg 3 theta332ArmLen, Dom2 l ≃ Fin (d l) := fun l => Fintype.equivFin (Dom2 l)
  have hReindexRank : ∀ (T : ∀ e, HNTensorK K Dom2 (multiArmThetaInc 3 theta332ArmLen e))
      (a : Fin 3) (ka : Fin (theta332ArmLen a)),
      (multiSiteMat (reindexTensorDom φ T) a ka).rank = (multiSiteMat T a ka).rank := fun T a ka => by
    have hMat : multiSiteMat (reindexTensorDom φ T) a ka =
        (multiSiteMat T a ka).submatrix (φ ⟨a, ka.succ⟩).symm (φ ⟨a, ka.castSucc⟩).symm := by
      ext xOut xIn
      simp only [multiSiteMat, reindexTensorDom, Matrix.submatrix_apply]
      congr 1; funext ⟨lv, hlv⟩
      by_cases hOut : lv = ⟨a, ka.succ⟩
      · subst hOut; simp
      · simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hlv
        have hIn := hlv.resolve_right hOut; subst hIn; simp [hOut]
    rw [hMat, Matrix.rank_submatrix]
  refine ⟨d, reindexTensorDom φ Tw0, reindexTensorDom φ Tw1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA; funext x
    rw [evalSubTNK_reindexTensorDom φ Tw0, evalSubTNK_reindexTensorDom φ Tw1, hPremW A hA]
  · intro hEq; apply hGapW; funext x
    have hAt := congrFun hEq (fun leg => φ leg.1 (x leg))
    unfold evalFullTNK at hAt ⊢
    rw [evalSubTNK_reindexTensorDom φ Tw0, evalSubTNK_reindexTensorDom φ Tw1] at hAt
    simpa using hAt
  · intro ⟨a, j⟩; fin_cases a
    · change 1 ≤ Fintype.card (Dom2 ⟨0, j⟩); rw [hOtherW 0 j (by decide)]; exact (hCard0V j).1
    · exact (hCard1W j).1
    · change 1 ≤ Fintype.card (Dom2 ⟨2, j⟩)
      rw [hOtherW 2 j (by decide), hOtherV 2 j (by decide)]; exact (hShortCard j).1
  · intro j; change Fintype.card (Dom2 ⟨0, j⟩) ≤ 4 * r; rw [hOtherW 0 j (by decide)]; exact (hCard0V j).2
  · intro j; exact (hCard1W j).2
  · intro j; change Fintype.card (Dom2 ⟨2, j⟩) ≤ 2 * r
    rw [hOtherW 2 j (by decide), hOtherV 2 j (by decide)]; exact (hShortCard j).2
  · intro a; rw [hReindexRank Tw0 a (k a)]
    exact (hRkW0 a (k a)).trans ((hRkV0 a (k a)).trans ((hRkU0 a (k a)).trans ((hRkS0 a (k a)).trans (hRank0 a))))
  · intro a; rw [hReindexRank Tw1 a (k a)]
    exact (hRkW1 a (k a)).trans ((hRkV1 a (k a)).trans ((hRkU1 a (k a)).trans ((hRkS1 a (k a)).trans (hRank1 a))))

end Singular332Compression

end DumbbellBridgeAndSingular332
end R17
end Causality
