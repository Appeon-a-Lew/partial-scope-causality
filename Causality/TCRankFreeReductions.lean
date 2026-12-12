import Causality.TCK10K12Resolution
import Causality.TCRealificationAndAffRel
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Rank-Free Reductions & Structural Obstructions (`TCRankFreeReductions`)

Four rank-free algebraic reductions and obstructions formalized unconditionally in Lean:

## Part 1 — Scalar Von Neumann Regular Ring Reduction
For any commutative unital von Neumann regular ring `R` (`∀ x, ∃ y, x * y * x = x`), any
inverse-free hypergraph tensor-network entailment that holds over every field `K` automatically
holds over `R`:
* `IsVonNeumannRegular`, `evalSubTNR`, `evalFullTNR`, `HyperTNEntailsR`.
* `evalSubTNR_map`: polynomial compatibility under ring homomorphisms.
* `vnr_hyperTNEntails_of_forall_field`: quotienting by a maximal ideal containing the complementary
  idempotent `1 - d * y` reduces any `R`-twin to a field twin over `R ⧸ m`.

## Part 2 — Exact Ghost Compression on Singleton Wires in Diamonds
In any `SplitBoxTwin k ℱ`, if `{i₀} ∈ ℱ` is a singleton premise wire (as on wires `0` and `1`
of all three remaining `k = 5` maximal classes `99aacc86`, `a89ae8c6`, `e9acca86`), precomposing
both sinks on wire `i₀` with the `{1}`-inverse projections `M₁ * G₁` and `M₂ * G₂` preserves the
cores, all premise equations, and both target values while forcing **both** sinks to annihilate
`ker(B₁Core i₀^T)` on `v`-ghosts and `ker(B₂Core i₀^T)` on `u`-ghosts:
* `SplitBoxTwin.compressSingleton`, `SplitBoxTwin.compressSingleton_annihilates_ker₁`,
  `SplitBoxTwin.compressSingleton_annihilates_ker₂`.
* `SplitBoxTwin.exists_allSingletons_compressed`: simultaneous compression on ALL singleton wires of `ℱ`.

## Part 3 — Symmetric Diamond Wire-Uniformity & Sink-Symmetry WLOG Reduction
For EVERY `k ≥ 1` and EVERY `S_k`-symmetric diamond hypergraph `ℱ` (including `k = 11` `{3,7,10}`),
unrestricted signed-tensor identifiability is **equivalent** to identifiability over wire-uniform
cores `B₁, B₂ : I_A → J → ℝ` and fully `S_k`-symmetric sinks `W₁, W₂ : (Fin k → J) → ℝ`:
* `IsSymDiamondFam`, `UniformSymDiamondIdentifiable`.
* `symmetric_diamond_uniform_sym_iff`: `SignedDiamondIdentifiable k ℱ ↔ UniformSymDiamondIdentifiable k ℱ`
  (via color direct sum `J = Σ i, I i`, sign-vector averaging over `(a, ε) ∈ I_A × (Fin k → Bool)`,
  and `1 / k!`-normalized color-order sink symmetrization).
* `symmetric_diamond_PGIdentifiable_iff_uniform_sym`: lifted to `PGIdentifiable` on `diamondGraph k`.

## Part 4 — Pure Collider Star Field-to-Positive-Real Lifting
On any purely Markovian collider star `colliderStarGraph m` (`R₁, ..., R_m → C`, arbitrary arity
`m` and arbitrary partial-scope premises/target, including disconnected scopes), ANY field twin
with normalized kernels and entrywise nonzero root marginals on retained premise axes yields a
**strictly positive real causal model twin** on the **exact same finite domains**:
* `colliderStarGraph`, `ColliderStarKModel`, `ColliderStarKModel.evalQXY`.
* `colliderStar_no_field_separation`: field twin ⇒ `¬ PGIdentifiableOn (colliderStarGraph m) D 𝒟 X_T Y_T`.
* `colliderStar_not_PGIdentifiable_of_field_twin`: field twin ⇒ `¬ PGIdentifiable`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCRankFreeReductions

open TCGeneralTNGenInv TCSyntacticCoreFieldSound TCDiamondFrontier TCK10K12Resolution
  TCDiamondGeneral TCSwapProj TCCyclicLRProj TCFourierObstruction TCGroupGaugeObstruction

set_option linter.unusedSectionVars false

/-! ### Part 1: Commutative Von Neumann Regular Ring Reduction -/

section VNRReduction

/-- A commutative ring is (scalar) von Neumann regular if every element has a `{1}`-inverse. -/
def IsVonNeumannRegular (R : Type) [CommRing R] : Prop :=
  ∀ x : R, ∃ y : R, x * y * x = x

/-- `R`-valued tensor on open hypergraph legs `S`. -/
abbrev HNTensorR (R : Type) {L : Type} (Dom : L → Type) (S : Finset L) : Type :=
  LegAssign Dom S → R

/-- Sub-network tensor contraction over an arbitrary commutative ring `R`. -/
noncomputable def evalSubTNR {R : Type} [CommRing R] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorR R Dom (inc e))
    (A : Finset E) (O : Finset L) : HNTensorR R Dom O :=
  fun x =>
    ∑ w : LegAssign Dom ((A.biUnion inc) \ O),
      ∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)

/-- Full contraction over an arbitrary commutative ring `R`. -/
noncomputable def evalFullTNR {R : Type} [CommRing R] {E L : Type} [Fintype E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorR R Dom (inc e)) (O : Finset L) : HNTensorR R Dom O :=
  evalSubTNR inc T Finset.univ O

/-- Hypergraph entailment over an arbitrary commutative ring `R`. -/
def HyperTNEntailsR (R : Type) [CommRing R] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorR R Dom (inc e)),
    (∀ p ∈ Prem, evalSubTNR inc T₁ p.1 p.2 = evalSubTNR inc T₂ p.1 p.2) →
    evalFullTNR inc T₁ ∅ = evalFullTNR inc T₂ ∅

/-- Over a field `K`, `evalSubTNR` coincides identically with `evalSubTNK`. -/
theorem evalSubTNR_eq_evalSubTNK {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (O : Finset L) :
    evalSubTNR inc T A O = evalSubTNK inc T A O := rfl

/-- Contractions commute with any ring homomorphism `φ : R →+* S`. -/
theorem evalSubTNR_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorR R Dom (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    evalSubTNR inc (fun e y => φ (T e y)) A O x = φ (evalSubTNR inc T A O x) := by
  unfold evalSubTNR
  rw [map_sum]
  apply Finset.sum_congr rfl; intro w _
  rw [map_prod]

/-- **HEADLINE THEOREM 1 (`vnr_hyperTNEntails_of_forall_field`):**
If an inverse-free hypergraph tensor-network entailment holds over EVERY field `K`, then it holds
over EVERY commutative unital von Neumann regular ring `R`. In particular, commutative VNR rings
cannot falsify any field-valid hypergraph implication. -/
theorem vnr_hyperTNEntails_of_forall_field {R : Type} [CommRing R]
    (hVNR : IsVonNeumannRegular R)
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hField : ∀ (K : Type) [Field K], HyperTNEntailsK K inc Prem) :
    HyperTNEntailsR R inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x₀
  by_contra hne
  let d : R := evalFullTNR inc T₁ ∅ x₀ - evalFullTNR inc T₂ ∅ x₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨y, hy⟩ := hVNR d
  let e : R := d * y
  have he_ne : e ≠ 0 := by
    intro he0
    apply hd
    calc d = d * y * d := hy.symm
      _ = e * d := rfl
      _ = 0 * d := by rw [he0]
      _ = 0 := zero_mul d
  have he_idem : e * e = e := by
    calc e * e = (d * y * d) * y := by ring
      _ = d * y := by rw [hy]
      _ = e := rfl
  let I : Ideal R := Ideal.span ({1 - e} : Set R)
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := by rw [htop]; trivial
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨u, hu⟩
    apply he_ne
    calc e = e * 1 := (mul_one e).symm
      _ = e * ((1 - e) * u) := by rw [← hu]
      _ = (e - e * e) * u := by ring
      _ = (e - e) * u := by rw [he_idem]
      _ = 0 := by ring
  obtain ⟨m, hm_max, hI_le⟩ := Ideal.exists_le_maximal I hI_ne_top
  have h1e_mem : 1 - e ∈ m := hI_le (Ideal.subset_span (Set.mem_singleton _))
  let _ : Ideal.IsMaximal m := hm_max
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let φ : R →+* (R ⧸ m) := Ideal.Quotient.mk m
  let T₁' : ∀ ev : E, HNTensorK (R ⧸ m) Dom (inc ev) := fun ev z => φ (T₁ ev z)
  let T₂' : ∀ ev : E, HNTensorK (R ⧸ m) Dom (inc ev) := fun ev z => φ (T₂ ev z)
  have hPrem' : ∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2 := by
    intro p hp
    funext x
    rw [← evalSubTNR_eq_evalSubTNK, ← evalSubTNR_eq_evalSubTNK,
        evalSubTNR_map, evalSubTNR_map, hPrem p hp]
  have hFull' := hField (R ⧸ m) Dom T₁' T₂' hPrem'
  have hval := congrFun hFull' x₀
  change evalFullTNR inc T₁' ∅ x₀ = evalFullTNR inc T₂' ∅ x₀ at hval
  unfold evalFullTNR at hval
  rw [evalSubTNR_map, evalSubTNR_map] at hval
  have hφd : φ d = 0 := by
    change φ (evalFullTNR inc T₁ ∅ x₀ - evalFullTNR inc T₂ ∅ x₀) = 0
    rw [map_sub, sub_eq_zero]
    exact hval
  have hφe : φ e = 0 := by
    change φ (d * y) = 0
    rw [map_mul, hφd, zero_mul]
  have hφ1e : φ (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h1e_mem
  have h10 : (1 : R ⧸ m) = 0 := by
    calc (1 : R ⧸ m) = φ 1 := (map_one φ).symm
      _ = φ ((1 - e) + e) := by ring_nf
      _ = φ (1 - e) + φ e := map_add φ _ _
      _ = 0 + 0 := by rw [hφ1e, hφe]
      _ = 0 := add_zero 0
  exact one_ne_zero h10

end VNRReduction

/-! ### Part 2: Exact Ghost Compression on Singleton Wires in Diamonds -/

section SingletonGhostCompression

/-- Helper: reindexing a `mergeSub` on a singleton `{i₀}` gives `Function.update`. -/
private lemma mergeSub_singleton_eq_update {k : ℕ} {I' : Fin k → Type}
    (i₀ : Fin k) (x : ∀ i : Fin k, I' i) (v : I' i₀) :
    mergeSub (I := I') {i₀} (fun i => cast (congrArg I' (Finset.mem_singleton.mp i.2).symm) v)
      (fun i => x i.val) = Function.update x i₀ v := by
  funext j
  unfold mergeSub
  by_cases hj : j = i₀
  · subst hj
    simp only [Finset.mem_singleton_self, ↓reduceDIte, Function.update_self]
    rfl
  · have hj' : j ∉ ({i₀} : Finset (Fin k)) := by simpa using hj
    simp only [hj', ↓reduceDIte, Function.update_of_ne hj]

/-- Equivalence between `∀ i : ({i₀} : Finset (Fin k)), α i.val` and `α i₀`. -/
private def piSingletonEquiv {k : ℕ} {α : Fin k → Type} (i₀ : Fin k) :
    (∀ i : ({i₀} : Finset (Fin k)), α i.val) ≃ α i₀ where
  toFun f := f ⟨i₀, Finset.mem_singleton_self i₀⟩
  invFun v i := cast (congrArg α (Finset.mem_singleton.mp i.2).symm) v
  left_inv f := by
    funext ⟨j, hj⟩
    have hji : j = i₀ := Finset.mem_singleton.mp hj
    subst hji; rfl
  right_inv v := rfl

/-- Extract the clean `Function.update` form of `tw.hX₁` on a singleton wire `{i₀} ∈ ℱ`. -/
private lemma singleton_hX₁ {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (i₀ : Fin k) (hSingle : {i₀} ∈ ℱ)
    (a : tw.A₁) (x : ∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) :
    tw.W₂ (Function.update x i₀ (Sum.inr (Sum.inr a))) =
      ∑ y : tw.I i₀, tw.B₁Core i₀ a y * tw.W₁ (Function.update x i₀ (Sum.inl y)) := by
  have h := tw.hX₁ {i₀} hSingle a (fun i => x i.val)
  have hR : mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) {i₀}
      (fun _ => Sum.inr (Sum.inr a)) (fun i => x i.val) =
      Function.update x i₀ (Sum.inr (Sum.inr a)) := by
    funext j; unfold mergeSub
    by_cases hj : j = i₀
    · subst hj; simp
    · have hj' : j ∉ ({i₀} : Finset (Fin k)) := by simpa using hj
      simp [hj', Function.update_of_ne hj]
  rw [hR] at h
  rw [← h]
  let e := piSingletonEquiv (α := tw.I) i₀
  rw [← Equiv.sum_comp e.symm]
  apply Finset.sum_congr rfl; intro y _
  have hprod : (∏ i : ({i₀} : Finset (Fin k)), tw.B₁Core i.val a (e.symm y i)) =
      tw.B₁Core i₀ a y := by
    have huniv : (Finset.univ : Finset ↥({i₀} : Finset (Fin k))) =
        {⟨i₀, Finset.mem_singleton_self i₀⟩} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hj
    rw [huniv, Finset.prod_singleton]
    rfl
  have hupd : mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) {i₀}
      (fun i => Sum.inl (e.symm y i)) (fun i => x i.val) =
      Function.update x i₀ (Sum.inl y) := by
    funext j; unfold mergeSub
    by_cases hj : j = i₀
    · subst hj; simp [e, piSingletonEquiv]
    · have hj' : j ∉ ({i₀} : Finset (Fin k)) := by simpa using hj
      simp [hj', Function.update_of_ne hj]
  rw [hprod, hupd]

/-- Extract the clean `Function.update` form of `tw.hX₂` on a singleton wire `{i₀} ∈ ℱ`. -/
private lemma singleton_hX₂ {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (i₀ : Fin k) (hSingle : {i₀} ∈ ℱ)
    (b : tw.A₂) (x : ∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) :
    tw.W₁ (Function.update x i₀ (Sum.inr (Sum.inl b))) =
      ∑ y : tw.I i₀, tw.B₂Core i₀ b y * tw.W₂ (Function.update x i₀ (Sum.inl y)) := by
  have h := tw.hX₂ {i₀} hSingle b (fun i => x i.val)
  have hL : mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) {i₀}
      (fun _ => Sum.inr (Sum.inl b)) (fun i => x i.val) =
      Function.update x i₀ (Sum.inr (Sum.inl b)) := by
    funext j; unfold mergeSub
    by_cases hj : j = i₀
    · subst hj; simp
    · have hj' : j ∉ ({i₀} : Finset (Fin k)) := by simpa using hj
      simp [hj', Function.update_of_ne hj]
  rw [hL] at h
  rw [h]
  let e := piSingletonEquiv (α := tw.I) i₀
  rw [← Equiv.sum_comp e.symm]
  apply Finset.sum_congr rfl; intro y _
  have hprod : (∏ i : ({i₀} : Finset (Fin k)), tw.B₂Core i.val b (e.symm y i)) =
      tw.B₂Core i₀ b y := by
    have huniv : (Finset.univ : Finset ↥({i₀} : Finset (Fin k))) =
        {⟨i₀, Finset.mem_singleton_self i₀⟩} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hj
    rw [huniv, Finset.prod_singleton]
    rfl
  have hupd : mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) {i₀}
      (fun i => Sum.inl (e.symm y i)) (fun i => x i.val) =
      Function.update x i₀ (Sum.inl y) := by
    funext j; unfold mergeSub
    by_cases hj : j = i₀
    · subst hj; simp [e, piSingletonEquiv]
    · have hj' : j ∉ ({i₀} : Finset (Fin k)) := by simpa using hj
      simp [hj', Function.update_of_ne hj]
  rw [hprod, hupd]

/-- Projection kernel on a single wire `i₀` built from `{1}`-inverses `G₁, G₂` of `B₁Core i₀, B₂Core i₀`. -/
private def wireProjOp {I₀ A₂ A₁ : Type} [Fintype I₀] [DecidableEq I₀]
    (M₁ : Matrix A₁ I₀ ℝ) (G₁ : Matrix I₀ A₁ ℝ)
    (M₂ : Matrix A₂ I₀ ℝ) (G₂ : Matrix I₀ A₂ ℝ) :
    (I₀ ⊕ A₂ ⊕ A₁) → (I₀ ⊕ A₂ ⊕ A₁) → ℝ
  | Sum.inl y, Sum.inl y' => if y' = y then 1 else 0
  | Sum.inr (Sum.inl b), Sum.inr (Sum.inl b') => (M₂ * G₂) b b'
  | Sum.inr (Sum.inr a), Sum.inr (Sum.inr a') => (M₁ * G₁) a a'
  | _, _ => 0

private lemma applyWireProj_inl {k : ℕ} {I : Fin k → Type} {A₂ A₁ : Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [Fintype A₂] [Fintype A₁]
    (i₀ : Fin k) (M₁ : Matrix A₁ (I i₀) ℝ) (G₁ : Matrix (I i₀) A₁ ℝ)
    (M₂ : Matrix A₂ (I i₀) ℝ) (G₂ : Matrix (I i₀) A₂ ℝ)
    (W : (∀ i : Fin k, I i ⊕ A₂ ⊕ A₁) → ℝ)
    (x : ∀ i : Fin k, I i ⊕ A₂ ⊕ A₁) (y : I i₀) (hx : x i₀ = Sum.inl y) :
    (∑ z : (I i₀ ⊕ A₂ ⊕ A₁), wireProjOp M₁ G₁ M₂ G₂ (x i₀) z * W (Function.update x i₀ z)) =
      W x := by
  rw [hx, Finset.sum_eq_single (Sum.inl y)]
  · have hupd : Function.update x i₀ (Sum.inl y) = x := by
      rw [← hx, Function.update_eq_self]
    simp [wireProjOp, hupd]
  · intro z _ hne
    cases z with
    | inl y' =>
      have hy' : y' ≠ y := fun h => hne (by rw [h])
      simp [wireProjOp, hy']
    | inr r => cases r <;> simp [wireProjOp]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma applyWireProj_v {k : ℕ} {I : Fin k → Type} {A₂ A₁ : Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [Fintype A₂] [Fintype A₁]
    (i₀ : Fin k) (M₁ : Matrix A₁ (I i₀) ℝ) (G₁ : Matrix (I i₀) A₁ ℝ)
    (M₂ : Matrix A₂ (I i₀) ℝ) (G₂ : Matrix (I i₀) A₂ ℝ)
    (W : (∀ i : Fin k, I i ⊕ A₂ ⊕ A₁) → ℝ)
    (x : ∀ i : Fin k, I i ⊕ A₂ ⊕ A₁) (a : A₁) (hx : x i₀ = Sum.inr (Sum.inr a)) :
    (∑ z : (I i₀ ⊕ A₂ ⊕ A₁), wireProjOp M₁ G₁ M₂ G₂ (x i₀) z * W (Function.update x i₀ z)) =
      ∑ a' : A₁, (M₁ * G₁) a a' * W (Function.update x i₀ (Sum.inr (Sum.inr a'))) := by
  rw [hx, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [wireProjOp]

private lemma applyWireProj_u {k : ℕ} {I : Fin k → Type} {A₂ A₁ : Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [Fintype A₂] [Fintype A₁]
    (i₀ : Fin k) (M₁ : Matrix A₁ (I i₀) ℝ) (G₁ : Matrix (I i₀) A₁ ℝ)
    (M₂ : Matrix A₂ (I i₀) ℝ) (G₂ : Matrix (I i₀) A₂ ℝ)
    (W : (∀ i : Fin k, I i ⊕ A₂ ⊕ A₁) → ℝ)
    (x : ∀ i : Fin k, I i ⊕ A₂ ⊕ A₁) (b : A₂) (hx : x i₀ = Sum.inr (Sum.inl b)) :
    (∑ z : (I i₀ ⊕ A₂ ⊕ A₁), wireProjOp M₁ G₁ M₂ G₂ (x i₀) z * W (Function.update x i₀ z)) =
      ∑ b' : A₂, (M₂ * G₂) b b' * W (Function.update x i₀ (Sum.inr (Sum.inl b'))) := by
  rw [hx, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [wireProjOp]

/-- A `SplitBoxTwin` has **compressed ghosts** on wire `i₀` if BOTH `W₁` and `W₂` annihilate
`ker(B₁Core i₀^T)` on `v`-ghosts and `ker(B₂Core i₀^T)` on `u`-ghosts. -/
def GhostsCompressedAt {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (i₀ : Fin k) : Prop :=
  (∀ (v : tw.A₁ → ℝ), (∀ y : tw.I i₀, ∑ a : tw.A₁, v a * tw.B₁Core i₀ a y = 0) →
    ∀ x : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁),
      (∑ a : tw.A₁, v a * tw.W₁ (Function.update x i₀ (Sum.inr (Sum.inr a)))) = 0 ∧
      (∑ a : tw.A₁, v a * tw.W₂ (Function.update x i₀ (Sum.inr (Sum.inr a)))) = 0) ∧
  (∀ (u : tw.A₂ → ℝ), (∀ y : tw.I i₀, ∑ b : tw.A₂, u b * tw.B₂Core i₀ b y = 0) →
    ∀ x : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁),
      (∑ b : tw.A₂, u b * tw.W₁ (Function.update x i₀ (Sum.inr (Sum.inl b)))) = 0 ∧
      (∑ b : tw.A₂, u b * tw.W₂ (Function.update x i₀ (Sum.inr (Sum.inl b)))) = 0)

/-- **Exact Single-Wire Ghost Compression:** given `{i₀} ∈ ℱ`, compress BOTH sinks of `tw` on wire
`i₀` via `{1}`-inverse projections of `B₁Core i₀` and `B₂Core i₀`, preserving the cores, all
premise identities, and both targets identically. -/
noncomputable def compressSingleton {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (i₀ : Fin k) (hSingle : {i₀} ∈ ℱ) : SplitBoxTwin k ℱ :=
  let M₁ : Matrix tw.A₁ (tw.I i₀) ℝ := Matrix.of (tw.B₁Core i₀)
  let M₂ : Matrix tw.A₂ (tw.I i₀) ℝ := Matrix.of (tw.B₂Core i₀)
  let G₁ : Matrix (tw.I i₀) tw.A₁ ℝ := Classical.choose (exists_generalized_inverse M₁)
  let hG₁ : M₁ * G₁ * M₁ = M₁ := Classical.choose_spec (exists_generalized_inverse M₁)
  let G₂ : Matrix (tw.I i₀) tw.A₂ ℝ := Classical.choose (exists_generalized_inverse M₂)
  let hG₂ : M₂ * G₂ * M₂ = M₂ := Classical.choose_spec (exists_generalized_inverse M₂)
  let P := wireProjOp M₁ G₁ M₂ G₂
  let W₁' : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ :=
    fun x => ∑ z : (tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁), P (x i₀) z * tw.W₁ (Function.update x i₀ z)
  let W₂' : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ :=
    fun x => ∑ z : (tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁), P (x i₀) z * tw.W₂ (Function.update x i₀ z)
  { A₁ := tw.A₁
    A₂ := tw.A₂
    I := tw.I
    p₁ := tw.p₁
    p₂ := tw.p₂
    B₁Core := tw.B₁Core
    B₂Core := tw.B₂Core
    W₁ := W₁'
    W₂ := W₂'
    hK := tw.hK
    hX₁ := fun S hS a bR => by
      by_cases hi₀ : i₀ ∈ S
      · have hL : (∑ bS : (∀ i : S, tw.I i), (∏ i : S, tw.B₁Core i.val a (bS i)) *
            W₁' (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR)) =
          ∑ bS : (∀ i : S, tw.I i), (∏ i : S, tw.B₁Core i.val a (bS i)) *
            tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR) := by
          apply Finset.sum_congr rfl; intro bS _
          congr 1
          exact applyWireProj_inl i₀ M₁ G₁ M₂ G₂ tw.W₁ _ (bS ⟨i₀, hi₀⟩) (by simp [mergeSub, hi₀])
        have hR : W₂' (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inr a)) bR) =
            tw.W₂ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inr a)) bR) := by
          let x₀ := mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inr a)) bR
          have hx₀ : x₀ i₀ = Sum.inr (Sum.inr a) := by simp [x₀, mergeSub, hi₀]
          change ∑ z, P (x₀ i₀) z * tw.W₂ (Function.update x₀ i₀ z) = tw.W₂ x₀
          rw [applyWireProj_v i₀ M₁ G₁ M₂ G₂ tw.W₂ x₀ a hx₀]
          have hstep : ∀ a' : tw.A₁, tw.W₂ (Function.update x₀ i₀ (Sum.inr (Sum.inr a'))) =
              ∑ y : tw.I i₀, M₁ a' y * tw.W₁ (Function.update x₀ i₀ (Sum.inl y)) :=
            fun a' => singleton_hX₁ tw i₀ hSingle a' x₀
          simp_rw [hstep, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hcollapse : ∀ y : tw.I i₀,
              (∑ a' : tw.A₁, (M₁ * G₁) a a' * (M₁ a' y * tw.W₁ (Function.update x₀ i₀ (Sum.inl y)))) =
              M₁ a y * tw.W₁ (Function.update x₀ i₀ (Sum.inl y)) := by
            intro y
            have hm : (∑ a' : tw.A₁, (M₁ * G₁) a a' * M₁ a' y) = M₁ a y := by
              have h := congrFun (congrFun hG₁ a) y
              simpa [Matrix.mul_apply] using h
            calc (∑ a' : tw.A₁, (M₁ * G₁) a a' * (M₁ a' y * tw.W₁ (Function.update x₀ i₀ (Sum.inl y))))
                = (∑ a' : tw.A₁, (M₁ * G₁) a a' * M₁ a' y) * tw.W₁ (Function.update x₀ i₀ (Sum.inl y)) := by
                  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a' _; ring
              _ = M₁ a y * tw.W₁ (Function.update x₀ i₀ (Sum.inl y)) := by rw [hm]
          simp_rw [hcollapse]
          have hback := (singleton_hX₁ tw i₀ hSingle a x₀).symm
          have hupd : Function.update x₀ i₀ (Sum.inr (Sum.inr a)) = x₀ := by
            rw [← hx₀, Function.update_eq_self]
          rw [hupd] at hback
          exact hback
        rw [hL, hR, tw.hX₁ S hS a bR]
      · have hi₀c : i₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩
        have hupdL : ∀ (bS : ∀ i : S, tw.I i) (z : tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            Function.update (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR) i₀ z =
            mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i))
              (Function.update bR ⟨i₀, hi₀c⟩ z) := by
          intro bS z; funext j; unfold mergeSub
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · by_cases hjS : j ∈ S
            · simp [hj, hjS]
            · simp only [Function.update_of_ne hj, hjS, ↓reduceDIte]
              have hne' : (⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩⟩ : ↥(Finset.univ \ S)) ≠
                  ⟨i₀, hi₀c⟩ := fun h => hj (congrArg Subtype.val h)
              simp [Function.update_of_ne hne']
        have hupdR : ∀ (z : tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            Function.update (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inr a)) bR) i₀ z =
            mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inr a))
              (Function.update bR ⟨i₀, hi₀c⟩ z) := by
          intro z; funext j; unfold mergeSub
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · by_cases hjS : j ∈ S
            · simp [hj, hjS]
            · simp only [Function.update_of_ne hj, hjS, ↓reduceDIte]
              have hne' : (⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩⟩ : ↥(Finset.univ \ S)) ≠
                  ⟨i₀, hi₀c⟩ := fun h => hj (congrArg Subtype.val h)
              simp [Function.update_of_ne hne']
        have hAtL : ∀ bS : (∀ i : S, tw.I i),
            mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR i₀ =
            bR ⟨i₀, hi₀c⟩ := fun _ => by simp [mergeSub, hi₀]
        have hAtR : mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inr a)) bR i₀ =
            bR ⟨i₀, hi₀c⟩ := by simp [mergeSub, hi₀]
        dsimp only [W₁', W₂']
        simp_rw [hAtL, hAtR, hupdL, hupdR, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _
        rw [← tw.hX₁ S hS a (Function.update bR ⟨i₀, hi₀c⟩ z), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro bS _; ring
    hX₂ := fun S hS b bR => by
      by_cases hi₀ : i₀ ∈ S
      · have hR : (∑ bS : (∀ i : S, tw.I i), (∏ i : S, tw.B₂Core i.val b (bS i)) *
            W₂' (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR)) =
          ∑ bS : (∀ i : S, tw.I i), (∏ i : S, tw.B₂Core i.val b (bS i)) *
            tw.W₂ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR) := by
          apply Finset.sum_congr rfl; intro bS _
          congr 1
          exact applyWireProj_inl i₀ M₁ G₁ M₂ G₂ tw.W₂ _ (bS ⟨i₀, hi₀⟩) (by simp [mergeSub, hi₀])
        have hL : W₁' (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b)) bR) =
            tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b)) bR) := by
          let x₀ := mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b)) bR
          have hx₀ : x₀ i₀ = Sum.inr (Sum.inl b) := by simp [x₀, mergeSub, hi₀]
          change ∑ z, P (x₀ i₀) z * tw.W₁ (Function.update x₀ i₀ z) = tw.W₁ x₀
          rw [applyWireProj_u i₀ M₁ G₁ M₂ G₂ tw.W₁ x₀ b hx₀]
          have hstep : ∀ b' : tw.A₂, tw.W₁ (Function.update x₀ i₀ (Sum.inr (Sum.inl b'))) =
              ∑ y : tw.I i₀, M₂ b' y * tw.W₂ (Function.update x₀ i₀ (Sum.inl y)) :=
            fun b' => singleton_hX₂ tw i₀ hSingle b' x₀
          simp_rw [hstep, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hcollapse : ∀ y : tw.I i₀,
              (∑ b' : tw.A₂, (M₂ * G₂) b b' * (M₂ b' y * tw.W₂ (Function.update x₀ i₀ (Sum.inl y)))) =
              M₂ b y * tw.W₂ (Function.update x₀ i₀ (Sum.inl y)) := by
            intro y
            have hm : (∑ b' : tw.A₂, (M₂ * G₂) b b' * M₂ b' y) = M₂ b y := by
              have h := congrFun (congrFun hG₂ b) y
              simpa [Matrix.mul_apply] using h
            calc (∑ b' : tw.A₂, (M₂ * G₂) b b' * (M₂ b' y * tw.W₂ (Function.update x₀ i₀ (Sum.inl y))))
                = (∑ b' : tw.A₂, (M₂ * G₂) b b' * M₂ b' y) * tw.W₂ (Function.update x₀ i₀ (Sum.inl y)) := by
                  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b' _; ring
              _ = M₂ b y * tw.W₂ (Function.update x₀ i₀ (Sum.inl y)) := by rw [hm]
          simp_rw [hcollapse]
          have hback := (singleton_hX₂ tw i₀ hSingle b x₀).symm
          have hupd : Function.update x₀ i₀ (Sum.inr (Sum.inl b)) = x₀ := by
            rw [← hx₀, Function.update_eq_self]
          rw [hupd] at hback
          exact hback
        rw [hL, hR, tw.hX₂ S hS b bR]
      · have hi₀c : i₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩
        have hupdR : ∀ (bS : ∀ i : S, tw.I i) (z : tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            Function.update (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR) i₀ z =
            mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i))
              (Function.update bR ⟨i₀, hi₀c⟩ z) := by
          intro bS z; funext j; unfold mergeSub
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · by_cases hjS : j ∈ S
            · simp [hj, hjS]
            · simp only [Function.update_of_ne hj, hjS, ↓reduceDIte]
              have hne' : (⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩⟩ : ↥(Finset.univ \ S)) ≠
                  ⟨i₀, hi₀c⟩ := fun h => hj (congrArg Subtype.val h)
              simp [Function.update_of_ne hne']
        have hupdL : ∀ (z : tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            Function.update (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b)) bR) i₀ z =
            mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b))
              (Function.update bR ⟨i₀, hi₀c⟩ z) := by
          intro z; funext j; unfold mergeSub
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · by_cases hjS : j ∈ S
            · simp [hj, hjS]
            · simp only [Function.update_of_ne hj, hjS, ↓reduceDIte]
              have hne' : (⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩⟩ : ↥(Finset.univ \ S)) ≠
                  ⟨i₀, hi₀c⟩ := fun h => hj (congrArg Subtype.val h)
              simp [Function.update_of_ne hne']
        have hAtR : ∀ bS : (∀ i : S, tw.I i),
            mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR i₀ =
            bR ⟨i₀, hi₀c⟩ := fun _ => by simp [mergeSub, hi₀]
        have hAtL : mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b)) bR i₀ =
            bR ⟨i₀, hi₀c⟩ := by simp [mergeSub, hi₀]
        dsimp only [W₁', W₂']
        simp_rw [hAtL, hAtR, hupdL, hupdR, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _
        rw [tw.hX₂ S hS b (Function.update bR ⟨i₀, hi₀c⟩ z), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro bS _; ring
    hT := by
      have h1 : ∀ b : (∀ i : Fin k, tw.I i), W₁' (fun i => Sum.inl (b i)) = tw.W₁ (fun i => Sum.inl (b i)) :=
        fun b => applyWireProj_inl i₀ M₁ G₁ M₂ G₂ tw.W₁ _ (b i₀) rfl
      have h2 : ∀ b : (∀ i : Fin k, tw.I i), W₂' (fun i => Sum.inl (b i)) = tw.W₂ (fun i => Sum.inl (b i)) :=
        fun b => applyWireProj_inl i₀ M₁ G₁ M₂ G₂ tw.W₂ _ (b i₀) rfl
      simpa [h1, h2] using tw.hT }

/-- Compressing on singleton wire `i₀` forces BOTH sinks to annihilate `ker(B₁Core i₀^T)` on
`v`-ghosts and `ker(B₂Core i₀^T)` on `u`-ghosts. -/
theorem compressSingleton_compressed {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (i₀ : Fin k) (hSingle : {i₀} ∈ ℱ) :
    GhostsCompressedAt (compressSingleton tw i₀ hSingle) i₀ := by
  dsimp only [GhostsCompressedAt, compressSingleton]
  let M₁ : Matrix tw.A₁ (tw.I i₀) ℝ := Matrix.of (tw.B₁Core i₀)
  let M₂ : Matrix tw.A₂ (tw.I i₀) ℝ := Matrix.of (tw.B₂Core i₀)
  let G₁ : Matrix (tw.I i₀) tw.A₁ ℝ := Classical.choose (exists_generalized_inverse M₁)
  let G₂ : Matrix (tw.I i₀) tw.A₂ ℝ := Classical.choose (exists_generalized_inverse M₂)
  constructor
  · intro v hv x
    have hfor : ∀ (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ),
        (∑ a : tw.A₁, v a *
          (∑ z : (tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            wireProjOp M₁ G₁ M₂ G₂ (Function.update x i₀ (Sum.inr (Sum.inr a)) i₀) z *
              W (Function.update (Function.update x i₀ (Sum.inr (Sum.inr a))) i₀ z))) = 0 := by
      intro W
      have hrew : ∀ a : tw.A₁,
          (∑ z : (tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            wireProjOp M₁ G₁ M₂ G₂ (Function.update x i₀ (Sum.inr (Sum.inr a)) i₀) z *
              W (Function.update (Function.update x i₀ (Sum.inr (Sum.inr a))) i₀ z)) =
          ∑ a' : tw.A₁, (M₁ * G₁) a a' * W (Function.update x i₀ (Sum.inr (Sum.inr a'))) := by
        intro a
        rw [applyWireProj_v i₀ M₁ G₁ M₂ G₂ W _ a (Function.update_self i₀ _ x)]
        apply Finset.sum_congr rfl; intro a' _
        rw [Function.update_idem]
      simp_rw [hrew, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro a' _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro y _
      calc (∑ a : tw.A₁, v a * (M₁ a y * G₁ y a' * W (Function.update x i₀ (Sum.inr (Sum.inr a')))))
          = (∑ a : tw.A₁, v a * tw.B₁Core i₀ a y) * (G₁ y a' * W (Function.update x i₀ (Sum.inr (Sum.inr a')))) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; simp [M₁]; ring
        _ = 0 * _ := by rw [hv y]
        _ = 0 := zero_mul _
    exact ⟨hfor tw.W₁, hfor tw.W₂⟩
  · intro u hu x
    have hfor : ∀ (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ),
        (∑ b : tw.A₂, u b *
          (∑ z : (tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            wireProjOp M₁ G₁ M₂ G₂ (Function.update x i₀ (Sum.inr (Sum.inl b)) i₀) z *
              W (Function.update (Function.update x i₀ (Sum.inr (Sum.inl b))) i₀ z))) = 0 := by
      intro W
      have hrew : ∀ b : tw.A₂,
          (∑ z : (tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            wireProjOp M₁ G₁ M₂ G₂ (Function.update x i₀ (Sum.inr (Sum.inl b)) i₀) z *
              W (Function.update (Function.update x i₀ (Sum.inr (Sum.inl b))) i₀ z)) =
          ∑ b' : tw.A₂, (M₂ * G₂) b b' * W (Function.update x i₀ (Sum.inr (Sum.inl b'))) := by
        intro b
        rw [applyWireProj_u i₀ M₁ G₁ M₂ G₂ W _ b (Function.update_self i₀ _ x)]
        apply Finset.sum_congr rfl; intro b' _
        rw [Function.update_idem]
      simp_rw [hrew, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro b' _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro y _
      calc (∑ b : tw.A₂, u b * (M₂ b y * G₂ y b' * W (Function.update x i₀ (Sum.inr (Sum.inl b')))))
          = (∑ b : tw.A₂, u b * tw.B₂Core i₀ b y) * (G₂ y b' * W (Function.update x i₀ (Sum.inr (Sum.inl b')))) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; simp [M₂]; ring
        _ = 0 * _ := by rw [hu y]
        _ = 0 := zero_mul _
    exact ⟨hfor tw.W₁, hfor tw.W₂⟩

/-- Compressing on wire `i₀` preserves ghost compression on every OTHER wire `i₁ ≠ i₀`. -/
theorem compressSingleton_preserves {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (i₀ i₁ : Fin k) (hSingle : {i₀} ∈ ℱ) (hne : i₁ ≠ i₀)
    (hcomp : GhostsCompressedAt tw i₁) :
    GhostsCompressedAt (compressSingleton tw i₀ hSingle) i₁ := by
  dsimp only [GhostsCompressedAt, compressSingleton]
  let M₁ : Matrix tw.A₁ (tw.I i₀) ℝ := Matrix.of (tw.B₁Core i₀)
  let M₂ : Matrix tw.A₂ (tw.I i₀) ℝ := Matrix.of (tw.B₂Core i₀)
  let G₁ : Matrix (tw.I i₀) tw.A₁ ℝ := Classical.choose (exists_generalized_inverse M₁)
  let G₂ : Matrix (tw.I i₀) tw.A₂ ℝ := Classical.choose (exists_generalized_inverse M₂)
  constructor
  · intro v hv x
    have hstep : ∀ (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ),
        (∀ y, ∑ a : tw.A₁, v a * W (Function.update y i₁ (Sum.inr (Sum.inr a))) = 0) →
        (∑ a : tw.A₁, v a *
          (∑ z : (tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            wireProjOp M₁ G₁ M₂ G₂ (Function.update x i₁ (Sum.inr (Sum.inr a)) i₀) z *
              W (Function.update (Function.update x i₁ (Sum.inr (Sum.inr a))) i₀ z))) = 0 := by
      intro W hW
      have hcomm : ∀ a z,
          Function.update (Function.update x i₁ (Sum.inr (Sum.inr a))) i₀ z =
          Function.update (Function.update x i₀ z) i₁ (Sum.inr (Sum.inr a)) :=
        fun a z => Function.update_comm hne _ _ x
      simp_rw [Function.update_of_ne hne.symm, hcomm, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro z _
      calc (∑ a : tw.A₁, v a * (wireProjOp M₁ G₁ M₂ G₂ (x i₀) z *
              W (Function.update (Function.update x i₀ z) i₁ (Sum.inr (Sum.inr a)))))
          = wireProjOp M₁ G₁ M₂ G₂ (x i₀) z *
              (∑ a : tw.A₁, v a * W (Function.update (Function.update x i₀ z) i₁ (Sum.inr (Sum.inr a)))) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
        _ = wireProjOp M₁ G₁ M₂ G₂ (x i₀) z * 0 := by rw [hW (Function.update x i₀ z)]
        _ = 0 := mul_zero _
    exact ⟨hstep tw.W₁ (fun y => (hcomp.1 v hv y).1), hstep tw.W₂ (fun y => (hcomp.1 v hv y).2)⟩
  · intro u hu x
    have hstep : ∀ (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ),
        (∀ y, ∑ b : tw.A₂, u b * W (Function.update y i₁ (Sum.inr (Sum.inl b))) = 0) →
        (∑ b : tw.A₂, u b *
          (∑ z : (tw.I i₀ ⊕ tw.A₂ ⊕ tw.A₁),
            wireProjOp M₁ G₁ M₂ G₂ (Function.update x i₁ (Sum.inr (Sum.inl b)) i₀) z *
              W (Function.update (Function.update x i₁ (Sum.inr (Sum.inl b))) i₀ z))) = 0 := by
      intro W hW
      have hcomm : ∀ b z,
          Function.update (Function.update x i₁ (Sum.inr (Sum.inl b))) i₀ z =
          Function.update (Function.update x i₀ z) i₁ (Sum.inr (Sum.inl b)) :=
        fun b z => Function.update_comm hne _ _ x
      simp_rw [Function.update_of_ne hne.symm, hcomm, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro z _
      calc (∑ b : tw.A₂, u b * (wireProjOp M₁ G₁ M₂ G₂ (x i₀) z *
              W (Function.update (Function.update x i₀ z) i₁ (Sum.inr (Sum.inl b)))))
          = wireProjOp M₁ G₁ M₂ G₂ (x i₀) z *
              (∑ b : tw.A₂, u b * W (Function.update (Function.update x i₀ z) i₁ (Sum.inr (Sum.inl b)))) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
        _ = wireProjOp M₁ G₁ M₂ G₂ (x i₀) z * 0 := by rw [hW (Function.update x i₀ z)]
        _ = 0 := mul_zero _
    exact ⟨hstep tw.W₁ (fun y => (hcomp.2 u hu y).1), hstep tw.W₂ (fun y => (hcomp.2 u hu y).2)⟩

/-- **HEADLINE THEOREM 2 (`exists_allSingletons_compressed` — Exact Ghost Compression
on ALL Singleton Wires):**
Any `SplitBoxTwin k ℱ` can be compressed simultaneously on EVERY singleton wire `i` with `{i} ∈ ℱ`
(in particular wires `0` and `1` of `99aacc86`, `a89ae8c6`, `e9acca86`), with the exact same cores
and anchors, eliminating all private ghost freedom on every singleton wire. -/
theorem exists_allSingletons_compressed {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) :
    ∃ tw' : SplitBoxTwin k ℱ, ∀ i : Fin k, {i} ∈ ℱ → GhostsCompressedAt tw' i := by
  suffices h : ∀ (S : Finset (Fin k)), (∀ i ∈ S, {i} ∈ ℱ) →
      ∃ tw' : SplitBoxTwin k ℱ, ∀ i ∈ S, GhostsCompressedAt tw' i by
    obtain ⟨tw', htw'⟩ := h (Finset.univ.filter (fun i : Fin k => {i} ∈ ℱ)) (fun i hi => (Finset.mem_filter.mp hi).2)
    exact ⟨tw', fun i hi => htw' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨tw, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert i₀ S hi₀ ih =>
    intro hS
    have hSingle : {i₀} ∈ ℱ := hS i₀ (Finset.mem_insert_self i₀ S)
    obtain ⟨tw₁, htw₁⟩ := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    refine ⟨compressSingleton tw₁ i₀ hSingle, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with hiEq | hiS
    · rw [hiEq]; exact compressSingleton_compressed tw₁ i₀ hSingle
    · have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hiS)
      exact compressSingleton_preserves tw₁ i₀ i hSingle hne (htw₁ i hiS)

end SingletonGhostCompression

/-! ### Part 3: Symmetric Diamond Wire-Uniformity & Sink-Symmetry WLOG Reduction -/

section SymmetricDiamondUniformWLOG

/-- A diamond hypergraph `ℱ` is `S_k`-symmetric if it is invariant under wire permutations. -/
def IsSymDiamondFam {k : ℕ} (ℱ : Finset (Finset (Fin k))) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)), S ∈ ℱ → S.map σ.toEmbedding ∈ ℱ

/-- Signed diamond identifiability restricted to **wire-uniform cores** (`B₁, B₂ : I_A → J → ℝ`
identical across all `k` wires) and **fully `S_k`-symmetric sinks** (`W_m (y ∘ σ) = W_m y`). -/
def UniformSymDiamondIdentifiable (k : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  ∀ (I_A : Type) [Fintype I_A] [DecidableEq I_A]
    (J : Type) [Fintype J] [DecidableEq J]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : I_A → J → ℝ)
    (W₁ W₂ : (Fin k → J) → ℝ),
    (∀ (σ : Equiv.Perm (Fin k)) (y : Fin k → J), W₁ (y ∘ σ) = W₁ y) →
    (∀ (σ : Equiv.Perm (Fin k)) (y : Fin k → J), W₂ (y ∘ σ) = W₂ y) →
    (∀ y : Fin k → J, signedK (I := fun _ => J) p₁ (fun _ => B₁) y = signedK (I := fun _ => J) p₂ (fun _ => B₂) y) →
    (∀ S ∈ ℱ, ∀ a yR, signedXS (I := fun _ => J) (fun _ => B₁) W₁ S a yR = signedXS (I := fun _ => J) (fun _ => B₂) W₂ S a yR) →
    signedT (I := fun _ => J) p₁ (fun _ => B₁) W₁ = signedT (I := fun _ => J) p₂ (fun _ => B₂) W₂

/-- Boolean sign `true ↦ +1`, `false ↦ -1`. -/
private def bsgn (b : Bool) : ℝ := if b then 1 else -1

/-- Core sign-averaging identity: summing `(∏ i, sgn (ε i)) * (∏ j, sgn (ε (c j)))` over
`ε : Fin k → Bool` selects bijective color maps `c : Fin k → Fin k` with factor `2^k`. -/
private lemma sum_sign_color_select {k : ℕ} (c : Fin k → Fin k) :
    (∑ ε : Fin k → Bool, (∏ i : Fin k, bsgn (ε i)) * (∏ j : Fin k, bsgn (ε (c j)))) =
      if Function.Bijective c then (2 : ℝ) ^ k else 0 := by
  have hprod : ∀ ε : Fin k → Bool,
      (∏ i : Fin k, bsgn (ε i)) * (∏ j : Fin k, bsgn (ε (c j))) =
      ∏ i : Fin k, bsgn (ε i) ^ (1 + (Finset.univ.filter (fun j : Fin k => c j = i)).card) := by
    intro ε
    have hfib : (∏ j : Fin k, bsgn (ε (c j))) =
        ∏ i : Fin k, bsgn (ε i) ^ (Finset.univ.filter (fun j : Fin k => c j = i)).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.prod_congr rfl; intro i _
      calc (∏ j ∈ Finset.univ.filter (fun j => c j = i), bsgn (ε (c j)))
          = ∏ _j ∈ Finset.univ.filter (fun j => c j = i), bsgn (ε i) := by
            apply Finset.prod_congr rfl; intro j hj
            rw [(Finset.mem_filter.mp hj).2]
        _ = bsgn (ε i) ^ (Finset.univ.filter (fun j => c j = i)).card := Finset.prod_const _
    rw [hfib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    rw [pow_add, pow_one]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    bsgn b ^ (1 + (Finset.univ.filter (fun j : Fin k => c j = i)).card))]
  by_cases hbij : Function.Bijective c
  · simp only [hbij, ↓reduceIte]
    have hcard : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => c j = i)).card = 1 := by
      intro i
      obtain ⟨j₀, hj₀⟩ := hbij.2 i
      have hset : Finset.univ.filter (fun j : Fin k => c j = i) = {j₀} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hbij.1 (h.trans hj₀.symm), fun h => h ▸ hj₀⟩
      rw [hset, Finset.card_singleton]
    simp_rw [hcard]
    have hterm : (∑ b : Bool, bsgn b ^ (1 + 1)) = (2 : ℝ) := by simp [bsgn]
    simp_rw [hterm]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hbij, ↓reduceIte]
    have hnotSurj : ¬ Function.Surjective c := fun hs => hbij ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    unfold Function.Surjective at hnotSurj
    push Not at hnotSurj
    rcases hnotSurj with ⟨i₀, hi₀⟩
    have hcard0 : (Finset.univ.filter (fun j : Fin k => c j = i₀)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; exact hi₀ j
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    rw [hcard0]; simp [bsgn]

/-- Extract the color-ordered tuple `b : ∀ i, I i` from a bijective-color tuple `y : Fin k → Σ i, I i`. -/
private noncomputable def extractColorTuple {k : ℕ} {I : Fin k → Type}
    (y : Fin k → Σ i : Fin k, I i) (h : Function.Bijective (fun j => (y j).1)) :
    ∀ i : Fin k, I i :=
  fun i => cast (congrArg I (Equiv.ofBijective_apply_symm_apply (fun j => (y j).1) h i))
    (y ((Equiv.ofBijective (fun j => (y j).1) h).symm i)).2

private lemma extractColorTuple_unique {k : ℕ} {I : Fin k → Type}
    (y : Fin k → Σ i : Fin k, I i) (σ : Equiv.Perm (Fin k)) (b : ∀ i : Fin k, I i)
    (hy : ∀ j : Fin k, y j = ⟨σ j, b (σ j)⟩) :
    ∃ (h : Function.Bijective (fun j => (y j).1)), extractColorTuple y h = b := by
  have hcol : (fun j => (y j).1) = σ := funext fun j => by rw [hy j]
  have hbij : Function.Bijective (fun j => (y j).1) := hcol ▸ σ.bijective
  refine ⟨hbij, ?_⟩
  funext i
  unfold extractColorTuple
  have hsymm : (Equiv.ofBijective (fun j => (y j).1) hbij).symm i = σ.symm i := by
    apply σ.injective
    have h1 : (y ((Equiv.ofBijective (fun j => (y j).1) hbij).symm i)).1 = i :=
      Equiv.ofBijective_apply_symm_apply (fun j => (y j).1) hbij i
    have h2 : (y ((Equiv.ofBijective (fun j => (y j).1) hbij).symm i)).1 =
        σ ((Equiv.ofBijective (fun j => (y j).1) hbij).symm i) := congrFun hcol _
    rw [← h2, h1, σ.apply_symm_apply]
  have hpair : y ((Equiv.ofBijective (fun j => (y j).1) hbij).symm i) = ⟨i, b i⟩ := by
    rw [hsymm, hy (σ.symm i), σ.apply_symm_apply]
  apply eq_of_heq
  exact (cast_heq _ _).trans (by rw [hpair])

private lemma extractColorTuple_spec {k : ℕ} {I : Fin k → Type}
    (y : Fin k → Σ i : Fin k, I i) (h : Function.Bijective (fun j => (y j).1)) (j : Fin k) :
    y j = ⟨(y j).1, extractColorTuple y h (y j).1⟩ := by
  let σ := Equiv.ofBijective (fun j => (y j).1) h
  have hsymm : σ.symm (y j).1 = j := σ.symm_apply_apply j
  cases hyj : y j with
  | mk c v =>
    have hc : (y j).1 = c := by rw [hyj]
    have hsymm' : σ.symm c = j := by rw [← hc]; exact hsymm
    congr 1
    apply eq_of_heq
    unfold extractColorTuple
    have h2 : (y (σ.symm c)).2 ≍ v := by rw [hsymm', hyj]
    exact ((cast_heq _ _).trans h2).symm

/-- **HEADLINE THEOREM 3 (`symmetric_diamond_uniform_sym_iff` — Wire-Uniformity & Sink-Symmetry
WLOG for Symmetric Diamonds):**
For EVERY `k ≥ 1` and EVERY `S_k`-symmetric diamond hypergraph `ℱ` (including `k = 11` `{3,7,10}`),
unrestricted signed-tensor identifiability is **equivalent** to identifiability over wire-uniform
cores and fully `S_k`-symmetric sinks. -/
theorem symmetric_diamond_uniform_sym_iff {k : ℕ}
    (ℱ : Finset (Finset (Fin k))) (hSym : IsSymDiamondFam ℱ) :
    SignedDiamondIdentifiable k ℱ ↔ UniformSymDiamondIdentifiable k ℱ := by
  constructor
  · intro hID I_A _ _ J _ _ p₁ p₂ B₁ B₂ W₁ W₂ _ _ hK hX
    exact hID I_A (fun _ => J) p₁ p₂ (fun _ => B₁) (fun _ => B₂) W₁ W₂ hK hX
  · intro hUnif
    by_contra hNotID
    unfold SignedDiamondIdentifiable at hNotID
    push Not at hNotID
    rcases hNotID with ⟨I_A, hfinA, hdecA, I, hfinI, hdecI, p₁, p₂, B₁, B₂, W₁, W₂, hK, hX, hT⟩
    let J : Type := Σ i : Fin k, I i
    let A' : Type := I_A × (Fin k → Bool)
    let p₁' : A' → ℝ := fun ae => ((2 : ℝ) ^ k)⁻¹ * (∏ i : Fin k, bsgn (ae.2 i)) * p₁ ae.1
    let p₂' : A' → ℝ := fun ae => ((2 : ℝ) ^ k)⁻¹ * (∏ i : Fin k, bsgn (ae.2 i)) * p₂ ae.1
    let B₁' : A' → J → ℝ := fun ae x => bsgn (ae.2 x.1) * B₁ x.1 ae.1 x.2
    let B₂' : A' → J → ℝ := fun ae x => bsgn (ae.2 x.1) * B₂ x.1 ae.1 x.2
    let W₁' : (Fin k → J) → ℝ := fun y =>
      if h : Function.Bijective (fun j => (y j).1) then
        ((Nat.factorial k : ℝ))⁻¹ * W₁ (extractColorTuple y h)
      else 0
    let W₂' : (Fin k → J) → ℝ := fun y =>
      if h : Function.Bijective (fun j => (y j).1) then
        ((Nat.factorial k : ℝ))⁻¹ * W₂ (extractColorTuple y h)
      else 0
    -- Symmetry of W₁' and W₂'
    have hW_sym : ∀ (W : (∀ i : Fin k, I i) → ℝ) (σ : Equiv.Perm (Fin k)) (y : Fin k → J),
        (if h : Function.Bijective (fun j => ((y ∘ σ) j).1) then
          ((Nat.factorial k : ℝ))⁻¹ * W (extractColorTuple (y ∘ σ) h) else 0) =
        (if h : Function.Bijective (fun j => (y j).1) then
          ((Nat.factorial k : ℝ))⁻¹ * W (extractColorTuple y h) else 0) := by
      intro W σ y
      by_cases h : Function.Bijective (fun j => (y j).1)
      · have hcomp : Function.Bijective (fun j => ((y ∘ σ) j).1) := h.comp σ.bijective
        rw [dite_eq_left_of_eq_true (eq_true hcomp), dite_eq_left_of_eq_true (eq_true h)]
        congr 2
        let τ := Equiv.ofBijective (fun j => (y j).1) h
        let b := extractColorTuple y h
        have hy : ∀ j, y j = ⟨τ j, b (τ j)⟩ := fun j => extractColorTuple_spec y h j
        obtain ⟨h', heq⟩ := extractColorTuple_unique (y ∘ σ) (σ.trans τ) b (fun j => by
          simpa [Function.comp] using hy (σ j))
        exact heq
      · have hcomp : ¬ Function.Bijective (fun j => ((y ∘ σ) j).1) := by
          intro hc
          have h1 : (fun j => (y j).1) = (fun j => ((y ∘ σ) j).1) ∘ σ.symm := by
            funext j; simp [Function.comp]
          exact h (h1 ▸ hc.comp σ.symm.bijective)
        rw [dite_eq_right_of_eq_false (eq_false hcomp), dite_eq_right_of_eq_false (eq_false h)]
    -- Helper: evaluate signedK on the uniform lift
    have hK_eval : ∀ (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (y : Fin k → J),
        signedK (fun ae : A' => ((2 : ℝ) ^ k)⁻¹ * (∏ i : Fin k, bsgn (ae.2 i)) * p ae.1)
          (fun _ ae x => bsgn (ae.2 x.1) * B x.1 ae.1 x.2) y =
        if h : Function.Bijective (fun j => (y j).1) then
          signedK p B (extractColorTuple y h)
        else 0 := by
      intro p B y
      unfold signedK
      rw [Fintype.sum_prod_type]
      have hfactor : ∀ (a : I_A) (ε : Fin k → Bool),
          ((2 : ℝ) ^ k)⁻¹ * (∏ i : Fin k, bsgn (ε i)) * p a *
            (∏ j : Fin k, bsgn (ε (y j).1) * B (y j).1 a (y j).2) =
          ((2 : ℝ) ^ k)⁻¹ *
            ((∏ i : Fin k, bsgn (ε i)) * (∏ j : Fin k, bsgn (ε (y j).1))) *
            (p a * ∏ j : Fin k, B (y j).1 a (y j).2) := by
        intro a ε; rw [Finset.prod_mul_distrib]; ring
      simp_rw [hfactor]
      rw [Finset.sum_comm]
      have hpull : (∑ ε : Fin k → Bool, ∑ a : I_A,
          ((2 : ℝ) ^ k)⁻¹ * ((∏ i : Fin k, bsgn (ε i)) * (∏ j : Fin k, bsgn (ε (y j).1))) *
            (p a * ∏ j : Fin k, B (y j).1 a (y j).2)) =
        ((2 : ℝ) ^ k)⁻¹ *
          (∑ ε : Fin k → Bool, (∏ i : Fin k, bsgn (ε i)) * (∏ j : Fin k, bsgn (ε (y j).1))) *
          (∑ a : I_A, p a * ∏ j : Fin k, B (y j).1 a (y j).2) := by
        calc (∑ ε : Fin k → Bool, ∑ a : I_A,
              ((2 : ℝ) ^ k)⁻¹ * ((∏ i : Fin k, bsgn (ε i)) * (∏ j : Fin k, bsgn (ε (y j).1))) *
                (p a * ∏ j : Fin k, B (y j).1 a (y j).2))
            = ∑ ε : Fin k → Bool,
                (((2 : ℝ) ^ k)⁻¹ * ((∏ i : Fin k, bsgn (ε i)) * (∏ j : Fin k, bsgn (ε (y j).1)))) *
                (∑ a : I_A, p a * ∏ j : Fin k, B (y j).1 a (y j).2) := by
              apply Finset.sum_congr rfl; intro ε _; rw [Finset.mul_sum]
          _ = (∑ ε : Fin k → Bool,
                ((2 : ℝ) ^ k)⁻¹ * ((∏ i : Fin k, bsgn (ε i)) * (∏ j : Fin k, bsgn (ε (y j).1)))) *
                (∑ a : I_A, p a * ∏ j : Fin k, B (y j).1 a (y j).2) := (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [← Finset.mul_sum]
      rw [hpull, sum_sign_color_select (fun j => (y j).1)]
      by_cases hbij : Function.Bijective (fun j => (y j).1)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hbij h), dite_eq_left_of_eq_true (eq_true hbij)]
        have h2k : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k = 1 := inv_mul_cancel₀ (by positivity)
        rw [h2k, one_mul]
        apply Finset.sum_congr rfl; intro a _
        congr 1
        let σ := Equiv.ofBijective (fun j => (y j).1) hbij
        have hy : ∀ j, y j = ⟨σ j, extractColorTuple y hbij (σ j)⟩ :=
          fun j => extractColorTuple_spec y hbij j
        have hrew : ∀ j : Fin k, B (y j).1 a (y j).2 = B (σ j) a (extractColorTuple y hbij (σ j)) := by
          intro j
          have := hy j
          generalize hxj : y j = x at this ⊢
          rcases x with ⟨c, v⟩
          cases this
          rfl
        simp_rw [hrew]
        exact Fintype.prod_equiv σ _ (fun i => B i a (extractColorTuple y hbij i)) (fun _ => rfl)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hbij), dite_eq_right_of_eq_false (eq_false hbij)]; ring
    -- Verify hK'
    have hK' : ∀ y : Fin k → J, signedK (I := fun _ => J) p₁' (fun _ => B₁') y =
        signedK (I := fun _ => J) p₂' (fun _ => B₂') y := by
      intro y
      rw [hK_eval p₁ B₁ y, hK_eval p₂ B₂ y]
      split_ifs with h
      · exact hK (extractColorTuple y h)
      · rfl
    -- Verify hX' for every S ∈ ℱ
    have hX' : ∀ S ∈ ℱ, ∀ (ae : A') (yR : ∀ i : (Finset.univ \ S : Finset (Fin k)), J),
        signedXS (fun _ => B₁') W₁' S ae yR = signedXS (fun _ => B₂') W₂' S ae yR := by
      intro S hS ⟨a, ε⟩ yR
      -- Evaluate signedXS for a general (B, W)
      have hXS_eval : ∀ (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ),
          signedXS (fun _ (ae : A') (x : J) => bsgn (ae.2 x.1) * B x.1 ae.1 x.2)
            (fun y => if h : Function.Bijective (fun j => (y j).1) then
              ((Nat.factorial k : ℝ))⁻¹ * W (extractColorTuple y h) else 0) S (a, ε) yR =
          if hInj : Function.Injective (fun j : (Finset.univ \ S : Finset (Fin k)) => (yR j).1) then
            let CR : Finset (Fin k) := Finset.univ.image (fun j : (Finset.univ \ S : Finset (Fin k)) => (yR j).1)
            let T : Finset (Fin k) := Finset.univ \ CR
            let eR : ↥(Finset.univ \ S) ≃ ↥(Finset.univ \ T) :=
              { toFun := fun j => ⟨(yR j).1, by
                  simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
                  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
                invFun := fun i =>
                  Classical.choose (Finset.mem_image.mp (by
                    have hi := i.2
                    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
                    exact hi))
                left_inv := fun j => hInj (Classical.choose_spec (Finset.mem_image.mp
                    (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩ : (yR j).1 ∈ CR))).2
                right_inv := fun i => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp (by
                    have hi := i.2
                    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
                    exact hi))).2 }
            let bR : ∀ i : (Finset.univ \ T : Finset (Fin k)), I i.val := fun i =>
              cast (congrArg I (congrArg Subtype.val (eR.apply_symm_apply i))) (yR (eR.symm i)).2
            ((Nat.factorial k : ℝ))⁻¹ * (Fintype.card (↥S ≃ ↥T) : ℝ) *
              (∏ i : T, bsgn (ε i.val)) * signedXS B W T a bR
          else 0 := by
        intro B W
        unfold signedXS
        by_cases hInj : Function.Injective (fun j : (Finset.univ \ S : Finset (Fin k)) => (yR j).1)
        · rw [dite_eq_left_of_eq_true (eq_true hInj)]
          let CR : Finset (Fin k) := Finset.univ.image (fun j : (Finset.univ \ S : Finset (Fin k)) => (yR j).1)
          let T : Finset (Fin k) := Finset.univ \ CR
          let eR : ↥(Finset.univ \ S) ≃ ↥(Finset.univ \ T) :=
            { toFun := fun j => ⟨(yR j).1, by
                simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
                exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
              invFun := fun i =>
                Classical.choose (Finset.mem_image.mp (by
                  have hi := i.2
                  simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
                  exact hi))
              left_inv := fun j => hInj (Classical.choose_spec (Finset.mem_image.mp
                  (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩ : (yR j).1 ∈ CR))).2
              right_inv := fun i => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp (by
                  have hi := i.2
                  simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
                  exact hi))).2 }
          let bR : ∀ i : (Finset.univ \ T : Finset (Fin k)), I i.val := fun i =>
            cast (congrArg I (congrArg Subtype.val (eR.apply_symm_apply i))) (yR (eR.symm i)).2
          -- Build the explicit injection from (π : S ≃ T) × (bT : ∀ i : T, I i) to yS : S → J
          let mkYS : (↥S ≃ ↥T) × (∀ i : T, I i.val) → (↥S → J) :=
            fun p j => ⟨(p.1 j).val, p.2 (p.1 j)⟩
          have hmkInj : Function.Injective mkYS := by
            rintro ⟨π₁, b₁⟩ ⟨π₂, b₂⟩ h
            have hπ : π₁ = π₂ :=
              Equiv.ext fun j => Subtype.ext (congrArg Sigma.fst (congrFun h j))
            subst hπ
            congr 1
            funext i
            have hj := congrFun h (π₁.symm i)
            dsimp only [mkYS] at hj
            rw [Equiv.apply_symm_apply] at hj
            exact eq_of_heq (Sigma.ext_iff.mp hj).2
          -- Only tuples in the image of mkYS have bijective color maps
          have hSub : Finset.univ.image mkYS ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hSub]
          · rw [Finset.sum_image (fun x _ y _ h => hmkInj h), Fintype.sum_prod_type]
            have hEach : ∀ (π : ↥S ≃ ↥T) (bT : ∀ i : T, I i.val),
                (∏ i : S, bsgn (ε (mkYS (π, bT) i).1) * B (mkYS (π, bT) i).1 a (mkYS (π, bT) i).2) *
                (if h : Function.Bijective (fun j => (mergeSub (I := fun _ => J) S (mkYS (π, bT)) yR j).1) then
                  ((Nat.factorial k : ℝ))⁻¹ * W (extractColorTuple (mergeSub (I := fun _ => J) S (mkYS (π, bT)) yR) h)
                else 0) =
                ((Nat.factorial k : ℝ))⁻¹ * (∏ i : T, bsgn (ε i.val)) *
                  ((∏ i : T, B i.val a (bT i)) * W (mergeSub (I := I) T bT bR)) := by
              intro π bT
              -- Build the permutation σ : Fin k ≃ Fin k combining π on S and eR on univ \ S
              let σFun : Fin k → Fin k := fun j =>
                if hj : j ∈ S then (π ⟨j, hj⟩).val
                else (eR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).val
              have hσInj : Function.Injective σFun := by
                intro j₁ j₂ h
                dsimp only [σFun] at h
                by_cases h1 : j₁ ∈ S <;> by_cases h2 : j₂ ∈ S
                · simp only [h1, h2, ↓reduceDIte] at h
                  have hsub := π.injective (Subtype.ext h)
                  exact congrArg Subtype.val hsub
                · simp only [h1, h2, ↓reduceDIte] at h
                  have hmemT : (π ⟨j₁, h1⟩).val ∈ T := (π ⟨j₁, h1⟩).2
                  have hnotT : (eR ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, h2⟩⟩).val ∉ T :=
                    (Finset.mem_sdiff.mp (eR ⟨j₂, _⟩).2).2
                  exact absurd (h ▸ hmemT) hnotT
                · simp only [h1, h2, ↓reduceDIte] at h
                  have hmemT : (π ⟨j₂, h2⟩).val ∈ T := (π ⟨j₂, h2⟩).2
                  have hnotT : (eR ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, h1⟩⟩).val ∉ T :=
                    (Finset.mem_sdiff.mp (eR ⟨j₁, _⟩).2).2
                  exact absurd (h.symm ▸ hmemT) hnotT
                · simp only [h1, h2, ↓reduceDIte] at h
                  have hsub := eR.injective (Subtype.ext h)
                  exact congrArg Subtype.val hsub
              let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σFun ⟨hσInj, Finite.injective_iff_surjective.mp hσInj⟩
              have hσ_apply : ∀ j : Fin k, σ j = σFun j := fun _ => rfl
              have hmatch : ∀ j : Fin k,
                  mergeSub (I := fun _ => J) S (mkYS (π, bT)) yR j =
                    ⟨σ j, mergeSub (I := I) T bT bR (σ j)⟩ := by
                intro j
                unfold mergeSub
                by_cases hj : j ∈ S
                · have hσj : σ j = (π ⟨j, hj⟩).val := by rw [hσ_apply]; simp only [σFun, hj, ↓reduceDIte]
                  simp only [hj, ↓reduceDIte, mkYS]
                  have hmem : (π ⟨j, hj⟩).val ∈ T := (π ⟨j, hj⟩).2
                  generalize hq : σ j = q at hσj ⊢
                  subst hσj
                  simp only [hmem, ↓reduceDIte]
                · let j' : ↥(Finset.univ \ S) := ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
                  have hσj : σ j = (eR j').val := by rw [hσ_apply]; simp only [σFun, hj, ↓reduceDIte, j']
                  have hnotT : (eR j').val ∉ T := (Finset.mem_sdiff.mp (eR j').2).2
                  simp only [hj, ↓reduceDIte]
                  generalize hq : σ j = q at hσj ⊢
                  subst hσj
                  simp only [hnotT, ↓reduceDIte]
                  have hsubEq : (⟨(eR j').val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotT⟩⟩ : ↥(Finset.univ \ T)) =
                      eR j' := Subtype.ext rfl
                  cases hyj' : yR j' with
                  | mk c v =>
                    have hc : (eR j').val = c := by change (yR j').1 = c; rw [hyj']
                    apply Sigma.ext hc.symm
                    have hb : bR ⟨(eR j').val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotT⟩⟩ ≍ bR (eR j') := by
                      rw [hsubEq]
                    refine (hb.trans ?_).symm
                    dsimp only [bR]
                    have hsym : eR.symm (eR j') = j' := eR.symm_apply_apply j'
                    have h2 : (yR (eR.symm (eR j'))).2 ≍ v := by rw [hsym, hyj']
                    exact (cast_heq _ _).trans h2
              obtain ⟨hbij, hextr⟩ := extractColorTuple_unique _ σ (mergeSub (I := I) T bT bR) hmatch
              rw [dite_eq_left_of_eq_true (eq_true hbij), hextr, Finset.prod_mul_distrib]
              have hp1 : (∏ i : S, bsgn (ε (mkYS (π, bT) i).1)) = ∏ i : T, bsgn (ε i.val) :=
                Fintype.prod_equiv π _ (fun i : T => bsgn (ε i.val)) (fun _ => rfl)
              have hp2 : (∏ i : S, B (mkYS (π, bT) i).1 a (mkYS (π, bT) i).2) =
                  ∏ i : T, B i.val a (bT i) :=
                Fintype.prod_equiv π _ (fun i : T => B i.val a (bT i)) (fun _ => rfl)
              rw [hp1, hp2]; ring
            simp_rw [hEach]
            have hconst : ∀ (π : ↥S ≃ ↥T),
                (∑ bT : (∀ i : T, I i.val),
                  ((Nat.factorial k : ℝ))⁻¹ * (∏ i : T, bsgn (ε i.val)) *
                    ((∏ i : T, B i.val a (bT i)) * W (mergeSub (I := I) T bT bR))) =
                ((Nat.factorial k : ℝ))⁻¹ * (∏ i : T, bsgn (ε i.val)) * signedXS B W T a bR := by
              intro _; rw [← Finset.mul_sum]; rfl
            rw [Finset.sum_congr rfl fun π _ => hconst π]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change (Fintype.card (↥S ≃ ↥T) : ℝ) * (((Nat.factorial k : ℝ))⁻¹ * (∏ i : T, bsgn (ε i.val)) * signedXS B W T a bR) =
              ((Nat.factorial k : ℝ))⁻¹ * (Fintype.card (↥S ≃ ↥T) : ℝ) * (∏ i : T, bsgn (ε i.val)) * signedXS B W T a bR
            ring
          · intro yS _ hnotMem
            -- Show color map of mergeSub S yS yR cannot be bijective
            suffices hnb : ¬ Function.Bijective (fun j => (mergeSub (I := fun _ => J) S yS yR j).1) by
              dsimp only
              rw [dite_eq_right_iff.mpr (fun h => absurd h hnb), mul_zero]
            intro hbij
            -- Since hbij holds, yS maps S injectively into T
            have hmapsT : ∀ j : S, (yS j).1 ∈ T := by
              intro j
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              rcases Finset.mem_image.mp hmem with ⟨jR, _, hEq⟩
              have h1 := hbij.1 (a₁ := j.val) (a₂ := jR.val) (by
                have hnotS : jR.val ∉ S := (Finset.mem_sdiff.mp jR.2).2
                simp only [mergeSub, j.2, hnotS, ↓reduceDIte]
                exact hEq.symm)
              exact (Finset.mem_sdiff.mp jR.2).2 (h1 ▸ j.2)
            have hInjS : Function.Injective (fun j : S => (⟨(yS j).1, hmapsT j⟩ : T)) := by
              intro j₁ j₂ hEq
              have hval : (yS j₁).1 = (yS j₂).1 := congrArg Subtype.val hEq
              have h1 := hbij.1 (a₁ := j₁.val) (a₂ := j₂.val) (by
                simp only [mergeSub, j₁.2, j₂.2, ↓reduceDIte]; exact hval)
              exact Subtype.ext h1
            have hCardEq : Fintype.card S = Fintype.card T := by
              have hCR : CR.card = (Finset.univ \ S).card := by
                rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_coe]
              have hSle : S.card ≤ k := by simpa using Finset.card_le_univ S
              have hSd : (Finset.univ \ S).card = k - S.card := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
              have hTd : T.card = k - CR.card := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ CR), Finset.card_univ, Fintype.card_fin]
              rw [Fintype.card_coe, Fintype.card_coe]; omega
            let π : ↥S ≃ ↥T := Equiv.ofBijective (fun j : S => ⟨(yS j).1, hmapsT j⟩)
              ⟨hInjS, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hInjS, hCardEq⟩ |>.2⟩
            let bT : ∀ i : T, I i.val := fun i =>
              cast (congrArg I (congrArg Subtype.val (π.apply_symm_apply i))) (yS (π.symm i)).2
            apply hnotMem
            refine Finset.mem_image.mpr ⟨(π, bT), Finset.mem_univ _, ?_⟩
            funext j
            dsimp only [mkYS, bT]
            cases hyj : yS j with
            | mk c v =>
              have hc : (π j).val = c := by change (yS j).1 = c; rw [hyj]
              apply Sigma.ext hc
              have hsym : π.symm (π j) = j := π.symm_apply_apply j
              have h2 : (yS (π.symm (π j))).2 ≍ v := by rw [hsym, hyj]
              exact (cast_heq _ _).trans h2
        · rw [dite_eq_right_of_eq_false (eq_false hInj)]
          apply Finset.sum_eq_zero; intro yS _
          have hnb : ¬ Function.Bijective (fun j => (mergeSub (I := fun _ => J) S yS yR j).1) := by
            intro hbij
            apply hInj
            intro j₁ j₂ hEq
            have h1 : j₁.val ∉ S := (Finset.mem_sdiff.mp j₁.2).2
            have h2 : j₂.val ∉ S := (Finset.mem_sdiff.mp j₂.2).2
            have hjEq := hbij.1 (a₁ := j₁.val) (a₂ := j₂.val) (by
              simp only [mergeSub, h1, h2, ↓reduceDIte]; exact hEq)
            exact Subtype.ext hjEq
          dsimp only
          rw [dite_eq_right_iff.mpr (fun h => absurd h hnb), mul_zero]
      rw [hXS_eval B₁ W₁, hXS_eval B₂ W₂]
      split_ifs with hInj
      · -- Show T ∈ ℱ using hSym (since |T| = |S|)
        let CR : Finset (Fin k) := Finset.univ.image (fun j : (Finset.univ \ S : Finset (Fin k)) => (yR j).1)
        let T : Finset (Fin k) := Finset.univ \ CR
        have hCardTS : T.card = S.card := by
          have hCR : CR.card = (Finset.univ \ S).card := by
            rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_coe]
          have hSle : S.card ≤ k := by simpa using Finset.card_le_univ S
          have hSd : (Finset.univ \ S).card = k - S.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
          have hTd : T.card = k - CR.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ CR), Finset.card_univ, Fintype.card_fin]
          omega
        have hTmem : T ∈ ℱ := by
          -- Build a permutation σ mapping S onto T
          have hCardComp : (Finset.univ \ S).card = (Finset.univ \ T).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
                Finset.card_sdiff_of_subset (Finset.subset_univ T), hCardTS]
          let e₁ : ↥S ≃ ↥T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hCardTS])
          let e₂ : ↥(Finset.univ \ S) ≃ ↥(Finset.univ \ T) :=
            Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hCardComp])
          let σFun : Fin k → Fin k := fun j =>
            if hj : j ∈ S then (e₁ ⟨j, hj⟩).val
            else (e₂ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).val
          have hσInj : Function.Injective σFun := by
            intro j₁ j₂ h; dsimp only [σFun] at h
            by_cases h1 : j₁ ∈ S <;> by_cases h2 : j₂ ∈ S
            · simp only [h1, h2, ↓reduceDIte] at h; exact congrArg Subtype.val (e₁.injective (Subtype.ext h))
            · simp only [h1, h2, ↓reduceDIte] at h
              exact absurd (h ▸ (e₁ ⟨j₁, h1⟩).2) (Finset.mem_sdiff.mp (e₂ ⟨j₂, _⟩).2).2
            · simp only [h1, h2, ↓reduceDIte] at h
              exact absurd (h.symm ▸ (e₁ ⟨j₂, h2⟩).2) (Finset.mem_sdiff.mp (e₂ ⟨j₁, _⟩).2).2
            · simp only [h1, h2, ↓reduceDIte] at h; exact congrArg Subtype.val (e₂.injective (Subtype.ext h))
          let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σFun ⟨hσInj, Finite.injective_iff_surjective.mp hσInj⟩
          have hσ_app : ∀ j, σ j = σFun j := fun _ => rfl
          have hmap : S.map σ.toEmbedding = T := by
            ext i; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨j, hj, rfl⟩
              rw [hσ_app]; simp only [σFun, hj, ↓reduceDIte]
              exact (e₁ ⟨j, hj⟩).2
            · intro hi
              refine ⟨(e₁.symm ⟨i, hi⟩).val, (e₁.symm ⟨i, hi⟩).2, ?_⟩
              rw [hσ_app]
              simp only [σFun, (e₁.symm ⟨i, hi⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
          rw [← hmap]
          exact hSym σ S hS
        exact congrArg (fun z : ℝ => ((Nat.factorial k : ℝ))⁻¹ * (Fintype.card (↥S ≃ ↥T) : ℝ) *
          (∏ i : T, bsgn (ε i.val)) * z) (hX T hTmem a _)
      · rfl
    -- Verify signedT is preserved identically: signedT p_m' B_m' W_m' = signedT p_m B_m W_m
    have hT_eval : ∀ (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ),
        signedT (fun ae : A' => ((2 : ℝ) ^ k)⁻¹ * (∏ i : Fin k, bsgn (ae.2 i)) * p ae.1)
          (fun _ ae x => bsgn (ae.2 x.1) * B x.1 ae.1 x.2)
          (fun y => if h : Function.Bijective (fun j => (y j).1) then
            ((Nat.factorial k : ℝ))⁻¹ * W (extractColorTuple y h) else 0) =
        signedT p B W := by
      intro p B W
      rw [signedT_eq_sum_K (I := fun _ => J), signedT_eq_sum_K]
      rw [Finset.sum_congr rfl fun y _ => congrArg (· * _) (hK_eval p B y)]
      let mkY : Equiv.Perm (Fin k) × (∀ i : Fin k, I i) → (Fin k → J) :=
        fun p j => ⟨p.1 j, p.2 (p.1 j)⟩
      have hmkInj : Function.Injective mkY := by
        rintro ⟨σ₁, b₁⟩ ⟨σ₂, b₂⟩ h
        have hσ : σ₁ = σ₂ := Equiv.ext fun j => congrArg Sigma.fst (congrFun h j)
        subst hσ
        congr 1; funext i
        have hj := congrFun h (σ₁.symm i)
        dsimp only [mkY] at hj
        rw [Equiv.apply_symm_apply] at hj
        exact eq_of_heq (Sigma.ext_iff.mp hj).2
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkY))]
      · rw [Finset.sum_image (fun x _ y _ h => hmkInj h), Fintype.sum_prod_type]
        have hterm : ∀ (σ : Equiv.Perm (Fin k)) (b : ∀ i : Fin k, I i),
            (if h : Function.Bijective (fun j => (mkY (σ, b) j).1) then signedK p B (extractColorTuple (mkY (σ, b)) h) else 0) *
            (if h : Function.Bijective (fun j => (mkY (σ, b) j).1) then ((Nat.factorial k : ℝ))⁻¹ * W (extractColorTuple (mkY (σ, b)) h) else 0) =
            ((Nat.factorial k : ℝ))⁻¹ * (signedK p B b * W b) := by
          intro σ b
          obtain ⟨hbij, hextr⟩ := extractColorTuple_unique (mkY (σ, b)) σ b (fun _ => rfl)
          rw [dite_eq_left_of_eq_true (eq_true hbij), dite_eq_left_of_eq_true (eq_true hbij), hextr]; ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hfac]
      · intro y _ hnotMem
        by_cases hbij : Function.Bijective (fun j => (y j).1)
        · exfalso; apply hnotMem
          let σ := Equiv.ofBijective (fun j => (y j).1) hbij
          let b := extractColorTuple y hbij
          refine Finset.mem_image.mpr ⟨(σ, b), Finset.mem_univ _, ?_⟩
          funext j; exact (extractColorTuple_spec y hbij j).symm
        · rw [dite_eq_right_of_eq_false (eq_false hbij), zero_mul]
    have hEq := hUnif A' J p₁' p₂' B₁' B₂' W₁' W₂' (hW_sym W₁) (hW_sym W₂) hK' hX'
    rw [hT_eval p₁ B₁ W₁, hT_eval p₂ B₂ W₂] at hEq
    exact hT hEq

/-- Lifted to `PGIdentifiable` on `diamondGraph k`: for every `k ≥ 1` and every `S_k`-symmetric
diamond hypergraph `ℱ`, `PGIdentifiable` is equivalent to `UniformSymDiamondIdentifiable`. -/
theorem symmetric_diamond_PGIdentifiable_iff_uniform_sym {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) (hSym : IsSymDiamondFam ℱ) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      UniformSymDiamondIdentifiable k ℱ :=
  (diamond_PGIdentifiable_iff_signedTensorID hk ℱ).trans
    (symmetric_diamond_uniform_sym_iff ℱ hSym)

end SymmetricDiamondUniformWLOG

/-! ### Part 4: Pure Collider Star Field-to-Positive-Real Lifting -/

section ColliderStarNoFieldSep

/-- Purely Markovian `m`-parent collider star `R₁, ..., R_m → C` (`Option (Fin m)`, where
`some i` is root `R_i` and `none` is the shared child `C`, with `U = Empty`). -/
def colliderStarGraph (m : ℕ) : SemiMarkovianGraph (Option (Fin m)) Empty where
  dir u v := ∃ i : Fin m, u = some i ∧ v = none
  decDir := fun u v => by
    cases u with
    | none => exact isFalse (by rintro ⟨_, h, _⟩; simp at h)
    | some i =>
      cases v with
      | none => exact isTrue ⟨i, rfl, rfl⟩
      | some _ => exact isFalse (by rintro ⟨_, _, h⟩; simp at h)
  uChild₁ u := Empty.elim u
  uChild₂ u := Empty.elim u
  uChild_ne u := Empty.elim u
  acyclic := by
    intro v h
    have hstep : ∀ a b : Option (Fin m),
        Relation.TransGen (fun u v => ∃ i : Fin m, u = some i ∧ v = none) a b →
        a ≠ none ∧ b = none := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨i, rfl, rfl⟩; exact ⟨by simp, rfl⟩
      | tail _ h2 _ => rcases h2 with ⟨i, hmid, rfl⟩; exact ⟨by simp_all, rfl⟩
    have ⟨h1, h2⟩ := hstep v v h
    exact h1 h2

/-- A `K`-valued normalized structural model on the `m`-parent collider star `R₁, ..., R_m → C`. -/
structure ColliderStarKModel (K : Type) [Field K] (m : ℕ) (D : ObsDomain (Option (Fin m))) where
  r : ∀ i : Fin m, D.Dom (some i) → K
  r_sum_one : ∀ i : Fin m, ∑ x : D.Dom (some i), r i x = 1
  κ : D.Dom none → (∀ i : Fin m, D.Dom (some i)) → K
  κ_sum_one : ∀ rv : (∀ i : Fin m, D.Dom (some i)), ∑ c : D.Dom none, κ c rv = 1

/-- Evaluate the generalized interventional query `Q(X, Y)` for a `K`-valued collider-star model. -/
noncomputable def ColliderStarKModel.evalQXY {K : Type} [Field K] {m : ℕ}
    {D : ObsDomain (Option (Fin m))} (M : ColliderStarKModel K m D)
    (X Y : Finset (Option (Fin m))) (obs : ObsAssign D) : K :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    ∏ v ∈ Finset.univ \ Y,
      match v with
      | some i => M.r i (obs' (some i))
      | none => M.κ (obs' none) (fun i => obs' (some i))

/-- Construct a real `CausalModel (colliderStarGraph m) D` from nonnegative normalized `(r, κ)`. -/
def mkColliderStarSCM {m : ℕ} {D : ObsDomain (Option (Fin m))}
    (r : ∀ i : Fin m, D.Dom (some i) → ℝ) (hr_nn : ∀ i x, 0 ≤ r i x)
    (hr_sum : ∀ i, ∑ x : D.Dom (some i), r i x = 1)
    (κ : D.Dom none → (∀ i : Fin m, D.Dom (some i)) → ℝ)
    (hκ_nn : ∀ c rv, 0 ≤ κ c rv)
    (hκ_sum : ∀ rv, ∑ c : D.Dom none, κ c rv = 1) :
    CausalModel (colliderStarGraph m) D where
  DomU := fun u => Empty.elim u
  finU := fun u => Empty.elim u
  decU := fun u => Empty.elim u
  nonemptyU := fun u => Empty.elim u
  pU := fun u => Empty.elim u
  pU_nonneg := fun u => Empty.elim u
  pU_sum_one := fun u => Empty.elim u
  pV := fun v obs _ => match v with
    | some i => r i (obs (some i))
    | none => κ (obs none) (fun i => obs (some i))
  pV_nonneg := fun v obs _ => match v with
    | some i => hr_nn i (obs (some i))
    | none => hκ_nn (obs none) (fun i => obs (some i))
  pV_local := fun v obs₁ obs₂ _ _ hv hpa _ => by
    cases v with
    | some i => simp only [hv]
    | none =>
      have hr : (fun i : Fin m => obs₁ (some i)) = (fun i : Fin m => obs₂ (some i)) :=
        funext fun i => hpa (some i) ⟨i, rfl, rfl⟩
      simp only [hv, hr]
  pV_sum_one := fun v obs _ => by
    cases v with
    | some i =>
      simpa [Function.update_self] using hr_sum i
    | none =>
      have harg : ∀ val : D.Dom none,
          (fun i : Fin m => Function.update obs none val (some i)) = (fun i => obs (some i)) :=
        fun val => funext fun i => Function.update_of_ne (by simp) val obs
      simp only [Function.update_self, harg]
      exact hκ_sum (fun i => obs (some i))

private lemma mkColliderStarSCM_isPositive {m : ℕ} {D : ObsDomain (Option (Fin m))}
    (r : ∀ i : Fin m, D.Dom (some i) → ℝ) (hr_pos : ∀ i x, 0 < r i x)
    (hr_sum : ∀ i, ∑ x : D.Dom (some i), r i x = 1)
    (κ : D.Dom none → (∀ i : Fin m, D.Dom (some i)) → ℝ)
    (hκ_pos : ∀ c rv, 0 < κ c rv)
    (hκ_sum : ∀ rv, ∑ c : D.Dom none, κ c rv = 1) :
    (mkColliderStarSCM r (fun i x => le_of_lt (hr_pos i x)) hr_sum
      κ (fun c rv => le_of_lt (hκ_pos c rv)) hκ_sum).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  let lat₀ : ∀ u : Empty, (mkColliderStarSCM r (fun i x => le_of_lt (hr_pos i x)) hr_sum
      κ (fun c rv => le_of_lt (hκ_pos c rv)) hκ_sum).DomU u := fun u => Empty.elim u
  rw [Finset.sum_eq_single lat₀]
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    apply Finset.prod_pos
    intro v _
    cases v with
    | some i => exact hr_pos i (obs (some i))
    | none => exact hκ_pos (obs none) (fun i => obs (some i))
  · intro lat _ hne; exact absurd (funext fun u => Empty.elim u) hne
  · intro h; exact absurd (Finset.mem_univ lat₀) h

private lemma mkColliderStarSCM_QXY {m : ℕ} {D : ObsDomain (Option (Fin m))}
    (r : ∀ i : Fin m, D.Dom (some i) → ℝ) (hr_nn : ∀ i x, 0 ≤ r i x)
    (hr_sum : ∀ i, ∑ x : D.Dom (some i), r i x = 1)
    (κ : D.Dom none → (∀ i : Fin m, D.Dom (some i)) → ℝ)
    (hκ_nn : ∀ c rv, 0 ≤ κ c rv)
    (hκ_sum : ∀ rv, ∑ c : D.Dom none, κ c rv = 1)
    (X Y : Finset (Option (Fin m))) (obs : ObsAssign D) :
    (mkColliderStarSCM r hr_nn hr_sum κ hκ_nn hκ_sum).QXY X Y obs =
      ({ r := r, r_sum_one := hr_sum, κ := κ, κ_sum_one := hκ_sum } :
        ColliderStarKModel ℝ m D).evalQXY X Y obs := by
  unfold CausalModel.QXY CausalModel.Q ColliderStarKModel.evalQXY
  apply Finset.sum_congr rfl; intro obs' _
  let lat₀ : ∀ u : Empty, (mkColliderStarSCM r hr_nn hr_sum κ hκ_nn hκ_sum).DomU u :=
    fun u => Empty.elim u
  rw [Finset.sum_eq_single lat₀]
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; rfl
  · intro lat _ hne; exact absurd (funext fun u => Empty.elim u) hne
  · intro h; exact absurd (Finset.mem_univ lat₀) h

/-- Helper: summing `∏_{i ∉ P} r_i(rv i)` over all `rv` agreeing with `base` on `P` equals `1`. -/
private lemma sum_omitted_roots_eq_one {K : Type} [Field K] {m : ℕ}
    {D : ObsDomain (Option (Fin m))}
    (r : ∀ i : Fin m, D.Dom (some i) → K) (hr_sum : ∀ i, ∑ x : D.Dom (some i), r i x = 1)
    (S : Finset (Option (Fin m))) (base : ∀ i : Fin m, D.Dom (some i)) :
    (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
        ∀ i : Fin m, some i ∈ S → rv i = base i),
      ∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ S), r i (rv i)) = 1 := by
  let O : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => some i ∉ S)
  let mkRV : (∀ i : O, D.Dom (some i.val)) → (∀ i : Fin m, D.Dom (some i)) :=
    fun f i => if hi : i ∈ O then f ⟨i, hi⟩ else base i
  have hInj : Function.Injective mkRV := fun f₁ f₂ h => funext fun ⟨i, hi⟩ => by
    simpa [mkRV, hi] using congrFun h i
  have hImg : Finset.univ.image mkRV =
      Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
        ∀ i : Fin m, some i ∈ S → rv i = base i) := by
    ext rv; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨f, rfl⟩ i hi
      have hnotO : i ∉ O := fun h => (Finset.mem_filter.mp h).2 hi
      simp only [mkRV, hnotO, ↓reduceDIte]
    · intro hrv
      refine ⟨fun i => rv i.val, funext fun i => ?_⟩
      by_cases hi : i ∈ O
      · simp only [mkRV, hi, ↓reduceDIte]
      · simp only [mkRV, hi, ↓reduceDIte]
        have hmem : some i ∈ S := by
          by_contra hns; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hns⟩)
        exact (hrv i hmem).symm
  rw [← hImg, Finset.sum_image (fun _ _ _ _ h => hInj h)]
  have hProdRew : ∀ f : (∀ i : O, D.Dom (some i.val)),
      (∏ i ∈ O, r i (mkRV f i)) = ∏ i : O, r i.val (f i) := by
    intro f; rw [← Finset.prod_coe_sort O]
    apply Finset.prod_congr rfl; intro i _
    simp only [mkRV, i.2, ↓reduceDIte]
  rw [Finset.sum_congr rfl fun f _ => hProdRew f]
  rw [← Fintype.prod_sum (fun (i : O) x => r i.val x)]
  calc (∏ i : O, ∑ x : D.Dom (some i.val), r i.val x)
      = ∏ _i : O, (1 : K) := Finset.prod_congr rfl fun i _ => hr_sum i.val
    _ = 1 := Finset.prod_const_one

/-- Explicit factored evaluation of `ColliderStarKModel.evalQXY`:
- If `none ∉ X \ Y`: equals `∏_{i : some i ∈ X \ Y} r_i(obs(some i))`.
- If `none ∈ X \ Y`: equals `(∏_{i : some i ∈ X \ Y} r_i(obs(some i))) *
    ∑_{rv : agreed on P} (∏_{i : some i ∉ P} r_i(rv i)) * κ(obs none, rv)` where `P = X ∪ Y`. -/
private lemma ColliderStarKModel.evalQXY_factored {K : Type} [Field K] {m : ℕ}
    {D : ObsDomain (Option (Fin m))} (M : ColliderStarKModel K m D)
    (X Y : Finset (Option (Fin m))) (obs : ObsAssign D) :
    M.evalQXY X Y obs =
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y), M.r i (obs (some i))) *
      if none ∈ X \ Y then
        ∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
            ∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i)),
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X ∪ Y), M.r i (rv i)) *
            M.κ (obs none) rv
      else 1 := by
  unfold ColliderStarKModel.evalQXY
  -- Reindex ObsAssign D ≃ D.Dom none × (∀ i : Fin m, D.Dom (some i))
  let eObs : ObsAssign D ≃ D.Dom none × (∀ i : Fin m, D.Dom (some i)) :=
    { toFun := fun f => (f none, fun i => f (some i))
      invFun := fun p v => match v with | none => p.1 | some i => p.2 i
      left_inv := fun f => funext fun v => by cases v <;> rfl
      right_inv := fun ⟨c, rv⟩ => rfl }
  have hFilt : (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
      ∏ v ∈ Finset.univ \ Y,
        match v with
        | some i => M.r i (obs' (some i))
        | none => M.κ (obs' none) (fun i => obs' (some i))) =
    ∑ p : D.Dom none × (∀ i : Fin m, D.Dom (some i)),
      if (none ∈ X ∪ Y → p.1 = obs none) ∧ (∀ i : Fin m, some i ∈ X ∪ Y → p.2 i = obs (some i)) then
        (if none ∉ Y then M.κ p.1 p.2 else 1) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (p.2 i))
      else 0 := by
    rw [Finset.sum_filter, ← Equiv.sum_comp eObs.symm]
    apply Finset.sum_congr rfl; intro ⟨c, rv⟩ _
    have hAg : AgreeOn (X ∪ Y) (eObs.symm (c, rv)) obs ↔
        (none ∈ X ∪ Y → c = obs none) ∧ (∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i)) := by
      unfold AgreeOn
      constructor
      · intro h; exact ⟨fun h0 => h none h0, fun i hi => h (some i) hi⟩
      · rintro ⟨h0, hs⟩ v hv
        cases v with
        | none => exact h0 hv
        | some i => exact hs i hv
    by_cases hcond : AgreeOn (X ∪ Y) (eObs.symm (c, rv)) obs
    · rw [if_pos hcond, if_pos (hAg.mp hcond)]
      -- Split product over Finset.univ \ Y into none and some i
      let S_some : Finset (Option (Fin m)) :=
        (Finset.univ.filter (fun i : Fin m => some i ∉ Y)).image some
      have hdisj : none ∉ S_some := by simp [S_some]
      have hprod_some : (∏ v ∈ S_some, match v with
          | some i => M.r i (eObs.symm (c, rv) (some i))
          | none => M.κ (eObs.symm (c, rv) none) (fun i => eObs.symm (c, rv) (some i))) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i) := by
        rw [Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
        rfl
      by_cases hY0 : none ∉ Y
      · rw [if_pos hY0]
        have hunion : Finset.univ \ Y = insert none S_some := by
          ext v; cases v with
          | none => simp [S_some, hY0]
          | some i => simp [S_some]
        rw [hunion, Finset.prod_insert hdisj, hprod_some]; rfl
      · rw [if_neg hY0, one_mul]
        have heq : Finset.univ \ Y = S_some := by
          ext v; cases v with
          | none => simp [S_some, hY0]
          | some i => simp [S_some]
        rw [heq, hprod_some]
    · rw [if_neg hcond, if_neg (fun hc => hcond (hAg.mpr hc))]
  rw [hFilt, Fintype.sum_prod_type, Finset.sum_comm]
  -- Split the inner sum over c : D.Dom none
  have hInner : ∀ rv : (∀ i : Fin m, D.Dom (some i)),
      (∑ c : D.Dom none,
        if (none ∈ X ∪ Y → c = obs none) ∧ (∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i)) then
          (if none ∉ Y then M.κ c rv else 1) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i))
        else 0) =
      if ∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i) then
        (if none ∈ X \ Y then M.κ (obs none) rv else 1) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i))
      else 0 := by
    intro rv
    by_cases hrv : ∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i)
    · rw [if_pos hrv]
      by_cases h0XY : none ∈ X ∪ Y
      · have hsum1 : (∑ c : D.Dom none,
            if (none ∈ X ∪ Y → c = obs none) ∧ (∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i)) then
              (if none ∉ Y then M.κ c rv else 1) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i))
            else 0) =
            (if none ∉ Y then M.κ (obs none) rv else 1) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i)) := by
          rw [Finset.sum_eq_single (obs none)]
          · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨fun _ => rfl, hrv⟩ h)]
          · intro c _ hne
            rw [ite_eq_right_iff.mpr (fun h => absurd (h.1 h0XY) hne)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1]
        have hiff : none ∈ X \ Y ↔ none ∉ Y := by
          simp only [Finset.mem_sdiff, Finset.mem_union] at h0XY ⊢
          tauto
        by_cases hY0 : none ∉ Y
        · rw [ite_eq_left_iff.mpr (fun h => absurd hY0 h),
              ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hY0) h)]
        · have hnot : none ∉ X \ Y := fun h => hY0 (hiff.mp h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hY0),
              ite_eq_right_iff.mpr (fun h => absurd h hnot)]
      · have hnotY : none ∉ Y := fun h => h0XY (Finset.mem_union_right X h)
        have hnotXY : none ∉ X \ Y := fun h => h0XY (Finset.mem_union_left Y (Finset.mem_sdiff.mp h).1)
        simp only [hnotXY, ↓reduceIte, one_mul]
        have hrew : ∀ c : D.Dom none,
            (if (none ∈ X ∪ Y → c = obs none) ∧ (∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i)) then
              (if none ∉ Y then M.κ c rv else 1) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i))
            else 0) =
            M.κ c rv * (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i)) := by
          intro c
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨fun h0 => absurd h0 h0XY, hrv⟩ h),
              ite_eq_left_iff.mpr (fun h => absurd hnotY h)]
        simp_rw [hrew, ← Finset.sum_mul, M.κ_sum_one, one_mul]
    · simp only [hrv, ↓reduceIte]
      apply Finset.sum_eq_zero; intro c _
      simp only [hrv, and_false, ↓reduceIte]
  simp_rw [hInner, ← Finset.sum_filter]
  -- Partition {i | some i ∉ Y} into {i | some i ∈ X \ Y} ⊔ {i | some i ∉ X ∪ Y}
  have hPart : ∀ rv : (∀ i : Fin m, D.Dom (some i)),
      (∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i)) →
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y), M.r i (obs (some i))) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X ∪ Y), M.r i (rv i)) := by
    intro rv hrv
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y))
        (Finset.univ.filter (fun i : Fin m => some i ∉ X ∪ Y)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact h2 (Finset.mem_union_left Y (Finset.mem_sdiff.mp h1).1)
    have hunion : Finset.univ.filter (fun i : Fin m => some i ∉ Y) =
        Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y) ∪
        Finset.univ.filter (fun i : Fin m => some i ∉ X ∪ Y) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    apply Finset.prod_congr rfl; intro i hi
    have hmem : some i ∈ X ∪ Y := Finset.mem_union_left Y (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).2).1
    rw [hrv i hmem]
  by_cases h0 : none ∈ X \ Y
  · rw [if_pos h0, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro rv hrv
    rw [if_pos h0, hPart rv (Finset.mem_filter.mp hrv).2]; ring
  · rw [if_neg h0, mul_one]
    have hrew : ∀ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
          ∀ i : Fin m, some i ∈ X ∪ Y → rv i = obs (some i)),
        (if none ∈ X \ Y then M.κ (obs none) rv else 1) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ Y), M.r i (rv i)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y), M.r i (obs (some i))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X ∪ Y), M.r i (rv i)) := by
      intro rv hrv
      rw [if_neg h0, one_mul, hPart rv (Finset.mem_filter.mp hrv).2]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    rw [sum_omitted_roots_eq_one M.r M.r_sum_one (X ∪ Y) (fun i => obs (some i)), mul_one]

/-- Marginalizing a premise `Q(X, Y)` that retains `some i₀ ∈ X \ Y` recovers `M.r i₀`. -/
private lemma ColliderStarKModel.marginal_root {K : Type} [Field K] {m : ℕ}
    {D : ObsDomain (Option (Fin m))} (M₁ M₂ : ColliderStarKModel K m D)
    (X Y : Finset (Option (Fin m)))
    (hEq : ∀ obs, M₁.evalQXY X Y obs = M₂.evalQXY X Y obs)
    (i₀ : Fin m) (hi₀ : some i₀ ∈ X \ Y) :
    M₁.r i₀ = M₂.r i₀ := by
  funext x₀
  -- Fix a default assignment `obs₀` and sum `evalQXY X Y` over all `obs` with `obs (some i₀) = x₀`
  -- Wait: simpler! Sum over `v ∈ X \ {some i₀}` while keeping `Y` fixed at an arbitrary `obs₀`!
  -- Actually, in `evalQXY X Y obs`, sum over all `obs'` agreeing with `obs₀` on `Y ∪ {some i₀}`
  -- (where `obs₀ (some i₀) = x₀`): that sums `Q(X, Y)` over `X \ (Y ∪ {some i₀})`, yielding `r i₀ x₀`!
  let obs₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
  let obs₁ : ObsAssign D := Function.update obs₀ (some i₀) x₀
  -- Sum over `S := (X \ Y).erase (some i₀)`
  let S : Finset (Option (Fin m)) := (X \ Y).erase (some i₀)
  have hSumEq : ∀ (M : ColliderStarKModel K m D),
      (∑ f : (∀ v : S, D.Dom v.val),
        M.evalQXY X Y (fun v => if hv : v ∈ S then f ⟨v, hv⟩ else obs₁ v)) =
      M.r i₀ x₀ := by
    intro M
    let patch : (∀ v : S, D.Dom v.val) → ObsAssign D :=
      fun f v => if hv : v ∈ S then f ⟨v, hv⟩ else obs₁ v
    have hpatch_i₀ : ∀ f, patch f (some i₀) = x₀ := by
      intro f
      have hnotS : some i₀ ∉ S := Finset.notMem_erase _ _
      simp [patch, hnotS, obs₁]
    -- Split by whether `none ∈ X \ Y`
    by_cases h0 : none ∈ X \ Y
    · have h0S : none ∈ S := Finset.mem_erase.mpr ⟨by simp, h0⟩
      -- Sum `evalQXY_factored` over `f : ∀ v : S, D.Dom v.val`:
      -- Factor out `f ⟨none, h0S⟩` first so `κ` sums to 1!
      let S' : Finset (Option (Fin m)) := S.erase none
      let eS : (∀ v : S, D.Dom v.val) ≃ D.Dom none × (∀ v : S', D.Dom v.val) :=
        { toFun := fun f => (f ⟨none, h0S⟩, fun v => f ⟨v.val, Finset.mem_of_mem_erase v.2⟩)
          invFun := fun p v =>
            if hv : v.val = none then cast (congrArg D.Dom hv.symm) p.1
            else p.2 ⟨v.val, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩
          left_inv := fun f => funext fun ⟨v, hv⟩ => by
            by_cases hvn : v = none
            · subst hvn; simp
            · simp [hvn]
          right_inv := fun ⟨c, g⟩ => Prod.ext (by simp) (funext fun ⟨v, hv⟩ => by
            have hvn : v ≠ none := (Finset.mem_erase.mp hv).1
            simp [hvn]) }
      rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type, Finset.sum_comm]
      have hSumC : ∀ g : (∀ v : S', D.Dom v.val),
          (∑ c : D.Dom none, M.evalQXY X Y (patch (eS.symm (c, g)))) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y),
            M.r i (patch (eS.symm (obs₁ none, g)) (some i)) := by
        intro g
        have hps : ∀ c i, patch (eS.symm (c, g)) (some i) = patch (eS.symm (obs₁ none, g)) (some i) := by
          intro c i
          by_cases hi : some i ∈ S
          · simp [patch, hi, eS]
          · simp [patch, hi]
        have hp0 : ∀ c, patch (eS.symm (c, g)) none = c := by
          intro c; simp [patch, h0S, eS]
        have hEach : ∀ c : D.Dom none, M.evalQXY X Y (patch (eS.symm (c, g))) =
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y),
              M.r i (patch (eS.symm (obs₁ none, g)) (some i))) *
            (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
                ∀ i : Fin m, some i ∈ X ∪ Y → rv i = patch (eS.symm (obs₁ none, g)) (some i)),
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X ∪ Y), M.r i (rv i)) *
                M.κ c rv) := by
          intro c
          rw [M.evalQXY_factored, if_pos h0]
          simp_rw [hps c, hp0 c]
        simp_rw [hEach, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hκ1 : ∀ rv, (∑ c : D.Dom none,
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X ∪ Y), M.r i (rv i)) * M.κ c rv) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X ∪ Y), M.r i (rv i) := by
          intro rv; rw [← Finset.mul_sum, M.κ_sum_one, mul_one]
        simp_rw [hκ1]
        rw [sum_omitted_roots_eq_one M.r M.r_sum_one (X ∪ Y) (fun i => patch (eS.symm (obs₁ none, g)) (some i)), mul_one]
      rw [Finset.sum_congr rfl fun g _ => hSumC g]
      -- Now sum product of M.r over S' = {some i | some i ∈ X \ Y ∧ i ≠ i₀}
      let Rset : Finset (Fin m) := (Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y)).erase i₀
      have hSplit : Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y) = insert i₀ Rset :=
        (Finset.insert_erase (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)).symm
      let hEquivS' : S' ≃ Rset :=
        { toFun := fun ⟨v, hv⟩ =>
            match v, hv with
            | none, hv => absurd rfl (Finset.mem_erase.mp hv).1
            | some i, hv => ⟨i, by
                have h2 := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
                exact Finset.mem_erase.mpr ⟨fun h => h2.1 (by rw [h]),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2.2⟩⟩⟩
          invFun := fun i => ⟨some i.val, by
            have h2 := Finset.mem_erase.mp i.2
            exact Finset.mem_erase.mpr ⟨by simp,
              Finset.mem_erase.mpr ⟨fun h => h2.1 (Option.some.inj h), (Finset.mem_filter.mp h2.2).2⟩⟩⟩
          left_inv := fun ⟨v, hv⟩ => by cases v with | none => exact absurd rfl (Finset.mem_erase.mp hv).1 | some i => rfl
          right_inv := fun ⟨i, hi⟩ => rfl }
      let eG : (∀ v : S', D.Dom v.val) ≃ (∀ i : Rset, D.Dom (some i.val)) :=
        { toFun := fun g i => g (hEquivS'.symm i)
          invFun := fun f ⟨v, hv⟩ =>
            match v, hv with
            | none, hv => absurd rfl (Finset.mem_erase.mp hv).1
            | some i, hv => f (hEquivS' ⟨some i, hv⟩)
          left_inv := fun g => funext fun ⟨v, hv⟩ => by
            cases v with
            | none => exact absurd rfl (Finset.mem_erase.mp hv).1
            | some i => rfl
          right_inv := fun f => funext fun ⟨i, hi⟩ => rfl }
      rw [← Equiv.sum_comp eG.symm]
      have hterm : ∀ f : (∀ i : Rset, D.Dom (some i.val)),
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y),
            M.r i (patch (eS.symm (obs₁ none, eG.symm f)) (some i))) =
          M.r i₀ x₀ * ∏ i : Rset, M.r i.val (f i) := by
        intro f
        rw [hSplit, Finset.prod_insert (Finset.notMem_erase i₀ _), hpatch_i₀]
        congr 1
        rw [← Finset.prod_coe_sort Rset]
        apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
        have hiS : some i ∈ S := by
          have h2 := Finset.mem_erase.mp hi
          exact Finset.mem_erase.mpr ⟨fun h => h2.1 (Option.some.inj h), (Finset.mem_filter.mp h2.2).2⟩
        simp [patch, hiS, eS, eG, hEquivS']
      simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum (fun (i : Rset) x => M.r i.val x)]
      have h1 : (∏ i : Rset, ∑ x : D.Dom (some i.val), M.r i.val x) = 1 :=
        (Finset.prod_congr rfl fun i _ => M.r_sum_one i.val).trans Finset.prod_const_one
      rw [h1, mul_one]
    · -- Case `none ∉ X \ Y`: `evalQXY` is already just `∏_{i : some i ∈ X \ Y} r_i`!
      have hEach : ∀ f : (∀ v : S, D.Dom v.val),
          M.evalQXY X Y (patch f) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y), M.r i (patch f (some i)) := by
        intro f; rw [M.evalQXY_factored, ite_eq_right_iff.mpr (fun h => absurd h h0), mul_one]
      rw [Finset.sum_congr rfl fun f _ => hEach f]
      let Rset : Finset (Fin m) := (Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y)).erase i₀
      have hSplit : Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y) = insert i₀ Rset :=
        (Finset.insert_erase (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)).symm
      let hEquivS : S ≃ Rset :=
        { toFun := fun ⟨v, hv⟩ =>
            match v, hv with
            | none, hv => absurd (Finset.mem_of_mem_erase hv) h0
            | some i, hv => ⟨i, by
                have h2 := Finset.mem_erase.mp hv
                exact Finset.mem_erase.mpr ⟨fun h => h2.1 (by rw [h]),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2.2⟩⟩⟩
          invFun := fun i => ⟨some i.val, by
            have h2 := Finset.mem_erase.mp i.2
            exact Finset.mem_erase.mpr ⟨fun h => h2.1 (Option.some.inj h), (Finset.mem_filter.mp h2.2).2⟩⟩
          left_inv := fun ⟨v, hv⟩ => by cases v with | none => exact absurd (Finset.mem_of_mem_erase hv) h0 | some i => rfl
          right_inv := fun ⟨i, hi⟩ => rfl }
      let eF : (∀ v : S, D.Dom v.val) ≃ (∀ i : Rset, D.Dom (some i.val)) :=
        { toFun := fun f i => f (hEquivS.symm i)
          invFun := fun g ⟨v, hv⟩ =>
            match v, hv with
            | none, hv => absurd (Finset.mem_of_mem_erase hv) h0
            | some i, hv => g (hEquivS ⟨some i, hv⟩)
          left_inv := fun f => funext fun ⟨v, hv⟩ => by
            cases v with | none => exact absurd (Finset.mem_of_mem_erase hv) h0 | some i => rfl
          right_inv := fun g => funext fun ⟨i, hi⟩ => rfl }
      rw [← Equiv.sum_comp eF.symm]
      have hterm : ∀ g : (∀ i : Rset, D.Dom (some i.val)),
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y),
            M.r i (patch (eF.symm g) (some i))) =
          M.r i₀ x₀ * ∏ i : Rset, M.r i.val (g i) := by
        intro g
        rw [hSplit, Finset.prod_insert (Finset.notMem_erase i₀ _), hpatch_i₀]
        congr 1
        rw [← Finset.prod_coe_sort Rset]
        apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
        have hiS : some i ∈ S := by
          have h2 := Finset.mem_erase.mp hi
          exact Finset.mem_erase.mpr ⟨fun h => h2.1 (Option.some.inj h), (Finset.mem_filter.mp h2.2).2⟩
        simp [patch, hiS, eF, hEquivS]
      simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum (fun (i : Rset) x => M.r i.val x)]
      have h1 : (∏ i : Rset, ∑ x : D.Dom (some i.val), M.r i.val x) = 1 :=
        (Finset.prod_congr rfl fun i _ => M.r_sum_one i.val).trans Finset.prod_const_one
      rw [h1, mul_one]
  rw [← hSumEq M₁, ← hSumEq M₂]
  apply Finset.sum_congr rfl; intro f _
  exact hEq _

/-- Helper: two distinct vectors summing to `1` over a field `K` are linearly independent. -/
private lemma linearIndependent_pair_of_sum_one {K : Type} [Field K] {α : Type} [Fintype α]
    {v₁ v₂ : α → K} (h1 : ∑ x, v₁ x = 1) (h2 : ∑ x, v₂ x = 1) (hne : v₁ ≠ v₂) :
    LinearIndependent K (fun b : Bool => if b then v₂ else v₁) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c false + c true = 0 := by
    have hs : ∑ x : α, (∑ b : Bool, c b • (if b then v₂ else v₁)) x = 0 := by
      rw [hc]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, mul_one] at hs
    rw [add_comm] at hs; exact hs
  have hct : c true = -c false := by linear_combination hsum
  have hdiff : c false • (v₁ - v₂) = 0 := by
    ext x
    have hx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, hct] at hx
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination hx
  have hcf : c false = 0 := by
    rcases smul_eq_zero.mp hdiff with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hne
  intro b; cases b
  · exact hcf
  · simp [hct, hcf]

/-- Helper: extend a single nonzero vector `v` in `α → K` to a linear equivalence `(Fin d → K) ≃ₗ[K] (α → K)`
mapping standard basis vector `0` to `v`. -/
private lemma exists_linearEquiv_single {K : Type} [Field K] {α : Type} [Fintype α] [DecidableEq α]
    (v : α → K) (hv : v ≠ 0) :
    ∃ e : (Fin (Fintype.card α) → K) ≃ₗ[K] (α → K),
      e (Pi.single ⟨0, Fintype.card_pos_iff.mpr (by
        by_contra h; rw [not_nonempty_iff] at h; exact hv (funext fun x => isEmptyElim x))⟩ 1) = v := by
  have hne : Nonempty α := by
    by_contra h; rw [not_nonempty_iff] at h; exact hv (funext fun x => isEmptyElim x)
  have hd : 1 ≤ Fintype.card α := Fintype.card_pos
  let L : Submodule K (α → K) := Submodule.span K {v}
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
  have hdimL : Module.finrank K L = 1 := finrank_span_singleton hv
  have hdimTot : Module.finrank K (α → K) = Fintype.card α := Module.finrank_pi K
  have hdimW : Module.finrank K W = Fintype.card α - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hLW
    omega
  let bW : Module.Basis (Fin (Fintype.card α - 1)) K W := Module.finBasisOfFinrankEq K W hdimW
  let bL : Module.Basis (Fin 1) K L :=
    Module.Basis.singleton (Fin 1) K |>.map
      (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K L ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩)
        ⟨by
          intro a b hab
          have h1 : (a - b) • v = 0 := by
            have := congrArg Subtype.val hab
            simp only [LinearMap.toSpanSingleton_apply, SetLike.val_smul] at this
            rw [sub_smul, this, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv),
         by
          rintro ⟨x, hx⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          exact ⟨c, rfl⟩⟩)
  let eSplit : ((Fin 1 → K) × (Fin (Fintype.card α - 1) → K)) ≃ₗ[K] (α → K) :=
    (bL.equivFun.symm.prodCongr bW.equivFun.symm).trans (Submodule.prodEquivOfIsCompl L W hLW)
  let eIdx : Fin (Fintype.card α) ≃ Fin 1 ⊕ Fin (Fintype.card α - 1) :=
    (finCongr (by omega : Fintype.card α = 1 + (Fintype.card α - 1))).trans finSumFinEquiv.symm
  let eDom : (Fin (Fintype.card α) → K) ≃ₗ[K] (Fin 1 → K) × (Fin (Fintype.card α - 1) → K) :=
    (LinearEquiv.funCongrLeft K K eIdx.symm).trans (LinearEquiv.sumArrowLequivProdArrow _ _ K K)
  refine ⟨eDom.trans eSplit, ?_⟩
  have h0 : eIdx ⟨0, hd⟩ = Sum.inl 0 := by
    simp [eIdx, finSumFinEquiv, Fin.addCases]
    rfl
  change eSplit (eDom (Pi.single ⟨0, hd⟩ 1)) = v
  have hdom : eDom (Pi.single ⟨0, hd⟩ 1) = (Pi.single 0 1, 0) := by
    ext j
    · simp only [eDom, LinearEquiv.trans_apply, LinearEquiv.sumArrowLequivProdArrow_apply_fst,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Function.comp_apply]
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have hsym : eIdx.symm (Sum.inl 0) = ⟨0, hd⟩ := eIdx.symm_apply_eq.mpr h0.symm
      rw [hsym, Pi.single_eq_same, Pi.single_eq_same]
    · simp only [eDom, LinearEquiv.trans_apply, LinearEquiv.sumArrowLequivProdArrow_apply_snd,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Function.comp_apply, Pi.zero_apply]
      have hne : eIdx.symm (Sum.inr j) ≠ ⟨0, hd⟩ := by
        intro h; have := eIdx.apply_symm_apply (Sum.inr j); rw [h, h0] at this; exact Sum.inl_ne_inr this
      rw [Pi.single_eq_of_ne hne]
  rw [hdom]
  have hrep : bL.equivFun.symm (Pi.single 0 1) = bL 0 := by
    apply bL.equivFun.injective; rw [LinearEquiv.apply_symm_apply]
    ext j; simp [Module.Basis.equivFun_apply, Module.Basis.repr_self, Pi.single_apply, eq_comm]
  change (bL.equivFun.symm (Pi.single 0 1) : α → K) + (bW.equivFun.symm 0 : α → K) = v
  rw [hrep, LinearEquiv.map_zero, ZeroMemClass.coe_zero, add_zero]
  simp only [bL, Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact one_smul K v

/-- Helper: extend a linearly independent pair `(v₁, v₂)` in `α → K` to a linear equivalence
`(Fin d → K) ≃ₗ[K] (α → K)` mapping `0 ↦ v₁` and `1 ↦ v₂`. -/
private lemma exists_linearEquiv_pair {K : Type} [Field K] {α : Type} [Fintype α] [DecidableEq α]
    (v₁ v₂ : α → K) (hLI : LinearIndependent K (fun b : Bool => if b then v₂ else v₁)) :
    ∃ (h2 : 2 ≤ Fintype.card α) (e : (Fin (Fintype.card α) → K) ≃ₗ[K] (α → K)),
      e (Pi.single ⟨0, by omega⟩ 1) = v₁ ∧ e (Pi.single ⟨1, by omega⟩ 1) = v₂ := by
  let f : Fin 2 → (α → K) := fun i => if i = 0 then v₁ else v₂
  have hfLI : LinearIndependent K f := by
    let e2 : Fin 2 ≃ Bool :=
      { toFun := fun i => i ≠ 0
        invFun := fun b => if b then 1 else 0
        left_inv := fun i => by fin_cases i <;> decide
        right_inv := fun b => by cases b <;> decide }
    have hcomp : f = (fun b : Bool => if b then v₂ else v₁) ∘ e2 := by
      funext i; fin_cases i <;> simp [f, e2]
    rw [hcomp]
    exact hLI.comp e2 e2.injective
  let L : Submodule K (α → K) := Submodule.span K (Set.range f)
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
  have hdimL : Module.finrank K L = 2 := by
    rw [finrank_span_eq_card hfLI, Fintype.card_fin]
  have hdimTot : Module.finrank K (α → K) = Fintype.card α := Module.finrank_pi K
  have hsum := Submodule.finrank_add_eq_of_isCompl hLW
  have h2 : 2 ≤ Fintype.card α := by omega
  have hdimW : Module.finrank K W = Fintype.card α - 2 := by omega
  let bW : Module.Basis (Fin (Fintype.card α - 2)) K W := Module.finBasisOfFinrankEq K W hdimW
  let bL : Module.Basis (Fin 2) K L := Module.Basis.span hfLI
  let eSplit : ((Fin 2 → K) × (Fin (Fintype.card α - 2) → K)) ≃ₗ[K] (α → K) :=
    (bL.equivFun.symm.prodCongr bW.equivFun.symm).trans (Submodule.prodEquivOfIsCompl L W hLW)
  let eIdx : Fin (Fintype.card α) ≃ Fin 2 ⊕ Fin (Fintype.card α - 2) :=
    (finCongr (by omega : Fintype.card α = 2 + (Fintype.card α - 2))).trans finSumFinEquiv.symm
  let eDom : (Fin (Fintype.card α) → K) ≃ₗ[K] (Fin 2 → K) × (Fin (Fintype.card α - 2) → K) :=
    (LinearEquiv.funCongrLeft K K eIdx.symm).trans (LinearEquiv.sumArrowLequivProdArrow _ _ K K)
  refine ⟨h2, eDom.trans eSplit, ?_, ?_⟩
  · have h0 : eIdx ⟨0, by omega⟩ = Sum.inl 0 := by
      simp [eIdx, finSumFinEquiv]; rfl
    change eSplit (eDom (Pi.single ⟨0, by omega⟩ 1)) = v₁
    have hdom : eDom (Pi.single ⟨0, by omega⟩ 1) = (Pi.single 0 1, 0) := by
      ext j
      · simp only [eDom, LinearEquiv.trans_apply, LinearEquiv.sumArrowLequivProdArrow_apply_fst,
          LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Function.comp_apply]
        by_cases hj : j = 0
        · subst hj
          have hsym : eIdx.symm (Sum.inl 0) = ⟨0, by omega⟩ := eIdx.symm_apply_eq.mpr h0.symm
          rw [hsym, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : eIdx.symm (Sum.inl j) ≠ ⟨0, by omega⟩ := by
            intro h; have := eIdx.apply_symm_apply (Sum.inl j); rw [h, h0] at this
            exact hj (Sum.inl.inj this.symm)
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
      · simp only [eDom, LinearEquiv.trans_apply, LinearEquiv.sumArrowLequivProdArrow_apply_snd,
          LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.zero_apply]
        have hne : eIdx.symm (Sum.inr j) ≠ ⟨0, by omega⟩ := by
          intro h; have := eIdx.apply_symm_apply (Sum.inr j); rw [h, h0] at this
          exact Sum.inl_ne_inr this
        rw [Pi.single_eq_of_ne hne]
    rw [hdom]
    have hrep : bL.equivFun.symm (Pi.single 0 1) = bL 0 := by
      apply bL.equivFun.injective; rw [LinearEquiv.apply_symm_apply]
      ext j; simp [Module.Basis.equivFun_apply, Module.Basis.repr_self, Pi.single_apply, eq_comm]
    change (bL.equivFun.symm (Pi.single 0 1) : α → K) + (bW.equivFun.symm 0 : α → K) = v₁
    rw [hrep, LinearEquiv.map_zero, ZeroMemClass.coe_zero, add_zero]
    dsimp only [bL]; rw [Module.Basis.span_apply]; simp [f]
  · have h1 : eIdx ⟨1, by omega⟩ = Sum.inl 1 := by
      simp [eIdx, finSumFinEquiv]; rfl
    change eSplit (eDom (Pi.single ⟨1, by omega⟩ 1)) = v₂
    have hdom : eDom (Pi.single ⟨1, by omega⟩ 1) = (Pi.single 1 1, 0) := by
      ext j
      · simp only [eDom, LinearEquiv.trans_apply, LinearEquiv.sumArrowLequivProdArrow_apply_fst,
          LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
        by_cases hj : j = 1
        · subst hj
          have hsym : eIdx.symm (Sum.inl 1) = ⟨1, by omega⟩ := eIdx.symm_apply_eq.mpr h1.symm
          rw [hsym, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : eIdx.symm (Sum.inl j) ≠ ⟨1, by omega⟩ := by
            intro h; have := eIdx.apply_symm_apply (Sum.inl j); rw [h, h1] at this
            exact hj (Sum.inl.inj this.symm)
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
      · simp only [eDom, LinearEquiv.trans_apply, LinearEquiv.sumArrowLequivProdArrow_apply_snd,
          LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.zero_apply]
        have hne : eIdx.symm (Sum.inr j) ≠ ⟨1, by omega⟩ := by
          intro h; have := eIdx.apply_symm_apply (Sum.inr j); rw [h, h1] at this
          exact Sum.inl_ne_inr this
        rw [Pi.single_eq_of_ne hne]
    rw [hdom]
    have hrep : bL.equivFun.symm (Pi.single 1 1) = bL 1 := by
      apply bL.equivFun.injective; rw [LinearEquiv.apply_symm_apply]
      ext j; simp [Module.Basis.equivFun_apply, Module.Basis.repr_self, Pi.single_apply, eq_comm]
    change (bL.equivFun.symm (Pi.single 1 1) : α → K) + (bW.equivFun.symm 0 : α → K) = v₂
    rw [hrep, LinearEquiv.map_zero, ZeroMemClass.coe_zero, add_zero]
    dsimp only [bL]; rw [Module.Basis.span_apply]; simp [f]

/-- Two distinct strictly positive probability distributions on any finite type of cardinality `≥ 2`. -/
private lemma exists_two_pos_dists {α : Type} [Fintype α] [DecidableEq α]
    (h2 : 2 ≤ Fintype.card α) :
    ∃ p₁ p₂ : α → ℝ, (∀ x, 0 < p₁ x) ∧ (∀ x, 0 < p₂ x) ∧
      (∑ x, p₁ x = 1) ∧ (∑ x, p₂ x = 1) ∧ p₁ ≠ p₂ := by
  have ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  let d : ℝ := (Fintype.card α : ℝ)
  have hd : 0 < d := by positivity
  let p₁ : α → ℝ := fun _ => d⁻¹
  let δ : ℝ := (2 * d)⁻¹
  let p₂ : α → ℝ := fun x => if x = a then d⁻¹ + δ else if x = b then d⁻¹ - δ else d⁻¹
  refine ⟨p₁, p₂, fun _ => inv_pos.mpr hd, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [p₂, δ]
    split_ifs with h1 h2'
    · positivity
    · have : (2 * d)⁻¹ < d⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) hd]; linarith
      linarith
    · exact inv_pos.mpr hd
  · simp [p₁, d, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hd)]
  · have hsum : (∑ x : α, p₂ x) = (∑ _x : α, d⁻¹) + δ - δ := by
      have hrew : ∀ x : α, p₂ x = d⁻¹ + (if x = a then δ else 0) - (if x = b then δ else 0) := by
        intro x; dsimp only [p₂]
        by_cases ha : x = a
        · subst ha; simp [hab]
        · by_cases hb : x = b
          · subst hb; simp [ha]
          · simp [ha, hb]
      simp_rw [hrew]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]; simp [d, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hd)]
  · intro h
    have ha := congrFun h a
    simp only [p₁, p₂, ↓reduceIte] at ha
    have hδ : 0 < δ := by positivity
    linarith

/-- Helper: multilinear tensor evaluation against basis vectors matches `0` iff the tensor is `0`. -/
private lemma multilinear_eq_zero_of_basis_contr {K : Type} [Field K] {ι : Type}
    [Fintype ι] [DecidableEq ι]
    {Dom : ι → Type} [∀ i, Fintype (Dom i)] [∀ i, DecidableEq (Dom i)]
    {Idx : ι → Type} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    (e : ∀ i : ι, (Idx i → K) ≃ₗ[K] (Dom i → K))
    (f : (∀ i : ι, Dom i) → K)
    (h : ∀ idx : (∀ i : ι, Idx i),
      ∑ rv : (∀ i : ι, Dom i), (∏ i : ι, e i (Pi.single (idx i) 1) (rv i)) * f rv = 0) :
    ∀ rv, f rv = 0 := by
  intro rv₀
  -- Express Pi.single (rv₀ i) 1 in the basis e i
  let c : ∀ i : ι, Idx i → K := fun i => (e i).symm (Pi.single (rv₀ i) 1)
  have hrec : ∀ (i : ι) (x : Dom i),
      (∑ j : Idx i, c i j * e i (Pi.single j 1) x) = if x = rv₀ i then 1 else 0 := by
    intro i x
    have h1 : (∑ j : Idx i, c i j • e i (Pi.single j 1)) = Pi.single (rv₀ i) 1 := by
      calc (∑ j : Idx i, c i j • e i (Pi.single j 1))
          = e i (∑ j : Idx i, c i j • Pi.single j 1) := by rw [map_sum]; simp [map_smul]
        _ = e i (c i) := by
          congr 1; funext j; simp [Finset.sum_apply, Pi.single_apply]
        _ = Pi.single (rv₀ i) 1 := (e i).apply_symm_apply _
    have hx := congrFun h1 x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hx
    simpa [eq_comm] using hx
  have htot : (∑ idx : (∀ i : ι, Idx i), (∏ i : ι, c i (idx i)) *
      (∑ rv : (∀ i : ι, Dom i), (∏ i : ι, e i (Pi.single (idx i) 1) (rv i)) * f rv)) =
      f rv₀ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single rv₀]
    · have h1 : ∀ idx : (∀ i : ι, Idx i),
          (∏ i : ι, c i (idx i)) * ((∏ i : ι, e i (Pi.single (idx i) 1) (rv₀ i)) * f rv₀) =
          (∏ i : ι, c i (idx i) * e i (Pi.single (idx i) 1) (rv₀ i)) * f rv₀ := by
        intro idx; rw [Finset.prod_mul_distrib]; ring
      simp_rw [h1, ← Finset.sum_mul, ← Fintype.prod_sum (fun i j => c i j * e i (Pi.single j 1) (rv₀ i))]
      simp [hrec]
    · intro rv _ hne
      have hex : ∃ i : ι, rv i ≠ rv₀ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have h1 : ∀ idx : (∀ i : ι, Idx i),
          (∏ i : ι, c i (idx i)) * ((∏ i : ι, e i (Pi.single (idx i) 1) (rv i)) * f rv) =
          (∏ i : ι, c i (idx i) * e i (Pi.single (idx i) 1) (rv i)) * f rv := by
        intro idx; rw [Finset.prod_mul_distrib]; ring
      simp_rw [h1, ← Finset.sum_mul, ← Fintype.prod_sum (fun i j => c i j * e i (Pi.single j 1) (rv i))]
      have hz : (∏ i : ι, ∑ j : Idx i, c i j * e i (Pi.single j 1) (rv i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hrec i₀ (rv i₀), ite_eq_right_iff.mpr (fun h => absurd h hi₀)])
      rw [hz, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ rv₀) h'
  rw [← htot]
  apply Finset.sum_eq_zero; intro idx _
  rw [h idx, mul_zero]

/-- Helper: split a full basis contraction over `Fin m` into open root axes `P = {i | some i ∈ S}`
and omitted root axes `{i | some i ∉ S}` weighted by `r_omit`. -/
private lemma basis_contr_split_roots {K : Type} [Field K] {m : ℕ}
    {D : ObsDomain (Option (Fin m))} {Idx : Fin m → Type} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    (e : ∀ i : Fin m, (Idx i → K) ≃ₗ[K] (D.Dom (some i) → K))
    (S : Finset (Option (Fin m)))
    (idx : ∀ i : Fin m, Idx i) (omitI : ∀ i : Fin m, Idx i)
    (r_omit : ∀ i : Fin m, D.Dom (some i) → K)
    (h_omit : ∀ i : Fin m, e i (Pi.single (omitI i) 1) = r_omit i)
    (g : (∀ i : Fin m, D.Dom (some i)) → K) :
    (∑ rv : (∀ i : Fin m, D.Dom (some i)),
      (∏ i : Fin m, e i (Pi.single (if some i ∈ S then idx i else omitI i) 1) (rv i)) * g rv) =
    let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => some i ∈ S)
    ∑ rvP : (∀ i : P, D.Dom (some i.val)),
      (∏ i : P, e i.val (Pi.single (idx i.val) 1) (rvP i)) *
      (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
          ∀ i : Fin m, some i ∈ S → rv i =
            if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ S), r_omit i (rv i)) * g rv) := by
  dsimp only
  let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => some i ∈ S)
  let eSplit := splitPi (I := fun i => D.Dom (some i)) P
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro rvP _
  let mkRV : (∀ i : (Finset.univ \ P : Finset (Fin m)), D.Dom (some i.val)) → (∀ i : Fin m, D.Dom (some i)) :=
    fun rvPc => eSplit.symm (rvP, rvPc)
  have hImg : Finset.univ.image mkRV =
      Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
        ∀ i : Fin m, some i ∈ S → rv i =
          if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))) := by
    ext rv; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨rvPc, rfl⟩ i hi
      have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      simp only [mkRV, eSplit, splitPi, Equiv.coe_fn_symm_mk, mergeSub, hiP, ↓reduceDIte]
    · intro hrv
      refine ⟨fun i => rv i.val, funext fun i => ?_⟩
      simp only [mkRV, eSplit, splitPi, Equiv.coe_fn_symm_mk, mergeSub]
      by_cases hi : i ∈ P
      · simp only [hi, ↓reduceDIte]
        have hmem : some i ∈ S := (Finset.mem_filter.mp hi).2
        have h1 := hrv i hmem
        simp only [hi, ↓reduceDIte] at h1
        exact h1.symm
      · simp only [hi, ↓reduceDIte]
  rw [← hImg, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (eSplit.symm.injective h)).2), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro rvPc _
  rw [← Finset.prod_sdiff (Finset.subset_univ P)]
  have hPc_eq : Finset.univ \ P = Finset.univ.filter (fun i : Fin m => some i ∉ S) := by
    ext i; simp [P]
  have hP_prod : (∏ i ∈ P, e i (Pi.single (if some i ∈ S then idx i else omitI i) 1)
      (eSplit.symm (rvP, rvPc) i)) = ∏ i : P, e i.val (Pi.single (idx i.val) 1) (rvP i) := by
    rw [← Finset.prod_coe_sort P]
    apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
    have hmem : some i ∈ S := (Finset.mem_filter.mp hi).2
    simp only [hmem, ↓reduceIte, eSplit, splitPi, Equiv.coe_fn_symm_mk, mergeSub, hi, ↓reduceDIte]
  have hPc_prod : (∏ i ∈ Finset.univ \ P,
      e i (Pi.single (if some i ∈ S then idx i else omitI i) 1)
        (eSplit.symm (rvP, rvPc) i)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ S), r_omit i (mkRV rvPc i) := by
    apply Finset.prod_congr hPc_eq; intro i hi
    have hnot : some i ∉ S := (Finset.mem_filter.mp hi).2
    simp only [hnot, ↓reduceIte, h_omit i]
    rfl
  rw [hP_prod, hPc_prod]; ring

/-- **HEADLINE THEOREM 4 (`colliderStar_no_field_separation` — Pure Collider Star Field-to-Positive-Real
Lifting):**
On ANY pure collider star `colliderStarGraph m` (`R₁, ..., R_m → C`), with ANY partial-scope
premises `𝒟` and ANY target `(X_T, Y_T)` (including arbitrary disconnected scopes), if ANY field
`K` admits a normalized twin `(M₁, M₂)` with entrywise nonzero root marginals on retained premise
axes, then `colliderStarGraph m` admits a **strictly positive real** twin on the **exact same
finite domains `D`**, so `¬ PGIdentifiableOn (colliderStarGraph m) D 𝒟 X_T Y_T`. -/
theorem colliderStar_no_field_separation {K : Type} [Field K] {m : ℕ}
    {D : ObsDomain (Option (Fin m))}
    {𝒟 : Finset (Finset (Option (Fin m)) × Finset (Option (Fin m)))}
    {X_T Y_T : Finset (Option (Fin m))}
    (M₁ M₂ : ColliderStarKModel K m D)
    (hPrem : ∀ p ∈ 𝒟, ∀ obs, M₁.evalQXY p.1 p.2 obs = M₂.evalQXY p.1 p.2 obs)
    (hNZ : ∀ p ∈ 𝒟, ∀ i : Fin m, some i ∈ p.1 \ p.2 → ∀ x, M₁.r i x ≠ 0)
    (hDiff : ∃ obs, M₁.evalQXY X_T Y_T obs ≠ M₂.evalQXY X_T Y_T obs) :
    ¬ PGIdentifiableOn (colliderStarGraph m) D 𝒟 X_T Y_T := by
  classical
  -- Step 1: Every root retained as an outcome in any premise has equal marginal in M₁ and M₂.
  have hRootEq_of_prem : ∀ p ∈ 𝒟, ∀ i : Fin m, some i ∈ p.1 \ p.2 → M₁.r i = M₂.r i :=
    fun p hp i hi => ColliderStarKModel.marginal_root M₁ M₂ p.1 p.2 (hPrem p hp) i hi
  -- Case A: Some root retained in X_T \ Y_T has M₁.r i₀ ≠ M₂.r i₀.
  by_cases hCaseA : ∃ i₀ : Fin m, some i₀ ∈ X_T \ Y_T ∧ M₁.r i₀ ≠ M₂.r i₀
  · rcases hCaseA with ⟨i₀, hi₀T, hrne⟩
    have hcard_i₀ : 2 ≤ Fintype.card (D.Dom (some i₀)) := by
      by_contra hlt
      have hle : Fintype.card (D.Dom (some i₀)) ≤ 1 := by omega
      have hsub : Subsingleton (D.Dom (some i₀)) := Fintype.card_le_one_iff_subsingleton.mp hle
      apply hrne; funext x
      have huniv : (Finset.univ : Finset (D.Dom (some i₀))) = {x} := by
        ext y; simp [Subsingleton.elim y x]
      have h1 := M₁.r_sum_one i₀; have h2 := M₂.r_sum_one i₀
      rw [huniv, Finset.sum_singleton] at h1 h2
      rw [h1, h2]
    obtain ⟨p₁₀, p₂₀, hp₁₀_pos, hp₂₀_pos, hp₁₀_sum, hp₂₀_sum, hp_ne⟩ := exists_two_pos_dists hcard_i₀
    let r₁R : ∀ i : Fin m, D.Dom (some i) → ℝ := fun i x =>
      if hi : i = i₀ then p₁₀ (cast (congrArg (fun j => D.Dom (some j)) hi) x)
      else ((Fintype.card (D.Dom (some i)) : ℝ))⁻¹
    let r₂R : ∀ i : Fin m, D.Dom (some i) → ℝ := fun i x =>
      if hi : i = i₀ then p₂₀ (cast (congrArg (fun j => D.Dom (some j)) hi) x)
      else ((Fintype.card (D.Dom (some i)) : ℝ))⁻¹
    let κR : D.Dom none → (∀ i : Fin m, D.Dom (some i)) → ℝ :=
      fun _ _ => ((Fintype.card (D.Dom none) : ℝ))⁻¹
    have hr₁_pos : ∀ i x, 0 < r₁R i x := fun i x => by
      dsimp only [r₁R]; split_ifs with hi
      · exact hp₁₀_pos _
      · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hr₂_pos : ∀ i x, 0 < r₂R i x := fun i x => by
      dsimp only [r₂R]; split_ifs with hi
      · exact hp₂₀_pos _
      · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hr₁_sum : ∀ i, ∑ x : D.Dom (some i), r₁R i x = 1 := fun i => by
      dsimp only [r₁R]; split_ifs with hi
      · subst hi; exact hp₁₀_sum
      · have hne : (Fintype.card (D.Dom (some i)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
        simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]
    have hr₂_sum : ∀ i, ∑ x : D.Dom (some i), r₂R i x = 1 := fun i => by
      dsimp only [r₂R]; split_ifs with hi
      · subst hi; exact hp₂₀_sum
      · have hne : (Fintype.card (D.Dom (some i)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
        simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]
    have hκ_pos : ∀ c rv, 0 < κR c rv := fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hκ_sum : ∀ rv, ∑ c : D.Dom none, κR c rv = 1 := fun _ => by
      have hne : (Fintype.card (D.Dom none) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
      simp [κR, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]
    let SCM₁ := mkColliderStarSCM r₁R (fun i x => le_of_lt (hr₁_pos i x)) hr₁_sum
      κR (fun c rv => le_of_lt (hκ_pos c rv)) hκ_sum
    let SCM₂ := mkColliderStarSCM r₂R (fun i x => le_of_lt (hr₂_pos i x)) hr₂_sum
      κR (fun c rv => le_of_lt (hκ_pos c rv)) hκ_sum
    -- Helper: for constant κR, evalQXY depends only on r_i for i ∈ X \ Y!
    have hConstEval : ∀ (rR : ∀ i : Fin m, D.Dom (some i) → ℝ)
        (hr_sum : ∀ i, ∑ x : D.Dom (some i), rR i x = 1)
        (X Y : Finset (Option (Fin m))) (obs : ObsAssign D),
        ({ r := rR, r_sum_one := hr_sum, κ := κR, κ_sum_one := hκ_sum } :
          ColliderStarKModel ℝ m D).evalQXY X Y obs =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X \ Y), rR i (obs (some i))) *
        (if none ∈ X \ Y then ((Fintype.card (D.Dom none) : ℝ))⁻¹ else 1) := by
      intro rR hr_sum X Y obs
      rw [ColliderStarKModel.evalQXY_factored]
      congr 1
      split_ifs with h0
      · simp only [κR, ← Finset.sum_mul]
        rw [sum_omitted_roots_eq_one rR hr_sum (X ∪ Y) (fun i => obs (some i)), one_mul]
      · rfl
    intro hID
    have hAgree : ∀ p ∈ 𝒟, ∀ obs, SCM₁.QXY p.1 p.2 obs = SCM₂.QXY p.1 p.2 obs := by
      intro p hp obs
      rw [mkColliderStarSCM_QXY, mkColliderStarSCM_QXY, hConstEval, hConstEval]
      congr 1
      apply Finset.prod_congr rfl; intro i hi
      have hne_i : i ≠ i₀ := by
        intro h; subst h
        exact hrne (hRootEq_of_prem p hp i (Finset.mem_filter.mp hi).2)
      simp [r₁R, r₂R, hne_i]
    have hEqT := hID SCM₁ SCM₂
      (mkColliderStarSCM_isPositive r₁R hr₁_pos hr₁_sum κR hκ_pos hκ_sum)
      (mkColliderStarSCM_isPositive r₂R hr₂_pos hr₂_sum κR hκ_pos hκ_sum) hAgree
    -- Pick x₀ where p₁₀ x₀ ≠ p₂₀ x₀
    have ⟨x₀, hx₀⟩ : ∃ x₀, p₁₀ x₀ ≠ p₂₀ x₀ := by
      by_contra h; push Not at h; exact hp_ne (funext h)
    let obs₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
    let obs₁ : ObsAssign D := Function.update obs₀ (some i₀) x₀
    have hT1 := hEqT obs₁
    rw [mkColliderStarSCM_QXY, mkColliderStarSCM_QXY, hConstEval, hConstEval] at hT1
    have hfac_pos : 0 < (if none ∈ X_T \ Y_T then ((Fintype.card (D.Dom none) : ℝ))⁻¹ else 1) := by
      split_ifs <;> positivity
    have hProdEq := mul_right_cancel₀ (ne_of_gt hfac_pos) hT1
    -- Split off i₀ from the product
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀T⟩
    rw [← Finset.mul_prod_erase _ _ hi₀_mem, ← Finset.mul_prod_erase _ _ hi₀_mem] at hProdEq
    have hRestEq : (∏ i ∈ (Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T)).erase i₀, r₁R i (obs₁ (some i))) =
        (∏ i ∈ (Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T)).erase i₀, r₂R i (obs₁ (some i))) := by
      apply Finset.prod_congr rfl; intro i hi
      simp [r₁R, r₂R, (Finset.mem_erase.mp hi).1]
    have hRestPos : 0 < ∏ i ∈ (Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T)).erase i₀, r₂R i (obs₁ (some i)) :=
      Finset.prod_pos fun i _ => hr₂_pos i _
    rw [hRestEq] at hProdEq
    have hrEq := mul_right_cancel₀ (ne_of_gt hRestPos) hProdEq
    simp only [r₁R, r₂R, ↓reduceDIte, cast_eq, obs₁, Function.update_self] at hrEq
    exact hx₀ hrEq
  -- Case B & C: Every root retained in X_T \ Y_T has M₁.r i = M₂.r i!
  · push Not at hCaseA
    -- First show `none ∈ X_T \ Y_T` (otherwise M₁ and M₂ agree on (X_T, Y_T), contradicting hDiff!)
    have h0T : none ∈ X_T \ Y_T := by
      by_contra hnot0
      rcases hDiff with ⟨obs, hne⟩
      apply hne
      rw [M₁.evalQXY_factored, M₂.evalQXY_factored, if_neg hnot0, if_neg hnot0]
      congr 1
      apply Finset.prod_congr rfl; intro i hi
      rw [hCaseA i (Finset.mem_filter.mp hi).2]
    -- Also show `2 ≤ Fintype.card (D.Dom none)` (otherwise κ is identically 1!)
    have hcard_C : 2 ≤ Fintype.card (D.Dom none) := by
      by_contra hlt
      have hle : Fintype.card (D.Dom none) ≤ 1 := by omega
      have hsub : Subsingleton (D.Dom none) := Fintype.card_le_one_iff_subsingleton.mp hle
      have hκ_one : ∀ (M : ColliderStarKModel K m D) c rv, M.κ c rv = 1 := by
        intro M c rv
        have huniv : (Finset.univ : Finset (D.Dom none)) = {c} := by
          ext y; simp [Subsingleton.elim y c]
        have h1 := M.κ_sum_one rv
        rwa [huniv, Finset.sum_singleton] at h1
      rcases hDiff with ⟨obs, hne⟩
      apply hne
      rw [M₁.evalQXY_factored, M₂.evalQXY_factored, if_pos h0T, if_pos h0T]
      have hP1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T), M₁.r i (obs (some i))) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T), M₂.r i (obs (some i))) :=
        Finset.prod_congr rfl fun i hi => by rw [hCaseA i (Finset.mem_filter.mp hi).2]
      rw [hP1]; congr 1
      -- Both sums over omitted roots equal 1 since κ = 1
      have hSum1 : ∀ (M : ColliderStarKModel K m D),
          (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
              ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i = obs (some i)),
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T), M.r i (rv i)) * M.κ (obs none) rv) = 1 := by
        intro M
        simp_rw [hκ_one M, mul_one]
        exact sum_omitted_roots_eq_one M.r M.r_sum_one (X_T ∪ Y_T) (fun i => obs (some i))
      rw [hSum1 M₁, hSum1 M₂]
    -- Step 2: For each root i, build matching K-basis and ℝ-basis indexed by Idx i = Fin (card (Dom (some i))).
    let Idx : Fin m → Type := fun i => Fin (Fintype.card (D.Dom (some i)))
    have hcard_pos : ∀ i : Fin m, 0 < Fintype.card (D.Dom (some i)) := fun i => Fintype.card_pos
    have hcard_ge2 : ∀ i : Fin m, M₁.r i ≠ M₂.r i → 2 ≤ Fintype.card (D.Dom (some i)) := by
      intro i hne
      exact (exists_linearEquiv_pair (M₁.r i) (M₂.r i)
        (linearIndependent_pair_of_sum_one (M₁.r_sum_one i) (M₂.r_sum_one i) hne)).1
    -- Construct K-bases `eK i` with `0 ↦ M₁.r i` and (if M₁.r i ≠ M₂.r i) `1 ↦ M₂.r i`
    have heK_ex : ∀ i : Fin m, ∃ eK : (Idx i → K) ≃ₗ[K] (D.Dom (some i) → K),
        eK (Pi.single ⟨0, hcard_pos i⟩ 1) = M₁.r i ∧
        (∀ hne : M₁.r i ≠ M₂.r i, eK (Pi.single ⟨1, by have := hcard_ge2 i hne; omega⟩ 1) = M₂.r i) := by
      intro i
      by_cases heq : M₁.r i = M₂.r i
      · have hne0 : M₁.r i ≠ 0 := by
          intro h0; have h1 := M₁.r_sum_one i; simp [h0] at h1
        obtain ⟨eK, he0⟩ := exists_linearEquiv_single (M₁.r i) hne0
        exact ⟨eK, he0, fun hne => absurd heq hne⟩
      · obtain ⟨_, eK, he0, he1⟩ := exists_linearEquiv_pair (M₁.r i) (M₂.r i)
          (linearIndependent_pair_of_sum_one (M₁.r_sum_one i) (M₂.r_sum_one i) heq)
        exact ⟨eK, he0, fun _ => he1⟩
    choose eK heK0 heK1 using heK_ex
    -- Construct strictly positive real root distributions `r₁R, r₂R` and ℝ-bases `eR i` with the SAME pattern!
    have heR_ex : ∀ i : Fin m,
        ∃ (p₁ p₂ : D.Dom (some i) → ℝ) (eR : (Idx i → ℝ) ≃ₗ[ℝ] (D.Dom (some i) → ℝ)),
          (∀ x, 0 < p₁ x) ∧ (∀ x, 0 < p₂ x) ∧
          (∑ x, p₁ x = 1) ∧ (∑ x, p₂ x = 1) ∧
          (M₁.r i = M₂.r i → p₁ = p₂) ∧
          eR (Pi.single ⟨0, hcard_pos i⟩ 1) = p₁ ∧
          (∀ hne : M₁.r i ≠ M₂.r i, eR (Pi.single ⟨1, by have := hcard_ge2 i hne; omega⟩ 1) = p₂) := by
      intro i
      by_cases heq : M₁.r i = M₂.r i
      · let p : D.Dom (some i) → ℝ := fun _ => ((Fintype.card (D.Dom (some i)) : ℝ))⁻¹
        have hp_pos : ∀ x, 0 < p x := fun _ => inv_pos.mpr (Nat.cast_pos.mpr (hcard_pos i))
        have hp_sum : ∑ x, p x = 1 := by
          have hne : (Fintype.card (D.Dom (some i)) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hcard_pos i))
          simp [p, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]
        have hp_ne0 : p ≠ 0 := by
          intro h0; have := hp_pos (Classical.choice (D.nonempty (some i))); simp [h0] at this
        obtain ⟨eR, he0⟩ := exists_linearEquiv_single p hp_ne0
        exact ⟨p, p, eR, hp_pos, hp_pos, hp_sum, hp_sum, fun _ => rfl, he0, fun hne => absurd heq hne⟩
      · obtain ⟨p₁, p₂, hp₁_pos, hp₂_pos, hp₁_sum, hp₂_sum, hp_ne⟩ := exists_two_pos_dists (hcard_ge2 i heq)
        obtain ⟨_, eR, he0, he1⟩ := exists_linearEquiv_pair p₁ p₂
          (linearIndependent_pair_of_sum_one hp₁_sum hp₂_sum hp_ne)
        exact ⟨p₁, p₂, eR, hp₁_pos, hp₂_pos, hp₁_sum, hp₂_sum, fun h => absurd h heq, he0, fun _ => he1⟩
    choose r₁R r₂R eR hr₁_pos hr₂_pos hr₁_sum hr₂_sum hr_eq heR0 heR1 using heR_ex
    -- Helper index selector for omitted root `i` in model `b : Bool` (false = 1, true = 2)
    let omitIdx : Bool → ∀ i : Fin m, Idx i := fun b i =>
      if h : b = true ∧ M₁.r i ≠ M₂.r i then ⟨1, by have := hcard_ge2 i h.2; omega⟩
      else ⟨0, hcard_pos i⟩
    have heK_omit : ∀ (b : Bool) (i : Fin m),
        eK i (Pi.single (omitIdx b i) 1) = if b then M₂.r i else M₁.r i := by
      intro b i; dsimp only [omitIdx]
      cases b with
      | false =>
        have hne : ¬ (false = true ∧ M₁.r i ≠ M₂.r i) := by simp
        rw [dite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (by simp)]
        exact heK0 i
      | true =>
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        by_cases hne : M₁.r i ≠ M₂.r i
        · rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hne⟩)]
          exact heK1 i hne
        · push Not at hne
          rw [dite_eq_right_of_eq_false (eq_false (fun h => h.2 hne))]
          rw [← hne]; exact heK0 i
    have heR_omit : ∀ (b : Bool) (i : Fin m),
        eR i (Pi.single (omitIdx b i) 1) = if b then r₂R i else r₁R i := by
      intro b i; dsimp only [omitIdx]
      cases b with
      | false =>
        have hne : ¬ (false = true ∧ M₁.r i ≠ M₂.r i) := by simp
        rw [dite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (by simp)]
        exact heR0 i
      | true =>
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        by_cases hne : M₁.r i ≠ M₂.r i
        · rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hne⟩)]
          exact heR1 i hne
        · push Not at hne
          rw [dite_eq_right_of_eq_false (eq_false (fun h => h.2 hne))]
          rw [← hr_eq i hne]; exact heR0 i
    -- Step 3: Define the bipartite equality graph on `Bool × (∀ i, Idx i)` induced by premises with `none ∈ p.1 \ p.2`.
    let Edge : (Bool × (∀ i : Fin m, Idx i)) → (Bool × (∀ i : Fin m, Idx i)) → Prop :=
      fun u v => ∃ p ∈ 𝒟, none ∈ p.1 \ p.2 ∧
        ∃ idx : (∀ i : Fin m, Idx i),
          let idxF : ∀ i : Fin m, Idx i := fun i => if some i ∈ p.1 ∪ p.2 then idx i else omitIdx false i
          let idxT : ∀ i : Fin m, Idx i := fun i => if some i ∈ p.1 ∪ p.2 then idx i else omitIdx true i
          (u = (false, idxF) ∧ v = (true, idxT)) ∨ (u = (true, idxT) ∧ v = (false, idxF))
    let Comp := Relation.ReflTransGen Edge
    -- Step 4: For EVERY outcome `c : D.Dom none`, the K-basis evaluation of `κ_b(c, ·)` is invariant along `Edge` (hence `Comp`)!
    let evalK_basis : D.Dom none → Bool × (∀ i : Fin m, Idx i) → K :=
      fun c u => ∑ rv : (∀ i : Fin m, D.Dom (some i)),
        (∏ i : Fin m, eK i (Pi.single (u.2 i) 1) (rv i)) * (if u.1 then M₂.κ c rv else M₁.κ c rv)
    have hPrem_K_eq : ∀ p ∈ 𝒟, none ∈ p.1 \ p.2 → ∀ (c : D.Dom none) (idx : ∀ i : Fin m, Idx i),
        evalK_basis c (false, fun i => if some i ∈ p.1 ∪ p.2 then idx i else omitIdx false i) =
        evalK_basis c (true, fun i => if some i ∈ p.1 ∪ p.2 then idx i else omitIdx true i) := by
      intro p hp h0p c idx
      -- First prove the uncontracted premise identity (after canceling nonzero retained root factors!)
      have hPtEq : ∀ rv₀ : (∀ i : Fin m, D.Dom (some i)),
          (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
              ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i = rv₀ i),
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2), M₁.r i (rv i)) * M₁.κ c rv) =
          (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
              ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i = rv₀ i),
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2), M₂.r i (rv i)) * M₂.κ c rv) := by
        intro rv₀
        let obs : ObsAssign D := fun v => match v with | none => c | some i => rv₀ i
        have hE := hPrem p hp obs
        rw [M₁.evalQXY_factored, M₂.evalQXY_factored, if_pos h0p, if_pos h0p] at hE
        have hPeq : (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ p.1 \ p.2), M₁.r i (obs (some i))) =
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ p.1 \ p.2), M₂.r i (obs (some i))) :=
          Finset.prod_congr rfl fun i hi => by rw [hRootEq_of_prem p hp i (Finset.mem_filter.mp hi).2]
        have hPnz : (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ p.1 \ p.2), M₁.r i (obs (some i))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi => hNZ p hp i (Finset.mem_filter.mp hi).2 _
        rw [hPeq] at hE
        exact mul_left_cancel₀ (hPeq ▸ hPnz) hE
      -- Contract hPtEq against `∏_{i ∈ P} eK i (Pi.single (idx i) 1) (rv₀ i)` over `rv₀ : ∀ i ∈ P, ...`!
      let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => some i ∈ p.1 ∪ p.2)
      have hExpand : ∀ (b : Bool),
          evalK_basis c (b, fun i => if some i ∈ p.1 ∪ p.2 then idx i else omitIdx b i) =
          ∑ rvP : (∀ i : P, D.Dom (some i.val)),
            (∏ i : P, eK i.val (Pi.single (idx i.val) 1) (rvP i)) *
            (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
                ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i =
                  if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2),
                (if b then M₂.r i else M₁.r i) (rv i)) *
              (if b then M₂.κ c rv else M₁.κ c rv)) := fun b =>
        basis_contr_split_roots eK (p.1 ∪ p.2) idx (omitIdx b)
          (fun i => if b then M₂.r i else M₁.r i) (heK_omit b) (fun rv => if b then M₂.κ c rv else M₁.κ c rv)
      rw [hExpand false, hExpand true]
      apply Finset.sum_congr rfl; intro rvP _
      congr 1
      simpa using hPtEq (fun i => if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i)))
    have hComp_K_eq : ∀ c u v, Comp u v → evalK_basis c u = evalK_basis c v := by
      intro c u v h
      induction h with
      | refl => rfl
      | tail _ hstep ih =>
        rw [ih]
        rcases hstep with ⟨p, hp, h0p, idx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hPrem_K_eq p hp h0p c idx
        · exact (hPrem_K_eq p hp h0p c idx).symm
    -- Step 5: Show there exists a target index pair `(false, tF), (true, tT)` in DIFFERENT `Comp` components!
    have hNotComp : ∃ idxT : (∀ i : Fin m, Idx i),
        ¬ Comp (false, fun i => if some i ∈ X_T ∪ Y_T then idxT i else omitIdx false i)
               (true,  fun i => if some i ∈ X_T ∪ Y_T then idxT i else omitIdx true i) := by
      by_contra hall; push Not at hall
      -- If every target pair is in the same component, then evalK_basis agrees on all target indices,
      -- which by multilinear_eq_zero_of_basis_contr forces M₁.evalQXY X_T Y_T = M₂.evalQXY X_T Y_T!
      rcases hDiff with ⟨obs, hne⟩
      apply hne
      rw [M₁.evalQXY_factored, M₂.evalQXY_factored,
          ite_eq_left_iff.mpr (fun h => absurd h0T h),
          ite_eq_left_iff.mpr (fun h => absurd h0T h)]
      have hPeq : (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T), M₁.r i (obs (some i))) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T), M₂.r i (obs (some i))) :=
        Finset.prod_congr rfl fun i hi => by rw [hCaseA i (Finset.mem_filter.mp hi).2]
      rw [hPeq]; congr 1
      let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => some i ∈ X_T ∪ Y_T)
      -- Define f_diff : (∀ i : P, Dom (some i)) → K as LHS - RHS of the target sum
      let fDiff : (∀ i : P, D.Dom (some i.val)) → K := fun rvP =>
        (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
            ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i =
              if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T), M₁.r i (rv i)) * M₁.κ (obs none) rv) -
        (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
            ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i =
              if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T), M₂.r i (rv i)) * M₂.κ (obs none) rv)
      have hf0 : ∀ rvP : (∀ i : P, D.Dom (some i.val)), fDiff rvP = 0 :=
        multilinear_eq_zero_of_basis_contr
          (ι := ↥P) (Dom := fun i : P => D.Dom (some i.val)) (Idx := fun i : P => Idx i.val)
          (fun i => eK i.val) fDiff (by
            intro idxP
            let idxAll : ∀ i : Fin m, Idx i := fun i =>
              if hi : i ∈ P then idxP ⟨i, hi⟩ else ⟨0, hcard_pos i⟩
            have hC := hComp_K_eq (obs none) _ _ (hall idxAll)
            have hExp : ∀ (b : Bool),
                evalK_basis (obs none) (b, fun i => if some i ∈ X_T ∪ Y_T then idxAll i else omitIdx b i) =
                ∑ rvP : (∀ i : P, D.Dom (some i.val)),
                  (∏ i : P, eK i.val (Pi.single (idxP i) 1) (rvP i)) *
                  (∑ rvf ∈ Finset.univ.filter (fun rvf : (∀ i : Fin m, D.Dom (some i)) =>
                      ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rvf i =
                        if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
                    (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T),
                      (if b then M₂.r i else M₁.r i) (rvf i)) *
                    (if b then M₂.κ (obs none) rvf else M₁.κ (obs none) rvf)) := by
              intro b
              have hsp := basis_contr_split_roots eK (X_T ∪ Y_T) idxAll (omitIdx b)
                (fun i => if b then M₂.r i else M₁.r i) (heK_omit b)
                (fun rv => if b then M₂.κ (obs none) rv else M₁.κ (obs none) rv)
              dsimp only [evalK_basis]
              rw [hsp]
              apply Finset.sum_congr rfl; intro rvP _
              congr 1
              apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
              have hiP : i ∈ P := hi
              simp only [idxAll, hiP, ↓reduceDIte]
            have hsub : (∑ rvP : (∀ i : P, D.Dom (some i.val)),
                (∏ i : P, eK i.val (Pi.single (idxP i) 1) (rvP i)) * fDiff rvP) =
                evalK_basis (obs none) (false, fun i => if some i ∈ X_T ∪ Y_T then idxAll i else omitIdx false i) -
                evalK_basis (obs none) (true, fun i => if some i ∈ X_T ∪ Y_T then idxAll i else omitIdx true i) := by
              rw [hExp false, hExp true, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro rvP _; simp only [fDiff, mul_sub]; rfl
            exact hsub.trans (by rw [hC, sub_self]))
      have h0obs := hf0 (fun i => obs (some i.val))
      dsimp only [fDiff] at h0obs
      have hfilt_eq : Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
            ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i =
              if hi : i ∈ P then obs (some i) else Classical.choice (D.nonempty (some i))) =
          Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
            ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i = obs (some i)) := by
        ext rv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h i hi <;>
          have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        · simpa [hiP] using h i hi
        · simpa [hiP] using h i hi
      rw [hfilt_eq] at h0obs
      exact sub_eq_zero.mp h0obs
    -- Step 6: Build the strictly positive real twin using the connected component indicator `δ`!
    rcases hNotComp with ⟨idxT, hNotCompT⟩
    let u₀ : Bool × (∀ i : Fin m, Idx i) :=
      (false, fun i => if some i ∈ X_T ∪ Y_T then idxT i else omitIdx false i)
    let δ : Bool → (∀ i : Fin m, Idx i) → ℝ := fun b idx => if Comp u₀ (b, idx) then 1 else 0
    -- Convert `δ b` back to standard coordinates via dual basis of `eR`
    let Δ : Bool → (∀ i : Fin m, D.Dom (some i)) → ℝ := fun b rv =>
      ∑ idx : (∀ i : Fin m, Idx i),
        (∏ i : Fin m, (eR i).symm (Pi.single (rv i) 1) (idx i)) * δ b idx
    -- Contraction of `Δ b` against `eR`-basis vectors recovers `δ b` identically!
    have hΔ_contr : ∀ (b : Bool) (idx₀ : ∀ i : Fin m, Idx i),
        (∑ rv : (∀ i : Fin m, D.Dom (some i)),
          (∏ i : Fin m, eR i (Pi.single (idx₀ i) 1) (rv i)) * Δ b rv) = δ b idx₀ := by
      intro b idx₀
      dsimp only [Δ]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have horth : ∀ (i : Fin m) (j₀ j : Idx i),
          (∑ x : D.Dom (some i), eR i (Pi.single j₀ 1) x * (eR i).symm (Pi.single x 1) j) =
          if j = j₀ then 1 else 0 := by
        intro i j₀ j
        have h1 : (∑ x : D.Dom (some i), eR i (Pi.single j₀ 1) x • (eR i).symm (Pi.single x 1)) =
            Pi.single j₀ 1 := by
          calc (∑ x : D.Dom (some i), eR i (Pi.single j₀ 1) x • (eR i).symm (Pi.single x 1))
              = (eR i).symm (∑ x : D.Dom (some i), eR i (Pi.single j₀ 1) x • Pi.single x 1) := by
                rw [map_sum]; simp [map_smul]
            _ = (eR i).symm (eR i (Pi.single j₀ 1)) := by
                congr 1; funext x; simp [Finset.sum_apply, Pi.single_apply]
            _ = Pi.single j₀ 1 := (eR i).symm_apply_apply _
        have hj := congrFun h1 j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hj
        simpa [eq_comm] using hj
      rw [Finset.sum_eq_single idx₀]
      · have h1 : ∀ rv : (∀ i : Fin m, D.Dom (some i)),
            (∏ i : Fin m, eR i (Pi.single (idx₀ i) 1) (rv i)) *
            ((∏ i : Fin m, (eR i).symm (Pi.single (rv i) 1) (idx₀ i)) * δ b idx₀) =
            (∏ i : Fin m, eR i (Pi.single (idx₀ i) 1) (rv i) * (eR i).symm (Pi.single (rv i) 1) (idx₀ i)) * δ b idx₀ := by
          intro rv; rw [Finset.prod_mul_distrib]; ring
        simp_rw [h1, ← Finset.sum_mul,
          ← Fintype.prod_sum (fun i x => eR i (Pi.single (idx₀ i) 1) x * (eR i).symm (Pi.single x 1) (idx₀ i))]
        simp [horth]
      · intro idx _ hne
        have hex : ∃ i : Fin m, idx i ≠ idx₀ i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        have h1 : ∀ rv : (∀ i : Fin m, D.Dom (some i)),
            (∏ i : Fin m, eR i (Pi.single (idx₀ i) 1) (rv i)) *
            ((∏ i : Fin m, (eR i).symm (Pi.single (rv i) 1) (idx i)) * δ b idx) =
            (∏ i : Fin m, eR i (Pi.single (idx₀ i) 1) (rv i) * (eR i).symm (Pi.single (rv i) 1) (idx i)) * δ b idx := by
          intro rv; rw [Finset.prod_mul_distrib]; ring
        simp_rw [h1, ← Finset.sum_mul,
          ← Fintype.prod_sum (fun i x => eR i (Pi.single (idx₀ i) 1) x * (eR i).symm (Pi.single x 1) (idx i))]
        have hz : (∏ i : Fin m, ∑ x : D.Dom (some i),
            eR i (Pi.single (idx₀ i) 1) x * (eR i).symm (Pi.single x 1) (idx i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by rw [horth i₀ (idx₀ i₀) (idx i₀), ite_eq_right_iff.mpr (fun h => absurd h hi₀)])
        rw [hz, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ idx₀) h'
    -- Pick two distinct outcomes c₀ ≠ c₁ in D.Dom none and small ε > 0
    have ⟨c₀, c₁, hcne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (D.Dom none))
    let B : ℝ := 1 + ∑ b : Bool, ∑ rv : (∀ i : Fin m, D.Dom (some i)), |Δ b rv|
    have hB : 0 < B := by
      have h0 : 0 ≤ ∑ b : Bool, ∑ rv : (∀ i : Fin m, D.Dom (some i)), |Δ b rv| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hBound : ∀ b rv, |Δ b rv| < B := by
      intro b rv
      have hle : |Δ b rv| ≤ ∑ b' : Bool, ∑ rv' : (∀ i : Fin m, D.Dom (some i)), |Δ b' rv'| := by
        calc |Δ b rv| ≤ ∑ rv' : (∀ i : Fin m, D.Dom (some i)), |Δ b rv'| :=
              Finset.single_le_sum (f := fun rv' : (∀ i : Fin m, D.Dom (some i)) => |Δ b rv'|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ rv)
          _ ≤ ∑ b' : Bool, ∑ rv' : (∀ i : Fin m, D.Dom (some i)), |Δ b' rv'| :=
              Finset.single_le_sum (f := fun b' : Bool => ∑ rv' : (∀ i : Fin m, D.Dom (some i)), |Δ b' rv'|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      linarith
    let dC : ℝ := (Fintype.card (D.Dom none) : ℝ)
    have hdC : 0 < dC := Nat.cast_pos.mpr (by omega)
    let ε : ℝ := (2 * dC * B)⁻¹
    have hε : 0 < ε := by positivity
    let κR : Bool → D.Dom none → (∀ i : Fin m, D.Dom (some i)) → ℝ := fun b c rv =>
      dC⁻¹ + (if c = c₀ then ε * Δ b rv else if c = c₁ then -(ε * Δ b rv) else 0)
    have hκR_pos : ∀ b c rv, 0 < κR b c rv := by
      intro b c rv
      dsimp only [κR]
      have hsmall : ε * |Δ b rv| < dC⁻¹ := by
        have h1 : ε * |Δ b rv| < ε * B := mul_lt_mul_of_pos_left (hBound b rv) hε
        have h2 : ε * B = (2 * dC)⁻¹ := by
          dsimp only [ε]; field_simp [ne_of_gt hdC, ne_of_gt hB]
        have h3 : (2 * dC)⁻¹ < dC⁻¹ := by rw [inv_lt_inv₀ (by positivity) hdC]; linarith
        linarith
      have hle : |ε * Δ b rv| < dC⁻¹ := by rwa [abs_mul, abs_of_pos hε]
      split_ifs with h1 h2
      · linarith [neg_abs_le (ε * Δ b rv)]
      · linarith [le_abs_self (ε * Δ b rv)]
      · rw [add_zero]; exact inv_pos.mpr hdC
    have hκR_sum : ∀ b rv, ∑ c : D.Dom none, κR b c rv = 1 := by
      intro b rv
      have hrew : ∀ c : D.Dom none, κR b c rv =
          dC⁻¹ + (if c = c₀ then ε * Δ b rv else 0) - (if c = c₁ then ε * Δ b rv else 0) := by
        intro c; dsimp only [κR]
        by_cases h0' : c = c₀
        · subst h0'; simp [hcne]
        · by_cases h1' : c = c₁
          · subst h1'; simp [h0']; ring
          · simp [h0', h1']
      simp_rw [hrew]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      simp [dC, Finset.sum_const, nsmul_eq_mul]
    let SCM₁ := mkColliderStarSCM r₁R (fun i x => le_of_lt (hr₁_pos i x)) hr₁_sum
      (κR false) (fun c rv => le_of_lt (hκR_pos false c rv)) (hκR_sum false)
    let SCM₂ := mkColliderStarSCM r₂R (fun i x => le_of_lt (hr₂_pos i x)) hr₂_sum
      (κR true) (fun c rv => le_of_lt (hκR_pos true c rv)) (hκR_sum true)
    -- Show SCM₁ and SCM₂ agree on EVERY premise p ∈ 𝒟
    have hAgree : ∀ p ∈ 𝒟, ∀ obs, SCM₁.QXY p.1 p.2 obs = SCM₂.QXY p.1 p.2 obs := by
      intro p hp obs
      rw [mkColliderStarSCM_QXY, mkColliderStarSCM_QXY,
          ColliderStarKModel.evalQXY_factored, ColliderStarKModel.evalQXY_factored]
      have hPeq : (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ p.1 \ p.2), r₁R i (obs (some i))) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ p.1 \ p.2), r₂R i (obs (some i))) :=
        Finset.prod_congr rfl fun i hi => by
          rw [hr_eq i (hRootEq_of_prem p hp i (Finset.mem_filter.mp hi).2)]
      apply congrArg₂ (· * ·) hPeq
      by_cases h0p : none ∈ p.1 \ p.2
      · simp only [h0p, ↓reduceIte]
        -- Show the two sums over omitted roots agree for ALL rvP on P = {i | some i ∈ p.1 ∪ p.2}
        let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => some i ∈ p.1 ∪ p.2)
        -- Split κR into constant dC⁻¹ (both sums = dC⁻¹) plus ±ε * Δ (if c = c₀ or c = c₁)
        have hConstPart : ∀ (b : Bool),
            (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
                ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i = obs (some i)),
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2),
                (if b then r₂R i else r₁R i) (rv i)) * dC⁻¹) = dC⁻¹ := by
          intro b
          rw [← Finset.sum_mul,
              sum_omitted_roots_eq_one (fun i => if b then r₂R i else r₁R i)
                (fun i => by cases b <;> simp [hr₁_sum, hr₂_sum]) (p.1 ∪ p.2) (fun i => obs (some i)),
              one_mul]
        -- Show the Δ-contraction matches identically via multilinear_eq_zero_of_basis_contr!
        have hΔMatch : ∀ rvP : (∀ i : P, D.Dom (some i.val)),
            (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
                ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i =
                  if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2), r₁R i (rv i)) * Δ false rv) =
            (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
                ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i =
                  if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2), r₂R i (rv i)) * Δ true rv) := by
          let fD : (∀ i : P, D.Dom (some i.val)) → ℝ := fun rvP =>
            (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
                ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i =
                  if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2), r₁R i (rv i)) * Δ false rv) -
            (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
                ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i =
                  if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2), r₂R i (rv i)) * Δ true rv)
          have hzero := multilinear_eq_zero_of_basis_contr
            (ι := ↥P) (Dom := fun i : P => D.Dom (some i.val)) (Idx := fun i : P => Idx i.val)
            (fun i => eR i.val) fD (by
              intro idxP
              let idxAll : ∀ i : Fin m, Idx i := fun i =>
                if hi : i ∈ P then idxP ⟨i, hi⟩ else ⟨0, hcard_pos i⟩
              have hExp : ∀ (b : Bool),
                  δ b (fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx b i) =
                  ∑ rvP : (∀ i : P, D.Dom (some i.val)),
                    (∏ i : P, eR i.val (Pi.single (idxP i) 1) (rvP i)) *
                    (∑ rvf ∈ Finset.univ.filter (fun rvf : (∀ i : Fin m, D.Dom (some i)) =>
                        ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rvf i =
                          if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
                      (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ p.1 ∪ p.2),
                        (if b then r₂R i else r₁R i) (rvf i)) * Δ b rvf) := by
                intro b
                rw [← hΔ_contr b, basis_contr_split_roots eR (p.1 ∪ p.2) idxAll (omitIdx b)
                  (fun i => if b then r₂R i else r₁R i) (heR_omit b) (Δ b)]
                apply Finset.sum_congr rfl; intro rvP _
                congr 1
                apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
                have hiP : i ∈ P := hi
                simp only [idxAll, hiP, ↓reduceDIte]
              have hEdge : Edge
                  (false, fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx false i)
                  (true, fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx true i) :=
                ⟨p, hp, h0p, idxAll, Or.inl ⟨rfl, rfl⟩⟩
              have hEdgeRev : Edge
                  (true, fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx true i)
                  (false, fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx false i) :=
                ⟨p, hp, h0p, idxAll, Or.inr ⟨rfl, rfl⟩⟩
              have hδEq : δ false (fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx false i) =
                  δ true (fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx true i) := by
                dsimp only [δ]
                have hiff : Comp u₀ (false, fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx false i) ↔
                    Comp u₀ (true, fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx true i) :=
                  ⟨fun h => Relation.ReflTransGen.tail h hEdge, fun h => Relation.ReflTransGen.tail h hEdgeRev⟩
                by_cases h : Comp u₀ (false, fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx false i)
                · simp only [h, hiff.mp h, ↓reduceIte]
                · have h2 : ¬ Comp u₀ (true, fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx true i) :=
                    fun ht => h (hiff.mpr ht)
                  simp only [h, h2, ↓reduceIte]
              have hsub : (∑ rvP : (∀ i : P, D.Dom (some i.val)),
                  (∏ i : P, eR i.val (Pi.single (idxP i) 1) (rvP i)) * fD rvP) =
                  δ false (fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx false i) -
                  δ true (fun i => if some i ∈ p.1 ∪ p.2 then idxAll i else omitIdx true i) := by
                rw [hExp false, hExp true, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro rvP _; simp only [fD, mul_sub]; rfl
              exact hsub.trans (by rw [hδEq, sub_self]))
          intro rvP
          exact sub_eq_zero.mp (hzero rvP)
        -- Combine constant part and Δ part at `obs`
        have hMobs := hΔMatch (fun i => obs (some i.val))
        have hfilt_eq : Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
              ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i =
                if hi : i ∈ P then obs (some i) else Classical.choice (D.nonempty (some i))) =
            Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
              ∀ i : Fin m, some i ∈ p.1 ∪ p.2 → rv i = obs (some i)) := by
          ext rv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h i hi <;>
            have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          · simpa [hiP] using h i hi
          · simpa [hiP] using h i hi
        rw [hfilt_eq] at hMobs
        dsimp only [κR]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hcF := hConstPart false; have hcT := hConstPart true
        simp only [Bool.false_eq_true, ↓reduceIte] at hcF
        simp only [↓reduceIte] at hcT
        rw [hcF, hcT]; congr 1
        split_ifs with h1 h2
        · calc (∑ rv ∈ _, (∏ i ∈ _, r₁R i (rv i)) * (ε * Δ false rv))
              = ε * (∑ rv ∈ _, (∏ i ∈ _, r₁R i (rv i)) * Δ false rv) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro rv _; ring
            _ = ε * (∑ rv ∈ _, (∏ i ∈ _, r₂R i (rv i)) * Δ true rv) := by rw [hMobs]
            _ = (∑ rv ∈ _, (∏ i ∈ _, r₂R i (rv i)) * (ε * Δ true rv)) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro rv _; ring
        · calc (∑ rv ∈ _, (∏ i ∈ _, r₁R i (rv i)) * -(ε * Δ false rv))
              = -ε * (∑ rv ∈ _, (∏ i ∈ _, r₁R i (rv i)) * Δ false rv) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro rv _; ring
            _ = -ε * (∑ rv ∈ _, (∏ i ∈ _, r₂R i (rv i)) * Δ true rv) := by rw [hMobs]
            _ = (∑ rv ∈ _, (∏ i ∈ _, r₂R i (rv i)) * -(ε * Δ true rv)) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro rv _; ring
        · simp
      · rw [if_neg h0p, if_neg h0p]
    -- Step 7: Show SCM₁ and SCM₂ DIFFER on `(X_T, Y_T)` at `obs none = c₀`!
    intro hID
    have hEqT := hID SCM₁ SCM₂
      (mkColliderStarSCM_isPositive r₁R hr₁_pos hr₁_sum (κR false) (hκR_pos false) (hκR_sum false))
      (mkColliderStarSCM_isPositive r₂R hr₂_pos hr₂_sum (κR true) (hκR_pos true) (hκR_sum true)) hAgree
    -- For every rv : ∀ i, Dom (some i), QXY at (c₀, rv) agrees, so the Δ-sums agree for every rv!
    let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => some i ∈ X_T ∪ Y_T)
    have hΔEq_T : ∀ rvP : (∀ i : P, D.Dom (some i.val)),
        (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
            ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i =
              if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T), r₁R i (rv i)) * Δ false rv) =
        (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
            ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i =
              if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T), r₂R i (rv i)) * Δ true rv) := by
      intro rvP
      let obs : ObsAssign D := fun v => match v with
        | none => c₀
        | some i => if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))
      have hE := hEqT obs
      rw [mkColliderStarSCM_QXY, mkColliderStarSCM_QXY,
          ColliderStarKModel.evalQXY_factored, ColliderStarKModel.evalQXY_factored,
          if_pos h0T, if_pos h0T] at hE
      have hPeq : (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T), r₁R i (obs (some i))) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T), r₂R i (obs (some i))) :=
        Finset.prod_congr rfl fun i hi => by rw [hr_eq i (hCaseA i (Finset.mem_filter.mp hi).2)]
      have hPpos : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∈ X_T \ Y_T), r₂R i (obs (some i)) :=
        Finset.prod_pos fun i _ => hr₂_pos i _
      rw [hPeq] at hE
      have hS := mul_left_cancel₀ (ne_of_gt hPpos) hE
      simp only [obs, κR, ↓reduceIte, mul_add, Finset.sum_add_distrib] at hS
      -- Cancel constant dC⁻¹ sums (both = dC⁻¹)
      have hConstT : ∀ (b : Bool),
          (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
              ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i =
                if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T),
              (if b then r₂R i else r₁R i) (rv i)) * dC⁻¹) = dC⁻¹ := by
        intro b
        rw [← Finset.sum_mul,
            sum_omitted_roots_eq_one (fun i => if b then r₂R i else r₁R i)
              (fun i => by cases b <;> simp [hr₁_sum, hr₂_sum]) (X_T ∪ Y_T)
              (fun i => if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
            one_mul]
      have hcF := hConstT false; have hcT := hConstT true
      simp only [Bool.false_eq_true, ↓reduceIte] at hcF
      simp only [↓reduceIte] at hcT
      rw [hcF, hcT] at hS
      have hS' := add_left_cancel hS
      let Fset := Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
          ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i =
            if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i)))
      let Oset := Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T)
      have hL : (∑ rv ∈ Fset, (∏ i ∈ Oset, r₁R i (rv i)) * (ε * Δ false rv)) =
          ε * (∑ rv ∈ Fset, (∏ i ∈ Oset, r₁R i (rv i)) * Δ false rv) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro rv _; ring
      have hR : (∑ rv ∈ Fset, (∏ i ∈ Oset, r₂R i (rv i)) * (ε * Δ true rv)) =
          ε * (∑ rv ∈ Fset, (∏ i ∈ Oset, r₂R i (rv i)) * Δ true rv) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro rv _; ring
      rw [hL, hR] at hS'
      exact mul_left_cancel₀ (ne_of_gt hε) hS'
    -- Contract hΔEq_T against `∏_{i ∈ P} eR i (Pi.single (idxT i) 1) (rvP i)` to get `δ false tF = δ true tT`!
    have hExpT : ∀ (b : Bool),
        δ b (fun i => if some i ∈ X_T ∪ Y_T then idxT i else omitIdx b i) =
        ∑ rvP : (∀ i : P, D.Dom (some i.val)),
          (∏ i : P, eR i.val (Pi.single (idxT i.val) 1) (rvP i)) *
          (∑ rv ∈ Finset.univ.filter (fun rv : (∀ i : Fin m, D.Dom (some i)) =>
              ∀ i : Fin m, some i ∈ X_T ∪ Y_T → rv i =
                if hi : i ∈ P then rvP ⟨i, hi⟩ else Classical.choice (D.nonempty (some i))),
            (∏ i ∈ Finset.univ.filter (fun i : Fin m => some i ∉ X_T ∪ Y_T),
              (if b then r₂R i else r₁R i) (rv i)) * Δ b rv) := by
      intro b
      rw [← hΔ_contr b, basis_contr_split_roots eR (X_T ∪ Y_T) idxT (omitIdx b)
        (fun i => if b then r₂R i else r₁R i) (heR_omit b) (Δ b)]
    have hδ_eq : δ false (fun i => if some i ∈ X_T ∪ Y_T then idxT i else omitIdx false i) =
        δ true (fun i => if some i ∈ X_T ∪ Y_T then idxT i else omitIdx true i) := by
      rw [hExpT false, hExpT true]
      apply Finset.sum_congr rfl; intro rvP _
      congr 1; exact hΔEq_T rvP
    have hδF : δ false (fun i => if some i ∈ X_T ∪ Y_T then idxT i else omitIdx false i) = 1 := by
      dsimp only [δ, u₀]; exact ite_eq_left_iff.mpr (fun h => absurd Relation.ReflTransGen.refl h)
    have hδT : δ true (fun i => if some i ∈ X_T ∪ Y_T then idxT i else omitIdx true i) = 0 := by
      dsimp only [δ, u₀]; exact ite_eq_right_iff.mpr (fun h => absurd h hNotCompT)
    rw [hδF, hδT] at hδ_eq
    norm_num at hδ_eq

/-- Corollary: any field twin on a pure collider star refutes all-finite-domain `PGIdentifiable`. -/
theorem colliderStar_not_PGIdentifiable_of_field_twin {K : Type} [Field K] {m : ℕ}
    {D : ObsDomain (Option (Fin m))}
    {𝒟 : Finset (Finset (Option (Fin m)) × Finset (Option (Fin m)))}
    {X_T Y_T : Finset (Option (Fin m))}
    (M₁ M₂ : ColliderStarKModel K m D)
    (hPrem : ∀ p ∈ 𝒟, ∀ obs, M₁.evalQXY p.1 p.2 obs = M₂.evalQXY p.1 p.2 obs)
    (hNZ : ∀ p ∈ 𝒟, ∀ i : Fin m, some i ∈ p.1 \ p.2 → ∀ x, M₁.r i x ≠ 0)
    (hDiff : ∃ obs, M₁.evalQXY X_T Y_T obs ≠ M₂.evalQXY X_T Y_T obs) :
    ¬ PGIdentifiable (colliderStarGraph m) 𝒟 X_T Y_T :=
  fun hID => colliderStar_no_field_separation M₁ M₂ hPrem hNZ hDiff (hID D)

end ColliderStarNoFieldSep

end TCRankFreeReductions
end Causality
