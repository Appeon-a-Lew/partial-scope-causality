import Causality.ColliderLaw
import Causality.FixedDomainDecidable
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous and discrete ambiguity (Q5)

Two general mechanisms of non-identifiability on a fixed finite domain, as theorems about arbitrary
graphs, inputs and targets.

* **(a′) continuous ambiguity: constant rank.**
  - `exists_move_of_constRank` (analysis, any `C¹` maps of finite-dimensional real spaces): if near
    `u₀` the rank of `DF` never exceeds its value at `u₀`, and some `d ∈ ker DF(u₀)` moves `T` to first
    order, then every neighbourhood of `u₀` contains `u` with `F u = F u₀` and `T u ≠ T u₀`.
    Proof: inverse function theorem for `(P ∘ F, T, K)` (`P` a projection onto `range DF(u₀)`, `K` a
    projection onto the kernel of `(P ∘ DF, DT)(u₀)`); the curve `s ↦ chart⁻¹(P F u₀, T u₀ + s, 0)`
    keeps `P ∘ F` constant; by the rank bound `P` is injective on `range DF(c s)`, so `F ∘ c` has zero
    derivative, while `T (c s) = T u₀ + s`.  Mathlib has no constant-rank theorem; this is the part of
    it that is needed.
  - `exists_move_of_rank_gt`: the generic-rank form.  If `rank DF ≤ k` on a neighbourhood `W` of `u₁`
    and `rank D(F, T)(u₁) > k`, the conclusion holds (`rank_prod_le_and_exists`).
  - Causal corollaries for any `C¹` family `M : E → CausalModel G D` (a parametrised stratum of
    positive models): `not_PGIdentifiableOn_of_constRank`, `not_PGIdentifiable_of_constRank`,
    `not_PGIdentifiableOn_of_rank_gt` ("a strict generic rank increase on a smooth stratum refutes
    identifiability").
  - Softmax chart: `softmaxModel G ℓ` (free logits per mechanism, trivial latents) is a global `C¹`
    (`contDiff_softmax_inputVec`, `contDiff_softmax_QXY`) family of strictly positive models
    (`softmaxModel_isPositive`) of any graph; `not_PGIdentifiable_of_softmax_rank_gt`: a generic rank
    gap of (inputs, target) over the inputs on ONE finite domain refutes `PGIdentifiable`.
* **(b′) discrete ambiguity: invariance.**  `not_PGIdentifiableOn_of_invariance` (one map, at one
  positive point: covers "g-anti-invariant parts of the inputs vanish at p"), `not_PGIdentifiableOn_of_group`,
  `not_PGIdentifiable_of_group` (a group, e.g. sign / `ℤ_m` phase actions, acting on parameters).
  `PGIdentifiableOn_iff_invariant`: identifiability on `D` holds iff the target is invariant under every
  input-preserving involution of the positive models.  So with an unrestricted acting set, (b′) is a
  restatement of non-identifiability; a (b)-certificate has content only through a *structured* group.
-/

open Filter Topology Set

namespace Causality

namespace TCAmbiguity

/-! ## Part 1: linear algebra -/

section LinAlg

/-- If `P ∘ f` is onto a space of dimension `≥ rank f`, then `P` is injective on `range f`. -/
lemma eq_zero_of_comp_eq_zero {E G R : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ G]
    [FiniteDimensional ℝ R]
    (f : E →ₗ[ℝ] G) (P : G →ₗ[ℝ] R) (hsurj : Function.Surjective (P ∘ₗ f))
    (hr : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ R) (v : E)
    (hv : P (f v) = 0) : f v = 0 := by
  set g : LinearMap.range f →ₗ[ℝ] R := P.domRestrict (LinearMap.range f) with hg
  have hgs : Function.Surjective g := by
    intro r
    obtain ⟨w, hw⟩ := hsurj r
    exact ⟨⟨f w, LinearMap.mem_range_self f w⟩, by simpa [hg] using hw⟩
  have hle : Module.finrank ℝ R ≤ Module.finrank ℝ (LinearMap.range f) := by
    have h1 := LinearMap.finrank_range_le g
    rwa [LinearMap.range_eq_top.mpr hgs, finrank_top] at h1
  have hinj : Function.Injective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hr hle)).mpr hgs
  have : g ⟨f v, LinearMap.mem_range_self f v⟩ = g 0 := by simpa [hg] using hv
  have := hinj this
  simpa using congrArg Subtype.val this

end LinAlg


/-! ## Part 2: the constant-rank move lemma (a′, analytic form) -/

section ConstRank

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Constant-rank move lemma.**  Let `F : E → G`, `T : E → ℝ` be `C¹`.  Suppose that near `u₀`
the rank of `DF` never exceeds its value at `u₀` (e.g. `u₀` is a point of maximal rank of `F` on a
neighbourhood), and that some kernel direction `d` of `DF(u₀)` moves `T` to first order (i.e.
`DT(u₀)` is not in the row space of `DF(u₀)`).  Then every neighbourhood of `u₀` contains a point of
the level set `F = F u₀` with a different value of `T`.

The proof builds, by the inverse function theorem, a `C¹` curve `c` with `c 0 = u₀` along which
`r = rank DF(u₀)` independent combinations `P ∘ F` stay constant and `T(c s) = T u₀ + s`; by the
rank bound `P` is injective on `range DF(c s)`, so `F ∘ c` has zero derivative and is constant. -/
theorem exists_move_of_constRank (F : E → G) (T : E → ℝ) (hF : ContDiff ℝ 1 F)
    (hT : ContDiff ℝ 1 T) (u₀ : E)
    (hrank : ∀ᶠ u in 𝓝 u₀, Module.finrank ℝ (LinearMap.range (fderiv ℝ F u : E →ₗ[ℝ] G)) ≤
      Module.finrank ℝ (LinearMap.range (fderiv ℝ F u₀ : E →ₗ[ℝ] G)))
    (d : E) (hd : fderiv ℝ F u₀ d = 0) (hTd : fderiv ℝ T u₀ d ≠ 0)
    {W : Set E} (hW : W ∈ 𝓝 u₀) :
    ∃ u ∈ W, F u = F u₀ ∧ T u ≠ T u₀ := by
  classical
  set L₀ := fderiv ℝ F u₀ with hL₀
  set R₀ : Submodule ℝ G := LinearMap.range (L₀ : E →ₗ[ℝ] G) with hR₀
  obtain ⟨P, hP⟩ : R₀.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional R₀
  have hFd : ∀ u, HasFDerivAt F (fderiv ℝ F u) u := fun u =>
    ((hF.differentiable one_ne_zero) u).hasFDerivAt
  have hTd' : ∀ u, HasFDerivAt T (fderiv ℝ T u) u := fun u =>
    ((hT.differentiable one_ne_zero) u).hasFDerivAt
  set A' : E → E →L[ℝ] R₀ × ℝ := fun u => (P.comp (fderiv ℝ F u)).prod (fderiv ℝ T u) with hA'
  -- surjectivity of the derivative of `A = (P ∘ F, T)` at `u₀`
  have hA'surj : Function.Surjective (A' u₀) := by
    rintro ⟨y, t⟩
    obtain ⟨v, hv⟩ : (y : G) ∈ LinearMap.range (L₀ : E →ₗ[ℝ] G) := y.2
    have hPv : P (L₀ v) = y := by
      have : L₀ v = ((y : R₀) : G) := hv
      rw [this]; exact hP y
    refine ⟨v + ((t - fderiv ℝ T u₀ v) / fderiv ℝ T u₀ d) • d, Prod.ext ?_ ?_⟩
    · simp [hA', ← hL₀, hd, hPv]
    · simp only [hA', ContinuousLinearMap.prod_apply, map_add, map_smul, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  set K : Submodule ℝ E := LinearMap.ker (A' u₀ : E →ₗ[ℝ] R₀ × ℝ) with hK
  obtain ⟨Kp, hKp⟩ : K.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional K
  set Φf : E → (R₀ × ℝ) × K := fun u => ((P (F u), T u), Kp (u - u₀)) with hΦf
  set Φ' : E → E →L[ℝ] (R₀ × ℝ) × K := fun u => (A' u).prod Kp with hΦ'
  have hΦd : ∀ u, HasFDerivAt Φf (Φ' u) u := by
    intro u
    have h1 : HasFDerivAt (fun u => P (F u)) (P.comp (fderiv ℝ F u)) u :=
      P.hasFDerivAt.comp u (hFd u)
    have h2 : HasFDerivAt (fun u => Kp (u - u₀)) Kp u := by
      have := Kp.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const u₀)
      rwa [ContinuousLinearMap.comp_id] at this
    exact (h1.prodMk (hTd' u)).prodMk h2
  have hΦcont : Continuous Φ' := by
    have hcF : Continuous fun u => fderiv ℝ F u := hF.continuous_fderiv one_ne_zero
    have hcT : Continuous fun u => fderiv ℝ T u := hT.continuous_fderiv one_ne_zero
    have hcP : Continuous fun u => P.comp (fderiv ℝ F u) :=
      (ContinuousLinearMap.compL ℝ E G R₀ P).continuous.comp hcF
    have hcA : Continuous A' :=
      (ContinuousLinearMap.prodL ℝ).continuous.comp (hcP.prodMk hcT)
    exact (ContinuousLinearMap.prodL ℝ).continuous.comp (hcA.prodMk continuous_const)
  -- the derivative of the chart at `u₀` is bijective
  have hbij : Function.Bijective (Φ' u₀) := by
    constructor
    · intro x y hxy
      have hk : x - y ∈ K := by
        show A' u₀ (x - y) = 0
        have := congrArg Prod.fst hxy
        simp only [hΦ', ContinuousLinearMap.prod_apply] at this
        rw [map_sub, this, sub_self]
      have h2 := congrArg Prod.snd hxy
      simp only [hΦ', ContinuousLinearMap.prod_apply] at h2
      have : Kp (x - y) = 0 := by rw [map_sub, h2, sub_self]
      rw [hKp ⟨x - y, hk⟩] at this
      have := congrArg Subtype.val this
      simpa [sub_eq_zero] using this
    · rintro ⟨a, k⟩
      obtain ⟨w, hw⟩ := hA'surj a
      have hk1 : ((Kp w : K) : E) ∈ K := (Kp w).2
      refine ⟨w - (Kp w : E) + (k : E), Prod.ext ?_ ?_⟩
      · have h1 : A' u₀ ((Kp w : K) : E) = 0 := hk1
        have h2 : A' u₀ (k : E) = 0 := k.2
        simp [hΦ', map_add, map_sub, h1, h2, hw]
      · simp [hΦ', map_add, map_sub, hKp]
  let e₀ : E ≃L[ℝ] (R₀ × ℝ) × K :=
    (LinearEquiv.ofBijective (Φ' u₀ : E →ₗ[ℝ] (R₀ × ℝ) × K) hbij).toContinuousLinearEquiv
  have he₀ : (e₀ : E →L[ℝ] (R₀ × ℝ) × K) = Φ' u₀ := by ext x <;> rfl
  have hΦC1 : ContDiff ℝ 1 Φf := by
    have h1 : ContDiff ℝ 1 (fun u => P (F u)) := P.contDiff.comp hF
    have h2 : ContDiff ℝ 1 (fun u => Kp (u - u₀)) :=
      Kp.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (h1.prodMk hT).prodMk h2
  have hstrict : HasStrictFDerivAt Φf (e₀ : E →L[ℝ] (R₀ × ℝ) × K) u₀ := by
    have := (hΦC1.contDiffAt (x := u₀)).hasStrictFDerivAt_fderiv one_ne_zero
    rwa [(hΦd u₀).fderiv, ← he₀] at this
  set Φ := hstrict.toOpenPartialHomeomorph Φf with hΦ
  have hΦcoe : (Φ : E → (R₀ × ℝ) × K) = Φf := hstrict.toOpenPartialHomeomorph_coe
  have hsrc : u₀ ∈ Φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- invertibility of the chart derivative near `u₀`
  have hinv : ∀ᶠ u in 𝓝 u₀, ∃ e : E ≃L[ℝ] (R₀ × ℝ) × K, (e : E →L[ℝ] (R₀ × ℝ) × K) = Φ' u := by
    have hmem : Φ' u₀ ∈ range ((↑) : (E ≃L[ℝ] (R₀ × ℝ) × K) → E →L[ℝ] (R₀ × ℝ) × K) :=
      ⟨e₀, he₀⟩
    exact hΦcont.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hmem)
  -- the curve
  set v₀ : (R₀ × ℝ) × K := (((0 : R₀), (1 : ℝ)), (0 : K)) with hv₀
  set ℓ : ℝ → (R₀ × ℝ) × K := fun s => Φf u₀ + s • v₀ with hℓ
  have hℓd : ∀ s, HasDerivAt ℓ v₀ s := by
    intro s
    have := ((hasDerivAt_id s).smul_const v₀).const_add (Φf u₀)
    simpa [hℓ] using this
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hℓ0 : ℓ 0 = Φ u₀ := by simp [hℓ, hΦcoe]
  have htgt0 : ℓ 0 ∈ Φ.target := by rw [hℓ0]; exact Φ.map_source hsrc
  set c : ℝ → E := fun s => Φ.symm (ℓ s) with hc
  have hc0 : c 0 = u₀ := by simp only [hc, hℓ0]; exact Φ.left_inv hsrc
  have hccont : ContinuousAt c 0 :=
    (Φ.continuousAt_symm htgt0).comp hℓc.continuousAt
  have hgood : W ∩ {u | ∃ e : E ≃L[ℝ] (R₀ × ℝ) × K, (e : E →L[ℝ] (R₀ × ℝ) × K) = Φ' u} ∩
      {u | Module.finrank ℝ (LinearMap.range (fderiv ℝ F u : E →ₗ[ℝ] G)) ≤
        Module.finrank ℝ (LinearMap.range (fderiv ℝ F u₀ : E →ₗ[ℝ] G))} ∈ 𝓝 u₀ :=
    inter_mem (inter_mem hW hinv) hrank
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ℓ s ∈ Φ.target ∧ c s ∈ W ∩
      {u | ∃ e : E ≃L[ℝ] (R₀ × ℝ) × K, (e : E →L[ℝ] (R₀ × ℝ) × K) = Φ' u} ∩
      {u | Module.finrank ℝ (LinearMap.range (fderiv ℝ F u : E →ₗ[ℝ] G)) ≤
        Module.finrank ℝ (LinearMap.range (fderiv ℝ F u₀ : E →ₗ[ℝ] G))} :=
    by
      filter_upwards [hℓc.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds htgt0),
        hccont.preimage_mem_nhds (by rw [hc0]; exact hgood)] with s h1 h2
      exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hball' : ∀ s ∈ Ioo (-δ) δ, ℓ s ∈ Φ.target ∧ c s ∈ W ∩
      {u | ∃ e : E ≃L[ℝ] (R₀ × ℝ) × K, (e : E →L[ℝ] (R₀ × ℝ) × K) = Φ' u} ∩
      {u | Module.finrank ℝ (LinearMap.range (fderiv ℝ F u : E →ₗ[ℝ] G)) ≤
        Module.finrank ℝ (LinearMap.range (fderiv ℝ F u₀ : E →ₗ[ℝ] G))} := by
    intro s hs
    apply hball
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, hs.2⟩
  -- along the curve the chart takes the prescribed values
  have hΦc : ∀ s ∈ Ioo (-δ) δ, Φf (c s) = ℓ s := by
    intro s hs
    have := Φ.right_inv (hball' s hs).1
    rwa [hΦcoe] at this
  -- the derivative of `F ∘ c` vanishes on the interval
  have hderiv : ∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun s => F (c s)) 0 s := by
    intro s hs
    obtain ⟨htg, ⟨⟨-, e, he⟩, hrk⟩⟩ := hball' s hs
    have hΦe : HasFDerivAt Φ (e : E →L[ℝ] (R₀ × ℝ) × K) (Φ.symm (ℓ s)) := by
      rw [hΦcoe, he]; exact hΦd _
    have hsym := Φ.hasFDerivAt_symm htg hΦe
    have hcd : HasDerivAt c (e.symm v₀) s := hsym.comp_hasDerivAt s (hℓd s)
    have hFc : HasDerivAt (fun s => F (c s)) (fderiv ℝ F (c s) (e.symm v₀)) s :=
      (hFd (c s)).comp_hasDerivAt s hcd
    -- `P ∘ F ∘ c` is constant near `s`
    have hPc : HasDerivAt (fun s => P (F (c s))) (P (fderiv ℝ F (c s) (e.symm v₀))) s :=
      P.hasFDerivAt.comp_hasDerivAt s hFc
    have hPc0 : HasDerivAt (fun s => P (F (c s))) 0 s := by
      have hloc : (fun s => P (F (c s))) =ᶠ[𝓝 s] fun _ => P (F u₀) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
        have := congrArg (fun z => z.1.1) (hΦc s' hs')
        simpa [hΦf, hℓ, hv₀] using this
      exact (hasDerivAt_const s (P (F u₀))).congr_of_eventuallyEq hloc
    have hP0 : P (fderiv ℝ F (c s) (e.symm v₀)) = 0 := hPc.unique hPc0
    -- injectivity of `P` on the range of `DF(c s)`
    have hsurj : Function.Surjective ((P : G →ₗ[ℝ] R₀) ∘ₗ (fderiv ℝ F (c s) : E →ₗ[ℝ] G)) := by
      intro r
      refine ⟨e.symm ((r, 0), 0), ?_⟩
      have h1 : (e : E →L[ℝ] (R₀ × ℝ) × K) (e.symm ((r, 0), 0)) = ((r, 0), 0) := e.apply_symm_apply _
      rw [he] at h1
      have := congrArg (fun z => z.1.1) h1
      simpa [hΦ', hA'] using this
    have hzero := eq_zero_of_comp_eq_zero (fderiv ℝ F (c s) : E →ₗ[ℝ] G) (P : G →ₗ[ℝ] R₀) hsurj
      hrk (e.symm v₀) hP0
    have : fderiv ℝ F (c s) (e.symm v₀) = 0 := hzero
    rw [this] at hFc; exact hFc
  -- conclude
  have hconst : ∀ s ∈ Ioo (-δ) δ, F (c s) = F u₀ := by
    intro s hs
    have hdiff : DifferentiableOn ℝ (fun s => F (c s)) (Ioo (-δ) δ) :=
      fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
    have hf0 : (Ioo (-δ) δ).EqOn (fderiv ℝ (fun s => F (c s))) 0 := by
      intro x hx
      rw [(hderiv x hx).hasFDerivAt.fderiv]
      ext; simp
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    have := isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo hdiff hf0 hs h0
    rw [this, hc0]
  have hs : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  refine ⟨c (δ / 2), (hball' _ hs).2.1.1, hconst _ hs, ?_⟩
  have hT2 : T (c (δ / 2)) = T u₀ + δ / 2 := by
    have := congrArg (fun z => z.1.2) (hΦc _ hs)
    simpa [hΦf, hℓ, hv₀] using this
  rw [hT2]; intro h; linarith

/-- Rank bookkeeping: adjoining one real functional raises the rank by at most one, and if it raises
the rank at all, some kernel direction of `f` is moved by `g`. -/
lemma rank_prod_le_and_exists {E G : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] (f : E →ₗ[ℝ] G) (g : E →ₗ[ℝ] ℝ) :
    Module.finrank ℝ (LinearMap.range (f.prod g)) ≤ Module.finrank ℝ (LinearMap.range f) + 1 ∧
    (Module.finrank ℝ (LinearMap.range f) < Module.finrank ℝ (LinearMap.range (f.prod g)) →
      ∃ d, f d = 0 ∧ g d ≠ 0) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrp := LinearMap.finrank_range_add_finrank_ker (f.prod g)
  have hrg := LinearMap.finrank_range_add_finrank_ker g
  have hker : LinearMap.ker (f.prod g) = LinearMap.ker f ⊓ LinearMap.ker g := LinearMap.ker_prod f g
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (LinearMap.ker g)
  have hsup := Submodule.finrank_le (LinearMap.ker f ⊔ LinearMap.ker g)
  have hg1 : Module.finrank ℝ (LinearMap.range g) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range g)
    simpa using this
  rw [hker] at hrp
  refine ⟨by omega, fun hlt => ?_⟩
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hle : LinearMap.ker f ≤ LinearMap.ker g := fun d hd =>
    LinearMap.mem_ker.mpr (hno d (LinearMap.mem_ker.mp hd))
  have : LinearMap.ker f ⊓ LinearMap.ker g = LinearMap.ker f := inf_eq_left.mpr hle
  rw [this] at hrp
  omega

/-- **Generic-rank form of (a′).**  On a neighbourhood `W` of `u₁`, let `k` bound the rank of `DF`
(e.g. `k` = the generic rank of `F` on a smooth stratum).  If the joint map `(F, T)` has rank `> k` at
`u₁` (a strict generic rank increase), then `u₁` is a point of maximal rank of `F` with a kernel
direction moving `T`, so the level set of `F` through `u₁` meets every neighbourhood of `u₁` in a point
with a different value of `T`. -/
theorem exists_move_of_rank_gt (F : E → G) (T : E → ℝ) (hF : ContDiff ℝ 1 F)
    (hT : ContDiff ℝ 1 T) (u₁ : E) {W : Set E} (hW : W ∈ 𝓝 u₁) (k : ℕ)
    (hmax : ∀ u ∈ W, Module.finrank ℝ (LinearMap.range (fderiv ℝ F u : E →ₗ[ℝ] G)) ≤ k)
    (hgt : k < Module.finrank ℝ (LinearMap.range
      ((fderiv ℝ F u₁ : E →ₗ[ℝ] G).prod (fderiv ℝ T u₁ : E →ₗ[ℝ] ℝ)))) :
    ∃ u ∈ W, F u = F u₁ ∧ T u ≠ T u₁ := by
  obtain ⟨h1, h2⟩ := rank_prod_le_and_exists (fderiv ℝ F u₁ : E →ₗ[ℝ] G)
    (fderiv ℝ T u₁ : E →ₗ[ℝ] ℝ)
  have hk : Module.finrank ℝ (LinearMap.range (fderiv ℝ F u₁ : E →ₗ[ℝ] G)) = k := by
    have := hmax u₁ (mem_of_mem_nhds hW); omega
  obtain ⟨d, hd, hTd⟩ := h2 (by omega)
  refine exists_move_of_constRank F T hF hT u₁ ?_ d hd hTd hW
  filter_upwards [hW] with u hu
  rw [hk]; exact hmax u hu

end ConstRank

/-! ## Part 3: (a′) continuous ambiguity for causal models -/

section Causal

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- The vector of all input values `(p, obs) ↦ P_{p.2}(p.1)(obs)` of a model. -/
noncomputable def inputVec (𝒟 : Finset (Finset V × Finset V)) (M : CausalModel G D) :
    ({p // p ∈ 𝒟} × ObsAssign D) → ℝ :=
  fun i => M.QXY i.1.1.1 i.1.1.2 i.2

/-- **(a′) Continuous ambiguity ⇒ non-identifiability (fixed domain).**  Let `M : E → CausalModel G D`
be a family of models over a finite-dimensional real parameter space (a parametrised stratum of
models: any domain shape, any latent alphabets), positive on a neighbourhood of `u₀`, such that the
input vector and one target entry are `C¹` in the parameter.  If the rank of the input Jacobian never
exceeds its value at `u₀` near `u₀` (e.g. `u₀` is a point of maximal rank on the stratum), and some
kernel direction of the input Jacobian moves the target, then the target is not identifiable. -/
theorem not_PGIdentifiableOn_of_constRank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (M : E → CausalModel G D) (u₀ : E) (obs₀ : ObsAssign D)
    (hpos : ∀ᶠ u in 𝓝 u₀, (M u).IsPositive)
    (hF : ContDiff ℝ 1 (fun u => inputVec 𝒟 (M u)))
    (hT : ContDiff ℝ 1 (fun u => (M u).QXY X Y obs₀))
    (hrank : ∀ᶠ u in 𝓝 u₀,
      Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun u => inputVec 𝒟 (M u)) u : E →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ))) ≤
      Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun u => inputVec 𝒟 (M u)) u₀ : E →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ))))
    (d : E) (hd : fderiv ℝ (fun u => inputVec 𝒟 (M u)) u₀ d = 0)
    (hTd : fderiv ℝ (fun u => (M u).QXY X Y obs₀) u₀ d ≠ 0) :
    ¬ PGIdentifiableOn G D 𝒟 X Y := by
  obtain ⟨u, hu, hFu, hTu⟩ := exists_move_of_constRank _ _ hF hT u₀ hrank d hd hTd hpos
  have h0 : (M u₀).IsPositive := hpos.self_of_nhds
  intro hid
  apply hTu
  refine (hid (M u) (M u₀) hu h0 (fun p hp obs => ?_) obs₀)
  have := congrFun hFu (⟨p, hp⟩, obs)
  simpa [inputVec] using this

/-- (a′) on all finite domains. -/
theorem not_PGIdentifiable_of_constRank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (M : E → CausalModel G D) (u₀ : E) (obs₀ : ObsAssign D)
    (hpos : ∀ᶠ u in 𝓝 u₀, (M u).IsPositive)
    (hF : ContDiff ℝ 1 (fun u => inputVec 𝒟 (M u)))
    (hT : ContDiff ℝ 1 (fun u => (M u).QXY X Y obs₀))
    (hrank : ∀ᶠ u in 𝓝 u₀,
      Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun u => inputVec 𝒟 (M u)) u : E →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ))) ≤
      Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun u => inputVec 𝒟 (M u)) u₀ : E →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ))))
    (d : E) (hd : fderiv ℝ (fun u => inputVec 𝒟 (M u)) u₀ d = 0)
    (hTd : fderiv ℝ (fun u => (M u).QXY X Y obs₀) u₀ d ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X Y := fun h =>
  not_PGIdentifiableOn_of_constRank 𝒟 X Y M u₀ obs₀ hpos hF hT hrank d hd hTd
    (fun M₁ M₂ h₁ h₂ heq => h D M₁ M₂ h₁ h₂ heq)


/-- **(a′), generic-rank form, for causal models.**  A `C¹` family of models over a parameter space
(a smooth stratum), positive on a neighbourhood `W` of `u₁`, on which the input Jacobian has rank
`≤ k` (its generic rank on the stratum), while at `u₁` the Jacobian of (inputs, one target entry) has
rank `> k`: the target is not identifiable. -/
theorem not_PGIdentifiableOn_of_rank_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (M : E → CausalModel G D) (u₁ : E) (obs₀ : ObsAssign D) {W : Set E} (hW : W ∈ 𝓝 u₁)
    (hpos : ∀ u ∈ W, (M u).IsPositive)
    (hF : ContDiff ℝ 1 (fun u => inputVec 𝒟 (M u)))
    (hT : ContDiff ℝ 1 (fun u => (M u).QXY X Y obs₀)) (k : ℕ)
    (hmax : ∀ u ∈ W, Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun u => inputVec 𝒟 (M u)) u : E →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ))) ≤ k)
    (hgt : k < Module.finrank ℝ (LinearMap.range
      ((fderiv ℝ (fun u => inputVec 𝒟 (M u)) u₁ : E →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ)).prod
        (fderiv ℝ (fun u => (M u).QXY X Y obs₀) u₁ : E →ₗ[ℝ] ℝ)))) :
    ¬ PGIdentifiableOn G D 𝒟 X Y := by
  obtain ⟨u, hu, hFu, hTu⟩ := exists_move_of_rank_gt _ _ hF hT u₁ hW k hmax hgt
  intro hid
  apply hTu
  refine hid (M u) (M u₁) (hpos u hu) (hpos u₁ (mem_of_mem_nhds hW)) (fun p hp obs => ?_) obs₀
  have := congrFun hFu (⟨p, hp⟩, obs)
  simpa [inputVec] using this


/-! ## Part 3b: the softmax chart (a global `C¹` positive parametrisation) -/

/-- The part of an assignment that the mechanism of `v` reads (its own value and its observed parents);
every other coordinate is replaced by a fixed default value. -/
noncomputable def keyOf (G : SemiMarkovianGraph V U) (v : V) (obs : ObsAssign D) : ObsAssign D :=
  fun w => if w = v ∨ G.dir w v then obs w else Classical.arbitrary (D.Dom w)

lemma keyOf_congr {v : V} {obs₁ obs₂ : ObsAssign D} (hv : obs₁ v = obs₂ v)
    (hpa : ∀ w, G.dir w v → obs₁ w = obs₂ w) : keyOf G v obs₁ = keyOf G v obs₂ := by
  funext w
  unfold keyOf
  split_ifs with h
  · rcases h with h | h
    · subst h; exact hv
    · exact hpa w h
  · rfl

/-- Unnormalised softmax weight. -/
noncomputable def smW (G : SemiMarkovianGraph V U) (ℓ : V → ObsAssign D → ℝ) (v : V)
    (obs : ObsAssign D) : ℝ :=
  Real.exp (ℓ v (keyOf G v obs))

/-- Softmax normaliser. -/
noncomputable def smZ (G : SemiMarkovianGraph V U) (ℓ : V → ObsAssign D → ℝ) (v : V)
    (obs : ObsAssign D) : ℝ :=
  ∑ x : D.Dom v, smW G ℓ v (Function.update obs v x)

lemma smZ_pos (ℓ : V → ObsAssign D → ℝ) (v : V) (obs : ObsAssign D) : 0 < smZ G ℓ v obs :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma smZ_update (ℓ : V → ObsAssign D → ℝ) (v : V) (obs : ObsAssign D) (y : D.Dom v) :
    smZ G ℓ v (Function.update obs v y) = smZ G ℓ v obs := by
  unfold smZ
  simp only [Function.update_idem]

/-- **Softmax model.**  Every mechanism is a softmax of free logits `ℓ v (key)`; the latent
alphabets are trivial (`Unit`), so this is a family of models of *any* graph `G` (with latents it is
the sub-family of models whose confounders are degenerate).  Every model in it is strictly positive. -/
noncomputable def softmaxModel (G : SemiMarkovianGraph V U) (ℓ : V → ObsAssign D → ℝ) :
    CausalModel G D where
  DomU := fun _ => Unit
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun _ _ => 1
  pU_nonneg := fun _ _ => zero_le_one
  pU_sum_one := fun _ => by simp
  pV := fun v obs _ => smW G ℓ v obs / smZ G ℓ v obs
  pV_nonneg := fun v obs _ => (div_pos (Real.exp_pos _) (smZ_pos ℓ v obs)).le
  pV_local := by
    intro v obs₁ obs₂ _ _ hv hpa _
    have hk : keyOf G v obs₁ = keyOf G v obs₂ := keyOf_congr hv hpa
    have hz : smZ G ℓ v obs₁ = smZ G ℓ v obs₂ := by
      unfold smZ
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold smW
      rw [keyOf_congr (G := G) (obs₁ := Function.update obs₁ v x) (obs₂ := Function.update obs₂ v x)
        (by simp) (fun w hw => by
          by_cases hne : w = v
          · subst hne; simp
          · simp [Function.update_of_ne hne, hpa w hw])]
    simp only [smW, hk, hz]
  pV_sum_one := by
    intro v obs _
    simp only [smZ_update]
    rw [← Finset.sum_div]
    exact div_self (smZ_pos ℓ v obs).ne'

lemma softmaxModel_isPositive (ℓ : V → ObsAssign D → ℝ) : (softmaxModel G ℓ).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro lat _
  apply mul_pos
  · exact Finset.prod_pos (fun v _ => div_pos (Real.exp_pos _) (smZ_pos ℓ v obs))
  · exact Finset.prod_pos (fun _ _ => zero_lt_one)

lemma contDiff_softmax_pV (v : V) (obs : ObsAssign D) :
    ContDiff ℝ 1 (fun ℓ : V → ObsAssign D → ℝ => smW G ℓ v obs / smZ G ℓ v obs) := by
  have hW : ∀ o : ObsAssign D, ContDiff ℝ 1 (fun ℓ : V → ObsAssign D → ℝ => smW G ℓ v o) :=
    fun o => Real.contDiff_exp.comp (contDiff_apply_apply ℝ v (keyOf G v o))
  have hZ : ContDiff ℝ 1 (fun ℓ : V → ObsAssign D → ℝ => smZ G ℓ v obs) :=
    ContDiff.sum (fun x _ => hW _)
  exact (hW obs).div hZ (fun ℓ => (smZ_pos ℓ v obs).ne')

lemma softmax_QXY_eq (ℓ : V → ObsAssign D → ℝ) (X Y : Finset V) (obs : ObsAssign D) :
    (softmaxModel G ℓ).QXY X Y obs =
      ∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (X ∪ Y) o obs),
        ∏ v ∈ Finset.univ \ Y, smW G ℓ v o / smZ G ℓ v o := by
  unfold CausalModel.QXY CausalModel.Q
  refine Finset.sum_congr rfl (fun o _ => ?_)
  let l₀ : ∀ u : U, (softmaxModel G ℓ).DomU u := fun _ => ()
  have key : ∀ f : (∀ u : U, (softmaxModel G ℓ).DomU u), f = l₀ := fun f => funext fun u => rfl
  rw [Fintype.sum_eq_single l₀ (fun f hf => absurd (key f) hf)]
  simp [softmaxModel, Finset.prod_div_distrib]

lemma contDiff_softmax_QXY (X Y : Finset V) (obs : ObsAssign D) :
    ContDiff ℝ 1 (fun ℓ : V → ObsAssign D → ℝ => (softmaxModel G ℓ).QXY X Y obs) := by
  simp_rw [softmax_QXY_eq]
  apply ContDiff.sum
  intro o _
  apply contDiff_prod
  intro v _
  exact contDiff_softmax_pV v o

lemma contDiff_softmax_inputVec (𝒟 : Finset (Finset V × Finset V)) :
    ContDiff ℝ 1 (fun ℓ : V → ObsAssign D → ℝ => inputVec 𝒟 (softmaxModel G ℓ)) :=
  contDiff_pi.mpr (fun i => contDiff_softmax_QXY i.1.1.1 i.1.1.2 i.2)

/-- **Generic rank gap ⇒ non-identifiability (the form needed for large-domain arguments).**  On one
finite domain `D`, in the softmax chart of the positive models: if the input Jacobian has rank `≤ k`
at every logit point (`k` = the generic rank of the inputs on `D`), while at one point the Jacobian of
(inputs, one target entry) has rank `> k`, then the target is not identifiable on `D`, hence not
`PGIdentifiable`.  No discrete symmetry or explicit witness is needed. -/
theorem not_PGIdentifiableOn_of_softmax_rank_gt (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (ℓ₁ : V → ObsAssign D → ℝ) (obs₀ : ObsAssign D) (k : ℕ)
    (hmax : ∀ ℓ : V → ObsAssign D → ℝ, Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun ℓ => inputVec 𝒟 (softmaxModel G ℓ)) ℓ :
          (V → ObsAssign D → ℝ) →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ))) ≤ k)
    (hgt : k < Module.finrank ℝ (LinearMap.range
      ((fderiv ℝ (fun ℓ => inputVec 𝒟 (softmaxModel G ℓ)) ℓ₁ :
          (V → ObsAssign D → ℝ) →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ)).prod
        (fderiv ℝ (fun ℓ => (softmaxModel G ℓ).QXY X Y obs₀) ℓ₁ :
          (V → ObsAssign D → ℝ) →ₗ[ℝ] ℝ)))) :
    ¬ PGIdentifiableOn G D 𝒟 X Y :=
  not_PGIdentifiableOn_of_rank_gt 𝒟 X Y (softmaxModel G) ℓ₁ obs₀ Filter.univ_mem
    (fun ℓ _ => softmaxModel_isPositive ℓ) (contDiff_softmax_inputVec 𝒟)
    (contDiff_softmax_QXY X Y obs₀) k (fun ℓ _ => hmax ℓ) hgt

/-- Same, for `PGIdentifiable` (a rank gap on one domain refutes identifiability on all domains). -/
theorem not_PGIdentifiable_of_softmax_rank_gt (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (ℓ₁ : V → ObsAssign D → ℝ) (obs₀ : ObsAssign D) (k : ℕ)
    (hmax : ∀ ℓ : V → ObsAssign D → ℝ, Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun ℓ => inputVec 𝒟 (softmaxModel G ℓ)) ℓ :
          (V → ObsAssign D → ℝ) →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ))) ≤ k)
    (hgt : k < Module.finrank ℝ (LinearMap.range
      ((fderiv ℝ (fun ℓ => inputVec 𝒟 (softmaxModel G ℓ)) ℓ₁ :
          (V → ObsAssign D → ℝ) →ₗ[ℝ] ({p // p ∈ 𝒟} × ObsAssign D → ℝ)).prod
        (fderiv ℝ (fun ℓ => (softmaxModel G ℓ).QXY X Y obs₀) ℓ₁ :
          (V → ObsAssign D → ℝ) →ₗ[ℝ] ℝ)))) :
    ¬ PGIdentifiable G 𝒟 X Y := fun h =>
  not_PGIdentifiableOn_of_softmax_rank_gt 𝒟 X Y ℓ₁ obs₀ k hmax hgt
    (fun M₁ M₂ h₁ h₂ heq => h D M₁ M₂ h₁ h₂ heq)

/-! ## Part 4: (b′) discrete ambiguity: group invariance -/

/-- **(b′) Invariance ⇒ non-identifiability.**  If a map `g` on models (e.g. a finite group
element acting on parameters) preserves positivity at `M` and every input at `M`, but moves the target
at `M`, the target is not identifiable on `D`.  No rank or smoothness is involved: this is the form in
which purely discrete ambiguity (isolated points of a fibre) is certified. -/
theorem not_PGIdentifiableOn_of_invariance (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (g : CausalModel G D → CausalModel G D) (M : CausalModel G D) (hM : M.IsPositive)
    (hg : (g M).IsPositive)
    (hin : ∀ p ∈ 𝒟, ∀ obs, (g M).QXY p.1 p.2 obs = M.QXY p.1 p.2 obs)
    (hT : ∃ obs, (g M).QXY X Y obs ≠ M.QXY X Y obs) : ¬ PGIdentifiableOn G D 𝒟 X Y := by
  intro hid
  obtain ⟨obs, hobs⟩ := hT
  exact hobs (hid (g M) M hg hM hin obs)

/-- **(b′), group form.**  A group `Γ` acts on a parameter type `Θ`; `toM` realises parameters on an
invariant set `S` as positive models.  If every input is `Γ`-invariant on `S` and the target is not,
the target is not identifiable. -/
theorem not_PGIdentifiableOn_of_group {Γ Θ : Type*} [Group Γ] [MulAction Γ Θ]
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) (S : Set Θ)
    (toM : Θ → CausalModel G D) (hS : ∀ γ : Γ, ∀ θ ∈ S, γ • θ ∈ S)
    (hpos : ∀ θ ∈ S, (toM θ).IsPositive)
    (hin : ∀ γ : Γ, ∀ θ ∈ S, ∀ p ∈ 𝒟, ∀ obs, (toM (γ • θ)).QXY p.1 p.2 obs = (toM θ).QXY p.1 p.2 obs)
    (hT : ∃ γ : Γ, ∃ θ ∈ S, ∃ obs, (toM (γ • θ)).QXY X Y obs ≠ (toM θ).QXY X Y obs) :
    ¬ PGIdentifiableOn G D 𝒟 X Y := by
  obtain ⟨γ, θ, hθ, obs, hobs⟩ := hT
  intro hid
  exact hobs (hid _ _ (hpos _ (hS γ θ hθ)) (hpos θ hθ) (hin γ θ hθ) obs)

/-- (b′), group form, on all finite domains: a group action on the parameters of one domain that fixes
every input and moves the target refutes `PGIdentifiable`. -/
theorem not_PGIdentifiable_of_group {Γ Θ : Type*} [Group Γ] [MulAction Γ Θ]
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) (S : Set Θ)
    (toM : Θ → CausalModel G D) (hS : ∀ γ : Γ, ∀ θ ∈ S, γ • θ ∈ S)
    (hpos : ∀ θ ∈ S, (toM θ).IsPositive)
    (hin : ∀ γ : Γ, ∀ θ ∈ S, ∀ p ∈ 𝒟, ∀ obs, (toM (γ • θ)).QXY p.1 p.2 obs = (toM θ).QXY p.1 p.2 obs)
    (hT : ∃ γ : Γ, ∃ θ ∈ S, ∃ obs, (toM (γ • θ)).QXY X Y obs ≠ (toM θ).QXY X Y obs) :
    ¬ PGIdentifiable G 𝒟 X Y := fun h =>
  not_PGIdentifiableOn_of_group 𝒟 X Y S toM hS hpos hin hT
    (fun M₁ M₂ h₁ h₂ heq => h D M₁ M₂ h₁ h₂ heq)

/-- **(b′) is the general form of non-identifiability.**  The target is identifiable on `D` iff it is
invariant under every *involution* of the positive models that preserves all inputs.  (⇐: two
separating models are swapped by an input-preserving involution.)  So the content of a (b)-certificate
lies entirely in exhibiting a *structured* group (sign flips, `ℤ_m` characters, value permutations);
with arbitrary involutions allowed, (b) is a restatement of non-identifiability. -/
theorem PGIdentifiableOn_iff_invariant (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) :
    PGIdentifiableOn G D 𝒟 X Y ↔
      ∀ g : CausalModel G D → CausalModel G D, (∀ M, g (g M) = M) →
        (∀ M, M.IsPositive → (g M).IsPositive) →
        (∀ M, M.IsPositive → ∀ p ∈ 𝒟, ∀ obs, (g M).QXY p.1 p.2 obs = M.QXY p.1 p.2 obs) →
        ∀ M, M.IsPositive → ∀ obs, (g M).QXY X Y obs = M.QXY X Y obs := by
  classical
  constructor
  · intro hid g _ hgpos hgin M hM obs
    exact hid (g M) M (hgpos M hM) hM (hgin M hM) obs
  · intro h M₁ M₂ h₁ h₂ heq obs
    -- the transposition of `M₁` and `M₂`
    let g : CausalModel G D → CausalModel G D := fun M =>
      if M = M₁ then M₂ else if M = M₂ then M₁ else M
    have hinv : ∀ M, g (g M) = M := by
      intro M
      by_cases h1 : M = M₁
      · subst h1
        by_cases h21 : M₂ = M
        · simp [g, h21]
        · simp [g, h21]
      · by_cases h2 : M = M₂
        · subst h2; simp [g, h1]
        · simp [g, h1, h2]
    have hg1 : g M₁ = M₂ := by simp [g]
    have hg2 : g M₂ = M₁ := by
      by_cases h21 : M₂ = M₁
      · subst h21; simp [g]
      · simp [g, h21]
    have hg3 : ∀ M, M ≠ M₁ → M ≠ M₂ → g M = M := by
      intro M h1 h2; simp [g, h1, h2]
    have hgpos : ∀ M, M.IsPositive → (g M).IsPositive := by
      intro M hM
      by_cases h1 : M = M₁
      · subst h1; rw [hg1]; exact h₂
      · by_cases h2 : M = M₂
        · subst h2; rw [hg2]; exact h₁
        · rw [hg3 M h1 h2]; exact hM
    have hgin : ∀ M, M.IsPositive → ∀ p ∈ 𝒟, ∀ obs,
        (g M).QXY p.1 p.2 obs = M.QXY p.1 p.2 obs := by
      intro M _ p hp o
      by_cases h1 : M = M₁
      · subst h1; rw [hg1]; exact (heq p hp o).symm
      · by_cases h2 : M = M₂
        · subst h2; rw [hg2]; exact heq p hp o
        · rw [hg3 M h1 h2]
    have := h g hinv hgpos hgin M₁ h₁ obs
    rw [hg1] at this
    exact this.symm

end Causal

end TCAmbiguity

end Causality
