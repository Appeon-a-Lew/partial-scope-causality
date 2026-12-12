import Causality.TCForestDecidabilityAndBlockTransfer

/-!
# Single-Cycle Open-Arc Dichotomy, Cross-Scope Nested-Markov Equivalence, and Diamond Buffer / Off-Cubic Closures (`TCCycleDichotomyAndNestedMarkov`)

Three major theorems formalizing the Round 4 & Round 5 breakthroughs across all three open frontiers:

## Part 1 — Complete Single-Cycle Open-Arc `HyperTNEntails` Dichotomy (Arbitrary Singular Matrices)
* `cycleInc L`: degree-2 `L`-cycle incidence map (`L ≥ 2`), `OpenArc L`, `ArcWalk arcs u v w`,
  `HasUnitWindingComp arcs` (`∃ u, ArcWalk arcs u u 1`, equivalent to some connected component of
  the premise boundary graph having closed-walk winding gcd `1`).
* `cycle_openArc_entails_of_unitWinding`: **Sufficiency for arbitrary (even singular!) site matrices**
  via Fitting decomposition `im(T^N) ⊕ ker(T^N)` and an exact nilpotency-depth telescope
  `dep(A_e x) = dep(x) - len_e` on `R₁^inv ∩ R₂^nil`, proving `R₁^inv ≅ R₂^inv` as premise-quiver
  representations, hence conjugacy of monodromies and `tr(T₁) = tr(T₂)` (pure elementary linear algebra,
  zero `Analysis` or Krull–Schmidt imports!).
* `cycle_openArc_not_entails_of_noUnitWinding`: **Necessity via pure `{0,1}` real permutation matrices**
  (zero `ℂ` or `Analysis`!): Kronecker parity blocks `P(b)` over cyclic shifts `C_{m_j}` with
  component-specific permutation gauges `G_u^{(2)} = T₂^{-φ(u)} σ_D` satisfy every premise while
  separating `tr(T₁) = ∏ m_j > 0` from `tr(T₂) = 0`.
* `cycle_openArc_hyperTNEntails_iff`: Exact dichotomy
  `HyperTNEntails (cycleInc L) (openArcPremSet arcs) ↔ HasUnitWindingComp arcs`.
* `cycle7_disconn_2_3_not_entails`: Explicit witness on `C₇` with two disconnected components of
  windings `2` and `3` (global gcd `1`, yet `¬ HyperTNEntails`).

## Part 2 — Cross-Scope Intact-District Kernels, Full-Kernel Fixing Simulation, & Binary Triangle Non-Density
* `CrossScopeDistrictModel G D`: strictly positive cross-scope kernel family factoring over
  `G.ccomps P`, retaining fixed external parents `pa_G(K) \ K`, and satisfying ancestral marginalization.
* `crossScope_fixing_eq`: **Every `CrossScopeDistrictModel` satisfies EVERY Evans–Richardson fixing
  equality** `q_P / (q_K / ∑_{x_v} q_K) = q_{P \ {v}}` on arbitrary finite semi-Markovian ADMGs!
* `generalTNGenInv_simulates_fixing`: Directly on our Lean calculus `GeneralTNGenInvDerivable`,
  from any full-scope kernel `GeneralTNGenInvDerivable G 𝒟 P P` and any fixable `v ∈ P`, the
  existing constructors (`r2`, `r1`, `canon_down`, `tnHyperGenInv`) derive
  `GeneralTNGenInvDerivable G 𝒟 (P.erase v) (P.erase v)`.
* `triangle_sem_cauchy_schwarz_bound` & `triangle_crossScope_not_in_sem_closure`: On the binary
  bidirected triangle `A ↔ B ↔ C ↔ A`, EVERY positive SEM satisfies the Loomis–Whitney / Cauchy–Schwarz
  bound `P(1,1,1)² ≤ P(A=1) P(B=1) P(C=1)` (pure polynomial arithmetic, zero `sqrt`!), while the
  explicit strictly positive mixture `9/10` all-equal + `1/10` independent has fair marginals `1/2`
  and `P(1,1,1) = 37/80`, proving `(37/80)² - (1/2)³ = 569/6400 > 0` (outside the Euclidean closure
  of the SEM image!).

## Part 3 — Diamond Frontier Closures (`99aacc86` Anchor-Specific 34-Buffer & `k = 11 {3,7,10}` Off-Cubic Collinearity)
* `f99aacc86_one_ghost_residual` & `f99aacc86_anchor_specific_34_buffer`: Exact 5-step residual
  identity (`+v34, +u012, -u0, -v34, -u1`) plus ghost cancellation on `b₃ ⊗ V₄` (`+u13, -u123`)
  and `V₃ ⊗ b₄` (`+u04, -u024`), proving `W₁(K) = W₂(K)` whenever `K ∈ ∑_b c_b ⊗ (A₃₄ ∩ T_b)`.
* `anyRank_symPow8_linIndep_no10collinear`: Complete-multipartite line-matching hyperplane separator
  proving in **ANY** core rank `Fin r` that any `m ≤ 17` pairwise projectively distinct nonzero
  vectors with no `10` in a 2D subspace have linearly independent 8th tensor powers.
* `k11_3710_offCubic_le17_collinear`: On `k = 11 {3,7,10}` in **ANY** core rank `Fin r`, if a
  wire-uniform `SplitBoxTwin` has `0 < |S| ≤ 17` contributing Model-2 directions outside Model 1's
  cubic span, then ALL directions in `S` lie in a single 2D subspace (collinear in projective space).
* `k11_sharp_twoLine_commonRoot`: Exact verification of the sharp 12-point two-line common root
  `∑_{t=1}^{12} (-1)^{t-1} C(12,t) (x + t y)^{⊗ 11} = x^{⊗ 11}`.
-/

namespace Causality.TCCycleDichotomyAndNestedMarkov

open Causality
open Causality.PartialScope
open Causality.TransferCalculus
open Causality.TCGeneralTNGenInv
open Causality.TCDegree2Realification
open Causality.TCK10K12Resolution
open Causality.TCSwapProj
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open scoped BigOperators

/-! ==========================================================================
## Part 1 — Complete Single-Cycle Open-Arc `HyperTNEntails` Dichotomy
========================================================================== -/

section SingleCycleDichotomy

/-! ### 1a. Elementary Basis-Trace & Fitting Decomposition (Zero `Analysis` / `Matrix.trace`) -/

/-- Basis trace of an endomorphism `f : V →ₗ[ℝ] V` with respect to a finite basis `b`. -/
noncomputable def basisTrace {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (f : V →ₗ[ℝ] V) : ℝ :=
  ∑ i : ι, b.repr (f (b i)) i

/-- Helper: evaluating a finite sum of scalar-multiplied `Finsupp`s at a coordinate `k`. -/
lemma finsupp_sum_smul_apply {ι κ : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → κ →₀ ℝ) (k : κ) :
    (∑ i ∈ s, c i • g i) k = ∑ i ∈ s, c i * g i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, ih]

/-- Cyclicity of `basisTrace`: `tr_b(f ∘ g) = tr_{b'}(g ∘ f)` for ANY finite bases `b, b'`. -/
lemma basisTrace_comp_comm {ι₁ ι₂ V W : Type*} [Fintype ι₁] [Fintype ι₂]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ W)
    (f : W →ₗ[ℝ] V) (g : V →ₗ[ℝ] W) :
    basisTrace b₁ (f.comp g) = basisTrace b₂ (g.comp f) := by
  unfold basisTrace
  have hL : ∀ i : ι₁, b₁.repr (f (g (b₁ i))) i =
      ∑ j : ι₂, b₂.repr (g (b₁ i)) j * b₁.repr (f (b₂ j)) i := by
    intro i
    have hg : g (b₁ i) = ∑ j : ι₂, b₂.repr (g (b₁ i)) j • b₂ j := (b₂.sum_repr (g (b₁ i))).symm
    have hfg : b₁.repr (f (g (b₁ i))) = ∑ j : ι₂, b₂.repr (g (b₁ i)) j • b₁.repr (f (b₂ j)) := by
      conv_lhs => rw [hg]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, map_smul]
    rw [hfg, finsupp_sum_smul_apply]
  have hR : ∀ j : ι₂, b₂.repr (g (f (b₂ j))) j =
      ∑ i : ι₁, b₁.repr (f (b₂ j)) i * b₂.repr (g (b₁ i)) j := by
    intro j
    have hf : f (b₂ j) = ∑ i : ι₁, b₁.repr (f (b₂ j)) i • b₁ i := (b₁.sum_repr (f (b₂ j))).symm
    have hgf : b₂.repr (g (f (b₂ j))) = ∑ i : ι₁, b₁.repr (f (b₂ j)) i • b₂.repr (g (b₁ i)) := by
      conv_lhs => rw [hf]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul, map_smul]
    rw [hgf, finsupp_sum_smul_apply]
  simp only [LinearMap.comp_apply]
  calc (∑ i : ι₁, b₁.repr (f (g (b₁ i))) i)
      = ∑ i : ι₁, ∑ j : ι₂, b₂.repr (g (b₁ i)) j * b₁.repr (f (b₂ j)) i :=
        Finset.sum_congr rfl (fun i _ => hL i)
    _ = ∑ j : ι₂, ∑ i : ι₁, b₁.repr (f (b₂ j)) i * b₂.repr (g (b₁ i)) j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ j : ι₂, b₂.repr (g (f (b₂ j))) j :=
        (Finset.sum_congr rfl (fun j _ => hR j)).symm

/-- Conjugacy invariance of `basisTrace` under any linear equivalence `e : V ≃ₗ[ℝ] W`. -/
lemma basisTrace_conj {ι₁ ι₂ V W : Type*} [Fintype ι₁] [Fintype ι₂]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ W)
    (e : V ≃ₗ[ℝ] W) (f : V →ₗ[ℝ] V) (g : W →ₗ[ℝ] W)
    (hconj : ∀ x : V, e (f x) = g (e x)) :
    basisTrace b₁ f = basisTrace b₂ g := by
  have h1 : f = (e.symm.toLinearMap.comp g).comp e.toLinearMap := by
    ext x; simp [← hconj x]
  have h2 : g = e.toLinearMap.comp (e.symm.toLinearMap.comp g) := by
    ext y; simp
  rw [h1, basisTrace_comp_comm b₁ b₂ (e.symm.toLinearMap.comp g) e.toLinearMap, ← h2]

/-- Complementary projections sum to the identity on any `IsCompl U N`. -/
lemma isCompl_proj_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    {U N : Submodule ℝ V} (hUN : IsCompl U N) (x : V) :
    (U.projectionOnto N hUN x).val + (N.projectionOnto U hUN.symm x).val = x := by
  have hx : x ∈ U ⊔ N := by rw [hUN.codisjoint.eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, n, hn, rfl⟩
  rw [map_add, map_add, Submodule.projectionOnto_apply_left hUN ⟨u, hu⟩,
    Submodule.projectionOnto_apply_right hUN ⟨n, hn⟩,
    Submodule.projectionOnto_apply_right hUN.symm ⟨u, hu⟩,
    Submodule.projectionOnto_apply_left hUN.symm ⟨n, hn⟩]
  simp

/-- Direct-sum trace additivity: if `IsCompl U N` and `f` preserves `U`, and `fN := π_N ∘ f|_N`,
then `tr(f) = tr(f|_U) + tr(fN)` (handles both invariant `N` and upper-triangular quotient!). -/
lemma basisTrace_add_of_isCompl {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (b : Module.Basis ι ℝ V)
    {U N : Submodule ℝ V} (hUN : IsCompl U N)
    (f : V →ₗ[ℝ] V) (hU : ∀ u ∈ U, f u ∈ U) :
    let fU : U →ₗ[ℝ] U := f.restrict (fun u hu => hU u hu)
    let πN : V →ₗ[ℝ] N := N.projectionOnto U hUN.symm
    let fN : N →ₗ[ℝ] N := πN.comp (f.comp N.subtype)
    basisTrace b f =
      basisTrace (Module.finBasis ℝ U) fU + basisTrace (Module.finBasis ℝ N) fN := by
  intro fU πN fN
  let e : (U × N) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl U N hUN
  let bU := Module.finBasis ℝ U
  let bN := Module.finBasis ℝ N
  let bProd : Module.Basis (Fin (Module.finrank ℝ U) ⊕ Fin (Module.finrank ℝ N)) ℝ (U × N) :=
    bU.prod bN
  let bV := bProd.map e
  have hind : basisTrace b f = basisTrace bV f := by
    simpa using basisTrace_comp_comm b bV f LinearMap.id
  rw [hind]
  unfold basisTrace
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    have hmap : e (bProd (Sum.inl i)) = (bU i).val := by simp [bProd, e]
    have hfu : f (bV (Sum.inl i)) = e (fU (bU i), 0) := by
      simp [bV, hmap, e, fU]
    rw [hfu]
    have hrep : bV.repr (e (fU (bU i), 0)) = bProd.repr (fU (bU i), 0) := by
      simp [bV]
    rw [hrep]
    simp only [bProd, Module.Basis.prod_repr_inl]
    rfl
  · apply Finset.sum_congr rfl; intro j _
    have hmap : e (bProd (Sum.inr j)) = (bN j).val := by simp [bProd, e]
    let πU : V →ₗ[ℝ] U := U.projectionOnto N hUN
    have hdecomp : f (bN j).val = (πU (f (bN j).val)).val + (πN (f (bN j).val)).val :=
      (isCompl_proj_add hUN (f (bN j).val)).symm
    have hfe : f (bV (Sum.inr j)) = e (πU (f (bN j).val), fN (bN j)) := by
      change f (e (bProd (Sum.inr j))) = (πU (f (bN j).val)).val + (fN (bN j)).val
      rw [hmap]; exact hdecomp
    rw [hfe]
    have hrep : bV.repr (e (πU (f (bN j).val), fN (bN j))) =
        bProd.repr (πU (f (bN j).val), fN (bN j)) := by
      simp [bV]
    rw [hrep]
    simp only [bProd, Module.Basis.prod_repr_inr]
    rfl

/-- Left-stepping power application for linear endomorphisms: `(f ^ (m + 1)) x = f ((f ^ m) x)`. -/
lemma end_pow_succ_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] V) (m : ℕ) (x : V) :
    (f ^ (m + 1)) x = f ((f ^ m) x) := by rw [pow_succ']; rfl

/-- Right-stepping power application for linear endomorphisms: `(f ^ (m + 1)) x = (f ^ m) (f x)`. -/
lemma end_pow_succ_apply_right {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] V) (m : ℕ) (x : V) :
    (f ^ (m + 1)) x = (f ^ m) (f x) := by rw [pow_succ]; rfl

/-- Every nilpotent endomorphism on a finite-dimensional real vector space has trace `0`! -/
lemma basisTrace_nilpotent_eq_zero :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
      (_ : Module.finrank ℝ V = d)
      (f : V →ₗ[ℝ] V) (k : ℕ) (_ : f ^ k = 0),
      basisTrace (Module.finBasis ℝ V) f = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd f k hk
    by_cases h0 : d = 0
    · unfold basisTrace
      apply Finset.sum_eq_zero; intro i _
      exact absurd i.2 (by omega)
    · -- Since `d > 0` and `f^k = 0`, `ker f ≠ ⊥`!
      have hK_ne : LinearMap.ker f ≠ ⊥ := by
        intro hbot
        have hnz : ∃ x : V, x ≠ 0 := by
          by_contra hall; push Not at hall
          have hsub : Subsingleton V := ⟨fun a b => by rw [hall a, hall b]⟩
          have : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
          omega
        rcases hnz with ⟨x, hx⟩
        have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
        have hpow_nz : ∀ m : ℕ, (f ^ m) x ≠ 0 := by
          intro m; induction m with
          | zero => simpa using hx
          | succ m ihm =>
            intro h0'; apply ihm
            rw [end_pow_succ_apply] at h0'
            exact hinj (by simpa using h0')
        exact hpow_nz k (by rw [hk]; rfl)
      have hK_pos : 0 < Module.finrank ℝ (LinearMap.ker f) := by
        by_contra hle
        have hkz : Module.finrank ℝ (LinearMap.ker f) = 0 := by omega
        exact hK_ne (Submodule.finrank_eq_zero.mp hkz)
      rcases Submodule.exists_isCompl (LinearMap.ker f) with ⟨T, hKT⟩
      have hUinv : ∀ u ∈ LinearMap.ker f, f u ∈ LinearMap.ker f := by
        intro u hu; rw [LinearMap.mem_ker] at hu ⊢; rw [hu, map_zero]
      rw [basisTrace_add_of_isCompl (Module.finBasis ℝ V) hKT f hUinv]
      have htrK : basisTrace (Module.finBasis ℝ (LinearMap.ker f))
          (f.restrict (fun u hu => hUinv u hu)) = 0 := by
        unfold basisTrace
        apply Finset.sum_eq_zero; intro i _
        have hi : f (Module.finBasis ℝ (LinearMap.ker f) i).val = 0 :=
          (Module.finBasis ℝ (LinearMap.ker f) i).2
        have hzero : (f.restrict (fun u hu => hUinv u hu)) (Module.finBasis ℝ (LinearMap.ker f) i) = 0 :=
          Subtype.ext hi
        rw [hzero, map_zero]; rfl
      -- Induced operator `fT := πT ∘ f|_T` is nilpotent (`fT^k = 0`) on `T`, with `finrank T < d`!
      let πT : V →ₗ[ℝ] T := T.projectionOnto (LinearMap.ker f) hKT.symm
      let fT : T →ₗ[ℝ] T := πT.comp (f.comp T.subtype)
      have hcomm : ∀ x : V, fT (πT x) = πT (f x) := by
        intro x
        let πK : V →ₗ[ℝ] LinearMap.ker f := (LinearMap.ker f).projectionOnto T hKT
        have hx : x = (πK x).val + (πT x).val :=
          (isCompl_proj_add hKT x).symm
        have hfx : f x = f (πT x).val := by
          conv_lhs => rw [hx]
          rw [map_add, (πK x).2, zero_add]
        simp [fT, hfx]
      have hpow : ∀ m : ℕ, ∀ x : V, (fT ^ m) (πT x) = πT ((f ^ m) x) := by
        intro m; induction m with
        | zero => intro x; rfl
        | succ m ihm =>
          intro x
          rw [end_pow_succ_apply, end_pow_succ_apply, ihm, hcomm]
      have hfTk : fT ^ k = 0 := by
        apply LinearMap.ext; intro t
        have ht : πT t.val = t := Submodule.projectionOnto_apply_left hKT.symm t
        rw [← ht, hpow k t.val, hk]; simp
      have hTlt : Module.finrank ℝ T < d := by
        have hadd := Submodule.finrank_add_eq_of_isCompl hKT
        omega
      have htrT : basisTrace (Module.finBasis ℝ T) fT = 0 :=
        ih (Module.finrank ℝ T) hTlt rfl fT k hfTk
      rw [htrK, htrT, add_zero]

/-- Elementary Fitting decomposition on a finite-dimensional real vector space:
for any `N ≥ finrank ℝ V`, `IsCompl (range (f^N)) (ker (f^N))` and `f` restricts to an
automorphism on `range (f^N)`! -/
lemma fitting_isCompl {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (f : V →ₗ[ℝ] V) {N : ℕ} (hN : Module.finrank ℝ V ≤ N) :
    IsCompl (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N)) := by
  -- The ascending chain `ker (f^0) ≤ ker (f^1) ≤ ...` stabilizes by step `finrank ℝ V`!
  have hmono : ∀ m : ℕ, LinearMap.ker (f ^ m) ≤ LinearMap.ker (f ^ (m + 1)) := by
    intro m x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [end_pow_succ_apply, hx, map_zero]
  have hstab : ∀ m : ℕ, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) →
      ∀ r : ℕ, LinearMap.ker (f ^ (m + r)) = LinearMap.ker (f ^ m) := by
    intro m hm r; induction r with
    | zero => simp
    | succ r ihr =>
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        have hfx : f x ∈ LinearMap.ker (f ^ (m + r)) := by
          rw [LinearMap.mem_ker]
          have : (f ^ (m + r)) (f x) = (f ^ (m + (r + 1))) x := by
            rw [← end_pow_succ_apply_right]; congr 1
          rw [this, hx]
        rw [ihr] at hfx
        have hx1 : x ∈ LinearMap.ker (f ^ (m + 1)) := by
          rw [LinearMap.mem_ker, end_pow_succ_apply_right]
          exact hfx
        rwa [← hm] at hx1
      · intro x hx
        rw [← ihr] at hx; exact hmono (m + r) hx
  have hex : ∃ m ≤ Module.finrank ℝ V, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) := by
    by_contra hno; push Not at hno
    have hstrict : ∀ m ≤ Module.finrank ℝ V + 1, m ≤ Module.finrank ℝ (LinearMap.ker (f ^ m)) := by
      intro m; induction m with
      | zero => intro _; omega
      | succ m ihm =>
        intro hm
        have hle := ihm (by omega)
        have hlt : LinearMap.ker (f ^ m) < LinearMap.ker (f ^ (m + 1)) :=
          lt_of_le_of_ne (hmono m) (hno m (by omega))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt
        omega
    have hbig := hstrict (Module.finrank ℝ V + 1) le_rfl
    have hleV := Submodule.finrank_le (LinearMap.ker (f ^ (Module.finrank ℝ V + 1)))
    omega
  rcases hex with ⟨m, hmle, hm⟩
  have hker2N : LinearMap.ker (f ^ (N + N)) = LinearMap.ker (f ^ N) := by
    have h1 := hstab m hm (N - m)
    have h2 := hstab m hm (N + N - m)
    rw [show m + (N - m) = N by omega] at h1
    rw [show m + (N + N - m) = N + N by omega] at h2
    rw [h2, h1]
  have hdisj : Disjoint (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    have hx2 : x ∈ LinearMap.ker (f ^ (N + N)) := by
      rw [LinearMap.mem_ker, pow_add]
      exact hx
    rw [hker2N] at hx2
    exact hx2
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N))
  have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ N)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h1
  omega

/-- Natural-number cast into `Fin L` via `Fin.ofNat L`. -/
def finNat (L : ℕ) [NeZero L] (k : ℕ) : Fin L := Fin.ofNat L k

@[simp] lemma finNat_val (L : ℕ) [NeZero L] (k : ℕ) : (finNat L k).val = k % L := Fin.val_ofNat L k
@[simp] lemma finNat_zero (L : ℕ) [NeZero L] : finNat L 0 = 0 := rfl
@[simp] lemma finNat_one (L : ℕ) [NeZero L] : finNat L 1 = 1 := rfl
@[simp] lemma finNat_self (L : ℕ) [NeZero L] : finNat L L = 0 := Fin.ext (by simp)
lemma finNat_add (L : ℕ) [NeZero L] (a b : ℕ) : finNat L (a + b) = finNat L a + finNat L b :=
  Fin.ext (by simp [Fin.val_add, Nat.add_mod])
@[simp] lemma finNat_mul_self (L : ℕ) [NeZero L] (m : ℕ) : finNat L (m * L) = 0 :=
  Fin.ext (by simp [Nat.mul_mod_left])
@[simp] lemma finNat_self_mul (L : ℕ) [NeZero L] (m : ℕ) : finNat L (L * m) = 0 :=
  Fin.ext (by simp [Nat.mul_mod_right])
@[simp] lemma finNat_val_eq (L : ℕ) [NeZero L] (i : Fin L) : finNat L i.val = i :=
  Fin.ext (by simp [Nat.mod_eq_of_lt i.2])

/-- Integer cast into `Fin m` via `finNat`. -/
def finInt (m : ℕ) [NeZero m] (z : ℤ) : Fin m :=
  if 0 ≤ z then finNat m z.toNat else -finNat m (-z).toNat

@[simp] lemma finInt_natCast (m : ℕ) [NeZero m] (n : ℕ) : finInt m (n : ℤ) = finNat m n := by
  simp [finInt]

@[simp] lemma finInt_neg_natCast (m : ℕ) [NeZero m] (n : ℕ) : finInt m (-(n : ℤ)) = -finNat m n := by
  unfold finInt
  by_cases hn : n = 0
  · subst hn; simp
  · have hneg : ¬ (0 ≤ -(n : ℤ)) := by omega
    simp only [hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]

@[simp] lemma finInt_self_mul (m : ℕ) [NeZero m] (k : ℤ) : finInt m ((m : ℤ) * k) = 0 := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [← Nat.cast_mul, finInt_natCast, finNat_self_mul]
  · rw [mul_neg, ← Nat.cast_mul, finInt_neg_natCast, finNat_self_mul, neg_zero]

/-- Linear equivalence transporting `Dom a → ℝ` to `Dom b → ℝ` along `h : a = b`. -/
def domEquiv {L : ℕ} {Dom : Fin L → Type} {a b : Fin L} (h : a = b) :
    (Dom a → ℝ) ≃ₗ[ℝ] (Dom b → ℝ) :=
  h ▸ LinearEquiv.refl ℝ (Dom a → ℝ)

@[simp] lemma domEquiv_rfl {L : ℕ} {Dom : Fin L → Type} {a : Fin L} (v : Dom a → ℝ) :
    domEquiv (Dom := Dom) (rfl : a = a) v = v := rfl

lemma domEquiv_trans {L : ℕ} {Dom : Fin L → Type} {a b c : Fin L}
    (h₁ : a = b) (h₂ : b = c) (v : Dom a → ℝ) :
    domEquiv (Dom := Dom) h₂ (domEquiv h₁ v) = domEquiv (h₁.trans h₂) v := by
  subst h₁; subst h₂; rfl

lemma domEquiv_apply {L : ℕ} {Dom : Fin L → Type} {a b : Fin L}
    (h : a = b) (f : Dom a → ℝ) (y : Dom b) :
    domEquiv h f y = f (eqRecDom Dom h y) := by
  subst h; rfl

private lemma eqRecDom_trans {L : Type} (D : L → Type) {a b c : L}
    (h₁ : a = b) (h₂ : b = c) (v : D c) :
    eqRecDom D h₁ (eqRecDom D h₂ v) = eqRecDom D (h₁.trans h₂) v := by
  subst h₁; subst h₂; rfl

/-! ### 1b. Single-Cycle `C_L` Open-Arc Setup & Premise Walk Graph -/

/-- Single-cycle incidence map on `L` factors and `L` legs (`L ≥ 2`): factor `i` touches `{i, i + 1}`. -/
def cycleInc (L : ℕ) [NeZero L] (i : Fin L) : Finset (Fin L) := {i, i + 1}

/-- Proper open arc on `C_L`: starts at leg `start`, traverses `len` consecutive factors (`1 ≤ len < L`),
ending at leg `start + len`. -/
structure OpenArc (L : ℕ) [NeZero L] where
  start : Fin L
  len : ℕ
  hlen_pos : 1 ≤ len
  hlen_lt : len < L
  deriving DecidableEq

namespace OpenArc

variable {L : ℕ} [NeZero L]

/-- End leg of an open arc `a`. -/
abbrev arcEnd (a : OpenArc L) : Fin L := a.start + (finNat L a.len)

/-- Factor set covered by an open arc `a`. -/
def arcFactors (a : OpenArc L) : Finset (Fin L) :=
  (Finset.range a.len).image (fun t => a.start + (finNat L t))

/-- Open boundary legs `{start, arcEnd}` of an open arc `a`. -/
def arcBoundary (a : OpenArc L) : Finset (Fin L) := {a.start, a.arcEnd}

/-- Signed seam winding across `L - 1 → 0` (`1` if `start + len ≥ L`, `0` otherwise). -/
def arcWinding (a : OpenArc L) : ℤ :=
  if L ≤ a.start.val + a.len then 1 else 0

lemma start_ne_end (a : OpenArc L) : a.start ≠ a.arcEnd := by
  intro h
  have hv := congrArg Fin.val h
  simp only [arcEnd, Fin.val_add, finNat_val] at hv
  have hs := a.start.2
  have hl1 := a.hlen_pos
  have hl2 := a.hlen_lt
  have hmod : a.len % L = a.len := Nat.mod_eq_of_lt hl2
  rw [hmod] at hv
  by_cases hc : a.start.val + a.len < L
  · rw [Nat.mod_eq_of_lt hc] at hv; omega
  · have hsub : (a.start.val + a.len) % L = a.start.val + a.len - L := by
      have : a.start.val + a.len - L < L := by omega
      rw [← Nat.mod_eq_of_lt this]
      conv_lhs => rw [show a.start.val + a.len = (a.start.val + a.len - L) + L by omega]
      exact Nat.add_mod_right _ _
    rw [hsub] at hv; omega

/-- Fundamental integer-length / seam-winding identity: `start + len = end + L * winding`! -/
lemma length_eq_winding (a : OpenArc L) :
    (a.start.val : ℤ) + (a.len : ℤ) = (a.arcEnd.val : ℤ) + (L : ℤ) * a.arcWinding := by
  have hs := a.start.2
  have hl2 := a.hlen_lt
  have hmod : a.len % L = a.len := Nat.mod_eq_of_lt hl2
  have hend : a.arcEnd.val = (a.start.val + a.len) % L := by
    simp [arcEnd, Fin.val_add, finNat_val, hmod]
  unfold arcWinding
  split_ifs with hc
  · have hsub : (a.start.val + a.len) % L = a.start.val + a.len - L := by
      have : a.start.val + a.len - L < L := by omega
      rw [← Nat.mod_eq_of_lt this]
      conv_lhs => rw [show a.start.val + a.len = (a.start.val + a.len - L) + L by omega]
      exact Nat.add_mod_right _ _
    rw [hend, hsub]; omega
  · rw [hend, Nat.mod_eq_of_lt (by omega)]; omega

end OpenArc

/-- Premise finset induced by a finite set of open arcs on `C_L`. -/
def openArcPremSet {L : ℕ} [NeZero L] (arcs : Finset (OpenArc L)) :
    Finset (Finset (Fin L) × Finset (Fin L)) :=
  arcs.image (fun a => (a.arcFactors, a.arcBoundary))

/-- Signed walks in the premise boundary graph on `Fin L`, tracking cumulative seam winding `w : ℤ`. -/
inductive ArcWalk {L : ℕ} [NeZero L] (arcs : Finset (OpenArc L)) : Fin L → Fin L → ℤ → Prop
  | nil (u : Fin L) : ArcWalk arcs u u 0
  | fwd {u v x : Fin L} {w : ℤ} (a : OpenArc L) :
      a ∈ arcs → a.start = u → a.arcEnd = v → ArcWalk arcs v x w →
      ArcWalk arcs u x (a.arcWinding + w)
  | bwd {u v x : Fin L} {w : ℤ} (a : OpenArc L) :
      a ∈ arcs → a.start = v → a.arcEnd = u → ArcWalk arcs v x w →
      ArcWalk arcs u x (-a.arcWinding + w)

lemma ArcWalk.trans {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)}
    {u v x : Fin L} {w₁ w₂ : ℤ}
    (h₁ : ArcWalk arcs u v w₁) (h₂ : ArcWalk arcs v x w₂) :
    ArcWalk arcs u x (w₁ + w₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | fwd a ha hs he _ ih =>
    rw [add_assoc]; exact ArcWalk.fwd a ha hs he (ih h₂)
  | bwd a ha hs he _ ih =>
    rw [add_assoc]; exact ArcWalk.bwd a ha hs he (ih h₂)

lemma ArcWalk.symm {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)}
    {u v : Fin L} {w : ℤ} (h : ArcWalk arcs u v w) :
    ArcWalk arcs v u (-w) := by
  induction h with
  | nil u => simpa using ArcWalk.nil u
  | fwd a ha hs he _ ih =>
    have h1 := ArcWalk.trans ih (ArcWalk.bwd a ha hs he (ArcWalk.nil _))
    convert h1 using 1; ring
  | bwd a ha hs he _ ih =>
    have h1 := ArcWalk.trans ih (ArcWalk.fwd a ha hs he (ArcWalk.nil _))
    convert h1 using 1; ring

lemma ArcWalk.zsmul {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)}
    {u : Fin L} {w : ℤ} (h : ArcWalk arcs u u w) (k : ℤ) :
    ArcWalk arcs u u (k * w) := by
  have hnat : ∀ n : ℕ, ArcWalk arcs u u ((n : ℤ) * w) := by
    intro n; induction n with
    | zero => simpa using ArcWalk.nil u
    | succ n ih =>
      have := ArcWalk.trans h ih
      convert this using 1; push_cast; ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n
  · have := (hnat n).symm
    convert this using 1; ring

/-- Exact component unit-winding condition: some leg `u` lies in a connected component of the
premise boundary graph having a closed walk of seam winding `1` (equivalently, component gcd `= 1`). -/
def HasUnitWindingComp {L : ℕ} [NeZero L] (arcs : Finset (OpenArc L)) : Prop :=
  ∃ u : Fin L, ArcWalk arcs u u 1

/-! ### 1c. Linear-Operator Evaluation of `cycleInc L` & Sufficiency (`cycle_openArc_entails_of_unitWinding`) -/

/-- Linear operator `M_i : (Dom i → ℝ) →ₗ[ℝ] (Dom (i+1) → ℝ)` associated with site `i` of `C_L`. -/
noncomputable def siteMap {L : ℕ} [NeZero L] (_hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (i : Fin L) :
    (Dom i → ℝ) →ₗ[ℝ] (Dom (i + 1) → ℝ) where
  toFun v y := ∑ x : Dom i, T i (fun l =>
    if h : l.val = i then eqRecDom Dom h x
    else eqRecDom Dom (by
      have hm : l.val = i ∨ l.val = i + 1 := by simpa [cycleInc] using l.2
      exact hm.resolve_left h) y) * v x
  map_add' v₁ v₂ := by
    funext y; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring

/-- Compose `k` consecutive site maps starting at leg `u : Fin L`:
`arcMap T u k : (Dom u → ℝ) →ₗ[ℝ] (Dom (u + finNat L k) → ℝ)`. -/
noncomputable def arcMap {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) :
    (u : Fin L) → (k : ℕ) → (Dom u → ℝ) →ₗ[ℝ] (Dom (u + finNat L k) → ℝ)
  | u, 0 => (domEquiv (Dom := Dom) (by simp : u = u + finNat L 0)).toLinearMap
  | u, k + 1 =>
    let step := siteMap hL T (u + finNat L k)
    let castEq := domEquiv (Dom := Dom) (by rw [finNat_add, finNat_one, add_assoc] : u + finNat L k + 1 = u + finNat L (k + 1))
    castEq.toLinearMap.comp (step.comp (arcMap hL T u k))

/-- Monodromy operator at leg `u : Fin L`: `arcMap T u L` transported back to `Dom u → ℝ`. -/
noncomputable def monodromy {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (u : Fin L) :
    (Dom u → ℝ) →ₗ[ℝ] (Dom u → ℝ) :=
  (domEquiv (Dom := Dom) (by simp : u + finNat L L = u)).toLinearMap.comp
    (arcMap hL T u L)

lemma siteMap_domEquiv {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) {a b : Fin L} (hab : a = b) (w : Dom a → ℝ) :
    siteMap hL T b (domEquiv hab w) = domEquiv (congrArg (· + 1) hab) (siteMap hL T a w) := by
  subst hab; rfl

lemma arcMap_domEquiv {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) {a b : Fin L} (hab : a = b) (k : ℕ) (w : Dom a → ℝ) :
    arcMap hL T b k (domEquiv hab w) = domEquiv (congrArg (· + finNat L k) hab) (arcMap hL T a k w) := by
  subst hab; rfl

lemma monodromy_pow_domEquiv {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) {a b : Fin L} (hab : a = b) (m : ℕ) (w : Dom a → ℝ) :
    ((monodromy hL T b) ^ m) (domEquiv hab w) = domEquiv hab (((monodromy hL T a) ^ m) w) := by
  subst hab; rfl

lemma arcMap_congr_len {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (u : Fin L) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (v : Dom u → ℝ) :
    arcMap hL T u k₁ v =
      domEquiv (Dom := Dom) (congrArg (fun k => u + finNat L k) hk.symm) (arcMap hL T u k₂ v) := by
  subst hk; rfl

/-- Matrix entry of `arcMap hL T u k` on standard basis vector `Pi.single x 1` equals the sum over
internal legs along the `k`-site path (for `1 ≤ k < L`, this is literally `evalSubTN (cycleInc L) T`!). -/
lemma arcMap_add {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (u : Fin L) (k₁ k₂ : ℕ) (v : Dom u → ℝ) :
    arcMap hL T u (k₁ + k₂) v =
      domEquiv (by rw [finNat_add, add_assoc] : (u + finNat L k₁) + finNat L k₂ = u + finNat L (k₁ + k₂))
        (arcMap hL T (u + finNat L k₁) k₂ (arcMap hL T u k₁ v)) := by
  induction k₂ with
  | zero =>
    dsimp only [arcMap]
    simp only [LinearEquiv.coe_toLinearMap]
    rw [domEquiv_trans]; simp
  | succ k₂ ih =>
    change arcMap hL T u ((k₁ + k₂) + 1) v = _
    dsimp only [arcMap]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [ih, siteMap_domEquiv, domEquiv_trans, domEquiv_trans]

/-- Commutation of `siteMap` with `monodromy`: `siteMap u ∘ monodromy u = monodromy (u + 1) ∘ siteMap u`. -/
lemma siteMap_comp_monodromy {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (u : Fin L) (v : Dom u → ℝ) :
    siteMap hL T u (monodromy hL T u v) = monodromy hL T (u + 1) (siteMap hL T u v) := by
  have hL1 : L + 1 = 1 + L := by omega
  have h1 : ∀ (a : Fin L) (w : Dom a → ℝ),
      arcMap hL T a 1 w = domEquiv (congrArg (a + ·) (finNat_one L).symm) (siteMap hL T a w) := by
    intro a w
    dsimp only [arcMap]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [siteMap_domEquiv, domEquiv_trans]
  have hA := arcMap_add hL T u L 1 v
  have hB := arcMap_add hL T u 1 L v
  have hAB : arcMap hL T u (L + 1) v =
      domEquiv (congrArg (fun k => u + finNat L k) hL1.symm)
        (arcMap hL T u (1 + L) v) := arcMap_congr_len hL T u hL1 v
  have hLHS : arcMap hL T u (L + 1) v =
      domEquiv (by simp [finNat_add] : u + 1 = u + finNat L (L + 1))
        (siteMap hL T u (monodromy hL T u v)) := by
    rw [hA, h1, domEquiv_trans]
    unfold monodromy; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [siteMap_domEquiv, domEquiv_trans]
  have hRHS : domEquiv (congrArg (fun k => u + finNat L k) hL1.symm)
        (arcMap hL T u (1 + L) v) =
      domEquiv (by simp [finNat_add] : u + 1 = u + finNat L (L + 1))
        (monodromy hL T (u + 1) (siteMap hL T u v)) := by
    rw [hB, h1, arcMap_domEquiv, domEquiv_trans, domEquiv_trans]
    unfold monodromy; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [domEquiv_trans]
  rw [hLHS, hRHS] at hAB
  exact (domEquiv _).injective hAB

/-- Evaluating `evalSubTN (cycleInc L) T a.arcFactors a.arcBoundary` equals the matrix entry of
`arcMap hL T a.start a.len`! -/
lemma evalSubTN_openArc_eq_arcMap {L : ℕ} [NeZero L] (hL : 2 ≤ L) {Dom : Fin L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e))
    (a : OpenArc L) (x₀ : Dom a.start) (y₀ : Dom a.arcEnd) :
    arcMap hL T a.start a.len (Pi.single x₀ 1) y₀ =
      evalSubTN (cycleInc L) T a.arcFactors a.arcBoundary (fun l =>
        if h : l.val = a.start then h ▸ x₀
        else (by
          have hm : l.val = a.start ∨ l.val = a.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
          exact hm.resolve_left h) ▸ y₀) := by
  -- Prove by induction on `k` (`1 ≤ k < L`)!
  rcases a with ⟨u, len, hpos, hlt⟩
  revert y₀
  induction len with
  | zero => omega
  | succ m ih =>
    intro y₀
    by_cases hm0 : m = 0
    · subst hm0
      have hfac : (OpenArc.mk u 1 hpos hlt).arcFactors = {u} := by
        ext e; simp [OpenArc.arcFactors]
      have hbd : (OpenArc.mk u 1 hpos hlt).arcBoundary = {u, u + 1} := by
        simp [OpenArc.arcBoundary, OpenArc.arcEnd]
      have hWempty : (OpenArc.mk u 1 hpos hlt).arcFactors.biUnion (cycleInc L) \ (OpenArc.mk u 1 hpos hlt).arcBoundary = ∅ := by
        rw [hfac, hbd]; ext l; simp [cycleInc]
      unfold evalSubTN
      let w₀ : LegAssign Dom ((OpenArc.mk u 1 hpos hlt).arcFactors.biUnion (cycleInc L) \ (OpenArc.mk u 1 hpos hlt).arcBoundary) :=
        fun l => absurd (by rw [← hWempty]; exact l.2) (Finset.notMem_empty _)
      rw [Finset.sum_eq_single w₀]
      · dsimp only [arcMap, siteMap]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [OpenArc.arcEnd] at y₀
        rw [domEquiv_apply]
        have hStepU : ∀ (v : Fin L) (hv : v = u),
            (∑ x : Dom v,
              T v (fun l =>
                if h : l.val = v then eqRecDom Dom h x
                else eqRecDom Dom (by
                  have hm : l.val = v ∨ l.val = v + 1 := by simpa [cycleInc] using l.2
                  exact hm.resolve_left h) (eqRecDom Dom (by rw [hv] : v + 1 = u + 1) (eqRecDom Dom (by simp [OpenArc.arcEnd] : u + 1 = (OpenArc.mk u 1 hpos hlt).arcEnd) y₀))) *
              (domEquiv (Dom := Dom) hv.symm (Pi.single x₀ 1) x)) =
            T u (fun l => if h : l.val = u then eqRecDom Dom h x₀
              else eqRecDom Dom (by
                have hm : l.val = u ∨ l.val = u + 1 := by simpa [cycleInc] using l.2
                exact hm.resolve_left h) (eqRecDom Dom (by simp [OpenArc.arcEnd] : u + 1 = (OpenArc.mk u 1 hpos hlt).arcEnd) y₀)) := by
          intro v hv; subst hv
          simp only [domEquiv_rfl, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          apply congrArg (T v); funext l
          by_cases hl : l.val = v
          · simp [hl]
          · simp only [hl, ↓reduceDIte, eqRecDom_trans]
        have hsum : (∑ x : Dom (u + finNat L 0),
            T (u + finNat L 0) (fun l =>
              if h : l.val = u + finNat L 0 then eqRecDom Dom h x
              else eqRecDom Dom (by
                have hm : l.val = u + finNat L 0 ∨ l.val = u + finNat L 0 + 1 := by simpa [cycleInc] using l.2
                exact hm.resolve_left h) (eqRecDom Dom (by rw [finNat_zero, finNat_one, add_zero] : u + finNat L 0 + 1 = u + finNat L 1) y₀)) *
              (domEquiv (Dom := Dom) (by simp : u = u + finNat L 0) (Pi.single x₀ 1) x)) =
            T u (fun l => if h : l.val = u then eqRecDom Dom h x₀
              else eqRecDom Dom (by
                have hm : l.val = u ∨ l.val = u + 1 := by simpa [cycleInc] using l.2
                exact hm.resolve_left h) (eqRecDom Dom (by simp [OpenArc.arcEnd] : u + 1 = (OpenArc.mk u 1 hpos hlt).arcEnd) y₀)) := by
          rw [← hStepU (u + finNat L 0) (by simp)]
          apply Finset.sum_congr rfl; intro x _
          congr 1
        have huMem : u ∈ (OpenArc.mk u 1 hpos hlt).arcFactors := by rw [hfac]; exact Finset.mem_singleton_self u
        rw [Finset.prod_eq_single (⟨u, huMem⟩ : ↥(OpenArc.mk u 1 hpos hlt).arcFactors)]
        · convert hsum using 1
          congr 1; funext l
          have hlmem : l.val ∈ (OpenArc.mk u 1 hpos hlt).arcBoundary := by
            rw [hbd]; simpa [cycleInc] using l.2
          simp only [hlmem, ↓reduceDIte]
          by_cases hl : l.val = u
          · rcases l with ⟨lv, hlv⟩; dsimp only at hl ⊢; subst hl; simp [eqRecDom]
          · rcases l with ⟨lv, hlv⟩; dsimp only at hl ⊢
            have hm : lv = u ∨ lv = u + 1 := by simpa [cycleInc] using hlv
            have h1 : lv = u + 1 := hm.resolve_left hl
            subst h1; simp [hl, eqRecDom]; rfl
        · intro e _ hne'; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hfac ▸ e.2))) hne'
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hne'; exfalso; apply hne'; funext l
        exact absurd (by rw [← hWempty]; exact l.2) (Finset.notMem_empty _)
      · intro h; exact absurd (Finset.mem_univ w₀) h
    · -- Inductive step `m ≥ 1`: split off the last site `eLast := u + m`!
      have hm_pos : 1 ≤ m := by omega
      have hm_lt : m < L := by omega
      let aPrev : OpenArc L := ⟨u, m, hm_pos, hm_lt⟩
      let aCur : OpenArc L := ⟨u, m + 1, hpos, hlt⟩
      let eLast : Fin L := u + (finNat L m)
      have heLastEnd : eLast + 1 = aCur.arcEnd := by
        simp [eLast, aCur, OpenArc.arcEnd, finNat_add, finNat_one, add_assoc]
      -- Expand `arcMap hL T u (m + 1) (Pi.single x₀ 1) y₀` via `siteMap hL T eLast`
      have hLHS : arcMap hL T u (m + 1) (Pi.single x₀ 1) y₀ =
          ∑ z : Dom eLast,
            T eLast (fun l =>
              if h : l.val = eLast then eqRecDom Dom h z
              else eqRecDom Dom ((by
                have hm : l.val = eLast ∨ l.val = eLast + 1 := by simpa [cycleInc] using l.2
                exact (hm.resolve_left h).trans heLastEnd)) y₀) *
            arcMap hL T u m (Pi.single x₀ 1) z := by
        dsimp only [arcMap, siteMap]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [OpenArc.arcEnd] at y₀
        rw [domEquiv_apply]
        apply Finset.sum_congr rfl; intro z _
        congr 1; apply congrArg (T eLast); funext l
        by_cases hl : l.val = eLast
        · simp [hl, eLast]
        · simp only [hl, ↓reduceDIte, eLast, eqRecDom_trans]
      rw [hLHS]
      have hIH : ∀ z : Dom eLast, arcMap hL T u m (Pi.single x₀ 1) z =
          evalSubTN (cycleInc L) T aPrev.arcFactors aPrev.arcBoundary (fun l =>
            if h : l.val = aPrev.start then h ▸ x₀
            else (by
              have hm : l.val = aPrev.start ∨ l.val = aPrev.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
              exact hm.resolve_left h) ▸ z) := fun z => ih hm_pos hm_lt x₀ z
      simp_rw [hIH]
      -- Now match the RHS `evalSubTN` by isolating `eLast` from `aCur.arcFactors` and `eLast` from internal legs!
      have hFacSplit : aCur.arcFactors = insert eLast aPrev.arcFactors := by
        ext e; simp [aCur, aPrev, OpenArc.arcFactors, Finset.range_add_one, eLast]
      have heLast_notMem : eLast ∉ aPrev.arcFactors := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨t, ht, hteq⟩
        have htlt : t < m := Finset.mem_range.mp ht
        have hv : (finNat L t) = (finNat L m) := add_left_cancel hteq
        have hv' := congrArg Fin.val hv
        simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans htlt hm_lt),
          Nat.mod_eq_of_lt hm_lt] at hv'
        omega
      have heLast_ne_u : eLast ≠ u := aPrev.start_ne_end.symm
      have heLast_ne_end : eLast ≠ aCur.arcEnd := by
        intro h
        have hv : (finNat L m) = (finNat L (m + 1)) := add_left_cancel h
        have hv' := congrArg Fin.val hv
        simp only [finNat_val, Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hlt] at hv'
        omega
      have hu_ne_end : u ≠ aCur.arcEnd := aCur.start_ne_end
      -- Internal legs of `aCur` = `insert eLast (internal legs of aPrev)`!
      have hIntSplit : (aCur.arcFactors.biUnion (cycleInc L)) \ aCur.arcBoundary =
          insert eLast ((aPrev.arcFactors.biUnion (cycleInc L)) \ aPrev.arcBoundary) := by
        ext l
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
          OpenArc.arcBoundary, OpenArc.arcFactors, Finset.mem_singleton, not_or]
        have hMemU : ∀ (k : ℕ), 1 ≤ k → k < L → ∀ l : Fin L,
            (∃ e ∈ (Finset.range k).image (fun t => u + (finNat L t)), l ∈ cycleInc L e) ↔
            ∃ t < k + 1, u + (finNat L t) = l := by
          intro k _ _ l
          constructor
          · rintro ⟨e, he, hle⟩
            rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
            have htlt : t < k := Finset.mem_range.mp ht
            rcases (by simpa [cycleInc] using hle : l = u + (finNat L t) ∨ l = u + (finNat L t) + 1) with rfl | rfl
            · exact ⟨t, by omega, rfl⟩
            · exact ⟨t + 1, by omega, by rw [finNat_add, finNat_one, add_assoc]⟩
          · rintro ⟨t, ht, rfl⟩
            by_cases ht0 : t = 0
            · subst ht0
              refine ⟨u, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩, by simp [cycleInc]⟩
            · refine ⟨u + (finNat L (t - 1)),
                Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
              have h1 : u + (finNat L (t - 1)) + 1 = u + (finNat L t) := by
                rw [add_assoc, ← finNat_one L, ← finNat_add, show t - 1 + 1 = t by omega]
              simp [cycleInc, h1]
        dsimp only [aCur, aPrev]
        rw [hMemU (m + 1) hpos hlt l, hMemU m hm_pos hm_lt l]
        have hEndPrev : aPrev.arcEnd = eLast := rfl
        change ((∃ t < m + 1 + 1, u + finNat L t = l) ∧ ¬l = u ∧ ¬l = aCur.arcEnd) ↔
            l = eLast ∨ (∃ t < m + 1, u + finNat L t = l) ∧ ¬l = u ∧ ¬l = eLast
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hnu, hne⟩
          by_cases htm : t = m
          · subst htm; exact Or.inl rfl
          · right
            have ht_ne_end : t ≠ m + 1 := by
              intro h; subst h; exact hne rfl
            refine ⟨⟨t, by omega, rfl⟩, hnu, ?_⟩
            intro heq; apply htm
            have hv : (finNat L t) = (finNat L m) := add_left_cancel heq
            have hv' := congrArg Fin.val hv
            simp only [finNat_val, Nat.mod_eq_of_lt (by omega : t < L),
              Nat.mod_eq_of_lt hm_lt] at hv'
            exact hv'
        · rintro (rfl | ⟨⟨t, ht, rfl⟩, hnu, hne⟩)
          · exact ⟨⟨m, by omega, rfl⟩, heLast_ne_u, heLast_ne_end⟩
          · refine ⟨⟨t, by omega, rfl⟩, hnu, ?_⟩
            intro heq
            have hv : (finNat L t) = (finNat L (m + 1)) := add_left_cancel heq
            have hv' := congrArg Fin.val hv
            simp only [finNat_val, Nat.mod_eq_of_lt (by omega : t < L),
              Nat.mod_eq_of_lt hlt] at hv'
            omega
      have heLast_notMem_int : eLast ∉ (aPrev.arcFactors.biUnion (cycleInc L)) \ aPrev.arcBoundary := by
        intro h; exact (Finset.mem_sdiff.mp h).2 (by simp [aPrev, OpenArc.arcBoundary, OpenArc.arcEnd, eLast])
      -- Reindex RHS sum over `LegAssign Dom (insert eLast W_prev)` as `Dom eLast × LegAssign Dom W_prev`!
      symm; unfold evalSubTN
      let Wcur := (aCur.arcFactors.biUnion (cycleInc L)) \ aCur.arcBoundary
      let Wprev := (aPrev.arcFactors.biUnion (cycleInc L)) \ aPrev.arcBoundary
      let eW : (Dom eLast × LegAssign Dom Wprev) ≃ LegAssign Dom Wcur :=
        { toFun := fun p l =>
            if h : l.val = eLast then eqRecDom Dom h p.1
            else p.2 ⟨l.val, by
              have hm : l.val ∈ insert eLast Wprev := by rw [← hIntSplit]; exact l.2
              exact (Finset.mem_insert.mp hm).resolve_left h⟩
          invFun := fun w =>
            (w ⟨eLast, by dsimp only [Wcur]; rw [hIntSplit]; exact Finset.mem_insert_self eLast Wprev⟩,
             fun l => w ⟨l.val, by dsimp only [Wcur]; rw [hIntSplit]; exact Finset.mem_insert_of_mem l.2⟩)
          left_inv := fun ⟨z, wp⟩ => by
            ext
            · simp [eqRecDom]
            · rename_i l
              have hne : l.val ≠ eLast := fun h => heLast_notMem_int (h ▸ l.2)
              simp [hne]
          right_inv := fun w => by
            funext l
            by_cases h : l.val = eLast
            · rcases l with ⟨lv, hlv⟩; dsimp only at h; subst h; simp [eqRecDom]
            · simp [h] }
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro wp _
      -- Split `∏ e : aCur.arcFactors` into `T eLast * ∏ e : aPrev.arcFactors`!
      have heIn : (⟨eLast, by rw [hFacSplit]; exact Finset.mem_insert_self eLast aPrev.arcFactors⟩ : ↥aCur.arcFactors) ∈
          Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ heIn]
      congr 1
      · apply congrArg (T eLast); funext l
        rcases l with ⟨lv, hlv⟩
        by_cases hl : lv = eLast
        · subst hl
          have hnB : eLast ∉ aCur.arcBoundary := by
            simp [aCur, OpenArc.arcBoundary, heLast_ne_u, heLast_ne_end]
          change (if h : eLast ∈ aCur.arcBoundary then _ else _) = _
          simp [hnB, eW, eqRecDom]
        · have hm : lv = eLast ∨ lv = eLast + 1 := by simpa [cycleInc] using hlv
          have hl1 : lv = eLast + 1 := hm.resolve_left hl
          have hlEnd : lv = aCur.arcEnd := hl1.trans heLastEnd
          have hB : lv ∈ aCur.arcBoundary := by simp [OpenArc.arcBoundary, hlEnd]
          have hnu : lv ≠ u := by rw [hlEnd]; exact hu_ne_end.symm
          change (if h : lv ∈ aCur.arcBoundary then _ else _) = _
          simp only [hB, ↓reduceDIte, hnu, hl]
          subst hlEnd; rfl
      · refine Finset.prod_bij
          (fun e he => ⟨e.val, by
            have hm : e.val ∈ insert eLast aPrev.arcFactors := by rw [← hFacSplit]; exact e.2
            exact (Finset.mem_insert.mp hm).resolve_left (fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h))⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun e _ => ⟨⟨e.val, by rw [hFacSplit]; exact Finset.mem_insert_of_mem e.2⟩,
            Finset.mem_erase.mpr ⟨fun h => heLast_notMem (by
              have hval : e.val = eLast := Subtype.mk.inj h
              exact hval ▸ e.2), Finset.mem_univ _⟩,
            rfl⟩)
          (fun e he => by
            apply congrArg (T e.val); funext l
            rcases l with ⟨lv, hlv⟩
            have hePrev : e.val ∈ aPrev.arcFactors :=
              (Finset.mem_insert.mp (by rw [← hFacSplit]; exact e.2)).resolve_left
                (fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h))
            have hneEnd : lv ≠ aCur.arcEnd := by
              intro hlEnd
              rcases Finset.mem_image.mp hePrev with ⟨t, ht, hteq⟩
              have htlt : t < m := Finset.mem_range.mp ht
              have hcl : lv = e.val ∨ lv = e.val + 1 := by simpa [cycleInc] using hlv
              rcases hcl with h1 | h2
              · have : (finNat L t) = (finNat L (m + 1)) := add_left_cancel (hteq.trans (h1.symm.trans hlEnd))
                have hv := congrArg Fin.val this
                simp only [finNat_val, Nat.mod_eq_of_lt (by omega : t < L), Nat.mod_eq_of_lt hlt] at hv
                omega
              · have hstep : u + finNat L (t + 1) = (u + finNat L t) + 1 := by
                  rw [finNat_add, finNat_one, add_assoc]
                have : (finNat L (t + 1)) = (finNat L (m + 1)) :=
                  add_left_cancel (by rw [hstep, hteq, ← h2, hlEnd])
                have hv := congrArg Fin.val this
                simp only [finNat_val, Nat.mod_eq_of_lt (by omega : t + 1 < L), Nat.mod_eq_of_lt hlt] at hv
                omega
            change (if h : lv ∈ aCur.arcBoundary then _ else _) = (if h : lv ∈ aPrev.arcBoundary then _ else _)
            by_cases hlu : lv = u
            · rcases hlu with rfl
              have hB1 : lv ∈ aCur.arcBoundary := by simp [OpenArc.arcBoundary, aCur]
              have hB2 : lv ∈ aPrev.arcBoundary := by simp [OpenArc.arcBoundary, aPrev]
              simp only [hB1, hB2, ↓reduceDIte]
              have hS1 : lv = aCur.start := rfl
              have hS2 : aCur.start = aPrev.start := rfl
              simp only [hS1]
              simp only [hS2, ↓reduceDIte]
              rfl
            · by_cases hle : lv = eLast
              · rcases hle with rfl
                have hnB1 : eLast ∉ aCur.arcBoundary := by simp [OpenArc.arcBoundary, aCur, hlu, hneEnd]
                have hB2 : eLast ∈ aPrev.arcBoundary := by
                  simp [aPrev, OpenArc.arcBoundary, OpenArc.arcEnd, eLast]
                simp only [hnB1, hB2, ↓reduceDIte]
                have hneS : eLast ≠ aPrev.start := hlu
                simp only [hneS, ↓reduceDIte, eW, Equiv.coe_fn_mk, eqRecDom]
                rfl
              · have hnB1 : lv ∉ aCur.arcBoundary := by simp [OpenArc.arcBoundary, aCur, hlu, hneEnd]
                have hnB2 : lv ∉ aPrev.arcBoundary := by
                  simp [aPrev, OpenArc.arcBoundary, OpenArc.arcEnd, hlu, hle, eLast]
                simp [hnB1, hnB2, hle, eW])

/-- Evaluating the full scalar cycle contraction `evalFullTN (cycleInc L) T ∅` equals
`basisTrace` of `monodromy hL T u` at ANY leg `u : Fin L`! -/
lemma evalFullTN_cycle_eq_basisTrace_monodromy {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (u : Fin L) :
    evalFullTN (cycleInc L) T ∅ (fun l => nomatch l.2) =
      basisTrace (Pi.basisFun ℝ (Dom u)) (monodromy hL T u) := by
  -- Express `monodromy hL T u` as `siteMap (u + (L - 1)) ∘ arcMap u (L - 1)`!
  have hLm1_pos : 1 ≤ L - 1 := by omega
  have hLm1_lt : L - 1 < L := by omega
  let aLast : OpenArc L := ⟨u, L - 1, hLm1_pos, hLm1_lt⟩
  let eLast : Fin L := u + (finNat L (L - 1))
  have heLast1 : eLast + 1 = u := by
    have hL0 : (finNat L L) = 0 := finNat_self L
    calc eLast + 1 = u + finNat L (L - 1 + 1) := by simp [eLast, finNat_add, finNat_one, add_assoc]
      _ = u + finNat L L := by rw [show L - 1 + 1 = L by omega]
      _ = u := by rw [hL0, add_zero]
  have hTrace : basisTrace (Pi.basisFun ℝ (Dom u)) (monodromy hL T u) =
      ∑ x : Dom u, ∑ z : Dom eLast,
        T eLast (fun l =>
          if h : l.val = eLast then eqRecDom Dom h z
          else eqRecDom Dom ((by
            have hm : l.val = eLast ∨ l.val = eLast + 1 := by simpa [cycleInc] using l.2
            exact (hm.resolve_left h).trans heLast1)) x) *
        arcMap hL T u (L - 1) (Pi.single x 1) z := by
    unfold basisTrace
    apply Finset.sum_congr rfl; intro x _
    simp only [Pi.basisFun_repr, Pi.basisFun_apply]
    unfold monodromy
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hLsucc : L = (L - 1) + 1 := by omega
    have h1 := arcMap_congr_len hL T u hLsucc (Pi.single x 1)
    rw [h1, domEquiv_apply, domEquiv_apply]
    dsimp only [arcMap, siteMap]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [domEquiv_apply]
    apply Finset.sum_congr rfl; intro z _
    congr 1; apply congrArg (T eLast); funext l
    by_cases hl : l.val = eLast
    · simp [hl, eLast]
    · simp only [hl, ↓reduceDIte, eLast, eqRecDom_trans]
  rw [hTrace]
  have hSubL : ∀ (x : Dom u) (z : Dom eLast), arcMap hL T u (L - 1) (Pi.single x 1) z =
      evalSubTN (cycleInc L) T aLast.arcFactors aLast.arcBoundary (fun l =>
        if h : l.val = aLast.start then h ▸ x
        else (by
          have hm : l.val = aLast.start ∨ l.val = aLast.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
          exact hm.resolve_left h) ▸ z) := fun x z => evalSubTN_openArc_eq_arcMap hL T aLast x z
  simp_rw [hSubL]
  -- Now match LHS `evalFullTN (cycleInc L) T ∅` by isolating `eLast` from `Finset.univ` and `{u, eLast}` from all legs!
  have hFacFull : (Finset.univ : Finset (Fin L)) = insert eLast aLast.arcFactors := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, true_iff, aLast, OpenArc.arcFactors, Finset.mem_image,
      Finset.mem_range, eLast]
    by_cases h : e = u + (finNat L (L - 1))
    · exact Or.inl h
    · right
      let t := (e - u).val
      have htlt : t < L := (e - u).2
      have hne : t ≠ L - 1 := by
        intro ht; apply h
        have : (e - u : Fin L) = (finNat L (L - 1)) := by
          ext; simp [t, ht, Nat.mod_eq_of_lt hLm1_lt]
        rw [← this]; abel
      refine ⟨t, by omega, ?_⟩
      have : (finNat L t) = e - u := by ext; simp [t]
      rw [this]; abel
  have heLast_notMem : eLast ∉ aLast.arcFactors := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, hteq⟩
    have htlt : t < L - 1 := Finset.mem_range.mp ht
    have hv : (finNat L t) = (finNat L (L - 1)) := add_left_cancel hteq
    have hv' := congrArg Fin.val hv
    simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans htlt hLm1_lt),
      Nat.mod_eq_of_lt hLm1_lt] at hv'
    omega
  have hLegsFull : (Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅ = Finset.univ := by
    ext l; simp only [Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨l, by simp [cycleInc]⟩
  have hWLast : (aLast.arcFactors.biUnion (cycleInc L)) \ aLast.arcBoundary =
      Finset.univ \ {u, eLast} := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, aLast, OpenArc.arcBoundary,
      OpenArc.arcEnd, eLast, Finset.mem_biUnion]
    constructor
    · exact fun h => h.2
    · intro hnB
      refine ⟨?_, hnB⟩
      by_cases hlu : l = u
      · exact absurd (by simp [hlu]) hnB
      · let t := (l - u).val
        have htlt : t < L := (l - u).2
        have htm : t ≠ L - 1 := by
          intro hm; apply hnB
          have : l - u = (finNat L (L - 1)) := by
            ext; simp [t, hm, Nat.mod_eq_of_lt hLm1_lt]
          have hle : l = u + (finNat L (L - 1)) := by rw [← this]; abel
          simp [hle]
        refine ⟨l, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by dsimp; omega), ?_⟩, by simp [cycleInc]⟩
        have : (finNat L t) = l - u := by ext; simp [t]
        rw [this]; abel
  have hu_ne_eLast : u ≠ eLast := aLast.start_ne_end
  unfold evalFullTN evalSubTN
  let Wfull := (Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅
  let Wlast := (aLast.arcFactors.biUnion (cycleInc L)) \ aLast.arcBoundary
  let eW : (Dom u × Dom eLast × LegAssign Dom Wlast) ≃ LegAssign Dom Wfull :=
    { toFun := fun p l =>
        if h1 : l.val = u then eqRecDom Dom h1 p.1
        else if h2 : l.val = eLast then eqRecDom Dom h2 p.2.1
        else p.2.2 ⟨l.val, by dsimp only [Wlast]; rw [hWLast]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩⟩
      invFun := fun w =>
        (w ⟨u, by dsimp only [Wfull]; rw [hLegsFull]; exact Finset.mem_univ u⟩,
         w ⟨eLast, by dsimp only [Wfull]; rw [hLegsFull]; exact Finset.mem_univ eLast⟩,
         fun l => w ⟨l.val, by dsimp only [Wfull]; rw [hLegsFull]; exact Finset.mem_univ l.val⟩)
      left_inv := fun ⟨x, z, wl⟩ => by
        ext
        · simp [eqRecDom]
        · simp [hu_ne_eLast.symm, eqRecDom]
        · rename_i l
          have hmem : l.val ∈ Finset.univ \ {u, eLast} := by rw [← hWLast]; exact l.2
          have h1 : l.val ≠ u := fun h => by
            have := (Finset.mem_sdiff.mp hmem).2; simp [h] at this
          have h2 : l.val ≠ eLast := fun h => by
            have := (Finset.mem_sdiff.mp hmem).2; simp [h] at this
          simp [h1, h2]
      right_inv := fun w => by
        funext l
        by_cases h1 : l.val = u
        · rcases l with ⟨lv, hlv⟩; dsimp only at h1; subst h1; simp [eqRecDom]
        · by_cases h2 : l.val = eLast
          · rcases l with ⟨lv, hlv⟩; dsimp only at h2; subst h2; simp [h1, eqRecDom]
          · simp [h1, h2] }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro wl _
  have heIn : (⟨eLast, Finset.mem_univ eLast⟩ : ↥(Finset.univ : Finset (Fin L))) ∈ Finset.univ :=
    Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ heIn]
  congr 1
  · apply congrArg (T eLast); funext l
    rcases l with ⟨lv, hlv⟩
    simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
    by_cases h2 : lv = eLast
    · subst h2
      simp [hu_ne_eLast.symm, eqRecDom]
    · have hm : lv = eLast ∨ lv = eLast + 1 := by simpa [cycleInc] using hlv
      have h1 : lv = u := (hm.resolve_left h2).trans heLast1
      subst h1
      simp [h2, eqRecDom]
  · refine Finset.prod_bij
      (fun e he => ⟨e.val, (Finset.mem_insert.mp (by rw [← hFacFull]; exact e.2)).resolve_left
        (fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h))⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun e _ => ⟨⟨e.val, Finset.mem_univ e.val⟩,
        Finset.mem_erase.mpr ⟨fun h => heLast_notMem (by
          have hval : e.val = eLast := Subtype.mk.inj h
          exact hval ▸ e.2), Finset.mem_univ _⟩,
        rfl⟩)
      (fun e _ => by
        apply congrArg (T e.val); funext l
        rcases l with ⟨lv, hlv⟩
        simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
        by_cases h1 : lv = u
        · rcases h1 with rfl
          have hB : lv ∈ aLast.arcBoundary := by simp [aLast, OpenArc.arcBoundary]
          simp only [hB, ↓reduceDIte]
          have hS : lv = aLast.start := rfl
          simp only [hS, ↓reduceDIte, eqRecDom]
          rfl
        · by_cases h2 : lv = eLast
          · rcases h2 with rfl
            have hB : eLast ∈ aLast.arcBoundary := by
              simp [aLast, OpenArc.arcBoundary, OpenArc.arcEnd, eLast]
            simp only [h1, hB, ↓reduceDIte]
            have hneS : eLast ≠ aLast.start := h1
            simp only [hneS, ↓reduceDIte, eqRecDom]
            rfl
          · have hnB : lv ∉ aLast.arcBoundary := by
              simp [aLast, OpenArc.arcBoundary, OpenArc.arcEnd, h1, h2, eLast]
            simp [h1, h2, hnB])

/-- **HEADLINE THEOREM 1A (`cycle_openArc_entails_of_unitWinding`):**
On the single cycle `C_L` (`L ≥ 2`), if SOME connected component of the open-arc premise graph
has a closed walk of seam winding `1` (`HasUnitWindingComp arcs`), then `HyperTNEntails` holds
for **arbitrary (even singular!) real site matrices**! -/
theorem cycle_openArc_entails_of_unitWinding {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (arcs : Finset (OpenArc L)) (hUnit : HasUnitWindingComp arcs) :
    HyperTNEntails (cycleInc L) (openArcPremSet arcs) := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x₀
  have hx₀ : x₀ = (fun l => nomatch l.2) := funext (fun l => nomatch l.2)
  subst hx₀
  rcases hUnit with ⟨u₀, hWalk₀⟩
  -- Express both full contractions as `basisTrace` of `monodromy` at `u₀`!
  rw [evalFullTN_cycle_eq_basisTrace_monodromy hL T₁ u₀,
      evalFullTN_cycle_eq_basisTrace_monodromy hL T₂ u₀]
  -- Every premise arc `a ∈ arcs` has identical linear map `arcMap T₁ = arcMap T₂`!
  have hArcEq : ∀ a ∈ arcs, arcMap hL T₁ a.start a.len = arcMap hL T₂ a.start a.len := by
    intro a ha
    have hp := hPrem (a.arcFactors, a.arcBoundary) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    ext x y
    have h1 := evalSubTN_openArc_eq_arcMap hL T₁ a x y
    have h2 := evalSubTN_openArc_eq_arcMap hL T₂ a x y
    simpa [Pi.basisFun_apply] using (h1.trans (congrFun hp _)).trans h2.symm
  -- Set uniform Fitting exponent `N := ∑ i : Fin L, Fintype.card (Dom i)`
  let N : ℕ := ∑ i : Fin L, Fintype.card (Dom i)
  have hNge : ∀ i : Fin L, Module.finrank ℝ (Dom i → ℝ) ≤ N := by
    intro i
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one, Finset.card_univ]
    exact Finset.single_le_sum (f := fun j => Fintype.card (Dom j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  let Rinv1 (i : Fin L) : Submodule ℝ (Dom i → ℝ) := LinearMap.range ((monodromy hL T₁ i) ^ N)
  let Rnil1 (i : Fin L) : Submodule ℝ (Dom i → ℝ) := LinearMap.ker ((monodromy hL T₁ i) ^ N)
  let Rinv2 (i : Fin L) : Submodule ℝ (Dom i → ℝ) := LinearMap.range ((monodromy hL T₂ i) ^ N)
  let Rnil2 (i : Fin L) : Submodule ℝ (Dom i → ℝ) := LinearMap.ker ((monodromy hL T₂ i) ^ N)
  have hFit1 : ∀ i, IsCompl (Rinv1 i) (Rnil1 i) := fun i => fitting_isCompl (monodromy hL T₁ i) (hNge i)
  have hFit2 : ∀ i, IsCompl (Rinv2 i) (Rnil2 i) := fun i => fitting_isCompl (monodromy hL T₂ i) (hNge i)
  -- Helper properties for any model `T`: `siteMap` and `arcMap` preserve `Rinv` (bijectively!) and `Rnil`!
  have hSitePow : ∀ (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (m : ℕ) (i : Fin L) (v : Dom i → ℝ),
      siteMap hL T i (((monodromy hL T i) ^ m) v) = ((monodromy hL T (i + 1)) ^ m) (siteMap hL T i v) := by
    intro T m; induction m with
    | zero => intro i v; rfl
    | succ m ih =>
      intro i v
      rw [end_pow_succ_apply, end_pow_succ_apply, siteMap_comp_monodromy, ih]
  have hArcPow : ∀ (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (m k : ℕ) (i : Fin L) (v : Dom i → ℝ),
      arcMap hL T i k (((monodromy hL T i) ^ m) v) =
        ((monodromy hL T (i + (finNat L k))) ^ m) (arcMap hL T i k v) := by
    intro T m k; induction k with
    | zero =>
      intro i v
      dsimp only [arcMap]
      simp only [LinearEquiv.coe_toLinearMap]
      exact (monodromy_pow_domEquiv hL T (by simp : i = i + finNat L 0) m v).symm
    | succ k ih =>
      intro i v
      dsimp only [arcMap]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [ih i v, hSitePow T m (i + (finNat L k))]
      exact (monodromy_pow_domEquiv hL T
        (by rw [finNat_add, finNat_one, add_assoc] : i + finNat L k + 1 = i + finNat L (k + 1)) m _).symm
  -- Monodromy restricted to `Rinv` is injective & surjective (hence bijective)!
  have hMonoBij : ∀ (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (i : Fin L),
      (∀ v ∈ LinearMap.range ((monodromy hL T i) ^ N), monodromy hL T i v ∈ LinearMap.range ((monodromy hL T i) ^ N)) ∧
      (∀ v ∈ LinearMap.range ((monodromy hL T i) ^ N), monodromy hL T i v = 0 → v = 0) ∧
      (∀ w ∈ LinearMap.range ((monodromy hL T i) ^ N), ∃ v ∈ LinearMap.range ((monodromy hL T i) ^ N), monodromy hL T i v = w) := by
    intro T i
    have hF := fitting_isCompl (monodromy hL T i) (hNge i)
    have hinv : ∀ v ∈ LinearMap.range ((monodromy hL T i) ^ N),
        monodromy hL T i v ∈ LinearMap.range ((monodromy hL T i) ^ N) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨monodromy hL T i x, ?_⟩
      rw [← end_pow_succ_apply, ← end_pow_succ_apply_right]
    have hinj : ∀ v ∈ LinearMap.range ((monodromy hL T i) ^ N), monodromy hL T i v = 0 → v = 0 := by
      intro v hv h0
      have hvN : v ∈ LinearMap.ker ((monodromy hL T i) ^ N) := by
        rw [LinearMap.mem_ker]
        have hNpos : 1 ≤ N ∨ N = 0 := by omega
        rcases hNpos with h1 | h0N
        · rw [show N = (N - 1) + 1 by omega, end_pow_succ_apply_right, h0, map_zero]
        · have hfr0 : Module.finrank ℝ (Dom i → ℝ) = 0 := by have := hNge i; omega
          have hbot : (⊤ : Submodule ℝ (Dom i → ℝ)) = ⊥ := by
            rw [← Submodule.finrank_eq_zero, finrank_top]; exact hfr0
          have : v ∈ (⊥ : Submodule ℝ (Dom i → ℝ)) := hbot ▸ Submodule.mem_top
          have hv0 : v = 0 := (Submodule.mem_bot ℝ).mp this
          simp [hv0]
      exact Submodule.disjoint_def.mp hF.disjoint v hv hvN
    have hsurj : ∀ w ∈ LinearMap.range ((monodromy hL T i) ^ N),
        ∃ v ∈ LinearMap.range ((monodromy hL T i) ^ N), monodromy hL T i v = w := by
      let fR := (monodromy hL T i).restrict (fun v hv => hinv v hv)
      have hfRinj : Function.Injective fR := by
        rw [injective_iff_map_eq_zero]
        intro ⟨v, hv⟩ h0
        exact Subtype.ext (hinj v hv (congrArg Subtype.val h0))
      have hfRsurj := LinearMap.injective_iff_surjective.mp hfRinj
      intro w hw
      rcases hfRsurj ⟨w, hw⟩ with ⟨⟨v, hv⟩, heq⟩
      exact ⟨v, hv, congrArg Subtype.val heq⟩
    exact ⟨hinv, hinj, hsurj⟩
  -- Hence EVERY `arcMap T i k` (`k ≤ L`) restricts to a BIJECTION `Rinv T i → Rinv T (i + k)` and maps `Rnil T i → Rnil T (i + k)`!
  have hArcStruct : ∀ (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (i : Fin L) (k : ℕ), k ≤ L →
      (∀ v ∈ LinearMap.range ((monodromy hL T i) ^ N),
        arcMap hL T i k v ∈ LinearMap.range ((monodromy hL T (i + (finNat L k))) ^ N)) ∧
      (∀ v ∈ LinearMap.ker ((monodromy hL T i) ^ N),
        arcMap hL T i k v ∈ LinearMap.ker ((monodromy hL T (i + (finNat L k))) ^ N)) ∧
      (∀ v ∈ LinearMap.range ((monodromy hL T i) ^ N), arcMap hL T i k v = 0 → v = 0) ∧
      (∀ w ∈ LinearMap.range ((monodromy hL T (i + (finNat L k))) ^ N),
        ∃ v ∈ LinearMap.range ((monodromy hL T i) ^ N), arcMap hL T i k v = w) := by
    intro T i k hkL
    have hR : ∀ v ∈ LinearMap.range ((monodromy hL T i) ^ N),
        arcMap hL T i k v ∈ LinearMap.range ((monodromy hL T (i + (finNat L k))) ^ N) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨arcMap hL T i k x, (hArcPow T N k i x).symm⟩
    have hK : ∀ v ∈ LinearMap.ker ((monodromy hL T i) ^ N),
        arcMap hL T i k v ∈ LinearMap.ker ((monodromy hL T (i + (finNat L k))) ^ N) := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← hArcPow T N k i v, hv, map_zero]
    have hInj : ∀ v ∈ LinearMap.range ((monodromy hL T i) ^ N), arcMap hL T i k v = 0 → v = 0 := by
      intro v hv h0
      have hcomp := arcMap_add hL T i k (L - k) v
      rw [h0, map_zero, map_zero] at hcomp
      have hadd : k + (L - k) = L := by omega
      have hmono0 : monodromy hL T i v = 0 := by
        unfold monodromy; simp only [LinearMap.comp_apply]
        have hEq : arcMap hL T i L v = 0 := by
          rw [arcMap_congr_len hL T i hadd.symm v, hcomp, map_zero]
        rw [hEq, map_zero]
      exact (hMonoBij T i).2.1 v hv hmono0
    have hSurj : ∀ w ∈ LinearMap.range ((monodromy hL T (i + (finNat L k))) ^ N),
        ∃ v ∈ LinearMap.range ((monodromy hL T i) ^ N), arcMap hL T i k v = w := by
      intro w hw
      -- Pull back along the complementary arc `L - k` from `i + k` to `i` and invert `monodromy` at `i + k`!
      rcases (hMonoBij T (i + (finNat L k))).2.2 w hw with ⟨w', hw', hmw'⟩
      have hcomp := arcMap_add hL T (i + (finNat L k)) (L - k) k w'
      have hadd : (L - k) + k = L := by omega
      have hEqI : (i + finNat L k) + finNat L (L - k) = i := by
        rw [add_assoc, ← finNat_add, show k + (L - k) = L by omega, finNat_self, add_zero]
      let eI : (Dom ((i + (finNat L k)) + (finNat L (L - k))) → ℝ) ≃ₗ[ℝ] (Dom i → ℝ) :=
        domEquiv (Dom := Dom) hEqI
      let v : Dom i → ℝ := eI (arcMap hL T (i + (finNat L k)) (L - k) w')
      have hvR : v ∈ LinearMap.range ((monodromy hL T i) ^ N) := by
        rcases hw' with ⟨x, rfl⟩
        refine ⟨eI (arcMap hL T (i + (finNat L k)) (L - k) x), ?_⟩
        dsimp only [v, eI]
        rw [monodromy_pow_domEquiv hL T hEqI N, ← hArcPow T N (L - k)]
      refine ⟨v, hvR, ?_⟩
      -- `arcMap T i k v = monodromy (i + k) w' = w`!
      have hLHS : arcMap hL T i k v = monodromy hL T (i + (finNat L k)) w' := by
        dsimp only [v, eI]
        rw [arcMap_domEquiv hL T hEqI k]
        unfold monodromy; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hL' := arcMap_congr_len hL T (i + (finNat L k)) hadd.symm w'
        rw [hL', hcomp, domEquiv_trans, domEquiv_trans]
      rw [hLHS, hmw']
    exact ⟨hR, hK, hInj, hSurj⟩
  -- **CORE LEMMA (Exact Nilpotency-Depth Telescope):**
  -- For ANY models `(T_A, T_B)` agreeing on all `arcs`, and ANY vertex `u` with a winding-1 closed walk,
  -- `Rinv(T_A, u) ⊓ Rnil(T_B, u) = ⊥`!
  have hDisjCross : ∀ (TA TB : ∀ e : Fin L, HNTensor Dom (cycleInc L e)),
      (∀ a ∈ arcs, arcMap hL TA a.start a.len = arcMap hL TB a.start a.len) →
      ∀ u : Fin L, ArcWalk arcs u u 1 →
      LinearMap.range ((monodromy hL TA u) ^ N) ⊓ LinearMap.ker ((monodromy hL TB u) ^ N) = ⊥ := by
    intro TA TB hEqAB u hW1
    -- Define the exact nilpotency step-killing predicate in model `TB`: `Kills TB i r x := arcMap TB i r x = 0`
    -- For `x ∈ ker ((monodromy TB i)^N)`, `arcMap TB i (N * L) x = 0`!
    have hKillsNL : ∀ (i : Fin L) (x : Dom i → ℝ),
        x ∈ LinearMap.ker ((monodromy hL TB i) ^ N) → arcMap hL TB i (N * L) x = 0 := by
      intro i x hx
      have hpow : ∀ m : ℕ, ∀ (y : Dom i → ℝ),
          arcMap hL TB i (m * L) y =
            domEquiv (Dom := Dom) (by simp [finNat_mul_self] : i = i + finNat L (m * L))
              (((monodromy hL TB i) ^ m) y) := by
        intro m; induction m with
        | zero =>
          intro y
          have h0 : 0 * L = 0 := zero_mul L
          rw [arcMap_congr_len hL TB i h0 y]
          dsimp only [arcMap]
          simp only [LinearEquiv.coe_toLinearMap, pow_zero, one_apply_eq_self]
          rw [domEquiv_trans]
        | succ m ihm =>
          intro y
          have h1 : (m + 1) * L = m * L + L := by ring
          have h2 := arcMap_congr_len hL TB i h1 y
          rw [h2, arcMap_add, ihm, arcMap_domEquiv, end_pow_succ_apply]
          unfold monodromy; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [domEquiv_trans, domEquiv_trans, domEquiv_trans]
      rw [hpow N x, LinearMap.mem_ker.mp hx, map_zero]
    -- Exact depth relation across an observed arc `a ∈ arcs`!
    -- For ANY `x ∈ K a.start`, `y = arcMap TA a.start a.len x ∈ K a.arcEnd`, and if `x ≠ 0` then `y ≠ 0`,
    -- and `∀ r : ℕ, arcMap TB a.arcEnd r y = 0 ↔ arcMap TB a.start (a.len + r) x = 0`!
    have hStepK : ∀ (a : OpenArc L), a ∈ arcs →
        (∀ x ∈ LinearMap.range ((monodromy hL TA a.start) ^ N) ⊓ LinearMap.ker ((monodromy hL TB a.start) ^ N),
          let y := arcMap hL TA a.start a.len x
          y ∈ LinearMap.range ((monodromy hL TA a.arcEnd) ^ N) ⊓ LinearMap.ker ((monodromy hL TB a.arcEnd) ^ N) ∧
          (x ≠ 0 → y ≠ 0) ∧
          (∀ r : ℕ, arcMap hL TB a.arcEnd r y = 0 ↔ arcMap hL TB a.start (a.len + r) x = 0)) ∧
        (∀ y ∈ LinearMap.range ((monodromy hL TA a.arcEnd) ^ N) ⊓ LinearMap.ker ((monodromy hL TB a.arcEnd) ^ N),
          ∃ x ∈ LinearMap.range ((monodromy hL TA a.start) ^ N) ⊓ LinearMap.ker ((monodromy hL TB a.start) ^ N),
            arcMap hL TA a.start a.len x = y) := by
      intro a ha
      have hlen := le_of_lt a.hlen_lt
      have hSA := hArcStruct TA a.start a.len hlen
      have hSB := hArcStruct TB a.start a.len hlen
      have hEq := hEqAB a ha
      constructor
      · intro x hx
        refine ⟨⟨hSA.1 x hx.1, by rw [hEq]; exact hSB.2.1 x hx.2⟩,
          fun hnz h0 => hnz (hSA.2.2.1 x hx.1 h0), fun r => ?_⟩
        rw [arcMap_add hL TB a.start a.len r x, ← hEq]
        exact ⟨fun h => by rw [h, map_zero],
          fun h => (domEquiv (Dom := Dom) (by rw [finNat_add, add_assoc] : (a.start + finNat L a.len) + finNat L r = a.start + finNat L (a.len + r))).injective (by simpa using h)⟩
      · intro y hy
        rcases hSA.2.2.2 y hy.1 with ⟨x, hxR, hxy⟩
        -- Show `x ∈ ker ((monodromy TB a.start)^N)` using `IsCompl` of `TB`!
        have hFB := fitting_isCompl (monodromy hL TB a.start) (hNge a.start)
        let πI := (LinearMap.range ((monodromy hL TB a.start) ^ N)).projectionOnto
          (LinearMap.ker ((monodromy hL TB a.start) ^ N)) hFB
        let πK := (LinearMap.ker ((monodromy hL TB a.start) ^ N)).projectionOnto
          (LinearMap.range ((monodromy hL TB a.start) ^ N)) hFB.symm
        have hxDec : x = (πI x).val + (πK x).val :=
          (isCompl_proj_add hFB x).symm
        have hIm0 : arcMap hL TB a.start a.len (πI x).val = 0 := by
          have h1 : arcMap hL TB a.start a.len (πI x).val ∈
              LinearMap.range ((monodromy hL TB a.arcEnd) ^ N) := hSB.1 _ (πI x).2
          have h2 : arcMap hL TB a.start a.len (πK x).val ∈
              LinearMap.ker ((monodromy hL TB a.arcEnd) ^ N) := hSB.2.1 _ (πK x).2
          have hsum : arcMap hL TB a.start a.len (πI x).val + arcMap hL TB a.start a.len (πK x).val = y := by
            rw [← map_add, ← hxDec, ← hEq, hxy]
          have hInKer : arcMap hL TB a.start a.len (πI x).val ∈
              LinearMap.ker ((monodromy hL TB a.arcEnd) ^ N) := by
            dsimp only [OpenArc.arcEnd] at hy h2 ⊢
            have heq : arcMap hL TB a.start a.len (πI x).val =
                (y : Dom (a.start + finNat L a.len) → ℝ) - arcMap hL TB a.start a.len (πK x).val :=
              eq_sub_of_add_eq hsum
            rw [heq]; exact Submodule.sub_mem _ hy.2 h2
          exact Submodule.disjoint_def.mp (fitting_isCompl (monodromy hL TB a.arcEnd) (hNge a.arcEnd)).disjoint
            _ h1 hInKer
        have hπI0 : (πI x).val = 0 := hSB.2.2.1 _ (πI x).2 hIm0
        have hxK : x ∈ LinearMap.ker ((monodromy hL TB a.start) ^ N) := by
          rw [hxDec, hπI0, zero_add]; exact (πK x).2
        exact ⟨x, ⟨hxR, hxK⟩, hxy⟩
    -- Propagate a nonzero vector along ANY `ArcWalk arcs v₁ v₂ w`, tracking exact nilpotency depth!
    -- Specifically, if `x₁ ∈ K v₁` is nonzero and killed by `r₁` steps (`r₁ : ℤ`), then there is a nonzero
    -- `x₂ ∈ K v₂` killed by `r₂ := r₁ + (v₁.val - v₂.val) - L * w` steps (whenever `x₂` is nonzero, `r₂ > 0`)!
    -- Even cleaner: track `∃ d : ℕ, arcMap TB v d x = 0 ∧ (∀ d' < d, arcMap TB v d' x ≠ 0)` (exact minimal killing depth)!
    have hWalkDepth : ∀ {v₁ v₂ : Fin L} {w : ℤ}, ArcWalk arcs v₁ v₂ w →
        ∀ (x₁ : Dom v₁ → ℝ),
          x₁ ∈ LinearMap.range ((monodromy hL TA v₁) ^ N) ⊓ LinearMap.ker ((monodromy hL TB v₁) ^ N) →
          x₁ ≠ 0 →
          ∀ (d₁ : ℕ), arcMap hL TB v₁ d₁ x₁ = 0 → (∀ d' < d₁, arcMap hL TB v₁ d' x₁ ≠ 0) →
          ∃ (x₂ : Dom v₂ → ℝ) (d₂ : ℕ),
            x₂ ∈ LinearMap.range ((monodromy hL TA v₂) ^ N) ⊓ LinearMap.ker ((monodromy hL TB v₂) ^ N) ∧
            x₂ ≠ 0 ∧
            arcMap hL TB v₂ d₂ x₂ = 0 ∧ (∀ d' < d₂, arcMap hL TB v₂ d' x₂ ≠ 0) ∧
            (d₂ : ℤ) + (v₂.val : ℤ) + (L : ℤ) * w = (d₁ : ℤ) + (v₁.val : ℤ) := by
      intro v₁ v₂ w hW
      induction hW with
      | nil v =>
        intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁
        exact ⟨x₁, d₁, hx₁, hnz₁, hd₁, hmin₁, by ring⟩
      | @fwd v₁ v_mid v₂ w' a ha hs he hrest ih =>
        subst hs; subst he
        intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁
        have hS := (hStepK a ha).1 x₁ hx₁
        set y := arcMap hL TA a.start a.len x₁
        have hynz : y ≠ 0 := hS.2.1 hnz₁
        -- Since `y ≠ 0`, `arcMap TB a.start a.len x₁ = y ≠ 0`, so `a.len < d₁`!
        have hlen_lt_d1 : a.len < d₁ := by
          by_contra hle
          have hge : d₁ ≤ a.len := by omega
          have h0 : arcMap hL TB a.start a.len x₁ = 0 := by
            have hadd : d₁ + (a.len - d₁) = a.len := by omega
            have h1 : arcMap hL TB a.start (d₁ + (a.len - d₁)) x₁ = 0 := by
              rw [arcMap_add, hd₁, map_zero, map_zero]
            have hcast0 : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → arcMap hL TB a.start k₁ x₁ = 0 →
                arcMap hL TB a.start k₂ x₁ = 0 := by rintro k₁ _ rfl h; exact h
            exact hcast0 hadd h1
          rw [← hEqAB a ha] at h0
          exact hynz h0
        have hd_y : arcMap hL TB a.arcEnd (d₁ - a.len) y = 0 :=
          (hS.2.2 (d₁ - a.len)).mpr (by rw [show a.len + (d₁ - a.len) = d₁ by omega]; exact hd₁)
        have hmin_y : ∀ d' < d₁ - a.len, arcMap hL TB a.arcEnd d' y ≠ 0 := by
          intro d' hd' h0
          exact hmin₁ (a.len + d') (by omega) ((hS.2.2 d').mp h0)
        rcases ih y hS.1 hynz (d₁ - a.len) hd_y hmin_y with
          ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, hbal⟩
        refine ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, ?_⟩
        have hlenW := a.length_eq_winding
        have hsub : ((d₁ - a.len : ℕ) : ℤ) = (d₁ : ℤ) - (a.len : ℤ) := by omega
        linarith
      | @bwd v₁ v_mid v₂ w' a ha hs he hrest ih =>
        subst hs; subst he
        intro x₁ hx₁ hnz₁ d₁ hd₁ hmin₁
        rcases (hStepK a ha).2 x₁ hx₁ with ⟨x_mid, hx_mid, hmap⟩
        have hS := (hStepK a ha).1 x_mid hx_mid
        have hmid_nz : x_mid ≠ 0 := by
          intro h0; rw [h0, map_zero] at hmap; exact hnz₁ hmap.symm
        have hd_mid : arcMap hL TB a.start (a.len + d₁) x_mid = 0 :=
          (hS.2.2 d₁).mp (by simpa [hmap] using hd₁)
        have hmin_mid : ∀ d' < a.len + d₁, arcMap hL TB a.start d' x_mid ≠ 0 := by
          intro d' hd' h0
          by_cases hlt : d' < a.len
          · have h1 : arcMap hL TB a.start a.len x_mid = 0 := by
              have hadd : d' + (a.len - d') = a.len := by omega
              have h0' : arcMap hL TB a.start (d' + (a.len - d')) x_mid = 0 := by
                rw [arcMap_add, h0, map_zero, map_zero]
              have hcast0 : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → arcMap hL TB a.start k₁ x_mid = 0 →
                  arcMap hL TB a.start k₂ x_mid = 0 := by rintro k₁ _ rfl h; exact h
              exact hcast0 hadd h0'
            rw [← hEqAB a ha, hmap] at h1
            exact hnz₁ h1
          · have h2 : arcMap hL TB a.arcEnd (d' - a.len) x₁ = 0 := by
              rw [← hmap]; exact (hS.2.2 (d' - a.len)).mpr (by rw [show a.len + (d' - a.len) = d' by omega]; exact h0)
            exact hmin₁ (d' - a.len) (by omega) h2
        rcases ih x_mid hx_mid hmid_nz (a.len + d₁) hd_mid hmin_mid with
          ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, hbal⟩
        refine ⟨x₂, d₂, hx₂, hnz₂, hd₂, hmin₂, ?_⟩
        have hlenW := a.length_eq_winding
        push_cast at hbal
        linarith
    -- Now conclude `K u = ⊥`: any nonzero `x ∈ K u` has finite minimal depth `d`, and walking
    -- `d + 1` times around `hW1` yields a `d₂ : ℕ` with `d₂ + L * (d + 1) = d`, impossible!
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hnz
    have hexD : ∃ d : ℕ, arcMap hL TB u d x = 0 := ⟨N * L, hKillsNL u x hx.2⟩
    let d := Nat.find hexD
    have hd0 : arcMap hL TB u d x = 0 := Nat.find_spec hexD
    have hdmin : ∀ d' < d, arcMap hL TB u d' x ≠ 0 := fun d' hlt => Nat.find_min hexD hlt
    have hWbig : ArcWalk arcs u u ((d + 1 : ℕ) : ℤ) := by
      simpa using hW1.zsmul ((d + 1 : ℕ) : ℤ)
    rcases hWalkDepth hWbig x hx hnz d hd0 hdmin with ⟨_, d₂, _, _, _, _, hbal⟩
    have hLpos : (2 : ℤ) ≤ (L : ℤ) := by omega
    push_cast at hbal
    nlinarith
  -- Apply `hDisjCross` in BOTH directions (`T₁, T₂` and `T₂, T₁`)!
  have hD12 : Rinv1 u₀ ⊓ Rnil2 u₀ = ⊥ := hDisjCross T₁ T₂ hArcEq u₀ hWalk₀
  have hD21 : Rinv2 u₀ ⊓ Rnil1 u₀ = ⊥ := hDisjCross T₂ T₁ (fun a ha => (hArcEq a ha).symm) u₀ hWalk₀
  -- Projection `π₂ : Rinv1 u₀ →ₗ[ℝ] Rinv2 u₀` along `Rnil2 u₀` is an ISOMORPHISM!
  let proj2 (i : Fin L) : (Dom i → ℝ) →ₗ[ℝ] Rinv2 i := (Rinv2 i).projectionOnto (Rnil2 i) (hFit2 i)
  let proj1 (i : Fin L) : (Dom i → ℝ) →ₗ[ℝ] Rinv1 i := (Rinv1 i).projectionOnto (Rnil1 i) (hFit1 i)
  have hπ2_inj : Function.Injective ((proj2 u₀).comp (Rinv1 u₀).subtype) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ h0
    have hvNil : v ∈ Rnil2 u₀ := by
      have hdec := (isCompl_proj_add (hFit2 u₀) v).symm
      have h1 : (proj2 u₀ v).val = 0 := congrArg Subtype.val h0
      rw [h1, zero_add] at hdec
      rw [hdec]; exact ((Rnil2 u₀).projectionOnto (Rinv2 u₀) (hFit2 u₀).symm v).2
    have hbot : v ∈ Rinv1 u₀ ⊓ Rnil2 u₀ := ⟨hv, hvNil⟩
    rw [hD12, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hπ1_inj : Function.Injective ((proj1 u₀).comp (Rinv2 u₀).subtype) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ h0
    have hvNil : v ∈ Rnil1 u₀ := by
      have hdec := (isCompl_proj_add (hFit1 u₀) v).symm
      have h1 : (proj1 u₀ v).val = 0 := congrArg Subtype.val h0
      rw [h1, zero_add] at hdec
      rw [hdec]; exact ((Rnil1 u₀).projectionOnto (Rinv1 u₀) (hFit1 u₀).symm v).2
    have hbot : v ∈ Rinv2 u₀ ⊓ Rnil1 u₀ := ⟨hv, hvNil⟩
    rw [hD21, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hRankEq : Module.finrank ℝ (Rinv1 u₀) = Module.finrank ℝ (Rinv2 u₀) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hπ2_inj)
      (LinearMap.finrank_le_finrank_of_injective hπ1_inj)
  let eInv : Rinv1 u₀ ≃ₗ[ℝ] Rinv2 u₀ :=
    LinearEquiv.ofBijective ((proj2 u₀).comp (Rinv1 u₀).subtype)
      ⟨hπ2_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRankEq).mp hπ2_inj⟩
  -- Every observed arc `a ∈ arcs` intertwines `proj2`: `proj2 a.arcEnd (arcMap T₁ x) = arcMap T₂ (proj2 a.start x)`!
  have hProjIntertwine : ∀ a ∈ arcs, ∀ x : Dom a.start → ℝ,
      (proj2 a.arcEnd (arcMap hL T₁ a.start a.len x)).val =
        arcMap hL T₂ a.start a.len (proj2 a.start x).val := by
    intro a ha x
    rw [hArcEq a ha]
    have hF := hFit2 a.start
    have hdec : x = (proj2 a.start x).val +
        ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).val :=
      (isCompl_proj_add hF x).symm
    have hS := hArcStruct T₂ a.start a.len (le_of_lt a.hlen_lt)
    have hR : arcMap hL T₂ a.start a.len (proj2 a.start x).val ∈ Rinv2 a.arcEnd :=
      hS.1 _ (proj2 a.start x).2
    have hK : arcMap hL T₂ a.start a.len ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).val ∈
        Rnil2 a.arcEnd := hS.2.1 _ ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).2
    have h0 : proj2 a.arcEnd (arcMap hL T₂ a.start a.len
        ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).val) = 0 :=
      Submodule.projectionOnto_apply_right (hFit2 a.arcEnd) ⟨_, hK⟩
    have h1 : proj2 a.arcEnd (arcMap hL T₂ a.start a.len (proj2 a.start x).val) = ⟨_, hR⟩ :=
      Submodule.projectionOnto_apply_left (hFit2 a.arcEnd) ⟨_, hR⟩
    have hL : proj2 a.arcEnd (arcMap hL T₂ a.start a.len x) = ⟨_, hR⟩ := by
      have h1' : arcMap hL T₂ a.start a.len x =
          arcMap hL T₂ a.start a.len (proj2 a.start x).val +
          arcMap hL T₂ a.start a.len ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).val := by
        calc arcMap hL T₂ a.start a.len x
            = arcMap hL T₂ a.start a.len
                ((proj2 a.start x).val + ((Rnil2 a.start).projectionOnto (Rinv2 a.start) hF.symm x).val) := by
              rw [← hdec]
          _ = _ := map_add _ _ _
      dsimp only [OpenArc.arcEnd] at hR hK h0 h1 ⊢
      rw [h1', map_add, h0, h1, add_zero]
    rw [hL]
  -- For ANY `T`, define the canonical isomorphism `mkPhi T i : Rinv T 0 ≃ₗ[ℝ] Rinv T i` by `arcMap T 0 i.val`!
  -- Then EVERY open arc `a` from `u` to `v` satisfies:
  -- `arcMap T u a.len ∘ mkPhi T u = mkPhi T v ∘ (monodromy T 0)^{a.arcWinding}`!
  let mkPhi := fun (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (i : Fin L) =>
    let Rinv (j : Fin L) := LinearMap.range ((monodromy hL T j) ^ N)
    let hS := hArcStruct T 0 i.val (le_of_lt i.2)
    have hi0 : (0 : Fin L) + (finNat L i.val) = i := by simp
    let f : Rinv 0 →ₗ[ℝ] Rinv i :=
      { toFun := fun x =>
          ⟨domEquiv (Dom := Dom) hi0 (arcMap hL T 0 i.val x.val), by
            rcases hS.1 x.val x.2 with ⟨z, hz⟩
            exact ⟨domEquiv (Dom := Dom) hi0 z, by
              rw [monodromy_pow_domEquiv hL T hi0 N z, hz]⟩⟩
        map_add' := fun a b => Subtype.ext (by simp)
        map_smul' := fun c a => Subtype.ext (by simp) }
    LinearEquiv.ofBijective f
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ h0
          have h0' := (domEquiv (Dom := Dom) hi0).injective (by simpa [f] using congrArg Subtype.val h0)
          exact Subtype.ext (hS.2.2.1 x hx h0'),
       by intro ⟨y, hy⟩
          have hy' : domEquiv (Dom := Dom) hi0.symm y ∈ Rinv ((0 : Fin L) + (finNat L i.val)) := by
            rcases hy with ⟨z, rfl⟩
            exact ⟨domEquiv (Dom := Dom) hi0.symm z, monodromy_pow_domEquiv hL T hi0.symm N z⟩
          rcases hS.2.2.2 _ hy' with ⟨x, hx, hxy⟩
          refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
          change domEquiv (Dom := Dom) hi0 (arcMap hL T 0 i.val x) = y
          rw [hxy, domEquiv_trans, domEquiv_rfl]⟩
  have hmkPhi_val : ∀ (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (i : Fin L)
      (x : LinearMap.range ((monodromy hL T 0) ^ N)),
      (mkPhi T i x).val = domEquiv (Dom := Dom) (by simp : (0 : Fin L) + finNat L i.val = i)
        (arcMap hL T 0 i.val x.val) := fun _ _ _ => rfl
  have hCanonical : ∀ (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)),
      let Rinv (i : Fin L) := LinearMap.range ((monodromy hL T i) ^ N)
      let M0 : Rinv 0 ≃ₗ[ℝ] Rinv 0 :=
        LinearEquiv.ofBijective ((monodromy hL T 0).restrict (fun v hv => (hMonoBij T 0).1 v hv))
          ⟨by rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; exact Subtype.ext ((hMonoBij T 0).2.1 v hv (congrArg Subtype.val h0)),
           by intro ⟨w, hw⟩; rcases (hMonoBij T 0).2.2 w hw with ⟨v, hv, hvw⟩; exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩
      ∀ (a : OpenArc L) (x : Rinv 0),
        arcMap hL T a.start a.len (mkPhi T a.start x).val =
          (mkPhi T a.arcEnd (if a.arcWinding = 1 then M0 x else x)).val := by
    intro T Rinv M0 a x
    have hW := a.length_eq_winding
    rw [hmkPhi_val T a.start x, hmkPhi_val T a.arcEnd]
    rw [arcMap_domEquiv hL T (by simp : (0 : Fin L) + finNat L a.start.val = a.start) a.len]
    have hadd1 := arcMap_add hL T 0 a.start.val a.len x.val
    have hLHS : domEquiv (Dom := Dom) (congrArg (· + finNat L a.len) (by simp : (0 : Fin L) + finNat L a.start.val = a.start))
        (arcMap hL T ((0 : Fin L) + (finNat L a.start.val)) a.len (arcMap hL T 0 a.start.val x.val)) =
        domEquiv (Dom := Dom) (by simp [OpenArc.arcEnd, finNat_add] : (0 : Fin L) + finNat L (a.start.val + a.len) = a.arcEnd)
          (arcMap hL T 0 (a.start.val + a.len) x.val) := by
      rw [hadd1, domEquiv_trans]
    rw [hLHS]
    by_cases hc : L ≤ a.start.val + a.len
    · -- Winding 1: `a.start.val + a.len = L + a.arcEnd.val`!
      have hW1 : a.arcWinding = 1 := by simp [OpenArc.arcWinding, hc]
      rw [hW1]; simp only [↓reduceIte]
      have hsum : a.start.val + a.len = L + a.arcEnd.val := by
        rw [hW1] at hW; omega
      have h2 := arcMap_congr_len hL T 0 hsum x.val
      rw [h2, arcMap_add hL T 0 L a.arcEnd.val x.val]
      change domEquiv (Dom := Dom) _ (domEquiv (Dom := Dom) _ (domEquiv (Dom := Dom) _ _)) =
        domEquiv (Dom := Dom) _ (arcMap hL T 0 a.arcEnd.val (monodromy hL T 0 x.val))
      unfold monodromy; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [arcMap_domEquiv hL T (by simp : (0 : Fin L) + finNat L L = 0) a.arcEnd.val,
        domEquiv_trans, domEquiv_trans, domEquiv_trans]
    · -- Winding 0: `a.start.val + a.len = a.arcEnd.val`!
      have hW0 : a.arcWinding = 0 := by simp [OpenArc.arcWinding, hc]
      rw [hW0]; simp only [zero_ne_one, ↓reduceIte]
      have hsum : a.start.val + a.len = a.arcEnd.val := by
        rw [hW0] at hW; omega
      have h2 := arcMap_congr_len hL T 0 hsum x.val
      rw [h2, domEquiv_trans]
  -- Define `M0_1, φ1` and `M0_2, φ2` and transport `proj2` through `φ1, φ2`!
  let M0_1 : Rinv1 0 ≃ₗ[ℝ] Rinv1 0 :=
    LinearEquiv.ofBijective ((monodromy hL T₁ 0).restrict (fun v hv => (hMonoBij T₁ 0).1 v hv))
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; exact Subtype.ext ((hMonoBij T₁ 0).2.1 v hv (congrArg Subtype.val h0)),
       by intro ⟨w, hw⟩; rcases (hMonoBij T₁ 0).2.2 w hw with ⟨v, hv, hvw⟩; exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩
  let M0_2 : Rinv2 0 ≃ₗ[ℝ] Rinv2 0 :=
    LinearEquiv.ofBijective ((monodromy hL T₂ 0).restrict (fun v hv => (hMonoBij T₂ 0).1 v hv))
      ⟨by rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; exact Subtype.ext ((hMonoBij T₂ 0).2.1 v hv (congrArg Subtype.val h0)),
       by intro ⟨w, hw⟩; rcases (hMonoBij T₂ 0).2.2 w hw with ⟨v, hv, hvw⟩; exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩
  let φ1 : ∀ i : Fin L, Rinv1 0 ≃ₗ[ℝ] Rinv1 i := mkPhi T₁
  let φ2 : ∀ i : Fin L, Rinv2 0 ≃ₗ[ℝ] Rinv2 i := mkPhi T₂
  let ψ (i : Fin L) : Rinv1 0 →ₗ[ℝ] Rinv2 0 :=
    (φ2 i).symm.toLinearMap.comp ((proj2 i).comp ((Rinv1 i).subtype.comp (φ1 i).toLinearMap))
  have hCan1 := hCanonical T₁
  have hCan2 := hCanonical T₂
  -- Helper: integer power of a `LinearEquiv` `M : V ≃ₗ[ℝ] V` via `Equiv.Perm` (`zpow`)!
  let zpowM {V : Type} [AddCommGroup V] [Module ℝ V] (M : V ≃ₗ[ℝ] V) (w : ℤ) : V ≃ₗ[ℝ] V :=
    (M : V ≃ₗ[ℝ] V) ^ w
  have hStepFwd : ∀ a ∈ arcs, ∀ x : Rinv1 0,
      ψ a.arcEnd (zpowM M0_1 a.arcWinding x) = zpowM M0_2 a.arcWinding (ψ a.start x) := by
    intro a ha x
    have h1 : (φ1 a.arcEnd (zpowM M0_1 a.arcWinding x)).val =
        arcMap hL T₁ a.start a.len (φ1 a.start x).val := by
      have hc := hCan1 a x
      by_cases hle : L ≤ a.start.val + a.len
      · have hW : a.arcWinding = 1 := by simp [OpenArc.arcWinding, hle]
        rw [hW] at hc ⊢
        simpa [zpowM, M0_1, φ1, mkPhi] using hc.symm
      · have hW : a.arcWinding = 0 := by simp [OpenArc.arcWinding, hle]
        rw [hW] at hc ⊢
        simpa [zpowM, M0_1, φ1, mkPhi] using hc.symm
    have h2 : (φ2 a.arcEnd (zpowM M0_2 a.arcWinding (ψ a.start x))).val =
        arcMap hL T₂ a.start a.len (φ2 a.start (ψ a.start x)).val := by
      have hc := hCan2 a (ψ a.start x)
      by_cases hle : L ≤ a.start.val + a.len
      · have hW : a.arcWinding = 1 := by simp [OpenArc.arcWinding, hle]
        rw [hW] at hc ⊢
        simpa [zpowM, M0_2, φ2, mkPhi] using hc.symm
      · have hW : a.arcWinding = 0 := by simp [OpenArc.arcWinding, hle]
        rw [hW] at hc ⊢
        simpa [zpowM, M0_2, φ2, mkPhi] using hc.symm
    apply (φ2 a.arcEnd).injective
    apply Subtype.ext
    rw [h2]
    dsimp only [ψ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
      LinearEquiv.apply_symm_apply]
    rw [h1, hProjIntertwine a ha (φ1 a.start x).val]
  have hWalkConj : ∀ {v₁ v₂ : Fin L} {w : ℤ}, ArcWalk arcs v₁ v₂ w →
      ∀ x : Rinv1 0, ψ v₂ (zpowM M0_1 w x) = zpowM M0_2 w (ψ v₁ x) := by
    intro v₁ v₂ w hW
    induction hW with
    | nil v => intro x; simp [zpowM]
    | @fwd v₁ v_mid v₂ w' a ha hs he _ ih =>
      subst hs; subst he
      intro x
      have hp1 : zpowM M0_1 (a.arcWinding + w') x = zpowM M0_1 w' (zpowM M0_1 a.arcWinding x) := by
        simp [zpowM, zpow_add, add_comm]
      have hp2 : zpowM M0_2 (a.arcWinding + w') (ψ a.start x) =
          zpowM M0_2 w' (zpowM M0_2 a.arcWinding (ψ a.start x)) := by
        simp [zpowM, zpow_add, add_comm]
      rw [hp1, hp2, ih, hStepFwd a ha x]
    | @bwd v₁ v_mid v₂ w' a ha hs he _ ih =>
      subst hs; subst he
      intro x
      have hStepBwd : ∀ y : Rinv1 0,
          ψ a.start (zpowM M0_1 (-a.arcWinding) y) = zpowM M0_2 (-a.arcWinding) (ψ a.arcEnd y) := by
        intro y
        have h := hStepFwd a ha (zpowM M0_1 (-a.arcWinding) y)
        have h1 : zpowM M0_1 a.arcWinding (zpowM M0_1 (-a.arcWinding) y) = y := by
          simp [zpowM]
        rw [h1] at h
        have h2 := congrArg (zpowM M0_2 (-a.arcWinding)) h
        simpa [zpowM] using h2.symm
      have hp1 : zpowM M0_1 (-a.arcWinding + w') x = zpowM M0_1 w' (zpowM M0_1 (-a.arcWinding) x) := by
        simp [zpowM, zpow_add, add_comm]
      have hp2 : zpowM M0_2 (-a.arcWinding + w') (ψ a.arcEnd x) =
          zpowM M0_2 w' (zpowM M0_2 (-a.arcWinding) (ψ a.arcEnd x)) := by
        simp [zpowM, zpow_add, add_comm]
      rw [hp1, hp2, ih, hStepBwd x]
  -- At `u₀`, `ψ u₀ : Rinv1 0 ≃ₗ[ℝ] Rinv2 0` is an isomorphism conjugating `M0_1` to `M0_2`!
  let e0 : Rinv1 0 ≃ₗ[ℝ] Rinv2 0 := (φ1 u₀).trans (eInv.trans (φ2 u₀).symm)
  have hConj0 : ∀ x : Rinv1 0, e0 (M0_1 x) = M0_2 (e0 x) := by
    intro x
    have h := hWalkConj hWalk₀ x
    change (φ2 u₀).symm (proj2 u₀ ((φ1 u₀ (M0_1 x)).val)) = M0_2 ((φ2 u₀).symm (proj2 u₀ ((φ1 u₀ x).val)))
    simpa [ψ, zpowM] using h
  -- Finally, compute BOTH traces via `basisTrace_add_of_isCompl` + `basisTrace_nilpotent_eq_zero` + `basisTrace_conj`!
  have hTrModel : ∀ (T : ∀ e : Fin L, HNTensor Dom (cycleInc L e)) (M0 : LinearMap.range ((monodromy hL T 0) ^ N) ≃ₗ[ℝ] LinearMap.range ((monodromy hL T 0) ^ N)),
      (∀ x, (M0 x).val = monodromy hL T 0 x.val) →
      basisTrace (Pi.basisFun ℝ (Dom u₀)) (monodromy hL T u₀) =
        basisTrace (Module.finBasis ℝ (LinearMap.range ((monodromy hL T 0) ^ N))) M0.toLinearMap := by
    intro T M0 hM0
    -- First conjugate `monodromy T u₀` on `Dom u₀ → ℝ` to `monodromy T 0` via `basisTrace_comp_comm`!
    -- Even simpler: split `Dom u₀ → ℝ = Rinv u₀ ⊕ Rnil u₀`, kill `Rnil u₀` trace (nilpotent!), then conjugate `Rinv u₀ ≃ Rinv 0` via `mkPhi T u₀`!
    have hF := fitting_isCompl (monodromy hL T u₀) (hNge u₀)
    have hUinv : ∀ v ∈ LinearMap.range ((monodromy hL T u₀) ^ N),
        monodromy hL T u₀ v ∈ LinearMap.range ((monodromy hL T u₀) ^ N) := (hMonoBij T u₀).1
    rw [basisTrace_add_of_isCompl (Pi.basisFun ℝ (Dom u₀)) hF (monodromy hL T u₀) hUinv]
    -- Show the `Rnil` summand is nilpotent (`^ N = 0`), hence trace `0`!
    let Rnil := LinearMap.ker ((monodromy hL T u₀) ^ N)
    let Rinv := LinearMap.range ((monodromy hL T u₀) ^ N)
    let πN : (Dom u₀ → ℝ) →ₗ[ℝ] Rnil := Rnil.projectionOnto Rinv hF.symm
    let fN : Rnil →ₗ[ℝ] Rnil := πN.comp ((monodromy hL T u₀).comp Rnil.subtype)
    have hfN_eq : ∀ v : Rnil, (fN v).val = monodromy hL T u₀ v.val := by
      intro v
      have hv : monodromy hL T u₀ v.val ∈ Rnil := by
        rw [LinearMap.mem_ker]
        have : ((monodromy hL T u₀) ^ N) (monodromy hL T u₀ v.val) =
            monodromy hL T u₀ (((monodromy hL T u₀) ^ N) v.val) := by
          rw [← end_pow_succ_apply_right, ← end_pow_succ_apply]
        rw [this, LinearMap.mem_ker.mp v.2, map_zero]
      have h1 : πN (monodromy hL T u₀ v.val) = ⟨_, hv⟩ :=
        Submodule.projectionOnto_apply_left hF.symm ⟨_, hv⟩
      exact congrArg Subtype.val h1
    have hfN_pow : ∀ m : ℕ, ∀ v : Rnil, ((fN ^ m) v).val = ((monodromy hL T u₀) ^ m) v.val := by
      intro m; induction m with
      | zero => intro v; rfl
      | succ m ihm =>
        intro v
        rw [end_pow_succ_apply, end_pow_succ_apply, hfN_eq, ihm]
    have hfN_nil : fN ^ N = 0 := by
      apply LinearMap.ext; intro v
      apply Subtype.ext
      have h1 := hfN_pow N v
      rw [LinearMap.mem_ker.mp v.2] at h1
      exact h1
    rw [basisTrace_nilpotent_eq_zero (Module.finrank ℝ Rnil) rfl fN N hfN_nil, add_zero]
    -- Conjugate `monodromy T u₀|_{Rinv}` to `M0` via `(mkPhi T u₀).symm`!
    apply basisTrace_conj (Module.finBasis ℝ Rinv)
      (Module.finBasis ℝ (LinearMap.range ((monodromy hL T 0) ^ N))) (mkPhi T u₀).symm
    intro y
    apply (mkPhi T u₀).injective
    simp only [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    -- Show `arcMap T 0 u₀.val (monodromy T 0 x) = monodromy T u₀ (arcMap T 0 u₀.val x)`!
    set x := (mkPhi T u₀).symm y
    have hyx : mkPhi T u₀ x = y := (mkPhi T u₀).apply_symm_apply y
    rw [← hyx]
    simp only [LinearEquiv.coe_coe, LinearMap.restrict_apply]
    rw [hmkPhi_val T u₀ (M0 x), hmkPhi_val T u₀ x, hM0 x]
    have hP1 := hArcPow T 1 u₀.val 0 x.val
    simp only [pow_one] at hP1
    rw [hP1]
    have hM1 := monodromy_pow_domEquiv hL T (by simp : (0 : Fin L) + finNat L u₀.val = u₀) 1
      (arcMap hL T 0 u₀.val x.val)
    simpa [pow_one] using hM1
  rw [hTrModel T₁ M0_1 (fun _ => rfl), hTrModel T₂ M0_2 (fun _ => rfl)]
  exact basisTrace_conj (Module.finBasis ℝ (Rinv1 0)) (Module.finBasis ℝ (Rinv2 0)) e0
    M0_1.toLinearMap M0_2.toLinearMap hConj0

/-! ### 1d. Necessity via Pure `{0,1}` Real Permutation Matrices (Zero `ℂ` / `Analysis`!) -/

/-- Permutation-matrix tensor on `C_L`: at site `e`, puts the `{0,1}` permutation matrix of
`perm e : Equiv.Perm α`. -/
def permSiteTensor {L : ℕ} [NeZero L] {α : Type} [DecidableEq α]
    (perm : Fin L → Equiv.Perm α) (e : Fin L) : HNTensor (fun _ : Fin L => α) (cycleInc L e) :=
  fun x =>
    if perm e (x ⟨e, by simp [cycleInc]⟩) = x ⟨e + 1, by simp [cycleInc]⟩ then 1 else 0

/-- Forward composition of `k` site permutations starting at leg `u : Fin L`. -/
def composePerm {L : ℕ} [NeZero L] {α : Type}
    (perm : Fin L → Equiv.Perm α) : Fin L → ℕ → Equiv.Perm α
  | _, 0 => Equiv.refl α
  | u, k + 1 => (composePerm perm u k).trans (perm (u + (finNat L k)))

private lemma eqRecDom_const {L : Type} {α : Type} {a b : L} (h : a = b) (x : α) :
    eqRecDom (fun _ => α) h x = x := by
  subst h; rfl

/-- Evaluating `arcMap` on `permSiteTensor perm` acts as the permutation `composePerm perm u k`! -/
lemma arcMap_permSiteTensor {L : ℕ} [NeZero L] (hL : 2 ≤ L) {α : Type} [Fintype α] [DecidableEq α]
    (perm : Fin L → Equiv.Perm α) (u : Fin L) (k : ℕ) (x₀ y₀ : α) :
    arcMap hL (Dom := fun _ => α) (permSiteTensor perm) u k (Pi.single x₀ 1) y₀ =
      if composePerm perm u k x₀ = y₀ then 1 else 0 := by
  induction k generalizing y₀ with
  | zero =>
    dsimp only [arcMap, composePerm]
    simp only [LinearEquiv.coe_toLinearMap]
    rw [domEquiv_apply, eqRecDom_const]
    simp only [Pi.single_apply, eq_comm, Equiv.refl_apply]
    split_ifs <;> simp_all
  | succ k ih =>
    dsimp only [arcMap, siteMap, composePerm]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.trans_apply]
    rw [domEquiv_apply, eqRecDom_const]
    simp_rw [ih]
    have hsite : ∀ (e : Fin L) (x y : α),
        permSiteTensor perm e (fun l =>
          if h : l.val = e then eqRecDom (fun _ => α) h x
          else eqRecDom (fun _ => α) (by
            have hm : l.val = e ∨ l.val = e + 1 := by simpa [cycleInc] using l.2
            exact hm.resolve_left h) y) =
        if perm e x = y then 1 else 0 := by
      intro e x y
      unfold permSiteTensor
      have hne : e + 1 ≠ e := by
        intro h; have := add_left_cancel (h.trans (add_zero e).symm)
        have hv := congrArg Fin.val this
        have hv1 : (1 : Fin L).val = 1 := by rw [Fin.val_one' L, Nat.mod_eq_of_lt (by omega : 1 < L)]
        rw [hv1, Fin.val_zero] at hv; omega
      simp [hne, eqRecDom_const]
    simp_rw [hsite]
    rw [Finset.sum_eq_single (composePerm perm u k x₀)]
    · simp only [↓reduceIte, mul_one]
      change (if perm (u + finNat L k) (composePerm perm u k x₀) = y₀ then 1 else 0) =
        if perm (u + finNat L k) (composePerm perm u k x₀) = y₀ then 1 else 0
      rfl
    · intro x _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluating `evalFullTN` on `permSiteTensor perm` counts fixed points of `composePerm perm 0 L`! -/
lemma evalFullTN_permSiteTensor {L : ℕ} [NeZero L] (hL : 2 ≤ L) {α : Type} [Fintype α] [DecidableEq α]
    (perm : Fin L → Equiv.Perm α) :
    evalFullTN (cycleInc L) (Dom := fun _ => α) (permSiteTensor perm) ∅ (fun l => nomatch l.2) =
      ((Finset.univ.filter (fun x : α => composePerm perm 0 L x = x)).card : ℝ) := by
  rw [evalFullTN_cycle_eq_basisTrace_monodromy hL (permSiteTensor perm) 0]
  unfold basisTrace monodromy
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hcast : ∀ x : α,
      domEquiv (Dom := fun _ : Fin L => α) (by simp : (0 : Fin L) + finNat L L = 0)
        (arcMap hL (Dom := fun _ => α) (permSiteTensor perm) 0 L (Pi.single x 1)) x =
      arcMap hL (Dom := fun _ => α) (permSiteTensor perm) 0 L (Pi.single x 1) x := by
    intro x; rw [domEquiv_apply]; simp [eqRecDom]
  simp_rw [hcast, arcMap_permSiteTensor hL perm 0 L]
  simp [Finset.sum_boole]

/-- Gauge-transformed cycle permutations: given global monodromy `T : Equiv.Perm α` and vertex
gauges `G : Fin L → Equiv.Perm α`, put `T` on the seam `L - 1 → 0` and conjugate by `G`! -/
def gaugedCyclePerm {L : ℕ} [NeZero L] {α : Type}
    (T : Equiv.Perm α) (G : Fin L → Equiv.Perm α) (e : Fin L) : Equiv.Perm α :=
  (G e).symm.trans ((if e.val = L - 1 then T else Equiv.refl α).trans (G (e + 1)))

lemma composePerm_gaugedCyclePerm_arc {L : ℕ} [NeZero L] (hL : 2 ≤ L) {α : Type}
    (T : Equiv.Perm α) (G : Fin L → Equiv.Perm α) (a : OpenArc L) :
    composePerm (gaugedCyclePerm T G) a.start a.len =
      (G a.start).symm.trans ((if a.arcWinding = 1 then T else Equiv.refl α).trans (G a.arcEnd)) := by
  -- Prove by induction on `k ≤ a.len` that `composePerm u k = (G u)⁻¹ ∘ T^{crossed seam} ∘ G (u + k)`!
  have hGen : ∀ (k : ℕ), k < L →
      composePerm (gaugedCyclePerm T G) a.start k =
        (G a.start).symm.trans
          ((if L ≤ a.start.val + k then T else Equiv.refl α).trans (G (a.start + (finNat L k)))) := by
    intro k; induction k with
    | zero =>
      intro _
      have hlt : ¬ (L ≤ a.start.val) := by have := a.start.2; omega
      ext x; simp [composePerm, hlt]
    | succ k ih =>
      intro hkL
      have hprev := ih (by omega)
      dsimp only [composePerm]
      rw [hprev]
      unfold gaugedCyclePerm
      have hval : (a.start + (finNat L k)).val = (a.start.val + k) % L := by
        simp [Fin.val_add, finNat_val, Nat.mod_eq_of_lt (by omega : k < L)]
      have hseam : (a.start + (finNat L k)).val = L - 1 ↔ a.start.val + k = L - 1 := by
        rw [hval]
        have hs := a.start.2
        constructor
        · intro h
          by_cases hc : a.start.val + k < L
          · rw [Nat.mod_eq_of_lt hc] at h; exact h
          · have hsub : (a.start.val + k) % L = a.start.val + k - L := by
              have : a.start.val + k - L < L := by omega
              rw [← Nat.mod_eq_of_lt this]
              conv_lhs => rw [show a.start.val + k = (a.start.val + k - L) + L by omega]
              exact Nat.add_mod_right _ _
            rw [hsub] at h; omega
        · intro h; rw [h, Nat.mod_eq_of_lt (by omega)]
      have hnext : a.start + (finNat L k) + 1 = a.start + (finNat L (k + 1)) := by
        rw [finNat_add, finNat_one, add_assoc]
      ext x
      simp only [Equiv.trans_apply, hnext]
      by_cases hc1 : L ≤ a.start.val + k
      · have hc2 : L ≤ a.start.val + (k + 1) := by omega
        have hns : ¬ (a.start + (finNat L k)).val = L - 1 := by rw [hseam]; omega
        simp [hc1, hc2, hns]
      · by_cases hsm : a.start.val + k = L - 1
        · have hc2 : L ≤ a.start.val + (k + 1) := by omega
          have hs' : (a.start + (finNat L k)).val = L - 1 := hseam.mpr hsm
          simp [hc1, hc2, hs']
        · have hc2 : ¬ (L ≤ a.start.val + (k + 1)) := by omega
          have hns : ¬ (a.start + (finNat L k)).val = L - 1 := by rw [hseam]; exact hsm
          simp [hc1, hc2, hns]
  have h := hGen a.len a.hlen_lt
  by_cases hc : L ≤ a.start.val + a.len
  · simp [OpenArc.arcWinding, OpenArc.arcEnd, hc, h]
  · simp [OpenArc.arcWinding, OpenArc.arcEnd, hc, h]

lemma composePerm_gaugedCyclePerm_full {L : ℕ} [NeZero L] (hL : 2 ≤ L) {α : Type}
    (T : Equiv.Perm α) (G : Fin L → Equiv.Perm α) :
    composePerm (gaugedCyclePerm T G) 0 L = (G 0).symm.trans (T.trans (G 0)) := by
  have hGen : ∀ (k : ℕ), k ≤ L →
      composePerm (gaugedCyclePerm T G) 0 k =
        (G 0).symm.trans ((if k = L then T else Equiv.refl α).trans (G (finNat L k))) := by
    intro k; induction k with
    | zero => intro _; ext x; simp [composePerm, show (0 : ℕ) ≠ L by omega]
    | succ k ih =>
      intro hkL
      have hprev := ih (by omega)
      dsimp only [composePerm]
      rw [hprev]
      unfold gaugedCyclePerm
      have hneL : k ≠ L := by omega
      have hval : ((0 : Fin L) + (finNat L k)).val = k := by
        simp [finNat_val, Nat.mod_eq_of_lt (by omega : k < L)]
      have hadd : (0 : Fin L) + (finNat L k) + 1 = (finNat L (k + 1)) := by
        rw [zero_add, finNat_add, finNat_one]
      ext x
      simp only [Equiv.trans_apply, hneL, ↓reduceIte, Equiv.refl_apply, hval, hadd]
      by_cases hsm : k = L - 1
      · have hk1 : L - 1 + 1 = L := by omega
        simp [hsm, hk1]
      · have hk1 : k + 1 ≠ L := by omega
        simp [hsm, hk1]
  simpa [finNat_self] using hGen L le_rfl

/-- **HEADLINE THEOREM 1B (`cycle_openArc_not_entails_of_noUnitWinding`):**
On `C_L` (`L ≥ 2`), if NO connected component of the open-arc premise graph has a winding-1 closed
walk (`¬ HasUnitWindingComp arcs`), then `¬ HyperTNEntails (cycleInc L) (openArcPremSet arcs)` —
witnessed by explicit `{0,1}` real permutation matrices! -/
theorem cycle_openArc_not_entails_of_noUnitWinding {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (arcs : Finset (OpenArc L)) (hNo : ¬ HasUnitWindingComp arcs) :
    ¬ HyperTNEntails (cycleInc L) (openArcPremSet arcs) := by
  classical
  -- Step 1: For each leg `u : Fin L`, find the canonical winding generator `mGen u : ℕ`
  -- (`0` if every closed walk at `u` has winding `0`, else the least positive closed-walk winding `≥ 2`)!
  let hasPosW (u : Fin L) : Prop := ∃ m : ℕ, 0 < m ∧ ArcWalk arcs u u (m : ℤ)
  let mGen (u : Fin L) : ℕ := if h : hasPosW u then Nat.find h else 0
  have hmGen_ne1 : ∀ u, mGen u ≠ 1 := by
    intro u; dsimp only [mGen]; split_ifs with h
    · intro h1
      have hspec := Nat.find_spec h
      rw [h1] at hspec
      exact hNo ⟨u, by simpa using hspec.2⟩
    · omega
  have hmGen_dvd : ∀ u (w : ℤ), ArcWalk arcs u u w → (mGen u : ℤ) ∣ w := by
    intro u w hw
    dsimp only [mGen]; split_ifs with h
    · set m := Nat.find h
      have hm_pos : 0 < m := (Nat.find_spec h).1
      have hm_walk : ArcWalk arcs u u (m : ℤ) := (Nat.find_spec h).2
      have hrem : ArcWalk arcs u u (w % (m : ℤ)) := by
        have hq := hm_walk.zsmul (-(w / (m : ℤ)))
        have hcomb := ArcWalk.trans hw hq
        convert hcomb using 1
        have := Int.mul_ediv_add_emod w (m : ℤ)
        linarith
      have hr0 : w % (m : ℤ) = 0 := by
        by_contra hne
        have hge : 0 ≤ w % (m : ℤ) := Int.emod_nonneg w (by omega)
        have hlt : w % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos w (by omega)
        let r : ℕ := (w % (m : ℤ)).toNat
        have hr_eq : (r : ℤ) = w % (m : ℤ) := Int.toNat_of_nonneg hge
        have hr_pos : 0 < r := by omega
        have hr_lt : r < m := by omega
        exact Nat.find_min h hr_lt ⟨hr_pos, hr_eq.symm ▸ hrem⟩
      exact Int.dvd_of_emod_eq_zero hr0
    · -- No positive closed walk → EVERY closed walk has winding `0`!
      have hw0 : w = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq : ((-w).toNat : ℤ) = -w := Int.toNat_of_nonneg (by omega)
          exact h ⟨(-w).toNat, by omega, heq.symm ▸ hw.symm⟩
        · have heq : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by omega)
          exact h ⟨w.toNat, by omega, heq.symm ▸ hw⟩
      rw [hw0]; exact dvd_zero _
  -- Step 2: Partition `Fin L` into connected components via `CanReach u v := ∃ w, ArcWalk arcs u v w`!
  let CanReach (u v : Fin L) : Prop := ∃ w : ℤ, ArcWalk arcs u v w
  have hRefl : ∀ u, CanReach u u := fun u => ⟨0, ArcWalk.nil u⟩
  have hSymm : ∀ {u v}, CanReach u v → CanReach v u := fun ⟨w, h⟩ => ⟨-w, h.symm⟩
  have hTrans : ∀ {u v x}, CanReach u v → CanReach v x → CanReach u x :=
    fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, h₁.trans h₂⟩
  -- Pick canonical representative `rep u : Fin L` = minimum vertex reachable from `u`,
  -- and a canonical potential `φ u : ℤ` = winding of a chosen walk from `rep u` to `u`!
  let compSet (u : Fin L) : Finset (Fin L) := Finset.univ.filter (fun v => CanReach u v)
  have hCompNE : ∀ u, (compSet u).Nonempty := fun u => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hRefl u⟩⟩
  let rep (u : Fin L) : Fin L := (compSet u).min' (hCompNE u)
  have hRepEq : ∀ {u v}, CanReach u v → rep u = rep v := by
    intro u v huv
    have hset : compSet u = compSet v := by
      ext x; simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hTrans (hSymm huv) h, fun h => hTrans huv h⟩
    simp [rep, hset]
  have hRepReach : ∀ u, CanReach (rep u) u := fun u =>
    hSymm (Finset.mem_filter.mp (Finset.min'_mem (compSet u) (hCompNE u))).2
  let φ (u : Fin L) : ℤ := Classical.choose (hRepReach u)
  have hφ_walk : ∀ u, ArcWalk arcs (rep u) u (φ u) := fun u => Classical.choose_spec (hRepReach u)
  -- For every premise edge `a ∈ arcs`, `rep a.start = rep a.arcEnd`, AND `mGen (rep a.start) ∣ φ a.start + a.arcWinding - φ a.arcEnd`!
  have hEdgeDvd : ∀ a ∈ arcs, rep a.start = rep a.arcEnd ∧
      (mGen (rep a.start) : ℤ) ∣ (φ a.start + a.arcWinding - φ a.arcEnd) := by
    intro a ha
    have hReach : CanReach a.start a.arcEnd := ⟨a.arcWinding, by simpa using ArcWalk.fwd a ha rfl rfl (ArcWalk.nil _)⟩
    have hreq := hRepEq hReach
    refine ⟨hreq, hmGen_dvd (rep a.start) _ ?_⟩
    have h1 := hφ_walk a.start
    have h2 : ArcWalk arcs a.start a.arcEnd a.arcWinding := by simpa using ArcWalk.fwd a ha rfl rfl (ArcWalk.nil _)
    have h3 : ArcWalk arcs a.arcEnd (rep a.start) (-φ a.arcEnd) := hreq ▸ (hφ_walk a.arcEnd).symm
    have htot := (h1.trans h2).trans h3
    convert htot using 1; ring
  -- Step 3: Collect active moduli `ModComps := {r ∈ Finset.univ | ∃ u, rep u = r ∧ 2 ≤ mGen r}`!
  let activeReps : Finset (Fin L) := Finset.univ.filter (fun r => 2 ≤ mGen r)
  by_cases hActEmpty : activeReps = ∅
  · -- ALL components have `mGen = 0`! Dimension-1 counterexample (`T₁ = 1`, `T₂ = 0`)!
    -- Actually `0` is not a permutation, so put `T₁ = 1` vs `T₂ = 2` directly on `Dom _ = Unit`!
    intro hEnt
    have hAll0 : ∀ a ∈ arcs, φ a.start + a.arcWinding = φ a.arcEnd := by
      intro a ha
      have hne2 : ¬ (2 ≤ mGen (rep a.start)) := by
        intro h2
        have : rep a.start ∈ activeReps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        rw [hActEmpty] at this; exact Finset.notMem_empty _ this
      have hm0 : mGen (rep a.start) = 0 := by have := hmGen_ne1 (rep a.start); omega
      have hdvd := (hEdgeDvd a ha).2
      rw [hm0, Nat.cast_zero, zero_dvd_iff] at hdvd
      linarith
    -- On `Dom _ = Unit`, put `T₁ e () = 1` everywhere, and `T₂ e () = (2 : ℝ) ^ (φ (e+1) - φ e + seam e)`?
    -- Even simpler: put `G_u = 2 ^ (-φ u)` and `T₂ = 2` on seam `L - 1`!
    let T₁ : ∀ e : Fin L, HNTensor (fun _ : Fin L => Unit) (cycleInc L e) := fun _ _ => 1
    let gVal (u : Fin L) : ℝ := (2 : ℝ) ^ (-φ u)
    let T₂ : ∀ e : Fin L, HNTensor (fun _ : Fin L => Unit) (cycleInc L e) := fun e _ =>
      (gVal e)⁻¹ * (if e.val = L - 1 then (2 : ℝ) else 1) * gVal (e + 1)
    have hEvalDim1 : ∀ (T : ∀ e : Fin L, HNTensor (fun _ : Fin L => Unit) (cycleInc L e))
        (A O : Finset (Fin L)) (x : LegAssign (fun _ : Fin L => Unit) O),
        evalSubTN (cycleInc L) T A O x = ∏ e ∈ A, T e (fun _ => ()) := by
      intro T A O x; unfold evalSubTN
      let w₀ : LegAssign (fun _ : Fin L => Unit) (A.biUnion (cycleInc L) \ O) := fun _ => ()
      rw [Finset.sum_eq_single w₀]
      · rw [← Finset.prod_coe_sort A]
      · intro w _ hne; exact absurd (funext (fun _ => rfl)) hne
      · intro h; exact absurd (Finset.mem_univ w₀) h
    have hProdT2 : ∀ (u : Fin L) (k : ℕ), k ≤ L →
        (∏ t ∈ Finset.range k, T₂ (u + (finNat L t)) (fun _ => ())) =
        (gVal u)⁻¹ * (if L ≤ u.val + k then (2 : ℝ) else 1) * gVal (u + (finNat L k)) := by
      intro u k; induction k with
      | zero =>
        intro _; have hlt : ¬ (L ≤ u.val + 0) := by have := u.2; omega
        simp [gVal, zpow_ne_zero]
      | succ k ih =>
        intro hkL
        rw [Finset.prod_range_succ, ih (by omega)]
        dsimp only [T₂]
        have hadd : u + (finNat L k) + 1 = u + (finNat L (k + 1)) := by rw [finNat_add, finNat_one, add_assoc]
        rw [hadd]
        have hgne : gVal (u + (finNat L k)) ≠ 0 := zpow_ne_zero _ (by norm_num)
        have hval : (u + (finNat L k)).val = (u.val + k) % L := by
          simp [Fin.val_add, finNat_val, Nat.mod_eq_of_lt (by omega : k < L)]
        have hseam : (u + (finNat L k)).val = L - 1 ↔ u.val + k = L - 1 := by
          rw [hval]; have hs := u.2
          constructor
          · intro h
            by_cases hc : u.val + k < L
            · rw [Nat.mod_eq_of_lt hc] at h; exact h
            · have hsub : (u.val + k) % L = u.val + k - L := by
                have : u.val + k - L < L := by omega
                rw [← Nat.mod_eq_of_lt this]
                conv_lhs => rw [show u.val + k = (u.val + k - L) + L by omega]
                exact Nat.add_mod_right _ _
              rw [hsub] at h; omega
          · intro h; rw [h, Nat.mod_eq_of_lt (by omega)]
        by_cases hc1 : L ≤ u.val + k
        · have hc2 : L ≤ u.val + (k + 1) := by omega
          have hns : ¬ (u + (finNat L k)).val = L - 1 := by rw [hseam]; omega
          simp only [hc1, hc2, hns, ↓reduceIte]; field_simp [hgne]
        · by_cases hsm : u.val + k = L - 1
          · have hc2 : L ≤ u.val + (k + 1) := by omega
            have hs' : (u + (finNat L k)).val = L - 1 := hseam.mpr hsm
            simp only [hc1, hc2, hs', ↓reduceIte]; field_simp [hgne]
          · have hc2 : ¬ (L ≤ u.val + (k + 1)) := by omega
            have hns : ¬ (u + (finNat L k)).val = L - 1 := by rw [hseam]; exact hsm
            simp only [hc1, hc2, hns, ↓reduceIte]; field_simp [hgne]
    have hPremEq : ∀ p ∈ openArcPremSet arcs, evalSubTN (cycleInc L) T₁ p.1 p.2 = evalSubTN (cycleInc L) T₂ p.1 p.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      funext x
      rw [hEvalDim1 T₁, hEvalDim1 T₂]
      have hInj : ∀ t₁ ∈ Finset.range a.len, ∀ t₂ ∈ Finset.range a.len,
          a.start + (finNat L t₁) = a.start + (finNat L t₂) → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ heq
        have hv := congrArg Fin.val (add_left_cancel heq)
        simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans (Finset.mem_range.mp ht₁) a.hlen_lt),
          Nat.mod_eq_of_lt (lt_trans (Finset.mem_range.mp ht₂) a.hlen_lt)] at hv
        exact hv
      rw [OpenArc.arcFactors, Finset.prod_image hInj, Finset.prod_image hInj]
      rw [hProdT2 a.start a.len (le_of_lt a.hlen_lt)]
      have h1 : (∏ t ∈ Finset.range a.len, T₁ (a.start + (finNat L t)) (fun _ => ())) = 1 :=
        Finset.prod_eq_one (fun _ _ => rfl)
      rw [h1]
      have hbal := hAll0 a ha
      dsimp only [gVal, OpenArc.arcWinding, OpenArc.arcEnd] at hbal ⊢
      split_ifs at hbal ⊢ with hc
      · have hne : (2 : ℝ) ≠ 0 := by norm_num
        rw [← zpow_neg, neg_neg, show (2 : ℝ) ^ φ a.start * 2 = (2 : ℝ) ^ (φ a.start + 1) by
            rw [zpow_add_one₀ hne], ← zpow_add₀ hne]
        have hexp : φ a.start + 1 + -φ (a.start + finNat L a.len) = 0 := by linarith
        rw [hexp, zpow_zero]
      · have hne : (2 : ℝ) ≠ 0 := by norm_num
        rw [mul_one, ← zpow_neg, neg_neg, ← zpow_add₀ hne]
        have hexp : φ a.start + -φ (a.start + finNat L a.len) = 0 := by linarith
        rw [hexp, zpow_zero]
    have hFull := congrFun (hEnt (fun _ => Unit) T₁ T₂ hPremEq) (fun l => nomatch l.2)
    unfold evalFullTN at hFull
    rw [hEvalDim1 T₁, hEvalDim1 T₂] at hFull
    have hU : (Finset.univ : Finset (Fin L)) = (Finset.range L).image (fun t => (0 : Fin L) + (finNat L t)) := by
      ext e; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, zero_add, true_iff]
      exact ⟨e.val, e.2, by ext; simp⟩
    have hInjU : ∀ t₁ ∈ Finset.range L, ∀ t₂ ∈ Finset.range L,
        (0 : Fin L) + (finNat L t₁) = (0 : Fin L) + (finNat L t₂) → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hv := congrArg Fin.val (add_left_cancel heq)
      simp only [finNat_val, Nat.mod_eq_of_lt (Finset.mem_range.mp ht₁),
        Nat.mod_eq_of_lt (Finset.mem_range.mp ht₂)] at hv
      exact hv
    rw [hU, Finset.prod_image hInjU, Finset.prod_image hInjU, hProdT2 0 L le_rfl] at hFull
    have h1 : (∏ t ∈ Finset.range L, T₁ (0 + (finNat L t)) (fun _ => ())) = 1 :=
      Finset.prod_eq_one (fun _ _ => rfl)
    rw [h1] at hFull
    simp only [Fin.val_zero, zero_add, le_refl, ↓reduceIte, finNat_self] at hFull
    have hgne : gVal 0 ≠ 0 := zpow_ne_zero _ (by norm_num)
    have h2 : (gVal 0)⁻¹ * 2 * gVal 0 = 2 := by field_simp [hgne]
    rw [h2] at hFull
    norm_num at hFull
  · -- At least one active component (`activeReps.Nonempty`)!
    -- Build our pure `{0,1}` REAL PERMUTATION-MATRIX TWIN on `α := {b : activeReps → Bool // parity b = false} × (∀ r : activeReps, Fin (mGen r))`!
    intro hEnt
    have hNE : activeReps.Nonempty := Finset.nonempty_iff_ne_empty.mpr hActEmpty
    let r₀ : activeReps := ⟨hNE.choose, hNE.choose_spec⟩
    have hmPos : ∀ r : activeReps, 0 < mGen r.val := fun r =>
      lt_of_lt_of_le (by omega) (Finset.mem_filter.mp r.2).2
    have : ∀ r : activeReps, NeZero (mGen r.val) := fun r => ⟨Nat.ne_of_gt (hmPos r)⟩
    let parity (b : activeReps → Bool) : Bool :=
      (Finset.univ.filter (fun r : activeReps => b r = true)).card % 2 == 1
    let EvenBits := {b : activeReps → Bool // parity b = false}
    let OddBits := {b : activeReps → Bool // parity b = true}
    let flipAt (r : activeReps) (b : activeReps → Bool) : activeReps → Bool :=
      Function.update b r (!b r)
    have hFlipInv : ∀ r b, flipAt r (flipAt r b) = b := by
      intro r b; funext s; unfold flipAt
      by_cases hs : s = r
      · subst hs; simp
      · simp [hs]
    have hFlipParity : ∀ r b, parity (flipAt r b) = !parity b := by
      intro r b
      unfold parity
      by_cases hb : b r = true
      · have hfilt : Finset.univ.filter (fun s : activeReps => flipAt r b s = true) =
            (Finset.univ.filter (fun s : activeReps => b s = true)).erase r := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipAt]
          by_cases hs : s = r
          · subst hs; simp [hb]
          · simp [hs]
        have hmem : r ∈ Finset.univ.filter (fun s : activeReps => b s = true) := by simp [hb]
        have hcard := Finset.card_erase_of_mem hmem
        have hpos : 1 ≤ (Finset.univ.filter (fun s : activeReps => b s = true)).card :=
          Finset.one_le_card.mpr ⟨r, hmem⟩
        rw [hfilt, hcard]
        set c := (Finset.univ.filter (fun s : activeReps => b s = true)).card
        rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
        · have hsub : (c - 1) % 2 = 1 := by omega
          simp [h0, hsub]
        · have hsub : (c - 1) % 2 = 0 := by omega
          simp [h1, hsub]
      · have hbf : b r = false := Bool.eq_false_iff.mpr hb
        have hfilt : Finset.univ.filter (fun s : activeReps => flipAt r b s = true) =
            insert r (Finset.univ.filter (fun s : activeReps => b s = true)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipAt]
          by_cases hs : s = r
          · subst hs; simp [hbf]
          · simp [hs]
        have hnmem : r ∉ Finset.univ.filter (fun s : activeReps => b s = true) := by simp [hbf]
        rw [hfilt, Finset.card_insert_of_notMem hnmem]
        set c := (Finset.univ.filter (fun s : activeReps => b s = true)).card
        rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
        · have hadd : (c + 1) % 2 = 1 := by omega
          simp [h0, hadd]
        · have hadd : (c + 1) % 2 = 0 := by omega
          simp [h1, hadd]
    -- Canonical bijection `eBit : EvenBits ≃ OddBits` via `flipAt r₀`, and block-swap `σ r : EvenBits ≃ EvenBits` via `flipAt r ∘ flipAt r₀`!
    let flipEven (r : activeReps) : EvenBits ≃ EvenBits :=
      { toFun := fun b => ⟨flipAt r (flipAt r₀ b.val), by rw [hFlipParity, hFlipParity, b.2]; rfl⟩
        invFun := fun b => ⟨flipAt r₀ (flipAt r b.val), by rw [hFlipParity, hFlipParity, b.2]; rfl⟩
        left_inv := fun b => Subtype.ext (by dsimp only; rw [hFlipInv, hFlipInv])
        right_inv := fun b => Subtype.ext (by dsimp only; rw [hFlipInv, hFlipInv]) }
    -- State space `α := EvenBits × (∀ r : activeReps, Fin (mGen r.val))`!
    let α := EvenBits × (∀ r : activeReps, Fin (mGen r.val))
    -- Global monodromies `P₁` (on `EvenBits`) and `P₂` (on `OddBits`, transported via `flipAt r₀` to `EvenBits`)!
    let shiftOf (b : activeReps → Bool) : Equiv.Perm (∀ r : activeReps, Fin (mGen r.val)) :=
      { toFun := fun c r => if b r then c r + 1 else c r
        invFun := fun c r => if b r then c r - 1 else c r
        left_inv := fun c => by funext r; dsimp only; split_ifs <;> simp
        right_inv := fun c => by funext r; dsimp only; split_ifs <;> simp }
    let P₁ : Equiv.Perm α :=
      { toFun := fun p => (p.1, shiftOf p.1.val p.2)
        invFun := fun p => (p.1, (shiftOf p.1.val).symm p.2)
        left_inv := fun ⟨b, c⟩ => Prod.ext rfl ((shiftOf b.val).symm_apply_apply c)
        right_inv := fun ⟨b, c⟩ => Prod.ext rfl ((shiftOf b.val).apply_symm_apply c) }
    let P₂ : Equiv.Perm α :=
      { toFun := fun p => (p.1, shiftOf (flipAt r₀ p.1.val) p.2)
        invFun := fun p => (p.1, (shiftOf (flipAt r₀ p.1.val)).symm p.2)
        left_inv := fun ⟨b, c⟩ => Prod.ext rfl ((shiftOf (flipAt r₀ b.val)).symm_apply_apply c)
        right_inv := fun ⟨b, c⟩ => Prod.ext rfl ((shiftOf (flipAt r₀ b.val)).apply_symm_apply c) }
    -- Key property 1: for EVERY active component `r : activeReps` and EVERY `k : ℤ`,
    -- `σ_r⁻¹ ∘ P₂^(k * mGen r) ∘ σ_r = P₁^(k * mGen r)`!
    let σ (r : activeReps) : Equiv.Perm α :=
      { toFun := fun p => (flipEven r p.1, p.2)
        invFun := fun p => ((flipEven r).symm p.1, p.2)
        left_inv := fun ⟨b, c⟩ => Prod.ext ((flipEven r).symm_apply_apply b) rfl
        right_inv := fun ⟨b, c⟩ => Prod.ext ((flipEven r).apply_symm_apply b) rfl }
    have hZpowShift : ∀ (b : activeReps → Bool) (z : ℤ) (c : ∀ r : activeReps, Fin (mGen r.val)) (r : activeReps),
        ((shiftOf b) ^ z) c r = if b r then c r + finInt (mGen r.val) z else c r := by
      intro b z c r
      have hNat : ∀ (n : ℕ) (c' : ∀ r : activeReps, Fin (mGen r.val)) (r' : activeReps),
          ((shiftOf b) ^ n) c' r' = if b r' then c' r' + finNat (mGen r'.val) n else c' r' := by
        intro n; induction n with
        | zero => intro c' r'; simp
        | succ n ih =>
          intro c' r'
          rw [pow_succ', Equiv.Perm.mul_apply]
          dsimp only [shiftOf, Equiv.coe_fn_mk]
          rw [ih]
          by_cases hb : b r' = true
          · simp only [hb, ↓reduceIte, finNat_add, finNat_one, add_assoc]
          · simp [hb]
      rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · simpa [finInt_natCast] using hNat n c r
      · rw [zpow_neg, zpow_natCast]
        have hinv : ((shiftOf b ^ n)⁻¹) c r = if b r then c r - finNat (mGen r.val) n else c r := by
          let d : ∀ s : activeReps, Fin (mGen s.val) :=
            fun s => if b s then c s - finNat (mGen s.val) n else c s
          have hd : (shiftOf b ^ n) d = c := by
            funext s; rw [hNat n d s]; dsimp only [d]; split_ifs <;> simp
          exact congrFun (Equiv.Perm.inv_eq_iff_eq.mpr hd.symm) r
        rw [hinv, finInt_neg_natCast]; split_ifs <;> simp [sub_eq_add_neg]
    have hP1Pow : ∀ (z : ℤ) (p : α), (P₁ ^ z) p = (p.1, ((shiftOf p.1.val) ^ z) p.2) := by
      have hNat : ∀ (n : ℕ) (q : α), (P₁ ^ n) q = (q.1, ((shiftOf q.1.val) ^ n) q.2) := by
        intro n; induction n with
        | zero => intro q; rfl
        | succ n ih =>
          intro q
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          dsimp only [P₁, Equiv.coe_fn_mk]
          congr 1; rw [pow_succ', Equiv.Perm.mul_apply]
      intro z p
      rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · exact hNat n p
      · rw [zpow_neg, zpow_natCast]
        apply (Equiv.Perm.inv_eq_iff_eq).mpr
        rw [hNat n]
        ext <;> simp
    have hP2Pow : ∀ (z : ℤ) (p : α), (P₂ ^ z) p = (p.1, ((shiftOf (flipAt r₀ p.1.val)) ^ z) p.2) := by
      have hNat : ∀ (n : ℕ) (q : α), (P₂ ^ n) q = (q.1, ((shiftOf (flipAt r₀ q.1.val)) ^ n) q.2) := by
        intro n; induction n with
        | zero => intro q; rfl
        | succ n ih =>
          intro q
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          dsimp only [P₂, Equiv.coe_fn_mk]
          congr 1; rw [pow_succ', Equiv.Perm.mul_apply]
      intro z p
      rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · exact hNat n p
      · rw [zpow_neg, zpow_natCast]
        apply (Equiv.Perm.inv_eq_iff_eq).mpr
        rw [hNat n]
        ext <;> simp
    have hConjPow : ∀ (r : activeReps) (z : ℤ), (mGen r.val : ℤ) ∣ z →
        (σ r).symm.trans ((P₂ ^ z).trans (σ r)) = P₁ ^ z := by
      intro r z ⟨k, hk⟩
      subst hk
      ext ⟨b, c⟩
      · simp [σ, hP2Pow, hP1Pow]
      · rename_i s
        simp only [Equiv.trans_apply, σ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          hP2Pow, hP1Pow, hZpowShift]
        -- Compare `flipAt r₀ ((flipEven r).symm b).val s` vs `b.val s`!
        -- `((flipEven r).symm b).val = flipAt r₀ (flipAt r b.val)`, so `flipAt r₀` cancels `flipAt r₀`, leaving `flipAt r b.val`!
        have hbit : flipAt r₀ ((flipEven r).symm b).val = flipAt r b.val := by
          dsimp only [flipEven]; exact hFlipInv r₀ (flipAt r b.val)
        rw [hbit]
        by_cases hsr : s = r
        · subst hsr
          simp [finInt_self_mul]
        · have hsame : flipAt r b.val s = b.val s := by simp [flipAt, hsr]
          rw [hsame]
    -- Define leg gauges `G₁ u := P₁ ^ (-φ u)` and `G₂ u := P₂ ^ (-φ u) ∘ σ(rep u)` (if `rep u ∈ activeReps`, else `P₂ ^ (-φ u)`)!
    let σOf (r : Fin L) : Equiv.Perm α :=
      if h : r ∈ activeReps then σ ⟨r, h⟩ else Equiv.refl α
    let G₁ (u : Fin L) : Equiv.Perm α := P₁ ^ (-φ u)
    let G₂ (u : Fin L) : Equiv.Perm α := (P₂ ^ (-φ u)).trans (σOf (rep u))
    let T₁ := permSiteTensor (gaugedCyclePerm P₁ G₁)
    let T₂ := permSiteTensor (gaugedCyclePerm P₂ G₂)
    -- Verify ALL open-arc premises agree!
    have hPremEq : ∀ p ∈ openArcPremSet arcs, evalSubTN (cycleInc L) T₁ p.1 p.2 = evalSubTN (cycleInc L) T₂ p.1 p.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      have hEdge := hEdgeDvd a ha
      -- Show the two arc permutations are IDENTICAL!
      have hPermEq : composePerm (gaugedCyclePerm P₁ G₁) a.start a.len =
          composePerm (gaugedCyclePerm P₂ G₂) a.start a.len := by
        rw [composePerm_gaugedCyclePerm_arc hL P₁ G₁ a, composePerm_gaugedCyclePerm_arc hL P₂ G₂ a]
        have hPowEq : ∀ (P : Equiv.Perm α), (if a.arcWinding = 1 then P else Equiv.refl α) = P ^ a.arcWinding := by
          intro P; by_cases hc : L ≤ a.start.val + a.len <;> simp [OpenArc.arcWinding, hc, Equiv.Perm.one_def]
        rw [hPowEq P₁, hPowEq P₂]
        have h1 : (G₁ a.start).symm.trans ((P₁ ^ a.arcWinding).trans (G₁ a.arcEnd)) =
            P₁ ^ (φ a.start + a.arcWinding - φ a.arcEnd) := by
          apply Equiv.ext; intro x
          have : (G₁ a.start).symm = P₁ ^ (φ a.start) := by
            dsimp only [G₁]; rw [← Equiv.Perm.inv_def, ← zpow_neg, neg_neg]
          rw [this]
          simp only [Equiv.trans_apply, G₁]
          have hmul : ∀ (A B : Equiv.Perm α) (y : α), A (B y) = (A * B) y := fun _ _ _ => rfl
          rw [hmul, hmul, ← zpow_add, ← zpow_add]
          congr 2; ring
        have h2 : (G₂ a.start).symm.trans ((P₂ ^ a.arcWinding).trans (G₂ a.arcEnd)) =
            (σOf (rep a.start)).symm.trans ((P₂ ^ (φ a.start + a.arcWinding - φ a.arcEnd)).trans (σOf (rep a.start))) := by
          dsimp only [G₂]
          rw [← hEdge.1]
          apply Equiv.ext; intro x
          simp only [Equiv.trans_apply, Equiv.symm_trans_apply]
          have hinv : (P₂ ^ (-φ a.start)).symm = P₂ ^ (φ a.start) := by
            rw [← Equiv.Perm.inv_def, ← zpow_neg, neg_neg]
          rw [hinv]
          congr 1
          have hmul : ∀ (A B : Equiv.Perm α) (y : α), A (B y) = (A * B) y := fun _ _ _ => rfl
          rw [hmul, hmul, ← zpow_add, ← zpow_add]
          congr 2; ring
        rw [h1, h2]
        by_cases hact : rep a.start ∈ activeReps
        · simp only [σOf, hact, ↓reduceDIte]
          exact (hConjPow ⟨rep a.start, hact⟩ _ hEdge.2).symm
        · have hm0 : mGen (rep a.start) = 0 := by
            have hne1 := hmGen_ne1 (rep a.start)
            have hne2 : ¬ (2 ≤ mGen (rep a.start)) := fun h2 =>
              hact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
            omega
          have hz0 : φ a.start + a.arcWinding - φ a.arcEnd = 0 := by
            have := hEdge.2; rw [hm0, Nat.cast_zero, zero_dvd_iff] at this; exact this
          simp [σOf, hact, hz0]
      funext x
      have hx : x = (fun l =>
          if h : l.val = a.start then h ▸ x ⟨a.start, by simp [OpenArc.arcBoundary]⟩
          else (by
            have hm : l.val = a.start ∨ l.val = a.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
            exact hm.resolve_left h) ▸ x ⟨a.arcEnd, by simp [OpenArc.arcBoundary]⟩) := by
        funext l
        by_cases h : l.val = a.start
        · rcases l with ⟨lv, hlv⟩; dsimp only at h; subst h; simp
        · have hm : l.val = a.start ∨ l.val = a.arcEnd := by simpa [OpenArc.arcBoundary] using l.2
          have h2 := hm.resolve_left h
          rcases l with ⟨lv, hlv⟩; dsimp only at h h2; subst h2; simp [h]
      rw [hx, ← evalSubTN_openArc_eq_arcMap hL T₁ a, ← evalSubTN_openArc_eq_arcMap hL T₂ a]
      rw [arcMap_permSiteTensor, arcMap_permSiteTensor, hPermEq]
    -- Now compare full-cycle traces: `tr(P₁) > 0` while `tr(P₂) = 0`!
    have hFull := congrFun (hEnt (fun _ => α) T₁ T₂ hPremEq) (fun l => nomatch l.2)
    rw [evalFullTN_permSiteTensor hL, evalFullTN_permSiteTensor hL,
      composePerm_gaugedCyclePerm_full hL, composePerm_gaugedCyclePerm_full hL] at hFull
    -- Fixed points of `G⁻¹ ∘ P ∘ G` have the same cardinality as fixed points of `P`!
    have hCardConj : ∀ (P G : Equiv.Perm α),
        (Finset.univ.filter (fun x : α => (G.symm.trans (P.trans G)) x = x)).card =
        (Finset.univ.filter (fun x : α => P x = x)).card := by
      intro P G
      refine Finset.card_bij (fun x _ => G.symm x)
        (fun x hx => by
          have h := (Finset.mem_filter.mp hx).2
          simp only [Equiv.trans_apply] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.injective (by simpa using h)⟩)
        (fun x₁ _ x₂ _ h => G.symm.injective h)
        (fun y hy => ⟨G y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [(Finset.mem_filter.mp hy).2]⟩, G.symm_apply_apply y⟩)
    rw [hCardConj P₁ (G₁ 0), hCardConj P₂ (G₂ 0)] at hFull
    -- `P₁` fixes `(0_bits, 0_coords)` (so `card ≥ 1`), whereas `P₂` has ZERO fixed points (every `flipAt r₀ b` has odd parity ≠ 0, so some bit is `true`, where `c r + 1 ≠ c r`!)
    have hFix1 : 0 < (Finset.univ.filter (fun x : α => P₁ x = x)).card := by
      apply Finset.card_pos.mpr
      let b0 : EvenBits := ⟨fun _ => false, by simp [parity]⟩
      let c0 : ∀ r : activeReps, Fin (mGen r.val) := fun r => 0
      refine ⟨(b0, c0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      ext <;> simp [P₁, shiftOf, b0]
    have hFix2 : (Finset.univ.filter (fun x : α => P₂ x = x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨b, c⟩ _ hfix
      have hpar : parity (flipAt r₀ b.val) = true := by rw [hFlipParity, b.2]; rfl
      have hne0 : (Finset.univ.filter (fun r : activeReps => flipAt r₀ b.val r = true)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        dsimp only [parity] at hpar
        rw [hempty] at hpar
        simp at hpar
      rcases hne0 with ⟨r, hr⟩
      have hbr : flipAt r₀ b.val r = true := (Finset.mem_filter.mp hr).2
      have hcr : c r + 1 = c r := by
        have h := congrFun (congrArg Prod.snd hfix) r
        simpa [P₂, shiftOf, hbr] using h
      have h10 : (1 : Fin (mGen r.val)) = 0 := add_left_cancel (hcr.trans (add_zero (c r)).symm)
      have hm2 : 2 ≤ mGen r.val := (Finset.mem_filter.mp r.2).2
      have hv := congrArg Fin.val h10
      have hv1 : (1 : Fin (mGen r.val)).val = 1 := by
        rw [Fin.val_one' (mGen r.val), Nat.mod_eq_of_lt (by omega : 1 < mGen r.val)]
      rw [hv1, Fin.val_zero] at hv
      omega
    rw [hFix2, Nat.cast_zero] at hFull
    have hPosR : (0 : ℝ) < ((Finset.univ.filter (fun x : α => P₁ x = x)).card : ℝ) :=
      Nat.cast_pos.mpr hFix1
    linarith

/-- **HEADLINE THEOREM 1C (`cycle_openArc_hyperTNEntails_iff`):**
Exact dichotomy for ALL single-cycle `C_L` (`L ≥ 2`) open-arc `HyperTNEntails` instances:
entailment holds iff some connected component of the premise boundary graph has a winding-1 closed walk! -/
theorem cycle_openArc_hyperTNEntails_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (arcs : Finset (OpenArc L)) :
    HyperTNEntails (cycleInc L) (openArcPremSet arcs) ↔ HasUnitWindingComp arcs :=
  ⟨fun h => by by_contra hno; exact cycle_openArc_not_entails_of_noUnitWinding hL arcs hno h,
   cycle_openArc_entails_of_unitWinding hL arcs⟩

/-- **HEADLINE THEOREM 1D (`cycle7_disconn_2_3_not_entails`):**
Explicit witness on `C₇` where two disconnected premise components have closed-walk windings `2`
(on `{0, 2, 4}`) and `3` (on `{1, 3, 5, 6}`): global gcd is `1`, yet `¬ HyperTNEntails`! -/
def c7DisconnArcs : Finset (OpenArc 7) :=
  { ⟨0, 4, by omega, by omega⟩, ⟨4, 5, by omega, by omega⟩, ⟨2, 5, by omega, by omega⟩,
    ⟨1, 5, by omega, by omega⟩, ⟨6, 6, by omega, by omega⟩, ⟨5, 5, by omega, by omega⟩,
    ⟨3, 5, by omega, by omega⟩ }

theorem cycle7_disconn_2_3_not_entails :
    ¬ HyperTNEntails (cycleInc 7) (openArcPremSet c7DisconnArcs) := by
  apply cycle_openArc_not_entails_of_noUnitWinding (by omega) c7DisconnArcs
  rintro ⟨u, hW⟩
  -- Define component invariant + mod-2 / mod-3 winding potential!
  let isEvenComp (v : Fin 7) : Bool := v == 0 || v == 2 || v == 4
  let pot (v : Fin 7) : ℤ :=
    match v with
    | 0 => 0 | 2 => 1 | 4 => 0
    | 1 => 0 | 3 => 2 | 5 => 1 | 6 => 0
  have hInv : ∀ {v₁ v₂ : Fin 7} {w : ℤ}, ArcWalk c7DisconnArcs v₁ v₂ w →
      isEvenComp v₁ = isEvenComp v₂ ∧
      (if isEvenComp v₁ then (2 : ℤ) ∣ (pot v₁ + w - pot v₂)
       else (3 : ℤ) ∣ (pot v₁ + w - pot v₂)) := by
    intro v₁ v₂ w hw
    induction hw with
    | nil v => split_ifs <;> simp
    | @fwd v₁ vm v₂ w' a ha hs he _ ih =>
      subst hs; subst he
      have hStep : isEvenComp a.start = isEvenComp a.arcEnd ∧
          (if isEvenComp a.start then (2 : ℤ) ∣ (pot a.start + a.arcWinding - pot a.arcEnd)
           else (3 : ℤ) ∣ (pot a.start + a.arcWinding - pot a.arcEnd)) := by
        simp only [c7DisconnArcs, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by decide⟩
      refine ⟨hStep.1.trans ih.1, ?_⟩
      rw [← hStep.1] at ih
      split_ifs at hStep ih ⊢
      · have := dvd_add hStep.2 ih.2
        convert this using 1; ring
      · have := dvd_add hStep.2 ih.2
        convert this using 1; ring
    | @bwd v₁ vm v₂ w' a ha hs he _ ih =>
      subst hs; subst he
      have hStep : isEvenComp a.start = isEvenComp a.arcEnd ∧
          (if isEvenComp a.start then (2 : ℤ) ∣ (pot a.start + a.arcWinding - pot a.arcEnd)
           else (3 : ℤ) ∣ (pot a.start + a.arcWinding - pot a.arcEnd)) := by
        simp only [c7DisconnArcs, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by decide⟩
      refine ⟨hStep.1.symm.trans ih.1, ?_⟩
      rw [← hStep.1]
      split_ifs at hStep ih ⊢
      · have := dvd_sub ih.2 hStep.2
        convert this using 1; ring
      · have := dvd_sub ih.2 hStep.2
        convert this using 1; ring
  have h := (hInv hW).2
  simp only [add_sub_cancel_left] at h
  split_ifs at h <;> omega

end SingleCycleDichotomy

/-! ==========================================================================
## Part 2 — Cross-Scope Intact-District Kernels, Fixing Simulation, & Triangle Non-Density
========================================================================== -/

section CrossScopeAndFixing

/-- Sum of a real-valued function `f : ObsAssign D → ℝ` over variables in `M : Finset V`, holding
variables outside `M` fixed to `obs`. -/
noncomputable def sumOverSet {V : Type} [Fintype V] [DecidableEq V] {D : ObsDomain V}
    (M : Finset V) (f : ObsAssign D → ℝ) (obs : ObsAssign D) : ℝ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ M) obs' obs),
    f obs'

/-- Cross-scope intact-district kernel model on a finite semi-Markovian ADMG `G`:
assigns a strictly positive kernel `q P : ObsAssign D → ℝ` to every scope `P : Finset V`
factoring over `G.ccomps P` (retaining fixed parents in `V \ P`) and satisfying ancestral
marginalization. -/
structure CrossScopeDistrictModel {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) (D : ObsDomain V) where
  q : Finset V → ObsAssign D → ℝ
  pos : ∀ P obs, 0 < q P obs
  districtFactor : ∀ P obs, q P obs = ∏ K ∈ G.ccomps P, q K obs
  ancMarginal : ∀ {P A : Finset V}, A ⊆ P → G.ancIn P A = A → ∀ obs,
    sumOverSet (P \ A) (q P) obs = q A obs

/-- Evans–Richardson fixability in scope `P`: `v ∈ P` has no directed descendant in `G[P]`
belonging to the rest of its own district `G.ccompOf P v \ {v}`. -/
def IsFixable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) (P : Finset V) (v : V) : Prop :=
  v ∈ P ∧ ∀ w ∈ (G.ccompOf P v).erase v, ¬ Relation.ReflTransGen (G.dirIn P) v w

/-- Fixability implies `K \ {v}` is ancestral in the isolated district `G[K]`. -/
lemma ancIn_ccomp_erase_eq_of_isFixable {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) {P : Finset V} {v : V} (hFix : IsFixable G P v) :
    G.ancIn (G.ccompOf P v) ((G.ccompOf P v).erase v) = (G.ccompOf P v).erase v := by
  set K := G.ccompOf P v
  apply Finset.Subset.antisymm
  · intro u hu
    rcases G.mem_ancIn_iff.mp hu with ⟨w, hw, huK, hpath⟩
    have hwK : w ∈ K.erase v := (Finset.mem_inter.mp hw).1
    by_cases huv : u = v
    · subst huv
      have hpathP : Relation.ReflTransGen (G.dirIn P) u w :=
        Relation.ReflTransGen.mono (fun a b hab => ⟨G.ccompOf_subset P u hab.1, G.ccompOf_subset P u hab.2.1, hab.2.2⟩) _ _ hpath
      exact absurd hpathP (hFix.2 w hwK)
    · exact Finset.mem_erase.mpr ⟨huv, huK⟩
  · exact G.subset_ancIn (Finset.erase_subset v K)

/-- Removing a single vertex `v ∈ P` preserves every district `L ∈ G.ccomps P` with `L ≠ K`,
and splits `K` into `G.ccomps (K.erase v)`! -/
lemma ccomps_erase_eq {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) {P : Finset V} {v : V} (hv : v ∈ P) :
    G.ccomps (P.erase v) = ((G.ccomps P).erase (G.ccompOf P v)) ∪ G.ccomps ((G.ccompOf P v).erase v) := by
  set K := G.ccompOf P v
  -- Helper: any `x ∈ P \ K` has `G.ccompOf (P.erase v) x = G.ccompOf P x`!
  have hOther : ∀ x ∈ P, x ∉ K → G.ccompOf (P.erase v) x = G.ccompOf P x := by
    intro x hx hxK
    ext y
    rw [G.mem_ccompOf_iff, G.mem_ccompOf_iff]
    constructor
    · rintro ⟨_, hpath⟩
      exact ⟨hx, Relation.ReflTransGen.mono (fun a b hab =>
        ⟨(Finset.mem_erase.mp hab.1).2, (Finset.mem_erase.mp hab.2.1).2, hab.2.2⟩) _ _ hpath⟩
    · rintro ⟨_, hpath⟩
      have hne_v : x ≠ v := fun h => hxK (h ▸ G.mem_ccompOf_self hv)
      refine ⟨Finset.mem_erase.mpr ⟨hne_v, hx⟩, ?_⟩
      -- Every vertex along a bidirected path in `P` starting at `x ∉ K` avoids `v`!
      have hbiSymm : ∀ {p q}, Relation.ReflTransGen (G.biAdjIn P) p q →
          Relation.ReflTransGen (G.biAdjIn P) q p := by
        intro p q hpq; induction hpq with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          have hsym : G.biAdjIn P b a := by
            rcases hab.2.2 with ⟨u, h | h⟩
            · exact ⟨hab.2.1, hab.1, u, Or.inr h⟩
            · exact ⟨hab.2.1, hab.1, u, Or.inl h⟩
          exact (Relation.ReflTransGen.single hsym).trans ih
      have hstay : ∀ z, Relation.ReflTransGen (G.biAdjIn P) x z →
          Relation.ReflTransGen (G.biAdjIn (P.erase v)) x z := by
        intro z hz; induction hz with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hxa hab ih =>
          have ha_ne : a ≠ v := fun h => by
            subst h; exact hxK (G.mem_ccompOf_iff.mpr ⟨hv, hbiSymm hxa⟩)
          have hb_ne : b ≠ v := fun h => by
            subst h; exact hxK (G.mem_ccompOf_iff.mpr ⟨hv, hbiSymm (Relation.ReflTransGen.tail hxa hab)⟩)
          exact Relation.ReflTransGen.tail ih
            ⟨Finset.mem_erase.mpr ⟨ha_ne, hab.1⟩, Finset.mem_erase.mpr ⟨hb_ne, hab.2.1⟩, hab.2.2⟩
      exact hstay y hpath
  -- Helper: any `x ∈ K.erase v` has `G.ccompOf (P.erase v) x = G.ccompOf (K.erase v) x`!
  have hInside : ∀ x ∈ K.erase v, G.ccompOf (P.erase v) x = G.ccompOf (K.erase v) x := by
    intro x hx
    have hxK : x ∈ K := (Finset.mem_erase.mp hx).2
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    have hxP : x ∈ P := G.ccompOf_subset P v hxK
    ext y
    rw [G.mem_ccompOf_iff, G.mem_ccompOf_iff]
    constructor
    · rintro ⟨_, hpath⟩
      refine ⟨hx, ?_⟩
      have hstay : ∀ z, Relation.ReflTransGen (G.biAdjIn (P.erase v)) x z →
          Relation.ReflTransGen (G.biAdjIn (K.erase v)) x z := by
        intro z hz; induction hz with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hxa hab ih =>
          have hP : Relation.ReflTransGen (G.biAdjIn P) x a :=
            Relation.ReflTransGen.mono (fun p q hpq => ⟨(Finset.mem_erase.mp hpq.1).2, (Finset.mem_erase.mp hpq.2.1).2, hpq.2.2⟩) _ _ hxa
          have habP : G.biAdjIn P a b :=
            ⟨(Finset.mem_erase.mp hab.1).2, (Finset.mem_erase.mp hab.2.1).2, hab.2.2⟩
          have haK : a ∈ K := by
            have := G.mem_ccompOf_iff.mp hxK
            exact G.mem_ccompOf_iff.mpr ⟨hv, this.2.trans hP⟩
          have hbK : b ∈ K := by
            have := G.mem_ccompOf_iff.mp hxK
            exact G.mem_ccompOf_iff.mpr ⟨hv, (this.2.trans hP).tail habP⟩
          exact Relation.ReflTransGen.tail ih
            ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hab.1).1, haK⟩,
             Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hab.2.1).1, hbK⟩, hab.2.2⟩
      exact hstay y hpath
    · rintro ⟨_, hpath⟩
      refine ⟨Finset.mem_erase.mpr ⟨hxv, hxP⟩, Relation.ReflTransGen.mono (fun a b hab =>
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hab.1).1, G.ccompOf_subset P v (Finset.mem_erase.mp hab.1).2⟩,
         Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hab.2.1).1, G.ccompOf_subset P v (Finset.mem_erase.mp hab.2.1).2⟩,
         hab.2.2⟩) _ _ hpath⟩
  ext C
  simp only [SemiMarkovianGraph.ccomps, Finset.mem_image, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxP : x ∈ P := hx.2
    by_cases hxK : x ∈ K
    · right; exact ⟨x, ⟨hx.1, hxK⟩, (hInside x (Finset.mem_erase.mpr ⟨hx.1, hxK⟩)).symm⟩
    · left
      rw [hOther x hxP hxK]
      refine ⟨fun hEq => hxK (hEq ▸ G.mem_ccompOf_self hxP), x, hxP, rfl⟩
  · rintro (⟨hCne, x, hxP, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hxK : x ∉ K := fun h => hCne (G.ccompOf_eq_of_mem h)
      have hxv : x ≠ v := fun h => hxK (h ▸ G.mem_ccompOf_self hv)
      exact ⟨x, ⟨hxv, hxP⟩, hOther x hxP hxK⟩
    · have hxP : x ∈ P := G.ccompOf_subset P v hx.2
      exact ⟨x, ⟨hx.1, hxP⟩, hInside x (Finset.mem_erase.mpr hx)⟩

lemma ccomps_erase_disjoint {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) {P : Finset V} {v : V} (_hv : v ∈ P) :
    Disjoint ((G.ccomps P).erase (G.ccompOf P v)) (G.ccomps ((G.ccompOf P v).erase v)) := by
  rw [Finset.disjoint_left]
  intro C h1 h2
  rcases Finset.mem_image.mp (Finset.mem_erase.mp h1).2 with ⟨x, hxP, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨y, hy, heq⟩
  have hyIn : y ∈ G.ccompOf P x := heq ▸ G.mem_ccompOf_self hy
  have hyK : y ∈ G.ccompOf P v := (Finset.mem_erase.mp hy).2
  have hEq1 := G.ccompOf_eq_of_mem hyIn
  have hEq2 := G.ccompOf_eq_of_mem hyK
  exact (Finset.mem_erase.mp h1).1 (hEq1.symm.trans hEq2)

/-- **HEADLINE THEOREM 2A (`crossScope_fixing_eq`):**
On ANY finite semi-Markovian ADMG `G`, ANY `CrossScopeDistrictModel G D` automatically satisfies
EVERY Evans–Richardson fixing equality `φ_v(q_P) = q_{P \ {v}}`! -/
theorem crossScope_fixing_eq {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) {P : Finset V} {v : V} (hFix : IsFixable G P v)
    (obs : ObsAssign D) :
    let K := G.ccompOf P v
    sumOverSet {v} (M.q K) obs = M.q (K.erase v) obs ∧
    M.q P obs / (M.q K obs / sumOverSet {v} (M.q K) obs) = M.q (P.erase v) obs := by
  dsimp only
  set K := G.ccompOf P v
  have hvK : v ∈ K := G.mem_ccompOf_self hFix.1
  have hKsdiff : K \ K.erase v = {v} := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    by_cases h : u = v <;> simp [h, hvK]
  have hMarg : sumOverSet {v} (M.q K) obs = M.q (K.erase v) obs := by
    rw [← hKsdiff]
    exact M.ancMarginal (Finset.erase_subset v K) (ancIn_ccomp_erase_eq_of_isFixable G hFix) obs
  refine ⟨hMarg, ?_⟩
  rw [hMarg, M.districtFactor P obs, M.districtFactor (P.erase v) obs,
    ccomps_erase_eq G hFix.1, Finset.prod_union (ccomps_erase_disjoint G hFix.1)]
  have hKin : K ∈ G.ccomps P := Finset.mem_image.mpr ⟨v, hFix.1, rfl⟩
  rw [← Finset.mul_prod_erase (G.ccomps P) (fun C => M.q C obs) hKin]
  rw [← M.districtFactor (K.erase v) obs]
  have hqK_ne : M.q K obs ≠ 0 := ne_of_gt (M.pos K obs)
  have hqKe_ne : M.q (K.erase v) obs ≠ 0 := ne_of_gt (M.pos (K.erase v) obs)
  field_simp [hqK_ne, hqKe_ne]
  rfl

/-- **HEADLINE THEOREM 2B (`generalTNGenInv_simulates_fixing`):**
Directly on our Lean calculus `GeneralTNGenInvDerivable`: from ANY derivable full-scope kernel
`GeneralTNGenInvDerivable G 𝒟 P P`, the existing constructors (`r2`, `r1`, `canon_down`, `tnHyperGenInv`)
derive `GeneralTNGenInvDerivable G 𝒟 (P.erase v) (P.erase v)` for EVERY fixable `v ∈ P`! -/
theorem generalTNGenInv_simulates_fixing {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {P : Finset V} {v : V}
    (hP : GeneralTNGenInvDerivable G 𝒟 P P) (hFix : IsFixable G P v) :
    GeneralTNGenInvDerivable G 𝒟 (P.erase v) (P.erase v) := by
  -- Helper: from `Derivable S S`, `r2` extracts `Derivable C C` for every `C ∈ G.ccomps S`!
  have hExtractDistricts : ∀ {S : Finset V}, GeneralTNGenInvDerivable G 𝒟 S S →
      ∀ C ∈ G.ccomps S, GeneralTNGenInvDerivable G 𝒟 C C := by
    intro S hS C hC
    rcases Finset.mem_image.mp hC with ⟨x, hxS, rfl⟩
    have hanc : G.ancIn S S = S := Finset.Subset.antisymm (G.ancIn_subset S S) (G.subset_ancIn Finset.Subset.rfl)
    have hr2 := GeneralTNGenInvDerivable.r2 (C := {x}) Finset.Subset.rfl hanc hS
    rw [Finset.sdiff_self] at hr2
    have hBlock : latProjBlock G ∅ (PGIDHorizon.latProjCCompOfSet G ∅ S {x}) =
        PGIDHorizon.latProjCCompOfSet G ∅ S {x} := by
      simp [latProjBlock]
    rw [hBlock] at hr2
    have hCC : PGIDHorizon.latProjCCompOfSet G ∅ S {x} = G.ccompOf S x := by
      -- Both iterate the exact same step from `{x}` (since `W = ∅`, `latProjBiB G ∅ a b = true ↔ G.biAdjIn S a b`)!
      have hreachEmpty : ∀ p q, reachVia G ∅ p q ↔ p = q := by
        intro p q; constructor
        · intro h; cases h with
          | refl => rfl
          | tail _ hab => exact absurd hab.1 (Finset.notMem_empty _)
        · rintro rfl; exact Relation.ReflTransGen.refl
      have hbi : ∀ a ∈ S, ∀ b ∈ S, PGIDHorizon.latProjBiB G ∅ a b = true ↔ G.biAdjIn S a b := by
        intro a ha b hb
        rw [PGIDHorizon.latProjBiB_eq_true_iff]
        unfold latProjBi
        constructor
        · rintro ⟨_, ⟨w, hw, _⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
          · exact absurd hw (Finset.notMem_empty w)
          · exact ⟨ha, hb, u, Or.inl ⟨(hreachEmpty _ _).mp h1, (hreachEmpty _ _).mp h2⟩⟩
          · exact ⟨ha, hb, u, Or.inr ⟨(hreachEmpty _ _).mp h2, (hreachEmpty _ _).mp h1⟩⟩
        · rintro ⟨_, _, u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨by rw [← h1, ← h2]; exact G.uChild_ne u,
              Or.inr ⟨u, Or.inl ⟨(hreachEmpty _ _).mpr h1, (hreachEmpty _ _).mpr h2⟩⟩⟩
          · exact ⟨by rw [← h1, ← h2]; exact (G.uChild_ne u).symm,
              Or.inr ⟨u, Or.inr ⟨(hreachEmpty _ _).mpr h2, (hreachEmpty _ _).mpr h1⟩⟩⟩
      have hStepEq : ∀ A : Finset V, A ⊆ S →
          PGIDHorizon.latProjCCompStep G ∅ S A = G.ccompStep S A := by
        intro A hA
        ext y; simp only [PGIDHorizon.latProjCCompStep, SemiMarkovianGraph.ccompStep,
          Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (hy | ⟨hyS, a, haA, hab⟩)
          · exact Or.inl hy
          · exact Or.inr ⟨hyS, a, haA, (hbi a (hA haA) y hyS).mp hab⟩
        · rintro (hy | ⟨hyS, a, haA, hab⟩)
          · exact Or.inl hy
          · exact Or.inr ⟨hyS, a, haA, (hbi a (hA haA) y hyS).mpr hab⟩
      have hInit : ({x} : Finset V) ∩ S = (if x ∈ S then {x} else ∅) := by
        ext y; simp [hxS]
      unfold PGIDHorizon.latProjCCompOfSet SemiMarkovianGraph.ccompOf
      rw [hInit]
      have hIter : ∀ n : ℕ, (PGIDHorizon.latProjCCompStep G ∅ S)^[n] (if x ∈ S then {x} else ∅) =
          (G.ccompStep S)^[n] (if x ∈ S then {x} else ∅) ∧
          (G.ccompStep S)^[n] (if x ∈ S then {x} else ∅) ⊆ S := by
        intro n; induction n with
        | zero => simp [hxS]
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hStepEq _ ih.2]
          exact ⟨rfl, G.ccompStep_subset S _ ih.2⟩
      exact (hIter (Fintype.card V)).1
    rwa [hCC] at hr2
  -- Step 1: Extract every district of `P`!
  set K := G.ccompOf P v
  have hK_der : GeneralTNGenInvDerivable G 𝒟 K K :=
    hExtractDistricts hP K (Finset.mem_image.mpr ⟨v, hFix.1, rfl⟩)
  -- Step 2: Marginalize `v` out of `K` via `r1` + `canon_down`!
  have hKe_der : GeneralTNGenInvDerivable G 𝒟 (K.erase v) (K.erase v) := by
    have hr1 := GeneralTNGenInvDerivable.r1 Finset.Subset.rfl (Finset.erase_subset v K) hK_der
    have hcd := GeneralTNGenInvDerivable.canon_down (Finset.erase_subset v K) hr1
    rwa [ancIn_ccomp_erase_eq_of_isFixable G hFix] at hcd
  -- Step 3: Every district `C ∈ G.ccomps (P.erase v)` is derivable!
  have hAllC : ∀ C ∈ G.ccomps (P.erase v), GeneralTNGenInvDerivable G 𝒟 C C := by
    intro C hC
    rw [ccomps_erase_eq G hFix.1, Finset.mem_union] at hC
    rcases hC with hOld | hNew
    · exact hExtractDistricts hP C (Finset.mem_erase.mp hOld).2
    · exact hExtractDistricts hKe_der C hNew
  -- Step 4: Assemble `P.erase v` from its disjoint districts via `tnHyperGenInv` with `L := Empty`!
  let E := ↥(G.ccomps (P.erase v))
  let F : E → Finset V := fun e => e.val
  let I : Empty → Finset V := Empty.elim
  let inc : E → Finset Empty := fun _ => ∅
  let Prem : Finset (Finset E × Finset Empty) := Finset.univ.image (fun e : E => ({e}, ∅))
  have hFp : Finset.univ.biUnion F = P.erase v := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F]
    constructor
    · rintro ⟨⟨C, hC⟩, hxC⟩; exact G.ccomps_subset hC hxC
    · intro hx; exact ⟨⟨G.ccompOf (P.erase v) x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩, G.mem_ccompOf_self hx⟩
  have hFdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂) := by
    intro e₁ e₂ hne
    exact G.ccomps_pairwiseDisjoint (P.erase v) e₁.2 e₂.2 (fun h => hne (Subtype.ext h))
  have hFlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂) := by
    intro e₁ e₂ hne u ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyu⟩⟩
    have hbi : G.biAdjIn (P.erase v) x y := by
      refine ⟨G.ccomps_subset e₁.2 hx, G.ccomps_subset e₂.2 hy, u, ?_⟩
      rcases hxu with h1 | h1 <;> rcases hyu with h2 | h2
      · exfalso; exact Finset.disjoint_left.mp (hFdisj e₁ e₂ hne) hx ((h1.symm.trans h2) ▸ hy)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; exact Finset.disjoint_left.mp (hFdisj e₁ e₂ hne) hx ((h1.symm.trans h2) ▸ hy)
    have hyIn : y ∈ F e₁ := by
      rcases Finset.mem_image.mp e₁.2 with ⟨z, hz, hze⟩
      dsimp only [F] at hx ⊢
      rw [← hze] at hx ⊢
      have hx' := G.mem_ccompOf_iff.mp hx
      exact G.mem_ccompOf_iff.mpr ⟨hz, hx'.2.tail hbi⟩
    exact Finset.disjoint_left.mp (hFdisj e₁ e₂ hne) hyIn hy
  have hPremDer : ∀ p ∈ Prem, GeneralTNGenInvDerivable G 𝒟
      (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I) (p.1.biUnion F) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, _, rfl⟩
    simp only [Finset.singleton_biUnion, inc, Finset.sdiff_empty, Finset.biUnion_empty, F]
    exact hAllC e.val e.2
  have hEnt : HyperTNEntails inc Prem := by
    intro Dom _ _ T₁ T₂ hPr
    funext x₀
    unfold evalFullTN evalSubTN
    let w₀ : LegAssign Dom ((Finset.univ : Finset E).biUnion inc \ ∅) := fun l => Empty.elim l.val
    rw [Finset.sum_eq_single w₀, Finset.sum_eq_single w₀]
    · apply Finset.prod_congr rfl; intro e _
      have he := congrFun (hPr ({e.val}, ∅) (Finset.mem_image.mpr ⟨e.val, Finset.mem_univ _, rfl⟩))
        (fun l => Empty.elim l.val)
      unfold evalSubTN at he
      let w1 : LegAssign Dom (({e.val} : Finset E).biUnion inc \ ∅) := fun l => Empty.elim l.val
      rw [Finset.sum_eq_single w1, Finset.sum_eq_single w1] at he
      · rw [Finset.prod_eq_single (⟨e.val, Finset.mem_singleton_self _⟩ : ↥({e.val} : Finset E)),
            Finset.prod_eq_single (⟨e.val, Finset.mem_singleton_self _⟩ : ↥({e.val} : Finset E))] at he
        · convert he using 2 <;> funext l <;> exact Empty.elim l.val
        · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hne; exact absurd (funext (fun l => Empty.elim l.val)) hne
      · intro h; exact absurd (Finset.mem_univ w1) h
      · intro w _ hne; exact absurd (funext (fun l => Empty.elim l.val)) hne
      · intro h; exact absurd (Finset.mem_univ w1) h
    · intro w _ hne; exact absurd (funext (fun l => Empty.elim l.val)) hne
    · intro h; exact absurd (Finset.mem_univ w₀) h
    · intro w _ hne; exact absurd (funext (fun l => Empty.elim l.val)) hne
    · intro h; exact absurd (Finset.mem_univ w₀) h
  exact GeneralTNGenInvDerivable.tnHyperGenInv F I inc Prem
    Finset.Subset.rfl hFp hFdisj hFlat
    (by simp [I]) (fun l₁ => nomatch l₁)
    (by ext l; exact nomatch l)
    (by intro e; simp [I])
    (by intro p _; simp [I])
    hPremDer
    (GenInvTNProof.ofSignedAlg hEnt)

/-! ### 2c. Binary Bidirected Triangle Cauchy–Schwarz Bound & Euclidean Non-Density -/

/-- Weighted Cauchy–Schwarz over any finite type (pure ring identity, zero `sqrt`!). -/
lemma weighted_cauchy_schwarz {ι : Type*} [Fintype ι] (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : ι, w i * a i * b i) ^ 2 ≤ (∑ i : ι, w i * a i ^ 2) * (∑ i : ι, w i * b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, w i * w j * (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)))
  have hexpand : (∑ i : ι, ∑ j : ι, w i * w j * (a i * b j - a j * b i) ^ 2) =
      2 * ((∑ i : ι, w i * a i ^ 2) * (∑ i : ι, w i * b i ^ 2) - (∑ i : ι, w i * a i * b i) ^ 2) := by
    have h1 : ∀ i j : ι, w i * w j * (a i * b j - a j * b i) ^ 2 =
        (w i * a i ^ 2) * (w j * b j ^ 2) + (w i * b i ^ 2) * (w j * a j ^ 2) -
        2 * ((w i * a i * b i) * (w j * a j * b j)) := fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- The binary bidirected triangle ADMG `0 ↔ 1 ↔ 2 ↔ 0` (no directed edges, 3 independent edge latents). -/
def triGraph : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir _ _ := False
  decDir _ _ := inferInstanceAs (Decidable False)
  uChild₁ i := i
  uChild₂ i := i + 1
  uChild_ne i := by fin_cases i <;> decide
  acyclic v h := by cases h with | single h => exact h | tail _ h => exact h

/-- Binary observation domain `Bool` on all 3 vertices of `triGraph`. -/
abbrev triDom : ObsDomain (Fin 3) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

/-- **HEADLINE THEOREM 2C (`triangle_sem_cauchy_schwarz_bound`):**
On the binary bidirected triangle `0 ↔ 1 ↔ 2 ↔ 0`, EVERY SEM `M : CausalModel triGraph triDom`
satisfies the Loomis–Whitney / Cauchy–Schwarz bound:
`P(1,1,1)² ≤ P(V₀ = 1) · P(V₁ = 1) · P(V₂ = 1)`! -/
theorem triangle_sem_cauchy_schwarz_bound (M : CausalModel triGraph triDom) :
    (M.Pobs (fun _ => true)) ^ 2 ≤
      M.Q {0} (fun _ => true) * M.Q {1} (fun _ => true) * M.Q {2} (fun _ => true) := by
  let allT : ObsAssign triDom := fun _ => true
  -- Factor `lat : ∀ u : Fin 3, M.DomU u` into `(u₀, u₁, u₂)`!
  let mkLat (u₀ : M.DomU 0) (u₁ : M.DomU 1) (u₂ : M.DomU 2) : ∀ u : Fin 3, M.DomU u :=
    fun u => match u with | 0 => u₀ | 1 => u₁ | 2 => u₂
  let eLat : (M.DomU 0 × M.DomU 1 × M.DomU 2) ≃ (∀ u : Fin 3, M.DomU u) :=
    { toFun := fun p => mkLat p.1 p.2.1 p.2.2
      invFun := fun l => (l 0, l 1, l 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun l => by funext u; fin_cases u <;> rfl }
  -- Extract the 2-latent local functions `f₀(u₀, u₂)`, `f₁(u₀, u₁)`, `f₂(u₁, u₂) ∈ [0, 1]`!
  let d0 : M.DomU 0 := Classical.arbitrary (M.DomU 0)
  let d1 : M.DomU 1 := Classical.arbitrary (M.DomU 1)
  let d2 : M.DomU 2 := Classical.arbitrary (M.DomU 2)
  let f₀ (u₀ : M.DomU 0) (u₂ : M.DomU 2) : ℝ := M.pV 0 allT (mkLat u₀ d1 u₂)
  let f₁ (u₀ : M.DomU 0) (u₁ : M.DomU 1) : ℝ := M.pV 1 allT (mkLat u₀ u₁ d2)
  let f₂ (u₁ : M.DomU 1) (u₂ : M.DomU 2) : ℝ := M.pV 2 allT (mkLat d0 u₁ u₂)
  have hf0_eq : ∀ u₀ u₁ u₂, M.pV 0 allT (mkLat u₀ u₁ u₂) = f₀ u₀ u₂ := fun u₀ u₁ u₂ =>
    M.pV_local 0 allT allT _ _ rfl (fun _ h => False.elim h) (fun u hu => by
      fin_cases u
      · rfl
      · exfalso; rcases hu with h1 | h1 <;> simp [triGraph] at h1
      · rfl)
  have hf1_eq : ∀ u₀ u₁ u₂, M.pV 1 allT (mkLat u₀ u₁ u₂) = f₁ u₀ u₁ := fun u₀ u₁ u₂ =>
    M.pV_local 1 allT allT _ _ rfl (fun _ h => False.elim h) (fun u hu => by
      fin_cases u
      · rfl
      · rfl
      · exfalso; rcases hu with h1 | h1 <;> simp [triGraph] at h1)
  have hf2_eq : ∀ u₀ u₁ u₂, M.pV 2 allT (mkLat u₀ u₁ u₂) = f₂ u₁ u₂ := fun u₀ u₁ u₂ =>
    M.pV_local 2 allT allT _ _ rfl (fun _ h => False.elim h) (fun u hu => by
      fin_cases u
      · exfalso; rcases hu with h1 | h1 <;> simp [triGraph] at h1
      · rfl
      · rfl)
  have hpV_le1 : ∀ (v : Fin 3) (lat : ∀ u : Fin 3, M.DomU u), M.pV v allT lat ≤ 1 := by
    intro v lat
    have hsum : ∑ val : Bool, M.pV v (Function.update allT v val) lat = 1 := M.pV_sum_one v allT lat
    rw [Fintype.sum_bool] at hsum
    have h0 := M.pV_nonneg v (Function.update allT v false) lat
    have ht : Function.update allT v true = allT := by
      funext w; by_cases hw : w = v <;> simp [hw, allT]
    rw [ht] at hsum; linarith
  have hf0_bd : ∀ u₀ u₂, 0 ≤ f₀ u₀ u₂ ∧ f₀ u₀ u₂ ≤ 1 := fun u₀ u₂ => ⟨M.pV_nonneg _ _ _, hpV_le1 0 _⟩
  have hf1_bd : ∀ u₀ u₁, 0 ≤ f₁ u₀ u₁ ∧ f₁ u₀ u₁ ≤ 1 := fun u₀ u₁ => ⟨M.pV_nonneg _ _ _, hpV_le1 1 _⟩
  have hf2_bd : ∀ u₁ u₂, 0 ≤ f₂ u₁ u₂ ∧ f₂ u₁ u₂ ≤ 1 := fun u₁ u₂ => ⟨M.pV_nonneg _ _ _, hpV_le1 2 _⟩
  -- Rewrite `Pobs`, `Q {0}`, `Q {1}`, `Q {2}` in terms of `f₀, f₁, f₂`!
  have hPobs : M.Pobs allT =
      ∑ p : M.DomU 1 × M.DomU 2,
        (M.pU 1 p.1 * M.pU 2 p.2) * f₂ p.1 p.2 *
          (∑ u₀ : M.DomU 0, M.pU 0 u₀ * f₀ u₀ p.2 * f₁ u₀ p.1) := by
    unfold CausalModel.Pobs CausalModel.Q
    rw [← Equiv.sum_comp eLat, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext u₀; rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hswap : (∑ u₁ : M.DomU 1, ∑ u₀ : M.DomU 0, ∑ u₂ : M.DomU 2,
          (∏ v : Fin 3, M.pV v allT (eLat (u₀, u₁, u₂))) * (∏ u : Fin 3, M.pU u (eLat (u₀, u₁, u₂) u))) =
        ∑ p : M.DomU 1 × M.DomU 2, ∑ u₀ : M.DomU 0,
          (∏ v : Fin 3, M.pV v allT (mkLat u₀ p.1 p.2)) * (∏ u : Fin 3, M.pU u (mkLat u₀ p.1 p.2 u)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u₁ _
      rw [Finset.sum_comm]; rfl
    rw [hswap]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u₀ _
    simp only [Fin.prod_univ_three, mkLat, hf0_eq, hf1_eq, hf2_eq]
    ring
  have hQ0 : M.Q {0} allT = ∑ u₂ : M.DomU 2, M.pU 2 u₂ * ∑ u₀ : M.DomU 0, M.pU 0 u₀ * f₀ u₀ u₂ := by
    unfold CausalModel.Q
    rw [← Equiv.sum_comp eLat, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.prod_singleton, Fin.prod_univ_three]
    have h1 : ∀ u₀ u₁ u₂, M.pV 0 allT (eLat (u₀, u₁, u₂)) *
        (M.pU 0 (eLat (u₀, u₁, u₂) 0) * M.pU 1 (eLat (u₀, u₁, u₂) 1) * M.pU 2 (eLat (u₀, u₁, u₂) 2)) =
        M.pU 1 u₁ * (M.pU 2 u₂ * (M.pU 0 u₀ * f₀ u₀ u₂)) := fun u₀ u₁ u₂ => by
      dsimp only [eLat, Equiv.coe_fn_mk, mkLat]; rw [hf0_eq]; ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : (∑ u₁ : M.DomU 1, ∑ u₀ : M.DomU 0, M.pU 1 u₁ * ∑ u₂ : M.DomU 2, M.pU 2 u₂ * (M.pU 0 u₀ * f₀ u₀ u₂)) =
        (∑ u₁ : M.DomU 1, M.pU 1 u₁) * (∑ u₀ : M.DomU 0, ∑ u₂ : M.DomU 2, M.pU 2 u₂ * (M.pU 0 u₀ * f₀ u₀ u₂)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h2, M.pU_sum_one 1, one_mul, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u₂ _
    rw [Finset.mul_sum]
  have hQ1 : M.Q {1} allT = ∑ u₁ : M.DomU 1, M.pU 1 u₁ * ∑ u₀ : M.DomU 0, M.pU 0 u₀ * f₁ u₀ u₁ := by
    unfold CausalModel.Q
    rw [← Equiv.sum_comp eLat, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.prod_singleton, Fin.prod_univ_three]
    have h1 : ∀ u₀ u₁ u₂, M.pV 1 allT (eLat (u₀, u₁, u₂)) *
        (M.pU 0 (eLat (u₀, u₁, u₂) 0) * M.pU 1 (eLat (u₀, u₁, u₂) 1) * M.pU 2 (eLat (u₀, u₁, u₂) 2)) =
        M.pU 2 u₂ * (M.pU 1 u₁ * (M.pU 0 u₀ * f₁ u₀ u₁)) := fun u₀ u₁ u₂ => by
      dsimp only [eLat, Equiv.coe_fn_mk, mkLat]; rw [hf1_eq]; ring
    simp_rw [h1, ← Finset.sum_mul, M.pU_sum_one 2, one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u₁ _
    rw [Finset.mul_sum]
  have hQ2 : M.Q {2} allT = ∑ p : M.DomU 1 × M.DomU 2, (M.pU 1 p.1 * M.pU 2 p.2) * f₂ p.1 p.2 := by
    unfold CausalModel.Q
    rw [← Equiv.sum_comp eLat, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext u₀; rw [Fintype.sum_prod_type]
    simp_rw [Finset.prod_singleton, Fin.prod_univ_three]
    have h1 : ∀ u₀ u₁ u₂, M.pV 2 allT (eLat (u₀, u₁, u₂)) *
        (M.pU 0 (eLat (u₀, u₁, u₂) 0) * M.pU 1 (eLat (u₀, u₁, u₂) 1) * M.pU 2 (eLat (u₀, u₁, u₂) 2)) =
        M.pU 0 u₀ * ((M.pU 1 u₁ * M.pU 2 u₂) * f₂ u₁ u₂) := fun u₀ u₁ u₂ => by
      dsimp only [eLat, Equiv.coe_fn_mk, mkLat]; rw [hf2_eq]; ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, M.pU_sum_one 0, one_mul]
    rw [Fintype.sum_prod_type]
  -- Step 1: Weighted Cauchy–Schwarz over `(u₁, u₂)`!
  let g (p : M.DomU 1 × M.DomU 2) : ℝ := ∑ u₀ : M.DomU 0, M.pU 0 u₀ * f₀ u₀ p.2 * f₁ u₀ p.1
  have hCS1 : (M.Pobs allT) ^ 2 ≤
      (∑ p : M.DomU 1 × M.DomU 2, (M.pU 1 p.1 * M.pU 2 p.2) * (f₂ p.1 p.2) ^ 2) *
      (∑ p : M.DomU 1 × M.DomU 2, (M.pU 1 p.1 * M.pU 2 p.2) * (g p) ^ 2) := by
    have hcs := weighted_cauchy_schwarz (ι := M.DomU 1 × M.DomU 2)
      (fun p => M.pU 1 p.1 * M.pU 2 p.2) (fun p => f₂ p.1 p.2) g
      (fun p => mul_nonneg (M.pU_nonneg 1 p.1) (M.pU_nonneg 2 p.2))
    rw [hPobs]
    exact hcs
  -- Step 2: Bound `(f₂)^2 ≤ f₂` and `(g p)^2 ≤ α(u₂) * β(u₁)` via weighted CS over `u₀`!
  have hFac1 : (∑ p : M.DomU 1 × M.DomU 2, (M.pU 1 p.1 * M.pU 2 p.2) * (f₂ p.1 p.2) ^ 2) ≤ M.Q {2} allT := by
    rw [hQ2]
    apply Finset.sum_le_sum; intro p _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (M.pU_nonneg 1 p.1) (M.pU_nonneg 2 p.2))
    have ⟨h0, h1⟩ := hf2_bd p.1 p.2; nlinarith
  have hGsq : ∀ p : M.DomU 1 × M.DomU 2,
      (g p) ^ 2 ≤ (∑ u₀ : M.DomU 0, M.pU 0 u₀ * f₀ u₀ p.2) * (∑ u₀ : M.DomU 0, M.pU 0 u₀ * f₁ u₀ p.1) := by
    intro p
    have hcs := weighted_cauchy_schwarz (M.pU 0) (fun u₀ => f₀ u₀ p.2) (fun u₀ => f₁ u₀ p.1) (M.pU_nonneg 0)
    refine le_trans hcs (mul_le_mul ?_ ?_ (Finset.sum_nonneg (fun u₀ _ => mul_nonneg (M.pU_nonneg 0 u₀) (sq_nonneg _)))
      (Finset.sum_nonneg (fun u₀ _ => mul_nonneg (M.pU_nonneg 0 u₀) (hf0_bd u₀ p.2).1)))
    · apply Finset.sum_le_sum; intro u₀ _
      apply mul_le_mul_of_nonneg_left _ (M.pU_nonneg 0 u₀)
      have ⟨h0, h1⟩ := hf0_bd u₀ p.2; nlinarith
    · apply Finset.sum_le_sum; intro u₀ _
      apply mul_le_mul_of_nonneg_left _ (M.pU_nonneg 0 u₀)
      have ⟨h0, h1⟩ := hf1_bd u₀ p.1; nlinarith
  have hFac2 : (∑ p : M.DomU 1 × M.DomU 2, (M.pU 1 p.1 * M.pU 2 p.2) * (g p) ^ 2) ≤
      M.Q {0} allT * M.Q {1} allT := by
    calc (∑ p : M.DomU 1 × M.DomU 2, (M.pU 1 p.1 * M.pU 2 p.2) * (g p) ^ 2)
        ≤ ∑ p : M.DomU 1 × M.DomU 2, (M.pU 1 p.1 * M.pU 2 p.2) *
            ((∑ u₀ : M.DomU 0, M.pU 0 u₀ * f₀ u₀ p.2) * (∑ u₀ : M.DomU 0, M.pU 0 u₀ * f₁ u₀ p.1)) :=
          Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hGsq p)
            (mul_nonneg (M.pU_nonneg 1 p.1) (M.pU_nonneg 2 p.2)))
      _ = M.Q {0} allT * M.Q {1} allT := by
          rw [hQ0, hQ1, Fintype.sum_prod_type, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u₂ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u₁ _
          ring
  have hNonneg1 : 0 ≤ ∑ p : M.DomU 1 × M.DomU 2, (M.pU 1 p.1 * M.pU 2 p.2) * (g p) ^ 2 :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (mul_nonneg (M.pU_nonneg 1 p.1) (M.pU_nonneg 2 p.2)) (sq_nonneg _))
  have hNonnegQ2 : 0 ≤ M.Q {2} allT := M.Q_nonneg _ _
  have hMul := mul_le_mul hFac1 hFac2 hNonneg1 hNonnegQ2
  linarith [le_trans hCS1 hMul]

/-- Explicit strictly positive cross-scope distribution on `triGraph`: `9/10` all-equal fair bit
plus `1/10` independent fair bits (`P(1,1,1) = 37/80`, fair marginals `1/2`). -/
noncomputable def triMixProb (obs : ObsAssign triDom) : ℝ :=
  if obs 0 = obs 1 ∧ obs 1 = obs 2 then 37 / 80 else 1 / 80

/-- **HEADLINE THEOREM 2D (`triangle_crossScope_not_in_sem_closure`):**
The strictly positive cross-scope distribution `triMixProb` on `triGraph` has fair marginals `1/2`,
strictly positive joint probabilities, and strictly violates the SEM Cauchy–Schwarz inequality by
a uniform margin `(37/80)² - (1/2)³ = 569/6400 > 0` — proving the SEM image is NOT Euclidean dense
in `CrossScopeDistrictModel triGraph triDom`! -/
theorem triangle_crossScope_not_in_sem_closure :
    (∀ obs : ObsAssign triDom, 0 < triMixProb obs) ∧
    (∑ obs : ObsAssign triDom, triMixProb obs = 1) ∧
    (∀ v : Fin 3, (∑ obs ∈ Finset.univ.filter (fun obs : ObsAssign triDom => obs v = true), triMixProb obs) = 1 / 2) ∧
    (∀ M : CausalModel triGraph triDom,
      (triMixProb (fun _ => true)) ^ 2 - (1 / 2 : ℝ) * (1 / 2) * (1 / 2) = 569 / 6400 ∧
      (M.Pobs (fun _ => true)) ^ 2 - M.Q {0} (fun _ => true) * M.Q {1} (fun _ => true) * M.Q {2} (fun _ => true) ≤ 0) := by
  let e3 : (Bool × Bool × Bool) ≃ ObsAssign triDom :=
    { toFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      invFun := fun o => (o 0, o 1, o 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun o => by funext i; fin_cases i <;> rfl }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro obs; unfold triMixProb; split_ifs <;> norm_num
  · rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
    simp [Fintype.sum_prod_type, triMixProb, e3]; norm_num
  · intro v
    have hsum : (∑ obs ∈ Finset.univ.filter (fun obs : ObsAssign triDom => obs v = true), triMixProb obs) =
        ∑ obs : ObsAssign triDom, if obs v = true then triMixProb obs else 0 := by
      rw [Finset.sum_filter]
    rw [hsum, ← Equiv.sum_comp e3]
    fin_cases v <;> (simp [Fintype.sum_prod_type, triMixProb, e3]; norm_num)
  · intro M
    refine ⟨by simp [triMixProb]; norm_num, ?_⟩
    linarith [triangle_sem_cauchy_schwarz_bound M]

end CrossScopeAndFixing

/-! ==========================================================================
## Part 3 — Diamond Frontier: `99aacc86` Anchor-Specific 34-Buffer & `k = 11` Off-Cubic Collinearity
========================================================================== -/

section DiamondBufferAndOffCubic

private lemma prod_sub_singleton {ι : Type*} [DecidableEq ι] (a : ι)
    (f : ↥({a} : Finset ι) → ℝ) :
    (∏ i : ↥({a} : Finset ι), f i) = f ⟨a, Finset.mem_singleton_self a⟩ := by
  rw [Finset.prod_eq_single (⟨a, Finset.mem_singleton_self a⟩ : ↥({a} : Finset ι))]
  · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma prod_sub_pair {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (f : ↥({a, b} : Finset ι) → ℝ) :
    (∏ i : ↥({a, b} : Finset ι), f i) = f ⟨a, by simp⟩ * f ⟨b, by simp⟩ := by
  have h1 : (Finset.univ : Finset ↥({a, b} : Finset ι)) = {⟨a, by simp⟩, ⟨b, by simp⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  rw [h1, Finset.prod_pair (fun h => hab (Subtype.mk.inj h))]

private lemma prod_sub_triple {ι : Type*} [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ↥({a, b, c} : Finset ι) → ℝ) :
    (∏ i : ↥({a, b, c} : Finset ι), f i) = f ⟨a, by simp⟩ * f ⟨b, by simp⟩ * f ⟨c, by simp⟩ := by
  have h1 : (Finset.univ : Finset ↥({a, b, c} : Finset ι)) = {⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  rw [h1, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair (fun h => hbc (Subtype.mk.inj h))]; ring

/-- Helper: evaluate sink `W` on `b₀ ⊗ b₁ ⊗ x₂ ⊗ d₃₄` (with wire `2` optionally replaced by ghost `u₂`
when `g2 = true`), for any arbitrary 2-wire tensor `d : tw.I 3 → tw.I 4 → ℝ`! -/
def eval99Tensor (tw : SplitBoxTwin 5 F5_99aacc86)
    (W : (∀ i : Fin 5, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    (b : tw.A₂) (g2 : Bool) (d : tw.I 3 → tw.I 4 → ℝ) : ℝ :=
  ∑ y : (∀ i : Fin 5, tw.I i),
    tw.B₂Core 0 b (y 0) * tw.B₂Core 1 b (y 1) *
    (if g2 then (1 : ℝ) else tw.B₂Core 2 b (y 2)) *
    d (y 3) (y 4) *
    W (fun i =>
      if _h : i = 2 ∧ g2 = true then Sum.inr (Sum.inl b)
      else Sum.inl (y i))

/-- Note: if `g2 = true`, the sum over `y 2` in `eval99Tensor` sums over `tw.I 2` with weight `1`,
which we avoid by indexing ONLY the non-ghost wires `y0, y1, y3, y4` (and `y2` when `g2 = false`)! -/
def eval99Core (tw : SplitBoxTwin 5 F5_99aacc86)
    (W : (∀ i : Fin 5, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    (b : tw.A₂) (d : tw.I 3 → tw.I 4 → ℝ) : ℝ :=
  ∑ y0 : tw.I 0, ∑ y1 : tw.I 1, ∑ y2 : tw.I 2, ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
    tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 * d y3 y4 *
    W (fun i => match i with
      | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
      | 3 => Sum.inl y3 | 4 => Sum.inl y4)

def eval99Ghost2 (tw : SplitBoxTwin 5 F5_99aacc86)
    (W : (∀ i : Fin 5, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    (b : tw.A₂) (d : tw.I 3 → tw.I 4 → ℝ) : ℝ :=
  ∑ y0 : tw.I 0, ∑ y1 : tw.I 1, ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
    tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * d y3 y4 *
    W (fun i => match i with
      | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
      | 3 => Sum.inl y3 | 4 => Sum.inl y4)

/-- **HEADLINE THEOREM 3A (`f99aacc86_one_ghost_residual`):**
For ANY `SplitBoxTwin` of `99aacc86`, ANY model-2 anchor `b`, and ANY 2-wire tensor `d ∈ A₃₄ = span_a (a₃ ⊗ a₄)`,
the 5-step path `+v34, +u012, -u0, -v34, -u1` proves the exact one-ghost wire-2 residual identity:
`(W₁ - W₂)(b₀ ⊗ b₁ ⊗ b₂ ⊗ d) = W₂(b₀ ⊗ b₁ ⊗ u_{2,b} ⊗ d) - W₂(b₀ ⊗ b₁ ⊗ b₂ ⊗ d)`! -/
theorem f99aacc86_one_ghost_residual (tw : SplitBoxTwin 5 F5_99aacc86)
    (b : tw.A₂) (c : tw.A₁ → ℝ) :
    let d : tw.I 3 → tw.I 4 → ℝ := fun y3 y4 => ∑ a : tw.A₁, c a * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4)
    eval99Core tw tw.W₁ b d = eval99Ghost2 tw tw.W₂ b d := by
  intro d
  -- Membership of the 5 observed subsets `{3,4}, {0,1,2}, {0}, {1}` in `F5_99aacc86`!
  have h34 : ({3, 4} : Finset (Fin 5)) ∈ F5_99aacc86 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h012 : ({0, 1, 2} : Finset (Fin 5)) ∈ F5_99aacc86 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h0 : ({0} : Finset (Fin 5)) ∈ F5_99aacc86 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h1 : ({1} : Finset (Fin 5)) ∈ F5_99aacc86 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  -- Linearity reduces to a single model-1 anchor `a : tw.A₁`!
  have hLin : ∀ (a : tw.A₁),
      eval99Core tw tw.W₁ b (fun y3 y4 => tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) =
      eval99Ghost2 tw tw.W₂ b (fun y3 y4 => tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) := by
    intro a
    -- Step 1 (`+v34`): apply `tw.hX₁ {3,4} a` on `(y0, y1, y2)`!
    have hS1 : eval99Core tw tw.W₁ b (fun y3 y4 => tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) =
        ∑ y0 : tw.I 0, ∑ y1 : tw.I 1, ∑ y2 : tw.I 2,
          tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
            | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a)) := by
      unfold eval99Core
      apply Finset.sum_congr rfl; intro y0 _
      apply Finset.sum_congr rfl; intro y1 _
      apply Finset.sum_congr rfl; intro y2 _
      have hX := tw.hX₁ {3, 4} h34 a (fun i => match i.val with
        | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
        | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a))
      let e34 : (tw.I 3 × tw.I 4) ≃ (∀ i : ({3, 4} : Finset (Fin 5)), tw.I i) :=
        { toFun := fun p i => match i with
            | ⟨3, _⟩ => p.1 | ⟨4, _⟩ => p.2
            | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ => absurd h (by decide)
          invFun := fun f => (f ⟨3, by decide⟩, f ⟨4, by decide⟩)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
      rw [← Equiv.sum_comp e34, Fintype.sum_prod_type] at hX
      have hX' : (∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
          (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
            | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
            | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a)) := by
        convert hX using 1
        · apply Finset.sum_congr rfl; intro y3 _
          apply Finset.sum_congr rfl; intro y4 _
          congr 1
          · rw [prod_sub_pair (by decide : (3 : Fin 5) ≠ 4)]; rfl
          · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
        · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
      calc (∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
            tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 *
              (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
              tw.W₁ (fun i => match i with
                | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
                | 3 => Sum.inl y3 | 4 => Sum.inl y4))
          = tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 *
              ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
                (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
                tw.W₁ (fun i => match i with
                  | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
                  | 3 => Sum.inl y3 | 4 => Sum.inl y4) := by
            simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y3 _
            apply Finset.sum_congr rfl; intro y4 _; ring
        _ = _ := by rw [hX']
    -- Step 2 (`+u012`): apply `tw.hX₂ {0,1,2} b` on `(v₃(a), v₄(a))` → `W₁(u₀(b), u₁(b), u₂(b), v₃(a), v₄(a))`!
    have hS2 : (∑ y0 : tw.I 0, ∑ y1 : tw.I 1, ∑ y2 : tw.I 2,
          tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
            | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a))) =
        tw.W₁ (fun i => match i with
          | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
          | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a)) := by
      have hX := (tw.hX₂ {0, 1, 2} h012 b (fun i => match i.val with
        | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
        | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a))).symm
      let e012 : (tw.I 0 × tw.I 1 × tw.I 2) ≃ (∀ i : ({0, 1, 2} : Finset (Fin 5)), tw.I i) :=
        { toFun := fun p i => match i with
            | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
            | ⟨3, h⟩ | ⟨4, h⟩ => absurd h (by decide)
          invFun := fun f => (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
      rw [← Equiv.sum_comp e012, Fintype.sum_prod_type] at hX
      simp_rw [Fintype.sum_prod_type] at hX
      convert hX using 1
      · apply Finset.sum_congr rfl; intro y0 _
        apply Finset.sum_congr rfl; intro y1 _
        apply Finset.sum_congr rfl; intro y2 _
        congr 1
        · rw [prod_sub_triple (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide)]; rfl
        · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
      · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
    -- Step 3 (`-u0`): reverse `tw.hX₂ {0} b` → `∑ y0, b₀(y0) * W₂(y0, u₁(b), u₂(b), v₃(a), v₄(a))`!
    have hS3 : tw.W₁ (fun i => match i with
          | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
          | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a)) =
        ∑ y0 : tw.I 0, tw.B₂Core 0 b y0 *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a)) := by
      have hX := tw.hX₂ {0} h0 b (fun i => match i.val with
        | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
        | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a))
      let e0 : tw.I 0 ≃ (∀ i : ({0} : Finset (Fin 5)), tw.I i) :=
        { toFun := fun y i => match i with | ⟨0, _⟩ => y | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ => absurd h (by decide)
          invFun := fun f => f ⟨0, by decide⟩
          left_inv := fun _ => rfl
          right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
      rw [← Equiv.sum_comp e0] at hX
      convert hX using 1
      · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
      · apply Finset.sum_congr rfl; intro y0 _
        congr 1
        · rw [prod_sub_singleton]; rfl
        · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
    -- Step 4 (`-v34`): reverse `tw.hX₁ {3,4} a` → `∑ y0, y3, y4, b₀(y0) a₃(y3) a₄(y4) * W₁(y0, u₁(b), u₂(b), y3, y4)`!
    have hS4 : (∑ y0 : tw.I 0, tw.B₂Core 0 b y0 *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a))) =
        ∑ y0 : tw.I 0, ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
          tw.B₂Core 0 b y0 * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inl y4) := by
      apply Finset.sum_congr rfl; intro y0 _
      have hX := (tw.hX₁ {3, 4} h34 a (fun i => match i.val with
        | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
        | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a))).symm
      let e34 : (tw.I 3 × tw.I 4) ≃ (∀ i : ({3, 4} : Finset (Fin 5)), tw.I i) :=
        { toFun := fun p i => match i with
            | ⟨3, _⟩ => p.1 | ⟨4, _⟩ => p.2
            | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ => absurd h (by decide)
          invFun := fun f => (f ⟨3, by decide⟩, f ⟨4, by decide⟩)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
      rw [← Equiv.sum_comp e34, Fintype.sum_prod_type] at hX
      have hX' : tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inr (Sum.inr a) | 4 => Sum.inr (Sum.inr a)) =
          ∑ y3 : tw.I 3, ∑ y4 : tw.I 4, (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
            tw.W₁ (fun i => match i with
              | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
              | 3 => Sum.inl y3 | 4 => Sum.inl y4) := by
        convert hX using 1
        · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
        · apply Finset.sum_congr rfl; intro y3 _
          apply Finset.sum_congr rfl; intro y4 _
          congr 1
          · rw [prod_sub_pair (by decide : (3 : Fin 5) ≠ 4)]; rfl
          · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
      rw [hX', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y3 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y4 _; ring
    -- Step 5 (`-u1`): reverse `tw.hX₂ {1} b` → `eval99Ghost2 tw tw.W₂ b (a₃ ⊗ a₄)`!
    have hS5 : (∑ y0 : tw.I 0, ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
          tw.B₂Core 0 b y0 * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
        eval99Ghost2 tw tw.W₂ b (fun y3 y4 => tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) := by
      unfold eval99Ghost2
      apply Finset.sum_congr rfl; intro y0 _
      have h1 : ∀ (y3 : tw.I 3) (y4 : tw.I 4),
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inl y4) =
          ∑ y1 : tw.I 1, tw.B₂Core 1 b y1 *
            tw.W₂ (fun i => match i with
              | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
              | 3 => Sum.inl y3 | 4 => Sum.inl y4) := by
        intro y3 y4
        have hX := tw.hX₂ {1} h1 b (fun i => match i.val with
          | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
          | 3 => Sum.inl y3 | 4 => Sum.inl y4)
        let e1 : tw.I 1 ≃ (∀ i : ({1} : Finset (Fin 5)), tw.I i) :=
          { toFun := fun y i => match i with | ⟨1, _⟩ => y | ⟨0, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ => absurd h (by decide)
            invFun := fun f => f ⟨1, by decide⟩
            left_inv := fun _ => rfl
            right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
        rw [← Equiv.sum_comp e1] at hX
        convert hX using 1
        · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
        · apply Finset.sum_congr rfl; intro y1 _
          congr 1
          · rw [prod_sub_singleton]; rfl
          · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
      simp_rw [h1, Finset.mul_sum]
      have hcomm : ∀ (y3 : tw.I 3),
          (∑ y4 : tw.I 4, ∑ y1 : tw.I 1,
            tw.B₂Core 0 b y0 * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
              (tw.B₂Core 1 b y1 * tw.W₂ (fun i => match i with
                | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
                | 3 => Sum.inl y3 | 4 => Sum.inl y4))) =
          ∑ y1 : tw.I 1, ∑ y4 : tw.I 4,
            tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
              tw.W₂ (fun i => match i with
                | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
                | 3 => Sum.inl y3 | 4 => Sum.inl y4) := fun y3 => by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y1 _
        apply Finset.sum_congr rfl; intro y4 _; ring
      simp_rw [hcomm]
      rw [Finset.sum_comm]
    exact hS1.trans (hS2.trans (hS3.trans (hS4.trans hS5)))
  -- Sum `c a * hLin a` over `a : tw.A₁`!
  have hL : eval99Core tw tw.W₁ b d =
      ∑ a : tw.A₁, c a * eval99Core tw tw.W₁ b (fun y3 y4 => tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) := by
    unfold eval99Core d
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have h4 : ∀ y0 y1 y2 y3 y4 a,
        tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 *
          (c a * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4)) *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2 | 3 => Sum.inl y3 | 4 => Sum.inl y4) =
        c a * (tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 *
          (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2 | 3 => Sum.inl y3 | 4 => Sum.inl y4)) :=
      fun _ _ _ _ _ _ => by ring
    simp_rw [h4]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y2; arg 2; ext y3; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y2; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hR : eval99Ghost2 tw tw.W₂ b d =
      ∑ a : tw.A₁, c a * eval99Ghost2 tw tw.W₂ b (fun y3 y4 => tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) := by
    unfold eval99Ghost2 d
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have h4 : ∀ y0 y1 y3 y4 a,
        tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 *
          (c a * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4)) *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b) | 3 => Sum.inl y3 | 4 => Sum.inl y4) =
        c a * (tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 *
          (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4) *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b) | 3 => Sum.inl y3 | 4 => Sum.inl y4)) :=
      fun _ _ _ _ _ => by ring
    simp_rw [h4]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y3; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hL, hR]
  exact Finset.sum_congr rfl (fun a _ => by rw [hLin a])

/-- Ghost cancellation on the tangent space `T_b = b₃ ⊗ V₄ + V₃ ⊗ b₄` for `99aacc86`:
using `+u13, -u123` on `b₃ ⊗ V₄` and `+u04, -u024` on `V₃ ⊗ b₄`, `eval99Ghost2 tw.W₂ b d = eval99Core tw.W₂ b d`! -/
lemma f99aacc86_ghost2_eq_core_of_tangent (tw : SplitBoxTwin 5 F5_99aacc86) (b : tw.A₂)
    (v4 : tw.I 4 → ℝ) (v3 : tw.I 3 → ℝ) :
    let d : tw.I 3 → tw.I 4 → ℝ := fun y3 y4 => tw.B₂Core 3 b y3 * v4 y4 + v3 y3 * tw.B₂Core 4 b y4
    eval99Ghost2 tw tw.W₂ b d = eval99Core tw tw.W₂ b d := by
  intro d
  have h13 : ({1, 3} : Finset (Fin 5)) ∈ F5_99aacc86 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h123 : ({1, 2, 3} : Finset (Fin 5)) ∈ F5_99aacc86 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h04 : ({0, 4} : Finset (Fin 5)) ∈ F5_99aacc86 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h024 : ({0, 2, 4} : Finset (Fin 5)) ∈ F5_99aacc86 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  -- Part A: `b₃ ⊗ v₄` via `+u13, -u123`!
  have hPartA : eval99Ghost2 tw tw.W₂ b (fun y3 y4 => tw.B₂Core 3 b y3 * v4 y4) =
      eval99Core tw tw.W₂ b (fun y3 y4 => tw.B₂Core 3 b y3 * v4 y4) := by
    unfold eval99Ghost2 eval99Core
    apply Finset.sum_congr rfl; intro y0 _
    -- Pull out `y4` on both sides
    have hL : (∑ y1 : tw.I 1, ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
          tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * (tw.B₂Core 3 b y3 * v4 y4) *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
        ∑ y4 : tw.I 4, tw.B₂Core 0 b y0 * v4 y4 *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inr (Sum.inl b) | 4 => Sum.inl y4) := by
      conv_lhs => arg 2; ext y1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y4 _
      have hX := (tw.hX₂ {1, 3} h13 b (fun i => match i.val with
        | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
        | 3 => Sum.inr (Sum.inl b) | 4 => Sum.inl y4)).symm
      let e13 : (tw.I 1 × tw.I 3) ≃ (∀ i : ({1, 3} : Finset (Fin 5)), tw.I i) :=
        { toFun := fun p i => match i with
            | ⟨1, _⟩ => p.1 | ⟨3, _⟩ => p.2
            | ⟨0, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide)
          invFun := fun f => (f ⟨1, by decide⟩, f ⟨3, by decide⟩)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
      rw [← Equiv.sum_comp e13, Fintype.sum_prod_type] at hX
      have hX' : (∑ y1 : tw.I 1, ∑ y3 : tw.I 3, (tw.B₂Core 1 b y1 * tw.B₂Core 3 b y3) *
            tw.W₂ (fun i => match i with
              | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
              | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inr (Sum.inl b) | 4 => Sum.inl y4) := by
        convert hX using 1
        · apply Finset.sum_congr rfl; intro y1 _
          apply Finset.sum_congr rfl; intro y3 _
          congr 1
          · rw [prod_sub_pair (by decide : (1 : Fin 5) ≠ 3)]; rfl
          · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
        · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
      rw [← hX', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y3 _; ring
    have hR : (∑ y1 : tw.I 1, ∑ y2 : tw.I 2, ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
          tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 * (tw.B₂Core 3 b y3 * v4 y4) *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
            | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
        ∑ y4 : tw.I 4, tw.B₂Core 0 b y0 * v4 y4 *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inr (Sum.inl b) | 4 => Sum.inl y4) := by
      conv_lhs => arg 2; ext y1; arg 2; ext y2; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y4 _
      have hX := (tw.hX₂ {1, 2, 3} h123 b (fun i => match i.val with
        | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
        | 3 => Sum.inr (Sum.inl b) | 4 => Sum.inl y4)).symm
      let e123 : (tw.I 1 × tw.I 2 × tw.I 3) ≃ (∀ i : ({1, 2, 3} : Finset (Fin 5)), tw.I i) :=
        { toFun := fun p i => match i with
            | ⟨1, _⟩ => p.1 | ⟨2, _⟩ => p.2.1 | ⟨3, _⟩ => p.2.2
            | ⟨0, h⟩ | ⟨4, h⟩ => absurd h (by decide)
          invFun := fun f => (f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
      rw [← Equiv.sum_comp e123, Fintype.sum_prod_type] at hX
      simp_rw [Fintype.sum_prod_type] at hX
      have hX' : (∑ y1 : tw.I 1, ∑ y2 : tw.I 2, ∑ y3 : tw.I 3,
            (tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 * tw.B₂Core 3 b y3) *
            tw.W₂ (fun i => match i with
              | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
              | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
          tw.W₁ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inr (Sum.inl b) | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inr (Sum.inl b) | 4 => Sum.inl y4) := by
        convert hX using 1
        · apply Finset.sum_congr rfl; intro y1 _
          apply Finset.sum_congr rfl; intro y2 _
          apply Finset.sum_congr rfl; intro y3 _
          congr 1
          · rw [prod_sub_triple (by decide : (1 : Fin 5) ≠ 2) (by decide) (by decide)]; rfl
          · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
        · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
      rw [← hX', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y2 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y3 _; ring
    rw [hL, hR]
  -- Part B: `v₃ ⊗ b₄` via `+u04, -u024`!
  have hPartB : eval99Ghost2 tw tw.W₂ b (fun y3 y4 => v3 y3 * tw.B₂Core 4 b y4) =
      eval99Core tw tw.W₂ b (fun y3 y4 => v3 y3 * tw.B₂Core 4 b y4) := by
    unfold eval99Ghost2 eval99Core
    -- Move `y1` and `y3` to the outside!
    have hL : (∑ y0 : tw.I 0, ∑ y1 : tw.I 1, ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
          tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * (v3 y3 * tw.B₂Core 4 b y4) *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
        ∑ y1 : tw.I 1, ∑ y3 : tw.I 3, tw.B₂Core 1 b y1 * v3 y3 *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inr (Sum.inl b)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y3 _
      have hX := (tw.hX₂ {0, 4} h04 b (fun i => match i.val with
        | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
        | 3 => Sum.inl y3 | 4 => Sum.inr (Sum.inl b))).symm
      let e04 : (tw.I 0 × tw.I 4) ≃ (∀ i : ({0, 4} : Finset (Fin 5)), tw.I i) :=
        { toFun := fun p i => match i with
            | ⟨0, _⟩ => p.1 | ⟨4, _⟩ => p.2
            | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ => absurd h (by decide)
          invFun := fun f => (f ⟨0, by decide⟩, f ⟨4, by decide⟩)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
      rw [← Equiv.sum_comp e04, Fintype.sum_prod_type] at hX
      have hX' : (∑ y0 : tw.I 0, ∑ y4 : tw.I 4, (tw.B₂Core 0 b y0 * tw.B₂Core 4 b y4) *
            tw.W₂ (fun i => match i with
              | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
              | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
          tw.W₁ (fun i => match i with
            | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inr (Sum.inl b)) := by
        convert hX using 1
        · apply Finset.sum_congr rfl; intro y0 _
          apply Finset.sum_congr rfl; intro y4 _
          congr 1
          · rw [prod_sub_pair (by decide : (0 : Fin 5) ≠ 4)]; rfl
          · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
        · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
      rw [← hX', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y0 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y4 _; ring
    have hR : (∑ y0 : tw.I 0, ∑ y1 : tw.I 1, ∑ y2 : tw.I 2, ∑ y3 : tw.I 3, ∑ y4 : tw.I 4,
          tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 * (v3 y3 * tw.B₂Core 4 b y4) *
          tw.W₂ (fun i => match i with
            | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
            | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
        ∑ y1 : tw.I 1, ∑ y3 : tw.I 3, tw.B₂Core 1 b y1 * v3 y3 *
          tw.W₁ (fun i => match i with
            | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inr (Sum.inl b)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y1 _
      conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y3 _
      have hX := (tw.hX₂ {0, 2, 4} h024 b (fun i => match i.val with
        | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
        | 3 => Sum.inl y3 | 4 => Sum.inr (Sum.inl b))).symm
      let e024 : (tw.I 0 × tw.I 2 × tw.I 4) ≃ (∀ i : ({0, 2, 4} : Finset (Fin 5)), tw.I i) :=
        { toFun := fun p i => match i with
            | ⟨0, _⟩ => p.1 | ⟨2, _⟩ => p.2.1 | ⟨4, _⟩ => p.2.2
            | ⟨1, h⟩ | ⟨3, h⟩ => absurd h (by decide)
          invFun := fun f => (f ⟨0, by decide⟩, f ⟨2, by decide⟩, f ⟨4, by decide⟩)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun f => by funext ⟨i, hi⟩; fin_cases i <;> first | exact absurd hi (by decide) | rfl }
      rw [← Equiv.sum_comp e024, Fintype.sum_prod_type] at hX
      simp_rw [Fintype.sum_prod_type] at hX
      have hX' : (∑ y0 : tw.I 0, ∑ y2 : tw.I 2, ∑ y4 : tw.I 4,
            (tw.B₂Core 0 b y0 * tw.B₂Core 2 b y2 * tw.B₂Core 4 b y4) *
            tw.W₂ (fun i => match i with
              | 0 => Sum.inl y0 | 1 => Sum.inl y1 | 2 => Sum.inl y2
              | 3 => Sum.inl y3 | 4 => Sum.inl y4)) =
          tw.W₁ (fun i => match i with
            | 0 => Sum.inr (Sum.inl b) | 1 => Sum.inl y1 | 2 => Sum.inr (Sum.inl b)
            | 3 => Sum.inl y3 | 4 => Sum.inr (Sum.inl b)) := by
        convert hX using 1
        · apply Finset.sum_congr rfl; intro y0 _
          apply Finset.sum_congr rfl; intro y2 _
          apply Finset.sum_congr rfl; intro y4 _
          congr 1
          · rw [prod_sub_triple (by decide : (0 : Fin 5) ≠ 2) (by decide) (by decide)]; rfl
          · apply congrArg tw.W₂; funext i; fin_cases i <;> rfl
        · apply congrArg tw.W₁; funext i; fin_cases i <;> rfl
      rw [← hX', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y0 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y2 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y4 _; ring
    rw [hL, hR]
  -- Add Part A and Part B by linearity!
  have hAddG : eval99Ghost2 tw tw.W₂ b d =
      eval99Ghost2 tw tw.W₂ b (fun y3 y4 => tw.B₂Core 3 b y3 * v4 y4) +
      eval99Ghost2 tw tw.W₂ b (fun y3 y4 => v3 y3 * tw.B₂Core 4 b y4) := by
    unfold eval99Ghost2 d
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  have hAddC : eval99Core tw tw.W₂ b d =
      eval99Core tw tw.W₂ b (fun y3 y4 => tw.B₂Core 3 b y3 * v4 y4) +
      eval99Core tw tw.W₂ b (fun y3 y4 => v3 y3 * tw.B₂Core 4 b y4) := by
    unfold eval99Core d
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  rw [hAddG, hAddC, hPartA, hPartB]

/-- **HEADLINE THEOREM 3B (`f99aacc86_anchor_specific_34_buffer`):**
No `SplitBoxTwin` of `99aacc86` can have its common root `K` lying in
`∑_b (b₀ ⊗ b₁ ⊗ b₂) ⊗ (A₃₄ ∩ (b₃ ⊗ V₄ + V₃ ⊗ b₄))` (anchor-specific 34-buffers, NO rank hypothesis)! -/
theorem f99aacc86_anchor_specific_34_buffer (tw : SplitBoxTwin 5 F5_99aacc86)
    (c : tw.A₂ → tw.A₁ → ℝ) (v4 : tw.A₂ → tw.I 4 → ℝ) (v3 : tw.A₂ → tw.I 3 → ℝ)
    (hBufEq : ∀ b y3 y4,
      (∑ a : tw.A₁, c b a * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4)) =
      tw.B₂Core 3 b y3 * v4 b y4 + v3 b y3 * tw.B₂Core 4 b y4)
    (hRoot : ∀ y : (∀ i : Fin 5, tw.I i),
      (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 5, tw.B₁Core i a (y i)) =
      ∑ b : tw.A₂, tw.B₂Core 0 b (y 0) * tw.B₂Core 1 b (y 1) * tw.B₂Core 2 b (y 2) *
        (∑ a : tw.A₁, c b a * (tw.B₁Core 3 a (y 3) * tw.B₁Core 4 a (y 4)))) :
    False := by
  let d (b : tw.A₂) : tw.I 3 → tw.I 4 → ℝ :=
    fun y3 y4 => ∑ a : tw.A₁, c b a * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4)
  have hPerB : ∀ b : tw.A₂, eval99Core tw tw.W₁ b (d b) = eval99Core tw tw.W₂ b (d b) := by
    intro b
    have h1 := f99aacc86_one_ghost_residual tw b (c b)
    have hdeq : d b = fun y3 y4 => tw.B₂Core 3 b y3 * v4 b y4 + v3 b y3 * tw.B₂Core 4 b y4 := by
      funext y3 y4; exact hBufEq b y3 y4
    calc eval99Core tw tw.W₁ b (d b)
        = eval99Ghost2 tw tw.W₂ b (d b) := h1
      _ = eval99Ghost2 tw tw.W₂ b (fun y3 y4 => tw.B₂Core 3 b y3 * v4 b y4 + v3 b y3 * tw.B₂Core 4 b y4) := by
          rw [hdeq]
      _ = eval99Core tw tw.W₂ b (fun y3 y4 => tw.B₂Core 3 b y3 * v4 b y4 + v3 b y3 * tw.B₂Core 4 b y4) :=
          f99aacc86_ghost2_eq_core_of_tangent tw b (v4 b) (v3 b)
      _ = eval99Core tw tw.W₂ b (d b) := by rw [← hdeq]
  let e5 : (tw.I 0 × tw.I 1 × tw.I 2 × tw.I 3 × tw.I 4) ≃ (∀ i : Fin 5, tw.I i) :=
    { toFun := fun p i => match i with
        | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2.1 | 4 => p.2.2.2.2
      invFun := fun y => (y 0, y 1, y 2, y 3, y 4)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  have hEvalSum : ∀ (W : (∀ i : Fin 5, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ),
      (∑ y : (∀ i : Fin 5, tw.I i),
        (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 5, tw.B₁Core i a (y i)) * W (fun i => Sum.inl (y i))) =
      ∑ b : tw.A₂, eval99Core tw W b (d b) := by
    intro W
    simp_rw [hRoot]
    rw [← Equiv.sum_comp e5, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y2; arg 2; ext y3; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y2; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    unfold eval99Core
    apply Finset.sum_congr rfl; intro y0 _
    apply Finset.sum_congr rfl; intro y1 _
    apply Finset.sum_congr rfl; intro y2 _
    apply Finset.sum_congr rfl; intro y3 _
    apply Finset.sum_congr rfl; intro y4 _
    congr 1; apply congrArg W; funext i; fin_cases i <;> rfl
  apply tw.hT
  rw [hEvalSum tw.W₁]
  have hR : (∑ y : (∀ i : Fin 5, tw.I i),
      (∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 5, tw.B₂Core i b (y i)) * tw.W₂ (fun i => Sum.inl (y i))) =
      ∑ b : tw.A₂, eval99Core tw tw.W₂ b (d b) := by
    rw [← hEvalSum tw.W₂]
    apply Finset.sum_congr rfl; intro y _
    rw [tw.hK y]
  rw [hR]
  exact Finset.sum_congr rfl (fun b _ => hPerB b)

/-! ### 3b. Complete-Multipartite Matching & Any-Rank Off-Cubic Collinearity for `k = 11 {3,7,10}` -/

/-- Complete-multipartite pairing lemma: any finite set `S` colored by `col : α → κ` with
`|S| ≤ 2 * B` and every color class of size `≤ B` can be covered by at most `B` subsets of size
`1` or `2`, where every pair has distinct colors! (Elementary greedy induction on `B`!) -/
lemma multipartite_pair_cover {α κ : Type*} [DecidableEq α] [DecidableEq κ] :
    ∀ (B : ℕ) (S : Finset α) (col : α → κ),
      S.card ≤ 2 * B →
      (∀ c : κ, (S.filter (fun x => col x = c)).card ≤ B) →
      ∃ L : List (Finset α),
        L.length ≤ B ∧
        (∀ x ∈ S, ∃ P ∈ L, x ∈ P) ∧
        (∀ P ∈ L, P ⊆ S ∧ 1 ≤ P.card ∧ P.card ≤ 2 ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → col x ≠ col y) := by
  intro B
  induction B with
  | zero =>
    intro S _ hCard _
    have hE : S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨[], le_rfl, fun x hx => absurd (hE ▸ hx) (Finset.notMem_empty x), fun _ h => nomatch h⟩
  | succ B ih =>
    intro S col hCard hCol
    by_cases hEmpty : S = ∅
    · exact ⟨[], Nat.zero_le _, fun x hx => absurd (hEmpty ▸ hx) (Finset.notMem_empty x), fun _ h => nomatch h⟩
    · have hNE : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      -- Check if all of `S` has a single color!
      by_cases hMono : ∃ c : κ, ∀ x ∈ S, col x = c
      · rcases hMono with ⟨c, hc⟩
        rcases hNE with ⟨x₀, hx₀⟩
        let S' := S.erase x₀
        have hS'card : S'.card ≤ B := by
          have h1 : S.filter (fun x => col x = c) = S := Finset.filter_true_of_mem (fun x hx => hc x hx)
          have h2 := hCol c
          rw [h1] at h2
          rw [Finset.card_erase_of_mem hx₀]; omega
        rcases ih S' col (by omega) (fun c' => le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hS'card) with
          ⟨L, hLlen, hLcov, hLprop⟩
        refine ⟨{x₀} :: L, by simp; omega, ?_, ?_⟩
        · intro x hx
          by_cases hxx : x = x₀
          · exact ⟨{x₀}, List.mem_cons_self, by simp [hxx]⟩
          · rcases hLcov x (Finset.mem_erase.mpr ⟨hxx, hx⟩) with ⟨P, hPL, hxP⟩
            exact ⟨P, List.mem_cons_of_mem _ hPL, hxP⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPL
          · refine ⟨Finset.singleton_subset_iff.mpr hx₀, by simp, by simp, fun x hx y hy hne => ?_⟩
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne; exact absurd rfl hne
          · rcases hLprop P hPL with ⟨hSub, h1, h2, hdiff⟩
            exact ⟨Finset.Subset.trans hSub (Finset.erase_subset x₀ S), h1, h2, hdiff⟩
      · -- At least 2 distinct colors in `S`! Pick `x₀` in a color class of MAXIMUM size, and `y₀` of a DIFFERENT color!
        let cols := S.image col
        have hColsNE : cols.Nonempty := hNE.image col
        rcases Finset.exists_max_image cols (fun c => (S.filter (fun x => col x = c)).card) hColsNE with
          ⟨c₁, hc₁, hMax⟩
        rcases Finset.mem_image.mp hc₁ with ⟨x₀, hx₀, hcx₀⟩
        have hOther : ∃ y₀ ∈ S, col y₀ ≠ c₁ := by
          by_contra hno; push Not at hno; exact hMono ⟨c₁, hno⟩
        rcases hOther with ⟨y₀, hy₀, hcy₀⟩
        have hxy : x₀ ≠ y₀ := fun h => hcy₀ (h ▸ hcx₀)
        let S' := (S.erase x₀).erase y₀
        have hy₀In : y₀ ∈ S.erase x₀ := Finset.mem_erase.mpr ⟨hxy.symm, hy₀⟩
        have hS'card : S'.card ≤ 2 * B := by
          rw [Finset.card_erase_of_mem hy₀In, Finset.card_erase_of_mem hx₀]; omega
        have hS'col : ∀ c : κ, (S'.filter (fun x => col x = c)).card ≤ B := by
          intro c
          by_cases hc : c = c₁
          · have hsub : S'.filter (fun x => col x = c) ⊆ (S.filter (fun x => col x = c)).erase x₀ := by
              intro z hz
              have hz' := Finset.mem_filter.mp hz
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz'.1).2).1,
                Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz'.1).2).2, hz'.2⟩⟩
            have hle := Finset.card_le_card hsub
            have hxIn : x₀ ∈ S.filter (fun x => col x = c) := Finset.mem_filter.mpr ⟨hx₀, hcx₀.trans hc.symm⟩
            rw [Finset.card_erase_of_mem hxIn] at hle
            have := hCol c; omega
          · by_cases hcy : c = col y₀
            · have hsub : S'.filter (fun x => col x = c) ⊆ (S.filter (fun x => col x = c)).erase y₀ := by
                intro z hz
                have hz' := Finset.mem_filter.mp hz
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz'.1).1,
                  Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz'.1).2).2, hz'.2⟩⟩
              have hle := Finset.card_le_card hsub
              have hyIn : y₀ ∈ S.filter (fun x => col x = c) := Finset.mem_filter.mpr ⟨hy₀, hcy.symm⟩
              rw [Finset.card_erase_of_mem hyIn] at hle
              have := hCol c; omega
            · -- Color `c` differs from both `c₁` and `col y₀`; if its size were `B + 1`, then `c₁` also had size `B + 1`,
              -- plus `y₀` gives `|S| ≥ (B + 1) + (B + 1) + 1 = 2B + 3 > 2B + 2`, contradiction!
              have hsub : S'.filter (fun x => col x = c) ⊆ S.filter (fun x => col x = c) :=
                Finset.filter_subset_filter _ (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
              have hle := Finset.card_le_card hsub
              by_cases hEmptyC : (S.filter (fun x => col x = c)).card = 0
              · omega
              · have hcIn : c ∈ cols := by
                  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hEmptyC) with ⟨z, hz⟩
                  exact Finset.mem_image.mpr ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
                have hcLeMax : (S.filter (fun x => col x = c)).card ≤ (S.filter (fun x => col x = c₁)).card :=
                  hMax c hcIn
                have hDisj3 : (S.filter (fun x => col x = c₁)).card + (S.filter (fun x => col x = c)).card + 1 ≤ S.card := by
                  have h12 : Disjoint (S.filter (fun x => col x = c₁)) (S.filter (fun x => col x = c)) := by
                    rw [Finset.disjoint_left]; intro z hz1 hz2
                    exact hc ((Finset.mem_filter.mp hz2).2.symm.trans (Finset.mem_filter.mp hz1).2)
                  have hyNot : y₀ ∉ S.filter (fun x => col x = c₁) ∪ S.filter (fun x => col x = c) := by
                    simp [hcy₀, Ne.symm hcy]
                  have hUsub : insert y₀ (S.filter (fun x => col x = c₁) ∪ S.filter (fun x => col x = c)) ⊆ S := by
                    intro z hz
                    rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact hy₀
                    · rcases Finset.mem_union.mp hz' with h1 | h2
                      · exact (Finset.mem_filter.mp h1).1
                      · exact (Finset.mem_filter.mp h2).1
                  have := Finset.card_le_card hUsub
                  rw [Finset.card_insert_of_notMem hyNot, Finset.card_union_of_disjoint h12] at this
                  omega
                omega
        rcases ih S' col hS'card hS'col with ⟨L, hLlen, hLcov, hLprop⟩
        refine ⟨{x₀, y₀} :: L, by simp; omega, ?_, ?_⟩
        · intro x hx
          by_cases h1 : x = x₀
          · exact ⟨{x₀, y₀}, List.mem_cons_self, by simp [h1]⟩
          · by_cases h2 : x = y₀
            · exact ⟨{x₀, y₀}, List.mem_cons_self, by simp [h2]⟩
            · rcases hLcov x (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩) with ⟨P, hPL, hxP⟩
              exact ⟨P, List.mem_cons_of_mem _ hPL, hxP⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPL
          · refine ⟨by intro z hz; rcases (by simpa using hz : z = x₀ ∨ z = y₀) with rfl | rfl <;> assumption,
              by rw [Finset.card_pair hxy]; omega, by rw [Finset.card_pair hxy],
              fun a ha b hb hab => ?_⟩
            have ha' : a = x₀ ∨ a = y₀ := by simpa using ha
            have hb' : b = x₀ ∨ b = y₀ := by simpa using hb
            rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
            · exact absurd (ha1.trans hb1.symm) hab
            · rw [ha1, hb2, hcx₀]; exact hcy₀.symm
            · rw [ha2, hb1, hcx₀]; exact hcy₀
            · exact absurd (ha2.trans hb2.symm) hab
          · rcases hLprop P hPL with ⟨hSub, h1, h2, hdiff⟩
            exact ⟨Finset.Subset.trans hSub (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)),
              h1, h2, hdiff⟩

/-- Helper: given a finite-dimensional real vector space `Fin r → ℝ` and a subspace `W` not containing `v₀`,
there exists a linear functional `φ : Fin r → ℝ` vanishing on `W` with `∑ i, φ i * v₀ i ≠ 0`! -/
lemma exists_hyperplane_sep {r : ℕ} (W : Submodule ℝ (Fin r → ℝ)) (v₀ : Fin r → ℝ) (hv₀ : v₀ ∉ W) :
    ∃ φ : Fin r → ℝ, (∀ w ∈ W, (∑ i : Fin r, φ i * w i) = 0) ∧ (∑ i : Fin r, φ i * v₀ i) ≠ 0 := by
  -- Extend `W` to a complement `T`, project onto `T`, pick a coordinate where `(π_T v₀) ≠ 0`!
  rcases Submodule.exists_isCompl W with ⟨T, hWT⟩
  let πT : (Fin r → ℝ) →ₗ[ℝ] T := T.projectionOnto W hWT.symm
  have hπnz : (πT v₀).val ≠ 0 := by
    intro h0
    have hdec := (isCompl_proj_add hWT v₀).symm
    rw [h0, add_zero] at hdec
    exact hv₀ (hdec ▸ (W.projectionOnto T hWT v₀).2)
  have hexI : ∃ i₀ : Fin r, (πT v₀).val i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hπnz (funext hall)
  rcases hexI with ⟨i₀, hi₀⟩
  let φ : Fin r → ℝ := fun j => (πT (Pi.single j 1)).val i₀
  have hEval : ∀ u : Fin r → ℝ, (∑ j : Fin r, φ j * u j) = (πT u).val i₀ := by
    intro u
    have hdec : u = ∑ j : Fin r, u j • Pi.single j (1 : ℝ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have hπ : πT u = ∑ j : Fin r, u j • πT (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hdec]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_smul _ _ _)
    have hi := congrFun (congrArg Subtype.val hπ) i₀
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]; apply Finset.sum_congr rfl; intro j _; dsimp only [φ]; ring
  refine ⟨φ, fun w hw => ?_, ?_⟩
  · rw [hEval w]
    have h0 : πT w = 0 := Submodule.projectionOnto_apply_right hWT.symm ⟨w, hw⟩
    rw [h0]; rfl
  · rw [hEval v₀]; exact hi₀

open Classical in
/-- **HEADLINE THEOREM 3C (`anyRank_symPow8_linIndep_no10collinear`):**
In **ANY** finite core dimension `Fin r`, ANY `m ≤ 17` pairwise non-collinear (distinct projective
directions) nonzero vectors `v : Fin m → Fin r → ℝ` such that NO `10` lie in a 2D subspace have
**linearly independent 8th tensor powers** `fun y : Fin 8 → Fin r => ∏ t, v j (y t)`! -/
theorem anyRank_symPow8_linIndep_no10collinear {r m : ℕ} (hm : m ≤ 17)
    (v : Fin m → Fin r → ℝ) (hnz : ∀ j, v j ≠ 0)
    (hdist : ∀ i j : Fin m, i ≠ j → ∀ c : ℝ, v i ≠ c • v j)
    (hNo10 : ∀ (u w : Fin r → ℝ),
      (Finset.univ.filter (fun j : Fin m => v j ∈ Submodule.span ℝ ({u, w} : Set (Fin r → ℝ)))).card ≤ 9) :
    LinearIndependent ℝ (fun j : Fin m => fun y : (Fin 8 → Fin r) => ∏ t : Fin 8, v j (y t)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro α hsum j₀
  -- Partition `S := Finset.univ.erase j₀` (`|S| ≤ 16`) by the 2D subspace `span {v j₀, v j}`!
  let S : Finset (Fin m) := Finset.univ.erase j₀
  let col (j : Fin m) : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ ({v j₀, v j} : Set (Fin r → ℝ))
  have hScard : S.card ≤ 2 * 8 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]; omega
  have hScol : ∀ W : Submodule ℝ (Fin r → ℝ), (S.filter (fun j => col j = W)).card ≤ 8 := by
    intro W
    by_cases hE : (S.filter (fun j => col j = W)).card = 0
    · omega
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hE) with ⟨j₁, hj₁⟩
      have hWeq : W = Submodule.span ℝ ({v j₀, v j₁} : Set (Fin r → ℝ)) :=
        (Finset.mem_filter.mp hj₁).2.symm
      have hSub : insert j₀ (S.filter (fun j => col j = W)) ⊆
          Finset.univ.filter (fun j : Fin m => v j ∈ Submodule.span ℝ ({v j₀, v j₁} : Set (Fin r → ℝ))) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span (by simp)⟩
        · have hcj : col j = W := (Finset.mem_filter.mp hj').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hWeq, ← hcj]
          exact Submodule.subset_span (by simp)
      have hj0Not : j₀ ∉ S.filter (fun j => col j = W) := fun h =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hle := Finset.card_le_card hSub
      rw [Finset.card_insert_of_notMem hj0Not] at hle
      have h9 := hNo10 (v j₀) (v j₁)
      omega
  rcases multipartite_pair_cover 8 S col hScard hScol with ⟨L, hLlen, hLcov, hLprop⟩
  -- For each block `P ∈ L` (size 1 or 2 from distinct `col`-classes), `v j₀ ∉ span (v '' P)`!
  have hNotInSpan : ∀ P ∈ L, v j₀ ∉ Submodule.span ℝ ((P.image v : Finset (Fin r → ℝ)) : Set (Fin r → ℝ)) := by
    intro P hPL
    rcases hLprop P hPL with ⟨hPsub, hP1, hP2, hPdiff⟩
    by_cases hcard1 : P.card = 1
    · rcases Finset.card_eq_one.mp hcard1 with ⟨a, rfl⟩
      have hne : j₀ ≠ a := (Finset.mem_erase.mp (hPsub (Finset.mem_singleton_self a))).1.symm
      simp only [Finset.image_singleton, Finset.coe_singleton, Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩
      exact hdist j₀ a hne c hc.symm
    · have hcard2 : P.card = 2 := by omega
      rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
      have ha_ne : a ≠ j₀ := (Finset.mem_erase.mp (hPsub (by simp))).1
      have hb_ne : b ≠ j₀ := (Finset.mem_erase.mp (hPsub (by simp))).1
      have hcol_ne : col a ≠ col b := hPdiff a (by simp) b (by simp) hab
      simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
        Submodule.mem_span_pair]
      rintro ⟨ca, cb, hcomb⟩
      -- If `ca • v a + cb • v b = v j₀`: `ca = 0` contradicts `hdist j₀ b`; `cb = 0` contradicts `hdist j₀ a`;
      -- otherwise `v b ∈ span {v j₀, v a}` AND `v a ∈ span {v j₀, v b}`, so `col a = col b`, contradiction!
      by_cases hca : ca = 0
      · rw [hca, zero_smul, zero_add] at hcomb
        exact hdist j₀ b hb_ne.symm cb hcomb.symm
      · by_cases hcb : cb = 0
        · rw [hcb, zero_smul, add_zero] at hcomb
          exact hdist j₀ a ha_ne.symm ca hcomb.symm
        · apply hcol_ne
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ (rfl | rfl)
            · exact Submodule.subset_span (by simp)
            · change v a ∈ Submodule.span ℝ ({v j₀, v b} : Set (Fin r → ℝ))
              rw [Submodule.mem_span_pair]
              refine ⟨ca⁻¹, -(ca⁻¹ * cb), ?_⟩
              have h1 : ca • v a = v j₀ - cb • v b := eq_sub_of_add_eq hcomb
              calc ca⁻¹ • v j₀ + -(ca⁻¹ * cb) • v b
                  = ca⁻¹ • (v j₀ - cb • v b) := by rw [smul_sub, neg_smul, mul_smul]; abel
                _ = ca⁻¹ • (ca • v a) := by rw [h1]
                _ = v a := inv_smul_smul₀ hca (v a)
          · rw [Submodule.span_le]
            rintro _ (rfl | rfl)
            · exact Submodule.subset_span (by simp)
            · change v b ∈ Submodule.span ℝ ({v j₀, v a} : Set (Fin r → ℝ))
              rw [Submodule.mem_span_pair]
              refine ⟨cb⁻¹, -(cb⁻¹ * ca), ?_⟩
              have h1 : cb • v b = v j₀ - ca • v a := eq_sub_of_add_eq' hcomb
              calc cb⁻¹ • v j₀ + -(cb⁻¹ * ca) • v a
                  = cb⁻¹ • (v j₀ - ca • v a) := by rw [smul_sub, neg_smul, mul_smul]; abel
                _ = cb⁻¹ • (cb • v b) := by rw [h1]
                _ = v b := inv_smul_smul₀ hcb (v b)
  -- Pick 8 separating linear functionals `φ : Fin 8 → Fin r → ℝ` (padding beyond `L.length` with `v j₀`!)
  let φ : Fin 8 → Fin r → ℝ := fun t =>
    if ht : t.val < L.length then
      let P := L[t.val]
      Classical.choose (exists_hyperplane_sep
        (Submodule.span ℝ ((P.image v : Finset (Fin r → ℝ)) : Set (Fin r → ℝ)))
        (v j₀) (hNotInSpan P (List.getElem_mem ht)))
    else v j₀
  have hφ_zero : ∀ (t : Fin 8) (ht : t.val < L.length) (j : Fin m), j ∈ L[t.val] →
      (∑ i : Fin r, φ t i * v j i) = 0 := by
    intro t ht j hj
    dsimp only [φ]; simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (exists_hyperplane_sep _ (v j₀) (hNotInSpan _ (List.getElem_mem ht)))).1
      (v j) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hj)))
  have hφ_j0 : ∀ t : Fin 8, (∑ i : Fin r, φ t i * v j₀ i) ≠ 0 := by
    intro t; dsimp only [φ]
    by_cases ht : t.val < L.length
    · simp only [ht, ↓reduceDIte]
      exact (Classical.choose_spec (exists_hyperplane_sep _ (v j₀) (hNotInSpan _ (List.getElem_mem ht)))).2
    · simp only [ht, ↓reduceDIte]
      intro hsq
      have hall : ∀ i : Fin r, v j₀ i = 0 := by
        intro i
        have hle := Finset.single_le_sum (f := fun k : Fin r => v j₀ k * v j₀ k)
          (fun k _ => mul_self_nonneg (v j₀ k)) (Finset.mem_univ i)
        rw [hsq] at hle
        exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
      exact hnz j₀ (funext hall)
  -- Contract `hsum` against `fun y : Fin 8 → Fin r => ∏ t, φ t (y t)`!
  have hcontr : (∑ y : (Fin 8 → Fin r), (∏ t : Fin 8, φ t (y t)) *
      (∑ j : Fin m, α j * ∏ t : Fin 8, v j (y t))) = 0 := by
    apply Finset.sum_eq_zero; intro y _
    have hy := congrFun hsum y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
    rw [hy, mul_zero]
  have hswap : (∑ y : (Fin 8 → Fin r), (∏ t : Fin 8, φ t (y t)) *
        (∑ j : Fin m, α j * ∏ t : Fin 8, v j (y t))) =
      ∑ j : Fin m, α j * ∏ t : Fin 8, (∑ i : Fin r, φ t i * v j i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [show (∑ y : (Fin 8 → Fin r), (∏ t : Fin 8, φ t (y t)) * (α j * ∏ t : Fin 8, v j (y t))) =
        α j * ∑ y : (Fin 8 → Fin r), ∏ t : Fin 8, (φ t (y t) * v j (y t)) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.prod_mul_distrib]; ring]
    congr 1
    rw [← Fintype.prod_sum (fun t i => φ t i * v j i)]
  rw [hswap] at hcontr
  have hzero : ∀ j : Fin m, j ≠ j₀ → α j * ∏ t : Fin 8, (∑ i : Fin r, φ t i * v j i) = 0 := by
    intro j hj
    rcases hLcov j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) with ⟨P, hPL, hjP⟩
    rcases List.getElem_of_mem hPL with ⟨idx, hidx, rfl⟩
    have hprod0 : (∏ t : Fin 8, ∑ i : Fin r, φ t i * v j i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨idx, by omega⟩ : Fin 8)) (hφ_zero ⟨idx, by omega⟩ hidx j hjP)
    rw [hprod0, mul_zero]
  rw [Finset.sum_eq_single j₀ (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ j₀) h)] at hcontr
  exact (mul_eq_zero.mp hcontr).resolve_right (Finset.prod_ne_zero_iff.mpr (fun t _ => hφ_j0 t))

/-- **HEADLINE THEOREM 3D (`k11_3710_offCubic_le17_collinear`):**
On `k = 11 {3,7,10}` in **ANY** core dimension `Fin r`, for ANY wire-uniform `SplitBoxTwin` whose
distinct off-cubic contributing model-2 directions `S` satisfy `0 < |S| ≤ 17`, **ALL** directions in
`S` must lie in a single 2D subspace (collinear in projective space)! -/
theorem k11_3710_offCubic_le17_collinear {r : ℕ}
    (tw : SplitBoxTwin 11 F11_3710)
    (c₁ : tw.A₁ → Fin r → ℝ) (c₂ : tw.A₂ → Fin r → ℝ)
    (hI : tw.I = fun _ => Fin r)
    (hB₁ : ∀ (i : Fin 11) (a : tw.A₁) (y : tw.I i), tw.B₁Core i a y = c₁ a (cast (congrFun hI i) y))
    (hB₂ : ∀ (i : Fin 11) (b : tw.A₂) (y : tw.I i), tw.B₂Core i b y = c₂ b (cast (congrFun hI i) y))
    -- Distinct off-cubic contributing directions `v : Fin m → Fin r → ℝ` (`1 ≤ m ≤ 17`) with nonzero
    -- net weights `q : Fin m → ℝ`, separated from model-1's cubic span by a cubic form `f : (Fin 3 → Fin r) → ℝ`
    {m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ 17)
    (v : Fin m → Fin r → ℝ) (hnz : ∀ j, v j ≠ 0)
    (hdist : ∀ i j : Fin m, i ≠ j → ∀ lam : ℝ, v i ≠ lam • v j)
    (q : Fin m → ℝ) (hq_nz : ∀ j, q j ≠ 0)
    (f : (Fin 3 → Fin r) → ℝ)
    (hf_ann1 : ∀ a : tw.A₁, (∑ z : (Fin 3 → Fin r), f z * ∏ t : Fin 3, c₁ a (z t)) = 0)
    (hf_off2 : ∀ j : Fin m, (∑ z : (Fin 3 → Fin r), f z * ∏ t : Fin 3, v j (z t)) ≠ 0)
    (hDecomp2 : ∀ y : (Fin 11 → Fin r),
      (∑ b : tw.A₂, tw.p₂ b * ∏ t : Fin 11, c₂ b (y t)) =
        (∑ j : Fin m, q j * ∏ t : Fin 11, v j (y t)) +
        (∑ b ∈ Finset.univ.filter (fun b : tw.A₂ => (∑ z : (Fin 3 → Fin r), f z * ∏ t : Fin 3, c₂ b (z t)) = 0),
          tw.p₂ b * ∏ t : Fin 11, c₂ b (y t))) :
    ∃ (u w : Fin r → ℝ), ∀ j : Fin m, v j ∈ Submodule.span ℝ ({u, w} : Set (Fin r → ℝ)) := by
  classical
  -- Step 1: Contract the first 3 slots of `K₁ = K₂` against `f` to obtain `∑ j, (q j * f(v j)) * (v j)^⊗8 = 0`!
  have hRel8 : (∑ j : Fin m, (q j * (∑ z : (Fin 3 → Fin r), f z * ∏ t : Fin 3, v j (z t))) •
      (fun y : (Fin 8 → Fin r) => ∏ t : Fin 8, v j (y t))) = 0 := by
    funext y8
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    let join11 (z : Fin 3 → Fin r) (y : Fin 8 → Fin r) : Fin 11 → Fin r :=
      fun t => if h : t.val < 3 then z ⟨t.val, h⟩ else y ⟨t.val - 3, by have := t.2; omega⟩
    have hProdSplit : ∀ (u : Fin r → ℝ) (z : Fin 3 → Fin r),
        (∏ t : Fin 11, u (join11 z y8 t)) = (∏ t : Fin 3, u (z t)) * (∏ t : Fin 8, u (y8 t)) := by
      intro u z
      let e11 : (Fin 3 ⊕ Fin 8) ≃ Fin 11 :=
        { toFun := fun s => match s with
            | Sum.inl t => ⟨t.val, by omega⟩
            | Sum.inr t => ⟨t.val + 3, by omega⟩
          invFun := fun t => if h : t.val < 3 then Sum.inl ⟨t.val, h⟩ else Sum.inr ⟨t.val - 3, by omega⟩
          left_inv := fun s => by cases s with | inl t => simp [t.2] | inr t => simp
          right_inv := fun t => by
            dsimp only
            split_ifs with h
            · ext; dsimp
            · ext; dsimp; omega }
      rw [← Equiv.prod_comp e11, Fintype.prod_sum_type]
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl; intro t _; simp [e11, join11, t.2]
      · apply Finset.prod_congr rfl; intro t _
        have hnot : ¬ (t.val + 3 < 3) := by omega
        simp [e11, join11, hnot]
    have hKeq : ∀ z : (Fin 3 → Fin r),
        (∑ a : tw.A₁, tw.p₁ a * ∏ t : Fin 11, c₁ a (join11 z y8 t)) =
        (∑ b : tw.A₂, tw.p₂ b * ∏ t : Fin 11, c₂ b (join11 z y8 t)) := by
      intro z
      let yI : ∀ i : Fin 11, tw.I i := fun i => cast (congrFun hI i).symm (join11 z y8 i)
      have hKy := tw.hK yI
      have h1 : (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 11, tw.B₁Core i a (yI i)) =
          ∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 11, c₁ a (join11 z y8 i) :=
        Finset.sum_congr rfl (fun a _ => congrArg _ (Finset.prod_congr rfl (fun i _ => by rw [hB₁]; simp [yI])))
      have h2 : (∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 11, tw.B₂Core i b (yI i)) =
          ∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 11, c₂ b (join11 z y8 i) :=
        Finset.sum_congr rfl (fun b _ => congrArg _ (Finset.prod_congr rfl (fun i _ => by rw [hB₂]; simp [yI])))
      rwa [h1, h2] at hKy
    have hLHS0 : (∑ z : (Fin 3 → Fin r), f z * ∑ a : tw.A₁, tw.p₁ a * ∏ t : Fin 11, c₁ a (join11 z y8 t)) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro a _
      have hfac : (∑ z : (Fin 3 → Fin r), f z * (tw.p₁ a * ∏ t : Fin 11, c₁ a (join11 z y8 t))) =
          (tw.p₁ a * ∏ t : Fin 8, c₁ a (y8 t)) * ∑ z : (Fin 3 → Fin r), f z * ∏ t : Fin 3, c₁ a (z t) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; rw [hProdSplit]; ring
      rw [hfac, hf_ann1 a, mul_zero]
    have hRHS : (∑ z : (Fin 3 → Fin r), f z * ∑ b : tw.A₂, tw.p₂ b * ∏ t : Fin 11, c₂ b (join11 z y8 t)) =
        ∑ j : Fin m, q j * (∑ z : (Fin 3 → Fin r), f z * ∏ t : Fin 3, v j (z t)) * ∏ t : Fin 8, v j (y8 t) := by
      simp_rw [hDecomp2, mul_add, Finset.sum_add_distrib]
      have hOn0 : (∑ z : (Fin 3 → Fin r), f z *
          ∑ b ∈ Finset.univ.filter (fun b : tw.A₂ => (∑ z' : (Fin 3 → Fin r), f z' * ∏ t : Fin 3, c₂ b (z' t)) = 0),
            tw.p₂ b * ∏ t : Fin 11, c₂ b (join11 z y8 t)) = 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro b hb
        have hfac : (∑ z : (Fin 3 → Fin r), f z * (tw.p₂ b * ∏ t : Fin 11, c₂ b (join11 z y8 t))) =
            (tw.p₂ b * ∏ t : Fin 8, c₂ b (y8 t)) * ∑ z : (Fin 3 → Fin r), f z * ∏ t : Fin 3, c₂ b (z t) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; rw [hProdSplit]; ring
        rw [hfac, (Finset.mem_filter.mp hb).2, mul_zero]
      rw [hOn0, add_zero]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z _; rw [hProdSplit]; ring
    have hEq : (∑ z : (Fin 3 → Fin r), f z * ∑ a : tw.A₁, tw.p₁ a * ∏ t : Fin 11, c₁ a (join11 z y8 t)) =
        (∑ z : (Fin 3 → Fin r), f z * ∑ b : tw.A₂, tw.p₂ b * ∏ t : Fin 11, c₂ b (join11 z y8 t)) :=
      Finset.sum_congr rfl (fun z _ => by rw [hKeq z])
    rw [hLHS0, hRHS] at hEq
    exact hEq.symm
  -- Step 2: By `anyRank_symPow8_linIndep_no10collinear`, some 2D plane `U = span {u, w}` must contain `≥ 10` points of `v`!
  have hHas10 : ∃ u w : Fin r → ℝ,
      10 ≤ (Finset.univ.filter (fun j : Fin m => v j ∈ Submodule.span ℝ ({u, w} : Set (Fin r → ℝ)))).card := by
    by_contra hno; push Not at hno
    have hNo10 : ∀ u w : Fin r → ℝ,
        (Finset.univ.filter (fun j : Fin m => v j ∈ Submodule.span ℝ ({u, w} : Set (Fin r → ℝ)))).card ≤ 9 :=
      fun u w => Nat.le_of_lt_succ (hno u w)
    have hli := anyRank_symPow8_linIndep_no10collinear hm_le v hnz hdist hNo10
    rw [Fintype.linearIndependent_iff] at hli
    have h0 := hli _ hRel8 ⟨0, by omega⟩
    exact mul_ne_zero (hq_nz ⟨0, by omega⟩) (hf_off2 ⟨0, by omega⟩) h0
  rcases hHas10 with ⟨u, w, h10⟩
  -- Step 3: EVERY point `v j` lies in `span {u, w}`! Otherwise a point `j₀` outside `U` could only
  -- lie on lines with `≤ 9` points (since any line through `j₀` meets `U` in at most 1 point, hence
  -- contains at most `(m - 10) + 1 ≤ 8` points!), letting 8 hyperplanes isolate `j₀`!
  refine ⟨u, w, fun j₀ => ?_⟩
  by_contra hj₀not
  -- Show every 2D subspace containing `v j₀` contains `≤ 9` points of `v`!
  let U : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ ({u, w} : Set (Fin r → ℝ))
  let OnU : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => v j ∈ U)
  have hOnU10 : 10 ≤ OnU.card := h10
  let S : Finset (Fin m) := Finset.univ.erase j₀
  let col (j : Fin m) : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ ({v j₀, v j} : Set (Fin r → ℝ))
  have hScol : ∀ W : Submodule ℝ (Fin r → ℝ), (S.filter (fun j => col j = W)).card ≤ 8 := by
    intro W
    by_cases hE : (S.filter (fun j => col j = W)).card = 0
    · omega
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hE) with ⟨j₁, hj₁⟩
      have hWeq : W = col j₁ := (Finset.mem_filter.mp hj₁).2.symm
      -- Show `(S.filter (col · = W) ∩ OnU).card ≤ 1`!
      -- If TWO distinct points `a ≠ b` lie in `W ∩ OnU`, then `W = span {v a, v b} ≤ U`, contradicting `v j₀ ∉ U`!
      have hInterLe1 : ((S.filter (fun j => col j = W)) ∩ OnU).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        by_contra hab
        have haW : v a ∈ W := by rw [← (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2]; exact Submodule.subset_span (by simp)
        have hbW : v b ∈ W := by rw [← (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2]; exact Submodule.subset_span (by simp)
        have haU : v a ∈ U := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
        have hbU : v b ∈ U := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
        have hWdim : Module.finrank ℝ W ≤ 2 := by
          rw [hWeq]
          dsimp only [col]
          have h1 := finrank_span_le_card (R := ℝ) (s := ({v j₀, v j₁} : Set (Fin r → ℝ)))
          have h2 : ({v j₀, v j₁} : Set (Fin r → ℝ)).toFinset.card ≤ 2 := by
            have : ({v j₀, v j₁} : Finset (Fin r → ℝ)).card ≤ 2 := Finset.card_le_two
            simpa using this
          omega
        -- `span {v a, v b} ≤ W` has `finrank = 2` (since `v a` and `v b` are not proportional!), so `W = span {v a, v b} ≤ U`!
        let Wab := Submodule.span ℝ ({v a, v b} : Set (Fin r → ℝ))
        have hWab_le_W : Wab ≤ W := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
        have hWab_le_U : Wab ≤ U := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
        have hLIab : LinearIndependent ℝ (fun t : Fin 2 => if t = 0 then v a else v b) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          simp only [Fin.sum_univ_two, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at hg
          have hg0 : g 0 = 0 := by
            by_contra h0
            have : v a = (-(g 0)⁻¹ * g 1) • v b := by
              have h1 : g 0 • v a = -(g 1 • v b) := eq_neg_of_add_eq_zero_left hg
              calc v a = (g 0)⁻¹ • (g 0 • v a) := (inv_smul_smul₀ h0 _).symm
                _ = (g 0)⁻¹ • (-(g 1 • v b)) := by rw [h1]
                _ = (-(g 0)⁻¹ * g 1) • v b := by rw [smul_neg, ← mul_smul, ← neg_smul, neg_mul]
            exact hdist a b hab _ this
          have hg1 : g 1 = 0 := by
            rw [hg0, zero_smul, zero_add] at hg
            exact (smul_eq_zero.mp hg).resolve_right (hnz b)
          intro t; fin_cases t <;> assumption
        have hWab_dim : Module.finrank ℝ Wab = 2 := by
          have hrange : LinearMap.range (Fintype.linearCombination ℝ (fun t : Fin 2 => if t = 0 then v a else v b)) = Wab := by
            rw [Fintype.range_linearCombination]; congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]
          rw [← hrange, LinearMap.finrank_range_of_inj (Fintype.linearIndependent_iff.mp hLIab |> fun h => by
            rw [injective_iff_map_eq_zero]; intro g hg; funext t; exact h g (by simpa [Fintype.linearCombination_apply] using hg) t),
            Module.finrank_fin_fun]
        have hWab_eq_W : Wab = W :=
          Submodule.eq_of_le_of_finrank_le hWab_le_W (by omega)
        have hj0W : v j₀ ∈ W := by rw [hWeq]; exact Submodule.subset_span (by simp)
        exact hj₀not (hWab_le_U (hWab_eq_W ▸ hj0W))
      -- Bound `(S.filter (col · = W)).card ≤ 1 + (S \ OnU).card ≤ 1 + (17 - 1 - 10) = 7 ≤ 8`!
      have hSplit : (S.filter (fun j => col j = W)).card =
          ((S.filter (fun j => col j = W)) ∩ OnU).card + ((S.filter (fun j => col j = W)) \ OnU).card :=
        (Finset.card_inter_add_card_sdiff _ _).symm
      have hOffLe : ((S.filter (fun j => col j = W)) \ OnU).card ≤ (S \ OnU).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl)
      have hOnU_sub_S : OnU ⊆ S := fun j hj =>
        Finset.mem_erase.mpr ⟨fun h => hj₀not (h ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
      have hSdiff : (S \ OnU).card = S.card - OnU.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hOnU_sub_S]
      have hScard : S.card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      omega
  -- Now run the exact same 8-hyperplane separation for `j₀` to contradict `q j₀ * f(v j₀) ≠ 0`!
  have hScard : S.card ≤ 2 * 8 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]; omega
  rcases multipartite_pair_cover 8 S col hScard hScol with ⟨L, hLlen, hLcov, hLprop⟩
  have hNotInSpan : ∀ P ∈ L, v j₀ ∉ Submodule.span ℝ ((P.image v : Finset (Fin r → ℝ)) : Set (Fin r → ℝ)) := by
    intro P hPL
    rcases hLprop P hPL with ⟨hPsub, hP1, hP2, hPdiff⟩
    by_cases hcard1 : P.card = 1
    · rcases Finset.card_eq_one.mp hcard1 with ⟨a, rfl⟩
      have hne : j₀ ≠ a := (Finset.mem_erase.mp (hPsub (Finset.mem_singleton_self a))).1.symm
      simp only [Finset.image_singleton, Finset.coe_singleton, Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩; exact hdist j₀ a hne c hc.symm
    · have hcard2 : P.card = 2 := by omega
      rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
      have ha_ne : a ≠ j₀ := (Finset.mem_erase.mp (hPsub (by simp))).1
      have hb_ne : b ≠ j₀ := (Finset.mem_erase.mp (hPsub (by simp))).1
      have hcol_ne : col a ≠ col b := hPdiff a (by simp) b (by simp) hab
      simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
        Submodule.mem_span_pair]
      rintro ⟨ca, cb, hcomb⟩
      by_cases hca : ca = 0
      · rw [hca, zero_smul, zero_add] at hcomb; exact hdist j₀ b hb_ne.symm cb hcomb.symm
      · by_cases hcb : cb = 0
        · rw [hcb, zero_smul, add_zero] at hcomb; exact hdist j₀ a ha_ne.symm ca hcomb.symm
        · apply hcol_ne
          apply le_antisymm
          · rw [Submodule.span_le]; rintro _ (rfl | rfl)
            · exact Submodule.subset_span (by simp)
            · change v a ∈ Submodule.span ℝ ({v j₀, v b} : Set (Fin r → ℝ))
              rw [Submodule.mem_span_pair]; refine ⟨ca⁻¹, -(ca⁻¹ * cb), ?_⟩
              have h1 : ca • v a = v j₀ - cb • v b := eq_sub_of_add_eq hcomb
              calc ca⁻¹ • v j₀ + -(ca⁻¹ * cb) • v b
                  = ca⁻¹ • (v j₀ - cb • v b) := by rw [smul_sub, neg_smul, mul_smul]; abel
                _ = ca⁻¹ • (ca • v a) := by rw [h1]
                _ = v a := inv_smul_smul₀ hca (v a)
          · rw [Submodule.span_le]; rintro _ (rfl | rfl)
            · exact Submodule.subset_span (by simp)
            · change v b ∈ Submodule.span ℝ ({v j₀, v a} : Set (Fin r → ℝ))
              rw [Submodule.mem_span_pair]; refine ⟨cb⁻¹, -(cb⁻¹ * ca), ?_⟩
              have h1 : cb • v b = v j₀ - ca • v a := eq_sub_of_add_eq' hcomb
              calc cb⁻¹ • v j₀ + -(cb⁻¹ * ca) • v a
                  = cb⁻¹ • (v j₀ - ca • v a) := by rw [smul_sub, neg_smul, mul_smul]; abel
                _ = cb⁻¹ • (cb • v b) := by rw [h1]
                _ = v b := inv_smul_smul₀ hcb (v b)
  let φ : Fin 8 → Fin r → ℝ := fun t =>
    if ht : t.val < L.length then
      let P := L[t.val]
      Classical.choose (exists_hyperplane_sep
        (Submodule.span ℝ ((P.image v : Finset (Fin r → ℝ)) : Set (Fin r → ℝ)))
        (v j₀) (hNotInSpan P (List.getElem_mem ht)))
    else v j₀
  have hφ_zero : ∀ (t : Fin 8) (ht : t.val < L.length) (j : Fin m), j ∈ L[t.val] →
      (∑ i : Fin r, φ t i * v j i) = 0 := by
    intro t ht j hj
    dsimp only [φ]; simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (exists_hyperplane_sep _ (v j₀) (hNotInSpan _ (List.getElem_mem ht)))).1
      (v j) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hj)))
  have hφ_j0 : ∀ t : Fin 8, (∑ i : Fin r, φ t i * v j₀ i) ≠ 0 := by
    intro t; dsimp only [φ]
    by_cases ht : t.val < L.length
    · simp only [ht, ↓reduceDIte]
      exact (Classical.choose_spec (exists_hyperplane_sep _ (v j₀) (hNotInSpan _ (List.getElem_mem ht)))).2
    · simp only [ht, ↓reduceDIte]
      intro hsq
      have hall : ∀ i : Fin r, v j₀ i = 0 := fun i => by
        have hle := Finset.single_le_sum (f := fun k : Fin r => v j₀ k * v j₀ k)
          (fun k _ => mul_self_nonneg (v j₀ k)) (Finset.mem_univ i)
        rw [hsq] at hle; exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
      exact hnz j₀ (funext hall)
  have hcontr : (∑ y : (Fin 8 → Fin r), (∏ t : Fin 8, φ t (y t)) *
      (∑ j : Fin m, (q j * (∑ z : (Fin 3 → Fin r), f z * ∏ s : Fin 3, v j (z s))) * ∏ t : Fin 8, v j (y t))) = 0 := by
    apply Finset.sum_eq_zero; intro y _
    have hy := congrFun hRel8 y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
    rw [hy, mul_zero]
  have hswap : (∑ y : (Fin 8 → Fin r), (∏ t : Fin 8, φ t (y t)) *
        (∑ j : Fin m, (q j * (∑ z : (Fin 3 → Fin r), f z * ∏ s : Fin 3, v j (z s))) * ∏ t : Fin 8, v j (y t))) =
      ∑ j : Fin m, (q j * (∑ z : (Fin 3 → Fin r), f z * ∏ s : Fin 3, v j (z s))) *
        ∏ t : Fin 8, (∑ i : Fin r, φ t i * v j i) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Fintype.prod_sum (fun t i => φ t i * v j i), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; rw [Finset.prod_mul_distrib]; ring
  rw [hswap] at hcontr
  have hzero : ∀ j : Fin m, j ≠ j₀ →
      (q j * (∑ z : (Fin 3 → Fin r), f z * ∏ s : Fin 3, v j (z s))) *
        ∏ t : Fin 8, (∑ i : Fin r, φ t i * v j i) = 0 := by
    intro j hj
    rcases hLcov j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) with ⟨P, hPL, hjP⟩
    rcases List.getElem_of_mem hPL with ⟨idx, hidx, rfl⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨idx, by omega⟩ : Fin 8)) (hφ_zero ⟨idx, by omega⟩ hidx j hjP), mul_zero]
  rw [Finset.sum_eq_single j₀ (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ j₀) h)] at hcontr
  have h0 := (mul_eq_zero.mp hcontr).resolve_right (Finset.prod_ne_zero_iff.mpr (fun t _ => hφ_j0 t))
  exact mul_ne_zero (hq_nz j₀) (hf_off2 j₀) h0

/-- **HEADLINE THEOREM 3E (`k11_sharp_twoLine_commonRoot`):**
Exact verification of the sharp 12-point two-line common root on `k = 11`:
for ANY vectors `x, y : Fin r → ℝ` and ANY `z : Fin 11 → Fin r`,
`∑_{t=1}^{12} (-1)^{t-1} * Nat.choose 12 t * ∏_{s=0}^{10} (x(z s) + t * y(z s)) = ∏_{s=0}^{10} x(z s)`! -/
theorem k11_sharp_twoLine_commonRoot {r : ℕ} (x y : Fin r → ℝ) (z : Fin 11 → Fin r) :
    (∑ t ∈ Finset.Icc 1 12, ((-1 : ℝ) ^ (t - 1) * (Nat.choose 12 t : ℝ)) *
      ∏ s : Fin 11, (x (z s) + (t : ℝ) * y (z s))) =
    ∏ s : Fin 11, x (z s) := by
  -- 12th finite difference of any degree-`≤ 11` polynomial `P(t) = ∏_{s=0}^{10} (a_s + t * b_s)` vanishes:
  -- `∑_{t=0}^{12} (-1)^t C(12, t) t^k = 0` for all `k ≤ 11`!
  have hDiffPow : ∀ k ≤ 11, (∑ t ∈ Finset.range 13, ((-1 : ℝ) ^ t * (Nat.choose 12 t : ℝ)) * (t : ℝ) ^ k) = 0 := by
    -- Finite-difference identity: `Δ^{n} (t^k) = 0` for `k < n`!
    -- Even faster: just check all `k ∈ {0..11}` directly by `interval_cases k <;> simp [Finset.sum_range_succ] <;> norm_num`!
    intro k hk
    interval_cases k <;> simp [Finset.sum_range_succ, Nat.choose] <;> norm_num
  -- Expand `∏_{s : Fin 11} (x(z s) + t * y(z s)) = ∑_{S ⊆ univ} (∏_{s∉S} x(z s)) * (∏_{s∈S} y(z s)) * t^|S|`!
  have hProdExp : ∀ (t : ℝ),
      (∏ s : Fin 11, (x (z s) + t * y (z s))) =
      ∑ S : Finset (Fin 11),
        ((∏ s ∈ Finset.univ \ S, x (z s)) * (∏ s ∈ S, y (z s))) * t ^ S.card := by
    intro t
    have h1 := Finset.prod_add (fun s : Fin 11 => t * y (z s)) (fun s : Fin 11 => x (z s)) Finset.univ
    simp_rw [add_comm (x _)]
    rw [h1, Finset.powerset_univ]
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  have hFull0 : (∑ t ∈ Finset.range 13, ((-1 : ℝ) ^ t * (Nat.choose 12 t : ℝ)) *
      ∏ s : Fin 11, (x (z s) + (t : ℝ) * y (z s))) = 0 := by
    simp_rw [hProdExp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro S _
    have hfac : (∑ t ∈ Finset.range 13, ((-1 : ℝ) ^ t * (Nat.choose 12 t : ℝ)) *
        (((∏ s ∈ Finset.univ \ S, x (z s)) * (∏ s ∈ S, y (z s))) * (t : ℝ) ^ S.card)) =
        ((∏ s ∈ Finset.univ \ S, x (z s)) * (∏ s ∈ S, y (z s))) *
          ∑ t ∈ Finset.range 13, ((-1 : ℝ) ^ t * (Nat.choose 12 t : ℝ)) * (t : ℝ) ^ S.card := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    rw [hfac, hDiffPow S.card (by have := Finset.card_le_univ S; simpa using this), mul_zero]
  -- Split `range 13 = {0} ∪ Icc 1 12`!
  have hSplit : Finset.range 13 = insert 0 (Finset.Icc 1 12) := by decide
  rw [hSplit, Finset.sum_insert (by decide)] at hFull0
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.cast_zero,
    zero_mul, add_zero] at hFull0
  have hNeg : (∑ t ∈ Finset.Icc 1 12, ((-1 : ℝ) ^ t * (Nat.choose 12 t : ℝ)) *
        ∏ s : Fin 11, (x (z s) + (t : ℝ) * y (z s))) =
      -(∑ t ∈ Finset.Icc 1 12, ((-1 : ℝ) ^ (t - 1) * (Nat.choose 12 t : ℝ)) *
        ∏ s : Fin 11, (x (z s) + (t : ℝ) * y (z s))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hpow : (-1 : ℝ) ^ t = -((-1 : ℝ) ^ (t - 1)) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]; ring
  rw [hNeg] at hFull0
  linarith

end DiamondBufferAndOffCubic

end Causality.TCCycleDichotomyAndNestedMarkov
