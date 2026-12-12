import Causality.R18.CoupledDumbbellAndSingular332Diff

/-!
# Round 19b, Part 2 (Module #152): Dimension-Free, Characteristic-Free Arbitrary-Singular `D² = 0` Nilpotent Bridge Theorem, `Θ(3,3,2)` `eq=11`/`eq=10` Algebraic Closure, and Exact Verification of All 12 New Width-2 `eq=10` Integer Witnesses
(`Causality.R19.Singular332NilpotentBridge`)

Formalizes `19b-singular-332.md`, `19b-theta332-w2-witnesses.json`, and
`19b-theta332-w2-verify.py` with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — Characteristic-Free Linear Algebra Engine:**
   - `trace_eq_zero_of_sq_eq_zero`: over **every** field `K` (every characteristic, including
     `char(K) = 2`) and every finite dimension, `D * D = 0 → D.trace = 0`.
   - `trace_eq_zero_of_sq_eq_zero_of_isDomain`: extension to every commutative integral domain `K`.
   - `exists_dual_decomp_of_ker_inter` & `exists_col_decomp_of_leftKer_inter`:
     `(ker Q₀ ∩ ker Q₁)⊥ = row(Q₀) + row(Q₁)` over every field `K`.
   - `exists_rank_normal_form`: exact invertible rank normal form `E₂⁻¹ * A * E₀ = I_r ⊕ 0`
     for any rectangular singular matrix `A` over every field `K`.

2. **Part 2 — Abstract Block-Form `D² = 0` Nilpotent Bridge Theorem (`19b-singular-332.md` §3):**
   - `BlockFactorPair`: rank-`r` block factorization pair `(P_w, Q_w, U_w, V_w)` of `I_r ⊕ 0`.
   - `commRing_sq_zero_of_im_le_subspace_le_ker` &
     `commRing_sq_zero_of_row_le_subspace_le_leftKer`: pure `[CommRing K]` square-zero nilpotency.
   - `nilpotentBridge_theorem_3_1_left` & `nilpotentBridge_theorem_3_1_right`: complete
     dimension-free, characteristic-free, arbitrary-singular proof of Theorem 3.1
     (`im(D) ⊆ S⊥ ⊆ ker(D) → D² = 0 → tr(D) = 0`).

3. **Part 3 — Separate-Hub `Θ(3,3,2)` Semantics, Symmetries, Elementary Flips & `D² = 0` Bridge Soundness:**
   - `Theta332Model`, `Theta332Pair`, `Theta332Suite` over any `[CommRing K]` and arbitrary finite
     rectangular wire dimensions.
   - Algebraic closure lemmas for `eq=11` and `eq=10`: `tiling_entails`, `entailsAllDims_mono`,
     `separatedAtWidth_anti`, `separatedAtWidth_mono_width`, `not_entails_and_separated`,
     `cutoff_two_of_partition`, left-right reflection (`revLR_entails_iff`, `revLR_separated_iff`),
     arm swap `A ↔ B` (`swapAB_entails_iff`, `swapAB_separated_iff`), and computable elementary-flip
     closure (`flipProves_sound`).
   - **`d2BridgeProvesA_sound`, `d2BridgeProvesA_entailsAllDims`, & `d2BridgeProvesB_entailsAllDims`**:
     full soundness of the exact combinatorial `D² = 0` nilpotent-bridge prover from
     `19b-theta332-eq10-close.cpp` over **every** `[Field K]` of **every** characteristic,
     arbitrary finite dimensions, and arbitrary singular rectangular matrices — plus concrete
     non-tiling, non-flip-provable `eq=10` demonstrations `(8321, 2048)`, `(2048, 8321)`, and
     `(16642, 1024)`.

4. **Part 4 — Exact Verification of All 12 New Width-2 `eq=10` `{-1, 0, +1}` Integer Witnesses (`gap = ±2`) & Strict Cutoff-2 Sharpness:**
   - All 12 explicit witnesses from `19b-theta332-w2-witnesses.json`, transferred via ring
     homomorphism to **every** `[CommRing K]` and explicitly instantiated over `ℤ` and `ℚ`.
   - Kernel-checked (`by decide`) proof that ALL observed premises (`eqA = true` plus every active
     bit of `f` and `g`) agree identically, every entry lies in `{-1, 0, +1}`, all wire widths are
     `≤ 2`, and `|Z₀ - Z₁| = 2` (exact `(Z₀, Z₁) ∈ {(1, -1), (-1, 1)}`), separating every field
     of characteristic `≠ 2`.
   - `witness12_not_separated_width_one` & `eq10_sharp_cutoff_ge_two`: Witness #12
     `(65552, 170249)` is entailed at width `1` over every field `K` yet separated at width `2`
     over every field of characteristic `≠ 2`, proving strict sharpness `= 2` of the `eq=10` cutoff.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace R19
namespace Singular332NilpotentBridge

universe u

/-! ==========================================================================
## Part 1 — Characteristic-Free Linear Algebra Engine
========================================================================== -/

section LinearAlgebraEngine

/-- Over **every** field `K` (of every characteristic, including `char K = 2`) and every
finite index type `n`, any square-zero matrix `D * D = 0` has trace `0`. -/
theorem trace_eq_zero_of_sq_eq_zero {K : Type*} [Field K]
    {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n K) (hsq : D * D = 0) :
    D.trace = 0 := by
  let V := n → K
  let f : Module.End K V := Matrix.toLin' D
  have hf2 : ∀ v : V, f (f v) = 0 := fun v => by
    change D *ᵥ (D *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec]
  let N : Submodule K V := LinearMap.ker f
  have hRangeLe : ∀ v : V, f v ∈ N := fun v => LinearMap.mem_ker.mpr (hf2 v)
  obtain ⟨C, hNC⟩ := Submodule.exists_isCompl N
  let e : (N × C) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl N C hNC
  let g : Module.End K (N × C) := e.symm.conj f
  have hg_N : ∀ x : N, g (x, 0) = 0 := fun x => by
    change e.symm (f (e (x, 0))) = 0
    have he : e (x, 0) = x.1 := by change x.1 + (0 : C).1 = x.1; simp
    rw [he, LinearMap.mem_ker.mp x.2, map_zero]
  have hg_C_snd : ∀ y : C, (g (0, y)).2 = 0 := fun y => by
    let z : N := ⟨f (e (0, y)), hRangeLe (e (0, y))⟩
    have hz : e (z, 0) = f (e (0, y)) := by change z.1 + (0 : C).1 = f (e (0, y)); simp [z]
    have hgy : g (0, y) = (z, 0) := by
      change e.symm (f (e (0, y))) = (z, 0)
      rw [← hz, e.symm_apply_apply]
    rw [hgy]
  have hTrEq : D.trace = LinearMap.trace K V f := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K n) f]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  let bN := Module.finBasis K N
  let bC := Module.finBasis K C
  let b := bN.prod bC
  rw [hTrEq, show LinearMap.trace K V f = LinearMap.trace K (N × C) g from
      (LinearMap.trace_conj' f e.symm).symm,
    LinearMap.trace_eq_matrix_trace K b g, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin (Module.finrank K N),
      LinearMap.toMatrix b b g (Sum.inl i) (Sum.inl i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inl i) = (bN i, 0) := by
      change bN.prod bC (Sum.inl i) = (bN i, 0); simp [Module.Basis.prod_apply]
    rw [hb, hg_N, map_zero]; rfl
  have h2 : ∑ j : Fin (Module.finrank K C),
      LinearMap.toMatrix b b g (Sum.inr j) (Sum.inr j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inr j) = (0, bC j) := by
      change bN.prod bC (Sum.inr j) = (0, bC j); simp [Module.Basis.prod_apply]
    rw [hb]; dsimp only [b]
    rw [Module.Basis.prod_repr_inr, hg_C_snd, map_zero]; rfl
  rw [h1, h2, add_zero]

/-- Over every commutative integral domain `K` (e.g. `ℤ`), any square-zero matrix has trace `0`. -/
theorem trace_eq_zero_of_sq_eq_zero_of_isDomain {K : Type*} [CommRing K] [IsDomain K]
    {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n K) (hsq : D * D = 0) :
    D.trace = 0 := by
  let ι : K →+* FractionRing K := algebraMap K (FractionRing K)
  have hsq' : D.map ι * D.map ι = 0 := by
    rw [← Matrix.map_mul, hsq]; ext i j; simp [ι]
  have htr' : (D.map ι).trace = 0 := trace_eq_zero_of_sq_eq_zero (D.map ι) hsq'
  have hmap : (D.map ι).trace = ι D.trace := by simp [Matrix.trace, Matrix.diag_apply, map_sum]
  rw [hmap] at htr'
  exact IsFractionRing.injective K (FractionRing K) (htr'.trans (map_zero ι).symm)

/-- Finite-dimensional duality over **every** field `K`:
`(ker Q₀ ∩ ker Q₁)⊥ = row(Q₀) + row(Q₁)`. -/
lemma exists_dual_decomp_of_ker_inter {K : Type*} [Field K]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Q₀ : Matrix β α K) (Q₁ : Matrix γ α K) (φ : α → K)
    (hker : ∀ x : α → K, Q₀ *ᵥ x = 0 → Q₁ *ᵥ x = 0 → dotProduct φ x = 0) :
    ∃ (q₀ : β → K) (q₁ : γ → K), φ = q₀ ᵥ* Q₀ + q₁ ᵥ* Q₁ := by
  let Q : (α → K) →ₗ[K] ((β → K) × (γ → K)) :=
    LinearMap.prod (Matrix.toLin' Q₀) (Matrix.toLin' Q₁)
  let Lφ : (α → K) →ₗ[K] K :=
    { toFun := fun x => dotProduct φ x
      map_add' := fun x y => dotProduct_add φ x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hle : LinearMap.ker Q ≤ LinearMap.ker Lφ := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact hker x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  let ψRange : LinearMap.range Q →ₗ[K] K :=
    (Submodule.liftQ (LinearMap.ker Q) Lφ hle).comp
      (LinearMap.quotKerEquivRange Q).symm.toLinearMap
  have hψRange : ∀ x : α → K, ψRange ⟨Q x, ⟨x, rfl⟩⟩ = dotProduct φ x := fun x => by
    change Submodule.liftQ (LinearMap.ker Q) Lφ hle
      ((LinearMap.quotKerEquivRange Q).symm ⟨Q x, ⟨x, rfl⟩⟩) = dotProduct φ x
    have hEq : (LinearMap.quotKerEquivRange Q).symm ⟨Q x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x := by
      apply (LinearMap.quotKerEquivRange Q).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hEq]; rfl
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Q)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range Q) C hC
  let ψ : ((β → K) × (γ → K)) →ₗ[K] K :=
    ψRange.comp ((LinearMap.fst K (LinearMap.range Q) C).comp e.symm.toLinearMap)
  have hψ : ∀ x : α → K, ψ (Q x) = dotProduct φ x := fun x => by
    have he : e (⟨Q x, ⟨x, rfl⟩⟩, 0) = Q x := by change Q x + (0 : C).1 = Q x; simp
    change ψRange (e.symm (Q x)).1 = dotProduct φ x
    rw [← he, e.symm_apply_apply]; exact hψRange x
  let q₀ : β → K := fun i => ψ (Pi.single i 1, 0)
  let q₁ : γ → K := fun j => ψ (0, Pi.single j 1)
  have hψ_expand : ∀ (u : β → K) (v : γ → K),
      ψ (u, v) = dotProduct q₀ u + dotProduct q₁ v := fun u v => by
    have hu : u = ∑ i : β, u i • Pi.single i (1 : K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ j : γ, v j • Pi.single j (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have huv : (u, v) =
        (∑ i : β, u i • (Pi.single i (1 : K), (0 : γ → K))) +
        (∑ j : γ, v j • ((0 : β → K), Pi.single j (1 : K))) := by
      ext i
      · simp [Prod.fst_sum, ← hu]
      · simp [Prod.snd_sum, ← hv]
    rw [huv, map_add, map_sum, map_sum]
    congr 1
    · simp only [map_smul, smul_eq_mul, dotProduct]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp only [map_smul, smul_eq_mul, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨q₀, q₁, ?_⟩; ext a
  have ha := hψ (Pi.single a 1)
  rw [show Q (Pi.single a 1) = (Q₀ *ᵥ Pi.single a 1, Q₁ *ᵥ Pi.single a 1) from rfl, hψ_expand] at ha
  have hL : dotProduct φ (Pi.single a (1 : K)) = φ a := by simp [dotProduct, Pi.single_apply]
  have hR0 : dotProduct q₀ (Q₀ *ᵥ Pi.single a 1) = (q₀ ᵥ* Q₀) a := by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hR1 : dotProduct q₁ (Q₁ *ᵥ Pi.single a 1) = (q₁ ᵥ* Q₁) a := by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hL, hR0, hR1] at ha
  simpa [Pi.add_apply] using ha.symm

/-- Column-space dual form of `exists_dual_decomp_of_ker_inter`:
over every field `K`, `(ker V₀ᵀ ∩ ker V₁ᵀ)⊥ = col(V₀) + col(V₁)`. -/
lemma exists_col_decomp_of_leftKer_inter {K : Type*} [Field K]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (V₀ : Matrix α β K) (V₁ : Matrix α γ K) (w : α → K)
    (hker : ∀ ξ : α → K, ξ ᵥ* V₀ = 0 → ξ ᵥ* V₁ = 0 → dotProduct ξ w = 0) :
    ∃ (v₀ : β → K) (v₁ : γ → K), w = V₀ *ᵥ v₀ + V₁ *ᵥ v₁ := by
  have hker' : ∀ ξ : α → K, V₀ᵀ *ᵥ ξ = 0 → V₁ᵀ *ᵥ ξ = 0 → dotProduct w ξ = 0 := fun ξ h0 h1 => by
    rw [dotProduct_comm]
    exact hker ξ (by simpa [Matrix.mulVec_transpose] using h0)
      (by simpa [Matrix.mulVec_transpose] using h1)
  obtain ⟨v₀, v₁, hw⟩ := exists_dual_decomp_of_ker_inter V₀ᵀ V₁ᵀ w hker'
  refine ⟨v₀, v₁, ?_⟩; rw [hw]; ext i; simp [Matrix.vecMul_transpose]

/-- Rank normal form over **every** field `K` for any rectangular (possibly singular) matrix `A`:
there exist invertible change-of-basis matrices `E₀, E₂` such that `E₂⁻¹ * A * E₀ = I_r ⊕ 0`. -/
lemma exists_rank_normal_form {K : Type*} [Field K]
    {α₀ α₂ : Type*} [Fintype α₀] [Fintype α₂] [DecidableEq α₀] [DecidableEq α₂]
    (A : Matrix α₂ α₀ K) :
    ∃ (r d₀ d₂ : ℕ)
      (E₀ : Matrix α₀ (Fin r ⊕ Fin d₀) K) (E₀inv : Matrix (Fin r ⊕ Fin d₀) α₀ K)
      (E₂ : Matrix α₂ (Fin r ⊕ Fin d₂) K) (E₂inv : Matrix (Fin r ⊕ Fin d₂) α₂ K),
      E₀inv * E₀ = 1 ∧ E₀ * E₀inv = 1 ∧
      E₂inv * E₂ = 1 ∧ E₂ * E₂inv = 1 ∧
      E₂inv * A * E₀ = Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 := by
  let fA : (α₀ → K) →ₗ[K] (α₂ → K) := Matrix.toLin' A
  let N₀ : Submodule K (α₀ → K) := LinearMap.ker fA
  let R₂ : Submodule K (α₂ → K) := LinearMap.range fA
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl N₀
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl R₂
  let fARestr : C₀ →ₗ[K] R₂ :=
    { toFun := fun c => ⟨fA c.1, ⟨c.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add fA x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smul fA a x.1) }
  have hfARestr_bij : Function.Bijective fARestr := by
    constructor
    · intro x y hxy
      have hsub : x.1 - y.1 ∈ N₀ ⊓ C₀ := by
        refine ⟨LinearMap.mem_ker.mpr ?_, C₀.sub_mem x.2 y.2⟩
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
      rw [hC₀.inf_eq_bot, Submodule.mem_bot] at hsub
      exact Subtype.ext (sub_eq_zero.mp hsub)
    · rintro ⟨y, ⟨v, rfl⟩⟩
      have hv : v ∈ N₀ ⊔ C₀ := by rw [hC₀.sup_eq_top]; trivial
      obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      change fA c = fA (n + c); rw [map_add, LinearMap.mem_ker.mp hn, zero_add]
  let eA : C₀ ≃ₗ[K] R₂ := LinearEquiv.ofBijective fARestr hfARestr_bij
  let r := Module.finrank K C₀
  let d₀ := Module.finrank K N₀
  let d₂ := Module.finrank K C₂
  let bC₀ : Module.Basis (Fin r) K C₀ := Module.finBasis K C₀
  let bN₀ : Module.Basis (Fin d₀) K N₀ := Module.finBasis K N₀
  let bR₂ : Module.Basis (Fin r) K R₂ := bC₀.map eA
  let bC₂ : Module.Basis (Fin d₂) K C₂ := Module.finBasis K C₂
  let e₀ := Submodule.prodEquivOfIsCompl C₀ N₀ hC₀.symm
  let e₂ := Submodule.prodEquivOfIsCompl R₂ C₂ hC₂
  let B₀ : Module.Basis (Fin r ⊕ Fin d₀) K (α₀ → K) := (bC₀.prod bN₀).map e₀
  let B₂ : Module.Basis (Fin r ⊕ Fin d₂) K (α₂ → K) := (bR₂.prod bC₂).map e₂
  let Bstd₀ := Pi.basisFun K α₀
  let Bstd₂ := Pi.basisFun K α₂
  let E₀ : Matrix α₀ (Fin r ⊕ Fin d₀) K := LinearMap.toMatrix B₀ Bstd₀ LinearMap.id
  let E₀inv : Matrix (Fin r ⊕ Fin d₀) α₀ K := LinearMap.toMatrix Bstd₀ B₀ LinearMap.id
  let E₂ : Matrix α₂ (Fin r ⊕ Fin d₂) K := LinearMap.toMatrix B₂ Bstd₂ LinearMap.id
  let E₂inv : Matrix (Fin r ⊕ Fin d₂) α₂ K := LinearMap.toMatrix Bstd₂ B₂ LinearMap.id
  have hE₀L : E₀inv * E₀ = 1 := by
    dsimp only [E₀inv, E₀]
    rw [← LinearMap.toMatrix_comp B₀ Bstd₀ B₀, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hE₀R : E₀ * E₀inv = 1 := by
    dsimp only [E₀, E₀inv]
    rw [← LinearMap.toMatrix_comp Bstd₀ B₀ Bstd₀, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hE₂L : E₂inv * E₂ = 1 := by
    dsimp only [E₂inv, E₂]
    rw [← LinearMap.toMatrix_comp B₂ Bstd₂ B₂, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hE₂R : E₂ * E₂inv = 1 := by
    dsimp only [E₂, E₂inv]
    rw [← LinearMap.toMatrix_comp Bstd₂ B₂ Bstd₂, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hAmat : A = LinearMap.toMatrix Bstd₀ Bstd₂ fA := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hProd : E₂inv * A * E₀ = LinearMap.toMatrix B₀ B₂ fA := by
    rw [hAmat]; dsimp only [E₂inv, E₀]
    rw [← LinearMap.toMatrix_comp Bstd₀ Bstd₂ B₂, LinearMap.id_comp,
      ← LinearMap.toMatrix_comp B₀ Bstd₀ B₂, LinearMap.comp_id]
  refine ⟨r, d₀, d₂, E₀, E₀inv, E₂, E₂inv, hE₀L, hE₀R, hE₂L, hE₂R, ?_⟩
  rw [hProd]; ext i j; rw [LinearMap.toMatrix_apply]
  cases j with
  | inl k =>
    have hfB : fA (B₀ (Sum.inl k)) = B₂ (Sum.inl k) := by
      have hB0 : B₀ (Sum.inl k) = (bC₀ k).1 := by
        change e₀ ((bC₀.prod bN₀) (Sum.inl k)) = (bC₀ k).1; simp [Module.Basis.prod_apply, e₀]
      have hB2 : B₂ (Sum.inl k) = (bR₂ k).1 := by
        change e₂ ((bR₂.prod bC₂) (Sum.inl k)) = (bR₂ k).1; simp [Module.Basis.prod_apply, e₂]
      rw [hB0, hB2]; rfl
    rw [hfB, B₂.repr_self]
    cases i with
    | inl i' => simp [Finsupp.single_apply, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
    | inr i' => simp [Matrix.fromBlocks]
  | inr k =>
    have hfB : fA (B₀ (Sum.inr k)) = 0 := by
      have hB0 : B₀ (Sum.inr k) = (bN₀ k).1 := by
        change e₀ ((bC₀.prod bN₀) (Sum.inr k)) = (bN₀ k).1; simp [Module.Basis.prod_apply, e₀]
      rw [hB0]; exact LinearMap.mem_ker.mp (bN₀ k).2
    rw [hfB, map_zero]
    cases i with
    | inl i' => simp [Matrix.fromBlocks]
    | inr i' => simp [Matrix.fromBlocks]

end LinearAlgebraEngine

/-! ==========================================================================
## Part 2 — Abstract Block-Form `D² = 0` Nilpotent Bridge Theorem
========================================================================== -/

section AbstractNilpotentBridge

/-- Canonical rank-`r` block factorization pair of `I_r ⊕ 0 = A₂^{(w)} * A₁^{(w)}`:
`A₁^{(w)} = [U_w, V_w]` and `A₂^{(w)} = [P_w; Q_w]` for `w ∈ {0, 1}`, over any `[CommRing K]`. -/
structure BlockFactorPair (K : Type*) [CommRing K]
    (α₁ : Type*) [Fintype α₁] [DecidableEq α₁] (r d₀ d₂ : ℕ) where
  P₀ : Matrix (Fin r) α₁ K
  P₁ : Matrix (Fin r) α₁ K
  Q₀ : Matrix (Fin d₂) α₁ K
  Q₁ : Matrix (Fin d₂) α₁ K
  U₀ : Matrix α₁ (Fin r) K
  U₁ : Matrix α₁ (Fin r) K
  V₀ : Matrix α₁ (Fin d₀) K
  V₁ : Matrix α₁ (Fin d₀) K
  hPU₀ : P₀ * U₀ = 1
  hPU₁ : P₁ * U₁ = 1
  hPV₀ : P₀ * V₀ = 0
  hPV₁ : P₁ * V₁ = 0
  hQU₀ : Q₀ * U₀ = 0
  hQU₁ : Q₁ * U₁ = 0
  hQV₀ : Q₀ * V₀ = 0
  hQV₁ : Q₁ * V₁ = 0

/-- Subspace predicate `y ∈ S_L⊥`: `∀ ξ ∈ ker(V₀ᵀ) ∩ ker(V₁ᵀ), ξ · (U₀ - U₁) y = 0`. -/
def BlockFactorPair.InSLPerp {K : Type*} [CommRing K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂) (y : Fin r → K) : Prop :=
  ∀ ξ : α₁ → K, ξ ᵥ* B.V₀ = 0 → ξ ᵥ* B.V₁ = 0 → dotProduct ξ ((B.U₀ - B.U₁) *ᵥ y) = 0

/-- Subspace predicate `η ∈ S_R⊥`: `∀ x ∈ ker(Q₀) ∩ ker(Q₁), η · (P₀ - P₁) x = 0`. -/
def BlockFactorPair.InSRPerp {K : Type*} [CommRing K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂) (η : Fin r → K) : Prop :=
  ∀ x : α₁ → K, B.Q₀ *ᵥ x = 0 → B.Q₁ *ᵥ x = 0 → dotProduct η ((B.P₀ - B.P₁) *ᵥ x) = 0

/-- Pure `[CommRing K]` square-zero nilpotency (`D * D = 0`) from `im(D) ⊆ S⊥ ⊆ ker(D)`. -/
theorem commRing_sq_zero_of_im_le_subspace_le_ker {K : Type*} [CommRing K]
    {r : ℕ} (D : Matrix (Fin r) (Fin r) K) (Sperp : (Fin r → K) → Prop)
    (hIm : ∀ w : Fin r → K, Sperp (D *ᵥ w))
    (hKer : ∀ y : Fin r → K, Sperp y → D *ᵥ y = 0) :
    D * D = 0 := by
  ext i j
  have hcol : (D * D) *ᵥ Pi.single j (1 : K) = 0 := by
    rw [← Matrix.mulVec_mulVec]
    exact hKer (D *ᵥ Pi.single j 1) (hIm (Pi.single j 1))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hcol i

/-- Row-vector dual of `commRing_sq_zero_of_im_le_subspace_le_ker` over every `[CommRing K]`. -/
theorem commRing_sq_zero_of_row_le_subspace_le_leftKer {K : Type*} [CommRing K]
    {r : ℕ} (D : Matrix (Fin r) (Fin r) K) (Sperp : (Fin r → K) → Prop)
    (hRow : ∀ w : Fin r → K, Sperp (w ᵥ* D))
    (hKer : ∀ η : Fin r → K, Sperp η → η ᵥ* D = 0) :
    D * D = 0 := by
  ext i j
  have hrow : Pi.single i (1 : K) ᵥ* (D * D) = 0 := by
    rw [← Matrix.vecMul_vecMul]
    exact hKer (Pi.single i 1 ᵥ* D) (hRow (Pi.single i 1))
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun hrow j

/-- Left self-bridge (`U₀ D + V₀ Y₀ = U₁ D + V₁ Y₁`) forces every column of `D` into `S_L⊥`,
over every `[CommRing K]`. -/
lemma BlockFactorPair.inSLPerp_of_leftSelfBridge {K : Type*} [CommRing K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂)
    (D : Matrix (Fin r) (Fin r) K) (Y₀ Y₁ : Matrix (Fin d₀) (Fin r) K)
    (hL : B.U₀ * D + B.V₀ * Y₀ = B.U₁ * D + B.V₁ * Y₁) :
    ∀ w : Fin r → K, B.InSLPerp (D *ᵥ w) := by
  intro w ξ hV0 hV1
  have hmul : ξ ᵥ* (B.U₀ * D + B.V₀ * Y₀) = ξ ᵥ* (B.U₁ * D + B.V₁ * Y₁) := by rw [hL]
  rw [Matrix.vecMul_add, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hV0, hV1,
    Matrix.zero_vecMul, Matrix.zero_vecMul, add_zero, add_zero] at hmul
  have hsub : ξ ᵥ* ((B.U₀ - B.U₁) * D) = 0 := by
    rw [Matrix.sub_mul, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hmul,
      sub_self]
  calc dotProduct ξ ((B.U₀ - B.U₁) *ᵥ (D *ᵥ w))
      = dotProduct ξ (((B.U₀ - B.U₁) * D) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct (ξ ᵥ* ((B.U₀ - B.U₁) * D)) w := Matrix.dotProduct_mulVec _ _ _
    _ = 0 := by rw [hsub, zero_dotProduct]

/-- Right self-bridge (`D P₀ + X₀ Q₀ = D P₁ + X₁ Q₁`) forces every row of `D` into `S_R⊥`,
over every `[CommRing K]`. -/
lemma BlockFactorPair.inSRPerp_of_rightSelfBridge {K : Type*} [CommRing K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂)
    (D : Matrix (Fin r) (Fin r) K) (X₀ X₁ : Matrix (Fin r) (Fin d₂) K)
    (hR : D * B.P₀ + X₀ * B.Q₀ = D * B.P₁ + X₁ * B.Q₁) :
    ∀ w : Fin r → K, B.InSRPerp (w ᵥ* D) := by
  intro w x hQ0 hQ1
  have hmul : (D * B.P₀ + X₀ * B.Q₀) *ᵥ x = (D * B.P₁ + X₁ * B.Q₁) *ᵥ x := by rw [hR]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ0, hQ1,
    Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero] at hmul
  have hsub : D *ᵥ ((B.P₀ - B.P₁) *ᵥ x) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, hmul, sub_self]
  calc dotProduct (w ᵥ* D) ((B.P₀ - B.P₁) *ᵥ x)
      = dotProduct w (D *ᵥ ((B.P₀ - B.P₁) *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = 0 := by rw [hsub, dotProduct_zero]

/-- Over **every** field `K`, every `y ∈ S_L⊥` lifts to a world-independent `z : α₁ → K`
with `P_w z = y` and `Q_w z = 0` for `w ∈ {0, 1}`. -/
lemma BlockFactorPair.lift_of_inSLPerp {K : Type*} [Field K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂) {y : Fin r → K} (hy : B.InSLPerp y) :
    ∃ z : α₁ → K, B.P₀ *ᵥ z = y ∧ B.P₁ *ᵥ z = y ∧ B.Q₀ *ᵥ z = 0 ∧ B.Q₁ *ᵥ z = 0 := by
  obtain ⟨v₀, v₁, hv⟩ := exists_col_decomp_of_leftKer_inter B.V₀ B.V₁ ((B.U₀ - B.U₁) *ᵥ y) hy
  let z : α₁ → K := B.U₀ *ᵥ y - B.V₀ *ᵥ v₀
  have hz1 : z = B.U₁ *ᵥ y + B.V₁ *ᵥ v₁ := by
    rw [Matrix.sub_mulVec] at hv
    ext i
    have hi := congrFun hv i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    change (B.U₀ *ᵥ y) i - (B.V₀ *ᵥ v₀) i = (B.U₁ *ᵥ y) i + (B.V₁ *ᵥ v₁) i
    linear_combination hi
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · dsimp only [z]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, B.hPU₀, B.hPV₀,
      Matrix.one_mulVec, Matrix.zero_mulVec, sub_zero]
  · rw [hz1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, B.hPU₁, B.hPV₁,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  · dsimp only [z]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, B.hQU₀, B.hQV₀,
      Matrix.zero_mulVec, Matrix.zero_mulVec, sub_zero]
  · rw [hz1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, B.hQU₁, B.hQV₁,
      Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero]

/-- Over **every** field `K`, every `η ∈ S_R⊥` lifts to a world-independent `ξ : α₁ → K`
with `ξ U_w = η` and `ξ V_w = 0` for `w ∈ {0, 1}`. -/
lemma BlockFactorPair.lift_of_inSRPerp {K : Type*} [Field K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂) {η : Fin r → K} (hη : B.InSRPerp η) :
    ∃ ξ : α₁ → K, ξ ᵥ* B.U₀ = η ∧ ξ ᵥ* B.U₁ = η ∧ ξ ᵥ* B.V₀ = 0 ∧ ξ ᵥ* B.V₁ = 0 := by
  have hker : ∀ x : α₁ → K, B.Q₀ *ᵥ x = 0 → B.Q₁ *ᵥ x = 0 →
      dotProduct (η ᵥ* (B.P₀ - B.P₁)) x = 0 := fun x h0 h1 => by
    rw [← Matrix.dotProduct_mulVec]; exact hη x h0 h1
  obtain ⟨q₀, q₁, hq⟩ := exists_dual_decomp_of_ker_inter B.Q₀ B.Q₁ (η ᵥ* (B.P₀ - B.P₁)) hker
  let ξ : α₁ → K := η ᵥ* B.P₀ - q₀ ᵥ* B.Q₀
  have hξ1 : ξ = η ᵥ* B.P₁ + q₁ ᵥ* B.Q₁ := by
    rw [Matrix.vecMul_sub] at hq
    ext i
    have hi := congrFun hq i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    change (η ᵥ* B.P₀) i - (q₀ ᵥ* B.Q₀) i = (η ᵥ* B.P₁) i + (q₁ ᵥ* B.Q₁) i
    linear_combination hi
  refine ⟨ξ, ?_, ?_, ?_, ?_⟩
  · dsimp only [ξ]
    rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, B.hPU₀, B.hQU₀,
      Matrix.vecMul_one, Matrix.vecMul_zero, sub_zero]
  · rw [hξ1, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, B.hPU₁, B.hQU₁,
      Matrix.vecMul_one, Matrix.vecMul_zero, add_zero]
  · dsimp only [ξ]
    rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, B.hPV₀, B.hQV₀,
      Matrix.vecMul_zero, Matrix.vecMul_zero, sub_zero]
  · rw [hξ1, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, B.hPV₁, B.hQV₁,
      Matrix.vecMul_zero, Matrix.vecMul_zero, add_zero]

/-- Right-bridge transfer: `D_u P₀ + X₀ Q₀ = D_v P₁ + X₁ Q₁` implies `D_u y = D_v y` on `S_L⊥`. -/
lemma BlockFactorPair.rightBridge_eq_on_SLPerp {K : Type*} [Field K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂)
    (Du Dv : Matrix (Fin r) (Fin r) K) (X₀ X₁ : Matrix (Fin r) (Fin d₂) K)
    (hR : Du * B.P₀ + X₀ * B.Q₀ = Dv * B.P₁ + X₁ * B.Q₁)
    {y : Fin r → K} (hy : B.InSLPerp y) :
    Du *ᵥ y = Dv *ᵥ y := by
  obtain ⟨z, hP0, hP1, hQ0, hQ1⟩ := B.lift_of_inSLPerp hy
  have hz := congrArg (fun M => M *ᵥ z) hR
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hP0, hP1, hQ0, hQ1,
    Matrix.mulVec_zero, add_zero] at hz
  exact hz

/-- Left-bridge transfer: `U₀ D_u + V₀ Y₀ = U₁ D_v + V₁ Y₁` implies `η D_u = η D_v` on `S_R⊥`. -/
lemma BlockFactorPair.leftBridge_eq_on_SRPerp {K : Type*} [Field K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂)
    (Du Dv : Matrix (Fin r) (Fin r) K) (Y₀ Y₁ : Matrix (Fin d₀) (Fin r) K)
    (hL : B.U₀ * Du + B.V₀ * Y₀ = B.U₁ * Dv + B.V₁ * Y₁)
    {η : Fin r → K} (hη : B.InSRPerp η) :
    η ᵥ* Du = η ᵥ* Dv := by
  obtain ⟨ξ, hU0, hU1, hV0, hV1⟩ := B.lift_of_inSRPerp hη
  have hξ := congrArg (fun M => ξ ᵥ* M) hL
  simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hU0, hU1, hV0, hV1,
    Matrix.zero_vecMul, add_zero] at hξ
  exact hξ

/-- **Theorem 3.1 (`19b-singular-332.md`) — Left-Bridge Form of the `$D^2 = 0$` Nilpotent Bridge Theorem:**
Over **every** field `K` of **every** characteristic, for arbitrary finite rank `r` and arbitrary
singular block factorization `B`: if `D₀, D₁` satisfy left self-bridges (`im(D₀ - D₁) ⊆ S_L⊥`)
and `D₀ y = D₁ y` for all `y ∈ S_L⊥` (`S_L⊥ ⊆ ker(D₀ - D₁)`), then `(D₀ - D₁)² = 0` and
`D₀.trace = D₁.trace`. -/
theorem nilpotentBridge_theorem_3_1_left {K : Type*} [Field K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂)
    (D₀ D₁ : Matrix (Fin r) (Fin r) K)
    (hL0 : ∃ Y₀ Y₁, B.U₀ * D₀ + B.V₀ * Y₀ = B.U₁ * D₀ + B.V₁ * Y₁)
    (hL1 : ∃ Y₀ Y₁, B.U₀ * D₁ + B.V₀ * Y₀ = B.U₁ * D₁ + B.V₁ * Y₁)
    (hPath : ∀ y : Fin r → K, B.InSLPerp y → D₀ *ᵥ y = D₁ *ᵥ y) :
    (D₀ - D₁) * (D₀ - D₁) = 0 ∧ D₀.trace = D₁.trace := by
  obtain ⟨Y₀a, Y₁a, h0⟩ := hL0
  obtain ⟨Y₀b, Y₁b, h1⟩ := hL1
  have hDiff : B.U₀ * (D₀ - D₁) + B.V₀ * (Y₀a - Y₀b) =
      B.U₁ * (D₀ - D₁) + B.V₁ * (Y₁a - Y₁b) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub]
    calc B.U₀ * D₀ - B.U₀ * D₁ + (B.V₀ * Y₀a - B.V₀ * Y₀b)
        = (B.U₀ * D₀ + B.V₀ * Y₀a) - (B.U₀ * D₁ + B.V₀ * Y₀b) := by abel
      _ = (B.U₁ * D₀ + B.V₁ * Y₁a) - (B.U₁ * D₁ + B.V₁ * Y₁b) := by rw [h0, h1]
      _ = B.U₁ * D₀ - B.U₁ * D₁ + (B.V₁ * Y₁a - B.V₁ * Y₁b) := by abel
  have hSq : (D₀ - D₁) * (D₀ - D₁) = 0 :=
    commRing_sq_zero_of_im_le_subspace_le_ker (D₀ - D₁) B.InSLPerp
      (B.inSLPerp_of_leftSelfBridge (D₀ - D₁) (Y₀a - Y₀b) (Y₁a - Y₁b) hDiff)
      (fun y hy => by rw [Matrix.sub_mulVec, hPath y hy, sub_self])
  have hTr0 : (D₀ - D₁).trace = 0 := trace_eq_zero_of_sq_eq_zero (D₀ - D₁) hSq
  rw [Matrix.trace_sub, sub_eq_zero] at hTr0
  exact ⟨hSq, hTr0⟩

/-- **Theorem 3.1 (Right-Bridge Dual Form):**
Over **every** field `K` of **every** characteristic, if `D₀, D₁` satisfy right self-bridges
(`row(D₀ - D₁) ⊆ S_R⊥`) and `η D₀ = η D₁` for all `η ∈ S_R⊥` (`S_R⊥ ⊆ leftKer(D₀ - D₁)`),
then `(D₀ - D₁)² = 0` and `D₀.trace = D₁.trace`. -/
theorem nilpotentBridge_theorem_3_1_right {K : Type*} [Field K]
    {α₁ : Type*} [Fintype α₁] [DecidableEq α₁] {r d₀ d₂ : ℕ}
    (B : BlockFactorPair K α₁ r d₀ d₂)
    (D₀ D₁ : Matrix (Fin r) (Fin r) K)
    (hR0 : ∃ X₀ X₁, D₀ * B.P₀ + X₀ * B.Q₀ = D₀ * B.P₁ + X₁ * B.Q₁)
    (hR1 : ∃ X₀ X₁, D₁ * B.P₀ + X₀ * B.Q₀ = D₁ * B.P₁ + X₁ * B.Q₁)
    (hPath : ∀ η : Fin r → K, B.InSRPerp η → η ᵥ* D₀ = η ᵥ* D₁) :
    (D₀ - D₁) * (D₀ - D₁) = 0 ∧ D₀.trace = D₁.trace := by
  obtain ⟨X₀a, X₁a, h0⟩ := hR0
  obtain ⟨X₀b, X₁b, h1⟩ := hR1
  have hDiff : (D₀ - D₁) * B.P₀ + (X₀a - X₀b) * B.Q₀ =
      (D₀ - D₁) * B.P₁ + (X₁a - X₁b) * B.Q₁ := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
    calc D₀ * B.P₀ - D₁ * B.P₀ + (X₀a * B.Q₀ - X₀b * B.Q₀)
        = (D₀ * B.P₀ + X₀a * B.Q₀) - (D₁ * B.P₀ + X₀b * B.Q₀) := by abel
      _ = (D₀ * B.P₁ + X₁a * B.Q₁) - (D₁ * B.P₁ + X₁b * B.Q₁) := by rw [h0, h1]
      _ = D₀ * B.P₁ - D₁ * B.P₁ + (X₁a * B.Q₁ - X₁b * B.Q₁) := by abel
  have hSq : (D₀ - D₁) * (D₀ - D₁) = 0 :=
    commRing_sq_zero_of_row_le_subspace_le_leftKer (D₀ - D₁) B.InSRPerp
      (B.inSRPerp_of_rightSelfBridge (D₀ - D₁) (X₀a - X₀b) (X₁a - X₁b) hDiff)
      (fun η hη => by rw [Matrix.vecMul_sub, hPath η hη, sub_self])
  have hTr0 : (D₀ - D₁).trace = 0 := trace_eq_zero_of_sq_eq_zero (D₀ - D₁) hSq
  rw [Matrix.trace_sub, sub_eq_zero] at hTr0
  exact ⟨hSq, hTr0⟩

end AbstractNilpotentBridge

/-! ==========================================================================
## Part 3 — Separate-Hub `Θ(3,3,2)` Model, Symmetries, Flip & `D² = 0` Bridge Closure
========================================================================== -/

section Theta332ModelAndClosure

/-- A single-world `Θ(3,3,2)` tensor network over any `[CommRing K]` with arbitrary finite
rectangular wire dimensions `α₀ → α₁ → α₂` (arm A), `β₀ → β₁ → β₂` (arm B), `γ₀ → γ₁` (arm C). -/
structure Theta332Model (K : Type*) [CommRing K]
    (α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u) where
  L : α₀ → β₀ → γ₀ → K
  R : α₂ → β₂ → γ₁ → K
  A₁ : Matrix α₁ α₀ K
  A₂ : Matrix α₂ α₁ K
  B₁ : Matrix β₁ β₀ K
  B₂ : Matrix β₂ β₁ K
  C : Matrix γ₁ γ₀ K

/-- Dimension type on a length-3 arm at prefix depth `l ∈ {0, 1, 2}`. -/
def arm3Dim (d₀ d₁ d₂ : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => d₀
  | ⟨1, _⟩ => d₁
  | ⟨2, _⟩ => d₂

/-- Dimension type on a length-2 arm at prefix depth `c ∈ {0, 1}`. -/
def arm2Dim (d₀ d₁ : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => d₀
  | ⟨1, _⟩ => d₁

instance instFintypeArm3Dim {d₀ d₁ d₂ : Type u} [Fintype d₀] [Fintype d₁] [Fintype d₂] :
    ∀ l : Fin 3, Fintype (arm3Dim d₀ d₁ d₂ l)
  | ⟨0, _⟩ => inferInstanceAs (Fintype d₀)
  | ⟨1, _⟩ => inferInstanceAs (Fintype d₁)
  | ⟨2, _⟩ => inferInstanceAs (Fintype d₂)

instance instFintypeArm2Dim {d₀ d₁ : Type u} [Fintype d₀] [Fintype d₁] :
    ∀ c : Fin 2, Fintype (arm2Dim d₀ d₁ c)
  | ⟨0, _⟩ => inferInstanceAs (Fintype d₀)
  | ⟨1, _⟩ => inferInstanceAs (Fintype d₁)

/-- Complementary boundary equivalence on a length-3 arm: `l` from left matches `2 - l` from right. -/
def arm3CompEquiv {d₀ d₁ d₂ : Type u} :
    ∀ l : Fin 3, arm3Dim d₀ d₁ d₂ l ≃ arm3Dim d₂ d₁ d₀ ⟨2 - l.val, by omega⟩
  | ⟨0, _⟩ => Equiv.refl d₀
  | ⟨1, _⟩ => Equiv.refl d₁
  | ⟨2, _⟩ => Equiv.refl d₂

/-- Complementary boundary equivalence on a length-2 arm: `c` from left matches `1 - c` from right. -/
def arm2CompEquiv {d₀ d₁ : Type u} :
    ∀ c : Fin 2, arm2Dim d₀ d₁ c ≃ arm2Dim d₁ d₀ ⟨1 - c.val, by omega⟩
  | ⟨0, _⟩ => Equiv.refl d₀
  | ⟨1, _⟩ => Equiv.refl d₁

/-- A pair `(m₀, m₁)` of `Θ(3,3,2)` models sharing the same finite wire dimensions. -/
structure Theta332Pair (K : Type*) [CommRing K]
    (α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u) where
  m₀ : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁
  m₁ : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁

/-- Separate-hub `Θ(3,3,2)` observation suite: 18-bit left mask `f`, 18-bit right mask `g`,
and long-arm product observation flags `eqA`, `eqB`. -/
structure Theta332Suite where
  f : ℕ
  g : ℕ
  eqA : Bool
  eqB : Bool
  deriving DecidableEq, Repr

/-- Bit index `j = 6 * l₁ + 2 * l₂ + c ∈ [0, 18)` for a hub observation triple. -/
def tripleBit (l₁ l₂ : Fin 3) (c : Fin 2) : ℕ :=
  6 * l₁.val + 2 * l₂.val + c.val

lemma tripleBit_lt_18 (l₁ l₂ : Fin 3) (c : Fin 2) : tripleBit l₁ l₂ c < 18 := by
  dsimp only [tripleBit]; omega

section ModelDefs
variable {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}

def Theta332Model.A [Fintype α₁] (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Matrix α₂ α₀ K := m.A₂ * m.A₁

def Theta332Model.B [Fintype β₁] (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Matrix β₂ β₀ K := m.B₂ * m.B₁

def Theta332Model.evalZ [Fintype α₀] [Fintype α₁] [Fintype α₂]
    [Fintype β₀] [Fintype β₁] [Fintype β₂] [Fintype γ₀] [Fintype γ₁]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) : K :=
  ∑ i₀ : α₀, ∑ i₂ : α₂, ∑ j₀ : β₀, ∑ j₂ : β₂, ∑ k₀ : γ₀, ∑ k₁ : γ₁,
    m.L i₀ j₀ k₀ * m.A i₂ i₀ * m.B j₂ j₀ * m.C k₁ k₀ * m.R i₂ j₂ k₁

def Theta332Model.leftPrefA [Fintype α₁] [DecidableEq α₀]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    ∀ l₁ : Fin 3, Matrix (arm3Dim α₀ α₁ α₂ l₁) α₀ K
  | ⟨0, _⟩ => (1 : Matrix α₀ α₀ K)
  | ⟨1, _⟩ => m.A₁
  | ⟨2, _⟩ => m.A₂ * m.A₁

def Theta332Model.leftPrefB [Fintype β₁] [DecidableEq β₀]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    ∀ l₂ : Fin 3, Matrix (arm3Dim β₀ β₁ β₂ l₂) β₀ K
  | ⟨0, _⟩ => (1 : Matrix β₀ β₀ K)
  | ⟨1, _⟩ => m.B₁
  | ⟨2, _⟩ => m.B₂ * m.B₁

def Theta332Model.leftPrefC [DecidableEq γ₀]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    ∀ c : Fin 2, Matrix (arm2Dim γ₀ γ₁ c) γ₀ K
  | ⟨0, _⟩ => (1 : Matrix γ₀ γ₀ K)
  | ⟨1, _⟩ => m.C

def Theta332Model.rightSuffA [Fintype α₁] [DecidableEq α₂]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    ∀ r₁ : Fin 3, Matrix (arm3Dim α₂ α₁ α₀ r₁) α₂ K
  | ⟨0, _⟩ => (1 : Matrix α₂ α₂ K)
  | ⟨1, _⟩ => m.A₂ᵀ
  | ⟨2, _⟩ => (m.A₂ * m.A₁)ᵀ

def Theta332Model.rightSuffB [Fintype β₁] [DecidableEq β₂]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    ∀ r₂ : Fin 3, Matrix (arm3Dim β₂ β₁ β₀ r₂) β₂ K
  | ⟨0, _⟩ => (1 : Matrix β₂ β₂ K)
  | ⟨1, _⟩ => m.B₂ᵀ
  | ⟨2, _⟩ => (m.B₂ * m.B₁)ᵀ

def Theta332Model.rightSuffC [DecidableEq γ₁]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    ∀ c : Fin 2, Matrix (arm2Dim γ₁ γ₀ c) γ₁ K
  | ⟨0, _⟩ => (1 : Matrix γ₁ γ₁ K)
  | ⟨1, _⟩ => m.Cᵀ

def Theta332Model.evalLeftObs [Fintype α₀] [Fintype α₁] [Fintype β₀] [Fintype β₁] [Fintype γ₀]
    [DecidableEq α₀] [DecidableEq β₀] [DecidableEq γ₀]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (l₁ l₂ : Fin 3) (c : Fin 2)
    (a : arm3Dim α₀ α₁ α₂ l₁) (b : arm3Dim β₀ β₁ β₂ l₂) (g : arm2Dim γ₀ γ₁ c) : K :=
  ∑ i₀ : α₀, ∑ j₀ : β₀, ∑ k₀ : γ₀,
    m.leftPrefA l₁ a i₀ * m.leftPrefB l₂ b j₀ * m.leftPrefC c g k₀ * m.L i₀ j₀ k₀

def Theta332Model.evalRightObs [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₁]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (r₁ r₂ : Fin 3) (c : Fin 2)
    (a : arm3Dim α₂ α₁ α₀ r₁) (b : arm3Dim β₂ β₁ β₀ r₂) (g : arm2Dim γ₁ γ₀ c) : K :=
  ∑ i₂ : α₂, ∑ j₂ : β₂, ∑ k₁ : γ₁,
    m.rightSuffA r₁ a i₂ * m.rightSuffB r₂ b j₂ * m.rightSuffC c g k₁ * m.R i₂ j₂ k₁

def Theta332Pair.world (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Bool → Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁
  | false => P.m₀
  | true => P.m₁

def Theta332Pair.Satisfies
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (S : Theta332Suite) : Prop :=
  (S.eqA = true → P.m₀.A = P.m₁.A) ∧
  (S.eqB = true → P.m₀.B = P.m₁.B) ∧
  (∀ (l₁ l₂ : Fin 3) (c : Fin 2), S.f.testBit (tripleBit l₁ l₂ c) = true →
    P.m₀.evalLeftObs l₁ l₂ c = P.m₁.evalLeftObs l₁ l₂ c) ∧
  (∀ (r₁ r₂ : Fin 3) (c : Fin 2), S.g.testBit (tripleBit r₁ r₂ c) = true →
    P.m₀.evalRightObs r₁ r₂ c = P.m₁.evalRightObs r₁ r₂ c)

end ModelDefs

/-- All-dimension entailment of `S` over a commutative ring `K` (arbitrary finite rectangular
dimensions `Fin d`, arbitrary singular matrices). -/
def Theta332Suite.EntailsAllDims (K : Type*) [CommRing K] (S : Theta332Suite) : Prop :=
  ∀ (a0 a1 a2 b0 b1 b2 c0 c1 : ℕ)
    (P : Theta332Pair K (Fin a0) (Fin a1) (Fin a2) (Fin b0) (Fin b1) (Fin b2) (Fin c0) (Fin c1)),
    P.Satisfies S → P.m₀.evalZ = P.m₁.evalZ

/-- Separation of `S` at wire width `≤ w` over a commutative ring `K`. -/
def Theta332Suite.SeparatedAtWidth (K : Type*) [CommRing K] (w : ℕ) (S : Theta332Suite) : Prop :=
  ∃ (a0 a1 a2 b0 b1 b2 c0 c1 : ℕ),
    a0 ≤ w ∧ a1 ≤ w ∧ a2 ≤ w ∧ b0 ≤ w ∧ b1 ≤ w ∧ b2 ≤ w ∧ c0 ≤ w ∧ c1 ≤ w ∧
    ∃ (P : Theta332Pair K (Fin a0) (Fin a1) (Fin a2) (Fin b0) (Fin b1) (Fin b2) (Fin c0) (Fin c1)),
      P.Satisfies S ∧ P.m₀.evalZ ≠ P.m₁.evalZ

/-- Partial order on suites (`S₁ ≤ S₂` means `S₂` observes every premise of `S₁`). -/
def Theta332Suite.SubSuite (S₁ S₂ : Theta332Suite) : Prop :=
  (S₁.eqA = true → S₂.eqA = true) ∧
  (S₁.eqB = true → S₂.eqB = true) ∧
  (∀ j : Fin 18, S₁.f.testBit j.val = true → S₂.f.testBit j.val = true) ∧
  (∀ j : Fin 18, S₁.g.testBit j.val = true → S₂.g.testBit j.val = true)

/-- Upward closure of all-dimension entailment (`sos_up` soundness). -/
theorem entailsAllDims_mono {K : Type*} [CommRing K] {S₁ S₂ : Theta332Suite}
    (hSub : S₁.SubSuite S₂) (hEnt : S₁.EntailsAllDims K) : S₂.EntailsAllDims K :=
  fun a0 a1 a2 b0 b1 b2 c0 c1 P hSat =>
    hEnt a0 a1 a2 b0 b1 b2 c0 c1 P
      ⟨fun h => hSat.1 (hSub.1 h), fun h => hSat.2.1 (hSub.2.1 h),
       fun l₁ l₂ c hb => hSat.2.2.1 l₁ l₂ c (hSub.2.2.1 ⟨tripleBit l₁ l₂ c, tripleBit_lt_18 l₁ l₂ c⟩ hb),
       fun r₁ r₂ c hb => hSat.2.2.2 r₁ r₂ c (hSub.2.2.2 ⟨tripleBit r₁ r₂ c, tripleBit_lt_18 r₁ r₂ c⟩ hb)⟩

/-- Downward closure of width-`w` separation (`sos_down` soundness). -/
theorem separatedAtWidth_anti {K : Type*} [CommRing K] {w : ℕ} {S₁ S₂ : Theta332Suite}
    (hSub : S₁.SubSuite S₂) (hSep : S₂.SeparatedAtWidth K w) : S₁.SeparatedAtWidth K w := by
  obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, P, hSat, hNe⟩ := hSep
  exact ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, P,
    ⟨fun h => hSat.1 (hSub.1 h), fun h => hSat.2.1 (hSub.2.1 h),
     fun l₁ l₂ c hb => hSat.2.2.1 l₁ l₂ c (hSub.2.2.1 ⟨tripleBit l₁ l₂ c, tripleBit_lt_18 l₁ l₂ c⟩ hb),
     fun r₁ r₂ c hb => hSat.2.2.2 r₁ r₂ c (hSub.2.2.2 ⟨tripleBit r₁ r₂ c, tripleBit_lt_18 r₁ r₂ c⟩ hb)⟩, hNe⟩

/-- Width monotonicity of separation. -/
theorem separatedAtWidth_mono_width {K : Type*} [CommRing K] {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂)
    {S : Theta332Suite} (hSep : S.SeparatedAtWidth K w₁) : S.SeparatedAtWidth K w₂ := by
  obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, P, hSat, hNe⟩ := hSep
  exact ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0.trans hw, ha1.trans hw, ha2.trans hw,
    hb0.trans hw, hb1.trans hw, hb2.trans hw, hc0.trans hw, hc1.trans hw, P, hSat, hNe⟩

/-- Zero-overlap soundness: no suite can be simultaneously proved all-dims and separated at width `w`. -/
theorem not_entails_and_separated {K : Type*} [CommRing K] {w : ℕ} {S : Theta332Suite}
    (hEnt : S.EntailsAllDims K) (hSep : S.SeparatedAtWidth K w) : False := by
  obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, _, _, _, _, _, _, _, _, P, hSat, hNe⟩ := hSep
  exact hNe (hEnt a0 a1 a2 b0 b1 b2 c0 c1 P hSat)

/-- **Uniform Cutoff-2 Closure Principle (`eq=11` and `eq=10`):**
If every suite in a family `ℱ` is either covered upward by an all-dimension entailment proof or
covered downward by a width-`≤ 2` separator, then `ℱ` has uniform cutoff `≤ 2`. -/
theorem cutoff_two_of_partition {K : Type*} [CommRing K] (ℱ : Theta332Suite → Prop)
    (hCover : ∀ S, ℱ S → S.EntailsAllDims K ∨ S.SeparatedAtWidth K 2) :
    ∀ S, ℱ S → (S.EntailsAllDims K ↔ ¬ S.SeparatedAtWidth K 2) := fun S hS =>
  ⟨not_entails_and_separated, fun hNotSep => (hCover S hS).resolve_right hNotSep⟩

/-! ### Tiling Closure (`(l₁, l₂, c) ∈ f` and `(2 - l₁, 2 - l₂, 1 - c) ∈ g`) -/

private lemma contract_triple_sum {K : Type*} [CommRing K]
    {A B C I₀ J₀ K₀ I₂ J₂ K₁ : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [Fintype I₀] [Fintype J₀] [Fintype K₀]
    [Fintype I₂] [Fintype J₂] [Fintype K₁]
    (pA : A → I₀ → K) (pB : B → J₀ → K) (pC : C → K₀ → K) (L : I₀ → J₀ → K₀ → K)
    (sA : A → I₂ → K) (sB : B → J₂ → K) (sC : C → K₁ → K) (R : I₂ → J₂ → K₁ → K) :
    (∑ a : A, ∑ b : B, ∑ g : C,
      (∑ i₀ : I₀, ∑ j₀ : J₀, ∑ k₀ : K₀, pA a i₀ * pB b j₀ * pC g k₀ * L i₀ j₀ k₀) *
      (∑ i₂ : I₂, ∑ j₂ : J₂, ∑ k₁ : K₁, sA a i₂ * sB b j₂ * sC g k₁ * R i₂ j₂ k₁)) =
    ∑ i₀ : I₀, ∑ i₂ : I₂, ∑ j₀ : J₀, ∑ j₂ : J₂, ∑ k₀ : K₀, ∑ k₁ : K₁,
      L i₀ j₀ k₀ * (∑ a : A, pA a i₀ * sA a i₂) * (∑ b : B, pB b j₀ * sB b j₂) *
      (∑ g : C, pC g k₀ * sC g k₁) * R i₂ j₂ k₁ := by
  let F (x : A × B × C) (y : (I₀ × I₂) × (J₀ × J₂) × (K₀ × K₁)) : K :=
    L y.1.1 y.2.1.1 y.2.2.1 * (pA x.1 y.1.1 * sA x.1 y.1.2) *
    (pB x.2.1 y.2.1.1 * sB x.2.1 y.2.1.2) *
    (pC x.2.2 y.2.2.1 * sC x.2.2 y.2.2.2) * R y.1.2 y.2.1.2 y.2.2.2
  have hL : (∑ a : A, ∑ b : B, ∑ g : C,
      (∑ i₀ : I₀, ∑ j₀ : J₀, ∑ k₀ : K₀, pA a i₀ * pB b j₀ * pC g k₀ * L i₀ j₀ k₀) *
      (∑ i₂ : I₂, ∑ j₂ : J₂, ∑ k₁ : K₁, sA a i₂ * sB b j₂ * sC g k₁ * R i₂ j₂ k₁)) =
      ∑ x : A × B × C, ∑ y : (I₀ × I₂) × (J₀ × J₂) × (K₀ × K₁), F x y := by
    simp only [Fintype.sum_prod_type, F]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun g _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ t : I₀ → J₀ → K₀ → I₂ → J₂ → K₁ → K,
        (∑ i₀, ∑ j₀, ∑ k₀, ∑ i₂, ∑ j₂, ∑ k₁, t i₀ j₀ k₀ i₂ j₂ k₁) =
        ∑ i₀, ∑ i₂, ∑ j₀, ∑ j₂, ∑ k₀, ∑ k₁, t i₀ j₀ k₀ i₂ j₂ k₁ := fun t =>
      Finset.sum_congr rfl fun i₀ _ => by
        calc ∑ j₀, ∑ k₀, ∑ i₂, ∑ j₂, ∑ k₁, t i₀ j₀ k₀ i₂ j₂ k₁
            = ∑ j₀, ∑ i₂, ∑ k₀, ∑ j₂, ∑ k₁, t i₀ j₀ k₀ i₂ j₂ k₁ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i₂, ∑ j₀, ∑ k₀, ∑ j₂, ∑ k₁, t i₀ j₀ k₀ i₂ j₂ k₁ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₂ _ =>
        Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k₁ _ => by ring
  have hR : (∑ i₀ : I₀, ∑ i₂ : I₂, ∑ j₀ : J₀, ∑ j₂ : J₂, ∑ k₀ : K₀, ∑ k₁ : K₁,
      L i₀ j₀ k₀ * (∑ a : A, pA a i₀ * sA a i₂) * (∑ b : B, pB b j₀ * sB b j₂) *
      (∑ g : C, pC g k₀ * sC g k₁) * R i₂ j₂ k₁) =
      ∑ y : (I₀ × I₂) × (J₀ × J₂) × (K₀ × K₁), ∑ x : A × B × C, F x y := by
    simp only [Fintype.sum_prod_type, F]
    refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₂ _ =>
        Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k₁ _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ g, ∑ b, ∑ a,
          L i₀ j₀ k₀ * (pA a i₀ * sA a i₂) * (pB b j₀ * sB b j₂) * (pC g k₀ * sC g k₁) * R i₂ j₂ k₁
        = ∑ g, ∑ a, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ g, ∑ b, _ := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ g, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hL, hR, Finset.sum_comm]

private lemma sum_leftPrefA_rightSuffA {K : Type*} [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [DecidableEq α₀] [DecidableEq α₂]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (l₁ : Fin 3) (i₀ : α₀) (i₂ : α₂) :
    (∑ a : arm3Dim α₀ α₁ α₂ l₁,
      m.leftPrefA l₁ a i₀ * m.rightSuffA ⟨2 - l₁.val, by omega⟩ (arm3CompEquiv l₁ a) i₂) =
    m.A i₂ i₀ := by
  fin_cases l₁ <;> dsimp only
  · change ∑ a : α₀, (1 : Matrix α₀ α₀ K) a i₀ * (m.A₂ * m.A₁)ᵀ a i₂ = (m.A₂ * m.A₁) i₂ i₀
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change ∑ a : α₁, m.A₁ a i₀ * m.A₂ᵀ a i₂ = (m.A₂ * m.A₁) i₂ i₀
    simp [Matrix.mul_apply, mul_comm]
  · change ∑ a : α₂, (m.A₂ * m.A₁) a i₀ * (1 : Matrix α₂ α₂ K) a i₂ = (m.A₂ * m.A₁) i₂ i₀
    rw [Finset.sum_eq_single i₂]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_leftPrefB_rightSuffB {K : Type*} [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype β₀] [Fintype β₁] [Fintype β₂] [DecidableEq β₀] [DecidableEq β₂]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (l₂ : Fin 3) (j₀ : β₀) (j₂ : β₂) :
    (∑ b : arm3Dim β₀ β₁ β₂ l₂,
      m.leftPrefB l₂ b j₀ * m.rightSuffB ⟨2 - l₂.val, by omega⟩ (arm3CompEquiv l₂ b) j₂) =
    m.B j₂ j₀ := by
  fin_cases l₂ <;> dsimp only
  · change ∑ b : β₀, (1 : Matrix β₀ β₀ K) b j₀ * (m.B₂ * m.B₁)ᵀ b j₂ = (m.B₂ * m.B₁) j₂ j₀
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change ∑ b : β₁, m.B₁ b j₀ * m.B₂ᵀ b j₂ = (m.B₂ * m.B₁) j₂ j₀
    simp [Matrix.mul_apply, mul_comm]
  · change ∑ b : β₂, (m.B₂ * m.B₁) b j₀ * (1 : Matrix β₂ β₂ K) b j₂ = (m.B₂ * m.B₁) j₂ j₀
    rw [Finset.sum_eq_single j₂]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_leftPrefC_rightSuffC {K : Type*} [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype γ₀] [Fintype γ₁] [DecidableEq γ₀] [DecidableEq γ₁]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (c : Fin 2) (k₀ : γ₀) (k₁ : γ₁) :
    (∑ g : arm2Dim γ₀ γ₁ c,
      m.leftPrefC c g k₀ * m.rightSuffC ⟨1 - c.val, by omega⟩ (arm2CompEquiv c g) k₁) =
    m.C k₁ k₀ := by
  fin_cases c <;> dsimp only
  · change ∑ g : γ₀, (1 : Matrix γ₀ γ₀ K) g k₀ * m.Cᵀ g k₁ = m.C k₁ k₀
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro g _ hg; simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change ∑ g : γ₁, m.C g k₀ * (1 : Matrix γ₁ γ₁ K) g k₁ = m.C k₁ k₀
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro g _ hg; simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **1-Step Tiling Closure (`19b-singular-332.md` §1):**
If `(l₁, l₂, c) ∈ f` and the complementary `(2 - l₁, 2 - l₂, 1 - c) ∈ g` are both observed,
then `Z₀ = Z₁` over **every** `[CommRing K]` in **all** finite dimensions. -/
theorem tiling_entails {K : Type*} [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (l₁ l₂ : Fin 3) (c : Fin 2)
    (hL : P.m₀.evalLeftObs l₁ l₂ c = P.m₁.evalLeftObs l₁ l₂ c)
    (hR : P.m₀.evalRightObs ⟨2 - l₁.val, by omega⟩ ⟨2 - l₂.val, by omega⟩ ⟨1 - c.val, by omega⟩ =
          P.m₁.evalRightObs ⟨2 - l₁.val, by omega⟩ ⟨2 - l₂.val, by omega⟩ ⟨1 - c.val, by omega⟩) :
    P.m₀.evalZ = P.m₁.evalZ := by
  have hFactor : ∀ m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁,
      m.evalZ = ∑ a : arm3Dim α₀ α₁ α₂ l₁, ∑ b : arm3Dim β₀ β₁ β₂ l₂, ∑ g : arm2Dim γ₀ γ₁ c,
        m.evalLeftObs l₁ l₂ c a b g *
        m.evalRightObs ⟨2 - l₁.val, by omega⟩ ⟨2 - l₂.val, by omega⟩ ⟨1 - c.val, by omega⟩
          (arm3CompEquiv l₁ a) (arm3CompEquiv l₂ b) (arm2CompEquiv c g) := fun m => by
    symm
    have h := contract_triple_sum (m.leftPrefA l₁) (m.leftPrefB l₂) (m.leftPrefC c) m.L
      (fun a i₂ => m.rightSuffA ⟨2 - l₁.val, by omega⟩ (arm3CompEquiv l₁ a) i₂)
      (fun b j₂ => m.rightSuffB ⟨2 - l₂.val, by omega⟩ (arm3CompEquiv l₂ b) j₂)
      (fun g k₁ => m.rightSuffC ⟨1 - c.val, by omega⟩ (arm2CompEquiv c g) k₁) m.R
    simp only [Theta332Model.evalLeftObs, Theta332Model.evalRightObs]
    rw [h]
    simp only [sum_leftPrefA_rightSuffA, sum_leftPrefB_rightSuffB, sum_leftPrefC_rightSuffC,
      Theta332Model.evalZ]
  rw [hFactor P.m₀, hFactor P.m₁, hL, hR]

/-! ### Symmetry Group: Left-Right Reflection (`revLR`) and Arm Swap (`swapAB`) -/

def Theta332Model.revLR {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Theta332Model K α₂ α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ :=
  ⟨m.R, m.L, m.A₂ᵀ, m.A₁ᵀ, m.B₂ᵀ, m.B₁ᵀ, m.Cᵀ⟩

def Theta332Pair.revLR {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Theta332Pair K α₂ α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ :=
  ⟨P.m₀.revLR, P.m₁.revLR⟩

def Theta332Suite.revLR (S : Theta332Suite) : Theta332Suite :=
  ⟨S.g, S.f, S.eqA, S.eqB⟩

lemma Theta332Model.revLR_A {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₁] (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) : m.revLR.A = m.Aᵀ := by
  simp [Theta332Model.A, Theta332Model.revLR, Matrix.transpose_mul]

lemma Theta332Model.revLR_B {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype β₁] (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) : m.revLR.B = m.Bᵀ := by
  simp [Theta332Model.B, Theta332Model.revLR, Matrix.transpose_mul]

lemma Theta332Model.revLR_evalZ {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    m.revLR.evalZ = m.evalZ := by
  simp only [Theta332Model.evalZ, Theta332Model.revLR_A, Theta332Model.revLR_B]
  simp only [Theta332Model.revLR, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k₁ _ => by ring

lemma Theta332Model.revLR_evalLeftObs {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (r₁ r₂ : Fin 3) (c : Fin 2) :
    m.revLR.evalLeftObs r₁ r₂ c = m.evalRightObs r₁ r₂ c := by
  funext a b g
  simp only [Theta332Model.evalLeftObs, Theta332Model.evalRightObs]
  refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ =>
    Finset.sum_congr rfl fun k₁ _ => ?_
  have hA : m.revLR.leftPrefA r₁ a i₂ = m.rightSuffA r₁ a i₂ := by
    fin_cases r₁ <;> dsimp only
    · rfl
    · rfl
    · change (m.A₁ᵀ * m.A₂ᵀ) a i₂ = (m.A₂ * m.A₁)ᵀ a i₂; rw [Matrix.transpose_mul]
  have hB : m.revLR.leftPrefB r₂ b j₂ = m.rightSuffB r₂ b j₂ := by
    fin_cases r₂ <;> dsimp only
    · rfl
    · rfl
    · change (m.B₁ᵀ * m.B₂ᵀ) b j₂ = (m.B₂ * m.B₁)ᵀ b j₂; rw [Matrix.transpose_mul]
  have hC : m.revLR.leftPrefC c g k₁ = m.rightSuffC c g k₁ := by fin_cases c <;> rfl
  rw [hA, hB, hC]; rfl

lemma Theta332Model.revLR_evalRightObs {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (l₁ l₂ : Fin 3) (c : Fin 2) :
    m.revLR.evalRightObs l₁ l₂ c = m.evalLeftObs l₁ l₂ c := by
  funext a b g
  simp only [Theta332Model.evalLeftObs, Theta332Model.evalRightObs]
  refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun j₀ _ =>
    Finset.sum_congr rfl fun k₀ _ => ?_
  have hA : m.revLR.rightSuffA l₁ a i₀ = m.leftPrefA l₁ a i₀ := by
    fin_cases l₁ <;> dsimp only
    · rfl
    · rfl
    · change (m.A₁ᵀ * m.A₂ᵀ)ᵀ a i₀ = (m.A₂ * m.A₁) a i₀; rw [Matrix.transpose_mul]; rfl
  have hB : m.revLR.rightSuffB l₂ b j₀ = m.leftPrefB l₂ b j₀ := by
    fin_cases l₂ <;> dsimp only
    · rfl
    · rfl
    · change (m.B₁ᵀ * m.B₂ᵀ)ᵀ b j₀ = (m.B₂ * m.B₁) b j₀; rw [Matrix.transpose_mul]; rfl
  have hC : m.revLR.rightSuffC c g k₀ = m.leftPrefC c g k₀ := by fin_cases c <;> rfl
  rw [hA, hB, hC]; rfl

lemma Theta332Pair.revLR_satisfies_iff {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (S : Theta332Suite) :
    P.revLR.Satisfies S.revLR ↔ P.Satisfies S := by
  simp only [Theta332Pair.Satisfies, Theta332Pair.revLR, Theta332Suite.revLR,
    Theta332Model.revLR_A, Theta332Model.revLR_B,
    Theta332Model.revLR_evalLeftObs, Theta332Model.revLR_evalRightObs, Matrix.transpose_inj]
  tauto

/-- Left-right reflection preserves all-dimension entailment. -/
theorem revLR_entails_iff {K : Type*} [CommRing K] (S : Theta332Suite) :
    S.revLR.EntailsAllDims K ↔ S.EntailsAllDims K := by
  constructor
  · intro h a0 a1 a2 b0 b1 b2 c0 c1 P hSat
    simpa [Theta332Pair.revLR, Theta332Model.revLR_evalZ] using
      h a2 a1 a0 b2 b1 b0 c1 c0 P.revLR ((P.revLR_satisfies_iff S).mpr hSat)
  · intro h a0 a1 a2 b0 b1 b2 c0 c1 P hSat
    have hSrr : S.revLR.revLR = S := by cases S; rfl
    have hSat' : P.revLR.Satisfies S := by
      rw [← hSrr]; exact (P.revLR_satisfies_iff S.revLR).mpr hSat
    simpa [Theta332Pair.revLR, Theta332Model.revLR_evalZ] using h a2 a1 a0 b2 b1 b0 c1 c0 P.revLR hSat'

/-- Left-right reflection preserves width-`w` separation. -/
theorem revLR_separated_iff {K : Type*} [CommRing K] (w : ℕ) (S : Theta332Suite) :
    S.revLR.SeparatedAtWidth K w ↔ S.SeparatedAtWidth K w := by
  constructor
  · rintro ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, P, hSat, hNe⟩
    have hSrr : S.revLR.revLR = S := by cases S; rfl
    refine ⟨a2, a1, a0, b2, b1, b0, c1, c0, ha2, ha1, ha0, hb2, hb1, hb0, hc1, hc0, P.revLR,
      by rw [← hSrr]; exact (P.revLR_satisfies_iff S.revLR).mpr hSat,
      by simpa [Theta332Pair.revLR, Theta332Model.revLR_evalZ] using hNe⟩
  · rintro ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, P, hSat, hNe⟩
    exact ⟨a2, a1, a0, b2, b1, b0, c1, c0, ha2, ha1, ha0, hb2, hb1, hb0, hc1, hc0, P.revLR,
      (P.revLR_satisfies_iff S).mpr hSat,
      by simpa [Theta332Pair.revLR, Theta332Model.revLR_evalZ] using hNe⟩

def Theta332Model.swapAB {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Theta332Model K β₀ β₁ β₂ α₀ α₁ α₂ γ₀ γ₁ :=
  ⟨fun j i k => m.L i j k, fun j i k => m.R i j k, m.B₁, m.B₂, m.A₁, m.A₂, m.C⟩

def Theta332Pair.swapAB {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Theta332Pair K β₀ β₁ β₂ α₀ α₁ α₂ γ₀ γ₁ :=
  ⟨P.m₀.swapAB, P.m₁.swapAB⟩

/-- Bit permutation swapping long-arm depths `l₁ ↔ l₂` in an 18-bit mask. -/
def swapABMask (m : ℕ) : ℕ :=
  (List.finRange 18).foldl
    (fun acc j =>
      if m.testBit j.val then acc ||| (1 <<< (6 * ((j.val / 2) % 3) + 2 * (j.val / 6) + j.val % 2))
      else acc)
    0

def Theta332Suite.swapAB (S : Theta332Suite) : Theta332Suite :=
  ⟨swapABMask S.f, swapABMask S.g, S.eqB, S.eqA⟩

private lemma testBit_one_shiftLeft (m k : ℕ) : (1 <<< m).testBit k = decide (m = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : m ≤ k
  · by_cases heq : m = k
    · subst heq; simp
    · have hne : k - m ≠ 0 := by omega
      have h1 : (1 : ℕ).testBit (k - m) = false := by
        cases hd : k - m with
        | zero => exact absurd hd hne
        | succ n => simp [Nat.testBit_succ]
      simp [hle, heq, h1]
  · have hne : m ≠ k := by omega
    simp [hle, hne]

private lemma testBit_foldl_setBits {ι : Type*} (L : List ι) (p : ι → Bool) (pos : ι → ℕ)
    (init k : ℕ) :
    (L.foldl (fun acc x => if p x then acc ||| (1 <<< pos x) else acc) init).testBit k =
      (init.testBit k || L.any (fun x => p x && decide (pos x = k))) := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    cases hp : p a
    · simp
    · simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]

private lemma swapABBit_iff (l₁ l₂ : Fin 3) (c : Fin 2) (x : Fin 18) :
    (6 * ((x.val / 2) % 3) + 2 * (x.val / 6) + x.val % 2 = tripleBit l₁ l₂ c) ↔
    x.val = tripleBit l₂ l₁ c := by
  revert l₁ l₂ c x; decide

lemma swapABMask_testBit (m : ℕ) (l₁ l₂ : Fin 3) (c : Fin 2) :
    (swapABMask m).testBit (tripleBit l₁ l₂ c) = m.testBit (tripleBit l₂ l₁ c) := by
  unfold swapABMask
  rw [testBit_foldl_setBits]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases hb : m.testBit (tripleBit l₂ l₁ c)
  · rw [List.any_eq_false]
    intro x _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro htx heq
    rw [(swapABBit_iff l₁ l₂ c x).mp heq, hb] at htx; exact Bool.false_ne_true htx
  · rw [List.any_eq_true]
    refine ⟨⟨tripleBit l₂ l₁ c, tripleBit_lt_18 l₂ l₁ c⟩, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb, (swapABBit_iff l₁ l₂ c ⟨tripleBit l₂ l₁ c, tripleBit_lt_18 l₂ l₁ c⟩).mpr rfl⟩

lemma Theta332Model.swapAB_evalZ {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    m.swapAB.evalZ = m.evalZ := by
  simp only [Theta332Model.evalZ, Theta332Model.A, Theta332Model.B, Theta332Model.swapAB]
  have hSwap4 : ∀ F : β₀ → β₂ → α₀ → α₂ → K,
      (∑ j₀, ∑ j₂, ∑ i₀, ∑ i₂, F j₀ j₂ i₀ i₂) = ∑ i₀, ∑ i₂, ∑ j₀, ∑ j₂, F j₀ j₂ i₀ i₂ := fun F => by
    calc ∑ j₀, ∑ j₂, ∑ i₀, ∑ i₂, F j₀ j₂ i₀ i₂
        = ∑ j₀, ∑ i₀, ∑ j₂, ∑ i₂, F j₀ j₂ i₀ i₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₀, ∑ j₀, ∑ j₂, ∑ i₂, F j₀ j₂ i₀ i₂ := Finset.sum_comm
      _ = ∑ i₀, ∑ j₀, ∑ i₂, ∑ j₂, F j₀ j₂ i₀ i₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hSwap4]
  refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₂ _ =>
      Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k₁ _ => by ring

lemma Theta332Model.swapAB_evalLeftObs {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype β₀] [Fintype β₁] [Fintype γ₀]
    [DecidableEq α₀] [DecidableEq β₀] [DecidableEq γ₀]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (l₁ l₂ : Fin 3) (c : Fin 2)
    (b : arm3Dim β₀ β₁ β₂ l₁) (a : arm3Dim α₀ α₁ α₂ l₂) (g : arm2Dim γ₀ γ₁ c) :
    m.swapAB.evalLeftObs l₁ l₂ c b a g = m.evalLeftObs l₂ l₁ c a b g := by
  simp only [Theta332Model.evalLeftObs]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun j₀ _ =>
    Finset.sum_congr rfl fun k₀ _ => ?_
  have h1 : m.swapAB.leftPrefA l₁ b j₀ = m.leftPrefB l₁ b j₀ := by fin_cases l₁ <;> rfl
  have h2 : m.swapAB.leftPrefB l₂ a i₀ = m.leftPrefA l₂ a i₀ := by fin_cases l₂ <;> rfl
  have h3 : m.swapAB.leftPrefC c g k₀ = m.leftPrefC c g k₀ := by fin_cases c <;> rfl
  rw [h1, h2, h3]
  change m.leftPrefB l₁ b j₀ * m.leftPrefA l₂ a i₀ * m.leftPrefC c g k₀ * m.L i₀ j₀ k₀ = _; ring

lemma Theta332Model.swapAB_evalRightObs {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₁]
    (m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (r₁ r₂ : Fin 3) (c : Fin 2)
    (b : arm3Dim β₂ β₁ β₀ r₁) (a : arm3Dim α₂ α₁ α₀ r₂) (g : arm2Dim γ₁ γ₀ c) :
    m.swapAB.evalRightObs r₁ r₂ c b a g = m.evalRightObs r₂ r₁ c a b g := by
  simp only [Theta332Model.evalRightObs]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ =>
    Finset.sum_congr rfl fun k₁ _ => ?_
  have h1 : m.swapAB.rightSuffA r₁ b j₂ = m.rightSuffB r₁ b j₂ := by fin_cases r₁ <;> rfl
  have h2 : m.swapAB.rightSuffB r₂ a i₂ = m.rightSuffA r₂ a i₂ := by fin_cases r₂ <;> rfl
  have h3 : m.swapAB.rightSuffC c g k₁ = m.rightSuffC c g k₁ := by fin_cases c <;> rfl
  rw [h1, h2, h3]
  change m.rightSuffB r₁ b j₂ * m.rightSuffA r₂ a i₂ * m.rightSuffC c g k₁ * m.R i₂ j₂ k₁ = _; ring

lemma Theta332Pair.swapAB_satisfies_iff {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (S : Theta332Suite) :
    P.swapAB.Satisfies S.swapAB ↔ P.Satisfies S := by
  simp only [Theta332Pair.Satisfies, Theta332Pair.swapAB, Theta332Suite.swapAB, swapABMask_testBit]
  change (S.eqB = true → P.m₀.B = P.m₁.B) ∧ (S.eqA = true → P.m₀.A = P.m₁.A) ∧ _ ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, ?_, ?_⟩
    · intro l₁ l₂ c hb
      funext a b g
      have h := congrFun (congrFun (congrFun (h3 l₂ l₁ c hb) b) a) g
      simpa [Theta332Model.swapAB_evalLeftObs] using h
    · intro r₁ r₂ c hb
      funext a b g
      have h := congrFun (congrFun (congrFun (h4 r₂ r₁ c hb) b) a) g
      simpa [Theta332Model.swapAB_evalRightObs] using h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, ?_, ?_⟩
    · intro l₁ l₂ c hb
      funext b a g
      have h := congrFun (congrFun (congrFun (h3 l₂ l₁ c hb) a) b) g
      simpa [Theta332Model.swapAB_evalLeftObs] using h
    · intro r₁ r₂ c hb
      funext b a g
      have h := congrFun (congrFun (congrFun (h4 r₂ r₁ c hb) a) b) g
      simpa [Theta332Model.swapAB_evalRightObs] using h

/-- Arm swap `A ↔ B` preserves all-dimension entailment (`eq=01 ↔ eq=10`). -/
theorem swapAB_entails_iff {K : Type*} [CommRing K] (S : Theta332Suite) :
    S.swapAB.EntailsAllDims K ↔ S.EntailsAllDims K := by
  have hSwap2 : ∀ (m : ℕ) (l₁ l₂ : Fin 3) (c : Fin 2),
      (swapABMask (swapABMask m)).testBit (tripleBit l₁ l₂ c) = m.testBit (tripleBit l₁ l₂ c) :=
    fun m l₁ l₂ c => by rw [swapABMask_testBit, swapABMask_testBit]
  constructor
  · intro h a0 a1 a2 b0 b1 b2 c0 c1 P hSat
    simpa [Theta332Pair.swapAB, Theta332Model.swapAB_evalZ] using
      h b0 b1 b2 a0 a1 a2 c0 c1 P.swapAB ((P.swapAB_satisfies_iff S).mpr hSat)
  · intro h a0 a1 a2 b0 b1 b2 c0 c1 P hSat
    have h1 := (P.swapAB_satisfies_iff S.swapAB).mpr hSat
    have hSat' : P.swapAB.Satisfies S :=
      ⟨h1.1, h1.2.1,
       fun l₁ l₂ c hb => h1.2.2.1 l₁ l₂ c (by simpa [Theta332Suite.swapAB, hSwap2] using hb),
       fun r₁ r₂ c hb => h1.2.2.2 r₁ r₂ c (by simpa [Theta332Suite.swapAB, hSwap2] using hb)⟩
    simpa [Theta332Pair.swapAB, Theta332Model.swapAB_evalZ] using h b0 b1 b2 a0 a1 a2 c0 c1 P.swapAB hSat'

/-- Arm swap `A ↔ B` preserves width-`w` separation. -/
theorem swapAB_separated_iff {K : Type*} [CommRing K] (w : ℕ) (S : Theta332Suite) :
    S.swapAB.SeparatedAtWidth K w ↔ S.SeparatedAtWidth K w := by
  have hSwap2 : ∀ (m : ℕ) (l₁ l₂ : Fin 3) (c : Fin 2),
      (swapABMask (swapABMask m)).testBit (tripleBit l₁ l₂ c) = m.testBit (tripleBit l₁ l₂ c) :=
    fun m l₁ l₂ c => by rw [swapABMask_testBit, swapABMask_testBit]
  constructor
  · rintro ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, P, hSat, hNe⟩
    have h1 := (P.swapAB_satisfies_iff S.swapAB).mpr hSat
    exact ⟨b0, b1, b2, a0, a1, a2, c0, c1, hb0, hb1, hb2, ha0, ha1, ha2, hc0, hc1, P.swapAB,
      ⟨h1.1, h1.2.1,
       fun l₁ l₂ c hb => h1.2.2.1 l₁ l₂ c (by simpa [Theta332Suite.swapAB, hSwap2] using hb),
       fun r₁ r₂ c hb => h1.2.2.2 r₁ r₂ c (by simpa [Theta332Suite.swapAB, hSwap2] using hb)⟩,
      by simpa [Theta332Pair.swapAB, Theta332Model.swapAB_evalZ] using hNe⟩
  · rintro ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, P, hSat, hNe⟩
    exact ⟨b0, b1, b2, a0, a1, a2, c0, c1, hb0, hb1, hb2, ha0, ha1, ha2, hc0, hc1, P.swapAB,
      (P.swapAB_satisfies_iff S).mpr hSat,
      by simpa [Theta332Pair.swapAB, Theta332Model.swapAB_evalZ] using hNe⟩

/-! ### Generic Fast Bitmask Reachability Engine (for `Fin 32` and `Fin 128`) -/

def adjMaskFin {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  (List.finRange n).foldl (fun acc v => if adj u v then acc ||| (1 <<< v.val) else acc) 0

def reachStepTable {n : ℕ} (tbl : List (Fin n × ℕ)) (S : ℕ) : ℕ :=
  tbl.foldl (fun acc p => if S.testBit p.1.val then acc ||| p.2 else acc) S

def reachFixTable {n : ℕ} (tbl : List (Fin n × ℕ)) : ℕ → ℕ → ℕ
  | 0, S => S
  | fuel + 1, S =>
    let S' := reachStepTable tbl S
    if S' == S then S else reachFixTable tbl fuel S'

def reachMaskFin {n : ℕ} (steps : ℕ) (adj : Fin n → Fin n → Bool) (s : Fin n) : ℕ :=
  let tbl := (List.finRange n).map (fun u => (u, adjMaskFin adj u))
  reachFixTable tbl steps (1 <<< s.val)

private lemma adjMaskFin_testBit_sound {n : ℕ} (adj : Fin n → Fin n → Bool)
    (u v : Fin n) (h : (adjMaskFin adj u).testBit v.val = true) : adj u v = true := by
  unfold adjMaskFin at h
  rw [testBit_foldl_setBits] at h
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨w, _, hadj, hval⟩ := h
  rwa [← Fin.ext hval]

private lemma reachStepTable_sound {n : ℕ} (adj : Fin n → Fin n → Bool)
    (P : Fin n → Prop) (hStep : ∀ u v, P u → adj u v = true → P v)
    (tbl : List (Fin n × ℕ))
    (htbl : ∀ p ∈ tbl, ∀ v : Fin n, p.2.testBit v.val = true → adj p.1 v = true)
    (S : ℕ) (hS : ∀ u : Fin n, S.testBit u.val = true → P u) :
    ∀ v : Fin n, (reachStepTable tbl S).testBit v.val = true → P v := by
  unfold reachStepTable
  suffices hgen : ∀ (acc : ℕ), (∀ u : Fin n, acc.testBit u.val = true → P u) →
      ∀ v : Fin n,
        (tbl.foldl (fun a p => if S.testBit p.1.val then a ||| p.2 else a) acc).testBit v.val = true →
        P v from hgen S hS
  induction tbl with
  | nil => intro acc hacc v hv; exact hacc v hv
  | cons hd tl ih =>
    intro acc hacc v hv
    apply ih (fun p hp => htbl p (List.mem_cons_of_mem hd hp))
      (if S.testBit hd.1.val then acc ||| hd.2 else acc)
    · intro u hu
      split_ifs at hu with hSu
      · rw [Nat.testBit_or, Bool.or_eq_true] at hu
        rcases hu with hu1 | hu2
        · exact hacc u hu1
        · exact hStep hd.1 u (hS hd.1 hSu) (htbl hd (List.mem_cons_self ..) u hu2)
      · exact hacc u hu
    · exact hv

private lemma reachFixTable_sound {n : ℕ} (adj : Fin n → Fin n → Bool)
    (P : Fin n → Prop) (hStep : ∀ u v, P u → adj u v = true → P v)
    (tbl : List (Fin n × ℕ))
    (htbl : ∀ p ∈ tbl, ∀ v : Fin n, p.2.testBit v.val = true → adj p.1 v = true) :
    ∀ (fuel S : ℕ), (∀ u : Fin n, S.testBit u.val = true → P u) →
      ∀ v : Fin n, (reachFixTable tbl fuel S).testBit v.val = true → P v := by
  intro fuel
  induction fuel with
  | zero => intro S hS v hv; exact hS v hv
  | succ k ih =>
    intro S hS v hv
    unfold reachFixTable at hv
    dsimp only at hv
    split at hv
    · exact hS v hv
    · exact ih (reachStepTable tbl S) (reachStepTable_sound adj P hStep tbl htbl S hS) v hv

lemma reachMaskFin_sound {n : ℕ} (steps : ℕ) (adj : Fin n → Fin n → Bool) (s : Fin n)
    (P : Fin n → Prop) (hs : P s)
    (hStep : ∀ u v : Fin n, P u → adj u v = true → P v) :
    ∀ v : Fin n, (reachMaskFin steps adj s).testBit v.val = true → P v := by
  unfold reachMaskFin
  let tbl := (List.finRange n).map (fun u => (u, adjMaskFin adj u))
  have htbl : ∀ p ∈ tbl, ∀ v : Fin n, p.2.testBit v.val = true → adj p.1 v = true := by
    intro p hp v hv; rw [List.mem_map] at hp; obtain ⟨u, _, rfl⟩ := hp
    exact adjMaskFin_testBit_sound adj u v hv
  refine reachFixTable_sound adj P hStep tbl htbl steps (1 <<< s.val) ?_
  intro u hu
  simp only [testBit_one_shiftLeft, decide_eq_true_eq] at hu
  rwa [Fin.ext hu.symm]

/-! ### Elementary-Flip Closure (`flipProves_sound`) over Every `[CommRing K]` -/

/-- 7-site contraction state `x : Fin 128` (bits: `0=A₁, 1=A₂, 2=B₁, 3=B₂, 4=C, 5=L, 6=R`). -/
def evalState7 {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (x : Fin 128) : K :=
  ∑ i₀ : α₀, ∑ i₁ : α₁, ∑ i₂ : α₂,
  ∑ j₀ : β₀, ∑ j₁ : β₁, ∑ j₂ : β₂,
  ∑ k₀ : γ₀, ∑ k₁ : γ₁,
    (P.world (x.val.testBit 5)).L i₀ j₀ k₀ *
    (P.world (x.val.testBit 0)).A₁ i₁ i₀ * (P.world (x.val.testBit 1)).A₂ i₂ i₁ *
    (P.world (x.val.testBit 2)).B₁ j₁ j₀ * (P.world (x.val.testBit 3)).B₂ j₂ j₁ *
    (P.world (x.val.testBit 4)).C k₁ k₀ * (P.world (x.val.testBit 6)).R i₂ j₂ k₁

private lemma evalState7_const {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (x : Fin 128) (w : Bool)
    (hx : ∀ k < 7, x.val.testBit k = w) :
    evalState7 P x = (P.world w).evalZ := by
  simp only [evalState7, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide),
    hx 4 (by decide), hx 5 (by decide), hx 6 (by decide),
    Theta332Model.evalZ, Theta332Model.A, Theta332Model.B, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  have hReord : ∀ F : α₁ → β₀ → β₁ → β₂ → γ₀ → γ₁ → K,
      (∑ i₁, ∑ j₀, ∑ j₁, ∑ j₂, ∑ k₀, ∑ k₁, F i₁ j₀ j₁ j₂ k₀ k₁) =
      ∑ j₀, ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, ∑ i₁, F i₁ j₀ j₁ j₂ k₀ k₁ := fun F => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [Finset.sum_comm]
    calc ∑ j₁, ∑ i₁, ∑ j₂, ∑ k₀, ∑ k₁, F i₁ j₀ j₁ j₂ k₀ k₁
        = ∑ j₁, ∑ j₂, ∑ i₁, ∑ k₀, ∑ k₁, F i₁ j₀ j₁ j₂ k₀ k₁ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₂, ∑ j₁, ∑ i₁, ∑ k₀, ∑ k₁, F i₁ j₀ j₁ j₂ k₀ k₁ := Finset.sum_comm
      _ = ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, ∑ i₁, F i₁ j₀ j₁ j₂ k₀ k₁ := by
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          calc ∑ j₁, ∑ i₁, ∑ k₀, ∑ k₁, F i₁ j₀ j₁ j₂ k₀ k₁
              = ∑ j₁, ∑ k₀, ∑ i₁, ∑ k₁, F i₁ j₀ j₁ j₂ k₀ k₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k₀, ∑ j₁, ∑ i₁, ∑ k₁, F i₁ j₀ j₁ j₂ k₀ k₁ := Finset.sum_comm
            _ = ∑ k₀, ∑ j₁, ∑ k₁, ∑ i₁, F i₁ j₀ j₁ j₂ k₀ k₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hReord]
  refine Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₂ _ =>
    Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₁ _ => by ring

/-- Site mask (bits `0..4`) for left/right observation `(l₁, l₂, cm)`. -/
def siteMask7 (l₁ l₂ : Fin 3) (cm : Fin 2) (isRight : Bool) : ℕ :=
  (if cm.val = 1 then 16 else 0) +
  (if (!isRight && l₁.val ≥ 1) || (isRight && l₁.val = 2) then 1 else 0) +
  (if (!isRight && l₁.val = 2) || (isRight && l₁.val ≥ 1) then 2 else 0) +
  (if (!isRight && l₂.val ≥ 1) || (isRight && l₂.val = 2) then 4 else 0) +
  (if (!isRight && l₂.val = 2) || (isRight && l₂.val ≥ 1) then 8 else 0)

def isMonoFlip7 (x y : Fin 128) (m : ℕ) : Bool :=
  (x.val ^^^ y.val == m) && (((x.val &&& m) == 0) || ((x.val &&& m) == m))

def flipActiveMasks (f g : ℕ) (eqA eqB : Bool) : List ℕ :=
  (if eqA then [3] else []) ++ (if eqB then [12] else []) ++
  ((List.finRange 3).flatMap fun l₁ => (List.finRange 3).flatMap fun l₂ => (List.finRange 2).flatMap fun cm =>
    (if f.testBit (tripleBit l₁ l₂ cm) then [32 ||| siteMask7 l₁ l₂ cm false] else []) ++
    (if g.testBit (tripleBit l₁ l₂ cm) then [64 ||| siteMask7 l₁ l₂ cm true] else []))

def flipBfs7 (masks : List ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | fuel + 1, seen, x :: rest =>
    let p := masks.foldl (fun (acc : ℕ × List ℕ) m =>
      if ((x &&& m) == 0) || ((x &&& m) == m) then
        let y := x ^^^ m
        if acc.1.testBit y then acc else (acc.1 ||| (1 <<< y), y :: acc.2)
      else acc) (seen, rest)
    flipBfs7 masks fuel p.1 p.2

/-- Exact computable elementary-flip prover matching `flip_proves` in `19b-theta332-eq10-close.cpp`. -/
def flipProves (f g : ℕ) (eqA eqB : Bool) : Bool :=
  (flipBfs7 (flipActiveMasks f g eqA eqB) 128 1 [0]).testBit 127

private lemma isMonoFlip7_bit_eq {x y : Fin 128} {m k : ℕ}
    (hflip : isMonoFlip7 x y m = true) (hm : m.testBit k = false) :
    x.val.testBit k = y.val.testBit k := by
  unfold isMonoFlip7 at hflip
  simp only [Bool.and_eq_true, beq_iff_eq] at hflip
  have hx := congrArg (fun n => n.testBit k) hflip.1
  rw [Nat.testBit_xor, hm] at hx
  cases ha : x.val.testBit k <;> cases hb : y.val.testBit k <;> simp_all

private lemma isMonoFlip7_bits_agree {x y : Fin 128} {m i j : ℕ}
    (hflip : isMonoFlip7 x y m = true) (hi : m.testBit i = true) (hj : m.testBit j = true) :
    x.val.testBit i = x.val.testBit j ∧ y.val.testBit i = y.val.testBit j := by
  unfold isMonoFlip7 at hflip
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hflip
  have hxi := congrArg (fun n => n.testBit i) hflip.1
  have hxj := congrArg (fun n => n.testBit j) hflip.1
  rw [Nat.testBit_xor, hi] at hxi
  rw [Nat.testBit_xor, hj] at hxj
  rcases hflip.2 with h0 | hm
  · have hi0 := congrArg (fun n => n.testBit i) h0
    have hj0 := congrArg (fun n => n.testBit j) h0
    rw [Nat.testBit_and, hi, Bool.and_true, Nat.zero_testBit] at hi0
    rw [Nat.testBit_and, hj, Bool.and_true, Nat.zero_testBit] at hj0
    rw [hi0] at hxi; rw [hj0] at hxj; rw [hi0, hj0]
    cases hyi : y.val.testBit i <;> cases hyj : y.val.testBit j <;> simp_all
  · have hi1 := congrArg (fun n => n.testBit i) hm
    have hj1 := congrArg (fun n => n.testBit j) hm
    rw [Nat.testBit_and, hi, Bool.and_true] at hi1
    rw [Nat.testBit_and, hj, Bool.and_true] at hj1
    rw [hi1] at hxi; rw [hj1] at hxj; rw [hi1, hj1]
    cases hyi : y.val.testBit i <;> cases hyj : y.val.testBit j <;> simp_all

private lemma evalState7_eq_of_eqA {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (hA : P.m₀.A = P.m₁.A) {x y : Fin 128} (hflip : isMonoFlip7 x y 3 = true) :
    evalState7 P x = evalState7 P y := by
  have h2 := isMonoFlip7_bit_eq hflip (k := 2) (by decide)
  have h3 := isMonoFlip7_bit_eq hflip (k := 3) (by decide)
  have h4 := isMonoFlip7_bit_eq hflip (k := 4) (by decide)
  have h5 := isMonoFlip7_bit_eq hflip (k := 5) (by decide)
  have h6 := isMonoFlip7_bit_eq hflip (k := 6) (by decide)
  have ⟨hx01, hy01⟩ := isMonoFlip7_bits_agree hflip (i := 0) (j := 1) (by decide) (by decide)
  have hAworld : ∀ w : Bool, (P.world w).A = P.m₀.A := fun w => by cases w; rfl; exact hA.symm
  have hRewrite : ∀ (z : Fin 128), z.val.testBit 0 = z.val.testBit 1 →
      evalState7 P z =
      ∑ i₀ : α₀, ∑ i₂ : α₂, ∑ j₀ : β₀, ∑ j₁ : β₁, ∑ j₂ : β₂, ∑ k₀ : γ₀, ∑ k₁ : γ₁,
        (P.world (z.val.testBit 5)).L i₀ j₀ k₀ * P.m₀.A i₂ i₀ *
        (P.world (z.val.testBit 2)).B₁ j₁ j₀ * (P.world (z.val.testBit 3)).B₂ j₂ j₁ *
        (P.world (z.val.testBit 4)).C k₁ k₀ * (P.world (z.val.testBit 6)).R i₂ j₂ k₁ := by
    intro z hz01
    simp only [evalState7, ← hz01]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ => ?_
    calc ∑ i₁, ∑ j₀, ∑ j₁, ∑ j₂, ∑ k₀, ∑ k₁,
          (P.world (z.val.testBit 5)).L i₀ j₀ k₀ * (P.world (z.val.testBit 0)).A₁ i₁ i₀ *
          (P.world (z.val.testBit 0)).A₂ i₂ i₁ * (P.world (z.val.testBit 2)).B₁ j₁ j₀ *
          (P.world (z.val.testBit 3)).B₂ j₂ j₁ * (P.world (z.val.testBit 4)).C k₁ k₀ *
          (P.world (z.val.testBit 6)).R i₂ j₂ k₁
        = ∑ j₀, ∑ j₁, ∑ j₂, ∑ k₀, ∑ k₁, ∑ i₁,
          ((P.world (z.val.testBit 0)).A₂ i₂ i₁ * (P.world (z.val.testBit 0)).A₁ i₁ i₀) *
          ((P.world (z.val.testBit 5)).L i₀ j₀ k₀ *
           (P.world (z.val.testBit 2)).B₁ j₁ j₀ * (P.world (z.val.testBit 3)).B₂ j₂ j₁ *
           (P.world (z.val.testBit 4)).C k₁ k₀ * (P.world (z.val.testBit 6)).R i₂ j₂ k₁) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => ?_
          rw [← Finset.sum_mul]
          have hsum : (∑ i₁ : α₁, (P.world (z.val.testBit 0)).A₂ i₂ i₁ *
              (P.world (z.val.testBit 0)).A₁ i₁ i₀) = P.m₀.A i₂ i₀ := by
            rw [← hAworld (z.val.testBit 0)]; rfl
          rw [hsum]; ring
  rw [hRewrite x hx01, hRewrite y hy01, h2, h3, h4, h5, h6]

private lemma evalState7_eq_of_eqB {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (hB : P.m₀.B = P.m₁.B) {x y : Fin 128} (hflip : isMonoFlip7 x y 12 = true) :
    evalState7 P x = evalState7 P y := by
  have h0 := isMonoFlip7_bit_eq hflip (k := 0) (by decide)
  have h1 := isMonoFlip7_bit_eq hflip (k := 1) (by decide)
  have h4 := isMonoFlip7_bit_eq hflip (k := 4) (by decide)
  have h5 := isMonoFlip7_bit_eq hflip (k := 5) (by decide)
  have h6 := isMonoFlip7_bit_eq hflip (k := 6) (by decide)
  have ⟨hx23, hy23⟩ := isMonoFlip7_bits_agree hflip (i := 2) (j := 3) (by decide) (by decide)
  have hBworld : ∀ w : Bool, (P.world w).B = P.m₀.B := fun w => by cases w; rfl; exact hB.symm
  have hRewrite : ∀ (z : Fin 128), z.val.testBit 2 = z.val.testBit 3 →
      evalState7 P z =
      ∑ i₀ : α₀, ∑ i₁ : α₁, ∑ i₂ : α₂, ∑ j₀ : β₀, ∑ j₂ : β₂, ∑ k₀ : γ₀, ∑ k₁ : γ₁,
        (P.world (z.val.testBit 5)).L i₀ j₀ k₀ *
        (P.world (z.val.testBit 0)).A₁ i₁ i₀ * (P.world (z.val.testBit 1)).A₂ i₂ i₁ *
        P.m₀.B j₂ j₀ * (P.world (z.val.testBit 4)).C k₁ k₀ * (P.world (z.val.testBit 6)).R i₂ j₂ k₁ := by
    intro z hz23
    simp only [evalState7, ← hz23]
    refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₀ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => ?_
    calc ∑ j₁, ∑ k₀, ∑ k₁,
          (P.world (z.val.testBit 5)).L i₀ j₀ k₀ *
          (P.world (z.val.testBit 0)).A₁ i₁ i₀ * (P.world (z.val.testBit 1)).A₂ i₂ i₁ *
          (P.world (z.val.testBit 2)).B₁ j₁ j₀ * (P.world (z.val.testBit 2)).B₂ j₂ j₁ *
          (P.world (z.val.testBit 4)).C k₁ k₀ * (P.world (z.val.testBit 6)).R i₂ j₂ k₁
        = ∑ k₀, ∑ k₁, ∑ j₁,
          ((P.world (z.val.testBit 2)).B₂ j₂ j₁ * (P.world (z.val.testBit 2)).B₁ j₁ j₀) *
          ((P.world (z.val.testBit 5)).L i₀ j₀ k₀ *
           (P.world (z.val.testBit 0)).A₁ i₁ i₀ * (P.world (z.val.testBit 1)).A₂ i₂ i₁ *
           (P.world (z.val.testBit 4)).C k₁ k₀ * (P.world (z.val.testBit 6)).R i₂ j₂ k₁) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [← Finset.sum_mul]
          have hsum : (∑ j₁ : β₁, (P.world (z.val.testBit 2)).B₂ j₂ j₁ *
              (P.world (z.val.testBit 2)).B₁ j₁ j₀) = P.m₀.B j₂ j₀ := by
            rw [← hBworld (z.val.testBit 2)]; rfl
          rw [hsum]; ring
  rw [hRewrite x hx23, hRewrite y hy23, h0, h1, h4, h5, h6]

private lemma siteMask7_left_bits (l₁ l₂ : Fin 3) (cm : Fin 2) :
    let m := 32 ||| siteMask7 l₁ l₂ cm false
    m.testBit 5 = true ∧ m.testBit 6 = false ∧
    m.testBit 0 = decide (l₁.val ≥ 1) ∧ m.testBit 1 = decide (l₁.val = 2) ∧
    m.testBit 2 = decide (l₂.val ≥ 1) ∧ m.testBit 3 = decide (l₂.val = 2) ∧
    m.testBit 4 = decide (cm.val = 1) := by
  revert l₁ l₂ cm; decide

private lemma evalState7_factorLeft {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq β₀] [DecidableEq γ₀]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (l₁ l₂ : Fin 3) (cm : Fin 2)
    (hObs : P.m₀.evalLeftObs l₁ l₂ cm = P.m₁.evalLeftObs l₁ l₂ cm)
    {x y : Fin 128} (hflip : isMonoFlip7 x y (32 ||| siteMask7 l₁ l₂ cm false) = true) :
    evalState7 P x = evalState7 P y := by
  have hObsW : ∀ w : Bool, (P.world w).evalLeftObs l₁ l₂ cm = P.m₀.evalLeftObs l₁ l₂ cm := fun w => by
    cases w; rfl; exact hObs.symm
  let remA (z : Fin 128) : arm3Dim α₀ α₁ α₂ l₁ → α₂ → K :=
    match l₁ with
    | ⟨0, _⟩ => fun i₀ i₂ => ∑ i₁ : α₁, (P.world (z.val.testBit 0)).A₁ i₁ i₀ * (P.world (z.val.testBit 1)).A₂ i₂ i₁
    | ⟨1, _⟩ => fun i₁ i₂ => (P.world (z.val.testBit 1)).A₂ i₂ i₁
    | ⟨2, _⟩ => fun i₂' i₂ => if i₂' = i₂ then 1 else 0
  let remB (z : Fin 128) : arm3Dim β₀ β₁ β₂ l₂ → β₂ → K :=
    match l₂ with
    | ⟨0, _⟩ => fun j₀ j₂ => ∑ j₁ : β₁, (P.world (z.val.testBit 2)).B₁ j₁ j₀ * (P.world (z.val.testBit 3)).B₂ j₂ j₁
    | ⟨1, _⟩ => fun j₁ j₂ => (P.world (z.val.testBit 3)).B₂ j₂ j₁
    | ⟨2, _⟩ => fun j₂' j₂ => if j₂' = j₂ then 1 else 0
  let remC (z : Fin 128) : arm2Dim γ₀ γ₁ cm → γ₁ → K :=
    match cm with
    | ⟨0, _⟩ => fun k₀ k₁ => (P.world (z.val.testBit 4)).C k₁ k₀
    | ⟨1, _⟩ => fun k₁' k₁ => if k₁' = k₁ then 1 else 0
  have hFactor : ∀ z : Fin 128,
      (l₁.val ≥ 1 → z.val.testBit 0 = z.val.testBit 5) →
      (l₁.val = 2 → z.val.testBit 1 = z.val.testBit 5) →
      (l₂.val ≥ 1 → z.val.testBit 2 = z.val.testBit 5) →
      (l₂.val = 2 → z.val.testBit 3 = z.val.testBit 5) →
      (cm.val = 1 → z.val.testBit 4 = z.val.testBit 5) →
      evalState7 P z =
      ∑ a : arm3Dim α₀ α₁ α₂ l₁, ∑ b : arm3Dim β₀ β₁ β₂ l₂, ∑ g : arm2Dim γ₀ γ₁ cm,
        P.m₀.evalLeftObs l₁ l₂ cm a b g *
        (∑ i₂ : α₂, ∑ j₂ : β₂, ∑ k₁ : γ₁,
          remA z a i₂ * remB z b j₂ * remC z g k₁ * (P.world (z.val.testBit 6)).R i₂ j₂ k₁) := by
    intro z h0 h1 h2 h3 h4
    rw [← hObsW (z.val.testBit 5)]; symm
    simp only [Theta332Model.evalLeftObs]
    rw [contract_triple_sum ((P.world (z.val.testBit 5)).leftPrefA l₁)
      ((P.world (z.val.testBit 5)).leftPrefB l₂) ((P.world (z.val.testBit 5)).leftPrefC cm)
      (P.world (z.val.testBit 5)).L (remA z) (remB z) (remC z) (P.world (z.val.testBit 6)).R]
    have hA : ∀ i₀ i₂, (∑ a : arm3Dim α₀ α₁ α₂ l₁,
        (P.world (z.val.testBit 5)).leftPrefA l₁ a i₀ * remA z a i₂) =
        ∑ i₁ : α₁, (P.world (z.val.testBit 0)).A₁ i₁ i₀ * (P.world (z.val.testBit 1)).A₂ i₂ i₁ := by
      intro i₀ i₂; fin_cases l₁ <;> dsimp only
      · change ∑ a : α₀, (1 : Matrix α₀ α₀ K) a i₀ * _ = _
        rw [Finset.sum_eq_single i₀]
        · simp [remA]
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change ∑ i₁ : α₁, (P.world (z.val.testBit 5)).A₁ i₁ i₀ * (P.world (z.val.testBit 1)).A₂ i₂ i₁ = _
        rw [← h0 (by decide)]
      · change ∑ a : α₂, ((P.world (z.val.testBit 5)).A₂ * (P.world (z.val.testBit 5)).A₁) a i₀ *
          (if a = i₂ then 1 else 0) = _
        rw [Finset.sum_eq_single i₂]
        · have he0 := h0 (by decide); have he1 := h1 rfl
          simp only [↓reduceIte, mul_one, Matrix.mul_apply]
          rw [he0, he1]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hB : ∀ j₀ j₂, (∑ b : arm3Dim β₀ β₁ β₂ l₂,
        (P.world (z.val.testBit 5)).leftPrefB l₂ b j₀ * remB z b j₂) =
        ∑ j₁ : β₁, (P.world (z.val.testBit 2)).B₁ j₁ j₀ * (P.world (z.val.testBit 3)).B₂ j₂ j₁ := by
      intro j₀ j₂; fin_cases l₂ <;> dsimp only
      · change ∑ b : β₀, (1 : Matrix β₀ β₀ K) b j₀ * _ = _
        rw [Finset.sum_eq_single j₀]
        · simp [remB]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change ∑ j₁ : β₁, (P.world (z.val.testBit 5)).B₁ j₁ j₀ * (P.world (z.val.testBit 3)).B₂ j₂ j₁ = _
        rw [← h2 (by decide)]
      · change ∑ b : β₂, ((P.world (z.val.testBit 5)).B₂ * (P.world (z.val.testBit 5)).B₁) b j₀ *
          (if b = j₂ then 1 else 0) = _
        rw [Finset.sum_eq_single j₂]
        · have he2 := h2 (by decide); have he3 := h3 rfl
          simp only [↓reduceIte, mul_one, Matrix.mul_apply]
          rw [he2, he3]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hC : ∀ k₀ k₁, (∑ g : arm2Dim γ₀ γ₁ cm,
        (P.world (z.val.testBit 5)).leftPrefC cm g k₀ * remC z g k₁) =
        (P.world (z.val.testBit 4)).C k₁ k₀ := by
      intro k₀ k₁; fin_cases cm <;> dsimp only
      · change ∑ g : γ₀, (1 : Matrix γ₀ γ₀ K) g k₀ * (P.world (z.val.testBit 4)).C k₁ g = _
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro g _ hg; simp [hg]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change ∑ g : γ₁, (P.world (z.val.testBit 5)).C g k₀ * (if g = k₁ then 1 else 0) = _
        rw [Finset.sum_eq_single k₁]
        · simp [← h4 rfl]
        · intro g _ hg; simp [hg]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hA, hB, hC, evalState7, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    have hMove : ∀ F : α₂ → β₀ → β₂ → γ₀ → γ₁ → β₁ → α₁ → K,
        (∑ i₂, ∑ j₀, ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, ∑ i₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁) =
        ∑ i₁, ∑ i₂, ∑ j₀, ∑ j₁, ∑ j₂, ∑ k₀, ∑ k₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁ := fun F => by
      calc ∑ i₂, ∑ j₀, ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, ∑ i₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁
          = ∑ i₂, ∑ i₁, ∑ j₀, ∑ j₁, ∑ j₂, ∑ k₀, ∑ k₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁ := by
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            calc ∑ j₀, ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, ∑ i₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁
                = ∑ j₀, ∑ j₂, ∑ k₀, ∑ k₁, ∑ i₁, ∑ j₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ j₀, ∑ j₂, ∑ k₀, ∑ i₁, ∑ k₁, ∑ j₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ j₀, ∑ j₂, ∑ i₁, ∑ k₀, ∑ k₁, ∑ j₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ j₀, ∑ i₁, ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ i₁, ∑ j₀, ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, F i₂ j₀ j₂ k₀ k₁ j₁ i₁ := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                  calc ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, F i₂ _ j₂ k₀ k₁ j₁ _
                      = ∑ j₂, ∑ k₀, ∑ j₁, ∑ k₁, F i₂ _ j₂ k₀ k₁ j₁ _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ j₂, ∑ j₁, ∑ k₀, ∑ k₁, F i₂ _ j₂ k₀ k₁ j₁ _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = _ := Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hMove]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₁ _ =>
        Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun k₀ _ =>
          Finset.sum_congr rfl fun k₁ _ => by ring
  obtain ⟨hm5, hm6, hm0, hm1, hm2, hm3, hm4⟩ := siteMask7_left_bits l₁ l₂ cm
  have he6 := isMonoFlip7_bit_eq hflip hm6
  rw [hFactor x
        (fun h => (isMonoFlip7_bits_agree hflip (hm0.trans (decide_eq_true h)) hm5).1)
        (fun h => (isMonoFlip7_bits_agree hflip (hm1.trans (decide_eq_true h)) hm5).1)
        (fun h => (isMonoFlip7_bits_agree hflip (hm2.trans (decide_eq_true h)) hm5).1)
        (fun h => (isMonoFlip7_bits_agree hflip (hm3.trans (decide_eq_true h)) hm5).1)
        (fun h => (isMonoFlip7_bits_agree hflip (hm4.trans (decide_eq_true h)) hm5).1),
      hFactor y
        (fun h => (isMonoFlip7_bits_agree hflip (hm0.trans (decide_eq_true h)) hm5).2)
        (fun h => (isMonoFlip7_bits_agree hflip (hm1.trans (decide_eq_true h)) hm5).2)
        (fun h => (isMonoFlip7_bits_agree hflip (hm2.trans (decide_eq_true h)) hm5).2)
        (fun h => (isMonoFlip7_bits_agree hflip (hm3.trans (decide_eq_true h)) hm5).2)
        (fun h => (isMonoFlip7_bits_agree hflip (hm4.trans (decide_eq_true h)) hm5).2)]
  have hRemA : remA x = remA y := by
    fin_cases l₁
    · funext i₀ i₂; dsimp only [remA]
      rw [isMonoFlip7_bit_eq hflip (by simpa using hm0), isMonoFlip7_bit_eq hflip (by simpa using hm1)]
    · funext i₁ i₂; dsimp only [remA]
      rw [isMonoFlip7_bit_eq hflip (by simpa using hm1)]
    · rfl
  have hRemB : remB x = remB y := by
    fin_cases l₂
    · funext j₀ j₂; dsimp only [remB]
      rw [isMonoFlip7_bit_eq hflip (by simpa using hm2), isMonoFlip7_bit_eq hflip (by simpa using hm3)]
    · funext j₁ j₂; dsimp only [remB]
      rw [isMonoFlip7_bit_eq hflip (by simpa using hm3)]
    · rfl
  have hRemC : remC x = remC y := by
    fin_cases cm
    · funext k₀ k₁; dsimp only [remC]
      rw [isMonoFlip7_bit_eq hflip (by simpa using hm4)]
    · rfl
  rw [hRemA, hRemB, hRemC, he6]

private def revBit7 (x : Fin 128) : Fin 128 :=
  ⟨(if x.val.testBit 1 then 1 else 0) + (if x.val.testBit 0 then 2 else 0) +
   (if x.val.testBit 3 then 4 else 0) + (if x.val.testBit 2 then 8 else 0) +
   (if x.val.testBit 4 then 16 else 0) + (if x.val.testBit 6 then 32 else 0) +
   (if x.val.testBit 5 then 64 else 0),
   by
     have h1 : (if x.val.testBit 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
     have h2 : (if x.val.testBit 0 then 2 else 0) ≤ 2 := by split_ifs <;> omega
     have h3 : (if x.val.testBit 3 then 4 else 0) ≤ 4 := by split_ifs <;> omega
     have h4 : (if x.val.testBit 2 then 8 else 0) ≤ 8 := by split_ifs <;> omega
     have h5 : (if x.val.testBit 4 then 16 else 0) ≤ 16 := by split_ifs <;> omega
     have h6 : (if x.val.testBit 6 then 32 else 0) ≤ 32 := by split_ifs <;> omega
     have h7 : (if x.val.testBit 5 then 64 else 0) ≤ 64 := by split_ifs <;> omega
     omega⟩

private lemma revBit7_bits (x : Fin 128) :
    (revBit7 x).val.testBit 0 = x.val.testBit 1 ∧
    (revBit7 x).val.testBit 1 = x.val.testBit 0 ∧
    (revBit7 x).val.testBit 2 = x.val.testBit 3 ∧
    (revBit7 x).val.testBit 3 = x.val.testBit 2 ∧
    (revBit7 x).val.testBit 4 = x.val.testBit 4 ∧
    (revBit7 x).val.testBit 5 = x.val.testBit 6 ∧
    (revBit7 x).val.testBit 6 = x.val.testBit 5 := by
  revert x; decide

private lemma siteMask7_rev_bits (l₁ l₂ : Fin 3) (cm : Fin 2) :
    let mL := 32 ||| siteMask7 l₁ l₂ cm false
    let mR := 64 ||| siteMask7 l₁ l₂ cm true
    mL < 128 ∧ mR < 128 ∧
    mL.testBit 0 = mR.testBit 1 ∧ mL.testBit 1 = mR.testBit 0 ∧
    mL.testBit 2 = mR.testBit 3 ∧ mL.testBit 3 = mR.testBit 2 ∧
    mL.testBit 4 = mR.testBit 4 ∧ mL.testBit 5 = mR.testBit 6 ∧
    mL.testBit 6 = mR.testBit 5 := by
  revert l₁ l₂ cm; decide

private lemma isMonoFlip7_revBit7 (l₁ l₂ : Fin 3) (cm : Fin 2) (u v : Fin 128)
    (h : isMonoFlip7 u v (64 ||| siteMask7 l₁ l₂ cm true) = true) :
    isMonoFlip7 (revBit7 u) (revBit7 v) (32 ||| siteMask7 l₁ l₂ cm false) = true := by
  let mR := 64 ||| siteMask7 l₁ l₂ cm true
  let mL := 32 ||| siteMask7 l₁ l₂ cm false
  have hMasks := siteMask7_rev_bits l₁ l₂ cm
  have hu := revBit7_bits u
  have hv := revBit7_bits v
  have hbitEq : ∀ n₁ n₂ : ℕ, n₁ < 128 → n₂ < 128 →
      (∀ k < 7, n₁.testBit k = n₂.testBit k) → n₁ = n₂ := by
    intro n₁ n₂ h1 h2 hk
    apply Nat.eq_of_testBit_eq; intro k
    by_cases h7 : k < 7
    · exact hk k h7
    · have hpow : 128 ≤ 2 ^ k := by
        have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hpow)]
  unfold isMonoFlip7 at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  have hxor_lt : (revBit7 u).val ^^^ (revBit7 v).val < 128 :=
    Nat.xor_lt_two_pow (n := 7) (revBit7 u).isLt (revBit7 v).isLt
  have hand_lt : (revBit7 u).val &&& mL < 128 :=
    lt_of_le_of_lt Nat.and_le_left (revBit7 u).isLt
  have hPerm : ∀ k < 7, ∃ j, (revBit7 u).val.testBit k = u.val.testBit j ∧
      (revBit7 v).val.testBit k = v.val.testBit j ∧ mL.testBit k = mR.testBit j := fun k hk => by
    interval_cases k
    · exact ⟨1, hu.1, hv.1, hMasks.2.2.1⟩
    · exact ⟨0, hu.2.1, hv.2.1, hMasks.2.2.2.1⟩
    · exact ⟨3, hu.2.2.1, hv.2.2.1, hMasks.2.2.2.2.1⟩
    · exact ⟨2, hu.2.2.2.1, hv.2.2.2.1, hMasks.2.2.2.2.2.1⟩
    · exact ⟨4, hu.2.2.2.2.1, hv.2.2.2.2.1, hMasks.2.2.2.2.2.2.1⟩
    · exact ⟨6, hu.2.2.2.2.2.1, hv.2.2.2.2.2.1, hMasks.2.2.2.2.2.2.2.1⟩
    · exact ⟨5, hu.2.2.2.2.2.2, hv.2.2.2.2.2.2, hMasks.2.2.2.2.2.2.2.2⟩
  constructor
  · apply hbitEq _ _ hxor_lt hMasks.1; intro k hk
    obtain ⟨j, h1, h2, h3⟩ := hPerm k hk
    rw [Nat.testBit_xor, h1, h2, h3, ← Nat.testBit_xor, h.1]
  · rcases h.2 with h0 | hm
    · left; apply hbitEq _ _ hand_lt (by decide); intro k hk
      obtain ⟨j, h1, _, h3⟩ := hPerm k hk
      rw [Nat.testBit_and, Nat.zero_testBit, h1, h3, ← Nat.testBit_and, h0, Nat.zero_testBit]
    · right; apply hbitEq _ _ hand_lt hMasks.1; intro k hk
      obtain ⟨j, h1, _, h3⟩ := hPerm k hk
      rw [Nat.testBit_and, h1, h3, ← Nat.testBit_and, hm]

private lemma evalState7_revLR {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (x : Fin 128) :
    evalState7 P.revLR (revBit7 x) = evalState7 P x := by
  have hb := revBit7_bits x
  simp only [evalState7, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
    hb.2.2.2.2.2.2]
  have hw : ∀ w, P.revLR.world w = (P.world w).revLR := fun w => by cases w <;> rfl
  simp only [hw, Theta332Model.revLR, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  calc ∑ i₁, ∑ i₂, ∑ i₀, _
      = ∑ i₁, ∑ i₀, ∑ i₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i₀, ∑ i₁, ∑ i₂, _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_comm]
        calc ∑ j₁, ∑ j₂, ∑ j₀, _
            = ∑ j₁, ∑ j₀, ∑ j₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j₀, ∑ j₁, ∑ j₂, _ := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₁ _ =>
                Finset.sum_congr rfl fun j₂ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k₁ _ => by ring

/-- **Soundness of Elementary-Flip Closure (`flipProves_sound`):**
Over **every** `[CommRing K]` and arbitrary finite dimensions, `flipProves f g eqA eqB = true`
entails `Z₀ = Z₁`. -/
theorem flipProves_sound {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (S : Theta332Suite)
    (hSat : P.Satisfies S) (hFlip : flipProves S.f S.g S.eqA S.eqB = true) :
    P.m₀.evalZ = P.m₁.evalZ := by
  let masks := flipActiveMasks S.f S.g S.eqA S.eqB
  have hMaskOk : ∀ m ∈ masks, m < 128 ∧
      ∀ u v : Fin 128, isMonoFlip7 u v m = true → evalState7 P u = evalState7 P v := by
    intro m hm
    unfold masks flipActiveMasks at hm
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hm
    rcases hm with (h1 | h2) | ⟨l₁, l₂, cm, h3 | h4⟩
    · split_ifs at h1 with hA
      · simp only [List.mem_singleton] at h1; subst h1
        exact ⟨by decide, fun u v hf => evalState7_eq_of_eqA P (hSat.1 hA) hf⟩
      · cases h1
    · split_ifs at h2 with hB
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨by decide, fun u v hf => evalState7_eq_of_eqB P (hSat.2.1 hB) hf⟩
      · cases h2
    · split_ifs at h3 with hf
      · simp only [List.mem_singleton] at h3; subst h3
        exact ⟨(siteMask7_rev_bits l₁ l₂ cm).1,
          fun u v hm => evalState7_factorLeft P l₁ l₂ cm (hSat.2.2.1 l₁ l₂ cm hf) hm⟩
      · cases h3
    · split_ifs at h4 with hg
      · simp only [List.mem_singleton] at h4; subst h4
        refine ⟨(siteMask7_rev_bits l₁ l₂ cm).2.1, fun u v hm => ?_⟩
        have hObsR : P.revLR.m₀.evalLeftObs l₁ l₂ cm = P.revLR.m₁.evalLeftObs l₁ l₂ cm := by
          simp only [Theta332Pair.revLR, Theta332Model.revLR_evalLeftObs]
          exact hSat.2.2.2 l₁ l₂ cm hg
        rw [← evalState7_revLR P u, ← evalState7_revLR P v]
        exact evalState7_factorLeft P.revLR l₁ l₂ cm hObsR (isMonoFlip7_revBit7 l₁ l₂ cm u v hm)
      · cases h4
  have hBfs : ∀ (fuel seen : ℕ) (todo : List ℕ),
      (∀ u : Fin 128, seen.testBit u.val = true → evalState7 P ⟨0, by decide⟩ = evalState7 P u) →
      (∀ x ∈ todo, ∃ hx : x < 128, evalState7 P ⟨0, by decide⟩ = evalState7 P ⟨x, hx⟩) →
      ∀ v : Fin 128, (flipBfs7 masks fuel seen todo).testBit v.val = true →
      evalState7 P ⟨0, by decide⟩ = evalState7 P v := by
    intro fuel; induction fuel with
    | zero => intro seen todo hseen _ v hv; exact hseen v hv
    | succ k ih =>
      intro seen todo hseen htodo v hv
      cases todo with
      | nil => exact hseen v hv
      | cons x rest =>
        obtain ⟨hxLt, hxEq⟩ := htodo x (List.mem_cons_self ..)
        have hFold : ∀ (ms : List ℕ), (∀ m ∈ ms, m ∈ masks) →
            ∀ (acc : ℕ × List ℕ),
            (∀ u : Fin 128, acc.1.testBit u.val = true → evalState7 P ⟨0, by decide⟩ = evalState7 P u) →
            (∀ z ∈ acc.2, ∃ hz : z < 128, evalState7 P ⟨0, by decide⟩ = evalState7 P ⟨z, hz⟩) →
            let res := ms.foldl (fun (a : ℕ × List ℕ) m =>
              if ((x &&& m) == 0) || ((x &&& m) == m) then
                let y := x ^^^ m
                if a.1.testBit y then a else (a.1 ||| (1 <<< y), y :: a.2)
              else a) acc
            (∀ u : Fin 128, res.1.testBit u.val = true → evalState7 P ⟨0, by decide⟩ = evalState7 P u) ∧
            (∀ z ∈ res.2, ∃ hz : z < 128, evalState7 P ⟨0, by decide⟩ = evalState7 P ⟨z, hz⟩) := by
          intro ms; induction ms with
          | nil => intro _ acc h1 h2; exact ⟨h1, h2⟩
          | cons m tl ihm =>
            intro hms acc h1 h2
            apply ihm (fun m' hm' => hms m' (List.mem_cons_of_mem m hm'))
            · intro u hu
              by_cases hc : (((x &&& m) == 0) || ((x &&& m) == m)) = true
              · simp only [hc, ↓reduceIte] at hu
                by_cases htb : acc.1.testBit (x ^^^ m) = true
                · simp only [htb, ↓reduceIte] at hu; exact h1 u hu
                · simp only [htb, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or,
                    testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hu
                  rcases hu with hu1 | hu2
                  · exact h1 u hu1
                  · have hflip : isMonoFlip7 ⟨x, hxLt⟩ u m = true := by
                      unfold isMonoFlip7; simp only [Bool.and_eq_true, beq_iff_eq]
                      exact ⟨by rw [← hu2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor], hc⟩
                    exact hxEq.trans ((hMaskOk m (hms m (List.mem_cons_self ..))).2 ⟨x, hxLt⟩ u hflip)
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hu; exact h1 u hu
            · intro z hz
              by_cases hc : (((x &&& m) == 0) || ((x &&& m) == m)) = true
              · simp only [hc, ↓reduceIte] at hz
                by_cases htb : acc.1.testBit (x ^^^ m) = true
                · simp only [htb, ↓reduceIte] at hz; exact h2 z hz
                · simp only [htb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hz
                  rcases hz with rfl | hz2
                  · have hmLt := (hMaskOk m (hms m (List.mem_cons_self ..))).1
                    have hyLt : x ^^^ m < 128 := Nat.xor_lt_two_pow (n := 7) hxLt hmLt
                    have hflip : isMonoFlip7 ⟨x, hxLt⟩ ⟨x ^^^ m, hyLt⟩ m = true := by
                      unfold isMonoFlip7; simp only [Bool.and_eq_true, beq_iff_eq]
                      exact ⟨by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor], hc⟩
                    exact ⟨hyLt, hxEq.trans ((hMaskOk m (hms m (List.mem_cons_self ..))).2 _ _ hflip)⟩
                  · exact h2 z hz2
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hz; exact h2 z hz
        have hstep := hFold masks (fun _ h => h) (seen, rest) hseen
          (fun z hz => htodo z (List.mem_cons_of_mem x hz))
        exact ih _ _ hstep.1 hstep.2 v hv
  have h127 := hBfs 128 1 [0] (fun u hu => by
    have h0 : u.val = 0 := by
      have : (1 <<< 0).testBit u.val = true := hu
      rw [testBit_one_shiftLeft, decide_eq_true_eq] at this; exact this.symm
    have : u = ⟨0, by decide⟩ := Fin.ext h0; rw [this])
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨by decide, rfl⟩)
    ⟨127, by decide⟩ hFlip
  rw [evalState7_const P ⟨0, by decide⟩ false (by decide),
      evalState7_const P ⟨127, by decide⟩ true (by decide)] at h127
  exact h127

/-! ### The Combinatorial `$D^2 = 0$` Nilpotent Bridge Prover (`d2BridgeProvesA_sound`) -/

def stSL (σ : Fin 32) : Bool := σ.val.testBit 4
def stB1 (σ : Fin 32) : Bool := σ.val.testBit 3
def stB2 (σ : Fin 32) : Bool := σ.val.testBit 2
def stC  (σ : Fin 32) : Bool := σ.val.testBit 1
def stSR (σ : Fin 32) : Bool := σ.val.testBit 0

def stateZero5 : Fin 32 := ⟨0, by decide⟩
def stateOne5  : Fin 32 := ⟨31, by decide⟩

def leftLinkPair (l₂ : Fin 3) (cm : Fin 2) (u v : Fin 32) : Bool :=
  (!stSL u) && stSL v && (stSR u == stSR v) &&
  (if l₂.val ≥ 1 then (!stB1 u) && stB1 v else stB1 u == stB1 v) &&
  (if l₂.val ≥ 2 then (!stB2 u) && stB2 v else stB2 u == stB2 v) &&
  (if cm.val = 1 then (!stC u) && stC v else stC u == stC v)

def rightLinkPair (r₂ : Fin 3) (cm : Fin 2) (u v : Fin 32) : Bool :=
  (!stSR u) && stSR v && (stSL u == stSL v) &&
  (if r₂.val ≥ 2 then (!stB1 u) && stB1 v else stB1 u == stB1 v) &&
  (if r₂.val ≥ 1 then (!stB2 u) && stB2 v else stB2 u == stB2 v) &&
  (if cm.val = 1 then (!stC u) && stC v else stC u == stC v)

def hasLeftBit (f : ℕ) (l₁ : Fin 3) (u v : Fin 32) : Bool :=
  (List.finRange 3).any fun l₂ => (List.finRange 2).any fun cm =>
    f.testBit (tripleBit l₁ l₂ cm) && leftLinkPair l₂ cm u v

def hasRightBit (g : ℕ) (r₁ : Fin 3) (u v : Fin 32) : Bool :=
  (List.finRange 3).any fun r₂ => (List.finRange 2).any fun cm =>
    g.testBit (tripleBit r₁ r₂ cm) && rightLinkPair r₂ cm u v

def directEdge (f g : ℕ) (u v : Fin 32) : Bool :=
  hasLeftBit f 0 u v || hasLeftBit f 2 u v || hasRightBit g 0 u v || hasRightBit g 2 u v

def directEdgeSym (f g : ℕ) (u v : Fin 32) : Bool :=
  directEdge f g u v || directEdge f g v u

def l1Edge (f : ℕ) (u v : Fin 32) : Bool := hasLeftBit f 1 u v
def l1EdgeSym (f : ℕ) (u v : Fin 32) : Bool := l1Edge f u v || l1Edge f v u

def r1Edge (g : ℕ) (u v : Fin 32) : Bool := hasRightBit g 1 u v
def r1EdgeSym (g : ℕ) (u v : Fin 32) : Bool := r1Edge g u v || r1Edge g v u

def eqMask32 (f g : ℕ) (z : Fin 32) : ℕ :=
  reachMaskFin 32 (directEdgeSym f g) z

def hasLeq32 (f g : ℕ) (z : Fin 32) : Bool :=
  let m := eqMask32 f g z
  (List.finRange 32).any fun u => m.testBit u.val &&
    (List.finRange 32).any fun v => m.testBit v.val && l1Edge f u v

def hasReq32 (f g : ℕ) (z : Fin 32) : Bool :=
  let m := eqMask32 f g z
  (List.finRange 32).any fun u => m.testBit u.val &&
    (List.finRange 32).any fun v => m.testBit v.val && r1Edge g u v

/-- **Exact Combinatorial `$D^2 = 0$` Nilpotent Bridge Prover (`d2_bridge_proves_A` from
`19b-theta332-eq10-close.cpp`).** -/
def d2BridgeProvesA (f g : ℕ) : Bool :=
  (eqMask32 f g stateZero5).testBit stateOne5.val ||
  (hasLeq32 f g stateZero5 && hasLeq32 f g stateOne5 &&
    (reachMaskFin 32 (fun u v => directEdgeSym f g u v || r1EdgeSym g u v) stateZero5).testBit stateOne5.val) ||
  (hasReq32 f g stateZero5 && hasReq32 f g stateOne5 &&
    (reachMaskFin 32 (fun u v => directEdgeSym f g u v || l1EdgeSym f u v) stateZero5).testBit stateOne5.val)

/-- Symmetric `$D^2 = 0$` nilpotent bridge prover along arm `B` (under `eqB = true`). -/
def d2BridgeProvesB (f g : ℕ) : Bool :=
  d2BridgeProvesA (swapABMask f) (swapABMask g)

/-- Open arm-A bilinear contraction matrix `M(σ) : Matrix α₀ α₂ K` for world-choice state `σ : Fin 32`. -/
def openA {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype β₀] [Fintype β₁] [Fintype β₂] [Fintype γ₀] [Fintype γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (σ : Fin 32) : Matrix α₀ α₂ K :=
  fun i₀ i₂ =>
    ∑ j₀ : β₀, ∑ j₁ : β₁, ∑ j₂ : β₂, ∑ k₀ : γ₀, ∑ k₁ : γ₁,
      (P.world (stSL σ)).L i₀ j₀ k₀ *
      (P.world (stB1 σ)).B₁ j₁ j₀ * (P.world (stB2 σ)).B₂ j₂ j₁ *
      (P.world (stC σ)).C k₁ k₀ * (P.world (stSR σ)).R i₂ j₂ k₁

private lemma trace_openA_mul_A_const {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (σ : Fin 32) (w : Bool)
    (hσ : stSL σ = w ∧ stB1 σ = w ∧ stB2 σ = w ∧ stC σ = w ∧ stSR σ = w) :
    (openA P σ * (P.world w).A).trace = (P.world w).evalZ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, openA,
    hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2,
    Theta332Model.evalZ, Theta332Model.B, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun j₀ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => ?_
  calc ∑ j₁, ∑ k₀, ∑ k₁,
        (P.world w).L i₀ j₀ k₀ * (P.world w).B₁ j₁ j₀ * (P.world w).B₂ j₂ j₁ *
        (P.world w).C k₁ k₀ * (P.world w).R i₂ j₂ k₁ * (P.world w).A i₂ i₀
      = ∑ k₀, ∑ j₁, ∑ k₁, _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun j₁ _ => by ring

private lemma leftLinkPair_spec (l₂ : Fin 3) (cm : Fin 2) (u v : Fin 32)
    (hlink : leftLinkPair l₂ cm u v = true) :
    stSL u = false ∧ stSL v = true ∧ stSR u = stSR v ∧
    (l₂.val ≥ 1 → stB1 u = false ∧ stB1 v = true) ∧
    (l₂.val = 0 → stB1 u = stB1 v) ∧
    (l₂.val = 2 → stB2 u = false ∧ stB2 v = true) ∧
    (l₂.val ≤ 1 → stB2 u = stB2 v) ∧
    (cm.val = 1 → stC u = false ∧ stC v = true) ∧
    (cm.val = 0 → stC u = stC v) := by
  unfold leftLinkPair at hlink
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hlink
  rcases hlink with ⟨⟨⟨⟨⟨huL, hvL⟩, huvR⟩, hB1⟩, hB2⟩, hC⟩
  refine ⟨huL, hvL, huvR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp only [h, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hB1; exact hB1
  · intro h; have hn : ¬ (l₂.val ≥ 1) := by omega
    simp only [hn, ↓reduceIte, beq_iff_eq] at hB1; exact hB1
  · intro h; have hg : l₂.val ≥ 2 := by omega
    simp only [hg, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hB2; exact hB2
  · intro h; have hn : ¬ (l₂.val ≥ 2) := by omega
    simp only [hn, ↓reduceIte, beq_iff_eq] at hB2; exact hB2
  · intro h; simp only [h, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hC; exact hC
  · intro h; have hn : ¬ (cm.val = 1) := by omega
    simp only [hn, ↓reduceIte, beq_iff_eq] at hC; exact hC

/-- Left-premise factorization lemma: any left observation `(l₁, l₂, cm)` linking `u` and `v`
gives `leftPrefA m₀ l₁ * openA P u = leftPrefA m₁ l₁ * openA P v`. -/
private lemma leftPrefA_mul_openA_eq {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq β₀] [DecidableEq γ₀]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (l₁ l₂ : Fin 3) (cm : Fin 2)
    (hObs : P.m₀.evalLeftObs l₁ l₂ cm = P.m₁.evalLeftObs l₁ l₂ cm)
    {u v : Fin 32} (hlink : leftLinkPair l₂ cm u v = true) :
    P.m₀.leftPrefA l₁ * openA P u = P.m₁.leftPrefA l₁ * openA P v := by
  obtain ⟨huL, hvL, huvR, hB1a, hB1b, hB2a, hB2b, hCa, hCb⟩ := leftLinkPair_spec l₂ cm u v hlink
  let remB (σ : Fin 32) : arm3Dim β₀ β₁ β₂ l₂ → β₂ → K :=
    match l₂ with
    | ⟨0, _⟩ => fun j₀ j₂ => ∑ j₁ : β₁, (P.world (stB1 σ)).B₁ j₁ j₀ * (P.world (stB2 σ)).B₂ j₂ j₁
    | ⟨1, _⟩ => fun j₁ j₂ => (P.world (stB2 σ)).B₂ j₂ j₁
    | ⟨2, _⟩ => fun j₂' j₂ => if j₂' = j₂ then 1 else 0
  let remC (σ : Fin 32) : arm2Dim γ₀ γ₁ cm → γ₁ → K :=
    match cm with
    | ⟨0, _⟩ => fun k₀ k₁ => (P.world (stC σ)).C k₁ k₀
    | ⟨1, _⟩ => fun k₁' k₁ => if k₁' = k₁ then 1 else 0
  have hRemB : remB u = remB v := by
    fin_cases l₂
    · funext j₀ j₂; dsimp only [remB]; rw [hB1b rfl, hB2b (by decide)]
    · funext j₁ j₂; dsimp only [remB]; rw [hB2b (by decide)]
    · rfl
  have hRemC : remC u = remC v := by
    fin_cases cm
    · funext k₀ k₁; dsimp only [remC]; rw [hCb rfl]
    · rfl
  have hExpand : ∀ (σ : Fin 32) (w : Bool),
      stSL σ = w → (l₂.val ≥ 1 → stB1 σ = w) → (l₂.val = 2 → stB2 σ = w) →
      (cm.val = 1 → stC σ = w) → ∀ (a : arm3Dim α₀ α₁ α₂ l₁) (i₂ : α₂),
        ((P.world w).leftPrefA l₁ * openA P σ) a i₂ =
        ∑ b : arm3Dim β₀ β₁ β₂ l₂, ∑ g : arm2Dim γ₀ γ₁ cm,
          (P.world w).evalLeftObs l₁ l₂ cm a b g *
          (∑ j₂ : β₂, ∑ k₁ : γ₁, remB σ b j₂ * remC σ g k₁ * (P.world (stSR σ)).R i₂ j₂ k₁) := by
    intro σ w hL hb1 hb2 hc a i₂
    have hSumB : ∀ j₀ j₂,
        (∑ b : arm3Dim β₀ β₁ β₂ l₂, (P.world w).leftPrefB l₂ b j₀ * remB σ b j₂) =
        ∑ j₁ : β₁, (P.world (stB1 σ)).B₁ j₁ j₀ * (P.world (stB2 σ)).B₂ j₂ j₁ := by
      intro j₀ j₂; fin_cases l₂ <;> dsimp only
      · change ∑ b : β₀, (1 : Matrix β₀ β₀ K) b j₀ * _ = _
        rw [Finset.sum_eq_single j₀]
        · simp [remB]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change ∑ j₁ : β₁, (P.world w).B₁ j₁ j₀ * (P.world (stB2 σ)).B₂ j₂ j₁ = _
        rw [hb1 (by decide)]
      · change ∑ b : β₂, ((P.world w).B₂ * (P.world w).B₁) b j₀ * (if b = j₂ then 1 else 0) = _
        rw [Finset.sum_eq_single j₂]
        · simp [Matrix.mul_apply, hb1 (by decide), hb2 rfl, mul_comm]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hSumC : ∀ k₀ k₁,
        (∑ g : arm2Dim γ₀ γ₁ cm, (P.world w).leftPrefC cm g k₀ * remC σ g k₁) =
        (P.world (stC σ)).C k₁ k₀ := by
      intro k₀ k₁; fin_cases cm <;> dsimp only
      · change ∑ g : γ₀, (1 : Matrix γ₀ γ₀ K) g k₀ * (P.world (stC σ)).C k₁ g = _
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro g _ hg; simp [hg]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change ∑ g : γ₁, (P.world w).C g k₀ * (if g = k₁ then 1 else 0) = _
        rw [Finset.sum_eq_single k₁]
        · simp [hc rfl]
        · intro g _ hg; simp [hg]
        · intro h; exact absurd (Finset.mem_univ _) h
    symm
    have h1 := contract_triple_sum
      (fun (_ : Unit) (i₀ : α₀) => (P.world w).leftPrefA l₁ a i₀)
      ((P.world w).leftPrefB l₂) ((P.world w).leftPrefC cm) (P.world w).L
      (fun (_ : Unit) (_ : Unit) => (1 : K))
      (remB σ) (remC σ) (fun (_ : Unit) j₂ k₁ => (P.world (stSR σ)).R i₂ j₂ k₁)
    simp only [Fintype.sum_unique, mul_one, one_mul, Theta332Model.evalLeftObs] at h1 ⊢
    rw [show (∑ b, ∑ g, (∑ i₀, ∑ j₀, ∑ k₀, (P.world w).leftPrefA l₁ a i₀ *
          (P.world w).leftPrefB l₂ b j₀ * (P.world w).leftPrefC cm g k₀ * (P.world w).L i₀ j₀ k₀) *
          ∑ j₂, ∑ k₁, remB σ b j₂ * remC σ g k₁ * (P.world (stSR σ)).R i₂ j₂ k₁) =
        ∑ i₀, ∑ j₀, ∑ j₂, ∑ k₀, ∑ k₁,
          (P.world w).L i₀ j₀ k₀ * (P.world w).leftPrefA l₁ a i₀ *
          (∑ b, (P.world w).leftPrefB l₂ b j₀ * remB σ b j₂) *
          (∑ g, (P.world w).leftPrefC cm g k₀ * remC σ g k₁) * (P.world (stSR σ)).R i₂ j₂ k₁ from h1]
    simp only [hSumB, hSumC, Matrix.mul_apply, openA, hL, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun j₀ _ => ?_
    calc ∑ j₂, ∑ k₀, ∑ k₁, ∑ j₁, _
        = ∑ j₂, ∑ k₀, ∑ j₁, ∑ k₁, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₂, ∑ j₁, ∑ k₀, ∑ k₁, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₁, ∑ j₂, ∑ k₀, ∑ k₁, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext a i₂
  rw [show P.m₀.leftPrefA l₁ = (P.world false).leftPrefA l₁ from rfl,
      show P.m₁.leftPrefA l₁ = (P.world true).leftPrefA l₁ from rfl,
      hExpand u false huL (fun h => (hB1a h).1) (fun h => (hB2a h).1) (fun h => (hCa h).1) a i₂,
      hExpand v true hvL (fun h => (hB1a h).2) (fun h => (hB2a h).2) (fun h => (hCa h).2) a i₂]
  simp only [Theta332Pair.world, hObs, hRemB, hRemC, huvR]

private def revState5 (σ : Fin 32) : Fin 32 :=
  ⟨(if stSR σ then 16 else 0) + (if stB2 σ then 8 else 0) + (if stB1 σ then 4 else 0) +
   (if stC σ then 2 else 0) + (if stSL σ then 1 else 0),
   by
     have h1 : (if stSR σ then 16 else 0) ≤ 16 := by split_ifs <;> omega
     have h2 : (if stB2 σ then 8 else 0) ≤ 8 := by split_ifs <;> omega
     have h3 : (if stB1 σ then 4 else 0) ≤ 4 := by split_ifs <;> omega
     have h4 : (if stC σ then 2 else 0) ≤ 2 := by split_ifs <;> omega
     have h5 : (if stSL σ then 1 else 0) ≤ 1 := by split_ifs <;> omega
     omega⟩

private lemma revState5_bits (σ : Fin 32) :
    stSL (revState5 σ) = stSR σ ∧ stB1 (revState5 σ) = stB2 σ ∧
    stB2 (revState5 σ) = stB1 σ ∧ stC (revState5 σ) = stC σ ∧
    stSR (revState5 σ) = stSL σ := by
  revert σ; decide

private lemma rightLinkPair_revState5 (r₂ : Fin 3) (cm : Fin 2) (u v : Fin 32)
    (hlink : rightLinkPair r₂ cm u v = true) :
    leftLinkPair r₂ cm (revState5 u) (revState5 v) = true := by
  have hu := revState5_bits u
  have hv := revState5_bits v
  unfold rightLinkPair at hlink
  unfold leftLinkPair
  rw [hu.1, hv.1, hu.2.1, hv.2.1, hu.2.2.1, hv.2.2.1, hu.2.2.2.1, hv.2.2.2.1, hu.2.2.2.2, hv.2.2.2.2]
  fin_cases r₂ <;> fin_cases cm <;> simp_all

private lemma openA_revLR {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype β₀] [Fintype β₁] [Fintype β₂] [Fintype γ₀] [Fintype γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) (σ : Fin 32) :
    openA P.revLR (revState5 σ) = (openA P σ)ᵀ := by
  have hb := revState5_bits σ
  ext i₂ i₀
  simp only [openA, Matrix.transpose_apply, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]
  have hw : ∀ w, P.revLR.world w = (P.world w).revLR := fun w => by cases w <;> rfl
  simp only [hw, Theta332Model.revLR, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  calc ∑ j₁, ∑ j₂, ∑ j₀, ∑ k₁, ∑ k₀, _
      = ∑ j₁, ∑ j₀, ∑ j₂, ∑ k₁, ∑ k₀, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j₀, ∑ j₁, ∑ j₂, ∑ k₁, ∑ k₀, _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma openA_mul_rightSuffAT_eq {K : Type*} [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (r₁ r₂ : Fin 3) (cm : Fin 2)
    (hObs : P.m₀.evalRightObs r₁ r₂ cm = P.m₁.evalRightObs r₁ r₂ cm)
    {u v : Fin 32} (hlink : rightLinkPair r₂ cm u v = true) :
    openA P u * (P.m₀.rightSuffA r₁)ᵀ = openA P v * (P.m₁.rightSuffA r₁)ᵀ := by
  have hObs' : P.revLR.m₀.evalLeftObs r₁ r₂ cm = P.revLR.m₁.evalLeftObs r₁ r₂ cm := by
    simp only [Theta332Pair.revLR, Theta332Model.revLR_evalLeftObs]; exact hObs
  have hL := leftPrefA_mul_openA_eq P.revLR r₁ r₂ cm hObs' (rightLinkPair_revState5 r₂ cm u v hlink)
  rw [openA_revLR, openA_revLR] at hL
  have hPref : ∀ m : Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁,
      m.revLR.leftPrefA r₁ = m.rightSuffA r₁ := fun m => by
    fin_cases r₁ <;> dsimp only
    · rfl
    · rfl
    · change m.A₁ᵀ * m.A₂ᵀ = (m.A₂ * m.A₁)ᵀ; rw [Matrix.transpose_mul]
  change P.m₀.revLR.leftPrefA r₁ * (openA P u)ᵀ = P.m₁.revLR.leftPrefA r₁ * (openA P v)ᵀ at hL
  rw [hPref P.m₀, hPref P.m₁] at hL
  simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hL

/-- **Main Theorem (Dimension-Free, Characteristic-Free, Arbitrary-Singular `$D^2 = 0$` Nilpotent
Bridge Theorem for Separate-Hub `Θ(3,3,2)`):**
Over **every** field `K` (of **every** characteristic, including `char K = 2`), for **arbitrary**
finite rectangular dimensions and **arbitrary possibly singular** matrices, whenever `eqA = true`
and `d2BridgeProvesA f g = true`, the partition function satisfies `Z₀ = Z₁`. -/
theorem d2BridgeProvesA_sound {K : Type*} [Field K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₁] [DecidableEq α₂]
    [DecidableEq β₀] [DecidableEq β₁] [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (P : Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (f g : ℕ) (eqB : Bool)
    (hSat : P.Satisfies ⟨f, g, true, eqB⟩)
    (hBridge : d2BridgeProvesA f g = true) :
    P.m₀.evalZ = P.m₁.evalZ := by
  have hAeq : P.m₀.A = P.m₁.A := hSat.1 rfl
  let A : Matrix α₂ α₀ K := P.m₀.A
  obtain ⟨r, d₀, d₂, E₀, E₀inv, E₂, E₂inv, hE₀L, hE₀R, hE₂L, hE₂R, hANF⟩ :=
    exists_rank_normal_form A
  let A' : Matrix (Fin r ⊕ Fin d₂) (Fin r ⊕ Fin d₀) K :=
    Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0
  have hA' : E₂inv * A * E₀ = A' := hANF
  let A₁' : Bool → Matrix α₁ (Fin r ⊕ Fin d₀) K := fun w => (P.world w).A₁ * E₀
  let A₂' : Bool → Matrix (Fin r ⊕ Fin d₂) α₁ K := fun w => E₂inv * (P.world w).A₂
  have hFac : ∀ w : Bool, A₂' w * A₁' w = A' := fun w => by
    dsimp only [A₂', A₁']
    have hAw : (P.world w).A₂ * (P.world w).A₁ = A := by cases w; rfl; exact hAeq.symm
    calc E₂inv * (P.world w).A₂ * ((P.world w).A₁ * E₀)
        = E₂inv * ((P.world w).A₂ * (P.world w).A₁) * E₀ := by simp [Matrix.mul_assoc]
      _ = E₂inv * A * E₀ := by rw [hAw]
      _ = A' := hA'
  let P₀ : Matrix (Fin r) α₁ K := fun i j => A₂' false (Sum.inl i) j
  let P₁ : Matrix (Fin r) α₁ K := fun i j => A₂' true (Sum.inl i) j
  let Q₀ : Matrix (Fin d₂) α₁ K := fun i j => A₂' false (Sum.inr i) j
  let Q₁ : Matrix (Fin d₂) α₁ K := fun i j => A₂' true (Sum.inr i) j
  let U₀ : Matrix α₁ (Fin r) K := fun i j => A₁' false i (Sum.inl j)
  let U₁ : Matrix α₁ (Fin r) K := fun i j => A₁' true i (Sum.inl j)
  let V₀ : Matrix α₁ (Fin d₀) K := fun i j => A₁' false i (Sum.inr j)
  let V₁ : Matrix α₁ (Fin d₀) K := fun i j => A₁' true i (Sum.inr j)
  let B : BlockFactorPair K α₁ r d₀ d₂ :=
    { P₀ := P₀, P₁ := P₁, Q₀ := Q₀, Q₁ := Q₁, U₀ := U₀, U₁ := U₁, V₀ := V₀, V₁ := V₁
      hPU₀ := by ext i j; have h := congrFun (congrFun (hFac false) (Sum.inl i)) (Sum.inl j); rw [Matrix.mul_apply] at h ⊢; simpa [P₀, U₀, A'] using h
      hPU₁ := by ext i j; have h := congrFun (congrFun (hFac true) (Sum.inl i)) (Sum.inl j); rw [Matrix.mul_apply] at h ⊢; simpa [P₁, U₁, A'] using h
      hPV₀ := by ext i j; have h := congrFun (congrFun (hFac false) (Sum.inl i)) (Sum.inr j); rw [Matrix.mul_apply] at h ⊢; simpa [P₀, V₀, A'] using h
      hPV₁ := by ext i j; have h := congrFun (congrFun (hFac true) (Sum.inl i)) (Sum.inr j); rw [Matrix.mul_apply] at h ⊢; simpa [P₁, V₁, A'] using h
      hQU₀ := by ext i j; have h := congrFun (congrFun (hFac false) (Sum.inr i)) (Sum.inl j); rw [Matrix.mul_apply] at h ⊢; simpa [Q₀, U₀, A'] using h
      hQU₁ := by ext i j; have h := congrFun (congrFun (hFac true) (Sum.inr i)) (Sum.inl j); rw [Matrix.mul_apply] at h ⊢; simpa [Q₁, U₁, A'] using h
      hQV₀ := by ext i j; have h := congrFun (congrFun (hFac false) (Sum.inr i)) (Sum.inr j); rw [Matrix.mul_apply] at h ⊢; simpa [Q₀, V₀, A'] using h
      hQV₁ := by ext i j; have h := congrFun (congrFun (hFac true) (Sum.inr i)) (Sum.inr j); rw [Matrix.mul_apply] at h ⊢; simpa [Q₁, V₁, A'] using h }
  let M' : Fin 32 → Matrix (Fin r ⊕ Fin d₀) (Fin r ⊕ Fin d₂) K :=
    fun σ => E₀inv * openA P σ * E₂
  let D : Fin 32 → Matrix (Fin r) (Fin r) K := fun σ i j => M' σ (Sum.inl i) (Sum.inl j)
  let X : Fin 32 → Matrix (Fin r) (Fin d₂) K := fun σ i j => M' σ (Sum.inl i) (Sum.inr j)
  let Y : Fin 32 → Matrix (Fin d₀) (Fin r) K := fun σ i j => M' σ (Sum.inr i) (Sum.inl j)
  have hTr : ∀ σ : Fin 32, (D σ).trace = (openA P σ * A).trace := fun σ => by
    have hArec : A = E₂ * A' * E₀inv := by
      calc A = (1 : Matrix α₂ α₂ K) * A * (1 : Matrix α₀ α₀ K) := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (E₂ * E₂inv) * A * (E₀ * E₀inv) := by rw [hE₂R, hE₀R]
        _ = E₂ * (E₂inv * A * E₀) * E₀inv := by simp [Matrix.mul_assoc]
        _ = E₂ * A' * E₀inv := by rw [hA']
    have h1 : (openA P σ * A).trace = (M' σ * A').trace := by
      calc (openA P σ * A).trace
          = ((openA P σ * E₂ * A') * E₀inv).trace := by rw [hArec]; simp [Matrix.mul_assoc]
        _ = (E₀inv * (openA P σ * E₂ * A')).trace := Matrix.trace_mul_comm _ _
        _ = (M' σ * A').trace := by simp [M', Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      A', Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, D]
    symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, mul_one]; rfl
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ0 : (D stateZero5).trace = P.m₀.evalZ := by
    rw [hTr stateZero5]; exact trace_openA_mul_A_const P stateZero5 false (by decide)
  have hZ1 : (D stateOne5).trace = P.m₁.evalZ := by
    rw [hTr stateOne5, show A = P.m₁.A from hAeq]
    exact trace_openA_mul_A_const P stateOne5 true (by decide)
  have hAMA_D : ∀ u v : Fin 32, A * openA P u * A = A * openA P v * A → D u = D v := by
    intro u v hEq
    have hEq' : E₂inv * (A * openA P u * A) * E₀ = E₂inv * (A * openA P v * A) * E₀ := by rw [hEq]
    have hSimp : ∀ σ : Fin 32, E₂inv * (A * openA P σ * A) * E₀ = A' * M' σ * A' := fun σ => by
      calc E₂inv * (A * openA P σ * A) * E₀
          = E₂inv * A * (1 : Matrix α₀ α₀ K) * openA P σ * ((1 : Matrix α₂ α₂ K) * A * E₀) := by
            simp [Matrix.mul_assoc]
        _ = E₂inv * A * (E₀ * E₀inv) * openA P σ * ((E₂ * E₂inv) * A * E₀) := by rw [hE₀R, hE₂R]
        _ = (E₂inv * A * E₀) * (E₀inv * openA P σ * E₂) * (E₂inv * A * E₀) := by simp [Matrix.mul_assoc]
        _ = A' * M' σ * A' := by rw [hA']
    rw [hSimp u, hSimp v] at hEq'
    ext i j
    have hij := congrFun (congrFun hEq' (Sum.inl i)) (Sum.inl j)
    have hBlk : ∀ σ : Fin 32, (A' * M' σ * A') (Sum.inl i) (Sum.inl j) = D σ i j := fun σ => by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, A',
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, D]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hBlk u, hBlk v] at hij
  have hDirect : ∀ u v : Fin 32, directEdge f g u v = true → D u = D v := by
    intro u v he
    unfold directEdge hasLeftBit hasRightBit at he
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at he
    rcases he with ((⟨l₂, _, cm, _, hf, hlk⟩ | ⟨l₂, _, cm, _, hf, hlk⟩) |
        ⟨r₂, _, cm, _, hg, hlk⟩) | ⟨r₂, _, cm, _, hg, hlk⟩
    · have hM := leftPrefA_mul_openA_eq P 0 l₂ cm (hSat.2.2.1 0 l₂ cm hf) hlk
      change (1 : Matrix α₀ α₀ K) * openA P u = (1 : Matrix α₀ α₀ K) * openA P v at hM
      rw [Matrix.one_mul, Matrix.one_mul] at hM; exact hAMA_D u v (by rw [hM])
    · have hM := leftPrefA_mul_openA_eq P 2 l₂ cm (hSat.2.2.1 2 l₂ cm hf) hlk
      change P.m₀.A * openA P u = P.m₁.A * openA P v at hM; rw [← hAeq] at hM
      exact hAMA_D u v (by rw [hM])
    · have hM := openA_mul_rightSuffAT_eq P 0 r₂ cm (hSat.2.2.2 0 r₂ cm hg) hlk
      change openA P u * (1 : Matrix α₂ α₂ K)ᵀ = openA P v * (1 : Matrix α₂ α₂ K)ᵀ at hM
      rw [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one] at hM
      exact hAMA_D u v (by rw [hM])
    · have hM := openA_mul_rightSuffAT_eq P 2 r₂ cm (hSat.2.2.2 2 r₂ cm hg) hlk
      change openA P u * P.m₀.A = openA P v * P.m₁.A at hM; rw [← hAeq] at hM
      exact hAMA_D u v (by rw [Matrix.mul_assoc, hM, ← Matrix.mul_assoc])
  have hDirectSym : ∀ u v : Fin 32, directEdgeSym f g u v = true → D u = D v := fun u v he => by
    unfold directEdgeSym at he; rw [Bool.or_eq_true] at he
    rcases he with h | h; exact hDirect u v h; exact (hDirect v u h).symm
  have hL1 : ∀ u v : Fin 32, l1Edge f u v = true →
      B.U₀ * D u + B.V₀ * Y u = B.U₁ * D v + B.V₁ * Y v := by
    intro u v he
    unfold l1Edge hasLeftBit at he; simp only [List.any_eq_true, Bool.and_eq_true] at he
    obtain ⟨l₂, _, cm, _, hf, hlk⟩ := he
    have hM := leftPrefA_mul_openA_eq P 1 l₂ cm (hSat.2.2.1 1 l₂ cm hf) hlk
    change P.m₀.A₁ * openA P u = P.m₁.A₁ * openA P v at hM
    have hMA : (P.world false).A₁ * openA P u * A * E₀ = (P.world true).A₁ * openA P v * A * E₀ := by
      simpa [Theta332Pair.world] using congrArg (fun M => M * A * E₀) hM
    have hSimp : ∀ (w : Bool) (σ : Fin 32),
        (P.world w).A₁ * openA P σ * A * E₀ = A₁' w * M' σ * A' := fun w σ => by
      calc (P.world w).A₁ * openA P σ * A * E₀
          = (P.world w).A₁ * ((1 : Matrix α₀ α₀ K) * openA P σ * (1 : Matrix α₂ α₂ K)) * A * E₀ := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = (P.world w).A₁ * ((E₀ * E₀inv) * openA P σ * (E₂ * E₂inv)) * A * E₀ := by rw [hE₀R, hE₂R]
        _ = ((P.world w).A₁ * E₀) * (E₀inv * openA P σ * E₂) * (E₂inv * A * E₀) := by simp [Matrix.mul_assoc]
        _ = A₁' w * M' σ * A' := by rw [hA']
    rw [hSimp false u, hSimp true v] at hMA
    ext i j
    have hij := congrFun (congrFun hMA i) (Sum.inl j)
    have hBlk : ∀ (w : Bool) (σ : Fin 32),
        (A₁' w * M' σ * A') i (Sum.inl j) =
        (∑ k : Fin r, A₁' w i (Sum.inl k) * D σ k j) +
        (∑ k : Fin d₀, A₁' w i (Sum.inr k) * Y σ k j) := fun w σ => by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, A',
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, D, Y]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hBlk false u, hBlk true v] at hij
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    exact hij
  have hR1 : ∀ u v : Fin 32, r1Edge g u v = true →
      D u * B.P₀ + X u * B.Q₀ = D v * B.P₁ + X v * B.Q₁ := by
    intro u v he
    unfold r1Edge hasRightBit at he; simp only [List.any_eq_true, Bool.and_eq_true] at he
    obtain ⟨r₂, _, cm, _, hg, hlk⟩ := he
    have hM := openA_mul_rightSuffAT_eq P 1 r₂ cm (hSat.2.2.2 1 r₂ cm hg) hlk
    change openA P u * P.m₀.A₂ = openA P v * P.m₁.A₂ at hM
    have hAM : E₂inv * A * (openA P u * (P.world false).A₂) =
        E₂inv * A * (openA P v * (P.world true).A₂) := by
      simpa [Theta332Pair.world] using congrArg (fun M => E₂inv * A * M) hM
    have hSimp : ∀ (w : Bool) (σ : Fin 32),
        E₂inv * A * (openA P σ * (P.world w).A₂) = A' * M' σ * A₂' w := fun w σ => by
      calc E₂inv * A * (openA P σ * (P.world w).A₂)
          = E₂inv * A * (((1 : Matrix α₀ α₀ K) * openA P σ * (1 : Matrix α₂ α₂ K)) * (P.world w).A₂) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = E₂inv * A * (((E₀ * E₀inv) * openA P σ * (E₂ * E₂inv)) * (P.world w).A₂) := by rw [hE₀R, hE₂R]
        _ = (E₂inv * A * E₀) * (E₀inv * openA P σ * E₂) * (E₂inv * (P.world w).A₂) := by simp [Matrix.mul_assoc]
        _ = A' * M' σ * A₂' w := by rw [hA']
    rw [hSimp false u, hSimp true v] at hAM
    ext i j
    have hij := congrFun (congrFun hAM (Sum.inl i)) j
    have hBlk : ∀ (w : Bool) (σ : Fin 32),
        (A' * M' σ * A₂' w) (Sum.inl i) j =
        (∑ k : Fin r, D σ i k * A₂' w (Sum.inl k) j) +
        (∑ k : Fin d₂, X σ i k * A₂' w (Sum.inr k) j) := fun w σ => by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, A',
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, D, X]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hBlk false u, hBlk true v] at hij
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    exact hij
  have hEqMask : ∀ z u : Fin 32, (eqMask32 f g z).testBit u.val = true → D z = D u := fun z u hu =>
    reachMaskFin_sound 32 (directEdgeSym f g) z (fun w => D z = D w) rfl
      (fun a b ha hab => ha.trans (hDirectSym a b hab)) u hu
  unfold d2BridgeProvesA at hBridge
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hBridge
  rcases hBridge with (hDir | ⟨⟨hLeq0, hLeq1⟩, hRPath⟩) | ⟨⟨hReq0, hReq1⟩, hLPath⟩
  · rw [← hZ0, ← hZ1, hEqMask stateZero5 stateOne5 hDir]
  · have hSelfL : ∀ z : Fin 32, hasLeq32 f g z = true →
        ∃ Y₀ Y₁, B.U₀ * D z + B.V₀ * Y₀ = B.U₁ * D z + B.V₁ * Y₁ := by
      intro z hz; unfold hasLeq32 at hz; simp only [List.any_eq_true, Bool.and_eq_true] at hz
      obtain ⟨u, _, hu, v, _, hv, huv⟩ := hz
      have h1 := hL1 u v huv
      rw [← hEqMask z u hu, ← hEqMask z v hv] at h1
      exact ⟨Y u, Y v, h1⟩
    have hPathSL : ∀ y : Fin r → K, B.InSLPerp y → D stateZero5 *ᵥ y = D stateOne5 *ᵥ y := fun y hy =>
      reachMaskFin_sound 32 (fun u v => directEdgeSym f g u v || r1EdgeSym g u v)
        stateZero5 (fun σ => D stateZero5 *ᵥ y = D σ *ᵥ y) rfl
        (fun u v hu huv => by
          rw [hu]; rw [Bool.or_eq_true] at huv
          rcases huv with hd | hr
          · rw [hDirectSym u v hd]
          · unfold r1EdgeSym at hr; rw [Bool.or_eq_true] at hr
            rcases hr with hr1 | hr2
            · exact B.rightBridge_eq_on_SLPerp (D u) (D v) (X u) (X v) (hR1 u v hr1) hy
            · exact (B.rightBridge_eq_on_SLPerp (D v) (D u) (X v) (X u) (hR1 v u hr2) hy).symm)
        stateOne5 hRPath
    rw [← hZ0, ← hZ1]
    exact (nilpotentBridge_theorem_3_1_left B (D stateZero5) (D stateOne5)
      (hSelfL stateZero5 hLeq0) (hSelfL stateOne5 hLeq1) hPathSL).2
  · have hSelfR : ∀ z : Fin 32, hasReq32 f g z = true →
        ∃ X₀ X₁, D z * B.P₀ + X₀ * B.Q₀ = D z * B.P₁ + X₁ * B.Q₁ := by
      intro z hz; unfold hasReq32 at hz; simp only [List.any_eq_true, Bool.and_eq_true] at hz
      obtain ⟨u, _, hu, v, _, hv, huv⟩ := hz
      have h1 := hR1 u v huv
      rw [← hEqMask z u hu, ← hEqMask z v hv] at h1
      exact ⟨X u, X v, h1⟩
    have hPathSR : ∀ η : Fin r → K, B.InSRPerp η → η ᵥ* D stateZero5 = η ᵥ* D stateOne5 := fun η hη =>
      reachMaskFin_sound 32 (fun u v => directEdgeSym f g u v || l1EdgeSym f u v)
        stateZero5 (fun σ => η ᵥ* D stateZero5 = η ᵥ* D σ) rfl
        (fun u v hu huv => by
          rw [hu]; rw [Bool.or_eq_true] at huv
          rcases huv with hd | hl
          · rw [hDirectSym u v hd]
          · unfold l1EdgeSym at hl; rw [Bool.or_eq_true] at hl
            rcases hl with hl1 | hl2
            · exact B.leftBridge_eq_on_SRPerp (D u) (D v) (Y u) (Y v) (hL1 u v hl1) hη
            · exact (B.leftBridge_eq_on_SRPerp (D v) (D u) (Y v) (Y u) (hL1 v u hl2) hη).symm)
        stateOne5 hLPath
    rw [← hZ0, ← hZ1]
    exact (nilpotentBridge_theorem_3_1_right B (D stateZero5) (D stateOne5)
      (hSelfR stateZero5 hReq0) (hSelfR stateOne5 hReq1) hPathSR).2

/-- Suite-level corollary: `d2BridgeProvesA f g = true` entails `⟨f, g, true, eqB⟩` in ALL finite
dimensions over EVERY field `K` of EVERY characteristic. -/
theorem d2BridgeProvesA_entailsAllDims {K : Type*} [Field K] (f g : ℕ) (eqB : Bool)
    (hBridge : d2BridgeProvesA f g = true) :
    (⟨f, g, true, eqB⟩ : Theta332Suite).EntailsAllDims K :=
  fun _ _ _ _ _ _ _ _ P hSat => d2BridgeProvesA_sound P f g eqB hSat hBridge

/-- Symmetric arm-B corollary: `d2BridgeProvesB f g = true` entails `⟨f, g, eqA, true⟩` in ALL
finite dimensions over EVERY field `K` of EVERY characteristic. -/
theorem d2BridgeProvesB_entailsAllDims {K : Type*} [Field K] (f g : ℕ) (eqA : Bool)
    (hBridge : d2BridgeProvesB f g = true) :
    (⟨f, g, eqA, true⟩ : Theta332Suite).EntailsAllDims K := by
  rw [← swapAB_entails_iff]
  exact d2BridgeProvesA_entailsAllDims (swapABMask f) (swapABMask g) eqA hBridge

/-- Concrete non-tiling `eq=10` demonstration #1 (`Leq + Radj`): `(f = 8321, g = 2048)` is NOT
proved by elementary flips (`flipProves = false`), yet IS proved by the `D² = 0` Nilpotent Bridge
over EVERY field `K` of EVERY characteristic in ALL finite dimensions. -/
theorem demo_nilpotentBridge_8321_2048_entails {K : Type*} [Field K] :
    flipProves 8321 2048 true false = false ∧ d2BridgeProvesA 8321 2048 = true ∧
    (⟨8321, 2048, true, false⟩ : Theta332Suite).EntailsAllDims K :=
  ⟨by decide, by decide, d2BridgeProvesA_entailsAllDims 8321 2048 false (by decide)⟩

/-- Concrete non-tiling `eq=10` demonstration #2 (`Req + Ladj`, left-right mirror): `(2048, 8321)`. -/
theorem demo_nilpotentBridge_2048_8321_entails {K : Type*} [Field K] :
    flipProves 2048 8321 true false = false ∧ d2BridgeProvesA 2048 8321 = true ∧
    (⟨2048, 8321, true, false⟩ : Theta332Suite).EntailsAllDims K :=
  ⟨by decide, by decide, d2BridgeProvesA_entailsAllDims 2048 8321 false (by decide)⟩

/-- Concrete non-tiling `eq=10` demonstration #3 (shifted left-hub `Leq + Radj`): `(16642, 1024)`. -/
theorem demo_nilpotentBridge_16642_1024_entails {K : Type*} [Field K] :
    flipProves 16642 1024 true false = false ∧ d2BridgeProvesA 16642 1024 = true ∧
    (⟨16642, 1024, true, false⟩ : Theta332Suite).EntailsAllDims K :=
  ⟨by decide, by decide, d2BridgeProvesA_entailsAllDims 16642 1024 false (by decide)⟩

end Theta332ModelAndClosure

/-! ==========================================================================
## Part 4 — Exact Verification of All 12 New Width-2 `eq=10` Integer Witnesses (`gap = ±2`)
and Strict Cutoff-2 Sharpness
========================================================================== -/

section TwelveWidth2Witnesses

def Theta332Model.mapHom {R K : Type*} [CommRing R] [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    (φ : R →+* K) (m : Theta332Model R α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Theta332Model K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ :=
  ⟨fun i j k => φ (m.L i j k), fun i j k => φ (m.R i j k),
   m.A₁.map φ, m.A₂.map φ, m.B₁.map φ, m.B₂.map φ, m.C.map φ⟩

def Theta332Pair.mapHom {R K : Type*} [CommRing R] [CommRing K] {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    (φ : R →+* K) (P : Theta332Pair R α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    Theta332Pair K α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ :=
  ⟨P.m₀.mapHom φ, P.m₁.mapHom φ⟩

lemma Theta332Model.mapHom_A {R K : Type*} [CommRing R] [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u} [Fintype α₁]
    (φ : R →+* K) (m : Theta332Model R α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    (m.mapHom φ).A = m.A.map φ := by
  simp [Theta332Model.A, Theta332Model.mapHom, Matrix.map_mul]

lemma Theta332Model.mapHom_B {R K : Type*} [CommRing R] [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u} [Fintype β₁]
    (φ : R →+* K) (m : Theta332Model R α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    (m.mapHom φ).B = m.B.map φ := by
  simp [Theta332Model.B, Theta332Model.mapHom, Matrix.map_mul]

lemma Theta332Model.mapHom_evalZ {R K : Type*} [CommRing R] [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁]
    (φ : R →+* K) (m : Theta332Model R α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁) :
    (m.mapHom φ).evalZ = φ m.evalZ := by
  simp only [Theta332Model.evalZ, Theta332Model.mapHom_A, Theta332Model.mapHom_B]
  simp only [Theta332Model.mapHom, Matrix.map_apply, map_sum, map_mul]

private lemma mapHom_one_apply {R K : Type*} [CommRing R] [CommRing K] {α : Type u} [DecidableEq α]
    (φ : R →+* K) (x y : α) : (1 : Matrix α α K) x y = φ ((1 : Matrix α α R) x y) := by
  by_cases h : x = y
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma Theta332Model.mapHom_evalLeftObs {R K : Type*} [CommRing R] [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype β₀] [Fintype β₁] [Fintype γ₀]
    [DecidableEq α₀] [DecidableEq β₀] [DecidableEq γ₀]
    (φ : R →+* K) (m : Theta332Model R α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (l₁ l₂ : Fin 3) (c : Fin 2)
    (a : arm3Dim α₀ α₁ α₂ l₁) (b : arm3Dim β₀ β₁ β₂ l₂) (g : arm2Dim γ₀ γ₁ c) :
    (m.mapHom φ).evalLeftObs l₁ l₂ c a b g = φ (m.evalLeftObs l₁ l₂ c a b g) := by
  simp only [Theta332Model.evalLeftObs, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun j₀ _ =>
    Finset.sum_congr rfl fun k₀ _ => ?_
  have hA : (m.mapHom φ).leftPrefA l₁ a i₀ = φ (m.leftPrefA l₁ a i₀) := by
    fin_cases l₁ <;> dsimp only
    · change (1 : Matrix α₀ α₀ K) a i₀ = φ ((1 : Matrix α₀ α₀ R) a i₀); exact mapHom_one_apply (α := α₀) φ a i₀
    · rfl
    · change (m.mapHom φ).A a i₀ = φ (m.A a i₀); rw [Theta332Model.mapHom_A]; rfl
  have hB : (m.mapHom φ).leftPrefB l₂ b j₀ = φ (m.leftPrefB l₂ b j₀) := by
    fin_cases l₂ <;> dsimp only
    · change (1 : Matrix β₀ β₀ K) b j₀ = φ ((1 : Matrix β₀ β₀ R) b j₀); exact mapHom_one_apply (α := β₀) φ b j₀
    · rfl
    · change (m.mapHom φ).B b j₀ = φ (m.B b j₀); rw [Theta332Model.mapHom_B]; rfl
  have hC : (m.mapHom φ).leftPrefC c g k₀ = φ (m.leftPrefC c g k₀) := by
    fin_cases c <;> dsimp only
    · change (1 : Matrix γ₀ γ₀ K) g k₀ = φ ((1 : Matrix γ₀ γ₀ R) g k₀); exact mapHom_one_apply (α := γ₀) φ g k₀
    · rfl
  rw [hA, hB, hC]; rfl

lemma Theta332Model.mapHom_evalRightObs {R K : Type*} [CommRing R] [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₁]
    (φ : R →+* K) (m : Theta332Model R α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁)
    (r₁ r₂ : Fin 3) (c : Fin 2)
    (a : arm3Dim α₂ α₁ α₀ r₁) (b : arm3Dim β₂ β₁ β₀ r₂) (g : arm2Dim γ₁ γ₀ c) :
    (m.mapHom φ).evalRightObs r₁ r₂ c a b g = φ (m.evalRightObs r₁ r₂ c a b g) := by
  simp only [Theta332Model.evalRightObs, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ =>
    Finset.sum_congr rfl fun k₁ _ => ?_
  have hA : (m.mapHom φ).rightSuffA r₁ a i₂ = φ (m.rightSuffA r₁ a i₂) := by
    fin_cases r₁ <;> dsimp only
    · change (1 : Matrix α₂ α₂ K) a i₂ = φ ((1 : Matrix α₂ α₂ R) a i₂); exact mapHom_one_apply (α := α₂) φ a i₂
    · rfl
    · change (m.mapHom φ).A i₂ a = φ (m.A i₂ a); rw [Theta332Model.mapHom_A]; rfl
  have hB : (m.mapHom φ).rightSuffB r₂ b j₂ = φ (m.rightSuffB r₂ b j₂) := by
    fin_cases r₂ <;> dsimp only
    · change (1 : Matrix β₂ β₂ K) b j₂ = φ ((1 : Matrix β₂ β₂ R) b j₂); exact mapHom_one_apply (α := β₂) φ b j₂
    · rfl
    · change (m.mapHom φ).B j₂ b = φ (m.B j₂ b); rw [Theta332Model.mapHom_B]; rfl
  have hC : (m.mapHom φ).rightSuffC c g k₁ = φ (m.rightSuffC c g k₁) := by
    fin_cases c <;> dsimp only
    · change (1 : Matrix γ₁ γ₁ K) g k₁ = φ ((1 : Matrix γ₁ γ₁ R) g k₁); exact mapHom_one_apply (α := γ₁) φ g k₁
    · rfl
  rw [hA, hB, hC]; rfl

lemma Theta332Pair.mapHom_satisfies {R K : Type*} [CommRing R] [CommRing K]
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ : Type u}
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₀] [Fintype β₁] [Fintype β₂]
    [Fintype γ₀] [Fintype γ₁] [DecidableEq α₀] [DecidableEq α₂] [DecidableEq β₀]
    [DecidableEq β₂] [DecidableEq γ₀] [DecidableEq γ₁]
    (φ : R →+* K) {P : Theta332Pair R α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁} {S : Theta332Suite}
    (hSat : P.Satisfies S) : (P.mapHom φ).Satisfies S :=
  ⟨fun hA => by simp only [Theta332Pair.mapHom, Theta332Model.mapHom_A, hSat.1 hA],
   fun hB => by simp only [Theta332Pair.mapHom, Theta332Model.mapHom_B, hSat.2.1 hB],
   fun l₁ l₂ c hb => by funext a b g; simp only [Theta332Pair.mapHom, Theta332Model.mapHom_evalLeftObs,
     hSat.2.2.1 l₁ l₂ c hb],
   fun r₁ r₂ c hb => by funext a b g; simp only [Theta332Pair.mapHom, Theta332Model.mapHom_evalRightObs,
     hSat.2.2.2 r₁ r₂ c hb]⟩

/-- Compact specification of an explicit `{-1, 0, +1}` width-2 integer witness from
`19b-theta332-w2-witnesses.json`. -/
structure W2WitnessSpec where
  f : ℕ
  g : ℕ
  a2Neg : Bool
  shapeB2 : Bool
  l0 : ℤ
  l1 : ℤ
  r0 : Fin 2 → Fin 2 → Fin 2 → ℤ
  r1 : Fin 2 → Fin 2 → Fin 2 → ℤ
  z0 : ℤ
  z1 : ℤ

def vec8 (v0 v1 v2 v3 v4 v5 v6 v7 : ℤ) : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  fun i j k =>
    match i.val, j.val, k.val with
    | 0, 0, 0 => v0 | 0, 0, 1 => v1 | 0, 1, 0 => v2 | 0, 1, 1 => v3
    | 1, 0, 0 => v4 | 1, 0, 1 => v5 | 1, 1, 0 => v6 | _, _, _ => v7

def W2WitnessSpec.dB1 (w : W2WitnessSpec) : ℕ := if w.shapeB2 then 2 else 1

lemma W2WitnessSpec.dB1_le_two (w : W2WitnessSpec) : w.dB1 ≤ 2 := by
  unfold W2WitnessSpec.dB1; cases w.shapeB2 <;> decide

def W2WitnessSpec.toPairInt (w : W2WitnessSpec) :
    Theta332Pair ℤ (Fin 1) (Fin 2) (Fin 2) (Fin 1) (Fin w.dB1) (Fin 2) (Fin 1) (Fin 2) where
  m₀ :=
    { L := fun _ _ _ => w.l0
      R := w.r0
      A₁ := fun i _ => if i.val = 0 then 1 else 0
      A₂ := fun i j => if i = j then 1 else 0
      B₁ := fun j _ => if w.shapeB2 then (if j.val = 0 then 1 else 0) else 1
      B₂ := fun i j =>
        if w.shapeB2 then (if i.val + j.val = 1 then 1 else 0)
        else (if i.val = 0 then 1 else 0)
      C := fun k _ => if k.val = 0 then 1 else 0 }
  m₁ :=
    { L := fun _ _ _ => w.l1
      R := w.r1
      A₁ := fun i _ => if i.val = 1 then 1 else 0
      A₂ := fun i j =>
        if i.val = 0 then (if j.val = 1 then 1 else 0)
        else (if j.val = 0 then (if w.a2Neg then -1 else 1) else 0)
      B₁ := fun j _ => if w.shapeB2 then (if j.val = 1 then 1 else 0) else -1
      B₂ := fun i j =>
        if w.shapeB2 then
          (if i.val = 0 && j.val = 0 then 1 else if i.val = 1 && j.val = 1 then -1 else 0)
        else (if i.val = 1 then 1 else 0)
      C := fun k _ => if k.val = 1 then 1 else 0 }

def W2WitnessSpec.toPair (K : Type*) [CommRing K] (w : W2WitnessSpec) :
    Theta332Pair K (Fin 1) (Fin 2) (Fin 2) (Fin 1) (Fin w.dB1) (Fin 2) (Fin 1) (Fin 2) :=
  w.toPairInt.mapHom (Int.castRingHom K)

def isUnitSignInt (x : ℤ) : Bool := x == -1 || x == 0 || x == 1

def W2WitnessSpec.entriesUnitSign (w : W2WitnessSpec) : Bool :=
  isUnitSignInt w.l0 && isUnitSignInt w.l1 &&
  (List.finRange 2).all fun i => (List.finRange 2).all fun j => (List.finRange 2).all fun k =>
    isUnitSignInt (w.r0 i j k) && isUnitSignInt (w.r1 i j k)

def checkW2WitnessInt (w : W2WitnessSpec) : Bool :=
  let P := w.toPairInt
  decide (P.m₀.A = P.m₁.A) &&
  (List.finRange 3).all (fun l₁ => (List.finRange 3).all (fun l₂ => (List.finRange 2).all fun c =>
    !w.f.testBit (tripleBit l₁ l₂ c) ||
    decide (P.m₀.evalLeftObs l₁ l₂ c = P.m₁.evalLeftObs l₁ l₂ c))) &&
  (List.finRange 3).all (fun r₁ => (List.finRange 3).all (fun r₂ => (List.finRange 2).all fun c =>
    !w.g.testBit (tripleBit r₁ r₂ c) ||
    decide (P.m₀.evalRightObs r₁ r₂ c = P.m₁.evalRightObs r₁ r₂ c))) &&
  decide (P.m₀.evalZ = w.z0) &&
  decide (P.m₁.evalZ = w.z1) &&
  decide (|w.z0 - w.z1| = 2) &&
  w.entriesUnitSign

theorem checkW2WitnessInt_sound (w : W2WitnessSpec) (hOk : checkW2WitnessInt w = true)
    (K : Type*) [CommRing K] :
    (|w.z0 - w.z1| = 2) ∧
    w.entriesUnitSign = true ∧
    (w.toPair K).Satisfies ⟨w.f, w.g, true, false⟩ ∧
    (w.toPair K).m₀.evalZ = (w.z0 : K) ∧
    (w.toPair K).m₁.evalZ = (w.z1 : K) ∧
    ((2 : K) ≠ 0 → (w.toPair K).m₀.evalZ ≠ (w.toPair K).m₁.evalZ) ∧
    ((2 : K) ≠ 0 → (⟨w.f, w.g, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) := by
  unfold checkW2WitnessInt at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, Bool.not_eq_true', forall_const] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨hA, hL⟩, hR⟩, hZ0⟩, hZ1⟩, hGap⟩, hSign⟩
  have hSatInt : w.toPairInt.Satisfies ⟨w.f, w.g, true, false⟩ :=
    ⟨fun _ => hA, fun h => Bool.noConfusion h,
     fun l₁ l₂ c hb => (hL l₁ l₂ c).resolve_left (by simp [hb]),
     fun r₁ r₂ c hb => (hR r₁ r₂ c).resolve_left (by simp [hb])⟩
  have hSatK := Theta332Pair.mapHom_satisfies (Int.castRingHom K) hSatInt
  have hZ0K : (w.toPair K).m₀.evalZ = (w.z0 : K) := by
    change (w.toPairInt.m₀.mapHom (Int.castRingHom K)).evalZ = (w.z0 : K)
    rw [Theta332Model.mapHom_evalZ, hZ0]; rfl
  have hZ1K : (w.toPair K).m₁.evalZ = (w.z1 : K) := by
    change (w.toPairInt.m₁.mapHom (Int.castRingHom K)).evalZ = (w.z1 : K)
    rw [Theta332Model.mapHom_evalZ, hZ1]; rfl
  have hNe : (2 : K) ≠ 0 → (w.toPair K).m₀.evalZ ≠ (w.toPair K).m₁.evalZ := fun h2 hEq => by
    rw [hZ0K, hZ1K] at hEq
    have hDiff0 : ((w.z0 - w.z1 : ℤ) : K) = 0 := by rw [Int.cast_sub, hEq, sub_self]
    rcases abs_eq (by decide : (0 : ℤ) ≤ 2) |>.mp hGap with hp | hn
    · rw [hp] at hDiff0; exact h2 (by simpa using hDiff0)
    · rw [hn] at hDiff0; exact h2 (neg_eq_zero.mp (by simpa using hDiff0))
  exact ⟨hGap, hSign, hSatK, hZ0K, hZ1K, hNe, fun h2 =>
    ⟨1, 2, 2, 1, w.dB1, 2, 1, 2, by decide, by decide, by decide, by decide, w.dB1_le_two,
      by decide, by decide, by decide, w.toPair K, hSatK, hNe h2⟩⟩

/-! ### The 12 Explicit Width-2 `{-1, 0, +1}` Integer Witnesses from `19b-theta332-w2-witnesses.json` -/

def w2Spec1  : W2WitnessSpec := ⟨16388, 157792, false, false, -1, 1, vec8 (-1) 1 1 1 (-1) (-1) (-1) 1,     vec8 (-1) (-1) (-1) 1 (-1) 1 1 1,   1, -1⟩
def w2Spec2  : W2WitnessSpec := ⟨16388, 205408, false, false, -1, 1, vec8 1 1 (-1) 1 (-1) 1 (-1) (-1),     vec8 (-1) 1 (-1) (-1) 1 1 (-1) 1,  -1,  1⟩
def w2Spec3  : W2WitnessSpec := ⟨ 4097,  59464, false, false,  1, 1, vec8 (-1) (-1) (-1) 1 1 (-1) (-1) (-1), vec8 1 (-1) (-1) (-1) (-1) (-1) (-1) 1, -1, 1⟩
def w2Spec4  : W2WitnessSpec := ⟨ 4097, 107080, false, false,  1, 1, vec8 1 (-1) 1 1 1 1 (-1) 1,           vec8 1 1 (-1) 1 1 (-1) 1 1,         1, -1⟩
def w2Spec5  : W2WitnessSpec := ⟨65552, 170272, false, true,  -1, 1, vec8 (-1) (-1) (-1) 1 1 (-1) (-1) (-1), vec8 (-1) (-1) (-1) 1 (-1) 1 1 1,   1, -1⟩
def w2Spec6  : W2WitnessSpec := ⟨65552, 229792, false, true,  -1, 1, vec8 1 (-1) 1 1 1 1 (-1) 1,           vec8 (-1) 1 (-1) (-1) 1 1 (-1) 1,  -1,  1⟩
def w2Spec7  : W2WitnessSpec := ⟨65552, 229784, true,  true,  -1, 1, vec8 (-1) 1 (-1) (-1) (-1) (-1) 1 (-1), vec8 1 (-1) 1 1 1 1 (-1) 1,         1, -1⟩
def w2Spec8  : W2WitnessSpec := ⟨ 4097, 107090, true,  false,  1, 1, vec8 (-1) 1 (-1) (-1) (-1) (-1) 1 (-1), vec8 (-1) (-1) 1 (-1) 1 (-1) 1 1,  -1,  1⟩
def w2Spec9  : W2WitnessSpec := ⟨16388, 205394, true,  false, -1, 1, vec8 (-1) (-1) 1 (-1) 1 (-1) 1 1,     vec8 1 (-1) 1 1 1 1 (-1) 1,         1, -1⟩
def w2Spec10 : W2WitnessSpec := ⟨ 4097,  59462, true,  false,  1, 1, vec8 1 1 1 (-1) (-1) 1 1 1,           vec8 (-1) 1 1 1 (-1) (-1) (-1) 1,   1, -1⟩
def w2Spec11 : W2WitnessSpec := ⟨16388, 157766, true,  false, -1, 1, vec8 1 (-1) (-1) (-1) 1 1 1 (-1),     vec8 1 1 1 (-1) (-1) 1 1 1,        -1,  1⟩
def w2Spec12 : W2WitnessSpec := ⟨65552, 170249, true,  true,  -1, 1, vec8 1 1 1 (-1) (-1) 1 1 1,           vec8 1 1 1 (-1) (-1) 1 1 1,        -1,  1⟩

def all12W2Specs : List W2WitnessSpec :=
  [w2Spec1, w2Spec2, w2Spec3, w2Spec4, w2Spec5, w2Spec6,
   w2Spec7, w2Spec8, w2Spec9, w2Spec10, w2Spec11, w2Spec12]

private lemma w2Spec1_ok  : checkW2WitnessInt w2Spec1  = true := by decide
private lemma w2Spec2_ok  : checkW2WitnessInt w2Spec2  = true := by decide
private lemma w2Spec3_ok  : checkW2WitnessInt w2Spec3  = true := by decide
private lemma w2Spec4_ok  : checkW2WitnessInt w2Spec4  = true := by decide
private lemma w2Spec5_ok  : checkW2WitnessInt w2Spec5  = true := by decide
private lemma w2Spec6_ok  : checkW2WitnessInt w2Spec6  = true := by decide
private lemma w2Spec7_ok  : checkW2WitnessInt w2Spec7  = true := by decide
private lemma w2Spec8_ok  : checkW2WitnessInt w2Spec8  = true := by decide
private lemma w2Spec9_ok  : checkW2WitnessInt w2Spec9  = true := by decide
private lemma w2Spec10_ok : checkW2WitnessInt w2Spec10 = true := by decide
private lemma w2Spec11_ok : checkW2WitnessInt w2Spec11 = true := by decide
private lemma w2Spec12_ok : checkW2WitnessInt w2Spec12 = true := by decide

theorem w2_witness_1_verified (K : Type*) [CommRing K] :
    (w2Spec1.toPair K).Satisfies ⟨16388, 157792, true, false⟩ ∧ (w2Spec1.toPair K).m₀.evalZ = (1 : K) ∧
    (w2Spec1.toPair K).m₁.evalZ = (-1 : K) ∧ ((2 : K) ≠ 0 → (⟨16388, 157792, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec1 w2Spec1_ok K
  ⟨h.2.2.1, by simpa [w2Spec1] using h.2.2.2.1, by simpa [w2Spec1] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_2_verified (K : Type*) [CommRing K] :
    (w2Spec2.toPair K).Satisfies ⟨16388, 205408, true, false⟩ ∧ (w2Spec2.toPair K).m₀.evalZ = (-1 : K) ∧
    (w2Spec2.toPair K).m₁.evalZ = (1 : K) ∧ ((2 : K) ≠ 0 → (⟨16388, 205408, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec2 w2Spec2_ok K
  ⟨h.2.2.1, by simpa [w2Spec2] using h.2.2.2.1, by simpa [w2Spec2] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_3_verified (K : Type*) [CommRing K] :
    (w2Spec3.toPair K).Satisfies ⟨4097, 59464, true, false⟩ ∧ (w2Spec3.toPair K).m₀.evalZ = (-1 : K) ∧
    (w2Spec3.toPair K).m₁.evalZ = (1 : K) ∧ ((2 : K) ≠ 0 → (⟨4097, 59464, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec3 w2Spec3_ok K
  ⟨h.2.2.1, by simpa [w2Spec3] using h.2.2.2.1, by simpa [w2Spec3] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_4_verified (K : Type*) [CommRing K] :
    (w2Spec4.toPair K).Satisfies ⟨4097, 107080, true, false⟩ ∧ (w2Spec4.toPair K).m₀.evalZ = (1 : K) ∧
    (w2Spec4.toPair K).m₁.evalZ = (-1 : K) ∧ ((2 : K) ≠ 0 → (⟨4097, 107080, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec4 w2Spec4_ok K
  ⟨h.2.2.1, by simpa [w2Spec4] using h.2.2.2.1, by simpa [w2Spec4] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_5_verified (K : Type*) [CommRing K] :
    (w2Spec5.toPair K).Satisfies ⟨65552, 170272, true, false⟩ ∧ (w2Spec5.toPair K).m₀.evalZ = (1 : K) ∧
    (w2Spec5.toPair K).m₁.evalZ = (-1 : K) ∧ ((2 : K) ≠ 0 → (⟨65552, 170272, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec5 w2Spec5_ok K
  ⟨h.2.2.1, by simpa [w2Spec5] using h.2.2.2.1, by simpa [w2Spec5] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_6_verified (K : Type*) [CommRing K] :
    (w2Spec6.toPair K).Satisfies ⟨65552, 229792, true, false⟩ ∧ (w2Spec6.toPair K).m₀.evalZ = (-1 : K) ∧
    (w2Spec6.toPair K).m₁.evalZ = (1 : K) ∧ ((2 : K) ≠ 0 → (⟨65552, 229792, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec6 w2Spec6_ok K
  ⟨h.2.2.1, by simpa [w2Spec6] using h.2.2.2.1, by simpa [w2Spec6] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_7_verified (K : Type*) [CommRing K] :
    (w2Spec7.toPair K).Satisfies ⟨65552, 229784, true, false⟩ ∧ (w2Spec7.toPair K).m₀.evalZ = (1 : K) ∧
    (w2Spec7.toPair K).m₁.evalZ = (-1 : K) ∧ ((2 : K) ≠ 0 → (⟨65552, 229784, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec7 w2Spec7_ok K
  ⟨h.2.2.1, by simpa [w2Spec7] using h.2.2.2.1, by simpa [w2Spec7] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_8_verified (K : Type*) [CommRing K] :
    (w2Spec8.toPair K).Satisfies ⟨4097, 107090, true, false⟩ ∧ (w2Spec8.toPair K).m₀.evalZ = (-1 : K) ∧
    (w2Spec8.toPair K).m₁.evalZ = (1 : K) ∧ ((2 : K) ≠ 0 → (⟨4097, 107090, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec8 w2Spec8_ok K
  ⟨h.2.2.1, by simpa [w2Spec8] using h.2.2.2.1, by simpa [w2Spec8] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_9_verified (K : Type*) [CommRing K] :
    (w2Spec9.toPair K).Satisfies ⟨16388, 205394, true, false⟩ ∧ (w2Spec9.toPair K).m₀.evalZ = (1 : K) ∧
    (w2Spec9.toPair K).m₁.evalZ = (-1 : K) ∧ ((2 : K) ≠ 0 → (⟨16388, 205394, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec9 w2Spec9_ok K
  ⟨h.2.2.1, by simpa [w2Spec9] using h.2.2.2.1, by simpa [w2Spec9] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_10_verified (K : Type*) [CommRing K] :
    (w2Spec10.toPair K).Satisfies ⟨4097, 59462, true, false⟩ ∧ (w2Spec10.toPair K).m₀.evalZ = (1 : K) ∧
    (w2Spec10.toPair K).m₁.evalZ = (-1 : K) ∧ ((2 : K) ≠ 0 → (⟨4097, 59462, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec10 w2Spec10_ok K
  ⟨h.2.2.1, by simpa [w2Spec10] using h.2.2.2.1, by simpa [w2Spec10] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_11_verified (K : Type*) [CommRing K] :
    (w2Spec11.toPair K).Satisfies ⟨16388, 157766, true, false⟩ ∧ (w2Spec11.toPair K).m₀.evalZ = (-1 : K) ∧
    (w2Spec11.toPair K).m₁.evalZ = (1 : K) ∧ ((2 : K) ≠ 0 → (⟨16388, 157766, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec11 w2Spec11_ok K
  ⟨h.2.2.1, by simpa [w2Spec11] using h.2.2.2.1, by simpa [w2Spec11] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem w2_witness_12_verified (K : Type*) [CommRing K] :
    (w2Spec12.toPair K).Satisfies ⟨65552, 170249, true, false⟩ ∧ (w2Spec12.toPair K).m₀.evalZ = (-1 : K) ∧
    (w2Spec12.toPair K).m₁.evalZ = (1 : K) ∧ ((2 : K) ≠ 0 → (⟨65552, 170249, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2) :=
  let h := checkW2WitnessInt_sound w2Spec12 w2Spec12_ok K
  ⟨h.2.2.1, by simpa [w2Spec12] using h.2.2.2.1, by simpa [w2Spec12] using h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Master Theorem for All 12 New Width-2 `eq=10` Integer Witnesses:**
All 12 witnesses from `19b-theta332-w2-witnesses.json` have entries in `{-1, 0, +1}`, wire widths
`≤ 2`, `|Z₀ - Z₁| = 2`, satisfy ALL observed premises over every `[CommRing K]`, separate every
ring/field with `(2 : K) ≠ 0`, and are explicitly instantiated over `ℤ` and `ℚ`. -/
theorem all_12_eq10_w2_witnesses_verified :
    all12W2Specs.length = 12 ∧
    ∀ w ∈ all12W2Specs,
      (|w.z0 - w.z1| = 2) ∧
      w.entriesUnitSign = true ∧
      (∀ (K : Type*) [CommRing K],
        (w.toPair K).Satisfies ⟨w.f, w.g, true, false⟩ ∧
        (w.toPair K).m₀.evalZ = (w.z0 : K) ∧
        (w.toPair K).m₁.evalZ = (w.z1 : K) ∧
        ((2 : K) ≠ 0 → (⟨w.f, w.g, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2)) ∧
      (⟨w.f, w.g, true, false⟩ : Theta332Suite).SeparatedAtWidth ℤ 2 ∧
      (⟨w.f, w.g, true, false⟩ : Theta332Suite).SeparatedAtWidth ℚ 2 := by
  refine ⟨rfl, fun w hw => ?_⟩
  have hOk : checkW2WitnessInt w = true := by
    simp only [all12W2Specs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w2Spec1_ok
    · exact w2Spec2_ok
    · exact w2Spec3_ok
    · exact w2Spec4_ok
    · exact w2Spec5_ok
    · exact w2Spec6_ok
    · exact w2Spec7_ok
    · exact w2Spec8_ok
    · exact w2Spec9_ok
    · exact w2Spec10_ok
    · exact w2Spec11_ok
    · exact w2Spec12_ok
  have hZ := checkW2WitnessInt_sound w hOk ℤ
  have hQ := checkW2WitnessInt_sound w hOk ℚ
  exact ⟨hZ.1, hZ.2.1, fun K _ =>
    let hK := checkW2WitnessInt_sound w hOk K
    ⟨hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.2⟩,
    hZ.2.2.2.2.2.2 (by decide), hQ.2.2.2.2.2.2 (by norm_num)⟩

/-! ### Strict Cutoff-2 Sharpness for `eq=10` (Witness #12 Entailed at Width 1, Separated at Width 2) -/

/-- **Width-1 Entailment of Witness #12 (`(65552, 170249)`, `eq=10`):**
Over **every** field `K` (of every characteristic), `⟨65552, 170249, true, false⟩` admits **NO**
width-`≤ 1` separating twin. -/
theorem witness12_not_separated_width_one {K : Type*} [Field K] :
    ¬ (⟨65552, 170249, true, false⟩ : Theta332Suite).SeparatedAtWidth K 1 := by
  rintro ⟨a0, a1, a2, b0, b1, b2, c0, c1, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, P, hSat, hNe⟩
  by_cases hPos : a0 = 0 ∨ a1 = 0 ∨ a2 = 0 ∨ b0 = 0 ∨ b1 = 0 ∨ b2 = 0 ∨ c0 = 0 ∨ c1 = 0
  · have hZ0 : ∀ m : Theta332Model K (Fin a0) (Fin a1) (Fin a2) (Fin b0) (Fin b1) (Fin b2) (Fin c0) (Fin c1),
        m.evalZ = 0 := fun m => by
      rcases hPos with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Theta332Model.evalZ, Theta332Model.A, Theta332Model.B, Matrix.mul_apply]
    exact hNe (by rw [hZ0 P.m₀, hZ0 P.m₁])
  push Not at hPos
  rcases hPos with ⟨ha0', ha1', ha2', hb0', hb1', hb2', hc0', hc1'⟩
  have ea0 : a0 = 1 := by omega
  have ea1 : a1 = 1 := by omega
  have ea2 : a2 = 1 := by omega
  have eb0 : b0 = 1 := by omega
  have eb1 : b1 = 1 := by omega
  have eb2 : b2 = 1 := by omega
  have ec0 : c0 = 1 := by omega
  have ec1 : c1 = 1 := by omega
  subst ea0 ea1 ea2 eb0 eb1 eb2 ec0 ec1
  let L0 := P.m₀.L 0 0 0; let L1 := P.m₁.L 0 0 0
  let R0 := P.m₀.R 0 0 0; let R1 := P.m₁.R 0 0 0
  let A10 := P.m₀.A₁ 0 0; let A11 := P.m₁.A₁ 0 0
  let A20 := P.m₀.A₂ 0 0; let A21 := P.m₁.A₂ 0 0
  let B10 := P.m₀.B₁ 0 0; let B11 := P.m₁.B₁ 0 0
  let B20 := P.m₀.B₂ 0 0; let B21 := P.m₁.B₂ 0 0
  let C0 := P.m₀.C 0 0; let C1 := P.m₁.C 0 0
  have hEqA : A20 * A10 = A21 * A11 := by
    simpa [Theta332Model.A, Matrix.mul_apply, A20, A10, A21, A11] using
      congrFun (congrFun (hSat.1 rfl) (0 : Fin 1)) (0 : Fin 1)
  have hf020 : B20 * B10 * L0 = B21 * B11 * L1 := by
    simpa [Theta332Model.evalLeftObs, Theta332Model.leftPrefA, Theta332Model.leftPrefB,
      Theta332Model.leftPrefC, Theta332Model.B, Matrix.mul_apply, B20, B10, L0, B21, B11, L1] using
      congrFun (congrFun (congrFun (hSat.2.2.1 0 2 0 (by decide)) (0 : Fin 1)) (0 : Fin 1)) (0 : Fin 1)
  have hg000 : R0 = R1 := by
    simpa [Theta332Model.evalRightObs, Theta332Model.rightSuffA, Theta332Model.rightSuffB,
      Theta332Model.rightSuffC, R0, R1] using
      congrFun (congrFun (congrFun (hSat.2.2.2 0 0 0 (by decide)) (0 : Fin 1)) (0 : Fin 1)) (0 : Fin 1)
  have hg011 : B20 * C0 * R0 = B21 * C1 * R1 := by
    simpa [Theta332Model.evalRightObs, Theta332Model.rightSuffA, Theta332Model.rightSuffB,
      Theta332Model.rightSuffC, arm3Dim, arm2Dim, B20, C0, R0, B21, C1, R1] using
      congrFun (congrFun (congrFun (hSat.2.2.2 0 1 1 (by decide)) (0 : Fin 1)) (0 : Fin 1)) (0 : Fin 1)
  have hg110 : A20 * B20 * R0 = A21 * B21 * R1 := by
    simpa [Theta332Model.evalRightObs, Theta332Model.rightSuffA, Theta332Model.rightSuffB,
      Theta332Model.rightSuffC, arm3Dim, A20, B20, R0, A21, B21, R1] using
      congrFun (congrFun (congrFun (hSat.2.2.2 1 1 0 (by decide)) (0 : Fin 1)) (0 : Fin 1)) (0 : Fin 1)
  have hg121 : A20 * (B20 * B10) * C0 * R0 = A21 * (B21 * B11) * C1 * R1 := by
    simpa [Theta332Model.evalRightObs, Theta332Model.rightSuffA, Theta332Model.rightSuffB,
      Theta332Model.rightSuffC, Theta332Model.B, arm3Dim, arm2Dim, Matrix.mul_apply,
      A20, B20, B10, C0, R0, A21, B21, B11, C1, R1] using
      congrFun (congrFun (congrFun (hSat.2.2.2 1 2 1 (by decide)) (0 : Fin 1)) (0 : Fin 1)) (0 : Fin 1)
  have hg221 : (A20 * A10) * (B20 * B10) * C0 * R0 = (A21 * A11) * (B21 * B11) * C1 * R1 := by
    simpa [Theta332Model.evalRightObs, Theta332Model.rightSuffA, Theta332Model.rightSuffB,
      Theta332Model.rightSuffC, Theta332Model.A, Theta332Model.B, arm3Dim, arm2Dim,
      Matrix.mul_apply, A20, A10, B20, B10, C0, R0, A21, A11, B21, B11, C1, R1] using
      congrFun (congrFun (congrFun (hSat.2.2.2 2 2 1 (by decide)) (0 : Fin 1)) (0 : Fin 1)) (0 : Fin 1)
  have hZ0 : P.m₀.evalZ = L0 * (A20 * A10) * (B20 * B10) * C0 * R0 := by
    simp [Theta332Model.evalZ, Theta332Model.A, Theta332Model.B, Matrix.mul_apply,
      L0, A20, A10, B20, B10, C0, R0]
  have hZ1 : P.m₁.evalZ = L1 * (A21 * A11) * (B21 * B11) * C1 * R1 := by
    simp [Theta332Model.evalZ, Theta332Model.A, Theta332Model.B, Matrix.mul_apply,
      L1, A21, A11, B21, B11, C1, R1]
  apply hNe; rw [hZ0, hZ1]
  by_cases hR0 : R0 = 0
  · rw [hR0, hg000.symm.trans hR0]; ring
  by_cases hA0 : A20 * A10 = 0
  · rw [hA0, hEqA.symm.trans hA0]; ring
  by_cases hBL0 : B20 * B10 * L0 = 0
  · have hBL1 : B21 * B11 * L1 = 0 := hf020.symm.trans hBL0
    calc L0 * (A20 * A10) * (B20 * B10) * C0 * R0
        = (B20 * B10 * L0) * (A20 * A10) * C0 * R0 := by ring
      _ = 0 := by rw [hBL0]; ring
      _ = (B21 * B11 * L1) * (A21 * A11) * C1 * R1 := by rw [hBL1]; ring
      _ = L1 * (A21 * A11) * (B21 * B11) * C1 * R1 := by ring
  have hA1ne : A21 * A11 ≠ 0 := by rwa [← hEqA]
  have hA20ne : A20 ≠ 0 := left_ne_zero_of_mul hA0
  have hA21ne : A21 ≠ 0 := left_ne_zero_of_mul hA1ne
  have hB0ne : B20 * B10 ≠ 0 := left_ne_zero_of_mul hBL0
  have hB20ne : B20 ≠ 0 := left_ne_zero_of_mul hB0ne
  have hBL1ne : B21 * B11 * L1 ≠ 0 := by rwa [← hf020]
  have hB1ne : B21 * B11 ≠ 0 := left_ne_zero_of_mul hBL1ne
  have hB21ne : B21 ≠ 0 := left_ne_zero_of_mul hB1ne
  have hBC : B20 * B10 * C0 = B21 * B11 * C1 := mul_left_cancel₀ (mul_ne_zero hA0 hR0) <| by
    calc (A20 * A10 * R0) * (B20 * B10 * C0)
        = (A20 * A10) * (B20 * B10) * C0 * R0 := by ring
      _ = (A21 * A11) * (B21 * B11) * C1 * R1 := hg221
      _ = (A20 * A10 * R0) * (B21 * B11 * C1) := by rw [← hEqA, ← hg000]; ring
  by_cases hC0 : C0 = 0
  · have hC1 : C1 = 0 := by
      rw [hC0, mul_zero] at hBC; exact (mul_eq_zero.mp hBC.symm).resolve_left hB1ne
    rw [hC0, hC1]; ring
  have hB2C : B20 * C0 = B21 * C1 := by rw [← hg000] at hg011; exact mul_right_cancel₀ hR0 hg011
  have hB1C : B10 * C0 = B11 * C1 := by
    have hFacNe : A20 * A21 * B20 * B21 * R0 * R1 ≠ 0 := by
      rw [← hg000]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA20ne hA21ne) hB20ne) hB21ne) hR0) hR0
    exact mul_left_cancel₀ hFacNe <| by
      calc (A20 * A21 * B20 * B21 * R0 * R1) * (B10 * C0)
          = (A21 * B21 * R1) * (A20 * (B20 * B10) * C0 * R0) := by ring
        _ = (A20 * B20 * R0) * (A21 * (B21 * B11) * C1 * R1) := by rw [hg110, hg121]
        _ = (A20 * A21 * B20 * B21 * R0 * R1) * (B11 * C1) := by ring
  have hCeq : C0 = C1 := mul_left_cancel₀ (mul_ne_zero hB0ne hC0) <| by
    calc (B20 * B10 * C0) * C0 = (B20 * C0) * (B10 * C0) := by ring
      _ = (B21 * C1) * (B11 * C1) := by rw [hB2C, hB1C]
      _ = (B21 * B11 * C1) * C1 := by ring
      _ = (B20 * B10 * C0) * C1 := by rw [← hBC]
  calc L0 * (A20 * A10) * (B20 * B10) * C0 * R0
      = (B20 * B10 * L0) * (A20 * A10) * C0 * R0 := by ring
    _ = (B21 * B11 * L1) * (A21 * A11) * C1 * R1 := by rw [hf020, hEqA, hCeq, hg000]
    _ = L1 * (A21 * A11) * (B21 * B11) * C1 * R1 := by ring

/-- **Strict Sharpness `= 2` of the `eq=10` Cutoff:**
Over **every** field `K` of characteristic `≠ 2`, `⟨65552, 170249, true, false⟩` is **NOT**
separated at width `1` yet **IS** separated at width `2` (by `w2Spec12`, `Z₀ = -1, Z₁ = 1`). -/
theorem eq10_sharp_cutoff_ge_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ (⟨65552, 170249, true, false⟩ : Theta332Suite).SeparatedAtWidth K 1 ∧
      (⟨65552, 170249, true, false⟩ : Theta332Suite).SeparatedAtWidth K 2 :=
  ⟨witness12_not_separated_width_one, (w2_witness_12_verified K).2.2.2 h2⟩

end TwelveWidth2Witnesses

end Singular332NilpotentBridge
end R19
end Causality
