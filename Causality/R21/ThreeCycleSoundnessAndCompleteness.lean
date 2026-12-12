import Causality.R21.SlofstraLCSAndThreeCycle
import Causality.R19.MixedThetaWidth3AndFitting

/-!
# Track 21A, Part 2 (Module #154b): Unconditional Arbitrary-Singular Soundness, Completeness, Exact Equivalence, & 2-Hub Sharpness of the 3-Cycle Boolean-Cube Slofstra LCS Compiler
(`Causality.R21.ThreeCycleSoundnessAndCompleteness`)

Formalizes §§1.3–1.5 of `21a-undecidability-lcs-semigroup.md` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — Uniform 3-Cycle Tensor Contraction Engine:**
   - Hub/leaf extractors `hubVal`, `leafVec`, partially contracted hub matrix `hubPartialMat`,
     full hub matrix `hubFullMat`, and exact contraction formulas for all four scopes:
     hub singletons (`eval_hubSingleton_iff`), single-hub stars (`eval_starSites_iff`),
     2-hub double-stars (`eval_doubleStarSites_iff`), and the full 3-cycle trace (`eval_full_threeCycle`).
   - Linearity lemma `hubPartialMat_contract` contracting open leaf legs of any star/double-star
     against arbitrary leaf-vector families (supporting arbitrary non-basis, collinear, zero, and
     mixed-dimension leaf vectors!).

2. **Part 2 — Theorem 1.1(1) (`threeCycle_soundness`):**
   - Over **EVERY field `K`** (arbitrary characteristic `0` or `p > 0`, arbitrary finite bond
     dimensions, arbitrary singular rectangular tensors):
     `SlofstraFiniteDimTrivialK K L → HyperTNEntailsK K (threeCycleInc L) (threeCyclePrem L)`.
   - Proved via the 3-Cycle Endomorphism Algebra `Φ_s = A_s B_E C_E`,
     `Φ_a Φ_b = (A_a B_b) C_E ℰ`, Fitting decomposition `V_inv ⊕ V_0`, nilpotent trace vanishing
     on `V_0` (reusing `MixedThetaWidth3AndFitting`), and `ρ(s) = ℰ⁻¹ Φ_s` on `V_inv`.

3. **Part 3 — Theorem 1.1(2) (`threeCycle_completeness`):**
   - Over **EVERY characteristic-0 field `[Field K] [CharZero K]`** (including `ℚ, ℝ, ℂ`):
     `¬ SlofstraFiniteDimTrivialK K L → ¬ HyperTNEntailsK K (threeCycleInc L) (threeCyclePrem L)`.
   - Proved via the 6-weight-class sparse hub table `H_i` (with strictly disjoint weights
     `0 < 1 < 2 < m-2 < m-1 < m` since `m = 2*(n-1) ≥ 6`) and the pure algebraic idempotent
     trace separation `P = (1/2) • (1 - M_J) ⇒ tr(M_J) ≠ d` (ZERO eigenvalues / ZERO algebraic
     closure / ZERO `Analysis` needed!).

4. **Part 4 — Main Equivalence Theorems & Module `#140` Causal Corollary:**
   - `threeCycle_hyperTNEntailsK_iff` (every `[Field K] [CharZero K]`),
   - `threeCycle_hyperTNEntails_real_iff` (`HyperTNEntails ↔ SlofstraFiniteDimTrivialK ℝ`),
   - `threeCycle_hyperTNEntails_iff_complex` (`HyperTNEntails ↔ SlofstraFiniteDimTrivialK ℂ`),
   - `threeCycle_ownedPG_iff_slofstra` (direct corollary via Module `#140` `owned_PG_iff_hyperTNEntails`!).

5. **Part 5 — Sharpness of the 3-Cycle vs. 2-Hub (§1.5):**
   - `twoHub_singular_bypass`: explicit `2 × 2` singular bypass on `H_L → M → H_R` for UNSAT `u2`.
   - `externalM_nilpotent_bypass`: explicit `4 × 4` nilpotent external-`M` bypass with `R_s = L_s`,
     together with its unconditional vanishing on the 3-cycle (`tr(E^3) = 0 = tr(J E^2)`).
-/

set_option autoImplicit false

namespace Causality
namespace R21
namespace ThreeCycleSoundnessAndCompleteness

open scoped BigOperators Classical Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCAllCyclesPureSyntaxAndGuardRealization
open Causality.R19.MixedThetaWidth3AndFitting
open Causality.R21.SlofstraLCSAndThreeCycle

/-! ==========================================================================
## Part 1 — Uniform 3-Cycle Tensor Contraction Engine
========================================================================== -/

section ContractionEngine

/-- Predecessor on `Fin 3` reducing definitionally on `0, 1, 2` (`prev3 0 = 2, prev3 1 = 0, prev3 2 = 1`). -/
abbrev prev3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

private lemma prev3_eq_add2 (i : Fin 3) : prev3 i = i + 2 := by fin_cases i <;> decide
private lemma prev3_ne_self (i : Fin 3) : prev3 i ≠ i := by fin_cases i <;> decide
private lemma self_ne_prev3 (i : Fin 3) : i ≠ prev3 i := by fin_cases i <;> decide
private lemma prev3_add1 (i : Fin 3) : prev3 (i + 1) = i := by fin_cases i <;> decide
private lemma fin3_ne_add1 (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide
private lemma fin3_add1_ne_prev3 (i : Fin 3) : i + 1 ≠ prev3 i := by fin_cases i <;> decide

private lemma cyc_mem_threeCycleInc_hub_prev3 {L : BinaryLCS} {i j : Fin 3} :
    ThreeCycleWire.cyc j ∈ threeCycleInc L (.hub i) ↔ j = prev3 i ∨ j = i := by
  rw [cyc_mem_threeCycleInc_hub, prev3_eq_add2]

/-- Clean dependent cast along `j = i` for leaf-wire domains (`castLeafDom rfl ℓ v = v`). -/
def castLeafDom {L : BinaryLCS} {Dom : ThreeCycleWire L → Type} {i j : Fin 3}
    (h : j = i) (ℓ : HubLeaf L j) (v : Dom (.leaf i (h ▸ ℓ))) : Dom (.leaf j ℓ) := by
  subst h; exact v

@[simp]
lemma castLeafDom_rfl {L : BinaryLCS} {Dom : ThreeCycleWire L → Type} {i : Fin 3}
    (ℓ : HubLeaf L i) (v : Dom (.leaf i ℓ)) :
    castLeafDom rfl ℓ v = v := rfl

/-- Clean row-index reindexing of a matrix along `h : α = α'` without touching columns. -/
def reRow {α α' β K : Type} (h : α = α') (M : Matrix α β K) : Matrix α' β K :=
  Matrix.of fun r c => M (h.symm ▸ r) c

lemma reRow_apply {α α' β K : Type} (h : α = α') (M : Matrix α β K) (r : α') (c : β) :
    reRow h M r c = M (h.symm ▸ r) c := rfl

lemma reRow_self {α β K : Type} (h : α = α) (M : Matrix α β K) : reRow h M = M := rfl

lemma reRow_smul {α α' β K : Type} [Field K] (h : α = α') (c : K) (M : Matrix α β K) :
    reRow h (c • M) = c • reRow h M := by
  ext r c'; rfl

lemma reRow_sum {ι α α' β K : Type} [Field K] (s : Finset ι) (h : α = α')
    (f : ι → Matrix α β K) :
    reRow h (∑ x ∈ s, f x) = ∑ x ∈ s, reRow h (f x) := by
  ext r c; simp [reRow, Matrix.sum_apply]

private lemma prod_coe_eq_prod_of_indep {α R : Type*} [CommMonoid R] (s : Finset α)
    (f : ∀ _ : s, R) (g : α → R) (h : ∀ x : s, f x = g x.val) :
    (∏ x : s, f x) = ∏ x ∈ s, g x := by
  calc (∏ x : s, f x) = ∏ x : s, g x.val := Finset.prod_congr rfl (fun x _ => h x)
    _ = ∏ x ∈ s, g x := Finset.prod_coe_sort s g

/-- Build a leg assignment on hub `i` from incoming cycle index `r : Dom (cyc (prev3 i))`,
outgoing cycle index `c : Dom (cyc i)`, and leaf assignment `f`. -/
def mkHubAssign {L : BinaryLCS} {Dom : ThreeCycleWire L → Type}
    (i : Fin 3) (r : Dom (.cyc (prev3 i))) (c : Dom (.cyc i))
    (f : ∀ ℓ : HubLeaf L i, Dom (.leaf i ℓ)) :
    LegAssign Dom (threeCycleInc L (.hub i))
  | ⟨.cyc j, hj⟩ =>
      if h1 : j = prev3 i then h1 ▸ r
      else if h2 : j = i then h2 ▸ c
      else False.elim (by
        rcases cyc_mem_threeCycleInc_hub_prev3.mp hj with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl)
  | ⟨.leaf j ℓ, hj⟩ =>
      let hji : j = i := leaf_mem_threeCycleInc_hub.mp hj
      castLeafDom hji ℓ (f (hji ▸ ℓ))

/-- Hub tensor extracted from a 3-cycle tensor network `T`. -/
def hubVal {K : Type} [Field K] {L : BinaryLCS} {Dom : ThreeCycleWire L → Type}
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (r : Dom (.cyc (prev3 i))) (c : Dom (.cyc i))
    (f : ∀ ℓ : HubLeaf L i, Dom (.leaf i ℓ)) : K :=
  T (.hub i) (mkHubAssign i r c f)

/-- Leaf vector extracted from a 3-cycle tensor network `T`. -/
def leafVec {K : Type} [Field K] {L : BinaryLCS} {Dom : ThreeCycleWire L → Type}
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (ℓ : HubLeaf L i) (x : Dom (.leaf i ℓ)) : K :=
  T (.leaf i ℓ) (fun ⟨w, hw⟩ => (mem_threeCycleInc_leaf.mp hw).symm ▸ x)

lemma hubVal_eq {K : Type} [Field K] {L : BinaryLCS} {Dom : ThreeCycleWire L → Type}
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (y : LegAssign Dom (threeCycleInc L (.hub i))) :
    T (.hub i) y = hubVal T i
      (y ⟨.cyc (prev3 i), cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inl rfl)⟩)
      (y ⟨.cyc i, cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inr rfl)⟩)
      (fun ℓ => y ⟨.leaf i ℓ, leaf_mem_threeCycleInc_hub.mpr rfl⟩) := by
  unfold hubVal
  apply congrArg (T (.hub i))
  funext ⟨w, hw⟩
  cases w with
  | cyc j =>
    rcases cyc_mem_threeCycleInc_hub_prev3.mp hw with h1 | h2
    · subst h1; simp [mkHubAssign]
    · subst h2; simp [mkHubAssign, self_ne_prev3 j]
  | leaf j ℓ =>
    have hji : j = i := leaf_mem_threeCycleInc_hub.mp hw
    subst hji
    rfl

lemma leafVec_eq {K : Type} [Field K] {L : BinaryLCS} {Dom : ThreeCycleWire L → Type}
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (ℓ : HubLeaf L i) (y : LegAssign Dom (threeCycleInc L (.leaf i ℓ))) :
    T (.leaf i ℓ) y = leafVec T i ℓ (y ⟨.leaf i ℓ, mem_threeCycleInc_leaf.mpr rfl⟩) := by
  unfold leafVec
  apply congrArg (T (.leaf i ℓ))
  funext ⟨w, hw⟩
  have h := mem_threeCycleInc_leaf.mp hw
  subst h
  rfl

/-- Partially contracted matrix of hub `i` with flipped leaves `F` contracted against `leafVec T i`
and open leaves `ℓ ∉ F` held fixed at `x_out`. -/
noncomputable def hubPartialMat {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (F : Finset (HubLeaf L i))
    (x_out : ∀ ℓ : HubLeaf L i, ℓ ∉ F → Dom (.leaf i ℓ)) :
    Matrix (Dom (.cyc (prev3 i))) (Dom (.cyc i)) K :=
  Matrix.of fun r c =>
    ∑ x_in : ∀ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, Dom (.leaf i ℓ.val),
      hubVal T i r c (fun ℓ => if h : ℓ ∈ F then x_in ⟨ℓ, h⟩ else x_out ℓ h) *
        ∏ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, leafVec T i ℓ.val (x_in ℓ)

/-- Fully contracted matrix of hub `i` against an arbitrary family of leaf vectors `v`. -/
noncomputable def hubFullMat {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (v : ∀ ℓ : HubLeaf L i, Dom (.leaf i ℓ) → K) :
    Matrix (Dom (.cyc (prev3 i))) (Dom (.cyc i)) K :=
  Matrix.of fun r c =>
    ∑ f : ∀ ℓ : HubLeaf L i, Dom (.leaf i ℓ),
      hubVal T i r c f * ∏ ℓ : HubLeaf L i, v ℓ (f ℓ)

/-- **Contraction Linearity Lemma (`hubPartialMat_contract`):**
Contracting the open leaf legs of `hubPartialMat T i F` against ANY leaf-vector family `v`
equals `hubFullMat T i (fun ℓ => if ℓ ∈ F then leafVec T i ℓ else v ℓ)`. -/
lemma hubPartialMat_contract {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (F : Finset (HubLeaf L i))
    (v : ∀ ℓ : HubLeaf L i, Dom (.leaf i ℓ) → K) :
    (∑ x_out : ∀ ℓ : {ℓ : HubLeaf L i // ℓ ∉ F}, Dom (.leaf i ℓ.val),
      (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∉ F}, v ℓ.val (x_out ℓ)) •
        hubPartialMat T i F (fun ℓ h => x_out ⟨ℓ, h⟩)) =
      hubFullMat T i (fun ℓ => if ℓ ∈ F then leafVec T i ℓ else v ℓ) := by
  let eSplit :
      ((∀ ℓ : {ℓ : HubLeaf L i // ℓ ∉ F}, Dom (.leaf i ℓ.val)) ×
       (∀ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, Dom (.leaf i ℓ.val))) ≃
      (∀ ℓ : HubLeaf L i, Dom (.leaf i ℓ)) :=
    { toFun := fun ⟨x_out, x_in⟩ ℓ => if h : ℓ ∈ F then x_in ⟨ℓ, h⟩ else x_out ⟨ℓ, h⟩
      invFun := fun f => (fun ℓ => f ℓ.val, fun ℓ => f ℓ.val)
      left_inv := fun ⟨x_out, x_in⟩ => by
        apply Prod.ext
        · funext ⟨ℓ, hℓ⟩; simp [hℓ]
        · funext ⟨ℓ, hℓ⟩; simp [hℓ]
      right_inv := fun f => by
        funext ℓ; by_cases h : ℓ ∈ F <;> simp [h] }
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hubPartialMat, hubFullMat,
    Matrix.of_apply]
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x_out _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x_in _
  dsimp only [eSplit, Equiv.coe_fn_mk]
  have hProd :
      (∏ ℓ : HubLeaf L i,
        (if ℓ ∈ F then leafVec T i ℓ else v ℓ)
          (if h : ℓ ∈ F then x_in ⟨ℓ, h⟩ else x_out ⟨ℓ, h⟩)) =
      (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, leafVec T i ℓ.val (x_in ℓ)) *
      (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∉ F}, v ℓ.val (x_out ℓ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ : HubLeaf L i => ℓ ∈ F)]
    congr 1
    · rw [← Finset.prod_coe_sort (Finset.univ.filter (fun ℓ : HubLeaf L i => ℓ ∈ F))]
      let e1 : {ℓ : HubLeaf L i // ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∈ F)} ≃
          {ℓ : HubLeaf L i // ℓ ∈ F} :=
        { toFun := fun ⟨ℓ, h⟩ => ⟨ℓ, (Finset.mem_filter.mp h).2⟩
          invFun := fun ⟨ℓ, h⟩ => ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.prod_comp e1.symm]
      apply Finset.prod_congr rfl; intro ⟨ℓ, hℓ⟩ _
      simp [e1, hℓ]
    · rw [← Finset.prod_coe_sort (Finset.univ.filter (fun ℓ : HubLeaf L i => ¬ ℓ ∈ F))]
      let e2 : {ℓ : HubLeaf L i // ℓ ∈ Finset.univ.filter (fun ℓ => ¬ ℓ ∈ F)} ≃
          {ℓ : HubLeaf L i // ℓ ∉ F} :=
        { toFun := fun ⟨ℓ, h⟩ => ⟨ℓ, (Finset.mem_filter.mp h).2⟩
          invFun := fun ⟨ℓ, h⟩ => ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.prod_comp e2.symm]
      apply Finset.prod_congr rfl; intro ⟨ℓ, hℓ⟩ _
      simp [e2, hℓ]
  rw [hProd]; ring

/-! ### Exact Boundary & Contraction Characterization of Hub Singletons, Stars, Double-Stars, and Full 3-Cycle -/

lemma boundaryLegs_hubSingleton (L : BinaryLCS) (i : Fin 3) :
    boundaryLegs (threeCycleInc L) ({.hub i} : Finset (ThreeCycleSite L)) =
      threeCycleInc L (.hub i) := by
  ext w
  rw [mem_boundaryLegs_iff]
  simp only [Finset.mem_singleton, exists_eq_left]
  constructor
  · exact And.left
  · intro hw
    refine ⟨hw, ?_⟩
    cases w with
    | cyc j =>
      rcases cyc_mem_threeCycleInc_hub_prev3.mp hw with h1 | h2
      · subst h1
        exact ⟨.hub (prev3 i), ⟨fun h => prev3_ne_self i (ThreeCycleSite.hub.inj h),
          cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inr rfl)⟩⟩
      · subst h2
        exact ⟨.hub (j + 1), ⟨fun h => fin3_ne_add1 j (ThreeCycleSite.hub.inj h).symm,
          cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inl (prev3_add1 j).symm)⟩⟩
    | leaf j ℓ =>
      have hji := leaf_mem_threeCycleInc_hub.mp hw; subst hji
      exact ⟨.leaf j ℓ, ⟨(by intro h; exact nomatch h), mem_threeCycleInc_leaf.mpr rfl⟩⟩

lemma eval_hubSingleton_iff {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T₁ T₂ : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e)) (i : Fin 3) :
    evalSubTNK (threeCycleInc L) T₁ {.hub i} (boundaryLegs (threeCycleInc L) {.hub i}) =
      evalSubTNK (threeCycleInc L) T₂ {.hub i} (boundaryLegs (threeCycleInc L) {.hub i}) ↔
    hubVal T₁ i = hubVal T₂ i := by
  set O := boundaryLegs (threeCycleInc L) ({.hub i} : Finset (ThreeCycleSite L))
  have hB : O = threeCycleInc L (.hub i) := boundaryLegs_hubSingleton L i
  have hSdiff : ({.hub i} : Finset (ThreeCycleSite L)).biUnion (threeCycleInc L) \ O = ∅ := by
    rw [hB, Finset.singleton_biUnion, Finset.sdiff_self]
  have hEval : ∀ (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
      (x : LegAssign Dom O),
      evalSubTNK (threeCycleInc L) T {.hub i} O x =
        T (.hub i) (fun l => x ⟨l.val, hB.symm ▸ l.2⟩) := by
    intro T x
    unfold evalSubTNK
    let eEmpty : Unit ≃ LegAssign Dom (({.hub i} : Finset (ThreeCycleSite L)).biUnion
        (threeCycleInc L) \ O) :=
      { toFun := fun _ l => False.elim (by rw [hSdiff] at l; exact Finset.notMem_empty _ l.2)
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun w => by funext l; exfalso; rw [hSdiff] at l; exact Finset.notMem_empty _ l.2 }
    rw [← Equiv.sum_comp eEmpty, Fintype.sum_unique]
    let eOne : Unit ≃ {e : ThreeCycleSite L // e ∈ ({.hub i} : Finset (ThreeCycleSite L))} :=
      { toFun := fun _ => ⟨.hub i, Finset.mem_singleton_self _⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun ⟨e, he⟩ => Subtype.ext (Finset.mem_singleton.mp he).symm }
    rw [← Equiv.prod_comp eOne, Fintype.prod_unique]
    dsimp only [eOne, Equiv.coe_fn_mk]
    apply congrArg (T (.hub i)); funext ⟨w, hw⟩
    have hwB : w ∈ O := hB.symm ▸ hw
    simp only [hwB, ↓reduceDIte]
  constructor
  · intro hEq
    funext r c f
    have hx := congrFun hEq (fun l => mkHubAssign i r c f ⟨l.val, hB ▸ l.2⟩)
    rw [hEval T₁, hEval T₂] at hx
    exact hx
  · intro hH
    funext x
    rw [hEval T₁, hEval T₂, hubVal_eq T₁ i, hubVal_eq T₂ i, hH]

lemma mem_boundaryLegs_starSites_iff {L : BinaryLCS} (i : Fin 3) (F : Finset (HubLeaf L i))
    (w : ThreeCycleWire L) :
    w ∈ boundaryLegs (threeCycleInc L) (starSites L i F) ↔
      w = .cyc (prev3 i) ∨ w = .cyc i ∨ ∃ ℓ : HubLeaf L i, ℓ ∉ F ∧ w = .leaf i ℓ := by
  rw [mem_boundaryLegs_iff]
  cases w with
  | cyc j =>
    simp only [ThreeCycleWire.cyc.injEq, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨⟨e, heA, hwe⟩, _⟩
      cases e with
      | hub k =>
        have hki : k = i := hub_mem_starSites_iff.mp heA; subst hki
        exact cyc_mem_threeCycleInc_hub_prev3.mp hwe
      | leaf k ℓ => simp [threeCycleInc] at hwe
    · rintro (h1 | h2)
      · subst h1
        exact ⟨⟨.hub i, by simp [starSites], cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inl rfl)⟩,
          ⟨.hub (prev3 i), ⟨by rw [hub_mem_starSites_iff]; exact prev3_ne_self i,
            cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inr rfl)⟩⟩⟩
      · subst h2
        exact ⟨⟨.hub j, by simp [starSites], cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inr rfl)⟩,
          ⟨.hub (j + 1), ⟨by rw [hub_mem_starSites_iff]; exact (fin3_ne_add1 j).symm,
            cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inl (prev3_add1 j).symm)⟩⟩⟩
  | leaf j ℓ =>
    simp only [reduceCtorEq, false_or]
    constructor
    · rintro ⟨⟨e₁, he₁A, hwe₁⟩, ⟨e₂, he₂Not, hwe₂⟩⟩
      have hji : j = i := by
        cases e₁ with
        | hub k =>
          have hki : k = i := hub_mem_starSites_iff.mp he₁A; subst hki
          exact leaf_mem_threeCycleInc_hub.mp hwe₁
        | leaf k ℓ' =>
          have hEq := mem_threeCycleInc_leaf.mp hwe₁; cases hEq
          exact (leaf_mem_starSites_iff.mp he₁A).1
      subst hji
      refine ⟨ℓ, ?_, rfl⟩
      intro hℓF
      cases e₂ with
      | hub k =>
        have hki := leaf_mem_threeCycleInc_hub.mp hwe₂; subst hki
        exact he₂Not (by simp [starSites])
      | leaf k ℓ' =>
        have hEq := mem_threeCycleInc_leaf.mp hwe₂; cases hEq
        exact he₂Not (leaf_mem_starSites_iff.mpr ⟨rfl, hℓF⟩)
    · rintro ⟨ℓ', hℓ'Not, hEq⟩
      cases hEq
      exact ⟨⟨.hub i, by simp [starSites], leaf_mem_threeCycleInc_hub.mpr rfl⟩,
        ⟨.leaf i ℓ', ⟨fun h => hℓ'Not (by rcases leaf_mem_starSites_iff.mp h with ⟨_, h'⟩; exact h'),
          mem_threeCycleInc_leaf.mpr rfl⟩⟩⟩

lemma mem_internal_starSites_iff {L : BinaryLCS} (i : Fin 3) (F : Finset (HubLeaf L i))
    (w : ThreeCycleWire L) :
    w ∈ (starSites L i F).biUnion (threeCycleInc L) \ boundaryLegs (threeCycleInc L) (starSites L i F) ↔
      ∃ ℓ : HubLeaf L i, ℓ ∈ F ∧ w = .leaf i ℓ := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_starSites_iff]
  constructor
  · rintro ⟨⟨e, heA, hwe⟩, hNotB⟩
    cases w with
    | cyc j =>
      exfalso; apply hNotB
      cases e with
      | hub k =>
        have hki : k = i := hub_mem_starSites_iff.mp heA; subst hki
        rcases cyc_mem_threeCycleInc_hub_prev3.mp hwe with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      | leaf k ℓ => simp [threeCycleInc] at hwe
    | leaf j ℓ =>
      have hji : j = i := by
        cases e with
        | hub k =>
          have hki : k = i := hub_mem_starSites_iff.mp heA; subst hki
          exact leaf_mem_threeCycleInc_hub.mp hwe
        | leaf k ℓ' =>
          have hEq := mem_threeCycleInc_leaf.mp hwe; cases hEq
          exact (leaf_mem_starSites_iff.mp heA).1
      subst hji
      by_cases hℓF : ℓ ∈ F
      · exact ⟨ℓ, hℓF, rfl⟩
      · exact False.elim (hNotB (Or.inr (Or.inr ⟨ℓ, hℓF, rfl⟩)))
  · rintro ⟨ℓ, hℓF, rfl⟩
    have h := leaf_internal_starSites hℓF
    rwa [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_starSites_iff] at h

/-- Exact formula for `evalSubTNK` on a single-hub star `starSites L i F`. -/
lemma eval_starSites_eq {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (F : Finset (HubLeaf L i))
    (x : LegAssign Dom (boundaryLegs (threeCycleInc L) (starSites L i F))) :
    evalSubTNK (threeCycleInc L) T (starSites L i F)
      (boundaryLegs (threeCycleInc L) (starSites L i F)) x =
      hubPartialMat T i F
        (fun ℓ hℓ => x ⟨.leaf i ℓ, (mem_boundaryLegs_starSites_iff i F _).mpr (Or.inr (Or.inr ⟨ℓ, hℓ, rfl⟩))⟩)
        (x ⟨.cyc (prev3 i), (mem_boundaryLegs_starSites_iff i F _).mpr (Or.inl rfl)⟩)
        (x ⟨.cyc i, (mem_boundaryLegs_starSites_iff i F _).mpr (Or.inr (Or.inl rfl))⟩) := by
  let eInt : (∀ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, Dom (.leaf i ℓ.val)) ≃
      LegAssign Dom ((starSites L i F).biUnion (threeCycleInc L) \
        boundaryLegs (threeCycleInc L) (starSites L i F)) :=
    { toFun := fun x_in ⟨w, hw⟩ =>
        match w, hw with
        | .leaf j ℓ, hw =>
          have h := (mem_internal_starSites_iff i F _).mp hw
          have hji : j = i := by rcases h with ⟨_, _, hEq⟩; cases hEq; rfl
          have hℓF : hji ▸ ℓ ∈ F := by
            subst hji; rcases h with ⟨ℓ', hℓ', hEq⟩; cases hEq; exact hℓ'
          castLeafDom hji ℓ (x_in ⟨hji ▸ ℓ, hℓF⟩)
        | .cyc j, hw =>
          False.elim (by rcases (mem_internal_starSites_iff i F _).mp hw with ⟨_, _, hEq⟩; exact nomatch hEq)
      invFun := fun w ⟨ℓ, hℓ⟩ => w ⟨.leaf i ℓ, leaf_internal_starSites hℓ⟩
      left_inv := fun x_in => by funext ⟨ℓ, hℓ⟩; rfl
      right_inv := fun w => by
        funext ⟨u, hu⟩
        rcases (mem_internal_starSites_iff i F u).mp hu with ⟨ℓ, hℓ, rfl⟩
        rfl }
  unfold evalSubTNK hubPartialMat
  rw [Matrix.of_apply, ← Equiv.sum_comp eInt]
  apply Finset.sum_congr rfl; intro x_in _
  let valSite : ThreeCycleSite L → K := fun e =>
    match e with
    | .hub k =>
      if hk : k = i then
        hubVal T i
          (x ⟨.cyc (prev3 i), (mem_boundaryLegs_starSites_iff i F _).mpr (Or.inl rfl)⟩)
          (x ⟨.cyc i, (mem_boundaryLegs_starSites_iff i F _).mpr (Or.inr (Or.inl rfl))⟩)
          (fun ℓ => if h : ℓ ∈ F then x_in ⟨ℓ, h⟩
            else x ⟨.leaf i ℓ, (mem_boundaryLegs_starSites_iff i F _).mpr (Or.inr (Or.inr ⟨ℓ, h, rfl⟩))⟩)
      else 1
    | .leaf k ℓ =>
      if hk : k = i then
        if hℓ : hk ▸ ℓ ∈ F then leafVec T i (hk ▸ ℓ) (x_in ⟨hk ▸ ℓ, hℓ⟩) else 1
      else 1
  rw [prod_coe_eq_prod_of_indep (starSites L i F) _ valSite]
  · unfold starSites
    rw [Finset.prod_insert (by simp)]
    congr 1
    · simp [valSite]; rfl
    · rw [Finset.prod_image (fun a _ b _ h => by cases h; rfl), ← Finset.prod_coe_sort F]
      apply Finset.prod_congr rfl; intro ⟨ℓ, hℓ⟩ _
      simp [valSite, hℓ]
  · intro ⟨e, he⟩
    cases e with
    | hub k =>
      have hki : k = i := hub_mem_starSites_iff.mp he; subst hki
      simp only [valSite, ↓reduceDIte]
      rw [hubVal_eq T k]
      congr 1
      · simp [(mem_boundaryLegs_starSites_iff k F _).mpr (Or.inl rfl)]
      · simp [(mem_boundaryLegs_starSites_iff k F _).mpr (Or.inr (Or.inl rfl))]
      · funext ℓ
        by_cases hℓ : ℓ ∈ F
        · have hNotB : ThreeCycleWire.leaf k ℓ ∉ boundaryLegs (threeCycleInc L) (starSites L k F) := by
            rw [mem_boundaryLegs_starSites_iff]; rintro (h | h | ⟨ℓ', hℓ', hEq⟩)
            · exact nomatch h
            · exact nomatch h
            · cases hEq; exact hℓ' hℓ
          simp only [hNotB, ↓reduceDIte, hℓ]; rfl
        · have hB : ThreeCycleWire.leaf k ℓ ∈ boundaryLegs (threeCycleInc L) (starSites L k F) :=
            (mem_boundaryLegs_starSites_iff k F _).mpr (Or.inr (Or.inr ⟨ℓ, hℓ, rfl⟩))
          simp [hB, hℓ]
    | leaf k ℓ =>
      rcases leaf_mem_starSites_iff.mp he with ⟨rfl, hℓF⟩
      simp only [valSite, ↓reduceDIte, hℓF]
      rw [leafVec_eq T k ℓ]
      have hNotB : ThreeCycleWire.leaf k ℓ ∉ boundaryLegs (threeCycleInc L) (starSites L k F) := by
        rw [mem_boundaryLegs_starSites_iff]; rintro (h | h | ⟨ℓ', hℓ', hEq⟩)
        · exact nomatch h
        · exact nomatch h
        · cases hEq; exact hℓ' hℓF
      simp only [hNotB, ↓reduceDIte]; rfl

/-- Exact equivalence of `evalSubTNK` on a single-hub star `starSites L i F` with equality of
`hubPartialMat` across all open-leaf assignments. -/
theorem eval_starSites_iff {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T₁ T₂ : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (F : Finset (HubLeaf L i)) :
    evalSubTNK (threeCycleInc L) T₁ (starSites L i F)
      (boundaryLegs (threeCycleInc L) (starSites L i F)) =
      evalSubTNK (threeCycleInc L) T₂ (starSites L i F)
        (boundaryLegs (threeCycleInc L) (starSites L i F)) ↔
    ∀ x_out : ∀ ℓ : HubLeaf L i, ℓ ∉ F → Dom (.leaf i ℓ),
      hubPartialMat T₁ i F x_out = hubPartialMat T₂ i F x_out := by
  constructor
  · intro hEq x_out
    ext r c
    let x : LegAssign Dom (boundaryLegs (threeCycleInc L) (starSites L i F)) :=
      fun ⟨w, hw⟩ =>
        match w, hw with
        | .cyc j, hw =>
          if h1 : j = prev3 i then h1 ▸ r
          else if h2 : j = i then h2 ▸ c
          else False.elim (by
            rcases (mem_boundaryLegs_starSites_iff i F _).mp hw with h | h | ⟨_, _, h⟩
            · exact h1 (ThreeCycleWire.cyc.inj h)
            · exact h2 (ThreeCycleWire.cyc.inj h)
            · exact nomatch h)
        | .leaf j ℓ, hw =>
          have h := (mem_boundaryLegs_starSites_iff i F _).mp hw
          have hji : j = i := by
            rcases h with h | h | ⟨_, _, hEq⟩
            · exact nomatch h
            · exact nomatch h
            · cases hEq; rfl
          have hℓNot : hji ▸ ℓ ∉ F := by
            subst hji
            rcases h with h | h | ⟨ℓ', hℓ', hEq⟩
            · exact nomatch h
            · exact nomatch h
            · cases hEq; exact hℓ'
          castLeafDom hji ℓ (x_out (hji ▸ ℓ) hℓNot)
    have hx := congrFun hEq x
    rw [eval_starSites_eq T₁, eval_starSites_eq T₂] at hx
    simpa [x, self_ne_prev3 i] using hx
  · intro hM
    funext x
    rw [eval_starSites_eq T₁, eval_starSites_eq T₂, hM]

lemma mem_boundaryLegs_doubleStarSites_iff {L : BinaryLCS} (i : Fin 3)
    (F₁ : Finset (HubLeaf L i)) (F₂ : Finset (HubLeaf L (i + 1))) (w : ThreeCycleWire L) :
    w ∈ boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) ↔
      w = .cyc (prev3 i) ∨ w = .cyc (i + 1) ∨
      (∃ ℓ : HubLeaf L i, ℓ ∉ F₁ ∧ w = .leaf i ℓ) ∨
      (∃ ℓ : HubLeaf L (i + 1), ℓ ∉ F₂ ∧ w = .leaf (i + 1) ℓ) := by
  rw [mem_boundaryLegs_iff]
  have hHubMem : ∀ k : Fin 3, ThreeCycleSite.hub k ∈ doubleStarSites L i F₁ F₂ ↔
      k = i ∨ k = i + 1 := by
    intro k; simp [doubleStarSites, hub_mem_starSites_iff]
  cases w with
  | cyc j =>
    simp only [ThreeCycleWire.cyc.injEq, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨⟨_, _, _⟩, ⟨e₂, he₂Not, hwe₂⟩⟩
      cases e₂ with
      | leaf _ _ => simp [threeCycleInc] at hwe₂
      | hub k =>
        have hkNot' : ¬ (k = i ∨ k = i + 1) := by rwa [hHubMem] at he₂Not
        have hk2 : k = prev3 i := by
          fin_cases i <;> fin_cases k <;> simp_all [prev3]
        subst hk2
        have hj := cyc_mem_threeCycleInc_hub_prev3.mp hwe₂
        rcases hj with rfl | rfl
        · right; fin_cases i <;> decide
        · left; rfl
    · rintro (h1 | h2)
      · subst h1
        exact ⟨⟨.hub i, (hHubMem i).mpr (Or.inl rfl), cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inl rfl)⟩,
          ⟨.hub (prev3 i), ⟨by rw [hHubMem]; rintro (h | h); exact prev3_ne_self i h; exact fin3_add1_ne_prev3 i h.symm,
            cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inr rfl)⟩⟩⟩
      · subst h2
        exact ⟨⟨.hub (i + 1), (hHubMem _).mpr (Or.inr rfl), cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inr rfl)⟩,
          ⟨.hub (prev3 i), ⟨by rw [hHubMem]; rintro (h | h); exact prev3_ne_self i h; exact fin3_add1_ne_prev3 i h.symm,
            cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inl (by fin_cases i <;> decide))⟩⟩⟩
  | leaf j ℓ =>
    simp only [reduceCtorEq, false_or]
    constructor
    · rintro ⟨⟨e₁, he₁A, hwe₁⟩, ⟨e₂, he₂Not, hwe₂⟩⟩
      have hji : j = i ∨ j = i + 1 := by
        cases e₁ with
        | hub k =>
          have hjk := leaf_mem_threeCycleInc_hub.mp hwe₁; subst hjk
          exact (hHubMem j).mp he₁A
        | leaf k ℓ' =>
          have hEq := mem_threeCycleInc_leaf.mp hwe₁; cases hEq
          rcases Finset.mem_union.mp he₁A with h1 | h2
          · exact Or.inl (leaf_mem_starSites_iff.mp h1).1
          · exact Or.inr (leaf_mem_starSites_iff.mp h2).1
      rcases hji with rfl | rfl
      · left; refine ⟨ℓ, fun hℓF => ?_, rfl⟩
        cases e₂ with
        | hub k =>
          have hkj := leaf_mem_threeCycleInc_hub.mp hwe₂; subst hkj
          exact he₂Not ((hHubMem _).mpr (Or.inl rfl))
        | leaf k ℓ' =>
          have hEq := mem_threeCycleInc_leaf.mp hwe₂; cases hEq
          exact he₂Not (Finset.mem_union_left _ (leaf_mem_starSites_iff.mpr ⟨rfl, hℓF⟩))
      · right; refine ⟨ℓ, fun hℓF => ?_, rfl⟩
        cases e₂ with
        | hub k =>
          have hkj := leaf_mem_threeCycleInc_hub.mp hwe₂; subst hkj
          exact he₂Not ((hHubMem _).mpr (Or.inr rfl))
        | leaf k ℓ' =>
          have hEq := mem_threeCycleInc_leaf.mp hwe₂; cases hEq
          exact he₂Not (Finset.mem_union_right _ (leaf_mem_starSites_iff.mpr ⟨rfl, hℓF⟩))
    · rintro (⟨ℓ', hℓ'Not, hEq⟩ | ⟨ℓ', hℓ'Not, hEq⟩)
      · cases hEq
        refine ⟨⟨.hub i, (hHubMem i).mpr (Or.inl rfl), leaf_mem_threeCycleInc_hub.mpr rfl⟩,
          ⟨.leaf i ℓ', ⟨fun h => ?_, mem_threeCycleInc_leaf.mpr rfl⟩⟩⟩
        rcases Finset.mem_union.mp h with h1 | h2
        · rcases leaf_mem_starSites_iff.mp h1 with ⟨_, h'⟩; exact hℓ'Not h'
        · exact fin3_ne_add1 i (leaf_mem_starSites_iff.mp h2).1
      · cases hEq
        refine ⟨⟨.hub (i + 1), (hHubMem _).mpr (Or.inr rfl), leaf_mem_threeCycleInc_hub.mpr rfl⟩,
          ⟨.leaf (i + 1) ℓ', ⟨fun h => ?_, mem_threeCycleInc_leaf.mpr rfl⟩⟩⟩
        rcases Finset.mem_union.mp h with h1 | h2
        · exact fin3_ne_add1 i (leaf_mem_starSites_iff.mp h1).1.symm
        · rcases leaf_mem_starSites_iff.mp h2 with ⟨_, h'⟩; exact hℓ'Not h'

lemma mem_internal_doubleStarSites_iff {L : BinaryLCS} (i : Fin 3)
    (F₁ : Finset (HubLeaf L i)) (F₂ : Finset (HubLeaf L (i + 1))) (w : ThreeCycleWire L) :
    w ∈ (doubleStarSites L i F₁ F₂).biUnion (threeCycleInc L) \
        boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) ↔
      w = .cyc i ∨
      (∃ ℓ : HubLeaf L i, ℓ ∈ F₁ ∧ w = .leaf i ℓ) ∨
      (∃ ℓ : HubLeaf L (i + 1), ℓ ∈ F₂ ∧ w = .leaf (i + 1) ℓ) := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_doubleStarSites_iff]
  constructor
  · rintro ⟨⟨e, heA, hwe⟩, hNotB⟩
    cases w with
    | cyc j =>
      left; congr 1
      have hne2 : j ≠ prev3 i := fun h => hNotB (Or.inl (congrArg ThreeCycleWire.cyc h))
      have hne1 : j ≠ i + 1 := fun h => hNotB (Or.inr (Or.inl (congrArg ThreeCycleWire.cyc h)))
      fin_cases i <;> fin_cases j <;> simp_all [prev3]
    | leaf j ℓ =>
      have hji : j = i ∨ j = i + 1 := by
        cases e with
        | hub k =>
          have hjk := leaf_mem_threeCycleInc_hub.mp hwe; subst hjk
          rcases Finset.mem_union.mp heA with h1 | h2
          · exact Or.inl (hub_mem_starSites_iff.mp h1)
          · exact Or.inr (hub_mem_starSites_iff.mp h2)
        | leaf k ℓ' =>
          have hEq := mem_threeCycleInc_leaf.mp hwe; cases hEq
          rcases Finset.mem_union.mp heA with h1 | h2
          · exact Or.inl (leaf_mem_starSites_iff.mp h1).1
          · exact Or.inr (leaf_mem_starSites_iff.mp h2).1
      rcases hji with rfl | rfl
      · by_cases hℓF : ℓ ∈ F₁
        · exact Or.inr (Or.inl ⟨ℓ, hℓF, rfl⟩)
        · exact False.elim (hNotB (Or.inr (Or.inr (Or.inl ⟨ℓ, hℓF, rfl⟩))))
      · by_cases hℓF : ℓ ∈ F₂
        · exact Or.inr (Or.inr ⟨ℓ, hℓF, rfl⟩)
        · exact False.elim (hNotB (Or.inr (Or.inr (Or.inr ⟨ℓ, hℓF, rfl⟩))))
  · rintro (rfl | ⟨ℓ, hℓF, rfl⟩ | ⟨ℓ, hℓF, rfl⟩)
    · have h := cyc_internal_doubleStarSites (L := L) (i := i) (F₁ := F₁) (F₂ := F₂)
      rwa [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_doubleStarSites_iff] at h
    · have h := leaf_internal_doubleStarSites_left (L := L) (i := i) (F₁ := F₁) (F₂ := F₂) hℓF
      rwa [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_doubleStarSites_iff] at h
    · have h := leaf_internal_doubleStarSites_right (L := L) (i := i) (F₁ := F₁) (F₂ := F₂) hℓF
      rwa [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_doubleStarSites_iff] at h

/-- Exact matrix-product formula for `evalSubTNK` on a 2-hub double-star `doubleStarSites L i F₁ F₂`. -/
lemma eval_doubleStarSites_eq {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (F₁ : Finset (HubLeaf L i)) (F₂ : Finset (HubLeaf L (i + 1)))
    (x : LegAssign Dom (boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂))) :
    evalSubTNK (threeCycleInc L) T (doubleStarSites L i F₁ F₂)
      (boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂)) x =
      (hubPartialMat T i F₁
          (fun ℓ hℓ => x ⟨.leaf i ℓ,
            (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨ℓ, hℓ, rfl⟩)))⟩) *
        reRow (congrArg (fun j => Dom (.cyc j)) (prev3_add1 i))
          (hubPartialMat T (i + 1) F₂
            (fun ℓ hℓ => x ⟨.leaf (i + 1) ℓ,
              (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨ℓ, hℓ, rfl⟩)))⟩)))
        (x ⟨.cyc (prev3 i), (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inl rfl)⟩)
        (x ⟨.cyc (i + 1), (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inl rfl))⟩) := by
  let A := doubleStarSites L i F₁ F₂
  let O := boundaryLegs (threeCycleInc L) A
  have hRowEq : Dom (.cyc (prev3 (i + 1))) = Dom (.cyc i) :=
    congrArg (fun j => Dom (.cyc j)) (prev3_add1 i)
  let eInt : (Dom (.cyc i) ×
      (∀ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F₁}, Dom (.leaf i ℓ.val)) ×
      (∀ ℓ : {ℓ : HubLeaf L (i + 1) // ℓ ∈ F₂}, Dom (.leaf (i + 1) ℓ.val))) ≃
      LegAssign Dom (A.biUnion (threeCycleInc L) \ O) :=
    { toFun := fun ⟨k, x₁, x₂⟩ ⟨w, hw⟩ =>
        match w, hw with
        | .cyc j, hw =>
          have hji : j = i := by
            rcases (mem_internal_doubleStarSites_iff i F₁ F₂ _).mp hw with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
            · exact ThreeCycleWire.cyc.inj h
            · exact nomatch h
            · exact nomatch h
          hji.symm ▸ k
        | .leaf j ℓ, hw =>
          if h1 : j = i then
            have hℓF : h1 ▸ ℓ ∈ F₁ := by
              subst h1
              rcases (mem_internal_doubleStarSites_iff j F₁ F₂ _).mp hw with h | ⟨ℓ', hℓ', hEq⟩ | ⟨_, _, hEq⟩
              · exact nomatch h
              · cases hEq; exact hℓ'
              · have hne : j = j + 1 := by injection hEq
                exact False.elim (fin3_ne_add1 j hne)
            castLeafDom h1 ℓ (x₁ ⟨h1 ▸ ℓ, hℓF⟩)
          else
            have h2 : j = i + 1 := by
              rcases (mem_internal_doubleStarSites_iff i F₁ F₂ _).mp hw with h | ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
              · exact nomatch h
              · have heq : j = i := by injection hEq
                exact False.elim (h1 heq)
              · injection hEq
            have hℓF : h2 ▸ ℓ ∈ F₂ := by
              subst h2
              rcases (mem_internal_doubleStarSites_iff i F₁ F₂ _).mp hw with h | ⟨_, _, hEq⟩ | ⟨ℓ', hℓ', hEq⟩
              · exact nomatch h
              · have heq : i + 1 = i := by injection hEq
                exact False.elim (h1 heq)
              · cases hEq; exact hℓ'
            castLeafDom h2 ℓ (x₂ ⟨h2 ▸ ℓ, hℓF⟩)
      invFun := fun w =>
        (w ⟨.cyc i, cyc_internal_doubleStarSites⟩,
         fun ⟨ℓ, hℓ⟩ => w ⟨.leaf i ℓ, leaf_internal_doubleStarSites_left hℓ⟩,
         fun ⟨ℓ, hℓ⟩ => w ⟨.leaf (i + 1) ℓ, leaf_internal_doubleStarSites_right hℓ⟩)
      left_inv := fun ⟨k, x₁, x₂⟩ => by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext ⟨ℓ, hℓ⟩; simp
        · funext ⟨ℓ, hℓ⟩; simp [(fin3_ne_add1 i).symm]
      right_inv := fun w => by
        funext ⟨u, hu⟩
        rcases (mem_internal_doubleStarSites_iff i F₁ F₂ u).mp hu with rfl | ⟨ℓ, hℓ, rfl⟩ | ⟨ℓ, hℓ, rfl⟩
        · rfl
        · simp
        · simp [(fin3_ne_add1 i).symm] }
  have hDisj : Disjoint (starSites L i F₁) (starSites L (i + 1) F₂) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    cases e with
    | hub k =>
      have h1 := hub_mem_starSites_iff.mp he1
      have h2 := hub_mem_starSites_iff.mp he2
      exact fin3_ne_add1 i (h1.symm.trans h2)
    | leaf k ℓ =>
      have h1 := (leaf_mem_starSites_iff.mp he1).1
      have h2 := (leaf_mem_starSites_iff.mp he2).1
      exact fin3_ne_add1 i (h1.symm.trans h2)
  have hCastK : ∀ (k : Dom (.cyc i)) (hw : ThreeCycleWire.cyc (prev3 (i + 1)) ∈ A.biUnion (threeCycleInc L) \ O)
      (x₁ : ∀ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F₁}, Dom (.leaf i ℓ.val))
      (x₂ : ∀ ℓ : {ℓ : HubLeaf L (i + 1) // ℓ ∈ F₂}, Dom (.leaf (i + 1) ℓ.val)),
      eInt (k, x₁, x₂) ⟨.cyc (prev3 (i + 1)), hw⟩ = (hRowEq.symm ▸ k) := by
    fin_cases i <;> intro k hw x₁ x₂ <;> rfl
  unfold evalSubTNK
  rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro k _
  rw [Fintype.sum_prod_type, reRow_apply]
  simp only [hubPartialMat, Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x₂ _
  let valSite : ThreeCycleSite L → K := fun e =>
    match e with
    | .hub j =>
      if h1 : j = i then
        hubVal T i
          (x ⟨.cyc (prev3 i), (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inl rfl)⟩)
          k
          (fun ℓ => if h : ℓ ∈ F₁ then x₁ ⟨ℓ, h⟩
            else x ⟨.leaf i ℓ, (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨ℓ, h, rfl⟩)))⟩)
      else if h2 : j = i + 1 then
        hubVal T (i + 1)
          (hRowEq.symm ▸ k)
          (x ⟨.cyc (i + 1), (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inl rfl))⟩)
          (fun ℓ => if h : ℓ ∈ F₂ then x₂ ⟨ℓ, h⟩
            else x ⟨.leaf (i + 1) ℓ, (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨ℓ, h, rfl⟩)))⟩)
      else 1
    | .leaf j ℓ =>
      if h1 : j = i then
        if hℓ : h1 ▸ ℓ ∈ F₁ then leafVec T i (h1 ▸ ℓ) (x₁ ⟨h1 ▸ ℓ, hℓ⟩) else 1
      else if h2 : j = i + 1 then
        if hℓ : h2 ▸ ℓ ∈ F₂ then leafVec T (i + 1) (h2 ▸ ℓ) (x₂ ⟨h2 ▸ ℓ, hℓ⟩) else 1
      else 1
  rw [prod_coe_eq_prod_of_indep A _ valSite]
  · change ∏ e ∈ starSites L i F₁ ∪ starSites L (i + 1) F₂, valSite e = _
    rw [Finset.prod_union hDisj]
    have hP1 : ∏ e ∈ starSites L i F₁, valSite e =
        hubVal T i
          (x ⟨.cyc (prev3 i), (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inl rfl)⟩)
          k
          (fun ℓ => if h : ℓ ∈ F₁ then x₁ ⟨ℓ, h⟩
            else x ⟨.leaf i ℓ, (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨ℓ, h, rfl⟩)))⟩) *
        ∏ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F₁}, leafVec T i ℓ.val (x₁ ℓ) := by
      unfold starSites; rw [Finset.prod_insert (by simp)]
      congr 1
      · simp [valSite]
      · rw [Finset.prod_image (fun a _ b _ h => by cases h; rfl), ← Finset.prod_coe_sort F₁]
        apply Finset.prod_congr rfl; intro ⟨ℓ, hℓ⟩ _; simp [valSite, hℓ]
    have hP2 : ∏ e ∈ starSites L (i + 1) F₂, valSite e =
        hubVal T (i + 1)
          (hRowEq.symm ▸ k)
          (x ⟨.cyc (i + 1), (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inl rfl))⟩)
          (fun ℓ => if h : ℓ ∈ F₂ then x₂ ⟨ℓ, h⟩
            else x ⟨.leaf (i + 1) ℓ, (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨ℓ, h, rfl⟩)))⟩) *
        ∏ ℓ : {ℓ : HubLeaf L (i + 1) // ℓ ∈ F₂}, leafVec T (i + 1) ℓ.val (x₂ ℓ) := by
      unfold starSites; rw [Finset.prod_insert (by simp)]
      congr 1
      · simp [valSite, (fin3_ne_add1 i).symm]
      · rw [Finset.prod_image (fun a _ b _ h => by cases h; rfl), ← Finset.prod_coe_sort F₂]
        apply Finset.prod_congr rfl; intro ⟨ℓ, hℓ⟩ _; simp [valSite, (fin3_ne_add1 i).symm, hℓ]
    rw [hP1, hP2]
  · intro ⟨e, he⟩
    have hCycNotO : ThreeCycleWire.cyc i ∉ boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) :=
      (Finset.mem_sdiff.mp cyc_internal_doubleStarSites).2
    cases e with
    | hub j =>
      rcases Finset.mem_union.mp he with h1 | h2
      · have hji : j = i := hub_mem_starSites_iff.mp h1; subst hji
        simp only [valSite, ↓reduceDIte]
        rw [hubVal_eq T j]
        congr 1
        · simp [(mem_boundaryLegs_doubleStarSites_iff j F₁ F₂ _).mpr (Or.inl rfl)]
        · simp only [hCycNotO, ↓reduceDIte]; rfl
        · funext ℓ
          by_cases hℓ : ℓ ∈ F₁
          · have hNotO : ThreeCycleWire.leaf j ℓ ∉ boundaryLegs (threeCycleInc L) (doubleStarSites L j F₁ F₂) :=
              (Finset.mem_sdiff.mp (leaf_internal_doubleStarSites_left hℓ)).2
            simp [hNotO, hℓ, eInt]
          · have hO : ThreeCycleWire.leaf j ℓ ∈ boundaryLegs (threeCycleInc L) (doubleStarSites L j F₁ F₂) :=
              (mem_boundaryLegs_doubleStarSites_iff j F₁ F₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨ℓ, hℓ, rfl⟩)))
            simp [hO, hℓ]
      · have hji : j = i + 1 := hub_mem_starSites_iff.mp h2; subst hji
        simp only [valSite, (fin3_ne_add1 i).symm, ↓reduceDIte]
        rw [hubVal_eq T (i + 1)]
        congr 1
        · have hNotO : ThreeCycleWire.cyc (prev3 (i + 1)) ∉ boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) := by
            rw [prev3_add1 i]; exact hCycNotO
          simp only [hNotO, ↓reduceDIte]
          exact hCastK k _ x₁ x₂
        · simp [(mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inl rfl))]
        · funext ℓ
          by_cases hℓ : ℓ ∈ F₂
          · have hNotO : ThreeCycleWire.leaf (i + 1) ℓ ∉ boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) :=
              (Finset.mem_sdiff.mp (leaf_internal_doubleStarSites_right hℓ)).2
            simp [hNotO, hℓ, eInt, (fin3_ne_add1 i).symm]
          · have hO : ThreeCycleWire.leaf (i + 1) ℓ ∈ boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) :=
              (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨ℓ, hℓ, rfl⟩)))
            simp [hO, hℓ]
    | leaf j ℓ =>
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases leaf_mem_starSites_iff.mp h1 with ⟨rfl, hℓF⟩
        simp only [valSite, ↓reduceDIte, hℓF]
        rw [leafVec_eq T j ℓ]
        have hNotO : ThreeCycleWire.leaf j ℓ ∉ boundaryLegs (threeCycleInc L) (doubleStarSites L j F₁ F₂) :=
          (Finset.mem_sdiff.mp (leaf_internal_doubleStarSites_left hℓF)).2
        simp [hNotO, eInt]
      · rcases leaf_mem_starSites_iff.mp h2 with ⟨rfl, hℓF⟩
        simp only [valSite, (fin3_ne_add1 i).symm, ↓reduceDIte, hℓF]
        rw [leafVec_eq T (i + 1) ℓ]
        have hNotO : ThreeCycleWire.leaf (i + 1) ℓ ∉ boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) :=
          (Finset.mem_sdiff.mp (leaf_internal_doubleStarSites_right hℓF)).2
        simp [hNotO, eInt, (fin3_ne_add1 i).symm]

/-- Exact equivalence of `evalSubTNK` on `doubleStarSites L i F₁ F₂` with equality of
the matrix products `hubPartialMat T i F₁ x₁ * reRow _ (hubPartialMat T (i + 1) F₂ x₂)`. -/
theorem eval_doubleStarSites_iff {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T₁ T₂ : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e))
    (i : Fin 3) (F₁ : Finset (HubLeaf L i)) (F₂ : Finset (HubLeaf L (i + 1))) :
    evalSubTNK (threeCycleInc L) T₁ (doubleStarSites L i F₁ F₂)
      (boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂)) =
      evalSubTNK (threeCycleInc L) T₂ (doubleStarSites L i F₁ F₂)
        (boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂)) ↔
    ∀ (x₁ : ∀ ℓ : HubLeaf L i, ℓ ∉ F₁ → Dom (.leaf i ℓ))
      (x₂ : ∀ ℓ : HubLeaf L (i + 1), ℓ ∉ F₂ → Dom (.leaf (i + 1) ℓ)),
      hubPartialMat T₁ i F₁ x₁ *
          reRow (congrArg (fun j => Dom (.cyc j)) (prev3_add1 i)) (hubPartialMat T₁ (i + 1) F₂ x₂) =
        hubPartialMat T₂ i F₁ x₁ *
          reRow (congrArg (fun j => Dom (.cyc j)) (prev3_add1 i)) (hubPartialMat T₂ (i + 1) F₂ x₂) := by
  constructor
  · intro hEq x₁ x₂
    ext r c
    let x : LegAssign Dom (boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂)) :=
      fun ⟨w, hw⟩ =>
        match w, hw with
        | .cyc j, hw =>
          if h1 : j = prev3 i then h1 ▸ r
          else if h2 : j = i + 1 then h2 ▸ c
          else False.elim (by
            rcases (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mp hw with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩
            · exact h1 (ThreeCycleWire.cyc.inj h)
            · exact h2 (ThreeCycleWire.cyc.inj h)
            · exact nomatch h
            · exact nomatch h)
        | .leaf j ℓ, hw =>
          if h1 : j = i then
            have hℓNot : h1 ▸ ℓ ∉ F₁ := by
              subst h1
              rcases (mem_boundaryLegs_doubleStarSites_iff j F₁ F₂ _).mp hw with h | h | ⟨ℓ', hℓ', hEq⟩ | ⟨_, _, hEq⟩
              · exact nomatch h
              · exact nomatch h
              · cases hEq; exact hℓ'
              · have hne : j = j + 1 := by injection hEq
                exact False.elim (fin3_ne_add1 j hne)
            castLeafDom h1 ℓ (x₁ (h1 ▸ ℓ) hℓNot)
          else
            have h2 : j = i + 1 := by
              rcases (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mp hw with h | h | ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
              · exact nomatch h
              · exact nomatch h
              · have heq : j = i := by injection hEq
                exact False.elim (h1 heq)
              · injection hEq
            have hℓNot : h2 ▸ ℓ ∉ F₂ := by
              subst h2
              rcases (mem_boundaryLegs_doubleStarSites_iff i F₁ F₂ _).mp hw with h | h | ⟨_, _, hEq⟩ | ⟨ℓ', hℓ', hEq⟩
              · exact nomatch h
              · exact nomatch h
              · have heq : i + 1 = i := by injection hEq
                exact False.elim (h1 heq)
              · cases hEq; exact hℓ'
            castLeafDom h2 ℓ (x₂ (h2 ▸ ℓ) hℓNot)
    have hx := congrFun hEq x
    rw [eval_doubleStarSites_eq T₁, eval_doubleStarSites_eq T₂] at hx
    simpa [x, fin3_add1_ne_prev3 i, (fin3_ne_add1 i).symm] using hx
  · intro hM
    funext x
    rw [eval_doubleStarSites_eq T₁, eval_doubleStarSites_eq T₂, hM]

/-- Exact 3-cycle trace formula for the full contraction `evalFullTNK (threeCycleInc L) T ∅`. -/
theorem eval_full_threeCycle {K : Type} [Field K] {L : BinaryLCS}
    {Dom : ThreeCycleWire L → Type} [∀ w, Fintype (Dom w)]
    (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e)) :
    evalFullTNK (threeCycleInc L) T ∅ emptyLegAssign =
      (hubFullMat T 0 (leafVec T 0) * hubFullMat T 1 (leafVec T 1) * hubFullMat T 2 (leafVec T 2)).trace := by
  have hFullWires : (Finset.univ : Finset (ThreeCycleSite L)).biUnion (threeCycleInc L) \ ∅ =
      Finset.univ := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.notMem_empty, not_false_eq_true, and_true, iff_true]
    exact ⟨threeCycleOwner L w, threeCycleOwner_mem L w⟩
  let mkFull (k₂ : Dom (.cyc 2)) (k₁ : Dom (.cyc 1)) (k₀ : Dom (.cyc 0))
      (f₂ : ∀ ℓ : HubLeaf L 2, Dom (.leaf 2 ℓ))
      (f₁ : ∀ ℓ : HubLeaf L 1, Dom (.leaf 1 ℓ))
      (f₀ : ∀ ℓ : HubLeaf L 0, Dom (.leaf 0 ℓ)) : ∀ w : ThreeCycleWire L, Dom w
    | .cyc ⟨0, _⟩ => k₀
    | .cyc ⟨1, _⟩ => k₁
    | .cyc ⟨2, _⟩ => k₂
    | .leaf ⟨0, _⟩ ℓ => f₀ ℓ
    | .leaf ⟨1, _⟩ ℓ => f₁ ℓ
    | .leaf ⟨2, _⟩ ℓ => f₂ ℓ
  let eFull :
      ((Dom (.cyc 2) × Dom (.cyc 1) × Dom (.cyc 0)) ×
       ((∀ ℓ : HubLeaf L 2, Dom (.leaf 2 ℓ)) ×
        (∀ ℓ : HubLeaf L 1, Dom (.leaf 1 ℓ)) ×
        (∀ ℓ : HubLeaf L 0, Dom (.leaf 0 ℓ)))) ≃
      LegAssign Dom ((Finset.univ : Finset (ThreeCycleSite L)).biUnion (threeCycleInc L) \ ∅) :=
    { toFun := fun ⟨⟨k₂, k₁, k₀⟩, ⟨f₂, f₁, f₀⟩⟩ ⟨w, _⟩ => mkFull k₂ k₁ k₀ f₂ f₁ f₀ w
      invFun := fun w =>
        ((w ⟨.cyc 2, hFullWires.symm ▸ Finset.mem_univ _⟩,
          w ⟨.cyc 1, hFullWires.symm ▸ Finset.mem_univ _⟩,
          w ⟨.cyc 0, hFullWires.symm ▸ Finset.mem_univ _⟩),
         (fun ℓ => w ⟨.leaf 2 ℓ, hFullWires.symm ▸ Finset.mem_univ _⟩,
          fun ℓ => w ⟨.leaf 1 ℓ, hFullWires.symm ▸ Finset.mem_univ _⟩,
          fun ℓ => w ⟨.leaf 0 ℓ, hFullWires.symm ▸ Finset.mem_univ _⟩))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun w => by
        funext ⟨u, hu⟩
        cases u with
        | cyc j => fin_cases j <;> rfl
        | leaf j ℓ => fin_cases j <;> rfl }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eFull, Fintype.sum_prod_type]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hubFullMat, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro k₂ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro k₁ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k₀ _
  rw [Fintype.sum_prod_type]
  conv_rhs => simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro f₂ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro f₁ _
  apply Finset.sum_congr rfl; intro f₀ _
  let valSite : ThreeCycleSite L → K := fun e =>
    match e with
    | .hub ⟨0, _⟩ => hubVal T 0 k₂ k₀ f₀
    | .hub ⟨1, _⟩ => hubVal T 1 k₀ k₁ f₁
    | .hub ⟨2, _⟩ => hubVal T 2 k₁ k₂ f₂
    | .leaf ⟨0, _⟩ ℓ => leafVec T 0 ℓ (f₀ ℓ)
    | .leaf ⟨1, _⟩ ℓ => leafVec T 1 ℓ (f₁ ℓ)
    | .leaf ⟨2, _⟩ ℓ => leafVec T 2 ℓ (f₂ ℓ)
  rw [prod_coe_eq_prod_of_indep Finset.univ _ valSite]
  · rw [← Equiv.prod_comp (threeCycleSiteEquiv L).symm, Fintype.prod_sum_type,
      Fin.prod_univ_three, Fintype.prod_sigma, Fin.prod_univ_three]
    dsimp only [threeCycleSiteEquiv, Equiv.coe_fn_symm_mk, valSite]
    ring
  · intro ⟨e, _⟩
    dsimp only
    have hStrip :
        T e (fun l =>
          if h : l.val ∈ (∅ : Finset (ThreeCycleWire L)) then emptyLegAssign ⟨l.val, h⟩
          else eFull ((k₂, k₁, k₀), f₂, f₁, f₀)
            ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, h⟩⟩) =
        T e (fun l => mkFull k₂ k₁ k₀ f₂ f₁ f₀ l.val) := by
      apply congrArg (T e); funext l
      simp only [Finset.notMem_empty, ↓reduceDIte]; rfl
    rw [hStrip]
    cases e with
    | hub j =>
      rw [hubVal_eq T j]
      fin_cases j <;> rfl
    | leaf j ℓ =>
      rw [leafVec_eq T j ℓ]
      fin_cases j <;> rfl

end ContractionEngine

/-! ==========================================================================
## Part 2 — Theorem 1.1(1): Unconditional Arbitrary-Singular Soundness Over EVERY Field `K`
========================================================================== -/

section Soundness

private lemma restrict_pow_val {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    {S : Submodule K W} (A : Module.End K W) (hS : ∀ x ∈ S, A x ∈ S) :
    ∀ (k : ℕ) (x : S), ((A.restrict hS ^ k) x : W) = (A ^ k) x.val
  | 0, x => rfl
  | k + 1, x => by
    rw [pow_succ', pow_succ']
    change A (((A.restrict hS ^ k) x : W)) = A ((A ^ k) x.val)
    rw [restrict_pow_val A hS k x]

private lemma toLin'_mul_end {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    (M N : Matrix α α K) :
    (Matrix.toLin' (M * N) : Module.End K (α → K)) = Matrix.toLin' M * Matrix.toLin' N :=
  Matrix.toLin'_mul M N

/-- **Theorem 1.1(1) (`threeCycle_soundness`):**
Over **EVERY field `K`** (of arbitrary characteristic `0` or `p > 0`), for arbitrary finite bond
dimensions and arbitrary singular rectangular tensors, if every finite-dimensional `K`-linear
representation of `Γ(L)` maps `J` to `1`, then `HyperTNEntailsK K (threeCycleInc L) (threeCyclePrem L)`. -/
theorem threeCycle_soundness {K : Type} [Field K] (L : BinaryLCS)
    (hTriv : SlofstraFiniteDimTrivialK K L) :
    HyperTNEntailsK K (threeCycleInc L) (threeCyclePrem L) := by
  intro Dom _ _ T₀ T₁ hPrem
  -- Step 1: Shared hubs H_i^0 = H_i^1 (from hub singleton premises)
  have hHubEq : ∀ i : Fin 3, hubVal T₀ i = hubVal T₁ i := by
    intro i
    have hMem : boundaryPrem L {.hub i} ∈ threeCyclePrem L := by
      unfold threeCyclePrem
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    exact (eval_hubSingleton_iff T₀ T₁ i).mp (hPrem _ hMem)
  -- Step 2: Contracted rectangular matrices M^{(i)}(w)
  let leafChoice (i : Fin 3) (w : Finset (HubLeaf L i)) (ℓ : HubLeaf L i) : Dom (.leaf i ℓ) → K :=
    if ℓ ∈ w then leafVec T₁ i ℓ else leafVec T₀ i ℓ
  let matOf (i : Fin 3) (w : Finset (HubLeaf L i)) :
      Matrix (Dom (.cyc (prev3 i))) (Dom (.cyc i)) K :=
    hubFullMat T₀ i (leafChoice i w)
  have hMatOf_T1 : ∀ (i : Fin 3) (v : ∀ ℓ : HubLeaf L i, Dom (.leaf i ℓ) → K),
      hubFullMat T₁ i v = hubFullMat T₀ i v := by
    intro i v; ext r c; simp only [hubFullMat, Matrix.of_apply, hHubEq i]
  have hContract0 : ∀ (i : Fin 3) (a c : Sym L),
      (∑ x_out : ∀ ℓ : {ℓ : HubLeaf L i // ℓ ∉ flipLeaves L i a c}, Dom (.leaf i ℓ.val),
        (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∉ flipLeaves L i a c},
          leafChoice i (wMinus L i a) ℓ.val (x_out ℓ)) •
          hubPartialMat T₀ i (flipLeaves L i a c) (fun ℓ h => x_out ⟨ℓ, h⟩)) =
        matOf i (wMinus L i a) := by
    intro i a c
    rw [hubPartialMat_contract]
    congr 1; funext ℓ
    by_cases hF : ℓ ∈ flipLeaves L i a c
    · have hNotM : ℓ ∉ wMinus L i a :=
        Finset.disjoint_right.mp (wMinus_disjoint_flipLeaves L i a c) hF
      simp [leafChoice, hF, hNotM]
    · simp [hF]
  have hContract1 : ∀ (i : Fin 3) (a c : Sym L),
      (∑ x_out : ∀ ℓ : {ℓ : HubLeaf L i // ℓ ∉ flipLeaves L i a c}, Dom (.leaf i ℓ.val),
        (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∉ flipLeaves L i a c},
          leafChoice i (wMinus L i a) ℓ.val (x_out ℓ)) •
          hubPartialMat T₁ i (flipLeaves L i a c) (fun ℓ h => x_out ⟨ℓ, h⟩)) =
        matOf i (wPlus L i c) := by
    intro i a c
    rw [hubPartialMat_contract, hMatOf_T1]
    congr 1; funext ℓ
    have hUnion : ℓ ∈ wPlus L i c ↔ ℓ ∈ wMinus L i a ∨ ℓ ∈ flipLeaves L i a c := by
      rw [← wMinus_union_flipLeaves L i a c, Finset.mem_union]
    by_cases hF : ℓ ∈ flipLeaves L i a c
    · have hP : ℓ ∈ wPlus L i c := hUnion.mpr (Or.inr hF)
      simp [leafChoice, hF, hP]
    · by_cases hM : ℓ ∈ wMinus L i a
      · have hP : ℓ ∈ wPlus L i c := hUnion.mpr (Or.inl hM)
        simp [leafChoice, hF, hM, hP]
      · have hNotP : ℓ ∉ wPlus L i c := fun hp => (hUnion.mp hp).elim hM hF
        simp [leafChoice, hF, hM, hNotP]
  -- Step 3: Codeword equalities M^{(i)}(w_i^-(s)) = M^{(i)}(w_i^+(s))
  have hCodeEq : ∀ (i : Fin 3) (s : Sym L), matOf i (wMinus L i s) = matOf i (wPlus L i s) := by
    intro i s
    have hMem : boundaryPrem L (starSites L i (flipLeaves L i s s)) ∈ threeCyclePrem L := by
      unfold threeCyclePrem
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, s), rfl⟩)))
    have hPart := (eval_starSites_iff T₀ T₁ i (flipLeaves L i s s)).mp (hPrem _ hMem)
    rw [← hContract0 i s s, ← hContract1 i s s]
    apply Finset.sum_congr rfl; intro x_out _
    rw [hPart]
  let A (s : Sym L) : Matrix (Dom (.cyc 2)) (Dom (.cyc 0)) K := matOf 0 (wMinus L 0 s)
  let B (s : Sym L) : Matrix (Dom (.cyc 0)) (Dom (.cyc 1)) K := matOf 1 (wMinus L 1 s)
  let C (s : Sym L) : Matrix (Dom (.cyc 1)) (Dom (.cyc 2)) K := matOf 2 (wMinus L 2 s)
  -- Step 4: 2-hub matrix relations
  have hDoubleRel : ∀ (i : Fin 3) (a b c d : Sym L),
      boundaryPrem L (doubleStarSites L i (flipLeaves L i a c) (flipLeaves L (i + 1) b d)) ∈
        threeCyclePrem L →
      matOf i (wMinus L i a) *
          reRow (congrArg (fun j => Dom (.cyc j)) (prev3_add1 i)) (matOf (i + 1) (wMinus L (i + 1) b)) =
        matOf i (wPlus L i c) *
          reRow (congrArg (fun j => Dom (.cyc j)) (prev3_add1 i)) (matOf (i + 1) (wPlus L (i + 1) d)) := by
    intro i a b c d hMem
    have hPart := (eval_doubleStarSites_iff T₀ T₁ i
      (flipLeaves L i a c) (flipLeaves L (i + 1) b d)).mp (hPrem _ hMem)
    have hExpand : ∀ (T : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e)),
        (∑ x₁ : ∀ ℓ : {ℓ : HubLeaf L i // ℓ ∉ flipLeaves L i a c}, Dom (.leaf i ℓ.val),
          (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∉ flipLeaves L i a c},
            leafChoice i (wMinus L i a) ℓ.val (x₁ ℓ)) •
            hubPartialMat T i (flipLeaves L i a c) (fun ℓ h => x₁ ⟨ℓ, h⟩)) *
        reRow (congrArg (fun j => Dom (.cyc j)) (prev3_add1 i))
          (∑ x₂ : ∀ ℓ : {ℓ : HubLeaf L (i + 1) // ℓ ∉ flipLeaves L (i + 1) b d}, Dom (.leaf (i + 1) ℓ.val),
            (∏ ℓ : {ℓ : HubLeaf L (i + 1) // ℓ ∉ flipLeaves L (i + 1) b d},
              leafChoice (i + 1) (wMinus L (i + 1) b) ℓ.val (x₂ ℓ)) •
              hubPartialMat T (i + 1) (flipLeaves L (i + 1) b d) (fun ℓ h => x₂ ⟨ℓ, h⟩)) =
        ∑ x₁ : ∀ ℓ : {ℓ : HubLeaf L i // ℓ ∉ flipLeaves L i a c}, Dom (.leaf i ℓ.val),
          ∑ x₂ : ∀ ℓ : {ℓ : HubLeaf L (i + 1) // ℓ ∉ flipLeaves L (i + 1) b d}, Dom (.leaf (i + 1) ℓ.val),
            ((∏ ℓ : {ℓ : HubLeaf L i // ℓ ∉ flipLeaves L i a c},
                leafChoice i (wMinus L i a) ℓ.val (x₁ ℓ)) *
             (∏ ℓ : {ℓ : HubLeaf L (i + 1) // ℓ ∉ flipLeaves L (i + 1) b d},
                leafChoice (i + 1) (wMinus L (i + 1) b) ℓ.val (x₂ ℓ))) •
              (hubPartialMat T i (flipLeaves L i a c) (fun ℓ h => x₁ ⟨ℓ, h⟩) *
                reRow (congrArg (fun j => Dom (.cyc j)) (prev3_add1 i))
                  (hubPartialMat T (i + 1) (flipLeaves L (i + 1) b d) (fun ℓ h => x₂ ⟨ℓ, h⟩))) := by
      intro T
      ext r c
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, reRow_apply, smul_eq_mul]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_mul]
        arg 2; ext x₁
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [← hContract0 i a c, ← hContract0 (i + 1) b d,
        ← hContract1 i a c, ← hContract1 (i + 1) b d,
        hExpand T₀, hExpand T₁]
    apply Finset.sum_congr rfl; intro x₁ _
    apply Finset.sum_congr rfl; intro x₂ _
    rw [hPart]
  have hAB : ∀ r ∈ L.relSet, A r.1 * B r.2.1 = A r.2.2.1 * B r.2.2.2 := by
    intro ⟨a, b, c, d⟩ hr
    have hMem : boundaryPrem L (doubleStarSites L 0 (flipLeaves L 0 a c) (flipLeaves L 1 b d)) ∈
        threeCyclePrem L := by
      unfold threeCyclePrem
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨(a, b, c, d), hr, rfl⟩))
    have h1 := hDoubleRel 0 a b c d hMem
    rw [reRow_self, reRow_self] at h1
    change A a * B b = matOf 0 (wPlus L 0 c) * matOf 1 (wPlus L 1 d) at h1
    rwa [← hCodeEq 0 c, ← hCodeEq 1 d] at h1
  have hBC : ∀ s : Sym L, B (symE L) * C s = B s * C (symE L) := by
    intro s
    by_cases hs : s = symE L
    · subst hs; rfl
    · have hMem : boundaryPrem L (doubleStarSites L 1 (flipLeaves L 1 (symE L) s)
          (flipLeaves L 2 s (symE L))) ∈ threeCyclePrem L := by
        unfold threeCyclePrem
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
      have h1 := hDoubleRel 1 (symE L) s s (symE L) hMem
      rw [reRow_self, reRow_self] at h1
      change B (symE L) * C s = matOf 1 (wPlus L 1 s) * matOf 2 (wPlus L 2 (symE L)) at h1
      rwa [← hCodeEq 1 s, ← hCodeEq 2 (symE L)] at h1
  have hCA : ∀ s : Sym L, C (symE L) * A s = C s * A (symE L) := by
    intro s
    by_cases hs : s = symE L
    · subst hs; rfl
    · have hMem : boundaryPrem L (doubleStarSites L 2 (flipLeaves L 2 (symE L) s)
          (flipLeaves L 0 s (symE L))) ∈ threeCyclePrem L := by
        unfold threeCyclePrem
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨s, hs, rfl⟩
      have h1 := hDoubleRel 2 (symE L) s s (symE L) hMem
      rw [reRow_self, reRow_self] at h1
      change C (symE L) * A s = matOf 2 (wPlus L 2 s) * matOf 0 (wPlus L 0 (symE L)) at h1
      rwa [← hCodeEq 2 s, ← hCodeEq 0 (symE L)] at h1
  -- Step 5: 3-Cycle Endomorphism Algebra Φ_s := A_s B_E C_E
  let Φ (s : Sym L) : Matrix (Dom (.cyc 2)) (Dom (.cyc 2)) K := A s * B (symE L) * C (symE L)
  have hΦ_mul : ∀ a b : Sym L, Φ a * Φ b = (A a * B b) * C (symE L) * Φ (symE L) := by
    intro a b
    calc Φ a * Φ b
        = A a * B (symE L) * (C (symE L) * A b) * B (symE L) * C (symE L) := by
            simp only [Φ, Matrix.mul_assoc]
      _ = A a * B (symE L) * (C b * A (symE L)) * B (symE L) * C (symE L) := by rw [hCA b]
      _ = A a * (B (symE L) * C b) * A (symE L) * B (symE L) * C (symE L) := by
            simp only [Matrix.mul_assoc]
      _ = A a * (B b * C (symE L)) * A (symE L) * B (symE L) * C (symE L) := by rw [hBC b]
      _ = (A a * B b) * C (symE L) * Φ (symE L) := by simp only [Φ, Matrix.mul_assoc]
  have hΦ_rel : ∀ r ∈ L.relSet, Φ r.1 * Φ r.2.1 = Φ r.2.2.1 * Φ r.2.2.2 := by
    intro r hr; rw [hΦ_mul, hΦ_mul, hAB r hr]
  -- Convert to Module.End K W where W := Dom (.cyc 2) → K
  let W := Dom (.cyc 2) → K
  let φ (s : Sym L) : Module.End K W := Matrix.toLin' (Φ s)
  let eOp : Module.End K W := φ (symE L)
  have hφ_rel : ∀ r ∈ L.relSet, φ r.1 * φ r.2.1 = φ r.2.2.1 * φ r.2.2.2 := by
    intro r hr
    exact (toLin'_mul_end (Φ r.1) (Φ r.2.1)).symm.trans
      ((congrArg Matrix.toLin' (hΦ_rel r hr)).trans (toLin'_mul_end (Φ r.2.2.1) (Φ r.2.2.2)))
  have hφ_commE : ∀ s : Sym L, eOp * φ s = φ s * eOp := by
    intro s
    by_cases hs : s = symE L
    · subst hs; rfl
    · exact hφ_rel (symE L, s, s, symE L) (mem_relSet_commE hs)
  have hφ_sq : ∀ s : Sym L, φ s * φ s = eOp * eOp := by
    intro s
    by_cases hs : s = symE L
    · subst hs; rfl
    · exact hφ_rel (s, s, symE L, symE L) (mem_relSet_sq hs)
  have hφ_commJ : ∀ s : Sym L, φ (symJ L) * φ s = φ s * φ (symJ L) := by
    intro s
    by_cases hsE : s = symE L
    · subst hsE; exact (hφ_commE (symJ L)).symm
    · by_cases hsJ : s = symJ L
      · subst hsJ; rfl
      · exact hφ_rel (symJ L, s, s, symJ L) (mem_relSet_commJ hsE hsJ)
  -- Step 6: Fitting's Lemma W = V_inv ⊕ V_0 over arbitrary field K
  let N := Module.finrank K W
  let V_inv : Submodule K W := LinearMap.range (eOp ^ N)
  let V_0 : Submodule K W := LinearMap.ker (eOp ^ N)
  have hCompl : IsCompl V_inv V_0 := fitting_isCompl eOp
  have hPres : ∀ s : Sym L,
      (∀ x ∈ V_inv, φ s x ∈ V_inv) ∧ (∀ x ∈ V_0, φ s x ∈ V_0) := fun s =>
    fitting_comm_preserves (C := eOp) (A := φ s) (hφ_commE s)
  -- Nilpotent block V_0: both eOp|_{V_0} and φ(J)|_{V_0} are nilpotent → trace 0!
  have hTr0_E : LinearMap.trace K V_0 (eOp.restrict (hPres (symE L)).2) = 0 := by
    apply trace_eq_zero_of_pow_eq_zero _ (m := N)
    apply LinearMap.ext; intro x
    apply Subtype.ext
    rw [restrict_pow_val]
    exact LinearMap.mem_ker.mp x.2
  have hTr0_J : LinearMap.trace K V_0 ((φ (symJ L)).restrict (hPres (symJ L)).2) = 0 := by
    apply trace_eq_zero_of_pow_eq_zero _ (m := 2 * N)
    apply LinearMap.ext; intro x
    apply Subtype.ext
    rw [restrict_pow_val]
    have hPow : φ (symJ L) ^ (2 * N) = eOp ^ N * eOp ^ N := by
      rw [pow_mul, sq, hφ_sq (symJ L), ← sq, ← pow_mul, two_mul, pow_add]
    rw [hPow]
    change (eOp ^ N) ((eOp ^ N) x.val) = 0
    rw [LinearMap.mem_ker.mp x.2, map_zero]
  -- Invertible block V_inv: ρ(s) = (eOp|_{V_inv})⁻¹ * φ(s)|_{V_inv} is an LCSRep!
  have hTrInv : LinearMap.trace K V_inv ((φ (symJ L)).restrict (hPres (symJ L)).1) =
      LinearMap.trace K V_inv (eOp.restrict (hPres (symE L)).1) := by
    by_cases hd0 : Module.finrank K V_inv = 0
    · have _ : Subsingleton V_inv := Module.finrank_zero_iff.mp hd0
      have hEq : (φ (symJ L)).restrict (hPres (symJ L)).1 = eOp.restrict (hPres (symE L)).1 :=
        LinearMap.ext fun _ => Subsingleton.elim _ _
      rw [hEq]
    · have hdPos : 0 < Module.finrank K V_inv := Nat.pos_of_ne_zero hd0
      let eBi := fitting_core_C_bijective eOp
      let eEquiv : V_inv ≃ₗ[K] V_inv := LinearEquiv.ofBijective (eOp.restrict (hPres (symE L)).1) eBi
      let eInv : Module.End K V_inv := eEquiv.symm.toLinearMap
      have heInv_mul : eInv * eOp.restrict (hPres (symE L)).1 = 1 := by
        apply LinearMap.ext; intro x; exact eEquiv.symm_apply_apply x
      have hmul_eInv : eOp.restrict (hPres (symE L)).1 * eInv = 1 := by
        apply LinearMap.ext; intro x; exact eEquiv.apply_symm_apply x
      have hRestCommE : ∀ s : Sym L,
          eInv * (φ s).restrict (hPres s).1 = (φ s).restrict (hPres s).1 * eInv := by
        intro s
        have hc : eOp.restrict (hPres (symE L)).1 * (φ s).restrict (hPres s).1 =
            (φ s).restrict (hPres s).1 * eOp.restrict (hPres (symE L)).1 := by
          apply LinearMap.ext; intro x; apply Subtype.ext
          exact congrFun (congrArg DFunLike.coe (hφ_commE s)) x.val
        calc eInv * (φ s).restrict (hPres s).1
            = eInv * (φ s).restrict (hPres s).1 * (eOp.restrict (hPres (symE L)).1 * eInv) := by
                rw [hmul_eInv, mul_one]
          _ = eInv * ((φ s).restrict (hPres s).1 * eOp.restrict (hPres (symE L)).1) * eInv := by
                simp only [mul_assoc]
          _ = eInv * (eOp.restrict (hPres (symE L)).1 * (φ s).restrict (hPres s).1) * eInv := by
                rw [hc]
          _ = (eInv * eOp.restrict (hPres (symE L)).1) * (φ s).restrict (hPres s).1 * eInv := by
                simp only [mul_assoc]
          _ = (φ s).restrict (hPres s).1 * eInv := by rw [heInv_mul, one_mul]
      let ρOp (s : Sym L) : Module.End K V_inv := eInv * (φ s).restrict (hPres s).1
      have hρOp_mul : ∀ a b : Sym L,
          ρOp a * ρOp b =
            (eInv * eInv) * ((φ a).restrict (hPres a).1 * (φ b).restrict (hPres b).1) := by
        intro a b
        calc ρOp a * ρOp b
            = eInv * ((φ a).restrict (hPres a).1 * eInv) * (φ b).restrict (hPres b).1 := by
                simp only [ρOp, mul_assoc]
          _ = eInv * (eInv * (φ a).restrict (hPres a).1) * (φ b).restrict (hPres b).1 := by
                rw [hRestCommE a]
          _ = (eInv * eInv) * ((φ a).restrict (hPres a).1 * (φ b).restrict (hPres b).1) := by
                simp only [mul_assoc]
      have hρOp_rel : ∀ a b c d : Sym L, φ a * φ b = φ c * φ d → ρOp a * ρOp b = ρOp c * ρOp d := by
        intro a b c d hEq
        rw [hρOp_mul, hρOp_mul]
        exact congrArg ((eInv * eInv) * ·) (by
          apply LinearMap.ext; intro x; apply Subtype.ext
          exact congrFun (congrArg DFunLike.coe hEq) x.val)
      have hρOp_E : ρOp (symE L) = 1 := heInv_mul
      have hρOp_sq : ∀ s : Sym L, ρOp s * ρOp s = 1 := by
        intro s
        rw [hρOp_rel s s (symE L) (symE L) (hφ_sq s), hρOp_E, mul_one]
      have hρOp_commJ : ∀ s : Sym L, ρOp (symJ L) * ρOp s = ρOp s * ρOp (symJ L) := fun s =>
        hρOp_rel (symJ L) s s (symJ L) (hφ_commJ s)
      let b : Module.Basis (Fin (Module.finrank K V_inv)) K V_inv := Module.finBasis K V_inv
      have hToMatMul : ∀ f g : Module.End K V_inv,
          LinearMap.toMatrix b b (f * g) = LinearMap.toMatrix b b f * LinearMap.toMatrix b b g :=
        fun f g => LinearMap.toMatrix_mul b f g
      let R : LCSRep K L ⟨Module.finrank K V_inv, hdPos⟩ :=
        { mat := fun s => LinearMap.toMatrix b b (ρOp s)
          mat_E := (congrArg (LinearMap.toMatrix b b) hρOp_E).trans (LinearMap.toMatrix_one b)
          mat_sq := fun s =>
            (hToMatMul (ρOp s) (ρOp s)).symm.trans
              ((congrArg (LinearMap.toMatrix b b) (hρOp_sq s)).trans (LinearMap.toMatrix_one b))
          mat_J_comm := fun s =>
            (hToMatMul _ _).symm.trans
              ((congrArg (LinearMap.toMatrix b b) (hρOp_commJ s)).trans (hToMatMul _ _))
          mat_constraint := fun c hc => by
            obtain ⟨h1, h2, h3, h4⟩ := mem_relSet_constraint hc
            exact
              ⟨(hToMatMul _ _).symm.trans
                 ((congrArg (LinearMap.toMatrix b b) (hρOp_rel _ _ _ _ (hφ_rel _ h1))).trans (hToMatMul _ _)),
               (hToMatMul _ _).symm.trans
                 ((congrArg (LinearMap.toMatrix b b) (hρOp_rel _ _ _ _ (hφ_rel _ h2))).trans (hToMatMul _ _)),
               (hToMatMul _ _).symm.trans
                 ((congrArg (LinearMap.toMatrix b b) (hρOp_rel _ _ _ _ (hφ_rel _ h3))).trans (hToMatMul _ _)),
               (hToMatMul _ _).symm.trans
                 ((congrArg (LinearMap.toMatrix b b) (hρOp_rel _ _ _ _ (hφ_rel _ h4))).trans (hToMatMul _ _))⟩ }
      have hMatJ : R.mat (symJ L) = 1 :=
        (slofstraFiniteDimTrivialK_iff_lcsRep K L).mp hTriv ⟨Module.finrank K V_inv, hdPos⟩ R
      have hρJ : ρOp (symJ L) = 1 := by
        apply (LinearMap.toMatrix b b).injective
        rw [LinearMap.toMatrix_one]
        exact hMatJ
      have hRestJ : (φ (symJ L)).restrict (hPres (symJ L)).1 = eOp.restrict (hPres (symE L)).1 := by
        calc (φ (symJ L)).restrict (hPres (symJ L)).1
            = (eOp.restrict (hPres (symE L)).1 * eInv) * (φ (symJ L)).restrict (hPres (symJ L)).1 := by
                rw [hmul_eInv, one_mul]
          _ = eOp.restrict (hPres (symE L)).1 * ρOp (symJ L) := by simp only [ρOp, mul_assoc]
          _ = eOp.restrict (hPres (symE L)).1 := by rw [hρJ, mul_one]
      rw [hRestJ]
  -- Combine both blocks to get Z(T_0) = tr(Φ E) = tr(Φ J) = Z(T_1)!
  have hTrEq : (Φ (symE L)).trace = (Φ (symJ L)).trace := by
    rw [matrix_trace_eq_toLin'_trace (Φ (symE L)), matrix_trace_eq_toLin'_trace (Φ (symJ L))]
    change LinearMap.trace K W eOp = LinearMap.trace K W (φ (symJ L))
    rw [trace_eq_trace_restrict_add hCompl eOp (hPres (symE L)).1 (hPres (symE L)).2,
        trace_eq_trace_restrict_add hCompl (φ (symJ L)) (hPres (symJ L)).1 (hPres (symJ L)).2,
        hTr0_E, hTr0_J, hTrInv]
  funext x
  have hx : x = emptyLegAssign := by
    funext ⟨w, hw⟩; exact False.elim (Finset.notMem_empty w hw)
  subst hx
  rw [eval_full_threeCycle T₀, eval_full_threeCycle T₁,
      hMatOf_T1 0, hMatOf_T1 1, hMatOf_T1 2]
  have hFull0 : ∀ i : Fin 3, hubFullMat T₀ i (leafVec T₀ i) = matOf i (wMinus L i (symE L)) := by
    intro i; apply congrArg (hubFullMat T₀ i); funext ℓ; simp [leafChoice]
  have hFull1 : ∀ i : Fin 3, hubFullMat T₀ i (leafVec T₁ i) = matOf i (wPlus L i (hubTopSym L i)) := by
    intro i; apply congrArg (hubFullMat T₀ i); funext ℓ; simp [leafChoice]
  rw [hFull0 0, hFull0 1, hFull0 2, hFull1 0, hFull1 1, hFull1 2,
      ← hCodeEq 0 (hubTopSym L 0), ← hCodeEq 1 (hubTopSym L 1), ← hCodeEq 2 (hubTopSym L 2)]
  simpa only [hubTopSym_zero, hubTopSym_one, hubTopSym_two, Φ, A, B, C] using hTrEq

end Soundness

/-! ==========================================================================
## Part 3 — Theorem 1.1(2): Completeness via the 6-Weight-Class Sparse Hub Table
========================================================================== -/

section Completeness

/-- Pure algebraic trace separation for any nontrivial involution `M^2 = 1, M ≠ 1` over ANY
field `K` of characteristic `0` (`ℚ, ℝ, ℂ`, …): `M.trace ≠ (d : K)`.
Uses ONLY the nonzero idempotent `P = (1/2) • (1 - M)` (`tr P = finrank (range P) > 0`),
with ZERO eigenvalues and ZERO algebraic closure! -/
theorem trace_ne_dim_of_invol_ne_one {K : Type} [Field K] [CharZero K] {d : ℕ+}
    (M : Matrix (Fin d) (Fin d) K) (hSq : M * M = 1) (hNe : M ≠ 1) :
    M.trace ≠ (d : K) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let P : Matrix (Fin d) (Fin d) K := (2 : K)⁻¹ • ((1 : Matrix (Fin d) (Fin d) K) - M)
  have hP_sq : P * P = P := by
    calc P * P
        = ((2 : K)⁻¹ * (2 : K)⁻¹) • ((1 - M) * (1 - M)) := by
            simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((2 : K)⁻¹ * (2 : K)⁻¹) • ((1 : Matrix (Fin d) (Fin d) K) - M - M + M * M) := by
            congr 1; noncomm_ring
      _ = ((2 : K)⁻¹ * (2 : K)⁻¹) • ((2 : K) • ((1 : Matrix (Fin d) (Fin d) K) - M)) := by
            rw [hSq]; congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul]; ring
      _ = ((2 : K)⁻¹ * ((2 : K)⁻¹ * (2 : K))) • ((1 : Matrix (Fin d) (Fin d) K) - M) := by
            rw [smul_smul]; congr 1; ring
      _ = P := by rw [inv_mul_cancel₀ h2, mul_one]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 : (2 : K) • P = 0 := by rw [h0, smul_zero]
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul] at h1
    exact hNe (sub_eq_zero.mp h1).symm
  let W := Fin d → K
  let pLin : Module.End K W := Matrix.toLin' P
  have hpLin_sq : pLin * pLin = pLin :=
    (toLin'_mul_end P P).symm.trans (congrArg Matrix.toLin' hP_sq)
  have hpLin_ne : pLin ≠ 0 := fun h0 => hP_ne (Matrix.toLin'.injective (h0.trans (map_zero _).symm))
  let R := LinearMap.range pLin
  let N := LinearMap.ker pLin
  have hCompl : IsCompl R N := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxR hxN
      rcases LinearMap.mem_range.mp hxR with ⟨y, rfl⟩
      have h1 : pLin (pLin y) = pLin y := congrFun (congrArg DFunLike.coe hpLin_sq) y
      rw [← h1]; exact LinearMap.mem_ker.mp hxN
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx1 : pLin x ∈ R := LinearMap.mem_range_self pLin x
      have hx2 : x - pLin x ∈ N := by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : pLin (pLin x) = pLin x := congrFun (congrArg DFunLike.coe hpLin_sq) x
        rw [h1, sub_self]
      have hsum : pLin x + (x - pLin x) = x := add_sub_cancel _ _
      rw [← hsum]; exact Submodule.add_mem_sup hx1 hx2
  have hPresR : ∀ x ∈ R, pLin x ∈ R := fun x _ => LinearMap.mem_range_self pLin x
  have hPresN : ∀ x ∈ N, pLin x ∈ N := fun x hx => by
    rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem N
  have hRestR : pLin.restrict hPresR = 1 := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    rcases LinearMap.mem_range.mp hx with ⟨y, rfl⟩
    exact congrFun (congrArg DFunLike.coe hpLin_sq) y
  have hRestN : pLin.restrict hPresN = 0 := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    exact LinearMap.mem_ker.mp hx
  have hTrP : P.trace = (Module.finrank K R : K) := by
    rw [matrix_trace_eq_toLin'_trace P]
    change LinearMap.trace K W pLin = (Module.finrank K R : K)
    rw [trace_eq_trace_restrict_add hCompl pLin hPresR hPresN,
        hRestR, hRestN, map_zero, add_zero, LinearMap.trace_one]
  have hEx : ∃ x : W, pLin x ≠ 0 := by
    by_contra hno; push Not at hno; exact hpLin_ne (LinearMap.ext hno)
  rcases hEx with ⟨x₀, hx₀⟩
  have hNontriv : Nontrivial R :=
    ⟨⟨⟨pLin x₀, LinearMap.mem_range_self pLin x₀⟩, 0, fun h => hx₀ (congrArg Subtype.val h)⟩⟩
  have hRankPos : 0 < Module.finrank K R := Module.finrank_pos
  have hTrP_ne : P.trace ≠ 0 := by
    rw [hTrP]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hRankPos)
  intro hEq
  apply hTrP_ne
  have hTr1 : (1 : Matrix (Fin d) (Fin d) K).trace = (d : K) := by
    simp [Matrix.trace]
  simp only [P, Matrix.trace_smul, Matrix.trace_sub, hTr1, hEq, sub_self, smul_zero]

/-! ### The 6-Weight-Class Sparse Hub Lookup Table `sixWeightHub` -/

/-- The 6-weight-class sparse hub table `H_i : Finset (HubLeaf L i) → Matrix (Fin d) (Fin d) K`
from §1.3 Part 2 of `21a-undecidability-lcs-semigroup.md`. Because `m = 2*(n-1) ≥ 6`, the six
cardinalities `0 < 1 < 2 < m-2 < m-1 < m` are strictly pairwise distinct with ZERO collisions! -/
noncomputable def sixWeightHub {K : Type} [Field K] {L : BinaryLCS} {d : ℕ+}
    (R : LCSRep K L d) (i : Fin 3) (w : Finset (HubLeaf L i)) :
    Matrix (Fin d) (Fin d) K :=
  let M := R.mat
  let topMat := M (hubTopSym L i)
  if w = ∅ then 1
  else if h1 : ∃ a ha, w = {HubLeaf.left a ha} then M h1.choose
  else if h2 : ∃ c hc, w = {HubLeaf.right c hc} then topMat * M h2.choose
  else if h3 : ∃ a ha c hc, w = {HubLeaf.left a ha, HubLeaf.right c hc} then
    topMat * M h3.choose_spec.choose_spec.choose * M h3.choose
  else if h4 : ∃ a ha c hc, w = Finset.univ \ {HubLeaf.left a ha, HubLeaf.right c hc} then
    M h4.choose * M h4.choose_spec.choose_spec.choose
  else if h5 : ∃ c hc, w = Finset.univ \ {HubLeaf.right c hc} then M h5.choose
  else if h6 : ∃ a ha, w = Finset.univ \ {HubLeaf.left a ha} then topMat * M h6.choose
  else if w = Finset.univ then topMat
  else 0

section SixWeightHelpers

private lemma card_sdiff_pair {L : BinaryLCS} (i : Fin 3) (a : Sym L) (ha : a ≠ symE L)
    (c : Sym L) (hc : c ≠ hubTopSym L i) :
    (Finset.univ \ ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i))).card =
      Fintype.card (HubLeaf L i) - 2 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_pair (by intro h; exact nomatch h)]

private lemma card_sdiff_single {L : BinaryLCS} (i : Fin 3) (x : HubLeaf L i) :
    (Finset.univ \ ({x} : Finset (HubLeaf L i))).card = Fintype.card (HubLeaf L i) - 1 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]

private lemma card_ne_of_six {α : Type} {w₁ w₂ : Finset α} (h : w₁.card ≠ w₂.card) : w₁ ≠ w₂ :=
  fun heq => h (congrArg Finset.card heq)

private lemma left_ne_right_pair_inj {L : BinaryLCS} {i : Fin 3}
    {a a' : Sym L} {ha : a ≠ symE L} {ha' : a' ≠ symE L}
    {c c' : Sym L} {hc : c ≠ hubTopSym L i} {hc' : c' ≠ hubTopSym L i}
    (h : ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) =
         {HubLeaf.left a' ha', HubLeaf.right c' hc'}) :
    a = a' ∧ c = c' := by
  constructor
  · have hmem : HubLeaf.left a ha ∈ ({HubLeaf.left a' ha', HubLeaf.right c' hc'} : Finset (HubLeaf L i)) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact HubLeaf.left.inj h1
    · exact nomatch h2
  · have hmem : HubLeaf.right c hc ∈ ({HubLeaf.left a' ha', HubLeaf.right c' hc'} : Finset (HubLeaf L i)) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact nomatch h1
    · exact HubLeaf.right.inj h2

private lemma sdiff_univ_inj {α : Type} [Fintype α] [DecidableEq α] {s t : Finset α}
    (h : (Finset.univ : Finset α) \ s = Finset.univ \ t) : s = t := by
  rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ s),
      ← Finset.sdiff_sdiff_eq_self (Finset.subset_univ t), h]

end SixWeightHelpers

section SixWeightEvaluations

variable {K : Type} [Field K] {L : BinaryLCS} {d : ℕ+} (R : LCSRep K L d) (i : Fin 3)

lemma sixWeightHub_empty : sixWeightHub R i ∅ = 1 := by
  simp [sixWeightHub]

lemma sixWeightHub_oneLeft (a : Sym L) (ha : a ≠ symE L) :
    sixWeightHub R i {HubLeaf.left a ha} = R.mat a := by
  unfold sixWeightHub
  have h0 : ({HubLeaf.left a ha} : Finset (HubLeaf L i)) ≠ ∅ := Finset.singleton_ne_empty _
  have h1 : ∃ a' ha', ({HubLeaf.left a ha} : Finset (HubLeaf L i)) = {HubLeaf.left a' ha'} :=
    ⟨a, ha, rfl⟩
  simp only [h0, h1, ↓reduceIte, ↓reduceDIte]
  have hSpec := h1.choose_spec.choose_spec
  exact congrArg R.mat (HubLeaf.left.inj (Finset.singleton_injective hSpec)).symm

lemma sixWeightHub_oneRight (c : Sym L) (hc : c ≠ hubTopSym L i) :
    sixWeightHub R i {HubLeaf.right c hc} = R.mat (hubTopSym L i) * R.mat c := by
  unfold sixWeightHub
  have h0 : ({HubLeaf.right c hc} : Finset (HubLeaf L i)) ≠ ∅ := Finset.singleton_ne_empty _
  have h1 : ¬ ∃ a ha, ({HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.left a ha} := by
    rintro ⟨a, ha, h⟩; exact nomatch (Finset.singleton_injective h)
  have h2 : ∃ c' hc', ({HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.right c' hc'} :=
    ⟨c, hc, rfl⟩
  simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
  have hSpec := h2.choose_spec.choose_spec
  exact congrArg (fun x => R.mat (hubTopSym L i) * R.mat x)
    (HubLeaf.right.inj (Finset.singleton_injective hSpec)).symm

lemma sixWeightHub_twoLR (a : Sym L) (ha : a ≠ symE L) (c : Sym L) (hc : c ≠ hubTopSym L i) :
    sixWeightHub R i {HubLeaf.left a ha, HubLeaf.right c hc} =
      R.mat (hubTopSym L i) * R.mat c * R.mat a := by
  unfold sixWeightHub
  have hCard : ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)).card = 2 :=
    Finset.card_pair (by intro h; exact nomatch h)
  have h0 : ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) ≠ ∅ :=
    card_ne_of_six (by rw [hCard, Finset.card_empty]; omega)
  have h1 : ¬ ∃ a' ha', ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.left a' ha'} := by
    rintro ⟨a', ha', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h2 : ¬ ∃ c' hc', ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.right c' hc'} := by
    rintro ⟨c', hc', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h3 : ∃ a' ha' c' hc', ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) =
      {HubLeaf.left a' ha', HubLeaf.right c' hc'} := ⟨a, ha, c, hc, rfl⟩
  simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
  have hSpec := h3.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨haEq, hcEq⟩ := left_ne_right_pair_inj hSpec
  exact congrArg₂ (fun x y => R.mat (hubTopSym L i) * R.mat y * R.mat x) haEq.symm hcEq.symm

lemma sixWeightHub_complTwoLR (a : Sym L) (ha : a ≠ symE L) (c : Sym L) (hc : c ≠ hubTopSym L i) :
    sixWeightHub R i (Finset.univ \ {HubLeaf.left a ha, HubLeaf.right c hc}) =
      R.mat a * R.mat c := by
  unfold sixWeightHub
  have h6 := six_le_card_hubLeaf L i
  have hCard := card_sdiff_pair (L := L) i a ha c hc
  have h0 : Finset.univ \ ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) ≠ ∅ :=
    card_ne_of_six (by rw [hCard, Finset.card_empty]; omega)
  have h1 : ¬ ∃ a' ha', Finset.univ \ ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.left a' ha'} := by
    rintro ⟨a', ha', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h2 : ¬ ∃ c' hc', Finset.univ \ ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.right c' hc'} := by
    rintro ⟨c', hc', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h3 : ¬ ∃ a' ha' c' hc', Finset.univ \ ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.left a' ha', HubLeaf.right c' hc'} := by
    rintro ⟨a', ha', c', hc', h⟩; have := congrArg Finset.card h
    rw [hCard, Finset.card_pair (by intro h; exact nomatch h)] at this; omega
  have h4 : ∃ a' ha' c' hc', Finset.univ \ ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) =
      Finset.univ \ {HubLeaf.left a' ha', HubLeaf.right c' hc'} := ⟨a, ha, c, hc, rfl⟩
  simp only [h0, h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
  have hSpec := h4.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨haEq, hcEq⟩ := left_ne_right_pair_inj (sdiff_univ_inj hSpec)
  exact congrArg₂ (fun x y => R.mat x * R.mat y) haEq.symm hcEq.symm

lemma sixWeightHub_complRight (c : Sym L) (hc : c ≠ hubTopSym L i) :
    sixWeightHub R i (Finset.univ \ {HubLeaf.right c hc}) = R.mat c := by
  unfold sixWeightHub
  have h6 := six_le_card_hubLeaf L i
  have hCard := card_sdiff_single (L := L) i (HubLeaf.right c hc)
  have h0 : Finset.univ \ ({HubLeaf.right c hc} : Finset (HubLeaf L i)) ≠ ∅ :=
    card_ne_of_six (by rw [hCard, Finset.card_empty]; omega)
  have h1 : ¬ ∃ a' ha', Finset.univ \ ({HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.left a' ha'} := by
    rintro ⟨a', ha', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h2 : ¬ ∃ c' hc', Finset.univ \ ({HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.right c' hc'} := by
    rintro ⟨c', hc', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h3 : ¬ ∃ a' ha' c' hc', Finset.univ \ ({HubLeaf.right c hc} : Finset (HubLeaf L i)) = {HubLeaf.left a' ha', HubLeaf.right c' hc'} := by
    rintro ⟨a', ha', c', hc', h⟩; have := congrArg Finset.card h
    rw [hCard, Finset.card_pair (by intro h; exact nomatch h)] at this; omega
  have h4 : ¬ ∃ a' ha' c' hc', Finset.univ \ ({HubLeaf.right c hc} : Finset (HubLeaf L i)) = Finset.univ \ {HubLeaf.left a' ha', HubLeaf.right c' hc'} := by
    rintro ⟨a', ha', c', hc', h⟩; have := congrArg Finset.card h
    rw [hCard, card_sdiff_pair (L := L) i a' ha' c' hc'] at this; omega
  have h5 : ∃ c' hc', Finset.univ \ ({HubLeaf.right c hc} : Finset (HubLeaf L i)) =
      Finset.univ \ {HubLeaf.right c' hc'} := ⟨c, hc, rfl⟩
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, ↓reduceDIte]
  have hSpec := h5.choose_spec.choose_spec
  exact congrArg R.mat (HubLeaf.right.inj (Finset.singleton_injective (sdiff_univ_inj hSpec))).symm

lemma sixWeightHub_complLeft (a : Sym L) (ha : a ≠ symE L) :
    sixWeightHub R i (Finset.univ \ {HubLeaf.left a ha}) = R.mat (hubTopSym L i) * R.mat a := by
  unfold sixWeightHub
  have h6 := six_le_card_hubLeaf L i
  have hCard := card_sdiff_single (L := L) i (HubLeaf.left a ha)
  have h0 : Finset.univ \ ({HubLeaf.left a ha} : Finset (HubLeaf L i)) ≠ ∅ :=
    card_ne_of_six (by rw [hCard, Finset.card_empty]; omega)
  have h1 : ¬ ∃ a' ha', Finset.univ \ ({HubLeaf.left a ha} : Finset (HubLeaf L i)) = {HubLeaf.left a' ha'} := by
    rintro ⟨a', ha', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h2 : ¬ ∃ c' hc', Finset.univ \ ({HubLeaf.left a ha} : Finset (HubLeaf L i)) = {HubLeaf.right c' hc'} := by
    rintro ⟨c', hc', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h3 : ¬ ∃ a' ha' c' hc', Finset.univ \ ({HubLeaf.left a ha} : Finset (HubLeaf L i)) = {HubLeaf.left a' ha', HubLeaf.right c' hc'} := by
    rintro ⟨a', ha', c', hc', h⟩; have := congrArg Finset.card h
    rw [hCard, Finset.card_pair (by intro h; exact nomatch h)] at this; omega
  have h4 : ¬ ∃ a' ha' c' hc', Finset.univ \ ({HubLeaf.left a ha} : Finset (HubLeaf L i)) = Finset.univ \ {HubLeaf.left a' ha', HubLeaf.right c' hc'} := by
    rintro ⟨a', ha', c', hc', h⟩; have := congrArg Finset.card h
    rw [hCard, card_sdiff_pair (L := L) i a' ha' c' hc'] at this; omega
  have h5 : ¬ ∃ c' hc', Finset.univ \ ({HubLeaf.left a ha} : Finset (HubLeaf L i)) = Finset.univ \ {HubLeaf.right c' hc'} := by
    rintro ⟨c', hc', h⟩; exact nomatch (Finset.singleton_injective (sdiff_univ_inj h))
  have h6' : ∃ a' ha', Finset.univ \ ({HubLeaf.left a ha} : Finset (HubLeaf L i)) =
      Finset.univ \ {HubLeaf.left a' ha'} := ⟨a, ha, rfl⟩
  simp only [h0, h1, h2, h3, h4, h5, h6', ↓reduceIte, ↓reduceDIte]
  have hSpec := h6'.choose_spec.choose_spec
  exact congrArg (fun x => R.mat (hubTopSym L i) * R.mat x)
    (HubLeaf.left.inj (Finset.singleton_injective (sdiff_univ_inj hSpec))).symm

lemma sixWeightHub_univ : sixWeightHub R i Finset.univ = R.mat (hubTopSym L i) := by
  unfold sixWeightHub
  have h6 := six_le_card_hubLeaf L i
  have hCard : (Finset.univ : Finset (HubLeaf L i)).card = Fintype.card (HubLeaf L i) := Finset.card_univ
  have h0 : (Finset.univ : Finset (HubLeaf L i)) ≠ ∅ :=
    card_ne_of_six (by rw [hCard, Finset.card_empty]; omega)
  have h1 : ¬ ∃ a' ha', (Finset.univ : Finset (HubLeaf L i)) = {HubLeaf.left a' ha'} := by
    rintro ⟨a', ha', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h2 : ¬ ∃ c' hc', (Finset.univ : Finset (HubLeaf L i)) = {HubLeaf.right c' hc'} := by
    rintro ⟨c', hc', h⟩; have := congrArg Finset.card h; rw [hCard, Finset.card_singleton] at this; omega
  have h3 : ¬ ∃ a' ha' c' hc', (Finset.univ : Finset (HubLeaf L i)) = {HubLeaf.left a' ha', HubLeaf.right c' hc'} := by
    rintro ⟨a', ha', c', hc', h⟩; have := congrArg Finset.card h
    rw [hCard, Finset.card_pair (by intro h; exact nomatch h)] at this; omega
  have h4 : ¬ ∃ a' ha' c' hc', (Finset.univ : Finset (HubLeaf L i)) = Finset.univ \ {HubLeaf.left a' ha', HubLeaf.right c' hc'} := by
    rintro ⟨a', ha', c', hc', h⟩; have := congrArg Finset.card h
    rw [hCard, card_sdiff_pair (L := L) i a' ha' c' hc'] at this; omega
  have h5 : ¬ ∃ c' hc', (Finset.univ : Finset (HubLeaf L i)) = Finset.univ \ {HubLeaf.right c' hc'} := by
    rintro ⟨c', hc', h⟩; have := congrArg Finset.card h
    rw [hCard, card_sdiff_single (L := L) i (HubLeaf.right c' hc')] at this; omega
  have h6' : ¬ ∃ a' ha', (Finset.univ : Finset (HubLeaf L i)) = Finset.univ \ {HubLeaf.left a' ha'} := by
    rintro ⟨a', ha', h⟩; have := congrArg Finset.card h
    rw [hCard, card_sdiff_single (L := L) i (HubLeaf.left a' ha')] at this; omega
  simp only [h0, h1, h2, h3, h4, h5, h6', ↓reduceIte, ↓reduceDIte]

/-- **Key Right/Left Multiplication Invariant (`sixWeightHub_flip_mul`):**
For EVERY commuting pair `(a, c)` (`M a * M c = M c * M a`) and EVERY open-leaf assignment
`u ⊆ univ \ flipLeaves L i a c`, setting `g := M c * M a`:
`H_i(u) = H_i(u ∪ flipLeaves L i a c) * g` AND `H_i(u) = g * H_i(u ∪ flipLeaves L i a c)`. -/
theorem sixWeightHub_flip_mul {a c : Sym L} (hcomm : R.mat a * R.mat c = R.mat c * R.mat a)
    {u : Finset (HubLeaf L i)} (hu : Disjoint u (flipLeaves L i a c)) :
    sixWeightHub R i u = sixWeightHub R i (u ∪ flipLeaves L i a c) * (R.mat c * R.mat a) ∧
    sixWeightHub R i u = (R.mat c * R.mat a) * sixWeightHub R i (u ∪ flipLeaves L i a c) := by
  have hTopComm : ∀ s : Sym L, R.mat (hubTopSym L i) * R.mat s = R.mat s * R.mat (hubTopSym L i) := by
    intro s; unfold hubTopSym; split_ifs
    · exact R.mat_J_comm s
    · simp [R.mat_E]
  have hTopSq : R.mat (hubTopSym L i) * R.mat (hubTopSym L i) = 1 := R.mat_sq _
  by_cases ha : a = symE L
  · subst ha
    by_cases hc : c = hubTopSym L i
    · subst hc
      have hF : flipLeaves L i (symE L) (hubTopSym L i) = Finset.univ := by
        simp [flipLeaves]
      rw [hF] at hu ⊢
      have hu0 : u = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hu |> fun h => by simpa using h
      subst hu0
      rw [Finset.empty_union, sixWeightHub_empty, sixWeightHub_univ, R.mat_E, Matrix.mul_one, hTopSq]
      exact ⟨rfl, rfl⟩
    · have hF : flipLeaves L i (symE L) c = Finset.univ \ {HubLeaf.right c hc} := by
        ext ℓ; simp [flipLeaves, wPlus, hc]
      rw [hF] at hu ⊢
      have huSub : u ⊆ {HubLeaf.right c hc} := by
        intro ℓ hℓ; by_contra hNot
        exact Finset.disjoint_left.mp hu hℓ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩)
      rcases Finset.subset_singleton_iff.mp huSub with rfl | rfl
      · rw [Finset.empty_union, sixWeightHub_empty, sixWeightHub_complRight, R.mat_E,
            Matrix.mul_one, R.mat_sq c]
        exact ⟨rfl, rfl⟩
      · have hU : ({HubLeaf.right c hc} : Finset (HubLeaf L i)) ∪
            (Finset.univ \ {HubLeaf.right c hc}) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [hU, sixWeightHub_oneRight, sixWeightHub_univ, R.mat_E, Matrix.mul_one]
        exact ⟨rfl, hTopComm c⟩
  · by_cases hc : c = hubTopSym L i
    · subst hc
      have hF : flipLeaves L i a (hubTopSym L i) = Finset.univ \ {HubLeaf.left a ha} := by
        ext ℓ; simp [flipLeaves, wMinus, ha]
      rw [hF] at hu ⊢
      have huSub : u ⊆ {HubLeaf.left a ha} := by
        intro ℓ hℓ; by_contra hNot
        exact Finset.disjoint_left.mp hu hℓ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩)
      rcases Finset.subset_singleton_iff.mp huSub with rfl | rfl
      · rw [Finset.empty_union, sixWeightHub_empty, sixWeightHub_complLeft]
        have hSq : (R.mat (hubTopSym L i) * R.mat a) * (R.mat (hubTopSym L i) * R.mat a) = 1 := by
          calc (R.mat (hubTopSym L i) * R.mat a) * (R.mat (hubTopSym L i) * R.mat a)
              = (R.mat (hubTopSym L i) * R.mat (hubTopSym L i)) * (R.mat a * R.mat a) := by
                  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.mat a), ← hTopComm a]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hTopSq, R.mat_sq a, Matrix.mul_one]
        exact ⟨hSq.symm, hSq.symm⟩
      · have hU : ({HubLeaf.left a ha} : Finset (HubLeaf L i)) ∪
            (Finset.univ \ {HubLeaf.left a ha}) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [hU, sixWeightHub_oneLeft, sixWeightHub_univ]
        constructor
        · rw [← Matrix.mul_assoc, hTopSq, Matrix.one_mul]
        · rw [Matrix.mul_assoc, ← hTopComm a, ← Matrix.mul_assoc, hTopSq, Matrix.one_mul]
    · have hF : flipLeaves L i a c = Finset.univ \ {HubLeaf.left a ha, HubLeaf.right c hc} := by
        ext ℓ
        simp only [flipLeaves, wPlus, wMinus, ha, hc, ↓reduceDIte, Finset.mem_sdiff,
          Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_singleton,
          Finset.mem_insert, not_or]
        exact and_comm
      rw [hF] at hu ⊢
      have huSub : u ⊆ {HubLeaf.left a ha, HubLeaf.right c hc} := by
        intro ℓ hℓ; by_contra hNot
        exact Finset.disjoint_left.mp hu hℓ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩)
      by_cases hL : HubLeaf.left a ha ∈ u <;> by_cases hR : HubLeaf.right c hc ∈ u
      · have huEq : u = {HubLeaf.left a ha, HubLeaf.right c hc} := by
          ext ℓ; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by simpa using huSub h, by rintro (rfl | rfl); exact hL; exact hR⟩
        subst huEq
        have hU : ({HubLeaf.left a ha, HubLeaf.right c hc} : Finset (HubLeaf L i)) ∪
            (Finset.univ \ {HubLeaf.left a ha, HubLeaf.right c hc}) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [hU, sixWeightHub_twoLR, sixWeightHub_univ]
        constructor
        · rw [Matrix.mul_assoc]
        · calc R.mat (hubTopSym L i) * R.mat c * R.mat a
              = R.mat c * R.mat (hubTopSym L i) * R.mat a := by rw [hTopComm c]
            _ = R.mat c * (R.mat (hubTopSym L i) * R.mat a) := by rw [Matrix.mul_assoc]
            _ = R.mat c * (R.mat a * R.mat (hubTopSym L i)) := by rw [hTopComm a]
            _ = R.mat c * R.mat a * R.mat (hubTopSym L i) := by rw [← Matrix.mul_assoc]
      · have huEq : u = {HubLeaf.left a ha} := by
          ext ℓ; simp only [Finset.mem_singleton]
          refine ⟨fun h => ?_, fun h => h ▸ hL⟩
          have hm := huSub h; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_right (fun heq => hR (heq ▸ h))
        subst huEq
        have hU : ({HubLeaf.left a ha} : Finset (HubLeaf L i)) ∪
            (Finset.univ \ {HubLeaf.left a ha, HubLeaf.right c hc}) =
            Finset.univ \ {HubLeaf.right c hc} := by
          ext ℓ; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert, not_or]
          constructor
          · rintro (rfl | ⟨_, hne⟩); exact (by intro h; exact nomatch h); exact hne
          · intro hne; by_cases h1 : ℓ = HubLeaf.left a ha; exact Or.inl h1; exact Or.inr ⟨h1, hne⟩
        rw [hU, sixWeightHub_oneLeft, sixWeightHub_complRight]
        constructor
        · rw [← Matrix.mul_assoc, R.mat_sq c, Matrix.one_mul]
        · rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, R.mat_sq c, Matrix.one_mul]
      · have huEq : u = {HubLeaf.right c hc} := by
          ext ℓ; simp only [Finset.mem_singleton]
          refine ⟨fun h => ?_, fun h => h ▸ hR⟩
          have hm := huSub h; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left (fun heq => hL (heq ▸ h))
        subst huEq
        have hU : ({HubLeaf.right c hc} : Finset (HubLeaf L i)) ∪
            (Finset.univ \ {HubLeaf.left a ha, HubLeaf.right c hc}) =
            Finset.univ \ {HubLeaf.left a ha} := by
          ext ℓ; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert, not_or]
          constructor
          · rintro (rfl | ⟨hne, _⟩); exact (by intro h; exact nomatch h); exact hne
          · intro hne; by_cases h1 : ℓ = HubLeaf.right c hc; exact Or.inl h1; exact Or.inr ⟨hne, h1⟩
        rw [hU, sixWeightHub_oneRight, sixWeightHub_complLeft]
        constructor
        · rw [← hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc (R.mat a), R.mat_sq a, Matrix.one_mul]
        · calc R.mat (hubTopSym L i) * R.mat c
              = R.mat c * R.mat (hubTopSym L i) := hTopComm c
            _ = R.mat c * (R.mat a * R.mat a) * R.mat (hubTopSym L i) := by rw [R.mat_sq a, Matrix.mul_one]
            _ = R.mat c * R.mat a * (R.mat a * R.mat (hubTopSym L i)) := by simp only [Matrix.mul_assoc]
            _ = R.mat c * R.mat a * (R.mat (hubTopSym L i) * R.mat a) := by rw [← hTopComm a]
      · have huEq : u = ∅ := by
          ext ℓ; simp only [Finset.notMem_empty, iff_false]
          intro h; have hm := huSub h; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl; exact hL h; exact hR h
        subst huEq
        rw [Finset.empty_union, sixWeightHub_empty, sixWeightHub_complTwoLR]
        have hSq1 : R.mat a * R.mat c * (R.mat c * R.mat a) = 1 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.mat c), R.mat_sq c, Matrix.one_mul, R.mat_sq a]
        have hSq2 : R.mat c * R.mat a * (R.mat a * R.mat c) = 1 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.mat a), R.mat_sq a, Matrix.one_mul, R.mat_sq c]
        exact ⟨hSq1.symm, hSq2.symm⟩

end SixWeightEvaluations

/-- **Theorem 1.1(2) (`threeCycle_completeness`):**
Over **EVERY characteristic-0 field `[Field K] [CharZero K]`** (including `ℚ, ℝ, ℂ`), if `Γ(L)`
admits a finite-dimensional `K`-linear representation with `ρ(J) ≠ 1`, then `(threeCycleInc L,
threeCyclePrem L)` admits an exact separating twin over `K` with cycle dimensions `(d, d, d)` and
Boolean leaf dimensions `2`. -/
theorem threeCycle_completeness {K : Type} [Field K] [CharZero K] (L : BinaryLCS)
    (hNonTriv : ¬ SlofstraFiniteDimTrivialK K L) :
    ¬ HyperTNEntailsK K (threeCycleInc L) (threeCyclePrem L) := by
  rw [slofstraFiniteDimTrivialK_iff_lcsRep] at hNonTriv
  push Not at hNonTriv
  rcases hNonTriv with ⟨d, R, hJ⟩
  -- Bond dimensions: `Fin d` on all 3 cycle edges, `Bool` on all leaf edges!
  let Dom : ThreeCycleWire L → Type
    | .cyc _ => Fin d
    | .leaf _ _ => Bool
  let _ : ∀ w, Fintype (Dom w) := fun w => by cases w <;> infer_instance
  let _ : ∀ w, DecidableEq (Dom w) := fun w => by cases w <;> infer_instance
  -- Build twin tensor networks T₀ (world false) and T₁ (world true) with shared hubs H_i
  let mkT (world : Bool) : ∀ e : ThreeCycleSite L, HNTensorK K Dom (threeCycleInc L e)
    | .hub i => fun y =>
        let r : Fin d := y ⟨.cyc (prev3 i), cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inl rfl)⟩
        let c : Fin d := y ⟨.cyc i, cyc_mem_threeCycleInc_hub_prev3.mpr (Or.inr rfl)⟩
        let wMask : Finset (HubLeaf L i) := Finset.univ.filter fun ℓ =>
          (y ⟨.leaf i ℓ, leaf_mem_threeCycleInc_hub.mpr rfl⟩ : Bool) = true
        sixWeightHub R i wMask r c
    | .leaf i ℓ => fun y =>
        if (y ⟨.leaf i ℓ, mem_threeCycleInc_leaf.mpr rfl⟩ : Bool) = world then 1 else 0
  let T₀ := mkT false
  let T₁ := mkT true
  have hHubVal : ∀ (world : Bool) (i : Fin 3) (r c : Fin d) (f : HubLeaf L i → Bool),
      hubVal (mkT world) i r c f =
        sixWeightHub R i (Finset.univ.filter fun ℓ => f ℓ = true) r c := by
    intro world i r c f
    unfold hubVal mkT
    simp only [mkHubAssign, ↓reduceDIte, self_ne_prev3 i, castLeafDom_rfl]
    rfl
  have hLeafVec : ∀ (world : Bool) (i : Fin 3) (ℓ : HubLeaf L i) (b : Bool),
      leafVec (mkT world) i ℓ b = if b = world then 1 else 0 := by
    intro world i ℓ b; rfl
  -- Collapse `hubPartialMat` on Boolean basis leaves to direct `sixWeightHub` lookup!
  have hPartial0 : ∀ (i : Fin 3) (F : Finset (HubLeaf L i))
      (x_out : ∀ ℓ : HubLeaf L i, ℓ ∉ F → Bool),
      hubPartialMat T₀ i F x_out =
        sixWeightHub R i (Finset.univ.filter fun ℓ => ∃ h : ℓ ∉ F, x_out ℓ h = true) := by
    intro i F x_out
    ext r c
    simp only [hubPartialMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hProd1 : (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, leafVec T₀ i ℓ.val false) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [T₀, hLeafVec]
      rw [hProd1, mul_one, hHubVal false i r c]
      congr 2; ext ℓ
      by_cases h : ℓ ∈ F <;> simp [h]
    · intro x_in _ hne
      rcases Function.ne_iff.mp hne with ⟨ℓ₀, hℓ₀⟩
      have hProd0 : (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, leafVec T₀ i ℓ.val (x_in ℓ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [T₀, hLeafVec, hℓ₀])
      rw [hProd0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPartial1 : ∀ (i : Fin 3) (F : Finset (HubLeaf L i))
      (x_out : ∀ ℓ : HubLeaf L i, ℓ ∉ F → Bool),
      hubPartialMat T₁ i F x_out =
        sixWeightHub R i ((Finset.univ.filter fun ℓ => ∃ h : ℓ ∉ F, x_out ℓ h = true) ∪ F) := by
    intro i F x_out
    ext r c
    simp only [hubPartialMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun _ => true)]
    · have hProd1 : (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, leafVec T₁ i ℓ.val true) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [T₁, hLeafVec]
      rw [hProd1, mul_one, hHubVal true i r c]
      congr 2; ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h : ℓ ∈ F <;> simp [h]
    · intro x_in _ hne
      rcases Function.ne_iff.mp hne with ⟨ℓ₀, hℓ₀⟩
      have hProd0 : (∏ ℓ : {ℓ : HubLeaf L i // ℓ ∈ F}, leafVec T₁ i ℓ.val (x_in ℓ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [T₁, hLeafVec, hℓ₀])
      rw [hProd0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hDisjOut : ∀ (i : Fin 3) (F : Finset (HubLeaf L i))
      (x_out : ∀ ℓ : HubLeaf L i, ℓ ∉ F → Bool),
      Disjoint (Finset.univ.filter fun ℓ => ∃ h : ℓ ∉ F, x_out ℓ h = true) F := by
    intro i F x_out
    rw [Finset.disjoint_left]; intro ℓ hℓ
    exact (Finset.mem_filter.mp hℓ).2.1
  -- Verify ALL premises of `threeCyclePrem L`!
  have hAllPrem : ∀ p ∈ threeCyclePrem L,
      evalSubTNK (threeCycleInc L) T₀ p.1 p.2 = evalSubTNK (threeCycleInc L) T₁ p.1 p.2 := by
    have hDoubleMatch : ∀ (i : Fin 3) (a b c d' : Sym L),
        R.mat a * R.mat b = R.mat c * R.mat d' →
        R.mat a * R.mat c = R.mat c * R.mat a →
        R.mat b * R.mat d' = R.mat d' * R.mat b →
        evalSubTNK (threeCycleInc L) T₀
          (doubleStarSites L i (flipLeaves L i a c) (flipLeaves L (i + 1) b d'))
          (boundaryLegs (threeCycleInc L)
            (doubleStarSites L i (flipLeaves L i a c) (flipLeaves L (i + 1) b d'))) =
        evalSubTNK (threeCycleInc L) T₁
          (doubleStarSites L i (flipLeaves L i a c) (flipLeaves L (i + 1) b d'))
          (boundaryLegs (threeCycleInc L)
            (doubleStarSites L i (flipLeaves L i a c) (flipLeaves L (i + 1) b d'))) := by
      intro i a b c d' hRel hAC hBD
      rw [eval_doubleStarSites_iff]
      intro x₁ x₂
      rw [reRow_self, reRow_self, hPartial0, hPartial0, hPartial1, hPartial1]
      have hL := (sixWeightHub_flip_mul R i hAC (hDisjOut i (flipLeaves L i a c) x₁)).1
      have hR := (sixWeightHub_flip_mul R (i + 1) hBD (hDisjOut (i + 1) (flipLeaves L (i + 1) b d') x₂)).2
      have hGeq : R.mat c * R.mat a = R.mat d' * R.mat b := by
        calc R.mat c * R.mat a
            = R.mat c * R.mat a * (R.mat b * R.mat b) := by rw [R.mat_sq b, Matrix.mul_one]
          _ = R.mat c * (R.mat a * R.mat b) * R.mat b := by simp only [Matrix.mul_assoc]
          _ = R.mat c * (R.mat c * R.mat d') * R.mat b := by rw [hRel]
          _ = (R.mat c * R.mat c) * R.mat d' * R.mat b := by simp only [Matrix.mul_assoc]
          _ = R.mat d' * R.mat b := by rw [R.mat_sq c, Matrix.one_mul]
      have hGsq : (R.mat c * R.mat a) * (R.mat d' * R.mat b) = 1 := by
        rw [← hGeq, Matrix.mul_assoc, ← Matrix.mul_assoc (R.mat a), hAC,
            Matrix.mul_assoc, R.mat_sq a, Matrix.mul_one, R.mat_sq c]
      rw [hL, hR, Matrix.mul_assoc, ← Matrix.mul_assoc (R.mat c * R.mat a), hGsq, Matrix.one_mul]
    intro p hp
    unfold threeCyclePrem at hp
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and] at hp
    rcases hp with ((((⟨i, rfl⟩ | ⟨⟨i, s⟩, rfl⟩) | ⟨⟨a, b, c, d'⟩, hr, rfl⟩) | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩)
    · dsimp only [boundaryPrem]
      rw [eval_hubSingleton_iff]
      funext r c f; rw [hHubVal false, hHubVal true]
    · dsimp only [boundaryPrem]
      rw [eval_starSites_iff]; intro x_out
      rw [hPartial0, hPartial1]
      have hM := (sixWeightHub_flip_mul R i rfl (hDisjOut i (flipLeaves L i s s) x_out)).1
      simpa only [R.mat_sq s, Matrix.mul_one] using hM
    · obtain ⟨hRel, hAC, hBD⟩ := R.relSet_spec hr
      exact hDoubleMatch 0 a b c d' hRel hAC hBD
    · exact hDoubleMatch 1 (symE L) s s (symE L)
        (by simp [R.mat_E]) (by simp [R.mat_E]) (by simp [R.mat_E])
    · exact hDoubleMatch 2 (symE L) s s (symE L)
        (by simp [R.mat_E]) (by simp [R.mat_E]) (by simp [R.mat_E])
  -- Compute Z(T_0) = d and Z(T_1) = tr(M_J) and separate them via `trace_ne_dim_of_invol_ne_one`!
  have hFull0 : ∀ i : Fin 3, hubFullMat T₀ i (leafVec T₀ i) = 1 := by
    intro i; ext r c
    simp only [hubFullMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hP1 : (∏ ℓ : HubLeaf L i, leafVec T₀ i ℓ false) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [T₀, hLeafVec]
      rw [hP1, mul_one, hHubVal false i r c]
      have hEmp : (Finset.univ.filter fun _ : HubLeaf L i => false = true) = ∅ := by simp
      rw [hEmp, sixWeightHub_empty]
    · intro f _ hne
      rcases Function.ne_iff.mp hne with ⟨ℓ₀, hℓ₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [T₀, hLeafVec, hℓ₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hFull1 : ∀ i : Fin 3, hubFullMat T₁ i (leafVec T₁ i) = R.mat (hubTopSym L i) := by
    intro i; ext r c
    simp only [hubFullMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun _ => true)]
    · have hP1 : (∏ ℓ : HubLeaf L i, leafVec T₁ i ℓ true) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [T₁, hLeafVec]
      rw [hP1, mul_one, hHubVal true i r c]
      have hU : (Finset.univ.filter fun _ : HubLeaf L i => true = true) = Finset.univ := by simp
      rw [hU, sixWeightHub_univ]
    · intro f _ hne
      rcases Function.ne_iff.mp hne with ⟨ℓ₀, hℓ₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [T₁, hLeafVec, hℓ₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro hEnt
  have hEq := congrFun (hEnt Dom T₀ T₁ hAllPrem) emptyLegAssign
  rw [eval_full_threeCycle T₀, eval_full_threeCycle T₁,
      hFull0 0, hFull0 1, hFull0 2, hFull1 0, hFull1 1, hFull1 2] at hEq
  simp only [hubTopSym_zero, hubTopSym_one, hubTopSym_two, R.mat_E, Matrix.mul_one] at hEq
  have hTr1 : (1 : Matrix (Fin d) (Fin d) K).trace = (d : K) := by simp [Matrix.trace]
  rw [hTr1] at hEq
  exact trace_ne_dim_of_invol_ne_one (R.mat (symJ L)) (R.mat_sq (symJ L)) hJ hEq.symm

end Completeness

/-! ==========================================================================
## Part 4 — Main Equivalence Theorems & Module `#140` Causal Corollary
========================================================================== -/

section MainEquivalences

/-- **Main Equivalence Theorem (`threeCycle_hyperTNEntailsK_iff`):**
Over EVERY characteristic-0 field `K` (including `ℚ, ℝ, ℂ`), the 3-cycle Boolean-cube compiler
is an **EXACT** equivalence:
`HyperTNEntailsK K (threeCycleInc L) (threeCyclePrem L) ↔ SlofstraFiniteDimTrivialK K L`. -/
theorem threeCycle_hyperTNEntailsK_iff (K : Type) [Field K] [CharZero K] (L : BinaryLCS) :
    HyperTNEntailsK K (threeCycleInc L) (threeCyclePrem L) ↔ SlofstraFiniteDimTrivialK K L :=
  ⟨fun hEnt => by
    by_contra hNot
    exact threeCycle_completeness L hNot hEnt,
   threeCycle_soundness L⟩

/-- **Real `HyperTNEntails` Equivalence (`threeCycle_hyperTNEntails_real_iff`):** -/
theorem threeCycle_hyperTNEntails_real_iff (L : BinaryLCS) :
    HyperTNEntails (threeCycleInc L) (threeCyclePrem L) ↔ SlofstraFiniteDimTrivialK ℝ L :=
  (hyperTNEntailsK_real_iff).symm.trans (threeCycle_hyperTNEntailsK_iff ℝ L)

/-- **Complex Equivalence for Real `HyperTNEntails` (`threeCycle_hyperTNEntails_iff_complex`):** -/
theorem threeCycle_hyperTNEntails_iff_complex (L : BinaryLCS) :
    HyperTNEntails (threeCycleInc L) (threeCyclePrem L) ↔ SlofstraFiniteDimTrivialK ℂ L :=
  (threeCycle_hyperTNEntails_real_iff L).trans (slofstra_real_iff_complex L)

/-- **Direct Causal ADMG Identifiability Corollary via Module `#140` (`threeCycle_ownedPG_iff_slofstra`):**
All-domain `PGIdentifiable` on the two-layer owned-incidence ADMG of `G(L)` is **EXACTLY EQUIVALENT**
to `SlofstraFiniteDimTrivialK ℝ L` (and to `SlofstraFiniteDimTrivialK ℂ L`)! -/
theorem threeCycle_ownedPG_iff_slofstra (L : BinaryLCS) :
    PGIdentifiable
        (ownedIncidenceADMG (threeCycleInc L) (threeCycleOwner L))
        ((threeCyclePrem L).image (ownedInput (threeCycleOwner L)))
        (ownedTarget (ThreeCycleSite L) (ThreeCycleWire L)) ∅ ↔
      SlofstraFiniteDimTrivialK ℝ L :=
  (owned_PG_iff_hyperTNEntails (threeCycleInc L) (threeCycleOwner L) (threeCycleOwner_mem L)
    (threeCyclePrem L) (threeCyclePrem_wellFormed L)).trans
    (threeCycle_hyperTNEntails_real_iff L)

theorem threeCycle_ownedPG_iff_slofstra_complex (L : BinaryLCS) :
    PGIdentifiable
        (ownedIncidenceADMG (threeCycleInc L) (threeCycleOwner L))
        ((threeCyclePrem L).image (ownedInput (threeCycleOwner L)))
        (ownedTarget (ThreeCycleSite L) (ThreeCycleWire L)) ∅ ↔
      SlofstraFiniteDimTrivialK ℂ L :=
  (threeCycle_ownedPG_iff_slofstra L).trans (slofstra_real_iff_complex L)

end MainEquivalences

/-! ==========================================================================
## Part 5 — Sharpness of the 3-Cycle vs. 2-Hub (§1.5)
========================================================================== -/

section Sharpness

/-- **2-Hub Singular Decoupling Bypass (`twoHub_singular_bypass`, §1.5(1)):**
On the 2-hub cycle `H_L → M → H_R` for UNSAT `u2` (`x = E, x J = E^2`), explicit `2 × 2`
singular matrices satisfy all 7 homogeneous equations `R_a L_b = R_c L_d` identically over EVERY
field `K`, while separating `tr(R_E L_E M) = 0 ≠ 1 = tr(R_E L_J M)`. -/
theorem twoHub_singular_bypass (K : Type) [Field K] :
    ∃ (Re Le Rx Lx RJ LJ M : Matrix (Fin 2) (Fin 2) K),
      Rx * Le = Re * Le ∧ Re * Lx = Re * Le ∧ RJ * Lx = Re * Le ∧ Rx * LJ = Re * Le ∧
      Rx * Lx = Re * Le ∧ RJ * LJ = Re * Le ∧ Re * LJ = RJ * Le ∧
      (Re * Le * M).trace = 0 ∧ (Re * LJ * M).trace = 1 ∧
      (Re * Le * M).trace ≠ (Re * LJ * M).trace := by
  refine ⟨!![(1 : K), 0; 0, 0], !![(0 : K), 0; 0, 1], 0, 0,
          !![(0 : K), 1; 0, 0], !![(0 : K), 1; 0, 0], !![(0 : K), 0; 1, 0], ?_⟩
  have h0 : (!![(1 : K), 0; 0, 0] * !![(0 : K), 0; 0, 1]) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hRJ : (!![(0 : K), 1; 0, 0] * !![(0 : K), 1; 0, 0]) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hELJ : (!![(1 : K), 0; 0, 0] * !![(0 : K), 1; 0, 0]) = !![(0 : K), 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hRJLE : (!![(0 : K), 1; 0, 0] * !![(0 : K), 0; 0, 1]) = !![(0 : K), 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hTr0 : (!![(1 : K), 0; 0, 0] * !![(0 : K), 0; 0, 1] * !![(0 : K), 0; 1, 0]).trace = 0 := by
    rw [h0, Matrix.zero_mul, Matrix.trace_zero]
  have hTr1 : (!![(1 : K), 0; 0, 0] * !![(0 : K), 1; 0, 0] * !![(0 : K), 0; 1, 0]).trace = 1 := by
    rw [hELJ]
    simp [Matrix.trace, Fin.sum_univ_two]
  refine ⟨by rw [h0, Matrix.zero_mul], by rw [h0, Matrix.mul_zero],
          by rw [h0, Matrix.mul_zero], by rw [h0, Matrix.zero_mul],
          by rw [h0, Matrix.zero_mul], by rw [h0, hRJ], by rw [hELJ, hRJLE],
          hTr0, hTr1, by rw [hTr0, hTr1]; exact zero_ne_one⟩

/-- **External-`M` Nilpotent Bypass (`externalM_nilpotent_bypass`, §1.5(2)):**
Even if `R_s = L_s` is forced, explicit `4 × 4` nilpotent matrices `(E, J, X = 0)` satisfy
`E^2 = J^2 = 0`, `E J = J E`, and all 7 UNSAT `u2` equations identically over EVERY field `K`,
yet `tr(E^2 M) = 0 ≠ 1 = tr(E J M)` for `M = E_{30}` — whereas on the 3-cycle (`M = E`),
both traces vanish identically (`tr(E^3) = 0 = tr(J E^2)`). -/
theorem externalM_nilpotent_bypass (K : Type) [Field K] :
    ∃ (E J X M : Matrix (Fin 4) (Fin 4) K),
      E * E = 0 ∧ J * J = 0 ∧ E * J = J * E ∧
      X * E = E * E ∧ E * X = E * E ∧ J * X = E * E ∧ X * J = E * E ∧ X * X = E * E ∧
      (E * E * M).trace = 0 ∧ (E * J * M).trace = 1 ∧
      (E * E * M).trace ≠ (E * J * M).trace ∧
      (E * E * E).trace = 0 ∧ (J * E * E).trace = 0 := by
  let En : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun i j => if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0
  let Jn : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun i j => if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1 else 0
  let M4 : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun i j => if i = 3 ∧ j = 0 then 1 else 0
  have hEE : En * En = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [En, Matrix.mul_apply]
  have hJJ : Jn * Jn = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Jn, Matrix.mul_apply]
  have hEJ : En * Jn = Matrix.of fun i j => if i = 0 ∧ j = 3 then (1 : K) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [En, Jn, Matrix.mul_apply]
  have hJE : Jn * En = Matrix.of fun i j => if i = 0 ∧ j = 3 then (1 : K) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [En, Jn, Matrix.mul_apply]
  have hTr0 : (En * En * M4).trace = 0 := by rw [hEE, Matrix.zero_mul, Matrix.trace_zero]
  have hTr1 : (En * Jn * M4).trace = 1 := by
    rw [hEJ]; simp [M4, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
  have hTrE3 : (En * En * En).trace = 0 := by rw [hEE, Matrix.zero_mul, Matrix.trace_zero]
  have hTrJE2 : (Jn * En * En).trace = 0 := by
    rw [Matrix.mul_assoc, hEE, Matrix.mul_zero, Matrix.trace_zero]
  refine ⟨En, Jn, 0, M4, hEE, hJJ, hEJ.trans hJE.symm,
          by rw [hEE, Matrix.zero_mul], by rw [hEE, Matrix.mul_zero],
          by rw [hEE, Matrix.mul_zero], by rw [hEE, Matrix.zero_mul],
          by rw [hEE, Matrix.zero_mul],
          hTr0, hTr1, by rw [hTr0, hTr1]; exact zero_ne_one, hTrE3, hTrJE2⟩

end Sharpness

end ThreeCycleSoundnessAndCompleteness
end R21
end Causality
