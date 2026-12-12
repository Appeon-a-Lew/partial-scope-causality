import Causality.R18.WedgeCensusAndMixedTheta
import Causality.R18.MixedScopeWidthJumps

/-!
# Round 19b, Part 1 (Module #152): Mixed `Θ(2,2,2)` Exotic Width-3 Witness + Invertible `d ≥ 3` Lower Bound, and Fitting/Hensel All-Dimension Closure of `{9/12, 15, 23, 26, 27, 29}`
(`Causality.R19.MixedThetaWidth3AndFitting`)

Formalizes `19b-mixed-theta-closure.md`, `19b-exotic-width3.json`, `19b-exotic-width3.py`,
and `19b-mixed-open-verify.py` with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — Explicit Width-3 `{-1, 0, +1}` Integer Witness for Exotic `{15, 19, 20, 27, 29, 30}`:**
   - Exact `{-1, 0, +1}` integer tensor pair from `19b-exotic-width3.json` over every commutative
     ring `R` (explicitly over `ℤ`, `ℚ`, `ℝ`, `ℂ`, and every field `K` with `(6 : K) ≠ 0`),
     matching all 6 premises identically with `Z₀ = 3`, `Z₁ = -3`, gap `Z₀ - Z₁ = 6`.
   - **Headline Theorems:** `exoticW3_entries_in_pm1`, `exoticW3_ring_witness`,
     `exoticW3_int_witness`, `exoticW3_rat_witness`, `exoticW3_twinLE_three`.

2. **Part 2 — Algebraic `d ≥ 3` Invertible Lower Bound for Exotic `{15, 19, 20, 27, 29, 30}`:**
   - Purely algebraic Cayley-Hamilton trilinear-functional proof that for ANY invertible width-`≤ 2`
     model over ANY field `K` (hence in particular over `ℂ` and every `[IsAlgClosed K]`, with
     ZERO `Mathlib.Analysis.*` imports!), the 6 premises `{15, 19, 20, 27, 29, 30}` force
     `Z₀ = Z₁`.
   - **Headline Theorems:** `exotic_functional_d2_eq`, `exotic_invertible_width_le_two_entails`,
     `exotic_invertible_width_le_two_entails_algClosed`, `exotic_exact_invertible_width_three`.

3. **Part 3 — Operator Translation, Fitting Decomposition, & Fitting Core Reduction (`K ≅ K_reg`)
   for Open Orbits `{9, 15, 23, 26, 27, 29}` and `{12, 15, 23, 26, 27, 29}`:**
   - World-independent operator `P = L₀ B₀ R₀ = L₁ B₁ R₁` for completely arbitrary rectangular
     singular `(X, Y, B)`, derivation of `(P1)`, `(P2)`, `C = T₀³ = T₁³` commutation, and
     `(P3)` partial-trace identities.
   - General Fitting decomposition `W = K_core ⊕ W₀`, nilpotent trace vanishing over every field,
     conjugacy `tr(S|_{K_core}) = tr(U|_{K_core})`, singular-block elimination (`L_η^T`),
     regular core isomorphism `K_core ≃ₗ[K] K_reg`, and diagonal-trace vanishing on `L_ε` and
     `L_η^T` for all `ε, η ≥ 1`.
   - **Headline Theorems:** `fittingCore_reduction`, `fittingCore_iso_regular`,
     `kronecker_LetaT_core_vanishes`, `kronecker_Leps_P1_trace_zero`,
     `kronecker_LetaT_P1_trace_zero`.

4. **Part 4 — Jacobian-3 Hensel Lemma & All-Dimension Invertible-`(X, Y)` Entailment
   (Arbitrary Rectangular Singular `B`) for Both Open Orbits:**
   - All-order Jacobian-3 Hensel ideal theorem `hensel_jacobian3_ideal` in any commutative
     `K`-algebra (`(3 : K) ≠ 0`).
   - All-dimension entailment for BOTH Orbit 1 `{9, 15, 23, 26, 27, 29}` and Orbit 2
     `{12, 15, 23, 26, 27, 29}` for invertible `(X, Y)` and completely arbitrary rectangular
     singular `B` of any finite dimensions over EVERY field `K`.
   - **Headline Theorems:** `hensel_jacobian3_ideal`, `openOrbit1_invertible_XY_entails`,
     `openOrbit2_invertible_XY_entails`.
-/

set_option autoImplicit false

namespace Causality
namespace R19
namespace MixedThetaWidth3AndFitting

open scoped BigOperators Classical Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.R18.WedgeCensusAndMixedTheta
open Causality.R18.MixedScopeWidthJumps

/-! ==========================================================================
## Shared `Θ(2,2,2)` Matrix Extraction & Open-Contraction Formulas
========================================================================== -/

section Theta222Contractions

/-- A rectangular matrix `M : Matrix α β K` is invertible iff it admits a two-sided inverse. -/
def MatInvertible {K α β : Type} [Field K] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β K) : Prop :=
  ∃ N : Matrix β α K, M * N = 1 ∧ N * M = 1

/-- Arm `0` (`A`) matrix extracted from `theta222Inc` tensor network `T`. -/
def thetaArmA {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) : Matrix (Dom 0) (Dom 3) K :=
  fun i j => T 2 (fun l => match l with
    | ⟨0, _⟩ => i | ⟨3, _⟩ => j
    | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
    | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide))

/-- Arm `1` (`B`) matrix extracted from `theta222Inc` tensor network `T`. -/
def thetaArmB {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) : Matrix (Dom 1) (Dom 4) K :=
  fun i j => T 3 (fun l => match l with
    | ⟨1, _⟩ => i | ⟨4, _⟩ => j
    | ⟨0, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
    | ⟨3, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide))

/-- Arm `2` (`C`) matrix extracted from `theta222Inc` tensor network `T`. -/
def thetaArmC {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) : Matrix (Dom 2) (Dom 5) K :=
  fun i j => T 4 (fun l => match l with
    | ⟨2, _⟩ => i | ⟨5, _⟩ => j
    | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
    | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide))

/-- Left hub 3-tensor `L(i₀, i₁, i₂)` extracted from `theta222Inc` tensor network `T`. -/
def thetaLeftHub {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (i₀ : Dom 0) (i₁ : Dom 1) (i₂ : Dom 2) : K :=
  T 0 (fun l => match l with
    | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂
    | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide))

/-- Right hub 3-tensor `R(j₀, j₁, j₂)` extracted from `theta222Inc` tensor network `T`. -/
def thetaRightHub {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (j₀ : Dom 3) (j₁ : Dom 4) (j₂ : Dom 5) : K :=
  T 1 (fun l => match l with
    | ⟨3, _⟩ => j₀ | ⟨4, _⟩ => j₁ | ⟨5, _⟩ => j₂
    | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide))

private lemma thetaArmA_eq {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (y : LegAssign Dom (theta222Inc 2)) :
    T 2 y = thetaArmA T (y ⟨0, by decide⟩) (y ⟨3, by decide⟩) := by
  unfold thetaArmA; apply congrArg (T 2); funext ⟨l, hl⟩
  fin_cases l <;> first | rfl | exact absurd hl (by decide)

private lemma thetaArmB_eq {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (y : LegAssign Dom (theta222Inc 3)) :
    T 3 y = thetaArmB T (y ⟨1, by decide⟩) (y ⟨4, by decide⟩) := by
  unfold thetaArmB; apply congrArg (T 3); funext ⟨l, hl⟩
  fin_cases l <;> first | rfl | exact absurd hl (by decide)

private lemma thetaArmC_eq {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (y : LegAssign Dom (theta222Inc 4)) :
    T 4 y = thetaArmC T (y ⟨2, by decide⟩) (y ⟨5, by decide⟩) := by
  unfold thetaArmC; apply congrArg (T 4); funext ⟨l, hl⟩
  fin_cases l <;> first | rfl | exact absurd hl (by decide)

private lemma thetaLeftHub_eq {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (y : LegAssign Dom (theta222Inc 0)) :
    T 0 y = thetaLeftHub T (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) (y ⟨2, by decide⟩) := by
  unfold thetaLeftHub; apply congrArg (T 0); funext ⟨l, hl⟩
  fin_cases l <;> first | rfl | exact absurd hl (by decide)

private lemma thetaRightHub_eq {K : Type} [Field K] {Dom : Fin 6 → Type}
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (y : LegAssign Dom (theta222Inc 1)) :
    T 1 y = thetaRightHub T (y ⟨3, by decide⟩) (y ⟨4, by decide⟩) (y ⟨5, by decide⟩) := by
  unfold thetaRightHub; apply congrArg (T 1); funext ⟨l, hl⟩
  fin_cases l <;> first | rfl | exact absurd hl (by decide)

lemma theta222_eval_5 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 5))) :
    evalSubTNK theta222Inc T (maskToFinset5 5) (boundaryLegs theta222Inc (maskToFinset5 5)) x =
      ∑ ia : Dom 0, thetaLeftHub T ia (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) * thetaArmA T ia (x ⟨3, by decide⟩) := by
  let eW : Dom 0 ≃ LegAssign Dom ((maskToFinset5 5).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 5)) :=
    { toFun := fun ia l => match l with
        | ⟨0, _⟩ => ia | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => w ⟨0, by decide⟩, left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∈ maskToFinset5 5 ∧ (1 : Fin 5) ∉ maskToFinset5 5 ∧ (2 : Fin 5) ∈ maskToFinset5 5 ∧
      (3 : Fin 5) ∉ maskToFinset5 5 ∧ (4 : Fin 5) ∉ maskToFinset5 5 := by decide
  have hb : (0 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 5) ∧ (1 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 5) ∧
      (2 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 5) ∧ (3 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 5) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]; apply Finset.sum_congr rfl; intro ia _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, mul_one]
  rw [thetaLeftHub_eq T, thetaArmA_eq T]; simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ↓reduceDIte]

lemma theta222_eval_17 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 17))) :
    evalSubTNK theta222Inc T (maskToFinset5 17) (boundaryLegs theta222Inc (maskToFinset5 17)) x =
      ∑ ic : Dom 2, thetaLeftHub T (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) ic * thetaArmC T ic (x ⟨5, by decide⟩) := by
  let eW : Dom 2 ≃ LegAssign Dom ((maskToFinset5 17).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 17)) :=
    { toFun := fun ic l => match l with
        | ⟨2, _⟩ => ic | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => w ⟨2, by decide⟩, left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∈ maskToFinset5 17 ∧ (1 : Fin 5) ∉ maskToFinset5 17 ∧ (2 : Fin 5) ∉ maskToFinset5 17 ∧
      (3 : Fin 5) ∉ maskToFinset5 17 ∧ (4 : Fin 5) ∈ maskToFinset5 17 := by decide
  have hb : (0 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 17) ∧ (1 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 17) ∧
      (2 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 17) ∧ (5 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 17) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]; apply Finset.sum_congr rfl; intro ic _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, mul_one]
  rw [thetaLeftHub_eq T, thetaArmC_eq T]; simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ↓reduceDIte]

lemma theta222_eval_11 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 11))) :
    evalSubTNK theta222Inc T (maskToFinset5 11) (boundaryLegs theta222Inc (maskToFinset5 11)) x =
      ∑ ib : Dom 1, ∑ jb : Dom 4, thetaLeftHub T (x ⟨0, by decide⟩) ib (x ⟨2, by decide⟩) *
        thetaArmB T ib jb * thetaRightHub T (x ⟨3, by decide⟩) jb (x ⟨5, by decide⟩) := by
  let eW : (Dom 1 × Dom 4) ≃ LegAssign Dom ((maskToFinset5 11).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 11)) :=
    { toFun := fun ⟨ib, jb⟩ l => match l with
        | ⟨1, _⟩ => ib | ⟨4, _⟩ => jb | ⟨0, h⟩ => absurd h (by decide)
        | ⟨2, h⟩ => absurd h (by decide) | ⟨3, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨1, by decide⟩, w ⟨4, by decide⟩), left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∈ maskToFinset5 11 ∧ (1 : Fin 5) ∈ maskToFinset5 11 ∧ (2 : Fin 5) ∉ maskToFinset5 11 ∧
      (3 : Fin 5) ∈ maskToFinset5 11 ∧ (4 : Fin 5) ∉ maskToFinset5 11 := by decide
  have hb : (0 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 11) ∧ (1 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 11) ∧
      (2 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 11) ∧ (3 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 11) ∧
      (4 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 11) ∧ (5 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 11) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ib _; apply Finset.sum_congr rfl; intro jb _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, mul_one]
  rw [thetaLeftHub_eq T, thetaRightHub_eq T, thetaArmB_eq T]
  simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ↓reduceDIte]; ring

lemma theta222_eval_14 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 14))) :
    evalSubTNK theta222Inc T (maskToFinset5 14) (boundaryLegs theta222Inc (maskToFinset5 14)) x =
      ∑ ja : Dom 3, ∑ jb : Dom 4, thetaArmA T (x ⟨0, by decide⟩) ja * thetaArmB T (x ⟨1, by decide⟩) jb *
        thetaRightHub T ja jb (x ⟨5, by decide⟩) := by
  let eW : (Dom 3 × Dom 4) ≃ LegAssign Dom ((maskToFinset5 14).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 14)) :=
    { toFun := fun ⟨c0, c1⟩ l => match l with
        | ⟨3, _⟩ => c0 | ⟨4, _⟩ => c1 | ⟨0, h⟩ => absurd h (by decide)
        | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨3, by decide⟩, w ⟨4, by decide⟩), left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∉ maskToFinset5 14 ∧ (1 : Fin 5) ∈ maskToFinset5 14 ∧ (2 : Fin 5) ∈ maskToFinset5 14 ∧
      (3 : Fin 5) ∈ maskToFinset5 14 ∧ (4 : Fin 5) ∉ maskToFinset5 14 := by decide
  have hb : (0 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 14) ∧ (1 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 14) ∧
      (3 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 14) ∧ (4 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 14) ∧
      (5 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 14) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ja _; apply Finset.sum_congr rfl; intro jb _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, one_mul, mul_one]
  rw [thetaRightHub_eq T, thetaArmA_eq T, thetaArmB_eq T]
  simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, ↓reduceDIte]; ring

lemma theta222_eval_18 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 18))) :
    evalSubTNK theta222Inc T (maskToFinset5 18) (boundaryLegs theta222Inc (maskToFinset5 18)) x =
      ∑ jc : Dom 5, thetaArmC T (x ⟨2, by decide⟩) jc * thetaRightHub T (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) jc := by
  let eW : Dom 5 ≃ LegAssign Dom ((maskToFinset5 18).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 18)) :=
    { toFun := fun c2 l => match l with
        | ⟨5, _⟩ => c2 | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, h⟩ => absurd h (by decide) | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
      invFun := fun w => w ⟨5, by decide⟩, left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∉ maskToFinset5 18 ∧ (1 : Fin 5) ∈ maskToFinset5 18 ∧ (2 : Fin 5) ∉ maskToFinset5 18 ∧
      (3 : Fin 5) ∉ maskToFinset5 18 ∧ (4 : Fin 5) ∈ maskToFinset5 18 := by decide
  have hb : (2 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 18) ∧ (3 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 18) ∧
      (4 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 18) ∧ (5 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 18) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]; apply Finset.sum_congr rfl; intro jc _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, one_mul, mul_one]
  rw [thetaRightHub_eq T, thetaArmC_eq T]; simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ↓reduceDIte]; ring

lemma theta222_eval_29 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 29))) :
    evalSubTNK theta222Inc T (maskToFinset5 29) (boundaryLegs theta222Inc (maskToFinset5 29)) x =
      ∑ ia : Dom 0, ∑ ib : Dom 1, ∑ ic : Dom 2, thetaLeftHub T ia ib ic * thetaArmA T ia (x ⟨3, by decide⟩) *
        thetaArmB T ib (x ⟨4, by decide⟩) * thetaArmC T ic (x ⟨5, by decide⟩) := by
  let eW : (Dom 0 × Dom 1 × Dom 2) ≃ LegAssign Dom ((maskToFinset5 29).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 29)) :=
    { toFun := fun ⟨a0, a1, a2⟩ l => match l with
        | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2
        | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩), left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∈ maskToFinset5 29 ∧ (1 : Fin 5) ∉ maskToFinset5 29 ∧ (2 : Fin 5) ∈ maskToFinset5 29 ∧
      (3 : Fin 5) ∈ maskToFinset5 29 ∧ (4 : Fin 5) ∈ maskToFinset5 29 := by decide
  have hb : (0 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 29) ∧ (1 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 29) ∧
      (2 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 29) ∧ (3 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 29) ∧
      (4 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 29) ∧ (5 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 29) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ia _; rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro ib _; apply Finset.sum_congr rfl; intro ic _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, mul_one]
  rw [thetaLeftHub_eq T, thetaArmA_eq T, thetaArmB_eq T, thetaArmC_eq T]
  simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ↓reduceDIte]

lemma theta222_eval_30 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 30))) :
    evalSubTNK theta222Inc T (maskToFinset5 30) (boundaryLegs theta222Inc (maskToFinset5 30)) x =
      ∑ ja : Dom 3, ∑ jb : Dom 4, ∑ jc : Dom 5, thetaArmA T (x ⟨0, by decide⟩) ja * thetaArmB T (x ⟨1, by decide⟩) jb *
        thetaArmC T (x ⟨2, by decide⟩) jc * thetaRightHub T ja jb jc := by
  let eW : (Dom 3 × Dom 4 × Dom 5) ≃ LegAssign Dom ((maskToFinset5 30).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 30)) :=
    { toFun := fun ⟨ja, jb, jc⟩ l => match l with
        | ⟨3, _⟩ => ja | ⟨4, _⟩ => jb | ⟨5, _⟩ => jc
        | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨3, by decide⟩, w ⟨4, by decide⟩, w ⟨5, by decide⟩), left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∉ maskToFinset5 30 ∧ (1 : Fin 5) ∈ maskToFinset5 30 ∧ (2 : Fin 5) ∈ maskToFinset5 30 ∧
      (3 : Fin 5) ∈ maskToFinset5 30 ∧ (4 : Fin 5) ∈ maskToFinset5 30 := by decide
  have hb : (0 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 30) ∧ (1 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 30) ∧
      (2 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 30) ∧ (3 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 30) ∧
      (4 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 30) ∧ (5 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 30) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ja _; rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro jb _; apply Finset.sum_congr rfl; intro jc _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, one_mul]
  rw [thetaRightHub_eq T, thetaArmA_eq T, thetaArmB_eq T, thetaArmC_eq T]
  simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ↓reduceDIte]; ring

lemma theta222_eval_15 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 15))) :
    evalSubTNK theta222Inc T (maskToFinset5 15) (boundaryLegs theta222Inc (maskToFinset5 15)) x =
      ∑ ia : Dom 0, ∑ ja : Dom 3, ∑ ib : Dom 1, ∑ jb : Dom 4,
        thetaLeftHub T ia ib (x ⟨2, by decide⟩) * thetaArmA T ia ja * thetaArmB T ib jb * thetaRightHub T ja jb (x ⟨5, by decide⟩) := by
  let eW : ((Dom 0 × Dom 3) × (Dom 1 × Dom 4)) ≃ LegAssign Dom ((maskToFinset5 15).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 15)) :=
    { toFun := fun ⟨⟨ia, ja⟩, ib, jb⟩ l => match l with
        | ⟨0, _⟩ => ia | ⟨3, _⟩ => ja | ⟨1, _⟩ => ib | ⟨4, _⟩ => jb
        | ⟨2, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => ((w ⟨0, by decide⟩, w ⟨3, by decide⟩), (w ⟨1, by decide⟩, w ⟨4, by decide⟩)), left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∈ maskToFinset5 15 ∧ (1 : Fin 5) ∈ maskToFinset5 15 ∧ (2 : Fin 5) ∈ maskToFinset5 15 ∧
      (3 : Fin 5) ∈ maskToFinset5 15 ∧ (4 : Fin 5) ∉ maskToFinset5 15 := by decide
  have hb : (0 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 15) ∧ (1 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 15) ∧
      (2 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 15) ∧ (3 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 15) ∧
      (4 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 15) ∧ (5 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 15) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ja _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro ib _; apply Finset.sum_congr rfl; intro jb _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, mul_one]
  rw [thetaLeftHub_eq T, thetaRightHub_eq T, thetaArmA_eq T, thetaArmB_eq T]
  simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ↓reduceDIte]; ring

lemma theta222_eval_23 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 23))) :
    evalSubTNK theta222Inc T (maskToFinset5 23) (boundaryLegs theta222Inc (maskToFinset5 23)) x =
      ∑ ia : Dom 0, ∑ ja : Dom 3, ∑ ic : Dom 2, ∑ jc : Dom 5,
        thetaLeftHub T ia (x ⟨1, by decide⟩) ic * thetaArmA T ia ja * thetaArmC T ic jc * thetaRightHub T ja (x ⟨4, by decide⟩) jc := by
  let eW : ((Dom 0 × Dom 3) × (Dom 2 × Dom 5)) ≃ LegAssign Dom ((maskToFinset5 23).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 23)) :=
    { toFun := fun ⟨⟨ia, ja⟩, ic, jc⟩ l => match l with
        | ⟨0, _⟩ => ia | ⟨3, _⟩ => ja | ⟨2, _⟩ => ic | ⟨5, _⟩ => jc
        | ⟨1, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
      invFun := fun w => ((w ⟨0, by decide⟩, w ⟨3, by decide⟩), (w ⟨2, by decide⟩, w ⟨5, by decide⟩)), left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∈ maskToFinset5 23 ∧ (1 : Fin 5) ∈ maskToFinset5 23 ∧ (2 : Fin 5) ∈ maskToFinset5 23 ∧
      (3 : Fin 5) ∉ maskToFinset5 23 ∧ (4 : Fin 5) ∈ maskToFinset5 23 := by decide
  have hb : (0 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 23) ∧ (1 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 23) ∧
      (2 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 23) ∧ (3 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 23) ∧
      (4 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 23) ∧ (5 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 23) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ja _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro ic _; apply Finset.sum_congr rfl; intro jc _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, mul_one]
  rw [thetaLeftHub_eq T, thetaRightHub_eq T, thetaArmA_eq T, thetaArmC_eq T]
  simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ↓reduceDIte]; ring

lemma theta222_eval_27 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 27))) :
    evalSubTNK theta222Inc T (maskToFinset5 27) (boundaryLegs theta222Inc (maskToFinset5 27)) x =
      ∑ ib : Dom 1, ∑ jb : Dom 4, ∑ ic : Dom 2, ∑ jc : Dom 5,
        thetaLeftHub T (x ⟨0, by decide⟩) ib ic * thetaArmB T ib jb * thetaArmC T ic jc * thetaRightHub T (x ⟨3, by decide⟩) jb jc := by
  let eW : ((Dom 1 × Dom 4) × (Dom 2 × Dom 5)) ≃ LegAssign Dom ((maskToFinset5 27).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 27)) :=
    { toFun := fun ⟨⟨ib, jb⟩, ic, jc⟩ l => match l with
        | ⟨1, _⟩ => ib | ⟨4, _⟩ => jb | ⟨2, _⟩ => ic | ⟨5, _⟩ => jc
        | ⟨0, h⟩ => absurd h (by decide) | ⟨3, h⟩ => absurd h (by decide)
      invFun := fun w => ((w ⟨1, by decide⟩, w ⟨4, by decide⟩), (w ⟨2, by decide⟩, w ⟨5, by decide⟩)), left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm : (0 : Fin 5) ∈ maskToFinset5 27 ∧ (1 : Fin 5) ∈ maskToFinset5 27 ∧ (2 : Fin 5) ∉ maskToFinset5 27 ∧
      (3 : Fin 5) ∈ maskToFinset5 27 ∧ (4 : Fin 5) ∈ maskToFinset5 27 := by decide
  have hb : (0 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 27) ∧ (1 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 27) ∧
      (2 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 27) ∧ (3 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 27) ∧
      (4 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 27) ∧ (5 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 27) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ib _; apply Finset.sum_congr rfl; intro jb _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro ic _; apply Finset.sum_congr rfl; intro jc _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ↓reduceDIte, mul_one]
  rw [thetaLeftHub_eq T, thetaRightHub_eq T, thetaArmB_eq T, thetaArmC_eq T]
  simp only [eW, Equiv.coe_fn_mk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ↓reduceDIte]; ring

lemma theta222_eval_full {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) :
    evalFullTNK theta222Inc T ∅ emptyLegAssign =
      ∑ ia : Dom 0, ∑ ja : Dom 3, ∑ ib : Dom 1, ∑ jb : Dom 4, ∑ ic : Dom 2, ∑ jc : Dom 5,
        thetaLeftHub T ia ib ic * thetaArmA T ia ja * thetaArmB T ib jb * thetaArmC T ic jc * thetaRightHub T ja jb jc := by
  let eW : ((Dom 0 × Dom 3) × (Dom 1 × Dom 4) × (Dom 2 × Dom 5)) ≃ LegAssign Dom ((Finset.univ : Finset (Fin 5)).biUnion theta222Inc \ ∅) :=
    { toFun := fun ⟨⟨ia, ja⟩, ⟨ib, jb⟩, ic, jc⟩ l => match l with
        | ⟨0, _⟩ => ia | ⟨3, _⟩ => ja | ⟨1, _⟩ => ib | ⟨4, _⟩ => jb | ⟨2, _⟩ => ic | ⟨5, _⟩ => jc
      invFun := fun w => ((w ⟨0, by decide⟩, w ⟨3, by decide⟩), (w ⟨1, by decide⟩, w ⟨4, by decide⟩), (w ⟨2, by decide⟩, w ⟨5, by decide⟩))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ => rfl, right_inv := fun w => by funext ⟨l, _⟩; fin_cases l <;> rfl }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ja _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ib _; apply Finset.sum_congr rfl; intro jb _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro ic _; apply Finset.sum_congr rfl; intro jc _
  rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
  simp only [Finset.mem_univ, ↓reduceDIte]
  rw [thetaLeftHub_eq T, thetaRightHub_eq T, thetaArmA_eq T, thetaArmB_eq T, thetaArmC_eq T]
  simp only [eW, Equiv.coe_fn_mk, Finset.notMem_empty, ↓reduceDIte]; ring

end Theta222Contractions

/-! ==========================================================================
## Part 1 — Explicit Width-3 `{-1, 0, +1}` Integer Witness for Exotic `{15, 19, 20, 27, 29, 30}`
========================================================================== -/

section ExoticWidth3Witness

/-- The exotic 6-premise mixed `Θ(2,2,2)` menu `{15, 19, 20, 27, 29, 30}` (under bit encoding
`1=A, 2=B, 4=C, 8=L, 16=R`), encoded as scopes on `theta222Inc` (`0=L, 1=R, 2=A, 3=B, 4=C`). -/
def exoticPrem : Finset (Finset (Fin 5)) :=
  {maskToFinset5 29, maskToFinset5 14, maskToFinset5 18,
   maskToFinset5 15, maskToFinset5 23, maskToFinset5 27}

lemma exoticPrem_eq_width4LatinPrem : exoticPrem = width4LatinPrem := rfl

def exoticW3L0List : List ℤ :=
  [1, 1, 1, 1, -1, 0, 0, -1, 1, -1, 1, 0, 1, 1, 1, -1, 0, 1, 0, 1, -1, 1, 0, -1, 1, 1, 1]

def exoticW3L1List : List ℤ :=
  [1, 1, 1, -1, 0, 1, -1, 1, 0, 1, 0, -1, 1, 1, 1, 0, 1, -1, 1, -1, 0, 0, -1, 1, 1, 1, 1]

def w3L (world : Bool) (a b c : Fin 3) : ℤ :=
  (if world then exoticW3L1List else exoticW3L0List).getD ((a.val * 3 + b.val) * 3 + c.val) 0

def w3R (world : Bool) (a b c : Fin 3) : ℤ :=
  if world then
    if (a == 0 && b == 0 && c == 2) || (a == 1 && b == 1 && c == 1) || (a == 2 && b == 2 && c == 0)
    then -1 else 0
  else
    if (a == 0 && b == 0 && c == 0) || (a == 1 && b == 1 && c == 2) || (a == 2 && b == 2 && c == 1)
    then 1 else 0

def w3M (world : Bool) (arm : Fin 3) (i j : Fin 3) : ℤ :=
  if world then
    if i + 2 = j then (if arm = 0 then 1 else -1) else 0
  else
    if i = j then 1 else 0

/-- Every entry of `L₀, L₁, R₀, R₁, M₀, M₁` belongs strictly to `{-1, 0, +1}`. -/
theorem exoticW3_entries_in_pm1 :
    (∀ (w : Bool) (a b c : Fin 3), w3L w a b c ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ (w : Bool) (a b c : Fin 3), w3R w a b c ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ (w : Bool) (k i j : Fin 3), w3M w k i j ∈ ({-1, 0, 1} : Finset ℤ)) := by
  decide

def w3Prem15 {R : Type} [CommRing R] (w : Bool) (ja jb jc : Fin 3) : R :=
  ∑ ia : Fin 3, ∑ ib : Fin 3, ∑ ic : Fin 3,
    (w3L w ia ib ic : R) * (w3M w 0 ia ja : R) * (w3M w 1 ib jb : R) * (w3M w 2 ic jc : R)

def w3Prem19 {R : Type} [CommRing R] (w : Bool) (ia ib jc : Fin 3) : R :=
  ∑ ja : Fin 3, ∑ jb : Fin 3,
    (w3M w 0 ia ja : R) * (w3M w 1 ib jb : R) * (w3R w ja jb jc : R)

def w3Prem20 {R : Type} [CommRing R] (w : Bool) (ja jb ic : Fin 3) : R :=
  ∑ jc : Fin 3, (w3M w 2 ic jc : R) * (w3R w ja jb jc : R)

def w3Prem27 {R : Type} [CommRing R] (w : Bool) (ic jc : Fin 3) : R :=
  ∑ ia : Fin 3, ∑ ja : Fin 3, ∑ ib : Fin 3, ∑ jb : Fin 3,
    (w3L w ia ib ic : R) * (w3M w 0 ia ja : R) * (w3M w 1 ib jb : R) * (w3R w ja jb jc : R)

def w3Prem29 {R : Type} [CommRing R] (w : Bool) (ib jb : Fin 3) : R :=
  ∑ ia : Fin 3, ∑ ja : Fin 3, ∑ ic : Fin 3, ∑ jc : Fin 3,
    (w3L w ia ib ic : R) * (w3M w 0 ia ja : R) * (w3M w 2 ic jc : R) * (w3R w ja jb jc : R)

def w3Prem30 {R : Type} [CommRing R] (w : Bool) (ia ja : Fin 3) : R :=
  ∑ ib : Fin 3, ∑ jb : Fin 3, ∑ ic : Fin 3, ∑ jc : Fin 3,
    (w3L w ia ib ic : R) * (w3M w 1 ib jb : R) * (w3M w 2 ic jc : R) * (w3R w ja jb jc : R)

def w3Target31 {R : Type} [CommRing R] (w : Bool) : R :=
  ∑ ia : Fin 3, ∑ ja : Fin 3, ∑ ib : Fin 3, ∑ jb : Fin 3, ∑ ic : Fin 3, ∑ jc : Fin 3,
    (w3L w ia ib ic : R) * (w3M w 0 ia ja : R) * (w3M w 1 ib jb : R) *
      (w3M w 2 ic jc : R) * (w3R w ja jb jc : R)

private lemma w3_collapsed_int_valid :
    (∀ ja jb jc : Fin 3, w3L false ja jb jc = w3L true (ja + 1) (jb + 1) (jc + 1)) ∧
    (∀ ia ib jc : Fin 3, w3R false ia ib jc = -w3R true (ia + 2) (ib + 2) jc) ∧
    (∀ ja jb ic : Fin 3, w3R false ja jb ic = -w3R true ja jb (ic + 2)) ∧
    (∀ ic jc : Fin 3,
      (∑ ia : Fin 3, ∑ ib : Fin 3, w3L false ia ib ic * w3R false ia ib jc) =
        ∑ ia : Fin 3, ∑ ib : Fin 3, -(w3L true ia ib ic * w3R true (ia + 2) (ib + 2) jc)) ∧
    (∀ ib jb : Fin 3,
      (∑ ia : Fin 3, ∑ ic : Fin 3, w3L false ia ib ic * w3R false ia jb ic) =
        ∑ ia : Fin 3, ∑ ic : Fin 3, -(w3L true ia ib ic * w3R true (ia + 2) jb (ic + 2))) ∧
    (∀ ia ja : Fin 3,
      (∑ ib : Fin 3, ∑ ic : Fin 3, w3L false ia ib ic * w3R false ja ib ic) =
        ∑ ib : Fin 3, ∑ ic : Fin 3, w3L true ia ib ic * w3R true ja (ib + 2) (ic + 2)) ∧
    (∑ ia : Fin 3, ∑ ib : Fin 3, ∑ ic : Fin 3, w3L false ia ib ic * w3R false ia ib ic) = 3 ∧
    (∑ ia : Fin 3, ∑ ib : Fin 3, ∑ ic : Fin 3,
      w3L true ia ib ic * w3R true (ia + 2) (ib + 2) (ic + 2)) = -3 := by
  decide

private lemma fin3_add2_eq_iff : ∀ i j : Fin 3, (i + 2 = j) ↔ (i = j + 1) := by decide

/-- **HEADLINE THEOREM 1A (`exoticW3_ring_witness`):**
Over EVERY commutative ring `R`, the explicit `{-1, 0, +1}` width-3 tensor pair from
`19b-exotic-width3.json` matches all 6 premises of `{15, 19, 20, 27, 29, 30}` identically,
with closed contractions `Z₀ = 3`, `Z₁ = -3`, and target gap `Z₀ - Z₁ = 6`. -/
theorem exoticW3_ring_witness (R : Type) [CommRing R] :
    (∀ ja jb jc, w3Prem15 (R := R) false ja jb jc = w3Prem15 (R := R) true ja jb jc) ∧
    (∀ ia ib jc, w3Prem19 (R := R) false ia ib jc = w3Prem19 (R := R) true ia ib jc) ∧
    (∀ ja jb ic, w3Prem20 (R := R) false ja jb ic = w3Prem20 (R := R) true ja jb ic) ∧
    (∀ ic jc, w3Prem27 (R := R) false ic jc = w3Prem27 (R := R) true ic jc) ∧
    (∀ ib jb, w3Prem29 (R := R) false ib jb = w3Prem29 (R := R) true ib jb) ∧
    (∀ ia ja, w3Prem30 (R := R) false ia ja = w3Prem30 (R := R) true ia ja) ∧
    w3Target31 (R := R) false = 3 ∧
    w3Target31 (R := R) true = -3 ∧
    w3Target31 (R := R) false - w3Target31 (R := R) true = 6 := by
  obtain ⟨hC15, hC19, hC20, hC27, hC29, hC30, hCZ0, hCZ1⟩ := w3_collapsed_int_valid
  have hM_sum_r : ∀ (w : Bool) (k : Fin 3) (i : Fin 3) (f : Fin 3 → R),
      (∑ j : Fin 3, (w3M w k i j : R) * f j) = (if w then (if k = 0 then (1 : R) else -1) * f (i + 2) else f i) := by
    intro w k i f; cases w
    · simp only [w3M, Bool.false_eq_true, ↓reduceIte]; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [w3M, ↓reduceIte]; rw [Finset.sum_eq_single (i + 2)]
      · simp only [↓reduceIte]; split_ifs <;> simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hM_sum_l : ∀ (w : Bool) (k : Fin 3) (j : Fin 3) (f : Fin 3 → R),
      (∑ i : Fin 3, (w3M w k i j : R) * f i) = (if w then (if k = 0 then (1 : R) else -1) * f (j + 1) else f j) := by
    intro w k j f; cases w
    · simp only [w3M, Bool.false_eq_true, ↓reduceIte]; rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [w3M, ↓reduceIte]; rw [Finset.sum_eq_single (j + 1)]
      · have heq : j + 1 + 2 = j := by fin_cases j <;> decide
        simp only [heq, ↓reduceIte]; split_ifs <;> simp
      · intro i _ hi; simp [show i + 2 ≠ j from fun h => hi ((fin3_add2_eq_iff i j).mp h)]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hZ_red : ∀ w : Bool, w3Target31 (R := R) w =
      ((∑ ia : Fin 3, ∑ ib : Fin 3, ∑ ic : Fin 3,
        w3L w ia ib ic * w3R w (if w then ia + 2 else ia) (if w then ib + 2 else ib) (if w then ic + 2 else ic) : ℤ) : R) := by
    intro w; unfold w3Target31
    calc ∑ ia : Fin 3, ∑ ja : Fin 3, ∑ ib : Fin 3, ∑ jb : Fin 3, ∑ ic : Fin 3, ∑ jc : Fin 3,
            (w3L w ia ib ic : R) * (w3M w 0 ia ja : R) * (w3M w 1 ib jb : R) * (w3M w 2 ic jc : R) * (w3R w ja jb jc : R)
        = ∑ ia : Fin 3, ∑ ib : Fin 3, ∑ ic : Fin 3, (w3L w ia ib ic : R) *
            (∑ ja : Fin 3, (w3M w 0 ia ja : R) * (∑ jb : Fin 3, (w3M w 1 ib jb : R) * (∑ jc : Fin 3, (w3M w 2 ic jc : R) * (w3R w ja jb jc : R)))) := by
            apply Finset.sum_congr rfl; intro ia _; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ib _
            conv_lhs => arg 2; ext ja; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ic _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ja _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro jb _
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro jc _; ring
      _ = _ := by cases w <;> simp [hM_sum_r]
  have hZ0 : w3Target31 (R := R) false = 3 := by rw [hZ_red false]; simp only [Bool.false_eq_true, ↓reduceIte, hCZ0]; norm_num
  have hZ1 : w3Target31 (R := R) true = -3 := by rw [hZ_red true]; simp only [↓reduceIte, hCZ1]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hZ0, hZ1, by rw [hZ0, hZ1]; ring⟩
  · intro ja jb jc
    have h15 : ∀ w : Bool, w3Prem15 (R := R) w ja jb jc =
        (w3L w (if w then ja + 1 else ja) (if w then jb + 1 else jb) (if w then jc + 1 else jc) : R) := by
      intro w; unfold w3Prem15
      calc ∑ ia : Fin 3, ∑ ib : Fin 3, ∑ ic : Fin 3, (w3L w ia ib ic : R) * (w3M w 0 ia ja : R) * (w3M w 1 ib jb : R) * (w3M w 2 ic jc : R)
          = ∑ ia : Fin 3, (w3M w 0 ia ja : R) * (∑ ib : Fin 3, (w3M w 1 ib jb : R) * (∑ ic : Fin 3, (w3M w 2 ic jc : R) * (w3L w ia ib ic : R))) := by
              apply Finset.sum_congr rfl; intro ia _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ib _
              rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro ic _; ring
        _ = _ := by simp only [hM_sum_l]; cases w <;> simp
    rw [h15 false, h15 true]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (Int.cast (R := R)) (hC15 ja jb jc)
  · intro ia ib jc
    have h19 : ∀ w : Bool, w3Prem19 (R := R) w ia ib jc = ((if w then -w3R w (ia + 2) (ib + 2) jc else w3R w ia ib jc : ℤ) : R) := by
      intro w; unfold w3Prem19
      calc ∑ ja : Fin 3, ∑ jb : Fin 3, (w3M w 0 ia ja : R) * (w3M w 1 ib jb : R) * (w3R w ja jb jc : R)
          = ∑ ja : Fin 3, (w3M w 0 ia ja : R) * (∑ jb : Fin 3, (w3M w 1 ib jb : R) * (w3R w ja jb jc : R)) := by
              apply Finset.sum_congr rfl; intro ja _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro jb _; ring
        _ = _ := by simp only [hM_sum_r]; cases w <;> simp
    rw [h19 false, h19 true]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (Int.cast (R := R)) (hC19 ia ib jc)
  · intro ja jb ic
    have h20 : ∀ w : Bool, w3Prem20 (R := R) w ja jb ic = ((if w then -w3R w ja jb (ic + 2) else w3R w ja jb ic : ℤ) : R) := by
      intro w; unfold w3Prem20; rw [hM_sum_r]; cases w <;> simp
    rw [h20 false, h20 true]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (Int.cast (R := R)) (hC20 ja jb ic)
  · intro ic jc
    have h27 : ∀ w : Bool, w3Prem27 (R := R) w ic jc =
        ((∑ ia : Fin 3, ∑ ib : Fin 3, if w then -(w3L w ia ib ic * w3R w (ia + 2) (ib + 2) jc) else w3L w ia ib ic * w3R w ia ib jc : ℤ) : R) := by
      intro w; unfold w3Prem27
      calc ∑ ia : Fin 3, ∑ ja : Fin 3, ∑ ib : Fin 3, ∑ jb : Fin 3, (w3L w ia ib ic : R) * (w3M w 0 ia ja : R) * (w3M w 1 ib jb : R) * (w3R w ja jb jc : R)
          = ∑ ia : Fin 3, ∑ ib : Fin 3, (w3L w ia ib ic : R) * (∑ ja : Fin 3, (w3M w 0 ia ja : R) * (∑ jb : Fin 3, (w3M w 1 ib jb : R) * (w3R w ja jb jc : R))) := by
              apply Finset.sum_congr rfl; intro ia _; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ib _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ja _; rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro jb _; ring
        _ = _ := by simp only [hM_sum_r, Int.cast_sum]; apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ib _; cases w <;> simp
    rw [h27 false, h27 true]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (Int.cast (R := R)) (hC27 ic jc)
  · intro ib jb
    have h29 : ∀ w : Bool, w3Prem29 (R := R) w ib jb =
        ((∑ ia : Fin 3, ∑ ic : Fin 3, if w then -(w3L w ia ib ic * w3R w (ia + 2) jb (ic + 2)) else w3L w ia ib ic * w3R w ia jb ic : ℤ) : R) := by
      intro w; unfold w3Prem29
      calc ∑ ia : Fin 3, ∑ ja : Fin 3, ∑ ic : Fin 3, ∑ jc : Fin 3, (w3L w ia ib ic : R) * (w3M w 0 ia ja : R) * (w3M w 2 ic jc : R) * (w3R w ja jb jc : R)
          = ∑ ia : Fin 3, ∑ ic : Fin 3, (w3L w ia ib ic : R) * (∑ ja : Fin 3, (w3M w 0 ia ja : R) * (∑ jc : Fin 3, (w3M w 2 ic jc : R) * (w3R w ja jb jc : R))) := by
              apply Finset.sum_congr rfl; intro ia _; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ic _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ja _; rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro jc _; ring
        _ = _ := by simp only [hM_sum_r, Int.cast_sum]; apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ic _; cases w <;> simp
    rw [h29 false, h29 true]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (Int.cast (R := R)) (hC29 ib jb)
  · intro ia ja
    have h30 : ∀ w : Bool, w3Prem30 (R := R) w ia ja =
        ((∑ ib : Fin 3, ∑ ic : Fin 3, if w then w3L w ia ib ic * w3R w ja (ib + 2) (ic + 2) else w3L w ia ib ic * w3R w ja ib ic : ℤ) : R) := by
      intro w; unfold w3Prem30
      calc ∑ ib : Fin 3, ∑ jb : Fin 3, ∑ ic : Fin 3, ∑ jc : Fin 3, (w3L w ia ib ic : R) * (w3M w 1 ib jb : R) * (w3M w 2 ic jc : R) * (w3R w ja jb jc : R)
          = ∑ ib : Fin 3, ∑ ic : Fin 3, (w3L w ia ib ic : R) * (∑ jb : Fin 3, (w3M w 1 ib jb : R) * (∑ jc : Fin 3, (w3M w 2 ic jc : R) * (w3R w ja jb jc : R))) := by
              apply Finset.sum_congr rfl; intro ib _; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ic _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro jb _; rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro jc _; ring
        _ = _ := by simp only [hM_sum_r, Int.cast_sum]; apply Finset.sum_congr rfl; intro ib _; apply Finset.sum_congr rfl; intro ic _; cases w <;> simp
    rw [h30 false, h30 true]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (Int.cast (R := R)) (hC30 ia ja)

theorem exoticW3_int_witness :
    (∀ ja jb jc, w3Prem15 (R := ℤ) false ja jb jc = w3Prem15 (R := ℤ) true ja jb jc) ∧
    (∀ ia ib jc, w3Prem19 (R := ℤ) false ia ib jc = w3Prem19 (R := ℤ) true ia ib jc) ∧
    (∀ ja jb ic, w3Prem20 (R := ℤ) false ja jb ic = w3Prem20 (R := ℤ) true ja jb ic) ∧
    (∀ ic jc, w3Prem27 (R := ℤ) false ic jc = w3Prem27 (R := ℤ) true ic jc) ∧
    (∀ ib jb, w3Prem29 (R := ℤ) false ib jb = w3Prem29 (R := ℤ) true ib jb) ∧
    (∀ ia ja, w3Prem30 (R := ℤ) false ia ja = w3Prem30 (R := ℤ) true ia ja) ∧
    w3Target31 (R := ℤ) false = 3 ∧ w3Target31 (R := ℤ) true = -3 ∧
    w3Target31 (R := ℤ) false ≠ w3Target31 (R := ℤ) true := by
  obtain ⟨h15, h19, h20, h27, h29, h30, hZ0, hZ1, _⟩ := exoticW3_ring_witness ℤ
  exact ⟨h15, h19, h20, h27, h29, h30, hZ0, hZ1, by rw [hZ0, hZ1]; decide⟩

theorem exoticW3_rat_witness :
    (∀ ja jb jc, w3Prem15 (R := ℚ) false ja jb jc = w3Prem15 (R := ℚ) true ja jb jc) ∧
    (∀ ia ib jc, w3Prem19 (R := ℚ) false ia ib jc = w3Prem19 (R := ℚ) true ia ib jc) ∧
    (∀ ja jb ic, w3Prem20 (R := ℚ) false ja jb ic = w3Prem20 (R := ℚ) true ja jb ic) ∧
    (∀ ic jc, w3Prem27 (R := ℚ) false ic jc = w3Prem27 (R := ℚ) true ic jc) ∧
    (∀ ib jb, w3Prem29 (R := ℚ) false ib jb = w3Prem29 (R := ℚ) true ib jb) ∧
    (∀ ia ja, w3Prem30 (R := ℚ) false ia ja = w3Prem30 (R := ℚ) true ia ja) ∧
    w3Target31 (R := ℚ) false = 3 ∧ w3Target31 (R := ℚ) true = -3 ∧
    w3Target31 (R := ℚ) false ≠ w3Target31 (R := ℚ) true := by
  obtain ⟨h15, h19, h20, h27, h29, h30, hZ0, hZ1, _⟩ := exoticW3_ring_witness ℚ
  exact ⟨h15, h19, h20, h27, h29, h30, hZ0, hZ1, by rw [hZ0, hZ1]; norm_num⟩

def w3T {K : Type} [Field K] (world : Bool) :
    ∀ e : Fin 5, HNTensorK K (fun _ : Fin 6 => Fin 3) (theta222Inc e) := fun e y =>
  match e with
  | 0 => (w3L world (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) (y ⟨2, by decide⟩) : K)
  | 1 => (w3R world (y ⟨3, by decide⟩) (y ⟨4, by decide⟩) (y ⟨5, by decide⟩) : K)
  | 2 => (w3M world 0 (y ⟨0, by decide⟩) (y ⟨3, by decide⟩) : K)
  | 3 => (w3M world 1 (y ⟨1, by decide⟩) (y ⟨4, by decide⟩) : K)
  | 4 => (w3M world 2 (y ⟨2, by decide⟩) (y ⟨5, by decide⟩) : K)

/-- **HEADLINE THEOREM 1B (`exoticW3_twinLE_three`):**
Over EVERY field `K` with `(6 : K) ≠ 0` (in particular `ℚ`, `ℝ`, `ℂ`, and every `[CharZero K]`),
the exotic menu `{15, 19, 20, 27, 29, 30}` (`exoticPrem`) is separated at uniform wire width `3`
with targets `Z₀ = 3` and `Z₁ = -3` (gap `6`). -/
theorem exoticW3_twinLE_three {K : Type} [Field K] (h6 : (6 : K) ≠ 0) :
    TwinLE K theta222Inc exoticPrem 3 ∧
    ¬ HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc exoticPrem) := by
  obtain ⟨h15, h19, h20, h27, h29, h30, _, _, hGap⟩ := exoticW3_ring_witness K
  have hTwin : TwinLE K theta222Inc exoticPrem 3 := by
    refine ⟨fun _ => Fin 3, inferInstance, inferInstance, fun _ => by simp,
      w3T false, w3T true, ?_, ?_⟩
    · intro S hS
      simp only [exoticPrem, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · funext x; rw [theta222_eval_29, theta222_eval_29]; exact h15 _ _ _
      · funext x; rw [theta222_eval_14, theta222_eval_14]; exact h19 _ _ _
      · funext x; rw [theta222_eval_18, theta222_eval_18]; exact h20 _ _ _
      · funext x; rw [theta222_eval_15, theta222_eval_15]; exact h27 _ _
      · funext x; rw [theta222_eval_23, theta222_eval_23]; exact h29 _ _
      · funext x; rw [theta222_eval_27, theta222_eval_27]; exact h30 _ _
    · intro hEq
      have hval := congrFun hEq emptyLegAssign
      rw [theta222_eval_full, theta222_eval_full] at hval
      have h0 : w3Target31 (R := K) false - w3Target31 (R := K) true = 0 := sub_eq_zero.mpr hval
      rw [hGap] at h0; exact h6 h0
  refine ⟨hTwin, fun hEnt => ?_⟩
  rw [hyperTNEntailsK_exactPremSet_iff] at hEnt
  rcases hTwin with ⟨Dom, _, _, _, T₀, T₁, hPrem, hSep⟩
  exact hSep (hEnt Dom T₀ T₁ hPrem)

end ExoticWidth3Witness

/-! ==========================================================================
## Part 2 — Algebraic `d ≥ 3` Invertible Lower Bound for Exotic `{15, 19, 20, 27, 29, 30}`
========================================================================== -/

section ExoticInvertibleLowerBound

private lemma matrix_fin2_sq_eq {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

private def trilinPhi {K : Type} [Field K] (L₁ R₁ : Fin 2 × Fin 2 × Fin 2 → K)
    (P Q S : Matrix (Fin 2) (Fin 2) K) : K :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2, ∑ c' : Fin 2,
    L₁ (a, b, c) * P a a' * Q b b' * S c c' * R₁ (a', b', c')

private lemma trilinPhi_sub_left {K : Type} [Field K] (L₁ R₁ : Fin 2 × Fin 2 × Fin 2 → K)
    (P₁ P₂ Q S : Matrix (Fin 2) (Fin 2) K) :
    trilinPhi L₁ R₁ (P₁ - P₂) Q S = trilinPhi L₁ R₁ P₁ Q S - trilinPhi L₁ R₁ P₂ Q S := by
  unfold trilinPhi; simp_rw [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma trilinPhi_smul_left {K : Type} [Field K] (L₁ R₁ : Fin 2 × Fin 2 × Fin 2 → K)
    (r : K) (P Q S : Matrix (Fin 2) (Fin 2) K) :
    trilinPhi L₁ R₁ (r • P) Q S = r * trilinPhi L₁ R₁ P Q S := by
  unfold trilinPhi; simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  repeat (apply Finset.sum_congr rfl; intro _ _)
  ring

private lemma trilinPhi_sub_mid {K : Type} [Field K] (L₁ R₁ : Fin 2 × Fin 2 × Fin 2 → K)
    (P Q₁ Q₂ S : Matrix (Fin 2) (Fin 2) K) :
    trilinPhi L₁ R₁ P (Q₁ - Q₂) S = trilinPhi L₁ R₁ P Q₁ S - trilinPhi L₁ R₁ P Q₂ S := by
  unfold trilinPhi; simp_rw [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma trilinPhi_smul_mid {K : Type} [Field K] (L₁ R₁ : Fin 2 × Fin 2 × Fin 2 → K)
    (r : K) (P Q S : Matrix (Fin 2) (Fin 2) K) :
    trilinPhi L₁ R₁ P (r • Q) S = r * trilinPhi L₁ R₁ P Q S := by
  unfold trilinPhi; simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  repeat (apply Finset.sum_congr rfl; intro _ _)
  ring

private lemma trilinPhi_sub_right {K : Type} [Field K] (L₁ R₁ : Fin 2 × Fin 2 × Fin 2 → K)
    (P Q S₁ S₂ : Matrix (Fin 2) (Fin 2) K) :
    trilinPhi L₁ R₁ P Q (S₁ - S₂) = trilinPhi L₁ R₁ P Q S₁ - trilinPhi L₁ R₁ P Q S₂ := by
  unfold trilinPhi; simp_rw [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma trilinPhi_smul_right {K : Type} [Field K] (L₁ R₁ : Fin 2 × Fin 2 × Fin 2 → K)
    (r : K) (P Q S : Matrix (Fin 2) (Fin 2) K) :
    trilinPhi L₁ R₁ P Q (r • S) = r * trilinPhi L₁ R₁ P Q S := by
  unfold trilinPhi; simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  repeat (apply Finset.sum_congr rfl; intro _ _)
  ring

/-- **Core Algebraic Theorem (`exotic_functional_d2_eq`):**
Over EVERY field `K` (arbitrary characteristic, zero `Analysis`!), if `U, V, W` are `2 × 2`
matrices with `U.det ≠ 0` and the trilinear functional `Φ(P, Q, S) = L₁ (P ⊗ Q ⊗ S) R₁`
satisfies the four identities from `{15, 19, 20, 27, 29, 30}`, then `Φ(U, V, W²) = Φ(U, V, W)`! -/
theorem exotic_functional_d2_eq {K : Type} [Field K]
    (L₁ R₁ : Fin 2 × Fin 2 × Fin 2 → K)
    (U V W : Matrix (Fin 2) (Fin 2) K)
    (hdU : U.det ≠ 0)
    (hStar : ∀ P Q S, trilinPhi L₁ R₁ (P * U) (Q * V) S = trilinPhi L₁ R₁ P Q (S * W))
    (h27 : ∀ S, trilinPhi L₁ R₁ U V (W * S * W) = trilinPhi L₁ R₁ U V S)
    (h29 : ∀ Q, trilinPhi L₁ R₁ U (V * Q) (W * W) = trilinPhi L₁ R₁ U Q W)
    (h30 : ∀ P, trilinPhi L₁ R₁ (U * P) V (W * W) = trilinPhi L₁ R₁ P V W) :
    trilinPhi L₁ R₁ U V (W * W) = trilinPhi L₁ R₁ U V W := by
  set tU := U.trace; set dU := U.det
  set tV := V.trace; set dV := V.det
  set tW := W.trace; set dW := W.det
  have hU2 : U * U = tU • U - dU • (1 : Matrix (Fin 2) (Fin 2) K) := matrix_fin2_sq_eq U
  have hV2 : V * V = tV • V - dV • (1 : Matrix (Fin 2) (Fin 2) K) := matrix_fin2_sq_eq V
  have hW2 : W * W = tW • W - dW • (1 : Matrix (Fin 2) (Fin 2) K) := matrix_fin2_sq_eq W
  have hU3 : U * U * U = tU • (U * U) - dU • U := by
    calc U * U * U = (tU • U - dU • (1 : Matrix (Fin 2) (Fin 2) K)) * U := by rw [hU2]
      _ = tU • (U * U) - dU • U := by simp [sub_mul]
  have hV3 : V * V * V = tV • (V * V) - dV • V := by
    calc V * V * V = (tV • V - dV • (1 : Matrix (Fin 2) (Fin 2) K)) * V := by rw [hV2]
      _ = tV • (V * V) - dV • V := by simp [sub_mul]
  have hW3 : W * W * W = tW • (W * W) - dW • W := by
    calc W * W * W = (tW • W - dW • (1 : Matrix (Fin 2) (Fin 2) K)) * W := by rw [hW2]
      _ = tW • (W * W) - dW • W := by simp [sub_mul]
  have hU4 : U * U * U * U = (tU ^ 2 - dU) • (U * U) - (tU * dU) • U := by
    calc U * U * U * U = (tU • (U * U) - dU • U) * U := by rw [hU3]
      _ = tU • (U * U * U) - dU • (U * U) := by simp [sub_mul]
      _ = tU • (tU • (U * U) - dU • U) - dU • (U * U) := by rw [hU3]
      _ = (tU ^ 2 - dU) • (U * U) - (tU * dU) • U := by ext i j; simp [pow_two]; ring
  have hV4 : V * V * V * V = (tV ^ 2 - dV) • (V * V) - (tV * dV) • V := by
    calc V * V * V * V = (tV • (V * V) - dV • V) * V := by rw [hV3]
      _ = tV • (V * V * V) - dV • (V * V) := by simp [sub_mul]
      _ = tV • (tV • (V * V) - dV • V) - dV • (V * V) := by rw [hV3]
      _ = (tV ^ 2 - dV) • (V * V) - (tV * dV) • V := by ext i j; simp [pow_two]; ring
  have hW4 : W * W * W * W = tW • (W * W * W) - dW • (W * W) := by
    calc W * W * W * W = (tW • (W * W) - dW • W) * W := by rw [hW3]
      _ = tW • (W * W * W) - dW • (W * W) := by simp [sub_mul]
  set x0 := trilinPhi L₁ R₁ U V W
  set xu := trilinPhi L₁ R₁ (U * U) V W
  set xv := trilinPhi L₁ R₁ U (V * V) W
  set xuv := trilinPhi L₁ R₁ U V (W * W)
  have hxuv_eq : trilinPhi L₁ R₁ (U * U) (V * V) W = xuv := hStar U V W
  have hW3_val : trilinPhi L₁ R₁ U V (W * W * W) = x0 := h27 W
  have hW4_val : trilinPhi L₁ R₁ U V (W * W * W * W) = xuv := by
    have h := h27 (W * W); simpa [Matrix.mul_assoc] using h
  have eqW1 : x0 = tW * xuv - dW * x0 := by
    calc x0 = trilinPhi L₁ R₁ U V (W * W * W) := hW3_val.symm
      _ = trilinPhi L₁ R₁ U V (tW • (W * W) - dW • W) := by rw [hW3]
      _ = tW * xuv - dW * x0 := by rw [trilinPhi_sub_right, trilinPhi_smul_right, trilinPhi_smul_right]
  have eqW2 : xuv = tW * x0 - dW * xuv := by
    calc xuv = trilinPhi L₁ R₁ U V (W * W * W * W) := hW4_val.symm
      _ = trilinPhi L₁ R₁ U V (tW • (W * W * W) - dW • (W * W)) := by rw [hW4]
      _ = tW * x0 - dW * xuv := by rw [trilinPhi_sub_right, trilinPhi_smul_right, trilinPhi_smul_right, hW3_val]
  by_cases h1 : 1 + dW + tW ≠ 0
  · have hmul : (1 + dW + tW) * (xuv - x0) = 0 := by linear_combination eqW2 - eqW1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1)
  push Not at h1
  have hV29 : trilinPhi L₁ R₁ (U * U) (V * V * V) W = x0 :=
    (hStar U (V * V) W).trans (h29 V)
  have he1 : tV * xuv - dV * xu - x0 = 0 := by
    have hred : trilinPhi L₁ R₁ (U * U) (V * V * V) W = tV * xuv - dV * xu := by
      rw [hV3, trilinPhi_sub_mid, trilinPhi_smul_mid, trilinPhi_smul_mid, hxuv_eq]
    linear_combination hV29 - hred
  have he4 : xv - tV * x0 + dV * xuv = 0 := by
    have hV29_2 : trilinPhi L₁ R₁ (U * U) (V * V * V * V) W = xv := by
      calc trilinPhi L₁ R₁ (U * U) (V * V * V * V) W = trilinPhi L₁ R₁ U (V * V * V) (W * W) := hStar U (V * V * V) W
        _ = xv := by have := h29 (V * V); simpa [Matrix.mul_assoc] using this
    have hV4_alt : V * V * V * V = tV • (V * V * V) - dV • (V * V) := by
      calc V * V * V * V = (tV • (V * V) - dV • V) * V := by rw [hV3]
        _ = tV • (V * V * V) - dV • (V * V) := by simp [sub_mul]
    have hred : trilinPhi L₁ R₁ (U * U) (V * V * V * V) W = tV * x0 - dV * xuv := by
      rw [hV4_alt, trilinPhi_sub_mid, trilinPhi_smul_mid, trilinPhi_smul_mid, hV29, hxuv_eq]
    linear_combination hV29_2.symm.trans hred
  have hU30 : trilinPhi L₁ R₁ (U * U * U) (V * V) W = x0 :=
    (hStar (U * U) V W).trans (h30 U)
  have he3 : tU * xuv - dU * xv - x0 = 0 := by
    have hred : trilinPhi L₁ R₁ (U * U * U) (V * V) W = tU * xuv - dU * xv := by
      rw [hU3, trilinPhi_sub_left, trilinPhi_smul_left, trilinPhi_smul_left, hxuv_eq]
    linear_combination hU30 - hred
  have he2 : xu - tU * x0 + dU * xuv = 0 := by
    have hU30_2 : trilinPhi L₁ R₁ (U * U * U * U) (V * V) W = xu := by
      calc trilinPhi L₁ R₁ (U * U * U * U) (V * V) W = trilinPhi L₁ R₁ (U * U * U) V (W * W) := hStar (U * U * U) V W
        _ = xu := by have := h30 (U * U); simpa [Matrix.mul_assoc] using this
    have hU4_alt : U * U * U * U = tU • (U * U * U) - dU • (U * U) := by
      calc U * U * U * U = (tU • (U * U) - dU • U) * U := by rw [hU3]
        _ = tU • (U * U * U) - dU • (U * U) := by simp [sub_mul]
    have hred : trilinPhi L₁ R₁ (U * U * U * U) (V * V) W = tU * x0 - dU * xuv := by
      rw [hU4_alt, trilinPhi_sub_left, trilinPhi_smul_left, trilinPhi_smul_left, hU30, hxuv_eq]
    linear_combination hU30_2.symm.trans hred
  have hR2_raw : tU * tV * xuv - dV * tU * xu - dU * tV * xv + (dU * dV - 1) * x0 = 0 := by
    have hval : trilinPhi L₁ R₁ (U * U * U) (V * V * V) W = x0 :=
      (hStar (U * U) (V * V) W).trans ((hStar U V (W * W)).trans hW3_val)
    have hred : trilinPhi L₁ R₁ (U * U * U) (V * V * V) W =
        tU * tV * xuv - dV * tU * xu - dU * tV * xv + dU * dV * x0 := by
      rw [hU3, hV3, trilinPhi_sub_left, trilinPhi_smul_left, trilinPhi_smul_left,
        trilinPhi_sub_mid, trilinPhi_smul_mid, trilinPhi_smul_mid,
        trilinPhi_sub_mid, trilinPhi_smul_mid, trilinPhi_smul_mid, hxuv_eq]; ring
    linear_combination hval - hred
  have hR2 : tU * tV * xuv - (tU + tV + dU * dV - 1) * x0 = 0 := by
    linear_combination -hR2_raw + tU * he1 + tV * he3
  have hR3_raw :
      ((tU ^ 2 - dU) * (tV ^ 2 - dV) - 1) * xuv - tV * dV * (tU ^ 2 - dU) * xu -
        tU * dU * (tV ^ 2 - dV) * xv + tU * tV * dU * dV * x0 = 0 := by
    have hval : trilinPhi L₁ R₁ (U * U * U * U) (V * V * V * V) W = xuv :=
      (hStar (U * U * U) (V * V * V) W).trans
        ((hStar (U * U) (V * V) (W * W)).trans ((hStar U V (W * W * W)).trans hW4_val))
    have hred : trilinPhi L₁ R₁ (U * U * U * U) (V * V * V * V) W =
        (tU ^ 2 - dU) * (tV ^ 2 - dV) * xuv - tV * dV * (tU ^ 2 - dU) * xu -
          tU * dU * (tV ^ 2 - dV) * xv + tU * tV * dU * dV * x0 := by
      rw [hU4, hV4, trilinPhi_sub_left, trilinPhi_smul_left, trilinPhi_smul_left,
        trilinPhi_sub_mid, trilinPhi_smul_mid, trilinPhi_smul_mid,
        trilinPhi_sub_mid, trilinPhi_smul_mid, trilinPhi_smul_mid, hxuv_eq]; ring
    linear_combination hval - hred
  have hL_mul : (dU * dV + (1 + tU) * (1 + tV)) * (xuv - x0) = 0 := by
    linear_combination (he1 + dV * he2) + (he3 + dU * he4) + hR2 -
      (hR3_raw - tV * (tU ^ 2 - dU) * he1 - tU * (tV ^ 2 - dV) * he3 + tU * tV * hR2)
  by_cases h2 : 1 + dW ≠ 0
  · have hsum : xuv + x0 = 0 := by
      have hmul : (1 + dW) * (xuv + x0) = 0 := by linear_combination eqW1 + xuv * h1
      exact (mul_eq_zero.mp hmul).resolve_left h2
    by_cases hL : dU * dV + (1 + tU) * (1 + tV) ≠ 0
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hL_mul).resolve_left hL)
    · push Not at hL
      have h2x0 : 2 * x0 = 0 := by linear_combination hR2 + x0 * hL - tU * tV * hsum
      exact sub_eq_zero.mp (by linear_combination hsum - h2x0)
  · push Not at h2
    have hdW_eq : dW = -1 := by linear_combination h2
    have htW_eq : tW = 0 := by linear_combination h1 - h2
    have hWsq1 : W * W = 1 := by rw [hW2, htW_eq, hdW_eq]; ext i j; simp
    have hWcube : W * W * W = W := by rw [hWsq1, Matrix.one_mul]
    have hR4_raw :
        (tU ^ 2 - dU) * tV * xuv - dV * (tU ^ 2 - dU) * xu -
          tU * dU * tV * xv + tU * dU * dV * x0 - xu = 0 := by
      have hval : trilinPhi L₁ R₁ (U * U * U * U) (V * V * V) W = xu := by
        calc trilinPhi L₁ R₁ (U * U * U * U) (V * V * V) W
            = trilinPhi L₁ R₁ (U * U * U) (V * V) (W * W) := hStar (U * U * U) (V * V) W
          _ = trilinPhi L₁ R₁ (U * U) V (W * W * W) := hStar (U * U) V (W * W)
          _ = xu := by rw [hWcube]
      have hred : trilinPhi L₁ R₁ (U * U * U * U) (V * V * V) W =
          (tU ^ 2 - dU) * tV * xuv - dV * (tU ^ 2 - dU) * xu -
            tU * dU * tV * xv + tU * dU * dV * x0 := by
        rw [hU4, hV3, trilinPhi_sub_left, trilinPhi_smul_left, trilinPhi_smul_left,
          trilinPhi_sub_mid, trilinPhi_smul_mid, trilinPhi_smul_mid,
          trilinPhi_sub_mid, trilinPhi_smul_mid, trilinPhi_smul_mid, hxuv_eq]; ring
      linear_combination hval - hred
    have hdU_mul : dU * (xuv - x0) = 0 := by
      linear_combination hR4_raw - (tU ^ 2 - dU) * he1 - tU * tV * he3 + he2 + tU * hR2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdU_mul).resolve_left hdU)

/-- Pad a square matrix on `α` (`card α ≤ 2`) to `Fin 2 × Fin 2` by placing `1` on unused diagonal entries. -/
private noncomputable def padMat2 {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    (M : Matrix α α K) : Matrix (Fin 2) (Fin 2) K :=
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  fun i j =>
    if hi : i.val < Fintype.card α then
      if hj : j.val < Fintype.card α then M (e.symm ⟨i.val, hi⟩) (e.symm ⟨j.val, hj⟩) else 0
    else if i = j then 1 else 0

private lemma sum_pad_fin2 {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ 2) (f : Fin 2 → K) (g : α → K)
    (hlt : ∀ i : Fin 2, (hi : i.val < Fintype.card α) → f i = g ((Fintype.equivFin α).symm ⟨i.val, hi⟩))
    (hge : ∀ i : Fin 2, ¬ i.val < Fintype.card α → f i = 0) :
    (∑ i : Fin 2, f i) = ∑ x : α, g x := by
  rw [← Equiv.sum_comp (Fintype.equivFin α).symm]
  calc ∑ i : Fin 2, f i
      = ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i.val < Fintype.card α), f i := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi; exact hge i (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    _ = ∑ k : Fin (Fintype.card α), g ((Fintype.equivFin α).symm k) := by
          refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.2 hcard⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
            (fun i hi => hlt i (Finset.mem_filter.mp hi).2)

private lemma padMat2_mul {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ 2) (M N : Matrix α α K) :
    padMat2 (M * N) = padMat2 M * padMat2 N := by
  ext i j
  rw [Matrix.mul_apply]
  change (if hi : i.val < Fintype.card α then
      if hj : j.val < Fintype.card α then (M * N) ((Fintype.equivFin α).symm ⟨i.val, hi⟩) ((Fintype.equivFin α).symm ⟨j.val, hj⟩) else 0
    else if i = j then 1 else 0) =
    ∑ k : Fin 2, padMat2 M i k * padMat2 N k j
  by_cases hi : i.val < Fintype.card α
  · by_cases hj : j.val < Fintype.card α
    · simp only [hi, hj, ↓reduceDIte, Matrix.mul_apply]
      symm
      exact sum_pad_fin2 hcard _ _
        (fun k hk => by simp [padMat2, hi, hj, hk])
        (fun k hk => by simp [padMat2, hi, hk])
    · simp only [hi, hj, ↓reduceDIte]
      symm; apply Finset.sum_eq_zero; intro k _
      by_cases hk : k.val < Fintype.card α <;> simp [padMat2, hi, hj, hk]
  · by_cases hj : j.val < Fintype.card α
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hi, hij, ↓reduceDIte, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro k _
      by_cases hk : k.val < Fintype.card α
      · have hik : i ≠ k := fun h => hi (h ▸ hk)
        simp [padMat2, hi, hk, hik]
      · have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [padMat2, hk, hkj]
    · simp only [hi, ↓reduceDIte]
      symm; rw [Finset.sum_eq_single i]
      · simp [padMat2, hi]
      · intro k _ hki
        by_cases hk : k.val < Fintype.card α <;> simp [padMat2, hi, hk, hki.symm]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma padMat2_one {K α : Type} [Field K] [Fintype α] [DecidableEq α] :
    padMat2 (1 : Matrix α α K) = 1 := by
  ext i j
  simp only [padMat2, Matrix.one_apply]
  by_cases hi : i.val < Fintype.card α
  · by_cases hj : j.val < Fintype.card α
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (Fintype.equivFin α).symm ⟨i.val, hi⟩ ≠ (Fintype.equivFin α).symm ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val ((Fintype.equivFin α).symm.injective h)))
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
  · simp [hi]

private lemma padMat2_det_ne_zero {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ 2) {M : Matrix α α K} (hInv : MatInvertible M) :
    (padMat2 M).det ≠ 0 := by
  rcases hInv with ⟨N, hMN, _⟩
  intro h0
  have h1 : (padMat2 M * padMat2 N).det = 1 := by
    rw [← padMat2_mul hcard, hMN, padMat2_one, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Reduction from gauge-fixed exotic equations on `α₀ × α₁ × α₂` (`card ≤ 2`) to `exotic_functional_d2_eq` on `Fin 2`. -/
private lemma exotic_gaugeFixed_width_le_two {K α₀ α₁ α₂ : Type} [Field K]
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [DecidableEq α₀] [DecidableEq α₁] [DecidableEq α₂]
    (h0 : Fintype.card α₀ ≤ 2) (h1 : Fintype.card α₁ ≤ 2) (h2 : Fintype.card α₂ ≤ 2)
    (U₀ : Matrix α₀ α₀ K) (V₀ : Matrix α₁ α₁ K) (W₀ : Matrix α₂ α₂ K)
    (hInvU₀ : MatInvertible U₀)
    (L0 L1 R0g R1g : α₀ → α₁ → α₂ → K)
    (hL0 : ∀ a' b' c', L0 a' b' c' = ∑ a, ∑ b, ∑ c, L1 a b c * U₀ a a' * V₀ b b' * W₀ c c')
    (hR0_19 : ∀ a b c, R0g a b c = ∑ a', ∑ b', U₀ a a' * V₀ b b' * R1g a' b' c)
    (hR0_20 : ∀ a b c, R0g a b c = ∑ c', W₀ c c' * R1g a b c')
    (hM27 : ∀ ic c', (∑ a, ∑ b, L0 a b ic * R0g a b c') =
      ∑ a, ∑ b, ∑ a', ∑ b', L1 a b ic * U₀ a a' * V₀ b b' * R1g a' b' c')
    (hM29 : ∀ ib b', (∑ a, ∑ c, L0 a ib c * R0g a b' c) =
      ∑ a, ∑ c, ∑ a', ∑ c', L1 a ib c * U₀ a a' * W₀ c c' * R1g a' b' c')
    (hM30 : ∀ ia a', (∑ b, ∑ c, L0 ia b c * R0g a' b c) =
      ∑ b, ∑ c, ∑ b', ∑ c', L1 ia b c * V₀ b b' * W₀ c c' * R1g a' b' c') :
    (∑ a, ∑ b, ∑ c, L0 a b c * R0g a b c) =
      ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', L1 a b c * U₀ a a' * V₀ b b' * W₀ c c' * R1g a' b' c' := by
  let e0 := Fintype.equivFin α₀; let e1 := Fintype.equivFin α₁; let e2 := Fintype.equivFin α₂
  let pad3 (f : α₀ → α₁ → α₂ → K) : Fin 2 × Fin 2 × Fin 2 → K := fun ⟨a, b, c⟩ =>
    if ha : a.val < Fintype.card α₀ then
      if hb : b.val < Fintype.card α₁ then
        if hc : c.val < Fintype.card α₂ then
          f (e0.symm ⟨a.val, ha⟩) (e1.symm ⟨b.val, hb⟩) (e2.symm ⟨c.val, hc⟩)
        else 0
      else 0
    else 0
  let L0p := pad3 L0; let L1p := pad3 L1; let R0p := pad3 R0g; let R1p := pad3 R1g
  let U := padMat2 U₀; let V := padMat2 V₀; let W := padMat2 W₀
  have hpad_val : ∀ (f : α₀ → α₁ → α₂ → K) (a b c : Fin 2)
      (ha : a.val < Fintype.card α₀) (hb : b.val < Fintype.card α₁) (hc : c.val < Fintype.card α₂),
      pad3 f (a, b, c) = f (e0.symm ⟨a.val, ha⟩) (e1.symm ⟨b.val, hb⟩) (e2.symm ⟨c.val, hc⟩) := by
    intro f a b c ha hb hc; simp [pad3, ha, hb, hc]
  have hL0p : ∀ a' b' c' : Fin 2,
      L0p (a', b', c') = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, L1p (a, b, c) * U a a' * V b b' * W c c' := by
    intro a' b' c'
    by_cases ha' : a'.val < Fintype.card α₀
    · by_cases hb' : b'.val < Fintype.card α₁
      · by_cases hc' : c'.val < Fintype.card α₂
        · simp only [L0p, hpad_val L0 a' b' c' ha' hb' hc']; rw [hL0]; symm
          refine sum_pad_fin2 h0 _ _ (fun a ha => ?_) (fun a ha => by
            apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro c _; simp [L1p, pad3, ha])
          refine sum_pad_fin2 h1 _ _ (fun b hb => ?_) (fun b hb => by
            apply Finset.sum_eq_zero; intro c _; simp [L1p, pad3, hb])
          refine sum_pad_fin2 h2 _ _ (fun c hc => ?_) (fun c hc => by simp [L1p, pad3, hc])
          simp [L1p, pad3, U, V, W, padMat2, ha, hb, hc, ha', hb', hc', e0, e1, e2]
        · simp only [L0p, pad3, ha', hb', hc', ↓reduceDIte]; symm
          apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
          apply Finset.sum_eq_zero; intro c _
          by_cases hc : c.val < Fintype.card α₂ <;> simp [L1p, pad3, W, padMat2, hc, hc']
      · simp only [L0p, pad3, ha', hb', ↓reduceDIte]; symm
        apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
        apply Finset.sum_eq_zero; intro c _
        by_cases hb : b.val < Fintype.card α₁ <;> simp [L1p, pad3, V, padMat2, hb, hb']
    · simp only [L0p, pad3, ha', ↓reduceDIte]; symm
      apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      by_cases ha : a.val < Fintype.card α₀ <;> simp [L1p, pad3, U, padMat2, ha, ha']
  have hR0p_19 : ∀ a b c : Fin 2,
      R0p (a, b, c) = ∑ a' : Fin 2, ∑ b' : Fin 2, U a a' * V b b' * R1p (a', b', c) := by
    intro a b c
    by_cases ha : a.val < Fintype.card α₀
    · by_cases hb : b.val < Fintype.card α₁
      · by_cases hc : c.val < Fintype.card α₂
        · simp only [R0p, hpad_val R0g a b c ha hb hc]; rw [hR0_19]; symm
          refine sum_pad_fin2 h0 _ _ (fun a' ha' => ?_) (fun a' ha' => by
            apply Finset.sum_eq_zero; intro b' _; simp [R1p, pad3, ha'])
          refine sum_pad_fin2 h1 _ _ (fun b' hb' => ?_) (fun b' hb' => by simp [R1p, pad3, hb'])
          simp [R1p, pad3, U, V, padMat2, ha, hb, hc, ha', hb', e0, e1, e2]
        · simp only [R0p, pad3, ha, hb, hc, ↓reduceDIte]; symm
          apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro b' _; simp [R1p, pad3, hc]
      · simp only [R0p, pad3, ha, hb, ↓reduceDIte]; symm
        apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro b' _
        by_cases hb' : b'.val < Fintype.card α₁
        · simp [V, padMat2, hb, Ne.symm (show b' ≠ b from fun h => hb (h ▸ hb'))]
        · simp [R1p, pad3, hb']
    · simp only [R0p, pad3, ha, ↓reduceDIte]; symm
      apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro b' _
      by_cases ha' : a'.val < Fintype.card α₀
      · simp [U, padMat2, ha, Ne.symm (show a' ≠ a from fun h => ha (h ▸ ha'))]
      · simp [R1p, pad3, ha']
  have hR0p_20 : ∀ a b c : Fin 2,
      R0p (a, b, c) = ∑ c' : Fin 2, W c c' * R1p (a, b, c') := by
    intro a b c
    by_cases ha : a.val < Fintype.card α₀
    · by_cases hb : b.val < Fintype.card α₁
      · by_cases hc : c.val < Fintype.card α₂
        · simp only [R0p, hpad_val R0g a b c ha hb hc]; rw [hR0_20]; symm
          refine sum_pad_fin2 h2 _ _ (fun c' hc' => ?_) (fun c' hc' => by simp [R1p, pad3, hc'])
          simp [R1p, pad3, W, padMat2, ha, hb, hc, hc', e0, e1, e2]
        · simp only [R0p, pad3, ha, hb, hc, ↓reduceDIte]; symm
          apply Finset.sum_eq_zero; intro c' _
          by_cases hc' : c'.val < Fintype.card α₂
          · simp [W, padMat2, hc, Ne.symm (show c' ≠ c from fun h => hc (h ▸ hc'))]
          · simp [R1p, pad3, hc']
      · simp only [R0p, pad3, ha, hb, ↓reduceDIte]; symm; apply Finset.sum_eq_zero; intro c' _; simp [R1p, pad3, hb]
    · simp only [R0p, pad3, ha, ↓reduceDIte]; symm; apply Finset.sum_eq_zero; intro c' _; simp [R1p, pad3, ha]
  have hM27p : ∀ ic c' : Fin 2,
      (∑ a : Fin 2, ∑ b : Fin 2, L0p (a, b, ic) * R0p (a, b, c')) =
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2,
        L1p (a, b, ic) * U a a' * V b b' * R1p (a', b', c')) := by
    intro ic c'
    by_cases hic : ic.val < Fintype.card α₂
    · by_cases hc' : c'.val < Fintype.card α₂
      · rw [sum_pad_fin2 h0 _ (fun a => ∑ b, L0 a b (e2.symm ⟨ic.val, hic⟩) * R0g a b (e2.symm ⟨c'.val, hc'⟩))
          (fun a ha => sum_pad_fin2 h1 _ _ (fun b hb => by simp [L0p, R0p, pad3, ha, hb, hic, hc', e0, e1, e2])
            (fun b hb => by simp [L0p, pad3, hb]))
          (fun a ha => by apply Finset.sum_eq_zero; intro b _; simp [L0p, pad3, ha]), hM27]; symm
        refine sum_pad_fin2 h0 _ _ (fun a ha => ?_) (fun a ha => by
          repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, ha])
        refine sum_pad_fin2 h1 _ _ (fun b hb => ?_) (fun b hb => by
          repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, hb])
        refine sum_pad_fin2 h0 _ _ (fun a' ha' => ?_) (fun a' ha' => by
          apply Finset.sum_eq_zero; intro _ _; simp [R1p, pad3, ha'])
        refine sum_pad_fin2 h1 _ _ (fun b' hb' => ?_) (fun b' hb' => by simp [R1p, pad3, hb'])
        simp [L1p, R1p, pad3, U, V, padMat2, ha, hb, hic, ha', hb', hc', e0, e1, e2]
      · simp [R0p, R1p, pad3, hc']
    · simp [L0p, L1p, pad3, hic]
  have hM29p : ∀ ib b' : Fin 2,
      (∑ a : Fin 2, ∑ c : Fin 2, L0p (a, ib, c) * R0p (a, b', c)) =
      (∑ a : Fin 2, ∑ c : Fin 2, ∑ a' : Fin 2, ∑ c' : Fin 2,
        L1p (a, ib, c) * U a a' * W c c' * R1p (a', b', c')) := by
    intro ib b'
    by_cases hib : ib.val < Fintype.card α₁
    · by_cases hb' : b'.val < Fintype.card α₁
      · rw [sum_pad_fin2 h0 _ (fun a => ∑ c, L0 a (e1.symm ⟨ib.val, hib⟩) c * R0g a (e1.symm ⟨b'.val, hb'⟩) c)
          (fun a ha => sum_pad_fin2 h2 _ _ (fun c hc => by simp [L0p, R0p, pad3, ha, hc, hib, hb', e0, e1, e2])
            (fun c hc => by simp [L0p, pad3, hc]))
          (fun a ha => by apply Finset.sum_eq_zero; intro c _; simp [L0p, pad3, ha]), hM29]; symm
        refine sum_pad_fin2 h0 _ _ (fun a ha => ?_) (fun a ha => by
          repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, ha])
        refine sum_pad_fin2 h2 _ _ (fun c hc => ?_) (fun c hc => by
          repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, hc])
        refine sum_pad_fin2 h0 _ _ (fun a' ha' => ?_) (fun a' ha' => by
          apply Finset.sum_eq_zero; intro _ _; simp [R1p, pad3, ha'])
        refine sum_pad_fin2 h2 _ _ (fun c' hc' => ?_) (fun c' hc' => by simp [R1p, pad3, hc'])
        simp [L1p, R1p, pad3, U, W, padMat2, ha, hc, hib, ha', hc', hb', e0, e1, e2]
      · simp [R0p, R1p, pad3, hb']
    · simp [L0p, L1p, pad3, hib]
  have hM30p : ∀ ia a' : Fin 2,
      (∑ b : Fin 2, ∑ c : Fin 2, L0p (ia, b, c) * R0p (a', b, c)) =
      (∑ b : Fin 2, ∑ c : Fin 2, ∑ b' : Fin 2, ∑ c' : Fin 2,
        L1p (ia, b, c) * V b b' * W c c' * R1p (a', b', c')) := by
    intro ia a'
    by_cases hia : ia.val < Fintype.card α₀
    · by_cases ha' : a'.val < Fintype.card α₀
      · rw [sum_pad_fin2 h1 _ (fun b => ∑ c, L0 (e0.symm ⟨ia.val, hia⟩) b c * R0g (e0.symm ⟨a'.val, ha'⟩) b c)
          (fun b hb => sum_pad_fin2 h2 _ _ (fun c hc => by simp [L0p, R0p, pad3, hb, hc, hia, ha', e0, e1, e2])
            (fun c hc => by simp [L0p, pad3, hc]))
          (fun b hb => by apply Finset.sum_eq_zero; intro c _; simp [L0p, pad3, hb]), hM30]; symm
        refine sum_pad_fin2 h1 _ _ (fun b hb => ?_) (fun b hb => by
          repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, hb])
        refine sum_pad_fin2 h2 _ _ (fun c hc => ?_) (fun c hc => by
          repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, hc])
        refine sum_pad_fin2 h1 _ _ (fun b' hb' => ?_) (fun b' hb' => by
          apply Finset.sum_eq_zero; intro _ _; simp [R1p, pad3, hb'])
        refine sum_pad_fin2 h2 _ _ (fun c' hc' => ?_) (fun c' hc' => by simp [R1p, pad3, hc'])
        simp [L1p, R1p, pad3, V, W, padMat2, hb, hc, hia, hb', hc', ha', e0, e1, e2]
      · simp [R0p, R1p, pad3, ha']
    · simp [L0p, L1p, pad3, hia]
  -- Helper: check the 4 trilinPhi hypotheses
  have hStar : ∀ P Q S, trilinPhi L1p R1p (P * U) (Q * V) S = trilinPhi L1p R1p P Q (S * W) := by
    intro P Q S
    have hEq : ∀ a b c : Fin 2,
        (∑ a' : Fin 2, ∑ b' : Fin 2, U a a' * V b b' * R1p (a', b', c)) =
          ∑ c' : Fin 2, W c c' * R1p (a, b, c') := fun a b c => (hR0p_19 a b c).symm.trans (hR0p_20 a b c)
    unfold trilinPhi
    calc ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', L1p (a, b, c) * (P * U) a a' * (Q * V) b b' * S c c' * R1p (a', b', c')
        = ∑ a, ∑ b, ∑ c, ∑ a0, ∑ b0, ∑ c', L1p (a, b, c) * P a a0 * Q b b0 * S c c' *
            (∑ a', ∑ b', U a0 a' * V b0 b' * R1p (a', b', c')) := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            let e5 : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
              { toFun := fun ⟨a0, b0, c', a', b'⟩ => ⟨a', b', c', b0, a0⟩
                invFun := fun ⟨a', b', c', b0, a0⟩ => ⟨a0, b0, c', a', b'⟩
                left_inv := fun ⟨_, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e5]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _⟩ _; dsimp [e5]; ring
      _ = ∑ a, ∑ b, ∑ c, ∑ a0, ∑ b0, ∑ c0, L1p (a, b, c) * P a a0 * Q b b0 * S c c0 *
            (∑ c', W c0 c' * R1p (a0, b0, c')) := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro a0 _
            apply Finset.sum_congr rfl; intro b0 _; apply Finset.sum_congr rfl; intro c0 _; rw [hEq a0 b0 c0]
      _ = ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', L1p (a, b, c) * P a a' * Q b b' * (S * W) c c' * R1p (a', b', c') := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro a' _
            apply Finset.sum_congr rfl; intro b' _
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro c' _; apply Finset.sum_congr rfl; intro c0 _; ring
  have hPhi_L0R0 : ∀ (S : Matrix (Fin 2) (Fin 2) K),
      (∑ ic : Fin 2, ∑ c' : Fin 2, S ic c' * (∑ a : Fin 2, ∑ b : Fin 2, L0p (a, b, ic) * R0p (a, b, c'))) =
      trilinPhi L1p R1p U V (W * S * W) := by
    intro S; unfold trilinPhi
    simp only [hL0p, hR0p_20, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    let e8 : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
        (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
      { toFun := fun ⟨a0, b0, c0, a, b, c1, c', ic⟩ => ⟨ic, c', a, b, c1, a0, b0, c0⟩
        invFun := fun ⟨ic, c', a, b, c1, a0, b0, c0⟩ => ⟨a0, b0, c0, a, b, c1, c', ic⟩
        left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl }
    simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e8]
    apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _, _, _⟩ _; dsimp [e8]; ring
  have h27 : ∀ S, trilinPhi L1p R1p U V (W * S * W) = trilinPhi L1p R1p U V S := by
    intro S; rw [← hPhi_L0R0 S]
    calc ∑ ic, ∑ c', S ic c' * (∑ a, ∑ b, L0p (a, b, ic) * R0p (a, b, c'))
        = ∑ ic, ∑ c', S ic c' * (∑ a, ∑ b, ∑ a', ∑ b', L1p (a, b, ic) * U a a' * V b b' * R1p (a', b', c')) := by
            apply Finset.sum_congr rfl; intro ic _; apply Finset.sum_congr rfl; intro c' _; rw [hM27p ic c']
      _ = trilinPhi L1p R1p U V S := by
            unfold trilinPhi; simp only [Finset.mul_sum]
            let e6 : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
              { toFun := fun ⟨a, b, ic, a', b', c'⟩ => ⟨ic, c', a, b, a', b'⟩
                invFun := fun ⟨ic, c', a, b, a', b'⟩ => ⟨a, b, ic, a', b', c'⟩
                left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e6]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _⟩ _; dsimp [e6]; ring
  have h29 : ∀ Q, trilinPhi L1p R1p U (V * Q) (W * W) = trilinPhi L1p R1p U Q W := by
    intro Q
    have hLHS : (∑ ib, ∑ b', Q ib b' * (∑ a, ∑ c, L0p (a, ib, c) * R0p (a, b', c))) =
        trilinPhi L1p R1p U (V * Q) (W * W) := by
      unfold trilinPhi; simp only [hL0p, hR0p_20, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      let e8 : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
          (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
        { toFun := fun ⟨a0, b0, c0, a, b', c1, c, ib⟩ => ⟨ib, b', a, c, c1, a0, b0, c0⟩
          invFun := fun ⟨ib, b', a, c, c1, a0, b0, c0⟩ => ⟨a0, b0, c0, a, b', c1, c, ib⟩
          left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e8]
      apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _, _, _⟩ _; dsimp [e8]; ring
    rw [← hLHS]
    calc ∑ ib, ∑ b', Q ib b' * (∑ a, ∑ c, L0p (a, ib, c) * R0p (a, b', c))
        = ∑ ib, ∑ b', Q ib b' * (∑ a, ∑ c, ∑ a', ∑ c', L1p (a, ib, c) * U a a' * W c c' * R1p (a', b', c')) := by
            apply Finset.sum_congr rfl; intro ib _; apply Finset.sum_congr rfl; intro b' _; rw [hM29p ib b']
      _ = trilinPhi L1p R1p U Q W := by
            unfold trilinPhi; simp only [Finset.mul_sum]
            let e6 : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
              { toFun := fun ⟨a, ib, c, a', b', c'⟩ => ⟨ib, b', a, c, a', c'⟩
                invFun := fun ⟨ib, b', a, c, a', c'⟩ => ⟨a, ib, c, a', b', c'⟩
                left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e6]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _⟩ _; dsimp [e6]; ring
  have h30 : ∀ P, trilinPhi L1p R1p (U * P) V (W * W) = trilinPhi L1p R1p P V W := by
    intro P
    have hLHS : (∑ ia, ∑ a', P ia a' * (∑ b, ∑ c, L0p (ia, b, c) * R0p (a', b, c))) =
        trilinPhi L1p R1p (U * P) V (W * W) := by
      unfold trilinPhi; simp only [hL0p, hR0p_20, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      let e8 : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
          (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
        { toFun := fun ⟨a0, b0, c0, a', b, c1, c, ia⟩ => ⟨ia, a', b, c, c1, a0, b0, c0⟩
          invFun := fun ⟨ia, a', b, c, c1, a0, b0, c0⟩ => ⟨a0, b0, c0, a', b, c1, c, ia⟩
          left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e8]
      apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _, _, _⟩ _; dsimp [e8]; ring
    rw [← hLHS]
    calc ∑ ia, ∑ a', P ia a' * (∑ b, ∑ c, L0p (ia, b, c) * R0p (a', b, c))
        = ∑ ia, ∑ a', P ia a' * (∑ b, ∑ c, ∑ b', ∑ c', L1p (ia, b, c) * V b b' * W c c' * R1p (a', b', c')) := by
            apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro a' _; rw [hM30p ia a']
      _ = trilinPhi L1p R1p P V W := by
            unfold trilinPhi; simp only [Finset.mul_sum]
            let e6 : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
              { toFun := fun ⟨ia, b, c, a', b', c'⟩ => ⟨ia, a', b, c, b', c'⟩
                invFun := fun ⟨ia, a', b, c, b', c'⟩ => ⟨ia, b, c, a', b', c'⟩
                left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e6]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _⟩ _; dsimp [e6]; ring
  have hEqMain := exotic_functional_d2_eq L1p R1p U V W (padMat2_det_ne_zero h0 hInvU₀) hStar h27 h29 h30
  have hLHS_eq : (∑ a, ∑ b, ∑ c, L0 a b c * R0g a b c) = trilinPhi L1p R1p U V (W * W) := by
    rw [show W * W = W * 1 * W by rw [Matrix.mul_one], ← hPhi_L0R0 1]; symm
    calc ∑ ic, ∑ c', (1 : Matrix (Fin 2) (Fin 2) K) ic c' * (∑ a, ∑ b, L0p (a, b, ic) * R0p (a, b, c'))
        = ∑ ic, ∑ a, ∑ b, L0p (a, b, ic) * R0p (a, b, ic) := by
            apply Finset.sum_congr rfl; intro ic _
            rw [Finset.sum_eq_single ic]
            · simp
            · intro c' _ hc'; simp [Ne.symm hc']
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ a, ∑ b, ∑ c, L0p (a, b, c) * R0p (a, b, c) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, ∑ c, L0 a b c * R0g a b c := by
            refine sum_pad_fin2 h0 _ _ (fun a ha => ?_) (fun a ha => by
              apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro c _; simp [L0p, pad3, ha])
            refine sum_pad_fin2 h1 _ _ (fun b hb => ?_) (fun b hb => by
              apply Finset.sum_eq_zero; intro c _; simp [L0p, pad3, hb])
            refine sum_pad_fin2 h2 _ _ (fun c hc => ?_) (fun c hc => by simp [L0p, pad3, hc])
            simp [L0p, R0p, pad3, ha, hb, hc, e0, e1, e2]
  have hRHS_eq : trilinPhi L1p R1p U V W =
      ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', L1 a b c * U₀ a a' * V₀ b b' * W₀ c c' * R1g a' b' c' := by
    unfold trilinPhi
    refine sum_pad_fin2 h0 _ _ (fun a ha => ?_) (fun a ha => by
      repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, ha])
    refine sum_pad_fin2 h1 _ _ (fun b hb => ?_) (fun b hb => by
      repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, hb])
    refine sum_pad_fin2 h2 _ _ (fun c hc => ?_) (fun c hc => by
      repeat (apply Finset.sum_eq_zero; intro _ _); simp [L1p, pad3, hc])
    refine sum_pad_fin2 h0 _ _ (fun a' ha' => ?_) (fun a' ha' => by
      repeat (apply Finset.sum_eq_zero; intro _ _); simp [R1p, pad3, ha'])
    refine sum_pad_fin2 h1 _ _ (fun b' hb' => ?_) (fun b' hb' => by
      apply Finset.sum_eq_zero; intro _ _; simp [R1p, pad3, hb'])
    refine sum_pad_fin2 h2 _ _ (fun c' hc' => ?_) (fun c' hc' => by simp [R1p, pad3, hc'])
    simp [L1p, R1p, pad3, U, V, W, padMat2, ha, hb, hc, ha', hb', hc', e0, e1, e2]
  rw [hLHS_eq, hEqMain, hRHS_eq]

/-- **HEADLINE THEOREM 2A (`exotic_invertible_width_le_two_entails`):**
Over EVERY field `K` (arbitrary characteristic, zero `Mathlib.Analysis.*`!), for ANY `Θ(2,2,2)`
model with all six wire dimensions `≤ 2` and invertible arm matrices (`A_w, B_w, C_w`),
matching the 6 premises of `{15, 19, 20, 27, 29, 30}` (`exoticPrem`) FORCES target equality
`evalFullTNK T₀ = evalFullTNK T₁`! -/
theorem exotic_invertible_width_le_two_entails {K : Type} [Field K]
    (Dom : Fin 6 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (hCard : ∀ l : Fin 6, Fintype.card (Dom l) ≤ 2)
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (hInvA0 : MatInvertible (thetaArmA T₀)) (hInvB0 : MatInvertible (thetaArmB T₀))
    (hInvC0 : MatInvertible (thetaArmC T₀)) (hInvA1 : MatInvertible (thetaArmA T₁))
    (hPrem : ∀ S ∈ exoticPrem,
      evalSubTNK theta222Inc T₀ S (boundaryLegs theta222Inc S) =
        evalSubTNK theta222Inc T₁ S (boundaryLegs theta222Inc S)) :
    evalFullTNK theta222Inc T₀ ∅ emptyLegAssign =
      evalFullTNK theta222Inc T₁ ∅ emptyLegAssign := by
  let A₀ := thetaArmA T₀; let A₁ := thetaArmA T₁
  let B₀ := thetaArmB T₀; let B₁ := thetaArmB T₁
  let C₀ := thetaArmC T₀; let C₁ := thetaArmC T₁
  obtain ⟨A₀i, hA₀R, hA₀L⟩ := hInvA0
  obtain ⟨B₀i, hB₀R, hB₀L⟩ := hInvB0
  obtain ⟨C₀i, hC₀R, hC₀L⟩ := hInvC0
  obtain ⟨A₁i, hA₁R, hA₁L⟩ := hInvA1
  let U₀ : Matrix (Dom 0) (Dom 0) K := A₁ * A₀i
  let V₀ : Matrix (Dom 1) (Dom 1) K := B₁ * B₀i
  let W₀ : Matrix (Dom 2) (Dom 2) K := C₁ * C₀i
  let L0 := thetaLeftHub T₀; let L1 := thetaLeftHub T₁
  let R0g : Dom 0 → Dom 1 → Dom 2 → K := fun a b c =>
    ∑ ja : Dom 3, ∑ jb : Dom 4, ∑ jc : Dom 5, A₀ a ja * B₀ b jb * C₀ c jc * thetaRightHub T₀ ja jb jc
  let R1g : Dom 0 → Dom 1 → Dom 2 → K := fun a b c =>
    ∑ ja : Dom 3, ∑ jb : Dom 4, ∑ jc : Dom 5, A₀ a ja * B₀ b jb * C₀ c jc * thetaRightHub T₁ ja jb jc
  have hInvU₀ : MatInvertible U₀ := ⟨A₀ * A₁i,
    by calc A₁ * A₀i * (A₀ * A₁i) = A₁ * ((A₀i * A₀) * A₁i) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hA₀L, Matrix.one_mul, hA₁R],
    by calc A₀ * A₁i * (A₁ * A₀i) = A₀ * ((A₁i * A₁) * A₀i) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hA₁L, Matrix.one_mul, hA₀R]⟩
  have hA1_fact : ∀ (a : Dom 0) (ja : Dom 3), A₁ a ja = ∑ a' : Dom 0, U₀ a a' * A₀ a' ja := fun a ja =>
    congrFun (congrFun (show A₁ = U₀ * A₀ by rw [show U₀ * A₀ = A₁ * (A₀i * A₀) from Matrix.mul_assoc _ _ _, hA₀L, Matrix.mul_one]) a) ja
  have hB1_fact : ∀ (b : Dom 1) (jb : Dom 4), B₁ b jb = ∑ b' : Dom 1, V₀ b b' * B₀ b' jb := fun b jb =>
    congrFun (congrFun (show B₁ = V₀ * B₀ by rw [show V₀ * B₀ = B₁ * (B₀i * B₀) from Matrix.mul_assoc _ _ _, hB₀L, Matrix.mul_one]) b) jb
  have hC1_fact : ∀ (c : Dom 2) (jc : Dom 5), C₁ c jc = ∑ c' : Dom 2, W₀ c c' * C₀ c' jc := fun c jc =>
    congrFun (congrFun (show C₁ = W₀ * C₀ by rw [show W₀ * C₀ = C₁ * (C₀i * C₀) from Matrix.mul_assoc _ _ _, hC₀L, Matrix.mul_one]) c) jc
  have hL0 : ∀ a' b' c', L0 a' b' c' = ∑ a, ∑ b, ∑ c, L1 a b c * U₀ a a' * V₀ b b' * W₀ c c' := by
    intro a' b' c'
    have hM15 : ∀ ja jb jc,
        (∑ ia, ∑ ib, ∑ ic, L0 ia ib ic * A₀ ia ja * B₀ ib jb * C₀ ic jc) =
        ∑ ia, ∑ ib, ∑ ic, L1 ia ib ic * A₁ ia ja * B₁ ib jb * C₁ ic jc := by
      intro ja jb jc
      let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 29)) := fun l => match l with
        | ⟨3, _⟩ => ja | ⟨4, _⟩ => jb | ⟨5, _⟩ => jc
        | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
      have h := congrFun (hPrem (maskToFinset5 29) (by simp [exoticPrem])) x
      rwa [theta222_eval_29, theta222_eval_29] at h
    have hre : ∀ (f : Dom 0 → Dom 1 → Dom 2 → K) (M₀ : Matrix (Dom 0) (Dom 3) K)
        (M₁ : Matrix (Dom 1) (Dom 4) K) (M₂ : Matrix (Dom 2) (Dom 5) K),
        (∑ ja, ∑ jb, ∑ jc, (∑ ia, ∑ ib, ∑ ic, f ia ib ic * M₀ ia ja * M₁ ib jb * M₂ ic jc) *
            A₀i ja a' * B₀i jb b' * C₀i jc c') =
        ∑ ia, ∑ ib, ∑ ic, f ia ib ic * (M₀ * A₀i) ia a' * (M₁ * B₀i) ib b' * (M₂ * C₀i) ic c' := by
      intro f M₀ M₁ M₂; simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
      let e6 : (Dom 3 × Dom 4 × Dom 5 × Dom 0 × Dom 1 × Dom 2) ≃ (Dom 0 × Dom 1 × Dom 2 × Dom 5 × Dom 4 × Dom 3) :=
        { toFun := fun ⟨ja, jb, jc, ia, ib, ic⟩ => ⟨ia, ib, ic, jc, jb, ja⟩
          invFun := fun ⟨ia, ib, ic, jc, jb, ja⟩ => ⟨ja, jb, jc, ia, ib, ic⟩
          left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e6]
      apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _⟩ _; dsimp [e6]; ring
    have hsum : (∑ ja, ∑ jb, ∑ jc, (∑ ia, ∑ ib, ∑ ic, L0 ia ib ic * A₀ ia ja * B₀ ib jb * C₀ ic jc) *
          A₀i ja a' * B₀i jb b' * C₀i jc c') =
        ∑ ja, ∑ jb, ∑ jc, (∑ ia, ∑ ib, ∑ ic, L1 ia ib ic * A₁ ia ja * B₁ ib jb * C₁ ic jc) *
          A₀i ja a' * B₀i jb b' * C₀i jc c' := by
      apply Finset.sum_congr rfl; intro ja _; apply Finset.sum_congr rfl; intro jb _
      apply Finset.sum_congr rfl; intro jc _; rw [hM15 ja jb jc]
    rw [hre L0 A₀ B₀ C₀, hre L1 A₁ B₁ C₁, hA₀R, hB₀R, hC₀R] at hsum
    have hLHS : (∑ ia, ∑ ib, ∑ ic, L0 ia ib ic * (1 : Matrix (Dom 0) (Dom 0) K) ia a' *
        (1 : Matrix (Dom 1) (Dom 1) K) ib b' * (1 : Matrix (Dom 2) (Dom 2) K) ic c') = L0 a' b' c' := by
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single c']
          · simp
          · intro ic _ hic; simp [hic]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ib _ hib; apply Finset.sum_eq_zero; intro ic _; simp [Matrix.one_apply, hib]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ia _ hia; apply Finset.sum_eq_zero; intro ib _
        apply Finset.sum_eq_zero; intro ic _; simp [Matrix.one_apply, hia]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hLHS]; exact hsum
  have hR0_19 : ∀ a b c, R0g a b c = ∑ a', ∑ b', U₀ a a' * V₀ b b' * R1g a' b' c := by
    intro a b c
    have hM19 : ∀ jc, (∑ ja, ∑ jb, A₀ a ja * B₀ b jb * thetaRightHub T₀ ja jb jc) =
        ∑ ja, ∑ jb, A₁ a ja * B₁ b jb * thetaRightHub T₁ ja jb jc := by
      intro jc
      let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 14)) := fun l => match l with
        | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨5, _⟩ => jc
        | ⟨2, h⟩ => absurd h (by decide) | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
      have h := congrFun (hPrem (maskToFinset5 14) (by simp [exoticPrem])) x
      rwa [theta222_eval_14, theta222_eval_14] at h
    calc R0g a b c = ∑ jc, C₀ c jc * (∑ ja, ∑ jb, A₀ a ja * B₀ b jb * thetaRightHub T₀ ja jb jc) := by
            simp only [R0g, Finset.mul_sum]
            let e3 : (Dom 3 × Dom 4 × Dom 5) ≃ (Dom 5 × Dom 3 × Dom 4) :=
              { toFun := fun ⟨ja, jb, jc⟩ => ⟨jc, ja, jb⟩, invFun := fun ⟨jc, ja, jb⟩ => ⟨ja, jb, jc⟩
                left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e3]
            apply Finset.sum_congr rfl; intro ⟨_, _, _⟩ _; dsimp [e3]; ring
      _ = ∑ jc, C₀ c jc * (∑ ja, ∑ jb, A₁ a ja * B₁ b jb * thetaRightHub T₁ ja jb jc) := by
            apply Finset.sum_congr rfl; intro jc _; rw [hM19 jc]
      _ = ∑ a', ∑ b', U₀ a a' * V₀ b b' * R1g a' b' c := by
            simp only [hA1_fact, hB1_fact, R1g, Finset.sum_mul, Finset.mul_sum]
            let e5 : (Dom 5 × Dom 3 × Dom 4 × Dom 1 × Dom 0) ≃ (Dom 0 × Dom 1 × Dom 3 × Dom 4 × Dom 5) :=
              { toFun := fun ⟨jc, ja, jb, b', a'⟩ => ⟨a', b', ja, jb, jc⟩
                invFun := fun ⟨a', b', ja, jb, jc⟩ => ⟨jc, ja, jb, b', a'⟩
                left_inv := fun ⟨_, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e5]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _⟩ _; dsimp [e5]; ring
  have hR0_20 : ∀ a b c, R0g a b c = ∑ c', W₀ c c' * R1g a b c' := by
    intro a b c
    have hM20 : ∀ ja jb, (∑ jc, C₀ c jc * thetaRightHub T₀ ja jb jc) =
        ∑ jc, C₁ c jc * thetaRightHub T₁ ja jb jc := by
      intro ja jb
      let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 18)) := fun l => match l with
        | ⟨2, _⟩ => c | ⟨3, _⟩ => ja | ⟨4, _⟩ => jb
        | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      have h := congrFun (hPrem (maskToFinset5 18) (by simp [exoticPrem])) x
      rwa [theta222_eval_18, theta222_eval_18] at h
    calc R0g a b c = ∑ ja, ∑ jb, A₀ a ja * B₀ b jb * (∑ jc, C₀ c jc * thetaRightHub T₀ ja jb jc) := by
            simp only [R0g, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _
            apply Finset.sum_congr rfl; intro _ _; ring
      _ = ∑ ja, ∑ jb, A₀ a ja * B₀ b jb * (∑ jc, C₁ c jc * thetaRightHub T₁ ja jb jc) := by
            apply Finset.sum_congr rfl; intro ja _; apply Finset.sum_congr rfl; intro jb _; rw [hM20 ja jb]
      _ = ∑ c', W₀ c c' * R1g a b c' := by
            simp only [hC1_fact, R1g, Finset.sum_mul, Finset.mul_sum]
            let e4 : (Dom 3 × Dom 4 × Dom 5 × Dom 2) ≃ (Dom 2 × Dom 3 × Dom 4 × Dom 5) :=
              { toFun := fun ⟨ja, jb, jc, c'⟩ => ⟨c', ja, jb, jc⟩, invFun := fun ⟨c', ja, jb, jc⟩ => ⟨ja, jb, jc, c'⟩
                left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e4]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _⟩ _; dsimp [e4]; ring
  have hM27 : ∀ ic c', (∑ a, ∑ b, L0 a b ic * R0g a b c') =
      ∑ a, ∑ b, ∑ a', ∑ b', L1 a b ic * U₀ a a' * V₀ b b' * R1g a' b' c' := by
    intro ic c'
    have hraw : ∀ jc, (∑ ia, ∑ ja, ∑ ib, ∑ jb, L0 ia ib ic * A₀ ia ja * B₀ ib jb * thetaRightHub T₀ ja jb jc) =
        ∑ ia, ∑ ja, ∑ ib, ∑ jb, L1 ia ib ic * A₁ ia ja * B₁ ib jb * thetaRightHub T₁ ja jb jc := by
      intro jc
      let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 15)) := fun l => match l with
        | ⟨2, _⟩ => ic | ⟨5, _⟩ => jc
        | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
      have h := congrFun (hPrem (maskToFinset5 15) (by simp [exoticPrem])) x
      rwa [theta222_eval_15, theta222_eval_15] at h
    calc (∑ a, ∑ b, L0 a b ic * R0g a b c')
        = ∑ jc, C₀ c' jc * (∑ ia, ∑ ja, ∑ ib, ∑ jb, L0 ia ib ic * A₀ ia ja * B₀ ib jb * thetaRightHub T₀ ja jb jc) := by
            simp_rw [R0g, Finset.mul_sum]
            let e5 : (Dom 0 × Dom 1 × Dom 3 × Dom 4 × Dom 5) ≃ (Dom 5 × Dom 0 × Dom 3 × Dom 1 × Dom 4) :=
              { toFun := fun ⟨ia, ib, ja, jb, jc⟩ => ⟨jc, ia, ja, ib, jb⟩
                invFun := fun ⟨jc, ia, ja, ib, jb⟩ => ⟨ia, ib, ja, jb, jc⟩
                left_inv := fun ⟨_, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e5]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _⟩ _; dsimp [e5]; ring
      _ = ∑ jc, C₀ c' jc * (∑ ia, ∑ ja, ∑ ib, ∑ jb, L1 ia ib ic * A₁ ia ja * B₁ ib jb * thetaRightHub T₁ ja jb jc) := by
            apply Finset.sum_congr rfl; intro jc _; rw [hraw jc]
      _ = _ := by
            simp only [hA1_fact, hB1_fact, R1g, Finset.sum_mul, Finset.mul_sum]
            let e7 : (Dom 5 × Dom 0 × Dom 3 × Dom 1 × Dom 4 × Dom 1 × Dom 0) ≃
                (Dom 0 × Dom 1 × Dom 0 × Dom 1 × Dom 3 × Dom 4 × Dom 5) :=
              { toFun := fun ⟨jc, a, ja, b, jb, b', a'⟩ => ⟨a, b, a', b', ja, jb, jc⟩
                invFun := fun ⟨a, b, a', b', ja, jb, jc⟩ => ⟨jc, a, ja, b, jb, b', a'⟩
                left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e7]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _, _⟩ _; dsimp [e7]; ring
  have hM29 : ∀ ib b', (∑ a, ∑ c, L0 a ib c * R0g a b' c) =
      ∑ a, ∑ c, ∑ a', ∑ c', L1 a ib c * U₀ a a' * W₀ c c' * R1g a' b' c' := by
    intro ib b'
    have hraw : ∀ jb, (∑ ia, ∑ ja, ∑ ic, ∑ jc, L0 ia ib ic * A₀ ia ja * C₀ ic jc * thetaRightHub T₀ ja jb jc) =
        ∑ ia, ∑ ja, ∑ ic, ∑ jc, L1 ia ib ic * A₁ ia ja * C₁ ic jc * thetaRightHub T₁ ja jb jc := by
      intro jb
      let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 23)) := fun l => match l with
        | ⟨1, _⟩ => ib | ⟨4, _⟩ => jb
        | ⟨0, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      have h := congrFun (hPrem (maskToFinset5 23) (by simp [exoticPrem])) x
      rwa [theta222_eval_23, theta222_eval_23] at h
    calc (∑ a, ∑ c, L0 a ib c * R0g a b' c)
        = ∑ jb, B₀ b' jb * (∑ ia, ∑ ja, ∑ ic, ∑ jc, L0 ia ib ic * A₀ ia ja * C₀ ic jc * thetaRightHub T₀ ja jb jc) := by
            simp_rw [R0g, Finset.mul_sum]
            let e5 : (Dom 0 × Dom 2 × Dom 3 × Dom 4 × Dom 5) ≃ (Dom 4 × Dom 0 × Dom 3 × Dom 2 × Dom 5) :=
              { toFun := fun ⟨ia, ic, ja, jb, jc⟩ => ⟨jb, ia, ja, ic, jc⟩
                invFun := fun ⟨jb, ia, ja, ic, jc⟩ => ⟨ia, ic, ja, jb, jc⟩
                left_inv := fun ⟨_, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e5]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _⟩ _; dsimp [e5]; ring
      _ = ∑ jb, B₀ b' jb * (∑ ia, ∑ ja, ∑ ic, ∑ jc, L1 ia ib ic * A₁ ia ja * C₁ ic jc * thetaRightHub T₁ ja jb jc) := by
            apply Finset.sum_congr rfl; intro jb _; rw [hraw jb]
      _ = _ := by
            simp only [hA1_fact, hC1_fact, R1g, Finset.sum_mul, Finset.mul_sum]
            let e7 : (Dom 4 × Dom 0 × Dom 3 × Dom 2 × Dom 5 × Dom 2 × Dom 0) ≃
                (Dom 0 × Dom 2 × Dom 0 × Dom 2 × Dom 3 × Dom 4 × Dom 5) :=
              { toFun := fun ⟨jb, a, ja, c, jc, c', a'⟩ => ⟨a, c, a', c', ja, jb, jc⟩
                invFun := fun ⟨a, c, a', c', ja, jb, jc⟩ => ⟨jb, a, ja, c, jc, c', a'⟩
                left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e7]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _, _⟩ _; dsimp [e7]; ring
  have hM30 : ∀ ia a', (∑ b, ∑ c, L0 ia b c * R0g a' b c) =
      ∑ b, ∑ c, ∑ b', ∑ c', L1 ia b c * V₀ b b' * W₀ c c' * R1g a' b' c' := by
    intro ia a'
    have hraw : ∀ ja, (∑ ib, ∑ jb, ∑ ic, ∑ jc, L0 ia ib ic * B₀ ib jb * C₀ ic jc * thetaRightHub T₀ ja jb jc) =
        ∑ ib, ∑ jb, ∑ ic, ∑ jc, L1 ia ib ic * B₁ ib jb * C₁ ic jc * thetaRightHub T₁ ja jb jc := by
      intro ja
      let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 27)) := fun l => match l with
        | ⟨0, _⟩ => ia | ⟨3, _⟩ => ja
        | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
        | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      have h := congrFun (hPrem (maskToFinset5 27) (by simp [exoticPrem])) x
      rwa [theta222_eval_27, theta222_eval_27] at h
    calc (∑ b, ∑ c, L0 ia b c * R0g a' b c)
        = ∑ ja, A₀ a' ja * (∑ ib, ∑ jb, ∑ ic, ∑ jc, L0 ia ib ic * B₀ ib jb * C₀ ic jc * thetaRightHub T₀ ja jb jc) := by
            simp_rw [R0g, Finset.mul_sum]
            let e5 : (Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5) ≃ (Dom 3 × Dom 1 × Dom 4 × Dom 2 × Dom 5) :=
              { toFun := fun ⟨ib, ic, ja, jb, jc⟩ => ⟨ja, ib, jb, ic, jc⟩
                invFun := fun ⟨ja, ib, jb, ic, jc⟩ => ⟨ib, ic, ja, jb, jc⟩
                left_inv := fun ⟨_, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e5]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _⟩ _; dsimp [e5]; ring
      _ = ∑ ja, A₀ a' ja * (∑ ib, ∑ jb, ∑ ic, ∑ jc, L1 ia ib ic * B₁ ib jb * C₁ ic jc * thetaRightHub T₁ ja jb jc) := by
            apply Finset.sum_congr rfl; intro ja _; rw [hraw ja]
      _ = _ := by
            simp only [hB1_fact, hC1_fact, R1g, Finset.sum_mul, Finset.mul_sum]
            let e7 : (Dom 3 × Dom 1 × Dom 4 × Dom 2 × Dom 5 × Dom 2 × Dom 1) ≃
                (Dom 1 × Dom 2 × Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5) :=
              { toFun := fun ⟨ja, b, jb, c, jc, c', b'⟩ => ⟨b, c, b', c', ja, jb, jc⟩
                invFun := fun ⟨b, c, b', c', ja, jb, jc⟩ => ⟨ja, b, jb, c, jc, c', b'⟩
                left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
            simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e7]
            apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _, _⟩ _; dsimp [e7]; ring
  rw [theta222_eval_full, theta222_eval_full]
  have hZ0 : (∑ ia, ∑ ja, ∑ ib, ∑ jb, ∑ ic, ∑ jc, L0 ia ib ic * A₀ ia ja * B₀ ib jb * C₀ ic jc * thetaRightHub T₀ ja jb jc) =
      ∑ a, ∑ b, ∑ c, L0 a b c * R0g a b c := by
    simp_rw [R0g, Finset.mul_sum]
    let e6 : (Dom 0 × Dom 3 × Dom 1 × Dom 4 × Dom 2 × Dom 5) ≃ (Dom 0 × Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5) :=
      { toFun := fun ⟨ia, ja, ib, jb, ic, jc⟩ => ⟨ia, ib, ic, ja, jb, jc⟩
        invFun := fun ⟨ia, ib, ic, ja, jb, jc⟩ => ⟨ia, ja, ib, jb, ic, jc⟩
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
    simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e6]
    apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _⟩ _; dsimp [e6]; ring
  have hZ1 : (∑ ia, ∑ ja, ∑ ib, ∑ jb, ∑ ic, ∑ jc, L1 ia ib ic * A₁ ia ja * B₁ ib jb * C₁ ic jc * thetaRightHub T₁ ja jb jc) =
      ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', L1 a b c * U₀ a a' * V₀ b b' * W₀ c c' * R1g a' b' c' := by
    simp only [hA1_fact, hB1_fact, hC1_fact, R1g, Finset.sum_mul, Finset.mul_sum]
    let e9 : (Dom 0 × Dom 3 × Dom 1 × Dom 4 × Dom 2 × Dom 5 × Dom 2 × Dom 1 × Dom 0) ≃
        (Dom 0 × Dom 1 × Dom 2 × Dom 0 × Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5) :=
      { toFun := fun ⟨a, ja, b, jb, c, jc, c', b', a'⟩ => ⟨a, b, c, a', b', c', ja, jb, jc⟩
        invFun := fun ⟨a, b, c, a', b', c', ja, jb, jc⟩ => ⟨a, ja, b, jb, c, jc, c', b', a'⟩
        left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl }
    simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e9]
    apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _, _, _, _⟩ _; dsimp [e9]; ring
  rw [hZ0, hZ1]
  exact exotic_gaugeFixed_width_le_two (hCard 0) (hCard 1) (hCard 2) U₀ V₀ W₀ hInvU₀ L0 L1 R0g R1g
    hL0 hR0_19 hR0_20 hM27 hM29 hM30

/-- **HEADLINE THEOREM 2B (`exotic_invertible_width_le_two_entails_algClosed`):**
Explicit `[IsAlgClosed K]` specialization of the `d ≥ 3` invertible lower bound for
`{15, 19, 20, 27, 29, 30}` (purely algebraic, zero `Mathlib.Analysis.*` imports!). -/
theorem exotic_invertible_width_le_two_entails_algClosed {K : Type} [Field K] [IsAlgClosed K]
    (Dom : Fin 6 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (hCard : ∀ l : Fin 6, Fintype.card (Dom l) ≤ 2)
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (hInvA0 : MatInvertible (thetaArmA T₀)) (hInvB0 : MatInvertible (thetaArmB T₀))
    (hInvC0 : MatInvertible (thetaArmC T₀)) (hInvA1 : MatInvertible (thetaArmA T₁))
    (hPrem : ∀ S ∈ exoticPrem,
      evalSubTNK theta222Inc T₀ S (boundaryLegs theta222Inc S) =
        evalSubTNK theta222Inc T₁ S (boundaryLegs theta222Inc S)) :
    evalFullTNK theta222Inc T₀ ∅ emptyLegAssign =
      evalFullTNK theta222Inc T₁ ∅ emptyLegAssign :=
  exotic_invertible_width_le_two_entails Dom hCard T₀ T₁ hInvA0 hInvB0 hInvC0 hInvA1 hPrem

/-- **HEADLINE THEOREM 2C (`exotic_exact_invertible_width_three`):**
Over every field `K` with `(6 : K) ≠ 0`, `{15, 19, 20, 27, 29, 30}` separates at width `3`
and admits NO invertible separating witness of width `≤ 2`. -/
theorem exotic_exact_invertible_width_three {K : Type} [Field K] (h6 : (6 : K) ≠ 0) :
    TwinLE K theta222Inc exoticPrem 3 ∧
    ∀ (Dom : Fin 6 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)],
      (∀ l : Fin 6, Fintype.card (Dom l) ≤ 2) →
      ∀ (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        MatInvertible (thetaArmA T₀) → MatInvertible (thetaArmB T₀) →
        MatInvertible (thetaArmC T₀) → MatInvertible (thetaArmA T₁) →
        (∀ S ∈ exoticPrem,
          evalSubTNK theta222Inc T₀ S (boundaryLegs theta222Inc S) =
            evalSubTNK theta222Inc T₁ S (boundaryLegs theta222Inc S)) →
        evalFullTNK theta222Inc T₀ ∅ emptyLegAssign =
          evalFullTNK theta222Inc T₁ ∅ emptyLegAssign :=
  ⟨(exoticW3_twinLE_three h6).1,
   fun Dom _ _ hCard T₀ T₁ hA0 hB0 hC0 hA1 hPrem =>
     exotic_invertible_width_le_two_entails Dom hCard T₀ T₁ hA0 hB0 hC0 hA1 hPrem⟩

end ExoticInvertibleLowerBound

/-! ==========================================================================
## Part 3 — Operator Translation, Fitting Decomposition, & Fitting Core Reduction (`K ≅ K_reg`)
========================================================================== -/

section OpenOrbitsAndFitting

/-- **Open Orbit 1** (`{9, 15, 23, 26, 27, 29}` under `1=A, 2=B, 4=C, 8=L, 16=R`) on `theta222Inc`. -/
def openOrbit1Prem : Finset (Finset (Fin 5)) :=
  {maskToFinset5 5, maskToFinset5 29, maskToFinset5 30,
   maskToFinset5 11, maskToFinset5 15, maskToFinset5 23}

/-- **Open Orbit 2** (`{12, 15, 23, 26, 27, 29}` under `1=A, 2=B, 4=C, 8=L, 16=R`) on `theta222Inc`. -/
def openOrbit2Prem : Finset (Finset (Fin 5)) :=
  {maskToFinset5 17, maskToFinset5 29, maskToFinset5 30,
   maskToFinset5 11, maskToFinset5 15, maskToFinset5 23}

def matKron {K α₁ β₁ α₂ β₂ : Type} [CommSemiring K]
    (M : Matrix α₁ β₁ K) (N : Matrix α₂ β₂ K) : Matrix (α₁ × α₂) (β₁ × β₂) K :=
  fun p q => M p.1 q.1 * N p.2 q.2

lemma matKron_mul {K α₁ β₁ γ₁ α₂ β₂ γ₂ : Type} [CommSemiring K]
    [Fintype β₁] [Fintype β₂]
    (M₁ : Matrix α₁ β₁ K) (M₂ : Matrix β₁ γ₁ K) (N₁ : Matrix α₂ β₂ K) (N₂ : Matrix β₂ γ₂ K) :
    matKron (M₁ * M₂) (N₁ * N₂) = matKron M₁ N₁ * matKron M₂ N₂ := by
  ext ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
  simp only [matKron, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b₁ _; apply Finset.sum_congr rfl; intro b₂ _; ring

lemma matKron_one {K α₁ α₂ : Type} [CommSemiring K] [DecidableEq α₁] [DecidableEq α₂] :
    matKron (1 : Matrix α₁ α₁ K) (1 : Matrix α₂ α₂ K) = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [matKron, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]

/-- Abstract matrix-operator bundle for Open Orbit 1 / Open Orbit 2 (arbitrary rectangular
singular `(X, Y, B)` over ANY field `K`). -/
structure OpenOrbitSystem (K VX WX VY WY VB WB : Type) [Field K]
    [Fintype VX] [Fintype WX] [Fintype VY] [Fintype WY] [Fintype VB] [Fintype WB]
    [DecidableEq VX] [DecidableEq WX] [DecidableEq VY] [DecidableEq WY] [DecidableEq VB] [DecidableEq WB] where
  L₀ : Matrix (VX × VY) VB K
  L₁ : Matrix (VX × VY) VB K
  B₀ : Matrix VB WB K
  B₁ : Matrix VB WB K
  R₀ : Matrix WB (WX × WY) K
  R₁ : Matrix WB (WX × WY) K
  X₀ : Matrix WX VX K
  X₁ : Matrix WX VX K
  Y₀ : Matrix WY VY K
  Y₁ : Matrix WY VY K
  h26 : L₀ * B₀ * R₀ = L₁ * B₁ * R₁
  h9  : matKron X₀ (1 : Matrix VY VY K) * L₀ = matKron X₁ (1 : Matrix VY VY K) * L₁
  h15 : matKron X₀ Y₀ * L₀ * B₀ = matKron X₁ Y₁ * L₁ * B₁
  h23 : B₀ * R₀ * matKron X₀ Y₀ = B₁ * R₁ * matKron X₁ Y₁
  h29 : R₀ * matKron X₀ Y₀ * L₀ = R₁ * matKron X₁ Y₁ * L₁

namespace OpenOrbitSystem

variable {K VX WX VY WY VB WB : Type} [Field K]
variable [Fintype VX] [Fintype WX] [Fintype VY] [Fintype WY] [Fintype VB] [Fintype WB]
variable [DecidableEq VX] [DecidableEq WX] [DecidableEq VY] [DecidableEq WY] [DecidableEq VB] [DecidableEq WB]

def P (sys : OpenOrbitSystem K VX WX VY WY VB WB) : Matrix (VX × VY) (WX × WY) K := sys.L₀ * sys.B₀ * sys.R₀
def T₀ (sys : OpenOrbitSystem K VX WX VY WY VB WB) : Matrix (WX × WY) (WX × WY) K := matKron sys.X₀ sys.Y₀ * sys.P
def T₁ (sys : OpenOrbitSystem K VX WX VY WY VB WB) : Matrix (WX × WY) (WX × WY) K := matKron sys.X₁ sys.Y₁ * sys.P
def S (sys : OpenOrbitSystem K VX WX VY WY VB WB) : Matrix (WX × WY) (WX × WY) K := matKron sys.X₁ sys.Y₀ * sys.P
def U (sys : OpenOrbitSystem K VX WX VY WY VB WB) : Matrix (WX × WY) (WX × WY) K := matKron sys.X₀ sys.Y₁ * sys.P
def C (sys : OpenOrbitSystem K VX WX VY WY VB WB) : Matrix (WX × WY) (WX × WY) K := sys.T₀ * sys.T₀ * sys.T₀

lemma P_eq_world1 (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.P = sys.L₁ * sys.B₁ * sys.R₁ := sys.h26

lemma eq_P1 (sys : OpenOrbitSystem K VX WX VY WY VB WB) :
    matKron sys.X₀ (1 : Matrix VY VY K) * sys.P * matKron sys.X₀ sys.Y₀ =
      matKron sys.X₁ (1 : Matrix VY VY K) * sys.P * matKron sys.X₁ sys.Y₁ := by
  calc matKron sys.X₀ 1 * sys.P * matKron sys.X₀ sys.Y₀
      = (matKron sys.X₀ 1 * sys.L₀) * (sys.B₀ * sys.R₀ * matKron sys.X₀ sys.Y₀) := by simp only [P, Matrix.mul_assoc]
    _ = (matKron sys.X₁ 1 * sys.L₁) * (sys.B₁ * sys.R₁ * matKron sys.X₁ sys.Y₁) := by rw [sys.h9, sys.h23]
    _ = matKron sys.X₁ 1 * sys.P * matKron sys.X₁ sys.Y₁ := by simp only [P, sys.h26, Matrix.mul_assoc]

lemma T0_sq_eq_S_T1 (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.T₀ * sys.T₀ = sys.S * sys.T₁ := by
  have h0 : matKron sys.X₀ sys.Y₀ = matKron (1 : Matrix WX WX K) sys.Y₀ * matKron sys.X₀ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  have h1 : matKron sys.X₁ sys.Y₀ = matKron (1 : Matrix WX WX K) sys.Y₀ * matKron sys.X₁ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  calc sys.T₀ * sys.T₀ = matKron 1 sys.Y₀ * (matKron sys.X₀ 1 * sys.P * matKron sys.X₀ sys.Y₀) * sys.P := by
          simp only [T₀, h0, Matrix.mul_assoc]
    _ = matKron 1 sys.Y₀ * (matKron sys.X₁ 1 * sys.P * matKron sys.X₁ sys.Y₁) * sys.P := by rw [sys.eq_P1]
    _ = sys.S * sys.T₁ := by simp only [S, T₁, h1, Matrix.mul_assoc]

lemma T1_sq_eq_U_T0 (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.T₁ * sys.T₁ = sys.U * sys.T₀ := by
  have h0 : matKron sys.X₀ sys.Y₁ = matKron (1 : Matrix WX WX K) sys.Y₁ * matKron sys.X₀ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  have h1 : matKron sys.X₁ sys.Y₁ = matKron (1 : Matrix WX WX K) sys.Y₁ * matKron sys.X₁ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  calc sys.T₁ * sys.T₁ = matKron 1 sys.Y₁ * (matKron sys.X₁ 1 * sys.P * matKron sys.X₁ sys.Y₁) * sys.P := by
          simp only [T₁, h1, Matrix.mul_assoc]
    _ = matKron 1 sys.Y₁ * (matKron sys.X₀ 1 * sys.P * matKron sys.X₀ sys.Y₀) * sys.P := by rw [sys.eq_P1]
    _ = sys.U * sys.T₀ := by simp only [U, T₀, h0, Matrix.mul_assoc]

lemma T0_sq_eq_T1_U (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.T₀ * sys.T₀ = sys.T₁ * sys.U := by
  have h0 : matKron sys.X₀ sys.Y₁ = matKron (1 : Matrix WX WX K) sys.Y₁ * matKron sys.X₀ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  have h1 : matKron sys.X₁ sys.Y₁ = matKron (1 : Matrix WX WX K) sys.Y₁ * matKron sys.X₁ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  have hMid : sys.R₁ * matKron sys.X₀ sys.Y₁ * sys.L₀ = sys.R₀ * matKron sys.X₀ sys.Y₀ * sys.L₀ := by
    calc sys.R₁ * matKron sys.X₀ sys.Y₁ * sys.L₀
        = sys.R₁ * matKron 1 sys.Y₁ * (matKron sys.X₀ 1 * sys.L₀) := by simp only [h0, Matrix.mul_assoc]
      _ = sys.R₁ * matKron 1 sys.Y₁ * (matKron sys.X₁ 1 * sys.L₁) := by rw [sys.h9]
      _ = sys.R₁ * matKron sys.X₁ sys.Y₁ * sys.L₁ := by simp only [h1, Matrix.mul_assoc]
      _ = sys.R₀ * matKron sys.X₀ sys.Y₀ * sys.L₀ := sys.h29.symm
  symm
  calc sys.T₁ * sys.U
      = (matKron sys.X₁ sys.Y₁ * sys.L₁ * sys.B₁) * (sys.R₁ * matKron sys.X₀ sys.Y₁ * sys.L₀) * sys.B₀ * sys.R₀ := by
          conv_lhs => rw [T₁, sys.P_eq_world1]
          simp only [U, P, Matrix.mul_assoc]
    _ = (matKron sys.X₀ sys.Y₀ * sys.L₀ * sys.B₀) * (sys.R₀ * matKron sys.X₀ sys.Y₀ * sys.L₀) * sys.B₀ * sys.R₀ := by
          rw [← sys.h15, hMid]
    _ = sys.T₀ * sys.T₀ := by simp only [T₀, P, Matrix.mul_assoc]

lemma T1_sq_eq_T0_S (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.T₁ * sys.T₁ = sys.T₀ * sys.S := by
  have h0 : matKron sys.X₀ sys.Y₀ = matKron (1 : Matrix WX WX K) sys.Y₀ * matKron sys.X₀ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  have h1 : matKron sys.X₁ sys.Y₀ = matKron (1 : Matrix WX WX K) sys.Y₀ * matKron sys.X₁ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  have hMid : sys.R₀ * matKron sys.X₁ sys.Y₀ * sys.L₁ = sys.R₁ * matKron sys.X₁ sys.Y₁ * sys.L₁ := by
    calc sys.R₀ * matKron sys.X₁ sys.Y₀ * sys.L₁
        = sys.R₀ * matKron 1 sys.Y₀ * (matKron sys.X₁ 1 * sys.L₁) := by simp only [h1, Matrix.mul_assoc]
      _ = sys.R₀ * matKron 1 sys.Y₀ * (matKron sys.X₀ 1 * sys.L₀) := by rw [← sys.h9]
      _ = sys.R₀ * matKron sys.X₀ sys.Y₀ * sys.L₀ := by simp only [h0, Matrix.mul_assoc]
      _ = sys.R₁ * matKron sys.X₁ sys.Y₁ * sys.L₁ := sys.h29
  symm
  calc sys.T₀ * sys.S
      = (matKron sys.X₀ sys.Y₀ * sys.L₀ * sys.B₀) * (sys.R₀ * matKron sys.X₁ sys.Y₀ * sys.L₁) * sys.B₁ * sys.R₁ := by
          conv_lhs => rw [S, sys.P_eq_world1]
          simp only [T₀, P, Matrix.mul_assoc]
    _ = (matKron sys.X₁ sys.Y₁ * sys.L₁ * sys.B₁) * (sys.R₁ * matKron sys.X₁ sys.Y₁ * sys.L₁) * sys.B₁ * sys.R₁ := by
          rw [sys.h15, hMid]
    _ = sys.T₁ * sys.T₁ := by simp only [T₁, P, sys.h26, Matrix.mul_assoc]

lemma C_eq_T1_cube (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.C = sys.T₁ * sys.T₁ * sys.T₁ := by
  calc sys.C = sys.T₀ * (sys.T₀ * sys.T₀) := by simp only [C, Matrix.mul_assoc]
    _ = sys.T₀ * (sys.S * sys.T₁) := by rw [sys.T0_sq_eq_S_T1]
    _ = (sys.T₀ * sys.S) * sys.T₁ := by simp only [Matrix.mul_assoc]
    _ = sys.T₁ * sys.T₁ * sys.T₁ := by rw [← sys.T1_sq_eq_T0_S]

lemma C_comm_T0 (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.C * sys.T₀ = sys.T₀ * sys.C := by
  simp only [C, Matrix.mul_assoc]
lemma C_comm_T1 (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.C * sys.T₁ = sys.T₁ * sys.C := by
  simp only [sys.C_eq_T1_cube, Matrix.mul_assoc]
lemma C_comm_S (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.C * sys.S = sys.S * sys.C := by
  calc sys.C * sys.S = (sys.T₀ * sys.T₀) * (sys.T₀ * sys.S) := by simp only [C, Matrix.mul_assoc]
    _ = (sys.S * sys.T₁) * (sys.T₁ * sys.T₁) := by rw [sys.T0_sq_eq_S_T1, ← sys.T1_sq_eq_T0_S]
    _ = sys.S * sys.C := by rw [sys.C_eq_T1_cube]; simp only [Matrix.mul_assoc]
lemma C_comm_U (sys : OpenOrbitSystem K VX WX VY WY VB WB) : sys.C * sys.U = sys.U * sys.C := by
  calc sys.C * sys.U = (sys.T₁ * sys.T₁) * (sys.T₁ * sys.U) := by rw [sys.C_eq_T1_cube]; simp only [Matrix.mul_assoc]
    _ = (sys.U * sys.T₀) * (sys.T₀ * sys.T₀) := by rw [sys.T1_sq_eq_U_T0, ← sys.T0_sq_eq_T1_U]
    _ = sys.U * sys.C := by simp only [C, Matrix.mul_assoc]

lemma T0_kron_eq_S_kron (sys : OpenOrbitSystem K VX WX VY WY VB WB) :
    sys.T₀ * matKron sys.X₀ sys.Y₀ = sys.S * matKron sys.X₁ sys.Y₁ := by
  have h0 : matKron sys.X₀ sys.Y₀ = matKron (1 : Matrix WX WX K) sys.Y₀ * matKron sys.X₀ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  have h1 : matKron sys.X₁ sys.Y₀ = matKron (1 : Matrix WX WX K) sys.Y₀ * matKron sys.X₁ (1 : Matrix VY VY K) := by
    rw [← matKron_mul, Matrix.one_mul, Matrix.mul_one]
  calc sys.T₀ * matKron sys.X₀ sys.Y₀
      = matKron 1 sys.Y₀ * (matKron sys.X₀ 1 * sys.P * matKron sys.X₀ sys.Y₀) := by simp only [T₀, h0, Matrix.mul_assoc]
    _ = matKron 1 sys.Y₀ * (matKron sys.X₁ 1 * sys.P * matKron sys.X₁ sys.Y₁) := by rw [sys.eq_P1]
    _ = sys.S * matKron sys.X₁ sys.Y₁ := by simp only [S, h1, Matrix.mul_assoc]

lemma orbit1_mask27_traces (sys : OpenOrbitSystem K VX WX VY WY VB WB)
    (h27 : ∀ (iy : VY) (jy : WY),
      (∑ ix : VX, ∑ jx : WX, sys.X₀ jx ix * sys.P (ix, iy) (jx, jy)) =
        ∑ ix : VX, ∑ jx : WX, sys.X₁ jx ix * sys.P (ix, iy) (jx, jy)) :
    sys.T₀.trace = sys.S.trace ∧ sys.U.trace = sys.T₁.trace := by
  have hgen : ∀ (Y : Matrix WY VY K), (matKron sys.X₀ Y * sys.P).trace = (matKron sys.X₁ Y * sys.P).trace := by
    intro Y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matKron, Fintype.sum_prod_type]
    have hre : ∀ (X : Matrix WX VX K),
        (∑ jx, ∑ jy, ∑ ix, ∑ iy, X jx ix * Y jy iy * sys.P (ix, iy) (jx, jy)) =
        ∑ iy, ∑ jy, Y jy iy * (∑ ix, ∑ jx, X jx ix * sys.P (ix, iy) (jx, jy)) := by
      intro X; simp_rw [Finset.mul_sum]
      let e4 : (WX × WY × VX × VY) ≃ (VY × WY × VX × WX) :=
        { toFun := fun ⟨jx, jy, ix, iy⟩ => ⟨iy, jy, ix, jx⟩, invFun := fun ⟨iy, jy, ix, jx⟩ => ⟨jx, jy, ix, iy⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e4]
      apply Finset.sum_congr rfl; intro ⟨_, _, _, _⟩ _; dsimp [e4]; ring
    rw [hre sys.X₀, hre sys.X₁]
    apply Finset.sum_congr rfl; intro iy _; apply Finset.sum_congr rfl; intro jy _; rw [h27 iy jy]
  exact ⟨hgen sys.Y₀, hgen sys.Y₁⟩

lemma orbit2_mask27_traces (sys : OpenOrbitSystem K VX WX VY WY VB WB)
    (h27 : ∀ (ix : VX) (jx : WX),
      (∑ iy : VY, ∑ jy : WY, sys.Y₀ jy iy * sys.P (ix, iy) (jx, jy)) =
        ∑ iy : VY, ∑ jy : WY, sys.Y₁ jy iy * sys.P (ix, iy) (jx, jy)) :
    sys.T₀.trace = sys.U.trace ∧ sys.S.trace = sys.T₁.trace := by
  have hgen : ∀ (X : Matrix WX VX K), (matKron X sys.Y₀ * sys.P).trace = (matKron X sys.Y₁ * sys.P).trace := by
    intro X
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matKron, Fintype.sum_prod_type]
    have hre : ∀ (Y : Matrix WY VY K),
        (∑ jx, ∑ jy, ∑ ix, ∑ iy, X jx ix * Y jy iy * sys.P (ix, iy) (jx, jy)) =
        ∑ ix, ∑ jx, X jx ix * (∑ iy, ∑ jy, Y jy iy * sys.P (ix, iy) (jx, jy)) := by
      intro Y; simp_rw [Finset.mul_sum]
      let e4 : (WX × WY × VX × VY) ≃ (VX × WX × VY × WY) :=
        { toFun := fun ⟨jx, jy, ix, iy⟩ => ⟨ix, jx, iy, jy⟩, invFun := fun ⟨ix, jx, iy, jy⟩ => ⟨jx, jy, ix, iy⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e4]
      apply Finset.sum_congr rfl; intro ⟨_, _, _, _⟩ _; dsimp [e4]; ring
    rw [hre sys.Y₀, hre sys.Y₁]
    apply Finset.sum_congr rfl; intro ix _; apply Finset.sum_congr rfl; intro jx _; rw [h27 ix jx]
  exact ⟨hgen sys.X₀, hgen sys.X₁⟩

/-- **Invertible `(X, Y)` Cube Identity (`invertible_XY_S_U_cube`):**
`S³ = C` and `U³ = C` on the ENTIRE space `WX × WY` whenever `X₀, X₁, Y₀` are invertible (arbitrary singular `B`). -/
lemma invertible_XY_S_U_cube (sys : OpenOrbitSystem K VX WX VY WY VB WB)
    (hX₀ : MatInvertible sys.X₀) (hX₁ : MatInvertible sys.X₁) (hY₀ : MatInvertible sys.Y₀) :
    sys.S * sys.S * sys.S = sys.C ∧ sys.U * sys.U * sys.U = sys.C := by
  obtain ⟨X₀i, hX₀R, hX₀L⟩ := hX₀
  obtain ⟨X₁i, _, hX₁L⟩ := hX₁
  obtain ⟨Y₀i, hY₀R, hY₀L⟩ := hY₀
  let A : Matrix (WX × WY) (WX × WY) K := matKron (sys.X₁ * X₀i) (1 : Matrix WY WY K)
  let Ai : Matrix (WX × WY) (WX × WY) K := matKron (sys.X₀ * X₁i) (1 : Matrix WY WY K)
  have hAiA : Ai * A = 1 := by
    simp only [Ai, A, ← matKron_mul, Matrix.mul_one]
    have hX : sys.X₀ * X₁i * (sys.X₁ * X₀i) = 1 := by
      calc sys.X₀ * X₁i * (sys.X₁ * X₀i) = sys.X₀ * ((X₁i * sys.X₁) * X₀i) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hX₁L, Matrix.one_mul, hX₀R]
    rw [hX, matKron_one]
  have hS_eq : sys.S = A * sys.T₀ := by
    simp only [S, T₀, A, ← Matrix.mul_assoc, ← matKron_mul, Matrix.one_mul]
    rw [show sys.X₁ * X₀i * sys.X₀ = sys.X₁ by rw [Matrix.mul_assoc, hX₀L, Matrix.mul_one]]
  have hT1_eq : sys.T₁ = A * sys.U := by
    simp only [T₁, U, A, ← Matrix.mul_assoc, ← matKron_mul, Matrix.one_mul]
    rw [show sys.X₁ * X₀i * sys.X₀ = sys.X₁ by rw [Matrix.mul_assoc, hX₀L, Matrix.mul_one]]
  have hAi_T0 : Ai * sys.T₀ = sys.T₀ * matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) := by
    have hP1' : sys.T₀ = A * sys.T₀ * matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) := by
      have hL : matKron (1 : Matrix WX WX K) sys.Y₀ * (matKron sys.X₀ (1 : Matrix VY VY K) * sys.P * matKron sys.X₀ sys.Y₀) *
          matKron X₀i Y₀i = sys.T₀ := by
        calc matKron 1 sys.Y₀ * (matKron sys.X₀ 1 * sys.P * matKron sys.X₀ sys.Y₀) * matKron X₀i Y₀i
            = (matKron 1 sys.Y₀ * matKron sys.X₀ 1) * sys.P * (matKron sys.X₀ sys.Y₀ * matKron X₀i Y₀i) := by
                simp only [Matrix.mul_assoc]
          _ = matKron sys.X₀ sys.Y₀ * sys.P * 1 := by
                rw [← matKron_mul, ← matKron_mul, Matrix.one_mul, Matrix.mul_one, hX₀R, hY₀R, matKron_one]
          _ = sys.T₀ := by rw [Matrix.mul_one]; rfl
      have hR : matKron (1 : Matrix WX WX K) sys.Y₀ * (matKron sys.X₁ (1 : Matrix VY VY K) * sys.P * matKron sys.X₁ sys.Y₁) *
          matKron X₀i Y₀i = A * sys.T₀ * matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) := by
        calc matKron 1 sys.Y₀ * (matKron sys.X₁ 1 * sys.P * matKron sys.X₁ sys.Y₁) * matKron X₀i Y₀i
            = (matKron 1 sys.Y₀ * matKron sys.X₁ 1) * sys.P * (matKron sys.X₁ sys.Y₁ * matKron X₀i Y₀i) := by
                simp only [Matrix.mul_assoc]
          _ = sys.S * matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) := by
                rw [← matKron_mul, ← matKron_mul, Matrix.one_mul, Matrix.mul_one]; rfl
          _ = A * sys.T₀ * matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) := by rw [hS_eq]
      exact hL.symm.trans (by rw [sys.eq_P1, hR])
    calc Ai * sys.T₀ = Ai * (A * sys.T₀ * matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i)) := by rw [← hP1']
      _ = (Ai * A) * sys.T₀ * matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) := by simp only [Matrix.mul_assoc]
      _ = sys.T₀ * matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) := by rw [hAiA, Matrix.one_mul]
  have hS_sq : sys.S * sys.S = sys.T₁ * sys.T₀ := by
    calc sys.S * sys.S = A * (sys.T₀ * sys.S) := by rw [hS_eq]; simp only [Matrix.mul_assoc]
      _ = A * (sys.T₁ * sys.T₁) := by rw [← sys.T1_sq_eq_T0_S]
      _ = A * (sys.U * sys.T₀) := by rw [sys.T1_sq_eq_U_T0]
      _ = (A * sys.U) * sys.T₀ := by simp only [Matrix.mul_assoc]
      _ = sys.T₁ * sys.T₀ := by rw [← hT1_eq]
  have hS_cube : sys.S * sys.S * sys.S = sys.C := by
    calc sys.S * sys.S * sys.S = sys.T₁ * (sys.T₀ * sys.S) := by rw [hS_sq, Matrix.mul_assoc]
      _ = sys.T₁ * (sys.T₁ * sys.T₁) := by rw [← sys.T1_sq_eq_T0_S]
      _ = sys.C := by rw [sys.C_eq_T1_cube, Matrix.mul_assoc]
  have hU_sq : sys.U * sys.U = sys.T₀ * sys.T₁ := by
    have hK_T0 : matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) * sys.T₀ = sys.T₁ := by
      simp only [T₀, T₁, ← Matrix.mul_assoc, ← matKron_mul]
      rw [show sys.X₁ * X₀i * sys.X₀ = sys.X₁ by rw [Matrix.mul_assoc, hX₀L, Matrix.mul_one],
          show sys.Y₁ * Y₀i * sys.Y₀ = sys.Y₁ by rw [Matrix.mul_assoc, hY₀L, Matrix.mul_one]]
    calc sys.U * sys.U = (Ai * A) * (sys.U * sys.U) := by rw [hAiA, Matrix.one_mul]
      _ = Ai * ((A * sys.U) * sys.U) := by simp only [Matrix.mul_assoc]
      _ = Ai * (sys.T₁ * sys.U) := by rw [← hT1_eq]
      _ = Ai * (sys.T₀ * sys.T₀) := by rw [← sys.T0_sq_eq_T1_U]
      _ = (Ai * sys.T₀) * sys.T₀ := by simp only [Matrix.mul_assoc]
      _ = sys.T₀ * (matKron (sys.X₁ * X₀i) (sys.Y₁ * Y₀i) * sys.T₀) := by rw [hAi_T0, Matrix.mul_assoc]
      _ = sys.T₀ * sys.T₁ := by rw [hK_T0]
  have hU_cube : sys.U * sys.U * sys.U = sys.C := by
    calc sys.U * sys.U * sys.U = sys.T₀ * (sys.T₁ * sys.U) := by rw [hU_sq, Matrix.mul_assoc]
      _ = sys.T₀ * (sys.T₀ * sys.T₀) := by rw [← sys.T0_sq_eq_T1_U]
      _ = sys.C := by simp only [C, Matrix.mul_assoc]
  exact ⟨hS_cube, hU_cube⟩

end OpenOrbitSystem

/-! ### Part 3B — General Fitting Decomposition & Nilpotent Trace Vanishing (Any Field `K`) -/

section FittingEngine

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
private lemma ker_pow_mono (C : Module.End K W) (k : ℕ) :
    LinearMap.ker (C ^ k) ≤ LinearMap.ker (C ^ (k + 1)) := by
  intro x hx; rw [LinearMap.mem_ker] at hx ⊢
  rw [pow_succ', mul_apply_eq_comp, hx, map_zero]

omit [FiniteDimensional K W] in
private lemma ker_pow_eq_succ_imp (C : Module.End K W) {k : ℕ}
    (h : LinearMap.ker (C ^ k) = LinearMap.ker (C ^ (k + 1))) :
    ∀ m : ℕ, LinearMap.ker (C ^ (k + m)) = LinearMap.ker (C ^ k) := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    apply le_antisymm
    · intro x hx; rw [LinearMap.mem_ker] at hx
      have hx' : C x ∈ LinearMap.ker (C ^ (k + m)) := by
        rw [LinearMap.mem_ker]
        have : (C ^ (k + (m + 1))) x = (C ^ (k + m)) (C x) := by
          rw [show k + (m + 1) = (k + m) + 1 by omega, pow_succ, mul_apply_eq_comp]
        rw [← this]; exact hx
      rw [ih] at hx'
      have hx2 : x ∈ LinearMap.ker (C ^ (k + 1)) := by
        rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp]; exact LinearMap.mem_ker.mp hx'
      rwa [← h] at hx2
    · intro x hx; rw [← ih] at hx; exact ker_pow_mono C (k + m) hx

lemma fitting_ker_stabilizes (C : Module.End K W) :
    ∀ m : ℕ, LinearMap.ker (C ^ (Module.finrank K W + m)) = LinearMap.ker (C ^ (Module.finrank K W)) := by
  set d := Module.finrank K W
  have hex : ∃ k ≤ d, LinearMap.ker (C ^ k) = LinearMap.ker (C ^ (k + 1)) := by
    by_contra hno; push Not at hno
    have hlt : ∀ k ≤ d, Module.finrank K (LinearMap.ker (C ^ k)) <
        Module.finrank K (LinearMap.ker (C ^ (k + 1))) := fun k hk =>
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (ker_pow_mono C k) (hno k hk))
    have hge : ∀ k ≤ d + 1, k ≤ Module.finrank K (LinearMap.ker (C ^ k)) := by
      intro k; induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih => intro hk; have h1 := ih (by omega); have h2 := hlt k (by omega); omega
    have htop := hge (d + 1) le_rfl
    have hle := Submodule.finrank_le (LinearMap.ker (C ^ (d + 1)))
    omega
  obtain ⟨k, hkd, hk⟩ := hex
  intro m
  have h1 : LinearMap.ker (C ^ (d + m)) = LinearMap.ker (C ^ k) := by
    rw [show d + m = k + (d - k + m) by omega]; exact ker_pow_eq_succ_imp C hk (d - k + m)
  have h2 : LinearMap.ker (C ^ d) = LinearMap.ker (C ^ k) := by
    rw [show d = k + (d - k) by omega]; exact ker_pow_eq_succ_imp C hk (d - k)
  rw [h1, h2]

/-- **Fitting Decomposition (`fitting_isCompl`):** `W = range (C ^ d) ⊕ ker (C ^ d)`. -/
theorem fitting_isCompl (C : Module.End K W) :
    IsCompl (LinearMap.range (C ^ Module.finrank K W)) (LinearMap.ker (C ^ Module.finrank K W)) := by
  set d := Module.finrank K W
  have hdisj : Disjoint (LinearMap.range (C ^ d)) (LinearMap.ker (C ^ d)) := by
    rw [Submodule.disjoint_def]; intro x hrx hkx
    rcases LinearMap.mem_range.mp hrx with ⟨y, rfl⟩
    rw [LinearMap.mem_ker] at hkx
    have hy2 : y ∈ LinearMap.ker (C ^ (d + d)) := by
      rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]; exact hkx
    rw [fitting_ker_stabilizes C d, LinearMap.mem_ker] at hy2; exact hy2
  have hcodisj : Codisjoint (LinearMap.range (C ^ d)) (LinearMap.ker (C ^ d)) := by
    rw [codisjoint_iff]; apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (C ^ d)) (LinearMap.ker (C ^ d))
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h1
    rw [h1, LinearMap.finrank_range_add_finrank_ker]
  exact ⟨hdisj, hcodisj⟩

omit [FiniteDimensional K W] in
lemma fitting_comm_preserves {C A : Module.End K W} (hcomm : C * A = A * C) :
    (∀ x ∈ LinearMap.range (C ^ Module.finrank K W), A x ∈ LinearMap.range (C ^ Module.finrank K W)) ∧
    (∀ x ∈ LinearMap.ker (C ^ Module.finrank K W), A x ∈ LinearMap.ker (C ^ Module.finrank K W)) := by
  have hpow : ∀ n : ℕ, C ^ n * A = A * C ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      calc C ^ (n + 1) * A = C ^ n * (C * A) := by rw [pow_succ, mul_assoc]
        _ = C ^ n * (A * C) := by rw [hcomm]
        _ = (C ^ n * A) * C := by rw [mul_assoc]
        _ = (A * C ^ n) * C := by rw [ih]
        _ = A * C ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
  constructor
  · intro x hx
    rcases LinearMap.mem_range.mp hx with ⟨y, rfl⟩
    refine LinearMap.mem_range.mpr ⟨A y, ?_⟩
    exact congrFun (congrArg DFunLike.coe (hpow (Module.finrank K W))) y
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrFun (congrArg DFunLike.coe (hpow (Module.finrank K W))) x
    change (C ^ Module.finrank K W) (A x) = A ((C ^ Module.finrank K W) x) at h
    rw [h, hx, map_zero]

lemma fitting_core_C_bijective (C : Module.End K W) :
    Function.Bijective (C.restrict (fitting_comm_preserves (C := C) (A := C) rfl).1) := by
  have hinj : Function.Injective (C.restrict (fitting_comm_preserves (C := C) (A := C) rfl).1) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨x, hx⟩ hker; rw [LinearMap.mem_ker] at hker
    have hCx : C x = 0 := congrArg Subtype.val hker
    rcases LinearMap.mem_range.mp hx with ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (C ^ (Module.finrank K W + 1)) := by
      rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp]; exact hCx
    rw [fitting_ker_stabilizes C 1, LinearMap.mem_ker] at hy
    exact Subtype.ext hy
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma trace_eq_trace_restrict_add {P Q : Submodule K W} (hCompl : IsCompl P Q)
    (A : Module.End K W) (hP : ∀ x ∈ P, A x ∈ P) (hQ : ∀ x ∈ Q, A x ∈ Q) :
    LinearMap.trace K W A =
      LinearMap.trace K P (A.restrict hP) + LinearMap.trace K Q (A.restrict hQ) := by
  let e : (P × Q) ≃ₗ[K] W := Submodule.prodEquivOfIsCompl P Q hCompl
  let g : Module.End K (P × Q) := e.symm.conj A
  have hgP : ∀ p : P, g (p, 0) = (A.restrict hP p, 0) := by
    intro p
    have h1 : e (A.restrict hP p, 0) = A (e (p, 0)) := by change (A p : W) + 0 = A (p.1 + 0); simp
    change e.symm (A (e (p, 0))) = (A.restrict hP p, 0); rw [← h1, e.symm_apply_apply]
  have hgQ : ∀ q : Q, g (0, q) = (0, A.restrict hQ q) := by
    intro q
    have h1 : e (0, A.restrict hQ q) = A (e (0, q)) := by change 0 + (A q : W) = A (0 + q.1); simp
    change e.symm (A (e (0, q))) = (0, A.restrict hQ q); rw [← h1, e.symm_apply_apply]
  let bP := Module.finBasis K P; let bQ := Module.finBasis K Q; let b := bP.prod bQ
  have htr : LinearMap.trace K W A = LinearMap.trace K (P × Q) g := by rw [LinearMap.trace_conj']
  rw [htr, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  congr 1
  · rw [LinearMap.trace_eq_matrix_trace K bP, Matrix.trace]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hgP]
  · rw [LinearMap.trace_eq_matrix_trace K bQ, Matrix.trace]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, hgQ]

private lemma algClosed_end_trace_eq_zero_of_pow_eq_zero {F : Type} [Field F] [IsAlgClosed F]
    {m : ℕ} :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n → ∀ (f : Module.End F V), f ^ m = 0 → LinearMap.trace F V f = 0
  | 0, V, _, _, _, hfin, f, _ => by
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin
      have h0 : f = 0 := LinearMap.ext (fun _ => Subsingleton.elim _ _)
      rw [h0, map_zero]
  | n + 1, V, _, _, _, hfin, f, hnil => by
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hfin]; exact Nat.succ_pos n)
      have hint : IsIntegral F f := Algebra.IsIntegral.isIntegral f
      let P : Polynomial F := minpoly F f
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P (ne_of_gt (minpoly.degree_pos hint))
      obtain ⟨q, hPq⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
      have hP_ne : P ≠ 0 := minpoly.ne_zero hint
      have hq_ne : q ≠ 0 := fun h0 => hP_ne (by rw [hPq, h0, mul_zero])
      have hq_deg : q.degree < P.degree := by
        rw [hPq, Polynomial.degree_mul, Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree hq_ne]
        exact_mod_cast (by omega : q.natDegree < 1 + q.natDegree)
      have haeval_q : Polynomial.aeval f q ≠ 0 := by
        intro h0
        have hle := minpoly.min F f (Polynomial.monic_mul_leadingCoeff_inv hq_ne)
          (by rw [map_mul, h0, zero_mul])
        have hdeg_eq : (q * Polynomial.C (q.leadingCoeff)⁻¹).degree = q.degree := by
          rw [Polynomial.degree_mul, Polynomial.degree_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)), add_zero]
        rw [hdeg_eq] at hle; exact not_lt_of_ge hle hq_deg
      have hex_w : ∃ w : V, (Polynomial.aeval f q) w ≠ 0 := by
        by_contra hno; push Not at hno; exact haeval_q (LinearMap.ext hno)
      obtain ⟨w, hw⟩ := hex_w
      set v := (Polynomial.aeval f q) w
      have hfv : f v = μ • v := by
        have hzero : (f - μ • (1 : Module.End F V)) v = 0 := by
          have h1 : f - μ • (1 : Module.End F V) = Polynomial.aeval f (Polynomial.X - Polynomial.C μ) := by
            simp [Algebra.smul_def]
          rw [h1]
          change ((Polynomial.aeval f (Polynomial.X - Polynomial.C μ)) * (Polynomial.aeval f q)) w = 0
          rw [← map_mul, ← hPq, minpoly.aeval F f]; rfl
        rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hzero
        exact hzero
      have hμ0 : μ = 0 := by
        have hpow_v : ∀ k : ℕ, (f ^ k) v = μ ^ k • v := by
          intro k; induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ', mul_apply_eq_comp, ihk, map_smul, hfv, pow_succ', smul_smul, mul_comm]
        have h0 : μ ^ m • v = 0 := by rw [← hpow_v m, hnil]; rfl
        by_contra hne; exact pow_ne_zero m hne ((smul_eq_zero.mp h0).resolve_right hw)
      let L : Submodule F V := Submodule.span F {v}
      have hL_act : ∀ x ∈ L, f x = 0 := by
        intro x hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, hfv, hμ0, zero_smul, smul_zero]
      have hL_fin : Module.finrank F L = 1 := finrank_span_singleton hw
      obtain ⟨Ksub, hLK⟩ := Submodule.exists_isCompl L
      let e : (L × Ksub) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl L Ksub hLK
      have hK_fin : Module.finrank F Ksub = n := by
        have h1 : Module.finrank F (L × Ksub) = Module.finrank F V := e.finrank_eq
        rw [Module.finrank_prod, hL_fin, hfin] at h1; omega
      let g : Module.End F (L × Ksub) := e.symm.conj f
      have hg_L : ∀ l : L, g (l, 0) = (0, 0) := by
        intro l
        have h1 : e (0, 0) = f (e (l, 0)) := by change (0 : V) + 0 = f (l.1 + 0); simp [hL_act l.1 l.2]
        change e.symm (f (e (l, 0))) = (0, 0); rw [← h1, e.symm_apply_apply]
      let hK : Module.End F Ksub := (LinearMap.snd F L Ksub).comp (g.comp (LinearMap.inr F L Ksub))
      have hg_snd : ∀ (l : L) (k : Ksub), (g (l, k)).2 = hK k := by
        intro l k; have hsplit : (l, k) = (l, 0) + (0, k) := by ext <;> simp
        rw [hsplit, map_add, hg_L l]; simp [hK]
      have hg_pow_snd : ∀ (t : ℕ) (l : L) (k : Ksub), ((g ^ t) (l, k)).2 = (hK ^ t) k := by
        intro t; induction t with
        | zero => intro _ _; simp
        | succ t iht =>
          intro l k; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
          have hstep := hg_snd ((g ^ t) (l, k)).1 ((g ^ t) (l, k)).2
          rw [Prod.mk.eta, iht l k] at hstep; exact hstep
      have hg_pow : ∀ t : ℕ, g ^ t = e.symm.conj (f ^ t) := by
        intro t; induction t with
        | zero => apply LinearMap.ext; intro x; simp [g, LinearEquiv.conj_apply]
        | succ t iht =>
          rw [pow_succ, pow_succ, iht]; apply LinearMap.ext; intro x; simp [g, LinearEquiv.conj_apply]
      have hK_nil : hK ^ m = 0 := by
        apply LinearMap.ext; intro k
        rw [← hg_pow_snd m 0 k, hg_pow m, hnil]; simp [LinearEquiv.conj_apply]
      have htrK : LinearMap.trace F Ksub hK = 0 := algClosed_end_trace_eq_zero_of_pow_eq_zero n hK_fin hK hK_nil
      let bL : Module.Basis (Fin 1) F L := Module.finBasisOfFinrankEq F L hL_fin
      let bK : Module.Basis (Fin n) F Ksub := Module.finBasisOfFinrankEq F Ksub hK_fin
      let b : Module.Basis (Fin 1 ⊕ Fin n) F (L × Ksub) := bL.prod bK
      rw [show LinearMap.trace F V f = LinearMap.trace F (L × Ksub) g from (LinearMap.trace_conj' f e.symm).symm,
        LinearMap.trace_eq_matrix_trace F b, Matrix.trace]
      simp only [Matrix.diag_apply, Fintype.sum_sum_type]
      have hL_diag : ∑ i : Fin 1, LinearMap.toMatrix b b g (Sum.inl i) (Sum.inl i) = 0 := by
        rw [Fin.sum_univ_one, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        simp [hg_L]
      have hK_diag : ∑ j : Fin n, LinearMap.toMatrix b b g (Sum.inr j) (Sum.inr j) = LinearMap.trace F Ksub hK := by
        rw [LinearMap.trace_eq_matrix_trace F bK, Matrix.trace]
        apply Finset.sum_congr rfl; intro j _
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
          Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
        simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, hg_snd]
      rw [hL_diag, hK_diag, htrK, add_zero]

/-- **Nilpotent Trace Vanishing Over EVERY Field `K` (`trace_eq_zero_of_pow_eq_zero`):** -/
theorem trace_eq_zero_of_pow_eq_zero (A : Module.End K W) {m : ℕ} (hnil : A ^ m = 0) :
    LinearMap.trace K W A = 0 := by
  let F := AlgebraicClosure K
  let φ : K →+* F := algebraMap K F
  let b := Module.finBasis K W
  let M : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) K := LinearMap.toMatrix b b A
  let Mlift : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) F := Matrix.of (fun i j => φ (M i j))
  have hLiftMul : ∀ P Q : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) K,
      Matrix.of (fun i j => φ ((P * Q) i j)) = Matrix.of (fun i j => φ (P i j)) * Matrix.of (fun i j => φ (Q i j)) := by
    intro P Q; ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul]
  have hLiftPow : ∀ t : ℕ, Mlift ^ t = Matrix.of (fun i j => φ ((M ^ t) i j)) := by
    intro t; induction t with
    | zero => ext i j; simp only [pow_zero, Matrix.one_apply, Matrix.of_apply]; by_cases h : i = j <;> simp [h]
    | succ t iht =>
      rw [pow_succ, pow_succ, iht]
      exact (hLiftMul (M ^ t) M).symm
  have hMnil : M ^ m = 0 := by
    have h := LinearMap.toMatrix_pow b A m
    rw [hnil, map_zero] at h
    exact h
  have hMlift_nil : (Matrix.toLin' Mlift) ^ m = 0 := by
    rw [← Matrix.toLin'_pow, hLiftPow, hMnil]
    have h0 : Matrix.of (fun i j => φ ((0 : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) K) i j)) = 0 := by
      ext i j; simp
    rw [h0]; exact map_zero Matrix.toLin'
  have htrF : LinearMap.trace F (Fin (Module.finrank K W) → F) (Matrix.toLin' Mlift) = 0 :=
    algClosed_end_trace_eq_zero_of_pow_eq_zero (Module.finrank F (Fin (Module.finrank K W) → F)) rfl
      (Matrix.toLin' Mlift) hMlift_nil
  have htrM : Mlift.trace = 0 := by
    rw [← htrF, LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin (Module.finrank K W)))]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hφ : φ (LinearMap.trace K W A) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace K b]
    have : φ M.trace = Mlift.trace := by simp only [Matrix.trace, Matrix.diag_apply, Mlift, Matrix.of_apply, map_sum]
    change φ M.trace = 0
    rw [this, htrM]
  exact φ.injective (hφ.trans (map_zero φ).symm)

end FittingEngine

/-! ### Part 3C — Fitting Core Reduction (`K ≅ K_reg`) & Kronecker `L_ε / L_η^T` Trace Vanishing -/

section FittingCoreReduction

variable {K VX WX VY WY VB WB : Type} [Field K]
variable [Fintype VX] [Fintype WX] [Fintype VY] [Fintype WY] [Fintype VB] [Fintype WB]
variable [DecidableEq VX] [DecidableEq WX] [DecidableEq VY] [DecidableEq WY] [DecidableEq VB] [DecidableEq WB]

lemma matrix_trace_eq_toLin'_trace {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α K) :
    M.trace = LinearMap.trace K (α → K) (Matrix.toLin' M) := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K α)]
  congr 1; ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma toLin'_mul_end {α : Type} [Fintype α] [DecidableEq α] (M N : Matrix α α K) :
    (Matrix.toLin' M : Module.End K (α → K)) * Matrix.toLin' N = Matrix.toLin' (M * N) :=
  (Matrix.toLin'_mul M N).symm

private lemma fitting_nil_cube_trace_zero {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (lC lX : Module.End K W)
    (hXW : ∀ x ∈ LinearMap.ker (lC ^ Module.finrank K W), lX x ∈ LinearMap.ker (lC ^ Module.finrank K W))
    (hX3 : lX * lX * lX = lC) :
    LinearMap.trace K (LinearMap.ker (lC ^ Module.finrank K W)) (lX.restrict hXW) = 0 := by
  set d := Module.finrank K W
  have hnil : (lX.restrict hXW) ^ (3 * d) = 0 := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    have hpow_eq : ∀ n : ℕ, (((lX.restrict hXW) ^ n) ⟨x, hx⟩).1 = (lX ^ n) x := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg lX ihn
    have h3 : lX ^ 3 = lC := by rw [pow_succ, pow_succ, pow_one]; exact hX3
    rw [hpow_eq, pow_mul, h3, LinearMap.mem_ker.mp hx]; rfl
  exact trace_eq_zero_of_pow_eq_zero (lX.restrict hXW) hnil

/-- **HEADLINE THEOREM 3A (`fittingCore_reduction`):**
For COMPLETELY ARBITRARY rectangular singular `(X, Y, B)` of any finite dimensions over ANY field `K`,
the Fitting decomposition `W = K_core ⊕ W₀` of `C = T₀³ = T₁³` on `W = (WX × WY → K)` satisfies:
1. `K_core` and `W₀` are complementary and invariant under `T₀, T₁, S, U`;
2. `T₀, T₁, S, U` all restrict to bijective linear automorphisms on `K_core`;
3. `P|_{K_core} : K_core ≃ₗ[K] E := P(K_core)` and all four restricted pencil maps
   `(X_i ⊗ Y_j)|_E : E ≃ₗ[K] K_core` are linear isomorphisms;
4. `tr(T₀) = tr(T₀|_{K_core})`, `tr(T₁) = tr(T₁|_{K_core})`, and `tr(S|_{K_core}) = tr(U|_{K_core})`;
5. `tr(S) - tr(U) = tr(S|_{W₀}) - tr(U|_{W₀})` identically! -/
theorem fittingCore_reduction (sys : OpenOrbitSystem K VX WX VY WY VB WB) :
    let W := (WX × WY) → K
    let lT0 : Module.End K W := Matrix.toLin' sys.T₀
    let lT1 : Module.End K W := Matrix.toLin' sys.T₁
    let lS  : Module.End K W := Matrix.toLin' sys.S
    let lU  : Module.End K W := Matrix.toLin' sys.U
    let lC  : Module.End K W := Matrix.toLin' sys.C
    let d := Module.finrank K W
    let Kcore := LinearMap.range (lC ^ d)
    let W0 := LinearMap.ker (lC ^ d)
    ∃ (_hCompl : IsCompl Kcore W0)
      (hT0K : ∀ x ∈ Kcore, lT0 x ∈ Kcore) (_hT0W : ∀ x ∈ W0, lT0 x ∈ W0)
      (hT1K : ∀ x ∈ Kcore, lT1 x ∈ Kcore) (_hT1W : ∀ x ∈ W0, lT1 x ∈ W0)
      (hSK  : ∀ x ∈ Kcore, lS x ∈ Kcore)  (hSW  : ∀ x ∈ W0, lS x ∈ W0)
      (hUK  : ∀ x ∈ Kcore, lU x ∈ Kcore)  (hUW  : ∀ x ∈ W0, lU x ∈ W0),
      Function.Bijective (lT0.restrict hT0K) ∧
      Function.Bijective (lT1.restrict hT1K) ∧
      Function.Bijective (lS.restrict hSK) ∧
      Function.Bijective (lU.restrict hUK) ∧
      (let lP : W →ₗ[K] ((VX × VY) → K) := Matrix.toLin' sys.P
       let E : Submodule K ((VX × VY) → K) := Submodule.map lP Kcore
       Function.Bijective (lP.restrict (p := Kcore) (q := E) (fun _ hx => Submodule.mem_map_of_mem hx)) ∧
       (∀ (X : Matrix WX VX K) (Y : Matrix WY VY K),
          (X = sys.X₀ ∨ X = sys.X₁) → (Y = sys.Y₀ ∨ Y = sys.Y₁) →
          ∃ hXY : ∀ e ∈ E, Matrix.toLin' (matKron X Y) e ∈ Kcore,
            Function.Bijective ((Matrix.toLin' (matKron X Y)).restrict (p := E) (q := Kcore) hXY))) ∧
      sys.T₀.trace = LinearMap.trace K Kcore (lT0.restrict hT0K) ∧
      sys.T₁.trace = LinearMap.trace K Kcore (lT1.restrict hT1K) ∧
      LinearMap.trace K Kcore (lS.restrict hSK) = LinearMap.trace K Kcore (lU.restrict hUK) ∧
      sys.S.trace - sys.U.trace =
        LinearMap.trace K W0 (lS.restrict hSW) - LinearMap.trace K W0 (lU.restrict hUW) := by
  intro W lT0 lT1 lS lU lC d Kcore W0
  have hCompl : IsCompl Kcore W0 := fitting_isCompl lC
  have hcomm0 : lC * lT0 = lT0 * lC := by simp only [W, lC, lT0, toLin'_mul_end, sys.C_comm_T0]
  have hcomm1 : lC * lT1 = lT1 * lC := by simp only [W, lC, lT1, toLin'_mul_end, sys.C_comm_T1]
  have hcommS : lC * lS = lS * lC := by simp only [W, lC, lS, toLin'_mul_end, sys.C_comm_S]
  have hcommU : lC * lU = lU * lC := by simp only [W, lC, lU, toLin'_mul_end, sys.C_comm_U]
  obtain ⟨hT0K, hT0W⟩ := fitting_comm_preserves hcomm0
  obtain ⟨hT1K, hT1W⟩ := fitting_comm_preserves hcomm1
  obtain ⟨hSK, hSW⟩ := fitting_comm_preserves hcommS
  obtain ⟨hUK, hUW⟩ := fitting_comm_preserves hcommU
  let q := lT0.restrict hT0K; let t1 := lT1.restrict hT1K
  let s := lS.restrict hSK; let u := lU.restrict hUK
  let c := lC.restrict (fitting_comm_preserves (C := lC) (A := lC) rfl).1
  have hc_bij : Function.Bijective c := fitting_core_C_bijective lC
  have hlT0_3 : lT0 * lT0 * lT0 = lC := by simp only [W, lT0, lC, OpenOrbitSystem.C, toLin'_mul_end]
  have hlT1_3 : lT1 * lT1 * lT1 = lC := by simp only [W, lT1, lC, sys.C_eq_T1_cube, toLin'_mul_end]
  have hlT0_sq_S : lT0 * lT0 = lS * lT1 := by simp only [W, lT0, lS, lT1, toLin'_mul_end, sys.T0_sq_eq_S_T1]
  have hlT0_sq_U : lT0 * lT0 = lT1 * lU := by simp only [W, lT0, lT1, lU, toLin'_mul_end, sys.T0_sq_eq_T1_U]
  have hlT1_sq_U : lT1 * lT1 = lU * lT0 := by simp only [W, lT1, lU, lT0, toLin'_mul_end, sys.T1_sq_eq_U_T0]
  have hlT1_sq_S : lT1 * lT1 = lT0 * lS := by simp only [W, lT1, lT0, lS, toLin'_mul_end, sys.T1_sq_eq_T0_S]
  have hc_q3 : c = q * q * q := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    exact (congrFun (congrArg DFunLike.coe hlT0_3) x).symm
  have hc_t13 : c = t1 * t1 * t1 := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    exact (congrFun (congrArg DFunLike.coe hlT1_3) x).symm
  have hq2_t1u : q * q = t1 * u := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    exact congrFun (congrArg DFunLike.coe hlT0_sq_U) x
  have ht12_uq : t1 * t1 = u * q := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    exact congrFun (congrArg DFunLike.coe hlT1_sq_U) x
  have ht12_qs : t1 * t1 = q * s := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    exact congrFun (congrArg DFunLike.coe hlT1_sq_S) x
  have hq_bij : Function.Bijective q := by
    have hinj : Function.Injective q := fun x y hxy => hc_bij.1 (by
      rw [hc_q3]; simp only [mul_apply_eq_comp, hxy])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have ht1_bij : Function.Bijective t1 := by
    have hinj : Function.Injective t1 := fun x y hxy => hc_bij.1 (by
      rw [hc_t13]; simp only [mul_apply_eq_comp, hxy])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hs_bij : Function.Bijective s := by
    have hinj : Function.Injective s := fun x y hxy => (ht1_bij.1.comp ht1_bij.1) (by
      change (t1 * t1) x = (t1 * t1) y; rw [ht12_qs]; simp only [mul_apply_eq_comp, hxy])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hu_bij : Function.Bijective u := by
    have hinj : Function.Injective u := fun x y hxy => (hq_bij.1.comp hq_bij.1) (by
      change (q * q) x = (q * q) y; rw [hq2_t1u]; simp only [mul_apply_eq_comp, hxy])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have htr_su : LinearMap.trace K Kcore s = LinearMap.trace K Kcore u := by
    let eq_iso : Kcore ≃ₗ[K] Kcore := LinearEquiv.ofBijective q hq_bij
    have hs_conj : s = eq_iso.symm.conj u := by
      apply LinearMap.ext; intro x; apply hq_bij.1
      change (q * s) x = q (eq_iso.symm (u (eq_iso x)))
      have h1 : q (eq_iso.symm (u (eq_iso x))) = u (q x) := by
        change eq_iso (eq_iso.symm (u (eq_iso x))) = u (eq_iso x); rw [eq_iso.apply_symm_apply]
      rw [h1, ← ht12_qs, ht12_uq]; rfl
    rw [hs_conj, LinearMap.trace_conj']
  have htr_T0 : sys.T₀.trace = LinearMap.trace K Kcore q := by
    rw [matrix_trace_eq_toLin'_trace, trace_eq_trace_restrict_add hCompl lT0 hT0K hT0W,
      fitting_nil_cube_trace_zero lC lT0 hT0W hlT0_3, add_zero]
  have htr_T1 : sys.T₁.trace = LinearMap.trace K Kcore t1 := by
    rw [matrix_trace_eq_toLin'_trace, trace_eq_trace_restrict_add hCompl lT1 hT1K hT1W,
      fitting_nil_cube_trace_zero lC lT1 hT1W hlT1_3, add_zero]
  have htr_diff : sys.S.trace - sys.U.trace =
      LinearMap.trace K W0 (lS.restrict hSW) - LinearMap.trace K W0 (lU.restrict hUW) := by
    rw [matrix_trace_eq_toLin'_trace sys.S, matrix_trace_eq_toLin'_trace sys.U,
      trace_eq_trace_restrict_add hCompl lS hSK hSW,
      trace_eq_trace_restrict_add hCompl lU hUK hUW, htr_su]; ring
  let lP : W →ₗ[K] ((VX × VY) → K) := Matrix.toLin' sys.P
  let E : Submodule K ((VX × VY) → K) := Submodule.map lP Kcore
  have hP_bij : Function.Bijective (lP.restrict (p := Kcore) (q := E) (fun x hx => Submodule.mem_map_of_mem hx)) := by
    constructor
    · intro x y hxy; apply hq_bij.1; apply Subtype.ext
      have hfactor : ∀ v : W, lT0 v = Matrix.toLin' (matKron sys.X₀ sys.Y₀) (lP v) := fun v => by
        simp only [lT0, lP, OpenOrbitSystem.T₀, Matrix.toLin'_mul]; rfl
      change lT0 x.1 = lT0 y.1
      rw [hfactor x.1, hfactor y.1]
      exact congrArg (Matrix.toLin' (matKron sys.X₀ sys.Y₀)) (congrArg Subtype.val hxy)
    · rintro ⟨e, he⟩; rcases Submodule.mem_map.mp he with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hXY_bij : ∀ (X : Matrix WX VX K) (Y : Matrix WY VY K),
      (X = sys.X₀ ∨ X = sys.X₁) → (Y = sys.Y₀ ∨ Y = sys.Y₁) →
      ∃ hXY : ∀ e ∈ E, Matrix.toLin' (matKron X Y) e ∈ Kcore,
        Function.Bijective ((Matrix.toLin' (matKron X Y)).restrict (p := E) (q := Kcore) hXY) := by
    intro X Y hX hY
    have haux : ∀ (lM : Module.End K W) (hMK : ∀ x ∈ Kcore, lM x ∈ Kcore)
        (hMbij : Function.Bijective (lM.restrict hMK))
        (hfac : ∀ v : W, lM v = Matrix.toLin' (matKron X Y) (lP v)),
        ∃ hXY : ∀ e ∈ E, Matrix.toLin' (matKron X Y) e ∈ Kcore,
          Function.Bijective ((Matrix.toLin' (matKron X Y)).restrict (p := E) (q := Kcore) hXY) := by
      intro lM hMK hMbij hfac
      have hXY : ∀ e ∈ E, Matrix.toLin' (matKron X Y) e ∈ Kcore := by
        intro e he; rcases Submodule.mem_map.mp he with ⟨x, hx, rfl⟩; rw [← hfac x]; exact hMK x hx
      refine ⟨hXY, ?_, ?_⟩
      · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
        rcases Submodule.mem_map.mp he₁ with ⟨x₁, hx₁, rfl⟩
        rcases Submodule.mem_map.mp he₂ with ⟨x₂, hx₂, rfl⟩
        have hm : lM.restrict hMK ⟨x₁, hx₁⟩ = lM.restrict hMK ⟨x₂, hx₂⟩ := by
          apply Subtype.ext; change lM x₁ = lM x₂
          rw [hfac x₁, hfac x₂]; exact congrArg Subtype.val heq
        exact Subtype.ext (congrArg lP (congrArg Subtype.val (hMbij.1 hm)))
      · intro y; obtain ⟨x, hx⟩ := hMbij.2 y
        refine ⟨⟨lP x.1, Submodule.mem_map_of_mem x.2⟩, ?_⟩
        apply Subtype.ext; change Matrix.toLin' (matKron X Y) (lP x.1) = y.1
        rw [← hfac x.1]; exact congrArg Subtype.val hx
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact haux lT0 hT0K hq_bij (fun v => by simp [lT0, lP, OpenOrbitSystem.T₀, Matrix.toLin'_mul])
    · exact haux lU hUK hu_bij (fun v => by simp [lU, lP, OpenOrbitSystem.U, Matrix.toLin'_mul])
    · exact haux lS hSK hs_bij (fun v => by simp [lS, lP, OpenOrbitSystem.S, Matrix.toLin'_mul])
    · exact haux lT1 hT1K ht1_bij (fun v => by simp [lT1, lP, OpenOrbitSystem.T₁, Matrix.toLin'_mul])
  exact ⟨hCompl, hT0K, hT0W, hT1K, hT1W, hSK, hSW, hUK, hUW,
    hq_bij, ht1_bij, hs_bij, hu_bij, ⟨hP_bij, hXY_bij⟩, htr_T0, htr_T1, htr_su, htr_diff⟩

/-- **HEADLINE THEOREM 3B (`fittingCore_iso_regular` — `K ≅ K_reg`):**
When the Fitting projection `Π_K` kills components outside `WXreg × WYreg` (which holds after
eliminating `J(0), J(∞), L_η^T` from `K_core` and `L_ε` from `Π_K`), the canonical projection
`φ : K_core ≃ₗ[K] K_reg ⊆ (WXreg × WYreg → K)` is an exact linear isomorphism transporting
`T₀|_{K_core}` to an invertible operator `Qreg` on `K_reg` with `T₀.trace = trace Qreg`! -/
theorem fittingCore_iso_regular
    {WXreg WXsing WYreg WYsing : Type}
    [Fintype WXreg] [Fintype WXsing] [Fintype WYreg] [Fintype WYsing]
    [DecidableEq WXreg] [DecidableEq WXsing] [DecidableEq WYreg] [DecidableEq WYsing]
    (sys : OpenOrbitSystem K VX (WXreg ⊕ WXsing) VY (WYreg ⊕ WYsing) VB WB)
    (hKillOther : ∀ (v : (WXreg ⊕ WXsing) × (WYreg ⊕ WYsing) → K),
      (∀ (x : WXreg) (y : WYreg), v (Sum.inl x, Sum.inl y) = 0) →
      (let lC : Module.End K ((WXreg ⊕ WXsing) × (WYreg ⊕ WYsing) → K) := Matrix.toLin' sys.C
       let d := Module.finrank K ((WXreg ⊕ WXsing) × (WYreg ⊕ WYsing) → K)
       let Kcore := LinearMap.range (lC ^ d)
       let W0 := LinearMap.ker (lC ^ d)
       let e := Submodule.prodEquivOfIsCompl Kcore W0 (fitting_isCompl lC)
       (e.symm v).1 = 0)) :
    let W := ((WXreg ⊕ WXsing) × (WYreg ⊕ WYsing)) → K
    let lT0 : Module.End K W := Matrix.toLin' sys.T₀
    let lC : Module.End K W := Matrix.toLin' sys.C
    let d := Module.finrank K W
    let Kcore := LinearMap.range (lC ^ d)
    let πReg : W →ₗ[K] (WXreg × WYreg → K) :=
      { toFun := fun v p => v (Sum.inl p.1, Sum.inl p.2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let Kreg : Submodule K (WXreg × WYreg → K) := Submodule.map πReg Kcore
    ∃ (φ : Kcore ≃ₗ[K] Kreg) (Qreg : Module.End K Kreg) (hT0K : ∀ x ∈ Kcore, lT0 x ∈ Kcore),
      Qreg = φ.conj (lT0.restrict hT0K) ∧ Function.Bijective Qreg ∧
      sys.T₀.trace = LinearMap.trace K Kreg Qreg := by
  intro W lT0 lC d Kcore πReg Kreg
  let W0 := LinearMap.ker (lC ^ d)
  let e := Submodule.prodEquivOfIsCompl Kcore W0 (fitting_isCompl lC)
  let φ_lin : Kcore →ₗ[K] Kreg :=
    πReg.restrict (p := Kcore) (q := Kreg) (fun x hx => Submodule.mem_map_of_mem hx)
  have hφ_bij : Function.Bijective φ_lin := by
    constructor
    · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hzero : ∀ (xr : WXreg) (yr : WYreg), (x - y) (Sum.inl xr, Sum.inl yr) = 0 := by
        intro xr yr
        have h := congrFun (congrArg Subtype.val hxy) (xr, yr)
        change x (Sum.inl xr, Sum.inl yr) = y (Sum.inl xr, Sum.inl yr) at h
        change x (Sum.inl xr, Sum.inl yr) - y (Sum.inl xr, Sum.inl yr) = 0
        rw [h, sub_self]
      have hK0 := hKillOther (x - y) hzero
      have hmem : x - y ∈ Kcore := Kcore.sub_mem hx hy
      have hproj : e.symm (x - y) = (⟨x - y, hmem⟩, 0) := by
        apply e.injective; rw [e.apply_symm_apply]; change (x - y) = (x - y) + 0; simp
      have h1 : (⟨x - y, hmem⟩ : Kcore) = 0 := (congrArg Prod.fst hproj).symm.trans hK0
      exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h1))
    · rintro ⟨y, hy⟩; rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let φ : Kcore ≃ₗ[K] Kreg := LinearEquiv.ofBijective φ_lin hφ_bij
  obtain ⟨_, hT0K, _, _, _, _, _, _, _, hT0_bij, _, _, _, _, htrT0, _, _, _⟩ := fittingCore_reduction sys
  let Qreg : Module.End K Kreg := φ.conj (lT0.restrict hT0K)
  refine ⟨φ, Qreg, hT0K, rfl, ?_, ?_⟩
  · change Function.Bijective (fun y => φ ((lT0.restrict hT0K) (φ.symm y)))
    exact φ.bijective.comp (hT0_bij.comp φ.symm.bijective)
  · rw [htrT0, LinearMap.trace_conj']

/-- **Singular-Block Core Elimination (`kronecker_LetaT_core_vanishes`):**
Every vector in a Fitting core `K_core` where `(X₀ ⊗ Y₀)(E) = (X₁ ⊗ Y₀)(E) = K_core` vanishes
identically on every Kronecker `L_η^T` block of `X`. -/
theorem kronecker_LetaT_core_vanishes (η : ℕ) {WY VY : Type}
    (X₀ X₁ : Matrix (Fin (η + 1)) (Fin η) K)
    (hX₀ : ∀ (i : Fin (η + 1)) (j : Fin η), X₀ i j = if i.val = j.val then 1 else 0)
    (hX₁ : ∀ (i : Fin (η + 1)) (j : Fin η), X₁ i j = if i.val = j.val + 1 then 1 else 0)
    (Y₀ : Matrix WY VY K) [Fintype VY]
    (Ksub : Set ((Fin (η + 1) × WY) → K)) (Esub : Set ((Fin η × VY) → K))
    (hIm0 : ∀ k ∈ Ksub, ∃ e ∈ Esub, k = Matrix.toLin' (matKron X₀ Y₀) e)
    (hIm1 : ∀ e ∈ Esub, Matrix.toLin' (matKron X₁ Y₀) e ∈ Ksub) :
    ∀ k ∈ Ksub, ∀ (i : Fin (η + 1)) (wy : WY), k (i, wy) = 0 := by
  have hshift : ∀ (e : Fin η × VY → K) (j : Fin η) (wy : WY),
      Matrix.toLin' (matKron X₁ Y₀) e (⟨j.val + 1, by omega⟩, wy) =
        Matrix.toLin' (matKron X₀ Y₀) e (⟨j.val, by omega⟩, wy) := by
    intro e j wy
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, matKron, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro j' _; apply Finset.sum_congr rfl; intro vy _
    rw [hX₁, hX₀]; simp
  have hbot : ∀ (e : Fin η × VY → K) (wy : WY),
      Matrix.toLin' (matKron X₀ Y₀) e (Fin.last η, wy) = 0 := by
    intro e wy
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, matKron, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro vy _
    rw [hX₀]
    have hne : η ≠ j.val := by omega
    simp [Fin.last, hne]
  have hdown : ∀ (r : ℕ) (hr : r ≤ η), ∀ k ∈ Ksub, ∀ wy : WY, k (⟨η - r, by omega⟩, wy) = 0 := by
    intro r; induction r with
    | zero => intro _ k hk wy; obtain ⟨e, _, rfl⟩ := hIm0 k hk; simpa [Fin.last] using hbot e wy
    | succ r ih =>
      intro hr k hk wy; obtain ⟨e, he, rfl⟩ := hIm0 k hk
      have h2 := ih (by omega) _ (hIm1 e he) wy
      have hidx : (⟨η - r, by omega⟩ : Fin (η + 1)) = ⟨(⟨η - (r + 1), by omega⟩ : Fin η).val + 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hidx, hshift e ⟨η - (r + 1), by omega⟩ wy] at h2; exact h2
  intro k hk i wy
  have hi : i = ⟨η - (η - i.val), by omega⟩ := by apply Fin.ext; dsimp only; omega
  rw [hi]; exact hdown (η - i.val) (by omega) k hk wy

/-- **Proposition 3.3(1) — Exact `(P1)` Diagonal-Trace Vanishing on `L_ε` for ALL `ε`:** -/
theorem kronecker_Leps_P1_trace_zero (ε : ℕ)
    (X₀ X₁ : Matrix (Fin ε) (Fin (ε + 1)) K)
    (hX₀ : ∀ (i : Fin ε) (j : Fin (ε + 1)), X₀ i j = if i.val = j.val then 1 else 0)
    (hX₁ : ∀ (i : Fin ε) (j : Fin (ε + 1)), X₁ i j = if i.val + 1 = j.val then 1 else 0)
    (M : Matrix (Fin (ε + 1)) (Fin ε) K) (y : K) (hy : y ≠ 0)
    (hP1 : X₀ * M * X₀ = y • (X₁ * M * X₁)) :
    (X₀ * M).trace = 0 ∧ (X₁ * M).trace = 0 := by
  have hXM0 : ∀ (i j : Fin ε), (X₀ * M) i j = M ⟨i.val, by omega⟩ j := by
    intro i j; simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin (ε + 1))]
    · rw [hX₀]; simp
    · intro k _ hk; rw [hX₀]; simp [show i.val ≠ k.val from fun h => hk (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hXM1 : ∀ (i j : Fin ε), (X₁ * M) i j = M ⟨i.val + 1, by omega⟩ j := by
    intro i j; simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (ε + 1))]
    · rw [hX₁]; simp
    · intro k _ hk; rw [hX₁]; simp [show i.val + 1 ≠ k.val from fun h => hk (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hEntry : ∀ (i : Fin ε) (j : Fin (ε + 1)),
      (if hj : j.val < ε then M ⟨i.val, by omega⟩ ⟨j.val, hj⟩ else 0) =
      y * (if hj : 0 < j.val then M ⟨i.val + 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 0) := by
    intro i j
    have h := congrFun (congrFun hP1 i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
    have hL : (∑ k : Fin ε, (X₀ * M) i k * X₀ k j) =
        if hj : j.val < ε then M ⟨i.val, by omega⟩ ⟨j.val, hj⟩ else 0 := by
      by_cases hj : j.val < ε
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin ε)]
        · rw [hXM0, hX₀]; simp
        · intro k _ hk; rw [hX₀]; simp [show k.val ≠ j.val from fun h => hk (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k _; rw [hX₀]; simp [show k.val ≠ j.val by omega]
    have hR : (∑ k : Fin ε, (X₁ * M) i k * X₁ k j) =
        if hj : 0 < j.val then M ⟨i.val + 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 0 := by
      by_cases hj : 0 < j.val
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin ε)]
        · rw [hXM1, hX₁]; simp [Nat.sub_add_cancel hj]
        · intro k _ hk; rw [hX₁]
          have hne : k.val + 1 ≠ j.val := fun h => hk (Fin.ext (by dsimp only; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k _; rw [hX₁]; simp [show k.val + 1 ≠ j.val by omega]
    rw [hL, hR] at h; exact h
  have hcol0 : ∀ (i : Fin ε), M ⟨i.val, by omega⟩ ⟨0, by have := i.isLt; omega⟩ = 0 := by
    intro i; have hi0 : 0 < ε := by have := i.isLt; omega
    simpa [hi0] using hEntry i ⟨0, by omega⟩
  have hcolLast : ∀ (i : Fin ε) (hε : 0 < ε), M ⟨i.val + 1, by omega⟩ ⟨ε - 1, by omega⟩ = 0 := by
    intro i hε; have h := hEntry i ⟨ε, by omega⟩
    simp only [lt_irrefl, ↓reduceDIte, hε] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hy
  have hstep : ∀ (r c : ℕ) (hr : r < ε) (hc0 : 0 < c) (hc : c < ε),
      M ⟨r, by omega⟩ ⟨c, hc⟩ = y * M ⟨r + 1, by omega⟩ ⟨c - 1, by omega⟩ := fun r c hr hc0 hc => by
    simpa [hc, hc0] using hEntry ⟨r, hr⟩ ⟨c, by omega⟩
  have hlow : ∀ (c r : ℕ) (hrc : r + c < ε), M ⟨r, by omega⟩ ⟨c, by omega⟩ = 0 := by
    intro c; induction c with
    | zero => intro r hr; exact hcol0 ⟨r, by omega⟩
    | succ c ih =>
      intro r hrc
      rw [hstep r (c + 1) (by omega) (Nat.succ_pos c) (by omega)]
      simp only [Nat.add_sub_cancel]; rw [ih (r + 1) (by omega), mul_zero]
  have hhigh : ∀ (d r : ℕ) (hε : 0 < ε) (hd : d < ε) (hr : r ≤ ε) (hsum : ε ≤ r + (ε - 1 - d)),
      M ⟨r, by omega⟩ ⟨ε - 1 - d, by omega⟩ = 0 := by
    intro d; induction d with
    | zero =>
      intro r hε _ hr hsum
      have h := hcolLast ⟨r - 1, by omega⟩ hε
      have hreq : (⟨r - 1 + 1, by omega⟩ : Fin (ε + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp only; omega
      rw [hreq] at h; simpa using h
    | succ d ih =>
      intro r hε hd hr hsum
      have h1 := hstep (r - 1) (ε - 1 - d) (by omega) (by omega) (by omega)
      rw [ih (r - 1) hε (by omega) (by omega) (by omega)] at h1
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left hy
      have hreq : (⟨r - 1 + 1, by omega⟩ : Fin (ε + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp only; omega
      have hceq : (⟨ε - 1 - d - 1, by omega⟩ : Fin ε) = ⟨ε - 1 - (d + 1), by omega⟩ := by apply Fin.ext; dsimp only; omega
      rw [hreq, hceq] at h2; exact h2
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply]; apply Finset.sum_eq_zero; intro i _; rw [hXM0 i i]
    by_cases h : i.val + i.val < ε
    · exact hlow i.val i.val h
    · have hε : 0 < ε := by have := i.isLt; omega
      have hhi := hhigh (ε - 1 - i.val) i.val hε (by omega) (by omega) (by omega)
      have hceq : (⟨ε - 1 - (ε - 1 - i.val), by omega⟩ : Fin ε) = i := by apply Fin.ext; dsimp only; omega
      rw [hceq] at hhi; exact hhi
  · simp only [Matrix.trace, Matrix.diag_apply]; apply Finset.sum_eq_zero; intro i _; rw [hXM1 i i]
    by_cases h : (i.val + 1) + i.val < ε
    · exact hlow i.val (i.val + 1) h
    · have hε : 0 < ε := by have := i.isLt; omega
      have hhi := hhigh (ε - 1 - i.val) (i.val + 1) hε (by omega) (by omega) (by omega)
      have hceq : (⟨ε - 1 - (ε - 1 - i.val), by omega⟩ : Fin ε) = i := by apply Fin.ext; dsimp only; omega
      rw [hceq] at hhi; exact hhi

/-- **Proposition 3.3(1) — Exact `(P1)` Diagonal-Trace Vanishing on `L_η^T` for ALL `η`:** -/
theorem kronecker_LetaT_P1_trace_zero (η : ℕ)
    (X₀ X₁ : Matrix (Fin (η + 1)) (Fin η) K)
    (hX₀ : ∀ (i : Fin (η + 1)) (j : Fin η), X₀ i j = if i.val = j.val then 1 else 0)
    (hX₁ : ∀ (i : Fin (η + 1)) (j : Fin η), X₁ i j = if i.val = j.val + 1 then 1 else 0)
    (M : Matrix (Fin η) (Fin (η + 1)) K) (y : K) (hy : y ≠ 0)
    (hP1 : X₀ * M * X₀ = y • (X₁ * M * X₁)) :
    (X₀ * M).trace = 0 ∧ (X₁ * M).trace = 0 := by
  have hP1T : X₀ᵀ * Mᵀ * X₀ᵀ = y • (X₁ᵀ * Mᵀ * X₁ᵀ) := by
    have h := congrArg Matrix.transpose hP1
    simp only [Matrix.transpose_mul, Matrix.transpose_smul] at h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at h; exact h
  have htr := kronecker_Leps_P1_trace_zero η X₀ᵀ X₁ᵀ
    (fun i j => by simp [Matrix.transpose_apply, hX₀, eq_comm])
    (fun i j => by simp [Matrix.transpose_apply, hX₁, eq_comm]) Mᵀ y hy hP1T
  exact ⟨by rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.trace_mul_comm]; exact htr.1,
         by rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.trace_mul_comm]; exact htr.2⟩

end FittingCoreReduction

/-! ==========================================================================
## Part 4 — Jacobian-3 Hensel Lemma & All-Dimension Entailment for Open Orbits `{9/12, 15, 23, 26, 27, 29}`
========================================================================== -/

section HenselAndOpenOrbitsEntailment

/-- **HEADLINE THEOREM 4A — All-Order Jacobian-3 Hensel Ideal Lemma (`hensel_jacobian3_ideal`):**
Over ANY field `K` with `(3 : K) ≠ 0`, in ANY commutative `K`-algebra `R` with nilpotent elements
`s, t : R` (`s ^ M = 0`, `t ^ M = 0`), setting `u = 1 + s` and `v = 1 + t`:
`s`, `t`, and `1 - u * v` ALL belong to `Ideal.span {1 - u ^ 2 * v, 1 - u * v ^ 2}`! -/
theorem hensel_jacobian3_ideal {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (h3 : (3 : K) ≠ 0) (s t : R) {M : ℕ} (hs : s ^ M = 0) (ht : t ^ M = 0) :
    let u := 1 + s
    let v := 1 + t
    let I : Ideal R := Ideal.span {1 - u ^ 2 * v, 1 - u * v ^ 2}
    s ∈ I ∧ t ∈ I ∧ 1 - u * v ∈ I := by
  intro u v I
  let J : Ideal R := Ideal.span {s, t}
  have hsJ : s ∈ J := Ideal.subset_span (by simp)
  have htJ : t ∈ J := Ideal.subset_span (by simp)
  have hf1 : 1 - u ^ 2 * v ∈ I := Ideal.subset_span (by simp)
  have hf2 : 1 - u * v ^ 2 ∈ I := Ideal.subset_span (by simp)
  have h3s_id : (3 : R) * s = -(2 * (1 - u ^ 2 * v) - (1 - u * v ^ 2)) -
      (2 * (s * s) + 2 * (s * t) - t * t + 2 * (s * s * t) - s * t * t) := by simp only [u, v]; ring
  have h3t_id : (3 : R) * t = -(2 * (1 - u * v ^ 2) - (1 - u ^ 2 * v)) -
      (2 * (t * t) + 2 * (s * t) - s * s + 2 * (s * t * t) - s * s * t) := by simp only [u, v]; ring
  have hdiv3 : ∀ (L : Ideal R) (x : R), (3 : R) * x ∈ L → x ∈ L := by
    intro L x h3x
    have hsmul : algebraMap K R (3⁻¹ : K) * ((3 : R) * x) ∈ L := L.mul_mem_left _ h3x
    have hinv : algebraMap K R (3⁻¹ : K) * (3 : R) = 1 := by
      have : (3 : R) = algebraMap K R (3 : K) := (map_ofNat (algebraMap K R) 3).symm
      rw [this, ← map_mul, inv_mul_cancel₀ h3, map_one]
    rw [← mul_assoc, hinv, one_mul] at hsmul; exact hsmul
  have hstep : ∀ k : ℕ, 1 ≤ k → s ∈ I ⊔ J ^ k ∧ t ∈ I ⊔ J ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · rw [pow_one]; exact ⟨Ideal.mem_sup_right hsJ, Ideal.mem_sup_right htJ⟩
      · obtain ⟨hs_k, ht_k⟩ := ih (Nat.succ_pos k)
        have hmul_mem : ∀ x y : R, x ∈ I ⊔ J ^ (k + 1) → y ∈ J → x * y ∈ I ⊔ J ^ (k + 2) := by
          intro x y hx hy
          rcases Submodule.mem_sup.mp hx with ⟨a, haI, b, hbJ, rfl⟩
          rw [add_mul]
          exact Submodule.add_mem _ (Ideal.mem_sup_left (I.mul_mem_right y haI))
            (Ideal.mem_sup_right (by rw [pow_succ]; exact Ideal.mul_mem_mul hbJ hy))
        have hss := hmul_mem s s hs_k hsJ; have hst := hmul_mem s t hs_k htJ
        have htt := hmul_mem t t ht_k htJ
        have hsst : s * s * t ∈ I ⊔ J ^ (k + 2) := Ideal.mul_mem_right t _ hss
        have hstt : s * t * t ∈ I ⊔ J ^ (k + 2) := Ideal.mul_mem_right t _ hst
        have hlin1 : -(2 * (1 - u ^ 2 * v) - (1 - u * v ^ 2)) ∈ I ⊔ J ^ (k + 2) :=
          Ideal.mem_sup_left (I.neg_mem (I.sub_mem (I.mul_mem_left 2 hf1) hf2))
        have hlin2 : -(2 * (1 - u * v ^ 2) - (1 - u ^ 2 * v)) ∈ I ⊔ J ^ (k + 2) :=
          Ideal.mem_sup_left (I.neg_mem (I.sub_mem (I.mul_mem_left 2 hf2) hf1))
        have h3s : (3 : R) * s ∈ I ⊔ J ^ (k + 2) := by
          rw [h3s_id]
          exact (I ⊔ J ^ (k + 2)).sub_mem hlin1 ((I ⊔ J ^ (k + 2)).sub_mem ((I ⊔ J ^ (k + 2)).add_mem
            ((I ⊔ J ^ (k + 2)).sub_mem ((I ⊔ J ^ (k + 2)).add_mem
              ((I ⊔ J ^ (k + 2)).mul_mem_left 2 hss) ((I ⊔ J ^ (k + 2)).mul_mem_left 2 hst)) htt)
            ((I ⊔ J ^ (k + 2)).mul_mem_left 2 hsst)) hstt)
        have h3t : (3 : R) * t ∈ I ⊔ J ^ (k + 2) := by
          rw [h3t_id]
          exact (I ⊔ J ^ (k + 2)).sub_mem hlin2 ((I ⊔ J ^ (k + 2)).sub_mem ((I ⊔ J ^ (k + 2)).add_mem
            ((I ⊔ J ^ (k + 2)).sub_mem ((I ⊔ J ^ (k + 2)).add_mem
              ((I ⊔ J ^ (k + 2)).mul_mem_left 2 htt) ((I ⊔ J ^ (k + 2)).mul_mem_left 2 hst)) hss)
            ((I ⊔ J ^ (k + 2)).mul_mem_left 2 hstt)) hsst)
        exact ⟨hdiv3 _ s h3s, hdiv3 _ t h3t⟩
  have hJnil : J ^ (2 * M + 1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    have hpow_le : ∀ n : ℕ, J ^ n ≤ Ideal.span {x : R | ∃ a b : ℕ, a + b = n ∧ x = s ^ a * t ^ b} := by
      intro n; induction n with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
        exact Ideal.subset_span ⟨0, 0, rfl, by simp⟩
      | succ n ihn =>
        rw [pow_succ, Ideal.mul_le]; intro x hx y hy
        have hx' := ihn hx
        rcases Ideal.mem_span_pair.mp hy with ⟨c, d, rfl⟩
        rw [mul_add]
        have hms : x * (c * s) ∈ Ideal.span {z : R | ∃ a b : ℕ, a + b = n + 1 ∧ z = s ^ a * t ^ b} := by
          rw [show x * (c * s) = c * (x * s) by ring]; apply Ideal.mul_mem_left
          refine Submodule.span_induction (p := fun w _ =>
            w * s ∈ Ideal.span {z : R | ∃ a b : ℕ, a + b = n + 1 ∧ z = s ^ a * t ^ b})
            ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact Ideal.add_mem _ h1 h2)
            (fun r _ _ hw => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hw) hx'
          rintro z ⟨a, b, hab, rfl⟩; exact Ideal.subset_span ⟨a + 1, b, by omega, by rw [pow_succ]; ring⟩
        have hmt : x * (d * t) ∈ Ideal.span {z : R | ∃ a b : ℕ, a + b = n + 1 ∧ z = s ^ a * t ^ b} := by
          rw [show x * (d * t) = d * (x * t) by ring]; apply Ideal.mul_mem_left
          refine Submodule.span_induction (p := fun w _ =>
            w * t ∈ Ideal.span {z : R | ∃ a b : ℕ, a + b = n + 1 ∧ z = s ^ a * t ^ b})
            ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact Ideal.add_mem _ h1 h2)
            (fun r _ _ hw => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hw) hx'
          rintro z ⟨a, b, hab, rfl⟩; exact Ideal.subset_span ⟨a, b + 1, by omega, by rw [pow_succ]; ring⟩
        exact Ideal.add_mem _ hms hmt
    intro x hx
    refine Submodule.span_induction (p := fun w _ => w = 0) ?_ rfl
      (fun _ _ _ _ h1 h2 => by rw [h1, h2, add_zero]) (fun _ _ _ hw => by rw [hw, smul_zero])
      (hpow_le (2 * M + 1) hx)
    rintro z ⟨a, b, hab, rfl⟩
    by_cases ha : M ≤ a
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha; rw [pow_add, hs, zero_mul, zero_mul]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ b by omega); rw [pow_add, ht, zero_mul, mul_zero]
  obtain ⟨hsI, htI⟩ := hstep (2 * M + 1) (by omega)
  rw [hJnil, sup_bot_eq] at hsI htI
  refine ⟨hsI, htI, ?_⟩
  rw [show 1 - u * v = -(s + t + s * t) by simp only [u, v]; ring]
  exact I.neg_mem (I.add_mem (I.add_mem hsI htI) (I.mul_mem_right t hsI))

/-- Core operator entailment: when `(X, Y)` are invertible (`X₀, X₁, Y₀` invertible) and `B` is
arbitrary rectangular singular, `tr(S) = tr(U)` over EVERY field `K`! -/
theorem openOrbitSystem_invertible_XY_trace_S_eq_U
    {K VX WX VY WY VB WB : Type} [Field K]
    [Fintype VX] [Fintype WX] [Fintype VY] [Fintype WY] [Fintype VB] [Fintype WB]
    [DecidableEq VX] [DecidableEq WX] [DecidableEq VY] [DecidableEq WY] [DecidableEq VB] [DecidableEq WB]
    (sys : OpenOrbitSystem K VX WX VY WY VB WB)
    (hX₀ : MatInvertible sys.X₀) (hX₁ : MatInvertible sys.X₁) (hY₀ : MatInvertible sys.Y₀) :
    sys.S.trace = sys.U.trace := by
  obtain ⟨_, _, _, _, _, _, hSW, _, hUW, _, _, _, _, _, _, _, _, hdiff⟩ := fittingCore_reduction sys
  obtain ⟨hS3, hU3⟩ := sys.invertible_XY_S_U_cube hX₀ hX₁ hY₀
  let W := (WX × WY) → K
  let lS : Module.End K W := Matrix.toLin' sys.S
  let lU : Module.End K W := Matrix.toLin' sys.U
  let lC : Module.End K W := Matrix.toLin' sys.C
  have hS_W0 := fitting_nil_cube_trace_zero lC lS hSW (by simp only [W, lS, lC, toLin'_mul_end, hS3])
  have hU_W0 := fitting_nil_cube_trace_zero lC lU hUW (by simp only [W, lU, lC, toLin'_mul_end, hU3])
  rw [hS_W0, hU_W0, sub_self] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma matInvertible_transpose {K α β : Type} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : Matrix α β K} (h : MatInvertible M) : MatInvertible Mᵀ := by
  rcases h with ⟨N, hR, hL⟩
  exact ⟨Nᵀ, by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one],
             by rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]⟩

/-- **HEADLINE THEOREM 4B (`openOrbit1_invertible_XY_entails`):**
**All-Dimension Entailment for Open Orbit 1 `{9, 15, 23, 26, 27, 29}`:**
Over EVERY field `K`, for ANY finite wire dimensions `Dom : Fin 6 → Type`, whenever arms `A` (`X`)
and `C` (`Y`) are invertible and arm `B` is **COMPLETELY ARBITRARY (rectangular / singular!)**,
the 6 premises of `openOrbit1Prem` FORCE target agreement `evalFullTNK T₀ = evalFullTNK T₁`! -/
theorem openOrbit1_invertible_XY_entails {K : Type} [Field K]
    (Dom : Fin 6 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (hInvA0 : MatInvertible (thetaArmA T₀)) (hInvA1 : MatInvertible (thetaArmA T₁))
    (hInvC0 : MatInvertible (thetaArmC T₀))
    (hPrem : ∀ S ∈ openOrbit1Prem,
      evalSubTNK theta222Inc T₀ S (boundaryLegs theta222Inc S) =
        evalSubTNK theta222Inc T₁ S (boundaryLegs theta222Inc S)) :
    evalFullTNK theta222Inc T₀ ∅ emptyLegAssign =
      evalFullTNK theta222Inc T₁ ∅ emptyLegAssign := by
  let L₀ : Matrix (Dom 0 × Dom 2) (Dom 1) K := Matrix.of fun p ib => thetaLeftHub T₀ p.1 ib p.2
  let L₁ : Matrix (Dom 0 × Dom 2) (Dom 1) K := Matrix.of fun p ib => thetaLeftHub T₁ p.1 ib p.2
  let B₀ : Matrix (Dom 1) (Dom 4) K := thetaArmB T₀
  let B₁ : Matrix (Dom 1) (Dom 4) K := thetaArmB T₁
  let R₀ : Matrix (Dom 4) (Dom 3 × Dom 5) K := Matrix.of fun jb q => thetaRightHub T₀ q.1 jb q.2
  let R₁ : Matrix (Dom 4) (Dom 3 × Dom 5) K := Matrix.of fun jb q => thetaRightHub T₁ q.1 jb q.2
  let X₀ : Matrix (Dom 3) (Dom 0) K := (thetaArmA T₀)ᵀ
  let X₁ : Matrix (Dom 3) (Dom 0) K := (thetaArmA T₁)ᵀ
  let Y₀ : Matrix (Dom 5) (Dom 2) K := (thetaArmC T₀)ᵀ
  let Y₁ : Matrix (Dom 5) (Dom 2) K := (thetaArmC T₁)ᵀ
  have h26 : L₀ * B₀ * R₀ = L₁ * B₁ * R₁ := by
    ext ⟨ia, ic⟩ ⟨ja, jc⟩
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 11)) := fun l => match l with
      | ⟨0, _⟩ => ia | ⟨2, _⟩ => ic | ⟨3, _⟩ => ja | ⟨5, _⟩ => jc
      | ⟨1, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 11) (by simp [openOrbit1Prem])) x
    rw [theta222_eval_11, theta222_eval_11] at h
    simp only [Matrix.mul_apply, Finset.sum_mul]
    simp only [L₀, L₁, B₀, B₁, R₀, R₁, Matrix.of_apply]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact h
  have h9 : matKron X₀ (1 : Matrix (Dom 2) (Dom 2) K) * L₀ = matKron X₁ (1 : Matrix (Dom 2) (Dom 2) K) * L₁ := by
    ext ⟨ja, ic⟩ ib
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 5)) := fun l => match l with
      | ⟨1, _⟩ => ib | ⟨2, _⟩ => ic | ⟨3, _⟩ => ja
      | ⟨0, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 5) (by simp [openOrbit1Prem])) x
    rw [theta222_eval_5, theta222_eval_5] at h
    have hev : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        (matKron (thetaArmA T)ᵀ (1 : Matrix (Dom 2) (Dom 2) K) *
          Matrix.of fun (p : Dom 0 × Dom 2) (ib' : Dom 1) => thetaLeftHub T p.1 ib' p.2) (ja, ic) ib =
        ∑ ia : Dom 0, thetaLeftHub T ia ib ic * thetaArmA T ia ja := by
      intro T; simp only [Matrix.mul_apply, matKron, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro ia _
      rw [Finset.sum_eq_single ic]
      · simp [mul_comm]
      · intro ic' _ hic'; simp [Ne.symm hic']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp only [X₀, X₁, L₀, L₁]; rw [hev T₀, hev T₁]; exact h
  have h15 : matKron X₀ Y₀ * L₀ * B₀ = matKron X₁ Y₁ * L₁ * B₁ := by
    ext ⟨ja, jc⟩ jb
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 29)) := fun l => match l with
      | ⟨3, _⟩ => ja | ⟨4, _⟩ => jb | ⟨5, _⟩ => jc
      | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 29) (by simp [openOrbit1Prem])) x
    rw [theta222_eval_29, theta222_eval_29] at h
    have hev : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        (matKron (thetaArmA T)ᵀ (thetaArmC T)ᵀ *
          (Matrix.of fun (p : Dom 0 × Dom 2) (ib' : Dom 1) => thetaLeftHub T p.1 ib' p.2) * thetaArmB T) (ja, jc) jb =
        ∑ ia, ∑ ib, ∑ ic, thetaLeftHub T ia ib ic * thetaArmA T ia ja * thetaArmB T ib jb * thetaArmC T ic jc := by
      intro T; simp only [Matrix.mul_apply, matKron, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
      let e3 : (Dom 1 × Dom 0 × Dom 2) ≃ (Dom 0 × Dom 1 × Dom 2) :=
        { toFun := fun ⟨ib, ia, ic⟩ => ⟨ia, ib, ic⟩, invFun := fun ⟨ia, ib, ic⟩ => ⟨ib, ia, ic⟩
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e3]
      apply Finset.sum_congr rfl; intro ⟨_, _, _⟩ _; dsimp [e3]; ring
    simp only [X₀, X₁, Y₀, Y₁, L₀, L₁, B₀, B₁]; rw [hev T₀, hev T₁]; exact h
  have h23 : B₀ * R₀ * matKron X₀ Y₀ = B₁ * R₁ * matKron X₁ Y₁ := by
    ext ib ⟨ia, ic⟩
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 30)) := fun l => match l with
      | ⟨0, _⟩ => ia | ⟨1, _⟩ => ib | ⟨2, _⟩ => ic
      | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 30) (by simp [openOrbit1Prem])) x
    rw [theta222_eval_30, theta222_eval_30] at h
    have hev : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        (thetaArmB T * (Matrix.of fun (jb' : Dom 4) (q : Dom 3 × Dom 5) => thetaRightHub T q.1 jb' q.2) *
          matKron (thetaArmA T)ᵀ (thetaArmC T)ᵀ) ib (ia, ic) =
        ∑ ja, ∑ jb, ∑ jc, thetaArmA T ia ja * thetaArmB T ib jb * thetaArmC T ic jc * thetaRightHub T ja jb jc := by
      intro T; simp only [Matrix.mul_apply, matKron, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
      let e3 : (Dom 3 × Dom 5 × Dom 4) ≃ (Dom 3 × Dom 4 × Dom 5) :=
        { toFun := fun ⟨ja, jc, jb⟩ => ⟨ja, jb, jc⟩, invFun := fun ⟨ja, jb, jc⟩ => ⟨ja, jc, jb⟩
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e3]
      apply Finset.sum_congr rfl; intro ⟨_, _, _⟩ _; dsimp [e3]; ring
    simp only [X₀, X₁, Y₀, Y₁, B₀, B₁, R₀, R₁]; rw [hev T₀, hev T₁]; exact h
  have h29 : R₀ * matKron X₀ Y₀ * L₀ = R₁ * matKron X₁ Y₁ * L₁ := by
    ext jb ib
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 23)) := fun l => match l with
      | ⟨1, _⟩ => ib | ⟨4, _⟩ => jb
      | ⟨0, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
      | ⟨3, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 23) (by simp [openOrbit1Prem])) x
    rw [theta222_eval_23, theta222_eval_23] at h
    have hev : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        ((Matrix.of fun (jb' : Dom 4) (q : Dom 3 × Dom 5) => thetaRightHub T q.1 jb' q.2) *
          matKron (thetaArmA T)ᵀ (thetaArmC T)ᵀ *
          (Matrix.of fun (p : Dom 0 × Dom 2) (ib' : Dom 1) => thetaLeftHub T p.1 ib' p.2)) jb ib =
        ∑ ia, ∑ ja, ∑ ic, ∑ jc, thetaLeftHub T ia ib ic * thetaArmA T ia ja * thetaArmC T ic jc * thetaRightHub T ja jb jc := by
      intro T; simp only [Matrix.mul_apply, matKron, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
      let e4 : (Dom 0 × Dom 2 × Dom 3 × Dom 5) ≃ (Dom 0 × Dom 3 × Dom 2 × Dom 5) :=
        { toFun := fun ⟨ia, ic, ja, jc⟩ => ⟨ia, ja, ic, jc⟩, invFun := fun ⟨ia, ja, ic, jc⟩ => ⟨ia, ic, ja, jc⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e4]
      apply Finset.sum_congr rfl; intro ⟨_, _, _, _⟩ _; dsimp [e4]; ring
    simp only [X₀, X₁, Y₀, Y₁, L₀, L₁, R₀, R₁]; rw [hev T₀, hev T₁]; exact h
  let sys : OpenOrbitSystem K (Dom 0) (Dom 3) (Dom 2) (Dom 5) (Dom 1) (Dom 4) :=
    { L₀ := L₀, L₁ := L₁, B₀ := B₀, B₁ := B₁, R₀ := R₀, R₁ := R₁,
      X₀ := X₀, X₁ := X₁, Y₀ := Y₀, Y₁ := Y₁,
      h26 := h26, h9 := h9, h15 := h15, h23 := h23, h29 := h29 }
  have h27 : ∀ (ic : Dom 2) (jc : Dom 5),
      (∑ ia : Dom 0, ∑ ja : Dom 3, sys.X₀ ja ia * sys.P (ia, ic) (ja, jc)) =
        ∑ ia : Dom 0, ∑ ja : Dom 3, sys.X₁ ja ia * sys.P (ia, ic) (ja, jc) := by
    intro ic jc
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 15)) := fun l => match l with
      | ⟨2, _⟩ => ic | ⟨5, _⟩ => jc
      | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
      | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 15) (by simp [openOrbit1Prem])) x
    rw [theta222_eval_15, theta222_eval_15] at h
    have hL : (∑ ia, ∑ ja, sys.X₀ ja ia * sys.P (ia, ic) (ja, jc)) =
        ∑ ia, ∑ ja, ∑ ib, ∑ jb, thetaLeftHub T₀ ia ib ic * thetaArmA T₀ ia ja * thetaArmB T₀ ib jb * thetaRightHub T₀ ja jb jc := by
      apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ja _
      simp only [sys, OpenOrbitSystem.P, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      simp only [X₀, L₀, B₀, R₀, Matrix.transpose_apply, Matrix.of_apply]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring
    have hR : (∑ ia, ∑ ja, sys.X₁ ja ia * sys.P (ia, ic) (ja, jc)) =
        ∑ ia, ∑ ja, ∑ ib, ∑ jb, thetaLeftHub T₁ ia ib ic * thetaArmA T₁ ia ja * thetaArmB T₁ ib jb * thetaRightHub T₁ ja jb jc := by
      apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ja _
      rw [sys.P_eq_world1]
      simp only [sys, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      simp only [X₁, L₁, B₁, R₁, Matrix.transpose_apply, Matrix.of_apply]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hL, hR]; exact h
  have hZ : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      evalFullTNK theta222Inc T ∅ emptyLegAssign =
        (matKron (thetaArmA T)ᵀ (thetaArmC T)ᵀ *
          ((Matrix.of fun (p : Dom 0 × Dom 2) (ib : Dom 1) => thetaLeftHub T p.1 ib p.2) *
            thetaArmB T *
            (Matrix.of fun (jb : Dom 4) (q : Dom 3 × Dom 5) => thetaRightHub T q.1 jb q.2))).trace := by
    intro T; rw [theta222_eval_full]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matKron,
      Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply, Matrix.of_apply]
    let e6 : (Dom 0 × Dom 3 × Dom 1 × Dom 4 × Dom 2 × Dom 5) ≃ (Dom 3 × Dom 5 × Dom 0 × Dom 2 × Dom 4 × Dom 1) :=
      { toFun := fun ⟨ia, ja, ib, jb, ic, jc⟩ => ⟨ja, jc, ia, ic, jb, ib⟩
        invFun := fun ⟨ja, jc, ia, ic, jb, ib⟩ => ⟨ia, ja, ib, jb, ic, jc⟩
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
    simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e6]
    apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _⟩ _; dsimp [e6]; ring
  have hZ0 : evalFullTNK theta222Inc T₀ ∅ emptyLegAssign = sys.T₀.trace := hZ T₀
  have hZ1 : evalFullTNK theta222Inc T₁ ∅ emptyLegAssign = sys.T₁.trace := by
    rw [show sys.T₁ = matKron sys.X₁ sys.Y₁ * (sys.L₁ * sys.B₁ * sys.R₁) by simp only [OpenOrbitSystem.T₁, sys.P_eq_world1]]
    exact hZ T₁
  obtain ⟨hT0S, hUT1⟩ := sys.orbit1_mask27_traces h27
  have hSU := openOrbitSystem_invertible_XY_trace_S_eq_U sys
    (matInvertible_transpose hInvA0) (matInvertible_transpose hInvA1) (matInvertible_transpose hInvC0)
  rw [hZ0, hZ1, hT0S, hSU, hUT1]

/-- **HEADLINE THEOREM 4C (`openOrbit2_invertible_XY_entails`):**
**All-Dimension Entailment for Open Orbit 2 `{12, 15, 23, 26, 27, 29}`:**
Over EVERY field `K`, for ANY finite wire dimensions `Dom : Fin 6 → Type`, whenever arms `C` (`X`)
and `A` (`Y`) are invertible and arm `B` is **COMPLETELY ARBITRARY (rectangular / singular!)**,
the 6 premises of `openOrbit2Prem` FORCE target agreement `evalFullTNK T₀ = evalFullTNK T₁`! -/
theorem openOrbit2_invertible_XY_entails {K : Type} [Field K]
    (Dom : Fin 6 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (hInvC0 : MatInvertible (thetaArmC T₀)) (hInvC1 : MatInvertible (thetaArmC T₁))
    (hInvA0 : MatInvertible (thetaArmA T₀))
    (hPrem : ∀ S ∈ openOrbit2Prem,
      evalSubTNK theta222Inc T₀ S (boundaryLegs theta222Inc S) =
        evalSubTNK theta222Inc T₁ S (boundaryLegs theta222Inc S)) :
    evalFullTNK theta222Inc T₀ ∅ emptyLegAssign =
      evalFullTNK theta222Inc T₁ ∅ emptyLegAssign := by
  let L₀ : Matrix (Dom 2 × Dom 0) (Dom 1) K := Matrix.of fun p ib => thetaLeftHub T₀ p.2 ib p.1
  let L₁ : Matrix (Dom 2 × Dom 0) (Dom 1) K := Matrix.of fun p ib => thetaLeftHub T₁ p.2 ib p.1
  let B₀ : Matrix (Dom 1) (Dom 4) K := thetaArmB T₀
  let B₁ : Matrix (Dom 1) (Dom 4) K := thetaArmB T₁
  let R₀ : Matrix (Dom 4) (Dom 5 × Dom 3) K := Matrix.of fun jb q => thetaRightHub T₀ q.2 jb q.1
  let R₁ : Matrix (Dom 4) (Dom 5 × Dom 3) K := Matrix.of fun jb q => thetaRightHub T₁ q.2 jb q.1
  let X₀ : Matrix (Dom 5) (Dom 2) K := (thetaArmC T₀)ᵀ
  let X₁ : Matrix (Dom 5) (Dom 2) K := (thetaArmC T₁)ᵀ
  let Y₀ : Matrix (Dom 3) (Dom 0) K := (thetaArmA T₀)ᵀ
  let Y₁ : Matrix (Dom 3) (Dom 0) K := (thetaArmA T₁)ᵀ
  have h26 : L₀ * B₀ * R₀ = L₁ * B₁ * R₁ := by
    ext ⟨ic, ia⟩ ⟨jc, ja⟩
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 11)) := fun l => match l with
      | ⟨0, _⟩ => ia | ⟨2, _⟩ => ic | ⟨3, _⟩ => ja | ⟨5, _⟩ => jc
      | ⟨1, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 11) (by simp [openOrbit2Prem])) x
    rw [theta222_eval_11, theta222_eval_11] at h
    simp only [Matrix.mul_apply, Finset.sum_mul]
    simp only [L₀, L₁, B₀, B₁, R₀, R₁, Matrix.of_apply]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact h
  have h12 : matKron X₀ (1 : Matrix (Dom 0) (Dom 0) K) * L₀ = matKron X₁ (1 : Matrix (Dom 0) (Dom 0) K) * L₁ := by
    ext ⟨jc, ia⟩ ib
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 17)) := fun l => match l with
      | ⟨0, _⟩ => ia | ⟨1, _⟩ => ib | ⟨5, _⟩ => jc
      | ⟨2, h⟩ => absurd h (by decide) | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 17) (by simp [openOrbit2Prem])) x
    rw [theta222_eval_17, theta222_eval_17] at h
    have hev : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        (matKron (thetaArmC T)ᵀ (1 : Matrix (Dom 0) (Dom 0) K) *
          Matrix.of fun (p : Dom 2 × Dom 0) (ib' : Dom 1) => thetaLeftHub T p.2 ib' p.1) (jc, ia) ib =
        ∑ ic : Dom 2, thetaLeftHub T ia ib ic * thetaArmC T ic jc := by
      intro T; simp only [Matrix.mul_apply, matKron, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro ic _
      rw [Finset.sum_eq_single ia]
      · simp [mul_comm]
      · intro ia' _ hia'; simp [Ne.symm hia']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp only [X₀, X₁, L₀, L₁]; rw [hev T₀, hev T₁]; exact h
  have h15 : matKron X₀ Y₀ * L₀ * B₀ = matKron X₁ Y₁ * L₁ * B₁ := by
    ext ⟨jc, ja⟩ jb
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 29)) := fun l => match l with
      | ⟨3, _⟩ => ja | ⟨4, _⟩ => jb | ⟨5, _⟩ => jc
      | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 29) (by simp [openOrbit2Prem])) x
    rw [theta222_eval_29, theta222_eval_29] at h
    have hev : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        (matKron (thetaArmC T)ᵀ (thetaArmA T)ᵀ *
          (Matrix.of fun (p : Dom 2 × Dom 0) (ib' : Dom 1) => thetaLeftHub T p.2 ib' p.1) * thetaArmB T) (jc, ja) jb =
        ∑ ia, ∑ ib, ∑ ic, thetaLeftHub T ia ib ic * thetaArmA T ia ja * thetaArmB T ib jb * thetaArmC T ic jc := by
      intro T; simp only [Matrix.mul_apply, matKron, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
      let e3 : (Dom 1 × Dom 2 × Dom 0) ≃ (Dom 0 × Dom 1 × Dom 2) :=
        { toFun := fun ⟨ib, ic, ia⟩ => ⟨ia, ib, ic⟩, invFun := fun ⟨ia, ib, ic⟩ => ⟨ib, ic, ia⟩
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e3]
      apply Finset.sum_congr rfl; intro ⟨_, _, _⟩ _; dsimp [e3]; ring
    simp only [X₀, X₁, Y₀, Y₁, L₀, L₁, B₀, B₁]; rw [hev T₀, hev T₁]; exact h
  have h23 : B₀ * R₀ * matKron X₀ Y₀ = B₁ * R₁ * matKron X₁ Y₁ := by
    ext ib ⟨ic, ia⟩
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 30)) := fun l => match l with
      | ⟨0, _⟩ => ia | ⟨1, _⟩ => ib | ⟨2, _⟩ => ic
      | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 30) (by simp [openOrbit2Prem])) x
    rw [theta222_eval_30, theta222_eval_30] at h
    have hev : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        (thetaArmB T * (Matrix.of fun (jb' : Dom 4) (q : Dom 5 × Dom 3) => thetaRightHub T q.2 jb' q.1) *
          matKron (thetaArmC T)ᵀ (thetaArmA T)ᵀ) ib (ic, ia) =
        ∑ ja, ∑ jb, ∑ jc, thetaArmA T ia ja * thetaArmB T ib jb * thetaArmC T ic jc * thetaRightHub T ja jb jc := by
      intro T; simp only [Matrix.mul_apply, matKron, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
      let e3 : (Dom 5 × Dom 3 × Dom 4) ≃ (Dom 3 × Dom 4 × Dom 5) :=
        { toFun := fun ⟨jc, ja, jb⟩ => ⟨ja, jb, jc⟩, invFun := fun ⟨ja, jb, jc⟩ => ⟨jc, ja, jb⟩
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e3]
      apply Finset.sum_congr rfl; intro ⟨_, _, _⟩ _; dsimp [e3]; ring
    simp only [X₀, X₁, Y₀, Y₁, B₀, B₁, R₀, R₁]; rw [hev T₀, hev T₁]; exact h
  have h29 : R₀ * matKron X₀ Y₀ * L₀ = R₁ * matKron X₁ Y₁ * L₁ := by
    ext jb ib
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 23)) := fun l => match l with
      | ⟨1, _⟩ => ib | ⟨4, _⟩ => jb
      | ⟨0, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
      | ⟨3, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 23) (by simp [openOrbit2Prem])) x
    rw [theta222_eval_23, theta222_eval_23] at h
    have hev : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        ((Matrix.of fun (jb' : Dom 4) (q : Dom 5 × Dom 3) => thetaRightHub T q.2 jb' q.1) *
          matKron (thetaArmC T)ᵀ (thetaArmA T)ᵀ *
          (Matrix.of fun (p : Dom 2 × Dom 0) (ib' : Dom 1) => thetaLeftHub T p.2 ib' p.1)) jb ib =
        ∑ ia, ∑ ja, ∑ ic, ∑ jc, thetaLeftHub T ia ib ic * thetaArmA T ia ja * thetaArmC T ic jc * thetaRightHub T ja jb jc := by
      intro T; simp only [Matrix.mul_apply, matKron, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
      let e4 : (Dom 2 × Dom 0 × Dom 5 × Dom 3) ≃ (Dom 0 × Dom 3 × Dom 2 × Dom 5) :=
        { toFun := fun ⟨ic, ia, jc, ja⟩ => ⟨ia, ja, ic, jc⟩, invFun := fun ⟨ia, ja, ic, jc⟩ => ⟨ic, ia, jc, ja⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _⟩ => rfl }
      simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e4]
      apply Finset.sum_congr rfl; intro ⟨_, _, _, _⟩ _; dsimp [e4]; ring
    simp only [X₀, X₁, Y₀, Y₁, L₀, L₁, R₀, R₁]; rw [hev T₀, hev T₁]; exact h
  let sys : OpenOrbitSystem K (Dom 2) (Dom 5) (Dom 0) (Dom 3) (Dom 1) (Dom 4) :=
    { L₀ := L₀, L₁ := L₁, B₀ := B₀, B₁ := B₁, R₀ := R₀, R₁ := R₁,
      X₀ := X₀, X₁ := X₁, Y₀ := Y₀, Y₁ := Y₁,
      h26 := h26, h9 := h12, h15 := h15, h23 := h23, h29 := h29 }
  have h27 : ∀ (ic : Dom 2) (jc : Dom 5),
      (∑ ia : Dom 0, ∑ ja : Dom 3, sys.Y₀ ja ia * sys.P (ic, ia) (jc, ja)) =
        ∑ ia : Dom 0, ∑ ja : Dom 3, sys.Y₁ ja ia * sys.P (ic, ia) (jc, ja) := by
    intro ic jc
    let x : LegAssign Dom (boundaryLegs theta222Inc (maskToFinset5 15)) := fun l => match l with
      | ⟨2, _⟩ => ic | ⟨5, _⟩ => jc
      | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
      | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
    have h := congrFun (hPrem (maskToFinset5 15) (by simp [openOrbit2Prem])) x
    rw [theta222_eval_15, theta222_eval_15] at h
    have hL : (∑ ia, ∑ ja, sys.Y₀ ja ia * sys.P (ic, ia) (jc, ja)) =
        ∑ ia, ∑ ja, ∑ ib, ∑ jb, thetaLeftHub T₀ ia ib ic * thetaArmA T₀ ia ja * thetaArmB T₀ ib jb * thetaRightHub T₀ ja jb jc := by
      apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ja _
      simp only [sys, OpenOrbitSystem.P, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      simp only [Y₀, L₀, B₀, R₀, Matrix.transpose_apply, Matrix.of_apply]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring
    have hR : (∑ ia, ∑ ja, sys.Y₁ ja ia * sys.P (ic, ia) (jc, ja)) =
        ∑ ia, ∑ ja, ∑ ib, ∑ jb, thetaLeftHub T₁ ia ib ic * thetaArmA T₁ ia ja * thetaArmB T₁ ib jb * thetaRightHub T₁ ja jb jc := by
      apply Finset.sum_congr rfl; intro ia _; apply Finset.sum_congr rfl; intro ja _
      rw [sys.P_eq_world1]
      simp only [sys, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      simp only [Y₁, L₁, B₁, R₁, Matrix.transpose_apply, Matrix.of_apply]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hL, hR]; exact h
  have hZ : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      evalFullTNK theta222Inc T ∅ emptyLegAssign =
        (matKron (thetaArmC T)ᵀ (thetaArmA T)ᵀ *
          ((Matrix.of fun (p : Dom 2 × Dom 0) (ib : Dom 1) => thetaLeftHub T p.2 ib p.1) *
            thetaArmB T *
            (Matrix.of fun (jb : Dom 4) (q : Dom 5 × Dom 3) => thetaRightHub T q.2 jb q.1))).trace := by
    intro T; rw [theta222_eval_full]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matKron,
      Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply, Matrix.of_apply]
    let e6 : (Dom 0 × Dom 3 × Dom 1 × Dom 4 × Dom 2 × Dom 5) ≃ (Dom 5 × Dom 3 × Dom 2 × Dom 0 × Dom 4 × Dom 1) :=
      { toFun := fun ⟨ia, ja, ib, jb, ic, jc⟩ => ⟨jc, ja, ic, ia, jb, ib⟩
        invFun := fun ⟨jc, ja, ic, ia, jb, ib⟩ => ⟨ia, ja, ib, jb, ic, jc⟩
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
    simp_rw [← Fintype.sum_prod_type']; rw [← Equiv.sum_comp e6]
    apply Finset.sum_congr rfl; intro ⟨_, _, _, _, _, _⟩ _; dsimp [e6]; ring
  have hZ0 : evalFullTNK theta222Inc T₀ ∅ emptyLegAssign = sys.T₀.trace := hZ T₀
  have hZ1 : evalFullTNK theta222Inc T₁ ∅ emptyLegAssign = sys.T₁.trace := by
    rw [show sys.T₁ = matKron sys.X₁ sys.Y₁ * (sys.L₁ * sys.B₁ * sys.R₁) by simp only [OpenOrbitSystem.T₁, sys.P_eq_world1]]
    exact hZ T₁
  obtain ⟨hT0U, hST1⟩ := sys.orbit2_mask27_traces h27
  have hSU := openOrbitSystem_invertible_XY_trace_S_eq_U sys
    (matInvertible_transpose hInvC0) (matInvertible_transpose hInvC1) (matInvertible_transpose hInvA0)
  rw [hZ0, hZ1, hT0U, ← hSU, hST1]

end HenselAndOpenOrbitsEntailment

end OpenOrbitsAndFitting

end MixedThetaWidth3AndFitting
end R19
end Causality
