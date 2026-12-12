import Causality.TCTwoLongArmDecidableAndNonabelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Round 17c (Subfile 4A, Module `#147`): Three-Arm Separate-Hub Cosets, Nonabelian Simple Subdirect Blocks, `Hol(A₅)` Affine-Orbit Dichotomy, and `Θ(4,4,4)` Mixed-Scope Witness
(`ThreeArmCosetsAndA5`)

Formalizes `17c-three-arm-encodings.md`, `17c_a5_affine.py`, and `17c_theta444_check.py`:
1. **Three-Arm Invertible Separate-Hub Coset Criterion & Regular-Module Realization**:
   - `threeArm_inv_sep_implies_cosets_disjoint`
   - `threeArm_cosets_disjoint_implies_ratPermTwin`
2. **Goursat 3-Factor Simple-Group Subdirect Block Theorem & Affine Holonomy Obstruction**:
   - `simple_cube_subdirect_blocks`
   - `affineHolonomy_primeDivOrbits_implies_cyclicTwin`
3. **Finite `Hol(A₅)` Affine-Orbit Dichotomy & Full-Projection Main Theorem**:
   - `a5_aut_eq_conj`, `a5_holomorph_orbit_dichotomy`
   - `fullProjectionA5_implies_cyclic_perm_twin`
4. **Concrete `Θ(4,4,4)` Width-5 `A₅` Twin, Width-2 Swap Replacement, & Compatible Mixed Scopes**:
   - `theta444_a5_dim5_twin`, `theta444_swap_dim2_twin`, `theta444_four_mixed_scopes_agree`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators

namespace Causality
namespace R17
namespace ThreeArmCosetsAndA5

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCTwoLongArmDecidableAndNonabelian

/-! ==========================================================================
## Part 1 — Three-Arm Separate-Hub Coset Criterion & Regular-Module Realization
========================================================================== -/

section CosetCriterion

private lemma perm_inv_apply_self {α : Type*} (e : Equiv.Perm α) (x : α) : e⁻¹ (e x) = x := e.symm_apply_apply x
private lemma perm_apply_inv_self {α : Type*} (e : Equiv.Perm α) (x : α) : e (e⁻¹ x) = x := e.apply_symm_apply x
private lemma perm_inv_apply_eq {α : Type*} (e : Equiv.Perm α) {x y : α} : e⁻¹ x = y ↔ x = e y := e.symm_apply_eq

/-- Evaluate arm position gauges `h` at a 3-arm cut tuple `c`. -/
def cutElem {armLen : Fin 3 → ℕ} {G : Fin 3 → Type}
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a)
    (c : ∀ a : Fin 3, Fin (armLen a + 1)) : ∀ a : Fin 3, G a :=
  fun a => h a (c a)

/-- Position gauge `h` satisfies all observed internal interval equalities of `P`. -/
def RespectsIntervals {armLen : Fin 3 → ℕ} {G : Fin 3 → Type}
    (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a) : Prop :=
  ∀ iv ∈ P.intervals, h iv.1 iv.2.1 = h iv.1 iv.2.2

/-- Left-hub difference subgroup `U = ⟨h_o⁻¹ h_s | s ∈ P.srcPrems⟩ ≤ ∏ G_a`. -/
def srcSubgroup {armLen : Fin 3 → ℕ} {G : Fin 3 → Type} [∀ a, Group (G a)]
    (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a)
    (o : ∀ a : Fin 3, Fin (armLen a + 1)) : Subgroup (∀ a : Fin 3, G a) :=
  Subgroup.closure { g | ∃ s ∈ P.srcPrems, g = (cutElem h o)⁻¹ * cutElem h s }

/-- Right-hub difference subgroup `V = ⟨h_r⁻¹ h_t | t ∈ P.snkPrems⟩ ≤ ∏ G_a`. -/
def snkSubgroup {armLen : Fin 3 → ℕ} {G : Fin 3 → Type} [∀ a, Group (G a)]
    (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a)
    (r : ∀ a : Fin 3, Fin (armLen a + 1)) : Subgroup (∀ a : Fin 3, G a) :=
  Subgroup.closure { g | ∃ t ∈ P.snkPrems, g = (cutElem h r)⁻¹ * cutElem h t }

/-- Left coset `g U = { x | g⁻¹ * x ∈ U }` as a set. -/
def leftCosetSet {α : Type*} [Group α] (g : α) (U : Subgroup α) : Set α :=
  { x | g⁻¹ * x ∈ U }

lemma cutElem_mem_srcCoset {armLen : Fin 3 → ℕ} {G : Fin 3 → Type} [∀ a, Group (G a)]
    {P : MultiArmThetaProblem 3 armLen} {h : ∀ a, Fin (armLen a + 1) → G a}
    {o s : ∀ a, Fin (armLen a + 1)} (hs : s ∈ P.srcPrems) :
    cutElem h s ∈ leftCosetSet (cutElem h o) (srcSubgroup P h o) :=
  Subgroup.subset_closure ⟨s, hs, rfl⟩

lemma cutElem_mem_snkCoset {armLen : Fin 3 → ℕ} {G : Fin 3 → Type} [∀ a, Group (G a)]
    {P : MultiArmThetaProblem 3 armLen} {h : ∀ a, Fin (armLen a + 1) → G a}
    {r t : ∀ a, Fin (armLen a + 1)} (ht : t ∈ P.snkPrems) :
    cutElem h t ∈ leftCosetSet (cutElem h r) (snkSubgroup P h r) :=
  Subgroup.subset_closure ⟨t, ht, rfl⟩

/-- **Necessity (`17c-three-arm-encodings.md` §1):**
For invertible arm transports in flat frames with axis group `∏ G_a` acting via `ρ` on hub space `W`,
any separating pair forces the left and right cosets `h_o U` and `h_r V` to be disjoint. -/
theorem threeArm_inv_sep_implies_cosets_disjoint {armLen : Fin 3 → ℕ}
    {G : Fin 3 → Type} [∀ a, Group (G a)]
    {W K : Type} (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (ρ : (∀ a : Fin 3, G a) →* Equiv.Perm W)
    (L₀ L₁ : W) (R₀ R₁ : W → K)
    (hSrc : ∀ s ∈ P.srcPrems, ρ (cutElem h s) L₁ = L₀)
    (hSnk : ∀ t ∈ P.snkPrems, ∀ w : W, R₀ (ρ (cutElem h t) w) = R₁ w)
    (hSep : R₀ L₀ ≠ R₁ L₁) :
    Disjoint (leftCosetSet (cutElem h o) (srcSubgroup P h o))
      (leftCosetSet (cutElem h r) (snkSubgroup P h r)) := by
  rw [Set.disjoint_left]; intro x hxU hxV
  have hU_fix : ∀ u ∈ srcSubgroup P h o, ρ u L₁ = L₁ := fun u hu => by
    let S : Subgroup (∀ a, G a) :=
      { carrier := { g | ρ g L₁ = L₁ }, one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by change ρ (a * b) L₁ = L₁; rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          change ρ a⁻¹ L₁ = L₁; rw [map_inv]; exact (ρ a).symm_apply_eq.mpr ha.symm }
    refine (Subgroup.closure_le (K := S)).mpr (fun g hg => ?_) hu
    rcases hg with ⟨s, hs, rfl⟩
    change ρ ((cutElem h o)⁻¹ * cutElem h s) L₁ = L₁
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, hSrc s hs, ← hSrc o ho]
    exact (ρ (cutElem h o)).symm_apply_apply L₁
  have hV_fix : ∀ v ∈ snkSubgroup P h r, ∀ w : W, R₁ (ρ v w) = R₁ w := fun v hv => by
    let S : Subgroup (∀ a, G a) :=
      { carrier := { g | ∀ w : W, R₁ (ρ g w) = R₁ w }, one_mem' := fun _ => by simp
        mul_mem' := fun {a b} ha hb w => by change R₁ (ρ (a * b) w) = R₁ w; rw [map_mul, Equiv.Perm.mul_apply, ha, hb]
        inv_mem' := fun {a} ha w => by
          have h1 := ha ((ρ a)⁻¹ w)
          rw [show (ρ a) ((ρ a)⁻¹ w) = w from (ρ a).apply_symm_apply w] at h1
          simpa [map_inv] using h1.symm }
    refine (Subgroup.closure_le (K := S)).mpr (fun g hg w => ?_) hv
    rcases hg with ⟨t, ht, rfl⟩
    rw [← hSnk r hr, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]; exact hSnk t ht w
  apply hSep
  have hxEq : (cutElem h r)⁻¹ * cutElem h o = ((cutElem h r)⁻¹ * x) * ((cutElem h o)⁻¹ * x)⁻¹ := by group
  rw [← hSrc o ho,
    show R₀ (ρ (cutElem h o) L₁) = R₁ (ρ ((cutElem h r)⁻¹ * cutElem h o) L₁) by
      rw [← hSnk r hr, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left],
    hxEq, map_mul, Equiv.Perm.mul_apply, hV_fix _ hxV, hU_fix _ (inv_mem hxU)]

/-! ### Exact Boundary & Contraction Formulas for Uniform-Arm Permutation-Gauge Tensors -/

private lemma leg_mem_inc_iff {r : ℕ} {armLen : Fin r → ℕ}
    (e : MultiArmSite r armLen) (a : Fin r) (l : Fin (armLen a + 1)) :
    (⟨a, l⟩ : MultiArmLeg r armLen) ∈ multiArmThetaInc r armLen e ↔
      match e with
      | .src => l.val = 0
      | .snk => l.val = armLen a
      | .site a' k => a' = a ∧ (l.val = k.val ∨ l.val = k.val + 1) := by
  cases e with
  | src =>
    simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨a', ha'⟩; have h1 := congrArg (fun p : MultiArmLeg r armLen => p.2.val) ha'; simpa using h1.symm,
      fun h0 => ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext h0.symm))⟩⟩
  | snk =>
    simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨a', ha'⟩; cases congrArg Sigma.fst ha'
              have h1 := congrArg (fun p : MultiArmLeg r armLen => p.2.val) ha'; simpa using h1.symm,
      fun hL => ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hL])))⟩⟩
  | site a' k =>
    simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · have ha : a' = a := (congrArg Sigma.fst h).symm; subst ha
        exact ⟨rfl, Or.inl (by simpa using congrArg (fun p : MultiArmLeg r armLen => p.2.val) h)⟩
      · have ha : a' = a := (congrArg Sigma.fst h).symm; subst ha
        exact ⟨rfl, Or.inr (by simpa using congrArg (fun p : MultiArmLeg r armLen => p.2.val) h)⟩
    · rintro ⟨rfl, h | h⟩
      · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using h)))
      · right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using h)))

lemma boundaryLegs_multiIntervalScope' {r : ℕ} {armLen : Fin r → ℕ}
    (a : Fin r) {i j : Fin (armLen a + 1)} (hij : i.val < j.val) :
    boundaryLegs (multiArmThetaInc r armLen) (multiIntervalScope a i j) = {⟨a, i⟩, ⟨a, j⟩} := by
  ext ⟨a', l⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, leg_mem_inc_iff]
  constructor
  · rintro ⟨⟨e₁, he₁, h1⟩, ⟨e₂, he₂, h2⟩⟩
    rcases Finset.mem_image.mp he₁ with ⟨k₁, hk₁, rfl⟩
    have hk₁B := (Finset.mem_filter.mp hk₁).2; rcases h1 with ⟨rfl, h1⟩
    have hOut : l.val ≤ i.val ∨ j.val ≤ l.val := by
      cases e₂ with
      | src => omega
      | snk => have := j.isLt; omega
      | site a₂ k₂ =>
        rcases h2 with ⟨rfl, h2⟩
        have hk₂ : k₂.val < i.val ∨ j.val ≤ k₂.val := by
          by_contra hIn; push Not at hIn
          exact he₂ (Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩, rfl⟩)
        omega
    rcases hOut with h | h
    · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    · right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
  · rintro (hEq | hEq) <;> cases hEq
    · refine ⟨⟨.site a ⟨i.val, by have := j.isLt; omega⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij⟩, rfl⟩, rfl, Or.inl rfl⟩, ?_⟩
      by_cases hi0 : i.val = 0
      · exact ⟨.src, by simp [multiIntervalScope], hi0⟩
      · refine ⟨.site a ⟨i.val - 1, by have := j.isLt; omega⟩, ?_, rfl, Or.inr (by dsimp; omega)⟩
        simp only [multiIntervalScope, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, MultiArmSite.site.injEq]
        rintro ⟨k, hk, hkEq⟩; cases eq_of_heq hkEq; dsimp at hk; omega
    · refine ⟨⟨.site a ⟨j.val - 1, by have := j.isLt; omega⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩,
        rfl, Or.inr (by dsimp; omega)⟩, ?_⟩
      by_cases hjm : j.val = armLen a
      · exact ⟨.snk, by simp [multiIntervalScope], hjm⟩
      · refine ⟨.site a ⟨j.val, by have := j.isLt; omega⟩, ?_, rfl, Or.inl rfl⟩
        simp only [multiIntervalScope, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, MultiArmSite.site.injEq]
        rintro ⟨k, hk, hkEq⟩; cases eq_of_heq hkEq; dsimp at hk; omega

lemma boundaryLegs_multiSrcScope' {r : ℕ} {armLen : Fin r → ℕ}
    (c : ∀ a : Fin r, Fin (armLen a + 1)) :
    boundaryLegs (multiArmThetaInc r armLen) (multiSrcScope c) =
      Finset.univ.image (fun a : Fin r => ⟨a, c a⟩) := by
  ext ⟨a, l⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, leg_mem_inc_iff]
  constructor
  · rintro ⟨⟨e₁, he₁, h1⟩, ⟨e₂, he₂, h2⟩⟩
    refine ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext ?_))⟩
    have hLe : l.val ≤ (c a).val := by
      cases e₁ with
      | src => omega
      | snk => simp [multiSrcScope] at he₁
      | site a₁ k₁ =>
        rcases h1 with ⟨ha1, h1⟩; subst a₁
        simp only [multiSrcScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he₁
        rcases he₁ with ⟨a', k', hk₁, ha', hkEq⟩; subst a'; cases eq_of_heq hkEq; omega
    have hGe : (c a).val ≤ l.val := by
      cases e₂ with
      | src => exact absurd (Finset.mem_insert_self _ _) he₂
      | snk => have := (c a).isLt; omega
      | site a₂ k₂ =>
        rcases h2 with ⟨ha2, h2⟩; subst a₂
        have hk₂ : (c a).val ≤ k₂.val := by
          by_contra hlt; exact he₂ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩⟩))
        omega
    dsimp; omega
  · rintro ⟨a', ha'⟩; cases ha'; constructor
    · by_cases hc0 : (c a).val = 0
      · exact ⟨.src, Finset.mem_insert_self _ _, hc0⟩
      · exact ⟨.site a ⟨(c a).val - 1, by have := (c a).isLt; omega⟩,
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩⟩),
          rfl, Or.inr (by dsimp; omega)⟩
    · by_cases hcm : (c a).val = armLen a
      · exact ⟨.snk, by simp [multiSrcScope], hcm⟩
      · refine ⟨.site a ⟨(c a).val, by have := (c a).isLt; omega⟩, ?_, rfl, Or.inl rfl⟩
        simp only [multiSrcScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq]
        rintro ⟨_, _, hk₂, rfl, hkEq⟩; cases eq_of_heq hkEq; dsimp at hk₂; omega

lemma boundaryLegs_multiSnkScope' {r : ℕ} {armLen : Fin r → ℕ}
    (q : ∀ a : Fin r, Fin (armLen a + 1)) :
    boundaryLegs (multiArmThetaInc r armLen) (multiSnkScope q) =
      Finset.univ.image (fun a : Fin r => ⟨a, q a⟩) := by
  ext ⟨a, l⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, leg_mem_inc_iff]
  constructor
  · rintro ⟨⟨e₁, he₁, h1⟩, ⟨e₂, he₂, h2⟩⟩
    refine ⟨a, Sigma.ext rfl (heq_of_eq (Fin.ext ?_))⟩
    have hGe : (q a).val ≤ l.val := by
      cases e₁ with
      | src => simp [multiSnkScope] at he₁
      | snk => have := (q a).isLt; omega
      | site a₁ k₁ =>
        rcases h1 with ⟨ha1, h1⟩; subst a₁
        simp only [multiSnkScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he₁
        rcases he₁ with ⟨a', k', hk₁, ha', hkEq⟩; subst a'; cases eq_of_heq hkEq; omega
    have hLe : l.val ≤ (q a).val := by
      cases e₂ with
      | snk => exact absurd (Finset.mem_insert_self _ _) he₂
      | src => omega
      | site a₂ k₂ =>
        rcases h2 with ⟨ha2, h2⟩; subst a₂
        have hk₂ : k₂.val < (q a).val := by
          by_contra hge; exact he₂ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩⟩))
        omega
    dsimp; omega
  · rintro ⟨a', ha'⟩; cases ha'; constructor
    · by_cases hqm : (q a).val = armLen a
      · exact ⟨.snk, Finset.mem_insert_self _ _, hqm⟩
      · exact ⟨.site a ⟨(q a).val, by have := (q a).isLt; omega⟩,
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩),
          rfl, Or.inl rfl⟩
    · by_cases hq0 : (q a).val = 0
      · exact ⟨.src, by simp [multiSnkScope], hq0⟩
      · refine ⟨.site a ⟨(q a).val - 1, by have := (q a).isLt; omega⟩, ?_, rfl, Or.inr (by dsimp; omega)⟩
        simp only [multiSnkScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq]
        rintro ⟨_, _, hk₂, rfl, hkEq⟩; cases eq_of_heq hkEq; dsimp at hk₂; omega

/-- Uniform-arm permutation-gauge tensor network on `multiArmThetaInc r armLen` with domain
`Dom ⟨a, _⟩ := D a`, interior permutation gauges `h a k : Equiv.Perm (D a)`, and hub tables `L, R`. -/
def mkPermGaugeTN {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, DecidableEq (D a)]
    (h : ∀ a : Fin r, Fin (armLen a + 1) → Equiv.Perm (D a))
    (L R : (∀ a : Fin r, D a) → K) :
    ∀ e : MultiArmSite r armLen,
      HNTensorK K (fun l : MultiArmLeg r armLen => D l.1) (multiArmThetaInc r armLen e)
  | .src => fun x => L fun a =>
      (h a 0)⁻¹ (x ⟨⟨a, 0⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  | .snk => fun x => R fun a =>
      (h a (Fin.last (armLen a)))⁻¹
        (x ⟨⟨a, Fin.last (armLen a)⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  | .site a k => fun x =>
      if (h a k.succ)⁻¹ (x ⟨⟨a, k.succ⟩, by simp [multiArmThetaInc]⟩) =
          (h a k.castSucc)⁻¹ (x ⟨⟨a, k.castSucc⟩, by simp [multiArmThetaInc]⟩)
      then 1 else 0

/-- Shared arm-chain constancy helper: if a permutation-gauge tensor product over `A` is nonzero,
then `(h a t)⁻¹ (val ⟨a, t⟩)` is constant along any contiguous interval of sites in `A` on arm `a`. -/
private lemma armChain_const {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, DecidableEq (D a)]
    (h : ∀ a : Fin r, Fin (armLen a + 1) → Equiv.Perm (D a))
    (L R : (∀ a : Fin r, D a) → K)
    {A : Finset (MultiArmSite r armLen)} {O : Finset (MultiArmLeg r armLen)}
    {x : LegAssign (fun l : MultiArmLeg r armLen => D l.1) O}
    {w : LegAssign (fun l : MultiArmLeg r armLen => D l.1) (A.biUnion (multiArmThetaInc r armLen) \ O)}
    (hnz : (∏ e : A, mkPermGaugeTN (K := K) h L R e.1 (fun l =>
        if hO : l.1 ∈ O then x ⟨l.1, hO⟩
        else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩⟩)) ≠ 0)
    (a : Fin r) {lo hi : Fin (armLen a + 1)} (hlo : lo.val ≤ hi.val)
    (hSites : ∀ k : Fin (armLen a), lo.val ≤ k.val → k.val < hi.val → MultiArmSite.site a k ∈ A)
    (hMemLo : (⟨a, lo⟩ : MultiArmLeg r armLen) ∈ A.biUnion (multiArmThetaInc r armLen))
    (hMemHi : (⟨a, hi⟩ : MultiArmLeg r armLen) ∈ A.biUnion (multiArmThetaInc r armLen)) :
    (h a hi)⁻¹ (if hO : (⟨a, hi⟩ : MultiArmLeg r armLen) ∈ O then x ⟨⟨a, hi⟩, hO⟩
      else w ⟨⟨a, hi⟩, Finset.mem_sdiff.mpr ⟨hMemHi, hO⟩⟩) =
    (h a lo)⁻¹ (if hO : (⟨a, lo⟩ : MultiArmLeg r armLen) ∈ O then x ⟨⟨a, lo⟩, hO⟩
      else w ⟨⟨a, lo⟩, Finset.mem_sdiff.mpr ⟨hMemLo, hO⟩⟩) := by
  suffices ∀ (d : ℕ) (hd : lo.val + d ≤ hi.val)
      (hM : (⟨a, ⟨lo.val + d, by have := hi.isLt; omega⟩⟩ : MultiArmLeg r armLen) ∈ A.biUnion (multiArmThetaInc r armLen)),
      (h a ⟨lo.val + d, by have := hi.isLt; omega⟩)⁻¹
        (if hO : (⟨a, ⟨lo.val + d, by have := hi.isLt; omega⟩⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨hM, hO⟩⟩) =
      (h a lo)⁻¹ (if hO : (⟨a, lo⟩ : MultiArmLeg r armLen) ∈ O then x ⟨⟨a, lo⟩, hO⟩
        else w ⟨⟨a, lo⟩, Finset.mem_sdiff.mpr ⟨hMemLo, hO⟩⟩) by
    have hEq : (⟨lo.val + (hi.val - lo.val), by have := hi.isLt; omega⟩ : Fin (armLen a + 1)) = hi :=
      Fin.ext (by dsimp; omega)
    have hRes := this (hi.val - lo.val) (by omega) (hEq.symm ▸ hMemHi)
    have hCast : ∀ (j : Fin (armLen a + 1)) (hj : j = hi)
        (hM : (⟨a, j⟩ : MultiArmLeg r armLen) ∈ A.biUnion (multiArmThetaInc r armLen)),
        (h a j)⁻¹ (if hO : (⟨a, j⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨hM, hO⟩⟩) =
        (h a hi)⁻¹ (if hO : (⟨a, hi⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨hMemHi, hO⟩⟩) := by rintro _ rfl _; rfl
    exact (hCast _ hEq (hEq.symm ▸ hMemHi)).symm.trans hRes
  intro d; induction d with
  | zero =>
    intro _ hM
    have hEq : (⟨lo.val + 0, by have := hi.isLt; omega⟩ : Fin (armLen a + 1)) = lo := Fin.ext (by simp)
    have hCast : ∀ (j : Fin (armLen a + 1)) (hj : j = lo)
        (hM' : (⟨a, j⟩ : MultiArmLeg r armLen) ∈ A.biUnion (multiArmThetaInc r armLen)),
        (h a j)⁻¹ (if hO : (⟨a, j⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨hM', hO⟩⟩) =
        (h a lo)⁻¹ (if hO : (⟨a, lo⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨hMemLo, hO⟩⟩) := by rintro _ rfl _; rfl
    exact hCast _ hEq hM
  | succ d ih =>
    intro hd hM
    let k : Fin (armLen a) := ⟨lo.val + d, by have := hi.isLt; omega⟩
    have hkMem : MultiArmSite.site a k ∈ A := hSites k (by dsimp [k]; omega) (by dsimp [k]; omega)
    have hFac : mkPermGaugeTN (K := K) h L R (.site a k) (fun l =>
        if hO : l.1 ∈ O then x ⟨l.1, hO⟩
        else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hkMem, l.2⟩, hO⟩⟩) ≠ 0 :=
      fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ ⟨.site a k, hkMem⟩) h0)
    dsimp only [mkPermGaugeTN] at hFac
    have hStep : (h a k.succ)⁻¹ (if hO : (⟨a, k.succ⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hkMem, by simp [multiArmThetaInc]⟩, hO⟩⟩) =
        (h a k.castSucc)⁻¹ (if hO : (⟨a, k.castSucc⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hkMem, by simp [multiArmThetaInc]⟩, hO⟩⟩) := by
      by_contra hNe; simp only [hNe, ↓reduceIte] at hFac; exact hFac rfl
    have hSuccEq : k.succ = ⟨lo.val + (d + 1), by have := hi.isLt; omega⟩ := Fin.ext (by simp [k]; omega)
    have hCastEq : k.castSucc = ⟨lo.val + d, by have := hi.isLt; omega⟩ := Fin.ext (by simp [k])
    have hMemCast : (⟨a, ⟨lo.val + d, by have := hi.isLt; omega⟩⟩ : MultiArmLeg r armLen) ∈ A.biUnion (multiArmThetaInc r armLen) :=
      Finset.mem_biUnion.mpr ⟨.site a k, hkMem, (leg_mem_inc_iff _ _ _).mpr ⟨rfl, Or.inl rfl⟩⟩
    have hPrev := ih (by omega) hMemCast
    have hCastFin : ∀ (j₁ j₂ : Fin (armLen a + 1)) (hj : j₁ = j₂)
        (hM₁ : (⟨a, j₁⟩ : MultiArmLeg r armLen) ∈ A.biUnion (multiArmThetaInc r armLen))
        (hM₂ : (⟨a, j₂⟩ : MultiArmLeg r armLen) ∈ A.biUnion (multiArmThetaInc r armLen)),
        (h a j₁)⁻¹ (if hO : (⟨a, j₁⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨hM₁, hO⟩⟩) =
        (h a j₂)⁻¹ (if hO : (⟨a, j₂⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
          else w ⟨_, Finset.mem_sdiff.mpr ⟨hM₂, hO⟩⟩) := by rintro _ _ rfl _ _; rfl
    exact (hCastFin k.succ _ hSuccEq (Finset.mem_biUnion.mpr ⟨.site a k, hkMem, by simp [multiArmThetaInc]⟩) hM).symm.trans
      (hStep.trans ((hCastFin k.castSucc _ hCastEq (Finset.mem_biUnion.mpr ⟨.site a k, hkMem, by simp [multiArmThetaInc]⟩) hMemCast).trans hPrev))

lemma evalSubTNK_mkPermGaugeTN_interval {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (h : ∀ a : Fin r, Fin (armLen a + 1) → Equiv.Perm (D a))
    (L R : (∀ a : Fin r, D a) → K)
    (a : Fin r) {i j : Fin (armLen a + 1)} (hij : i.val < j.val)
    (x : LegAssign (fun l : MultiArmLeg r armLen => D l.1) {⟨a, i⟩, ⟨a, j⟩}) :
    evalSubTNK (multiArmThetaInc r armLen) (mkPermGaugeTN h L R)
      (multiIntervalScope a i j) {⟨a, i⟩, ⟨a, j⟩} x =
      if (h a j)⁻¹ (x ⟨⟨a, j⟩, by simp⟩) = (h a i)⁻¹ (x ⟨⟨a, i⟩, by simp⟩) then 1 else 0 := by
  let O : Finset (MultiArmLeg r armLen) := {⟨a, i⟩, ⟨a, j⟩}
  let IntW := (multiIntervalScope a i j).biUnion (multiArmThetaInc r armLen) \ O
  have hArm : ∀ l ∈ IntW, l.1 = a := fun ⟨a', t⟩ hl => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, he, hle⟩
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact ((leg_mem_inc_iff _ _ _).mp hle).1.symm
  let w₀ : LegAssign (fun l : MultiArmLeg r armLen => D l.1) IntW :=
    fun ⟨⟨a', t⟩, hl⟩ => (h a' t) (cast (congrArg D (hArm ⟨a', t⟩ hl).symm) ((h a i)⁻¹ (x ⟨⟨a, i⟩, by simp⟩)))
  have hMemI : (⟨a, i⟩ : MultiArmLeg r armLen) ∈ (multiIntervalScope a i j).biUnion (multiArmThetaInc r armLen) :=
    Finset.mem_biUnion.mpr ⟨.site a ⟨i.val, by have := j.isLt; omega⟩,
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij⟩, rfl⟩,
      (leg_mem_inc_iff _ _ _).mpr ⟨rfl, Or.inl rfl⟩⟩
  have hMemJ : (⟨a, j⟩ : MultiArmLeg r armLen) ∈ (multiIntervalScope a i j).biUnion (multiArmThetaInc r armLen) :=
    Finset.mem_biUnion.mpr ⟨.site a ⟨j.val - 1, by have := j.isLt; omega⟩,
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩,
      (leg_mem_inc_iff _ _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩
  unfold evalSubTNK
  rw [Finset.sum_eq_single w₀]
  · split_ifs with hMatch
    · apply Finset.prod_eq_one; rintro ⟨e, he⟩ _
      rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      have hAt : ∀ (t : Fin (armLen a + 1)) (hM : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ (multiIntervalScope a i j).biUnion (multiArmThetaInc r armLen)),
          (h a t)⁻¹ (if hO : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩
            else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hM, hO⟩⟩) = (h a i)⁻¹ (x ⟨⟨a, i⟩, by simp⟩) := fun t hM => by
        by_cases hO : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ O
        · simp only [hO, ↓reduceDIte]
          simp only [O, Finset.mem_insert, Finset.mem_singleton] at hO
          rcases hO with h1 | h2
          · cases eq_of_heq (Sigma.mk.inj h1).2; rfl
          · cases eq_of_heq (Sigma.mk.inj h2).2; exact hMatch
        · simp only [hO, ↓reduceDIte, w₀]; exact (h a t).symm_apply_apply _
      dsimp only [mkPermGaugeTN]
      rw [hAt k.succ (Finset.mem_biUnion.mpr ⟨.site a k, he, by simp [multiArmThetaInc]⟩),
        hAt k.castSucc (Finset.mem_biUnion.mpr ⟨.site a k, he, by simp [multiArmThetaInc]⟩)]; simp
    · by_contra hnz
      have hC := armChain_const h L R hnz a (le_of_lt hij)
        (fun k h1 h2 => Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩) hMemI hMemJ
      exact hMatch (by simpa [O] using hC)
  · intro w _ hne; by_contra hnz; apply hne; funext ⟨⟨a', t⟩, hl⟩
    have haEq : a' = a := hArm ⟨a', t⟩ hl; subst a'
    have hInB := (Finset.mem_sdiff.mp hl).1; have hNotO := (Finset.mem_sdiff.mp hl).2
    have htB : i.val ≤ t.val ∧ t.val ≤ j.val := by
      rcases Finset.mem_biUnion.mp hInB with ⟨e, he, hle⟩
      rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      have hkB := (Finset.mem_filter.mp hk).2; rcases (leg_mem_inc_iff _ _ _).mp hle with ⟨_, h1 | h2⟩ <;> omega
    have hC := armChain_const h L R hnz a htB.1
      (fun k h1 h2 => Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by omega⟩, rfl⟩) hMemI hInB
    have hO : (⟨a, i⟩ : MultiArmLeg r armLen) ∈ O := by simp [O]
    have hVal : (h a t)⁻¹ (w ⟨⟨a, t⟩, hl⟩) = (h a i)⁻¹ (x ⟨⟨a, i⟩, by simp⟩) := by
      dsimp only [O] at hO hNotO; simp only [hO, hNotO, ↓reduceDIte] at hC; exact hC
    exact (Equiv.symm_apply_eq (h a t)).mp hVal
  · intro h'; exact absurd (Finset.mem_univ w₀) h'

lemma evalSubTNK_mkPermGaugeTN_src {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (h : ∀ a : Fin r, Fin (armLen a + 1) → Equiv.Perm (D a))
    (L R : (∀ a : Fin r, D a) → K)
    (c : ∀ a : Fin r, Fin (armLen a + 1))
    (x : LegAssign (fun l : MultiArmLeg r armLen => D l.1)
      (Finset.univ.image (fun a : Fin r => ⟨a, c a⟩))) :
    evalSubTNK (multiArmThetaInc r armLen) (mkPermGaugeTN h L R)
      (multiSrcScope c) (Finset.univ.image (fun a : Fin r => ⟨a, c a⟩)) x =
      L (fun a => (h a (c a))⁻¹ (x ⟨⟨a, c a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)) := by
  let O : Finset (MultiArmLeg r armLen) := Finset.univ.image (fun a : Fin r => ⟨a, c a⟩)
  let IntW := (multiSrcScope c).biUnion (multiArmThetaInc r armLen) \ O
  let gX : ∀ a : Fin r, D a := fun a => (h a (c a))⁻¹ (x ⟨⟨a, c a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  let w₀ : LegAssign (fun l : MultiArmLeg r armLen => D l.1) IntW := fun ⟨⟨a, t⟩, _⟩ => h a t (gX a)
  have hMemC : ∀ a : Fin r, (⟨a, c a⟩ : MultiArmLeg r armLen) ∈ (multiSrcScope c).biUnion (multiArmThetaInc r armLen) := fun a => by
    by_cases hc0 : (c a).val = 0
    · exact Finset.mem_biUnion.mpr ⟨.src, Finset.mem_insert_self _ _, (leg_mem_inc_iff _ _ _).mpr hc0⟩
    · exact Finset.mem_biUnion.mpr ⟨.site a ⟨(c a).val - 1, by have := (c a).isLt; omega⟩,
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩⟩),
        (leg_mem_inc_iff _ _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩
  unfold evalSubTNK
  rw [Finset.sum_eq_single w₀]
  · have hVal0 : ∀ (a : Fin r) (t : Fin (armLen a + 1)) (hM : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ (multiSrcScope c).biUnion (multiArmThetaInc r armLen)),
        (h a t)⁻¹ (if hO : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hM, hO⟩⟩) = gX a := fun a t hM => by
      by_cases hO : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ O
      · simp only [hO, ↓reduceDIte]
        rcases Finset.mem_image.mp hO with ⟨a', _, ha'⟩; cases congrArg Sigma.fst ha'
        cases eq_of_heq (Sigma.mk.inj ha').2; rfl
      · simp [hO, w₀]
    rw [Finset.prod_eq_single ⟨.src, Finset.mem_insert_self _ _⟩]
    · dsimp only [mkPermGaugeTN]; congr 1; funext a
      exact hVal0 a 0 (Finset.mem_biUnion.mpr ⟨.src, Finset.mem_insert_self _ _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
    · rintro ⟨e, he⟩ _ hne; cases e with
      | src => exact absurd rfl hne
      | snk => simp [multiSrcScope] at he
      | site a k =>
        dsimp only [mkPermGaugeTN]
        rw [hVal0 a k.succ (Finset.mem_biUnion.mpr ⟨.site a k, he, by simp [multiArmThetaInc]⟩),
          hVal0 a k.castSucc (Finset.mem_biUnion.mpr ⟨.site a k, he, by simp [multiArmThetaInc]⟩)]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro w _ hne; by_contra hnz; apply hne; funext ⟨⟨a, t⟩, hl⟩
    have hInB := (Finset.mem_sdiff.mp hl).1; have hNotO := (Finset.mem_sdiff.mp hl).2
    have htLe : t.val ≤ (c a).val := by
      rcases Finset.mem_biUnion.mp hInB with ⟨e, he, hle⟩
      cases e with
      | src => have := (leg_mem_inc_iff _ _ _).mp hle; omega
      | snk => simp [multiSrcScope] at he
      | site a₁ k₁ =>
        rcases (leg_mem_inc_iff _ _ _).mp hle with ⟨ha1, h1 | h2⟩ <;>
        · subst a₁
          simp only [multiSrcScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he
          rcases he with ⟨a', k', hk₁, ha', hkEq⟩; subst a'; cases eq_of_heq hkEq; omega
    have hC := armChain_const h L R hnz a htLe (fun k _ h2 =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩⟩)) hInB (hMemC a)
    have hO : (⟨a, c a⟩ : MultiArmLeg r armLen) ∈ O := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hVal : (h a t)⁻¹ (w ⟨⟨a, t⟩, hl⟩) = gX a := by
      dsimp only [O] at hO hNotO; simp only [hO, hNotO, ↓reduceDIte] at hC; exact hC.symm
    exact (Equiv.symm_apply_eq (h a t)).mp hVal
  · intro h'; exact absurd (Finset.mem_univ w₀) h'

lemma evalSubTNK_mkPermGaugeTN_snk {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (h : ∀ a : Fin r, Fin (armLen a + 1) → Equiv.Perm (D a))
    (L R : (∀ a : Fin r, D a) → K)
    (q : ∀ a : Fin r, Fin (armLen a + 1))
    (x : LegAssign (fun l : MultiArmLeg r armLen => D l.1)
      (Finset.univ.image (fun a : Fin r => ⟨a, q a⟩))) :
    evalSubTNK (multiArmThetaInc r armLen) (mkPermGaugeTN h L R)
      (multiSnkScope q) (Finset.univ.image (fun a : Fin r => ⟨a, q a⟩)) x =
      R (fun a => (h a (q a))⁻¹ (x ⟨⟨a, q a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)) := by
  let O : Finset (MultiArmLeg r armLen) := Finset.univ.image (fun a : Fin r => ⟨a, q a⟩)
  let IntW := (multiSnkScope q).biUnion (multiArmThetaInc r armLen) \ O
  let gX : ∀ a : Fin r, D a := fun a => (h a (q a))⁻¹ (x ⟨⟨a, q a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  let w₀ : LegAssign (fun l : MultiArmLeg r armLen => D l.1) IntW := fun ⟨⟨a, t⟩, _⟩ => h a t (gX a)
  have hMemQ : ∀ a : Fin r, (⟨a, q a⟩ : MultiArmLeg r armLen) ∈ (multiSnkScope q).biUnion (multiArmThetaInc r armLen) := fun a => by
    by_cases hqm : (q a).val = armLen a
    · exact Finset.mem_biUnion.mpr ⟨.snk, Finset.mem_insert_self _ _, (leg_mem_inc_iff _ _ _).mpr hqm⟩
    · exact Finset.mem_biUnion.mpr ⟨.site a ⟨(q a).val, by have := (q a).isLt; omega⟩,
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩),
        (leg_mem_inc_iff _ _ _).mpr ⟨rfl, Or.inl rfl⟩⟩
  unfold evalSubTNK
  rw [Finset.sum_eq_single w₀]
  · have hVal0 : ∀ (a : Fin r) (t : Fin (armLen a + 1)) (hM : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ (multiSnkScope q).biUnion (multiArmThetaInc r armLen)),
        (h a t)⁻¹ (if hO : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hM, hO⟩⟩) = gX a := fun a t hM => by
      by_cases hO : (⟨a, t⟩ : MultiArmLeg r armLen) ∈ O
      · simp only [hO, ↓reduceDIte]
        rcases Finset.mem_image.mp hO with ⟨a', _, ha'⟩; cases congrArg Sigma.fst ha'
        cases eq_of_heq (Sigma.mk.inj ha').2; rfl
      · simp [hO, w₀]
    rw [Finset.prod_eq_single ⟨.snk, Finset.mem_insert_self _ _⟩]
    · dsimp only [mkPermGaugeTN]; congr 1; funext a
      exact hVal0 a (Fin.last (armLen a)) (Finset.mem_biUnion.mpr ⟨.snk, Finset.mem_insert_self _ _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
    · rintro ⟨e, he⟩ _ hne; cases e with
      | snk => exact absurd rfl hne
      | src => simp [multiSnkScope] at he
      | site a k =>
        dsimp only [mkPermGaugeTN]
        rw [hVal0 a k.succ (Finset.mem_biUnion.mpr ⟨.site a k, he, by simp [multiArmThetaInc]⟩),
          hVal0 a k.castSucc (Finset.mem_biUnion.mpr ⟨.site a k, he, by simp [multiArmThetaInc]⟩)]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro w _ hne; by_contra hnz; apply hne; funext ⟨⟨a, t⟩, hl⟩
    have hInB := (Finset.mem_sdiff.mp hl).1; have hNotO := (Finset.mem_sdiff.mp hl).2
    have htGe : (q a).val ≤ t.val := by
      rcases Finset.mem_biUnion.mp hInB with ⟨e, he, hle⟩
      cases e with
      | src => simp [multiSnkScope] at he
      | snk => have := (leg_mem_inc_iff _ _ _).mp hle; have := (q a).isLt; omega
      | site a₁ k₁ =>
        rcases (leg_mem_inc_iff _ _ _).mp hle with ⟨ha1, h1 | h2⟩ <;>
        · subst a₁
          simp only [multiSnkScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he
          rcases he with ⟨a', k', hk₁, ha', hkEq⟩; subst a'; cases eq_of_heq hkEq; omega
    have hC := armChain_const h L R hnz a htGe (fun k h1 _ =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩⟩)) (hMemQ a) hInB
    have hO : (⟨a, q a⟩ : MultiArmLeg r armLen) ∈ O := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hVal : (h a t)⁻¹ (w ⟨⟨a, t⟩, hl⟩) = gX a := by
      dsimp only [O] at hO hNotO; simp only [hO, hNotO, ↓reduceDIte] at hC; exact hC
    exact (Equiv.symm_apply_eq (h a t)).mp hVal
  · intro h'; exact absurd (Finset.mem_univ w₀) h'

lemma evalFullTNK_mkPermGaugeTN {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (h : ∀ a : Fin r, Fin (armLen a + 1) → Equiv.Perm (D a))
    (L R : (∀ a : Fin r, D a) → K)
    (x : LegAssign (fun l : MultiArmLeg r armLen => D l.1) ∅) :
    evalFullTNK (multiArmThetaInc r armLen) (mkPermGaugeTN h L R) ∅ x =
      ∑ g : ∀ a : Fin r, D a, L g * R g := by
  let AllW := (Finset.univ : Finset (MultiArmSite r armLen)).biUnion (multiArmThetaInc r armLen) \ ∅
  have hMemAll : ∀ l : MultiArmLeg r armLen, l ∈ AllW := fun ⟨a, t⟩ => by
    dsimp only [AllW]; rw [Finset.sdiff_empty]; by_cases ht0 : t.val = 0
    · exact Finset.mem_biUnion.mpr ⟨.src, Finset.mem_univ _, (leg_mem_inc_iff _ _ _).mpr ht0⟩
    · exact Finset.mem_biUnion.mpr ⟨.site a ⟨t.val - 1, by have := t.isLt; omega⟩, Finset.mem_univ _,
        (leg_mem_inc_iff _ _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩
  let embed (g : ∀ a : Fin r, D a) : LegAssign (fun l : MultiArmLeg r armLen => D l.1) AllW :=
    fun ⟨⟨a, t⟩, _⟩ => h a t (g a)
  have hInj : Function.Injective embed := fun g₁ g₂ hEq => funext fun a =>
    (h a 0).injective (congrFun hEq ⟨⟨a, 0⟩, hMemAll ⟨a, 0⟩⟩)
  unfold evalFullTNK evalSubTNK
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))]
  · rw [Finset.sum_image (fun _ _ _ _ hEq => hInj hEq)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.prod_subset (Finset.subset_univ ({⟨MultiArmSite.src, Finset.mem_univ _⟩, ⟨MultiArmSite.snk, Finset.mem_univ _⟩} : Finset _))]
    · rw [Finset.prod_pair (by intro hEq; cases congrArg Subtype.val hEq)]; simp [mkPermGaugeTN, embed]
    · rintro ⟨e, _⟩ _ hNot; cases e with
      | src => exact absurd (by simp) hNot | snk => exact absurd (by simp) hNot
      | site a k => simp [mkPermGaugeTN, embed]
  · intro w _ hNotIm; by_contra hnz; apply hNotIm
    refine Finset.mem_image.mpr ⟨fun a => (h a 0)⁻¹ (w ⟨⟨a, 0⟩, hMemAll ⟨a, 0⟩⟩), Finset.mem_univ _, funext fun ⟨⟨a, t⟩, hl⟩ => ?_⟩
    have hC := armChain_const h L R hnz a (Nat.zero_le t.val) (fun _ _ _ => Finset.mem_univ _)
      (Finset.mem_sdiff.mp (hMemAll ⟨a, 0⟩)).1 (Finset.mem_sdiff.mp hl).1
    exact ((Equiv.symm_apply_eq (h a t)).mp (by simpa using hC)).symm

/-- **Sufficiency (`17c-three-arm-encodings.md` §1, Regular-Module Realization):**
For finite axis groups `G_0, G_1, G_2` and disjoint cosets `h_o U` and `h_r V`,
the regular permutation module `ℚ[G_i]` with `L₁ = 1_U`, `R₁ = 1_Vᵀ`, `L₀ = h_o L₁`, `R₀ = R₁ h_r⁻¹`
yields a rational separating twin on `multiArmThetaInc 3 armLen` with targets `0` vs `|U ∩ V| ≥ 1`. -/
theorem threeArm_cosets_disjoint_implies_ratPermTwin {armLen : Fin 3 → ℕ}
    {G : Fin 3 → Type} [∀ a, Group (G a)] [∀ a, Fintype (G a)] [∀ a, DecidableEq (G a)]
    (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a)
    (hInt : RespectsIntervals P h)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hDisj : Disjoint (leftCosetSet (cutElem h o) (srcSubgroup P h o))
      (leftCosetSet (cutElem h r) (snkSubgroup P h r))) :
    TwinLE ℚ (multiArmThetaInc 3 armLen) P.toPremSet
      (max (Fintype.card (G 0)) (max (Fintype.card (G 1)) (Fintype.card (G 2)))) := by
  classical
  let U := srcSubgroup P h o; let V := snkSubgroup P h r
  let L₁ : (∀ a : Fin 3, G a) → ℚ := fun g => if g ∈ U then 1 else 0
  let R₁ : (∀ a : Fin 3, G a) → ℚ := fun g => if g ∈ V then 1 else 0
  let L₀ : (∀ a : Fin 3, G a) → ℚ := fun g => if (cutElem h o)⁻¹ * g ∈ U then 1 else 0
  let R₀ : (∀ a : Fin 3, G a) → ℚ := fun g => if (cutElem h r)⁻¹ * g ∈ V then 1 else 0
  let T₀ := mkPermGaugeTN (K := ℚ) (armLen := armLen) (D := G) (fun _ _ => 1) L₀ R₀
  let T₁ := mkPermGaugeTN (K := ℚ) (armLen := armLen) (D := G) (fun a k => Equiv.mulLeft (h a k)) L₁ R₁
  refine ⟨fun l => G l.1, fun _ => inferInstance, fun _ => inferInstance, fun ⟨a, _⟩ => by
      fin_cases a; exact le_max_left _ _; exact le_trans (le_max_left _ _) (le_max_right _ _); exact le_trans (le_max_right _ _) (le_max_right _ _),
    T₀, T₁, ?_, ?_⟩
  · intro A hA
    simp only [MultiArmThetaProblem.toPremSet, Finset.mem_union, Finset.mem_image] at hA
    rcases hA with (⟨iv, hiv, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨t, ht, rfl⟩
    · rw [boundaryLegs_multiIntervalScope' iv.1 (P.intervals_lt iv hiv)]; funext x
      rw [evalSubTNK_mkPermGaugeTN_interval _ _ _ iv.1 (P.intervals_lt iv hiv),
        evalSubTNK_mkPermGaugeTN_interval _ _ _ iv.1 (P.intervals_lt iv hiv)]
      simp [hInt iv hiv]
    · rw [boundaryLegs_multiSrcScope' s]; funext x
      rw [evalSubTNK_mkPermGaugeTN_src, evalSubTNK_mkPermGaugeTN_src]; dsimp only [L₀, L₁]
      have hMul : ((cutElem h o)⁻¹ * fun a => x ⟨⟨a, s a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) =
          ((cutElem h o)⁻¹ * cutElem h s) *
            (fun a => (h a (s a))⁻¹ * x ⟨⟨a, s a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) := by
        funext a; simp [cutElem, mul_assoc]
      simp [hMul, U.mul_mem_cancel_left (cutElem_mem_srcCoset hs)]
    · rw [boundaryLegs_multiSnkScope' t]; funext x
      rw [evalSubTNK_mkPermGaugeTN_snk, evalSubTNK_mkPermGaugeTN_snk]; dsimp only [R₀, R₁]
      have hMul : ((cutElem h r)⁻¹ * fun a => x ⟨⟨a, t a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) =
          ((cutElem h r)⁻¹ * cutElem h t) *
            (fun a => (h a (t a))⁻¹ * x ⟨⟨a, t a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) := by
        funext a; simp [cutElem, mul_assoc]
      simp [hMul, V.mul_mem_cancel_left (cutElem_mem_snkCoset ht)]
  · intro hEq
    have h0 := congrFun hEq (fun l => False.elim (Finset.notMem_empty l.1 l.2))
    rw [evalFullTNK_mkPermGaugeTN, evalFullTNK_mkPermGaugeTN] at h0
    have hZero : (∑ g : ∀ a : Fin 3, G a, L₀ g * R₀ g) = 0 := Finset.sum_eq_zero fun g _ => by
      dsimp only [L₀, R₀]; by_cases hgU : (cutElem h o)⁻¹ * g ∈ U
      · have hgV : (cutElem h r)⁻¹ * g ∉ V := Set.disjoint_left.mp hDisj hgU
        simp [hgU, hgV]
      · simp [hgU]
    have hPos : (0 : ℚ) < ∑ g : ∀ a : Fin 3, G a, L₁ g * R₁ g :=
      lt_of_lt_of_le (by simp [L₁, R₁] : (0 : ℚ) < L₁ 1 * R₁ 1)
        (Finset.single_le_sum (f := fun g : ∀ a : Fin 3, G a => L₁ g * R₁ g)
          (fun g _ => by dsimp only [L₁, R₁]; split_ifs <;> norm_num) (Finset.mem_univ (1 : ∀ a : Fin 3, G a)))
    rw [hZero] at h0; exact hPos.ne h0

/-- Explicit nontrivial complex `p`-th roots of unity for `p ∈ {2, 3, 5}` (zero `Analysis` imports). -/
lemma exists_complex_primRoot_235 {p : ℕ} (hp : p ∈ ({2, 3, 5} : Finset ℕ)) :
    ∃ ζ : ℂ, ζ ^ p = 1 ∧ ζ ≠ 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨-1, by norm_num, by norm_num⟩
  · exact exists_complex_cube_root
  · have hr5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have ht : Real.sqrt (10 + 2 * Real.sqrt 5) * Real.sqrt (10 + 2 * Real.sqrt 5) = 10 + 2 * Real.sqrt 5 :=
      Real.mul_self_sqrt (by positivity)
    let r := Real.sqrt 5; let t := Real.sqrt (10 + 2 * r)
    refine ⟨⟨(r - 1) / 4, t / 4⟩, Complex.ext ?_ ?_, fun hEq => ?_⟩
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
      linear_combination ((5 * (r - 1) * (t ^ 2 + 10 + 2 * r) - 10 * (r - 1) ^ 3) / 1024) * ht +
        ((r ^ 3 - 25 * r ^ 2 - 5 * r + 285) / 1024) * hr5
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
      linear_combination (t * (t ^ 2 + 10 + 2 * r - 10 * (r - 1) ^ 2) / 1024) * ht +
        (t * (5 * r ^ 2 - 40 * r - 1) / 1024) * hr5
    · have hre := congrArg Complex.re hEq; simp only [Complex.one_re] at hre
      have hlt : r < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith

/-- A `ZMod p` separating position gauge yields a dimension-1 character twin over any field `K`
containing a nontrivial `p`-th root of unity `ζ`. -/
lemma dim1CharTwin_of_zmodGauge {armLen : Fin 3 → ℕ} {p : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] (ζ : K) (hζp : ζ ^ p = 1) (hζne : ζ ≠ 1)
    (P : MultiArmThetaProblem 3 armLen) (φ : ∀ a : Fin 3, Fin (armLen a + 1) → ZMod p)
    (hInt : RespectsIntervals P φ) (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hSrc : ∀ s ∈ P.srcPrems, ∑ a : Fin 3, φ a (s a) = ∑ a : Fin 3, φ a (o a))
    (hSnk : ∀ t ∈ P.snkPrems, ∑ a : Fin 3, φ a (t a) = ∑ a : Fin 3, φ a (r a))
    (hSep : ∑ a : Fin 3, φ a (o a) ≠ ∑ a : Fin 3, φ a (r a)) :
    TwinLE K (multiArmThetaInc 3 armLen) P.toPremSet 1 := by
  have : NeZero p := ⟨hp.out.pos.ne'⟩
  let χ : ZMod p → K := fun z => ζ ^ z.val
  have hχAdd : ∀ x y : ZMod p, χ (x + y) = χ x * χ y := fun x y => by
    dsimp only [χ]; rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) p, pow_add, pow_mul, hζp, one_pow, one_mul]
  have hχZero : χ 0 = 1 := by simp [χ]
  have hχInj : Function.Injective χ := by
    have hleImp : ∀ x y : ZMod p, χ x = χ y → y.val ≤ x.val → x = y := fun x y hxy hle => by
      have hOrd : orderOf ζ = p := orderOf_eq_prime hζp hζne
      have hnz : ζ ^ y.val ≠ 0 := pow_ne_zero _ (fun h0 => by rw [h0, zero_pow hp.out.pos.ne'] at hζp; exact zero_ne_one hζp)
      have hPow : ζ ^ (x.val - y.val) = 1 := mul_right_cancel₀ hnz (by rw [← pow_add, Nat.sub_add_cancel hle, one_mul]; exact hxy)
      have hDiv : p ∣ x.val - y.val := by simpa [hOrd] using orderOf_dvd_of_pow_eq_one hPow
      rcases hDiv with ⟨k, hk⟩
      have hxlt := x.val_lt
      have hk0 : k = 0 := by
        by_contra hkpos
        have h1 : 1 ≤ k := Nat.pos_of_ne_zero hkpos
        have h2 : p ≤ p * k := Nat.le_mul_of_pos_right p h1
        omega
      rw [hk0, mul_zero] at hk
      exact ZMod.val_injective p (by omega)
    intro x y hxy
    rcases le_total y.val x.val with hle | hle
    · exact hleImp x y hxy hle
    · exact (hleImp y x hxy.symm hle).symm
  let T₀ : ∀ e : MultiArmSite 3 armLen, HNTensorK K (fun _ : MultiArmLeg 3 armLen => PUnit) (multiArmThetaInc 3 armLen e)
    | .src => fun _ => χ (∑ a : Fin 3, φ a (o a))
    | .snk => fun _ => χ (-(∑ a : Fin 3, φ a (r a)))
    | .site _ _ => fun _ => 1
  let T₁ : ∀ e : MultiArmSite 3 armLen, HNTensorK K (fun _ : MultiArmLeg 3 armLen => PUnit) (multiArmThetaInc 3 armLen e)
    | .src => fun _ => χ (∑ a : Fin 3, φ a 0)
    | .snk => fun _ => χ (-(∑ a : Fin 3, φ a (Fin.last (armLen a))))
    | .site a k => fun _ => χ (φ a k.succ - φ a k.castSucc)
  have hTel : ∀ (a : Fin 3) (i j : Fin (armLen a + 1)) (hij : i.val ≤ j.val),
      (∏ k ∈ Finset.univ.filter (fun k : Fin (armLen a) => i.val ≤ k.val ∧ k.val < j.val),
        χ (φ a k.succ - φ a k.castSucc)) = χ (φ a j - φ a i) := fun a i j hij => by
    suffices ∀ (d : ℕ) (hd : i.val + d ≤ armLen a),
        (∏ k ∈ Finset.univ.filter (fun k : Fin (armLen a) => i.val ≤ k.val ∧ k.val < i.val + d),
          χ (φ a k.succ - φ a k.castSucc)) = χ (φ a ⟨i.val + d, by omega⟩ - φ a i) by
      have hjEq : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin (armLen a + 1)) = j := Fin.ext (by dsimp; omega)
      simpa [hjEq, Nat.add_sub_of_le hij] using this (j.val - i.val) (by have := j.isLt; omega)
    intro d; induction d with
    | zero =>
      intro _; rw [show Finset.univ.filter (fun k : Fin (armLen a) => i.val ≤ k.val ∧ k.val < i.val + 0) = ∅ by ext; simp,
        Finset.prod_empty, show (⟨i.val + 0, by have := i.isLt; omega⟩ : Fin (armLen a + 1)) = i from Fin.ext (by simp), sub_self, hχZero]
    | succ d ih =>
      intro hd; let kL : Fin (armLen a) := ⟨i.val + d, by omega⟩
      have hSp : Finset.univ.filter (fun k : Fin (armLen a) => i.val ≤ k.val ∧ k.val < i.val + (d + 1)) =
          insert kL (Finset.univ.filter (fun k : Fin (armLen a) => i.val ≤ k.val ∧ k.val < i.val + d)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, kL]; omega
      rw [hSp, Finset.prod_insert (by simp [kL]), ih (by omega), ← hχAdd]
      congr 1; rw [show kL.succ = ⟨i.val + (d + 1), by omega⟩ from Fin.ext (by simp [kL]; omega),
        show kL.castSucc = ⟨i.val + d, by omega⟩ from Fin.ext (by simp [kL])]; ring
  have hEvalUnit : ∀ (T : ∀ e : MultiArmSite 3 armLen, HNTensorK K (fun _ : MultiArmLeg 3 armLen => PUnit) (multiArmThetaInc 3 armLen e))
      (A : Finset (MultiArmSite 3 armLen)) (O : Finset (MultiArmLeg 3 armLen)) (x : LegAssign (fun _ => PUnit) O),
      evalSubTNK (multiArmThetaInc 3 armLen) T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := fun T A O x => by
    unfold evalSubTNK; rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
    · rw [Finset.prod_congr rfl (fun (e : A) _ => show T e.1 _ = T e.1 (fun _ => PUnit.unit) by congr 1)]
      exact Finset.prod_coe_sort A (fun e => T e (fun _ => PUnit.unit))
    · intro w _ hne; exact absurd (funext fun l => Subsingleton.elim _ _) hne
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hProdχ : ∀ f : Fin 3 → ZMod p, (∏ a : Fin 3, χ (f a)) = χ (∑ a : Fin 3, f a) := fun f => by
    simp [Fin.prod_univ_three, Fin.sum_univ_three, hχAdd]
  have hDisjSite : ∀ {F : ∀ a : Fin 3, Finset (Fin (armLen a))},
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) (fun a => (F a).image (MultiArmSite.site a)) := fun {F} a₁ _ a₂ _ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
    exact hne (by cases hEq; rfl)
  refine ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance, fun _ => by simp, T₀, T₁, ?_, ?_⟩
  · intro A hA; funext x; rw [hEvalUnit, hEvalUnit]
    simp only [MultiArmThetaProblem.toPremSet, Finset.mem_union, Finset.mem_image] at hA
    rcases hA with (⟨iv, hiv, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨t, ht, rfl⟩
    · rw [Finset.prod_eq_one (fun e he => by rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩; rfl),
        multiIntervalScope, Finset.prod_image (by intro _ _ _ _ h; cases h; rfl),
        hTel iv.1 iv.2.1 iv.2.2 (le_of_lt (P.intervals_lt iv hiv)), hInt iv hiv, sub_self, hχZero]
    · rw [multiSrcScope, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_eq_one (fun e he => by rcases Finset.mem_biUnion.mp he with ⟨_, _, ha⟩; rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩; rfl),
        mul_one, Finset.prod_biUnion hDisjSite]
      have hArms : (∏ a : Fin 3, ∏ e ∈ (Finset.univ.filter (fun k : Fin (armLen a) => k.val < (s a).val)).image (.site a),
          T₁ e fun _ => PUnit.unit) = ∏ a : Fin 3, χ (φ a (s a) - φ a 0) :=
        Finset.prod_congr rfl fun a _ => by
          rw [Finset.prod_image (by intro _ _ _ _ h; cases h; rfl),
            show Finset.univ.filter (fun k : Fin (armLen a) => k.val < (s a).val) =
              Finset.univ.filter (fun k : Fin (armLen a) => (0 : Fin (armLen a + 1)).val ≤ k.val ∧ k.val < (s a).val) by ext; simp]
          exact hTel a 0 (s a) (Nat.zero_le _)
      rw [hArms, hProdχ, show T₀ .src (fun _ => PUnit.unit) = χ (∑ a : Fin 3, φ a (o a)) from rfl,
        show T₁ .src (fun _ => PUnit.unit) = χ (∑ a : Fin 3, φ a 0) from rfl, ← hχAdd, ← hSrc s hs]
      congr 1; simp [Fin.sum_univ_three]
    · rw [multiSnkScope, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_eq_one (fun e he => by rcases Finset.mem_biUnion.mp he with ⟨_, _, ha⟩; rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩; rfl),
        mul_one, Finset.prod_biUnion hDisjSite]
      have hArms : (∏ a : Fin 3, ∏ e ∈ (Finset.univ.filter (fun k : Fin (armLen a) => (t a).val ≤ k.val)).image (.site a),
          T₁ e fun _ => PUnit.unit) = ∏ a : Fin 3, χ (φ a (Fin.last (armLen a)) - φ a (t a)) :=
        Finset.prod_congr rfl fun a _ => by
          rw [Finset.prod_image (by intro _ _ _ _ h; cases h; rfl),
            show Finset.univ.filter (fun k : Fin (armLen a) => (t a).val ≤ k.val) =
              Finset.univ.filter (fun k : Fin (armLen a) => (t a).val ≤ k.val ∧ k.val < (Fin.last (armLen a)).val) by ext k; simp]
          exact hTel a (t a) (Fin.last (armLen a)) (by have := (t a).isLt; simp; omega)
      rw [hArms, hProdχ, show T₀ .snk (fun _ => PUnit.unit) = χ (-(∑ a : Fin 3, φ a (r a))) from rfl,
        show T₁ .snk (fun _ => PUnit.unit) = χ (-(∑ a : Fin 3, φ a (Fin.last (armLen a)))) from rfl,
        ← hχAdd, ← hSnk t ht]
      congr 1; simp [Fin.sum_univ_three]; ring
  · intro hEq
    have h0 := congrFun hEq (fun l => False.elim (Finset.notMem_empty l.1 l.2))
    rw [evalFullTNK, evalFullTNK, hEvalUnit, hEvalUnit] at h0
    have hSplit : (Finset.univ : Finset (MultiArmSite 3 armLen)) =
        insert .src (insert .snk (Finset.univ.biUnion fun a : Fin 3 => Finset.univ.image (.site a))) := by ext e; cases e <;> simp
    rw [hSplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_eq_one (fun e he => by rcases Finset.mem_biUnion.mp he with ⟨_, _, ha⟩; rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩; rfl),
      mul_one, Finset.prod_biUnion hDisjSite] at h0
    have hArms : (∏ a : Fin 3, ∏ e ∈ Finset.univ.image (.site a), T₁ e fun _ => PUnit.unit) =
        ∏ a : Fin 3, χ (φ a (Fin.last (armLen a)) - φ a 0) := Finset.prod_congr rfl fun a _ => by
      rw [Finset.prod_image (by intro _ _ _ _ h; cases h; rfl),
        show (Finset.univ : Finset (Fin (armLen a))) =
          Finset.univ.filter (fun k : Fin (armLen a) => (0 : Fin (armLen a + 1)).val ≤ k.val ∧ k.val < (Fin.last (armLen a)).val) by ext k; simp]
      exact hTel a 0 (Fin.last (armLen a)) (Nat.zero_le _)
    rw [hArms, hProdχ, show T₀ .src (fun _ => PUnit.unit) = χ (∑ a : Fin 3, φ a (o a)) from rfl,
      show T₀ .snk (fun _ => PUnit.unit) = χ (-(∑ a : Fin 3, φ a (r a))) from rfl,
      show T₁ .src (fun _ => PUnit.unit) = χ (∑ a : Fin 3, φ a 0) from rfl,
      show T₁ .snk (fun _ => PUnit.unit) = χ (-(∑ a : Fin 3, φ a (Fin.last (armLen a)))) from rfl,
      ← hχAdd, ← hχAdd, ← hχAdd] at h0
    have hZ := hχInj h0
    apply hSep; simp only [Fin.sum_univ_three] at hZ ⊢; linear_combination hZ

end CosetCriterion

/-! ==========================================================================
## Part 2 — Goursat 3-Factor Simple-Group Subdirect Blocks & Affine Holonomy
========================================================================== -/

section SimpleSubdirectAndHolonomy

/-- The 5 partition block decompositions of a subdirect subgroup of `G × G × G` for nonabelian simple `G`. -/
inductive SimpleCubeBlocks (G : Type*) [Group G] : Type _
  | all3 (α₁ α₂ : MulAut G) | pair01 (α : MulAut G) | pair02 (α : MulAut G) | pair12 (α : MulAut G) | discrete

def SimpleCubeBlocks.mem {G : Type*} [Group G] : SimpleCubeBlocks G → G × G × G → Prop
  | .all3 α₁ α₂, (x, y, z) => y = α₁ x ∧ z = α₂ x
  | .pair01 α, (x, y, _) => y = α x
  | .pair02 α, (x, _, z) => z = α x
  | .pair12 α, (_, y, z) => z = α y
  | .discrete, _ => True

lemma simple_prod_subdirect {G : Type*} [Group G] [IsSimpleGroup G] (I : Subgroup (G × G))
    (h1 : Function.Surjective (fun x : I => x.1.1)) (h2 : Function.Surjective (fun x : I => x.1.2)) :
    I = ⊤ ∨ ∃ α : MulAut G, ∀ x y : G, (x, y) ∈ I ↔ y = α x := by
  let K₁ : Subgroup G := ⟨⟨⟨{ x | (x, 1) ∈ I }, fun ha hb => by simpa using mul_mem ha hb⟩, I.one_mem⟩, fun ha => by simpa using inv_mem ha⟩
  let K₂ : Subgroup G := ⟨⟨⟨{ y | (1, y) ∈ I }, fun ha hb => by simpa using mul_mem ha hb⟩, I.one_mem⟩, fun ha => by simpa using inv_mem ha⟩
  have hN₁ : K₁.Normal := ⟨fun _ hx g => by obtain ⟨⟨⟨_, _⟩, h⟩, rfl⟩ := h1 g; simpa [K₁] using mul_mem (mul_mem h hx) (inv_mem h)⟩
  have hN₂ : K₂.Normal := ⟨fun _ hy g => by obtain ⟨⟨⟨_, _⟩, h⟩, rfl⟩ := h2 g; simpa [K₂] using mul_mem (mul_mem h hy) (inv_mem h)⟩
  rcases hN₁.eq_bot_or_eq_top with hK1 | hK1
  · rcases hN₂.eq_bot_or_eq_top with hK2 | hK2
    · right
      have hU : ∀ x : G, ∃! y : G, (x, y) ∈ I := fun x => by
        obtain ⟨⟨⟨_, y⟩, hxy⟩, rfl⟩ := h1 x
        exact ⟨y, hxy, fun y' hy' => mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hK2 ▸ (by simpa [K₂] using mul_mem hy' (inv_mem hxy) : y' * y⁻¹ ∈ K₂)))⟩
      let f : G → G := fun x => (hU x).choose
      have hfMem : ∀ x : G, (x, f x) ∈ I := fun x => (hU x).choose_spec.1
      let fHom : G →* G :=
        { toFun := f
          map_one' := ((hU 1).choose_spec.2 1 I.one_mem).symm
          map_mul' := fun a b => ((hU (a * b)).choose_spec.2 (f a * f b) (mul_mem (hfMem a) (hfMem b))).symm }
      exact ⟨MulEquiv.ofBijective fHom
        ⟨fun a b hab => by
            have hK : a * b⁻¹ ∈ K₁ := by
              change (a * b⁻¹, 1) ∈ I
              have h1 : (a * b⁻¹, f a * (f b)⁻¹) ∈ I := mul_mem (hfMem a) (inv_mem (hfMem b))
              change f a = f b at hab; rwa [hab, mul_inv_cancel] at h1
            exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hK1 ▸ hK)),
         fun y => by obtain ⟨⟨⟨x, _⟩, hxy⟩, rfl⟩ := h2 y; exact ⟨x, ((hU x).choose_spec.2 _ hxy).symm⟩⟩,
        fun x y => ⟨(hU x).choose_spec.2 y, fun hy => hy ▸ hfMem x⟩⟩
    · left; rw [eq_top_iff]; rintro ⟨x, y⟩ _
      obtain ⟨⟨⟨_, y'⟩, hxy⟩, rfl⟩ := h1 x
      have hK : (1, y * y'⁻¹) ∈ I := show y * y'⁻¹ ∈ K₂ from hK2 ▸ Subgroup.mem_top (y * y'⁻¹)
      simpa using mul_mem hK hxy
  · left; rw [eq_top_iff]; rintro ⟨x, y⟩ _
    obtain ⟨⟨⟨x', _⟩, hxy⟩, rfl⟩ := h2 y
    have hK : (x * x'⁻¹, 1) ∈ I := show x * x'⁻¹ ∈ K₁ from hK1 ▸ Subgroup.mem_top (x * x'⁻¹)
    simpa using mul_mem hK hxy

/-- **Goursat 3-Factor Simple-Group Subdirect Block Theorem (`17c-three-arm-encodings.md` §2):**
Any subgroup `U ≤ G × G × G` projecting surjectively onto all three copies of a nonabelian simple
group `G` decomposes as a product of automorphism-twisted diagonals on a partition of `Fin 3`. -/
theorem simple_cube_subdirect_blocks {G : Type*} [Group G] [IsSimpleGroup G]
    (hNonAb : ¬ ∀ a b : G, a * b = b * a) (U : Subgroup (G × G × G))
    (h0 : Function.Surjective (fun u : U => u.1.1)) (h1 : Function.Surjective (fun u : U => u.1.2.1))
    (h2 : Function.Surjective (fun u : U => u.1.2.2)) :
    ∃ B : SimpleCubeBlocks G, ∀ g : G × G × G, g ∈ U ↔ B.mem g := by
  let U01 : Subgroup (G × G) := U.map ⟨⟨fun g => (g.1, g.2.1), rfl⟩, fun _ _ => rfl⟩
  rcases simple_prod_subdirect U01
    (fun a => by obtain ⟨⟨g, hg⟩, rfl⟩ := h0 a; exact ⟨⟨_, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩⟩, rfl⟩)
    (fun b => by obtain ⟨⟨g, hg⟩, rfl⟩ := h1 b; exact ⟨⟨_, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩⟩, rfl⟩) with hTop01 | ⟨α, hα⟩
  · have hSurj01 : ∀ x y : G, ∃ z : G, (x, y, z) ∈ U := fun x y => by
      rcases Subgroup.mem_map.mp (hTop01 ▸ Subgroup.mem_top (x, y)) with ⟨⟨_, _, z⟩, hz, hEq⟩; cases hEq; exact ⟨z, hz⟩
    let K : Subgroup G := ⟨⟨⟨{ z | (1, 1, z) ∈ U }, fun ha hb => by simpa using mul_mem ha hb⟩, U.one_mem⟩, fun ha => by simpa using inv_mem ha⟩
    have hNK : K.Normal := ⟨fun _ hz g => by obtain ⟨⟨⟨_, _, _⟩, h⟩, rfl⟩ := h2 g; simpa [K] using mul_mem (mul_mem h hz) (inv_mem h)⟩
    rcases hNK.eq_bot_or_eq_top with hKbot | hKtop
    · have hU : ∀ x y : G, ∃! z : G, (x, y, z) ∈ U := fun x y => by
        obtain ⟨z, hz⟩ := hSurj01 x y
        exact ⟨z, hz, fun z' hz' => mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hKbot ▸ (by simpa [K] using mul_mem hz' (inv_mem hz) : z' * z⁻¹ ∈ K)))⟩
      let φ : G × G →* G :=
        { toFun := fun p => (hU p.1 p.2).choose, map_one' := ((hU 1 1).choose_spec.2 1 U.one_mem).symm
          map_mul' := fun a b => ((hU (a.1 * b.1) (a.2 * b.2)).choose_spec.2 ((hU a.1 a.2).choose * (hU b.1 b.2).choose)
            (mul_mem (hU a.1 a.2).choose_spec.1 (hU b.1 b.2).choose_spec.1)).symm }
      have hφIff : ∀ x y z : G, (x, y, z) ∈ U ↔ z = φ (x, y) := fun x y z => ⟨(hU x y).choose_spec.2 z, fun hz => hz ▸ (hU x y).choose_spec.1⟩
      have hφSurj : Function.Surjective φ := fun z => by obtain ⟨⟨⟨x, y, _⟩, h⟩, rfl⟩ := h2 z; exact ⟨(x, y), ((hφIff x y _).mp h).symm⟩
      let φ₀ : G →* G := φ.comp (MonoidHom.inl G G); let φ₁ : G →* G := φ.comp (MonoidHom.inr G G)
      have hSplit : ∀ x y : G, φ (x, y) = φ₀ x * φ₁ y := fun x y => by simpa [φ₀, φ₁] using φ.map_mul (x, 1) (1, y)
      have hComm : ∀ x y : G, φ₀ x * φ₁ y = φ₁ y * φ₀ x := fun x y => by
        calc φ₀ x * φ₁ y = φ ((x, 1) * (1, y)) := (φ.map_mul _ _).symm
          _ = φ ((1, y) * (x, 1)) := by simp
          _ = φ₁ y * φ₀ x := φ.map_mul _ _
      have hRN0 : φ₀.range.Normal := ⟨fun _ hz g => by
        rcases MonoidHom.mem_range.mp hz with ⟨x, rfl⟩; obtain ⟨⟨a, b⟩, rfl⟩ := hφSurj g
        exact MonoidHom.mem_range.mpr ⟨a * x * a⁻¹, by change φ (a * x * a⁻¹, 1) = φ (a, b) * φ (x, 1) * (φ (a, b))⁻¹; rw [← map_inv, ← map_mul, ← map_mul]; simp⟩⟩
      have hRN1 : φ₁.range.Normal := ⟨fun _ hz g => by
        rcases MonoidHom.mem_range.mp hz with ⟨y, rfl⟩; obtain ⟨⟨a, b⟩, rfl⟩ := hφSurj g
        exact MonoidHom.mem_range.mpr ⟨b * y * b⁻¹, by change φ (1, b * y * b⁻¹) = φ (a, b) * φ (1, y) * (φ (a, b))⁻¹; rw [← map_inv, ← map_mul, ← map_mul]; simp⟩⟩
      rcases φ₀.normal_ker.eq_bot_or_eq_top with hK0 | hK0 <;> rcases φ₁.normal_ker.eq_bot_or_eq_top with hK1 | hK1
      · exfalso; apply hNonAb
        have hI0 := (MonoidHom.ker_eq_bot_iff φ₀).mp hK0; have hI1 := (MonoidHom.ker_eq_bot_iff φ₁).mp hK1
        have hT0 : φ₀.range = ⊤ := hRN0.eq_bot_or_eq_top.resolve_left fun hB => by
          obtain ⟨a, b, hab⟩ := exists_pair_ne G
          exact hab (hI0 ((Subgroup.mem_bot.mp (hB ▸ ⟨a, rfl⟩)).trans (Subgroup.mem_bot.mp (hB ▸ ⟨b, rfl⟩)).symm))
        have hT1 : φ₁.range = ⊤ := hRN1.eq_bot_or_eq_top.resolve_left fun hB => by
          obtain ⟨a, b, hab⟩ := exists_pair_ne G
          exact hab (hI1 ((Subgroup.mem_bot.mp (hB ▸ ⟨a, rfl⟩)).trans (Subgroup.mem_bot.mp (hB ▸ ⟨b, rfl⟩)).symm))
        intro g₁ g₂
        obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp (hT0 ▸ Subgroup.mem_top g₁)
        obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp (hT1 ▸ Subgroup.mem_top g₂); exact hComm x y
      · have hT1 : ∀ y, φ₁ y = 1 := fun y => MonoidHom.mem_ker.mp (hK1 ▸ Subgroup.mem_top y)
        refine ⟨.pair02 (MulEquiv.ofBijective φ₀ ⟨(MonoidHom.ker_eq_bot_iff φ₀).mp hK0, fun g => by
          obtain ⟨⟨x, y⟩, rfl⟩ := hφSurj g; exact ⟨x, by rw [hSplit, hT1, mul_one]⟩⟩), fun ⟨x, y, z⟩ => by
          rw [hφIff, hSplit, hT1, mul_one]; rfl⟩
      · have hT0 : ∀ x, φ₀ x = 1 := fun x => MonoidHom.mem_ker.mp (hK0 ▸ Subgroup.mem_top x)
        refine ⟨.pair12 (MulEquiv.ofBijective φ₁ ⟨(MonoidHom.ker_eq_bot_iff φ₁).mp hK1, fun g => by
          obtain ⟨⟨x, y⟩, rfl⟩ := hφSurj g; exact ⟨y, by rw [hSplit, hT0, one_mul]⟩⟩), fun ⟨x, y, z⟩ => by
          rw [hφIff, hSplit, hT0, one_mul]; rfl⟩
      · exfalso; obtain ⟨a, b, hab⟩ := exists_pair_ne G
        obtain ⟨⟨x₁, y₁⟩, h₁⟩ := hφSurj a; obtain ⟨⟨x₂, y₂⟩, h₂⟩ := hφSurj b
        have hAll : ∀ x y, φ (x, y) = 1 := fun x y => by
          rw [hSplit, MonoidHom.mem_ker.mp (hK0 ▸ Subgroup.mem_top x), MonoidHom.mem_ker.mp (hK1 ▸ Subgroup.mem_top y), one_mul]
        exact hab ((h₁.symm.trans (hAll x₁ y₁)).trans ((hAll x₂ y₂).symm.trans h₂))
    · refine ⟨.discrete, fun ⟨x, y, z⟩ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
      obtain ⟨z', hz'⟩ := hSurj01 x y
      have hK : (1, 1, z * z'⁻¹) ∈ U := show z * z'⁻¹ ∈ K from hKtop ▸ Subgroup.mem_top (z * z'⁻¹)
      simpa using mul_mem hK hz'
  · let U02 : Subgroup (G × G) := U.map ⟨⟨fun g => (g.1, g.2.2), rfl⟩, fun _ _ => rfl⟩
    rcases simple_prod_subdirect U02
      (fun a => by obtain ⟨⟨g, hg⟩, rfl⟩ := h0 a; exact ⟨⟨_, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩⟩, rfl⟩)
      (fun c => by obtain ⟨⟨g, hg⟩, rfl⟩ := h2 c; exact ⟨⟨_, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩⟩, rfl⟩) with hTop02 | ⟨β, hβ⟩
    · refine ⟨.pair01 α, fun ⟨x, y, z⟩ => ⟨fun h => (hα x y).mp (Subgroup.mem_map.mpr ⟨_, h, rfl⟩), fun hy => ?_⟩⟩
      rcases Subgroup.mem_map.mp (hTop02 ▸ Subgroup.mem_top (x, z)) with ⟨⟨x', y', z'⟩, h', hEq⟩; cases hEq
      have hy' : y' = α x' := (hα x' y').mp (Subgroup.mem_map.mpr ⟨_, h', rfl⟩)
      rw [hy, ← hy']; exact h'
    · refine ⟨.all3 α β, fun ⟨x, y, z⟩ => ⟨fun h => ⟨(hα x y).mp (Subgroup.mem_map.mpr ⟨_, h, rfl⟩),
        (hβ x z).mp (Subgroup.mem_map.mpr ⟨_, h, rfl⟩)⟩, fun ⟨hy, hz⟩ => ?_⟩⟩
      obtain ⟨⟨⟨x', y', z'⟩, h'⟩, rfl⟩ := h0 x
      have hy' : y' = α x' := (hα x' y').mp (Subgroup.mem_map.mpr ⟨_, h', rfl⟩)
      have hz' : z' = β x' := (hβ x' z').mp (Subgroup.mem_map.mpr ⟨_, h', rfl⟩)
      rw [hy, hz, ← hy', ← hz']; exact h'

/-! ### Affine Link Walk-Holonomy & Linearized `𝔽_p^G` Orbit-Sum Obstruction -/

inductive WalkRel {H : Type*} [Group H] (links : List (Fin 3 × Fin 3 × H)) : Fin 3 → Fin 3 → H → Prop
  | refl (v : Fin 3) : WalkRel links v v 1
  | fwd {i j : Fin 3} {f : H} : (i, j, f) ∈ links → WalkRel links i j f
  | bwd {i j : Fin 3} {f : H} : (i, j, f) ∈ links → WalkRel links j i f⁻¹
  | trans {i j k : Fin 3} {f g : H} : WalkRel links i j f → WalkRel links j k g → WalkRel links i k (g * f)

lemma WalkRel.symm {H : Type*} [Group H] {links : List (Fin 3 × Fin 3 × H)} {i j : Fin 3} {f : H}
    (h : WalkRel links i j f) : WalkRel links j i f⁻¹ := by
  induction h with
  | refl v => simpa using WalkRel.refl (links := links) v
  | fwd hm => exact WalkRel.bwd hm
  | bwd hm => simpa using WalkRel.fwd hm
  | trans _ _ ih1 ih2 => simpa [mul_inv_rev] using WalkRel.trans ih2 ih1

def holSubgroup {H : Type*} [Group H] (links : List (Fin 3 × Fin 3 × H)) (v : Fin 3) : Subgroup H where
  carrier := { h | WalkRel links v v h }
  one_mem' := WalkRel.refl v
  mul_mem' := fun ha hb => WalkRel.trans hb ha
  inv_mem' := fun ha => ha.symm

lemma walkRel_apply {H G : Type*} [Group H] [MulAction H G] {links : List (Fin 3 × Fin 3 × H)}
    {x : Fin 3 → G} (hx : ∀ e ∈ links, x e.2.1 = e.2.2 • x e.1) {i j : Fin 3} {f : H}
    (hw : WalkRel links i j f) : x j = f • x i := by
  induction hw with
  | refl _ => simp | fwd hm => exact hx _ hm | bwd hm => rw [hx _ hm, inv_smul_smul] | trans _ _ ih1 ih2 => rw [ih2, ih1, mul_smul]

theorem links_compatible_iff_forall_hol_fixed {H G : Type*} [Group H] [MulAction H G]
    (links : List (Fin 3 × Fin 3 × H)) :
    (∃ x : Fin 3 → G, ∀ e ∈ links, x e.2.1 = e.2.2 • x e.1) ↔
      ∀ v : Fin 3, ∃ g : G, ∀ k ∈ holSubgroup links v, k • g = g := by
  classical
  constructor
  · rintro ⟨x, hx⟩ v; exact ⟨x v, fun k hk => (walkRel_apply hx hk).symm⟩
  · intro hFix
    let conn (u v : Fin 3) : Prop := ∃ f : H, WalkRel links u v f
    let compFin (u : Fin 3) : Finset (Fin 3) := Finset.univ.filter (fun v => conn u v)
    have hNe : ∀ u, (compFin u).Nonempty := fun u => ⟨u, by simp [compFin, conn]; exact ⟨1, WalkRel.refl u⟩⟩
    let root (u : Fin 3) : Fin 3 := (compFin u).min' (hNe u)
    have hRC : ∀ u, conn (root u) u := fun u =>
      let ⟨f, hf⟩ := (Finset.mem_filter.mp (Finset.min'_mem (compFin u) (hNe u))).2; ⟨f⁻¹, hf.symm⟩
    have hREq : ∀ {u v}, conn u v → root u = root v := fun {u v} ⟨f, hf⟩ => by
      have hS : compFin u = compFin v := by
        ext w; simp only [compFin, Finset.mem_filter, Finset.mem_univ, true_and, conn]
        exact ⟨fun ⟨g, hg⟩ => ⟨g * f⁻¹, WalkRel.trans hf.symm hg⟩, fun ⟨g, hg⟩ => ⟨g * f, WalkRel.trans hf hg⟩⟩
      simp only [root, hS]
    refine ⟨fun u => (hRC u).choose • (hFix (root u)).choose, fun ⟨i, j, f⟩ hm => ?_⟩
    have hr : root i = root j := hREq ⟨f, WalkRel.fwd hm⟩
    have hWalkI : WalkRel links (root j) i (hRC i).choose := by rw [← hr]; exact (hRC i).choose_spec
    have hFix' := (hFix (root j)).choose_spec _
      (WalkRel.trans (WalkRel.trans hWalkI (WalkRel.fwd hm)) (hRC j).choose_spec.symm)
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at hFix'; simpa [hr] using hFix'.symm

open scoped Classical in
lemma sum_eq_zero_of_const_on_orbits {K G : Type*} [Group K] [Fintype G] [MulAction K G]
    {p : ℕ} (hDiv : ∀ x : G, p ∣ Fintype.card (MulAction.orbit K x))
    (f : G → ZMod p) (hInv : ∀ k : K, ∀ x : G, f (k • x) = f x) : ∑ x : G, f x = 0 := by
  let orb (x : G) : Finset G := (MulAction.orbit K x).toFinset
  let S : Finset (Finset G) := Finset.univ.image orb
  have hU : S.biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, S, Finset.mem_image]
    exact ⟨orb x, ⟨x, trivial, rfl⟩, by simp [orb, MulAction.mem_orbit_self]⟩
  have hD : Set.PairwiseDisjoint (S : Set (Finset G)) id := fun O₁ h1 O₂ h2 hne => by
    rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]; intro z hz1 hz2; apply hne
    ext y; simp only [orb, Set.mem_toFinset]
    rw [← MulAction.orbit_eq_iff.mpr (by simpa [orb] using hz1), MulAction.orbit_eq_iff.mpr (by simpa [orb] using hz2)]
  rw [← hU, Finset.sum_biUnion hD]; refine Finset.sum_eq_zero fun O hO => ?_
  rcases Finset.mem_image.mp hO with ⟨x₀, _, rfl⟩
  rw [Finset.sum_congr rfl (g := fun _ => f x₀) (fun x hx => by
      rcases MulAction.mem_orbit_iff.mp (by simpa [orb] using hx) with ⟨k, rfl⟩; exact hInv k x₀),
    Finset.sum_const, nsmul_eq_mul, id_eq, show (orb x₀).card = Fintype.card (MulAction.orbit K x₀) by simp [orb, Set.toFinset_card]]
  rcases hDiv x₀ with ⟨m, hm⟩; rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

lemma exists_linearFunctional_sep {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (D : Submodule K W) {v : W} (hv : v ∉ D) : ∃ F : W →ₗ[K] K, (∀ d ∈ D, F d = 0) ∧ F v ≠ 0 := by
  let L : Submodule K W := Submodule.span K {v}
  have hDisjDL : Disjoint D L := Submodule.disjoint_def.mpr fun x hxD hxL => by
    rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
    by_cases hc : c = 0; · simp [hc]
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using D.smul_mem c⁻¹ hxD) hv
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (D ⊔ L)
  have hCompl : IsCompl L (D ⊔ Q) := ⟨Submodule.disjoint_def.mpr fun x hxL hxDQ => by
    rcases Submodule.mem_sup.mp hxDQ with ⟨d, hd, q, hq, rfl⟩
    have hq0 : q = 0 := (Submodule.mem_bot K).mp (hQ.inf_eq_bot ▸
      ⟨by simpa using (D ⊔ L).sub_mem (Submodule.mem_sup_right hxL) (Submodule.mem_sup_left hd), hq⟩)
    subst hq0; rw [add_zero] at hxL ⊢; exact Submodule.disjoint_def.mp hDisjDL d hd hxL,
    codisjoint_iff.mpr (by calc L ⊔ (D ⊔ Q) = (D ⊔ L) ⊔ Q := by ac_rfl
      _ = ⊤ := hQ.sup_eq_top)⟩
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ D.zero_mem)
  let coord : L →ₗ[K] K :=
    { toFun := fun x => (Submodule.mem_span_singleton.mp x.2).choose
      map_add' := fun x y => sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, add_smul, (Submodule.mem_span_singleton.mp (x + y).2).choose_spec,
          (Submodule.mem_span_singleton.mp x.2).choose_spec, (Submodule.mem_span_singleton.mp y.2).choose_spec]; simp)).resolve_right hv0)
      map_smul' := fun c x => sub_eq_zero.mp ((smul_eq_zero.mp (by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [sub_smul, mul_smul, (Submodule.mem_span_singleton.mp (c • x).2).choose_spec,
          (Submodule.mem_span_singleton.mp x.2).choose_spec]; simp)).resolve_right hv0) }
  refine ⟨coord.comp (Submodule.projectionOnto L (D ⊔ Q) hCompl),
    fun d hd => by simp [Submodule.projectionOnto_apply_right hCompl ⟨d, Submodule.mem_sup_left hd⟩], ?_⟩
  have hvL : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
  have h1 : coord ⟨v, hvL⟩ = 1 := by
    change (Submodule.mem_span_singleton.mp hvL).choose = 1
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, one_smul, (Submodule.mem_span_singleton.mp hvL).choose_spec, sub_self])).resolve_right hv0)
  simp [Submodule.projectionOnto_apply_left hCompl ⟨v, hvL⟩, h1]

open scoped Classical in
/-- **Affine-Holonomy Prime-Divisibility Obstruction (`17c-three-arm-encodings.md` §2):**
If a prime `p` divides every orbit size of the affine link holonomy of `(h_o U, h_r V)` at some
vertex `v : Fin 3`, replacing each cut label `g` by `e_g ∈ 𝔽_p^G` yields a separating `ZMod p`
functional, producing a rational cyclic permutation twin of dimension `p` and a dimension-1
character twin over any field with a nontrivial `p`-th root of unity. -/
theorem affineHolonomy_primeDivOrbits_implies_cyclicTwin {armLen : Fin 3 → ℕ}
    {G H : Type} [Fintype G] [DecidableEq G] [Group H] [MulAction H G]
    (P : MultiArmThetaProblem 3 armLen) (h : ∀ a : Fin 3, Fin (armLen a + 1) → G)
    (hInt : RespectsIntervals P h) (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (linksU linksV : List (Fin 3 × Fin 3 × H))
    (hU : ∀ s ∈ P.srcPrems, ∀ e ∈ linksU, cutElem h s e.2.1 = e.2.2 • cutElem h s e.1)
    (hV : ∀ t ∈ P.snkPrems, ∀ e ∈ linksV, cutElem h t e.2.1 = e.2.2 • cutElem h t e.1)
    (v : Fin 3) (p : ℕ) [hp : Fact p.Prime]
    (hDiv : ∀ x : G, p ∣ Fintype.card (MulAction.orbit (holSubgroup (linksU ++ linksV) v) x)) :
    TwinLE ℚ (multiArmThetaInc 3 armLen) P.toPremSet p ∧
      ∀ (K : Type) [Field K] (ζ : K), ζ ^ p = 1 → ζ ≠ 1 →
        TwinLE K (multiArmThetaInc 3 armLen) P.toPremSet 1 := by
  let W := Fin 3 → G → ZMod p
  let basisVec (g : Fin 3 → G) : W := fun a x => if x = g a then 1 else 0
  have hSubW : ∀ (f₁ f₂ : W) a x, (f₁ - f₂) a x = f₁ a x - f₂ a x := fun _ _ _ _ => rfl
  have hAddW : ∀ (f₁ f₂ : W) a x, (f₁ + f₂) a x = f₁ a x + f₂ a x := fun _ _ _ _ => rfl
  have hSmulW : ∀ (c : ZMod p) (f₁ : W) a x, (c • f₁) a x = c * f₁ a x := fun _ _ _ _ => rfl
  let DU := Submodule.span (ZMod p) { w : W | ∃ s ∈ P.srcPrems, w = basisVec (cutElem h s) - basisVec (cutElem h o) }
  let DV := Submodule.span (ZMod p) { w : W | ∃ t ∈ P.snkPrems, w = basisVec (cutElem h t) - basisVec (cutElem h r) }
  have hBL : ∀ (g : Fin 3 → G) (e : Fin 3 × Fin 3 × H), g e.2.1 = e.2.2 • g e.1 →
      ∀ x : G, basisVec g e.2.1 (e.2.2 • x) = basisVec g e.1 x := fun g ⟨_, _, _⟩ hg x => by simp [basisVec, hg]
  have hSpanProp : ∀ (S : Finset (∀ a : Fin 3, Fin (armLen a + 1))) (ref : ∀ a : Fin 3, Fin (armLen a + 1))
      (ls : List (Fin 3 × Fin 3 × H)) (hRef : ref ∈ S)
      (hS : ∀ s ∈ S, ∀ e ∈ ls, cutElem h s e.2.1 = e.2.2 • cutElem h s e.1)
      (d : W), d ∈ Submodule.span (ZMod p) { w : W | ∃ s ∈ S, w = basisVec (cutElem h s) - basisVec (cutElem h ref) } →
      (∀ e ∈ ls, ∀ x : G, d e.2.1 (e.2.2 • x) = d e.1 x) ∧ (∀ a : Fin 3, ∑ x : G, d a x = 0) :=
    fun S ref ls hRef hS d hd => Submodule.span_induction
      (fun _ ⟨s, hs, hw⟩ => hw ▸ ⟨fun e he x => by simp only [hSubW, hBL _ e (hS s hs e he) x, hBL _ e (hS ref hRef e he) x],
        fun a => by simp only [hSubW, Finset.sum_sub_distrib, basisVec]; simp⟩)
      ⟨fun _ _ _ => rfl, fun _ => Finset.sum_eq_zero fun _ _ => rfl⟩
      (fun _ _ _ _ hx hy => ⟨fun e he g => by simp only [hAddW, hx.1 e he g, hy.1 e he g],
        fun a => by simp only [hAddW, Finset.sum_add_distrib, hx.2 a, hy.2 a, add_zero]⟩)
      (fun _ _ _ hx => ⟨fun e he g => by simp only [hSmulW, hx.1 e he g],
        fun a => by simp only [hSmulW, ← Finset.mul_sum, hx.2 a, mul_zero]⟩) hd
  have hNotMem : basisVec (cutElem h o) - basisVec (cutElem h r) ∉ DU ⊔ DV := fun hMem => by
    rcases Submodule.mem_sup.mp hMem with ⟨dU, hdU, dV, hdV, hEq⟩
    let w : W := basisVec (cutElem h o) - dU
    have hwR : w = basisVec (cutElem h r) + dV := by
      funext a x; have h := congrFun (congrFun hEq a) x
      simp only [hAddW, hSubW] at h; dsimp only [w]; simp only [hSubW, hAddW]; linear_combination -h
    have hwL : ∀ e ∈ linksU ++ linksV, ∀ x : G, w e.2.1 (e.2.2 • x) = w e.1 x := fun e he x => by
      rcases List.mem_append.mp he with heU | heV
      · simp only [w, hSubW, hBL _ e (hU o ho e heU) x, (hSpanProp _ _ _ ho hU dU hdU).1 e heU x]
      · rw [hwR]; simp only [hAddW, hBL _ e (hV r hr e heV) x, (hSpanProp _ _ _ hr hV dV hdV).1 e heV x]
    have hwWalk : ∀ {i j : Fin 3} {f : H}, WalkRel (linksU ++ linksV) i j f → ∀ x : G, w j (f • x) = w i x := by
      intro i j f hw; induction hw with
      | refl _ => intro; simp
      | fwd hm => exact hwL _ hm
      | @bwd _ _ f' hm => intro x; simpa [smul_inv_smul] using (hwL _ hm (f'⁻¹ • x)).symm
      | trans _ _ ih1 ih2 => intro x; rw [mul_smul, ih2, ih1]
    have h0 := sum_eq_zero_of_const_on_orbits hDiv (w v) (fun k x => hwWalk k.2 x)
    have h1 : ∑ x : G, w v x = 1 := by
      simp only [w, hSubW, Finset.sum_sub_distrib, (hSpanProp _ _ _ ho hU dU hdU).2 v, sub_zero, basisVec]; simp
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨F, hFZ, hFN⟩ := exists_linearFunctional_sep (DU ⊔ DV) hNotMem
  let ψ : Fin 3 → G → ZMod p := fun a g => F (fun b x => if b = a ∧ x = g then 1 else 0)
  have hFB : ∀ g : Fin 3 → G, F (basisVec g) = ∑ a : Fin 3, ψ a (g a) := fun g => by
    have hDecomp : basisVec g = ∑ a : Fin 3, (fun (b : Fin 3) (x : G) => if b = a ∧ x = g a then (1 : ZMod p) else 0) := by
      funext b x; simp only [basisVec, Finset.sum_apply]; rw [Finset.sum_eq_single b]
      · simp
      · intro _ _ hab; simp [hab.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hDecomp, map_sum]
  let φ : ∀ a : Fin 3, Fin (armLen a + 1) → ZMod p := fun a k => ψ a (h a k)
  have hφSrc : ∀ s ∈ P.srcPrems, ∑ a : Fin 3, φ a (s a) = ∑ a : Fin 3, φ a (o a) := fun s hs =>
    sub_eq_zero.mp (by rw [← hFB, ← hFB, ← map_sub]; exact hFZ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨s, hs, rfl⟩)))
  have hφSnk : ∀ t ∈ P.snkPrems, ∑ a : Fin 3, φ a (t a) = ∑ a : Fin 3, φ a (r a) := fun t ht =>
    sub_eq_zero.mp (by rw [← hFB, ← hFB, ← map_sub]; exact hFZ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, rfl⟩)))
  have hφSep : ∑ a : Fin 3, φ a (o a) ≠ ∑ a : Fin 3, φ a (r a) := by rw [map_sub, hFB, hFB, sub_ne_zero] at hFN; exact hFN
  refine ⟨?_, fun K _ ζ hζp hζne => dim1CharTwin_of_zmodGauge ζ hζp hζne P φ (fun iv hiv => by simp [φ, hInt iv hiv]) o r hφSrc hφSnk hφSep⟩
  let hM : ∀ a : Fin 3, Fin (armLen a + 1) → Multiplicative (ZMod p) := fun a k => Multiplicative.ofAdd (φ a k)
  have hMDisj : Disjoint (leftCosetSet (cutElem hM o) (srcSubgroup P hM o)) (leftCosetSet (cutElem hM r) (snkSubgroup P hM r)) := by
    rw [Set.disjoint_left]; intro x hxU hxV
    let sumH : (∀ _ : Fin 3, Multiplicative (ZMod p)) →* Multiplicative (ZMod p) :=
      ⟨⟨fun g => Multiplicative.ofAdd (∑ a : Fin 3, Multiplicative.toAdd (g a)), by simp⟩, fun _ _ => by simp [Finset.sum_add_distrib]⟩
    have hU0 : sumH ((cutElem hM o)⁻¹ * x) = 1 := (Subgroup.closure_le (K := sumH.ker)).mpr (fun g hg => by
      rcases hg with ⟨s, hs, rfl⟩; change sumH ((cutElem hM o)⁻¹ * cutElem hM s) = 1
      simp only [sumH, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.inv_apply, cutElem, hM,
        toAdd_mul, toAdd_inv, toAdd_ofAdd, Finset.sum_add_distrib, Finset.sum_neg_distrib, hφSrc s hs, neg_add_cancel]; rfl) hxU
    have hV0 : sumH ((cutElem hM r)⁻¹ * x) = 1 := (Subgroup.closure_le (K := sumH.ker)).mpr (fun g hg => by
      rcases hg with ⟨t, ht, rfl⟩; change sumH ((cutElem hM r)⁻¹ * cutElem hM t) = 1
      simp only [sumH, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.inv_apply, cutElem, hM,
        toAdd_mul, toAdd_inv, toAdd_ofAdd, Finset.sum_add_distrib, Finset.sum_neg_distrib, hφSnk t ht, neg_add_cancel]; rfl) hxV
    rw [map_mul, map_inv, inv_mul_eq_one] at hU0 hV0
    have hAdd := congrArg Multiplicative.toAdd (hU0.trans hV0.symm)
    simp only [sumH, MonoidHom.coe_mk, OneHom.coe_mk, cutElem, hM, toAdd_ofAdd] at hAdd; exact hφSep hAdd
  have hTw := threeArm_cosets_disjoint_implies_ratPermTwin P hM (fun iv hiv => by simp [hM, φ, hInt iv hiv]) o r hMDisj
  have hC : Fintype.card (Multiplicative (ZMod p)) = p := by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  simpa [hC] using hTw

end SimpleSubdirectAndHolonomy

/-! ==========================================================================
## Part 3 — `Aut(A₅) = S₅`, `Hol(A₅)` Affine-Orbit Dichotomy, & Main Theorem
========================================================================== -/

section A5HolomorphDichotomy

private lemma conj_pow {G : Type*} [Group G] (a b : G) (n : ℕ) :
    (a * b * a⁻¹) ^ n = a * b ^ n * a⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

abbrev S5 := Equiv.Perm (Fin 5)
abbrev A5 := alternatingGroup (Fin 5)

lemma card_S5 : Fintype.card S5 = 120 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
lemma card_A5 : Fintype.card A5 = 60 := by
  rw [← Nat.card_eq_fintype_card, nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

private instance instMulActionA5Fin5 : MulAction A5 (Fin 5) where
  smul g x := g.1 x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def pointStabA5 (i : Fin 5) : Subgroup A5 where
  carrier := { g | g.1 i = i }
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb => by change a.1 (b.1 i) = i; rw [hb, ha]
  inv_mem' := fun {a} ha => (Equiv.symm_apply_eq a.1).mpr ha.symm

lemma a5_transitive (i j : Fin 5) : ∃ g : A5, g.1 i = j := by
  by_cases hij : i = j
  · subst hij; exact ⟨1, rfl⟩
  · obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    exact ⟨⟨Equiv.swap i j * Equiv.swap j k, by rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hkj.symm]; norm_num⟩,
      by simp [Equiv.swap_apply_of_ne_of_ne hij hki.symm]⟩

open scoped Classical in
lemma card_pointStabA5 (i : Fin 5) : Fintype.card (pointStabA5 i) = 12 := by
  have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A5 i
  have hOrb : MulAction.orbit A5 i = Set.univ := Set.eq_univ_of_forall (a5_transitive i)
  have hC1 : Fintype.card (MulAction.orbit A5 i) = 5 := by rw [hOrb]; simp
  have hC2 : Fintype.card (MulAction.stabilizer A5 i) = Fintype.card (pointStabA5 i) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hC1, hC2, card_A5] at hOS; omega

lemma pointStabA5_inj {i j : Fin 5} (h : pointStabA5 i = pointStabA5 j) : i = j := by
  by_contra hne
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
  obtain ⟨l, hli, hlj, hlk⟩ : ∃ l : Fin 5, l ≠ i ∧ l ≠ j ∧ l ≠ k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  let σ : S5 := Equiv.swap j k * Equiv.swap k l
  have hE : σ ∈ A5 := by rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hkj.symm, Equiv.Perm.sign_swap hlk.symm]; norm_num
  have hM : (⟨σ, hE⟩ : A5) ∈ pointStabA5 j := h ▸ (by change σ i = i; simp [σ, Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm, Equiv.swap_apply_of_ne_of_ne hne hki.symm])
  exact hkj ((by simp [σ, Equiv.swap_apply_of_ne_of_ne hkj.symm hlj.symm] : σ j = k).symm.trans hM)

open scoped Classical in
lemma a5_proper_subgroup_card_le_12 {M : Subgroup A5} (hNe : M ≠ ⊤) : Fintype.card M ≤ 12 := by
  have hMul := M.index_mul_card; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_A5] at hMul
  by_contra hGt
  have hIdxGt1 : 1 < M.index := by
    by_contra hle
    have h0 : M.index ≠ 0 := fun h0 => by rw [h0, zero_mul] at hMul; omega
    exact hNe (Subgroup.index_eq_one.mp (by omega))
  let ρ : A5 →* Equiv.Perm (A5 ⧸ M) := MulAction.toPermHom A5 (A5 ⧸ M)
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hInj : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp (ρ.normal_ker.eq_bot_or_eq_top.resolve_right fun hTop =>
    hNe (eq_top_iff.mpr fun g _ => by
      have h1 : (g : A5 ⧸ M) = QuotientGroup.mk (1 : A5) :=
        Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp (hTop ▸ Subgroup.mem_top g)) (QuotientGroup.mk 1)
      simpa [QuotientGroup.eq] using h1))
  have hLe := Fintype.card_le_of_injective ρ hInj
  rw [card_A5, Fintype.card_perm, ← Nat.card_eq_fintype_card] at hLe
  change 60 ≤ M.index.factorial at hLe
  have hIdxLt : M.index < 5 := by nlinarith
  have : M.index.factorial ≤ 24 := by interval_cases M.index <;> decide
  omega

open scoped Classical in
lemma a5_subgroup_card_12_is_stab {M : Subgroup A5} (hM : Fintype.card M = 12) : ∃ i : Fin 5, M = pointStabA5 i := by
  suffices hFix : ∃ i : Fin 5, ∀ g : M, g.1.1 i = i by
    rcases hFix with ⟨i, hi⟩
    exact ⟨i, Subgroup.eq_of_le_of_card_ge (fun g hg => hi ⟨g, hg⟩) (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hM, card_pointStabA5])⟩
  by_contra hNoFix; push Not at hNoFix
  have hOrbDvd : ∀ x : Fin 5, Fintype.card (MulAction.orbit M x) ∣ 12 := fun x =>
    ⟨_, (by rw [← hM]; exact (MulAction.card_orbit_mul_card_stabilizer_eq_card_group M x).symm)⟩
  have hOrbGt1 : ∀ x : Fin 5, 1 < Fintype.card (MulAction.orbit M x) := fun x => by
    by_contra hle; obtain ⟨g, hg⟩ := hNoFix x
    have := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card (MulAction.orbit M x) ≤ 1)
    exact hg (congrArg Subtype.val (Subsingleton.elim (⟨g.1.1 x, ⟨g, rfl⟩⟩ : MulAction.orbit M x) ⟨x, MulAction.mem_orbit_self x⟩))
  have hEx2 : ∃ x : Fin 5, Fintype.card (MulAction.orbit M x) = 2 := by
    by_contra hNo2; push Not at hNo2
    let orb (x : Fin 5) : Finset (Fin 5) := (MulAction.orbit M x).toFinset
    let S : Finset (Finset (Fin 5)) := Finset.univ.image orb
    have hU : S.biUnion id = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, S, Finset.mem_image]
      exact ⟨orb x, ⟨x, trivial, rfl⟩, by simp [orb, MulAction.mem_orbit_self]⟩
    have hD : Set.PairwiseDisjoint (S : Set (Finset (Fin 5))) id := fun O₁ h1 O₂ h2 hne => by
      rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]; intro z hz1 hz2; apply hne
      ext y; simp only [orb, Set.mem_toFinset]; rw [← MulAction.orbit_eq_iff.mpr (by simpa [orb] using hz1), MulAction.orbit_eq_iff.mpr (by simpa [orb] using hz2)]
    have hSum : ∑ O ∈ S, O.card = 5 := by have h := Finset.card_biUnion hD; rw [hU, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
    have hGe3 : ∀ O ∈ S, 3 ≤ O.card := fun O hO => by
      rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩
      have hC : (orb x).card = Fintype.card (MulAction.orbit M x) := Set.toFinset_card _
      have := hOrbGt1 x; have := hNo2 x; omega
    have hLe4 : ∀ O ∈ S, O.card ≤ 4 := fun O hO => by
      rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩
      have hC : (orb x).card = Fintype.card (MulAction.orbit M x) := by simp [orb, Set.toFinset_card]
      have hD := hOrbDvd x; have hL5 : (orb x).card ≤ 5 := by simpa using Finset.card_le_univ (orb x)
      have hNe5 : (orb x).card ≠ 5 := fun h5 => by rw [← hC, h5] at hD; norm_num at hD
      omega
    have hS1 : S.card = 1 := by
      have h3 : 3 * S.card ≤ 5 := by
        calc 3 * S.card = ∑ _O ∈ S, 3 := by simp [mul_comm]
          _ ≤ ∑ O ∈ S, O.card := Finset.sum_le_sum hGe3
          _ = 5 := hSum
      have hPos : 1 ≤ S.card := Finset.card_pos.mpr ⟨orb 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩; omega
    rcases Finset.card_eq_one.mp hS1 with ⟨O, hO⟩
    rw [hO, Finset.sum_singleton] at hSum
    have hO4 := hLe4 O (by rw [hO]; simp)
    omega
  rcases hEx2 with ⟨x₀, hx₀⟩; let O : Finset (Fin 5) := (MulAction.orbit M x₀).toFinset
  have hOcard : O.card = 2 := by simpa [O, Set.toFinset_card] using hx₀
  have hOinv : ∀ (g : M) (y : Fin 5), g.1.1 y ∈ O ↔ y ∈ O := fun g y => by
    simp only [O, Set.mem_toFinset]
    exact ⟨fun ⟨k, hk⟩ => ⟨g⁻¹ * k, by change g.1.1⁻¹ (k.1.1 x₀) = y; exact (Equiv.symm_apply_eq g.1.1).mpr hk⟩,
      fun ⟨k, hk⟩ => ⟨g * k, by change g.1.1 (k.1.1 x₀) = g.1.1 y; exact congrArg g.1.1 hk⟩⟩
  let resO (g : M) : Equiv.Perm {y : Fin 5 // y ∈ O} :=
    ⟨fun y => ⟨g.1.1 y.1, (hOinv g y.1).mpr y.2⟩, fun y => ⟨g.1.1⁻¹ y.1, (hOinv g⁻¹ y.1).mpr y.2⟩,
      fun y => Subtype.ext (g.1.1.symm_apply_apply y.1), fun y => Subtype.ext (g.1.1.apply_symm_apply y.1)⟩
  let resC (g : M) : Equiv.Perm {y : Fin 5 // y ∉ O} :=
    ⟨fun y => ⟨g.1.1 y.1, fun h => y.2 ((hOinv g y.1).mp h)⟩, fun y => ⟨g.1.1⁻¹ y.1, fun h => y.2 ((hOinv g⁻¹ y.1).mp h)⟩,
      fun y => Subtype.ext (g.1.1.symm_apply_apply y.1), fun y => Subtype.ext (g.1.1.apply_symm_apply y.1)⟩
  let sgnP : (Equiv.Perm {y : Fin 5 // y ∈ O} × Equiv.Perm {y : Fin 5 // y ∉ O}) →* ℤˣ :=
    (Equiv.Perm.sign.comp (MonoidHom.fst _ _)) * (Equiv.Perm.sign.comp (MonoidHom.snd _ _))
  have hInK : ∀ g : M, (resO g, resC g) ∈ sgnP.ker := fun g => by
    rw [MonoidHom.mem_ker]
    have hConj : Equiv.Perm.subtypeCongr (resO g) (resC g) = g.1.1 :=
      Equiv.ext fun y => by
        by_cases hy : y ∈ O
        · exact Equiv.Perm.subtypeCongr.left_apply (resO g) (resC g) hy
        · exact Equiv.Perm.subtypeCongr.right_apply (resO g) (resC g) hy
    have hSgn : Equiv.Perm.sign g.1.1 = Equiv.Perm.sign (resO g) * Equiv.Perm.sign (resC g) := by
      rw [← hConj]; convert Equiv.Perm.sign_subtypeCongr (resO g) (resC g)
    simpa [sgnP] using hSgn.symm.trans (Equiv.Perm.mem_alternatingGroup.mp g.1.2)
  have hSurj : Function.Surjective sgnP := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [Fintype.card_coe, hOcard]; omega : 1 < Fintype.card {y : Fin 5 // y ∈ O})
      exact ⟨(Equiv.swap a b, 1), by simp [sgnP, Equiv.Perm.sign_swap hab]⟩
  have hKC : Fintype.card sgnP.ker = 6 := by
    have hMul := sgnP.ker.index_mul_card
    have hIdx : sgnP.ker.index = 2 := by rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hSurj]; simp [Nat.card_eq_fintype_card]
    have hTot : Fintype.card (Equiv.Perm {y : Fin 5 // y ∈ O} × Equiv.Perm {y : Fin 5 // y ∉ O}) = 12 := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, hOcard]
      have hCompl := Fintype.card_subtype_compl (p := (· ∈ O)); rw [Fintype.card_fin, Fintype.card_coe, hOcard] at hCompl
      rw [show Fintype.card {y : Fin 5 // y ∉ O} = 3 by omega]; norm_num
    rw [hIdx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hTot] at hMul; omega
  have hLe6 := Fintype.card_le_of_injective (fun g : M => (⟨(resO g, resC g), hInK g⟩ : sgnP.ker)) fun a b hab =>
    Subtype.ext <| Subtype.ext <| Equiv.ext fun y => by
      by_cases hy : y ∈ O
      · exact congrArg Subtype.val (Equiv.Perm.congr_fun (congrArg (fun u : sgnP.ker => u.1.1) hab) ⟨y, hy⟩)
      · exact congrArg Subtype.val (Equiv.Perm.congr_fun (congrArg (fun u : sgnP.ker => u.1.2) hab) ⟨y, hy⟩)
  rw [hM, hKC] at hLe6; omega

/-- **`Aut(A₅) = S₅`:** Every automorphism of `A₅` is conjugation by a permutation `s ∈ S₅`. -/
theorem a5_aut_eq_conj (φ : MulAut A5) : ∃ s : S5, ∀ g : A5, (φ g).1 = s * g.1 * s⁻¹ := by
  classical
  have hImg : ∀ i : Fin 5, ∃ j : Fin 5, (pointStabA5 i).map φ.toMonoidHom = pointStabA5 j := fun i =>
    a5_subgroup_card_12_is_stab (by rw [← Nat.card_eq_fintype_card, Subgroup.card_map_of_injective φ.injective, Nat.card_eq_fintype_card, card_pointStabA5])
  let sFun : Fin 5 → Fin 5 := fun i => (hImg i).choose
  have hsSpec : ∀ i : Fin 5, (pointStabA5 i).map φ.toMonoidHom = pointStabA5 (sFun i) := fun i => (hImg i).choose_spec
  have hsInj : Function.Injective sFun := fun i j hij => pointStabA5_inj <| by
    have hMap : (pointStabA5 i).map φ.toMonoidHom = (pointStabA5 j).map φ.toMonoidHom := by rw [hsSpec i, hsSpec j, hij]
    ext x; simpa [Subgroup.mem_map, φ.injective.eq_iff] using SetLike.ext_iff.mp hMap (φ x)
  let s : S5 := Equiv.ofBijective sFun ⟨hsInj, Finite.injective_iff_surjective.mp hsInj⟩
  refine ⟨s, fun g => Equiv.ext fun y => ?_⟩; obtain ⟨i, rfl⟩ := s.surjective y
  have hConj : ∀ (u : A5) (a : Fin 5), (pointStabA5 a).map (MulAut.conj u).toMonoidHom = pointStabA5 (u.1 a) := fun u a => by
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩; change u.1 (w.1 (u.1⁻¹ (u.1 a))) = u.1 a; rw [perm_inv_apply_self, hw]
    · intro hx; exact ⟨u⁻¹ * x * u, by change u.1⁻¹ (x.1 (u.1 a)) = a; rw [hx, perm_inv_apply_self], by group⟩
  have hEq : pointStabA5 (sFun (g.1 i)) = pointStabA5 ((φ g).1 (sFun i)) := by
    rw [← hsSpec (g.1 i), ← hConj g i, ← hConj (φ g) (sFun i), ← hsSpec i]
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨φ w, ⟨w, hw, rfl⟩, by simp [map_mul, map_inv]⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨g * w * g⁻¹, ⟨w, hw, rfl⟩, by simp [map_mul, map_inv]⟩
  change (φ g).1 (s i) = s (g.1 (s⁻¹ (s i)))
  rw [perm_inv_apply_self]; exact (pointStabA5_inj hEq).symm

private instance instMulActionA4Fin4 : MulAction (pointStabA5 4) (Fin 4) where
  smul g a := ⟨(g.1.1 a.castSucc).val, by
    have hne : g.1.1 a.castSucc ≠ 4 := fun h => (Fin.castSucc_lt_last a).ne (g.1.1.injective (h.trans g.2.symm))
    have := (g.1.1 a.castSucc).isLt; omega⟩
  one_smul _ := Fin.ext rfl
  mul_smul _ _ _ := Fin.ext rfl

/-- **`Aut(A₄) = S₄`:** Every automorphism of `pointStabA5 4` is conjugation by some `s ∈ S₅` fixing `4`. -/
lemma a4_aut_eq_conj (ψ : MulAut (pointStabA5 4)) :
    ∃ s : S5, s 4 = 4 ∧ ∀ g : pointStabA5 4, (ψ g).1.1 = s * g.1.1 * s⁻¹ := by
  classical
  let P (a : Fin 4) : Subgroup (pointStabA5 4) :=
    ⟨⟨⟨{ g | g.1.1 a.castSucc = a.castSucc }, fun {x y} hx hy => by change x.1.1 (y.1.1 a.castSucc) = a.castSucc; rw [hy, hx]⟩, rfl⟩,
      fun {x} hx => (Equiv.symm_apply_eq x.1.1).mpr hx.symm⟩
  have hTrans4 : ∀ a b : Fin 4, ∃ g : pointStabA5 4, g • a = b := fun a b => by
    by_cases hab : a = b
    · subst hab; exact ⟨1, rfl⟩
    · obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
      let σ : S5 := Equiv.swap a.castSucc b.castSucc * Equiv.swap b.castSucc c.castSucc
      have hE : σ ∈ A5 := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul,
          Equiv.Perm.sign_swap (Fin.castSucc_injective 4 |>.ne hab),
          Equiv.Perm.sign_swap (Fin.castSucc_injective 4 |>.ne hcb.symm)]; norm_num
      have h4 : σ 4 = 4 := by
        change (Equiv.swap a.castSucc b.castSucc) ((Equiv.swap b.castSucc c.castSucc) (Fin.last 4)) = Fin.last 4
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne',
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne']
      refine ⟨⟨⟨σ, hE⟩, h4⟩, Fin.ext ?_⟩
      change (σ a.castSucc).val = b.val
      have h1 : Equiv.swap b.castSucc c.castSucc a.castSucc = a.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective 4 |>.ne hab) (Fin.castSucc_injective 4 |>.ne hca.symm)
      simp [σ, h1]
  have hPcard : ∀ a : Fin 4, Fintype.card (P a) = 3 := fun a => by
    have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (pointStabA5 4) a
    have hOrb : MulAction.orbit (pointStabA5 4) a = Set.univ := Set.eq_univ_of_forall (hTrans4 a)
    have hC1 : Fintype.card (MulAction.orbit (pointStabA5 4) a) = 4 := by rw [hOrb]; simp
    have hC2 : Fintype.card (MulAction.stabilizer (pointStabA5 4) a) = Fintype.card (P a) :=
      Fintype.card_congr ⟨fun g => ⟨g.1, Fin.ext (show (g.1.1.1 a.castSucc).val = a.castSucc.val from congrArg (Fin.val : Fin 4 → ℕ) (show g.1 • a = a from g.2))⟩,
        fun g => ⟨g.1, Fin.ext (show (g.1 • a).val = a.val from congrArg (Fin.val : Fin 5 → ℕ) (show g.1.1.1 a.castSucc = a.castSucc from g.2))⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [hC1, hC2, card_pointStabA5] at hOS; omega
  have hPinj : ∀ {a b : Fin 4}, P a = P b → a = b := fun {a b} hab => by
    by_contra hne
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide
    obtain ⟨d, hda, hdb, hdc⟩ : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    let σ : S5 := Equiv.swap b.castSucc c.castSucc * Equiv.swap c.castSucc d.castSucc
    have hE : σ ∈ A5 := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (Fin.castSucc_injective 4 |>.ne hcb.symm),
        Equiv.Perm.sign_swap (Fin.castSucc_injective 4 |>.ne hdc.symm)]; norm_num
    have h4 : σ 4 = 4 := by
      change (Equiv.swap b.castSucc c.castSucc) ((Equiv.swap c.castSucc d.castSucc) (Fin.last 4)) = Fin.last 4
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne',
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne']
    have ha : σ a.castSucc = a.castSucc := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective 4 |>.ne hca.symm) (Fin.castSucc_injective 4 |>.ne hda.symm),
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective 4 |>.ne hne) (Fin.castSucc_injective 4 |>.ne hca.symm)]
    have hb : (⟨⟨σ, hE⟩, h4⟩ : pointStabA5 4) ∈ P b := hab ▸ ha
    have hbc : σ b.castSucc = c.castSucc := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective 4 |>.ne hcb.symm) (Fin.castSucc_injective 4 |>.ne hdb.symm)]
    exact (Fin.castSucc_injective 4 |>.ne hcb) (hbc.symm.trans hb)
  have hOrder3 : ∀ Q : Subgroup (pointStabA5 4), Fintype.card Q = 3 → ∃ a : Fin 4, Q = P a := fun Q hQ => by
    obtain ⟨g, hg1⟩ : ∃ g : Q, g ≠ 1 := by
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Q)
      by_cases hx : x = 1
      · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
      · exact ⟨x, hx⟩
    have hgOrd : orderOf g = 3 := ((Nat.dvd_prime Nat.prime_three).mp (hQ ▸ orderOf_dvd_card)).resolve_left (fun h1 => hg1 (orderOf_eq_one_iff.mp h1))
    have hg3 : g.1 ^ 3 = 1 := by
      have : g ^ 3 = 1 := by rw [← hgOrd]; exact pow_orderOf_eq_one g
      exact congrArg Subtype.val this
    have hg1' : g.1 ≠ 1 := fun h => hg1 (Subtype.ext h)
    have hExMove : ∃ a : Fin 4, g.1 • a ≠ a := by
      by_contra hAll; push Not at hAll; apply hg1'
      apply Subtype.ext; apply Subtype.ext; ext i
      by_cases hi : i.val < 4
      · exact show (g.1.1.1 i).val = i.val from congrArg (Fin.val : Fin 4 → ℕ) (hAll ⟨i.val, hi⟩)
      · have hi4 : i = 4 := Fin.ext (by have := i.isLt; omega); subst hi4; exact congrArg Fin.val g.1.2
    rcases hExMove with ⟨a₀, ha₀⟩
    have hNe1 : g.1 • a₀ ≠ a₀ := ha₀
    have hNe2 : (g.1 ^ 2) • a₀ ≠ a₀ := fun h => ha₀ (by
      have h3 : g.1 • ((g.1 ^ 2) • a₀) = a₀ := by rw [← mul_smul, ← pow_succ', hg3, one_smul]
      rw [h] at h3; exact h3)
    have hNe12 : (g.1 ^ 2) • a₀ ≠ g.1 • a₀ := fun h => ha₀ (by
      have : g.1 • (g.1 • a₀) = g.1 • a₀ := by simpa [pow_two, mul_smul] using h
      exact (MulAction.injective g.1) this)
    let T : Finset (Fin 4) := {a₀, g.1 • a₀, (g.1 ^ 2) • a₀}
    have hTc : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hNe12.symm]
      · simp [hNe1.symm, hNe2.symm]
    obtain ⟨a, haNotT⟩ : ∃ a : Fin 4, a ∉ T := by
      by_contra hAll; push Not at hAll
      have hU : T = Finset.univ := Finset.eq_univ_iff_forall.mpr hAll
      rw [hU, Finset.card_univ, Fintype.card_fin] at hTc; omega
    have haFix : g.1 • a = a := by
      have hInT : ∀ x ∈ T, g.1 • x ∈ T := fun x hx => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [pow_two, mul_smul]))
        · exact Or.inl (by rw [← mul_smul, ← pow_succ', hg3, one_smul])
      have hNotIn : g.1 • a ∉ T := fun hga => haNotT (by
        have h3 : (g.1 ^ 2) • (g.1 • a) = a := by rw [← mul_smul, ← pow_succ, hg3, one_smul]
        rw [← h3, pow_two, mul_smul]; exact hInT _ (hInT _ hga))
      have hTc1 : Tᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hTc]
      rcases Finset.card_eq_one.mp hTc1 with ⟨b, hb⟩
      have h1 : g.1 • a = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_compl.mpr hNotIn)
      have h2 : a = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_compl.mpr haNotT)
      exact h1.trans h2.symm
    have ha : g.1 ∈ P a := Fin.ext (show (g.1.1.1 a.castSucc).val = a.castSucc.val from congrArg (Fin.val : Fin 4 → ℕ) haFix)
    have hOrdCoe : orderOf g.1 = orderOf g := orderOf_injective Q.subtype Subtype.coe_injective g
    have hGen : Subgroup.zpowers g.1 = Q := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.2)
      (by rw [Nat.card_zpowers, hOrdCoe, hgOrd, Nat.card_eq_fintype_card, hQ])
    exact ⟨a, Subgroup.eq_of_le_of_card_ge (by rw [← hGen, Subgroup.zpowers_le]; exact ha)
      (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ, hPcard a])⟩
  have hImg : ∀ a : Fin 4, ∃ b : Fin 4, (P a).map ψ.toMonoidHom = P b := fun a =>
    hOrder3 _ (by rw [← Nat.card_eq_fintype_card, Subgroup.card_map_of_injective ψ.injective, Nat.card_eq_fintype_card, hPcard a])
  let s4Fun : Fin 4 → Fin 4 := fun a => (hImg a).choose
  have hs4Spec : ∀ a : Fin 4, (P a).map ψ.toMonoidHom = P (s4Fun a) := fun a => (hImg a).choose_spec
  have hs4Inj : Function.Injective s4Fun := fun a b hab => hPinj <| by
    have hMap : (P a).map ψ.toMonoidHom = (P b).map ψ.toMonoidHom := by rw [hs4Spec a, hs4Spec b, hab]
    ext x; simpa [Subgroup.mem_map, ψ.injective.eq_iff] using SetLike.ext_iff.mp hMap (ψ x)
  let s4 : Equiv.Perm (Fin 4) := Equiv.ofBijective s4Fun ⟨hs4Inj, Finite.injective_iff_surjective.mp hs4Inj⟩
  let s : S5 :=
    ⟨fun i => if hi : i.val < 4 then (s4 ⟨i.val, hi⟩).castSucc else 4,
     fun i => if hi : i.val < 4 then (s4⁻¹ ⟨i.val, hi⟩).castSucc else 4,
     fun i => by
       by_cases hi : i.val < 4
       · simp [hi]
       · have : i = 4 := Fin.ext (by have := i.isLt; omega); simp [this],
     fun i => by
       by_cases hi : i.val < 4
       · simp [hi]
       · have : i = 4 := Fin.ext (by have := i.isLt; omega); simp [this]⟩
  have hs4 : s 4 = 4 := by
    change (if hi : (4 : Fin 5).val < 4 then (s4 ⟨(4 : Fin 5).val, hi⟩).castSucc else 4) = 4
    simp only [show ¬ (4 : Fin 5).val < 4 by decide, ↓reduceDIte]
  refine ⟨s, hs4, fun g => Equiv.ext fun y => ?_⟩; obtain ⟨i, rfl⟩ := s.surjective y
  by_cases hi : i.val < 4
  · let a : Fin 4 := ⟨i.val, hi⟩
    let ga : Fin 4 := ⟨(g.1.1 a.castSucc).val, by
      have : g.1.1 a.castSucc ≠ 4 := fun h => (Fin.castSucc_lt_last a).ne (g.1.1.injective (h.trans g.2.symm))
      have := (g.1.1 a.castSucc).isLt; omega⟩
    let ψsa : Fin 4 := ⟨((ψ g).1.1 (s4 a).castSucc).val, by
      have : (ψ g).1.1 (s4 a).castSucc ≠ 4 := fun h => (Fin.castSucc_lt_last (s4 a)).ne ((ψ g).1.1.injective (h.trans (ψ g).2.symm))
      have := ((ψ g).1.1 (s4 a).castSucc).isLt; omega⟩
    have hConj : ∀ (u : pointStabA5 4) (c d : Fin 4), d.castSucc = u.1.1 c.castSucc →
        (P c).map (MulAut.conj u).toMonoidHom = P d := fun u c d hcd => by
      ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩; change u.1.1 (w.1.1 (u.1.1⁻¹ d.castSucc)) = d.castSucc; rw [hcd, perm_inv_apply_self, hw]
      · intro hx; exact ⟨u⁻¹ * x * u, by change u.1.1⁻¹ (x.1.1 (u.1.1 c.castSucc)) = c.castSucc; rw [← hcd, hx, hcd, perm_inv_apply_self], by group⟩
    have hEqP : P (s4 ga) = P ψsa := by
      change P (s4Fun ga) = P ψsa
      rw [← hs4Spec ga, ← hConj g a ga rfl, ← hConj (ψ g) (s4 a) ψsa rfl]
      change ((P a).map (MulAut.conj g).toMonoidHom).map ψ.toMonoidHom = (P (s4Fun a)).map (MulAut.conj (ψ g)).toMonoidHom
      rw [← hs4Spec a]
      ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨ψ w, ⟨w, hw, rfl⟩, by simp [map_mul, map_inv]⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨g * w * g⁻¹, ⟨w, hw, rfl⟩, by simp [map_mul, map_inv]⟩
    change (ψ g).1.1 (s i) = s (g.1.1 (s⁻¹ (s i)))
    have hsi : s i = (s4 a).castSucc := by
      change (if h : i.val < 4 then (s4 ⟨i.val, h⟩).castSucc else 4) = (s4 a).castSucc
      simp only [hi, ↓reduceDIte, a]
    rw [perm_inv_apply_self, hsi,
      show (ψ g).1.1 (s4 a).castSucc = ψsa.castSucc from rfl, ← hPinj hEqP]
    have hiEq : i = a.castSucc := Fin.ext rfl
    have hgi : g.1.1 i = ga.castSucc := by rw [hiEq]; rfl
    rw [hgi]; change (s4 ga).castSucc = if h : ga.castSucc.val < 4 then (s4 ⟨ga.castSucc.val, h⟩).castSucc else 4
    simp only [Fin.val_castSucc, ga.isLt, ↓reduceDIte, Fin.eta]
  · have hi4 : i = 4 := Fin.ext (by have := i.isLt; omega); subst hi4
    change (ψ g).1.1 (s 4) = s (g.1.1 (s⁻¹ (s 4)))
    rw [perm_inv_apply_self, hs4, g.2, (ψ g).2, hs4]

/-- The equal-parity holomorph pair subgroup `{(a, b) ∈ S₅ × S₅ | sign a = sign b}`. -/
def EvenPairS5 : Subgroup (S5 × S5) where
  carrier := { p | Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2 }
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb => by change Equiv.Perm.sign (a.1 * b.1) = Equiv.Perm.sign (a.2 * b.2); rw [map_mul, map_mul, ha, hb]
  inv_mem' := fun {a} ha => by change Equiv.Perm.sign a.1⁻¹ = Equiv.Perm.sign a.2⁻¹; rw [map_inv, map_inv, ha]

instance instMulActionEvenPairS5A5 : MulAction EvenPairS5 A5 where
  smul := fun k x => ⟨k.1.1 * x.1 * k.1.2⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp x.2, k.2]; simp⟩
  one_smul := fun _ => Subtype.ext (by change (1 : S5) * _ * (1 : S5)⁻¹ = _; simp)
  mul_smul := fun x y g => Subtype.ext (by change (x.1.1 * y.1.1) * g.1 * (x.1.2 * y.1.2)⁻¹ = x.1.1 * (y.1.1 * g.1 * y.1.2⁻¹) * x.1.2⁻¹; simp [mul_assoc])

/-- Affine action `(a, b) • x = a * x * b⁻¹` of any equal-parity subgroup `K ≤ S₅ × S₅` on `A₅`. -/
@[instance_reducible] def affineActionOfParity {K : Subgroup (S5 × S5)}
    (hPar : ∀ k ∈ K, Equiv.Perm.sign k.1 = Equiv.Perm.sign k.2) : MulAction K A5 where
  smul := fun k x => ⟨k.1.1 * x.1 * k.1.2⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp x.2, hPar k.1 k.2]; simp⟩
  one_smul := fun _ => Subtype.ext (by change (1 : S5) * _ * (1 : S5)⁻¹ = _; simp)
  mul_smul := fun x y g => Subtype.ext (by change (x.1.1 * y.1.1) * g.1 * (x.1.2 * y.1.2)⁻¹ = x.1.1 * (y.1.1 * g.1 * y.1.2⁻¹) * x.1.2⁻¹; simp [mul_assoc])

-- Direct algebraic `S₅` centralizer and conjugacy lemmas (zero `S₅` enumeration!).
private lemma s5_cent_rot5 (z : S5) (hz : z * finRotate 5 = finRotate 5 * z) :
    ∃ k : Fin 5, z = (finRotate 5) ^ k.val := by
  refine ⟨z 0, Equiv.ext fun i => ?_⟩
  have hPow : ∀ n : ℕ, z ((finRotate 5 ^ n) 0) = (finRotate 5 ^ n) (z 0) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      calc z ((finRotate 5 ^ (n + 1)) 0) = z (finRotate 5 ((finRotate 5 ^ n) 0)) := by rw [pow_succ', Equiv.Perm.mul_apply]
        _ = (z * finRotate 5) ((finRotate 5 ^ n) 0) := rfl
        _ = (finRotate 5 * z) ((finRotate 5 ^ n) 0) := by rw [hz]
        _ = finRotate 5 (z ((finRotate 5 ^ n) 0)) := rfl
        _ = finRotate 5 ((finRotate 5 ^ n) (z 0)) := by rw [ih]
        _ = (finRotate 5 ^ (n + 1)) (z 0) := by rw [pow_succ', Equiv.Perm.mul_apply]
  have hRot : ∀ (n m : Fin 5), ((finRotate 5) ^ n.val) m = ((finRotate 5) ^ m.val) n := by decide
  have hAt : ∀ n : Fin 5, (finRotate 5 ^ n.val) 0 = n := by decide
  calc z i = z ((finRotate 5 ^ i.val) 0) := by rw [hAt i]
    _ = (finRotate 5 ^ i.val) (z 0) := hPow i.val
    _ = (finRotate 5 ^ (z 0).val) i := hRot i (z 0)

private lemma s5_cent_A5 (z : S5)
    (h1 : z * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * z)
    (h2 : z * finRotate 5 = finRotate 5 * z) : z = 1 := by
  obtain ⟨k, rfl⟩ := s5_cent_rot5 z h2
  fin_cases k
  · rfl
  · exfalso; revert h1; decide
  · exfalso; revert h1; decide
  · exfalso; revert h1; decide
  · exfalso; revert h1; decide

private lemma s5_cent_A4 (z : S5) (hz4 : z 4 = 4)
    (h1 : z * (Equiv.swap 0 1 * Equiv.swap 1 2) = (Equiv.swap 0 1 * Equiv.swap 1 2) * z)
    (h2 : z * (Equiv.swap 1 2 * Equiv.swap 2 3) = (Equiv.swap 1 2 * Equiv.swap 2 3) * z) : z = 1 := by
  let c₁ : S5 := Equiv.swap 0 1 * Equiv.swap 1 2
  let c₂ : S5 := Equiv.swap 1 2 * Equiv.swap 2 3
  have hc1z : ∀ i : Fin 5, z (c₁ i) = c₁ (z i) := fun i => Equiv.Perm.congr_fun h1 i
  have hc2z : ∀ i : Fin 5, z (c₂ i) = c₂ (z i) := fun i => Equiv.Perm.congr_fun h2 i
  have hz3 : z 3 = 3 := by
    have hFix := hc1z 3; rw [show c₁ 3 = 3 by decide] at hFix
    have hne4 : z 3 ≠ 4 := fun h => by have := z.injective (h.trans hz4.symm); revert this; decide
    have hCases : ∀ x : Fin 5, c₁ x = x → x = 3 ∨ x = 4 := by decide
    exact (hCases (z 3) hFix.symm).resolve_right hne4
  have hz0 : z 0 = 0 := by
    have hFix := hc2z 0; rw [show c₂ 0 = 0 by decide] at hFix
    have hne4 : z 0 ≠ 4 := fun h => by have := z.injective (h.trans hz4.symm); revert this; decide
    have hCases : ∀ x : Fin 5, c₂ x = x → x = 0 ∨ x = 4 := by decide
    exact (hCases (z 0) hFix.symm).resolve_right hne4
  have hz1 : z 1 = 1 := by have h := hc1z 0; rw [show c₁ 0 = 1 by decide, hz0, show c₁ 0 = 1 by decide] at h; exact h
  have hz2 : z 2 = 2 := by have h := hc1z 1; rw [show c₁ 1 = 2 by decide, hz1, show c₁ 1 = 2 by decide] at h; exact h
  refine Equiv.ext fun i => ?_; fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2
  · exact hz3
  · exact hz4

private lemma s5_cent_V4_even (z : S5)
    (h1 : z * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * z)
    (h2 : z * (Equiv.swap 0 2 * Equiv.swap 1 3) = (Equiv.swap 0 2 * Equiv.swap 1 3) * z) :
    Equiv.Perm.sign z = 1 := by
  let v₁ : S5 := Equiv.swap 0 1 * Equiv.swap 2 3
  let v₂ : S5 := Equiv.swap 0 2 * Equiv.swap 1 3
  have hv1z : ∀ i : Fin 5, z (v₁ i) = v₁ (z i) := fun i => Equiv.Perm.congr_fun h1 i
  have hv2z : ∀ i : Fin 5, z (v₂ i) = v₂ (z i) := fun i => Equiv.Perm.congr_fun h2 i
  have hz4 : z 4 = 4 := by
    have hFix := hv1z 4; rw [show v₁ 4 = 4 by decide] at hFix
    have hUniq : ∀ x : Fin 5, v₁ x = x → x = 4 := by decide
    exact hUniq (z 4) hFix.symm
  have hz0_ne4 : z 0 ≠ 4 := fun h => by have := z.injective (h.trans hz4.symm); revert this; decide
  have hE1 : z 1 = v₁ (z 0) := by have h := hv1z 0; rwa [show v₁ 0 = 1 by decide] at h
  have hE2 : z 2 = v₂ (z 0) := by have h := hv2z 0; rwa [show v₂ 0 = 2 by decide] at h
  have hE3 : z 3 = v₁ (v₂ (z 0)) := by have h := hv1z 2; rw [show v₁ 2 = 3 by decide, hE2] at h; exact h
  have hCases0 : z 0 = 0 ∨ z 0 = 1 ∨ z 0 = 2 ∨ z 0 = 3 := by
    have hC : ∀ y : Fin 5, y ≠ 4 → y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
    exact hC (z 0) hz0_ne4
  have hDet : z = 1 ∨ z = v₁ ∨ z = v₂ ∨ z = v₁ * v₂ := by
    rcases hCases0 with h0 | h0 | h0 | h0
    · left; refine Equiv.ext fun i => ?_; fin_cases i
      · change z 0 = _; rw [h0]; decide
      · change z 1 = _; rw [hE1, h0]; decide
      · change z 2 = _; rw [hE2, h0]; decide
      · change z 3 = _; rw [hE3, h0]; decide
      · change z 4 = _; rw [hz4]; decide
    · right; left; refine Equiv.ext fun i => ?_; fin_cases i
      · change z 0 = _; rw [h0]; decide
      · change z 1 = _; rw [hE1, h0]; decide
      · change z 2 = _; rw [hE2, h0]; decide
      · change z 3 = _; rw [hE3, h0]; decide
      · change z 4 = _; rw [hz4]; decide
    · right; right; left; refine Equiv.ext fun i => ?_; fin_cases i
      · change z 0 = _; rw [h0]; decide
      · change z 1 = _; rw [hE1, h0]; decide
      · change z 2 = _; rw [hE2, h0]; decide
      · change z 3 = _; rw [hE3, h0]; decide
      · change z 4 = _; rw [hz4]; decide
    · right; right; right; refine Equiv.ext fun i => ?_; fin_cases i
      · change z 0 = _; rw [h0]; decide
      · change z 1 = _; rw [hE1, h0]; decide
      · change z 2 = _; rw [hE2, h0]; decide
      · change z 3 = _; rw [hE3, h0]; decide
      · change z 4 = _; rw [hz4]; decide
  rcases hDet with rfl | rfl | rfl | rfl <;> decide

private lemma s5_cent_c0_even (z : S5)
    (h1 : z * (Equiv.swap 0 1 * Equiv.swap 1 2) = (Equiv.swap 0 1 * Equiv.swap 1 2) * z)
    (hSgn : Equiv.Perm.sign z = 1) :
    ∃ k : Fin 3, z = (Equiv.swap 0 1 * Equiv.swap 1 2) ^ k.val := by
  let c₀ : S5 := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcz : ∀ i : Fin 5, z (c₀ i) = c₀ (z i) := fun i => Equiv.Perm.congr_fun h1 i
  have hFixSet : ∀ x : Fin 5, c₀ x = x ↔ x = 3 ∨ x = 4 := by decide
  have hz3 : z 3 = 3 ∨ z 3 = 4 := (hFixSet (z 3)).mp (by have h := hcz 3; rw [show c₀ 3 = 3 by decide] at h; exact h.symm)
  have hz4 : z 4 = 3 ∨ z 4 = 4 := (hFixSet (z 4)).mp (by have h := hcz 4; rw [show c₀ 4 = 4 by decide] at h; exact h.symm)
  have hz0 : z 0 = 0 ∨ z 0 = 1 ∨ z 0 = 2 := by
    have hNot : c₀ (z 0) ≠ z 0 := fun hF => by
      have h := hcz 0; rw [hF] at h; have := z.injective h; revert this; decide
    have hCases : ∀ x : Fin 5, c₀ x ≠ x → x = 0 ∨ x = 1 ∨ x = 2 := by decide
    exact hCases (z 0) hNot
  have hE1 : z 1 = c₀ (z 0) := by have h := hcz 0; rwa [show c₀ 0 = 1 by decide] at h
  have hE2 : z 2 = c₀ (c₀ (z 0)) := by have h := hcz 1; rw [show c₀ 1 = 2 by decide, hE1] at h; exact h
  have h34 : z 3 ≠ z 4 := fun h => by have := z.injective h; revert this; decide
  have hPair : (z 3 = 3 ∧ z 4 = 4) ∨ (z 3 = 4 ∧ z 4 = 3) := by
    rcases hz3 with h3 | h3 <;> rcases hz4 with h4 | h4
    · exact absurd (h3.trans h4.symm) h34
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4⟩
    · exact absurd (h3.trans h4.symm) h34
  rcases hPair with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rcases hz0 with h0 | h0 | h0
    · refine ⟨0, Equiv.ext fun i => ?_⟩; fin_cases i
      · change z 0 = _; rw [h0]; decide
      · change z 1 = _; rw [hE1, h0]; decide
      · change z 2 = _; rw [hE2, h0]; decide
      · change z 3 = _; rw [h3]; decide
      · change z 4 = _; rw [h4]; decide
    · refine ⟨1, Equiv.ext fun i => ?_⟩; fin_cases i
      · change z 0 = _; rw [h0]; decide
      · change z 1 = _; rw [hE1, h0]; decide
      · change z 2 = _; rw [hE2, h0]; decide
      · change z 3 = _; rw [h3]; decide
      · change z 4 = _; rw [h4]; decide
    · refine ⟨2, Equiv.ext fun i => ?_⟩; fin_cases i
      · change z 0 = _; rw [h0]; decide
      · change z 1 = _; rw [hE1, h0]; decide
      · change z 2 = _; rw [hE2, h0]; decide
      · change z 3 = _; rw [h3]; decide
      · change z 4 = _; rw [h4]; decide
  · exfalso
    have hOdd : ∃ k : Fin 3, z = c₀ ^ k.val * Equiv.swap 3 4 := by
      rcases hz0 with h0 | h0 | h0
      · refine ⟨0, Equiv.ext fun i => ?_⟩; fin_cases i
        · change z 0 = _; rw [h0]; decide
        · change z 1 = _; rw [hE1, h0]; decide
        · change z 2 = _; rw [hE2, h0]; decide
        · change z 3 = _; rw [h3]; decide
        · change z 4 = _; rw [h4]; decide
      · refine ⟨1, Equiv.ext fun i => ?_⟩; fin_cases i
        · change z 0 = _; rw [h0]; decide
        · change z 1 = _; rw [hE1, h0]; decide
        · change z 2 = _; rw [hE2, h0]; decide
        · change z 3 = _; rw [h3]; decide
        · change z 4 = _; rw [h4]; decide
      · refine ⟨2, Equiv.ext fun i => ?_⟩; fin_cases i
        · change z 0 = _; rw [h0]; decide
        · change z 1 = _; rw [hE1, h0]; decide
        · change z 2 = _; rw [hE2, h0]; decide
        · change z 3 = _; rw [h3]; decide
        · change z 4 = _; rw [h4]; decide
    rcases hOdd with ⟨k, rfl⟩; fin_cases k <;> (revert hSgn; decide)

private lemma order5_conj_finRotate5 {g : S5} (hg : orderOf g = 5) : ∃ u : S5, u * g * u⁻¹ = finRotate 5 := by
  have hg5 : g ^ 5 = 1 := by simpa [hg] using pow_orderOf_eq_one g
  have hne : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; norm_num at hg
  have hExA : ∃ a : Fin 5, g a ≠ a := by
    by_contra hAll; push Not at hAll; exact hne (Equiv.ext hAll)
  rcases hExA with ⟨a, ha⟩
  have hInj : Function.Injective (fun k : Fin 5 => (g ^ k.val) a) := by
    have hlt : ∀ i j : Fin 5, j.val < i.val → (g ^ i.val) a ≠ (g ^ j.val) a := fun i j hji hEq => by
      have hFix : (g ^ (i.val - j.val)) a = a := by
        apply (g ^ j.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hji), hEq]
      have hPowFix : ∀ m : ℕ, ((g ^ (i.val - j.val)) ^ m) a = a := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hFix]
      have hdLt : i.val - j.val < 5 := by have := i.isLt; omega
      have hdPos : 0 < i.val - j.val := by omega
      have hga : g a = a := by
        interval_cases hD : i.val - j.val
        · simpa using hPowFix 1
        · have h3 := hPowFix 3; rw [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_add, hg5, one_mul, pow_one] at h3; exact h3
        · have h2 := hPowFix 2; rw [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_add, hg5, one_mul, pow_one] at h2; exact h2
        · have h4 := hPowFix 4; rw [← pow_mul, show 4 * 4 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, hg5, one_pow, one_mul, pow_one] at h4; exact h4
      exact ha hga
    intro i j hEq
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hEq.symm (hlt j i h)
    · exact Fin.ext h
    · exact absurd hEq (hlt i j h)
  let e : S5 := Equiv.ofBijective (fun k : Fin 5 => (g ^ k.val) a) ⟨hInj, Finite.injective_iff_surjective.mp hInj⟩
  refine ⟨e⁻¹, Equiv.ext fun k => ?_⟩
  change e.symm (g (e k)) = finRotate 5 k; rw [Equiv.symm_apply_eq]
  change g ((g ^ k.val) a) = (g ^ (finRotate 5 k).val) a; rw [← Equiv.Perm.mul_apply, ← pow_succ']
  fin_cases k
  · change (g ^ 1) a = (g ^ (finRotate 5 0).val) a; rw [show (finRotate 5 0).val = 1 by decide]
  · change (g ^ 2) a = (g ^ (finRotate 5 1).val) a; rw [show (finRotate 5 1).val = 2 by decide]
  · change (g ^ 3) a = (g ^ (finRotate 5 2).val) a; rw [show (finRotate 5 2).val = 3 by decide]
  · change (g ^ 4) a = (g ^ (finRotate 5 3).val) a; rw [show (finRotate 5 3).val = 4 by decide]
  · change (g ^ 5) a = (g ^ (finRotate 5 4).val) a; rw [show (finRotate 5 4).val = 0 by decide, hg5]; rfl

private lemma order3_conj_c0 {c : S5} (hc : orderOf c = 3) : ∃ u : S5, u * c * u⁻¹ = Equiv.swap 0 1 * Equiv.swap 1 2 := by
  have hc3 : c ^ 3 = 1 := by simpa [hc] using pow_orderOf_eq_one c
  have hne : c ≠ 1 := fun h => by rw [h, orderOf_one] at hc; norm_num at hc
  have hExA : ∃ a : Fin 5, c a ≠ a := by
    by_contra hAll; push Not at hAll; exact hne (Equiv.ext hAll)
  rcases hExA with ⟨a, ha⟩
  have hc3a : c ((c ^ 2) a) = a := by
    change (c * c ^ 2) a = a; rw [← pow_succ', hc3]; rfl
  have hne1 : c a ≠ a := ha
  have hne2 : (c ^ 2) a ≠ a := fun h => by rw [h] at hc3a; exact ha hc3a
  have hne12 : (c ^ 2) a ≠ c a := fun h => ha (c.injective (by simpa [pow_two] using h))
  let T : Finset (Fin 5) := {a, c a, (c ^ 2) a}
  have hTc : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne12.symm]
    · simp [hne1.symm, hne2.symm]
  have hCc : Tᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hTc]
  obtain ⟨d, e, hde, hTC⟩ := Finset.card_eq_two.mp hCc
  have hTinv : ∀ x ∈ T, c x ∈ T := fun x hx => by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by simp [pow_two]))
    · exact Or.inl hc3a
  have hCinv : ∀ x ∈ Tᶜ, c x ∈ Tᶜ := fun x hx => by
    rw [Finset.mem_compl] at hx ⊢; intro hcx
    have hPrev : ∀ y ∈ T, c⁻¹ y ∈ T := fun y hy => by
      have h1 : c⁻¹ = c ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hc3])
      rw [h1]; exact hTinv _ (hTinv _ hy)
    have := hPrev (c x) hcx
    rw [perm_inv_apply_self] at this
    exact hx this
  have hdIn : c d = d ∨ c d = e := by
    have := hCinv d (by rw [hTC]; simp); rw [hTC] at this; simpa using this
  have heIn : c e = d ∨ c e = e := by
    have := hCinv e (by rw [hTC]; simp); rw [hTC] at this; simpa using this
  have hdFix : c d = d := hdIn.resolve_right fun hde' => by
    have hed : c e = d := heIn.resolve_right fun hee => hde (c.injective (hde'.trans hee.symm))
    have hc2d : (c ^ 2) d = d := by change c (c d) = d; rw [hde', hed]
    have hc3d : c ((c ^ 2) d) = d := by change (c * c ^ 2) d = d; rw [← pow_succ', hc3]; rfl
    rw [hc2d, hde'] at hc3d; exact hde hc3d.symm
  have heFix : c e = e := heIn.resolve_left fun hed => hde (c.injective (hdFix.trans hed.symm))
  have hNotT : d ∉ T ∧ e ∉ T := ⟨Finset.mem_compl.mp (by rw [hTC]; simp), Finset.mem_compl.mp (by rw [hTC]; simp)⟩
  have hInj : Function.Injective (![a, c a, (c ^ 2) a, d, e] : Fin 5 → Fin 5) := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hNotT
    intro i j hEq
    fin_cases i <;> fin_cases j <;> simp at hEq ⊢ <;>
      first | exact absurd hEq hne1 | exact absurd hEq.symm hne1 | exact absurd hEq hne2 | exact absurd hEq.symm hne2 |
        exact absurd hEq hne12 | exact absurd hEq.symm hne12 | exact absurd hEq hde | exact absurd hEq.symm hde |
        exact absurd hEq hNotT.1.1 | exact absurd hEq.symm hNotT.1.1 | exact absurd hEq hNotT.1.2.1 | exact absurd hEq.symm hNotT.1.2.1 |
        exact absurd hEq hNotT.1.2.2 | exact absurd hEq.symm hNotT.1.2.2 |
        exact absurd hEq hNotT.2.1 | exact absurd hEq.symm hNotT.2.1 | exact absurd hEq hNotT.2.2.1 | exact absurd hEq.symm hNotT.2.2.1 |
        exact absurd hEq hNotT.2.2.2 | exact absurd hEq.symm hNotT.2.2.2
  let u : S5 := Equiv.ofBijective (![a, c a, (c ^ 2) a, d, e]) ⟨hInj, Finite.injective_iff_surjective.mp hInj⟩
  refine ⟨u⁻¹, Equiv.ext fun i => ?_⟩
  change u.symm (c (u i)) = (Equiv.swap 0 1 * Equiv.swap 1 2 : S5) i; rw [Equiv.symm_apply_eq]
  fin_cases i
  · rfl
  · change c (c a) = (c ^ 2) a; simp [pow_two]
  · exact hc3a
  · exact hdFix
  · exact heFix

private lemma h_card_cases_S5 {n m : ℕ} (hnD : n ∣ 120) (hmLe : m ≤ 12) (hRel : n = m ∨ n = 2 * m)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (h3 : n ≠ 3) (h4 : n ≠ 4) (h5 : n ≠ 5) (h8 : n ≠ 8) (hPos : 0 < n) :
    m = 12 ∨ (n = 10 ∨ n = 20) ∨ (n = 6 ∨ (n = 12 ∧ m = 6)) := by
  rcases hRel with hEq | hEq
  · subst n; interval_cases m <;> simp_all
  · subst n; interval_cases m <;> simp_all

private lemma prime_dvd_60_mem {p : ℕ} (hpP : p.Prime) (hp60 : p ∣ 60) :
    p ∈ ({2, 3, 5} : Finset ℕ) := by
  have hpLe := Nat.le_of_dvd (by norm_num) hp60
  interval_cases p <;> first | decide | (exfalso; revert hpP; decide) | (exfalso; revert hp60; decide)

private lemma nat_factorization_10_5 : (10 : ℕ).factorization 5 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_five, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)]

private lemma nat_factorization_20_5 : (20 : ℕ).factorization 5 = 1 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_five, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)]

private lemma nat_factorization_6_3 : (6 : ℕ).factorization 3 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]

private def τ₀_S5 : S5 := ⟨![0, 2, 4, 1, 3], ![0, 3, 1, 4, 2], by decide, by decide⟩

private lemma f20_pair_inj {i₁ i₂ : Fin 5} {j₁ j₂ : Fin 4}
    (h : (finRotate 5) ^ i₁.val * τ₀_S5 ^ j₁.val = (finRotate 5) ^ i₂.val * τ₀_S5 ^ j₂.val) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h0 : ∀ j : Fin 4, (τ₀_S5 ^ j.val) 0 = 0 := by decide
  have hr0 : ∀ i : Fin 5, ((finRotate 5) ^ i.val) 0 = i := by decide
  have hi : i₁ = i₂ := by
    have hAt0 := congrArg (fun σ : S5 => σ 0) h
    simp only [Equiv.Perm.mul_apply, h0, hr0] at hAt0
    exact hAt0
  subst hi
  have hj' : τ₀_S5 ^ j₁.val = τ₀_S5 ^ j₂.val := mul_left_cancel h
  have hτInj : ∀ a b : Fin 4, τ₀_S5 ^ a.val = τ₀_S5 ^ b.val → a = b := by decide
  exact ⟨rfl, hτInj j₁ j₂ hj'⟩

private lemma n12_triple_inj {i₁ i₂ : Fin 3} {j₁ j₂ k₁ k₂ : Fin 2}
    (h : (Equiv.swap 0 1 * Equiv.swap 1 2 : S5) ^ i₁.val * (Equiv.swap (3 : Fin 5) 4) ^ j₁.val * (Equiv.swap (0 : Fin 5) 1) ^ k₁.val =
         (Equiv.swap 0 1 * Equiv.swap 1 2 : S5) ^ i₂.val * (Equiv.swap (3 : Fin 5) 4) ^ j₂.val * (Equiv.swap (0 : Fin 5) 1) ^ k₂.val) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have hAt3 : ∀ (i : Fin 3) (j k : Fin 2),
      ((Equiv.swap 0 1 * Equiv.swap 1 2 : S5) ^ i.val * (Equiv.swap (3 : Fin 5) 4) ^ j.val * (Equiv.swap (0 : Fin 5) 1) ^ k.val) 3 =
        if j = 0 then 3 else 4 := by decide
  have hj : j₁ = j₂ := by
    have h3 := congrArg (fun σ : S5 => σ 3) h
    rw [hAt3 i₁ j₁ k₁, hAt3 i₂ j₂ k₂] at h3
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (exfalso; revert h3; decide)
  subst hj
  have hComm : ∀ (i : Fin 3) (j : Fin 2),
      (Equiv.swap 0 1 * Equiv.swap 1 2 : S5) ^ i.val * (Equiv.swap (3 : Fin 5) 4) ^ j.val =
        (Equiv.swap (3 : Fin 5) 4) ^ j.val * (Equiv.swap 0 1 * Equiv.swap 1 2 : S5) ^ i.val := by decide
  rw [hComm i₁ j₁, hComm i₂ j₁, mul_assoc, mul_assoc] at h
  have hik' := mul_left_cancel h
  have h6Inj : ∀ (a₁ a₂ : Fin 3) (b₁ b₂ : Fin 2),
      (Equiv.swap 0 1 * Equiv.swap 1 2 : S5) ^ a₁.val * (Equiv.swap (0 : Fin 5) 1) ^ b₁.val =
      (Equiv.swap 0 1 * Equiv.swap 1 2 : S5) ^ a₂.val * (Equiv.swap (0 : Fin 5) 1) ^ b₂.val →
      a₁ = a₂ ∧ b₁ = b₂ := by decide
  obtain ⟨hi, hk⟩ := h6Inj i₁ i₂ k₁ k₂ hik'
  exact ⟨hi, rfl, hk⟩

private def subA5 (H : Subgroup S5) : Subgroup A5 :=
  ⟨⟨⟨{ g | g.1 ∈ H }, H.mul_mem⟩, H.one_mem⟩, H.inv_mem⟩

open scoped Classical in
private lemma hol_case_10_20 (H : Subgroup S5) (φ : H →* S5)
    (hSylowFix : ∀ (p : ℕ) [Fact p.Prime], p ∈ ({2, 3, 5} : Finset ℕ) →
      ∀ (P : Subgroup H), IsPGroup p P → ∃ x : A5, ∀ a ∈ P, φ a = x.1⁻¹ * a.1 * x.1)
    (hContra : ∀ x : A5, (∀ a : H, φ a = x.1⁻¹ * a.1 * x.1) → False)
    (h1020 : Fintype.card H = 10 ∨ Fintype.card H = 20) : False := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨g, hgO⟩ := exists_prime_orderOf_dvd_card 5 (by rcases h1020 with h | h <;> (rw [h]; norm_num))
  have hgOS : orderOf g.1 = 5 := (orderOf_injective H.subtype Subtype.coe_injective g).trans hgO
  let P : Subgroup H := Subgroup.zpowers g; have hPc : Nat.card P = 5 := by rw [Nat.card_zpowers, hgO]
  have hPn : P.Normal := by
    obtain ⟨Q, hPQ⟩ := (IsPGroup.of_card (n := 1) (by rw [hPc, pow_one])).exists_le_sylow
    have hQc : Nat.card Q.toSubgroup = 5 := by
      rw [Q.card_eq_multiplicity, Nat.card_eq_fintype_card]
      rcases h1020 with h | h
      · rw [h, nat_factorization_10_5, pow_one]
      · rw [h, nat_factorization_20_5, pow_one]
    have hN1 : (Subgroup.normalizer (Q : Set H)).index = 1 := by
      have hM := card_sylow_modEq_one 5 H
      rw [Q.card_eq_index_normalizer] at hM
      have hD : (Subgroup.normalizer (Q : Set H)).index ∣ 4 := by
        have h1 : (Subgroup.normalizer (Q : Set H)).index ∣ Q.toSubgroup.index := by
          rw [← Q.card_eq_index_normalizer]; exact Q.card_dvd_index
        have h2 := Q.toSubgroup.index_mul_card; rw [hQc, Nat.card_eq_fintype_card] at h2
        rcases h1020 with h | h
        · rw [h] at h2; have hQ2 : Q.toSubgroup.index = 2 := by omega
          rw [hQ2] at h1; exact dvd_trans h1 (by norm_num)
        · rw [h] at h2; have hQ4 : Q.toSubgroup.index = 4 := by omega
          rwa [hQ4] at h1
      have hLe4 := Nat.le_of_dvd (by norm_num) hD
      have hPos := Nat.pos_of_dvd_of_pos hD (by norm_num)
      interval_cases hI : (Subgroup.normalizer (Q : Set H)).index
      · rfl
      · norm_num [Nat.ModEq] at hM
      · norm_num [Nat.ModEq] at hM
      · norm_num [Nat.ModEq] at hM
    rw [Subgroup.eq_of_le_of_card_ge hPQ (by rw [hPc, hQc])]
    exact ⟨fun n hn a => (Subgroup.mem_normalizer_iff.mp (Subgroup.index_eq_one.mp hN1 ▸ Subgroup.mem_top a) n).mp hn⟩
  obtain ⟨x₀, hx₀⟩ := hSylowFix 5 (by decide) P (IsPGroup.of_card (n := 1) (by rw [hPc, pow_one]))
  obtain ⟨u, hu⟩ := order5_conj_finRotate5 hgOS
  have hInF20 : ∀ a : H, ∃ r : Fin 4, (u * a.1 * u⁻¹) * finRotate 5 * (u * a.1 * u⁻¹)⁻¹ = (finRotate 5) ^ (r.val + 1) := fun a => by
    rcases Subgroup.mem_zpowers_iff.mp (hPn.conj_mem g (Subgroup.mem_zpowers g) a) with ⟨k, hk⟩
    have h5 : g ^ 5 = 1 := by simpa [hgO] using pow_orderOf_eq_one g
    have hMod : g ^ k = g ^ (k % 5).toNat := by
      have hDiv : (5 : ℤ) * (k / 5) + k % 5 = k := Int.mul_ediv_add_emod k 5
      have hNN : 0 ≤ k % 5 := Int.emod_nonneg k (by norm_num)
      calc g ^ k = g ^ ((5 : ℤ) * (k / 5) + k % 5) := by rw [hDiv]
        _ = (g ^ (5 : ℤ)) ^ (k / 5) * g ^ (k % 5) := by rw [zpow_add, zpow_mul]
        _ = (g ^ (5 : ℕ)) ^ (k / 5) * g ^ (k % 5) := rfl
        _ = g ^ (k % 5) := by rw [h5, one_zpow, one_mul]
        _ = g ^ ((k % 5).toNat : ℤ) := by rw [Int.toNat_of_nonneg hNN]
        _ = g ^ (k % 5).toNat := zpow_natCast g _
    have hLt5 : (k % 5).toNat < 5 := by
      have h1 : k % 5 < 5 := Int.emod_lt_of_pos k (by norm_num)
      have h2 : 0 ≤ k % 5 := Int.emod_nonneg k (by norm_num)
      omega
    have hPos : 0 < (k % 5).toNat := by
      by_contra h0; have h1 : a * g * a⁻¹ = 1 := by rw [← hk, hMod, show (k % 5).toNat = 0 by omega]; simp
      have hg1 : g = 1 := by simpa [mul_assoc] using congrArg (fun z => a⁻¹ * z * a) h1
      rw [hg1, orderOf_one] at hgO; norm_num at hgO
    refine ⟨⟨(k % 5).toNat - 1, by omega⟩, ?_⟩
    calc (u * a.1 * u⁻¹) * finRotate 5 * (u * a.1 * u⁻¹)⁻¹ = u * (a * g * a⁻¹).1 * u⁻¹ := by rw [← hu]; simp; group
      _ = u * (g.1 ^ (k % 5).toNat) * u⁻¹ := by rw [← hk, hMod]; rfl
      _ = (finRotate 5) ^ ((k % 5).toNat - 1 + 1) := by rw [← hu, conj_pow, Nat.sub_add_cancel hPos]
  let τ₀ : S5 := τ₀_S5
  have hExGen : ∃ (b : H) (r : ℕ), (r = 2 ∨ r = 4) ∧ (u * b.1 * u⁻¹) * finRotate 5 * (u * b.1 * u⁻¹)⁻¹ = (finRotate 5) ^ r ∧
      Subgroup.closure ({g, b} : Set H) = ⊤ := by
    rcases h1020 with h10 | h20
    · have hAll14 : ∀ a : H, (u * a.1 * u⁻¹) * finRotate 5 * (u * a.1 * u⁻¹)⁻¹ = finRotate 5 ∨
          (u * a.1 * u⁻¹) * finRotate 5 * (u * a.1 * u⁻¹)⁻¹ = (finRotate 5) ^ 4 := fun a => by
        obtain ⟨r, hr⟩ := hInF20 a
        have hOrd2 : (a : H ⧸ P) ^ 2 = 1 := by
          have hIdx : P.index = 2 := by have h := P.index_mul_card; rw [hPc, Nat.card_eq_fintype_card, h10] at h; omega
          have hd := orderOf_dvd_card (x := (a : H ⧸ P)); rw [← Nat.card_eq_fintype_card, show Nat.card (H ⧸ P) = 2 from hIdx] at hd
          rcases hd with ⟨k, hk⟩; rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
        have ha2P : a ^ 2 ∈ P := (QuotientGroup.eq_one_iff (a ^ 2)).mp (by simpa using hOrd2)
        have ha2C : (u * (a ^ 2).1 * u⁻¹) * finRotate 5 * (u * (a ^ 2).1 * u⁻¹)⁻¹ = finRotate 5 := by
          rcases Subgroup.mem_zpowers_iff.mp ha2P with ⟨k, hk⟩
          have hE : (a ^ 2) * g * (a ^ 2)⁻¹ = g := by rw [← hk]; group
          calc (u * (a ^ 2).1 * u⁻¹) * finRotate 5 * (u * (a ^ 2).1 * u⁻¹)⁻¹ = u * ((a ^ 2) * g * (a ^ 2)⁻¹).1 * u⁻¹ := by rw [← hu]; simp; group
            _ = finRotate 5 := by rw [hE, hu]
        have hSq : (finRotate 5) ^ ((r.val + 1) * (r.val + 1)) = finRotate 5 := by
          calc (finRotate 5) ^ ((r.val + 1) * (r.val + 1)) = ((finRotate 5) ^ (r.val + 1)) ^ (r.val + 1) := pow_mul _ _ _
            _ = ((u * a.1 * u⁻¹) * finRotate 5 * (u * a.1 * u⁻¹)⁻¹) ^ (r.val + 1) := by rw [hr]
            _ = (u * a.1 * u⁻¹) * ((finRotate 5) ^ (r.val + 1)) * (u * a.1 * u⁻¹)⁻¹ := conj_pow _ _ _
            _ = (u * a.1 * u⁻¹) * ((u * a.1 * u⁻¹) * finRotate 5 * (u * a.1 * u⁻¹)⁻¹) * (u * a.1 * u⁻¹)⁻¹ := by rw [← hr]
            _ = (u * (a ^ 2).1 * u⁻¹) * finRotate 5 * (u * (a ^ 2).1 * u⁻¹)⁻¹ := by simp [pow_two]; group
            _ = finRotate 5 := ha2C
        fin_cases r
        · left; simpa using hr
        · exfalso; revert hSq; decide
        · exfalso; revert hSq; decide
        · right; exact hr
      obtain ⟨b, hbP⟩ : ∃ b : H, b ∉ P := by
        by_contra hA; push Not at hA
        have hPTop : P = ⊤ := eq_top_iff.mpr fun x _ => hA x
        rw [hPTop, Subgroup.card_top, Nat.card_eq_fintype_card, h10] at hPc; norm_num at hPc
      have hb4 : (u * b.1 * u⁻¹) * finRotate 5 * (u * b.1 * u⁻¹)⁻¹ = (finRotate 5) ^ 4 := (hAll14 b).resolve_left fun h1 => by
        obtain ⟨k, hk⟩ := s5_cent_rot5 (u * b.1 * u⁻¹) (by calc (u * b.1 * u⁻¹) * finRotate 5 = ((u * b.1 * u⁻¹) * finRotate 5 * (u * b.1 * u⁻¹)⁻¹) * (u * b.1 * u⁻¹) := by group
          _ = finRotate 5 * (u * b.1 * u⁻¹) := by rw [h1])
        have hbEq : b = g ^ k.val := Subtype.ext (by simpa [mul_assoc] using congrArg (fun z => u⁻¹ * z * u) (by rw [hk, ← hu, conj_pow] : u * b.1 * u⁻¹ = u * (g.1 ^ k.val) * u⁻¹))
        exact hbP (hbEq ▸ Subgroup.pow_mem P (Subgroup.mem_zpowers g) k.val)
      refine ⟨b, 4, Or.inr rfl, hb4, ?_⟩
      let G2 := Subgroup.closure ({g, b} : Set H)
      have hGt5 : 5 < Nat.card G2 := by
        have hPle : P ≤ G2 := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
        have hLt : (Finset.univ.filter (· ∈ P)).card < (Finset.univ.filter (· ∈ G2)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPle (Finset.mem_filter.mp hx).2⟩,
            fun hEq => hbP (Finset.mem_filter.mp (hEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, Subgroup.subset_closure (by simp)⟩)).2⟩)
        have hCP : (Finset.univ.filter (· ∈ P)).card = Nat.card P := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hCG : (Finset.univ.filter (· ∈ G2)).card = Nat.card G2 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        omega
      have hD : Nat.card G2 ∣ 10 := by rw [← h10, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card G2
      have hE10 : Nat.card G2 = 10 := by
        rcases hD with ⟨k, hk⟩
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk; exact hk.symm
      exact Subgroup.eq_top_of_card_eq G2 (by rw [hE10, Nat.card_eq_fintype_card, h10])
    · let F20Set : Finset S5 := (Finset.univ : Finset (Fin 5 × Fin 4)).image (fun p => (finRotate 5) ^ p.1.val * τ₀ ^ p.2.val)
      have hSubEq : (Finset.univ : Finset H).image (fun a => u * a.1 * u⁻¹) = F20Set := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
          obtain ⟨r, hr⟩ := hInF20 a
          have hExJ : ∃ j : Fin 4, (τ₀ ^ j.val) * finRotate 5 * (τ₀ ^ j.val)⁻¹ = (finRotate 5) ^ (r.val + 1) := by
            fin_cases r
            · exact ⟨0, by decide⟩
            · exact ⟨1, by decide⟩
            · exact ⟨3, by decide⟩
            · exact ⟨2, by decide⟩
          rcases hExJ with ⟨j, hj⟩
          have hCommR : ((u * a.1 * u⁻¹) * (τ₀ ^ j.val)⁻¹) * (finRotate 5) ^ (r.val + 1) =
              (finRotate 5) ^ (r.val + 1) * ((u * a.1 * u⁻¹) * (τ₀ ^ j.val)⁻¹) := by
            calc ((u * a.1 * u⁻¹) * (τ₀ ^ j.val)⁻¹) * (finRotate 5) ^ (r.val + 1)
                = ((u * a.1 * u⁻¹) * (τ₀ ^ j.val)⁻¹) * ((τ₀ ^ j.val) * finRotate 5 * (τ₀ ^ j.val)⁻¹) := by rw [← hj]
              _ = ((u * a.1 * u⁻¹) * finRotate 5 * (u * a.1 * u⁻¹)⁻¹) * ((u * a.1 * u⁻¹) * (τ₀ ^ j.val)⁻¹) := by group
              _ = (finRotate 5) ^ (r.val + 1) * ((u * a.1 * u⁻¹) * (τ₀ ^ j.val)⁻¹) := by rw [hr]
          obtain ⟨i, hi⟩ := s5_cent_rot5 ((u * a.1 * u⁻¹) * (τ₀ ^ j.val)⁻¹) (by
            fin_cases r
            · simpa using hCommR
            · rw [show finRotate 5 = ((finRotate 5) ^ 2) ^ 3 by decide]; exact Commute.pow_right hCommR 3
            · rw [show finRotate 5 = ((finRotate 5) ^ 3) ^ 2 by decide]; exact Commute.pow_right hCommR 2
            · rw [show finRotate 5 = ((finRotate 5) ^ 4) ^ 4 by decide]; exact Commute.pow_right hCommR 4)
          exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by rw [← hi]; group⟩
        · rw [Finset.card_image_of_injective _ (fun a b hEq => Subtype.ext (by simpa [mul_assoc] using congrArg (fun z => u⁻¹ * z * u) hEq)),
            Finset.card_univ, h20]
          exact le_trans Finset.card_image_le (by simp)
      have hτMem : τ₀ ∈ (Finset.univ : Finset H).image (fun a => u * a.1 * u⁻¹) := by
        rw [hSubEq]; exact Finset.mem_image.mpr ⟨(0, 1), Finset.mem_univ _, by simp⟩
      rcases Finset.mem_image.mp hτMem with ⟨b, _, hbEq⟩
      refine ⟨b, 2, Or.inl rfl, by rw [hbEq]; decide, ?_⟩
      let G2 := Subgroup.closure ({g, b} : Set H)
      have hEmb20 : Function.Injective (fun p : Fin 5 × Fin 4 => (g ^ p.1.val * b ^ p.2.val : H)) := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq => by
        have h1 : (finRotate 5) ^ i₁.val * τ₀_S5 ^ j₁.val = (finRotate 5) ^ i₂.val * τ₀_S5 ^ j₂.val := by
          have hbEq' : u * b.1 * u⁻¹ = τ₀_S5 := hbEq
          have hM : ∀ i j : ℕ, u * (g ^ i * b ^ j).1 * u⁻¹ = (finRotate 5) ^ i * τ₀_S5 ^ j := fun i j => by
            calc u * (g ^ i * b ^ j).1 * u⁻¹ = (u * g.1 ^ i * u⁻¹) * (u * b.1 ^ j * u⁻¹) := by rw [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow]; group
              _ = (finRotate 5) ^ i * τ₀_S5 ^ j := by rw [← hu, ← hbEq', conj_pow, conj_pow]
          exact (hM i₁.val j₁.val).symm.trans ((congrArg (fun x : H => u * x.1 * u⁻¹) hEq).trans (hM i₂.val j₂.val))
        obtain ⟨hi, hj⟩ := f20_pair_inj h1
        exact Prod.ext hi hj
      have hC20 : 20 ≤ Fintype.card G2 := by
        have := Fintype.card_le_of_injective (fun p : Fin 5 × Fin 4 => (⟨g ^ p.1.val * b ^ p.2.val,
          mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _) (pow_mem (Subgroup.subset_closure (by simp)) _)⟩ : G2))
          (fun _ _ h => hEmb20 (congrArg Subtype.val h))
        simpa using this
      exact Subgroup.eq_top_of_card_eq G2 (le_antisymm (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
        (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h20]; exact hC20))
  rcases hExGen with ⟨b, r, hr24, hbR, hGen⟩
  let b₀ : S5 := u * b.1 * u⁻¹; let b₁ : S5 := u * x₀.1 * φ b * x₀.1⁻¹ * u⁻¹
  have hbConj : b₁ * finRotate 5 * b₁⁻¹ = b₀ * finRotate 5 * b₀⁻¹ := by
    have hφbg := hx₀ _ (hPn.conj_mem g (Subgroup.mem_zpowers g) b)
    rw [map_mul, map_mul, map_inv, hx₀ g (Subgroup.mem_zpowers g)] at hφbg
    calc b₁ * finRotate 5 * b₁⁻¹ = u * x₀.1 * (φ b * (x₀.1⁻¹ * g.1 * x₀.1) * (φ b)⁻¹) * x₀.1⁻¹ * u⁻¹ := by simp only [b₁, ← hu]; group
      _ = u * x₀.1 * (x₀.1⁻¹ * (b * g * b⁻¹).1 * x₀.1) * x₀.1⁻¹ * u⁻¹ := by rw [hφbg]
      _ = b₀ * finRotate 5 * b₀⁻¹ := by simp only [b₀, ← hu, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hCommR : (b₁ * b₀⁻¹) * (finRotate 5) ^ r = (finRotate 5) ^ r * (b₁ * b₀⁻¹) := by
    calc (b₁ * b₀⁻¹) * (finRotate 5) ^ r = (b₁ * b₀⁻¹) * (b₀ * finRotate 5 * b₀⁻¹) := by rw [← hbR]
      _ = (b₁ * finRotate 5 * b₁⁻¹) * (b₁ * b₀⁻¹) := by group
      _ = (finRotate 5) ^ r * (b₁ * b₀⁻¹) := by rw [hbConj, hbR]
  have hRot5 : (finRotate 5) ^ 5 = 1 := by decide
  have hMod5 : ∀ n : ℕ, (finRotate 5) ^ n = (finRotate 5) ^ (n % 5) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, hRot5, one_pow, one_mul]
  obtain ⟨k, hk⟩ := s5_cent_rot5 (b₁ * b₀⁻¹) (by
    rcases hr24 with rfl | rfl
    · rw [show finRotate 5 = ((finRotate 5) ^ 2) ^ 3 by rw [← pow_mul, hMod5]; rfl]; exact Commute.pow_right hCommR 3
    · rw [show finRotate 5 = ((finRotate 5) ^ 4) ^ 4 by rw [← pow_mul, hMod5]; rfl]; exact Commute.pow_right hCommR 4)
  have hExM : ∃ m : Fin 5, (finRotate 5) ^ m.val * ((finRotate 5) ^ r)⁻¹ ^ m.val = (finRotate 5) ^ k.val := by
    rcases hr24 with rfl | rfl
    · have hInv2 : ((finRotate 5) ^ 2)⁻¹ = (finRotate 5) ^ 3 := by decide
      refine ⟨⟨(5 - k.val) % 5, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
      rw [hInv2, ← pow_mul, ← pow_add, hMod5]
      congr 1; fin_cases k <;> decide
    · have hInv4 : ((finRotate 5) ^ 4)⁻¹ = (finRotate 5) ^ 1 := by decide
      refine ⟨⟨(3 * k.val) % 5, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
      rw [hInv4, ← pow_mul, ← pow_add, hMod5]
      congr 1; fin_cases k <;> decide
  rcases hExM with ⟨m, hm⟩
  have hmB : (finRotate 5) ^ m.val * b₀ * ((finRotate 5) ^ m.val)⁻¹ = b₁ := by
    have hInv : b₀ * (finRotate 5)⁻¹ * b₀⁻¹ = ((finRotate 5) ^ r)⁻¹ := by
      calc b₀ * (finRotate 5)⁻¹ * b₀⁻¹ = (b₀ * finRotate 5 * b₀⁻¹)⁻¹ := by group
        _ = ((finRotate 5) ^ r)⁻¹ := by rw [hbR]
    calc (finRotate 5) ^ m.val * b₀ * ((finRotate 5) ^ m.val)⁻¹
        = (finRotate 5) ^ m.val * (b₀ * (finRotate 5)⁻¹ * b₀⁻¹) ^ m.val * b₀ := by rw [conj_pow, ← inv_pow]; group
      _ = (finRotate 5) ^ k.val * b₀ := by rw [hInv, hm]
      _ = b₁ := by rw [← hk]; group
  have hgE : g.1 ∈ A5 := Equiv.Perm.mem_alternatingGroup.mpr (by
    have hg5' : g.1 ^ 5 = 1 := by simpa [hgOS] using pow_orderOf_eq_one g.1
    have hs5 : (Equiv.Perm.sign g.1) ^ 5 = 1 := by rw [← map_pow, hg5', map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with h | h
    · exact h
    · rw [h] at hs5; exfalso; revert hs5; decide)
  let x : A5 := ⟨(g.1 ^ m.val)⁻¹ * x₀.1, mul_mem (inv_mem (pow_mem hgE m.val)) x₀.2⟩
  refine hContra x (fun a => ?_)
  let S : Subgroup H := ⟨⟨⟨{ a | φ a = x.1⁻¹ * a.1 * x.1 }, fun h₁ h₂ => by change φ (_ * _) = _; rw [map_mul, Subgroup.coe_mul, h₁, h₂]; group⟩, by simp⟩,
    fun h₁ => by change φ _⁻¹ = _; rw [map_inv, Subgroup.coe_inv, h₁]; group⟩
  exact (Subgroup.closure_le (K := S)).mpr (fun y hy => by
    rcases hy with hyEq | hyEq
    · rw [hyEq]; change φ g = x.1⁻¹ * g.1 * x.1; rw [hx₀ g (Subgroup.mem_zpowers g)]
      have hComm : g.1 ^ m.val * g.1 = g.1 * g.1 ^ m.val := Commute.pow_left rfl m.val
      simp only [x, mul_inv_rev, inv_inv]
      calc x₀.1⁻¹ * g.1 * x₀.1 = x₀.1⁻¹ * (g.1 ^ m.val * g.1 * (g.1 ^ m.val)⁻¹) * x₀.1 := by rw [hComm]; group
        _ = x₀.1⁻¹ * g.1 ^ m.val * g.1 * ((g.1 ^ m.val)⁻¹ * x₀.1) := by group
    · rw [hyEq]; change φ b = x.1⁻¹ * b.1 * x.1
      have h1 : u * (g.1 ^ m.val * b.1 * (g.1 ^ m.val)⁻¹) * u⁻¹ = u * (x₀.1 * φ b * x₀.1⁻¹) * u⁻¹ := by
        calc u * (g.1 ^ m.val * b.1 * (g.1 ^ m.val)⁻¹) * u⁻¹ = (u * g.1 ^ m.val * u⁻¹) * b₀ * (u * g.1 ^ m.val * u⁻¹)⁻¹ := by simp only [b₀]; group
          _ = (finRotate 5) ^ m.val * b₀ * ((finRotate 5) ^ m.val)⁻¹ := by rw [← hu, conj_pow]
          _ = u * (x₀.1 * φ b * x₀.1⁻¹) * u⁻¹ := by rw [hmB]; simp only [b₁]; group
      have h2 : g.1 ^ m.val * b.1 * (g.1 ^ m.val)⁻¹ = x₀.1 * φ b * x₀.1⁻¹ := by
        calc g.1 ^ m.val * b.1 * (g.1 ^ m.val)⁻¹ = u⁻¹ * (u * (g.1 ^ m.val * b.1 * (g.1 ^ m.val)⁻¹) * u⁻¹) * u := by group
          _ = u⁻¹ * (u * (x₀.1 * φ b * x₀.1⁻¹) * u⁻¹) * u := by rw [h1]
          _ = x₀.1 * φ b * x₀.1⁻¹ := by group
      calc φ b = x₀.1⁻¹ * (x₀.1 * φ b * x₀.1⁻¹) * x₀.1 := by group
        _ = x₀.1⁻¹ * (g.1 ^ m.val * b.1 * (g.1 ^ m.val)⁻¹) * x₀.1 := by rw [← h2]
        _ = x.1⁻¹ * b.1 * x.1 := by simp only [x, mul_inv_rev, inv_inv]; group) (hGen ▸ Subgroup.mem_top a)

open scoped Classical in
private lemma hol_case_6_12 (H : Subgroup S5) (φ : H →* S5)
    (hφS : ∀ a : H, Equiv.Perm.sign (φ a) = Equiv.Perm.sign a.1)
    (hSylowFix : ∀ (p : ℕ) [Fact p.Prime], p ∈ ({2, 3, 5} : Finset ℕ) →
      ∀ (P : Subgroup H), IsPGroup p P → ∃ x : A5, ∀ a ∈ P, φ a = x.1⁻¹ * a.1 * x.1)
    (hContra : ∀ x : A5, (∀ a : H, φ a = x.1⁻¹ * a.1 * x.1) → False)
    (h612 : Fintype.card H = 6 ∨ (Fintype.card H = 12 ∧ Fintype.card (subA5 H) = 6)) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3dvd : 3 ∣ Fintype.card H := by rcases h612 with h6 | ⟨h12, _⟩ <;> omega
  obtain ⟨c, hcO⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hcOS : orderOf c.1 = 3 := (orderOf_injective H.subtype Subtype.coe_injective c).trans hcO
  have hcE : c.1 ∈ A5 := Equiv.Perm.mem_alternatingGroup.mpr (by
    have hc3' : c.1 ^ 3 = 1 := by simpa [hcOS] using pow_orderOf_eq_one c.1
    have hs3 : (Equiv.Perm.sign c.1) ^ 3 = 1 := by rw [← map_pow, hc3', map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign c.1) with h | h
    · exact h
    · rw [h] at hs3; exfalso; revert hs3; decide)
  let P : Subgroup H := Subgroup.zpowers c; have hPc : Nat.card P = 3 := by rw [Nat.card_zpowers, hcO]
  have hUniqSy3_6 : ∀ {G : Type} [Group G] [Fintype G], Fintype.card G = 6 → ∀ (Q : Sylow 3 G), Q.toSubgroup.Normal := fun {G} _ _ hG6 Q => by
    have hQc : Nat.card Q.toSubgroup = 3 := by rw [Q.card_eq_multiplicity, Nat.card_eq_fintype_card, hG6, nat_factorization_6_3, pow_one]
    have hM := card_sylow_modEq_one 3 G
    rw [Q.card_eq_index_normalizer] at hM
    have hD : (Subgroup.normalizer (Q : Set G)).index ∣ 2 := by
      have h1 : (Subgroup.normalizer (Q : Set G)).index ∣ Q.toSubgroup.index := by
        rw [← Q.card_eq_index_normalizer]; exact Q.card_dvd_index
      have h2 := Q.toSubgroup.index_mul_card; rw [hQc, Nat.card_eq_fintype_card, hG6] at h2
      rwa [show Q.toSubgroup.index = 2 by omega] at h1
    have hN1 : (Subgroup.normalizer (Q : Set G)).index = 1 :=
      ((Nat.dvd_prime Nat.prime_two).mp hD).resolve_right (fun h2 => by rw [h2] at hM; revert hM; decide)
    exact ⟨fun n hn a => (Subgroup.mem_normalizer_iff.mp (Subgroup.index_eq_one.mp hN1 ▸ Subgroup.mem_top a) n).mp hn⟩
  have hPn : P.Normal := by
    rcases h612 with h6 | ⟨_, hHA6⟩
    · obtain ⟨Q, hPQ⟩ := (IsPGroup.of_card (n := 1) (by rw [hPc, pow_one])).exists_le_sylow
      have hQc : Nat.card Q.toSubgroup = 3 := by rw [Q.card_eq_multiplicity, Nat.card_eq_fintype_card, h6, nat_factorization_6_3, pow_one]
      rw [Subgroup.eq_of_le_of_card_ge hPQ (by rw [hPc, hQc])]; exact hUniqSy3_6 h6 Q
    · let HA := subA5 H
      let cA : HA := ⟨⟨c.1, hcE⟩, c.2⟩
      have hcAO : orderOf cA = 3 := by
        have h1 : orderOf cA.1 = orderOf cA := orderOf_injective HA.subtype Subtype.coe_injective cA
        have h2 : orderOf cA.1.1 = orderOf cA.1 := orderOf_injective A5.subtype Subtype.coe_injective cA.1
        exact h1.symm.trans (h2.symm.trans hcOS)
      obtain ⟨Q0, hPQ0⟩ := (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hcAO, pow_one] : Nat.card (Subgroup.zpowers cA) = 3 ^ 1)).exists_le_sylow
      have hQ0c : Nat.card Q0.toSubgroup = 3 := by rw [Q0.card_eq_multiplicity, Nat.card_eq_fintype_card, hHA6, nat_factorization_6_3, pow_one]
      have hP0eq : Subgroup.zpowers cA = Q0.toSubgroup := Subgroup.eq_of_le_of_card_ge hPQ0 (by rw [Nat.card_zpowers, hcAO, hQ0c])
      have : Q0.toSubgroup.Normal := hUniqSy3_6 hHA6 Q0
      have hUniqA : ∀ g : HA, g ^ 3 = 1 → g ∈ Q0.toSubgroup := fun g hg3 => by
        have hGp : IsPGroup 3 (Subgroup.zpowers g) := by
          rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hg3) with h1 | h3
          · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h1, pow_zero])
          · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h3, pow_one])
        obtain ⟨R, hGR⟩ := hGp.exists_le_sylow
        have hEqR : R = Q0 := by obtain ⟨k, hk⟩ := MulAction.exists_smul_eq HA Q0 R; rw [← hk, Sylow.smul_eq_of_normal]
        exact hEqR ▸ hGR (Subgroup.mem_zpowers g)
      refine ⟨fun n hn a => ?_⟩
      rcases Subgroup.mem_zpowers_iff.mp hn with ⟨k, rfl⟩
      have hConjA : a.1 * (c ^ k).1 * a.1⁻¹ ∈ A5 := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Subgroup.coe_zpow,
          Equiv.Perm.mem_alternatingGroup.mp (zpow_mem hcE k)]; simp
      let y : HA := ⟨⟨a.1 * (c ^ k).1 * a.1⁻¹, hConjA⟩, (a * c ^ k * a⁻¹).2⟩
      have hy3 : y ^ 3 = 1 := Subtype.ext <| Subtype.ext <| by
        have hc3 : c ^ 3 = 1 := by simpa [hcO] using pow_orderOf_eq_one c
        have h3 : (c ^ k) ^ 3 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc3, one_zpow]
        calc (a.1 * (c ^ k).1 * a.1⁻¹) ^ 3 = a.1 * ((c ^ k) ^ 3).1 * a.1⁻¹ := by rw [Subgroup.coe_pow]; exact conj_pow _ _ _
          _ = 1 := by rw [h3]; simp
      have hyIn : y ∈ Subgroup.zpowers cA := hP0eq.symm ▸ hUniqA y hy3
      rcases Subgroup.mem_zpowers_iff.mp hyIn with ⟨m, hm⟩
      have hm' : c.1 ^ m = a.1 * (c ^ k).1 * a.1⁻¹ := by
        have h1 := congrArg (fun u : HA => u.1.1) hm
        simpa [cA, y] using h1
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simpa [Subgroup.coe_zpow] using hm')⟩
  obtain ⟨x₀, hx₀⟩ := hSylowFix 3 (by decide) P (IsPGroup.of_card (n := 1) (by rw [hPc, pow_one]))
  obtain ⟨u, hu⟩ := order3_conj_c0 hcOS
  let c₀ : S5 := Equiv.swap 0 1 * Equiv.swap 1 2
  have hu₀ : u * c.1 * u⁻¹ = c₀ := hu
  have hNorm : ∀ a : H, (u * a.1 * u⁻¹) * c₀ * (u * a.1 * u⁻¹)⁻¹ = c₀ ∨
      (u * a.1 * u⁻¹) * c₀ * (u * a.1 * u⁻¹)⁻¹ = c₀ ^ 2 := fun a => by
    rcases Subgroup.mem_zpowers_iff.mp (hPn.conj_mem c (Subgroup.mem_zpowers c) a) with ⟨k, hk⟩
    have h3 : c ^ 3 = 1 := by simpa [hcO] using pow_orderOf_eq_one c
    have hMod : c ^ k = c ^ (k % 3).toNat := by
      have hDiv : (3 : ℤ) * (k / 3) + k % 3 = k := Int.mul_ediv_add_emod k 3
      have hNN : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
      calc c ^ k = c ^ ((3 : ℤ) * (k / 3) + k % 3) := by rw [hDiv]
        _ = (c ^ (3 : ℤ)) ^ (k / 3) * c ^ (k % 3) := by rw [zpow_add, zpow_mul]
        _ = (c ^ (3 : ℕ)) ^ (k / 3) * c ^ (k % 3) := rfl
        _ = c ^ (k % 3) := by rw [h3, one_zpow, one_mul]
        _ = c ^ ((k % 3).toNat : ℤ) := by rw [Int.toNat_of_nonneg hNN]
        _ = c ^ (k % 3).toNat := zpow_natCast c _
    have hLt3 : (k % 3).toNat < 3 := by
      have h1 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
      have h2 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
      omega
    have hConj : (u * a.1 * u⁻¹) * c₀ * (u * a.1 * u⁻¹)⁻¹ = u * (a * c * a⁻¹).1 * u⁻¹ := by simp only [c₀, ← hu, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [hConj, ← hk, hMod]; interval_cases hr : (k % 3).toNat
    · exfalso; have h1 : a * c * a⁻¹ = 1 := by rw [← hk, hMod]; simp
      have hc1 : c = 1 := by simpa [mul_assoc] using congrArg (fun g => a⁻¹ * g * a) h1
      rw [hc1, orderOf_one] at hcO; norm_num at hcO
    · left; change u * c.1 ^ 1 * u⁻¹ = c₀; rw [pow_one]; exact hu₀
    · right; change u * (c.1 ^ 2) * u⁻¹ = c₀ ^ 2; rw [← hu₀, conj_pow]
  have hConjEl : ∀ a : H, a ^ 2 ∈ P → ∃ m : Fin 3,
      c₀ ^ m.val * (u * a.1 * u⁻¹) * (c₀ ^ m.val)⁻¹ = u * x₀.1 * φ a * x₀.1⁻¹ * u⁻¹ := fun a ha2 => by
    let b₀ := u * a.1 * u⁻¹; let b₁ := u * x₀.1 * φ a * x₀.1⁻¹ * u⁻¹
    have hb1C : b₁ * c₀ * b₁⁻¹ = b₀ * c₀ * b₀⁻¹ := by
      have hφac := hx₀ _ (hPn.conj_mem c (Subgroup.mem_zpowers c) a)
      rw [map_mul, map_mul, map_inv, hx₀ c (Subgroup.mem_zpowers c)] at hφac
      calc b₁ * c₀ * b₁⁻¹ = u * x₀.1 * (φ a * (x₀.1⁻¹ * c.1 * x₀.1) * (φ a)⁻¹) * x₀.1⁻¹ * u⁻¹ := by simp only [b₁, c₀, ← hu]; group
        _ = u * x₀.1 * (x₀.1⁻¹ * (a * c * a⁻¹).1 * x₀.1) * x₀.1⁻¹ * u⁻¹ := by rw [hφac]
        _ = b₀ * c₀ * b₀⁻¹ := by simp only [b₀, c₀, ← hu, Subgroup.coe_mul, Subgroup.coe_inv]; group
    have hbSq : b₁ ^ 2 = b₀ ^ 2 := by
      have hφa2 := hx₀ (a ^ 2) ha2; rw [map_pow] at hφa2
      calc b₁ ^ 2 = u * x₀.1 * (φ a ^ 2) * x₀.1⁻¹ * u⁻¹ := by simp only [b₁, pow_two]; group
        _ = u * x₀.1 * (x₀.1⁻¹ * (a ^ 2).1 * x₀.1) * x₀.1⁻¹ * u⁻¹ := by rw [hφa2]
        _ = b₀ ^ 2 := by simp only [b₀, pow_two, Subgroup.coe_mul]; group
    have hzC : (b₁ * b₀⁻¹) * c₀ = c₀ * (b₁ * b₀⁻¹) := by
      have h1 : (b₁ * b₀⁻¹) * (b₀ * c₀ * b₀⁻¹) = (b₀ * c₀ * b₀⁻¹) * (b₁ * b₀⁻¹) := by
        calc (b₁ * b₀⁻¹) * (b₀ * c₀ * b₀⁻¹) = (b₁ * c₀ * b₁⁻¹) * (b₁ * b₀⁻¹) := by group
          _ = (b₀ * c₀ * b₀⁻¹) * (b₁ * b₀⁻¹) := by rw [hb1C]
      rcases hNorm a with h | h
      · dsimp only [b₀] at h1; rw [h] at h1; exact h1
      · rw [show c₀ = (c₀ ^ 2) ^ 2 by decide]; exact Commute.pow_right (by dsimp only [b₀] at h1; rw [h] at h1; exact h1) 2
    have hzE : Equiv.Perm.sign (b₁ * b₀⁻¹) = 1 := by
      simp only [b₁, b₀, map_mul, map_inv, hφS a, Equiv.Perm.mem_alternatingGroup.mp x₀.2]; group
    obtain ⟨k, hk⟩ := s5_cent_c0_even (b₁ * b₀⁻¹) hzC hzE
    have hb1Eq : b₁ = c₀ ^ k.val * b₀ := by rw [← hk]; group
    rcases hNorm a with hC | hI
    · have h2k : (c₀ ^ k.val) ^ 2 = 1 := mul_right_cancel (by
        have hbC : b₀ * c₀ = c₀ * b₀ := by calc b₀ * c₀ = (b₀ * c₀ * b₀⁻¹) * b₀ := by group
          _ = c₀ * b₀ := by rw [hC]
        calc (c₀ ^ k.val) ^ 2 * b₀ ^ 2 = c₀ ^ k.val * (b₀ * c₀ ^ k.val) * b₀ := by rw [Commute.pow_right hbC k.val]; simp [pow_two, mul_assoc]
          _ = (c₀ ^ k.val * b₀) ^ 2 := by simp [pow_two, mul_assoc]
          _ = 1 * b₀ ^ 2 := by rw [← hb1Eq, hbSq, one_mul])
      have hkCases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by have := k.isLt; omega
      rcases hkCases with hk0 | hk1 | hk2
      · rw [hk0, pow_zero, one_mul] at hb1Eq
        refine ⟨0, ?_⟩; change c₀ ^ 0 * b₀ * (c₀ ^ 0)⁻¹ = b₁; rw [pow_zero, one_mul, inv_one, mul_one, hb1Eq]
      · rw [hk1] at h2k; exact absurd h2k (by decide)
      · rw [hk2] at h2k; exact absurd h2k (by decide)
    · have hInvB : b₀ * c₀⁻¹ * b₀⁻¹ = c₀ := by
        calc b₀ * c₀⁻¹ * b₀⁻¹ = (b₀ * c₀ * b₀⁻¹)⁻¹ := by group
          _ = (c₀ ^ 2)⁻¹ := by rw [hI]
          _ = c₀ := by decide
      have hCM : ∀ m : ℕ, c₀ ^ m * b₀ * (c₀ ^ m)⁻¹ = c₀ ^ m * c₀ ^ m * b₀ := fun m => by
        calc c₀ ^ m * b₀ * (c₀ ^ m)⁻¹ = c₀ ^ m * (b₀ * c₀⁻¹ * b₀⁻¹) ^ m * b₀ := by rw [conj_pow, ← inv_pow]; group
          _ = c₀ ^ m * c₀ ^ m * b₀ := by rw [hInvB]
      have hc0_22 : c₀ ^ 2 * c₀ ^ 2 = c₀ ^ 1 := by decide
      have hc0_11 : c₀ ^ 1 * c₀ ^ 1 = c₀ ^ 2 := by decide
      have hkCases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by have := k.isLt; omega
      rcases hkCases with hk0 | hk1 | hk2
      · rw [hk0, pow_zero, one_mul] at hb1Eq
        refine ⟨0, ?_⟩; change c₀ ^ 0 * b₀ * (c₀ ^ 0)⁻¹ = b₁; rw [pow_zero, one_mul, inv_one, mul_one, hb1Eq]
      · rw [hk1] at hb1Eq
        refine ⟨2, ?_⟩; change c₀ ^ 2 * b₀ * (c₀ ^ 2)⁻¹ = b₁; rw [hCM 2, hb1Eq, hc0_22]
      · rw [hk2] at hb1Eq
        refine ⟨1, ?_⟩; change c₀ ^ 1 * b₀ * (c₀ ^ 1)⁻¹ = b₁; rw [hCM 1, hb1Eq, hc0_11]
  have hFinish : ∀ (m : Fin 3) (gens : Set H), Subgroup.closure gens = ⊤ →
      (∀ a ∈ gens, c₀ ^ m.val * (u * a.1 * u⁻¹) * (c₀ ^ m.val)⁻¹ = u * x₀.1 * φ a * x₀.1⁻¹ * u⁻¹) → False := fun m gens hGen hConjG => by
    let x : A5 := ⟨(c.1 ^ m.val)⁻¹ * x₀.1, mul_mem (inv_mem (pow_mem hcE m.val)) x₀.2⟩
    refine hContra x (fun a => ?_)
    let S : Subgroup H := ⟨⟨⟨{ a | φ a = x.1⁻¹ * a.1 * x.1 }, fun h₁ h₂ => by change φ (_ * _) = _; rw [map_mul, Subgroup.coe_mul, h₁, h₂]; group⟩, by simp⟩,
      fun h₁ => by change φ _⁻¹ = _; rw [map_inv, Subgroup.coe_inv, h₁]; group⟩
    exact (Subgroup.closure_le (K := S)).mpr (fun y hy => by
      change φ y = x.1⁻¹ * y.1 * x.1
      have h1 : u * (c.1 ^ m.val * y.1 * (c.1 ^ m.val)⁻¹) * u⁻¹ = u * (x₀.1 * φ y * x₀.1⁻¹) * u⁻¹ := by
        calc u * (c.1 ^ m.val * y.1 * (c.1 ^ m.val)⁻¹) * u⁻¹ = (u * c.1 ^ m.val * u⁻¹) * (u * y.1 * u⁻¹) * (u * c.1 ^ m.val * u⁻¹)⁻¹ := by group
          _ = c₀ ^ m.val * (u * y.1 * u⁻¹) * (c₀ ^ m.val)⁻¹ := by rw [← hu₀, conj_pow]
          _ = u * (x₀.1 * φ y * x₀.1⁻¹) * u⁻¹ := by rw [hConjG y hy]; group
      have h2 : c.1 ^ m.val * y.1 * (c.1 ^ m.val)⁻¹ = x₀.1 * φ y * x₀.1⁻¹ := by
        calc c.1 ^ m.val * y.1 * (c.1 ^ m.val)⁻¹ = u⁻¹ * (u * (c.1 ^ m.val * y.1 * (c.1 ^ m.val)⁻¹) * u⁻¹) * u := by group
          _ = u⁻¹ * (u * (x₀.1 * φ y * x₀.1⁻¹) * u⁻¹) * u := by rw [h1]
          _ = x₀.1 * φ y * x₀.1⁻¹ := by group
      calc φ y = x₀.1⁻¹ * (x₀.1 * φ y * x₀.1⁻¹) * x₀.1 := by group
        _ = x₀.1⁻¹ * (c.1 ^ m.val * y.1 * (c.1 ^ m.val)⁻¹) * x₀.1 := by rw [← h2]
        _ = x.1⁻¹ * y.1 * x.1 := by simp only [x, mul_inv_rev, inv_inv]; group) (hGen ▸ Subgroup.mem_top a)
  have hC_self : ∀ m : Fin 3, c₀ ^ m.val * (u * c.1 * u⁻¹) * (c₀ ^ m.val)⁻¹ = u * x₀.1 * φ c * x₀.1⁻¹ * u⁻¹ := fun m => by
    rw [hx₀ c (Subgroup.mem_zpowers c), hu₀]; have : c₀ ^ m.val * c₀ = c₀ * c₀ ^ m.val := Commute.pow_left rfl m.val
    calc c₀ ^ m.val * c₀ * (c₀ ^ m.val)⁻¹ = c₀ := by rw [this]; group
      _ = u * x₀.1 * (x₀.1⁻¹ * c.1 * x₀.1) * x₀.1⁻¹ * u⁻¹ := by rw [← hu₀]; group
  rcases h612 with h6 | ⟨h12, _⟩
  · obtain ⟨b, hbP⟩ : ∃ b : H, b ∉ P := by
      by_contra hA; push Not at hA
      have hPTop : P = ⊤ := eq_top_iff.mpr fun x _ => hA x
      rw [hPTop, Subgroup.card_top, Nat.card_eq_fintype_card, h6] at hPc; norm_num at hPc
    have hb2P : b ^ 2 ∈ P := by
      have hIdx : P.index = 2 := by have h := P.index_mul_card; rw [hPc, Nat.card_eq_fintype_card, h6] at h; omega
      have hd := orderOf_dvd_card (x := (b : H ⧸ P)); rw [← Nat.card_eq_fintype_card, show Nat.card (H ⧸ P) = 2 from hIdx] at hd
      rcases hd with ⟨k, hk⟩
      have hOrd2 : (b : H ⧸ P) ^ 2 = 1 := by rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
      exact (QuotientGroup.eq_one_iff (b ^ 2)).mp (by simpa using hOrd2)
    obtain ⟨m, hm⟩ := hConjEl b hb2P
    have hGen : Subgroup.closure ({c, b} : Set H) = ⊤ := by
      let G2 := Subgroup.closure ({c, b} : Set H)
      have hGt3 : 3 < Nat.card G2 := by
        have hPle : P ≤ G2 := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
        have hLt : (Finset.univ.filter (· ∈ P)).card < (Finset.univ.filter (· ∈ G2)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPle (Finset.mem_filter.mp hx).2⟩,
            fun hEq => hbP (Finset.mem_filter.mp (hEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, Subgroup.subset_closure (by simp)⟩)).2⟩)
        have hCP : (Finset.univ.filter (· ∈ P)).card = Nat.card P := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hCG : (Finset.univ.filter (· ∈ G2)).card = Nat.card G2 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        omega
      have hD : Nat.card G2 ∣ 6 := by rw [← h6, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card G2
      have hE6 : Nat.card G2 = 6 := by
        rcases hD with ⟨k, hk⟩
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk; exact hk.symm
      exact Subgroup.eq_top_of_card_eq G2 (by rw [hE6, Nat.card_eq_fintype_card, h6])
    exact hFinish m {c, b} hGen (by rintro y (rfl | rfl); exact hC_self m; exact hm)
  · let sw34 : S5 := Equiv.swap 3 4; let sw01 : S5 := Equiv.swap 0 1
    let N12Set : Finset S5 := (Finset.univ : Finset (Fin 3 × Fin 2 × Fin 2)).image
      (fun p => c₀ ^ p.1.val * sw34 ^ p.2.1.val * sw01 ^ p.2.2.val)
    have hSubEq : (Finset.univ : Finset H).image (fun a => u * a.1 * u⁻¹) = N12Set := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
        have hSplit : ∃ k : Fin 2, ((u * a.1 * u⁻¹) * sw01 ^ k.val) * c₀ = c₀ * ((u * a.1 * u⁻¹) * sw01 ^ k.val) := by
          rcases hNorm a with h1 | h2
          · refine ⟨0, ?_⟩
            change ((u * a.1 * u⁻¹) * sw01 ^ 0) * c₀ = c₀ * ((u * a.1 * u⁻¹) * sw01 ^ 0)
            rw [pow_zero, mul_one]
            calc (u * a.1 * u⁻¹) * c₀ = ((u * a.1 * u⁻¹) * c₀ * (u * a.1 * u⁻¹)⁻¹) * (u * a.1 * u⁻¹) := by group
              _ = c₀ * (u * a.1 * u⁻¹) := by rw [h1]
          · refine ⟨1, ?_⟩
            change ((u * a.1 * u⁻¹) * sw01 ^ 1) * c₀ = c₀ * ((u * a.1 * u⁻¹) * sw01 ^ 1)
            rw [pow_one]
            have hSw : sw01 * c₀ * sw01⁻¹ = c₀ ^ 2 := by decide
            have hC2 : c₀ ^ 2 * sw01 = sw01 * c₀ := by
              calc c₀ ^ 2 * sw01 = (sw01 * c₀ * sw01⁻¹) * sw01 := by rw [hSw]
                _ = sw01 * c₀ := by group
            have hUa : (u * a.1 * u⁻¹) * c₀ ^ 2 = c₀ * (u * a.1 * u⁻¹) := by
              have h2' : (u * a.1 * u⁻¹) * (c₀ ^ 2) * (u * a.1 * u⁻¹)⁻¹ = c₀ := by
                calc (u * a.1 * u⁻¹) * (c₀ ^ 2) * (u * a.1 * u⁻¹)⁻¹ = ((u * a.1 * u⁻¹) * c₀ * (u * a.1 * u⁻¹)⁻¹) ^ 2 := (conj_pow _ _ 2).symm
                  _ = (c₀ ^ 2) ^ 2 := by rw [h2]
                  _ = c₀ := by decide
              calc (u * a.1 * u⁻¹) * c₀ ^ 2 = ((u * a.1 * u⁻¹) * c₀ ^ 2 * (u * a.1 * u⁻¹)⁻¹) * (u * a.1 * u⁻¹) := by group
                _ = c₀ * (u * a.1 * u⁻¹) := by rw [h2']
            calc ((u * a.1 * u⁻¹) * sw01) * c₀ = (u * a.1 * u⁻¹) * (sw01 * c₀) := by group
              _ = (u * a.1 * u⁻¹) * (c₀ ^ 2 * sw01) := by rw [hC2]
              _ = ((u * a.1 * u⁻¹) * c₀ ^ 2) * sw01 := by group
              _ = c₀ * ((u * a.1 * u⁻¹) * sw01) := by rw [hUa]; group
        rcases hSplit with ⟨k, hkC⟩
        let w := (u * a.1 * u⁻¹) * sw01 ^ k.val
        have hwRep : ∃ (i : Fin 3) (j : Fin 2), w = c₀ ^ i.val * sw34 ^ j.val := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign w) with hPos | hNeg
          · obtain ⟨i, hi⟩ := s5_cent_c0_even w hkC hPos; exact ⟨i, 0, by simpa using hi⟩
          · have hSw34C : sw34 * c₀ = c₀ * sw34 := by decide
            have hWSgn : Equiv.Perm.sign (w * sw34) = 1 := by
              rw [map_mul, hNeg, show Equiv.Perm.sign sw34 = -1 by decide]; norm_num
            obtain ⟨i, hi⟩ := s5_cent_c0_even (w * sw34)
              (by calc (w * sw34) * c₀ = w * (c₀ * sw34) := by rw [mul_assoc, hSw34C]
                    _ = c₀ * (w * sw34) := by rw [← mul_assoc, hkC, mul_assoc]) hWSgn
            refine ⟨i, 1, ?_⟩
            have hSq34 : sw34 * sw34 = 1 := by decide
            have hi' : w * sw34 = c₀ ^ i.val := hi
            calc w = (w * sw34) * sw34 := by rw [mul_assoc, hSq34, mul_one]
              _ = c₀ ^ i.val * sw34 ^ (1 : Fin 2).val := by rw [hi']; simp
        rcases hwRep with ⟨i, j, hij⟩
        have hSq01 : sw01 ^ k.val * sw01 ^ k.val = 1 := by fin_cases k <;> decide
        exact Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, by
          calc c₀ ^ i.val * sw34 ^ j.val * sw01 ^ k.val = w * sw01 ^ k.val := by rw [← hij]
            _ = (u * a.1 * u⁻¹) * (sw01 ^ k.val * sw01 ^ k.val) := by simp only [w, mul_assoc]
            _ = u * a.1 * u⁻¹ := by rw [hSq01, mul_one]⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ hEq => Subtype.ext (by simpa [mul_assoc] using congrArg (fun z => u⁻¹ * z * u) hEq)),
          Finset.card_univ, h12]
        exact le_trans Finset.card_image_le (by simp)
    have hdMem : sw34 ∈ (Finset.univ : Finset H).image (fun a => u * a.1 * u⁻¹) := by
      rw [hSubEq]; exact Finset.mem_image.mpr ⟨(0, 1, 0), Finset.mem_univ _, by simp⟩
    have htMem : sw01 ∈ (Finset.univ : Finset H).image (fun a => u * a.1 * u⁻¹) := by
      rw [hSubEq]; exact Finset.mem_image.mpr ⟨(0, 0, 1), Finset.mem_univ _, by simp⟩
    rcases Finset.mem_image.mp hdMem with ⟨dH, _, hdEq⟩; rcases Finset.mem_image.mp htMem with ⟨tH, _, htEq⟩
    have hd2 : dH ^ 2 = 1 := Subtype.ext (by simpa [mul_assoc] using congrArg (fun z => u⁻¹ * z * u) (by rw [← conj_pow, hdEq]; decide : u * dH.1 ^ 2 * u⁻¹ = 1))
    have ht2 : tH ^ 2 = 1 := Subtype.ext (by simpa [mul_assoc] using congrArg (fun z => u⁻¹ * z * u) (by rw [← conj_pow, htEq]; decide : u * tH.1 ^ 2 * u⁻¹ = 1))
    obtain ⟨md, hmd⟩ := hConjEl dH (hd2 ▸ P.one_mem); obtain ⟨mt, hmt⟩ := hConjEl tH (ht2 ▸ P.one_mem)
    have hdFix : u * x₀.1 * φ dH * x₀.1⁻¹ * u⁻¹ = sw34 := by rw [← hmd, hdEq]; fin_cases md <;> decide
    have hGen : Subgroup.closure ({c, dH, tH} : Set H) = ⊤ := by
      let G3 := Subgroup.closure ({c, dH, tH} : Set H)
      have hEmb12 : Function.Injective (fun p : Fin 3 × Fin 2 × Fin 2 => (c ^ p.1.val * dH ^ p.2.1.val * tH ^ p.2.2.val : H)) := fun ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ hEq => by
        have h1 : c₀ ^ i₁.val * sw34 ^ j₁.val * sw01 ^ k₁.val =
            c₀ ^ i₂.val * sw34 ^ j₂.val * sw01 ^ k₂.val := by
          have hM : ∀ i j k : ℕ, u * (c ^ i * dH ^ j * tH ^ k).1 * u⁻¹ = c₀ ^ i * sw34 ^ j * sw01 ^ k := fun i j k => by
            calc u * (c ^ i * dH ^ j * tH ^ k).1 * u⁻¹ = (u * c.1 ^ i * u⁻¹) * (u * dH.1 ^ j * u⁻¹) * (u * tH.1 ^ k * u⁻¹) := by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_pow]; group
              _ = c₀ ^ i * sw34 ^ j * sw01 ^ k := by rw [← hu₀, ← hdEq, ← htEq, conj_pow, conj_pow, conj_pow]
          exact (hM i₁.val j₁.val k₁.val).symm.trans ((congrArg (fun x : H => u * x.1 * u⁻¹) hEq).trans (hM i₂.val j₂.val k₂.val))
        obtain ⟨hi, hj, hk⟩ := n12_triple_inj h1
        exact Prod.ext hi (Prod.ext hj hk)
      have hC12 : 12 ≤ Fintype.card G3 := by
        simpa using Fintype.card_le_of_injective (fun p : Fin 3 × Fin 2 × Fin 2 => (⟨c ^ p.1.val * dH ^ p.2.1.val * tH ^ p.2.2.val,
          mul_mem (mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _) (pow_mem (Subgroup.subset_closure (by simp)) _))
            (pow_mem (Subgroup.subset_closure (by simp)) _)⟩ : G3)) (fun _ _ h => hEmb12 (congrArg Subtype.val h))
      exact Subgroup.eq_top_of_card_eq G3 (le_antisymm (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
        (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h12]; exact hC12))
    refine hFinish mt {c, dH, tH} hGen ?_
    rintro y (rfl | rfl | rfl)
    · exact hC_self mt
    · rw [hdEq, hdFix]; fin_cases mt <;> decide
    · exact hmt

open scoped Classical in
private lemma a5_holomorph_orbit_dichotomy_evenPair (K : Subgroup EvenPairS5) :
    (∃ x : A5, ∀ k : K, k • x = x) ∨
      (∃ p ∈ ({2, 3, 5} : Finset ℕ), ∀ x : A5, p ∣ Fintype.card (MulAction.orbit K x)) := by
  by_contra hBoth; push Not at hBoth; rcases hBoth with ⟨hNoFix, hNoPrime⟩
  let K0 : Subgroup (S5 × S5) := K.map EvenPairS5.subtype
  have hPar : ∀ k ∈ K0, Equiv.Perm.sign k.1 = Equiv.Perm.sign k.2 := fun _ hk => by
    rcases Subgroup.mem_map.mp hk with ⟨k', _, rfl⟩; exact k'.2
  have hK0_iff : ∀ (p : S5 × S5), p ∈ K0 ↔ ∃ hp : Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2, (⟨p, hp⟩ : EvenPairS5) ∈ K := fun p =>
    ⟨fun h => by rcases Subgroup.mem_map.mp h with ⟨⟨q, hq⟩, hqK, hEq⟩; cases hEq; exact ⟨hq, hqK⟩,
     fun ⟨hp, hK⟩ => Subgroup.mem_map.mpr ⟨⟨p, hp⟩, hK, rfl⟩⟩
  -- Helper: any fixed-point-free element `g ∈ K` of prime order `p ∈ {2,3,5}` contradicts `hNoPrime`.
  have hNoFreePrime : ∀ (g : K) (p : ℕ), p.Prime → p ∈ ({2, 3, 5} : Finset ℕ) →
      orderOf g = p → (∀ x : A5, g • x ≠ x) → False := fun g p hpP hpM hgO hFreeG => by
    obtain ⟨x₀, hx₀⟩ := hNoPrime p hpM
    let C : Subgroup K := Subgroup.zpowers g
    have hCc : Fintype.card C = p := by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hgO]
    have hFree : ∀ y : MulAction.orbit K x₀, Fintype.card (MulAction.orbit C y) = p := fun y => by
      have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group C y
      rw [hCc] at hOS
      have hS1 : Fintype.card (MulAction.stabilizer C y) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨1, fun ⟨c, hc⟩ => Subtype.ext <| by
          by_contra hc1
          have hcO : orderOf c = p := ((Nat.dvd_prime hpP).mp (hCc ▸ orderOf_dvd_card)).resolve_left (fun h => hc1 (orderOf_eq_one_iff.mp h))
          have hGen : Subgroup.zpowers c = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hcO, Nat.card_eq_fintype_card, hCc])
          have hgMem : (⟨g, Subgroup.mem_zpowers g⟩ : C) ∈ Subgroup.zpowers c := by rw [hGen]; trivial
          rcases Subgroup.mem_zpowers_iff.mp hgMem with ⟨n, hn⟩
          have hFixN : (c ^ n) • y = y := (MulAction.stabilizer C y).zpow_mem hc n
          rw [hn] at hFixN
          exact hFreeG y.1 (congrArg Subtype.val hFixN)⟩
      rw [hS1, mul_one] at hOS; exact hOS
    let orbC (y : MulAction.orbit K x₀) : Finset (MulAction.orbit K x₀) := (MulAction.orbit C y).toFinset
    let S := Finset.univ.image orbC
    have hU : S.biUnion id = Finset.univ := by
      ext y; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, S, Finset.mem_image]
      exact ⟨orbC y, ⟨y, trivial, rfl⟩, by simp [orbC, MulAction.mem_orbit_self]⟩
    have hD : Set.PairwiseDisjoint (S : Set (Finset (MulAction.orbit K x₀))) id := fun O₁ h1 O₂ h2 hne => by
      rcases Finset.mem_image.mp h1 with ⟨y₁, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨y₂, _, rfl⟩
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]; intro z hz1 hz2; apply hne
      have hEq1 : MulAction.orbit C z = MulAction.orbit C y₁ := MulAction.orbit_eq_iff.mpr (by simpa [orbC] using hz1)
      have hEq2 : MulAction.orbit C z = MulAction.orbit C y₂ := MulAction.orbit_eq_iff.mpr (by simpa [orbC] using hz2)
      exact Set.toFinset_inj.mpr (hEq1.symm.trans hEq2)
    have hCE := Finset.card_biUnion hD; rw [hU, Finset.card_univ] at hCE
    rw [Finset.sum_congr rfl (g := fun _ => p) (fun O hO => by
        rcases Finset.mem_image.mp hO with ⟨y, _, rfl⟩; simpa [orbC, Set.toFinset_card] using hFree y),
      Finset.sum_const, smul_eq_mul] at hCE
    exact hx₀ ⟨S.card, by rw [hCE, mul_comm]⟩
  -- Step 1: Trivial left & right kernels.
  have hKer1 : ∀ a : S5, (a, 1) ∈ K0 → a = 1 := fun a ha => by
    by_contra ha1
    obtain ⟨p, hpP, hpD⟩ := Nat.exists_prime_and_dvd (fun h => ha1 (orderOf_eq_one_iff.mp h))
    have : Fact p.Prime := ⟨hpP⟩
    have haE : a ∈ A5 := Equiv.Perm.mem_alternatingGroup.mpr (by simpa using hPar (a, 1) ha)
    have hOrdA : orderOf a = orderOf (⟨a, haE⟩ : A5) := orderOf_injective A5.subtype Subtype.coe_injective ⟨a, haE⟩
    have hp60 : p ∣ 60 := dvd_trans hpD (by rw [hOrdA, ← card_A5]; exact orderOf_dvd_card)
    have hpM : p ∈ ({2, 3, 5} : Finset ℕ) := prime_dvd_60_mem hpP hp60
    rcases (hK0_iff (a, 1)).mp ha with ⟨haSgn, haK⟩
    have hPowSgn : Equiv.Perm.sign (a ^ (orderOf a / p)) = Equiv.Perm.sign (1 : S5) := by
      rw [map_pow, haSgn, map_one, one_pow]
    let g : K := ⟨⟨(a ^ (orderOf a / p), 1), hPowSgn⟩, by
      have hPow := pow_mem haK (orderOf a / p)
      exact (show (⟨(a, 1), haSgn⟩ : EvenPairS5) ^ (orderOf a / p) = ⟨(a ^ (orderOf a / p), 1), hPowSgn⟩ from
        Subtype.ext (Prod.ext rfl (one_pow _))) ▸ hPow⟩
    have hg1 : g.1.1.1 ≠ 1 := fun hEq => absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos a) hpD) hpP.pos) (orderOf_dvd_of_pow_eq_one hEq))
      (not_le.mpr (Nat.div_lt_self (orderOf_pos a) hpP.one_lt))
    exact hNoFreePrime g p hpP hpM (orderOf_eq_prime (Subtype.ext <| Subtype.ext <| Prod.ext
        (by change (a ^ (orderOf a / p)) ^ p = 1; rw [← pow_mul, Nat.div_mul_cancel hpD, pow_orderOf_eq_one]) (by simp [g]))
      (fun h1 => hg1 (congrArg (fun u : K => u.1.1.1) h1))) fun x hx => by
      have h1 : g.1.1.1 * x.1 * (1 : S5)⁻¹ = x.1 := congrArg Subtype.val hx
      rw [inv_one, mul_one] at h1
      exact hg1 (mul_right_cancel (h1.trans (one_mul x.1).symm))
  have hKer2 : ∀ b : S5, (1, b) ∈ K0 → b = 1 := fun b hb => by
    by_contra hb1
    obtain ⟨p, hpP, hpD⟩ := Nat.exists_prime_and_dvd (fun h => hb1 (orderOf_eq_one_iff.mp h))
    have : Fact p.Prime := ⟨hpP⟩
    have hbE : b ∈ A5 := Equiv.Perm.mem_alternatingGroup.mpr (by simpa using (hPar (1, b) hb).symm)
    have hOrdB : orderOf b = orderOf (⟨b, hbE⟩ : A5) := orderOf_injective A5.subtype Subtype.coe_injective ⟨b, hbE⟩
    have hp60 : p ∣ 60 := dvd_trans hpD (by rw [hOrdB, ← card_A5]; exact orderOf_dvd_card)
    have hpM : p ∈ ({2, 3, 5} : Finset ℕ) := prime_dvd_60_mem hpP hp60
    rcases (hK0_iff (1, b)).mp hb with ⟨hbSgn, hbK⟩
    have hPowSgn : Equiv.Perm.sign (1 : S5) = Equiv.Perm.sign (b ^ (orderOf b / p)) := by
      rw [map_pow, ← hbSgn, map_one, one_pow]
    let g : K := ⟨⟨(1, b ^ (orderOf b / p)), hPowSgn⟩, by
      have hPow := pow_mem hbK (orderOf b / p)
      exact (show (⟨(1, b), hbSgn⟩ : EvenPairS5) ^ (orderOf b / p) = ⟨(1, b ^ (orderOf b / p)), hPowSgn⟩ from
        Subtype.ext (Prod.ext (one_pow _) rfl)) ▸ hPow⟩
    have hg1 : g.1.1.2 ≠ 1 := fun hEq => absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos b) hpD) hpP.pos) (orderOf_dvd_of_pow_eq_one hEq))
      (not_le.mpr (Nat.div_lt_self (orderOf_pos b) hpP.one_lt))
    exact hNoFreePrime g p hpP hpM (orderOf_eq_prime (Subtype.ext <| Subtype.ext <| Prod.ext
        (by simp [g]) (by change (b ^ (orderOf b / p)) ^ p = 1; rw [← pow_mul, Nat.div_mul_cancel hpD, pow_orderOf_eq_one]))
      (fun h1 => hg1 (congrArg (fun u : K => u.1.1.2) h1))) fun x hx => by
      have h1 : (1 : S5) * x.1 * g.1.1.2⁻¹ = x.1 := congrArg Subtype.val hx
      rw [one_mul] at h1
      exact hg1 (inv_eq_one.mp (mul_left_cancel (h1.trans (mul_one x.1).symm)))
  -- Step 2: `K0` is the graph of an injective parity-preserving hom `φ : H →* S₅`.
  let H : Subgroup S5 := K0.map (MonoidHom.fst S5 S5)
  have hUniq : ∀ a : H, ∃! b : S5, (a.1, b) ∈ K0 := fun ⟨a, ha⟩ => by
    rcases Subgroup.mem_map.mp ha with ⟨⟨_, b⟩, hab, hEq⟩; cases hEq
    exact ⟨b, hab, fun b' hb' => mul_inv_eq_one.mp (hKer2 _ (by simpa using mul_mem hb' (inv_mem hab)))⟩
  let φ : H →* S5 := ⟨⟨fun a => (hUniq a).choose, ((hUniq 1).choose_spec.2 1 K0.one_mem).symm⟩,
    fun a b => ((hUniq (a * b)).choose_spec.2 ((hUniq a).choose * (hUniq b).choose) (mul_mem (hUniq a).choose_spec.1 (hUniq b).choose_spec.1)).symm⟩
  have hφM : ∀ a : H, (a.1, φ a) ∈ K0 := fun a => (hUniq a).choose_spec.1
  have hφI : Function.Injective φ := fun a b hab => Subtype.ext <| mul_inv_eq_one.mp <| hKer1 _ (by simpa [hab] using mul_mem (hφM a) (inv_mem (hφM b)))
  have hφS : ∀ a : H, Equiv.Perm.sign (φ a) = Equiv.Perm.sign a.1 := fun a => (hPar _ (hφM a)).symm
  -- Step 3: Every `p`-subgroup of `H` (`p ∈ {2,3,5}`) is `A₅`-conjugate onto its `φ`-image!
  have hSylowFix : ∀ (p : ℕ) [Fact p.Prime], p ∈ ({2, 3, 5} : Finset ℕ) →
      ∀ (P : Subgroup H), IsPGroup p P → ∃ x : A5, ∀ a ∈ P, φ a = x.1⁻¹ * a.1 * x.1 := fun p _ hpM P hP => by
    obtain ⟨x₀, hx₀⟩ := hNoPrime p hpM
    let stab : Subgroup K := MulAction.stabilizer K x₀
    have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K x₀
    obtain ⟨Q₀⟩ := Sylow.nonempty (p := p) (G := stab)
    let Q : Subgroup K := Q₀.toSubgroup.map stab.subtype
    have hQc : Nat.card Q = p ^ Nat.factorization (Nat.card K) p := by
      rw [Subgroup.card_map_of_injective stab.subtype_injective, Q₀.card_eq_multiplicity,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hOS,
        Nat.factorization_mul (Fintype.card_pos_iff.mpr ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩).ne' (Fintype.card_pos_iff.mpr ⟨1⟩).ne',
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hx₀, zero_add]
    let eHK : H ≃* K :=
      { toFun := fun a => ⟨⟨(a.1, φ a), (hφS a).symm⟩, ((hK0_iff (a.1, φ a)).mp (hφM a)).2⟩
        invFun := fun k => ⟨k.1.1.1, Subgroup.mem_map.mpr ⟨k.1.1, Subgroup.mem_map.mpr ⟨k.1, k.2, rfl⟩, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨⟨a, b⟩, hEqS⟩, hab⟩ => Subtype.ext <| Subtype.ext <| Prod.ext rfl <|
          ((hUniq ⟨a, Subgroup.mem_map.mpr ⟨(a, b), Subgroup.mem_map.mpr ⟨⟨(a, b), hEqS⟩, hab, rfl⟩, rfl⟩⟩).choose_spec.2 b
            (Subgroup.mem_map.mpr ⟨⟨(a, b), hEqS⟩, hab, rfl⟩)).symm
        map_mul' := fun a b => Subtype.ext <| Subtype.ext <| Prod.ext rfl (map_mul φ a b) }
    obtain ⟨R, hPR⟩ := (hP.map eHK.toMonoidHom).exists_le_sylow
    obtain ⟨Qsy, hQQ⟩ := (Q₀.isPGroup.map stab.subtype).exists_le_sylow
    have hQeq : Q = Qsy.toSubgroup := Subgroup.eq_of_le_of_card_ge hQQ (by rw [hQc, Qsy.card_eq_multiplicity])
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K Qsy R
    refine ⟨k • x₀, fun a ha => ?_⟩
    have hInR : eHK a ∈ R.toSubgroup := hPR (Subgroup.mem_map.mpr ⟨a, ha, rfl⟩)
    rw [← hk] at hInR; rcases hInR with ⟨q, hq, hqEq⟩
    have hInQ : k⁻¹ * eHK a * k ∈ Q := hQeq.symm ▸ (by
      have hqEq' : k * q * k⁻¹ = eHK a := hqEq
      have : q = k⁻¹ * eHK a * k := by calc q = k⁻¹ * (k * q * k⁻¹) * k := by group
        _ = k⁻¹ * eHK a * k := by rw [hqEq']
      exact this ▸ hq)
    rcases Subgroup.mem_map.mp hInQ with ⟨q', _, hq'⟩
    have hFixX : (eHK a) • (k • x₀) = k • x₀ := by
      simpa [← mul_smul, mul_assoc] using congrArg (fun z : A5 => k • z) (show (k⁻¹ * eHK a * k) • x₀ = x₀ from hq' ▸ q'.2)
    have hPerm : a.1 * (k • x₀).1 * (φ a)⁻¹ = (k • x₀).1 := congrArg Subtype.val hFixX
    calc φ a = ((k • x₀).1)⁻¹ * (a.1 * (k • x₀).1 * (φ a)⁻¹) * (φ a) := by rw [hPerm]; group
      _ = ((k • x₀).1)⁻¹ * a.1 * (k • x₀).1 := by group
  have hContra : ∀ x : A5, (∀ a : H, φ a = x.1⁻¹ * a.1 * x.1) → False := fun x hx => by
    obtain ⟨⟨⟨⟨a, b⟩, hEqS⟩, hab⟩, hk⟩ := hNoFix x
    have hab0 : (a, b) ∈ K0 := Subgroup.mem_map.mpr ⟨⟨(a, b), hEqS⟩, hab, rfl⟩
    have ha : a ∈ H := Subgroup.mem_map.mpr ⟨(a, b), hab0, rfl⟩
    have hb : b = φ ⟨a, ha⟩ := (hUniq ⟨a, ha⟩).choose_spec.2 b hab0
    exact hk (Subtype.ext (by change a * x.1 * b⁻¹ = x.1; rw [hb, hx ⟨a, ha⟩]; group))
  -- Step 4: Classify `(|H|, |H ∩ A₅|)` into the 4 algebraic cases!
  let HA : Subgroup A5 := subA5 H
  have hHdvd : Fintype.card H ∣ 120 := by rw [← card_S5, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card H
  have hNotPP : ∀ (p k : ℕ), p.Prime → p ∈ ({2, 3, 5} : Finset ℕ) → Fintype.card H ≠ p ^ k := fun p k hp hpM hC => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := hSylowFix p hpM ⊤ (IsPGroup.of_card (n := k) (by rw [Subgroup.card_top, Nat.card_eq_fintype_card, hC]))
    exact hContra x (fun a => hx a trivial)
  have hH2HA : Fintype.card H = Fintype.card HA ∨ Fintype.card H = 2 * Fintype.card HA := by
    let sgnH : H →* ℤˣ := Equiv.Perm.sign.comp H.subtype
    have hKC : Fintype.card sgnH.ker = Fintype.card HA := Fintype.card_congr
      ⟨fun g => ⟨⟨g.1.1, Equiv.Perm.mem_alternatingGroup.mpr g.2⟩, g.1.2⟩, fun g => ⟨⟨g.1.1, g.2⟩, Equiv.Perm.mem_alternatingGroup.mp g.1.2⟩, fun _ => rfl, fun _ => rfl⟩
    have hMul := sgnH.ker.index_mul_card; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hKC] at hMul
    have hIdx : sgnH.ker.index ∣ 2 := by rw [Subgroup.index_ker]; simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card sgnH.range
    rcases (Nat.dvd_prime Nat.prime_two).mp hIdx with h1 | h2
    · left; rw [h1, one_mul] at hMul; exact hMul.symm
    · right; rw [h2] at hMul; exact hMul.symm
  have hFour : Fintype.card HA = 60 ∨ Fintype.card HA = 12 ∨ (Fintype.card H = 10 ∨ Fintype.card H = 20) ∨
      (Fintype.card H = 6 ∨ (Fintype.card H = 12 ∧ Fintype.card HA = 6)) := by
    by_cases hTop : HA = ⊤
    · exact Or.inl (by rw [← Nat.card_eq_fintype_card, hTop, Subgroup.card_top, Nat.card_eq_fintype_card, card_A5])
    · exact Or.inr (h_card_cases_S5 hHdvd (a5_proper_subgroup_card_le_12 hTop) hH2HA
        (hNotPP 2 0 Nat.prime_two (by decide)) (hNotPP 2 1 Nat.prime_two (by decide))
        (hNotPP 3 1 Nat.prime_three (by decide)) (hNotPP 2 2 Nat.prime_two (by decide))
        (hNotPP 5 1 Nat.prime_five (by decide)) (hNotPP 2 3 Nat.prime_two (by decide))
        (Fintype.card_pos_iff.mpr ⟨1⟩))
  rcases hFour with hHA60 | hHA12 | h1020 | h612
  · -- **Case 1: `|H ∩ A₅| = 60` (`A₅ ≤ H`, i.e., `H = A₅` or `S₅`).**
    have hA5leH : A5 ≤ H := fun g hg => by
      have hTop : HA = ⊤ := Subgroup.eq_top_of_card_eq HA (by rw [Nat.card_eq_fintype_card, hHA60, Nat.card_eq_fintype_card, card_A5])
      exact (show (⟨g, hg⟩ : A5) ∈ HA by rw [hTop]; trivial)
    let ψF : A5 →* A5 := ⟨⟨fun g => ⟨φ ⟨g.1, hA5leH g.2⟩, Equiv.Perm.mem_alternatingGroup.mpr ((hφS _).trans (Equiv.Perm.mem_alternatingGroup.mp g.2))⟩, Subtype.ext (map_one φ)⟩,
      fun a b => Subtype.ext (map_mul φ ⟨a.1, hA5leH a.2⟩ ⟨b.1, hA5leH b.2⟩)⟩
    have hψI : Function.Injective ψF := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : H → S5) (hφI (show φ ⟨a.1, hA5leH a.2⟩ = φ ⟨b.1, hA5leH b.2⟩ from congrArg Subtype.val h)))
    obtain ⟨s, hs⟩ := a5_aut_eq_conj (MulEquiv.ofBijective ψF ⟨hψI, Finite.injective_iff_surjective.mp hψI⟩)
    have hφAll : ∀ a : H, φ a = s * a.1 * s⁻¹ := fun a => by
      have hComm : ∀ g : A5, (a.1⁻¹ * s⁻¹ * φ a * s) * g.1 = g.1 * (a.1⁻¹ * s⁻¹ * φ a * s) := fun g => by
        have hN : a.1 * g.1 * a.1⁻¹ ∈ A5 := by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp g.2]; simp
        have h1 : φ ⟨a.1 * g.1 * a.1⁻¹, hA5leH hN⟩ = s * (a.1 * g.1 * a.1⁻¹) * s⁻¹ := hs ⟨_, hN⟩
        have h2 : φ ⟨a.1 * g.1 * a.1⁻¹, hA5leH hN⟩ = φ a * (s * g.1 * s⁻¹) * (φ a)⁻¹ := by
          rw [show (⟨a.1 * g.1 * a.1⁻¹, hA5leH hN⟩ : H) = a * ⟨g.1, hA5leH g.2⟩ * a⁻¹ from Subtype.ext rfl, map_mul, map_mul, map_inv, show φ ⟨g.1, hA5leH g.2⟩ = s * g.1 * s⁻¹ from hs g]
        calc (a.1⁻¹ * s⁻¹ * φ a * s) * g.1 = a.1⁻¹ * s⁻¹ * (φ a * (s * g.1 * s⁻¹) * (φ a)⁻¹) * (φ a * s) := by group
          _ = a.1⁻¹ * s⁻¹ * (s * (a.1 * g.1 * a.1⁻¹) * s⁻¹) * (φ a * s) := by rw [← h2, h1]
          _ = g.1 * (a.1⁻¹ * s⁻¹ * φ a * s) := by group
      have hZ := s5_cent_A5 _
        (hComm ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩)
        (hComm ⟨finRotate 5, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩)
      calc φ a = s * a.1 * (a.1⁻¹ * s⁻¹ * φ a * s) * s⁻¹ := by group
        _ = s * a.1 * s⁻¹ := by rw [hZ, mul_one]
    by_cases hsE : Equiv.Perm.sign s = 1
    · exact hContra ⟨s⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_inv, hsE]; rfl⟩ (fun a => by simpa [inv_inv] using hφAll a)
    · have hRot : finRotate 5 ∈ A5 := by rw [Equiv.Perm.mem_alternatingGroup]; decide
      let r5 : H := ⟨finRotate 5, hA5leH hRot⟩; have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      have hr5Ord : orderOf r5 = 5 := by
        have h1 : orderOf (finRotate 5) = orderOf r5 := orderOf_injective H.subtype Subtype.coe_injective r5
        exact h1.symm.trans (orderOf_eq_prime (by decide) (by decide))
      obtain ⟨x, hx⟩ := hSylowFix 5 (by decide) (Subgroup.zpowers r5)
        (IsPGroup.of_card (by rw [Nat.card_zpowers, hr5Ord, pow_one]))
      have hEq := (hφAll r5).symm.trans (hx r5 (Subgroup.mem_zpowers r5))
      obtain ⟨k, hk⟩ := s5_cent_rot5 (x.1 * s) (by
        change (x.1 * s) * r5.1 = r5.1 * (x.1 * s)
        calc (x.1 * s) * r5.1 = x.1 * (s * r5.1 * s⁻¹) * s := by group
          _ = x.1 * (x.1⁻¹ * r5.1 * x.1) * s := by rw [hEq]
          _ = r5.1 * (x.1 * s) := by group)
      have hXS : Equiv.Perm.sign (x.1 * s) = 1 := by rw [hk, map_pow, Equiv.Perm.mem_alternatingGroup.mp hRot, one_pow]
      rw [map_mul, Equiv.Perm.mem_alternatingGroup.mp x.2, one_mul] at hXS; exact hsE hXS
  · -- **Case 2: `|H ∩ A₅| = 12` (`A₄` or `S₄`, with Klein-4 obstruction).**
    obtain ⟨i, hi⟩ := a5_subgroup_card_12_is_stab hHA12
    let φHA : Subgroup A5 :=
      { carrier := { g | ∃ a : HA, φ ⟨a.1.1, a.2⟩ = g.1 }
        one_mem' := ⟨1, map_one φ⟩
        mul_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by
          change φ (⟨a.1.1, a.2⟩ * ⟨b.1.1, b.2⟩) = x.1 * y.1; rw [map_mul, ha, hb]⟩
        inv_mem' := fun {x} ⟨a, ha⟩ => ⟨a⁻¹, by
          change φ (⟨a.1.1, a.2⟩ : H)⁻¹ = x.1⁻¹; rw [map_inv, ha]⟩ }
    have hφHAc : Fintype.card φHA = 12 := by
      rw [← hHA12]; exact (Fintype.card_congr (Equiv.ofBijective
        (fun a : HA => (⟨⟨φ ⟨a.1.1, a.2⟩, Equiv.Perm.mem_alternatingGroup.mpr ((hφS _).trans (Equiv.Perm.mem_alternatingGroup.mp a.1.2))⟩, ⟨a, rfl⟩⟩ : φHA))
        ⟨fun a b h => Subtype.ext <| Subtype.ext <| congrArg (Subtype.val : H → S5) <| hφI (show φ ⟨a.1.1, a.2⟩ = φ ⟨b.1.1, b.2⟩ from congrArg (fun u : φHA => u.1.1) h),
         fun x => by rcases x with ⟨_, a, ha⟩; exact ⟨a, Subtype.ext (Subtype.ext ha)⟩⟩)).symm
    obtain ⟨j, hj⟩ := a5_subgroup_card_12_is_stab hφHAc
    let u : S5 := Equiv.swap i 4; obtain ⟨v, hv⟩ := a5_transitive (u j) 4; let w : S5 := v.1 * u
    have huS : ∀ g : pointStabA5 4, u⁻¹ * g.1.1 * u ∈ H := fun g => by
      have hMemA : u⁻¹ * g.1.1 * u ∈ A5 := by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp g.1.2]; simp
      have hg4 : g.1.1 4 = 4 := g.2
      have hInStab : (⟨u⁻¹ * g.1.1 * u, hMemA⟩ : A5) ∈ pointStabA5 i := by
        change (Equiv.swap i 4)⁻¹ (g.1.1 (Equiv.swap i 4 i)) = i
        rw [Equiv.swap_apply_left, hg4]
        exact (perm_inv_apply_eq (Equiv.swap i 4)).mpr (Equiv.swap_apply_left i 4).symm
      exact (show (⟨u⁻¹ * g.1.1 * u, hMemA⟩ : A5) ∈ HA from hi.symm ▸ hInStab)
    have hwj : w j = 4 := hv
    let ψF : pointStabA5 4 →* pointStabA5 4 :=
      ⟨⟨fun g =>
        let a : H := ⟨u⁻¹ * g.1.1 * u, huS g⟩
        have haA : a.1 ∈ A5 := by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp g.1.2]; simp
        have hJ : (⟨φ a, Equiv.Perm.mem_alternatingGroup.mpr ((hφS a).trans (Equiv.Perm.mem_alternatingGroup.mp haA))⟩ : A5) ∈ pointStabA5 j := hj ▸ ⟨⟨⟨a.1, haA⟩, a.2⟩, rfl⟩
        ⟨⟨w * φ a * w⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, hφS a, Equiv.Perm.mem_alternatingGroup.mp haA]; simp⟩, by
          change w (φ a (w⁻¹ 4)) = 4; rw [show w⁻¹ 4 = j from (perm_inv_apply_eq w).mpr hwj.symm, hJ, hwj]⟩,
        Subtype.ext <| Subtype.ext <| by
          have h1 : (⟨u⁻¹ * (1 : pointStabA5 4).1.1 * u, huS 1⟩ : H) = 1 := Subtype.ext (by simp)
          change w * φ ⟨u⁻¹ * (1 : pointStabA5 4).1.1 * u, huS 1⟩ * w⁻¹ = 1; rw [h1, map_one]; group⟩,
      fun g₁ g₂ => Subtype.ext <| Subtype.ext <| by
        have hM : (⟨u⁻¹ * (g₁ * g₂).1.1 * u, huS (g₁ * g₂)⟩ : H) = ⟨u⁻¹ * g₁.1.1 * u, huS g₁⟩ * ⟨u⁻¹ * g₂.1.1 * u, huS g₂⟩ := Subtype.ext (by simp; group)
        change w * φ ⟨u⁻¹ * (g₁ * g₂).1.1 * u, huS (g₁ * g₂)⟩ * w⁻¹ =
          (w * φ ⟨u⁻¹ * g₁.1.1 * u, huS g₁⟩ * w⁻¹) * (w * φ ⟨u⁻¹ * g₂.1.1 * u, huS g₂⟩ * w⁻¹)
        rw [hM, map_mul]; group⟩
    have hψI : Function.Injective ψF := fun g₁ g₂ hEq => Subtype.ext <| Subtype.ext <| by
      have h0 : w * φ ⟨u⁻¹ * g₁.1.1 * u, huS g₁⟩ * w⁻¹ = w * φ ⟨u⁻¹ * g₂.1.1 * u, huS g₂⟩ * w⁻¹ :=
        congrArg (fun x : pointStabA5 4 => x.1.1) hEq
      have h1 : φ ⟨u⁻¹ * g₁.1.1 * u, huS g₁⟩ = φ ⟨u⁻¹ * g₂.1.1 * u, huS g₂⟩ := by
        calc φ ⟨u⁻¹ * g₁.1.1 * u, huS g₁⟩ = w⁻¹ * (w * φ ⟨u⁻¹ * g₁.1.1 * u, huS g₁⟩ * w⁻¹) * w := by group
          _ = w⁻¹ * (w * φ ⟨u⁻¹ * g₂.1.1 * u, huS g₂⟩ * w⁻¹) * w := by rw [h0]
          _ = φ ⟨u⁻¹ * g₂.1.1 * u, huS g₂⟩ := by group
      have h2 : u⁻¹ * g₁.1.1 * u = u⁻¹ * g₂.1.1 * u := congrArg (Subtype.val : H → S5) (hφI h1)
      calc g₁.1.1 = u * (u⁻¹ * g₁.1.1 * u) * u⁻¹ := by group
        _ = u * (u⁻¹ * g₂.1.1 * u) * u⁻¹ := by rw [h2]
        _ = g₂.1.1 := by group
    obtain ⟨s, hs4, hs⟩ := a4_aut_eq_conj (MulEquiv.ofBijective ψF ⟨hψI, Finite.injective_iff_surjective.mp hψI⟩)
    let s' : S5 := w⁻¹ * s * u
    have hφHA : ∀ a : H, a.1 ∈ A5 → φ a = s' * a.1 * s'⁻¹ := fun a haA => by
      have hai : a.1 i = i := (show (⟨a.1, haA⟩ : A5) ∈ pointStabA5 i from hi ▸ (show (⟨a.1, haA⟩ : A5) ∈ HA from a.2))
      let g : pointStabA5 4 := ⟨⟨u * a.1 * u⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp haA]; simp⟩,
        by change u (a.1 (u⁻¹ 4)) = 4; simp [u, hai]⟩
      have h1 := hs g; change w * φ ⟨u⁻¹ * g.1.1 * u, huS g⟩ * w⁻¹ = s * (u * a.1 * u⁻¹) * s⁻¹ at h1
      rw [show (⟨u⁻¹ * g.1.1 * u, huS g⟩ : H) = a from Subtype.ext (by dsimp only [g]; group)] at h1
      have h2 := congrArg (fun x => w⁻¹ * x * w) h1
      calc φ a = w⁻¹ * (w * φ a * w⁻¹) * w := by group
        _ = w⁻¹ * (s * (u * a.1 * u⁻¹) * s⁻¹) * w := h2
        _ = s' * a.1 * s'⁻¹ := by simp only [s']; group
    have hφAll : ∀ a : H, φ a = s' * a.1 * s'⁻¹ := fun a => by
      have haI : a.1 i = i := pointStabA5_inj <| by
        ext g
        have h1 : (⟨a.1⁻¹ * g.1 * a.1, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp g.2]; simp⟩ : A5) ∈ HA ↔ g ∈ HA :=
          ⟨fun hx => show g.1 ∈ H from by
              have hM : a.1 * (a.1⁻¹ * g.1 * a.1) * a.1⁻¹ ∈ H := H.mul_mem (H.mul_mem a.2 hx) (H.inv_mem a.2)
              simpa [mul_assoc] using hM,
           fun hx => show a.1⁻¹ * g.1 * a.1 ∈ H from H.mul_mem (H.mul_mem (H.inv_mem a.2) hx) a.2⟩
        rw [hi] at h1
        exact ⟨fun hga => h1.mp (by change a.1⁻¹ (g.1 (a.1 i)) = i; rw [hga, perm_inv_apply_self]),
          fun hgi => by
            have h2 : a.1⁻¹ (g.1 (a.1 i)) = i := h1.mpr hgi
            have h3 := congrArg a.1 h2
            rw [perm_apply_inv_self] at h3; exact h3⟩
      have hφaJ : (φ a) j = j := pointStabA5_inj <| by
        ext g
        have h1 : (⟨(φ a)⁻¹ * g.1 * φ a, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp g.2]; simp⟩ : A5) ∈ φHA ↔ g ∈ φHA :=
          ⟨fun hx => by
            rcases hx with ⟨b, hb⟩
            refine ⟨⟨⟨a.1 * b.1.1 * a.1⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp b.1.2]; simp⟩,
              H.mul_mem (H.mul_mem a.2 b.2) (H.inv_mem a.2)⟩, ?_⟩
            have hEqH : (⟨a.1 * b.1.1 * a.1⁻¹, H.mul_mem (H.mul_mem a.2 b.2) (H.inv_mem a.2)⟩ : H) = a * ⟨b.1.1, b.2⟩ * a⁻¹ := Subtype.ext rfl
            calc φ ⟨a.1 * b.1.1 * a.1⁻¹, _⟩ = φ (a * ⟨b.1.1, b.2⟩ * a⁻¹) := congrArg φ hEqH
              _ = φ a * φ ⟨b.1.1, b.2⟩ * (φ a)⁻¹ := by rw [map_mul, map_mul, map_inv]
              _ = φ a * ((φ a)⁻¹ * g.1 * φ a) * (φ a)⁻¹ := by rw [hb]
              _ = g.1 := by group,
           fun hx => by
            rcases hx with ⟨b, hb⟩
            refine ⟨⟨⟨a.1⁻¹ * b.1.1 * a.1, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp b.1.2]; simp⟩,
              H.mul_mem (H.mul_mem (H.inv_mem a.2) b.2) a.2⟩, ?_⟩
            have hEqH : (⟨a.1⁻¹ * b.1.1 * a.1, H.mul_mem (H.mul_mem (H.inv_mem a.2) b.2) a.2⟩ : H) = a⁻¹ * ⟨b.1.1, b.2⟩ * a := Subtype.ext rfl
            calc φ ⟨a.1⁻¹ * b.1.1 * a.1, _⟩ = φ (a⁻¹ * ⟨b.1.1, b.2⟩ * a) := congrArg φ hEqH
              _ = (φ a)⁻¹ * φ ⟨b.1.1, b.2⟩ * φ a := by rw [map_mul, map_mul, map_inv]
              _ = (φ a)⁻¹ * g.1 * φ a := by rw [hb]⟩
        rw [hj] at h1
        exact ⟨fun hga => h1.mp (by change (φ a)⁻¹ (g.1 (φ a j)) = j; rw [hga, perm_inv_apply_self]),
          fun hgj => by
            have h2 : (φ a)⁻¹ (g.1 (φ a j)) = j := h1.mpr hgj
            have h3 := congrArg (φ a) h2
            rw [perm_apply_inv_self] at h3; exact h3⟩
      let z : S5 := u * (a.1⁻¹ * s'⁻¹ * φ a * s') * u⁻¹
      have hz4 : z 4 = 4 := by
        have hs'i : s' i = j := by
          change w⁻¹ (s (u i)) = j; rw [show u i = 4 by simp [u], hs4, (perm_inv_apply_eq w).mpr hwj.symm]
        change u (a.1⁻¹ (s'⁻¹ (φ a (s' (u⁻¹ 4))))) = 4
        rw [show u⁻¹ 4 = i by simp [u], hs'i, hφaJ, (perm_inv_apply_eq s').mpr hs'i.symm, (perm_inv_apply_eq a.1).mpr haI.symm]; simp [u]
      have hzC : ∀ g : pointStabA5 4, z * g.1.1 = g.1.1 * z := fun g => by
        let b : H := ⟨u⁻¹ * g.1.1 * u, huS g⟩
        have hbA : b.1 ∈ A5 := by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp g.1.2]; simp
        have h1 := hφHA (a * b * a⁻¹) (by rw [Equiv.Perm.mem_alternatingGroup, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp hbA]; simp)
        rw [map_mul, map_mul, map_inv, hφHA b hbA] at h1
        have h2 : (a.1⁻¹ * s'⁻¹ * φ a * s') * b.1 = b.1 * (a.1⁻¹ * s'⁻¹ * φ a * s') := by
          calc (a.1⁻¹ * s'⁻¹ * φ a * s') * b.1 = a.1⁻¹ * s'⁻¹ * (φ a * (s' * b.1 * s'⁻¹) * (φ a)⁻¹) * (φ a * s') := by group
            _ = a.1⁻¹ * s'⁻¹ * (s' * (a * b * a⁻¹).1 * s'⁻¹) * (φ a * s') := by rw [h1]
            _ = b.1 * (a.1⁻¹ * s'⁻¹ * φ a * s') := by simp [b]; group
        calc z * g.1.1 = u * ((a.1⁻¹ * s'⁻¹ * φ a * s') * b.1) * u⁻¹ := by simp [z, b]; group
          _ = u * (b.1 * (a.1⁻¹ * s'⁻¹ * φ a * s')) * u⁻¹ := by rw [h2]
          _ = g.1.1 * z := by simp [z, b]; group
      have hz1 : z = 1 := s5_cent_A4 z hz4
        (hzC ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, by change (Equiv.swap 0 1 * Equiv.swap 1 2 : S5) 4 = 4; decide⟩)
        (hzC ⟨⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, by change (Equiv.swap 1 2 * Equiv.swap 2 3 : S5) 4 = 4; decide⟩)
      have hz0 : a.1⁻¹ * s'⁻¹ * φ a * s' = 1 := by simpa [z, mul_assoc] using congrArg (fun x => u⁻¹ * x * u) hz1
      calc φ a = s' * a.1 * (a.1⁻¹ * s'⁻¹ * φ a * s') * s'⁻¹ := by group
        _ = s' * a.1 * s'⁻¹ := by rw [hz0, mul_one]
    by_cases hsE : Equiv.Perm.sign s' = 1
    · exact hContra ⟨s'⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_inv, hsE]; rfl⟩ (fun a => by simpa [inv_inv] using hφAll a)
    · let v1 : pointStabA5 4 := ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, by change (Equiv.swap 0 1 * Equiv.swap 2 3 : S5) 4 = 4; decide⟩
      let v2 : pointStabA5 4 := ⟨⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, by change (Equiv.swap 0 2 * Equiv.swap 1 3 : S5) 4 = 4; decide⟩
      let b1 : H := ⟨u⁻¹ * v1.1.1 * u, huS v1⟩; let b2 : H := ⟨u⁻¹ * v2.1.1 * u, huS v2⟩
      have hb1sq : b1 * b1 = 1 := Subtype.ext (by
        have hsq : v1.1.1 * v1.1.1 = 1 := by decide
        change (u⁻¹ * v1.1.1 * u) * (u⁻¹ * v1.1.1 * u) = 1
        calc (u⁻¹ * v1.1.1 * u) * (u⁻¹ * v1.1.1 * u) = u⁻¹ * (v1.1.1 * v1.1.1) * u := by group
          _ = 1 := by rw [hsq]; group)
      have hb2sq : b2 * b2 = 1 := Subtype.ext (by
        have hsq : v2.1.1 * v2.1.1 = 1 := by decide
        change (u⁻¹ * v2.1.1 * u) * (u⁻¹ * v2.1.1 * u) = 1
        calc (u⁻¹ * v2.1.1 * u) * (u⁻¹ * v2.1.1 * u) = u⁻¹ * (v2.1.1 * v2.1.1) * u := by group
          _ = 1 := by rw [hsq]; group)
      have hb12 : b1 * b2 = b2 * b1 := Subtype.ext (by
        have hc : v1.1.1 * v2.1.1 = v2.1.1 * v1.1.1 := by decide
        change (u⁻¹ * v1.1.1 * u) * (u⁻¹ * v2.1.1 * u) = (u⁻¹ * v2.1.1 * u) * (u⁻¹ * v1.1.1 * u)
        calc (u⁻¹ * v1.1.1 * u) * (u⁻¹ * v2.1.1 * u) = u⁻¹ * (v1.1.1 * v2.1.1) * u := by group
          _ = u⁻¹ * (v2.1.1 * v1.1.1) * u := by rw [hc]
          _ = (u⁻¹ * v2.1.1 * u) * (u⁻¹ * v1.1.1 * u) := by group)
      have hb1inv : b1⁻¹ = b1 := inv_eq_of_mul_eq_one_right hb1sq
      have hb2inv : b2⁻¹ = b2 := inv_eq_of_mul_eq_one_right hb2sq
      let V4 : Subgroup H := Subgroup.closure ({b1, b2} : Set H)
      have hV4c : Nat.card V4 = 4 := by
        have hSub : ∀ g ∈ V4, g = 1 ∨ g = b1 ∨ g = b2 ∨ g = b1 * b2 := fun g hg =>
          Subgroup.closure_induction
            (by rintro _ (rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)))
            (Or.inl rfl)
            (by rintro _ _ _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
                · exact Or.inl (by simp)
                · exact Or.inr (Or.inl (by simp))
                · exact Or.inr (Or.inr (Or.inl (by simp)))
                · exact Or.inr (Or.inr (Or.inr (by simp)))
                · exact Or.inr (Or.inl (by simp))
                · exact Or.inl hb1sq
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, hb1sq, one_mul])))
                · exact Or.inr (Or.inr (Or.inl (by simp)))
                · exact Or.inr (Or.inr (Or.inr hb12.symm))
                · exact Or.inl hb2sq
                · exact Or.inr (Or.inl (by rw [← mul_assoc, ← hb12, mul_assoc, hb2sq, mul_one]))
                · exact Or.inr (Or.inr (Or.inr (by simp)))
                · exact Or.inr (Or.inr (Or.inl (by rw [mul_assoc, hb12.symm, ← mul_assoc, hb1sq, one_mul])))
                · exact Or.inr (Or.inl (by rw [mul_assoc, hb2sq, mul_one]))
                · exact Or.inl (by rw [mul_assoc, ← mul_assoc b2 b1 b2, ← hb12, mul_assoc b1 b2 b2, hb2sq, mul_one, hb1sq]))
            (by rintro _ _ (rfl | rfl | rfl | rfl)
                · exact Or.inl (by simp)
                · exact Or.inr (Or.inl hb1inv)
                · exact Or.inr (Or.inr (Or.inl hb2inv))
                · exact Or.inr (Or.inr (Or.inr (by rw [mul_inv_rev, hb2inv, hb1inv, hb12])))) hg
        have hImg : (Finset.univ : Finset V4).image Subtype.val = {1, b1, b2, b1 * b2} := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨⟨_, hx⟩, rfl⟩ => hSub _ hx, ?_⟩
          rintro (rfl | rfl | rfl | rfl)
          · exact ⟨⟨1, one_mem _⟩, rfl⟩
          · exact ⟨⟨b1, Subgroup.subset_closure (by simp)⟩, rfl⟩
          · exact ⟨⟨b2, Subgroup.subset_closure (by simp)⟩, rfl⟩
          · exact ⟨⟨b1 * b2, mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))⟩, rfl⟩
        have hC4 : ({1, b1, b2, b1 * b2} : Finset H).card = 4 := by
          have hNE : ∀ x y : S5, x ≠ y → u⁻¹ * x * u ≠ u⁻¹ * y * u := fun x y hxy hEq =>
            hxy (by simpa [mul_assoc] using congrArg (fun z => u * z * u⁻¹) hEq)
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · intro h; simp only [Finset.mem_singleton] at h; exact hNE v2.1.1 (v1.1.1 * v2.1.1) (by decide) (by simpa [b1, b2, mul_assoc] using congrArg Subtype.val h)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with h | h
            · exact hNE v1.1.1 v2.1.1 (by decide) (congrArg Subtype.val h)
            · exact hNE v1.1.1 (v1.1.1 * v2.1.1) (by decide) (by simpa [b1, b2, mul_assoc] using congrArg Subtype.val h)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with h | h | h
            · exact hNE 1 v1.1.1 (by decide) (by simpa [b1] using congrArg Subtype.val h)
            · exact hNE 1 v2.1.1 (by decide) (by simpa [b2] using congrArg Subtype.val h)
            · exact hNE 1 (v1.1.1 * v2.1.1) (by decide) (by simpa [b1, b2, mul_assoc] using congrArg Subtype.val h)
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ Subtype.val_injective, hImg, hC4]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨x, hx⟩ := hSylowFix 2 (by decide) V4 (IsPGroup.of_card (n := 2) (by rw [hV4c]; norm_num))
      have hSgnY := s5_cent_V4_even (u * (x.1 * s') * u⁻¹)
        (by have hEq1 := (hφAll b1).symm.trans (hx b1 (Subgroup.subset_closure (by simp)))
            calc (u * (x.1 * s') * u⁻¹) * v1.1.1 = u * x.1 * (s' * b1.1 * s'⁻¹) * s' * u⁻¹ := by simp [b1]; group
              _ = u * x.1 * (x.1⁻¹ * b1.1 * x.1) * s' * u⁻¹ := by rw [hEq1]
              _ = v1.1.1 * (u * (x.1 * s') * u⁻¹) := by simp [b1]; group)
        (by have hEq2 := (hφAll b2).symm.trans (hx b2 (Subgroup.subset_closure (by simp)))
            calc (u * (x.1 * s') * u⁻¹) * v2.1.1 = u * x.1 * (s' * b2.1 * s'⁻¹) * s' * u⁻¹ := by simp [b2]; group
              _ = u * x.1 * (x.1⁻¹ * b2.1 * x.1) * s' * u⁻¹ := by rw [hEq2]
              _ = v2.1.1 * (u * (x.1 * s') * u⁻¹) := by simp [b2]; group)
      simp only [map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp x.2] at hSgnY
      exact hsE (by calc Equiv.Perm.sign s' = (Equiv.Perm.sign u)⁻¹ * (Equiv.Perm.sign u * (1 * Equiv.Perm.sign s') * (Equiv.Perm.sign u)⁻¹) * Equiv.Perm.sign u := by group
        _ = 1 := by rw [hSgnY]; group)
  · exact hol_case_10_20 H φ hSylowFix hContra h1020
  · exact hol_case_6_12 H φ hφS hSylowFix hContra h612

open scoped Classical in
/-- **Finite `Hol(A₅)` Affine-Orbit Dichotomy (`17c-three-arm-encodings.md` §3, `17c_a5_affine.py`):**
Every equal-parity subgroup `K ≤ S₅ × S₅` acting affinely on `A₅` by `(a, b) • x = a * x * b⁻¹`
either fixes an element of `A₅` OR has a prime `p ∈ {2, 3, 5}` dividing every orbit length. -/
theorem a5_holomorph_orbit_dichotomy (K : Subgroup (S5 × S5))
    (hPar : ∀ k ∈ K, Equiv.Perm.sign k.1 = Equiv.Perm.sign k.2) :
    (∃ x : A5, ∀ k : K, (affineActionOfParity hPar).smul k x = x) ∨
      (∃ p ∈ ({2, 3, 5} : Finset ℕ),
        ∀ x : A5, p ∣ Fintype.card (@MulAction.orbit K A5 (affineActionOfParity hPar).toSMul x)) := by
  let K' : Subgroup EvenPairS5 := K.comap EvenPairS5.subtype
  rcases a5_holomorph_orbit_dichotomy_evenPair K' with ⟨x, hx⟩ | ⟨p, hpMem, hDiv⟩
  · left; exact ⟨x, fun k => hx ⟨⟨k.1, hPar k.1 k.2⟩, k.2⟩⟩
  · right; refine ⟨p, hpMem, fun x => ?_⟩
    rw [Fintype.card_congr (show @MulAction.orbit K A5 (affineActionOfParity hPar).toSMul x ≃ MulAction.orbit K' x from
      ⟨fun ⟨y, hy⟩ => ⟨y, by rcases hy with ⟨k, rfl⟩; exact ⟨⟨⟨k.1, hPar k.1 k.2⟩, k.2⟩, rfl⟩⟩,
       fun ⟨y, hy⟩ => ⟨y, by rcases hy with ⟨k, rfl⟩; exact ⟨⟨k.1.1, k.2⟩, rfl⟩⟩,
       fun _ => rfl, fun _ => rfl⟩)]
    exact hDiv x

private noncomputable def affineLinkA5 (o_i o_j : A5) (α : MulAut A5) : EvenPairS5 :=
  ⟨(o_j.1 * (a5_aut_eq_conj α).choose * o_i.1⁻¹, (a5_aut_eq_conj α).choose), by
    change Equiv.Perm.sign _ = Equiv.Perm.sign _
    simp [map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp o_i.2, Equiv.Perm.mem_alternatingGroup.mp o_j.2]⟩

private lemma affineLinkA5_smul (o_i o_j : A5) (α : MulAut A5) (x : A5) :
    affineLinkA5 o_i o_j α • x = o_j * α (o_i⁻¹ * x) := Subtype.ext <| by
  change (o_j.1 * (a5_aut_eq_conj α).choose * o_i.1⁻¹) * x.1 * ((a5_aut_eq_conj α).choose)⁻¹ = o_j.1 * (α (o_i⁻¹ * x)).1
  rw [(a5_aut_eq_conj α).choose_spec (o_i⁻¹ * x)]; simp [mul_assoc]

private noncomputable def blockLinksA5 (o : Fin 3 → A5) : SimpleCubeBlocks A5 → List (Fin 3 × Fin 3 × EvenPairS5)
  | .all3 α₁ α₂ => [(0, 1, affineLinkA5 (o 0) (o 1) α₁), (0, 2, affineLinkA5 (o 0) (o 2) α₂)]
  | .pair01 α => [(0, 1, affineLinkA5 (o 0) (o 1) α)] | .pair02 α => [(0, 2, affineLinkA5 (o 0) (o 2) α)]
  | .pair12 α => [(1, 2, affineLinkA5 (o 1) (o 2) α)] | .discrete => []

private lemma mem_blockLinksA5_iff (o : Fin 3 → A5) (B : SimpleCubeBlocks A5) (x : Fin 3 → A5) :
    (∀ e ∈ blockLinksA5 o B, x e.2.1 = e.2.2 • x e.1) ↔ B.mem ((o 0)⁻¹ * x 0, (o 1)⁻¹ * x 1, (o 2)⁻¹ * x 2) := by
  cases B with
  | all3 α₁ α₂ =>
    simp only [blockLinksA5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SimpleCubeBlocks.mem, affineLinkA5_smul]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [h1]; group, by rw [h2]; group⟩, fun ⟨h1, h2⟩ => ⟨by rw [← h1]; group, by rw [← h2]; group⟩⟩
  | pair01 α => simp only [blockLinksA5, List.mem_singleton, forall_eq, SimpleCubeBlocks.mem, affineLinkA5_smul]; exact ⟨fun h => by rw [h]; group, fun h => by rw [← h]; group⟩
  | pair02 α => simp only [blockLinksA5, List.mem_singleton, forall_eq, SimpleCubeBlocks.mem, affineLinkA5_smul]; exact ⟨fun h => by rw [h]; group, fun h => by rw [← h]; group⟩
  | pair12 α => simp only [blockLinksA5, List.mem_singleton, forall_eq, SimpleCubeBlocks.mem, affineLinkA5_smul]; exact ⟨fun h => by rw [h]; group, fun h => by rw [← h]; group⟩
  | discrete => simp [blockLinksA5, SimpleCubeBlocks.mem]

/-- **Main Theorem (`17c-three-arm-encodings.md`, Full-Projection `A₅` Obstruction):**
Any invertible separate-hub 3-arm `A₅` separating twin whose left and right hub differences
project onto `A₅` on every arm implies a rational cyclic permutation twin of prime width
`p ∈ {2, 3, 5}` (and a complex dimension-1 character twin). -/
theorem fullProjectionA5_implies_cyclic_perm_twin {armLen : Fin 3 → ℕ}
    {W K : Type} (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → A5) (hInt : RespectsIntervals P h)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1)) (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (hSurjU : ∀ a : Fin 3, Function.Surjective (fun u : srcSubgroup P h o => u.1 a))
    (hSurjV : ∀ a : Fin 3, Function.Surjective (fun v : snkSubgroup P h r => v.1 a))
    (ρ : (∀ _ : Fin 3, A5) →* Equiv.Perm W) (L₀ L₁ : W) (R₀ R₁ : W → K)
    (hSrc : ∀ s ∈ P.srcPrems, ρ (cutElem h s) L₁ = L₀)
    (hSnk : ∀ t ∈ P.snkPrems, ∀ w : W, R₀ (ρ (cutElem h t) w) = R₁ w)
    (hSep : R₀ L₀ ≠ R₁ L₁) :
    ∃ p ∈ ({2, 3, 5} : Finset ℕ),
      TwinLE ℚ (multiArmThetaInc 3 armLen) P.toPremSet p ∧
      TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 1 := by
  classical
  have hDisj := threeArm_inv_sep_implies_cosets_disjoint P h o r ho hr ρ L₀ L₁ R₀ R₁ hSrc hSnk hSep
  let toCube : (Fin 3 → A5) ≃* (A5 × A5 × A5) :=
    ⟨⟨fun f => (f 0, f 1, f 2), fun ⟨a, b, c⟩ => ![a, b, c], fun f => by funext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ => rfl⟩, fun _ _ => rfl⟩
  have hNonAb : ¬ ∀ a b : A5, a * b = b * a := fun hC => by
    have hEq := congrArg Subtype.val (hC ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
      ⟨finRotate 5, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩)
    revert hEq; decide
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨BU, hBU⟩ := simple_cube_subdirect_blocks hNonAb ((srcSubgroup P h o).map toCube.toMonoidHom)
    (fun g => by obtain ⟨⟨u, hu⟩, rfl⟩ := hSurjU 0 g; exact ⟨⟨toCube u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩, rfl⟩)
    (fun g => by obtain ⟨⟨u, hu⟩, rfl⟩ := hSurjU 1 g; exact ⟨⟨toCube u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩, rfl⟩)
    (fun g => by obtain ⟨⟨u, hu⟩, rfl⟩ := hSurjU 2 g; exact ⟨⟨toCube u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩, rfl⟩)
  obtain ⟨BV, hBV⟩ := simple_cube_subdirect_blocks hNonAb ((snkSubgroup P h r).map toCube.toMonoidHom)
    (fun g => by obtain ⟨⟨v, hv⟩, rfl⟩ := hSurjV 0 g; exact ⟨⟨toCube v, Subgroup.mem_map.mpr ⟨v, hv, rfl⟩⟩, rfl⟩)
    (fun g => by obtain ⟨⟨v, hv⟩, rfl⟩ := hSurjV 1 g; exact ⟨⟨toCube v, Subgroup.mem_map.mpr ⟨v, hv, rfl⟩⟩, rfl⟩)
    (fun g => by obtain ⟨⟨v, hv⟩, rfl⟩ := hSurjV 2 g; exact ⟨⟨toCube v, Subgroup.mem_map.mpr ⟨v, hv, rfl⟩⟩, rfl⟩)
  let linksU := blockLinksA5 (cutElem h o) BU; let linksV := blockLinksA5 (cutElem h r) BV
  have hMemU : ∀ x : Fin 3 → A5, (∀ e ∈ linksU, x e.2.1 = e.2.2 • x e.1) ↔ x ∈ leftCosetSet (cutElem h o) (srcSubgroup P h o) := fun x => by
    rw [mem_blockLinksA5_iff, ← hBU]
    exact ⟨fun hx => by
        rcases Subgroup.mem_map.mp hx with ⟨u, hu, huEq⟩
        have hEq : (cutElem h o)⁻¹ * x = u := toCube.injective huEq.symm
        change (cutElem h o)⁻¹ * x ∈ srcSubgroup P h o; rwa [hEq],
      fun hx => Subgroup.mem_map.mpr ⟨(cutElem h o)⁻¹ * x, hx, rfl⟩⟩
  have hMemV : ∀ x : Fin 3 → A5, (∀ e ∈ linksV, x e.2.1 = e.2.2 • x e.1) ↔ x ∈ leftCosetSet (cutElem h r) (snkSubgroup P h r) := fun x => by
    rw [mem_blockLinksA5_iff, ← hBV]
    exact ⟨fun hx => by
        rcases Subgroup.mem_map.mp hx with ⟨v, hv, hvEq⟩
        have hEq : (cutElem h r)⁻¹ * x = v := toCube.injective hvEq.symm
        change (cutElem h r)⁻¹ * x ∈ snkSubgroup P h r; rwa [hEq],
      fun hx => Subgroup.mem_map.mpr ⟨(cutElem h r)⁻¹ * x, hx, rfl⟩⟩
  have hNoCompat : ¬ ∃ x : Fin 3 → A5, ∀ e ∈ linksU ++ linksV, x e.2.1 = e.2.2 • x e.1 := fun ⟨x, hx⟩ =>
    Set.disjoint_left.mp hDisj ((hMemU x).mp fun e he => hx e (List.mem_append_left _ he))
      ((hMemV x).mp fun e he => hx e (List.mem_append_right _ he))
  obtain ⟨v, hvNoFix⟩ : ∃ v : Fin 3, ¬ ∃ g : A5, ∀ k ∈ holSubgroup (linksU ++ linksV) v, k • g = g := by
    by_contra hAll; push Not at hAll; exact hNoCompat ((links_compatible_iff_forall_hol_fixed (linksU ++ linksV)).mpr hAll)
  let HolV := holSubgroup (linksU ++ linksV) v
  rcases (a5_holomorph_orbit_dichotomy_evenPair HolV).resolve_left
      (fun ⟨x, hx⟩ => hvNoFix ⟨x, fun k hk => hx ⟨k, hk⟩⟩) with ⟨p, hpMem, hDivHol⟩
  have : Fact p.Prime := ⟨by simp only [Finset.mem_insert, Finset.mem_singleton] at hpMem; rcases hpMem with rfl | rfl | rfl; exact Nat.prime_two; exact Nat.prime_three; exact Nat.prime_five⟩
  obtain ⟨hRat, hChar⟩ := affineHolonomy_primeDivOrbits_implies_cyclicTwin P h hInt o r ho hr
    linksU linksV (fun s hs => (hMemU _).mpr (cutElem_mem_srcCoset hs)) (fun t ht => (hMemV _).mpr (cutElem_mem_snkCoset ht)) v p hDivHol
  obtain ⟨ζ, hζp, hζne⟩ := exists_complex_primRoot_235 hpMem
  exact ⟨p, hpMem, hRat, hChar ℂ ζ hζp hζne⟩

end A5HolomorphDichotomy

/-! ==========================================================================
## Part 4 — Concrete `Θ(4,4,4)` Width-5 `A₅` Twin, Width-2 Swap Replacement,
##          & All Four Compatible Mixed Scopes
========================================================================== -/

section Theta444Concrete

abbrev theta444ArmLen : Fin 3 → ℕ := fun _ => 3
abbrev theta444Inc := multiArmThetaInc 3 theta444ArmLen

def theta444SrcPrems : Finset (∀ _ : Fin 3, Fin 4) := Finset.univ.image fun j : Fin 4 => fun _ => j
def theta444SnkPrems : Finset (∀ _ : Fin 3, Fin 4) :=
  Finset.univ.image fun j : Fin 4 => ![j, ⟨j.val ^^^ 1, by fin_cases j <;> decide⟩, j]

def theta444Problem : MultiArmThetaProblem 3 theta444ArmLen where
  armLen_pos := fun _ => by simp [theta444ArmLen]
  intervals := ∅
  intervals_lt := fun _ h => False.elim (Finset.notMem_empty _ h)
  srcPrems := theta444SrcPrems
  snkPrems := theta444SnkPrems

def a5ElemA : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
def a5ElemB : Equiv.Perm (Fin 5) := finRotate 5

lemma a5ElemA_mem : a5ElemA ∈ A5 := by rw [Equiv.Perm.mem_alternatingGroup]; decide
lemma a5ElemB_mem : a5ElemB ∈ A5 := by rw [Equiv.Perm.mem_alternatingGroup]; decide

/-- `a = (0 1)(2 3)` and `b = (0 1 2 3 4)` generate all of `A₅`. -/
theorem a5_generated_by_ab :
    Subgroup.closure ({⟨a5ElemA, a5ElemA_mem⟩, ⟨a5ElemB, a5ElemB_mem⟩} : Set A5) = ⊤ := by
  classical
  let M := Subgroup.closure ({⟨a5ElemA, a5ElemA_mem⟩, ⟨a5ElemB, a5ElemB_mem⟩} : Set A5)
  by_contra hNe; have hLe12 := a5_proper_subgroup_card_le_12 hNe
  let aM : M := ⟨⟨a5ElemA, a5ElemA_mem⟩, Subgroup.subset_closure (by simp)⟩
  let bM : M := ⟨⟨a5ElemB, a5ElemB_mem⟩, Subgroup.subset_closure (by simp)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hOrdA : orderOf aM = 2 := by
    have h1 : orderOf aM.1 = orderOf aM := orderOf_injective M.subtype Subtype.coe_injective aM
    have h2 : orderOf aM.1.1 = orderOf aM.1 := orderOf_injective A5.subtype Subtype.coe_injective aM.1
    exact h1.symm.trans (h2.symm.trans (orderOf_eq_prime (by decide) (by decide)))
  have hOrdB : orderOf bM = 5 := by
    have h1 : orderOf bM.1 = orderOf bM := orderOf_injective M.subtype Subtype.coe_injective bM
    have h2 : orderOf bM.1.1 = orderOf bM.1 := orderOf_injective A5.subtype Subtype.coe_injective bM.1
    exact h1.symm.trans (h2.symm.trans (orderOf_eq_prime (by decide) (by decide)))
  have hOrdAB : orderOf (aM * bM) = 3 := by
    have h1 : orderOf (aM * bM).1 = orderOf (aM * bM) := orderOf_injective M.subtype Subtype.coe_injective (aM * bM)
    have h2 : orderOf (aM * bM).1.1 = orderOf (aM * bM).1 := orderOf_injective A5.subtype Subtype.coe_injective (aM * bM).1
    exact h1.symm.trans (h2.symm.trans (orderOf_eq_prime (by decide) (by decide)))
  have h2 : 2 ∣ Fintype.card M := (congrArg (· ∣ Fintype.card M) hOrdA).mp (orderOf_dvd_card (x := aM))
  have h5 : 5 ∣ Fintype.card M := (congrArg (· ∣ Fintype.card M) hOrdB).mp (orderOf_dvd_card (x := bM))
  have h3 : 3 ∣ Fintype.card M := (congrArg (· ∣ Fintype.card M) hOrdAB).mp (orderOf_dvd_card (x := aM * bM))
  have hPos : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨1⟩
  have hLe : Fintype.card M ≤ 12 := hLe12
  omega

def a5Gauge444 : Fin 4 → Equiv.Perm (Fin 5) := ![1, a5ElemA, a5ElemB, a5ElemA * a5ElemB]
def swapGauge444 : Fin 4 → Equiv.Perm (Fin 2) := ![1, Equiv.swap 0 1, 1, Equiv.swap 0 1]

def mkDiag444 (d : ℕ) (a : Equiv.Perm (Fin d)) (h : Fin 4 → Equiv.Perm (Fin d)) (m : Bool) :
    ∀ e : MultiArmSite 3 theta444ArmLen,
      HNTensorK ℚ (fun _ : MultiArmLeg 3 theta444ArmLen => Fin d) (theta444Inc e) :=
  if m then
    mkPermGaugeTN (K := ℚ) (D := fun _ => Fin d) (fun _ k => h k)
      (fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0)
      (fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0)
  else
    mkPermGaugeTN (K := ℚ) (D := fun _ => Fin d) (fun _ _ => 1)
      (fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0)
      (fun g => if g 0 = a⁻¹ (g 1) ∧ g 0 = g 2 then 1 else 0)

lemma mkDiag444_sep_agree (d : ℕ) (a : Equiv.Perm (Fin d)) (h : Fin 4 → Equiv.Perm (Fin d))
    (ha2 : a * a = 1) (h0 : h 0 = 1) (h1 : h 1 = a) (h3 : h 3 = a * h 2) :
    ∀ A ∈ theta444Problem.toPremSet,
      evalSubTNK theta444Inc (mkDiag444 d a h false) A (boundaryLegs theta444Inc A) =
      evalSubTNK theta444Inc (mkDiag444 d a h true) A (boundaryLegs theta444Inc A) := by
  have hXor : ∀ j : Fin 4, h ⟨j.val ^^^ 1, by fin_cases j <;> decide⟩ = a * h j := fun j => by
    fin_cases j
    · simp [h0, h1]
    · simp [h0, h1, ha2]
    · exact h3
    · simp [h3, ← mul_assoc, ha2]
  intro A hA
  simp only [MultiArmThetaProblem.toPremSet, theta444Problem, Finset.image_empty, Finset.empty_union,
    Finset.mem_union, Finset.mem_image, theta444SrcPrems, theta444SnkPrems] at hA
  rcases hA with ⟨_, ⟨j, _, rfl⟩, rfl⟩ | ⟨_, ⟨j, _, rfl⟩, rfl⟩
  · dsimp only [theta444Inc]; rw [boundaryLegs_multiSrcScope']; funext x; simp only [mkDiag444, Bool.false_eq_true, ↓reduceIte]
    rw [evalSubTNK_mkPermGaugeTN_src (D := fun _ => Fin d), evalSubTNK_mkPermGaugeTN_src (D := fun _ => Fin d)]
    simp only [inv_one, Equiv.Perm.one_apply, (h j)⁻¹.injective.eq_iff]
  · dsimp only [theta444Inc]; rw [boundaryLegs_multiSnkScope']; funext x; simp only [mkDiag444, Bool.false_eq_true, ↓reduceIte]
    rw [evalSubTNK_mkPermGaugeTN_snk (D := fun _ => Fin d), evalSubTNK_mkPermGaugeTN_snk (D := fun _ => Fin d)]
    let q : ∀ _ : Fin 3, Fin 4 := ![j, ⟨j.val ^^^ 1, by fin_cases j <;> decide⟩, j]
    have hE1 : ((h (q 0))⁻¹ (x ⟨⟨0, q 0⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩) =
        (h (q 1))⁻¹ (x ⟨⟨1, q 1⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩)) ↔
        (x ⟨⟨0, q 0⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩ =
         a⁻¹ (x ⟨⟨1, q 1⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩)) := by
      change ((h j)⁻¹ _ = (h ⟨j.val ^^^ 1, _⟩)⁻¹ _) ↔ _
      rw [hXor j, mul_inv_rev, Equiv.Perm.mul_apply, (h j)⁻¹.injective.eq_iff]
    have hE2 : ((h (q 0))⁻¹ (x ⟨⟨0, q 0⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩) =
        (h (q 2))⁻¹ (x ⟨⟨2, q 2⟩, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩⟩)) ↔
        (x ⟨⟨0, q 0⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩ =
         x ⟨⟨2, q 2⟩, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩⟩) := by
      change ((h j)⁻¹ _ = (h j)⁻¹ _) ↔ _
      exact (h j)⁻¹.injective.eq_iff
    simp only [inv_one, Equiv.Perm.one_apply]
    exact if_congr (and_congr hE1.symm hE2.symm) rfl rfl

lemma mkDiag444_full_targets (d : ℕ) (a : Equiv.Perm (Fin d)) (h : Fin 4 → Equiv.Perm (Fin d))
    (x : LegAssign (fun _ : MultiArmLeg 3 theta444ArmLen => Fin d) ∅) :
    evalFullTNK theta444Inc (mkDiag444 d a h false) ∅ x = ((Finset.univ.filter (fun j : Fin d => a j = j)).card : ℚ) ∧
      evalFullTNK theta444Inc (mkDiag444 d a h true) ∅ x = (d : ℚ) := by
  let diag : Fin d → (Fin 3 → Fin d) := fun j _ => j
  have hInj : Function.Injective diag := fun _ _ hij => congrFun hij 0
  constructor
  · dsimp only [theta444Inc]; simp only [mkDiag444, Bool.false_eq_true, ↓reduceIte]
    rw [evalFullTNK_mkPermGaugeTN (D := fun _ => Fin d), ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image diag))]
    · rw [Finset.sum_image (fun _ _ _ _ hEq => hInj hEq), Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by
        have hFix : (j = a⁻¹ j) ↔ (a j = j) :=
          ⟨fun h => (congrArg a h).trans (perm_apply_inv_self a j),
           fun h => (perm_inv_apply_self a j).symm.trans (congrArg (⇑a⁻¹) h)⟩
        dsimp only [diag]
        by_cases hj : a j = j
        · simp only [hFix, hj, and_self, ↓reduceIte, mul_one, Nat.cast_one]
        · simp only [hFix, hj, false_and, ↓reduceIte, mul_zero, Nat.cast_zero]
    · intro g _ hNot; by_cases h01 : g 0 = g 1 ∧ g 0 = g 2
      · exact absurd (Finset.mem_image.mpr ⟨g 0, Finset.mem_univ _, funext fun i => by fin_cases i; rfl; exact h01.1; exact h01.2⟩) hNot
      · simp [h01]
  · dsimp only [theta444Inc]; simp only [mkDiag444, ↓reduceIte]
    rw [evalFullTNK_mkPermGaugeTN (D := fun _ => Fin d), ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image diag))]
    · rw [Finset.sum_image (fun _ _ _ _ hEq => hInj hEq)]; simp [diag]
    · intro g _ hNot; by_cases h01 : g 0 = g 1 ∧ g 0 = g 2
      · exact absurd (Finset.mem_image.mpr ⟨g 0, Finset.mem_univ _, funext fun i => by fin_cases i; rfl; exact h01.1; exact h01.2⟩) hNot
      · simp [h01]

/-- **Concrete `Θ(4,4,4)` Width-5 `A₅` Twin (`17c-three-arm-encodings.md` §4):** targets `1 ≠ 5`. -/
theorem theta444_a5_dim5_twin :
    (∀ A ∈ theta444Problem.toPremSet,
      evalSubTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 false) A (boundaryLegs theta444Inc A) =
      evalSubTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 true) A (boundaryLegs theta444Inc A)) ∧
    (∀ x, evalFullTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 false) ∅ x = 1 ∧
          evalFullTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 true) ∅ x = 5) ∧
    TwinLE ℚ theta444Inc theta444Problem.toPremSet 5 := by
  have hAgr := mkDiag444_sep_agree 5 a5ElemA a5Gauge444 (by decide) rfl rfl rfl
  have hTgt : ∀ x, evalFullTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 false) ∅ x = 1 ∧
      evalFullTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 true) ∅ x = 5 := fun x => by
    obtain ⟨h0, h1⟩ := mkDiag444_full_targets 5 a5ElemA a5Gauge444 x
    rw [show (Finset.univ.filter (fun j : Fin 5 => a5ElemA j = j)).card = 1 by decide] at h0; exact ⟨by simpa using h0, by simpa using h1⟩
  refine ⟨hAgr, hTgt, fun _ => Fin 5, fun _ => inferInstance, fun _ => inferInstance, fun _ => by simp,
    mkDiag444 5 a5ElemA a5Gauge444 false, mkDiag444 5 a5ElemA a5Gauge444 true, hAgr, fun hEq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hTgt (fun l => False.elim (Finset.notMem_empty l.1 l.2))
  have h0 := congrFun hEq (fun l => False.elim (Finset.notMem_empty l.1 l.2)); rw [hf0, hf1] at h0; norm_num at h0

/-- **Concrete `Θ(4,4,4)` Width-2 Swap Replacement (`17c-three-arm-encodings.md` §4):** targets `0 ≠ 2`. -/
theorem theta444_swap_dim2_twin :
    (∀ A ∈ theta444Problem.toPremSet,
      evalSubTNK theta444Inc (mkDiag444 2 (Equiv.swap 0 1) swapGauge444 false) A (boundaryLegs theta444Inc A) =
      evalSubTNK theta444Inc (mkDiag444 2 (Equiv.swap 0 1) swapGauge444 true) A (boundaryLegs theta444Inc A)) ∧
    (∀ x, evalFullTNK theta444Inc (mkDiag444 2 (Equiv.swap 0 1) swapGauge444 false) ∅ x = 0 ∧
          evalFullTNK theta444Inc (mkDiag444 2 (Equiv.swap 0 1) swapGauge444 true) ∅ x = 2) ∧
    TwinLE ℚ theta444Inc theta444Problem.toPremSet 2 := by
  have hAgr := mkDiag444_sep_agree 2 (Equiv.swap 0 1) swapGauge444 (by decide) rfl rfl (by simp [swapGauge444])
  have hTgt : ∀ x, evalFullTNK theta444Inc (mkDiag444 2 (Equiv.swap 0 1) swapGauge444 false) ∅ x = 0 ∧
      evalFullTNK theta444Inc (mkDiag444 2 (Equiv.swap 0 1) swapGauge444 true) ∅ x = 2 := fun x => by
    obtain ⟨h0, h1⟩ := mkDiag444_full_targets 2 (Equiv.swap 0 1) swapGauge444 x
    rw [show (Finset.univ.filter (fun j : Fin 2 => Equiv.swap (0 : Fin 2) 1 j = j)).card = 0 by decide] at h0; exact ⟨by simpa using h0, by simpa using h1⟩
  refine ⟨hAgr, hTgt, fun _ => Fin 2, fun _ => inferInstance, fun _ => inferInstance, fun _ => by simp,
    mkDiag444 2 (Equiv.swap 0 1) swapGauge444 false, mkDiag444 2 (Equiv.swap 0 1) swapGauge444 true, hAgr, fun hEq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hTgt (fun l => False.elim (Finset.notMem_empty l.1 l.2))
  have h0 := congrFun hEq (fun l => False.elim (Finset.notMem_empty l.1 l.2)); rw [hf0, hf1] at h0; norm_num at h0

/-! ### All 126 Proper Connected Mixed Scopes & The 4 Compatible Ones -/

inductive ArmMode : Type | full | c01 | c02 | c03 | c12 | c13 | c23 deriving DecidableEq

def ArmMode.toFin : ArmMode → Fin 7 | .full => 0 | .c01 => 1 | .c02 => 2 | .c03 => 3 | .c12 => 4 | .c13 => 5 | .c23 => 6
def ArmMode.ofFin : Fin 7 → ArmMode | 0 => .full | 1 => .c01 | 2 => .c02 | 3 => .c03 | 4 => .c12 | 5 => .c13 | 6 => .c23

instance : Fintype ArmMode :=
  Fintype.ofEquiv (Fin 7) ⟨ArmMode.ofFin, ArmMode.toFin, fun x => by fin_cases x <;> rfl, fun m => by cases m <;> rfl⟩

def ArmMode.leftCut : ArmMode → Fin 4 | .full => 3 | .c01 => 0 | .c02 => 0 | .c03 => 0 | .c12 => 1 | .c13 => 1 | .c23 => 2
def ArmMode.rightCut : ArmMode → Fin 4 | .full => 0 | .c01 => 1 | .c02 => 2 | .c03 => 3 | .c12 => 2 | .c13 => 3 | .c23 => 3

def ArmMode.hasSite : ArmMode → Fin 3 → Bool
  | .full, _ => true
  | m, k => decide (k.val < m.leftCut.val ∨ m.rightCut.val ≤ k.val)

def mixedScope444 (mode : Fin 3 → ArmMode) : Finset (MultiArmSite 3 theta444ArmLen) :=
  insert .src (insert .snk (Finset.univ.biUnion fun a : Fin 3 =>
    (Finset.univ.filter fun k : Fin 3 => (mode a).hasSite k = true).image (.site a)))

def properMixedModes444 : Finset (Fin 3 → ArmMode) :=
  Finset.univ.filter fun mode => (∃ a : Fin 3, mode a = .full) ∧ (∃ a : Fin 3, mode a ≠ .full)

def compatMixedModes444 : Finset (Fin 3 → ArmMode) :=
  { ![.full, .c01, .full], ![.full, .c23, .full], ![.c01, .full, .c01], ![.c23, .full, .c23] }

lemma card_properMixedModes444 : properMixedModes444.card = 126 := by
  let All : Finset (Fin 3 → ArmMode) := Finset.univ
  let NoFull : Finset (Fin 3 → ArmMode) := All.filter fun m => ∀ a : Fin 3, m a ≠ .full
  let AllFull : Finset (Fin 3 → ArmMode) := {fun _ : Fin 3 => ArmMode.full}
  have hCardArm : Fintype.card ArmMode = 7 := by decide
  have hCardAll : All.card = 343 := by
    change Fintype.card (Fin 3 → ArmMode) = 343
    rw [Fintype.card_fun, hCardArm, Fintype.card_fin]; norm_num
  have hCardNoFull : NoFull.card = 216 := by
    have hEq : NoFull.card = Fintype.card (Fin 3 → {m : ArmMode // m ≠ .full}) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun ⟨m, hm⟩ a => ⟨m a, (Finset.mem_filter.mp hm).2 a⟩,
         fun f => ⟨fun a => (f a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (f a).2⟩⟩,
         fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    rw [hEq, Fintype.card_fun, Fintype.card_fin]
    have h6 : Fintype.card {m : ArmMode // m ≠ .full} = 6 := by decide
    rw [h6]; norm_num
  have hDisj1 : Disjoint NoFull AllFull := by
    rw [Finset.disjoint_singleton_right]
    intro h; exact (Finset.mem_filter.mp h).2 0 rfl
  have hDisj2 : Disjoint properMixedModes444 (NoFull ∪ AllFull) := by
    rw [Finset.disjoint_left]; intro m hm hU
    rcases Finset.mem_filter.mp hm with ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩
    rcases Finset.mem_union.mp hU with hN | hA
    · exact (Finset.mem_filter.mp hN).2 a ha
    · rw [Finset.mem_singleton.mp hA] at hb; exact hb rfl
  have hUnion : properMixedModes444 ∪ (NoFull ∪ AllFull) = All := by
    ext m; simp only [All, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : ∃ a : Fin 3, m a = .full
    · by_cases h2 : ∃ a : Fin 3, m a ≠ .full
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      · push Not at h2
        exact Or.inr (Or.inr (Finset.mem_singleton.mpr (funext h2)))
    · push Not at h1
      exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hSum := congrArg Finset.card hUnion
  rw [Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1,
    Finset.card_singleton, hCardAll, hCardNoFull] at hSum
  omega
lemma card_compatMixedModes444 : compatMixedModes444.card = 4 := by decide

lemma boundaryLegs_mixedScope444 (mode : Fin 3 → ArmMode) :
    boundaryLegs theta444Inc (mixedScope444 mode) =
      Finset.univ.biUnion fun a : Fin 3 =>
        if mode a = .full then ∅ else {⟨a, (mode a).leftCut⟩, ⟨a, (mode a).rightCut⟩} := by
  ext ⟨a, l⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  have hSiteMem : ∀ k : Fin 3, MultiArmSite.site a k ∈ mixedScope444 mode ↔ (mode a).hasSite k = true := fun k => by
    simp only [mixedScope444, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq]
    exact ⟨fun ⟨a', k', hk, ha', hEq⟩ => by subst a'; cases eq_of_heq hEq; exact hk, fun hk => ⟨a, k, hk, rfl, HEq.rfl⟩⟩
  have hSrcM : MultiArmSite.src ∈ mixedScope444 mode := Finset.mem_insert_self _ _
  have hSnkM : MultiArmSite.snk ∈ mixedScope444 mode := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hIn : (∃ e₁ ∈ mixedScope444 mode, (⟨a, l⟩ : MultiArmLeg 3 theta444ArmLen) ∈ theta444Inc e₁) ↔
      (l.val = 0 ∨ l.val = 3 ∨ ∃ k : Fin 3, (l.val = k.val ∨ l.val = k.val + 1) ∧ (mode a).hasSite k = true) := by
    constructor
    · rintro ⟨e₁, he₁, h1⟩; have h1' := (leg_mem_inc_iff _ _ _).mp h1
      cases e₁ with
      | src => exact Or.inl h1'
      | snk => exact Or.inr (Or.inl h1')
      | site a₁ k₁ => rcases h1' with ⟨ha1, h1'⟩; subst a₁; exact Or.inr (Or.inr ⟨k₁, h1', (hSiteMem k₁).mp he₁⟩)
    · rintro (h0 | h3 | ⟨k, hk, hm⟩)
      · exact ⟨.src, hSrcM, (leg_mem_inc_iff _ _ _).mpr h0⟩
      · exact ⟨.snk, hSnkM, (leg_mem_inc_iff _ _ _).mpr h3⟩
      · exact ⟨.site a k, (hSiteMem k).mpr hm, (leg_mem_inc_iff _ _ _).mpr ⟨rfl, hk⟩⟩
  have hOut : (∃ e₂ ∉ mixedScope444 mode, (⟨a, l⟩ : MultiArmLeg 3 theta444ArmLen) ∈ theta444Inc e₂) ↔
      (∃ k : Fin 3, (l.val = k.val ∨ l.val = k.val + 1) ∧ (mode a).hasSite k = false) := by
    constructor
    · rintro ⟨e₂, he₂, h2⟩; have h2' := (leg_mem_inc_iff _ _ _).mp h2
      cases e₂ with
      | src => exact absurd hSrcM he₂
      | snk => exact absurd hSnkM he₂
      | site a₂ k₂ =>
        rcases h2' with ⟨ha2, h2'⟩; subst a₂
        refine ⟨k₂, h2', Bool.eq_false_iff.mpr (fun ht => he₂ ((hSiteMem k₂).mpr ht))⟩
    · rintro ⟨k, hk, hf⟩
      exact ⟨.site a k, fun ht => Bool.false_ne_true (hf.symm.trans ((hSiteMem k).mp ht)), (leg_mem_inc_iff _ _ _).mpr ⟨rfl, hk⟩⟩
  have hDec : ∀ (m : ArmMode) (l : Fin 4),
      ((l.val = 0 ∨ l.val = 3 ∨ ∃ k : Fin 3, (l.val = k.val ∨ l.val = k.val + 1) ∧ m.hasSite k = true) ∧
       (∃ k : Fin 3, (l.val = k.val ∨ l.val = k.val + 1) ∧ m.hasSite k = false)) ↔
      (if m = .full then False else l = m.leftCut ∨ l = m.rightCut) := by decide
  rw [hIn, hOut, hDec (mode a) l]; constructor
  · intro h; refine ⟨a, ?_⟩
    split_ifs with hf
    · simp [hf] at h
    · simp only [hf, ↓reduceIte] at h
      rcases h with rfl | rfl <;> simp
  · rintro ⟨a', ha'⟩
    split_ifs at ha' with hf
    · exact False.elim (Finset.notMem_empty _ ha')
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      have haEq : a' = a := by rcases ha' with h | h <;> exact (congrArg Sigma.fst h).symm
      subst a'; simp only [hf, ↓reduceIte]
      rcases ha' with h | h
      · exact Or.inl (eq_of_heq (Sigma.mk.inj h).2)
      · exact Or.inr (eq_of_heq (Sigma.mk.inj h).2)

private lemma mode_leftCut_lt_rightCut (m : ArmMode) (hm : m ≠ .full) : m.leftCut.val < m.rightCut.val := by
  cases m <;> simp [ArmMode.leftCut, ArmMode.rightCut] at hm ⊢

private lemma mode_rightCut_le_of_hasSite (m : ArmMode) (hm : m ≠ .full) (k : Fin 3) (t : Fin 4)
    (hk : m.hasSite k = true) (ht : t.val = k.val ∨ t.val = k.val + 1) (htL : ¬ t.val ≤ m.leftCut.val) :
    m.rightCut.val ≤ t.val := by
  cases m <;> simp [ArmMode.hasSite, ArmMode.leftCut, ArmMode.rightCut] at hm hk htL ⊢ <;> omega

private lemma compatMixed444_sameL {m : Fin 3 → ArmMode} (hm : m ∈ compatMixedModes444)
    {k i : Fin 3} (hk : m k ≠ .full) (hi : m i ≠ .full) : m k = m i := by
  simp only [compatMixedModes444, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> (revert k i hk hi; decide)

private lemma compatMixed444_full_eq1 {m : Fin 3 → ArmMode} (hm : m ∈ compatMixedModes444)
    {k i : Fin 3} (hk : m k = .full) (hi : m i = .full) : (k = 1) ↔ (i = 1) := by
  simp only [compatMixedModes444, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> (revert k i hk hi; decide)

private lemma compatMixed444_cut_ne1 {m : Fin 3 → ArmMode} (hm : m ∈ compatMixedModes444)
    {k i : Fin 3} (hk : m k ≠ .full) (hi : m i = .full) : (k = 1 ∧ i ≠ 1) ∨ (k ≠ 1 ∧ i = 1) := by
  simp only [compatMixedModes444, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> (revert k i hk hi; decide)

private lemma compatMixed444_cut_cases {m : Fin 3 → ArmMode} (hm : m ∈ compatMixedModes444)
    {k : Fin 3} (hk : m k ≠ .full) : m k = .c01 ∨ m k = .c23 := by
  simp only [compatMixedModes444, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> (revert k hk; decide)

private lemma mode_hasSite_cut_iff (m : ArmMode) (hm : m ≠ .full) (k : Fin 3) :
    m.hasSite k = true → k.val < m.leftCut.val ∨ m.rightCut.val ≤ k.val := by
  cases m <;> simp [ArmMode.hasSite] at hm ⊢

private lemma site_mem_mixedScope444_iff (mode : Fin 3 → ArmMode) (a : Fin 3) (k : Fin 3) :
    MultiArmSite.site a k ∈ mixedScope444 mode ↔ (mode a).hasSite k = true := by
  simp only [mixedScope444, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq]
  exact ⟨fun ⟨a', k', hk, ha', hEq⟩ => by subst a'; cases eq_of_heq hEq; exact hk, fun hk => ⟨a, k, hk, rfl, HEq.rfl⟩⟩

private lemma mem_boundaryLegs_mixedScope444_leftCut (mode : Fin 3 → ArmMode) {a : Fin 3} (ha : mode a ≠ .full) :
    (⟨a, (mode a).leftCut⟩ : MultiArmLeg 3 theta444ArmLen) ∈ boundaryLegs theta444Inc (mixedScope444 mode) := by
  rw [boundaryLegs_mixedScope444]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [ha]⟩

private lemma mem_boundaryLegs_mixedScope444_rightCut (mode : Fin 3 → ArmMode) {a : Fin 3} (ha : mode a ≠ .full) :
    (⟨a, (mode a).rightCut⟩ : MultiArmLeg 3 theta444ArmLen) ∈ boundaryLegs theta444Inc (mixedScope444 mode) := by
  rw [boundaryLegs_mixedScope444]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [ha]⟩

private lemma evalSubTNK_mkDiag_mixed_nzProps {d : ℕ}
    (h : Fin 4 → Equiv.Perm (Fin d)) (b : Fin 3 → Equiv.Perm (Fin d))
    (mode : Fin 3 → ArmMode) (hFull : ∃ i₀ : Fin 3, mode i₀ = .full) (hCut : ∃ i₁ : Fin 3, mode i₁ ≠ .full)
    (x : LegAssign (fun _ : MultiArmLeg 3 theta444ArmLen => Fin d) (boundaryLegs theta444Inc (mixedScope444 mode)))
    (w : LegAssign (fun _ : MultiArmLeg 3 theta444ArmLen => Fin d)
      ((mixedScope444 mode).biUnion theta444Inc \ boundaryLegs theta444Inc (mixedScope444 mode)))
    (hnz : (∏ e : ↥(mixedScope444 mode), mkPermGaugeTN (K := ℚ) (D := fun _ => Fin d) (fun _ k => h k)
      (fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0)
      (fun g => if (b 0)⁻¹ (g 0) = (b 1)⁻¹ (g 1) ∧ (b 0)⁻¹ (g 0) = (b 2)⁻¹ (g 2) then 1 else 0) e.1
      (fun l => if hO : l.1 ∈ boundaryLegs theta444Inc (mixedScope444 mode) then x ⟨l.1, hO⟩
        else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩⟩)) ≠ 0) :
    let i₀ := hFull.choose; let i₁ := hCut.choose
    let j₀ : Fin d := (h (mode i₁).leftCut)⁻¹ (x ⟨⟨i₁, (mode i₁).leftCut⟩, mem_boundaryLegs_mixedScope444_leftCut mode hCut.choose_spec⟩)
    let j₁ : Fin d := (b i₀)⁻¹ j₀
    let val (l : MultiArmLeg 3 theta444ArmLen) (hl : l ∈ (mixedScope444 mode).biUnion theta444Inc) : Fin d :=
      if hO : l ∈ boundaryLegs theta444Inc (mixedScope444 mode) then x ⟨l, hO⟩ else w ⟨l, Finset.mem_sdiff.mpr ⟨hl, hO⟩⟩
    ∀ (a : Fin 3) (t : Fin 4) (ht : (⟨a, t⟩ : MultiArmLeg 3 theta444ArmLen) ∈ (mixedScope444 mode).biUnion theta444Inc),
      (mode a = .full → (h t)⁻¹ (val ⟨a, t⟩ ht) = j₀ ∧ (h t)⁻¹ (val ⟨a, t⟩ ht) = b a j₁) ∧
      (mode a ≠ .full → t.val ≤ (mode a).leftCut.val → (h t)⁻¹ (val ⟨a, t⟩ ht) = j₀) ∧
      (mode a ≠ .full → (mode a).rightCut.val ≤ t.val → (h t)⁻¹ (val ⟨a, t⟩ ht) = b a j₁) := by
  intro i₀ i₁ j₀ j₁ val
  let O := boundaryLegs theta444Inc (mixedScope444 mode)
  let Lf : (Fin 3 → Fin d) → ℚ := fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0
  let Rf : (Fin 3 → Fin d) → ℚ := fun g => if (b 0)⁻¹ (g 0) = (b 1)⁻¹ (g 1) ∧ (b 0)⁻¹ (g 0) = (b 2)⁻¹ (g 2) then 1 else 0
  have hi₁L : (⟨i₁, (mode i₁).leftCut⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O := mem_boundaryLegs_mixedScope444_leftCut mode hCut.choose_spec
  have hMem0 : ∀ a : Fin 3, (⟨a, 0⟩ : MultiArmLeg 3 theta444ArmLen) ∈ (mixedScope444 mode).biUnion theta444Inc := fun a =>
    Finset.mem_biUnion.mpr ⟨.src, Finset.mem_insert_self _ _, (leg_mem_inc_iff _ _ _).mpr rfl⟩
  have hMem3 : ∀ a : Fin 3, (⟨a, 3⟩ : MultiArmLeg 3 theta444ArmLen) ∈ (mixedScope444 mode).biUnion theta444Inc := fun a =>
    Finset.mem_biUnion.mpr ⟨.snk, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), (leg_mem_inc_iff _ _ _).mpr rfl⟩
  have hMemOfO : ∀ {l}, l ∈ O → l ∈ (mixedScope444 mode).biUnion theta444Inc := fun hl => by
    rcases (Finset.mem_filter.mp hl).2.1 with ⟨e, he, hle⟩; exact Finset.mem_biUnion.mpr ⟨e, he, hle⟩
  have hSrcEq : ∀ a : Fin 3, (h 0)⁻¹ (val ⟨a, 0⟩ (hMem0 a)) = (h 0)⁻¹ (val ⟨0, 0⟩ (hMem0 0)) := by
    have hF : mkPermGaugeTN (K := ℚ) (D := fun _ => Fin d) (fun _ k => h k) Lf Rf .src
        (fun l => if hO : l.1 ∈ O then x ⟨l.1, hO⟩ else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.src, Finset.mem_insert_self _ _, l.2⟩, hO⟩⟩) ≠ 0 :=
      fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ ⟨.src, Finset.mem_insert_self _ _⟩) h0)
    dsimp only [mkPermGaugeTN, Lf] at hF
    have hA : (h 0)⁻¹ (val ⟨0, 0⟩ (hMem0 0)) = (h 0)⁻¹ (val ⟨1, 0⟩ (hMem0 1)) ∧ (h 0)⁻¹ (val ⟨0, 0⟩ (hMem0 0)) = (h 0)⁻¹ (val ⟨2, 0⟩ (hMem0 2)) := by
      by_contra hN; exact hF (ite_eq_right_iff.mpr fun h' => absurd h' hN)
    intro a; fin_cases a
    · rfl
    · exact hA.1.symm
    · exact hA.2.symm
  have hSnkEq : ∀ a : Fin 3, (h 3)⁻¹ (val ⟨a, 3⟩ (hMem3 a)) = b a ((b 0)⁻¹ ((h 3)⁻¹ (val ⟨0, 3⟩ (hMem3 0)))) := by
    have hF : mkPermGaugeTN (K := ℚ) (D := fun _ => Fin d) (fun _ k => h k) Lf Rf .snk
        (fun l => if hO : l.1 ∈ O then x ⟨l.1, hO⟩ else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨.snk, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), l.2⟩, hO⟩⟩) ≠ 0 :=
      fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ ⟨.snk, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩) h0)
    dsimp only [mkPermGaugeTN, Rf] at hF
    have hA : (b 0)⁻¹ ((h 3)⁻¹ (val ⟨0, 3⟩ (hMem3 0))) = (b 1)⁻¹ ((h 3)⁻¹ (val ⟨1, 3⟩ (hMem3 1))) ∧
        (b 0)⁻¹ ((h 3)⁻¹ (val ⟨0, 3⟩ (hMem3 0))) = (b 2)⁻¹ ((h 3)⁻¹ (val ⟨2, 3⟩ (hMem3 2))) := by
      by_contra hN; exact hF (ite_eq_right_iff.mpr fun h' => absurd h' hN)
    intro a; fin_cases a
    · simp
    · exact (Equiv.symm_apply_eq (b 1)).mp hA.1.symm
    · exact (Equiv.symm_apply_eq (b 2)).mp hA.2.symm
  have hC0 : (h 0)⁻¹ (val ⟨0, 0⟩ (hMem0 0)) = j₀ := by
    have hCh := armChain_const (fun _ k => h k) Lf Rf hnz i₁ (Nat.zero_le _) (fun k _ h2 =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hm : mode i₁ <;> simp [hm, ArmMode.hasSite] at h2 ⊢; all_goals exact Or.inl h2⟩, rfl⟩⟩))) (hMem0 i₁) (hMemOfO hi₁L)
    rw [← hSrcEq i₁]; dsimp only [val, j₀]; dsimp only [O] at hi₁L; simp only [hi₁L, ↓reduceDIte] at hCh; exact hCh.symm
  have hC1 : (b 0)⁻¹ ((h 3)⁻¹ (val ⟨0, 3⟩ (hMem3 0))) = j₁ := by
    have hi₀F : mode i₀ = .full := hFull.choose_spec
    have hCh := armChain_const (fun _ k => h k) Lf Rf hnz i₀ (Nat.zero_le 3) (fun k _ _ =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi₀F, ArmMode.hasSite]⟩, rfl⟩⟩))) (hMem0 i₀) (hMem3 i₀)
    have hEq : b i₀ ((b 0)⁻¹ ((h 3)⁻¹ (val ⟨0, 3⟩ (hMem3 0)))) = j₀ := by
      change (h 3)⁻¹ (val ⟨i₀, 3⟩ (hMem3 i₀)) = (h 0)⁻¹ (val ⟨i₀, 0⟩ (hMem0 i₀)) at hCh
      rw [hSnkEq i₀, hSrcEq i₀, hC0] at hCh; exact hCh
    exact ((Equiv.symm_apply_eq (b i₀)).mpr hEq.symm).symm
  intro a t ht; refine ⟨fun hf => ?_, fun hne htL => ?_, fun hne htR => ?_⟩
  · have hL := armChain_const (fun _ k => h k) Lf Rf hnz a (Nat.zero_le t.val) (fun k _ _ =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf, ArmMode.hasSite]⟩, rfl⟩⟩))) (hMem0 a) ht
    have hR := armChain_const (fun _ k => h k) Lf Rf hnz a (by have := t.isLt; simp; omega : t.val ≤ (3 : Fin 4).val) (fun k _ _ =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf, ArmMode.hasSite]⟩, rfl⟩⟩))) ht (hMem3 a)
    change (h t)⁻¹ (val ⟨a, t⟩ ht) = (h 0)⁻¹ (val ⟨a, 0⟩ (hMem0 a)) at hL
    change (h 3)⁻¹ (val ⟨a, 3⟩ (hMem3 a)) = (h t)⁻¹ (val ⟨a, t⟩ ht) at hR
    rw [hSrcEq a, hC0] at hL; rw [hSnkEq a, hC1] at hR
    exact ⟨hL, hR.symm⟩
  · have hL := armChain_const (fun _ k => h k) Lf Rf hnz a (Nat.zero_le t.val) (fun k _ h2 =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hm : mode a <;> simp [hm, ArmMode.hasSite] at hne htL ⊢; all_goals exact Or.inl (by omega)⟩, rfl⟩⟩))) (hMem0 a) ht
    change (h t)⁻¹ (val ⟨a, t⟩ ht) = (h 0)⁻¹ (val ⟨a, 0⟩ (hMem0 a)) at hL
    rw [hSrcEq a, hC0] at hL; exact hL
  · have hR := armChain_const (fun _ k => h k) Lf Rf hnz a (by have := t.isLt; simp; omega : t.val ≤ (3 : Fin 4).val) (fun k h1 _ =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hm : mode a <;> simp [hm, ArmMode.hasSite] at hne htR ⊢; all_goals exact Or.inr (by omega)⟩, rfl⟩⟩))) ht (hMem3 a)
    change (h 3)⁻¹ (val ⟨a, 3⟩ (hMem3 a)) = (h t)⁻¹ (val ⟨a, t⟩ ht) at hR
    rw [hSnkEq a, hC1] at hR; exact hR.symm

/-- Exact contraction formula for `mkPermGaugeTN` with diagonal `L` and twisted-diagonal `R`
on any proper connected mixed scope `mixedScope444 mode` (reusing `armChain_const`!). -/
lemma evalSubTNK_mkDiag_mixed {d : ℕ}
    (h : Fin 4 → Equiv.Perm (Fin d)) (b : Fin 3 → Equiv.Perm (Fin d))
    (mode : Fin 3 → ArmMode) (hFull : ∃ i₀ : Fin 3, mode i₀ = .full) (hCut : ∃ i₁ : Fin 3, mode i₁ ≠ .full)
    (x : LegAssign (fun _ : MultiArmLeg 3 theta444ArmLen => Fin d) (boundaryLegs theta444Inc (mixedScope444 mode))) :
    let i₀ := hFull.choose; let i₁ := hCut.choose
    let j₀ : Fin d := (h (mode i₁).leftCut)⁻¹ (x ⟨⟨i₁, (mode i₁).leftCut⟩, mem_boundaryLegs_mixedScope444_leftCut mode hCut.choose_spec⟩)
    let j₁ : Fin d := (b i₀)⁻¹ j₀
    evalSubTNK theta444Inc
      (mkPermGaugeTN (K := ℚ) (D := fun _ => Fin d) (fun _ k => h k)
        (fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0)
        (fun g => if (b 0)⁻¹ (g 0) = (b 1)⁻¹ (g 1) ∧ (b 0)⁻¹ (g 0) = (b 2)⁻¹ (g 2) then 1 else 0))
      (mixedScope444 mode) (boundaryLegs theta444Inc (mixedScope444 mode)) x =
      if (∀ a : Fin 3, mode a = .full → b a j₁ = j₀) ∧
         (∀ a : Fin 3, (ha : mode a ≠ .full) →
            (h (mode a).leftCut)⁻¹ (x ⟨⟨a, (mode a).leftCut⟩, mem_boundaryLegs_mixedScope444_leftCut mode ha⟩) = j₀ ∧
            (h (mode a).rightCut)⁻¹ (x ⟨⟨a, (mode a).rightCut⟩, mem_boundaryLegs_mixedScope444_rightCut mode ha⟩) = b a j₁)
      then 1 else 0 := by
  intro i₀ i₁ j₀ j₁
  let O := boundaryLegs theta444Inc (mixedScope444 mode)
  let IntW := (mixedScope444 mode).biUnion theta444Inc \ O
  let Lf : (Fin 3 → Fin d) → ℚ := fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0
  let Rf : (Fin 3 → Fin d) → ℚ := fun g => if (b 0)⁻¹ (g 0) = (b 1)⁻¹ (g 1) ∧ (b 0)⁻¹ (g 0) = (b 2)⁻¹ (g 2) then 1 else 0
  let w₀ : LegAssign (fun _ : MultiArmLeg 3 theta444ArmLen => Fin d) IntW :=
    fun ⟨⟨a, t⟩, _⟩ => if mode a = .full then h t j₀ else if t.val ≤ (mode a).leftCut.val then h t j₀ else h t (b a j₁)
  have hMem0 : ∀ a : Fin 3, (⟨a, 0⟩ : MultiArmLeg 3 theta444ArmLen) ∈ (mixedScope444 mode).biUnion theta444Inc := fun a =>
    Finset.mem_biUnion.mpr ⟨.src, Finset.mem_insert_self _ _, (leg_mem_inc_iff _ _ _).mpr rfl⟩
  have hMem3 : ∀ a : Fin 3, (⟨a, 3⟩ : MultiArmLeg 3 theta444ArmLen) ∈ (mixedScope444 mode).biUnion theta444Inc := fun a =>
    Finset.mem_biUnion.mpr ⟨.snk, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), (leg_mem_inc_iff _ _ _).mpr rfl⟩
  have hMemOfO : ∀ {l}, l ∈ O → l ∈ (mixedScope444 mode).biUnion theta444Inc := fun hl => by
    rcases (Finset.mem_filter.mp hl).2.1 with ⟨e, he, hle⟩; exact Finset.mem_biUnion.mpr ⟨e, he, hle⟩
  unfold evalSubTNK
  rw [Finset.sum_eq_single w₀]
  · split_ifs with hCond
    · apply Finset.prod_eq_one; rintro ⟨e, he⟩ _
      have hV0 : ∀ (a : Fin 3) (t : Fin 4) (ht : (⟨a, t⟩ : MultiArmLeg 3 theta444ArmLen) ∈ (mixedScope444 mode).biUnion theta444Inc),
          (mode a = .full → (h t)⁻¹ (if hO : (⟨a, t⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨ht, hO⟩⟩) = j₀) ∧
          (mode a ≠ .full → t.val ≤ (mode a).leftCut.val → (h t)⁻¹ (if hO : (⟨a, t⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨ht, hO⟩⟩) = j₀) ∧
          (mode a ≠ .full → (mode a).rightCut.val ≤ t.val → (h t)⁻¹ (if hO : (⟨a, t⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨ht, hO⟩⟩) = b a j₁) := fun a t ht => by
        by_cases hO : (⟨a, t⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O
        · simp only [hO, ↓reduceDIte]
          have hO' : (⟨a, t⟩ : MultiArmLeg 3 theta444ArmLen) ∈ boundaryLegs theta444Inc (mixedScope444 mode) := hO
          rw [boundaryLegs_mixedScope444] at hO'
          rcases Finset.mem_biUnion.mp hO' with ⟨a', _, ha'⟩
          split_ifs at ha' with hf; · exact False.elim (Finset.notMem_empty _ ha')
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
          have haEq : a' = a := by rcases ha' with h1 | h1 <;> exact (congrArg Sigma.fst h1).symm
          subst a'; refine ⟨fun h => absurd h hf, fun _ htL => ?_, fun _ htR => ?_⟩
          · have htE : t = (mode a).leftCut := by
              rcases ha' with h1 | h1
              · exact eq_of_heq (Sigma.mk.inj h1).2
              · have hR : t = (mode a).rightCut := eq_of_heq (Sigma.mk.inj h1).2
                subst hR; have := mode_leftCut_lt_rightCut (mode a) hf; omega
            subst htE; exact (hCond.2 a hf).1
          · have htE : t = (mode a).rightCut := by
              rcases ha' with h1 | h1
              · have hL : t = (mode a).leftCut := eq_of_heq (Sigma.mk.inj h1).2
                subst hL; have := mode_leftCut_lt_rightCut (mode a) hf; omega
              · exact eq_of_heq (Sigma.mk.inj h1).2
            subst htE; exact (hCond.2 a hf).2
        · simp only [hO, ↓reduceDIte, w₀]
          refine ⟨fun hf => by simp [hf], fun hf htL => by simp [hf, htL], fun hf htR => ?_⟩
          have : ¬ t.val ≤ (mode a).leftCut.val := by have := mode_leftCut_lt_rightCut (mode a) hf; omega
          simp [hf, this]
      cases e with
      | src =>
        dsimp only [mkPermGaugeTN, Lf]
        have h0 : ∀ a : Fin 3, (h 0)⁻¹ (if hO : (⟨a, 0⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem0 a, hO⟩⟩) = j₀ := fun a => by
          by_cases hf : mode a = .full
          · exact (hV0 a 0 (hMem0 a)).1 hf
          · exact (hV0 a 0 (hMem0 a)).2.1 hf (Nat.zero_le _)
        change (if (h 0)⁻¹ (if hO : (⟨0, 0⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem0 0, hO⟩⟩) =
                   (h 0)⁻¹ (if hO : (⟨1, 0⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem0 1, hO⟩⟩) ∧
                   (h 0)⁻¹ (if hO : (⟨0, 0⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem0 0, hO⟩⟩) =
                   (h 0)⁻¹ (if hO : (⟨2, 0⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem0 2, hO⟩⟩)
                then (1 : ℚ) else 0) = 1
        rw [h0 0, h0 1, h0 2]; simp
      | snk =>
        dsimp only [mkPermGaugeTN, Rf]
        have h3 : ∀ a : Fin 3, (b a)⁻¹ ((h 3)⁻¹ (if hO : (⟨a, 3⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem3 a, hO⟩⟩)) = j₁ := fun a => by
          by_cases hf : mode a = .full
          · rw [(hV0 a 3 (hMem3 a)).1 hf, ← hCond.1 a hf, perm_inv_apply_self]
          · rw [(hV0 a 3 (hMem3 a)).2.2 hf (by have := (mode a).rightCut.isLt; change (mode a).rightCut.val ≤ 3; omega), perm_inv_apply_self]
        change (if (b 0)⁻¹ ((h 3)⁻¹ (if hO : (⟨0, 3⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem3 0, hO⟩⟩)) =
                   (b 1)⁻¹ ((h 3)⁻¹ (if hO : (⟨1, 3⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem3 1, hO⟩⟩)) ∧
                   (b 0)⁻¹ ((h 3)⁻¹ (if hO : (⟨0, 3⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem3 0, hO⟩⟩)) =
                   (b 2)⁻¹ ((h 3)⁻¹ (if hO : (⟨2, 3⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O then x ⟨_, hO⟩ else w₀ ⟨_, Finset.mem_sdiff.mpr ⟨hMem3 2, hO⟩⟩))
                then (1 : ℚ) else 0) = 1
        rw [h3 0, h3 1, h3 2]; simp
      | site a k =>
        dsimp only [mkPermGaugeTN]
        have hMS : (⟨a, k.succ⟩ : MultiArmLeg 3 theta444ArmLen) ∈ (mixedScope444 mode).biUnion theta444Inc :=
          Finset.mem_biUnion.mpr ⟨.site a k, he, by simp [theta444Inc, multiArmThetaInc]⟩
        have hMC : (⟨a, k.castSucc⟩ : MultiArmLeg 3 theta444ArmLen) ∈ (mixedScope444 mode).biUnion theta444Inc :=
          Finset.mem_biUnion.mpr ⟨.site a k, he, by simp [theta444Inc, multiArmThetaInc]⟩
        by_cases hf : mode a = .full
        · rw [(hV0 a k.succ hMS).1 hf, (hV0 a k.castSucc hMC).1 hf]; simp
        · rcases mode_hasSite_cut_iff (mode a) hf k ((site_mem_mixedScope444_iff mode a k).mp he) with hL | hR
          · rw [(hV0 a k.succ hMS).2.1 hf (by simp; omega), (hV0 a k.castSucc hMC).2.1 hf (by simp; omega)]; simp
          · rw [(hV0 a k.succ hMS).2.2 hf (by simp; omega), (hV0 a k.castSucc hMC).2.2 hf (by simp; omega)]; simp
    · by_contra hnz; have hP := evalSubTNK_mkDiag_mixed_nzProps h b mode hFull hCut x w₀ hnz; apply hCond
      refine ⟨fun a hf => ((hP a 0 (hMem0 a)).1 hf).2.symm.trans ((hP a 0 (hMem0 a)).1 hf).1, fun a ha => ?_⟩
      have hOL : (⟨a, (mode a).leftCut⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O := mem_boundaryLegs_mixedScope444_leftCut mode ha
      have hOR : (⟨a, (mode a).rightCut⟩ : MultiArmLeg 3 theta444ArmLen) ∈ O := mem_boundaryLegs_mixedScope444_rightCut mode ha
      exact ⟨by have h1 := (hP a _ (hMemOfO hOL)).2.1 ha le_rfl; dsimp only [O] at hOL; simp only [hOL, ↓reduceDIte] at h1; exact h1,
        by have h2 := (hP a _ (hMemOfO hOR)).2.2 ha le_rfl; dsimp only [O] at hOR; simp only [hOR, ↓reduceDIte] at h2; exact h2⟩
  · intro w _ hne; by_contra hnz; have hP := evalSubTNK_mkDiag_mixed_nzProps h b mode hFull hCut x w hnz
    apply hne; funext ⟨⟨a, t⟩, hl⟩
    have hInB := (Finset.mem_sdiff.mp hl).1; have hNotO := (Finset.mem_sdiff.mp hl).2; dsimp only [w₀, O] at hNotO ⊢
    by_cases hf : mode a = .full
    · simp only [hf, ↓reduceIte]
      have h1 := ((hP a t hInB).1 hf).1; simp only [hNotO, ↓reduceDIte] at h1
      exact (Equiv.symm_apply_eq (h t)).mp h1
    · simp only [hf, ↓reduceIte]; by_cases htL : t.val ≤ (mode a).leftCut.val
      · simp only [htL, ↓reduceIte]
        have h1 := (hP a t hInB).2.1 hf htL; simp only [hNotO, ↓reduceDIte] at h1
        exact (Equiv.symm_apply_eq (h t)).mp h1
      · simp only [htL, ↓reduceIte]
        have htR : (mode a).rightCut.val ≤ t.val := by
          rcases Finset.mem_biUnion.mp hInB with ⟨e, he, hle⟩; cases e with
          | src => have := (leg_mem_inc_iff _ _ _).mp hle; omega
          | snk => have h3 : t.val = 3 := (leg_mem_inc_iff _ _ _).mp hle; have := (mode a).rightCut.isLt; omega
          | site a' k' =>
            rcases (leg_mem_inc_iff _ _ _).mp hle with ⟨ha', h12⟩; subst a'
            exact mode_rightCut_le_of_hasSite (mode a) hf k' t ((site_mem_mixedScope444_iff mode a k').mp he) h12 htL
        have h1 := (hP a t hInB).2.2 hf htR; simp only [hNotO, ↓reduceDIte] at h1
        exact (Equiv.symm_apply_eq (h t)).mp h1
  · intro h'; exact absurd (Finset.mem_univ w₀) h'

/-- **Exact Mixed-Scope Agreement Theorem (`17c-three-arm-encodings.md` §4, `17c_theta444_check.py`):**
Of all `126` proper connected mixed scopes on `Θ(4,4,4)`, exactly `4` agree on the width-5 `A₅`
twin, and all `4` also agree on the width-2 swap twin. -/
theorem theta444_four_mixed_scopes_agree :
    properMixedModes444.card = 126 ∧ compatMixedModes444.card = 4 ∧
    (∀ m ∈ compatMixedModes444, m ∈ properMixedModes444 ∧
      evalSubTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 false) (mixedScope444 m) (boundaryLegs theta444Inc (mixedScope444 m)) =
      evalSubTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 true) (mixedScope444 m) (boundaryLegs theta444Inc (mixedScope444 m)) ∧
      evalSubTNK theta444Inc (mkDiag444 2 (Equiv.swap 0 1) swapGauge444 false) (mixedScope444 m) (boundaryLegs theta444Inc (mixedScope444 m)) =
      evalSubTNK theta444Inc (mkDiag444 2 (Equiv.swap 0 1) swapGauge444 true) (mixedScope444 m) (boundaryLegs theta444Inc (mixedScope444 m))) ∧
    (∀ m ∈ properMixedModes444,
      (evalSubTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 false) (mixedScope444 m) (boundaryLegs theta444Inc (mixedScope444 m)) =
        evalSubTNK theta444Inc (mkDiag444 5 a5ElemA a5Gauge444 true) (mixedScope444 m) (boundaryLegs theta444Inc (mixedScope444 m))) ↔
        m ∈ compatMixedModes444) := by
  have hCompatProp : ∀ m ∈ compatMixedModes444, m ∈ properMixedModes444 := fun m hm => by
    simp only [compatMixedModes444, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      (simp only [properMixedModes444, Finset.mem_filter, Finset.mem_univ, true_and]; decide)
  have hMkEq : ∀ (d : ℕ) (a : Equiv.Perm (Fin d)) (h : Fin 4 → Equiv.Perm (Fin d)),
      mkDiag444 d a h false = mkPermGaugeTN (K := ℚ) (D := fun _ => Fin d) (fun _ _ => 1)
        (fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0)
        (fun g => if ((![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) 0)⁻¹ (g 0) = ((![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) 1)⁻¹ (g 1) ∧
            ((![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) 0)⁻¹ (g 0) = ((![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) 2)⁻¹ (g 2) then 1 else 0) ∧
      mkDiag444 d a h true = mkPermGaugeTN (K := ℚ) (D := fun _ => Fin d) (fun _ k => h k)
        (fun g => if g 0 = g 1 ∧ g 0 = g 2 then 1 else 0)
        (fun g => if (1 : Equiv.Perm (Fin d))⁻¹ (g 0) = (1 : Equiv.Perm (Fin d))⁻¹ (g 1) ∧
            (1 : Equiv.Perm (Fin d))⁻¹ (g 0) = (1 : Equiv.Perm (Fin d))⁻¹ (g 2) then 1 else 0) := fun _ _ _ => ⟨rfl, rfl⟩
  have hCompatAgree : ∀ (d : ℕ) (a : Equiv.Perm (Fin d)) (h : Fin 4 → Equiv.Perm (Fin d)),
      a * a = 1 → h 0 = 1 → h 1 = a → h 3 = a * h 2 → ∀ m ∈ compatMixedModes444,
        evalSubTNK theta444Inc (mkDiag444 d a h false) (mixedScope444 m) (boundaryLegs theta444Inc (mixedScope444 m)) =
        evalSubTNK theta444Inc (mkDiag444 d a h true) (mixedScope444 m) (boundaryLegs theta444Inc (mixedScope444 m)) := by
    intro d a h ha2 h0 h1 h3 m hm
    have haInv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
    have hPropM : m ∈ properMixedModes444 := hCompatProp m hm
    have hFull := (Finset.mem_filter.mp hPropM).2.1; have hCut := (Finset.mem_filter.mp hPropM).2.2
    funext x; rw [(hMkEq d a h).1, (hMkEq d a h).2, evalSubTNK_mkDiag_mixed (fun _ => 1) ![1, a, 1] m hFull hCut x,
      evalSubTNK_mkDiag_mixed h (fun _ => 1) m hFull hCut x]
    simp only [inv_one, Equiv.Perm.one_apply]
    -- Unified equivalence for all 4 compatible modes!
    have hRight : ∀ k : Fin 3, m k ≠ .full → h (m k).rightCut = a * h (m k).leftCut := fun k hk => by
      rcases compatMixed444_cut_cases hm hk with hC | hC <;> rw [hC]
      · simp [ArmMode.leftCut, ArmMode.rightCut, h0, h1]
      · simp [ArmMode.leftCut, ArmMode.rightCut, h3]
    have hSameL : ∀ k : Fin 3, m k ≠ .full → m k = m hCut.choose := fun k hk =>
      compatMixed444_sameL hm hk hCut.choose_spec
    have hv : ∀ i : Fin 3, (![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) i = if i = 1 then a else 1 := fun i => by fin_cases i <;> rfl
    have hFullB : ∀ k : Fin 3, m k = .full → (![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) k = (![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) hFull.choose := fun k hk => by
      rw [hv k, hv hFull.choose, if_congr (compatMixed444_full_eq1 hm hk hFull.choose_spec) rfl rfl]
    have hCutB : ∀ k : Fin 3, m k ≠ .full → (![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) k * ((![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) hFull.choose)⁻¹ = a := fun k hk => by
      rw [hv k, hv hFull.choose]
      rcases compatMixed444_cut_ne1 hm hk hFull.choose_spec with ⟨hk1, hi1⟩ | ⟨hk1, hi1⟩
      · simp [hk1, hi1]
      · simp [hk1, hi1, haInv]
    refine if_congr ⟨fun ⟨_, h2⟩ => ⟨fun _ _ => trivial, fun k hk => ?_⟩, fun ⟨_, h2⟩ => ⟨fun k hk => by rw [hFullB k hk, perm_apply_inv_self], fun k hk => ?_⟩⟩ rfl rfl
    · have hSL := hSameL k hk; have hR := hRight k hk; have hCB := hCutB k hk
      refine ⟨by rw [(h2 k hk).1, hSL], ?_⟩
      rw [hR, mul_inv_rev, Equiv.Perm.mul_apply, (h2 k hk).2]
      rw [← Equiv.Perm.mul_apply ((![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) k) ((![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) hFull.choose)⁻¹,
        hCB, perm_inv_apply_self, hSL]
    · have hSL := hSameL k hk; have hR := hRight k hk; have hCB := hCutB k hk
      have hH : h (m k).leftCut = h (m hCut.choose).leftCut := congrArg (fun u => h u.leftCut) hSL
      refine ⟨(h (m hCut.choose).leftCut)⁻¹.injective (by have hL1 := (h2 k hk).1; rwa [hH] at hL1), ?_⟩
      have h1' := (h2 k hk).2; rw [hR, mul_inv_rev, Equiv.Perm.mul_apply, hH] at h1'
      have h2' := (h (m hCut.choose).leftCut)⁻¹.injective h1'
      calc x ⟨⟨k, (m k).rightCut⟩, _⟩ = a (a⁻¹ (x ⟨⟨k, (m k).rightCut⟩, _⟩)) := (perm_apply_inv_self a _).symm
        _ = a (x ⟨⟨hCut.choose, (m hCut.choose).leftCut⟩, _⟩) := by rw [h2']
        _ = (![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) k (((![1, a, 1] : Fin 3 → Equiv.Perm (Fin d)) hFull.choose)⁻¹ (x ⟨⟨hCut.choose, (m hCut.choose).leftCut⟩, _⟩)) := by
            rw [← Equiv.Perm.mul_apply, hCB]
  refine ⟨card_properMixedModes444, card_compatMixedModes444, fun m hm =>
    ⟨hCompatProp m hm, hCompatAgree 5 a5ElemA a5Gauge444 (by decide) rfl rfl rfl m hm,
     hCompatAgree 2 (Equiv.swap 0 1) swapGauge444 (by decide) rfl rfl (by simp [swapGauge444]) m hm⟩,
    fun m hm => ⟨fun hEq => ?_, hCompatAgree 5 a5ElemA a5Gauge444 (by decide) rfl rfl rfl m⟩⟩
  have hFull := (Finset.mem_filter.mp hm).2.1; have hCut := (Finset.mem_filter.mp hm).2.2
  have hMod1 : ∀ j : Fin 5,
      (∀ a : Fin 3, m a = .full → (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) a
        (( (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose)⁻¹ (a5Gauge444 (m hCut.choose).leftCut j)) = a5Gauge444 (m hCut.choose).leftCut j) ∧
      (∀ a : Fin 3, m a ≠ .full → a5Gauge444 (m a).leftCut j = a5Gauge444 (m hCut.choose).leftCut j ∧
        a5Gauge444 (m a).rightCut j = (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) a
          (( (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose)⁻¹ (a5Gauge444 (m hCut.choose).leftCut j))) := fun j => by
    let x : LegAssign (fun _ : MultiArmLeg 3 theta444ArmLen => Fin 5) (boundaryLegs theta444Inc (mixedScope444 m)) := fun ⟨⟨_, t⟩, _⟩ => a5Gauge444 t j
    have hAt := congrFun hEq x
    rw [(hMkEq 5 a5ElemA a5Gauge444).1, (hMkEq 5 a5ElemA a5Gauge444).2,
      evalSubTNK_mkDiag_mixed (fun _ => 1) ![1, a5ElemA, 1] m hFull hCut x,
      evalSubTNK_mkDiag_mixed a5Gauge444 (fun _ => 1) m hFull hCut x] at hAt
    simp only [inv_one, Equiv.Perm.one_apply] at hAt
    dsimp only [x] at hAt
    simp only [perm_inv_apply_self, and_self, implies_true, ↓reduceIte] at hAt
    split_ifs at hAt with hYes
    · exact hYes
    · norm_num at hAt
  have hPE : (∀ a : Fin 3, m a = .full → (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) a * ((![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose)⁻¹ = 1) ∧
      (∀ a : Fin 3, m a ≠ .full → a5Gauge444 (m a).leftCut = a5Gauge444 (m hCut.choose).leftCut ∧
        a5Gauge444 (m a).rightCut = (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) a * ((![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose)⁻¹ * a5Gauge444 (m hCut.choose).leftCut) :=
    ⟨fun a ha => Equiv.ext fun y => by obtain ⟨j, rfl⟩ := (a5Gauge444 (m hCut.choose).leftCut).surjective y; exact (hMod1 j).1 a ha,
     fun a ha => ⟨Equiv.ext fun j => ((hMod1 j).2 a ha).1, Equiv.ext fun j => ((hMod1 j).2 a ha).2⟩⟩
  have hV0 : (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) 0 = 1 := rfl
  have hV1 : (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) 1 = a5ElemA := rfl
  have hV2 : (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) 2 = 1 := rfl
  rw [show m = ![m 0, m 1, m 2] by funext i; fin_cases i <;> rfl]
  have hNoBoth : ¬ (m 1 = .full ∧ (m 0 = .full ∨ m 2 = .full)) := by
    rintro ⟨h1, h0 | h2⟩
    · have hF1 : a5ElemA = (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose := mul_inv_eq_one.mp (hPE.1 1 h1)
      have hF0 : (1 : Equiv.Perm (Fin 5)) = (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose := mul_inv_eq_one.mp (hPE.1 0 h0)
      have hAB : a5ElemA = 1 := hF1.trans hF0.symm; revert hAB; decide
    · have hF1 : a5ElemA = (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose := mul_inv_eq_one.mp (hPE.1 1 h1)
      have hF2 : (1 : Equiv.Perm (Fin 5)) = (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose := mul_inv_eq_one.mp (hPE.1 2 h2)
      have hAB : a5ElemA = 1 := hF1.trans hF2.symm; revert hAB; decide
  by_cases hm1 : m 1 = .full
  · have hm0 : m 0 ≠ .full := fun h => hNoBoth ⟨hm1, Or.inl h⟩; have hm2 : m 2 ≠ .full := fun h => hNoBoth ⟨hm1, Or.inr h⟩
    have hi0 : hFull.choose = 1 := by
      have hf := hFull.choose_spec
      generalize hFull.choose = idx at hf ⊢
      fin_cases idx <;> simp_all
    have h0Eq := hPE.2 0 hm0; have h2Eq := hPE.2 2 hm2
    simp only [hi0, hV0, hV1, one_mul] at h0Eq
    simp only [hi0, hV2, hV1, one_mul] at h2Eq
    have hL02 : a5Gauge444 (m 0).leftCut = a5Gauge444 (m 2).leftCut := h0Eq.1.trans h2Eq.1.symm
    have hR0 : a5Gauge444 (m 0).rightCut = a5ElemA⁻¹ * a5Gauge444 (m 0).leftCut := by rw [h0Eq.1]; exact h0Eq.2
    have hR2 : a5Gauge444 (m 2).rightCut = a5ElemA⁻¹ * a5Gauge444 (m 2).leftCut := by rw [h2Eq.1]; exact h2Eq.2
    have hm0' : m 0 = .c01 ∨ m 0 = .c23 := by
      revert hm0 hR0; cases m 0 <;> simp [ArmMode.leftCut, ArmMode.rightCut] <;> decide
    have hm2' : m 2 = .c01 ∨ m 2 = .c23 := by
      revert hm2 hR2; cases m 2 <;> simp [ArmMode.leftCut, ArmMode.rightCut] <;> decide
    have hNe02 : a5Gauge444 0 ≠ a5Gauge444 2 := by decide
    rcases hm0' with h0' | h0' <;> rcases hm2' with h2' | h2'
    · simp [hm1, h0', h2', compatMixedModes444]
    · rw [h0', h2'] at hL02; exact absurd hL02 hNe02
    · rw [h0', h2'] at hL02; exact absurd hL02.symm hNe02
    · simp [hm1, h0', h2', compatMixedModes444]
  · have hi0 : hFull.choose = 0 ∨ hFull.choose = 2 := by
      have hf := hFull.choose_spec
      generalize hFull.choose = idx at hf ⊢
      fin_cases idx <;> simp_all
    have hB : (![1, a5ElemA, 1] : Fin 3 → Equiv.Perm (Fin 5)) hFull.choose = 1 := by
      rcases hi0 with h' | h'
      · rw [h']; exact hV0
      · rw [h']; exact hV2
    have hm0 : m 0 = .full := by
      by_contra hNe; have h0Eq := hPE.2 0 hNe; simp only [hB, inv_one, hV0, mul_one, one_mul] at h0Eq
      have hLR := h0Eq.2.trans h0Eq.1.symm; revert hNe hLR; cases m 0 <;> simp [ArmMode.leftCut, ArmMode.rightCut] <;> decide
    have hm2 : m 2 = .full := by
      by_contra hNe; have h2Eq := hPE.2 2 hNe; simp only [hB, inv_one, hV2, mul_one, one_mul] at h2Eq
      have hLR := h2Eq.2.trans h2Eq.1.symm; revert hNe hLR; cases m 2 <;> simp [ArmMode.leftCut, ArmMode.rightCut] <;> decide
    have h1Eq := hPE.2 1 hm1; simp only [hB, inv_one, hV1, mul_one] at h1Eq
    have hR1 : a5Gauge444 (m 1).rightCut = a5ElemA * a5Gauge444 (m 1).leftCut := by rw [h1Eq.1]; exact h1Eq.2
    have hm1' : m 1 = .c01 ∨ m 1 = .c23 := by
      revert hm1 hR1; cases m 1 <;> simp [ArmMode.leftCut, ArmMode.rightCut] <;> decide
    rcases hm1' with h1' | h1' <;> simp [hm0, hm2, h1', compatMixedModes444]

end Theta444Concrete

end ThreeArmCosetsAndA5
end R17
end Causality
