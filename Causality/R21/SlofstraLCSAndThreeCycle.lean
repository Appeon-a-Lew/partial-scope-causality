import Causality.TCAllCyclesPureSyntaxAndGuardRealization
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Basic.Complex.Basic

/-!
# Track 21A, Part 1 (Module #154a): Binary Slofstra LCS Solution Group & The 3-Cycle Boolean-Cube Compiler
(`Causality.R21.SlofstraLCSAndThreeCycle`)

Formalizes §§1.1–1.2 of `21a-undecidability-lcs-semigroup.md` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — `BinaryLCS`, Solution Group `L.SolutionGroup`, `LCSRep`, & `SlofstraFiniteDimTrivialK`:**
   - `Primcodable`-friendly `BinaryLCS` (`numVars : ℕ`, `constraints : List (ℕ × ℕ × ℕ × Bool)`),
     automatically padded to `symCount L := max 4 (L.numVars + 2) ≥ 4` so `m = 2*(n-1) ≥ 6` holds
     unconditionally for EVERY `L : BinaryLCS`.
   - Solution group `L.SolutionGroup := PresentedGroup L.relators` and explicit matrix
     representation structure `LCSRep K L d`, with exact equivalence
     `exists_glHom_genJ_ne_one_iff_exists_lcsRep` and `slofstraFiniteDimTrivialK_iff_lcsRep`.
   - Exact real/complex equivalence `slofstra_real_iff_complex : SlofstraFiniteDimTrivialK ℝ L ↔ SlofstraFiniteDimTrivialK ℂ L`
     via the `ℂ ↪ M_2(ℝ)` realification homomorphism and `ℝ ↪ ℂ` scalar extension.
   - Homogeneous degree-2 commuting-pair relation set `L.relSet` with the pair-commutativity
     invariant (`relSet_comm_ac`, `relSet_comm_bd`).

2. **Part 2 — The Simple Planar Unicyclic 2-Ary Graph `G(L)` & Connected Tree Premises `S(L)`:**
   - `ThreeCycleSite L` (`3 + 6*(n-1)` sites: 3 cycle hubs + `2*(n-1)` degree-1 leaves per hub),
     `ThreeCycleWire L` (`3 + 6*(n-1)` wires, every wire of exact degree 2!), incidence `threeCycleInc L`,
     and ownership map `threeCycleOwner L` with `threeCycleOwner_mem`.
   - Boolean-cube codewords `wMinus L i s`, `wPlus L i s` (`wMinus_subset_wPlus`) and flip-leaf
     sets `flipLeaves L i a c := wPlus L i c \ wMinus L i a`.
   - Connected tree premise family `threeCyclePrem L` and **`threeCyclePrem_wellFormed`**
     (`IsWellFormedInternalPrem (threeCycleInc L) (threeCyclePrem L)`), enabling immediate
     application of Module `#140` (`owned_PG_iff_hyperTNEntails`).
-/

set_option autoImplicit false

namespace Causality
namespace R21
namespace SlofstraLCSAndThreeCycle

open scoped BigOperators Classical Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCRealificationAndAffRel
open Causality.TCAllCyclesPureSyntaxAndGuardRealization

/-! ==========================================================================
## Part 1 — Binary LCS, Solution Group, `LCSRep`, and Real/Complex Equivalence
========================================================================== -/

section BinaryLCSCore

/-- A finite binary linear constraint system (LCS) of arity ≤ 3, in a `Primcodable`-friendly
representation: `numVars` is the number of variables and each tuple `(a, b, c, eps)` encodes
`x_a * x_b = x_c * J^eps` (with symbol indices `0 = E`, `1 = J`, `2 + j = x_j`). -/
structure BinaryLCS where
  numVars : ℕ
  constraints : List (ℕ × ℕ × ℕ × Bool)
  deriving DecidableEq, Repr

/-- Number of symbols `n := max 4 (L.numVars + 2)`. Automatically satisfies `4 ≤ n` so
`6 ≤ 2 * (n - 1)` holds for every `BinaryLCS` without side conditions. -/
def BinaryLCS.symCount (L : BinaryLCS) : ℕ :=
  max 4 (L.numVars + 2)

lemma BinaryLCS.four_le_symCount (L : BinaryLCS) : 4 ≤ L.symCount :=
  le_max_left 4 _

/-- Symbol alphabet `Σ = {E, J, x_1, …, x_{n-2}}` of size `L.symCount ≥ 4`. -/
abbrev Sym (L : BinaryLCS) : Type := Fin L.symCount

/-- Formal identity symbol `E` (index `0`). -/
def symE (L : BinaryLCS) : Sym L :=
  ⟨0, lt_of_lt_of_le (by decide : 0 < 4) L.four_le_symCount⟩

/-- Distinguished central involution symbol `J` (index `1`). -/
def symJ (L : BinaryLCS) : Sym L :=
  ⟨1, lt_of_lt_of_le (by decide : 1 < 4) L.four_le_symCount⟩

lemma symE_ne_symJ (L : BinaryLCS) : symE L ≠ symJ L := by
  intro h; have := congrArg Fin.val h; simp [symE, symJ] at this

lemma symJ_ne_symE (L : BinaryLCS) : symJ L ≠ symE L :=
  (symE_ne_symJ L).symm

/-- Safe decoding of a raw natural index into `Sym L` (out-of-range indices clamp to `symE L`). -/
def BinaryLCS.toSym (L : BinaryLCS) (k : ℕ) : Sym L :=
  if h : k < L.symCount then ⟨k, h⟩ else symE L

/-- Defining relators of the solution group `Γ(L)` inside `FreeGroup (Sym L)`. -/
def BinaryLCS.relators (L : BinaryLCS) : Set (FreeGroup (Sym L)) :=
  {FreeGroup.of (symE L)} ∪
  {w | ∃ s : Sym L, w = FreeGroup.of s * FreeGroup.of s} ∪
  {w | ∃ s : Sym L, w = FreeGroup.of (symJ L) * FreeGroup.of s *
        (FreeGroup.of (symJ L))⁻¹ * (FreeGroup.of s)⁻¹} ∪
  {w | ∃ c ∈ L.constraints,
    let a := L.toSym c.1
    let b := L.toSym c.2.1
    let cc := L.toSym c.2.2.1
    let j := if c.2.2.2 then symJ L else symE L
    w = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ ∨
    w = FreeGroup.of a * FreeGroup.of cc * (FreeGroup.of a)⁻¹ * (FreeGroup.of cc)⁻¹ ∨
    w = FreeGroup.of b * FreeGroup.of cc * (FreeGroup.of b)⁻¹ * (FreeGroup.of cc)⁻¹ ∨
    w = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of j)⁻¹ * (FreeGroup.of cc)⁻¹}

/-- The solution group `Γ(L)` of a binary LCS `L`. -/
abbrev BinaryLCS.SolutionGroup (L : BinaryLCS) : Type :=
  PresentedGroup L.relators

/-- Canonical generator corresponding to symbol `s ∈ Σ` in `L.SolutionGroup`. -/
def BinaryLCS.gen (L : BinaryLCS) (s : Sym L) : L.SolutionGroup :=
  PresentedGroup.of s

/-- Distinguished central generator `J ∈ Γ(L)`. -/
def BinaryLCS.genJ (L : BinaryLCS) : L.SolutionGroup :=
  L.gen (symJ L)

/-- Every finite-dimensional `K`-linear representation of `Γ(L)` sends `J` to `1`. -/
def SlofstraFiniteDimTrivialK (K : Type*) [Field K] (L : BinaryLCS) : Prop :=
  ∀ (d : ℕ+), ∀ (ρ : L.SolutionGroup →* Matrix.GeneralLinearGroup (Fin d) K), ρ L.genJ = 1

/-- Explicit `d × d` matrix representation of the binary LCS `L` over a field `K`. -/
structure LCSRep (K : Type*) [Field K] (L : BinaryLCS) (d : ℕ+) where
  mat : Sym L → Matrix (Fin d) (Fin d) K
  mat_E : mat (symE L) = 1
  mat_sq : ∀ s : Sym L, mat s * mat s = 1
  mat_J_comm : ∀ s : Sym L, mat (symJ L) * mat s = mat s * mat (symJ L)
  mat_constraint : ∀ c ∈ L.constraints,
    let a := L.toSym c.1
    let b := L.toSym c.2.1
    let cc := L.toSym c.2.2.1
    let j := if c.2.2.2 then symJ L else symE L
    mat a * mat b = mat b * mat a ∧
    mat a * mat cc = mat cc * mat a ∧
    mat b * mat cc = mat cc * mat b ∧
    mat a * mat b = mat cc * mat j

/-- An involution `M : Matrix (Fin d) (Fin d) K` (`M * M = 1`) as an element of `GL(d, K)`. -/
def involToGL {K : Type*} [Field K] {d : ℕ+} (M : Matrix (Fin d) (Fin d) K) (hM : M * M = 1) :
    Matrix.GeneralLinearGroup (Fin d) K :=
  ⟨M, M, hM, hM⟩

@[simp]
lemma involToGL_val {K : Type*} [Field K] {d : ℕ+} (M : Matrix (Fin d) (Fin d) K) (hM : M * M = 1) :
    ((involToGL M hM : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) = M := rfl

@[simp]
lemma involToGL_inv_val {K : Type*} [Field K] {d : ℕ+} (M : Matrix (Fin d) (Fin d) K) (hM : M * M = 1) :
    (((involToGL M hM)⁻¹ : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) = M := rfl

/-- Universal-property lift of an explicit `LCSRep K L d` to `L.SolutionGroup →* GL(d, K)`. -/
noncomputable def LCSRep.toGLHom {K : Type*} [Field K] {L : BinaryLCS} {d : ℕ+}
    (R : LCSRep K L d) : L.SolutionGroup →* Matrix.GeneralLinearGroup (Fin d) K :=
  PresentedGroup.toGroup (f := fun s => involToGL (R.mat s) (R.mat_sq s)) <| by
    intro r hr
    have hcomm : ∀ x y : Sym L, R.mat x * R.mat y = R.mat y * R.mat x →
        FreeGroup.lift (fun s => involToGL (R.mat s) (R.mat_sq s))
          (FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹) = 1 := by
      intro x y hxy
      apply Units.ext
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Units.val_mul, Units.val_one,
        involToGL_val, involToGL_inv_val]
      calc R.mat x * R.mat y * R.mat x * R.mat y
          = R.mat y * R.mat x * R.mat x * R.mat y := by rw [hxy]
        _ = R.mat y * (R.mat x * R.mat x) * R.mat y := by simp only [Matrix.mul_assoc]
        _ = R.mat y * R.mat y := by rw [R.mat_sq x, Matrix.mul_one]
        _ = 1 := R.mat_sq y
    rcases hr with ((hrE | hrSq) | hrJ) | hrC
    · rw [Set.mem_singleton_iff] at hrE; subst hrE
      apply Units.ext
      simp [FreeGroup.lift_apply_of, R.mat_E]
    · rcases hrSq with ⟨s, rfl⟩
      apply Units.ext
      simp [FreeGroup.lift_apply_of, R.mat_sq s]
    · rcases hrJ with ⟨s, rfl⟩
      exact hcomm (symJ L) s (R.mat_J_comm s)
    · rcases hrC with ⟨c, hc, hrel⟩
      obtain ⟨hab, hac, hbc, hprod⟩ := R.mat_constraint c hc
      rcases hrel with rfl | rfl | rfl | rfl
      · exact hcomm _ _ hab
      · exact hcomm _ _ hac
      · exact hcomm _ _ hbc
      · apply Units.ext
        simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Units.val_mul, Units.val_one,
          involToGL_val, involToGL_inv_val]
        calc R.mat (L.toSym c.1) * R.mat (L.toSym c.2.1) *
              R.mat (if c.2.2.2 then symJ L else symE L) * R.mat (L.toSym c.2.2.1)
            = (R.mat (L.toSym c.2.2.1) * R.mat (if c.2.2.2 then symJ L else symE L)) *
              R.mat (if c.2.2.2 then symJ L else symE L) * R.mat (L.toSym c.2.2.1) := by rw [hprod]
          _ = R.mat (L.toSym c.2.2.1) *
              (R.mat (if c.2.2.2 then symJ L else symE L) *
                R.mat (if c.2.2.2 then symJ L else symE L)) * R.mat (L.toSym c.2.2.1) := by
              simp only [Matrix.mul_assoc]
          _ = R.mat (L.toSym c.2.2.1) * R.mat (L.toSym c.2.2.1) := by
              rw [R.mat_sq, Matrix.mul_one]
          _ = 1 := R.mat_sq _

lemma LCSRep.toGLHom_gen {K : Type*} [Field K] {L : BinaryLCS} {d : ℕ+}
    (R : LCSRep K L d) (s : Sym L) :
    ((R.toGLHom (L.gen s) : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) =
      R.mat s := by
  unfold LCSRep.toGLHom BinaryLCS.gen
  rw [PresentedGroup.toGroup.of]
  rfl

/-- Extract an explicit `LCSRep K L d` from any homomorphism `ρ : L.SolutionGroup →* GL(d, K)`. -/
def LCSRep.ofGLHom {K : Type*} [Field K] {L : BinaryLCS} {d : ℕ+}
    (ρ : L.SolutionGroup →* Matrix.GeneralLinearGroup (Fin d) K) : LCSRep K L d := by
  have hrel : ∀ w ∈ L.relators, FreeGroup.lift (fun s => ρ (L.gen s)) w = 1 := by
    intro w hw
    have hcomp : FreeGroup.lift (fun s => ρ (L.gen s)) = ρ.comp (PresentedGroup.mk L.relators) := by
      apply FreeGroup.ext_hom; intro s; rw [FreeGroup.lift_apply_of]; rfl
    rw [hcomp, MonoidHom.comp_apply, PresentedGroup.one_of_mem hw, map_one]
  have hmatE : ((ρ (L.gen (symE L)) : Matrix.GeneralLinearGroup (Fin d) K) :
      Matrix (Fin d) (Fin d) K) = 1 := by
    have h1 := hrel (FreeGroup.of (symE L)) (Or.inl (Or.inl (Or.inl (Set.mem_singleton _))))
    rw [FreeGroup.lift_apply_of] at h1
    exact congrArg Units.val h1
  have hmatSq : ∀ s : Sym L,
      ((ρ (L.gen s) : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) *
      ((ρ (L.gen s) : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) = 1 := by
    intro s
    have h1 := hrel (FreeGroup.of s * FreeGroup.of s) (Or.inl (Or.inl (Or.inr ⟨s, rfl⟩)))
    simp only [map_mul, FreeGroup.lift_apply_of] at h1
    exact congrArg Units.val h1
  have hcomm_of_rel : ∀ x y : Sym L,
      FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹ ∈ L.relators →
      ((ρ (L.gen x) : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) *
      ((ρ (L.gen y) : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) =
      ((ρ (L.gen y) : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) *
      ((ρ (L.gen x) : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) := by
    intro x y hmem
    have h1 := hrel _ hmem
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at h1
    have h2 : ρ (L.gen x) * ρ (L.gen y) = ρ (L.gen y) * ρ (L.gen x) := by
      have h3 : (ρ (L.gen x) * ρ (L.gen y) * (ρ (L.gen x))⁻¹ * (ρ (L.gen y))⁻¹) *
          (ρ (L.gen y) * ρ (L.gen x)) = 1 * (ρ (L.gen y) * ρ (L.gen x)) := by rw [h1]
      simpa [mul_assoc] using h3
    exact congrArg Units.val h2
  refine
    { mat := fun s => ((ρ (L.gen s) : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K)
      mat_E := hmatE
      mat_sq := hmatSq
      mat_J_comm := fun s => hcomm_of_rel (symJ L) s (Or.inl (Or.inr ⟨s, rfl⟩))
      mat_constraint := ?_ }
  intro c hc
  refine ⟨hcomm_of_rel _ _ (Or.inr ⟨c, hc, Or.inl rfl⟩),
          hcomm_of_rel _ _ (Or.inr ⟨c, hc, Or.inr (Or.inl rfl)⟩),
          hcomm_of_rel _ _ (Or.inr ⟨c, hc, Or.inr (Or.inr (Or.inl rfl))⟩), ?_⟩
  have h1 := hrel _ (Or.inr ⟨c, hc, Or.inr (Or.inr (Or.inr rfl))⟩)
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at h1
  have h2 : ρ (L.gen (L.toSym c.1)) * ρ (L.gen (L.toSym c.2.1)) =
      ρ (L.gen (L.toSym c.2.2.1)) * ρ (L.gen (if c.2.2.2 then symJ L else symE L)) := by
    have h3 : (ρ (L.gen (L.toSym c.1)) * ρ (L.gen (L.toSym c.2.1)) *
        (ρ (L.gen (if c.2.2.2 then symJ L else symE L)))⁻¹ *
        (ρ (L.gen (L.toSym c.2.2.1)))⁻¹) *
        (ρ (L.gen (L.toSym c.2.2.1)) * ρ (L.gen (if c.2.2.2 then symJ L else symE L))) =
        1 * (ρ (L.gen (L.toSym c.2.2.1)) * ρ (L.gen (if c.2.2.2 then symJ L else symE L))) := by
      rw [h1]
    simpa [mul_assoc] using h3
  exact congrArg Units.val h2

/-- Exact equivalence between `PresentedGroup` homomorphisms with `ρ genJ ≠ 1` and `LCSRep` with `M J ≠ 1`. -/
theorem exists_glHom_genJ_ne_one_iff_exists_lcsRep (K : Type*) [Field K] (L : BinaryLCS) (d : ℕ+) :
    (∃ ρ : L.SolutionGroup →* Matrix.GeneralLinearGroup (Fin d) K, ρ L.genJ ≠ 1) ↔
      (∃ R : LCSRep K L d, R.mat (symJ L) ≠ 1) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨LCSRep.ofGLHom ρ, fun h => hρ (Units.ext h)⟩
  · rintro ⟨R, hR⟩
    refine ⟨R.toGLHom, fun h => hR ?_⟩
    have h1 := congrArg Units.val h
    rw [BinaryLCS.genJ, R.toGLHom_gen (symJ L)] at h1
    exact h1

/-- Characterize `SlofstraFiniteDimTrivialK` directly in terms of `LCSRep`. -/
theorem slofstraFiniteDimTrivialK_iff_lcsRep (K : Type*) [Field K] (L : BinaryLCS) :
    SlofstraFiniteDimTrivialK K L ↔ ∀ (d : ℕ+) (R : LCSRep K L d), R.mat (symJ L) = 1 := by
  constructor
  · intro h d R
    have h1 := h d R.toGLHom
    have h2 := congrArg Units.val h1
    rw [BinaryLCS.genJ, R.toGLHom_gen (symJ L)] at h2
    exact h2
  · intro h d ρ
    exact Units.ext (h d (LCSRep.ofGLHom ρ))

/-! ### Exact Real/Complex Equivalence (`slofstra_real_iff_complex`) -/

/-- The standard `ℂ ↪ M_2(ℝ)` realification of a `d × d` complex matrix into a `(d * 2) × (d * 2)`
real matrix via `a + bi ↦ [[a, -b], [b, a]]`. -/
def realifyMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ :=
  Matrix.of fun i j =>
    let r := (finProdFinEquiv.symm i).1
    let p := (finProdFinEquiv.symm i).2
    let c := (finProdFinEquiv.symm j).1
    let q := (finProdFinEquiv.symm j).2
    if p = 0 then (if q = 0 then (M r c).re else -(M r c).im)
    else (if q = 0 then (M r c).im else (M r c).re)

lemma realifyMat_one {d : ℕ} :
    realifyMat (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext i j
  simp only [realifyMat, Matrix.of_apply, Matrix.one_apply]
  generalize h1 : finProdFinEquiv.symm i = rp
  generalize h2 : finProdFinEquiv.symm j = cq
  have hij : (i = j) ↔ (rp = cq) := by
    rw [← h1, ← h2]; exact finProdFinEquiv.symm.injective.eq_iff.symm
  rcases rp with ⟨r, p⟩; rcases cq with ⟨c, q⟩
  simp only [hij, Prod.mk.injEq]
  fin_cases p <;> fin_cases q <;> by_cases hrc : r = c <;> simp [hrc]

lemma realifyMat_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    realifyMat (A * B) = realifyMat A * realifyMat B := by
  ext i j
  simp only [realifyMat, Matrix.of_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  generalize h1 : finProdFinEquiv.symm i = rp
  generalize h2 : finProdFinEquiv.symm j = cq
  rcases rp with ⟨r, p⟩; rcases cq with ⟨c, q⟩
  simp only [Equiv.symm_apply_apply]
  fin_cases p <;> fin_cases q
  · simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Complex.re_sum,
      Complex.mul_re, one_ne_zero]
    apply Finset.sum_congr rfl; intro m _; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, Complex.im_sum, Complex.mul_im, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, Complex.im_sum, Complex.mul_im]
    apply Finset.sum_congr rfl; intro m _; ring
  · simp only [Fin.mk_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      Complex.re_sum, Complex.mul_re]
    apply Finset.sum_congr rfl; intro m _; ring

lemma realifyMat_injective {d : ℕ} :
    Function.Injective (realifyMat (d := d)) := by
  intro A B h
  ext r c
  apply Complex.ext
  · have h00 := congrFun (congrFun h (finProdFinEquiv (r, 0))) (finProdFinEquiv (c, 0))
    simp only [realifyMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte] at h00
    exact h00
  · have h10 := congrFun (congrFun h (finProdFinEquiv (r, 1))) (finProdFinEquiv (c, 0))
    simp only [realifyMat, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, one_ne_zero,
      ↓reduceIte] at h10
    exact h10

/-- **Exact Real/Complex Equivalence (`slofstra_real_iff_complex`):**
`Γ(L)` has trivial `J` in all finite-dimensional real representations iff it has trivial `J` in
all finite-dimensional complex representations (via `ℂ ↪ M_2(ℝ)` and `ℝ ↪ ℂ`). -/
theorem slofstra_real_iff_complex (L : BinaryLCS) :
    SlofstraFiniteDimTrivialK ℝ L ↔ SlofstraFiniteDimTrivialK ℂ L := by
  rw [slofstraFiniteDimTrivialK_iff_lcsRep ℝ L, slofstraFiniteDimTrivialK_iff_lcsRep ℂ L]
  constructor
  · intro hR d R
    let Rℝ : LCSRep ℝ L ⟨(d : ℕ) * 2, Nat.mul_pos d.pos (by decide)⟩ :=
      { mat := fun s => realifyMat (R.mat s)
        mat_E := (congrArg realifyMat R.mat_E).trans realifyMat_one
        mat_sq := fun s =>
          (realifyMat_mul (R.mat s) (R.mat s)).symm.trans
            ((congrArg realifyMat (R.mat_sq s)).trans realifyMat_one)
        mat_J_comm := fun s =>
          (realifyMat_mul _ _).symm.trans
            ((congrArg realifyMat (R.mat_J_comm s)).trans (realifyMat_mul _ _))
        mat_constraint := fun c hc => by
          obtain ⟨h1, h2, h3, h4⟩ := R.mat_constraint c hc
          exact ⟨(realifyMat_mul _ _).symm.trans ((congrArg realifyMat h1).trans (realifyMat_mul _ _)),
                 (realifyMat_mul _ _).symm.trans ((congrArg realifyMat h2).trans (realifyMat_mul _ _)),
                 (realifyMat_mul _ _).symm.trans ((congrArg realifyMat h3).trans (realifyMat_mul _ _)),
                 (realifyMat_mul _ _).symm.trans ((congrArg realifyMat h4).trans (realifyMat_mul _ _))⟩ }
    have hJ : realifyMat (R.mat (symJ L)) = realifyMat (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [realifyMat_one]; exact hR ⟨(d : ℕ) * 2, Nat.mul_pos d.pos (by decide)⟩ Rℝ
    exact realifyMat_injective hJ
  · intro hC d R
    let liftMat : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℂ :=
      fun M => M.map Complex.ofRealHom
    let Rℂ : LCSRep ℂ L d :=
      { mat := fun s => liftMat (R.mat s)
        mat_E := by simp [liftMat, R.mat_E]
        mat_sq := fun s => by simp [liftMat, ← Matrix.map_mul, R.mat_sq s]
        mat_J_comm := fun s => by simp [liftMat, ← Matrix.map_mul, R.mat_J_comm s]
        mat_constraint := fun c hc => by
          obtain ⟨h1, h2, h3, h4⟩ := R.mat_constraint c hc
          exact ⟨by simp [liftMat, ← Matrix.map_mul, h1],
                 by simp [liftMat, ← Matrix.map_mul, h2],
                 by simp [liftMat, ← Matrix.map_mul, h3],
                 by simp [liftMat, ← Matrix.map_mul, h4]⟩ }
    have hJ : liftMat (R.mat (symJ L)) = liftMat 1 := by
      simpa [liftMat] using hC d Rℂ
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun hJ i) j)

/-! ### Homogeneous Degree-2 Commuting-Pair Relation Set `L.relSet` -/

/-- The finite list of homogeneous degree-2 commuting-pair relations `(a, b, c, d)` encoding
`a * b = c * d` with `[a, c] = 1` and `[b, d] = 1` (§1.1 of `21a-undecidability-lcs-semigroup.md`). -/
def BinaryLCS.relList (L : BinaryLCS) : List (Sym L × Sym L × Sym L × Sym L) :=
  let allSyms : List (Sym L) := List.finRange L.symCount
  let eRels := allSyms.filter (fun s => decide (s ≠ symE L)) |>.flatMap fun s =>
    [(symE L, s, s, symE L), (s, s, symE L, symE L)]
  let jRels := allSyms.filter (fun s => decide (s ≠ symE L ∧ s ≠ symJ L)) |>.map fun s =>
    (symJ L, s, s, symJ L)
  let cRels := L.constraints.flatMap fun c =>
    let a := L.toSym c.1
    let b := L.toSym c.2.1
    let cc := L.toSym c.2.2.1
    let j := if c.2.2.2 then symJ L else symE L
    [(a, b, b, a), (a, cc, cc, a), (b, cc, cc, b), (a, b, cc, j)]
  eRels ++ jRels ++ cRels

/-- Finset version of `L.relList`. -/
def BinaryLCS.relSet (L : BinaryLCS) : Finset (Sym L × Sym L × Sym L × Sym L) :=
  L.relList.toFinset

lemma mem_relSet_commE {L : BinaryLCS} {s : Sym L} (hs : s ≠ symE L) :
    (symE L, s, s, symE L) ∈ L.relSet := by
  simp only [BinaryLCS.relSet, BinaryLCS.relList, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl ⟨s, hs, Or.inl rfl⟩)

lemma mem_relSet_sq {L : BinaryLCS} {s : Sym L} (hs : s ≠ symE L) :
    (s, s, symE L, symE L) ∈ L.relSet := by
  simp only [BinaryLCS.relSet, BinaryLCS.relList, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl ⟨s, hs, Or.inr rfl⟩)

lemma mem_relSet_commJ {L : BinaryLCS} {s : Sym L} (hsE : s ≠ symE L) (hsJ : s ≠ symJ L) :
    (symJ L, s, s, symJ L) ∈ L.relSet := by
  simp only [BinaryLCS.relSet, BinaryLCS.relList, List.mem_toFinset, List.mem_append,
    List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨s, ⟨hsE, hsJ⟩, rfl⟩)

lemma mem_relSet_constraint {L : BinaryLCS} {c : ℕ × ℕ × ℕ × Bool} (hc : c ∈ L.constraints) :
    let a := L.toSym c.1
    let b := L.toSym c.2.1
    let cc := L.toSym c.2.2.1
    let j := if c.2.2.2 then symJ L else symE L
    (a, b, b, a) ∈ L.relSet ∧
    (a, cc, cc, a) ∈ L.relSet ∧
    (b, cc, cc, b) ∈ L.relSet ∧
    (a, b, cc, j) ∈ L.relSet := by
  dsimp only
  simp only [BinaryLCS.relSet, BinaryLCS.relList, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨Or.inr ⟨c, hc, Or.inl rfl⟩,
         Or.inr ⟨c, hc, Or.inr (Or.inl rfl)⟩,
         Or.inr ⟨c, hc, Or.inr (Or.inr (Or.inl rfl))⟩,
         Or.inr ⟨c, hc, Or.inr (Or.inr (Or.inr rfl))⟩⟩

/-- Every relation `(a, b, c, d) ∈ L.relSet` holds in any `LCSRep K L d` AND satisfies the
pair-commutativity invariants `M a * M c = M c * M a` and `M b * M d = M d * M b`! -/
theorem LCSRep.relSet_spec {K : Type*} [Field K] {L : BinaryLCS} {d : ℕ+}
    (R : LCSRep K L d) {a b c d' : Sym L} (h : (a, b, c, d') ∈ L.relSet) :
    R.mat a * R.mat b = R.mat c * R.mat d' ∧
    R.mat a * R.mat c = R.mat c * R.mat a ∧
    R.mat b * R.mat d' = R.mat d' * R.mat b := by
  simp only [BinaryLCS.relSet, BinaryLCS.relList, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ((⟨s, _, (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)⟩) |
                 ⟨s, _, rfl, rfl, rfl, rfl⟩) |
                ⟨con, hcon, hrel⟩
  · simp [R.mat_E]
  · simp [R.mat_E, R.mat_sq]
  · exact ⟨R.mat_J_comm s, R.mat_J_comm s, (R.mat_J_comm s).symm⟩
  · obtain ⟨hab, hac, hbc, hprod⟩ := R.mat_constraint con hcon
    rcases hrel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨hab, hab, hab.symm⟩
    · exact ⟨hac, hac, hac.symm⟩
    · exact ⟨hbc, hbc, hbc.symm⟩
    · refine ⟨hprod, hac, ?_⟩
      cases con.2.2.2
      · simp [R.mat_E]
      · exact (R.mat_J_comm _).symm

end BinaryLCSCore

/-! ==========================================================================
## Part 2 — The 3-Cycle Boolean-Cube Graph `G(L)` & Connected Tree Premises
========================================================================== -/

section ThreeCycleGraph

/-- Distinguished "top" symbol of hub `i : Fin 3`: `J` on hub `0`, and `E` on hubs `1, 2`. -/
def hubTopSym (L : BinaryLCS) (i : Fin 3) : Sym L :=
  if i = 0 then symJ L else symE L

@[simp] lemma hubTopSym_zero (L : BinaryLCS) : hubTopSym L 0 = symJ L := rfl
@[simp] lemma hubTopSym_one (L : BinaryLCS) : hubTopSym L 1 = symE L := rfl
@[simp] lemma hubTopSym_two (L : BinaryLCS) : hubTopSym L 2 = symE L := rfl

/-- Selector leaf attached to hub `i : Fin 3`:
- `left s hs` (`s ≠ E`) in `L^{(i)}`,
- `right s hs` (`s ≠ hubTopSym L i`) in `R^{(i)}`. -/
inductive HubLeaf (L : BinaryLCS) (i : Fin 3) : Type where
  | left (s : Sym L) (hs : s ≠ symE L) : HubLeaf L i
  | right (s : Sym L) (hs : s ≠ hubTopSym L i) : HubLeaf L i
  deriving DecidableEq

/-- Equivalence `HubLeaf L i ≃ {s // s ≠ E} ⊕ {s // s ≠ hubTopSym L i}`. -/
def hubLeafEquiv (L : BinaryLCS) (i : Fin 3) :
    HubLeaf L i ≃ { s : Sym L // s ≠ symE L } ⊕ { s : Sym L // s ≠ hubTopSym L i } where
  toFun
    | .left s hs => Sum.inl ⟨s, hs⟩
    | .right s hs => Sum.inr ⟨s, hs⟩
  invFun
    | Sum.inl ⟨s, hs⟩ => .left s hs
    | Sum.inr ⟨s, hs⟩ => .right s hs
  left_inv := fun ℓ => by cases ℓ <;> rfl
  right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance instFintypeHubLeaf (L : BinaryLCS) (i : Fin 3) : Fintype (HubLeaf L i) :=
  Fintype.ofEquiv _ (hubLeafEquiv L i).symm

lemma card_hubLeaf (L : BinaryLCS) (i : Fin 3) :
    Fintype.card (HubLeaf L i) = 2 * (L.symCount - 1) := by
  have hne : ∀ x : Sym L, Fintype.card { s : Sym L // s ≠ x } = L.symCount - 1 := by
    intro x
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ : Finset (Sym L)).filter (fun s => s ≠ x) = Finset.univ.erase x := by
      ext s; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_congr (hubLeafEquiv L i), Fintype.card_sum,
    hne (symE L), hne (hubTopSym L i)]
  omega

lemma six_le_card_hubLeaf (L : BinaryLCS) (i : Fin 3) :
    6 ≤ Fintype.card (HubLeaf L i) := by
  rw [card_hubLeaf]; have := L.four_le_symCount; omega

/-- Sites (vertices) of the simple planar unicyclic 2-ary graph `G(L)`:
the 3 cycle hubs `H_0, H_1, H_2` and `2*(n-1)` degree-1 selector leaves per hub. -/
inductive ThreeCycleSite (L : BinaryLCS) : Type where
  | hub (i : Fin 3) : ThreeCycleSite L
  | leaf (i : Fin 3) (ℓ : HubLeaf L i) : ThreeCycleSite L
  deriving DecidableEq

/-- Wires (2-ary edges) of `G(L)`:
3 cycle edges `cyc i = (H_i, H_{i+1})` and `6*(n-1)` leaf edges `leaf i ℓ = (H_i, leaf i ℓ)`. -/
inductive ThreeCycleWire (L : BinaryLCS) : Type where
  | cyc (i : Fin 3) : ThreeCycleWire L
  | leaf (i : Fin 3) (ℓ : HubLeaf L i) : ThreeCycleWire L
  deriving DecidableEq

/-- Equivalence `ThreeCycleSite L ≃ Fin 3 ⊕ Σ i : Fin 3, HubLeaf L i`. -/
def threeCycleSiteEquiv (L : BinaryLCS) :
    ThreeCycleSite L ≃ Fin 3 ⊕ (Σ i : Fin 3, HubLeaf L i) where
  toFun
    | .hub i => Sum.inl i
    | .leaf i ℓ => Sum.inr ⟨i, ℓ⟩
  invFun
    | Sum.inl i => .hub i
    | Sum.inr ⟨i, ℓ⟩ => .leaf i ℓ
  left_inv := fun e => by cases e <;> rfl
  right_inv := fun x => by rcases x with _ | ⟨_, _⟩ <;> rfl

/-- Equivalence `ThreeCycleWire L ≃ Fin 3 ⊕ Σ i : Fin 3, HubLeaf L i`. -/
def threeCycleWireEquiv (L : BinaryLCS) :
    ThreeCycleWire L ≃ Fin 3 ⊕ (Σ i : Fin 3, HubLeaf L i) where
  toFun
    | .cyc i => Sum.inl i
    | .leaf i ℓ => Sum.inr ⟨i, ℓ⟩
  invFun
    | Sum.inl i => .cyc i
    | Sum.inr ⟨i, ℓ⟩ => .leaf i ℓ
  left_inv := fun w => by cases w <;> rfl
  right_inv := fun x => by rcases x with _ | ⟨_, _⟩ <;> rfl

instance instFintypeThreeCycleSite (L : BinaryLCS) : Fintype (ThreeCycleSite L) :=
  Fintype.ofEquiv _ (threeCycleSiteEquiv L).symm

instance instFintypeThreeCycleWire (L : BinaryLCS) : Fintype (ThreeCycleWire L) :=
  Fintype.ofEquiv _ (threeCycleWireEquiv L).symm

instance instNonemptyThreeCycleSite (L : BinaryLCS) : Nonempty (ThreeCycleSite L) :=
  ⟨.hub 0⟩

lemma card_threeCycleSite (L : BinaryLCS) :
    Fintype.card (ThreeCycleSite L) = 3 + 6 * (L.symCount - 1) := by
  rw [Fintype.card_congr (threeCycleSiteEquiv L), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma]
  simp only [card_hubLeaf, Fin.sum_univ_three]
  omega

lemma card_threeCycleWire (L : BinaryLCS) :
    Fintype.card (ThreeCycleWire L) = 3 + 6 * (L.symCount - 1) := by
  rw [Fintype.card_congr (threeCycleWireEquiv L), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma]
  simp only [card_hubLeaf, Fin.sum_univ_three]
  omega

/-- Incidence map `threeCycleInc L : ThreeCycleSite L → Finset (ThreeCycleWire L)`.
Hub `i` touches incoming cycle wire `cyc (i + 2)`, outgoing cycle wire `cyc i`, and all its
leaves `leaf i ℓ`. Leaf `leaf i ℓ` touches only `{leaf i ℓ}`. -/
def threeCycleInc (L : BinaryLCS) : ThreeCycleSite L → Finset (ThreeCycleWire L)
  | .hub i =>
      insert (.cyc (i + 2)) (insert (.cyc i) (Finset.univ.image (ThreeCycleWire.leaf i)))
  | .leaf i ℓ => {.leaf i ℓ}

lemma cyc_mem_threeCycleInc_hub {L : BinaryLCS} {i j : Fin 3} :
    ThreeCycleWire.cyc j ∈ threeCycleInc L (.hub i) ↔ j = i + 2 ∨ j = i := by
  simp [threeCycleInc]

lemma leaf_mem_threeCycleInc_hub {L : BinaryLCS} {i j : Fin 3} {ℓ : HubLeaf L j} :
    ThreeCycleWire.leaf j ℓ ∈ threeCycleInc L (.hub i) ↔ j = i := by
  simp only [threeCycleInc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    reduceCtorEq, false_or]
  constructor
  · rintro ⟨ℓ', h⟩; cases h; rfl
  · rintro rfl; exact ⟨ℓ, rfl⟩

lemma mem_threeCycleInc_leaf {L : BinaryLCS} {i : Fin 3} {ℓ : HubLeaf L i} {w : ThreeCycleWire L} :
    w ∈ threeCycleInc L (.leaf i ℓ) ↔ w = .leaf i ℓ := by
  simp [threeCycleInc]

/-- Every wire in `G(L)` has exact degree `2` (pure 2-ary graph, ZERO arity ≥ 3 hyperedges). -/
theorem threeCycleInc_wire_deg_two (L : BinaryLCS) (w : ThreeCycleWire L) :
    legDeg (threeCycleInc L) w = 2 := by
  unfold legDeg incFactors
  cases w with
  | cyc j =>
    have hEq : Finset.univ.filter (fun e : ThreeCycleSite L =>
        ThreeCycleWire.cyc j ∈ threeCycleInc L e) = {.hub j, .hub (j + 1)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases e with
      | hub i =>
        rw [cyc_mem_threeCycleInc_hub]
        simp only [ThreeCycleSite.hub.injEq]
        fin_cases i <;> fin_cases j <;> decide
      | leaf i ℓ =>
        simp [threeCycleInc]
    rw [hEq, Finset.card_pair]
    intro h; have := ThreeCycleSite.hub.inj h; fin_cases j <;> exact absurd this (by decide)
  | leaf i ℓ =>
    have hEq : Finset.univ.filter (fun e : ThreeCycleSite L =>
        ThreeCycleWire.leaf i ℓ ∈ threeCycleInc L e) = {.hub i, .leaf i ℓ} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases e with
      | hub j =>
        rw [leaf_mem_threeCycleInc_hub]
        constructor
        · rintro rfl; exact Or.inl rfl
        · rintro (h | h); · exact (ThreeCycleSite.hub.inj h).symm
          · exact nomatch h
      | leaf j ℓ' =>
        rw [mem_threeCycleInc_leaf]
        constructor
        · intro h; cases h; exact Or.inr rfl
        · rintro (h | h); · exact nomatch h
          · cases h; rfl
    rw [hEq, Finset.card_pair]
    intro h; exact nomatch h

/-- Canonical wire ownership map `threeCycleOwner L` for Module `#140` (`ownedIncidenceADMG`). -/
def threeCycleOwner (L : BinaryLCS) : ThreeCycleWire L → ThreeCycleSite L
  | .cyc i => .hub i
  | .leaf i ℓ => .leaf i ℓ

theorem threeCycleOwner_mem (L : BinaryLCS) (w : ThreeCycleWire L) :
    w ∈ threeCycleInc L (threeCycleOwner L w) := by
  cases w with
  | cyc i => simp [threeCycleOwner, threeCycleInc]
  | leaf i ℓ => simp [threeCycleOwner, threeCycleInc]

/-! ### Boolean-Cube Codewords `wMinus`, `wPlus`, and Flip-Leaf Sets `flipLeaves` -/

/-- Low codeword `w_i^-(s) ⊆ HubLeaf L i`: `∅` if `s = E`, `{left s}` if `s ≠ E`. -/
def wMinus (L : BinaryLCS) (i : Fin 3) (s : Sym L) : Finset (HubLeaf L i) :=
  if h : s = symE L then ∅ else {HubLeaf.left s h}

/-- High codeword `w_i^+(s) ⊆ HubLeaf L i`: `univ` if `s = hubTopSym L i`, `univ \ {right s}` otherwise. -/
def wPlus (L : BinaryLCS) (i : Fin 3) (s : Sym L) : Finset (HubLeaf L i) :=
  if h : s = hubTopSym L i then Finset.univ else Finset.univ.erase (HubLeaf.right s h)

/-- Flip-leaf set `A^{(i)}_{a, c} := w_i^+(c) \ w_i^-(a)`. -/
def flipLeaves (L : BinaryLCS) (i : Fin 3) (a c : Sym L) : Finset (HubLeaf L i) :=
  wPlus L i c \ wMinus L i a

@[simp] lemma wMinus_symE (L : BinaryLCS) (i : Fin 3) :
    wMinus L i (symE L) = ∅ := by simp [wMinus]

@[simp] lemma wPlus_hubTopSym (L : BinaryLCS) (i : Fin 3) :
    wPlus L i (hubTopSym L i) = Finset.univ := by simp [wPlus]

lemma wMinus_subset_wPlus (L : BinaryLCS) (i : Fin 3) (a c : Sym L) :
    wMinus L i a ⊆ wPlus L i c := by
  intro ℓ hℓ
  unfold wMinus at hℓ
  split_ifs at hℓ with ha
  · exact False.elim (Finset.notMem_empty ℓ hℓ)
  · rw [Finset.mem_singleton] at hℓ; subst hℓ
    unfold wPlus
    split_ifs with hc
    · exact Finset.mem_univ _
    · exact Finset.mem_erase.mpr ⟨(by intro h; exact nomatch h), Finset.mem_univ _⟩

lemma wMinus_disjoint_flipLeaves (L : BinaryLCS) (i : Fin 3) (a c : Sym L) :
    Disjoint (wMinus L i a) (flipLeaves L i a c) :=
  Finset.disjoint_sdiff

lemma wMinus_union_flipLeaves (L : BinaryLCS) (i : Fin 3) (a c : Sym L) :
    wMinus L i a ∪ flipLeaves L i a c = wPlus L i c :=
  Finset.union_sdiff_of_subset (wMinus_subset_wPlus L i a c)

/-! ### Connected Tree Premise Family `threeCyclePrem L` & Well-Formedness -/

/-- Single-hub star site set `{hub i} ∪ {leaf i ℓ | ℓ ∈ F}`. -/
def starSites (L : BinaryLCS) (i : Fin 3) (F : Finset (HubLeaf L i)) :
    Finset (ThreeCycleSite L) :=
  insert (.hub i) (F.image (ThreeCycleSite.leaf i))

/-- 2-hub double-star site set `starSites L i F₁ ∪ starSites L (i + 1) F₂`. -/
def doubleStarSites (L : BinaryLCS) (i : Fin 3)
    (F₁ : Finset (HubLeaf L i)) (F₂ : Finset (HubLeaf L (i + 1))) :
    Finset (ThreeCycleSite L) :=
  starSites L i F₁ ∪ starSites L (i + 1) F₂

/-- Canonical boundary-open premise `(A, boundaryLegs (threeCycleInc L) A)`. -/
def boundaryPrem (L : BinaryLCS) (A : Finset (ThreeCycleSite L)) :
    Finset (ThreeCycleSite L) × Finset (ThreeCycleWire L) :=
  (A, boundaryLegs (threeCycleInc L) A)

/-- The complete connected-tree premise family `S(L)` of the 3-cycle Boolean-cube compiler:
1. 3 hub singletons `{H_0}, {H_1}, {H_2}`;
2. `3n` single-hub codeword equalities `S^{eq}_{i, s}`;
3. 2-hub relation scopes on `(H_0, H_1)` for all `(a, b, c, d) ∈ L.relSet`, and on `(H_1, H_2)` and
   `(H_2, H_0)` for `(E, s, s, E)` (`s ≠ E`). -/
def threeCyclePrem (L : BinaryLCS) :
    Finset (Finset (ThreeCycleSite L) × Finset (ThreeCycleWire L)) :=
  let hubPrems := (Finset.univ : Finset (Fin 3)).image fun i =>
    boundaryPrem L {.hub i}
  let eqPrems := ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Sym L))).image fun p =>
    boundaryPrem L (starSites L p.1 (flipLeaves L p.1 p.2 p.2))
  let rel01Prems := L.relSet.image fun r =>
    boundaryPrem L (doubleStarSites L 0
      (flipLeaves L 0 r.1 r.2.2.1) (flipLeaves L 1 r.2.1 r.2.2.2))
  let nonE : Finset (Sym L) := Finset.univ.filter (fun s => s ≠ symE L)
  let rel12Prems := nonE.image fun s =>
    boundaryPrem L (doubleStarSites L 1
      (flipLeaves L 1 (symE L) s) (flipLeaves L 2 s (symE L)))
  let rel20Prems := nonE.image fun s =>
    boundaryPrem L (doubleStarSites L 2
      (flipLeaves L 2 (symE L) s) (flipLeaves L 0 s (symE L)))
  hubPrems ∪ eqPrems ∪ rel01Prems ∪ rel12Prems ∪ rel20Prems

/-! #### General `boundaryLegs` and Exact Boundary Characterization for Stars / Double-Stars -/

lemma boundaryLegs_subset_biUnion {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] (inc : E → Finset L) (A : Finset E) :
    boundaryLegs inc A ⊆ A.biUnion inc := by
  intro w hw
  obtain ⟨⟨e, heA, hwe⟩, _⟩ := (Finset.mem_filter.mp hw).2
  exact Finset.mem_biUnion.mpr ⟨e, heA, hwe⟩

lemma boundaryLegs_isBoundaryClosed {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] (inc : E → Finset L) (A : Finset E) :
    IsBoundaryClosedAny inc A (boundaryLegs inc A) := by
  intro w hw e hwe
  obtain ⟨hwBi, hwNotB⟩ := Finset.mem_sdiff.mp hw
  rcases Finset.mem_biUnion.mp hwBi with ⟨e₀, he₀A, hwe₀⟩
  by_contra heNotA
  exact hwNotB (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨e₀, he₀A, hwe₀⟩, ⟨e, heNotA, hwe⟩⟩)

lemma mem_boundaryLegs_iff {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] (inc : E → Finset L) (A : Finset E) (w : L) :
    w ∈ boundaryLegs inc A ↔ (∃ e ∈ A, w ∈ inc e) ∧ (∃ e : E, e ∉ A ∧ w ∈ inc e) := by
  simp [boundaryLegs]

lemma leaf_mem_starSites_iff {L : BinaryLCS} {i j : Fin 3} {F : Finset (HubLeaf L i)}
    {ℓ : HubLeaf L j} :
    ThreeCycleSite.leaf j ℓ ∈ starSites L i F ↔ ∃ h : j = i, h ▸ ℓ ∈ F := by
  simp only [starSites, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or]
  constructor
  · rintro ⟨ℓ', hℓ'F, hEq⟩
    cases hEq
    exact ⟨rfl, hℓ'F⟩
  · rintro ⟨rfl, hℓF⟩
    exact ⟨ℓ, hℓF, rfl⟩

lemma hub_mem_starSites_iff {L : BinaryLCS} {i j : Fin 3} {F : Finset (HubLeaf L i)} :
    ThreeCycleSite.hub j ∈ starSites L i F ↔ j = i := by
  simp [starSites]

lemma leaf_internal_starSites {L : BinaryLCS} {i : Fin 3} {F : Finset (HubLeaf L i)}
    {ℓ : HubLeaf L i} (hℓ : ℓ ∈ F) :
    ThreeCycleWire.leaf i ℓ ∈
      (starSites L i F).biUnion (threeCycleInc L) \ boundaryLegs (threeCycleInc L) (starSites L i F) := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_iff]
  refine ⟨⟨.hub i, by simp [starSites], leaf_mem_threeCycleInc_hub.mpr rfl⟩, ?_⟩
  rintro ⟨_, e, heNot, hwe⟩
  cases e with
  | hub j =>
    have hji : i = j := leaf_mem_threeCycleInc_hub.mp hwe
    subst hji
    exact heNot (by simp [starSites])
  | leaf j ℓ' =>
    have hEq := mem_threeCycleInc_leaf.mp hwe
    cases hEq
    exact heNot (leaf_mem_starSites_iff.mpr ⟨rfl, hℓ⟩)

lemma starSites_isInternalConn (L : BinaryLCS) (i : Fin 3) (F : Finset (HubLeaf L i)) :
    IsInternalConn (threeCycleInc L) (starSites L i F) (boundaryLegs (threeCycleInc L) (starSites L i F)) := by
  refine ⟨⟨.hub i, by simp [starSites]⟩, ?_⟩
  have hToHub : ∀ e ∈ starSites L i F,
      Relation.ReflTransGen (internalAdj (threeCycleInc L) (starSites L i F)
        (boundaryLegs (threeCycleInc L) (starSites L i F))) e (.hub i) ∧
      Relation.ReflTransGen (internalAdj (threeCycleInc L) (starSites L i F)
        (boundaryLegs (threeCycleInc L) (starSites L i F))) (.hub i) e := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | hImg
    · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · rcases Finset.mem_image.mp hImg with ⟨ℓ, hℓF, rfl⟩
      have hInt := leaf_internal_starSites hℓF
      exact ⟨Relation.ReflTransGen.single
          ⟨he, by simp [starSites], .leaf i ℓ, hInt,
            mem_threeCycleInc_leaf.mpr rfl, leaf_mem_threeCycleInc_hub.mpr rfl⟩,
        Relation.ReflTransGen.single
          ⟨by simp [starSites], he, .leaf i ℓ, hInt,
            leaf_mem_threeCycleInc_hub.mpr rfl, mem_threeCycleInc_leaf.mpr rfl⟩⟩
  intro e₁ he₁ e₂ he₂
  exact (hToHub e₁ he₁).1.trans (hToHub e₂ he₂).2

lemma cyc_internal_doubleStarSites {L : BinaryLCS} {i : Fin 3}
    {F₁ : Finset (HubLeaf L i)} {F₂ : Finset (HubLeaf L (i + 1))} :
    ThreeCycleWire.cyc i ∈
      (doubleStarSites L i F₁ F₂).biUnion (threeCycleInc L) \
        boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_iff]
  refine ⟨⟨.hub i, Finset.mem_union_left _ (by simp [starSites]),
    cyc_mem_threeCycleInc_hub.mpr (Or.inr rfl)⟩, ?_⟩
  rintro ⟨_, e, heNot, hwe⟩
  cases e with
  | hub j =>
    have hj := cyc_mem_threeCycleInc_hub.mp hwe
    have hcases : j = i ∨ j = i + 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hcases with rfl | rfl
    · exact heNot (Finset.mem_union_left _ (by simp [starSites]))
    · exact heNot (Finset.mem_union_right _ (by simp [starSites]))
  | leaf j ℓ =>
    simp [threeCycleInc] at hwe

lemma leaf_internal_doubleStarSites_left {L : BinaryLCS} {i : Fin 3}
    {F₁ : Finset (HubLeaf L i)} {F₂ : Finset (HubLeaf L (i + 1))}
    {ℓ : HubLeaf L i} (hℓ : ℓ ∈ F₁) :
    ThreeCycleWire.leaf i ℓ ∈
      (doubleStarSites L i F₁ F₂).biUnion (threeCycleInc L) \
        boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_iff]
  refine ⟨⟨.hub i, Finset.mem_union_left _ (by simp [starSites]),
    leaf_mem_threeCycleInc_hub.mpr rfl⟩, ?_⟩
  rintro ⟨_, e, heNot, hwe⟩
  cases e with
  | hub j =>
    have hji := leaf_mem_threeCycleInc_hub.mp hwe
    subst hji
    exact heNot (Finset.mem_union_left _ (by simp [starSites]))
  | leaf j ℓ' =>
    have hEq := mem_threeCycleInc_leaf.mp hwe
    cases hEq
    exact heNot (Finset.mem_union_left _ (leaf_mem_starSites_iff.mpr ⟨rfl, hℓ⟩))

lemma leaf_internal_doubleStarSites_right {L : BinaryLCS} {i : Fin 3}
    {F₁ : Finset (HubLeaf L i)} {F₂ : Finset (HubLeaf L (i + 1))}
    {ℓ : HubLeaf L (i + 1)} (hℓ : ℓ ∈ F₂) :
    ThreeCycleWire.leaf (i + 1) ℓ ∈
      (doubleStarSites L i F₁ F₂).biUnion (threeCycleInc L) \
        boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂) := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_iff]
  refine ⟨⟨.hub (i + 1), Finset.mem_union_right _ (by simp [starSites]),
    leaf_mem_threeCycleInc_hub.mpr rfl⟩, ?_⟩
  rintro ⟨_, e, heNot, hwe⟩
  cases e with
  | hub j =>
    have hji := leaf_mem_threeCycleInc_hub.mp hwe
    subst hji
    exact heNot (Finset.mem_union_right _ (by simp [starSites]))
  | leaf j ℓ' =>
    have hEq := mem_threeCycleInc_leaf.mp hwe
    cases hEq
    exact heNot (Finset.mem_union_right _ (leaf_mem_starSites_iff.mpr ⟨rfl, hℓ⟩))

lemma doubleStarSites_isInternalConn (L : BinaryLCS) (i : Fin 3)
    (F₁ : Finset (HubLeaf L i)) (F₂ : Finset (HubLeaf L (i + 1))) :
    IsInternalConn (threeCycleInc L) (doubleStarSites L i F₁ F₂)
      (boundaryLegs (threeCycleInc L) (doubleStarSites L i F₁ F₂)) := by
  set A := doubleStarSites L i F₁ F₂
  set O := boundaryLegs (threeCycleInc L) A
  have hHub1 : ThreeCycleSite.hub i ∈ A := Finset.mem_union_left _ (by simp [starSites])
  have hHub2 : ThreeCycleSite.hub (i + 1) ∈ A := Finset.mem_union_right _ (by simp [starSites])
  have hCycInt : ThreeCycleWire.cyc i ∈ A.biUnion (threeCycleInc L) \ O :=
    cyc_internal_doubleStarSites
  have hHub12 : Relation.ReflTransGen (internalAdj (threeCycleInc L) A O) (.hub i) (.hub (i + 1)) :=
    Relation.ReflTransGen.single
      ⟨hHub1, hHub2, .cyc i, hCycInt,
        cyc_mem_threeCycleInc_hub.mpr (Or.inr rfl),
        cyc_mem_threeCycleInc_hub.mpr (Or.inl (by fin_cases i <;> decide))⟩
  have hHub21 : Relation.ReflTransGen (internalAdj (threeCycleInc L) A O) (.hub (i + 1)) (.hub i) :=
    Relation.ReflTransGen.single
      ⟨hHub2, hHub1, .cyc i, hCycInt,
        cyc_mem_threeCycleInc_hub.mpr (Or.inl (by fin_cases i <;> decide)),
        cyc_mem_threeCycleInc_hub.mpr (Or.inr rfl)⟩
  have hToHub1 : ∀ e ∈ A,
      Relation.ReflTransGen (internalAdj (threeCycleInc L) A O) e (.hub i) ∧
      Relation.ReflTransGen (internalAdj (threeCycleInc L) A O) (.hub i) e := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | hImg
      · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · rcases Finset.mem_image.mp hImg with ⟨ℓ, hℓF, rfl⟩
        have hInt : ThreeCycleWire.leaf i ℓ ∈ A.biUnion (threeCycleInc L) \ O :=
          leaf_internal_doubleStarSites_left hℓF
        exact ⟨Relation.ReflTransGen.single
            ⟨he, hHub1, .leaf i ℓ, hInt,
              mem_threeCycleInc_leaf.mpr rfl, leaf_mem_threeCycleInc_hub.mpr rfl⟩,
          Relation.ReflTransGen.single
            ⟨hHub1, he, .leaf i ℓ, hInt,
              leaf_mem_threeCycleInc_hub.mpr rfl, mem_threeCycleInc_leaf.mpr rfl⟩⟩
    · rcases Finset.mem_insert.mp h2 with rfl | hImg
      · exact ⟨hHub21, hHub12⟩
      · rcases Finset.mem_image.mp hImg with ⟨ℓ, hℓF, rfl⟩
        have hInt : ThreeCycleWire.leaf (i + 1) ℓ ∈ A.biUnion (threeCycleInc L) \ O :=
          leaf_internal_doubleStarSites_right hℓF
        have hStep1 : Relation.ReflTransGen (internalAdj (threeCycleInc L) A O)
            (.leaf (i + 1) ℓ) (.hub (i + 1)) :=
          Relation.ReflTransGen.single
            ⟨he, hHub2, .leaf (i + 1) ℓ, hInt,
              mem_threeCycleInc_leaf.mpr rfl, leaf_mem_threeCycleInc_hub.mpr rfl⟩
        have hStep2 : Relation.ReflTransGen (internalAdj (threeCycleInc L) A O)
            (.hub (i + 1)) (.leaf (i + 1) ℓ) :=
          Relation.ReflTransGen.single
            ⟨hHub2, he, .leaf (i + 1) ℓ, hInt,
              leaf_mem_threeCycleInc_hub.mpr rfl, mem_threeCycleInc_leaf.mpr rfl⟩
        exact ⟨hStep1.trans hHub21, hHub12.trans hStep2⟩
  refine ⟨⟨.hub i, hHub1⟩, fun e₁ he₁ e₂ he₂ => (hToHub1 e₁ he₁).1.trans (hToHub1 e₂ he₂).2⟩

/-- **Well-Formedness Theorem (`threeCyclePrem_wellFormed`):**
Every premise in `threeCyclePrem L` is nonempty, boundary-closed, and internally connected —
so Module `#140` (`owned_PG_iff_hyperTNEntails`) applies IMMEDIATELY to `(threeCycleInc L, threeCyclePrem L)`! -/
theorem threeCyclePrem_wellFormed (L : BinaryLCS) :
    IsWellFormedInternalPrem (threeCycleInc L) (threeCyclePrem L) := by
  intro p hp
  have hBP : ∀ (A : Finset (ThreeCycleSite L)),
      IsInternalConn (threeCycleInc L) A (boundaryLegs (threeCycleInc L) A) →
      (boundaryPrem L A).1.Nonempty ∧
      (boundaryPrem L A).2 ⊆ (boundaryPrem L A).1.biUnion (threeCycleInc L) ∧
      IsBoundaryClosedAny (threeCycleInc L) (boundaryPrem L A).1 (boundaryPrem L A).2 ∧
      IsInternalConn (threeCycleInc L) (boundaryPrem L A).1 (boundaryPrem L A).2 := fun A hIC =>
    ⟨hIC.1, boundaryLegs_subset_biUnion _ A, boundaryLegs_isBoundaryClosed _ A, hIC⟩
  unfold threeCyclePrem at hp
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_filter, true_and] at hp
  rcases hp with ((((⟨i, rfl⟩ | ⟨⟨i, s⟩, rfl⟩) | ⟨r, _, rfl⟩) | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩)
  · apply hBP
    refine ⟨⟨.hub i, Finset.mem_singleton_self _⟩, fun e₁ he₁ e₂ he₂ => ?_⟩
    rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂]
  · exact hBP _ (starSites_isInternalConn L i _)
  · exact hBP _ (doubleStarSites_isInternalConn L 0 _ _)
  · exact hBP _ (doubleStarSites_isInternalConn L 1 _ _)
  · exact hBP _ (doubleStarSites_isInternalConn L 2 _ _)

end ThreeCycleGraph

end SlofstraLCSAndThreeCycle
end R21
end Causality
