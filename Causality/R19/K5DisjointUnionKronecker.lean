import Causality.TCAffRelLiftAndDiamondSpan
import Causality.TCPartialDepolAndDoubleTriangle
import Causality.TCPureTheta222AndIntegralNoGo

/-!
# Round 19b, Part 3 (Module #152): Disjoint-Union Kronecker Theorem Closing All 3 Residual `k = 5` Diamonds (`0x99aacc86`, `0xa89ae8c6`, `0xe9acca86`) + Settings 1 & 3
(`Causality.R19.K5DisjointUnionKronecker`)

Formalizes all three mathematical settings of `19b-k5-diamonds.md` and `19b-k5-verify.py` with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*`
imports:

1. **Part 1 — Plain 5-Arm `Θ(2,2,2,2,2)` Hypergraph & Setting 1 (`build_diamond5_scopes` 1-Step Partition Entailment):**
   - Defines the 7-site, 10-leg plain 5-arm `Θ(2,2,2,2,2)` hypergraph `theta5Inc : Fin 7 → Finset (Fin 5 × Bool)`
     and proves exact boundary characterizations (`theta5_boundary_leftHub`, `theta5_boundary_complLeftHub`,
     `theta5_boundary_leftHubAllArms`, `theta5_boundary_rightHubArms`).
   - Proves the general 2-piece hypergraph partition factorization `evalFullTNR_twoPartition` and
     1-step entailment theorem `hyperTNEntailsR_of_twoPartition` over EVERY `[CommRing R]`.
   - Defines `buildDiamond5Scopes` and `diamond5Setting1Prem` verbatim from `19b-k5-verify.py`, proves
     `setting1_entailsR_of_bit31`, and closes ALL THREE residual `k = 5` masks `0x99aacc86`,
     `0xa89ae8c6`, `0xe9acca86` in 1 step over EVERY commutative ring (`setting1_k5_three_residual_entailsR`),
     every field (`setting1_k5_three_residual_entailsK`), and `ℝ` (`setting1_k5_three_residual_entails_real`).

2. **Part 2 — Setting 2: Disjoint-Union Kronecker Theorem (All Dimensions, Arbitrary Rectangular Singular Arms, Every Field of Every Characteristic!):**
   - **Zero-Subtraction `{1}`-Inverse Core (`Part 2A`):**
     - `cross_cancellation_rightActAB`: over ANY `[CommSemiring S]`, `{X_A, X_B, X_{A ∪ B}}` forces
       `rightActAB P₀ Q₁ R₀ = rightActAB P₀ Q₁ R₁` and `rightActAB P₁ Q₀ R₀ = rightActAB P₁ Q₀ R₁`.
     - `disjointUnion_semiring_of_genInv`: over ANY `[CommSemiring S]`, given `{1}`-inverses
       `P₀ * P₀⁺ * P₀ = P₀` and `Q₁ * Q₁⁺ * Q₁ = Q₁`, the disjoint-union premises `{K, X_A, X_B, X_{A ∪ B}}`
       entail `Z₀ = Z₁` unconditionally (zero subtraction!).
     - **`disjointUnion_field_allDim`** & **`disjointUnion_algClosed_allDim`**: unconditional all-dimension
       entailment for completely arbitrary rectangular singular arm pencils over EVERY `[Field K]` of
       EVERY characteristic (not even requiring `[IsAlgClosed K]`, with explicit `[IsAlgClosed K]`
       corollary matching `19b-k5-diamonds.md` Theorem 2.1).
   - **Explicit Kronecker Block Verification (`Part 2B`):**
     - Defines standard Kronecker blocks (`jordanBlockPencil`, `jordanInfPencil`, `rightSingPencil`,
       `leftSingPencil`) and proves Case A (`kronecker_caseA_injectiveP0`, `kronecker_caseA_injectiveP1`,
       plus injectivity of `J_k(λ)`, `J_k(0)`, `J_k(∞)`, `L_η^T`) and Case B
       (`kronecker_caseB_rightSing_interior`: exact 3-step interior-rectangle equality on `L_ε ⊗ L_{ε'}`).
   - **Full Plain 5-Arm `Θ(2,2,2,2,2)` Closure & Sharpness (`Part 2C`):**
     - **`plainTheta5_disjointUnion_entailsK`**: for EVERY `[Field K]` and ANY `ℱ ⊆ 2^{Fin 5}` containing
       a disjoint-union triple `(A, B, A ∪ B)`, `HyperTNEntailsK K theta5Inc (plainTheta5Prem ℱ)` holds
       unconditionally in all finite dimensions (with `HyperTNEntails` over `ℝ` and `HyperTNEntailsR`
       over every commutative von Neumann regular ring `R`).
     - **`k5_all_three_residual_plainTheta5_entailsK`** & **`k5_all_three_residual_plainTheta5_entails_algClosed`**:
       instantiates the verified triples `({0}, {1,3}, {0,1,3})`, `({0}, {1,2}, {0,1,2})`, and
       `({1}, {0,3}, {0,1,3})` to close all three residual classes `0x99aacc86`, `0xa89ae8c6`, `0xe9acca86`
       unconditionally in Setting 2.
     - **Sharpness witnesses:** `plainTheta5_missing_union_not_entailsK` and
       `plainTheta5_missing_B_not_entailsK` show dropping any single premise of the disjoint-union triple
       fails entailment already in dimension 1 over every field of characteristic `≠ 2`.

3. **Part 3 — Setting 3: Universal Marginal-Span Inclusion Law (`CopySpiderCore` & `SplitBoxTwin`) + Exact `zcyc:3` & Bridge Boundary Verification:**
   - **`universal_marginalSpan_inclusion_ring`**: over EVERY `[CommRing R]`, for ANY shared-core
     copy-spider pair `K₁ = K₂` on `k` wires and EVERY `S : Finset (Fin k)`, the `S`-marginal operator
     space satisfies `copySpiderMarginalSpace K₁ S ≤ copySpiderBranchSpan B₁ S ⊓ copySpiderBranchSpan B₂ S`.
   - **`splitBox_universal_marginalSpan_inclusion`**: direct instantiation on the library's
     `TCK10K12Resolution.SplitBoxTwin k ℱ`, together with `splitBox_coreSlice_mem_inf`,
     `splitBox_coreMarginal_mem_inf`, `splitBox_no_disjoint_branchSpans` (disjoint branch spans on ANY
     `S ⊆ Fin k` immediately rule out any `SplitBoxTwin`), and `splitBox_no_inf_annihilator`.
   - **Exact Combinatorial & `zcyc:3` Boundary Checks (`19b-k5-verify.py`):**
     - `F5_e9989886`, `k5_mask_cardinalities`, `k5_three_residual_2set_bridges`,
       `k5_e9989886_no_crossing_2sets`, `k5_e9989886_zcyc3_unique_univ`, and
       `k5_e9989886_plainTheta5_entailsK` (showing `0xe9989886` entails in Setting 2 despite having
       zero crossing 2-sets in Setting 3).
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace R19
namespace K5DisjointUnionKronecker

open TCGeneralTNGenInv TCSyntacticCoreFieldSound TCRankFreeReductions
open TCK10K12Resolution TCAffRelLiftAndDiamondSpan TCPartialDepolAndDoubleTriangle
open TCSwapProj

set_option linter.unusedSectionVars false

/-! ==========================================================================
## Part 1 — General 1-Step Partition Entailment & Setting 1 (`build_diamond5_scopes`)
========================================================================== -/

section TwoPartitionEntailment

/-- `boundaryLegs inc A` equals the intersection `(A.biUnion inc) ∩ ((univ \ A).biUnion inc)`. -/
lemma mem_boundaryLegs_iff {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (l : L) :
    l ∈ boundaryLegs inc A ↔
      l ∈ A.biUnion inc ∧ l ∈ (Finset.univ \ A).biUnion inc := by
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_sdiff]

/-- Symmetry of boundary legs under complementing `A` to `univ \ A`. -/
lemma boundaryLegs_sdiff_univ {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) :
    boundaryLegs inc (Finset.univ \ A) = boundaryLegs inc A := by
  ext l
  simp only [mem_boundaryLegs_iff, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ,
    true_and, not_not]
  exact And.comm

/-- Equivalence splitting all legs of `(univ.biUnion inc) \ ∅` into boundary legs `O`,
internal legs of `A`, and internal legs of `B = univ \ A`. -/
private def twoPartitionLegEquiv {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] {Dom : L → Type} (inc : E → Finset L) (A : Finset E) :
    LegAssign Dom ((Finset.univ.biUnion inc) \ ∅) ≃
      (LegAssign Dom (boundaryLegs inc A) ×
       LegAssign Dom ((A.biUnion inc) \ boundaryLegs inc A) ×
       LegAssign Dom (((Finset.univ \ A).biUnion inc) \ boundaryLegs inc A)) where
  toFun w :=
    (fun l => w ⟨l.1, Finset.mem_sdiff.mpr ⟨by
        have hA : l.1 ∈ A.biUnion inc := (mem_boundaryLegs_iff inc A l.1).mp l.2 |>.1
        rcases Finset.mem_biUnion.mp hA with ⟨e, _, hle⟩
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩,
      Finset.notMem_empty l.1⟩⟩,
     fun l => w ⟨l.1, Finset.mem_sdiff.mpr ⟨by
        have hA : l.1 ∈ A.biUnion inc := (Finset.mem_sdiff.mp l.2).1
        rcases Finset.mem_biUnion.mp hA with ⟨e, _, hle⟩
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩,
      Finset.notMem_empty l.1⟩⟩,
     fun l => w ⟨l.1, Finset.mem_sdiff.mpr ⟨by
        have hB : l.1 ∈ (Finset.univ \ A).biUnion inc := (Finset.mem_sdiff.mp l.2).1
        rcases Finset.mem_biUnion.mp hB with ⟨e, _, hle⟩
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩,
      Finset.notMem_empty l.1⟩⟩)
  invFun p l :=
    if hO : l.1 ∈ boundaryLegs inc A then p.1 ⟨l.1, hO⟩
    else if hA : l.1 ∈ A.biUnion inc then p.2.1 ⟨l.1, Finset.mem_sdiff.mpr ⟨hA, hO⟩⟩
    else p.2.2 ⟨l.1, Finset.mem_sdiff.mpr ⟨by
      have hU : l.1 ∈ Finset.univ.biUnion inc := (Finset.mem_sdiff.mp l.2).1
      rcases Finset.mem_biUnion.mp hU with ⟨e, _, hle⟩
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, ?_⟩, hle⟩
      intro heA
      exact hA (Finset.mem_biUnion.mpr ⟨e, heA, hle⟩), hO⟩⟩
  left_inv w := by
    funext l
    by_cases hO : l.1 ∈ boundaryLegs inc A
    · simp [hO]
    · by_cases hA : l.1 ∈ A.biUnion inc
      · simp [hO, hA]
      · simp [hO, hA]
  right_inv := fun ⟨x, wA, wB⟩ => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext l; simp [l.2]
    · funext l
      have hA : l.1 ∈ A.biUnion inc := (Finset.mem_sdiff.mp l.2).1
      have hO : l.1 ∉ boundaryLegs inc A := (Finset.mem_sdiff.mp l.2).2
      simp [hO, hA]
    · funext l
      have hB : l.1 ∈ (Finset.univ \ A).biUnion inc := (Finset.mem_sdiff.mp l.2).1
      have hO : l.1 ∉ boundaryLegs inc A := (Finset.mem_sdiff.mp l.2).2
      have hA : l.1 ∉ A.biUnion inc := fun hA' =>
        hO ((mem_boundaryLegs_iff inc A l.1).mpr ⟨hA', hB⟩)
      simp [hO, hA]

/-- **2-Piece Partition Factorization over Every Commutative Ring (`evalFullTNR_twoPartition`):**
For ANY finite hypergraph `inc`, ANY site subset `A`, and `O = boundaryLegs inc A`, the full
contraction factors as the inner product of `evalSubTNR inc T A O` and
`evalSubTNR inc T (univ \ A) O`. -/
theorem evalFullTNR_twoPartition {R E L : Type} [CommRing R]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorR R Dom (inc e))
    (A : Finset E) (x₀ : LegAssign Dom ∅) :
    evalFullTNR inc T ∅ x₀ =
      ∑ x : LegAssign Dom (boundaryLegs inc A),
        evalSubTNR inc T A (boundaryLegs inc A) x *
        evalSubTNR inc T (Finset.univ \ A) (boundaryLegs inc A) x := by
  let O := boundaryLegs inc A
  let B := Finset.univ \ A
  unfold evalFullTNR evalSubTNR
  rw [Fintype.sum_equiv (twoPartitionLegEquiv inc A) _
    (fun p => ∏ e : (Finset.univ : Finset E),
      T e.1 (fun l => if h : l.1 ∈ (∅ : Finset L) then x₀ ⟨l.1, h⟩
        else (twoPartitionLegEquiv inc A).symm p
          ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩))]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro wA _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro wB _
    have hUn : (Finset.univ : Finset E) = A ∪ B := by
      ext e; simp [B]
    have hDisj : Disjoint A B := Finset.disjoint_sdiff
    let fAll : E → R := fun e =>
      T e (fun l => if h : l.1 ∈ (∅ : Finset L) then x₀ ⟨l.1, h⟩
        else (twoPartitionLegEquiv inc A).symm (x, wA, wB)
          ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, h⟩⟩)
    have hSplit : (∏ i ∈ (Finset.univ : Finset E), fAll i) =
        (∏ i ∈ A, fAll i) * (∏ i ∈ B, fAll i) := by
      rw [hUn, Finset.prod_union hDisj]
    change (∏ e : (Finset.univ : Finset E), fAll e.1) = _
    rw [Finset.prod_coe_sort, hSplit,
      ← Finset.prod_coe_sort A fAll, ← Finset.prod_coe_sort B fAll]
    congr 1
    · apply Finset.prod_congr rfl; intro e _
      dsimp only [fAll]
      congr 1; funext l
      have hnotEmpty : l.1 ∉ (∅ : Finset L) := Finset.notMem_empty l.1
      have hInA : l.1 ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩
      simp only [hnotEmpty, ↓reduceDIte, twoPartitionLegEquiv, Equiv.coe_fn_symm_mk]
      by_cases hO : l.1 ∈ O
      · simp [O, hO]
      · simp [O, hO, hInA]
    · apply Finset.prod_congr rfl; intro e _
      dsimp only [fAll]
      congr 1; funext l
      have hnotEmpty : l.1 ∉ (∅ : Finset L) := Finset.notMem_empty l.1
      have hInB : l.1 ∈ B.biUnion inc := Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩
      simp only [hnotEmpty, ↓reduceDIte, twoPartitionLegEquiv, Equiv.coe_fn_symm_mk]
      by_cases hO : l.1 ∈ O
      · simp [O, hO]
      · have hNotA : l.1 ∉ A.biUnion inc := fun hA' =>
          hO ((mem_boundaryLegs_iff inc A l.1).mpr ⟨hA', hInB⟩)
        simp [O, hO, hNotA]
  · intro w
    apply Finset.prod_congr rfl; intro e _
    congr 1; funext l
    simp only [Equiv.symm_apply_apply]

/-- **1-Step Partition Entailment over Every Commutative Ring (`hyperTNEntailsR_of_twoPartition`):**
If `Prem` contains both `(A, boundaryLegs inc A)` and `(univ \ A, boundaryLegs inc A)`, then
`HyperTNEntailsR R inc Prem` holds over EVERY commutative ring `R` and every finite dimension. -/
theorem hyperTNEntailsR_of_twoPartition (R : Type) [CommRing R]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) (A : Finset E)
    (hA : (A, boundaryLegs inc A) ∈ Prem)
    (hB : (Finset.univ \ A, boundaryLegs inc A) ∈ Prem) :
    HyperTNEntailsR R inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x₀
  rw [evalFullTNR_twoPartition inc T₁ A x₀, evalFullTNR_twoPartition inc T₂ A x₀]
  have h1 := hPrem (A, boundaryLegs inc A) hA
  have h2 := hPrem (Finset.univ \ A, boundaryLegs inc A) hB
  simp only at h1 h2
  rw [h1, h2]

end TwoPartitionEntailment

/-! ### Plain 5-Arm `Θ(2,2,2,2,2)` Hypergraph & Setting 1 (`build_diamond5_scopes`) -/

section Theta5AndSetting1

/-- Arm site index `2 + i` in `Fin 7` for arm `i : Fin 5` (`0` = left hub, `1` = right hub). -/
def armSite (i : Fin 5) : Fin 7 := ⟨i.val + 2, by omega⟩

lemma armSite_injective : Function.Injective armSite := by
  intro i j h
  ext
  have := congrArg Fin.val h
  simp [armSite] at this
  exact this

lemma armSite_ne_zero (i : Fin 5) : armSite i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [armSite] at this

lemma armSite_ne_one (i : Fin 5) : armSite i ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp [armSite] at this

/-- All 5 left legs `(i, false)` connecting the left hub `0` to the 5 arms. -/
def leftLegs : Finset (Fin 5 × Bool) :=
  Finset.univ.image (fun i : Fin 5 => (i, false))

/-- All 5 right legs `(i, true)` connecting the 5 arms to the right hub `1`. -/
def rightLegs : Finset (Fin 5 × Bool) :=
  Finset.univ.image (fun i : Fin 5 => (i, true))

/-- The plain 5-arm `Θ(2,2,2,2,2)` hypergraph incidence on 7 sites (`Fin 7`) and 10 legs
(`Fin 5 × Bool`):
- site `0`: left hub, incident to all 5 left legs `(i, false)`;
- site `1`: right hub, incident to all 5 right legs `(i, true)`;
- site `2 + i`: arm `i`, incident to `{(i, false), (i, true)}`. -/
def theta5Inc : Fin 7 → Finset (Fin 5 × Bool)
  | ⟨0, _⟩ => leftLegs
  | ⟨1, _⟩ => rightLegs
  | ⟨n + 2, h⟩ => {(⟨n, by omega⟩, false), (⟨n, by omega⟩, true)}

lemma theta5Inc_zero : theta5Inc 0 = leftLegs := rfl

lemma theta5Inc_one : theta5Inc 1 = rightLegs := rfl

lemma theta5Inc_armSite (i : Fin 5) :
    theta5Inc (armSite i) = {(i, false), (i, true)} := rfl

lemma mem_leftLegs_iff (l : Fin 5 × Bool) : l ∈ leftLegs ↔ l.2 = false := by
  rcases l with ⟨i, b⟩
  simp only [leftLegs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; exact ⟨i, rfl, rfl⟩

lemma mem_rightLegs_iff (l : Fin 5 × Bool) : l ∈ rightLegs ↔ l.2 = true := by
  rcases l with ⟨i, b⟩
  simp only [rightLegs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; exact ⟨i, rfl, rfl⟩

lemma theta5_boundary_leftHub :
    boundaryLegs theta5Inc {0} = leftLegs := by
  ext ⟨i, b⟩
  rw [mem_boundaryLegs_iff]
  simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, theta5Inc_zero,
    mem_leftLegs_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · exact And.left
  · intro hb; subst hb
    refine ⟨rfl, armSite i, armSite_ne_zero i, ?_⟩
    rw [theta5Inc_armSite]; simp

lemma theta5_boundary_complLeftHub :
    boundaryLegs theta5Inc (Finset.univ \ {0}) = leftLegs := by
  rw [boundaryLegs_sdiff_univ, theta5_boundary_leftHub]

/-- Left-hub-plus-all-5-arms scope `K = {0, 2, 3, 4, 5, 6} = univ \ {1}`. -/
def leftHubAllArms : Finset (Fin 7) := Finset.univ \ {1}

lemma theta5_boundary_leftHubAllArms :
    boundaryLegs theta5Inc leftHubAllArms = rightLegs := by
  unfold leftHubAllArms
  rw [boundaryLegs_sdiff_univ]
  ext ⟨i, b⟩
  rw [mem_boundaryLegs_iff]
  simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, theta5Inc_one,
    mem_rightLegs_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · exact And.left
  · intro hb; subst hb
    refine ⟨rfl, armSite i, armSite_ne_one i, ?_⟩
    rw [theta5Inc_armSite]; simp

/-- Right-hub-plus-arms scope `X_S = {1} ∪ {2 + i | i ∈ S}` for `S : Finset (Fin 5)`. -/
def rightHubArms (S : Finset (Fin 5)) : Finset (Fin 7) :=
  insert 1 (S.image armSite)

/-- Exact open boundary legs of `rightHubArms S`: left legs `(i, false)` for `i ∈ S` and
right legs `(i, true)` for `i ∉ S`. -/
def rightHubBoundary (S : Finset (Fin 5)) : Finset (Fin 5 × Bool) :=
  (S.image (fun i => (i, false))) ∪ ((Finset.univ \ S).image (fun i => (i, true)))

lemma mem_rightHubBoundary_iff (S : Finset (Fin 5)) (l : Fin 5 × Bool) :
    l ∈ rightHubBoundary S ↔
      (l.2 = false ∧ l.1 ∈ S) ∨ (l.2 = true ∧ l.1 ∉ S) := by
  rcases l with ⟨i, b⟩
  simp only [rightHubBoundary, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  cases b
  · simp
  · simp

lemma mem_rightHubArms_iff (S : Finset (Fin 5)) (s : Fin 7) :
    s ∈ rightHubArms S ↔ s = 1 ∨ ∃ i ∈ S, armSite i = s := by
  simp [rightHubArms]

lemma theta5_boundary_rightHubArms (S : Finset (Fin 5)) :
    boundaryLegs theta5Inc (rightHubArms S) = rightHubBoundary S := by
  ext ⟨i, b⟩
  rw [mem_boundaryLegs_iff, mem_rightHubBoundary_iff]
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
  cases b
  · simp only [Bool.false_eq_true, false_and, or_false, true_and]
    constructor
    · rintro ⟨⟨s, hs, hl⟩, _⟩
      rw [mem_rightHubArms_iff] at hs
      rcases hs with rfl | ⟨j, hjS, rfl⟩
      · rw [theta5Inc_one, mem_rightLegs_iff] at hl; cases hl
      · rw [theta5Inc_armSite] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true,
          Bool.false_eq_true, and_false, or_false] at hl
        subst hl; exact hjS
    · intro hiS
      refine ⟨⟨armSite i, (mem_rightHubArms_iff S _).mpr (Or.inr ⟨i, hiS, rfl⟩), ?_⟩,
        ⟨0, ?_, ?_⟩⟩
      · rw [theta5Inc_armSite]; simp
      · rw [mem_rightHubArms_iff]
        rintro (h | ⟨j, _, hj⟩)
        · exact absurd h (by decide)
        · exact armSite_ne_zero j hj
      · rw [theta5Inc_zero, mem_leftLegs_iff]
  · simp only [Bool.true_eq_false, false_and, false_or, true_and]
    constructor
    · rintro ⟨_, ⟨s, hs, hl⟩⟩
      intro hiS
      have hne1 : s ≠ 1 := fun h1 => hs ((mem_rightHubArms_iff S s).mpr (Or.inl h1))
      have hne0 : s ≠ 0 := by
        intro h0; subst h0; rw [theta5Inc_zero, mem_leftLegs_iff] at hl; cases hl
      have hsArm : s = armSite ⟨s.val - 2, by omega⟩ := by
        ext; simp [armSite]; omega
      rw [hsArm, theta5Inc_armSite] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false,
        and_false, false_or, and_true] at hl
      have : s = armSite i := by rw [hsArm, hl]
      exact hs ((mem_rightHubArms_iff S s).mpr (Or.inr ⟨i, hiS, this.symm⟩))
    · intro hiNotS
      refine ⟨⟨1, (mem_rightHubArms_iff S 1).mpr (Or.inl rfl), ?_⟩,
        ⟨armSite i, ?_, ?_⟩⟩
      · rw [theta5Inc_one, mem_rightLegs_iff]
      · rw [mem_rightHubArms_iff]
        rintro (h1 | ⟨j, hjS, hj⟩)
        · exact armSite_ne_one i h1
        · have := armSite_injective hj; subst this; exact hiNotS hjS
      · rw [theta5Inc_armSite]; simp

/-- Replicates `build_diamond5_scopes` (`colab_frontier_search_v2.ipynb`, `19b-k5-verify.py`):
always emits `{0}`, plus for every `S ∈ decodeK5Mask mask` emits `rightHubArms S` (and the bare
arm singleton `S.image armSite` when `S.card = 1`). -/
def buildDiamond5Scopes (mask : ℕ) : Finset (Finset (Fin 7)) :=
  insert ({0} : Finset (Fin 7))
    (((decodeK5Mask mask).image rightHubArms) ∪
     (((decodeK5Mask mask).filter (fun S => S.card = 1)).image (fun S => S.image armSite)))

/-- Exact-boundary premise set induced by `buildDiamond5Scopes mask`. -/
def diamond5Setting1Prem (mask : ℕ) : Finset (Finset (Fin 7) × Finset (Fin 5 × Bool)) :=
  (buildDiamond5Scopes mask).image (fun A => (A, boundaryLegs theta5Inc A))

lemma rightHubArms_univ_eq_compl_zero :
    rightHubArms (Finset.univ : Finset (Fin 5)) = Finset.univ \ {0} := by
  ext s
  rw [mem_rightHubArms_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
  constructor
  · rintro (rfl | ⟨i, _, rfl⟩)
    · decide
    · exact armSite_ne_zero i
  · intro hs0
    by_cases hs1 : s = 1
    · exact Or.inl hs1
    · right
      refine ⟨⟨s.val - 2, by omega⟩, ?_⟩
      ext; simp [armSite]; omega

lemma mem_decodeK5Mask_univ_of_bit31 (mask : ℕ) (h31 : Nat.testBit mask 31 = true) :
    (Finset.univ : Finset (Fin 5)) ∈ decodeK5Mask mask := by
  rw [decodeK5Mask, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 5)), 2 ^ i.val) = 31 := by decide
  rw [hsum]
  exact h31

/-- **Proposition 1.1 (`setting1_entailsR_of_bit31` — Setting 1 General 1-Step Entailment):**
For ANY 32-bit mask with bit `31` set and EVERY commutative ring `R`, `diamond5Setting1Prem mask`
contains the exact 2-piece disjoint partition `{0} ⊔ {1, 2, 3, 4, 5, 6} = Fin 7` and therefore
entails `Z₀ = Z₁` in 1 contraction step in all finite dimensions. -/
theorem setting1_entailsR_of_bit31 (R : Type) [CommRing R] (mask : ℕ)
    (h31 : Nat.testBit mask 31 = true) :
    HyperTNEntailsR R theta5Inc (diamond5Setting1Prem mask) := by
  apply hyperTNEntailsR_of_twoPartition R theta5Inc (diamond5Setting1Prem mask) {0}
  · exact Finset.mem_image.mpr ⟨{0}, Finset.mem_insert_self _ _, rfl⟩
  · have huniv : (Finset.univ : Finset (Fin 5)) ∈ decodeK5Mask mask :=
      mem_decodeK5Mask_univ_of_bit31 mask h31
    have hCompl : Finset.univ \ ({0} : Finset (Fin 7)) ∈ buildDiamond5Scopes mask := by
      rw [← rightHubArms_univ_eq_compl_zero]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ, huniv, rfl⟩))
    refine Finset.mem_image.mpr ⟨Finset.univ \ {0}, hCompl, ?_⟩
    rw [boundaryLegs_sdiff_univ]

/-- **HEADLINE THEOREM 1A (`setting1_k5_three_residual_entailsR`):**
In Setting 1 (`build_diamond5_scopes`), ALL THREE residual `k = 5` diamond masks
`0x99aacc86`, `0xa89ae8c6`, and `0xe9acca86` entail `Z₀ = Z₁` in 1 step over EVERY commutative
ring `R` and every finite dimension. -/
theorem setting1_k5_three_residual_entailsR (R : Type) [CommRing R] :
    HyperTNEntailsR R theta5Inc (diamond5Setting1Prem 0x99aacc86) ∧
    HyperTNEntailsR R theta5Inc (diamond5Setting1Prem 0xa89ae8c6) ∧
    HyperTNEntailsR R theta5Inc (diamond5Setting1Prem 0xe9acca86) :=
  ⟨setting1_entailsR_of_bit31 R 0x99aacc86 (by decide),
   setting1_entailsR_of_bit31 R 0xa89ae8c6 (by decide),
   setting1_entailsR_of_bit31 R 0xe9acca86 (by decide)⟩

/-- Setting 1 corollary over every field `K` (`HyperTNEntailsK`). -/
theorem setting1_k5_three_residual_entailsK (K : Type) [Field K] :
    HyperTNEntailsK K theta5Inc (diamond5Setting1Prem 0x99aacc86) ∧
    HyperTNEntailsK K theta5Inc (diamond5Setting1Prem 0xa89ae8c6) ∧
    HyperTNEntailsK K theta5Inc (diamond5Setting1Prem 0xe9acca86) :=
  setting1_k5_three_residual_entailsR K

/-- Setting 1 corollary over `ℝ` (`HyperTNEntails`). -/
theorem setting1_k5_three_residual_entails_real :
    HyperTNEntails theta5Inc (diamond5Setting1Prem 0x99aacc86) ∧
    HyperTNEntails theta5Inc (diamond5Setting1Prem 0xa89ae8c6) ∧
    HyperTNEntails theta5Inc (diamond5Setting1Prem 0xe9acca86) := by
  simpa only [← hyperTNEntailsK_real_iff] using setting1_k5_three_residual_entailsK ℝ

end Theta5AndSetting1

/-! ==========================================================================
## Part 2 — Setting 2: Disjoint-Union Kronecker Theorem (All Dimensions,
Arbitrary Rectangular Singular Arms, Every Field of Every Characteristic!)
========================================================================== -/

/-! ### Part 2A: Zero-Subtraction `{1}`-Inverse Core & Unconditional All-Field Theorem -/

section DisjointUnionCore

variable {S : Type} [CommSemiring S]
variable {VA WA VB WB WE : Type} [Fintype VA] [Fintype WA] [Fintype VB] [Fintype WB] [Fintype WE]

/-- Left-hub contraction through the two arm blocks `P : WA × VA → S` and `Q : WB × VB → S`,
with passive spectator index `WE`. -/
def leftProd (P : Matrix WA VA S) (Q : Matrix WB VB S) (L : VA × VB × WE → S) :
    WA × WB × WE → S :=
  fun p => ∑ vA : VA, ∑ vB : VB, P p.1 vA * Q p.2.1 vB * L (vA, vB, p.2.2)

/-- Right-hub contraction through block `A` alone (`X_A`). -/
def rightActA (P : Matrix WA VA S) (R : WA × WB × WE → S) : VA × WB × WE → S :=
  fun p => ∑ wA : WA, R (wA, p.2.1, p.2.2) * P wA p.1

/-- Right-hub contraction through block `B` alone (`X_B`). -/
def rightActB (Q : Matrix WB VB S) (R : WA × WB × WE → S) : WA × VB × WE → S :=
  fun p => ∑ wB : WB, R (p.1, wB, p.2.2) * Q wB p.2.1

/-- Right-hub contraction through both blocks `A ∪ B` simultaneously (`X_{A ∪ B}`). -/
def rightActAB (P : Matrix WA VA S) (Q : Matrix WB VB S) (R : WA × WB × WE → S) :
    VA × VB × WE → S :=
  fun p => ∑ wA : WA, ∑ wB : WB, R (wA, wB, p.2.2) * P wA p.1 * Q wB p.2.1

/-- Full scalar contraction `Z = ⟨R, (P ⊗ Q ⊗ I) L⟩`. -/
def fullContract3 (P : Matrix WA VA S) (Q : Matrix WB VB S)
    (L : VA × VB × WE → S) (R : WA × WB × WE → S) : S :=
  ∑ wA : WA, ∑ wB : WB, ∑ wE : WE, R (wA, wB, wE) * leftProd P Q L (wA, wB, wE)

lemma rightActAB_eq_sum_rightActA (P : Matrix WA VA S) (Q : Matrix WB VB S)
    (R : WA × WB × WE → S) (vA : VA) (vB : VB) (wE : WE) :
    rightActAB P Q R (vA, vB, wE) =
      ∑ wB : WB, rightActA P R (vA, wB, wE) * Q wB vB := by
  unfold rightActAB rightActA
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro wB _
  rw [Finset.sum_mul]

lemma rightActAB_eq_sum_rightActB (P : Matrix WA VA S) (Q : Matrix WB VB S)
    (R : WA × WB × WE → S) (vA : VA) (vB : VB) (wE : WE) :
    rightActAB P Q R (vA, vB, wE) =
      ∑ wA : WA, rightActB Q R (wA, vB, wE) * P wA vA := by
  unfold rightActAB rightActB
  apply Finset.sum_congr rfl; intro wA _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro wB _
  ring

/-- **Cross-Cancellation Lemma (`cross_cancellation_rightActAB` — Zero Subtraction!):**
Over EVERY commutative semiring `S`, the three right-hub premises `{X_A, X_B, X_{A ∪ B}}`
entail both mixed-color right-hub equalities `R₀ (P₀ ⊗ Q₁) = R₁ (P₀ ⊗ Q₁)` and
`R₀ (P₁ ⊗ Q₀) = R₁ (P₁ ⊗ Q₀)`. -/
theorem cross_cancellation_rightActAB
    (P₀ P₁ : Matrix WA VA S) (Q₀ Q₁ : Matrix WB VB S) (R₀ R₁ : WA × WB × WE → S)
    (hA : rightActA P₀ R₀ = rightActA P₁ R₁)
    (hB : rightActB Q₀ R₀ = rightActB Q₁ R₁)
    (hAB : rightActAB P₀ Q₀ R₀ = rightActAB P₁ Q₁ R₁) :
    rightActAB P₀ Q₁ R₀ = rightActAB P₀ Q₁ R₁ ∧
    rightActAB P₁ Q₀ R₀ = rightActAB P₁ Q₀ R₁ := by
  constructor
  · funext ⟨vA, vB, wE⟩
    calc
      rightActAB P₀ Q₁ R₀ (vA, vB, wE)
          = ∑ wB : WB, rightActA P₀ R₀ (vA, wB, wE) * Q₁ wB vB :=
            rightActAB_eq_sum_rightActA P₀ Q₁ R₀ vA vB wE
      _ = ∑ wB : WB, rightActA P₁ R₁ (vA, wB, wE) * Q₁ wB vB := by rw [hA]
      _ = rightActAB P₁ Q₁ R₁ (vA, vB, wE) :=
            (rightActAB_eq_sum_rightActA P₁ Q₁ R₁ vA vB wE).symm
      _ = rightActAB P₀ Q₀ R₀ (vA, vB, wE) := by rw [hAB]
      _ = ∑ wA : WA, rightActB Q₀ R₀ (wA, vB, wE) * P₀ wA vA :=
            rightActAB_eq_sum_rightActB P₀ Q₀ R₀ vA vB wE
      _ = ∑ wA : WA, rightActB Q₁ R₁ (wA, vB, wE) * P₀ wA vA := by rw [hB]
      _ = rightActAB P₀ Q₁ R₁ (vA, vB, wE) :=
            (rightActAB_eq_sum_rightActB P₀ Q₁ R₁ vA vB wE).symm
  · funext ⟨vA, vB, wE⟩
    calc
      rightActAB P₁ Q₀ R₀ (vA, vB, wE)
          = ∑ wA : WA, rightActB Q₀ R₀ (wA, vB, wE) * P₁ wA vA :=
            rightActAB_eq_sum_rightActB P₁ Q₀ R₀ vA vB wE
      _ = ∑ wA : WA, rightActB Q₁ R₁ (wA, vB, wE) * P₁ wA vA := by rw [hB]
      _ = rightActAB P₁ Q₁ R₁ (vA, vB, wE) :=
            (rightActAB_eq_sum_rightActB P₁ Q₁ R₁ vA vB wE).symm
      _ = rightActAB P₀ Q₀ R₀ (vA, vB, wE) := by rw [hAB]
      _ = ∑ wB : WB, rightActA P₀ R₀ (vA, wB, wE) * Q₀ wB vB :=
            rightActAB_eq_sum_rightActA P₀ Q₀ R₀ vA vB wE
      _ = ∑ wB : WB, rightActA P₁ R₁ (vA, wB, wE) * Q₀ wB vB := by rw [hA]
      _ = rightActAB P₁ Q₀ R₁ (vA, vB, wE) :=
            (rightActAB_eq_sum_rightActA P₁ Q₀ R₁ vA vB wE).symm

/-- Adjoint identity `⟨R, (P ⊗ Q ⊗ I) X⟩ = ⟨R (P ⊗ Q ⊗ I), X⟩`. -/
lemma fullContract3_eq_sum_rightActAB
    (P : Matrix WA VA S) (Q : Matrix WB VB S)
    (X : VA × VB × WE → S) (R : WA × WB × WE → S) :
    fullContract3 P Q X R =
      ∑ vA : VA, ∑ vB : VB, ∑ wE : WE, rightActAB P Q R (vA, vB, wE) * X (vA, vB, wE) := by
  unfold fullContract3 leftProd rightActAB
  -- Expand LHS and RHS to the same 5-fold sum
  have hL :
      (∑ wA : WA, ∑ wB : WB, ∑ wE : WE,
        R (wA, wB, wE) * ∑ vA : VA, ∑ vB : VB, P wA vA * Q wB vB * X (vA, vB, wE)) =
      ∑ wA : WA, ∑ wB : WB, ∑ wE : WE, ∑ vA : VA, ∑ vB : VB,
        R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
    apply Finset.sum_congr rfl; intro wA _
    apply Finset.sum_congr rfl; intro wB _
    apply Finset.sum_congr rfl; intro wE _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro vA _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro vB _
    ring
  have hR :
      (∑ vA : VA, ∑ vB : VB, ∑ wE : WE,
        (∑ wA : WA, ∑ wB : WB, R (wA, wB, wE) * P wA vA * Q wB vB) * X (vA, vB, wE)) =
      ∑ vA : VA, ∑ vB : VB, ∑ wE : WE, ∑ wA : WA, ∑ wB : WB,
        R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
    apply Finset.sum_congr rfl; intro vA _
    apply Finset.sum_congr rfl; intro vB _
    apply Finset.sum_congr rfl; intro wE _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro wA _
    rw [Finset.sum_mul]
  rw [hL, hR]
  -- Permute (wA, wB, wE, vA, vB) ↔ (vA, vB, wE, wA, wB)
  calc
    (∑ wA : WA, ∑ wB : WB, ∑ wE : WE, ∑ vA : VA, ∑ vB : VB,
        R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE))
        = ∑ wA : WA, ∑ wB : WB, ∑ vA : VA, ∑ wE : WE, ∑ vB : VB,
            R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
          apply Finset.sum_congr rfl; intro wA _
          apply Finset.sum_congr rfl; intro wB _
          exact Finset.sum_comm
    _ = ∑ wA : WA, ∑ vA : VA, ∑ wB : WB, ∑ wE : WE, ∑ vB : VB,
            R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
          apply Finset.sum_congr rfl; intro wA _
          exact Finset.sum_comm
    _ = ∑ vA : VA, ∑ wA : WA, ∑ wB : WB, ∑ wE : WE, ∑ vB : VB,
            R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) :=
          Finset.sum_comm
    _ = ∑ vA : VA, ∑ wA : WA, ∑ wB : WB, ∑ vB : VB, ∑ wE : WE,
            R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
          apply Finset.sum_congr rfl; intro vA _
          apply Finset.sum_congr rfl; intro wA _
          apply Finset.sum_congr rfl; intro wB _
          exact Finset.sum_comm
    _ = ∑ vA : VA, ∑ wA : WA, ∑ vB : VB, ∑ wB : WB, ∑ wE : WE,
            R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
          apply Finset.sum_congr rfl; intro vA _
          apply Finset.sum_congr rfl; intro wA _
          exact Finset.sum_comm
    _ = ∑ vA : VA, ∑ vB : VB, ∑ wA : WA, ∑ wB : WB, ∑ wE : WE,
            R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
          apply Finset.sum_congr rfl; intro vA _
          exact Finset.sum_comm
    _ = ∑ vA : VA, ∑ vB : VB, ∑ wA : WA, ∑ wE : WE, ∑ wB : WB,
            R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
          apply Finset.sum_congr rfl; intro vA _
          apply Finset.sum_congr rfl; intro vB _
          apply Finset.sum_congr rfl; intro wA _
          exact Finset.sum_comm
    _ = ∑ vA : VA, ∑ vB : VB, ∑ wE : WE, ∑ wA : WA, ∑ wB : WB,
            R (wA, wB, wE) * P wA vA * Q wB vB * X (vA, vB, wE) := by
          apply Finset.sum_congr rfl; intro vA _
          apply Finset.sum_congr rfl; intro vB _
          exact Finset.sum_comm

/-- **Image-Intersection Inclusion via `{1}`-Inverses (`leftProd_reconstruct_mixed`):**
If `Λ = (P₀ ⊗ Q₀ ⊗ I) L₀ = (P₁ ⊗ Q₁ ⊗ I) L₁` and `P₀ P₀⁺ P₀ = P₀`, `Q₁ Q₁⁺ Q₁ = Q₁`, then
`Λ` lies in the image of `(P₀ ⊗ Q₁ ⊗ I)`: specifically
`(P₀ ⊗ Q₁ ⊗ I)((P₀⁺ ⊗ Q₁⁺ ⊗ I) Λ) = Λ`. -/
theorem leftProd_reconstruct_mixed
    (P₀ P₁ : Matrix WA VA S) (Q₀ Q₁ : Matrix WB VB S)
    (P₀g : Matrix VA WA S) (Q₁g : Matrix VB WB S)
    (hP₀ : P₀ * P₀g * P₀ = P₀) (hQ₁ : Q₁ * Q₁g * Q₁ = Q₁)
    (L₀ L₁ : VA × VB × WE → S)
    (hK : leftProd P₀ Q₀ L₀ = leftProd P₁ Q₁ L₁) :
    let Λ := leftProd P₀ Q₀ L₀
    let X : VA × VB × WE → S :=
      fun p => ∑ wA : WA, ∑ wB : WB, P₀g p.1 wA * Q₁g p.2.1 wB * Λ (wA, wB, p.2.2)
    leftProd P₀ Q₁ X = Λ := by
  intro Λ X
  -- Step 1: (I ⊗ Q₁ Q₁g ⊗ I) Λ = Λ using Λ = (P₁ ⊗ Q₁ ⊗ I) L₁ and Q₁ Q₁g Q₁ = Q₁.
  have hProjQ : ∀ wA wB wE,
      (∑ wB' : WB, (Q₁ * Q₁g) wB wB' * Λ (wA, wB', wE)) = Λ (wA, wB, wE) := by
    intro wA wB wE
    have hΛ1 : ∀ wB', Λ (wA, wB', wE) = leftProd P₁ Q₁ L₁ (wA, wB', wE) := fun wB' =>
      congrFun hK (wA, wB', wE)
    simp_rw [hΛ1]
    unfold leftProd
    calc
      (∑ wB' : WB, (Q₁ * Q₁g) wB wB' *
          ∑ vA : VA, ∑ vB : VB, P₁ wA vA * Q₁ wB' vB * L₁ (vA, vB, wE))
          = ∑ wB' : WB, ∑ vA : VA, ∑ vB : VB,
              (Q₁ * Q₁g) wB wB' * Q₁ wB' vB * (P₁ wA vA * L₁ (vA, vB, wE)) := by
            apply Finset.sum_congr rfl; intro wB' _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro vA _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro vB _
            ring
      _ = ∑ vA : VA, ∑ wB' : WB, ∑ vB : VB,
              (Q₁ * Q₁g) wB wB' * Q₁ wB' vB * (P₁ wA vA * L₁ (vA, vB, wE)) :=
            Finset.sum_comm
      _ = ∑ vA : VA, ∑ vB : VB, ∑ wB' : WB,
              (Q₁ * Q₁g) wB wB' * Q₁ wB' vB * (P₁ wA vA * L₁ (vA, vB, wE)) := by
            apply Finset.sum_congr rfl; intro vA _
            exact Finset.sum_comm
      _ = ∑ vA : VA, ∑ vB : VB,
              (∑ wB' : WB, (Q₁ * Q₁g) wB wB' * Q₁ wB' vB) * (P₁ wA vA * L₁ (vA, vB, wE)) := by
            apply Finset.sum_congr rfl; intro vA _
            apply Finset.sum_congr rfl; intro vB _
            rw [Finset.sum_mul]
      _ = ∑ vA : VA, ∑ vB : VB, Q₁ wB vB * (P₁ wA vA * L₁ (vA, vB, wE)) := by
            apply Finset.sum_congr rfl; intro vA _
            apply Finset.sum_congr rfl; intro vB _
            have hq : (∑ wB' : WB, (Q₁ * Q₁g) wB wB' * Q₁ wB' vB) = Q₁ wB vB := by
              change ((Q₁ * Q₁g) * Q₁) wB vB = Q₁ wB vB
              rw [hQ₁]
            rw [hq]
      _ = ∑ vA : VA, ∑ vB : VB, P₁ wA vA * Q₁ wB vB * L₁ (vA, vB, wE) := by
            apply Finset.sum_congr rfl; intro vA _
            apply Finset.sum_congr rfl; intro vB _
            ring
  -- Step 2: (P₀ P₀g ⊗ I ⊗ I) Λ = Λ using Λ = (P₀ ⊗ Q₀ ⊗ I) L₀ and P₀ P₀g P₀ = P₀.
  have hProjP : ∀ wA wB wE,
      (∑ wA' : WA, (P₀ * P₀g) wA wA' * Λ (wA', wB, wE)) = Λ (wA, wB, wE) := by
    intro wA wB wE
    change (∑ wA' : WA, (P₀ * P₀g) wA wA' * leftProd P₀ Q₀ L₀ (wA', wB, wE)) =
      leftProd P₀ Q₀ L₀ (wA, wB, wE)
    unfold leftProd
    calc
      (∑ wA' : WA, (P₀ * P₀g) wA wA' *
          ∑ vA : VA, ∑ vB : VB, P₀ wA' vA * Q₀ wB vB * L₀ (vA, vB, wE))
          = ∑ wA' : WA, ∑ vA : VA, ∑ vB : VB,
              (P₀ * P₀g) wA wA' * P₀ wA' vA * (Q₀ wB vB * L₀ (vA, vB, wE)) := by
            apply Finset.sum_congr rfl; intro wA' _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro vA _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro vB _
            ring
      _ = ∑ vA : VA, ∑ wA' : WA, ∑ vB : VB,
              (P₀ * P₀g) wA wA' * P₀ wA' vA * (Q₀ wB vB * L₀ (vA, vB, wE)) :=
            Finset.sum_comm
      _ = ∑ vA : VA, ∑ vB : VB, ∑ wA' : WA,
              (P₀ * P₀g) wA wA' * P₀ wA' vA * (Q₀ wB vB * L₀ (vA, vB, wE)) := by
            apply Finset.sum_congr rfl; intro vA _
            exact Finset.sum_comm
      _ = ∑ vA : VA, ∑ vB : VB,
              (∑ wA' : WA, (P₀ * P₀g) wA wA' * P₀ wA' vA) * (Q₀ wB vB * L₀ (vA, vB, wE)) := by
            apply Finset.sum_congr rfl; intro vA _
            apply Finset.sum_congr rfl; intro vB _
            rw [Finset.sum_mul]
      _ = ∑ vA : VA, ∑ vB : VB, P₀ wA vA * (Q₀ wB vB * L₀ (vA, vB, wE)) := by
            apply Finset.sum_congr rfl; intro vA _
            apply Finset.sum_congr rfl; intro vB _
            have hp : (∑ wA' : WA, (P₀ * P₀g) wA wA' * P₀ wA' vA) = P₀ wA vA := by
              change ((P₀ * P₀g) * P₀) wA vA = P₀ wA vA
              rw [hP₀]
            rw [hp]
      _ = ∑ vA : VA, ∑ vB : VB, P₀ wA vA * Q₀ wB vB * L₀ (vA, vB, wE) := by
            apply Finset.sum_congr rfl; intro vA _
            apply Finset.sum_congr rfl; intro vB _
            ring
  -- Step 3: Compose the two projections.
  funext ⟨wA, wB, wE⟩
  unfold leftProd
  calc
    (∑ vA : VA, ∑ vB : VB, P₀ wA vA * Q₁ wB vB * X (vA, vB, wE))
        = ∑ vA : VA, ∑ vB : VB, ∑ wA' : WA, ∑ wB' : WB,
            (P₀ wA vA * P₀g vA wA') * (Q₁ wB vB * Q₁g vB wB') * Λ (wA', wB', wE) := by
          apply Finset.sum_congr rfl; intro vA _
          apply Finset.sum_congr rfl; intro vB _
          dsimp only [X]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro wA' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro wB' _
          ring
    _ = ∑ vA : VA, ∑ wA' : WA, ∑ vB : VB, ∑ wB' : WB,
            (P₀ wA vA * P₀g vA wA') * (Q₁ wB vB * Q₁g vB wB') * Λ (wA', wB', wE) := by
          apply Finset.sum_congr rfl; intro vA _
          exact Finset.sum_comm
    _ = ∑ wA' : WA, ∑ vA : VA, ∑ vB : VB, ∑ wB' : WB,
            (P₀ wA vA * P₀g vA wA') * (Q₁ wB vB * Q₁g vB wB') * Λ (wA', wB', wE) :=
          Finset.sum_comm
    _ = ∑ wA' : WA, ∑ vA : VA, ∑ wB' : WB, ∑ vB : VB,
            (P₀ wA vA * P₀g vA wA') * (Q₁ wB vB * Q₁g vB wB') * Λ (wA', wB', wE) := by
          apply Finset.sum_congr rfl; intro wA' _
          apply Finset.sum_congr rfl; intro vA _
          exact Finset.sum_comm
    _ = ∑ wA' : WA, ∑ wB' : WB, ∑ vA : VA, ∑ vB : VB,
            (P₀ wA vA * P₀g vA wA') * (Q₁ wB vB * Q₁g vB wB') * Λ (wA', wB', wE) := by
          apply Finset.sum_congr rfl; intro wA' _
          exact Finset.sum_comm
    _ = ∑ wA' : WA, (P₀ * P₀g) wA wA' *
          ∑ wB' : WB, (Q₁ * Q₁g) wB wB' * Λ (wA', wB', wE) := by
          apply Finset.sum_congr rfl; intro wA' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro wB' _
          change (∑ vA : VA, ∑ vB : VB,
              (P₀ wA vA * P₀g vA wA') * (Q₁ wB vB * Q₁g vB wB') * Λ (wA', wB', wE)) =
            (∑ vA : VA, P₀ wA vA * P₀g vA wA') *
              ((∑ vB : VB, Q₁ wB vB * Q₁g vB wB') * Λ (wA', wB', wE))
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro vA _
          rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ wA' : WA, (P₀ * P₀g) wA wA' * Λ (wA', wB, wE) := by
          apply Finset.sum_congr rfl; intro wA' _
          rw [hProjQ]
    _ = Λ (wA, wB, wE) := hProjP wA wB wE

/-- **Zero-Subtraction Semiring Disjoint-Union Theorem (`disjointUnion_semiring_of_genInv`):**
Over EVERY commutative semiring `S`, whenever `P₀` and `Q₁` admit `{1}`-inverses, the 4 premises
`{K, X_A, X_B, X_{A ∪ B}}` entail `fullContract3 P₀ Q₀ L₀ R₀ = fullContract3 P₁ Q₁ L₁ R₁`
unconditionally with ZERO subtraction! -/
theorem disjointUnion_semiring_of_genInv
    (P₀ P₁ : Matrix WA VA S) (Q₀ Q₁ : Matrix WB VB S)
    (P₀g : Matrix VA WA S) (Q₁g : Matrix VB WB S)
    (hP₀ : P₀ * P₀g * P₀ = P₀) (hQ₁ : Q₁ * Q₁g * Q₁ = Q₁)
    (L₀ L₁ : VA × VB × WE → S) (R₀ R₁ : WA × WB × WE → S)
    (hK : leftProd P₀ Q₀ L₀ = leftProd P₁ Q₁ L₁)
    (hA : rightActA P₀ R₀ = rightActA P₁ R₁)
    (hB : rightActB Q₀ R₀ = rightActB Q₁ R₁)
    (hAB : rightActAB P₀ Q₀ R₀ = rightActAB P₁ Q₁ R₁) :
    fullContract3 P₀ Q₀ L₀ R₀ = fullContract3 P₁ Q₁ L₁ R₁ := by
  let Λ := leftProd P₀ Q₀ L₀
  let X : VA × VB × WE → S :=
    fun p => ∑ wA : WA, ∑ wB : WB, P₀g p.1 wA * Q₁g p.2.1 wB * Λ (wA, wB, p.2.2)
  have hRecon : leftProd P₀ Q₁ X = Λ :=
    leftProd_reconstruct_mixed P₀ P₁ Q₀ Q₁ P₀g Q₁g hP₀ hQ₁ L₀ L₁ hK
  have hCross : rightActAB P₀ Q₁ R₀ = rightActAB P₀ Q₁ R₁ :=
    (cross_cancellation_rightActAB P₀ P₁ Q₀ Q₁ R₀ R₁ hA hB hAB).1
  calc
    fullContract3 P₀ Q₀ L₀ R₀
        = ∑ wA : WA, ∑ wB : WB, ∑ wE : WE, R₀ (wA, wB, wE) * leftProd P₀ Q₁ X (wA, wB, wE) := by
          unfold fullContract3; rw [hRecon]
    _ = fullContract3 P₀ Q₁ X R₀ := rfl
    _ = ∑ vA : VA, ∑ vB : VB, ∑ wE : WE, rightActAB P₀ Q₁ R₀ (vA, vB, wE) * X (vA, vB, wE) :=
          fullContract3_eq_sum_rightActAB P₀ Q₁ X R₀
    _ = ∑ vA : VA, ∑ vB : VB, ∑ wE : WE, rightActAB P₀ Q₁ R₁ (vA, vB, wE) * X (vA, vB, wE) := by
          rw [hCross]
    _ = fullContract3 P₀ Q₁ X R₁ := (fullContract3_eq_sum_rightActAB P₀ Q₁ X R₁).symm
    _ = ∑ wA : WA, ∑ wB : WB, ∑ wE : WE, R₁ (wA, wB, wE) * Λ (wA, wB, wE) := by
          unfold fullContract3; rw [hRecon]
    _ = fullContract3 P₁ Q₁ L₁ R₁ := by
          unfold fullContract3; dsimp only [Λ]; rw [hK]

/-- **HEADLINE THEOREM 2A (`disjointUnion_field_allDim` — Arbitrary Characteristic, Arbitrary
Rectangular Singular Pencils, No Algebraic Closure Required!):**
Over EVERY field `K` of EVERY characteristic (including `char = 2, 3, ...`), for completely
arbitrary finite-dimensional rectangular singular arm pencils `(P₀, P₁)` and `(Q₀, Q₁)` and
passive spectator space `WE`, the four premises `{K, X_A, X_B, X_{A ∪ B}}` entail `Z₀ = Z₁`
unconditionally! -/
theorem disjointUnion_field_allDim (K : Type) [Field K]
    {VA WA VB WB WE : Type} [Fintype VA] [Fintype WA] [Fintype VB] [Fintype WB] [Fintype WE]
    (P₀ P₁ : Matrix WA VA K) (Q₀ Q₁ : Matrix WB VB K)
    (L₀ L₁ : VA × VB × WE → K) (R₀ R₁ : WA × WB × WE → K)
    (hK : leftProd P₀ Q₀ L₀ = leftProd P₁ Q₁ L₁)
    (hA : rightActA P₀ R₀ = rightActA P₁ R₁)
    (hB : rightActB Q₀ R₀ = rightActB Q₁ R₁)
    (hAB : rightActAB P₀ Q₀ R₀ = rightActAB P₁ Q₁ R₁) :
    fullContract3 P₀ Q₀ L₀ R₀ = fullContract3 P₁ Q₁ L₁ R₁ := by
  obtain ⟨P₀g, hP₀⟩ := exists_generalized_inverse_field P₀
  obtain ⟨Q₁g, hQ₁⟩ := exists_generalized_inverse_field Q₁
  exact disjointUnion_semiring_of_genInv P₀ P₁ Q₀ Q₁ P₀g Q₁g hP₀ hQ₁ L₀ L₁ R₀ R₁ hK hA hB hAB

/-- Direct instantiation over every algebraically closed field `[Field K] [IsAlgClosed K]`
(matching `19b-k5-diamonds.md` Theorem 2.1). -/
theorem disjointUnion_algClosed_allDim (K : Type) [Field K] [IsAlgClosed K]
    {VA WA VB WB WE : Type} [Fintype VA] [Fintype WA] [Fintype VB] [Fintype WB] [Fintype WE]
    (P₀ P₁ : Matrix WA VA K) (Q₀ Q₁ : Matrix WB VB K)
    (L₀ L₁ : VA × VB × WE → K) (R₀ R₁ : WA × WB × WE → K)
    (hK : leftProd P₀ Q₀ L₀ = leftProd P₁ Q₁ L₁)
    (hA : rightActA P₀ R₀ = rightActA P₁ R₁)
    (hB : rightActB Q₀ R₀ = rightActB Q₁ R₁)
    (hAB : rightActAB P₀ Q₀ R₀ = rightActAB P₁ Q₁ R₁) :
    fullContract3 P₀ Q₀ L₀ R₀ = fullContract3 P₁ Q₁ L₁ R₁ :=
  disjointUnion_field_allDim K P₀ P₁ Q₀ Q₁ L₀ L₁ R₀ R₁ hK hA hB hAB

end DisjointUnionCore

/-! ### Part 2B: Explicit Kronecker Block Case A & Case B Verification (`19b-k5-diamonds.md` §2) -/

section KroneckerBlocks

/-- Standard `k × k` finite Jordan block pencil `J_k(λ)`: `(I_k, J_k(λ))`. -/
def jordanBlockPencil (K : Type) [CommRing K] (k : ℕ) (lam : K) :
    Matrix (Fin k) (Fin k) K × Matrix (Fin k) (Fin k) K :=
  (1, Matrix.of fun i j => if i = j then lam else if i.val + 1 = j.val then 1 else 0)

/-- Infinite-eigenvalue Jordan block pencil `J_k(∞)`: `(J_k(0), I_k)`. -/
def jordanInfPencil (K : Type) [CommRing K] (k : ℕ) :
    Matrix (Fin k) (Fin k) K × Matrix (Fin k) (Fin k) K :=
  ((jordanBlockPencil K k 0).2, 1)

/-- Right singular Kronecker block `L_ε` (`ε × (ε + 1)`):
`(L_ε^(0) v)_i = v_i`, `(L_ε^(1) v)_i = v_{i+1}`. -/
def rightSingPencil (K : Type) [CommRing K] (ε : ℕ) :
    Matrix (Fin ε) (Fin (ε + 1)) K × Matrix (Fin ε) (Fin (ε + 1)) K :=
  (Matrix.of fun i j => if i.val = j.val then 1 else 0,
   Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0)

/-- Left singular Kronecker block `L_η^T` (`(η + 1) × η`). -/
def leftSingPencil (K : Type) [CommRing K] (η : ℕ) :
    Matrix (Fin (η + 1)) (Fin η) K × Matrix (Fin (η + 1)) (Fin η) K :=
  ((rightSingPencil K η).1.transpose, (rightSingPencil K η).2.transpose)

/-- **Case A (Injective `P₀`):** Whenever `P₀ : Matrix m n K` is left-injective
(`Function.Injective P₀.mulVec`), `(P₀ ⊗ Q₁)(r₀ - r₁) = 0` immediately forces
`(I ⊗ Q₁)(r₀ - r₁) = 0`, placing `r₀ - r₁ ∈ ker(P₁ ⊗ Q₁)`. -/
theorem kronecker_caseA_injectiveP0 {K : Type} [CommRing K]
    {mP nP mQ nQ : Type} [Fintype mP] [Fintype nP] [Fintype mQ] [Fintype nQ]
    (P₀ P₁ : Matrix mP nP K) (Q₁ : Matrix mQ nQ K)
    (hInj : Function.Injective P₀.mulVec)
    (Δ : nP × nQ → K)
    (hCross : ∀ i j, ∑ a : nP, ∑ b : nQ, P₀ i a * Q₁ j b * Δ (a, b) = 0) :
    (∀ a j, ∑ b : nQ, Q₁ j b * Δ (a, b) = 0) ∧
    (∀ i j, ∑ a : nP, ∑ b : nQ, P₁ i a * Q₁ j b * Δ (a, b) = 0) := by
  have hIQ : ∀ a j, ∑ b : nQ, Q₁ j b * Δ (a, b) = 0 := by
    intro a j
    let u : nP → K := fun a' => ∑ b : nQ, Q₁ j b * Δ (a', b)
    have hP0u : P₀.mulVec u = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, u]
      calc
        (∑ a' : nP, P₀ i a' * ∑ b : nQ, Q₁ j b * Δ (a', b))
            = ∑ a' : nP, ∑ b : nQ, P₀ i a' * Q₁ j b * Δ (a', b) := by
              apply Finset.sum_congr rfl; intro a' _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro b _
              ring
        _ = 0 := hCross i j
    have hu0 : u = 0 := hInj (by rw [hP0u, Matrix.mulVec_zero])
    exact congrFun hu0 a
  refine ⟨hIQ, fun i j => ?_⟩
  calc
    (∑ a : nP, ∑ b : nQ, P₁ i a * Q₁ j b * Δ (a, b))
        = ∑ a : nP, P₁ i a * ∑ b : nQ, Q₁ j b * Δ (a, b) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          ring
    _ = ∑ a : nP, P₁ i a * 0 := by
          apply Finset.sum_congr rfl; intro a _
          rw [hIQ a j]
    _ = 0 := by simp

/-- **Case A (Injective `P₁`):** Symmetrically, whenever `P₁` is left-injective,
`(P₁ ⊗ Q₀)(r₀ - r₁) = 0` immediately forces `(I ⊗ Q₀)(r₀ - r₁) = 0`, placing
`r₀ - r₁ ∈ ker(P₀ ⊗ Q₀)`. -/
theorem kronecker_caseA_injectiveP1 {K : Type} [CommRing K]
    {mP nP mQ nQ : Type} [Fintype mP] [Fintype nP] [Fintype mQ] [Fintype nQ]
    (P₀ P₁ : Matrix mP nP K) (Q₀ : Matrix mQ nQ K)
    (hInj : Function.Injective P₁.mulVec)
    (Δ : nP × nQ → K)
    (hCross : ∀ i j, ∑ a : nP, ∑ b : nQ, P₁ i a * Q₀ j b * Δ (a, b) = 0) :
    (∀ a j, ∑ b : nQ, Q₀ j b * Δ (a, b) = 0) ∧
    (∀ i j, ∑ a : nP, ∑ b : nQ, P₀ i a * Q₀ j b * Δ (a, b) = 0) :=
  kronecker_caseA_injectiveP0 P₁ P₀ Q₀ hInj Δ hCross

/-- `P₀ = I_k` of `J_k(λ)` (including `λ = 0`) is left-injective; `P₁ = I_k` of `J_k(∞)` is
left-injective; both matrices of `L_η^T` are left-injective. -/
lemma kronecker_caseA_blocks_injective (K : Type) [CommRing K] (k η : ℕ) (lam : K) :
    Function.Injective (jordanBlockPencil K k lam).1.mulVec ∧
    Function.Injective (jordanInfPencil K k).2.mulVec ∧
    Function.Injective (leftSingPencil K η).1.mulVec ∧
    Function.Injective (leftSingPencil K η).2.mulVec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v h; simpa [jordanBlockPencil] using h
  · intro u v h; simpa [jordanInfPencil] using h
  · intro u v h
    funext j
    have hj := congrFun h ⟨j.val, by omega⟩
    simp only [leftSingPencil, rightSingPencil, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply] at hj
    have hsum : ∀ w : Fin η → K,
        (∑ x : Fin η, (if x.val = j.val then (1 : K) else 0) * w x) = w j := by
      intro w
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        have : x.val ≠ j.val := fun hv => hxj (Fin.ext hv)
        simp [this]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hsum u, hsum v] at hj
    exact hj
  · intro u v h
    funext j
    have hj := congrFun h ⟨j.val + 1, by omega⟩
    simp only [leftSingPencil, rightSingPencil, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply] at hj
    have hsum : ∀ w : Fin η → K,
        (∑ x : Fin η, (if x.val + 1 = j.val + 1 then (1 : K) else 0) * w x) = w j := by
      intro w
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        have : x.val ≠ j.val := fun hv => hxj (Fin.ext hv)
        simp [this]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hsum u, hsum v] at hj
    exact hj

/-- **Case B (`kronecker_caseB_rightSing_interior` — Exact 3-Step Chain on `L_ε ⊗ L_{ε'}`):**
For right-singular Kronecker blocks `P = L_ε` and `Q = L_{ε'}` over ANY commutative ring `K`,
the three premises `X_A`, `X_B`, `X_{A ∪ B}` directly give
`r₀(i, j) = r₁(i+1, j) = r₀(i, j-1) = r₁(i, j)` for EVERY interior index
`1 ≤ i ≤ ε - 1`, `1 ≤ j ≤ ε' - 1` (and in fact for all `0 ≤ i ≤ ε - 1`, `1 ≤ j ≤ ε'`),
vanishing on the entire interior intersection `im(P₀^T ⊗ Q₀^T) ∩ im(P₁^T ⊗ Q₁^T)`! -/
theorem kronecker_caseB_rightSing_interior {K : Type} [CommRing K] {ε ε' : ℕ}
    (r₀ r₁ : Fin (ε + 1) → Fin (ε' + 1) → K)
    (hXA : ∀ (i : Fin ε) (j : Fin (ε' + 1)),
      r₀ ⟨i.val, by omega⟩ j = r₁ ⟨i.val + 1, by omega⟩ j)
    (hXB : ∀ (i : Fin (ε + 1)) (j : Fin ε'),
      r₀ i ⟨j.val, by omega⟩ = r₁ i ⟨j.val + 1, by omega⟩)
    (hXAB : ∀ (i : Fin ε) (j : Fin ε'),
      r₀ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = r₁ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
    (i : Fin (ε + 1)) (j : Fin (ε' + 1))
    (hi : i.val < ε) (hj0 : 1 ≤ j.val) :
    r₀ i j - r₁ i j = 0 := by
  let i₀ : Fin ε := ⟨i.val, hi⟩
  let j₀ : Fin ε' := ⟨j.val - 1, by omega⟩
  have hiEq : (⟨i₀.val, by omega⟩ : Fin (ε + 1)) = i := Fin.ext rfl
  have hjEq : (⟨j₀.val + 1, by omega⟩ : Fin (ε' + 1)) = j := by
    ext; simp [j₀]; omega
  have h1 : r₀ i j = r₁ ⟨i₀.val + 1, by omega⟩ j := by
    simpa [hiEq] using hXA i₀ j
  have h2 : r₀ i ⟨j₀.val, by omega⟩ = r₁ ⟨i₀.val + 1, by omega⟩ j := by
    simpa [hiEq, hjEq] using hXAB i₀ j₀
  have h3 : r₀ i ⟨j₀.val, by omega⟩ = r₁ i j := by
    simpa [hjEq] using hXB i j₀
  have hEq : r₀ i j = r₁ i j := h1.trans (h2.symm.trans h3)
  exact sub_eq_zero.mpr hEq

end KroneckerBlocks

/-! ### Part 2C: Full Plain 5-Arm `Θ(2,2,2,2,2)` Closure & Sharpness Witnesses -/

section PlainTheta5Closure

/-- Setting 2 premise set on plain 5-arm `Θ(2,2,2,2,2)`:
left-hub premise `K = (leftHubAllArms, rightLegs)` together with right-hub premises
`X_S = (rightHubArms S, rightHubBoundary S)` for all `S ∈ ℱ`. -/
def plainTheta5Prem (ℱ : Finset (Finset (Fin 5))) :
    Finset (Finset (Fin 7) × Finset (Fin 5 × Bool)) :=
  insert (leftHubAllArms, boundaryLegs theta5Inc leftHubAllArms)
    (ℱ.image (fun S => (rightHubArms S, boundaryLegs theta5Inc (rightHubArms S))))

/-- Canonical leg assignment on `theta5Inc 0` (`= leftLegs`) from a 5-tuple of left leg values. -/
private def mkLeftAssign {Dom : Fin 5 × Bool → Type}
    (v : ∀ i : Fin 5, Dom (i, false)) : LegAssign Dom (theta5Inc 0) :=
  fun l =>
    have hb : l.1.2 = false := (mem_leftLegs_iff l.1).mp l.2
    cast (by rcases l with ⟨⟨i, b⟩, hl⟩; dsimp only at hb; subst hb; rfl) (v l.1.1)

/-- Canonical leg assignment on `theta5Inc 1` (`= rightLegs`) from a 5-tuple of right leg values. -/
private def mkRightAssign {Dom : Fin 5 × Bool → Type}
    (w : ∀ i : Fin 5, Dom (i, true)) : LegAssign Dom (theta5Inc 1) :=
  fun l =>
    have hb : l.1.2 = true := (mem_rightLegs_iff l.1).mp l.2
    cast (by rcases l with ⟨⟨i, b⟩, hl⟩; dsimp only at hb; subst hb; rfl) (w l.1.1)

/-- Canonical leg assignment on `rightLegs` from a 5-tuple of right leg values. -/
private def mkRightLegsAssign {Dom : Fin 5 × Bool → Type}
    (w : ∀ i : Fin 5, Dom (i, true)) : LegAssign Dom rightLegs :=
  mkRightAssign w

/-- Canonical leg assignment on `theta5Inc (armSite i) = {(i, false), (i, true)}`. -/
private def mkArmAssign {Dom : Fin 5 × Bool → Type} (i : Fin 5)
    (v : Dom (i, false)) (w : Dom (i, true)) :
    LegAssign Dom (theta5Inc (armSite i)) :=
  fun l =>
    have hmem : l.1 = (i, false) ∨ l.1 = (i, true) := by
      have hl : l.1 ∈ ({(i, false), (i, true)} : Finset (Fin 5 × Bool)) := l.2
      simpa using hl
    if h : l.1 = (i, false) then cast (by rw [h]) v
    else
      have h' : l.1 = (i, true) := hmem.resolve_left h
      cast (by rw [h']) w

/-- Canonical leg assignment on `rightHubBoundary S` from left values on `S` and right values
on `univ \ S`. -/
private def mkRHBAssign {Dom : Fin 5 × Bool → Type} (S : Finset (Fin 5))
    (vS : ∀ i : S, Dom (i.1, false))
    (wR : ∀ i : (Finset.univ \ S : Finset (Fin 5)), Dom (i.1, true)) :
    LegAssign Dom (rightHubBoundary S) :=
  fun l =>
    have hmem := (mem_rightHubBoundary_iff S l.1).mp l.2
    if hb : l.1.2 = false then
      have hiS : l.1.1 ∈ S := by
        rcases hmem with ⟨_, h⟩ | ⟨ht, _⟩
        · exact h
        · rw [hb] at ht; cases ht
      cast (by rcases l with ⟨⟨i, b⟩, _⟩; dsimp only at hb; subst hb; rfl) (vS ⟨l.1.1, hiS⟩)
    else
      have ht : l.1.2 = true := by cases h : l.1.2 <;> simp_all
      have hiR : l.1.1 ∈ Finset.univ \ S := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hmem with ⟨hf, _⟩ | ⟨_, h⟩
        · exact absurd hf hb
        · exact h
      cast (by rcases l with ⟨⟨i, b⟩, _⟩; dsimp only at ht; subst ht; rfl) (wR ⟨l.1.1, hiR⟩)

private lemma theta5_univ_biUnion :
    (Finset.univ : Finset (Fin 7)).biUnion theta5Inc = Finset.univ := by
  ext ⟨i, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  refine ⟨armSite i, ?_⟩
  rw [theta5Inc_armSite]
  cases b <;> simp

private lemma theta5_leftHubAllArms_biUnion :
    leftHubAllArms.biUnion theta5Inc = Finset.univ := by
  ext ⟨i, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  refine ⟨armSite i, ?_, ?_⟩
  · simp [leftHubAllArms, armSite_ne_one]
  · rw [theta5Inc_armSite]; cases b <;> simp

private lemma theta5_rightHubArms_biUnion_sdiff (S : Finset (Fin 5)) :
    ((rightHubArms S).biUnion theta5Inc) \ rightHubBoundary S =
      S.image (fun i => (i, true)) := by
  ext ⟨i, b⟩
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, mem_rightHubBoundary_iff,
    Finset.mem_image, Prod.mk.injEq]
  cases b
  · constructor
    · rintro ⟨⟨s, hs, hl⟩, hNot⟩
      exfalso
      apply hNot
      left
      refine ⟨rfl, ?_⟩
      rw [mem_rightHubArms_iff] at hs
      rcases hs with rfl | ⟨j, hjS, rfl⟩
      · rw [theta5Inc_one, mem_rightLegs_iff] at hl; cases hl
      · rw [theta5Inc_armSite] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true,
          Bool.false_eq_true, and_false, or_false] at hl
        subst hl; exact hjS
    · rintro ⟨_, _, _, h⟩; cases h
  · simp only [Bool.true_eq_false, false_and, false_or, true_and, not_not, and_true,
      exists_eq_right]
    constructor
    · exact And.right
    · intro hiS
      refine ⟨⟨1, (mem_rightHubArms_iff S 1).mpr (Or.inl rfl), ?_⟩, hiS⟩
      rw [theta5Inc_one, mem_rightLegs_iff]

/-- Split `(Fin 5 × Bool)` leg assignments into left tuple `∀ i, Dom (i, false)` and right tuple
`∀ i, Dom (i, true)`. -/
private def fullLegEquiv {Dom : Fin 5 × Bool → Type} :
    LegAssign Dom (((Finset.univ : Finset (Fin 7)).biUnion theta5Inc) \ ∅) ≃
      ((∀ i : Fin 5, Dom (i, false)) × (∀ i : Fin 5, Dom (i, true))) where
  toFun w :=
    (fun i => w ⟨(i, false), by rw [theta5_univ_biUnion]; simp⟩,
     fun i => w ⟨(i, true), by rw [theta5_univ_biUnion]; simp⟩)
  invFun p l :=
    match l with
    | ⟨(i, false), _⟩ => p.1 i
    | ⟨(i, true), _⟩ => p.2 i
  left_inv w := by
    funext ⟨⟨i, b⟩, hl⟩
    cases b <;> rfl
  right_inv := fun ⟨v, w⟩ => rfl

/-- Left-hub internal legs `((leftHubAllArms.biUnion theta5Inc) \ rightLegs)` correspond to
`∀ i : Fin 5, Dom (i, false)`. -/
private def leftHubIntEquiv {Dom : Fin 5 × Bool → Type} :
    LegAssign Dom ((leftHubAllArms.biUnion theta5Inc) \ rightLegs) ≃
      (∀ i : Fin 5, Dom (i, false)) where
  toFun w i := w ⟨(i, false), by
    rw [theta5_leftHubAllArms_biUnion]
    simp [mem_rightLegs_iff]⟩
  invFun v l :=
    have hb : l.1.2 = false := by
      have hnr : l.1 ∉ rightLegs := (Finset.mem_sdiff.mp l.2).2
      rw [mem_rightLegs_iff] at hnr
      cases h : l.1.2 <;> simp_all
    cast (by rcases l with ⟨⟨i, b⟩, _⟩; dsimp only at hb; subst hb; rfl) (v l.1.1)
  left_inv w := by
    funext ⟨⟨i, b⟩, hl⟩
    have hb : b = false := by
      have hnr : (i, b) ∉ rightLegs := (Finset.mem_sdiff.mp hl).2
      rw [mem_rightLegs_iff] at hnr
      cases b <;> simp_all
    subst hb; rfl
  right_inv v := by
    funext i; rfl

/-- Right-hub internal legs `((rightHubArms S).biUnion theta5Inc \ rightHubBoundary S)`
correspond to `∀ i : S, Dom (i.1, true)`. -/
private def rightHubIntEquiv {Dom : Fin 5 × Bool → Type} (S : Finset (Fin 5)) :
    LegAssign Dom (((rightHubArms S).biUnion theta5Inc) \ rightHubBoundary S) ≃
      (∀ i : S, Dom (i.1, true)) where
  toFun w i := w ⟨(i.1, true), by
    rw [theta5_rightHubArms_biUnion_sdiff]
    exact Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
  invFun wS l :=
    have hmem : l.1 ∈ S.image (fun i => (i, true)) := by
      simpa [theta5_rightHubArms_biUnion_sdiff] using l.2
    have hb : l.1.2 = true := by
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      rw [← hj]
    have hiS : l.1.1 ∈ S := by
      rcases Finset.mem_image.mp hmem with ⟨j, hjS, hj⟩
      rw [← hj]; exact hjS
    cast (by rcases l with ⟨⟨i, b⟩, _⟩; dsimp only at hb; subst hb; rfl) (wS ⟨l.1.1, hiS⟩)
  left_inv w := by
    funext ⟨⟨i, b⟩, hl⟩
    have hmem : (i, b) ∈ S.image (fun j => (j, true)) := by
      simpa [theta5_rightHubArms_biUnion_sdiff] using hl
    rcases Finset.mem_image.mp hmem with ⟨j, hjS, hj⟩
    rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
    rfl
  right_inv wS := by
    funext ⟨i, hiS⟩; rfl

/-- Split a 5-wire assignment into disjoint blocks `A`, `B`, and `E = univ \ (A ∪ B)`. -/
private def split3Pi {X : Fin 5 → Type} {A B : Finset (Fin 5)} (hDisj : Disjoint A B) :
    (∀ i : Fin 5, X i) ≃
      ((∀ i : A, X i.1) × (∀ i : B, X i.1) × (∀ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)), X i.1)) where
  toFun f := (fun i => f i.1, fun i => f i.1, fun i => f i.1)
  invFun p i :=
    if hA : i ∈ A then p.1 ⟨i, hA⟩
    else if hB : i ∈ B then p.2.1 ⟨i, hB⟩
    else p.2.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hA, hB]⟩⟩
  left_inv f := by
    funext i
    by_cases hA : i ∈ A
    · simp [hA]
    · by_cases hB : i ∈ B
      · simp [hA, hB]
      · simp [hA, hB]
  right_inv := fun ⟨pA, pB, pE⟩ => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; simp [i.2]
    · funext i
      have hNotA : i.1 ∉ A := Finset.disjoint_right.mp hDisj i.2
      simp [hNotA, i.2]
    · funext i
      have hNotAB : i.1 ∉ A ∪ B := (Finset.mem_sdiff.mp i.2).2
      have hNotA : i.1 ∉ A := fun h => hNotAB (Finset.mem_union_left B h)
      have hNotB : i.1 ∉ B := fun h => hNotAB (Finset.mem_union_right A h)
      simp [hNotA, hNotB]

/-- Split a 5-wire product over `Fin 5` across `A`, `B`, and `E = univ \ (A ∪ B)`. -/
private lemma prod_fin5_split3 {M : Type} [CommMonoid M]
    {A B : Finset (Fin 5)} (hDisj : Disjoint A B) (f : Fin 5 → M) :
    (∏ i : Fin 5, f i) =
      (∏ i : A, f i.1) * (∏ i : B, f i.1) *
        (∏ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)), f i.1) := by
  have hU : (Finset.univ : Finset (Fin 5)) = (A ∪ B) ∪ (Finset.univ \ (A ∪ B)) := by
    ext i; by_cases h : i ∈ A ∪ B <;> simp
  calc
    (∏ i : Fin 5, f i) = ∏ i ∈ (Finset.univ : Finset (Fin 5)), f i := rfl
    _ = ∏ i ∈ (A ∪ B) ∪ (Finset.univ \ (A ∪ B)), f i := by rw [← hU]
    _ = (∏ i ∈ A ∪ B, f i) * (∏ i ∈ Finset.univ \ (A ∪ B), f i) :=
          Finset.prod_union Finset.disjoint_sdiff
    _ = (∏ i ∈ A, f i) * (∏ i ∈ B, f i) * (∏ i ∈ Finset.univ \ (A ∪ B), f i) := by
          rw [Finset.prod_union hDisj]
    _ = (∏ i : A, f i.1) * (∏ i : B, f i.1) *
          (∏ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)), f i.1) := by
          rw [Finset.prod_coe_sort, Finset.prod_coe_sort, Finset.prod_coe_sort]

/-- Extract the 7-site product over `Fin 7` as `f 0 * f 1 * ∏ i : Fin 5, f (armSite i)`. -/
private lemma prod_fin7_theta5 {M : Type} [CommMonoid M] (f : Fin 7 → M) :
    (∏ s : Fin 7, f s) = f 0 * f 1 * ∏ i : Fin 5, f (armSite i) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_five, Fin.prod_univ_five]
  simp only [Fin.succ_zero_eq_one, armSite, mul_assoc]
  rfl

/-- Extract the product over `leftHubAllArms` as `f 0 * ∏ i : Fin 5, f (armSite i)`. -/
private lemma prod_leftHubAllArms {M : Type} [CommMonoid M] (f : Fin 7 → M) :
    (∏ s ∈ leftHubAllArms, f s) = f 0 * ∏ i : Fin 5, f (armSite i) := by
  have hset : leftHubAllArms = insert 0 (Finset.univ.image armSite) := by
    ext s
    simp only [leftHubAllArms, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hs1
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      · right; refine ⟨⟨s.val - 2, by omega⟩, ?_⟩; ext; simp [armSite]; omega
    · rintro (rfl | ⟨i, rfl⟩)
      · decide
      · exact armSite_ne_one i
  rw [hset, Finset.prod_insert]
  · rw [Finset.prod_image (fun a _ b _ h => armSite_injective h)]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i => armSite_ne_zero i

/-- Extract the product over `rightHubArms S` as `f 1 * ∏ i : S, f (armSite i.1)`. -/
private lemma prod_rightHubArms {M : Type} [CommMonoid M] (S : Finset (Fin 5)) (f : Fin 7 → M) :
    (∏ s ∈ rightHubArms S, f s) = f 1 * ∏ i ∈ S, f (armSite i) := by
  rw [rightHubArms, Finset.prod_insert]
  · rw [Finset.prod_image (fun a _ b _ h => armSite_injective h)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun i _ => armSite_ne_one i

private lemma evalSubTNK_eq_of_boundary_eq {K E L : Type} [Field K] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    {inc : E → Finset L} {T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)}
    {A : Finset E} {O₁ O₂ : Finset L} (hO : O₁ = O₂)
    (h : evalSubTNK inc T₁ A O₁ = evalSubTNK inc T₂ A O₁) :
    evalSubTNK inc T₁ A O₂ = evalSubTNK inc T₂ A O₂ := by
  subst hO; exact h

/-- Evaluate `evalFullTNK theta5Inc T ∅ emptyPt` in terms of `L_vec`, `R_vec`, `armMat`. -/
private lemma evalFullTNK_theta5_eq {K : Type} [Field K]
    {Dom : Fin 5 × Bool → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s))
    (x₀ : LegAssign Dom ∅) :
    evalFullTNK theta5Inc T ∅ x₀ =
      ∑ v : (∀ i : Fin 5, Dom (i, false)),
      ∑ w : (∀ i : Fin 5, Dom (i, true)),
        T 0 (mkLeftAssign v) * T 1 (mkRightAssign w) *
        ∏ i : Fin 5, T (armSite i) (mkArmAssign i (v i) (w i)) := by
  unfold evalFullTNK evalSubTNK
  rw [Fintype.sum_equiv fullLegEquiv _
    (fun p => T 0 (mkLeftAssign p.1) * T 1 (mkRightAssign p.2) *
      ∏ i : Fin 5, T (armSite i) (mkArmAssign i (p.1 i) (p.2 i)))]
  · exact Fintype.sum_prod_type _
  · intro u
    let f : Fin 7 → K := fun s =>
      T s (fun l => if h : l.1 ∈ (∅ : Finset (Fin 5 × Bool)) then x₀ ⟨l.1, h⟩
        else u ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, l.2⟩, h⟩⟩)
    change (∏ e : (Finset.univ : Finset (Fin 7)), f e.1) = _
    rw [Finset.prod_coe_sort, prod_fin7_theta5]
    dsimp only [f]
    congr 1
    · congr 1
      · congr 1; funext ⟨⟨i, b⟩, hl⟩
        have hb : b = false := (mem_leftLegs_iff (i, b)).mp (by simpa [theta5Inc_zero] using hl)
        subst hb; rfl
      · congr 1; funext ⟨⟨i, b⟩, hl⟩
        have hb : b = true := (mem_rightLegs_iff (i, b)).mp (by simpa [theta5Inc_one] using hl)
        subst hb; rfl
    · apply Finset.prod_congr rfl; intro i _
      congr 1; funext ⟨⟨j, b⟩, hl⟩
      have hmem : (j, b) = (i, false) ∨ (j, b) = (i, true) := by
        rw [theta5Inc_armSite] at hl; simpa using hl
      rcases hmem with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [mkArmAssign, fullLegEquiv]
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [mkArmAssign, fullLegEquiv]

/-- Evaluate `evalSubTNK theta5Inc T leftHubAllArms rightLegs` in terms of `L_vec`, `armMat`. -/
private lemma evalSubTNK_theta5_leftHubAllArms {K : Type} [Field K]
    {Dom : Fin 5 × Bool → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s))
    (w : ∀ i : Fin 5, Dom (i, true)) :
    evalSubTNK theta5Inc T leftHubAllArms rightLegs (mkRightLegsAssign w) =
      ∑ v : (∀ i : Fin 5, Dom (i, false)),
        T 0 (mkLeftAssign v) * ∏ i : Fin 5, T (armSite i) (mkArmAssign i (v i) (w i)) := by
  unfold evalSubTNK
  rw [Fintype.sum_equiv leftHubIntEquiv _
    (fun v => T 0 (mkLeftAssign v) * ∏ i : Fin 5, T (armSite i) (mkArmAssign i (v i) (w i)))]
  intro u
  let f : Fin 7 → K := fun s =>
    if hs : s ∈ leftHubAllArms then
      T s (fun l => if h : l.1 ∈ rightLegs then mkRightLegsAssign w ⟨l.1, h⟩
        else u ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs, l.2⟩, h⟩⟩)
    else 1
  have hLHS : (∏ e : leftHubAllArms,
      T e.1 (fun l => if h : l.1 ∈ rightLegs then mkRightLegsAssign w ⟨l.1, h⟩
        else u ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
      ∏ s ∈ leftHubAllArms, f s := by
    rw [← Finset.prod_coe_sort leftHubAllArms f]
    apply Finset.prod_congr rfl; intro e _
    simp only [f, e.2, ↓reduceDIte]
  rw [hLHS, prod_leftHubAllArms]
  have h0in : (0 : Fin 7) ∈ leftHubAllArms := by decide
  have hArmIn : ∀ i : Fin 5, armSite i ∈ leftHubAllArms := fun i => by
    simp [leftHubAllArms, armSite_ne_one]
  dsimp only [f]
  simp only [h0in, hArmIn, ↓reduceDIte]
  congr 1
  · congr 1; funext ⟨⟨i, b⟩, hl⟩
    have hb : b = false := (mem_leftLegs_iff (i, b)).mp (by simpa [theta5Inc_zero] using hl)
    subst hb
    simp [mkLeftAssign, leftHubIntEquiv, mem_rightLegs_iff]
  · apply Finset.prod_congr rfl; intro i _
    congr 1; funext ⟨⟨j, b⟩, hl⟩
    have hmem : (j, b) = (i, false) ∨ (j, b) = (i, true) := by
      rw [theta5Inc_armSite] at hl; simpa using hl
    rcases hmem with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [mkArmAssign, leftHubIntEquiv, mem_rightLegs_iff]
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [mkArmAssign, mkRightLegsAssign, mkRightAssign, mem_rightLegs_iff]

/-- Evaluate `evalSubTNK theta5Inc T (rightHubArms S) (rightHubBoundary S)` in terms of `R_vec`,
`armMat`. -/
private lemma evalSubTNK_theta5_rightHubArms {K : Type} [Field K]
    {Dom : Fin 5 × Bool → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s))
    (S : Finset (Fin 5))
    (vS : ∀ i : S, Dom (i.1, false))
    (wR : ∀ i : (Finset.univ \ S : Finset (Fin 5)), Dom (i.1, true)) :
    evalSubTNK theta5Inc T (rightHubArms S) (rightHubBoundary S) (mkRHBAssign S vS wR) =
      ∑ wS : (∀ i : S, Dom (i.1, true)),
        T 1 (mkRightAssign (mergeSub S wS wR)) *
        ∏ i : S, T (armSite i.1) (mkArmAssign i.1 (vS i) (wS i)) := by
  unfold evalSubTNK
  rw [Fintype.sum_equiv (rightHubIntEquiv S) _
    (fun wS => T 1 (mkRightAssign (mergeSub S wS wR)) *
      ∏ i : S, T (armSite i.1) (mkArmAssign i.1 (vS i) (wS i)))]
  intro u
  let f : Fin 7 → K := fun s =>
    if hs : s ∈ rightHubArms S then
      T s (fun l => if h : l.1 ∈ rightHubBoundary S then mkRHBAssign S vS wR ⟨l.1, h⟩
        else u ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs, l.2⟩, h⟩⟩)
    else 1
  have hLHS : (∏ e : rightHubArms S,
      T e.1 (fun l => if h : l.1 ∈ rightHubBoundary S then mkRHBAssign S vS wR ⟨l.1, h⟩
        else u ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
      ∏ s ∈ rightHubArms S, f s := by
    rw [← Finset.prod_coe_sort (rightHubArms S) f]
    apply Finset.prod_congr rfl; intro e _
    simp only [f, e.2, ↓reduceDIte]
  rw [hLHS, prod_rightHubArms, ← Finset.prod_coe_sort S]
  have h1in : (1 : Fin 7) ∈ rightHubArms S := (mem_rightHubArms_iff S 1).mpr (Or.inl rfl)
  have hArmIn : ∀ i : S, armSite i.1 ∈ rightHubArms S := fun i =>
    (mem_rightHubArms_iff S _).mpr (Or.inr ⟨i.1, i.2, rfl⟩)
  dsimp only [f]
  simp only [h1in, hArmIn, ↓reduceDIte]
  congr 1
  · congr 1; funext ⟨⟨i, b⟩, hl⟩
    have hb : b = true := (mem_rightLegs_iff (i, b)).mp (by simpa [theta5Inc_one] using hl)
    subst hb
    by_cases hiS : i ∈ S
    · have hNotB : (i, true) ∉ rightHubBoundary S := by
        rw [mem_rightHubBoundary_iff]; simp [hiS]
      simp [hNotB, mkRightAssign, mergeSub, hiS, rightHubIntEquiv]
    · have hInB : (i, true) ∈ rightHubBoundary S := by
        rw [mem_rightHubBoundary_iff]; simp [hiS]
      simp [hInB, mkRightAssign, mergeSub, hiS, mkRHBAssign]
  · apply Finset.prod_congr rfl; intro ⟨i, hiS⟩ _
    congr 1; funext ⟨⟨j, b⟩, hl⟩
    have hmem : (j, b) = (i, false) ∨ (j, b) = (i, true) := by
      rw [theta5Inc_armSite] at hl; simpa using hl
    rcases hmem with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      have hInB : (j, false) ∈ rightHubBoundary S := by
        rw [mem_rightHubBoundary_iff]; simp [hiS]
      simp [hInB, mkArmAssign, mkRHBAssign]
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      have hNotB : (j, true) ∉ rightHubBoundary S := by
        rw [mem_rightHubBoundary_iff]; simp [hiS]
      simp [hNotB, mkArmAssign, rightHubIntEquiv]

/-- **HEADLINE THEOREM 2B (`plainTheta5_disjointUnion_entailsK` — Disjoint-Union Theorem on Plain
5-Arm `Θ(2,2,2,2,2)` over EVERY Field of EVERY Characteristic!):**
For EVERY field `K` (arbitrary characteristic!) and EVERY family `ℱ : Finset (Finset (Fin 5))`,
if `ℱ` contains ANY disjoint-union triple `(A, B, A ∪ B)` (`Disjoint A B`, `A ∈ ℱ`, `B ∈ ℱ`,
`A ∪ B ∈ ℱ`), then `HyperTNEntailsK K theta5Inc (plainTheta5Prem ℱ)` holds unconditionally in all
finite dimensions for completely arbitrary rectangular singular arm tensors! -/
theorem plainTheta5_disjointUnion_entailsK (K : Type) [Field K]
    (ℱ : Finset (Finset (Fin 5))) (A B : Finset (Fin 5))
    (hDisj : Disjoint A B) (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hAB : A ∪ B ∈ ℱ) :
    HyperTNEntailsK K theta5Inc (plainTheta5Prem ℱ) := by
  intro Dom _ _ T₁ T₂ hPrem
  let VA := ∀ i : A, Dom (i.1, false)
  let WA := ∀ i : A, Dom (i.1, true)
  let VB := ∀ i : B, Dom (i.1, false)
  let WB := ∀ i : B, Dom (i.1, true)
  let VE := ∀ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)), Dom (i.1, false)
  let WE := ∀ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)), Dom (i.1, true)
  let armMat : (∀ s : Fin 7, HNTensorK K Dom (theta5Inc s)) →
      ∀ i : Fin 5, Dom (i, true) → Dom (i, false) → K :=
    fun T i w v => T (armSite i) (mkArmAssign i v w)
  let P : (∀ s : Fin 7, HNTensorK K Dom (theta5Inc s)) → Matrix WA VA K :=
    fun T wA vA => ∏ i : A, armMat T i.1 (wA i) (vA i)
  let Q : (∀ s : Fin 7, HNTensorK K Dom (theta5Inc s)) → Matrix WB VB K :=
    fun T wB vB => ∏ i : B, armMat T i.1 (wB i) (vB i)
  let Em : (∀ s : Fin 7, HNTensorK K Dom (theta5Inc s)) → Matrix WE VE K :=
    fun T wE vE => ∏ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)), armMat T i.1 (wE i) (vE i)
  let Ltilde : (∀ s : Fin 7, HNTensorK K Dom (theta5Inc s)) → VA × VB × WE → K :=
    fun T p =>
      ∑ vE : VE, Em T p.2.2 vE * T 0 (mkLeftAssign ((split3Pi hDisj).symm (p.1, p.2.1, vE)))
  let R3 : (∀ s : Fin 7, HNTensorK K Dom (theta5Inc s)) → WA × WB × WE → K :=
    fun T p => T 1 (mkRightAssign ((split3Pi hDisj).symm (p.1, p.2.1, p.2.2)))
  -- Helper: relate leftProd to evalSubTNK on leftHubAllArms
  have hLeftEq : ∀ (T : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s)) (wA : WA) (wB : WB) (wE : WE),
      leftProd (P T) (Q T) (Ltilde T) (wA, wB, wE) =
        evalSubTNK theta5Inc T leftHubAllArms rightLegs
          (mkRightLegsAssign ((split3Pi (X := fun i => Dom (i, true)) hDisj).symm (wA, wB, wE))) := by
    intro T wA wB wE
    rw [evalSubTNK_theta5_leftHubAllArms]
    let w := (split3Pi (X := fun i => Dom (i, true)) hDisj).symm (wA, wB, wE)
    rw [Fintype.sum_equiv (split3Pi hDisj) _
      (fun p => T 0 (mkLeftAssign ((split3Pi hDisj).symm p)) *
        ∏ i : Fin 5, armMat T i (w i) (((split3Pi hDisj).symm p) i))]
    · rw [Fintype.sum_prod_type]
      unfold leftProd Ltilde
      apply Finset.sum_congr rfl; intro vA _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro vB _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro vE _
      let v := (split3Pi (X := fun j => Dom (j, false)) hDisj).symm (vA, vB, vE)
      have hP5 := prod_fin5_split3 hDisj (fun i => armMat T i (w i) (v i))
      have hwA : ∀ i : A, w i.1 = wA i := fun i => by simp [w, split3Pi, i.2]
      have hwB : ∀ i : B, w i.1 = wB i := fun i => by
        have hNA : i.1 ∉ A := Finset.disjoint_right.mp hDisj i.2
        simp [w, split3Pi, hNA, i.2]
      have hwE : ∀ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)), w i.1 = wE i := fun i => by
        have hNAB : i.1 ∉ A ∪ B := (Finset.mem_sdiff.mp i.2).2
        have hNA : i.1 ∉ A := fun h => hNAB (Finset.mem_union_left B h)
        have hNB : i.1 ∉ B := fun h => hNAB (Finset.mem_union_right A h)
        simp [w, split3Pi, hNA, hNB]
      have hvA : ∀ i : A, v i.1 = vA i := fun i => by
        simp [v, split3Pi, i.2]
      have hvB : ∀ i : B, v i.1 = vB i := fun i => by
        have hNA : i.1 ∉ A := Finset.disjoint_right.mp hDisj i.2
        simp [v, split3Pi, hNA, i.2]
      have hvE : ∀ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)), v i.1 = vE i := fun i => by
        have hNAB : i.1 ∉ A ∪ B := (Finset.mem_sdiff.mp i.2).2
        have hNA : i.1 ∉ A := fun h => hNAB (Finset.mem_union_left B h)
        have hNB : i.1 ∉ B := fun h => hNAB (Finset.mem_union_right A h)
        simp [v, split3Pi, hNA, hNB]
      have hPA : (∏ i : A, armMat T i.1 (w i.1) (v i.1)) = P T wA vA :=
        Finset.prod_congr rfl (fun i _ => by rw [hwA i, hvA i])
      have hQB : (∏ i : B, armMat T i.1 (w i.1) (v i.1)) = Q T wB vB :=
        Finset.prod_congr rfl (fun i _ => by rw [hwB i, hvB i])
      have hEE : (∏ i : (Finset.univ \ (A ∪ B) : Finset (Fin 5)),
          armMat T i.1 (w i.1) (v i.1)) = Em T wE vE :=
        Finset.prod_congr rfl (fun i _ => by rw [hwE i, hvE i])
      change P T wA vA * Q T wB vB * (Em T wE vE * T 0 (mkLeftAssign v)) =
        T 0 (mkLeftAssign v) * ∏ i : Fin 5, armMat T i (w i) (v i)
      rw [hP5, hPA, hQB, hEE]
      ring
    · intro v; simp only [Equiv.symm_apply_apply]; rfl
  -- Helper: relate fullContract3 to evalFullTNK
  have hFullEq : ∀ (T : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s)) (x₀ : LegAssign Dom ∅),
      fullContract3 (P T) (Q T) (Ltilde T) (R3 T) = evalFullTNK theta5Inc T ∅ x₀ := by
    intro T x₀
    rw [evalFullTNK_theta5_eq]
    rw [Finset.sum_comm]
    rw [Fintype.sum_equiv (split3Pi hDisj) _
      (fun p => ∑ v : (∀ i : Fin 5, Dom (i, false)),
        T 0 (mkLeftAssign v) * T 1 (mkRightAssign ((split3Pi hDisj).symm p)) *
          ∏ i : Fin 5, armMat T i (((split3Pi hDisj).symm p) i) (v i))]
    · rw [Fintype.sum_prod_type]
      unfold fullContract3
      apply Finset.sum_congr rfl; intro wA _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro wB _
      apply Finset.sum_congr rfl; intro wE _
      rw [hLeftEq T wA wB wE, evalSubTNK_theta5_leftHubAllArms, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      dsimp only [R3, armMat]
      ring
    · intro w
      apply Finset.sum_congr rfl; intro v _
      simp only [Equiv.symm_apply_apply]; rfl
  -- Premise K: leftProd P₁ Q₁ Ltilde₁ = leftProd P₂ Q₂ Ltilde₂
  have hK : leftProd (P T₁) (Q T₁) (Ltilde T₁) = leftProd (P T₂) (Q T₂) (Ltilde T₂) := by
    have hPremK := evalSubTNK_eq_of_boundary_eq theta5_boundary_leftHubAllArms
      (hPrem (leftHubAllArms, boundaryLegs theta5Inc leftHubAllArms) (Finset.mem_insert_self _ _))
    funext ⟨wA, wB, wE⟩
    rw [hLeftEq T₁, hLeftEq T₂, hPremK]
  -- Premise X_A: rightActA P₁ R₁ = rightActA P₂ R₂
  have hXA : rightActA (P T₁) (R3 T₁) = rightActA (P T₂) (R3 T₂) := by
    have hPremA := evalSubTNK_eq_of_boundary_eq (theta5_boundary_rightHubArms A)
      (hPrem (rightHubArms A, boundaryLegs theta5Inc (rightHubArms A))
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨A, hA, rfl⟩)))
    funext ⟨vA, wB, wE⟩
    let wR : ∀ i : (Finset.univ \ A : Finset (Fin 5)), Dom (i.1, true) := fun i =>
      if hB' : i.1 ∈ B then wB ⟨i.1, hB'⟩
      else wE ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        have hNA : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
        simp [hNA, hB']⟩⟩
    have hEqA : ∀ T, rightActA (P T) (R3 T) (vA, wB, wE) =
        evalSubTNK theta5Inc T (rightHubArms A) (rightHubBoundary A) (mkRHBAssign A vA wR) := by
      intro T
      rw [evalSubTNK_theta5_rightHubArms]
      unfold rightActA R3 P armMat
      apply Finset.sum_congr rfl; intro wA _
      have hFun : (split3Pi (X := fun i => Dom (i, true)) hDisj).symm (wA, wB, wE) =
          mergeSub (I := fun i => Dom (i, true)) A wA wR := by
        funext i
        by_cases hiA : i ∈ A
        · simp [split3Pi, mergeSub, hiA]
        · by_cases hiB : i ∈ B
          · simp [split3Pi, mergeSub, hiA, hiB, wR]
          · simp [split3Pi, mergeSub, hiA, hiB, wR]
      rw [hFun]
    rw [hEqA T₁, hEqA T₂, hPremA]
  -- Premise X_B: rightActB Q₁ R₁ = rightActB Q₂ R₂
  have hXB : rightActB (Q T₁) (R3 T₁) = rightActB (Q T₂) (R3 T₂) := by
    have hPremB := evalSubTNK_eq_of_boundary_eq (theta5_boundary_rightHubArms B)
      (hPrem (rightHubArms B, boundaryLegs theta5Inc (rightHubArms B))
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨B, hB, rfl⟩)))
    funext ⟨wA, vB, wE⟩
    let wR : ∀ i : (Finset.univ \ B : Finset (Fin 5)), Dom (i.1, true) := fun i =>
      if hA' : i.1 ∈ A then wA ⟨i.1, hA'⟩
      else wE ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        have hNB : i.1 ∉ B := (Finset.mem_sdiff.mp i.2).2
        simp [hA', hNB]⟩⟩
    have hEqB : ∀ T, rightActB (Q T) (R3 T) (wA, vB, wE) =
        evalSubTNK theta5Inc T (rightHubArms B) (rightHubBoundary B) (mkRHBAssign B vB wR) := by
      intro T
      rw [evalSubTNK_theta5_rightHubArms]
      unfold rightActB R3 Q armMat
      apply Finset.sum_congr rfl; intro wB _
      have hFun : (split3Pi (X := fun i => Dom (i, true)) hDisj).symm (wA, wB, wE) =
          mergeSub (I := fun i => Dom (i, true)) B wB wR := by
        funext i
        by_cases hiB : i ∈ B
        · have hNA : i ∉ A := Finset.disjoint_right.mp hDisj hiB
          simp [split3Pi, mergeSub, hiB, hNA]
        · by_cases hiA : i ∈ A
          · simp [split3Pi, mergeSub, hiB, hiA, wR]
          · simp [split3Pi, mergeSub, hiB, hiA, wR]
      rw [hFun]
    rw [hEqB T₁, hEqB T₂, hPremB]
  -- Premise X_{A ∪ B}: rightActAB P₁ Q₁ R₁ = rightActAB P₂ Q₂ R₂
  have hXAB : rightActAB (P T₁) (Q T₁) (R3 T₁) = rightActAB (P T₂) (Q T₂) (R3 T₂) := by
    have hPremAB := evalSubTNK_eq_of_boundary_eq (theta5_boundary_rightHubArms (A ∪ B))
      (hPrem (rightHubArms (A ∪ B), boundaryLegs theta5Inc (rightHubArms (A ∪ B)))
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨A ∪ B, hAB, rfl⟩)))
    funext ⟨vA, vB, wE⟩
    let splitAB : ∀ (X : Fin 5 → Type), (∀ i : (A ∪ B : Finset (Fin 5)), X i.1) ≃
        ((∀ i : A, X i.1) × (∀ i : B, X i.1)) := fun X =>
      { toFun := fun f =>
          (fun i => f ⟨i.1, Finset.mem_union_left B i.2⟩,
           fun i => f ⟨i.1, Finset.mem_union_right A i.2⟩)
        invFun := fun p i =>
          if hA' : i.1 ∈ A then p.1 ⟨i.1, hA'⟩
          else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hA'⟩
        left_inv := fun f => by
          funext i; by_cases hA' : i.1 ∈ A <;> simp [hA']
        right_inv := fun ⟨pA, pB⟩ => by
          refine Prod.ext ?_ ?_
          · funext i; simp [i.2]
          · funext i
            have hNA : i.1 ∉ A := Finset.disjoint_right.mp hDisj i.2
            simp [hNA] }
    let vAB : ∀ i : (A ∪ B : Finset (Fin 5)), Dom (i.1, false) :=
      (splitAB (fun i => Dom (i, false))).symm (vA, vB)
    have hEqAB : ∀ T, rightActAB (P T) (Q T) (R3 T) (vA, vB, wE) =
        evalSubTNK theta5Inc T (rightHubArms (A ∪ B)) (rightHubBoundary (A ∪ B))
          (mkRHBAssign (A ∪ B) vAB wE) := by
      intro T
      rw [evalSubTNK_theta5_rightHubArms]
      rw [Fintype.sum_equiv (splitAB (fun i => Dom (i, true))) _
        (fun p => T 1 (mkRightAssign (mergeSub (A ∪ B)
          ((splitAB (fun i => Dom (i, true))).symm p) wE)) *
          (P T p.1 vA * Q T p.2 vB))]
      · rw [Fintype.sum_prod_type]
        unfold rightActAB R3
        apply Finset.sum_congr rfl; intro wA _
        apply Finset.sum_congr rfl; intro wB _
        have hFun : (split3Pi (X := fun i => Dom (i, true)) hDisj).symm (wA, wB, wE) =
            mergeSub (I := fun i => Dom (i, true)) (A ∪ B)
              ((splitAB (fun i => Dom (i, true))).symm (wA, wB)) wE := by
          funext i
          by_cases hiA : i ∈ A
          · have hiAB : i ∈ A ∪ B := Finset.mem_union_left B hiA
            simp [split3Pi, mergeSub, hiA, hiAB, splitAB]
          · by_cases hiB : i ∈ B
            · have hiAB : i ∈ A ∪ B := Finset.mem_union_right A hiB
              simp [split3Pi, mergeSub, hiA, hiB, hiAB, splitAB]
            · have hNAB : i ∉ A ∪ B := by simp [hiA, hiB]
              simp [split3Pi, mergeSub, hiA, hiB, hNAB]
        rw [hFun, mul_assoc]
      · intro wAB
        simp only [Equiv.symm_apply_apply]
        congr 1
        unfold P Q armMat
        have hSplitProd :
            (∏ i : (A ∪ B : Finset (Fin 5)), T (armSite i.1) (mkArmAssign i.1 (vAB i) (wAB i))) =
            (∏ i : A, T (armSite i.1) (mkArmAssign i.1 (vA i) (wAB ⟨i.1, Finset.mem_union_left B i.2⟩))) *
            (∏ i : B, T (armSite i.1) (mkArmAssign i.1 (vB i) (wAB ⟨i.1, Finset.mem_union_right A i.2⟩))) := by
          let g : Fin 5 → K := fun i =>
            if h : i ∈ A ∪ B then T (armSite i) (mkArmAssign i (vAB ⟨i, h⟩) (wAB ⟨i, h⟩)) else 1
          have hL : (∏ i : (A ∪ B : Finset (Fin 5)),
              T (armSite i.1) (mkArmAssign i.1 (vAB i) (wAB i))) = ∏ i ∈ A ∪ B, g i := by
            rw [← Finset.prod_coe_sort (A ∪ B) g]
            apply Finset.prod_congr rfl; intro i _
            simp only [g, i.2, ↓reduceDIte]
          rw [hL, Finset.prod_union hDisj, ← Finset.prod_coe_sort A, ← Finset.prod_coe_sort B]
          congr 1
          · apply Finset.prod_congr rfl; intro i _
            simp [g, vAB, splitAB, i.2]
          · apply Finset.prod_congr rfl; intro i _
            have hNA : i.1 ∉ A := Finset.disjoint_right.mp hDisj i.2
            simp [g, vAB, splitAB, hNA]
        exact hSplitProd
    rw [hEqAB T₁, hEqAB T₂, hPremAB]
  -- Conclude via disjointUnion_field_allDim!
  funext x₀
  rw [← hFullEq T₁ x₀, ← hFullEq T₂ x₀]
  exact disjointUnion_field_allDim K (P T₁) (P T₂) (Q T₁) (Q T₂)
    (Ltilde T₁) (Ltilde T₂) (R3 T₁) (R3 T₂) hK hXA hXB hXAB

/-- Corollary over `ℝ` (`HyperTNEntails`). -/
theorem plainTheta5_disjointUnion_entails_real
    (ℱ : Finset (Finset (Fin 5))) (A B : Finset (Fin 5))
    (hDisj : Disjoint A B) (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hAB : A ∪ B ∈ ℱ) :
    HyperTNEntails theta5Inc (plainTheta5Prem ℱ) :=
  (hyperTNEntailsK_real_iff).mp (plainTheta5_disjointUnion_entailsK ℝ ℱ A B hDisj hA hB hAB)

/-- Corollary over every commutative von Neumann regular ring `R` (`HyperTNEntailsR`). -/
theorem plainTheta5_disjointUnion_entails_vnr (R : Type) [CommRing R] (hVNR : IsVonNeumannRegular R)
    (ℱ : Finset (Finset (Fin 5))) (A B : Finset (Fin 5))
    (hDisj : Disjoint A B) (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hAB : A ∪ B ∈ ℱ) :
    HyperTNEntailsR R theta5Inc (plainTheta5Prem ℱ) :=
  vnr_hyperTNEntails_of_forall_field hVNR
    (fun K _ => plainTheta5_disjointUnion_entailsK K ℱ A B hDisj hA hB hAB)

/-! #### Explicit Disjoint-Union Triples & Unconditional Setting-2 Closure of All 3 Residual `k = 5` Diamonds -/

lemma k5_99aacc86_disjointUnion_triple :
    Disjoint ({0} : Finset (Fin 5)) {1, 3} ∧
    ({0} : Finset (Fin 5)) ∈ F5_99aacc86 ∧
    ({1, 3} : Finset (Fin 5)) ∈ F5_99aacc86 ∧
    ({0} ∪ {1, 3} : Finset (Fin 5)) ∈ F5_99aacc86 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;>
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩

lemma k5_a89ae8c6_disjointUnion_triple :
    Disjoint ({0} : Finset (Fin 5)) {1, 2} ∧
    ({0} : Finset (Fin 5)) ∈ F5_a89ae8c6 ∧
    ({1, 2} : Finset (Fin 5)) ∈ F5_a89ae8c6 ∧
    ({0} ∪ {1, 2} : Finset (Fin 5)) ∈ F5_a89ae8c6 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;>
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩

lemma k5_e9acca86_disjointUnion_triple :
    Disjoint ({1} : Finset (Fin 5)) {0, 3} ∧
    ({1} : Finset (Fin 5)) ∈ F5_e9acca86 ∧
    ({0, 3} : Finset (Fin 5)) ∈ F5_e9acca86 ∧
    ({1} ∪ {0, 3} : Finset (Fin 5)) ∈ F5_e9acca86 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;>
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩

/-- Setting 2 all-dimension closure of `0x99aacc86` over every field `K` of every characteristic. -/
theorem k5_99aacc86_plainTheta5_entailsK (K : Type) [Field K] :
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_99aacc86) := by
  rcases k5_99aacc86_disjointUnion_triple with ⟨hD, hA, hB, hAB⟩
  exact plainTheta5_disjointUnion_entailsK K F5_99aacc86 {0} {1, 3} hD hA hB hAB

/-- Setting 2 all-dimension closure of `0xa89ae8c6` over every field `K` of every characteristic. -/
theorem k5_a89ae8c6_plainTheta5_entailsK (K : Type) [Field K] :
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_a89ae8c6) := by
  rcases k5_a89ae8c6_disjointUnion_triple with ⟨hD, hA, hB, hAB⟩
  exact plainTheta5_disjointUnion_entailsK K F5_a89ae8c6 {0} {1, 2} hD hA hB hAB

/-- Setting 2 all-dimension closure of `0xe9acca86` over every field `K` of every characteristic. -/
theorem k5_e9acca86_plainTheta5_entailsK (K : Type) [Field K] :
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_e9acca86) := by
  rcases k5_e9acca86_disjointUnion_triple with ⟨hD, hA, hB, hAB⟩
  exact plainTheta5_disjointUnion_entailsK K F5_e9acca86 {1} {0, 3} hD hA hB hAB

/-- **HEADLINE THEOREM 2C (`k5_all_three_residual_plainTheta5_entailsK`):**
In Setting 2 (plain 5-arm `Θ(2,2,2,2,2)` with arbitrary rectangular singular arms), ALL THREE
residual `k = 5` diamond classes `0x99aacc86`, `0xa89ae8c6`, and `0xe9acca86` entail `Z₀ = Z₁`
unconditionally in ALL finite dimensions over EVERY field `K` of EVERY characteristic! -/
theorem k5_all_three_residual_plainTheta5_entailsK (K : Type) [Field K] :
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_99aacc86) ∧
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_a89ae8c6) ∧
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_e9acca86) :=
  ⟨k5_99aacc86_plainTheta5_entailsK K,
   k5_a89ae8c6_plainTheta5_entailsK K,
   k5_e9acca86_plainTheta5_entailsK K⟩

/-- Explicit algebraically-closed-field instantiation (`[Field K] [IsAlgClosed K]`, every
characteristic) matching `19b-k5-diamonds.md` Corollary 2.2. -/
theorem k5_all_three_residual_plainTheta5_entails_algClosed (K : Type) [Field K] [IsAlgClosed K] :
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_99aacc86) ∧
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_a89ae8c6) ∧
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_e9acca86) :=
  k5_all_three_residual_plainTheta5_entailsK K

/-- Setting 2 closure of all three residual `k = 5` classes over `ℝ` (`HyperTNEntails`). -/
theorem k5_all_three_residual_plainTheta5_entails_real :
    HyperTNEntails theta5Inc (plainTheta5Prem F5_99aacc86) ∧
    HyperTNEntails theta5Inc (plainTheta5Prem F5_a89ae8c6) ∧
    HyperTNEntails theta5Inc (plainTheta5Prem F5_e9acca86) := by
  simpa only [← hyperTNEntailsK_real_iff] using k5_all_three_residual_plainTheta5_entailsK ℝ

/-! #### Setting 2 Sharpness / Boundary Witnesses (Necessity of All 3 Triple Premises) -/

/-- Helper for 1-dimensional (`Dom := fun _ => PUnit`) evaluations on `theta5Inc`. -/
private lemma evalSubTNK_dim1 {K E L : Type} [Field K] [DecidableEq L]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K (fun _ : L => PUnit) (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign (fun _ : L => PUnit) O) :
    evalSubTNK inc T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := by
  unfold evalSubTNK
  rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
  · have hEq : ∀ e : A,
        T e.1 (fun l => if h : l.1 ∈ O then x ⟨l.1, h⟩ else PUnit.unit) =
          T e.1 (fun _ => PUnit.unit) :=
      fun e => congrArg (T e.1) (funext (fun _ => rfl))
    simp_rw [hEq]
    exact Finset.prod_coe_sort A (fun e => T e (fun _ => PUnit.unit))
  · intro w _ hne; exfalso; apply hne; funext l; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Setting 2 Sharpness Witness 1 (`plainTheta5_missing_union_not_entailsK`):**
Dropping `X_{A ∪ B}` (retaining only `{K, X_{0}, X_{1}}`) FAILS entailment already in dimension `1`
over every field `K` with `(2 : K) ≠ 0`: set `M₀, M₁` to `(1, -1)`, `R` to `(1, -1)`, and all
other factors to `1`. -/
theorem plainTheta5_missing_union_not_entailsK (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ HyperTNEntailsK K theta5Inc (plainTheta5Prem ({{0}, {1}} : Finset (Finset (Fin 5)))) := by
  intro hEnt
  let Dom : Fin 5 × Bool → Type := fun _ => PUnit
  let T₁ : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s) := fun _ _ => 1
  let T₂ : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s) := fun s _ =>
    if s = 1 ∨ s = armSite 0 ∨ s = armSite 1 then (-1 : K) else 1
  have hPrem : ∀ p ∈ plainTheta5Prem ({{0}, {1}} : Finset (Finset (Fin 5))),
      evalSubTNK theta5Inc T₁ p.1 p.2 = evalSubTNK theta5Inc T₂ p.1 p.2 := by
    intro p hp
    funext x
    rw [evalSubTNK_dim1, evalSubTNK_dim1]
    simp only [plainTheta5Prem, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton] at hp
    rcases hp with rfl | ⟨S, hS, rfl⟩
    · have h1 : (∏ e ∈ leftHubAllArms, T₁ e (fun _ => PUnit.unit)) = 1 := by simp [T₁]
      have h2' : (∏ e ∈ leftHubAllArms, T₂ e (fun _ => PUnit.unit)) = 1 := by
        rw [prod_leftHubAllArms, Fin.prod_univ_five]
        simp [T₂, armSite]
      rw [h1, h2']
    · rcases hS with rfl | rfl
      · have h1 : (∏ e ∈ rightHubArms {0}, T₁ e (fun _ => PUnit.unit)) = 1 := by simp [T₁]
        have h2' : (∏ e ∈ rightHubArms {0}, T₂ e (fun _ => PUnit.unit)) = 1 := by
          rw [prod_rightHubArms]
          simp [T₂, armSite]
        rw [h1, h2']
      · have h1 : (∏ e ∈ rightHubArms {1}, T₁ e (fun _ => PUnit.unit)) = 1 := by simp [T₁]
        have h2' : (∏ e ∈ rightHubArms {1}, T₂ e (fun _ => PUnit.unit)) = 1 := by
          rw [prod_rightHubArms]
          simp [T₂, armSite]
        rw [h1, h2']
  have hEq := congrFun (hEnt Dom T₁ T₂ hPrem) (fun l => PUnit.unit)
  unfold evalFullTNK at hEq
  rw [evalSubTNK_dim1, evalSubTNK_dim1] at hEq
  have hL : (∏ e ∈ (Finset.univ : Finset (Fin 7)), T₁ e (fun _ => PUnit.unit)) = 1 := by simp [T₁]
  have hR : (∏ e ∈ (Finset.univ : Finset (Fin 7)), T₂ e (fun _ => PUnit.unit)) = -1 := by
    change (∏ s : Fin 7, T₂ s (fun _ => PUnit.unit)) = -1
    rw [prod_fin7_theta5, Fin.prod_univ_five]
    simp [T₂, armSite]
  rw [hL, hR] at hEq
  have : (2 : K) = 0 := by
    calc (2 : K) = (1 : K) - (-1 : K) := by ring
    _ = 0 := sub_eq_zero.mpr hEq
  exact h2 this

/-- **Setting 2 Sharpness Witness 2 (`plainTheta5_missing_B_not_entailsK`):**
Dropping `X_B` (retaining only `{K, X_{0}, X_{0,1}}`) ALSO fails entailment already in dimension `1`
over every field `K` with `(2 : K) ≠ 0`: set `L, R, M₀` to `(1, -1)` and all other factors to `1`. -/
theorem plainTheta5_missing_B_not_entailsK (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ HyperTNEntailsK K theta5Inc (plainTheta5Prem ({{0}, {0, 1}} : Finset (Finset (Fin 5)))) := by
  intro hEnt
  let Dom : Fin 5 × Bool → Type := fun _ => PUnit
  let T₁ : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s) := fun _ _ => 1
  let T₂ : ∀ s : Fin 7, HNTensorK K Dom (theta5Inc s) := fun s _ =>
    if s = 0 ∨ s = 1 ∨ s = armSite 0 then (-1 : K) else 1
  have hPrem : ∀ p ∈ plainTheta5Prem ({{0}, {0, 1}} : Finset (Finset (Fin 5))),
      evalSubTNK theta5Inc T₁ p.1 p.2 = evalSubTNK theta5Inc T₂ p.1 p.2 := by
    intro p hp
    funext x
    rw [evalSubTNK_dim1, evalSubTNK_dim1]
    simp only [plainTheta5Prem, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton] at hp
    rcases hp with rfl | ⟨S, hS, rfl⟩
    · have h1 : (∏ e ∈ leftHubAllArms, T₁ e (fun _ => PUnit.unit)) = 1 := by simp [T₁]
      have h2' : (∏ e ∈ leftHubAllArms, T₂ e (fun _ => PUnit.unit)) = 1 := by
        rw [prod_leftHubAllArms, Fin.prod_univ_five]
        simp [T₂, armSite]
      rw [h1, h2']
    · rcases hS with rfl | rfl
      · have h1 : (∏ e ∈ rightHubArms {0}, T₁ e (fun _ => PUnit.unit)) = 1 := by simp [T₁]
        have h2' : (∏ e ∈ rightHubArms {0}, T₂ e (fun _ => PUnit.unit)) = 1 := by
          rw [prod_rightHubArms]
          simp [T₂, armSite]
        rw [h1, h2']
      · have h1 : (∏ e ∈ rightHubArms {0, 1}, T₁ e (fun _ => PUnit.unit)) = 1 := by simp [T₁]
        have h2' : (∏ e ∈ rightHubArms {0, 1}, T₂ e (fun _ => PUnit.unit)) = 1 := by
          rw [prod_rightHubArms, Finset.prod_pair (by decide : (0 : Fin 5) ≠ 1)]
          simp [T₂, armSite]
        rw [h1, h2']
  have hEq := congrFun (hEnt Dom T₁ T₂ hPrem) (fun l => PUnit.unit)
  unfold evalFullTNK at hEq
  rw [evalSubTNK_dim1, evalSubTNK_dim1] at hEq
  have hL : (∏ e ∈ (Finset.univ : Finset (Fin 7)), T₁ e (fun _ => PUnit.unit)) = 1 := by simp [T₁]
  have hR : (∏ e ∈ (Finset.univ : Finset (Fin 7)), T₂ e (fun _ => PUnit.unit)) = -1 := by
    change (∏ s : Fin 7, T₂ s (fun _ => PUnit.unit)) = -1
    rw [prod_fin7_theta5, Fin.prod_univ_five]
    simp [T₂, armSite]
  rw [hL, hR] at hEq
  have : (2 : K) = 0 := by
    calc (2 : K) = (1 : K) - (-1 : K) := by ring
    _ = 0 := sub_eq_zero.mpr hEq
  exact h2 this

end PlainTheta5Closure

/-! ==========================================================================
## Part 3 — Setting 3: Universal Marginal-Span Inclusion Law (`CopySpiderCore`
& `SplitBoxTwin`) + Exact `zcyc:3` & Bridge Boundary Verification
========================================================================== -/

section MarginalSpanInclusion

/-- Copy-spider shared-core tensor `K(b) = ∑ a, p a * ∏ i, B i a (b i)` over any commutative
ring `R`. -/
def copySpiderCore {R : Type} [CommRing R] {k : ℕ} {A : Type} [Fintype A]
    {I : Fin k → Type} (p : A → R) (B : ∀ i : Fin k, A → I i → R)
    (b : ∀ i : Fin k, I i) : R :=
  ∑ a : A, p a * ∏ i : Fin k, B i a (b i)

/-- Branch-box tensor product vector `B^S(a)(b_S) = ∏ i : S, B i.1 a (b_S i)`. -/
def copySpiderBranchVec {R : Type} [CommRing R] {k : ℕ} {A : Type}
    {I : Fin k → Type} (B : ∀ i : Fin k, A → I i → R) (S : Finset (Fin k))
    (a : A) : (∀ i : S, I i.1) → R :=
  fun bS => ∏ i : S, B i.1 a (bS i)

/-- Submodule `span(B^S)` spanned by the `S`-wire branch-box tensor vectors. -/
def copySpiderBranchSpan {R : Type} [CommRing R] {k : ℕ} {A : Type}
    {I : Fin k → Type} (B : ∀ i : Fin k, A → I i → R) (S : Finset (Fin k)) :
    Submodule R ((∀ i : S, I i.1) → R) :=
  Submodule.span R (Set.range (copySpiderBranchVec B S))

/-- Complementary slice `b_S ↦ K(mergeSub S b_S bR)` of a `k`-wire core tensor `K`. -/
def copySpiderCoreSlice {R : Type} [CommRing R] {k : ℕ} {I : Fin k → Type}
    (K : (∀ i : Fin k, I i) → R) (S : Finset (Fin k))
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i.1) : (∀ i : S, I i.1) → R :=
  fun bS => K (mergeSub (I := I) S bS bR)

/-- `φ`-contracted `S`-marginal of `K` along complementary wires `S^c`. -/
def copySpiderMarginal {R : Type} [CommRing R] {k : ℕ} {I : Fin k → Type} [∀ i, Fintype (I i)]
    (K : (∀ i : Fin k, I i) → R) (S : Finset (Fin k))
    (φ : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i.1) → R) :
    (∀ i : S, I i.1) → R :=
  fun bS => ∑ bR : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i.1),
    φ bR * K (mergeSub (I := I) S bS bR)

/-- Linear map `φ ↦ copySpiderMarginal K S φ` from complementary-wire functionals to `S`-tensors. -/
def copySpiderMarginalLin {R : Type} [CommRing R] {k : ℕ} {I : Fin k → Type} [∀ i, Fintype (I i)]
    (K : (∀ i : Fin k, I i) → R) (S : Finset (Fin k)) :
    ((∀ i : (Finset.univ \ S : Finset (Fin k)), I i.1) → R) →ₗ[R]
      ((∀ i : S, I i.1) → R) where
  toFun := copySpiderMarginal K S
  map_add' φ₁ φ₂ := by
    funext bS; simp [copySpiderMarginal, add_mul, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext bS; simp [copySpiderMarginal, mul_assoc, Finset.mul_sum]

/-- The `S`-marginal operator space `ℳ_S(K)` = range of complementary contractions of `K`. -/
def copySpiderMarginalSpace {R : Type} [CommRing R] {k : ℕ} {I : Fin k → Type} [∀ i, Fintype (I i)]
    (K : (∀ i : Fin k, I i) → R) (S : Finset (Fin k)) :
    Submodule R ((∀ i : S, I i.1) → R) :=
  LinearMap.range (copySpiderMarginalLin K S)

/-- Splitting the product `∏ i : Fin k, B i a (mergeSub S bS bR i)` across `S` and `univ \ S`. -/
private lemma prod_mergeSub_split {R : Type} [CommRing R] {k : ℕ} {I : Fin k → Type}
    (f : ∀ i : Fin k, I i → R) (S : Finset (Fin k))
    (bS : ∀ i : S, I i.1) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i.1) :
    (∏ i : Fin k, f i (mergeSub (I := I) S bS bR i)) =
      (∏ i : S, f i.1 (bS i)) *
      (∏ i : (Finset.univ \ S : Finset (Fin k)), f i.1 (bR i)) := by
  have hU : (Finset.univ : Finset (Fin k)) = S ∪ (Finset.univ \ S) := by
    ext i; by_cases h : i ∈ S <;> simp
  calc
    (∏ i : Fin k, f i (mergeSub (I := I) S bS bR i))
        = ∏ i ∈ S ∪ (Finset.univ \ S), f i (mergeSub (I := I) S bS bR i) := by
          rw [← hU]
    _ = (∏ i ∈ S, f i (mergeSub (I := I) S bS bR i)) *
        (∏ i ∈ Finset.univ \ S, f i (mergeSub (I := I) S bS bR i)) :=
          Finset.prod_union Finset.disjoint_sdiff
    _ = (∏ i : S, f i.1 (bS i)) *
        (∏ i : (Finset.univ \ S : Finset (Fin k)), f i.1 (bR i)) := by
          rw [← Finset.prod_coe_sort S, ← Finset.prod_coe_sort (Finset.univ \ S)]
          congr 1
          · apply Finset.prod_congr rfl; intro i _
            simp [mergeSub, i.2]
          · apply Finset.prod_congr rfl; intro i _
            have hNS : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
            simp [mergeSub, hNS]

/-- Every `φ`-contracted `S`-marginal of `copySpiderCore p B` lies in `copySpiderBranchSpan B S`. -/
lemma copySpiderMarginal_mem_branchSpan {R : Type} [CommRing R] {k : ℕ} {A : Type} [Fintype A]
    {I : Fin k → Type} [∀ i, Fintype (I i)]
    (p : A → R) (B : ∀ i : Fin k, A → I i → R) (S : Finset (Fin k))
    (φ : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i.1) → R) :
    copySpiderMarginal (copySpiderCore p B) S φ ∈ copySpiderBranchSpan B S := by
  have hDecomp : copySpiderMarginal (copySpiderCore p B) S φ =
      ∑ a : A,
        (p a * ∑ bR : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i.1),
          φ bR * ∏ j : (Finset.univ \ S : Finset (Fin k)), B j.1 a (bR j)) •
        copySpiderBranchVec B S a := by
    funext bS
    simp only [copySpiderMarginal, copySpiderCore, copySpiderBranchVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    calc
      (∑ bR, φ bR * ∑ a : A, p a * ∏ i : Fin k, B i a (mergeSub (I := I) S bS bR i))
          = ∑ bR, ∑ a : A,
              φ bR * (p a * ((∏ i : S, B i.1 a (bS i)) *
                (∏ j : (Finset.univ \ S : Finset (Fin k)), B j.1 a (bR j)))) := by
            apply Finset.sum_congr rfl; intro bR _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [prod_mergeSub_split (fun i => B i a) S bS bR]
      _ = ∑ a : A, ∑ bR,
              φ bR * (p a * ((∏ i : S, B i.1 a (bS i)) *
                (∏ j : (Finset.univ \ S : Finset (Fin k)), B j.1 a (bR j)))) :=
            Finset.sum_comm
      _ = ∑ a : A,
            p a * (∑ bR, φ bR * ∏ j : (Finset.univ \ S : Finset (Fin k)), B j.1 a (bR j)) *
            ∏ i : S, B i.1 a (bS i) := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro bR _
            ring
  rw [hDecomp]
  exact Submodule.sum_mem _ (fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-- Every complementary slice `copySpiderCoreSlice K S bR` lies in `copySpiderMarginalSpace K S`. -/
lemma copySpiderCoreSlice_mem_marginalSpace {R : Type} [CommRing R] {k : ℕ}
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (K : (∀ i : Fin k, I i) → R) (S : Finset (Fin k))
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i.1) :
    copySpiderCoreSlice K S bR ∈ copySpiderMarginalSpace K S := by
  refine ⟨fun bR' => if bR' = bR then 1 else 0, ?_⟩
  funext bS
  simp [copySpiderMarginalLin, copySpiderMarginal, copySpiderCoreSlice]

/-- **HEADLINE THEOREM 3A (`universal_marginalSpan_inclusion_ring` — Universal Marginal-Span
Inclusion Law over EVERY Commutative Ring):**
For EVERY commutative ring `R`, EVERY `k`, ANY shared-core copy-spider pair `K₁ = K₂`, and EVERY
subset `S : Finset (Fin k)`, the `S`-marginal operator space `ℳ_S(K)` satisfies
`ℳ_S(K) ≤ span(B₁^S) ⊓ span(B₂^S)`. -/
theorem universal_marginalSpan_inclusion_ring {R : Type} [CommRing R] {k : ℕ}
    {A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    {I : Fin k → Type} [∀ i, Fintype (I i)]
    (p₁ : A₁ → R) (p₂ : A₂ → R)
    (B₁ : ∀ i : Fin k, A₁ → I i → R) (B₂ : ∀ i : Fin k, A₂ → I i → R)
    (hK : copySpiderCore p₁ B₁ = copySpiderCore p₂ B₂)
    (S : Finset (Fin k)) :
    copySpiderMarginalSpace (copySpiderCore p₁ B₁) S ≤
      copySpiderBranchSpan B₁ S ⊓ copySpiderBranchSpan B₂ S := by
  rintro v ⟨φ, rfl⟩
  refine ⟨copySpiderMarginal_mem_branchSpan p₁ B₁ S φ, ?_⟩
  change copySpiderMarginal (copySpiderCore p₁ B₁) S φ ∈ copySpiderBranchSpan B₂ S
  rw [hK]
  exact copySpiderMarginal_mem_branchSpan p₂ B₂ S φ

/-! #### Direct Instantiation on `TCK10K12Resolution.SplitBoxTwin k ℱ` (Goal 2c / Setting 3) -/

/-- Shared core tensor of a `SplitBoxTwin k ℱ`. -/
def splitBoxCore {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ) :
    (∀ i : Fin k, tw.I i) → ℝ :=
  copySpiderCore tw.p₁ tw.B₁Core

/-- Model-1 `S`-wire branch-box span `span(B₁^S)` of a `SplitBoxTwin`. -/
def splitBoxBranchSpan₁ {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (S : Finset (Fin k)) : Submodule ℝ ((∀ i : S, tw.I i.1) → ℝ) :=
  copySpiderBranchSpan tw.B₁Core S

/-- Model-2 `S`-wire branch-box span `span(B₂^S)` of a `SplitBoxTwin`. -/
def splitBoxBranchSpan₂ {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (S : Finset (Fin k)) : Submodule ℝ ((∀ i : S, tw.I i.1) → ℝ) :=
  copySpiderBranchSpan tw.B₂Core S

/-- The `S`-marginal operator space `ℳ_S(K)` of a `SplitBoxTwin`. -/
def splitBoxMarginalSpace {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (S : Finset (Fin k)) : Submodule ℝ ((∀ i : S, tw.I i.1) → ℝ) :=
  copySpiderMarginalSpace (splitBoxCore tw) S

lemma splitBoxCore_eq_model2 {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ) :
    splitBoxCore tw = copySpiderCore tw.p₂ tw.B₂Core := by
  funext b; exact tw.hK b

/-- **HEADLINE THEOREM 3B (`splitBox_universal_marginalSpan_inclusion` — Proposition 3.1 on
`SplitBoxTwin k ℱ`):**
For EVERY `k`, EVERY hypergraph `ℱ`, EVERY `tw : SplitBoxTwin k ℱ`, and EVERY subset
`S : Finset (Fin k)` (whether or not `S ∈ ℱ`),
`splitBoxMarginalSpace tw S ≤ splitBoxBranchSpan₁ tw S ⊓ splitBoxBranchSpan₂ tw S`. -/
theorem splitBox_universal_marginalSpan_inclusion {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (S : Finset (Fin k)) :
    splitBoxMarginalSpace tw S ≤ splitBoxBranchSpan₁ tw S ⊓ splitBoxBranchSpan₂ tw S :=
  universal_marginalSpan_inclusion_ring tw.p₁ tw.p₂ tw.B₁Core tw.B₂Core
    (splitBoxCore_eq_model2 tw) S

/-- Every `S`-slice of `tw`'s shared core lies in `span(B₁^S) ⊓ span(B₂^S)`. -/
theorem splitBox_coreSlice_mem_inf {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (S : Finset (Fin k))
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i.1) :
    copySpiderCoreSlice (splitBoxCore tw) S bR ∈
      splitBoxBranchSpan₁ tw S ⊓ splitBoxBranchSpan₂ tw S :=
  splitBox_universal_marginalSpan_inclusion tw S
    (copySpiderCoreSlice_mem_marginalSpace (splitBoxCore tw) S bR)

/-- Every `φ`-contracted `S`-marginal of `tw` lies in `span(B₁^S) ⊓ span(B₂^S)`. -/
theorem splitBox_coreMarginal_mem_inf {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (S : Finset (Fin k))
    (φ : (∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i.1) → ℝ) :
    copySpiderMarginal (splitBoxCore tw) S φ ∈
      splitBoxBranchSpan₁ tw S ⊓ splitBoxBranchSpan₂ tw S :=
  splitBox_universal_marginalSpan_inclusion tw S ⟨φ, rfl⟩

/-- **Disjoint-Span Collapse Corollary (`splitBox_no_disjoint_branchSpans`):**
NO `SplitBoxTwin k ℱ` can have disjoint branch spans `span(B₁^S) ⊓ span(B₂^S) = ⊥` on ANY
subset `S : Finset (Fin k)` (not even requiring `S ∈ ℱ`), since the Marginal-Span Inclusion Law
immediately forces `K = 0`, contradicting `tw.hT`! -/
theorem splitBox_no_disjoint_branchSpans {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (S : Finset (Fin k))
    (hDisj : splitBoxBranchSpan₁ tw S ⊓ splitBoxBranchSpan₂ tw S = ⊥) :
    False := by
  have hK0 : ∀ b : (∀ i : Fin k, tw.I i), splitBoxCore tw b = 0 := by
    intro b
    let bS : ∀ i : S, tw.I i.1 := fun i => b i.1
    let bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i.1 := fun i => b i.1
    have hMem := splitBox_coreSlice_mem_inf tw S bR
    rw [hDisj, Submodule.mem_bot] at hMem
    have hAt := congrFun hMem bS
    have hMerge : mergeSub (I := tw.I) S bS bR = b := (splitPi (I := tw.I) S).left_inv b
    simpa [copySpiderCoreSlice, hMerge] using hAt
  apply tw.hT
  have hL : (∑ b : (∀ i : Fin k, tw.I i),
      (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin k, tw.B₁Core i a (b i)) *
        tw.W₁ (fun i => Sum.inl (b i))) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    have hb : (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin k, tw.B₁Core i a (b i)) = 0 := hK0 b
    rw [hb, zero_mul]
  have hR : (∑ b : (∀ i : Fin k, tw.I i),
      (∑ a : tw.A₂, tw.p₂ a * ∏ i : Fin k, tw.B₂Core i a (b i)) *
        tw.W₂ (fun i => Sum.inl (b i))) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    have hb : (∑ a : tw.A₂, tw.p₂ a * ∏ i : Fin k, tw.B₂Core i a (b i)) = 0 := by
      rw [← tw.hK b]; exact hK0 b
    rw [hb, zero_mul]
  rw [hL, hR]

/-- **Annihilator Collapse Corollary (`splitBox_no_inf_annihilator`):**
If for some subset `S : Finset (Fin k)`, every complementary slice of `W₁ - W₂` annihilates
`span(B₁^S) ⊓ span(B₂^S)`, then NO `SplitBoxTwin k ℱ` can exist. -/
theorem splitBox_no_inf_annihilator {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (S : Finset (Fin k))
    (hAnn : ∀ (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i.1)
      (v : (∀ i : S, tw.I i.1) → ℝ),
      v ∈ splitBoxBranchSpan₁ tw S ⊓ splitBoxBranchSpan₂ tw S →
      ∑ bS : (∀ i : S, tw.I i.1),
        v bS * (tw.W₁ (fun i => Sum.inl (mergeSub (I := tw.I) S bS bR i)) -
                tw.W₂ (fun i => Sum.inl (mergeSub (I := tw.I) S bS bR i))) = 0) :
    False := by
  apply tw.hT
  apply sub_eq_zero.mp
  have hDiff :
      (∑ b : (∀ i : Fin k, tw.I i),
        (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin k, tw.B₁Core i a (b i)) *
          tw.W₁ (fun i => Sum.inl (b i))) -
      (∑ b : (∀ i : Fin k, tw.I i),
        (∑ a : tw.A₂, tw.p₂ a * ∏ i : Fin k, tw.B₂Core i a (b i)) *
          tw.W₂ (fun i => Sum.inl (b i))) =
      ∑ b : (∀ i : Fin k, tw.I i),
        splitBoxCore tw b *
          (tw.W₁ (fun i => Sum.inl (b i)) - tw.W₂ (fun i => Sum.inl (b i))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [← tw.hK b]
    change splitBoxCore tw b * tw.W₁ (fun i => Sum.inl (b i)) -
        splitBoxCore tw b * tw.W₂ (fun i => Sum.inl (b i)) = _
    rw [← mul_sub]
  rw [hDiff]
  rw [Fintype.sum_equiv (splitPi (I := tw.I) S) _
    (fun p => copySpiderCoreSlice (splitBoxCore tw) S p.2 p.1 *
      (tw.W₁ (fun i => Sum.inl (mergeSub (I := tw.I) S p.1 p.2 i)) -
       tw.W₂ (fun i => Sum.inl (mergeSub (I := tw.I) S p.1 p.2 i))))]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero; intro bR _
    exact hAnn bR (copySpiderCoreSlice (splitBoxCore tw) S bR) (splitBox_coreSlice_mem_inf tw S bR)
  · intro b
    have hM : mergeSub (I := tw.I) S (fun i => b i.1) (fun i => b i.1) = b :=
      (splitPi (I := tw.I) S).left_inv b
    simp [splitPi, copySpiderCoreSlice, hM]

end MarginalSpanInclusion

/-! ### Part 3B: Exact Combinatorial & `zcyc:3` Bridge Boundary Checks (`19b-k5-verify.py`) -/

section Setting3BoundaryChecks

/-- Known-negative calibration control mask `0xe9989886` from `19b-k5-diamonds.md` §3.2 &
`19b-k5-verify.py`. -/
def F5_e9989886 : Finset (Finset (Fin 5)) := decodeK5Mask 0xe9989886

/-- Exact subset counts of the three residual `k = 5` diamond classes and the negative control
`0xe9989886`. -/
theorem k5_mask_cardinalities :
    F5_99aacc86.card = 15 ∧
    F5_a89ae8c6.card = 15 ∧
    F5_e9acca86.card = 16 ∧
    F5_e9989886.card = 14 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Exact 2-set crossing bridges connecting `{0, 1}` to `{2, 3, 4}` and balanced `zcyc:3`
sum-0-mod-3 property on all 2-sets for all three residual classes (`19b-k5-verify.py`):
- `0x99aacc86`: bridge `1 - 3 - 4 - 0` via `{1,3}, {3,4}, {0,4}`, balanced under `e = [1,2,1,1,2]`;
- `0xa89ae8c6`: bridge `1 - 2 - 4 - 0` via `{1,2}, {2,4}, {0,4}`, balanced under `e = [1,2,1,1,2]`;
- `0xe9acca86`: bridge `0 - 3 - 4 - 1` via `{0,3}, {3,4}, {1,4}`, balanced under `e = [1,2,1,2,1]`. -/
theorem k5_three_residual_2set_bridges :
    (({1, 3} : Finset (Fin 5)) ∈ F5_99aacc86 ∧ ({3, 4} : Finset (Fin 5)) ∈ F5_99aacc86 ∧
      ({0, 4} : Finset (Fin 5)) ∈ F5_99aacc86 ∧
      ∀ S ∈ F5_99aacc86, S.card = 2 → (∑ i ∈ S, (![1, 2, 1, 1, 2] : Fin 5 → ℕ) i) % 3 = 0) ∧
    (({1, 2} : Finset (Fin 5)) ∈ F5_a89ae8c6 ∧ ({2, 4} : Finset (Fin 5)) ∈ F5_a89ae8c6 ∧
      ({0, 4} : Finset (Fin 5)) ∈ F5_a89ae8c6 ∧
      ∀ S ∈ F5_a89ae8c6, S.card = 2 → (∑ i ∈ S, (![1, 2, 1, 1, 2] : Fin 5 → ℕ) i) % 3 = 0) ∧
    (({0, 3} : Finset (Fin 5)) ∈ F5_e9acca86 ∧ ({3, 4} : Finset (Fin 5)) ∈ F5_e9acca86 ∧
      ({1, 4} : Finset (Fin 5)) ∈ F5_e9acca86 ∧
      ∀ S ∈ F5_e9acca86, S.card = 2 → (∑ i ∈ S, (![1, 2, 1, 2, 1] : Fin 5 → ℕ) i) % 3 = 0) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩⟩

/-- **Exact Bridge Obstruction on Known-Negative Control `0xe9989886`:**
In sharp contrast to the three residual classes, `F5_e9989886` has ZERO 2-set edges connecting
`{0, 1}` to `{2, 3, 4}`. -/
theorem k5_e9989886_no_crossing_2sets :
    ∀ S ∈ F5_e9989886, S.card = 2 →
      ¬ ((S ∩ ({0, 1} : Finset (Fin 5))).Nonempty ∧
         (S ∩ ({2, 3, 4} : Finset (Fin 5))).Nonempty) := by
  decide

/-- **Exact `zcyc:3` Moment Separation on `0xe9989886` (`e = [1, 2, 1, 1, 1]`):**
The ONLY nonempty subset `S ∈ F5_e9989886` whose `e`-weight vanishes mod `3` is `S = Finset.univ`. -/
theorem k5_e9989886_zcyc3_unique_univ :
    ∀ S ∈ F5_e9989886,
      (∑ i ∈ S, (![1, 2, 1, 1, 1] : Fin 5 → ℕ) i) % 3 = 0 ↔ S = Finset.univ := by
  decide

/-- **Strict Separation Between Setting 2 and Setting 3:**
Even the Setting-3 negative control `0xe9989886` contains the disjoint-union triple
`({0}, {1, 2, 3, 4}, Finset.univ)` and therefore entails `Z₀ = Z₁` unconditionally in Setting 2
(plain 5-arm `Θ(2,2,2,2,2)`) over EVERY field `K` of every characteristic. -/
theorem k5_e9989886_plainTheta5_entailsK (K : Type) [Field K] :
    HyperTNEntailsK K theta5Inc (plainTheta5Prem F5_e9989886) := by
  have hD : Disjoint ({0} : Finset (Fin 5)) {1, 2, 3, 4} := by decide
  have hA : ({0} : Finset (Fin 5)) ∈ F5_e9989886 := by decide
  have hB : ({1, 2, 3, 4} : Finset (Fin 5)) ∈ F5_e9989886 := by decide
  have hAB : ({0} ∪ {1, 2, 3, 4} : Finset (Fin 5)) ∈ F5_e9989886 := by decide
  exact plainTheta5_disjointUnion_entailsK K F5_e9989886 {0} {1, 2, 3, 4} hD hA hB hAB

end Setting3BoundaryChecks

end K5DisjointUnionKronecker
end R19
end Causality
